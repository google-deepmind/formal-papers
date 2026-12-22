module

public import PaperLib.Probability.Distributions.InfinitelyDivisible.WeakClosure
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.MeasureTheory.Measure.LevyConvergence

/-!
# Finite-Activity Signed Lévy–Khintchine Representations and Characteristic-Function Quotients

This module develops finite-activity signed Lévy–Khintchine characteristic exponents, their
one-dimensional linear projections, uniqueness and nonnegativity of the representing signed Lévy
measure, and quotient factorizations into infinitely divisible characteristic functions:

1. **Signed finite Lévy–Khintchine exponent and projection**
   (`PaperLib.ProbabilityTheory.signedFiniteLevyExponent`,
   `PaperLib.ProbabilityTheory.signedLevyProj`): global continuity, distinguished-logarithm
   identification, bridge to vector-measure integration (`VectorMeasure.scalarMeasureOfReal`), and
   exact projection identity along `u ↦ u • a` eliminating potential mass at `0`.
2. **Uniqueness and positivity under infinite divisibility**
   (`namespace PaperLib.ProbabilityTheory`: `eq_of_exp_signedFiniteLevyExponent_eq`,
   `negPart_eq_zero_of_isInfinitelyDivisible_signedFiniteLevyExponent`, and
   `isInfinitelyDivisible_of_charFun_eq_exp_signedFiniteLevyExponent_toSignedMeasure`):
   on any finite-dimensional real inner product space, $(γ, ν)$ with $ν(\{0\}) = 0$ is uniquely
   determined by $\exp(\Psi_{γ, ν})$, and if $\widehat{μ} = \exp(\Psi_{γ, ν})$ for an infinitely
   divisible law $μ$, then $ν^- = 0$ ($ν \ge 0$); conversely, any nonnegative finite measure yields
   a shifted compound Poisson infinitely divisible law.
3. **Characteristic-function quotients and two-point separating witness**
   (`namespace PaperLib.ProbabilityTheory`:
   `exists_isInfinitelyDivisible_charFun_eq_div_of_signedFiniteLevyExponent`,
   `twoPointQuasiID`): realization of $\exp(\Psi_{\gamma, \nu})$ as the quotient of two
   infinitely divisible compound Poisson characteristic functions, together with the explicit
   two-point distribution $\frac{3}{4}\delta_0 + \frac{1}{4}\delta_2$ on $\mathbb{R}$, whose
   characteristic function is a quotient of infinitely divisible characteristic functions and
   vanishes nowhere yet is not infinitely divisible.

## Main declarations

In `namespace PaperLib.ProbabilityTheory`:

* `signedFiniteLevyExponent`, `continuous_signedFiniteLevyExponent`,
  `isDistinguishedLog_signedFiniteLevyExponent`, `continuousLog_exp_signedFiniteLevyExponent`,
  `signedFiniteLevyExponent_eq_vectorMeasure_integral`.
* `signedLevyProj`, `signedLevyProj_singleton_zero`, `signedLevyProj_apply_of_zero_notMem`,
  `signedFiniteLevyExponent_smul`.
* `eq_of_exp_signedFiniteLevyExponent_eq`,
  `negPart_eq_zero_of_isInfinitelyDivisible_signedFiniteLevyExponent`,
  `eq_posPart_toSignedMeasure_of_isInfinitelyDivisible_signedFiniteLevyExponent`,
  `nonneg_of_isInfinitelyDivisible_signedFiniteLevyExponent`,
  `isInfinitelyDivisible_of_charFun_eq_exp_signedFiniteLevyExponent_toSignedMeasure`.
* `exists_isInfinitelyDivisible_charFun_eq_div_of_signedFiniteLevyExponent`,
  `twoPointQuasiID`, `isProbabilityMeasure_twoPointQuasiID`, `charFun_twoPointQuasiID`,
  `charFun_twoPointQuasiID_ne_zero`,
  `exists_isInfinitelyDivisible_charFun_twoPointQuasiID_eq_div`,
  `not_isInfinitelyDivisible_twoPointQuasiID`.

## References

* David Berger, Alexander Lindner, *A Cram\'er--Wold device for infinite divisibility of
  $\mathbb{Z}^d$-valued distributions*, arXiv:2011.08530 (2020) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Section 1: Finite-Activity Signed Lévy–Khintchine Exponent and 1D Projection -/

section ExponentAndProj

section Seminormed

private theorem norm_exp_I_inner_sub_one_le_two {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (z x : E) :
    ‖Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1‖ ≤ 2 := by
  calc
    ‖Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1‖ ≤
        ‖Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
    _ = 2 := one_add_one_eq_two

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Finite-activity signed Lévy–Khintchine characteristic exponent with drift `γ : E` and finite
signed jump measure `ν : SignedMeasure E`:
`signedFiniteLevyExponent γ ν z = i ⟪γ, z⟫_ℝ + ∫ (e^{i ⟪z, x⟫_ℝ} - 1) dν⁺ - ...`. -/
def signedFiniteLevyExponent (γ : E) (ν : SignedMeasure E) (z : E) : ℂ :=
  Complex.I * (⟪γ, z⟫_ℝ : ℂ) +
    ((∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1) ∂ν.toJordanDecomposition.posPart) -
      ∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1) ∂ν.toJordanDecomposition.negPart)

/-- Definitional equation for `signedFiniteLevyExponent`. -/
theorem signedFiniteLevyExponent_def (γ : E) (ν : SignedMeasure E) (z : E) :
    signedFiniteLevyExponent γ ν z =
      Complex.I * (⟪γ, z⟫_ℝ : ℂ) +
        ((∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1) ∂ν.toJordanDecomposition.posPart) -
          ∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1)
            ∂ν.toJordanDecomposition.negPart) := by
  rfl

/-- Every signed finite Lévy–Khintchine exponent vanishes at `0`. -/
@[simp]
theorem signedFiniteLevyExponent_zero (γ : E) (ν : SignedMeasure E) :
    signedFiniteLevyExponent γ ν 0 = 0 := by
  simp [signedFiniteLevyExponent_def]

end Seminormed

section OpensMeasurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem integrable_exp_I_inner_sub_one (μ : Measure E) [IsFiniteMeasure μ] (z : E) :
    Integrable (fun x : E ↦ Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1) μ :=
  (integrable_const (2 : ℝ)).mono'
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ (norm_exp_I_inner_sub_one_le_two z))

private theorem integrable_exp_inner_mul_I {μ : Measure E} [IsFiniteMeasure μ] (u : E) :
    Integrable (fun x : E ↦ Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I)) μ :=
  (integrable_const (1 : ℝ)).mono'
    (Continuous.measurable (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ (Complex.norm_exp_ofReal_mul_I ⟪x, u⟫_ℝ).le)

private theorem continuous_integral_exp_I_inner_sub_one (μ : Measure E) [IsFiniteMeasure μ] :
    Continuous (fun z : E ↦ ∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1) ∂μ) :=
  MeasureTheory.continuous_of_dominated
    (fun _ ↦ (Continuous.measurable (by fun_prop)).aestronglyMeasurable)
    (fun z ↦ ae_of_all _ (norm_exp_I_inner_sub_one_le_two z))
    (integrable_const (2 : ℝ))
    (ae_of_all _ fun _ ↦ by fun_prop)

/-- `signedFiniteLevyExponent γ ν` is globally continuous on `E`. -/
theorem continuous_signedFiniteLevyExponent (γ : E) (ν : SignedMeasure E) :
    Continuous (signedFiniteLevyExponent γ ν) := by
  have heq : signedFiniteLevyExponent γ ν = fun z ↦
      Complex.I * (⟪γ, z⟫_ℝ : ℂ) +
        ((∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1) ∂ν.toJordanDecomposition.posPart) -
          ∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1)
            ∂ν.toJordanDecomposition.negPart) :=
    funext (signedFiniteLevyExponent_def γ ν)
  rw [heq]
  exact (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_id))).add
    ((continuous_integral_exp_I_inner_sub_one _).sub (continuous_integral_exp_I_inner_sub_one _))

/-- `signedFiniteLevyExponent γ ν` is a distinguished logarithm of
`z ↦ Complex.exp (signedFiniteLevyExponent γ ν z)`. -/
theorem isDistinguishedLog_signedFiniteLevyExponent (γ : E) (ν : SignedMeasure E) :
    PaperLib.Complex.IsDistinguishedLog (fun z ↦ Complex.exp (signedFiniteLevyExponent γ ν z))
      (signedFiniteLevyExponent γ ν) :=
  PaperLib.Complex.isDistinguishedLog_exp (continuous_signedFiniteLevyExponent γ ν)
    (signedFiniteLevyExponent_zero γ ν)

/-- `PaperLib.Complex.continuousLog` recovers `signedFiniteLevyExponent γ ν` from its
exponential. -/
@[simp]
theorem continuousLog_exp_signedFiniteLevyExponent (γ : E) (ν : SignedMeasure E) :
    PaperLib.Complex.continuousLog (fun z ↦ Complex.exp (signedFiniteLevyExponent γ ν z)) =
      signedFiniteLevyExponent γ ν :=
  PaperLib.Complex.continuousLog_exp (continuous_signedFiniteLevyExponent γ ν)
    (signedFiniteLevyExponent_zero γ ν)

private theorem vectorMeasure_integral_scalarMeasureOfReal_eq {X : Type*} [MeasurableSpace X]
    (σ : SignedMeasure X) {g : X → ℂ} (hg : Integrable g σ.variation) :
    ∫ᵛ x, g x ∂[mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal σ] =
      (∫ x, g x ∂σ.toJordanDecomposition.posPart) -
        ∫ x, g x ∂σ.toJordanDecomposition.negPart := by
  let μℂ : VectorMeasure X ℂ := VectorMeasure.scalarMeasureOfReal σ
  have hvar : σ.variation = σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart :=
    (SignedMeasure.totalVariation_eq_variation σ).symm
  have hg_add : Integrable g
      (σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart) := hvar ▸ hg
  have hg_pos : Integrable g σ.toJordanDecomposition.posPart := hg_add.left_of_add_measure
  have hg_neg : Integrable g σ.toJordanDecomposition.negPart := hg_add.right_of_add_measure
  have hre_σ : σ.Integrable (fun x ↦ (g x).re) := hg.re
  have him_σ : σ.Integrable (fun x ↦ (g x).im) := hg.im
  have hre_μ : μℂ.Integrable (fun x ↦ ((g x).re : ℂ)) :=
    (VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr hre_σ).ofReal
  have him_μ : μℂ.Integrable (fun x ↦ Complex.I * ((g x).im : ℂ)) :=
    ((VectorMeasure.integrable_scalarMeasureOfReal_iff.mpr him_σ).ofReal).const_mul Complex.I
  have hg_split : g = (fun x ↦ ((g x).re : ℂ)) + fun x ↦ Complex.I * ((g x).im : ℂ) := by
    ext x
    simp [mul_comm Complex.I, Complex.re_add_im]
  conv_lhs => rw [hg_split, VectorMeasure.integral_add hre_μ him_μ]
  change ∫ᵛ x, algebraMap ℝ ℂ (g x).re ∂[mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal σ] +
      ∫ᵛ x, Complex.I * algebraMap ℝ ℂ (g x).im
        ∂[mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal σ] = _
  rw [VectorMeasure.integral_const_mul, VectorMeasure.integral_ofReal_scalarMeasureOfReal,
    VectorMeasure.integral_ofReal_scalarMeasureOfReal,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hre_σ,
    VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ him_σ,
    RCLike.ofReal_eq_complex_ofReal]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, sub_zero, add_zero, Complex.sub_re]
    change _ = Complex.reCLM (∫ x, g x ∂σ.toJordanDecomposition.posPart) -
      Complex.reCLM (∫ x, g x ∂σ.toJordanDecomposition.negPart)
    rw [← Complex.reCLM.integral_comp_comm hg_pos, ← Complex.reCLM.integral_comp_comm hg_neg]
    rfl
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_re, zero_add, Complex.sub_im]
    change _ = Complex.imCLM (∫ x, g x ∂σ.toJordanDecomposition.posPart) -
      Complex.imCLM (∫ x, g x ∂σ.toJordanDecomposition.negPart)
    rw [← Complex.imCLM.integral_comp_comm hg_pos, ← Complex.imCLM.integral_comp_comm hg_neg]
    rfl

/-- Representation of `signedFiniteLevyExponent γ ν z` via the scalar vector-measure integral
against `VectorMeasure.scalarMeasureOfReal ν`. -/
theorem signedFiniteLevyExponent_eq_vectorMeasure_integral
    (γ : E) (ν : SignedMeasure E) (z : E) :
    signedFiniteLevyExponent γ ν z =
      Complex.I * (⟪γ, z⟫_ℝ : ℂ) +
        ∫ᵛ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1)
          ∂[mul ℝ ℂ; VectorMeasure.scalarMeasureOfReal ν] := by
  have hvar_fin : IsFiniteMeasure ν.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  rw [signedFiniteLevyExponent_def,
    vectorMeasure_integral_scalarMeasureOfReal_eq ν
      (integrable_exp_I_inner_sub_one ν.variation z)]

end OpensMeasurable

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Linear-functional projection of a signed measure `ν : SignedMeasure E` along `x ↦ ⟪a, x⟫_ℝ`
with any potential atom at `0 : ℝ` removed. -/
def signedLevyProj (a : E) (ν : SignedMeasure E) : SignedMeasure ℝ :=
  ((ν.toJordanDecomposition.posPart.map (fun x ↦ ⟪a, x⟫_ℝ)).restrict {0}ᶜ).toSignedMeasure -
    ((ν.toJordanDecomposition.negPart.map (fun x ↦ ⟪a, x⟫_ℝ)).restrict {0}ᶜ).toSignedMeasure

/-- Definitional equation for `signedLevyProj`. -/
theorem signedLevyProj_def (a : E) (ν : SignedMeasure E) :
    signedLevyProj a ν =
      ((ν.toJordanDecomposition.posPart.map (fun x ↦ ⟪a, x⟫_ℝ)).restrict {0}ᶜ).toSignedMeasure -
        ((ν.toJordanDecomposition.negPart.map (fun x ↦ ⟪a, x⟫_ℝ)).restrict
          {0}ᶜ).toSignedMeasure := by
  rfl

/-- `signedLevyProj a ν` assigns zero mass to `{0}`. -/
@[simp]
theorem signedLevyProj_singleton_zero (a : E) (ν : SignedMeasure E) :
    signedLevyProj a ν {0} = 0 := by
  rw [signedLevyProj_def, Measure.toSignedMeasure_sub_apply (measurableSet_singleton 0),
    measureReal_def, measureReal_def, Measure.restrict_apply (measurableSet_singleton 0),
    Measure.restrict_apply (measurableSet_singleton 0)]
  simp

variable [OpensMeasurableSpace E]

/-- On every Borel set `B ⊆ ℝ` with `0 ∉ B`, `signedLevyProj a ν B` equals `ν` of the preimage
`{x : E | ⟪a, x⟫_ℝ ∈ B}`. -/
theorem signedLevyProj_apply_of_zero_notMem (a : E) (ν : SignedMeasure E)
    {B : Set ℝ} (hB : MeasurableSet B) (h0 : (0 : ℝ) ∉ B) :
    signedLevyProj a ν B = ν ((fun x : E ↦ ⟪a, x⟫_ℝ) ⁻¹' B) := by
  have hsub : B ⊆ ({0}ᶜ : Set ℝ) := fun y hy hy0 ↦ h0 (Set.mem_singleton_iff.mp hy0 ▸ hy)
  have hmeas_in : Measurable (fun x : E ↦ ⟪a, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  rw [signedLevyProj_def, Measure.toSignedMeasure_sub_apply hB,
    ν.apply_eq_posPart_real_sub_negPart_real (hB.preimage hmeas_in),
    measureReal_def, measureReal_def, measureReal_def, measureReal_def,
    Measure.restrict_apply hB, Measure.restrict_apply hB,
    Set.inter_eq_self_of_subset_left hsub,
    Measure.map_apply hmeas_in hB, Measure.map_apply hmeas_in hB]

private theorem integral_posPart_sub_negPart_toSignedMeasure_sub {X : Type*} [MeasurableSpace X]
    (μ₁ μ₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {g : X → ℂ} (hg₁ : Integrable g μ₁) (hg₂ : Integrable g μ₂) :
    (∫ x, g x ∂(μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.posPart) -
      (∫ x, g x ∂(μ₁.toSignedMeasure - μ₂.toSignedMeasure).toJordanDecomposition.negPart) =
      (∫ x, g x ∂μ₁) - ∫ x, g x ∂μ₂ := by
  let σ : SignedMeasure X := μ₁.toSignedMeasure - μ₂.toSignedMeasure
  have hvar_le : σ.variation ≤ μ₁ + μ₂ := by
    refine VectorMeasure.variation_le_of_forall_eNorm_le fun s hs ↦ ?_
    by_cases hms : MeasurableSet s
    · rw [Measure.toSignedMeasure_sub_apply hms, add_apply]
      calc
        ‖μ₁.real s - μ₂.real s‖ₑ ≤ ‖μ₁.real s‖ₑ + ‖μ₂.real s‖ₑ := eNorm_sub_le
        _ = ENNReal.ofReal (μ₁.real s) + ENNReal.ofReal (μ₂.real s) := by
          rw [Real.eNorm_of_nonneg measureReal_nonneg, Real.eNorm_of_nonneg measureReal_nonneg]
        _ = μ₁ s + μ₂ s := by
          rw [measureReal_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · simp [σ, hms]
  have hg_σ : Integrable g σ.variation := (hg₁.add_measure hg₂).mono_measure hvar_le
  have hvar_eq : σ.variation = σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart :=
    (SignedMeasure.totalVariation_eq_variation σ).symm
  have hg_add := hvar_eq ▸ hg_σ
  have hg_pos := hg_add.left_of_add_measure
  have hg_neg := hg_add.right_of_add_measure
  apply Complex.ext
  · simp only [Complex.sub_re]
    change Complex.reCLM (∫ x, g x ∂σ.toJordanDecomposition.posPart) -
        Complex.reCLM (∫ x, g x ∂σ.toJordanDecomposition.negPart) =
      Complex.reCLM (∫ x, g x ∂μ₁) - Complex.reCLM (∫ x, g x ∂μ₂)
    rw [← Complex.reCLM.integral_comp_comm hg_pos, ← Complex.reCLM.integral_comp_comm hg_neg,
      ← Complex.reCLM.integral_comp_comm hg₁, ← Complex.reCLM.integral_comp_comm hg₂]
    exact (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hg_σ.re).symm.trans
      (VectorMeasure.integral_mul_toSignedMeasure_sub hg₁.re hg₂.re)
  · simp only [Complex.sub_im]
    change Complex.imCLM (∫ x, g x ∂σ.toJordanDecomposition.posPart) -
        Complex.imCLM (∫ x, g x ∂σ.toJordanDecomposition.negPart) =
      Complex.imCLM (∫ x, g x ∂μ₁) - Complex.imCLM (∫ x, g x ∂μ₂)
    rw [← Complex.imCLM.integral_comp_comm hg_pos, ← Complex.imCLM.integral_comp_comm hg_neg,
      ← Complex.imCLM.integral_comp_comm hg₁, ← Complex.imCLM.integral_comp_comm hg₂]
    exact (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ hg_σ.im).symm.trans
      (VectorMeasure.integral_mul_toSignedMeasure_sub hg₁.im hg₂.im)

/-- Projection identity for `signedFiniteLevyExponent` along a ray `u ↦ u • a`. -/
theorem signedFiniteLevyExponent_smul (γ : E) (ν : SignedMeasure E) (a : E) (u : ℝ) :
    signedFiniteLevyExponent γ ν (u • a) =
      signedFiniteLevyExponent ⟪γ, a⟫_ℝ (signedLevyProj a ν) u := by
  let g : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (⟪u, y⟫_ℝ : ℂ)) - 1
  let projPos : Measure ℝ := (ν.toJordanDecomposition.posPart.map (fun x ↦ ⟪a, x⟫_ℝ)).restrict {0}ᶜ
  let projNeg : Measure ℝ := (ν.toJordanDecomposition.negPart.map (fun x ↦ ⟪a, x⟫_ℝ)).restrict {0}ᶜ
  have hg_pos : Integrable g projPos := integrable_exp_I_inner_sub_one projPos u
  have hg_neg : Integrable g projNeg := integrable_exp_I_inner_sub_one projNeg u
  have hrestrict : ∀ μ : Measure ℝ, [IsFiniteMeasure μ] →
      ∫ y, g y ∂(μ.restrict {0}ᶜ) = ∫ y, g y ∂μ := fun μ _ ↦ by
    have hg_μ : Integrable g μ := integrable_exp_I_inner_sub_one μ u
    have hsplit := integral_add_compl (measurableSet_singleton (0 : ℝ)) hg_μ
    have hzero : ∫ y in ({0} : Set ℝ), g y ∂μ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        simp [g]
    rw [hzero, zero_add] at hsplit
    exact hsplit
  have hmap : ∀ ρ : Measure E, [IsFiniteMeasure ρ] →
      ∫ y, g y ∂(ρ.map (fun x ↦ ⟪a, x⟫_ℝ)) =
        ∫ x, (Complex.exp (Complex.I * (⟪u • a, x⟫_ℝ : ℂ)) - 1) ∂ρ := fun ρ _ ↦ by
    have hmeas_in : Measurable (fun x : E ↦ ⟪a, x⟫_ℝ) :=
      (continuous_const.inner continuous_id).measurable
    let _ : IsFiniteMeasure (ρ.map (fun x ↦ ⟪a, x⟫_ℝ)) :=
      Measure.isFiniteMeasure_map ρ (fun x ↦ ⟪a, x⟫_ℝ)
    rw [integral_map hmeas_in.aemeasurable
      (integrable_exp_I_inner_sub_one _ u).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [g]
    have hin : ⟪u, ⟪a, x⟫_ℝ⟫_ℝ = ⟪u • a, x⟫_ℝ := by
      rw [RCLike.inner_apply, conj_trivial, mul_comm, real_inner_smul_left]
    rw [hin]
  rw [signedFiniteLevyExponent_def, signedFiniteLevyExponent_def, signedLevyProj_def,
    integral_posPart_sub_negPart_toSignedMeasure_sub projPos projNeg hg_pos hg_neg]
  let _ : IsFiniteMeasure (ν.toJordanDecomposition.posPart.map (fun x ↦ ⟪a, x⟫_ℝ)) :=
    Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure (ν.toJordanDecomposition.negPart.map (fun x ↦ ⟪a, x⟫_ℝ)) :=
    Measure.isFiniteMeasure_map _ _
  rw [hrestrict (ν.toJordanDecomposition.posPart.map (fun x ↦ ⟪a, x⟫_ℝ)),
    hrestrict (ν.toJordanDecomposition.negPart.map (fun x ↦ ⟪a, x⟫_ℝ)),
    hmap ν.toJordanDecomposition.posPart, hmap ν.toJordanDecomposition.negPart]
  have hdrift : ⟪⟪γ, a⟫_ℝ, u⟫_ℝ = ⟪γ, u • a⟫_ℝ := by
    rw [RCLike.inner_apply, conj_trivial, real_inner_smul_right]
  rw [hdrift]

end Projection

end ExponentAndProj

/-! ### Section 2: Uniqueness and Positivity of Signed Lévy Measures -/

section UniquenessAndPositivity

private def cosWeight {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - Real.cos ⟪x, w⟫_ℝ)

private theorem cosWeight_le_two {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w x : E) : cosWeight w x ≤ 2 := by
  rw [cosWeight, ← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal (by linarith [Real.neg_one_le_cos ⟪x, w⟫_ℝ])

private theorem measurable_cosWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (w : E) : Measurable (cosWeight w) := by
  unfold cosWeight
  fun_prop

private instance isFiniteMeasure_withDensity_cosWeight {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (ρ : Measure E) [IsFiniteMeasure ρ]
    (w : E) : IsFiniteMeasure (ρ.withDensity (cosWeight w)) := by
  refine isFiniteMeasure_withDensity (ne_of_lt ?_)
  calc
    (∫⁻ x, cosWeight w x ∂ρ) ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂ρ := lintegral_mono (cosWeight_le_two w)
    _ = 2 * ρ Set.univ := by simp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofNat_lt_top (measure_lt_top ρ Set.univ)

private theorem charFun_withDensity_cosWeight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ρ : Measure E) [IsFiniteMeasure ρ] (w z : E) :
    charFun (ρ.withDensity (cosWeight w)) z =
      (∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1) ∂ρ) -
        (1 / 2 : ℂ) * (∫ x, (Complex.exp (Complex.I * (⟪z + w, x⟫_ℝ : ℂ)) - 1) ∂ρ) -
        (1 / 2 : ℂ) * ∫ x, (Complex.exp (Complex.I * (⟪z - w, x⟫_ℝ : ℂ)) - 1) ∂ρ := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul (measurable_cosWeight w)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h1 := integrable_exp_I_inner_sub_one ρ z
  have h2 := (integrable_exp_I_inner_sub_one ρ (z + w)).const_mul (1 / 2 : ℂ)
  have h3 := (integrable_exp_I_inner_sub_one ρ (z - w)).const_mul (1 / 2 : ℂ)
  have h12 : Integrable (fun x : E ↦
      (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1) -
        (1 / 2 : ℂ) * (Complex.exp (Complex.I * (⟪z + w, x⟫_ℝ : ℂ)) - 1)) ρ := h1.sub h2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2,
    ← integral_sub h12 h3]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ 1 - Real.cos ⟪x, w⟫_ℝ := sub_nonneg.mpr (Real.cos_le_one _)
  dsimp only [cosWeight]
  rw [ENNReal.toReal_ofReal hnn, real_inner_comm z x, real_inner_comm w x, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_cos, Complex.cos,
    inner_add_left, inner_sub_left, Complex.ofReal_add, Complex.ofReal_sub]
  have hadd : Complex.I * ((⟪z, x⟫_ℝ : ℂ) + (⟪w, x⟫_ℝ : ℂ)) =
      (⟪z, x⟫_ℝ : ℂ) * Complex.I + (⟪w, x⟫_ℝ : ℂ) * Complex.I := by ring
  have hsub : Complex.I * ((⟪z, x⟫_ℝ : ℂ) - (⟪w, x⟫_ℝ : ℂ)) =
      (⟪z, x⟫_ℝ : ℂ) * Complex.I + (-(⟪w, x⟫_ℝ : ℂ) * Complex.I) := by ring
  have hmulz : Complex.I * (⟪z, x⟫_ℝ : ℂ) = (⟪z, x⟫_ℝ : ℂ) * Complex.I := mul_comm _ _
  rw [hadd, hsub, hmulz, Complex.exp_add, Complex.exp_add]
  ring

private theorem signedFiniteLevyExponent_second_diff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (γ : E) (ν : SignedMeasure E) (w z : E) :
    signedFiniteLevyExponent γ ν z -
        (1 / 2 : ℂ) * signedFiniteLevyExponent γ ν (z + w) -
        (1 / 2 : ℂ) * signedFiniteLevyExponent γ ν (z - w) =
      charFun (ν.toJordanDecomposition.posPart.withDensity (cosWeight w)) z -
        charFun (ν.toJordanDecomposition.negPart.withDensity (cosWeight w)) z := by
  rw [charFun_withDensity_cosWeight, charFun_withDensity_cosWeight,
    signedFiniteLevyExponent_def, signedFiniteLevyExponent_def, signedFiniteLevyExponent_def,
    inner_add_right, inner_sub_right, Complex.ofReal_add, Complex.ofReal_sub]
  ring

private theorem posPart_negPart_singleton_zero_of_signedMeasure_zero
    {X : Type*} [MeasurableSpace X] [Zero X] [MeasurableSingletonClass X]
    {ν : SignedMeasure X} (hν0 : ν {0} = 0) :
    ν.toJordanDecomposition.posPart {0} = 0 ∧ ν.toJordanDecomposition.negPart {0} = 0 := by
  obtain ⟨S, _, hposS, hnegSc⟩ := ν.toJordanDecomposition.mutuallySingular
  have hdiff := ν.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton (0 : X))
  rw [hν0] at hdiff
  by_cases h0S : (0 : X) ∈ S
  · have hp0 : ν.toJordanDecomposition.posPart {0} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr h0S) hposS
    have hpr0 : ν.toJordanDecomposition.posPart.real {0} = 0 := by simp [measureReal_def, hp0]
    have hnr0 : ν.toJordanDecomposition.negPart.real {0} = 0 := by linarith
    refine ⟨hp0, ?_⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ {0}), ← measureReal_def, hnr0,
      ENNReal.ofReal_zero]
  · have hn0 : ν.toJordanDecomposition.negPart {0} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr h0S) hnegSc
    have hnr0 : ν.toJordanDecomposition.negPart.real {0} = 0 := by simp [measureReal_def, hn0]
    have hpr0 : ν.toJordanDecomposition.posPart.real {0} = 0 := by linarith
    refine ⟨?_, hn0⟩
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ {0}), ← measureReal_def, hpr0,
      ENNReal.ofReal_zero]

private theorem toJordanDecomposition_toSignedMeasure_of_measure
    {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ] :
    ρ.toSignedMeasure.toJordanDecomposition.posPart = ρ ∧
      ρ.toSignedMeasure.toJordanDecomposition.negPart = 0 := by
  let j : JordanDecomposition X := ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩
  have hj : ρ.toSignedMeasure = j.toSignedMeasure := by
    simp [JordanDecomposition.toSignedMeasure, j]
  have heq := SignedMeasure.toJordanDecomposition_eq hj
  exact ⟨congrArg JordanDecomposition.posPart heq, congrArg JordanDecomposition.negPart heq⟩

private theorem tendsto_nat_mul_exp_div_sub_one (A : ℂ) :
    Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * (Complex.exp (A / (k + 1 : ℕ)) - 1))
      atTop (𝓝 A) := by
  by_cases hA : A = 0
  · subst hA
    simp
  · have hslope := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
    have hdiv_nhds : Tendsto (fun k : ℕ ↦ A / (k + 1 : ℕ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦
        div_ne_zero hA (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))⟩
      have hinv : Tendsto (fun k : ℕ ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have hc := (Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Complex.ofReal_zero] at hc
        exact hc
      have hmul := hinv.const_mul A
      rw [mul_zero] at hmul
      refine hmul.congr fun k ↦ ?_
      push_cast
      ring
    have hcomp := (hslope.comp hdiv_nhds).const_mul A
    rw [Complex.exp_zero, mul_one] at hcomp
    refine hcomp.congr fun k ↦ ?_
    dsimp only [Function.comp_apply, smul_eq_mul]
    rw [zero_add, inv_div, ← mul_assoc, mul_div_cancel₀ _ hA]

private theorem tendsto_charFun_smul_withDensity_cosWeight {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μtilde : ℕ → Measure E} (hprob : ∀ k : ℕ, IsProbabilityMeasure (μtilde k))
    {ν : SignedMeasure E}
    (hcf : ∀ (k : ℕ) (z : E),
      charFun (μtilde k) z = Complex.exp (signedFiniteLevyExponent 0 ν z / (k + 1 : ℕ)))
    (w z : E) :
    Tendsto
      (fun k : ℕ ↦
        charFun ((((k + 1 : ℕ) : ℝ≥0∞) • μtilde k).withDensity (cosWeight w)) z)
      atTop
      (𝓝 (charFun (ν.toJordanDecomposition.posPart.withDensity (cosWeight w)) z -
        charFun (ν.toJordanDecomposition.negPart.withDensity (cosWeight w)) z)) := by
  have h1 := tendsto_nat_mul_exp_div_sub_one (signedFiniteLevyExponent 0 ν z)
  have h2 := (tendsto_nat_mul_exp_div_sub_one
    (signedFiniteLevyExponent 0 ν (z + w))).const_mul (1 / 2 : ℂ)
  have h3 := (tendsto_nat_mul_exp_div_sub_one
    (signedFiniteLevyExponent 0 ν (z - w))).const_mul (1 / 2 : ℂ)
  have hcomb := (h1.sub h2).sub h3
  rw [signedFiniteLevyExponent_second_diff 0 ν w z] at hcomb
  refine hcomb.congr fun k ↦ ?_
  let _ := hprob k
  have hsmul_fin : IsFiniteMeasure (((k + 1 : ℕ) : ℝ≥0∞) • μtilde k) :=
    ⟨by simp [smul_apply, smul_eq_mul]⟩
  rw [charFun_withDensity_cosWeight (((k + 1 : ℕ) : ℝ≥0∞) • μtilde k) w z]
  have hint_cf : ∀ u : E,
      ∫ x, (Complex.exp (Complex.I * (⟪u, x⟫_ℝ : ℂ)) - 1)
        ∂(((k + 1 : ℕ) : ℝ≥0∞) • μtilde k) =
      ((k + 1 : ℕ) : ℂ) * (charFun (μtilde k) u - 1) := fun u ↦ by
    rw [integral_smul_measure,
      integral_sub (by simpa [mul_comm Complex.I, real_inner_comm] using
        integrable_exp_inner_mul_I (μ := μtilde k) u) (integrable_const 1),
      integral_const, probReal_univ, one_smul]
    have hcf_u : ∫ x, Complex.exp (Complex.I * (⟪u, x⟫_ℝ : ℂ)) ∂(μtilde k) =
        charFun (μtilde k) u := by
      rw [charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [real_inner_comm, mul_comm]
    rw [hcf_u, ENNReal.toReal_natCast (k + 1), Complex.real_smul]
    push_cast
    rfl
  rw [hint_cf z, hint_cf (z + w), hint_cf (z - w), hcf k z, hcf k (z + w), hcf k (z - w)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem tendsto_gaussian_cosWeight_integral (μ : Measure E) [IsFiniteMeasure μ]
    (hμ0 : μ {0} = 0) {B : Set E} (hB : MeasurableSet B) :
    Tendsto (fun k : ℕ ↦
      ∫ u, (μ.withDensity (cosWeight ((k : ℝ) • u))).real B ∂(stdGaussian E))
      atTop (𝓝 (μ.real B)) := by
  have happly : ∀ w : E, (μ.withDensity (cosWeight w)).real B =
      ∫ x in B, (1 - Real.cos ⟪x, w⟫_ℝ) ∂μ := fun w ↦ by
    have hint : IntegrableOn (fun x : E ↦ 1 - Real.cos ⟪x, w⟫_ℝ) B μ :=
      ((integrable_const (2 : ℝ)).mono' (Continuous.measurable (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
          linarith [Real.neg_one_le_cos ⟪x, w⟫_ℝ])).integrableOn
    rw [measureReal_def, withDensity_apply _ hB]
    dsimp only [cosWeight]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sub_nonneg.mpr (Real.cos_le_one _))]
  have hgauss_cos : ∀ (k : ℕ) (x : E),
      ∫ u, (1 - Real.cos ⟪x, (k : ℝ) • u⟫_ℝ) ∂(stdGaussian E) =
        1 - Real.exp (-‖(k : ℝ) • x‖ ^ 2 / 2) := fun k x ↦ by
    have hcf := congrArg Complex.re (charFun_stdGaussian (E := E) ((k : ℝ) • x))
    have hexp_re : (Complex.exp (-(‖(k : ℝ) • x‖ : ℂ) ^ 2 / 2)).re =
        Real.exp (-‖(k : ℝ) • x‖ ^ 2 / 2) := by
      have hcast : (-(‖(k : ℝ) • x‖ : ℂ) ^ 2 / 2) =
          ((-‖(k : ℝ) • x‖ ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.exp_ofReal_re]
    rw [charFun_apply, hexp_re] at hcf
    change Complex.reCLM (∫ u, Complex.exp (⟪u, (k : ℝ) • x⟫_ℝ * Complex.I) ∂(stdGaussian E)) = _
      at hcf
    rw [← Complex.reCLM.integral_comp_comm (integrable_exp_inner_mul_I _)] at hcf
    have hcos_eq : ∫ u, Real.cos ⟪x, (k : ℝ) • u⟫_ℝ ∂(stdGaussian E) =
        Real.exp (-‖(k : ℝ) • x‖ ^ 2 / 2) := by
      rw [← hcf]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      have hin : ⟪x, (k : ℝ) • u⟫_ℝ = ⟪u, (k : ℝ) • x⟫_ℝ := by
        rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
      simp [hin]
    have hcos_int : Integrable (fun u : E ↦ Real.cos ⟪x, (k : ℝ) • u⟫_ℝ) (stdGaussian E) :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop)
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    rw [integral_sub (integrable_const 1) hcos_int, integral_const, probReal_univ, one_smul,
      hcos_eq]
  have hswap : ∀ k : ℕ,
      ∫ u, (μ.withDensity (cosWeight ((k : ℝ) • u))).real B ∂(stdGaussian E) =
        ∫ x in B, (1 - Real.exp (-‖(k : ℝ) • x‖ ^ 2 / 2)) ∂μ := fun k ↦ by
    simp_rw [happly ((k : ℝ) • _), ← hgauss_cos k]
    have hprod_int : Integrable
        (Function.uncurry fun (u x : E) ↦ 1 - Real.cos ⟪x, (k : ℝ) • u⟫_ℝ)
        ((stdGaussian E).prod (μ.restrict B)) := by
      refine (integrable_const (2 : ℝ)).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · have hcont : Continuous fun p : E × E ↦ 1 - Real.cos ⟪p.2, (k : ℝ) • p.1⟫_ℝ := by
          fun_prop
        exact (hcont.congr fun ⟨_, _⟩ ↦
          (Function.uncurry_apply_pair _ _ _).symm).measurable.aestronglyMeasurable
      · rw [Function.uncurry_apply_pair, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
        linarith [Real.neg_one_le_cos ⟪p.2, (k : ℝ) • p.1⟫_ℝ]
    exact integral_integral_swap hprod_int
  simp_rw [hswap]
  have hlim_const : μ.real B = ∫ _ in B, (1 : ℝ) ∂μ := by simp
  rw [hlim_const]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun k ↦ (Continuous.measurable (by fun_prop)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun k ↦ ae_of_all _ fun x ↦ ?_) ?_
  · have hpos : 0 ≤ 1 - Real.exp (-‖(k : ℝ) • x‖ ^ 2 / 2) := by
      have hexp_le : Real.exp (-‖(k : ℝ) • x‖ ^ 2 / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖(k : ℝ) • x‖])
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    linarith [Real.exp_pos (-‖(k : ℝ) • x‖ ^ 2 / 2)]
  · have hae : ∀ᵐ x ∂(μ.restrict B), x ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_mono_null (fun x hx ↦ hx)
        ((Measure.restrict_apply_le B ({0} : Set E)).trans_eq hμ0 |> nonpos_iff_eq_zero.mp)
    filter_upwards [hae] with x hx
    have hx_pos : 0 < ‖x‖ ^ 2 / 2 := by
      have := norm_pos_iff.mpr hx
      positivity
    have hbot : Tendsto (fun k : ℕ ↦ -‖(k : ℝ) • x‖ ^ 2 / 2) atTop atBot := by
      have hrew : (fun k : ℕ ↦ -‖(k : ℝ) • x‖ ^ 2 / 2) =
          fun k : ℕ ↦ -((k : ℝ) ^ 2 * (‖x‖ ^ 2 / 2)) := by
        ext k
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      rw [hrew]
      exact tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
          |>.atTop_mul_const hx_pos)
    have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-‖(k : ℝ) • x‖ ^ 2 / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hbot
    simpa using tendsto_const_nhds.sub hexp0

private theorem eq_of_forall_withDensity_cosWeight_eq {μ₁ μ₂ : Measure E}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : μ₁ {0} = 0) (hμ₂ : μ₂ {0} = 0)
    (heq : ∀ w : E, μ₁.withDensity (cosWeight w) = μ₂.withDensity (cosWeight w)) :
    μ₁ = μ₂ := by
  ext B hB
  have h1 := tendsto_gaussian_cosWeight_integral μ₁ hμ₁ hB
  have h2 := tendsto_gaussian_cosWeight_integral μ₂ hμ₂ hB
  have hcongr : (fun k : ℕ ↦
      ∫ u, (μ₁.withDensity (cosWeight ((k : ℝ) • u))).real B ∂(stdGaussian E)) =
      fun k : ℕ ↦
      ∫ u, (μ₂.withDensity (cosWeight ((k : ℝ) • u))).real B ∂(stdGaussian E) := by
    ext k
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [heq ((k : ℝ) • u)]
  rw [hcongr] at h1
  have hreal : μ₁.real B = μ₂.real B := tendsto_nhds_unique h1 h2
  rwa [← measureReal_eq_measureReal_iff]

/-- **Uniqueness of finite-activity signed Lévy–Khintchine representations**: if `ν₁ {0} = 0`,
`ν₂ {0} = 0`, and `exp (signedFiniteLevyExponent γ₁ ν₁ z) = exp (signedFiniteLevyExponent γ₂ ν₂ z)`
for all `z : E`, then `γ₁ = γ₂` and `ν₁ = ν₂`. -/
theorem eq_of_exp_signedFiniteLevyExponent_eq {γ₁ γ₂ : E} {ν₁ ν₂ : SignedMeasure E}
    (hν₁ : ν₁ {0} = 0) (hν₂ : ν₂ {0} = 0)
    (hexp : ∀ z : E,
      Complex.exp (signedFiniteLevyExponent γ₁ ν₁ z) =
        Complex.exp (signedFiniteLevyExponent γ₂ ν₂ z)) :
    γ₁ = γ₂ ∧ ν₁ = ν₂ := by
  have hfn_eq : (fun z ↦ Complex.exp (signedFiniteLevyExponent γ₁ ν₁ z)) =
      fun z ↦ Complex.exp (signedFiniteLevyExponent γ₂ ν₂ z) := funext hexp
  have hψ_eq : signedFiniteLevyExponent γ₁ ν₁ = signedFiniteLevyExponent γ₂ ν₂ := by
    rw [← continuousLog_exp_signedFiniteLevyExponent γ₁ ν₁, hfn_eq,
      continuousLog_exp_signedFiniteLevyExponent γ₂ ν₂]
  have ⟨hp₁, hn₁⟩ := posPart_negPart_singleton_zero_of_signedMeasure_zero hν₁
  have ⟨hp₂, hn₂⟩ := posPart_negPart_singleton_zero_of_signedMeasure_zero hν₂
  have hwd : ∀ w : E,
      (ν₁.toJordanDecomposition.posPart + ν₂.toJordanDecomposition.negPart).withDensity
        (cosWeight w) =
      (ν₂.toJordanDecomposition.posPart + ν₁.toJordanDecomposition.negPart).withDensity
        (cosWeight w) := fun w ↦ by
    rw [withDensity_add_measure, withDensity_add_measure]
    refine Measure.ext_of_charFun <| funext fun z ↦ ?_
    have hchar_add : ∀ (ρ₁ ρ₂ : Measure E) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
        charFun (ρ₁ + ρ₂) z = charFun ρ₁ z + charFun ρ₂ z := fun ρ₁ ρ₂ _ _ ↦ by
      rw [charFun_apply, charFun_apply, charFun_apply,
        integral_add_measure (integrable_exp_inner_mul_I z)
          (integrable_exp_inner_mul_I z)]
    rw [hchar_add, hchar_add]
    have hd₁ := signedFiniteLevyExponent_second_diff γ₁ ν₁ w z
    have hd₂ := signedFiniteLevyExponent_second_diff γ₂ ν₂ w z
    rw [hψ_eq] at hd₁
    linear_combination hd₂ - hd₁
  have hsum_eq : ν₁.toJordanDecomposition.posPart + ν₂.toJordanDecomposition.negPart =
      ν₂.toJordanDecomposition.posPart + ν₁.toJordanDecomposition.negPart := by
    refine eq_of_forall_withDensity_cosWeight_eq ?_ ?_ hwd
    · rw [add_apply, hp₁, hn₂, add_zero]
    · rw [add_apply, hp₂, hn₁, add_zero]
  have hν_eq : ν₁ = ν₂ := by
    ext B hB
    rw [ν₁.apply_eq_posPart_real_sub_negPart_real hB,
      ν₂.apply_eq_posPart_real_sub_negPart_real hB, measureReal_def, measureReal_def,
      measureReal_def, measureReal_def]
    have hreal : (ν₁.toJordanDecomposition.posPart + ν₂.toJordanDecomposition.negPart).real B =
        (ν₂.toJordanDecomposition.posPart + ν₁.toJordanDecomposition.negPart).real B :=
      congrArg (fun μ : Measure E ↦ μ.real B) hsum_eq
    rw [measureReal_add_apply, measureReal_add_apply, measureReal_def, measureReal_def,
      measureReal_def, measureReal_def] at hreal
    linarith
  refine ⟨?_, hν_eq⟩
  have hγ_inner : ∀ z : E, ⟪γ₁ - γ₂, z⟫_ℝ = 0 := fun z ↦ by
    have hz := congrFun hψ_eq z
    rw [hν_eq, signedFiniteLevyExponent_def, signedFiniteLevyExponent_def,
      add_left_inj, mul_eq_mul_left_iff] at hz
    have hc : (⟪γ₁, z⟫_ℝ : ℂ) = (⟪γ₂, z⟫_ℝ : ℂ) := hz.resolve_right Complex.I_ne_zero
    have hr : ⟪γ₁, z⟫_ℝ = ⟪γ₂, z⟫_ℝ := Complex.ofReal_injective hc
    rw [inner_sub_left, hr, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hγ_inner (γ₁ - γ₂)))

private theorem le_of_tendsto_charFun_sub {lam : ℕ → Measure E}
    (hlam_fin : ∀ k : ℕ, IsFiniteMeasure (lam k)) {νpw νnw : Measure E}
    [IsFiniteMeasure νpw] [IsFiniteMeasure νnw]
    (hlam_lim : ∀ z : E,
      Tendsto (fun k : ℕ ↦ charFun (lam k) z) atTop (𝓝 (charFun νpw z - charFun νnw z))) :
    νnw ≤ νpw := by
  let c : ℝ := νpw.real Set.univ - νnw.real Set.univ
  have hmass_lim : Tendsto (fun k : ℕ ↦ (lam k).real Set.univ) atTop (𝓝 c) := by
    have h0 := (Complex.continuous_re.tendsto _).comp (hlam_lim 0)
    simp only [charFun_zero, Complex.sub_re, Complex.ofReal_re] at h0
    exact h0.congr fun k ↦ by
      let _ := hlam_fin k
      simp
  have hc_nonneg : 0 ≤ c := ge_of_tendsto' hmass_lim fun _ ↦ measureReal_nonneg
  rcases eq_or_lt_of_le hc_nonneg with hc0 | hc_pos
  · have hzero_lim : ∀ z : E, Tendsto (fun k : ℕ ↦ charFun (lam k) z) atTop (𝓝 0) :=
      fun z ↦ tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
          let _ := hlam_fin k
          exact norm_charFun_le z) (hc0 ▸ hmass_lim)
    have heq_cf : charFun νpw = charFun νnw := funext fun z ↦
      sub_eq_zero.mp (tendsto_nhds_unique (hlam_lim z) (hzero_lim z))
    exact (Measure.ext_of_charFun heq_cf).symm.le
  · obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hmass_lim.eventually (lt_mem_nhds hc_pos))
    let σraw : ℕ → Measure E := fun j ↦ ProbabilityTheory.cond (lam (j + K₀)) Set.univ
    have hσ_prob : ∀ j : ℕ, IsProbabilityMeasure (σraw j) := fun j ↦ by
      let _ := hlam_fin (j + K₀)
      have hpos_j := hK₀ (j + K₀) (Nat.le_add_left K₀ j)
      have hne : (lam (j + K₀)) Set.univ ≠ 0 := fun h ↦ by
        simp [measureReal_def, h] at hpos_j
      exact cond_isProbabilityMeasure hne
    let σseq : ℕ → ProbabilityMeasure E := fun j ↦ ⟨σraw j, hσ_prob j⟩
    let G : E → ℂ := fun z ↦ (c : ℂ)⁻¹ * (charFun νpw z - charFun νnw z)
    have hG_cont : Continuous G := by
      have hcont_cf : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], Continuous (charFun ρ) :=
        fun ρ _ ↦ by
          have heq : charFun ρ =
              fun t ↦ VectorFourier.fourierIntegral Real.probChar ρ (innerₗ E) 1 (-t) :=
            funext charFun_eq_fourierIntegral
          rw [heq]
          exact (VectorFourier.fourierIntegral_continuous Real.continuous_probChar
            continuous_inner (integrable_const (1 : ℂ))).comp continuous_neg
      exact continuous_const.mul ((hcont_cf νpw).sub (hcont_cf νnw))
    have hσ_lim : ∀ z : E,
        Tendsto (fun j : ℕ ↦ charFun (σseq j : Measure E) z) atTop (𝓝 (G z)) := fun z ↦ by
      have hm_shift : Tendsto (fun j : ℕ ↦ ((lam (j + K₀)).real Set.univ : ℂ)⁻¹)
          atTop (𝓝 (c : ℂ)⁻¹) :=
        ((Complex.continuous_ofReal.tendsto c).comp
          (hmass_lim.comp (tendsto_add_atTop_nat K₀))).inv₀
          (Complex.ofReal_ne_zero.mpr hc_pos.ne')
      have hcf_shift := (hlam_lim z).comp (tendsto_add_atTop_nat K₀)
      refine (hm_shift.mul hcf_shift).congr fun j ↦ ?_
      let _ := hlam_fin (j + K₀)
      change ((lam (j + K₀)).real Set.univ : ℂ)⁻¹ * charFun (lam (j + K₀)) z =
        charFun (σraw j) z
      dsimp only [σraw, ProbabilityTheory.cond]
      rw [Measure.restrict_univ, charFun_apply, charFun_apply, integral_smul_measure,
        ENNReal.toReal_inv, Complex.real_smul, Complex.ofReal_inv, measureReal_def]
    obtain ⟨ρ₀, ⟨hρ₀_cf, _⟩, _⟩ :=
      TauCeti.exists_probabilityMeasure_of_tendsto_charFun (μ := σseq)
        hG_cont.continuousAt hσ_lim
    have hsmul_fin : IsFiniteMeasure (ENNReal.ofReal c • (ρ₀ : Measure E)) :=
      ⟨by simp [smul_apply, smul_eq_mul]⟩
    have hdecomp : νpw = ENNReal.ofReal c • (ρ₀ : Measure E) + νnw := by
      refine Measure.ext_of_charFun <| funext fun z ↦ ?_
      rw [charFun_apply (μ := ENNReal.ofReal c • (ρ₀ : Measure E) + νnw),
        integral_add_measure (integrable_exp_inner_mul_I z)
          (integrable_exp_inner_mul_I z),
        integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, Complex.real_smul,
        ← charFun_apply, ← charFun_apply, hρ₀_cf]
      dsimp only [G]
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      rw [mul_inv_cancel_left₀ hc_ne]
      ring
    rw [hdecomp]
    exact Measure.le_add_left le_rfl

/-- **Nonnegativity of the signed Lévy measure for infinitely divisible laws**: if `μ` is infinitely
divisible, `ν {0} = 0`, and `charFun μ z = exp (signedFiniteLevyExponent γ ν z)` for all `z : E`,
then `ν.toJordanDecomposition.negPart = 0`. -/
theorem negPart_eq_zero_of_isInfinitelyDivisible_signedFiniteLevyExponent
    {μ : Measure E} {γ : E} {ν : SignedMeasure E}
    (hμ : IsInfinitelyDivisible μ) (hν0 : ν {0} = 0)
    (hchar : ∀ z : E, charFun μ z = Complex.exp (signedFiniteLevyExponent γ ν z)) :
    ν.toJordanDecomposition.negPart = 0 := by
  have ⟨_, hn0⟩ := posPart_negPart_singleton_zero_of_signedMeasure_zero hν0
  have hdlog_μ : PaperLib.Complex.continuousLog (charFun μ) = signedFiniteLevyExponent γ ν := by
    have hfn : charFun μ = fun z ↦ Complex.exp (signedFiniteLevyExponent γ ν z) := funext hchar
    rw [hfn, continuousLog_exp_signedFiniteLevyExponent]
  choose νraw hνraw_prob hνraw_pow using fun k : ℕ ↦ hμ.exists_convolutionPower (Nat.succ_pos k)
  let μtilde : ℕ → Measure E := fun k ↦
    (νraw k).map (· + (-(((k + 1 : ℕ) : ℝ)⁻¹ • γ)))
  have hμtilde_prob : ∀ k : ℕ, IsProbabilityMeasure (μtilde k) := fun k ↦ by
    let _ := hνraw_prob k
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hμtilde_cf : ∀ (k : ℕ) (z : E),
      charFun (μtilde k) z =
        Complex.exp (signedFiniteLevyExponent 0 ν z / (k + 1 : ℕ)) := fun k z ↦ by
    let _ := hνraw_prob k
    rw [charFun_map_add_const,
      hμ.charFun_eq_exp_div_of_convolutionPower (Nat.succ_pos k) (hνraw_prob k) (hνraw_pow k) z,
      hdlog_μ, ← Complex.exp_add]
    congr 1
    rw [signedFiniteLevyExponent_def, signedFiniteLevyExponent_def, inner_zero_left,
      Complex.ofReal_zero, mul_zero, zero_add, inner_neg_left, real_inner_smul_left]
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    push_cast
    field_simp [hk_ne]
    ring
  have hneg_wd_zero : ∀ w : E, ν.toJordanDecomposition.negPart.withDensity (cosWeight w) = 0 := by
    intro w
    let νpw : Measure E := ν.toJordanDecomposition.posPart.withDensity (cosWeight w)
    let νnw : Measure E := ν.toJordanDecomposition.negPart.withDensity (cosWeight w)
    let lam : ℕ → Measure E := fun k ↦
      (((k + 1 : ℕ) : ℝ≥0∞) • μtilde k).withDensity (cosWeight w)
    have hlam_fin : ∀ k : ℕ, IsFiniteMeasure (lam k) := fun k ↦ by
      let _ := hμtilde_prob k
      have _ : IsFiniteMeasure (((k + 1 : ℕ) : ℝ≥0∞) • μtilde k) :=
        ⟨by simp [smul_apply, smul_eq_mul]⟩
      exact isFiniteMeasure_withDensity_cosWeight _ w
    have hle_meas : νnw ≤ νpw :=
      le_of_tendsto_charFun_sub hlam_fin
        (tendsto_charFun_smul_withDensity_cosWeight hμtilde_prob hμtilde_cf w)
    obtain ⟨S, hS_meas, hposS, hnegSc⟩ := ν.toJordanDecomposition.mutuallySingular
    have hpwS : νpw S = 0 := by
      rw [withDensity_apply _ hS_meas, Measure.restrict_eq_zero.mpr hposS, lintegral_zero_measure]
    have hnwS : νnw S = 0 := nonpos_iff_eq_zero.mp ((hle_meas S).trans_eq hpwS)
    have hnwSc : νnw Sᶜ = 0 := by
      rw [withDensity_apply _ hS_meas.compl, Measure.restrict_eq_zero.mpr hnegSc,
        lintegral_zero_measure]
    refine Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp ?_)
    calc
      νnw Set.univ = νnw (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ νnw S + νnw Sᶜ := measure_union_le S Sᶜ
      _ = 0 := by rw [hnwS, hnwSc, add_zero]
  refine eq_of_forall_withDensity_cosWeight_eq hn0 (by simp) fun w ↦ ?_
  rw [hneg_wd_zero w]
  ext s hs
  simp

/-- If `μ` is infinitely divisible, `ν {0} = 0`, and
`charFun μ z = exp (signedFiniteLevyExponent γ ν z)`, then `ν = ν⁺.toSignedMeasure`. -/
theorem eq_posPart_toSignedMeasure_of_isInfinitelyDivisible_signedFiniteLevyExponent
    {μ : Measure E} {γ : E} {ν : SignedMeasure E}
    (hμ : IsInfinitelyDivisible μ) (hν0 : ν {0} = 0)
    (hchar : ∀ z : E, charFun μ z = Complex.exp (signedFiniteLevyExponent γ ν z)) :
    ν = ν.toJordanDecomposition.posPart.toSignedMeasure := by
  have hneg := negPart_eq_zero_of_isInfinitelyDivisible_signedFiniteLevyExponent hμ hν0 hchar
  ext B hB
  rw [ν.apply_eq_posPart_real_sub_negPart_real hB, Measure.toSignedMeasure_apply_measurable hB,
    hneg]
  simp

/-- If `μ` is infinitely divisible, `ν {0} = 0`, and
`charFun μ z = exp (signedFiniteLevyExponent γ ν z)`, then `0 ≤ ν B` for every measurable `B`. -/
theorem nonneg_of_isInfinitelyDivisible_signedFiniteLevyExponent
    {μ : Measure E} {γ : E} {ν : SignedMeasure E}
    (hμ : IsInfinitelyDivisible μ) (hν0 : ν {0} = 0)
    (hchar : ∀ z : E, charFun μ z = Complex.exp (signedFiniteLevyExponent γ ν z))
    {B : Set E} (hB : MeasurableSet B) :
    0 ≤ ν B := by
  have hneg := negPart_eq_zero_of_isInfinitelyDivisible_signedFiniteLevyExponent hμ hν0 hchar
  rw [ν.apply_eq_posPart_real_sub_negPart_real hB, hneg]
  simp [measureReal_nonneg]

/-- **Converse shifted compound Poisson identification**: if `μ` and `ρ` are finite measures on `E`
and `charFun μ z = exp (signedFiniteLevyExponent γ ρ.toSignedMeasure z)` for all `z : E`, then
`μ = Measure.dirac γ ∗ compoundPoissonSemigroup ρ 1` and `IsInfinitelyDivisible μ`. -/
theorem isInfinitelyDivisible_of_charFun_eq_exp_signedFiniteLevyExponent_toSignedMeasure
    {μ : Measure E} [IsFiniteMeasure μ] {γ : E} {ρ : Measure E} [IsFiniteMeasure ρ]
    (hchar : ∀ z : E, charFun μ z = Complex.exp (signedFiniteLevyExponent γ ρ.toSignedMeasure z)) :
    μ = Measure.dirac γ ∗ compoundPoissonSemigroup ρ 1 ∧ IsInfinitelyDivisible μ := by
  obtain ⟨hpos, hneg⟩ := toJordanDecomposition_toSignedMeasure_of_measure ρ
  have heq_μ : μ = Measure.dirac γ ∗ compoundPoissonSemigroup ρ 1 := by
    refine Measure.ext_of_charFun <| funext fun z ↦ ?_
    rw [hchar z, charFun_conv, charFun_dirac, charFun_compoundPoissonSemigroup,
      NNReal.coe_one, Complex.ofReal_one, one_mul, ← Complex.exp_add]
    congr 1
    rw [signedFiniteLevyExponent_def, hpos, hneg, integral_zero_measure, sub_zero,
      mul_comm _ Complex.I]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_comm, mul_comm]
  refine ⟨heq_μ, ?_⟩
  rw [heq_μ]
  exact (isInfinitelyDivisible_dirac γ).conv (isInfinitelyDivisible_compoundPoissonSemigroup ρ 1)

end UniquenessAndPositivity

/-! ### Section 3: Characteristic-Function Quotients and Two-Point Separating Witness -/

section CharFunQuotientAndWitness

/-- Every distribution whose characteristic function admits a representation
`exp (signedFiniteLevyExponent γ ν z)` is a pointwise quotient of the characteristic functions of
two infinitely divisible compound Poisson distributions on `E`. -/
theorem exists_isInfinitelyDivisible_charFun_eq_div_of_signedFiniteLevyExponent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure E} {γ : E} {ν : SignedMeasure E}
    (hchar : ∀ z : E, charFun μ z = Complex.exp (signedFiniteLevyExponent γ ν z)) :
    ∃ μ₁ μ₂ : Measure E,
      IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧
        ∀ z : E, charFun μ z = charFun μ₁ z / charFun μ₂ z := by
  let μ₁ : Measure E :=
    Measure.dirac γ ∗ compoundPoissonSemigroup ν.toJordanDecomposition.posPart 1
  let μ₂ : Measure E := compoundPoissonSemigroup ν.toJordanDecomposition.negPart 1
  have h₁ : IsInfinitelyDivisible μ₁ :=
    (isInfinitelyDivisible_dirac γ).conv
      (isInfinitelyDivisible_compoundPoissonSemigroup ν.toJordanDecomposition.posPart 1)
  have h₂ : IsInfinitelyDivisible μ₂ :=
    isInfinitelyDivisible_compoundPoissonSemigroup ν.toJordanDecomposition.negPart 1
  refine ⟨μ₁, μ₂, h₁, h₂, fun z ↦ ?_⟩
  rw [hchar z]
  dsimp only [μ₁, μ₂]
  rw [charFun_conv, charFun_dirac, charFun_compoundPoissonSemigroup,
    charFun_compoundPoissonSemigroup, NNReal.coe_one, Complex.ofReal_one, one_mul, one_mul,
    ← Complex.exp_add, ← Complex.exp_sub]
  congr 1
  rw [signedFiniteLevyExponent_def, mul_comm _ Complex.I, add_sub_assoc]
  congr 1
  congr 1 <;> refine integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only
    rw [real_inner_comm, mul_comm])

/-- Explicit discrete distribution `(3 / 4) • δ_0 + (1 / 4) • δ_2` on `ℝ`, which is
quasi-infinitely divisible with zero-free characteristic function yet not infinitely divisible. -/
def twoPointQuasiID : Measure ℝ :=
  ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (2 : ℝ)

/-- Definitional equation for `twoPointQuasiID`. -/
theorem twoPointQuasiID_def :
    twoPointQuasiID =
      ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (2 : ℝ) := by
  rfl

/-- `twoPointQuasiID` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_twoPointQuasiID : IsProbabilityMeasure twoPointQuasiID where
  measure_univ := by
    rw [twoPointQuasiID_def, add_apply, smul_apply, smul_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Closed-form characteristic function of `twoPointQuasiID`:
`charFun twoPointQuasiID t = 3 / 4 + (1 / 4) * exp (2 * t * I)`. -/
theorem charFun_twoPointQuasiID (t : ℝ) :
    charFun twoPointQuasiID t =
      (3 / 4 : ℂ) + (1 / 4 : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I) := by
  have h1 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * x * Complex.I))
      (ENNReal.ofReal (3 / 4 : ℝ) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * x * Complex.I))
      (ENNReal.ofReal (1 / 4 : ℝ) • Measure.dirac (2 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointQuasiID_def, charFun_apply_real, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    Complex.real_smul, Complex.real_smul]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  push_cast
  ring_nf

/-- The characteristic function of `twoPointQuasiID` vanishes nowhere on `ℝ`. -/
theorem charFun_twoPointQuasiID_ne_zero (t : ℝ) : charFun twoPointQuasiID t ≠ 0 := by
  intro h0
  have hnorm : ‖(3 / 4 : ℂ) + (1 / 4 : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I)‖ = 0 := by
    rw [← charFun_twoPointQuasiID, h0, norm_zero]
  have htri : ‖(3 / 4 : ℂ)‖ ≤
      ‖(3 / 4 : ℂ) + (1 / 4 : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I)‖ +
        ‖(1 / 4 : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I)‖ := by
    have := norm_le_insert' ((3 / 4 : ℂ))
      ((3 / 4 : ℂ) + (1 / 4 : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I))
    simpa using this
  have hexp_norm : ‖Complex.exp (2 * (t : ℂ) * Complex.I)‖ = 1 := by
    have hcast : 2 * (t : ℂ) * Complex.I = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hcast, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, zero_add, norm_mul, hexp_norm, mul_one] at htri
  norm_num at htri

private def twoPointPosWeight (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ ¬ Even n then 1 / ((n : ℝ) * 3 ^ n) else 0

private def twoPointNegWeight (n : ℕ) : ℝ :=
  if n ≠ 0 ∧ Even n then 1 / ((n : ℝ) * 3 ^ n) else 0

private theorem summable_twoPointBound : Summable fun n : ℕ ↦ (1 / 3 : ℝ) ^ n :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem twoPointWeight_le_geom (n : ℕ) (hn : n ≠ 0) :
    1 / ((n : ℝ) * 3 ^ n) ≤ (1 / 3 : ℝ) ^ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h3pos : (0 : ℝ) < 3 ^ n := by positivity
  rw [one_div_pow]
  exact one_div_le_one_div_of_le h3pos (by nlinarith)

private theorem summable_twoPointPosWeight : Summable twoPointPosWeight := by
  refine Summable.of_nonneg_of_le (fun n ↦ by unfold twoPointPosWeight; split_ifs <;> positivity)
    (fun n ↦ ?_) summable_twoPointBound
  unfold twoPointPosWeight
  split_ifs with h
  · exact twoPointWeight_le_geom n h.1
  · positivity

private theorem summable_twoPointNegWeight : Summable twoPointNegWeight := by
  refine Summable.of_nonneg_of_le (fun n ↦ by unfold twoPointNegWeight; split_ifs <;> positivity)
    (fun n ↦ ?_) summable_twoPointBound
  unfold twoPointNegWeight
  split_ifs with h
  · exact twoPointWeight_le_geom n h.1
  · positivity

private def twoPointQuasiLevyPos : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (twoPointPosWeight n) • Measure.dirac (2 * (n : ℝ))

private def twoPointQuasiLevyNeg : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (twoPointNegWeight n) • Measure.dirac (2 * (n : ℝ))

private instance isFiniteMeasure_twoPointQuasiLevyPos :
    IsFiniteMeasure twoPointQuasiLevyPos where
  measure_univ_lt_top := by
    rw [twoPointQuasiLevyPos, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ by unfold twoPointPosWeight; split_ifs <;> positivity) summable_twoPointPosWeight]
    exact ENNReal.ofReal_lt_top

private instance isFiniteMeasure_twoPointQuasiLevyNeg :
    IsFiniteMeasure twoPointQuasiLevyNeg where
  measure_univ_lt_top := by
    rw [twoPointQuasiLevyNeg, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ by unfold twoPointNegWeight; split_ifs <;> positivity) summable_twoPointNegWeight]
    exact ENNReal.ofReal_lt_top

private def twoPointQuasiLevy : SignedMeasure ℝ :=
  twoPointQuasiLevyPos.toSignedMeasure - twoPointQuasiLevyNeg.toSignedMeasure

private theorem mutuallySingular_twoPointQuasiLevy :
    twoPointQuasiLevyPos ⟂ₘ twoPointQuasiLevyNeg := by
  let S : Set ℝ := ⋃ (n : ℕ) (_ : n ≠ 0 ∧ Even n), {(2 * (n : ℝ))}
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_singleton _
  refine ⟨S, hS_meas, ?_, ?_⟩
  · rw [twoPointQuasiLevyPos, Measure.sum_apply _ hS_meas, tsum_eq_zero_iff]
    intro n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_meas]
    by_cases h : n ≠ 0 ∧ ¬ Even n
    · have hnot : (2 * (n : ℝ)) ∉ S := by
        simp only [S, Set.mem_iUnion, Set.mem_singleton_iff, not_exists]
        intro m hm heq
        have hmn : n = m := by exact_mod_cast (by linarith : (n : ℝ) = m)
        exact h.2 (hmn ▸ hm.2)
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · rw [twoPointPosWeight, ite_eq_right h, ENNReal.ofReal_zero, zero_mul]
  · rw [twoPointQuasiLevyNeg, Measure.sum_apply _ hS_meas.compl, tsum_eq_zero_iff]
    intro n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS_meas.compl]
    by_cases h : n ≠ 0 ∧ Even n
    · have hmem : (2 * (n : ℝ)) ∉ Sᶜ := fun hc ↦
        hc (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨h, Set.mem_singleton _⟩⟩)
      rw [Set.indicator_of_notMem hmem, mul_zero]
    · rw [twoPointNegWeight, ite_eq_right h, ENNReal.ofReal_zero, zero_mul]

private theorem toJordanDecomposition_twoPointQuasiLevy :
    twoPointQuasiLevy.toJordanDecomposition.posPart = twoPointQuasiLevyPos ∧
      twoPointQuasiLevy.toJordanDecomposition.negPart = twoPointQuasiLevyNeg := by
  let j : JordanDecomposition ℝ :=
    ⟨twoPointQuasiLevyPos, twoPointQuasiLevyNeg, mutuallySingular_twoPointQuasiLevy⟩
  have heq := SignedMeasure.toJordanDecomposition_eq (s := twoPointQuasiLevy) (j := j) rfl
  exact ⟨congrArg JordanDecomposition.posPart heq, congrArg JordanDecomposition.negPart heq⟩

private theorem twoPointQuasiLevy_singleton_zero : twoPointQuasiLevy {0} = 0 := by
  rw [twoPointQuasiLevy, Measure.toSignedMeasure_sub_apply (measurableSet_singleton 0),
    measureReal_def, measureReal_def]
  have hp : twoPointQuasiLevyPos {0} = 0 := by
    rw [twoPointQuasiLevyPos, Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_zero_iff]
    intro n
    by_cases hn : n = 0
    · simp [twoPointPosWeight, hn]
    · have hne : (2 * (n : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn)
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 0),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  have hn : twoPointQuasiLevyNeg {0} = 0 := by
    rw [twoPointQuasiLevyNeg, Measure.sum_apply _ (measurableSet_singleton 0), tsum_eq_zero_iff]
    intro n
    by_cases hn0 : n = 0
    · simp [twoPointNegWeight, hn0]
    · have hne : (2 * (n : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hn0)
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 0),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  simp [hp, hn]

private theorem twoPointQuasiLevy_singleton_four : twoPointQuasiLevy {4} = -(1 / 18 : ℝ) := by
  rw [twoPointQuasiLevy, Measure.toSignedMeasure_sub_apply (measurableSet_singleton 4),
    measureReal_def, measureReal_def]
  have hp : twoPointQuasiLevyPos {4} = 0 := by
    rw [twoPointQuasiLevyPos, Measure.sum_apply _ (measurableSet_singleton 4), tsum_eq_zero_iff]
    intro n
    by_cases hn2 : n = 2
    · subst hn2; simp [twoPointPosWeight]
    · have hne : (2 * (n : ℝ)) ≠ 4 := fun h ↦ hn2 (by exact_mod_cast (by linarith : (n : ℝ) = 2))
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 4),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero]
  have hn : twoPointQuasiLevyNeg {4} = ENNReal.ofReal (1 / 18 : ℝ) := by
    rw [twoPointQuasiLevyNeg, Measure.sum_apply _ (measurableSet_singleton 4),
      tsum_eq_single 2 (fun n hn2 ↦ by
        have hne : (2 * (n : ℝ)) ≠ 4 := fun h ↦ hn2 (by exact_mod_cast (by linarith : (n : ℝ) = 2))
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 4),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne), mul_zero])]
    have hmem : (2 * ((2 : ℕ) : ℝ)) ∈ ({4} : Set ℝ) := by norm_num
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton 4),
      Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    congr 1
    norm_num [twoPointNegWeight]
  rw [hp, hn, ENNReal.toReal_zero, ENNReal.toReal_ofReal (by norm_num)]
  ring

private theorem charFun_twoPointQuasiID_eq_exp_signedFiniteLevyExponent (t : ℝ) :
    charFun twoPointQuasiID t = Complex.exp (signedFiniteLevyExponent 0 twoPointQuasiLevy t) := by
  obtain ⟨hpos, hneg⟩ := toJordanDecomposition_twoPointQuasiLevy
  let w : ℂ := (1 / 3 : ℂ) * Complex.exp (2 * (t : ℂ) * Complex.I)
  have hw_norm : ‖w‖ < 1 := by
    have hexp_norm : ‖Complex.exp (2 * (t : ℂ) * Complex.I)‖ = 1 := by
      have hcast : 2 * (t : ℂ) * Complex.I = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hcast, Complex.norm_exp_ofReal_mul_I]
    dsimp only [w]
    rw [norm_mul, hexp_norm, mul_one]
    norm_num
  have hlog1 := Complex.hasSum_taylorSeries_log hw_norm
  have hlog0 := Complex.hasSum_taylorSeries_log (z := (1 / 3 : ℂ)) (by norm_num)
  have hsub := hlog1.sub hlog0
  have hexp_eval : signedFiniteLevyExponent 0 twoPointQuasiLevy t =
      Complex.log (1 + w) - Complex.log (1 + (1 / 3 : ℂ)) := by
    rw [signedFiniteLevyExponent_def, hpos, hneg, inner_zero_left, Complex.ofReal_zero, mul_zero,
      zero_add, twoPointQuasiLevyPos, twoPointQuasiLevyNeg,
      integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
      integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
    have hs_pos : Summable fun n : ℕ ↦
        (ENNReal.ofReal (twoPointPosWeight n)).toReal •
          (Complex.exp (Complex.I * (⟪t, (2 * (n : ℝ))⟫_ℝ : ℂ)) - 1) := by
      refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_twoPointPosWeight.mul_right 2)
      have hnn : 0 ≤ twoPointPosWeight n := by unfold twoPointPosWeight; split_ifs <;> positivity
      rw [ENNReal.toReal_ofReal hnn, norm_smul, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (norm_exp_I_inner_sub_one_le_two t _) hnn
    have hs_neg : Summable fun n : ℕ ↦
        (ENNReal.ofReal (twoPointNegWeight n)).toReal •
          (Complex.exp (Complex.I * (⟪t, (2 * (n : ℝ))⟫_ℝ : ℂ)) - 1) := by
      refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (summable_twoPointNegWeight.mul_right 2)
      have hnn : 0 ≤ twoPointNegWeight n := by unfold twoPointNegWeight; split_ifs <;> positivity
      rw [ENNReal.toReal_ofReal hnn, norm_smul, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (norm_exp_I_inner_sub_one_le_two t _) hnn
    rw [← hs_pos.tsum_sub hs_neg, ← hsub.tsum_eq]
    refine tsum_congr fun n ↦ ?_
    have hnn_p : 0 ≤ twoPointPosWeight n := by unfold twoPointPosWeight; split_ifs <;> positivity
    have hnn_n : 0 ≤ twoPointNegWeight n := by unfold twoPointNegWeight; split_ifs <;> positivity
    rw [ENNReal.toReal_ofReal hnn_p, ENNReal.toReal_ofReal hnn_n,
      Complex.real_smul, Complex.real_smul, ← sub_mul]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [twoPointPosWeight, twoPointNegWeight]
    · have hw_pow : w ^ n = (1 / (3 : ℂ) ^ n) *
          Complex.exp (Complex.I * (⟪t, (2 * (n : ℝ))⟫_ℝ : ℂ)) := by
        dsimp only [w]
        rw [mul_pow, one_div_pow, ← Complex.exp_natCast_mul, RCLike.inner_apply, conj_trivial]
        congr 2
        push_cast
        ring
      rw [hw_pow, one_div_pow]
      by_cases hev : Even n
      · have hsign : (-1 : ℂ) ^ (n + 1) = -1 := Odd.neg_one_pow hev.add_one
        have hnot : ¬ (n ≠ 0 ∧ ¬ Even n) := fun hc ↦ hc.2 hev
        rw [twoPointPosWeight, twoPointNegWeight, ite_eq_right hnot,
          ite_eq_left ⟨hn0, hev⟩, hsign]
        push_cast
        ring
      · have hsign : (-1 : ℂ) ^ (n + 1) = 1 :=
          Even.neg_one_pow ((Nat.not_even_iff_odd.mp hev).add_odd odd_one)
        have hnot : ¬ (n ≠ 0 ∧ Even n) := fun hc ↦ hev hc.2
        rw [twoPointPosWeight, twoPointNegWeight, ite_eq_left ⟨hn0, hev⟩,
          ite_eq_right hnot, hsign]
        push_cast
        ring
  have h1w_ne : 1 + w ≠ 0 := by
    intro h0
    have : ‖w‖ = 1 := by
      have hw1 : w = -1 := eq_neg_of_add_eq_zero_right h0
      simp [hw1]
    linarith
  rw [hexp_eval, Complex.exp_sub, Complex.exp_log h1w_ne,
    Complex.exp_log (by norm_num : (1 : ℂ) + 1 / 3 ≠ 0), charFun_twoPointQuasiID]
  dsimp only [w]
  ring

/-- The characteristic function of `twoPointQuasiID` is the pointwise quotient of the
characteristic functions of two infinitely divisible distributions on `ℝ`. -/
theorem exists_isInfinitelyDivisible_charFun_twoPointQuasiID_eq_div :
    ∃ μ₁ μ₂ : Measure ℝ,
      IsInfinitelyDivisible μ₁ ∧ IsInfinitelyDivisible μ₂ ∧
        ∀ t : ℝ, charFun twoPointQuasiID t = charFun μ₁ t / charFun μ₂ t :=
  exists_isInfinitelyDivisible_charFun_eq_div_of_signedFiniteLevyExponent
    charFun_twoPointQuasiID_eq_exp_signedFiniteLevyExponent

/-- `twoPointQuasiID` is **not** infinitely divisible, despite having a nowhere-vanishing
characteristic function that factors as a quotient of infinitely divisible characteristic
functions. -/
theorem not_isInfinitelyDivisible_twoPointQuasiID :
    ¬ IsInfinitelyDivisible twoPointQuasiID := by
  intro hid
  have hnonneg := nonneg_of_isInfinitelyDivisible_signedFiniteLevyExponent hid
    twoPointQuasiLevy_singleton_zero charFun_twoPointQuasiID_eq_exp_signedFiniteLevyExponent
    (measurableSet_singleton (4 : ℝ))
  rw [twoPointQuasiLevy_singleton_four] at hnonneg
  norm_num at hnonneg

end CharFunQuotientAndWitness

end PaperLib.ProbabilityTheory
