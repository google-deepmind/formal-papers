module

public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Tails

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Probability.Independence.CharacteristicFunction
import PaperLib.MeasureTheory.Function.ValleePoussin
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.LevyKhintchine
import TauCeti.Probability.Distributions.Stable.SmallJump.Basic

/-!
# Multivariate Stable Distributions and Spectral Representations

This module develops multivariate $\alpha$-stable distributions ($\alpha \in (0, 2)$) on a
finite-dimensional real inner product space $E$, following Samorodnitsky and Taqqu (1994,
Chapters 1–2); Nolan's subspace absolute continuity and spectral Gram determinant criteria live
in `PaperLib.Probability.Distributions.StableDensity`:

1. **Two-sided stable tail constant** (`ProbabilityTheory.twoSidedStableTailConst`): the common
   normalization $2 C_\alpha = 2 \Gamma(\alpha)\sin(\pi\alpha/2)/\pi$ (equal to $2/\pi$ for
   $\alpha = 1$ and $(1-\alpha)/(\Gamma(2-\alpha)\cos(\pi\alpha/2))$ for $\alpha \neq 1$),
   governing two-sided symmetric stable tail asymptotics.
2. **Spectral measures and multivariate stable exponents**
   (`ProbabilityTheory.IsAmbientSpectralMeasure`,
   `ProbabilityTheory.IsSymmetricAmbientSpectralMeasure`,
   `ProbabilityTheory.multivariateStableExponent`): finite Borel measures supported on the unit
   sphere $S_E = \{s \in E : \|s\| = 1\}$, symmetric spectral measures, linearity in $\Gamma$,
   real-part formula, vanishing imaginary part under symmetry, continuity on $E$, and scaling.
3. **Construction and properties of `ProbabilityTheory.multivariateStableMeasure`**: realized on
   $\mathbb{R}^d$ via an orthonormal isomorphism `E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` and the
   Lévy–Khintchine semigroup of the radial–spherical product measure
   `stableLevyMeasure α 1 ×ˢ Γ` with exact drift compensation, proving the characteristic
   function formula, uniqueness, convolution additivity, strict stability under
   $\alpha \neq 1 \lor \int s\,\mathrm{d}\Gamma(s) = 0$, and the Lévy continuity theorem bridge.

## Main declarations

* `ProbabilityTheory.twoSidedStableTailConst`, `ProbabilityTheory.twoSidedStableTailConst_pos`,
  `ProbabilityTheory.twoSidedStableTailConst_one`,
  `ProbabilityTheory.twoSidedStableTailConst_eq_div_gamma_cos`,
  `ProbabilityTheory.tendsto_rpow_mul_stableMeasure_abs_gt`.
* `ProbabilityTheory.IsAmbientSpectralMeasure`,
  `ProbabilityTheory.IsSymmetricAmbientSpectralMeasure`,
  `ProbabilityTheory.multivariateStableExponent`, `ProbabilityTheory.multivariateStableExponent_re`,
  `ProbabilityTheory.multivariateStableExponent_of_isSymmetric`,
  `ProbabilityTheory.continuous_multivariateStableExponent`,
  `ProbabilityTheory.multivariateStableExponent_smul_arg`.
* `ProbabilityTheory.multivariateStableMeasure`,
  `ProbabilityTheory.charFun_multivariateStableMeasure`,
  `ProbabilityTheory.eq_multivariateStableMeasure_of_charFun`,
  `ProbabilityTheory.multivariateStableMeasure_conv`,
  `ProbabilityTheory.IndepFun.hasLaw_add_multivariateStableMeasure`,
  `ProbabilityTheory.iIndepFun.hasLaw_sum_multivariateStableMeasure`,
  `ProbabilityTheory.iIndepFun.hasLaw_inv_rpow_smul_sum_multivariateStableMeasure`,
  `ProbabilityTheory.iIndepFun.identDistrib_sum_multivariateStableMeasure`,
  `ProbabilityTheory.tendstoInDistribution_of_tendsto_charFun_multivariateStable`.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Two-sided stable tail constant -/

section TwoSidedTailConstant

/-- The two-sided $\alpha$-stable power-law tail constant
`2 * TauCeti.Probability.stableTailConstant α = 2 * Γ(α) * sin(πα / 2) / π`. -/
def twoSidedStableTailConst (α : ℝ) : ℝ :=
  2 * TauCeti.Probability.stableTailConstant α

/-- Defining equation for `ProbabilityTheory.twoSidedStableTailConst`. -/
theorem twoSidedStableTailConst_def (α : ℝ) :
    twoSidedStableTailConst α = 2 * TauCeti.Probability.stableTailConstant α := by
  rw [twoSidedStableTailConst]

/-- Positivity of the two-sided stable tail constant for `α ∈ (0, 2)`. -/
theorem twoSidedStableTailConst_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    0 < twoSidedStableTailConst α := by
  rw [twoSidedStableTailConst_def]
  exact mul_pos two_pos (TauCeti.Probability.stableTailConstant_pos hα)

/-- Value of the two-sided stable tail constant at Cauchy index `α = 1`. -/
@[simp]
theorem twoSidedStableTailConst_one : twoSidedStableTailConst 1 = 2 / Real.pi := by
  rw [twoSidedStableTailConst_def, TauCeti.Probability.stableTailConstant_def]
  simp [Real.Gamma_one]
  ring

/-- Alternative Gamma–cosine formula `(1 - α) / (Γ(2 - α) * cos(πα / 2))` for the two-sided
stable tail constant when `α ∈ (0, 2)` and `α ≠ 1`. -/
theorem twoSidedStableTailConst_eq_div_gamma_cos {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (hα1 : α ≠ 1) :
    twoSidedStableTailConst α =
      (1 - α) / (Real.Gamma (2 - α) * Real.cos (Real.pi * α / 2)) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hG1 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 : ℝ) - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α]
  have hrefl : Real.Gamma α * Real.Gamma (1 - α) = Real.pi / Real.sin (Real.pi * α) :=
    Real.Gamma_mul_Gamma_one_sub α
  have hsin2 : Real.sin (Real.pi * α) =
      2 * Real.sin (Real.pi * α / 2) * Real.cos (Real.pi * α / 2) := by
    have h := Real.sin_two_mul (Real.pi * α / 2)
    rwa [show 2 * (Real.pi * α / 2) = Real.pi * α by ring] at h
  have hsin_half : Real.sin (Real.pi * α / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hα.1])
      (by nlinarith [Real.pi_pos, hα.2])).ne'
  have hcos_half : Real.cos (Real.pi * α / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hα.1],
        by nlinarith [Real.pi_pos, hlt]⟩).ne'
    · exact (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos, hgt])
        (by nlinarith [Real.pi_pos, hα.2])).ne
  have hsin_full : Real.sin (Real.pi * α) ≠ 0 := by
    rw [hsin2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hsin_half) hcos_half
  have hG_one_sub : Real.Gamma (1 - α) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrefl
    exact div_ne_zero Real.pi_ne_zero hsin_full hrefl.symm
  rw [twoSidedStableTailConst_def, TauCeti.Probability.stableTailConstant_def, hG1]
  have hGa : Real.Gamma α = Real.pi / (Real.sin (Real.pi * α) * Real.Gamma (1 - α)) :=
    (eq_div_iff (mul_ne_zero hsin_full hG_one_sub)).mpr <| by
      calc Real.Gamma α * (Real.sin (Real.pi * α) * Real.Gamma (1 - α))
          = (Real.Gamma α * Real.Gamma (1 - α)) * Real.sin (Real.pi * α) := by ring
        _ = (Real.pi / Real.sin (Real.pi * α)) * Real.sin (Real.pi * α) := by rw [hrefl]
        _ = Real.pi := div_mul_cancel₀ _ hsin_full
  rw [hGa, hsin2]
  field_simp [Real.pi_ne_zero, hsin_half, hcos_half, hG_one_sub, h1α]

/-- Two-sided power-law tail asymptotic for the standard symmetric `α`-stable law on `ℝ`:
`x ^ α * P(|X| > x) → twoSidedStableTailConst α` as `x → ∞`. -/
theorem tendsto_rpow_mul_stableMeasure_abs_gt {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    Tendsto
      (fun x : ℝ ↦
        x ^ α * (TauCeti.Probability.stableMeasure α 0 1 0).real {y | x < |y|})
      atTop (𝓝 (twoSidedStableTailConst α)) := by
  have hpos := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Ioi (β := 0) (s := 1)
    (m := 0) hα (by norm_num)
  have hneg := TauCeti.Probability.tendsto_rpow_mul_stableMeasure_real_Iio_neg (β := 0) (s := 1)
    (m := 0) hα (by norm_num)
  simp only [NNReal.coe_one, Real.one_rpow, mul_one, add_zero, sub_zero] at hpos hneg
  have hsum := hpos.add hneg
  rw [← two_mul, ← twoSidedStableTailConst_def] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hset : {y : ℝ | x < |y|} = Set.Ioi x ∪ Set.Iio (-x) := by
    ext y
    simp [lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi x) (Set.Iio (-x)) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [Set.mem_Ioi.mp hy1, Set.mem_Iio.mp hy2]
  rw [hset, measureReal_union hdisj measurableSet_Iio, mul_add]

end TwoSidedTailConstant

/-! ### Spectral measures and multivariate stable characteristic exponents -/

section SpectralMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A Borel measure `Γ` on a normed space `E` is a **spectral measure** if it is finite and
concentrated on the unit sphere `Metric.sphere (0 : E) 1`. -/
def IsAmbientSpectralMeasure (Γ : Measure E) : Prop :=
  IsFiniteMeasure Γ ∧ Γ (Metric.sphere (0 : E) 1)ᶜ = 0

/-- Defining equivalence for `ProbabilityTheory.IsAmbientSpectralMeasure`. -/
theorem isAmbientSpectralMeasure_def {Γ : Measure E} :
    IsAmbientSpectralMeasure Γ ↔ IsFiniteMeasure Γ ∧ Γ (Metric.sphere (0 : E) 1)ᶜ = 0 := by
  rw [IsAmbientSpectralMeasure]

/-- Characterization of `ProbabilityTheory.IsAmbientSpectralMeasure`. -/
@[simp, grind =]
theorem isAmbientSpectralMeasure_iff {Γ : Measure E} :
    IsAmbientSpectralMeasure Γ ↔ IsFiniteMeasure Γ ∧ Γ (Metric.sphere (0 : E) 1)ᶜ = 0 := by
  rw [IsAmbientSpectralMeasure]

/-- A spectral measure is finite. -/
theorem IsAmbientSpectralMeasure.isFiniteMeasure {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    IsFiniteMeasure Γ :=
  (isAmbientSpectralMeasure_def.mp hΓ).1

/-- A spectral measure gives zero mass to the complement of the unit sphere. -/
theorem IsAmbientSpectralMeasure.measure_compl_sphere {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) :
    Γ (Metric.sphere (0 : E) 1)ᶜ = 0 :=
  (isAmbientSpectralMeasure_def.mp hΓ).2

/-- Almost every point under a spectral measure has unit norm. -/
theorem IsAmbientSpectralMeasure.ae_norm_eq_one {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) :
    ∀ᵐ s ∂Γ, ‖s‖ = 1 := by
  rw [ae_iff]
  convert hΓ.measure_compl_sphere using 2
  ext s
  simp

/-- The zero measure is a spectral measure. -/
theorem isAmbientSpectralMeasure_zero : IsAmbientSpectralMeasure (0 : Measure E) :=
  ⟨inferInstance, by simp⟩

/-- The sum of two spectral measures is a spectral measure. -/
theorem IsAmbientSpectralMeasure.add {Γ₁ Γ₂ : Measure E} (h₁ : IsAmbientSpectralMeasure Γ₁)
    (h₂ : IsAmbientSpectralMeasure Γ₂) : IsAmbientSpectralMeasure (Γ₁ + Γ₂) := by
  have := h₁.isFiniteMeasure
  have := h₂.isFiniteMeasure
  exact ⟨inferInstance, by simp [h₁.measure_compl_sphere, h₂.measure_compl_sphere]⟩

/-- Scaling a spectral measure by a nonnegative real constant gives a spectral measure. -/
theorem IsAmbientSpectralMeasure.smul {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (c : ℝ≥0) :
    IsAmbientSpectralMeasure ((c : ℝ≥0∞) • Γ) := by
  have hfin : IsFiniteMeasure ((c : ℝ≥0∞) • Γ) :=
    ⟨by simpa using ENNReal.mul_lt_top ENNReal.coe_lt_top hΓ.isFiniteMeasure.measure_univ_lt_top⟩
  exact ⟨hfin, by simp [hΓ.measure_compl_sphere]⟩

/-- A Dirac mass at a unit vector is a spectral measure. -/
theorem isAmbientSpectralMeasure_dirac [OpensMeasurableSpace E] {s : E} (hs : ‖s‖ = 1) :
    IsAmbientSpectralMeasure (Measure.dirac s) := by
  refine ⟨inferInstance, ?_⟩
  have hnot : s ∉ (Metric.sphere (0 : E) 1)ᶜ := by
    simpa [Metric.mem_sphere, dist_zero_right] using hs
  rw [Measure.dirac_apply' s Metric.isClosed_sphere.measurableSet.compl,
    Set.indicator_of_notMem hnot]

/-- Normalized Dirac spectral measure supported at `‖v‖⁻¹ • v` (or `0` when `v = 0`). -/
theorem isAmbientSpectralMeasure_unitDirac [OpensMeasurableSpace E] [NormedSpace ℝ E]
    [DecidablePred (· = (0 : E))] (v : E) :
    IsAmbientSpectralMeasure (if v = 0 then 0 else Measure.dirac (‖v‖⁻¹ • v)) := by
  split_ifs with hv
  · exact isAmbientSpectralMeasure_zero
  · refine isAmbientSpectralMeasure_dirac ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- A spectral measure `Γ` is **symmetric** if it is invariant under negation `s ↦ -s`. -/
def IsSymmetricAmbientSpectralMeasure (Γ : Measure E) : Prop :=
  IsAmbientSpectralMeasure Γ ∧ Γ.map Neg.neg = Γ

/-- Defining equivalence for `ProbabilityTheory.IsSymmetricAmbientSpectralMeasure`. -/
theorem isSymmetricAmbientSpectralMeasure_def {Γ : Measure E} :
    IsSymmetricAmbientSpectralMeasure Γ ↔ IsAmbientSpectralMeasure Γ ∧ Γ.map Neg.neg = Γ := by
  rw [IsSymmetricAmbientSpectralMeasure]

/-- Characterization of `ProbabilityTheory.IsSymmetricAmbientSpectralMeasure`. -/
@[simp, grind =]
theorem isSymmetricAmbientSpectralMeasure_iff {Γ : Measure E} :
    IsSymmetricAmbientSpectralMeasure Γ ↔ IsAmbientSpectralMeasure Γ ∧ Γ.map Neg.neg = Γ := by
  rw [IsSymmetricAmbientSpectralMeasure]

/-- A symmetric spectral measure is in particular a spectral measure. -/
theorem IsSymmetricAmbientSpectralMeasure.isAmbientSpectralMeasure {Γ : Measure E}
    (hΓ : IsSymmetricAmbientSpectralMeasure Γ) : IsAmbientSpectralMeasure Γ :=
  (isSymmetricAmbientSpectralMeasure_def.mp hΓ).1

/-- Negation invariance of a symmetric spectral measure. -/
theorem IsSymmetricAmbientSpectralMeasure.map_neg {Γ : Measure E}
    (hΓ : IsSymmetricAmbientSpectralMeasure Γ) : Γ.map Neg.neg = Γ :=
  (isSymmetricAmbientSpectralMeasure_def.mp hΓ).2

/-- The zero measure is a symmetric spectral measure. -/
theorem isSymmetricAmbientSpectralMeasure_zero :
    IsSymmetricAmbientSpectralMeasure (0 : Measure E) :=
  ⟨isAmbientSpectralMeasure_zero, by simp⟩

/-- The sum of two symmetric spectral measures is symmetric. -/
theorem IsSymmetricAmbientSpectralMeasure.add [MeasurableNeg E] {Γ₁ Γ₂ : Measure E}
    (h₁ : IsSymmetricAmbientSpectralMeasure Γ₁) (h₂ : IsSymmetricAmbientSpectralMeasure Γ₂) :
    IsSymmetricAmbientSpectralMeasure (Γ₁ + Γ₂) := by
  refine ⟨h₁.isAmbientSpectralMeasure.add h₂.isAmbientSpectralMeasure, ?_⟩
  rw [Measure.map_add _ _ measurable_neg, h₁.map_neg, h₂.map_neg]

/-- Scaling a symmetric spectral measure by a nonnegative real constant preserves symmetry. -/
theorem IsSymmetricAmbientSpectralMeasure.smul [MeasurableNeg E] {Γ : Measure E}
    (hΓ : IsSymmetricAmbientSpectralMeasure Γ) (c : ℝ≥0) :
    IsSymmetricAmbientSpectralMeasure ((c : ℝ≥0∞) • Γ) :=
  ⟨hΓ.isAmbientSpectralMeasure.smul c,
    by rw [Measure.map_smul (c : ℝ≥0∞) measurable_neg.aemeasurable, hΓ.map_neg]⟩

/-- A symmetric Dirac pair `δ_s + δ_{-s}` at a unit vector `s` is a symmetric spectral measure. -/
theorem isSymmetricAmbientSpectralMeasure_dirac_add_neg [OpensMeasurableSpace E] [MeasurableNeg E]
    {s : E} (hs : ‖s‖ = 1) :
    IsSymmetricAmbientSpectralMeasure (Measure.dirac s + Measure.dirac (-s)) := by
  refine ⟨(isAmbientSpectralMeasure_dirac hs).add
    (isAmbientSpectralMeasure_dirac (by simpa using hs)), ?_⟩
  rw [Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg s,
    Measure.map_dirac' measurable_neg (-s), neg_neg, add_comm]

/-- Normalized symmetric Dirac pair at `±(‖v‖⁻¹ • v)` (or `0` when `v = 0`). -/
theorem isSymmetricAmbientSpectralMeasure_unitDiracPair [OpensMeasurableSpace E] [NormedSpace ℝ E]
    [MeasurableNeg E] [DecidablePred (· = (0 : E))] (v : E) :
    IsSymmetricAmbientSpectralMeasure
      (if v = 0 then 0
      else Measure.dirac (‖v‖⁻¹ • v) + Measure.dirac (-(‖v‖⁻¹ • v))) := by
  split_ifs with hv
  · exact isSymmetricAmbientSpectralMeasure_zero
  · refine isSymmetricAmbientSpectralMeasure_dirac_add_neg ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- A symmetric spectral measure has zero barycenter `∫ s, s ∂Γ = 0`. -/
theorem IsSymmetricAmbientSpectralMeasure.integral_id_eq_zero [NormedSpace ℝ E]
    [SecondCountableTopology E] [BorelSpace E] {Γ : Measure E}
    (hΓ : IsSymmetricAmbientSpectralMeasure Γ) : ∫ s, s ∂Γ = 0 := by
  have := hΓ.isAmbientSpectralMeasure.isFiniteMeasure
  have hint : Integrable (fun s : E ↦ s) Γ := by
    refine (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id ?_
    filter_upwards [hΓ.isAmbientSpectralMeasure.ae_norm_eq_one] with s hs
    exact hs.le
  have hneg : ∫ s, s ∂Γ = -∫ s, s ∂Γ := by
    calc ∫ s, s ∂Γ
        = ∫ s, s ∂(Γ.map Neg.neg) := by rw [hΓ.map_neg]
      _ = ∫ s, -s ∂Γ := integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
      _ = -∫ s, s ∂Γ := integral_neg _
  have hsum : (2 : ℝ) • ∫ s, s ∂Γ = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg
  exact (smul_eq_zero_iff_right (two_ne_zero : (2 : ℝ) ≠ 0)).mp hsum

end SpectralMeasure

section Exponent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def stableExponentIntegrand (α : ℝ) (u s : E) : ℂ :=
  if α = 1 then
    ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) *
      (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
        (Real.log |⟪u, s⟫_ℝ| : ℂ))
  else
    ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))

private lemma abs_mul_sign (t : ℝ) : |t| * Real.sign t = t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [abs_of_neg ht, Real.sign_of_neg ht]; ring
  · simp
  · rw [abs_of_pos ht, Real.sign_of_pos ht, mul_one]

private lemma stableExponentIntegrand_one (u s : E) :
    stableExponentIntegrand 1 u s =
      ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) +
        Complex.I * ((2 / Real.pi : ℝ) : ℂ) * ((⟪u, s⟫_ℝ * Real.log |⟪u, s⟫_ℝ| : ℝ) : ℂ) := by
  simp only [stableExponentIntegrand, ↓reduceIte]
  have hmul : ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) = (⟪u, s⟫_ℝ : ℂ) := by
    rw [← Complex.ofReal_mul, abs_mul_sign]
  have h2pi : (2 / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [h2pi]
  calc
    ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) *
        (1 + Complex.I * ((2 / Real.pi : ℝ) : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
          (Real.log |⟪u, s⟫_ℝ| : ℂ))
      = ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) +
          Complex.I * ((2 / Real.pi : ℝ) : ℂ) *
            (((|⟪u, s⟫_ℝ| : ℝ) : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ)) *
            (Real.log |⟪u, s⟫_ℝ| : ℂ) := by ring
    _ = ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) +
          Complex.I * ((2 / Real.pi : ℝ) : ℂ) *
            ((⟪u, s⟫_ℝ : ℂ) * (Real.log |⟪u, s⟫_ℝ| : ℂ)) := by rw [hmul]; ring
    _ = ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) +
          Complex.I * ((2 / Real.pi : ℝ) : ℂ) * ((⟪u, s⟫_ℝ * Real.log |⟪u, s⟫_ℝ| : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul]

private lemma stableExponentIntegrand_re (α : ℝ) (u s : E) :
    (stableExponentIntegrand α u s).re = |⟪u, s⟫_ℝ| ^ α := by
  by_cases hα1 : α = 1
  · subst hα1
    rw [stableExponentIntegrand_one, Real.rpow_one, mul_assoc Complex.I, ← Complex.ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
  · simp only [stableExponentIntegrand, hα1, ↓reduceIte, mul_sub, mul_one]
    have him : ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) *
        (Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) =
        Complex.I * (((|⟪u, s⟫_ℝ| ^ α * Real.sign ⟪u, s⟫_ℝ *
          Real.tan (Real.pi * α / 2) : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_mul]; ring
    rw [him]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero]

private lemma continuous_sign_mul_abs_rpow {α : ℝ} (hα : 0 < α) :
    Continuous (fun t : ℝ ↦ Real.sign t * |t| ^ α) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · have hev : (fun t ↦ -|t| ^ α) =ᶠ[𝓝 t₀] (fun t ↦ Real.sign t * |t| ^ α) := by
      filter_upwards [eventually_lt_nhds ht₀] with t ht
      rw [Real.sign_of_neg ht, neg_one_mul]
    exact ContinuousAt.congr ((continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).neg.continuousAt) hev
  · have htend : Tendsto (fun t : ℝ ↦ Real.sign t * |t| ^ α) (𝓝 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (g := fun t : ℝ ↦ |t| ^ α) (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_)
      · rcases Real.sign_apply_eq t with h | h | h
        · rw [h]; simp only [neg_one_mul, norm_neg, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α), le_rfl]
        · rw [h]; simp only [zero_mul, norm_zero, Real.rpow_nonneg (abs_nonneg t) α]
        · rw [h]; simp only [one_mul, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α), le_rfl]
      · simpa [Real.zero_rpow hα.ne'] using
          ((continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).continuousAt (x := 0)).tendsto
    simpa [ContinuousAt] using htend
  · have hev : (fun t ↦ |t| ^ α) =ᶠ[𝓝 t₀] (fun t ↦ Real.sign t * |t| ^ α) := by
      filter_upwards [eventually_gt_nhds ht₀] with t ht
      rw [Real.sign_of_pos ht, one_mul]
    exact ContinuousAt.congr ((continuous_abs.rpow_const fun _ ↦ Or.inr hα.le).continuousAt) hev

private def stableExponentProfile (α : ℝ) (t : ℝ) : ℂ :=
  if α = 1 then
    ((|t| : ℝ) : ℂ) + Complex.I * ((2 / Real.pi : ℝ) : ℂ) * ((t * Real.log |t| : ℝ) : ℂ)
  else
    ((|t| ^ α : ℝ) : ℂ) -
      Complex.I * ((Real.sign t * |t| ^ α * Real.tan (Real.pi * α / 2) : ℝ) : ℂ)

private lemma stableExponentIntegrand_eq_profile (α : ℝ) (u s : E) :
    stableExponentIntegrand α u s = stableExponentProfile α ⟪u, s⟫_ℝ := by
  by_cases hα1 : α = 1
  · subst hα1; simpa [stableExponentProfile] using stableExponentIntegrand_one u s
  · simp only [stableExponentIntegrand, stableExponentProfile, hα1, ↓reduceIte,
      Complex.ofReal_mul]; ring

private lemma continuous_stableExponentProfile {α : ℝ} (hα : 0 < α) :
    Continuous (stableExponentProfile α) := by
  by_cases hα1 : α = 1
  · subst hα1
    have hmulLog : Continuous (fun t : ℝ ↦ t * Real.log |t|) := by
      simpa only [Real.log_abs] using Real.continuous_mul_log
    have hg : stableExponentProfile 1 = fun t : ℝ ↦
        ((|t| : ℝ) : ℂ) + Complex.I * ((2 / Real.pi : ℝ) : ℂ) * ((t * Real.log |t| : ℝ) : ℂ) := by
      ext t; simp [stableExponentProfile]
    rw [hg]
    exact (Complex.continuous_ofReal.comp continuous_abs).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hmulLog))
  · have hg : stableExponentProfile α = fun t : ℝ ↦
        ((|t| ^ α : ℝ) : ℂ) -
          Complex.I * ((Real.sign t * |t| ^ α * Real.tan (Real.pi * α / 2) : ℝ) : ℂ) := by
      ext t; simp [stableExponentProfile, hα1]
    rw [hg]
    exact (Complex.continuous_ofReal.comp
      (continuous_abs.rpow_const fun _ ↦ Or.inr hα.le)).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_sign_mul_abs_rpow hα).mul continuous_const)))

private lemma continuous_stableExponentIntegrand {α : ℝ} (hα : 0 < α) :
    Continuous (fun p : E × E ↦ stableExponentIntegrand α p.1 p.2) := by
  simp_rw [stableExponentIntegrand_eq_profile]
  exact (continuous_stableExponentProfile hα).comp continuous_inner

private lemma norm_stableExponentIntegrand_bound {α : ℝ} (hα : 0 < α) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, ∀ u s : E, ‖u‖ ≤ R → ‖s‖ = 1 → ‖stableExponentIntegrand α u s‖ ≤ C := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, neg_nonpos.mpr hR, hR⟩ : Set.Nonempty (Set.Icc (-R) R))
    (continuous_stableExponentProfile hα).norm.continuousOn
  refine ⟨‖stableExponentProfile α t₀‖, fun u s hu hs ↦ ?_⟩
  rw [stableExponentIntegrand_eq_profile]
  refine ht₀ (abs_le.mp ?_)
  calc |⟪u, s⟫_ℝ| ≤ ‖u‖ * ‖s‖ := abs_real_inner_le_norm u s
    _ = ‖u‖ := by rw [hs, mul_one]
    _ ≤ R := hu

section ExponentMeasure

variable [MeasurableSpace E]

/-- The multivariate $\alpha$-stable characteristic exponent `Ψ_{α,Γ}(u)` with zero shift on a real
inner product space `E`, following Samorodnitsky and Taqqu (1994, Theorem 2.3.1):
for `α ≠ 1`, `-∫ |⟪u, s⟫|^α (1 - i sign⟪u, s⟫ tan(πα/2)) dΓ(s)`, and for `α = 1`,
`-∫ |⟪u, s⟫| (1 + i (2/π) sign⟪u, s⟫ log|⟪u, s⟫|) dΓ(s)`. -/
def multivariateStableExponent (α : ℝ) (Γ : Measure E) (u : E) : ℂ :=
  if α = 1 then
    -∫ s, ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) *
      (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
        (Real.log |⟪u, s⟫_ℝ| : ℂ)) ∂Γ
  else
    -∫ s, ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) *
      (1 - Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) ∂Γ

/-- Defining equation for `ProbabilityTheory.multivariateStableExponent`. -/
theorem multivariateStableExponent_def (α : ℝ) (Γ : Measure E) (u : E) :
    multivariateStableExponent α Γ u =
      if α = 1 then
        -∫ s, ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) *
          (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
            (Real.log |⟪u, s⟫_ℝ| : ℂ)) ∂Γ
      else
        -∫ s, ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
            (Real.tan (Real.pi * α / 2) : ℂ)) ∂Γ := by
  rw [multivariateStableExponent]

private lemma multivariateStableExponent_eq_neg_integral (α : ℝ) (Γ : Measure E) (u : E) :
    multivariateStableExponent α Γ u = -∫ s, stableExponentIntegrand α u s ∂Γ := by
  by_cases hα : α = 1 <;>
    simp [multivariateStableExponent_def, stableExponentIntegrand, hα]

/-- Explicit formula for `multivariateStableExponent` at Cauchy index `α = 1`. -/
theorem multivariateStableExponent_one (Γ : Measure E) (u : E) :
    multivariateStableExponent 1 Γ u =
      -∫ s, ((|⟪u, s⟫_ℝ| : ℝ) : ℂ) *
        (1 + Complex.I * (2 / Real.pi : ℂ) * (Real.sign ⟪u, s⟫_ℝ : ℂ) *
          (Real.log |⟪u, s⟫_ℝ| : ℂ)) ∂Γ := by
  simp [multivariateStableExponent_def]

/-- Explicit formula for `multivariateStableExponent` when `α ≠ 1`. -/
theorem multivariateStableExponent_of_ne_one {α : ℝ} (hα : α ≠ 1) (Γ : Measure E) (u : E) :
    multivariateStableExponent α Γ u =
      -∫ s, ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) ∂Γ := by
  simp [multivariateStableExponent_def, hα]

/-- At the zero spectral measure, the stable characteristic exponent vanishes identically. -/
@[simp]
theorem multivariateStableExponent_zero_measure (α : ℝ) (u : E) :
    multivariateStableExponent α (0 : Measure E) u = 0 := by
  by_cases hα : α = 1 <;> simp [multivariateStableExponent_def, hα]

/-- At frequency zero, the stable characteristic exponent vanishes whenever `α > 0`. -/
@[simp]
theorem multivariateStableExponent_zero {α : ℝ} (hα : 0 < α) (Γ : Measure E) :
    multivariateStableExponent α Γ 0 = 0 := by
  by_cases hα1 : α = 1
  · simp [multivariateStableExponent_def, hα1]
  · simp [multivariateStableExponent_def, hα1, Real.zero_rpow hα.ne']

/-- Homogeneity of `multivariateStableExponent` under nonnegative scaling of the spectral
measure `Γ`. -/
theorem multivariateStableExponent_smul_spectral (α : ℝ) (Γ : Measure E) (c : ℝ≥0) (u : E) :
    multivariateStableExponent α ((c : ℝ≥0∞) • Γ) u =
      (c : ℂ) * multivariateStableExponent α Γ u := by
  simp only [multivariateStableExponent_eq_neg_integral, integral_smul_measure,
    ENNReal.coe_toReal, Complex.real_smul]
  ring

section ExponentFiniteDim

variable [BorelSpace E]

private lemma integrable_stableExponentIntegrand {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    Integrable (fun s ↦ stableExponentIntegrand α u s) Γ := by
  have := hΓ.isFiniteMeasure
  obtain ⟨C, hC⟩ := norm_stableExponentIntegrand_bound (E := E) hα ‖u‖ (norm_nonneg u)
  have hcont : Continuous (fun s ↦ stableExponentIntegrand α u s) :=
    (continuous_stableExponentIntegrand (E := E) hα).comp (continuous_const.prodMk continuous_id)
  refine (integrable_const C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hΓ.ae_norm_eq_one] with s hs
  exact hC u s le_rfl hs

private lemma integrable_abs_inner_rpow {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    Integrable (fun s ↦ |⟪u, s⟫_ℝ| ^ α) Γ := by
  have hre : Integrable (fun s ↦ (stableExponentIntegrand α u s).re) Γ :=
    (integrable_stableExponentIntegrand hα hΓ u).re
  simpa only [stableExponentIntegrand_re α u] using hre

/-- The real part of `multivariateStableExponent α Γ u` is `-∫ |⟪u, s⟫| ^ α dΓ(s)`. -/
theorem multivariateStableExponent_re {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    (multivariateStableExponent α Γ u).re = -∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ := by
  rw [multivariateStableExponent_eq_neg_integral, Complex.neg_re,
    ← RCLike.re_to_complex, ← integral_re (integrable_stableExponentIntegrand hα hΓ u)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun s ↦ by
    simpa only [RCLike.re_to_complex] using stableExponentIntegrand_re α u s)

/-- For a symmetric spectral measure `Γ`, the imaginary part of `multivariateStableExponent α Γ u`
vanishes and `multivariateStableExponent α Γ u = -(∫ |⟪u, s⟫| ^ α dΓ(s) : ℝ)`. -/
theorem multivariateStableExponent_of_isSymmetric {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsSymmetricAmbientSpectralMeasure Γ) (u : E) :
    multivariateStableExponent α Γ u = -(∫ s, |⟪u, s⟫_ℝ| ^ α ∂Γ : ℝ) := by
  have hint := integrable_stableExponentIntegrand hα hΓ.isAmbientSpectralMeasure u
  have him_zero : (multivariateStableExponent α Γ u).im = 0 := by
    rw [multivariateStableExponent_eq_neg_integral, Complex.neg_im, neg_eq_zero,
      ← RCLike.im_to_complex, ← integral_im hint]
    have hodd : ∀ s : E,
        RCLike.im (stableExponentIntegrand α u (-s)) =
          -RCLike.im (stableExponentIntegrand α u s) := by
      intro s
      by_cases hα1 : α = 1
      · subst hα1
        simp only [stableExponentIntegrand_one, inner_neg_right, abs_neg, neg_mul]
        rw [mul_assoc Complex.I, ← Complex.ofReal_mul, mul_assoc Complex.I, ← Complex.ofReal_mul]
        simp only [RCLike.im_to_complex, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_zero, one_mul, zero_add]
        ring
      · simp only [stableExponentIntegrand, hα1, ↓reduceIte, inner_neg_right, abs_neg,
          Real.sign_neg, mul_sub, mul_one, Complex.ofReal_neg]
        have h1 : ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) *
            (Complex.I * (-(Real.sign ⟪u, s⟫_ℝ : ℂ)) * (Real.tan (Real.pi * α / 2) : ℂ)) =
            -(Complex.I * (((|⟪u, s⟫_ℝ| ^ α * Real.sign ⟪u, s⟫_ℝ *
              Real.tan (Real.pi * α / 2) : ℝ) : ℂ))) := by
          simp only [Complex.ofReal_mul]; ring
        have h2 : ((|⟪u, s⟫_ℝ| ^ α : ℝ) : ℂ) *
            (Complex.I * (Real.sign ⟪u, s⟫_ℝ : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) =
            Complex.I * (((|⟪u, s⟫_ℝ| ^ α * Real.sign ⟪u, s⟫_ℝ *
              Real.tan (Real.pi * α / 2) : ℝ) : ℂ)) := by
          simp only [Complex.ofReal_mul]; ring
        rw [h1, h2]
        simp only [RCLike.im_to_complex, Complex.sub_im, Complex.ofReal_im, Complex.neg_im,
          Complex.mul_im, Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_zero, one_mul,
          zero_sub, zero_add, neg_neg]
    have haesm : AEStronglyMeasurable
        (fun s : E ↦ RCLike.im (stableExponentIntegrand α u s)) (Γ.map Neg.neg) :=
      (Complex.continuous_im.comp
        ((continuous_stableExponentIntegrand (E := E) hα).comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    have hneg_eq : ∫ s, RCLike.im (stableExponentIntegrand α u s) ∂Γ =
        -∫ s, RCLike.im (stableExponentIntegrand α u s) ∂Γ := by
      calc ∫ s, RCLike.im (stableExponentIntegrand α u s) ∂Γ
          = ∫ s, RCLike.im (stableExponentIntegrand α u s) ∂(Γ.map Neg.neg) := by rw [hΓ.map_neg]
        _ = ∫ s, RCLike.im (stableExponentIntegrand α u (-s)) ∂Γ :=
            integral_map measurable_neg.aemeasurable haesm
        _ = ∫ s, -RCLike.im (stableExponentIntegrand α u s) ∂Γ := by simp_rw [hodd]
        _ = -∫ s, RCLike.im (stableExponentIntegrand α u s) ∂Γ := integral_neg _
    linarith
  exact Complex.ext (by simp [multivariateStableExponent_re hα hΓ.isAmbientSpectralMeasure u])
    (by simp [him_zero])

/-- Additivity of `multivariateStableExponent` in the spectral measure `Γ`. -/
theorem multivariateStableExponent_add {α : ℝ} (hα : 0 < α) {Γ₁ Γ₂ : Measure E}
    (hΓ₁ : IsAmbientSpectralMeasure Γ₁) (hΓ₂ : IsAmbientSpectralMeasure Γ₂) (u : E) :
    multivariateStableExponent α (Γ₁ + Γ₂) u =
      multivariateStableExponent α Γ₁ u + multivariateStableExponent α Γ₂ u := by
  simp only [multivariateStableExponent_eq_neg_integral]
  rw [integral_add_measure (integrable_stableExponentIntegrand hα hΓ₁ u)
    (integrable_stableExponentIntegrand hα hΓ₂ u)]
  ring

/-- Continuity of `u ↦ multivariateStableExponent α Γ u` for all `α > 0` and spectral measures
`Γ`. -/
@[fun_prop]
theorem continuous_multivariateStableExponent {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) : Continuous (multivariateStableExponent α Γ) := by
  have hfun : multivariateStableExponent α Γ = fun u ↦ -∫ s, stableExponentIntegrand α u s ∂Γ :=
    funext (multivariateStableExponent_eq_neg_integral α Γ)
  rw [hfun]
  refine Continuous.neg ?_
  rw [continuous_iff_continuousAt]
  intro u₀
  have := hΓ.isFiniteMeasure
  obtain ⟨C, hC⟩ := norm_stableExponentIntegrand_bound (E := E) hα (‖u₀‖ + 1) (by positivity)
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ C)
    (Eventually.of_forall fun u ↦ (integrable_stableExponentIntegrand hα hΓ u).aestronglyMeasurable)
    (Filter.mem_of_superset (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦ ?_)
    (integrable_const C) ?_
  · filter_upwards [hΓ.ae_norm_eq_one] with s hs
    have hdist : ‖u - u₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    exact hC u s (by linarith [norm_sub_norm_le u u₀]) hs
  · filter_upwards with s
    exact ((continuous_stableExponentIntegrand (E := E) hα).comp
      (continuous_id.prodMk continuous_const)).continuousAt

/-- Scaling of the characteristic exponent under nonnegative scalar multiplication of the
frequency, under the strict-stability condition `α ≠ 1 ∨ ∫ s, s ∂Γ = 0`. -/
theorem multivariateStableExponent_smul_arg [CompleteSpace E] [SecondCountableTopology E]
    {α : ℝ} (hα : 0 < α) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (hstrict : α ≠ 1 ∨ ∫ s, s ∂Γ = 0) {c : ℝ} (hc : 0 ≤ c)
    (u : E) :
    multivariateStableExponent α Γ (c • u) =
      ((c ^ α : ℝ) : ℂ) * multivariateStableExponent α Γ u := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp [Real.zero_rpow hα.ne', multivariateStableExponent_zero hα]
  by_cases hα1 : α = 1
  · subst hα1
    have hcent : ∫ s, s ∂Γ = 0 := hstrict.resolve_left (fun h ↦ h rfl)
    have := hΓ.isFiniteMeasure
    have hint_id : Integrable (fun s : E ↦ s) Γ := by
      refine (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id ?_
      filter_upwards [hΓ.ae_norm_eq_one] with s hs
      exact hs.le
    have hin0 : ∫ s, ⟪u, s⟫_ℝ ∂Γ = 0 := by
      rw [integral_inner hint_id u, hcent, inner_zero_right]
    have hint_in : Integrable (fun s : E ↦ ⟪u, s⟫_ℝ) Γ := by
      refine (integrable_const ‖u‖).mono'
        (continuous_const.inner continuous_id).aestronglyMeasurable ?_
      filter_upwards [hΓ.ae_norm_eq_one] with s hs
      simpa [hs] using abs_real_inner_le_norm u s
    have hlin : ∫ s, (⟪u, s⟫_ℝ : ℂ) ∂Γ = 0 := by
      have hcomp := Complex.ofRealCLM.integral_comp_comm hint_in
      have hre : Complex.ofRealCLM (∫ s, ⟪u, s⟫_ℝ ∂Γ) = 0 := by rw [hin0, map_zero]
      exact hcomp.trans hre
    have hint_base := integrable_stableExponentIntegrand zero_lt_one hΓ u
    have hpw : ∀ s : E, stableExponentIntegrand 1 (c • u) s =
        (c : ℂ) * stableExponentIntegrand 1 u s +
          (Complex.I * ((2 / Real.pi : ℝ) : ℂ) * ((c * Real.log c : ℝ) : ℂ)) *
            (⟪u, s⟫_ℝ : ℂ) := by
      intro s
      rw [stableExponentIntegrand_one, stableExponentIntegrand_one, real_inner_smul_left,
        abs_mul, abs_of_pos hcpos]
      by_cases hus : ⟪u, s⟫_ℝ = 0
      · simp [hus]
      · have hlog : Real.log (c * |⟪u, s⟫_ℝ|) = Real.log c + Real.log |⟪u, s⟫_ℝ| :=
          Real.log_mul hcpos.ne' (abs_pos.mpr hus).ne'
        rw [hlog]
        simp only [Complex.ofReal_add, Complex.ofReal_mul]
        ring
    simp_rw [multivariateStableExponent_eq_neg_integral, hpw]
    have hint1 : Integrable (fun s ↦ (c : ℂ) * stableExponentIntegrand 1 u s) Γ :=
      hint_base.const_mul (c : ℂ)
    have hint2 : Integrable (fun s ↦
        (Complex.I * ((2 / Real.pi : ℝ) : ℂ) * ((c * Real.log c : ℝ) : ℂ)) *
          (⟪u, s⟫_ℝ : ℂ)) Γ :=
      (Complex.ofRealCLM.integrable_comp hint_in).const_mul _
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul, hlin, mul_zero,
      add_zero]
    simp only [Real.rpow_one]
    ring
  · have hsign : ∀ t : ℝ, Real.sign (c * t) = Real.sign t := fun t ↦ by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hcpos ht), Real.sign_of_neg ht]
      · simp
      · rw [Real.sign_of_pos (mul_pos hcpos ht), Real.sign_of_pos ht]
    have hpw : ∀ s : E, stableExponentIntegrand α (c • u) s =
        ((c ^ α : ℝ) : ℂ) * stableExponentIntegrand α u s := by
      intro s
      simp only [stableExponentIntegrand, hα1, ↓reduceIte, real_inner_smul_left, abs_mul,
        abs_of_pos hcpos, Real.mul_rpow hcpos.le (abs_nonneg _), hsign]
      simp only [Complex.ofReal_mul]
      ring
    simp_rw [multivariateStableExponent_eq_neg_integral, hpw, integral_const_mul]
    ring

end ExponentFiniteDim

end ExponentMeasure

end Exponent

/-! ### Construction and properties of `multivariateStableMeasure` -/

section MultivariateStableMeasure

private lemma isFiniteMeasure_stableLevyMeasure_compl_ball (α : ℝ) :
    IsFiniteMeasure
      ((TauCeti.Probability.stableLevyMeasure α 1).restrict (Metric.ball (0 : ℝ) 1)ᶜ) := by
  have hsub : (Metric.ball (0 : ℝ) 1)ᶜ ⊆ {x : ℝ | (1 / 2 : ℝ) < |x|} := by
    intro x hx
    have hge : 1 ≤ |x| := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    change (1 / 2 : ℝ) < |x|
    linarith
  have hfin' := TauCeti.Probability.isFiniteMeasure_stableLevyMeasure_restrict_abs_gt
    (α := α) (β := 1) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨lt_of_le_of_lt ?_ hfin'.measure_univ_lt_top⟩
  simpa [Measure.restrict_apply_univ] using measure_mono hsub

private def stableDriftDiff (r : ℝ) : ℝ :=
  r / (1 + r ^ 2) - Real.sin r

private lemma integrable_stableDriftDiff (α : ℝ) :
    Integrable stableDriftDiff (TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν := TauCeti.Probability.stableLevyMeasure α 1
  have hmeas : Measurable stableDriftDiff :=
    (measurable_id.div (measurable_const.add (measurable_id.pow_const 2))).sub
      Real.continuous_sin.measurable
  have hball : IntegrableOn stableDriftDiff (Metric.ball (0 : ℝ) 1) ν := by
    refine ((TauCeti.Probability.integrableOn_sq_stableLevyMeasure α 1 1).const_mul 2).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with r hr
    have hr1 : |r| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hr
    have hden : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have hid : stableDriftDiff r = (r - Real.sin r) - r ^ 3 / (1 + r ^ 2) := by
      simp only [stableDriftDiff]; field_simp [hden.ne']; ring
    have hcub : |r ^ 3 / (1 + r ^ 2)| ≤ |r| ^ 3 := by
      rw [abs_div, abs_of_pos hden, abs_pow]
      exact div_le_self (pow_nonneg (abs_nonneg r) 3) (by linarith [sq_nonneg r])
    have hr3 : |r| ^ 3 ≤ r ^ 2 := by
      calc |r| ^ 3 = |r| ^ 2 * |r| := by ring
        _ ≤ |r| ^ 2 * 1 := mul_le_mul_of_nonneg_left hr1.le (sq_nonneg _)
        _ = r ^ 2 := by rw [mul_one, sq_abs]
    rw [Real.norm_eq_abs, hid]
    calc |(r - Real.sin r) - r ^ 3 / (1 + r ^ 2)|
        ≤ |r - Real.sin r| + |r ^ 3 / (1 + r ^ 2)| := abs_sub _ _
      _ ≤ |r| ^ 3 / 6 + |r| ^ 3 := add_le_add (Real.abs_sub_sin_le r) hcub
      _ ≤ 2 * r ^ 2 := by linarith [pow_nonneg (abs_nonneg r) 3]
  have := isFiniteMeasure_stableLevyMeasure_compl_ball α
  have hcompl : IntegrableOn stableDriftDiff (Metric.ball (0 : ℝ) 1)ᶜ ν := by
    refine (integrable_const (2 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with r
    have hden : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have hle : |r| ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (|r| - 1), abs_nonneg r, sq_abs r]
    have h1 : |r / (1 + r ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos hden, div_le_one hden]; exact hle
    rw [Real.norm_eq_abs, stableDriftDiff]
    linarith [abs_sub (r / (1 + r ^ 2)) (Real.sin r), Real.abs_sin_le_one r]
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
  exact hball.union hcompl

private lemma integrable_min_sq_one_stableLevyMeasure (α : ℝ) :
    Integrable (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (TauCeti.Probability.stableLevyMeasure α 1) := by
  let ν := TauCeti.Probability.stableLevyMeasure α 1
  have hmeas : Measurable (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) :=
    (measurable_id.pow_const 2).min measurable_const
  have hball : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (Metric.ball (0 : ℝ) 1) ν := by
    refine (TauCeti.Probability.integrableOn_sq_stableLevyMeasure α 1 1).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg r) zero_le_one)]
    exact min_le_left (r ^ 2) 1
  have := isFiniteMeasure_stableLevyMeasure_compl_ball α
  have hcompl : IntegrableOn (fun r : ℝ ↦ min (r ^ 2) (1 : ℝ)) (Metric.ball (0 : ℝ) 1)ᶜ ν := by
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg r) zero_le_one)]
    exact min_le_right (r ^ 2) 1
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℝ) 1)]
  exact hball.union hcompl

private def stableDriftCoeff (α : ℝ) : ℝ :=
  (if α = 1 then 0 else Real.tan (Real.pi * α / 2)) +
    ∫ r : ℝ, stableDriftDiff r ∂(TauCeti.Probability.stableLevyMeasure α 1)

section MeasureDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def radialSpectralPush (α : ℝ) (Γ : Measure E) :
    Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ).map
    (fun p : ℝ × E ↦ (stdOrthonormalBasis ℝ E).repr (p.1 • p.2))

private lemma radialSpectralPush_isLevyMeasure {α : ℝ} {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) : IsLevyMeasure (radialSpectralPush α Γ) := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let f : ℝ × E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun p ↦ iso (p.1 • p.2)
  have hf_cont : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  have h0 : radialSpectralPush α Γ {0} = 0 := by
    rw [radialSpectralPush, Measure.map_apply hf_cont.measurable (measurableSet_singleton 0)]
    have hsub : f ⁻¹' {0} ⊆
        ({0} ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) := by
      intro p hp
      have hp0 : p.1 • p.2 = 0 := iso.injective (by simpa [f] using hp)
      rcases smul_eq_zero.mp hp0 with h1 | h2
      · exact Or.inl ⟨h1, Set.mem_univ _⟩
      · exact Or.inr ⟨Set.mem_univ _, by simp [h2]⟩
    have hnull1 : ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ) ({0} ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, measure_singleton, zero_mul]
    have hnull2 : ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ)
        (Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ) = 0 := by
      rw [Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]
    exact measure_mono_null hsub (measure_union_null hnull1 hnull2)
  have hint_prod : Integrable (fun p : ℝ × E ↦ min (‖f p‖ ^ 2) (1 : ℝ))
      ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ) := by
    have hbase : Integrable (fun p : ℝ × E ↦ min (p.1 ^ 2) (1 : ℝ) * (1 : ℝ))
        ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ) :=
      (integrable_min_sq_one_stableLevyMeasure α).mul_prod (integrable_const (1 : ℝ))
    have hae : ∀ᵐ p ∂((TauCeti.Probability.stableLevyMeasure α 1).prod Γ),
        p.2 ∈ Metric.sphere (0 : E) 1 := by
      rw [ae_iff]
      have hset : {p : ℝ × E | ¬ p.2 ∈ Metric.sphere (0 : E) 1} =
          Set.univ ×ˢ (Metric.sphere (0 : E) 1)ᶜ := by ext p; simp
      rw [hset, Measure.prod_prod, hΓ.measure_compl_sphere, mul_zero]
    refine hbase.congr ?_
    filter_upwards [hae] with p hp
    have hnorm : ‖f p‖ = |p.1| := by
      have hp1 : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
      simp [f, iso.norm_map, norm_smul, hp1]
    simp [hnorm, sq_abs]
  have hint : Integrable (fun z ↦ min (‖z‖ ^ 2) (1 : ℝ)) (radialSpectralPush α Γ) := by
    have hg : AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
        min (‖z‖ ^ 2) (1 : ℝ)) (radialSpectralPush α Γ) :=
      ((continuous_norm.pow 2).min continuous_const).aestronglyMeasurable
    exact (integrable_map_measure hg hf_cont.aemeasurable).mpr hint_prod
  exact ⟨h0, hint.lintegral_lt_top⟩

private def stableLevyTriplet (α : ℝ) (Γ : Measure E) (hΓ : IsAmbientSpectralMeasure Γ) :
    LevyTriplet (Module.finrank ℝ E) where
  drift := (stdOrthonormalBasis ℝ E).repr ((stableDriftCoeff α) • ∫ s, s ∂Γ)
  cov := 0
  cov_posSemidef := Matrix.PosSemidef.zero
  levyMeasure := radialSpectralPush α Γ
  isLevyMeasure := radialSpectralPush_isLevyMeasure hΓ

private lemma levyKhintchineExponent_stableLevyTriplet {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    levyKhintchineExponent (stableLevyTriplet α Γ hΓ)
      ((stdOrthonormalBasis ℝ E).repr u) = multivariateStableExponent α Γ u := by
  have := hΓ.isFiniteMeasure
  let iso := (stdOrthonormalBasis ℝ E).repr
  let τ := stableLevyTriplet α Γ hΓ
  have hker_int : Integrable (levyKhintchineKernel (iso u)) (radialSpectralPush α Γ) :=
    integrable_levyKhintchineKernel τ.isLevyMeasure (iso u)
  let f : ℝ × E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun p ↦ iso (p.1 • p.2)
  have hf_cont : Continuous f := iso.continuous.comp (continuous_fst.smul continuous_snd)
  have hprod_int : Integrable (fun p : ℝ × E ↦ levyKhintchineKernel (iso u) (f p))
      ((TauCeti.Probability.stableLevyMeasure α 1).prod Γ) :=
    (integrable_map_measure hker_int.aestronglyMeasurable hf_cont.aemeasurable).mp hker_int
  have hker_eq : ∫ z, levyKhintchineKernel (iso u) z ∂(radialSpectralPush α Γ) =
      ∫ s, (∫ r, levyKhintchineKernel (iso u) (iso (r • s))
        ∂(TauCeti.Probability.stableLevyMeasure α 1)) ∂Γ := by
    rw [radialSpectralPush, integral_map hf_cont.aemeasurable hker_int.aestronglyMeasurable,
      integral_prod_symm _ hprod_int]
  have hint_id : Integrable (fun s : E ↦ s) Γ := by
    refine (integrable_const (1 : ℝ)).mono' aestronglyMeasurable_id ?_
    filter_upwards [hΓ.ae_norm_eq_one] with s hs
    exact hs.le
  have hint_in : Integrable (fun s : E ↦ ⟪u, s⟫_ℝ) Γ := by
    refine (integrable_const ‖u‖).mono'
      (continuous_const.inner continuous_id).aestronglyMeasurable ?_
    filter_upwards [hΓ.ae_norm_eq_one] with s hs
    simpa [hs] using abs_real_inner_le_norm u s
  have hdrift : (⟪τ.drift, iso u⟫_ℝ : ℂ) * Complex.I =
      ∫ s, ((stableDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I ∂Γ := by
    have hinner : ⟪τ.drift, iso u⟫_ℝ = stableDriftCoeff α * ∫ s, ⟪u, s⟫_ℝ ∂Γ := by
      change ⟪iso ((stableDriftCoeff α) • ∫ s, s ∂Γ), iso u⟫_ℝ = _
      rw [iso.inner_map_map, real_inner_smul_left, integral_inner hint_id u, real_inner_comm]
    rw [hinner]
    have hcomp : ((∫ s, ⟪u, s⟫_ℝ ∂Γ : ℝ) : ℂ) = ∫ s, (⟪u, s⟫_ℝ : ℂ) ∂Γ :=
      (Complex.ofRealCLM.integral_comp_comm hint_in).symm
    rw [Complex.ofReal_mul, hcomp, mul_assoc, mul_comm ((∫ s, (⟪u, s⟫_ℝ : ℂ) ∂Γ)), ← mul_assoc,
      ← integral_const_mul]
    congr 1; ext s; simp [Complex.ofReal_mul]; ring
  have hsphere : ∀ᵐ s ∂Γ,
      ((stableDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I +
        ∫ r, levyKhintchineKernel (iso u) (iso (r • s))
          ∂(TauCeti.Probability.stableLevyMeasure α 1) =
        -stableExponentIntegrand α u s := by
    filter_upwards [hΓ.ae_norm_eq_one] with s hs
    have hmin_int : Integrable (fun r : ℝ ↦ levyKhintchineKernel (iso u) (iso (r • s)))
        (TauCeti.Probability.stableLevyMeasure α 1) := by
      have hm : Continuous (fun r : ℝ ↦ levyKhintchineKernel (iso u) (iso (r • s))) := by
        have hfun : (fun r : ℝ ↦ levyKhintchineKernel (iso u) (iso (r • s))) = fun r : ℝ ↦
            Complex.exp ((⟪u, s⟫_ℝ * r : ℝ) * Complex.I) - 1 -
              (((⟪u, s⟫_ℝ * r / (1 + r ^ 2) : ℝ) : ℂ) * Complex.I) := by
          ext r
          rw [levyKhintchineKernel_def, iso.inner_map_map, real_inner_smul_left,
            real_inner_comm u s, mul_comm r ⟪u, s⟫_ℝ, iso.norm_map, norm_smul, hs, mul_one,
            Real.norm_eq_abs, sq_abs]
        rw [hfun]
        fun_prop (disch := intro r; positivity)
      refine ((integrable_min_sq_one_stableLevyMeasure α).const_mul
        (2 + ‖u‖ + 3 * ‖u‖ ^ 2)).mono' hm.aestronglyMeasurable ?_
      filter_upwards with r
      have hbd := norm_levyKhintchineKernel_le (iso u) (iso (r • s))
      have hn : ‖iso (r • s)‖ ^ 2 = r ^ 2 := by
        rw [iso.norm_map, norm_smul, hs, mul_one, Real.norm_eq_abs, sq_abs]
      rw [iso.norm_map u, hn, min_comm (1 : ℝ) (r ^ 2)] at hbd
      exact hbd
    have hdiff_int : Integrable
        (fun r : ℝ ↦ ((⟪u, s⟫_ℝ * stableDriftDiff r : ℝ) : ℂ) * Complex.I)
        (TauCeti.Probability.stableLevyMeasure α 1) :=
      (Complex.ofRealCLM.integrable_comp
        ((integrable_stableDriftDiff α).const_mul ⟪u, s⟫_ℝ)).mul_const Complex.I
    have hsplit : (fun r : ℝ ↦ levyKhintchineKernel (iso u) (iso (r • s))) = fun r : ℝ ↦
        (Complex.exp ((⟪u, s⟫_ℝ * r : ℝ) * Complex.I) - 1 -
          ((⟪u, s⟫_ℝ * Real.sin r : ℝ) : ℂ) * Complex.I) -
        ((⟪u, s⟫_ℝ * stableDriftDiff r : ℝ) : ℂ) * Complex.I := by
      ext r
      rw [levyKhintchineKernel_def, iso.inner_map_map, real_inner_smul_left,
        real_inner_comm u s, mul_comm r ⟪u, s⟫_ℝ, iso.norm_map, norm_smul, hs, mul_one,
        Real.norm_eq_abs, sq_abs]
      simp only [stableDriftDiff, mul_sub, mul_div_assoc', Complex.ofReal_sub, Complex.ofReal_mul]
      ring
    have hsin_int : Integrable (fun r : ℝ ↦
        Complex.exp ((⟪u, s⟫_ℝ * r : ℝ) * Complex.I) - 1 -
          ((⟪u, s⟫_ℝ * Real.sin r : ℝ) : ℂ) * Complex.I)
        (TauCeti.Probability.stableLevyMeasure α 1) :=
      (hmin_int.add hdiff_int).congr
        (ae_of_all _ fun r ↦ by rw [Pi.add_apply, congrFun hsplit r, sub_add_cancel])
    have hrad : ∫ r, levyKhintchineKernel (iso u) (iso (r • s))
        ∂(TauCeti.Probability.stableLevyMeasure α 1) =
        TauCeti.Probability.stableCharacteristicExponent α 1 ⟪u, s⟫_ℝ -
          ((⟪u, s⟫_ℝ * ∫ r, stableDriftDiff r
            ∂(TauCeti.Probability.stableLevyMeasure α 1) : ℝ) : ℂ) * Complex.I := by
      rw [hsplit, integral_sub hsin_int hdiff_int,
        TauCeti.Probability.integral_exp_sub_one_sub_sin_stableLevyMeasure
          hα (by norm_num) ⟪u, s⟫_ℝ]
      congr 1
      have hc : ((∫ r, ⟪u, s⟫_ℝ * stableDriftDiff r
          ∂(TauCeti.Probability.stableLevyMeasure α 1) : ℝ) : ℂ) =
          ∫ r, ((⟪u, s⟫_ℝ * stableDriftDiff r : ℝ) : ℂ)
            ∂(TauCeti.Probability.stableLevyMeasure α 1) :=
        (Complex.ofRealCLM.integral_comp_comm
          ((integrable_stableDriftDiff α).const_mul ⟪u, s⟫_ℝ)).symm
      rw [integral_mul_const, ← hc, integral_const_mul]
    rw [hrad, stableDriftCoeff]
    by_cases hα1 : α = 1
    · subst hα1
      simp only [↓reduceIte, zero_add]
      rw [stableExponentIntegrand_one, TauCeti.Probability.stableCharacteristicExponent_one]
      simp only [Complex.ofReal_mul, mul_one]
      ring
    · simp only [hα1, ↓reduceIte]
      by_cases hus : ⟪u, s⟫_ℝ = 0
      · simp [hus, stableExponentIntegrand, hα1, Real.zero_rpow hα.1.ne',
          TauCeti.Probability.stableCharacteristicExponent_zero]
      · rw [TauCeti.Probability.stableCharacteristicExponent_of_ne_one_of_ne_zero hα1 1 hus]
        simp only [stableExponentIntegrand, hα1, ↓reduceIte, Complex.ofReal_neg,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, one_mul]
        ring
  have hint_dr : Integrable (fun s : E ↦ ((stableDriftCoeff α * ⟪u, s⟫_ℝ : ℝ) : ℂ) * Complex.I)
      Γ :=
    (Complex.ofRealCLM.integrable_comp (hint_in.const_mul (stableDriftCoeff α))).mul_const Complex.I
  have hint_ker_s : Integrable (fun s : E ↦
      ∫ r, levyKhintchineKernel (iso u) (iso (r • s))
        ∂(TauCeti.Probability.stableLevyMeasure α 1)) Γ :=
    hprod_int.integral_prod_right
  rw [levyKhintchineExponent_def]
  change (⟪τ.drift, iso u⟫_ℝ : ℂ) * Complex.I -
      (((1 / 2 : ℝ) * ((iso u).ofLp ⬝ᵥ (0 : Matrix _ _ ℝ).mulVec (iso u).ofLp) : ℝ) : ℂ) +
      ∫ z, levyKhintchineKernel (iso u) z ∂(radialSpectralPush α Γ) = _
  rw [Matrix.zero_mulVec, dotProduct_zero, mul_zero, Complex.ofReal_zero, sub_zero,
    hker_eq, hdrift, ← integral_add hint_dr hint_ker_s,
    integral_congr_ae hsphere, integral_neg, multivariateStableExponent_eq_neg_integral]

/-- The multivariate $\alpha$-stable distribution $S_\alpha(\Gamma, 0)$ with stability index
$\alpha \in (0, 2)$ and finite spectral measure $\Gamma$ on a finite-dimensional real inner
product space $E$, defaulting to `Measure.dirac 0` outside the valid domain. -/
def multivariateStableMeasure (α : ℝ) (Γ : Measure E) : Measure E := by
  classical
  exact if h : α ∈ Set.Ioo 0 2 ∧ IsAmbientSpectralMeasure Γ then
    (levyKhintchineSemigroup (stableLevyTriplet α Γ h.2) 1).map
      (stdOrthonormalBasis ℝ E).repr.symm
  else Measure.dirac 0

/-- Outside `α ∈ (0, 2)` and `IsAmbientSpectralMeasure Γ`, `multivariateStableMeasure` defaults to
`Measure.dirac 0`. -/
theorem multivariateStableMeasure_of_not_valid {α : ℝ} {Γ : Measure E}
    (h : ¬ (α ∈ Set.Ioo 0 2 ∧ IsAmbientSpectralMeasure Γ)) :
    multivariateStableMeasure α Γ = Measure.dirac 0 := by
  classical
  rw [multivariateStableMeasure]
  split_ifs with hc
  · exact (h hc).elim
  · rfl

/-- `multivariateStableMeasure α Γ` is always a probability measure. -/
instance isProbabilityMeasure_multivariateStableMeasure (α : ℝ) (Γ : Measure E) :
    IsProbabilityMeasure (multivariateStableMeasure α Γ) := by
  classical
  rw [multivariateStableMeasure]
  split_ifs with h
  · exact (Measure.isProbabilityMeasure_map_iff
      (stdOrthonormalBasis ℝ E).repr.symm.continuous.aemeasurable).mpr inferInstance
  · infer_instance

/-- Characteristic function of `multivariateStableMeasure α Γ` for `α ∈ (0, 2)` and spectral
measure `Γ`: `charFun (multivariateStableMeasure α Γ) u` equals
`cexp (multivariateStableExponent α Γ u)`. -/
theorem charFun_multivariateStableMeasure {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) (u : E) :
    charFun (multivariateStableMeasure α Γ) u =
      Complex.exp (multivariateStableExponent α Γ u) := by
  classical
  let iso := (stdOrthonormalBasis ℝ E).repr
  have hdef : multivariateStableMeasure α Γ =
      (levyKhintchineSemigroup (stableLevyTriplet α Γ hΓ) 1).map iso.symm := by
    rw [multivariateStableMeasure]
    split_ifs with hc
    · rfl
    · exact (hc ⟨hα, hΓ⟩).elim
  rw [hdef, charFun_apply]
  have haesm : AEStronglyMeasurable
      (fun x : E ↦ Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I))
      ((levyKhintchineSemigroup (stableLevyTriplet α Γ hΓ) 1).map iso.symm) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  rw [integral_map iso.symm.continuous.aemeasurable haesm]
  have hinner : (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      Complex.exp ((⟪iso.symm z, u⟫_ℝ : ℂ) * Complex.I)) = fun z ↦
      Complex.exp ((⟪z, iso u⟫_ℝ : ℂ) * Complex.I) := by
    ext z
    have heq : ⟪iso.symm z, u⟫_ℝ = ⟪z, iso u⟫_ℝ := by
      simpa using iso.symm.inner_map_map z (iso u)
    rw [heq]
  rw [hinner, ← charFun_apply, charFun_levyKhintchineSemigroup, NNReal.coe_one,
    Complex.ofReal_one, one_mul, levyKhintchineExponent_stableLevyTriplet hα]

/-- Characteristic-function uniqueness for `multivariateStableMeasure`. -/
theorem eq_multivariateStableMeasure_of_charFun {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ) {μ : Measure E} [IsFiniteMeasure μ]
    (hchar : ∀ u : E, charFun μ u = Complex.exp (multivariateStableExponent α Γ u)) :
    μ = multivariateStableMeasure α Γ :=
  Measure.ext_of_charFun (funext fun u ↦
    (hchar u).trans (charFun_multivariateStableMeasure hα hΓ u).symm)

/-- With zero spectral measure, `multivariateStableMeasure α 0` is `Measure.dirac 0`. -/
@[simp]
theorem multivariateStableMeasure_zero_measure {α : ℝ} (hα : α ∈ Set.Ioo 0 2) :
    multivariateStableMeasure α (0 : Measure E) = Measure.dirac 0 := by
  refine (eq_multivariateStableMeasure_of_charFun hα isAmbientSpectralMeasure_zero fun u ↦ ?_).symm
  simp [charFun_dirac]

/-- Convolution additivity: the convolution of `multivariateStableMeasure α Γ₁` and
`multivariateStableMeasure α Γ₂` is `multivariateStableMeasure α (Γ₁ + Γ₂)`. -/
theorem multivariateStableMeasure_conv {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ₁ Γ₂ : Measure E}
    (hΓ₁ : IsAmbientSpectralMeasure Γ₁) (hΓ₂ : IsAmbientSpectralMeasure Γ₂) :
    multivariateStableMeasure α Γ₁ ∗ multivariateStableMeasure α Γ₂ =
      multivariateStableMeasure α (Γ₁ + Γ₂) := by
  refine eq_multivariateStableMeasure_of_charFun hα (hΓ₁.add hΓ₂) fun u ↦ ?_
  rw [charFun_conv, charFun_multivariateStableMeasure hα hΓ₁ u,
    charFun_multivariateStableMeasure hα hΓ₂ u, ← Complex.exp_add,
    ← multivariateStableExponent_add hα.1 hΓ₁ hΓ₂ u]

/-- Sum of two independent multivariate $\alpha$-stable random variables with spectral measures
`Γ₁` and `Γ₂` has law `multivariateStableMeasure α (Γ₁ + Γ₂)`. -/
theorem IndepFun.hasLaw_add_multivariateStableMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ₁ Γ₂ : Measure E}
    (hΓ₁ : IsAmbientSpectralMeasure Γ₁) (hΓ₂ : IsAmbientSpectralMeasure Γ₂) {X Y : Ω → E}
    (hX : HasLaw X (multivariateStableMeasure α Γ₁) P)
    (hY : HasLaw Y (multivariateStableMeasure α Γ₂) P) (hXY : IndepFun X Y P) :
    HasLaw (X + Y) (multivariateStableMeasure α (Γ₁ + Γ₂)) P := by
  rw [← multivariateStableMeasure_conv hα hΓ₁ hΓ₂]
  exact hXY.hasLaw_add hX hY

/-- Finite sum of independent multivariate $\alpha$-stable random variables with common spectral
measure `Γ` has law `multivariateStableMeasure α ((Fintype.card ι : ℝ≥0) • Γ)`. -/
theorem iIndepFun.hasLaw_sum_multivariateStableMeasure {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ) {X : ι → Ω → E} (hX : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (multivariateStableMeasure α Γ) P) :
    HasLaw (fun ω ↦ ∑ i, X i ω)
      (multivariateStableMeasure α (((Fintype.card ι : ℝ≥0) : ℝ≥0∞) • Γ)) P := by
  have hm : ∀ i, AEMeasurable (X i) P := fun i ↦ (hX_law i).aemeasurable
  have hsum_m : AEMeasurable (fun ω ↦ ∑ i, X i ω) P := Finset.aemeasurable_fun_sum _ fun i _ ↦ hm i
  have : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hsum_m).mpr inferInstance
  refine ⟨hsum_m, eq_multivariateStableMeasure_of_charFun hα (hΓ.smul _) fun u ↦ ?_⟩
  have hcf := congrFun (hX.charFun_map_sum_eq_prod hm) u
  simp only [Finset.prod_apply] at hcf
  have hsum_fn : (fun ω ↦ ∑ i, X i ω) = ∑ i, X i := by ext ω; simp
  rw [hsum_fn, hcf]
  have hterm : ∀ i : ι, charFun (P.map (X i)) u = Complex.exp (multivariateStableExponent α Γ u) :=
    fun i ↦ by rw [(hX_law i).map_eq, charFun_multivariateStableMeasure hα hΓ u]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, ← Complex.exp_natCast_mul]
  rw [multivariateStableExponent_smul_spectral]
  simp

/-- Strict stability scaling: for `n = Fintype.card ι ≥ 1` and `α ≠ 1 ∨ ∫ s, s ∂Γ = 0`, the
normalized sum `n ^ (-1/α) • ∑ i, X i` of i.i.d. `multivariateStableMeasure α Γ` variables again
has law `multivariateStableMeasure α Γ`. -/
theorem iIndepFun.hasLaw_inv_rpow_smul_sum_multivariateStableMeasure {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [Nonempty ι]
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (hstrict : α ≠ 1 ∨ ∫ s, s ∂Γ = 0) {X : ι → Ω → E} (hX : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (multivariateStableMeasure α Γ) P) :
    HasLaw (fun ω ↦ ((Fintype.card ι : ℝ) ^ (-(1 / α))) • ∑ i, X i ω)
      (multivariateStableMeasure α Γ) P := by
  have hsum := hX.hasLaw_sum_multivariateStableMeasure hα hΓ hX_law
  have hc_nn : 0 ≤ (Fintype.card ι : ℝ) ^ (-(1 / α)) := by positivity
  have hm_smul : AEMeasurable (fun ω ↦ ((Fintype.card ι : ℝ) ^ (-(1 / α))) • ∑ i, X i ω) P :=
    hsum.aemeasurable.const_smul _
  have : IsProbabilityMeasure (P.map (fun ω ↦ ((Fintype.card ι : ℝ) ^ (-(1 / α))) • ∑ i, X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm_smul).mpr inferInstance
  refine ⟨hm_smul, eq_multivariateStableMeasure_of_charFun hα hΓ fun u ↦ ?_⟩
  rw [charFun_map_smul_comp hsum.aemeasurable, hsum.map_eq,
    charFun_multivariateStableMeasure hα (hΓ.smul _) _,
    multivariateStableExponent_smul_spectral,
    multivariateStableExponent_smul_arg hα.1 hΓ hstrict hc_nn u]
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hrpow : ((Fintype.card ι : ℝ) ^ (-(1 / α))) ^ α = (Fintype.card ι : ℝ)⁻¹ := by
    rw [← Real.rpow_mul hcard.le, neg_mul, one_div_mul_cancel hα.1.ne', Real.rpow_neg_one]
  congr 1
  rw [← mul_assoc]
  have hcoef : ((Fintype.card ι : ℝ≥0) : ℂ) *
      ((((Fintype.card ι : ℝ) ^ (-(1 / α))) ^ α : ℝ) : ℂ) = 1 := by
    rw [hrpow, NNReal.coe_natCast]
    simp
  rw [hcoef, one_mul]

/-- Equivalent form of strict stability: the sum `∑ i : Fin n, X i` (`n ≥ 1`) of i.i.d.
`multivariateStableMeasure α Γ` variables is identically distributed with `n ^ (1/α) • X₀`. -/
theorem iIndepFun.identDistrib_sum_multivariateStableMeasure {Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E} (hΓ : IsAmbientSpectralMeasure Γ)
    (hstrict : α ≠ 1 ∨ ∫ s, s ∂Γ = 0) {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → E}
    (hX : iIndepFun X P) (hX_law : ∀ i, HasLaw (X i) (multivariateStableMeasure α Γ) P)
    {X₀ : Ω' → E} (hX₀ : HasLaw X₀ (multivariateStableMeasure α Γ) P') :
    IdentDistrib (fun ω ↦ ∑ i, X i ω) (fun ω' ↦ ((n : ℝ) ^ (1 / α)) • X₀ ω') P P' := by
  have hsum := hX.hasLaw_sum_multivariateStableMeasure hα hΓ hX_law
  simp only [Fintype.card_fin] at hsum
  have hc_nn : 0 ≤ (n : ℝ) ^ (1 / α) := by positivity
  have hm_scale : AEMeasurable (fun ω' ↦ ((n : ℝ) ^ (1 / α)) • X₀ ω') P' :=
    hX₀.aemeasurable.const_smul _
  have : IsProbabilityMeasure (P'.map (fun ω' ↦ ((n : ℝ) ^ (1 / α)) • X₀ ω')) :=
    (Measure.isProbabilityMeasure_map_iff hm_scale).mpr inferInstance
  have hscale : HasLaw (fun ω' ↦ ((n : ℝ) ^ (1 / α)) • X₀ ω')
      (multivariateStableMeasure α (((n : ℝ≥0) : ℝ≥0∞) • Γ)) P' := by
    refine ⟨hm_scale, eq_multivariateStableMeasure_of_charFun hα (hΓ.smul _) fun u ↦ ?_⟩
    rw [charFun_map_smul_comp hX₀.aemeasurable, hX₀.map_eq,
      charFun_multivariateStableMeasure hα hΓ _,
      multivariateStableExponent_smul_arg hα.1 hΓ hstrict hc_nn u,
      multivariateStableExponent_smul_spectral]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow : ((n : ℝ) ^ (1 / α)) ^ α = (n : ℝ) := by
      rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hα.1.ne', Real.rpow_one]
    rw [hrpow]
    simp
  exact hsum.identDistrib hscale

/-- Lévy continuity theorem bridge for convergence in distribution to
`multivariateStableMeasure α Γ`. -/
theorem tendstoInDistribution_of_tendsto_charFun_multivariateStable {Ω : ℕ → Type*}
    [∀ m, MeasurableSpace (Ω m)] {P : (m : ℕ) → Measure (Ω m)}
    [∀ m, IsProbabilityMeasure (P m)] {Y : (m : ℕ) → Ω m → E}
    (hY : ∀ m, AEMeasurable (Y m) (P m)) {α : ℝ} (hα : α ∈ Set.Ioo 0 2) {Γ : Measure E}
    (hΓ : IsAmbientSpectralMeasure Γ)
    (hchar : ∀ u : E, Tendsto (fun m ↦ ∫ ω, Complex.exp ((⟪Y m ω, u⟫_ℝ : ℂ) * Complex.I) ∂(P m))
      atTop (𝓝 (Complex.exp (multivariateStableExponent α Γ u)))) :
    TendstoInDistribution Y atTop id P (multivariateStableMeasure α Γ) := by
  refine TendstoInDistribution.of_tendsto_charFun hY aemeasurable_id fun u ↦ ?_
  rw [Measure.map_id, charFun_multivariateStableMeasure hα hΓ u]
  refine (hchar u).congr fun m ↦ ?_
  have haesm : AEStronglyMeasurable (fun x : E ↦ Complex.exp ((⟪x, u⟫_ℝ : ℂ) * Complex.I))
      ((P m).map (Y m)) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  rw [charFun_apply]
  exact (integral_map (hY m) haesm).symm

end MeasureDef

end MultivariateStableMeasure

end ProbabilityTheory
