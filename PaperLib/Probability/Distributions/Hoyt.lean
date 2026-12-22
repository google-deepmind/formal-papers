module

public import TauCeti.Probability.Distributions.FoldedNormal.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Hoyt (Nakagami-$q$) Distributions

The Hoyt (Nakagami-`q`) distribution with angle parameter `φ : ℝ` is the distribution of the
Euclidean norm `√(X ^ 2 + Y ^ 2)` of two independent centered real Gaussian random variables
`X ∼ N(0, cos² φ)` and `Y ∼ N(0, sin² φ)`, normalized to total second moment `E[X² + Y²] = 1`.

When `Real.sin (2 * φ) ≠ 0`, both components have strictly positive variance and `hoytMeasure φ`
is absolutely continuous with respect to Lebesgue measure with density
`hoytPDFReal φ x = 2 * x / |sin(2φ)| * exp (-x² / sin²(2φ)) * I₀(x² cos(2φ) / sin²(2φ))` on
`(0, ∞)`. At `φ = π / 4`, `cos(2φ) = 0` and `sin(2φ) = 1`, recovering the standard Rayleigh density
`2 * x * exp (-x²)`. At the degenerate boundaries `φ = 0` and `φ = π / 2` (`sin(2φ) = 0`), one
component vanishes almost surely and `hoytMeasure φ` reduces to the half-normal law
`TauCeti.Probability.foldedNormalMeasure 0 1`.

More generally, for any `2 × 2` real positive semidefinite covariance matrix `S` with unit trace
`S 0 0 + S 1 1 = 1`, the Euclidean norm `‖Z‖` of `Z ∼ N(0, S)` on `EuclideanSpace ℝ (Fin 2)` has
law `hoytMeasure φ` whenever `cos²(2φ) = (S 0 0 - S 1 1)² + 4 * S 0 1²`.

## Main declarations

* `ProbabilityTheory.hoytPDFReal`, `ProbabilityTheory.hoytPDF`: real and `ℝ≥0∞`-valued Lebesgue
  densities of the Hoyt distribution, with nonnegativity, support-guard, measurability, continuity
  on `(0, ∞)`, and the Rayleigh specialization `ProbabilityTheory.hoytPDFReal_pi_div_four`.
* `ProbabilityTheory.hoytMeasure`: canonical measure on `ℝ` via independent Gaussian coordinates.
* `ProbabilityTheory.isProbabilityMeasure_hoytMeasure`: probability normalization for all `φ : ℝ`.
* `ProbabilityTheory.hoytMeasure_zero`, `ProbabilityTheory.hoytMeasure_pi_div_two`: boundary
  identifications with `TauCeti.Probability.foldedNormalMeasure 0 1`.
* `ProbabilityTheory.hoytMeasure_eq_withDensity`, `ProbabilityTheory.hasPDF_hoytMeasure`,
  `ProbabilityTheory.HasLaw.hasPDF_hoytMeasure`, `ProbabilityTheory.pdf_eq_hoytPDF_of_hasLaw`:
  exact Lebesgue density presentation for `Real.sin (2 * φ) ≠ 0` via polar coordinates.
* `ProbabilityTheory.integral_norm_pow_four_multivariateGaussian`: fourth moment of the Euclidean
  norm of any centered `2`-dimensional Gaussian vector `N(0, S)`.
* `ProbabilityTheory.map_norm_multivariateGaussian_eq_hoytMeasure`: identification of `(N(0, S)).map
  (‖·‖)` with `hoytMeasure φ` for any unit-trace positive semidefinite `2 × 2` matrix `S`.
* `ProbabilityTheory.integral_pow_four_hoytMeasure`: exact fourth moment `2 + cos²(2φ)`.
* `ProbabilityTheory.exists_hoytMeasure_hasPDF_witness`,
  `ProbabilityTheory.hoytMeasure_pi_div_four_ne_hoytMeasure_zero`: non-vacuity and sharpness
  witnesses separating the Rayleigh (`φ = π / 4`) and half-normal (`φ = 0`) cases.

## References

* Manuela Girotti, Tamara Grava, Robert Jenkins, Guido Mazzuca, Ken McLaughlin, et al., *Soliton
  Synchronization with Randomness: Rogue Waves and Universality*, arXiv:2507.01253 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Hoyt probability density function -/

section HoytPDF

variable {φ x : ℝ}

/-- Real-valued Lebesgue density of the Hoyt (Nakagami-`q`) distribution with angle parameter `φ`.
On `0 < x` when `Real.sin (2 * φ) ≠ 0`, it equals
`2 * x / |Real.sin (2 * φ)| * Real.exp (-(x ^ 2) / Real.sin (2 * φ) ^ 2) *`
`Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2))`,
and it is totalized to `0` when `x ≤ 0` or `Real.sin (2 * φ) = 0`. -/
def hoytPDFReal (φ x : ℝ) : ℝ :=
  if 0 < x ∧ Real.sin (2 * φ) ≠ 0 then
    2 * x / |Real.sin (2 * φ)| * Real.exp (-(x ^ 2) / Real.sin (2 * φ) ^ 2) *
      Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2))
  else 0

/-- Defining equation for `hoytPDFReal`. -/
theorem hoytPDFReal_def (φ x : ℝ) :
    hoytPDFReal φ x =
      if 0 < x ∧ Real.sin (2 * φ) ≠ 0 then
        2 * x / |Real.sin (2 * φ)| * Real.exp (-(x ^ 2) / Real.sin (2 * φ) ^ 2) *
          Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2))
      else 0 := rfl

/-- On `(0, ∞)` when `Real.sin (2 * φ) ≠ 0`, `hoytPDFReal` takes its explicit Bessel form. -/
theorem hoytPDFReal_of_pos (hφ : Real.sin (2 * φ) ≠ 0) (hx : 0 < x) :
    hoytPDFReal φ x =
      2 * x / |Real.sin (2 * φ)| * Real.exp (-(x ^ 2) / Real.sin (2 * φ) ^ 2) *
        Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2)) := by
  rw [hoytPDFReal_def, ite_eq_left ⟨hx, hφ⟩]

/-- On the nonpositive half-line, `hoytPDFReal` vanishes. -/
@[simp, grind =]
theorem hoytPDFReal_of_nonpos (hx : x ≤ 0) : hoytPDFReal φ x = 0 := by
  rw [hoytPDFReal_def, ite_eq_right fun h ↦ not_lt.mpr hx h.1]

/-- At degenerate angles `Real.sin (2 * φ) = 0`, `hoytPDFReal` vanishes. -/
@[simp, grind =]
theorem hoytPDFReal_of_sin_eq_zero (hφ : Real.sin (2 * φ) = 0) : hoytPDFReal φ x = 0 := by
  rw [hoytPDFReal_def, ite_eq_right fun h ↦ h.2 hφ]

/-- The real-valued Hoyt density is nonnegative everywhere. -/
theorem hoytPDFReal_nonneg (φ x : ℝ) : 0 ≤ hoytPDFReal φ x := by
  by_cases h : 0 < x ∧ Real.sin (2 * φ) ≠ 0
  · rw [hoytPDFReal_of_pos h.2 h.1]
    have hx : 0 < x := h.1
    have hb : 0 ≤ Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2)) :=
      zero_le_one.trans (Real.one_le_besselI_zero_left _)
    positivity
  · rw [hoytPDFReal_def, ite_eq_right h]

/-- When `Real.sin (2 * φ) ≠ 0`, `hoytPDFReal` is strictly positive on `(0, ∞)`. -/
theorem hoytPDFReal_pos (hφ : Real.sin (2 * φ) ≠ 0) (hx : 0 < x) : 0 < hoytPDFReal φ x := by
  rw [hoytPDFReal_of_pos hφ hx]
  have hb : 0 < Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2)) :=
    zero_lt_one.trans_le (Real.one_le_besselI_zero_left _)
  have hs : 0 < |Real.sin (2 * φ)| := abs_pos.mpr hφ
  positivity

/-- At `φ = π / 4`, `hoytPDFReal` reduces to the standard Rayleigh density `2 * x * exp (-x²)`. -/
@[simp, grind =]
theorem hoytPDFReal_pi_div_four (x : ℝ) :
    hoytPDFReal (π / 4) x = if 0 < x then 2 * x * Real.exp (-(x ^ 2)) else 0 := by
  have htwo : 2 * (π / 4) = π / 2 := by ring
  by_cases hx : 0 < x
  · rw [hoytPDFReal_of_pos (by simp [htwo]) hx, ite_eq_left hx]
    simp [htwo]
  · rw [hoytPDFReal_of_nonpos (not_lt.mp hx), ite_eq_right hx]

/-- Extended nonnegative Lebesgue density of the Hoyt distribution with angle parameter `φ`. -/
def hoytPDF (φ x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (hoytPDFReal φ x)

/-- The extended Hoyt density is `ENNReal.ofReal` of `hoytPDFReal`. -/
theorem hoytPDF_eq_ofReal (φ x : ℝ) :
    hoytPDF φ x = ENNReal.ofReal (hoytPDFReal φ x) := rfl

/-- On the nonpositive half-line, `hoytPDF` vanishes. -/
@[simp, grind =]
theorem hoytPDF_of_nonpos (hx : x ≤ 0) : hoytPDF φ x = 0 := by
  rw [hoytPDF_eq_ofReal, hoytPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- At degenerate angles `Real.sin (2 * φ) = 0`, `hoytPDF` vanishes. -/
@[simp, grind =]
theorem hoytPDF_of_sin_eq_zero (hφ : Real.sin (2 * φ) = 0) : hoytPDF φ x = 0 := by
  rw [hoytPDF_eq_ofReal, hoytPDFReal_of_sin_eq_zero hφ, ENNReal.ofReal_zero]

/-- Converting `hoytPDF` back to `ℝ` recovers `hoytPDFReal`. -/
@[simp, grind =]
theorem toReal_hoytPDF (φ x : ℝ) : (hoytPDF φ x).toReal = hoytPDFReal φ x :=
  ENNReal.toReal_ofReal (hoytPDFReal_nonneg φ x)

/-- The real-valued Hoyt density is measurable in the sample variable. -/
@[fun_prop]
theorem measurable_hoytPDFReal (φ : ℝ) : Measurable (hoytPDFReal φ) := by
  by_cases hφ : Real.sin (2 * φ) = 0
  · have hz : hoytPDFReal φ = 0 := funext fun _ ↦ hoytPDFReal_of_sin_eq_zero hφ
    rw [hz]
    exact measurable_zero
  · have hmeas_bessel : Measurable fun x : ℝ ↦
        Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2)) :=
      Real.measurable_besselI.comp (measurable_const.prodMk (by fun_prop))
    have hmeas_expr : Measurable fun x : ℝ ↦
        2 * x / |Real.sin (2 * φ)| * Real.exp (-(x ^ 2) / Real.sin (2 * φ) ^ 2) *
          Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2)) :=
      (by fun_prop : Measurable fun x : ℝ ↦
        2 * x / |Real.sin (2 * φ)| * Real.exp (-(x ^ 2) / Real.sin (2 * φ) ^ 2)).mul hmeas_bessel
    have heq : hoytPDFReal φ = (Ioi 0).indicator (fun x ↦
        2 * x / |Real.sin (2 * φ)| * Real.exp (-(x ^ 2) / Real.sin (2 * φ) ^ 2) *
          Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2))) := by
      ext x
      by_cases hx : 0 < x
      · rw [indicator_of_mem (mem_Ioi.mpr hx), hoytPDFReal_of_pos hφ hx]
      · rw [indicator_of_notMem (by simpa using hx), hoytPDFReal_of_nonpos (not_lt.mp hx)]
    rw [heq]
    exact hmeas_expr.indicator measurableSet_Ioi

/-- The extended nonnegative Hoyt density is measurable in the sample variable. -/
@[fun_prop]
theorem measurable_hoytPDF (φ : ℝ) : Measurable (hoytPDF φ) :=
  (measurable_hoytPDFReal φ).ennreal_ofReal

/-- The real-valued Hoyt density is continuous on `(0, ∞)` for every `φ : ℝ`. -/
theorem continuousOn_hoytPDFReal (φ : ℝ) : ContinuousOn (hoytPDFReal φ) (Ioi 0) := by
  by_cases hφ : Real.sin (2 * φ) = 0
  · refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ioi 0)).congr
      (fun x _ ↦ hoytPDFReal_of_sin_eq_zero hφ)
  · have hcont_bessel : Continuous fun x : ℝ ↦
        Real.besselI 0 (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2)) := by
      have h0 : Continuous fun x : ℝ ↦
          Real.besselI ((0 : ℕ) : ℝ) (x ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2)) :=
        (Real.continuous_besselI_natCast 0).comp (by fun_prop)
      simpa only [Nat.cast_zero] using h0
    have hcont_pre : Continuous fun x : ℝ ↦
        2 * x / |Real.sin (2 * φ)| * Real.exp (-(x ^ 2) / Real.sin (2 * φ) ^ 2) := by
      fun_prop
    exact (hcont_pre.mul hcont_bessel).continuousOn.congr fun x hx ↦ hoytPDFReal_of_pos hφ hx

end HoytPDF

/-! ### 2. Hoyt measure and its Lebesgue density -/

section HoytMeasure

private lemma measurable_norm2D :
    Measurable (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by fun_prop

/-- The Hoyt (Nakagami-`q`) distribution on `ℝ` with angle parameter `φ`: the law of
`√(X ^ 2 + Y ^ 2)` for independent centered real Gaussians `X ∼ N(0, cos² φ)` and
`Y ∼ N(0, sin² φ)`. -/
def hoytMeasure (φ : ℝ) : Measure ℝ :=
  ((gaussianReal 0 ⟨Real.cos φ ^ 2, sq_nonneg _⟩).prod
    (gaussianReal 0 ⟨Real.sin φ ^ 2, sq_nonneg _⟩)).map
    (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2))

/-- Defining equation for `hoytMeasure`. -/
theorem hoytMeasure_def (φ : ℝ) :
    hoytMeasure φ =
      ((gaussianReal 0 ⟨Real.cos φ ^ 2, sq_nonneg _⟩).prod
        (gaussianReal 0 ⟨Real.sin φ ^ 2, sq_nonneg _⟩)).map
        (fun p : ℝ × ℝ ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := rfl

/-- `hoytMeasure φ` is a probability measure for every `φ : ℝ`. -/
instance isProbabilityMeasure_hoytMeasure (φ : ℝ) : IsProbabilityMeasure (hoytMeasure φ) := by
  rw [hoytMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_norm2D.aemeasurable).mpr
    (@Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
      (instIsProbabilityMeasureGaussianReal 0 ⟨Real.cos φ ^ 2, sq_nonneg _⟩)
      (instIsProbabilityMeasureGaussianReal 0 ⟨Real.sin φ ^ 2, sq_nonneg _⟩))

/-- At `φ = 0`, `hoytMeasure 0` degenerates to the standard half-normal law
`TauCeti.Probability.foldedNormalMeasure 0 1`. -/
@[simp, grind =]
theorem hoytMeasure_zero : hoytMeasure 0 = TauCeti.Probability.foldedNormalMeasure 0 1 := by
  rw [hoytMeasure_def]
  have hcos : gaussianReal 0 ⟨Real.cos 0 ^ 2, sq_nonneg _⟩ = gaussianReal 0 1 := by
    congr 1; apply NNReal.eq; change Real.cos 0 ^ 2 = 1; simp
  have hsin : gaussianReal 0 ⟨Real.sin 0 ^ 2, sq_nonneg _⟩ = gaussianReal 0 0 := by
    congr 1; apply NNReal.eq; change Real.sin 0 ^ 2 = 0; simp
  rw [hcos, hsin, gaussianReal_zero_var, Measure.prod_dirac,
    Measure.map_map measurable_norm2D (by fun_prop : Measurable fun x : ℝ ↦ (x, (0 : ℝ))),
    TauCeti.Probability.foldedNormalMeasure_of_scale_pos one_pos]
  simp only [one_pow, Real.toNNReal_one]
  refine congrArg (Measure.map · (gaussianReal 0 1)) ?_
  ext x
  simp [Real.sqrt_sq_eq_abs]

/-- At `φ = π / 2`, `hoytMeasure (π / 2)` degenerates to the standard half-normal law
`TauCeti.Probability.foldedNormalMeasure 0 1`. -/
@[simp, grind =]
theorem hoytMeasure_pi_div_two :
    hoytMeasure (π / 2) = TauCeti.Probability.foldedNormalMeasure 0 1 := by
  rw [hoytMeasure_def]
  have hcos : gaussianReal 0 ⟨Real.cos (π / 2) ^ 2, sq_nonneg _⟩ = gaussianReal 0 0 := by
    congr 1; apply NNReal.eq; change Real.cos (π / 2) ^ 2 = 0; simp
  have hsin : gaussianReal 0 ⟨Real.sin (π / 2) ^ 2, sq_nonneg _⟩ = gaussianReal 0 1 := by
    congr 1; apply NNReal.eq; change Real.sin (π / 2) ^ 2 = 1; simp
  rw [hcos, hsin, gaussianReal_zero_var, Measure.dirac_prod,
    Measure.map_map measurable_norm2D (by fun_prop : Measurable fun y : ℝ ↦ ((0 : ℝ), y)),
    TauCeti.Probability.foldedNormalMeasure_of_scale_pos one_pos]
  simp only [one_pow, Real.toNNReal_one]
  refine congrArg (Measure.map · (gaussianReal 0 1)) ?_
  ext y
  simp [Real.sqrt_sq_eq_abs]

private lemma circleIntegral_exp_cos_two_mul (κ : ℝ) :
    ∫ θ in -π..π, Real.exp (κ * Real.cos (2 * θ)) = 2 * π * Real.besselI 0 κ := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (κ * Real.cos u)
  have hg_per : Function.Periodic g (2 * π) := fun u ↦ by
    simp [g, Real.cos_add_two_pi]
  have hg_cont : Continuous g := by fun_prop
  have hg_int : ∀ t₁ t₂, IntervalIntegrable g volume t₁ t₂ :=
    fun t₁ t₂ ↦ hg_cont.intervalIntegrable t₁ t₂
  have hmul : ∫ θ in -π..π, g (2 * θ) = (2 : ℝ)⁻¹ * ∫ u in (-2 * π)..(2 * π), g u := by
    have h := intervalIntegral.integral_comp_mul_left (f := g) (a := -π) (b := π)
      (c := (2 : ℝ)) two_ne_zero
    rw [smul_eq_mul] at h
    convert h using 3; ring
  have hsplit : ∫ u in (-2 * π)..(2 * π), g u = 2 * ∫ u in (-π)..π, g u := by
    have h2 : (-2 * π) + (2 : ℤ) • (2 * π) = 2 * π := by
      simp [zsmul_eq_mul]
      ring
    have hz := Function.Periodic.intervalIntegral_add_zsmul_eq hg_per 2 (-2 * π) hg_int
    rw [h2, show (2 : ℤ) • ∫ u in (-2 * π)..(-2 * π + 2 * π), g u =
      2 * ∫ u in (-2 * π)..(-2 * π + 2 * π), g u by simp [zsmul_eq_mul]] at hz
    have hshift : ∫ u in (-2 * π)..(-2 * π + 2 * π), g u = ∫ u in (-π)..(-π + 2 * π), g u :=
      hg_per.intervalIntegral_add_eq (-2 * π) (-π)
    rw [show (-π + 2 * π : ℝ) = π by ring] at hshift
    rw [hz, hshift]
  have hb : ∫ u in (-π)..π, g u = 2 * π * Real.besselI 0 κ := by
    simpa [g] using Real.integral_exp_mul_cos_mul_cos κ 0
  calc
    ∫ θ in -π..π, Real.exp (κ * Real.cos (2 * θ))
      = (2 : ℝ)⁻¹ * (2 * ∫ u in (-π)..π, g u) := by rw [hmul, hsplit]
    _ = ∫ u in (-π)..π, g u := by ring
    _ = 2 * π * Real.besselI 0 κ := hb

private lemma hoyt_polar_exponent (φ r θ : ℝ) (hφ : Real.sin (2 * φ) ≠ 0) :
    -((r * Real.cos θ) ^ 2 / (2 * Real.cos φ ^ 2)) -
        (r * Real.sin θ) ^ 2 / (2 * Real.sin φ ^ 2) =
      -(r ^ 2) / Real.sin (2 * φ) ^ 2 +
        r ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2) * Real.cos (2 * θ) := by
  have h2φ : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
  have hcosφ : Real.cos φ ≠ 0 := fun h ↦ hφ (by rw [h2φ, h, mul_zero])
  have hsinφ : Real.sin φ ≠ 0 := fun h ↦ hφ (by rw [h2φ, h, mul_zero, zero_mul])
  have hunit : -(Real.cos θ ^ 2 / (2 * Real.cos φ ^ 2)) -
      Real.sin θ ^ 2 / (2 * Real.sin φ ^ 2) =
      -1 / Real.sin (2 * φ) ^ 2 +
        (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2) * Real.cos (2 * θ) := by
    have hcos2φ : Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 := Real.cos_two_mul' φ
    have hcos2θ : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
    have htrigφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    have htrigθ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [h2φ, hcos2φ, hcos2θ]
    field_simp [hcosφ, hsinφ]
    rw [show (1 : ℝ) = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2)
      by rw [htrigφ, htrigθ, one_mul]]
    ring
  calc
    -((r * Real.cos θ) ^ 2 / (2 * Real.cos φ ^ 2)) -
        (r * Real.sin θ) ^ 2 / (2 * Real.sin φ ^ 2)
      = r ^ 2 * (-(Real.cos θ ^ 2 / (2 * Real.cos φ ^ 2)) -
          Real.sin θ ^ 2 / (2 * Real.sin φ ^ 2)) := by ring
    _ = r ^ 2 * (-1 / Real.sin (2 * φ) ^ 2 +
          (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2) * Real.cos (2 * θ)) := by rw [hunit]
    _ = -(r ^ 2) / Real.sin (2 * φ) ^ 2 +
          r ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2) * Real.cos (2 * θ) := by ring

private lemma hoyt_polar_integrand {φ r θ : ℝ} (hφ : Real.sin (2 * φ) ≠ 0) :
    gaussianPDFReal 0 ⟨Real.cos φ ^ 2, sq_nonneg _⟩ (r * Real.cos θ) *
        gaussianPDFReal 0 ⟨Real.sin φ ^ 2, sq_nonneg _⟩ (r * Real.sin θ) =
      (π * |Real.sin (2 * φ)|)⁻¹ * Real.exp (-(r ^ 2) / Real.sin (2 * φ) ^ 2) *
        Real.exp (r ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2) * Real.cos (2 * θ)) := by
  have h2φ : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
  have hcosφ : Real.cos φ ≠ 0 := fun h ↦ hφ (by rw [h2φ, h, mul_zero])
  have hsinφ : Real.sin φ ≠ 0 := fun h ↦ hφ (by rw [h2φ, h, mul_zero, zero_mul])
  have hpref : (√(2 * π * Real.cos φ ^ 2))⁻¹ * (√(2 * π * Real.sin φ ^ 2))⁻¹ =
      (π * |Real.sin (2 * φ)|)⁻¹ := by
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π),
      Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, h2φ, abs_mul, abs_mul, abs_two]
    have hsq : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
    field_simp [abs_ne_zero.mpr hcosφ, abs_ne_zero.mpr hsinφ,
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * π)).ne']
    nlinarith [hsq]
  simp only [gaussianPDFReal, sub_zero]
  calc
    (√(2 * π * Real.cos φ ^ 2))⁻¹ * Real.exp (-(r * Real.cos θ) ^ 2 / (2 * Real.cos φ ^ 2)) *
        ((√(2 * π * Real.sin φ ^ 2))⁻¹ * Real.exp (-(r * Real.sin θ) ^ 2 / (2 * Real.sin φ ^ 2)))
      = ((√(2 * π * Real.cos φ ^ 2))⁻¹ * (√(2 * π * Real.sin φ ^ 2))⁻¹) *
          (Real.exp (-(r * Real.cos θ) ^ 2 / (2 * Real.cos φ ^ 2)) *
            Real.exp (-(r * Real.sin θ) ^ 2 / (2 * Real.sin φ ^ 2))) := by ring
    _ = (π * |Real.sin (2 * φ)|)⁻¹ *
          Real.exp (-((r * Real.cos θ) ^ 2 / (2 * Real.cos φ ^ 2)) -
            (r * Real.sin θ) ^ 2 / (2 * Real.sin φ ^ 2)) := by
        rw [hpref, ← Real.exp_add]
        congr 2
        ring
    _ = (π * |Real.sin (2 * φ)|)⁻¹ *
          Real.exp (-(r ^ 2) / Real.sin (2 * φ) ^ 2 +
            r ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2) * Real.cos (2 * θ)) := by
        rw [hoyt_polar_exponent φ r θ hφ]
    _ = (π * |Real.sin (2 * φ)|)⁻¹ * Real.exp (-(r ^ 2) / Real.sin (2 * φ) ^ 2) *
          Real.exp (r ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2) * Real.cos (2 * θ)) := by
        rw [Real.exp_add, mul_assoc]
        ring

/-- When `Real.sin (2 * φ) ≠ 0`, `hoytMeasure φ` equals Lebesgue measure weighted by `hoytPDF φ`. -/
theorem hoytMeasure_eq_withDensity {φ : ℝ} (hφ : Real.sin (2 * φ) ≠ 0) :
    hoytMeasure φ = volume.withDensity (hoytPDF φ) := by
  have h2φ : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
  have hcos_ne : (⟨Real.cos φ ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro h
    apply hφ
    have h0 : Real.cos φ ^ 2 = 0 := congrArg NNReal.toReal h
    rw [h2φ, sq_eq_zero_iff.mp h0, mul_zero]
  have hsin_ne : (⟨Real.sin φ ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro h
    apply hφ
    have h0 : Real.sin φ ^ 2 = 0 := congrArg NNReal.toReal h
    rw [h2φ, sq_eq_zero_iff.mp h0, mul_zero, zero_mul]
  let v₁ : ℝ≥0 := ⟨Real.cos φ ^ 2, sq_nonneg _⟩
  let v₂ : ℝ≥0 := ⟨Real.sin φ ^ 2, sq_nonneg _⟩
  let F : ℝ × ℝ → ℝ≥0∞ := fun p ↦ gaussianPDF 0 v₁ p.1 * gaussianPDF 0 v₂ p.2
  let rFun : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hprod : (gaussianReal 0 v₁).prod (gaussianReal 0 v₂) =
      (volume : Measure (ℝ × ℝ)).withDensity F := by
    rw [gaussianReal_of_var_ne_zero 0 hcos_ne, gaussianReal_of_var_ne_zero 0 hsin_ne,
      MeasureTheory.prod_withDensity (measurable_gaussianPDF 0 v₁) (measurable_gaussianPDF 0 v₂),
      ← Measure.volume_eq_prod]
  ext A hA
  rw [hoytMeasure_def, hprod]
  change ((volume : Measure (ℝ × ℝ)).withDensity F).map rFun A = (volume.withDensity (hoytPDF φ)) A
  rw [Measure.map_apply measurable_norm2D hA, withDensity_apply _ (measurable_norm2D hA),
    ← lintegral_indicator (measurable_norm2D hA), ← lintegral_comp_polarCoord_symm,
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hpolar : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 •
      (rFun ⁻¹' A).indicator F (polarCoord.symm p) =
        A.indicator 1 p.1 * (ENNReal.ofReal p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    have hnorm : rFun (polarCoord.symm p) = p.1 := by
      simp only [rFun, polarCoord_symm_apply]
      have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
        linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq p.2
      rw [hsq, Real.sqrt_sq hr.le]
    rw [smul_eq_mul]
    by_cases hmem : p.1 ∈ A
    · have hmem' : polarCoord.symm p ∈ rFun ⁻¹' A := by
        rw [mem_preimage, hnorm]
        exact hmem
      rw [indicator_of_mem hmem, indicator_of_mem hmem', Pi.one_apply, one_mul,
        polarCoord_symm_apply, mul_comm (ENNReal.ofReal p.1)]
    · have hmem' : polarCoord.symm p ∉ rFun ⁻¹' A := by
        rw [mem_preimage, hnorm]
        exact hmem
      rw [indicator_of_notMem hmem, indicator_of_notMem hmem', mul_zero, zero_mul]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpolar, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_int : Measurable fun p : ℝ × ℝ ↦
      A.indicator 1 p.1 * (ENNReal.ofReal p.1 * F (p.1 * Real.cos p.2, p.1 * Real.sin p.2)) := by
    have hF : Measurable F := ((measurable_gaussianPDF 0 v₁).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 v₂).comp measurable_snd)
    refine ((measurable_one.indicator hA).comp measurable_fst).mul ?_
    refine (ENNReal.measurable_ofReal.comp measurable_fst).mul (hF.comp ?_)
    exact (measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
      (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))
  rw [lintegral_prod _ hmeas_int.aemeasurable]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫⁻ θ in Ioo (-π) π,
          A.indicator 1 r * (ENNReal.ofReal r * F (r * Real.cos θ, r * Real.sin θ))) =
        A.indicator (hoytPDF φ) r := by
    intro r hr
    have hr_pos : 0 < r := mem_Ioi.mp hr
    let c : ℝ := r * ((π * |Real.sin (2 * φ)|)⁻¹ * Real.exp (-(r ^ 2) / Real.sin (2 * φ) ^ 2))
    let κ : ℝ := r ^ 2 * (Real.cos (2 * φ) / Real.sin (2 * φ) ^ 2)
    have hc_nonneg : 0 ≤ c := by positivity
    have hrew : ∀ θ : ℝ, ENNReal.ofReal r * F (r * Real.cos θ, r * Real.sin θ) =
        ENNReal.ofReal c * ENNReal.ofReal (Real.exp (κ * Real.cos (2 * θ))) := by
      intro θ
      have h1 : F (r * Real.cos θ, r * Real.sin θ) =
          ENNReal.ofReal (gaussianPDFReal 0 v₁ (r * Real.cos θ) *
            gaussianPDFReal 0 v₂ (r * Real.sin θ)) := by
        simp only [F, gaussianPDF_def]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      have hreal : r * (gaussianPDFReal 0 v₁ (r * Real.cos θ) *
          gaussianPDFReal 0 v₂ (r * Real.sin θ)) = c * Real.exp (κ * Real.cos (2 * θ)) := by
        rw [hoyt_polar_integrand hφ]
        simp only [c, κ]
        ring
      rw [h1, ← ENNReal.ofReal_mul hr_pos.le, hreal, ENNReal.ofReal_mul hc_nonneg]
    have hrew' : ∀ θ : ℝ,
        A.indicator 1 r * (ENNReal.ofReal r * F (r * Real.cos θ, r * Real.sin θ)) =
        (A.indicator 1 r * ENNReal.ofReal c) * ENNReal.ofReal (Real.exp (κ * Real.cos (2 * θ))) :=
      fun θ ↦ by rw [hrew θ, ← mul_assoc]
    simp_rw [hrew']
    rw [lintegral_const_mul (A.indicator 1 r * ENNReal.ofReal c)
      (f := fun θ : ℝ ↦ ENNReal.ofReal (Real.exp (κ * Real.cos (2 * θ))))
      (ENNReal.measurable_ofReal.comp (by fun_prop))]
    have hcirc : ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (Real.exp (κ * Real.cos (2 * θ))) =
        ENNReal.ofReal (2 * π * Real.besselI 0 κ) := by
      have hint_exp : IntegrableOn (fun θ : ℝ ↦ Real.exp (κ * Real.cos (2 * θ))) (Ioc (-π) π) :=
        (by fun_prop : Continuous fun θ : ℝ ↦
          Real.exp (κ * Real.cos (2 * θ))).continuousOn.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint_exp
        (ae_of_all _ fun θ ↦ (Real.exp_pos _).le),
        ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
        circleIntegral_exp_cos_two_mul κ]
    rw [hcirc, mul_assoc, ← ENNReal.ofReal_mul hc_nonneg]
    have hprod_val : c * (2 * π * Real.besselI 0 κ) = hoytPDFReal φ r := by
      rw [hoytPDFReal_of_pos hφ hr_pos]
      simp only [c, κ]
      field_simp [Real.pi_ne_zero]
    rw [hprod_val, ← hoytPDF_eq_ofReal]
    by_cases hmem : r ∈ A
    · simp [indicator_of_mem hmem]
    · simp [indicator_of_notMem hmem]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  refine setLIntegral_eq_of_support_subset ?_
  intro r hr
  by_contra hnot
  have hrle : r ≤ 0 := not_lt.mp hnot
  apply hr
  by_cases hmem : r ∈ A
  · simp [indicator_of_mem hmem, hoytPDF_of_nonpos hrle]
  · simp [indicator_of_notMem hmem]

/-- For `Real.sin (2 * φ) ≠ 0`, the identity map on `(ℝ, hoytMeasure φ)` has a Lebesgue density. -/
theorem hasPDF_hoytMeasure {φ : ℝ} (hφ : Real.sin (2 * φ) ≠ 0) :
    HasPDF (id : ℝ → ℝ) (hoytMeasure φ) volume :=
  (by rw [← hoytMeasure_eq_withDensity hφ]; exact HasLaw.id :
    HasLaw (id : ℝ → ℝ) (volume.withDensity (hoytPDF φ)) (hoytMeasure φ)).hasPDF
    (measurable_hoytPDF φ).aemeasurable

/-- Any random variable with law `hoytMeasure φ` (`Real.sin (2 * φ) ≠ 0`) admits a Lebesgue
density. -/
theorem HasLaw.hasPDF_hoytMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {φ : ℝ} (hφ : Real.sin (2 * φ) ≠ 0) (hX : HasLaw X (hoytMeasure φ) P) :
    HasPDF X P volume := by
  rw [hoytMeasure_eq_withDensity hφ] at hX
  exact hX.hasPDF (measurable_hoytPDF φ).aemeasurable

/-- The canonical Lebesgue density of any random variable with law `hoytMeasure φ`
(`Real.sin (2 * φ) ≠ 0`) agrees almost everywhere with `hoytPDF φ`. -/
theorem pdf_eq_hoytPDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {φ : ℝ} (hφ : Real.sin (2 * φ) ≠ 0) (hX : HasLaw X (hoytMeasure φ) P) :
    pdf X P volume =ᵐ[volume] hoytPDF φ := by
  rw [hoytMeasure_eq_withDensity hφ] at hX
  exact hX.pdf_eq (measurable_hoytPDF φ).aemeasurable

end HoytMeasure

/-! ### 3. Two-dimensional centered Gaussian norm and moments -/

section GaussianNorm

/-- For any `2 × 2` real positive semidefinite matrix `S`, the fourth moment of the Euclidean norm
under the centered bivariate Gaussian `multivariateGaussian 0 S` equals
`3 * (S 0 0 + S 1 1) ^ 2 - 4 * S.det`. -/
theorem integral_norm_pow_four_multivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) :
    ∫ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 4 ∂(multivariateGaussian 0 S) =
      3 * (S 0 0 + S 1 1) ^ 2 - 4 * S.det := by
  have hnorm (z : EuclideanSpace ℝ (Fin 2)) :
      ‖z‖ ^ 4 = z 0 * z 0 * z 0 * z 0 + 2 * (z 0 * z 0 * z 1 * z 1) +
        z 1 * z 1 * z 1 * z 1 := by
    have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hsq]
    ring
  have hint40 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0 * z 0 * z 0)
      (multivariateGaussian 0 S) := by
    have h := TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) 0 S ![4, 0]
    refine h.congr (.of_forall fun z ↦ ?_)
    simp [Fin.prod_univ_two]
    ring
  have hint22 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0 * z 1 * z 1)
      (multivariateGaussian 0 S) := by
    have h := TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) 0 S ![2, 2]
    refine h.congr (.of_forall fun z ↦ ?_)
    simp [Fin.prod_univ_two]
    ring
  have hint04 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 1 * z 1 * z 1)
      (multivariateGaussian 0 S) := by
    have h := TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) 0 S ![0, 4]
    refine h.congr (.of_forall fun z ↦ ?_)
    simp [Fin.prod_univ_two]
    ring
  simp_rw [hnorm]
  rw [integral_add (f := fun z : EuclideanSpace ℝ (Fin 2) ↦
      z 0 * z 0 * z 0 * z 0 + 2 * (z 0 * z 0 * z 1 * z 1))
      (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 1 * z 1 * z 1)
      (hint40.add (hint22.const_mul 2)) hint04,
    integral_add (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0 * z 0 * z 0)
      (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * (z 0 * z 0 * z 1 * z 1))
      hint40 (hint22.const_mul 2),
    integral_const_mul (μ := multivariateGaussian 0 S) 2
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0 * z 1 * z 1),
    TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hS 0 0 0 0,
    TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hS 0 0 1 1,
    TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hS 1 1 1 1]
  have hsym : S 1 0 = S 0 1 := by
    have hH := hS.isHermitian
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hH.eq
  rw [Matrix.det_fin_two S, hsym]
  ring

/-- The Euclidean norm of a centered `2`-dimensional Gaussian with diagonal covariance
`![cos² φ, sin² φ]` has law `hoytMeasure φ`. -/
theorem map_norm_multivariateGaussian_diagonal_cos_sin (φ : ℝ) :
    (multivariateGaussian 0 (Matrix.diagonal ![Real.cos φ ^ 2, Real.sin φ ^ 2])).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) = hoytMeasure φ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.cos φ, Real.sin φ]
  have hLcov : L * 1 * L.transpose = Matrix.diagonal ![Real.cos φ ^ 2, Real.sin φ ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, sq]
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one L 0
  rw [hLcov, map_zero, zero_add] at haff
  simp only [add_zero] at haff
  rw [← haff, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map continuous_norm.measurable (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)
  have hpi : (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map e =
      (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq
  have hscale : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (Prod.map (fun t : ℝ ↦ Real.cos φ * t) (fun t : ℝ ↦ Real.sin φ * t)) =
      (gaussianReal 0 ⟨Real.cos φ ^ 2, sq_nonneg _⟩).prod
        (gaussianReal 0 ⟨Real.sin φ ^ 2, sq_nonneg _⟩) := by
    rw [← Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
      (f := fun t : ℝ ↦ Real.cos φ * t) (g := fun t : ℝ ↦ Real.sin φ * t)
      (by fun_prop) (by fun_prop),
      gaussianReal_map_const_mul, gaussianReal_map_const_mul]
    congr 1
    · congr 1
      · rw [mul_zero]
      · apply NNReal.eq; change Real.cos φ ^ 2 * 1 = Real.cos φ ^ 2; ring
    · congr 1
      · rw [mul_zero]
      · apply NNReal.eq; change Real.sin φ ^ 2 * 1 = Real.sin φ ^ 2; ring
  rw [hoytMeasure_def, ← hscale, ← hpi,
    Measure.map_map measurable_norm2D (by fun_prop),
    Measure.map_map (by fun_prop) e.measurable]
  refine congrArg (Measure.map · (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) ?_
  ext x
  simp only [Function.comp_apply, e, MeasurableEquiv.piFinTwo_apply, Prod.map_apply]
  have hLx : ‖L.toEuclideanLin (WithLp.toLp 2 x)‖ =
      Real.sqrt ((Real.cos φ * x 0) ^ 2 + (Real.sin φ * x 1) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    congr 1
    have hmul : (L.toEuclideanLin (WithLp.toLp 2 x)).ofLp = L.mulVec x := by
      simpa only [Matrix.mulVecLin_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) L (WithLp.toLp 2 x)
    simp only [hmul, L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_mul, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hLx

private lemma exists_orth_diag_fin_two {a b c lam : ℝ}
    (hsq : (a - b) ^ 2 + 4 * c ^ 2 = (2 * lam) ^ 2) :
    ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧
      (a - b) / 2 * (u ^ 2 - v ^ 2) + 2 * c * u * v = lam ∧
      c * (u ^ 2 - v ^ 2) - 2 * ((a - b) / 2) * u * v = 0 := by
  set d : ℝ := (a - b) / 2
  have hdc : d ^ 2 + c ^ 2 = lam ^ 2 := by
    have h2 : (2 * d) ^ 2 + 4 * c ^ 2 = (2 * lam) ^ 2 := by
      rw [show 2 * d = a - b by simp only [d]; ring]
      exact hsq
    linarith
  by_cases hlam : lam = 0
  · subst hlam
    have hd0 : d = 0 := by nlinarith [sq_nonneg d, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg d, sq_nonneg c]
    refine ⟨1, 0, by norm_num, by simp [d, hd0, hc0], by simp [d, hd0, hc0]⟩
  · have hunit : (d / lam) ^ 2 + (c / lam) ^ 2 = 1 := by
      field_simp [hlam]
      exact hdc
    by_cases hneg : d / lam = -1
    · have hc0 : c = 0 := by
        have : (c / lam) ^ 2 = 0 := by linarith [hunit, show (d / lam) ^ 2 = 1 by rw [hneg]; ring]
        exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp this)).resolve_right hlam
      have hdlam : d = -lam := by
        rw [div_eq_iff hlam] at hneg
        linarith
      refine ⟨0, 1, by norm_num, ?_, ?_⟩
      · simp [d, hc0, hdlam]
      · simp [d, hc0]
    · have hdle : (d / lam) ^ 2 ≤ 1 := by linarith [sq_nonneg (c / lam), hunit]
      have hgt : -1 < d / lam := lt_of_not_ge fun h ↦ hneg (by nlinarith)
      have hpos : 0 < (1 + d / lam) / 2 := by linarith
      let u : ℝ := Real.sqrt ((1 + d / lam) / 2)
      let v : ℝ := (c / lam) / (2 * u)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr hpos
      have husq : u ^ 2 = (1 + d / lam) / 2 := Real.sq_sqrt hpos.le
      have hvsq : v ^ 2 = (1 - d / lam) / 2 := by
        have h1 : 1 - (d / lam) ^ 2 = (1 - d / lam) * (1 + d / lam) := by ring
        have hc2 : (c / lam) ^ 2 = (1 - d / lam) * (1 + d / lam) := by linarith [hunit, h1]
        have h1p : 1 + d / lam ≠ 0 := by linarith
        have hld : lam + d ≠ 0 := by
          intro h
          apply h1p
          field_simp [hlam]
          linarith
        calc
          v ^ 2 = (c / lam) ^ 2 / (4 * u ^ 2) := by simp only [v]; ring
          _ = ((1 - d / lam) * (1 + d / lam)) / (4 * ((1 + d / lam) / 2)) := by rw [hc2, husq]
          _ = (1 - d / lam) / 2 := by field_simp [hlam, hld]; ring
      have huv_sum : u ^ 2 + v ^ 2 = 1 := by linarith [husq, hvsq]
      have huv_diff : u ^ 2 - v ^ 2 = d / lam := by linarith [husq, hvsq]
      have h2uv : 2 * u * v = c / lam := by
        simp only [v]
        field_simp [hu_pos.ne']
      refine ⟨u, v, huv_sum, ?_, ?_⟩
      · rw [huv_diff, show 2 * c * u * v = c * (2 * u * v) by ring, h2uv]
        field_simp [hlam]
        exact hdc
      · rw [huv_diff, show 2 * d * u * v = d * (2 * u * v) by ring, h2uv]
        ring

/-- For any `2 × 2` real positive semidefinite matrix `S` with unit trace `S 0 0 + S 1 1 = 1`
and any angle `φ` satisfying `Real.cos (2 * φ) ^ 2 = (S 0 0 - S 1 1) ^ 2 + 4 * S 0 1 ^ 2`, the
Euclidean norm `‖Z‖` of `Z ∼ multivariateGaussian 0 S` has law `hoytMeasure φ`. -/
theorem map_norm_multivariateGaussian_eq_hoytMeasure {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (htr : S 0 0 + S 1 1 = 1) {φ : ℝ}
    (hcos : Real.cos (2 * φ) ^ 2 = (S 0 0 - S 1 1) ^ 2 + 4 * S 0 1 ^ 2) :
    (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) = hoytMeasure φ := by
  have hsym : S 1 0 = S 0 1 := by
    have hH := hS.isHermitian
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hH.eq
  have hcos_sq : (S 0 0 - S 1 1) ^ 2 + 4 * S 0 1 ^ 2 = (2 * (Real.cos (2 * φ) / 2)) ^ 2 := by
    rw [← hcos]; ring
  obtain ⟨u, v, huv, hd, hc⟩ := exists_orth_diag_fin_two hcos_sq
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => u
    | 0, 1 => v
    | 1, 0 => -v
    | 1, 1 => u
  have hR_norm (z : EuclideanSpace ℝ (Fin 2)) : ‖R.toEuclideanLin z‖ = ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (R.toEuclideanLin z)), ← Real.sqrt_sq (norm_nonneg z),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1
    have hmul : (R.toEuclideanLin z).ofLp = R.mulVec z.ofLp := by
      simpa only [Matrix.mulVecLin_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) R z
    simp only [hmul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, R, Matrix.of_apply]
    linear_combination (z 0 ^ 2 + z 1 ^ 2) * huv
  have hcos2 : Real.cos φ ^ 2 = 1 / 2 + Real.cos (2 * φ) / 2 := Real.cos_sq φ
  have hsin2 : Real.sin φ ^ 2 = 1 / 2 - Real.cos (2 * φ) / 2 := by
    linarith [Real.sin_sq_add_cos_sq φ, hcos2]
  have hRSR : R * S * R.transpose = Matrix.diagonal ![Real.cos φ ^ 2, Real.sin φ ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, hsym, hcos2, hsin2]
    · linear_combination (u ^ 2 + v ^ 2) * (htr / 2) + hd + huv / 2
    · linear_combination hc
    · linear_combination hc
    · linear_combination (u ^ 2 + v ^ 2) * (htr / 2) - hd + huv / 2
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) hS R 0
  rw [map_zero, zero_add, hRSR] at haff
  simp only [add_zero] at haff
  have hcongr : (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) =
      (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖R.toEuclideanLin z‖) := by
    congr 1
    ext z
    exact (hR_norm z).symm
  have hcomp : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖R.toEuclideanLin z‖) =
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖) ∘ fun x ↦ R.toEuclideanLin x := rfl
  rw [hcongr, hcomp, ← Measure.map_map continuous_norm.measurable (by fun_prop), haff,
    map_norm_multivariateGaussian_diagonal_cos_sin]

/-- The second moment of `hoytMeasure φ` equals `1` for every `φ : ℝ`. -/
theorem integral_sq_hoytMeasure (φ : ℝ) :
    ∫ x, x ^ 2 ∂(hoytMeasure φ) = 1 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.cos φ ^ 2, Real.sin φ ^ 2]
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> dsimp <;> positivity
  rw [← map_norm_multivariateGaussian_diagonal_cos_sin φ,
    integral_map continuous_norm.aemeasurable (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hz0 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2)
      (multivariateGaussian 0 S) := by
    simpa [Fin.prod_univ_two] using
      TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) 0 S ![2, 0]
  have hz1 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2)
      (multivariateGaussian 0 S) := by
    simpa [Fin.prod_univ_two] using
      TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin 2)) 0 S ![0, 2]
  rw [integral_add hz0 hz1]
  have hm0 : (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) =
      gaussianReal 0 (S 0 0).toNNReal := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := 0)
    simpa using hmp.map_eq
  have hm1 : (multivariateGaussian 0 S).map (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) =
      gaussianReal 0 (S 1 1).toNNReal := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := 1)
    simpa using hmp.map_eq
  have hi0 : ∫ z : EuclideanSpace ℝ (Fin 2), z 0 ^ 2 ∂(multivariateGaussian 0 S) =
      Real.cos φ ^ 2 := by
    rw [← integral_map
        (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _),
      hm0]
    dsimp only
    rw [TauCeti.Probability.integral_sq_gaussianReal]
    simp [S, Real.coe_toNNReal _ (sq_nonneg _)]
  have hi1 : ∫ z : EuclideanSpace ℝ (Fin 2), z 1 ^ 2 ∂(multivariateGaussian 0 S) =
      Real.sin φ ^ 2 := by
    rw [← integral_map
        (by fun_prop : Measurable fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1).aemeasurable
        (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _),
      hm1]
    dsimp only
    rw [TauCeti.Probability.integral_sq_gaussianReal]
    simp [S, Real.coe_toNNReal _ (sq_nonneg _)]
  rw [hi0, hi1, Real.cos_sq_add_sin_sq]

/-- The fourth moment of `hoytMeasure φ` equals `2 + Real.cos (2 * φ) ^ 2` for every `φ : ℝ`. -/
theorem integral_pow_four_hoytMeasure (φ : ℝ) :
    ∫ x, x ^ 4 ∂(hoytMeasure φ) = 2 + Real.cos (2 * φ) ^ 2 := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![Real.cos φ ^ 2, Real.sin φ ^ 2]
  have hS : S.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    fin_cases i <;> dsimp <;> positivity
  rw [← map_norm_multivariateGaussian_diagonal_cos_sin φ,
    integral_map continuous_norm.aemeasurable (by fun_prop),
    integral_norm_pow_four_multivariateGaussian hS]
  have htr : S 0 0 + S 1 1 = 1 := by
    simp [S, Real.cos_sq_add_sin_sq]
  have hdet : S.det = Real.cos φ ^ 2 * Real.sin φ ^ 2 := by
    simp [S]
  have hsin2 : 4 * (Real.cos φ ^ 2 * Real.sin φ ^ 2) = Real.sin (2 * φ) ^ 2 := by
    rw [Real.sin_two_mul]
    ring
  rw [htr, hdet, hsin2]
  linarith [Real.sin_sq_add_cos_sq (2 * φ)]

end GaussianNorm

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `ℝ`: at `φ = π / 4`, `hoytMeasure (π / 4)` has a Lebesgue
density equal to the standard Rayleigh density `2 * x * exp (-x²)` on `(0, ∞)` and fourth moment
`2`. -/
theorem exists_hoytMeasure_hasPDF_witness :
    ∃ φ : ℝ, Real.sin (2 * φ) ≠ 0 ∧
      HasPDF (id : ℝ → ℝ) (hoytMeasure φ) volume ∧
      (∀ x > 0, hoytPDFReal φ x = 2 * x * Real.exp (-(x ^ 2))) ∧
      ∫ x, x ^ 4 ∂(hoytMeasure φ) = 2 := by
  refine ⟨π / 4, ?_, hasPDF_hoytMeasure ?_, ?_, ?_⟩
  · simp [show 2 * (π / 4) = π / 2 by ring]
  · simp [show 2 * (π / 4) = π / 2 by ring]
  · intro x hx
    simp [hoytPDFReal_pi_div_four, hx]
  · rw [integral_pow_four_hoytMeasure]
    simp [show 2 * (π / 4) = π / 2 by ring]

/-- Sharpness separation witness: the Rayleigh case `hoytMeasure (π / 4)` (fourth moment `2`) is
distinct from the degenerate half-normal boundary `hoytMeasure 0` (fourth moment `3`). -/
theorem hoytMeasure_pi_div_four_ne_hoytMeasure_zero :
    hoytMeasure (π / 4) ≠ hoytMeasure 0 := by
  intro h
  have h4 := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ^ 4 ∂μ) h
  rw [integral_pow_four_hoytMeasure, integral_pow_four_hoytMeasure] at h4
  have h2 : 2 * (π / 4) = π / 2 := by ring
  rw [h2, Real.cos_pi_div_two] at h4
  norm_num at h4

end Witnesses

end ProbabilityTheory
