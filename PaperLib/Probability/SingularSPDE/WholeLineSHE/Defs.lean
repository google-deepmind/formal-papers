module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Basic
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Extension
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.CovarianceBilinDual

/-!
# Whole-Line 1D Multiplicative SHE Definitions: Heat Kernel, Walsh Integral, and Martingale Problem

Core definitions and basic (under standard Lean axioms) API for the 1D whole-line multiplicative
stochastic heat
equation $\partial_t \mathcal{Z} = \frac{\alpha}{2}\partial_{xx}\mathcal{Z} +
\lambda \mathcal{Z}\,\xi$, re-exported publicly by
`PaperLib.Probability.SingularSPDE.WholeLineSHE`.

## Main declarations

* Heat kernel & propagator: `lineHeatKernel`, `lineHeatPropagator`, `lineHeatKernel_pos`,
  `integral_lineHeatKernel`, `lineHeatKernel_convolution`, `lineHeatPropagator_exp`,
  `HasSubexpGrowth`.
* Space-time white noise & Walsh integral: `posHalfLineSpaceTimeMeasure`,
  `IsLineSpaceTimeWhiteNoise`, `lineWalshPredictableSubspace`, `IsLinePredictableWalshIntegrand`,
  `IsLineWalshIntegralFor`, `exists_isLineSpaceTimeWhiteNoise_nontrivial`.
* Mild & martingale SHE predicates: `HasExpGrowthBound`, `IsStrictPositivePath`,
  `restrictContinuousToPos`, `lineSheMildIntegrand`, `IsWholeLineMildSheSolution`,
  `lineNarrowWedgeMildIntegrand`, `IsNarrowWedgeMildSheSolution`, `IsAeMartingaleOn`,
  `lineSpatialPairing`, `sheLinearMartingale`, `sheQuadMartingale`,
  `IsWholeLineSheMartingaleSolution`, `shePosLinearMartingale`, `shePosQuadMartingale`,
  `IsNarrowWedgeSheMartingaleSolution`.
* Base cases (under standard Lean axioms) & sharpness witnesses:
  `lineCaloricExpPath`, `isWholeLineMildSheSolution_zero_coupling_exp`,
  `isWholeLineSheMartingaleSolution_zero_coupling_exp`, `lineNarrowWedgeCaloricPath`,
  `isNarrowWedgeMildSheSolution_zero_coupling`, `isWholeLineMildSheSolution_zero_init`,
  `isWholeLineSheMartingaleSolution_zero_init`, `zero_init_she_not_strictPositivePath`,
  `zero_diffusivity_compactBump_not_strictPositivePath`, `not_hasExpGrowthBound_exp_sq`,
  `not_isAeMartingaleOn_linear_drift`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution

namespace ProbabilityTheory

/-! ### Whole-Line Heat Kernel, Propagator, and Sub-Exponential Growth (in Lean with standard
axioms) -/

section HeatKernelAndPropagator

/-- Fundamental solution $G_\alpha(t, x) = (2\pi\alpha t)^{-1/2}\exp(-x^2 / (2\alpha t))$ of
$\partial_t u = \frac{\alpha}{2}\partial_{xx} u$ on $\mathbb{R}$ for $\alpha > 0, t > 0$,
extended by $0$ otherwise. -/
noncomputable def lineHeatKernel (α t x : ℝ) : ℝ :=
  if 0 < α ∧ 0 < t then
    (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * α * t))
  else 0

/-- Definitional formula for `lineHeatKernel`. -/
lemma lineHeatKernel_def (α t x : ℝ) : lineHeatKernel α t x = if 0 < α ∧ 0 < t then
    (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * α * t)) else 0 := rfl

/-- Explicit Gaussian formula for `lineHeatKernel` when $\alpha > 0$ and $t > 0$. -/
@[simp, grind =] lemma lineHeatKernel_of_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    lineHeatKernel α t x =
      (2 * Real.pi * α * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2) / (2 * α * t)) := by
  simp [lineHeatKernel, hα, ht]

/-- `lineHeatKernel` vanishes for nonpositive diffusivity $\alpha \le 0$. -/
@[simp, grind =] lemma lineHeatKernel_of_alpha_nonpos {α : ℝ} (hα : α ≤ 0) (t x : ℝ) :
    lineHeatKernel α t x = 0 := by simp [lineHeatKernel, not_lt.mpr hα]

/-- `lineHeatKernel` vanishes for nonpositive time $t \le 0$. -/
@[simp, grind =] lemma lineHeatKernel_of_time_nonpos {t : ℝ} (ht : t ≤ 0) (α x : ℝ) :
    lineHeatKernel α t x = 0 := by simp [lineHeatKernel, not_lt.mpr ht]

/-- Spatial evenness $G_\alpha(t, -x) = G_\alpha(t, x)$. -/
@[simp, grind =] lemma lineHeatKernel_neg (α t x : ℝ) :
    lineHeatKernel α t (-x) = lineHeatKernel α t x := by simp [lineHeatKernel_def]

/-- Bridge to `TauCeti.heatKernel` on $\mathbb{R}$: $G_\alpha(t, x) = K_{\alpha t / 2}(x)$. -/
theorem lineHeatKernel_eq_tauCeti_heatKernel {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    lineHeatKernel α t x = TauCeti.heatKernel (α * t / 2) x := by
  rw [lineHeatKernel_of_pos hα ht, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs, sq_abs, show 4 * Real.pi * (α * t / 2) = 2 * Real.pi * α * t by ring,
    show 4 * (α * t / 2) = 2 * α * t by ring]
  congr 2; ring

/-- Strict positivity $G_\alpha(t, x) > 0$ for $\alpha > 0$ and $t > 0$. -/
theorem lineHeatKernel_pos {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    0 < lineHeatKernel α t x := by
  rw [lineHeatKernel_eq_tauCeti_heatKernel hα ht]; exact TauCeti.heatKernel_pos (by positivity) x

/-- Nonnegativity $G_\alpha(t, x) \ge 0$ for all $\alpha, t, x \in \mathbb{R}$. -/
theorem lineHeatKernel_nonneg (α t x : ℝ) : 0 ≤ lineHeatKernel α t x := by
  by_cases h : 0 < α ∧ 0 < t
  · exact (lineHeatKernel_pos h.1 h.2 x).le
  · simp [lineHeatKernel, h]

/-- Spatial integrability of $G_\alpha(t, \cdot)$ for $\alpha > 0$ and $t > 0$. -/
theorem integrable_lineHeatKernel {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (lineHeatKernel α t) := by
  rw [show lineHeatKernel α t = TauCeti.heatKernel (α * t / 2) from
    funext (lineHeatKernel_eq_tauCeti_heatKernel hα ht)]
  exact TauCeti.integrable_heatKernel (by positivity)

/-- Unit total spatial mass $\int_{\mathbb{R}} G_\alpha(t, x)\,\mathrm{d}x = 1$. -/
theorem integral_lineHeatKernel {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    (∫ x : ℝ, lineHeatKernel α t x) = 1 := by
  rw [show lineHeatKernel α t = TauCeti.heatKernel (α * t / 2) from
    funext (lineHeatKernel_eq_tauCeti_heatKernel hα ht)]
  exact TauCeti.integral_heatKernel (by positivity)

/-- Chapman–Kolmogorov identity
$\int_{\mathbb{R}} G_\alpha(s, x - y) G_\alpha(t, y)\,\mathrm{d}y = G_\alpha(s + t, x)$. -/
theorem lineHeatKernel_convolution {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, lineHeatKernel α s (x - y) * lineHeatKernel α t y) = lineHeatKernel α (s + t) x := by
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel (E := ℝ)
    (t := α * t / 2) (s := α * s / 2) (by positivity) (by positivity)) x
  rw [convolution_def, show α * t / 2 + α * s / 2 = α * (s + t) / 2 by ring,
    ← lineHeatKernel_eq_tauCeti_heatKernel hα (add_pos hs ht) x] at hconv
  refine (integral_congr_ae (.of_forall fun y ↦ ?_)).trans hconv
  rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, lineHeatKernel_eq_tauCeti_heatKernel hα hs,
    lineHeatKernel_eq_tauCeti_heatKernel hα ht, mul_comm]

/-- Whole-line heat propagator $(P_t^\alpha f)(x) = \int_{\mathbb{R}} G_\alpha(t, x - y) f(y)\,
\mathrm{d}y$. -/
noncomputable def lineHeatPropagator (α t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, lineHeatKernel α t (x - y) * f y

/-- Definitional formula for `lineHeatPropagator`. -/
lemma lineHeatPropagator_def (α t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    lineHeatPropagator α t f x = ∫ y : ℝ, lineHeatKernel α t (x - y) * f y := rfl

/-- `lineHeatPropagator` annihilates the zero function. -/
@[simp, grind =] lemma lineHeatPropagator_zero_fun (α t x : ℝ) :
    lineHeatPropagator α t 0 x = 0 := by simp [lineHeatPropagator_def]

/-- `lineHeatPropagator` preserves constant functions for $\alpha > 0$ and $t > 0$. -/
theorem lineHeatPropagator_const {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (c x : ℝ) :
    lineHeatPropagator α t (fun _ ↦ c) x = c := by
  rw [lineHeatPropagator_def, MeasureTheory.integral_mul_const,
    show (fun y : ℝ ↦ lineHeatKernel α t (x - y)) = fun y ↦ lineHeatKernel α t (y - x) from
      funext fun y ↦ by rw [← lineHeatKernel_neg, neg_sub],
    integral_sub_right_eq_self (lineHeatKernel α t) x, integral_lineHeatKernel hα ht, one_mul]

/-- Gaussian exponential identity $(P_t^\alpha e^{(\cdot)})(x) = e^{x + \alpha t / 2}$. -/
theorem lineHeatPropagator_exp {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (x : ℝ) :
    lineHeatPropagator α t Real.exp x = Real.exp (x + α * t / 2) := by
  rw [lineHeatPropagator_def]
  have hcongr : (fun y : ℝ ↦ lineHeatKernel α t (x - y) * Real.exp y) =
      fun y : ℝ ↦ Real.exp (x + α * t / 2) * lineHeatKernel α t (y - (x + α * t)) := by
    ext y; rw [lineHeatKernel_of_pos hα ht, lineHeatKernel_of_pos hα ht]
    have hsq : -(x - y) ^ 2 / (2 * α * t) + y =
        (x + α * t / 2) + -(y - (x + α * t)) ^ 2 / (2 * α * t) := by
      have : 2 * α * t ≠ 0 := by positivity
      field_simp; ring
    rw [mul_assoc, ← Real.exp_add, hsq, Real.exp_add]; ring
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_sub_right_eq_self (lineHeatKernel α t) (x + α * t),
    integral_lineHeatKernel hα ht, mul_one]

/-- Semigroup action $P_s^\alpha(G_\alpha(t, \cdot))(x) = G_\alpha(s + t, x)$. -/
theorem lineHeatPropagator_lineHeatKernel {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    (x : ℝ) : lineHeatPropagator α s (lineHeatKernel α t) x = lineHeatKernel α (s + t) x :=
  lineHeatKernel_convolution hα hs ht x

/-- Sub-exponential spatial growth $|z_0(x)| \le C \exp(\kappa |x|)$ on $\mathbb{R}$. -/
def HasSubexpGrowth (z₀ : ℝ → ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ κ ≥ (0 : ℝ), ∀ x : ℝ, |z₀ x| ≤ C * Real.exp (κ * |x|)

/-- Definitional characterization of `HasSubexpGrowth`. -/
@[simp, grind =] lemma hasSubexpGrowth_iff (z₀ : ℝ → ℝ) : HasSubexpGrowth z₀ ↔
    ∃ C ≥ (0 : ℝ), ∃ κ ≥ (0 : ℝ), ∀ x : ℝ, |z₀ x| ≤ C * Real.exp (κ * |x|) := Iff.rfl

/-- The zero function has sub-exponential growth. -/
theorem hasSubexpGrowth_zero : HasSubexpGrowth 0 := ⟨0, le_rfl, 0, le_rfl, fun _ ↦ by simp⟩

/-- Positive witness: `Real.exp` satisfies `HasSubexpGrowth`. -/
theorem hasSubexpGrowth_exp : HasSubexpGrowth Real.exp :=
  ⟨1, zero_le_one, 1, zero_le_one, fun x ↦ by
    rw [abs_of_pos (Real.exp_pos x), one_mul, one_mul]; exact Real.exp_le_exp.mpr (le_abs_self x)⟩

/-- Non-tautology witness: $x \mapsto e^{x^2}$ fails `HasSubexpGrowth`. -/
theorem not_hasSubexpGrowth_exp_sq : ¬ HasSubexpGrowth (fun x ↦ Real.exp (x ^ 2)) := by
  rintro ⟨C, _, κ, _, hbound⟩; let x : ℝ := κ + max C 1 + 1
  have hle := hbound x
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (by dsimp [x]; linarith [le_max_right C 1])] at hle
  have hC : C < Real.exp (max C 1) :=
    (le_max_left C 1).trans_lt ((Real.add_one_le_exp (max C 1)).trans_lt' (by linarith))
  have hmul : C * Real.exp (κ * x) ≤ Real.exp (max C 1 + κ * x) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right hC.le (Real.exp_pos _).le
  linarith [Real.exp_lt_exp.mpr (by have := le_max_right C 1; dsimp [x]; nlinarith :
    max C 1 + κ * x < x ^ 2)]

end HeatKernelAndPropagator

/-! ### Space-Time White Noise, Walsh Integral, Mild SHE, and Martingale Problem (in Lean with
standard axioms) -/

section WhiteNoiseAndWalsh

/-- Two-dimensional Lebesgue space-time measure on $(0, \infty) \times \mathbb{R}$. -/
noncomputable def posHalfLineSpaceTimeMeasure : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ)

/-- Definitional formula for `posHalfLineSpaceTimeMeasure`. -/
lemma posHalfLineSpaceTimeMeasure_def : posHalfLineSpaceTimeMeasure =
    ((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ) := rfl

/-- The half-line space-time Lebesgue measure `posHalfLineSpaceTimeMeasure` is $\sigma$-finite. -/
instance instSigmaFinitePosHalfLineSpaceTimeMeasure : SigmaFinite posHalfLineSpaceTimeMeasure :=
  inferInstanceAs (SigmaFinite (((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ)))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Centered Gaussian whole-line space-time white noise on $L^2((0, \infty) \times \mathbb{R})$. -/
structure IsLineSpaceTimeWhiteNoise (μ : Measure Ω) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : Prop where
  /-- Joint Gaussianity of the process `W`. -/
  isGaussianProcess : IsGaussianProcess W μ
  /-- Vanishing at the zero test function almost surely. -/
  map_zero : W 0 =ᵐ[μ] 0
  /-- Almost-sure additivity on $L^2((0, \infty) \times \mathbb{R})$. -/
  map_add : ∀ φ₁ φ₂, MemLp φ₁ 2 posHalfLineSpaceTimeMeasure →
    MemLp φ₂ 2 posHalfLineSpaceTimeMeasure → W (φ₁ + φ₂) =ᵐ[μ] W φ₁ + W φ₂
  /-- Almost-sure scalar homogeneity on $L^2((0, \infty) \times \mathbb{R})$. -/
  map_smul : ∀ (c : ℝ) φ, MemLp φ 2 posHalfLineSpaceTimeMeasure → W (c • φ) =ᵐ[μ] c • W φ
  /-- Centered expectation on $L^2((0, \infty) \times \mathbb{R})$. -/
  integral_eq_zero : ∀ φ, MemLp φ 2 posHalfLineSpaceTimeMeasure → ∫ om, W φ om ∂μ = 0
  /-- $L^2((0, \infty) \times \mathbb{R})$ covariance isometry. -/
  integral_mul_eq : ∀ φ₁ φ₂, MemLp φ₁ 2 posHalfLineSpaceTimeMeasure →
    MemLp φ₂ 2 posHalfLineSpaceTimeMeasure →
    ∫ om, W φ₁ om * W φ₂ om ∂μ = ∫ z, φ₁ z * φ₂ z ∂posHalfLineSpaceTimeMeasure

/-- Definitional unpacking characterization of `IsLineSpaceTimeWhiteNoise`. -/
@[simp, grind =] lemma isLineSpaceTimeWhiteNoise_iff (μ : Measure Ω)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : IsLineSpaceTimeWhiteNoise μ W ↔
      IsGaussianProcess W μ ∧ W 0 =ᵐ[μ] 0 ∧
        (∀ φ₁ φ₂, MemLp φ₁ 2 posHalfLineSpaceTimeMeasure →
          MemLp φ₂ 2 posHalfLineSpaceTimeMeasure → W (φ₁ + φ₂) =ᵐ[μ] W φ₁ + W φ₂) ∧
        (∀ (c : ℝ) φ, MemLp φ 2 posHalfLineSpaceTimeMeasure → W (c • φ) =ᵐ[μ] c • W φ) ∧
        (∀ φ, MemLp φ 2 posHalfLineSpaceTimeMeasure → ∫ om, W φ om ∂μ = 0) ∧
        (∀ φ₁ φ₂, MemLp φ₁ 2 posHalfLineSpaceTimeMeasure →
          MemLp φ₂ 2 posHalfLineSpaceTimeMeasure →
          ∫ om, W φ₁ om * W φ₂ om ∂μ = ∫ z, φ₁ z * φ₂ z ∂posHalfLineSpaceTimeMeasure) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- The underlying measure of a whole-line space-time white noise is a probability measure. -/
lemma IsLineSpaceTimeWhiteNoise.isProbabilityMeasure {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) : IsProbabilityMeasure μ :=
  hW.isGaussianProcess.isProbabilityMeasure

/-- Every coordinate evaluation $W(\varphi)$ of a whole-line white noise belongs to $L^2(\mu)$. -/
lemma IsLineSpaceTimeWhiteNoise.memLp_two {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) (φ : ℝ × ℝ → ℝ) : MemLp (W φ) 2 μ :=
  (hW.isGaussianProcess.hasGaussianLaw_eval φ).memLp_two

/-- Covariance isometry of `ProbabilityTheory.IsLineSpaceTimeWhiteNoise`. -/
theorem IsLineSpaceTimeWhiteNoise.covariance_eq {μ : Measure Ω} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W) {φ₁ φ₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp φ₁ 2 posHalfLineSpaceTimeMeasure) (h₂ : MemLp φ₂ 2 posHalfLineSpaceTimeMeasure) :
    cov[W φ₁, W φ₂; μ] = ∫ z, φ₁ z * φ₂ z ∂posHalfLineSpaceTimeMeasure := by
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  rw [covariance_eq_sub (hW.memLp_two φ₁) (hW.memLp_two φ₂), hW.integral_eq_zero φ₁ h₁, zero_mul,
    sub_zero]
  simpa [Pi.mul_apply] using hW.integral_mul_eq φ₁ φ₂ h₁ h₂

/-- Almost-sure modification preserves `IsLineSpaceTimeWhiteNoise`. -/
theorem IsLineSpaceTimeWhiteNoise.congr {μ : Measure Ω} {W₁ W₂ : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsLineSpaceTimeWhiteNoise μ W₁) (h : ∀ φ, W₁ φ =ᵐ[μ] W₂ φ) :
    IsLineSpaceTimeWhiteNoise μ W₂ where
  isGaussianProcess := hW.isGaussianProcess.congr h
  map_zero := (h 0).symm.trans hW.map_zero
  map_add φ₁ φ₂ h₁ h₂ :=
    ((h (φ₁ + φ₂)).symm.trans (hW.map_add φ₁ φ₂ h₁ h₂)).trans ((h φ₁).add (h φ₂))
  map_smul c φ hφ := ((h (c • φ)).symm.trans (hW.map_smul c φ hφ)).trans ((h φ).const_smul c)
  integral_eq_zero φ hφ := (integral_congr_ae (h φ).symm).trans (hW.integral_eq_zero φ hφ)
  integral_mul_eq φ₁ φ₂ h₁ h₂ :=
    (integral_congr_ae ((h φ₁).symm.mul (h φ₂).symm)).trans (hW.integral_mul_eq φ₁ φ₂ h₁ h₂)

/-- Non-tautology witness: the constant-$1$ functional fails white-noise axioms. -/
theorem not_isLineSpaceTimeWhiteNoise_const_one (μ : Measure Ω) :
    ¬ IsLineSpaceTimeWhiteNoise μ (fun _ _ ↦ (1 : ℝ)) := by
  intro hW; have : IsProbabilityMeasure μ := hW.isProbabilityMeasure
  have hint : ∫ _ : Ω, (1 : ℝ) ∂μ = ∫ _ : Ω, (0 : ℝ) ∂μ := integral_congr_ae hW.map_zero
  simp at hint

/-- Positive `[Nontrivial]` witness: canonical Hilbert-space realization of whole-line space-time
white noise on `Lp ℝ 2 posHalfLineSpaceTimeMeasure → ℝ` via `gaussianProcessLaw`. -/
theorem exists_isLineSpaceTimeWhiteNoise_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (W : (ℝ × ℝ → ℝ) → Ω → ℝ), IsLineSpaceTimeWhiteNoise μ W := by
  classical
  let H := Lp ℝ 2 posHalfLineSpaceTimeMeasure
  let K : H → H → ℝ := fun u v ↦ inner ℝ u v
  have hK : IsCovarianceKernel K := isCovarianceKernel_inner (id : H → H)
  let μ : Measure (H → ℝ) := gaussianProcessLaw (0 : H → ℝ) K hK
  let toL2 : (ℝ × ℝ → ℝ) → H := fun φ ↦
    if h : MemLp φ 2 posHalfLineSpaceTimeMeasure then h.toLp φ else 0
  let W : (ℝ × ℝ → ℝ) → (H → ℝ) → ℝ := fun φ om ↦ om (toL2 φ)
  have hgp : IsGaussianProcess W μ :=
    (isGaussianProcess_eval_gaussianProcessLaw (0 : H → ℝ) K hK).comp_right toL2
  have hmean : ∀ u : H, ∫ om, om u ∂μ = 0 := fun u ↦ integral_eval_gaussianProcessLaw 0 K hK u
  have hlp : ∀ a : H, MemLp (fun om : H → ℝ ↦ om a) 2 μ := fun a ↦
    ((isGaussianProcess_eval_gaussianProcessLaw 0 K hK).hasGaussianLaw_eval a).memLp_two
  have hmul : ∀ u v : H, ∫ om, om u * om v ∂μ = inner ℝ u v := fun u v ↦ by
    have hcov := covariance_eq_sub (hlp u) (hlp v)
    rw [hmean u, zero_mul, sub_zero, covariance_eval_gaussianProcessLaw 0 K hK u v] at hcov
    simpa [Pi.mul_apply, K] using hcov.symm
  have hi : ∀ a b : H, Integrable (fun om : H → ℝ ↦ om a * om b) μ := fun a b ↦
    (hlp a).integrable_mul (hlp b)
  have hsum_sq : ∀ {n : ℕ} (c : Fin n → ℝ) (u : Fin n → H),
      ∫ om, (∑ i : Fin n, c i * om (u i)) ^ 2 ∂μ =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * inner ℝ (u i) (u j) := fun c u ↦ by
    have hexp : ∀ om : H → ℝ, (∑ i, c i * om (u i)) ^ 2 =
        ∑ i, ∑ j, (c i * c j) * (om (u i) * om (u j)) := fun om ↦ by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hmul]
  have hzero_sq : ∀ {f : (H → ℝ) → ℝ}, MemLp f 2 μ → (∫ om, f om ^ 2 ∂μ = 0) → f =ᵐ[μ] 0 :=
    fun hf h0 ↦ by
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf.integrable_sq).mp h0
      filter_upwards [hae] with om hom; exact sq_eq_zero_iff.mp hom
  have htoL2 : ∀ {φ} (h : MemLp φ 2 posHalfLineSpaceTimeMeasure), toL2 φ = h.toLp φ :=
    fun h ↦ by simp only [toL2, h, ↓reduceDIte]
  refine ⟨H → ℝ,
    Function.Surjective.nontrivial (f := fun om : H → ℝ ↦ om 0) fun r ↦ ⟨fun _ ↦ r, rfl⟩,
    inferInstance, μ, W, ⟨hgp, ?_, ?_, ?_, fun φ _ ↦ hmean (toL2 φ), fun φ₁ φ₂ h₁ h₂ ↦ ?_⟩⟩
  · have h0 : toL2 0 = 0 := by
      rw [htoL2 MemLp.zero]
      exact Lp.ext (MemLp.coeFn_toLp MemLp.zero |>.trans (Lp.coeFn_zero ℝ 2 _).symm)
    exact hzero_sq (hlp _) (by simp [W, h0, sq, hmul])
  · intro φ₁ φ₂ h₁ h₂
    have hadd : toL2 (φ₁ + φ₂) = toL2 φ₁ + toL2 φ₂ := by
      rw [htoL2 (h₁.add h₂), htoL2 h₁, htoL2 h₂]; exact MemLp.toLp_add h₁ h₂
    have hzero := hzero_sq ((hlp (toL2 (φ₁ + φ₂))).sub ((hlp (toL2 φ₁)).add (hlp (toL2 φ₂)))) (by
      let u := toL2 φ₁; let v := toL2 φ₂
      let c : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else -1
      let p : Fin 3 → H := fun i ↦ if i = 0 then u + v else if i = 1 then u else v
      have hfn : (fun om : H → ℝ ↦ (om (toL2 (φ₁ + φ₂)) - (om (toL2 φ₁) + om (toL2 φ₂))) ^ 2) =
          fun om ↦ (∑ i : Fin 3, c i * om (p i)) ^ 2 := funext fun om ↦ by
        simp only [hadd, Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false]; ring
      change ∫ om, (om (toL2 (φ₁ + φ₂)) - (om (toL2 φ₁) + om (toL2 φ₂))) ^ 2 ∂μ = 0
      rw [hfn, hsum_sq c p]
      simp only [Fin.sum_univ_three, c, p, Fin.reduceEq, ite_true, ite_false,
        inner_add_left, inner_add_right, real_inner_comm v u]
      ring)
    filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
  · intro c φ hφ
    have hsm : toL2 (c • φ) = c • toL2 φ := by
      rw [htoL2 (hφ.const_smul c), htoL2 hφ]; exact MemLp.toLp_const_smul c hφ
    have hzero := hzero_sq ((hlp (toL2 (c • φ))).sub ((hlp (toL2 φ)).const_mul c)) (by
      let u := toL2 φ
      let a : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -c
      let p : Fin 2 → H := fun i ↦ if i = 0 then c • u else u
      have hfn : (fun om : H → ℝ ↦ (om (toL2 (c • φ)) - c * om (toL2 φ)) ^ 2) =
          fun om ↦ (∑ i : Fin 2, a i * om (p i)) ^ 2 := funext fun om ↦ by
        simp only [hsm, Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false]; ring
      change ∫ om, (om (toL2 (c • φ)) - c * om (toL2 φ)) ^ 2 ∂μ = 0
      rw [hfn, hsum_sq a p]
      simp only [Fin.sum_univ_two, a, p, Fin.reduceEq, ite_true, ite_false,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring)
    filter_upwards [hzero] with om hom; exact sub_eq_zero.mp hom
  · rw [show (fun om ↦ W φ₁ om * W φ₂ om) = fun om ↦ om (toL2 φ₁) * om (toL2 φ₂) from rfl,
      hmul, htoL2 h₁, htoL2 h₂, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h₁.coeFn_toLp, h₂.coeFn_toLp] with z hz₁ hz₂; simp [hz₁, hz₂, mul_comm]

/-- Closed Hilbert subspace of predictable Walsh integrands on $(0, T] \times \mathbb{R}$. -/
noncomputable def lineWalshPredictableSubspace (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ) :
    Submodule ℝ (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)) :=
  (Submodule.span ℝ {u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) |
    (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
      (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (posHalfLineSpaceTimeMeasure.prod μ)),
      (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
    ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
      (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
        2 (posHalfLineSpaceTimeMeasure.prod μ)),
      0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧ Measurable[ℱ a] Y ∧
        MemLp Y ⊤ μ ∧ u = h_lp.toLp _}).topologicalClosure

/-- Definitional unfolding of `lineWalshPredictableSubspace`. -/
lemma lineWalshPredictableSubspace_def (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ) :
    lineWalshPredictableSubspace μ ℱ T =
      (Submodule.span ℝ {u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ) |
        (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (posHalfLineSpaceTimeMeasure.prod μ)),
          (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
        ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
              if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
            2 (posHalfLineSpaceTimeMeasure.prod μ)),
          0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧ Measurable[ℱ a] Y ∧
            MemLp Y ⊤ μ ∧ u = h_lp.toLp _}).topologicalClosure := (rfl)

/-- Predictable square-integrable whole-line Walsh integrand predicate on
$(0, T] \times \mathbb{R}$. -/
def IsLinePredictableWalshIntegrand (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (H : ℝ × ℝ → Ω → ℝ) : Prop :=
  ∃ hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ),
    hH.toLp (Function.uncurry H) ∈ lineWalshPredictableSubspace μ ℱ T

/-- Definitional characterization of `IsLinePredictableWalshIntegrand`. -/
@[simp, grind =] lemma isLinePredictableWalshIntegrand_iff (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T : ℝ) (H : ℝ × ℝ → Ω → ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T H ↔
      ∃ hH : MemLp (Function.uncurry H) 2 (posHalfLineSpaceTimeMeasure.prod μ),
        hH.toLp (Function.uncurry H) ∈ lineWalshPredictableSubspace μ ℱ T := Iff.rfl

/-- The zero integrand is a predictable whole-line Walsh integrand. -/
lemma isLinePredictableWalshIntegrand_zero (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T 0 := by
  have h0_lp : MemLp (Function.uncurry (0 : ℝ × ℝ → Ω → ℝ)) 2
      (posHalfLineSpaceTimeMeasure.prod μ) := MemLp.zero
  refine ⟨h0_lp, ?_⟩
  have hto : h0_lp.toLp (Function.uncurry (0 : ℝ × ℝ → Ω → ℝ)) = 0 := by
    rw [Lp.ext_iff]
    filter_upwards [h0_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (posHalfLineSpaceTimeMeasure.prod μ)]
      with _ h1 h2; exact h1.trans h2.symm
  rw [hto]; exact (lineWalshPredictableSubspace μ ℱ T).zero_mem

/-- Adapted whole-line Walsh martingale-measure stochastic integral operator $J$ on
$(0, T] \times \mathbb{R}$ driven by a causal space-time white noise $W$. -/
structure IsLineWalshIntegralFor (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) : Prop where
  /-- Driving noise `W` is a centered space-time Gaussian white noise. -/
  whiteNoise : IsLineSpaceTimeWhiteNoise μ W
  /-- Past kernels supported in $\{s \le t\}$ are almost surely $\mathcal{F}_t$-measurable. -/
  causal_past : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
    (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y
  /-- Future kernels supported in $\{s > t\}$ are independent of $\mathcal{F}_t$. -/
  indep_future : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
    (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) → ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ
  /-- Agreement with `W` on deterministic $L^2((0, T] \times \mathbb{R})$ kernels. -/
  det_eq : ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
    (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) → J (fun z _ ↦ ψ z) =ᵐ[μ] W ψ
  /-- Agreement with `W` on bounded elementary predictable rectangles. -/
  rect_eq : ∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T → ∀ φ : ℝ → ℝ, MemLp φ 2 (volume : Measure ℝ) →
    ∀ Y : Ω → ℝ, Measurable[ℱ a] Y → MemLp Y ⊤ μ →
      J (fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) =ᵐ[μ]
        fun om ↦ Y om * W (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) om
  /-- Almost-sure additivity on predictable Walsh integrands. -/
  map_add : ∀ H₁ H₂ : ℝ × ℝ → Ω → ℝ, IsLinePredictableWalshIntegrand μ ℱ T H₁ →
    IsLinePredictableWalshIntegrand μ ℱ T H₂ → J (H₁ + H₂) =ᵐ[μ] J H₁ + J H₂
  /-- Almost-sure scalar homogeneity on predictable Walsh integrands. -/
  map_smul : ∀ (c : ℝ) (H : ℝ × ℝ → Ω → ℝ), IsLinePredictableWalshIntegrand μ ℱ T H →
    J (c • H) =ᵐ[μ] c • J H
  /-- Itô–Walsh $L^2$-isometry and zero expectation on predictable Walsh integrands. -/
  isometry : ∀ H : ℝ × ℝ → Ω → ℝ, IsLinePredictableWalshIntegrand μ ℱ T H →
    MemLp (J H) 2 μ ∧ (∫ om, J H om ∂μ = 0) ∧
      (∫ om, (J H om) ^ 2 ∂μ) = ∫ zom, (H zom.1 zom.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)

/-- Definitional unpacking characterization of `IsLineWalshIntegralFor`. -/
@[simp, grind =] lemma isLineWalshIntegralFor_iff (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) :
    IsLineWalshIntegralFor μ ℱ T W J ↔
      IsLineSpaceTimeWhiteNoise μ W ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
        (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[μ] Y) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
        (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) → ∀ A : Set Ω, MeasurableSet[ℱ t] A →
          IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) μ) ∧
      (∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
        (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) → J (fun z _ ↦ ψ z) =ᵐ[μ] W ψ) ∧
      (∀ (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ T → ∀ φ : ℝ → ℝ, MemLp φ 2 (volume : Measure ℝ) →
        ∀ Y : Ω → ℝ, Measurable[ℱ a] Y → MemLp Y ⊤ μ →
          J (fun z om ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y om else 0) =ᵐ[μ]
            fun om ↦ Y om * W (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) om) ∧
      (∀ H₁ H₂ : ℝ × ℝ → Ω → ℝ, IsLinePredictableWalshIntegrand μ ℱ T H₁ →
        IsLinePredictableWalshIntegrand μ ℱ T H₂ → J (H₁ + H₂) =ᵐ[μ] J H₁ + J H₂) ∧
      (∀ (c : ℝ) (H : ℝ × ℝ → Ω → ℝ), IsLinePredictableWalshIntegrand μ ℱ T H →
        J (c • H) =ᵐ[μ] c • J H) ∧
      (∀ H : ℝ × ℝ → Ω → ℝ, IsLinePredictableWalshIntegrand μ ℱ T H →
        MemLp (J H) 2 μ ∧ (∫ om, J H om ∂μ = 0) ∧
          (∫ om, (J H om) ^ 2 ∂μ) =
            ∫ zom, (H zom.1 zom.2) ^ 2 ∂(posHalfLineSpaceTimeMeasure.prod μ)) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Every whole-line Walsh integral sends the zero integrand to $0$ almost surely. -/
lemma IsLineWalshIntegralFor.map_zero_ae_eq {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) : J 0 =ᵐ[μ] 0 :=
  (hJ.det_eq 0 MemLp.zero fun _ _ ↦ rfl).trans hJ.whiteNoise.map_zero

/-- Non-tautology witness: for $T > 0$, the zero operator fails Walsh-integral axioms. -/
theorem not_isLineWalshIntegralFor_zero (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) {T : ℝ} (hT : 0 < T)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : ¬ IsLineWalshIntegralFor μ ℱ T W (fun _ _ ↦ 0) := by
  intro hJ; have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let s : Set (ℝ × ℝ) := Ioc 0 T ×ˢ Icc 0 1
  have hs_meas : MeasurableSet s := measurableSet_Ioc.prod measurableSet_Icc
  have hs_vol : posHalfLineSpaceTimeMeasure s = ENNReal.ofReal T := by
    rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      Real.volume_Ioc, Real.volume_Icc, sub_zero, sub_zero, ENNReal.ofReal_one, mul_one]
  have hψ : MemLp (s.indicator fun _ ↦ (1 : ℝ)) 2 posHalfLineSpaceTimeMeasure :=
    memLp_indicator_const 2 hs_meas.nullMeasurableSet 1 (Or.inr (by simp [hs_vol]))
  have h_lp : MemLp (Function.uncurry (fun (z : ℝ × ℝ) (_ : Ω) ↦ s.indicator (fun _ ↦ (1 : ℝ)) z))
      2 (posHalfLineSpaceTimeMeasure.prod μ) := hψ.comp_fst μ
  have hisom := (hJ.isometry _ ⟨h_lp, Submodule.le_topologicalClosure _ (Submodule.subset_span
    (Or.inl ⟨_, hψ, h_lp, fun z hz ↦ indicator_of_notMem (fun hm : z ∈ s ↦ hz hm.1) _, rfl⟩))⟩).2.2
  have hcongr : (fun zom : (ℝ × ℝ) × Ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) zom.1) ^ 2) =
      (s ×ˢ (univ : Set Ω)).indicator fun _ ↦ (1 : ℝ) := by
    ext ⟨z, _⟩; by_cases hz : z ∈ s <;> simp [hz]
  rw [hcongr, integral_indicator (hs_meas.prod MeasurableSet.univ), setIntegral_const,
    Measure.real_def, Measure.prod_prod, hs_vol, measure_univ, mul_one,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul, mul_one] at hisom
  simp only [zero_pow two_ne_zero, integral_zero] at hisom; linarith

end WhiteNoiseAndWalsh

section MildSheAndMartingaleProblem

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Sub-exponential second-moment spatial growth $\sup_{t \in [0, T]} \mathbb{E}[Z(t, x)^2] \le
C e^{a |x|}$. -/
def HasExpGrowthBound (μ : Measure Ω) (T : ℝ) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
    MemLp (fun om ↦ Z om t x) 2 μ ∧ ∫ om, (Z om t x) ^ 2 ∂μ ≤ C * Real.exp (a * |x|)

/-- Definitional characterization of `HasExpGrowthBound`. -/
@[simp, grind =] lemma hasExpGrowthBound_iff (μ : Measure Ω) (T : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    HasExpGrowthBound μ T Z ↔
      ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
        MemLp (fun om ↦ Z om t x) 2 μ ∧ ∫ om, (Z om t x) ^ 2 ∂μ ≤ C * Real.exp (a * |x|) := Iff.rfl

/-- Strict positivity of a continuous trajectory $F \in C((0, T], C(\mathbb{R}))$: positive
everywhere on $(0, T] \times \mathbb{R}$ with positive infima on all compacts
$[\delta, T] \times [-M, M]$. -/
def IsStrictPositivePath {T : ℝ} (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) : Prop :=
  (∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 < F t x) ∧
    ∀ (δ M : ℝ), 0 < δ → δ ≤ T → 0 < M →
      ∃ c > (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T), δ ≤ t.val → ∀ x ∈ Icc (-M) M, c ≤ F t x

/-- Definitional characterization of `IsStrictPositivePath`. -/
@[simp, grind =] lemma isStrictPositivePath_iff {T : ℝ} (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    IsStrictPositivePath F ↔
      (∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 < F t x) ∧
        ∀ (δ M : ℝ), 0 < δ → δ ≤ T → 0 < M →
          ∃ c > (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T), δ ≤ t.val → ∀ x ∈ Icc (-M) M, c ≤ F t x := Iff.rfl

/-- Half-open intervals $(a, b]$ in $\mathbb{R}$ are locally compact. -/
scoped instance instLocallyCompactSpaceIoc (a b : ℝ) : LocallyCompactSpace (Ioc a b) := by
  have : LocallyCompactSpace (Ioi a) := isOpen_Ioi.locallyCompactSpace
  have : LocallyCompactSpace {x : Ioi a | x.val ≤ b} :=
    (isClosed_le continuous_subtypeVal continuous_const).locallyCompactSpace
  exact ({ toFun :=
      fun (y : Ioc a b) ↦ (⟨⟨y.val, y.property.1⟩, y.property.2⟩ : {x : Ioi a | x.val ≤ b}),
           invFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩,
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
           continuous_toFun := by fun_prop, continuous_invFun := by fun_prop } :
    Ioc a b ≃ₜ _).isClosedEmbedding.locallyCompactSpace

/-- Equivalence of `ProbabilityTheory.IsStrictPositivePath` with pointwise positivity on
$C((0, T], C(\mathbb{R}))$. -/
theorem isStrictPositivePath_iff_forall_pos {T : ℝ} (F : C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    IsStrictPositivePath F ↔ ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), 0 < F t x := by
  refine ⟨fun h ↦ h.1, fun hpos ↦ ⟨hpos, fun δ M hδ hδT hM ↦ ?_⟩⟩
  let ι : Icc δ T → Ioc (0 : ℝ) T := fun s ↦ ⟨s.val, hδ.trans_le s.property.1, s.property.2⟩
  let g : Icc δ T × Icc (-M) M → ℝ := fun p ↦ F.uncurry (ι p.1, p.2.val)
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn
    ⟨(⟨δ, le_rfl, hδT⟩, ⟨0, by linarith, hM.le⟩), mem_univ _⟩
    (F.uncurry.continuous.comp (by fun_prop) : Continuous g).continuousOn
  exact ⟨g p₀, hpos (ι p₀.1) p₀.2.val, fun t ht x hx ↦ by
    simpa [g, ι] using hp₀ (mem_univ (⟨t.val, ht, t.property.2⟩, ⟨x, hx⟩))⟩

/-- Restriction map $C([0, T], C(\mathbb{R})) \to C((0, T], C(\mathbb{R}))$. -/
def restrictContinuousToPos (T : ℝ) (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
  F.comp ⟨fun t : Ioc (0 : ℝ) T ↦ ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩, by fun_prop⟩

/-- Definitional formula for `restrictContinuousToPos`. -/
lemma restrictContinuousToPos_def (T : ℝ) (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    restrictContinuousToPos T F =
      F.comp ⟨fun t : Ioc (0 : ℝ) T ↦ ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩, by fun_prop⟩ := rfl

/-- Pointwise evaluation of `restrictContinuousToPos`. -/
@[simp, grind =] lemma restrictContinuousToPos_apply (T : ℝ) (F : C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (t : Ioc (0 : ℝ) T) : restrictContinuousToPos T F t =
        F ⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ := rfl

/-- Borel measurability of the restriction map `restrictContinuousToPos T`. -/
lemma measurable_restrictContinuousToPos (T : ℝ) : Measurable (restrictContinuousToPos T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t ↦
    (continuous_eval_const (⟨t.val, ⟨t.property.1.le, t.property.2⟩⟩ : Icc (0 : ℝ) T)).measurable

/-- Mild Duhamel integrand $\lambda \mathbf{1}_{(0, t]}(s) G_\alpha(t - s, x - y) Z(s, y)$. -/
noncomputable def lineSheMildIntegrand {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (t : Icc (0 : ℝ) T) (x : ℝ) (sz : ℝ × ℝ) (om : Ω) : ℝ :=
  if h : 0 < sz.1 ∧ sz.1 ≤ t.val then
    lam * lineHeatKernel α (t.val - sz.1) (x -
        sz.2) * Z om ⟨sz.1, ⟨h.1.le, h.2.trans t.property.2⟩⟩ sz.2
  else 0

omit mΩ in
/-- Definitional formula for `lineSheMildIntegrand`. -/
lemma lineSheMildIntegrand_def {T : ℝ} (α lam : ℝ) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (t : Icc (0 : ℝ) T) (x : ℝ) (sz : ℝ × ℝ) (om : Ω) :
    lineSheMildIntegrand α lam Z t x sz om =
      if h : 0 < sz.1 ∧ sz.1 ≤ t.val then
        lam * lineHeatKernel α (t.val - sz.1) (x - sz.2) *
          Z om ⟨sz.1, ⟨h.1.le, h.2.trans t.property.2⟩⟩ sz.2
      else 0 := rfl

omit mΩ in
/-- Evaluation of `lineSheMildIntegrand` on $0 < s \le t$. -/
@[simp, grind =] lemma lineSheMildIntegrand_of_mem {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (t : Icc (0 : ℝ) T) (x : ℝ) {sz : ℝ × ℝ}
    (h : 0 < sz.1 ∧ sz.1 ≤ t.val) (om : Ω) :
    lineSheMildIntegrand α lam Z t x sz om =
      lam * lineHeatKernel α (t.val - sz.1) (x - sz.2) *
        Z om ⟨sz.1, ⟨h.1.le, h.2.trans t.property.2⟩⟩ sz.2 := dite_eq_left h

omit mΩ in
/-- `lineSheMildIntegrand` vanishes identically at zero coupling $\lambda = 0$. -/
lemma lineSheMildIntegrand_zero_coupling {T : ℝ} (α : ℝ) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (t : Icc (0 : ℝ) T) (x : ℝ) : lineSheMildIntegrand α 0 Z t x = 0 := by
  ext sz om; simp [lineSheMildIntegrand]

omit mΩ in
/-- `lineSheMildIntegrand` vanishes identically for the zero process $Z = 0$. -/
lemma lineSheMildIntegrand_zero_process {T : ℝ} (α lam : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    lineSheMildIntegrand (Ω := Ω) α lam 0 t x = 0 := by ext sz om; simp [lineSheMildIntegrand]

/-- Mild Itô–Walsh solution predicate for $\partial_t Z = \frac{\alpha}{2}\partial_{xx} Z +
\lambda Z \xi$ on $[0, T] \times \mathbb{R}$ with initial datum $z_0 \in C(\mathbb{R})$. -/
structure IsWholeLineMildSheSolution (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (α lam : ℝ) (z₀ : C(ℝ, ℝ))
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) : Prop where
  /-- Borel measurability of `Z`. -/
  measurable : Measurable Z
  /-- Almost-sure $\mathcal{F}_t$-adaptedness of point evaluations $Z(t, x)$. -/
  adapted : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y
  /-- Sub-exponential second-moment growth bound. -/
  growth : HasExpGrowthBound μ T Z
  /-- Initial condition $Z(0, x) = z_0(x)$. -/
  init : ∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (om : Ω) (x : ℝ), Z om ⟨0, h0⟩ x = z₀ x
  /-- Mild Duhamel equation for $t \in (0, T]$ and $x \in \mathbb{R}$. -/
  mild_eq : ∀ (t : Icc (0 : ℝ) T), 0 < t.val → ∀ x : ℝ,
    IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
      (fun om ↦ Z om t x) =ᵐ[μ]
        fun om ↦ lineHeatPropagator α t.val z₀ x + J (lineSheMildIntegrand α lam Z t x) om

/-- Definitional unpacking characterization of `IsWholeLineMildSheSolution`. -/
@[simp, grind =] lemma isWholeLineMildSheSolution_iff (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (α lam : ℝ) (z₀ : C(ℝ, ℝ))
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z ↔
      Measurable Z ∧
      (∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y) ∧
      HasExpGrowthBound μ T Z ∧
      (∀ (h0 : (0 : ℝ) ∈ Icc 0 T) (om : Ω) (x : ℝ), Z om ⟨0, h0⟩ x = z₀ x) ∧
      (∀ (t : Icc (0 : ℝ) T), 0 < t.val → ∀ x : ℝ,
        IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) ∧
          (fun om ↦ Z om t x) =ᵐ[μ]
            fun om ↦ lineHeatPropagator α t.val z₀ x + J (lineSheMildIntegrand α lam Z t x) om) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Mild Duhamel integrand for the narrow-wedge ($\delta_0$) SHE on $(0, T] \times \mathbb{R}$. -/
noncomputable def lineNarrowWedgeMildIntegrand {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (t : Ioc (0 : ℝ) T) (x : ℝ) (sz : ℝ × ℝ) (om : Ω) : ℝ :=
  if h : 0 < sz.1 ∧ sz.1 < t.val then
    lam * lineHeatKernel α (t.val - sz.1) (x -
        sz.2) * Z om ⟨sz.1, ⟨h.1, h.2.le.trans t.property.2⟩⟩ sz.2
  else 0

omit mΩ in
/-- Definitional formula for `lineNarrowWedgeMildIntegrand`. -/
lemma lineNarrowWedgeMildIntegrand_def {T : ℝ} (α lam : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (t : Ioc (0 : ℝ) T) (x : ℝ) (sz : ℝ × ℝ) (om : Ω) :
    lineNarrowWedgeMildIntegrand α lam Z t x sz om =
      if h : 0 < sz.1 ∧ sz.1 < t.val then
        lam * lineHeatKernel α (t.val - sz.1) (x - sz.2) *
          Z om ⟨sz.1, ⟨h.1, h.2.le.trans t.property.2⟩⟩ sz.2
      else 0 := rfl

omit mΩ in
/-- Evaluation of `lineNarrowWedgeMildIntegrand` on $0 < s < t$. -/
@[simp, grind =] lemma lineNarrowWedgeMildIntegrand_of_mem {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (t : Ioc (0 : ℝ) T) (x : ℝ) {sz : ℝ × ℝ}
    (h : 0 < sz.1 ∧ sz.1 < t.val) (om : Ω) :
    lineNarrowWedgeMildIntegrand α lam Z t x sz om =
      lam * lineHeatKernel α (t.val - sz.1) (x - sz.2) *
        Z om ⟨sz.1, ⟨h.1, h.2.le.trans t.property.2⟩⟩ sz.2 := dite_eq_left h

omit mΩ in
/-- `lineNarrowWedgeMildIntegrand` vanishes identically at zero coupling $\lambda = 0$. -/
lemma lineNarrowWedgeMildIntegrand_zero_coupling {T : ℝ} (α : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (t : Ioc (0 : ℝ) T) (x : ℝ) :
    lineNarrowWedgeMildIntegrand α 0 Z t x = 0 := by ext sz om; simp [lineNarrowWedgeMildIntegrand]

/-- Narrow-wedge ($\delta_0$) mild Itô–Walsh solution predicate on $(0, T] \times \mathbb{R}$. -/
structure IsNarrowWedgeMildSheSolution (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (α lam : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) : Prop where
  /-- Borel measurability of `Z`. -/
  measurable : Measurable Z
  /-- Almost-sure $\mathcal{F}_t$-adaptedness of point evaluations $Z(t, x)$. -/
  adapted : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y
  /-- Gaussian second-moment envelope $\mathbb{E}[Z(t, x)^2] \le M G_\alpha(t, x)^2$. -/
  growth : ∃ M ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
    MemLp (fun om ↦ Z om t x) 2 μ ∧ ∫ om, (Z om t x) ^ 2 ∂μ ≤ M * lineHeatKernel α t.val x ^ 2
  /-- Narrow-wedge mild Duhamel equation on $(0, T] \times \mathbb{R}$. -/
  mild_eq : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
    IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x) ∧
      (fun om ↦ Z om t x) =ᵐ[μ]
        fun om ↦ lineHeatKernel α t.val x + J (lineNarrowWedgeMildIntegrand α lam Z t x) om

/-- Definitional unpacking characterization of `IsNarrowWedgeMildSheSolution`. -/
@[simp, grind =] lemma isNarrowWedgeMildSheSolution_iff (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T : ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ) (α lam : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    IsNarrowWedgeMildSheSolution μ ℱ T J α lam Z ↔
      Measurable Z ∧
      (∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y) ∧
      (∃ M ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
        MemLp (fun om ↦ Z om t x) 2 μ ∧
            ∫ om, (Z om t x) ^ 2 ∂μ ≤ M * lineHeatKernel α t.val x ^ 2) ∧
      (∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
        IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam Z t x) ∧
          (fun om ↦ Z om t x) =ᵐ[μ]
            fun om ↦ lineHeatKernel α t.val x + J (lineNarrowWedgeMildIntegrand α lam Z t x) om) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Almost-sure $(\mathcal{F}_t, \mu)$-martingale predicate on $[a, b]$. -/
def IsAeMartingaleOn (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (a b : ℝ) (X : ℝ → Ω → ℝ) : Prop :=
  (∀ t ∈ Icc a b, Integrable (X t) μ) ∧
    (∀ t ∈ Icc a b, ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ X t =ᵐ[μ] Y) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → μ[X t | ℱ s] =ᵐ[μ] X s

/-- Definitional characterization of `IsAeMartingaleOn`. -/
@[simp, grind =] lemma isAeMartingaleOn_iff (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (a b : ℝ)
    (X : ℝ → Ω → ℝ) : IsAeMartingaleOn μ ℱ a b X ↔
      (∀ t ∈ Icc a b, Integrable (X t) μ) ∧
        (∀ t ∈ Icc a b, ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ X t =ᵐ[μ] Y) ∧
        ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → μ[X t | ℱ s] =ᵐ[μ] X s := Iff.rfl

/-- Every integrable `MeasureTheory.Martingale` restricts to an `IsAeMartingaleOn` on $[a, b]$. -/
theorem IsAeMartingaleOn.of_martingale {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {a b : ℝ}
    {X : ℝ → Ω → ℝ} (hm : Martingale X ℱ μ) (hint : ∀ t ∈ Icc a b, Integrable (X t) μ) :
    IsAeMartingaleOn μ ℱ a b X :=
  ⟨hint, fun t _ ↦ ⟨X t, (hm.stronglyAdapted t).measurable, EventuallyEq.rfl⟩,
    fun _ _ _ _ hst ↦ hm.condExp_ae_eq hst⟩

/-- Every process identically equal to $0$ on $[a, b]$ is an `IsAeMartingaleOn`. -/
lemma isAeMartingaleOn_of_eq_zero (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) {a b : ℝ}
    {X : ℝ → Ω → ℝ} (h0 : ∀ t ∈ Icc a b, X t = 0) : IsAeMartingaleOn μ ℱ a b X :=
  ⟨fun t ht ↦ by rw [h0 t ht]; exact integrable_zero _ _ μ,
    fun t ht ↦ ⟨0, measurable_const, by rw [h0 t ht]⟩,
    fun s hs t ht _ ↦ by rw [h0 t ht, h0 s hs]; exact EventuallyEq.of_eq condExp_zero⟩

/-- Spatial pairing $\langle f, \varphi \rangle = \int_{\mathbb{R}} f(x)\varphi(x)\,\mathrm{d}x$. -/
noncomputable def lineSpatialPairing (f φ : ℝ → ℝ) : ℝ := ∫ x : ℝ, f x * φ x

/-- Definitional formula for `lineSpatialPairing`. -/
lemma lineSpatialPairing_def (f φ : ℝ → ℝ) : lineSpatialPairing f φ = ∫ x : ℝ, f x * φ x := rfl

/-- `lineSpatialPairing` vanishes when the left argument is $0$. -/
@[simp, grind =] lemma lineSpatialPairing_zero_left (φ : ℝ → ℝ) :
    lineSpatialPairing 0 φ = 0 := by simp [lineSpatialPairing_def]

/-- `lineSpatialPairing` vanishes when the right argument is $0$. -/
@[simp, grind =] lemma lineSpatialPairing_zero_right (f : ℝ → ℝ) :
    lineSpatialPairing f 0 = 0 := by simp [lineSpatialPairing_def]

/-- Linear Bertini–Giacomin martingale functional $M_t(\varphi)$ on $[0, T]$. -/
noncomputable def sheLinearMartingale {T : ℝ} (α : ℝ) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ) (om : Ω) : ℝ :=
  if ht : t ∈ Icc (0 : ℝ) T then
    lineSpatialPairing (Z om ⟨t, ht⟩) φ -
      lineSpatialPairing (Z om ⟨0, ⟨le_rfl, ht.1.trans ht.2⟩⟩) φ -
      (α / 2) * ∫ s in (0 : ℝ)..t,
        lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ))
  else 0

omit mΩ in
/-- Definitional formula for `sheLinearMartingale`. -/
lemma sheLinearMartingale_def {T : ℝ} (α : ℝ) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ) (om : Ω) :
    sheLinearMartingale α Z φ t om = if ht : t ∈ Icc (0 : ℝ) T then
      lineSpatialPairing (Z om ⟨t, ht⟩) φ -
        lineSpatialPairing (Z om ⟨0, ⟨le_rfl, ht.1.trans ht.2⟩⟩) φ -
        (α / 2) * ∫ s in (0 : ℝ)..t,
          lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ))
    else 0 := rfl

omit mΩ in
/-- Evaluation of `sheLinearMartingale` for $t \in [0, T]$. -/
@[simp, grind =] lemma sheLinearMartingale_of_mem {T : ℝ} (α : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (φ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (om : Ω) :
    sheLinearMartingale α Z φ t om = lineSpatialPairing (Z om ⟨t, ht⟩) φ -
      lineSpatialPairing (Z om ⟨0, ⟨le_rfl, ht.1.trans ht.2⟩⟩) φ -
      (α / 2) * ∫ s in (0 : ℝ)..t, lineSpatialPairing
        (if hs : s ∈ Icc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ)) := dite_eq_left ht

/-- Compensated quadratic Bertini–Giacomin martingale functional $Q_t(\varphi)$ on $[0, T]$. -/
noncomputable def sheQuadMartingale {T : ℝ} (α lam : ℝ) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ) (om : Ω) : ℝ :=
  if t ∈ Icc (0 : ℝ) T then
    sheLinearMartingale α Z φ t om ^ 2 - lam ^ 2 * ∫ s in (0 : ℝ)..t,
      lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
        (fun x ↦ φ x ^ 2)
  else 0

omit mΩ in
/-- Definitional formula for `sheQuadMartingale`. -/
lemma sheQuadMartingale_def {T : ℝ} (α lam : ℝ) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ) (om : Ω) :
    sheQuadMartingale α lam Z φ t om = if t ∈ Icc (0 : ℝ) T then
      sheLinearMartingale α Z φ t om ^ 2 - lam ^ 2 * ∫ s in (0 : ℝ)..t,
        lineSpatialPairing (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2)
    else 0 := rfl

omit mΩ in
/-- Evaluation of `sheQuadMartingale` for $t \in [0, T]$. -/
@[simp, grind =] lemma sheQuadMartingale_of_mem {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) (φ : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (om : Ω) :
    sheQuadMartingale α lam Z φ t om = sheLinearMartingale α Z φ t om ^ 2 -
      lam ^ 2 * ∫ s in (0 : ℝ)..t, lineSpatialPairing
        (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0) (fun x ↦ φ x ^ 2) :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Bertini–Giacomin (1997) martingale-problem solution predicate for the whole-line SHE on
$[0, T]$ with continuous initial datum $z_0 \in C(\mathbb{R})$. -/
structure IsWholeLineSheMartingaleSolution (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T α lam : ℝ)
    (z₀ : C(ℝ, ℝ)) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) : Prop where
  /-- Underlying measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Borel measurability of `Z`. -/
  measurable : Measurable Z
  /-- Almost-sure $\mathcal{F}_t$-adaptedness of point evaluations $Z(t, x)$. -/
  adapted : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y
  /-- Sub-exponential second-moment spatial growth bound. -/
  growth : HasExpGrowthBound μ T Z
  /-- Almost-sure initial condition $Z(0, \cdot) = z_0$. -/
  init : ∀ (h0 : (0 : ℝ) ∈ Icc 0 T), ∀ᵐ om ∂μ, Z om ⟨0, h0⟩ = z₀
  /-- Linear and compensated quadratic martingale conditions on $C_c^\infty(\mathbb{R})$. -/
  martingale : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ t ∈ Icc (0 : ℝ) T, MemLp (sheLinearMartingale α Z φ t) 2 μ) ∧
      IsAeMartingaleOn μ ℱ 0 T (sheLinearMartingale α Z φ) ∧
      IsAeMartingaleOn μ ℱ 0 T (sheQuadMartingale α lam Z φ)

/-- Definitional unpacking characterization of `IsWholeLineSheMartingaleSolution`. -/
@[simp, grind =] lemma isWholeLineSheMartingaleSolution_iff (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T α lam : ℝ) (z₀ : C(ℝ, ℝ)) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) :
    IsWholeLineSheMartingaleSolution μ ℱ T α lam z₀ Z ↔
      IsProbabilityMeasure μ ∧ Measurable Z ∧
      (∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y) ∧
      HasExpGrowthBound μ T Z ∧
      (∀ (h0 : (0 : ℝ) ∈ Icc 0 T), ∀ᵐ om ∂μ, Z om ⟨0, h0⟩ = z₀) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ t ∈ Icc (0 : ℝ) T, MemLp (sheLinearMartingale α Z φ t) 2 μ) ∧
          IsAeMartingaleOn μ ℱ 0 T (sheLinearMartingale α Z φ) ∧
          IsAeMartingaleOn μ ℱ 0 T (sheQuadMartingale α lam Z φ)) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Positive-time linear Bertini–Giacomin martingale functional $M_{\varepsilon, t}(\varphi)$. -/
noncomputable def shePosLinearMartingale {T : ℝ} (α ε : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ) (om : Ω) : ℝ :=
  if h : 0 < ε ∧ ε ≤ t ∧ t ≤ T then
    lineSpatialPairing (Z om ⟨t, ⟨h.1.trans_le h.2.1, h.2.2⟩⟩) φ -
      lineSpatialPairing (Z om ⟨ε, ⟨h.1, h.2.1.trans h.2.2⟩⟩) φ -
      (α / 2) * ∫ s in ε..t,
        lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ))
  else 0

omit mΩ in
/-- Definitional formula for `shePosLinearMartingale`. -/
lemma shePosLinearMartingale_def {T : ℝ} (α ε : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ) (om : Ω) :
    shePosLinearMartingale α ε Z φ t om = if h : 0 < ε ∧ ε ≤ t ∧ t ≤ T then
      lineSpatialPairing (Z om ⟨t, ⟨h.1.trans_le h.2.1, h.2.2⟩⟩) φ -
        lineSpatialPairing (Z om ⟨ε, ⟨h.1, h.2.1.trans h.2.2⟩⟩) φ -
        (α / 2) * ∫ s in ε..t,
          lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0) (deriv (deriv φ))
    else 0 := rfl

omit mΩ in
/-- Evaluation of `shePosLinearMartingale` for $0 < \varepsilon \le t \le T$. -/
@[simp, grind =] lemma shePosLinearMartingale_of_mem {T : ℝ} (α ε : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (φ : ℝ → ℝ) {t : ℝ} (h : 0 < ε ∧ ε ≤ t ∧ t ≤ T)
    (om : Ω) :
    shePosLinearMartingale α ε Z φ t om =
      lineSpatialPairing (Z om ⟨t, ⟨h.1.trans_le h.2.1, h.2.2⟩⟩) φ -
        lineSpatialPairing (Z om ⟨ε, ⟨h.1, h.2.1.trans h.2.2⟩⟩) φ -
        (α / 2) * ∫ s in ε..t,
          lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then Z om ⟨s, hs⟩ else 0)
            (deriv (deriv φ)) := dite_eq_left h

/-- Positive-time compensated quadratic Bertini–Giacomin martingale functional. -/
noncomputable def shePosQuadMartingale {T : ℝ} (α lam ε : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ) (om : Ω) : ℝ :=
  if 0 < ε ∧ ε ≤ t ∧ t ≤ T then
    shePosLinearMartingale α ε Z φ t om ^ 2 - lam ^ 2 * ∫ s in ε..t,
      lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
        (fun x ↦ φ x ^ 2)
  else 0

omit mΩ in
/-- Definitional formula for `shePosQuadMartingale`. -/
lemma shePosQuadMartingale_def {T : ℝ} (α lam ε : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ)))
    (φ : ℝ → ℝ) (t : ℝ) (om : Ω) :
    shePosQuadMartingale α lam ε Z φ t om = if 0 < ε ∧ ε ≤ t ∧ t ≤ T then
      shePosLinearMartingale α ε Z φ t om ^ 2 - lam ^ 2 * ∫ s in ε..t,
        lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2)
    else 0 := rfl

omit mΩ in
/-- Evaluation of `shePosQuadMartingale` for $0 < \varepsilon \le t \le T$. -/
@[simp, grind =] lemma shePosQuadMartingale_of_mem {T : ℝ} (α lam ε : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (φ : ℝ → ℝ) {t : ℝ} (h : 0 < ε ∧ ε ≤ t ∧ t ≤ T)
    (om : Ω) :
    shePosQuadMartingale α lam ε Z φ t om =
      shePosLinearMartingale α ε Z φ t om ^ 2 - lam ^ 2 * ∫ s in ε..t,
        lineSpatialPairing (if hs : s ∈ Ioc (0 : ℝ) T then fun x ↦ (Z om ⟨s, hs⟩ x) ^ 2 else 0)
          (fun x ↦ φ x ^ 2) := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Narrow-wedge ($\delta_0$) Bertini–Giacomin SHE martingale-problem predicate on $(0, T]$. -/
structure IsNarrowWedgeSheMartingaleSolution (μ : Measure Ω) (ℱ : Filtration ℝ mΩ) (T α lam : ℝ)
    (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) : Prop where
  /-- Underlying measure is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Borel measurability of `Z`. -/
  measurable : Measurable Z
  /-- Almost-sure $\mathcal{F}_t$-adaptedness of point evaluations $Z(t, x)$. -/
  adapted : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y
  /-- Gaussian second-moment envelope $\mathbb{E}[Z(t, x)^2] \le M G_\alpha(t, x)^2$. -/
  growth : ∃ M ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
    MemLp (fun om ↦ Z om t x) 2 μ ∧ ∫ om, (Z om t x) ^ 2 ∂μ ≤ M * lineHeatKernel α t.val x ^ 2
  /-- Dirac $\delta_0$ initial trace in $L^2(\mu)$ as $t \downarrow 0^+$. -/
  init_trace : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    Tendsto (fun t : ℝ ↦ if ht : t ∈ Ioc (0 : ℝ) T then
        ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μ else 0)
      (𝓝[>] 0) (𝓝 0)
  /-- Positive-time linear and quadratic martingale conditions on $[\varepsilon, T]$. -/
  martingale : ∀ ε ∈ Ioo (0 : ℝ) T, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ t ∈ Icc ε T, MemLp (shePosLinearMartingale α ε Z φ t) 2 μ) ∧
      IsAeMartingaleOn μ ℱ ε T (shePosLinearMartingale α ε Z φ) ∧
      IsAeMartingaleOn μ ℱ ε T (shePosQuadMartingale α lam ε Z φ)

/-- Definitional unpacking characterization of `IsNarrowWedgeSheMartingaleSolution`. -/
@[simp, grind =] lemma isNarrowWedgeSheMartingaleSolution_iff (μ : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (T α lam : ℝ) (Z : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) :
    IsNarrowWedgeSheMartingaleSolution μ ℱ T α lam Z ↔
      IsProbabilityMeasure μ ∧ Measurable Z ∧
      (∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.val] Y ∧ (fun om ↦ Z om t x) =ᵐ[μ] Y) ∧
      (∃ M ≥ (0 : ℝ), ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
        MemLp (fun om ↦ Z om t x) 2 μ ∧
            ∫ om, (Z om t x) ^ 2 ∂μ ≤ M * lineHeatKernel α t.val x ^ 2) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        Tendsto (fun t : ℝ ↦ if ht : t ∈ Ioc (0 : ℝ) T then
            ∫ om, (lineSpatialPairing (Z om ⟨t, ht⟩) φ - φ 0) ^ 2 ∂μ else 0)
          (𝓝[>] 0) (𝓝 0)) ∧
      (∀ ε ∈ Ioo (0 : ℝ) T, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ t ∈ Icc ε T, MemLp (shePosLinearMartingale α ε Z φ t) 2 μ) ∧
          IsAeMartingaleOn μ ℱ ε T (shePosLinearMartingale α ε Z φ) ∧
          IsAeMartingaleOn μ ℱ ε T (shePosQuadMartingale α lam ε Z φ)) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

end MildSheAndMartingaleProblem

/-! ### Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

section StandardAxiomsWitnesses

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma integral_exp_mul_deriv_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) :
    lineSpatialPairing Real.exp (deriv (deriv φ)) = lineSpatialPairing Real.exp φ := by
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2
  have hddφ := (contDiff_infty_iff_deriv.mp hdφ).2
  have h0 : Integrable (Real.exp * φ) :=
    (Real.continuous_exp.mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have h1 : Integrable (Real.exp * deriv φ) :=
    (Real.continuous_exp.mul hdφ.continuous).integrable_of_hasCompactSupport hsupp.deriv.mul_left
  have h2 : Integrable (Real.exp * deriv (deriv φ)) :=
    (Real.continuous_exp.mul hddφ.continuous).integrable_of_hasCompactSupport
      hsupp.deriv.deriv.mul_left
  rw [lineSpatialPairing_def, lineSpatialPairing_def,
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ Real.hasDerivAt_exp x)
      (fun x _ ↦ (hdφ.differentiable (by simp) x).hasDerivAt) h2 h1 h1,
    integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ Real.hasDerivAt_exp x)
      (fun x _ ↦ (hφ.differentiable (by simp) x).hasDerivAt) h1 h0 h0, neg_neg]

/-- Continuous caloric trajectory $Z^{\mathrm{cal}}_t(x) = e^{x + \alpha t / 2}$. -/
noncomputable def lineCaloricExpPath (α T : ℝ) : C(Icc (0 : ℝ) T, C(ℝ, ℝ)) :=
  ContinuousMap.curry ⟨fun p : Icc (0 : ℝ) T × ℝ ↦ Real.exp (p.2 + α * p.1.val / 2), by fun_prop⟩

/-- Definitional formula for `lineCaloricExpPath`. -/
lemma lineCaloricExpPath_def (α T : ℝ) : lineCaloricExpPath α T = ContinuousMap.curry
    ⟨fun p : Icc (0 : ℝ) T × ℝ ↦ Real.exp (p.2 + α * p.1.val / 2), by fun_prop⟩ := rfl

/-- Pointwise evaluation of `lineCaloricExpPath`. -/
@[simp, grind =] lemma lineCaloricExpPath_apply (α T : ℝ) (t : Icc (0 : ℝ) T) (x : ℝ) :
    lineCaloricExpPath α T t x = Real.exp (x + α * t.val / 2) := rfl

/-- The caloric exponential path is strictly positive on $(0, T] \times \mathbb{R}$. -/
theorem isStrictPositivePath_lineCaloricExpPath (α T : ℝ) :
    IsStrictPositivePath (restrictContinuousToPos T (lineCaloricExpPath α T)) :=
  (isStrictPositivePath_iff_forall_pos _).mpr fun _ _ ↦ Real.exp_pos _

private lemma hasExpGrowthBound_lineCaloricExpPath (μ : Measure Ω) [IsProbabilityMeasure μ]
    {α T : ℝ} (hα : 0 < α) : HasExpGrowthBound μ T (fun _ : Ω ↦ lineCaloricExpPath α T) := by
  refine ⟨Real.exp (α * max T 0), (Real.exp_pos _).le, 2, by norm_num, fun t x ↦
    ⟨memLp_const _, ?_⟩⟩
  simp only [lineCaloricExpPath_apply, integral_const, probReal_univ, smul_eq_mul, one_mul,
    ← Real.exp_natCast_mul]
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have htT := mul_le_mul_of_nonneg_left (t.property.2.trans (le_max_left T 0)) hα.le
  have hx := le_abs_self x; push_cast; linarith

/-- **Base Case (under standard Lean axioms) 1a** ($\lambda = 0$, $z_0(x) = e^x$, mild):
$Z(t, x) = e^{x + \alpha t / 2}$ is a whole-line mild SHE solution. -/
theorem isWholeLineMildSheSolution_zero_coupling_exp {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α : ℝ} (hα : 0 < α) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    IsWholeLineMildSheSolution μ ℱ T J α 0 ⟨Real.exp, Real.continuous_exp⟩
      (fun _ ↦ lineCaloricExpPath α T) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨measurable_const, fun _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩,
    hasExpGrowthBound_lineCaloricExpPath μ hα, fun _ _ x ↦ by simp,
    fun t ht x ↦ ⟨by rw [lineSheMildIntegrand_zero_coupling]; exact
      isLinePredictableWalshIntegrand_zero _ _ T, ?_⟩⟩
  rw [lineSheMildIntegrand_zero_coupling]
  filter_upwards [hJ.map_zero_ae_eq] with om hom
  change Real.exp (x + α * t.val / 2) = lineHeatPropagator α t.val Real.exp x + _
  rw [hom, Pi.zero_apply, add_zero, lineHeatPropagator_exp hα ht x]

/-- **Base Case (under standard Lean axioms) 1b** ($\lambda = 0$, $z_0(x) = e^x$, martingale
problem): $Z(t, x) =
e^{x + \alpha t / 2}$ solves the Bertini–Giacomin martingale problem. -/
theorem isWholeLineSheMartingaleSolution_zero_coupling_exp (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ mΩ) {T α : ℝ} (hα : 0 < α) :
    IsWholeLineSheMartingaleSolution μ ℱ T α 0 ⟨Real.exp, Real.continuous_exp⟩
      (fun _ ↦ lineCaloricExpPath α T) := by
  refine ⟨inferInstance, measurable_const, fun _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩,
    hasExpGrowthBound_lineCaloricExpPath μ hα, fun _ ↦ .of_forall fun _ ↦ by ext x; simp,
    fun φ hφ hsupp ↦ ?_⟩
  have hibp := integral_exp_mul_deriv_deriv hφ hsupp
  have hpair : ∀ (s : Icc (0 : ℝ) T) (ψ : ℝ → ℝ),
      lineSpatialPairing (lineCaloricExpPath α T s) ψ =
        Real.exp (α * s.val / 2) * lineSpatialPairing Real.exp ψ := fun s ψ ↦ by
    simp only [lineSpatialPairing_def, lineCaloricExpPath_apply]
    rw [show (fun x : ℝ ↦ Real.exp (x + α * s.val / 2) * ψ x) =
        fun x ↦ Real.exp (α * s.val / 2) * (Real.exp x * ψ x) from
        funext fun x ↦ by rw [Real.exp_add]; ring, MeasureTheory.integral_const_mul]
  have hM0 : ∀ t ∈ Icc (0 : ℝ) T,
      sheLinearMartingale α (fun _ : Ω ↦ lineCaloricExpPath α T) φ t = 0 := fun t ht ↦ by
    ext om; rw [sheLinearMartingale_of_mem _ _ _ ht]
    have hint_eq : (∫ s in (0 : ℝ)..t, lineSpatialPairing
        (if hs : s ∈ Icc (0 : ℝ) T then lineCaloricExpPath α T ⟨s, hs⟩ else 0) (deriv (deriv φ))) =
        ∫ s in (0 : ℝ)..t, Real.exp (α * s / 2) * lineSpatialPairing Real.exp φ := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [dite_eq_left hsT, hpair ⟨s, hsT⟩, hibp]
    have hftc : (∫ s in (0 : ℝ)..t, (α / 2) * Real.exp (α * s / 2)) = Real.exp (α * t / 2) - 1 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r ↦ Real.exp (α * r / 2)) ((α / 2) * Real.exp (α * s / 2)) s :=
        fun s _ ↦ (((hasDerivAt_id s).const_mul α |>.div_const 2).exp).congr_deriv
          (by dsimp only [id]; ring)
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s ↦ (α / 2) * Real.exp (α * s / 2)).intervalIntegrable 0 t)
    rw [hint_eq, intervalIntegral.integral_mul_const, ← mul_assoc,
      ← intervalIntegral.integral_const_mul, hftc, hpair ⟨t, ht⟩,
      hpair ⟨0, ⟨le_rfl, ht.1.trans ht.2⟩⟩]
    simp only [Pi.zero_apply, mul_zero, zero_div, Real.exp_zero, one_mul]; ring
  have hQ0 : ∀ t ∈ Icc (0 : ℝ) T,
      sheQuadMartingale α 0 (fun _ : Ω ↦ lineCaloricExpPath α T) φ t = 0 := fun t ht ↦ by
    ext om; rw [sheQuadMartingale_of_mem _ _ _ _ ht, hM0 t ht]; simp
  exact ⟨fun t ht ↦ by rw [hM0 t ht]; exact MemLp.zero,
    isAeMartingaleOn_of_eq_zero _ _ hM0, isAeMartingaleOn_of_eq_zero _ _ hQ0⟩

/-- Narrow-wedge caloric trajectory $Z^{\mathrm{nw}}_t(x) = G_\alpha(t, x)$ for $\alpha > 0$. -/
noncomputable def lineNarrowWedgeCaloricPath (α T : ℝ) : C(Ioc (0 : ℝ) T, C(ℝ, ℝ)) :=
  if hα : 0 < α then
    ContinuousMap.curry ⟨fun p : Ioc (0 : ℝ) T × ℝ ↦
      (2 * Real.pi * α * p.1.val) ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.2 ^ 2) / (2 * α * p.1.val)), by
      refine Continuous.mul (Continuous.rpow_const (by fun_prop) fun p ↦ Or.inl ?_)
        (Real.continuous_exp.comp (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_)) <;>
        (have := p.1.property.1; positivity)⟩
  else 0

/-- Definitional formula for `lineNarrowWedgeCaloricPath`. -/
lemma lineNarrowWedgeCaloricPath_def (α T : ℝ) : lineNarrowWedgeCaloricPath α T =
    if hα : 0 < α then
      ContinuousMap.curry ⟨fun p : Ioc (0 : ℝ) T × ℝ ↦
        (2 * Real.pi * α * p.1.val) ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.2 ^ 2) / (2 * α * p.1.val)), by
        refine Continuous.mul (Continuous.rpow_const (by fun_prop) fun p ↦ Or.inl ?_)
          (Real.continuous_exp.comp (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_)) <;>
          (have := p.1.property.1; positivity)⟩
    else 0 := rfl

/-- Pointwise evaluation of `lineNarrowWedgeCaloricPath` for $\alpha > 0$. -/
@[simp, grind =] lemma lineNarrowWedgeCaloricPath_apply {α T : ℝ} (hα : 0 < α)
    (t : Ioc (0 : ℝ) T) (x : ℝ) : lineNarrowWedgeCaloricPath α T t x =
        lineHeatKernel α t.val x := by
  dsimp only [lineNarrowWedgeCaloricPath]
  rw [dite_eq_left hα, ContinuousMap.curry_apply, lineHeatKernel_of_pos hα t.property.1 x]; rfl

/-- The narrow-wedge caloric path is strictly positive on $(0, T] \times \mathbb{R}$ when
$\alpha > 0$. -/
theorem isStrictPositivePath_lineNarrowWedgeCaloricPath {α T : ℝ} (hα : 0 < α) :
    IsStrictPositivePath (lineNarrowWedgeCaloricPath α T) :=
  (isStrictPositivePath_iff_forall_pos _).mpr fun t x ↦ by
    rw [lineNarrowWedgeCaloricPath_apply hα]; exact lineHeatKernel_pos hα t.property.1 x

/-- **Base Case (under standard Lean axioms) 2** ($\lambda = 0$, narrow-wedge $\delta_0$):
$G_\alpha(t, x)$ is a
strictly positive narrow-wedge mild SHE solution. -/
theorem isNarrowWedgeMildSheSolution_zero_coupling {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α : ℝ} (hα : 0 < α) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) :
    IsNarrowWedgeMildSheSolution μ ℱ T J α 0 (fun _ ↦ lineNarrowWedgeCaloricPath α T) ∧
      IsStrictPositivePath (lineNarrowWedgeCaloricPath α T) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨⟨measurable_const, fun _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩,
    ⟨1, zero_le_one, fun t x ↦ ⟨memLp_const _, by simp [lineNarrowWedgeCaloricPath_apply hα]⟩⟩,
    fun t x ↦ ⟨by rw [lineNarrowWedgeMildIntegrand_zero_coupling]; exact
      isLinePredictableWalshIntegrand_zero _ _ T, ?_⟩⟩,
    isStrictPositivePath_lineNarrowWedgeCaloricPath hα⟩
  rw [lineNarrowWedgeMildIntegrand_zero_coupling]
  filter_upwards [hJ.map_zero_ae_eq] with om hom
  simp [lineNarrowWedgeCaloricPath_apply hα, hom]

/-- **Base Case (under standard Lean axioms) 3a** ($z_0 \equiv 0$, arbitrary $\lambda$, mild): $Z
\equiv 0$ solves
the whole-line mild SHE for every $\alpha, \lambda \in \mathbb{R}$. -/
theorem isWholeLineMildSheSolution_zero_init {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) : IsWholeLineMildSheSolution μ ℱ T J α lam 0 0 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  refine ⟨measurable_const, fun _ _ ↦ ⟨0, measurable_const, EventuallyEq.rfl⟩,
    ⟨0, le_rfl, 0, le_rfl, fun _ _ ↦ ⟨MemLp.zero, by simp⟩⟩, fun _ _ _ ↦ rfl,
    fun t _ x ↦ ⟨by rw [lineSheMildIntegrand_zero_process]; exact
      isLinePredictableWalshIntegrand_zero _ _ T, ?_⟩⟩
  rw [lineSheMildIntegrand_zero_process]
  filter_upwards [hJ.map_zero_ae_eq] with om hom
  change (0 : ℝ) = lineHeatPropagator α t.val 0 x + J 0 om
  rw [lineHeatPropagator_zero_fun, hom, Pi.zero_apply, add_zero]

/-- **Base Case (under standard Lean axioms) 3b** ($z_0 \equiv 0$, arbitrary $\lambda$, martingale
problem):
$Z \equiv 0$ solves the Bertini–Giacomin martingale problem for every $\alpha, \lambda$. -/
theorem isWholeLineSheMartingaleSolution_zero_init (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ mΩ) (T α lam : ℝ) : IsWholeLineSheMartingaleSolution μ ℱ T α lam 0 0 := by
  refine ⟨inferInstance, measurable_const, fun _ _ ↦ ⟨0, measurable_const, EventuallyEq.rfl⟩,
    ⟨0, le_rfl, 0, le_rfl, fun _ _ ↦ ⟨MemLp.zero, by simp⟩⟩,
    fun _ ↦ .of_forall fun _ ↦ rfl, fun φ _ _ ↦ ?_⟩
  have hM0 : ∀ t ∈ Icc (0 : ℝ) T, sheLinearMartingale α (0 : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) φ t =
      0 := fun t ht ↦ by
    ext om; rw [sheLinearMartingale_of_mem _ _ _ ht]; simp [lineSpatialPairing_def]
  have hQ0 : ∀ t ∈ Icc (0 : ℝ) T,
      sheQuadMartingale α lam (0 : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) φ t = 0 := fun t ht ↦ by
    ext om; rw [sheQuadMartingale_of_mem _ _ _ _ ht, hM0 t ht]
    simp_rw [show ∀ s : ℝ, lineSpatialPairing
      (if hs : s ∈ Icc (0 : ℝ) T then fun x ↦ ((0 : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) om ⟨s, hs⟩ x) ^ 2
        else 0) (fun x ↦ φ x ^ 2) = 0 from fun s ↦ by
      by_cases hs : s ∈ Icc (0 : ℝ) T <;> simp [hs, lineSpatialPairing_def]]
    simp
  exact ⟨fun t ht ↦ by rw [hM0 t ht]; exact MemLp.zero,
    isAeMartingaleOn_of_eq_zero _ _ hM0, isAeMartingaleOn_of_eq_zero _ _ hQ0⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 1 (Mueller strict-positivity
sharpness)**: dropping
$z_0 \not\equiv 0$ yields $Z \equiv 0$, which fails strict positivity. -/
theorem zero_init_she_not_strictPositivePath (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ mΩ) {T : ℝ} (hT : 0 < T) (α lam : ℝ) :
    IsWholeLineSheMartingaleSolution μ ℱ T α lam 0 0 ∧
      ¬ IsStrictPositivePath (restrictContinuousToPos T (0 : C(Icc (0 : ℝ) T, C(ℝ, ℝ)))) :=
  ⟨isWholeLineSheMartingaleSolution_zero_init μ ℱ T α lam,
    fun h ↦ lt_irrefl (0 : ℝ) (h.1 ⟨T, hT, le_rfl⟩ 0)⟩

/-- **Sharpness (under standard Lean axioms) Counterexample 2 (parabolicity sharpness)**: at $\alpha
= \lambda = 0$,
a compactly supported nonnegative bump $\chi \not\equiv 0$ yields a stationary martingale solution
$Z(t, x) = \chi(x)$ failing instantaneous strict positivity. -/
theorem zero_diffusivity_compactBump_not_strictPositivePath (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℝ mΩ) {T : ℝ} (hT : 0 < T) :
    ∃ (z₀ : C(ℝ, ℝ)) (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))),
      HasSubexpGrowth z₀ ∧ (∀ x : ℝ, 0 ≤ z₀ x) ∧ (∃ x₀ : ℝ, 0 < z₀ x₀) ∧
        IsWholeLineSheMartingaleSolution μ ℱ T 0 0 z₀ Z ∧
        ∀ om : Ω, ¬ IsStrictPositivePath (restrictContinuousToPos T (Z om)) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let z₀ : C(ℝ, ℝ) := ⟨χ, χ.continuous⟩
  let Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)) := fun _ ↦ ContinuousMap.const (Icc (0 : ℝ) T) z₀
  refine ⟨z₀, Z, ⟨1, zero_le_one, 0, le_rfl, fun x ↦ by
      simpa [z₀, abs_of_nonneg (χ.nonneg (x := x))] using χ.le_one (x := x)⟩,
    fun _ ↦ χ.nonneg,
    ⟨0, by simp [z₀, χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]⟩,
    ⟨inferInstance, measurable_const, fun _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩,
      ⟨1, zero_le_one, 0, le_rfl, fun _ x ↦ ⟨memLp_const _, by
        simp only [Z, ContinuousMap.const_apply, z₀, ContinuousMap.coe_mk, integral_const,
          probReal_univ, smul_eq_mul, one_mul, zero_mul, Real.exp_zero, mul_one]
        nlinarith [χ.nonneg (x := x), χ.le_one (x := x)]⟩⟩,
      fun _ ↦ .of_forall fun _ ↦ rfl, fun φ _ _ ↦ ?_⟩, fun om hpos ↦ ?_⟩
  · have hM0 : ∀ t ∈ Icc (0 : ℝ) T, sheLinearMartingale 0 Z φ t = 0 := fun t ht ↦ by
      ext om; rw [sheLinearMartingale_of_mem _ _ _ ht]; simp [Z]
    have hQ0 : ∀ t ∈ Icc (0 : ℝ) T, sheQuadMartingale 0 0 Z φ t = 0 := fun t ht ↦ by
      ext om; rw [sheQuadMartingale_of_mem _ _ _ _ ht, hM0 t ht]; simp
    exact ⟨fun t ht ↦ by rw [hM0 t ht]; exact MemLp.zero,
      isAeMartingaleOn_of_eq_zero _ _ hM0, isAeMartingaleOn_of_eq_zero _ _ hQ0⟩
  · have hzero : χ 3 = 0 := by
      by_contra hne
      have h3 : (3 : ℝ) ∈ Metric.ball (0 : ℝ) 2 := χ.support_eq ▸ Function.mem_support.mpr hne
      simp [Metric.mem_ball] at h3; norm_num at h3
    have hlt := hpos.1 ⟨T, hT, le_rfl⟩ 3; simp [Z, z₀, hzero] at hlt

/-- Non-tautology witness: $Z(t, x) = \exp(x^2)$ fails `HasExpGrowthBound` on any nonempty
horizon $[0, T]$ ($0 \le T$). -/
theorem not_hasExpGrowthBound_exp_sq (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ}
    (hT : 0 ≤ T) :
    ¬ HasExpGrowthBound μ T (fun _ ↦ ContinuousMap.const (Icc (0 : ℝ) T)
        ⟨fun x : ℝ ↦ Real.exp (x ^ 2), by fun_prop⟩) := by
  rintro ⟨C, hC, a, ha, hbound⟩
  refine not_hasSubexpGrowth_exp_sq ⟨C, hC, a, ha, fun x ↦ ?_⟩
  have hx := (hbound ⟨0, left_mem_Icc.mpr hT⟩ x).2
  simp only [ContinuousMap.const_apply, ContinuousMap.coe_mk, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hx
  rw [abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (x ^ 2) ≤ Real.exp (x ^ 2) ^ 2 := by
    have he : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
    nlinarith
  exact h1.trans hx

/-- Non-tautology witness: deterministic unit drift $X_t \equiv t$ fails `IsAeMartingaleOn` on
$[0, T]$ for every $T > 0$. -/
theorem not_isAeMartingaleOn_linear_drift (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ mΩ) {T : ℝ} (hT : 0 < T) :
    ¬ IsAeMartingaleOn μ ℱ 0 T (fun t _ ↦ t) := by
  rintro ⟨_, _, hmart⟩
  have hint :=
    integral_congr_ae (hmart 0 (left_mem_Icc.mpr hT.le) T (right_mem_Icc.mpr hT.le) hT.le)
  rw [MeasureTheory.integral_condExp (ℱ.le 0)] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  linarith

end StandardAxiomsWitnesses

end ProbabilityTheory
