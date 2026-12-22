module

public import PaperLib.Probability.LogSobolev.Herbst
public import PaperLib.Probability.LogSobolev.Tensorization
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Mehler

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Gross's Gaussian Logarithmic Sobolev Inequality and Sharp Gaussian Concentration

This module proves Gross's Gaussian logarithmic Sobolev inequality on `ℝ` and on arbitrary
finite-dimensional real inner product spaces, derives sharp dimension-free Gaussian Lipschitz
concentration and Talagrand's `T₁` transport-entropy inequality, and proves exponential entropy
decay along the Mehler semigroup:

1. **Rotation interpolation and 1D Gaussian Fisher-information bound**: for bounded smooth
   `h : ℝ → ℝ` with `ε ^ 2 ≤ h` (`0 < ε`) and bounded `h', h''`, the rotation family
   `Q_θ h(x) = ∫ h(cos θ * x + sin θ * y) dγ(y)` satisfies
   `d/dθ ∫ Q_θ h log (Q_θ h) dγ = -sin θ cos θ ∫ (Q_θ h')² / (Q_θ h) dγ`
   and yields `Ent_γ(h) ≤ (1 / 2) ∫ (h')² / h dγ`.
2. **Gross's Gaussian logarithmic Sobolev inequality (1D, multivariate, general covariance)**:
   three-stage approximation (`h_ε = u² + ε²`, compactly supported cutoffs, smooth saturation)
   proves `(gaussianReal 0 1).LogSobolevInequality 1`, hence
   `(gaussianReal m v).LogSobolevInequality C ↔ (v : ℝ) ≤ C` and
   `logSobolevConstant (gaussianReal m v) = v`. Hilbert product tensorization and isometric
   transport yield `(stdGaussian E).LogSobolevInequality 1`, exact constant `1` when
   `Nontrivial E`, and `(multivariateGaussian m S).LogSobolevInequality ‖S‖` for `S.PosSemidef`.
3. **Mehler entropy decay and sharp Gaussian Lipschitz concentration**: reparametrizing
   `θ(t) = arccos (exp (-t))` gives `Ent_γ(mehler t h) ≤ exp (-2 * t) * Ent_γ(h)`. Combining
   Gross's theorem with `Herbst.lean` yields variance proxy `K²`, sharp one- and two-sided tails
   for `stdGaussian E` and `Measure.pi (gaussianReal 0 1)`, and Talagrand's `T₁(1)` inequality.
4. **Sharpness witness**: `f x = exp (x / 2)` attains exact equality in Gross's Gaussian LSI
   (`C = 1`). (For the sharp factor-`1 / 2` even Gaussian Poincaré inequality, see
   `PaperLib.Probability.LogSobolev.EvenPoincare`.)

## Main declarations

* `ProbabilityTheory.hasDerivAt_integral_rotInterp_mul_log`,
  `ProbabilityTheory.entropy_le_half_integral_deriv_sq_div_gaussianReal`: rotation interpolation
  entropy dissipation and Gaussian Fisher-information bound.
* `ProbabilityTheory.logSobolevInequality_gaussianReal_zero_one`,
  `ProbabilityTheory.logSobolevConstant_gaussianReal_zero_one`,
  `ProbabilityTheory.logSobolevInequality_gaussianReal`,
  `ProbabilityTheory.logSobolevInequality_gaussianReal_iff`,
  `ProbabilityTheory.logSobolevConstant_gaussianReal`: 1D Gross Gaussian LSI and optimal constants.
* `ProbabilityTheory.logSobolevInequality_stdGaussian`,
  `ProbabilityTheory.logSobolevConstant_stdGaussian`,
  `ProbabilityTheory.logSobolevInequality_multivariateGaussian`: multivariate Gross LSI.
* `ProbabilityTheory.entropy_mehler_le_gaussianReal`: exponential Mehler entropy decay.
* `ProbabilityTheory.hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith`,
  `ProbabilityTheory.measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith`,
  `ProbabilityTheory.measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith`,
  `ProbabilityTheory.hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith`,
  `ProbabilityTheory.measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith`,
  `ProbabilityTheory.measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith`,
  `ProbabilityTheory.hasTransportEntropy_stdGaussian`: sharp Gaussian concentration and `T₁(1)`.
* `ProbabilityTheory.exists_gaussian_lsi_sharpness_witness`: non-vacuity and sharpness witness.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ContDiff ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal Topology

namespace ProbabilityTheory

/-! ### Rotation interpolation and 1D Gaussian Fisher-information inequality -/

section RotationInterpolation

/-- The planar Gaussian rotation interpolation `(Q_θ h)(x) = ∫ h(cos θ * x + sin θ * y) dγ(y)`. -/
private def rotInterp (θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, h (cos θ * x + sin θ * y) ∂gaussianReal 0 1

private lemma integrable_rotInterp_arg {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h)
    (hM : ∀ z, |h z| ≤ M) (θ x : ℝ) :
    Integrable (fun y ↦ h (cos θ * x + sin θ * y)) (gaussianReal 0 1) :=
  Integrable.of_bound (hh.comp (by fun_prop)).aestronglyMeasurable M
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma le_rotInterp_of_le {h : ℝ → ℝ} {c M : ℝ} (hh : Continuous h) (hM : ∀ z, |h z| ≤ M)
    (hc : ∀ z, c ≤ h z) (θ x : ℝ) : c ≤ rotInterp θ h x := by
  calc c = ∫ _y, c ∂gaussianReal 0 1 := by simp
    _ ≤ rotInterp θ h x :=
      integral_mono (integrable_const c) (integrable_rotInterp_arg hh hM θ x) fun _ ↦ hc _

private lemma abs_rotInterp_le {h : ℝ → ℝ} {M : ℝ} (hM : ∀ z, |h z| ≤ M) (θ x : ℝ) :
    |rotInterp θ h x| ≤ M := by
  simpa [rotInterp, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun y ↦ h (cos θ * x + sin θ * y))
      (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)

private lemma integral_rotInterp_eq {F : ℝ → ℝ} (hFc : Continuous F)
    (hFb : ∃ M, ∀ z, |F z| ≤ M) (θ : ℝ) :
    ∫ x, rotInterp θ F x ∂gaussianReal 0 1 = ∫ z, F z ∂gaussianReal 0 1 := by
  obtain ⟨M, hM⟩ := hFb
  have hmap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ cos θ * p.1 + sin θ * p.2) = gaussianReal 0 1 :=
    gaussianReal_map_linear_combination (cos θ) (sin θ) (cos_sq_add_sin_sq θ)
  have hint : Integrable (fun p : ℝ × ℝ ↦ F (cos θ * p.1 + sin θ * p.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (hFc.comp (by fun_prop)).aestronglyMeasurable M
      (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)
  calc ∫ x, rotInterp θ F x ∂gaussianReal 0 1
        = ∫ p, F (cos θ * p.1 + sin θ * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
          (integral_prod _ hint).symm
    _ = ∫ z, F z ∂(((gaussianReal 0 1).prod (gaussianReal 0 1)).map
          (fun p : ℝ × ℝ ↦ cos θ * p.1 + sin θ * p.2)) :=
          (integral_map (by fun_prop) (by rw [hmap]; exact hFc.aestronglyMeasurable)).symm
    _ = ∫ z, F z ∂gaussianReal 0 1 := by rw [hmap]

private lemma continuous_rotInterp {h : ℝ → ℝ} {M : ℝ} (hh : Continuous h)
    (hM : ∀ z, |h z| ≤ M) (θ : ℝ) : Continuous (rotInterp θ h) :=
  continuous_of_dominated (bound := fun _ ↦ M)
    (fun _ ↦ (hh.comp (by fun_prop)).aestronglyMeasurable)
    (fun _ ↦ .of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _) (integrable_const M)
    (.of_forall fun _ ↦ hh.comp (by fun_prop))

private lemma integrable_rotInterp_fisher {h : ℝ → ℝ} {ε M M₁ : ℝ} (hh : ContDiff ℝ 1 h)
    (hε : 0 < ε) (hlow : ∀ z, ε ^ 2 ≤ h z) (hM : ∀ z, |h z| ≤ M)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (θ : ℝ) :
    Integrable (fun x ↦ rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x) (gaussianReal 0 1) := by
  have hlowQ (x : ℝ) : ε ^ 2 ≤ rotInterp θ h x := le_rotInterp_of_le hh.continuous hM hlow θ x
  have hposQ (x : ℝ) : 0 < rotInterp θ h x := lt_of_lt_of_le (sq_pos_of_pos hε) (hlowQ x)
  refine Integrable.of_bound
    (((continuous_rotInterp (hh.continuous_deriv le_rfl) hM₁ θ).pow 2).div
      (continuous_rotInterp hh.continuous hM θ) fun x ↦ (hposQ x).ne').aestronglyMeasurable
    (M₁ ^ 2 / ε ^ 2) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hposQ x).le)]
  exact div_le_div₀ (sq_nonneg M₁)
    ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (abs_rotInterp_le hM₁ θ x) 2))
    (sq_pos_of_pos hε) (hlowQ x)

private lemma hasDerivAt_rotInterp_x {h : ℝ → ℝ} {M M₁ : ℝ} (hh : ContDiff ℝ 1 h)
    (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁) (θ x : ℝ) :
    HasDerivAt (fun u ↦ rotInterp θ h u) (cos θ * rotInterp θ (deriv h) x) x := by
  have h1 := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun u y ↦ h (cos θ * u + sin θ * y))
    (F' := fun u y ↦ deriv h (cos θ * u + sin θ * y) * cos θ)
    (x₀ := x) (bound := fun _ ↦ M₁) (s := univ) univ_mem
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_rotInterp_arg hh.continuous hM θ x)
    (((hh.continuous_deriv le_rfl).comp (by fun_prop)).mul continuous_const |>.aestronglyMeasurable)
    (.of_forall fun y u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hM₁ _) (abs_cos_le_one θ) (abs_nonneg _)
        ((abs_nonneg _).trans (hM₁ 0))).trans_eq (mul_one _))
    (integrable_const M₁) (.of_forall fun y u _ ↦
      (hh.differentiable one_ne_zero _).hasDerivAt.comp u
        (by simpa using ((hasDerivAt_id u).const_mul (cos θ)).add_const (sin θ * y)))).2
  refine h1.congr_deriv ?_
  rw [rotInterp, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)

private lemma hasDerivAt_rotInterp_theta {h : ℝ → ℝ} {M M₁ M₂ : ℝ} (hh : ContDiff ℝ 2 h)
    (hM : ∀ z, |h z| ≤ M) (hM₁ : ∀ z, |deriv h z| ≤ M₁)
    (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) (θ x : ℝ) :
    HasDerivAt (fun t ↦ rotInterp t h x)
      (-sin θ * x * rotInterp θ (deriv h) x +
        sin θ * cos θ * rotInterp θ (deriv (deriv h)) x) θ := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hhd1 : ContDiff ℝ 1 (deriv h) := hh.deriv' (n := 1)
  have hdiff := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun t y ↦ h (cos t * x + sin t * y))
    (F' := fun t y ↦ deriv h (cos t * x + sin t * y) * (-sin t * x + cos t * y))
    (x₀ := θ) (bound := fun y ↦ M₁ * (|x| + |y|)) (s := univ) univ_mem
    (.of_forall fun _ ↦ (hh.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_rotInterp_arg hh.continuous hM θ x)
    (((hh1.continuous_deriv le_rfl).comp (by fun_prop)).mul (by fun_prop) |>.aestronglyMeasurable)
    (.of_forall fun y t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have hw : |-sin t * x + cos t * y| ≤ |x| + |y| := by
        calc |-sin t * x + cos t * y| ≤ |sin t| * |x| + |cos t| * |y| := by
              simpa [abs_mul, abs_neg] using abs_add_le (-sin t * x) (cos t * y)
          _ ≤ 1 * |x| + 1 * |y| := by gcongr; exacts [abs_sin_le_one t, abs_cos_le_one t]
          _ = |x| + |y| := by ring
      exact mul_le_mul (hM₁ _) hw (abs_nonneg _) ((abs_nonneg _).trans (hM₁ 0)))
    (((integrable_const |x|).add (integrable_abs_gaussianReal 0 1)).const_mul M₁)
    (.of_forall fun y t _ ↦ (hh1.differentiable one_ne_zero _).hasDerivAt.comp t
      (((hasDerivAt_cos t).mul_const x).add ((hasDerivAt_sin t).mul_const y)))).2
  refine hdiff.congr_deriv ?_
  have hint1 : Integrable (fun y ↦ (-sin θ * x) * deriv h (cos θ * x + sin θ * y))
      (gaussianReal 0 1) :=
    (integrable_rotInterp_arg (hh1.continuous_deriv le_rfl) hM₁ θ x).const_mul _
  have hint2 : Integrable (fun y ↦ cos θ * (y * deriv h (cos θ * x + sin θ * y)))
      (gaussianReal 0 1) :=
    (((integrable_abs_gaussianReal 0 1).const_mul M₁).mono' (by fun_prop)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hM₁ _) (abs_nonneg _))).const_mul (cos θ)
  have hsplit : (fun y ↦ deriv h (cos θ * x + sin θ * y) * (-sin θ * x + cos θ * y)) =
      fun y ↦ (-sin θ * x) * deriv h (cos θ * x + sin θ * y) +
        cos θ * (y * deriv h (cos θ * x + sin θ * y)) := funext fun y ↦ by ring
  rw [hsplit, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_mul_comp_affine_gaussianReal hhd1 hM₁ hM₂]
  simp only [rotInterp]; ring

/-- **Exact entropy dissipation along the Gaussian rotation interpolation**: for any `C²` bounded
function `h : ℝ → ℝ` bounded below by `ε² > 0` with uniformly bounded first and second derivatives,
`d/dθ ∫ (Q_θ h)(x) * log ((Q_θ h)(x)) dγ(x) = -sin θ * cos θ * ∫ (Q_θ h')² / (Q_θ h) dγ(x)`. -/
theorem hasDerivAt_integral_rotInterp_mul_log {h : ℝ → ℝ} {ε M M₁ M₂ : ℝ}
    (hh : ContDiff ℝ 2 h) (hε : 0 < ε) (hlow : ∀ z, ε ^ 2 ≤ h z) (hM : ∀ z, |h z| ≤ M)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) (θ : ℝ) :
    HasDerivAt
      (fun t ↦ ∫ x, (∫ y, h (cos t * x + sin t * y) ∂gaussianReal 0 1) *
        Real.log (∫ y, h (cos t * x + sin t * y) ∂gaussianReal 0 1) ∂gaussianReal 0 1)
      (-sin θ * cos θ * ∫ x, (∫ y, deriv h (cos θ * x + sin θ * y) ∂gaussianReal 0 1) ^ 2 /
        (∫ y, h (cos θ * x + sin θ * y) ∂gaussianReal 0 1) ∂gaussianReal 0 1) θ := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  have hhd1 : ContDiff ℝ 1 (deriv h) := hh.deriv' (n := 1)
  have hQ_low (t x : ℝ) : ε ^ 2 ≤ rotInterp t h x := le_rotInterp_of_le hh.continuous hM hlow t x
  have hQ_pos (t x : ℝ) : 0 < rotInterp t h x := lt_of_lt_of_le (sq_pos_of_pos hε) (hQ_low t x)
  let L : ℝ := 1 + max |Real.log (ε ^ 2)| |Real.log M|
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hlog_le (t x : ℝ) : |Real.log (rotInterp t h x)| ≤ max |Real.log (ε ^ 2)| |Real.log M| :=
    abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans
        (Real.log_le_log (sq_pos_of_pos hε) (hQ_low t x))),
      (Real.log_le_log (hQ_pos t x) ((le_abs_self _).trans (abs_rotInterp_le hM t x))).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩
  have hlog_bdd (t x : ℝ) : |1 + Real.log (rotInterp t h x)| ≤ L :=
    ((abs_add_le 1 _).trans_eq (by simp)).trans (add_le_add_right (hlog_le t x) 1)
  let dQ : ℝ → ℝ → ℝ := fun t x ↦
    -sin t * x * rotInterp t (deriv h) x + sin t * cos t * rotInterp t (deriv (deriv h)) x
  have hdQ_bdd (t x : ℝ) : |dQ t x| ≤ M₁ * |x| + M₂ := by
    calc |dQ t x| ≤ |sin t| * |x| * |rotInterp t (deriv h) x| +
          |sin t| * |cos t| * |rotInterp t (deriv (deriv h)) x| := by
          simpa [dQ, abs_mul, abs_neg] using abs_add_le
            (-sin t * x * rotInterp t (deriv h) x) (sin t * cos t * rotInterp t (deriv (deriv h)) x)
      _ ≤ 1 * |x| * M₁ + 1 * 1 * M₂ := by
          gcongr
          exacts [abs_sin_le_one t, abs_rotInterp_le hM₁ t x, abs_sin_le_one t, abs_cos_le_one t,
            abs_rotInterp_le hM₂ t x]
      _ = M₁ * |x| + M₂ := by ring
  have hQ_cont (t : ℝ) : Continuous (rotInterp t h) := continuous_rotInterp hh.continuous hM t
  have hQd_cont (t : ℝ) : Continuous (rotInterp t (deriv h)) :=
    continuous_rotInterp (hh1.continuous_deriv le_rfl) hM₁ t
  have hQdd_cont (t : ℝ) : Continuous (rotInterp t (deriv (deriv h))) :=
    continuous_rotInterp (hhd1.continuous_deriv le_rfl) hM₂ t
  have hJ := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1)
    (F := fun t x ↦ rotInterp t h x * Real.log (rotInterp t h x))
    (F' := fun t x ↦ (1 + Real.log (rotInterp t h x)) * dQ t x)
    (x₀ := θ) (bound := fun x ↦ L * (M₁ * |x| + M₂)) (s := univ) univ_mem
    (.of_forall fun t ↦ (continuous_mul_log.comp (hQ_cont t)).aestronglyMeasurable)
    (Integrable.of_bound (continuous_mul_log.comp (hQ_cont θ)).aestronglyMeasurable (M * L)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_rotInterp_le hM θ x) ((hlog_le θ x).trans (by dsimp [L]; linarith))
          (abs_nonneg _) ((abs_nonneg _).trans (hM 0))))
    ((((continuous_const.add ((hQ_cont θ).log fun x ↦ (hQ_pos θ x).ne')).mul
      (((continuous_const.mul continuous_id).mul (hQd_cont θ)).add
        (continuous_const.mul (hQdd_cont θ))))).aestronglyMeasurable)
    (.of_forall fun x t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hlog_bdd t x) (hdQ_bdd t x) (abs_nonneg _) hL0)
    ((((integrable_abs_gaussianReal 0 1).const_mul M₁).add (integrable_const M₂)).const_mul L)
    (.of_forall fun x t _ ↦ by
      have hQt := hasDerivAt_rotInterp_theta hh hM hM₁ hM₂ t x
      refine (hQt.mul (hQt.log (hQ_pos t x).ne')).congr_deriv ?_
      have hp : rotInterp t h x ≠ 0 := (hQ_pos t x).ne'
      field_simp; ring)).2
  let Ψ : ℝ → ℝ := fun x ↦ (1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv h) x
  have hΨ_deriv (x : ℝ) : HasDerivAt Ψ
      (cos θ * (rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x) +
        cos θ * ((1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv (deriv h)) x)) x := by
    have hlogx : HasDerivAt (fun u ↦ 1 + Real.log (rotInterp θ h u))
        (cos θ * rotInterp θ (deriv h) x / rotInterp θ h x) x := by
      simpa using ((hasDerivAt_rotInterp_x hh1 hM hM₁ θ x).log (hQ_pos θ x).ne').const_add 1
    exact (hlogx.mul (hasDerivAt_rotInterp_x hhd1 hM₁ hM₂ θ x)).congr_deriv (by ring)
  have hΨ_x_int : Integrable (fun x ↦ x * Ψ x) (gaussianReal 0 1) := by
    refine ((integrable_abs_gaussianReal 0 1).const_mul (L * M₁)).mono'
      (((continuous_id.mul ((continuous_const.add
        ((hQ_cont θ).log fun x ↦ (hQ_pos θ x).ne')).mul (hQd_cont θ)))).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm (L * M₁)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hlog_bdd θ x) (abs_rotInterp_le hM₁ θ x) (abs_nonneg _) hL0) (abs_nonneg _)
  have hΨ_d_eq : deriv Ψ = fun x ↦
      cos θ * (rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x) +
        cos θ * ((1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv (deriv h)) x) :=
    funext fun x ↦ (hΨ_deriv x).deriv
  have hint_fisher := integrable_rotInterp_fisher hh1 hε hlow hM hM₁ θ
  have hint_second : Integrable
      (fun x ↦ (1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv (deriv h)) x)
      (gaussianReal 0 1) :=
    Integrable.of_bound
      (((continuous_const.add ((hQ_cont θ).log fun x ↦ (hQ_pos θ x).ne')).mul
        (hQdd_cont θ))).aestronglyMeasurable (L * M₂) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hlog_bdd θ x) (abs_rotInterp_le hM₂ θ x) (abs_nonneg _) hL0)
  have hibp := integral_mul_eq_integral_deriv_gaussianReal Ψ
    (fun x ↦ (hΨ_deriv x).differentiableAt) hΨ_x_int
    (by rw [hΨ_d_eq]; exact (hint_fisher.const_mul (cos θ)).add (hint_second.const_mul (cos θ)))
  rw [hΨ_d_eq, integral_add (hint_fisher.const_mul (cos θ)) (hint_second.const_mul (cos θ)),
    integral_const_mul, integral_const_mul] at hibp
  refine hJ.congr_deriv ?_
  have hrewrite : (fun x ↦ (1 + Real.log (rotInterp θ h x)) * dQ θ x) =
      fun x ↦ (-sin θ) * (x * Ψ x) + (sin θ * cos θ) *
        ((1 + Real.log (rotInterp θ h x)) * rotInterp θ (deriv (deriv h)) x) :=
    funext fun x ↦ by dsimp [dQ, Ψ]; ring
  rw [hrewrite, integral_add (hΨ_x_int.const_mul _) (hint_second.const_mul _),
    integral_const_mul, integral_const_mul, hibp]
  simp only [rotInterp]; ring

/-- **1D Gaussian Fisher-information bound**: for any `C²` bounded function `h : ℝ → ℝ` satisfying
`ε ^ 2 ≤ h z` (`0 < ε`) with uniformly bounded first and second derivatives,
`(gaussianReal 0 1).entropy h ≤ (1 / 2) * ∫ x, deriv h x ^ 2 / h x ∂(gaussianReal 0 1)`. -/
theorem entropy_le_half_integral_deriv_sq_div_gaussianReal {h : ℝ → ℝ} {ε M M₁ M₂ : ℝ}
    (hh : ContDiff ℝ 2 h) (hε : 0 < ε) (hlow : ∀ z, ε ^ 2 ≤ h z) (hM : ∀ z, |h z| ≤ M)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂) :
    (gaussianReal 0 1).entropy h ≤ (1 / 2 : ℝ) * ∫ x, deriv h x ^ 2 / h x ∂gaussianReal 0 1 := by
  have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
  let J : ℝ → ℝ := fun θ ↦ ∫ x, rotInterp θ h x * Real.log (rotInterp θ h x) ∂gaussianReal 0 1
  let I : ℝ := ∫ z, deriv h z ^ 2 / h z ∂gaussianReal 0 1
  have hF_cont : Continuous fun z ↦ deriv h z ^ 2 / h z :=
    ((hh1.continuous_deriv le_rfl).pow 2).div hh.continuous fun z ↦
      (lt_of_lt_of_le (sq_pos_of_pos hε) (hlow z)).ne'
  have hF_bdd : ∀ z, |deriv h z ^ 2 / h z| ≤ M₁ ^ 2 / ε ^ 2 := fun z ↦ by
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (le_trans (sq_nonneg ε) (hlow z)))]
    exact div_le_div₀ (sq_nonneg M₁)
      ((sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hM₁ z) 2))
      (sq_pos_of_pos hε) (hlow z)
  have hcs (θ x : ℝ) :
      rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x ≤
        rotInterp θ (fun z ↦ deriv h z ^ 2 / h z) x := by
    rw [div_le_iff₀
      (lt_of_lt_of_le (sq_pos_of_pos hε) (le_rotInterp_of_le hh.continuous hM hlow θ x))]
    let A : ℝ → ℝ := fun y ↦ deriv h (cos θ * x + sin θ * y) / √(h (cos θ * x + sin θ * y))
    let B : ℝ → ℝ := fun y ↦ √(h (cos θ * x + sin θ * y))
    have hAB (y : ℝ) : A y * B y = deriv h (cos θ * x + sin θ * y) :=
      div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_lt_of_le (sq_pos_of_pos hε) (hlow _)))
    have hA2 (y : ℝ) :
        A y ^ 2 = deriv h (cos θ * x + sin θ * y) ^ 2 / h (cos θ * x + sin θ * y) := by
      dsimp [A]; rw [div_pow, Real.sq_sqrt (le_trans (sq_nonneg ε) (hlow _))]
    have hB2 (y : ℝ) : B y ^ 2 = h (cos θ * x + sin θ * y) :=
      Real.sq_sqrt (le_trans (sq_nonneg ε) (hlow _))
    have hlin : Continuous fun y : ℝ ↦ cos θ * x + sin θ * y := by fun_prop
    have hAm : MemLp A 2 (gaussianReal 0 1) := MemLp.of_bound
      ((((hh1.continuous_deriv le_rfl).comp hlin).div
        (Real.continuous_sqrt.comp (hh.continuous.comp hlin))
        fun _ ↦ (Real.sqrt_pos.mpr
          (lt_of_lt_of_le (sq_pos_of_pos hε) (hlow _))).ne').aestronglyMeasurable) (M₁ / ε)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact div_le_div₀ ((abs_nonneg _).trans (hM₁ 0)) (hM₁ _) hε
          (by simpa [Real.sqrt_sq hε.le] using Real.sqrt_le_sqrt (hlow _)))
    have hBm : MemLp B 2 (gaussianReal 0 1) := MemLp.of_bound
      (Real.continuous_sqrt.comp (hh.continuous.comp hlin)).aestronglyMeasurable √M
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hM _)))
    simpa only [rotInterp, hAB, hA2, hB2] using
      TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hAm hBm
  have hfisher_le (θ : ℝ) :
      ∫ x, rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x ∂gaussianReal 0 1 ≤ I :=
    (integral_mono (integrable_rotInterp_fisher hh1 hε hlow hM hM₁ θ)
      (Integrable.of_bound (continuous_rotInterp hF_cont hF_bdd θ).aestronglyMeasurable
        (M₁ ^ 2 / ε ^ 2) (.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using abs_rotInterp_le hF_bdd θ x)) (hcs θ)).trans_eq
      (integral_rotInterp_eq hF_cont ⟨_, hF_bdd⟩ θ)
  let Φ : ℝ → ℝ := fun θ ↦ J θ + I * sin θ ^ 2 / 2
  have hΦ_deriv (θ : ℝ) : HasDerivAt Φ
      (sin θ * cos θ *
        (I - ∫ x, rotInterp θ (deriv h) x ^ 2 / rotInterp θ h x ∂gaussianReal 0 1)) θ := by
    have h1 := hasDerivAt_integral_rotInterp_mul_log hh hε hlow hM hM₁ hM₂ θ
    have h2 : HasDerivAt (fun t ↦ I * sin t ^ 2 / 2) (I * sin θ * cos θ) θ :=
      (((hasDerivAt_sin θ).pow 2).const_mul I |>.div_const 2).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by simp only [rotInterp]; ring)
  have hΦ_mono : MonotoneOn Φ (Icc 0 (π / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun θ _ ↦ (hΦ_deriv θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hΦ_deriv θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
    rw [(hΦ_deriv θ).deriv, interior_Icc] at *
    exact mul_nonneg (mul_nonneg
      (sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, pi_pos]))
      (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2.le⟩))
      (sub_nonneg.mpr (hfisher_le θ))
  have hmono := hΦ_mono ⟨le_rfl, by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], le_rfl⟩
    (by linarith [pi_pos])
  have hJ0 : J 0 = ∫ x, h x * Real.log (h x) ∂gaussianReal 0 1 := by simp [J, rotInterp]
  have hJpi : J (π / 2) =
      (∫ x, h x ∂gaussianReal 0 1) * Real.log (∫ x, h x ∂gaussianReal 0 1) := by
    simp [J, rotInterp]
  simp only [Φ, hJ0, hJpi, sin_zero, sin_pi_div_two] at hmono
  rw [Measure.entropy_def]; linarith

end RotationInterpolation

/-! ### Gross's 1D and multivariate Gaussian logarithmic Sobolev inequalities -/

section GrossLSI

/-- Convergence of `entropy` under uniform `L¹` dominance of `g_n` and `g_n * log g_n`. -/
private lemma tendsto_entropy_of_dominated {g : ℕ → ℝ → ℝ} {f b₁ b₂ : ℝ → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (g n) (gaussianReal 0 1))
    (hb₁ : Integrable b₁ (gaussianReal 0 1)) (hb₂ : Integrable b₂ (gaussianReal 0 1))
    (h1 : ∀ n, ∀ᵐ x ∂gaussianReal 0 1, ‖g n x‖ ≤ b₁ x)
    (h2 : ∀ n, ∀ᵐ x ∂gaussianReal 0 1, ‖g n x * Real.log (g n x)‖ ≤ b₂ x)
    (ht : ∀ᵐ x ∂gaussianReal 0 1, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ (gaussianReal 0 1).entropy (g n)) atTop
      (𝓝 ((gaussianReal 0 1).entropy f)) := by
  simp_rw [Measure.entropy_def]
  exact (tendsto_integral_of_dominated_convergence b₂
      (fun n ↦ continuous_mul_log.comp_aestronglyMeasurable (hm n)) hb₂ h2
      (ht.mono fun _ hx ↦ continuous_mul_log.continuousAt.tendsto.comp hx)).sub
    (continuous_mul_log.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence b₁ hm hb₁ h1 ht))

/-- Stage 1 (compactly supported smooth test functions): applying the Fisher-information bound to
`h_ε = u² + ε²` and letting `ε ↓ 0`. -/
private lemma entropy_sq_le_two_integral_deriv_sq_of_hasCompactSupport {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) :
    (gaussianReal 0 1).entropy (fun x ↦ u x ^ 2) ≤ 2 * ∫ x, deriv u x ^ 2 ∂gaussianReal 0 1 := by
  have hud : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
  obtain ⟨A, hA⟩ := huc.exists_bound_of_continuous hu.continuous
  obtain ⟨B, hB⟩ := (huc.deriv).exists_bound_of_continuous hud.continuous
  obtain ⟨C, hC⟩ := (huc.deriv.deriv).exists_bound_of_continuous (hud.continuous_deriv (by simp))
  have hA' (x : ℝ) : |u x| ≤ A := by simpa [Real.norm_eq_abs] using hA x
  have hB' (x : ℝ) : |deriv u x| ≤ B := by simpa [Real.norm_eq_abs] using hB x
  have hC' (x : ℝ) : |deriv (deriv u) x| ≤ C := by simpa [Real.norm_eq_abs] using hC x
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hsq_le (n : ℕ) (x : ℝ) : u x ^ 2 + ε n ^ 2 ≤ A ^ 2 + 1 := by
    have hε1 : ε n ≤ 1 := by
      dsimp [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : u x ^ 2 ≤ A ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA' x) 2
    nlinarith [hε_pos n]
  have hstep (n : ℕ) :
      (gaussianReal 0 1).entropy (fun x ↦ u x ^ 2 + ε n ^ 2) ≤
        2 * ∫ x, deriv u x ^ 2 ∂gaussianReal 0 1 := by
    let h : ℝ → ℝ := fun x ↦ u x ^ 2 + ε n ^ 2
    have hh : ContDiff ℝ 2 h := ((hu.of_le (by simp)).pow 2).add contDiff_const
    have hd1 (x : ℝ) : deriv h x = 2 * u x * deriv u x := by
      simpa [h] using
        (((hu.differentiable (by simp) x).hasDerivAt.pow 2).add_const (ε n ^ 2)).deriv.trans
          (by ring)
    have hd2 (x : ℝ) : deriv (deriv h) x = 2 * deriv u x ^ 2 + 2 * u x * deriv (deriv u) x := by
      rw [show deriv h = fun z ↦ 2 * u z * deriv u z from funext hd1]
      exact (((hu.differentiable (by simp) x).hasDerivAt.const_mul 2).mul
        (hud.differentiable (by simp) x).hasDerivAt).deriv.trans (by ring)
    have hlow (x : ℝ) : ε n ^ 2 ≤ h x := le_add_of_nonneg_left (sq_nonneg _)
    have hM (x : ℝ) : |h x| ≤ A ^ 2 + 1 := by
      rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]; exact hsq_le n x
    have hM₁ (x : ℝ) : |deriv h x| ≤ 2 * A * B := by
      rw [hd1 x, abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA' x) zero_le_two) (hB' x) (abs_nonneg _)
        (mul_nonneg zero_le_two ((abs_nonneg _).trans (hA' 0)))
    have hM₂ (x : ℝ) : |deriv (deriv h) x| ≤ 2 * B ^ 2 + 2 * A * C := by
      rw [hd2 x]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hB' x) 2) zero_le_two
      · rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hA' x) zero_le_two) (hC' x) (abs_nonneg _)
          (mul_nonneg zero_le_two ((abs_nonneg _).trans (hA' 0)))
    have hint1 : Integrable (fun x ↦ deriv h x ^ 2 / h x) (gaussianReal 0 1) := by
      simpa [rotInterp] using
        integrable_rotInterp_fisher (hh.of_le one_le_two) (hε_pos n) hlow hM hM₁ 0
    have hint2 : Integrable (fun x ↦ 4 * deriv u x ^ 2) (gaussianReal 0 1) :=
      (Integrable.of_bound (hud.continuous.pow 2).aestronglyMeasurable (B ^ 2)
        (.of_forall fun x ↦ by
          rw [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (deriv u x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB' x) 2)).const_mul 4
    calc (gaussianReal 0 1).entropy h
          ≤ (1 / 2 : ℝ) * ∫ x, deriv h x ^ 2 / h x ∂gaussianReal 0 1 :=
            entropy_le_half_integral_deriv_sq_div_gaussianReal hh (hε_pos n) hlow hM hM₁ hM₂
      _ ≤ (1 / 2 : ℝ) * ∫ x, 4 * deriv u x ^ 2 ∂gaussianReal 0 1 :=
            mul_le_mul_of_nonneg_left (integral_mono hint1 hint2 fun x ↦ by
              rw [hd1 x, div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg _)
                (sq_pos_of_pos (hε_pos n)))]
              nlinarith [sq_nonneg (deriv u x), sq_nonneg (ε n)]) (by norm_num)
      _ = 2 * ∫ x, deriv u x ^ 2 ∂gaussianReal 0 1 := by rw [integral_const_mul]; ring
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := A ^ 2 + 1)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  refine le_of_tendsto (tendsto_entropy_of_dominated
    (fun _ ↦ ((hu.continuous.pow 2).add continuous_const).aestronglyMeasurable)
    (integrable_const (A ^ 2 + 1)) (integrable_const K)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact hsq_le n x)
    (fun n ↦ .of_forall fun x ↦ hK _ ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), hsq_le n x⟩)
    (.of_forall fun x ↦ by
      simpa [ε] using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2))) (.of_forall hstep)

/-- Stage 2 (bounded smooth functions with `g' ∈ L²(γ)`): smooth expanding compact cutoffs. -/
private lemma entropy_sq_le_two_integral_deriv_sq_of_bdd {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 (gaussianReal 0 1)) :
    (gaussianReal 0 1).entropy (fun x ↦ g x ^ 2) ≤
      2 * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂gaussianReal 0 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχc : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  obtain ⟨D, hD⟩ := (χ.hasCompactSupport.deriv).exists_bound_of_continuous
    (hχc.continuous_deriv (by simp))
  have hD' (x : ℝ) : |deriv χ x| ≤ D := by simpa [Real.norm_eq_abs] using hD x
  let u : ℕ → ℝ → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ * x) * g x
  have hu_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) := (hχc.comp (contDiff_const.mul contDiff_id)).mul hg
  have hu_cs (n : ℕ) : HasCompactSupport (u n) :=
    (χ.hasCompactSupport.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).mul_right (f' := g)
  have hu_bdd (n : ℕ) (x : ℝ) : |u n x| ≤ M := by
    rw [abs_mul, abs_of_nonneg (χ.nonneg' _)]
    exact (mul_le_mul χ.le_one (hM x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hu_tend (x : ℝ) : Tendsto (fun n ↦ u n x) atTop (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * x) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with n hn
    simp [u, χ.one_of_mem_closedBall hn]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
    continuous_mul_log.continuousOn
  have hlim_ent : Tendsto (fun n ↦ (gaussianReal 0 1).entropy (fun x ↦ u n x ^ 2)) atTop
      (𝓝 ((gaussianReal 0 1).entropy (fun x ↦ g x ^ 2))) :=
    tendsto_entropy_of_dominated
      (fun n ↦ ((hu_smooth n).continuous.pow 2).aestronglyMeasurable)
      (integrable_const (M ^ 2)) (integrable_const K)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n x) 2)
      (fun n ↦ .of_forall fun x ↦ hK _ ⟨sq_nonneg _, by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu_bdd n x) 2⟩)
      (.of_forall fun x ↦ (hu_tend x).pow 2)
  have hdu_eq (n : ℕ) (x : ℝ) :
      deriv (u n) x = ((n : ℝ) + 1)⁻¹ * deriv χ (((n : ℝ) + 1)⁻¹ * x) * g x +
        χ (((n : ℝ) + 1)⁻¹ * x) * deriv g x := by
    have h1 : HasDerivAt (fun z : ℝ ↦ χ (((n : ℝ) + 1)⁻¹ * z))
        (deriv χ (((n : ℝ) + 1)⁻¹ * x) * ((n : ℝ) + 1)⁻¹) x :=
      (hχc.differentiable (by simp) _).hasDerivAt.comp x
        (by simpa using (hasDerivAt_id x).const_mul ((n : ℝ) + 1)⁻¹)
    exact (h1.mul (hg.differentiable (by simp) x).hasDerivAt).deriv.trans (by ring)
  have hdg_sq : Integrable (fun x ↦ deriv g x ^ 2) (gaussianReal 0 1) := by
    simpa only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs] using hdg.integrable_sq
  have hdu_tend (x : ℝ) : Tendsto (fun n ↦ deriv (u n) x ^ 2) atTop (𝓝 (deriv g x ^ 2)) := by
    refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * x) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with n hn
    have h1' : deriv χ (((n : ℝ) + 1)⁻¹ * x) = 0 := by
      have hev : (χ : ℝ → ℝ) =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹ * x)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hn] with y hy
        exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      rw [hev.deriv_eq, deriv_const]
    simp [hdu_eq n x, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hn), h1']
  have hlim_en : Tendsto (fun n ↦ ∫ x, deriv (u n) x ^ 2 ∂gaussianReal 0 1) atTop
      (𝓝 (∫ x, deriv g x ^ 2 ∂gaussianReal 0 1)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * (D * M) ^ 2 + 2 * deriv g x ^ 2)
      (fun n ↦ (((hu_smooth n).continuous_deriv (by simp)).pow 2).aestronglyMeasurable)
      ((integrable_const _).add (hdg_sq.const_mul 2))
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall hdu_tend)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdu_eq n x]
    have hinv : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have ha : |((n : ℝ) + 1)⁻¹ * deriv χ (((n : ℝ) + 1)⁻¹ * x) * g x| ≤ D * M := by
      rw [abs_mul, abs_mul]
      calc |((n : ℝ) + 1)⁻¹| * |deriv χ (((n : ℝ) + 1)⁻¹ * x)| * |g x|
          ≤ 1 * D * M := mul_le_mul (mul_le_mul hinv (hD' _) (abs_nonneg _) zero_le_one)
            (hM x) (abs_nonneg _) (mul_nonneg zero_le_one ((abs_nonneg _).trans (hD' 0)))
        _ = D * M := by ring
    have hb : |χ (((n : ℝ) + 1)⁻¹ * x) * deriv g x| ≤ |deriv g x| := by
      rw [abs_mul, abs_of_nonneg (χ.nonneg' _)]
      exact (mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)).trans_eq (one_mul _)
    have ha2 : (((n : ℝ) + 1)⁻¹ * deriv χ (((n : ℝ) + 1)⁻¹ * x) * g x) ^ 2 ≤ (D * M) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : (χ (((n : ℝ) + 1)⁻¹ * x) * deriv g x) ^ 2 ≤ deriv g x ^ 2 := by
      rw [← sq_abs, ← sq_abs (deriv g x)]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [sq_nonneg (((n : ℝ) + 1)⁻¹ * deriv χ (((n : ℝ) + 1)⁻¹ * x) * g x -
      χ (((n : ℝ) + 1)⁻¹ * x) * deriv g x)]
  simpa only [← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs, sq_abs] using
    le_of_tendsto_of_tendsto' hlim_ent (hlim_en.const_mul 2)
      fun n ↦ entropy_sq_le_two_integral_deriv_sq_of_hasCompactSupport (hu_smooth n) (hu_cs n)

/-- Smooth `1`-Lipschitz odd saturation `smoothSat1` (`= t` on `[-1, 1]`, `|·| ≤ 2`). -/
private def satBump1 (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private def smoothSat1 (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBump1 u

private lemma contDiff_satBump1 : ContDiff ℝ ∞ satBump1 :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma hasDerivAt_smoothSat1 (t : ℝ) : HasDerivAt smoothSat1 (satBump1 t) t :=
  intervalIntegral.integral_hasDerivAt_right (contDiff_satBump1.continuous.intervalIntegrable 0 t)
    (contDiff_satBump1.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBump1.continuous.continuousAt

private lemma contDiff_smoothSat1 : ContDiff ℝ ∞ smoothSat1 :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSat1 t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSat1 t).deriv] using contDiff_satBump1⟩

private lemma satBump1_nonneg (u : ℝ) : 0 ≤ satBump1 u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBump1_le_one (u : ℝ) : satBump1 u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma smoothSat1_odd (t : ℝ) : smoothSat1 (-t) = -smoothSat1 t := by
  have hev (u : ℝ) : satBump1 (-u) = satBump1 u := by
    simp only [satBump1, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
  have hcomp := intervalIntegral.integral_comp_neg (f := satBump1) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, hev] at hcomp
  rw [smoothSat1, hcomp, intervalIntegral.integral_symm]; rfl

private lemma abs_smoothSat1_le (t : ℝ) : |smoothSat1 t| ≤ min |t| 2 := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothSat1 s ∧ smoothSat1 s ≤ min s 2 := by
    refine ⟨intervalIntegral.integral_nonneg hs fun u _ ↦ satBump1_nonneg u, le_min ?_ ?_⟩
    · exact (intervalIntegral.integral_mono_on hs
        (contDiff_satBump1.continuous.intervalIntegrable 0 s)
        intervalIntegrable_const fun u _ ↦ satBump1_le_one u).trans_eq (by simp)
    · rcases le_or_gt s 2 with hs2 | hs2
      · exact ((intervalIntegral.integral_mono_on hs
          (contDiff_satBump1.continuous.intervalIntegrable 0 s)
          intervalIntegrable_const fun u _ ↦ satBump1_le_one u).trans_eq (by simp)).trans hs2
      · have hzero : ∫ u in (2 : ℝ)..s, satBump1 u = 0 := by
          rw [intervalIntegral.integral_of_le hs2.le]
          exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
            simp [satBump1, Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
        calc smoothSat1 s = (∫ u in (0 : ℝ)..2, satBump1 u) + ∫ u in (2 : ℝ)..s, satBump1 u :=
              (intervalIntegral.integral_add_adjacent_intervals
                (contDiff_satBump1.continuous.intervalIntegrable (μ := volume) 0 2)
                (contDiff_satBump1.continuous.intervalIntegrable (μ := volume) 2 s)).symm
          _ = smoothSat1 2 := by rw [hzero, add_zero]; rfl
          _ ≤ 2 := (intervalIntegral.integral_mono_on zero_le_two
              (contDiff_satBump1.continuous.intervalIntegrable 0 2)
              intervalIntegrable_const fun u _ ↦ satBump1_le_one u).trans_eq (by simp)
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hpos ht).1, abs_of_nonneg ht]; exact (hpos ht).2
  · rw [show smoothSat1 t = -smoothSat1 (-t) by rw [smoothSat1_odd, neg_neg], abs_neg,
      abs_of_nonneg (hpos (neg_nonneg.mpr ht)).1, abs_of_nonpos ht]
    exact (hpos (neg_nonneg.mpr ht)).2

private lemma smoothSat1_eq_self_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : smoothSat1 t = t := by
  have hpos {s : ℝ} (hs0 : 0 ≤ s) (hs1 : |s| ≤ 1) : smoothSat1 s = s := by
    rw [smoothSat1, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ))]
    · simp
    · intro u hu; rw [uIcc_of_le hs0] at hu
      have hu1 : u ≤ 1 := hu.2.trans (abs_le.mp hs1).2
      simp [satBump1, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u),
        Real.smoothTransition.one_of_one_le (by linarith [hu.1] : 1 ≤ 2 + u)]
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 ht
  · linarith [smoothSat1_odd t, hpos (neg_nonneg.mpr ht0) (by simpa using ht)]

private lemma abs_mul_log_le_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.self_sub_one_le_mul_log ha],
        (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    have hmono := mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)
    linarith

/-- **Gross's one-dimensional Gaussian logarithmic Sobolev inequality**: the standard Gaussian
measure `gaussianReal 0 1` on `ℝ` satisfies `LogSobolevInequality` with constant `1`. -/
theorem logSobolevInequality_gaussianReal_zero_one :
    (gaussianReal 0 1).LogSobolevInequality 1 := by
  rw [Measure.LogSobolevInequality_def]
  intro f hf hdf hf2 hf2log
  let g : ℕ → ℝ → ℝ := fun n x ↦ ((n : ℝ) + 1) * smoothSat1 (f x / ((n : ℝ) + 1))
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    contDiff_const.mul (contDiff_smoothSat1.comp (hf.div_const _))
  have hg_bdd (n : ℕ) (x : ℝ) : |g n x| ≤ 2 * ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_smoothSat1_le _).trans (min_le_right _ _)) hn.le
  have hg_abs_le (n : ℕ) (x : ℝ) : |g n x| ≤ |f x| := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn]
    calc ((n : ℝ) + 1) * |smoothSat1 (f x / ((n : ℝ) + 1))|
        ≤ ((n : ℝ) + 1) * |f x / ((n : ℝ) + 1)| :=
          mul_le_mul_of_nonneg_left ((abs_smoothSat1_le _).trans (min_le_left _ _)) hn.le
      _ = |f x| := by rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne']
  have hg_deriv_le (n : ℕ) (x : ℝ) : ‖fderiv ℝ (g n) x‖ ≤ ‖fderiv ℝ f x‖ := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd : HasDerivAt (g n) (satBump1 (f x / ((n : ℝ) + 1)) * deriv f x) x :=
      (((hasDerivAt_smoothSat1 _).comp x
        ((hf.differentiable (by simp) x).hasDerivAt.div_const _)).const_mul
          ((n : ℝ) + 1)).congr_deriv (by field_simp [hn.ne'])
    rw [← norm_deriv_eq_norm_fderiv, ← norm_deriv_eq_norm_fderiv, hd.deriv,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (satBump1_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (satBump1_le_one _) (abs_nonneg _)).trans_eq (one_mul _)
  have hgn_tend (x : ℝ) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have habs : |f x / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
      linarith [(Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn)]
    simp [g, smoothSat1_eq_self_of_abs_le_one habs, mul_div_cancel₀ _ hnpos.ne']
  have hstep (n : ℕ) :
      (gaussianReal 0 1).entropy (fun x ↦ g n x ^ 2) ≤
        2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂gaussianReal 0 1 := by
    have hdg_n : MemLp (fun x ↦ ‖fderiv ℝ (g n) x‖) 2 (gaussianReal 0 1) :=
      hdf.mono' ((hg_smooth n).continuous_fderiv (by simp)).norm.aestronglyMeasurable
        (.of_forall fun x ↦ by
          simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hg_deriv_le n x)
    calc (gaussianReal 0 1).entropy (fun x ↦ g n x ^ 2)
          ≤ 2 * ∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂gaussianReal 0 1 :=
            entropy_sq_le_two_integral_deriv_sq_of_bdd (hg_smooth n) (hg_bdd n) hdg_n
      _ ≤ 2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂gaussianReal 0 1 :=
            mul_le_mul_of_nonneg_left (integral_mono hdg_n.integrable_sq hdf.integrable_sq fun x ↦
              pow_le_pow_left₀ (norm_nonneg _) (hg_deriv_le n x) 2) zero_le_two
  have hlim_ent : Tendsto (fun n ↦ (gaussianReal 0 1).entropy (fun x ↦ g n x ^ 2)) atTop
      (𝓝 ((gaussianReal 0 1).entropy (fun x ↦ f x ^ 2))) :=
    tendsto_entropy_of_dominated
      (fun n ↦ ((hg_smooth n).continuous.pow 2).aestronglyMeasurable) hf2
      (hf2log.abs.add (integrable_const 1))
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2)
      (fun n ↦ .of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mul_log_le_of_le (sq_nonneg _) (by
          rw [← sq_abs, ← sq_abs (f x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2))
      (.of_forall fun x ↦ (hgn_tend x).pow 2)
  simpa only [mul_one] using le_of_tendsto hlim_ent (.of_forall hstep)

private lemma gaussianLSI_entropy_exp_half_sq (a : ℝ) :
    (gaussianReal 0 1).entropy (fun x ↦ Real.exp (a * x / 2) ^ 2) =
      (a ^ 2 / 2) * Real.exp (a ^ 2 / 2) := by
  simp_rw [pow_two, Real.exp_half_mul_exp_half]
  rw [Measure.entropy_def, integral_exp_mul_gaussianReal, Real.log_exp]
  have hint : (∫ x : ℝ, Real.exp (a * x) * Real.log (Real.exp (a * x)) ∂gaussianReal 0 1) =
      a * ∫ x : ℝ, x * Real.exp (a * x) ∂gaussianReal 0 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [Real.log_exp]; ring
  rw [hint, integral_mul_exp_mul_gaussianReal, NNReal.coe_one]
  ring_nf

private lemma gaussianLSI_energy_exp_half (a : ℝ) :
    (∫ x : ℝ, ‖fderiv ℝ (fun y : ℝ ↦ Real.exp (a * y / 2)) x‖ ^ 2 ∂gaussianReal 0 1) =
      (a ^ 2 / 4) * Real.exp (a ^ 2 / 2) := by
  have heq : (fun x : ℝ ↦ ‖fderiv ℝ (fun y : ℝ ↦ Real.exp (a * y / 2)) x‖ ^ 2) =
      fun x ↦ (a ^ 2 / 4) * Real.exp (a * x) := by
    funext x
    have hfun : (fun y : ℝ ↦ Real.exp (a * y / 2)) = fun y ↦ Real.exp ((a / 2) * y) := by
      funext y; congr 1; ring
    rw [hfun, norm_fderiv_exp_mul]
    have hx : (a / 2) * x = a * x / 2 := by ring
    rw [hx, mul_pow, sq_abs, pow_two (Real.exp (a * x / 2)), Real.exp_half_mul_exp_half]
    ring
  rw [heq, integral_const_mul, integral_exp_mul_gaussianReal]
  norm_num

private lemma gaussianLSI_one_le {C : ℝ}
    (hC : (gaussianReal 0 1).LogSobolevInequality C) : 1 ≤ C := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (1 * x / 2)
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hsg : HasSubgaussianMGF (fun x : ℝ ↦ x) 1 (gaussianReal 0 1) :=
    ⟨integrable_exp_mul_gaussianReal, fun t ↦ by simp [mgf_fun_id_gaussianReal]⟩
  have hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (gaussianReal 0 1) := by
    have h : MemLp (fun x : ℝ ↦ |(1 : ℝ) / 2| * Real.exp ((1 / 2) * x)) 2
        (gaussianReal 0 1) := by
      simpa using (hsg.memLp_exp_mul (1 / 2) 2).const_mul |(1 : ℝ) / 2|
    convert h using 1
    funext x
    dsimp [f]
    have hfun : (fun y : ℝ ↦ Real.exp (1 * y / 2)) = fun y ↦ Real.exp ((1 / 2) * y) := by
      funext y; congr 1; ring
    rw [hfun, norm_fderiv_exp_mul]
  have hf2 : Integrable (fun x ↦ f x ^ 2) (gaussianReal 0 1) := by
    simp_rw [f, pow_two, Real.exp_half_mul_exp_half]
    exact integrable_exp_mul_gaussianReal 1
  have hf2log : Integrable (fun x ↦ f x ^ 2 * Real.log (f x ^ 2)) (gaussianReal 0 1) := by
    have h := integrable_mul_exp_mul_gaussianReal 0 1 1
    convert h using 1
    funext x
    simp only [f, one_mul]
    rw [pow_two (Real.exp (x / 2)), Real.exp_half_mul_exp_half, Real.log_exp]
    ring
  have h := hC.apply f hf hdf hf2 hf2log
  dsimp [f] at h
  rw [gaussianLSI_entropy_exp_half_sq, gaussianLSI_energy_exp_half] at h
  have hexp : 0 < Real.exp ((1 : ℝ) ^ 2 / 2) := Real.exp_pos _
  nlinarith

/-- The optimal logarithmic Sobolev constant of `gaussianReal 0 1` is `1`. -/
theorem logSobolevConstant_gaussianReal_zero_one :
    Measure.logSobolevConstant (gaussianReal 0 1) = 1 :=
  le_antisymm (logSobolevInequality_gaussianReal_zero_one.logSobolevConstant_le (C := 1))
    (Measure.le_logSobolevConstant fun _ h ↦ by
      exact_mod_cast gaussianLSI_one_le h)

/-- Every 1D Gaussian measure `gaussianReal m v` satisfies `LogSobolevInequality` with constant
`(v : ℝ)` (including the degenerate case `v = 0`). -/
theorem logSobolevInequality_gaussianReal (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).LogSobolevInequality v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]; exact (Measure.logSobolevInequality_dirac_iff m).mpr le_rfl
  · have hmap : gaussianReal m v =
        ((gaussianReal 0 1).map (fun x : ℝ ↦ √(v : ℝ) • x)).map (· + m) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((· + m) ∘ fun x : ℝ ↦ √(v : ℝ) • x) = fun x ↦ m + √(v : ℝ) * x := by
        ext x; simp [smul_eq_mul, add_comm]
      rw [hcomp, gaussianReal_map_const_add_const_mul]
      congr 1
      · simp
      · apply NNReal.eq; simp [Real.sq_sqrt v.coe_nonneg]
    rw [hmap]
    have hsmul := logSobolevInequality_gaussianReal_zero_one.map_smul (a := √(v : ℝ))
    rw [Real.sq_sqrt v.coe_nonneg, mul_one] at hsmul
    exact hsmul.map_add_right m

/-- Exact characterization of admissible log-Sobolev constants for `gaussianReal m v`. -/
@[simp]
theorem logSobolevInequality_gaussianReal_iff (m : ℝ) (v : ℝ≥0) {C : ℝ} :
    (gaussianReal m v).LogSobolevInequality C ↔ (v : ℝ) ≤ C := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var, Measure.logSobolevInequality_dirac_iff, NNReal.coe_zero]
  · refine ⟨fun h ↦ ?_, (logSobolevInequality_gaussianReal m v).mono⟩
    have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
    have hmap : gaussianReal 0 1 =
        ((gaussianReal m v).map (· + (-m))).map (fun x : ℝ ↦ (√(v : ℝ))⁻¹ • x) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun x : ℝ ↦ (√(v : ℝ))⁻¹ • x) ∘ (· + (-m))) =
          fun x ↦ (-m / √(v : ℝ)) + (√(v : ℝ))⁻¹ * x := by
        ext x; simp [smul_eq_mul]; ring
      rw [hcomp, gaussianReal_map_const_add_const_mul]
      congr 1
      · field_simp [Real.sqrt_ne_zero'.mpr hv_pos]; ring
      · apply NNReal.eq; simp [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    have h1 := gaussianLSI_one_le
      (by rw [hmap]; exact (h.map_add_right (-m)).map_smul)
    rw [inv_pow, Real.sq_sqrt hv_pos.le] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 hv_pos.le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul] at hmul
    exact hmul

/-- The optimal logarithmic Sobolev constant of `gaussianReal m v` is `(v : ℝ≥0∞)`. -/
@[simp]
theorem logSobolevConstant_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Measure.logSobolevConstant (gaussianReal m v) = (v : ℝ≥0∞) :=
  le_antisymm (logSobolevInequality_gaussianReal m v).logSobolevConstant_le
    (Measure.le_logSobolevConstant fun _ h ↦ by
      exact_mod_cast (logSobolevInequality_gaussianReal_iff m v).mp h)

section Multivariate

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Multivariate Gross Gaussian logarithmic Sobolev inequality**: on every finite-dimensional
real inner product space `E` (including dimension `0`), `stdGaussian E` satisfies
`LogSobolevInequality` with constant `1`. -/
theorem logSobolevInequality_stdGaussian : (stdGaussian E).LogSobolevInequality 1 := by
  have hpi :
      (stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).LogSobolevInequality 1 := by
    rw [← map_pi_eq_stdGaussian]
    exact Measure.LogSobolevInequality.piLp (fun _ ↦ gaussianReal 0 1) 1
      (fun _ ↦ logSobolevInequality_gaussianReal_zero_one)
  simpa only [stdGaussian_map] using
    hpi.map_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr.symm

/-- On a nontrivial finite-dimensional real inner product space `E`, the optimal logarithmic
Sobolev constant of `stdGaussian E` is `1`. -/
@[simp]
theorem logSobolevConstant_stdGaussian [Nontrivial E] :
    Measure.logSobolevConstant (stdGaussian E) = 1 :=
  le_antisymm ((logSobolevInequality_stdGaussian E).logSobolevConstant_le (C := 1))
    (Measure.le_logSobolevConstant fun C h ↦ by
      have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
      have hpi : ((Measure.pi fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1).map
          (WithLp.toLp 2)).LogSobolevInequality C := by
        rw [map_pi_eq_stdGaussian]
        simpa only [stdGaussian_map] using h.map_linearIsometryEquiv (stdOrthonormalBasis ℝ E).repr
      exact_mod_cast gaussianLSI_one_le (hpi.of_piLp ⟨0, hpos⟩))

/-- **General multivariate Gaussian logarithmic Sobolev inequality**: for any finite index type `ι`,
mean `m : EuclideanSpace ℝ ι`, and symmetric positive-semidefinite covariance matrix
`S : Matrix ι ι ℝ`, `multivariateGaussian m S` satisfies `LogSobolevInequality` with constant
`‖S‖` (the Euclidean `ℓ²` operator norm of `S`). -/
theorem logSobolevInequality_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m S).LogSobolevInequality ‖S‖ := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hmap : multivariateGaussian m S =
      ((stdGaussian (EuclideanSpace ℝ ι)).map T).map (· + m) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((· + m) ∘ T) = fun x ↦ m + T x := funext fun x ↦ add_comm _ _
    rw [hcomp]; rfl
  have hnorm_sq : ‖T‖ ^ 2 = ‖S‖ := by
    rw [Matrix.l2_opNorm_toEuclideanCLM, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self]
    have hsym : (CFC.sqrt S).conjTranspose = CFC.sqrt S :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
    rw [hsym, CFC.sqrt_mul_sqrt_self S hS.nonneg]
  rw [hmap]
  have hT := (logSobolevInequality_stdGaussian (EuclideanSpace ℝ ι)).map_continuousLinearMap
    zero_le_one T
  rw [mul_one, hnorm_sq] at hT
  exact hT.map_add_right m

end Multivariate

end GrossLSI

/-! ### Mehler semigroup entropy decay and sharp Gaussian Lipschitz concentration -/

section MehlerAndConcentration

/-- **Exponential entropy decay along the 1D Mehler semigroup**: for `0 ≤ t` and any `C²` bounded
function `h : ℝ → ℝ` with `ε ^ 2 ≤ h` (`0 < ε`) and uniformly bounded first and second derivatives,
`(gaussianReal 0 1).entropy (mehler t h) ≤ exp (-2 * t) * (gaussianReal 0 1).entropy h`. -/
theorem entropy_mehler_le_gaussianReal {h : ℝ → ℝ} {ε M M₁ M₂ : ℝ}
    (hh : ContDiff ℝ 2 h) (hε : 0 < ε) (hlow : ∀ z, ε ^ 2 ≤ h z) (hM : ∀ z, |h z| ≤ M)
    (hM₁ : ∀ z, |deriv h z| ≤ M₁) (hM₂ : ∀ z, |deriv (deriv h) z| ≤ M₂)
    {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).entropy (mehler t h) ≤
      Real.exp (-2 * t) * (gaussianReal 0 1).entropy h := by
  let θ : ℝ → ℝ := fun s ↦ Real.arccos (Real.exp (-s))
  have hcos_θ (s : ℝ) (hs : 0 ≤ s) : cos (θ s) = Real.exp (-s) :=
    Real.cos_arccos (by linarith [Real.exp_pos (-s)]) (Real.exp_le_one_iff.mpr (by linarith))
  have hsin_θ (s : ℝ) (hs : 0 ≤ s) : sin (θ s) = √(1 - Real.exp (-2 * s)) := by
    rw [Real.sin_arccos, show Real.exp (-s) ^ 2 = Real.exp (-2 * s) by
      rw [sq, ← Real.exp_add]; congr 1; ring]
  have hmehler_eq (s : ℝ) (hs : 0 ≤ s) : mehler s h = rotInterp (θ s) h := by
    ext x; rw [mehler_def, rotInterp, hcos_θ s hs, hsin_θ s hs]
  have hh_int : Integrable h (gaussianReal 0 1) :=
    Integrable.of_bound hh.continuous.aestronglyMeasurable M
      (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using hM _)
  let H : ℝ → ℝ := fun s ↦
    (∫ x, rotInterp (θ s) h x * Real.log (rotInterp (θ s) h x) ∂gaussianReal 0 1) -
      (∫ x, h x ∂gaussianReal 0 1) * Real.log (∫ x, h x ∂gaussianReal 0 1)
  have hH_eq (s : ℝ) (hs : 0 ≤ s) : H s = (gaussianReal 0 1).entropy (mehler s h) := by
    rw [Measure.entropy_def, integral_mehler s hs hh_int, hmehler_eq s hs]
  let J : ℝ → ℝ := fun α ↦ ∫ x, rotInterp α h x * Real.log (rotInterp α h x) ∂gaussianReal 0 1
  have hJ_deriv (α : ℝ) : HasDerivAt J
      (-sin α * cos α * ∫ x, rotInterp α (deriv h) x ^ 2 / rotInterp α h x ∂gaussianReal 0 1) α :=
    hasDerivAt_integral_rotInterp_mul_log hh hε hlow hM hM₁ hM₂ α
  have hH_cont : ContinuousOn (fun s ↦ Real.exp (2 * s) * H s) (Ici 0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (((continuous_iff_continuousAt.mpr fun α ↦ (hJ_deriv α).continuousAt).comp
        (Real.continuous_arccos.comp (Real.continuous_exp.comp continuous_neg))).sub
          continuous_const)).continuousOn
  have hH_deriv {s : ℝ} (hs : 0 < s) :
      HasDerivAt H
        (-∫ x, deriv (rotInterp (θ s) h) x ^ 2 / rotInterp (θ s) h x ∂gaussianReal 0 1) s := by
    have hθ_d : HasDerivAt θ (Real.exp (-s) / √(1 - Real.exp (-2 * s))) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_id s).neg.exp
      have h2 := (Real.hasDerivAt_arccos (by linarith [Real.exp_pos (-s)])
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)).ne).comp s h1
      refine h2.congr_deriv ?_
      rw [show Real.exp (-s) ^ 2 = Real.exp (-2 * s) by rw [sq, ← Real.exp_add]; congr 1; ring]
      ring
    refine (((hJ_deriv (θ s)).comp s hθ_d).sub_const _).congr_deriv ?_
    have hsin_pos : 0 < √(1 - Real.exp (-2 * s)) :=
      Real.sqrt_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    have hderiv_eq (x : ℝ) :
        deriv (rotInterp (θ s) h) x = cos (θ s) * rotInterp (θ s) (deriv h) x :=
      (hasDerivAt_rotInterp_x (hh.of_le one_le_two) hM hM₁ (θ s) x).deriv
    simp_rw [hderiv_eq, mul_pow, mul_div_assoc, integral_const_mul]
    rw [hcos_θ s hs.le, hsin_θ s hs.le]
    have hne : √(1 - Real.exp (-2 * s)) ≠ 0 := hsin_pos.ne'
    have hmul : (√(1 - Real.exp (-2 * s)) *
        ∫ x, rotInterp (θ s) (deriv h) x ^ 2 / rotInterp (θ s) h x ∂gaussianReal 0 1) /
        √(1 - Real.exp (-2 * s)) =
        ∫ x, rotInterp (θ s) (deriv h) x ^ 2 / rotInterp (θ s) h x ∂gaussianReal 0 1 :=
      mul_div_cancel_left₀ _ hne
    rw [show (-√(1 - Real.exp (-2 * s)) * Real.exp (-s) *
        ∫ x, rotInterp (θ s) (deriv h) x ^ 2 / rotInterp (θ s) h x ∂gaussianReal 0 1) *
        (Real.exp (-s) / √(1 - Real.exp (-2 * s))) =
      -(Real.exp (-s) ^ 2 * ((√(1 - Real.exp (-2 * s)) *
        ∫ x, rotInterp (θ s) (deriv h) x ^ 2 / rotInterp (θ s) h x ∂gaussianReal 0 1) /
        √(1 - Real.exp (-2 * s)))) by ring, hmul]
  have hH_fisher {s : ℝ} (hs : 0 < s) :
      2 * H s ≤ ∫ x, deriv (rotInterp (θ s) h) x ^ 2 / rotInterp (θ s) h x ∂gaussianReal 0 1 := by
    have hh1 : ContDiff ℝ 1 h := hh.of_le one_le_two
    have hhd1 : ContDiff ℝ 1 (deriv h) := hh.deriv' (n := 1)
    have hQ_d1 (x : ℝ) : deriv (rotInterp (θ s) h) x = cos (θ s) * rotInterp (θ s) (deriv h) x :=
      (hasDerivAt_rotInterp_x hh1 hM hM₁ (θ s) x).deriv
    have hQ_d2 (x : ℝ) : deriv (deriv (rotInterp (θ s) h)) x =
        cos (θ s) ^ 2 * rotInterp (θ s) (deriv (deriv h)) x := by
      rw [show deriv (rotInterp (θ s) h) = fun z ↦ cos (θ s) * rotInterp (θ s) (deriv h) z from
        funext hQ_d1]
      exact ((hasDerivAt_rotInterp_x hhd1 hM₁ hM₂ (θ s) x).const_mul (cos (θ s))).deriv.trans
        (by ring)
    have hQ_c2 : ContDiff ℝ 2 (rotInterp (θ s) h) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_rotInterp_x hh1 hM hM₁ (θ s) x).differentiableAt, by simp, ?_⟩
      rw [show deriv (rotInterp (θ s) h) = fun z ↦ cos (θ s) * rotInterp (θ s) (deriv h) z from
        funext hQ_d1]
      exact contDiff_const.mul (contDiff_one_iff_deriv.mpr
        ⟨fun x ↦ (hasDerivAt_rotInterp_x hhd1 hM₁ hM₂ (θ s) x).differentiableAt, by
          rw [show deriv (rotInterp (θ s) (deriv h)) =
              fun z ↦ cos (θ s) * rotInterp (θ s) (deriv (deriv h)) z from
            funext fun x ↦ (hasDerivAt_rotInterp_x hhd1 hM₁ hM₂ (θ s) x).deriv]
          exact continuous_const.mul (continuous_rotInterp (hhd1.continuous_deriv le_rfl) hM₂ _)⟩)
    have hQ_M₁ (x : ℝ) : |deriv (rotInterp (θ s) h) x| ≤ M₁ := by
      rw [hQ_d1 x, abs_mul]
      exact (mul_le_mul (abs_cos_le_one _) (abs_rotInterp_le hM₁ (θ s) x) (abs_nonneg _)
        zero_le_one).trans_eq (one_mul M₁)
    have hQ_M₂ (x : ℝ) : |deriv (deriv (rotInterp (θ s) h)) x| ≤ M₂ := by
      rw [hQ_d2 x, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hc2 : cos (θ s) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_cos_le_one (θ s), abs_nonneg (cos (θ s))]
      exact (mul_le_mul hc2 (abs_rotInterp_le hM₂ (θ s) x) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul M₂)
    have hfish := entropy_le_half_integral_deriv_sq_div_gaussianReal hQ_c2 hε
      (le_rotInterp_of_le hh.continuous hM hlow (θ s)) (abs_rotInterp_le hM (θ s)) hQ_M₁ hQ_M₂
    rw [hH_eq s hs.le, hmehler_eq s hs.le]; linarith
  have hanti : AntitoneOn (fun s ↦ Real.exp (2 * s) * H s) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hH_cont
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact ((((hasDerivAt_id s).const_mul 2).exp).mul (hH_deriv hs)).differentiableAt
          |>.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Ici] at hs
    have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * u)) (2 * Real.exp (2 * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul 2).exp
    have hd : HasDerivAt (fun u ↦ Real.exp (2 * u) * H u)
        (Real.exp (2 * s) * (2 * H s -
          ∫ x, deriv (rotInterp (θ s) h) x ^ 2 / rotInterp (θ s) h x ∂gaussianReal 0 1)) s :=
      (hexp_d.mul (hH_deriv hs)).congr_deriv (by ring)
    rw [hd.deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hH_fisher hs))
  have hle : Real.exp (2 * t) * H t ≤ Real.exp (2 * 0) * H 0 := hanti (mem_Ici.mpr le_rfl) ht ht
  have hm0 : mehler 0 h = h := funext (mehler_zero h)
  rw [mul_zero, Real.exp_zero, one_mul, hH_eq 0 le_rfl, hm0, hH_eq t ht] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-2 * t)).le
  rw [← mul_assoc, ← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero, one_mul] at hmul
  exact hmul

section Concentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Sharp Gaussian Lipschitz MGF concentration**: under `stdGaussian E`, every `K`-Lipschitz
function `f : E → ℝ` has centered sub-Gaussian MGF with optimal variance proxy `K ^ 2`. -/
theorem hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂stdGaussian E) (K ^ 2) (stdGaussian E) := by
  simpa only [Real.toNNReal_one, one_mul] using
    (logSobolevInequality_stdGaussian E).hasSubgaussianMGF_of_lipschitzWith
      (C := 1) hf

/-- **Sharp one-sided Gaussian Lipschitz tail bound**: under `stdGaussian E`, every `K`-Lipschitz
`f : E → ℝ` satisfies
`(stdGaussian E).real {x | ε ≤ f x - ∫ y, f y ∂stdGaussian E} ≤ exp (-ε ^ 2 / (2 * K ^ 2))`
for all `0 ≤ ε`. -/
theorem measureReal_stdGaussian_sub_integral_ge_le_of_lipschitzWith {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian E).real {x | ε ≤ f x - ∫ y, f y ∂stdGaussian E} ≤
      Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  simpa only [NNReal.coe_one, mul_one] using
    (logSobolevInequality_stdGaussian E).measureReal_sub_integral_ge_le_of_lipschitzWith
      (C := 1) hf hε

/-- **Sharp two-sided Gaussian Lipschitz tail bound**: under `stdGaussian E`, every `K`-Lipschitz
`f : E → ℝ` satisfies
`(stdGaussian E).real {x | ε ≤ |f x - ∫ y, f y ∂stdGaussian E|} ≤ 2 * exp (-ε ^ 2 / (2 * K ^ 2))`
for all `0 ≤ ε`. -/
theorem measureReal_stdGaussian_abs_sub_integral_ge_le_of_lipschitzWith {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzWith K f) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian E).real {x | ε ≤ |f x - ∫ y, f y ∂stdGaussian E|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  simpa only [one_mul] using
    (logSobolevInequality_stdGaussian E).measureReal_abs_sub_integral_ge_le_of_lipschitzWith
      (C := 1) hf hε

/-- **Talagrand's `L¹` transportation–entropy inequality `T₁(1)` for `stdGaussian E`**. -/
theorem hasTransportEntropy_stdGaussian :
    InformationTheory.HasTransportEntropy (stdGaussian E) 1 :=
  (logSobolevInequality_stdGaussian E).hasTransportEntropy (C := 1)

end Concentration

section PiConcentration

variable {ι : Type*} [Fintype ι]

/-- **Sharp Gaussian product Lipschitz MGF concentration**: under
`Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`, if `f : (ι → ℝ) → ℝ` is `K`-Lipschitz with respect to
the Euclidean `ℓ²` metric (`f ∘ WithLp.ofLp 2` is `K`-Lipschitz on `EuclideanSpace ℝ ι`), then
`f - ∫ f` has `K ^ 2`-sub-Gaussian MGF. -/
theorem hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith {K : ℝ≥0}
    {f : (ι → ℝ) → ℝ} (hf : LipschitzWith K (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp)) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1) (K ^ 2)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hsub := hasSubgaussianMGF_stdGaussian_sub_integral_of_lipschitzWith
    (E := EuclideanSpace ℝ ι) hf
  have hmp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨WithLp.measurable_toLp 2 _, map_pi_eq_stdGaussian⟩
  have hmean : ∫ y, f y.ofLp ∂stdGaussian (EuclideanSpace ℝ ι) =
      ∫ y, f y ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian,
      integral_map (WithLp.measurable_toLp 2 _).aemeasurable hf.continuous.aestronglyMeasurable]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa only [Function.comp_def, WithLp.ofLp_toLp, hmean] using
      hmp.integrable_comp_of_integrable (hsub.integrable_exp_mul t)
  · rw [mgf]
    have hle := hsub.mgf_le t
    rw [mgf, hmean] at hle
    have hmap := integral_map (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1)
      (φ := WithLp.toLp 2) (WithLp.measurable_toLp 2 _).aemeasurable
      (f := fun x : EuclideanSpace ℝ ι ↦
        Real.exp (t * (f x.ofLp - ∫ y, f y ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1)))
      ((Real.continuous_exp.comp
        (continuous_const.mul (hf.continuous.sub continuous_const))).aestronglyMeasurable)
    rw [map_pi_eq_stdGaussian] at hmap
    simpa only [WithLp.ofLp_toLp] using hmap.symm.trans_le hle

/-- **Sharp one-sided Gaussian product Lipschitz tail bound**: under
`Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`, every Euclidean `K`-Lipschitz `f : (ι → ℝ) → ℝ`
satisfies upper tail `≤ exp (-ε ^ 2 / (2 * K ^ 2))` for all `0 ≤ ε`. -/
theorem measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith {K : ℝ≥0}
    {f : (ι → ℝ) → ℝ} (hf : LipschitzWith K (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {x | ε ≤ f x - ∫ y, f y ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1} ≤
      Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  simpa only [NNReal.coe_pow] using
    (hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith hf).measure_ge_le hε

/-- **Sharp two-sided Gaussian product Lipschitz tail bound**: under
`Measure.pi (fun _ : ι ↦ gaussianReal 0 1)`, every Euclidean `K`-Lipschitz `f : (ι → ℝ) → ℝ`
satisfies two-sided tail `≤ 2 * exp (-ε ^ 2 / (2 * K ^ 2))` for all `0 ≤ ε`. -/
theorem measureReal_pi_gaussianReal_abs_sub_integral_ge_le_of_lipschitzWith {K : ℝ≥0}
    {f : (ι → ℝ) → ℝ} (hf : LipschitzWith K (fun x : EuclideanSpace ℝ ι ↦ f x.ofLp))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι ↦ gaussianReal 0 1).real
        {x | ε ≤ |f x - ∫ y, f y ∂Measure.pi fun _ : ι ↦ gaussianReal 0 1|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by
  let μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let X : (ι → ℝ) → ℝ := fun x ↦ f x - ∫ y, f y ∂μ
  have hsub := hasSubgaussianMGF_pi_gaussianReal_sub_integral_of_lipschitzWith hf
  have hset : {x | ε ≤ |X x|} ⊆ {x | ε ≤ X x} ∪ {x | ε ≤ (-X) x} := fun x hx ↦ by
    rw [mem_ofPred_eq, le_abs'] at hx
    exact hx.elim (fun h1 ↦ Or.inr (by simp only [mem_ofPred_eq, Pi.neg_apply]; linarith)) Or.inl
  calc μ.real {x | ε ≤ |X x|} ≤ μ.real {x | ε ≤ X x} + μ.real {x | ε ≤ (-X) x} :=
        (measureReal_mono hset).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) + Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) :=
        add_le_add (by simpa only [NNReal.coe_pow] using hsub.measure_ge_le hε)
          (by simpa only [NNReal.coe_pow] using hsub.neg.measure_ge_le hε)
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (K : ℝ) ^ 2)) := by ring

end PiConcentration

end MehlerAndConcentration

/-! ### Sharpness and non-vacuity witness -/

section SharpnessWitness

/-- **Non-vacuity and sharpness witness for Gross's Gaussian LSI**: `gaussianReal 0 1` satisfies
`LogSobolevInequality 1`, and `f x = exp (x / 2)` attains exact equality with strictly positive
entropy. -/
theorem exists_gaussian_lsi_sharpness_witness :
    (gaussianReal 0 1).LogSobolevInequality 1 ∧
      ∃ f : ℝ → ℝ, (gaussianReal 0 1).entropy (fun x ↦ f x ^ 2) =
        2 * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂gaussianReal 0 1 ∧
        0 < (gaussianReal 0 1).entropy (fun x ↦ f x ^ 2) := by
  refine ⟨logSobolevInequality_gaussianReal_zero_one, fun x ↦ Real.exp (1 * x / 2), ?_, ?_⟩
  · rw [gaussianLSI_entropy_exp_half_sq, gaussianLSI_energy_exp_half]; ring
  · rw [gaussianLSI_entropy_exp_half_sq]; positivity

end SharpnessWitness

end ProbabilityTheory
