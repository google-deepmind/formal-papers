module

public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.MetricGraphSkewDiffusion.SkewHeatKernel.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Dirichlet Half-Line Heat Kernel, 3D Bessel Transition Law, and Uniform Moment Bounds

This module develops the Dirichlet half-line heat kernel estimates, the exact transition density
and finite-dimensional Markov law of the three-dimensional Euclidean Bessel process, and its
uniform inverse-moment, exponential-moment, and $L^{3/2}$ boundary-convergence bounds:

1. **Dirichlet half-line heat kernel bounds and boundary derivative**:
   reusing `PaperLib.ProbabilityTheory.dirichletHalfLineKernel`
   (`k_t(x, y) = ϕ_t(y - x) - ϕ_t(y + x)`), we establish the factorization
   `k_t(x, y) = ϕ_t(y - x) * (1 - exp (-2 * x * y / t))`, the small-`x` upper bound
   `k_t(x, y) / x ≤ (2 * y / t) * ϕ_t(y) * exp (y / t)` for `0 < x ≤ 1`, and the boundary slope
   limit `k_t(x, y) / x → (2 * y / t) * ϕ_t(y)` as `x ↓ 0`.
2. **Three-dimensional Bessel process, transition density, and Markov finite-dimensional law**:
   defining `bessel3D x W t = besselProcess (bessel3DOrigin x) W t` and
   `bessel3DTransitionDensity t x y = (y / x) * dirichletHalfLineKernel t x y` on `t, x, y > 0`
   (extended continuously to `x = 0` by `(2 * y ^ 2 / t) * ϕ_t(y)`), we establish the pathwise
   Lipschitz coupling `|R^x_s - R^y_s| ≤ |x - y|`, the uniform density upper bound
   `k_t^{(3)}(x, y) ≤ (2 / (t * √(2 * π * t))) * y ^ 2`, the exact 3D spherical angular integral
   `2π ∫_{-1}^1 exp(a v) dv = 4π sinh(a) / a`, the exact marginal law `hasLaw_bessel3D`,
   almost-sure strict positivity `ae_pos_bessel3D`, unit mass normalization, and the finite-grid
   Markov transition law `lintegral_bessel3D_grid` over any strictly increasing grid
   `0 = t_0 < t_1 < ... < t_m` via orthogonal invariance of the centered 3D Gaussian law.
3. **Uniform inverse-moment, exponential-moment, $L^p$ domination, and $x \downarrow 0$ limits**:
   we establish explicit uniform inverse-moment bounds
   `∫ (bessel3D x W t) ^ (-q) ∂P ≤ 2 / (t * √(2 * π * t) * (3 - q)) + 1` for `0 ≤ q < 3` and all
   `x ≥ 0`, exponential moments
   `∫ exp (c * bessel3D x W t) ∂P ≤ exp (|c| * |x|) * ∫ exp (|c| * y) ∂chiMeasure 3 √t`,
   uniform $L^p$ bounds (`1 ≤ p < 3`) for `exp (c * bessel3D x W t) / bessel3D x W t`, an $L^{3/2}$
   Vitali truncation lemma, and dominated convergence as `x ↓ 0` of
   `∫ F x / bessel3D x W t ∂P → ∫ F 0 / bessel3D 0 W t ∂P`.

The killed 1D Brownian finite-dimensional and path-space radial equivalence, exponential-area
boundary limits, compact-uniform convergence, and Wiener-space witness are developed in
`PaperLib.Probability.BrownianMotion.KilledBesselPath`.

## Main declarations

* `ProbabilityTheory.dirichletHalfLineKernel_eq_heatKernel1D_mul_one_sub_exp`,
  `ProbabilityTheory.dirichletHalfLineKernel_div_le`,
  `ProbabilityTheory.tendsto_dirichletHalfLineKernel_div_zero`,
  `ProbabilityTheory.tendsto_dirichletHalfLineKernel_div_nhdsGT_zero`.
* `ProbabilityTheory.bessel3DOrigin`, `ProbabilityTheory.bessel3D`,
  `ProbabilityTheory.continuous_bessel3D`, `ProbabilityTheory.abs_bessel3D_sub_le`,
  `ProbabilityTheory.abs_bessel3D_sub_zero_le`, `ProbabilityTheory.bessel3D_le_add_bessel3D_zero`.
* `ProbabilityTheory.bessel3DTransitionDensity`,
  `ProbabilityTheory.bessel3DTransitionDensity_le`,
  `ProbabilityTheory.two_mul_pi_mul_integral_Icc_neg_one_one_exp`,
  `ProbabilityTheory.bessel3DTransitionDensity_zero_eq_chiPDFReal`,
  `TauCeti.Probability.IsPreBrownianVector.hasLaw_bessel3D`,
  `TauCeti.Probability.IsPreBrownianVector.ae_pos_bessel3D`,
  `ProbabilityTheory.setLIntegral_Ioi_bessel3DTransitionDensity`.
* `ProbabilityTheory.iteratedKernelLIntegral`,
  `ProbabilityTheory.measurable_iteratedKernelLIntegral_param`,
  `TauCeti.Probability.IsPreBrownianVector.lintegral_bessel3D_grid`.
* `TauCeti.Probability.IsPreBrownianVector.integrable_bessel3D_rpow_neg`,
  `TauCeti.Probability.IsPreBrownianVector.integral_bessel3D_rpow_neg_le`,
  `TauCeti.Probability.IsPreBrownianVector.integrable_exp_mul_bessel3D`,
  `TauCeti.Probability.IsPreBrownianVector.integral_exp_mul_bessel3D_le`,
  `TauCeti.Probability.IsPreBrownianVector.integrable_exp_div_bessel3D_rpow`,
  `TauCeti.Probability.IsPreBrownianVector.integral_exp_div_bessel3D_rpow_le`,
  `TauCeti.Probability.IsPreBrownianVector.integrable_exp_div_bessel3D`,
  `ProbabilityTheory.tendsto_integral_of_ae_tendsto_of_bound_rpow`,
  `TauCeti.Probability.IsPreBrownianVector.tendsto_integral_div_bessel3D`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Dirichlet Half-Line Heat Kernel Factorization, Bound, and Boundary Slope -/

section DirichletKernelBounds

/-- Exact exponential factorization of the Dirichlet half-line heat kernel for `t > 0`:
`dirichletHalfLineKernel t x y = heatKernel1D t (y - x) * (1 - exp (-2 * x * y / t))`. -/
theorem dirichletHalfLineKernel_eq_heatKernel1D_mul_one_sub_exp {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    dirichletHalfLineKernel t x y =
      heatKernel1D t (y - x) * (1 - exp (-2 * x * y / t)) := by
  rw [dirichletHalfLineKernel_def, heatKernel1D_sub_comm, heatKernel1D_of_pos ht,
    heatKernel1D_of_pos ht]
  have hexp :
      exp (-(x + y) ^ 2 / (2 * t)) = exp (-(y - x) ^ 2 / (2 * t)) * exp (-2 * x * y / t) := by
    rw [← exp_add]; congr 1; field_simp [ht.ne']; ring
  rw [hexp]; ring

/-- Small-`x` domination bound for the Dirichlet half-line kernel: for `t > 0`, `0 < x ≤ 1`, and
`0 ≤ y`, `dirichletHalfLineKernel t x y / x ≤ (2 * y / t) * heatKernel1D t y * exp (y / t)`. -/
theorem dirichletHalfLineKernel_div_le {t x y : ℝ} (ht : 0 < t) (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) :
    dirichletHalfLineKernel t x y / x ≤ (2 * y / t) * heatKernel1D t y * exp (y / t) := by
  rw [dirichletHalfLineKernel_eq_heatKernel1D_mul_one_sub_exp ht x y, mul_div_assoc]
  have h1 : 1 - exp (-2 * x * y / t) ≤ 2 * x * y / t := by
    have h := add_one_le_exp (-2 * x * y / t)
    linarith [show -2 * x * y / t = -(2 * x * y / t) by ring]
  have hdiv : (1 - exp (-2 * x * y / t)) / x ≤ 2 * y / t :=
    (div_le_iff₀ hx0).mpr (by linarith [show 2 * y / t * x = 2 * x * y / t by ring])
  have hkern : heatKernel1D t (y - x) ≤ heatKernel1D t y * exp (y / t) := by
    rw [heatKernel1D_of_pos ht, heatKernel1D_of_pos ht, mul_assoc ((√(2 * π * t))⁻¹), ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (inv_nonneg.mpr (sqrt_nonneg _))
    have hdiff : -(y - x) ^ 2 / (2 * t) - (-y ^ 2 / (2 * t) + y / t) =
        -(x ^ 2 + 2 * (1 - x) * y) / (2 * t) := by field_simp [ht.ne']; ring
    have hneg : -(x ^ 2 + 2 * (1 - x) * y) / (2 * t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by nlinarith [sq_nonneg x])) (by positivity)
    linarith
  have hfrac_nn : 0 ≤ (1 - exp (-2 * x * y / t)) / x :=
    div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith) ht.le))) hx0.le
  calc heatKernel1D t (y - x) * ((1 - exp (-2 * x * y / t)) / x)
      ≤ (heatKernel1D t y * exp (y / t)) * (2 * y / t) :=
        mul_le_mul hkern hdiv hfrac_nn (mul_nonneg (heatKernel1D_nonneg t y) (exp_pos _).le)
    _ = (2 * y / t) * heatKernel1D t y * exp (y / t) := by ring

/-- Exact boundary slope limit of `dirichletHalfLineKernel`: for `t > 0` and any `y : ℝ`,
`dirichletHalfLineKernel t x y / x → (2 * y / t) * heatKernel1D t y` as `x → 0` (in particular as
`x ↓ 0`). -/
theorem tendsto_dirichletHalfLineKernel_div_zero {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Tendsto (fun x ↦ dirichletHalfLineKernel t x y / x) (𝓝[≠] 0)
      (𝓝 ((2 * y / t) * heatKernel1D t y)) := by
  have hd_sub : HasDerivAt (fun x ↦ -(x - y) ^ 2 / (2 * t)) (y / t) 0 :=
    ((((hasDerivAt_id 0).sub_const y).pow 2).neg.div_const (2 * t)).congr_deriv
      (by simp only [id_eq]; field_simp [ht.ne']; ring)
  have hd_add : HasDerivAt (fun x ↦ -(x + y) ^ 2 / (2 * t)) (-y / t) 0 :=
    ((((hasDerivAt_id 0).add_const y).pow 2).neg.div_const (2 * t)).congr_deriv
      (by simp only [id_eq]; field_simp [ht.ne']; ring)
  have hd : HasDerivAt (fun x ↦ dirichletHalfLineKernel t x y)
      ((2 * y / t) * heatKernel1D t y) 0 := by
    have hfun : (fun x ↦ dirichletHalfLineKernel t x y) = fun x ↦
        (√(2 * π * t))⁻¹ * (exp (-(x - y) ^ 2 / (2 * t)) - exp (-(x + y) ^ 2 / (2 * t))) := by
      ext x; rw [dirichletHalfLineKernel_def, heatKernel1D_of_pos ht, heatKernel1D_of_pos ht]; ring
    rw [hfun]
    refine ((hd_sub.exp.sub hd_add.exp).const_mul (√(2 * π * t))⁻¹).congr_deriv ?_
    rw [heatKernel1D_of_pos ht]; simp only [zero_sub, zero_add, neg_sq]; ring
  have hlim := hd.tendsto_slope_zero
  simp only [dirichletHalfLineKernel_zero_left, sub_zero, zero_add, smul_eq_mul] at hlim
  exact hlim.congr fun x ↦ (div_eq_inv_mul _ _).symm

/-- Right-hand boundary slope limit of `dirichletHalfLineKernel`: for `t > 0` and any `y : ℝ`,
`dirichletHalfLineKernel t x y / x → (2 * y / t) * heatKernel1D t y` as `x ↓ 0`. -/
theorem tendsto_dirichletHalfLineKernel_div_nhdsGT_zero {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Tendsto (fun x ↦ dirichletHalfLineKernel t x y / x) (𝓝[>] 0)
      (𝓝 ((2 * y / t) * heatKernel1D t y)) :=
  (tendsto_dirichletHalfLineKernel_div_zero ht y).mono_left (nhdsGT_le_nhdsNE 0)

end DirichletKernelBounds

/-! ### 2. Three-Dimensional Bessel Transition Density and Finite-Grid Markov Law -/

section Bessel3DTransition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- Canonical starting vector `(x, 0, 0) ∈ EuclideanSpace ℝ (Fin 3)` along the `0`-th coordinate
axis. -/
def bessel3DOrigin (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x • EuclideanSpace.single (0 : Fin 3) 1

/-- Definitional unfolding of `bessel3DOrigin`. -/
theorem bessel3DOrigin_def (x : ℝ) :
    bessel3DOrigin x = x • EuclideanSpace.single (0 : Fin 3) 1 := rfl

/-- Coordinate evaluation of `bessel3DOrigin x`. -/
@[simp, grind =]
theorem bessel3DOrigin_apply (x : ℝ) (i : Fin 3) :
    bessel3DOrigin x i = if i = 0 then x else 0 := by
  simp [bessel3DOrigin, EuclideanSpace.single]

/-- At `x = 0`, `bessel3DOrigin 0` is the zero vector. -/
@[simp, grind =]
theorem bessel3DOrigin_zero : bessel3DOrigin 0 = 0 := by
  simp [bessel3DOrigin]

/-- The Euclidean norm of `bessel3DOrigin x` is `|x|`. -/
@[simp, grind =]
theorem norm_bessel3DOrigin (x : ℝ) : ‖bessel3DOrigin x‖ = |x| := by
  rw [bessel3DOrigin_def, norm_smul, Real.norm_eq_abs,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0, mul_one]

/-- Three-dimensional Euclidean Bessel process started at radius `x ≥ 0` along the first axis:
`bessel3D x W t ω = besselProcess (bessel3DOrigin x) W t ω = ‖(x, 0, 0) + W_t(ω)‖`. -/
def bessel3D (x : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  besselProcess (bessel3DOrigin x) W t ω

/-- Definitional unfolding of `bessel3D`. -/
theorem bessel3D_def (x : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) :
    bessel3D x W = besselProcess (bessel3DOrigin x) W := rfl

/-- Pointwise evaluation of `bessel3D`. -/
@[simp, grind =]
theorem bessel3D_apply (x : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    bessel3D x W t ω = besselProcess (bessel3DOrigin x) W t ω := rfl

/-- At `x = 0`, `bessel3D 0 W` coincides with `besselProcess 0 W`. -/
@[simp, grind =]
theorem bessel3D_zero (W : Fin 3 → ℝ≥0 → Ω → ℝ) :
    bessel3D 0 W = besselProcess 0 W := by
  simp [bessel3D_def]

/-- `bessel3D` is everywhere nonnegative. -/
theorem bessel3D_nonneg (x : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 ≤ bessel3D x W t ω :=
  besselProcess_nonneg _ W t ω

/-- Continuity of `bessel3D x W · ω` when all three coordinates have continuous paths. -/
theorem continuous_bessel3D {x : ℝ} {W : Fin 3 → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hW_cont : ∀ i : Fin 3, Continuous (W i · ω)) :
    Continuous (bessel3D x W · ω) :=
  Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_const.add (hW_cont i)).pow 2)

/-- Pathwise 1-Lipschitz coupling of 3D Bessel processes driven by the same 3D Brownian motion:
`|bessel3D x W s ω - bessel3D y W s ω| ≤ |x - y|`. -/
theorem abs_bessel3D_sub_le (x y : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    |bessel3D x W s ω - bessel3D y W s ω| ≤ |x - y| := by
  rw [bessel3D_apply, bessel3D_apply, ← norm_euclideanDisplacedProcess,
    ← norm_euclideanDisplacedProcess]
  have hdiff : euclideanDisplacedProcess (bessel3DOrigin x) W s ω -
      euclideanDisplacedProcess (bessel3DOrigin y) W s ω = bessel3DOrigin (x - y) := by
    ext i; simp only [PiLp.sub_apply, euclideanDisplacedProcess_apply, bessel3DOrigin_apply]
    split_ifs <;> ring
  calc |‖euclideanDisplacedProcess (bessel3DOrigin x) W s ω‖ -
        ‖euclideanDisplacedProcess (bessel3DOrigin y) W s ω‖|
      ≤ ‖euclideanDisplacedProcess (bessel3DOrigin x) W s ω -
          euclideanDisplacedProcess (bessel3DOrigin y) W s ω‖ := abs_norm_sub_norm_le _ _
    _ = |x - y| := by rw [hdiff, norm_bessel3DOrigin]

/-- Pathwise coupling to the origin-started 3D Bessel process:
`|bessel3D x W s ω - bessel3D 0 W s ω| ≤ |x|`. -/
theorem abs_bessel3D_sub_zero_le (x : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    |bessel3D x W s ω - bessel3D 0 W s ω| ≤ |x| := by
  simpa only [sub_zero] using abs_bessel3D_sub_le x 0 W s ω

/-- Pointwise triangle upper bound `bessel3D x W s ω ≤ |x| + bessel3D 0 W s ω`. -/
theorem bessel3D_le_add_bessel3D_zero (x : ℝ) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    bessel3D x W s ω ≤ |x| + bessel3D 0 W s ω := by
  linarith [(abs_le.mp (abs_bessel3D_sub_zero_le x W s ω)).2]

/-- Three-dimensional Bessel transition density
`k_t^{(3)}(x, y) = (y / x) * k_t(x, y)` for `t, x, y > 0`, extended continuously to the entrance
boundary `x = 0` by `(2 * y ^ 2 / t) * ϕ_t(y)` and guarded to `0` off the positive domain. -/
def bessel3DTransitionDensity (t x y : ℝ) : ℝ :=
  if 0 < t ∧ 0 < x ∧ 0 < y then (y / x) * dirichletHalfLineKernel t x y
  else if 0 < t ∧ x = 0 ∧ 0 < y then (2 * y ^ 2 / t) * heatKernel1D t y
  else 0

/-- Definitional unfolding of `bessel3DTransitionDensity`. -/
theorem bessel3DTransitionDensity_def (t x y : ℝ) :
    bessel3DTransitionDensity t x y =
      if 0 < t ∧ 0 < x ∧ 0 < y then (y / x) * dirichletHalfLineKernel t x y
      else if 0 < t ∧ x = 0 ∧ 0 < y then (2 * y ^ 2 / t) * heatKernel1D t y
      else 0 := rfl

/-- Interior evaluation of `bessel3DTransitionDensity` for `t, x, y > 0`. -/
@[simp, grind =]
theorem bessel3DTransitionDensity_of_pos {t x y : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y) :
    bessel3DTransitionDensity t x y = (y / x) * dirichletHalfLineKernel t x y := by
  simp [bessel3DTransitionDensity, ht, hx, hy]

/-- Entrance-boundary evaluation of `bessel3DTransitionDensity` at `x = 0` for `t, y > 0`. -/
@[simp, grind =]
theorem bessel3DTransitionDensity_zero_left {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    bessel3DTransitionDensity t 0 y = (2 * y ^ 2 / t) * heatKernel1D t y := by
  simp [bessel3DTransitionDensity, ht, hy]

/-- `bessel3DTransitionDensity` vanishes for nonpositive target `y ≤ 0`. -/
@[simp, grind =]
theorem bessel3DTransitionDensity_of_nonpos_right (t x : ℝ) {y : ℝ} (hy : y ≤ 0) :
    bessel3DTransitionDensity t x y = 0 := by
  simp [bessel3DTransitionDensity, not_lt.mpr hy]

/-- `bessel3DTransitionDensity` is everywhere nonnegative. -/
theorem bessel3DTransitionDensity_nonneg (t x y : ℝ) :
    0 ≤ bessel3DTransitionDensity t x y := by
  rw [bessel3DTransitionDensity_def]
  split_ifs with h1 h2
  · exact mul_nonneg (div_nonneg h1.2.2.le h1.2.1.le)
      (dirichletHalfLineKernel_nonneg t h1.2.1.le h1.2.2.le)
  · exact mul_nonneg (by have := h2.1; positivity) (heatKernel1D_nonneg t y)
  · exact le_rfl

/-- Strict positivity of `bessel3DTransitionDensity` on `t > 0`, `x ≥ 0`, `y > 0`. -/
theorem bessel3DTransitionDensity_pos {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 < y) :
    0 < bessel3DTransitionDensity t x y := by
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [bessel3DTransitionDensity_zero_left ht hy]
    exact mul_pos (by positivity) (heatKernel1D_pos ht y)
  · rw [bessel3DTransitionDensity_of_pos ht hxpos hy]
    exact mul_pos (div_pos hy hxpos) (dirichletHalfLineKernel_pos ht hxpos hy)

/-- Uniform quadratic upper bound for the 3D Bessel transition density near the origin: for all
`t > 0`, `x ≥ 0`, and `y ≥ 0`,
`bessel3DTransitionDensity t x y ≤ 2 / (t * √(2 * π * t)) * y ^ 2`. -/
theorem bessel3DTransitionDensity_le {t x y : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bessel3DTransitionDensity t x y ≤ 2 / (t * √(2 * π * t)) * y ^ 2 := by
  have hphi_le (z : ℝ) : heatKernel1D t z ≤ (√(2 * π * t))⁻¹ := by
    rw [heatKernel1D_of_pos ht]
    have hexp : exp (-z ^ 2 / (2 * t)) ≤ 1 :=
      exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by positivity))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (sqrt_nonneg _))
  rcases hy.eq_or_lt with rfl | hypos
  · rw [bessel3DTransitionDensity_of_nonpos_right t x le_rfl]; positivity
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [bessel3DTransitionDensity_zero_left ht hypos]
    calc (2 * y ^ 2 / t) * heatKernel1D t y
        ≤ (2 * y ^ 2 / t) * (√(2 * π * t))⁻¹ :=
          mul_le_mul_of_nonneg_left (hphi_le y) (by positivity)
      _ = 2 / (t * √(2 * π * t)) * y ^ 2 := by ring
  · rw [bessel3DTransitionDensity_of_pos ht hxpos hypos,
      dirichletHalfLineKernel_eq_heatKernel1D_mul_one_sub_exp ht x y]
    have h1 : 1 - exp (-2 * x * y / t) ≤ 2 * x * y / t := by
      have h := add_one_le_exp (-2 * x * y / t)
      linarith [show -2 * x * y / t = -(2 * x * y / t) by ring]
    have h1_nn : 0 ≤ 1 - exp (-2 * x * y / t) :=
      sub_nonneg.mpr (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) ht.le))
    calc (y / x) * (heatKernel1D t (y - x) * (1 - exp (-2 * x * y / t)))
        ≤ (y / x) * ((√(2 * π * t))⁻¹ * (2 * x * y / t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hphi_le (y - x)) h1 h1_nn (inv_nonneg.mpr (sqrt_nonneg _))) (by positivity)
      _ = 2 / (t * √(2 * π * t)) * y ^ 2 := by field_simp [ht.ne', hxpos.ne']

/-- Joint measurability of `(x, y) ↦ bessel3DTransitionDensity t x y`. -/
lemma measurable_uncurry_bessel3DTransitionDensity (t : ℝ) :
    Measurable (Function.uncurry (bessel3DTransitionDensity t)) := by
  have mh : Measurable (heatKernel1D t) := measurable_heatKernel1D t
  have mdir : Measurable (fun p : ℝ × ℝ ↦ dirichletHalfLineKernel t p.1 p.2) := by
    simp_rw [dirichletHalfLineKernel_def]
    exact (mh.comp (measurable_fst.sub measurable_snd)).sub
      (mh.comp (measurable_fst.add measurable_snd))
  change Measurable (fun p : ℝ × ℝ ↦ bessel3DTransitionDensity t p.1 p.2)
  by_cases ht : 0 < t
  · have hEq : (fun p : ℝ × ℝ ↦ bessel3DTransitionDensity t p.1 p.2) = fun p ↦
        if 0 < p.1 ∧ 0 < p.2 then (p.2 / p.1) * dirichletHalfLineKernel t p.1 p.2
        else if p.1 = 0 ∧ 0 < p.2 then (2 * p.2 ^ 2 / t) * heatKernel1D t p.2 else 0 := by
      ext p; simp [bessel3DTransitionDensity, ht]
    rw [hEq]
    refine Measurable.ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))
      ((measurable_snd.div measurable_fst).mul mdir) ?_
    refine Measurable.ite
      ((measurableSet_eq_fun measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const measurable_snd))
      ((((measurable_snd.pow_const 2).const_mul 2).div_const t).mul (mh.comp measurable_snd))
      measurable_const
  · have hEq : (fun p : ℝ × ℝ ↦ bessel3DTransitionDensity t p.1 p.2) = fun _ ↦ 0 := by
      ext p; simp [bessel3DTransitionDensity, ht]
    rw [hEq]
    exact measurable_const

/-- Measurability of `y ↦ bessel3DTransitionDensity t x y`. -/
@[fun_prop]
lemma measurable_bessel3DTransitionDensity_right (t x : ℝ) :
    Measurable (bessel3DTransitionDensity t x) :=
  (measurable_uncurry_bessel3DTransitionDensity t).comp (measurable_const.prodMk measurable_id)

/-- Exact spherical angular integral: for `a ≠ 0`,
`2 * π * ∫ v in Icc (-1 : ℝ) 1, exp (a * v) = 4 * π * sinh a / a`. -/
theorem two_mul_pi_mul_integral_Icc_neg_one_one_exp {a : ℝ} (ha : a ≠ 0) :
    2 * π * ∫ v in Icc (-1 : ℝ) 1, exp (a * v) = 4 * π * Real.sinh a / a := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hderiv : ∀ v ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun u ↦ exp (a * u) / a) (exp (a * v)) v :=
    fun v _ ↦ by simpa [mul_div_cancel_right₀ _ ha] using
      (((hasDerivAt_id v).const_mul a).congr_deriv (mul_one a)).exp.div_const a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _),
    Real.sinh_eq]
  field_simp [ha]; ring

/-- At the entrance boundary `x = 0`, `bessel3DTransitionDensity t 0` equals `chiPDFReal 3 √t`. -/
theorem bessel3DTransitionDensity_zero_eq_chiPDFReal {t : ℝ} (ht : 0 < t) (y : ℝ) :
    bessel3DTransitionDensity t 0 y = chiPDFReal 3 √t y := by
  by_cases hy : 0 < y
  · rw [bessel3DTransitionDensity_zero_left ht hy, heatKernel1D_of_pos ht,
      chiPDFReal_of_pos (by norm_num) (sqrt_pos.mpr ht) hy]
    have hG : Real.Gamma (3 / 2 : ℝ) = √π / 2 := by
      have h := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
      rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, Real.Gamma_one_half_eq] at h; linarith
    have hpow2 : (2 : ℝ) ^ (1 - (3 : ℝ) / 2) = (√2)⁻¹ := by
      rw [show (1 - (3 : ℝ) / 2 : ℝ) = -(1 / 2) by norm_num,
        Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow]
    have hpowy : (y / √t) ^ ((3 : ℝ) - 1) = y ^ 2 / t := by
      rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, div_pow, sq_sqrt ht.le]
    have hexp : -((y / √t) ^ 2) / 2 = -y ^ 2 / (2 * t) := by
      rw [div_pow, sq_sqrt ht.le]; field_simp [ht.ne']
    have hsq : √(2 * π * t) = √2 * √π * √t := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
    rw [hG, hpow2, hpowy, hexp, hsq]
    field_simp [(sqrt_pos.mpr zero_lt_two).ne', (sqrt_pos.mpr pi_pos).ne',
      (sqrt_pos.mpr ht).ne', ht.ne']
  · rw [bessel3DTransitionDensity_of_nonpos_right t 0 (not_lt.mp hy),
      chiPDFReal_of_nonpos (not_lt.mp hy)]

/-- Exact 1D exponential integral over `(-y, y)` corresponding to the spherical angular factor. -/
private lemma integral_Ioo_neg_exp {a y : ℝ} (ha : a ≠ 0) (hy : 0 < y) :
    ∫ u in Ioo (-y) y, exp (a * u) = (exp (a * y) - exp (-(a * y))) / a := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -y ≤ y)]
  have hderiv : ∀ u ∈ uIcc (-y) y, HasDerivAt (fun v ↦ exp (a * v) / a) (exp (a * u)) u :=
    fun u _ ↦ by simpa [mul_div_cancel_right₀ _ ha] using
      (((hasDerivAt_id u).const_mul a).congr_deriv (mul_one a)).exp.div_const a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  simp only [mul_neg, sub_div]

/-- Core radial disintegration in `ℝ × ℝ_{>0}`: integrating `g (√(u^2 + v))` against
`gaussianReal x t × expMeasure (1 / (2 * t))` yields `bessel3DTransitionDensity t x y`
(`t, x > 0`). -/
private lemma lintegral_gaussian_prod_exp_sqrt {t x : ℝ} (ht : 0 < t) (hx : 0 < x)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p : ℝ × ℝ, g (√(p.1 ^ 2 + p.2)) ∂((gaussianReal x t.toNNReal).prod
      (expMeasure (1 / (2 * t)))) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (bessel3DTransitionDensity t x y) * g y := by
  have ht_nn : t.toNNReal ≠ 0 := by simpa [Real.toNNReal_eq_zero] using ht
  let _ : IsProbabilityMeasure (expMeasure (1 / (2 * t))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hmeas_g : Measurable (fun p : ℝ × ℝ ↦ g (√(p.1 ^ 2 + p.2))) :=
    hg.comp (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add measurable_snd))
  rw [lintegral_prod _ hmeas_g.aemeasurable, gaussianReal_of_var_ne_zero x ht_nn,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF x t.toNNReal)
      (hmeas_g.lintegral_prod_right')]
  have hinner (u : ℝ) :
      ∫⁻ v, g (√(u ^ 2 + v)) ∂expMeasure (1 / (2 * t)) =
        ∫⁻ y in Ioi |u|, ENNReal.ofReal ((y / t) * exp (-(y ^ 2 - u ^ 2) / (2 * t))) * g y := by
    have hmeas_u : Measurable (fun v : ℝ ↦ g (√(u ^ 2 + v))) :=
      hg.comp (Real.continuous_sqrt.measurable.comp (measurable_const.add measurable_id))
    have hmeas_exp : Measurable (exponentialPDF (1 / (2 * t))) :=
      ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal _)
    rw [expMeasure_eq_withDensity_restrict_Ioi,
      lintegral_withDensity_eq_lintegral_mul _ hmeas_exp hmeas_u]
    let φ : ℝ → ℝ := fun y ↦ y ^ 2 - u ^ 2
    have hφ_img : φ '' Ioi |u| = Ioi (0 : ℝ) := by
      ext v; simp only [mem_image, mem_Ioi, φ]
      refine ⟨fun ⟨y, hy, h⟩ ↦ ?_,
        fun hv ↦ ⟨√(u ^ 2 + v), ?_, by rw [Real.sq_sqrt (by positivity)]; ring⟩⟩
      · have hsq : u ^ 2 < y ^ 2 := by
          rw [← sq_abs u]; exact sq_lt_sq' (by linarith [abs_nonneg u]) hy
        linarith
      · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
    have hφ_inj : InjOn φ (Ioi |u|) := fun y₁ hy₁ y₂ hy₂ heq ↦ by
      have h1 : 0 ≤ y₁ := (abs_nonneg u).trans hy₁.le
      have h2 : 0 ≤ y₂ := (abs_nonneg u).trans hy₂.le
      dsimp [φ] at heq; nlinarith
    have hφ_deriv : ∀ y ∈ Ioi |u|, HasDerivWithinAt φ (2 * y) (Ioi |u|) y := fun y _ ↦
      (((hasDerivAt_pow 2 y).sub_const (u ^ 2)).congr_deriv (by norm_num)).hasDerivWithinAt
    rw [← hφ_img, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := lt_of_le_of_lt (abs_nonneg u) hy
    have hφ_pos : 0 < φ y := by
      have hsq : u ^ 2 < y ^ 2 := by
        rw [← sq_abs u]; exact sq_lt_sq' (by linarith [abs_nonneg u]) hy
      dsimp [φ]; linarith
    have hsqrt : √(u ^ 2 + φ y) = y := by dsimp [φ]; rw [add_sub_cancel, Real.sqrt_sq hy0.le]
    simp only [Pi.mul_apply]
    rw [hsqrt, abs_of_pos (mul_pos two_pos hy0), exponentialPDF_eq,
      ite_eq_left hφ_pos.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; dsimp [φ]
    rw [show -(1 / (2 * t) * (y ^ 2 - u ^ 2)) = -(y ^ 2 - u ^ 2) / (2 * t) by ring]
    field_simp [ht.ne']
  simp_rw [hinner]
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦ (Ioi |p.1|).indicator (fun y ↦
      gaussianPDF x t.toNNReal p.1 *
        ENNReal.ofReal ((y / t) * exp (-(y ^ 2 - p.1 ^ 2) / (2 * t))) * g y) p.2) := by
    have hbase : Measurable (fun p : ℝ × ℝ ↦ gaussianPDF x t.toNNReal p.1 *
        ENNReal.ofReal ((p.2 / t) * exp (-(p.2 ^ 2 - p.1 ^ 2) / (2 * t))) * g p.2) :=
      (((measurable_gaussianPDF x t.toNNReal).comp measurable_fst).mul
        (ENNReal.measurable_ofReal.comp ((measurable_snd.div_const t).mul
          (Real.measurable_exp.comp
            (((measurable_snd.pow_const 2).sub
              (measurable_fst.pow_const 2)).neg.div_const _))))).mul
        (hg.comp measurable_snd)
    convert hbase.indicator
      (measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_snd) using 1
    ext ⟨u, y⟩; by_cases h : |u| < y <;> simp [h]
  have hrew1 :
      ∫⁻ u, (gaussianPDF x t.toNNReal * fun u' ↦
        ∫⁻ y in Ioi |u'|, ENNReal.ofReal ((y / t) * exp (-(y ^ 2 - u' ^ 2) / (2 * t))) * g y) u =
      ∫⁻ u, ∫⁻ y, (Ioi |u|).indicator (fun y ↦ gaussianPDF x t.toNNReal u *
        ENNReal.ofReal ((y / t) * exp (-(y ^ 2 - u ^ 2) / (2 * t))) * g y) y := by
    refine lintegral_congr fun u ↦ ?_
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul' _ _ (gaussianPDF_lt_top.ne), ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_; by_cases h : y ∈ Ioi |u| <;> simp [h, mul_assoc]
  rw [hrew1, lintegral_lintegral_swap hF_meas.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : 0 < y
  · rw [indicator_of_mem (mem_Ioi.mpr hy)]
    set C : ℝ := (√(2 * π * t))⁻¹ * (y / t) * exp (-(x ^ 2 + y ^ 2) / (2 * t))
    have hC : 0 ≤ C := by positivity
    have hsec :
        (fun u : ℝ ↦ (Ioi |u|).indicator (fun y' ↦ gaussianPDF x t.toNNReal u *
          ENNReal.ofReal ((y' / t) * exp (-(y' ^ 2 - u ^ 2) / (2 * t))) * g y') y) =
        (Ioo (-y) y).indicator (fun u ↦ ENNReal.ofReal (C * exp ((x / t) * u)) * g y) := by
      ext u
      have hmem : y ∈ Ioi |u| ↔ u ∈ Ioo (-y) y := by simp [abs_lt]
      by_cases hu : u ∈ Ioo (-y) y
      · rw [indicator_of_mem (hmem.mpr hu), indicator_of_mem hu, gaussianPDF, gaussianPDFReal_def,
          Real.coe_toNNReal _ ht.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; dsimp only [C]
        have hexp : exp (-(u - x) ^ 2 / (2 * t)) * exp (-(y ^ 2 - u ^ 2) / (2 * t)) =
            exp (-(x ^ 2 + y ^ 2) / (2 * t)) * exp ((x / t) * u) := by
          rw [← exp_add, ← exp_add]; congr 1; field_simp [ht.ne']; ring
        calc (√(2 * π * t))⁻¹ * exp (-(u - x) ^ 2 / (2 * t)) *
              ((y / t) * exp (-(y ^ 2 - u ^ 2) / (2 * t)))
            = (√(2 * π * t))⁻¹ * (y / t) *
                (exp (-(u - x) ^ 2 / (2 * t)) * exp (-(y ^ 2 - u ^ 2) / (2 * t))) := by ring
          _ = _ := by rw [hexp]; ring
      · rw [indicator_of_notMem (mt hmem.mp hu), indicator_of_notMem hu]
    rw [hsec, lintegral_indicator measurableSet_Ioo]
    simp_rw [ENNReal.ofReal_mul hC]
    have hme : Measurable (fun u : ℝ ↦ ENNReal.ofReal (exp (x / t * u))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    have hmeC : Measurable (fun u : ℝ ↦ ENNReal.ofReal C * ENNReal.ofReal (exp (x / t * u))) :=
      measurable_const.mul hme
    rw [lintegral_mul_const _ hmeC, lintegral_const_mul _ hme]
    congr 1
    have hint_exp : IntegrableOn (fun u : ℝ ↦ exp ((x / t) * u)) (Ioo (-y) y) volume :=
      (continuous_exp.comp (continuous_const.mul continuous_id)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (exp_pos _).le),
      ← ENNReal.ofReal_mul hC, integral_Ioo_neg_exp (div_pos hx ht).ne' hy,
      bessel3DTransitionDensity_of_pos ht hx hy, dirichletHalfLineKernel_def,
      heatKernel1D_of_pos ht, heatKernel1D_of_pos ht]
    congr 1; dsimp only [C]
    have hexp1 : exp (-(x ^ 2 + y ^ 2) / (2 * t)) * exp (x / t * y) =
        exp (-(x - y) ^ 2 / (2 * t)) := by rw [← exp_add]; congr 1; field_simp [ht.ne']; ring
    have hexp2 : exp (-(x ^ 2 + y ^ 2) / (2 * t)) * exp (-(x / t * y)) =
        exp (-(x + y) ^ 2 / (2 * t)) := by rw [← exp_add]; congr 1; field_simp [ht.ne']; ring
    calc (√(2 * π * t))⁻¹ * (y / t) * exp (-(x ^ 2 + y ^ 2) / (2 * t)) *
          ((exp (x / t * y) - exp (-(x / t * y))) / (x / t))
        = (y / x) * (√(2 * π * t))⁻¹ *
            (exp (-(x ^ 2 + y ^ 2) / (2 * t)) * exp (x / t * y) -
              exp (-(x ^ 2 + y ^ 2) / (2 * t)) * exp (-(x / t * y))) := by
            field_simp [ht.ne', hx.ne']
      _ = _ := by rw [hexp1, hexp2]; ring
  · rw [indicator_of_notMem (by simpa using hy)]
    simp [show ∀ u : ℝ, y ∉ Ioi |u| from fun u hm ↦ hy (lt_of_le_of_lt (abs_nonneg u) hm)]

end Bessel3DTransition

end ProbabilityTheory

namespace TauCeti.Probability

section Bessel3DTransition

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- **Exact marginal law of the 3D Bessel process**: for `IsPreBrownianVector W P`, `t > 0`, and
`x ≥ 0`, `bessel3D x W t` has Lebesgue density `bessel3DTransitionDensity (t : ℝ) x`. -/
theorem IsPreBrownianVector.hasLaw_bessel3D (hW : IsPreBrownianVector W P)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) :
    HasLaw (bessel3D x W t)
      (volume.withDensity fun y ↦ ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y)) P := by
  have := hW.isProbabilityMeasure
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  rcases hx.eq_or_lt with rfl | hxpos
  · have hchi := hW.hasLaw_besselProcess_zero ht
    rw [bessel3D_zero]
    refine ⟨hchi.aemeasurable, ?_⟩
    rw [hchi.map_eq, Fintype.card_fin, Nat.cast_ofNat, chiMeasure_eq_withDensity (by norm_num)]
    exact withDensity_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [chiPDF_eq_ofReal, bessel3DTransitionDensity_zero_eq_chiPDFReal htR y])
  · let U : Ω → ℝ := fun ω ↦ x + W 0 t ω
    let V : Ω → ℝ := fun ω ↦ W 1 t ω ^ 2 + W 2 t ω ^ 2
    have hU_ae : AEMeasurable U P := ((hW.isPreBrownianReal 0).aemeasurable t).const_add x
    have hV_ae : AEMeasurable V P :=
      (((hW.isPreBrownianReal 1).aemeasurable t).pow_const 2).add
        (((hW.isPreBrownianReal 2).aemeasurable t).pow_const 2)
    have hR_eq : bessel3D x W t = fun ω ↦ √(U ω ^ 2 + V ω) := by
      ext ω
      simp only [bessel3D_apply, besselProcess_apply, squaredBesselProcess_apply,
        Fin.sum_univ_three, bessel3DOrigin_apply, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, zero_add, U, V]
      ring_nf
    have hR_ae : AEMeasurable (bessel3D x W t) P := by
      rw [hR_eq]
      exact Real.continuous_sqrt.measurable.comp_aemeasurable ((hU_ae.pow_const 2).add hV_ae)
    have hU_law : HasLaw U (gaussianReal x t) P := by
      simpa [U, zero_add] using gaussianReal_const_add ((hW.isPreBrownianReal 0).hasLaw_eval t) x
    have hV_law : HasLaw V (expMeasure (1 / (2 * (t : ℝ)))) P := by
      have hind12 : ProbabilityTheory.iIndepFun (fun (i : Fin 2) ω ↦ W i.succ t ω / √(t : ℝ)) P :=
        ((hW.iIndepFun_eval t).precomp (Fin.succ_injective _)).comp
          (fun _ y ↦ y / √(t : ℝ)) (fun _ ↦ by fun_prop)
      have hlaw12 : ∀ i : Fin 2, HasLaw (fun ω ↦ W i.succ t ω / √(t : ℝ)) (gaussianReal 0 1) P :=
        fun i ↦ by
          have hd := gaussianReal_div_const ((hW.isPreBrownianReal i.succ).hasLaw_eval t) √(t : ℝ)
          have hvar : t / NNReal.mk (√(t : ℝ) ^ 2) (sq_nonneg _) = 1 := by
            ext; simp [Real.sq_sqrt t.coe_nonneg, div_self htR.ne']
          rwa [zero_div, hvar] at hd
      have hchi2 : HasLaw (fun ω ↦ V ω / (t : ℝ)) (chiSquaredMeasure 2) P := by
        have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hind12 hlaw12
        rw [Fintype.card_fin, Nat.cast_ofNat] at hsum
        refine hsum.congr (Eventually.of_forall fun ω ↦ ?_)
        simp only [Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, div_pow,
          Real.sq_sqrt t.coe_nonneg, V]; ring
      rw [chiSquaredMeasure_two] at hchi2
      have hmul : HasLaw (fun ω ↦ (t : ℝ) * (V ω / (t : ℝ)))
          ((expMeasure (1 / 2)).map ((t : ℝ) * ·)) P :=
        ⟨(measurable_const_mul (t : ℝ)).comp_aemeasurable hchi2.aemeasurable, by
          rw [← hchi2.map_eq, AEMeasurable.map_map_of_aemeasurable
            (measurable_const_mul (t : ℝ)).aemeasurable hchi2.aemeasurable]; rfl⟩
      rw [expMeasure_map_const_mul htR,
        show (1 / 2 : ℝ) / (t : ℝ) = 1 / (2 * (t : ℝ)) by ring] at hmul
      exact hmul.congr (Eventually.of_forall fun ω ↦ (mul_div_cancel₀ (V ω) htR.ne').symm)
    have hind_UV : IndepFun U V P := by
      have hpair := (hW.iIndepFun_eval t).indepFun_finset₀
        ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) (by decide)
        (fun i ↦ (hW.isPreBrownianReal i).aemeasurable t)
      have hU_eq : U = (fun g : ({0} : Finset (Fin 3)) → ℝ ↦ x + g ⟨0, by simp⟩) ∘
          (fun ω (i : ({0} : Finset (Fin 3))) ↦ W i.val t ω) := rfl
      have hV_eq : V = (fun g : ({1, 2} : Finset (Fin 3)) → ℝ ↦
          g ⟨1, by simp⟩ ^ 2 + g ⟨2, by simp⟩ ^ 2) ∘
          (fun ω (i : ({1, 2} : Finset (Fin 3))) ↦ W i.val t ω) := rfl
      rw [hU_eq, hV_eq]
      exact hpair.comp (measurable_const.add (measurable_pi_apply _))
        (((measurable_pi_apply _).pow_const 2).add ((measurable_pi_apply _).pow_const 2))
    refine ⟨hR_ae, Measure.ext fun S hS ↦ ?_⟩
    rw [Measure.map_apply_of_aemeasurable hR_ae hS, withDensity_apply _ hS,
      ← lintegral_indicator_one₀ (hR_ae.nullMeasurable hS)]
    have h2 : ∫⁻ ω, (bessel3D x W t ⁻¹' S).indicator 1 ω ∂P =
        ∫⁻ p : ℝ × ℝ, S.indicator 1 (√(p.1 ^ 2 + p.2)) ∂(P.map (fun ω ↦ (U ω, V ω))) := by
      have hmS : Measurable (fun p : ℝ × ℝ ↦ S.indicator (1 : ℝ → ℝ≥0∞) (√(p.1 ^ 2 + p.2))) :=
        (measurable_one.indicator hS).comp (Real.continuous_sqrt.measurable.comp
          ((measurable_fst.pow_const 2).add measurable_snd))
      rw [lintegral_map' hmS.aemeasurable (hU_ae.prodMk hV_ae)]
      refine lintegral_congr fun ω ↦ ?_; rw [hR_eq]; rfl
    rw [h2, hind_UV.map_prod_eq_prod_map_map hU_ae hV_ae, hU_law.map_eq, hV_law.map_eq]
    have hstep := lintegral_gaussian_prod_exp_sqrt htR hxpos (measurable_one.indicator hS)
    rw [Real.toNNReal_coe] at hstep
    rw [hstep, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hS]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : 0 < y
    · by_cases hyS : y ∈ S <;> simp [hy, hyS]
    · by_cases hyS : y ∈ S <;>
        simp [hy, hyS, bessel3DTransitionDensity_of_nonpos_right (t : ℝ) x (not_lt.mp hy)]

/-- At `t > 0` and `x ≥ 0`, `bessel3D x W t` is strictly positive `P`-almost surely. -/
theorem IsPreBrownianVector.ae_pos_bessel3D (hW : IsPreBrownianVector W P)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) :
    ∀ᵐ ω ∂P, 0 < bessel3D x W t ω := by
  refine ((hW.hasLaw_bessel3D hx ht).ae_iff measurableSet_Ioi.mem).mpr ?_
  rw [ae_iff]
  change (volume.withDensity fun y ↦ ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y))
    (Ioi (0 : ℝ))ᶜ = 0
  rw [withDensity_apply _ measurableSet_Ioi.compl]
  exact setLIntegral_eq_zero measurableSet_Ioi.compl fun y hy ↦ by
    simp [bessel3DTransitionDensity_of_nonpos_right (t : ℝ) x (not_lt.mp hy)]

end Bessel3DTransition

end TauCeti.Probability

namespace ProbabilityTheory

section Bessel3DTransitionGrid

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- **Unit mass normalization** of `bessel3DTransitionDensity`: for `t > 0` and `x ≥ 0`,
`∫⁻ y in Ioi 0, ENNReal.ofReal (bessel3DTransitionDensity t x y) = 1`. -/
theorem setLIntegral_Ioi_bessel3DTransitionDensity {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (bessel3DTransitionDensity t x y) = 1 := by
  have hlaw := (isPreBrownianVector_piGluedWienerProcess (Fin 3)).hasLaw_bessel3D hx
    (Real.toNNReal_pos.mpr ht)
  have h1 : (volume.withDensity fun y ↦
      ENNReal.ofReal (bessel3DTransitionDensity (t.toNNReal : ℝ) x y)) univ = 1 := by
    rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ]
  rw [Real.coe_toNNReal t ht.le, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1
  rw [← lintegral_indicator measurableSet_Ioi, ← h1]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : 0 < y
  · simp [hy]
  · simp [hy, bessel3DTransitionDensity_of_nonpos_right t x (not_lt.mp hy)]

/-- Auxiliary pushforward law of a 3D independent pre-Brownian vector at time `v`. -/
private lemma map_toLp_preBrownianVector {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {W' : Fin 3 → ℝ≥0 → Ω' → ℝ} (hW' : IsPreBrownianVector W' P') (v : ℝ≥0) :
    P'.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W' i v ω)) =
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 v).map (WithLp.toLp 2) := by
  have := hW'.isProbabilityMeasure
  have hcoord : ∀ i : Fin 3, AEMeasurable (fun ω ↦ W' i v ω) P' :=
    fun i ↦ (hW'.isPreBrownianReal i).aemeasurable v
  have hpi : P'.map (fun ω i ↦ W' i v ω) = Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 v := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hcoord).mp (hW'.iIndepFun_eval v)]
    congr 1; funext i; exact ((hW'.isPreBrownianReal i).hasLaw_eval v).map_eq
  rw [← hpi, AEMeasurable.map_map_of_aemeasurable
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.aemeasurable
    (aemeasurable_pi_iff.mpr hcoord)]
  rfl

/-- Orthogonal invariance of a 3D centered Gaussian vector of variance `v`. -/
private lemma map_linearIsometryEquiv_gaussian3D (v : ℝ≥0)
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    let μ3 : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 v).map (WithLp.toLp 2)
    μ3.map U = μ3 := by
  intro μ3
  have hμ3 : μ3 = (stdGaussian (EuclideanSpace ℝ (Fin 3))).map (fun x ↦ √(v : ℝ) • x) := by
    dsimp only [μ3]
    rw [pi_gaussianReal_zero_eq_map_smul v,
      Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable
        (measurable_const_smul _),
      ← map_pi_eq_stdGaussian,
      Measure.map_map (measurable_const_smul _)
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable]
    rfl
  rw [hμ3, map_linearIsometryEquiv_map_smul_stdGaussian]

/-- Single-step radial transition integral in `ℝ^3`. -/
private lemma lintegral_norm_add_gaussian3D (v : EuclideanSpace ℝ (Fin 3)) {Δ : ℝ≥0} (hΔ : 0 < Δ)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    let μ3 : Measure (EuclideanSpace ℝ (Fin 3)) :=
      (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 Δ).map (WithLp.toLp 2)
    ∫⁻ z, g ‖v + z‖ ∂μ3 =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (bessel3DTransitionDensity (Δ : ℝ) ‖v‖ y) * g y := by
  intro μ3
  let w : EuclideanSpace ℝ (Fin 3) := bessel3DOrigin ‖v‖
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Submodule.reflection (ℝ ∙ (v - w))ᗮ
  have hUv : U v = w :=
    Submodule.reflection_sub (by rw [norm_bessel3DOrigin, abs_of_nonneg (norm_nonneg v)])
  have hmeas_gnorm : Measurable (fun z : EuclideanSpace ℝ (Fin 3) ↦ g ‖w + z‖) :=
    hg.comp (continuous_norm.comp (continuous_const.add continuous_id)).measurable
  have hstep1 : ∫⁻ z, g ‖v + z‖ ∂μ3 = ∫⁻ z, g ‖w + z‖ ∂μ3 := by
    calc ∫⁻ z, g ‖v + z‖ ∂μ3
        = ∫⁻ z, g ‖w + U z‖ ∂μ3 := lintegral_congr fun z ↦ by rw [← U.norm_map, map_add, hUv]
      _ = ∫⁻ z, g ‖w + z‖ ∂(μ3.map U) :=
            (lintegral_map hmeas_gnorm U.continuous.measurable).symm
      _ = ∫⁻ z, g ‖w + z‖ ∂μ3 := by rw [map_linearIsometryEquiv_gaussian3D Δ U]
  let W₀ := piGluedWienerProcess (Fin 3); let P₀ := piGluedWienerMeasure (Fin 3)
  have hW₀ := isPreBrownianVector_piGluedWienerProcess (Fin 3)
  have hlaw_vec : P₀.map (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i Δ ω)) = μ3 :=
    map_toLp_preBrownianVector hW₀ Δ
  have hmeas_vec : AEMeasurable (fun ω ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i Δ ω)) P₀ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hW₀.isPreBrownianReal i).aemeasurable Δ)
  have hlaw_R := hW₀.hasLaw_bessel3D (norm_nonneg v) hΔ
  rw [hstep1, ← hlaw_vec, lintegral_map' hmeas_gnorm.aemeasurable hmeas_vec]
  simp_rw [show ∀ ω, ‖w + WithLp.toLp 2 (fun i : Fin 3 ↦ W₀ i Δ ω)‖ = bessel3D ‖v‖ W₀ Δ ω from
    fun ω ↦ by rw [bessel3D_apply, ← norm_euclideanDisplacedProcess]; congr 1]
  have hdens_meas : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (bessel3DTransitionDensity (Δ : ℝ) ‖v‖ y)) :=
    ENNReal.measurable_ofReal.comp (measurable_bessel3DTransitionDensity_right _ _)
  rw [← lintegral_map' hg.aemeasurable hlaw_R.aemeasurable, hlaw_R.map_eq,
    lintegral_withDensity_eq_lintegral_mul _ hdens_meas hg, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : 0 < y
  · simp [hy]
  · simp [hy, bessel3DTransitionDensity_of_nonpos_right (Δ : ℝ) ‖v‖ (not_lt.mp hy)]

/-- Iterated Markov transition integral against a nonnegative transition density `K`. -/
def iteratedKernelLIntegral (K : ℝ → ℝ → ℝ → ℝ) :
    ∀ {m : ℕ}, (Fin (m + 1) → ℝ≥0) → ℝ → ((Fin m → ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, f => f Fin.elim0
  | _ + 1, t, x, f =>
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (K ((t 1 : ℝ) - (t 0 : ℝ)) x y) *
        iteratedKernelLIntegral K (fun j ↦ t j.succ) y (fun z ↦ f (Fin.cons y z))

/-- Definitional unfolding of `iteratedKernelLIntegral` for `m = 0`. -/
@[simp, grind =]
theorem iteratedKernelLIntegral_zero (K : ℝ → ℝ → ℝ → ℝ) (t : Fin 1 → ℝ≥0) (x : ℝ)
    (f : (Fin 0 → ℝ) → ℝ≥0∞) :
    iteratedKernelLIntegral K t x f = f Fin.elim0 := rfl

/-- Definitional unfolding of `iteratedKernelLIntegral` for `m + 1`. -/
@[simp, grind =]
theorem iteratedKernelLIntegral_succ (K : ℝ → ℝ → ℝ → ℝ) {m : ℕ} (t : Fin (m + 2) → ℝ≥0) (x : ℝ)
    (f : (Fin (m + 1) → ℝ) → ℝ≥0∞) :
    iteratedKernelLIntegral K t x f =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (K ((t 1 : ℝ) - (t 0 : ℝ)) x y) *
        iteratedKernelLIntegral K (fun j ↦ t j.succ) y (fun z ↦ f (Fin.cons y z)) := rfl

/-- Joint measurability of `(a, x) ↦ iteratedKernelLIntegral K t x (g a)`. -/
lemma measurable_iteratedKernelLIntegral_param {α : Type*} [MeasurableSpace α]
    {K : ℝ → ℝ → ℝ → ℝ} (hK : ∀ s, Measurable (Function.uncurry (K s))) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ≥0) {g : α → (Fin m → ℝ) → ℝ≥0∞},
      Measurable (Function.uncurry g) →
      Measurable (fun p : α × ℝ ↦ iteratedKernelLIntegral K t p.2 (g p.1))
  | 0, _, _, hg => hg.comp (measurable_fst.prodMk measurable_const)
  | _ + 1, t, g, hg => by
      simp only [iteratedKernelLIntegral_succ]
      have h1 : Measurable (fun q : (α × ℝ) × ℝ ↦
          ENNReal.ofReal (K ((t 1 : ℝ) - (t 0 : ℝ)) q.1.2 q.2)) :=
        ENNReal.measurable_ofReal.comp ((hK _).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hg' : Measurable (Function.uncurry fun (ab : α × ℝ) z ↦ g ab.1 (Fin.cons ab.2 z)) :=
        hg.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun j ↦
          Fin.cases (measurable_snd.comp measurable_fst)
            (fun i ↦ (measurable_pi_apply i).comp measurable_snd) j))
      exact (h1.mul ((measurable_iteratedKernelLIntegral_param hK (fun j ↦ t j.succ) hg').comp
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          measurable_snd))).lintegral_prod_right'

/-- Recursive radius sequence from a starting vector `v ∈ ℝ^3` and step increments `δ`. -/
private def partialRadius :
    ∀ {k : ℕ}, EuclideanSpace ℝ (Fin 3) → (Fin k → EuclideanSpace ℝ (Fin 3)) → Fin k → ℝ
  | 0, _, _ => Fin.elim0
  | _ + 1, v, δ => Fin.cons ‖v + δ 0‖ (partialRadius (v + δ 0) (fun j ↦ δ j.succ))

private lemma measurable_partialRadius :
    ∀ {k : ℕ}, Measurable (Function.uncurry (@partialRadius k))
  | 0 => measurable_pi_iff.mpr fun j ↦ j.elim0
  | k + 1 => measurable_pi_iff.mpr fun j ↦ Fin.cases
      (continuous_norm.measurable.comp
        (measurable_fst.add ((measurable_pi_apply 0).comp measurable_snd)))
      (fun j' ↦ ((measurable_pi_apply j').comp (measurable_partialRadius (k := k))).comp
        ((measurable_fst.add ((measurable_pi_apply 0).comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr fun i : Fin k ↦
            (measurable_pi_apply i.succ).comp measurable_snd))) j

/-- Inductive Markov lintegral for `partialRadius` under independent 3D Gaussian increments. -/
private lemma lintegral_partialRadius_pi_gaussian3D :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ≥0), StrictMono t →
      ∀ (v : EuclideanSpace ℝ (Fin 3)) {f : (Fin m → ℝ) → ℝ≥0∞}, Measurable f →
        ∫⁻ δ, f (partialRadius v δ)
          ∂(Measure.pi fun j : Fin m ↦
            (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (t j.succ - t j.castSucc)).map
              (WithLp.toLp 2)) =
          iteratedKernelLIntegral bessel3DTransitionDensity t ‖v‖ f
  | 0, _, _, v, f, _ => by
      simp only [iteratedKernelLIntegral_zero]
      simp_rw [show ∀ δ : Fin 0 → EuclideanSpace ℝ (Fin 3), f (partialRadius v δ) = f Fin.elim0 from
        fun _ ↦ rfl, lintegral_const, measure_univ, mul_one]
  | m + 1, t, ht, v, f, hf => by
      let μ3 : Fin (m + 1) → Measure (EuclideanSpace ℝ (Fin 3)) := fun j ↦
        (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (t j.succ - t j.castSucc)).map (WithLp.toLp 2)
      let _ (j : Fin (m + 1)) : IsProbabilityMeasure (μ3 j) :=
        (Measure.isProbabilityMeasure_map_iff (μ := Measure.pi fun _ : Fin 3 ↦
          gaussianReal 0 (t j.succ - t j.castSucc))
          (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.aemeasurable).mpr inferInstance
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 3)) 0
      have hmeas_prod : Measurable (fun p : EuclideanSpace ℝ (Fin 3) ×
          (Fin m → EuclideanSpace ℝ (Fin 3)) ↦
          f (Fin.cons ‖v + p.1‖ (partialRadius (v + p.1) p.2))) :=
        hf.comp (measurable_pi_iff.mpr fun j ↦ Fin.cases
          (continuous_norm.measurable.comp (measurable_const.add measurable_fst))
          (fun i ↦ (measurable_pi_apply i).comp (measurable_partialRadius.comp
            ((measurable_const.add measurable_fst).prodMk measurable_snd))) j)
      change ∫⁻ δ, f (Fin.cons ‖v + (e δ).1‖ (partialRadius (v + (e δ).1) (e δ).2))
          ∂(Measure.pi μ3) = _
      rw [(measurePreserving_piFinSuccAbove μ3 0).lintegral_comp hmeas_prod,
        lintegral_prod _ hmeas_prod.aemeasurable]
      have ht_tail : StrictMono (fun j : Fin (m + 1) ↦ t j.succ) :=
        fun a b hab ↦ ht (Fin.succ_lt_succ_iff.mpr hab)
      have hinner (z : EuclideanSpace ℝ (Fin 3)) :
          ∫⁻ δ', f (Fin.cons ‖v + z‖ (partialRadius (v + z) δ'))
            ∂(Measure.pi fun j : Fin m ↦ μ3 (Fin.succAbove 0 j)) =
          iteratedKernelLIntegral bessel3DTransitionDensity (fun j ↦ t j.succ) ‖v + z‖
            (fun y ↦ f (Fin.cons ‖v + z‖ y)) := by
        simp only [Fin.succAbove_zero]
        exact lintegral_partialRadius_pi_gaussian3D (fun j ↦ t j.succ) ht_tail (v + z)
          (hf.comp (measurable_pi_iff.mpr fun j ↦
            Fin.cases measurable_const (fun i ↦ measurable_pi_apply i) j))
      simp_rw [hinner]
      let g : ℝ → ℝ≥0∞ := fun y ↦ iteratedKernelLIntegral bessel3DTransitionDensity
        (fun j ↦ t j.succ) y (fun ys ↦ f (Fin.cons y ys))
      have hg : Measurable g :=
        (measurable_iteratedKernelLIntegral_param (K := bessel3DTransitionDensity)
          measurable_uncurry_bessel3DTransitionDensity (fun j ↦ t j.succ)
          (g := fun (y : ℝ) (ys : Fin m → ℝ) ↦ f (Fin.cons y ys))
          (hf.comp (measurable_pi_iff.mpr fun j ↦
            Fin.cases measurable_fst (fun i ↦ (measurable_pi_apply i).comp measurable_snd) j))).comp
          (measurable_id.prodMk measurable_id)
      have h01 : (0 : Fin (m + 1)).castSucc < (0 : Fin (m + 1)).succ := Fin.castSucc_lt_succ
      have hdiff_eq : ((t (0 : Fin (m + 1)).succ - t (0 : Fin (m + 1)).castSucc : ℝ≥0) : ℝ) =
          (t 1 : ℝ) - (t 0 : ℝ) := by
        simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]; exact NNReal.coe_sub (ht h01).le
      have hstep := lintegral_norm_add_gaussian3D v (tsub_pos_of_lt (ht h01)) hg
      simpa only [iteratedKernelLIntegral_succ, g, hdiff_eq] using hstep

/-- Telescoping vector identity expressing `v + W (s j.succ) - W (s 0)` via `partialRadius`. -/
private lemma partialRadius_increments {k : ℕ} (v : EuclideanSpace ℝ (Fin 3))
    (s : Fin (k + 1) → ℝ≥0) (W : Fin 3 → ℝ≥0 → Ω → ℝ) (ω : Ω) :
    (fun j : Fin k ↦ ‖v + WithLp.toLp 2 (fun i : Fin 3 ↦ W i (s j.succ) ω - W i (s 0) ω)‖) =
      partialRadius v (fun j : Fin k ↦
        WithLp.toLp 2 (fun i : Fin 3 ↦ W i (s j.succ) ω - W i (s j.castSucc) ω)) := by
  induction k generalizing v with
  | zero => ext j; exact j.elim0
  | succ k ih =>
    ext j; refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp only [partialRadius, Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    · simp only [partialRadius, Fin.cons_succ]
      have hih := congrFun (ih (v + WithLp.toLp 2 (fun i : Fin 3 ↦ W i (s 1) ω - W i (s 0) ω))
        (fun l ↦ s l.succ)) j'
      have htail : (fun l : Fin k ↦
          WithLp.toLp 2 (fun i : Fin 3 ↦ W i (s l.succ.succ) ω - W i (s l.succ.castSucc) ω)) =
          (fun l : Fin k ↦
          WithLp.toLp 2 (fun i : Fin 3 ↦ W i (s l.succ.succ) ω - W i (s l.castSucc.succ) ω)) := by
        ext l i; rw [Fin.castSucc_succ]
      rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, htail, ← hih]
      congr 1; ext i; simp only [PiLp.add_apply, Fin.succ_zero_eq_one]; ring

end Bessel3DTransitionGrid

end ProbabilityTheory

namespace TauCeti.Probability

section Bessel3DTransitionGrid

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- **Finite-dimensional Markov transition law of the 3D Bessel process**: for any independent 3D
pre-Brownian motion `W`, starting radius `x ≥ 0`, strictly increasing grid
`0 = t 0 < t 1 < ... < t m`, and measurable `f : (Fin m → ℝ) → ℝ≥0∞`,
`∫⁻ ω, f (fun j ↦ bessel3D x W (t j.succ) ω) ∂P =
  iteratedKernelLIntegral bessel3DTransitionDensity t x f`. -/
theorem IsPreBrownianVector.lintegral_bessel3D_grid (hW : IsPreBrownianVector W P)
    {x : ℝ} (hx : 0 ≤ x) {m : ℕ} {t : Fin (m + 1) → ℝ≥0} (ht0 : t 0 = 0) (ht : StrictMono t)
    {f : (Fin m → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (fun j : Fin m ↦ bessel3D x W (t j.succ) ω) ∂P =
      iteratedKernelLIntegral bessel3DTransitionDensity t x f := by
  have := hW.isProbabilityMeasure
  let μ3 : Fin m → Measure (EuclideanSpace ℝ (Fin 3)) := fun j ↦
    (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 (t j.succ - t j.castSucc)).map (WithLp.toLp 2)
  let Δvec : Ω → Fin m → EuclideanSpace ℝ (Fin 3) := fun ω j ↦
    WithLp.toLp 2 (fun i : Fin 3 ↦ W i (t j.succ) ω - W i (t j.castSucc) ω)
  have hΔ_ae : AEMeasurable Δvec P := aemeasurable_pi_iff.mpr fun j ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦
        ((hW.isPreBrownianReal i).aemeasurable (t j.succ)).sub
          ((hW.isPreBrownianReal i).aemeasurable (t j.castSucc)))
  have hΔ_law : P.map Δvec = Measure.pi μ3 := by
    have hind_j : ProbabilityTheory.iIndepFun (fun (j : Fin m) ω ↦ Δvec ω j) P := by
      have hgauss : IsGaussianProcess
          (fun (p : (_ : Fin m) × Fin 3) ω ↦ W p.2 (t p.1.succ) ω - W p.2 (t p.1.castSucc) ω) P :=
        hW.isGaussianProcess.of_isGaussianProcess fun p ↦ by
          classical
          exact ⟨{(p.2, t p.1.succ), (p.2, t p.1.castSucc)},
            { toFun y := y ⟨(p.2, t p.1.succ), by simp⟩ - y ⟨(p.2, t p.1.castSucc), by simp⟩
              map_add' _ _ := by simp; abel
              map_smul' _ _ := by simp; ring }, fun _ ↦ by simp⟩
      refine (hgauss.iIndepFun_of_covariance_eq_zero
        (fun j i ↦
          ((hW.isPreBrownianReal i).aemeasurable _).sub ((hW.isPreBrownianReal i).aemeasurable _))
        fun j₁ j₂ hj i₁ i₂ ↦ ?_).comp (fun _ ↦ WithLp.toLp 2)
        (fun _ ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable)
      have hmem (i : Fin 3) (j : Fin m) := ((hW.isPreBrownianReal i).hasLaw_sub_of_le
        (ht.monotone (Fin.castSucc_le_succ j))).memLp (memLp_id_gaussianReal' 2 (by simp))
      by_cases hi : i₁ = i₂
      · subst hi
        exact (((hW.isPreBrownianReal i₁).hasIndepIncrements m t ht.monotone).indepFun
          hj).covariance_eq_zero (hmem i₁ j₁) (hmem i₁ j₂)
      · exact ((hW.iIndepFun.indepFun hi).comp
          ((measurable_pi_apply (t j₁.succ)).sub (measurable_pi_apply (t j₁.castSucc)))
          ((measurable_pi_apply (t j₂.succ)).sub
            (measurable_pi_apply (t j₂.castSucc)))).covariance_eq_zero (hmem i₁ j₁) (hmem i₂ j₂)
    have hlaw_j : ∀ j : Fin m, P.map (fun ω ↦ Δvec ω j) = μ3 j := fun j ↦ by
      have hpi_j := hW.hasLaw_sub_pi (ht.monotone (Fin.castSucc_le_succ j))
      dsimp only [μ3, Δvec]
      rw [← hpi_j.map_eq, AEMeasurable.map_map_of_aemeasurable
        (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.aemeasurable
        hpi_j.aemeasurable]; rfl
    have hmap : P.map (fun ω j ↦ Δvec ω j) = Measure.pi fun j ↦ P.map (fun ω ↦ Δvec ω j) :=
      (iIndepFun_iff_map_fun_eq_pi_map fun j ↦
        (measurable_pi_apply j).comp_aemeasurable hΔ_ae).mp hind_j
    change P.map (fun ω j ↦ Δvec ω j) = Measure.pi μ3
    rw [hmap]; congr 1; funext j; exact hlaw_j j
  have hcongr : (fun ω ↦ f (fun j : Fin m ↦ bessel3D x W (t j.succ) ω)) =ᵐ[P]
      fun ω ↦ f (partialRadius (bessel3DOrigin x) (Δvec ω)) := by
    have h0 : ∀ᵐ ω ∂P, ∀ i : Fin 3, W i (t 0) ω = 0 := by
      rw [ht0]; exact ae_all_iff.mpr fun i ↦ (hW.isPreBrownianReal i).eval_zero_ae_eq_zero
    filter_upwards [h0] with ω hω
    congr 1; rw [← partialRadius_increments (bessel3DOrigin x) t W ω]
    ext j; rw [bessel3D_apply, ← norm_euclideanDisplacedProcess]
    congr 1; ext i; simp [euclideanDisplacedProcess_apply, hω i]
  have hmeas_pr : Measurable (fun δ : Fin m → EuclideanSpace ℝ (Fin 3) ↦
      f (partialRadius (bessel3DOrigin x) δ)) :=
    hf.comp (measurable_partialRadius.comp (measurable_const.prodMk measurable_id))
  rw [lintegral_congr_ae hcongr, ← lintegral_map' hmeas_pr.aemeasurable hΔ_ae,
    hΔ_law, lintegral_partialRadius_pi_gaussian3D t ht (bessel3DOrigin x) hf,
    norm_bessel3DOrigin, abs_of_nonneg hx]

end Bessel3DTransitionGrid

/-! ### 3. Uniform Inverse Moments, Exponential Moments, and $L^{3/2}$ Convergence Bounds -/

section UniformMomentBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- Uniform lintegral bound for inverse powers `(bessel3D x W t) ^ (-q)` (`0 ≤ q < 3`, `x ≥ 0`). -/
private lemma lintegral_bessel3D_rpow_neg_le (hW : IsPreBrownianVector W P)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 3) :
    ∫⁻ ω, ENNReal.ofReal ((bessel3D x W t ω) ^ (-q)) ∂P ≤
      ENNReal.ofReal (2 / ((t : ℝ) * √(2 * π * (t : ℝ)) * (3 - q)) + 1) := by
  have htR : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hlaw := hW.hasLaw_bessel3D hx ht
  have hmeas_rpow : Measurable (fun y : ℝ ↦ ENNReal.ofReal (y ^ (-q))) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-q))
  have hmeas_dens : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y)) :=
    ENNReal.measurable_ofReal.comp (measurable_bessel3DTransitionDensity_right _ _)
  rw [← lintegral_map' hmeas_rpow.aemeasurable hlaw.aemeasurable, hlaw.map_eq,
    lintegral_withDensity_eq_lintegral_mul _ hmeas_dens hmeas_rpow]
  simp only [Pi.mul_apply]
  have hIoi : ∫⁻ y, ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y) *
        ENNReal.ofReal (y ^ (-q)) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y) *
        ENNReal.ofReal (y ^ (-q)) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : 0 < y
    · simp [hy]
    · simp [hy, bessel3DTransitionDensity_of_nonpos_right (t : ℝ) x (not_lt.mp hy)]
  rw [hIoi, show Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) by
    ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ (le_or_gt y 1).imp (fun h1 ↦ ⟨h, h1⟩) id,
      fun h ↦ h.elim And.left (lt_trans zero_lt_one)⟩,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  set C₀ : ℝ := 2 / ((t : ℝ) * √(2 * π * (t : ℝ)))
  have hC₀ : 0 ≤ C₀ := by positivity
  have hpart1 : ∫⁻ y in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y) * ENNReal.ofReal (y ^ (-q)) ≤
      ENNReal.ofReal (C₀ / (3 - q)) := by
    have hle : ∫⁻ y in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y) * ENNReal.ofReal (y ^ (-q)) ≤
        ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal C₀ * ENNReal.ofReal (y ^ (2 - q)) := by
      refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun y hy ↦ ?_)
      have hy0 : 0 < y := hy.1
      rw [← ENNReal.ofReal_mul (bessel3DTransitionDensity_nonneg _ _ _), ← ENNReal.ofReal_mul hC₀]
      refine ENNReal.ofReal_le_ofReal ?_
      calc bessel3DTransitionDensity (t : ℝ) x y * y ^ (-q)
          ≤ (C₀ * y ^ 2) * y ^ (-q) :=
            mul_le_mul_of_nonneg_right (bessel3DTransitionDensity_le htR hx hy0.le)
              (rpow_nonneg hy0.le _)
        _ = C₀ * y ^ (2 - q) := by
            rw [mul_assoc, ← rpow_natCast y 2, ← rpow_add hy0, Nat.cast_ofNat, ← sub_eq_add_neg]
    have hint_rpow : IntegrableOn (fun y : ℝ ↦ y ^ (2 - q)) (Ioc (0 : ℝ) 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 - q)).1
    have hval : ∫ y in Ioc (0 : ℝ) 1, y ^ (2 - q) = 1 / (3 - q) := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 - q)),
        show (2 - q + 1 : ℝ) = 3 - q by ring, one_rpow,
        zero_rpow (by linarith : (3 - q : ℝ) ≠ 0), sub_zero]
    refine hle.trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint_rpow
        ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ rpow_nonneg hy.1.le _),
      hval, ← ENNReal.ofReal_mul hC₀, mul_one_div]
  have hpart2 : ∫⁻ y in Ioi (1 : ℝ),
      ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y) * ENNReal.ofReal (y ^ (-q)) ≤ 1 := by
    calc ∫⁻ y in Ioi (1 : ℝ),
          ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y) * ENNReal.ofReal (y ^ (-q))
        ≤ ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall fun y hy ↦ ?_)
          have hpow : ENNReal.ofReal (y ^ (-q)) ≤ 1 := by
            simpa using ENNReal.ofReal_le_ofReal
              (Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hy) (neg_nonpos.mpr hq0))
          exact (mul_le_mul_right hpow _).trans_eq (mul_one _)
      _ ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (bessel3DTransitionDensity (t : ℝ) x y) :=
          lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
      _ = 1 := setLIntegral_Ioi_bessel3DTransitionDensity htR hx
  calc _ ≤ ENNReal.ofReal (C₀ / (3 - q)) + 1 := add_le_add hpart1 hpart2
    _ = ENNReal.ofReal (2 / ((t : ℝ) * √(2 * π * (t : ℝ)) * (3 - q)) + 1) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (div_nonneg hC₀ (by linarith)) zero_le_one]
        congr 1; dsimp only [C₀]; rw [div_div]

/-- **Integrability of inverse moments of `bessel3D x W t`**: for `0 ≤ x`, `0 < t`, and
`0 ≤ q < 3`, `(bessel3D x W t) ^ (-q)` is `P`-integrable. -/
theorem IsPreBrownianVector.integrable_bessel3D_rpow_neg (hW : IsPreBrownianVector W P)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 3) :
    Integrable (fun ω ↦ (bessel3D x W t ω) ^ (-q)) P := by
  refine ⟨((measurable_id.pow_const (-q)).comp_aemeasurable
    (hW.hasLaw_bessel3D hx ht).aemeasurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ ω, ‖(bessel3D x W t ω) ^ (-q)‖ₑ ∂P) =
      ∫⁻ ω, ENNReal.ofReal ((bessel3D x W t ω) ^ (-q)) ∂P from
    lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (rpow_nonneg (bessel3D_nonneg x W t ω) _)]
  exact lt_of_le_of_lt (lintegral_bessel3D_rpow_neg_le hW hx ht hq0 hq3) ENNReal.ofReal_lt_top

/-- **Explicit uniform inverse-moment bound for `bessel3D x W t`**: for all `0 ≤ x`, `0 < t`, and
`0 ≤ q < 3`,
`∫ ω, (bessel3D x W t ω) ^ (-q) ∂P ≤ 2 / ((t : ℝ) * √(2 * π * (t : ℝ)) * (3 - q)) + 1`. -/
theorem IsPreBrownianVector.integral_bessel3D_rpow_neg_le (hW : IsPreBrownianVector W P)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) {q : ℝ} (hq0 : 0 ≤ q) (hq3 : q < 3) :
    ∫ ω, (bessel3D x W t ω) ^ (-q) ∂P ≤
      2 / ((t : ℝ) * √(2 * π * (t : ℝ)) * (3 - q)) + 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ rpow_nonneg (bessel3D_nonneg x W t ω) _)
    (hW.integrable_bessel3D_rpow_neg hx ht hq0 hq3).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (lintegral_bessel3D_rpow_neg_le hW hx ht hq0 hq3)

/-- **Exponential-moment integrability of `bessel3D x W t`**: for all `c, x : ℝ` and `0 < t`,
`exp (c * bessel3D x W t)` is `P`-integrable. -/
theorem IsPreBrownianVector.integrable_exp_mul_bessel3D (hW : IsPreBrownianVector W P)
    (c x : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun ω ↦ exp (c * bessel3D x W t ω)) P := by
  have h0_law : HasLaw (bessel3D 0 W t) (chiMeasure 3 √(t : ℝ)) P := by
    simpa [bessel3D_zero] using hW.hasLaw_besselProcess_zero ht
  have hdom : Integrable (fun ω ↦ exp (|c| * |x|) * exp (|c| * bessel3D 0 W t ω)) P := by
    have hchi' : Integrable (fun y : ℝ ↦ exp (|c| * y)) (P.map (bessel3D 0 W t)) := by
      rw [h0_law.map_eq]; exact integrable_exp_mul_id_chiMeasure 3 √(t : ℝ) |c|
    exact ((integrable_map_measure hchi'.aestronglyMeasurable h0_law.aemeasurable).mp
      hchi').const_mul _
  have hR_ae : AEMeasurable (bessel3D x W t) P :=
    Real.continuous_sqrt.measurable.comp_aemeasurable
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (((hW.isPreBrownianReal i).aemeasurable t).const_add _).pow_const 2)
  refine hdom.mono'
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).comp_aemeasurable
      hR_ae).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add]
  refine exp_le_exp.mpr ?_
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self c) (bessel3D_nonneg x W t ω)
  have h2 := mul_le_mul_of_nonneg_left (bessel3D_le_add_bessel3D_zero x W t ω) (abs_nonneg c)
  linarith

/-- **Explicit exponential-moment upper bound for `bessel3D x W t`**: for all `c, x : ℝ` and
`0 < t`,
`∫ ω, exp (c * bessel3D x W t ω) ∂P ≤ exp (|c| * |x|) * ∫ y, exp (|c| * y) ∂chiMeasure 3 √t`. -/
theorem IsPreBrownianVector.integral_exp_mul_bessel3D_le (hW : IsPreBrownianVector W P)
    (c x : ℝ) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, exp (c * bessel3D x W t ω) ∂P ≤
      exp (|c| * |x|) * ∫ y, exp (|c| * y) ∂chiMeasure 3 √(t : ℝ) := by
  have h0_law : HasLaw (bessel3D 0 W t) (chiMeasure 3 √(t : ℝ)) P := by
    simpa [bessel3D_zero] using hW.hasLaw_besselProcess_zero ht
  have hle : ∫ ω, exp (c * bessel3D x W t ω) ∂P ≤
      ∫ ω, exp (|c| * |x|) * exp (|c| * bessel3D 0 W t ω) ∂P := by
    refine integral_mono (hW.integrable_exp_mul_bessel3D c x ht)
      ((hW.integrable_exp_mul_bessel3D |c| 0 ht).const_mul _) fun ω ↦ ?_
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self c) (bessel3D_nonneg x W t ω)
    have h2 := mul_le_mul_of_nonneg_left (bessel3D_le_add_bessel3D_zero x W t ω) (abs_nonneg c)
    linarith
  have hchi_int : ∫ ω, exp (|c| * bessel3D 0 W t ω) ∂P =
      ∫ y, exp (|c| * y) ∂chiMeasure 3 √(t : ℝ) := by
    rw [← h0_law.map_eq]
    exact (integral_map h0_law.aemeasurable
      (f := fun y : ℝ ↦ exp (|c| * y))
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).symm
  rwa [integral_const_mul, hchi_int] at hle

/-- Elementary weighted AM-GM bound `a ^ θ * b ^ (1 - θ) ≤ a + b` for `a, b ≥ 0`, `θ ∈ [0, 1]`. -/
private lemma rpow_mul_rpow_le_add {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : a ^ θ * b ^ (1 - θ) ≤ a + b := by
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
  rcases le_total a b with hab | hba
  · rcases hb.eq_or_lt with rfl | hbpos
    · have ha0 : a = 0 := le_antisymm hab ha
      subst ha0; rcases hθ0.eq_or_lt with rfl | hθpos
      · norm_num
      · rw [Real.zero_rpow hθpos.ne', zero_mul]; norm_num
    · calc a ^ θ * b ^ (1 - θ) ≤ b ^ θ * b ^ (1 - θ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hθ0) (rpow_nonneg hb _)
        _ = b := by rw [← Real.rpow_add hbpos, add_sub_cancel, Real.rpow_one]
        _ ≤ a + b := le_add_of_nonneg_left ha
  · rcases ha.eq_or_lt with rfl | hapos
    · have hb0 : b = 0 := le_antisymm hba hb
      subst hb0; rcases h1θ.eq_or_lt with h0 | hpos
      · have : θ = 1 := by linarith
        subst this; norm_num
      · rw [Real.zero_rpow hpos.ne', mul_zero]; norm_num
    · calc a ^ θ * b ^ (1 - θ) ≤ a ^ θ * a ^ (1 - θ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hba h1θ) (rpow_nonneg ha _)
        _ = a := by rw [← Real.rpow_add hapos, add_sub_cancel, Real.rpow_one]
        _ ≤ a + b := le_add_of_nonneg_right hb

/-- Pointwise decoupling inequality for `(exp (c * r) / r) ^ p` (`1 ≤ p < 3`, `r > 0`) into an
inverse power `r ^ (-q)` (`q = (p + 3) / 2 < 3`) plus an exponential term. -/
private lemma exp_div_rpow_le_add {c r p : ℝ} (hr : 0 < r) (hp1 : 1 ≤ p) (hp3 : p < 3) :
    let q : ℝ := (p + 3) / 2
    let β : ℝ := p * q / (q - p)
    (exp (c * r) / r) ^ p ≤ r ^ (-q) + exp (β * |c| * r) := by
  intro q β
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hqp : 0 < q - p := by dsimp [q]; linarith
  have hq0 : 0 < q := by dsimp [q]; linarith
  set θ : ℝ := p / q
  have hθ0 : 0 ≤ θ := div_nonneg hp0.le hq0.le
  have hθ1 : θ ≤ 1 := (div_le_one hq0).mpr (by linarith)
  have h1θ : 1 - θ = (q - p) / q := by dsimp [θ]; field_simp [hq0.ne']
  have ha : (r ^ (-q)) ^ θ = r ^ (-p) := by
    rw [← Real.rpow_mul hr.le]; congr 1; dsimp [θ]; field_simp [hq0.ne']
  have hb : (exp (β * |c| * r)) ^ (1 - θ) = exp (p * |c| * r) := by
    rw [← Real.exp_mul]; congr 1; rw [h1θ]; dsimp [β]; field_simp [hq0.ne', hqp.ne']
  calc (exp (c * r) / r) ^ p
      = (exp (c * r)) ^ p * r ^ (-p) := by
        rw [div_rpow (exp_pos _).le hr.le, div_eq_mul_inv, ← rpow_neg hr.le]
    _ = exp (p * c * r) * r ^ (-p) := by rw [← Real.exp_mul]; congr 2; ring
    _ ≤ exp (p * |c| * r) * r ^ (-p) := by
        refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (rpow_nonneg hr.le _)
        have hcr : c * r ≤ |c| * r := mul_le_mul_of_nonneg_right (le_abs_self c) hr.le
        nlinarith
    _ = (r ^ (-q)) ^ θ * (exp (β * |c| * r)) ^ (1 - θ) := by rw [ha, hb, mul_comm]
    _ ≤ r ^ (-q) + exp (β * |c| * r) :=
        rpow_mul_rpow_le_add (rpow_nonneg hr.le _) (exp_pos _).le hθ0 hθ1

/-- **$L^p$ integrability of `exp (c * bessel3D x W t) / bessel3D x W t` for `1 ≤ p < 3`**:
for any `0 ≤ x`, `0 < t`, `c : ℝ`, and `1 ≤ p < 3`,
`(exp (c * bessel3D x W t) / bessel3D x W t) ^ p` is `P`-integrable. -/
theorem IsPreBrownianVector.integrable_exp_div_bessel3D_rpow (hW : IsPreBrownianVector W P)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) (c : ℝ) {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3) :
    Integrable (fun ω ↦ (exp (c * bessel3D x W t ω) / bessel3D x W t ω) ^ p) P := by
  let q : ℝ := (p + 3) / 2
  let β : ℝ := p * q / (q - p)
  have hdom : Integrable (fun ω ↦
      (bessel3D x W t ω) ^ (-q) + exp (β * |c| * bessel3D x W t ω)) P :=
    (hW.integrable_bessel3D_rpow_neg hx ht (by dsimp [q]; linarith) (by dsimp [q]; linarith)).add
      (hW.integrable_exp_mul_bessel3D (β * |c|) x ht)
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ (exp (c * bessel3D x W t ω) / bessel3D x W t ω) ^ p) P :=
    (((Real.measurable_exp.comp (measurable_const.mul measurable_id)).div
      measurable_id).pow_const p).comp_aemeasurable
        (hW.hasLaw_bessel3D hx ht).aemeasurable |>.aestronglyMeasurable
  refine hdom.mono' hmeas ((hW.ae_pos_bessel3D hx ht).mono fun ω hpos ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (div_nonneg (exp_pos _).le hpos.le) _)]
  exact exp_div_rpow_le_add hpos hp1 hp3

/-- **Explicit uniform $L^p$ upper bound (`1 ≤ p < 3`) for
`exp (c * bessel3D x W t) / bessel3D x W t`**: uniform over `0 ≤ x ≤ R` and `|c| ≤ M`. -/
theorem IsPreBrownianVector.integral_exp_div_bessel3D_rpow_le (hW : IsPreBrownianVector W P)
    {x R M : ℝ} (hx0 : 0 ≤ x) (hxR : x ≤ R) {c : ℝ} (hcM : |c| ≤ M)
    {t : ℝ≥0} (ht : 0 < t) {p : ℝ} (hp1 : 1 ≤ p) (hp3 : p < 3) :
    let q : ℝ := (p + 3) / 2
    let β : ℝ := p * q / (q - p)
    ∫ ω, (exp (c * bessel3D x W t ω) / bessel3D x W t ω) ^ p ∂P ≤
      (2 / ((t : ℝ) * √(2 * π * (t : ℝ)) * (3 - q)) + 1) +
        exp (β * M * R) * ∫ y, exp (β * M * y) ∂chiMeasure 3 √(t : ℝ) := by
  intro q β
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq3 : q < 3 := by dsimp [q]; linarith
  have hβ0 : 0 ≤ β := by
    have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
    have hqp : 0 < q - p := by dsimp [q]; linarith
    dsimp [β]; positivity
  have hM0 : 0 ≤ M := (abs_nonneg c).trans hcM
  have hint1 := hW.integrable_bessel3D_rpow_neg hx0 ht hq0 hq3
  have hint2 := hW.integrable_exp_mul_bessel3D (β * |c|) x ht
  have hstep1 : ∫ ω, (exp (c * bessel3D x W t ω) / bessel3D x W t ω) ^ p ∂P ≤
      ∫ ω, (bessel3D x W t ω) ^ (-q) ∂P + ∫ ω, exp (β * |c| * bessel3D x W t ω) ∂P := by
    rw [← integral_add hint1 hint2]
    exact integral_mono_ae (hW.integrable_exp_div_bessel3D_rpow hx0 ht c hp1 hp3)
      (hint1.add hint2) ((hW.ae_pos_bessel3D hx0 ht).mono fun ω hpos ↦
        exp_div_rpow_le_add hpos hp1 hp3)
  have hstep2 : ∫ ω, exp (β * |c| * bessel3D x W t ω) ∂P ≤
      exp (β * M * R) * ∫ y, exp (β * M * y) ∂chiMeasure 3 √(t : ℝ) := by
    have hb1 := hW.integral_exp_mul_bessel3D_le (β * |c|) x ht
    rw [abs_of_nonneg (mul_nonneg hβ0 (abs_nonneg c)), abs_of_nonneg hx0] at hb1
    have hexp_le : exp (β * |c| * x) ≤ exp (β * M * R) :=
      exp_le_exp.mpr (mul_le_mul (mul_le_mul_of_nonneg_left hcM hβ0) hxR hx0
        (mul_nonneg hβ0 hM0))
    have hchi_le : ∫ y, exp (β * |c| * y) ∂chiMeasure 3 √(t : ℝ) ≤
        ∫ y, exp (β * M * y) ∂chiMeasure 3 √(t : ℝ) :=
      integral_mono_ae (integrable_exp_mul_id_chiMeasure 3 √(t : ℝ) _)
        (integrable_exp_mul_id_chiMeasure 3 √(t : ℝ) _)
        ((ae_pos_chiMeasure (by norm_num : (0 : ℝ) < 3)).mono fun y hy ↦
          exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcM hβ0) hy.le))
    exact hb1.trans (mul_le_mul hexp_le hchi_le
      (integral_nonneg fun _ ↦ (exp_pos _).le) (exp_pos _).le)
  exact hstep1.trans (add_le_add (hW.integral_bessel3D_rpow_neg_le hx0 ht hq0 hq3) hstep2)

/-- **`L¹` integrability of `exp (c * bessel3D x W t) / bessel3D x W t`**: for `0 ≤ x`, `0 < t`,
and any `c : ℝ`. -/
theorem IsPreBrownianVector.integrable_exp_div_bessel3D (hW : IsPreBrownianVector W P)
    {x : ℝ} (hx : 0 ≤ x) {t : ℝ≥0} (ht : 0 < t) (c : ℝ) :
    Integrable (fun ω ↦ exp (c * bessel3D x W t ω) / bessel3D x W t ω) P := by
  simpa only [Real.rpow_one] using
    hW.integrable_exp_div_bessel3D_rpow hx ht c le_rfl (by norm_num : (1 : ℝ) < 3)

end UniformMomentBounds

end TauCeti.Probability

namespace ProbabilityTheory

section VitaliTruncation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- General $L^{3/2}$ Vitali truncation convergence on a probability space: nonnegative random
variables converging almost surely to `0` along a countably generated filter with uniformly bounded
`3/2`-moments have expectations converging to `0`. -/
theorem tendsto_integral_of_ae_tendsto_of_bound_rpow [IsProbabilityMeasure P]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {f : ι → Ω → ℝ} {C : ℝ}
    (hf_meas : ∀ᶠ i in l, AEStronglyMeasurable (f i) P)
    (hf_nn : ∀ᶠ i in l, ∀ᵐ ω ∂P, 0 ≤ f i ω)
    (hf_rpow : ∀ᶠ i in l, Integrable (fun ω ↦ (f i ω) ^ (3 / 2 : ℝ)) P)
    (hf_bound : ∀ᶠ i in l, ∫ ω, (f i ω) ^ (3 / 2 : ℝ) ∂P ≤ C)
    (hf_lim : ∀ᵐ ω ∂P, Tendsto (fun i ↦ f i ω) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ ω, f i ω ∂P) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K : ℝ := (2 * (max C 0 + 1) / ε) ^ 2
  have hK_pos : 0 < K := sq_pos_of_pos (by positivity)
  have hsqrtK : √K = 2 * (max C 0 + 1) / ε := Real.sqrt_sq (by positivity)
  have htail : C / √K < ε / 2 := by
    rw [hsqrtK, div_div_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (max C 0 + 1))]
    nlinarith [le_max_left C 0]
  have hpt_le (y : ℝ) (hy : 0 ≤ y) : y ≤ min y K + y ^ (3 / 2 : ℝ) / √K := by
    rcases le_or_gt y K with hyK | hKy
    · rw [min_eq_left hyK]
      exact le_add_of_nonneg_right (div_nonneg (rpow_nonneg hy _) (sqrt_nonneg _))
    · rw [min_eq_right hKy.le]
      have hrpow : y ^ (3 / 2 : ℝ) = y * √y := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (lt_trans hK_pos hKy),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hdiv : y ≤ y ^ (3 / 2 : ℝ) / √K := by
        rw [hrpow, le_div_iff₀ (sqrt_pos.mpr hK_pos)]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hKy.le) hy
      linarith
  have htrunc_lim : Tendsto (fun i ↦ ∫ ω, min (f i ω) K ∂P) l (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K)
      (hf_meas.mono fun i hi ↦ hi.inf aestronglyMeasurable_const)
      (hf_nn.mono fun i hi ↦ hi.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hω hK_pos.le)]; exact min_le_right _ _)
      (integrable_const K)
      (hf_lim.mono fun ω hω ↦ by
        simpa [min_eq_left hK_pos.le] using hω.min (tendsto_const_nhds (x := K)))
  have htrunc_small : ∀ᶠ i in l, ∫ ω, min (f i ω) K ∂P < ε / 2 :=
    (Metric.tendsto_nhds.mp htrunc_lim (ε / 2) (half_pos hε)).mono fun i hi ↦ by
      rw [Real.dist_eq, sub_zero] at hi; exact lt_of_le_of_lt (le_abs_self _) hi
  filter_upwards [hf_meas, hf_nn, hf_rpow, hf_bound, htrunc_small] with i hmi hnni hrpi hbi hti
  have htrunc_int : Integrable (fun ω ↦ min (f i ω) K) P :=
    (integrable_const K).mono' (hmi.inf aestronglyMeasurable_const)
      (hnni.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hω hK_pos.le)]; exact min_le_right _ _)
  have hfi_int : Integrable (f i) P :=
    (htrunc_int.add (hrpi.div_const √K)).mono' hmi
      (hnni.mono fun ω hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω]; exact hpt_le _ hω)
  have hle : ∫ ω, f i ω ∂P ≤
      ∫ ω, min (f i ω) K ∂P + (∫ ω, (f i ω) ^ (3 / 2 : ℝ) ∂P) / √K := by
    rw [← integral_div, ← integral_add htrunc_int (hrpi.div_const √K)]
    exact integral_mono_ae hfi_int (htrunc_int.add (hrpi.div_const √K))
      (hnni.mono fun ω hω ↦ hpt_le _ hω)
  have hdiv_le : (∫ ω, (f i ω) ^ (3 / 2 : ℝ) ∂P) / √K ≤ C / √K :=
    div_le_div_of_nonneg_right hbi (sqrt_nonneg K)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg_of_ae hnni)]
  linarith

/-- Pointwise power-of-sum inequality `(a + b) ^ (3 / 2) ≤ 4 * (a ^ (3 / 2) + b ^ (3 / 2))` for
`a, b ≥ 0`. -/
lemma add_rpow_three_halves_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (3 / 2 : ℝ) ≤ 4 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := by
  have h2pow : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq
      (by norm_num)
  rcases le_total a b with hab | hba
  · calc (a + b) ^ (3 / 2 : ℝ) ≤ (2 * b) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) (by positivity)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * b ^ (3 / 2 : ℝ) := Real.mul_rpow zero_le_two hb
      _ ≤ 4 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := by
          nlinarith [rpow_nonneg ha (3 / 2 : ℝ), rpow_nonneg hb (3 / 2 : ℝ)]
  · calc (a + b) ^ (3 / 2 : ℝ) ≤ (2 * a) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) (by positivity)
      _ = (2 : ℝ) ^ (3 / 2 : ℝ) * a ^ (3 / 2 : ℝ) := Real.mul_rpow zero_le_two ha
      _ ≤ 4 * (a ^ (3 / 2 : ℝ) + b ^ (3 / 2 : ℝ)) := by
          nlinarith [rpow_nonneg ha (3 / 2 : ℝ), rpow_nonneg hb (3 / 2 : ℝ)]

end VitaliTruncation

end ProbabilityTheory

namespace TauCeti.Probability

section BoundaryConvergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : Fin 3 → ℝ≥0 → Ω → ℝ}

/-- **Uniform-integrability convergence as `x ↓ 0` for dominated 3D Bessel functionals**: if
`F : ℝ → Ω → ℝ` is dominated on `x ∈ [0, R]` by `B * exp (M * bessel3D x W t)` and converges
`P`-a.s. to `F 0` as `x ↓ 0`, then
`∫ ω, F x ω / bessel3D x W t ω ∂P → ∫ ω, F 0 ω / bessel3D 0 W t ω ∂P` as `x → 0` in `𝓝[≥] 0`. -/
theorem IsPreBrownianVector.tendsto_integral_div_bessel3D (hW : IsPreBrownianVector W P)
    {t : ℝ≥0} (ht : 0 < t) {R B M : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hM : 0 ≤ M)
    {F : ℝ → Ω → ℝ}
    (hF_meas : ∀ x ∈ Icc (0 : ℝ) R, AEStronglyMeasurable (F x) P)
    (hF_dom : ∀ x ∈ Icc (0 : ℝ) R, ∀ᵐ ω ∂P, |F x ω| ≤ B * exp (M * bessel3D x W t ω))
    (hF_lim : ∀ᵐ ω ∂P, Tendsto (fun x ↦ F x ω) (𝓝[≥] 0) (𝓝 (F 0 ω))) :
    Tendsto (fun x ↦ ∫ ω, F x ω / bessel3D x W t ω ∂P) (𝓝[≥] 0)
      (𝓝 (∫ ω, F 0 ω / bessel3D 0 W t ω ∂P)) := by
  have := hW.isProbabilityMeasure
  let f : ℝ → Ω → ℝ := fun x ω ↦ F x ω / bessel3D x W t ω
  let g : ℝ → Ω → ℝ := fun x ω ↦ |f x ω - f 0 ω|
  have hIcc_mem : Icc (0 : ℝ) R ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE hR
  have hf_int (x : ℝ) (hx : x ∈ Icc (0 : ℝ) R) : Integrable (f x) P := by
    refine ((hW.integrable_exp_div_bessel3D hx.1 ht M).const_mul B).mono'
      (((hF_meas x hx).aemeasurable.div
        (hW.hasLaw_bessel3D hx.1 ht).aemeasurable).aestronglyMeasurable)
      ((hF_dom x hx).mono fun ω hdom ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (bessel3D_nonneg x W t ω), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hdom (bessel3D_nonneg x W t ω)
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) R := ⟨le_rfl, hR.le⟩
  set C₁ : ℝ :=
    (2 / ((t : ℝ) * √(2 * π * (t : ℝ)) * (3 - (3 / 2 + 3) / 2)) + 1) +
      exp (((3 / 2 : ℝ) * ((3 / 2 + 3) / 2) / ((3 / 2 + 3) / 2 - 3 / 2)) * M * R) *
        ∫ y, exp (((3 / 2 : ℝ) * ((3 / 2 + 3) / 2) / ((3 / 2 + 3) / 2 - 3 / 2)) * M * y)
          ∂chiMeasure 3 √(t : ℝ)
  have hg_rpow_dom (x : ℝ) (hx : x ∈ Icc (0 : ℝ) R) :
      Integrable (fun ω ↦ (g x ω) ^ (3 / 2 : ℝ)) P ∧
        ∫ ω, (g x ω) ^ (3 / 2 : ℝ) ∂P ≤ 8 * B ^ (3 / 2 : ℝ) * C₁ := by
    have hdom_x := hW.integrable_exp_div_bessel3D_rpow hx.1 ht M (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 3)
    have hdom_0 := hW.integrable_exp_div_bessel3D_rpow le_rfl ht M (by norm_num : (1 : ℝ) ≤ 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 3)
    have hdom_sum := (hdom_x.add hdom_0).const_mul (4 * B ^ (3 / 2 : ℝ))
    have hpt : ∀ᵐ ω ∂P, (g x ω) ^ (3 / 2 : ℝ) ≤
        4 * B ^ (3 / 2 : ℝ) * ((exp (M * bessel3D x W t ω) / bessel3D x W t ω) ^ (3 / 2 : ℝ) +
          (exp (M * bessel3D 0 W t ω) / bessel3D 0 W t ω) ^ (3 / 2 : ℝ)) := by
      filter_upwards [hF_dom x hx, hF_dom 0 h0_mem] with ω hdx hd0
      set ux : ℝ := exp (M * bessel3D x W t ω) / bessel3D x W t ω
      set u0 : ℝ := exp (M * bessel3D 0 W t ω) / bessel3D 0 W t ω
      have hux : 0 ≤ ux := div_nonneg (exp_pos _).le (bessel3D_nonneg x W t ω)
      have hu0 : 0 ≤ u0 := div_nonneg (exp_pos _).le (bessel3D_nonneg 0 W t ω)
      have hax : |f x ω| ≤ B * ux := by
        dsimp only [f, ux]; rw [abs_div, abs_of_nonneg (bessel3D_nonneg _ _ _ _), ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hdx (bessel3D_nonneg _ _ _ _)
      have ha0 : |f 0 ω| ≤ B * u0 := by
        dsimp only [f, u0]; rw [abs_div, abs_of_nonneg (bessel3D_nonneg _ _ _ _), ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hd0 (bessel3D_nonneg _ _ _ _)
      have h1 : (g x ω) ^ (3 / 2 : ℝ) ≤ (B * ux + B * u0) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hax ha0)) (by positivity)
      have h2 := add_rpow_three_halves_le (mul_nonneg hB hux) (mul_nonneg hB hu0)
      rw [Real.mul_rpow hB hux, Real.mul_rpow hB hu0] at h2; linarith
    have hint_g : Integrable (fun ω ↦ (g x ω) ^ (3 / 2 : ℝ)) P :=
      hdom_sum.mono'
        (((hf_int x hx).sub (hf_int 0 h0_mem)).norm.aemeasurable.pow_const _).aestronglyMeasurable
        (hpt.mono fun ω hω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]; exact hω)
    refine ⟨hint_g, ?_⟩
    have hle := integral_mono_ae hint_g hdom_sum hpt
    dsimp only [Pi.add_apply] at hle
    rw [integral_const_mul, integral_add hdom_x hdom_0] at hle
    have hbx := hW.integral_exp_div_bessel3D_rpow_le hx.1 hx.2 (abs_of_nonneg hM).le ht
      (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 3)
    have hb0 := hW.integral_exp_div_bessel3D_rpow_le le_rfl hR.le (abs_of_nonneg hM).le ht
      (by norm_num : (1 : ℝ) ≤ 3 / 2) (by norm_num : (3 / 2 : ℝ) < 3)
    have h4B : 0 ≤ 4 * B ^ (3 / 2 : ℝ) := mul_nonneg (by norm_num) (rpow_nonneg hB _)
    dsimp only [C₁] at *; nlinarith
  have hg_lim : ∀ᵐ ω ∂P, Tendsto (fun x ↦ g x ω) (𝓝[≥] 0) (𝓝 0) := by
    filter_upwards [hF_lim, hW.ae_pos_bessel3D le_rfl ht] with ω hFω hR0
    have hR_lim : Tendsto (fun x ↦ bessel3D x W t ω) (𝓝[≥] 0) (𝓝 (bessel3D 0 W t ω)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with x hx
      have hx' : |x| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      rw [Real.dist_eq]; exact lt_of_le_of_lt (abs_bessel3D_sub_zero_le x W t ω) hx'
    simpa only [g, f, Pi.div_apply, sub_self, abs_zero] using
      ((hFω.div hR_lim hR0.ne').sub (tendsto_const_nhds (x := f 0 ω))).abs
  have hg_int_lim : Tendsto (fun x ↦ ∫ ω, g x ω ∂P) (𝓝[≥] 0) (𝓝 0) :=
    tendsto_integral_of_ae_tendsto_of_bound_rpow
      (Filter.eventually_of_mem hIcc_mem fun x hx ↦
        ((hf_int x hx).sub (hf_int 0 h0_mem)).norm.aestronglyMeasurable)
      (Filter.eventually_of_mem hIcc_mem fun _ _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.eventually_of_mem hIcc_mem fun x hx ↦ (hg_rpow_dom x hx).1)
      (Filter.eventually_of_mem hIcc_mem fun x hx ↦ (hg_rpow_dom x hx).2)
      hg_lim
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hIcc_mem, Metric.tendsto_nhds.mp hg_int_lim ε hε] with x hx hgx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hgx
  rw [Real.dist_eq, ← integral_sub (hf_int x hx) (hf_int 0 h0_mem)]
  exact lt_of_le_of_lt abs_integral_le_integral_abs hgx

end BoundaryConvergence

end TauCeti.Probability
