module

public import PaperLib.Analysis.Calculus.Homogeneous
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Geometry.MeasureTheory.SphericalPoincare.Smooth
import PaperLib.Probability.Distributions.UniformSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.FDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.OneDimensional

/-!
# Quantitative Fourth-Moment Concentration on Euclidean Unit Spheres

This module establishes quantitative centered fourth-moment concentration for Lipschitz observables
on the unit sphere `Metric.sphere (0 : E) 1` of an arbitrary finite-dimensional real inner product
space `E` of positive dimension `1 ≤ Module.finrank ℝ E` under
`TauCeti.Probability.uniformSphereMeasure E`, following Shamir (*Journal of Machine Learning
Research* 18(52):1–11, 2017, Lemma 9), together with antipodal symmetric-difference bounds, local
closed-ball shift-and-scale bounds, `ProbabilityTheory.HasLaw` interfaces, and sharpness witnesses:

1. **Universal constant and Lipschitz spherical Poincaré inequality**:
   `ProbabilityTheory.shamirSphereConst` ($\sqrt{80} / 3 < 3$), normalized $C^2$ spherical Poincaré
   inequality under `uniformSphereMeasure E`
   (`ProbabilityTheory.poincare_uniformSphereMeasure_of_contDiff`), and extension to functions
   `LipschitzOnWith` on the unit sphere via McShane extension and radial bump convolution
   (`ProbabilityTheory.poincare_uniformSphereMeasure_of_lipschitzOnWith`,
   `ProbabilityTheory.integral_sub_mean_sq_uniformSphereMeasure_le`).
2. **Iterated spherical Poincaré fourth-moment bound (`2 ≤ finrank ℝ E`)**: applying the $C^2$
   spherical Poincaré inequality simultaneously to a centered smooth approximant $u$ and its square
   $u^2$ yields `((finrank ℝ E : ℝ) - 1) ^ 2 * ∫ (f - m)^4 ≤ 5 * G ^ 4`
   (`ProbabilityTheory.mul_integral_sub_mean_pow_four_uniformSphereMeasure_le_five`), establishing
   the universal `(80 / 9) * G ^ 4 / (finrank ℝ E : ℝ) ^ 2` bound for all `4 ≤ finrank ℝ E`.
3. **Low-dimensional regimes (`finrank ℝ E ∈ {1, 2, 3}`)**: exact antipodal two-point fourth-moment
   identity in dimension `1`
   (`ProbabilityTheory.integral_sub_mean_pow_four_uniformSphereMeasure_of_finrank_eq_one`),
   chord-length second-moment identity and `2 * G ^ 4` bound in dimension `2`
   (`ProbabilityTheory.integral_norm_sub_sq_uniformSphereMeasure`,
   `ProbabilityTheory.integral_sub_mean_pow_four_uniformSphereMeasure_le_of_finrank_eq_two`), and
   Archimedes' exact chord expectation `4 / 3` and `(8 / 9) * G ^ 4` bound in dimension `3`
   (`ProbabilityTheory.integral_norm_sub_uniformSphereMeasure_of_finrank_eq_three`,
   `ProbabilityTheory.integral_sub_mean_pow_four_uniformSphereMeasure_le_of_finrank_eq_three`).
4. **Universal fourth-moment concentration, symmetric differences, and `HasLaw` interfaces**:
   Shamir's dimension-uniform `L^4` and square-rooted fourth-moment bounds across all
   `1 ≤ Module.finrank ℝ E`
   (`ProbabilityTheory.integral_sub_mean_pow_four_uniformSphereMeasure_le`,
   `ProbabilityTheory.sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le`), antipodal two-point
   and local closed-ball shift-and-scale bounds
   (`ProbabilityTheory.integral_sub_neg_sq_uniformSphereMeasure_le`,
   `ProbabilityTheory.integral_shift_sub_sq_uniformSphereMeasure_le`), and random unit-vector
   `HasLaw` wrappers (`ProbabilityTheory.HasLaw.sqrt_integral_sub_mean_pow_four_le`,
   `ProbabilityTheory.HasLaw.integral_shift_sub_sq_le`).
5. **Explicit witnesses and dimension-scaling sharpness**: exact evaluation for coordinate linear
   observables on `EuclideanSpace ℝ (Fin 1)` (certifying `1 ≤ c` for any universal constant) and in
   dimension `3` via Archimedes' theorem (`(3 / √5) * G ^ 2 / 3` with `1.34 < 3 / √5`, certifying
   optimal `G ^ 2 / n` dimension scaling).

## Main declarations

- `ProbabilityTheory.shamirSphereConst`, `ProbabilityTheory.shamirSphereConst_def`,
  `ProbabilityTheory.shamirSphereConst_pos`, `ProbabilityTheory.shamirSphereConst_sq`,
  `ProbabilityTheory.shamirSphereConst_lt_three`: the universal constant $\sqrt{80} / 3$.
- `ProbabilityTheory.poincare_uniformSphereMeasure_of_contDiff`,
  `ProbabilityTheory.poincare_uniformSphereMeasure_of_lipschitzOnWith`,
  `ProbabilityTheory.integral_sub_mean_sq_uniformSphereMeasure_le`: normalized $C^2$ and Lipschitz
  spherical Poincaré variance bounds for `2 ≤ Module.finrank ℝ E`.
- `ProbabilityTheory.mul_integral_sub_mean_pow_four_uniformSphereMeasure_le_five`,
  `ProbabilityTheory.integral_sub_mean_pow_four_uniformSphereMeasure_le_five_div`: iterated
  spherical Poincaré fourth-moment bounds for `2 ≤ Module.finrank ℝ E`.
- `ProbabilityTheory.integral_sub_mean_pow_four_uniformSphereMeasure_of_finrank_eq_one`,
  `ProbabilityTheory.integral_norm_sub_sq_uniformSphereMeasure`,
  `ProbabilityTheory.integral_norm_sub_uniformSphereMeasure_of_finrank_eq_three`: exact
  one-dimensional fourth-moment identity and expected chord-length identities.
- `ProbabilityTheory.integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith`,
  `ProbabilityTheory.integral_sub_mean_pow_four_uniformSphereMeasure_le`,
  `ProbabilityTheory.sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith`,
  `ProbabilityTheory.sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_toNNReal`,
  `ProbabilityTheory.sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzWith`,
  `ProbabilityTheory.sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le`: Shamir's universal
  spherical fourth-moment inequalities across all `1 ≤ Module.finrank ℝ E`.
- `ProbabilityTheory.integral_sub_neg_sq_uniformSphereMeasure_le`,
  `ProbabilityTheory.sqrt_integral_sub_neg_pow_four_uniformSphereMeasure_le`,
  `ProbabilityTheory.integral_shift_sub_sq_uniformSphereMeasure_le`,
  `ProbabilityTheory.sqrt_integral_shift_sub_mean_pow_four_uniformSphereMeasure_le`,
  `ProbabilityTheory.HasLaw.sqrt_integral_sub_mean_pow_four_le`,
  `ProbabilityTheory.HasLaw.integral_shift_sub_sq_le`: antipodal difference, closed-ball
  shift-and-scale, and `HasLaw` corollaries.
- `ProbabilityTheory.sqrt_integral_sub_mean_pow_four_fin_one_coord`,
  `ProbabilityTheory.one_le_of_forall_sqrt_integral_sub_mean_pow_four_le`,
  `ProbabilityTheory.sqrt_integral_sub_mean_pow_four_inner_of_finrank_eq_three`,
  `ProbabilityTheory.sqrt_integral_sub_mean_pow_four_fin_three_coord`,
  `ProbabilityTheory.one_point_three_four_lt_three_div_sqrt_five`: concrete witnesses and scaling
  sharpness.

## References

* Vasilii Novitskii, Alexander Gasnikov, *Improved Exploiting Higher Order Smoothness in
  Derivative-free Optimization and Continuous Bandit*, arXiv:2101.03821 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Gradient NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Universal Constant and Lipschitz Spherical Poincaré Inequality -/

section Constant

/-- Shamir's universal constant $\sqrt{80} / 3$ governing centered fourth-moment concentration of
Lipschitz functions on Euclidean unit spheres across all positive dimensions. -/
def shamirSphereConst : ℝ :=
  Real.sqrt 80 / 3

/-- Definitional unfolding of `ProbabilityTheory.shamirSphereConst`. -/
theorem shamirSphereConst_def : shamirSphereConst = Real.sqrt 80 / 3 :=
  rfl

/-- `shamirSphereConst` is strictly positive. -/
@[simp]
theorem shamirSphereConst_pos : 0 < shamirSphereConst := by
  rw [shamirSphereConst_def]
  positivity

/-- `shamirSphereConst` is nonnegative. -/
@[simp]
theorem shamirSphereConst_nonneg : 0 ≤ shamirSphereConst :=
  shamirSphereConst_pos.le

/-- The square of `shamirSphereConst` equals `80 / 9`. -/
@[simp, grind =]
theorem shamirSphereConst_sq : shamirSphereConst ^ 2 = 80 / 9 := by
  rw [shamirSphereConst_def, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `shamirSphereConst` is strictly greater than `2` (`36 < 80`). -/
theorem two_lt_shamirSphereConst : 2 < shamirSphereConst := by
  rw [shamirSphereConst_def]
  have h6 : (6 : ℝ) = Real.sqrt 36 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : (6 : ℝ) < Real.sqrt 80 := h6.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  linarith

/-- `shamirSphereConst` is at least `1`. -/
theorem one_le_shamirSphereConst : 1 ≤ shamirSphereConst := by
  linarith [two_lt_shamirSphereConst]

/-- `shamirSphereConst` is strictly less than `3` (`80 < 81`). -/
theorem shamirSphereConst_lt_three : shamirSphereConst < 3 := by
  rw [shamirSphereConst_def]
  have h9 : Real.sqrt 81 = (9 : ℝ) := by
    rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlt : Real.sqrt 80 < 9 := (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq h9
  linarith

end Constant

section PureHelpers

private lemma sq_integral_le_integral_sq_of_prob {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Integrable g μ)
    (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) μ) :
    (∫ ω, g ω ∂μ) ^ 2 ≤ ∫ ω, (g ω) ^ 2 ∂μ := by
  set m : ℝ := ∫ ω, g ω ∂μ
  have hnonneg : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ ((g ω) ^ 2 - 2 * m * g ω) + m ^ 2 := by
    ext ω; ring
  have hint1 : Integrable (fun ω ↦ (g ω) ^ 2 - 2 * m * g ω) μ := hg2.sub (hg.const_mul (2 * m))
  rw [hexp, integral_add hint1 (integrable_const (m ^ 2)),
    integral_sub hg2 (hg.const_mul (2 * m)), integral_const_mul, integral_const, probReal_univ,
    one_smul] at hnonneg
  change 0 ≤ (∫ ω, (g ω) ^ 2 ∂μ) - 2 * m * m + m ^ 2 at hnonneg
  nlinarith

private lemma lipschitzOnWith_toNNReal_iff {E : Type*} [NormedAddCommGroup E] {f : E → ℝ}
    {s : Set E} {G : ℝ} (hG : 0 ≤ G) :
    LipschitzOnWith (Real.toNNReal G) f s ↔
      ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ G * ‖x - y‖ := by
  rw [lipschitzOnWith_iff_dist_le_mul, Real.coe_toNNReal G hG]
  simp only [dist_eq_norm, Real.norm_eq_abs]

private lemma continuous_restrict_sphere_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    Continuous (fun e : sphere (0 : E) 1 ↦ f e.val) :=
  hf.continuousOn.comp_continuous continuous_subtypeVal fun e ↦ e.property

private lemma abs_sub_le_two_mul_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E] {K : ℝ≥0}
    {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) (x y : sphere (0 : E) 1) :
    |f x.val - f y.val| ≤ 2 * (K : ℝ) := by
  have hdist := hf.dist_le_mul x.val x.property y.val y.property
  rw [Real.dist_eq, dist_eq_norm] at hdist
  have hnorm : ‖x.val - y.val‖ ≤ 2 := by
    calc ‖x.val - y.val‖ ≤ ‖x.val‖ + ‖y.val‖ := norm_sub_le x.val y.val
      _ = 1 + 1 := by
          rw [mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property]
      _ = 2 := by norm_num
  exact hdist.trans ((mul_le_mul_of_nonneg_left hnorm K.coe_nonneg).trans_eq (by ring))

private lemma lipschitzOnWith_shift_smul_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} {δ G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ y ∈ closedBall x |δ|, ∀ z ∈ closedBall x |δ|, |f y - f z| ≤ G * ‖y - z‖) :
    LipschitzOnWith (Real.toNNReal (|δ| * G)) (fun u : E ↦ f (x + δ • u)) (sphere (0 : E) 1) := by
  rw [lipschitzOnWith_toNNReal_iff (mul_nonneg (abs_nonneg δ) hG)]
  intro u hu v hv
  have hmem : ∀ w ∈ sphere (0 : E) 1, x + δ • w ∈ closedBall x |δ| := fun w hw ↦ by
    rw [mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp hw, mul_one]
  calc |f (x + δ • u) - f (x + δ • v)|
      ≤ G * ‖(x + δ • u) - (x + δ • v)‖ := hf _ (hmem u hu) _ (hmem v hv)
    _ = G * ‖δ • (u - v)‖ := by rw [add_sub_add_left_eq_sub, ← smul_sub]
    _ = (|δ| * G) * ‖u - v‖ := by rw [norm_smul, Real.norm_eq_abs]; ring

private lemma norm_tangentialGrad_sq_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℝ≥0} {g : E → ℝ} (hg : LipschitzWith K g)
    (e : sphere (0 : E) 1) :
    ‖tangentialGrad g e.val‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
  have hgrad : ‖∇ g e.val‖ ≤ (K : ℝ) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ hg
  have hgrad_sq : ‖∇ g e.val‖ ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgrad 2
  have hpyth := norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq g
    (mem_sphere_zero_iff_norm.mp e.property)
  nlinarith [sq_nonneg ⟪∇ g e.val, e.val⟫_ℝ]

private lemma tangentialGrad_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) :
    tangentialGrad (fun y ↦ (u y) ^ 2) x = (2 * u x) • tangentialGrad u x := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u x) (u x) := by
    simpa using (hasDerivAt_pow 2 (u x))
  have hgrad : ∇ (fun y ↦ (u y) ^ 2) x = (2 * u x) • ∇ u x :=
    (hpow.comp_hasGradientAt hu.hasGradientAt).gradient
  rw [tangentialGrad_apply, tangentialGrad_apply, hgrad, real_inner_smul_left, smul_sub, smul_smul]

private lemma nonempty_unitSphere_of_one_le_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hn : 1 ≤ finrank ℝ E) :
    Nonempty (sphere (0 : E) 1) :=
  ⟨⟨stdOrthonormalBasis ℝ E ⟨0, by omega⟩,
    mem_sphere_zero_iff_norm.mpr ((stdOrthonormalBasis ℝ E).norm_eq_one _)⟩⟩

private lemma nontrivial_of_one_le_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hn : 1 ≤ finrank ℝ E) : Nontrivial E :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

private lemma exists_smooth_lipschitz_approx_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hn : 1 ≤ finrank ℝ E) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f (sphere (0 : E) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ 2 g ∧ LipschitzWith K g ∧
      ∀ e : sphere (0 : E) 1, |g e.val - f e.val| ≤ ε := by
  obtain ⟨e₀⟩ := nonempty_unitSphere_of_one_le_finrank (E := E) hn
  have hab : f e₀.val - 2 * (K : ℝ) ≤ f e₀.val + 2 * (K : ℝ) := by linarith [K.coe_nonneg]
  have hmem : ∀ x ∈ sphere (0 : E) 1,
      f x ∈ Icc (f e₀.val - 2 * (K : ℝ)) (f e₀.val + 2 * (K : ℝ)) := fun x hx ↦ by
    have hbd := abs_sub_le_two_mul_of_lipschitzOnWith hf ⟨x, hx⟩ e₀
    rw [abs_le] at hbd
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  obtain ⟨g, hg_cd, hg_lip, -, hg_dist⟩ :=
    hf.exists_contDiff_lipschitzWith_mem_Icc_dist_lt hab hmem hε
  refine ⟨g, hg_cd.of_le (by simp), hg_lip, fun e ↦ ?_⟩
  simpa [Real.dist_eq] using (hg_dist e.val e.property).le

end PureHelpers

section SphereMeasureHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_sphere_of_continuous {μ : Measure (sphere (0 : E) 1)} [IsFiniteMeasure μ]
    {g : sphere (0 : E) 1 → ℝ} (hg : Continuous g) :
    Integrable g μ :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma integral_uniformSphereMeasure_eq_mul_toSphere {g : sphere (0 : E) 1 → ℝ} :
    ∫ e, g e ∂uniformSphereMeasure E =
      (((volume : Measure E).toSphere).real univ)⁻¹ * ∫ e, g e ∂(volume : Measure E).toSphere := by
  rw [uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv, measureReal_def,
    smul_eq_mul]

private lemma toSphere_real_univ_pos_of_nontrivial [Nontrivial E] :
    0 < ((volume : Measure E).toSphere).real univ := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)

private lemma abs_sub_mean_le_two_mul_of_lipschitzOnWith (hn : 1 ≤ finrank ℝ E) {K : ℝ≥0}
    {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) (e : sphere (0 : E) 1) :
    |f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E| ≤ 2 * (K : ℝ) := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hn
  have hf_int : Integrable (fun e' : sphere (0 : E) 1 ↦ f e'.val) (uniformSphereMeasure E) :=
    integrable_sphere_of_continuous (continuous_restrict_sphere_of_lipschitzOnWith hf)
  have hdiff : f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E =
      ∫ e' : sphere (0 : E) 1, (f e.val - f e'.val) ∂uniformSphereMeasure E := by
    rw [integral_sub (integrable_const (f e.val)) hf_int, integral_const, probReal_univ, one_smul]
  rw [hdiff, ← Real.norm_eq_abs]
  calc ‖∫ e' : sphere (0 : E) 1, (f e.val - f e'.val) ∂uniformSphereMeasure E‖
      ≤ ∫ e' : sphere (0 : E) 1, ‖f e.val - f e'.val‖ ∂uniformSphereMeasure E :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _e' : sphere (0 : E) 1, (2 * (K : ℝ)) ∂uniformSphereMeasure E := by
        refine integral_mono ((integrable_const _).sub hf_int).norm (integrable_const _) fun e' ↦ ?_
        simpa [Real.norm_eq_abs] using abs_sub_le_two_mul_of_lipschitzOnWith hf e e'
    _ = 2 * (K : ℝ) := by rw [integral_const, probReal_univ, one_smul]

private lemma abs_centered_sub_le_of_approx (hn : 1 ≤ finrank ℝ E) {K : ℝ≥0} {f g : E → ℝ}
    (hf : LipschitzOnWith K f (sphere (0 : E) 1)) (hg : LipschitzWith K g) {ε : ℝ}
    (hdist : ∀ e : sphere (0 : E) 1, |g e.val - f e.val| ≤ ε) (e : sphere (0 : E) 1) :
    |(f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) -
        (g e.val - ∫ e' : sphere (0 : E) 1, g e'.val ∂uniformSphereMeasure E)| ≤ 2 * ε := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hn
  have hf_int : Integrable (fun e' : sphere (0 : E) 1 ↦ f e'.val) (uniformSphereMeasure E) :=
    integrable_sphere_of_continuous (continuous_restrict_sphere_of_lipschitzOnWith hf)
  have hg_int : Integrable (fun e' : sphere (0 : E) 1 ↦ g e'.val) (uniformSphereMeasure E) :=
    integrable_sphere_of_continuous
      (continuous_restrict_sphere_of_lipschitzOnWith hg.lipschitzOnWith)
  have hm_diff : |∫ e' : sphere (0 : E) 1, g e'.val ∂uniformSphereMeasure E -
      ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E| ≤ ε := by
    rw [← integral_sub hg_int hf_int, ← Real.norm_eq_abs]
    calc ‖∫ e' : sphere (0 : E) 1, (g e'.val - f e'.val) ∂uniformSphereMeasure E‖
        ≤ ∫ e' : sphere (0 : E) 1, ‖g e'.val - f e'.val‖ ∂uniformSphereMeasure E :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _e' : sphere (0 : E) 1, ε ∂uniformSphereMeasure E :=
          integral_mono (hg_int.sub hf_int).norm (integrable_const _) fun e' ↦ by
            simpa [Real.norm_eq_abs] using hdist e'
      _ = ε := by rw [integral_const, probReal_univ, one_smul]
  have h_fg : |f e.val - g e.val| ≤ ε := by rw [abs_sub_comm]; exact hdist e
  have hsplit : (f e.val - ∫ e', f e'.val ∂uniformSphereMeasure E) -
      (g e.val - ∫ e', g e'.val ∂uniformSphereMeasure E) =
      (f e.val - g e.val) + (∫ e', g e'.val ∂uniformSphereMeasure E -
        ∫ e', f e'.val ∂uniformSphereMeasure E) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private lemma integral_centered_pow_le_of_contDiff_bound (hn : 1 ≤ finrank ℝ E) {K : ℝ≥0}
    {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) {p : ℕ} (hp : p = 2 ∨ p = 4)
    {B : ℝ}
    (hB : ∀ g : E → ℝ, ContDiff ℝ 2 g → LipschitzWith K g →
      ∫ e : sphere (0 : E) 1,
        (g e.val - ∫ e' : sphere (0 : E) 1, g e'.val ∂uniformSphereMeasure E) ^ p
        ∂uniformSphereMeasure E ≤ B) :
    ∫ e : sphere (0 : E) 1,
      (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ p
      ∂uniformSphereMeasure E ≤ B := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hn
  set μS := uniformSphereMeasure E
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  set C : ℝ := 8 * (K : ℝ) + 64 * (K : ℝ) ^ 3 + 1
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := η / C
  have hε : 0 < ε := div_pos hη hC_pos
  obtain ⟨g, hg_cd, hg_lip, hg_dist⟩ := exists_smooth_lipschitz_approx_sphere hn hf hε
  have hg_bound := hB g hg_cd hg_lip
  set uf : sphere (0 : E) 1 → ℝ := fun e ↦ f e.val - ∫ e', f e'.val ∂μS
  set ug : sphere (0 : E) 1 → ℝ := fun e ↦ g e.val - ∫ e', g e'.val ∂μS
  have huf_cont : Continuous uf :=
    (continuous_restrict_sphere_of_lipschitzOnWith hf).sub continuous_const
  have hug_cont : Continuous ug :=
    (continuous_restrict_sphere_of_lipschitzOnWith hg_lip.lipschitzOnWith).sub continuous_const
  have hpt : ∀ e : sphere (0 : E) 1,
      (uf e) ^ p - (ug e) ^ p ≤ (8 * (K : ℝ) + 64 * (K : ℝ) ^ 3) * ε := fun e ↦ by
    have hsub := abs_centered_sub_le_of_approx hn hf hg_lip hg_dist e
    have h1 := abs_sub_mean_le_two_mul_of_lipschitzOnWith hn hf e
    have h2 := abs_sub_mean_le_two_mul_of_lipschitzOnWith hn hg_lip.lipschitzOnWith e
    have hsum : |uf e + ug e| ≤ 4 * (K : ℝ) := (abs_add_le _ _).trans (by linarith)
    have hmul2 : |uf e - ug e| * |uf e + ug e| ≤ 8 * (K : ℝ) * ε :=
      (mul_le_mul hsub hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
    rcases hp with rfl | rfl
    · calc (uf e) ^ 2 - (ug e) ^ 2 ≤ |(uf e) ^ 2 - (ug e) ^ 2| := le_abs_self _
        _ = |uf e - ug e| * |uf e + ug e| := by rw [← abs_mul]; ring_nf
        _ ≤ 8 * (K : ℝ) * ε := hmul2
        _ ≤ (8 * (K : ℝ) + 64 * (K : ℝ) ^ 3) * ε := by
            nlinarith [show 0 ≤ (K : ℝ) ^ 3 from by positivity]
    · have hsq1 : (uf e) ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by
        calc (uf e) ^ 2 = |uf e| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * (K : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = 4 * (K : ℝ) ^ 2 := by ring
      have hsq2 : (ug e) ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by
        calc (ug e) ^ 2 = |ug e| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * (K : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
          _ = 4 * (K : ℝ) ^ 2 := by ring
      have hsq_sum : |(uf e) ^ 2 + (ug e) ^ 2| ≤ 8 * (K : ℝ) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]; linarith
      calc (uf e) ^ 4 - (ug e) ^ 4 ≤ |(uf e) ^ 4 - (ug e) ^ 4| := le_abs_self _
        _ = (|uf e - ug e| * |uf e + ug e|) * |(uf e) ^ 2 + (ug e) ^ 2| := by
            rw [← abs_mul, ← abs_mul]; ring_nf
        _ ≤ (8 * (K : ℝ) * ε) * (8 * (K : ℝ) ^ 2) :=
            mul_le_mul hmul2 hsq_sum (abs_nonneg _) (by positivity)
        _ = 64 * (K : ℝ) ^ 3 * ε := by ring
        _ ≤ (8 * (K : ℝ) + 64 * (K : ℝ) ^ 3) * ε := by nlinarith [K.coe_nonneg]
  have hint_f : Integrable (fun e ↦ (uf e) ^ p) μS :=
    integrable_sphere_of_continuous (huf_cont.pow p)
  have hint_g : Integrable (fun e ↦ (ug e) ^ p) μS :=
    integrable_sphere_of_continuous (hug_cont.pow p)
  have hdiff : ∫ e, (uf e) ^ p ∂μS - ∫ e, (ug e) ^ p ∂μS ≤
      (8 * (K : ℝ) + 64 * (K : ℝ) ^ 3) * ε := by
    rw [← integral_sub hint_f hint_g]
    exact (integral_mono (hint_f.sub hint_g) (integrable_const _) hpt).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  have herr : (8 * (K : ℝ) + 64 * (K : ℝ) ^ 3) * ε < η := by
    have hlt : 8 * (K : ℝ) + 64 * (K : ℝ) ^ 3 < C := by dsimp [C]; linarith
    exact (mul_lt_mul_of_pos_right hlt hε).trans_eq (mul_div_cancel₀ η hC_pos.ne')
  linarith

private lemma integral_antipodal_uniformSphereMeasure {φ : sphere (0 : E) 1 → ℝ}
    (hφ : Continuous φ) :
    ∫ e : sphere (0 : E) 1, φ (-e) ∂uniformSphereMeasure E =
      ∫ e : sphere (0 : E) 1, φ e ∂uniformSphereMeasure E := by
  have hneg : (uniformSphereMeasure E).map (fun e : sphere (0 : E) 1 ↦ -e) =
      uniformSphereMeasure E :=
    (LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure
  have hm := integral_map (μ := uniformSphereMeasure E) measurable_neg.aemeasurable
    hφ.aestronglyMeasurable
  rw [hneg] at hm
  exact hm.symm

end SphereMeasureHelpers

section SphericalPoincare

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Normalized $C^2$ spherical Poincaré inequality (`uniformSphereMeasure E`).**
For any `2 ≤ Module.finrank ℝ E` and `ContDiff ℝ 2` function `u : E → ℝ`, the variance of `u`
under `uniformSphereMeasure E` is at most `((finrank ℝ E : ℝ) - 1)⁻¹` times the spherical mean
squared norm of `tangentialGrad u`. -/
theorem poincare_uniformSphereMeasure_of_contDiff (hn : 2 ≤ finrank ℝ E) {u : E → ℝ}
    (hu : ContDiff ℝ 2 u) :
    ((finrank ℝ E : ℝ) - 1) *
        ∫ e : sphere (0 : E) 1,
          (u e.val - ∫ e' : sphere (0 : E) 1, u e'.val ∂uniformSphereMeasure E) ^ 2
          ∂uniformSphereMeasure E ≤
      ∫ e : sphere (0 : E) 1, ‖tangentialGrad u e.val‖ ^ 2 ∂uniformSphereMeasure E := by
  have : Nontrivial E := nontrivial_of_one_le_finrank (by omega)
  set σ := (volume : Measure E).toSphere
  have hσ_pos : 0 < σ.real univ := toSphere_real_univ_pos_of_nontrivial
  have hpoinc := MeasureTheory.poincare_toSphere_of_contDiff hn hu
  have hm : ∫ e' : sphere (0 : E) 1, u e'.val ∂uniformSphereMeasure E =
      ⨍ e' : sphere (0 : E) 1, u e'.val ∂σ := by
    rw [integral_uniformSphereMeasure_eq_mul_toSphere, average_eq, smul_eq_mul]
  rw [hm, integral_uniformSphereMeasure_eq_mul_toSphere,
    integral_uniformSphereMeasure_eq_mul_toSphere, ← mul_assoc,
    mul_comm ((finrank ℝ E : ℝ) - 1) (σ.real univ)⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left hpoinc (inv_nonneg.mpr hσ_pos.le)

/-- Divided form of the Lipschitz spherical Poincaré inequality (`LipschitzOnWith` form) for
`2 ≤ Module.finrank ℝ E`. -/
theorem integral_sub_mean_sq_uniformSphereMeasure_le_of_lipschitzOnWith (hn : 2 ≤ finrank ℝ E)
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 2
        ∂uniformSphereMeasure E ≤
      (K : ℝ) ^ 2 / ((finrank ℝ E : ℝ) - 1) := by
  have : Nontrivial E := nontrivial_of_one_le_finrank (by omega)
  have hn1_pos : 0 < (finrank ℝ E : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  refine integral_centered_pow_le_of_contDiff_bound (by omega) hf (Or.inl rfl)
    fun g hg_cd hg_lip ↦ ?_
  rw [le_div_iff₀ hn1_pos, mul_comm]
  refine (poincare_uniformSphereMeasure_of_contDiff hn hg_cd).trans ?_
  have hgrad_int : Integrable (fun e : sphere (0 : E) 1 ↦ ‖tangentialGrad g e.val‖ ^ 2)
      (uniformSphereMeasure E) :=
    integrable_sphere_of_continuous
      (((hg_cd.continuous_gradient (by simp)).comp continuous_subtypeVal).sub
        (((hg_cd.continuous_gradient (by simp)).comp continuous_subtypeVal).inner
          continuous_subtypeVal |>.smul continuous_subtypeVal) |>.norm.pow 2)
  exact (integral_mono hgrad_int (integrable_const _) fun e ↦
    norm_tangentialGrad_sq_le_of_lipschitzWith hg_lip e).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])

/-- **Lipschitz spherical Poincaré inequality (`LipschitzOnWith` form).**
For any `2 ≤ Module.finrank ℝ E` and `f : E → ℝ` that is `K`-Lipschitz on `sphere (0 : E) 1`,
`((finrank ℝ E : ℝ) - 1)` times the spherical variance of `f` under `uniformSphereMeasure E` is
at most `(K : ℝ) ^ 2`. -/
theorem poincare_uniformSphereMeasure_of_lipschitzOnWith (hn : 2 ≤ finrank ℝ E) {K : ℝ≥0}
    {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ((finrank ℝ E : ℝ) - 1) *
        ∫ e : sphere (0 : E) 1,
          (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 2
          ∂uniformSphereMeasure E ≤ (K : ℝ) ^ 2 := by
  have hn1_pos : 0 < (finrank ℝ E : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  rw [mul_comm, ← le_div_iff₀ hn1_pos]
  exact integral_sub_mean_sq_uniformSphereMeasure_le_of_lipschitzOnWith hn hf

/-- Divided form of the Lipschitz spherical Poincaré inequality with explicit real Lipschitz
constant `0 ≤ G` on `sphere (0 : E) 1` for `2 ≤ Module.finrank ℝ E`. -/
theorem integral_sub_mean_sq_uniformSphereMeasure_le (hn : 2 ≤ finrank ℝ E) {G : ℝ} (hG : 0 ≤ G)
    {f : E → ℝ} (hf : ∀ x ∈ sphere (0 : E) 1, ∀ y ∈ sphere (0 : E) 1, |f x - f y| ≤ G * ‖x - y‖) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 2
        ∂uniformSphereMeasure E ≤
      G ^ 2 / ((finrank ℝ E : ℝ) - 1) := by
  simpa [Real.coe_toNNReal G hG] using
    integral_sub_mean_sq_uniformSphereMeasure_le_of_lipschitzOnWith hn
      ((lipschitzOnWith_toNNReal_iff hG).mpr hf)

end SphericalPoincare

/-! ### 2. Iterated Spherical Poincaré Fourth-Moment Bound (`2 ≤ finrank ℝ E`) -/

section IteratedPoincareFourthMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma mul_integral_sub_mean_pow_four_le_five_of_contDiff (hn : 2 ≤ finrank ℝ E) {K : ℝ≥0}
    {g : E → ℝ} (hg_cd : ContDiff ℝ 2 g) (hg_lip : LipschitzWith K g) :
    ((finrank ℝ E : ℝ) - 1) ^ 2 *
        ∫ e : sphere (0 : E) 1,
          (g e.val - ∫ e' : sphere (0 : E) 1, g e'.val ∂uniformSphereMeasure E) ^ 4
          ∂uniformSphereMeasure E ≤ 5 * (K : ℝ) ^ 4 := by
  have : Nontrivial E := nontrivial_of_one_le_finrank (by omega)
  set μS := uniformSphereMeasure E
  set n1 : ℝ := (finrank ℝ E : ℝ) - 1
  have hn1_pos : 0 < n1 := by
    have h2 : (2 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  set m : ℝ := ∫ e' : sphere (0 : E) 1, g e'.val ∂μS
  let u : E → ℝ := fun x ↦ g x - m
  have hu_cd : ContDiff ℝ 2 u := hg_cd.sub contDiff_const
  have hu_lip : LipschitzWith K u := by
    rw [lipschitzWith_iff_dist_le_mul]
    exact fun x y ↦ by simpa [u, Real.dist_eq] using hg_lip.dist_le_mul x y
  set V₂ : ℝ := ∫ e : sphere (0 : E) 1, (u e.val) ^ 2 ∂μS
  set M₄ : ℝ := ∫ e : sphere (0 : E) 1, (u e.val) ^ 4 ∂μS
  have hV₂_nonneg : 0 ≤ V₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hV₂_bound : n1 * V₂ ≤ (K : ℝ) ^ 2 :=
    poincare_uniformSphereMeasure_of_lipschitzOnWith hn hg_lip.lipschitzOnWith
  have hV₂_sq : n1 ^ 2 * V₂ ^ 2 ≤ (K : ℝ) ^ 4 := by
    calc n1 ^ 2 * V₂ ^ 2 = (n1 * V₂) ^ 2 := by ring
      _ ≤ ((K : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hV₂_bound 2
      _ = (K : ℝ) ^ 4 := by ring
  let w : E → ℝ := fun x ↦ (u x) ^ 2
  have hw_cd : ContDiff ℝ 2 w := hu_cd.pow 2
  have hw_poinc := poincare_uniformSphereMeasure_of_contDiff hn hw_cd
  have hu2_int : Integrable (fun e : sphere (0 : E) 1 ↦ (u e.val) ^ 2) μS :=
    integrable_sphere_of_continuous ((hu_cd.continuous.comp continuous_subtypeVal).pow 2)
  have hu4_int : Integrable (fun e : sphere (0 : E) 1 ↦ (u e.val) ^ 4) μS :=
    integrable_sphere_of_continuous ((hu_cd.continuous.comp continuous_subtypeVal).pow 4)
  have hw_grad_le : ∫ e : sphere (0 : E) 1, ‖tangentialGrad w e.val‖ ^ 2 ∂μS ≤
      4 * (K : ℝ) ^ 2 * V₂ := by
    have hpt : ∀ e : sphere (0 : E) 1, ‖tangentialGrad w e.val‖ ^ 2 ≤
        4 * (K : ℝ) ^ 2 * (u e.val) ^ 2 := fun e ↦ by
      have hdiff : DifferentiableAt ℝ u e.val := (hu_cd.differentiable (by simp)) e.val
      change ‖tangentialGrad (fun y ↦ (u y) ^ 2) e.val‖ ^ 2 ≤ 4 * (K : ℝ) ^ 2 * (u e.val) ^ 2
      rw [tangentialGrad_sq_eq hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_tangentialGrad_sq_le_of_lipschitzWith hu_lip e)
        (sq_nonneg _)).trans_eq (by ring)
    have hgrad_int : Integrable (fun e : sphere (0 : E) 1 ↦ ‖tangentialGrad w e.val‖ ^ 2) μS :=
      integrable_sphere_of_continuous
        (((hw_cd.continuous_gradient (by simp)).comp continuous_subtypeVal).sub
          (((hw_cd.continuous_gradient (by simp)).comp continuous_subtypeVal).inner
            continuous_subtypeVal |>.smul continuous_subtypeVal) |>.norm.pow 2)
    exact (integral_mono hgrad_int (hu2_int.const_mul _) hpt).trans_eq (integral_const_mul _ _)
  have hw_var_eq :
      ∫ e : sphere (0 : E) 1, (w e.val - ∫ e', w e'.val ∂μS) ^ 2 ∂μS = M₄ - V₂ ^ 2 := by
    have hexp : (fun e : sphere (0 : E) 1 ↦ ((u e.val) ^ 2 - V₂) ^ 2) =
        fun e ↦ ((u e.val) ^ 4 - 2 * V₂ * (u e.val) ^ 2) + V₂ ^ 2 := by ext e; ring
    have hint1 :
        Integrable (fun e : sphere (0 : E) 1 ↦ (u e.val) ^ 4 - 2 * V₂ * (u e.val) ^ 2) μS :=
      hu4_int.sub (hu2_int.const_mul (2 * V₂))
    change ∫ e : sphere (0 : E) 1, ((u e.val) ^ 2 - V₂) ^ 2 ∂μS = M₄ - V₂ ^ 2
    rw [hexp, integral_add hint1 (integrable_const (V₂ ^ 2)),
      integral_sub hu4_int (hu2_int.const_mul (2 * V₂)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change M₄ - 2 * V₂ * V₂ + V₂ ^ 2 = M₄ - V₂ ^ 2
    ring
  rw [hw_var_eq] at hw_poinc
  have hstep : n1 * (M₄ - V₂ ^ 2) ≤ 4 * (K : ℝ) ^ 2 * V₂ := hw_poinc.trans hw_grad_le
  have hstep2 : n1 ^ 2 * (M₄ - V₂ ^ 2) ≤ 4 * (K : ℝ) ^ 4 := by
    calc n1 ^ 2 * (M₄ - V₂ ^ 2) = n1 * (n1 * (M₄ - V₂ ^ 2)) := by ring
      _ ≤ n1 * (4 * (K : ℝ) ^ 2 * V₂) := mul_le_mul_of_nonneg_left hstep hn1_pos.le
      _ = 4 * (K : ℝ) ^ 2 * (n1 * V₂) := by ring
      _ ≤ 4 * (K : ℝ) ^ 2 * (K : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hV₂_bound (by positivity)
      _ = 4 * (K : ℝ) ^ 4 := by ring
  change n1 ^ 2 * M₄ ≤ 5 * (K : ℝ) ^ 4
  linarith [hV₂_sq, hstep2]

/-- Divided form of the iterated spherical Poincaré fourth-moment inequality
(`5 * K ^ 4 / (n - 1) ^ 2` for `2 ≤ Module.finrank ℝ E`). -/
theorem integral_sub_mean_pow_four_uniformSphereMeasure_le_five_div (hn : 2 ≤ finrank ℝ E)
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E ≤
      5 * (K : ℝ) ^ 4 / ((finrank ℝ E : ℝ) - 1) ^ 2 := by
  have hn1_sq : 0 < ((finrank ℝ E : ℝ) - 1) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
    exact sq_pos_of_pos (by linarith)
  refine integral_centered_pow_le_of_contDiff_bound (by omega) hf (Or.inr rfl)
    fun g hg_cd hg_lip ↦ ?_
  rw [le_div_iff₀ hn1_sq, mul_comm]
  exact mul_integral_sub_mean_pow_four_le_five_of_contDiff hn hg_cd hg_lip

/-- **Iterated spherical Poincaré fourth-moment inequality (`2 ≤ Module.finrank ℝ E`).**
For any `2 ≤ Module.finrank ℝ E` and `f : E → ℝ` that is `K`-Lipschitz on `sphere (0 : E) 1`,
`((finrank ℝ E : ℝ) - 1) ^ 2` times the centered fourth moment of `f` under
`uniformSphereMeasure E` is at most `5 * (K : ℝ) ^ 4`. -/
theorem mul_integral_sub_mean_pow_four_uniformSphereMeasure_le_five (hn : 2 ≤ finrank ℝ E)
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ((finrank ℝ E : ℝ) - 1) ^ 2 *
        ∫ e : sphere (0 : E) 1,
          (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
          ∂uniformSphereMeasure E ≤ 5 * (K : ℝ) ^ 4 := by
  have hn1_sq : 0 < ((finrank ℝ E : ℝ) - 1) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
    exact sq_pos_of_pos (by linarith)
  rw [mul_comm, ← le_div_iff₀ hn1_sq]
  exact integral_sub_mean_pow_four_uniformSphereMeasure_le_five_div hn hf

private lemma integral_sub_mean_pow_four_le_of_four_le (hn : 4 ≤ finrank ℝ E) {K : ℝ≥0}
    {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E ≤
      (80 / 9) * (K : ℝ) ^ 4 / (finrank ℝ E : ℝ) ^ 2 := by
  have h4 : (4 : ℝ) ≤ (finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hn_pos : 0 < (finrank ℝ E : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
  have hratio : (3 / 4 : ℝ) * (finrank ℝ E : ℝ) ≤ (finrank ℝ E : ℝ) - 1 := by linarith
  have hsq : (9 / 16 : ℝ) * (finrank ℝ E : ℝ) ^ 2 ≤ ((finrank ℝ E : ℝ) - 1) ^ 2 := by
    calc (9 / 16 : ℝ) * (finrank ℝ E : ℝ) ^ 2
        = ((3 / 4 : ℝ) * (finrank ℝ E : ℝ)) ^ 2 := by ring
      _ ≤ ((finrank ℝ E : ℝ) - 1) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
  set M₄ : ℝ := ∫ e : sphere (0 : E) 1,
      (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
      ∂uniformSphereMeasure E
  have hM₄_nonneg : 0 ≤ M₄ := integral_nonneg fun _ ↦ by positivity
  have hfive := mul_integral_sub_mean_pow_four_uniformSphereMeasure_le_five (by omega) hf
  have hbound : (9 / 16 : ℝ) * (finrank ℝ E : ℝ) ^ 2 * M₄ ≤ 5 * (K : ℝ) ^ 4 :=
    (mul_le_mul_of_nonneg_right hsq hM₄_nonneg).trans hfive
  rw [le_div_iff₀ hn_pos]
  linarith

end IteratedPoincareFourthMoment

/-! ### 3. Chord-Length Expectations and Low-Dimensional Regimes (`finrank ℝ E ∈ {1, 2, 3}`) -/

section LowDimensions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_two_point_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a b : α) (h : α → ℝ) :
    ∫ x, h x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a + (1 / 2 : ℝ≥0∞) • Measure.dirac b) =
      (h a + h b) / 2 := by
  have ha : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hb : Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    smul_eq_mul]
  ring

/-- **Exact one-dimensional spherical fourth-moment identity.**
In any `1`-dimensional real inner product space (`Module.finrank ℝ E = 1`), for any unit vector
`e₀ : sphere (0 : E) 1` and any function `f : E → ℝ`, the centered fourth moment of `f` under
`uniformSphereMeasure E` equals `(f e₀.val - f (-e₀.val)) ^ 4 / 16`. -/
theorem integral_sub_mean_pow_four_uniformSphereMeasure_of_finrank_eq_one
    (hdim : finrank ℝ E = 1) (e₀ : sphere (0 : E) 1) (f : E → ℝ) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E =
      (f e₀.val - f (-e₀.val)) ^ 4 / 16 := by
  rw [uniformSphereMeasure_eq_of_finrank_eq_one hdim e₀,
    integral_two_point_dirac e₀ (-e₀) (fun e : sphere (0 : E) 1 ↦ f e.val),
    integral_two_point_dirac e₀ (-e₀)]
  have hneg : ((-e₀ : sphere (0 : E) 1) : E) = -e₀.val := rfl
  rw [hneg]
  ring

/-- In dimension `1`, any function `K`-Lipschitz on `sphere (0 : E) 1` has centered fourth moment
at most `(K : ℝ) ^ 4` under `uniformSphereMeasure E`. -/
theorem integral_sub_mean_pow_four_uniformSphereMeasure_le_of_finrank_eq_one
    (hdim : finrank ℝ E = 1) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E ≤ (K : ℝ) ^ 4 := by
  obtain ⟨e₀⟩ := nonempty_unitSphere_of_one_le_finrank (E := E) (by omega)
  rw [integral_sub_mean_pow_four_uniformSphereMeasure_of_finrank_eq_one hdim e₀ f]
  have hbd : |f e₀.val - f (-e₀.val)| ≤ 2 * (K : ℝ) :=
    abs_sub_le_two_mul_of_lipschitzOnWith hf e₀ (-e₀)
  have hpow : (f e₀.val - f (-e₀.val)) ^ 4 ≤ (2 * (K : ℝ)) ^ 4 := by
    calc (f e₀.val - f (-e₀.val)) ^ 4 = |f e₀.val - f (-e₀.val)| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      _ ≤ (2 * (K : ℝ)) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hbd 4
  linarith [show (2 * (K : ℝ)) ^ 4 = 16 * (K : ℝ) ^ 4 by ring]

/-- **Expected squared chord length on the unit sphere.**
For any `1 ≤ Module.finrank ℝ E` and `x : sphere (0 : E) 1`, the mean squared Euclidean chord
length `∫ e, ‖x.val - e.val‖ ^ 2` under `uniformSphereMeasure E` equals `2`. -/
theorem integral_norm_sub_sq_uniformSphereMeasure (hn : 1 ≤ finrank ℝ E) (x : sphere (0 : E) 1) :
    ∫ e : sphere (0 : E) 1, ‖x.val - e.val‖ ^ 2 ∂uniformSphereMeasure E = 2 := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hn
  set μS := uniformSphereMeasure E
  have hpt : (fun e : sphere (0 : E) 1 ↦ ‖x.val - e.val‖ ^ 2) =
      fun e ↦ (2 : ℝ) - 2 * ⟪x.val, e.val⟫_ℝ := by
    ext e
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.property,
      mem_sphere_zero_iff_norm.mp e.property]
    ring
  have hinner_int : Integrable (fun e : sphere (0 : E) 1 ↦ ⟪x.val, e.val⟫_ℝ) μS :=
    integrable_sphere_of_continuous (continuous_const.inner continuous_subtypeVal)
  have hmean_zero : ∫ e : sphere (0 : E) 1, ⟪x.val, e.val⟫_ℝ ∂μS = 0 := by
    rw [integral_inner ((memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
      integral_coe_uniformSphereMeasure, inner_zero_right]
  rw [hpt, integral_sub (integrable_const 2) (hinner_int.const_mul 2), integral_const,
    probReal_univ, one_smul, integral_const_mul, hmean_zero, mul_zero, sub_zero]

/-- **Expected chord length upper bound (`≤ √2`) on the unit sphere.**
For any `1 ≤ Module.finrank ℝ E` and `x : sphere (0 : E) 1`,
`∫ e, ‖x.val - e.val‖ ∂uniformSphereMeasure E ≤ Real.sqrt 2`. -/
theorem integral_norm_sub_uniformSphereMeasure_le_sqrt_two (hn : 1 ≤ finrank ℝ E)
    (x : sphere (0 : E) 1) :
    ∫ e : sphere (0 : E) 1, ‖x.val - e.val‖ ∂uniformSphereMeasure E ≤ Real.sqrt 2 := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hn
  set μS := uniformSphereMeasure E
  have hcont : Continuous (fun e : sphere (0 : E) 1 ↦ ‖x.val - e.val‖) :=
    (continuous_const.sub continuous_subtypeVal).norm
  have hsq := sq_integral_le_integral_sq_of_prob
    (integrable_sphere_of_continuous hcont (μ := μS))
    (integrable_sphere_of_continuous (hcont.pow 2) (μ := μS))
  rw [integral_norm_sub_sq_uniformSphereMeasure hn x] at hsq
  have hnonneg : 0 ≤ ∫ e : sphere (0 : E) 1, ‖x.val - e.val‖ ∂μS :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_le_sqrt hsq

private lemma abs_sub_mean_le_mul_chord_integral (hn : 1 ≤ finrank ℝ E) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f (sphere (0 : E) 1)) (x : sphere (0 : E) 1) :
    |f x.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E| ≤
      (K : ℝ) * ∫ e : sphere (0 : E) 1, ‖x.val - e.val‖ ∂uniformSphereMeasure E := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hn
  set μS := uniformSphereMeasure E
  have hf_int : Integrable (fun e : sphere (0 : E) 1 ↦ f e.val) μS :=
    integrable_sphere_of_continuous (continuous_restrict_sphere_of_lipschitzOnWith hf)
  have hchord_int : Integrable (fun e : sphere (0 : E) 1 ↦ ‖x.val - e.val‖) μS :=
    integrable_sphere_of_continuous ((continuous_const.sub continuous_subtypeVal).norm)
  have hdiff : f x.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂μS =
      ∫ e : sphere (0 : E) 1, (f x.val - f e.val) ∂μS := by
    rw [integral_sub (integrable_const (f x.val)) hf_int, integral_const, probReal_univ, one_smul]
  rw [hdiff, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((integrable_const _).sub hf_int).norm (hchord_int.const_mul _) fun e ↦ ?_)
  simpa [Real.norm_eq_abs, Real.dist_eq, dist_eq_norm] using
    hf.dist_le_mul x.val x.property e.val e.property

/-- **Two-dimensional spherical fourth-moment bound (`≤ 2 * K ^ 4`).**
In any `2`-dimensional real inner product space (`Module.finrank ℝ E = 2`), any `f : E → ℝ` that
is `K`-Lipschitz on `sphere (0 : E) 1` has centered fourth moment at most `2 * (K : ℝ) ^ 4` under
`uniformSphereMeasure E`. -/
theorem integral_sub_mean_pow_four_uniformSphereMeasure_le_of_finrank_eq_two
    (hdim : finrank ℝ E = 2) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E ≤ 2 * (K : ℝ) ^ 4 := by
  have hn1 : 1 ≤ finrank ℝ E := by omega
  have hn2 : 2 ≤ finrank ℝ E := by omega
  set μS := uniformSphereMeasure E
  set u : sphere (0 : E) 1 → ℝ := fun e ↦ f e.val - ∫ e', f e'.val ∂μS
  have hu_cont : Continuous u :=
    (continuous_restrict_sphere_of_lipschitzOnWith hf).sub continuous_const
  have hpt : ∀ e : sphere (0 : E) 1, (u e) ^ 4 ≤ 2 * (K : ℝ) ^ 2 * (u e) ^ 2 := fun e ↦ by
    have hub : |u e| ≤ (K : ℝ) * Real.sqrt 2 :=
      (abs_sub_mean_le_mul_chord_integral hn1 hf e).trans
        (mul_le_mul_of_nonneg_left (integral_norm_sub_uniformSphereMeasure_le_sqrt_two hn1 e)
          K.coe_nonneg)
    have hsq : (u e) ^ 2 ≤ 2 * (K : ℝ) ^ 2 := by
      calc (u e) ^ 2 = |u e| ^ 2 := (sq_abs _).symm
        _ ≤ ((K : ℝ) * Real.sqrt 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hub 2
        _ = (K : ℝ) ^ 2 * (Real.sqrt 2) ^ 2 := by ring
        _ = 2 * (K : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq' (by ring)
  have hvar : ∫ e, (u e) ^ 2 ∂μS ≤ (K : ℝ) ^ 2 := by
    have hp := poincare_uniformSphereMeasure_of_lipschitzOnWith hn2 hf
    rw [hdim] at hp; norm_num at hp; exact hp
  calc ∫ e, (u e) ^ 4 ∂μS
      ≤ ∫ e, 2 * (K : ℝ) ^ 2 * (u e) ^ 2 ∂μS :=
        integral_mono (integrable_sphere_of_continuous (hu_cont.pow 4))
          ((integrable_sphere_of_continuous (hu_cont.pow 2)).const_mul _) hpt
    _ = 2 * (K : ℝ) ^ 2 * ∫ e, (u e) ^ 2 ∂μS := integral_const_mul _ _
    _ ≤ 2 * (K : ℝ) ^ 2 * (K : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = 2 * (K : ℝ) ^ 4 := by ring

private lemma intervalIntegral_sqrt_two_sub_two_mul :
    ∫ t in (-1 : ℝ)..1, Real.sqrt (2 - 2 * t) = 8 / 3 := by
  let F : ℝ → ℝ := fun t ↦ -(1 / 3 : ℝ) * (2 - 2 * t) * Real.sqrt (2 - 2 * t)
  have hcontF : Continuous F := by fun_prop
  have hcont_f : Continuous (fun t : ℝ ↦ Real.sqrt (2 - 2 * t)) := by fun_prop
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (Real.sqrt (2 - 2 * t)) t := fun t ht ↦ by
    have hpos : 0 < 2 - 2 * t := by linarith [ht.2]
    set r : ℝ := Real.sqrt (2 - 2 * t)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = 2 - 2 * t := Real.sq_sqrt hpos.le
    have hu : HasDerivAt (fun s : ℝ ↦ 2 - 2 * s) (-2) t := by
      have h1 := ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (2 : ℝ)
      exact h1.congr_deriv (by ring)
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (2 - 2 * s)) ((1 / (2 * r)) * (-2)) t :=
      (Real.hasDerivAt_sqrt hpos.ne').comp t hu
    have hprod : HasDerivAt (fun s : ℝ ↦ (2 - 2 * s) * Real.sqrt (2 - 2 * s))
        ((-2) * r + (2 - 2 * t) * ((1 / (2 * r)) * (-2))) t :=
      hu.mul hsqrt
    have hscaled : HasDerivAt F
        (-(1 / 3 : ℝ) * ((-2) * r + (2 - 2 * t) * ((1 / (2 * r)) * (-2)))) t := by
      simpa [F, mul_assoc] using hprod.const_mul (-(1 / 3 : ℝ))
    refine hscaled.congr_deriv ?_
    rw [← hr_sq]
    field_simp [hr_pos.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    hcontF.continuousOn hderiv (hcont_f.intervalIntegrable (-1) 1)]
  dsimp only [F]
  have h4 : Real.sqrt (2 - 2 * (-1 : ℝ)) = 2 := by
    rw [show (2 - 2 * (-1 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h0 : Real.sqrt (2 - 2 * (1 : ℝ)) = 0 := by norm_num
  rw [h0, h4]
  norm_num

/-- **Archimedes expected chord length in dimension `3` (`= 4 / 3`).**
In any `3`-dimensional real inner product space (`Module.finrank ℝ E = 3`), for every unit vector
`x : sphere (0 : E) 1`, the expected Euclidean chord length `∫ e, ‖x.val - e.val‖` under
`uniformSphereMeasure E` equals `4 / 3`. -/
theorem integral_norm_sub_uniformSphereMeasure_of_finrank_eq_three (hdim : finrank ℝ E = 3)
    (x : sphere (0 : E) 1) :
    ∫ e : sphere (0 : E) 1, ‖x.val - e.val‖ ∂uniformSphereMeasure E = 4 / 3 := by
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hpt : (fun e : sphere (0 : E) 1 ↦ ‖x.val - e.val‖) =
      fun e ↦ Real.sqrt (2 - 2 * ⟪x.val, e.val⟫_ℝ) := by
    ext e
    rw [← Real.sqrt_sq (norm_nonneg (x.val - e.val)), norm_sub_sq_real, hx,
      mem_sphere_zero_iff_norm.mp e.property]
    ring_nf
  have hmap := map_inner_uniformSphereMeasure_of_finrank_eq_three hdim hx
  have hphi_cont : Continuous (fun t : ℝ ↦ Real.sqrt (2 - 2 * t)) := by fun_prop
  have hm := integral_map (μ := uniformSphereMeasure E)
    (f := fun t : ℝ ↦ Real.sqrt (2 - 2 * t))
    (by fun_prop : Measurable (fun e : sphere (0 : E) 1 ↦ ⟪x.val, e.val⟫_ℝ)).aemeasurable
    hphi_cont.aestronglyMeasurable
  rw [hmap] at hm
  rw [hpt, ← hm, integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral_sqrt_two_sub_two_mul, smul_eq_mul]
  norm_num

/-- **Three-dimensional spherical fourth-moment bound (`≤ (8 / 9) * K ^ 4`).**
In any `3`-dimensional real inner product space (`Module.finrank ℝ E = 3`), any `f : E → ℝ` that
is `K`-Lipschitz on `sphere (0 : E) 1` has centered fourth moment at most `(8 / 9) * (K : ℝ) ^ 4`
under `uniformSphereMeasure E`. -/
theorem integral_sub_mean_pow_four_uniformSphereMeasure_le_of_finrank_eq_three
    (hdim : finrank ℝ E = 3) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E ≤ (8 / 9) * (K : ℝ) ^ 4 := by
  have hn1 : 1 ≤ finrank ℝ E := by omega
  have hn2 : 2 ≤ finrank ℝ E := by omega
  set μS := uniformSphereMeasure E
  set u : sphere (0 : E) 1 → ℝ := fun e ↦ f e.val - ∫ e', f e'.val ∂μS
  have hu_cont : Continuous u :=
    (continuous_restrict_sphere_of_lipschitzOnWith hf).sub continuous_const
  have hpt : ∀ e : sphere (0 : E) 1, (u e) ^ 4 ≤ (16 / 9) * (K : ℝ) ^ 2 * (u e) ^ 2 := fun e ↦ by
    have hub : |u e| ≤ (4 / 3) * (K : ℝ) := by
      have h1 := abs_sub_mean_le_mul_chord_integral hn1 hf e
      rw [integral_norm_sub_uniformSphereMeasure_of_finrank_eq_three hdim e] at h1
      linarith
    have hsq : (u e) ^ 2 ≤ (16 / 9) * (K : ℝ) ^ 2 := by
      calc (u e) ^ 2 = |u e| ^ 2 := (sq_abs _).symm
        _ ≤ ((4 / 3) * (K : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hub 2
        _ = (16 / 9) * (K : ℝ) ^ 2 := by ring
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq' (by ring)
  have hvar : ∫ e, (u e) ^ 2 ∂μS ≤ (K : ℝ) ^ 2 / 2 := by
    have hp := integral_sub_mean_sq_uniformSphereMeasure_le_of_lipschitzOnWith hn2 hf
    rw [hdim] at hp; norm_num at hp; exact hp
  calc ∫ e, (u e) ^ 4 ∂μS
      ≤ ∫ e, (16 / 9) * (K : ℝ) ^ 2 * (u e) ^ 2 ∂μS :=
        integral_mono (integrable_sphere_of_continuous (hu_cont.pow 4))
          ((integrable_sphere_of_continuous (hu_cont.pow 2)).const_mul _) hpt
    _ = (16 / 9) * (K : ℝ) ^ 2 * ∫ e, (u e) ^ 2 ∂μS := integral_const_mul _ _
    _ ≤ (16 / 9) * (K : ℝ) ^ 2 * ((K : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = (8 / 9) * (K : ℝ) ^ 4 := by ring

end LowDimensions

/-! ### 4. Shamir's Universal Spherical Fourth-Moment Inequality (`1 ≤ finrank ℝ E`) -/

section UniversalFourthMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Shamir's universal spherical fourth-moment inequality (unrooted `LipschitzOnWith` form).**
For every positive dimension `1 ≤ Module.finrank ℝ E` and `f : E → ℝ` satisfying
`LipschitzOnWith K f (sphere (0 : E) 1)`, the centered fourth moment of `f` under
`uniformSphereMeasure E` is at most `(80 / 9) * (K : ℝ) ^ 4 / (Module.finrank ℝ E : ℝ) ^ 2`. -/
theorem integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith
    (hn : 1 ≤ finrank ℝ E) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E ≤
      (80 / 9) * (K : ℝ) ^ 4 / (finrank ℝ E : ℝ) ^ 2 := by
  have hk4 : 0 ≤ (K : ℝ) ^ 4 := by positivity
  by_cases h1 : finrank ℝ E = 1
  · refine (integral_sub_mean_pow_four_uniformSphereMeasure_le_of_finrank_eq_one h1 hf).trans ?_
    rw [h1, Nat.cast_one]; linarith
  by_cases h2 : finrank ℝ E = 2
  · refine (integral_sub_mean_pow_four_uniformSphereMeasure_le_of_finrank_eq_two h2 hf).trans ?_
    rw [h2, Nat.cast_ofNat]; linarith
  by_cases h3 : finrank ℝ E = 3
  · refine (integral_sub_mean_pow_four_uniformSphereMeasure_le_of_finrank_eq_three h3 hf).trans ?_
    rw [h3, Nat.cast_ofNat]; linarith
  exact integral_sub_mean_pow_four_le_of_four_le (by omega) hf

/-- **Shamir's universal spherical fourth-moment inequality (unrooted global `LipschitzWith`
form).** -/
theorem integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzWith
    (hn : 1 ≤ finrank ℝ E) {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E ≤
      (80 / 9) * (K : ℝ) ^ 4 / (finrank ℝ E : ℝ) ^ 2 :=
  integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith hn hf.lipschitzOnWith

/-- **Shamir's universal spherical fourth-moment inequality (unrooted `Real.toNNReal G` form).** -/
theorem integral_sub_mean_pow_four_uniformSphereMeasure_le_of_toNNReal
    (hn : 1 ≤ finrank ℝ E) {G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : LipschitzOnWith (Real.toNNReal G) f (sphere (0 : E) 1)) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E ≤
      (80 / 9) * G ^ 4 / (finrank ℝ E : ℝ) ^ 2 := by
  simpa [Real.coe_toNNReal G hG] using
    integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith hn hf

/-- **Shamir's universal spherical fourth-moment inequality (unrooted explicit metric form).** -/
theorem integral_sub_mean_pow_four_uniformSphereMeasure_le (hn : 1 ≤ finrank ℝ E) {G : ℝ}
    (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ x ∈ sphere (0 : E) 1, ∀ y ∈ sphere (0 : E) 1, |f x - f y| ≤ G * ‖x - y‖) :
    ∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E ≤
      (80 / 9) * G ^ 4 / (finrank ℝ E : ℝ) ^ 2 :=
  integral_sub_mean_pow_four_uniformSphereMeasure_le_of_toNNReal hn hG
    ((lipschitzOnWith_toNNReal_iff hG).mpr hf)

/-- **Shamir's universal spherical fourth-moment inequality (`LipschitzOnWith K` square-root
form).**
For every `1 ≤ Module.finrank ℝ E` and `f : E → ℝ` satisfying
`LipschitzOnWith K f (sphere (0 : E) 1)`,
`√(∫ e, (f e.val - ∫ e', f e'.val ∂μS) ^ 4 ∂μS) ≤ shamirSphereConst * (K : ℝ) ^ 2 / finrank ℝ E`. -/
theorem sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith
    (hn : 1 ≤ finrank ℝ E) {K : ℝ≥0} {f : E → ℝ}
    (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    Real.sqrt (∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E) ≤
      shamirSphereConst * (K : ℝ) ^ 2 / (finrank ℝ E : ℝ) := by
  have hn_pos : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast hn
  have hc : 0 ≤ shamirSphereConst := shamirSphereConst_nonneg
  have hrhs_nonneg : 0 ≤ shamirSphereConst * (K : ℝ) ^ 2 / (finrank ℝ E : ℝ) := by positivity
  have hrhs_sq : (shamirSphereConst * (K : ℝ) ^ 2 / (finrank ℝ E : ℝ)) ^ 2 =
      (80 / 9) * (K : ℝ) ^ 4 / (finrank ℝ E : ℝ) ^ 2 := by
    rw [div_pow, mul_pow, shamirSphereConst_sq]
    ring
  rw [← Real.sqrt_sq hrhs_nonneg, hrhs_sq]
  exact Real.sqrt_le_sqrt
    (integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith hn hf)

/-- **Shamir's universal spherical fourth-moment inequality (global `LipschitzWith K` square-root
form).** -/
theorem sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzWith
    (hn : 1 ≤ finrank ℝ E) {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzWith K f) :
    Real.sqrt (∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E) ≤
      shamirSphereConst * (K : ℝ) ^ 2 / (finrank ℝ E : ℝ) :=
  sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith hn hf.lipschitzOnWith

/-- **Shamir's universal spherical fourth-moment inequality (`Real.toNNReal G` square-root
form).** -/
theorem sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_toNNReal
    (hn : 1 ≤ finrank ℝ E) {G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : LipschitzOnWith (Real.toNNReal G) f (sphere (0 : E) 1)) :
    Real.sqrt (∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E) ≤
      shamirSphereConst * G ^ 2 / (finrank ℝ E : ℝ) := by
  simpa [Real.coe_toNNReal G hG] using
    sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith hn hf

/-- **Shamir's universal spherical fourth-moment inequality (explicit metric square-root form).**
For every `1 ≤ Module.finrank ℝ E`, `0 ≤ G`, and `f : E → ℝ` satisfying
`|f x - f y| ≤ G * ‖x - y‖` for all `x, y ∈ sphere (0 : E) 1`,
`√(∫ e, (f e.val - ∫ e', f e'.val ∂μS) ^ 4 ∂μS) ≤ shamirSphereConst * G ^ 2 / finrank ℝ E`. -/
theorem sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le (hn : 1 ≤ finrank ℝ E) {G : ℝ}
    (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ x ∈ sphere (0 : E) 1, ∀ y ∈ sphere (0 : E) 1, |f x - f y| ≤ G * ‖x - y‖) :
    Real.sqrt (∫ e : sphere (0 : E) 1,
        (f e.val - ∫ e' : sphere (0 : E) 1, f e'.val ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E) ≤
      shamirSphereConst * G ^ 2 / (finrank ℝ E : ℝ) :=
  sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_toNNReal hn hG
    ((lipschitzOnWith_toNNReal_iff hG).mpr hf)

end UniversalFourthMoment

/-! ### 5. Antipodal Symmetric Differences, Shift-and-Scale Bounds, and `HasLaw` Interfaces -/

section SymmetricDifferences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Antipodal two-point spherical difference second-moment bound (`LipschitzOnWith K` form).**
For every `1 ≤ Module.finrank ℝ E` and `f : E → ℝ` satisfying
`LipschitzOnWith K f (sphere (0 : E) 1)`,
`∫ e, (f e.val - f (-e.val)) ^ 2 ∂μS ≤ 4 * shamirSphereConst * (K : ℝ) ^ 2 / finrank ℝ E`. -/
theorem integral_sub_neg_sq_uniformSphereMeasure_le_of_lipschitzOnWith (hn : 1 ≤ finrank ℝ E)
    {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith K f (sphere (0 : E) 1)) :
    ∫ e : sphere (0 : E) 1, (f e.val - f (-e.val)) ^ 2 ∂uniformSphereMeasure E ≤
      4 * shamirSphereConst * (K : ℝ) ^ 2 / (finrank ℝ E : ℝ) := by
  have : Nontrivial E := nontrivial_of_one_le_finrank hn
  set μS := uniformSphereMeasure E
  set m : ℝ := ∫ e' : sphere (0 : E) 1, f e'.val ∂μS
  set u : sphere (0 : E) 1 → ℝ := fun e ↦ f e.val - m
  have hu_cont : Continuous u :=
    (continuous_restrict_sphere_of_lipschitzOnWith hf).sub continuous_const
  have huneg_cont : Continuous (fun e : sphere (0 : E) 1 ↦ u (-e)) := hu_cont.comp continuous_neg
  have hdiff_cont : Continuous (fun e : sphere (0 : E) 1 ↦ (f e.val - f (-e.val)) ^ 2) :=
    ((continuous_restrict_sphere_of_lipschitzOnWith hf).sub
      ((continuous_restrict_sphere_of_lipschitzOnWith hf).comp continuous_neg)).pow 2
  have hpt : ∀ e : sphere (0 : E) 1,
      (f e.val - f (-e.val)) ^ 2 ≤ 2 * (u e) ^ 2 + 2 * (u (-e)) ^ 2 := fun e ↦ by
    have heq : f e.val - f (-e.val) = u e - u (-e) := by
      change f e.val - f (-e.val) = (f e.val - m) - (f ((-e : sphere (0 : E) 1).val) - m)
      have hcoe : ((-e : sphere (0 : E) 1).val : E) = -e.val := rfl
      rw [hcoe]; ring
    rw [heq]; nlinarith [sq_nonneg (u e + u (-e))]
  have hsymm : ∫ e, (u (-e)) ^ 2 ∂μS = ∫ e, (u e) ^ 2 ∂μS :=
    integral_antipodal_uniformSphereMeasure (hu_cont.pow 2)
  have hu2_int : Integrable (fun e ↦ (u e) ^ 2) μS :=
    integrable_sphere_of_continuous (hu_cont.pow 2)
  have huneg2_int : Integrable (fun e ↦ (u (-e)) ^ 2) μS :=
    integrable_sphere_of_continuous (huneg_cont.pow 2)
  have hu4_int : Integrable (fun e ↦ (u e) ^ 4) μS :=
    integrable_sphere_of_continuous (hu_cont.pow 4)
  have h_l2_le_four : ∫ e, (f e.val - f (-e.val)) ^ 2 ∂μS ≤ 4 * ∫ e, (u e) ^ 2 ∂μS := by
    calc ∫ e, (f e.val - f (-e.val)) ^ 2 ∂μS
        ≤ ∫ e, (2 * (u e) ^ 2 + 2 * (u (-e)) ^ 2) ∂μS :=
          integral_mono (integrable_sphere_of_continuous hdiff_cont)
            ((hu2_int.const_mul 2).add (huneg2_int.const_mul 2)) hpt
      _ = 2 * (∫ e, (u e) ^ 2 ∂μS) + 2 * (∫ e, (u (-e)) ^ 2 ∂μS) := by
          rw [integral_add (hu2_int.const_mul 2) (huneg2_int.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ = 4 * ∫ e, (u e) ^ 2 ∂μS := by rw [hsymm]; ring
  have h_u2_le_sqrt : ∫ e, (u e) ^ 2 ∂μS ≤ Real.sqrt (∫ e, (u e) ^ 4 ∂μS) := by
    have hu22_int : Integrable (fun e ↦ ((u e) ^ 2) ^ 2) μS := by
      simpa only [← pow_mul] using hu4_int
    have hcs := sq_integral_le_integral_sq_of_prob hu2_int hu22_int
    have hnonneg : 0 ≤ ∫ e, (u e) ^ 2 ∂μS := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt (by simpa only [← pow_mul] using hcs)
  have hshamir := sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_lipschitzOnWith hn hf
  linarith [show 4 * (shamirSphereConst * (K : ℝ) ^ 2 / (finrank ℝ E : ℝ)) =
    4 * shamirSphereConst * (K : ℝ) ^ 2 / (finrank ℝ E : ℝ) by ring]

/-- **Antipodal two-point spherical difference second-moment bound (explicit metric form).** -/
theorem integral_sub_neg_sq_uniformSphereMeasure_le (hn : 1 ≤ finrank ℝ E) {G : ℝ} (hG : 0 ≤ G)
    {f : E → ℝ} (hf : ∀ x ∈ sphere (0 : E) 1, ∀ y ∈ sphere (0 : E) 1, |f x - f y| ≤ G * ‖x - y‖) :
    ∫ e : sphere (0 : E) 1, (f e.val - f (-e.val)) ^ 2 ∂uniformSphereMeasure E ≤
      4 * shamirSphereConst * G ^ 2 / (finrank ℝ E : ℝ) := by
  simpa [Real.coe_toNNReal G hG] using
    integral_sub_neg_sq_uniformSphereMeasure_le_of_lipschitzOnWith hn
      ((lipschitzOnWith_toNNReal_iff hG).mpr hf)

/-- **Antipodal two-point spherical difference fourth-moment root bound.**
For every `1 ≤ Module.finrank ℝ E`, `0 ≤ G`, and `f : E → ℝ` satisfying
`|f x - f y| ≤ G * ‖x - y‖` on `sphere (0 : E) 1`,
`√(∫ e, (f e.val - f (-e.val)) ^ 4 ∂μS) ≤ 4 * shamirSphereConst * G ^ 2 / finrank ℝ E`. -/
theorem sqrt_integral_sub_neg_pow_four_uniformSphereMeasure_le (hn : 1 ≤ finrank ℝ E) {G : ℝ}
    (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ x ∈ sphere (0 : E) 1, ∀ y ∈ sphere (0 : E) 1, |f x - f y| ≤ G * ‖x - y‖) :
    Real.sqrt (∫ e : sphere (0 : E) 1, (f e.val - f (-e.val)) ^ 4 ∂uniformSphereMeasure E) ≤
      4 * shamirSphereConst * G ^ 2 / (finrank ℝ E : ℝ) := by
  have hlip := (lipschitzOnWith_toNNReal_iff hG).mpr hf
  set μS := uniformSphereMeasure E
  set m : ℝ := ∫ e' : sphere (0 : E) 1, f e'.val ∂μS
  set u : sphere (0 : E) 1 → ℝ := fun e ↦ f e.val - m
  have hu_cont : Continuous u :=
    (continuous_restrict_sphere_of_lipschitzOnWith hlip).sub continuous_const
  have huneg_cont : Continuous (fun e : sphere (0 : E) 1 ↦ u (-e)) := hu_cont.comp continuous_neg
  have hdiff4_cont : Continuous (fun e : sphere (0 : E) 1 ↦ (f e.val - f (-e.val)) ^ 4) :=
    ((continuous_restrict_sphere_of_lipschitzOnWith hlip).sub
      ((continuous_restrict_sphere_of_lipschitzOnWith hlip).comp continuous_neg)).pow 4
  have hpt : ∀ e : sphere (0 : E) 1,
      (f e.val - f (-e.val)) ^ 4 ≤ 8 * (u e) ^ 4 + 8 * (u (-e)) ^ 4 := fun e ↦ by
    have heq : f e.val - f (-e.val) = u e - u (-e) := by
      change f e.val - f (-e.val) = (f e.val - m) - (f ((-e : sphere (0 : E) 1).val) - m)
      have hcoe : ((-e : sphere (0 : E) 1).val : E) = -e.val := rfl
      rw [hcoe]; ring
    rw [heq]
    have h1 : (u e - u (-e)) ^ 2 ≤ 2 * ((u e) ^ 2 + (u (-e)) ^ 2) := by
      nlinarith [sq_nonneg (u e + u (-e))]
    have h2 : ((u e - u (-e)) ^ 2) ^ 2 ≤ (2 * ((u e) ^ 2 + (u (-e)) ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    nlinarith [h2, sq_nonneg ((u e) ^ 2 - (u (-e)) ^ 2)]
  have hsymm : ∫ e, (u (-e)) ^ 4 ∂μS = ∫ e, (u e) ^ 4 ∂μS :=
    integral_antipodal_uniformSphereMeasure (hu_cont.pow 4)
  have hu4_int : Integrable (fun e ↦ (u e) ^ 4) μS :=
    integrable_sphere_of_continuous (hu_cont.pow 4)
  have huneg4_int : Integrable (fun e ↦ (u (-e)) ^ 4) μS :=
    integrable_sphere_of_continuous (huneg_cont.pow 4)
  have h16 : ∫ e, (f e.val - f (-e.val)) ^ 4 ∂μS ≤ 16 * ∫ e, (u e) ^ 4 ∂μS := by
    calc ∫ e, (f e.val - f (-e.val)) ^ 4 ∂μS
        ≤ ∫ e, (8 * (u e) ^ 4 + 8 * (u (-e)) ^ 4) ∂μS :=
          integral_mono (integrable_sphere_of_continuous hdiff4_cont)
            ((hu4_int.const_mul 8).add (huneg4_int.const_mul 8)) hpt
      _ = 8 * (∫ e, (u e) ^ 4 ∂μS) + 8 * (∫ e, (u (-e)) ^ 4 ∂μS) := by
          rw [integral_add (hu4_int.const_mul 8) (huneg4_int.const_mul 8), integral_const_mul,
            integral_const_mul]
      _ = 16 * ∫ e, (u e) ^ 4 ∂μS := by rw [hsymm]; ring
  calc Real.sqrt (∫ e, (f e.val - f (-e.val)) ^ 4 ∂μS)
      ≤ Real.sqrt (16 * ∫ e, (u e) ^ 4 ∂μS) := Real.sqrt_le_sqrt h16
    _ = 4 * Real.sqrt (∫ e, (u e) ^ 4 ∂μS) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    _ ≤ 4 * (shamirSphereConst * G ^ 2 / (finrank ℝ E : ℝ)) := by
        linarith [sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le hn hG hf]
    _ = 4 * shamirSphereConst * G ^ 2 / (finrank ℝ E : ℝ) := by ring

/-- **Local closed-ball shift-and-scale centered fourth-moment bound.**
If `f : E → ℝ` is `G`-Lipschitz on `Metric.closedBall x |δ|` (`0 ≤ G`, `1 ≤ Module.finrank ℝ E`),
then `e ↦ f (x + δ • e.val)` satisfies Shamir's fourth-moment bound with scale `δ ^ 2 * G ^ 2`. -/
theorem sqrt_integral_shift_sub_mean_pow_four_uniformSphereMeasure_le (hn : 1 ≤ finrank ℝ E)
    (x : E) (δ : ℝ) {G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ y ∈ closedBall x |δ|, ∀ z ∈ closedBall x |δ|, |f y - f z| ≤ G * ‖y - z‖) :
    Real.sqrt (∫ e : sphere (0 : E) 1,
        (f (x + δ • e.val) -
          ∫ e' : sphere (0 : E) 1, f (x + δ • e'.val) ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E) ≤
      shamirSphereConst * δ ^ 2 * G ^ 2 / (finrank ℝ E : ℝ) := by
  have hb := sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le_of_toNNReal hn
    (mul_nonneg (abs_nonneg δ) hG) (lipschitzOnWith_shift_smul_sphere hG hf)
  have hsq : shamirSphereConst * (|δ| * G) ^ 2 / (finrank ℝ E : ℝ) =
      shamirSphereConst * δ ^ 2 * G ^ 2 / (finrank ℝ E : ℝ) := by rw [mul_pow, sq_abs]; ring
  rwa [hsq] at hb

/-- **Local closed-ball shift-and-scale symmetric difference second-moment bound.**
If `f : E → ℝ` satisfies `|f y - f z| ≤ G * ‖y - z‖` for all `y, z ∈ Metric.closedBall x |δ|`
(`0 ≤ G`, `1 ≤ Module.finrank ℝ E`), then
`∫ e, (f (x + δ • e.val) - f (x - δ • e.val)) ^ 2 ∂μS ≤ 4 * shamirSphereConst * δ ^ 2 * G ^ 2 / n`.
-/
theorem integral_shift_sub_sq_uniformSphereMeasure_le (hn : 1 ≤ finrank ℝ E) (x : E) (δ : ℝ)
    {G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ y ∈ closedBall x |δ|, ∀ z ∈ closedBall x |δ|, |f y - f z| ≤ G * ‖y - z‖) :
    ∫ e : sphere (0 : E) 1, (f (x + δ • e.val) - f (x - δ • e.val)) ^ 2 ∂uniformSphereMeasure E ≤
      4 * shamirSphereConst * δ ^ 2 * G ^ 2 / (finrank ℝ E : ℝ) := by
  have hb := integral_sub_neg_sq_uniformSphereMeasure_le_of_lipschitzOnWith hn
    (lipschitzOnWith_shift_smul_sphere hG hf)
  rw [Real.coe_toNNReal (|δ| * G) (mul_nonneg (abs_nonneg δ) hG)] at hb
  have hfun : (fun e : sphere (0 : E) 1 ↦ (f (x + δ • e.val) - f (x + δ • (-e.val))) ^ 2) =
      fun e ↦ (f (x + δ • e.val) - f (x - δ • e.val)) ^ 2 := by
    ext e; rw [smul_neg, ← sub_eq_add_neg]
  have hsq : 4 * shamirSphereConst * (|δ| * G) ^ 2 / (finrank ℝ E : ℝ) =
      4 * shamirSphereConst * δ ^ 2 * G ^ 2 / (finrank ℝ E : ℝ) := by rw [mul_pow, sq_abs]; ring
  rwa [hfun, hsq] at hb

/-- `LipschitzOnWith` form of `integral_shift_sub_sq_uniformSphereMeasure_le` on
`Metric.closedBall x |δ|`. -/
theorem integral_shift_sub_sq_uniformSphereMeasure_le_of_lipschitzOnWith (hn : 1 ≤ finrank ℝ E)
    (x : E) (δ : ℝ) {G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : LipschitzOnWith (Real.toNNReal G) f (closedBall x |δ|)) :
    ∫ e : sphere (0 : E) 1, (f (x + δ • e.val) - f (x - δ • e.val)) ^ 2 ∂uniformSphereMeasure E ≤
      4 * shamirSphereConst * δ ^ 2 * G ^ 2 / (finrank ℝ E : ℝ) :=
  integral_shift_sub_sq_uniformSphereMeasure_le hn x δ hG
    ((lipschitzOnWith_toNNReal_iff hG).mp hf)

end SymmetricDifferences

section HasLawInterfaces

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → sphere (0 : E) 1}

private lemma HasLaw.integral_sphere_comp (hX : HasLaw X (uniformSphereMeasure E) P)
    {g : sphere (0 : E) 1 → ℝ} (hg : Continuous g) :
    ∫ ω, g (X ω) ∂P = ∫ e, g e ∂uniformSphereMeasure E := by
  have hm := integral_map hX.aemeasurable (by rw [hX.map_eq]; exact hg.aestronglyMeasurable)
  rw [hX.map_eq] at hm
  exact hm.symm

/-- **Unrooted spherical fourth-moment bound for a random unit vector `X` with uniform law.** -/
theorem HasLaw.integral_sub_mean_pow_four_le (hX : HasLaw X (uniformSphereMeasure E) P)
    (hn : 1 ≤ finrank ℝ E) {G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ x ∈ sphere (0 : E) 1, ∀ y ∈ sphere (0 : E) 1, |f x - f y| ≤ G * ‖x - y‖) :
    ∫ ω, (f (X ω).val - ∫ ω', f (X ω').val ∂P) ^ 4 ∂P ≤
      (80 / 9) * G ^ 4 / (finrank ℝ E : ℝ) ^ 2 := by
  have hf_cont := continuous_restrict_sphere_of_lipschitzOnWith
    ((lipschitzOnWith_toNNReal_iff hG).mpr hf)
  rw [hX.integral_sphere_comp (g := fun e' : sphere (0 : E) 1 ↦ f e'.val) hf_cont,
    hX.integral_sphere_comp
      (g := fun e : sphere (0 : E) 1 ↦ (f e.val - ∫ e', f e'.val ∂uniformSphereMeasure E) ^ 4)
      ((hf_cont.sub continuous_const).pow 4)]
  exact integral_sub_mean_pow_four_uniformSphereMeasure_le hn hG hf

/-- **Shamir's fourth-moment inequality for a random unit vector `X` with uniform law
(explicit metric form).** -/
theorem HasLaw.sqrt_integral_sub_mean_pow_four_le (hX : HasLaw X (uniformSphereMeasure E) P)
    (hn : 1 ≤ finrank ℝ E) {G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ x ∈ sphere (0 : E) 1, ∀ y ∈ sphere (0 : E) 1, |f x - f y| ≤ G * ‖x - y‖) :
    Real.sqrt (∫ ω, (f (X ω).val - ∫ ω', f (X ω').val ∂P) ^ 4 ∂P) ≤
      shamirSphereConst * G ^ 2 / (finrank ℝ E : ℝ) := by
  have hf_cont := continuous_restrict_sphere_of_lipschitzOnWith
    ((lipschitzOnWith_toNNReal_iff hG).mpr hf)
  rw [hX.integral_sphere_comp (g := fun e' : sphere (0 : E) 1 ↦ f e'.val) hf_cont,
    hX.integral_sphere_comp
      (g := fun e : sphere (0 : E) 1 ↦ (f e.val - ∫ e', f e'.val ∂uniformSphereMeasure E) ^ 4)
      ((hf_cont.sub continuous_const).pow 4)]
  exact sqrt_integral_sub_mean_pow_four_uniformSphereMeasure_le hn hG hf

/-- **Shamir's fourth-moment inequality for a random unit vector `X` with uniform law
(`LipschitzOnWith` form).** -/
theorem HasLaw.sqrt_integral_sub_mean_pow_four_le_of_lipschitzOnWith
    (hX : HasLaw X (uniformSphereMeasure E) P) (hn : 1 ≤ finrank ℝ E) {G : ℝ} (hG : 0 ≤ G)
    {f : E → ℝ} (hf : LipschitzOnWith (Real.toNNReal G) f (sphere (0 : E) 1)) :
    Real.sqrt (∫ ω, (f (X ω).val - ∫ ω', f (X ω').val ∂P) ^ 4 ∂P) ≤
      shamirSphereConst * G ^ 2 / (finrank ℝ E : ℝ) :=
  hX.sqrt_integral_sub_mean_pow_four_le hn hG ((lipschitzOnWith_toNNReal_iff hG).mp hf)

/-- **Antipodal difference second-moment bound for a random unit vector `X` with uniform law.** -/
theorem HasLaw.integral_sub_neg_sq_le (hX : HasLaw X (uniformSphereMeasure E) P)
    (hn : 1 ≤ finrank ℝ E) {G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ x ∈ sphere (0 : E) 1, ∀ y ∈ sphere (0 : E) 1, |f x - f y| ≤ G * ‖x - y‖) :
    ∫ ω, (f (X ω).val - f (-(X ω).val)) ^ 2 ∂P ≤
      4 * shamirSphereConst * G ^ 2 / (finrank ℝ E : ℝ) := by
  have hf_cont := continuous_restrict_sphere_of_lipschitzOnWith
    ((lipschitzOnWith_toNNReal_iff hG).mpr hf)
  have hdiff_cont : Continuous (fun e : sphere (0 : E) 1 ↦ (f e.val - f (-e.val)) ^ 2) :=
    (hf_cont.sub (hf_cont.comp continuous_neg)).pow 2
  rw [hX.integral_sphere_comp
    (g := fun e : sphere (0 : E) 1 ↦ (f e.val - f (-e.val)) ^ 2) hdiff_cont]
  exact integral_sub_neg_sq_uniformSphereMeasure_le hn hG hf

/-- **Local closed-ball shift-and-scale second-moment bound for a random unit vector `X` with
uniform law.** -/
theorem HasLaw.integral_shift_sub_sq_le (hX : HasLaw X (uniformSphereMeasure E) P)
    (hn : 1 ≤ finrank ℝ E) (x : E) (δ : ℝ) {G : ℝ} (hG : 0 ≤ G) {f : E → ℝ}
    (hf : ∀ y ∈ closedBall x |δ|, ∀ z ∈ closedBall x |δ|, |f y - f z| ≤ G * ‖y - z‖) :
    ∫ ω, (f (x + δ • (X ω).val) - f (x - δ • (X ω).val)) ^ 2 ∂P ≤
      4 * shamirSphereConst * δ ^ 2 * G ^ 2 / (finrank ℝ E : ℝ) := by
  have hh_cont := continuous_restrict_sphere_of_lipschitzOnWith
    (lipschitzOnWith_shift_smul_sphere hG hf)
  have hdiff_cont :
      Continuous (fun e : sphere (0 : E) 1 ↦ (f (x + δ • e.val) - f (x - δ • e.val)) ^ 2) := by
    have heq : (fun e : sphere (0 : E) 1 ↦ (f (x + δ • e.val) - f (x - δ • e.val)) ^ 2) =
        fun e : sphere (0 : E) 1 ↦ (f (x + δ • e.val) - f (x + δ • (-e).val)) ^ 2 := by
      ext e; change _ = (f (x + δ • e.val) - f (x + δ • (-e.val))) ^ 2
      rw [smul_neg, ← sub_eq_add_neg]
    rw [heq]; exact (hh_cont.sub (hh_cont.comp continuous_neg)).pow 2
  rw [hX.integral_sphere_comp
    (g := fun e : sphere (0 : E) 1 ↦ (f (x + δ • e.val) - f (x - δ • e.val)) ^ 2) hdiff_cont]
  exact integral_shift_sub_sq_uniformSphereMeasure_le hn x δ hG hf

/-- `LipschitzOnWith` form of `HasLaw.integral_shift_sub_sq_le` on `Metric.closedBall x |δ|`. -/
theorem HasLaw.integral_shift_sub_sq_le_of_lipschitzOnWith
    (hX : HasLaw X (uniformSphereMeasure E) P) (hn : 1 ≤ finrank ℝ E) (x : E) (δ : ℝ) {G : ℝ}
    (hG : 0 ≤ G) {f : E → ℝ} (hf : LipschitzOnWith (Real.toNNReal G) f (closedBall x |δ|)) :
    ∫ ω, (f (x + δ • (X ω).val) - f (x - δ • (X ω).val)) ^ 2 ∂P ≤
      4 * shamirSphereConst * δ ^ 2 * G ^ 2 / (finrank ℝ E : ℝ) :=
  hX.integral_shift_sub_sq_le hn x δ hG ((lipschitzOnWith_toNNReal_iff hG).mp hf)

end HasLawInterfaces

/-! ### 6. Explicit Witnesses and Dimension-Scaling Sharpness -/

section SharpnessWitnesses

private lemma lipschitzWith_coord_mul {ι : Type*} [Fintype ι] (i : ι) {G : ℝ} (hG : 0 ≤ G) :
    LipschitzWith (Real.toNNReal G) (fun x : EuclideanSpace ℝ ι ↦ G * x i) := by
  rw [lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal G hG]
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  have hcoord : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  calc |G * x i - G * y i| = G * |x i - y i| := by rw [← mul_sub, abs_mul, abs_of_nonneg hG]
    _ ≤ G * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord hG

/-- **One-dimensional antipodal linear witness (`EuclideanSpace ℝ (Fin 1)`).**
For every `0 ≤ G`, the linear coordinate map `f x = G * x 0` on `EuclideanSpace ℝ (Fin 1)` is
globally `G`-Lipschitz and achieves exact centered fourth moment `G ^ 4` and square-rooted fourth
moment `G ^ 2` under `uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))`. -/
theorem sqrt_integral_sub_mean_pow_four_fin_one_coord {G : ℝ} (hG : 0 ≤ G) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ G * x 0
    let μS := uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
    LipschitzWith (Real.toNNReal G) f ∧
      ∫ e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          (f e.val - ∫ e', f e'.val ∂μS) ^ 4 ∂μS = G ^ 4 ∧
      Real.sqrt (∫ e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        (f e.val - ∫ e', f e'.val ∂μS) ^ 4 ∂μS) = G ^ 2 := by
  intro f μS
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have hm4 : ∫ e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, (f e.val - ∫ e', f e'.val ∂μS) ^ 4 ∂μS =
      G ^ 4 := by
    rw [integral_sub_mean_pow_four_uniformSphereMeasure_of_finrank_eq_one hdim e₀ f]
    have he₀ : f e₀.val = G := by simp [f, e₀]
    have hne₀ : f (-e₀.val) = -G := by simp [f, e₀]
    rw [he₀, hne₀]; ring
  refine ⟨lipschitzWith_coord_mul 0 hG, hm4, ?_⟩
  rw [hm4, show G ^ 4 = (G ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg G)]

/-- **Universal constant lower bound (`1 ≤ c`).**
Any constant `c : ℝ` bounding the square-rooted spherical fourth moment on
`EuclideanSpace ℝ (Fin 1)` for all `1`-Lipschitz observables by
`c / finrank ℝ (EuclideanSpace ℝ (Fin 1))` satisfies `1 ≤ c`. -/
theorem one_le_of_forall_sqrt_integral_sub_mean_pow_four_le {c : ℝ}
    (hc : ∀ f : EuclideanSpace ℝ (Fin 1) → ℝ, LipschitzWith 1 f →
      Real.sqrt (∫ e : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          (f e.val - ∫ e', f e'.val ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) ^ 4
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))) ≤
        c / (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ)) :
    1 ≤ c := by
  obtain ⟨hlip, -, hsqrt⟩ := sqrt_integral_sub_mean_pow_four_fin_one_coord (G := 1) zero_le_one
  have hlip1 : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) * x 0) := by
    rwa [Real.toNNReal_one] at hlip
  have hbound := hc _ hlip1
  have hdim : (finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) = 1 := by simp
  rw [hsqrt, hdim, div_one, one_pow] at hbound
  exact hbound

/-- **Exact fourth moment of linear observables in dimension `3` via Archimedes' theorem.**
In any `3`-dimensional real inner product space (`Module.finrank ℝ E = 3`), for every `v : E`,
`√(∫ e, (⟪v, e.val⟫ - ∫ e', ⟪v, e'.val⟫ ∂μS) ^ 4 ∂μS) = ‖v‖ ^ 2 / √5`. -/
theorem sqrt_integral_sub_mean_pow_four_inner_of_finrank_eq_three {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (hdim : finrank ℝ E = 3) (v : E) :
    Real.sqrt (∫ e : sphere (0 : E) 1,
        (⟪v, e.val⟫_ℝ - ∫ e' : sphere (0 : E) 1, ⟪v, e'.val⟫_ℝ ∂uniformSphereMeasure E) ^ 4
        ∂uniformSphereMeasure E) =
      ‖v‖ ^ 2 / Real.sqrt 5 := by
  set μS := uniformSphereMeasure E
  have hmean : ∫ e' : sphere (0 : E) 1, ⟪v, e'.val⟫_ℝ ∂μS = 0 := by
    rw [integral_inner ((memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
      integral_coe_uniformSphereMeasure, inner_zero_right]
  rw [hmean]
  simp only [sub_zero]
  by_cases hv : v = 0
  · simp [hv]
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hm4_u := integral_pow_four_eq_of_Icc_neg_one_one
    (isUniform_inner_uniformSphereMeasure_of_finrank_eq_three hdim hu_norm)
  have hpt : (fun e : sphere (0 : E) 1 ↦ ⟪v, e.val⟫_ℝ ^ 4) =
      fun e ↦ ‖v‖ ^ 4 * ⟪u, e.val⟫_ℝ ^ 4 := by
    ext e
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
    conv_lhs => rw [hv_eq]
    rw [real_inner_smul_left, mul_pow]
  rw [hpt, integral_const_mul, hm4_u,
    show ‖v‖ ^ 4 * (1 / 5 : ℝ) = (‖v‖ ^ 2) ^ 2 / 5 by ring, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg ‖v‖)]

/-- Numerical sharpness lower bound `1.34 = 67 / 50 < 3 / √5` for the three-dimensional linear
witness constant. -/
theorem one_point_three_four_lt_three_div_sqrt_five : (67 / 50 : ℝ) < 3 / Real.sqrt 5 := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hs5]
  have hlt : ((67 / 50 : ℝ) * Real.sqrt 5) ^ 2 < 3 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 67 / 50) hs5.le]

/-- **Three-dimensional linear coordinate witness (`EuclideanSpace ℝ (Fin 3)`).**
For every `0 ≤ G`, the coordinate observable `f x = G * x 0` on `EuclideanSpace ℝ (Fin 3)` is
globally `G`-Lipschitz and achieves square-rooted centered fourth moment
`(3 / √5) * G ^ 2 / finrank ℝ (EuclideanSpace ℝ (Fin 3))`, certifying optimal `G ^ 2 / n`
dimension scaling. -/
theorem sqrt_integral_sub_mean_pow_four_fin_three_coord {G : ℝ} (hG : 0 ≤ G) :
    let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ G * x 0
    let μS := uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
    LipschitzWith (Real.toNNReal G) f ∧
      Real.sqrt (∫ e : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (f e.val - ∫ e', f e'.val ∂μS) ^ 4 ∂μS) =
        (3 / Real.sqrt 5) * G ^ 2 / (finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) := by
  intro f μS
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  let v : EuclideanSpace ℝ (Fin 3) := G • EuclideanSpace.single 0 1
  have hf_eq : ∀ x : EuclideanSpace ℝ (Fin 3), f x = ⟪v, x⟫_ℝ := fun x ↦ by
    simp [f, v, real_inner_smul_left, EuclideanSpace.inner_single_left]
  have hv_norm : ‖v‖ = G := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hG]; simp
  refine ⟨lipschitzWith_coord_mul 0 hG, ?_⟩
  simp_rw [hf_eq]
  rw [sqrt_integral_sub_mean_pow_four_inner_of_finrank_eq_three hdim v, hv_norm, hdim]
  push_cast
  ring

end SharpnessWitnesses

end ProbabilityTheory

end
