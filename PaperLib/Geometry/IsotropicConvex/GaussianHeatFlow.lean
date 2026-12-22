module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Heat Semigroup, Heat Equation, and 1D Variational Inequalities

Coordinate-free (under standard Lean axioms) theory of the Gaussian heat semigroup
$(P_s f)(x) = \int_E f(x + \sqrt{s}\,y)\,\mathrm{d}\gamma(y)$ on finite-dimensional real inner
product spaces $E$, together with its 1D Gaussian-density and variational-inequality theory:
algebraic API, affine/quadratic moments, 1D `gaussianReal`/`gaussianPDFReal` bridges, short-time
continuity at $s = 0^+$, multivariate gradient/Laplacian heat equation and compact set-integral
differentiation under linear growth, and 1D piecewise-$C^2$ discounted variational inequalities.

## Main declarations

- **Semigroup & moments (`ProbabilityTheory`)**: `gaussianHeatSemigroup`, `_def`, `_of_nonpos`,
  `_zero`, `_const`, `_smul`, `_neg`, `_add`, `_mono`, `_const_add_inner`, `_norm_sq`.
- **1D bridges & continuity (`ProbabilityTheory`)**: `gaussianHeatSemigroup_const_mul`,
  `_eq_integral_standard`, `_eq_integral_add`, `_eq_integral_gaussianReal`, `_of_pos`, `_id`,
  `_sq`, `_mul_sq`, `integrable_gaussianReal_of_quad_bound`,
  `integrable_gaussianPDFReal_mul_of_quad_bound`, `tendsto_gaussianHeatSemigroup_zero`,
  `continuous_gaussianHeatSemigroup`.
- **Multivariate heat equation (`ProbabilityTheory`)**:
  `gaussianHeatSemigroup_eq_integral_mul_exp`, `hasGradientAt_gaussianHeatSemigroup`,
  `contDiff_one_gradient_gaussianHeatSemigroup`, `hasDerivAt_gaussianHeatSemigroup_time`,
  `hasDerivAt_setIntegral_gaussianHeatSemigroup`.
- **1D PDE & variational inequalities (`ProbabilityTheory`)**: `hasDerivAt_gaussianPDFReal_space`,
  `hasDerivAt_gaussianPDFReal_space_deriv`, `hasDerivAt_gaussianPDFReal_time`,
  `hasDerivAt_gaussianHeatSemigroup`, `deriv_gaussianHeatSemigroup_ge_of_variational_ineq`,
  `discounted_gaussianHeatSemigroup_sub_ge`, `discounted_gaussianHeatSemigroup_sub_ge_quad`.

## References

- D. Bakry and M. Émery (1985), *Diffusions hypercontractives*, Séminaire de probabilités XIX,
  Lecture Notes in Math. 1123, Springer, pp. 177–206.
- V. I. Bogachev (2007), *Measure Theory*, Vols. I–II, Springer.
- I. Karatzas and S. E. Shreve (1984), *Connections between optimal stopping and singular
  stochastic control I*, SIAM J. Control Optim. 22, 856–877; and *Methods of Mathematical
  Finance* (1998), Applications of Mathematics 39, Springer.
- M. Ledoux (2005), *The Concentration of Measure Phenomenon*, Math. Surveys Monogr. 89, AMS.
- G. Peskir and A. Shiryaev (2006), *Optimal Stopping and Free-Boundary Problems*, Birkhäuser.
* Pierre Bizeul, *Optimal MM* bounds for convex bodies*, arXiv:2607.29458 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Semigroup Definition and Basic Algebraic API -/

section HeatSemigroupBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The Gaussian heat semigroup $(P_s f)(x) = \int_E f(x + \sqrt{s}\,y)\,\mathrm{d}\gamma(y)$
with respect to the standard Gaussian measure `ProbabilityTheory.stdGaussian E`. -/
@[expose]
noncomputable def gaussianHeatSemigroup (s : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f (x + Real.sqrt s • y) ∂(stdGaussian E)

/-- Definitional unfolding of `ProbabilityTheory.gaussianHeatSemigroup`. -/
theorem gaussianHeatSemigroup_def (s : ℝ) (f : E → ℝ) (x : E) :
    gaussianHeatSemigroup s f x = ∫ y, f (x + Real.sqrt s • y) ∂(stdGaussian E) :=
  rfl

/-- For nonpositive time `s ≤ 0`, `Real.sqrt s = 0` so `gaussianHeatSemigroup s f x = f x`. -/
theorem gaussianHeatSemigroup_of_nonpos {s : ℝ} (hs : s ≤ 0) (f : E → ℝ) (x : E) :
    gaussianHeatSemigroup s f x = f x := by
  simp [gaussianHeatSemigroup, Real.sqrt_eq_zero_of_nonpos hs]

/-- At time `s = 0`, the Gaussian heat semigroup is the identity operator. -/
@[simp, grind =]
theorem gaussianHeatSemigroup_zero (f : E → ℝ) (x : E) :
    gaussianHeatSemigroup 0 f x = f x :=
  gaussianHeatSemigroup_of_nonpos le_rfl f x

/-- Constant functions are fixed by `ProbabilityTheory.gaussianHeatSemigroup`. -/
@[simp]
theorem gaussianHeatSemigroup_const (s : ℝ) (c : ℝ) (x : E) :
    gaussianHeatSemigroup s (fun _ ↦ c) x = c := by
  simp [gaussianHeatSemigroup]

/-- Scalar homogeneity of `ProbabilityTheory.gaussianHeatSemigroup`. -/
@[simp]
theorem gaussianHeatSemigroup_smul (s : ℝ) (c : ℝ) (f : E → ℝ) (x : E) :
    gaussianHeatSemigroup s (fun z ↦ c * f z) x = c * gaussianHeatSemigroup s f x := by
  simp [gaussianHeatSemigroup, integral_const_mul]

/-- Negating the observable negates `ProbabilityTheory.gaussianHeatSemigroup`. -/
theorem gaussianHeatSemigroup_neg (s : ℝ) (f : E → ℝ) (x : E) :
    gaussianHeatSemigroup s (fun z ↦ -f z) x = -gaussianHeatSemigroup s f x := by
  simpa using gaussianHeatSemigroup_smul s (-1) f x

/-- Additivity of `ProbabilityTheory.gaussianHeatSemigroup` on integrable observables. -/
theorem gaussianHeatSemigroup_add {s : ℝ} {f g : E → ℝ} {x : E}
    (hf : Integrable (fun y ↦ f (x + Real.sqrt s • y)) (stdGaussian E))
    (hg : Integrable (fun y ↦ g (x + Real.sqrt s • y)) (stdGaussian E)) :
    gaussianHeatSemigroup s (fun z ↦ f z + g z) x =
      gaussianHeatSemigroup s f x + gaussianHeatSemigroup s g x :=
  integral_add hf hg

/-- Pointwise monotonicity of `ProbabilityTheory.gaussianHeatSemigroup`. -/
theorem gaussianHeatSemigroup_mono {s : ℝ} {f g : E → ℝ} {x : E}
    (hf : Integrable (fun y ↦ f (x + Real.sqrt s • y)) (stdGaussian E))
    (hg : Integrable (fun y ↦ g (x + Real.sqrt s • y)) (stdGaussian E))
    (hfg : ∀ z, f z ≤ g z) :
    gaussianHeatSemigroup s f x ≤ gaussianHeatSemigroup s g x :=
  integral_mono hf hg fun _ ↦ hfg _

end HeatSemigroupBasic

section HeatSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Affine functions `x ↦ c + ⟪v, x⟫` are harmonic and hence fixed by the Gaussian heat
semigroup. -/
theorem gaussianHeatSemigroup_const_add_inner (s : ℝ) (c : ℝ) (v x : E) :
    gaussianHeatSemigroup s (fun z ↦ c + ⟪v, z⟫) x = c + ⟪v, x⟫ := by
  have hint : Integrable (fun y : E ↦ ⟪v, Real.sqrt s • y⟫) (stdGaussian E) := by
    have h1 : Integrable (fun y : E ↦ ⟪v, y⟫) (stdGaussian E) :=
      (InnerProductSpace.toDual ℝ E v).integrable_comp IsGaussian.integrable_id
    simpa [real_inner_smul_right] using h1.const_mul (Real.sqrt s)
  have hzero : ∫ y : E, ⟪v, Real.sqrt s • y⟫ ∂(stdGaussian E) = 0 := by
    simp_rw [real_inner_smul_right, integral_const_mul]
    rw [show (∫ y : E, ⟪v, y⟫ ∂(stdGaussian E)) = 0 from by
      simpa using integral_strongDual_stdGaussian (InnerProductSpace.toDual ℝ E v), mul_zero]
  rw [gaussianHeatSemigroup]
  simp_rw [inner_add_right, ← add_assoc]
  rw [integral_add (integrable_const _) hint, integral_const, hzero]; simp

private lemma integral_norm_sq_stdGaussian_eq_finrank :
    ∫ y : E, ‖y‖ ^ 2 ∂(stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      ∫ y : E, ⟪b i, y⟫ ^ 2 ∂(stdGaussian E) = 1 := fun i ↦ by
    have hv := variance_dual_stdGaussian (InnerProductSpace.toDual ℝ E (b i))
    rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at hv
    simpa [InnerProductSpace.toDual_apply_apply] using hv
  have hint : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun y : E ↦ ⟪b i, y⟫ ^ 2) (stdGaussian E) := fun i ↦ by
    have hm : MemLp (InnerProductSpace.toDual ℝ E (b i)) 2 (stdGaussian E) :=
      (InnerProductSpace.toDual ℝ E (b i)).comp_memLp' (IsGaussian.memLp_two_id (μ :=
        stdGaussian E))
    simpa [InnerProductSpace.toDual_apply_apply] using hm.integrable_sq
  have hsum : (fun y : E ↦ ‖y‖ ^ 2) =
      fun y ↦ ∑ i : Fin (Module.finrank ℝ E), ⟪b i, y⟫ ^ 2 := by
    ext y; simpa only [real_inner_comm (b _)] using (b.sum_sq_inner_left y).symm
  rw [hsum, integral_finsetSum _ fun i _ ↦ hint i]; simp [hterm]

/-- Evaluation of `ProbabilityTheory.gaussianHeatSemigroup` on the squared norm `z ↦ ‖z‖ ^ 2`
for `0 ≤ s`. -/
theorem gaussianHeatSemigroup_norm_sq {s : ℝ} (hs : 0 ≤ s) (x : E) :
    gaussianHeatSemigroup s (fun z ↦ ‖z‖ ^ 2) x = ‖x‖ ^ 2 + s * (Module.finrank ℝ E : ℝ) := by
  have h1 : Integrable (fun _ : E ↦ ‖x‖ ^ 2) (stdGaussian E) := integrable_const _
  have h2 : Integrable (fun y : E ↦ 2 * ⟪x, √s • y⟫) (stdGaussian E) := by
    simpa [real_inner_smul_right, mul_assoc] using
      ((InnerProductSpace.toDual ℝ E x).integrable_comp
        (IsGaussian.integrable_id (μ := stdGaussian E))).const_mul (2 * √s)
  have h12 : Integrable (fun y : E ↦ ‖x‖ ^ 2 + 2 * ⟪x, √s • y⟫) (stdGaussian E) := h1.add h2
  have h3 : Integrable (fun y : E ↦ ‖√s • y‖ ^ 2) (stdGaussian E) := by
    have hm : MemLp (fun y : E ↦ ‖y‖) 2 (stdGaussian E) := IsGaussian.memLp_two_id.norm
    simpa [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg s), mul_pow,
      Real.sq_sqrt hs] using hm.integrable_sq.const_mul s
  have hzero : ∫ y : E, 2 * ⟪x, √s • y⟫ ∂(stdGaussian E) = 0 := by
    simp_rw [real_inner_smul_right, ← mul_assoc, integral_const_mul]
    rw [show (∫ y : E, ⟪x, y⟫ ∂(stdGaussian E)) = 0 from by
      simpa using integral_strongDual_stdGaussian (InnerProductSpace.toDual ℝ E x), mul_zero]
  have hsq : ∫ y : E, ‖√s • y‖ ^ 2 ∂(stdGaussian E) = s * (Module.finrank ℝ E : ℝ) := by
    simp_rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg s), mul_pow, Real.sq_sqrt hs,
      integral_const_mul, integral_norm_sq_stdGaussian_eq_finrank]
  rw [gaussianHeatSemigroup_def,
    show (fun y : E ↦ ‖x + √s • y‖ ^ 2) = fun y ↦ (‖x‖ ^ 2 + 2 * ⟪x, √s • y⟫) + ‖√s • y‖ ^ 2
      from funext fun y ↦ norm_add_sq_real x (√s • y),
    integral_add h12 h3, integral_add h1 h2, integral_const, hzero, hsq]
  simp

/-! #### Private Gaussian kernel and analytic helpers -/

private noncomputable def heatKernel (s : ℝ) (u : E) : ℝ :=
  (2 * π * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (2 * s))

private noncomputable def heatHessOp (s : ℝ) (u : E) : E →L[ℝ] E :=
  (innerSL ℝ u).smulRight ((s ^ 2)⁻¹ • u) - s⁻¹ • ContinuousLinearMap.id ℝ E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private noncomputable def heatDomConst (a b R C S0 : ℝ) : ℝ :=
  S0 * ((2 * π * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (R ^ 2 / (2 * b))) *
    (C * (2 + 4 * R + 2 * R ^ 2 + 2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma heatKernel_nonneg {s : ℝ} (_hs : 0 < s) (u : E) : 0 ≤ heatKernel s u := by
  unfold heatKernel; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_heatKernel (s : ℝ) : Continuous (heatKernel (E := E) s) := by
  unfold heatKernel; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_heatHessOp (s : ℝ) : Continuous (heatHessOp (E := E) s) :=
  (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂).comp
    ((innerSL ℝ).continuous.prodMk (continuous_const.smul continuous_id))).sub continuous_const

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma norm_le_add_one_of_mem_ball {x₀ x : E} (hx : x ∈ Metric.ball x₀ 1) :
    ‖x‖ ≤ ‖x₀‖ + 1 := by
  have hdist : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  linarith [norm_add_le (x - x₀) x₀, show ‖(x - x₀) + x₀‖ = ‖x‖ by rw [sub_add_cancel]]

private lemma ball_half_subset_Icc {s : ℝ} :
    Metric.ball s (s / 2) ⊆ Icc (s / 2) (3 * s / 2) := fun _ ht ↦ by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; exact ⟨by linarith, by linarith⟩

private lemma integrable_norm_pow_mul_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Integrable (fun z : E ↦ ‖z‖ ^ k * Real.exp (-α * ‖z‖ ^ 2)) volume := by
  have hhalf : Integrable (fun y : E ↦ ‖y‖ ^ k * Real.exp (-‖y‖ ^ 2 / 2)) volume := by
    have hmem : Integrable (fun y : E ↦ ‖y‖ ^ k) (stdGaussian E) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact (IsGaussian.memLp_id (stdGaussian E) k (by simp)).integrable_norm_pow hk.ne'
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
      integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hmem
    have hc : 0 < (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by positivity
    have h1 : Integrable (fun y : E ↦ (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (‖y‖ ^ k * Real.exp (-‖y‖ ^ 2 / 2))) volume := hmem.congr (ae_of_all _ fun y ↦ by
      have hnn : 0 ≤ (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / 2) := by
        positivity
      dsimp only; rw [ENNReal.toReal_ofReal hnn]; ring)
    simpa [inv_mul_cancel_left₀ hc.ne'] using
      h1.const_mul ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2))⁻¹
  let c : ℝ := √(2 * α)
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hbase := (integrable_comp_smul_iff (volume : Measure E)
    (fun y : E ↦ ‖y‖ ^ k * Real.exp (-‖y‖ ^ 2 / 2)) hc.ne').mpr hhalf
  have hscale : Integrable (fun z : E ↦ c ^ k * (‖z‖ ^ k * Real.exp (-α * ‖z‖ ^ 2))) volume :=
    hbase.congr (ae_of_all _ fun z ↦ by
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * α),
        show -(2 * α * ‖z‖ ^ 2) / 2 = -α * ‖z‖ ^ 2 by ring, mul_assoc])
  simpa [inv_mul_cancel_left₀ (pow_pos hc k).ne'] using hscale.const_mul (c ^ k)⁻¹

private lemma integrable_heatDom {α : ℝ} (hα : 0 < α) (C0 : ℝ) :
    Integrable (fun z : E ↦ C0 * ((1 + ‖z‖ ^ 3) * Real.exp (-α * ‖z‖ ^ 2))) volume := by
  have h0 : Integrable (fun z : E ↦ Real.exp (-α * ‖z‖ ^ 2)) volume := by
    simpa using integrable_norm_pow_mul_exp_neg_mul_sq (E := E) hα 0
  exact ((h0.add (integrable_norm_pow_mul_exp_neg_mul_sq (E := E) hα 3)).congr
    (ae_of_all _ fun z ↦ by dsimp only [Pi.add_apply]; ring)).const_mul C0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma heatKernel_le_of_mem_Icc {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {t : ℝ} (ht : t ∈ Icc a b) {x z : E} (hx : ‖x‖ ≤ R) :
    heatKernel t (z - x) ≤
      (2 * π * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (R ^ 2 / (2 * b)) *
        Real.exp (-(1 / (4 * b)) * ‖z‖ ^ 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hcoef : (2 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤
      (2 * π * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, ht.1])
      (by linarith [show (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) from Nat.cast_nonneg _])
  have hnorm_sq : (1 / 2 : ℝ) * ‖z‖ ^ 2 - R ^ 2 ≤ ‖z - x‖ ^ 2 := by
    have htri : ‖z‖ ≤ ‖z - x‖ + R := by
      linarith [show ‖z‖ ≤ ‖z - x‖ + ‖x‖ by simpa [sub_add_cancel] using norm_add_le (z - x) x]
    nlinarith [sq_nonneg (‖z - x‖ - R), norm_nonneg z, norm_nonneg (z - x)]
  have hexp_arg : -‖z - x‖ ^ 2 / (2 * t) ≤ R ^ 2 / (2 * b) + -(1 / (4 * b)) * ‖z‖ ^ 2 := by
    have h1 : -‖z - x‖ ^ 2 / (2 * t) ≤ -‖z - x‖ ^ 2 / (2 * b) := by
      rw [neg_div, neg_div]
      exact neg_le_neg
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2]))
    have h2 : -‖z - x‖ ^ 2 / (2 * b) ≤ (R ^ 2 - (1 / 2) * ‖z‖ ^ 2) / (2 * b) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [show (R ^ 2 - (1 / 2) * ‖z‖ ^ 2) / (2 * b) =
      R ^ 2 / (2 * b) + -(1 / (4 * b)) * ‖z‖ ^ 2 by field_simp [hb_pos.ne']; ring]
  calc heatKernel t (z - x)
      = (2 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖z - x‖ ^ 2 / (2 * t)) := rfl
    _ ≤ (2 * π * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (R ^ 2 / (2 * b) + -(1 / (4 * b)) * ‖z‖ ^ 2) :=
        mul_le_mul hcoef (Real.exp_le_exp.mpr hexp_arg) (Real.exp_nonneg _) (by positivity)
    _ = (2 * π * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (R ^ 2 / (2 * b)) *
          Real.exp (-(1 / (4 * b)) * ‖z‖ ^ 2) := by rw [Real.exp_add, ← mul_assoc]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma linear_growth_poly_bound {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (z : E) :
    C * (1 + ‖z‖) * (1 + (‖z‖ + R) ^ 2) ≤
      C * (2 + 4 * R + 2 * R ^ 2 + 2) * (1 + ‖z‖ ^ 3) := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have h1 : ‖z‖ ≤ 1 + ‖z‖ ^ 3 := by
    by_cases hr : ‖z‖ ≤ 1 <;> [linarith [pow_nonneg hz 3]; nlinarith [sq_nonneg (‖z‖ - 1)]]
  have h2 : ‖z‖ ^ 2 ≤ 1 + ‖z‖ ^ 3 := by
    by_cases hr : ‖z‖ ≤ 1 <;> [nlinarith [pow_nonneg hz 3]; nlinarith [sq_nonneg ‖z‖]]
  rw [mul_assoc, mul_assoc, show (1 + ‖z‖) * (1 + (‖z‖ + R) ^ 2) =
    (1 + R ^ 2) + (1 + 2 * R + R ^ 2) * ‖z‖ + (1 + 2 * R) * ‖z‖ ^ 2 + ‖z‖ ^ 3 by ring]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg R, pow_nonneg hz 3]) hC

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma heatKernel_poly_dom_bound {a b R C S0 : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hS0 : 0 ≤ S0) {f : E → ℝ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖))
    {t : ℝ} (ht : t ∈ Icc a b) {x z : E} (hx : ‖x‖ ≤ R) {fac : ℝ} (hfac_nn : 0 ≤ fac)
    (hfac : fac ≤ S0 * (1 + (‖z‖ + R) ^ 2)) :
    |f z| * heatKernel t (z - x) * fac ≤
      heatDomConst (E := E) a b R C S0 * ((1 + ‖z‖ ^ 3) * Real.exp (-(1 / (4 * b)) * ‖z‖ ^ 2)) := by
  let K0 := (2 * π * a) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (R ^ 2 / (2 * b))
  have hknn := heatKernel_nonneg (lt_of_lt_of_le ha ht.1) (z - x)
  have hpoly := linear_growth_poly_bound hC hR z
  calc |f z| * heatKernel t (z - x) * fac
      ≤ (C * (1 + ‖z‖)) * (K0 * Real.exp (-(1 / (4 * b)) * ‖z‖ ^ 2)) *
          (S0 * (1 + (‖z‖ + R) ^ 2)) :=
        mul_le_mul (mul_le_mul (hf_bound z) (heatKernel_le_of_mem_Icc ha hab ht hx) hknn
          (by positivity)) hfac hfac_nn (by positivity)
    _ = S0 * K0 * (C * (1 + ‖z‖) * (1 + (‖z‖ + R) ^ 2)) *
          Real.exp (-(1 / (4 * b)) * ‖z‖ ^ 2) := by ring
    _ ≤ S0 * K0 * (C * (2 + 4 * R + 2 * R ^ 2 + 2) * (1 + ‖z‖ ^ 3)) *
          Real.exp (-(1 / (4 * b)) * ‖z‖ ^ 2) := by gcongr
    _ = heatDomConst (E := E) a b R C S0 *
          ((1 + ‖z‖ ^ 3) * Real.exp (-(1 / (4 * b)) * ‖z‖ ^ 2)) := by
        simp only [heatDomConst, K0]; ring

omit [MeasurableSpace E] [BorelSpace E] in
private lemma trace_heatHessOp (s : ℝ) (u : E) :
    LinearMap.trace ℝ E (heatHessOp s u).toLinearMap =
      ‖u‖ ^ 2 / s ^ 2 - (Module.finrank ℝ E : ℝ) / s := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      ⟪b i, (heatHessOp s u).toLinearMap (b i)⟫ = (s ^ 2)⁻¹ * ⟪u, b i⟫ ^ 2 - s⁻¹ := fun i ↦ by
    change ⟪b i, ⟪u, b i⟫ • ((s ^ 2)⁻¹ • u) - s⁻¹ • b i⟫ = _
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one, real_inner_comm (b i) u]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, b.sum_sq_inner_left]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma opNorm_heatHessOp_le {s : ℝ} (hs : 0 < s) (u : E) :
    ‖heatHessOp s u‖ ≤ ‖u‖ ^ 2 / s ^ 2 + s⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖⟪u, v⟫ • ((s ^ 2)⁻¹ • u) - s⁻¹ • v‖ ≤ _
  calc ‖⟪u, v⟫ • ((s ^ 2)⁻¹ • u) - s⁻¹ • v‖
      ≤ ‖⟪u, v⟫ • ((s ^ 2)⁻¹ • u)‖ + ‖s⁻¹ • v‖ := norm_sub_le _ _
    _ = |⟪u, v⟫| * ((s ^ 2)⁻¹ * ‖u‖) + s⁻¹ * ‖v‖ := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg s)),
          Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    _ ≤ (‖u‖ * ‖v‖) * ((s ^ 2)⁻¹ * ‖u‖) + s⁻¹ * ‖v‖ := by
        gcongr; exact abs_real_inner_le_norm u v
    _ = (‖u‖ ^ 2 / s ^ 2 + s⁻¹) * ‖v‖ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma gradKernel_dom_bound {s R C : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (hC : 0 ≤ C)
    {f : E → ℝ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) {x z : E} (hx : ‖x‖ ≤ R) :
    |f z| * s⁻¹ * heatKernel s (z - x) * ‖z - x‖ ≤
      heatDomConst (E :=
        E) s s R C s⁻¹ * ((1 + ‖z‖ ^ 3) * Real.exp (-(1 / (4 * s)) * ‖z‖ ^ 2)) := by
  have hzx : ‖z - x‖ ≤ ‖z‖ + R := by linarith [norm_sub_le z x]
  have hstep : s⁻¹ * ‖z - x‖ ≤ s⁻¹ * (1 + (‖z‖ + R) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖ + R - 1), norm_nonneg (z - x)])
      (inv_nonneg.mpr hs.le)
  calc |f z| * s⁻¹ * heatKernel s (z - x) * ‖z - x‖
      = |f z| * heatKernel s (z - x) * (s⁻¹ * ‖z - x‖) := by ring
    _ ≤ _ := heatKernel_poly_dom_bound hs le_rfl hR hC (inv_nonneg.mpr hs.le) hf_bound
        ⟨le_rfl, le_rfl⟩ hx (by positivity) hstep

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hessKernel_dom_bound {s R C : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (hC : 0 ≤ C)
    {f : E → ℝ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) {x z : E} (hx : ‖x‖ ≤ R) :
    ‖(f z * heatKernel s (z - x)) • heatHessOp s (z - x)‖ ≤
      heatDomConst (E := E) s s R C (max ((s ^ 2)⁻¹) s⁻¹) *
        ((1 + ‖z‖ ^ 3) * Real.exp (-(1 / (4 * s)) * ‖z‖ ^ 2)) := by
  let S0 := max ((s ^ 2)⁻¹) s⁻¹
  have hzx : ‖z - x‖ ≤ ‖z‖ + R := by linarith [norm_sub_le z x]
  have h1 := opNorm_heatHessOp_le hs (z - x)
  rw [div_eq_mul_inv] at h1
  have h2 : ‖z - x‖ ^ 2 ≤ (‖z‖ + R) ^ 2 := by nlinarith [norm_nonneg (z - x)]
  have h3 : (s ^ 2)⁻¹ ≤ S0 := le_max_left _ _
  have h4 : s⁻¹ ≤ S0 := le_max_right _ _
  have hhop : ‖heatHessOp s (z - x)‖ ≤ S0 * (1 + (‖z‖ + R) ^ 2) := calc
    ‖heatHessOp s (z - x)‖ ≤ ‖z - x‖ ^ 2 * (s ^ 2)⁻¹ + s⁻¹ := h1
    _ ≤ (‖z‖ + R) ^ 2 * S0 + S0 := add_le_add (mul_le_mul h2 h3 (by positivity) (by positivity)) h4
    _ = S0 * (1 + (‖z‖ + R) ^ 2) := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg hs _)]
  exact heatKernel_poly_dom_bound hs le_rfl hR hC (le_trans (by positivity) h3)
    hf_bound ⟨le_rfl, le_rfl⟩ hx (norm_nonneg _) hhop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_heatKernel_sub {s : ℝ} (hs : 0 < s) (z x : E) :
    HasFDerivAt (fun x' : E ↦ heatKernel s (z - x'))
      ((s⁻¹ * heatKernel s (z - x)) • innerSL ℝ (z - x)) x := by
  have hsub : HasFDerivAt (fun x' : E ↦ z - x') (-ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_const z x).fun_sub (hasFDerivAt_id x)
  have hnorm : HasFDerivAt (fun x' : E ↦ ‖z - x'‖ ^ 2) ((-2 : ℝ) • innerSL ℝ (z - x)) x := by
    refine ((hasStrictFDerivAt_norm_sq (z - x)).hasFDerivAt.comp x hsub).congr_fderiv ?_
    ext v; simp [innerSL_apply_apply]
  have harg : HasFDerivAt (fun x' : E ↦ -‖z - x'‖ ^ 2 / (2 * s)) (s⁻¹ • innerSL ℝ (z - x)) x := by
    rw [show (fun x' : E ↦ -‖z - x'‖ ^ 2 / (2 * s)) = fun x' : E ↦ -(2 * s)⁻¹ * ‖z - x'‖ ^ 2 from
      funext fun _ ↦ by ring]
    refine (hnorm.const_mul (-(2 * s)⁻¹)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; field_simp [hs.ne']
  refine (harg.exp.const_mul ((2 * π * s) ^ (-(Module.finrank ℝ E : ℝ) / 2))).congr_fderiv ?_
  ext v; simp only [heatKernel, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasFDerivAt_gradKernel_sub {s : ℝ} (hs : 0 < s) (z x : E) :
    HasFDerivAt (fun x' : E ↦ (s⁻¹ * heatKernel s (z - x')) • (z - x'))
      (heatKernel s (z - x) • heatHessOp s (z - x)) x := by
  have hsc := (hasFDerivAt_heatKernel_sub hs z x).const_mul s⁻¹
  have hvec : HasFDerivAt (fun x' : E ↦ z - x') (-ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_const z x).fun_sub (hasFDerivAt_id x)
  refine (hsc.smul hvec).congr_fderiv ?_; ext v
  simp only [heatHessOp, add_apply, sub_apply, smul_apply, neg_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    smul_eq_mul, smul_neg, smul_smul]
  have hcoef : heatKernel s (z - x) * (⟪z - x, v⟫ * (s ^ 2)⁻¹) =
      s⁻¹ * (s⁻¹ * heatKernel s (z - x)) * ⟪z - x, v⟫ := by field_simp [hs.ne']
  simp only [smul_sub, smul_smul, hcoef, mul_comm (heatKernel s (z - x)) s⁻¹]; abel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasDerivAt_heatKernel_time {s : ℝ} (hs : 0 < s) (u : E) :
    HasDerivAt (fun t : ℝ ↦ heatKernel t u)
      ((1 / 2 : ℝ) * heatKernel s u * (‖u‖ ^ 2 / s ^ 2 - (Module.finrank ℝ E : ℝ) / s)) s := by
  have h2pis : 0 < 2 * π * s := by positivity
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * π * t) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (2 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))
      ((-(Module.finrank ℝ E : ℝ) / (2 * s)) *
        (2 * π * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)) s := by
    refine (hlin.rpow_const (Or.inl h2pis.ne')).congr_deriv ?_
    rw [Real.rpow_sub h2pis, Real.rpow_one]; field_simp [hs.ne', Real.pi_pos.ne']
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  have harg : HasDerivAt (fun t : ℝ ↦ -‖u‖ ^ 2 / (2 * t)) (‖u‖ ^ 2 / (2 * s ^ 2)) s := by
    rw [show (fun t : ℝ ↦ -‖u‖ ^ 2 / (2 * t)) = fun t : ℝ ↦ -‖u‖ ^ 2 * (2 * t)⁻¹ from
      funext fun t ↦ div_eq_mul_inv _ _]
    exact ((h2t.inv (by positivity)).const_mul (-‖u‖ ^ 2)).congr_deriv (by field_simp [hs.ne'])
  refine (hrpow.fun_mul harg.exp).congr_deriv ?_; simp only [heatKernel]; ring

private lemma gaussianHeatSemigroup_eq_integral_heatKernel {s : ℝ} (hs : 0 < s) (f : E →
    ℝ) (x : E) :
    gaussianHeatSemigroup s f x = ∫ z, f z * heatKernel s (z - x) := by
  rw [gaussianHeatSemigroup, TauCeti.Probability.stdGaussian_eq_withDensity_norm E,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have htoReal : ∀ y : E,
      (ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖y‖ ^ 2 / 2))).toReal • f (x + √s • y) =
      (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (f (x + √s • y) * Real.exp (-‖√s • y‖ ^ 2 / (2 * s))) := fun y ↦ by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg s), mul_pow, Real.sq_sqrt hs.le,
      show -(s * ‖y‖ ^ 2) / (2 * s) = -‖y‖ ^ 2 / 2 by field_simp [hs.ne']]; ring
  simp_rw [htoReal, integral_const_mul]
  rw [Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun u : E ↦ f (x + u) * Real.exp (-‖u‖ ^ 2 / (2 * s))) (√s) (hR := Real.sqrt_nonneg s),
    smul_eq_mul, show (∫ u : E, f (x + u) * Real.exp (-‖u‖ ^ 2 / (2 * s))) =
      ∫ z : E, f z * Real.exp (-‖z - x‖ ^ 2 / (2 * s)) from by
    rw [← integral_sub_right_eq_self (fun u : E ↦ f (x + u) * Real.exp (-‖u‖ ^ 2 / (2 * s))) x]
    congr 1; ext z; rw [add_sub_cancel]]
  have hconst : (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * (√s ^ Module.finrank ℝ E)⁻¹ =
      (2 * π * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s ^ _), ← Real.rpow_mul hs.le,
      ← Real.rpow_neg hs.le, Real.mul_rpow (by positivity) hs.le]; congr 2; ring
  rw [← mul_assoc, hconst, ← integral_const_mul]; congr 1; ext z; simp only [heatKernel]; ring

/-- Change-of-variables Lebesgue integral representation of
`ProbabilityTheory.gaussianHeatSemigroup` for positive time `s > 0`. -/
theorem gaussianHeatSemigroup_eq_integral_mul_exp {s : ℝ} (hs : 0 < s) (f : E → ℝ) (x : E) :
    gaussianHeatSemigroup s f x =
      (2 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ∫ z, f z * Real.exp (-‖z - x‖ ^ 2 / (2 * s)) := by
  rw [gaussianHeatSemigroup_eq_integral_heatKernel hs, ← integral_const_mul]
  congr 1; ext z; simp only [heatKernel]; ring

private lemma aemeas_mul_heatKernel {s : ℝ} {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (x : E) :
    AEStronglyMeasurable (fun z ↦ f z * heatKernel s (z - x)) volume :=
  hf_meas.fun_mul
    ((continuous_heatKernel s).comp (continuous_id.sub continuous_const)).aestronglyMeasurable

private lemma aemeas_gradKernel {s : ℝ} {f : E → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (x : E) :
    AEStronglyMeasurable (fun z ↦ (f z * s⁻¹ * heatKernel s (z - x)) • (z - x)) volume :=
  ((hf_meas.mul_const s⁻¹).fun_mul ((continuous_heatKernel s).comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable).fun_smul
    (continuous_id.sub continuous_const).aestronglyMeasurable

private lemma aemeas_hessKernel {s : ℝ} {f : E → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (x : E) :
    AEStronglyMeasurable (fun z ↦ (f z * heatKernel s (z - x)) • heatHessOp s (z - x)) volume :=
  (aemeas_mul_heatKernel hf_meas x).fun_smul
    ((continuous_heatHessOp s).comp (continuous_id.sub continuous_const)).aestronglyMeasurable

private lemma integrable_mul_heatKernel {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) (x : E) :
    Integrable (fun z ↦ f z * heatKernel s (z - x)) volume := by
  refine (integrable_heatDom (E := E) (by positivity : (0 : ℝ) < 1 / (4 * s))
    (heatDomConst (E := E) s s ‖x‖ C 1)).mono' (aemeas_mul_heatKernel hf_meas x)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg hs _)]
  simpa only [mul_one] using heatKernel_poly_dom_bound hs le_rfl (norm_nonneg x) hC zero_le_one
    hf_bound ⟨le_rfl, le_rfl⟩ le_rfl zero_le_one (show (1 : ℝ) ≤ 1 * (1 + (‖z‖ + ‖x‖) ^ 2) by
      rw [one_mul]; linarith [sq_nonneg (‖z‖ + ‖x‖)])

private lemma integrable_gradKernel_mul {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) (x : E) :
    Integrable (fun z ↦ (f z * s⁻¹ * heatKernel s (z - x)) • (z - x)) volume := by
  refine (integrable_heatDom (E := E) (by positivity : (0 : ℝ) < 1 / (4 * s))
    (heatDomConst (E := E) s s ‖x‖ C s⁻¹)).mono' (aemeas_gradKernel hf_meas x)
    (ae_of_all _ fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le),
    abs_of_nonneg (heatKernel_nonneg hs _)]
  exact gradKernel_dom_bound hs (norm_nonneg x) hC hf_bound le_rfl

private lemma integrable_hessKernel_mul {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) (x : E) :
    Integrable (fun z ↦ (f z * heatKernel s (z - x)) • heatHessOp s (z - x)) volume :=
  (integrable_heatDom (E := E) (by positivity : (0 : ℝ) < 1 / (4 * s))
    (heatDomConst (E := E) s s ‖x‖ C (max ((s ^ 2)⁻¹) s⁻¹))).mono' (aemeas_hessKernel hf_meas x)
    (ae_of_all _ fun z ↦ hessKernel_dom_bound hs (norm_nonneg x) hC hf_bound le_rfl)

private lemma hasFDerivAt_gaussianHeatSemigroup_aux {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) (x₀ : E) :
    HasFDerivAt (gaussianHeatSemigroup s f)
      (∫ z, (f z * s⁻¹ * heatKernel s (z - x₀)) • innerSL ℝ (z - x₀)) x₀ := by
  rw [show gaussianHeatSemigroup s f = fun x ↦ ∫ z, f z * heatKernel s (z - x) from
    funext (gaussianHeatSemigroup_eq_integral_heatKernel hs f)]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z ↦ f z * heatKernel s (z - x))
    (F' := fun x z ↦ (f z * s⁻¹ * heatKernel s (z - x)) • innerSL ℝ (z - x))
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦ aemeas_mul_heatKernel hf_meas x)
    (integrable_mul_heatKernel hs hf_meas hC hf_bound x₀)
    (((hf_meas.mul_const s⁻¹).fun_mul ((continuous_heatKernel s).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).fun_smul
      ((innerSL ℝ).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun z x hx ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le),
        abs_of_nonneg (heatKernel_nonneg hs _), innerSL_apply_norm]
      exact gradKernel_dom_bound hs (by positivity) hC hf_bound (norm_le_add_one_of_mem_ball hx))
    (integrable_heatDom (E := E) (by positivity : (0 : ℝ) < 1 / (4 * s))
      (heatDomConst (E := E) s s (‖x₀‖ + 1) C s⁻¹))
    (ae_of_all _ fun z x _ ↦ by
      convert (hasFDerivAt_heatKernel_sub hs z x).const_mul (f z) using 1
      ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring)

private lemma hasGradientAt_gaussianHeatSemigroup_aux {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) (x : E) :
    HasGradientAt (gaussianHeatSemigroup s f)
      (∫ z, (f z * s⁻¹ * heatKernel s (z - x)) • (z - x)) x := by
  have hfderiv := hasFDerivAt_gaussianHeatSemigroup_aux hs hf_meas hC hf_bound x
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomm := (InnerProductSpace.toDual ℝ E).toContinuousLinearMap.integral_comp_comm
    (integrable_gradKernel_mul hs hf_meas hC hf_bound x)
  convert hfderiv using 1; change (InnerProductSpace.toDual ℝ E).toContinuousLinearMap _ = _
  rw [← hcomm]; congr 1; ext z; simp [map_smul, InnerProductSpace.toDual_apply_apply]

/-- Explicit gradient formula for `ProbabilityTheory.gaussianHeatSemigroup s f` at positive time
`s > 0` for any measurable function `f` of linear growth. -/
theorem hasGradientAt_gaussianHeatSemigroup {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) (x : E) :
    HasGradientAt (gaussianHeatSemigroup s f)
      (((2 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * s⁻¹) •
        ∫ z, (f z * Real.exp (-‖z - x‖ ^ 2 / (2 * s))) • (z - x)) x := by
  convert hasGradientAt_gaussianHeatSemigroup_aux hs hf_meas hC hf_bound x using 1
  rw [← integral_smul]; congr 1; ext z; rw [smul_smul]; congr 1; simp only [heatKernel]; ring

private lemma hasFDerivAt_gradient_gaussianHeatSemigroup {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) (x₀ : E) :
    HasFDerivAt (gradient (gaussianHeatSemigroup s f))
      (∫ z, (f z * heatKernel s (z - x₀)) • heatHessOp s (z - x₀)) x₀ := by
  rw [show gradient (gaussianHeatSemigroup s f) =
      fun x ↦ ∫ z, (f z * s⁻¹ * heatKernel s (z - x)) • (z - x) from
    funext fun x ↦ (hasGradientAt_gaussianHeatSemigroup_aux hs hf_meas hC hf_bound x).gradient]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z ↦ (f z * s⁻¹ * heatKernel s (z - x)) • (z - x))
    (F' := fun x z ↦ (f z * heatKernel s (z - x)) • heatHessOp s (z - x))
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦ aemeas_gradKernel hf_meas x)
    (integrable_gradKernel_mul hs hf_meas hC hf_bound x₀) (aemeas_hessKernel hf_meas x₀)
    (ae_of_all _ fun z x hx ↦
      hessKernel_dom_bound hs (by positivity) hC hf_bound (norm_le_add_one_of_mem_ball hx))
    (integrable_heatDom (E := E) (by positivity : (0 : ℝ) < 1 / (4 * s))
      (heatDomConst (E := E) s s (‖x₀‖ + 1) C (max ((s ^ 2)⁻¹) s⁻¹)))
    (ae_of_all _ fun z x _ ↦ by
      rw [show (fun x' : E ↦ (f z * s⁻¹ * heatKernel s (z - x')) • (z - x')) =
        fun x' : E ↦ f z • ((s⁻¹ * heatKernel s (z - x')) • (z - x')) from
        funext fun x' ↦ by rw [smul_smul, mul_assoc]]
      convert (hasFDerivAt_gradKernel_sub hs z x).const_smul (f z) using 1; rw [smul_smul])

/-- For positive time `s > 0` and any measurable function `f` of linear growth, the gradient of
`ProbabilityTheory.gaussianHeatSemigroup s f` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_one_gradient_gaussianHeatSemigroup {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) :
    ContDiff ℝ 1 (gradient (gaussianHeatSemigroup s f)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦
    (hasFDerivAt_gradient_gaussianHeatSemigroup hs hf_meas hC hf_bound x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (gradient (gaussianHeatSemigroup s f)) =
      fun x ↦ ∫ z, (f z * heatKernel s (z - x)) • heatHessOp s (z - x) from
    funext fun x ↦ (hasFDerivAt_gradient_gaussianHeatSemigroup hs hf_meas hC hf_bound x).fderiv,
    continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated
    (F := fun x z ↦ (f z * heatKernel s (z - x)) • heatHessOp s (z - x))
    (Eventually.of_forall fun x ↦ aemeas_hessKernel hf_meas x)
    (by filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
        exact ae_of_all _ fun z ↦
          hessKernel_dom_bound hs (by positivity) hC hf_bound (norm_le_add_one_of_mem_ball hx))
    (integrable_heatDom (E := E) (by positivity : (0 : ℝ) < 1 / (4 * s))
      (heatDomConst (E := E) s s (‖x₀‖ + 1) C (max ((s ^ 2)⁻¹) s⁻¹)))
    (ae_of_all _ fun _ ↦ (Continuous.continuousAt
      ((continuous_const.mul ((continuous_heatKernel s).comp
        (continuous_const.sub continuous_id))).smul
        ((continuous_heatHessOp s).comp (continuous_const.sub continuous_id)))))

private lemma trace_fderiv_gradient_gaussianHeatSemigroup {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (gradient (gaussianHeatSemigroup s f)) x).toLinearMap =
      ∫ z, f z * heatKernel s (z - x) *
        (‖z - x‖ ^ 2 / s ^ 2 - (Module.finrank ℝ E : ℝ) / s) := by
  rw [(hasFDerivAt_gradient_gaussianHeatSemigroup hs hf_meas hC hf_bound x).fderiv]
  let b := stdOrthonormalBasis ℝ E
  let trCLM : (E →L[ℝ] E) →L[ℝ] ℝ := ∑ i : Fin (Module.finrank ℝ E),
    (InnerProductSpace.toDual ℝ E (b i)).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℝ E (b i))
  have htr : ∀ A : E →L[ℝ] E, LinearMap.trace ℝ E A.toLinearMap = trCLM A := fun A ↦ by
    rw [LinearMap.trace_eq_sum_inner A.toLinearMap b]; simp [trCLM,
      InnerProductSpace.toDual_apply_apply]
  rw [htr, ← trCLM.integral_comp_comm (integrable_hessKernel_mul hs hf_meas hC hf_bound x)]
  congr 1; ext z; rw [map_smul, smul_eq_mul, ← htr, trace_heatHessOp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma time_deriv_dom_bound {a b R C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hR : 0 ≤ R)
    (hC : 0 ≤ C) {f : E → ℝ} (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖))
    {t : ℝ} (ht : t ∈ Icc a b) {x z : E} (hx : ‖x‖ ≤ R) :
    |(1 / 2 : ℝ) * (f z * heatKernel t (z - x) *
        (‖z - x‖ ^ 2 / t ^ 2 - (Module.finrank ℝ E : ℝ) / t))| ≤
      ((1 / 2) * heatDomConst (E := E) a b R C (max ((a ^ 2)⁻¹) ((Module.finrank ℝ E : ℝ) * a⁻¹))) *
        ((1 + ‖z‖ ^ 3) * Real.exp (-(1 / (4 * b)) * ‖z‖ ^ 2)) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
  let S0 := max ((a ^ 2)⁻¹) ((Module.finrank ℝ E : ℝ) * a⁻¹)
  have hzx : ‖z - x‖ ≤ ‖z‖ + R := by linarith [norm_sub_le z x]
  have h1 : |‖z - x‖ ^ 2 / t ^ 2 - (Module.finrank ℝ E : ℝ) / t| ≤
      ‖z - x‖ ^ 2 / t ^ 2 + (Module.finrank ℝ E : ℝ) / t :=
    (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
  have h2 : ‖z - x‖ ^ 2 / t ^ 2 ≤ (a ^ 2)⁻¹ * (‖z‖ + R) ^ 2 := by
    rw [div_eq_inv_mul]; exact mul_le_mul (inv_anti₀ (sq_pos_of_pos ha) (by nlinarith [ht.1]))
      (by nlinarith [norm_nonneg (z - x)]) (sq_nonneg _) (by positivity)
  have h3 : (Module.finrank ℝ E : ℝ) / t ≤ (Module.finrank ℝ E : ℝ) * a⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ ha ht.1) (Nat.cast_nonneg _)
  have h4 : (a ^ 2)⁻¹ ≤ S0 := le_max_left _ _
  have h5 : (Module.finrank ℝ E : ℝ) * a⁻¹ ≤ S0 := le_max_right _ _
  have hfac : |‖z - x‖ ^ 2 / t ^ 2 - (Module.finrank ℝ E : ℝ) / t| ≤ S0 * (1 + (‖z‖ + R) ^ 2) := by
    nlinarith [sq_nonneg (‖z‖ + R)]
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (heatKernel_nonneg ht_pos _)]
  exact (mul_le_mul_of_nonneg_left (heatKernel_poly_dom_bound ha hab hR hC
    (le_trans (by positivity) h4) hf_bound ht hx (abs_nonneg _) hfac)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

/-- **Heat equation**: at positive time `s > 0`, the time derivative of
`ProbabilityTheory.gaussianHeatSemigroup t f x` equals half the Laplacian
`LinearMap.trace ℝ E (fderiv ℝ (gradient (gaussianHeatSemigroup s f)) x).toLinearMap`. -/
theorem hasDerivAt_gaussianHeatSemigroup_time {s : ℝ} (hs : 0 < s) {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) (x : E) :
    HasDerivAt (fun t ↦ gaussianHeatSemigroup t f x)
      ((1 / 2 : ℝ) *
        LinearMap.trace ℝ E (fderiv ℝ (gradient (gaussianHeatSemigroup s f)) x).toLinearMap) s := by
  let a := s / 2; let b := 3 * s / 2
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ f z * heatKernel t (z - x))
    (F' := fun t z ↦ (1 / 2 : ℝ) * (f z * heatKernel t (z - x) *
      (‖z - x‖ ^ 2 / t ^ 2 - (Module.finrank ℝ E : ℝ) / t)))
    (s := Metric.ball s (s / 2)) (Metric.ball_mem_nhds s (by positivity))
    (Eventually.of_forall fun t ↦ aemeas_mul_heatKernel hf_meas x)
    (integrable_mul_heatKernel hs hf_meas hC hf_bound x)
    (((aemeas_mul_heatKernel hf_meas x).fun_mul (by fun_prop : Continuous (fun z : E ↦
      ‖z - x‖ ^ 2 / s ^ 2 - (Module.finrank ℝ E : ℝ) / s)).aestronglyMeasurable).const_mul (1 / 2))
    (ae_of_all _ fun z t ht ↦ by
      rw [Real.norm_eq_abs]
      exact time_deriv_dom_bound ha hab (norm_nonneg x) hC hf_bound (ball_half_subset_Icc ht)
        le_rfl)
    (integrable_heatDom (E := E) (by positivity : (0 : ℝ) < 1 / (4 * b)) _)
    (ae_of_all _ fun z t ht ↦ by
      convert (hasDerivAt_heatKernel_time (lt_of_lt_of_le ha (ball_half_subset_Icc ht).1)
        (z - x)).const_mul (f z) using 1; ring)).2
  rw [trace_fderiv_gradient_gaussianHeatSemigroup hs hf_meas hC hf_bound x, ← integral_const_mul]
  exact hderiv.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact gaussianHeatSemigroup_eq_integral_heatKernel ht f x)

/-- Differentiation under the set integral on a compact set `K ⊆ E` for the Gaussian heat
semigroup at positive time `s > 0`. -/
theorem hasDerivAt_setIntegral_gaussianHeatSemigroup {s : ℝ} (hs : 0 < s) {K : Set E}
    (hK : IsCompact K) {f : E → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : 0 ≤ C) (hf_bound : ∀ z, |f z| ≤ C * (1 + ‖z‖)) :
    HasDerivAt (fun t ↦ ∫ x in K, gaussianHeatSemigroup t f x)
      ((1 / 2 : ℝ) * ∫ x in K,
        LinearMap.trace ℝ E
          (fderiv ℝ (gradient (gaussianHeatSemigroup s f)) x).toLinearMap) s := by
  let a := s / 2; let b := 3 * s / 2
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  let R := max R₀ 0
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx ↦
    (mem_closedBall_zero_iff.mp (hR₀ hx)).trans (le_max_left _ _)
  have hint_dom := integrable_heatDom (E := E) (by positivity : (0 : ℝ) < 1 / (4 * b))
    ((1 / 2) * heatDomConst (E := E) a b R C (max ((a ^ 2)⁻¹) ((Module.finrank ℝ E : ℝ) * a⁻¹)))
  have hcont_P : ∀ t > 0, Continuous (gaussianHeatSemigroup t f) := fun t ht ↦
    continuous_iff_continuousAt.mpr fun x ↦
      (hasGradientAt_gaussianHeatSemigroup ht hf_meas hC hf_bound x).differentiableAt.continuousAt
  have hcont_tr : Continuous (fun x ↦
      LinearMap.trace ℝ E (fderiv ℝ (gradient (gaussianHeatSemigroup s f)) x).toLinearMap) := by
    let b0 := stdOrthonormalBasis ℝ E
    rw [show (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ (gradient (gaussianHeatSemigroup s f))
        x).toLinearMap) = fun x ↦ ∑ i : Fin (Module.finrank ℝ E),
        ⟪b0 i, fderiv ℝ (gradient (gaussianHeatSemigroup s f)) x (b0 i)⟫ from
      funext fun x ↦ LinearMap.trace_eq_sum_inner _ b0]
    have hcf :=
      (contDiff_one_gradient_gaussianHeatSemigroup hs hf_meas hC hf_bound).continuous_fderiv
        one_ne_zero
    fun_prop
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (s := Metric.ball s (s / 2)) (Metric.ball_mem_nhds s (by positivity))
    (by filter_upwards [Ioi_mem_nhds hs] with t ht; exact (hcont_P t ht).aestronglyMeasurable)
    ((hcont_P s hs).continuousOn.integrableOn_compact hK)
    (continuous_const.mul hcont_tr).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx t ht
      rw [Real.norm_eq_abs, trace_fderiv_gradient_gaussianHeatSemigroup
        (lt_of_lt_of_le ha (ball_half_subset_Icc ht).1) hf_meas hC hf_bound x,
        ← integral_const_mul]
      exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) hint_dom (ae_of_all _ fun z ↦
          time_deriv_dom_bound ha hab (le_max_right R₀ 0) hC hf_bound
            (ball_half_subset_Icc ht) (hKR x hx))))
    (integrableOn_const hK.measure_lt_top.ne)
    (ae_of_all _ fun x t ht ↦
      hasDerivAt_gaussianHeatSemigroup_time (lt_of_lt_of_le ha (ball_half_subset_Icc ht).1)
        hf_meas hC hf_bound x)).2
  simpa only [integral_const_mul] using hres

end HeatSemigroup

/-! ### 1D Gaussian Measure Bridges and Polynomial Evaluations -/

section OneDimBridges

private lemma toNNReal_ne_zero_of_pos {s : ℝ} (hs : 0 < s) : s.toNNReal ≠ 0 := by
  intro h; have := congrArg (fun v : ℝ≥0 ↦ (v : ℝ)) h
  simp [Real.coe_toNNReal s hs.le] at this; linarith

private lemma stdGaussian_real_eq_gaussianReal :
    (stdGaussian ℝ : Measure ℝ) = gaussianReal 0 1 := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm ℝ,
    gaussianReal_of_var_ne_zero 0 one_ne_zero]
  congr 1; ext z
  rw [show gaussianPDF (0 : ℝ) 1 z = ENNReal.ofReal (gaussianPDFReal 0 1 z) from rfl,
    gaussianPDFReal_def]
  congr 1
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs, NNReal.coe_one,
    sub_zero, mul_one]
  rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow]

/-- Scaling homogeneity of `ProbabilityTheory.gaussianHeatSemigroup` on `ℝ`. -/
theorem gaussianHeatSemigroup_const_mul (s c : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    gaussianHeatSemigroup s (fun z ↦ c * f z) y = c * gaussianHeatSemigroup s f y :=
  gaussianHeatSemigroup_smul s c f y

/-- For `0 < s`, rescaling expresses `gaussianHeatSemigroup s f y` as an expectation against the
1D standard normal `gaussianReal 0 1`. -/
theorem gaussianHeatSemigroup_eq_integral_standard {s : ℝ} (_hs : 0 < s) (f : ℝ → ℝ) (y : ℝ) :
    gaussianHeatSemigroup s f y = ∫ u, f (y + √s * u) ∂gaussianReal 0 1 := by
  rw [gaussianHeatSemigroup_def, stdGaussian_real_eq_gaussianReal]; rfl

/-- For `0 < s`, `gaussianHeatSemigroup s f y = ∫ z, f (y + z) ∂gaussianReal 0 s.toNNReal`. -/
theorem gaussianHeatSemigroup_eq_integral_add {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (y : ℝ) :
    gaussianHeatSemigroup s f y = ∫ z, f (y + z) ∂gaussianReal 0 s.toNNReal := by
  rw [gaussianHeatSemigroup_eq_integral_standard hs]
  let e := MeasurableEquiv.mulLeft₀ (√s) (Real.sqrt_pos.mpr hs).ne'
  have hmap : (gaussianReal 0 1).map e = gaussianReal 0 s.toNNReal := by
    change Measure.map (fun u ↦ √s * u) (gaussianReal 0 1) = gaussianReal 0 s.toNNReal
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; ext; simp [Real.sq_sqrt hs.le, Real.coe_toNNReal s hs.le]
  rw [← hmap, integral_map_equiv e (fun z ↦ f (y + z))]; rfl

/-- For `0 < s`, `gaussianHeatSemigroup s f y = ∫ z, f z ∂gaussianReal y s.toNNReal`. -/
theorem gaussianHeatSemigroup_eq_integral_gaussianReal {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (y : ℝ) :
    gaussianHeatSemigroup s f y = ∫ z, f z ∂gaussianReal y s.toNNReal := by
  rw [gaussianHeatSemigroup_eq_integral_add hs]
  let e := MeasurableEquiv.addRight y
  have hmap : (gaussianReal 0 s.toNNReal).map e = gaussianReal y s.toNNReal := by
    change Measure.map (fun z ↦ z + y) (gaussianReal 0 s.toNNReal) = gaussianReal y s.toNNReal
    rw [gaussianReal_map_add_const, zero_add]
  rw [← hmap, integral_map_equiv e f]; congr 1 with z; simp [e, add_comm]

/-- For `0 < s`, `gaussianHeatSemigroup s f y` equals the Lebesgue integral against
`gaussianPDFReal y s.toNNReal`. -/
theorem gaussianHeatSemigroup_of_pos {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (y : ℝ) :
    gaussianHeatSemigroup s f y = ∫ z, gaussianPDFReal y s.toNNReal z * f z := by
  rw [gaussianHeatSemigroup_eq_integral_gaussianReal hs,
    integral_gaussianReal_eq_integral_smul (toNNReal_ne_zero_of_pos hs)]
  simp only [smul_eq_mul]

/-- The 1D heat semigroup fixes the identity function for every `s : ℝ`. -/
theorem gaussianHeatSemigroup_id (s y : ℝ) : gaussianHeatSemigroup s id y = y := by
  have h : (id : ℝ → ℝ) = fun z ↦ 0 + ⟪(1 : ℝ), z⟫ := by ext z; simp
  rw [h, gaussianHeatSemigroup_const_add_inner]; simp

/-- For `0 ≤ s`, `gaussianHeatSemigroup s (fun z ↦ z ^ 2) y = y ^ 2 + s`. -/
theorem gaussianHeatSemigroup_sq {s : ℝ} (hs : 0 ≤ s) (y : ℝ) :
    gaussianHeatSemigroup s (fun z ↦ z ^ 2) y = y ^ 2 + s := by
  simpa [Real.norm_eq_abs, sq_abs, Module.finrank_self] using
    gaussianHeatSemigroup_norm_sq (E := ℝ) hs y

/-- For `0 ≤ s`, `gaussianHeatSemigroup s (fun z ↦ lam * z ^ 2) y = lam * (y ^ 2 + s)`. -/
theorem gaussianHeatSemigroup_mul_sq {s : ℝ} (hs : 0 ≤ s) (lam y : ℝ) :
    gaussianHeatSemigroup s (fun z ↦ lam * z ^ 2) y = lam * (y ^ 2 + s) := by
  rw [gaussianHeatSemigroup_const_mul, gaussianHeatSemigroup_sq hs]

end OneDimBridges

/-! ### 1D Quadratic-Growth Integrability, Heat Kernel PDE, and Continuity -/

section OneDimHeatPDEAndContinuity

private lemma integrable_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal μ v) := by
  have hnorm : Integrable (fun z : ℝ ↦ |z| ^ k) (gaussianReal μ v) := by
    simpa only [id_eq, Real.norm_eq_abs] using
      (memLp_id_gaussianReal (μ := μ) (v := v) k).integrable_norm_pow'
  exact hnorm.mono' (by fun_prop) (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs, abs_pow])

private lemma integrable_gaussianReal_iff_mul {v : ℝ≥0} (hv : v ≠ 0) {y : ℝ} {f : ℝ → ℝ} :
    Integrable f (gaussianReal y v) ↔ Integrable (fun z ↦ gaussianPDFReal y v z * f z) volume := by
  rw [gaussianReal_of_var_ne_zero y hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF y v)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul]

/-- Any `AEStronglyMeasurable` function with quadratic growth is integrable against
`gaussianReal y s.toNNReal` for `0 < s`. -/
theorem integrable_gaussianReal_of_quad_bound {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} {A B : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2) (y : ℝ) :
    Integrable f (gaussianReal y s.toNNReal) := by
  have hdom : Integrable (fun z : ℝ ↦ max A 0 + max B 0 * z ^ 2) (gaussianReal y s.toNNReal) :=
    (integrable_const _).add ((integrable_pow_gaussianReal y s.toNNReal 2).const_mul _)
  refine hdom.mono' (hf_meas.mono_ac (gaussianReal_absolutelyContinuous y
    (toNNReal_ne_zero_of_pos hs))) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hf_bound z).trans (add_le_add (le_max_left A 0)
    (mul_le_mul_of_nonneg_right (le_max_left B 0) (sq_nonneg z)))

/-- Any `AEStronglyMeasurable` function with quadratic growth has integrable product against
`gaussianPDFReal y s.toNNReal` with respect to Lebesgue measure for `0 < s`. -/
theorem integrable_gaussianPDFReal_mul_of_quad_bound {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} {A B : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2) (y : ℝ) :
    Integrable (fun z ↦ gaussianPDFReal y s.toNNReal z * f z) volume :=
  (integrable_gaussianReal_iff_mul (toNNReal_ne_zero_of_pos hs)).mp
    (integrable_gaussianReal_of_quad_bound hs hf_meas hf_bound y)

/-- Short-time right continuity: if `f` is continuous with quadratic growth, then
`gaussianHeatSemigroup s f y → f y` as `s → 0⁺`. -/
theorem tendsto_gaussianHeatSemigroup_zero {f : ℝ → ℝ} {A B : ℝ}
    (hf_cont : Continuous f) (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2) (y : ℝ) :
    Tendsto (fun s ↦ gaussianHeatSemigroup s f y) (𝓝[>] 0) (𝓝 (f y)) := by
  let A' : ℝ := max A 0; let B' : ℝ := max B 0
  let bound : ℝ → ℝ := fun u ↦ (A' + 2 * B' * y ^ 2) + (2 * B') * u ^ 2
  refine Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs
                            exact (gaussianHeatSemigroup_eq_integral_standard hs f y).symm) ?_
  rw [show f y = ∫ _u, f y ∂gaussianReal 0 1 by simp]
  refine tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun s ↦ (hf_cont.comp (continuous_const.add
      (continuous_const.mul continuous_id))).aestronglyMeasurable)
    ?_ ((integrable_const _).add ((integrable_pow_gaussianReal 0 1 2).const_mul _)) ?_
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    refine ae_of_all _ fun u ↦ ?_; rw [Real.norm_eq_abs]
    have h1 : |f (y + √s * u)| ≤ A' + B' * (y + √s * u) ^ 2 := (hf_bound _).trans
      (add_le_add (le_max_left A 0) (mul_le_mul_of_nonneg_right (le_max_left B 0) (sq_nonneg _)))
    have hsq : (y + √s * u) ^ 2 ≤ 2 * y ^ 2 + 2 * u ^ 2 := by
      have hsr : (√s * u) ^ 2 = s * u ^ 2 := by rw [mul_pow, Real.sq_sqrt hs.1.le]
      nlinarith [sq_nonneg (y - √s * u), hs.2, sq_nonneg u]
    have hmul := mul_le_mul_of_nonneg_left hsq (le_max_right B 0); dsimp only [bound]; linarith
  · refine ae_of_all _ fun u ↦ ?_
    have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact hf_cont.continuousAt.tendsto.comp
      (by simpa using tendsto_const_nhds.add (hsqrt.mul tendsto_const_nhds))

/-- First spatial derivative of the Gaussian density `gaussianPDFReal y s.toNNReal` for `0 < s`. -/
theorem hasDerivAt_gaussianPDFReal_space {s : ℝ} (hs : 0 < s) (y z : ℝ) :
    HasDerivAt (gaussianPDFReal y s.toNNReal)
      (-((z - y) / s) * gaussianPDFReal y s.toNNReal z) z := by
  rw [show gaussianPDFReal y s.toNNReal =
      fun x ↦ (√(2 * π * s))⁻¹ * Real.exp (-(x - y) ^ 2 / (2 * s)) from
    funext fun x ↦ by simp [gaussianPDFReal_def, Real.coe_toNNReal s hs.le]]
  have hsq : HasDerivAt (fun x : ℝ ↦ (x - y) ^ 2) (2 * (z - y)) z := by
    simpa [pow_one, mul_one] using ((hasDerivAt_id z).sub_const y).fun_pow 2
  refine ((hsq.fun_neg.div_const (2 * s)).exp.const_mul (√(2 * π * s))⁻¹).congr_deriv ?_
  field_simp [hs.ne']

/-- Second spatial derivative of `gaussianPDFReal y s.toNNReal` for `0 < s`. -/
theorem hasDerivAt_gaussianPDFReal_space_deriv {s : ℝ} (hs : 0 < s) (y z : ℝ) :
    HasDerivAt (fun x ↦ -((x - y) / s) * gaussianPDFReal y s.toNNReal x)
      (((z - y) ^ 2 / s ^ 2 - 1 / s) * gaussianPDFReal y s.toNNReal z) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -((x - y) / s)) (-(1 / s)) z := by
    simpa using (((hasDerivAt_id z).sub_const y).div_const s).fun_neg
  refine (h1.mul (hasDerivAt_gaussianPDFReal_space hs y z)).congr_deriv ?_
  field_simp [hs.ne']; ring

/-- Time derivative of `t ↦ gaussianPDFReal y t.toNNReal z` at `0 < s`, satisfying the heat
equation `∂_s G = (1 / 2) * ∂_{zz} G`. -/
theorem hasDerivAt_gaussianPDFReal_time {s : ℝ} (hs : 0 < s) (y z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussianPDFReal y t.toNNReal z)
      ((1 / 2 : ℝ) * (((z - y) ^ 2 / s ^ 2 - 1 / s) * gaussianPDFReal y s.toNNReal z)) s := by
  have heq : (fun t : ℝ ↦ gaussianPDFReal y t.toNNReal z) =ᶠ[𝓝 s]
      fun t ↦ (√(2 * π * t))⁻¹ * Real.exp (-(z - y) ^ 2 / (2 * t)) := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    simp only [gaussianPDFReal_def, Real.coe_toNNReal t ht.le]
  have h2pis : 0 < 2 * π * s := by positivity
  have hsqrt_pos : 0 < √(2 * π * s) := Real.sqrt_pos.mpr h2pis
  have hinv : HasDerivAt (fun t : ℝ ↦ (√(2 * π * t))⁻¹)
      (-((√(2 * π * s)) ^ 2)⁻¹ * (2 * π / (2 * √(2 * π * s)))) s :=
    (hasDerivAt_inv hsqrt_pos.ne').comp s
      ((show HasDerivAt (fun t : ℝ ↦ 2 * π * t) (2 * π) s by
        simpa using (hasDerivAt_id s).const_mul (2 * π)).sqrt h2pis.ne')
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  have hexp_arg : HasDerivAt (fun t : ℝ ↦ -(z - y) ^ 2 / (2 * t)) ((z -
    y) ^ 2 / (2 * s ^ 2)) s := by
    rw [show (fun t : ℝ ↦ -(z - y) ^ 2 / (2 * t)) = fun t : ℝ ↦ -(z - y) ^ 2 * (2 * t)⁻¹ from
      funext fun t ↦ div_eq_mul_inv _ _]
    exact ((h2t.inv (by positivity)).const_mul (-(z - y) ^ 2)).congr_deriv (by field_simp [hs.ne'])
  refine ((hinv.mul hexp_arg.exp).congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [gaussianPDFReal_def, Real.coe_toNNReal s hs.le]
  rw [Real.sq_sqrt h2pis.le]; field_simp [hs.ne', hsqrt_pos.ne', Real.pi_pos.ne']; ring

private lemma integrable_quad_mul_quad_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (y c1 c2 A' B' : ℝ) :
    Integrable (fun z : ℝ ↦ gaussianPDFReal y v z *
      ((c1 * (z - y) ^ 2 + c2) * (A' + B' * z ^ 2))) volume := by
  rw [← integrable_gaussianReal_iff_mul hv]
  have hp := integrable_pow_gaussianReal y v
  rw [show (fun z : ℝ ↦ (c1 * (z - y) ^ 2 + c2) * (A' + B' * z ^ 2)) =
      fun z ↦ ((((c1 * y ^ 2 + c2) * A' + (-2 * c1 * y * A') * z) +
        (c1 * A' + (c1 * y ^ 2 + c2) * B') * z ^ 2) +
        (-2 * c1 * y * B') * z ^ 3) + (c1 * B') * z ^ 4 by ext z; ring]
  have h0 : Integrable (fun _ : ℝ ↦ (c1 * y ^ 2 + c2) * A') (gaussianReal y v) := integrable_const _
  have h1 : Integrable (fun z : ℝ ↦ (-2 * c1 * y * A') * z) (gaussianReal y v) := by
    simpa using (hp 1).const_mul (-2 * c1 * y * A')
  exact (((h0.add h1).add ((hp 2).const_mul _)).add ((hp 3).const_mul _)).add ((hp 4).const_mul _)

private lemma gaussianPDFReal_le_of_mem_Ioo {s t : ℝ} (hs : 0 < s)
    (ht : t ∈ Ioo (s / 2) (2 * s)) (y z : ℝ) :
    gaussianPDFReal y t.toNNReal z ≤ 2 * gaussianPDFReal y (2 * s).toNNReal z ∧
      |(z - y) ^ 2 / t ^ 2 - 1 / t| ≤ 4 * (z - y) ^ 2 / s ^ 2 + 2 / s := by
  have ht_pos : 0 < t := by linarith [ht.1]
  refine ⟨?_, ?_⟩
  · simp only [gaussianPDFReal_def, Real.coe_toNNReal t ht_pos.le,
      Real.coe_toNNReal (2 * s) (by linarith : 0 ≤ 2 * s)]
    have h4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hinv_eq : (√(π * s))⁻¹ = 2 * (√(2 * π * (2 * s)))⁻¹ := by
      rw [show 2 * π * (2 * s) = 4 * (π * s) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    rw [← mul_assoc, ← hinv_eq]
    refine mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [ht.1, Real.pi_pos])))
      (Real.exp_le_exp.mpr <| by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [ht.2]))
      (Real.exp_nonneg _) (by positivity)
  · have htri : |(z - y) ^ 2 / t ^ 2 - 1 / t| ≤ (z - y) ^ 2 / t ^ 2 + 1 / t :=
      (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
    have h1 : (z - y) ^ 2 / t ^ 2 ≤ 4 * (z - y) ^ 2 / s ^ 2 := by
      calc (z - y) ^ 2 / t ^ 2 ≤ (z - y) ^ 2 / (s / 2) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [ht.1])
        _ = 4 * (z - y) ^ 2 / s ^ 2 := by field_simp [hs.ne']; ring
    have h2 : 1 / t ≤ 2 / s := by
      calc 1 / t ≤ 1 / (s / 2) := div_le_div_of_nonneg_left zero_le_one (by linarith) ht.1.le
        _ = 2 / s := by field_simp [hs.ne']
    linarith

private lemma hasDerivAt_gaussianHeatSemigroup_and_int {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ}
    {A B : ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2) (y : ℝ) :
    Integrable (fun z ↦ (1 / 2 : ℝ) *
      (((z - y) ^ 2 / s ^ 2 - 1 / s) * gaussianPDFReal y s.toNNReal z) * f z) volume ∧
    HasDerivAt (fun t ↦ gaussianHeatSemigroup t f y)
      (∫ z, (1 / 2 : ℝ) *
        (((z - y) ^ 2 / s ^ 2 - 1 / s) * gaussianPDFReal y s.toNNReal z) * f z) s := by
  let A' := max A 0; let B' := max B 0; let v2 : ℝ≥0 := (2 * s).toNNReal
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z ↦ gaussianPDFReal y t.toNNReal z * f z)
    (F' := fun t z ↦ (1 / 2 : ℝ) * (((z - y) ^ 2 / t ^ 2 - 1 / t) *
      gaussianPDFReal y t.toNNReal z) * f z)
    (s := Ioo (s / 2) (2 * s)) (Ioo_mem_nhds (by linarith) (by linarith))
    (by filter_upwards [Ioi_mem_nhds hs] with t _
        exact (measurable_gaussianPDFReal y t.toNNReal).aestronglyMeasurable.mul hf_meas)
    (integrable_gaussianPDFReal_mul_of_quad_bound hs hf_meas hf_bound y)
    (((by fun_prop : Measurable fun z : ℝ ↦ (1 / 2 : ℝ) *
      (((z - y) ^ 2 / s ^ 2 - 1 / s) * gaussianPDFReal y s.toNNReal z)).aestronglyMeasurable).mul
      hf_meas)
    (ae_of_all _ fun z t ht ↦ by
      obtain ⟨hG_le, hc_le⟩ := gaussianPDFReal_le_of_mem_Ioo hs ht y z
      have hf_le : |f z| ≤ A' + B' * z ^ 2 := (hf_bound z).trans (add_le_add (le_max_left A 0)
        (mul_le_mul_of_nonneg_right (le_max_left B 0) (sq_nonneg z)))
      have hG_nn := gaussianPDFReal_nonneg y t.toNNReal z
      have hG2_nn := gaussianPDFReal_nonneg y v2 z
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hG_nn]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul hc_le hG_le hG_nn (by positivity)) (by norm_num : (0 : ℝ) ≤ 1 / 2))
        hf_le (abs_nonneg _) (by positivity)).trans_eq (by ring))
    (integrable_quad_mul_quad_gaussianPDFReal (toNNReal_ne_zero_of_pos (by linarith))
      y (4 / s ^ 2) (2 / s) A' B')
    (ae_of_all _ fun z t ht ↦ (hasDerivAt_gaussianPDFReal_time (by linarith [ht.1]) y z).mul_const
      (f z))
  refine ⟨hres.1, hres.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioi_mem_nhds hs] with t ht; exact gaussianHeatSemigroup_of_pos ht f y

/-- Differentiation under the integral sign for `gaussianHeatSemigroup` on `ℝ` at `0 < s` under
quadratic growth. -/
theorem hasDerivAt_gaussianHeatSemigroup {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} {A B : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2) (y : ℝ) :
    HasDerivAt (fun t ↦ gaussianHeatSemigroup t f y)
      (∫ z, (1 / 2 : ℝ) *
        (((z - y) ^ 2 / s ^ 2 - 1 / s) * gaussianPDFReal y s.toNNReal z) * f z) s :=
  (hasDerivAt_gaussianHeatSemigroup_and_int hs hf_meas hf_bound y).2

/-- If `f` is continuous with quadratic growth, then `s ↦ gaussianHeatSemigroup s f y` is
continuous on all of `ℝ` (constant on `(-∞, 0]`, smooth on `(0, ∞)`, right-continuous at `0`). -/
theorem continuous_gaussianHeatSemigroup {f : ℝ → ℝ} {A B : ℝ}
    (hf_cont : Continuous f) (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2) (y : ℝ) :
    Continuous (fun s ↦ gaussianHeatSemigroup s f y) := by
  rw [continuous_iff_continuousAt]; intro s
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · refine (continuousAt_const (y := f y)).congr ?_
    filter_upwards [Iio_mem_nhds hs_neg] with t ht
    exact (gaussianHeatSemigroup_of_nonpos (le_of_lt ht) f y).symm
  · have hleft : Tendsto (fun t ↦ gaussianHeatSemigroup t f y) (𝓝[≤] (0 : ℝ)) (𝓝 (f y)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (gaussianHeatSemigroup_of_nonpos ht f y).symm
    rw [ContinuousAt, gaussianHeatSemigroup_zero, ← nhdsWithin_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      nhdsWithin_union, tendsto_sup]
    exact ⟨hleft, tendsto_gaussianHeatSemigroup_zero hf_cont hf_bound y⟩
  · exact (hasDerivAt_gaussianHeatSemigroup hs_pos hf_cont.aestronglyMeasurable
      hf_bound y).continuousAt

end OneDimHeatPDEAndContinuity

/-! ### Double Integration by Parts Off a Finite Exception Set -/

section VariationalInequality

private lemma integral_mul_deriv_eq_of_finset {S : Finset ℝ} {u u' v v' : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v)
    (huu' : ∀ x, HasDerivAt u (u' x) x) (hvv' : ∀ x ∉ (S : Set ℝ), HasDerivAt v (v' x) x) :
    ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → (S.filter (fun x ↦ a < x ∧ x < b)).card ≤ n →
      IntervalIntegrable u' volume a b → IntervalIntegrable v' volume a b →
      ∫ x in a..b, u x * v' x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x := by
  intro n; induction n with
  | zero =>
    intro a b hab hcard hu' hv'
    have hempty := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu.continuousOn hv.continuousOn (fun x _ ↦ huu' x) (fun x hx ↦ hvv' x fun hxS ↦ ?_) hu' hv'
    rw [min_eq_left hab, max_eq_right hab] at hx
    exact absurd (hempty ▸ Finset.mem_filter.mpr ⟨hxS, hx.1, hx.2⟩) (Finset.notMem_empty x)
  | succ n ih =>
    intro a b hab hcard hu' hv'
    by_cases hne : (S.filter (fun x ↦ a < x ∧ x < b)).Nonempty
    · obtain ⟨c, hc⟩ := hne
      have ⟨_, hac, hcb⟩ := Finset.mem_filter.mp hc
      have hcard1 : (S.filter (fun x ↦ a < x ∧ x < c)).card ≤ n := Nat.lt_succ_iff.mp <|
        (Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun x hx ↦ by
          have ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨h1, h2, h3.trans hcb⟩).mpr ⟨c, hc, by simp⟩).trans_le hcard
      have hcard2 : (S.filter (fun x ↦ c < x ∧ x < b)).card ≤ n := Nat.lt_succ_iff.mp <|
        (Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun x hx ↦ by
          have ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨h1, hac.trans h2, h3⟩).mpr ⟨c, hc, by simp⟩).trans_le hcard
      have hsub1 : uIcc a c ⊆ uIcc a b := by
        rw [uIcc_of_le hac.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hcb.le
      have hsub2 : uIcc c b ⊆ uIcc a b := by
        rw [uIcc_of_le hcb.le, uIcc_of_le hab]; exact Icc_subset_Icc_left hac.le
      rw [(intervalIntegral.integral_add_adjacent_intervals
            ((hv'.mono_set hsub1).continuousOn_mul hu.continuousOn)
            ((hv'.mono_set hsub2).continuousOn_mul hu.continuousOn)).symm,
          ih a c hac.le hcard1 (hu'.mono_set hsub1) (hv'.mono_set hsub1),
          ih c b hcb.le hcard2 (hu'.mono_set hsub2) (hv'.mono_set hsub2),
          (intervalIntegral.integral_add_adjacent_intervals
            ((hu'.mono_set hsub1).mul_continuousOn hv.continuousOn)
            ((hu'.mono_set hsub2).mul_continuousOn hv.continuousOn)).symm]; ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; exact ih a b hab (by simp [hne]) hu' hv'

private lemma intervalIntegrable_of_continuousOn_compl_finset {S : Finset ℝ} {h : ℝ → ℝ}
    {R M : ℝ} (hR : 0 < R) (hcont : ContinuousOn h (S : Set ℝ)ᶜ)
    (hbdd : ∀ z ∈ Icc (-R) R, z ∉ (S : Set ℝ) → |h z| ≤ M) :
    IntervalIntegrable h volume (-R) R := by
  have hae : (Icc (-R) R \ (S : Set ℝ) : Set ℝ) =ᵐ[volume] Icc (-R) R :=
    sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (S.finite_toSet.measure_zero volume))
  have hm : MeasurableSet (Icc (-R) R \ (S : Set ℝ)) :=
    measurableSet_Icc.diff S.finite_toSet.measurableSet
  have hint : IntegrableOn h (Icc (-R) R \ (S : Set ℝ)) volume := by
    refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono sdiff_subset) measure_Icc_lt_top)
      ((hcont.mono (fun _ hx ↦ hx.2 :
        Icc (-R) R \ (S : Set ℝ) ⊆ (S : Set ℝ)ᶜ)).aestronglyMeasurable hm) M ?_
    filter_upwards [ae_restrict_mem hm] with z hz; rw [Real.norm_eq_abs]; exact hbdd z hz.1 hz.2
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
    (by rwa [IntegrableOn, ← Measure.restrict_congr_set hae])

private lemma tendsto_abs_cube_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (y : ℝ) :
    Tendsto (fun R : ℝ ↦ |R| ^ 3 * Real.exp (-c * (R - y) ^ 2)) atTop (𝓝 0) := by
  have h1 : ∀ᶠ R : ℝ in atTop,
      |R| ^ 3 * Real.exp (-c * (R - y) ^ 2) ≤
        8 * ((R - y) ^ 2) ^ 3 * Real.exp (-c * (R - y) ^ 2) := by
    filter_upwards [eventually_ge_atTop (2 * |y| + 2)] with R hR
    have hR_pos : 0 ≤ R := by linarith [abs_nonneg y]
    have hsub : 1 ≤ R - y := by linarith [le_abs_self y]
    have hsq : R - y ≤ (R - y) ^ 2 := by nlinarith
    have hpow : |R| ^ 3 ≤ 8 * ((R - y) ^ 2) ^ 3 := by
      rw [abs_of_nonneg hR_pos]
      calc R ^ 3 ≤ (2 * (R - y)) ^ 3 := pow_le_pow_left₀ hR_pos (by linarith [le_abs_self y]) 3
        _ = 8 * (R - y) ^ 3 := by ring
        _ ≤ 8 * ((R - y) ^ 2) ^ 3 := by gcongr
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
  have htop : Tendsto (fun R : ℝ ↦ 8 * ((R - y) ^ 2) ^ 3 * Real.exp (-c * (R - y) ^ 2))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun R : ℝ ↦ c * (R - y) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_id.atTop_add tendsto_const_nhds)).const_mul_atTop hc
    have hbase := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp harg).const_mul (8 / c ^ 3)
    rw [mul_zero] at hbase
    refine hbase.congr fun R ↦ ?_; simp only [Function.comp_apply]
    rw [← mul_assoc, show 8 / c ^ 3 * (c * (R - y) ^ 2) ^ 3 = 8 * ((R - y) ^ 2) ^ 3 by
      rw [mul_pow]; field_simp [pow_ne_zero 3 hc.ne'],
      show -(c * (R - y) ^ 2) = -c * (R - y) ^ 2 by ring]
  exact squeeze_zero' (Eventually.of_forall fun R ↦ by positivity) h1 htop

private lemma tendsto_boundary_term {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} {A B K : ℝ}
    (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2)
    (hf'_bound : ∀ z, |deriv f z| ≤ K * (1 + |z|)) (y : ℝ) :
    Tendsto (fun R : ℝ ↦
      (1 / 2 : ℝ) * (((-((R - y) / s) * gaussianPDFReal y s.toNNReal R) * f R -
          gaussianPDFReal y s.toNNReal R * deriv f R) -
        ((-((-R - y) / s) * gaussianPDFReal y s.toNNReal (-R)) * f (-R) -
          gaussianPDFReal y s.toNNReal (-R) * deriv f (-R)))) atTop (𝓝 0) := by
  have hc : 0 < (2 * s)⁻¹ := by positivity
  let A' := max A 0; let B' := max B 0; let K' := max K 0; let κ := (√(2 * π * s))⁻¹
  let C : ℝ := κ * ((1 + |y|) / s * (A' + B') * 4 + K' * 2)
  have hpt : ∀ z : ℝ, 1 ≤ |z| → |(-((z - y) / s) * gaussianPDFReal y s.toNNReal z) * f z -
      gaussianPDFReal y s.toNNReal z * deriv f z| ≤
      C * (|z| ^ 3 * Real.exp (-(2 * s)⁻¹ * (z - y) ^ 2)) := fun z hz1 ↦ by
    have hG_nn := gaussianPDFReal_nonneg y s.toNNReal z
    have hGz : gaussianPDFReal y s.toNNReal z = κ * Real.exp (-(2 * s)⁻¹ * (z - y) ^ 2) := by
      simp only [κ, gaussianPDFReal_def, Real.coe_toNNReal s hs.le]; congr 2; ring
    have hzy : |z - y| / s ≤ ((1 + |y|) / s) * (2 * |z|) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by nlinarith [abs_sub z y, abs_nonneg y]) hs.le
    have hf_le : |f z| ≤ (A' + B') * (2 * |z| ^ 2) := by
      have h1 : |f z| ≤ A' + B' * |z| ^ 2 := by
        rw [sq_abs]; exact (hf_bound z).trans (add_le_add (le_max_left A 0)
          (mul_le_mul_of_nonneg_right (le_max_left B 0) (sq_nonneg z)))
      nlinarith [sq_nonneg (|z| - 1), le_max_right A 0, le_max_right B 0]
    have hf'_le : |deriv f z| ≤ K' * (2 * |z| ^ 3) :=
      ((hf'_bound z).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity))).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (le_max_right K 0))
    have hp1 : |z - y| / s * |f z| ≤ ((1 + |y|) / s * (A' + B') * 4) * |z| ^ 3 :=
      (mul_le_mul hzy hf_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have htri := abs_sub ((-((z - y) / s) * gaussianPDFReal y s.toNNReal z) * f z)
      (gaussianPDFReal y s.toNNReal z * deriv f z)
    rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos hs, abs_of_nonneg hG_nn,
      abs_mul, abs_of_nonneg hG_nn] at htri
    have hle : gaussianPDFReal y s.toNNReal z * (|z - y| / s * |f z| + |deriv f z|) ≤
        C * (|z| ^ 3 * Real.exp (-(2 * s)⁻¹ * (z - y) ^ 2)) :=
      (mul_le_mul_of_nonneg_left (add_le_add hp1 hf'_le) hG_nn).trans_eq
        (by rw [hGz]; simp only [C]; ring)
    linarith
  have hlim : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      Tendsto (fun R : ℝ ↦ (-((sgn * R - y) / s) * gaussianPDFReal y s.toNNReal (sgn * R)) *
        f (sgn * R) - gaussianPDFReal y s.toNNReal (sgn * R) * deriv f (sgn * R)) atTop (𝓝 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm'
      (a := fun R ↦ C * (|R| ^ 3 * Real.exp (-(2 * s)⁻¹ * (R - sgn * y) ^ 2))) ?_
      (by have h := (tendsto_abs_cube_mul_exp_neg_sq hc (sgn * y)).const_mul C; rwa [mul_zero] at h)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsq : (sgn * R - y) ^ 2 = (R - sgn * y) ^ 2 := by rcases hsgn with rfl | rfl <;> ring
    rw [Real.norm_eq_abs]; simpa only [abs_mul, hsgn_abs, one_mul, hsq] using hpt (sgn * R)
      (by rw [abs_mul, hsgn_abs, one_mul, abs_of_nonneg (by linarith)]; exact hR)
  have hpos := hlim 1 (Or.inl rfl); simp only [one_mul] at hpos
  have hneg := hlim (-1) (Or.inr rfl); simp only [neg_one_mul] at hneg
  simpa using (hpos.sub hneg).const_mul (1 / 2 : ℝ)

/-- Generator lower bound for a globally $C^1$, piecewise-$C^2$ function `f` off a finite exception
set `S : Finset ℝ`: if `α * f z ≤ (1 / 2) * f'' z + g z` off `S`, then
`α * P_s f y - P_s g y ≤ deriv (P_· f y) s` for `0 < s`. -/
theorem deriv_gaussianHeatSemigroup_ge_of_variational_ineq {s : ℝ} (hs : 0 < s)
    {α : ℝ} {f g : ℝ → ℝ} {S : Finset ℝ} {A B K Ag Bg : ℝ}
    (hf_diff : Differentiable ℝ f) (hf'_cont : Continuous (deriv f))
    (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2) (hf'_bound : ∀ z, |deriv f z| ≤ K * (1 + |z|))
    (hf'_diff : ∀ z ∉ (S : Set ℝ), DifferentiableAt ℝ (deriv f) z)
    (hf''_cont : ContinuousOn (deriv (deriv f)) (S : Set ℝ)ᶜ)
    (hf''_loc_bdd : ∀ R > 0, ∃ M, ∀ z ∈ Icc (-R) R, z ∉ (S : Set ℝ) → |deriv (deriv f) z| ≤ M)
    (hg_cont : Continuous g) (hg_bound : ∀ z, |g z| ≤ Ag + Bg * z ^ 2)
    (h_var : ∀ z ∉ (S : Set ℝ), α * f z ≤ (1 / 2 : ℝ) * deriv (deriv f) z + g z) (y : ℝ) :
    α * gaussianHeatSemigroup s f y - gaussianHeatSemigroup s g y ≤
      deriv (fun t ↦ gaussianHeatSemigroup t f y) s := by
  have hf_cont := hf_diff.continuous
  have hdp := hasDerivAt_gaussianHeatSemigroup_and_int hs hf_cont.aestronglyMeasurable hf_bound y
  rw [hdp.2.deriv]
  let G := gaussianPDFReal y s.toNNReal
  let G' : ℝ → ℝ := fun z ↦ -((z - y) / s) * G z
  let G'' : ℝ → ℝ := fun z ↦ ((z - y) ^ 2 / s ^ 2 - 1 / s) * G z
  have hG_cont : Continuous G := by
    rw [show G = fun z ↦ (√(2 * π * s))⁻¹ * Real.exp (-(z - y) ^ 2 / (2 * s)) by
      ext z; simp [G, gaussianPDFReal_def, Real.coe_toNNReal s hs.le]]; fun_prop
  have h_ibp : ∀ᶠ R : ℝ in atTop, (1 / 2 : ℝ) * ((G' R * f R - G R * deriv f R) -
        (G' (-R) * f (-R) - G (-R) * deriv f (-R))) + ∫ z in (-R)..R, G z * (α * f z - g z) ≤
      ∫ z in (-R)..R, (1 / 2 : ℝ) * G'' z * f z := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    obtain ⟨M, hM⟩ := hf''_loc_bdd R hR
    have hf''_int := intervalIntegrable_of_continuousOn_compl_finset hR hf''_cont hM
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -R) (b := R) (u := f) (u' := deriv f) (v := G') (v' := G'')
      (fun z _ ↦ (hf_diff z).hasDerivAt) (fun z _ ↦ hasDerivAt_gaussianPDFReal_space_deriv hs y z)
      (hf'_cont.intervalIntegrable (-R) R)
      (((by fun_prop : Continuous fun z : ℝ ↦ (z - y) ^ 2 / s ^ 2 - 1 / s).mul
        hG_cont).intervalIntegrable (-R) R)
    have h2 := integral_mul_deriv_eq_of_finset (S := S) (u := G) (u' := G') (v := deriv f)
      (v' := deriv (deriv f)) hG_cont hf'_cont
      (fun z ↦ hasDerivAt_gaussianPDFReal_space hs y z) (fun z hz ↦ (hf'_diff z hz).hasDerivAt)
      (S.filter (fun x ↦ -R < x ∧ x < R)).card (-R) R (by linarith) le_rfl
      (((by fun_prop : Continuous fun z : ℝ ↦ -((z - y) / s)).mul hG_cont).intervalIntegrable
        (-R) R) hf''_int
    have h_dbl : ∫ z in (-R)..R, (1 / 2 : ℝ) * G'' z * f z = (1 / 2 : ℝ) *
        ((G' R * f R - G R * deriv f R) - (G' (-R) * f (-R) - G (-R) * deriv f (-R))) +
        ∫ z in (-R)..R, G z * ((1 / 2 : ℝ) * deriv (deriv f) z) := by
      rw [show ∫ z in (-R)..R, (1 / 2 : ℝ) * G'' z * f z = (1 / 2 : ℝ) * ∫ z in (-R)..R, f z * G'' z
            by rw [← intervalIntegral.integral_const_mul]; congr 1 with z; ring,
          show ∫ z in (-R)..R, G z * ((1 / 2 : ℝ) * deriv (deriv f) z) =
            (1 / 2 : ℝ) * ∫ z in (-R)..R, G z * deriv (deriv f) z by
            rw [← intervalIntegral.integral_const_mul]; congr 1 with z; ring,
          h1, show ∫ z in (-R)..R, deriv f z * G' z = ∫ z in (-R)..R, G' z * deriv f z by
            congr 1 with z; ring]; linarith
    rw [h_dbl]
    refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith)
      ((hG_cont.mul ((hf_cont.const_mul α).sub hg_cont)).intervalIntegrable (-R) R)
      ((hf''_int.const_mul (1 / 2)).continuousOn_mul hG_cont.continuousOn) ?_)
    have hae : ∀ᵐ z ∂volume, z ∉ (S : Set ℝ) := by
      rw [ae_iff]; simpa using S.finite_toSet.measure_zero volume
    filter_upwards [ae_restrict_of_ae hae] with z hz
    exact mul_le_mul_of_nonneg_left (by linarith [h_var z hz]) (gaussianPDFReal_nonneg _ _ _)
  have hf := integrable_gaussianPDFReal_mul_of_quad_bound hs hf_cont.aestronglyMeasurable hf_bound y
  have hg := integrable_gaussianPDFReal_mul_of_quad_bound hs hg_cont.aestronglyMeasurable hg_bound y
  have hfg : (fun z ↦ G z * (α * f z - g z)) = fun z ↦ α * (G z * f z) - G z * g z := by
    ext z; ring
  have h2 : Tendsto (fun R : ℝ ↦ ∫ z in (-R)..R, G z * (α * f z - g z)) atTop
      (𝓝 (α * gaussianHeatSemigroup s f y - gaussianHeatSemigroup s g y)) := by
    rw [show α * gaussianHeatSemigroup s f y - gaussianHeatSemigroup s g y =
        ∫ z, G z * (α * f z - g z) by
      rw [hfg, integral_sub (hf.const_mul α) hg, integral_const_mul,
        gaussianHeatSemigroup_of_pos hs, gaussianHeatSemigroup_of_pos hs]]
    exact intervalIntegral_tendsto_integral (by rw [hfg]; exact (hf.const_mul α).sub hg)
      tendsto_neg_atTop_atBot tendsto_id
  have ht_lhs := (tendsto_boundary_term hs hf_bound hf'_bound y).add h2
  rw [zero_add] at ht_lhs
  exact le_of_tendsto_of_tendsto ht_lhs
    (intervalIntegral_tendsto_integral hdp.1 tendsto_neg_atTop_atBot tendsto_id) h_ibp

/-- Integrated discounted differential inequality for the 1D Gaussian heat semigroup: under
piecewise-$C^2$ regularity off `S : Finset ℝ` and `α * f z ≤ (1 / 2) * f'' z + g z` for `z ∉ S`,
we have `-∫ s in 0..h, exp (-α * s) * P_s g y ≤ exp (-α * h) * P_h f y - f y` for `0 ≤ h`. -/
theorem discounted_gaussianHeatSemigroup_sub_ge {h : ℝ} (hh : 0 ≤ h)
    {α : ℝ} {f g : ℝ → ℝ} {S : Finset ℝ} {A B K Ag Bg : ℝ}
    (hf_diff : Differentiable ℝ f) (hf'_cont : Continuous (deriv f))
    (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2) (hf'_bound : ∀ z, |deriv f z| ≤ K * (1 + |z|))
    (hf'_diff : ∀ z ∉ (S : Set ℝ), DifferentiableAt ℝ (deriv f) z)
    (hf''_cont : ContinuousOn (deriv (deriv f)) (S : Set ℝ)ᶜ)
    (hf''_loc_bdd : ∀ R > 0, ∃ M, ∀ z ∈ Icc (-R) R, z ∉ (S : Set ℝ) → |deriv (deriv f) z| ≤ M)
    (hg_cont : Continuous g) (hg_bound : ∀ z, |g z| ≤ Ag + Bg * z ^ 2)
    (h_var : ∀ z ∉ (S : Set ℝ), α * f z ≤ (1 / 2 : ℝ) * deriv (deriv f) z + g z) (y : ℝ) :
    -∫ s in (0 : ℝ)..h, Real.exp (-α * s) * gaussianHeatSemigroup s g y ≤
      Real.exp (-α * h) * gaussianHeatSemigroup h f y - f y := by
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * gaussianHeatSemigroup s g y
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * gaussianHeatSemigroup s f y + ∫ t in (0 : ℝ)..s, ψ t
  have hψ_cont : Continuous ψ := (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-α * s)).mul
    (continuous_gaussianHeatSemigroup hg_cont hg_bound y)
  have hΦ_deriv : ∀ s ∈ Ioo (0 : ℝ) h, HasDerivAt Φ (Real.exp (-α * s) *
      (deriv (fun t ↦ gaussianHeatSemigroup t f y) s -
        α * gaussianHeatSemigroup s f y + gaussianHeatSemigroup s g y)) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun t ↦ Real.exp (-α * t)) (-α * Real.exp (-α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-α)).exp
    have h2 := (hasDerivAt_gaussianHeatSemigroup hs.1 hf_diff.continuous.aestronglyMeasurable
      hf_bound y).differentiableAt.hasDerivAt
    refine ((h1.mul h2).add (hψ_cont.integral_hasStrictDerivAt 0 s).hasDerivAt).congr_deriv ?_
    dsimp only [ψ]; ring
  have hmono : MonotoneOn Φ (Icc 0 h) := monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
    (((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-α * s)).mul
      (continuous_gaussianHeatSemigroup hf_diff.continuous hf_bound y)).add
      (continuous_iff_continuousAt.mpr fun s ↦
        (hψ_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.continuousAt)).continuousOn
    (by rw [interior_Icc]; exact fun s hs ↦ (hΦ_deriv s hs).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro s hs; rw [(hΦ_deriv s hs).deriv]
        have := deriv_gaussianHeatSemigroup_ge_of_variational_ineq hs.1 hf_diff hf'_cont
          hf_bound hf'_bound hf'_diff hf''_cont hf''_loc_bdd hg_cont hg_bound h_var y
        exact mul_nonneg (Real.exp_nonneg _) (by linarith))
  have hle := hmono (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  have h0 : Φ 0 = f y := by simp [Φ]
  linarith

/-- Specialization of `discounted_gaussianHeatSemigroup_sub_ge` to the quadratic running cost
`g z = lam * z ^ 2`, evaluating `(P_s g)(y) = lam * (y ^ 2 + s)` explicitly on `[0, h]`. -/
theorem discounted_gaussianHeatSemigroup_sub_ge_quad {h : ℝ} (hh : 0 ≤ h)
    {α lam : ℝ} {f : ℝ → ℝ} {S : Finset ℝ} {A B K : ℝ}
    (hf_diff : Differentiable ℝ f) (hf'_cont : Continuous (deriv f))
    (hf_bound : ∀ z, |f z| ≤ A + B * z ^ 2) (hf'_bound : ∀ z, |deriv f z| ≤ K * (1 + |z|))
    (hf'_diff : ∀ z ∉ (S : Set ℝ), DifferentiableAt ℝ (deriv f) z)
    (hf''_cont : ContinuousOn (deriv (deriv f)) (S : Set ℝ)ᶜ)
    (hf''_loc_bdd : ∀ R > 0, ∃ M, ∀ z ∈ Icc (-R) R, z ∉ (S : Set ℝ) → |deriv (deriv f) z| ≤ M)
    (h_var : ∀ z ∉ (S : Set ℝ), α * f z ≤ (1 / 2 : ℝ) * deriv (deriv f) z + lam * z ^ 2)
    (y : ℝ) :
    -lam * ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (y ^ 2 + s) ≤
      Real.exp (-α * h) * gaussianHeatSemigroup h f y - f y := by
  have hbase := discounted_gaussianHeatSemigroup_sub_ge hh hf_diff hf'_cont hf_bound hf'_bound
    hf'_diff hf''_cont hf''_loc_bdd (g := fun z ↦ lam * z ^ 2) (Ag := 0) (Bg := |lam|)
    (by fun_prop) (fun z ↦ by rw [abs_mul, zero_add, abs_of_nonneg (sq_nonneg z)]) h_var y
  have hint_eq : ∫ s in (0 : ℝ)..h,
      Real.exp (-α * s) * gaussianHeatSemigroup s (fun z ↦ lam * z ^ 2) y =
      lam * ∫ s in (0 : ℝ)..h, Real.exp (-α * s) * (y ^ 2 + s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hh] at hs; rw [gaussianHeatSemigroup_mul_sq hs.1]; ring
  rw [hint_eq] at hbase; linarith

end VariationalInequality

/-! ### Non-Vacuity and Sharpness Examples -/

section Examples

-- Positive smooth witness on `ℝ`: `f z = z ^ 2`, `α = 0`, `g = 0`, `S = ∅`.
example {h : ℝ} (hh : 0 ≤ h) (y : ℝ) :
    0 ≤ Real.exp (-0 * h) * gaussianHeatSemigroup h (fun z ↦ z ^ 2) y - y ^ 2 ∧
      gaussianHeatSemigroup h (fun z ↦ z ^ 2) y - y ^ 2 = h := by
  have hd1 : deriv (fun z : ℝ ↦ z ^ 2) = fun z ↦ 2 * z := by
    ext z; exact (hasDerivAt_pow 2 z).deriv.trans (by ring)
  have hd2 : deriv (deriv (fun z : ℝ ↦ z ^ 2)) = fun _ ↦ 2 := by ext z; rw [hd1]; simp
  have hbound := discounted_gaussianHeatSemigroup_sub_ge hh (α := 0) (f := fun z ↦ z ^ 2)
    (g := fun _ ↦ 0) (S := ∅) (A := 0) (B := 1) (K := 2) (Ag := 0) (Bg := 0)
    (by fun_prop) (by rw [hd1]; fun_prop) (fun z ↦ by simp [abs_of_nonneg (sq_nonneg z)])
    (fun z ↦ by rw [hd1, abs_mul, abs_of_nonneg (by positivity)]; linarith [abs_nonneg z])
    (fun z _ ↦ by rw [hd1]; fun_prop) (by rw [hd2]; exact continuousOn_const)
    (fun _ _ ↦ ⟨2, fun z _ _ ↦ by rw [hd2]; norm_num⟩) continuous_const (fun _ ↦ by simp)
    (fun z _ ↦ by rw [hd2]; norm_num) y
  simp only [gaussianHeatSemigroup_const, mul_zero, intervalIntegral.integral_zero] at hbound
  exact ⟨by simpa using hbound, by rw [gaussianHeatSemigroup_sq hh]; ring⟩

-- Positive piecewise-`C^1` witness with non-empty exception set `S = {0}`: `f z = (max 0 z) ^ 2`.
example :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ Continuous (deriv f) ∧ ¬ DifferentiableAt ℝ (deriv f) 0 ∧
      (∀ h ≥ 0, ∀ y, f y ≤ gaussianHeatSemigroup h f y) := by
  let f : ℝ → ℝ := fun z ↦ max 0 z ^ 2
  have hfd : ∀ z : ℝ, HasDerivAt f (2 * max 0 z) z := fun z ↦ by
    rcases lt_trichotomy z 0 with hlt | rfl | hgt
    · exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0); simp [f,
          max_eq_left hx.le])).congr_deriv (by simp [max_eq_left hlt.le])
    · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
      refine squeeze_zero_norm (a := fun x : ℝ ↦ |x|) (fun x ↦ ?_)
        (by simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds)
      dsimp only [f]
      rw [slope_def_field, max_self, zero_pow two_ne_zero, sub_zero, sub_zero, Real.norm_eq_abs]
      rcases le_total x 0 with hx | hx
      · simp [max_eq_left hx, abs_nonneg]
      · by_cases hx0 : x = 0
        · simp [hx0]
        · rw [max_eq_right hx, abs_div, abs_pow, abs_of_nonneg hx, pow_two,
            mul_div_cancel_right₀ _ hx0]
    · exact ((hasDerivAt_pow 2 z).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x); simp [f,
          max_eq_right hx.le])).congr_deriv (by simp [max_eq_right hgt.le])
  have hd1 : deriv f = fun z ↦ 2 * max 0 z := funext fun z ↦ (hfd z).deriv
  have hnd : ¬ DifferentiableAt ℝ (deriv f) 0 := fun hd ↦ by
    have hL := hd.hasDerivAt; rw [hasDerivAt_iff_tendsto_slope] at hL
    have hl : Tendsto (slope (deriv f) 0) (𝓝[<] 0) (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
      simp [slope_def_field, hd1, max_eq_left hx.le])
    have hr : Tendsto (slope (deriv f) 0) (𝓝[>] 0) (𝓝 2) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      simp [slope_def_field, hd1, max_eq_right hx.le, hx.ne'])
    linarith [tendsto_nhds_unique (hL.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_lt hx)) hl,
      tendsto_nhds_unique (hL.mono_left (nhdsWithin_mono _ fun _ hx ↦ ne_of_gt hx)) hr]
  have hd2 : ∀ z ∉ (({0} : Finset ℝ) : Set ℝ), HasDerivAt (deriv f) (if z < 0 then 0 else 2) z :=
    fun z hz ↦ by
    rcases lt_or_gt_of_ne (by simpa using hz) with hlt | hgt
    · rw [ite_eq_left hlt]; exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0); simp [hd1, max_eq_left hx.le])
    · rw [ite_eq_right hgt.not_gt]
      exact (((hasDerivAt_id z).const_mul (2 : ℝ)).congr_deriv (by ring)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x); simp [hd1, max_eq_right hx.le])
  have hd2_cont : ContinuousOn (deriv (deriv f)) (({0} : Finset ℝ) : Set ℝ)ᶜ := fun z hz ↦ by
    rcases lt_or_gt_of_ne (by simpa using hz) with hlt | hgt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_ |>.continuousWithinAt
      filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0)
      rw [(hd2 x (by simpa using hx.ne)).deriv, ite_eq_left hx]
    · refine (continuousAt_const (y := (2 : ℝ))).congr ?_ |>.continuousWithinAt
      filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x)
      rw [(hd2 x (by simpa using hx.ne')).deriv, ite_eq_right hx.not_gt]
  have hc1 : Continuous (deriv f) := by
    rw [hd1]; exact continuous_const.mul (continuous_const.max continuous_id)
  refine ⟨f, fun z ↦ (hfd z).differentiableAt, hc1, hnd, fun h hh y ↦ ?_⟩
  have hbound := discounted_gaussianHeatSemigroup_sub_ge hh (α := 0) (f := f) (g := fun _ ↦ 0)
    (S := {0}) (A := 0) (B := 1) (K := 2) (Ag := 0) (Bg := 0)
    (fun z ↦ (hfd z).differentiableAt) hc1
    (fun z ↦ by
      rw [abs_of_nonneg (sq_nonneg _), zero_add, one_mul]
      rcases le_total z 0 with hz | hz
      · simp [f, max_eq_left hz, sq_nonneg]
      · simp [f, max_eq_right hz])
    (fun z ↦ by
      rw [hd1, abs_mul, abs_of_nonneg zero_le_two, abs_of_nonneg (le_max_left 0 z)]
      linarith [max_le (abs_nonneg z) (le_abs_self z)])
    (fun z hz ↦ (hd2 z hz).differentiableAt) hd2_cont
    (fun _ _ ↦ ⟨2, fun z _ hz ↦ by rw [(hd2 z hz).deriv]; split_ifs <;> norm_num⟩)
    continuous_const (fun _ ↦ by simp)
    (fun z hz ↦ by rw [(hd2 z hz).deriv]; split_ifs <;> norm_num) y
  simp only [gaussianHeatSemigroup_const, mul_zero, intervalIntegral.integral_zero,
    neg_zero, zero_mul, Real.exp_zero, one_mul] at hbound; linarith

-- Negative witness on `ℝ`: `f z = -(z ^ 2)` violates the lower bound for every `h > 0`.
example {h : ℝ} (hh : 0 < h) (y : ℝ) :
    (∀ z, (1 / 2 : ℝ) * deriv (deriv (fun z ↦ -(z ^ 2))) z < 0 * (-(z ^ 2))) ∧
      Real.exp (-0 * h) * gaussianHeatSemigroup h (fun z ↦ -(z ^ 2)) y - -(y ^ 2) = -h ∧
      Real.exp (-0 * h) * gaussianHeatSemigroup h (fun z ↦ -(z ^ 2)) y - -(y ^ 2) <
        -∫ s in (0 : ℝ)..h, Real.exp (-0 * s) * gaussianHeatSemigroup s (fun _ ↦ 0) y := by
  have hd1 : deriv (fun z : ℝ ↦ -(z ^ 2)) = fun z ↦ -(2 * z) := by
    ext z; exact (hasDerivAt_pow 2 z).fun_neg.deriv.trans (by ring)
  have hd2 : ∀ z, deriv (deriv (fun z : ℝ ↦ -(z ^ 2))) z = -2 := fun z ↦ by
    rw [hd1]; exact ((hasDerivAt_id z).const_mul (2 : ℝ)).fun_neg.deriv.trans (by ring)
  have heq : Real.exp (-0 * h) * gaussianHeatSemigroup h (fun z ↦ -(z ^ 2)) y - -(y ^ 2) = -h := by
    rw [gaussianHeatSemigroup_neg, gaussianHeatSemigroup_sq hh.le]; simp
  refine ⟨fun z ↦ by rw [hd2 z]; norm_num, heq, ?_⟩
  rw [heq]; simp only [gaussianHeatSemigroup_const, mul_zero, intervalIntegral.integral_zero,
    neg_zero]; linarith

end Examples

end ProbabilityTheory
