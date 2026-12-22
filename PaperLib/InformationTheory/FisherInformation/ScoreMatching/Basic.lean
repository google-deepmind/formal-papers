module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Analysis.Calculus.Gradient
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Density
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Topology.Algebra.Module.Trace

/-!
# Score Matching: Vector Divergence, Integration by Parts, and Objective Equivalences

Coordinate-free score matching theory on finite-dimensional real inner product spaces `E`,
developing the vector divergence `PaperLib.InformationTheory.divVec`, the logarithmic density
score `PaperLib.InformationTheory.densityScore`, whole-space integration by parts without compact
support assumptions, and the fundamental score matching equivalence theorems:

1. **Hyvärinen Implicit Score Matching** (`implicitScoreMatchingObj_eq_half_oracle_sub`): rewriting
   the expected squared score error against `μ = volume.withDensity (ENNReal.ofReal ∘ p)` in terms
   of `implicitScoreMatchingObj` and Fisher information (plus time-weighted `[0, T]` version
   `timeWeightedImplicitSM_eq_half_oracle_sub`).
2. **Vincent Conditional / Denoising Score Matching** (`conditionalScoreMatchingObj_eq_oracle_add`):
   relating the conditional score matching loss for a prior `p₀` and transition kernel `k` to the
   oracle score matching loss of the marginal density `p x = ∫ x₀, p₀ x₀ * k x₀ x ∂ν₀` up to an
   `s`-independent constant, including differentiation under the integral sign
   (`hasGradientAt_integral_smul_of_dominated`) and time-weighted `[0, T]` version
   `timeWeightedConditionalSM_eq_oracle_add`.
3. **Hutchinson / Sliced Score Matching** (`integral_slicedScoreIntegrand_eq_implicit`,
   `slicedScoreMatchingObj_eq_implicit`): unbiased trace estimation against any isotropic measure
   `ρ` with finite second moment (`stdGaussian_inner_mul_inner`).
4. **Unique Minimizer and `[Nontrivial]` `EuclideanSpace ℝ (Fin 2)` Witnesses**: nonnegativity and
   zero characterization of `oracleScoreMatchingObj`, exact 2D standard Gaussian evaluations
   (`oracle = 0`, `implicit = -1`), and negative witnesses (`s = 0` gives `0 > -1`; unnormalized
   `p = 1` with nonzero constant `s` violates integrability and
   `oracleScoreMatchingObj_eq_zero_iff`, and wrong-density Hyvärinen fails).

## Main declarations

- `PaperLib.InformationTheory.divVec`, `PaperLib.InformationTheory.divVec_def`,
  `PaperLib.InformationTheory.divVec_apply`, `PaperLib.InformationTheory.divVec_smul`,
  `PaperLib.InformationTheory.divVec_eq_sum_orthonormalBasis`,
  `PaperLib.InformationTheory.divVec_euclideanSpace`.
- `PaperLib.InformationTheory.densityScore`, `PaperLib.InformationTheory.densityScore_def`,
  `PaperLib.InformationTheory.densityScore_eq_inv_smul_gradient`,
  `PaperLib.InformationTheory.smul_densityScore_eq_gradient`,
  `PaperLib.InformationTheory.densityScore_exp`.
- `PaperLib.InformationTheory.tendsto_zero_and_integral_eq_zero_of_hasDerivAt`,
  `PaperLib.InformationTheory.integral_divVec_eq_zero_of_integrable_fderiv`,
  `PaperLib.InformationTheory.integral_divVec_eq_zero`,
  `PaperLib.InformationTheory.integral_mul_divVec_eq_neg_integral_inner_gradient`.
- `PaperLib.InformationTheory.oracleScoreMatchingObj`,
  `PaperLib.InformationTheory.implicitScoreMatchingObj`,
  `PaperLib.InformationTheory.timeWeightedOracleSM`,
  `PaperLib.InformationTheory.timeWeightedImplicitSM`,
  `PaperLib.InformationTheory.implicitScoreMatchingObj_eq_half_oracle_sub`,
  `PaperLib.InformationTheory.timeWeightedImplicitSM_eq_half_oracle_sub`,
  `PaperLib.InformationTheory.oracleScoreMatchingObj_nonneg`,
  `PaperLib.InformationTheory.oracleScoreMatchingObj_eq_zero_iff`,
  `PaperLib.InformationTheory.oracleScoreMatchingObj_eq_zero_iff_eq`.
- `PaperLib.InformationTheory.hasGradientAt_integral_smul_of_dominated`,
  `PaperLib.InformationTheory.conditionalScoreMatchingObj`,
  `PaperLib.InformationTheory.timeWeightedConditionalSM`,
  `PaperLib.InformationTheory.conditionalScoreMatchingObj_eq_oracle_add`,
  `PaperLib.InformationTheory.timeWeightedConditionalSM_eq_oracle_add`.
- `PaperLib.InformationTheory.stdGaussian_inner_mul_inner`,
  `PaperLib.InformationTheory.integral_norm_sq_stdGaussian`,
  `PaperLib.InformationTheory.integral_inner_apply_clm_eq_trace`,
  `PaperLib.InformationTheory.slicedScoreIntegrand`,
  `PaperLib.InformationTheory.slicedScoreMatchingObj`,
  `PaperLib.InformationTheory.integral_slicedScoreIntegrand_eq_implicit`,
  `PaperLib.InformationTheory.slicedScoreMatchingObj_eq_implicit`.
- `PaperLib.InformationTheory.stdGaussianPDF2D`,
  `PaperLib.InformationTheory.gaussian2D_oracle_eq_zero`,
  `PaperLib.InformationTheory.gaussian2D_implicit_eq_neg_one`,
  `PaperLib.InformationTheory.gaussian2D_zero_score_suboptimal`,
  `PaperLib.InformationTheory.unnormalized_const_one_fails_hyvarinen`,
  `PaperLib.InformationTheory.wrong_density_const_one_fails_hyvarinen`.

## References

* Zheyuan Hu, Zhongqiang Zhang, George Em Karniadakis, Kenji Kawaguchi, *Score-Based
  Physics-Informed Neural Networks for High-Dimensional Fokker-Planck Equations*,
  arXiv:2402.07465 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Gradient Interval RealInnerProductSpace Topology

namespace PaperLib.InformationTheory

/-! ### 1. Coordinate-Free Vector Divergence -/

section DivVec

section Normed

/-- Coordinate-free divergence $\nabla \cdot v(x) = \mathrm{tr}(Dv(x))$ of a vector field
`v : E → E` on a finite-dimensional real normed space `E`. -/
def divVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E → E) (x : E) : ℝ :=
  TauCeti.traceCLM ℝ E (fderiv ℝ v x)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Definitional equality for `divVec` as a function. -/
lemma divVec_def (v : E → E) :
    divVec v = fun x ↦ LinearMap.trace ℝ E (fderiv ℝ v x : E →ₗ[ℝ] E) := by
  funext x; exact TauCeti.traceCLM_apply _

/-- Pointwise evaluation formula for `divVec`. -/
lemma divVec_apply (v : E → E) (x : E) :
    divVec v x = LinearMap.trace ℝ E (fderiv ℝ v x : E →ₗ[ℝ] E) :=
  TauCeti.traceCLM_apply _

@[simp, grind =] theorem divVec_zero (x : E) : divVec (0 : E → E) x = 0 := by simp [divVec_apply]

@[simp] theorem divVec_const (c : E) (x : E) : divVec (fun _ : E ↦ c) x = 0 := by
  simp [divVec_apply]

@[simp, grind =] theorem divVec_fun_id (x : E) :
    divVec (fun y : E ↦ y) x = (Module.finrank ℝ E : ℝ) := by
  rw [divVec_apply, fderiv_fun_id]; exact LinearMap.trace_id ℝ E

theorem divVec_id (x : E) : divVec (id : E → E) x = (Module.finrank ℝ E : ℝ) := divVec_fun_id x

@[simp, grind =] theorem divVec_neg (v : E → E) (x : E) : divVec (-v) x = -divVec v x := by
  rw [divVec_apply, divVec_apply, fderiv_neg, ContinuousLinearMap.toLinearMap_neg, map_neg]

@[simp, grind =] theorem divVec_const_smul (c : ℝ) (v : E → E) (x : E) :
    divVec (c • v) x = c * divVec v x := by
  rw [divVec_apply, divVec_apply, fderiv_const_smul_field, Pi.smul_apply,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul]

@[simp] theorem divVec_add {v w : E → E} {x : E} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) : divVec (v + w) x = divVec v x + divVec w x := by
  rw [divVec_apply, divVec_apply, divVec_apply, fderiv_add hv hw,
    ContinuousLinearMap.toLinearMap_add, map_add]

@[simp] theorem divVec_sub {v w : E → E} {x : E} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) : divVec (v - w) x = divVec v x - divVec w x := by
  rw [divVec_apply, divVec_apply, divVec_apply, fderiv_sub hv hw,
    ContinuousLinearMap.toLinearMap_sub, map_sub]

/-- Local congruence of `divVec`: if `v =ᶠ[𝓝 x] w`, then `divVec v x = divVec w x`. -/
theorem eventuallyEq_divVec_eq {v w : E → E} {x : E} (h : v =ᶠ[𝓝 x] w) :
    divVec v x = divVec w x := by simp only [divVec_apply, h.fderiv_eq]

private lemma divVec_eq_traceCLM (v : E → E) :
    divVec v = fun x ↦ TauCeti.traceCLM ℝ E (fderiv ℝ v x) := rfl

/-- `divVec v` is Borel measurable for every vector field `v : E → E`. -/
@[fun_prop]
theorem measurable_divVec [MeasurableSpace E] [BorelSpace E] (v : E → E) :
    Measurable (divVec v) := by
  rw [divVec_eq_traceCLM]
  exact (TauCeti.traceCLM ℝ E).continuous.measurable.comp (measurable_fderiv ℝ v)

/-- If `v : E → E` is `C^n` at `x` with `m + 1 ≤ n`, then `divVec v` is `C^m` at `x`. -/
theorem contDiffAt_divVec {m n : WithTop ℕ∞} {v : E → E} {x : E}
    (hv : ContDiffAt ℝ n v x) (hm : m + 1 ≤ n) : ContDiffAt ℝ m (divVec v) x := by
  rw [divVec_eq_traceCLM]
  exact (TauCeti.traceCLM ℝ E).contDiff.contDiffAt.comp x (hv.fderiv_right hm)

/-- If `v : E → E` is `C^n` on `E` with `m + 1 ≤ n`, then `divVec v` is `C^m`. -/
theorem contDiff_divVec {m n : WithTop ℕ∞} {v : E → E}
    (hv : ContDiff ℝ n v) (hm : m + 1 ≤ n) : ContDiff ℝ m (divVec v) := by
  rw [divVec_eq_traceCLM]
  exact (TauCeti.traceCLM ℝ E).contDiff.comp (hv.fderiv_right hm)

/-- If `v : E → E` is `C^1`, then `divVec v` is continuous. -/
theorem continuous_divVec {v : E → E} (hv : ContDiff ℝ 1 v) :
    Continuous (divVec v) := (contDiff_divVec (m := 0) hv le_rfl).continuous

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- Product rule for `divVec`:
$\nabla \cdot (p v) = p\,\nabla \cdot v + \langle \nabla p, v \rangle$. -/
theorem divVec_smul {p : E → ℝ} {v : E → E} {x : E} (hp : DifferentiableAt ℝ p x)
    (hv : DifferentiableAt ℝ v x) :
    divVec (p • v) x = p x * divVec v x + ⟪gradient p x, v x⟫_ℝ := by
  rw [divVec_apply, divVec_apply, fderiv_smul hp hv, ContinuousLinearMap.toLinearMap_add,
    ContinuousLinearMap.toLinearMap_smul, map_add, map_smul, smul_eq_mul,
    ContinuousLinearMap.coe_smulRight, LinearMap.trace_smulRight, inner_gradient_left]
  rfl

omit [CompleteSpace E] in
/-- Orthonormal basis expansion of `divVec`:
$\nabla \cdot v(x) = \sum_i \langle b_i, Dv(x)(b_i) \rangle$. -/
theorem divVec_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (v : E → E) (x : E) : divVec v x = ∑ i, ⟪b i, fderiv ℝ v x (b i)⟫_ℝ := by
  rw [divVec_apply, LinearMap.trace_eq_sum_inner _ b]
  rfl

/-- Coordinate sum formula for `divVec` on `EuclideanSpace ℝ ι` at a differentiable point:
$\nabla \cdot v(x) = \sum_i \partial_{e_i} v_i(x)$. -/
theorem divVec_euclideanSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hv : DifferentiableAt ℝ v x) :
    divVec v x =
      ∑ i, fderiv ℝ (fun y : EuclideanSpace ℝ ι ↦ v y i) x (EuclideanSpace.single i 1) := by
  rw [divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun ι ℝ) v x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have happ := congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
    ((EuclideanSpace.proj i).hasFDerivAt.comp x hv.hasFDerivAt).fderiv
  simpa [Function.comp_def, PiLp.proj_apply] using happ.symm

end InnerProduct

end DivVec

/-! ### 2. Logarithmic Density Score -/

section DensityScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Logarithmic density score $\nabla \log p(x)$ of a scalar function `p : E → ℝ` at `x : E`. -/
def densityScore (p : E → ℝ) (x : E) : E :=
  gradient (fun y ↦ Real.log (p y)) x

/-- Definitional equality for `densityScore` as a function. -/
lemma densityScore_def (p : E → ℝ) :
    densityScore p = fun x ↦ gradient (fun y ↦ Real.log (p y)) x := by rfl

/-- Pointwise evaluation formula for `densityScore`. -/
lemma densityScore_apply (p : E → ℝ) (x : E) :
    densityScore p x = gradient (fun y ↦ Real.log (p y)) x := by rfl

/-- Gradient chain rule for `Real.log ∘ p` at a differentiable nonzero point. -/
theorem hasGradientAt_log_of_differentiableAt {p : E → ℝ} {x : E}
    (hp : DifferentiableAt ℝ p x) (hp0 : p x ≠ 0) :
    HasGradientAt (fun y ↦ Real.log (p y)) ((p x)⁻¹ • gradient p x) x :=
  (Real.hasDerivAt_log hp0).comp_hasGradientAt hp.hasGradientAt

/-- Logarithmic derivative identity $\nabla \log p(x) = p(x)^{-1} \nabla p(x)$ at a
differentiable nonzero point. -/
theorem densityScore_eq_inv_smul_gradient {p : E → ℝ} {x : E}
    (hp : DifferentiableAt ℝ p x) (hp0 : p x ≠ 0) :
    densityScore p x = (p x)⁻¹ • gradient p x :=
  (hasGradientAt_log_of_differentiableAt hp hp0).gradient

/-- Clearing the denominator: $p(x) \, \nabla \log p(x) = \nabla p(x)$ at a differentiable
nonzero point. -/
theorem smul_densityScore_eq_gradient {p : E → ℝ} {x : E}
    (hp : DifferentiableAt ℝ p x) (hp0 : p x ≠ 0) :
    p x • densityScore p x = gradient p x := by
  rw [densityScore_eq_inv_smul_gradient hp hp0, smul_smul, mul_inv_cancel₀ hp0, one_smul]

/-- The density score of the zero function vanishes everywhere. -/
@[simp, grind =]
theorem densityScore_zero (x : E) : densityScore (0 : E → ℝ) x = 0 := by simp [densityScore_apply]

/-- The density score of a constant function vanishes everywhere. -/
@[simp]
theorem densityScore_const (c : ℝ) (x : E) : densityScore (fun _ : E ↦ c) x = 0 := by
  simp [densityScore_apply]

/-- The density score of `Real.exp ∘ q` equals `gradient q`. -/
@[simp]
theorem densityScore_exp (q : E → ℝ) (x : E) :
    densityScore (fun y ↦ Real.exp (q y)) x = gradient q x := by simp [densityScore_apply]

/-- Scaling invariance of `densityScore` by a nonzero constant `c` at a continuous nonzero point. -/
@[simp]
theorem densityScore_const_mul {c : ℝ} (hc : c ≠ 0) {p : E → ℝ} {x : E}
    (hp : ContinuousAt p x) (hp0 : p x ≠ 0) :
    densityScore (fun y ↦ c * p y) x = densityScore p x := by
  have hne : ∀ᶠ y in 𝓝 x, p y ≠ 0 := hp.eventually_ne hp0
  have heq : (fun y ↦ Real.log (c * p y)) =ᶠ[𝓝 x] fun y ↦ Real.log c + Real.log (p y) :=
    hne.mono fun y hy ↦ Real.log_mul hc hy
  rw [densityScore_apply, densityScore_apply, heq.gradient_eq]
  simp [gradient, fderiv_const_add]

/-- Product rule for `densityScore`: $\nabla \log (p_1 p_2) = \nabla \log p_1 + \nabla \log p_2$. -/
theorem densityScore_mul {p₁ p₂ : E → ℝ} {x : E} (hp₁ : DifferentiableAt ℝ p₁ x)
    (hp₂ : DifferentiableAt ℝ p₂ x) (h₁ : p₁ x ≠ 0) (h₂ : p₂ x ≠ 0) :
    densityScore (fun y ↦ p₁ y * p₂ y) x = densityScore p₁ x + densityScore p₂ x := by
  have hm : DifferentiableAt ℝ (fun y ↦ p₁ y * p₂ y) x := hp₁.mul hp₂
  rw [densityScore_eq_inv_smul_gradient hm (mul_ne_zero h₁ h₂),
    densityScore_eq_inv_smul_gradient hp₁ h₁, densityScore_eq_inv_smul_gradient hp₂ h₂]
  have hgrad : gradient (fun y ↦ p₁ y * p₂ y) x =
      p₁ x • gradient p₂ x + p₂ x • gradient p₁ x := by
    apply (toDual ℝ E).injective
    simp only [toDual_gradient, map_add, map_smul]
    exact fderiv_fun_mul hp₁ hp₂
  rw [hgrad, smul_add, smul_smul, smul_smul, mul_inv]
  have h1 : (p₁ x)⁻¹ * (p₂ x)⁻¹ * p₁ x = (p₂ x)⁻¹ := by
    rw [mul_comm (p₁ x)⁻¹, mul_assoc, inv_mul_cancel₀ h₁, mul_one]
  have h2 : (p₁ x)⁻¹ * (p₂ x)⁻¹ * p₂ x = (p₁ x)⁻¹ := by
    rw [mul_assoc, inv_mul_cancel₀ h₂, mul_one]
  rw [h1, h2, add_comm]

/-- `densityScore p` is Borel measurable for every scalar function `p : E → ℝ`. -/
@[fun_prop]
theorem measurable_densityScore [MeasurableSpace E] [BorelSpace E] (p : E → ℝ) :
    Measurable (densityScore p) :=
  TauCeti.measurable_gradient fun y ↦ Real.log (p y)

/-- If `p` is `C^n` at `x` with `m + 1 ≤ n` and `p x ≠ 0`, then `densityScore p` is `C^m` at `x`. -/
theorem contDiffAt_densityScore {m n : WithTop ℕ∞} {p : E → ℝ} {x : E}
    (hp : ContDiffAt ℝ n p x) (hm : m + 1 ≤ n) (hp0 : p x ≠ 0) :
    ContDiffAt ℝ m (densityScore p) x := by
  have hlog : ContDiffAt ℝ n (fun y ↦ Real.log (p y)) x :=
    (Real.contDiffAt_log.mpr hp0).comp x hp
  simpa only [densityScore_def] using hlog.gradient_right hm

/-- If `p` is `C^n` on `E` with `m + 1 ≤ n` and nowhere zero, then `densityScore p` is `C^m`. -/
theorem contDiff_densityScore {m n : WithTop ℕ∞} {p : E → ℝ}
    (hp : ContDiff ℝ n p) (hm : m + 1 ≤ n) (hp0 : ∀ x, p x ≠ 0) :
    ContDiff ℝ m (densityScore p) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_densityScore hp.contDiffAt hm (hp0 x)

/-- The density score of a Gaussian profile $x \mapsto c \exp(-a \|x - m\|^2 / 2)$ is
$-a(x - m)$. -/
theorem densityScore_gaussian_profile {c a : ℝ} (hc : c ≠ 0) (m x : E) :
    densityScore (fun y ↦ c * Real.exp (-a / 2 * ‖y - m‖ ^ 2)) x = -(a • (x - m)) := by
  have hcont : ContinuousAt (fun y : E ↦ Real.exp (-a / 2 * ‖y - m‖ ^ 2)) x := by fun_prop
  rw [densityScore_const_mul hc hcont (Real.exp_ne_zero _), densityScore_exp]
  have h1 := TauCeti.hasGradientAt_norm_sq_sub m x
  have h2 : HasGradientAt (fun y : E ↦ (-a / 2) * ‖y - m‖ ^ 2)
      ((-a / 2) • ((2 : ℝ) • (x - m))) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
    simpa only [map_smul] using h1.const_mul (-a / 2)
  rw [h2.gradient, smul_smul, ← neg_smul]
  congr 1
  ring

end DensityScore

/-! ### 3. Whole-Space Integration by Parts and Divergence Theorem -/

section IntegrationByParts

/-- **One-dimensional vanishing at infinity and vanishing integral of derivative**: if
`HasDerivAt g (g' t) t` everywhere on `ℝ` and both `g` and `g'` are integrable on `ℝ`, then
`g(t) → 0` as `t → ±∞` and `∫ t, g' t = 0`. -/
theorem tendsto_zero_and_integral_eq_zero_of_hasDerivAt {g g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g (g' t) t) (hg_int : Integrable g volume)
    (hg'_int : Integrable g' volume) :
    Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) ∧ ∫ t : ℝ, g' t = 0 := by
  have htop : Tendsto g atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun t _ ↦ hg t)
      hg'_int.integrableOn hg_int.integrableOn
  have hbot : Tendsto g atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun t _ ↦ hg t)
      hg'_int.integrableOn hg_int.integrableOn
  have hint : ∫ t : ℝ, g' t = 0 := by
    simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto hg hg'_int hbot htop
  exact ⟨htop, hbot, hint⟩

section MultiDimIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [CompleteSpace E] in
/-- Fubini + 1D FTC along a single direction `b i` of an orthonormal basis `b` on `E` of
dimension `n + 1`. -/
private lemma integral_inner_fderiv_basis_eq_zero {n : ℕ}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ E) {v : E → E} (hv : Differentiable ℝ v)
    (hv_int : Integrable v volume)
    (hdv_int : ∀ i, Integrable (fun x ↦ ⟪b i, fderiv ℝ v x (b i)⟫_ℝ) volume)
    (i : Fin (n + 1)) :
    ∫ x : E, ⟪b i, fderiv ℝ v x (b i)⟫_ℝ = 0 := by
  let eFin : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i
  let eLp : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
  let Ψ : (ℝ × (Fin n → ℝ)) ≃ᵐ E :=
    eFin.symm.trans (eLp.symm.trans b.measurableEquiv.symm)
  have hΨ_mp : MeasurePreserving Ψ (volume.prod volume) volume := by
    have h1 : MeasurePreserving eFin.symm (volume.prod volume) volume := by
      have hm := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ))
        i).symm
      simpa only [← MeasureTheory.volume_pi] using hm
    have h2 : MeasurePreserving eLp.symm volume volume :=
      PiLp.volume_preserving_toLp (Fin (n + 1))
    have h3 : MeasurePreserving b.measurableEquiv.symm volume volume :=
      b.measurePreserving_repr_symm
    exact h3.comp (h2.comp h1)
  have hΨ_apply (t : ℝ) (y : Fin n → ℝ) :
      Ψ (t, y) = b.repr.symm (WithLp.toLp 2 (i.insertNth 0 y)) + t • b i := by
    have hvec : WithLp.toLp 2 (i.insertNth t y) =
        WithLp.toLp 2 (i.insertNth 0 y) + t • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      by_cases hk : k = i
      · subst hk
        simp
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [Fin.succAbove_ne]
    change b.repr.symm (WithLp.toLp 2 (i.insertNth t y)) = _
    rw [hvec, map_add, map_smul, b.repr_symm_single]
  let F : E → ℝ := fun x ↦ ⟪b i, v x⟫_ℝ
  let F' : E → ℝ := fun x ↦ ⟪b i, fderiv ℝ v x (b i)⟫_ℝ
  have hF_int : Integrable F volume := (innerSL ℝ (b i)).integrable_comp hv_int
  have hF_prod : Integrable (F ∘ Ψ) (volume.prod volume) :=
    (hΨ_mp.integrable_comp_emb Ψ.measurableEmbedding).mpr hF_int
  have hF'_prod : Integrable (F' ∘ Ψ) (volume.prod volume) :=
    (hΨ_mp.integrable_comp_emb Ψ.measurableEmbedding).mpr (hdv_int i)
  have hF_ae : ∀ᵐ y : Fin n → ℝ, Integrable (fun t : ℝ ↦ F (Ψ (t, y))) volume :=
    hF_prod.prod_left_ae
  have hF'_ae : ∀ᵐ y : Fin n → ℝ, Integrable (fun t : ℝ ↦ F' (Ψ (t, y))) volume :=
    hF'_prod.prod_left_ae
  have hderiv (y : Fin n → ℝ) (t : ℝ) :
      HasDerivAt (fun τ : ℝ ↦ F (Ψ (τ, y))) (F' (Ψ (t, y))) t := by
    let x₀ : E := b.repr.symm (WithLp.toLp 2 (i.insertNth 0 y))
    have hline : HasDerivAt (fun τ : ℝ ↦ x₀ + τ • b i) (b i) t := by
      simpa using ((hasDerivAt_id t).smul_const (b i)).const_add x₀
    have hv_at : HasFDerivAt v (fderiv ℝ v (Ψ (t, y))) (Ψ (t, y)) :=
      (hv (Ψ (t, y))).hasFDerivAt
    have hcomp : HasDerivAt (fun τ : ℝ ↦ v (x₀ + τ • b i)) (fderiv ℝ v (Ψ (t, y)) (b i)) t := by
      have hPsi : Ψ (t, y) = x₀ + t • b i := hΨ_apply t y
      rw [hPsi] at hv_at
      simpa only [Function.comp_def, hPsi] using hv_at.comp_hasDerivAt t hline
    have hinner := ((innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t hcomp)
    refine hinner.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)
    simp only [F, Function.comp_apply, coe_innerSL_apply, hΨ_apply τ y]
    rfl
  rw [← hΨ_mp.integral_comp']
  change ∫ p : ℝ × (Fin n → ℝ), (F' ∘ Ψ) p ∂(volume.prod volume) = 0
  rw [integral_prod_symm (F' ∘ Ψ) hF'_prod]
  change ∫ y : Fin n → ℝ, ∫ t : ℝ, F' (Ψ (t, y)) = 0
  have hzero : (fun y : Fin n → ℝ ↦ ∫ t : ℝ, F' (Ψ (t, y))) =ᵐ[volume] 0 := by
    filter_upwards [hF_ae, hF'_ae] with y hy hy'
    exact (tendsto_zero_and_integral_eq_zero_of_hasDerivAt (hderiv y) hy hy').2.2
  simp [integral_congr_ae hzero]

omit [CompleteSpace E] in
/-- **Whole-space divergence theorem** for differentiable vector fields with integrable
directional derivatives along an orthonormal basis `b`. No compact support is assumed. -/
theorem integral_divVec_eq_zero_of_integrable_fderiv {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {v : E → E} (hv : Differentiable ℝ v)
    (hv_int : Integrable v volume)
    (hdv_int : ∀ i, Integrable (fun x ↦ ⟪b i, fderiv ℝ v x (b i)⟫_ℝ) volume) :
    ∫ x : E, divVec v x = 0 := by
  simp_rw [divVec_eq_sum_orthonormalBasis b v]
  rw [integral_finsetSum _ fun i _ ↦ hdv_int i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  cases hcard : Fintype.card ι with
  | zero => exact (Fintype.card_eq_zero_iff.mp hcard).elim i
  | succ n =>
    let e : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hcard
    let b' : OrthonormalBasis (Fin (n + 1)) ℝ E := b.reindex e
    have hdv' : ∀ j, Integrable (fun x ↦ ⟪b' j, fderiv ℝ v x (b' j)⟫_ℝ) volume := fun j ↦ by
      simpa only [b', OrthonormalBasis.coe_reindex, Function.comp_apply] using hdv_int (e.symm j)
    have h0 := integral_inner_fderiv_basis_eq_zero b' hv hv_int hdv' (e i)
    simpa only [b', OrthonormalBasis.coe_reindex, Function.comp_apply, Equiv.symm_apply_apply]
      using h0

omit [CompleteSpace E] in
/-- **Whole-space divergence theorem** for differentiable vector fields `v` with `v` and
`fderiv ℝ v` integrable on `E`. No compact support is assumed. -/
theorem integral_divVec_eq_zero_of_integrable_fderiv' {v : E → E} (hv : Differentiable ℝ v)
    (hv_int : Integrable v volume) (hdv_int : Integrable (fderiv ℝ v) volume) :
    ∫ x : E, divVec v x = 0 := by
  let b := stdOrthonormalBasis ℝ E
  refine integral_divVec_eq_zero_of_integrable_fderiv b hv hv_int fun i ↦ ?_
  have hmeas : AEStronglyMeasurable (fun x ↦ ⟪b i, fderiv ℝ v x (b i)⟫_ℝ) volume :=
    ((innerSL ℝ (b i)).continuous.comp
      ((ContinuousLinearMap.apply ℝ E (b i)).continuous)).measurable.comp_aemeasurable
      hdv_int.aemeasurable |>.aestronglyMeasurable
  refine (hdv_int.norm.const_mul (‖b i‖ * ‖b i‖)).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  calc |⟪b i, fderiv ℝ v x (b i)⟫_ℝ|
      ≤ ‖b i‖ * ‖fderiv ℝ v x (b i)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖b i‖ * (‖fderiv ℝ v x‖ * ‖b i‖) := by
        gcongr; exact (fderiv ℝ v x).le_opNorm _
    _ = ‖b i‖ * ‖b i‖ * ‖fderiv ℝ v x‖ := by ring

/-- **Whole-space divergence theorem** for `C^1` vector fields `v : E → E` with `v ∈ L¹` and
`divVec v ∈ L¹`. Uses radial smooth cutoffs and dominated convergence; no compact support or
componentwise `fderiv` integrability is required. -/
theorem integral_divVec_eq_zero {v : E → E} (hv : ContDiff ℝ 1 v) (hv_int : Integrable v volume)
    (hdiv_int : Integrable (divVec v) volume) : ∫ x : E, divVec v x = 0 := by
  obtain ⟨c, hc0, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := E)
  have hseq (n : ℕ) : ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      EqOn ψ 1 (Metric.closedBall (0 : E) n) ∧ (∀ x, ‖gradient ψ x‖ ≤ c / ((n : ℝ) + 1)) ∧
      ∫ x : E, (ψ x * divVec v x + ⟪gradient ψ x, v x⟫_ℝ) = 0 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnlt : (n : ℝ) < 2 * (n : ℝ) + 1 := by linarith
    obtain ⟨ψ, hψ_sm, hψ_rng, hψ_one, hψ_tsupp, hψ_grad, -⟩ := hcut 0 hn0 hnlt
    have hψ_comp : HasCompactSupport ψ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _)
        ((subset_tsupport ψ).trans hψ_tsupp)
    have hψ1 : ContDiff ℝ 1 ψ := hψ_sm.of_le (by exact_mod_cast le_top)
    have hcomp_v : HasCompactSupport (ψ • v) := hψ_comp.smul_right
    have hw_cd : ContDiff ℝ 1 (ψ • v) := hψ1.smul hv
    have hw_int : Integrable (ψ • v) volume :=
      hw_cd.continuous.integrable_of_hasCompactSupport hcomp_v
    have hdw_int : Integrable (fderiv ℝ (ψ • v)) volume :=
      (hw_cd.continuous_fderiv (by norm_num)).integrable_of_hasCompactSupport
        (hcomp_v.fderiv ℝ)
    have h0 : ∫ x : E, divVec (ψ • v) x = 0 :=
      integral_divVec_eq_zero_of_integrable_fderiv'
        (hw_cd.differentiable one_ne_zero) hw_int hdw_int
    have hdiv_eq : ∀ x, divVec (ψ • v) x = ψ x * divVec v x + ⟪gradient ψ x, v x⟫_ℝ := fun x ↦
      divVec_smul (hψ1.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x)
    refine ⟨ψ, hψ_sm, fun x ↦ hψ_rng (mem_range_self x), hψ_one, fun x ↦ ?_,
      by simpa only [hdiv_eq] using h0⟩
    simpa only [show 2 * (n : ℝ) + 1 - (n : ℝ) = (n : ℝ) + 1 by ring] using hψ_grad x
  choose ψ hψ_sm hψ_rng hψ_one hψ_grad hψ_int0 using hseq
  let g : ℕ → E → ℝ := fun n x ↦ ψ n x * divVec v x + ⟪gradient (ψ n) x, v x⟫_ℝ
  have hg_meas (n : ℕ) : AEStronglyMeasurable (g n) volume :=
    (((hψ_sm n).continuous.mul (continuous_divVec hv)).add
      (((hψ_sm n).continuous_gradient (by simp)).inner hv.continuous)).aestronglyMeasurable
  have hg_bound (n : ℕ) : ∀ᵐ x : E, ‖g n x‖ ≤ |divVec v x| + c * ‖v x‖ :=
    Eventually.of_forall fun x ↦ by
      have h1 : |ψ n x * divVec v x| ≤ |divVec v x| := by
        rw [abs_mul, abs_of_nonneg (hψ_rng n x).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hψ_rng n x).2
      have h2 : |⟪gradient (ψ n) x, v x⟫_ℝ| ≤ c * ‖v x‖ := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hdiv : c / ((n : ℝ) + 1) ≤ c :=
          div_le_self hc0 (by linarith [Nat.cast_nonneg (α := ℝ) n])
        exact mul_le_mul_of_nonneg_right ((hψ_grad n x).trans hdiv) (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hbound_int : Integrable (fun x : E ↦ |divVec v x| + c * ‖v x‖) volume :=
    hdiv_int.abs.add (hv_int.norm.const_mul c)
  have hg_lim : ∀ᵐ x : E, Tendsto (fun n ↦ g n x) atTop (𝓝 (divVec v x)) :=
    Eventually.of_forall fun x ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      have hev : (fun n ↦ g n x) =ᶠ[atTop] fun n ↦ divVec v x + ⟪gradient (ψ n) x, v x⟫_ℝ := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have hxB : x ∈ Metric.closedBall (0 : E) n := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hN.le.trans (Nat.cast_le.mpr hn)
        simp [g, hψ_one n hxB]
      have hgrad_lim : Tendsto (fun n ↦ ⟪gradient (ψ n) x, v x⟫_ℝ) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ ↦ c / ((n : ℝ) + 1) * ‖v x‖) (fun n ↦ ?_) ?_
        · rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hψ_grad n x) (norm_nonneg _))
        · have ht : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using ht.mul_const ‖v x‖
      refine Tendsto.congr' hev.symm ?_
      simpa using tendsto_const_nhds.add hgrad_lim
  have hlim := tendsto_integral_of_dominated_convergence (fun x ↦ |divVec v x| + c * ‖v x‖)
    hg_meas hbound_int hg_bound hg_lim
  have hzero : (fun n ↦ ∫ x : E, g n x) = fun _ ↦ 0 := funext hψ_int0
  rw [hzero] at hlim
  exact (tendsto_const_nhds_iff.mp hlim).symm

/-- **Whole-space integration by parts**:
$\int p(x) (\nabla \cdot s)(x)\,dx = -\int \langle \nabla p(x), s(x)\rangle\,dx$
for `C^1` functions `p` and `s` under integrability of `p • s`, `p * divVec s`, and
`‖gradient p‖ * ‖s‖`. No compact support assumption is needed. -/
theorem integral_mul_divVec_eq_neg_integral_inner_gradient {p : E → ℝ} {s : E → E}
    (hp : ContDiff ℝ 1 p) (hs : ContDiff ℝ 1 s)
    (hps_int : Integrable (fun x ↦ p x • s x) volume)
    (hpdiv_int : Integrable (fun x ↦ p x * divVec s x) volume)
    (hpgrad_int : Integrable (fun x ↦ ‖gradient p x‖ * ‖s x‖) volume) :
    ∫ x : E, p x * divVec s x = -∫ x : E, ⟪gradient p x, s x⟫_ℝ := by
  have hinner_int : Integrable (fun x ↦ ⟪gradient p x, s x⟫_ℝ) volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ⟪gradient p x, s x⟫_ℝ) volume :=
      ((hp.continuous_gradient one_ne_zero).inner hs.continuous).aestronglyMeasurable
    exact hpgrad_int.mono' hmeas (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)
  have hdiv_ps : ∀ x, divVec (p • s) x = p x * divVec s x + ⟪gradient p x, s x⟫_ℝ := fun x ↦
    divVec_smul (hp.differentiable one_ne_zero x) (hs.differentiable one_ne_zero x)
  have hdiv_int : Integrable (divVec (p • s)) volume :=
    (hpdiv_int.add hinner_int).congr (Eventually.of_forall fun x ↦ (hdiv_ps x).symm)
  have h0 := integral_divVec_eq_zero (hp.smul hs) hps_int hdiv_int
  rw [show (fun x ↦ divVec (p • s) x) =
      fun x ↦ p x * divVec s x + ⟪gradient p x, s x⟫_ℝ from funext hdiv_ps] at h0
  rw [integral_add hpdiv_int hinner_int] at h0
  linarith

/-- **Whole-space integration by parts (differentiable version)**:
$\int p(x) (\nabla \cdot s)(x)\,dx = -\int \langle \nabla p(x), s(x)\rangle\,dx$
for everywhere differentiable `p` and `s` under integrability of `p • s`, `p • fderiv ℝ s`, and
`‖gradient p‖ * ‖s‖`. -/
theorem integral_mul_divVec_eq_neg_integral_inner_gradient_of_differentiable {p : E → ℝ} {s : E → E}
    (hp : Differentiable ℝ p) (hs : Differentiable ℝ s)
    (hps_int : Integrable (fun x ↦ p x • s x) volume)
    (hpf_int : Integrable (fun x ↦ p x • fderiv ℝ s x) volume)
    (hpgrad_int : Integrable (fun x ↦ ‖gradient p x‖ * ‖s x‖) volume) :
    ∫ x : E, p x * divVec s x = -∫ x : E, ⟪gradient p x, s x⟫_ℝ := by
  have hmeas_grad : AEStronglyMeasurable (gradient p) volume :=
    (TauCeti.measurable_gradient p).aestronglyMeasurable
  have hmeas_s : AEStronglyMeasurable s volume := hs.continuous.aestronglyMeasurable
  have hinner_int : Integrable (fun x ↦ ⟪gradient p x, s x⟫_ℝ) volume :=
    hpgrad_int.mono' (hmeas_grad.inner hmeas_s) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)
  have hpdiv_int : Integrable (fun x ↦ p x * divVec s x) volume := by
    have hdiv_eq : (fun x ↦ p x * divVec s x) =
        fun x ↦ TauCeti.traceCLM ℝ E (p x • fderiv ℝ s x) := by
      funext x
      rw [map_smul, TauCeti.traceCLM_apply, smul_eq_mul, divVec_apply]
    rw [hdiv_eq]
    exact (TauCeti.traceCLM ℝ E).integrable_comp hpf_int
  have hfd_int : Integrable (fderiv ℝ fun y ↦ p y • s y) volume := by
    have hfd_eq : fderiv ℝ (fun y ↦ p y • s y) =
        fun x ↦ p x • fderiv ℝ s x + (fderiv ℝ p x).smulRight (s x) :=
      funext fun x ↦ fderiv_fun_smul (hp x) (hs x)
    rw [hfd_eq]
    refine hpf_int.add ?_
    have hmeas_sr : AEStronglyMeasurable (fun x ↦ (fderiv ℝ p x).smulRight (s x)) volume := by
      have hfd_meas : AEStronglyMeasurable (fderiv ℝ p) volume :=
        (measurable_fderiv ℝ p).aestronglyMeasurable
      have hbil : Continuous (fun q : (E →L[ℝ] ℝ) × E ↦ q.1.smulRight q.2) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).continuous₂
      exact hbil.comp_aestronglyMeasurable (hfd_meas.prodMk hmeas_s)
    refine hpgrad_int.mono' hmeas_sr (Eventually.of_forall fun x ↦ ?_)
    rw [ContinuousLinearMap.norm_smulRight_apply, TauCeti.norm_gradient_eq_norm_fderiv]
  have h0 := integral_divVec_eq_zero_of_integrable_fderiv' (hp.smul hs) hps_int hfd_int
  have hdiv_ps : ∀ x, divVec (p • s) x = p x * divVec s x + ⟪gradient p x, s x⟫_ℝ := fun x ↦
    divVec_smul (hp x) (hs x)
  rw [show (fun x ↦ divVec (p • s) x) =
      fun x ↦ p x * divVec s x + ⟪gradient p x, s x⟫_ℝ from funext hdiv_ps] at h0
  rw [integral_add hpdiv_int hinner_int] at h0
  linarith

end MultiDimIBP

end IntegrationByParts

/-! ### 4. Score Matching Objectives and Hyvärinen's Implicit Equivalence -/

section Hyvarinen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- **Oracle (explicit) score matching objective**:
$\int \|s(x) - \nabla \log p(x)\|^2 \, d\mu(x)$. -/
def oracleScoreMatchingObj (p : E → ℝ) (s : E → E) (μ : Measure E) : ℝ :=
  ∫ x, ‖s x - densityScore p x‖ ^ 2 ∂μ

/-- Definitional equality for `oracleScoreMatchingObj`. -/
lemma oracleScoreMatchingObj_def (p : E → ℝ) (s : E → E) (μ : Measure E) :
    oracleScoreMatchingObj p s μ = ∫ x, ‖s x - densityScore p x‖ ^ 2 ∂μ := by rfl

/-- The oracle score matching objective is always nonnegative. -/
theorem oracleScoreMatchingObj_nonneg (p : E → ℝ) (s : E → E) (μ : Measure E) :
    0 ≤ oracleScoreMatchingObj p s μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Exact score recovery yields zero oracle score matching loss. -/
@[simp]
theorem oracleScoreMatchingObj_self (p : E → ℝ) (μ : Measure E) :
    oracleScoreMatchingObj p (densityScore p) μ = 0 := by simp [oracleScoreMatchingObj_def]

/-- **Unique minimizer (a.e.) of `oracleScoreMatchingObj`**: under square integrability of
`s - densityScore p`, the oracle loss vanishes iff `s =ᵐ[μ] densityScore p`. -/
theorem oracleScoreMatchingObj_eq_zero_iff {p : E → ℝ} {s : E → E} {μ : Measure E}
    (hint : Integrable (fun x ↦ ‖s x - densityScore p x‖ ^ 2) μ) :
    oracleScoreMatchingObj p s μ = 0 ↔ s =ᵐ[μ] densityScore p := by
  rw [oracleScoreMatchingObj_def, integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
  exact ⟨fun h ↦ h.mono fun x hx ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx)),
    fun h ↦ h.mono fun x hx ↦ by simp [hx]⟩

/-- **Time-weighted oracle score matching objective** on `[0, T]`:
$\int_0^T w(t) \int \|s_t(x) - \nabla \log p_t(x)\|^2 \, d\mu_t(x)\,dt$. -/
def timeWeightedOracleSM (w : ℝ → ℝ) (p : ℝ → E → ℝ) (s : ℝ → E → E)
    (μ : ℝ → Measure E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, w t * oracleScoreMatchingObj (p t) (s t) (μ t)

/-- Definitional equality for `timeWeightedOracleSM`. -/
lemma timeWeightedOracleSM_def (w : ℝ → ℝ) (p : ℝ → E → ℝ) (s : ℝ → E → E)
    (μ : ℝ → Measure E) (T : ℝ) :
    timeWeightedOracleSM w p s μ T =
      ∫ t in (0 : ℝ)..T, w t * oracleScoreMatchingObj (p t) (s t) (μ t) := by rfl

section FiniteDimObjectives

variable [FiniteDimensional ℝ E]

/-- **Implicit (Hyvärinen) score matching objective**:
$\int \bigl(\frac{1}{2} \|s(x)\|^2 + \nabla \cdot s(x)\bigr) \, d\mu(x)$. -/
def implicitScoreMatchingObj (s : E → E) (μ : Measure E) : ℝ :=
  ∫ x, ((1 / 2 : ℝ) * ‖s x‖ ^ 2 + divVec s x) ∂μ

omit [CompleteSpace E] in
/-- Definitional equality for `implicitScoreMatchingObj`. -/
lemma implicitScoreMatchingObj_def (s : E → E) (μ : Measure E) :
    implicitScoreMatchingObj s μ = ∫ x, ((1 / 2 : ℝ) * ‖s x‖ ^ 2 + divVec s x) ∂μ := by rfl

omit [CompleteSpace E] in
/-- The implicit score matching objective vanishes at `s = 0`. -/
@[simp]
theorem implicitScoreMatchingObj_zero (μ : Measure E) :
    implicitScoreMatchingObj (0 : E → E) μ = 0 := by simp [implicitScoreMatchingObj_def]

/-- **Time-weighted implicit score matching objective** on `[0, T]`:
$\int_0^T w(t) \int \bigl(\frac{1}{2} \|s_t(x)\|^2 + \nabla \cdot s_t(x)\bigr) \, d\mu_t(x)\,dt$. -/
def timeWeightedImplicitSM (w : ℝ → ℝ) (s : ℝ → E → E) (μ : ℝ → Measure E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, w t * implicitScoreMatchingObj (s t) (μ t)

omit [CompleteSpace E] in
/-- Definitional equality for `timeWeightedImplicitSM`. -/
lemma timeWeightedImplicitSM_def (w : ℝ → ℝ) (s : ℝ → E → E) (μ : ℝ → Measure E) (T : ℝ) :
    timeWeightedImplicitSM w s μ T =
      ∫ t in (0 : ℝ)..T, w t * implicitScoreMatchingObj (s t) (μ t) := by rfl

private lemma integral_sub_two_mul_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x - 2 * g x + h x) ∂μ =
      (∫ x, f x ∂μ) - 2 * (∫ x, g x ∂μ) + (∫ x, h x ∂μ) := by
  have hsub := integral_sub hf (hg.const_mul 2)
  have hadd := integral_add (hf.sub (hg.const_mul 2)) hh
  change ∫ x, ((f x - 2 * g x) + h x) ∂μ =
    (∫ x, (f x - 2 * g x) ∂μ) + (∫ x, h x ∂μ) at hadd
  change ∫ x, (f x - 2 * g x) ∂μ = (∫ x, f x ∂μ) - ∫ x, 2 * g x ∂μ at hsub
  rw [hadd, hsub, integral_const_mul]

variable [BorelSpace E]

/-- Under a positive density `p`, `oracleScoreMatchingObj` against `volume.withDensity (ofReal ∘ p)`
equals the `p`-weighted Lebesgue integral. -/
theorem oracleScoreMatchingObj_withDensity_eq {p : E → ℝ} {s : E → E} {μ : Measure E}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_meas : AEMeasurable p volume) (hp_nn : 0 ≤ᵐ[volume] p) :
    oracleScoreMatchingObj p s μ = ∫ x, p x * ‖s x - densityScore p x‖ ^ 2 := by
  rw [oracleScoreMatchingObj_def, hμ,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hp_meas hp_nn]; rfl

/-- **Unique minimizer (pointwise) of `oracleScoreMatchingObj`** for continuous `s` against a
strictly positive `C^1` density `p`. -/
theorem oracleScoreMatchingObj_eq_zero_iff_eq {p : E → ℝ} {s : E → E} {μ : Measure E}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_pos : ∀ x, 0 < p x) (hp : ContDiff ℝ 1 p) (hs : Continuous s)
    (hint : Integrable (fun x ↦ ‖s x - densityScore p x‖ ^ 2) μ) :
    oracleScoreMatchingObj p s μ = 0 ↔ s = densityScore p := by
  rw [oracleScoreMatchingObj_eq_zero_iff hint]
  constructor
  · intro hae
    have hac : (volume : Measure E) ≪ μ := by
      intro A hμA
      refine measure_mono_null (subset_toMeasurable μ A) ?_
      set S := toMeasurable μ A
      have hSm : MeasurableSet S := measurableSet_toMeasurable μ A
      have hμS : μ S = 0 := by rwa [measure_toMeasurable]
      rw [hμ, withDensity_apply _ hSm, setLIntegral_eq_zero_iff' hSm
        (hp.continuous.measurable.ennreal_ofReal.aemeasurable.restrict)] at hμS
      have hae' : ∀ᵐ x ∂volume, x ∉ S := hμS.mono fun x hx hxS ↦
        (ENNReal.ofReal_pos.mpr (hp_pos x)).ne' (hx hxS)
      exact measure_eq_zero_iff_ae_notMem.mpr hae'
    have hae_vol : s =ᵐ[volume] densityScore p := hac.ae_eq hae
    have hscore_cont : Continuous (densityScore p) :=
      (contDiff_densityScore (m := 0) hp le_rfl (fun x ↦ (hp_pos x).ne')).continuous
    exact (hs.ae_eq_iff_eq volume hscore_cont).mp hae_vol
  · rintro rfl; rfl

/-- **Hyvärinen's Implicit Score Matching Equivalence**: for `μ = volume.withDensity (ofReal ∘ p)`
with `0 < p` and `C^1` regularity under integrability,
`implicitScoreMatchingObj s μ = (1 / 2) * oracleScoreMatchingObj p s μ - (1 / 2) * ∫ ‖∇ log p‖² ∂μ`.
-/
theorem implicitScoreMatchingObj_eq_half_oracle_sub {p : E → ℝ} {s : E → E} {μ : Measure E}
    (hμ : μ = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_pos : ∀ x, 0 < p x) (hp : ContDiff ℝ 1 p) (hs : ContDiff ℝ 1 s)
    (hs_int : Integrable s μ) (hs2_int : Integrable (fun x ↦ ‖s x‖ ^ 2) μ)
    (hdiv_int : Integrable (fun x ↦ divVec s x) μ)
    (hscore2_int : Integrable (fun x ↦ ‖densityScore p x‖ ^ 2) μ) :
    implicitScoreMatchingObj s μ =
      (1 / 2 : ℝ) * oracleScoreMatchingObj p s μ -
        (1 / 2 : ℝ) * ∫ x, ‖densityScore p x‖ ^ 2 ∂μ := by
  have hp_meas : AEMeasurable p volume := hp.continuous.measurable.aemeasurable
  have hp_nn : 0 ≤ᵐ[volume] p := Eventually.of_forall fun x ↦ (hp_pos x).le
  have hs_int_vol : Integrable (fun x ↦ p x • s x) volume := by
    rwa [hμ, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp_meas hp_nn] at hs_int
  have hs2_int_vol : Integrable (fun x ↦ p x * ‖s x‖ ^ 2) volume := by
    have h := (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp_meas hp_nn).mp
      (hμ ▸ hs2_int)
    simpa only [smul_eq_mul] using h
  have hdiv_int_vol : Integrable (fun x ↦ p x * divVec s x) volume := by
    have h := (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp_meas hp_nn).mp
      (hμ ▸ hdiv_int)
    simpa only [smul_eq_mul] using h
  have hscore2_int_vol : Integrable (fun x ↦ p x * ‖densityScore p x‖ ^ 2) volume := by
    have h := (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp_meas hp_nn).mp
      (hμ ▸ hscore2_int)
    simpa only [smul_eq_mul] using h
  have hgrad_norm_int : Integrable (fun x ↦ ‖gradient p x‖ * ‖s x‖) volume := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ‖gradient p x‖ * ‖s x‖) volume :=
      ((hp.continuous_gradient one_ne_zero).norm.mul hs.continuous.norm).aestronglyMeasurable
    refine ((hscore2_int_vol.add hs2_int_vol).const_mul (1 / 2 : ℝ)).mono' hmeas
      (Eventually.of_forall fun x ↦ ?_)
    have hgrad_eq : gradient p x = p x • densityScore p x :=
      (smul_densityScore_eq_gradient (hp.differentiable one_ne_zero x) (hp_pos x).ne').symm
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), hgrad_eq, norm_smul,
      Real.norm_of_nonneg (hp_pos x).le]
    have hle : p x * ‖densityScore p x‖ * ‖s x‖ ≤
        (1 / 2 : ℝ) * (p x * ‖densityScore p x‖ ^ 2 + p x * ‖s x‖ ^ 2) := by
      nlinarith [hp_pos x, sq_nonneg (‖densityScore p x‖ - ‖s x‖)]
    simpa only [Pi.add_apply] using hle
  have hibp := integral_mul_divVec_eq_neg_integral_inner_gradient hp hs
    hs_int_vol hdiv_int_vol hgrad_norm_int
  have hinner_eq : ∫ x, ⟪s x, densityScore p x⟫_ℝ ∂μ = -∫ x, divVec s x ∂μ := by
    rw [hμ, TauCeti.MeasureTheory.integral_withDensity_ofReal hp_meas hp_nn,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hp_meas hp_nn]
    have hpt : (fun x ↦ p x • ⟪s x, densityScore p x⟫_ℝ) = fun x ↦ ⟪gradient p x, s x⟫_ℝ := by
      funext x
      have hsm := smul_densityScore_eq_gradient (hp.differentiable one_ne_zero x) (hp_pos x).ne'
      rw [smul_eq_mul, real_inner_comm, ← real_inner_smul_left, hsm]
    have hpt2 : (fun x ↦ p x • divVec s x) = fun x ↦ p x * divVec s x := rfl
    rw [hpt, hpt2, hibp, neg_neg]
  have hscore_cont : Continuous (densityScore p) :=
    (contDiff_densityScore (m := 0) hp le_rfl (fun x ↦ (hp_pos x).ne')).continuous
  have hcross_int : Integrable (fun x ↦ ⟪s x, densityScore p x⟫_ℝ) μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ⟪s x, densityScore p x⟫_ℝ) μ :=
      (hs.continuous.inner hscore_cont).aestronglyMeasurable
    refine ((hs2_int.add hscore2_int).const_mul (1 / 2 : ℝ)).mono' hmeas
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := abs_real_inner_le_norm (s x) (densityScore p x)
    have h2 : 0 ≤ (‖s x‖ - ‖densityScore p x‖) ^ 2 := sq_nonneg _
    have hle : |⟪s x, densityScore p x⟫_ℝ| ≤
        (1 / 2 : ℝ) * (‖s x‖ ^ 2 + ‖densityScore p x‖ ^ 2) := by linarith
    simpa only [Pi.add_apply] using hle
  have horacle_expand : oracleScoreMatchingObj p s μ =
      (∫ x, ‖s x‖ ^ 2 ∂μ) - 2 * (∫ x, ⟪s x, densityScore p x⟫_ℝ ∂μ) +
        (∫ x, ‖densityScore p x‖ ^ 2 ∂μ) := by
    rw [oracleScoreMatchingObj_def]
    simp_rw [norm_sub_sq_real]
    exact integral_sub_two_mul_add hs2_int hcross_int hscore2_int
  have hdiv_eq : ∫ x, divVec s x ∂μ = -∫ x, ⟪s x, densityScore p x⟫_ℝ ∂μ := by linarith [hinner_eq]
  rw [implicitScoreMatchingObj_def]
  have hadd := integral_add (hs2_int.const_mul (1 / 2 : ℝ)) hdiv_int
  change ∫ x, ((1 / 2 : ℝ) • ‖s x‖ ^ 2 + divVec s x) ∂μ =
      (∫ x, (1 / 2 : ℝ) • ‖s x‖ ^ 2 ∂μ) + ∫ x, divVec s x ∂μ at hadd
  simp only [smul_eq_mul, integral_const_mul] at hadd
  rw [hadd, hdiv_eq, horacle_expand]
  ring

/-- **Time-weighted `[0, T]` Hyvärinen Implicit Score Matching Equivalence**. -/
theorem timeWeightedImplicitSM_eq_half_oracle_sub {w : ℝ → ℝ} {p : ℝ → E → ℝ} {s : ℝ → E → E}
    {μ : ℝ → Measure E} {T : ℝ}
    (hμ : ∀ t ∈ Set.uIcc 0 T, μ t = volume.withDensity (fun x ↦ ENNReal.ofReal (p t x)))
    (hp_pos : ∀ t ∈ Set.uIcc 0 T, ∀ x, 0 < p t x)
    (hp : ∀ t ∈ Set.uIcc 0 T, ContDiff ℝ 1 (p t))
    (hs : ∀ t ∈ Set.uIcc 0 T, ContDiff ℝ 1 (s t))
    (hs_int : ∀ t ∈ Set.uIcc 0 T, Integrable (s t) (μ t))
    (hs2_int : ∀ t ∈ Set.uIcc 0 T, Integrable (fun x ↦ ‖s t x‖ ^ 2) (μ t))
    (hdiv_int : ∀ t ∈ Set.uIcc 0 T, Integrable (fun x ↦ divVec (s t) x) (μ t))
    (hscore2_int : ∀ t ∈ Set.uIcc 0 T, Integrable (fun x ↦ ‖densityScore (p t) x‖ ^ 2) (μ t))
    (horacle_int : IntervalIntegrable
      (fun t ↦ w t * oracleScoreMatchingObj (p t) (s t) (μ t)) volume 0 T)
    (hfisher_int : IntervalIntegrable
      (fun t ↦ w t * ∫ x, ‖densityScore (p t) x‖ ^ 2 ∂(μ t)) volume 0 T) :
    timeWeightedImplicitSM w s μ T =
      (1 / 2 : ℝ) * timeWeightedOracleSM w p s μ T -
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, w t * ∫ x, ‖densityScore (p t) x‖ ^ 2 ∂(μ t) := by
  have hcongr : Set.EqOn (fun t ↦ w t * implicitScoreMatchingObj (s t) (μ t))
      (fun t ↦ (1 / 2 : ℝ) * (w t * oracleScoreMatchingObj (p t) (s t) (μ t)) -
        (1 / 2 : ℝ) * (w t * ∫ x, ‖densityScore (p t) x‖ ^ 2 ∂(μ t))) (Set.uIcc 0 T) := by
    intro t ht
    dsimp only
    rw [implicitScoreMatchingObj_eq_half_oracle_sub (hμ t ht) (hp_pos t ht) (hp t ht) (hs t ht)
      (hs_int t ht) (hs2_int t ht) (hdiv_int t ht) (hscore2_int t ht)]
    ring
  rw [timeWeightedImplicitSM_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub (horacle_int.const_mul _) (hfisher_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← timeWeightedOracleSM_def]

end FiniteDimObjectives

end Hyvarinen

/-! ### 5. Vincent's Conditional / Denoising Score Matching Equivalence -/

section ConditionalSM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Differentiation under the integral sign for density mixtures**: if `p₀(x₀) k(x₀, y)` is
integrable in `x₀` at `x`, measurable in `x₀` near `x`, and `‖p₀(x₀) • ∇_y k(x₀, y)‖ ≤ bound(x₀)`
on a neighborhood `U` of `x` with `bound ∈ L¹(ν₀)`, then
`y ↦ ∫ x₀, p₀ x₀ * k x₀ y ∂ν₀` has gradient `∫ x₀, p₀ x₀ • ∇_x k(x₀, x) ∂ν₀` at `x`. -/
theorem hasGradientAt_integral_smul_of_dominated {E₀ : Type*} [MeasurableSpace E₀]
    {ν₀ : Measure E₀} {p₀ : E₀ → ℝ} {k : E₀ → E → ℝ} {U : Set E} {bound : E₀ → ℝ} {x : E}
    (hU : U ∈ 𝓝 x) (hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun x₀ ↦ p₀ x₀ * k x₀ y) ν₀)
    (hF_int : Integrable (fun x₀ ↦ p₀ x₀ * k x₀ x) ν₀)
    (hgrad_meas : AEStronglyMeasurable (fun x₀ ↦ p₀ x₀ • gradient (k x₀) x) ν₀)
    (h_bound : ∀ᵐ x₀ ∂ν₀, ∀ y ∈ U, ‖p₀ x₀ • gradient (k x₀) y‖ ≤ bound x₀)
    (hbound_int : Integrable bound ν₀)
    (hdiff : ∀ᵐ x₀ ∂ν₀, ∀ y ∈ U, DifferentiableAt ℝ (k x₀) y) :
    HasGradientAt (fun y ↦ ∫ x₀, p₀ x₀ * k x₀ y ∂ν₀)
      (∫ x₀, p₀ x₀ • gradient (k x₀) x ∂ν₀) x := by
  let toDualL : E →L[ℝ] StrongDual ℝ E :=
    (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hF'_meas : AEStronglyMeasurable (fun x₀ ↦ toDualL (p₀ x₀ • gradient (k x₀) x)) ν₀ :=
    toDualL.continuous.comp_aestronglyMeasurable hgrad_meas
  have h_bound' : ∀ᵐ x₀ ∂ν₀, ∀ y ∈ U, ‖toDualL (p₀ x₀ • gradient (k x₀) y)‖ ≤ bound x₀ :=
    h_bound.mono fun x₀ hx y hy ↦ by
      change ‖(toDual ℝ E) (p₀ x₀ • gradient (k x₀) y)‖ ≤ bound x₀
      rw [LinearIsometryEquiv.norm_map]; exact hx y hy
  have hdiff' : ∀ᵐ x₀ ∂ν₀, ∀ y ∈ U,
      HasFDerivAt (fun z ↦ p₀ x₀ * k x₀ z) (toDualL (p₀ x₀ • gradient (k x₀) y)) y :=
    hdiff.mono fun x₀ hx y hy ↦ by
      have hg : HasFDerivAt (fun z ↦ p₀ x₀ * k x₀ z)
          (p₀ x₀ • (toDual ℝ E) (gradient (k x₀) y)) y :=
        ((hx y hy).hasGradientAt.hasFDerivAt).const_mul (p₀ x₀)
      exact hg.congr_fderiv (by simp [toDualL, map_smul])
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν₀)
    (F := fun y x₀ ↦ p₀ x₀ * k x₀ y) (F' := fun y x₀ ↦ toDualL (p₀ x₀ • gradient (k x₀) y))
    hU hF_meas hF_int hF'_meas h_bound' hbound_int hdiff'
  have hgrad_int : Integrable (fun x₀ ↦ p₀ x₀ • gradient (k x₀) x) ν₀ :=
    hbound_int.mono' hgrad_meas (h_bound.mono fun x₀ hx ↦ hx x (mem_of_mem_nhds hU))
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hfderiv.congr_fderiv (toDualL.integral_comp_comm hgrad_int)).congr_fderiv rfl

section WithMeasurable

variable [MeasurableSpace E]

/-- **Vincent's Conditional / Denoising Score Matching objective**:
$\int \int p_0(x_0) k(x_0, x) \|s(x) - \nabla_x \log k(x_0, x)\|^2 \, d\mu(x)\,d\nu_0(x_0)$. -/
def conditionalScoreMatchingObj {E₀ : Type*} [MeasurableSpace E₀] (p₀ : E₀ → ℝ)
    (k : E₀ → E → ℝ) (s : E → E) (ν₀ : Measure E₀) (μ : Measure E) : ℝ :=
  ∫ x₀, ∫ x, (p₀ x₀ * k x₀ x) * ‖s x - densityScore (k x₀) x‖ ^ 2 ∂μ ∂ν₀

lemma conditionalScoreMatchingObj_def {E₀ : Type*} [MeasurableSpace E₀] (p₀ : E₀ → ℝ)
    (k : E₀ → E → ℝ) (s : E → E) (ν₀ : Measure E₀) (μ : Measure E) :
    conditionalScoreMatchingObj p₀ k s ν₀ μ =
      ∫ x₀, ∫ x, (p₀ x₀ * k x₀ x) * ‖s x - densityScore (k x₀) x‖ ^ 2 ∂μ ∂ν₀ := by rfl

/-- Nonnegativity of `conditionalScoreMatchingObj` when `0 ≤ p₀` and `0 ≤ k`. -/
theorem conditionalScoreMatchingObj_nonneg {E₀ : Type*} [MeasurableSpace E₀]
    {p₀ : E₀ → ℝ} {k : E₀ → E → ℝ} (hp₀ : ∀ x₀, 0 ≤ p₀ x₀) (hk : ∀ x₀ x, 0 ≤ k x₀ x)
    (s : E → E) (ν₀ : Measure E₀) (μ : Measure E) :
    0 ≤ conditionalScoreMatchingObj p₀ k s ν₀ μ :=
  integral_nonneg fun x₀ ↦ integral_nonneg fun x ↦
    mul_nonneg (mul_nonneg (hp₀ x₀) (hk x₀ x)) (sq_nonneg _)

/-- **Time-weighted conditional score matching objective** on `[0, T]`. -/
def timeWeightedConditionalSM {E₀ : Type*} [MeasurableSpace E₀] (w : ℝ → ℝ) (p₀ : E₀ → ℝ)
    (k : ℝ → E₀ → E → ℝ) (s : ℝ → E → E) (ν₀ : Measure E₀) (μ : ℝ → Measure E) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, w t * conditionalScoreMatchingObj p₀ (k t) (s t) ν₀ (μ t)

lemma timeWeightedConditionalSM_def {E₀ : Type*} [MeasurableSpace E₀] (w : ℝ → ℝ) (p₀ : E₀ → ℝ)
    (k : ℝ → E₀ → E → ℝ) (s : ℝ → E → E) (ν₀ : Measure E₀) (μ : ℝ → Measure E) (T : ℝ) :
    timeWeightedConditionalSM w p₀ k s ν₀ μ T =
      ∫ t in (0 : ℝ)..T, w t * conditionalScoreMatchingObj p₀ (k t) (s t) ν₀ (μ t) := by rfl

end WithMeasurable

section VincentEquiv

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Vincent's Conditional / Denoising Score Matching Equivalence**:
for prior `p₀ ≥ 0`, positive transition density `k x₀ x > 0`, and marginal density
`p x = ∫ x₀, p₀ x₀ * k x₀ x ∂ν₀` with `gradient p x = ∫ x₀, p₀ x₀ • gradient (k x₀) x ∂ν₀`,
the conditional score matching objective equals the `p`-weighted oracle objective plus a constant
`conditionalScoreMatchingObj p₀ k 0 ν₀ volume - ∫ x, p x * ‖densityScore p x‖ ^ 2` independent
of `s`. -/
theorem conditionalScoreMatchingObj_eq_oracle_add {E₀ : Type*} [MeasurableSpace E₀]
    {ν₀ : Measure E₀} [SigmaFinite ν₀] {p₀ : E₀ → ℝ} {k : E₀ → E → ℝ} {p : E → ℝ} {s : E → E}
    (hp₀_nn : ∀ x₀, 0 ≤ p₀ x₀) (hk_pos : ∀ x₀ x, 0 < k x₀ x)
    (hk_diff : ∀ x₀ x, DifferentiableAt ℝ (k x₀) x)
    (hp_pos : ∀ x, 0 < p x) (hp_diff : ∀ x, DifferentiableAt ℝ p x)
    (hp_eq : ∀ x, p x = ∫ x₀, p₀ x₀ * k x₀ x ∂ν₀)
    (hgrad_eq : ∀ x, gradient p x = ∫ x₀, p₀ x₀ • gradient (k x₀) x ∂ν₀)
    (hgrad_int : ∀ x, Integrable (fun x₀ ↦ p₀ x₀ • gradient (k x₀) x) ν₀)
    (hs_meas : AEStronglyMeasurable s volume)
    (hpk_meas : AEStronglyMeasurable (fun q : E₀ × E ↦ p₀ q.1 * k q.1 q.2) (ν₀.prod volume))
    (hscorek_meas :
      AEStronglyMeasurable (fun q : E₀ × E ↦ densityScore (k q.1) q.2) (ν₀.prod volume))
    (hs2_int :
      Integrable (fun q : E₀ × E ↦ (p₀ q.1 * k q.1 q.2) * ‖s q.2‖ ^ 2) (ν₀.prod volume))
    (hsk2_int : Integrable
      (fun q : E₀ × E ↦ (p₀ q.1 * k q.1 q.2) * ‖densityScore (k q.1) q.2‖ ^ 2)
      (ν₀.prod volume))
    (hsp2_int : Integrable (fun x ↦ p x * ‖densityScore p x‖ ^ 2) volume) :
    conditionalScoreMatchingObj p₀ k s ν₀ volume =
      (∫ x, p x * ‖s x - densityScore p x‖ ^ 2) +
        (conditionalScoreMatchingObj p₀ k 0 ν₀ volume -
          ∫ x, p x * ‖densityScore p x‖ ^ 2) := by
  have hs_prod_meas : AEStronglyMeasurable (fun q : E₀ × E ↦ s q.2) (ν₀.prod volume) :=
    hs_meas.comp_snd
  have hcross_prod : Integrable
      (fun q : E₀ × E ↦ (p₀ q.1 * k q.1 q.2) * ⟪s q.2, densityScore (k q.1) q.2⟫_ℝ)
      (ν₀.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (fun q : E₀ × E ↦ (p₀ q.1 * k q.1 q.2) * ⟪s q.2, densityScore (k q.1) q.2⟫_ℝ)
        (ν₀.prod volume) :=
      hpk_meas.mul (hs_prod_meas.inner hscorek_meas)
    refine ((hs2_int.add hsk2_int).const_mul (1 / 2 : ℝ)).mono' hmeas
      (Eventually.of_forall fun q ↦ ?_)
    have hw_nn : 0 ≤ p₀ q.1 * k q.1 q.2 := mul_nonneg (hp₀_nn q.1) (hk_pos q.1 q.2).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    have hcs : |⟪s q.2, densityScore (k q.1) q.2⟫_ℝ| ≤
        ‖s q.2‖ * ‖densityScore (k q.1) q.2‖ :=
      abs_real_inner_le_norm _ _
    have ham : ‖s q.2‖ * ‖densityScore (k q.1) q.2‖ ≤
        (1 / 2 : ℝ) * (‖s q.2‖ ^ 2 + ‖densityScore (k q.1) q.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖s q.2‖ - ‖densityScore (k q.1) q.2‖)]
    calc (p₀ q.1 * k q.1 q.2) * |⟪s q.2, densityScore (k q.1) q.2⟫_ℝ|
        ≤ (p₀ q.1 * k q.1 q.2) *
            ((1 / 2 : ℝ) * (‖s q.2‖ ^ 2 + ‖densityScore (k q.1) q.2‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hcs.trans ham) hw_nn
      _ = (1 / 2 : ℝ) * ((p₀ q.1 * k q.1 q.2) * ‖s q.2‖ ^ 2 +
            (p₀ q.1 * k q.1 q.2) * ‖densityScore (k q.1) q.2‖ ^ 2) := by ring
  have hs2_marg : Integrable (fun x ↦ p x * ‖s x‖ ^ 2) volume := by
    have hr := hs2_int.integral_prod_right
    refine hr.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [integral_mul_const, ← hp_eq x]
  have hcross_eq : ∀ x,
      ∫ x₀, (p₀ x₀ * k x₀ x) * ⟪s x, densityScore (k x₀) x⟫_ℝ ∂ν₀ =
        p x * ⟪s x, densityScore p x⟫_ℝ := fun x ↦ by
    have hpt : (fun x₀ ↦ (p₀ x₀ * k x₀ x) * ⟪s x, densityScore (k x₀) x⟫_ℝ) =
        fun x₀ ↦ ⟪s x, p₀ x₀ • gradient (k x₀) x⟫_ℝ := by
      funext x₀
      rw [← real_inner_smul_right, mul_smul,
        smul_densityScore_eq_gradient (hk_diff x₀ x) (hk_pos x₀ x).ne']
    rw [hpt]
    have hcomm := (innerSL ℝ (s x)).integral_comp_comm (hgrad_int x)
    change ∫ x₀, (innerSL ℝ (s x)) (p₀ x₀ • gradient (k x₀) x) ∂ν₀ = _
    rw [hcomm]
    change ⟪s x, ∫ x₀, p₀ x₀ • gradient (k x₀) x ∂ν₀⟫_ℝ = _
    rw [← hgrad_eq x, ← smul_densityScore_eq_gradient (hp_diff x) (hp_pos x).ne',
      real_inner_smul_right]
  have hcross_marg : Integrable (fun x ↦ p x * ⟪s x, densityScore p x⟫_ℝ) volume :=
    hcross_prod.integral_prod_right.congr (Eventually.of_forall hcross_eq)
  have hlhs_expand : conditionalScoreMatchingObj p₀ k s ν₀ volume =
      (∫ x, p x * ‖s x‖ ^ 2) - 2 * (∫ x, p x * ⟪s x, densityScore p x⟫_ℝ) +
        conditionalScoreMatchingObj p₀ k 0 ν₀ volume := by
    have hpt : (fun q : E₀ × E ↦ (p₀ q.1 * k q.1 q.2) * ‖s q.2 - densityScore (k q.1) q.2‖ ^ 2) =
        fun q ↦ (p₀ q.1 * k q.1 q.2) * ‖s q.2‖ ^ 2 -
          2 * ((p₀ q.1 * k q.1 q.2) * ⟪s q.2, densityScore (k q.1) q.2⟫_ℝ) +
            (p₀ q.1 * k q.1 q.2) * ‖densityScore (k q.1) q.2‖ ^ 2 := by
      funext q; rw [norm_sub_sq_real]; ring
    have hjoint_int : Integrable
        (fun q : E₀ × E ↦ (p₀ q.1 * k q.1 q.2) * ‖s q.2 - densityScore (k q.1) q.2‖ ^ 2)
        (ν₀.prod volume) := by
      rw [hpt]; exact (hs2_int.sub (hcross_prod.const_mul 2)).add hsk2_int
    rw [conditionalScoreMatchingObj_def]
    change ∫ x₀, ∫ x, (fun q : E₀ × E ↦
        (p₀ q.1 * k q.1 q.2) * ‖s q.2 - densityScore (k q.1) q.2‖ ^ 2) (x₀, x) ∂volume ∂ν₀ = _
    rw [← integral_prod _ hjoint_int, hpt,
      integral_sub_two_mul_add hs2_int hcross_prod hsk2_int,
      integral_prod_symm _ hs2_int, integral_prod_symm _ hcross_prod, integral_prod _ hsk2_int]
    have h1 : (∫ x, ∫ x₀, (p₀ x₀ * k x₀ x) * ‖s x‖ ^ 2 ∂ν₀) = ∫ x, p x * ‖s x‖ ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [integral_mul_const, ← hp_eq x]
    have h2 : (∫ x, ∫ x₀, (p₀ x₀ * k x₀ x) * ⟪s x, densityScore (k x₀) x⟫_ℝ ∂ν₀) =
        ∫ x, p x * ⟪s x, densityScore p x⟫_ℝ :=
      integral_congr_ae (Eventually.of_forall hcross_eq)
    have h3 : (∫ x₀, ∫ x, (p₀ x₀ * k x₀ x) * ‖densityScore (k x₀) x‖ ^ 2 ∂volume ∂ν₀) =
        conditionalScoreMatchingObj p₀ k 0 ν₀ volume := by
      simp [conditionalScoreMatchingObj_def]
    rw [h1, h2, h3]
  have hrhs_expand : (∫ x, p x * ‖s x - densityScore p x‖ ^ 2) =
      (∫ x, p x * ‖s x‖ ^ 2) - 2 * (∫ x, p x * ⟪s x, densityScore p x⟫_ℝ) +
        (∫ x, p x * ‖densityScore p x‖ ^ 2) := by
    have hpt : (fun x ↦ p x * ‖s x - densityScore p x‖ ^ 2) =
        fun x ↦ p x * ‖s x‖ ^ 2 - 2 * (p x * ⟪s x, densityScore p x⟫_ℝ) +
          p x * ‖densityScore p x‖ ^ 2 := by
      funext x; rw [norm_sub_sq_real]; ring
    rw [hpt]
    exact integral_sub_two_mul_add hs2_marg hcross_marg hsp2_int
  rw [hlhs_expand, hrhs_expand]
  ring

/-- **Vincent's Conditional Score Matching Equivalence (differentiation under the integral sign)**:
defining $p(x) := \int p_0(x_0) k(x_0, x)\,d\nu_0(x_0)$ directly and deriving
$\nabla p(x) = \int p_0(x_0)\,\nabla_x k(x_0, x)\,d\nu_0(x_0)$ from a locally uniform integrable
derivative bound via `hasGradientAt_integral_smul_of_dominated`. -/
theorem conditionalScoreMatchingObj_eq_oracle_add_of_dominated {E₀ : Type*} [MeasurableSpace E₀]
    {ν₀ : Measure E₀} [SigmaFinite ν₀] {p₀ : E₀ → ℝ} {k : E₀ → E → ℝ} {s : E → E}
    (hp₀_nn : ∀ x₀, 0 ≤ p₀ x₀) (hk_pos : ∀ x₀ x, 0 < k x₀ x)
    (hp_pos : ∀ x, 0 < ∫ x₀, p₀ x₀ * k x₀ x ∂ν₀)
    (hk_meas : ∀ x, AEStronglyMeasurable (fun x₀ ↦ p₀ x₀ * k x₀ x) ν₀)
    (hk_int : ∀ x, Integrable (fun x₀ ↦ p₀ x₀ * k x₀ x) ν₀)
    (hgrad_meas : ∀ x, AEStronglyMeasurable (fun x₀ ↦ p₀ x₀ • gradient (k x₀) x) ν₀)
    (hdom : ∀ x, ∃ U ∈ 𝓝 x, ∃ bound : E₀ → ℝ, Integrable bound ν₀ ∧
      (∀ᵐ x₀ ∂ν₀, ∀ y ∈ U, ‖p₀ x₀ • gradient (k x₀) y‖ ≤ bound x₀) ∧
      (∀ᵐ x₀ ∂ν₀, ∀ y ∈ U, DifferentiableAt ℝ (k x₀) y))
    (hk_diff : ∀ x₀ x, DifferentiableAt ℝ (k x₀) x)
    (hs_meas : AEStronglyMeasurable s volume)
    (hpk_meas : AEStronglyMeasurable (fun q : E₀ × E ↦ p₀ q.1 * k q.1 q.2) (ν₀.prod volume))
    (hscorek_meas :
      AEStronglyMeasurable (fun q : E₀ × E ↦ densityScore (k q.1) q.2) (ν₀.prod volume))
    (hs2_int :
      Integrable (fun q : E₀ × E ↦ (p₀ q.1 * k q.1 q.2) * ‖s q.2‖ ^ 2) (ν₀.prod volume))
    (hsk2_int : Integrable
      (fun q : E₀ × E ↦ (p₀ q.1 * k q.1 q.2) * ‖densityScore (k q.1) q.2‖ ^ 2)
      (ν₀.prod volume))
    (hsp2_int :
      Integrable (fun x ↦ (∫ x₀, p₀ x₀ * k x₀ x ∂ν₀) *
        ‖densityScore (fun y ↦ ∫ x₀, p₀ x₀ * k x₀ y ∂ν₀) x‖ ^ 2) volume) :
    let p : E → ℝ := fun x ↦ ∫ x₀, p₀ x₀ * k x₀ x ∂ν₀
    conditionalScoreMatchingObj p₀ k s ν₀ volume =
      (∫ x, p x * ‖s x - densityScore p x‖ ^ 2) +
        (conditionalScoreMatchingObj p₀ k 0 ν₀ volume -
          ∫ x, p x * ‖densityScore p x‖ ^ 2) := by
  intro p
  have hp_hasgrad (x : E) :
      HasGradientAt p (∫ x₀, p₀ x₀ • gradient (k x₀) x ∂ν₀) x := by
    obtain ⟨U, hU, bound, hbound_int, hbound, hdiff⟩ := hdom x
    exact hasGradientAt_integral_smul_of_dominated hU (Eventually.of_forall hk_meas) (hk_int x)
      (hgrad_meas x) hbound hbound_int hdiff
  have hgrad_int (x : E) : Integrable (fun x₀ ↦ p₀ x₀ • gradient (k x₀) x) ν₀ := by
    obtain ⟨U, hU, bound, hbound_int, hbound, _⟩ := hdom x
    exact hbound_int.mono' (hgrad_meas x) (hbound.mono fun x₀ hx ↦ hx x (mem_of_mem_nhds hU))
  exact conditionalScoreMatchingObj_eq_oracle_add hp₀_nn hk_pos hk_diff hp_pos
    (fun x ↦ (hp_hasgrad x).differentiableAt) (fun _ ↦ rfl)
    (fun x ↦ (hp_hasgrad x).gradient) hgrad_int hs_meas hpk_meas hscorek_meas
    hs2_int hsk2_int hsp2_int

/-- **Time-weighted `[0, T]` Vincent Conditional Score Matching Equivalence**. -/
theorem timeWeightedConditionalSM_eq_oracle_add {E₀ : Type*} [MeasurableSpace E₀]
    {ν₀ : Measure E₀} [SigmaFinite ν₀] {w : ℝ → ℝ} {p₀ : E₀ → ℝ} {k : ℝ → E₀ → E → ℝ}
    {p : ℝ → E → ℝ} {s : ℝ → E → E} {T : ℝ}
    (hp₀_nn : ∀ x₀, 0 ≤ p₀ x₀) (hk_pos : ∀ t ∈ Set.uIcc 0 T, ∀ x₀ x, 0 < k t x₀ x)
    (hk_diff : ∀ t ∈ Set.uIcc 0 T, ∀ x₀ x, DifferentiableAt ℝ (k t x₀) x)
    (hp_pos : ∀ t ∈ Set.uIcc 0 T, ∀ x, 0 < p t x)
    (hp_diff : ∀ t ∈ Set.uIcc 0 T, ∀ x, DifferentiableAt ℝ (p t) x)
    (hp_eq : ∀ t ∈ Set.uIcc 0 T, ∀ x, p t x = ∫ x₀, p₀ x₀ * k t x₀ x ∂ν₀)
    (hgrad_eq : ∀ t ∈ Set.uIcc 0 T, ∀ x,
      gradient (p t) x = ∫ x₀, p₀ x₀ • gradient (k t x₀) x ∂ν₀)
    (hgrad_int : ∀ t ∈ Set.uIcc 0 T, ∀ x,
      Integrable (fun x₀ ↦ p₀ x₀ • gradient (k t x₀) x) ν₀)
    (hs_meas : ∀ t ∈ Set.uIcc 0 T, AEStronglyMeasurable (s t) volume)
    (hpk_meas : ∀ t ∈ Set.uIcc 0 T,
      AEStronglyMeasurable (fun q : E₀ × E ↦ p₀ q.1 * k t q.1 q.2) (ν₀.prod volume))
    (hscorek_meas : ∀ t ∈ Set.uIcc 0 T,
      AEStronglyMeasurable (fun q : E₀ × E ↦ densityScore (k t q.1) q.2) (ν₀.prod volume))
    (hs2_int : ∀ t ∈ Set.uIcc 0 T,
      Integrable (fun q : E₀ × E ↦ (p₀ q.1 * k t q.1 q.2) * ‖s t q.2‖ ^ 2) (ν₀.prod volume))
    (hsk2_int : ∀ t ∈ Set.uIcc 0 T, Integrable
      (fun q : E₀ × E ↦ (p₀ q.1 * k t q.1 q.2) * ‖densityScore (k t q.1) q.2‖ ^ 2)
      (ν₀.prod volume))
    (hsp2_int : ∀ t ∈ Set.uIcc 0 T,
      Integrable (fun x ↦ p t x * ‖densityScore (p t) x‖ ^ 2) volume)
    (hpm_meas : ∀ t ∈ Set.uIcc 0 T, AEMeasurable (p t) volume)
    (horacle_int : IntervalIntegrable
      (fun t ↦ w t * oracleScoreMatchingObj (p t) (s t)
        (volume.withDensity (fun x ↦ ENNReal.ofReal (p t x)))) volume 0 T)
    (hconst_int : IntervalIntegrable
      (fun t ↦ w t * (conditionalScoreMatchingObj p₀ (k t) 0 ν₀ volume -
        ∫ x, p t x * ‖densityScore (p t) x‖ ^ 2)) volume 0 T) :
    timeWeightedConditionalSM w p₀ k s ν₀ (fun _ ↦ volume) T =
      timeWeightedOracleSM w p s (fun t ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (p t x))) T +
        ∫ t in (0 : ℝ)..T, w t * (conditionalScoreMatchingObj p₀ (k t) 0 ν₀ volume -
          ∫ x, p t x * ‖densityScore (p t) x‖ ^ 2) := by
  have hcongr : Set.EqOn
      (fun t ↦ w t * conditionalScoreMatchingObj p₀ (k t) (s t) ν₀ volume)
      (fun t ↦ w t * oracleScoreMatchingObj (p t) (s t)
          (volume.withDensity (fun x ↦ ENNReal.ofReal (p t x))) +
        w t * (conditionalScoreMatchingObj p₀ (k t) 0 ν₀ volume -
          ∫ x, p t x * ‖densityScore (p t) x‖ ^ 2)) (Set.uIcc 0 T) := by
    intro t ht
    dsimp only
    have hwd := oracleScoreMatchingObj_withDensity_eq (p := p t) (s := s t) rfl
      (hpm_meas t ht) (Eventually.of_forall fun x ↦ (hp_pos t ht x).le)
    rw [conditionalScoreMatchingObj_eq_oracle_add hp₀_nn (hk_pos t ht) (hk_diff t ht)
      (hp_pos t ht) (hp_diff t ht) (hp_eq t ht) (hgrad_eq t ht) (hgrad_int t ht)
      (hs_meas t ht) (hpk_meas t ht) (hscorek_meas t ht) (hs2_int t ht) (hsk2_int t ht)
      (hsp2_int t ht), ← hwd]
    ring
  rw [timeWeightedConditionalSM_def, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add horacle_int hconst_int, ← timeWeightedOracleSM_def]

end VincentEquiv

end ConditionalSM

/-! ### 6. Hutchinson / Sliced Score Matching Identity -/

section SlicedSM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Isotropy of the standard Gaussian**:
$\int \langle v, u \rangle \langle v, w \rangle \, d(\mathrm{stdGaussian}\, E)(v)
= \langle u, w \rangle$. -/
theorem stdGaussian_inner_mul_inner (u w : E) :
    ∫ v : E, ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ ∂(stdGaussian E) = ⟪u, w⟫_ℝ := by
  have hcov := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id u w
  rw [covarianceBilin_stdGaussian, innerSL_apply_apply] at hcov
  simp_rw [id_eq, integral_id_stdGaussian, sub_zero] at hcov
  simpa only [real_inner_comm] using hcov.symm

/-- **Expected squared norm under the standard Gaussian**:
$\int \|v\|^2 \, d(\mathrm{stdGaussian}\, E)(v) = \dim_{\mathbb{R}} E$. -/
theorem integral_norm_sq_stdGaussian :
    ∫ v : E, ‖v‖ ^ 2 ∂(stdGaussian E) = (Module.finrank ℝ E : ℝ) := by
  let b := stdOrthonormalBasis ℝ E
  have hpt : (fun v : E ↦ ‖v‖ ^ 2) = fun v : E ↦ ∑ i, ⟪v, b i⟫_ℝ * ⟪v, b i⟫_ℝ := by
    funext v
    rw [← b.sum_sq_norm_inner_right v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, Real.norm_eq_abs, sq_abs, sq]
  have hint (i : Fin (Module.finrank ℝ E)) :
      Integrable (fun v : E ↦ ⟪v, b i⟫_ℝ * ⟪v, b i⟫_ℝ) (stdGaussian E) := by
    have h2 : Integrable (fun v : E ↦ ‖v‖ ^ 2) (stdGaussian E) :=
      IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)
    have hm : AEStronglyMeasurable (fun v : E ↦ ⟪v, b i⟫_ℝ * ⟪v, b i⟫_ℝ) (stdGaussian E) :=
      ((continuous_id.inner continuous_const).mul
        (continuous_id.inner continuous_const)).aestronglyMeasurable
    refine (h2.const_mul (‖b i‖ * ‖b i‖)).mono' hm (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_real_inner_le_norm v (b i)
    calc |⟪v, b i⟫_ℝ| * |⟪v, b i⟫_ℝ|
        ≤ (‖v‖ * ‖b i‖) * (‖v‖ * ‖b i‖) :=
          mul_le_mul h1 h1 (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖b i‖ * ‖b i‖ * ‖v‖ ^ 2 := by ring
  rw [hpt, integral_finsetSum _ fun i _ ↦ hint i]
  simp_rw [stdGaussian_inner_mul_inner, b.inner_eq_ite]
  simp

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private lemma integrable_inner_mul_inner_of_norm_sq {ρ : Measure E}
    (hρ_int : Integrable (fun v ↦ ‖v‖ ^ 2) ρ) (u w : E) :
    Integrable (fun v ↦ ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ) ρ := by
  have hmeas : AEStronglyMeasurable (fun v : E ↦ ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ) ρ :=
    ((continuous_id.inner continuous_const).mul
      (continuous_id.inner continuous_const)).aestronglyMeasurable
  refine (hρ_int.const_mul (‖u‖ * ‖w‖)).mono' hmeas (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |⟪v, u⟫_ℝ| * |⟪v, w⟫_ℝ|
      ≤ (‖v‖ * ‖u‖) * (‖v‖ * ‖w‖) :=
        mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = ‖u‖ * ‖w‖ * ‖v‖ ^ 2 := by ring

omit [CompleteSpace E] in
/-- **Hutchinson Trace Identity**: for any measure `ρ` with finite second moment and isotropic
covariance `∫ v, ⟪v, u⟫ * ⟪v, w⟫ ∂ρ = ⟪u, w⟫`,
$\int \langle v, T v \rangle \, d\rho(v) = \mathrm{tr}(T)$ for every `T : E →L[ℝ] E`. -/
theorem integral_inner_apply_clm_eq_trace {ρ : Measure E}
    (hρ_int : Integrable (fun v ↦ ‖v‖ ^ 2) ρ)
    (hρ_iso : ∀ u w : E, ∫ v, ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ ∂ρ = ⟪u, w⟫_ℝ) (T : E →L[ℝ] E) :
    ∫ v, ⟪v, T v⟫_ℝ ∂ρ = LinearMap.trace ℝ E (T : E →ₗ[ℝ] E) := by
  let b := stdOrthonormalBasis ℝ E
  have hexp : (fun v : E ↦ ⟪v, T v⟫_ℝ) =
      fun v : E ↦ ∑ i, ∑ j, (⟪v, b i⟫_ℝ * ⟪v, b j⟫_ℝ) * ⟪b i, T (b j)⟫_ℝ := by
    funext v
    conv_lhs => rw [← b.sum_repr' v]
    simp_rw [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (b _) v]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint_ij (i j : Fin (Module.finrank ℝ E)) :
      Integrable (fun v : E ↦ (⟪v, b i⟫_ℝ * ⟪v, b j⟫_ℝ) * ⟪b i, T (b j)⟫_ℝ) ρ :=
    (integrable_inner_mul_inner_of_norm_sq hρ_int (b i) (b j)).mul_const _
  rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hint_ij _ j, integral_mul_const, hρ_iso,
    b.inner_eq_ite]
  simp [LinearMap.trace_eq_sum_inner (T : E →ₗ[ℝ] E) b]

/-- Pointwise sliced score matching integrand:
$\frac{1}{2}\langle v, s(x)\rangle^2 + \langle v, Ds(x)(v)\rangle$. -/
def slicedScoreIntegrand (s : E → E) (x v : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪v, s x⟫_ℝ ^ 2 + ⟪v, fderiv ℝ s x v⟫_ℝ

omit [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional equality for `slicedScoreIntegrand`. -/
lemma slicedScoreIntegrand_def (s : E → E) (x v : E) :
    slicedScoreIntegrand s x v = (1 / 2 : ℝ) * ⟪v, s x⟫_ℝ ^ 2 + ⟪v, fderiv ℝ s x v⟫_ℝ := by rfl

/-- **Sliced score matching objective**:
$\int \int \bigl(\frac{1}{2}\langle v, s(x)\rangle^2 + \langle v, Ds(x)(v)\rangle\bigr)\,
d\rho(v)\,d\mu(x)$. -/
def slicedScoreMatchingObj (s : E → E) (μ ρ : Measure E) : ℝ :=
  ∫ x, ∫ v, slicedScoreIntegrand s x v ∂ρ ∂μ

omit [CompleteSpace E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Definitional equality for `slicedScoreMatchingObj`. -/
lemma slicedScoreMatchingObj_def (s : E → E) (μ ρ : Measure E) :
    slicedScoreMatchingObj s μ ρ = ∫ x, ∫ v, slicedScoreIntegrand s x v ∂ρ ∂μ := by rfl

omit [CompleteSpace E] in
/-- **Pointwise Hutchinson / Sliced Score Matching Identity**: for any isotropic measure `ρ` with
finite second moment,
$\int \bigl(\frac{1}{2}\langle v, s(x)\rangle^2 + \langle v, Ds(x)(v)\rangle\bigr)\,d\rho(v)
= \frac{1}{2}\|s(x)\|^2 + \nabla \cdot s(x)$. -/
theorem integral_slicedScoreIntegrand_eq_implicit {ρ : Measure E}
    (hρ_int : Integrable (fun v ↦ ‖v‖ ^ 2) ρ)
    (hρ_iso : ∀ u w : E, ∫ v, ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ ∂ρ = ⟪u, w⟫_ℝ) (s : E → E) (x : E) :
    ∫ v, slicedScoreIntegrand s x v ∂ρ = (1 / 2 : ℝ) * ‖s x‖ ^ 2 + divVec s x := by
  have h1_int : Integrable (fun v ↦ (1 / 2 : ℝ) * ⟪v, s x⟫_ℝ ^ 2) ρ := by
    have h := (integrable_inner_mul_inner_of_norm_sq hρ_int (s x) (s x)).const_mul (1 / 2 : ℝ)
    simpa only [sq] using h
  have h2_int : Integrable (fun v ↦ ⟪v, fderiv ℝ s x v⟫_ℝ) ρ := by
    have hmeas : AEStronglyMeasurable (fun v : E ↦ ⟪v, fderiv ℝ s x v⟫_ℝ) ρ :=
      (continuous_id.inner (fderiv ℝ s x).continuous).aestronglyMeasurable
    refine (hρ_int.const_mul ‖fderiv ℝ s x‖).mono' hmeas (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪v, fderiv ℝ s x v⟫_ℝ|
        ≤ ‖v‖ * ‖fderiv ℝ s x v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖fderiv ℝ s x‖ * ‖v‖) := by gcongr; exact (fderiv ℝ s x).le_opNorm _
      _ = ‖fderiv ℝ s x‖ * ‖v‖ ^ 2 := by ring
  simp_rw [slicedScoreIntegrand_def]
  rw [integral_add h1_int h2_int, integral_const_mul]
  have hsq : ∫ v, ⟪v, s x⟫_ℝ ^ 2 ∂ρ = ‖s x‖ ^ 2 := by
    simp_rw [sq]
    rw [hρ_iso (s x) (s x), real_inner_self_eq_norm_sq, sq]
  rw [hsq, integral_inner_apply_clm_eq_trace hρ_int hρ_iso (fderiv ℝ s x), divVec_apply]

omit [CompleteSpace E] in
/-- **Sliced Score Matching Equivalence**:
`slicedScoreMatchingObj s μ ρ = implicitScoreMatchingObj s μ` for every isotropic measure `ρ`
with finite second moment. -/
theorem slicedScoreMatchingObj_eq_implicit {ρ : Measure E}
    (hρ_int : Integrable (fun v ↦ ‖v‖ ^ 2) ρ)
    (hρ_iso : ∀ u w : E, ∫ v, ⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ ∂ρ = ⟪u, w⟫_ℝ) (s : E → E) (μ : Measure E) :
    slicedScoreMatchingObj s μ ρ = implicitScoreMatchingObj s μ := by
  rw [slicedScoreMatchingObj_def, implicitScoreMatchingObj_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact integral_slicedScoreIntegrand_eq_implicit hρ_int hρ_iso s x

/-- **Standard Gaussian Sliced Score Matching Equivalence**:
`slicedScoreMatchingObj s μ (stdGaussian E) = implicitScoreMatchingObj s μ`. -/
theorem slicedScoreMatchingObj_stdGaussian_eq_implicit (s : E → E) (μ : Measure E) :
    slicedScoreMatchingObj s μ (stdGaussian E) = implicitScoreMatchingObj s μ :=
  slicedScoreMatchingObj_eq_implicit (IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num))
    stdGaussian_inner_mul_inner s μ

end SlicedSM

/-! ### 7. `[Nontrivial]` `EuclideanSpace ℝ (Fin 2)` Positive and Negative Witnesses -/

section Witnesses

/-- The 2D standard Gaussian Lebesgue density
$p_2(x) = (2\pi)^{-1} \exp(-\|x\|^2 / 2)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def stdGaussianPDF2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * π)⁻¹ * Real.exp (-‖x‖ ^ 2 / 2)

/-- Definitional equality for `stdGaussianPDF2D`. -/
lemma stdGaussianPDF2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    stdGaussianPDF2D x = (2 * π)⁻¹ * Real.exp (-‖x‖ ^ 2 / 2) := by rfl

/-- `stdGaussianPDF2D` is strictly positive everywhere. -/
theorem stdGaussianPDF2D_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < stdGaussianPDF2D x := by
  rw [stdGaussianPDF2D_def]; positivity

/-- The weighted Lebesgue measure of `stdGaussianPDF2D` equals `stdGaussian`. -/
theorem withDensity_stdGaussianPDF2D_eq :
    volume.withDensity (fun x ↦ ENNReal.ofReal (stdGaussianPDF2D x)) =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ congrArg ENNReal.ofReal ?_)
  simp only [stdGaussianPDF2D_def, Fintype.card_fin, Nat.cast_ofNat]
  rw [show (-(2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]

/-- The density score of `stdGaussianPDF2D` at `x` is `-x`. -/
@[simp]
theorem densityScore_stdGaussianPDF2D (x : EuclideanSpace ℝ (Fin 2)) :
    densityScore stdGaussianPDF2D x = -x := by
  have hfn : stdGaussianPDF2D = fun y ↦ (2 * π)⁻¹ * Real.exp (-(1 : ℝ) / 2 * ‖y - 0‖ ^ 2) := by
    funext y; rw [stdGaussianPDF2D_def, sub_zero]; ring_nf
  rw [hfn, densityScore_gaussian_profile (inv_ne_zero (by positivity)) 0 x]; simp

/-- **Positive 2D witness**: for the 2D standard Gaussian and `s(x) = -x`,
`oracleScoreMatchingObj = 0`. -/
theorem gaussian2D_oracle_eq_zero :
    oracleScoreMatchingObj stdGaussianPDF2D (fun x ↦ -x)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) = 0 := by simp [oracleScoreMatchingObj_def]

/-- **Positive 2D witness**: for the 2D standard Gaussian and `s(x) = -x`,
`implicitScoreMatchingObj = -1`. -/
theorem gaussian2D_implicit_eq_neg_one :
    implicitScoreMatchingObj (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) = -1 := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) μ :=
    IsGaussian.memLp_two_id.integrable_norm_pow (by norm_num)
  have h1_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖-x‖ ^ 2) μ := by
    simpa only [norm_neg] using hnorm_int.const_mul (1 / 2 : ℝ)
  have hdiv : ∀ x : EuclideanSpace ℝ (Fin 2), divVec (fun y ↦ -y) x = -2 := fun x ↦ by
    change divVec (-fun y : EuclideanSpace ℝ (Fin 2) ↦ y) x = -2
    rw [divVec_neg, divVec_fun_id, finrank_euclideanSpace_fin]; norm_num
  have h2_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ divVec (fun y ↦ -y) x) μ := by
    simp_rw [hdiv]; exact integrable_const (-2)
  rw [implicitScoreMatchingObj_def, integral_add h1_int h2_int]
  simp_rw [norm_neg, hdiv]
  rw [integral_const_mul, integral_norm_sq_stdGaussian, integral_const,
    finrank_euclideanSpace_fin, probReal_univ, one_smul]
  norm_num

/-- **Negative 2D optimality witness**: on the 2D standard Gaussian, the zero score `s = 0` gives
`implicitScoreMatchingObj = 0 > -1` and `oracleScoreMatchingObj = 2 > 0`. -/
theorem gaussian2D_zero_score_suboptimal :
    implicitScoreMatchingObj (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) = 0 ∧
      (-1 : ℝ) < implicitScoreMatchingObj (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      oracleScoreMatchingObj stdGaussianPDF2D
        (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) = 2 := by
  refine ⟨implicitScoreMatchingObj_zero _, by rw [implicitScoreMatchingObj_zero]; norm_num, ?_⟩
  rw [oracleScoreMatchingObj_def]
  simp_rw [Pi.zero_apply, zero_sub, densityScore_stdGaussianPDF2D, neg_neg]
  rw [integral_norm_sq_stdGaussian, finrank_euclideanSpace_fin, Nat.cast_ofNat]

/-- **Negative unnormalized witness**: for the unnormalized constant density `p = 1` on
`EuclideanSpace ℝ (Fin 2)` and nonzero constant score `s = fun _ ↦ EuclideanSpace.single 0 1`,
`μ = volume` has `s ≠ densityScore p` everywhere while `oracleScoreMatchingObj = 0` (Bochner
default) and all integrability hypotheses of Hyvärinen fail. -/
theorem unnormalized_const_one_fails_hyvarinen :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
    let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    μ = volume ∧ (∀ x, 0 < p x) ∧ (∀ x, s x ≠ densityScore p x) ∧
      oracleScoreMatchingObj p s μ = 0 ∧ ¬ Integrable (fun x ↦ p x • s x) volume ∧
      ¬ Integrable (fun x ↦ ‖s x‖ ^ 2) μ ∧
      ¬ Integrable (fun x ↦ (1 / 2 : ℝ) * ‖s x‖ ^ 2 + divVec s x) μ := by
  intro p μ s
  have hμ : μ = volume := by simp [μ, p]
  have hs_norm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
  have hvol_univ : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ = ⊤ := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).map_eq,
      Measure.map_apply (PiLp.volume_preserving_toLp (Fin 2)).measurable MeasurableSet.univ,
      Set.preimage_univ, volume_pi, Measure.pi_univ]
    simp
  have hne : ∀ x, s x ≠ densityScore p x := fun x h ↦ by
    have h0 : s x = 0 := by simpa [p] using h
    have h1 : ‖s x‖ = 0 := by rw [h0, norm_zero]
    simp [s, hs_norm] at h1
  have hnot_s : ¬ Integrable (fun x ↦ p x • s x) volume := by
    intro hint
    have hc : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) volume := by simpa [p, s] using hint
    rcases integrable_const_iff.mp hc with h0 | hlt
    · have h0' := congrArg norm h0; rw [hs_norm, norm_zero] at h0'; norm_num at h0'
    · exact absurd hlt.measure_univ_lt_top (by simp [hvol_univ])
  have hnot_s2 : ¬ Integrable (fun x ↦ ‖s x‖ ^ 2) μ := by
    rw [hμ]; intro hint
    have hc : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) volume := by
      simpa [s, hs_norm] using hint
    rcases integrable_const_iff.mp hc with h0 | hlt
    · norm_num at h0
    · exact absurd hlt.measure_univ_lt_top (by simp [hvol_univ])
  have hnot_imp : ¬ Integrable (fun x ↦ (1 / 2 : ℝ) * ‖s x‖ ^ 2 + divVec s x) μ := by
    rw [hμ]; intro hint
    have hc : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ)) volume := by
      simpa [s, hs_norm] using hint
    rcases integrable_const_iff.mp hc with h0 | hlt
    · norm_num at h0
    · exact absurd hlt.measure_univ_lt_top (by simp [hvol_univ])
  refine ⟨hμ, fun _ ↦ zero_lt_one, hne, ?_, hnot_s, hnot_s2, hnot_imp⟩
  rw [oracleScoreMatchingObj_def, hμ]
  have hpt : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖s x - densityScore p x‖ ^ 2) =
      fun _ ↦ (1 : ℝ) := by
    funext x; simp [p, s, hs_norm]
  rw [hpt, integral_const, measureReal_def, hvol_univ, ENNReal.toReal_top, zero_smul]

/-- **Negative wrong-density witness**: pairing the unnormalized density `p = 1` with the 2D
standard Gaussian measure `μ = stdGaussian` and `s(x) = -x` violates Hyvärinen's identity
(`-1 ≠ 1`). -/
theorem wrong_density_const_one_fails_hyvarinen :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ -x
    implicitScoreMatchingObj s μ ≠
      (1 / 2 : ℝ) * oracleScoreMatchingObj p s μ -
        (1 / 2 : ℝ) * ∫ x, ‖densityScore p x‖ ^ 2 ∂μ := by
  intro p μ s
  rw [gaussian2D_implicit_eq_neg_one]
  have hor : oracleScoreMatchingObj p s μ = 2 := by
    simp only [oracleScoreMatchingObj_def, p, s, densityScore_const, sub_zero, norm_neg]
    rw [integral_norm_sq_stdGaussian, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  have hfi : ∫ x, ‖densityScore p x‖ ^ 2 ∂μ = 0 := by simp [p]
  rw [hor, hfi]; norm_num

end Witnesses

end PaperLib.InformationTheory
