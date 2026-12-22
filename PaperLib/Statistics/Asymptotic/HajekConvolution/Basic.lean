module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.ComplexMGF
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.FunctionalLimit.ContinuousMapping

/-!
# Foundations for the Hájek–Le Cam Convolution Theorem

This module defines the optimal inverse-information influence component `optimalInfluenceScore` and
the Hájek–Le Cam residual sequence `hajekResidualSeq`, and establishes the characteristic-function,
tightness, and Gaussian-convolution cancellation tools used to prove the Hájek–Le Cam convolution
theorem:

1. **Influence score and residual sequence**: `optimalInfluenceScore` and `hajekResidualSeq` with
   definitional and `@[simp, grind =]` evaluation lemmas.
2. **Analytic continuation and tilted-invariance characteristic function**:
   `cexp_weighted_analytic_continuation` extends exponential-tilt identities from real parameters to
   the complex plane for joint laws with Gaussian second marginal, and
   `hajek_joint_charFun_of_tilted_invariance` derives the exact joint characteristic function of
   `(U, Δ)` from local regularity invariance under exponential tilting.
3. **Joint tightness and Gaussian convolution cancellation**:
   `isTightMeasureSet_range_prodMk_of_tendstoInDistribution` lifts marginal distributional
   convergence on Polish Borel spaces to joint tightness, and `conv_multivariateGaussian_injective`
   proves left cancellation of multivariate Gaussian convolution on finite measures.

## Main declarations

* `ProbabilityTheory.optimalInfluenceScore`, `ProbabilityTheory.optimalInfluenceScore_def`,
  `ProbabilityTheory.optimalInfluenceScore_apply`: the optimal inverse-information score component.
* `ProbabilityTheory.hajekResidualSeq`, `ProbabilityTheory.hajekResidualSeq_def`,
  `ProbabilityTheory.hajekResidualSeq_apply`: the Hájek–Le Cam residual sequence.
* `ProbabilityTheory.cexp_weighted_analytic_continuation`,
  `ProbabilityTheory.hajek_joint_charFun_of_tilted_invariance`: analytic continuation of
  complex-exponentially weighted Gaussian tilts and the joint characteristic function factorization.
* `ProbabilityTheory.isTightMeasureSet_range_prodMk_of_tendstoInDistribution`,
  `ProbabilityTheory.conv_multivariateGaussian_injective`: joint tightness from marginal
  distributional limits and injectivity of convolution with `multivariateGaussian 0 S`.

## References

* Frederic J. N. Jorgensen, Steven G. Johnson, *Fundamental Bounds and Efficient Estimation for
  Dead-Time-Constrained Event Detection, with Application to Single-Photon Lidar*,
  arXiv:2605.23210 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

section InfluenceAndResidual

/-- The asymptotically optimal inverse-information influence component
`S_n^*(ω) = (J * I₀_mat⁻¹).toEuclideanLin (Δ i ω)`. -/
noncomputable def optimalInfluenceScore {ι I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ι → Type*} (J : Matrix K₀ I₀ ℝ) (I₀_mat : Matrix I₀ I₀ ℝ)
    (Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀) (i : ι) (ω : Ω i) : EuclideanSpace ℝ K₀ :=
  (J * I₀_mat⁻¹).toEuclideanLin (Δ i ω)

/-- Unfolding lemma for `optimalInfluenceScore`. -/
theorem optimalInfluenceScore_def {ι I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ι → Type*} (J : Matrix K₀ I₀ ℝ) (I₀_mat : Matrix I₀ I₀ ℝ)
    (Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀) :
    optimalInfluenceScore J I₀_mat Δ = fun i ω ↦ (J * I₀_mat⁻¹).toEuclideanLin (Δ i ω) := by rfl

/-- Pointwise evaluation of `optimalInfluenceScore`. -/
@[simp, grind =]
theorem optimalInfluenceScore_apply {ι I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ι → Type*} (J : Matrix K₀ I₀ ℝ) (I₀_mat : Matrix I₀ I₀ ℝ)
    (Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀) (i : ι) (ω : Ω i) :
    optimalInfluenceScore J I₀_mat Δ i ω = (J * I₀_mat⁻¹).toEuclideanLin (Δ i ω) := by rfl

/-- The Hájek–Le Cam residual sequence
`U_i(ω) = r i • (T i ω - ψ θ₀) - (J * I₀_mat⁻¹).toEuclideanLin (Δ i ω)`. -/
noncomputable def hajekResidualSeq {ι I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ι → Type*} (r : ι → ℝ) (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (θ₀ : EuclideanSpace ℝ I₀) (T : (i : ι) → Ω i → EuclideanSpace ℝ K₀)
    (J : Matrix K₀ I₀ ℝ) (I₀_mat : Matrix I₀ I₀ ℝ)
    (Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀) (i : ι) (ω : Ω i) : EuclideanSpace ℝ K₀ :=
  r i • (T i ω - ψ θ₀) - optimalInfluenceScore J I₀_mat Δ i ω

/-- Unfolding lemma for `hajekResidualSeq`. -/
theorem hajekResidualSeq_def {ι I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ι → Type*} (r : ι → ℝ) (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (θ₀ : EuclideanSpace ℝ I₀) (T : (i : ι) → Ω i → EuclideanSpace ℝ K₀)
    (J : Matrix K₀ I₀ ℝ) (I₀_mat : Matrix I₀ I₀ ℝ)
    (Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀) :
    hajekResidualSeq r ψ θ₀ T J I₀_mat Δ =
      fun i ω ↦ r i • (T i ω - ψ θ₀) - optimalInfluenceScore J I₀_mat Δ i ω := by rfl

/-- Pointwise evaluation of `hajekResidualSeq`. -/
@[simp, grind =]
theorem hajekResidualSeq_apply {ι I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    {Ω : ι → Type*} (r : ι → ℝ) (ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀)
    (θ₀ : EuclideanSpace ℝ I₀) (T : (i : ι) → Ω i → EuclideanSpace ℝ K₀)
    (J : Matrix K₀ I₀ ℝ) (I₀_mat : Matrix I₀ I₀ ℝ)
    (Δ : (i : ι) → Ω i → EuclideanSpace ℝ I₀) (i : ι) (ω : Ω i) :
    hajekResidualSeq r ψ θ₀ T J I₀_mat Δ i ω =
      r i • (T i ω - ψ θ₀) - (J * I₀_mat⁻¹).toEuclideanLin (Δ i ω) := by rfl

end InfluenceAndResidual

section CharacteristicAndTightness

private lemma inner_toEuclideanLin_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ κ)
    (y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪A.transpose.toEuclideanLin x, y⟫ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma toEuclideanLin_mul_apply {ι κ τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (A : Matrix τ κ ℝ) (B : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma integrableExpSet_withDensity_eq_univ
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (μ_joint : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀))
    {I_mat : Matrix I₀ I₀ ℝ} (hI : I_mat.PosSemidef)
    (hΔ : μ_joint.map Prod.snd = multivariateGaussian 0 I_mat)
    {g : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ} (hg_meas : Measurable g)
    (hg0 : ∀ x, 0 ≤ g x) (hg_bdd : ∀ x, g x ≤ 3)
    (v : EuclideanSpace ℝ I₀) :
    integrableExpSet (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ ⟪v, p.2⟫)
      (μ_joint.withDensity (fun p ↦ ENNReal.ofReal (g p))) = Set.univ := by
  ext r
  simp only [integrableExpSet, mem_ofPred_eq, mem_univ, iff_true]
  rw [show (fun p ↦ ENNReal.ofReal (g p)) = fun p ↦ ((g p).toNNReal : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul₀ (by fun_prop)]
  have hexp_Δ : Integrable (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦
      Real.exp (r * ⟪v, p.2⟫)) μ_joint := by
    have hlaw : HasLaw (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ ⟪p.2, v⟫)
        (gaussianReal 0 ⟨v.ofLp ⬝ᵥ I_mat.mulVec v.ofLp, hI.dotProduct_mulVec_nonneg v.ofLp⟩)
        μ_joint := by
      simpa using hasLaw_inner_right_multivariateGaussian (P' := μ_joint) (Z := Prod.snd) hI
        ⟨measurable_snd.aemeasurable, hΔ⟩ v
    have hcomm : (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ Real.exp (r * ⟪v, p.2⟫)) =
        (fun x : ℝ ↦ Real.exp (r * x)) ∘ (fun p ↦ ⟪p.2, v⟫) := by
      ext p; simp [real_inner_comm]
    rw [hcomm]
    exact hlaw.integrable_fun_comp (integrable_exp_mul_gaussianReal r)
  refine (hexp_Δ.const_mul 3).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hg0 p), smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (hg0 p), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hg_bdd p) (Real.exp_pos _).le

/-- Analytic continuation for exponentially tilted characteristic integrals under a Gaussian second
marginal: if `μ_joint.map Prod.snd = multivariateGaussian 0 I_mat` with `I_mat.PosSemidef`, `θ` is
measurable, and `g : ℂ → ℂ` is entire and agrees with
`r ↦ ∫ p, cexp ((θ p : ℂ) * I) * (Real.exp (r * ⟪v, p.2⟫) : ℂ) ∂μ_joint` for every real `r`,
then the identity extends to every `z : ℂ`. -/
theorem cexp_weighted_analytic_continuation
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (μ_joint : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀))
    {I_mat : Matrix I₀ I₀ ℝ} (hI : I_mat.PosSemidef)
    (hΔ : μ_joint.map Prod.snd = multivariateGaussian 0 I_mat)
    {θ : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ} (hθ_meas : Measurable θ)
    (v : EuclideanSpace ℝ I₀) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g Set.univ)
    (hreal : ∀ r : ℝ, ∫ p, cexp ((θ p : ℂ) * I) * (Real.exp (r * ⟪v, p.2⟫) : ℂ) ∂μ_joint = g r)
    (z : ℂ) :
    ∫ p, cexp ((θ p : ℂ) * I) * cexp (z * (⟪v, p.2⟫ : ℂ)) ∂μ_joint = g z := by
  let X : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ := fun p ↦ ⟪v, p.2⟫
  let w₁ : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ := fun p ↦ Real.cos (θ p) + 2
  let w₂ : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ := fun p ↦ Real.sin (θ p) + 2
  have hw₁_meas : Measurable w₁ := by fun_prop
  have hw₂_meas : Measurable w₂ := by fun_prop
  have hw₁_0 (p) : 0 ≤ w₁ p := by dsimp [w₁]; linarith [Real.neg_one_le_cos (θ p)]
  have hw₁_3 (p) : w₁ p ≤ 3 := by dsimp [w₁]; linarith [Real.cos_le_one (θ p)]
  have hw₂_0 (p) : 0 ≤ w₂ p := by dsimp [w₂]; linarith [Real.neg_one_le_sin (θ p)]
  have hw₂_3 (p) : w₂ p ≤ 3 := by dsimp [w₂]; linarith [Real.sin_le_one (θ p)]
  let μ₁ := μ_joint.withDensity (fun p ↦ ENNReal.ofReal (w₁ p))
  let μ₂ := μ_joint.withDensity (fun p ↦ ENNReal.ofReal (w₂ p))
  have hint_X_cexp (w : ℂ) : Integrable (fun p ↦ cexp (w * (X p : ℂ))) μ_joint := by
    have hlaw : HasLaw (fun p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ ⟪p.2, v⟫)
        (gaussianReal 0 ⟨v.ofLp ⬝ᵥ I_mat.mulVec v.ofLp, hI.dotProduct_mulVec_nonneg v.ofLp⟩)
        μ_joint := by
      simpa using hasLaw_inner_right_multivariateGaussian (P' := μ_joint) (Z := Prod.snd) hI
        ⟨measurable_snd.aemeasurable, hΔ⟩ v
    have hcomm : (fun p ↦ Real.exp (w.re * X p)) =
        (fun x : ℝ ↦ Real.exp (w.re * x)) ∘ (fun p ↦ ⟪p.2, v⟫) := by
      ext p; simp [X, real_inner_comm]
    have hexp_re : Integrable (fun p ↦ Real.exp (w.re * X p)) μ_joint := by
      rw [hcomm]; exact hlaw.integrable_fun_comp (integrable_exp_mul_gaussianReal w.re)
    refine hexp_re.mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
    rw [Complex.norm_exp]; simp
  have h_ana_of_univ (μ_w : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀))
      (heq : integrableExpSet X μ_w = Set.univ) : AnalyticOnNhd ℂ (complexMGF X μ_w) Set.univ := by
    have hdom : {w : ℂ | w.re ∈ interior (integrableExpSet X μ_w)} = Set.univ := by simp [heq]
    exact hdom ▸ analyticOnNhd_complexMGF (X := X) (μ := μ_w)
  have hF_analytic : AnalyticOnNhd ℂ
      (fun w ↦ ∫ p, cexp ((θ p : ℂ) * I) * cexp (w * (X p : ℂ)) ∂μ_joint) Set.univ := by
    have h1 := h_ana_of_univ μ₁
      (integrableExpSet_withDensity_eq_univ μ_joint hI hΔ hw₁_meas hw₁_0 hw₁_3 v)
    have h2 := h_ana_of_univ μ₂
      (integrableExpSet_withDensity_eq_univ μ_joint hI hΔ hw₂_meas hw₂_0 hw₂_3 v)
    have h0 : AnalyticOnNhd ℂ (complexMGF X μ_joint) Set.univ := by
      have hw0_meas : Measurable (fun _ : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ ↦ (1 : ℝ)) :=
        measurable_const
      have heq := integrableExpSet_withDensity_eq_univ μ_joint hI hΔ hw0_meas
        (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) v
      have hd1 : μ_joint.withDensity (fun _ ↦ ENNReal.ofReal (1 : ℝ)) = μ_joint := by simp
      exact h_ana_of_univ μ_joint (hd1 ▸ heq)
    have h_decomp : (fun w ↦ ∫ p, cexp ((θ p : ℂ) * I) * cexp (w * (X p : ℂ)) ∂μ_joint) =
        fun w ↦ (complexMGF X μ₁ w - 2 * complexMGF X μ_joint w) +
          I * (complexMGF X μ₂ w - 2 * complexMGF X μ_joint w) := by
      ext w
      have hμ_w (u : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ) (hu_meas : Measurable u)
          (hu0 : ∀ p, 0 ≤ u p) :
          complexMGF X (μ_joint.withDensity (fun p ↦ ENNReal.ofReal (u p))) w =
            ∫ p, (u p : ℂ) * cexp (w * (X p : ℂ)) ∂μ_joint := by
        dsimp only [complexMGF]
        rw [show (fun p ↦ ENNReal.ofReal (u p)) = fun p ↦ ((u p).toNNReal : ℝ≥0∞) from rfl,
          integral_withDensity_eq_integral_smul₀ (by fun_prop)]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (hu0 p), real_smul]
      rw [hμ_w w₁ hw₁_meas hw₁_0, hμ_w w₂ hw₂_meas hw₂_0]
      dsimp only [complexMGF]
      let f0 := fun p ↦ cexp (w * (X p : ℂ))
      let f1 := fun p ↦ (w₁ p : ℂ) * f0 p
      let f2 := fun p ↦ (w₂ p : ℂ) * f0 p
      have hint0 : Integrable f0 μ_joint := hint_X_cexp w
      have hint1 : Integrable f1 μ_joint :=
        hint0.bdd_mul (by fun_prop) (ae_of_all _ fun p ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (hw₁_0 p)]; exact hw₁_3 p)
      have hint2 : Integrable f2 μ_joint :=
        hint0.bdd_mul (by fun_prop) (ae_of_all _ fun p ↦ by
          rw [Complex.norm_real, Real.norm_of_nonneg (hw₂_0 p)]; exact hw₂_3 p)
      have hsplit : (fun p ↦ cexp ((θ p : ℂ) * I) * f0 p) =
          fun p ↦ (f1 p - (2 : ℂ) * f0 p) + I * (f2 p - (2 : ℂ) * f0 p) := by
        ext p; dsimp only [f1, f2, f0, w₁, w₂]; push_cast; rw [exp_mul_I]; ring
      change ∫ p, cexp ((θ p : ℂ) * I) * f0 p ∂μ_joint =
        (∫ p, f1 p ∂μ_joint - 2 * ∫ p, f0 p ∂μ_joint) +
          I * (∫ p, f2 p ∂μ_joint - 2 * ∫ p, f0 p ∂μ_joint)
      rw [hsplit, integral_add (f := fun p ↦ f1 p - (2 : ℂ) * f0 p)
        (g := fun p ↦ I * (f2 p - (2 : ℂ) * f0 p))
        (hint1.sub (hint0.const_mul 2)) ((hint2.sub (hint0.const_mul 2)).const_mul I),
        integral_const_mul I (fun p ↦ f2 p - (2 : ℂ) * f0 p),
        integral_sub (f := f1) (g := fun p ↦ (2 : ℂ) * f0 p) hint1 (hint0.const_mul 2),
        integral_sub (f := f2) (g := fun p ↦ (2 : ℂ) * f0 p) hint2 (hint0.const_mul 2),
        integral_const_mul (2 : ℂ) f0]
    rw [h_decomp]
    exact (h1.sub (analyticOnNhd_const.mul h0)).add
      (analyticOnNhd_const.mul (h2.sub (analyticOnNhd_const.mul h0)))
  refine hF_analytic.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ
    (z₀ := (0 : ℂ)) (mem_univ _) ?_ (mem_univ z)
  have hfreq_real : ∃ᶠ x : ℝ in 𝓝[≠] (0 : ℝ), (x : ℂ) ∈ {w : ℂ |
      ∫ p, cexp ((θ p : ℂ) * I) * cexp (w * (X p : ℂ)) ∂μ_joint = g w} := by
    refine Filter.Eventually.frequently (Eventually.of_forall fun r ↦ ?_)
    simp only [mem_ofPred_eq, X]
    rw [← hreal r]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [Complex.ofReal_exp, Complex.ofReal_mul]
  exact (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
    fun x hx ↦ by simpa using hx).frequently hfreq_real

/-- Joint characteristic function factorization from exponential-tilt shift invariance: if
`μ_joint.map Prod.snd = multivariateGaussian 0 I_mat` with `I_mat.PosDef` and tilting `μ_joint` by
`exp (⟪h, p.2⟫ - ⟪h, I_mat h⟫ / 2)` shifts the first marginal by `J h` while preserving law `M`,
then the residual `p.1 - (J * I_mat⁻¹) p.2` and `p.2` have a factored joint characteristic
function. -/
theorem hajek_joint_charFun_of_tilted_invariance
    {I₀ K₀ : Type*} [Fintype I₀] [DecidableEq I₀] [Fintype K₀] [DecidableEq K₀]
    (μ_joint : Measure (EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀))
    {I_mat : Matrix I₀ I₀ ℝ} (hI : I_mat.PosDef) (J : Matrix K₀ I₀ ℝ)
    (M : Measure (EuclideanSpace ℝ K₀))
    (hΔ : μ_joint.map Prod.snd = multivariateGaussian 0 I_mat)
    (htilt : ∀ h : EuclideanSpace ℝ I₀,
      (μ_joint.withDensity (fun p ↦ ENNReal.ofReal
        (Real.exp (⟪h, p.2⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2)))).map
          (fun p ↦ p.1 - J.toEuclideanLin h) = M)
    (t : EuclideanSpace ℝ K₀) (s : EuclideanSpace ℝ I₀) :
    ∫ p, cexp ((⟪p.1 - (J * I_mat⁻¹).toEuclideanLin p.2, t⟫ : ℂ) * I + (⟪p.2, s⟫ : ℂ) * I)
      ∂μ_joint =
      (charFun M t * cexp ((⟪t, (J * I_mat⁻¹ * J.transpose).toEuclideanLin t⟫ : ℂ) / 2)) *
        cexp (-((⟪s, I_mat.toEuclideanLin s⟫ : ℂ) / 2)) := by
  let U_fn : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → EuclideanSpace ℝ K₀ :=
    fun p ↦ p.1 - (J * I_mat⁻¹).toEuclideanLin p.2
  let a_vec : EuclideanSpace ℝ I₀ := I_mat⁻¹.toEuclideanLin (J.transpose.toEuclideanLin t)
  let v : EuclideanSpace ℝ I₀ := s - a_vec
  have hI_symm : I_mat.IsSymm := by simpa [Matrix.isHermitian_iff_isSymm] using hI.isHermitian
  have hIinv_symm : I_mat⁻¹.IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hI.inv.isHermitian
  have hIIinv : I_mat * I_mat⁻¹ = 1 :=
    mul_nonsing_inv I_mat (isUnit_iff_ne_zero.mpr hI.det_pos.ne')
  have hIa : I_mat.toEuclideanLin a_vec = J.transpose.toEuclideanLin t := by
    dsimp only [a_vec]
    rw [← toEuclideanLin_mul_apply, hIIinv, Matrix.toLpLin_one, LinearMap.id_apply]
  let θ : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ :=
    fun p ↦ ⟪U_fn p, t⟫ + ⟪a_vec, p.2⟫
  have hθ_meas : Measurable θ := by fun_prop
  have hθ_eq (p : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀) : θ p = ⟪p.1, t⟫ := by
    dsimp only [θ, U_fn, a_vec]
    rw [inner_sub_left, real_inner_comm t ((J * I_mat⁻¹).toEuclideanLin p.2),
      inner_toEuclideanLin_transpose (J * I_mat⁻¹) t p.2, Matrix.transpose_mul, hIinv_symm.eq,
      toEuclideanLin_mul_apply]
    ring
  let g_rhs : ℂ → ℂ := fun z ↦ charFun M t *
    cexp (((⟪v, I_mat.toEuclideanLin v⟫ : ℂ) / 2) * z ^ 2 +
      ((⟪J.transpose.toEuclideanLin t, v⟫ : ℂ) * I) * z)
  have hg_ana : AnalyticOnNhd ℂ g_rhs Set.univ :=
    analyticOnNhd_const.mul (AnalyticOnNhd.cexp
      ((analyticOnNhd_const.mul (analyticOnNhd_id.pow 2)).add
        (analyticOnNhd_const.mul analyticOnNhd_id)))
  have hreal (r : ℝ) :
      ∫ p, cexp ((θ p : ℂ) * I) * (Real.exp (r * ⟪v, p.2⟫) : ℂ) ∂μ_joint = g_rhs r := by
    let h := r • v
    have hM := congrArg (fun ν ↦ charFun ν t) (htilt h)
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)] at hM
    let dens : EuclideanSpace ℝ K₀ × EuclideanSpace ℝ I₀ → ℝ :=
      fun p ↦ Real.exp (⟪h, p.2⟫ - ⟪h, I_mat.toEuclideanLin h⟫ / 2)
    rw [show (fun p ↦ ENNReal.ofReal (dens p)) = fun p ↦ ((dens p).toNNReal : ℝ≥0∞) from rfl,
      integral_withDensity_eq_integral_smul₀ (by fun_prop)] at hM
    have hM' : charFun M t = cexp (-((⟪J.toEuclideanLin h, t⟫ : ℂ) * I) -
        (⟪h, I_mat.toEuclideanLin h⟫ : ℂ) / 2) *
        ∫ p, cexp ((θ p : ℂ) * I) * (Real.exp (r * ⟪v, p.2⟫) : ℂ) ∂μ_joint := by
      rw [← hM, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only [dens]
      rw [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_nonneg _), real_smul,
        hθ_eq p, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1
      have hh : ⟪h, p.2⟫ = r * ⟪v, p.2⟫ := by dsimp [h]; rw [real_inner_smul_left]
      rw [hh, inner_sub_left (p.1) (J.toEuclideanLin h) t]
      push_cast
      ring
    dsimp only [g_rhs]
    rw [hM']
    have hexp0 : cexp (-((⟪J.toEuclideanLin h, t⟫ : ℂ) * I) -
        (⟪h, I_mat.toEuclideanLin h⟫ : ℂ) / 2) *
        cexp ((⟪v, I_mat.toEuclideanLin v⟫ : ℂ) / 2 * (r : ℂ) ^ 2 +
          (⟪J.transpose.toEuclideanLin t, v⟫ : ℂ) * I * (r : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have hquad : ⟪h, I_mat.toEuclideanLin h⟫ = r ^ 2 * ⟪v, I_mat.toEuclideanLin v⟫ := by
        dsimp only [h]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      have hlin : ⟪J.toEuclideanLin h, t⟫ = r * ⟪J.transpose.toEuclideanLin t, v⟫ := by
        dsimp only [h]
        rw [map_smul, real_inner_smul_left, real_inner_comm t (J.toEuclideanLin v),
          inner_toEuclideanLin_transpose J t v]
      rw [hquad, hlin]
      push_cast
      rw [show (-((r : ℂ) * (⟪J.transpose.toEuclideanLin t, v⟫ : ℂ) * I) -
          (r : ℂ) ^ 2 * (⟪v, I_mat.toEuclideanLin v⟫ : ℂ) / 2) +
          ((⟪v, I_mat.toEuclideanLin v⟫ : ℂ) / 2 * (r : ℂ) ^ 2 +
          (⟪J.transpose.toEuclideanLin t, v⟫ : ℂ) * I * (r : ℂ)) = 0 by ring, Complex.exp_zero]
    set J_int := ∫ p, cexp ((θ p : ℂ) * I) * (Real.exp (r * ⟪v, p.2⟫) : ℂ) ∂μ_joint
    calc J_int = 1 * J_int := (one_mul _).symm
      _ = (cexp (-((⟪J.toEuclideanLin h, t⟫ : ℂ) * I) -
          (⟪h, I_mat.toEuclideanLin h⟫ : ℂ) / 2) *
          cexp ((⟪v, I_mat.toEuclideanLin v⟫ : ℂ) / 2 * (r : ℂ) ^ 2 +
            (⟪J.transpose.toEuclideanLin t, v⟫ : ℂ) * I * (r : ℂ))) * J_int := by rw [hexp0]
      _ = cexp (-((⟪J.toEuclideanLin h, t⟫ : ℂ) * I) -
          (⟪h, I_mat.toEuclideanLin h⟫ : ℂ) / 2) * J_int *
          cexp ((⟪v, I_mat.toEuclideanLin v⟫ : ℂ) / 2 * (r : ℂ) ^ 2 +
            (⟪J.transpose.toEuclideanLin t, v⟫ : ℂ) * I * (r : ℂ)) := by ring
  have h_at_I :=
    cexp_weighted_analytic_continuation μ_joint hI.posSemidef hΔ hθ_meas v hg_ana hreal I
  have hlhs : ∫ p, cexp ((⟪U_fn p, t⟫ : ℂ) * I + (⟪p.2, s⟫ : ℂ) * I) ∂μ_joint =
      ∫ p, cexp ((θ p : ℂ) * I) * cexp (I * (⟪v, p.2⟫ : ℂ)) ∂μ_joint := by
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    have hv_inner : ⟪a_vec, p.2⟫ + ⟪v, p.2⟫ = ⟪s, p.2⟫ := by
      dsimp only [v]; rw [← inner_add_left, add_sub_cancel]
    have hs_comm : ⟪p.2, s⟫ = ⟪s, p.2⟫ := real_inner_comm s p.2
    dsimp only [θ]
    rw [hs_comm, ← hv_inner]
    push_cast
    ring
  rw [hlhs, h_at_I]
  dsimp only [g_rhs]
  rw [mul_assoc (charFun M t), ← Complex.exp_add]
  refine congrArg (charFun M t * ·) (congrArg cexp ?_)
  have hva : ⟪v, I_mat.toEuclideanLin v⟫ =
      ⟪s, I_mat.toEuclideanLin s⟫ - 2 * ⟪J.transpose.toEuclideanLin t, s⟫ +
        ⟪J.transpose.toEuclideanLin t, a_vec⟫ := by
    dsimp only [v]
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_toEuclideanLin_transpose I_mat a_vec s, hI_symm.eq,
      real_inner_comm (I_mat.toEuclideanLin a_vec) s, hIa,
      real_inner_comm s (J.transpose.toEuclideanLin t),
      real_inner_comm a_vec (J.transpose.toEuclideanLin t)]
    ring
  have hJt_v : ⟪J.transpose.toEuclideanLin t, v⟫ =
      ⟪J.transpose.toEuclideanLin t, s⟫ - ⟪J.transpose.toEuclideanLin t, a_vec⟫ := by
    dsimp only [v]; rw [inner_sub_right]
  have hJt_a : ⟪J.transpose.toEuclideanLin t, a_vec⟫ =
      ⟪t, (J * I_mat⁻¹ * J.transpose).toEuclideanLin t⟫ := by
    dsimp only [a_vec]
    rw [← inner_toEuclideanLin_transpose J t _, ← toEuclideanLin_mul_apply J I_mat⁻¹,
      ← toEuclideanLin_mul_apply (J * I_mat⁻¹) J.transpose]
  rw [I_sq, mul_assoc _ I I, I_mul_I, hva, hJt_v, hJt_a]
  push_cast
  ring

/-- Marginal convergence in distribution on Polish Borel spaces implies tightness of the joint
pushforward laws `(P n).map (fun ω ↦ (X n ω, Y n ω))`. -/
theorem isTightMeasureSet_range_prodMk_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)]
    {E F : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace F] [PolishSpace F] [MeasurableSpace F] [BorelSpace F]
    {X : (n : ℕ) → Ω n → E} {Y : (n : ℕ) → Ω n → F}
    {μE : Measure E} [IsProbabilityMeasure μE] {μF : Measure F} [IsProbabilityMeasure μF]
    (hX : TendstoInDistribution X atTop id P μE)
    (hY : TendstoInDistribution Y atTop id P μF) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (fun ω ↦ (X n ω, Y n ω))) := by
  have hX_tight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) :=
    (ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mp hX.tendsto).1
  have hY_tight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (Y n)) :=
    (ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mp hY.tendsto).1
  refine IsTightMeasureSet.prodMk (hX_tight.subset ?_) (hY_tight.subset ?_)
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    rw [Measure.fst, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((hX.forall_aemeasurable n).prodMk (hY.forall_aemeasurable n))]
    rfl
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    rw [Measure.snd, AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      ((hX.forall_aemeasurable n).prodMk (hY.forall_aemeasurable n))]
    rfl

/-- Left cancellation for multivariate Gaussian convolution: if
`(multivariateGaussian 0 S).conv ν₁ = (multivariateGaussian 0 S).conv ν₂` for finite Borel measures
`ν₁` and `ν₂` on `EuclideanSpace ℝ K₀`, then `ν₁ = ν₂`. -/
theorem conv_multivariateGaussian_injective
    {K₀ : Type*} [Fintype K₀] [DecidableEq K₀]
    (S : Matrix K₀ K₀ ℝ) {ν₁ ν₂ : Measure (EuclideanSpace ℝ K₀)}
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (h : (multivariateGaussian 0 S).conv ν₁ = (multivariateGaussian 0 S).conv ν₂) :
    ν₁ = ν₂ := by
  apply Measure.ext_of_charFun
  ext t
  have ht := congrArg (fun μ ↦ charFun μ t) h
  rw [charFun_conv, charFun_conv] at ht
  have hne : charFun (multivariateGaussian 0 S) t ≠ 0 := by
    by_cases hS : S.PosSemidef
    · rw [charFun_multivariateGaussian hS t]; exact Complex.exp_ne_zero _
    · rw [multivariateGaussian_of_not_posSemidef 0 hS, charFun_dirac]; exact Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne ht

end CharacteristicAndTightness

end ProbabilityTheory

end
