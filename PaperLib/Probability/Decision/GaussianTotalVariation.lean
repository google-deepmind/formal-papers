module

public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Total Variation Identities and Kraft's Minimax Theorem

This module provides two foundational tools for asymptotic hypothesis testing in Gaussian models:
1. **Exact Total Variation Distance Between Homoscedastic Multivariate Gaussians**:
   For a positive-definite covariance matrix $S \in \mathbb{R}^{\iota \times \iota}$ and mean
   vectors $m_0, m_1 \in \mathbb{R}^\iota$, with Mahalanobis separation
   $\delta = \sqrt{(m_1 - m_0)^{\mathsf{T}} S^{-1} (m_1 - m_0)}$, the total variation distance
   satisfies
   $$D_{\mathrm{TV}}\bigl(\mathcal{N}(m_0, S),\, \mathcal{N}(m_1, S)\bigr)
     = \frac{1}{2}\,\mathrm{tvDist}\bigl(\mathcal{N}(m_0, S),\, \mathcal{N}(m_1, S)\bigr)
     = 2\,\Phi\!\left(\frac{\delta}{2}\right) - 1
     = F_{\chi^2_1}\!\left(\frac{\delta^2}{4}\right).$$
2. **Kraft's Minimax Theorem**:
   For any two nonempty convex families $\mathcal{C}_0, \mathcal{C}_1$ of probability densities
   with respect to a $\sigma$-finite reference measure $\mu$ on $X$, the largest worst-case
   power--size gap $\inf_{g \in \mathcal{C}_1} \mathbb{E}_g[\psi] - \sup_{f \in \mathcal{C}_0}
   \mathbb{E}_f[\psi]$ attainable by a randomized test $\psi : X \to [0, 1]$ equals the infimum
   total variation distance
   $\inf_{f \in \mathcal{C}_0,\, g \in \mathcal{C}_1} D_{\mathrm{TV}}(P_f, P_g)$ (and every level
   $q \le \inf D_{\mathrm{TV}}(P_f, P_g)$ is attained by some randomized test $\psi$).

## Main declarations

* `ProbabilityTheory.gaussianMahalanobisDist`: Mahalanobis distance
  $\sqrt{(m_1 - m_0)^{\mathsf{T}} S^{-1} (m_1 - m_0)}$ between Gaussian mean vectors.
* `ProbabilityTheory.cdf_chiSquaredMeasure_one_eq_cdf_gaussianReal`: identity
  $F_{\chi^2_1}(\delta^2 / 4) = 2\,\Phi(|\delta| / 2) - 1$.
* `ProbabilityTheory.tvDist_multivariateGaussian_eq_cdf_gaussianReal` and
  `ProbabilityTheory.tvDist_multivariateGaussian_eq_cdf_chiSquared`: closed-form total variation
  distance formulas for homoscedastic multivariate normal distributions.
* `ProbabilityTheory.kraft_minimax_tvDist_of_isFiniteMeasure` and
  `ProbabilityTheory.kraft_minimax_tvDist`: Kraft's convex-hull total-variation minimax theorem
  for dominated probability families over finite and $\sigma$-finite measure spaces.

## References

* Marcelo J. Moreira, Geert Ridder, Mahrad Sharifvaghefi, *Power Bounds and Efficiency Loss for
  Asymptotically Optimal Tests in IV Regression*, arXiv:2603.21004 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

section DensityTV

private lemma isFiniteMeasure_withDensity_ofReal {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (_hf_meas : Measurable f) (hf_int : Integrable f μ) :
    IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) := by
  refine isFiniteMeasure_withDensity ?_
  have hle : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ∫⁻ x, ‖f x‖ₑ ∂μ :=
    lintegral_mono fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (hle.trans_lt hf_int.2).ne

private lemma withDensity_ofReal_apply_univ {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (_hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) univ =
      ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [withDensity_apply _ .univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg)]

private lemma withDensity_ofReal_real_apply {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) {A : Set X} (hA : MeasurableSet A) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).real A = ∫ x in A, f x ∂μ := by
  rw [withDensity_real_apply_eq_integral hf_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x _ ↦ ENNReal.ofReal_lt_top) hA.nullMeasurableSet]
  refine setIntegral_congr_fun hA fun x _ ↦ ENNReal.toReal_ofReal (hf_nonneg x)

private lemma tvDist_withDensity_ofReal_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℝ}
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
    (heq : ∫ x, f x ∂μ = ∫ x, g x ∂μ) :
    let P := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
    let Q := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
    (1 / 2 : ℝ) * tvDist P Q =
      Q.real {x | f x < g x} - P.real {x | f x < g x} ∧
    (1 / 2 : ℝ) * tvDist P Q = (1 / 2 : ℝ) * ∫ x, |g x - f x| ∂μ := by
  intro P Q
  have hfinP : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hf_meas hf_int
  have hfinQ : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hg_meas hg_int
  have huniv : Q univ = P univ := by
    rw [withDensity_ofReal_apply_univ hg_meas hg_nonneg hg_int,
      withDensity_ofReal_apply_univ hf_meas hf_nonneg hf_int, heq]
  have hsub_eq : ∀ {A : Set X}, MeasurableSet A →
      Q.real A - P.real A = ∫ x in A, (g x - f x) ∂μ := fun {A} hA ↦ by
    rw [withDensity_ofReal_real_apply hg_meas hg_nonneg hA,
      withDensity_ofReal_real_apply hf_meas hf_nonneg hA,
      integral_sub hg_int.integrableOn hf_int.integrableOn]
  let AStar : Set X := {x | f x < g x}
  have hAStar : MeasurableSet AStar := measurableSet_lt hf_meas hg_meas
  have hsup_le : ∀ {A : Set X}, MeasurableSet A →
      Q.real A - P.real A ≤ Q.real AStar - P.real AStar := by
    intro A hA
    rw [hsub_eq hA, hsub_eq hAStar, ← integral_indicator hA, ← integral_indicator hAStar]
    refine integral_mono ((hg_int.sub hf_int).integrableOn.integrable_indicator hA)
      ((hg_int.sub hf_int).integrableOn.integrable_indicator hAStar) fun x ↦ ?_
    by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ AStar
    · simp [hxA, hxS]
    · have hle : g x - f x ≤ 0 := sub_nonpos.mpr (not_lt.mp (hxS : ¬ f x < g x))
      simpa [hxA, hxS] using hle
    · have hge : 0 ≤ g x - f x := sub_nonneg.mpr (le_of_lt (hxS : f x < g x))
      simpa [hxA, hxS] using hge
    · simp [hxA, hxS]
  have hS_nonneg : 0 ≤ Q.real AStar - P.real AStar := by
    rw [hsub_eq hAStar]
    exact setIntegral_nonneg hAStar fun x hx ↦ sub_nonneg.mpr (le_of_lt (hx : f x < g x))
  have hS_le : P AStar ≤ Q AStar :=
    (ENNReal.toReal_le_toReal (measure_ne_top P AStar) (measure_ne_top Q AStar)).1
      (sub_nonneg.mp hS_nonneg)
  have hetv : etvDist Q P = 2 * (Q AStar - P AStar) := by
    rw [etvDist_eq_two_mul_iSup_sub huniv]
    congr 1
    refine le_antisymm (iSup₂_le fun A hA ↦ ?_)
      (le_iSup₂ (f := fun (A : Set X) (_ : MeasurableSet A) ↦ Q A - P A) AStar hAStar)
    rcases le_or_gt (Q A) (P A) with hle | hgt
    · simp [tsub_eq_zero_of_le hle]
    · rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top Q A)),
        ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top Q AStar)),
        ENNReal.toReal_sub_of_le hgt.le (measure_ne_top Q A),
        ENNReal.toReal_sub_of_le hS_le (measure_ne_top Q AStar)]
      exact ENNReal.ofReal_le_ofReal (hsup_le hA)
  have htv_star : (1 / 2 : ℝ) * tvDist P Q = Q.real AStar - P.real AStar := by
    rw [tvDist_comm, tvDist, hetv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_sub_of_le hS_le (measure_ne_top Q AStar)]
    change (1 / 2 : ℝ) * (2 * (Q.real AStar - P.real AStar)) = _
    ring
  have habs_eq : ∫ x, |g x - f x| ∂μ = 2 * (Q.real AStar - P.real AStar) := by
    have hint_abs : Integrable (fun x ↦ |g x - f x|) μ := (hg_int.sub hf_int).abs
    rw [← integral_add_compl hAStar hint_abs]
    have h1 : ∫ x in AStar, |g x - f x| ∂μ = Q.real AStar - P.real AStar := by
      rw [hsub_eq hAStar]
      refine setIntegral_congr_fun hAStar fun x hx ↦
        abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hx : f x < g x)))
    have h2 : ∫ x in AStarᶜ, |g x - f x| ∂μ = P.real AStarᶜ - Q.real AStarᶜ := by
      have hneg : P.real AStarᶜ - Q.real AStarᶜ = -(Q.real AStarᶜ - P.real AStarᶜ) := by ring
      rw [hneg, hsub_eq hAStar.compl, ← integral_neg]
      refine setIntegral_congr_fun hAStar.compl fun x hx ↦ ?_
      rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp (hx : ¬ f x < g x)))]
    have hcompl : Q.real AStarᶜ - P.real AStarᶜ = -(Q.real AStar - P.real AStar) := by
      have hQ_add : Q.real AStar + Q.real AStarᶜ = Q.real univ := by
        rw [← measureReal_union (disjoint_compl_right) hAStar.compl, union_compl_self]
      have hP_add : P.real AStar + P.real AStarᶜ = P.real univ := by
        rw [← measureReal_union (disjoint_compl_right) hAStar.compl, union_compl_self]
      have huniv_real : Q.real univ = P.real univ := by simp [Measure.real, huniv]
      linarith
    rw [h1, h2]
    linarith
  refine ⟨htv_star, ?_⟩
  rw [htv_star, habs_eq]
  ring

end DensityTV

section GaussianTV

/-- Mahalanobis distance `Real.sqrt (mahalanobisForm S (m₁ - m₀))` between two mean vectors under
covariance matrix `S`. -/
noncomputable def gaussianMahalanobisDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (m₀ m₁ : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (mahalanobisForm S (m₁ - m₀))

/-- Definitional unfolding of `ProbabilityTheory.gaussianMahalanobisDist`. -/
lemma gaussianMahalanobisDist_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (m₀ m₁ : EuclideanSpace ℝ ι) :
    gaussianMahalanobisDist S m₀ m₁ = Real.sqrt (mahalanobisForm S (m₁ - m₀)) := by rfl

/-- Mahalanobis distance is always nonnegative. -/
theorem gaussianMahalanobisDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (m₀ m₁ : EuclideanSpace ℝ ι) :
    0 ≤ gaussianMahalanobisDist S m₀ m₁ := by
  rw [gaussianMahalanobisDist_def]
  exact Real.sqrt_nonneg _

/-- Squared Mahalanobis distance equals `mahalanobisForm S (m₁ - m₀)` when `S` is positive
definite. -/
theorem gaussianMahalanobisDist_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m₀ m₁ : EuclideanSpace ℝ ι) :
    gaussianMahalanobisDist S m₀ m₁ ^ 2 = mahalanobisForm S (m₁ - m₀) := by
  rw [gaussianMahalanobisDist_def]
  exact Real.sq_sqrt (mahalanobisForm_nonneg hS (m₁ - m₀))

/-- Whitened Euclidean norm representation of `gaussianMahalanobisDist`. -/
theorem gaussianMahalanobisDist_eq_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m₀ m₁ : EuclideanSpace ℝ ι) :
    gaussianMahalanobisDist S m₀ m₁ =
      ‖((CFC.sqrt S)⁻¹).toEuclideanLin (m₁ - m₀)‖ := by
  rw [gaussianMahalanobisDist_def, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS,
    Real.sqrt_sq (norm_nonneg _)]

/-- Mahalanobis distance from a mean vector to itself is `0`. -/
@[simp, grind =]
theorem gaussianMahalanobisDist_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    gaussianMahalanobisDist S m m = 0 := by
  simp [gaussianMahalanobisDist_def]

/-- Mahalanobis distance is symmetric in its mean arguments. -/
theorem gaussianMahalanobisDist_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (m₀ m₁ : EuclideanSpace ℝ ι) :
    gaussianMahalanobisDist S m₀ m₁ = gaussianMahalanobisDist S m₁ m₀ := by
  rw [gaussianMahalanobisDist_def, gaussianMahalanobisDist_def, ← neg_sub m₀ m₁,
    mahalanobisForm_neg]

/-- Relation between the $\chi^2_1$ cumulative distribution function at $\delta^2 / 4$ and the
standard normal cumulative distribution function at $|\delta| / 2$:
$F_{\chi^2_1}(\delta^2 / 4) = 2\,\Phi(|\delta| / 2) - 1$. -/
theorem cdf_chiSquaredMeasure_one_eq_cdf_gaussianReal (δ : ℝ) :
    cdf (TauCeti.Probability.chiSquaredMeasure 1) (δ ^ 2 / 4) =
      2 * cdf (gaussianReal 0 1) (|δ| / 2) - 1 := by
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq zero_lt_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have hnn : 0 ≤ (|δ| / 2) / Real.sqrt 2 := by positivity
  have herf := TauCeti.Real.erf_eq_regularizedGamma_half_sq hnn
  have hsq : ((|δ| / 2) / Real.sqrt 2) ^ 2 = (δ ^ 2 / 4) / 2 := by
    rw [div_pow, div_pow, sq_abs, Real.sq_sqrt zero_le_two]
    ring
  rw [hsq] at herf
  rw [herf]
  ring

private lemma map_inner_unit_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m u : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) :
    (multivariateGaussian m (1 : Matrix ι ι ℝ)).map (fun y ↦ ⟪u, y⟫) =
      gaussianReal ⟪u, m⟫ 1 := by
  let L : Matrix Unit ι ℝ := Matrix.of (fun _ i ↦ u i)
  have hL_apply : ∀ y : EuclideanSpace ℝ ι, (L.toEuclideanLin y) () = ⟪u, y⟫ := fun y ↦ by
    simp [L, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, mul_comm]
  have hcov : L * (1 : Matrix ι ι ℝ) * L.transpose = (1 : Matrix Unit Unit ℝ) := by
    ext ⟨⟩ ⟨⟩
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq]
    have hnorm := EuclideanSpace.real_norm_sq_eq u
    rw [hu, one_pow] at hnorm
    simpa [L, sq] using hnorm.symm
  have hmap1 :
      (multivariateGaussian m (1 : Matrix ι ι ℝ)).map L.toEuclideanLin =
        multivariateGaussian (L.toEuclideanLin m) (1 : Matrix Unit Unit ℝ) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian m Matrix.PosSemidef.one L 0
    simpa only [add_zero, hcov] using h
  have hcomp : (fun y : EuclideanSpace ℝ ι ↦ ⟪u, y⟫) =
      (fun z : EuclideanSpace ℝ Unit ↦ z ()) ∘ L.toEuclideanLin :=
    funext fun y ↦ (hL_apply y).symm
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap1]
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := L.toEuclideanLin m) (S := (1 : Matrix Unit Unit ℝ)) Matrix.PosSemidef.one (i := ())
  simpa [hL_apply m] using hmp.map_eq

private lemma tvDist_multivariateGaussian_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * tvDist (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)
        (multivariateGaussian v 1) =
      2 * cdf (gaussianReal 0 1) (‖v‖ / 2) - 1 := by
  let P₀ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 1
  let P₁ : Measure (EuclideanSpace ℝ ι) := multivariateGaussian v 1
  by_cases hv : v = 0
  · subst hv
    have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
      rw [TauCeti.Probability.cdf_gaussianReal_zero_one, zero_div, TauCeti.Real.erf_zero]
      ring
    simp [hcdf0]
  · have hδ_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let δ : ℝ := ‖v‖
    let u : EuclideanSpace ℝ ι := δ⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos),
        inv_mul_cancel₀ hδ_pos.ne']
    have hv_eq : v = δ • u := by
      simp [u, δ, smul_smul, mul_inv_cancel₀ hδ_pos.ne']
    let p₀ := TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) 1
    let p₁ := TauCeti.Probability.multivariateGaussianPDFReal v 1
    have hP₀_dens : P₀ = volume.withDensity (fun y ↦ ENNReal.ofReal (p₀ y)) := by
      simpa only [P₀, p₀, TauCeti.Probability.multivariateGaussianPDF_def] using
        TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one 0
    have hP₁_dens : P₁ = volume.withDensity (fun y ↦ ENNReal.ofReal (p₁ y)) := by
      simpa only [P₁, p₁, TauCeti.Probability.multivariateGaussianPDF_def] using
        TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one v
    have htv_star := (tvDist_withDensity_ofReal_eq volume
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 1)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 1)
      (TauCeti.Probability.integrable_multivariateGaussianPDFReal Matrix.PosDef.one 0)
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal v 1)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg v 1)
      (TauCeti.Probability.integrable_multivariateGaussianPDFReal Matrix.PosDef.one v)
      ((TauCeti.Probability.integral_multivariateGaussianPDFReal_eq_one Matrix.PosDef.one 0).trans
        (TauCeti.Probability.integral_multivariateGaussianPDFReal_eq_one Matrix.PosDef.one
          v).symm)).1
    rw [← hP₀_dens, ← hP₁_dens] at htv_star
    let AStar : Set (EuclideanSpace ℝ ι) := {y | δ / 2 < ⟪u, y⟫}
    have hset_eq : {y : EuclideanSpace ℝ ι | p₀ y < p₁ y} = AStar := by
      ext y
      simp only [Set.mem_ofPred_eq, p₀, p₁, AStar,
        TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero, Matrix.det_one,
        Real.one_rpow, mul_one, inv_one]
      have hpi_pos : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by positivity
      rw [mul_lt_mul_iff_right₀ hpi_pos, Real.exp_lt_exp]
      have hquad : -‖y - v‖ ^ 2 / 2 - (-‖y‖ ^ 2 / 2) = δ * (⟪u, y⟫ - δ / 2) := by
        rw [norm_sub_sq_real, hv_eq, real_inner_smul_right, real_inner_comm y u,
          norm_smul, Real.norm_of_nonneg hδ_pos.le, hu_norm, mul_one]
        ring
      have h1 : ⟪y, (1 : Matrix ι ι ℝ).toEuclideanLin y⟫ = ‖y‖ ^ 2 := by simp
      have h2 : ⟪y - v, (1 : Matrix ι ι ℝ).toEuclideanLin (y - v)⟫ = ‖y - v‖ ^ 2 := by simp
      constructor
      · intro hlt
        rw [h1, h2] at hlt
        have hpos : 0 < δ * (⟪u, y⟫ - δ / 2) := by linarith
        exact sub_pos.mp ((mul_pos_iff_of_pos_left hδ_pos).mp hpos)
      · intro hlt
        rw [h1, h2]
        have hpos : 0 < δ * (⟪u, y⟫ - δ / 2) := mul_pos hδ_pos (sub_pos.mpr hlt)
        linarith
    have hmap0 : P₀.real AStar = 1 - cdf (gaussianReal 0 1) (δ / 2) := by
      have hpre : AStar = (fun y : EuclideanSpace ℝ ι ↦ ⟪u, y⟫) ⁻¹' Ioi (δ / 2) := rfl
      have hmap : P₀.map (fun y ↦ ⟪u, y⟫) = gaussianReal 0 1 := by
        simpa [P₀] using map_inner_unit_multivariateGaussian 0 u hu_norm
      rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi, hmap,
        TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (δ / 2)]
      have harg : (0 - δ / 2) / Real.sqrt ((1 : ℝ≥0) : ℝ) = -(δ / 2) := by simp
      rw [harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    have hmap1 : P₁.real AStar = cdf (gaussianReal 0 1) (δ / 2) := by
      have hpre : AStar = (fun y : EuclideanSpace ℝ ι ↦ ⟪u, y⟫) ⁻¹' Ioi (δ / 2) := rfl
      have hin : ⟪u, v⟫ = δ := by
        rw [hv_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
      have hmap : P₁.map (fun y ↦ ⟪u, y⟫) = gaussianReal δ 1 := by
        simpa [hin] using map_inner_unit_multivariateGaussian v u hu_norm
      rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi, hmap,
        TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf δ one_ne_zero (δ / 2)]
      have harg : (δ - δ / 2) / Real.sqrt ((1 : ℝ≥0) : ℝ) = δ / 2 := by
        simp; ring
      rw [harg]
    rw [htv_star, hset_eq, hmap1, hmap0]
    change cdf (gaussianReal 0 1) (δ / 2) - (1 - cdf (gaussianReal 0 1) (δ / 2)) =
      2 * cdf (gaussianReal 0 1) (δ / 2) - 1
    ring

/-- **Exact Total Variation Distance Between Homoscedastic Multivariate Gaussians** (normal CDF
form): for positive definite `S`,
$$\frac{1}{2}\,\mathrm{tvDist}\bigl(\mathcal{N}(m_0, S),\, \mathcal{N}(m_1, S)\bigr)
  = 2\,\Phi\!\left(\frac{\delta(S, m_0, m_1)}{2}\right) - 1.$$ -/
theorem tvDist_multivariateGaussian_eq_cdf_gaussianReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m₀ m₁ : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * tvDist (multivariateGaussian m₀ S) (multivariateGaussian m₁ S) =
      2 * cdf (gaussianReal 0 1) (gaussianMahalanobisDist S m₀ m₁ / 2) - 1 := by
  let Rinv := (CFC.sqrt S)⁻¹
  have hRinv_pos : Rinv.PosDef := posDef_inv_cfcSqrt hS
  let eLin : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLE Rinv hRinv_pos.det_pos.ne'
  let eAff : EuclideanSpace ℝ ι ≃ₜ EuclideanSpace ℝ ι :=
    eLin.toHomeomorph.trans (Homeomorph.addRight (-eLin m₀))
  let T : EuclideanSpace ℝ ι ≃ᵐ EuclideanSpace ℝ ι := eAff.toMeasurableEquiv
  have hT_apply : ∀ x : EuclideanSpace ℝ ι,
      T x = Rinv.toEuclideanLin x + (-Rinv.toEuclideanLin m₀) := fun x ↦ by
    simp [T, eAff, eLin, Matrix.toEuclideanCLE_apply]
  have hcov : Rinv * S * Rinv.transpose = (1 : Matrix ι ι ℝ) := by
    have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
    have hsym : Rinv.transpose = Rinv := (isSymm_inv_cfcSqrt hS).eq
    have hu : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr fun h ↦ by
      have hp := hS.det_pos
      rw [← hsq, Matrix.det_mul, h, mul_zero] at hp
      exact lt_irrefl 0 hp
    calc
      Rinv * S * Rinv.transpose
          = (CFC.sqrt S)⁻¹ * (CFC.sqrt S * CFC.sqrt S) * (CFC.sqrt S)⁻¹ := by
              rw [hsym, hsq]
      _ = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hmap₀ : (multivariateGaussian m₀ S).map T = multivariateGaussian 0 1 := by
    have hfn : (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        fun x ↦ Rinv.toEuclideanLin x + (-Rinv.toEuclideanLin m₀) := funext hT_apply
    rw [hfn, TauCeti.Probability.map_affine_multivariateGaussian m₀ hS.posSemidef Rinv _, hcov,
      add_neg_cancel]
  have hmap₁ : (multivariateGaussian m₁ S).map T =
      multivariateGaussian (Rinv.toEuclideanLin (m₁ - m₀)) 1 := by
    have hfn : (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        fun x ↦ Rinv.toEuclideanLin x + (-Rinv.toEuclideanLin m₀) := funext hT_apply
    rw [hfn, TauCeti.Probability.map_affine_multivariateGaussian m₁ hS.posSemidef Rinv _, hcov,
      map_sub, ← sub_eq_add_neg]
  have htv : tvDist (multivariateGaussian m₀ S) (multivariateGaussian m₁ S) =
      tvDist (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)
        (multivariateGaussian (Rinv.toEuclideanLin (m₁ - m₀)) 1) := by
    rw [← hmap₀, ← hmap₁, T.tvDist_map]
  rw [htv, tvDist_multivariateGaussian_zero_one, ← gaussianMahalanobisDist_eq_norm hS m₀ m₁]

/-- **Exact Total Variation Distance Between Homoscedastic Multivariate Gaussians** ($\chi^2_1$
CDF form): for positive definite `S`,
$$\frac{1}{2}\,\mathrm{tvDist}\bigl(\mathcal{N}(m_0, S),\, \mathcal{N}(m_1, S)\bigr)
  = F_{\chi^2_1}\!\left(\frac{\delta(S, m_0, m_1)^2}{4}\right).$$ -/
theorem tvDist_multivariateGaussian_eq_cdf_chiSquared {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (m₀ m₁ : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * tvDist (multivariateGaussian m₀ S) (multivariateGaussian m₁ S) =
      cdf (TauCeti.Probability.chiSquaredMeasure 1)
        (gaussianMahalanobisDist S m₀ m₁ ^ 2 / 4) := by
  rw [tvDist_multivariateGaussian_eq_cdf_gaussianReal hS m₀ m₁,
    cdf_chiSquaredMeasure_one_eq_cdf_gaussianReal,
    abs_of_nonneg (gaussianMahalanobisDist_nonneg S m₀ m₁)]

end GaussianTV

section KraftMinimax

private lemma testPower_withDensity_ofReal_sub {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {ψ f g : X → ℝ} (hψ : IsRandomizedTest ψ)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ) :
    testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) -
        testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      ∫ x, ψ x * (g x - f x) ∂μ := by
  have hint_g : Integrable (fun x ↦ ψ x * g x) μ := by
    refine Integrable.bdd_mul (c := 1) hg_int hψ.measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg x)]
    exact hψ.le_one x
  have hint_f : Integrable (fun x ↦ ψ x * f x) μ := by
    refine Integrable.bdd_mul (c := 1) hf_int hψ.measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg x)]
    exact hψ.le_one x
  have hpow_g : testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      ∫ x, ψ x * g x ∂μ := by
    rw [testPower_def, integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hg_nonneg x), smul_eq_mul, mul_comm]
  have hpow_f : testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) =
      ∫ x, ψ x * f x ∂μ := by
    rw [testPower_def, integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul, mul_comm]
  rw [hpow_g, hpow_f, ← integral_sub hint_g hint_f]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

private lemma testPower_sub_le_half_tvDist {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {ψ f g : X → ℝ} (hψ : IsRandomizedTest ψ)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f μ)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : Integrable g μ)
    (heq : ∫ x, f x ∂μ = ∫ x, g x ∂μ) :
    testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) -
        testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ≤
      (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  have habs := (tvDist_withDensity_ofReal_eq μ hf_meas hf_nonneg hf_int
    hg_meas hg_nonneg hg_int heq).2
  rw [testPower_withDensity_ofReal_sub μ hψ hf_meas hf_nonneg hf_int hg_meas hg_nonneg hg_int, habs]
  have hint1 : Integrable (fun x ↦ (ψ x - 1 / 2) * (g x - f x)) μ := by
    refine Integrable.bdd_mul (c := 1 / 2) (hg_int.sub hf_int)
      (hψ.measurable.sub measurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_sub_le_iff]
    constructor <;> linarith [hψ.nonneg x, hψ.le_one x]
  have hint2 : Integrable (fun x ↦ (1 / 2 : ℝ) * |g x - f x|) μ :=
    (hg_int.sub hf_int).abs.const_mul (1 / 2)
  have hshift : ∫ x, ψ x * (g x - f x) ∂μ = ∫ x, (ψ x - 1 / 2) * (g x - f x) ∂μ := by
    have hzero : ∫ x, (1 / 2 : ℝ) * (g x - f x) ∂μ = 0 := by
      rw [integral_const_mul, integral_sub hg_int hf_int, heq, sub_self, mul_zero]
    have hint_sub : Integrable (fun x ↦ (1 / 2 : ℝ) * (g x - f x)) μ :=
      (hg_int.sub hf_int).const_mul (1 / 2)
    have hsplit : (fun x ↦ ψ x * (g x - f x)) =
        fun x ↦ (ψ x - 1 / 2) * (g x - f x) + (1 / 2 : ℝ) * (g x - f x) := by
      funext x; ring
    rw [hsplit, integral_add hint1 hint_sub, hzero, add_zero]
  rw [hshift, ← integral_const_mul]
  refine integral_mono hint1 hint2 fun x ↦ ?_
  have habs_le : |ψ x - 1 / 2| ≤ 1 / 2 := abs_sub_le_iff.mpr ⟨by linarith [hψ.le_one x],
    by linarith [hψ.nonneg x]⟩
  calc
    (ψ x - 1 / 2) * (g x - f x) ≤ |(ψ x - 1 / 2) * (g x - f x)| := le_abs_self _
    _ = |ψ x - 1 / 2| * |g x - f x| := abs_mul _ _
    _ ≤ (1 / 2 : ℝ) * |g x - f x| :=
      mul_le_mul_of_nonneg_right habs_le (abs_nonneg _)

/-- **Kraft's Convex-Hull Total-Variation Minimax Theorem** (finite reference measure):
for any two nonempty convex sets `C₀, C₁` of probability densities with respect to a finite measure
`μ`, there exists a randomized test `ψ : X → [0, 1]` achieving worst-case power--size gap
`testPower ψ (P₀ g) - testPower ψ (P₀ f) ≥ q` for all `f ∈ C₀` and `g ∈ C₁` if and only if
`q ≤ sInf {(1 / 2 : ℝ) * tvDist (P₀ f) (P₀ g) | (f ∈ C₀) (g ∈ C₁)}`. -/
theorem kraft_minimax_tvDist_of_isFiniteMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (C₀ C₁ : Set (X → ℝ))
    (hC₀_ne : C₀.Nonempty) (hC₀_conv : Convex ℝ C₀)
    (hC₀_dens : ∀ f ∈ C₀, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1)
    (hC₁_ne : C₁.Nonempty) (hC₁_conv : Convex ℝ C₁)
    (hC₁_dens : ∀ g ∈ C₁, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g μ ∧ ∫ x, g x ∂μ = 1)
    (q : ℝ) :
    (∃ ψ : X → ℝ, IsRandomizedTest ψ ∧
      ∀ f ∈ C₀, ∀ g ∈ C₁,
        testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) -
          testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ≥ q) ↔
      q ≤ sInf {r : ℝ | ∃ f ∈ C₀, ∃ g ∈ C₁,
        r = (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
          (μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))} := by
  let tvSet : Set ℝ := {r : ℝ | ∃ f ∈ C₀, ∃ g ∈ C₁,
    r = (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
      (μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))}
  have htvSet_bdd : BddBelow tvSet :=
    ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact mul_nonneg (by positivity) tvDist_nonneg⟩
  constructor
  · rintro ⟨ψ, hψ, hgap⟩
    obtain ⟨f₀, hf₀⟩ := hC₀_ne
    obtain ⟨g₀, hg₀⟩ := hC₁_ne
    have htv_ne : tvSet.Nonempty := ⟨_, ⟨f₀, hf₀, g₀, hg₀, rfl⟩⟩
    refine le_csInf htv_ne ?_
    rintro r ⟨f, hf, g, hg, rfl⟩
    obtain ⟨hf_m, hf_nn, hf_int, hf_one⟩ := hC₀_dens f hf
    obtain ⟨hg_m, hg_nn, hg_int, hg_one⟩ := hC₁_dens g hg
    exact (hgap f hf g hg).trans (testPower_sub_le_half_tvDist μ hψ hf_m hf_nn hf_int
      hg_m hg_nn hg_int (hf_one.trans hg_one.symm))
  · intro hq
    by_cases hq_nonpos : q ≤ 0
    · refine ⟨0, isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, fun f _ g _ ↦ ?_⟩
      simp only [testPower_zero_left, sub_self]
      exact hq_nonpos
    · have hq_pos : 0 < q := lt_of_not_ge hq_nonpos
      let L₀ : Set (Lp ℝ 1 μ) := {h | ∃ (f : X → ℝ) (hf : f ∈ C₀),
        h = (memLp_one_iff_integrable.mpr (hC₀_dens f hf).2.2.1).toLp f}
      let L₁ : Set (Lp ℝ 1 μ) := {h | ∃ (g : X → ℝ) (hg : g ∈ C₁),
        h = (memLp_one_iff_integrable.mpr (hC₁_dens g hg).2.2.1).toLp g}
      have hL₀_conv : Convex ℝ L₀ := by
        rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b ha hb hab
        have hf_comb : a • f₁ + b • f₂ ∈ C₀ := hC₀_conv hf₁ hf₂ ha hb hab
        have hf₁_mem : MemLp f₁ 1 μ := memLp_one_iff_integrable.mpr (hC₀_dens f₁ hf₁).2.2.1
        have hf₂_mem : MemLp f₂ 1 μ := memLp_one_iff_integrable.mpr (hC₀_dens f₂ hf₂).2.2.1
        have hfc_mem : MemLp (a • f₁ + b • f₂) 1 μ :=
          memLp_one_iff_integrable.mpr (hC₀_dens _ hf_comb).2.2.1
        refine ⟨a • f₁ + b • f₂, hf_comb, ?_⟩
        ext1
        filter_upwards [hfc_mem.coeFn_toLp, hf₁_mem.coeFn_toLp, hf₂_mem.coeFn_toLp,
          Lp.coeFn_add (a • hf₁_mem.toLp f₁) (b • hf₂_mem.toLp f₂),
          Lp.coeFn_smul a (hf₁_mem.toLp f₁),
          Lp.coeFn_smul b (hf₂_mem.toLp f₂)] with x hx h1 h2 hadd hs1 hs2
        simp only [Pi.add_apply, Pi.smul_apply] at hx h1 h2 hadd hs1 hs2 ⊢
        rw [hx, hadd, hs1, hs2, h1, h2]
      have hL₁_conv : Convex ℝ L₁ := by
        rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ a b ha hb hab
        have hg_comb : a • g₁ + b • g₂ ∈ C₁ := hC₁_conv hg₁ hg₂ ha hb hab
        have hg₁_mem : MemLp g₁ 1 μ := memLp_one_iff_integrable.mpr (hC₁_dens g₁ hg₁).2.2.1
        have hg₂_mem : MemLp g₂ 1 μ := memLp_one_iff_integrable.mpr (hC₁_dens g₂ hg₂).2.2.1
        have hgc_mem : MemLp (a • g₁ + b • g₂) 1 μ :=
          memLp_one_iff_integrable.mpr (hC₁_dens _ hg_comb).2.2.1
        refine ⟨a • g₁ + b • g₂, hg_comb, ?_⟩
        ext1
        filter_upwards [hgc_mem.coeFn_toLp, hg₁_mem.coeFn_toLp, hg₂_mem.coeFn_toLp,
          Lp.coeFn_add (a • hg₁_mem.toLp g₁) (b • hg₂_mem.toLp g₂),
          Lp.coeFn_smul a (hg₁_mem.toLp g₁),
          Lp.coeFn_smul b (hg₂_mem.toLp g₂)] with x hx h1 h2 hadd hs1 hs2
        simp only [Pi.add_apply, Pi.smul_apply] at hx h1 h2 hadd hs1 hs2 ⊢
        rw [hx, hadd, hs1, hs2, h1, h2]
      let K : Set (Lp ℝ 1 μ) := L₁ - L₀
      have hK_conv : Convex ℝ K := hL₁_conv.sub hL₀_conv
      let B : Set (Lp ℝ 1 μ) := Metric.ball (0 : Lp ℝ 1 μ) (2 * q)
      have hB_open : IsOpen B := Metric.isOpen_ball
      have hB_conv : Convex ℝ B := convex_ball 0 (2 * q)
      have hdisj : Disjoint B K := by
        rw [Set.disjoint_iff]
        rintro h ⟨hB, gLp, ⟨g, hg, rfl⟩, fLp, ⟨f, hf, rfl⟩, rfl⟩
        obtain ⟨hf_m, hf_nn, hf_int, hf_one⟩ := hC₀_dens f hf
        obtain ⟨hg_m, hg_nn, hg_int, hg_one⟩ := hC₁_dens g hg
        have hf_mem : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf_int
        have hg_mem : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg_int
        have hnorm_eq : ‖hg_mem.toLp g - hf_mem.toLp f‖ = ∫ x, |g x - f x| ∂μ := by
          rw [Lp.norm_def,
            eLpNorm_congr_ae (Lp.coeFn_sub (hg_mem.toLp g) (hf_mem.toLp f)),
            eLpNorm_congr_ae (hg_mem.coeFn_toLp.sub hf_mem.coeFn_toLp),
            eLpNorm_one_eq_lintegral_eNorm (hg_int.sub hf_int).aestronglyMeasurable]
          simp only [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
          have fun_int : Integrable (fun x ↦ g x - f x) μ := hg_int.sub hf_int
          rw [← ofReal_integral_eq_lintegral_ofReal fun_int.abs (ae_of_all _ fun x ↦ abs_nonneg _)]
          exact ENNReal.toReal_ofReal (integral_nonneg fun x ↦ abs_nonneg _)
        have htv_eq := (tvDist_withDensity_ofReal_eq μ hf_m hf_nn hf_int
          hg_m hg_nn hg_int (hf_one.trans hg_one.symm)).2
        have hmem_tv : (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
            (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) ∈ tvSet := ⟨f, hf, g, hg, rfl⟩
        have hle_tv : q ≤ (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
            (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) :=
          hq.trans (csInf_le htvSet_bdd hmem_tv)
        have hB' : ‖hg_mem.toLp g - hf_mem.toLp f‖ < 2 * q := by
          simpa [B, Metric.mem_ball, dist_zero_right] using hB
        linarith
      obtain ⟨Λ, u, hΛ_ball, hΛ_K⟩ := geometric_hahn_banach_open hB_conv hB_open hK_conv hdisj
      have hu_pos : 0 < u := by
        have h0 : (0 : Lp ℝ 1 μ) ∈ B := Metric.mem_ball_self (by positivity)
        simpa using hΛ_ball 0 h0
      have hΛ_norm : ‖Λ‖ ≤ u / (2 * q) := by
        refine ContinuousLinearMap.opNorm_le_bound Λ (by positivity) fun a ↦ ?_
        by_cases ha : a = 0
        · simp [ha]
        · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
          by_contra hlt
          push Not at hlt
          rw [Real.norm_eq_abs] at hlt
          have hΛ_pos : 0 < |Λ a| := lt_of_le_of_lt (by positivity) hlt
          have hlow_lt : u * ‖a‖ / |Λ a| < 2 * q := by
            rw [div_lt_iff₀ hΛ_pos]
            calc
              u * ‖a‖ = (u / (2 * q) * ‖a‖) * (2 * q) := by field_simp [hq_pos.ne']
              _ < |Λ a| * (2 * q) := mul_lt_mul_of_pos_right hlt (by positivity)
              _ = 2 * q * |Λ a| := mul_comm _ _
          obtain ⟨r, hr_gt, hr_lt⟩ := exists_between (max_lt (by positivity) hlow_lt)
          have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr_gt
          have hlow_r : u * ‖a‖ / |Λ a| < r := lt_of_le_of_lt (le_max_right _ _) hr_gt
          have hsign : ∀ ε : ℝ, |ε| = 1 → (ε * (r / ‖a‖)) • a ∈ B := fun ε hε ↦ by
            rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul, hε,
              one_mul, abs_of_pos (by positivity), div_mul_cancel₀ _ ha_pos.ne']
            exact hr_lt
          have hpos_smul := hΛ_ball _ (hsign 1 (by simp))
          have hneg_smul := hΛ_ball _ (hsign (-1) (by simp))
          simp only [map_smul, smul_eq_mul, one_mul, neg_one_mul] at hpos_smul hneg_smul
          have habs_mul : |(r / ‖a‖) * Λ a| < u := abs_lt.mpr ⟨by linarith, by linarith⟩
          rw [abs_mul, abs_of_pos (by positivity)] at habs_mul
          have hru : r * |Λ a| < u * ‖a‖ := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ ha_pos] at habs_mul
            exact habs_mul
          have hur : u * ‖a‖ < r * |Λ a| := (div_lt_iff₀ hΛ_pos).1 hlow_r
          linarith
      let φInf : Lp ℝ ∞ μ := (MeasureTheory.Lp.dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top).symm Λ
      have hφInf_norm : ‖φInf‖ ≤ u / (2 * q) := by
        simpa [φInf] using hΛ_norm
      have hφ_ae : ∀ᵐ x ∂μ, |φInf x| ≤ u / (2 * q) := by
        filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp φInf)] with x hx
        rw [lpNorm, ← Lp.norm_def, Real.norm_eq_abs] at hx
        exact hx.trans hφInf_norm
      let φMeas : X → ℝ := (Lp.aestronglyMeasurable φInf).aemeasurable.mk φInf
      have hφ_meas : Measurable φMeas := (Lp.aestronglyMeasurable φInf).aemeasurable.measurable_mk
      have hφ_eq_mk : (φInf : X → ℝ) =ᵐ[μ] φMeas :=
        (Lp.aestronglyMeasurable φInf).aemeasurable.ae_eq_mk
      let ψ : X → ℝ := fun x ↦ max 0 (min 1 ((q / u) * φMeas x + 1 / 2))
      have hψ_rand : IsRandomizedTest ψ := by
        rw [isRandomizedTest_iff]
        refine ⟨Measurable.max measurable_const
          (Measurable.min measurable_const ((measurable_const.mul hφ_meas).add measurable_const)),
          fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
      refine ⟨ψ, hψ_rand, fun f hf g hg ↦ ?_⟩
      obtain ⟨hf_m, hf_nn, hf_int, hf_one⟩ := hC₀_dens f hf
      obtain ⟨hg_m, hg_nn, hg_int, hg_one⟩ := hC₁_dens g hg
      have hf_mem : MemLp f 1 μ := memLp_one_iff_integrable.mpr hf_int
      have hg_mem : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg_int
      rw [testPower_withDensity_ofReal_sub μ hψ_rand hf_m hf_nn hf_int hg_m hg_nn hg_int]
      have hψ_ae : ∀ᵐ x ∂μ, ψ x = (q / u) * φInf x + 1 / 2 := by
        filter_upwards [hφ_ae, hφ_eq_mk] with x hx hmk
        dsimp only [ψ]
        rw [← hmk]
        have hlo : 0 ≤ (q / u) * φInf x + 1 / 2 := by
          have h1 : -(u / (2 * q)) ≤ φInf x := (abs_le.mp hx).1
          have h2 : -(1 / 2 : ℝ) ≤ (q / u) * φInf x := by
            calc
              -(1 / 2 : ℝ) = (q / u) * (-(u / (2 * q))) := by
                field_simp [hq_pos.ne', hu_pos.ne']
              _ ≤ (q / u) * φInf x := mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
        have hhi : (q / u) * φInf x + 1 / 2 ≤ 1 := by
          have h1 : φInf x ≤ u / (2 * q) := (abs_le.mp hx).2
          have h2 : (q / u) * φInf x ≤ 1 / 2 := by
            calc
              (q / u) * φInf x ≤ (q / u) * (u / (2 * q)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = 1 / 2 := by field_simp [hq_pos.ne', hu_pos.ne']
          linarith
        simp only [min_eq_right hhi, max_eq_right hlo]
      have hint_lhs : Integrable (fun x ↦ ψ x * (g x - f x)) μ := by
        refine Integrable.bdd_mul (c := 1) (hg_int.sub hf_int)
          hψ_rand.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hψ_rand.nonneg x)]
        exact hψ_rand.le_one x
      have hcongr : ∫ x, ψ x * (g x - f x) ∂μ =
          ∫ x, ((q / u) * φInf x + 1 / 2) * (g x - f x) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_ae] with x hx
        rw [hx]
      have hmem_K : hg_mem.toLp g - hf_mem.toLp f ∈ K :=
        ⟨hg_mem.toLp g, ⟨g, hg, rfl⟩, hf_mem.toLp f, ⟨f, hf, rfl⟩, rfl⟩
      have hΛ_ge : u ≤ Λ (hg_mem.toLp g - hf_mem.toLp f) := hΛ_K _ hmem_K
      have hdual_eq : ∫ x, φInf x * (g x - f x) ∂μ = Λ (hg_mem.toLp g - hf_mem.toLp f) := by
        rw [← MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := ∞) ENNReal.one_ne_top Λ
          (hg_mem.toLp g - hf_mem.toLp f)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hg_mem.toLp g) (hf_mem.toLp f),
          hg_mem.coeFn_toLp, hf_mem.coeFn_toLp] with x hsub hg_c hf_c
        simp only [Pi.sub_apply] at hsub
        rw [hsub, hg_c, hf_c]
      have hint_prod : Integrable (fun x ↦ (q / u) * (φInf x * (g x - f x))) μ := by
        have h := ((Lp.memLp φInf).integrable_mul
          (memLp_one_iff_integrable.mpr (hg_int.sub hf_int))).const_mul (q / u)
        simpa [mul_assoc] using h
      have hint_half : Integrable (fun x ↦ (1 / 2 : ℝ) * (g x - f x)) μ :=
        (hg_int.sub hf_int).const_mul (1 / 2)
      have hsplit : (fun x ↦ ((q / u) * φInf x + 1 / 2) * (g x - f x)) =
          fun x ↦ (q / u) * (φInf x * (g x - f x)) + (1 / 2 : ℝ) * (g x - f x) := by
        funext x; ring
      rw [hcongr, hsplit, integral_add hint_prod hint_half, integral_const_mul, hdual_eq,
        integral_const_mul, integral_sub hg_int hf_int, hg_one, hf_one, sub_self, mul_zero,
        add_zero]
      calc
        q = (q / u) * u := by field_simp [hu_pos.ne']
        _ ≤ (q / u) * Λ (hg_mem.toLp g - hf_mem.toLp f) :=
          mul_le_mul_of_nonneg_left hΛ_ge (by positivity)

/-- **Kraft's Convex-Hull Total-Variation Minimax Theorem** ($\sigma$-finite reference measure):
for any two nonempty convex sets `C₀, C₁` of probability densities with respect to a $\sigma$-finite
measure `μ` (such as Lebesgue measure on $\mathbb{R}^{2k}$), there exists a randomized test
`ψ : X → [0, 1]` achieving worst-case power--size gap
`testPower ψ (P₀ g) - testPower ψ (P₀ f) ≥ q` for all `f ∈ C₀` and `g ∈ C₁` if and only if
`q ≤ sInf {(1 / 2 : ℝ) * tvDist (P₀ f) (P₀ g) | (f ∈ C₀) (g ∈ C₁)}`. -/
theorem kraft_minimax_tvDist {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (C₀ C₁ : Set (X → ℝ))
    (hC₀_ne : C₀.Nonempty) (hC₀_conv : Convex ℝ C₀)
    (hC₀_dens : ∀ f ∈ C₀, Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1)
    (hC₁_ne : C₁.Nonempty) (hC₁_conv : Convex ℝ C₁)
    (hC₁_dens : ∀ g ∈ C₁, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g μ ∧ ∫ x, g x ∂μ = 1)
    (q : ℝ) :
    (∃ ψ : X → ℝ, IsRandomizedTest ψ ∧
      ∀ f ∈ C₀, ∀ g ∈ C₁,
        testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) -
          testPower ψ (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) ≥ q) ↔
      q ≤ sInf {r : ℝ | ∃ f ∈ C₀, ∃ g ∈ C₁,
        r = (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
          (μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))} := by
  let s : ℕ → Set X := disjointed (spanningSets μ)
  have hs_disj : Pairwise (Function.onFun Disjoint s) := disjoint_disjointed _
  have hs_meas : ∀ n, MeasurableSet (s n) :=
    MeasurableSet.disjointed (measurableSet_spanningSets μ)
  have hs_fin : ∀ n, μ (s n) < ⊤ := fun n ↦
    (measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)
  let c : ℕ → ℝ := fun n ↦ ((2 : ℝ) ^ (n + 1) * (1 + μ.real (s n)))⁻¹
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by positivity
  let w : X → ℝ := fun x ↦ c (spanningSetsIndex μ x)
  have hw_meas : Measurable w :=
    (measurable_from_nat (f := c)).comp (measurableSet_spanningSetsIndex μ)
  have hw_pos : ∀ x, 0 < w x := fun x ↦ hc_pos _
  have hw_lt : ∫⁻ x, ENNReal.ofReal (w x) ∂μ < ⊤ := by
    have hunion : (⋃ n, s n) = univ := by
      rw [iUnion_disjointed, iUnion_spanningSets]
    rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hs_meas hs_disj]
    have hterm : ∀ n, ∫⁻ x in s n, ENNReal.ofReal (w x) ∂μ ≤ (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
      intro n
      have hcongr : ∫⁻ x in s n, ENNReal.ofReal (w x) ∂μ =
          ∫⁻ _ in s n, ENNReal.ofReal (c n) ∂μ := by
        refine setLIntegral_congr_fun (hs_meas n) fun x hx ↦ ?_
        have hidx : spanningSetsIndex μ x = n := (spanningSetsIndex_eq_iff μ).2 hx
        simp [w, hidx]
      rw [hcongr, setLIntegral_const]
      have hle_den : μ (s n) ≤ ENNReal.ofReal (1 + μ.real (s n)) := by
        have hμ_eq : μ (s n) = ENNReal.ofReal (μ.real (s n)) :=
          (ENNReal.ofReal_toReal (hs_fin n).ne).symm
        rw [hμ_eq]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      calc
        ENNReal.ofReal (c n) * μ (s n)
            ≤ ENNReal.ofReal (c n) * ENNReal.ofReal (1 + μ.real (s n)) :=
              mul_le_mul_of_nonneg_left hle_den (by positivity)
        _ = ENNReal.ofReal (c n * (1 + μ.real (s n))) := by
              rw [← ENNReal.ofReal_mul (hc_pos n).le]
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
              congr 1
              dsimp [c]
              have hne : 1 + μ.real (s n) ≠ 0 := by
                linarith [measureReal_nonneg (μ := μ) (s := s n)]
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one, ← inv_pow, one_div]
        _ = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos zero_lt_two,
                ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    have hsum_le : (∑' n, ∫⁻ x in s n, ENNReal.ofReal (w x) ∂μ) ≤
        ∑' n, (1 / 2 : ℝ≥0∞) ^ (n + 1) :=
      tsum_le_tsum hterm
    have hsum_lt : (∑' n, (1 / 2 : ℝ≥0∞) ^ (n + 1)) < ∞ := by
      rw [ENNReal.tsum_geometric_add_one (1 / 2 : ℝ≥0∞)]
      exact ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.mpr (by norm_num))
    exact hsum_le.trans_lt hsum_lt
  let wNN : X → ℝ≥0 := fun x ↦ ⟨w x, (hw_pos x).le⟩
  have hwNN_meas : Measurable wNN := hw_meas.nnreal_mk
  let ν : Measure X := μ.withDensity (fun x ↦ (wNN x : ℝ≥0∞))
  have hν_eq : ν = μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) :=
    withDensity_congr_ae (ae_of_all _ fun x ↦ (ENNReal.ofReal_eq_coe_nnreal (hw_pos x).le).symm)
  have hfin_ν : IsFiniteMeasure ν := hν_eq ▸ isFiniteMeasure_withDensity hw_lt.ne
  have hwith_eq : ∀ {h : X → ℝ}, Measurable h → (∀ x, 0 ≤ h x) →
      ν.withDensity (fun x ↦ ENNReal.ofReal (h x / w x)) =
        μ.withDensity (fun x ↦ ENNReal.ofReal (h x)) := by
    intro h hh_m hh_nn
    have hdiv_meas : Measurable (fun x ↦ h x / w x) := hh_m.div hw_meas
    rw [hν_eq, ← withDensity_mul μ hw_meas.ennreal_ofReal hdiv_meas.ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (hw_pos x).le, mul_div_cancel₀ _ (hw_pos x).ne']
  let C₀' : Set (X → ℝ) := {f' | ∃ f ∈ C₀, f' = fun x ↦ f x / w x}
  let C₁' : Set (X → ℝ) := {g' | ∃ g ∈ C₁, g' = fun x ↦ g x / w x}
  have hC₀'_ne : C₀'.Nonempty := by
    obtain ⟨f, hf⟩ := hC₀_ne
    exact ⟨fun x ↦ f x / w x, f, hf, rfl⟩
  have hC₁'_ne : C₁'.Nonempty := by
    obtain ⟨g, hg⟩ := hC₁_ne
    exact ⟨fun x ↦ g x / w x, g, hg, rfl⟩
  have hC₀'_conv : Convex ℝ C₀' := by
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b ha hb hab
    refine ⟨a • f₁ + b • f₂, hC₀_conv hf₁ hf₂ ha hb hab, ?_⟩
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hC₁'_conv : Convex ℝ C₁' := by
    rintro _ ⟨g₁, hg₁, rfl⟩ _ ⟨g₂, hg₂, rfl⟩ a b ha hb hab
    refine ⟨a • g₁ + b • g₂, hC₁_conv hg₁ hg₂ ha hb hab, ?_⟩
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hscale_dens : ∀ {h : X → ℝ},
      (Measurable h ∧ (∀ x, 0 ≤ h x) ∧ Integrable h μ ∧ ∫ x, h x ∂μ = 1) →
      Measurable (fun x ↦ h x / w x) ∧ (∀ x, 0 ≤ h x / w x) ∧
        Integrable (fun x ↦ h x / w x) ν ∧ ∫ x, h x / w x ∂ν = 1 := by
    rintro h ⟨hh_m, hh_nn, hh_int, hh_one⟩
    have hh'_m : Measurable (fun x ↦ h x / w x) := hh_m.div hw_meas
    have hsmul_eq : (fun x ↦ wNN x • (h x / w x)) = h := by
      funext x
      simp only [wNN]
      exact mul_div_cancel₀ _ (hw_pos x).ne'
    refine ⟨hh'_m, fun x ↦ div_nonneg (hh_nn x) (hw_pos x).le, ?_, ?_⟩
    · rw [integrable_withDensity_iff_integrable_smul hwNN_meas]
      simpa only [hsmul_eq] using hh_int
    · rw [integral_withDensity_eq_integral_smul hwNN_meas]
      simpa only [hsmul_eq] using hh_one
  have hC₀'_dens : ∀ f' ∈ C₀',
      Measurable f' ∧ (∀ x, 0 ≤ f' x) ∧ Integrable f' ν ∧ ∫ x, f' x ∂ν = 1 :=
    by rintro f' ⟨f, hf, rfl⟩; exact hscale_dens (hC₀_dens f hf)
  have hC₁'_dens : ∀ g' ∈ C₁',
      Measurable g' ∧ (∀ x, 0 ≤ g' x) ∧ Integrable g' ν ∧ ∫ x, g' x ∂ν = 1 :=
    by rintro g' ⟨g, hg, rfl⟩; exact hscale_dens (hC₁_dens g hg)
  have hiff := kraft_minimax_tvDist_of_isFiniteMeasure ν C₀' C₁'
    hC₀'_ne hC₀'_conv hC₀'_dens hC₁'_ne hC₁'_conv hC₁'_dens q
  have hset_eq : {r : ℝ | ∃ f' ∈ C₀', ∃ g' ∈ C₁',
      r = (1 / 2 : ℝ) * tvDist (ν.withDensity (fun x ↦ ENNReal.ofReal (f' x)))
        (ν.withDensity (fun x ↦ ENNReal.ofReal (g' x)))} =
      {r : ℝ | ∃ f ∈ C₀, ∃ g ∈ C₁,
        r = (1 / 2 : ℝ) * tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
          (μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))} := by
    ext r
    constructor
    · rintro ⟨f', ⟨f, hf, rfl⟩, g', ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨f, hf, g, hg, ?_⟩
      rw [hwith_eq (hC₀_dens f hf).1 (hC₀_dens f hf).2.1,
        hwith_eq (hC₁_dens g hg).1 (hC₁_dens g hg).2.1]
    · rintro ⟨f, hf, g, hg, rfl⟩
      refine ⟨fun x ↦ f x / w x, ⟨f, hf, rfl⟩, fun x ↦ g x / w x, ⟨g, hg, rfl⟩, ?_⟩
      rw [hwith_eq (hC₀_dens f hf).1 (hC₀_dens f hf).2.1,
        hwith_eq (hC₁_dens g hg).1 (hC₁_dens g hg).2.1]
  rw [hset_eq] at hiff
  refine Iff.trans ?_ hiff
  constructor
  · rintro ⟨ψ, hψ, hgap⟩
    refine ⟨ψ, hψ, ?_⟩
    rintro f' ⟨f, hf, rfl⟩ g' ⟨g, hg, rfl⟩
    rw [hwith_eq (hC₀_dens f hf).1 (hC₀_dens f hf).2.1,
      hwith_eq (hC₁_dens g hg).1 (hC₁_dens g hg).2.1]
    exact hgap f hf g hg
  · rintro ⟨ψ, hψ, hgap⟩
    refine ⟨ψ, hψ, fun f hf g hg ↦ ?_⟩
    have h1 := hgap (fun x ↦ f x / w x) ⟨f, hf, rfl⟩ (fun x ↦ g x / w x) ⟨g, hg, rfl⟩
    rwa [hwith_eq (hC₀_dens f hf).1 (hC₀_dens f hf).2.1,
      hwith_eq (hC₁_dens g hg).1 (hC₁_dens g hg).2.1] at h1

end KraftMinimax

end ProbabilityTheory
