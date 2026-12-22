module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Poincare
import TauCeti.Probability.Moments.Variance

/-!
# Gaussian Subspace Conditional Expectation and Marginalized Poincaré Inequalities

Unrestricted $C^1$ Gaussian Poincaré inequalities on Euclidean spaces, covariance-orthogonal
projectors for multivariate Gaussian laws, subspace resampling conditional expectations, $L^2$
best-ridge optimality, conditional-Jensen directional variance bounds, and the subspace-marginalized
$C^1$ Gaussian Poincaré inequality for vector-valued observables.

## Main declarations

- Unrestricted $C^1$ standard Gaussian Poincaré inequalities:
  `ActiveSubspace.variance_le_integral_norm_fderiv_sq_stdGaussian`,
  `ActiveSubspace.integral_norm_sub_mean_sq_le_stdGaussian`.
- Covariance-orthogonal projectors: `ActiveSubspace.IsCovOrthogonalProj`,
  `ActiveSubspace.isCovOrthogonalProj_def`, `ActiveSubspace.isCovOrthogonalProj_iff`,
  `ActiveSubspace.isCovOrthogonalProj_zero`, `ActiveSubspace.isCovOrthogonalProj_one`,
  `ActiveSubspace.IsCovOrthogonalProj.mul_self`, `ActiveSubspace.IsCovOrthogonalProj.mul_cov`,
  `ActiveSubspace.IsCovOrthogonalProj.one_sub`,
  `ActiveSubspace.IsCovOrthogonalProj.mul_cov_mul_one_sub_transpose_eq_zero`.
- Gaussian subspace conditional expectation and resampling properties:
  `ActiveSubspace.gaussianSubspaceCondExp`, `ActiveSubspace.gaussianSubspaceCondExp_def`,
  `ActiveSubspace.gaussianSubspaceCondExp_zero`, `ActiveSubspace.gaussianSubspaceCondExp_const`,
  `ActiveSubspace.gaussianSubspaceCondExp_smul`, `ActiveSubspace.gaussianSubspaceCondExp_neg`,
  `ActiveSubspace.gaussianSubspaceCondExp_add`, `ActiveSubspace.gaussianSubspaceCondExp_sub`,
  `ActiveSubspace.gaussianSubspaceCondExp_toEuclideanLin`,
  `ActiveSubspace.gaussianSubspaceCondExp_eq_comp_toEuclideanLin`,
  `ActiveSubspace.gaussianSubspaceCondExp_comp_toEuclideanLin`,
  `ActiveSubspace.indepFun_covOrthogonalProj_multivariateGaussian`,
  `ActiveSubspace.measurePreserving_resample_multivariateGaussian`,
  `ActiveSubspace.gaussianSubspaceCondExp_ae_eq_condExp`,
  `ActiveSubspace.memLp_two_gaussianSubspaceCondExp`,
  `ActiveSubspace.integral_inner_sub_gaussianSubspaceCondExp_eq_zero`,
  `ActiveSubspace.le_error_of_ridge_multivariateGaussian`,
  `ActiveSubspace.integral_inner_gaussianSubspaceCondExp_sq_le`.
- Subspace-marginalized $C^1$ Gaussian Poincaré inequality and non-vacuity benchmarks:
  `ActiveSubspace.integral_norm_sub_gaussianSubspaceCondExp_sq_le`,
  `ActiveSubspace.exists_oblique_isCovOrthogonalProj_fin_two`,
  `ActiveSubspace.exists_not_isCovOrthogonalProj_diagonal_fin_two`.

## References

* Thomas O'Leary-Roseberry, Umberto Villa, Peng Chen, Omar Ghattas, *Derivative-Informed
  Projected Neural Networks for High-Dimensional Parametric Maps Governed by PDEs*,
  arXiv:2011.15110 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace ActiveSubspace

/-! ### 1. Unrestricted $C^1$ Gaussian Poincaré Inequalities on `stdGaussian` -/

private lemma norm_euclideanSpace_single_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [← EuclideanSpace.basisFun_apply]; exact (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i

private lemma sum_apply_single_sq_eq_norm_sq {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    ∑ i : Fin d, (L (EuclideanSpace.single i 1)) ^ 2 = ‖L‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm L
  have hv_norm : ‖v‖ = ‖L‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.norm_map L
  have hv_coord (i : Fin d) : L (EuclideanSpace.single i 1) = v.ofLp i := by
    have h1 : L (EuclideanSpace.single i 1) = ⟪v, EuclideanSpace.single i 1⟫ := by simp [v]
    rw [h1, real_inner_comm, EuclideanSpace.inner_single_left]; simp
  simp_rw [hv_coord]; rw [← EuclideanSpace.real_norm_sq_eq, hv_norm]

private lemma variance_le_integral_norm_fderiv_sq_stdGaussian_of_hasCompactSupport {d : ℕ}
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) :
    variance h (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let γ_pi : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  have hT_coe : (T : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 := rfl
  let h_pi : (Fin d → ℝ) → ℝ := fun x ↦ h (T x)
  have hh_pi : ContDiff ℝ 1 h_pi := hh.comp T.contDiff
  obtain ⟨A, hA⟩ := hh.continuous.bounded_above_of_compact_support hhc
  obtain ⟨B, hB⟩ :=
    (hh.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hhc.fderiv ℝ)
  have hfderiv_pi (x : Fin d → ℝ) (i : Fin d) :
      fderiv ℝ h_pi x (Pi.single i 1) =
        fderiv ℝ h (WithLp.toLp 2 x) (EuclideanSpace.single i 1) := by
    have hd : HasFDerivAt h_pi ((fderiv ℝ h (T x)).comp T) x :=
      (hh.differentiable one_ne_zero (T x)).hasFDerivAt.comp x T.hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, hT_coe]; rfl
  have hBx (x : Fin d → ℝ) (i : Fin d) : |fderiv ℝ h_pi x (Pi.single i 1)| ≤ B := by
    rw [hfderiv_pi, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by rw [norm_euclideanSpace_single_one, mul_one]; exact hB (WithLp.toLp 2 x))
  have hfb : ∃ A', ∀ x, |h_pi x| ≤ A' :=
    ⟨A, fun x ↦ by simpa [h_pi, Real.norm_eq_abs] using hA (T x)⟩
  have hpoinc := TauCeti.Probability.variance_le_sum_integral_fderiv_sq_pi hh_pi hfb ⟨B, hBx⟩
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by
    fun_prop
  have hvar_eq : variance h (stdGaussian (EuclideanSpace ℝ (Fin d))) = variance h_pi γ_pi := by
    rw [← map_pi_eq_stdGaussian, variance_map hh.continuous.aemeasurable htoLp_meas.aemeasurable]
    rfl
  have hint_coord (i : Fin d) :
      Integrable (fun x : Fin d → ℝ ↦ fderiv ℝ h_pi x (Pi.single i 1) ^ 2) γ_pi := by
    have hcont : Continuous (fun x : Fin d → ℝ ↦ fderiv ℝ h_pi x (Pi.single i 1) ^ 2) :=
      ((hh_pi.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    refine Integrable.of_bound hcont.aestronglyMeasurable (B ^ 2) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBx x i) 2
  have hrhs_eq : ∑ i : Fin d, ∫ x, fderiv ℝ h_pi x (Pi.single i 1) ^ 2 ∂γ_pi =
      ∫ y, ‖fderiv ℝ h y‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_coord i)]
    simp_rw [show ∀ x : Fin d → ℝ, (∑ i : Fin d, fderiv ℝ h_pi x (Pi.single i 1) ^ 2) =
      ‖fderiv ℝ h (WithLp.toLp 2 x)‖ ^ 2 from fun x ↦ by
        simp_rw [hfderiv_pi]; exact sum_apply_single_sq_eq_norm_sq (fderiv ℝ h (WithLp.toLp 2 x))]
    have hcont_rhs : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖fderiv ℝ h y‖ ^ 2) :=
      ((hh.continuous_fderiv one_ne_zero).norm).pow 2
    rw [← map_pi_eq_stdGaussian,
      integral_map htoLp_meas.aemeasurable hcont_rhs.aestronglyMeasurable]
  rw [hvar_eq, ← hrhs_eq]; exact hpoinc

/-- **Unrestricted $C^1$ Gaussian Poincaré inequality on `EuclideanSpace ℝ (Fin d)`.**
For every continuously differentiable function $f : \mathbb{R}^d \to \mathbb{R}$ belonging to
$L^2(\gamma_d)$ with $\lVert Df \rVert \in L^2(\gamma_d)$ under the standard Gaussian measure
$\gamma_d$, the variance of $f$ is bounded above by $\int \lVert Df(x) \rVert^2 \, d\gamma_d(x)$. -/
theorem variance_le_integral_norm_fderiv_sq_stdGaussian {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_mem : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hdf_mem : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    variance f (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hmem : ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i f) 2 γ := fun i hi ↦ by
    interval_cases i
    · exact hf_mem.congr_norm (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
        (.of_forall fun x ↦ norm_iteratedFDeriv_zero.symm)
    · exact hdf_mem.congr_norm (hf.continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
        (.of_forall fun x ↦ by simp only [norm_norm, norm_iteratedFDeriv_one])
  obtain ⟨g, hg, _, hgL, hlim, _⟩ := TauCeti.exists_contDiff_hasCompactSupport_approximation_norm_le
    (μ := γ) ENNReal.ofNat_ne_top (m := 1) hf 1 le_rfl hmem
  have hvalue : Tendsto (fun n ↦ eLpNorm (g n - f) 2 γ) atTop (𝓝 0) :=
    (hlim 0 zero_le_one).congr fun n ↦ eLpNorm_congr_norm_ae
      (((hg n).1.continuous_iteratedFDeriv (by simp)).sub
        (hf.continuous_iteratedFDeriv (by simp))).aestronglyMeasurable
      ((hg n).1.continuous.sub hf.continuous).aestronglyMeasurable
      (.of_forall fun x ↦ by
        simp only [iteratedFDeriv_zero_eq_comp, Pi.sub_apply, Function.comp_apply,
          ← map_sub, LinearIsometryEquiv.norm_map])
  have hgL₂ (n : ℕ) : MemLp (g n) 2 γ :=
    (hgL n 0 zero_le_one).congr_norm (hg n).1.continuous.aestronglyMeasurable
      (.of_forall fun x ↦ norm_iteratedFDeriv_zero)
  have hvar := tendsto_variance_of_tendsto_eLpNorm_sub hf_mem hgL₂ hvalue
  have henergy := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 1 le_rfl)
    (fun n ↦ hgL n 1 le_rfl) (hlim 1 le_rfl)
  simp only [norm_iteratedFDeriv_one] at henergy
  exact le_of_tendsto_of_tendsto' hvar henergy fun n ↦
    variance_le_integral_norm_fderiv_sq_stdGaussian_of_hasCompactSupport (hg n).1 (hg n).2

/-- **Vector-valued $C^1$ Gaussian Poincaré inequality on `EuclideanSpace ℝ (Fin d)`.**
For every continuously differentiable map $g : \mathbb{R}^d \to \mathbb{R}^{d_Q}$ belonging to
$L^2(\gamma_d)$ with $\lVert Dg \rVert \in L^2(\gamma_d)$, the expected squared Euclidean norm of
$g - \mathbb{E}_{\gamma_d}[g]$ is bounded above by the sum of expected squared directional
derivative norms along the standard basis vectors. -/
theorem integral_norm_sub_mean_sq_le_stdGaussian {d d_Q : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_Q)} (hg : ContDiff ℝ 1 g)
    (hg_mem : MemLp g 2 (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hdg_mem : MemLp (fun z ↦ ‖fderiv ℝ g z‖) 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ z, ‖g z - ∫ y, g y ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ∑ i : Fin d, ∫ z, ‖fderiv ℝ g z (EuclideanSpace.single i 1)‖ ^ 2
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μ_g : EuclideanSpace ℝ (Fin d_Q) := ∫ y, g y ∂γ
  have hg_int : Integrable g γ := hg_mem.integrable one_le_two
  have hdg_sq_int : Integrable (fun z ↦ ‖fderiv ℝ g z‖ ^ 2) γ := by
    simpa only [norm_norm] using (memLp_two_iff_integrable_sq_norm
      (hg.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable).mp hdg_mem
  let g_coord (k : Fin d_Q) : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ EuclideanSpace.proj k (g z)
  have hg_coord_cd (k : Fin d_Q) : ContDiff ℝ 1 (g_coord k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hg
  have hg_coord_mem (k : Fin d_Q) : MemLp (g_coord k) 2 γ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hg_mem
  have hfderiv_coord (k : Fin d_Q) (z : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (g_coord k) z = (EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ g z) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z
      (hg.differentiable one_ne_zero z).hasFDerivAt).fderiv
  have hdg_coord_mem (k : Fin d_Q) : MemLp (fun z ↦ ‖fderiv ℝ (g_coord k) z‖) 2 γ := by
    refine hdg_mem.mono' ((hg_coord_cd k).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hfderiv_coord]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    change |(fderiv ℝ g z v).ofLp k| ≤ ‖fderiv ℝ g z‖ * ‖v‖
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (fderiv ℝ g z v) k).trans (ContinuousLinearMap.le_opNorm _ _)
  have hvar_coord (k : Fin d_Q) :
      variance (g_coord k) γ ≤ ∫ z, ‖fderiv ℝ (g_coord k) z‖ ^ 2 ∂γ :=
    variance_le_integral_norm_fderiv_sq_stdGaussian (hg_coord_cd k)
      (hg_coord_mem k) (hdg_coord_mem k)
  have hmean_coord (k : Fin d_Q) : ∫ y, g_coord k y ∂γ = μ_g.ofLp k := by
    simpa [g_coord, μ_g] using (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm hg_int
  have hsub_mem : MemLp (fun z ↦ g z - μ_g) 2 γ := hg_mem.sub (memLp_const μ_g)
  have hlhs_coord_int (k : Fin d_Q) : Integrable (fun z ↦ ((g z - μ_g).ofLp k) ^ 2) γ := by
    have hck := (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hsub_mem
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hck.aestronglyMeasurable).mp hck
  have hlhs_eq : ∫ z, ‖g z - μ_g‖ ^ 2 ∂γ = ∑ k : Fin d_Q, variance (g_coord k) γ := by
    simp_rw [show ∀ z, ‖g z - μ_g‖ ^ 2 = ∑ k : Fin d_Q, ((g z - μ_g).ofLp k) ^ 2 from
      fun z ↦ EuclideanSpace.real_norm_sq_eq (g z - μ_g)]
    rw [integral_finsetSum Finset.univ (fun k _ ↦ hlhs_coord_int k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [variance_eq_integral (hg_coord_mem k).aemeasurable, hmean_coord k]
    rfl
  have hrhs_coord_int (k : Fin d_Q) : Integrable (fun z ↦ ‖fderiv ℝ (g_coord k) z‖ ^ 2) γ := by
    simpa only [norm_norm] using (memLp_two_iff_integrable_sq_norm
      ((hg_coord_cd k).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable).mp
      (hdg_coord_mem k)
  have hrhs_dir_int (i : Fin d) :
      Integrable (fun z ↦ ‖fderiv ℝ g z (EuclideanSpace.single i 1)‖ ^ 2) γ := by
    have hcont : Continuous (fun z ↦ ‖fderiv ℝ g z (EuclideanSpace.single i 1)‖ ^ 2) :=
      (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm).pow 2
    refine hdg_sq_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖fderiv ℝ g z (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ g z‖ := by
      simpa only [norm_euclideanSpace_single_one, mul_one] using
        ContinuousLinearMap.le_opNorm (fderiv ℝ g z) (EuclideanSpace.single i (1 : ℝ))
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hrhs_swap :
      ∑ k : Fin d_Q, ∫ z, ‖fderiv ℝ (g_coord k) z‖ ^ 2 ∂γ =
        ∑ i : Fin d, ∫ z, ‖fderiv ℝ g z (EuclideanSpace.single i 1)‖ ^ 2 ∂γ := by
    rw [← integral_finsetSum Finset.univ (fun k _ ↦ hrhs_coord_int k),
      ← integral_finsetSum Finset.univ (fun i _ ↦ hrhs_dir_int i)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hhs (k : Fin d_Q) :
        ‖fderiv ℝ (g_coord k) z‖ ^ 2 =
          ∑ i : Fin d, ((fderiv ℝ g z (EuclideanSpace.single i 1)).ofLp k) ^ 2 := by
      rw [← sum_apply_single_sq_eq_norm_sq (fderiv ℝ (g_coord k) z)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hfderiv_coord, ContinuousLinearMap.comp_apply]
      rfl
    simp_rw [hhs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦
      (EuclideanSpace.real_norm_sq_eq (fderiv ℝ g z (EuclideanSpace.single i 1))).symm
  rw [hlhs_eq, ← hrhs_swap]
  exact Finset.sum_le_sum fun k _ ↦ hvar_coord k

/-! ### 2. Covariance-Orthogonal Projectors and Gaussian Subspace Conditional Expectation -/

/-- A square matrix $P \in \mathbb{R}^{d_M \times d_M}$ is a $C$-orthogonal projector with respect
to a covariance matrix $C \in \mathbb{R}^{d_M \times d_M}$ if $P$ is idempotent ($P^2 = P$) and
satisfies the covariance symmetry relation $P C = C P^{\mathsf{T}}$. -/
def IsCovOrthogonalProj {d_M : ℕ} (C P : Matrix (Fin d_M) (Fin d_M) ℝ) : Prop :=
  P * P = P ∧ P * C = C * Pᵀ

/-- Unfolded definition of `ActiveSubspace.IsCovOrthogonalProj`. -/
theorem isCovOrthogonalProj_def {d_M : ℕ} (C P : Matrix (Fin d_M) (Fin d_M) ℝ) :
    IsCovOrthogonalProj C P = (P * P = P ∧ P * C = C * Pᵀ) := by rfl

/-- Characterization of `ActiveSubspace.IsCovOrthogonalProj` as idempotence and covariance
symmetry. -/
@[grind =] theorem isCovOrthogonalProj_iff {d_M : ℕ} {C P : Matrix (Fin d_M) (Fin d_M) ℝ} :
    IsCovOrthogonalProj C P ↔ P * P = P ∧ P * C = C * Pᵀ := Iff.rfl

/-- The zero matrix is a $C$-orthogonal projector for any matrix $C$. -/
@[simp] theorem isCovOrthogonalProj_zero {d_M : ℕ} (C : Matrix (Fin d_M) (Fin d_M) ℝ) :
    IsCovOrthogonalProj C 0 :=
  isCovOrthogonalProj_iff.mpr ⟨by simp, by simp⟩

/-- The identity matrix is a $C$-orthogonal projector for any matrix $C$. -/
@[simp] theorem isCovOrthogonalProj_one {d_M : ℕ} (C : Matrix (Fin d_M) (Fin d_M) ℝ) :
    IsCovOrthogonalProj C 1 :=
  isCovOrthogonalProj_iff.mpr ⟨by simp, by simp⟩

/-- Idempotence $P^2 = P$ of a $C$-orthogonal projector. -/
theorem IsCovOrthogonalProj.mul_self {d_M : ℕ} {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    (hP : IsCovOrthogonalProj C P) : P * P = P := hP.1

/-- Covariance symmetry $P C = C P^{\mathsf{T}}$ of a $C$-orthogonal projector. -/
theorem IsCovOrthogonalProj.mul_cov {d_M : ℕ} {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    (hP : IsCovOrthogonalProj C P) : P * C = C * Pᵀ := hP.2

/-- The complementary projector $I - P$ of a $C$-orthogonal projector is $C$-orthogonal. -/
theorem IsCovOrthogonalProj.one_sub {d_M : ℕ} {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    (hP : IsCovOrthogonalProj C P) : IsCovOrthogonalProj C (1 - P) := by
  rw [isCovOrthogonalProj_iff]
  refine ⟨?_, ?_⟩
  · rw [mul_sub, sub_mul, sub_mul, one_mul, one_mul, mul_one, hP.1, sub_self, sub_zero]
  · rw [sub_mul, one_mul, Matrix.transpose_sub, Matrix.transpose_one, mul_sub, mul_one, hP.2]

/-- Cross-covariance annihilation $P C (I - P)^{\mathsf{T}} = 0$ for a $C$-orthogonal projector. -/
theorem IsCovOrthogonalProj.mul_cov_mul_one_sub_transpose_eq_zero {d_M : ℕ}
    {C P : Matrix (Fin d_M) (Fin d_M) ℝ} (hP : IsCovOrthogonalProj C P) :
    P * C * (1 - P)ᵀ = 0 := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, mul_sub, mul_one, mul_assoc, ← hP.2, ← mul_assoc,
    hP.1, sub_self]

/-- Subspace resampling operator integrating $q(P m + (I - P) y)$ against $y \sim \nu$, providing a
canonical everywhere-defined representative of $\mathbb{E}_\nu[q \mid \sigma(P)]$. -/
noncomputable def gaussianSubspaceCondExp {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P : Matrix (Fin d_M) (Fin d_M) ℝ) (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) : EuclideanSpace ℝ (Fin d_Q) :=
  ∫ y, q (P.toEuclideanLin m + (1 - P).toEuclideanLin y) ∂ν

/-- Unfolded definition of `ActiveSubspace.gaussianSubspaceCondExp`. -/
theorem gaussianSubspaceCondExp_def {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P : Matrix (Fin d_M) (Fin d_M) ℝ) (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussianSubspaceCondExp ν P q m =
      ∫ y, q (P.toEuclideanLin m + (1 - P).toEuclideanLin y) ∂ν := by rfl

@[simp, grind =] theorem gaussianSubspaceCondExp_zero {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussianSubspaceCondExp ν P (0 : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) m =
      0 := by simp [gaussianSubspaceCondExp_def]

@[simp] theorem gaussianSubspaceCondExp_const {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsProbabilityMeasure ν]
    (P : Matrix (Fin d_M) (Fin d_M) ℝ) (c : EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussianSubspaceCondExp ν P (fun _ ↦ c) m = c := by simp [gaussianSubspaceCondExp_def]

@[simp] theorem gaussianSubspaceCondExp_smul {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) (P : Matrix (Fin d_M) (Fin d_M) ℝ) (c : ℝ)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)) (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussianSubspaceCondExp ν P (fun x ↦ c • q x) m = c • gaussianSubspaceCondExp ν P q m := by
  simp [gaussianSubspaceCondExp_def, integral_smul]

@[simp] theorem gaussianSubspaceCondExp_neg {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P : Matrix (Fin d_M) (Fin d_M) ℝ) (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussianSubspaceCondExp ν P (fun x ↦ -q x) m = -gaussianSubspaceCondExp ν P q m := by
  simp [gaussianSubspaceCondExp_def, integral_neg]

/-- Additivity of `gaussianSubspaceCondExp` at `m` when both slice functions are integrable. -/
theorem gaussianSubspaceCondExp_add {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    {q₁ q₂ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)}
    (hq₁ : Integrable (fun y ↦ q₁ (P.toEuclideanLin m + (1 - P).toEuclideanLin y)) ν)
    (hq₂ : Integrable (fun y ↦ q₂ (P.toEuclideanLin m + (1 - P).toEuclideanLin y)) ν) :
    gaussianSubspaceCondExp ν P (fun x ↦ q₁ x + q₂ x) m =
      gaussianSubspaceCondExp ν P q₁ m + gaussianSubspaceCondExp ν P q₂ m := by
  simp only [gaussianSubspaceCondExp_def, integral_add hq₁ hq₂]

/-- Subtraction law for `gaussianSubspaceCondExp` at `m` when both slice functions are
integrable. -/
theorem gaussianSubspaceCondExp_sub {d_M d_Q : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d_M)))
    (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    {q₁ q₂ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    {m : EuclideanSpace ℝ (Fin d_M)}
    (hq₁ : Integrable (fun y ↦ q₁ (P.toEuclideanLin m + (1 - P).toEuclideanLin y)) ν)
    (hq₂ : Integrable (fun y ↦ q₂ (P.toEuclideanLin m + (1 - P).toEuclideanLin y)) ν) :
    gaussianSubspaceCondExp ν P (fun x ↦ q₁ x - q₂ x) m =
      gaussianSubspaceCondExp ν P q₁ m - gaussianSubspaceCondExp ν P q₂ m := by
  simp only [gaussianSubspaceCondExp_def, integral_sub hq₁ hq₂]

private lemma toEuclideanLin_mul_apply {d_M : ℕ} (A B : Matrix (Fin d_M) (Fin d_M) ℝ)
    (x : EuclideanSpace ℝ (Fin d_M)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma add_one_sub_toEuclideanLin {d_M : ℕ} (P : Matrix (Fin d_M) (Fin d_M) ℝ)
    (x : EuclideanSpace ℝ (Fin d_M)) : P.toEuclideanLin x + (1 - P).toEuclideanLin x = x := by
  ext i; simp [Matrix.toLpLin_apply]

private lemma proj_resample_eq {d_M : ℕ} {P : Matrix (Fin d_M) (Fin d_M) ℝ} (hP : P * P = P)
    (m y : EuclideanSpace ℝ (Fin d_M)) :
    P.toEuclideanLin (P.toEuclideanLin m + (1 - P).toEuclideanLin y) = P.toEuclideanLin m := by
  rw [map_add, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hP, mul_sub, mul_one, hP,
    sub_self]
  simp

private lemma integral_comp_measurePreserving {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {Φ : α → β} {g : β → E} (hmp : MeasurePreserving Φ μ ν) (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (Φ x) ∂μ = ∫ y, g y ∂ν := by
  have hg' : AEStronglyMeasurable g (μ.map Φ) := by rwa [hmp.map_eq]
  simpa only [hmp.map_eq] using (integral_map hmp.measurable.aemeasurable hg').symm

/-- For an idempotent matrix $P^2 = P$, evaluating `gaussianSubspaceCondExp` at `P.toEuclideanLin m`
agrees with evaluating it at `m`. -/
theorem gaussianSubspaceCondExp_toEuclideanLin {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) {P : Matrix (Fin d_M) (Fin d_M) ℝ} (hP : P * P = P)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussianSubspaceCondExp ν P q (P.toEuclideanLin m) = gaussianSubspaceCondExp ν P q m := by
  simp only [gaussianSubspaceCondExp_def, toEuclideanLin_mul_apply, hP]

/-- Factoring `gaussianSubspaceCondExp` through the projected vector `P.toEuclideanLin m` when
$P^2 = P$. -/
theorem gaussianSubspaceCondExp_eq_comp_toEuclideanLin {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) {P : Matrix (Fin d_M) (Fin d_M) ℝ} (hP : P * P = P)
    (q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussianSubspaceCondExp ν P q m = gaussianSubspaceCondExp ν P q (P.toEuclideanLin m) :=
  (gaussianSubspaceCondExp_toEuclideanLin ν hP q m).symm

/-- Under a probability measure $\nu$ and an idempotent matrix $P^2 = P$, any ridge function
$x \mapsto g(P x)$ is reproduced identically by `gaussianSubspaceCondExp`. -/
theorem gaussianSubspaceCondExp_comp_toEuclideanLin {d_M d_Q : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d_M))) [IsProbabilityMeasure ν]
    {P : Matrix (Fin d_M) (Fin d_M) ℝ} (hP : P * P = P)
    (g : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q))
    (m : EuclideanSpace ℝ (Fin d_M)) :
    gaussianSubspaceCondExp ν P (fun x ↦ g (P.toEuclideanLin x)) m = g (P.toEuclideanLin m) := by
  simp only [gaussianSubspaceCondExp_def, proj_resample_eq hP, integral_const, probReal_univ,
    one_smul]

/-- **Independence of complementary $C$-orthogonal projections of a multivariate Gaussian.**
Under $\mathcal{N}(m_0, C)$ with $C \succeq 0$ and a $C$-orthogonal projector $P$, the projected
components $m \mapsto P m$ and $m \mapsto (I - P) m$ are stochastically independent. -/
theorem indepFun_covOrthogonalProj_multivariateGaussian {d_M : ℕ} (m₀ : EuclideanSpace ℝ (Fin d_M))
    {C P : Matrix (Fin d_M) (Fin d_M) ℝ} (hC : C.PosSemidef) (hP : IsCovOrthogonalProj C P) :
    IndepFun (fun m ↦ P.toEuclideanLin m) (fun m ↦ (1 - P).toEuclideanLin m)
      (multivariateGaussian m₀ C) := by
  let T : EuclideanSpace ℝ (Fin d_M) →L[ℝ]
      EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_M) :=
    P.toEuclideanLin.toContinuousLinearMap.prod (1 - P).toEuclideanLin.toContinuousLinearMap
  have hXY : HasGaussianLaw (fun m ↦ (P.toEuclideanLin m, (1 - P).toEuclideanLin m))
      (multivariateGaussian m₀ C) := ⟨by fun_prop,
    show IsGaussian ((multivariateGaussian m₀ C).map T) from inferInstance⟩
  refine hXY.indepFun_of_covariance_inner fun x y ↦ ?_
  rw [TauCeti.Probability.covariance_inner_matrix_multivariateGaussian m₀ hC P (1 - P) x y,
    hP.mul_cov_mul_one_sub_transpose_eq_zero]; simp

/-- **Measure preservation of subspace resampling on $\mathcal{N}(m_0, C) \otimes
\mathcal{N}(m_0, C)$.** If $C \succeq 0$ and $P$ is a $C$-orthogonal projector, combining
$P p_1 + (I - P) p_2$ from independent draws preserves $\mathcal{N}(m_0, C)$. -/
theorem measurePreserving_resample_multivariateGaussian {d_M : ℕ} (m₀ : EuclideanSpace ℝ (Fin d_M))
    {C P : Matrix (Fin d_M) (Fin d_M) ℝ} (hC : C.PosSemidef) (hP : IsCovOrthogonalProj C P) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_M) ↦
        P.toEuclideanLin p.1 + (1 - P).toEuclideanLin p.2)
      ((multivariateGaussian m₀ C).prod (multivariateGaussian m₀ C))
      (multivariateGaussian m₀ C) := by
  set ν := multivariateGaussian m₀ C
  let X : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_M) :=
    P.toEuclideanLin.toContinuousLinearMap
  let Y : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_M) :=
    (1 - P).toEuclideanLin.toContinuousLinearMap
  have hX : Measurable X := by fun_prop
  have hY : Measurable Y := by fun_prop
  have hind : IndepFun X Y ν := indepFun_covOrthogonalProj_multivariateGaussian m₀ hC hP
  have hprod_eq : (ν.map X).prod (ν.map Y) = ν.map (fun m ↦ (X m, Y m)) :=
    (hind.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).symm
  refine ⟨by fun_prop, ?_⟩
  have hdecomp :
      (fun p : EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_M) ↦
        P.toEuclideanLin p.1 + (1 - P).toEuclideanLin p.2) =
        (fun q : EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_M) ↦ q.1 + q.2) ∘
          Prod.map X Y := rfl
  have hsum_id : (fun m : EuclideanSpace ℝ (Fin d_M) ↦ X m + Y m) = id := by
    funext m; exact add_one_sub_toEuclideanLin P m
  rw [hdecomp, ← Measure.map_map (by fun_prop) (hX.prodMap hY), ← Measure.map_prod_map _ _ hX hY,
    hprod_eq, Measure.map_map (by fun_prop) (hX.prodMk hY)]
  simp [Function.comp_def, hsum_id]

/-- **Identification of `gaussianSubspaceCondExp` with `MeasureTheory.condExp`.**
For any integrable observable $q : \mathbb{R}^{d_M} \to \mathbb{R}^{d_Q}$ under
$\nu = \mathcal{N}(m_0, C)$ ($C \succeq 0$) and any $C$-orthogonal projector $P$, the subspace
resampling integral `gaussianSubspaceCondExp ν P q` agrees $\nu$-almost everywhere with the
conditional expectation $\mathbb{E}_\nu[q \mid \sigma(P)]$. -/
theorem gaussianSubspaceCondExp_ae_eq_condExp {d_M d_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosSemidef) (hP : IsCovOrthogonalProj C P)
    (hq : Integrable q (multivariateGaussian m₀ C)) :
    gaussianSubspaceCondExp (multivariateGaussian m₀ C) P q
      =ᵐ[multivariateGaussian m₀ C]
      MeasureTheory.condExp (MeasurableSpace.comap P.toEuclideanLin inferInstance)
        (multivariateGaussian m₀ C) q := by
  set ν := multivariateGaussian m₀ C
  have hX : Measurable (P.toEuclideanLin : EuclideanSpace ℝ (Fin d_M) →
      EuclideanSpace ℝ (Fin d_M)) :=
    P.toEuclideanLin.toContinuousLinearMap.continuous.measurable
  have hmp := measurePreserving_resample_multivariateGaussian m₀ hC hP
  let Φ : EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_M) :=
    fun p ↦ P.toEuclideanLin p.1 + (1 - P).toEuclideanLin p.2
  have hqΦ_int : Integrable (fun p ↦ q (Φ p)) (ν.prod ν) :=
    hmp.integrable_comp_of_integrable hq
  have hg_int : Integrable (gaussianSubspaceCondExp ν P q) ν := hqΦ_int.integral_prod_left
  let q₀ := hq.aestronglyMeasurable.mk q
  have hq₀_sm : StronglyMeasurable q₀ := hq.aestronglyMeasurable.stronglyMeasurable_mk
  have hqΦ_ae : (fun p ↦ q (Φ p)) =ᵐ[ν.prod ν] (fun p ↦ q₀ (Φ p)) :=
    hmp.quasiMeasurePreserving.ae_eq_comp hq.aestronglyMeasurable.ae_eq_mk
  let F₀ : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) :=
    fun z ↦ ∫ y, q₀ (z + (1 - P).toEuclideanLin y) ∂ν
  have hF₀_sm : StronglyMeasurable F₀ := by
    have hY : Measurable ((1 - P).toEuclideanLin :
        EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_M)) :=
      (1 - P).toEuclideanLin.toContinuousLinearMap.continuous.measurable
    exact (hq₀_sm.comp_measurable (measurable_fst.add (hY.comp measurable_snd)))
      |>.integral_prod_right'
  have hg_ae_F₀ : gaussianSubspaceCondExp ν P q =ᵐ[ν] fun m ↦ F₀ (P.toEuclideanLin m) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hqΦ_ae] with m hm
    exact integral_congr_ae hm
  have hg_aesm : AEStronglyMeasurable[MeasurableSpace.comap P.toEuclideanLin inferInstance]
      (gaussianSubspaceCondExp ν P q) ν :=
    ⟨fun m ↦ F₀ (P.toEuclideanLin m),
      hF₀_sm.comp_measurable (comap_measurable P.toEuclideanLin), hg_ae_F₀⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le hq
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_aesm
  rcases hs with ⟨B, hB, rfl⟩
  have hs₀ : MeasurableSet (P.toEuclideanLin ⁻¹' B) := hX hB
  let q_s := (P.toEuclideanLin ⁻¹' B).indicator q
  have hq_s_int : Integrable q_s ν := hq.indicator hs₀
  have hq_s_Φ_int : Integrable (fun p ↦ q_s (Φ p)) (ν.prod ν) :=
    hmp.integrable_comp_of_integrable hq_s_int
  have hmem_Φ (x y : EuclideanSpace ℝ (Fin d_M)) :
      Φ (x, y) ∈ P.toEuclideanLin ⁻¹' B ↔ x ∈ P.toEuclideanLin ⁻¹' B := by
    simp only [Set.mem_preimage, Φ, proj_resample_eq hP.1]
  have hslice_ind (x : EuclideanSpace ℝ (Fin d_M)) :
      ∫ y, q_s (Φ (x, y)) ∂ν =
        (P.toEuclideanLin ⁻¹' B).indicator (gaussianSubspaceCondExp ν P q) x := by
    by_cases hx : x ∈ P.toEuclideanLin ⁻¹' B
    · have h1 : (fun y ↦ q_s (Φ (x, y))) = fun y ↦ q (Φ (x, y)) := by
        funext y; exact Set.indicator_of_mem ((hmem_Φ x y).mpr hx) q
      rw [h1, Set.indicator_of_mem hx]
      rfl
    · have h0 : (fun y ↦ q_s (Φ (x, y))) = 0 := by
        funext y; exact Set.indicator_of_notMem ((hmem_Φ x y).not.mpr hx) q
      simp [h0, Set.indicator_of_notMem hx]
  calc
    ∫ x in P.toEuclideanLin ⁻¹' B, gaussianSubspaceCondExp ν P q x ∂ν =
        ∫ x, (P.toEuclideanLin ⁻¹' B).indicator (gaussianSubspaceCondExp ν P q) x ∂ν :=
      (integral_indicator hs₀).symm
    _ = ∫ x, (∫ y, q_s (Φ (x, y)) ∂ν) ∂ν := by simp_rw [hslice_ind]
    _ = ∫ p, q_s (Φ p) ∂(ν.prod ν) := (integral_prod _ hq_s_Φ_int).symm
    _ = ∫ z, q_s z ∂ν := integral_comp_measurePreserving hmp hq_s_int.aestronglyMeasurable
    _ = ∫ z in P.toEuclideanLin ⁻¹' B, q z ∂ν := integral_indicator hs₀

/-- **$L^2$ stability of `gaussianSubspaceCondExp`.** If $q \in L^2(\mathcal{N}(m_0, C))$ with
$C \succeq 0$ and $P$ is a $C$-orthogonal projector, then `gaussianSubspaceCondExp` of $q$ belongs
to $L^2(\mathcal{N}(m_0, C))$. -/
theorem memLp_two_gaussianSubspaceCondExp {d_M d_Q : ℕ} {m₀ : EuclideanSpace ℝ (Fin d_M)}
    {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosSemidef) (hP : IsCovOrthogonalProj C P)
    (hq : MemLp q 2 (multivariateGaussian m₀ C)) :
    MemLp (gaussianSubspaceCondExp (multivariateGaussian m₀ C) P q) 2
      (multivariateGaussian m₀ C) :=
  (MemLp.condExp (m := MeasurableSpace.comap P.toEuclideanLin inferInstance) one_le_two hq).ae_eq
    (gaussianSubspaceCondExp_ae_eq_condExp hC hP (hq.integrable one_le_two)).symm

private lemma integrable_real_inner_of_memLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : α → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) : Integrable (fun x ↦ ⟪u x, v x⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hu.toLp u) (hv.toLp v)).congr ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hux hvx; rw [hux, hvx]

/-- **$L^2$ Galerkin orthogonality of the subspace conditional expectation residual** against every
square-integrable ridge function $m \mapsto h(P m)$ under $\nu = \mathcal{N}(m_0, C)$. -/
theorem integral_inner_sub_gaussianSubspaceCondExp_eq_zero {d_M d_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    {q h : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosSemidef) (hP : IsCovOrthogonalProj C P) (hq : MemLp q 2 (multivariateGaussian m₀ C))
    (hh : MemLp (fun m ↦ h (P.toEuclideanLin m)) 2 (multivariateGaussian m₀ C)) :
    ∫ m, inner ℝ (q m - gaussianSubspaceCondExp (multivariateGaussian m₀ C) P q m)
        (h (P.toEuclideanLin m)) ∂(multivariateGaussian m₀ C) = 0 := by
  set ν := multivariateGaussian m₀ C
  let qP := gaussianSubspaceCondExp ν P q
  let H : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) := fun m ↦ h (P.toEuclideanLin m)
  have hqP : MemLp qP 2 ν := memLp_two_gaussianSubspaceCondExp hC hP hq
  have hint_qH : Integrable (fun m ↦ ⟪q m, H m⟫) ν := integrable_real_inner_of_memLp hq hh
  have hint_qPH : Integrable (fun m ↦ ⟪qP m, H m⟫) ν := integrable_real_inner_of_memLp hqP hh
  have hsub : (fun m ↦ inner ℝ (q m - qP m) (H m)) =
      fun m ↦ inner ℝ (q m) (H m) - inner ℝ (qP m) (H m) := by
    funext m; exact @inner_sub_left ℝ (EuclideanSpace ℝ (Fin d_Q)) _ _ _ (q m) (qP m) (H m)
  rw [hsub, integral_sub hint_qH hint_qPH, sub_eq_zero]
  have hmp := measurePreserving_resample_multivariateGaussian m₀ hC hP
  let Φ : EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_M) :=
    fun p ↦ P.toEuclideanLin p.1 + (1 - P).toEuclideanLin p.2
  have hqH_Φ_int : Integrable (fun p ↦ ⟪q (Φ p), H (Φ p)⟫) (ν.prod ν) :=
    hmp.integrable_comp_of_integrable hint_qH
  have hq_Φ_int : Integrable (fun p ↦ q (Φ p)) (ν.prod ν) :=
    hmp.integrable_comp_of_integrable (hq.integrable one_le_two)
  calc
    ∫ z, ⟪q z, H z⟫ ∂ν = ∫ p, ⟪q (Φ p), H (Φ p)⟫ ∂(ν.prod ν) :=
      (integral_comp_measurePreserving hmp hint_qH.aestronglyMeasurable).symm
    _ = ∫ x, (∫ y, ⟪q (Φ (x, y)), H (Φ (x, y))⟫ ∂ν) ∂ν := integral_prod _ hqH_Φ_int
    _ = ∫ x, ⟪qP x, H x⟫ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hq_Φ_int.prod_right_ae] with x hx_int
      simp_rw [show ∀ y, H (Φ (x, y)) = H x from fun y ↦ by simp only [H, Φ, proj_resample_eq hP.1],
        real_inner_comm (H x)]
      exact integral_inner (𝕜 := ℝ) hx_int (H x)

/-- **Best $L^2$ ridge-approximation optimality of `gaussianSubspaceCondExp`** among all
square-integrable ridge approximations $m \mapsto g(P m)$ under $\mathcal{N}(m_0, C)$. -/
theorem le_error_of_ridge_multivariateGaussian {d_M d_Q : ℕ} {m₀ : EuclideanSpace ℝ (Fin d_M)}
    {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    {q g : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosSemidef) (hP : IsCovOrthogonalProj C P) (hq : MemLp q 2 (multivariateGaussian m₀ C))
    (hg : MemLp (fun m ↦ g (P.toEuclideanLin m)) 2 (multivariateGaussian m₀ C)) :
    ∫ m, ‖q m - gaussianSubspaceCondExp (multivariateGaussian m₀ C) P q m‖ ^ 2
      ∂(multivariateGaussian m₀ C) ≤
    ∫ m, ‖q m - g (P.toEuclideanLin m)‖ ^ 2 ∂(multivariateGaussian m₀ C) := by
  set ν := multivariateGaussian m₀ C
  let qP := gaussianSubspaceCondExp ν P q
  let d : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) := fun z ↦ qP z - g z
  have hqP : MemLp qP 2 ν := memLp_two_gaussianSubspaceCondExp hC hP hq
  have hd_proj_eq (m : EuclideanSpace ℝ (Fin d_M)) :
      d (P.toEuclideanLin m) = qP m - g (P.toEuclideanLin m) := by
    simp only [d, qP, gaussianSubspaceCondExp_toEuclideanLin ν hP.1 q m]
  have hd_mem : MemLp (fun m ↦ d (P.toEuclideanLin m)) 2 ν := by
    simp_rw [hd_proj_eq]; exact hqP.sub hg
  have herr_mem : MemLp (fun m ↦ q m - qP m) 2 ν := hq.sub hqP
  have herr_sq_int : Integrable (fun m ↦ ‖q m - qP m‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm herr_mem.aestronglyMeasurable).mp herr_mem
  have hd_sq_int : Integrable (fun m ↦ ‖d (P.toEuclideanLin m)‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hd_mem.aestronglyMeasurable).mp hd_mem
  have hcross_int : Integrable (fun m ↦ ⟪q m - qP m, d (P.toEuclideanLin m)⟫) ν :=
    integrable_real_inner_of_memLp herr_mem hd_mem
  have hcross2_int : Integrable (fun m ↦ 2 * ⟪q m - qP m, d (P.toEuclideanLin m)⟫) ν :=
    hcross_int.const_mul 2
  have hsum12_int : Integrable
      (fun m ↦ ‖q m - qP m‖ ^ 2 + 2 * ⟪q m - qP m, d (P.toEuclideanLin m)⟫) ν :=
    herr_sq_int.add hcross2_int
  have horth : ∫ m, ⟪q m - qP m, d (P.toEuclideanLin m)⟫ ∂ν = 0 :=
    integral_inner_sub_gaussianSubspaceCondExp_eq_zero hC hP hq hd_mem
  have hexp (m : EuclideanSpace ℝ (Fin d_M)) :
      ‖q m - g (P.toEuclideanLin m)‖ ^ 2 =
        (‖q m - qP m‖ ^ 2 + 2 * ⟪q m - qP m, d (P.toEuclideanLin m)⟫) +
          ‖d (P.toEuclideanLin m)‖ ^ 2 := by
    rw [show q m - g (P.toEuclideanLin m) = (q m - qP m) + d (P.toEuclideanLin m) by
      rw [hd_proj_eq]; abel, norm_add_sq_real]
  change ∫ m, ‖q m - qP m‖ ^ 2 ∂ν ≤ ∫ m, ‖q m - g (P.toEuclideanLin m)‖ ^ 2 ∂ν
  simp_rw [hexp]
  rw [integral_add hsum12_int hd_sq_int, integral_add herr_sq_int hcross2_int,
    integral_const_mul, horth, mul_zero, add_zero]
  have hnn : 0 ≤ ∫ m, ‖d (P.toEuclideanLin m)‖ ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- **Conditional-Jensen directional second-moment contraction for `gaussianSubspaceCondExp`.**
For any $q \in L^2(\mathcal{N}(m_0, C))$ ($C \succeq 0$), any $C$-orthogonal projector $P$, and any
output direction $u \in \mathbb{R}^{d_Q}$, the second moment of $\langle u,
\mathrm{gaussianSubspaceCondExp}\,\nu\,P\,q \rangle$ is at most the second moment of
$\langle u, q \rangle$. -/
theorem integral_inner_gaussianSubspaceCondExp_sq_le {d_M d_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C P : Matrix (Fin d_M) (Fin d_M) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosSemidef) (hP : IsCovOrthogonalProj C P)
    (hq : MemLp q 2 (multivariateGaussian m₀ C)) (u : EuclideanSpace ℝ (Fin d_Q)) :
    ∫ m, (inner ℝ u (gaussianSubspaceCondExp (multivariateGaussian m₀ C) P q m)) ^ 2
      ∂(multivariateGaussian m₀ C) ≤
    ∫ m, (inner ℝ u (q m)) ^ 2 ∂(multivariateGaussian m₀ C) := by
  set ν := multivariateGaussian m₀ C
  let qP := gaussianSubspaceCondExp ν P q
  have hqP : MemLp qP 2 ν := memLp_two_gaussianSubspaceCondExp hC hP hq
  let h : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) := fun z ↦ ⟪u, qP z⟫ • u
  have hh_proj (m : EuclideanSpace ℝ (Fin d_M)) : h (P.toEuclideanLin m) = ⟪u, qP m⟫ • u := by
    simp only [h, qP, gaussianSubspaceCondExp_toEuclideanLin ν hP.1 q m]
  have hu_qP_mem : MemLp (fun m ↦ ⟪u, qP m⟫) 2 ν := (innerSL ℝ u).comp_memLp' hqP
  have hu_diff_mem : MemLp (fun m ↦ ⟪u, q m⟫ - ⟪u, qP m⟫) 2 ν :=
    ((innerSL ℝ u).comp_memLp' hq).sub hu_qP_mem
  have hh_mem : MemLp (fun m ↦ h (P.toEuclideanLin m)) 2 ν := by
    simp_rw [hh_proj]
    exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) u).comp_memLp' hu_qP_mem
  have horth : ∫ m, ⟪q m - qP m, h (P.toEuclideanLin m)⟫ ∂ν = 0 :=
    integral_inner_sub_gaussianSubspaceCondExp_eq_zero hC hP hq hh_mem
  have hcross_eq (m : EuclideanSpace ℝ (Fin d_M)) :
      ⟪q m - qP m, h (P.toEuclideanLin m)⟫ = ⟪u, qP m⟫ * (⟪u, q m⟫ - ⟪u, qP m⟫) := by
    rw [hh_proj, inner_smul_right, real_inner_comm u (q m - qP m), inner_sub_right (𝕜 := ℝ)]
  have hcross_int : Integrable (fun m ↦ ⟪u, qP m⟫ * (⟪u, q m⟫ - ⟪u, qP m⟫)) ν := by
    simp_rw [← hcross_eq]; exact integrable_real_inner_of_memLp (hq.sub hqP) hh_mem
  have hcross2_int : Integrable (fun m ↦ 2 * (⟪u, qP m⟫ * (⟪u, q m⟫ - ⟪u, qP m⟫))) ν :=
    hcross_int.const_mul 2
  have hu_qP_sq_int : Integrable (fun m ↦ (⟪u, qP m⟫) ^ 2) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hu_qP_mem.aestronglyMeasurable).mp hu_qP_mem
  have hsum12_int : Integrable
      (fun m ↦ (⟪u, qP m⟫) ^ 2 + 2 * (⟪u, qP m⟫ * (⟪u, q m⟫ - ⟪u, qP m⟫))) ν :=
    hu_qP_sq_int.add hcross2_int
  have hu_diff_sq_int : Integrable (fun m ↦ (⟪u, q m⟫ - ⟪u, qP m⟫) ^ 2) ν := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hu_diff_mem.aestronglyMeasurable).mp hu_diff_mem
  have hexp (m : EuclideanSpace ℝ (Fin d_M)) :
      (⟪u, q m⟫) ^ 2 = ((⟪u, qP m⟫) ^ 2 + 2 * (⟪u, qP m⟫ * (⟪u, q m⟫ - ⟪u, qP m⟫))) +
        (⟪u, q m⟫ - ⟪u, qP m⟫) ^ 2 := by ring
  change ∫ m, (⟪u, qP m⟫) ^ 2 ∂ν ≤ ∫ m, (⟪u, q m⟫) ^ 2 ∂ν
  simp_rw [hexp]
  rw [integral_add hsum12_int hu_diff_sq_int, integral_add hu_qP_sq_int hcross2_int,
    integral_const_mul]
  have horth' : ∫ m, ⟪u, qP m⟫ * (⟪u, q m⟫ - ⟪u, qP m⟫) ∂ν = 0 := by
    simpa only [hcross_eq] using horth
  rw [horth', mul_zero, add_zero]
  have hnn : 0 ≤ ∫ m, (⟪u, q m⟫ - ⟪u, qP m⟫) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-! ### 3. Subspace-Marginalized $C^1$ Gaussian Poincaré Inequality -/

private lemma multivariateGaussian_eq_map_stdGaussian_factor {d_M : ℕ}
    (m₀ : EuclideanSpace ℝ (Fin d_M)) {C V : Matrix (Fin d_M) (Fin d_M) ℝ} (hVVt : V * Vᵀ = C) :
    multivariateGaussian m₀ C =
      (stdGaussian (EuclideanSpace ℝ (Fin d_M))).map (fun z ↦ m₀ + V.toEuclideanLin z) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d_M)) Matrix.PosSemidef.one V m₀
  rw [multivariateGaussian_zero_one, map_zero, zero_add, Matrix.mul_one, hVVt] at h
  simpa only [add_comm _ m₀] using h.symm

private lemma toEuclideanLin_single_eq_col {d_M : ℕ} (M : Matrix (Fin d_M) (Fin d_M) ℝ)
    (i : Fin d_M) :
    M.toEuclideanLin (EuclideanSpace.single i 1) = WithLp.toLp 2 (M.col i) := by
  ext j; simp [Matrix.toLpLin_apply, EuclideanSpace.single, Matrix.col_apply]

private def coordSplitDiag (d_M r : ℕ) : Matrix (Fin d_M) (Fin d_M) ℝ :=
  Matrix.diagonal fun i : Fin d_M ↦ if i.val < r then (1 : ℝ) else 0

private lemma isCovOrthogonalProj_coordSplitDiag (d_M r : ℕ) :
    IsCovOrthogonalProj (1 : Matrix (Fin d_M) (Fin d_M) ℝ) (coordSplitDiag d_M r) := by
  rw [isCovOrthogonalProj_iff, coordSplitDiag, Matrix.diagonal_mul_diagonal]
  refine ⟨?_, by simp [Matrix.diagonal_transpose]⟩
  congr 1; ext i; split_ifs <;> ring

private lemma mul_eq_mul_coordSplitDiag {d_M r : ℕ} {V P : Matrix (Fin d_M) (Fin d_M) ℝ}
    (hPV : ∀ i : Fin d_M, (P * V).col i = if i.val < r then V.col i else 0) :
    P * V = V * coordSplitDiag d_M r := by
  ext j i
  have hcol := congr_fun (hPV i) j
  rw [Matrix.col_apply] at hcol
  rw [hcol]; simp only [coordSplitDiag, Matrix.mul_diagonal]; split_ifs <;> simp [Matrix.col_apply]

private lemma gaussianSubspaceCondExp_resample_slice_eq {d_M d_Q r : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C V P : Matrix (Fin d_M) (Fin d_M) ℝ}
    {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hVVt : V * Vᵀ = C) (hPV : ∀ i : Fin d_M, (P * V).col i = if i.val < r then V.col i else 0)
    (hq : Continuous q) (z w : EuclideanSpace ℝ (Fin d_M)) :
    let D_lo := coordSplitDiag d_M r
    let D_hi := 1 - D_lo
    gaussianSubspaceCondExp (multivariateGaussian m₀ C) P q
        (m₀ + V.toEuclideanLin (D_lo.toEuclideanLin z + D_hi.toEuclideanLin w)) =
      ∫ y, q ((m₀ + (V * D_lo).toEuclideanLin z) + (V * D_hi).toEuclideanLin y)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d_M))) := by
  intro D_lo D_hi
  have hD_lo_sq : D_lo * D_lo = D_lo := (isCovOrthogonalProj_coordSplitDiag d_M r).1
  have hPV_eq : P * V = V * D_lo := mul_eq_mul_coordSplitDiag hPV
  have h1PV_eq : (1 - P) * V = V * D_hi := by
    change (1 - P) * V = V * (1 - D_lo); rw [sub_mul, one_mul, hPV_eq, mul_sub, mul_one]
  have hP_arg :
      P.toEuclideanLin (m₀ + V.toEuclideanLin (D_lo.toEuclideanLin z + D_hi.toEuclideanLin w)) =
        P.toEuclideanLin m₀ + (V * D_lo).toEuclideanLin z := by
    have hD_lo_hi : D_lo * D_hi = 0 := by
      change D_lo * (1 - D_lo) = 0; rw [mul_sub, mul_one, hD_lo_sq, sub_self]
    simp only [map_add, toEuclideanLin_mul_apply]
    rw [← mul_assoc, ← mul_assoc, hPV_eq, mul_assoc V D_lo D_lo, hD_lo_sq,
      mul_assoc V D_lo D_hi, hD_lo_hi, mul_zero]
    simp
  let A : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_M) :=
    fun x ↦ m₀ + V.toEuclideanLin x
  have hA_meas : Measurable A := by
    change Measurable (fun x ↦ m₀ + V.toEuclideanLin.toContinuousLinearMap x); fun_prop
  have hmp_A : MeasurePreserving A (stdGaussian (EuclideanSpace ℝ (Fin d_M)))
      (multivariateGaussian m₀ C) :=
    ⟨hA_meas, (multivariateGaussian_eq_map_stdGaussian_factor m₀ hVVt).symm⟩
  have hcont_q : Continuous (fun y ↦ q ((P.toEuclideanLin m₀ + (V * D_lo).toEuclideanLin z) +
      (1 - P).toEuclideanLin y)) :=
    hq.comp (continuous_const.add (1 - P).toEuclideanLin.toContinuousLinearMap.continuous)
  rw [gaussianSubspaceCondExp_def, hP_arg,
    ← integral_comp_measurePreserving hmp_A hcont_q.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hm₀ : P.toEuclideanLin m₀ + (1 - P).toEuclideanLin m₀ = m₀ :=
    add_one_sub_toEuclideanLin P m₀
  have harg : (P.toEuclideanLin m₀ + (V * D_lo).toEuclideanLin z) +
      (1 - P).toEuclideanLin (A y) =
      (m₀ + (V * D_lo).toEuclideanLin z) + (V * D_hi).toEuclideanLin y := by
    simp only [A, map_add, toEuclideanLin_mul_apply, h1PV_eq]
    calc
      P.toEuclideanLin m₀ + (V * D_lo).toEuclideanLin z +
          ((1 - P).toEuclideanLin m₀ + (V * D_hi).toEuclideanLin y) =
          (P.toEuclideanLin m₀ + (1 - P).toEuclideanLin m₀) +
            (V * D_lo).toEuclideanLin z + (V * D_hi).toEuclideanLin y := by abel
      _ = m₀ + (V * D_lo).toEuclideanLin z + (V * D_hi).toEuclideanLin y := by rw [hm₀]
  dsimp only; rw [harg]

/-- **Subspace-marginalized $C^1$ Gaussian Poincaré inequality.**
Let $\nu = \mathcal{N}(m_0, C)$ with $C \succeq 0$ and covariance factorization $V V^{\mathsf{T}}
= C$, and let $P$ be a $C$-orthogonal projector that retains the first $r$ columns of $V$ and
annihilates columns $i \ge r$. For every continuously differentiable map
$q : \mathbb{R}^{d_M} \to \mathbb{R}^{d_Q}$ in $L^2(\nu)$ with $\lVert Dq \rVert \in L^2(\nu)$,
the mean squared error of `gaussianSubspaceCondExp ν P q` is bounded above by the tail sum of
expected squared directional derivative norms along the columns $V_{:, i}$ for $i \ge r$. -/
theorem integral_norm_sub_gaussianSubspaceCondExp_sq_le {d_M d_Q : ℕ}
    {m₀ : EuclideanSpace ℝ (Fin d_M)} {C V P : Matrix (Fin d_M) (Fin d_M) ℝ}
    {r : ℕ} {q : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q)}
    (hC : C.PosSemidef) (hVVt : V * Vᵀ = C) (hP : IsCovOrthogonalProj C P)
    (hPV : ∀ i : Fin d_M, (P * V).col i = if i.val < r then V.col i else 0)
    (hq : ContDiff ℝ 1 q)
    (hq_mem : MemLp q 2 (multivariateGaussian m₀ C))
    (hdq_mem : MemLp (fun m ↦ ‖fderiv ℝ q m‖) 2 (multivariateGaussian m₀ C)) :
    ∫ m, ‖q m - gaussianSubspaceCondExp (multivariateGaussian m₀ C) P q m‖ ^ 2
      ∂(multivariateGaussian m₀ C) ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.val),
      ∫ m, ‖fderiv ℝ q m (WithLp.toLp 2 (V.col i))‖ ^ 2
        ∂(multivariateGaussian m₀ C) := by
  set ν := multivariateGaussian m₀ C
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d_M))
  let D_lo := coordSplitDiag d_M r
  let D_hi : Matrix (Fin d_M) (Fin d_M) ℝ := 1 - D_lo
  have h1PV_eq : (1 - P) * V = V * D_hi := by
    change (1 - P) * V = V * (1 - D_lo)
    rw [sub_mul, one_mul, mul_eq_mul_coordSplitDiag hPV, mul_sub, mul_one]
  have hmp_u : MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_M) ↦
        D_lo.toEuclideanLin p.1 + D_hi.toEuclideanLin p.2) (γ.prod γ) γ := by
    simpa only [γ, D_lo, D_hi, multivariateGaussian_zero_one] using
      measurePreserving_resample_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d_M))
        Matrix.PosSemidef.one (isCovOrthogonalProj_coordSplitDiag d_M r)
  let A : EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_M) := fun x ↦ m₀ + V.toEuclideanLin x
  have hA_meas : Measurable A := by
    change Measurable (fun x ↦ m₀ + V.toEuclideanLin.toContinuousLinearMap x); fun_prop
  let Ψ : EuclideanSpace ℝ (Fin d_M) × EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_M) :=
    fun p ↦ A (D_lo.toEuclideanLin p.1 + D_hi.toEuclideanLin p.2)
  have hmp_Ψ : MeasurePreserving Ψ (γ.prod γ) ν :=
    (MeasurePreserving.mk hA_meas (multivariateGaussian_eq_map_stdGaussian_factor m₀ hVVt).symm)
      |>.comp hmp_u
  let L_lo : EuclideanSpace ℝ (Fin d_M) →L[ℝ] EuclideanSpace ℝ (Fin d_M) :=
    (V * D_lo).toEuclideanLin.toContinuousLinearMap
  let L_hi : EuclideanSpace ℝ (Fin d_M) →L[ℝ] EuclideanSpace ℝ (Fin d_M) :=
    (V * D_hi).toEuclideanLin.toContinuousLinearMap
  have hΨ_eq (z w : EuclideanSpace ℝ (Fin d_M)) : Ψ (z, w) = (m₀ + L_lo z) + L_hi w := by
    simp only [Ψ, A, L_lo, L_hi, LinearMap.coe_toContinuousLinearMap', map_add,
      toEuclideanLin_mul_apply, add_assoc]
  let g_slice (z : EuclideanSpace ℝ (Fin d_M)) :
      EuclideanSpace ℝ (Fin d_M) → EuclideanSpace ℝ (Fin d_Q) :=
    fun w ↦ q ((m₀ + L_lo z) + L_hi w)
  have hg_slice_cd (z : EuclideanSpace ℝ (Fin d_M)) : ContDiff ℝ 1 (g_slice z) :=
    hq.comp (contDiff_const.add L_hi.contDiff)
  have hq_sq_int : Integrable (fun m ↦ ‖q m‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hq.continuous.aestronglyMeasurable).mp hq_mem
  have hdq_sq_int : Integrable (fun m ↦ ‖fderiv ℝ q m‖ ^ 2) ν := by
    simpa only [norm_norm] using (memLp_two_iff_integrable_sq_norm
      (hq.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable).mp hdq_mem
  have hqΨ_sq_ae : ∀ᵐ z ∂γ, Integrable (fun w ↦ ‖g_slice z w‖ ^ 2) γ := by
    filter_upwards [(hmp_Ψ.integrable_comp_of_integrable hq_sq_int).prod_right_ae] with z hz
    refine hz.congr (ae_of_all _ fun w ↦ ?_)
    dsimp only [Function.comp_apply, g_slice]
    rw [← hΨ_eq z w]
  have hdqΨ_sq_ae : ∀ᵐ z ∂γ, Integrable (fun w ↦ ‖fderiv ℝ q (Ψ (z, w))‖ ^ 2) γ :=
    (hmp_Ψ.integrable_comp_of_integrable hdq_sq_int).prod_right_ae
  have hfderiv_slice (z w : EuclideanSpace ℝ (Fin d_M)) :
      fderiv ℝ (g_slice z) w = (fderiv ℝ q (Ψ (z, w))).comp L_hi := by
    have haff : HasFDerivAt (fun w' ↦ (m₀ + L_lo z) + L_hi w') L_hi w := by
      simpa using (L_hi.hasFDerivAt (x := w)).const_add (m₀ + L_lo z)
    rw [hΨ_eq]
    exact ((hq.differentiable one_ne_zero ((m₀ + L_lo z) + L_hi w)).hasFDerivAt.comp w haff).fderiv
  have hL_hi_single (i : Fin d_M) :
      L_hi (EuclideanSpace.single i 1) = if i.val < r then 0 else WithLp.toLp 2 (V.col i) := by
    have hcol_hi : (V * D_hi).col i = if i.val < r then 0 else V.col i := by
      rw [← h1PV_eq, sub_mul, one_mul]; ext j
      have hcol := congr_fun (hPV i) j
      simp only [Matrix.col_apply, Matrix.sub_apply] at hcol ⊢
      rw [hcol]; split_ifs <;> simp [Matrix.col_apply]
    change (V * D_hi).toEuclideanLin (EuclideanSpace.single i 1) = _
    rw [toEuclideanLin_single_eq_col, hcol_hi]; split_ifs <;> simp
  have hslice_le : ∀ᵐ z ∂γ,
      (∫ w, ‖q (Ψ (z, w)) - gaussianSubspaceCondExp ν P q (Ψ (z, w))‖ ^ 2 ∂γ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.val),
          ∫ w, ‖fderiv ℝ q (Ψ (z, w)) (WithLp.toLp 2 (V.col i))‖ ^ 2 ∂γ := by
    filter_upwards [hqΨ_sq_ae, hdqΨ_sq_ae] with z hz_q hz_dq
    have hgz_mem : MemLp (g_slice z) 2 γ :=
      (memLp_two_iff_integrable_sq_norm (hg_slice_cd z).continuous.aestronglyMeasurable).mpr hz_q
    have hdq_z_mem : MemLp (fun w ↦ ‖fderiv ℝ q (Ψ (z, w))‖) 2 γ := by
      have hmeas : Continuous (fun w ↦ ‖fderiv ℝ q (Ψ (z, w))‖) := by
        simp only [hΨ_eq]
        exact ((hq.continuous_fderiv one_ne_zero).comp
          (continuous_const.add L_hi.continuous)).norm
      refine (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).mpr ?_
      simpa only [norm_norm] using hz_dq
    have hdgz_mem : MemLp (fun w ↦ ‖fderiv ℝ (g_slice z) w‖) 2 γ := by
      refine (hdq_z_mem.const_mul ‖L_hi‖).mono'
        ((hg_slice_cd z).continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), hfderiv_slice, mul_comm]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have hpoinc := integral_norm_sub_mean_sq_le_stdGaussian (hg_slice_cd z) hgz_mem hdgz_mem
    have hlhs_z :
        (∫ w, ‖q (Ψ (z, w)) - gaussianSubspaceCondExp ν P q (Ψ (z, w))‖ ^ 2 ∂γ) =
          ∫ w, ‖g_slice z w - ∫ y, g_slice z y ∂γ‖ ^ 2 ∂γ := by
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only
      rw [show gaussianSubspaceCondExp ν P q (Ψ (z, w)) = ∫ y, g_slice z y ∂γ from
        gaussianSubspaceCondExp_resample_slice_eq hVVt hPV hq.continuous z w]
      simp only [g_slice, hΨ_eq]
    have hrhs_z :
        (∑ i : Fin d_M, ∫ w, ‖fderiv ℝ (g_slice z) w (EuclideanSpace.single i 1)‖ ^ 2 ∂γ) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.val),
            ∫ w, ‖fderiv ℝ q (Ψ (z, w)) (WithLp.toLp 2 (V.col i))‖ ^ 2 ∂γ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d_M ↦ r ≤ i.val)]
      have hzero :
          ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ ¬r ≤ i.val),
            ∫ w, ‖fderiv ℝ (g_slice z) w (EuclideanSpace.single i 1)‖ ^ 2 ∂γ = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hir : i.val < r := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
        have hsingle : L_hi (EuclideanSpace.single i 1) = 0 := by simp [hL_hi_single i, hir]
        simp_rw [hfderiv_slice, ContinuousLinearMap.comp_apply, hsingle,
          map_zero, norm_zero, sq, mul_zero, integral_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : ¬i.val < r := not_lt.mpr (Finset.mem_filter.mp hi).2
      have hsingle : L_hi (EuclideanSpace.single i 1) = WithLp.toLp 2 (V.col i) := by
        simp [hL_hi_single i, hir]
      simp_rw [hfderiv_slice, ContinuousLinearMap.comp_apply, hsingle]
    rw [hlhs_z, ← hrhs_z]; exact hpoinc
  have herr_mem : MemLp (fun m ↦ q m - gaussianSubspaceCondExp ν P q m) 2 ν :=
    hq_mem.sub (memLp_two_gaussianSubspaceCondExp hC hP hq_mem)
  have herr_int : Integrable (fun m ↦ ‖q m - gaussianSubspaceCondExp ν P q m‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm herr_mem.aestronglyMeasurable).mp herr_mem
  have herr_Ψ_int :
      Integrable (fun p ↦ ‖q (Ψ p) - gaussianSubspaceCondExp ν P q (Ψ p)‖ ^ 2) (γ.prod γ) :=
    hmp_Ψ.integrable_comp_of_integrable herr_int
  have hdir_int (i : Fin d_M) :
      Integrable (fun m ↦ ‖fderiv ℝ q m (WithLp.toLp 2 (V.col i))‖ ^ 2) ν := by
    let v_i : EuclideanSpace ℝ (Fin d_M) := WithLp.toLp 2 (V.col i)
    have hcont : Continuous (fun m ↦ ‖fderiv ℝ q m v_i‖ ^ 2) :=
      (((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm).pow 2
    refine (hdq_sq_int.const_mul (‖v_i‖ ^ 2)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun m ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm]
    exact (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2).trans_eq
      (mul_pow _ _ 2)
  have hdir_Ψ_int (i : Fin d_M) :
      Integrable (fun p ↦ ‖fderiv ℝ q (Ψ p) (WithLp.toLp 2 (V.col i))‖ ^ 2) (γ.prod γ) :=
    hmp_Ψ.integrable_comp_of_integrable (hdir_int i)
  have hlhs_fubini : ∫ m, ‖q m - gaussianSubspaceCondExp ν P q m‖ ^ 2 ∂ν =
      ∫ z, (∫ w, ‖q (Ψ (z, w)) - gaussianSubspaceCondExp ν P q (Ψ (z, w))‖ ^ 2 ∂γ) ∂γ := by
    rw [← integral_comp_measurePreserving hmp_Ψ herr_int.aestronglyMeasurable,
      integral_prod _ herr_Ψ_int]
  have hrhs_fubini : ∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.val),
        ∫ m, ‖fderiv ℝ q m (WithLp.toLp 2 (V.col i))‖ ^ 2 ∂ν =
      ∫ z, (∑ i ∈ Finset.univ.filter (fun i : Fin d_M ↦ r ≤ i.val),
        ∫ w, ‖fderiv ℝ q (Ψ (z, w)) (WithLp.toLp 2 (V.col i))‖ ^ 2 ∂γ) ∂γ := by
    rw [integral_finsetSum _ (fun i _ ↦ (hdir_Ψ_int i).integral_prod_left)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_comp_measurePreserving hmp_Ψ (hdir_int i).aestronglyMeasurable,
      integral_prod _ (hdir_Ψ_int i)]
  rw [hlhs_fubini, hrhs_fubini]
  exact integral_mono_ae herr_Ψ_int.integral_prod_left
    (integrable_finsetSum _ fun i _ ↦ (hdir_Ψ_int i).integral_prod_left) hslice_le

/-! ### 4. Non-Vacuity and Sharpness Benchmarks on `Fin 2` -/

/-- Non-vacuity benchmark on `Fin 2`: there exist a positive-semidefinite correlated covariance
matrix $C \in \mathbb{R}^{2 \times 2}$ and a non-trivial rank-$1$ projector $P$ that is
$C$-orthogonal (`IsCovOrthogonalProj C P`) yet Euclideanly oblique ($P^{\mathsf{T}} \ne P$). -/
theorem exists_oblique_isCovOrthogonalProj_fin_two :
    ∃ C P : Matrix (Fin 2) (Fin 2) ℝ,
      C.PosSemidef ∧ IsCovOrthogonalProj C P ∧ P ≠ 0 ∧ P ≠ 1 ∧ Pᵀ ≠ P := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  refine ⟨C, P, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [C, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  · rw [isCovOrthogonalProj_iff]
    constructor <;>
      · ext i j; fin_cases i <;> fin_cases j <;> simp [C, L, P, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h0; have h00 := congr_fun (congr_fun h0 0) 0; simp [P] at h00
  · intro h1; have h10 := congr_fun (congr_fun h1 1) 0; simp [P] at h10
  · intro hsymm; have h10 := congr_fun (congr_fun hsymm 0) 1; simp [P] at h10

/-- Negative benchmark on `Fin 2`: the standard Euclidean coordinate projector
$\mathrm{diag}(1, 0)$ fails to be $C$-orthogonal for a correlated positive-semidefinite covariance
matrix $C$ with nonzero off-diagonal entry. -/
theorem exists_not_isCovOrthogonalProj_diagonal_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      C.PosSemidef ∧ ¬IsCovOrthogonalProj C (Matrix.diagonal ![1, 0]) := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 1 else 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := L * Lᵀ
  refine ⟨C, ?_, ?_⟩
  · simpa only [C, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  · rw [isCovOrthogonalProj_iff]
    rintro ⟨_, hPC⟩
    have h01 := congr_fun (congr_fun hPC 0) 1
    simp [C, L, Matrix.mul_apply, Fin.sum_univ_two] at h01

end ActiveSubspace
