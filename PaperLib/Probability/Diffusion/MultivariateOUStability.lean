module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Probability.Diffusion.MultivariateOUStationary
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Invariant-Measure Uniqueness, Non-Hurwitz Instability, and Isotropic OU Laws

This module develops uniqueness and nonexistence criteria for invariant probability measures of the
multivariate affine Ornstein–Uhlenbeck transition kernel
$$\mathrm{d}X_t = (-M X_t + b)\,\mathrm{d}t + \sigma_0\,\mathrm{d}B_t$$
on `EuclideanSpace ℝ ι`, together with equilibrium-centered eigenvector growth bounds and exact
isotropic product-Gaussian specializations under standard Lean axioms.

## Main declarations
* `ProbabilityTheory.eq_multivariateOUStationaryMeasure_of_invariant`,
  `ProbabilityTheory.existsUnique_invariant_multivariateOUKernel`: uniqueness of the stationary
  Gaussian invariant probability measure for every step size $t > 0$ when $-M$ is Hurwitz stable.
* `ProbabilityTheory.sq_mul_le_trace_multivariateOUCov_of_not_isHurwitzStable`,
  `ProbabilityTheory.not_exists_invariant_multivariateOUKernel_of_not_isHurwitzStable`,
  `ProbabilityTheory.mul_sq_mul_le_trace_multivariateOUCov_of_orthonormal_left_kernel`: linear
  covariance-trace growth along unstable eigendirections and orthonormal left-kernel modes, and
  nonexistence of invariant probability measures when $-M$ fails to be Hurwitz stable and
  $\sigma_0 \ne 0$.
* `ProbabilityTheory.multivariateOUMean_eq_of_toEuclideanLin_eq`,
  `ProbabilityTheory.multivariateOUMean_add_eigenvector`,
  `ProbabilityTheory.norm_multivariateOUMean_add_eigenvector_ge`: equilibrium invariance and
  exponential divergence along eigenvectors without assuming invertibility of $M$.
* `ProbabilityTheory.multivariateOUStationaryMean_smul_one`,
  `ProbabilityTheory.multivariateOUStationaryCov_smul_one`,
  `ProbabilityTheory.integral_norm_sq_multivariateOUStationaryMeasure_smul_one`,
  `ProbabilityTheory.map_ofLp_multivariateGaussian_diagonal`,
  `ProbabilityTheory.map_slices_multivariateOUStationaryMeasure_smul_one`: closed-form isotropic
  scalar-drift stationary laws, product factorization of diagonal multivariate Gaussians, and
  row-slice independence under $M = \alpha I$.

## References

* Sriram Nagaraj, *Joint Lyapunov Certificates for K-Agent Generative AI Governance: Stochastic
  Stability, Emergent Ensemble Risk, and Zero-Knowledge Governance Attestation*,
  arXiv:2608.09087 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

section Helpers
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanCLM_exp_neg_smul (M : Matrix ι ι ℝ) (s : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • (-M))) =
      NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M) := by
  open scoped Matrix.Norms.L2Operator in
  let instRatMat : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let instRatCLM : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    .restrictScalars ℚ ℝ _
  have hmap := NormedSpace.map_exp (toEuclideanCLM (n := ι) (𝕜 := ℝ))
    (Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℝ)) (s • (-M))
  rw [map_smul, map_neg] at hmap
  rw [hmap, smul_neg, ← neg_smul]

private lemma multivariateOUPropagator_eq_exp (M : Matrix ι ι ℝ) (s : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    multivariateOUPropagator M s = NormedSpace.exp (s • (-M)) := by
  open scoped Matrix.Norms.L2Operator in
  refine (toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective ?_
  change toEuclideanCLM (𝕜 := ℝ) (multivariateOUPropagator M s) =
    toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • (-M)))
  rw [toEuclideanCLM_multivariateOUPropagator, toEuclideanCLM_exp_neg_smul]

private lemma adjoint_exp_neg_smul (M : Matrix ι ι ℝ) (s : ℝ) :
    (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint =
      toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • (-M)))ᵀ := by
  rw [← toEuclideanCLM_multivariateOUPropagator, multivariateOUPropagator_eq_exp,
    Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma adjoint_exp_neg_smul_ofLp (M : Matrix ι ι ℝ) (s : ℝ)
    (u : EuclideanSpace ℝ ι) :
    ((NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u).ofLp =
      NormedSpace.exp (s • (-M)ᵀ) *ᵥ u.ofLp := by
  rw [adjoint_exp_neg_smul, ← Matrix.exp_transpose, Matrix.transpose_smul,
    Matrix.ofLp_toEuclideanCLM]

private lemma charFun_bind_multivariateOUKernel (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (ν : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure ν]
    (ξ : EuclideanSpace ℝ ι) :
    let A := toEuclideanCLM (𝕜 := ℝ) M
    let E_t := NormedSpace.exp (-t • A)
    charFun (ν.bind (multivariateOUKernel M b σ₀ t)) ξ =
      Complex.exp (⟪ξ, multivariateOUMean M b t 0⟫_ℝ * Complex.I -
          (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp : ℝ) / 2) *
        charFun ν (E_t.adjoint ξ) := by
  intro A E_t
  let κ := multivariateOUKernel M b σ₀ t
  have hc0 : multivariateOUMean M b t 0 = ∫ u in (0 : ℝ)..t, NormedSpace.exp (-u • A) b := by
    rw [multivariateOUMean_apply, map_zero, zero_add]
  have hchar_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ Complex.exp (⟪z, ξ⟫_ℝ * Complex.I))
      (ν.bind κ) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun _ ↦ by simp [mul_comm])
  rw [charFun_apply, Measure.integral_bind (κ.measurable.aemeasurable) hchar_int]
  have hinner (y : EuclideanSpace ℝ ι) :
      ∫ z, Complex.exp (⟪z, ξ⟫_ℝ * Complex.I) ∂(κ y) =
        Complex.exp (⟪ξ, multivariateOUMean M b t 0⟫_ℝ * Complex.I -
            (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp : ℝ) / 2) *
          Complex.exp (⟪y, E_t.adjoint ξ⟫_ℝ * Complex.I) := by
    rw [← charFun_apply, multivariateOUKernel_of_nonneg M b σ₀ ht y,
      charFun_multivariateGaussian (posSemidef_multivariateOUCov M σ₀ t) ξ,
      multivariateOUMean_apply, ← hc0, inner_add_right, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm (E_t.adjoint ξ) y, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hinner]
  rw [integral_const_mul, ← charFun_apply]

private lemma invariant_nat_mul_of_invariant (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) {ν : Measure (EuclideanSpace ℝ ι)}
    (hinv : (multivariateOUKernel M b σ₀ t).Invariant ν) (n : ℕ) :
    (multivariateOUKernel M b σ₀ ((n : ℝ) * t)).Invariant ν := by
  induction n with
  | zero =>
    simp [Kernel.Invariant]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul,
      multivariateOUKernel_add M b σ₀ (mul_nonneg (Nat.cast_nonneg n) ht) ht]
    exact Kernel.Invariant.comp hinv ih

private lemma norm_charFun_le_of_invariant (M : Matrix ι ι ℝ) (b : EuclideanSpace ℝ ι)
    (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hinv : (multivariateOUKernel M b σ₀ t).Invariant ν) (ξ : EuclideanSpace ℝ ι) :
    ‖charFun ν ξ‖ ≤ Real.exp (-(ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) / 2) := by
  have hbind : charFun ν ξ = charFun (ν.bind (multivariateOUKernel M b σ₀ t)) ξ := by
    rw [hinv.def]
  rw [hbind, charFun_bind_multivariateOUKernel M b σ₀ ht ν ξ, norm_mul]
  have hnorm_char :
      ‖charFun ν ((NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ)‖ ≤ 1 :=
    norm_charFun_le_one _
  have hnorm_exp :
      ‖Complex.exp (⟪ξ, multivariateOUMean M b t 0⟫_ℝ * Complex.I -
          (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp : ℝ) / 2)‖ =
        Real.exp (-(ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) / 2) := by
    rw [Complex.norm_exp]
    simp [neg_div]
  calc
    ‖Complex.exp (⟪ξ, multivariateOUMean M b t 0⟫_ℝ * Complex.I -
          (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp : ℝ) / 2)‖ *
        ‖charFun ν ((NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M)).adjoint ξ)‖
      ≤ Real.exp (-(ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) / 2) * 1 :=
        mul_le_mul hnorm_exp.le hnorm_char (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-(ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ ξ.ofLp) / 2) := mul_one _

end Helpers

section InvarianceUniqueness
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Uniqueness of invariant probability measures under Hurwitz stability**: whenever $-M$ is
Hurwitz stable and $t > 0$, any probability measure invariant under the Ornstein–Uhlenbeck
transition kernel $P_t$ equals the stationary Gaussian measure $\pi = \mathcal{N}(\mu_\infty,
\Sigma_\infty)$. -/
theorem eq_multivariateOUStationaryMeasure_of_invariant
    {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    {t : ℝ} (ht : 0 < t) {ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure ν]
    (hinv : (multivariateOUKernel M b σ₀ t).Invariant ν) :
    ν = multivariateOUStationaryMeasure M b σ₀ := by
  apply Measure.ext_of_charFun
  ext ξ
  let A := toEuclideanCLM (𝕜 := ℝ) M
  have hnt : Tendsto (fun n : ℕ ↦ (n : ℝ) * t) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const ht
  have hadj_lim :
      Tendsto (fun n : ℕ ↦ (NormedSpace.exp (-((n : ℝ) * t) • A)).adjoint ξ) atTop (𝓝 0) := by
    have hcont : Continuous fun B : Matrix ι ι ℝ ↦ toEuclideanCLM (𝕜 := ℝ) Bᵀ ξ :=
      ((Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℝ)).comp
        (continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_apply i).comp (continuous_apply j))).clm_apply continuous_const
    have h0 : Tendsto (fun s : ℝ ↦ toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (s • (-M)))ᵀ ξ)
        atTop (𝓝 0) := by
      have hlim := hcont.continuousAt.tendsto.comp hM.tendsto_exp_smul_atTop_zero
      simpa only [Function.comp_def, Matrix.transpose_zero, map_zero, zero_apply] using hlim
    refine (h0.comp hnt).congr fun n ↦ ?_
    exact (congrFun (congrArg DFunLike.coe (adjoint_exp_neg_smul M ((n : ℝ) * t))) ξ).symm
  have hchar_tail :
      Tendsto (fun n : ℕ ↦ charFun ν ((NormedSpace.exp (-((n : ℝ) * t) • A)).adjoint ξ))
        atTop (𝓝 1) := by
    have hcont := continuous_charFun (μ := ν).continuousAt.tendsto.comp hadj_lim
    simpa [Function.comp_def, charFun_zero] using hcont
  have hmean_lim :
      Tendsto (fun n : ℕ ↦ multivariateOUMean M b ((n : ℝ) * t) 0) atTop
        (𝓝 (multivariateOUStationaryMean M b)) :=
    (tendsto_multivariateOUMean hM b 0).comp hnt
  have hcov_lim :
      Tendsto (fun n : ℕ ↦ multivariateOUCov M σ₀ ((n : ℝ) * t)) atTop
        (𝓝 (multivariateOUStationaryCov M σ₀)) :=
    (tendsto_multivariateOUCov hM σ₀).comp hnt
  have hinner_lim :
      Tendsto (fun n : ℕ ↦ ⟪ξ, multivariateOUMean M b ((n : ℝ) * t) 0⟫_ℝ) atTop
        (𝓝 ⟪ξ, multivariateOUStationaryMean M b⟫_ℝ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hmean_lim
  have hquad_lim :
      Tendsto (fun n : ℕ ↦ ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ ξ.ofLp) atTop
        (𝓝 (ξ.ofLp ⬝ᵥ multivariateOUStationaryCov M σ₀ *ᵥ ξ.ofLp)) := by
    have hcont : Continuous fun S : Matrix ι ι ℝ ↦ ξ.ofLp ⬝ᵥ S *ᵥ ξ.ofLp :=
      continuous_const.dotProduct
        ((continuous_id : Continuous fun S : Matrix ι ι ℝ ↦ S).matrix_mulVec continuous_const)
    exact hcont.continuousAt.tendsto.comp hcov_lim
  have hexp_lim :
      Tendsto
        (fun n : ℕ ↦
          Complex.exp (⟪ξ, multivariateOUMean M b ((n : ℝ) * t) 0⟫_ℝ * Complex.I -
              (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ ξ.ofLp : ℝ) / 2) *
            charFun ν ((NormedSpace.exp (-((n : ℝ) * t) • A)).adjoint ξ))
        atTop
        (𝓝 (Complex.exp (⟪ξ, multivariateOUStationaryMean M b⟫_ℝ * Complex.I -
            (ξ.ofLp ⬝ᵥ multivariateOUStationaryCov M σ₀ *ᵥ ξ.ofLp : ℝ) / 2) * 1)) := by
    refine Tendsto.mul ?_ hchar_tail
    refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hinner_lim).mul
      tendsto_const_nhds).sub
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hquad_lim).div_const 2)
  have hconst :
      (fun n : ℕ ↦
        Complex.exp (⟪ξ, multivariateOUMean M b ((n : ℝ) * t) 0⟫_ℝ * Complex.I -
            (ξ.ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ ξ.ofLp : ℝ) / 2) *
          charFun ν ((NormedSpace.exp (-((n : ℝ) * t) • A)).adjoint ξ)) =
        fun _ : ℕ ↦ charFun ν ξ := by
    funext n
    have hinv_n := invariant_nat_mul_of_invariant M b σ₀ ht.le hinv n
    have hbind : charFun ν ξ =
        charFun (ν.bind (multivariateOUKernel M b σ₀ ((n : ℝ) * t))) ξ := by
      rw [hinv_n.def]
    rw [hbind, charFun_bind_multivariateOUKernel M b σ₀ (mul_nonneg (Nat.cast_nonneg n) ht.le) ν ξ]
  rw [hconst] at hexp_lim
  have heq := tendsto_nhds_unique tendsto_const_nhds hexp_lim
  rw [mul_one] at heq
  rw [heq, multivariateOUStationaryMeasure_def,
    charFun_multivariateGaussian (posSemidef_multivariateOUStationaryCov M σ₀) ξ]

/-- **Existence and uniqueness of invariant probability measure**: when $-M$ is Hurwitz stable
and $t > 0$, there exists a unique probability measure invariant under
`multivariateOUKernel M b σ₀ t`, namely `multivariateOUStationaryMeasure M b σ₀`. -/
theorem existsUnique_invariant_multivariateOUKernel
    {M : Matrix ι ι ℝ} (hM : (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι) (σ₀ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∃! π : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure π ∧ (multivariateOUKernel M b σ₀ t).Invariant π :=
  ⟨multivariateOUStationaryMeasure M b σ₀,
    ⟨instIsProbabilityMeasureMultivariateOUStationaryMeasure M b σ₀,
      invariant_multivariateOUKernel hM b σ₀ ht.le⟩,
    fun _ ⟨hprob, hinv⟩ ↦ @eq_multivariateOUStationaryMeasure_of_invariant _ _ _ M hM b σ₀ t ht
      _ hprob hinv⟩

end InvarianceUniqueness

section NonHurwitzAndKernelBounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exp_smul_map_ofReal_mulVec_of_eigenvector (B : Matrix ι ι ℝ) {z : ℂ}
    {v : ι → ℂ} (hv : B.map (algebraMap ℝ ℂ) *ᵥ v = z • v) (s : ℝ) :
    (NormedSpace.exp (s • B)).map (algebraMap ℝ ℂ) *ᵥ v = Complex.exp (z * (s : ℂ)) • v := by
  let h : ℝ → ι → ℂ := fun u ↦
    (NormedSpace.exp ((-u) • B)).map (algebraMap ℝ ℂ) *ᵥ (Complex.exp (z * (u : ℂ)) • v)
  have hderiv (u : ℝ) (i : ι) : HasDerivAt (fun r : ℝ ↦ h r i) 0 u := by
    have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • B))
        (-(NormedSpace.exp ((-u) • B) * B)) u := by
      open scoped Matrix.Norms.L2Operator in
      let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
      have h1 := (hasDerivAt_exp_smul_const B (-u)).scomp u (hasDerivAt_neg u)
      refine h1.congr_deriv ?_
      simp
    have hL (j : ι) : HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp ((-r) • B) i j : ℂ))
        (-((NormedSpace.exp ((-u) • B) * B) i j : ℂ)) u := by
      open scoped Matrix.Norms.L2Operator in
      let entryC : Matrix ι ι ℝ →L[ℝ] ℂ :=
        Complex.ofRealCLM.comp ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap)
      have hcomp := entryC.hasFDerivAt.comp_hasDerivAt u hexp
      simpa only [Function.comp_def, entryC, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, LinearMap.coe_toContinuousLinearMap',
        Matrix.entryLinearMap_apply, map_neg] using hcomp
    have hR (j : ι) : HasDerivAt (fun r : ℝ ↦ Complex.exp (z * (r : ℂ)) * v j)
        ((z * Complex.exp (z * (u : ℂ))) * v j) u := by
      have harg : HasDerivAt (fun r : ℝ ↦ z * (r : ℂ)) z u := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul z
      have hcexp := harg.cexp
      refine (hcexp.mul_const (v j)).congr_deriv ?_
      ring
    have hsum : HasDerivAt (fun r : ℝ ↦ h r i)
        (∑ j : ι,
          (-((NormedSpace.exp ((-u) • B) * B) i j : ℂ) * (Complex.exp (z * (u : ℂ)) * v j) +
            (NormedSpace.exp ((-u) • B) i j : ℂ) * ((z * Complex.exp (z * (u : ℂ))) * v j)))
        u := by
      have hfun : (fun r : ℝ ↦ h r i) = fun r : ℝ ↦
          ∑ j : ι, (NormedSpace.exp ((-r) • B) i j : ℂ) * (Complex.exp (z * (r : ℂ)) * v j) := by
        ext r
        simp [h, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [hfun]
      exact HasDerivAt.fun_sum fun j _ ↦ (hL j).mul (hR j)
    refine hsum.congr_deriv ?_
    have hmul_B :
        ∑ j : ι, ((NormedSpace.exp ((-u) • B) * B) i j : ℂ) * v j =
          ∑ j : ι, (NormedSpace.exp ((-u) • B) i j : ℂ) * (z * v j) := by
      have hleft :
          ∑ j : ι, ((NormedSpace.exp ((-u) • B) * B) i j : ℂ) * v j =
            (((NormedSpace.exp ((-u) • B) * B).map (algebraMap ℝ ℂ)) *ᵥ v) i := by
        simp [Matrix.mulVec, dotProduct]
      have hright :
          ∑ j : ι, (NormedSpace.exp ((-u) • B) i j : ℂ) * (z * v j) =
            ((NormedSpace.exp ((-u) • B)).map (algebraMap ℝ ℂ) *ᵥ (z • v)) i := by
        simp [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [hleft, hright, Matrix.map_mul, ← Matrix.mulVec_mulVec, hv]
    calc
      ∑ j : ι,
          (-((NormedSpace.exp ((-u) • B) * B) i j : ℂ) * (Complex.exp (z * (u : ℂ)) * v j) +
            (NormedSpace.exp ((-u) • B) i j : ℂ) * ((z * Complex.exp (z * (u : ℂ))) * v j))
        = Complex.exp (z * (u : ℂ)) *
            (∑ j : ι, (NormedSpace.exp ((-u) • B) i j : ℂ) * (z * v j) -
              ∑ j : ι, ((NormedSpace.exp ((-u) • B) * B) i j : ℂ) * v j) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = 0 := by rw [hmul_B, sub_self, mul_zero]
  have hconst : h s = h 0 := by
    ext i
    exact is_const_of_deriv_eq_zero (fun u ↦ (hderiv u i).differentiableAt)
      (fun u ↦ (hderiv u i).deriv) s 0
  have h0 : h 0 = v := by
    simp [h]
  have hs : h s = v := hconst.trans h0
  have hexp_inv : NormedSpace.exp (s • B) * NormedSpace.exp ((-s) • B) = 1 := by
    rw [← Matrix.exp_add_of_commute (s • B) ((-s) • B)
      (((Commute.refl B).smul_left s).smul_right (-s)), ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc
    (NormedSpace.exp (s • B)).map (algebraMap ℝ ℂ) *ᵥ v
      = (NormedSpace.exp (s • B)).map (algebraMap ℝ ℂ) *ᵥ (h s) := by rw [hs]
    _ = ((NormedSpace.exp (s • B) * NormedSpace.exp ((-s) • B)).map (algebraMap ℝ ℂ)) *ᵥ
          (Complex.exp (z * (s : ℂ)) • v) := by
        dsimp only [h]
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
    _ = Complex.exp (z * (s : ℂ)) • v := by
        rw [hexp_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

private lemma exists_unstable_pair_of_not_isHurwitzStable {M : Matrix ι ι ℝ}
    (hnot : ¬ (-M).IsHurwitzStable) :
    ∃ (z : ℂ) (u₁ u₂ : EuclideanSpace ℝ ι),
      0 ≤ z.re ∧ 0 < ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 ∧
      ∀ s : ℝ,
        ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₁‖ ^ 2 +
            ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₂‖ ^ 2 =
          Real.exp (2 * z.re * s) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
  have hnotT : ¬ (-M)ᵀ.IsHurwitzStable := fun h ↦
    hnot ((Matrix.isHurwitzStable_transpose_iff (-M)).mp h)
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at hnotT
  push Not at hnotT
  obtain ⟨z, v, hv_ne, hv_eig, hz_re⟩ := hnotT
  let u₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).re)
  let u₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (v i).im)
  have hnorm_sum_eq : ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 = ∑ i : ι, Complex.normSq (v i) := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [u₁, u₂, Complex.normSq_apply, sq]
  have hnorm_pos : 0 < ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 := by
    rw [hnorm_sum_eq]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  refine ⟨z, u₁, u₂, hz_re, hnorm_pos, fun s ↦ ?_⟩
  have heig := exp_smul_map_ofReal_mulVec_of_eigenvector (-M)ᵀ hv_eig s
  have hre (i : ι) :
      ((NormedSpace.exp (s • (-M)ᵀ) *ᵥ u₁.ofLp) i : ℝ) =
        (((NormedSpace.exp (s • (-M)ᵀ)).map (algebraMap ℝ ℂ) *ᵥ v) i).re := by
    simp [Matrix.mulVec, dotProduct, u₁]
  have him (i : ι) :
      ((NormedSpace.exp (s • (-M)ᵀ) *ᵥ u₂.ofLp) i : ℝ) =
        (((NormedSpace.exp (s • (-M)ᵀ)).map (algebraMap ℝ ℂ) *ᵥ v) i).im := by
    simp [Matrix.mulVec, dotProduct, u₂]
  have hadj₁ := adjoint_exp_neg_smul_ofLp M s u₁
  have hadj₂ := adjoint_exp_neg_smul_ofLp M s u₂
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  have hterm (i : ι) :
      ((NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₁) i ^ 2 +
          ((NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₂) i ^ 2 =
        Complex.normSq (Complex.exp (z * (s : ℂ)) * v i) := by
    have h1 : ((NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₁) i =
        (Complex.exp (z * (s : ℂ)) * v i).re := by
      have hcoord := congrFun hadj₁ i
      change ((NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₁) i = _ at hcoord
      rw [hcoord, hre i]
      exact congrArg Complex.re (congrFun heig i)
    have h2 : ((NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₂) i =
        (Complex.exp (z * (s : ℂ)) * v i).im := by
      have hcoord := congrFun hadj₂ i
      change ((NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₂) i = _ at hcoord
      rw [hcoord, him i]
      exact congrArg Complex.im (congrFun heig i)
    rw [h1, h2, Complex.normSq_apply, sq, sq]
  simp_rw [hterm, Complex.normSq_mul, ← Finset.mul_sum, ← hnorm_sum_eq]
  congr 1
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have hre_mul : (z * (s : ℂ)).re = z.re * s := by simp
  rw [hre_mul, ← Real.exp_natCast_mul, show (2 : ℕ) * (z.re * s) = 2 * z.re * s by
    push_cast; ring]

private lemma dotProduct_mulVec_eq_sum_eigenvalues {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (u : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ S *ᵥ u.ofLp =
      ∑ i : ι, hS.isHermitian.eigenvalues i * ⟪hS.isHermitian.eigenvectorBasis i, u⟫_ℝ ^ 2 := by
  let hH := hS.isHermitian
  let b := hH.eigenvectorBasis
  have hu : u = ∑ i : ι, ⟪b i, u⟫_ℝ • b i := (b.sum_repr' u).symm
  have hSb (i : ι) : S.toEuclideanLin (b i) = (hH.eigenvalues i) • b i := by
    ext j
    exact congrFun (hH.mulVec_eigenvectorBasis i) j
  have hSu : S.toEuclideanLin u = ∑ i : ι, (⟪b i, u⟫_ℝ * hH.eigenvalues i) • b i := by
    conv_lhs => rw [hu]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hSb i, smul_smul]
  have hinner : u.ofLp ⬝ᵥ S *ᵥ u.ofLp = ⟪u, S.toEuclideanLin u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rfl
  rw [hinner, hSu]
  nth_rw 1 [hu]
  rw [b.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [starRingEnd_apply, star_trivial]
  ring

omit [DecidableEq ι] in
private lemma dotProduct_mulVec_le_trace_mul_norm_sq {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (u : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ S *ᵥ u.ofLp ≤ S.trace * ‖u‖ ^ 2 := by
  classical
  let hH := hS.isHermitian
  let b := hH.eigenvectorBasis
  rw [dotProduct_mulVec_eq_sum_eigenvalues hS u, hH.trace_eq_sum_eigenvalues, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs : ⟪b i, u⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 : |⟪b i, u⟫_ℝ| ≤ ‖b i‖ * ‖u‖ := abs_real_inner_le_norm (b i) u
    rw [b.orthonormal.norm_eq_one i, one_mul] at h1
    simpa [sq_abs] using sq_le_sq₀ (abs_nonneg _) (norm_nonneg u) |>.mpr h1
  exact mul_le_mul_of_nonneg_left hcs (hS.eigenvalues_nonneg i)

omit [DecidableEq ι] in
private lemma sum_dotProduct_mulVec_le_trace_of_orthonormal {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {m : ℕ} {w : Fin m → EuclideanSpace ℝ ι} (hw : Orthonormal ℝ w) :
    ∑ r : Fin m, (w r).ofLp ⬝ᵥ S *ᵥ (w r).ofLp ≤ S.trace := by
  classical
  let hH := hS.isHermitian
  simp_rw [dotProduct_mulVec_eq_sum_eigenvalues hS]
  rw [Finset.sum_comm, hH.trace_eq_sum_eigenvalues]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  have hbessel : ∑ r : Fin m, ⟪hH.eigenvectorBasis i, w r⟫_ℝ ^ 2 ≤ 1 := by
    have h := hw.sum_inner_products_le (hH.eigenvectorBasis i) (s := Finset.univ)
    rw [hH.eigenvectorBasis.orthonormal.norm_eq_one i, one_pow] at h
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using h
  simpa using mul_le_mul_of_nonneg_left hbessel (hS.eigenvalues_nonneg i)

private lemma sq_mul_norm_sq_le_dotProduct_cov_unstable {M : Matrix ι ι ℝ}
    (hnot : ¬ (-M).IsHurwitzStable) :
    ∃ u₁ u₂ : EuclideanSpace ℝ ι, 0 < ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 ∧
      ∀ (σ₀ : ℝ) {t : ℝ}, 0 ≤ t →
        σ₀ ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * t ≤
          u₁.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ u₁.ofLp +
            u₂.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ u₂.ofLp := by
  obtain ⟨z, u₁, u₂, hz_re, hpos, hnorm⟩ := exists_unstable_pair_of_not_isHurwitzStable hnot
  refine ⟨u₁, u₂, hpos, fun σ₀ t ht ↦ ?_⟩
  let instRat : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    .restrictScalars ℚ ℝ _
  rw [dotProduct_multivariateOUCov_mulVec M σ₀ ht u₁,
    dotProduct_multivariateOUCov_mulVec M σ₀ ht u₂, ← mul_add]
  have hcont₁ : Continuous fun s : ℝ ↦
      ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₁‖ ^ 2 := by
    have hop : Continuous fun s : ℝ ↦
        (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₁ :=
      (ContinuousLinearMap.adjoint.continuous.comp
        (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const))).clm_apply
        continuous_const
    exact (hop.norm).pow 2
  have hcont₂ : Continuous fun s : ℝ ↦
      ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₂‖ ^ 2 := by
    have hop : Continuous fun s : ℝ ↦
        (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₂ :=
      (ContinuousLinearMap.adjoint.continuous.comp
        (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const))).clm_apply
        continuous_const
    exact (hop.norm).pow 2
  rw [← intervalIntegral.integral_add (hcont₁.intervalIntegrable 0 t)
    (hcont₂.intervalIntegrable 0 t)]
  have hmono :
      (∫ _s in (0 : ℝ)..t, ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) ≤
        ∫ s in (0 : ℝ)..t,
          ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₁‖ ^ 2 +
            ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint u₂‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on ht (intervalIntegrable_const)
      ((hcont₁.add hcont₂).intervalIntegrable 0 t) fun s hs ↦ ?_
    rw [hnorm s]
    have hexp : 1 ≤ Real.exp (2 * z.re * s) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hz_re) hs.1)
    simpa using mul_le_mul_of_nonneg_right hexp hpos.le
  have hconst : ∫ _s in (0 : ℝ)..t, (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) = (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * t := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [hconst] at hmono
  calc
    σ₀ ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * t
      = σ₀ ^ 2 * ((‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * t) := by ring
    _ ≤ σ₀ ^ 2 * _ := mul_le_mul_of_nonneg_left hmono (sq_nonneg σ₀)

/-- **Linear trace growth under non-Hurwitz drift**: whenever $-M$ fails to be Hurwitz stable,
the finite-horizon Ornstein–Uhlenbeck covariance trace grows at least linearly in time:
$\sigma_0^2 t \le \mathrm{tr}(\Sigma_t)$ for all $t \ge 0$. -/
theorem sq_mul_le_trace_multivariateOUCov_of_not_isHurwitzStable
    {M : Matrix ι ι ℝ} (hnot : ¬ (-M).IsHurwitzStable) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    σ₀ ^ 2 * t ≤ (multivariateOUCov M σ₀ t).trace := by
  obtain ⟨u₁, u₂, hpos, hcov⟩ := sq_mul_norm_sq_le_dotProduct_cov_unstable hnot
  have hS := posSemidef_multivariateOUCov M σ₀ t
  have hbound :
      σ₀ ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * t ≤
        (multivariateOUCov M σ₀ t).trace * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    calc
      σ₀ ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * t
        ≤ u₁.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ u₁.ofLp +
            u₂.ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ u₂.ofLp := hcov σ₀ ht
      _ ≤ (multivariateOUCov M σ₀ t).trace * ‖u₁‖ ^ 2 +
            (multivariateOUCov M σ₀ t).trace * ‖u₂‖ ^ 2 :=
          add_le_add (dotProduct_mulVec_le_trace_mul_norm_sq hS u₁)
            (dotProduct_mulVec_le_trace_mul_norm_sq hS u₂)
      _ = (multivariateOUCov M σ₀ t).trace * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by ring
  have hmul : (σ₀ ^ 2 * t) * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) ≤
      (multivariateOUCov M σ₀ t).trace * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
    linarith [hbound]
  exact le_of_mul_le_mul_right hmul hpos

/-- **Nonexistence of invariant probability measures under non-Hurwitz drift**: if $-M$ is not
Hurwitz stable, $\sigma_0 \ne 0$, and $t > 0$, then `multivariateOUKernel M b σ₀ t` admits no
invariant probability measure. -/
theorem not_exists_invariant_multivariateOUKernel_of_not_isHurwitzStable
    {M : Matrix ι ι ℝ} (hnot : ¬ (-M).IsHurwitzStable) (b : EuclideanSpace ℝ ι)
    {σ₀ : ℝ} (hσ : σ₀ ≠ 0) {t : ℝ} (ht : 0 < t) :
    ¬ ∃ ν : Measure (EuclideanSpace ℝ ι),
      IsProbabilityMeasure ν ∧ (multivariateOUKernel M b σ₀ t).Invariant ν := by
  rintro ⟨ν, _, hinv⟩
  obtain ⟨u₁, u₂, hpos, hcov⟩ := sq_mul_norm_sq_le_dotProduct_cov_unstable hnot
  have hvanish : ∀ r : ℝ, 0 < r → ‖charFun ν (r • u₁)‖ * ‖charFun ν (r • u₂)‖ = 0 := by
    intro r hr
    let c : ℝ := (r ^ 2 / 2) * σ₀ ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * t
    have hc : 0 < c := by
      have hσ2 : 0 < σ₀ ^ 2 := sq_pos_of_ne_zero hσ
      positivity
    have hbound (n : ℕ) :
        ‖charFun ν (r • u₁)‖ * ‖charFun ν (r • u₂)‖ ≤ Real.exp (-c * (n : ℝ)) := by
      have hinv_n := invariant_nat_mul_of_invariant M b σ₀ ht.le hinv n
      have hnt : 0 ≤ (n : ℝ) * t := mul_nonneg (Nat.cast_nonneg n) ht.le
      have h1 := norm_charFun_le_of_invariant M b σ₀ hnt hinv_n (r • u₁)
      have h2 := norm_charFun_le_of_invariant M b σ₀ hnt hinv_n (r • u₂)
      have hq₁ : (r • u₁).ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ (r • u₁).ofLp =
          r ^ 2 * (u₁.ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ u₁.ofLp) := by
        simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have hq₂ : (r • u₂).ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ (r • u₂).ofLp =
          r ^ 2 * (u₂.ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ u₂.ofLp) := by
        simp [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      calc
        ‖charFun ν (r • u₁)‖ * ‖charFun ν (r • u₂)‖
          ≤ Real.exp (-((r • u₁).ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ
              (r • u₁).ofLp) / 2) *
            Real.exp (-((r • u₂).ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ
              (r • u₂).ofLp) / 2) :=
            mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (-(r ^ 2 / 2) *
              (u₁.ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ u₁.ofLp +
                u₂.ofLp ⬝ᵥ multivariateOUCov M σ₀ ((n : ℝ) * t) *ᵥ u₂.ofLp)) := by
            rw [← Real.exp_add, hq₁, hq₂]; congr 1; ring
        _ ≤ Real.exp (-(r ^ 2 / 2) * (σ₀ ^ 2 * (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) * ((n : ℝ) * t))) := by
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_left (hcov σ₀ hnt) (by positivity : 0 ≤ r ^ 2 / 2)
            linarith
        _ = Real.exp (-c * (n : ℝ)) := by congr 1; dsimp [c]; ring
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ ↦ -c * (n : ℝ)) atTop atBot :=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
      exact Real.tendsto_exp_atBot.comp harg
    have hle : ‖charFun ν (r • u₁)‖ * ‖charFun ν (r • u₂)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
    exact le_antisymm hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hcont : Continuous fun r : ℝ ↦ ‖charFun ν (r • u₁)‖ * ‖charFun ν (r • u₂)‖ :=
    ((continuous_charFun (μ := ν).comp (continuous_id.smul continuous_const)).norm).mul
      ((continuous_charFun (μ := ν).comp (continuous_id.smul continuous_const)).norm)
  have htend_val :
      Tendsto (fun r : ℝ ↦ ‖charFun ν (r • u₁)‖ * ‖charFun ν (r • u₂)‖) (𝓝[>] (0 : ℝ))
        (𝓝 (‖charFun ν 0‖ * ‖charFun ν 0‖)) := by
    have h : Tendsto (fun r : ℝ ↦ ‖charFun ν (r • u₁)‖ * ‖charFun ν (r • u₂)‖) (𝓝[>] (0 : ℝ))
        (𝓝 (‖charFun ν ((0 : ℝ) • u₁)‖ * ‖charFun ν ((0 : ℝ) • u₂)‖)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using h
  have htend_zero :
      Tendsto (fun r : ℝ ↦ ‖charFun ν (r • u₁)‖ * ‖charFun ν (r • u₂)‖) (𝓝[>] (0 : ℝ))
        (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall fun r hr ↦ (hvanish r hr).symm))
  have h01 : ‖charFun ν 0‖ * ‖charFun ν 0‖ = 0 := tendsto_nhds_unique htend_val htend_zero
  simp [charFun_zero] at h01

/-- **Orthonormal left-kernel variance lower bound**: if $w_0, \dots, w_{m-1} \in \mathbb{R}^\iota$
are orthonormal vectors satisfying $M^{\mathsf{T}} w_r = 0$, then
$m \sigma_0^2 t \le \mathrm{tr}(\Sigma_t)$ for all $t \ge 0$. -/
theorem mul_sq_mul_le_trace_multivariateOUCov_of_orthonormal_left_kernel
    {M : Matrix ι ι ℝ} {m : ℕ} (w : Fin m → EuclideanSpace ℝ ι)
    (hw_norm : ∀ r, ‖w r‖ = 1) (hw_orth : ∀ r s, r ≠ s → ⟪w r, w s⟫_ℝ = 0)
    (hw_ker : ∀ r, Mᵀ *ᵥ (w r).ofLp = 0) (σ₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (m : ℝ) * (σ₀ ^ 2 * t) ≤ (multivariateOUCov M σ₀ t).trace := by
  have hw : Orthonormal ℝ w := ⟨hw_norm, fun _ _ h ↦ hw_orth _ _ h⟩
  have hfix (r : Fin m) (s : ℝ) :
      (NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint (w r) = w r := by
    ext i
    have hadj := adjoint_exp_neg_smul_ofLp M s (w r)
    have hderiv (u : ℝ) (j : ι) :
        HasDerivAt (fun τ : ℝ ↦ (NormedSpace.exp (τ • (-M)ᵀ) *ᵥ (w r).ofLp) j) 0 u := by
      open scoped Matrix.Norms.L2Operator in
      let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
      have hexp := hasDerivAt_exp_smul_const (-M)ᵀ u
      let L : Matrix ι ι ℝ →L[ℝ] ℝ :=
        { toFun := fun A ↦ (A *ᵥ (w r).ofLp) j
          map_add' := fun A B ↦ by rw [Matrix.add_mulVec, Pi.add_apply]
          map_smul' := fun c A ↦ by rw [Matrix.smul_mulVec, Pi.smul_apply, RingHom.id_apply]
          cont := (continuous_apply j).comp (continuous_id.matrix_mulVec continuous_const) }
      have hcomp := L.hasFDerivAt.comp_hasDerivAt u hexp
      refine hcomp.congr_deriv ?_
      change ((NormedSpace.exp (u • (-M)ᵀ) * (-M)ᵀ) *ᵥ (w r).ofLp) j = 0
      rw [← Matrix.mulVec_mulVec, Matrix.transpose_neg, Matrix.neg_mulVec, hw_ker r,
        neg_zero, Matrix.mulVec_zero, Pi.zero_apply]
    have hconst : NormedSpace.exp (s • (-M)ᵀ) *ᵥ (w r).ofLp = (w r).ofLp := by
      ext j
      have hc := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u j).differentiableAt)
        (fun u ↦ (hderiv u j).deriv) s 0
      simpa using hc
    have hcoord := congrFun (hadj.trans hconst) i
    simpa using hcoord
  have hquad (r : Fin m) :
      (w r).ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ (w r).ofLp = σ₀ ^ 2 * t := by
    rw [dotProduct_multivariateOUCov_mulVec M σ₀ ht (w r)]
    have hint : ∀ s : ℝ,
        ‖(NormedSpace.exp (-s • toEuclideanCLM (𝕜 := ℝ) M)).adjoint (w r)‖ ^ 2 = 1 := fun s ↦ by
      rw [hfix r s, hw_norm r, one_pow]
    simp_rw [hint]
    simp
  have hsum :
      ∑ r : Fin m, (w r).ofLp ⬝ᵥ multivariateOUCov M σ₀ t *ᵥ (w r).ofLp =
        (m : ℝ) * (σ₀ ^ 2 * t) := by
    simp [hquad]
  rw [← hsum]
  exact sum_dotProduct_mulVec_le_trace_of_orthonormal (posSemidef_multivariateOUCov M σ₀ t) hw

end NonHurwitzAndKernelBounds

section EquilibriumAndEigenvectorGrowth
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exp_neg_smul_eigenvector {M : Matrix ι ι ℝ} {v : EuclideanSpace ℝ ι} {lam : ℝ}
    (hv : M.toEuclideanLin v = (-lam) • v) (t : ℝ) :
    NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) v = Real.exp (lam * t) • v := by
  let A := toEuclideanCLM (𝕜 := ℝ) M
  let instRat : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    .restrictScalars ℚ ℝ _
  let g : ℝ → EuclideanSpace ℝ ι := fun s ↦
    Real.exp (-lam * s) • NormedSpace.exp (-s • A) v
  have hvA : A v = (-lam) • v := by
    rw [toEuclideanCLM_apply]
    exact hv
  have hg_deriv (s : ℝ) : HasDerivAt g 0 s := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-lam * u))
        (-lam * Real.exp (-lam * s)) s := by
      have harg : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam)
      simpa [mul_comm] using harg.exp
    have h2 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • A) v)
        (lam • NormedSpace.exp (-s • A) v) s := by
      have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
          (NormedSpace.exp (s • (-A)) * (-A)) s :=
        hasDerivAt_exp_smul_const (-A) s
      have hvec : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • A) v)
          ((NormedSpace.exp (-s • A) * (-A)) v) s := by
        simpa only [smul_neg, ← neg_smul, map_zero, add_zero] using
          hexp.clm_apply (hasDerivAt_const s v)
      refine hvec.congr_deriv ?_
      change NormedSpace.exp (-s • A) (-A v) = lam • NormedSpace.exp (-s • A) v
      rw [hvA, ← neg_smul, neg_neg, map_smul]
    refine (h1.smul h2).congr_deriv ?_
    rw [smul_smul, ← add_smul, show Real.exp (-lam * s) * lam +
      -lam * Real.exp (-lam * s) = 0 by ring, zero_smul]
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have h0 : g 0 = v := by simp [g]
  have ht_eq : Real.exp (-lam * t) • NormedSpace.exp (-t • A) v = v := hg_const.trans h0
  calc
    NormedSpace.exp (-t • A) v
      = (Real.exp (lam * t) * Real.exp (-lam * t)) • NormedSpace.exp (-t • A) v := by
        rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero, one_smul]
    _ = Real.exp (lam * t) • (Real.exp (-lam * t) • NormedSpace.exp (-t • A) v) := by
        rw [smul_smul]
    _ = Real.exp (lam * t) • v := by rw [ht_eq]

/-- **Equilibrium invariance without invertibility**: whenever $M w_{\mathrm{eq}} = b$, the
deterministic Ornstein–Uhlenbeck mean flow satisfies $m(t, w_{\mathrm{eq}}) = w_{\mathrm{eq}}$ for
all $t \in \mathbb{R}$. -/
theorem multivariateOUMean_eq_of_toEuclideanLin_eq
    {M : Matrix ι ι ℝ} {b w_eq : EuclideanSpace ℝ ι}
    (hweq : M.toEuclideanLin w_eq = b) (t : ℝ) :
    multivariateOUMean M b t w_eq = w_eq := by
  let A := toEuclideanCLM (𝕜 := ℝ) M
  let instRat : NormedAlgebra ℚ (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    .restrictScalars ℚ ℝ _
  have hb : A w_eq = b := by
    rw [toEuclideanCLM_apply]
    exact hweq
  have hc : Continuous fun s : ℝ ↦ NormedSpace.exp (-s • A) b :=
    (NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)).clm_apply
      continuous_const
  have hd (s : ℝ) :
      HasDerivAt (fun u : ℝ ↦ -NormedSpace.exp (-u • A) w_eq) (NormedSpace.exp (-s • A) b) s := by
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-A)))
        (NormedSpace.exp (s • (-A)) * (-A)) s :=
      hasDerivAt_exp_smul_const (-A) s
    have hvec : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • A) w_eq)
        ((NormedSpace.exp (-s • A) * (-A)) w_eq) s := by
      simpa only [smul_neg, ← neg_smul, map_zero, add_zero] using
        hexp.clm_apply (hasDerivAt_const s w_eq)
    refine hvec.neg.congr_deriv ?_
    change -(NormedSpace.exp (-s • A) (-A w_eq)) = NormedSpace.exp (-s • A) b
    rw [map_neg, neg_neg, hb]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hc.intervalIntegrable 0 t)
  rw [neg_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self, sub_neg_eq_add,
    add_comm, ← sub_eq_add_neg] at hftc
  rw [multivariateOUMean_apply]
  change NormedSpace.exp (-t • A) w_eq + ∫ s in (0 : ℝ)..t, NormedSpace.exp (-s • A) b = w_eq
  rw [hftc]
  abel

/-- **Exact affine evolution along an eigenvector**: if $M w_{\mathrm{eq}} = b$ and
$M v = (-\lambda) v$, then $m(t, w_{\mathrm{eq}} + c v) = w_{\mathrm{eq}} + c e^{\lambda t} v$ for
all $c, t \in \mathbb{R}$. -/
theorem multivariateOUMean_add_eigenvector
    {M : Matrix ι ι ℝ} {b w_eq v : EuclideanSpace ℝ ι} {lam : ℝ}
    (hweq : M.toEuclideanLin w_eq = b) (hv : M.toEuclideanLin v = (-lam) • v) (c t : ℝ) :
    multivariateOUMean M b t (w_eq + c • v) = w_eq + (c * Real.exp (lam * t)) • v := by
  rw [multivariateOUMean_apply, map_add, map_smul, add_assoc, add_comm
      (c • NormedSpace.exp (-t • toEuclideanCLM (𝕜 := ℝ) M) v), ← add_assoc,
    ← multivariateOUMean_apply, multivariateOUMean_eq_of_toEuclideanLin_eq hweq t,
    exp_neg_smul_eigenvector hv t, smul_smul]

/-- **Norm lower bound along an unstable or neutral eigenvector**: if $M w_{\mathrm{eq}} = b$,
$M v = (-\lambda) v$, $0 \le c \langle w_{\mathrm{eq}}, v \rangle$, and $0 \le t$, then
$|c| e^{\lambda t} \lVert v \rVert \le \lVert m(t, w_{\mathrm{eq}} + c v) \rVert$. -/
theorem norm_multivariateOUMean_add_eigenvector_ge
    {M : Matrix ι ι ℝ} {b w_eq v : EuclideanSpace ℝ ι} {lam : ℝ}
    (hweq : M.toEuclideanLin w_eq = b) (hv : M.toEuclideanLin v = (-lam) • v)
    {c t : ℝ} (hcw : 0 ≤ c * ⟪w_eq, v⟫_ℝ) (_ht : 0 ≤ t) :
    |c| * Real.exp (lam * t) * ‖v‖ ≤ ‖multivariateOUMean M b t (w_eq + c • v)‖ := by
  rw [multivariateOUMean_add_eigenvector hweq hv c t]
  have hsq :
      (|c| * Real.exp (lam * t) * ‖v‖) ^ 2 ≤ ‖w_eq + (c * Real.exp (lam * t)) • v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hinner : 0 ≤ 2 * ((c * Real.exp (lam * t)) * ⟪w_eq, v⟫_ℝ) := by
      have hmul : (c * Real.exp (lam * t)) * ⟪w_eq, v⟫_ℝ = Real.exp (lam * t) * (c * ⟪w_eq, v⟫_ℝ) :=
        by ring
      rw [hmul]
      exact mul_nonneg zero_le_two (mul_nonneg (Real.exp_pos _).le hcw)
    have hsq0 : 0 ≤ ‖w_eq‖ ^ 2 := sq_nonneg _
    nlinarith [show (|c| * Real.exp (lam * t) * ‖v‖) ^ 2 =
        (|c| * Real.exp (lam * t) * ‖v‖) ^ 2 by rfl]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

end EquilibriumAndEigenvectorGrowth

section IsotropicAndProductGaussian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Isotropic stationary mean**: when $M = \alpha I$ with $\alpha \ne 0$, the stationary mean
equals $\alpha^{-1} b$. -/
theorem multivariateOUStationaryMean_smul_one
    {α : ℝ} (hα : α ≠ 0) (b : EuclideanSpace ℝ ι) :
    multivariateOUStationaryMean (α • (1 : Matrix ι ι ℝ)) b = α⁻¹ • b := by
  have hinv : (α • (1 : Matrix ι ι ℝ))⁻¹ = α⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hα, one_smul]
  rw [multivariateOUStationaryMean_def, hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- **Isotropic stationary covariance**: when $M = \alpha I$ with $\alpha > 0$, the stationary
covariance equals $\frac{\sigma_0^2}{2\alpha} I$. -/
theorem multivariateOUStationaryCov_smul_one
    {α : ℝ} (hα : 0 < α) (σ₀ : ℝ) :
    multivariateOUStationaryCov (α • (1 : Matrix ι ι ℝ)) σ₀ =
      (σ₀ ^ 2 / (2 * α)) • (1 : Matrix ι ι ℝ) := by
  by_cases hne : Nonempty ι
  · have hM : (-(α • (1 : Matrix ι ι ℝ))).IsHurwitzStable := by
      rw [← neg_smul, Matrix.isHurwitzStable_smul_one_iff]
      linarith
    symm
    refine eq_multivariateOUStationaryCov_of_mul_add_mul_transpose_eq hM ?_
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, ← add_smul]
    congr 1; field_simp; ring
  · ext i
    exact absurd ⟨i⟩ hne

/-- **Isotropic stationary second moment**: when $M = \alpha I$ with $\alpha > 0$ and $b = 0$,
$\int \lVert y \rVert^2\,\mathrm{d}\pi(y) = |\iota| \frac{\sigma_0^2}{2\alpha}$. -/
theorem integral_norm_sq_multivariateOUStationaryMeasure_smul_one
    {α : ℝ} (hα : 0 < α) (σ₀ : ℝ) :
    ∫ y, ‖y‖ ^ 2 ∂(multivariateOUStationaryMeasure (α • (1 : Matrix ι ι ℝ)) 0 σ₀) =
      (Fintype.card ι : ℝ) * (σ₀ ^ 2 / (2 * α)) := by
  rw [integral_norm_sq_multivariateOUStationaryMeasure, multivariateOUStationaryMean_zero,
    norm_zero, zero_pow two_ne_zero, zero_add, multivariateOUStationaryCov_smul_one hα,
    Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm]

/-- **Product factorization of diagonal multivariate Gaussians**: for $m \in \mathbb{R}^\iota$ and
$d : \iota \to [0, \infty)$, pushing `multivariateGaussian m (Matrix.diagonal d)` forward along
`WithLp.ofLp` yields the product measure $\bigotimes_{i \in \iota} \mathcal{N}(m_i, d_i)$. -/
theorem map_ofLp_multivariateGaussian_diagonal
    (m : EuclideanSpace ℝ ι) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (multivariateGaussian m (Matrix.diagonal d)).map WithLp.ofLp =
      Measure.pi fun i ↦ gaussianReal (m.ofLp i) (d i).toNNReal := by
  let ν : Measure (ι → ℝ) := (multivariateGaussian m (Matrix.diagonal d)).map WithLp.ofLp
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine (charFun_eq_pi_iff).mp fun t ↦ ?_
  have hmap : ν.map (WithLp.toLp 2) = multivariateGaussian m (Matrix.diagonal d) := by
    dsimp [ν]
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      show (WithLp.toLp 2 ∘ WithLp.ofLp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = id by
        funext x; rfl,
      Measure.map_id]
  have hdiag : (Matrix.diagonal d).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hd
  rw [hmap, charFun_multivariateGaussian hdiag t]
  simp_rw [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have hlin : (⟪t, m⟫_ℝ : ℂ) * Complex.I = ∑ i : ι, (t i : ℂ) * (m.ofLp i : ℂ) * Complex.I := by
    rw [PiLp.inner_apply]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hquad :
      ((t.ofLp ⬝ᵥ Matrix.diagonal d *ᵥ t.ofLp : ℝ) : ℂ) / 2 =
        ∑ i : ι, (((d i).toNNReal : ℂ) * (t i : ℂ) ^ 2 / 2) := by
    have hdot : t.ofLp ⬝ᵥ Matrix.diagonal d *ᵥ t.ofLp = ∑ i : ι, d i * (t i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change t i * (d i * t i) = d i * t i ^ 2
      ring
    rw [hdot]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.coe_toNNReal (d i) (hd i)]
  rw [hlin, hquad, ← Finset.sum_sub_distrib]

/-- **Product factorization of row slices under isotropic drift**: on $\kappa \times \delta$, for
$\alpha > 0$ and $b = 0$, the row-slice pushforward of the stationary Ornstein–Uhlenbeck measure for
$\alpha I_{\kappa \times \delta}$ equals the $\kappa$-fold product measure of the stationary
Ornstein–Uhlenbeck measure for $\alpha I_\delta$. -/
theorem map_slices_multivariateOUStationaryMeasure_smul_one
    {κ δ : Type*} [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]
    {α : ℝ} (hα : 0 < α) (σ₀ : ℝ) :
    (multivariateOUStationaryMeasure
        (α • (1 : Matrix (κ × δ) (κ × δ) ℝ)) 0 σ₀).map
        (fun w k ↦ WithLp.toLp 2 (fun i ↦ w.ofLp (k, i))) =
      Measure.pi fun _ : κ ↦
        multivariateOUStationaryMeasure (α • (1 : Matrix δ δ ℝ)) 0 σ₀ := by
  let slice : EuclideanSpace ℝ (κ × δ) → κ → EuclideanSpace ℝ δ :=
    fun w k ↦ WithLp.toLp 2 (fun i ↦ w.ofLp (k, i))
  have hslice_meas : Measurable slice := by
    rw [measurable_pi_iff]
    intro k
    exact (PiLp.continuous_toLp 2 (fun _ : δ ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ (PiLp.continuous_apply 2 _ (k, i)).measurable)
  let ν : Measure (κ → EuclideanSpace ℝ δ) :=
    (multivariateOUStationaryMeasure (α • (1 : Matrix (κ × δ) (κ × δ) ℝ)) 0 σ₀).map slice
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hslice_meas.aemeasurable).mpr inferInstance
  refine (charFun_eq_pi_iff).mp fun t ↦ ?_
  let tFlat : EuclideanSpace ℝ (κ × δ) := WithLp.toLp 2 (fun p : κ × δ ↦ (t p.1) p.2)
  have hchar_lhs :
      charFun (ν.map (WithLp.toLp 2)) t =
        charFun (multivariateOUStationaryMeasure (α • (1 : Matrix (κ × δ) (κ × δ) ℝ)) 0 σ₀)
          tFlat := by
    dsimp [ν]
    rw [Measure.map_map (by fun_prop) hslice_meas, charFun_apply, charFun_apply,
      integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [Function.comp_def]
    have hinner : ⟪WithLp.toLp 2 (slice w), t⟫_ℝ = ⟪w, tFlat⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PiLp.inner_apply]
    rw [hinner]
  rw [hchar_lhs, multivariateOUStationaryMeasure_def, multivariateOUStationaryMeasure_def]
  simp_rw [multivariateOUStationaryMean_zero, multivariateOUStationaryCov_smul_one hα]
  have hc_nonneg : 0 ≤ σ₀ ^ 2 / (2 * α) := by positivity
  have hpsd₁ : ((σ₀ ^ 2 / (2 * α)) • (1 : Matrix (κ × δ) (κ × δ) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hc_nonneg
  have hpsd₂ : ((σ₀ ^ 2 / (2 * α)) • (1 : Matrix δ δ ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hc_nonneg
  rw [charFun_multivariateGaussian hpsd₁ tFlat]
  simp_rw [charFun_multivariateGaussian hpsd₂, ← Complex.exp_sum]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hdot₁ : tFlat.ofLp ⬝ᵥ tFlat.ofLp = ∑ k : κ, ∑ i : δ, (t k i) ^ 2 := by
    rw [dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [tFlat, sq]
  have hdot₂ (k : κ) : (t k).ofLp ⬝ᵥ (t k).ofLp = ∑ i : δ, (t k i) ^ 2 := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  rw [hdot₁]
  simp_rw [hdot₂]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib]

end IsotropicAndProductGaussian

end ProbabilityTheory
end
