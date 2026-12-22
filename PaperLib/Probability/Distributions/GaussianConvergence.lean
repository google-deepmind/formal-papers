module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Topology.Instances.Matrix

/-!
# Convergence of Multivariate Gaussian Expectations and Uniform-Moment Transfer

This module develops polynomial-growth integrability, trace-polynomial moment bounds,
range/kernel support containment, and convergence of expectations for centred multivariate
Gaussian measures `multivariateGaussian 0 (S n) → multivariateGaussian 0 S₀` along an arbitrary
filter `l`, together with convergence-in-probability moment and variance transfer on varying
probability spaces.

1. **Polynomial-growth integrability, trace bounds, and support containment**:
   - `ProbabilityTheory.integrable_of_polyBound_multivariateGaussian` and
     `ProbabilityTheory.memLp_of_polyBound_multivariateGaussian`: any `AEStronglyMeasurable`
     function bounded by `C * (1 + ‖x‖ ^ k)` lies in `L¹` and `Lʳ` (`r : ℕ`) of every
     `multivariateGaussian m S`.
   - `ProbabilityTheory.norm_toEuclideanCLM_sqrt_le_sqrt_trace`: operator-norm-by-Frobenius bound
     `‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) x‖ ≤ Real.sqrt (∑ i, S i i) * ‖x‖`.
   - `ProbabilityTheory.abs_integral_multivariateGaussian_le_trace` and
     `ProbabilityTheory.abs_integral_multivariateGaussian_le_poly_trace`: uniform trace-power and
     trace-polynomial bounds on `|∫ x, f x ∂multivariateGaussian 0 S|`.
   - `ProbabilityTheory.ae_mem_range_multivariateGaussian` and
     `ProbabilityTheory.ae_inner_eq_zero_of_mulVec_eq_zero_multivariateGaussian`: almost-sure
     containment in `LinearMap.range S.toEuclideanLin` and orthogonality to `ker S`.
2. **Expectation convergence for continuous polynomially bounded integrands**:
   - `ProbabilityTheory.continuousOn_integral_multivariateGaussian_of_continuous` and
     `ProbabilityTheory.tendsto_integral_multivariateGaussian_of_continuous`: continuity on the
     positive-semidefinite cone and limit preservation along arbitrary filters `l`, including rank
     drops.
3. **Expectation convergence for measurable (possibly discontinuous) polynomially bounded
   integrands**:
   - `ProbabilityTheory.tendsto_integral_multivariateGaussian_of_posDef`: convergence for arbitrary
     measurable polynomially bounded `f` when `S₀.PosDef`, via uniform domination by a rescaled
     Gaussian density `2 • S₀`.
   - `ProbabilityTheory.continuousWithinAt_integral_multivariateGaussian_ker_le` and
     `ProbabilityTheory.tendsto_integral_multivariateGaussian_of_ker_le`: extension to singular
     positive-semidefinite limits `S₀` under the kernel-containment hypothesis
     `∀ u, S₀.mulVec u = 0 → (S n).mulVec u = 0`, by isometric reduction onto `range S₀`.
4. **Convergence in probability with uniform `L²`/`L⁴` bounds on varying probability spaces**:
   - `ProbabilityTheory.tendsto_prob_comp_of_continuousWithinAt`: continuous-mapping transfer of
     convergence in probability along an arbitrary filter `l` for functions continuous within a
     carrier set `U` holding almost surely.
   - `ProbabilityTheory.tendsto_integral_of_tendsto_prob_const_of_bdd_sq` and
     `ProbabilityTheory.tendsto_variance_zero_of_tendsto_prob_const_of_bdd_pow_four`: convergence
     of expectations to a constant and vanishing of variances under uniform `L²` and `L⁴` bounds.
5. **Nontrivial witness and sharpness counterexample**:
   - `ProbabilityTheory.exists_tendsto_integral_multivariateGaussian_discontinuous_witness`:
     discontinuous half-space indicator on `EuclideanSpace ℝ (Fin 2)` under positive-definite
     covariances converging to `1`.
   - `ProbabilityTheory.exists_not_tendsto_integral_multivariateGaussian_without_ker_le`:
     singleton indicator at `0` on `EuclideanSpace ℝ (Fin 2)` with `(n + 1)⁻¹ • 1 → 0`, showing
     that kernel containment cannot be dropped for discontinuous observables.

## Main declarations

* `ProbabilityTheory.integrable_of_polyBound_multivariateGaussian`
* `ProbabilityTheory.memLp_of_polyBound_multivariateGaussian`
* `ProbabilityTheory.norm_toEuclideanCLM_sqrt_le_sqrt_trace`
* `ProbabilityTheory.abs_integral_multivariateGaussian_le_trace`
* `ProbabilityTheory.abs_integral_multivariateGaussian_le_poly_trace`
* `ProbabilityTheory.ae_mem_range_multivariateGaussian`
* `ProbabilityTheory.ae_inner_eq_zero_of_mulVec_eq_zero_multivariateGaussian`
* `ProbabilityTheory.continuousOn_integral_multivariateGaussian_of_continuous`
* `ProbabilityTheory.tendsto_integral_multivariateGaussian_of_continuous`
* `ProbabilityTheory.tendsto_integral_multivariateGaussian_of_posDef`
* `ProbabilityTheory.continuousWithinAt_integral_multivariateGaussian_ker_le`
* `ProbabilityTheory.tendsto_integral_multivariateGaussian_of_ker_le`
* `ProbabilityTheory.tendsto_prob_comp_of_continuousWithinAt`
* `ProbabilityTheory.tendsto_integral_of_tendsto_prob_const_of_bdd_sq`
* `ProbabilityTheory.tendsto_variance_zero_of_tendsto_prob_const_of_bdd_pow_four`
* `ProbabilityTheory.exists_tendsto_integral_multivariateGaussian_discontinuous_witness`
* `ProbabilityTheory.exists_not_tendsto_integral_multivariateGaussian_without_ker_le`

## References

* Boris Hanin, *Random Neural Networks in the Infinite Width Limit as Gaussian Processes*,
  arXiv:2107.01562 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Polynomial-growth integrability, trace bounds, and range containment -/

section PolyBoundsAndSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_norm_pow_isGaussian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] (k : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ k) μ := by
  simpa using (IsGaussian.memLp_id μ k (by simp)).integrable_norm_pow'

private lemma nonneg_const_of_polyBound {E : Type*} [SeminormedAddCommGroup E]
    {f : E → ℝ} {C : ℝ} {k : ℕ} (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    0 ≤ C := by
  have h1 : (0 : ℝ) < 1 + ‖(0 : E)‖ ^ k := by positivity
  exact nonneg_of_mul_nonneg_left ((abs_nonneg (f 0)).trans (hf_bound 0)) h1

/-- Any `AEStronglyMeasurable` real-valued function on `EuclideanSpace ℝ ι` with polynomial growth
`|f x| ≤ C * (1 + ‖x‖ ^ k)` is Bochner integrable with respect to `multivariateGaussian m S`. -/
theorem integrable_of_polyBound_multivariateGaussian
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hf_meas : AEStronglyMeasurable f (multivariateGaussian m S))
    (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Integrable f (multivariateGaussian m S) := by
  have hdom : Integrable (fun x : EuclideanSpace ℝ ι ↦ C * (1 + ‖x‖ ^ k))
      (multivariateGaussian m S) :=
    ((integrable_const (1 : ℝ)).add
      (integrable_norm_pow_isGaussian (multivariateGaussian m S) k)).const_mul C
  refine hdom.mono' hf_meas (ae_of_all _ fun x ↦ ?_)
  simpa only [Real.norm_eq_abs] using hf_bound x

/-- Any `AEStronglyMeasurable` real-valued function on `EuclideanSpace ℝ ι` with polynomial growth
`|f x| ≤ C * (1 + ‖x‖ ^ k)` belongs to `Lʳ(multivariateGaussian m S)` for every `r : ℕ`. -/
theorem memLp_of_polyBound_multivariateGaussian
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (r : ℕ)
    (hf_meas : AEStronglyMeasurable f (multivariateGaussian m S))
    (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    MemLp f r (multivariateGaussian m S) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simpa only [Nat.cast_zero] using memLp_zero_iff.mpr ⟨hf_meas, measure_lt_top _ _⟩
  · have hC : 0 ≤ C := nonneg_const_of_polyBound hf_bound
    have hr_ne : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hr
    rw [← integrable_norm_rpow_iff hf_meas hr_ne (ENNReal.natCast_ne_top r)]
    have hpow_bound : ∀ x : EuclideanSpace ℝ ι,
        |‖f x‖ ^ (r : ℝ≥0∞).toReal| ≤ (C ^ r * 2 ^ r) * (1 + ‖x‖ ^ (k * r)) := fun x ↦ by
      simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs]
      rw [abs_of_nonneg (pow_nonneg (abs_nonneg (f x)) r)]
      have h1 : (1 + ‖x‖ ^ k) ^ r ≤ 2 ^ r * (1 + ‖x‖ ^ (k * r)) := by
        rcases le_total (‖x‖ ^ k) 1 with hx | hx
        · calc (1 + ‖x‖ ^ k) ^ r ≤ (2 : ℝ) ^ r := by gcongr; linarith
            _ = 2 ^ r * 1 := (mul_one _).symm
            _ ≤ 2 ^ r * (1 + ‖x‖ ^ (k * r)) := by
                gcongr; linarith [pow_nonneg (norm_nonneg x) (k * r)]
        · calc (1 + ‖x‖ ^ k) ^ r ≤ (2 * ‖x‖ ^ k) ^ r := by gcongr; linarith
            _ = 2 ^ r * ‖x‖ ^ (k * r) := by rw [mul_pow, ← pow_mul]
            _ ≤ 2 ^ r * (1 + ‖x‖ ^ (k * r)) := by gcongr; linarith
      calc |f x| ^ r ≤ (C * (1 + ‖x‖ ^ k)) ^ r :=
            pow_le_pow_left₀ (abs_nonneg _) (hf_bound x) r
        _ = C ^ r * (1 + ‖x‖ ^ k) ^ r := mul_pow C _ r
        _ ≤ C ^ r * (2 ^ r * (1 + ‖x‖ ^ (k * r))) :=
            mul_le_mul_of_nonneg_left h1 (pow_nonneg hC r)
        _ = (C ^ r * 2 ^ r) * (1 + ‖x‖ ^ (k * r)) := by ring
    have hmeas_pow : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦
        ‖f x‖ ^ (r : ℝ≥0∞).toReal) (multivariateGaussian m S) := by
      simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Pi.pow_def] using hf_meas.norm.pow r
    exact integrable_of_polyBound_multivariateGaussian hmeas_pow hpow_bound

/-- The Euclidean operator norm of the positive-semidefinite matrix square root `CFC.sqrt S` is
bounded by the square root of the trace `∑ i, S i i`. -/
theorem norm_toEuclideanCLM_sqrt_le_sqrt_trace
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) x‖ ≤
      Real.sqrt (∑ i, S i i) * ‖x‖ := by
  let R : Matrix ι ι ℝ := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_symm : ∀ i j, R j i = R i j := fun i j ↦ by
    have h := congrFun (congrFun hR_psd.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have htrace_nn : 0 ≤ ∑ i, S i i := Finset.sum_nonneg fun i _ ↦ hS.diag_nonneg
  have htrace_eq : ∑ i, ∑ j, R i j ^ 2 = ∑ i, S i i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := congrFun (congrFun hRR i) i
    rw [← hi, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, hR_symm i j]
  have hsq : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) R) x‖ ^ 2 ≤ (Real.sqrt (∑ i, S i i) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt htrace_nn, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, ← htrace_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ R i j) (fun j ↦ x j)
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i, S i i) * ‖x‖ := by positivity
  nlinarith [norm_nonneg ((Matrix.toEuclideanCLM (𝕜 := ℝ) R) x), sq_nonneg
    (‖(Matrix.toEuclideanCLM (𝕜 := ℝ) R) x‖ - Real.sqrt (∑ i, S i i) * ‖x‖)]

/-- Trace-power moment bound for centred multivariate Gaussian expectations of polynomially bounded
functions. No measurability hypothesis on `f` is needed because the Bochner integral vanishes when
`f` is not integrable. -/
theorem abs_integral_multivariateGaussian_le_trace
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    |∫ x, f x ∂multivariateGaussian 0 S| ≤
      C * (1 + (∑ i, S i i) ^ ((k : ℝ) / 2) *
        ∫ x, ‖x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  have htrace_nn : 0 ≤ ∑ i, S i i := Finset.sum_nonneg fun i _ ↦ hS.diag_nonneg
  have hstd_nn : 0 ≤ ∫ x, ‖x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι) :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) k
  by_cases hf_int : Integrable f (multivariateGaussian 0 S)
  · have hsqrt_pow : (Real.sqrt (∑ i, S i i)) ^ k = (∑ i, S i i) ^ ((k : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul htrace_nn]
      congr 1
      ring
    have hdom_int : Integrable (fun x : EuclideanSpace ℝ ι ↦ C * (1 + ‖x‖ ^ k))
        (multivariateGaussian 0 S) :=
      ((integrable_const (1 : ℝ)).add
        (integrable_norm_pow_isGaussian (multivariateGaussian 0 S) k)).const_mul C
    let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hmap_int : ∫ x, C * (1 + ‖x‖ ^ k) ∂multivariateGaussian 0 S =
        ∫ z, C * (1 + ‖T z‖ ^ k) ∂stdGaussian (EuclideanSpace ℝ ι) := by
      rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
        integral_map T.continuous.aemeasurable (by fun_prop)]
    have hstd_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ k)
        (stdGaussian (EuclideanSpace ℝ ι)) :=
      integrable_norm_pow_isGaussian (stdGaussian (EuclideanSpace ℝ ι)) k
    have hcomp_int : Integrable (fun z : EuclideanSpace ℝ ι ↦ C * (1 + ‖T z‖ ^ k))
        (stdGaussian (EuclideanSpace ℝ ι)) := by
      rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt] at hdom_int
      exact hdom_int.comp_measurable T.continuous.measurable
    have hrhs_int : Integrable (fun z : EuclideanSpace ℝ ι ↦
        C * (1 + (∑ i, S i i) ^ ((k : ℝ) / 2) * ‖z‖ ^ k)) (stdGaussian (EuclideanSpace ℝ ι)) :=
      ((integrable_const (1 : ℝ)).add (hstd_int.const_mul _)).const_mul C
    calc |∫ x, f x ∂multivariateGaussian 0 S|
        ≤ ∫ x, |f x| ∂multivariateGaussian 0 S := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ x, C * (1 + ‖x‖ ^ k) ∂multivariateGaussian 0 S :=
          integral_mono hf_int.abs hdom_int hf_bound
      _ = ∫ z, C * (1 + ‖T z‖ ^ k) ∂stdGaussian (EuclideanSpace ℝ ι) := hmap_int
      _ ≤ ∫ z, C * (1 + (∑ i, S i i) ^ ((k : ℝ) / 2) * ‖z‖ ^ k)
            ∂stdGaussian (EuclideanSpace ℝ ι) := by
          refine integral_mono hcomp_int hrhs_int fun z ↦ ?_
          have hpow : ‖T z‖ ^ k ≤ (∑ i, S i i) ^ ((k : ℝ) / 2) * ‖z‖ ^ k := by
            calc ‖T z‖ ^ k ≤ (Real.sqrt (∑ i, S i i) * ‖z‖) ^ k :=
                  pow_le_pow_left₀ (norm_nonneg _)
                    (norm_toEuclideanCLM_sqrt_le_sqrt_trace hS z) k
              _ = (Real.sqrt (∑ i, S i i)) ^ k * ‖z‖ ^ k := mul_pow _ _ k
              _ = (∑ i, S i i) ^ ((k : ℝ) / 2) * ‖z‖ ^ k := by rw [hsqrt_pow]
          gcongr
      _ = C * (1 + (∑ i, S i i) ^ ((k : ℝ) / 2) *
            ∫ z, ‖z‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι)) := by
          rw [integral_const_mul, integral_add (integrable_const 1) (hstd_int.const_mul _),
            integral_const_mul, integral_const]
          simp
  · rw [integral_undef hf_int, abs_zero]
    exact mul_nonneg hC (add_nonneg zero_le_one
      (mul_nonneg (Real.rpow_nonneg htrace_nn _) hstd_nn))

/-- Polynomial-in-trace bound for centred multivariate Gaussian expectations of polynomially
bounded functions. -/
theorem abs_integral_multivariateGaussian_le_poly_trace
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hC : 0 ≤ C) (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    |∫ x, f x ∂multivariateGaussian 0 S| ≤
      C * (1 + ∫ x, ‖x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι)) *
        (1 + (∑ i, S i i) ^ k) := by
  set t : ℝ := ∑ i, S i i
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ hS.diag_nonneg
  have hI_nn : 0 ≤ ∫ x, ‖x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι) :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) k
  have ht_le : t ^ ((k : ℝ) / 2) ≤ 1 + t ^ k := by
    rcases le_total t 1 with ht1 | ht1
    · have h1 : t ^ ((k : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one ht_nn ht1 (by positivity)
      linarith [pow_nonneg ht_nn k]
    · have h1 : t ^ ((k : ℝ) / 2) ≤ t ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [Real.rpow_natCast] at h1
      linarith
  calc |∫ x, f x ∂multivariateGaussian 0 S|
      ≤ C * (1 + t ^ ((k : ℝ) / 2) * ∫ x, ‖x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι)) :=
        abs_integral_multivariateGaussian_le_trace hS hC hf_bound
    _ ≤ C * (1 + (1 + t ^ k) * ∫ x, ‖x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι)) := by
        gcongr
    _ ≤ C * ((1 + ∫ x, ‖x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι)) * (1 + t ^ k)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        nlinarith [pow_nonneg ht_nn k]
    _ = C * (1 + ∫ x, ‖x‖ ^ k ∂stdGaussian (EuclideanSpace ℝ ι)) * (1 + t ^ k) := by ring

/-- A centred multivariate Gaussian measure with positive-semidefinite covariance `S` is almost
surely supported on `LinearMap.range S.toEuclideanLin`. -/
theorem ae_mem_range_multivariateGaussian
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∀ᵐ x ∂multivariateGaussian 0 S, x ∈ LinearMap.range S.toEuclideanLin := by
  filter_upwards [TauCeti.Probability.ae_mem_affineRange_multivariateGaussian hS 0] with x hx
  simpa only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero] using hx

/-- If `S` is positive semidefinite and `S *ᵥ u = 0`, then `⟪WithLp.toLp 2 u, x⟫ = 0` almost surely
under `multivariateGaussian 0 S`. -/
theorem ae_inner_eq_zero_of_mulVec_eq_zero_multivariateGaussian
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {u : ι → ℝ} (hu : S.mulVec u = 0) :
    ∀ᵐ x ∂multivariateGaussian 0 S, ⟪WithLp.toLp 2 u, x⟫ = 0 := by
  filter_upwards [ae_mem_range_multivariateGaussian hS] with x hx
  rcases hx with ⟨y, rfl⟩
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    hS.isHermitian.eq]
  have hzero : S.toEuclideanLin (WithLp.toLp 2 u) = 0 := by
    ext i
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] using
      congrFun hu i
  rw [hzero, inner_zero_left]

end PolyBoundsAndSupport

/-! ### 2. Expectation convergence for continuous polynomially bounded integrands -/

section ContinuousIntegrand

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On the positive-semidefinite cone `{S : Matrix ι ι ℝ | S.PosSemidef}`, the centred Gaussian
expectation `S ↦ ∫ x, f x ∂multivariateGaussian 0 S` is continuous for every continuous
polynomially bounded function `f`. -/
theorem continuousOn_integral_multivariateGaussian_of_continuous
    {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hf_cont : Continuous f) (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    ContinuousOn (fun S : Matrix ι ι ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 S)
      {S : Matrix ι ι ℝ | S.PosSemidef} := by
  have hC : 0 ≤ C := nonneg_const_of_polyBound hf_bound
  have : FirstCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  have hsqrt_cont : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ)
      {S : Matrix ι ι ℝ | S.PosSemidef} := by
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℝ)
    simpa only [Matrix.nonneg_iff_posSemidef] using
      (CFC.continuousOn_sqrt (A := Matrix ι ι ℝ))
  intro S₀ hS₀
  let l : Filter (Matrix ι ι ℝ) := 𝓝[{S : Matrix ι ι ℝ | S.PosSemidef}] S₀
  let M : ℝ := (∑ i, S₀ i i) + 1
  have hM_nn : 0 ≤ M := by
    have htr : 0 ≤ ∑ i, S₀ i i := Finset.sum_nonneg fun i _ ↦ hS₀.diag_nonneg
    linarith
  have htr_cont : Continuous (fun S : Matrix ι ι ℝ ↦ ∑ i, S i i) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
  have hev_tr : ∀ᶠ S in l, ∑ i, S i i ≤ M :=
    nhdsWithin_le_nhds ((htr_cont.tendsto S₀).eventually (Iic_mem_nhds (lt_add_one _)))
  have hev_psd : ∀ᶠ S in l, S.PosSemidef := self_mem_nhdsWithin
  let F : Matrix ι ι ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun S z ↦ f ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) z)
  let G : EuclideanSpace ℝ ι → ℝ := fun z ↦ C * (1 + (Real.sqrt M) ^ k * ‖z‖ ^ k)
  have hF_meas : ∀ᶠ S in l, AEStronglyMeasurable (F S) (stdGaussian (EuclideanSpace ℝ ι)) :=
    Eventually.of_forall fun S ↦
      (hf_cont.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous).aestronglyMeasurable
  have hG_int : Integrable G (stdGaussian (EuclideanSpace ℝ ι)) :=
    ((integrable_const (1 : ℝ)).add
      ((integrable_norm_pow_isGaussian (stdGaussian (EuclideanSpace ℝ ι)) k).const_mul _)).const_mul
      C
  have hF_bound : ∀ᶠ S in l, ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ ι), ‖F S z‖ ≤ G z := by
    filter_upwards [hev_psd, hev_tr] with S hS htr
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_eq_abs]
    have hnorm : ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) z‖ ≤ Real.sqrt M * ‖z‖ :=
      (norm_toEuclideanCLM_sqrt_le_sqrt_trace hS z).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt htr) (norm_nonneg z))
    calc |f ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) z)|
        ≤ C * (1 + ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) z‖ ^ k) := hf_bound _
      _ ≤ C * (1 + (Real.sqrt M * ‖z‖) ^ k) := by
          gcongr
      _ = G z := by rw [mul_pow]
  have hF_lim : ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ ι),
      Tendsto (fun S ↦ F S z) l (𝓝 (F S₀ z)) := ae_of_all _ fun z ↦ by
    have hclm : Tendsto (fun S ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) z)
        l (𝓝 ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)) z)) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) z).continuous.comp
        Matrix.continuous_toEuclideanCLM).continuousAt.tendsto.comp (hsqrt_cont S₀ hS₀)
    exact (hf_cont.tendsto _).comp hclm
  have hlim : Tendsto (fun S ↦ ∫ z, F S z ∂stdGaussian (EuclideanSpace ℝ ι))
      l (𝓝 (∫ z, F S₀ z ∂stdGaussian (EuclideanSpace ℝ ι))) :=
    tendsto_integral_filter_of_dominated_convergence G hF_meas hF_bound hG_int hF_lim
  have heq : ∀ S : Matrix ι ι ℝ,
      ∫ x, f x ∂multivariateGaussian 0 S = ∫ z, F S z ∂stdGaussian (EuclideanSpace ℝ ι) :=
    fun S ↦ by
      rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
        integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.aemeasurable
          hf_cont.aestronglyMeasurable]
  simpa only [ContinuousWithinAt, heq] using hlim

/-- Along any filter `l`, if positive-semidefinite covariance matrices `S n` converge to a
positive-semidefinite matrix `S₀`, then `∫ x, f x ∂multivariateGaussian 0 (S n)` converges to
`∫ x, f x ∂multivariateGaussian 0 S₀` for every continuous polynomially bounded `f`. -/
theorem tendsto_integral_multivariateGaussian_of_continuous
    {κ : Type*} {l : Filter κ} {S : κ → Matrix ι ι ℝ} {S₀ : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hS : Tendsto S l (𝓝 S₀))
    (hS_psd : ∀ᶠ n in l, (S n).PosSemidef)
    (hS₀ : S₀.PosSemidef)
    (hf_cont : Continuous f)
    (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Tendsto (fun n ↦ ∫ x, f x ∂multivariateGaussian 0 (S n)) l
      (𝓝 (∫ x, f x ∂multivariateGaussian 0 S₀)) :=
  ((continuousOn_integral_multivariateGaussian_of_continuous hf_cont hf_bound) S₀ hS₀).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within S hS hS_psd)

end ContinuousIntegrand

/-! ### 3. Expectation convergence for measurable polynomially bounded integrands -/

section MeasurableIntegrand

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eventually_posDef_and_pdf_le_of_posDef {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ S in 𝓝[{S : Matrix ι ι ℝ | S.PosSemidef}] S₀,
        S.PosDef ∧ ∀ x : EuclideanSpace ℝ ι,
          TauCeti.Probability.multivariateGaussianPDFReal 0 S x ≤
            K * TauCeti.Probability.multivariateGaussianPDFReal 0 ((2 : ℝ) • S₀) x := by
  let l : Filter (Matrix ι ι ℝ) := 𝓝[{S : Matrix ι ι ℝ | S.PosSemidef}] S₀
  have hS₀_det_pos : 0 < S₀.det := hS₀.det_pos
  have hev_pd : ∀ᶠ S in l, S.PosDef := by
    have hopen : {M : Matrix ι ι ℝ | ∀ v : ι → ℝ, v ≠ 0 →
        0 < RCLike.re (star v ⬝ᵥ M *ᵥ v)} ∈ 𝓝 S₀ :=
      (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι) (𝕜 := ℝ)).mem_nhds
        fun v hv ↦ by simpa only [RCLike.re_to_real] using hS₀.dotProduct_mulVec_pos hv
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hopen] with S hS hpos
    exact Matrix.PosDef.of_dotProduct_mulVec_pos hS.isHermitian fun v hv ↦ by
      simpa only [RCLike.re_to_real] using hpos v hv
  have hev_det : ∀ᶠ S in l, S₀.det / 2 < S.det :=
    ((continuous_id.matrix_det.tendsto S₀).mono_left nhdsWithin_le_nhds).eventually
      (Ioi_mem_nhds (half_lt_self hS₀_det_pos))
  let S₁ : Matrix ι ι ℝ := (2 : ℝ) • S₀
  have hS₁_pd : S₁.PosDef := hS₀.smul (by positivity)
  have hS₁_inv : S₁⁻¹ = (2 : ℝ)⁻¹ • S₀⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      Matrix.mul_nonsing_inv S₀ (isUnit_iff_ne_zero.mpr hS₀_det_pos.ne')]
  have hinv_tend : Tendsto (fun S : Matrix ι ι ℝ ↦ S⁻¹) l (𝓝 S₀⁻¹) :=
    (continuousAt_id.matrix_inv hS₀_det_pos.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hev_quad : ∀ᶠ S in l, ∀ x : EuclideanSpace ℝ ι,
      ⟪x, S₁⁻¹.toEuclideanLin x⟫ ≤ ⟪x, S⁻¹.toEuclideanLin x⟫ := by
    have hdiff_pd : (S₀⁻¹ - S₁⁻¹).PosDef := by
      have hdiff_eq : S₀⁻¹ - S₁⁻¹ = (2 : ℝ)⁻¹ • S₀⁻¹ := by
        rw [hS₁_inv]; ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hdiff_eq]; exact hS₀.inv.smul (by positivity)
    have hopen : {M : Matrix ι ι ℝ | ∀ v : ι → ℝ, v ≠ 0 →
        0 < RCLike.re (star v ⬝ᵥ M *ᵥ v)} ∈ 𝓝 (S₀⁻¹ - S₁⁻¹) :=
      (TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := ι) (𝕜 := ℝ)).mem_nhds
        fun v hv ↦ by simpa only [RCLike.re_to_real] using hdiff_pd.dotProduct_mulVec_pos hv
    filter_upwards [(hinv_tend.sub tendsto_const_nhds).eventually hopen] with S hpos x
    rcases eq_or_ne x.ofLp 0 with hx0 | hx0
    · have hx : x = 0 := by ext i; exact congrFun hx0 i
      simp [hx]
    · have hgt : 0 < x.ofLp ⬝ᵥ (S⁻¹ - S₁⁻¹) *ᵥ x.ofLp := by
        simpa only [RCLike.re_to_real, star_trivial] using hpos x.ofLp hx0
      have hsub : ⟪x, S⁻¹.toEuclideanLin x⟫ - ⟪x, S₁⁻¹.toEuclideanLin x⟫ =
          x.ofLp ⬝ᵥ (S⁻¹ - S₁⁻¹) *ᵥ x.ofLp := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
          Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_mulVec, dotProduct_comm]
      linarith
  let K : ℝ := (S₀.det / 2) ^ (-(1 : ℝ) / 2) / S₁.det ^ (-(1 : ℝ) / 2)
  refine ⟨K, div_pos (Real.rpow_pos_of_pos (half_pos hS₀_det_pos) _)
    (Real.rpow_pos_of_pos hS₁_pd.det_pos _), ?_⟩
  filter_upwards [hev_pd, hev_det, hev_quad] with S hpd hdet hquad
  refine ⟨hpd, fun x ↦ ?_⟩
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero]
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) ≤ (S₀.det / 2) ^ (-(1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (half_pos hS₀_det_pos) hdet.le (by norm_num)
  have hexp : Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) ≤
      Real.exp (-⟪x, S₁⁻¹.toEuclideanLin x⟫ / 2) :=
    Real.exp_le_exp.mpr (by linarith [hquad x])
  have hK_mul : K * S₁.det ^ (-(1 : ℝ) / 2) = (S₀.det / 2) ^ (-(1 : ℝ) / 2) :=
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS₁_pd.det_pos _).ne'
  have hπ : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  calc (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2)
      ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (S₀.det / 2) ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x, S₁⁻¹.toEuclideanLin x⟫ / 2) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hdet_rpow hπ) hexp (Real.exp_nonneg _)
            (mul_nonneg hπ (Real.rpow_nonneg (half_pos hS₀_det_pos).le _))
    _ = K * ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S₁.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-⟪x, S₁⁻¹.toEuclideanLin x⟫ / 2)) := by rw [← hK_mul]; ring

private lemma continuousWithinAt_integral_multivariateGaussian_of_posDef
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hf_meas : Measurable f) (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    ContinuousWithinAt (fun S : Matrix ι ι ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 S)
      {S : Matrix ι ι ℝ | S.PosSemidef} S₀ := by
  have hC : 0 ≤ C := nonneg_const_of_polyBound hf_bound
  have : FirstCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  let l : Filter (Matrix ι ι ℝ) := 𝓝[{S : Matrix ι ι ℝ | S.PosSemidef}] S₀
  let S₁ : Matrix ι ι ℝ := (2 : ℝ) • S₀
  have hS₁_pd : S₁.PosDef := hS₀.smul (by positivity)
  obtain ⟨K, hK_pos, hev⟩ := eventually_posDef_and_pdf_le_of_posDef hS₀
  let F : Matrix ι ι ℝ → EuclideanSpace ℝ ι → ℝ :=
    fun S x ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S x * f x
  let G : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ K * TauCeti.Probability.multivariateGaussianPDFReal 0 S₁ x * (C * (1 + ‖x‖ ^ k))
  have hF_meas : ∀ᶠ S in l, AEStronglyMeasurable (F S) volume :=
    Eventually.of_forall fun S ↦
      ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).mul
        hf_meas).aestronglyMeasurable
  have hG_int : Integrable G volume := by
    have hpoly : Integrable (fun x : EuclideanSpace ℝ ι ↦ C * (1 + ‖x‖ ^ k))
        (multivariateGaussian 0 S₁) :=
      integrable_of_polyBound_multivariateGaussian (by fun_prop) fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg hC (by positivity))]
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₁_pd 0,
      integrable_withDensity_iff (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₁)
        (ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S₁ x)] at hpoly
    refine (hpoly.const_mul K).congr (ae_of_all _ fun x ↦ ?_)
    simp only [G, TauCeti.Probability.toReal_multivariateGaussianPDF]
    ring
  have hF_bound : ∀ᶠ S in l, ∀ᵐ x ∂volume, ‖F S x‖ ≤ G x := by
    filter_upwards [hev] with S ⟨_, hpdf_le⟩
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S x)]
    exact mul_le_mul (hpdf_le x) (hf_bound x) (abs_nonneg _)
      (mul_nonneg hK_pos.le (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S₁ x))
  have hdet_tend : Tendsto (fun S : Matrix ι ι ℝ ↦ S.det) l (𝓝 S₀.det) :=
    (continuous_id.matrix_det.tendsto S₀).mono_left nhdsWithin_le_nhds
  have hinv_tend : Tendsto (fun S : Matrix ι ι ℝ ↦ S⁻¹) l (𝓝 S₀⁻¹) :=
    (continuousAt_id.matrix_inv hS₀.det_pos.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun S ↦ F S x) l (𝓝 (F S₀ x)) := ae_of_all _ fun x ↦ by
    have hdet_rpow : Tendsto (fun S : Matrix ι ι ℝ ↦ S.det ^ (-(1 : ℝ) / 2)) l
        (𝓝 (S₀.det ^ (-(1 : ℝ) / 2))) :=
      (Real.continuousAt_rpow_const S₀.det (-(1 : ℝ) / 2)
        (Or.inl hS₀.det_pos.ne')).tendsto.comp hdet_tend
    have hlin : Tendsto (fun S : Matrix ι ι ℝ ↦ S⁻¹.toEuclideanLin x) l
        (𝓝 (S₀⁻¹.toEuclideanLin x)) := by
      have hclm : Tendsto (fun S : Matrix ι ι ℝ ↦
          (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹) x) l
          (𝓝 ((Matrix.toEuclideanCLM (𝕜 := ℝ) S₀⁻¹) x)) :=
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) x).continuous.comp
          Matrix.continuous_toEuclideanCLM).continuousAt.tendsto.comp hinv_tend
      simpa only [Matrix.toEuclideanCLM_apply] using hclm
    have hexp : Tendsto (fun S : Matrix ι ι ℝ ↦ Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2)) l
        (𝓝 (Real.exp (-⟪x, S₀⁻¹.toEuclideanLin x⟫ / 2))) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        (((continuous_const.inner continuous_id).neg.div_const 2).continuousAt.tendsto.comp hlin)
    have hpdf : Tendsto (fun S ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 S x) l
        (𝓝 (TauCeti.Probability.multivariateGaussianPDFReal 0 S₀ x)) := by
      simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero]
      exact (tendsto_const_nhds.mul hdet_rpow).mul hexp
    exact hpdf.mul_const (f x)
  have hlim : Tendsto (fun S ↦ ∫ x, F S x ∂volume) l (𝓝 (∫ x, F S₀ x ∂volume)) :=
    tendsto_integral_filter_of_dominated_convergence G hF_meas hF_bound hG_int hF_lim
  have heq_pd : ∀ S : Matrix ι ι ℝ, S.PosDef →
      ∫ x, f x ∂multivariateGaussian 0 S = ∫ x, F S x ∂volume := fun S hS ↦ by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
        (ae_of_all _ fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S x)]
    simp only [F, TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul]
  rw [ContinuousWithinAt, heq_pd S₀ hS₀]
  refine hlim.congr' ?_
  filter_upwards [hev] with S ⟨hS, _⟩
  exact (heq_pd S hS).symm

/-- Along any filter `l`, if positive-semidefinite covariance matrices `S n` converge to a
positive-definite matrix `S₀`, then `∫ x, f x ∂multivariateGaussian 0 (S n)` converges to
`∫ x, f x ∂multivariateGaussian 0 S₀` for every measurable (possibly discontinuous) polynomially
bounded function `f`. -/
theorem tendsto_integral_multivariateGaussian_of_posDef
    {κ : Type*} {l : Filter κ} {S : κ → Matrix ι ι ℝ} {S₀ : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hS : Tendsto S l (𝓝 S₀))
    (hS_psd : ∀ᶠ n in l, (S n).PosSemidef)
    (hS₀ : S₀.PosDef)
    (hf_meas : Measurable f)
    (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Tendsto (fun n ↦ ∫ x, f x ∂multivariateGaussian 0 (S n)) l
      (𝓝 (∫ x, f x ∂multivariateGaussian 0 S₀)) :=
  (continuousWithinAt_integral_multivariateGaussian_of_posDef hS₀ hf_meas hf_bound).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within S hS hS_psd)

end MeasurableIntegrand

private lemma posDef_conj_of_range_isometry {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) {Q : Matrix ι (Fin r) ℝ}
    (hQ_norm : ∀ y : EuclideanSpace ℝ (Fin r), ‖Q.toEuclideanLin y‖ = ‖y‖)
    (hQ_mem : ∀ y : EuclideanSpace ℝ (Fin r),
      Q.toEuclideanLin y ∈ LinearMap.range S₀.toEuclideanLin) :
    (Qᵀ * S₀ * Q).PosDef := by
  have hT₀_psd : (Qᵀ * S₀ * Q).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₀.conjTranspose_mul_mul_same Q
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hT₀_psd.isHermitian fun v hv ↦ ?_
  let y : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 v
  have hy_ne : y ≠ 0 := by
    intro h; apply hv; ext j
    simpa only [y, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] using
      congrArg (fun z : EuclideanSpace ℝ (Fin r) ↦ z.ofLp j) h
  set w : EuclideanSpace ℝ ι := Q.toEuclideanLin y with hw_def
  have hw_ne : w ≠ 0 := by
    intro h; apply hy_ne; rw [← norm_eq_zero, ← hQ_norm y, ← hw_def, h, norm_zero]
  have hsq : CFC.sqrt S₀ * CFC.sqrt S₀ = S₀ := CFC.sqrt_mul_sqrt_self S₀ hS₀.nonneg
  have hR_tr : (CFC.sqrt S₀)ᴴ = CFC.sqrt S₀ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)).isHermitian.eq
  have hqf : star v ⬝ᵥ (Qᵀ * S₀ * Q) *ᵥ v =
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)) w‖ ^ 2 := by
    calc star v ⬝ᵥ (Qᵀ * S₀ * Q) *ᵥ v
        = ⟪y, (Qᵀ * S₀ * Q).toEuclideanLin y⟫ := by
          simp only [y, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            Matrix.toLpLin_apply, dotProduct_comm]
      _ = ⟪w, S₀.toEuclideanLin w⟫ := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial Q,
            ← Matrix.inner_toEuclideanLin_toEuclideanLin Q S₀ y]
      _ = ⟪w, (CFC.sqrt S₀).toEuclideanLin ((CFC.sqrt S₀).toEuclideanLin w)⟫ := by
          congr 1; conv_lhs => rw [← hsq]
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = ⟪(CFC.sqrt S₀).toEuclideanLin w, (CFC.sqrt S₀).toEuclideanLin w⟫ := by
          rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            hR_tr]
      _ = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)) w‖ ^ 2 := by
          rw [real_inner_self_eq_norm_sq, Matrix.toEuclideanCLM_apply]
  rw [hqf]
  refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun hRw ↦ hw_ne ?_)
  have hSw : S₀.toEuclideanLin w = 0 := by
    conv_lhs => rw [← hsq]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    have hRw' : (CFC.sqrt S₀).toEuclideanLin w = 0 := by
      simpa only [Matrix.toEuclideanCLM_apply] using hRw
    rw [hRw', map_zero]
  rcases hQ_mem y with ⟨z, hz⟩
  rw [← hw_def] at hz
  have hinner : ⟪w, w⟫ = 0 := by
    calc ⟪w, w⟫ = ⟪w, S₀.toEuclideanLin z⟫ := by rw [hz]
      _ = ⟪S₀.toEuclideanLin w, z⟫ := by
          rw [← LinearMap.adjoint_inner_left,
            ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS₀.isHermitian.eq]
      _ = 0 := by rw [hSw, inner_zero_left]
  exact inner_self_eq_zero.mp hinner

private lemma exists_isometric_range_compression {ι : Type*} [Fintype ι]
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) :
    ∃ (r : ℕ) (Q : Matrix ι (Fin r) ℝ),
      (∀ y : EuclideanSpace ℝ (Fin r), ‖Q.toEuclideanLin y‖ = ‖y‖) ∧
      (Qᵀ * S₀ * Q).PosDef ∧
      ∀ S : Matrix ι ι ℝ, S.PosSemidef → (∀ u, S₀.mulVec u = 0 → S.mulVec u = 0) →
        Q * (Qᵀ * S * Q) * Qᵀ = S := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range S₀.toEuclideanLin
  let r : ℕ := Module.finrank ℝ W
  let b : OrthonormalBasis (Fin r) ℝ W := stdOrthonormalBasis ℝ W
  let Q : Matrix ι (Fin r) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ ι) i
  have hQ_apply : ∀ y : EuclideanSpace ℝ (Fin r),
      Q.toEuclideanLin y = (b.repr.symm y : EuclideanSpace ℝ ι) := fun y ↦ by
    ext i
    rw [← b.sum_repr_symm y]
    simp only [Q, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Submodule.coe_sum, SetLike.val_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hQ_norm : ∀ y : EuclideanSpace ℝ (Fin r), ‖Q.toEuclideanLin y‖ = ‖y‖ := fun y ↦ by
    rw [hQ_apply, Submodule.norm_coe, b.repr.symm.norm_map]
  have hQ_mem : ∀ y : EuclideanSpace ℝ (Fin r), Q.toEuclideanLin y ∈ W := fun y ↦ by
    rw [hQ_apply]; exact (b.repr.symm y).property
  have hproj_orth : ∀ x : EuclideanSpace ℝ ι, ∀ w ∈ W,
      ⟪w, x - (Q * Qᵀ).toEuclideanLin x⟫ = 0 := fun x w hw ↦ by
    have hQT_apply : ∀ j : Fin r, (Qᵀ.toEuclideanLin x) j =
        ⟪(b j : EuclideanSpace ℝ ι), x⟫ := fun j ↦ by
      simp only [Q, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    have hQQT_apply : (Q * Qᵀ).toEuclideanLin x =
        ∑ j : Fin r, ⟪(b j : EuclideanSpace ℝ ι), x⟫ • (b j : EuclideanSpace ℝ ι) := by
      have hcomp : (Q * Qᵀ).toEuclideanLin x = Q.toEuclideanLin (Qᵀ.toEuclideanLin x) := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [hcomp, hQ_apply, ← b.sum_repr_symm, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SetLike.val_smul, hQT_apply]
    have hbasis_orth : ∀ j : Fin r,
        ⟪(b j : EuclideanSpace ℝ ι), x - (Q * Qᵀ).toEuclideanLin x⟫ = 0 := fun j ↦ by
      rw [hQQT_apply, inner_sub_right, inner_sum]
      have hsum : ∑ m : Fin r, ⟪(b j : EuclideanSpace ℝ ι),
          ⟪(b m : EuclideanSpace ℝ ι), x⟫ • (b m : EuclideanSpace ℝ ι)⟫ =
          ⟪(b j : EuclideanSpace ℝ ι), x⟫ := by
        simp_rw [inner_smul_right]
        have horth : ∀ m : Fin r,
            ⟪(b j : EuclideanSpace ℝ ι), (b m : EuclideanSpace ℝ ι)⟫ = if j = m then 1 else 0 :=
          fun m ↦ by
            change ⟪b j, b m⟫ = if j = m then 1 else 0
            exact orthonormal_iff_ite.mp b.orthonormal j m
        simp_rw [horth]; simp
      rw [hsum, sub_self]
    have hw_eq : w = ∑ j : Fin r, (b.repr ⟨w, hw⟩ j) • (b j : EuclideanSpace ℝ ι) := by
      have := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using this
    rw [hw_eq, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, hbasis_orth j, mul_zero]
  have hfactor : ∀ S : Matrix ι ι ℝ, S.PosSemidef →
      (∀ u, S₀.mulVec u = 0 → S.mulVec u = 0) → Q * (Qᵀ * S * Q) * Qᵀ = S :=
    fun S hS_psd hS_ker ↦ by
      have hmul_right : S * (Q * Qᵀ) = S := by
        apply Matrix.toEuclideanLin.injective
        ext x i
        have hv_S₀ : S₀.toEuclideanLin (x - (Q * Qᵀ).toEuclideanLin x) = 0 := by
          have hself : ⟪S₀.toEuclideanLin (x - (Q * Qᵀ).toEuclideanLin x),
              S₀.toEuclideanLin (x - (Q * Qᵀ).toEuclideanLin x)⟫ = 0 := by
            rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              hS₀.isHermitian.eq]
            exact hproj_orth x _ (LinearMap.mem_range_self _ _)
          exact inner_self_eq_zero.mp hself
        have hv_mulVec : S₀.mulVec (x - (Q * Qᵀ).toEuclideanLin x).ofLp = 0 := by
          ext j
          simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero, Pi.zero_apply] using
            congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp j) hv_S₀
        have hv_Slin : S.toEuclideanLin (x - (Q * Qᵀ).toEuclideanLin x) = 0 := by
          ext j
          simpa only [Matrix.toLpLin_apply, WithLp.ofLp_zero, Pi.zero_apply] using
            congrFun (hS_ker _ hv_mulVec) j
        have hlin_eq : (S * (Q * Qᵀ)).toEuclideanLin x = S.toEuclideanLin x := by
          have hcomp : (S * (Q * Qᵀ)).toEuclideanLin x =
              S.toEuclideanLin ((Q * Qᵀ).toEuclideanLin x) := by
            simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
          rw [hcomp, ← sub_eq_zero, ← map_sub]
          have := congrArg Neg.neg hv_Slin
          simpa only [map_sub, neg_sub, neg_zero] using this
        exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp i) hlin_eq
      have hS_tr : Sᵀ = S := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_psd.isHermitian.eq
      have hmul_left : (Q * Qᵀ) * S = S := by
        have h := congrArg Matrix.transpose hmul_right
        simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, hS_tr] using h
      calc Q * (Qᵀ * S * Q) * Qᵀ = (Q * Qᵀ) * (S * (Q * Qᵀ)) := by simp only [Matrix.mul_assoc]
        _ = (Q * Qᵀ) * S := by rw [hmul_right]
        _ = S := hmul_left
  exact ⟨r, Q, hQ_norm, posDef_conj_of_range_isometry hS₀ hQ_norm hQ_mem, hfactor⟩

section MeasurableIntegrandKer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Within the cone of positive-semidefinite matrices whose kernel contains `ker S₀`, the map
`S ↦ ∫ x, f x ∂multivariateGaussian 0 S` is `ContinuousWithinAt` `S₀` for every measurable
polynomially bounded function `f`. -/
theorem continuousWithinAt_integral_multivariateGaussian_ker_le
    {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef)
    {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hf_meas : Measurable f)
    (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    ContinuousWithinAt (fun S : Matrix ι ι ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 S)
      {S : Matrix ι ι ℝ | S.PosSemidef ∧ ∀ u, S₀.mulVec u = 0 → S.mulVec u = 0} S₀ := by
  let U : Set (Matrix ι ι ℝ) :=
    {S : Matrix ι ι ℝ | S.PosSemidef ∧ ∀ u, S₀.mulVec u = 0 → S.mulVec u = 0}
  obtain ⟨r, Q, hQ_norm, hT₀_pd, hfactor⟩ := exists_isometric_range_compression hS₀
  let g : EuclideanSpace ℝ (Fin r) → ℝ := fun y ↦ f (Q.toEuclideanLin y)
  have hg_meas : Measurable g :=
    hf_meas.comp Q.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hg_bound : ∀ y, |g y| ≤ C * (1 + ‖y‖ ^ k) := fun y ↦ by
    simpa only [g, hQ_norm y] using hf_bound (Q.toEuclideanLin y)
  have hT_tend : Tendsto (fun S : Matrix ι ι ℝ ↦ Qᵀ * S * Q) (𝓝[U] S₀) (𝓝 (Qᵀ * S₀ * Q)) :=
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).tendsto S₀).mono_left
      nhdsWithin_le_nhds
  have hT_psd : ∀ᶠ S in 𝓝[U] S₀, (Qᵀ * S * Q).PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with S hS
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.1.conjTranspose_mul_mul_same Q
  have hred : Tendsto (fun S : Matrix ι ι ℝ ↦ ∫ y, g y ∂multivariateGaussian 0 (Qᵀ * S * Q))
      (𝓝[U] S₀) (𝓝 (∫ y, g y ∂multivariateGaussian 0 (Qᵀ * S₀ * Q))) :=
    tendsto_integral_multivariateGaussian_of_posDef hT_tend hT_psd hT₀_pd hg_meas hg_bound
  have heq_U : ∀ S ∈ U, ∫ x, f x ∂multivariateGaussian 0 S =
      ∫ y, g y ∂multivariateGaussian 0 (Qᵀ * S * Q) := fun S hS ↦ by
    have hTS_psd : (Qᵀ * S * Q).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS.1.conjTranspose_mul_mul_same Q
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin r)) hTS_psd Q 0
    simp only [map_zero, add_zero, hfactor S hS.1 hS.2] at hmap
    rw [← hmap, integral_map Q.toEuclideanLin.continuous_of_finiteDimensional.aemeasurable
      hf_meas.aestronglyMeasurable]
  rw [ContinuousWithinAt, heq_U S₀ ⟨hS₀, fun _ hu ↦ hu⟩]
  refine hred.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with S hS
  exact (heq_U S hS).symm

/-- Along any filter `l`, if positive-semidefinite covariance matrices `S n` converge to a
positive-semidefinite matrix `S₀` and eventually satisfy `ker S₀ ≤ ker (S n)`
(`∀ u, S₀.mulVec u = 0 → (S n).mulVec u = 0`), then `∫ x, f x ∂multivariateGaussian 0 (S n)`
converges to `∫ x, f x ∂multivariateGaussian 0 S₀` for every measurable polynomially bounded `f`. -/
theorem tendsto_integral_multivariateGaussian_of_ker_le
    {κ : Type*} {l : Filter κ} {S : κ → Matrix ι ι ℝ} {S₀ : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} {k : ℕ}
    (hS : Tendsto S l (𝓝 S₀))
    (hS₀ : S₀.PosSemidef)
    (hS_ker : ∀ᶠ n in l, (S n).PosSemidef ∧ ∀ u, S₀.mulVec u = 0 → (S n).mulVec u = 0)
    (hf_meas : Measurable f)
    (hf_bound : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ k)) :
    Tendsto (fun n ↦ ∫ x, f x ∂multivariateGaussian 0 (S n)) l
      (𝓝 (∫ x, f x ∂multivariateGaussian 0 S₀)) :=
  (continuousWithinAt_integral_multivariateGaussian_ker_le hS₀ hf_meas hf_bound).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within S hS hS_ker)

end MeasurableIntegrandKer

/-! ### 4. Convergence in probability and uniform `L²`/`L⁴` moment transfer -/

section ConvergenceInProbability

/-- **Continuous mapping for convergence in probability on varying measure spaces.** If `Y i`
eventually stays almost surely in `U`, converges in probability to `y₀` along an arbitrary filter
`l`, and `g : E → ℝ` is `ContinuousWithinAt g U y₀`, then `g (Y i)` converges in probability to
`g y₀`. -/
theorem tendsto_prob_comp_of_continuousWithinAt
    {κ : Type*} {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [PseudoMetricSpace E]
    {P : (i : κ) → Measure (Ω i)} {Y : (i : κ) → Ω i → E}
    {U : Set E} {y₀ : E} {g : E → ℝ} {l : Filter κ}
    (hU : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), Y i ω ∈ U)
    (hY : ∀ ε > 0, Tendsto (fun i ↦ (P i) {ω | ε < dist (Y i ω) y₀}) l (𝓝 0))
    (hg : ContinuousWithinAt g U y₀) :
    ∀ ε > 0, Tendsto (fun i ↦ (P i) {ω | ε < |g (Y i ω) - g y₀|}) l (𝓝 0) := by
  intro ε hε
  obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousWithinAt_iff.mp hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY (δ / 2) (half_pos hδ))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hU] with i hiU
  have hsub : {ω | ε < |g (Y i ω) - g y₀|} ⊆
      {ω | Y i ω ∉ U} ∪ {ω | δ / 2 < dist (Y i ω) y₀} := by
    intro ω hω
    by_cases hmem : Y i ω ∈ U
    · right
      change δ / 2 < dist (Y i ω) y₀
      by_contra hle
      have hlt : dist (Y i ω) y₀ < δ := by linarith [not_lt.mp hle]
      have hclose := hδ_map hmem hlt
      rw [Real.dist_eq] at hclose
      exact not_lt_of_ge hclose.le hω
    · exact Or.inl hmem
  calc (P i) {ω | ε < |g (Y i ω) - g y₀|}
      ≤ (P i) ({ω | Y i ω ∉ U} ∪ {ω | δ / 2 < dist (Y i ω) y₀}) := measure_mono hsub
    _ ≤ (P i) {ω | Y i ω ∉ U} + (P i) {ω | δ / 2 < dist (Y i ω) y₀} := measure_union_le _ _
    _ = (P i) {ω | δ / 2 < dist (Y i ω) y₀} := by
        rw [ae_iff.mp hiU, zero_add]

/-- **Expectation convergence from convergence in probability and uniform `L²` bound.** On varying
probability spaces along an arbitrary filter `l`, if `X i ∈ L²(P i)` has eventually uniformly
bounded second moments and converges in probability to a constant `c`, then `∫ X i ∂(P i) → c`. -/
theorem tendsto_integral_of_tendsto_prob_const_of_bdd_sq
    {κ : Type*} {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : κ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : κ) → Ω i → ℝ} {c : ℝ} {l : Filter κ}
    (hX_L2 : ∀ i, MemLp (X i) 2 (P i))
    (hX_bdd : ∃ M : ℝ, ∀ᶠ i in l, ∫ ω, (X i ω) ^ 2 ∂(P i) ≤ M)
    (hX_prob : ∀ ε > 0, Tendsto (fun i ↦ (P i) {ω | ε < |X i ω - c|}) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ ω, X i ω ∂(P i)) l (𝓝 c) := by
  obtain ⟨M, hM⟩ := hX_bdd
  let K : ℝ := 2 * max M 0 + 2 * c ^ 2 + 1
  have hK_pos : 0 < K := by positivity
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / 3
  have hε_pos : 0 < ε := by positivity
  let t : ℝ := δ / (3 * K)
  have ht_pos : 0 < t := by positivity
  have hprob_real : Tendsto (fun i ↦ ((P i) {ω | ε < |X i ω - c|}).toReal) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hX_prob ε hε_pos)
  have htail_ev : ∀ᶠ i in l,
      (1 / (4 * t)) * ((P i) {ω | ε < |X i ω - c|}).toReal < δ / 3 := by
    have hmul : Tendsto (fun i ↦ (1 / (4 * t)) * ((P i) {ω | ε < |X i ω - c|}).toReal)
        l (𝓝 0) := by
      simpa only [mul_zero] using hprob_real.const_mul (1 / (4 * t))
    exact hmul.eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hM, htail_ev] with i hiM hitail
  rw [Real.dist_eq]
  -- Replace `X i` by a strongly measurable representative so the tail set is measurable.
  let g : Ω i → ℝ := (hX_L2 i).aestronglyMeasurable.mk (X i)
  have hg_meas : Measurable g := (hX_L2 i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : X i =ᵐ[P i] g := (hX_L2 i).aestronglyMeasurable.ae_eq_mk
  let B : Set (Ω i) := {ω | ε < |g ω - c|}
  have hB_meas : MeasurableSet B :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hg_meas.sub measurable_const))
  have hPB_eq : (P i) B = (P i) {ω | ε < |X i ω - c|} := by
    refine measure_congr ?_
    filter_upwards [hg_ae] with ω hω
    change (ε < |g ω - c|) ↔ (ε < |X i ω - c|)
    rw [hω]
  have hX_int : Integrable (X i) (P i) := (hX_L2 i).integrable one_le_two
  have hX_sq_int : Integrable (fun ω ↦ (X i ω) ^ 2) (P i) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (hX_L2 i).integrable_norm_pow two_ne_zero
  have hg_sub_sq_int : Integrable (fun ω ↦ (g ω - c) ^ 2) (P i) := by
    have hsub_L2 : MemLp (fun ω ↦ g ω - c) 2 (P i) :=
      ((hX_L2 i).ae_eq hg_ae).sub (memLp_const c)
    simpa only [Real.norm_eq_abs, sq_abs] using hsub_L2.integrable_norm_pow two_ne_zero
  have hdiff_eq : ∫ ω, X i ω ∂(P i) - c = ∫ ω, (g ω - c) ∂(P i) := by
    calc ∫ ω, X i ω ∂(P i) - c
        = ∫ ω, X i ω ∂(P i) - ∫ _, c ∂(P i) := by simp
      _ = ∫ ω, (X i ω - c) ∂(P i) := (integral_sub hX_int (integrable_const c)).symm
      _ = ∫ ω, (g ω - c) ∂(P i) :=
          integral_congr_ae (hg_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
  have hsq_le_K : ∫ ω, (g ω - c) ^ 2 ∂(P i) ≤ K := by
    have hpt : ∀ ω, (X i ω - c) ^ 2 ≤ 2 * (X i ω) ^ 2 + 2 * c ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (X i ω + c)]
    calc ∫ ω, (g ω - c) ^ 2 ∂(P i)
        = ∫ ω, (X i ω - c) ^ 2 ∂(P i) :=
          integral_congr_ae (hg_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
      _ ≤ ∫ ω, (2 * (X i ω) ^ 2 + 2 * c ^ 2) ∂(P i) :=
          integral_mono (hg_sub_sq_int.congr (hg_ae.symm.mono fun ω hω ↦ by dsimp only; rw [hω]))
            ((hX_sq_int.const_mul 2).add (integrable_const _)) hpt
      _ = 2 * ∫ ω, (X i ω) ^ 2 ∂(P i) + 2 * c ^ 2 := by
          rw [integral_add (hX_sq_int.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const]
          simp
      _ ≤ 2 * max M 0 + 2 * c ^ 2 := by linarith [le_max_left M 0]
      _ ≤ K := by simp only [K]; linarith
  -- Pointwise AM-GM split: `|g ω - c| ≤ ε + t * (g ω - c)² + (1 / (4t)) * 𝟙_B(ω)`.
  have hdom : ∀ ω, |g ω - c| ≤
      ε + t * (g ω - c) ^ 2 + (1 / (4 * t)) * B.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω, mul_one]
      have hamgm : |g ω - c| ≤ t * (g ω - c) ^ 2 + 1 / (4 * t) := by
        have hsq : 0 ≤ (2 * t * |g ω - c| - 1) ^ 2 / (4 * t) := by positivity
        have hid : t * (g ω - c) ^ 2 + 1 / (4 * t) - |g ω - c| =
            (2 * t * |g ω - c| - 1) ^ 2 / (4 * t) := by
          rw [← sq_abs (g ω - c)]
          field_simp
          ring
        linarith
      linarith
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      have hle : |g ω - c| ≤ ε := not_lt.mp hω
      have hnn : 0 ≤ t * (g ω - c) ^ 2 := by positivity
      linarith
  have hlin_int : Integrable (fun ω ↦ ε + t * (g ω - c) ^ 2) (P i) :=
    (integrable_const ε).add (hg_sub_sq_int.const_mul t)
  have hind_int : Integrable (fun ω ↦ (1 / (4 * t)) * B.indicator (fun _ ↦ (1 : ℝ)) ω) (P i) :=
    ((integrable_const (1 : ℝ)).indicator hB_meas).const_mul _
  have hdom_int : Integrable (fun ω ↦
      ε + t * (g ω - c) ^ 2 + (1 / (4 * t)) * B.indicator (fun _ ↦ (1 : ℝ)) ω) (P i) :=
    hlin_int.add hind_int
  have habs_int : Integrable (fun ω ↦ |g ω - c|) (P i) :=
    (hX_int.congr hg_ae).sub (integrable_const c) |>.abs
  have hbound : |∫ ω, X i ω ∂(P i) - c| ≤
      ε + t * K + (1 / (4 * t)) * ((P i) {ω | ε < |X i ω - c|}).toReal := by
    calc |∫ ω, X i ω ∂(P i) - c|
        = |∫ ω, (g ω - c) ∂(P i)| := by rw [hdiff_eq]
      _ ≤ ∫ ω, |g ω - c| ∂(P i) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω ↦ g ω - c)
      _ ≤ ∫ ω, (ε + t * (g ω - c) ^ 2 +
            (1 / (4 * t)) * B.indicator (fun _ ↦ (1 : ℝ)) ω) ∂(P i) :=
          integral_mono habs_int hdom_int hdom
      _ = ε + t * ∫ ω, (g ω - c) ^ 2 ∂(P i) +
            (1 / (4 * t)) * ((P i) B).toReal := by
          rw [integral_add hlin_int hind_int,
            integral_add (integrable_const ε) (hg_sub_sq_int.const_mul t),
            integral_const, integral_const_mul, integral_const_mul,
            integral_indicator hB_meas, setIntegral_const]
          simp [Measure.real_def]
      _ ≤ ε + t * K + (1 / (4 * t)) * ((P i) {ω | ε < |X i ω - c|}).toReal := by
          rw [hPB_eq]
          gcongr
  have htK : t * K = δ / 3 := by
    simp only [t]
    field_simp
  have hε_eq : ε = δ / 3 := rfl
  linarith

/-- **Variance vanishing from convergence in probability and uniform `L⁴` bound.** On varying
probability spaces along an arbitrary filter `l`, if `X i ∈ L⁴(P i)` has eventually uniformly
bounded fourth moments and converges in probability to a constant `c`, then `Var[X i; P i] → 0`. -/
theorem tendsto_variance_zero_of_tendsto_prob_const_of_bdd_pow_four
    {κ : Type*} {Ω : κ → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : κ) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : κ) → Ω i → ℝ} {c : ℝ} {l : Filter κ}
    (hX_L4 : ∀ i, MemLp (X i) 4 (P i))
    (hX_bdd : ∃ M : ℝ, ∀ᶠ i in l, ∫ ω, (X i ω) ^ 4 ∂(P i) ≤ M)
    (hX_prob : ∀ ε > 0, Tendsto (fun i ↦ (P i) {ω | ε < |X i ω - c|}) l (𝓝 0)) :
    Tendsto (fun i ↦ Var[X i; P i]) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hX_bdd
  have h4eq : ∀ r : ℝ, |r| ^ (4 : ℕ) = r ^ (4 : ℕ) := fun r ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hX_L2 : ∀ i, MemLp (X i) 2 (P i) := fun i ↦ (hX_L4 i).mono_exponent (by norm_num)
  have hX_sq_L2 : ∀ i, MemLp (fun ω ↦ (X i ω) ^ 2) 2 (P i) := fun i ↦ by
    have hmeas : AEStronglyMeasurable (fun ω ↦ (X i ω) ^ 2) (P i) :=
      (hX_L4 i).aestronglyMeasurable.pow 2
    rw [← integrable_norm_rpow_iff hmeas two_ne_zero ENNReal.ofNat_ne_top]
    have h4 : Integrable (fun ω ↦ ‖X i ω‖ ^ (4 : ℕ)) (P i) :=
      (hX_L4 i).integrable_norm_pow (by norm_num)
    refine h4.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs,
      h4eq]
    ring
  have hX_bdd_sq : ∃ M' : ℝ, ∀ᶠ i in l, ∫ ω, (X i ω) ^ 2 ∂(P i) ≤ M' := by
    refine ⟨1 + M, ?_⟩
    filter_upwards [hM] with i hiM
    have hsq_int : Integrable (fun ω ↦ (X i ω) ^ 2) (P i) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hX_L2 i).integrable_norm_pow two_ne_zero
    have h4_int : Integrable (fun ω ↦ (X i ω) ^ 4) (P i) := by
      have h4 := (hX_L4 i).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
      refine h4.congr (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, h4eq]
    have hpt : ∀ ω, (X i ω) ^ 2 ≤ 1 + (X i ω) ^ 4 := fun ω ↦ by
      nlinarith [sq_nonneg ((X i ω) ^ 2 - 1)]
    calc ∫ ω, (X i ω) ^ 2 ∂(P i)
        ≤ ∫ ω, (1 + (X i ω) ^ 4) ∂(P i) :=
          integral_mono hsq_int ((integrable_const 1).add h4_int) hpt
      _ = 1 + ∫ ω, (X i ω) ^ 4 ∂(P i) := by
          rw [integral_add (integrable_const 1) h4_int, integral_const]
          simp
      _ ≤ 1 + M := by linarith
  have hmean : Tendsto (fun i ↦ ∫ ω, X i ω ∂(P i)) l (𝓝 c) :=
    tendsto_integral_of_tendsto_prob_const_of_bdd_sq hX_L2 hX_bdd_sq hX_prob
  have hsq_prob : ∀ ε > 0, Tendsto (fun i ↦ (P i) {ω | ε < |(X i ω) ^ 2 - c ^ 2|}) l (𝓝 0) :=
    tendsto_prob_comp_of_continuousWithinAt (U := Set.univ) (y₀ := c) (g := fun x : ℝ ↦ x ^ 2)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ trivial)
      (fun ε hε ↦ by simpa only [Real.dist_eq] using hX_prob ε hε)
      (continuous_pow 2).continuousWithinAt
  have hsq_bdd : ∃ M' : ℝ, ∀ᶠ i in l, ∫ ω, ((X i ω) ^ 2) ^ 2 ∂(P i) ≤ M' := by
    refine ⟨M, ?_⟩
    filter_upwards [hM] with i hiM
    have heq : (fun ω ↦ ((X i ω) ^ 2) ^ 2) = fun ω ↦ (X i ω) ^ 4 := by
      funext ω; ring
    rwa [heq]
  have hsq_mean : Tendsto (fun i ↦ ∫ ω, (X i ω) ^ 2 ∂(P i)) l (𝓝 (c ^ 2)) :=
    tendsto_integral_of_tendsto_prob_const_of_bdd_sq hX_sq_L2 hsq_bdd hsq_prob
  have hvar_eq : ∀ i, Var[X i; P i] =
      ∫ ω, (X i ω) ^ 2 ∂(P i) - (∫ ω, X i ω ∂(P i)) ^ 2 := fun i ↦ by
    simpa only [Pi.pow_apply] using variance_eq_sub (hX_L2 i)
  simp_rw [hvar_eq]
  simpa only [sub_self] using hsq_mean.sub (hmean.pow 2)

end ConvergenceInProbability

/-! ### 5. Unconditional nontrivial witness and sharpness counterexample -/

section Witnesses

/-- **Nontrivial discontinuous witness on `EuclideanSpace ℝ (Fin 2)`.** The discontinuous
half-space indicator `f = Set.indicator {x | 0 ≤ x 0} 1` is measurable and bounded, and its
expectations against `multivariateGaussian 0 ((1 + 1 / (n + 1)) • 1)` converge to its expectation
against `multivariateGaussian 0 1`. -/
theorem exists_tendsto_integral_multivariateGaussian_discontinuous_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (S : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (S₀ : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ Continuous f ∧
      Measurable f ∧
      (∀ x, |f x| ≤ 1 * (1 + ‖x‖ ^ 0)) ∧
      S₀.PosDef ∧
      (∀ n, (S n).PosSemidef) ∧
      Tendsto S atTop (𝓝 S₀) ∧
      Tendsto (fun n ↦ ∫ x, f x ∂multivariateGaussian 0 (S n)) atTop
        (𝓝 (∫ x, f x ∂multivariateGaussian 0 S₀)) := by
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ (1 + 1 / ((n : ℝ) + 1)) • 1
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA_meas : MeasurableSet A :=
    measurableSet_le measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hf_meas : Measurable f := measurable_const.indicator hA_meas
  have hf_bound : ∀ x : EuclideanSpace ℝ (Fin 2), |f x| ≤ 1 * (1 + ‖x‖ ^ 0) := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hf_not_cont : ¬ Continuous f := by
    intro hcont
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let v : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (-(1 / ((n : ℝ) + 1))) • e₀
    have hv_tend : Tendsto v atTop (𝓝 0) := by
      have hsc : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [neg_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      simpa only [zero_smul] using hsc.smul_const e₀
    have hfv_tend : Tendsto (fun n ↦ f (v n)) atTop (𝓝 (f 0)) :=
      (hcont.tendsto 0).comp hv_tend
    have hfv_zero : ∀ n, f (v n) = 0 := fun n ↦ by
      have hnot : v n ∉ A := by
        change ¬ (0 ≤ (v n) 0)
        have hval : (v n) 0 = -(1 / ((n : ℝ) + 1)) := by
          simp [v, e₀]
        rw [hval, not_le]
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact Set.indicator_of_notMem hnot _
    have hf0 : f 0 = 1 :=
      Set.indicator_of_mem (by change (0 : ℝ) ≤ (0 : EuclideanSpace ℝ (Fin 2)) 0; simp) _
    simp_rw [hfv_zero, hf0] at hfv_tend
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hfv_tend
    norm_num at h01
  have hS₀_pd : S₀.PosDef := Matrix.PosDef.one
  have hS_psd : ∀ n, (S n).PosSemidef := fun n ↦
    Matrix.PosSemidef.one.smul (by positivity)
  have hS_tend : Tendsto S atTop (𝓝 S₀) := by
    have hsc : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [S, S₀, one_smul] using hsc.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)
  exact ⟨f, S, S₀, hf_not_cont, hf_meas, hf_bound, hS₀_pd, hS_psd, hS_tend,
    tendsto_integral_multivariateGaussian_of_posDef hS_tend (Eventually.of_forall hS_psd)
      hS₀_pd hf_meas hf_bound⟩

/-- **Sharpness counterexample without kernel containment on `EuclideanSpace ℝ (Fin 2)`.** For the
measurable bounded indicator `f = Set.indicator {0} 1` and nondegenerate covariances
`S n = (1 / (n + 1)) • 1 → 0`, every `∫ x, f x ∂multivariateGaussian 0 (S n)` equals `0` whereas
`∫ x, f x ∂multivariateGaussian 0 0 = 1`. -/
theorem exists_not_tendsto_integral_multivariateGaussian_without_ker_le :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (S : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (S₀ : Matrix (Fin 2) (Fin 2) ℝ),
      Measurable f ∧
      (∀ x, |f x| ≤ 1 * (1 + ‖x‖ ^ 0)) ∧
      S₀.PosSemidef ∧
      (∀ n, (S n).PosSemidef) ∧
      Tendsto S atTop (𝓝 S₀) ∧
      (∀ n, ∫ x, f x ∂multivariateGaussian 0 (S n) = 0) ∧
      (∫ x, f x ∂multivariateGaussian 0 S₀ = 1) ∧
      ¬ Tendsto (fun n ↦ ∫ x, f x ∂multivariateGaussian 0 (S n)) atTop
        (𝓝 (∫ x, f x ∂multivariateGaussian 0 S₀)) := by
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := {0}
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := Z.indicator (fun _ ↦ (1 : ℝ))
  let S : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) • 1
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hf_meas : Measurable f := measurable_const.indicator (measurableSet_singleton 0)
  have hf_bound : ∀ x : EuclideanSpace ℝ (Fin 2), |f x| ≤ 1 * (1 + ‖x‖ ^ 0) := fun x ↦ by
    by_cases hx : x = 0 <;> simp [f, Z, hx]
  have hS_pd : ∀ n, (S n).PosDef := fun n ↦ Matrix.PosDef.one.smul (by positivity)
  have hS_psd : ∀ n, (S n).PosSemidef := fun n ↦ (hS_pd n).posSemidef
  have hS_tend : Tendsto S atTop (𝓝 S₀) := by
    simpa only [S, S₀, zero_smul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
        (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hint_n : ∀ n, ∫ x, f x ∂multivariateGaussian 0 (S n) = 0 := fun n ↦ by
    rw [integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, TauCeti.Probability.multivariateGaussian_eq_withDensity (hS_pd n) 0,
      withDensity_apply _ (measurableSet_singleton 0)]
    have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin 2))) {0} = 0 := measure_singleton 0
    rw [Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure, ENNReal.toReal_zero]
  have hint_0 : ∫ x, f x ∂multivariateGaussian 0 S₀ = 1 := by
    rw [TauCeti.Probability.multivariateGaussian_zero_right, integral_dirac]
    simp [f, Z]
  refine ⟨f, S, S₀, hf_meas, hf_bound, Matrix.PosSemidef.zero, hS_psd, hS_tend, hint_n, hint_0, ?_⟩
  simp_rw [hint_n, hint_0]
  intro htend
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at h01

end Witnesses

end ProbabilityTheory

end
