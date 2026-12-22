/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.Renyi.Composition
public import PaperLib.InformationTheory.Renyi.Gaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate Gaussian Mechanism and Adaptive Differential Privacy Composition

This module establishes the second-moment trace identity for multivariate Gaussian laws, the
single-step $(\varepsilon, \delta)$-differential privacy guarantee of the isotropic multivariate
Gaussian mechanism on $L_2$-sensitive queries, multi-round adaptive Gaussian transcript composition
both for Markov transition kernels and for independent `Measure.pi`-seeded recursions
(`InformationTheory.IsSeedDifferentiallyPrivate`), and concrete positive and negative sharpness
witnesses.

## Main declarations

* `InformationTheory.integral_norm_sub_sq_multivariateGaussian`,
  `InformationTheory.integral_norm_sub_sq_multivariateGaussian_smul_one`,
  `InformationTheory.integral_norm_sq_multivariateGaussian_zero_smul_one`,
  `InformationTheory.integral_norm_sq_multivariateGaussian_smul_one`: exact trace and isotropic
  squared-norm second moments for `ProbabilityTheory.multivariateGaussian`.
* `InformationTheory.isApproxIndistinguishable_multivariateGaussian_smul_one`,
  `InformationTheory.isApproxIndistinguishable_multivariateGaussian_smul_one_of_le_two_log`,
  `InformationTheory.isDifferentiallyPrivate_gaussianMechanism`: single-step $(\varepsilon, \delta)$
  indistinguishability and differential privacy for the isotropic Gaussian mechanism on
  $L_2$-sensitive queries.
* `InformationTheory.adaptiveTranscriptMeasure`,
  `InformationTheory.renyiDiv_adaptiveTranscriptMeasure_le`,
  `InformationTheory.isApproxIndistinguishable_adaptiveTranscriptMeasure`: $k$-round adaptive
  Markov kernel transcript composition in supercritical Rényi divergence and
  $(\varepsilon, \delta)$-indistinguishability.
* `InformationTheory.adaptiveSeedTranscript`,
  `InformationTheory.measurable_adaptiveSeedTranscript`,
  `InformationTheory.map_adaptiveSeedTranscript_eq`,
  `InformationTheory.isSeedDifferentiallyPrivate_adaptiveGaussian`: equivalence between
  `Measure.pi`-seeded adaptive recursions and composition-product transcript measures, yielding
  $(\varepsilon, \delta)$-seed differential privacy for multi-round adaptive Gaussian mechanisms.
* `InformationTheory.isDifferentiallyPrivate_gaussianMechanism_witness`,
  `InformationTheory.not_isDifferentiallyPrivate_gaussianMechanism_zero_delta`: positive and
  negative witnesses illustrating non-vacuity and essentiality of $\delta > 0$.

## References

* Egor Shulgin, Sarit Khirirat, Peter Richtárik, *Smoothed Normalization for Efficient
  Distributed Private Optimization*, arXiv:2502.13482 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace InformationTheory

/-! ### Second moments of multivariate Gaussian measures -/

section GaussianMoments

private lemma integrable_coord_sub_sq_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ (x i - m i) ^ 2) (multivariateGaussian m S) := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hS (i := i)
  have hint : Integrable (fun t : ℝ ↦ (t - m i) ^ 2)
      (gaussianReal (m i) (S i i).toNNReal) := by
    have hmem : MemLp (fun t : ℝ ↦ t - m i) 2 (gaussianReal (m i) (S i i).toNNReal) :=
      (memLp_id_gaussianReal' (μ := m i) (v := (S i i).toNNReal) 2 ENNReal.ofNat_ne_top).sub
        (memLp_const (m i))
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  exact hmp.integrable_comp_of_integrable hint

private lemma integral_coord_sub_sq_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    ∫ x : EuclideanSpace ℝ ι, (x i - m i) ^ 2 ∂multivariateGaussian m S = S i i := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hS (i := i)
  have hcomp : ∫ x : EuclideanSpace ℝ ι, (x i - m i) ^ 2 ∂multivariateGaussian m S =
      ∫ t : ℝ, (t - m i) ^ 2 ∂gaussianReal (m i) (S i i).toNNReal := by
    rw [← hmp.map_eq, integral_map (by fun_prop) (by fun_prop)]
  rw [hcomp]
  have hmom := integral_sub_pow_two_mul_gaussianReal (m i) (S i i).toNNReal 1
  simp only [mul_one, Nat.reduceSubDiff, pow_one] at hmom
  norm_num [Nat.doubleFactorial] at hmom
  rw [hmom]
  exact Real.coe_toNNReal (S i i) hS.diag_nonneg

/-- **Trace second-moment identity for multivariate Gaussians**: for any positive-semidefinite
covariance matrix $S$ on a finite index type $\iota$,
$\mathbb{E}_{X \sim \mathcal{N}(m, S)}[\|X - m\|^2] = \mathrm{tr}(S)$. -/
theorem integral_norm_sub_sq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    ∫ x, ‖x - m‖ ^ 2 ∂multivariateGaussian m S = S.trace := by
  have hnorm : ∀ x : EuclideanSpace ℝ ι, ‖x - m‖ ^ 2 = ∑ i : ι, (x i - m i) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [integral_finsetSum Finset.univ
    fun i _ ↦ integrable_coord_sub_sq_multivariateGaussian m hS i]
  simp_rw [integral_coord_sub_sq_multivariateGaussian m hS]
  rfl

/-- **Isotropic centered second moment**: for $X \sim \mathcal{N}(m, \sigma^2 I_\iota)$,
$\mathbb{E}[\|X - m\|^2] = |\iota|\,\sigma^2$. -/
theorem integral_norm_sub_sq_multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (σ : ℝ) :
    ∫ x, ‖x - m‖ ^ 2 ∂multivariateGaussian m ((σ ^ 2) • (1 : Matrix ι ι ℝ)) =
      (Fintype.card ι : ℝ) * σ ^ 2 := by
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  rw [integral_norm_sub_sq_multivariateGaussian m hS, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, mul_comm]

/-- **Isotropic zero-mean second moment**: for $Z \sim \mathcal{N}(0, \sigma^2 I_\iota)$,
$\mathbb{E}[\|Z\|^2] = |\iota|\,\sigma^2$. -/
theorem integral_norm_sq_multivariateGaussian_zero_smul_one' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) ((σ ^ 2) • (1 : Matrix ι ι ℝ)) =
      (Fintype.card ι : ℝ) * σ ^ 2 := by
  simpa using integral_norm_sub_sq_multivariateGaussian_smul_one (0 : EuclideanSpace ℝ ι) σ

/-- **Isotropic raw second moment**: for $X \sim \mathcal{N}(m, \sigma^2 I_\iota)$,
$\mathbb{E}[\|X\|^2] = \|m\|^2 + |\iota|\,\sigma^2$. -/
theorem integral_norm_sq_multivariateGaussian_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (σ : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂multivariateGaussian m ((σ ^ 2) • (1 : Matrix ι ι ℝ)) =
      ‖m‖ ^ 2 + (Fintype.card ι : ℝ) * σ ^ 2 := by
  let S : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  let μ := multivariateGaussian m S
  have hint_sub : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x - m‖ ^ 2) μ := by
    have hnorm : (fun x : EuclideanSpace ℝ ι ↦ ‖x - m‖ ^ 2) = fun x ↦ ∑ i : ι, (x i - m i) ^ 2 :=
      funext fun x ↦ by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    exact integrable_finsetSum Finset.univ
      fun i _ ↦ integrable_coord_sub_sq_multivariateGaussian m hS i
  have hint_coord : ∀ i : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦ x i - m i) μ := by
    intro i
    have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hS (i := i)
    have hint1 : Integrable (fun t : ℝ ↦ t - m i) (gaussianReal (m i) (S i i).toNNReal) :=
      ((memLp_id_gaussianReal' (μ := m i) (v := (S i i).toNNReal) 1
        ENNReal.one_ne_top).integrable le_rfl).sub (integrable_const (m i))
    exact hmp.integrable_comp_of_integrable hint1
  have hinner_eq : ∀ x : EuclideanSpace ℝ ι,
      2 * ⟪x - m, m⟫ = ∑ i : ι, (2 * m i) * (x i - m i) := fun x ↦ by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hint_inner : Integrable (fun x : EuclideanSpace ℝ ι ↦ 2 * ⟪x - m, m⟫) μ := by
    have hfun : (fun x : EuclideanSpace ℝ ι ↦ 2 * ⟪x - m, m⟫) =
        fun x ↦ ∑ i : ι, (2 * m i) * (x i - m i) := funext hinner_eq
    rw [hfun]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hint_coord i).const_mul (2 * m i)
  have hinner_zero : ∫ x, 2 * ⟪x - m, m⟫ ∂μ = 0 := by
    have hfun : (fun x : EuclideanSpace ℝ ι ↦ 2 * ⟪x - m, m⟫) =
        fun x ↦ ∑ i : ι, (2 * m i) * (x i - m i) := funext hinner_eq
    rw [hfun, integral_finsetSum Finset.univ fun i _ ↦ (hint_coord i).const_mul (2 * m i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [μ]
    have hmp := measurePreserving_eval_multivariateGaussian (μ := m) hS (i := i)
    have hint_id : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) (multivariateGaussian m S) :=
      hmp.integrable_comp_of_integrable
        ((memLp_id_gaussianReal' (μ := m i) (v := (S i i).toNNReal) 1
          ENNReal.one_ne_top).integrable le_rfl)
    rw [integral_const_mul, integral_sub hint_id (integrable_const (m i)),
      integral_eval_multivariateGaussian m S i, integral_const]
    simp
  have hfun_decomp : (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) =
      fun x ↦ ‖x - m‖ ^ 2 + 2 * ⟪x - m, m⟫ + ‖m‖ ^ 2 := funext fun x ↦ by
    have h := norm_add_sq_real (x - m) m
    simpa [sub_add_cancel] using h
  dsimp only [μ] at hint_sub hint_inner
  rw [hfun_decomp,
    integral_add (f := fun x ↦ ‖x - m‖ ^ 2 + 2 * ⟪x - m, m⟫) (g := fun _ ↦ ‖m‖ ^ 2)
      (hint_sub.add hint_inner) (integrable_const _),
    integral_add (f := fun x ↦ ‖x - m‖ ^ 2) (g := fun x ↦ 2 * ⟪x - m, m⟫)
      hint_sub hint_inner,
    hinner_zero, integral_const]
  dsimp only [S]
  rw [integral_norm_sub_sq_multivariateGaussian_smul_one m σ]
  simp only [probReal_univ, one_smul, add_zero]
  ring

end GaussianMoments

/-! ### Single-step isotropic multivariate Gaussian mechanism DP -/

section SingleStepGaussianDP

/-- **Single-step isotropic multivariate Gaussian $(\varepsilon, \delta)$-indistinguishability**:
for $\varepsilon > 0$, $\delta \in (0, 1)$, $\|m_1 - m_2\| \le \Delta$, and
$\sigma \ge \Delta \sqrt{\frac{1 + 2\log(1/\delta)/\varepsilon}{\varepsilon}}$, the isotropic
Gaussian laws $\mathcal{N}(m_1, \sigma^2 I)$ and $\mathcal{N}(m_2, \sigma^2 I)$ satisfy
`IsApproxIndistinguishable ε δ`. -/
theorem isApproxIndistinguishable_multivariateGaussian_smul_one' {ι : Type*} [Fintype ι]
    [DecidableEq ι] (m₁ m₂ : EuclideanSpace ℝ ι) {Δ σ ε δ : ℝ}
    (hΔ : ‖m₁ - m₂‖ ≤ Δ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ : Δ * Real.sqrt ((1 + 2 * Real.log (1 / δ) / ε) / ε) ≤ σ) :
    IsApproxIndistinguishable ε δ
      (multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  have hΔ_nonneg : 0 ≤ Δ := (norm_nonneg _).trans hΔ
  rcases hΔ_nonneg.eq_or_lt with hΔ0 | hΔ_pos
  · have hm_eq : m₁ = m₂ := sub_eq_zero.mp (norm_le_zero_iff.mp (hΔ0 ▸ hΔ))
    subst hm_eq
    exact isApproxIndistinguishable_refl _ hε.le hδ0.le
  · have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
    let q : ℝ := 1 + 2 * Real.log (1 / δ) / ε
    have hq : 1 < q := by dsimp [q]; linarith [div_pos (mul_pos zero_lt_two hlog_pos) hε]
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hrad_pos : 0 < q / ε := div_pos hq0 hε
    have hσ_pos : 0 < σ := lt_of_lt_of_le (mul_pos hΔ_pos (Real.sqrt_pos.mpr hrad_pos)) hσ
    have hsq : Δ ^ 2 * (q / ε) ≤ σ ^ 2 := by
      have hmul : 0 ≤ Δ * Real.sqrt (q / ε) := mul_nonneg hΔ_nonneg (Real.sqrt_nonneg _)
      calc
        Δ ^ 2 * (q / ε) = (Δ * Real.sqrt (q / ε)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hrad_pos.le]
        _ ≤ σ ^ 2 := pow_le_pow_left₀ hmul hσ 2
    have hrenyi_bound : q * Δ ^ 2 / (2 * σ ^ 2) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      have hmul_ε : Δ ^ 2 * q ≤ σ ^ 2 * ε := by
        have := mul_le_mul_of_nonneg_right hsq hε.le
        rwa [mul_assoc, div_mul_cancel₀ q hε.ne'] at this
      linarith
    have h12 : renyiDiv (ENNReal.ofReal q)
        (multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) ≤
        ENNReal.ofReal (ε / 2) := by
      rw [renyiDiv_multivariateGaussian_smul_one m₁ m₂ hσ_pos.ne' hq0]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnorm_sq : ‖m₁ - m₂‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ 2
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_sq hq0.le)
        (by positivity)).trans hrenyi_bound
    have h21 : renyiDiv (ENNReal.ofReal q)
        (multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
        (multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) ≤
        ENNReal.ofReal (ε / 2) := by
      rw [renyiDiv_multivariateGaussian_smul_one m₂ m₁ hσ_pos.ne' hq0, norm_sub_rev]
      refine ENNReal.ofReal_le_ofReal ?_
      have hnorm_sq : ‖m₁ - m₂‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ 2
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_sq hq0.le)
        (by positivity)).trans hrenyi_bound
    exact isApproxIndistinguishable_of_renyiDiv_half hε hδ0 hδ1 h12 h21

/-- **Standard regime isotropic Gaussian $(\varepsilon, \delta)$-indistinguishability**:
for $0 < \varepsilon \le 2 \log(1/\delta)$, $\delta \in (0, 1)$, $\|m_1 - m_2\| \le \Delta$, and
$\sigma \ge \frac{2 \Delta \sqrt{\log(1/\delta)}}{\varepsilon}$, the isotropic Gaussian laws
$\mathcal{N}(m_1, \sigma^2 I)$ and $\mathcal{N}(m_2, \sigma^2 I)$ are
$(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_multivariateGaussian_smul_one_of_le_two_log {ι : Type*}
    [Fintype ι] [DecidableEq ι] (m₁ m₂ : EuclideanSpace ℝ ι) {Δ σ ε δ : ℝ}
    (hΔ : ‖m₁ - m₂‖ ≤ Δ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hε_log : ε ≤ 2 * Real.log (1 / δ))
    (hσ : 2 * Δ * Real.sqrt (Real.log (1 / δ)) / ε ≤ σ) :
    IsApproxIndistinguishable ε δ
      (multivariateGaussian m₁ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian m₂ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hrad_le : (1 + 2 * Real.log (1 / δ) / ε) / ε ≤ 4 * Real.log (1 / δ) / ε ^ 2 := by
    have h1 : 1 ≤ 2 * Real.log (1 / δ) / ε := (one_le_div hε).mpr hε_log
    have hnum : 1 + 2 * Real.log (1 / δ) / ε ≤ 4 * Real.log (1 / δ) / ε := by
      have h4 : 4 * Real.log (1 / δ) / ε = 2 * (2 * Real.log (1 / δ) / ε) := by ring
      linarith
    calc
      (1 + 2 * Real.log (1 / δ) / ε) / ε ≤ (4 * Real.log (1 / δ) / ε) / ε :=
        div_le_div_of_nonneg_right hnum hε.le
      _ = 4 * Real.log (1 / δ) / ε ^ 2 := by ring
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hsqrt_le : Real.sqrt ((1 + 2 * Real.log (1 / δ) / ε) / ε) ≤
      2 * Real.sqrt (Real.log (1 / δ)) / ε := by
    calc
      Real.sqrt ((1 + 2 * Real.log (1 / δ) / ε) / ε)
          ≤ Real.sqrt (4 * Real.log (1 / δ) / ε ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt (4 * Real.log (1 / δ)) / Real.sqrt (ε ^ 2) := Real.sqrt_div (by positivity) _
      _ = (2 * Real.sqrt (Real.log (1 / δ))) / ε := by
          rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq hε.le]
  have hσ' : Δ * Real.sqrt ((1 + 2 * Real.log (1 / δ) / ε) / ε) ≤ σ := by
    calc
      Δ * Real.sqrt ((1 + 2 * Real.log (1 / δ) / ε) / ε)
          ≤ Δ * (2 * Real.sqrt (Real.log (1 / δ)) / ε) :=
        mul_le_mul_of_nonneg_left hsqrt_le ((norm_nonneg _).trans hΔ)
      _ = 2 * Δ * Real.sqrt (Real.log (1 / δ)) / ε := by ring
      _ ≤ σ := hσ
  exact isApproxIndistinguishable_multivariateGaussian_smul_one' m₁ m₂ hΔ hε hδ0 hδ1 hσ'

/-- **Single-step Gaussian mechanism $(\varepsilon, \delta)$-differential privacy**: for any
$L_2$-sensitivity-$\Delta$ query $f : (\mathrm{Fin}\,n \to Z) \to \mathbb{R}^\iota$, adding
isotropic Gaussian noise $\mathcal{N}(0, \sigma^2 I)$ with
$\sigma \ge \Delta \sqrt{\frac{1 + 2\log(1/\delta)/\varepsilon}{\varepsilon}}$ satisfies
`IsDifferentiallyPrivate _ ε δ`. -/
theorem isDifferentiallyPrivate_gaussianMechanism' {Z ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (f : (Fin n → Z) → EuclideanSpace ℝ ι) {Δ σ ε δ : ℝ}
    (hsens : ∀ S S' : Fin n → Z, AdjacentDatasets S S' → ‖f S - f S'‖ ≤ Δ)
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hσ : Δ * Real.sqrt ((1 + 2 * Real.log (1 / δ) / ε) / ε) ≤ σ) :
    IsDifferentiallyPrivate
      (fun S ↦ multivariateGaussian (f S) ((σ ^ 2) • (1 : Matrix ι ι ℝ))) ε δ := by
  rw [isDifferentiallyPrivate_iff]
  intro S S' hAdj
  exact isApproxIndistinguishable_multivariateGaussian_smul_one' (f S) (f S')
    (hsens S S' hAdj) hε hδ0 hδ1 hσ

end SingleStepGaussianDP

/-! ### Multi-round adaptive composition and seed-based Gaussian transcripts -/

section AdaptiveGaussianComposition

private lemma measurable_snoc {Y : Type*} [MeasurableSpace Y] (k : ℕ) :
    Measurable fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2 := by
  rw [measurable_pi_iff]
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using measurable_snd
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply (X := fun _ : Fin k ↦ Y) j).comp measurable_fst

/-- Recursive $k$-round adaptive transcript measure generated by a sequence of Markov kernels
$\kappa_t : (\mathrm{Fin}\,t \to Y) \to \mathrm{Measure}\,Y$ via `compProd` and `Fin.snoc`. -/
noncomputable def adaptiveTranscriptMeasure' {Y : Type*} [MeasurableSpace Y]
    (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y) : (k : ℕ) → Measure (Fin k → Y)
  | 0 => Measure.dirac Fin.elim0
  | k + 1 => ((adaptiveTranscriptMeasure' κ k) ⊗ₘ (κ k)).map
      fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2

@[local simp]
private lemma adaptiveTranscriptMeasure_zero {Y : Type*} [MeasurableSpace Y]
    (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y) :
    adaptiveTranscriptMeasure' κ 0 = Measure.dirac Fin.elim0 := rfl

@[simp]
lemma adaptiveTranscriptMeasure_succ' {Y : Type*} [MeasurableSpace Y]
    (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y) (k : ℕ) :
    adaptiveTranscriptMeasure' κ (k + 1) =
      ((adaptiveTranscriptMeasure' κ k) ⊗ₘ (κ k)).map
        fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2 := rfl

/-- Each $k$-round adaptive transcript measure of Markov kernels is a probability measure. -/
instance adaptiveTranscriptMeasure_isProbabilityMeasure {Y : Type*} [MeasurableSpace Y]
    (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y) [∀ t, IsMarkovKernel (κ t)] (k : ℕ) :
    IsProbabilityMeasure (adaptiveTranscriptMeasure' κ k) := by
  induction k with
  | zero => dsimp [adaptiveTranscriptMeasure']; infer_instance
  | succ k ih =>
    dsimp [adaptiveTranscriptMeasure']
    have hcomp : IsProbabilityMeasure (adaptiveTranscriptMeasure' κ k ⊗ₘ κ k) := inferInstance
    have hmeas : AEMeasurable
        (fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2)
        (adaptiveTranscriptMeasure' κ k ⊗ₘ κ k) :=
      (measurable_snoc k).aemeasurable
    infer_instance

/-- **$k$-round adaptive Rényi divergence composition**: if two sequences of Markov kernels
$\kappa_1, \kappa_2$ satisfy $D_q(\kappa_1(t, h) \Vert \kappa_2(t, h)) \le c$ at every round
$t < k$ and prefix $h \in Y^t$ ($q > 1$), then the $k$-round transcript measures satisfy
$D_q(\mathrm{Transcript}_k(\kappa_1) \Vert \mathrm{Transcript}_k(\kappa_2)) \le k \cdot c$. -/
theorem renyiDiv_adaptiveTranscriptMeasure_le {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (κ₁ κ₂ : ∀ t : ℕ, Kernel (Fin t → Y) Y) [∀ t, IsMarkovKernel (κ₁ t)]
    [∀ t, IsMarkovKernel (κ₂ t)] {q : ℝ} (hq : 1 < q) {c : ℝ≥0∞} (k : ℕ)
    (hstep : ∀ t : ℕ, t < k → ∀ h : Fin t → Y,
      renyiDiv (ENNReal.ofReal q) (κ₁ t h) (κ₂ t h) ≤ c) :
    renyiDiv (ENNReal.ofReal q) (adaptiveTranscriptMeasure' κ₁ k)
        (adaptiveTranscriptMeasure' κ₂ k) ≤ (k : ℕ) • c := by
  induction k with
  | zero =>
    simp [renyiDiv_self]
  | succ k ih =>
    have hih := ih fun t ht h ↦ hstep t (Nat.lt_succ_of_lt ht) h
    have hcomp : renyiDiv (ENNReal.ofReal q)
        (adaptiveTranscriptMeasure' κ₁ k ⊗ₘ κ₁ k)
        (adaptiveTranscriptMeasure' κ₂ k ⊗ₘ κ₂ k) ≤
        renyiDiv (ENNReal.ofReal q) (adaptiveTranscriptMeasure' κ₁ k)
          (adaptiveTranscriptMeasure' κ₂ k) + c :=
      renyiDiv_compProd_le' hq (hstep k (Nat.lt_succ_self k))
    rw [adaptiveTranscriptMeasure_succ', adaptiveTranscriptMeasure_succ']
    calc
      renyiDiv (ENNReal.ofReal q)
          ((adaptiveTranscriptMeasure' κ₁ k ⊗ₘ κ₁ k).map
            fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2)
          ((adaptiveTranscriptMeasure' κ₂ k ⊗ₘ κ₂ k).map
            fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2)
          ≤ renyiDiv (ENNReal.ofReal q)
              (adaptiveTranscriptMeasure' κ₁ k ⊗ₘ κ₁ k)
              (adaptiveTranscriptMeasure' κ₂ k ⊗ₘ κ₂ k) :=
        renyiDiv_map_le (ENNReal.ofReal q) (measurable_snoc k)
      _ ≤ renyiDiv (ENNReal.ofReal q) (adaptiveTranscriptMeasure' κ₁ k)
            (adaptiveTranscriptMeasure' κ₂ k) + c := hcomp
      _ ≤ (k : ℕ) • c + c := add_le_add hih le_rfl
      _ = (k + 1) • c := by rw [succ_nsmul]

/-- **$k$-round adaptive $(\varepsilon, \delta)$-indistinguishability**: if $\varepsilon > 0$,
$\delta \in (0, 1)$, $q = 1 + \frac{2\log(1/\delta)}{\varepsilon}$, and both directions of step
Rényi divergence satisfy $D_q(\kappa_1(t, h) \Vert \kappa_2(t, h)) \le \rho$ and
$D_q(\kappa_2(t, h) \Vert \kappa_1(t, h)) \le \rho$ with $k \rho \le \varepsilon / 2$, then the
$k$-round adaptive transcripts are $(\varepsilon, \delta)$-indistinguishable. -/
theorem isApproxIndistinguishable_adaptiveTranscriptMeasure' {Y : Type*} [MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y]
    (κ₁ κ₂ : ∀ t : ℕ, Kernel (Fin t → Y) Y) [∀ t, IsMarkovKernel (κ₁ t)]
    [∀ t, IsMarkovKernel (κ₂ t)] {ε δ ρ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ)
    (hkρ : (k : ℝ) * ρ ≤ ε / 2)
    (h12 : ∀ t : ℕ, t < k → ∀ h : Fin t → Y,
      renyiDiv (ENNReal.ofReal (1 + 2 * Real.log (1 / δ) / ε)) (κ₁ t h) (κ₂ t h) ≤
        ENNReal.ofReal ρ)
    (h21 : ∀ t : ℕ, t < k → ∀ h : Fin t → Y,
      renyiDiv (ENNReal.ofReal (1 + 2 * Real.log (1 / δ) / ε)) (κ₂ t h) (κ₁ t h) ≤
        ENNReal.ofReal ρ) :
    IsApproxIndistinguishable ε δ (adaptiveTranscriptMeasure' κ₁ k)
      (adaptiveTranscriptMeasure' κ₂ k) := by
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  let q : ℝ := 1 + 2 * Real.log (1 / δ) / ε
  have hq : 1 < q := by dsimp [q]; linarith [div_pos (mul_pos zero_lt_two hlog_pos) hε]
  have hnsmul : (k : ℕ) • ENNReal.ofReal ρ ≤ ENNReal.ofReal (ε / 2) := by
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    exact ENNReal.ofReal_le_ofReal hkρ
  exact isApproxIndistinguishable_of_renyiDiv_half hε hδ0 hδ1
    ((renyiDiv_adaptiveTranscriptMeasure_le κ₁ κ₂ hq k h12).trans hnsmul)
    ((renyiDiv_adaptiveTranscriptMeasure_le κ₂ κ₁ hq k h21).trans hnsmul)

/-- Deterministic $k$-round adaptive transcript map driven by per-round i.i.d. random seeds
$\omega \in \Omega^k$ and measurable transition maps `step t : (Fin t → Y) → Ω → Y`. -/
def adaptiveSeedTranscript {Ω Y : Type*} (step : ∀ t : ℕ, (Fin t → Y) → Ω → Y) :
    (k : ℕ) → (Fin k → Ω) → (Fin k → Y)
  | 0, _ => Fin.elim0
  | k + 1, ω =>
      let prev := adaptiveSeedTranscript step k (fun j : Fin k ↦ ω (Fin.castSucc j))
      Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) prev (step k prev (ω (Fin.last k)))

@[simp]
lemma adaptiveSeedTranscript_zero {Ω Y : Type*} (step : ∀ t : ℕ, (Fin t → Y) → Ω → Y)
    (ω : Fin 0 → Ω) :
    adaptiveSeedTranscript step 0 ω = Fin.elim0 := rfl

@[simp]
lemma adaptiveSeedTranscript_succ {Ω Y : Type*} (step : ∀ t : ℕ, (Fin t → Y) → Ω → Y)
    (k : ℕ) (ω : Fin (k + 1) → Ω) :
    adaptiveSeedTranscript step (k + 1) ω =
      let prev := adaptiveSeedTranscript step k (fun j : Fin k ↦ ω (Fin.castSucc j))
      Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) prev (step k prev (ω (Fin.last k))) := rfl

/-- Measurability of the $k$-round adaptive seed transcript map when every round transition map is
jointly measurable. -/
theorem measurable_adaptiveSeedTranscript {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] {step : ∀ t : ℕ, (Fin t → Y) → Ω → Y}
    (hstep : ∀ t : ℕ, Measurable (Function.uncurry (step t))) (k : ℕ) :
    Measurable (adaptiveSeedTranscript step k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hprev : Measurable fun ω : Fin (k + 1) → Ω ↦
        adaptiveSeedTranscript step k (fun j : Fin k ↦ ω (Fin.castSucc j)) :=
      ih.comp (measurable_pi_iff.2 fun j ↦ measurable_pi_apply (Fin.castSucc j))
    have hlast : Measurable fun ω : Fin (k + 1) → Ω ↦
        step k (adaptiveSeedTranscript step k (fun j : Fin k ↦ ω (Fin.castSucc j)))
          (ω (Fin.last k)) :=
      (hstep k).comp (hprev.prodMk (measurable_pi_apply (Fin.last k)))
    exact (measurable_snoc k).comp (hprev.prodMk hlast)

private lemma pi_eq_map_snoc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ) :
    (Measure.pi fun _ : Fin (k + 1) ↦ μ) =
      ((Measure.pi fun _ : Fin k ↦ μ).prod μ).map
        fun p : (Fin k → Ω) × Ω ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Ω) p.1 p.2 := by
  let e : (Fin (k + 1) → Ω) ≃ᵐ (Fin k → Ω) × Ω :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Ω) (Fin.last k)).trans
      MeasurableEquiv.prodComm
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ Ω) (Fin.last k))
      (Measure.pi fun _ : Fin (k + 1) ↦ μ) (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) (Fin.last k)
  have hmp2 : MeasurePreserving MeasurableEquiv.prodComm
      (μ.prod (Measure.pi fun _ : Fin k ↦ μ)) ((Measure.pi fun _ : Fin k ↦ μ).prod μ) :=
    Measure.measurePreserving_swap
  have hcomp : MeasurePreserving e.symm ((Measure.pi fun _ : Fin k ↦ μ).prod μ)
      (Measure.pi fun _ : Fin (k + 1) ↦ μ) :=
    (hmp2.comp hmp1).symm
  have hfun : (e.symm : (Fin k → Ω) × Ω → Fin (k + 1) → Ω) =
      fun p : (Fin k → Ω) × Ω ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Ω) p.1 p.2 := by
    ext ⟨ω, z⟩ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [e, MeasurableEquiv.prodComm, Fin.snoc_last]
    · simp [e, MeasurableEquiv.prodComm, Fin.snoc_castSucc]
  rw [← hfun]
  exact hcomp.map_eq.symm

/-- **Seed pushforward equivalence**: pushing forward the i.i.d. product seed measure
`Measure.pi fun _ : Fin k ↦ μ` along `adaptiveSeedTranscript step k` produces the exact same
distribution on `Fin k → Y` as `adaptiveTranscriptMeasure κ k` whenever each round map `step t h`
pushes `μ` forward to `κ t h`. -/
theorem map_adaptiveSeedTranscript_eq {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {step : ∀ t : ℕ, (Fin t → Y) → Ω → Y}
    (hstep_meas : ∀ t : ℕ, Measurable (Function.uncurry (step t)))
    (κ : ∀ t : ℕ, Kernel (Fin t → Y) Y) [∀ t, IsMarkovKernel (κ t)]
    (hstep_law : ∀ (t : ℕ) (h : Fin t → Y), μ.map (step t h) = κ t h) (k : ℕ) :
    (Measure.pi fun _ : Fin k ↦ μ).map (adaptiveSeedTranscript step k) =
      adaptiveTranscriptMeasure' κ k := by
  induction k with
  | zero =>
    have hfun : adaptiveSeedTranscript step 0 = fun _ : Fin 0 → Ω ↦ Fin.elim0 := rfl
    rw [hfun, adaptiveTranscriptMeasure', Measure.map_const, measure_univ, one_smul]
  | succ k ih =>
    let ν := adaptiveTranscriptMeasure' κ k
    have hπ := pi_eq_map_snoc μ k
    have hmeas_T := measurable_adaptiveSeedTranscript hstep_meas k
    have hmeas_s := hstep_meas k
    have hmeas_snoc := measurable_snoc (Y := Y) k
    have hmeas_pair : Measurable fun p : (Fin k → Y) × Ω ↦ (p.1, step k p.1 p.2) :=
      measurable_fst.prodMk hmeas_s
    have hmeas_prodMap : Measurable fun p : (Fin k → Ω) × Ω ↦
        (adaptiveSeedTranscript step k p.1, p.2) :=
      (hmeas_T.comp measurable_fst).prodMk measurable_snd
    have hcomp_fun :
        adaptiveSeedTranscript step (k + 1) ∘
          (fun p : (Fin k → Ω) × Ω ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Ω) p.1 p.2) =
        (fun p : (Fin k → Y) × Y ↦ Fin.snoc (α := fun _ : Fin (k + 1) ↦ Y) p.1 p.2) ∘
          ((fun p : (Fin k → Y) × Ω ↦ (p.1, step k p.1 p.2)) ∘
            fun p : (Fin k → Ω) × Ω ↦ (adaptiveSeedTranscript step k p.1, p.2)) := by
      ext ⟨ω, z⟩ i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
        simp [adaptiveSeedTranscript, Fin.snoc_last, Fin.snoc_castSucc]
    have hstep1 : ((Measure.pi fun _ : Fin k ↦ μ).prod μ).map
        (fun p : (Fin k → Ω) × Ω ↦ (adaptiveSeedTranscript step k p.1, p.2)) =
        ν.prod μ := by
      have h := Measure.map_prod_map (Measure.pi fun _ : Fin k ↦ μ) μ hmeas_T measurable_id
      rw [ih, Measure.map_id] at h
      exact h.symm
    have hstep2 : (ν.prod μ).map (fun p : (Fin k → Y) × Ω ↦ (p.1, step k p.1 p.2)) =
        ν ⊗ₘ κ k := by
      have hmeas_ae : AEMeasurable (fun p : (Fin k → Y) × Ω ↦ (p.1, step k p.1 p.2))
          (ν.prod μ) := hmeas_pair.aemeasurable
      have : IsProbabilityMeasure ((ν.prod μ).map
          (fun p : (Fin k → Y) × Ω ↦ (p.1, step k p.1 p.2))) := inferInstance
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      rw [Measure.map_apply hmeas_pair (hA.prod hB),
        Measure.prod_apply (hmeas_pair (hA.prod hB)),
        Measure.compProd_apply_prod hA hB,
        ← lintegral_indicator hA]
      refine lintegral_congr fun h ↦ ?_
      by_cases hh : h ∈ A
      · have hpre : Prod.mk h ⁻¹' ((fun p : (Fin k → Y) × Ω ↦ (p.1, step k p.1 p.2)) ⁻¹'
            (A ×ˢ B)) = step k h ⁻¹' B := by
          ext z
          simp [hh]
        have hmeas_cur : Measurable (step k h) :=
          hmeas_s.comp (measurable_const.prodMk measurable_id)
        rw [Set.indicator_of_mem hh, hpre, ← hstep_law k h, Measure.map_apply hmeas_cur hB]
      · have hpre : Prod.mk h ⁻¹' ((fun p : (Fin k → Y) × Ω ↦ (p.1, step k p.1 p.2)) ⁻¹'
            (A ×ˢ B)) = ∅ := by
          ext z
          simp [hh]
        rw [Set.indicator_of_notMem hh, hpre, measure_empty]
    rw [hπ, Measure.map_map (measurable_adaptiveSeedTranscript hstep_meas (k + 1))
      (measurable_snoc k), hcomp_fun,
      ← Measure.map_map hmeas_snoc (hmeas_pair.comp hmeas_prodMap),
      ← Measure.map_map hmeas_pair hmeas_prodMap, hstep1, hstep2]
    dsimp [adaptiveTranscriptMeasure', ν]

/-- **$k$-round adaptive Gaussian mechanism $(\varepsilon, \delta)$-seed differential privacy**:
for any dataset space `Fin n → Z`, seed space `Ω` with probability measure `μ`, noise generator
`noise : Ω → EuclideanSpace ℝ ι` distributed as $\mathcal{N}(0, \sigma^2 I_\iota)$, and measurable
adaptive queries `query S t : (Fin t → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι` having
$L_2$-sensitivity at most $\Delta$ across adjacent datasets at every round $t < k$, if
$\sigma \ge \Delta \sqrt{\frac{k (1 + 2\log(1/\delta)/\varepsilon)}{\varepsilon}}$, then the
$k$-round adaptive noisy transcript map satisfies `IsSeedDifferentiallyPrivate` under
`Measure.pi fun _ : Fin k ↦ μ`. -/
theorem isSeedDifferentiallyPrivate_adaptiveGaussian {Z Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (noise : Ω → EuclideanSpace ℝ ι) (hnoise_meas : Measurable noise)
    {σ : ℝ} (hnoise_law : μ.map noise =
      multivariateGaussian (0 : EuclideanSpace ℝ ι) ((σ ^ 2) • (1 : Matrix ι ι ℝ)))
    (query : (Fin n → Z) → ∀ t : ℕ, (Fin t → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι)
    (hquery_meas : ∀ (S : Fin n → Z) (t : ℕ), Measurable (query S t))
    {Δ ε δ : ℝ} (k : ℕ) (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hsens : ∀ S S' : Fin n → Z, AdjacentDatasets S S' →
      ∀ (t : ℕ), t < k → ∀ h : Fin t → EuclideanSpace ℝ ι, ‖query S t h - query S' t h‖ ≤ Δ)
    (hσ : Δ * Real.sqrt ((k : ℝ) * (1 + 2 * Real.log (1 / δ) / ε) / ε) ≤ σ) :
    IsSeedDifferentiallyPrivate
      (fun S (ω : Fin k → Ω) ↦
        adaptiveSeedTranscript (fun t h z ↦ query S t h + noise z) k ω)
      (Measure.pi fun _ : Fin k ↦ μ) ε δ := by
  let S_cov : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
  have hS_psd : S_cov.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  let κ : (Fin n → Z) → ∀ t : ℕ, Kernel (Fin t → EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    fun S t ↦
      ⟨fun h ↦ multivariateGaussian (query S t h) S_cov,
        measurable_multivariateGaussian.comp ((hquery_meas S t).prodMk measurable_const)⟩
  have hκ_apply : ∀ (S : Fin n → Z) (t : ℕ) (h : Fin t → EuclideanSpace ℝ ι),
      κ S t h = multivariateGaussian (query S t h) S_cov := fun _ _ _ ↦ rfl
  have hκ_markov : ∀ (S : Fin n → Z) (t : ℕ), IsMarkovKernel (κ S t) := fun S t ↦
    ⟨fun h ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (query S t h) S_cov))⟩
  have hstep_meas : ∀ (S : Fin n → Z) (t : ℕ),
      Measurable (Function.uncurry fun h z ↦ query S t h + noise z) := fun S t ↦
    ((hquery_meas S t).comp measurable_fst).add (hnoise_meas.comp measurable_snd)
  have hstep_law : ∀ (S : Fin n → Z) (t : ℕ) (h : Fin t → EuclideanSpace ℝ ι),
      μ.map (fun z ↦ query S t h + noise z) = κ S t h := fun S t h ↦ by
    have hcomp : (fun z ↦ query S t h + noise z) = (fun w ↦ query S t h + (1 : ℝ) • w) ∘ noise := by
      ext z; simp
    rw [hcomp, ← Measure.map_map (by fun_prop) hnoise_meas, hnoise_law,
      map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι) hS_psd (query S t h) 1,
      hκ_apply]
    simp [S_cov]
  rw [isSeedDifferentiallyPrivate_iff, isDifferentiallyPrivate_iff]
  intro S S' hAdj
  rw [map_adaptiveSeedTranscript_eq μ (hstep_meas S) (κ S) (hstep_law S) k,
    map_adaptiveSeedTranscript_eq μ (hstep_meas S') (κ S') (hstep_law S') k]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [adaptiveTranscriptMeasure']
    exact isApproxIndistinguishable_refl _ hε.le hδ0.le
  · have hΔ_nonneg : 0 ≤ Δ := (norm_nonneg _).trans (hsens S S' hAdj 0 hk_pos Fin.elim0)
    have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
    let q : ℝ := 1 + 2 * Real.log (1 / δ) / ε
    have hq : 1 < q := by dsimp [q]; linarith [div_pos (mul_pos zero_lt_two hlog_pos) hε]
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hk_pos_R : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    rcases hΔ_nonneg.eq_or_lt with hΔ0 | hΔ_pos
    · have hκ_eq : ∀ t : ℕ, t < k → ∀ h : Fin t → EuclideanSpace ℝ ι, κ S t h = κ S' t h := by
        intro t ht h
        have hq_eq : query S t h = query S' t h :=
          sub_eq_zero.mp (norm_le_zero_iff.mp (hΔ0 ▸ hsens S S' hAdj t ht h))
        rw [hκ_apply, hκ_apply, hq_eq]
      refine isApproxIndistinguishable_adaptiveTranscriptMeasure' (κ S) (κ S')
        hε hδ0 hδ1 k (ρ := 0) (by linarith) ?_ ?_
      · intro t ht h
        rw [hκ_eq t ht h, ENNReal.ofReal_zero]
        exact (renyiDiv_self _ _).le
      · intro t ht h
        rw [hκ_eq t ht h, ENNReal.ofReal_zero]
        exact (renyiDiv_self _ _).le
    · have hrad_pos : 0 < (k : ℝ) * q / ε := by positivity
      have hσ_pos : 0 < σ := lt_of_lt_of_le (mul_pos hΔ_pos (Real.sqrt_pos.mpr hrad_pos)) hσ
      have hsq : Δ ^ 2 * ((k : ℝ) * q / ε) ≤ σ ^ 2 := by
        have hmul : 0 ≤ Δ * Real.sqrt ((k : ℝ) * q / ε) := mul_nonneg hΔ_nonneg (Real.sqrt_nonneg _)
        calc
          Δ ^ 2 * ((k : ℝ) * q / ε) = (Δ * Real.sqrt ((k : ℝ) * q / ε)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hrad_pos.le]
          _ ≤ σ ^ 2 := pow_le_pow_left₀ hmul hσ 2
      let ρ : ℝ := q * Δ ^ 2 / (2 * σ ^ 2)
      have hkρ : (k : ℝ) * ρ ≤ ε / 2 := by
        dsimp [ρ]
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) zero_lt_two]
        have hmul_ε : Δ ^ 2 * ((k : ℝ) * q) ≤ σ ^ 2 * ε := by
          have := mul_le_mul_of_nonneg_right hsq hε.le
          rwa [mul_assoc, div_mul_cancel₀ _ hε.ne'] at this
        linarith
      refine isApproxIndistinguishable_adaptiveTranscriptMeasure' (κ S) (κ S')
        hε hδ0 hδ1 k hkρ ?_ ?_
      · intro t ht h
        rw [hκ_apply, hκ_apply]
        dsimp [S_cov, ρ, q]
        rw [renyiDiv_multivariateGaussian_smul_one _ _ hσ_pos.ne' hq0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm_sq : ‖query S t h - query S' t h‖ ^ 2 ≤ Δ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hsens S S' hAdj t ht h) 2
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_sq hq0.le)
          (by positivity)
      · intro t ht h
        rw [hκ_apply, hκ_apply]
        dsimp [S_cov, ρ, q]
        rw [renyiDiv_multivariateGaussian_smul_one _ _ hσ_pos.ne' hq0, norm_sub_rev]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm_sq : ‖query S t h - query S' t h‖ ^ 2 ≤ Δ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hsens S S' hAdj t ht h) 2
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_sq hq0.le)
          (by positivity)

end AdaptiveGaussianComposition

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive Gaussian mechanism witness**: on $2$-bit datasets `Fin 2 → Bool`, the $1$-dimensional
indicator query $f(S) = \mathbf{1}_{S(0) = \mathrm{true}}$ perturbed by $\mathcal{N}(0, 3^2)$ has
distinct output distributions across datasets and satisfies $(2, 1/2)$-differential privacy. -/
theorem isDifferentiallyPrivate_gaussianMechanism_witness :
    let f : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun S ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ if S 0 then (1 : ℝ) else 0
    IsDifferentiallyPrivate
        (fun S ↦ multivariateGaussian (f S) (((3 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        2 (1 / 2) ∧
      multivariateGaussian (f fun _ ↦ true)
          (((3 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≠
        multivariateGaussian (f fun _ ↦ false)
          (((3 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro f
  refine ⟨?_, ?_⟩
  · refine isDifferentiallyPrivate_gaussianMechanism' f (Δ := 1) ?_ zero_lt_two
      (by norm_num) (by norm_num) ?_
    · intro S S' _
      have hnorm : ‖f S - f S'‖ = |(if S 0 then (1 : ℝ) else 0) - (if S' 0 then 1 else 0)| := by
        rw [EuclideanSpace.norm_eq]
        simp [f, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      rw [hnorm]
      cases S 0 <;> cases S' 0 <;> norm_num
    · have hlog_le : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
        have h12 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
        rw [h12]
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ)
          linarith
        calc
          Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h2e
          _ = 1 := Real.log_exp 1
      have hrad_le : (1 + 2 * Real.log (1 / (1 / 2 : ℝ)) / 2) / 2 ≤ 9 := by linarith
      calc
        1 * Real.sqrt ((1 + 2 * Real.log (1 / (1 / 2 : ℝ)) / 2) / 2)
            ≤ Real.sqrt 9 := by simpa using Real.sqrt_le_sqrt hrad_le
        _ = 3 := by
            have : (9 : ℝ) = 3 ^ 2 := by norm_num
            rw [this, Real.sqrt_sq (by norm_num)]
  · intro hEq
    have hmean := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ ∫ x, x 0 ∂μ) hEq
    simp only [integral_eval_multivariateGaussian, f, ↓reduceIte, Bool.false_eq_true] at hmean
    norm_num at hmean

/-- **Negative sharpness witness**: the unit-variance $1$-dimensional Gaussian mechanism on
`Fin 2 → Bool` fails $(\varepsilon, 0)$-pure differential privacy for every
$\varepsilon \in \mathbb{R}$, showing that the additive $\delta > 0$ slack is essential. -/
theorem not_isDifferentiallyPrivate_gaussianMechanism_zero_delta (ε : ℝ) :
    let f : (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 1) :=
      fun S ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ if S 0 then (1 : ℝ) else 0
    ¬ IsDifferentiallyPrivate
      (fun S ↦ multivariateGaussian (f S) (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)))
      ε 0 := by
  intro f hDP
  rw [isDifferentiallyPrivate_iff] at hDP
  let S : Fin 2 → Bool := fun _ ↦ false
  let S' : Fin 2 → Bool := Function.update S 0 true
  have hInd := hDP S S' (adjacentDatasets_update S 0 true)
  have hMap := hInd.map (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (by fun_prop)
  have hS0 : (multivariateGaussian (f S) (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = gaussianReal 0 1 := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := f S) (S := ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.PosSemidef.one.smul (sq_nonneg 1)) (i := 0)
    simpa [f, S] using hmp.map_eq
  have hS1 : (multivariateGaussian (f S') (((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))).map
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = gaussianReal 1 1 := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := f S') (S := ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (Matrix.PosSemidef.one.smul (sq_nonneg 1)) (i := 0)
    simpa [f, S, S'] using hmp.map_eq
  rw [hS0, hS1] at hMap
  exact not_isApproxIndistinguishable_gaussianReal_zero_delta ε hMap

end Witnesses

end InformationTheory
