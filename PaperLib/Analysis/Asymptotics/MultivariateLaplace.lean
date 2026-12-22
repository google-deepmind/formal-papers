module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Multivariate Moving-Phase Laplace Approximation

This module develops leading-order multivariate Laplace asymptotics on `EuclideanSpace ℝ ι`:

1. **Exact multivariate Gaussian quadratic integrals**: `Asymptotics.integrable_exp_neg_half_inner`,
   `Asymptotics.integral_exp_neg_half_inner`, and `Asymptotics.integrable_exp_neg_smul_norm_sq`,
   identifying
   $$\int_{\mathbb{R}^d} \exp\bigl(-\tfrac{1}{2}\langle x, H x\rangle\bigr)\,\mathrm{d}x
     = (2\pi)^{d/2} (\det H)^{-1/2}$$
   for every positive-definite matrix $H \in M_\iota(\mathbb{R})$.
2. **Moving-phase multivariate Laplace approximation**:
   `Asymptotics.tendsto_rpow_mul_exp_mul_setIntegral_laplace`, showing that for a sequence of
   moving phases $\psi_n$ with minimizers $c_n \to \theta_0 \in U$ and diverging scales
   $t_n \to +\infty$, an $L^1(U)$ amplitude $g$ continuous at $\theta_0$, uniform tail separation
   outside $B(\theta_0, r)$, a uniform local quadratic lower bound, and pointwise rescaled
   convergence $t_n (\psi_n(c_n + t_n^{-1/2} u) - \psi_n(c_n)) \to
   \frac{1}{2}\langle u, H_0 u\rangle$,
   $$t_n^{d/2} \mathrm{e}^{t_n \psi_n(c_n)} \int_U \mathrm{e}^{-t_n \psi_n(\theta)} g(\theta)\,
     \mathrm{d}\theta \longrightarrow (2\pi)^{d/2} (\det H_0)^{-1/2} g(\theta_0).$$
3. **Hessian-Taylor and static-phase specializations, plus coordinate-product transport**:
   `Asymptotics.tendsto_rpow_mul_exp_mul_setIntegral_laplace_of_hessian` (replacing local
   rescaled limits by converging Hessians $H_n \to H_0 \succ 0$ and a cubic local remainder),
   `Asymptotics.tendsto_rpow_mul_exp_mul_setIntegral_laplace_const`, and volume-preserving
   equivalences between `EuclideanSpace ℝ (Fin 2)` / `EuclideanSpace ℝ (Fin 3)` and
   `ℝ × ℝ` / `ℝ × ℝ × ℝ`.
4. **Non-vacuity and sharpness witnesses**: concrete positive quadratic witness on
   `EuclideanSpace ℝ (Fin 2)` and sharpness counterexample when uniform tail separation fails.

## References

* Valentinian Lungu, Anish Dhir, Mark van der Wilk, Ioannis Kontoyiannis, *The relative value of
  interventional and observational samples in Bayesian Causal Linear Gaussian Models*,
  arXiv:2603.26460 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Asymptotics

section MultivariateGaussianIntegral

variable {ι : Type*} [Fintype ι]

private lemma exp_neg_half_inner_eq_const_mul_pdf [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.PosDef) (x : EuclideanSpace ℝ ι) :
    Real.exp (-⟪x, H.toEuclideanLin x⟫ / 2) =
      ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * H.det ^ (-(1 : ℝ) / 2)) *
        multivariateGaussianPDFReal 0 H⁻¹ x := by
  have hdet_pos : 0 < H.det := hH.det_pos
  have hinv_inv : (H⁻¹)⁻¹ = H := Matrix.nonsing_inv_nonsing_inv H hdet_pos.ne'.isUnit
  have hinv_det : (H⁻¹).det = H.det⁻¹ := by simp [Matrix.det_nonsing_inv H]
  rw [multivariateGaussianPDFReal_def]
  simp only [sub_zero, hinv_inv, hinv_det]
  have hπ : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity),
      show (Fintype.card ι : ℝ) / 2 + -(Fintype.card ι : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hdet_rpow : H.det ^ (-(1 : ℝ) / 2) * (H.det⁻¹) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [Real.inv_rpow hdet_pos.le, ← Real.rpow_neg hdet_pos.le,
      ← Real.rpow_add hdet_pos, show -(1 : ℝ) / 2 + -(-(1 : ℝ) / 2) = 0 by ring, Real.rpow_zero]
  calc Real.exp (-⟪x, H.toEuclideanLin x⟫ / 2)
      = 1 * 1 * Real.exp (-⟪x, H.toEuclideanLin x⟫ / 2) := by ring
    _ = ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
          (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) *
          (H.det ^ (-(1 : ℝ) / 2) * (H.det⁻¹) ^ (-(1 : ℝ) / 2)) *
          Real.exp (-⟪x, H.toEuclideanLin x⟫ / 2) := by rw [hπ, hdet_rpow]
    _ = ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * H.det ^ (-(1 : ℝ) / 2)) *
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (H.det⁻¹) ^ (-(1 : ℝ) / 2) *
            Real.exp (-⟪x, H.toEuclideanLin x⟫ / 2)) := by ring

/-- Integrability of the centered Gaussian quadratic exponential
$\exp(-\frac{1}{2}\langle x, H x\rangle)$ on `EuclideanSpace ℝ ι` for `H.PosDef`. -/
theorem integrable_exp_neg_half_inner [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-⟪x, H.toEuclideanLin x⟫ / 2))
      (volume : Measure (EuclideanSpace ℝ ι)) := by
  have hinv : H⁻¹.PosDef := hH.inv
  have hprob : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ ι) H⁻¹) :=
    inferInstance
  have hlint : ∫⁻ x : EuclideanSpace ℝ ι, multivariateGaussianPDF 0 H⁻¹ x ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← multivariateGaussian_eq_withDensity hinv 0, measure_univ]
    exact ENNReal.one_ne_top
  have hint_pdf : Integrable (multivariateGaussianPDFReal (0 : EuclideanSpace ℝ ι) H⁻¹)
      volume := by
    refine ⟨(measurable_multivariateGaussianPDFReal 0 H⁻¹).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa [multivariateGaussianPDF_def, Real.norm_of_nonneg
      (multivariateGaussianPDFReal_nonneg _ _ _)] using hlint.lt_top
  simpa [exp_neg_half_inner_eq_const_mul_pdf hH] using
    hint_pdf.const_mul ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * H.det ^ (-(1 : ℝ) / 2))

/-- Exact value of the multivariate Gaussian quadratic integral on `EuclideanSpace ℝ ι`:
$$\int \exp\bigl(-\tfrac{1}{2}\langle x, H x\rangle\bigr)\,\mathrm{d}x
  = (2\pi)^{|\iota|/2} (\det H)^{-1/2}.$$ -/
theorem integral_exp_neg_half_inner [DecidableEq ι] {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, Real.exp (-⟪x, H.toEuclideanLin x⟫ / 2) =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * H.det ^ (-(1 : ℝ) / 2) := by
  have hinv : H⁻¹.PosDef := hH.inv
  have hlint : ∫⁻ x : EuclideanSpace ℝ ι, multivariateGaussianPDF 0 H⁻¹ x = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← multivariateGaussian_eq_withDensity hinv 0, measure_univ]
  have hint_one : ∫ x : EuclideanSpace ℝ ι, multivariateGaussianPDFReal 0 H⁻¹ x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (.of_forall (multivariateGaussianPDFReal_nonneg 0 H⁻¹))
      (measurable_multivariateGaussianPDFReal 0 H⁻¹).aestronglyMeasurable]
    rw [← show multivariateGaussianPDF 0 H⁻¹ = fun x ↦
        ENNReal.ofReal (multivariateGaussianPDFReal 0 H⁻¹ x) from multivariateGaussianPDF_def 0 H⁻¹,
      hlint, ENNReal.toReal_one]
  simp_rw [exp_neg_half_inner_eq_const_mul_pdf hH]
  rw [integral_const_mul, hint_one, mul_one]

/-- Integrability of the isotropic Gaussian exponential $\exp(-\kappa \|x\|^2)$ for $\kappa > 0$. -/
theorem integrable_exp_neg_smul_norm_sq {κ : ℝ} (hκ : 0 < κ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-κ * ‖x‖ ^ 2))
      (volume : Measure (EuclideanSpace ℝ ι)) := by
  classical
  have hH : ((2 * κ) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (by positivity)
  convert integrable_exp_neg_half_inner hH using 2 with x
  have h_one : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
    ext i
    simp
  rw [map_smul, LinearMap.smul_apply, h_one, inner_smul_right, real_inner_self_eq_norm_sq]
  ring_nf

end MultivariateGaussianIntegral

section MovingPhaseLaplace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Multivariate moving-phase Laplace approximation**: on `EuclideanSpace ℝ ι`, let
$U$ be measurable with $B(\theta_0, r) \subseteq U$, let $c_n \to \theta_0$, $t_n \to +\infty$,
let $g \in L^1(U)$ be continuous at $\theta_0$, and let $\psi_n$ satisfy:
1. eventually $\psi_n(\theta) \ge \psi_n(c_n)$ on $U$;
2. uniform tail separation $\psi_n(\theta) - \psi_n(c_n) \ge m_0 > 0$ on
   $U \setminus B(\theta_0, r)$;
3. uniform local quadratic lower bound $\psi_n(\theta) - \psi_n(c_n) \ge \kappa \|\theta - c_n\|^2$
   on $B(\theta_0, r)$;
4. pointwise rescaled limit $t_n(\psi_n(c_n + t_n^{-1/2} u) - \psi_n(c_n)) \to
   \frac{1}{2}\langle u, H_0 u\rangle$ for a positive-definite matrix $H_0$.

Then $t_n^{|\iota|/2} \mathrm{e}^{t_n \psi_n(c_n)} \int_U \mathrm{e}^{-t_n \psi_n(\theta)}
g(\theta)\,\mathrm{d}\theta \to (2\pi)^{|\iota|/2} (\det H_0)^{-1/2} g(\theta_0)$. -/
theorem tendsto_rpow_mul_exp_mul_setIntegral_laplace
    {U : Set (EuclideanSpace ℝ ι)} (hU : MeasurableSet U)
    {θ₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r) (hball : Metric.ball θ₀ r ⊆ U)
    {c : ℕ → EuclideanSpace ℝ ι} (hc : Tendsto c atTop (𝓝 θ₀))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {ψ : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hψ_meas : ∀ n, AEStronglyMeasurable (ψ n) (volume.restrict U))
    {g : EuclideanSpace ℝ ι → ℝ} (hg_int : IntegrableOn g U volume) (hg_cont : ContinuousAt g θ₀)
    {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.PosDef)
    (h_nonneg : ∀ᶠ n in atTop, ∀ θ ∈ U, 0 ≤ ψ n θ - ψ n (c n))
    (h_tail : ∃ m₀ > 0, ∀ᶠ n in atTop, ∀ θ ∈ U \ Metric.ball θ₀ r, m₀ ≤ ψ n θ - ψ n (c n))
    (h_quad : ∃ κ > 0, ∀ᶠ n in atTop, ∀ θ ∈ Metric.ball θ₀ r,
      κ * ‖θ - c n‖ ^ 2 ≤ ψ n θ - ψ n (c n))
    (h_lim : ∀ u : EuclideanSpace ℝ ι,
      Tendsto (fun n ↦ t n * (ψ n (c n + (Real.sqrt (t n))⁻¹ • u) - ψ n (c n)))
        atTop (𝓝 (⟪u, H₀.toEuclideanLin u⟫ / 2))) :
    Tendsto (fun n ↦ t n ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (t n * ψ n (c n)) *
        ∫ θ in U, Real.exp (-t n * ψ n θ) * g θ)
      atTop (𝓝 ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * H₀.det ^ (-(1 : ℝ) / 2) * g θ₀)) := by
  obtain ⟨m₀, hm₀, hm₀_ev⟩ := h_tail
  obtain ⟨κ, hκ, hκ_ev⟩ := h_quad
  -- Shrink the radius around `θ₀` so that `|g θ| ≤ |g θ₀| + 1` on `B(θ₀, r₁)`.
  have hball_g : ∀ᶠ θ in 𝓝 θ₀, |g θ| ≤ |g θ₀| + 1 := by
    have hcont_abs : ContinuousAt (fun θ ↦ |g θ|) θ₀ := hg_cont.abs
    exact (hcont_abs.eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
  obtain ⟨r₀, hr₀, hr₀_bound⟩ := Metric.eventually_nhds_iff.mp hball_g
  set r₁ : ℝ := min r r₀
  have hr₁ : 0 < r₁ := lt_min hr hr₀
  have hball₁_sub : Metric.ball θ₀ r₁ ⊆ Metric.ball θ₀ r :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball₁_U : Metric.ball θ₀ r₁ ⊆ U := hball₁_sub.trans hball
  have hg_bound : ∀ θ ∈ Metric.ball θ₀ r₁, |g θ| ≤ |g θ₀| + 1 := fun θ hθ ↦
    hr₀_bound (lt_of_lt_of_le (Metric.mem_ball.mp hθ) (min_le_right _ _))
  -- Outside `B(θ₀, r₁)`, combine `m₀` on `U \ B(θ₀, r)` and `κ (r₁ / 2)²` on
  -- `B(θ₀, r) \ B(θ₀, r₁)`.
  set m₁ : ℝ := min m₀ (κ * (r₁ / 2) ^ 2)
  have hm₁ : 0 < m₁ := lt_min hm₀ (mul_pos hκ (by positivity))
  have hc_ball : ∀ᶠ n in atTop, c n ∈ Metric.ball θ₀ (r₁ / 2) :=
    hc (Metric.ball_mem_nhds θ₀ (half_pos hr₁))
  have ht_pos : ∀ᶠ n in atTop, 0 < t n := ht (eventually_gt_atTop 0)
  have hm₁_ev : ∀ᶠ n in atTop, ∀ θ ∈ U \ Metric.ball θ₀ r₁, m₁ ≤ ψ n θ - ψ n (c n) := by
    filter_upwards [hm₀_ev, hκ_ev, hc_ball] with n hn_tail hn_quad hn_c θ hθ
    by_cases hθr : θ ∈ Metric.ball θ₀ r
    · have hdist1 : r₁ ≤ dist θ θ₀ := not_lt.mp (by simpa [Metric.mem_ball] using hθ.2)
      have hdist2 : dist (c n) θ₀ < r₁ / 2 := Metric.mem_ball.mp hn_c
      have hdist_c : r₁ / 2 ≤ ‖θ - c n‖ := by
        rw [← dist_eq_norm]
        linarith [dist_triangle θ (c n) θ₀, dist_comm (c n) θ₀]
      have hsq : (r₁ / 2) ^ 2 ≤ ‖θ - c n‖ ^ 2 :=
        sq_le_sq' (by linarith) hdist_c
      exact (min_le_right _ _).trans
        ((mul_le_mul_of_nonneg_left hsq hκ.le).trans (hn_quad θ hθr))
    · exact (min_le_left _ _).trans (hn_tail θ ⟨hθ.1, hθr⟩)
  set B : Set (EuclideanSpace ℝ ι) := Metric.ball θ₀ r₁
  have hB_meas : MeasurableSet B := measurableSet_ball
  have hU_diff_meas : MeasurableSet (U \ B) := hU.diff hB_meas
  have h_integrable_U : ∀ᶠ n in atTop,
      IntegrableOn (fun θ ↦ Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ) U volume := by
    filter_upwards [ht_pos, h_nonneg] with n htn hn_nonneg
    refine hg_int.norm.mono' ?_ ?_
    · have hψ_aesm : AEStronglyMeasurable (fun θ ↦ Real.exp (-t n * (ψ n θ - ψ n (c n))))
          (volume.restrict U) :=
        Real.continuous_exp.comp_aestronglyMeasurable
          (((hψ_meas n).sub aestronglyMeasurable_const).const_mul (-t n))
      exact hψ_aesm.mul hg_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hU] with θ hθ
      have hexp_le : Real.exp (-t n * (ψ n θ - ψ n (c n))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr htn.le)
          (hn_nonneg θ hθ))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
  -- Tail contribution vanishes exponentially faster than `t n ^ (d / 2)`.
  have h_tail_lim :
      Tendsto (fun n ↦ t n ^ ((Fintype.card ι : ℝ) / 2) *
        ∫ θ in U \ B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ) atTop (𝓝 0) := by
    have hnorm_bound : ∀ᶠ n in atTop,
        ‖t n ^ ((Fintype.card ι : ℝ) / 2) *
          ∫ θ in U \ B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ‖ ≤
          (∫ θ in U, ‖g θ‖) * (t n ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (-m₁ * t n)) := by
      filter_upwards [ht_pos, hm₁_ev, h_integrable_U] with n htn hn_m₁ hn_int
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg htn.le _)]
      have hn_int_diff :
          IntegrableOn (fun θ ↦ Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ) (U \ B) volume :=
        hn_int.mono_set sdiff_subset
      have h_int_bnd : ‖∫ θ in U \ B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ‖ ≤
          Real.exp (-m₁ * t n) * ∫ θ in U, ‖g θ‖ := by
        calc ‖∫ θ in U \ B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ‖
            ≤ ∫ θ in U \ B, ‖Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ θ in U \ B, Real.exp (-m₁ * t n) * ‖g θ‖ := by
              refine setIntegral_mono_on hn_int_diff.norm
                ((hg_int.mono_set sdiff_subset).norm.const_mul _) hU_diff_meas fun θ hθ ↦ ?_
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
              refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
              nlinarith [hn_m₁ θ hθ]
          _ = Real.exp (-m₁ * t n) * ∫ θ in U \ B, ‖g θ‖ := integral_const_mul _ _
          _ ≤ Real.exp (-m₁ * t n) * ∫ θ in U, ‖g θ‖ := by
              refine mul_le_mul_of_nonneg_left
                (setIntegral_mono_set hg_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  sdiff_subset.eventuallySubset) (Real.exp_nonneg _)
      rw [Real.norm_eq_abs] at h_int_bnd
      calc t n ^ ((Fintype.card ι : ℝ) / 2) *
            |∫ θ in U \ B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ|
          ≤ t n ^ ((Fintype.card ι : ℝ) / 2) * (Real.exp (-m₁ * t n) * ∫ θ in U, ‖g θ‖) :=
            mul_le_mul_of_nonneg_left h_int_bnd (Real.rpow_nonneg htn.le _)
        _ = (∫ θ in U, ‖g θ‖) * (t n ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (-m₁ * t n)) := by
            ring
    have h_exp_decay :
        Tendsto (fun n ↦ (∫ θ in U, ‖g θ‖) *
          (t n ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (-m₁ * t n))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ x ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (-m₁ * x))
          atTop (𝓝 0) :=
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((Fintype.card ι : ℝ) / 2) m₁ hm₁
      have h1 : Tendsto (fun n ↦ t n ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (-m₁ * t n))
          atTop (𝓝 0) := h0.comp ht
      simpa using (tendsto_const_nhds.mul h1)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_exp_decay
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_bound
  -- Local contribution on `B = B(θ₀, r₁)` via scaling `θ = c n + (√(t n))⁻¹ • u` and DCT.
  set G : ℕ → EuclideanSpace ℝ ι → ℝ := fun n u ↦
    B.indicator (fun θ ↦ Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ)
      (c n + (Real.sqrt (t n))⁻¹ • u)
  set G₀ : EuclideanSpace ℝ ι → ℝ := fun u ↦
    Real.exp (-⟪u, H₀.toEuclideanLin u⟫ / 2) * g θ₀
  set bound : EuclideanSpace ℝ ι → ℝ := fun u ↦ (|g θ₀| + 1) * Real.exp (-κ * ‖u‖ ^ 2)
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) volume := by
    intro n
    have hf_aesm : AEStronglyMeasurable
        (B.indicator (fun θ ↦ Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ)) volume := by
      have hsub : AEStronglyMeasurable (fun θ ↦ Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ)
          (volume.restrict B) := by
        have hψ_B := (hψ_meas n).mono_measure (Measure.restrict_mono hball₁_U le_rfl)
        have hg_B := hg_int.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hball₁_U le_rfl)
        exact (Real.continuous_exp.comp_aestronglyMeasurable
          (((hψ_B.sub aestronglyMeasurable_const).const_mul (-t n)))).mul hg_B
      exact (aestronglyMeasurable_indicator_iff hB_meas).mpr hsub
    have hcomp1 : MeasurePreserving (fun θ ↦ c n + θ) volume volume :=
      measurePreserving_add_left volume (c n)
    by_cases hrt : Real.sqrt (t n) = 0
    · simp only [G, hrt, inv_zero, zero_smul, add_zero]
      exact aestronglyMeasurable_const
    · have hsmul : QuasiMeasurePreserving (fun u : EuclideanSpace ℝ ι ↦ (Real.sqrt (t n))⁻¹ • u)
          volume volume := by
        refine ⟨by fun_prop, ?_⟩
        rw [Measure.map_addHaar_smul volume (inv_ne_zero hrt)]
        exact Measure.smul_absolutelyContinuous
      have hadd_qmp : QuasiMeasurePreserving (fun u : EuclideanSpace ℝ ι ↦
          c n + (Real.sqrt (t n))⁻¹ • u) volume volume :=
        hcomp1.quasiMeasurePreserving.comp hsmul
      exact hf_aesm.comp_quasiMeasurePreserving hadd_qmp
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_smul_norm_sq hκ).const_mul (|g θ₀| + 1)
  have hG_bound : ∀ᶠ n in atTop, ∀ u, ‖G n u‖ ≤ bound u := by
    filter_upwards [ht_pos, hκ_ev] with n htn hn_quad u
    dsimp only [G, bound]
    by_cases hu : c n + (Real.sqrt (t n))⁻¹ • u ∈ B
    · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.exp_nonneg _), mul_comm (|g θ₀| + 1)]
      refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hg_bound _ hu) (abs_nonneg _)
        (Real.exp_nonneg _)
      have hquad_u := hn_quad (c n + (Real.sqrt (t n))⁻¹ • u) (hball₁_sub hu)
      have hnorm_u : t n * (κ * ‖c n + (Real.sqrt (t n))⁻¹ • u - c n‖ ^ 2) = κ * ‖u‖ ^ 2 := by
        rw [add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
          mul_pow, inv_pow, Real.sq_sqrt htn.le]
        field_simp [htn.ne']
      nlinarith
    · rw [Set.indicator_of_notMem hu, norm_zero]
      exact mul_nonneg (by positivity) (Real.exp_nonneg _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hG_bound
  set G' : ℕ → EuclideanSpace ℝ ι → ℝ := fun n u ↦ if N₀ ≤ n then G n u else 0
  have hG'_meas : ∀ n, AEStronglyMeasurable (G' n) volume := fun n ↦ by
    dsimp only [G']
    split_ifs
    · exact hG_meas n
    · exact aestronglyMeasurable_const
  have hG'_bound : ∀ n, ∀ᵐ u ∂volume, ‖G' n u‖ ≤ bound u := fun n ↦ by
    refine Eventually.of_forall fun u ↦ ?_
    dsimp only [G']
    split_ifs with h
    · exact hN₀ n h u
    · rw [norm_zero]
      exact mul_nonneg (by positivity) (Real.exp_nonneg _)
  have hG'_lim : ∀ᵐ u ∂volume, Tendsto (fun n ↦ G' n u) atTop (𝓝 (G₀ u)) := by
    refine Eventually.of_forall fun u ↦ ?_
    have hsqrt_inv : Tendsto (fun n ↦ (Real.sqrt (t n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
    have hpt : Tendsto (fun n ↦ c n + (Real.sqrt (t n))⁻¹ • u) atTop (𝓝 θ₀) := by
      simpa using hc.add (hsqrt_inv.smul_const u)
    have hmem : ∀ᶠ n in atTop, c n + (Real.sqrt (t n))⁻¹ • u ∈ B :=
      hpt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁))
    have hexp_lim :
        Tendsto (fun n ↦ Real.exp (-t n * (ψ n (c n + (Real.sqrt (t n))⁻¹ • u) - ψ n (c n))))
          atTop (𝓝 (Real.exp (-⟪u, H₀.toEuclideanLin u⟫ / 2))) := by
      have hlin := (h_lim u).neg
      have hlin' : Tendsto (fun n ↦ -t n * (ψ n (c n + (Real.sqrt (t n))⁻¹ • u) - ψ n (c n)))
          atTop (𝓝 (-⟪u, H₀.toEuclideanLin u⟫ / 2)) := by
        simpa [neg_div, neg_mul] using hlin
      exact Real.continuous_exp.continuousAt.tendsto.comp hlin'
    have hg_lim : Tendsto (fun n ↦ g (c n + (Real.sqrt (t n))⁻¹ • u)) atTop (𝓝 (g θ₀)) :=
      hg_cont.tendsto.comp hpt
    refine (hexp_lim.mul hg_lim).congr'
      ((hmem.and (eventually_ge_atTop N₀)).mono fun n ⟨hn, hN⟩ ↦ ?_)
    dsimp only [G', G]
    simp [hN, Set.indicator_of_mem hn]
  have h_dct_G' : Tendsto (fun n ↦ ∫ u, G' n u) atTop (𝓝 (∫ u, G₀ u)) :=
    tendsto_integral_of_dominated_convergence bound hG'_meas hbound_int hG'_bound hG'_lim
  have h_dct : Tendsto (fun n ↦ ∫ u, G n u) atTop (𝓝 (∫ u, G₀ u)) :=
    h_dct_G'.congr' ((eventually_ge_atTop N₀).mono fun n hN ↦ by simp [G', hN])
  have h_int_G₀ : ∫ u, G₀ u =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * H₀.det ^ (-(1 : ℝ) / 2) * g θ₀ := by
    simp_rw [G₀]
    rw [integral_mul_const, integral_exp_neg_half_inner hH₀]
  have h_local_eq : ∀ᶠ n in atTop,
      t n ^ ((Fintype.card ι : ℝ) / 2) *
        ∫ θ in B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ = ∫ u, G n u := by
    filter_upwards [ht_pos] with n htn
    have hpow : t n ^ ((Fintype.card ι : ℝ) / 2) =
        (Real.sqrt (t n)) ^ Module.finrank ℝ (EuclideanSpace ℝ ι) := by
      rw [finrank_euclideanSpace, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
        ← Real.rpow_mul htn.le]
      congr 1; ring
    have hshift :
        ∫ θ in B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ =
          ∫ θ, B.indicator (fun θ ↦ Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ)
            (c n + θ) := by
      rw [← integral_indicator hB_meas, ← integral_add_left_eq_self (μ := volume) _ (c n)]
    rw [hpow, hshift, ← smul_eq_mul, ← Measure.integral_comp_inv_smul_of_nonneg volume
      (fun θ ↦ B.indicator (fun θ ↦ Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ) (c n + θ))
      (Real.sqrt_nonneg (t n))]
  have h_local_lim :
      Tendsto (fun n ↦ t n ^ ((Fintype.card ι : ℝ) / 2) *
        ∫ θ in B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ) atTop
        (𝓝 ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * H₀.det ^ (-(1 : ℝ) / 2) * g θ₀)) :=
    (h_int_G₀ ▸ h_dct).congr' (h_local_eq.mono fun _ h ↦ h.symm)
  -- Recombine `B` and `U \ B` and factor out `exp (t n * ψ n (c n))`.
  have h_comb : ∀ᶠ n in atTop,
      t n ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (t n * ψ n (c n)) *
        ∫ θ in U, Real.exp (-t n * ψ n θ) * g θ =
      (t n ^ ((Fintype.card ι : ℝ) / 2) *
        ∫ θ in B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ) +
      (t n ^ ((Fintype.card ι : ℝ) / 2) *
        ∫ θ in U \ B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ) := by
    filter_upwards [h_integrable_U] with n hn_int
    have h_eq_integrand : ∀ θ,
        Real.exp (t n * ψ n (c n)) * (Real.exp (-t n * ψ n θ) * g θ) =
          Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ := fun θ ↦ by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have h_split :
        ∫ θ in U, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ =
          (∫ θ in B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ) +
          (∫ θ in U \ B, Real.exp (-t n * (ψ n θ - ψ n (c n))) * g θ) := by
      have h_disj : Disjoint B (U \ B) := disjoint_sdiff_self_right
      have h_union : B ∪ (U \ B) = U := union_sdiff_cancel hball₁_U
      rw [← setIntegral_union h_disj hU_diff_meas (hn_int.mono_set hball₁_U)
        (hn_int.mono_set sdiff_subset), h_union]
    rw [mul_assoc, ← integral_const_mul]
    simp_rw [h_eq_integrand]
    rw [h_split, mul_add]
  simpa using (h_local_lim.add h_tail_lim).congr' (h_comb.mono fun _ h ↦ h.symm)

/-- **Hessian-Taylor specialization of moving-phase multivariate Laplace approximation**:
derives the pointwise rescaled limit from converging Hessians $H_n \to H_0 \succ 0$ and a cubic
local Taylor remainder on $B(\theta_0, r)$. -/
theorem tendsto_rpow_mul_exp_mul_setIntegral_laplace_of_hessian
    {U : Set (EuclideanSpace ℝ ι)} (hU : MeasurableSet U)
    {θ₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r) (hball : Metric.ball θ₀ r ⊆ U)
    {c : ℕ → EuclideanSpace ℝ ι} (hc : Tendsto c atTop (𝓝 θ₀))
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {ψ : ℕ → EuclideanSpace ℝ ι → ℝ}
    (hψ_meas : ∀ n, AEStronglyMeasurable (ψ n) (volume.restrict U))
    {g : EuclideanSpace ℝ ι → ℝ} (hg_int : IntegrableOn g U volume) (hg_cont : ContinuousAt g θ₀)
    {H : ℕ → Matrix ι ι ℝ} {H₀ : Matrix ι ι ℝ} (hH_lim : Tendsto H atTop (𝓝 H₀))
    (hH₀ : H₀.PosDef)
    (h_nonneg : ∀ᶠ n in atTop, ∀ θ ∈ U, 0 ≤ ψ n θ - ψ n (c n))
    (h_tail : ∃ m₀ > 0, ∀ᶠ n in atTop, ∀ θ ∈ U \ Metric.ball θ₀ r, m₀ ≤ ψ n θ - ψ n (c n))
    (h_quad : ∃ κ > 0, ∀ᶠ n in atTop, ∀ θ ∈ Metric.ball θ₀ r,
      κ * ‖θ - c n‖ ^ 2 ≤ ψ n θ - ψ n (c n))
    (h_taylor : ∃ C₃ ≥ 0, ∀ᶠ n in atTop, ∀ θ ∈ Metric.ball θ₀ r,
      |ψ n θ - ψ n (c n) - ⟪θ - c n, (H n).toEuclideanLin (θ - c n)⟫ / 2| ≤
        C₃ * ‖θ - c n‖ ^ 3) :
    Tendsto (fun n ↦ t n ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (t n * ψ n (c n)) *
        ∫ θ in U, Real.exp (-t n * ψ n θ) * g θ)
      atTop (𝓝 ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * H₀.det ^ (-(1 : ℝ) / 2) * g θ₀)) := by
  refine tendsto_rpow_mul_exp_mul_setIntegral_laplace hU hr hball hc ht hψ_meas hg_int hg_cont
    hH₀ h_nonneg h_tail h_quad fun u ↦ ?_
  obtain ⟨C₃, hC₃, hC₃_ev⟩ := h_taylor
  have h_quad_lim : Tendsto (fun n ↦ ⟪u, (H n).toEuclideanLin u⟫ / 2) atTop
      (𝓝 (⟪u, H₀.toEuclideanLin u⟫ / 2)) := by
    have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ ⟪u, M.toEuclideanLin u⟫ / 2) := by
      have hlin : Continuous (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin u) := by
        have h_eq : (fun M : Matrix ι ι ℝ ↦ M.toEuclideanLin u) =
            fun M ↦ WithLp.toLp 2 (M.mulVec u.ofLp) := by
          ext M i; simp [Matrix.toLpLin_apply]
        rw [h_eq]
        refine (PiLp.continuous_toLp (p := 2) (β := fun _ : ι ↦ ℝ)).comp
          (continuous_pi fun i ↦ ?_)
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      exact (continuous_const.inner hlin).div_const 2
    exact hcont.continuousAt.tendsto.comp hH_lim
  have h_rem_lim : Tendsto (fun n ↦
      t n * (ψ n (c n + (Real.sqrt (t n))⁻¹ • u) - ψ n (c n)) -
        ⟪u, (H n).toEuclideanLin u⟫ / 2) atTop (𝓝 0) := by
    have ht_pos : ∀ᶠ n in atTop, 0 < t n := ht (eventually_gt_atTop 0)
    have hsqrt_inv : Tendsto (fun n ↦ (Real.sqrt (t n))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp ht)
    have hpt : Tendsto (fun n ↦ c n + (Real.sqrt (t n))⁻¹ • u) atTop (𝓝 θ₀) := by
      simpa using hc.add (hsqrt_inv.smul_const u)
    have hmem : ∀ᶠ n in atTop, c n + (Real.sqrt (t n))⁻¹ • u ∈ Metric.ball θ₀ r :=
      hpt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hbound : ∀ᶠ n in atTop,
        ‖t n * (ψ n (c n + (Real.sqrt (t n))⁻¹ • u) - ψ n (c n)) -
          ⟪u, (H n).toEuclideanLin u⟫ / 2‖ ≤ C₃ * ‖u‖ ^ 3 * (Real.sqrt (t n))⁻¹ := by
      filter_upwards [ht_pos, hmem, hC₃_ev] with n htn hn_mem hn_C₃
      have h1 := hn_C₃ (c n + (Real.sqrt (t n))⁻¹ • u) hn_mem
      rw [add_sub_cancel_left] at h1
      have h_lin : ⟪(Real.sqrt (t n))⁻¹ • u, (H n).toEuclideanLin ((Real.sqrt (t n))⁻¹ • u)⟫ / 2 =
          (t n)⁻¹ * (⟪u, (H n).toEuclideanLin u⟫ / 2) := by
        rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, ← mul_assoc,
          ← sq, inv_pow, Real.sq_sqrt htn.le]
        ring
      have h_norm : ‖(Real.sqrt (t n))⁻¹ • u‖ ^ 3 = (t n)⁻¹ * (Real.sqrt (t n))⁻¹ * ‖u‖ ^ 3 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow,
          pow_succ _ 2, inv_pow, Real.sq_sqrt htn.le]
      rw [h_lin, h_norm] at h1
      rw [Real.norm_eq_abs]
      have h_fact : t n * (ψ n (c n + (Real.sqrt (t n))⁻¹ • u) - ψ n (c n)) -
            ⟪u, (H n).toEuclideanLin u⟫ / 2 =
          t n * (ψ n (c n + (Real.sqrt (t n))⁻¹ • u) - ψ n (c n) -
            (t n)⁻¹ * (⟪u, (H n).toEuclideanLin u⟫ / 2)) := by
        field_simp [htn.ne']
      rw [h_fact, abs_mul, abs_of_pos htn]
      calc t n * |ψ n (c n + (Real.sqrt (t n))⁻¹ • u) - ψ n (c n) -
              (t n)⁻¹ * (⟪u, (H n).toEuclideanLin u⟫ / 2)|
          ≤ t n * (C₃ * ((t n)⁻¹ * (Real.sqrt (t n))⁻¹ * ‖u‖ ^ 3)) :=
            mul_le_mul_of_nonneg_left h1 htn.le
        _ = C₃ * ‖u‖ ^ 3 * (Real.sqrt (t n))⁻¹ := by
            field_simp [htn.ne']
    have h_zero : Tendsto (fun n ↦ C₃ * ‖u‖ ^ 3 * (Real.sqrt (t n))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hsqrt_inv)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  simpa using (h_rem_lim.add h_quad_lim)

/-- Static-phase specialization of `tendsto_rpow_mul_exp_mul_setIntegral_laplace_of_hessian`
for a fixed phase $\psi$ with global minimum at $\theta_0$ and Hessian $H_0 \succ 0$. -/
theorem tendsto_rpow_mul_exp_mul_setIntegral_laplace_const
    {U : Set (EuclideanSpace ℝ ι)} (hU : MeasurableSet U)
    {θ₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r) (hball : Metric.ball θ₀ r ⊆ U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ_meas : AEStronglyMeasurable ψ (volume.restrict U))
    {g : EuclideanSpace ℝ ι → ℝ} (hg_int : IntegrableOn g U volume) (hg_cont : ContinuousAt g θ₀)
    {H₀ : Matrix ι ι ℝ} (hH₀ : H₀.PosDef)
    (h_nonneg : ∀ θ ∈ U, 0 ≤ ψ θ - ψ θ₀)
    (h_tail : ∃ m₀ > 0, ∀ θ ∈ U \ Metric.ball θ₀ r, m₀ ≤ ψ θ - ψ θ₀)
    (h_quad : ∃ κ > 0, ∀ θ ∈ Metric.ball θ₀ r, κ * ‖θ - θ₀‖ ^ 2 ≤ ψ θ - ψ θ₀)
    (h_taylor : ∃ C₃ ≥ 0, ∀ θ ∈ Metric.ball θ₀ r,
      |ψ θ - ψ θ₀ - ⟪θ - θ₀, H₀.toEuclideanLin (θ - θ₀)⟫ / 2| ≤ C₃ * ‖θ - θ₀‖ ^ 3) :
    Tendsto (fun n ↦ t n ^ ((Fintype.card ι : ℝ) / 2) * Real.exp (t n * ψ θ₀) *
        ∫ θ in U, Real.exp (-t n * ψ θ) * g θ)
      atTop (𝓝 ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * H₀.det ^ (-(1 : ℝ) / 2) * g θ₀)) := by
  obtain ⟨m₀, hm₀, hm₀_all⟩ := h_tail
  obtain ⟨κ, hκ, hκ_all⟩ := h_quad
  obtain ⟨C₃, hC₃, hC₃_all⟩ := h_taylor
  exact tendsto_rpow_mul_exp_mul_setIntegral_laplace_of_hessian hU hr hball tendsto_const_nhds ht
    (fun _ ↦ hψ_meas) hg_int hg_cont tendsto_const_nhds hH₀
    (Eventually.of_forall fun _ ↦ h_nonneg) ⟨m₀, hm₀, Eventually.of_forall fun _ ↦ hm₀_all⟩
    ⟨κ, hκ, Eventually.of_forall fun _ ↦ hκ_all⟩ ⟨C₃, hC₃, Eventually.of_forall fun _ ↦ hC₃_all⟩

end MovingPhaseLaplace

section CoordinateTransport

/-- Measurable equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
def euclideanFinTwoProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans (MeasurableEquiv.finTwoArrow)

/-- The equivalence `euclideanFinTwoProdEquiv` preserves Lebesgue volume. -/
theorem volume_preserving_euclideanFinTwoProdEquiv :
    MeasurePreserving euclideanFinTwoProdEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (ℝ × ℝ)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (Fin 2 → ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ)
      (volume : Measure (Fin 2 → ℝ)) (volume : Measure (ℝ × ℝ)) :=
    volume_preserving_finTwoArrow ℝ
  exact h2.comp h1

/-- Measurable equivalence between `EuclideanSpace ℝ (Fin 3)` and `ℝ × ℝ × ℝ`. -/
def euclideanFinThreeProdEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × ℝ × ℝ :=
  (((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow))

/-- The equivalence `euclideanFinThreeProdEquiv` preserves Lebesgue volume. -/
theorem volume_preserving_euclideanFinThreeProdEquiv :
    MeasurePreserving euclideanFinThreeProdEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (volume : Measure (ℝ × ℝ × ℝ)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) (volume : Measure (Fin 3 → ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin 3)).symm
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℝ × (Fin 2 → ℝ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.finTwoArrow))
      (volume : Measure (ℝ × (Fin 2 → ℝ))) (volume : Measure (ℝ × ℝ × ℝ)) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

@[simp]
theorem euclideanFinTwoProdEquiv_apply (θ : EuclideanSpace ℝ (Fin 2)) :
    euclideanFinTwoProdEquiv θ = (θ 0, θ 1) := by rfl

@[simp]
theorem euclideanFinTwoProdEquiv_symm_apply (p : ℝ × ℝ) (i : Fin 2) :
    euclideanFinTwoProdEquiv.symm p i = ![p.1, p.2] i := by
  fin_cases i <;> rfl

@[simp]
theorem euclideanFinThreeProdEquiv_apply (θ : EuclideanSpace ℝ (Fin 3)) :
    euclideanFinThreeProdEquiv θ = (θ 0, θ 1, θ 2) := by rfl

@[simp]
theorem euclideanFinThreeProdEquiv_symm_apply (p : ℝ × ℝ × ℝ) (i : Fin 3) :
    euclideanFinThreeProdEquiv.symm p i = ![p.1, p.2.1, p.2.2] i := by
  fin_cases i <;> rfl

end CoordinateTransport

section Witnesses

/-- Positive non-vacuity witness for multivariate Laplace asymptotics on
`EuclideanSpace ℝ (Fin 2)` with positive-definite diagonal phase $H_0 = \mathrm{diag}(1, 2)$ and
integrable Gaussian-like amplitude $g(\theta) = \exp(-\|\theta\|^2 / 2)$. -/
theorem tendsto_multivariateLaplace_finTwo_witness :
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ Real.exp (-‖θ‖ ^ 2 / 2)
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((Fintype.card (Fin 2) : ℝ) / 2) *
        ∫ θ : EuclideanSpace ℝ (Fin 2),
          Real.exp (-((n : ℝ) + 1) * (⟪θ, H₀.toEuclideanLin θ⟫ / 2)) * g θ)
      atTop (𝓝 ((2 * Real.pi) ^ ((Fintype.card (Fin 2) : ℝ) / 2) * H₀.det ^ (-(1 : ℝ) / 2))) := by
  intro H₀ g
  have hH₀ : H₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hg_int : IntegrableOn g univ volume := by
    rw [integrableOn_univ]
    convert integrable_exp_neg_smul_norm_sq (ι := Fin 2) (κ := 1 / 2) (by positivity) using 2
    dsimp only [g]; congr 1; ring
  have hg_cont : ContinuousAt g 0 := by
    dsimp [g]
    fun_prop
  have hψ_meas : AEStronglyMeasurable (fun θ : EuclideanSpace ℝ (Fin 2) ↦
      ⟪θ, H₀.toEuclideanLin θ⟫ / 2) (volume.restrict univ) := by
    have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ ⟪θ, H₀.toEuclideanLin θ⟫ / 2) :=
      (continuous_id.inner H₀.toEuclideanLin.toContinuousLinearMap.continuous).div_const 2
    exact hcont.aestronglyMeasurable
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hquad_eq : ∀ θ : EuclideanSpace ℝ (Fin 2),
      ⟪θ, H₀.toEuclideanLin θ⟫ = θ 0 ^ 2 + 2 * θ 1 ^ 2 := fun θ ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [H₀, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    ring
  have h_quad : ∀ θ : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) * ‖θ - 0‖ ^ 2 ≤ ⟪θ, H₀.toEuclideanLin θ⟫ / 2 - ⟪(0 : EuclideanSpace ℝ (Fin 2)),
        H₀.toEuclideanLin 0⟫ / 2 := by
    intro θ
    simp only [sub_zero, map_zero, inner_zero_right, zero_div]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hquad_eq]
    nlinarith [sq_nonneg (θ 1)]
  have h_tail : ∃ m₀ > 0, ∀ θ ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) \ Metric.ball 0 1,
      m₀ ≤ ⟪θ, H₀.toEuclideanLin θ⟫ / 2 - ⟪(0 : EuclideanSpace ℝ (Fin 2)),
        H₀.toEuclideanLin 0⟫ / 2 := by
    refine ⟨1 / 2, by positivity, fun θ hθ ↦ ?_⟩
    have h1 : 1 ≤ ‖θ - 0‖ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hθ.2
    have h2 : 1 ≤ ‖θ - 0‖ ^ 2 := by nlinarith
    have h3 := h_quad θ
    nlinarith
  have hlap := tendsto_rpow_mul_exp_mul_setIntegral_laplace_const MeasurableSet.univ
    zero_lt_one (subset_univ _) ht hψ_meas hg_int hg_cont hH₀
    (fun θ _ ↦ le_trans (by positivity) (h_quad θ)) h_tail
    ⟨1 / 2, by positivity, fun θ _ ↦ h_quad θ⟩
    ⟨0, le_rfl, fun θ _ ↦ by simp⟩
  simpa [g, setIntegral_univ] using hlap

/-- Sharpness witness: dropping strictly the uniform tail separation condition `h_tail` in
`tendsto_rpow_mul_exp_mul_setIntegral_laplace` invalidates the asymptotic limit, even when
$\psi$ is measurable, nonnegative with $\psi(0) = 0$, satisfies
$\psi(\theta) = \frac{1}{2}\|\theta\|^2$ on $B(0, 1)$ (hence both `h_quad` with $\kappa = 1/2$
and `h_lim` with $H_0 = I_2 \succ 0$), and $g \in L^1(\mathbb{R}^2)$ is positive and continuous
everywhere. -/
theorem not_tendsto_multivariateLaplace_without_tail :
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ if ‖θ‖ < 1 then ‖θ‖ ^ 2 / 2 else 0
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ Real.exp (-‖θ‖ ^ 2 / 2)
    let H₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    Measurable ψ ∧
    (∀ θ, 0 ≤ ψ θ) ∧
    (∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (1 / 2 : ℝ) * ‖θ - 0‖ ^ 2 ≤ ψ θ - ψ 0) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
        (ψ ((((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) • u) - ψ 0))
        atTop (𝓝 (⟪u, H₀.toEuclideanLin u⟫ / 2))) ∧
    ¬ Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((Fintype.card (Fin 2) : ℝ) / 2) *
        Real.exp (((n : ℝ) + 1) * ψ 0) *
        ∫ θ : EuclideanSpace ℝ (Fin 2), Real.exp (-((n : ℝ) + 1) * ψ θ) * g θ)
      atTop (𝓝 ((2 * Real.pi) ^ ((Fintype.card (Fin 2) : ℝ) / 2) *
        H₀.det ^ (-(1 : ℝ) / 2) * g 0)) := by
  intro ψ g H₀
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ_meas : Measurable ψ := by
    refine Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const) ?_
      measurable_const
    exact (continuous_norm.pow 2 |>.div_const 2).measurable
  have hψ_nonneg : ∀ θ, 0 ≤ ψ θ := fun θ ↦ by
    dsimp only [ψ]
    split_ifs <;> positivity
  have h_quad : ∀ θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (1 / 2 : ℝ) * ‖θ - 0‖ ^ 2 ≤ ψ θ - ψ 0 := by
    intro θ hθ
    have hlt : ‖θ‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hθ
    simp only [ψ, hlt, ↓reduceIte, hψ0, sub_zero]
    linarith
  have h_lim : ∀ u : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
        (ψ ((((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) • u) - ψ 0))
        atTop (𝓝 (⟪u, H₀.toEuclideanLin u⟫ / 2)) := by
    intro u
    have h_one : H₀.toEuclideanLin u = u := by ext i; simp [H₀]
    rw [h_one, real_inner_self_eq_norm_sq]
    have ht : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hscale : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2) * ‖u‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, neg_div] using
          (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp ht
      simpa using h0.mul_const ‖u‖
    have hev : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ) + 1) * (ψ ((((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) • u) - ψ 0) =
        ‖u‖ ^ 2 / 2 := by
      filter_upwards [hscale.eventually (gt_mem_nhds zero_lt_one)] with n hn
      have htpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hnorm : ‖(((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) • u‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _)]
        exact hn
      have hsq : (((n : ℝ) + 1) ^ (-(1 : ℝ) / 2)) ^ 2 = ((n : ℝ) + 1)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul htpos.le]
        norm_num [Real.rpow_neg_one]
      rw [hψ0, sub_zero]
      dsimp only [ψ]
      simp only [hnorm, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg htpos.le _), mul_pow, hsq]
      field_simp [htpos.ne']
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  refine ⟨hψ_meas, hψ_nonneg, h_quad, h_lim, ?_⟩
  intro hlim
  have hg_int : Integrable g := by
    have h := integrable_exp_neg_smul_norm_sq (ι := Fin 2) (κ := 1 / 2) (by positivity)
    convert h using 1
    ext θ
    simp only [g]
    ring_nf
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball c (1 / 2)
  have hc_norm : ‖c‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [c, Fin.sum_univ_two]
  let C : ℝ := Real.exp (-(5 / 2 : ℝ) ^ 2 / 2)
  have hC_pos : 0 < C := Real.exp_pos _
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume c (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hK_pos : 0 < C * (volume B).toReal := mul_pos hC_pos hB_pos
  have hB_int : Integrable (B.indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦ C) := by
    rw [integrable_indicator_iff hB_meas]
    exact integrableOn_const (hs := measure_ball_lt_top.ne)
  have h_lower : ∀ n : ℕ, ((n : ℝ) + 1) * (C * (volume B).toReal) ≤
      ((n : ℝ) + 1) ^ ((Fintype.card (Fin 2) : ℝ) / 2) *
        Real.exp (((n : ℝ) + 1) * ψ 0) *
        ∫ θ : EuclideanSpace ℝ (Fin 2), Real.exp (-((n : ℝ) + 1) * ψ θ) * g θ := by
    intro n
    have htpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hf_int : Integrable (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-((n : ℝ) + 1) * ψ θ) * g θ) := by
      refine hg_int.mono' ?_ (Filter.Eventually.of_forall fun θ ↦ ?_)
      · exact (measurable_const.mul hψ_meas).exp.aestronglyMeasurable.mul
          hg_int.aestronglyMeasurable
      · have hpos : 0 ≤ Real.exp (-((n : ℝ) + 1) * ψ θ) * g θ := by
          dsimp only [g]; positivity
        rw [Real.norm_of_nonneg hpos]
        have hle1 : Real.exp (-((n : ℝ) + 1) * ψ θ) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have := hψ_nonneg θ
          nlinarith
        have hg_nn : 0 ≤ g θ := (Real.exp_pos _).le
        nlinarith
    have hpt : ∀ θ : EuclideanSpace ℝ (Fin 2),
        B.indicator (fun _ ↦ C) θ ≤ Real.exp (-((n : ℝ) + 1) * ψ θ) * g θ := by
      intro θ
      by_cases hθ : θ ∈ B
      · rw [Set.indicator_of_mem hθ]
        have hdist : ‖θ - c‖ < 1 / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hθ
        have hge1 : 1 ≤ ‖θ‖ := by
          have htri : ‖c‖ - ‖θ‖ ≤ ‖c - θ‖ := norm_sub_norm_le c θ
          rw [norm_sub_rev] at htri
          linarith
        have hle52 : ‖θ‖ ≤ 5 / 2 := by
          have htri : ‖θ‖ ≤ ‖c‖ + ‖θ - c‖ := by
            calc ‖θ‖ = ‖c + (θ - c)‖ := by abel_nf
              _ ≤ ‖c‖ + ‖θ - c‖ := norm_add_le c (θ - c)
          linarith
        have hnotlt : ¬ ‖θ‖ < 1 := not_lt.mpr hge1
        simp only [ψ, hnotlt, ↓reduceIte, mul_zero, Real.exp_zero, one_mul, C, g]
        apply Real.exp_le_exp.mpr
        have hsq : ‖θ‖ ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg θ]
        linarith
      · rw [Set.indicator_of_notMem hθ]
        dsimp only [g]; positivity
    have hint_le : C * (volume B).toReal ≤
        ∫ θ : EuclideanSpace ℝ (Fin 2), Real.exp (-((n : ℝ) + 1) * ψ θ) * g θ := by
      have h1 := integral_mono hB_int hf_int hpt
      rw [integral_indicator_const C hB_meas, Measure.real, smul_eq_mul, mul_comm] at h1
      exact h1
    have hcard : ((Fintype.card (Fin 2) : ℝ) / 2) = 1 := by norm_num
    rw [hcard, Real.rpow_one, hψ0, mul_zero, Real.exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_left hint_le htpos.le
  have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (C * (volume B).toReal)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hK_pos
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono h_lower hdiv) _ hlim

end Witnesses

end Asymptotics
