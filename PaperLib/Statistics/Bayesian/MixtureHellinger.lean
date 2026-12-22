/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Bayesian.GibbsPosterior

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Hellinger Contraction under Markov Mixtures and Unnormalized Density Bounds

Data-processing contraction of squared Hellinger discrepancy and Hellinger distance under Markov
transition kernels—both for kernel-mixed Radon–Nikodym densities over $\sigma$-finite reference
measures and for general measure-level Giry monad pushforwards $\nu \mapsto \nu.\mathrm{bind}\,K$—
together with an unnormalized-density Hellinger upper bound avoiding separate partition-function
estimation and a concrete strict-contraction benchmark on `Bool`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ProbabilityTheory.kernelMixtureDensity`: measurable kernel-mixed density
  $m_p(x) = \int_W k(w, x)\,p(w)\,\mathrm{d}\psi_0(w)$.

## Main results

* `ProbabilityTheory.kernelMixtureDensity_nonneg`,
  `ProbabilityTheory.measurable_kernelMixtureDensity`,
  `ProbabilityTheory.integrable_kernelMixtureDensity`,
  `ProbabilityTheory.integral_kernelMixtureDensity`: nonnegativity, measurability, integrability,
  and total mass preservation for `ProbabilityTheory.kernelMixtureDensity`.
* `ProbabilityTheory.densityHellingerSq_eq_one_sub_integral_sqrt_mul`: Hellinger-affinity identity
  $H^2_{\psi_0}(p, q) = 1 - \int_W \sqrt{p(w)q(w)}\,\mathrm{d}\psi_0(w)$ for normalized densities.
* `ProbabilityTheory.densityHellingerSq_mixture_le`,
  `ProbabilityTheory.densityHellingerSq_kernelMixtureDensity_le`: data-processing contraction
  $H^2_{\mu_0}(m_p, m_q) \le H^2_{\psi_0}(p, q)$ via Cauchy–Schwarz and Fubini–Tonelli.
* `InformationTheory.hellingerAffinity_le_hellingerAffinity_bind`,
  `InformationTheory.hellingerSq_bind_le`, `InformationTheory.hellingerDist_bind_le`:
  measure-level Markov kernel monotonicity of Hellinger affinity and contraction of squared
  Hellinger distance and Hellinger distance on general measurable spaces.
* `ProbabilityTheory.densityHellingerSq_le_two_mul_integral_sqrt_ratio_sub_one_sq`:
  unnormalized-density bound $H^2_{\psi_0}(p, q) \le 2\int_W (\sqrt{p_u(w)/q_u(w)} - 1)^2 q(w)
  \,\mathrm{d}\psi_0(w)$ for $p = Z^{-1} p_u$ and $q = \widetilde{Z}^{-1} q_u$.
* `ProbabilityTheory.exists_mixtureHellinger_strict_contraction`: concrete non-vacuous benchmark
  witnessing strict Hellinger contraction under a binary Markov transition kernel on `Bool`.

## References

* S. Ghosal and A. van der Vaart, *Fundamentals of Nonparametric Bayesian Inference*,
  Cambridge University Press, 2017, `doi:10.1017/9781139029834`.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  `doi:10.1017/cbo9780511802256`, ISBN `978-0-521-78450-4`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer Nature Switzerland, 2021,
  `doi:10.1007/978-3-030-61871-1`, ISBN `978-3-030-61871-1`.
* Rafael Flock, Yiqiu Dong, Felipe Uribe, Olivier Zahm, *Continuous Gaussian mixture solution
  for linear Bayesian inversion with application to Laplace priors*, arXiv:2408.16594 (2024)
  (source licensed under CC BY 4.0).

## Tags

Hellinger distance, Markov kernel, data-processing inequality, Bayesian inference, mixture density
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section PrivateHelpers

private lemma sq_sqrt_sub_sqrt_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b) ^ 2 = a + b - 2 * √(a * b) := by
  rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha]; ring

private lemma sqrt_mul_le_half_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 := by
  have hsq : 0 ≤ (√a - √b) ^ 2 := sq_nonneg _
  rw [sq_sqrt_sub_sqrt_eq ha hb] at hsq; linarith

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  have hle : a + b ≤ (√a + √b) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  exact (Real.sqrt_le_sqrt hle).trans
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))).le

private lemma unnorm_quadratic_bound {c m : ℝ} (hc : 0 < c) (hm0 : 0 ≤ m) (hmc : m ≤ c) :
    1 - m / c ≤ 2 * c ^ 2 - 4 * m + 2 := by
  have hgoal : (4 - 1 / c) * m ≤ 2 * c ^ 2 + 1 := by
    rcases le_or_gt 4 (1 / c) with h4 | h4
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h4) hm0).trans (by positivity)
    · have h1 : (4 - 1 / c) * m ≤ (4 - 1 / c) * c :=
        mul_le_mul_of_nonneg_left hmc (sub_pos.mpr h4).le
      have h2 : (4 - 1 / c) * c = 4 * c - 1 := by rw [sub_mul, one_div_mul_cancel hc.ne']
      have h3 : 0 ≤ 2 * (c - 1) ^ 2 := by positivity
      linarith
  have hmc_eq : m / c = (1 / c) * m := by ring
  linarith

private lemma epsilon_ratio_pointwise_bound {a b ε : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hε : 0 < ε) :
    a * √((b + ε) / (a + ε)) + b * √((a + ε) / (b + ε)) ≤
      2 * √(a * b) + 2 * √(ε * (a + b + ε)) := by
  have haε : 0 < a + ε := by linarith
  have hbε : 0 < b + ε := by linarith
  have h1 : a * √((b + ε) / (a + ε)) ≤ √((a + ε) * (b + ε)) := by
    calc a * √((b + ε) / (a + ε))
        ≤ (a + ε) * √((b + ε) / (a + ε)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = √((a + ε) ^ 2 * ((b + ε) / (a + ε))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq haε.le]
      _ = √((a + ε) * (b + ε)) := by congr 1; field_simp [haε.ne']
  have h2 : b * √((a + ε) / (b + ε)) ≤ √((a + ε) * (b + ε)) := by
    calc b * √((a + ε) / (b + ε))
        ≤ (b + ε) * √((a + ε) / (b + ε)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = √((b + ε) ^ 2 * ((a + ε) / (b + ε))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbε.le]
      _ = √((a + ε) * (b + ε)) := by congr 1; field_simp [hbε.ne']
  have h3 : √((a + ε) * (b + ε)) ≤ √(a * b) + √(ε * (a + b + ε)) := by
    rw [show (a + ε) * (b + ε) = a * b + ε * (a + b + ε) by ring]
    exact sqrt_add_le_sqrt_add_sqrt (mul_nonneg ha0 hb0) (by positivity)
  linarith

private lemma integrable_of_integral_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∫ x, f x ∂μ = 1) : Integrable f μ := by
  by_contra hnot; rw [integral_undef hnot] at hf; norm_num at hf

private lemma integrable_sqrt_mul_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hg_nn : 0 ≤ᵐ[μ] g) :
    Integrable (fun x ↦ √(f x * g x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ √(f x * g x)) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (hf_int.aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
  refine ((hf_int.add hg_int).div_const 2).mono' hmeas ?_
  filter_upwards [hf_nn, hg_nn] with x hfx hgx
  rw [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sqrt_mul_le_half_add hfx hgx

private lemma integrable_kernel_mul_prod {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]
    {ψ₀ : Measure W} {μ₀ : Measure X} [SigmaFinite μ₀]
    {k : W → X → ℝ} {p : W → ℝ}
    (hk_meas : Measurable k.uncurry) (hk_nn : ∀ w x, 0 ≤ k w x)
    (hk_int_one : ∀ w, ∫ x, k w x ∂μ₀ = 1)
    (hp_meas : Measurable p) (hp_nn : ∀ w, 0 ≤ p w) (hp_int_one : ∫ w, p w ∂ψ₀ = 1) :
    Integrable (fun z : W × X ↦ k z.1 z.2 * p z.1) (ψ₀.prod μ₀) := by
  have hp_int : Integrable p ψ₀ := integrable_of_integral_one hp_int_one
  have hk_int : ∀ w, Integrable (k w) μ₀ := fun w ↦ integrable_of_integral_one (hk_int_one w)
  have hF_meas : Measurable (fun z : W × X ↦ k z.1 z.2 * p z.1) :=
    hk_meas.mul (hp_meas.comp measurable_fst)
  refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (f := fun z : W × X ↦ k z.1 z.2 * p z.1)
      (ae_of_all _ fun z ↦ mul_nonneg (hk_nn z.1 z.2) (hp_nn z.1)),
    lintegral_prod _ hF_meas.ennreal_ofReal.aemeasurable]
  have hinner : ∀ w, ∫⁻ x, ENNReal.ofReal (k w x * p w) ∂μ₀ = ENNReal.ofReal (p w) := fun w ↦ by
    simp_rw [ENNReal.ofReal_mul (hk_nn w _)]
    rw [lintegral_mul_const _ (hk_meas.of_uncurry_left.ennreal_ofReal),
      ← ofReal_integral_eq_lintegral_ofReal (hk_int w) (ae_of_all _ (hk_nn w)),
      hk_int_one w, ENNReal.ofReal_one, one_mul]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nn), hp_int_one,
    ENNReal.ofReal_one]
  exact ENNReal.one_lt_top

private lemma smoothed_ratio_props {X : Type*} [MeasurableSpace X] {u v : X → ℝ}
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_bounds : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv_bounds : ∀ x, 0 ≤ v x ∧ v x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    let φ : X → ℝ := fun x ↦ √((v x + ε) / (u x + ε))
    Measurable φ ∧ (∀ x, 0 < φ x) ∧ (∀ x, φ x ≤ √((1 + ε) / ε)) ∧
      (∀ (γ : Measure X) [IsFiniteMeasure γ], Integrable φ γ) := by
  intro φ
  have hφ_meas : Measurable φ :=
    Real.continuous_sqrt.measurable.comp
      ((hv_meas.add measurable_const).div (hu_meas.add measurable_const))
  have hφ_pos : ∀ x, 0 < φ x := fun x ↦
    Real.sqrt_pos.mpr (div_pos (by linarith [(hv_bounds x).1]) (by linarith [(hu_bounds x).1]))
  have hφ_le : ∀ x, φ x ≤ √((1 + ε) / ε) := fun x ↦ Real.sqrt_le_sqrt
    (div_le_div₀ (by positivity) (by linarith [(hv_bounds x).2]) hε (by linarith [(hu_bounds x).1]))
  refine ⟨hφ_meas, hφ_pos, hφ_le, fun γ _ ↦ Integrable.of_bound hφ_meas.aestronglyMeasurable
    (√((1 + ε) / ε)) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (hφ_pos x).le]; exact hφ_le x)⟩

private lemma dirac_bool_eq_withDensity (b₀ : Bool) :
    Measure.dirac b₀ =
      (Measure.count : Measure Bool).withDensity
        (fun b ↦ ENNReal.ofReal (if b = b₀ then 1 else 0)) := by
  ext s _
  rw [withDensity_apply _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, lintegral_fintype, Fintype.sum_bool]
  cases b₀ <;> by_cases hsf : false ∈ s <;> by_cases hst : true ∈ s <;>
    simp [Measure.restrict_apply MeasurableSet.of_discrete, hsf, hst]
  all_goals
    have hs_empty : s = ∅ := by ext b; cases b <;> simp [hsf, hst]
    simp [hs_empty]

end PrivateHelpers

/-! ### Kernel-mixed densities and density Hellinger contraction -/

namespace ProbabilityTheory

section KernelMixtureDefs

variable {W X : Type*} [MeasurableSpace W]

/-- The Markov kernel-mixed density $m_p(x) = \int_W k(w, x)\,p(w)\,\mathrm{d}\psi_0(w)$ obtained by
pushing a density `p` on `W` forward through a transition kernel density `k : W → X → ℝ`. -/
@[expose] noncomputable def kernelMixtureDensity (ψ₀ : Measure W) (k : W → X → ℝ) (p : W → ℝ)
    (x : X) : ℝ :=
  ∫ w, k w x * p w ∂ψ₀

/-- Unfolding equation for `ProbabilityTheory.kernelMixtureDensity`. -/
theorem kernelMixtureDensity_def (ψ₀ : Measure W) (k : W → X → ℝ) (p : W → ℝ) :
    kernelMixtureDensity ψ₀ k p = fun x ↦ ∫ w, k w x * p w ∂ψ₀ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.kernelMixtureDensity`. -/
@[simp, grind =]
theorem kernelMixtureDensity_apply (ψ₀ : Measure W) (k : W → X → ℝ) (p : W → ℝ) (x : X) :
    kernelMixtureDensity ψ₀ k p x = ∫ w, k w x * p w ∂ψ₀ := rfl

/-- Nonnegativity of `ProbabilityTheory.kernelMixtureDensity` for nonnegative `k` and `p`. -/
theorem kernelMixtureDensity_nonneg (ψ₀ : Measure W) {k : W → X → ℝ} {p : W → ℝ}
    (hk : ∀ w x, 0 ≤ k w x) (hp : ∀ w, 0 ≤ p w) (x : X) :
    0 ≤ kernelMixtureDensity ψ₀ k p x :=
  integral_nonneg fun w ↦ mul_nonneg (hk w x) (hp w)

end KernelMixtureDefs

section KernelMixture

variable {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]

/-- Measurability of `ProbabilityTheory.kernelMixtureDensity` over a $\sigma$-finite measure. -/
@[fun_prop]
theorem measurable_kernelMixtureDensity (ψ₀ : Measure W) [SigmaFinite ψ₀]
    {k : W → X → ℝ} {p : W → ℝ} (hk : Measurable k.uncurry) (hp : Measurable p) :
    Measurable (kernelMixtureDensity ψ₀ k p) := by
  rw [kernelMixtureDensity_def]
  have hswap : Measurable (Function.uncurry fun x w ↦ k w x * p w) :=
    (hk.comp measurable_swap).mul (hp.comp measurable_snd)
  exact (StronglyMeasurable.integral_prod_right hswap.stronglyMeasurable).measurable

/-- Integrability of `ProbabilityTheory.kernelMixtureDensity` under a Markov kernel density `k` and
probability density `p`. -/
theorem integrable_kernelMixtureDensity {ψ₀ : Measure W} {μ₀ : Measure X}
    [SigmaFinite ψ₀] [SigmaFinite μ₀] {k : W → X → ℝ} {p : W → ℝ}
    (hk_meas : Measurable k.uncurry) (hk_nn : ∀ w x, 0 ≤ k w x)
    (hk_int_one : ∀ w, ∫ x, k w x ∂μ₀ = 1)
    (hp_meas : Measurable p) (hp_nn : ∀ w, 0 ≤ p w) (hp_int_one : ∫ w, p w ∂ψ₀ = 1) :
    Integrable (kernelMixtureDensity ψ₀ k p) μ₀ := by
  have hswap : Integrable (fun z : X × W ↦ k z.2 z.1 * p z.2) (μ₀.prod ψ₀) :=
    (integrable_kernel_mul_prod hk_meas hk_nn hk_int_one hp_meas hp_nn hp_int_one).swap
  simpa [kernelMixtureDensity_def] using hswap.integral_prod_left

/-- Total mass preservation: `∫ x, kernelMixtureDensity ψ₀ k p x ∂μ₀ = 1` for a Markov kernel
density `k` and probability density `p`. -/
theorem integral_kernelMixtureDensity {ψ₀ : Measure W} {μ₀ : Measure X}
    [SigmaFinite ψ₀] [SigmaFinite μ₀] {k : W → X → ℝ} {p : W → ℝ}
    (hk_meas : Measurable k.uncurry) (hk_nn : ∀ w x, 0 ≤ k w x)
    (hk_int_one : ∀ w, ∫ x, k w x ∂μ₀ = 1)
    (hp_meas : Measurable p) (hp_nn : ∀ w, 0 ≤ p w) (hp_int_one : ∫ w, p w ∂ψ₀ = 1) :
    ∫ x, kernelMixtureDensity ψ₀ k p x ∂μ₀ = 1 := by
  have hswap : Integrable (fun z : X × W ↦ k z.2 z.1 * p z.2) (μ₀.prod ψ₀) :=
    (integrable_kernel_mul_prod hk_meas hk_nn hk_int_one hp_meas hp_nn hp_int_one).swap
  rw [kernelMixtureDensity_def, integral_integral_swap hswap]
  have hinner : ∀ w, ∫ x, k w x * p w ∂μ₀ = p w := fun w ↦ by
    rw [integral_mul_const, hk_int_one w, one_mul]
  simp_rw [hinner, hp_int_one]

/-- Hellinger-affinity identity for normalized densities: when `p` and `q` are `ψ₀`-almost
everywhere nonnegative and integrate to `1`,
`densityHellingerSq ψ₀ p q = 1 - ∫ w, √(p w * q w) ∂ψ₀`. -/
theorem densityHellingerSq_eq_one_sub_integral_sqrt_mul {ψ₀ : Measure W} {p q : W → ℝ}
    (hp_nn : 0 ≤ᵐ[ψ₀] p) (hq_nn : 0 ≤ᵐ[ψ₀] q)
    (hp_int_one : ∫ w, p w ∂ψ₀ = 1) (hq_int_one : ∫ w, q w ∂ψ₀ = 1) :
    densityHellingerSq ψ₀ p q = 1 - ∫ w, √(p w * q w) ∂ψ₀ := by
  have hp_int : Integrable p ψ₀ := integrable_of_integral_one hp_int_one
  have hq_int : Integrable q ψ₀ := integrable_of_integral_one hq_int_one
  have hsqrt_int := integrable_sqrt_mul_of_integrable hp_int hq_int hp_nn hq_nn
  have hcongr : (fun w ↦ (√(p w) - √(q w)) ^ 2) =ᵐ[ψ₀]
      fun w ↦ p w + q w - 2 * √(p w * q w) := by
    filter_upwards [hp_nn, hq_nn] with w hpw hqw
    exact sq_sqrt_sub_sqrt_eq hpw hqw
  have hpq : Integrable (fun w ↦ p w + q w) ψ₀ := hp_int.add hq_int
  rw [densityHellingerSq_def, integral_congr_ae hcongr,
    integral_sub hpq (hsqrt_int.const_mul 2), integral_add hp_int hq_int,
    integral_const_mul, hp_int_one, hq_int_one]
  ring

/-- **Data-processing contraction for density Hellinger discrepancy**: pushing two normalized
nonnegative densities `p, q` through a measurable Markov transition density `k` cannot increase
squared Hellinger discrepancy: `densityHellingerSq μ₀ mp mq ≤ densityHellingerSq ψ₀ p q`. -/
theorem densityHellingerSq_mixture_le {ψ₀ : Measure W} {μ₀ : Measure X}
    [SigmaFinite ψ₀] [SigmaFinite μ₀] {k : W → X → ℝ} {p q : W → ℝ}
    (hk_meas : Measurable k.uncurry) (hk_nn : ∀ w x, 0 ≤ k w x)
    (hk_int_one : ∀ w, ∫ x, k w x ∂μ₀ = 1)
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nn : ∀ w, 0 ≤ p w) (hq_nn : ∀ w, 0 ≤ q w)
    (hp_int_one : ∫ w, p w ∂ψ₀ = 1) (hq_int_one : ∫ w, q w ∂ψ₀ = 1) :
    let mp : X → ℝ := fun x ↦ ∫ w, k w x * p w ∂ψ₀
    let mq : X → ℝ := fun x ↦ ∫ w, k w x * q w ∂ψ₀
    densityHellingerSq μ₀ mp mq ≤ densityHellingerSq ψ₀ p q := by
  intro mp mq
  -- Step 1: Establish product integrability and total mass preservation for `mp`, `mq`, and
  -- `k w x * √(p w * q w)`.
  have hprodp := integrable_kernel_mul_prod hk_meas hk_nn hk_int_one hp_meas hp_nn hp_int_one
  have hprodq := integrable_kernel_mul_prod hk_meas hk_nn hk_int_one hq_meas hq_nn hq_int_one
  have hswapp : Integrable (fun z : X × W ↦ k z.2 z.1 * p z.2) (μ₀.prod ψ₀) := hprodp.swap
  have hswapq : Integrable (fun z : X × W ↦ k z.2 z.1 * q z.2) (μ₀.prod ψ₀) := hprodq.swap
  have hmp_one := integral_kernelMixtureDensity hk_meas hk_nn hk_int_one hp_meas hp_nn hp_int_one
  have hmq_one := integral_kernelMixtureDensity hk_meas hk_nn hk_int_one hq_meas hq_nn hq_int_one
  have hmp_nn : 0 ≤ᵐ[μ₀] mp :=
    ae_of_all _ fun x ↦ integral_nonneg fun w ↦ mul_nonneg (hk_nn w x) (hp_nn w)
  have hmq_nn : 0 ≤ᵐ[μ₀] mq :=
    ae_of_all _ fun x ↦ integral_nonneg fun w ↦ mul_nonneg (hk_nn w x) (hq_nn w)
  have hsqrt_mp_mq_int := integrable_sqrt_mul_of_integrable
    hswapp.integral_prod_left hswapq.integral_prod_left hmp_nn hmq_nn
  have hprodsqrt : Integrable (fun z : W × X ↦ k z.1 z.2 * √(p z.1 * q z.1)) (ψ₀.prod μ₀) := by
    have hmeas : Measurable (fun z : W × X ↦ k z.1 z.2 * √(p z.1 * q z.1)) :=
      hk_meas.mul (Real.continuous_sqrt.measurable.comp
        ((hp_meas.comp measurable_fst).mul (hq_meas.comp measurable_fst)))
    refine ((hprodp.add hprodq).div_const 2).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with z
    rw [Pi.add_apply,
      Real.norm_of_nonneg (mul_nonneg (hk_nn z.1 z.2) (Real.sqrt_nonneg _))]
    have hle := mul_le_mul_of_nonneg_left (sqrt_mul_le_half_add (hp_nn z.1) (hq_nn z.1))
      (hk_nn z.1 z.2)
    linarith
  have hswapsqrt : Integrable (fun z : X × W ↦ k z.2 z.1 * √(p z.2 * q z.2)) (μ₀.prod ψ₀) :=
    hprodsqrt.swap
  -- Step 2: Apply Cauchy–Schwarz in `L²(ψ₀)` for `μ₀`-almost every `x`.
  have hcs_ae : ∀ᵐ x ∂μ₀, ∫ w, k w x * √(p w * q w) ∂ψ₀ ≤ √(mp x * mq x) := by
    filter_upwards [hswapp.prod_right_ae, hswapq.prod_right_ae] with x hxp hxq
    set u : W → ℝ := fun w ↦ √(k w x * p w)
    set v : W → ℝ := fun w ↦ √(k w x * q w)
    have hu2 : (fun w ↦ u w ^ 2) = fun w ↦ k w x * p w :=
      funext fun w ↦ Real.sq_sqrt (mul_nonneg (hk_nn w x) (hp_nn w))
    have hv2 : (fun w ↦ v w ^ 2) = fun w ↦ k w x * q w :=
      funext fun w ↦ Real.sq_sqrt (mul_nonneg (hk_nn w x) (hq_nn w))
    have hu_l2 : MemLp u 2 ψ₀ := (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hxp.aestronglyMeasurable)).mpr (hu2 ▸ hxp)
    have hv_l2 : MemLp v 2 ψ₀ := (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hxq.aestronglyMeasurable)).mpr (hv2 ▸ hxq)
    have huv_eq : (fun w ↦ u w * v w) = fun w ↦ k w x * √(p w * q w) := by
      ext w; dsimp [u, v]
      rw [← Real.sqrt_mul (mul_nonneg (hk_nn w x) (hp_nn w)),
        show (k w x * p w) * (k w x * q w) = k w x ^ 2 * (p w * q w) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hk_nn w x)]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_l2 hv_l2
    rw [huv_eq, hu2, hv2] at hcs
    have hnonneg : 0 ≤ ∫ w, k w x * √(p w * q w) ∂ψ₀ :=
      integral_nonneg fun w ↦ mul_nonneg (hk_nn w x) (Real.sqrt_nonneg _)
    exact (Real.sqrt_sq hnonneg).symm.trans_le (Real.sqrt_le_sqrt hcs)
  -- Step 3: Swap integrals by Fubini and translate affinity monotonicity to Hellinger discrepancy.
  have haff_le : ∫ w, √(p w * q w) ∂ψ₀ ≤ ∫ x, √(mp x * mq x) ∂μ₀ := by
    have h1 := integral_mono_ae hswapsqrt.integral_prod_left hsqrt_mp_mq_int hcs_ae
    rw [integral_integral_swap hswapsqrt] at h1
    have hinner : ∀ w, ∫ x, k w x * √(p w * q w) ∂μ₀ = √(p w * q w) := fun w ↦ by
      rw [integral_mul_const, hk_int_one w, one_mul]
    simpa only [hinner] using h1
  rw [densityHellingerSq_eq_one_sub_integral_sqrt_mul hmp_nn hmq_nn hmp_one hmq_one,
    densityHellingerSq_eq_one_sub_integral_sqrt_mul (ae_of_all _ hp_nn) (ae_of_all _ hq_nn)
      hp_int_one hq_int_one]
  linarith

/-- Restated form of `ProbabilityTheory.densityHellingerSq_mixture_le` in terms of
`ProbabilityTheory.kernelMixtureDensity`. -/
theorem densityHellingerSq_kernelMixtureDensity_le {ψ₀ : Measure W} {μ₀ : Measure X}
    [SigmaFinite ψ₀] [SigmaFinite μ₀] {k : W → X → ℝ} {p q : W → ℝ}
    (hk_meas : Measurable k.uncurry) (hk_nn : ∀ w x, 0 ≤ k w x)
    (hk_int_one : ∀ w, ∫ x, k w x ∂μ₀ = 1)
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nn : ∀ w, 0 ≤ p w) (hq_nn : ∀ w, 0 ≤ q w)
    (hp_int_one : ∫ w, p w ∂ψ₀ = 1) (hq_int_one : ∫ w, q w ∂ψ₀ = 1) :
    densityHellingerSq μ₀ (kernelMixtureDensity ψ₀ k p) (kernelMixtureDensity ψ₀ k q) ≤
      densityHellingerSq ψ₀ p q :=
  densityHellingerSq_mixture_le hk_meas hk_nn hk_int_one hp_meas hq_meas hp_nn hq_nn
    hp_int_one hq_int_one

end KernelMixture

end ProbabilityTheory

/-! ### Measure-level Markov kernel Hellinger data processing -/

namespace InformationTheory

section MarkovKernelContraction

variable {W X : Type*} [MeasurableSpace W] [MeasurableSpace X]

private lemma isProbabilityMeasure_bind_of_prob (ν : Measure W) [IsProbabilityMeasure ν]
    {K : W → Measure X} (hK : Measurable K) (hK_prob : ∀ w, IsProbabilityMeasure (K w)) :
    IsProbabilityMeasure (ν.bind K) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
      simp [fun w ↦ (hK_prob w).measure_univ]⟩

/-- **Data-processing monotonicity of Hellinger affinity under Markov kernels**: pushing two
probability measures `ν₁, ν₂` forward along a measurable Markov kernel `K : W → Measure X` cannot
decrease their Hellinger affinity:
`hellingerAffinity ν₁ ν₂ ≤ hellingerAffinity (ν₁.bind K) (ν₂.bind K)`. -/
theorem hellingerAffinity_le_hellingerAffinity_bind
    (ν₁ ν₂ : Measure W) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {K : W → Measure X} (hK : Measurable K) (hK_prob : ∀ w, IsProbabilityMeasure (K w)) :
    hellingerAffinity ν₁ ν₂ ≤ hellingerAffinity (ν₁.bind K) (ν₂.bind K) := by
  let _inst₁ : IsProbabilityMeasure (ν₁.bind K) := isProbabilityMeasure_bind_of_prob ν₁ hK hK_prob
  let _inst₂ : IsProbabilityMeasure (ν₂.bind K) := isProbabilityMeasure_bind_of_prob ν₂ hK hK_prob
  set μ₁ := ν₁.bind K
  set μ₂ := ν₂.bind K
  set ρ := μ₁ + μ₂
  set a : X → ℝ := fun x ↦ min ((μ₁.rnDeriv ρ x).toReal) 1
  set b : X → ℝ := fun x ↦ min ((μ₂.rnDeriv ρ x).toReal) 1
  have ha_meas : Measurable a :=
    (Measure.measurable_rnDeriv μ₁ ρ).ennreal_toReal.min measurable_const
  have hb_meas : Measurable b :=
    (Measure.measurable_rnDeriv μ₂ ρ).ennreal_toReal.min measurable_const
  have ha_bounds : ∀ x, 0 ≤ a x ∧ a x ≤ 1 := fun x ↦
    ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
  have hb_bounds : ∀ x, 0 ≤ b x ∧ b x ≤ 1 := fun x ↦
    ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩
  -- Step 1: Truncated Radon–Nikodym densities `a, b` satisfy `a + b = 1` `ρ`-a.e.
  have hab_ae : ∀ᵐ x ∂ρ,
      a x = (μ₁.rnDeriv ρ x).toReal ∧ b x = (μ₂.rnDeriv ρ x).toReal ∧ a x + b x = 1 := by
    filter_upwards [Measure.rnDeriv_add μ₁ μ₂ ρ, ρ.rnDeriv_self,
      μ₁.rnDeriv_lt_top ρ, μ₂.rnDeriv_lt_top ρ] with x haddx hselfx hlt1x hlt2x
    have hsum : (μ₁.rnDeriv ρ x).toReal + (μ₂.rnDeriv ρ x).toReal = 1 := by
      rw [← ENNReal.toReal_add hlt1x.ne hlt2x.ne, ← Pi.add_apply, ← haddx, hselfx,
        ENNReal.toReal_one]
    have ha1 : (μ₁.rnDeriv ρ x).toReal ≤ 1 := by
      linarith [ENNReal.toReal_nonneg (a := μ₂.rnDeriv ρ x)]
    have hb1 : (μ₂.rnDeriv ρ x).toReal ≤ 1 := by
      linarith [ENNReal.toReal_nonneg (a := μ₁.rnDeriv ρ x)]
    dsimp [a, b]
    refine ⟨min_eq_left ha1, min_eq_left hb1, ?_⟩
    rw [min_eq_left ha1, min_eq_left hb1, hsum]
  have hμ₁ρ : μ₁ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right μ₂
  have hμ₂ρ : μ₂ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' μ₁
  have hε_bound : ∀ {ε : ℝ}, 0 < ε →
      hellingerAffinity ν₁ ν₂ ≤ hellingerAffinity μ₁ μ₂ + 2 * √(ε * (2 + ε)) := by
    intro ε hε
    set φ : X → ℝ := fun x ↦ √((b x + ε) / (a x + ε))
    set ψ : X → ℝ := fun x ↦ √((a x + ε) / (b x + ε))
    obtain ⟨hφ_meas, hφ_pos, hφ_le, hφ_int⟩ :=
      smoothed_ratio_props ha_meas hb_meas ha_bounds hb_bounds hε
    obtain ⟨hψ_meas, hψ_pos, hψ_le, hψ_int⟩ :=
      smoothed_ratio_props hb_meas ha_meas hb_bounds ha_bounds hε
    have h_upper : ∫ x, φ x ∂μ₁ + ∫ x, ψ x ∂μ₂ ≤
        2 * hellingerAffinity μ₁ μ₂ + 4 * √(ε * (2 + ε)) := by
      have h1 : ∫ x, φ x ∂μ₁ = ∫ x, a x * φ x ∂ρ := by
        rw [← integral_toReal_rnDeriv_mul hμ₁ρ]
        exact integral_congr_ae (hab_ae.mono fun x ⟨hax, _, _⟩ ↦ by dsimp only; rw [hax])
      have h2 : ∫ x, ψ x ∂μ₂ = ∫ x, b x * ψ x ∂ρ := by
        rw [← integral_toReal_rnDeriv_mul hμ₂ρ]
        exact integral_congr_ae (hab_ae.mono fun x ⟨_, hbx, _⟩ ↦ by dsimp only; rw [hbx])
      have hint1 : Integrable (fun x ↦ a x * φ x) ρ :=
        (hφ_int ρ).mono' (ha_meas.mul hφ_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (ha_bounds x).1 (hφ_pos x).le)]
          exact mul_le_of_le_one_left (hφ_pos x).le (ha_bounds x).2)
      have hint2 : Integrable (fun x ↦ b x * ψ x) ρ :=
        (hψ_int ρ).mono' (hb_meas.mul hψ_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hb_bounds x).1 (hψ_pos x).le)]
          exact mul_le_of_le_one_left (hψ_pos x).le (hb_bounds x).2)
      have h2sqrt_int : Integrable (fun x ↦ 2 * √(a x * b x)) ρ :=
        (integrable_const (2 : ℝ)).mono'
          ((Real.continuous_sqrt.measurable.comp (ha_meas.mul hb_meas)).const_mul
            2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            have hhalf := sqrt_mul_le_half_add (ha_bounds x).1 (hb_bounds x).1
            linarith [(ha_bounds x).2, (hb_bounds x).2])
      rw [h1, h2, ← integral_add hint1 hint2]
      have hmono := integral_mono_ae (hint1.add hint2)
        (h2sqrt_int.add (integrable_const (2 * √(ε * (2 + ε))))) (by
        filter_upwards [hab_ae] with x ⟨_, _, hab1⟩
        have hpt := epsilon_ratio_pointwise_bound (ha_bounds x).1 (hb_bounds x).1 hε
        have hab2 : a x + b x + ε ≤ 2 + ε := by linarith
        have hsqle := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hab2 hε.le)
        dsimp only [Pi.add_apply, φ, ψ] at hpt ⊢; linarith)
      have hconst_int : Integrable (fun _ : X ↦ 2 * √(ε * (2 + ε))) ρ := integrable_const _
      simp only [Pi.add_apply] at hmono
      rw [integral_add h2sqrt_int hconst_int, integral_const_mul, integral_const] at hmono
      have haff_eq : ∫ x, √(a x * b x) ∂ρ = hellingerAffinity μ₁ μ₂ := by
        rw [hellingerAffinity_def]
        exact integral_congr_ae (hab_ae.mono fun x ⟨hax, hbx, _⟩ ↦ by dsimp only; rw [hax, hbx])
      have hρ_mass : ρ.real univ = 2 := by simp only [ρ, Measure.real, add_apply]; norm_num
      rw [haff_eq, smul_eq_mul, hρ_mass] at hmono
      linarith
    -- Step 2: Disintegrate along `K` and apply Cauchy–Schwarz on each fiber `K w`.
    have h_lower : 2 * hellingerAffinity ν₁ ν₂ ≤ ∫ x, φ x ∂μ₁ + ∫ x, ψ x ∂μ₂ := by
      set ξ := ν₁ + ν₂
      set p : W → ℝ := fun w ↦ (ν₁.rnDeriv ξ w).toReal
      set q : W → ℝ := fun w ↦ (ν₂.rnDeriv ξ w).toReal
      have hp_meas : Measurable p := (Measure.measurable_rnDeriv ν₁ ξ).ennreal_toReal
      have hq_meas : Measurable q := (Measure.measurable_rnDeriv ν₂ ξ).ennreal_toReal
      have hξ_bind : ξ.bind K = μ₁ + μ₂ := by
        ext s hs; simp [ξ, μ₁, μ₂, Measure.bind_apply hs hK.aemeasurable]
      have hIφ_meas : AEStronglyMeasurable (fun w ↦ ∫ x, φ x ∂K w) ξ :=
        (Measure.integrable_integral_bind hK.aemeasurable
          (hξ_bind ▸ (hφ_int μ₁).add_measure (hφ_int μ₂))).aestronglyMeasurable
      have hIψ_meas : AEStronglyMeasurable (fun w ↦ ∫ x, ψ x ∂K w) ξ :=
        (Measure.integrable_integral_bind hK.aemeasurable
          (hξ_bind ▸ (hψ_int μ₁).add_measure (hψ_int μ₂))).aestronglyMeasurable
      have hI_bdd : ∀ {f : X → ℝ}, (∀ x, 0 < f x) → (∀ x, f x ≤ √((1 + ε) / ε)) →
          (∀ (γ : Measure X) [IsFiniteMeasure γ], Integrable f γ) →
          ∀ w, ‖∫ x, f x ∂K w‖ ≤ √((1 + ε) / ε) := fun {f} hf_pos hf_le hf_int w ↦ by
        let _instK : IsProbabilityMeasure (K w) := hK_prob w
        rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ (hf_pos x).le)]
        calc ∫ x, f x ∂K w ≤ ∫ _, √((1 + ε) / ε) ∂K w :=
              integral_mono (hf_int (K w)) (integrable_const _) hf_le
          _ = √((1 + ε) / ε) := by simp
      have hpI_int : Integrable (fun w ↦ p w * ∫ x, φ x ∂K w) ξ :=
        ((Measure.integrable_toReal_rnDeriv (μ := ν₁) (ν := ξ)).bdd_mul
          hIφ_meas (ae_of_all _ (hI_bdd hφ_pos hφ_le hφ_int))).congr
          (ae_of_all _ fun w ↦ mul_comm _ _)
      have hqI_int : Integrable (fun w ↦ q w * ∫ x, ψ x ∂K w) ξ :=
        ((Measure.integrable_toReal_rnDeriv (μ := ν₂) (ν := ξ)).bdd_mul
          hIψ_meas (ae_of_all _ (hI_bdd hψ_pos hψ_le hψ_int))).congr
          (ae_of_all _ fun w ↦ mul_comm _ _)
      have hsqrt_pq_int : Integrable (fun w ↦ 2 * √(p w * q w)) ξ :=
        ((Measure.integrable_toReal_rnDeriv (μ := ν₁)).add
          (Measure.integrable_toReal_rnDeriv (μ := ν₂))).mono'
          ((Real.continuous_sqrt.measurable.comp
            (hp_meas.mul hq_meas)).const_mul 2).aestronglyMeasurable (ae_of_all _ fun w ↦ by
            rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
            have hhalf := sqrt_mul_le_half_add (ENNReal.toReal_nonneg (a := ν₁.rnDeriv ξ w))
              (ENNReal.toReal_nonneg (a := ν₂.rnDeriv ξ w))
            linarith)
      rw [Measure.integral_bind hK.aemeasurable (hφ_int μ₁),
        Measure.integral_bind hK.aemeasurable (hψ_int μ₂),
        ← integral_toReal_rnDeriv_mul (μ := ν₁) (ν := ξ)
          (Measure.AbsolutelyContinuous.rfl.add_right ν₂),
        ← integral_toReal_rnDeriv_mul (μ := ν₂) (ν := ξ)
          (Measure.AbsolutelyContinuous.rfl.add_right' ν₁),
        ← integral_add hpI_int hqI_int, hellingerAffinity_def, ← integral_const_mul]
      refine integral_mono_ae hsqrt_pq_int (hpI_int.add hqI_int) (ae_of_all _ fun w ↦ ?_)
      let _instK : IsProbabilityMeasure (K w) := hK_prob w
      set u : X → ℝ := fun x ↦ √(φ x)
      set v : X → ℝ := fun x ↦ √(ψ x)
      have hu2 : (fun x ↦ u x ^ 2) = φ := funext fun x ↦ Real.sq_sqrt (hφ_pos x).le
      have hv2 : (fun x ↦ v x ^ 2) = ψ := funext fun x ↦ Real.sq_sqrt (hψ_pos x).le
      have hu_l2 : MemLp u 2 (K w) := (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.measurable.comp hφ_meas).aestronglyMeasurable).mpr
        (hu2 ▸ hφ_int (K w))
      have hv_l2 : MemLp v 2 (K w) := (memLp_two_iff_integrable_sq
        (Real.continuous_sqrt.measurable.comp hψ_meas).aestronglyMeasurable).mpr
        (hv2 ▸ hψ_int (K w))
      have huv_one : (fun x ↦ u x * v x) = fun _ ↦ (1 : ℝ) := by
        ext x; dsimp [u, v]
        rw [← Real.sqrt_mul (hφ_pos x).le]; dsimp [φ, ψ]
        rw [← Real.sqrt_mul
            (div_nonneg (by linarith [(hb_bounds x).1]) (by linarith [(ha_bounds x).1])),
          div_mul_div_cancel₀ (by linarith [(ha_bounds x).1] : a x + ε ≠ 0),
          div_self (by linarith [(hb_bounds x).1] : b x + ε ≠ 0), Real.sqrt_one, Real.sqrt_one]
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_l2 hv_l2
      rw [huv_one, hu2, hv2, integral_const, probReal_univ, one_smul, one_pow] at hcs
      set A := ∫ x, φ x ∂K w
      set B := ∫ x, ψ x ∂K w
      have hA_nn : 0 ≤ A := integral_nonneg fun x ↦ (hφ_pos x).le
      have hB_nn : 0 ≤ B := integral_nonneg fun x ↦ (hψ_pos x).le
      have h1_le_sqrt : 1 ≤ √(A * B) := by simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hcs
      have hp_nn : 0 ≤ p w := ENNReal.toReal_nonneg
      have hq_nn : 0 ≤ q w := ENNReal.toReal_nonneg
      have hamgm := sqrt_mul_le_half_add (mul_nonneg hp_nn hA_nn) (mul_nonneg hq_nn hB_nn)
      have hprod_sqrt : √(p w * q w) ≤ √((p w * A) * (q w * B)) := by
        rw [show (p w * A) * (q w * B) = (p w * q w) * (A * B) by ring,
          Real.sqrt_mul (mul_nonneg hp_nn hq_nn)]
        exact le_mul_of_one_le_right (Real.sqrt_nonneg _) h1_le_sqrt
      dsimp only [Pi.add_apply]; linarith
    linarith
  -- Step 3: Let `ε ↓ 0` along `𝓝[>] 0`.
  have htend : Tendsto (fun ε : ℝ ↦ hellingerAffinity μ₁ μ₂ + 2 * √(ε * (2 + ε)))
      (𝓝[>] 0) (𝓝 (hellingerAffinity μ₁ μ₂)) := by
    have h0 : Continuous (fun ε : ℝ ↦ hellingerAffinity μ₁ μ₂ + 2 * √(ε * (2 + ε))) := by
      fun_prop
    have hcw := (h0.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)
    rw [ContinuousWithinAt, zero_mul, Real.sqrt_zero, mul_zero, add_zero] at hcw
    exact hcw
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε (hε : ε ∈ Ioi 0) ↦ hε_bound hε)

/-- **Measure-level Markov kernel Hellinger contraction**: for any probability measures
`ν₁, ν₂ : Measure W` and measurable Markov kernel `K : W → Measure X`,
`hellingerSq (ν₁.bind K) (ν₂.bind K) ≤ hellingerSq ν₁ ν₂`. -/
theorem hellingerSq_bind_le
    (ν₁ ν₂ : Measure W) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {K : W → Measure X} (hK : Measurable K) (hK_prob : ∀ w, IsProbabilityMeasure (K w)) :
    hellingerSq (ν₁.bind K) (ν₂.bind K) ≤ hellingerSq ν₁ ν₂ := by
  let _inst₁ : IsProbabilityMeasure (ν₁.bind K) := isProbabilityMeasure_bind_of_prob ν₁ hK hK_prob
  let _inst₂ : IsProbabilityMeasure (ν₂.bind K) := isProbabilityMeasure_bind_of_prob ν₂ hK hK_prob
  rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity,
    hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
  linarith [hellingerAffinity_le_hellingerAffinity_bind ν₁ ν₂ hK hK_prob]

/-- **Measure-level Markov kernel Hellinger distance contraction**: for any probability measures
`ν₁, ν₂ : Measure W` and measurable Markov kernel `K : W → Measure X`,
`hellingerDist (ν₁.bind K) (ν₂.bind K) ≤ hellingerDist ν₁ ν₂`. -/
theorem hellingerDist_bind_le
    (ν₁ ν₂ : Measure W) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {K : W → Measure X} (hK : Measurable K) (hK_prob : ∀ w, IsProbabilityMeasure (K w)) :
    hellingerDist (ν₁.bind K) (ν₂.bind K) ≤ hellingerDist ν₁ ν₂ := by
  rw [hellingerDist_def, hellingerDist_def]
  exact Real.sqrt_le_sqrt (hellingerSq_bind_le ν₁ ν₂ hK hK_prob)

end MarkovKernelContraction

end InformationTheory

/-! ### Unnormalized-density Hellinger upper bound and strict-contraction benchmark -/

namespace ProbabilityTheory

section UnnormalizedBound

variable {W : Type*} [MeasurableSpace W]

/-- **Unnormalized-density Hellinger upper bound**: if `p = Z⁻¹ • p_u` and `q = Z_tilde⁻¹ • q_u` are
probability densities with respect to `ψ₀` (`∫ w, p w ∂ψ₀ = 1`, `∫ w, q w ∂ψ₀ = 1`) with `0 < Z`,
`0 < Z_tilde`, `0 ≤ p_u w`, and `0 < q_u w`, then
`densityHellingerSq ψ₀ p q ≤ 2 * ∫ w, (√(p_u w / q_u w) - 1) ^ 2 * q w ∂ψ₀`. -/
theorem densityHellingerSq_le_two_mul_integral_sqrt_ratio_sub_one_sq
    {ψ₀ : Measure W} {p q p_u q_u : W → ℝ} {Z Z_tilde : ℝ}
    (hZ : 0 < Z) (hZt : 0 < Z_tilde)
    (hp_eq : p = Z⁻¹ • p_u) (hq_eq : q = Z_tilde⁻¹ • q_u)
    (hp_u_nn : ∀ w, 0 ≤ p_u w) (hq_u_pos : ∀ w, 0 < q_u w)
    (hp_int_one : ∫ w, p w ∂ψ₀ = 1) (hq_int_one : ∫ w, q w ∂ψ₀ = 1) :
    densityHellingerSq ψ₀ p q ≤ 2 * ∫ w, (√(p_u w / q_u w) - 1) ^ 2 * q w ∂ψ₀ := by
  have hp_int : Integrable p ψ₀ := integrable_of_integral_one hp_int_one
  have hq_int : Integrable q ψ₀ := integrable_of_integral_one hq_int_one
  have hp_val : ∀ w, p w = Z⁻¹ * p_u w := fun w ↦ by simp [hp_eq]
  have hq_val : ∀ w, q w = Z_tilde⁻¹ * q_u w := fun w ↦ by simp [hq_eq]
  have hp_nn : ∀ w, 0 ≤ p w := fun w ↦ by
    rw [hp_val]; exact mul_nonneg (inv_nonneg.mpr hZ.le) (hp_u_nn w)
  have hq_pos : ∀ w, 0 < q w := fun w ↦ by
    rw [hq_val]; exact mul_pos (inv_pos.mpr hZt) (hq_u_pos w)
  set c : ℝ := √(Z / Z_tilde)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos hZ hZt)
  have hc_sq : c ^ 2 = Z / Z_tilde := Real.sq_sqrt (div_nonneg hZ.le hZt.le)
  have hsqrt_pq_int := integrable_sqrt_mul_of_integrable hp_int hq_int (ae_of_all _ hp_nn)
    (ae_of_all _ fun w ↦ (hq_pos w).le)
  -- Step 1: Express `(√(p_u / q_u) - 1)^2 * q` in terms of `c = √(Z / Z_tilde)`, `p`, and `q`.
  have hratio_q : ∀ w, (p_u w / q_u w) * q w = c ^ 2 * p w := fun w ↦ by
    rw [hc_sq, hp_val, hq_val]; field_simp [(hq_u_pos w).ne', hZ.ne', hZt.ne']
  have hsqrt_ratio_q : ∀ w, √(p_u w / q_u w) * q w = c * √(p w * q w) := fun w ↦ by
    have hrel : p_u w / q_u w = (Z / Z_tilde) * (p w / q w) := by
      rw [hp_val, hq_val]; field_simp [(hq_u_pos w).ne', hZ.ne', hZt.ne']
    rw [hrel, Real.sqrt_mul (div_nonneg hZ.le hZt.le), mul_assoc]
    congr 1
    calc √(p w / q w) * q w
        = √((p w / q w) * q w ^ 2) := by
          rw [Real.sqrt_mul (div_nonneg (hp_nn w) (hq_pos w).le), Real.sqrt_sq (hq_pos w).le]
      _ = √(p w * q w) := by congr 1; field_simp [(hq_pos w).ne']
  have hexpand : ∀ w, (√(p_u w / q_u w) - 1) ^ 2 * q w =
      c ^ 2 * p w - 2 * (c * √(p w * q w)) + q w := fun w ↦ by
    have h1 := sq_sqrt_sub_sqrt_eq (div_nonneg (hp_u_nn w) (hq_u_pos w).le) zero_le_one
    rw [Real.sqrt_one, mul_one] at h1
    calc (√(p_u w / q_u w) - 1) ^ 2 * q w
        = (p_u w / q_u w) * q w - 2 * (√(p_u w / q_u w) * q w) + q w := by rw [h1]; ring
      _ = c ^ 2 * p w - 2 * (c * √(p w * q w)) + q w := by rw [hratio_q, hsqrt_ratio_q]
  -- Step 2: Integrate to `c ^ 2 - 2 * c * A + 1` and apply `unnorm_quadratic_bound`.
  set A := ∫ w, √(p w * q w) ∂ψ₀
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hA_le_one : A ≤ 1 := by
    have hle := integral_mono hsqrt_pq_int ((hp_int.add hq_int).div_const 2)
      fun w ↦ sqrt_mul_le_half_add (hp_nn w) (hq_pos w).le
    rw [integral_div, show ∫ a, (p + q) a ∂ψ₀ = ∫ w, p w + q w ∂ψ₀ from rfl,
      integral_add hp_int hq_int, hp_int_one, hq_int_one] at hle
    linarith
  have hrhs_eq : ∫ w, (√(p_u w / q_u w) - 1) ^ 2 * q w ∂ψ₀ = c ^ 2 - 2 * (c * A) + 1 := by
    simp_rw [hexpand]
    have h1 : Integrable (fun w ↦ c ^ 2 * p w) ψ₀ := hp_int.const_mul (c ^ 2)
    have h2 : Integrable (fun w ↦ 2 * (c * √(p w * q w))) ψ₀ :=
      (hsqrt_pq_int.const_mul c).const_mul 2
    have h12 : Integrable (fun w ↦ c ^ 2 * p w - 2 * (c * √(p w * q w))) ψ₀ := h1.sub h2
    rw [integral_add h12 hq_int, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul, hp_int_one, hq_int_one]
    ring
  rw [densityHellingerSq_eq_one_sub_integral_sqrt_mul (ae_of_all _ hp_nn)
    (ae_of_all _ fun w ↦ (hq_pos w).le) hp_int_one hq_int_one, hrhs_eq]
  have hm_eq : c * A / c = A := mul_div_cancel_left₀ A hc_pos.ne'
  have hq_bound := unnorm_quadratic_bound hc_pos (mul_nonneg hc_pos.le hA_nn)
    (mul_le_of_le_one_right hc_pos.le hA_le_one)
  linarith

end UnnormalizedBound

section Benchmark

/-- Concrete non-vacuous benchmark on `Bool` witnessing strict Hellinger contraction under a
symmetric binary Markov transition kernel (both at the density level and at the measure-bind
level). -/
theorem exists_mixtureHellinger_strict_contraction :
    ∃ (ψ₀ μ₀ : Measure Bool) (k : Bool → Bool → ℝ) (p q : Bool → ℝ)
      (ν₁ ν₂ : Measure Bool) (K : Bool → Measure Bool),
      SigmaFinite ψ₀ ∧ SigmaFinite μ₀ ∧
      Measurable k.uncurry ∧ (∀ w x, 0 ≤ k w x) ∧ (∀ w, ∫ x, k w x ∂μ₀ = 1) ∧
      Measurable p ∧ Measurable q ∧ (∀ w, 0 ≤ p w) ∧ (∀ w, 0 ≤ q w) ∧
      (∫ w, p w ∂ψ₀ = 1) ∧ (∫ w, q w ∂ψ₀ = 1) ∧
      IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      Measurable K ∧ (∀ w, IsProbabilityMeasure (K w)) ∧
      let mp : Bool → ℝ := fun x ↦ ∫ w, k w x * p w ∂ψ₀
      let mq : Bool → ℝ := fun x ↦ ∫ w, k w x * q w ∂ψ₀
      0 < densityHellingerSq μ₀ mp mq ∧
      densityHellingerSq μ₀ mp mq < densityHellingerSq ψ₀ p q ∧
      0 < hellingerSq (ν₁.bind K) (ν₂.bind K) ∧
      hellingerSq (ν₁.bind K) (ν₂.bind K) < hellingerSq ν₁ ν₂ := by
  let ψ₀ : Measure Bool := Measure.count
  let μ₀ : Measure Bool := Measure.count
  let k : Bool → Bool → ℝ := fun w x ↦ if w = x then 3 / 4 else 1 / 4
  let p : Bool → ℝ := fun w ↦ if w then 0 else 1
  let q : Bool → ℝ := fun w ↦ if w then 1 else 0
  let ν₁ : Measure Bool := Measure.dirac false
  let ν₂ : Measure Bool := Measure.dirac true
  let K : Bool → Measure Bool := fun w ↦ μ₀.withDensity (fun x ↦ ENNReal.ofReal (k w x))
  have hk_nn : ∀ w x, 0 ≤ k w x := fun w x ↦ by dsimp [k]; split_ifs <;> norm_num
  have hp_nn : ∀ w, 0 ≤ p w := fun w ↦ by dsimp [p]; split_ifs <;> norm_num
  have hq_nn : ∀ w, 0 ≤ q w := fun w ↦ by dsimp [q]; split_ifs <;> norm_num
  have hk_one : ∀ w, ∫ x, k w x ∂μ₀ = 1 := fun w ↦ by
    dsimp [μ₀, k]; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    cases w <;> norm_num
  have hp_one : ∫ w, p w ∂ψ₀ = 1 := by
    dsimp [ψ₀, p]; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; norm_num
  have hq_one : ∫ w, q w ∂ψ₀ = 1 := by
    dsimp [ψ₀, q]; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]; norm_num
  have hK_prob : ∀ w, IsProbabilityMeasure (K w) := fun w ↦ ⟨by
    dsimp [K, μ₀]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ (hk_nn w)),
      hk_one w, ENNReal.ofReal_one]⟩
  have hH_pq : densityHellingerSq ψ₀ p q = 1 := by
    dsimp [ψ₀, p, q]; rw [densityHellingerSq_def, integral_fintype Integrable.of_finite,
      Fintype.sum_bool]; norm_num
  have hmp_val : ∀ x, (∫ w, k w x * p w ∂ψ₀) = if x then 1 / 4 else 3 / 4 := fun x ↦ by
    dsimp [ψ₀, k, p]; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    cases x <;> norm_num
  have hmq_val : ∀ x, (∫ w, k w x * q w ∂ψ₀) = if x then 3 / 4 else 1 / 4 := fun x ↦ by
    dsimp [ψ₀, k, q]; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    cases x <;> norm_num
  have hH_mpmq : densityHellingerSq μ₀ (fun x ↦ ∫ w, k w x * p w ∂ψ₀)
      (fun x ↦ ∫ w, k w x * q w ∂ψ₀) = 1 - √3 / 2 := by
    rw [densityHellingerSq_def]; simp_rw [hmp_val, hmq_val]; dsimp [μ₀]
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, Measure.real, Measure.count_singleton,
      ENNReal.toReal_one, one_smul]
    have h1 : (√(3 / 4) - √(1 / 4)) ^ 2 = 1 - √3 / 2 := by
      rw [sq_sqrt_sub_sqrt_eq (by norm_num) (by norm_num),
        show (3 / 4 : ℝ) * (1 / 4) = 3 * (1 / 4) ^ 2 by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
    have h2 : (√(1 / 4) - √(3 / 4)) ^ 2 = (√(3 / 4) - √(1 / 4)) ^ 2 := by ring
    linarith [h1, h2]
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt_two : √3 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hbind1 : ν₁.bind K = μ₀.withDensity (fun x ↦ ENNReal.ofReal (∫ w, k w x * p w ∂ψ₀)) := by
    dsimp [ν₁, K]; rw [Measure.dirac_bind Measurable.of_discrete]; congr 1; ext x
    rw [hmp_val x]; dsimp [k]; cases x <;> norm_num
  have hbind2 : ν₂.bind K = μ₀.withDensity (fun x ↦ ENNReal.ofReal (∫ w, k w x * q w ∂ψ₀)) := by
    dsimp [ν₂, K]; rw [Measure.dirac_bind Measurable.of_discrete]; congr 1; ext x
    rw [hmq_val x]; dsimp [k]; cases x <;> norm_num
  have hH_bind : hellingerSq (ν₁.bind K) (ν₂.bind K) = 2 * (1 - √3 / 2) := by
    rw [hbind1, hbind2, hellingerSq_withDensity_ofReal_eq_two_mul_densityHellingerSq
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun x ↦ by rw [hmp_val]; split_ifs <;> norm_num)
      (ae_of_all _ fun x ↦ by rw [hmq_val]; split_ifs <;> norm_num), hH_mpmq]
  have hH_dirac : hellingerSq ν₁ ν₂ = 2 := by
    have hp_dirac : ν₁ = ψ₀.withDensity (fun w ↦ ENNReal.ofReal (p w)) := by
      convert dirac_bool_eq_withDensity false using 2
      ext w; dsimp [p]; cases w <;> simp
    have hq_dirac : ν₂ = ψ₀.withDensity (fun w ↦ ENNReal.ofReal (q w)) := by
      convert dirac_bool_eq_withDensity true using 2
    rw [hp_dirac, hq_dirac, hellingerSq_withDensity_ofReal_eq_two_mul_densityHellingerSq
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (ae_of_all _ hp_nn) (ae_of_all _ hq_nn), hH_pq]; norm_num
  refine ⟨ψ₀, μ₀, k, p, q, ν₁, ν₂, K, inferInstance, inferInstance,
    Measurable.of_discrete, hk_nn, hk_one,
    Measurable.of_discrete, Measurable.of_discrete, hp_nn, hq_nn, hp_one, hq_one,
    inferInstance, inferInstance, Measurable.of_discrete, hK_prob, ?_⟩
  dsimp only
  rw [hH_mpmq, hH_pq, hH_bind, hH_dirac]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end Benchmark

end ProbabilityTheory
