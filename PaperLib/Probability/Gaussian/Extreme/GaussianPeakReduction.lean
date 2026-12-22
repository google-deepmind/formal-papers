module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.Gaussian.Extreme.LocalPowerStationary
import PaperLib.Probability.Gaussian.Extreme.VariancePeakLocalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local Variance Peak Normalization and Inner-Region Bounds for Gaussian Processes

Reusable analytic and probabilistic tools for the inner-region analysis of Piterbarg's variance-peak
asymptotics under standard Lean axioms:

1. **Local variance-peak normalization
   (`PaperLib.ProbabilityTheory.local_variance_peak_normalization`)**:
   around an interior unit variance peak $t_0 \in (a, b)$ where $1 - \sqrt{\mathrm{Var}(X_t)} \sim
   B |t - t_0|^\beta$ and $1 - \mathrm{Corr}(X_s, X_t) \sim A |s - t|^\alpha$,
   rescaling time by $\lambda = A^{-1/\alpha}$ produces a normalized process
   $\widetilde{Y}_\tau = \widetilde{X}_\tau / \sigma(\tau)$ with unit variance, two-sided
   $(1 \pm \eta) B' |\tau|^\beta$ decay of $1 - \sigma(\tau)$, and two-sided
   $(1 \pm \eta) |\tau_1 - \tau_2|^\alpha$ correlation increments.
2. **Inner-region Gaussian tail comparisons
   (`PaperLib.ProbabilityTheory.gaussianQ_div_sigma_inner_upper`,
   `PaperLib.ProbabilityTheory.gaussianQ_div_sigma_inner_lower`)**:
   uniform upper and lower bounds for $Q(u / \sigma)$ in terms of $Q(u)$ and
   $\exp(-c (u^{2/\beta} d)^\beta)$.
3. **Inner-region stretched-exponential Riemann sum bounds
   (`PaperLib.ProbabilityTheory.inner_riemann_sum_upper_le`,
   `PaperLib.ProbabilityTheory.inner_riemann_sum_lower_ge`)**:
   left- and right-endpoint Riemann sum bounds matching $\Gamma(1/\beta + 1) / C^{1/\beta}$ and
   $\int_0^M e^{-C x^\beta}\,\mathrm{d}x$.
4. **Affine rescaling of interval suprema
   (`PaperLib.ProbabilityTheory.sSup_image_Icc_affine_shift`)**.

## Main results

* `PaperLib.ProbabilityTheory.local_variance_peak_normalization`
* `PaperLib.ProbabilityTheory.gaussianQ_div_sigma_inner_upper`,
  `PaperLib.ProbabilityTheory.gaussianQ_div_sigma_inner_lower`
* `PaperLib.ProbabilityTheory.inner_riemann_sum_upper_le`,
  `PaperLib.ProbabilityTheory.inner_riemann_sum_lower_ge`
* `PaperLib.ProbabilityTheory.sSup_image_Icc_affine_shift`

## References

* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Translations of Mathematical Monographs, Vol. 148, Amer. Math. Soc., 1996, ISBN 0-8218-0423-5.
* V. I. Piterbarg, *Twenty Lectures About Gaussian Processes*, Atlantic Financial Press, 2015,
  Lecture 10, ISBN 978-1-907213-30-4.
* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.ProbabilityTheory

section LocalVariancePeakNormalization

private lemma std_asymp_local_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {t₀ β B η : ℝ}
    (hβ : 0 < β) (hB : 0 < B) (hη0 : 0 < η)
    (hvar_peak : Var[X t₀; P] = 1)
    (hstd_asymp : Tendsto (fun t : ℝ ↦ (1 - √(Var[X t; P])) / |t - t₀| ^ β) (𝓝[≠] t₀) (𝓝 B)) :
    ∃ δ₁ > 0, (1 + η) * B * δ₁ ^ β ≤ 1 / 2 ∧
      ∀ t : ℝ, |t - t₀| ≤ δ₁ →
        (1 - η) * B * |t - t₀| ^ β ≤ 1 - √(Var[X t; P]) ∧
        1 - √(Var[X t; P]) ≤ (1 + η) * B * |t - t₀| ^ β := by
  have hIoo : Set.Ioo ((1 - η) * B) ((1 + η) * B) ∈ 𝓝 B :=
    Ioo_mem_nhds (by nlinarith) (by nlinarith)
  have hev := eventually_nhdsWithin_iff.mp (hstd_asymp.eventually hIoo)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhds_iff.mp hev
  let δcap : ℝ := ((1 / 2 : ℝ) / ((1 + η) * B)) ^ (1 / β)
  have hδcap_pos : 0 < δcap := Real.rpow_pos_of_pos (by positivity) _
  let δ₁ : ℝ := min (δ₀ / 2) δcap
  have hδ₁_pos : 0 < δ₁ := lt_min (half_pos hδ₀) hδcap_pos
  have hδ₁_lt : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ₁_cap : (1 + η) * B * δ₁ ^ β ≤ 1 / 2 := by
    have hpow : δ₁ ^ β ≤ δcap ^ β := Real.rpow_le_rpow hδ₁_pos.le (min_le_right _ _) hβ.le
    have hcap_pow : δcap ^ β = (1 / 2 : ℝ) / ((1 + η) * B) := by
      dsimp only [δcap]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
    have hmul : (1 + η) * B * δ₁ ^ β ≤ (1 + η) * B * ((1 / 2 : ℝ) / ((1 + η) * B)) :=
      mul_le_mul_of_nonneg_left (hpow.trans_eq hcap_pow) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  refine ⟨δ₁, hδ₁_pos, hδ₁_cap, fun t ht ↦ ?_⟩
  rcases eq_or_ne t t₀ with rfl | hne
  · simp [hvar_peak, Real.zero_rpow hβ.ne']
  · have hmem : t ∈ Metric.ball t₀ δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq]
      exact ht.trans_lt hδ₁_lt
    have hrat := hball hmem hne
    have hpow_pos : 0 < |t - t₀| ^ β := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) β
    have hlo : (1 - η) * B * |t - t₀| ^ β ≤ 1 - √(Var[X t; P]) := by
      have h1 := (lt_div_iff₀ hpow_pos).mp hrat.1
      linarith
    have hhi : 1 - √(Var[X t; P]) ≤ (1 + η) * B * |t - t₀| ^ β := by
      have h2 := (div_lt_iff₀ hpow_pos).mp hrat.2
      linarith
    exact ⟨hlo, hhi⟩

private lemma corr_asymp_local_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {t₀ α A η : ℝ} (hA : 0 < A) (hη0 : 0 < η)
    (hcorr_asymp : Tendsto
      (fun p : ℝ × ℝ ↦
        (1 - cov[X p.1, X p.2; P] / (√(Var[X p.1; P]) * √(Var[X p.2; P]))) / |p.1 - p.2| ^ α)
      ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 A)) :
    ∃ δ₂ > 0, ∀ t₁ t₂ : ℝ, |t₁ - t₀| < δ₂ → |t₂ - t₀| < δ₂ → t₁ ≠ t₂ →
      (1 - η) * A * |t₁ - t₂| ^ α ≤
        1 - cov[X t₁, X t₂; P] / (√(Var[X t₁; P]) * √(Var[X t₂; P])) ∧
      1 - cov[X t₁, X t₂; P] / (√(Var[X t₁; P]) * √(Var[X t₂; P])) ≤
        (1 + η) * A * |t₁ - t₂| ^ α := by
  have hIoo : Set.Ioo ((1 - η) * A) ((1 + η) * A) ∈ 𝓝 A :=
    Ioo_mem_nhds (by nlinarith) (by nlinarith)
  have hev := Filter.eventually_inf_principal.mp (hcorr_asymp.eventually hIoo)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨δ₂, hδ₂, fun t₁ t₂ ht₁ ht₂ hne ↦ ?_⟩
  have hmem : (t₁, t₂) ∈ Metric.ball (t₀, t₀) δ₂ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt ht₁ ht₂
  have hrat := hball hmem hne
  have hpow_pos : 0 < |t₁ - t₂| ^ α := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) α
  exact ⟨((lt_div_iff₀ hpow_pos).mp hrat.1).le, ((div_lt_iff₀ hpow_pos).mp hrat.2).le⟩

/-- Local variance-peak normalization around an interior unit variance peak $t_0 \in (a, b)$:
rescaling time by $\lambda = A^{-1/\alpha}$ yields a locally defined process
$\widetilde{X}_\tau = X(t_0 + \lambda \tau)$ and unit-variance normalized process
$\widetilde{Y}_\tau = \widetilde{X}_\tau / \sigma(\tau)$ with two-sided polynomial bounds for
$1 - \sigma(\tau)$ and $1 - \mathrm{Cov}(\widetilde{Y}_{\tau_1}, \widetilde{Y}_{\tau_2})$. -/
theorem local_variance_peak_normalization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {a t₀ b α β A B G γ η : ℝ}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Set.Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc a b))
    (hat₀ : a < t₀) (ht₀b : t₀ < b)
    (hα0 : 0 < α) (hαβ : α < β) (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hγ : 0 < γ)
    (hvar_peak : Var[X t₀; P] = 1)
    (hstd_asymp : Tendsto (fun t : ℝ ↦ (1 - √(Var[X t; P])) / |t - t₀| ^ β) (𝓝[≠] t₀) (𝓝 B))
    (hcorr_asymp : Tendsto
      (fun p : ℝ × ℝ ↦
        (1 - cov[X p.1, X p.2; P] / (√(Var[X p.1; P]) * √(Var[X p.2; P]))) / |p.1 - p.2| ^ α)
      ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 A))
    (hinc_holder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      Var[X t - X s; P] ≤ G * |t - s| ^ γ)
    (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    let lam : ℝ := A ^ (-(1 / α))
    let B' : ℝ := B * lam ^ β
    let Xtilde : ℝ → Ω → ℝ := fun τ ω ↦ X (t₀ + lam * τ) ω
    let sigma : ℝ → ℝ := fun τ ↦ √(Var[Xtilde τ; P])
    let Ytilde : ℝ → Ω → ℝ := fun τ ω ↦ (sigma τ)⁻¹ * Xtilde τ ω
    ∃ δ' > 0,
      a < t₀ - lam * (2 * δ') ∧ t₀ + lam * (2 * δ') < b ∧
      IsGaussianProcess Xtilde P ∧
      (∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∫ ω, Xtilde τ ω ∂P = 0) ∧
      (∀ᵐ ω ∂P, ContinuousOn (Xtilde · ω) (Set.Icc (-(2 * δ')) (2 * δ'))) ∧
      IsGaussianProcess Ytilde P ∧
      (∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∫ ω, Ytilde τ ω ∂P = 0) ∧
      (∀ᵐ ω ∂P, ContinuousOn (Ytilde · ω) (Set.Icc (-(2 * δ')) (2 * δ'))) ∧
      (∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), Var[Ytilde τ; P] = 1) ∧
      (∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), 1 / 2 ≤ sigma τ ∧ sigma τ ≤ 1) ∧
      (∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∀ ω, Xtilde τ ω = sigma τ * Ytilde τ ω) ∧
      (∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'),
        (1 - η) * B' * |τ| ^ β ≤ 1 - sigma τ ∧ 1 - sigma τ ≤ (1 + η) * B' * |τ| ^ β) ∧
      (∀ τ₁ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∀ τ₂ ∈ Set.Icc (-(2 * δ')) (2 * δ'),
        (1 - η) * |τ₁ - τ₂| ^ α ≤ 1 - cov[Ytilde τ₁, Ytilde τ₂; P] ∧
        1 - cov[Ytilde τ₁, Ytilde τ₂; P] ≤ (1 + η) * |τ₁ - τ₂| ^ α) := by
  have hβ : 0 < β := hα0.trans hαβ
  obtain ⟨δ₁, hδ₁_pos, hδ₁_cap, hstd_bound⟩ :=
    std_asymp_local_bounds hβ hB hη0 hvar_peak hstd_asymp
  obtain ⟨δ₂, hδ₂_pos, hcorr_bound⟩ := corr_asymp_local_bounds hA hη0 hcorr_asymp
  let lam : ℝ := A ^ (-(1 / α))
  let B' : ℝ := B * lam ^ β
  let Xtilde : ℝ → Ω → ℝ := fun τ ω ↦ X (t₀ + lam * τ) ω
  let sigma : ℝ → ℝ := fun τ ↦ √(Var[Xtilde τ; P])
  let Ytilde : ℝ → Ω → ℝ := fun τ ω ↦ (sigma τ)⁻¹ * Xtilde τ ω
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hA _
  have hlam_pow_α : A * lam ^ α = 1 := by
    dsimp only [lam]
    rw [← Real.rpow_mul hA.le, show -(1 / α) * α = (-1 : ℝ) by field_simp [hα0.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ hA.ne']
  let δ : ℝ := min (min ((t₀ - a) / 2) ((b - t₀) / 2)) (min δ₁ (δ₂ / 2))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos (sub_pos.mpr hat₀)) (half_pos (sub_pos.mpr ht₀b)))
      (lt_min hδ₁_pos (half_pos hδ₂_pos))
  let δ' : ℝ := δ / (2 * lam)
  have hδ'_pos : 0 < δ' := div_pos hδ_pos (mul_pos two_pos hlam_pos)
  have hlam2δ' : lam * (2 * δ') = δ := by dsimp only [δ']; field_simp [hlam_pos.ne']
  have ha_lt : a < t₀ - lam * (2 * δ') := by
    rw [hlam2δ']
    have h1 : δ ≤ (t₀ - a) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hb_lt : t₀ + lam * (2 * δ') < b := by
    rw [hlam2δ']
    have h2 : δ ≤ (b - t₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ_le1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_lt2 : δ < δ₂ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂_pos)
  have hmap_abs : ∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), |t₀ + lam * τ - t₀| ≤ δ := fun τ hτ ↦ by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hlam_pos, ← hlam2δ']
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hτ.1, hτ.2⟩) hlam_pos.le
  have hmap_mem : ∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), t₀ + lam * τ ∈ Set.Icc a b := fun τ hτ ↦ by
    have habs := abs_le.mp (hmap_abs τ hτ)
    exact ⟨by linarith, by linarith⟩
  have hXtilde_gp : IsGaussianProcess Xtilde P := hgp.comp_right (fun τ ↦ t₀ + lam * τ)
  have hYtilde_gp : IsGaussianProcess Ytilde P := by
    simpa only [Ytilde, smul_eq_mul] using hXtilde_gp.smul (fun τ ↦ (sigma τ)⁻¹)
  have hXtilde_mean : ∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∫ ω, Xtilde τ ω ∂P = 0 :=
    fun τ hτ ↦ hmean (t₀ + lam * τ) (hmap_mem τ hτ)
  have hYtilde_mean : ∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∫ ω, Ytilde τ ω ∂P = 0 :=
    fun τ hτ ↦ by
      dsimp only [Ytilde]
      rw [integral_const_mul, hXtilde_mean τ hτ, mul_zero]
  have haff_cont : Continuous (fun τ : ℝ ↦ t₀ + lam * τ) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hXtilde_cont : ∀ᵐ ω ∂P, ContinuousOn (Xtilde · ω) (Set.Icc (-(2 * δ')) (2 * δ')) :=
    hcont.mono fun ω hω ↦ hω.comp haff_cont.continuousOn fun τ hτ ↦ hmap_mem τ hτ
  have hsigma_decay : ∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'),
      (1 - η) * B' * |τ| ^ β ≤ 1 - sigma τ ∧ 1 - sigma τ ≤ (1 + η) * B' * |τ| ^ β :=
    fun τ hτ ↦ by
      have hbd := hstd_bound (t₀ + lam * τ) ((hmap_abs τ hτ).trans hδ_le1)
      have hpow_eq : B' * |τ| ^ β = B * |t₀ + lam * τ - t₀| ^ β := by
        dsimp only [B']
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hlam_pos,
          Real.mul_rpow hlam_pos.le (abs_nonneg τ), mul_assoc]
      simpa only [sigma, Xtilde, mul_assoc, hpow_eq] using hbd
  have hsigma_band : ∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), 1 / 2 ≤ sigma τ ∧ sigma τ ≤ 1 :=
    fun τ hτ ↦ by
      obtain ⟨hlo, hhi⟩ := hsigma_decay τ hτ
      have hτ_abs : |τ| ≤ 2 * δ' := abs_le.mpr ⟨hτ.1, hτ.2⟩
      have hpow_le : |t₀ + lam * τ - t₀| ^ β ≤ δ₁ ^ β :=
        Real.rpow_le_rpow (abs_nonneg _) ((hmap_abs τ hτ).trans hδ_le1) hβ.le
      have hB'_pow : B' * |τ| ^ β = B * |t₀ + lam * τ - t₀| ^ β := by
        dsimp only [B']
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hlam_pos,
          Real.mul_rpow hlam_pos.le (abs_nonneg τ), mul_assoc]
      have hup_half : (1 + η) * B' * |τ| ^ β ≤ 1 / 2 := by
        rw [mul_assoc, hB'_pow, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hδ₁_cap
      have hlo_nn : 0 ≤ (1 - η) * B' * |τ| ^ β := by
        have hB'_nn : 0 ≤ B' := mul_nonneg hB.le (Real.rpow_nonneg hlam_pos.le _)
        exact mul_nonneg (mul_nonneg (by linarith) hB'_nn) (Real.rpow_nonneg (abs_nonneg _) _)
      exact ⟨by linarith, by linarith⟩
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hvar_cont : ContinuousOn (fun t : ℝ ↦ Var[X t; P]) (Set.Icc a b) :=
    continuousOn_variance_of_holder_inc (fun t _ ↦ (hgp.hasGaussianLaw_eval t).memLp_two)
      hG.le hγ hinc_holder
  have hsigma_cont : ContinuousOn sigma (Set.Icc (-(2 * δ')) (2 * δ')) :=
    (hvar_cont.comp haff_cont.continuousOn fun τ hτ ↦ hmap_mem τ hτ).sqrt
  have hYtilde_cont : ∀ᵐ ω ∂P, ContinuousOn (Ytilde · ω) (Set.Icc (-(2 * δ')) (2 * δ')) :=
    hXtilde_cont.mono fun ω hω ↦
      (hsigma_cont.inv₀ fun τ hτ ↦ by linarith [(hsigma_band τ hτ).1]).mul hω
  have hYtilde_var : ∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), Var[Ytilde τ; P] = 1 := fun τ hτ ↦ by
    have hσ_pos : 0 < sigma τ := by linarith [(hsigma_band τ hτ).1]
    change Var[fun ω ↦ (sigma τ)⁻¹ * Xtilde τ ω; P] = 1
    rw [variance_const_mul]
    have hsq : sigma τ ^ 2 = Var[Xtilde τ; P] := Real.sq_sqrt (variance_nonneg _ _)
    rw [← hsq]
    field_simp [hσ_pos.ne']
  have hX_eq_sigmaY : ∀ τ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∀ ω,
      Xtilde τ ω = sigma τ * Ytilde τ ω := fun τ hτ ω ↦ by
    have hσ_ne : sigma τ ≠ 0 := by linarith [(hsigma_band τ hτ).1]
    dsimp only [Ytilde]
    rw [← mul_assoc, mul_inv_cancel₀ hσ_ne, one_mul]
  have hYtilde_cov : ∀ τ₁ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∀ τ₂ ∈ Set.Icc (-(2 * δ')) (2 * δ'),
      (1 - η) * |τ₁ - τ₂| ^ α ≤ 1 - cov[Ytilde τ₁, Ytilde τ₂; P] ∧
      1 - cov[Ytilde τ₁, Ytilde τ₂; P] ≤ (1 + η) * |τ₁ - τ₂| ^ α := by
    intro τ₁ hτ₁ τ₂ hτ₂
    rcases eq_or_ne τ₁ τ₂ with rfl | hne
    · have hself : cov[Ytilde τ₁, Ytilde τ₁; P] = Var[Ytilde τ₁; P] :=
        covariance_self (hYtilde_gp.aemeasurable τ₁)
      rw [hself, hYtilde_var τ₁ hτ₁, sub_self, abs_zero, Real.zero_rpow hα0.ne']
      simp
    · have ht_ne : t₀ + lam * τ₁ ≠ t₀ + lam * τ₂ := fun h ↦
        hne (mul_left_cancel₀ hlam_pos.ne' (add_left_cancel h))
      have hcb := hcorr_bound (t₀ + lam * τ₁) (t₀ + lam * τ₂)
        ((hmap_abs τ₁ hτ₁).trans_lt hδ_lt2) ((hmap_abs τ₂ hτ₂).trans_lt hδ_lt2) ht_ne
      have hcov_eq : cov[Ytilde τ₁, Ytilde τ₂; P] =
          cov[X (t₀ + lam * τ₁), X (t₀ + lam * τ₂); P] /
            (√(Var[X (t₀ + lam * τ₁); P]) * √(Var[X (t₀ + lam * τ₂); P])) := by
        change cov[fun ω ↦ (sigma τ₁)⁻¹ * X (t₀ + lam * τ₁) ω,
          fun ω ↦ (sigma τ₂)⁻¹ * X (t₀ + lam * τ₂) ω; P] = _
        rw [covariance_const_mul_left, covariance_const_mul_right]
        dsimp only [sigma, Xtilde]
        ring
      have hpow_eq : A * |(t₀ + lam * τ₁) - (t₀ + lam * τ₂)| ^ α = |τ₁ - τ₂| ^ α := by
        rw [show (t₀ + lam * τ₁) - (t₀ + lam * τ₂) = lam * (τ₁ - τ₂) by ring,
          abs_mul, abs_of_pos hlam_pos, Real.mul_rpow hlam_pos.le (abs_nonneg _),
          ← mul_assoc, hlam_pow_α, one_mul]
      rw [hcov_eq]
      simpa only [mul_assoc, hpow_eq] using hcb
  exact ⟨δ', hδ'_pos, ha_lt, hb_lt, hXtilde_gp, hXtilde_mean, hXtilde_cont, hYtilde_gp,
    hYtilde_mean, hYtilde_cont, hYtilde_var, hsigma_band, hX_eq_sigmaY, hsigma_decay, hYtilde_cov⟩

end LocalVariancePeakNormalization

section GaussianQInnerBounds

private lemma rpow_two_div_mul_rpow {u d β : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ d) (hβ : 0 < β) :
    (u ^ (2 / β) * d) ^ β = u ^ 2 * d ^ β := by
  rw [Real.mul_rpow (Real.rpow_nonneg hu _) hd, ← Real.rpow_mul hu,
    show (2 / β) * β = (2 : ℝ) by field_simp [hβ.ne'], Real.rpow_two]

/-- Inner-region upper bound for $Q(u / \sigma)$ around a variance peak: if $u \ge 1$,
$1 - \eta \le \sigma \le 1$, and $1 - \sigma \ge B_{\mathrm{lo}} d^\beta$, then
$Q(u / \sigma) \le (1 + u^{-2}) \exp(-(1 - \eta / 2) B_{\mathrm{lo}} (u^{2/\beta} d)^\beta)$
times $Q(u)$. -/
theorem gaussianQ_div_sigma_inner_upper {u σ B_lo d β η : ℝ}
    (hu : 1 ≤ u) (hσ_lo : 1 - η ≤ σ) (hσ_hi : σ ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (hβ : 0 < β) (hd : 0 ≤ d) (hdecay : B_lo * d ^ β ≤ 1 - σ) :
    gaussianQ (u / σ) ≤
      (1 + u⁻¹ ^ 2) * Real.exp (-((1 - η / 2) * B_lo) * (u ^ (2 / β) * d) ^ β) * gaussianQ u := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hσ_pos : 0 < σ := by linarith
  have huv : u ≤ u / σ := (le_div_iff₀ hσ_pos).mpr (by nlinarith)
  have hle := gaussianQ_div_gaussianQ_le_of_le hu huv
  have hpref : (u / (u / σ)) * (1 + u⁻¹ ^ 2) ≤ 1 + u⁻¹ ^ 2 := by
    rw [show u / (u / σ) = σ by field_simp [hu_pos.ne', hσ_pos.ne']]
    have hnn : 0 ≤ 1 + u⁻¹ ^ 2 := by positivity
    nlinarith
  have hratio_lb : 1 - η / 2 ≤ (1 + σ) / (2 * σ ^ 2) := by
    have h1 : (1 + σ) / 2 ≤ (1 + σ) / (2 * σ ^ 2) := by
      refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
      nlinarith
    linarith
  have hexp_arg : -((u / σ) ^ 2 - u ^ 2) / 2 ≤
      -((1 - η / 2) * B_lo) * (u ^ (2 / β) * d) ^ β := by
    rw [rpow_two_div_mul_rpow hu_pos.le hd hβ]
    have hid : ((u / σ) ^ 2 - u ^ 2) / 2 = u ^ 2 * (1 - σ) * ((1 + σ) / (2 * σ ^ 2)) := by
      field_simp [hσ_pos.ne']; ring
    have h1 : (1 - η / 2) * (B_lo * (u ^ 2 * d ^ β)) ≤ (1 - η / 2) * (u ^ 2 * (1 - σ)) := by
      have hB : B_lo * (u ^ 2 * d ^ β) = u ^ 2 * (B_lo * d ^ β) := by ring
      rw [hB]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdecay (sq_nonneg u))
        (by linarith)
    have h2 : (1 - η / 2) * (u ^ 2 * (1 - σ)) ≤
        (u ^ 2 * (1 - σ)) * ((1 + σ) / (2 * σ ^ 2)) := by
      rw [mul_comm (1 - η / 2)]
      exact mul_le_mul_of_nonneg_left hratio_lb (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hσ_hi))
    linarith
  have hdiv_le : gaussianQ (u / σ) / gaussianQ u ≤
      (1 + u⁻¹ ^ 2) * Real.exp (-((1 - η / 2) * B_lo) * (u ^ (2 / β) * d) ^ β) :=
    hle.trans (mul_le_mul hpref (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity))
  exact (div_le_iff₀ (gaussianQ_pos u)).mp hdiv_le

/-- Inner-region lower bound for $Q(u / \sigma)$ around a variance peak: if $u \ge 1$,
$1 - \eta \le \sigma \le 1$, and $1 - \sigma \le B_{\mathrm{hi}} d^\beta$, then
$(1 - \eta)(1 + u^{-2})^{-1} \exp(-B_{\mathrm{hi}}(1 - \eta)^{-2} (u^{2/\beta} d)^\beta) Q(u)
\le Q(u / \sigma)$. -/
theorem gaussianQ_div_sigma_inner_lower {u σ B_hi d β η : ℝ}
    (hu : 1 ≤ u) (hσ_lo : 1 - η ≤ σ) (hσ_hi : σ ≤ 1) (hη1 : η ≤ 1 / 2)
    (hβ : 0 < β) (hd : 0 ≤ d) (hdecay : 1 - σ ≤ B_hi * d ^ β) :
    (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ *
        Real.exp (-(B_hi / (1 - η) ^ 2) * (u ^ (2 / β) * d) ^ β) * gaussianQ u ≤
      gaussianQ (u / σ) := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have h1η_pos : 0 < 1 - η := by linarith
  have hσ_pos : 0 < σ := lt_of_lt_of_le h1η_pos hσ_lo
  have huv : u ≤ u / σ := (le_div_iff₀ hσ_pos).mpr (by nlinarith)
  have hge := gaussianQ_div_gaussianQ_ge_of_le hu huv
  have hrat_ge : 1 - η ≤ u / (u / σ) := by
    rw [show u / (u / σ) = σ by field_simp [hu_pos.ne', hσ_pos.ne']]; exact hσ_lo
  have hinv_ge : (1 + u⁻¹ ^ 2)⁻¹ ≤ (1 + (u / σ)⁻¹ ^ 2)⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    have hv_inv : (u / σ)⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos huv
    have hv_sq : (u / σ)⁻¹ ^ 2 ≤ u⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (div_pos hu_pos hσ_pos).le) hv_inv 2
    linarith
  have hpref_ge : (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ ≤ (u / (u / σ)) * (1 + (u / σ)⁻¹ ^ 2)⁻¹ :=
    mul_le_mul hrat_ge hinv_ge (by positivity) (div_nonneg hu_pos.le (div_pos hu_pos hσ_pos).le)
  have hratio_ub : (1 + σ) / (2 * σ ^ 2) ≤ 1 / (1 - η) ^ 2 := by
    have h1 : (1 + σ) / (2 * σ ^ 2) ≤ 2 / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 / (2 * σ ^ 2) = 1 / σ ^ 2 := by ring
    have h3 : 1 / σ ^ 2 ≤ 1 / (1 - η) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos h1η_pos)
        (pow_le_pow_left₀ h1η_pos.le hσ_lo 2)
    linarith
  have hexp_arg : -(B_hi / (1 - η) ^ 2) * (u ^ (2 / β) * d) ^ β ≤
      -((u / σ) ^ 2 - u ^ 2) / 2 := by
    rw [rpow_two_div_mul_rpow hu_pos.le hd hβ]
    have hid : ((u / σ) ^ 2 - u ^ 2) / 2 = u ^ 2 * (1 - σ) * ((1 + σ) / (2 * σ ^ 2)) := by
      field_simp [hσ_pos.ne']; ring
    have hid2 : u ^ 2 * (B_hi * d ^ β) * (1 / (1 - η) ^ 2) =
        (B_hi / (1 - η) ^ 2) * (u ^ 2 * d ^ β) := by ring
    have h1 : u ^ 2 * (1 - σ) * ((1 + σ) / (2 * σ ^ 2)) ≤ u ^ 2 * (1 - σ) * (1 / (1 - η) ^ 2) :=
      mul_le_mul_of_nonneg_left hratio_ub (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hσ_hi))
    have h2 : u ^ 2 * (1 - σ) * (1 / (1 - η) ^ 2) ≤
        u ^ 2 * (B_hi * d ^ β) * (1 / (1 - η) ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdecay (sq_nonneg u)) (by positivity)
    linarith
  have hdiv_ge : (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ *
      Real.exp (-(B_hi / (1 - η) ^ 2) * (u ^ (2 / β) * d) ^ β) ≤
      gaussianQ (u / σ) / gaussianQ u :=
    (mul_le_mul hpref_ge (Real.exp_le_exp.mpr hexp_arg)
      (Real.exp_pos _).le (by positivity)).trans hge
  exact (le_div_iff₀ (gaussianQ_pos u)).mp hdiv_ge

end GaussianQInnerBounds

section InnerRiemannSums

private lemma antitoneOn_exp_neg_mul_rpow {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-C * x ^ β)) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [Real.exp_le_exp]
  have hrpow : x ^ β ≤ y ^ β := Real.rpow_le_rpow hx hxy hβ.le
  nlinarith

/-- Left-endpoint Riemann sum upper bound for $x \mapsto \exp(-C x^\beta)$:
$\sum_{k=0}^{K-1} h \exp(-C (k h)^\beta) \le \Gamma(1/\beta + 1) / C^{1/\beta} + h$. -/
theorem inner_riemann_sum_upper_le {C β h : ℝ} (hC : 0 < C) (hβ : 0 < β) (hh : 0 < h) (K : ℕ) :
    ∑ k ∈ Finset.range K, h * Real.exp (-C * ((k : ℝ) * h) ^ β) ≤
      Real.Gamma (1 / β + 1) / C ^ (1 / β) + h := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (-C * x ^ β)
  have hf_anti := antitoneOn_exp_neg_mul_rpow hC hβ
  have hf0 : ∀ x ≥ 0, 0 ≤ f x := fun x _ ↦ (Real.exp_pos _).le
  have hriem := (antitone_riemann_sum_sub_integral_le hf_anti hf0 hh K).2.1
  have hzero : h * Real.exp (-C * (0 : ℝ) ^ β) = h := by simp [Real.zero_rpow hβ.ne']
  rw [hzero] at hriem
  have hint_le : ∫ x in Set.Icc (0 : ℝ) ((K : ℝ) * h), f x ≤ ∫ x in Set.Ioi (0 : ℝ), f x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_mono_set (integrableOn_exp_neg_mul_rpow_Ioi_of_pos hC hβ) ?_ ?_
    · exact ae_of_all _ fun x ↦ (Real.exp_pos _).le
    · exact Eventually.of_forall fun _ hx ↦ hx.1
  have hgamma := integral_Ioi_exp_neg_mul_rpow hC hβ
  change (∑ k ∈ Finset.range K, h * f ((k : ℝ) * h)) ≤ _
  change (∑ k ∈ Finset.range K, h * f ((k : ℝ) * h)) - ∫ x in Set.Icc (0 : ℝ) ((K : ℝ) * h), f x ≤ h
    at hriem
  change ∫ x in Set.Ioi (0 : ℝ), f x = Real.Gamma (1 / β + 1) / C ^ (1 / β) at hgamma
  linarith

/-- Right-endpoint Riemann sum lower bound for $x \mapsto \exp(-C x^\beta)$ over $[0, M]$ with
step $h > 0$ and $K = \lfloor M / h \rfloor$:
$\int_{[0, M]} \exp(-C x^\beta)\,\mathrm{d}x - 2 h \le
\sum_{k=0}^{K-1} h \exp(-C ((k + 1) h)^\beta)$. -/
theorem inner_riemann_sum_lower_ge {C β M h : ℝ} (hC : 0 < C) (hβ : 0 < β) (hM : 0 < M)
    (hh : 0 < h) :
    let K : ℕ := Nat.floor (M / h)
    (∫ x in Set.Icc (0 : ℝ) M, Real.exp (-C * x ^ β)) - 2 * h ≤
      ∑ k ∈ Finset.range K, h * Real.exp (-C * (((k : ℝ) + 1) * h) ^ β) := by
  dsimp only
  set K : ℕ := Nat.floor (M / h)
  let f : ℝ → ℝ := fun x ↦ Real.exp (-C * x ^ β)
  have hf_anti := antitoneOn_exp_neg_mul_rpow hC hβ
  have hf0 : ∀ x ≥ 0, 0 ≤ f x := fun x _ ↦ (Real.exp_pos _).le
  have hriem := (antitone_riemann_sum_sub_integral_le hf_anti hf0 hh K).2.2.2
  have hzero : h * Real.exp (-C * (0 : ℝ) ^ β) = h := by simp [Real.zero_rpow hβ.ne']
  rw [hzero] at hriem
  have hKh_nn : 0 ≤ (K : ℝ) * h := mul_nonneg (Nat.cast_nonneg K) hh.le
  have hKh_le : (K : ℝ) * h ≤ M := (le_div_iff₀ hh).mp (Nat.floor_le (div_pos hM hh).le)
  have hM_lt : M < ((K : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (M / h))
  have hf_int_Ioc : IntegrableOn f (Set.Ioc 0 M) :=
    (integrableOn_exp_neg_mul_rpow_Ioi_of_pos hC hβ).mono_set Set.Ioc_subset_Ioi_self
  have hsplit : (∫ x in Set.Icc (0 : ℝ) M, f x) - ∫ x in Set.Icc (0 : ℝ) ((K : ℝ) * h), f x =
      ∫ x in Set.Ioc ((K : ℝ) * h) M, f x := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← Set.Ioc_union_Ioc_eq_Ioc hKh_nn hKh_le,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf_int_Ioc.mono_set (Set.Ioc_subset_Ioc_right hKh_le))
        (hf_int_Ioc.mono_set (Set.Ioc_subset_Ioc_left hKh_nn))]
    ring
  have htail_le : ∫ x in Set.Ioc ((K : ℝ) * h) M, f x ≤ h := by
    have hle_const : ∫ x in Set.Ioc ((K : ℝ) * h) M, f x ≤
        ∫ _ in Set.Ioc ((K : ℝ) * h) M, (1 : ℝ) := by
      refine setIntegral_mono_on (hf_int_Ioc.mono_set (Set.Ioc_subset_Ioc_left hKh_nn))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦ ?_
      have hx_nn : 0 ≤ x := le_trans hKh_nn hx.1.le
      have hpow_nn : 0 ≤ x ^ β := Real.rpow_nonneg hx_nn β
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hC.le) hpow_nn)
    have hconst_val : ∫ _ in Set.Ioc ((K : ℝ) * h) M, (1 : ℝ) = M - (K : ℝ) * h := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hKh_le]
    linarith [hle_const, hconst_val]
  change (∫ x in Set.Icc (0 : ℝ) M, f x) - 2 * h ≤ ∑ k ∈ Finset.range K, h * f (((k : ℝ) + 1) * h)
  change (∫ x in Set.Icc (0 : ℝ) ((K : ℝ) * h), f x) -
    ∑ k ∈ Finset.range K, h * f (((k : ℝ) + 1) * h) ≤ h at hriem
  linarith

end InnerRiemannSums

section AffineShiftSup

/-- Invariance of the interval supremum under positive affine time rescaling:
$\sup_{t \in [t_0 - \lambda r, t_0 + \lambda r]} f(t) =
\sup_{\tau \in [-r, r]} f(t_0 + \lambda \tau)$ for $\lambda > 0$. -/
theorem sSup_image_Icc_affine_shift (f : ℝ → ℝ) (t₀ lam r : ℝ) (hlam : 0 < lam) :
    sSup (f '' Set.Icc (t₀ - lam * r) (t₀ + lam * r)) =
      sSup ((fun τ : ℝ ↦ f (t₀ + lam * τ)) '' Set.Icc (-r) r) := by
  congr 1
  ext y
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨(t - t₀) / lam, ⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hlam]; linarith
    · rw [div_le_iff₀ hlam]; linarith
    · dsimp only; rw [mul_div_cancel₀ _ hlam.ne']; ring_nf
  · rintro ⟨τ, ⟨hτ1, hτ2⟩, rfl⟩
    refine ⟨t₀ + lam * τ, ⟨?_, ?_⟩, rfl⟩
    · nlinarith
    · nlinarith

end AffineShiftSup

end PaperLib.ProbabilityTheory

end
