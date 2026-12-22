module

public import PaperLib.Probability.Gaussian.Extreme.PickandsConstant

import PaperLib.MeasureTheory.Measure.InclusionExclusion
import PaperLib.Probability.ExtremeValue.PickandsConstant
import PaperLib.Probability.ExtremeValue.PickandsDoubleSum
import PaperLib.Probability.Gaussian.Extreme.GaussianPeakReduction
import PaperLib.Probability.Gaussian.Extreme.LocalComparisonBounds
import PaperLib.Probability.Gaussian.Extreme.LocalPowerStationary
import PaperLib.Probability.Gaussian.Extreme.PiterbargPeakUpper
import PaperLib.Probability.Gaussian.Extreme.VariancePeakLocalization
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Pickands Positivity and Piterbarg's Variance-Peak Tail Asymptotic

This module proves the two classical Gaussian extreme-value theorems of Pickands (1969) and
Piterbarg (1996, 2015) on canonical `Mathlib` and `PaperLib` Gaussian process carriers under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Existence and strict positivity of Pickands' constant (`pickands_tendsto_and_pos`)**: for every
   index $0 < \alpha \le 2$, $\mathcal{H}_\alpha(S) / S \to \mathcal{H}_\alpha$ as $S \to \infty$
   and $\mathcal{H}_\alpha > 0$ (Pickands, *Trans. Amer. Math. Soc.* 145, 1969, Lemma 2.5;
   Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*, Translations of
   Mathematical Monographs, Vol. 148, Amer. Math. Soc., 1996, Lemma B.1 and Theorem D.2).
2. **Piterbarg's non-stationary Gaussian tail asymptotic at an interior variance peak
   (`piterbarg_sup_tail_of_unique_variance_peak`)**: for a centered almost-surely continuous
   Gaussian process $(X_t)_{t \in [a, b]}$ attaining a strict unit variance peak at an interior
   point $t_0 \in (a, b)$ with local standard-deviation drop $1 - \sigma(t) \sim B |t - t_0|^\beta$,
   local correlation drop $1 - r(s, t) \sim A |s - t|^\alpha$, global Hölder increment variance on
   $[a, b]$, and Pickands regime $0 < \alpha \le 2$, $\alpha < \beta$,
   $$\mathbb{P}\!\left(\sup_{t \in [a, b]} X_t > u\right) \sim
     \mathcal{H}_\alpha \cdot 2\,\Gamma\!\left(\frac{1}{\beta} + 1\right)
     \frac{A^{1/\alpha}}{B^{1/\beta}}\,u^{\frac{2}{\alpha} - \frac{2}{\beta}}\,Q(u)
     \quad (u \to \infty)$$
   (Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*, Translations of
   Mathematical Monographs, Vol. 148, Amer. Math. Soc., 1996, Theorem D.3, pp. 87–88).

Unmarked base-case evaluations ($\mathcal{H}_2(S) = 1 + S / \sqrt{\pi}$ and $\mathcal{H}_2 = 1 /
\sqrt{\pi} > 0$) and drift-sharpness witnesses are proved in
`PaperLib.Probability.Gaussian.Extreme.PickandsConstant`; supporting variance-peak reduction,
comparison, and upper-bound lemmas reside in `GaussianPeakReduction`, `LocalComparisonBounds`,
and `PiterbargPeakUpper`.

## Main results

* `ProbabilityTheory.pickands_tendsto_and_pos`, `ProbabilityTheory.tendsto_pickandsHorizon_div`,
  `ProbabilityTheory.pickandsConst_pos`.
* `ProbabilityTheory.piterbarg_sup_tail_of_unique_variance_peak`.

## References

* J. Pickands III, *Upcrossing probabilities for stationary Gaussian processes*, Trans. Amer.
  Math. Soc. **145** (1969), 51–73, Lemma 2.5, doi:10.1090/S0002-9947-1969-0250367-X.
* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Translations of Mathematical Monographs, Vol. 148, Amer. Math. Soc., 1996, Lemma B.1,
  Theorem D.2, and Theorem D.3, pp. 87–88, ISBN 0-8218-0423-5.
* V. I. Piterbarg, *Twenty Lectures About Gaussian Processes*, Atlantic Financial Press, 2015,
  Lecture 10, Theorem 10.1, ISBN 978-1-907213-30-4.
* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-- **Existence and strict positivity of Pickands' constant** (J. Pickands III, *Trans. Amer. Math.
Soc.* 145 (1969), 51–73, Lemma 2.5; V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian
Processes and Fields*, Translations of Mathematical Monographs, Vol. 148, Amer. Math. Soc. (1996),
Lemma B.1 and Theorem D.2): for every index `0 < α ≤ 2`, `pickandsHorizon α S / S` converges as
`S → ∞` to `pickandsConst α`, and `0 < pickandsConst α`. -/
theorem pickands_tendsto_and_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    Tendsto (fun S : ℝ ↦ pickandsHorizon α S / S) atTop (𝓝 (pickandsConst α)) ∧
      0 < pickandsConst α := by
  refine ⟨(tendsto_pickandsConstWindow_div hα0 hα2).congr' ?_, zero_lt_pickandsConst hα0 hα2⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with S hS
  rw [pickandsConstWindow_eq_pickandsHorizon hα0 hα2 hS]

/-- Convergence `pickandsHorizon α S / S → pickandsConst α` as `S → ∞` for `0 < α ≤ 2`. -/
theorem tendsto_pickandsHorizon_div {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    Tendsto (fun S : ℝ ↦ pickandsHorizon α S / S) atTop (𝓝 (pickandsConst α)) :=
  (pickands_tendsto_and_pos hα0 hα2).1

/-- Strict positivity `0 < pickandsConst α` for `0 < α ≤ 2`. -/
theorem pickandsConst_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    0 < pickandsConst α :=
  (pickands_tendsto_and_pos hα0 hα2).2

section VariancePeakLower

private lemma piterbarg_peak_lower_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {a t₀ b α β A B G γ ε : ℝ}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Set.Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc a b))
    (hat₀ : a < t₀) (ht₀b : t₀ < b)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαβ : α < β)
    (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hγ : 0 < γ)
    (hvar_peak : Var[X t₀; P] = 1)
    (hstd_asymp : Tendsto (fun t : ℝ ↦ (1 - √(Var[X t; P])) / |t - t₀| ^ β) (𝓝[≠] t₀) (𝓝 B))
    (hcorr_asymp : Tendsto
      (fun p : ℝ × ℝ ↦
        (1 - cov[X p.1, X p.2; P] / (√(Var[X p.1; P]) * √(Var[X p.2; P]))) / |p.1 - p.2| ^ α)
      ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 A))
    (hinc_holder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      Var[X t - X s; P] ≤ G * |t - s| ^ γ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let L_target : ℝ :=
      pickandsConst α * (2 * Real.Gamma (1 / β + 1)) * (A ^ (1 / α) / B ^ (1 / β))
    ∀ᶠ u : ℝ in atTop,
      (1 - ε) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u ≤
        P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} := by
  intro L_target
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hβ0 : 0 < β := hα0.trans hαβ
  have hpick_pos : 0 < pickandsConst α := pickandsConst_pos hα0 hα2
  have hgam_pos : 0 < Real.Gamma (1 / β + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hL_pos : 0 < L_target := by dsimp [L_target]; positivity
  let lam : ℝ := A ^ (-(1 / α))
  let B' : ℝ := B * lam ^ β
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hA _
  have hB'_pos : 0 < B' := mul_pos hB (Real.rpow_pos_of_pos hlam_pos _)
  have hL_eq : L_target = 2 * pickandsConst α * (Real.Gamma (1 / β + 1) / B' ^ (1 / β)) :=
    piterbarg_peak_const_eq hα0 hαβ hA hB
  obtain ⟨M, hM_pos, hM_int⟩ :
      ∃ M > 0, (1 - ε / 8) * L_target <
        2 * pickandsConst α * ∫ x in Set.Icc (0 : ℝ) M, Real.exp (-B' * x ^ β) := by
    have ht := (tendsto_integral_Icc_exp_neg_mul_rpow_atTop hB'_pos hβ0).const_mul
      (2 * pickandsConst α)
    rw [← hL_eq] at ht
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds
      (by nlinarith [hL_pos, hε0] : (1 - ε / 8) * L_target < L_target)))
    exact ⟨max 1 M₀, by positivity, hM₀ _ (le_max_right _ _)⟩
  let J_M : ℝ := ∫ x in Set.Icc (0 : ℝ) M, Real.exp (-B' * x ^ β)
  have hJ_M_pos : 0 < J_M := by
    have hmul : 0 < 2 * pickandsConst α * J_M :=
      (mul_pos (by linarith only [hε1]) hL_pos).trans hM_int
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hmul
  let φ_lo : ℝ → ℝ := fun η ↦
    (1 - η) * (1 - 2 * η) ^ (1 / α) * (2 * pickandsConst α *
      Real.exp (-((1 + η) * B' / (1 - η) ^ 2 - B') * M ^ β) * J_M) -
      2 * M * (2 * pickandsConst α * ((1 + 2 * η) ^ (1 / α) - (1 - 2 * η) ^ (1 / α)))
  have hφ_cont : ContinuousAt φ_lo 0 := by
    have h1 : ContinuousAt (fun η : ℝ ↦ (1 - η) * (1 - 2 * η) ^ (1 / α)) 0 :=
      (continuousAt_const.sub continuousAt_id).mul
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl (by norm_num)))
    have h2 : ContinuousAt (fun η : ℝ ↦
        Real.exp (-((1 + η) * B' / (1 - η) ^ 2 - B') * M ^ β)) 0 := by
      have harg : ContinuousAt (fun η : ℝ ↦
          -((1 + η) * B' / (1 - η) ^ 2 - B') * M ^ β) 0 :=
        ((((continuousAt_const.add continuousAt_id).mul continuousAt_const).div
          ((continuousAt_const.sub continuousAt_id).pow 2) (by norm_num)).sub
            continuousAt_const).neg.mul continuousAt_const
      exact Real.continuous_exp.continuousAt.comp harg
    have h3 : ContinuousAt (fun η : ℝ ↦
        (1 + 2 * η) ^ (1 / α) - (1 - 2 * η) ^ (1 / α)) 0 :=
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
        (Or.inl (by norm_num))).sub
        ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).rpow_const
          (Or.inl (by norm_num)))
    exact (h1.mul ((continuousAt_const.mul h2).mul continuousAt_const)).sub
      (continuousAt_const.mul (continuousAt_const.mul h3))
  have hφ_zero : φ_lo 0 = 2 * pickandsConst α * J_M := by
    dsimp only [φ_lo]
    rw [show -((1 + (0 : ℝ)) * B' / (1 - 0) ^ 2 - B') * M ^ β = 0 by ring]
    simp only [sub_zero, mul_zero, add_zero, Real.one_rpow, Real.exp_zero, mul_one]
    ring
  have hφ_ev := hφ_cont.tendsto.eventually
    (lt_mem_nhds (by rw [hφ_zero]; exact hM_int))
  obtain ⟨δ_η, hδη, hη_ball⟩ := Metric.mem_nhds_iff.mp hφ_ev
  let η : ℝ := min (δ_η / 2) (1 / 4)
  have hη0 : 0 < η := lt_min (half_pos hδη) (by norm_num)
  have hη1 : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have h1η_pos : 0 < 1 - η := by linarith
  have hφ_η : (1 - ε / 8) * L_target < φ_lo η :=
    hη_ball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη0]
      exact (min_le_left _ _).trans_lt (half_lt_self hδη)))
  obtain ⟨δ', hδ'_pos, ha_lt, hb_lt, hXtilde_gp, _, hXtilde_cont,
      hYtilde_gp, hYtilde_mean, hYtilde_cont, hYtilde_var, hsigma_band, hX_eq, hsigma_decay,
      hYtilde_cov⟩ := local_variance_peak_normalization hgp hmean hcont hat₀ ht₀b hα0 hαβ
        hA hB hG hγ hvar_peak hstd_asymp hcorr_asymp hinc_holder hη0 hη1
  let Xtilde : ℝ → Ω → ℝ := fun τ ω ↦ X (t₀ + lam * τ) ω
  let sigma : ℝ → ℝ := fun τ ↦ √(Var[Xtilde τ; P])
  let Ytilde : ℝ → Ω → ℝ := fun τ ω ↦ (sigma τ)⁻¹ * Xtilde τ ω
  have hY_lb2 : ∀ τ₁ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∀ τ₂ ∈ Set.Icc (-(2 * δ')) (2 * δ'),
      (1 / 2 : ℝ) * |τ₁ - τ₂| ^ α ≤ 1 - cov[Ytilde τ₁, Ytilde τ₂; P] := fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
    have h1 := (hYtilde_cov τ₁ hτ₁ τ₂ hτ₂).1
    have hnn : 0 ≤ |τ₁ - τ₂| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith only [h1, hnn, hη1]
  have hY_ub2 : ∀ τ₁ ∈ Set.Icc (-(2 * δ')) (2 * δ'), ∀ τ₂ ∈ Set.Icc (-(2 * δ')) (2 * δ'),
      1 - cov[Ytilde τ₁, Ytilde τ₂; P] ≤ 2 * |τ₁ - τ₂| ^ α := fun τ₁ hτ₁ τ₂ hτ₂ ↦ by
    have h1 := (hYtilde_cov τ₁ hτ₁ τ₂ hτ₂).2
    have hnn : 0 ≤ |τ₁ - τ₂| ^ α := Real.rpow_nonneg (abs_nonneg _) _
    nlinarith only [h1, hnn, hη1]
  obtain ⟨C_sep, hCsep_pos, u₀_sep, hu₀_sep, hsep_bd⟩ :=
    nonstationary_gaussian_pair_separated_bound hα0
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
  let C_hi : ℝ := (1 + η) * B' / (1 - η) ^ 2
  have hC_hi_ge : B' ≤ C_hi := by
    dsimp [C_hi]
    rw [le_div_iff₀ (sq_pos_of_pos h1η_pos)]
    have h1 : (1 - η) ^ 2 ≤ 1 := by nlinarith only [hη0, hη1]
    nlinarith only [h1, hη0, hB'_pos]
  let f_exp : ℝ := Real.exp (-(C_hi - B') * M ^ β)
  have hf_exp_pos : 0 < f_exp := Real.exp_pos _
  have hf_exp_le1 : f_exp ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hMβ : 0 ≤ M ^ β := Real.rpow_nonneg hM_pos.le β
      nlinarith only [hMβ, hC_hi_ge])
  let c_lo : ℝ := (1 - 2 * η) ^ (1 / α)
  let c_hi : ℝ := (1 + 2 * η) ^ (1 / α)
  have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos (by linarith only [hη1]) _
  have hc_hi_pos : 0 < c_hi := Real.rpow_pos_of_pos (by linarith only [hη0]) _
  have hlim_lo := tendsto_pickandsConstWindow_mul_div hα0 hα2 hc_lo_pos
  have hlim_adj :
      Tendsto (fun S : ℝ ↦
        (2 * pickandsConstWindow α (c_hi * S) - pickandsConstWindow α (c_lo * (2 * S))) / S)
        atTop (𝓝 (2 * pickandsConst α * (c_hi - c_lo))) := by
    have h1 := (tendsto_pickandsConstWindow_mul_div hα0 hα2 hc_hi_pos).const_mul 2
    have h2 : Tendsto (fun S : ℝ ↦ pickandsConstWindow α (c_lo * (2 * S)) / S)
        atTop (𝓝 (2 * (c_lo * pickandsConst α))) := by
      have ht := ((tendsto_pickandsConstWindow_mul_div hα0 hα2 hc_lo_pos).comp
        (tendsto_id.const_mul_atTop two_pos)).const_mul 2
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
      dsimp only [Function.comp_apply, id_eq]
      field_simp [hS.ne']
    have hdiff := h1.sub h2
    exact (hdiff.congr fun S ↦ by ring).trans_eq (congrArg 𝓝 (by ring))
  have hlim_main :
      Tendsto (fun S : ℝ ↦
        (1 - η) * (pickandsConstWindow α (c_lo * S) / S) * (2 * f_exp * J_M) -
          2 * M * ((2 * pickandsConstWindow α (c_hi * S) -
            pickandsConstWindow α (c_lo * (2 * S))) / S) -
          2 * M * C_sep * (((S + 1) ^ 2 / S) *
            ∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α)))
        atTop (𝓝 (φ_lo η)) := by
    have hm1 := ((hlim_lo.const_mul (1 - η)).mul_const (2 * f_exp * J_M))
    have hm2 := hlim_adj.const_mul (2 * M)
    have hm3 := (tendsto_sum_near_double_bound hα0).const_mul (2 * M * C_sep)
    have hlim_val :
        (1 - η) * (c_lo * pickandsConst α) * (2 * f_exp * J_M) -
          2 * M * (2 * pickandsConst α * (c_hi - c_lo)) - 2 * M * C_sep * 0 = φ_lo η := by
      dsimp [φ_lo, c_lo, c_hi, f_exp, C_hi]
      ring
    rw [← hlim_val]
    exact (hm1.sub hm2).sub hm3
  obtain ⟨S, hS_ge1, hS_gt⟩ :
      ∃ S ≥ (1 : ℝ), (1 - ε / 4) * L_target <
        (1 - η) * (pickandsConstWindow α (c_lo * S) / S) * (2 * f_exp * J_M) -
          2 * M * ((2 * pickandsConstWindow α (c_hi * S) -
            pickandsConstWindow α (c_lo * (2 * S))) / S) -
          2 * M * C_sep * (((S + 1) ^ 2 / S) *
            ∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α)) := by
    have hev := hlim_main.eventually (lt_mem_nhds
      (by
        calc (1 - ε / 4) * L_target < (1 - ε / 8) * L_target :=
              mul_lt_mul_of_pos_right (by linarith only [hε0]) hL_pos
          _ < φ_lo η := hφ_η))
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hev
    exact ⟨max 1 S₀, le_max_left _ _, hS₀ _ (le_max_right _ _)⟩
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  let B_hi : ℝ := (1 + η) * B'
  have hB_hi_pos : 0 < B_hi := mul_pos (by linarith only [hη0]) hB'_pos
  let ε_p : ℝ := min (1 / 2) (((ε / 16) * L_target) / ((1 - η) * 2 * f_exp * J_M + 1))
  let ε_adj : ℝ := min 1 (((ε / 16) * L_target) / (6 * M + 1))
  have hε_p_pos : 0 < ε_p := lt_min (by norm_num) (by positivity)
  have hε_adj_pos : 0 < ε_adj := lt_min zero_lt_one (by positivity)
  have hW_pos : 0 < pickandsConstWindow α (c_lo * S) - ε_p := by
    have h1 := one_le_pickandsConstWindow hα0 hα2 (T := c_lo * S) (mul_pos hc_lo_pos hS_pos).le
    have h2 : ε_p ≤ 1 / 2 := min_le_left _ _
    linarith only [h1, h2]
  have hshort_lo := slepian_short_interval_stationary_lower hYtilde_gp hYtilde_mean hYtilde_cont
    hYtilde_var hα0 hα2 hη0 hη1 hS_pos (fun τ₁ hτ₁ τ₂ hτ₂ ↦ (hYtilde_cov τ₁ hτ₁ τ₂ hτ₂).1) hε_p_pos
  have hadj_up := slepian_adjacent_pair_upper hYtilde_gp hYtilde_mean hYtilde_cont hYtilde_var
    hα0 hα2 hη0 hη1 hS_pos (fun τ₁ hτ₁ τ₂ hτ₂ ↦ (hYtilde_cov τ₁ hτ₁ τ₂ hτ₂).1)
    (fun τ₁ hτ₁ τ₂ hτ₂ ↦ (hYtilde_cov τ₁ hτ₁ τ₂ hτ₂).2) hε_adj_pos
  have hgap_pos : 0 < 2 / α - 2 / β := sub_pos.mpr (div_lt_div_of_pos_left two_pos hα0 hαβ)
  have hstep_lim : Tendsto (fun u : ℝ ↦ S * u ^ (2 / β - 2 / α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop hgap_pos).congr fun u ↦ by rw [neg_sub]).const_mul S
  have hM_u_lim : Tendsto (fun u : ℝ ↦ 2 * M * u ^ (-(2 / β))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (div_pos two_pos hβ0)).const_mul (2 * M)
  let thresh_u : ℝ := min (min 1 δ') ((η / B_hi) ^ (1 / β))
  have hthresh_pos : 0 < thresh_u :=
    lt_min (lt_min zero_lt_one hδ'_pos) (Real.rpow_pos_of_pos (div_pos hη0 hB_hi_pos) _)
  let W_ratio : ℝ := (pickandsConstWindow α (c_lo * S) - ε_p) / S
  let adj_coeff : ℝ :=
    (2 * pickandsConstWindow α (c_hi * S) - pickandsConstWindow α (c_lo * (2 * S)) + 3 * ε_adj) / S
  let sep_coeff : ℝ :=
    C_sep * (((S + 1) ^ 2 / S) * ∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α))
  let coeff_S : ℝ :=
    (1 - η) * W_ratio * (2 * f_exp * J_M) - 2 * M * adj_coeff - 2 * M * sep_coeff
  have hcoeff_S_lt : (1 - ε / 2) * L_target < coeff_S := by
    have h1 : ε_p / S * ((1 - η) * 2 * f_exp * J_M) ≤ (ε / 16) * L_target := by
      have hep : ε_p ≤ ((ε / 16) * L_target) / ((1 - η) * 2 * f_exp * J_M + 1) := min_le_right _ _
      have hdiv : ε_p / S ≤ ε_p := div_le_self hε_p_pos.le hS_ge1
      calc ε_p / S * ((1 - η) * 2 * f_exp * J_M)
          ≤ ε_p * ((1 - η) * 2 * f_exp * J_M) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ ≤ (((ε / 16) * L_target) / ((1 - η) * 2 * f_exp * J_M + 1)) *
              ((1 - η) * 2 * f_exp * J_M + 1) :=
              mul_le_mul hep (by linarith only [h1η_pos, hf_exp_pos, hJ_M_pos])
                (by positivity) (by positivity)
        _ = (ε / 16) * L_target := by rw [div_mul_cancel₀ _ (by positivity)]
    have h2 : 2 * M * (3 * ε_adj / S) ≤ (ε / 16) * L_target := by
      have hea : ε_adj ≤ ((ε / 16) * L_target) / (6 * M + 1) := min_le_right _ _
      have hdiv : ε_adj / S ≤ ε_adj := div_le_self hε_adj_pos.le hS_ge1
      calc 2 * M * (3 * ε_adj / S) = (6 * M) * (ε_adj / S) := by ring
        _ ≤ (6 * M + 1) * ε_adj :=
            mul_le_mul (by linarith only [hM_pos]) hdiv (by positivity) (by positivity)
        _ ≤ (6 * M + 1) * (((ε / 16) * L_target) / (6 * M + 1)) :=
            mul_le_mul_of_nonneg_left hea (by positivity)
        _ = (ε / 16) * L_target := by rw [mul_div_cancel₀ _ (by positivity)]
    dsimp only [coeff_S, W_ratio, adj_coeff, sep_coeff]
    have hW_split : (pickandsConstWindow α (c_lo * S) - ε_p) / S =
        pickandsConstWindow α (c_lo * S) / S - ε_p / S := by ring
    have hadj_split : (2 * pickandsConstWindow α (c_hi * S) -
        pickandsConstWindow α (c_lo * (2 * S)) + 3 * ε_adj) / S =
        (2 * pickandsConstWindow α (c_hi * S) - pickandsConstWindow α (c_lo * (2 * S))) / S +
          3 * ε_adj / S := by ring
    rw [hW_split, hadj_split]
    have hident :
        (1 - η) * (pickandsConstWindow α (c_lo * S) / S - ε_p / S) * (2 * f_exp * J_M) -
          2 * M * ((2 * pickandsConstWindow α (c_hi * S) -
            pickandsConstWindow α (c_lo * (2 * S))) / S + 3 * ε_adj / S) -
          2 * M * (C_sep * (((S + 1) ^ 2 / S) *
            ∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α))) =
        ((1 - η) * (pickandsConstWindow α (c_lo * S) / S) * (2 * f_exp * J_M) -
          2 * M * ((2 * pickandsConstWindow α (c_hi * S) -
            pickandsConstWindow α (c_lo * (2 * S))) / S) -
          2 * M * C_sep * (((S + 1) ^ 2 / S) *
            ∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α))) -
          ε_p / S * ((1 - η) * 2 * f_exp * J_M) - 2 * M * (3 * ε_adj / S) := by ring
    rw [hident]
    have hsub1 : (1 - ε / 2) * L_target < (1 - ε / 4) * L_target - (ε / 16) * L_target -
        (ε / 16) * L_target := by
      have hε_eq : (1 - ε / 4) * L_target - (ε / 16) * L_target - (ε / 16) * L_target =
          (1 - (ε / 4 + ε / 16 + ε / 16)) * L_target := by ring
      rw [hε_eq]
      exact mul_lt_mul_of_pos_right (by linarith only [hε0]) hL_pos
    linarith only [hS_gt, h1, h2, hsub1]
  let main_fn : ℝ → ℝ := fun u ↦
    2 * ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * (f_exp * J_M - 2 * (S * u ^ (2 / β - 2 / α)))) -
      2 * M * adj_coeff - 2 * M * sep_coeff
  have hmain_lim : Tendsto main_fn atTop (𝓝 coeff_S) := by
    have hlim_pref : Tendsto (fun u : ℝ ↦ (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio) atTop
        (𝓝 ((1 - η) * (1 + 0 ^ 2)⁻¹ * W_ratio)) :=
      (((tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 2)).inv₀ (by norm_num)).const_mul
        (1 - η)).mul_const W_ratio
    have hlim_int : Tendsto (fun u : ℝ ↦ f_exp * J_M - 2 * (S * u ^ (2 / β - 2 / α))) atTop
        (𝓝 (f_exp * J_M - 2 * 0)) :=
      tendsto_const_nhds.sub (hstep_lim.const_mul 2)
    have hlim_full : Tendsto main_fn atTop
        (𝓝 (2 * ((1 - η) * (1 + 0 ^ 2)⁻¹ * W_ratio * (f_exp * J_M - 2 * 0)) -
          2 * M * adj_coeff - 2 * M * sep_coeff)) :=
      (((hlim_pref.mul hlim_int).const_mul 2).sub tendsto_const_nhds).sub tendsto_const_nhds
    refine hlim_full.trans_eq (congrArg 𝓝 ?_)
    dsimp [coeff_S]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      inv_one, mul_one, mul_zero, sub_zero]; ring
  have hmain_ev := hmain_lim.eventually (lt_mem_nhds
    (by
      calc (1 - ε) * L_target < (1 - ε / 2) * L_target :=
            mul_lt_mul_of_pos_right (by linarith only [hε0]) hL_pos
        _ < coeff_S := hcoeff_S_lt))
  filter_upwards [eventually_ge_atTop (max 1 u₀_sep), hshort_lo, hadj_up,
    hstep_lim.eventually (gt_mem_nhds (half_pos hM_pos)),
    hM_u_lim.eventually (gt_mem_nhds hthresh_pos), hmain_ev] with
      u hu_ge hlo_u hadj_u hstep_lt hMu_lt hmain_u
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu_ge
  have hu_sep : u₀_sep ≤ u := (le_max_right _ _).trans hu_ge
  have hu_pos : 0 < u := zero_lt_one.trans_le hu1
  let Δ : ℝ := S * u ^ (-(2 / α))
  let h_step : ℝ := S * u ^ (2 / β - 2 / α)
  have hΔ_pos : 0 < Δ := mul_pos hS_pos (Real.rpow_pos_of_pos hu_pos _)
  have hstep_pos : 0 < h_step := mul_pos hS_pos (Real.rpow_pos_of_pos hu_pos _)
  let K : ℕ := Nat.floor (M / h_step)
  have hK_ge1 : 1 ≤ K := by
    have hlt : h_step < M / 2 := hstep_lt
    have h2 : ((1 : ℕ) : ℝ) ≤ M / h_step := by
      rw [Nat.cast_one, one_le_div hstep_pos]
      linarith only [hlt, hM_pos]
    exact Nat.le_floor h2
  have hK_pos : 0 < K := Nat.succ_le_iff.mp hK_ge1
  have hKh_le : (K : ℝ) * h_step ≤ M := (le_div_iff₀ hstep_pos).mp (Nat.floor_le (by positivity))
  have hK_le_pow : (K : ℝ) ≤ (M / S) * u ^ (2 / α - 2 / β) := by
    have h1 : (K : ℝ) ≤ M / h_step := Nat.floor_le (by positivity)
    have hinv : h_step⁻¹ = S⁻¹ * u ^ (2 / α - 2 / β) := by
      dsimp [h_step]
      rw [mul_inv, ← Real.rpow_neg hu_pos.le, neg_sub]
    calc (K : ℝ) ≤ M * h_step⁻¹ := by rwa [div_eq_mul_inv] at h1
      _ = (M / S) * u ^ (2 / α - 2 / β) := by rw [hinv]; ring
  have hΔ_eq_step : Δ = h_step * u ^ (-(2 / β)) := by
    dsimp [Δ, h_step]
    rw [mul_assoc, ← Real.rpow_add hu_pos, show (2 / β - 2 / α) + -(2 / β) = -(2 / α) by ring]
  have hKΔ_le_M : (K : ℝ) * Δ ≤ M * u ^ (-(2 / β)) := by
    calc (K : ℝ) * Δ = ((K : ℝ) * h_step) * u ^ (-(2 / β)) := by rw [hΔ_eq_step]; ring
      _ ≤ M * u ^ (-(2 / β)) := mul_le_mul_of_nonneg_right hKh_le (Real.rpow_nonneg hu_pos.le _)
  have hKΔ_le_δ' : (K : ℝ) * Δ ≤ δ' :=
    hKΔ_le_M.trans
      ((by linarith only [mul_pos hM_pos (Real.rpow_pos_of_pos hu_pos (-(2 / β)))] :
        M * u ^ (-(2 / β)) ≤ 2 * M * u ^ (-(2 / β))).trans
        (hMu_lt.le.trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hthresh_pow : ((η / B_hi) ^ (1 / β)) ^ β = η / B_hi := by
    rw [← Real.rpow_mul (div_pos hη0 hB_hi_pos).le, one_div_mul_cancel hβ0.ne', Real.rpow_one]
  have hBhi_KΔ : B_hi * ((K : ℝ) * Δ) ^ β ≤ η := by
    have hle : (K : ℝ) * Δ ≤ (η / B_hi) ^ (1 / β) :=
      hKΔ_le_M.trans
        ((by linarith only [mul_pos hM_pos (Real.rpow_pos_of_pos hu_pos (-(2 / β)))] :
          M * u ^ (-(2 / β)) ≤ 2 * M * u ^ (-(2 / β))).trans
          (hMu_lt.le.trans (min_le_right _ _)))
    have hpow := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg K) hΔ_pos.le) hle hβ0.le
    rw [hthresh_pow] at hpow
    calc B_hi * ((K : ℝ) * Δ) ^ β ≤ B_hi * (η / B_hi) :=
          mul_le_mul_of_nonneg_left hpow hB_hi_pos.le
      _ = η := mul_div_cancel₀ _ hB_hi_pos.ne'
  let aJ : Fin (K + K) → ℝ := fun j ↦ (-(K : ℝ) + (j.val : ℝ)) * Δ
  let bJ : Fin (K + K) → ℝ := fun j ↦ (-(K : ℝ) + (j.val : ℝ) + 1) * Δ
  let I : Fin (K + K) → Set ℝ := fun j ↦ Set.Icc (aJ j) (bJ j)
  have haJ_lt : ∀ j : Fin (K + K), aJ j < bJ j := fun j ↦ by
    dsimp [aJ, bJ]; linarith only [hΔ_pos]
  have hI_sub_δ' : ∀ j : Fin (K + K), I j ⊆ Set.Icc (-δ') δ' := fun j τ hτ ↦ by
    have hj_hi : (j.val : ℝ) + 1 ≤ (2 * K : ℕ) := by
      exact_mod_cast (show j.val + 1 ≤ 2 * K by have := j.isLt; omega)
    have hj_hi' : -(K : ℝ) + (j.val : ℝ) + 1 ≤ (K : ℝ) := by
      push_cast at hj_hi; linarith only [hj_hi]
    have hj_lo : -(K : ℝ) ≤ -(K : ℝ) + (j.val : ℝ) :=
      by linarith only [Nat.cast_nonneg (α := ℝ) j.val]
    have ha_ge : -δ' ≤ aJ j := by
      calc -δ' ≤ -((K : ℝ) * Δ) := by linarith only [hKΔ_le_δ']
        _ = (-(K : ℝ)) * Δ := by ring
        _ ≤ aJ j := mul_le_mul_of_nonneg_right hj_lo hΔ_pos.le
    have hb_le : bJ j ≤ δ' := by
      calc bJ j ≤ (K : ℝ) * Δ := mul_le_mul_of_nonneg_right hj_hi' hΔ_pos.le
        _ ≤ δ' := hKΔ_le_δ'
    exact ⟨ha_ge.trans hτ.1, hτ.2.trans hb_le⟩
  have hI_sub2 : ∀ j : Fin (K + K), I j ⊆ Set.Icc (-(2 * δ')) (2 * δ') := fun j ↦
    (hI_sub_δ' j).trans (Icc_subset_Icc (by linarith only [hδ'_pos]) (by linarith only [hδ'_pos]))
  let E : Fin (K + K) → Set Ω := fun j ↦ {ω | u ≤ sSup ((Xtilde · ω) '' I j)}
  have hE_nm : ∀ j : Fin (K + K), NullMeasurableSet (E j) P := fun j ↦
    nullMeasurableSet_le_sSup_Icc hXtilde_gp
      (hXtilde_cont.mono fun _ hω ↦ hω.mono (hI_sub2 j)) (haJ_lt j).le u
  have hbonf := PaperLib.MeasureTheory.sum_sub_pair_le_measureReal_iUnion E hE_nm
  have hiUnion_le : P.real (⋃ j : Fin (K + K), E j) ≤
      P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} := by
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hcont] with ω hω hmem
    obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
    have hlam_δ : 0 < lam * δ' := mul_pos hlam_pos hδ'_pos
    have ha_in : a ≤ t₀ - lam * δ' := by
      have h1 : a < t₀ - 2 * (lam * δ') := by
        calc a < t₀ - A ^ (-(1 / α)) * (2 * δ') := ha_lt
          _ = t₀ - 2 * (lam * δ') := by dsimp [lam]; ring
      linarith only [h1, hlam_δ]
    have hb_in : t₀ + lam * δ' ≤ b := by
      have h1 : t₀ + 2 * (lam * δ') < b := by
        calc t₀ + 2 * (lam * δ') = t₀ + A ^ (-(1 / α)) * (2 * δ') := by dsimp [lam]; ring
          _ < b := hb_lt
      linarith only [h1, hlam_δ]
    have hIcc_in : Set.Icc (t₀ - lam * δ') (t₀ + lam * δ') ⊆ Set.Icc a b :=
      Icc_subset_Icc ha_in hb_in
    have hcont_t : ContinuousOn (Xtilde · ω) (Set.Icc (-δ') δ') := by
      refine hω.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
      intro τ hτ
      exact hIcc_in ⟨by nlinarith only [hτ.1, hlam_pos, hδ'_pos],
        by nlinarith only [hτ.2, hlam_pos, hδ'_pos]⟩
    have hle_δ' : sSup ((Xtilde · ω) '' I j) ≤ sSup ((Xtilde · ω) '' Set.Icc (-δ') δ') :=
      csSup_le_csSup (isCompact_Icc.image_of_continuousOn hcont_t).bddAbove
        ((nonempty_Icc.mpr (haJ_lt j).le).image _) (image_mono (hI_sub_δ' j))
    have hle_ab : sSup ((X · ω) '' Set.Icc (t₀ - lam * δ') (t₀ + lam * δ')) ≤
        sSup ((X · ω) '' Set.Icc a b) :=
      csSup_le_csSup (isCompact_Icc.image_of_continuousOn hω).bddAbove
        ((nonempty_Icc.mpr (by nlinarith only [hlam_pos, hδ'_pos])).image _) (image_mono hIcc_in)
    have hshift : sSup ((X · ω) '' Set.Icc (t₀ - lam * δ') (t₀ + lam * δ')) =
        sSup ((Xtilde · ω) '' Set.Icc (-δ') δ') :=
      sSup_image_Icc_affine_shift (X · ω) t₀ lam δ' hlam_pos
    exact (hj.trans hle_δ').trans (hshift ▸ hle_ab)
  let idx : Fin (K + K) → ℕ := fun j ↦ if j.val < K then K - j.val else j.val - K + 1
  have hidx_bounds : ∀ j : Fin (K + K), 1 ≤ idx j ∧ idx j ≤ K ∧
      ∀ τ ∈ I j, |τ| ≤ (idx j : ℝ) * Δ := fun j ↦ by
    dsimp [idx]
    split_ifs with hjK
    · refine ⟨by omega, by omega, fun τ hτ ↦ ?_⟩
      have ha_eq : aJ j = -(((K - j.val : ℕ) : ℝ) * Δ) := by
        dsimp [aJ]; rw [Nat.cast_sub hjK.le]; ring
      have hb_le0 : bJ j ≤ 0 := by
        dsimp [bJ]
        have hj1 : (j.val : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hjK
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hj1]) hΔ_pos.le
      have hnn : 0 ≤ ((K - j.val : ℕ) : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le
      rw [abs_le]
      exact ⟨by linarith only [ha_eq, hτ.1], by linarith only [hb_le0, hτ.2, hnn]⟩
    · have hj_ge : K ≤ j.val := not_lt.mp hjK
      have hj_le : j.val - K + 1 ≤ K := by omega
      refine ⟨by omega, hj_le, fun τ hτ ↦ ?_⟩
      have ha_nn : 0 ≤ aJ j := by
        dsimp [aJ]
        have hj1 : (K : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj_ge
        exact mul_nonneg (by linarith only [hj1]) hΔ_pos.le
      have hb_eq : bJ j = ((j.val - K + 1 : ℕ) : ℝ) * Δ := by
        dsimp [bJ]
        rw [Nat.cast_add, Nat.cast_sub hj_ge, Nat.cast_one]; ring
      have hnn : 0 ≤ ((j.val - K + 1 : ℕ) : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le
      rw [abs_le]
      exact ⟨by linarith only [ha_nn, hτ.1, hnn], by linarith only [hb_eq, hτ.2]⟩
  let σ_lo : Fin (K + K) → ℝ := fun j ↦ 1 - B_hi * ((idx j : ℝ) * Δ) ^ β
  let v : Fin (K + K) → ℝ := fun j ↦ u / σ_lo j
  have hσ_lo_bounds : ∀ j : Fin (K + K), 1 - η ≤ σ_lo j ∧ σ_lo j ≤ 1 ∧ u ≤ v j := fun j ↦ by
    have hidx := hidx_bounds j
    have hidx_le : (idx j : ℝ) * Δ ≤ (K : ℝ) * Δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hidx.2.1) hΔ_pos.le
    have hpow := Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le) hidx_le hβ0.le
    have hB_le : B_hi * ((idx j : ℝ) * Δ) ^ β ≤ η :=
      (mul_le_mul_of_nonneg_left hpow hB_hi_pos.le).trans hBhi_KΔ
    have h1 : 1 - η ≤ σ_lo j := by dsimp [σ_lo]; linarith only [hB_le]
    have hσ_pos : 0 < σ_lo j := lt_of_lt_of_le h1η_pos h1
    have h2 : σ_lo j ≤ 1 := by
      dsimp [σ_lo]; linarith only [mul_nonneg hB_hi_pos.le (Real.rpow_nonneg
        (mul_nonneg (Nat.cast_nonneg (idx j)) hΔ_pos.le) β)]
    exact ⟨h1, h2, (le_div_iff₀ hσ_pos).mpr (mul_le_of_le_one_right hu_pos.le h2)⟩
  have hsingle_term : ∀ j : Fin (K + K),
      (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * (pickandsConstWindow α (c_lo * S) - ε_p) *
        Real.exp (-C_hi * ((idx j : ℝ) * h_step) ^ β) * gaussianQ u ≤ P.real (E j) := by
    intro j
    obtain ⟨hσ_lo_j, hσ_le1_j, hv_ge⟩ := hσ_lo_bounds j
    have hσ_pos_j : 0 < σ_lo j := lt_of_lt_of_le h1η_pos hσ_lo_j
    have hslep := hlo_u (aJ j) (bJ j) (v j) (hI_sub2 j) (by dsimp [aJ, bJ]; ring) hv_ge
    have hQ := gaussianQ_div_sigma_inner_lower (B_hi := B_hi) hu1 hσ_lo_j hσ_le1_j hη1.le hβ0
      (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le) (le_of_eq (by dsimp [σ_lo]; ring))
    have hmul_step : u ^ (2 / β) * ((idx j : ℝ) * Δ) = (idx j : ℝ) * h_step := by
      calc u ^ (2 / β) * ((idx j : ℝ) * Δ)
          = (idx j : ℝ) * (S * (u ^ (2 / β) * u ^ (-(2 / α)))) := by dsimp [Δ]; ring
        _ = (idx j : ℝ) * h_step := by
            dsimp [h_step]; rw [← Real.rpow_add hu_pos, ← sub_eq_add_neg]
    have hsub_E : {ω | v j ≤ sSup ((Ytilde · ω) '' I j)} ≤ᵐ[P] E j := by
      filter_upwards [hYtilde_cont, hXtilde_cont] with ω hω hωX hv_le
      have hωj : ContinuousOn (Ytilde · ω) (I j) := hω.mono (hI_sub2 j)
      obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (haJ_lt j).le) hωj
      have hY_ge : v j ≤ Ytilde τ ω :=
        hv_le.trans (csSup_le ((nonempty_Icc.mpr (haJ_lt j).le).image _)
        fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ hmax hs)
      have hY_pos : 0 < Ytilde τ ω := lt_of_lt_of_le (hu_pos.trans_le hv_ge) hY_ge
      have hσ_le_τ : σ_lo j ≤ sigma τ := by
        have hpow := Real.rpow_le_rpow (abs_nonneg τ) ((hidx_bounds j).2.2 τ hτ) hβ0.le
        have hmul := mul_le_mul_of_nonneg_left hpow hB_hi_pos.le
        have hdec := (hsigma_decay τ (hI_sub2 j hτ)).2
        dsimp [σ_lo, B_hi, B', lam]
        linarith only [hmul, hdec]
      have hX_ge : u ≤ Xtilde τ ω := by
        calc u = σ_lo j * v j := by dsimp [v]; field_simp [hσ_pos_j.ne']
          _ ≤ σ_lo j * Ytilde τ ω := mul_le_mul_of_nonneg_left hY_ge hσ_pos_j.le
          _ ≤ sigma τ * Ytilde τ ω := mul_le_mul_of_nonneg_right hσ_le_τ hY_pos.le
          _ = Xtilde τ ω := (hX_eq τ (hI_sub2 j hτ) ω).symm
      exact hX_ge.trans (le_csSup (isCompact_Icc.image_of_continuousOn
        (hωX.mono (hI_sub2 j))).bddAbove ⟨τ, hτ, rfl⟩)
    have hprob_le := ENNReal.toReal_mono (measure_ne_top P (E j)) (measure_mono_ae hsub_E)
    have hW_nn : 0 ≤ pickandsConstWindow α (c_lo * S) - ε_p := hW_pos.le
    have h1 := (mul_le_mul_of_nonneg_left hQ hW_nn).trans hslep
    rw [hmul_step] at h1
    calc (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * (pickandsConstWindow α (c_lo * S) - ε_p) *
          Real.exp (-C_hi * ((idx j : ℝ) * h_step) ^ β) * gaussianQ u
        = (pickandsConstWindow α (c_lo * S) - ε_p) * ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ *
            Real.exp (-(B_hi / (1 - η) ^ 2) * ((idx j : ℝ) * h_step) ^ β) * gaussianQ u) := by
          dsimp [C_hi, B_hi]; ring
      _ ≤ P.real (E j) := h1.trans hprob_le
  have hsum_single :
      2 * ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * (f_exp * J_M - 2 * h_step)) *
        u ^ (2 / α - 2 / β) * gaussianQ u ≤ ∑ j : Fin (K + K), P.real (E j) := by
    have hexp_ge : ∀ j : Fin (K + K),
        f_exp * Real.exp (-B' * ((idx j : ℝ) * h_step) ^ β) ≤
          Real.exp (-C_hi * ((idx j : ℝ) * h_step) ^ β) := fun j ↦ by
      have hidx := hidx_bounds j
      have hx_nn : 0 ≤ (idx j : ℝ) * h_step := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
      have hx_le : (idx j : ℝ) * h_step ≤ M :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hidx.2.1) hstep_pos.le).trans hKh_le
      have hpow_le : ((idx j : ℝ) * h_step) ^ β ≤ M ^ β :=
        Real.rpow_le_rpow hx_nn hx_le hβ0.le
      have harg_le : -(C_hi - B') * M ^ β + -B' * ((idx j : ℝ) * h_step) ^ β ≤
          -C_hi * ((idx j : ℝ) * h_step) ^ β := by
        have hdiff : (C_hi - B') * ((idx j : ℝ) * h_step) ^ β ≤ (C_hi - B') * M ^ β :=
          mul_le_mul_of_nonneg_left hpow_le (sub_nonneg.mpr hC_hi_ge)
        linarith only [hdiff]
      calc f_exp * Real.exp (-B' * ((idx j : ℝ) * h_step) ^ β)
          = Real.exp (-(C_hi - B') * M ^ β + -B' * ((idx j : ℝ) * h_step) ^ β) := by
              dsimp [f_exp]; rw [← Real.exp_add]
        _ ≤ Real.exp (-C_hi * ((idx j : ℝ) * h_step) ^ β) := Real.exp_le_exp.mpr harg_le
    have hcancel : h_step * u ^ (2 / α - 2 / β) = S := by
      dsimp [h_step]
      rw [mul_assoc, ← Real.rpow_add hu_pos,
        show (2 / β - 2 / α) + (2 / α - 2 / β) = 0 by ring, Real.rpow_zero, mul_one]
    have hW_eq : pickandsConstWindow α (c_lo * S) - ε_p =
        W_ratio * (h_step * u ^ (2 / α - 2 / β)) := by
      rw [hcancel]; dsimp [W_ratio]; field_simp [hS_pos.ne']
    have hpref_nn : 0 ≤ (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * u ^ (2 / α - 2 / β) *
        gaussianQ u := by
      have hW_rat_nn : 0 ≤ W_ratio := div_nonneg hW_pos.le hS_pos.le
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1η_pos.le (by positivity))
        hW_rat_nn) (Real.rpow_nonneg hu_pos.le _)) (gaussianQ_nonneg u)
    have hterm_b : ∀ j : Fin (K + K),
        ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * u ^ (2 / α - 2 / β) * gaussianQ u) *
          (f_exp * (h_step * Real.exp (-B' * ((idx j : ℝ) * h_step) ^ β))) ≤ P.real (E j) := by
      intro j
      have h1 := hsingle_term j
      have h2 := hexp_ge j
      have hpref2 : 0 ≤ (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ *
          (pickandsConstWindow α (c_lo * S) - ε_p) * gaussianQ u :=
        mul_nonneg (mul_nonneg (mul_nonneg h1η_pos.le (by positivity)) hW_pos.le)
          (gaussianQ_nonneg u)
      have h3 : (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * (pickandsConstWindow α (c_lo * S) - ε_p) *
          (f_exp * Real.exp (-B' * ((idx j : ℝ) * h_step) ^ β)) * gaussianQ u ≤ P.real (E j) := by
        have h4 := mul_le_mul_of_nonneg_left h2 hpref2
        linarith only [h1, h4]
      calc ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * u ^ (2 / α - 2 / β) * gaussianQ u) *
            (f_exp * (h_step * Real.exp (-B' * ((idx j : ℝ) * h_step) ^ β)))
          = (1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * (pickandsConstWindow α (c_lo * S) - ε_p) *
              (f_exp * Real.exp (-B' * ((idx j : ℝ) * h_step) ^ β)) * gaussianQ u := by
            rw [hW_eq]; ring
        _ ≤ P.real (E j) := h3
    have hsum_split :
        ∑ j : Fin (K + K), h_step * Real.exp (-B' * ((idx j : ℝ) * h_step) ^ β) =
          2 * ∑ k ∈ Finset.range K, h_step * Real.exp (-B' * (((k : ℝ) + 1) * h_step) ^ β) := by
      rw [Fin.sum_univ_add]
      have hleft :
          ∑ j : Fin K, h_step * Real.exp (-B' * ((idx (Fin.castAdd K j) : ℝ) * h_step) ^ β) =
            ∑ k : Fin K, h_step * Real.exp (-B' * (((k.val : ℝ) + 1) * h_step) ^ β) := by
        refine Finset.sum_bij (fun k _ ↦ k.rev) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.rev_injective h)
          (fun b _ ↦ ⟨b.rev, Finset.mem_univ _, Fin.rev_rev b⟩) (fun k _ ↦ ?_)
        have hidx_eq : idx (Fin.castAdd K k) = k.rev.val + 1 := by
          simp only [idx, Fin.val_castAdd, Fin.val_rev]
          split_ifs with h <;> omega
        rw [hidx_eq, Nat.cast_add, Nat.cast_one]
      have hright :
          ∑ j : Fin K, h_step * Real.exp (-B' * ((idx (Fin.natAdd K j) : ℝ) * h_step) ^ β) =
            ∑ k : Fin K, h_step * Real.exp (-B' * (((k.val : ℝ) + 1) * h_step) ^ β) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hidx_eq : idx (Fin.natAdd K k) = k.val + 1 := by
          simp only [idx, Fin.val_natAdd]
          split_ifs with h <;> omega
        rw [hidx_eq, Nat.cast_add, Nat.cast_one]
      rw [hleft, hright, ← two_mul,
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ h_step * Real.exp (-B' * (((k : ℝ) +
          1) * h_step) ^ β)) K]
    have hriem := inner_riemann_sum_lower_ge hB'_pos hβ0 hM_pos hstep_pos
    have hK_floor : Nat.floor (M / h_step) = K := rfl
    rw [hK_floor] at hriem
    have hriem2 : f_exp * J_M - 2 * h_step ≤
        f_exp * ∑ k ∈ Finset.range K, h_step * Real.exp (-B' * (((k : ℝ) + 1) * h_step) ^ β) := by
      have hmul := mul_le_mul_of_nonneg_left hriem hf_exp_pos.le
      have h2h : f_exp * (2 * h_step) ≤ 2 * h_step :=
        mul_le_of_le_one_left (by positivity) hf_exp_le1
      change f_exp * (J_M - 2 * h_step) ≤ _ at hmul
      linarith only [hmul, h2h]
    have hmul_sum :
        2 * (f_exp * ∑ k ∈ Finset.range K, h_step * Real.exp (-B' * (((k : ℝ) + 1) * h_step) ^ β)) =
          f_exp * ∑ j : Fin (K + K), h_step * Real.exp (-B' * ((idx j : ℝ) * h_step) ^ β) := by
      rw [hsum_split]; ring
    calc 2 * ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * (f_exp * J_M - 2 * h_step)) *
          u ^ (2 / α - 2 / β) * gaussianQ u
        = ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * u ^ (2 / α - 2 / β) * gaussianQ u) *
            (2 * (f_exp * J_M - 2 * h_step)) := by ring
      _ ≤ ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * u ^ (2 / α - 2 / β) * gaussianQ u) *
            (2 * (f_exp * ∑ k ∈ Finset.range K,
              h_step * Real.exp (-B' * (((k : ℝ) + 1) * h_step) ^ β))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hriem2]) hpref_nn
      _ = ∑ j : Fin (K + K),
            ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * u ^ (2 / α - 2 / β) * gaussianQ u) *
              (f_exp * (h_step * Real.exp (-B' * ((idx j : ℝ) * h_step) ^ β))) := by
          rw [hmul_sum, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j : Fin (K + K), P.real (E j) := Finset.sum_le_sum fun j _ ↦ hterm_b j
  have hE_sub_Y : ∀ j : Fin (K + K), E j ≤ᵐ[P] {ω | u ≤ sSup ((Ytilde · ω) '' I j)} := by
    intro j
    filter_upwards [hXtilde_cont, hYtilde_cont] with ω hωX hωY hu_le
    have hωXj : ContinuousOn (Xtilde · ω) (I j) := hωX.mono (hI_sub2 j)
    obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (haJ_lt j).le) hωXj
    have hX_ge : u ≤ Xtilde τ ω := hu_le.trans (csSup_le ((nonempty_Icc.mpr (haJ_lt j).le).image _)
      fun _ ⟨s, hs, hs_eq⟩ ↦ hs_eq ▸ hmax hs)
    have hσ_pos : 0 < sigma τ := lt_of_lt_of_le (by norm_num) (hsigma_band τ (hI_sub2 j hτ)).1
    have hσ_le1 : sigma τ ≤ 1 := (hsigma_band τ (hI_sub2 j hτ)).2
    have hY_ge : u ≤ Ytilde τ ω := by
      have hX_tau : Xtilde τ ω = sigma τ * Ytilde τ ω := hX_eq τ (hI_sub2 j hτ) ω
      rw [hX_tau] at hX_ge
      have hY_nn : 0 ≤ Ytilde τ ω := by nlinarith only [hX_ge, hu_pos, hσ_pos]
      nlinarith only [hX_ge, hσ_le1, hY_nn]
    exact hY_ge.trans (le_csSup (isCompact_Icc.image_of_continuousOn
      (hωY.mono (hI_sub2 j))).bddAbove ⟨τ, hτ, rfl⟩)
  let pairs := Finset.univ.filter (fun p : Fin (K + K) × Fin (K + K) ↦ p.1 < p.2)
  let adj := pairs.filter (fun p : Fin (K + K) × Fin (K + K) ↦ p.2.val = p.1.val + 1)
  let sep := pairs.filter (fun p : Fin (K + K) × Fin (K + K) ↦ p.1.val + 2 ≤ p.2.val)
  have hpairs_sub : pairs ⊆ adj ∪ sep := fun p hp ↦ by
    have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_union]
    by_cases heq : p.2.val = p.1.val + 1
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp, heq⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hp, by omega⟩)
  have hpairs_split :
      ∑ p ∈ pairs, P.real (E p.1 ∩ E p.2) ≤
        ∑ p ∈ adj, P.real (E p.1 ∩ E p.2) + ∑ p ∈ sep, P.real (E p.1 ∩ E p.2) := by
    have hsub : ∑ p ∈ pairs, P.real (E p.1 ∩ E p.2) ≤
        ∑ p ∈ adj ∪ sep, P.real (E p.1 ∩ E p.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hpairs_sub fun _ _ _ ↦ measureReal_nonneg
    have hinter := Finset.sum_union_inter (s₁ := adj) (s₂ := sep)
      (f := fun p : Fin (K + K) × Fin (K + K) ↦ P.real (E p.1 ∩ E p.2))
    have hnonneg : 0 ≤ ∑ p ∈ adj ∩ sep, P.real (E p.1 ∩ E p.2) :=
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    linarith only [hsub, hinter, hnonneg]
  have hadj_sum :
      ∑ p ∈ adj, P.real (E p.1 ∩ E p.2) ≤
        2 * M * adj_coeff * u ^ (2 / α - 2 / β) * gaussianQ u := by
    have hterm_adj : ∀ p ∈ adj, P.real (E p.1 ∩ E p.2) ≤ adj_coeff * S * gaussianQ u := by
      intro p hp
      have hp_eq : p.2.val = p.1.val + 1 := (Finset.mem_filter.mp hp).2
      have hI₁_eq : I p.1 = Set.Icc (aJ p.1) (aJ p.1 + Δ) := by
        dsimp [I, aJ, bJ]; congr 1; ring
      have hI₂_eq : I p.2 = Set.Icc (aJ p.1 + Δ) (aJ p.1 + 2 * Δ) := by
        have hp2 : (p.2.val : ℝ) = (p.1.val : ℝ) + 1 := by exact_mod_cast hp_eq
        dsimp [I, aJ, bJ]; congr 1 <;> [rw [hp2]; rw [hp2]] <;> ring
      have hI₁₂_sub : Set.Icc (aJ p.1) (aJ p.1 + 2 * Δ) ⊆ Set.Icc (-(2 * δ')) (2 * δ') := by
        intro τ hτ
        have ha1 : -(2 * δ') ≤ aJ p.1 := (hI_sub2 p.1 ⟨le_rfl, (haJ_lt p.1).le⟩).1
        have hb2 : aJ p.1 + 2 * Δ ≤ 2 * δ' := by
          have : aJ p.1 + 2 * Δ = bJ p.2 := by
            have hp2 : (p.2.val : ℝ) = (p.1.val : ℝ) + 1 := by exact_mod_cast hp_eq
            dsimp [aJ, bJ]; rw [hp2]; ring
          rw [this]
          exact (hI_sub2 p.2 ⟨(haJ_lt p.2).le, le_rfl⟩).2
        exact ⟨ha1.trans hτ.1, hτ.2.trans hb2⟩
      have hAE : E p.1 ∩ E p.2 ≤ᵐ[P]
          ({ω | u ≤ sSup ((Ytilde · ω) '' Set.Icc (aJ p.1) (aJ p.1 + Δ))} ∩
           {ω | u ≤ sSup ((Ytilde · ω) '' Set.Icc (aJ p.1 + Δ) (aJ p.1 + 2 * Δ))}) := by
        filter_upwards [hE_sub_Y p.1, hE_sub_Y p.2] with ω h1 h2 ⟨hE1, hE2⟩
        rw [← hI₁_eq, ← hI₂_eq]
        exact ⟨h1 hE1, h2 hE2⟩
      have hle_Y := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hAE)).trans
        (hadj_u (aJ p.1) hI₁₂_sub)
      refine hle_Y.trans_eq ?_
      dsimp [adj_coeff, c_hi, c_lo]
      field_simp [hS_pos.ne']
    have hadj_card : adj.card ≤ K + K := by
      have hinj : Set.InjOn (fun p : Fin (K + K) × Fin (K + K) ↦ p.1) adj := by
        intro p hp q hq heq
        have hp_eq := (Finset.mem_filter.mp hp).2
        have hq_eq := (Finset.mem_filter.mp hq).2
        ext
        · exact congrArg Fin.val heq
        · rw [hp_eq, hq_eq, congrArg Fin.val heq]
      calc adj.card = (adj.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (K + K))).card := Finset.card_le_univ _
        _ = K + K := Fintype.card_fin (K + K)
    have hadj_nn : 0 ≤ adj_coeff * S * gaussianQ u := by
      have hI01 : Set.Icc (aJ ⟨0, by omega⟩) (aJ ⟨0, by omega⟩ + 2 * Δ) ⊆
          Set.Icc (-(2 * δ')) (2 * δ') := by
        intro τ hτ
        have h0 := hI_sub2 ⟨0, by omega⟩
        have h1 := hI_sub2 ⟨1, by omega⟩
        have ha0 : aJ ⟨0, by omega⟩ + 2 * Δ = bJ ⟨1, by omega⟩ := by
          dsimp [aJ, bJ]; norm_num; ring
        have ha_mem := h0 ⟨le_rfl, (haJ_lt _).le⟩
        have hb_mem := h1 ⟨(haJ_lt _).le, le_rfl⟩
        exact ⟨ha_mem.1.trans hτ.1, hτ.2.trans (ha0 ▸ hb_mem.2)⟩
      have hp := (hadj_u (aJ ⟨0, by omega⟩) hI01).trans' measureReal_nonneg
      refine hp.trans_eq ?_
      dsimp [adj_coeff, c_hi, c_lo]; field_simp [hS_pos.ne']
    calc ∑ p ∈ adj, P.real (E p.1 ∩ E p.2)
        ≤ ∑ _p ∈ adj, adj_coeff * S * gaussianQ u := Finset.sum_le_sum hterm_adj
      _ = (adj.card : ℝ) * (adj_coeff * S * gaussianQ u) := by simp
      _ ≤ (K + K : ℝ) * (adj_coeff * S * gaussianQ u) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hadj_card) hadj_nn
      _ ≤ (2 * (M / S * u ^ (2 / α - 2 / β))) * (adj_coeff * S * gaussianQ u) :=
          mul_le_mul_of_nonneg_right (by linarith only [hK_le_pow]) hadj_nn
      _ = 2 * M * adj_coeff * u ^ (2 / α - 2 / β) * gaussianQ u := by
          field_simp [hS_pos.ne']
  have hsep_sum :
      ∑ p ∈ sep, P.real (E p.1 ∩ E p.2) ≤
        2 * M * sep_coeff * u ^ (2 / α - 2 / β) * gaussianQ u := by
    let φ_sep : Fin (K + K) × Fin (K + K) → Fin (K + K) × ℕ :=
      fun p ↦ (p.1, p.2.val - p.1.val - 2)
    have hφ_inj : Set.InjOn φ_sep sep := by
      intro p hp q hq heq
      have hp_le := (Finset.mem_filter.mp hp).2
      have hq_le := (Finset.mem_filter.mp hq).2
      have h1 : p.1 = q.1 := (Prod.ext_iff.mp heq).1
      have h2 : p.2.val - p.1.val - 2 = q.2.val - q.1.val - 2 := (Prod.ext_iff.mp heq).2
      ext
      · exact congrArg Fin.val h1
      · have h1v : p.1.val = q.1.val := congrArg Fin.val h1
        omega
    have hφ_sub : sep.image φ_sep ⊆ Finset.univ ×ˢ Finset.range (K + K) := by
      rintro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      rw [Finset.mem_product, Finset.mem_range]
      dsimp only [φ_sep]
      have hp2 : p.2.val < K + K := p.2.isLt
      exact ⟨Finset.mem_univ _, by omega⟩
    let term_sep : ℕ → ℝ := fun m ↦
      C_sep * (S + 1) ^ 2 * Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α) * gaussianQ u
    have hterm_sep : ∀ p ∈ sep, P.real (E p.1 ∩ E p.2) ≤ term_sep (p.2.val - p.1.val - 2) := by
      intro p hp
      have hp_le := (Finset.mem_filter.mp hp).2
      let k_sep : ℕ := p.2.val - p.1.val
      have hk_ge2 : 2 ≤ k_sep := by dsimp [k_sep]; omega
      have hk1_eq : (k_sep : ℝ) - 1 = ((p.2.val - p.1.val - 2 : ℕ) : ℝ) + 1 := by
        have : k_sep = (p.2.val - p.1.val - 2) + 2 := by omega
        rw [this, Nat.cast_add]; ring
      have hAE : E p.1 ∩ E p.2 ≤ᵐ[P]
          {ω | u ≤ sSup ((Ytilde · ω) '' I p.1) ∧ u ≤ sSup ((Ytilde · ω) '' I p.2)} := by
        filter_upwards [hE_sub_Y p.1, hE_sub_Y p.2] with ω h1 h2 ⟨hE1, hE2⟩
        exact ⟨h1 hE1, h2 hE2⟩
      have ha1 := hI_sub2 p.1 ⟨le_rfl, (haJ_lt p.1).le⟩
      have hb1 := hI_sub2 p.1 ⟨(haJ_lt p.1).le, le_rfl⟩
      have ha2 := hI_sub2 p.2 ⟨le_rfl, (haJ_lt p.2).le⟩
      have hb2 := hI_sub2 p.2 ⟨(haJ_lt p.2).le, le_rfl⟩
      have hsep_dist : ∀ s ∈ I p.1, ∀ t ∈ I p.2,
          ((k_sep : ℝ) - 1) * S * u ^ (-(2 / α)) ≤ |t - s| := fun s hs t ht ↦ by
        have hdiff_ge : ((k_sep : ℝ) - 1) * Δ ≤ t - s := by
          have hk_cast : (k_sep : ℝ) = (p.2.val : ℝ) - (p.1.val : ℝ) := by
            dsimp [k_sep]; rw [Nat.cast_sub (by omega)]
          have h1 : s ≤ bJ p.1 := hs.2
          have h2 : aJ p.2 ≤ t := ht.1
          have hb_a : aJ p.2 - bJ p.1 = ((k_sep : ℝ) - 1) * Δ := by
            dsimp [aJ, bJ]; rw [hk_cast]; ring
          linarith only [h1, h2, hb_a]
        have hΔ_eq : ((k_sep : ℝ) - 1) * S * u ^ (-(2 / α)) = ((k_sep : ℝ) - 1) * Δ := by
          dsimp [Δ]; ring
        exact (hΔ_eq ▸ hdiff_ge).trans (le_abs_self _)
      have hD_pos : 0 < ((k_sep : ℝ) - 1) * S := by
        have hk2 : (2 : ℝ) ≤ (k_sep : ℝ) := by exact_mod_cast hk_ge2
        exact mul_pos (by linarith only [hk2]) hS_pos
      have hbd := hsep_bd hYtilde_gp hYtilde_mean hYtilde_cont hYtilde_var hY_lb2 hY_ub2
        S (((k_sep : ℝ) - 1) * S) u (aJ p.1) (bJ p.1) (aJ p.2) (bJ p.2) hS_pos hD_pos hu_sep
        ha1 hb1 ha2 hb2 (haJ_lt p.1) (haJ_lt p.2)
        (le_of_eq (by dsimp [aJ, bJ, Δ]; ring)) (le_of_eq (by dsimp [aJ, bJ, Δ]; ring))
        hsep_dist
      have hle_Y := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hAE)).trans hbd
      dsimp only [term_sep]
      rw [show (1 / 2 : ℝ) / 4 = 1 / 8 by norm_num] at hle_Y
      rwa [hk1_eq] at hle_Y
    have hsum_img :
        ∑ p ∈ sep, term_sep (p.2.val - p.1.val - 2) =
          ∑ q ∈ sep.image φ_sep, term_sep q.2 := by
      rw [Finset.sum_image (fun p hp q hq heq ↦ hφ_inj hp hq heq)]
    have htsum_bound :
        ∑ m ∈ Finset.range (K + K), term_sep m ≤
          C_sep * (S + 1) ^ 2 *
            (∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α)) * gaussianQ u := by
      have hsum_exp := Summable.sum_le_tsum (Finset.range (K + K))
        (fun m _ ↦ Real.exp_nonneg _) (summable_exp_near_double_bound hα0 hS_pos)
      calc ∑ m ∈ Finset.range (K + K), term_sep m
          = (C_sep * (S + 1) ^ 2 * gaussianQ u) *
              ∑ m ∈ Finset.range (K + K), Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α) := by
              dsimp [term_sep]; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
        _ ≤ (C_sep * (S + 1) ^ 2 * gaussianQ u) *
              ∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α) :=
              mul_le_mul_of_nonneg_left hsum_exp (mul_nonneg (by positivity) (gaussianQ_nonneg u))
        _ = C_sep * (S + 1) ^ 2 *
              (∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α)) * gaussianQ u := by
              ring
    have hprod_sum :
        ∑ q ∈ (Finset.univ : Finset (Fin (K + K))) ×ˢ Finset.range (K + K), term_sep q.2 =
          (K + K : ℝ) * ∑ m ∈ Finset.range (K + K), term_sep m := by
      simp only [Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add]
    calc ∑ p ∈ sep, P.real (E p.1 ∩ E p.2)
        ≤ ∑ p ∈ sep, term_sep (p.2.val - p.1.val - 2) := Finset.sum_le_sum hterm_sep
      _ = ∑ q ∈ sep.image φ_sep, term_sep q.2 := hsum_img
      _ ≤ ∑ q ∈ (Finset.univ : Finset (Fin (K + K))) ×ˢ Finset.range (K + K), term_sep q.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun _ _ _ ↦ by
            dsimp [term_sep]; exact mul_nonneg (by positivity) (gaussianQ_nonneg u)
      _ = (K + K : ℝ) * ∑ m ∈ Finset.range (K + K), term_sep m := hprod_sum
      _ ≤ (2 * (M / S * u ^ (2 / α - 2 / β))) *
            (C_sep * (S + 1) ^ 2 *
              (∑' m : ℕ, Real.exp (-(1 / 8 : ℝ) * (((m : ℝ) + 1) * S) ^ α)) * gaussianQ u) :=
          mul_le_mul (by linarith only [hK_le_pow]) htsum_bound (Finset.sum_nonneg fun _ _ ↦ by
            dsimp [term_sep]; exact mul_nonneg (by positivity) (gaussianQ_nonneg u)) (by positivity)
      _ = 2 * M * sep_coeff * u ^ (2 / α - 2 / β) * gaussianQ u := by
          dsimp [sep_coeff]; field_simp [hS_pos.ne']
  have hcomb :
      main_fn u * (u ^ (2 / α - 2 / β) * gaussianQ u) ≤
        P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} := by
    have h1 : main_fn u * (u ^ (2 / α - 2 / β) * gaussianQ u) ≤
        ∑ j : Fin (K + K), P.real (E j) - ∑ p ∈ pairs, P.real (E p.1 ∩ E p.2) := by
      dsimp only [main_fn]
      have hid :
          (2 * ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * (f_exp * J_M - 2 * h_step)) -
              2 * M * adj_coeff - 2 * M * sep_coeff) *
            (u ^ (2 / α - 2 / β) * gaussianQ u) =
            2 * ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * (f_exp * J_M - 2 * h_step)) *
              u ^ (2 / α - 2 / β) * gaussianQ u -
            (2 * M * adj_coeff * u ^ (2 / α - 2 / β) * gaussianQ u +
              2 * M * sep_coeff * u ^ (2 / α - 2 / β) * gaussianQ u) := by ring
      change (2 * ((1 - η) * (1 + u⁻¹ ^ 2)⁻¹ * W_ratio * (f_exp * J_M - 2 * h_step)) -
          2 * M * adj_coeff - 2 * M * sep_coeff) *
        (u ^ (2 / α - 2 / β) * gaussianQ u) ≤ _
      rw [hid]
      linarith only [hsum_single, hpairs_split, hadj_sum, hsep_sum]
    exact h1.trans (hbonf.trans hiUnion_le)
  have hmain_pos : (1 - ε) * L_target ≤ main_fn u := hmain_u.le
  have hnn : 0 ≤ u ^ (2 / α - 2 / β) * gaussianQ u :=
    mul_nonneg (Real.rpow_nonneg hu_pos.le _) (gaussianQ_nonneg u)
  calc (1 - ε) * L_target * u ^ (2 / α - 2 / β) * gaussianQ u
      = ((1 - ε) * L_target) * (u ^ (2 / α - 2 / β) * gaussianQ u) := by ring
    _ ≤ main_fn u * (u ^ (2 / α - 2 / β) * gaussianQ u) := mul_le_mul_of_nonneg_right hmain_pos hnn
    _ ≤ P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} := hcomb

end VariancePeakLower

/-- **Piterbarg's non-stationary Gaussian tail asymptotic at an interior variance peak**
(V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*, Translations
of Mathematical Monographs, Vol. 148, Amer. Math. Soc. (1996), Theorem D.3, pp. 87–88; V. I.
Piterbarg, *Twenty Lectures About Gaussian Processes*, Atlantic Financial Press (2015), Theorem
10.1): let `X : ℝ → Ω → ℝ` be a centered Gaussian process on `(Ω, P)` with `P`-almost surely
continuous sample paths on `[a, b]`. Assume `a < t₀ < b`, `Var[X t₀; P] = 1`, `Var[X t; P] < 1` for
all `t ∈ [a, b] \ {t₀}`, `(1 - √(Var[X t; P])) / |t - t₀| ^ β → B > 0` as `t → t₀` (`t ≠ t₀`),
`(1 - cov[X s, X t; P] / (√(Var[X s; P]) * √(Var[X t; P]))) / |s - t| ^ α → A > 0` as
`(s, t) → (t₀, t₀)` (`s ≠ t`), `Var[X t - X s; P] ≤ G * |t - s| ^ γ` on `[a, b]` (`G, γ > 0`), and
`0 < α ≤ 2` with `α < β`. Then as `u → ∞`, `P.real {ω | u < sup_{t ∈ [a, b]} X t ω}` is
asymptotically equivalent to
`pickandsConst α * (2 * Gamma (1 / β + 1)) * (A ^ (1 / α) / B ^ (1 / β)) * u ^ (2 / α - 2 / β) *
gaussianQ u`. -/
theorem piterbarg_sup_tail_of_unique_variance_peak {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {a t₀ b α β A B G γ : ℝ}
    (hgp : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Set.Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc a b))
    (hat₀ : a < t₀) (ht₀b : t₀ < b)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hαβ : α < β)
    (hA : 0 < A) (hB : 0 < B) (hG : 0 < G) (hγ : 0 < γ)
    (hvar_peak : Var[X t₀; P] = 1)
    (hvar_lt : ∀ t ∈ Set.Icc a b, t ≠ t₀ → Var[X t; P] < 1)
    (hstd_asymp : Tendsto (fun t : ℝ ↦ (1 - √(Var[X t; P])) / |t - t₀| ^ β) (𝓝[≠] t₀) (𝓝 B))
    (hcorr_asymp : Tendsto
      (fun p : ℝ × ℝ ↦
        (1 - cov[X p.1, X p.2; P] / (√(Var[X p.1; P]) * √(Var[X p.2; P]))) / |p.1 - p.2| ^ α)
      ((𝓝 (t₀, t₀)) ⊓ 𝓟 {p : ℝ × ℝ | p.1 ≠ p.2}) (𝓝 A))
    (hinc_holder : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      Var[X t - X s; P] ≤ G * |t - s| ^ γ) :
    (fun u : ℝ ↦ P.real {ω | u < sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)}) ~[atTop]
      (fun u : ℝ ↦
        pickandsConst α * (2 * Real.Gamma (1 / β + 1)) *
          (A ^ (1 / α) / B ^ (1 / β)) * u ^ (2 / α - 2 / β) * gaussianQ u) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let L_target : ℝ :=
    pickandsConst α * (2 * Real.Gamma (1 / β + 1)) * (A ^ (1 / α) / B ^ (1 / β))
  have hβ0 : 0 < β := hα0.trans hαβ
  have hpick_pos : 0 < pickandsConst α := pickandsConst_pos hα0 hα2
  have hgam_pos : 0 < Real.Gamma (1 / β + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hL_pos : 0 < L_target := by dsimp [L_target]; positivity
  let g : ℝ → ℝ := fun u ↦ L_target * u ^ (2 / α - 2 / β) * gaussianQ u
  have hg_pos : ∀ u > 0, 0 < g u := fun u hu ↦
    mul_pos (mul_pos hL_pos (Real.rpow_pos_of_pos hu _)) (gaussianQ_pos u)
  have hle_tendsto :
      Tendsto (fun u : ℝ ↦ P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} / g u)
        atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (1 / 2)
    have hε'0 : 0 < ε' := lt_min (half_pos hε) (by norm_num)
    have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hup := piterbarg_peak_upper_bound hgp hmean hcont hat₀ ht₀b hα0 hα2 hαβ hA hB hG hγ
      hvar_peak hvar_lt hstd_asymp hcorr_asymp hinc_holder hε'0
    have hlo := piterbarg_peak_lower_bound hgp hmean hcont hat₀ ht₀b hα0 hα2 hαβ hA hB hG hγ
      hvar_peak hstd_asymp hcorr_asymp hinc_holder hε'0 hε'1
    obtain ⟨u₀, hu₀⟩ := eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and (hup.and hlo))
    refine ⟨u₀, fun u hu ↦ ?_⟩
    obtain ⟨hu_pos, hup_u, hlo_u⟩ := hu₀ u hu
    have hgu_pos : 0 < g u := hg_pos u hu_pos
    have hdiv_le : P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} / g u ≤ 1 + ε' := by
      have h1 : (1 + ε') * L_target * u ^ (2 / α - 2 / β) * gaussianQ u = (1 + ε') * g u := by
        dsimp [g]; ring
      exact (div_le_iff₀ hgu_pos).mpr (hup_u.trans_eq h1)
    have hdiv_ge : 1 - ε' ≤ P.real {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} / g u := by
      have h2 : (1 - ε') * g u = (1 - ε') * L_target * u ^ (2 / α - 2 / β) * gaussianQ u := by
        dsimp [g]; ring
      exact (le_div_iff₀ hgu_pos).mpr (h2.trans_le hlo_u)
    rw [Real.dist_eq, abs_lt]
    have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith only [hdiv_ge, hε'_le, hε], by linarith only [hdiv_le, hε'_le, hε]⟩
  let φ : ℝ → ℝ := fun u ↦ u + u⁻¹ ^ 2
  have hφ_atTop : Tendsto φ atTop atTop :=
    tendsto_atTop_mono (fun u : ℝ ↦ le_add_of_nonneg_right (sq_nonneg u⁻¹)) tendsto_id
  have hg_shift_tendsto : Tendsto (fun u : ℝ ↦ g (φ u) / g u) atTop (𝓝 1) := by
    have hrpow_shift :
        Tendsto (fun u : ℝ ↦ (φ u) ^ (2 / α - 2 / β) / u ^ (2 / α - 2 / β)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun u : ℝ ↦ (1 + u⁻¹ ^ 3) ^ (2 / α - 2 / β)) atTop
          (𝓝 (1 ^ (2 / α - 2 / β))) := by
        simpa only [zero_pow (by norm_num : 3 ≠ 0), add_zero] using
          ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.pow 3)).rpow_const
            (Or.inl (by norm_num)))
      rw [Real.one_rpow] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hφ_pos : 0 < φ u := by dsimp [φ]; positivity
      have hrat : φ u / u = 1 + u⁻¹ ^ 3 := by dsimp [φ]; field_simp [hu.ne']
      rw [← Real.div_rpow hφ_pos.le hu.le, hrat]
    have hprod := hrpow_shift.mul gaussianQ_add_inv_sq_ratio_tendsto_one
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp [g, φ]
    field_simp [hL_pos.ne', (Real.rpow_pos_of_pos hu _).ne', (gaussianQ_pos u).ne']
  have hshift_tendsto :
      Tendsto (fun u : ℝ ↦ P.real {ω | φ u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} / g u)
        atTop (𝓝 1) := by
    have hprod := (hle_tendsto.comp hφ_atTop).mul hg_shift_tendsto
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hφ_pos : 0 < φ u := by dsimp [φ]; positivity
    have hgφ_ne : g (φ u) ≠ 0 := (hg_pos (φ u) hφ_pos).ne'
    dsimp only [Function.comp_apply]
    field_simp [hgφ_ne]
  have hlt_tendsto :
      Tendsto (fun u : ℝ ↦ P.real {ω | u < sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} / g u)
        atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hshift_tendsto hle_tendsto ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hsub :
          {ω | φ u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} ⊆
            {ω | u < sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} := fun ω hω ↦
        Set.mem_ofPred_eq.mpr
          ((lt_add_of_pos_right u (sq_pos_of_pos (inv_pos.mpr hu))).trans_le
            (Set.mem_ofPred_eq.mp hω))
      exact div_le_div_of_nonneg_right
        (measureReal_mono hsub (measure_ne_top P _)) (hg_pos u hu).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hsub :
          {ω | u < sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} ⊆
            {ω | u ≤ sSup ((fun t : ℝ ↦ X t ω) '' Set.Icc a b)} := fun ω hω ↦
        Set.mem_ofPred_eq.mpr (Set.mem_ofPred_eq.mp hω).le
      exact div_le_div_of_nonneg_right
        (measureReal_mono hsub (measure_ne_top P _)) (hg_pos u hu).le
  exact isEquivalent_of_tendsto_one hlt_tendsto

end ProbabilityTheory
