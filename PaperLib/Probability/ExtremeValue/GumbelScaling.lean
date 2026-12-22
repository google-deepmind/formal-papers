module

public import PaperLib.Probability.ExtremeValue.VonMises
public import TauCeti.Probability.Distributions.Chi.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Gumbel Auxiliary Scaling, Self-Neglecting Scales, and Rapid Variation

Quantitative scaling theory for distributions in the Gumbel maximum domain of attraction with
infinite right endpoint (`rightEndpoint μ = ⊤`) satisfying de Haan's auxiliary tail condition
`HasDeHaanAuxiliaryTail μ h`.

## Main declarations

* `ProbabilityTheory.hasDeHaanAuxiliaryTail_atTop_iff`,
  `ProbabilityTheory.survivalFun_pos_of_rightEndpoint_eq_top`,
  `ProbabilityTheory.tendsto_add_mul_scale_atTop`,
  `ProbabilityTheory.hasDeHaanAuxiliaryTail_congr_scale`,
  `ProbabilityTheory.hasDeHaanAuxiliaryTail_of_tendsto_survivalFun_div`,
  `ProbabilityTheory.hasDeHaanAuxiliaryTail_of_tendsto_mul_survivalFun`.
* `ProbabilityTheory.tendstoUniformlyOn_survivalFun_shift_div`,
  `ProbabilityTheory.tendstoUniformlyOn_scale_shift_div_one`,
  `ProbabilityTheory.tendsto_scale_shift_div_one`.
* `ProbabilityTheory.tendsto_scale_div_id_zero`,
  `ProbabilityTheory.tendsto_id_div_scale_atTop`,
  `ProbabilityTheory.tendsto_mul_inv_scale_atTop`.
* `ProbabilityTheory.eventually_survivalFun_shift_div_le_rpow`,
  `ProbabilityTheory.eventually_survivalFun_shift_div_le_pow`,
  `ProbabilityTheory.tendsto_rpow_mul_survivalFun_mul_div_zero`,
  `ProbabilityTheory.tendsto_rpow_id_div_scale_mul_survivalFun_zero`.
* `ProbabilityTheory.integrableOn_survivalFun_Ioi_of_hasDeHaanAuxiliaryTail`,
  `ProbabilityTheory.tendsto_meanResidualLife_div_scale_one`,
  `ProbabilityTheory.hasDeHaanAuxiliaryTail_meanResidualLife`,
  `ProbabilityTheory.exists_auxiliary_measure_hasDeHaanAuxiliaryTail`.
* `ProbabilityTheory.tendsto_survivalFun_chiMeasure`,
  `ProbabilityTheory.rightEndpoint_chiMeasure`,
  `ProbabilityTheory.hasDeHaanAuxiliaryTail_chiMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_chiMeasure`.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Infinite-Endpoint Characterization, Scale Congruence, and Tail Transfer -/

/-- When `rightEndpoint μ = ⊤`, `HasDeHaanAuxiliaryTail μ h` unfolds to eventual positivity of `h`
and exponential survival-ratio limits along `atTop`. -/
theorem hasDeHaanAuxiliaryTail_atTop_iff {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) :
    HasDeHaanAuxiliaryTail μ h ↔
      (∀ᶠ t in atTop, 0 < h t) ∧
        ∀ y : ℝ, Tendsto (fun t ↦ survivalFun μ (t + y * h t) / survivalFun μ t)
          atTop (𝓝 (exp (-y))) := by
  rw [hasDeHaanAuxiliaryTail_iff, rightEndpointLeftFilter_of_eq_top htop]

/-- A measure with infinite right endpoint has strictly positive survival probability everywhere. -/
theorem survivalFun_pos_of_rightEndpoint_eq_top {μ : Measure ℝ}
    (htop : rightEndpoint μ = ⊤) (t : ℝ) : 0 < survivalFun μ t :=
  survivalFun_pos_iff_cdf_lt_one.mpr ((rightEndpoint_eq_top_iff μ).mp htop t)

/-- For `rightEndpoint μ = ⊤` and `HasDeHaanAuxiliaryTail μ h`, every shifted point `t + y * h t`
diverges to `+∞` as `t → +∞`. -/
theorem tendsto_add_mul_scale_atTop {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) (y : ℝ) :
    Tendsto (fun t ↦ t + y * h t) atTop atTop := by
  obtain ⟨_, hlim⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  refine tendsto_atTop.mpr fun M ↦ ?_
  have hSM : 0 < survivalFun μ M := survivalFun_pos_of_rightEndpoint_eq_top htop M
  have hB : 0 < exp (-y) + 1 := by positivity
  filter_upwards [(hlim y).eventually (Iio_mem_nhds (lt_add_one (exp (-y)))),
    (tendsto_survivalFun_atTop μ).eventually (Iio_mem_nhds (div_pos hSM hB))] with t hrat hSt
  have hlt : survivalFun μ (t + y * h t) < survivalFun μ M :=
    ((div_lt_iff₀ (survivalFun_pos_of_rightEndpoint_eq_top htop t)).mp hrat).trans
      ((lt_div_iff₀' hB).mp hSt)
  by_contra! hle
  exact hlt.not_ge (antitone_survivalFun μ hle.le)

/-- `HasDeHaanAuxiliaryTail` is invariant under asymptotically equivalent auxiliary scales:
if `h' t / h t → 1` along `rightEndpointLeftFilter μ`, then `HasDeHaanAuxiliaryTail μ h'`. -/
theorem hasDeHaanAuxiliaryTail_congr_scale {μ : Measure ℝ} {h h' : ℝ → ℝ}
    (hh : HasDeHaanAuxiliaryTail μ h)
    (hrat : Tendsto (fun t ↦ h' t / h t) (rightEndpointLeftFilter μ) (𝓝 1)) :
    HasDeHaanAuxiliaryTail μ h' := by
  obtain ⟨hh_pos, hlim⟩ := hasDeHaanAuxiliaryTail_iff.mp hh
  have hh'_pos : ∀ᶠ t in rightEndpointLeftFilter μ, 0 < h' t := by
    filter_upwards [hh_pos, hrat.eventually (Ioi_mem_nhds zero_lt_one)] with t ht hq
    simpa [div_mul_cancel₀ _ ht.ne'] using mul_pos hq ht
  refine hasDeHaanAuxiliaryTail_iff.mpr
    ⟨hh'_pos, fun y ↦ tendsto_order.2 ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (((continuous_exp.comp continuous_neg).continuousAt (x := y)).eventually (Ioi_mem_nhds hc))
    have hcp : c < exp (-(y + δ / 2)) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have hprod : Tendsto (fun t ↦ y * (h' t / h t)) (rightEndpointLeftFilter μ) (𝓝 y) := by
      simpa using tendsto_const_nhds.mul hrat
    filter_upwards [hh_pos, eventually_cdf_lt_one_rightEndpointLeftFilter μ,
      hprod.eventually (Iio_mem_nhds (show y < y + δ / 2 by linarith)),
      (hlim (y + δ / 2)).eventually (Ioi_mem_nhds hcp)] with t hht hcdf hyle hlow
    have harg : t + y * h' t ≤ t + (y + δ / 2) * h t := by
      have hm := mul_le_mul_of_nonneg_right hyle.le hht.le
      rw [mul_assoc, div_mul_cancel₀ _ hht.ne'] at hm; linarith
    exact hlow.trans_le (div_le_div_of_nonneg_right (antitone_survivalFun μ harg)
      (survivalFun_pos_iff_cdf_lt_one.mpr hcdf).le)
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (((continuous_exp.comp continuous_neg).continuousAt (x := y)).eventually (Iio_mem_nhds hd))
    have hdm : exp (-(y - δ / 2)) < d := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have hprod : Tendsto (fun t ↦ y * (h' t / h t)) (rightEndpointLeftFilter μ) (𝓝 y) := by
      simpa using tendsto_const_nhds.mul hrat
    filter_upwards [hh_pos, eventually_cdf_lt_one_rightEndpointLeftFilter μ,
      hprod.eventually (Ioi_mem_nhds (show y - δ / 2 < y by linarith)),
      (hlim (y - δ / 2)).eventually (Iio_mem_nhds hdm)] with t hht hcdf hyge hhi
    have harg : t + (y - δ / 2) * h t ≤ t + y * h' t := by
      have hm := mul_le_mul_of_nonneg_right hyge.le hht.le
      rw [mul_assoc, div_mul_cancel₀ _ hht.ne'] at hm; linarith
    exact (div_le_div_of_nonneg_right (antitone_survivalFun μ harg)
      (survivalFun_pos_iff_cdf_lt_one.mpr hcdf).le).trans_lt hhi

private lemma rightEndpoint_eq_top_of_tendsto_div_pos {ν : Measure ℝ} {g : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hg_pos : ∀ᶠ t in atTop, 0 < g t)
    (hdiv : Tendsto (fun t ↦ survivalFun ν t / g t) atTop (𝓝 c)) :
    rightEndpoint ν = ⊤ := by
  rw [rightEndpoint_eq_top_iff]; intro x
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hdiv.eventually (Ioi_mem_nhds (half_lt_self hc))).and hg_pos)
  set t := max x T
  obtain ⟨hq, hgt⟩ := hT t (le_max_right x T)
  have hνt : 0 < survivalFun ν t := by linarith [(lt_div_iff₀ hgt).mp hq, mul_pos (half_pos hc) hgt]
  exact survivalFun_pos_iff_cdf_lt_one.mp (hνt.trans_le (antitone_survivalFun ν (le_max_left x T)))

/-- Transfer of infinite right endpoint and `HasDeHaanAuxiliaryTail` under multiplication by a
shift-invariant positive prefactor: if `survivalFun ν u / (a u * survivalFun μ u) → c > 0` with
`a u > 0` eventually and `a (u + y * h u) / a u → 1` for every `y`, then `rightEndpoint ν = ⊤`
and `HasDeHaanAuxiliaryTail ν h`. -/
theorem hasDeHaanAuxiliaryTail_of_tendsto_mul_survivalFun {μ ν : Measure ℝ} {h a : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h)
    (ha_pos : ∀ᶠ u in atTop, 0 < a u)
    (ha_shift : ∀ y : ℝ, Tendsto (fun u ↦ a (u + y * h u) / a u) atTop (𝓝 1))
    (hdiv : Tendsto (fun u ↦ survivalFun ν u / (a u * survivalFun μ u)) atTop (𝓝 c)) :
    rightEndpoint ν = ⊤ ∧ HasDeHaanAuxiliaryTail ν h := by
  have htop_ν : rightEndpoint ν = ⊤ := rightEndpoint_eq_top_of_tendsto_div_pos hc
    (ha_pos.mono fun u hau ↦ mul_pos hau (survivalFun_pos_of_rightEndpoint_eq_top htop u)) hdiv
  obtain ⟨hh_pos, hlim⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  refine ⟨htop_ν, (hasDeHaanAuxiliaryTail_atTop_iff htop_ν).mpr ⟨hh_pos, fun y ↦ ?_⟩⟩
  have hshift := tendsto_add_mul_scale_atTop htop hh y
  have hcomb := (((hdiv.comp hshift).mul ((ha_shift y).mul (hlim y))).div hdiv hc.ne')
  rw [one_mul, mul_div_cancel_left₀ _ hc.ne'] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [ha_pos, hshift.eventually ha_pos] with u hau hauy
  dsimp only [Pi.div_apply, Function.comp_apply]
  field_simp [hau.ne', hauy.ne', (survivalFun_pos_of_rightEndpoint_eq_top htop u).ne',
    (survivalFun_pos_of_rightEndpoint_eq_top htop (u + y * h u)).ne',
    (survivalFun_pos_of_rightEndpoint_eq_top htop_ν u).ne']

/-- Tail-equivalence transfer of infinite right endpoint and `HasDeHaanAuxiliaryTail`: if
`survivalFun ν t / survivalFun μ t → c > 0` as `t → +∞`, then `rightEndpoint ν = ⊤` and
`HasDeHaanAuxiliaryTail ν h`. -/
theorem hasDeHaanAuxiliaryTail_of_tendsto_survivalFun_div {μ ν : Measure ℝ} {h : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h)
    (hdiv : Tendsto (fun t ↦ survivalFun ν t / survivalFun μ t) atTop (𝓝 c)) :
    rightEndpoint ν = ⊤ ∧ HasDeHaanAuxiliaryTail ν h :=
  hasDeHaanAuxiliaryTail_of_tendsto_mul_survivalFun (a := fun _ ↦ 1) hc htop hh
    (Eventually.of_forall fun _ ↦ one_pos) (fun _ ↦ by simp)
    (by simpa using hdiv)

/-! ### 2. Locally Uniform Convergence and the Self-Neglecting Property -/

/-- Locally uniform convergence of the de Haan tail ratio: for every `M ≥ 0`,
`survivalFun μ (t + y * h t) / survivalFun μ t → exp (-y)` uniformly for `y ∈ [-M, M]`. -/
theorem tendstoUniformlyOn_survivalFun_shift_div {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) {M : ℝ} (hM : 0 ≤ M) :
    TendstoUniformlyOn (fun t y ↦ survivalFun μ (t + y * h t) / survivalFun μ t)
      (fun y ↦ exp (-y)) atTop (Icc (-M) M) := by
  obtain ⟨hh_pos, hlim⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * M * exp M / ε)
  set n : ℕ := max N 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  let step : ℝ := 2 * M / n
  have hstep_nn : 0 ≤ step := div_nonneg (by linarith) hn_pos.le
  have hstep_small : exp M * step < ε / 2 := by
    have h2 : 4 * M * exp M < n * ε :=
      (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast le_max_left N 1))
    dsimp only [step]; rw [mul_div_assoc', div_lt_iff₀ hn_pos]; linarith
  let grid : Fin (n + 1) → ℝ := fun k ↦ -M + (k : ℝ) * step
  have hgrid_ev : ∀ᶠ t in atTop, ∀ k : Fin (n + 1),
      |survivalFun μ (t + grid k * h t) / survivalFun μ t - exp (-grid k)| < ε / 2 := by
    rw [eventually_all]; intro k
    filter_upwards [(hlim (grid k)).eventually (Metric.ball_mem_nhds (exp (-grid k)) (half_pos hε))]
      with t ht using by simpa [Real.dist_eq] using ht
  filter_upwards [hh_pos, hgrid_ev] with t hht hgrid y hy
  have hSt_pos := survivalFun_pos_of_rightEndpoint_eq_top htop t
  have hex_k : ∃ k : Fin n, grid k.castSucc ≤ y ∧ y ≤ grid k.succ := by
    rcases hM.eq_or_lt with rfl | hM_pos
    · refine ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)⟩, ?_, ?_⟩ <;>
        simp [grid, step] at hy ⊢ <;> linarith
    · have hstep_pos : 0 < step := div_pos (by linarith) hn_pos
      let j : ℕ := min (n - 1) ⌊(y + M) / step⌋₊
      have hj_lt : j < n := lt_of_le_of_lt (min_le_left _ _)
        (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) Nat.zero_lt_one)
      refine ⟨⟨j, hj_lt⟩, ?_, ?_⟩
      · have hj_le : (j : ℝ) ≤ (y + M) / step := le_trans (by exact_mod_cast min_le_right _ _)
          (Nat.floor_le (div_nonneg (by linarith [hy.1]) hstep_pos.le))
        dsimp only [grid]; rw [Fin.val_castSucc]; linarith [(le_div_iff₀ hstep_pos).mp hj_le]
      · dsimp only [grid]; rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        rcases le_total (n - 1) ⌊(y + M) / step⌋₊ with hcap | hnocap
        · have hadd : (j : ℝ) + 1 = n := by
            dsimp only [j]
            rw [min_eq_left hcap, Nat.cast_sub (le_max_right N 1), Nat.cast_one]; ring
          rw [hadd, show (n : ℝ) * step = 2 * M by dsimp only [step]; field_simp [hn_pos.ne']]
          linarith [hy.2]
        · rw [show (j : ℝ) = ⌊(y + M) / step⌋₊ by dsimp only [j]; rw [min_eq_right hnocap]]
          linarith [(div_lt_iff₀ hstep_pos).mp (Nat.lt_floor_add_one ((y + M) / step))]
  obtain ⟨k, hkl, hku⟩ := hex_k
  have hexp_gap : exp (-grid k.castSucc) - exp (-grid k.succ) < ε / 2 := by
    have hdiff : grid k.succ - grid k.castSucc = step := by
      simp only [grid, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    have h1 : exp (-grid k.castSucc) - exp (-grid k.succ) =
        exp (-grid k.castSucc) * (1 - exp (-step)) := by
      rw [mul_sub, mul_one, ← exp_add, show -grid k.castSucc + -step = -grid k.succ by linarith]
    have h3 : exp (-grid k.castSucc) ≤ exp M := exp_le_exp.mpr <| by
      dsimp only [grid]; linarith [mul_nonneg (Nat.cast_nonneg (k.castSucc : ℕ)) hstep_nn]
    rw [h1]
    exact (mul_le_mul h3 (by linarith [add_one_le_exp (-step)])
      (by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hstep_nn)]) (exp_pos M).le).trans_lt
      hstep_small
  have hS_lo := div_le_div_of_nonneg_right (antitone_survivalFun μ
    (by nlinarith : t + y * h t ≤ t + grid k.succ * h t)) hSt_pos.le
  have hS_hi := div_le_div_of_nonneg_right (antitone_survivalFun μ
    (by nlinarith : t + grid k.castSucc * h t ≤ t + y * h t)) hSt_pos.le
  have he_lo : exp (-grid k.succ) ≤ exp (-y) := exp_le_exp.mpr (neg_le_neg hku)
  have he_hi : exp (-y) ≤ exp (-grid k.castSucc) := exp_le_exp.mpr (neg_le_neg hkl)
  have hk_lo := abs_lt.mp (hgrid k.castSucc); have hk_hi := abs_lt.mp (hgrid k.succ)
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Uniform self-neglecting property of a de Haan auxiliary scale function: for every `M ≥ 0`,
`h (t + x * h t) / h t → 1` uniformly for `x ∈ [-M, M]` as `t → +∞`. -/
theorem tendstoUniformlyOn_scale_shift_div_one {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) {M : ℝ} (hM : 0 ≤ M) :
    TendstoUniformlyOn (fun t x ↦ h (t + x * h t) / h t) (fun _ ↦ 1) atTop (Icc (-M) M) := by
  obtain ⟨hh_pos, hlim⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) one_half_pos
  have hδ_lt : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hgap_hi : exp (-(1 + δ)) < exp (-1) := exp_lt_exp.mpr (by linarith)
  have hgap_lo : exp (-1) < exp (-(1 - δ)) := exp_lt_exp.mpr (by linarith)
  let γ : ℝ := min ((exp (-1) - exp (-(1 + δ))) / 4) ((exp (-(1 - δ)) - exp (-1)) / 4)
  have hγ_pos : 0 < γ := lt_min (by linarith) (by linarith)
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((hlim 1).eventually (Metric.ball_mem_nhds (exp (-1)) hγ_pos))
  let η : ℝ := min (exp (-M) / 2) (γ * exp (-M) / (2 * (exp (M + 2) + 1)))
  have hunif := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_survivalFun_shift_div htop hh (by linarith : 0 ≤ M + 2))) η
    (lt_min (by positivity) (by positivity))
  have hshift_lo := (tendsto_add_mul_scale_atTop htop hh (-M)).eventually (eventually_ge_atTop U)
  filter_upwards [hh_pos, hunif, hshift_lo] with t hht hball hlow x hx
  have hSt_pos := survivalFun_pos_of_rightEndpoint_eq_top htop t
  have hU_tx : |survivalFun μ (t + x * h t + 1 * h (t + x * h t)) /
      survivalFun μ (t + x * h t) - exp (-1)| < γ := by
    simpa [Real.dist_eq] using hU (t + x * h t) (hlow.trans (by nlinarith [hx.1]))
  have hratio_near : ∀ a ∈ Icc (0 : ℝ) 2,
      |survivalFun μ (t + (x + a) * h t) / survivalFun μ (t + x * h t) - exp (-a)| < γ := by
    intro a ha
    set r1 := survivalFun μ (t + x * h t) / survivalFun μ t
    set r2 := survivalFun μ (t + (x + a) * h t) / survivalFun μ t
    have hr1_err : |exp (-x) - r1| < η := by
      simpa [Real.dist_eq] using hball x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hr2_err : |exp (-(x + a)) - r2| < η := by
      simpa [Real.dist_eq] using hball (x + a) ⟨by linarith [hx.1, ha.1], by linarith [hx.2, ha.2]⟩
    have hex_ge : exp (-M) ≤ exp (-x) := exp_le_exp.mpr (by linarith [hx.2])
    have hr1_lo : exp (-M) / 2 < r1 := by
      linarith [(abs_lt.mp hr1_err).2, min_le_left (exp (-M) / 2)
        (γ * exp (-M) / (2 * (exp (M + 2) + 1)))]
    have hr1_pos : 0 < r1 := lt_trans (by positivity) hr1_lo
    have hquot_eq : survivalFun μ (t + (x + a) * h t) / survivalFun μ (t + x * h t) = r2 / r1 := by
      dsimp only [r1, r2]; field_simp [hSt_pos.ne']
    rw [hquot_eq, show r2 / r1 - exp (-a) =
        ((r2 - exp (-(x + a))) + exp (-a) * (exp (-x) - r1)) / r1 by
          rw [show exp (-(x + a)) = exp (-a) * exp (-x) by rw [← exp_add]; congr 1; ring]
          field_simp [hr1_pos.ne']; ring,
      abs_div, abs_of_pos hr1_pos, div_lt_iff₀ hr1_pos]
    have hea_le : exp (-a) ≤ exp (M + 2) := exp_le_exp.mpr (by linarith [ha.1, hM])
    have hnum_le : |(r2 - exp (-(x + a))) + exp (-a) * (exp (-x) - r1)| ≤
        |r2 - exp (-(x + a))| + exp (-a) * |exp (-x) - r1| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (exp_pos _)])
    rw [abs_sub_comm] at hr2_err
    have hnum_lt : |r2 - exp (-(x + a))| + exp (-a) * |exp (-x) - r1| <
        (1 + exp (M + 2)) * η := by nlinarith [abs_nonneg (exp (-x) - r1), exp_pos (-a)]
    have hη_bound : (1 + exp (M + 2)) * η ≤ γ * (exp (-M) / 2) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [show exp (M + 2) + 1 ≠ 0 by positivity]; ring)
    exact hnum_le.trans_lt (hnum_lt.trans_le (hη_bound.trans (by nlinarith)))
  have hS_tx := survivalFun_pos_of_rightEndpoint_eq_top htop (t + x * h t)
  have hup : h (t + x * h t) / h t < 1 + δ := by
    by_contra! hge
    have hle := div_le_div_of_nonneg_right (antitone_survivalFun μ
      (by linarith [(le_div_iff₀ hht).mp hge] :
        t + (x + (1 + δ)) * h t ≤ t + x * h t + 1 * h (t + x * h t))) hS_tx.le
    have h1 := (abs_lt.mp hU_tx).1
    have h2 := (abs_lt.mp (hratio_near (1 + δ) ⟨by linarith, by linarith⟩)).2
    linarith [min_le_left ((exp (-1) - exp (-(1 + δ))) / 4) ((exp (-(1 - δ)) - exp (-1)) / 4)]
  have hlo : 1 - δ < h (t + x * h t) / h t := by
    by_contra! hle'
    have hle := div_le_div_of_nonneg_right (antitone_survivalFun μ
      (by linarith [(div_le_iff₀ hht).mp hle'] :
        t + x * h t + 1 * h (t + x * h t) ≤ t + (x + (1 - δ)) * h t)) hS_tx.le
    have h1 := (abs_lt.mp hU_tx).2
    have h2 := (abs_lt.mp (hratio_near (1 - δ) ⟨by linarith, by linarith⟩)).1
    linarith [min_le_right ((exp (-1) - exp (-(1 + δ))) / 4) ((exp (-(1 - δ)) - exp (-1)) / 4)]
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Pointwise self-neglecting property of a de Haan auxiliary scale function: for every `x : ℝ`,
`h (t + x * h t) / h t → 1` as `t → +∞`. -/
theorem tendsto_scale_shift_div_one {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) (x : ℝ) :
    Tendsto (fun t ↦ h (t + x * h t) / h t) atTop (𝓝 1) :=
  (tendstoUniformlyOn_scale_shift_div_one htop hh (abs_nonneg x)).tendsto_at
    ⟨neg_abs_le x, le_abs_self x⟩

/-! ### 3. Discrete Step Iteration, Sublinearity, and Potter / Resnick Bounds -/

private def scaleStepSeq (h : ℝ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => scaleStepSeq h x k + h (scaleStepSeq h x k)

private lemma exists_step_threshold {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h)
    {q δ : ℝ} (hq : exp (-1) < q) (hδ : 0 < δ) :
    ∃ T ≥ (1 : ℝ), (∀ u ≥ T, 0 < h u) ∧
      (∀ u ≥ T, survivalFun μ (u + h u) / survivalFun μ u ≤ q) ∧
      (∀ u ≥ T, ∀ y ∈ Icc (0 : ℝ) 1,
        1 - δ ≤ h (u + y * h u) / h u ∧ h (u + y * h u) / h u ≤ 1 + δ) := by
  obtain ⟨hh_pos, hlim⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  have hunif := (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_scale_shift_div_one htop hh zero_le_one)) δ hδ
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp
    (hh_pos.and (((hlim 1).eventually (Iio_mem_nhds hq)).and hunif))
  refine ⟨max T0 1, le_max_right T0 1,
    fun u hu ↦ (hT0 u ((le_max_left T0 1).trans hu)).1,
    fun u hu ↦ by simpa [one_mul] using (hT0 u ((le_max_left T0 1).trans hu)).2.1.le,
    fun u hu y hy ↦ ?_⟩
  have hb := (hT0 u ((le_max_left T0 1).trans hu)).2.2 y ⟨by linarith [hy.1], hy.2⟩
  rw [Real.dist_eq, abs_lt] at hb; exact ⟨by linarith, by linarith⟩

private lemma scaleStepSeq_properties {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) {T q a b x : ℝ}
    (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hh_pos : ∀ u ≥ T, 0 < h u)
    (hS_step : ∀ u ≥ T, survivalFun μ (u + h u) / survivalFun μ u ≤ q)
    (hscale : ∀ u ≥ T, ∀ y ∈ Icc (0 : ℝ) 1,
      a ≤ h (u + y * h u) / h u ∧ h (u + y * h u) / h u ≤ b)
    (hx : T ≤ x) :
    let u := scaleStepSeq h x
    (∀ k, T ≤ u k) ∧ (∀ k, 0 < h (u k)) ∧ StrictMono u ∧
    (∀ k, survivalFun μ (u k) ≤ q ^ k * survivalFun μ x) ∧
    (∀ k, a ^ k * h x ≤ h (u k) ∧ h (u k) ≤ b ^ k * h x) ∧
    Tendsto u atTop atTop ∧
    (∀ t ≥ x, ∃ k : ℕ, u k ≤ t ∧ t < u (k + 1) ∧
      a * h (u k) ≤ h t ∧ h t ≤ b * h (u k)) := by
  intro u
  have hT : ∀ k, T ≤ u k := fun k ↦ by
    induction k with
    | zero => exact hx
    | succ k ih => exact ih.trans (le_add_of_nonneg_right (hh_pos (u k) ih).le)
  have hpos : ∀ k, 0 < h (u k) := fun k ↦ hh_pos (u k) (hT k)
  have hstrict : StrictMono u := strictMono_nat_of_lt_succ fun k ↦ lt_add_of_pos_right _ (hpos k)
  have hS_pow : ∀ k, survivalFun μ (u k) ≤ q ^ k * survivalFun μ x := fun k ↦ by
    induction k with
    | zero => simp [u, scaleStepSeq]
    | succ k ih =>
      calc survivalFun μ (u (k + 1))
          ≤ q * survivalFun μ (u k) :=
            (div_le_iff₀ (survivalFun_pos_of_rightEndpoint_eq_top htop (u k))).mp
              (hS_step (u k) (hT k))
        _ ≤ q * (q ^ k * survivalFun μ x) := mul_le_mul_of_nonneg_left ih hq.le
        _ = q ^ (k + 1) * survivalFun μ x := by rw [pow_succ']; ring
  have hscale_pow : ∀ k, a ^ k * h x ≤ h (u k) ∧ h (u k) ≤ b ^ k * h x := fun k ↦ by
    induction k with
    | zero => simp [u, scaleStepSeq]
    | succ k ih =>
      have h1 := hscale (u k) (hT k) 1 ⟨zero_le_one, le_rfl⟩; rw [one_mul] at h1
      exact ⟨by calc a ^ (k + 1) * h x = a * (a ^ k * h x) := by rw [pow_succ']; ring
          _ ≤ a * h (u k) := mul_le_mul_of_nonneg_left ih.1 ha.le
          _ ≤ h (u (k + 1)) := (le_div_iff₀ (hpos k)).mp h1.1,
        by calc h (u (k + 1)) ≤ b * h (u k) := (div_le_iff₀ (hpos k)).mp h1.2
          _ ≤ b * (b ^ k * h x) := mul_le_mul_of_nonneg_left ih.2 hb.le
          _ = b ^ (k + 1) * h x := by rw [pow_succ']; ring⟩
  have htop_u : Tendsto u atTop atTop := by
    refine tendsto_atTop.mpr fun L ↦ ?_
    have hq_lim : Tendsto (fun k : ℕ ↦ q ^ k * survivalFun μ x) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).mul_const (survivalFun μ x)
    obtain ⟨K, hK⟩ := (hq_lim.eventually
      (Iio_mem_nhds (survivalFun_pos_of_rightEndpoint_eq_top htop L))).exists
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    by_contra! hlt
    have h1 := (hS_pow k).trans_lt <| (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hq.le hq1.le hk) (survivalFun_nonneg μ x)).trans_lt hK
    linarith [antitone_survivalFun μ hlt.le]
  refine ⟨hT, hpos, hstrict, hS_pow, hscale_pow, htop_u, fun t ht ↦ ?_⟩
  classical
  have hex : ∃ n : ℕ, t < u n := (htop_u.eventually (eventually_gt_atTop t)).exists
  let m := Nat.find hex
  have hm_spec : t < u m := Nat.find_spec hex
  have hm_ne : m ≠ 0 := by intro h0; rw [h0] at hm_spec; exact hm_spec.not_ge ht
  let k := m - 1
  have huk_le : u k ≤ t := not_lt.mp (Nat.find_min hex (by omega))
  have ht_lt : t < u (k + 1) := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)).symm ▸ hm_spec
  set y : ℝ := (t - u k) / h (u k)
  have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr huk_le) (hpos k).le,
    (div_le_one (hpos k)).mpr (by linarith [show u (k + 1) = u k + h (u k) from rfl])⟩
  have hs := hscale (u k) (hT k) y hy_mem
  rw [show u k + y * h (u k) = t by dsimp only [y]; rw [div_mul_cancel₀ _ (hpos k).ne']; ring] at hs
  exact ⟨k, huk_le, ht_lt, (le_div_iff₀ (hpos k)).mp hs.1, (div_le_iff₀ (hpos k)).mp hs.2⟩

private lemma scaleStepSeq_sub_le_of_step_le {h : ℝ → ℝ} {T δ x : ℝ}
    (hδ : 0 < δ) (hh_pos : ∀ u ≥ T, 0 < h u)
    (hstep : ∀ u ≥ T, h (u + h u) / h u ≤ 1 + δ) (hx : T ≤ x) :
    let u := scaleStepSeq h x
    (∀ k, h (u k) - h x ≤ δ * (u k - x)) ∧
    (∀ k, u k - x ≤ h x * ((1 + δ) ^ k - 1) / δ) := by
  intro u
  have hT : ∀ k, T ≤ u k := fun k ↦ by
    induction k with
    | zero => exact hx
    | succ k ih => exact ih.trans (le_add_of_nonneg_right (hh_pos (u k) ih).le)
  have hpos : ∀ k, 0 < h (u k) := fun k ↦ hh_pos (u k) (hT k)
  have hpow : ∀ k, h (u k) ≤ (1 + δ) ^ k * h x := fun k ↦ by
    induction k with
    | zero => simp [u, scaleStepSeq]
    | succ k ih =>
      calc h (u (k + 1)) ≤ (1 + δ) * h (u k) := (div_le_iff₀ (hpos k)).mp (hstep (u k) (hT k))
        _ ≤ (1 + δ) * ((1 + δ) ^ k * h x) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 + δ) ^ (k + 1) * h x := by rw [pow_succ']; ring
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · induction k with
    | zero => simp [u, scaleStepSeq]
    | succ k ih =>
      have h1 : h (u (k + 1)) ≤ (1 + δ) * h (u k) := (div_le_iff₀ (hpos k)).mp (hstep (u k) (hT k))
      have hstep_eq : u (k + 1) = u k + h (u k) := rfl
      rw [hstep_eq] at h1 ⊢; linarith
  · induction k with
    | zero => simp [u, scaleStepSeq]
    | succ k ih =>
      rw [show u (k + 1) - x = (u k - x) + h (u k) by change u k + h (u k) - x = _; ring]
      calc (u k - x) + h (u k)
          ≤ h x * ((1 + δ) ^ k - 1) / δ + (1 + δ) ^ k * h x := add_le_add ih (hpow k)
        _ = h x * ((1 + δ) ^ (k + 1) - 1) / δ := by rw [pow_succ']; field_simp [hδ.ne']; ring

private lemma exp_neg_one_lt_two_fifths : exp (-1 : ℝ) < 2 / 5 := by
  rw [exp_neg, inv_lt_comm₀ (exp_pos 1) (by norm_num : (0 : ℝ) < 2 / 5)]; linarith [exp_one_gt_d9]

/-- Sublinearity of a de Haan auxiliary scale function at `+∞`: `h t / t → 0` as `t → +∞`. -/
theorem tendsto_scale_div_id_zero {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) :
    Tendsto (fun t ↦ h t / t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  set δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) one_half_pos
  obtain ⟨T, hT1, hh_pos_T, hS_step, hscale⟩ := exists_step_threshold htop hh
    (exp_neg_one_lt_two_fifths.trans (by norm_num : (2 / 5 : ℝ) < 1 / 2)) hδ_pos
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hprops := scaleStepSeq_properties htop one_half_pos (by norm_num)
    (by linarith [min_le_right (ε / 4) (1 / 2)] : 0 < 1 - δ) (by linarith : 0 < 1 + δ)
    hh_pos_T hS_step hscale le_rfl
  have hdiff := (scaleStepSeq_sub_le_of_step_le hδ_pos hh_pos_T
    (fun u hu ↦ by simpa [one_mul] using (hscale u hu 1 ⟨zero_le_one, le_rfl⟩).2) le_rfl).1
  filter_upwards [eventually_gt_atTop (max T (4 * (1 + δ) * h T / ε))] with t ht
  have ht_ge_T : T ≤ t := (le_max_left _ _).trans ht.le
  have ht_pos : 0 < t := hT_pos.trans_le ht_ge_T
  obtain ⟨k, huk_le, _, _, hht_le⟩ := hprops.2.2.2.2.2.2 t ht_ge_T
  have hhuk_le : h (scaleStepSeq h T k) ≤ h T + δ * t := by nlinarith [hdiff k, hT_pos, huk_le]
  have hht_bound : h t ≤ (1 + δ) * h T + (1 + δ) * δ * t := by nlinarith [hht_le, hhuk_le, hδ_pos]
  have hfirst : (1 + δ) * h T / t < ε / 4 := by
    rw [div_lt_iff₀ ht_pos]; linarith [(div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) ht)]
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (hh_pos_T t ht_ge_T) ht_pos)]
  calc h t / t
      ≤ ((1 + δ) * h T + (1 + δ) * δ * t) / t := div_le_div_of_nonneg_right hht_bound ht_pos.le
    _ = (1 + δ) * h T / t + (1 + δ) * δ := by field_simp [ht_pos.ne']
    _ < ε / 4 + (3 / 2) * (ε / 4) := by
        nlinarith [min_le_left (ε / 4) (1 / 2), min_le_right (ε / 4) (1 / 2)]
    _ < ε := by linarith

/-- Divergence of the reciprocal relative scale `t / h t → +∞` as `t → +∞`. -/
theorem tendsto_id_div_scale_atTop {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) :
    Tendsto (fun t ↦ t / h t) atTop atTop := by
  obtain ⟨hh_pos, _⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  have hpos : ∀ᶠ t in atTop, 0 < h t / t := by
    filter_upwards [hh_pos, eventually_gt_atTop (0 : ℝ)] with t hht ht using div_pos hht ht
  exact (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_scale_div_id_zero htop hh, hpos⟩)).congr'
    (Eventually.of_forall fun t ↦ inv_div (h t) t)

/-- Divergence of `t * (h t)⁻¹ → +∞` as `t → +∞` (auxiliary-rate form `u * w u → +∞`). -/
theorem tendsto_mul_inv_scale_atTop {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) :
    Tendsto (fun t ↦ t * (h t)⁻¹) atTop atTop :=
  (tendsto_id_div_scale_atTop htop hh).congr fun t ↦ div_eq_mul_inv t (h t)

/-- **Potter–Resnick polynomial tail bound** for de Haan auxiliary tails: for every `ε > 0`, there
exist `C > 0` and `T : ℝ` such that for all `x ≥ T` and `s ≥ 0`,
`survivalFun μ (x + s * h x) / survivalFun μ x ≤ C * (1 + ε * s) ^ (-(1 / ε))`. -/
theorem eventually_survivalFun_shift_div_le_rpow {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ T : ℝ, ∀ x ≥ T, ∀ s ≥ 0,
      survivalFun μ (x + s * h x) / survivalFun μ x ≤ C * (1 + ε * s) ^ (-(1 / ε)) := by
  have h1e_pos : 0 < 1 + ε := by linarith
  have hexp_lt_q : exp (-1 : ℝ) < (1 + ε) ^ (-(1 / ε)) := by
    rw [rpow_def_of_pos h1e_pos]; apply exp_lt_exp.mpr
    have hlog_lt : log (1 + ε) < ε := by
      simpa [add_sub_cancel_left] using log_lt_sub_one_of_pos h1e_pos (by linarith : (1 + ε) ≠ 1)
    have h1 : log (1 + ε) * (1 / ε) < 1 := by rw [mul_one_div, div_lt_one hε]; exact hlog_lt
    linarith
  set q : ℝ := (exp (-1) + (1 + ε) ^ (-(1 / ε))) / 2
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt_one : q < 1 := by
    have := rpow_lt_one_of_one_lt_of_neg (by linarith : 1 < 1 + ε)
      (neg_neg_of_pos (one_div_pos.mpr hε))
    dsimp only [q]; linarith
  set δ : ℝ := min ε (1 / 2)
  obtain ⟨T, _, hh_pos_T, hS_step, hscale₀⟩ := exists_step_threshold htop hh
    (show exp (-1) < q by dsimp only [q]; linarith) (lt_min hε one_half_pos)
  have hscale : ∀ u ≥ T, ∀ y ∈ Icc (0 : ℝ) 1,
      1 - δ ≤ h (u + y * h u) / h u ∧ h (u + y * h u) / h u ≤ 1 + ε := fun u hu y hy ↦
    ⟨(hscale₀ u hu y hy).1, (hscale₀ u hu y hy).2.trans (by linarith [min_le_left ε (1 / 2)])⟩
  refine ⟨q⁻¹, inv_pos.mpr hq_pos, T, fun x hx s hs ↦ ?_⟩
  have hhx_pos := hh_pos_T x hx
  have hprops := scaleStepSeq_properties htop hq_pos hq_lt_one
    (by linarith [min_le_right ε (1 / 2)] : 0 < 1 - δ) h1e_pos hh_pos_T hS_step hscale hx
  have hsub := (scaleStepSeq_sub_le_of_step_le hε hh_pos_T
    (fun u hu ↦ by simpa [one_mul] using (hscale u hu 1 ⟨zero_le_one, le_rfl⟩).2) hx).2
  obtain ⟨k, huk_le, ht_lt, _, _⟩ := hprops.2.2.2.2.2.2 (x + s * h x) (by nlinarith)
  have h1es_lt : 1 + ε * s < (1 + ε) ^ (k + 1) := by
    have hlt1 : s * h x < h x * ((1 + ε) ^ (k + 1) - 1) / ε := by linarith [hsub (k + 1)]
    have hlt2 : s < ((1 + ε) ^ (k + 1) - 1) / ε := lt_of_mul_lt_mul_left
      (by rw [mul_comm (h x) s, ← mul_div_assoc]; exact hlt1) hhx_pos.le
    linarith [(lt_div_iff₀ hε).mp hlt2]
  have hS_le : survivalFun μ (x + s * h x) / survivalFun μ x ≤ q ^ k := by
    rw [div_le_iff₀ (survivalFun_pos_of_rightEndpoint_eq_top htop x)]
    exact (antitone_survivalFun μ huk_le).trans (hprops.2.2.2.1 k)
  have hq_pow_le : q ^ (k + 1) ≤ (1 + ε * s) ^ (-(1 / ε)) := by
    calc q ^ (k + 1) ≤ ((1 + ε) ^ (-(1 / ε))) ^ (k + 1) :=
          pow_le_pow_left₀ hq_pos.le (by dsimp only [q]; linarith) (k + 1)
      _ = ((1 + ε) ^ (k + 1)) ^ (-(1 / ε)) := by
          rw [← rpow_natCast ((1 + ε) ^ _), ← rpow_mul h1e_pos.le, mul_comm (-(1 / ε)),
            rpow_mul h1e_pos.le, rpow_natCast]
      _ ≤ (1 + ε * s) ^ (-(1 / ε)) :=
          rpow_le_rpow_of_nonpos (by positivity) h1es_lt.le (neg_nonpos.mpr (by positivity))
  exact hS_le.trans ((by rw [pow_succ', inv_mul_cancel_left₀ hq_pos.ne'] :
    q ^ k = q⁻¹ * q ^ (k + 1)) ▸ mul_le_mul_of_nonneg_left hq_pow_le (inv_nonneg.mpr hq_pos.le))

/-- Natural-power form of the Potter–Resnick tail bound: for every `m : ℕ`, there exist `C > 0` and
`T : ℝ` such that `survivalFun μ (x + s * h x) / survivalFun μ x ≤ C * (1 + s) ^ (-(m : ℝ))` for all
`x ≥ T` and `s ≥ 0`. -/
theorem eventually_survivalFun_shift_div_le_pow {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) (m : ℕ) :
    ∃ C > 0, ∃ T : ℝ, ∀ x ≥ T, ∀ s ≥ 0,
      survivalFun μ (x + s * h x) / survivalFun μ x ≤ C * (1 + s) ^ (-(m : ℝ)) := by
  set ε : ℝ := ((m : ℝ) + 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hε_le_one : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  obtain ⟨C, hC, T, hbound⟩ := eventually_survivalFun_shift_div_le_rpow htop hh hε_pos
  refine ⟨C * ε ^ (-((m : ℝ) + 1)), by positivity, T, fun x hx s hs ↦ ?_⟩
  have h1 := hbound x hx s hs; rw [show 1 / ε = (m : ℝ) + 1 by simp [ε]] at h1
  have h3 : (1 + ε * s) ^ (-((m : ℝ) + 1)) ≤ ε ^ (-((m : ℝ) + 1)) * (1 + s) ^ (-(m : ℝ)) := by
    calc (1 + ε * s) ^ (-((m : ℝ) + 1))
        ≤ (ε * (1 + s)) ^ (-((m : ℝ) + 1)) :=
          rpow_le_rpow_of_nonpos (mul_pos hε_pos (by linarith)) (by nlinarith) (by linarith)
      _ = ε ^ (-((m : ℝ) + 1)) * (1 + s) ^ (-((m : ℝ) + 1)) := mul_rpow hε_pos.le (by linarith)
      _ ≤ ε ^ (-((m : ℝ) + 1)) * (1 + s) ^ (-(m : ℝ)) := mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
  exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h3 hC.le)

/-- **Resnick rapid variation**: for every multiplier `r > 1` and real exponent `η`,
`(x / h x) ^ η * (survivalFun μ (r * x) / survivalFun μ x) → 0` as `x → +∞`. -/
theorem tendsto_rpow_mul_survivalFun_mul_div_zero {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h)
    {r : ℝ} (hr : 1 < r) (η : ℝ) :
    Tendsto (fun x ↦ (x / h x) ^ η * (survivalFun μ (r * x) / survivalFun μ x)) atTop (𝓝 0) := by
  set ε : ℝ := (max η 0 + 2)⁻¹
  have hε_pos : 0 < ε := by have := le_max_right η 0; positivity
  obtain ⟨C, hC, T, hbound⟩ := eventually_survivalFun_shift_div_le_rpow htop hh hε_pos
  obtain ⟨hh_pos, _⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  set K : ℝ := C * (ε * (r - 1)) ^ (-(1 / ε))
  have hupper : Tendsto (fun x ↦ K * (x / h x) ^ (η - 1 / ε)) atTop (𝓝 0) := by
    have hexp_neg : η - 1 / ε < 0 := by
      rw [show 1 / ε = max η 0 + 2 by simp [ε]]; linarith [le_max_left η 0]
    have h0 : Tendsto (fun z : ℝ ↦ z ^ (η - 1 / ε)) atTop (𝓝 0) := by
      simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)
    simpa using (h0.comp (tendsto_id_div_scale_atTop htop hh)).const_mul K
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hh_pos, eventually_gt_atTop (0 : ℝ)] with x hhx hx
    exact mul_nonneg (rpow_nonneg (div_nonneg hx.le hhx.le) η)
      (div_nonneg (survivalFun_nonneg μ _) (survivalFun_nonneg μ _))
  · filter_upwards [hh_pos, eventually_ge_atTop (max T 1)] with x hhx hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right T 1).trans hx)
    set s : ℝ := (r - 1) * (x / h x)
    have h1 := hbound x ((le_max_left T 1).trans hx) s
      (mul_pos (sub_pos.mpr hr) (div_pos hx_pos hhx)).le
    rw [show x + s * h x = r * x by dsimp only [s]; field_simp [hhx.ne']; ring] at h1
    have h3 : (1 + ε * s) ^ (-(1 / ε)) ≤
        (ε * (r - 1)) ^ (-(1 / ε)) * (x / h x) ^ (-(1 / ε)) :=
      (rpow_le_rpow_of_nonpos (mul_pos (mul_pos hε_pos (sub_pos.mpr hr)) (div_pos hx_pos hhx))
        (by dsimp only [s]; linarith [mul_assoc ε (r - 1) (x / h x)])
        (neg_nonpos.mpr (by positivity))).trans_eq
        (mul_rpow (mul_pos hε_pos (sub_pos.mpr hr)).le (div_pos hx_pos hhx).le)
    refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 hC.le))
      (rpow_nonneg (div_pos hx_pos hhx).le η)).trans_eq ?_
    rw [show (x / h x) ^ η * (C * ((ε * (r - 1)) ^ (-(1 / ε)) * (x / h x) ^ (-(1 / ε)))) =
        K * ((x / h x) ^ η * (x / h x) ^ (-(1 / ε))) by dsimp only [K]; ring,
      ← rpow_add (div_pos hx_pos hhx), sub_eq_add_neg]

/-- Super-polynomial tail decay relative to `t / h t`: for every real exponent `p`,
`(t / h t) ^ p * survivalFun μ t → 0` as `t → +∞`. -/
theorem tendsto_rpow_id_div_scale_mul_survivalFun_zero {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) (p : ℝ) :
    Tendsto (fun t ↦ (t / h t) ^ p * survivalFun μ t) atTop (𝓝 0) := by
  set m : ℝ := max p 0
  have hcont : ContinuousAt (fun d : ℝ ↦ ((1 + d) / (1 - d)) ^ m * (1 / 2)) 0 :=
    (((continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)).rpow continuousAt_const
      (Or.inl (by norm_num))).mul continuousAt_const
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (Iio_mem_nhds (by norm_num : ((1 + (0 : ℝ)) / (1 - 0)) ^ m * (1 / 2) < 1)))
  set d : ℝ := min (δ / 2) (1 / 4)
  have hd_pos : 0 < d := lt_min (half_pos hδ_pos) (by norm_num)
  have h1md_pos : 0 < 1 - d := by linarith [min_le_right (δ / 2) (1 / 4)]
  have h1pd_pos : 0 < 1 + d := by linarith
  set r : ℝ := ((1 + d) / (1 - d)) ^ m * (1 / 2)
  have hr_lt_one : r < 1 := hδ_ball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
  obtain ⟨T, hT1, hh_pos_T, hS_step, hscale⟩ := exists_step_threshold htop hh
    (exp_neg_one_lt_two_fifths.trans (by norm_num : (2 / 5 : ℝ) < 1 / 2)) hd_pos
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hprops := scaleStepSeq_properties htop one_half_pos (by norm_num) h1md_pos h1pd_pos
    hh_pos_T hS_step hscale le_rfl
  have hsub := (scaleStepSeq_sub_le_of_step_le hd_pos hh_pos_T
    (fun u hu ↦ by simpa [one_mul] using (hscale u hu 1 ⟨zero_le_one, le_rfl⟩).2) le_rfl).2
  have hhT_pos : 0 < h T := hh_pos_T T le_rfl
  let u := scaleStepSeq h T
  set A : ℝ := (T + h T / d * (1 + d)) / ((1 - d) * h T)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  set C : ℝ := A ^ m * survivalFun μ T
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hr_lim : Tendsto (fun k : ℕ ↦ C * r ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp only [r]; positivity)
      hr_lt_one).const_mul C
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hr_lim.eventually (Iio_mem_nhds hε))
  filter_upwards [eventually_ge_atTop (max (u K) T),
    (tendsto_id_div_scale_atTop htop hh).eventually (eventually_ge_atTop (1 : ℝ))] with t ht hge1
  have ht_ge_T : T ≤ t := (le_max_right _ _).trans ht
  obtain ⟨k, huk_le, ht_lt, hht_lo, _⟩ := hprops.2.2.2.2.2.2 t ht_ge_T
  have hKk : K ≤ k := by
    by_contra! hlt
    linarith [hprops.2.2.1.monotone (Nat.succ_le_of_lt hlt), le_max_left (u K) T]
  have huk1_le : u (k + 1) ≤ (T + h T / d * (1 + d)) * (1 + d) ^ k := by
    have hpow_ge : (1 : ℝ) ≤ (1 + d) ^ k := one_le_pow₀ (by linarith)
    have h2 : u (k + 1) ≤ T + h T * ((1 + d) ^ (k + 1) - 1) / d := by linarith [hsub (k + 1)]
    have h4 : h T * ((1 + d) ^ (k + 1) - 1) / d ≤ h T / d * (1 + d) * (1 + d) ^ k := by
      rw [pow_succ', show h T / d * (1 + d) * (1 + d) ^ k =
        h T * ((1 + d) * (1 + d) ^ k) / d by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hhT_pos.le) hd_pos.le
    nlinarith
  have hdiv_le : t / h t ≤ A * ((1 + d) / (1 - d)) ^ k := by
    rw [div_le_iff₀ (hh_pos_T t ht_ge_T)]
    have h2 : A * ((1 + d) / (1 - d)) ^ k * ((1 - d) * (1 - d) ^ k * h T) =
        (T + h T / d * (1 + d)) * (1 + d) ^ k := by
      dsimp only [A]; rw [div_pow]
      field_simp [h1md_pos.ne', (pow_pos h1md_pos k).ne', hhT_pos.ne']
    exact (ht_lt.le.trans huk1_le).trans
      (h2 ▸ mul_le_mul_of_nonneg_left (by nlinarith [(hprops.2.2.2.2.1 k).1]) (by positivity))
  have hSt_le := (antitone_survivalFun μ huk_le).trans (hprops.2.2.2.1 k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (rpow_nonneg (by linarith) p) (survivalFun_nonneg μ t))]
  have hm_le : (t / h t) ^ m ≤ A ^ m * (((1 + d) / (1 - d)) ^ m) ^ k := by
    have hrat_nn : 0 ≤ (1 + d) / (1 - d) := div_nonneg h1pd_pos.le h1md_pos.le
    calc (t / h t) ^ m ≤ (A * ((1 + d) / (1 - d)) ^ k) ^ m :=
          rpow_le_rpow (by linarith) hdiv_le (le_max_right p 0)
      _ = A ^ m * (((1 + d) / (1 - d)) ^ k) ^ m := mul_rpow hA_pos.le (pow_nonneg hrat_nn k)
      _ = A ^ m * (((1 + d) / (1 - d)) ^ m) ^ k := by
          congr 1; rw [← rpow_natCast ((1 + d) / (1 - d)), ← rpow_mul hrat_nn,
            mul_comm (k : ℝ) m, rpow_mul hrat_nn, rpow_natCast]
  calc (t / h t) ^ p * survivalFun μ t
      ≤ (t / h t) ^ m * ((1 / 2 : ℝ) ^ k * survivalFun μ T) :=
        mul_le_mul (rpow_le_rpow_of_exponent_le hge1 (le_max_left p 0)) hSt_le
          (survivalFun_nonneg μ t) (rpow_nonneg (by linarith) m)
    _ ≤ (A ^ m * (((1 + d) / (1 - d)) ^ m) ^ k) * ((1 / 2 : ℝ) ^ k * survivalFun μ T) :=
        mul_le_mul_of_nonneg_right hm_le (mul_nonneg (by positivity) (survivalFun_nonneg μ T))
    _ = C * r ^ k := by dsimp only [C, r]; rw [mul_pow]; ring
    _ < ε := hK k hKk

/-! ### 4. Mean Residual Life Equivalence and Hashorva's Auxiliary Survival Measure -/

private lemma iUnion_Ioc_scaleStepSeq_eq_Ioi {h : ℝ → ℝ} {x : ℝ}
    (hstrict : StrictMono (scaleStepSeq h x))
    (htop : Tendsto (scaleStepSeq h x) atTop atTop) (K : ℕ) :
    (⋃ n : ℕ, Ioc (scaleStepSeq h x (K + n)) (scaleStepSeq h x (K + n + 1))) =
      Ioi (scaleStepSeq h x K) := by
  ext t; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨n, h1, _⟩; exact lt_of_le_of_lt (hstrict.monotone (Nat.le_add_right K n)) h1
  · intro ht; classical
    have hex : ∃ n : ℕ, t ≤ scaleStepSeq h x (K + n) := by
      obtain ⟨N, hN⟩ := (htop.eventually (eventually_ge_atTop t)).exists
      exact ⟨N, hN.trans (hstrict.monotone (Nat.le_add_left N K))⟩
    let m := Nat.find hex
    have hm_spec : t ≤ scaleStepSeq h x (K + m) := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by intro h0; rw [h0, add_zero] at hm_spec; exact ht.not_ge hm_spec
    refine ⟨m - 1, not_le.mp (Nat.find_min hex (by omega)), ?_⟩
    rw [show K + (m - 1) + 1 = K + m by omega]; exact hm_spec

private lemma integral_Ioc_add_mul_right {f : ℝ → ℝ} {u M s : ℝ} (hM : 0 ≤ M) (hs : 0 < s) :
    ∫ t in Ioc u (u + M * s), f t = s * ∫ y in Ioc (0 : ℝ) M, f (u + y * s) := by
  rw [← intervalIntegral.integral_of_le (by nlinarith : u ≤ u + M * s),
    ← intervalIntegral.integral_of_le hM]
  have h1 := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := M) (c := s)
    (fun z ↦ f (u + z)) hs.ne'
  simp only [zero_mul, smul_eq_mul] at h1
  have h2 := intervalIntegral.integral_comp_add_left f u (a := (0 : ℝ)) (b := M * s)
  rw [add_zero] at h2
  rw [← h2, h1, mul_inv_cancel_left₀ hs.ne']

private lemma integral_Ioc_exp_neg {M : ℝ} (hM : 0 ≤ M) :
    ∫ y in Ioc (0 : ℝ) M, exp (-y) = 1 - exp (-M) := by
  rw [← intervalIntegral.integral_of_le hM]
  have hd : ∀ y ∈ uIcc (0 : ℝ) M,
      HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * exp (-s)) (exp (-y)) y := fun y _ ↦ by
    simpa using ((hasDerivAt_neg y).exp).const_mul (-1 : ℝ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 M)]
  simp only [neg_zero, exp_zero]; ring

/-- Unified tail-integral asymptotic lemma: if `f ≥ 0` on `(T, ∞)` has exponentially decaying tail
mass past `u + M_K h(u)` and `h(u) f(u + y h(u)) / norm(u) → exp(-y)` uniformly on `(0, M]`, then
`(∫ t in Ioi u, f t) / norm u → 1` as `u → +∞`. -/
private lemma tendsto_Ioi_integral_div_one {f h norm : ℝ → ℝ} {T C_tail r : ℝ}
    (hr_nn : 0 ≤ r) (hr_lt : r < 1) (hf_meas : Measurable f)
    (hf_nn : ∀ t > T, 0 ≤ f t) (hh_pos : ∀ u ≥ T, 0 < h u) (hnorm_pos : ∀ u ≥ T, 0 < norm u)
    (hf_int : ∀ u ≥ T, IntegrableOn f (Ioi u))
    (htail : ∀ K : ℕ, ∀ u ≥ T,
      (∫ t in Ioi (u + (5 * ((6 / 5 : ℝ) ^ K - 1)) * h u), f t) / norm u ≤ C_tail * r ^ K)
    (hmain : ∀ M ≥ 0, ∀ η > 0, ∀ᶠ u in atTop, ∀ y ∈ Ioc (0 : ℝ) M,
      |h u * f (u + y * h u) / norm u - exp (-y)| ≤ η) :
    Tendsto (fun u ↦ (∫ t in Ioi u, f t) / norm u) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hgeom_lim : Tendsto (fun K : ℕ ↦ C_tail * r ^ K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).const_mul C_tail
  have hMK_lim : Tendsto (fun K : ℕ ↦ 5 * ((6 / 5 : ℝ) ^ K - 1)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_add tendsto_const_nhds)
  have hexpM_lim : Tendsto (fun K : ℕ ↦ exp (-(5 * ((6 / 5 : ℝ) ^ K - 1)))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hMK_lim)
  obtain ⟨K, hK_tail, hK_exp⟩ :=
    ((hgeom_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))).and
      (hexpM_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3)))).exists
  set M : ℝ := 5 * ((6 / 5 : ℝ) ^ K - 1)
  have hM_nn : 0 ≤ M := by
    have : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ K := one_le_pow₀ (by norm_num); dsimp only [M]; linarith
  set η : ℝ := ε / (3 * (M + 1))
  filter_upwards [eventually_ge_atTop T, hmain M hM_nn η (by positivity)] with u hu hF_err
  have hhu_pos := hh_pos u hu; have hn_pos := hnorm_pos u hu
  have hsplit : ∫ t in Ioi u, f t =
      (∫ t in Ioc u (u + M * h u), f t) + (∫ t in Ioi (u + M * h u), f t) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hf_int u hu).mono_set Ioc_subset_Ioi_self)
      ((hf_int u hu).mono_set (Ioi_subset_Ioi (by nlinarith))), Ioc_union_Ioi_eq_Ioi (by nlinarith)]
  let F : ℝ → ℝ := fun y ↦ h u * f (u + y * h u) / norm u
  have hmain_eq : (∫ t in Ioc u (u + M * h u), f t) / norm u = ∫ y in Ioc (0 : ℝ) M, F y := by
    rw [integral_Ioc_add_mul_right hM_nn hhu_pos, integral_div, integral_const_mul]
  have hF_int : IntegrableOn F (Ioc 0 M) := by
    have hF_meas : Measurable F :=
      (measurable_const.mul (hf_meas.comp
        (measurable_const.add (measurable_id.mul measurable_const)))).div_const _
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := η + 1)).mono'
      hF_meas.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have he1 : exp (-y) ≤ 1 := exp_le_one_iff.mpr (by linarith [hy.1])
    exact ⟨by linarith [(abs_le.mp (hF_err y hy)).1, exp_pos (-y)],
      by linarith [(abs_le.mp (hF_err y hy)).2]⟩
  have hmain_err : |(∫ y in Ioc (0 : ℝ) M, F y) - (1 - exp (-M))| ≤ M * η := by
    rw [← integral_Ioc_exp_neg hM_nn, ← integral_sub hF_int
      (Continuous.integrableOn_Ioc (by fun_prop))]
    calc |∫ y in Ioc (0 : ℝ) M, (F y - exp (-y))|
        ≤ ∫ y in Ioc (0 : ℝ) M, |F y - exp (-y)| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc (0 : ℝ) M, η := setIntegral_mono_on
          (hF_int.sub (Continuous.integrableOn_Ioc (by fun_prop))).abs
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hF_err
      _ = M * η := by simp [Real.volume_real_Ioc_of_le hM_nn]
  have htail_nn : 0 ≤ (∫ t in Ioi (u + M * h u), f t) / norm u :=
    div_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      hf_nn t (lt_of_le_of_lt (by nlinarith) ht)) hn_pos.le
  have hMη : M * η < ε / 3 := by
    dsimp only [η]; rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have habs_m := abs_le.mp hmain_err; have htail_le := htail K u hu
  rw [Real.dist_eq, hsplit, add_div, hmain_eq, abs_lt]
  exact ⟨by linarith [exp_pos (-M)], by linarith [exp_pos (-M)]⟩

private lemma lintegral_Ioi_scaleStepSeq_survivalFun_le {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) {T u : ℝ} (hh_pos : ∀ v ≥ T, 0 < h v)
    (hS_step : ∀ v ≥ T, survivalFun μ (v + h v) / survivalFun μ v ≤ 2 / 5)
    (hscale : ∀ v ≥ T, ∀ y ∈ Icc (0 : ℝ) 1,
      4 / 5 ≤ h (v + y * h v) / h v ∧ h (v + y * h v) / h v ≤ 6 / 5)
    (hu : T ≤ u) (K : ℕ) :
    ∫⁻ t in Ioi (scaleStepSeq h u K), ENNReal.ofReal (survivalFun μ t) ≤
      ENNReal.ofReal ((25 / 13 : ℝ) * (12 / 25 : ℝ) ^ K * (h u * survivalFun μ u)) := by
  have hprops := scaleStepSeq_properties htop (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num)
    (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 6 / 5) hh_pos hS_step hscale hu
  rw [← iUnion_Ioc_scaleStepSeq_eq_Ioi hprops.2.2.1 hprops.2.2.2.2.2.1 K]
  refine (lintegral_iUnion_le _ _).trans ?_
  have hterm : ∀ n : ℕ, ∫⁻ t in Ioc (scaleStepSeq h u (K + n)) (scaleStepSeq h u (K + n + 1)),
      ENNReal.ofReal (survivalFun μ t) ≤
      ENNReal.ofReal ((12 / 25 : ℝ) ^ (K + n) * (h u * survivalFun μ u)) := fun n ↦ by
    calc ∫⁻ t in Ioc (scaleStepSeq h u (K + n)) (scaleStepSeq h u (K + n + 1)),
            ENNReal.ofReal (survivalFun μ t)
        ≤ ENNReal.ofReal ((2 / 5 : ℝ) ^ (K + n) * survivalFun μ u) *
            ENNReal.ofReal (h (scaleStepSeq h u (K + n))) := by
          refine (setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ENNReal.ofReal_le_ofReal
            ((antitone_survivalFun μ hs.1.le).trans (hprops.2.2.2.1 _))).trans_eq ?_
          rw [setLIntegral_const, Real.volume_Ioc,
            show scaleStepSeq h u (K + n + 1) - scaleStepSeq h u (K + n) =
              h (scaleStepSeq h u (K + n)) by
              change scaleStepSeq h u (K + n) + h (scaleStepSeq h u (K + n)) - _ = _; ring]
      _ ≤ ENNReal.ofReal ((2 / 5 : ℝ) ^ (K + n) * survivalFun μ u) *
            ENNReal.ofReal ((6 / 5 : ℝ) ^ (K + n) * h u) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal (hprops.2.2.2.2.1 _).2) _
      _ = ENNReal.ofReal ((12 / 25 : ℝ) ^ (K + n) * (h u * survivalFun μ u)) := by
          have hSu := survivalFun_nonneg μ u
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [show (12 / 25 : ℝ) = (2 / 5) * (6 / 5) by norm_num, mul_pow]; ring
  refine (tsum_le_tsum hterm).trans_eq ?_
  have hSu := survivalFun_nonneg μ u; have hhu := (hh_pos u hu).le
  have hsum : Summable fun n : ℕ ↦ (12 / 25 : ℝ) ^ (K + n) * (h u * survivalFun μ u) :=
    (((summable_geometric_of_lt_one (r := (12 / 25 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((12 / 25 : ℝ) ^ K)).mul_right _).congr fun n ↦ by rw [pow_add]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
  congr 1; simp_rw [pow_add, mul_assoc]
  rw [tsum_mul_left, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

private lemma exists_fifth_step_threshold {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) :
    ∃ T ≥ (1 : ℝ), (∀ u ≥ T, 0 < h u) ∧
      (∀ u ≥ T, survivalFun μ (u + h u) / survivalFun μ u ≤ 2 / 5) ∧
      (∀ u ≥ T, ∀ y ∈ Icc (0 : ℝ) 1,
        4 / 5 ≤ h (u + y * h u) / h u ∧ h (u + y * h u) / h u ≤ 6 / 5) := by
  obtain ⟨T, hT, hh_pos, hS_step, hscale⟩ :=
    exists_step_threshold htop hh exp_neg_one_lt_two_fifths (by norm_num : (0 : ℝ) < 1 / 5)
  exact ⟨T, hT, hh_pos, hS_step, fun u hu y hy ↦ by
    have := hscale u hu y hy; exact ⟨by linarith, by linarith⟩⟩

/-- Under `rightEndpoint μ = ⊤` and `HasDeHaanAuxiliaryTail μ h`, the survival function is Lebesgue
integrable on `(t, ∞)` for every `t : ℝ`. -/
theorem integrableOn_survivalFun_Ioi_of_hasDeHaanAuxiliaryTail {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) (t : ℝ) :
    IntegrableOn (survivalFun μ) (Ioi t) := by
  obtain ⟨T, _, hh_pos, hS_step, hscale⟩ := exists_fifth_step_threshold htop hh
  set x : ℝ := max T t
  have hint_x : IntegrableOn (survivalFun μ) (Ioi x) := by
    rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable
      (measurable_survivalFun μ).aestronglyMeasurable (ae_of_all _ fun s ↦ survivalFun_nonneg μ s)]
    exact ((lintegral_Ioi_scaleStepSeq_survivalFun_le htop hh_pos hS_step hscale
      (le_max_left T t) 0).trans_lt ENNReal.ofReal_lt_top).ne
  rw [(Ioc_union_Ioi_eq_Ioi (le_max_right T t)).symm]
  exact (integrableOn_survivalFun_Ioc μ t x).union hint_x

/-- Asymptotic equivalence of `meanResidualLife μ` and any de Haan auxiliary scale function `h`:
`meanResidualLife μ u / h u → 1` as `u → +∞`. -/
theorem tendsto_meanResidualLife_div_scale_one {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) :
    Tendsto (fun u ↦ meanResidualLife μ u / h u) atTop (𝓝 1) := by
  obtain ⟨T, _, hh_pos, hS_step, hscale⟩ := exists_fifth_step_threshold htop hh
  have hlim := tendsto_Ioi_integral_div_one (f := survivalFun μ) (h := h)
    (norm := fun u ↦ h u * survivalFun μ u) (T := T) (C_tail := 25 / 13) (r := 12 / 25)
    (by norm_num) (by norm_num) (measurable_survivalFun μ) (fun t _ ↦ survivalFun_nonneg μ t)
    hh_pos (fun u hu ↦ mul_pos (hh_pos u hu) (survivalFun_pos_of_rightEndpoint_eq_top htop u))
    (fun u _ ↦ integrableOn_survivalFun_Ioi_of_hasDeHaanAuxiliaryTail htop hh u)
    (fun K u hu ↦ by
      rw [div_le_iff₀ (mul_pos (hh_pos u hu) (survivalFun_pos_of_rightEndpoint_eq_top htop u))]
      have hstep : ∀ v ≥ T, h (v + h v) / h v ≤ 1 + (1 / 5 : ℝ) := fun v hv ↦ by
        have := (hscale v hv 1 ⟨zero_le_one, le_rfl⟩).2; rw [one_mul] at this; linarith
      have huK_le : scaleStepSeq h u K ≤ u + 5 * ((6 / 5 : ℝ) ^ K - 1) * h u := by
        have hsub := (scaleStepSeq_sub_le_of_step_le (by norm_num : (0 : ℝ) < 1 / 5) hh_pos hstep
          hu).2 K
        rw [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at hsub; linarith
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
        (lintegral_mono_set (Ioi_subset_Ioi huK_le)).trans
          (lintegral_Ioi_scaleStepSeq_survivalFun_le htop hh_pos hS_step hscale hu K)
      have hhu := (hh_pos u hu).le; have hSu := survivalFun_nonneg μ u
      rw [ENNReal.toReal_ofReal (by positivity), ← integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
        (measurable_survivalFun μ).aestronglyMeasurable] at h2
      exact h2)
    (fun M hM η hη ↦ by
      filter_upwards [eventually_ge_atTop T,
        (Metric.tendstoUniformlyOn_iff.mp
          (tendstoUniformlyOn_survivalFun_shift_div htop hh hM)) η hη] with u hu hball y hy
      rw [mul_div_mul_left _ _ (hh_pos u hu).ne']
      have hb := hball y ⟨by linarith [hy.1, hM], hy.2⟩
      rw [Real.dist_eq, abs_sub_comm] at hb; exact hb.le)
  exact hlim.congr fun u ↦ by rw [meanResidualLife_def, div_div, mul_comm (survivalFun μ u)]

/-- The canonical mean residual life function `meanResidualLife μ` satisfies
`HasDeHaanAuxiliaryTail μ (meanResidualLife μ)` whenever `rightEndpoint μ = ⊤` and `μ` admits any
de Haan auxiliary scale function. -/
theorem hasDeHaanAuxiliaryTail_meanResidualLife {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) :
    HasDeHaanAuxiliaryTail μ (meanResidualLife μ) :=
  hasDeHaanAuxiliaryTail_congr_scale hh <| by
    rw [rightEndpointLeftFilter_of_eq_top htop]
    exact tendsto_meanResidualLife_div_scale_one htop hh

private lemma measurable_meanResidualLife (μ : Measure ℝ) : Measurable (meanResidualLife μ) := by
  have hant : Antitone (fun t : ℝ ↦ ∫ u in Ioi t, survivalFun μ u) := by
    intro a b hab
    by_cases hint : IntegrableOn (survivalFun μ) (Ioi a)
    · exact setIntegral_mono_set hint (ae_of_all _ fun _ ↦ survivalFun_nonneg μ _)
        (Eventually.of_forall (Ioi_subset_Ioi hab))
    · by_cases hintb : IntegrableOn (survivalFun μ) (Ioi b)
      · exact absurd ((Ioc_union_Ioi_eq_Ioi hab).symm ▸
          (integrableOn_survivalFun_Ioc μ a b).union hintb) hint
      · dsimp only; rw [integral_undef hint, integral_undef hintb]
  have heq : meanResidualLife μ =
      (fun t : ℝ ↦ ∫ u in Ioi t, survivalFun μ u) / survivalFun μ :=
    funext fun t ↦ meanResidualLife_def μ t
  rw [heq]; exact hant.measurable.div (measurable_survivalFun μ)

private lemma lintegral_Ioi_scaleStepSeq_auxDensity_le {μ : Measure ℝ} {h₀ : ℝ → ℝ} {c T u : ℝ}
    (htop : rightEndpoint μ = ⊤) (hc : 0 < c) (hT_pos : 0 < T)
    (hh₀_pos : ∀ v ≥ T, 0 < h₀ v) (hh₀_le : ∀ v ≥ T, h₀ v ≤ v)
    (hS_step : ∀ v ≥ T, survivalFun μ (v + h₀ v) / survivalFun μ v ≤ 2 / 5)
    (hscale : ∀ v ≥ T, ∀ y ∈ Icc (0 : ℝ) 1,
      4 / 5 ≤ h₀ (v + y * h₀ v) / h₀ v ∧ h₀ (v + y * h₀ v) / h₀ v ≤ 6 / 5)
    (hu : T ≤ u) (K : ℕ) :
    ∫⁻ t in Ioi (scaleStepSeq h₀ u K), ENNReal.ofReal (c * (t / (h₀ t) ^ 2) * survivalFun μ t) ≤
      ENNReal.ofReal ((225 / 8 : ℝ) * (3 / 5 : ℝ) ^ K * (c * (u / h₀ u) * survivalFun μ u)) := by
  have hu_pos : 0 < u := hT_pos.trans_le hu; have hhu_pos := hh₀_pos u hu
  have hSu_nn := survivalFun_nonneg μ u
  have hprops := scaleStepSeq_properties htop (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num)
    (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) < 6 / 5) hh₀_pos hS_step hscale hu
  have hstep : ∀ v ≥ T, h₀ (v + h₀ v) / h₀ v ≤ 1 + (1 / 5 : ℝ) := fun v hv ↦ by
    have := (hscale v hv 1 ⟨zero_le_one, le_rfl⟩).2; rw [one_mul] at this; linarith
  have hsub := (scaleStepSeq_sub_le_of_step_le (by norm_num : (0 : ℝ) < 1 / 5) hh₀_pos hstep hu).2
  rw [← iUnion_Ioc_scaleStepSeq_eq_Ioi hprops.2.2.1 hprops.2.2.2.2.2.1 K]
  refine (lintegral_iUnion_le _ _).trans ?_
  have hterm : ∀ n : ℕ,
      ∫⁻ t in Ioc (scaleStepSeq h₀ u (K + n)) (scaleStepSeq h₀ u (K + n + 1)),
        ENNReal.ofReal (c * (t / (h₀ t) ^ 2) * survivalFun μ t) ≤
        ENNReal.ofReal ((45 / 4 : ℝ) * (3 / 5 : ℝ) ^ (K + n) *
          (c * (u / h₀ u) * survivalFun μ u)) := fun n ↦ by
    set j := K + n; set uj := scaleStepSeq h₀ u j; set uj1 := scaleStepSeq h₀ u (j + 1)
    have hhuj_pos := hprops.2.1 j
    have huj1_le : uj1 ≤ 6 * u * (6 / 5 : ℝ) ^ (j + 1) := by
      have h1 := hsub (j + 1); rw [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at h1
      have hpow_ge : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith [hh₀_le u hu]
    have hconst_le : ∀ t ∈ Ioc uj uj1,
        ENNReal.ofReal (c * (t / (h₀ t) ^ 2) * survivalFun μ t) ≤ ENNReal.ofReal
          (c * (6 * u * (6 / 5 : ℝ) ^ (j + 1) / ((4 / 5 : ℝ) * h₀ uj) ^ 2) *
            ((2 / 5 : ℝ) ^ j * survivalFun μ u)) := fun t ht ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hht_lo : (4 / 5 : ℝ) * h₀ uj ≤ h₀ t := by
        set y := (t - uj) / h₀ uj
        have hy : y ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht.1.le) hhuj_pos.le,
          (div_le_one hhuj_pos).mpr (by linarith [show uj1 = uj + h₀ uj from rfl, ht.2])⟩
        have hs := (hscale uj (hprops.1 j) y hy).1
        rw [show uj + y * h₀ uj = t by
          dsimp only [y]; rw [div_mul_cancel₀ _ hhuj_pos.ne']; ring] at hs
        exact (le_div_iff₀ hhuj_pos).mp hs
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (div_le_div₀ (by positivity) (ht.2.trans huj1_le) (by positivity)
          (pow_le_pow_left₀ (by positivity) hht_lo 2)) hc.le)
        ((antitone_survivalFun μ ht.1.le).trans (hprops.2.2.2.1 j))
        (survivalFun_nonneg μ t) (by positivity)
    calc ∫⁻ t in Ioc uj uj1, ENNReal.ofReal (c * (t / (h₀ t) ^ 2) * survivalFun μ t)
        ≤ ENNReal.ofReal (c * (6 * u * (6 / 5 : ℝ) ^ (j + 1) / ((4 / 5 : ℝ) * h₀ uj) ^ 2) *
            ((2 / 5 : ℝ) ^ j * survivalFun μ u)) * ENNReal.ofReal (h₀ uj) :=
          (setLIntegral_mono' measurableSet_Ioc hconst_le).trans_eq <| by
            rw [setLIntegral_const, Real.volume_Ioc,
              show uj1 - uj = h₀ uj by change uj + h₀ uj - uj = _; ring]
      _ = ENNReal.ofReal (c * (6 * u * (6 / 5 : ℝ) ^ (j + 1) / ((4 / 5 : ℝ) ^ 2 * h₀ uj)) *
            ((2 / 5 : ℝ) ^ j * survivalFun μ u)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hhuj_pos.ne']
      _ ≤ ENNReal.ofReal ((45 / 4 : ℝ) * (3 / 5 : ℝ) ^ j *
            (c * (u / h₀ u) * survivalFun μ u)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hinv_le : (h₀ uj)⁻¹ ≤ ((4 / 5 : ℝ) ^ j * h₀ u)⁻¹ :=
            inv_anti₀ (by positivity) (hprops.2.2.2.2.1 j).1
          rw [show c * (6 * u * (6 / 5 : ℝ) ^ (j + 1) / ((4 / 5 : ℝ) ^ 2 * h₀ uj)) *
              ((2 / 5 : ℝ) ^ j * survivalFun μ u) =
              (c * (6 * u * (6 / 5 : ℝ) ^ (j + 1) / (4 / 5 : ℝ) ^ 2) *
                ((2 / 5 : ℝ) ^ j * survivalFun μ u)) * (h₀ uj)⁻¹ by ring]
          refine (mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans_eq ?_
          rw [mul_inv, pow_succ', show (3 / 5 : ℝ) ^ j =
              ((6 / 5 : ℝ) ^ j * (2 / 5 : ℝ) ^ j) * ((4 / 5 : ℝ) ^ j)⁻¹ by
                rw [← mul_pow, ← div_eq_mul_inv, ← div_pow]; norm_num]
          field_simp [hhu_pos.ne']; ring
  refine (tsum_le_tsum hterm).trans_eq ?_
  have hsum : Summable fun n : ℕ ↦ (45 / 4 : ℝ) * (3 / 5 : ℝ) ^ (K + n) *
      (c * (u / h₀ u) * survivalFun μ u) :=
    ((((summable_geometric_of_lt_one (r := (3 / 5 : ℝ)) (by norm_num) (by norm_num)).mul_left
      ((3 / 5 : ℝ) ^ K)).mul_left (45 / 4 : ℝ)).mul_right _).congr fun n ↦ by
        rw [pow_add, mul_assoc]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsum]
  congr 1; simp_rw [pow_add]
  have hpull : ∀ n : ℕ, (45 / 4 : ℝ) * ((3 / 5 : ℝ) ^ K * (3 / 5 : ℝ) ^ n) *
      (c * (u / h₀ u) * survivalFun μ u) =
      ((45 / 4 : ℝ) * (3 / 5 : ℝ) ^ K * (c * (u / h₀ u) * survivalFun μ u)) * (3 / 5 : ℝ) ^ n :=
    fun n ↦ by ring
  simp_rw [hpull]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

private lemma tendsto_auxDensity_integral_div {μ : Measure ℝ} {h₀ : ℝ → ℝ} {c : ℝ}
    (htop : rightEndpoint μ = ⊤) (hh₀ : HasDeHaanAuxiliaryTail μ h₀)
    (hh₀_meas : Measurable h₀) (hc : 0 < c) :
    (∃ T₀ > 0, ∀ u ≥ T₀, IntegrableOn (fun t ↦ c * (t / (h₀ t) ^ 2) * survivalFun μ t) (Ioi u)) ∧
    Tendsto (fun u ↦ (∫ t in Ioi u, c * (t / (h₀ t) ^ 2) * survivalFun μ t) /
        (c * (u / h₀ u) * survivalFun μ u)) atTop (𝓝 1) := by
  let g : ℝ → ℝ := fun t ↦ c * (t / (h₀ t) ^ 2) * survivalFun μ t
  have hg_meas : Measurable g :=
    (measurable_const.mul (measurable_id.div (hh₀_meas.pow_const 2))).mul (measurable_survivalFun μ)
  have hg_nn : ∀ t ≥ 0, 0 ≤ g t := fun t ht ↦
    mul_nonneg (mul_nonneg hc.le (div_nonneg ht (sq_nonneg _))) (survivalFun_nonneg μ t)
  obtain ⟨T1, hT1, hh₀_pos1, hS_step1, hscale1⟩ := exists_fifth_step_threshold htop hh₀
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp
    ((tendsto_scale_div_id_zero htop hh₀).eventually (Iio_mem_nhds one_pos))
  set T₀ : ℝ := max T1 T2
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (hT1.trans (le_max_left _ _))
  have hh₀_pos : ∀ u ≥ T₀, 0 < h₀ u := fun u hu ↦ hh₀_pos1 u ((le_max_left _ _).trans hu)
  have hh₀_le : ∀ u ≥ T₀, h₀ u ≤ u := fun u hu ↦
    ((div_lt_one (hT₀_pos.trans_le hu)).mp (hT2 u ((le_max_right _ _).trans hu))).le
  have hS_step : ∀ u ≥ T₀, survivalFun μ (u + h₀ u) / survivalFun μ u ≤ 2 / 5 :=
    fun u hu ↦ hS_step1 u ((le_max_left _ _).trans hu)
  have hscale : ∀ u ≥ T₀, ∀ y ∈ Icc (0 : ℝ) 1,
      4 / 5 ≤ h₀ (u + y * h₀ u) / h₀ u ∧ h₀ (u + y * h₀ u) / h₀ u ≤ 6 / 5 :=
    fun u hu ↦ hscale1 u ((le_max_left _ _).trans hu)
  have hg_int : ∀ u ≥ T₀, IntegrableOn g (Ioi u) := fun u hu ↦ by
    rw [IntegrableOn, ← lintegral_ofReal_ne_top_iff_integrable hg_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        hg_nn t (hT₀_pos.trans_le (hu.trans ht.le)).le)]
    exact ((lintegral_Ioi_scaleStepSeq_auxDensity_le htop hc hT₀_pos hh₀_pos hh₀_le hS_step hscale
      hu 0).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨⟨T₀, hT₀_pos, hg_int⟩, tendsto_Ioi_integral_div_one (f := g) (h := h₀)
    (norm := fun u ↦ c * (u / h₀ u) * survivalFun μ u) (T := T₀) (C_tail := 225 / 8) (r := 3 / 5)
    (by norm_num) (by norm_num) hg_meas (fun t ht ↦ hg_nn t (hT₀_pos.trans ht).le) hh₀_pos
    (fun u hu ↦ by
      have := hT₀_pos.trans_le hu; have := hh₀_pos u hu
      have := survivalFun_pos_of_rightEndpoint_eq_top htop u; positivity) hg_int ?_ ?_⟩
  · intro K u hu
    have hu_pos := hT₀_pos.trans_le hu; have hhu_pos := hh₀_pos u hu
    have hSu_pos := survivalFun_pos_of_rightEndpoint_eq_top htop u
    rw [div_le_iff₀ (by positivity)]
    have hstep : ∀ v ≥ T₀, h₀ (v + h₀ v) / h₀ v ≤ 1 + (1 / 5 : ℝ) := fun v hv ↦ by
      have := (hscale v hv 1 ⟨zero_le_one, le_rfl⟩).2; rw [one_mul] at this; linarith
    have huK_le : scaleStepSeq h₀ u K ≤ u + 5 * ((6 / 5 : ℝ) ^ K - 1) * h₀ u := by
      have hsub := (scaleStepSeq_sub_le_of_step_le (by norm_num : (0 : ℝ) < 1 / 5) hh₀_pos hstep
        hu).2 K
      rw [show (1 : ℝ) + 1 / 5 = 6 / 5 by norm_num] at hsub; linarith
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      (lintegral_mono_set (Ioi_subset_Ioi huK_le)).trans
        (lintegral_Ioi_scaleStepSeq_auxDensity_le htop hc hT₀_pos hh₀_pos hh₀_le hS_step
          hscale hu K)
    have hM_nn : 0 ≤ 5 * ((6 / 5 : ℝ) ^ K - 1) := by
      have : (1 : ℝ) ≤ (6 / 5 : ℝ) ^ K := one_le_pow₀ (by norm_num); linarith
    rw [ENNReal.toReal_ofReal (by positivity), ← integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        hg_nn t (by linarith [hu_pos, mul_nonneg hM_nn hhu_pos.le, ht.out]))
      hg_meas.aestronglyMeasurable] at h2
    exact h2
  · intro M hM η hη
    set δ₁ : ℝ := min (1 / 2) (η / (16 * (exp M + 1)))
    have hδ₁_pos : 0 < δ₁ := lt_min one_half_pos (by positivity)
    filter_upwards [eventually_ge_atTop T₀,
      (Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_survivalFun_shift_div htop hh₀ hM)) δ₁ hδ₁_pos,
      (Metric.tendstoUniformlyOn_iff.mp
        (tendstoUniformlyOn_scale_shift_div_one htop hh₀ hM)) δ₁ hδ₁_pos,
      (tendsto_scale_div_id_zero htop hh₀).eventually
        (Iio_mem_nhds (show 0 < δ₁ / (M + 1) by positivity))]
      with u hu hball_S hball_h hsub_id y hy
    have hu_pos := hT₀_pos.trans_le hu; have hhu_pos := hh₀_pos u hu
    have hSu_pos := survivalFun_pos_of_rightEndpoint_eq_top htop u
    have hy_mem : y ∈ Icc (-M) M := ⟨by linarith [hy.1, hM], hy.2⟩
    set a := (u + y * h₀ u) / u; set r := h₀ (u + y * h₀ u) / h₀ u
    set s := survivalFun μ (u + y * h₀ u) / survivalFun μ u
    have ha_err : |a - 1| < δ₁ := by
      have ha_eq : a - 1 = y * (h₀ u / u) := by dsimp only [a]; field_simp [hu_pos.ne']; ring
      rw [ha_eq, abs_of_nonneg (mul_nonneg hy.1.le (div_nonneg hhu_pos.le hu_pos.le))]
      have h1 : y * (h₀ u / u) < M * (δ₁ / (M + 1)) :=
        (mul_le_mul_of_nonneg_right hy.2 (div_nonneg hhu_pos.le hu_pos.le)).trans_lt
          (mul_lt_mul_of_pos_left hsub_id (hy.1.trans_le hy.2))
      exact h1.trans_le (by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith)
    have hr_err : |r - 1| < δ₁ := by
      have hb := hball_h y hy_mem; rw [Real.dist_eq, abs_sub_comm] at hb; exact hb
    have hs_err : |s - exp (-y)| < δ₁ := by
      have hb := hball_S y hy_mem; rw [Real.dist_eq, abs_sub_comm] at hb; exact hb
    have hr_lo : 1 / 2 < r := by
      linarith [(abs_lt.mp hr_err).1, min_le_left (1 / 2) (η / (16 * (exp M + 1)))]
    have hr_pos : 0 < r := lt_trans one_half_pos hr_lo
    have hinv2_err : |(r⁻¹) ^ 2 - 1| ≤ 10 * δ₁ := by
      rw [show (r⁻¹) ^ 2 - 1 = (1 - r) * (1 + r) / r ^ 2 by field_simp [hr_pos.ne']; ring,
        abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hr_pos), div_le_iff₀ (sq_pos_of_pos hr_pos)]
      have hr_hi : r < 3 / 2 := by
        linarith [(abs_lt.mp hr_err).2, min_le_left (1 / 2) (η / (16 * (exp M + 1)))]
      have h2 : |1 - r| < δ₁ := by rwa [abs_sub_comm]
      have h3 : |1 + r| ≤ 5 / 2 := by rw [abs_of_pos (by linarith)]; linarith
      nlinarith [abs_nonneg (1 - r), sq_nonneg (r - 1 / 2)]
    have hs_le : |s| ≤ exp M + 1 := by
      have h1 : exp (-y) ≤ exp M := exp_le_exp.mpr (by linarith [hy.1, hM])
      rw [abs_of_nonneg (div_nonneg (survivalFun_nonneg μ _) hSu_pos.le)]
      linarith [(abs_lt.mp hs_err).2, min_le_left (1 / 2) (η / (16 * (exp M + 1)))]
    have hinv2_le : |(r⁻¹) ^ 2| ≤ 4 := by
      rw [abs_of_pos (sq_pos_of_pos (inv_pos.mpr hr_pos))]
      have : r⁻¹ < 2 := by rw [inv_lt_comm₀ hr_pos two_pos]; linarith
      nlinarith [inv_pos.mpr hr_pos]
    have h16 : 16 * (exp M + 1) * δ₁ ≤ η :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [show exp M + 1 ≠ 0 by positivity])
    have hF_eq : h₀ u * g (u + y * h₀ u) / (c * (u / h₀ u) * survivalFun μ u) =
        a * (r⁻¹) ^ 2 * s := by
      dsimp only [g, a, r, s]
      have hh₀y_ne : h₀ (u + y * h₀ u) ≠ 0 := by
        intro h0; dsimp only [r] at hr_pos; rw [h0, zero_div] at hr_pos; exact hr_pos.false
      field_simp [hc.ne', hu_pos.ne', hhu_pos.ne', hh₀y_ne, hSu_pos.ne']
    rw [hF_eq, show a * (r⁻¹) ^ 2 * s - exp (-y) =
      (a - 1) * (r⁻¹) ^ 2 * s + ((r⁻¹) ^ 2 - 1) * s + (s - exp (-y)) by ring]
    have htri : |(a - 1) * (r⁻¹) ^ 2 * s + ((r⁻¹) ^ 2 - 1) * s + (s - exp (-y))| ≤
        |a - 1| * |(r⁻¹) ^ 2| * |s| + |(r⁻¹) ^ 2 - 1| * |s| + |s - exp (-y)| :=
      (abs_add_le _ _).trans <| (add_le_add (abs_add_le _ _) le_rfl).trans_eq <| by
        rw [abs_mul, abs_mul, abs_mul]
    have hterm1 : |a - 1| * |(r⁻¹) ^ 2| * |s| ≤ 4 * (exp M + 1) * δ₁ := by
      have : |a - 1| * |(r⁻¹) ^ 2| ≤ 4 * δ₁ := by
        nlinarith [abs_nonneg (a - 1), abs_nonneg ((r⁻¹) ^ 2)]
      nlinarith [abs_nonneg s, exp_pos M]
    have hterm2 : |(r⁻¹) ^ 2 - 1| * |s| ≤ 10 * (exp M + 1) * δ₁ := by
      nlinarith [abs_nonneg ((r⁻¹) ^ 2 - 1), abs_nonneg s, exp_pos M]
    nlinarith [exp_pos M, hδ₁_pos]

/-- **Hashorva auxiliary survival measure**: given `rightEndpoint μ = ⊤`,
`HasDeHaanAuxiliaryTail μ h`, and `c > 0`, there exists a Borel probability measure `ν` supported
on `(0, ∞)` (`ν (Iic 0) = 0`) with `rightEndpoint ν = ⊤`, `HasDeHaanAuxiliaryTail ν h`, and
`survivalFun ν u / (c * (u / h u) * survivalFun μ u) → 1` as `u → +∞`. -/
theorem exists_auxiliary_measure_hasDeHaanAuxiliaryTail {μ : Measure ℝ} {h : ℝ → ℝ}
    (htop : rightEndpoint μ = ⊤) (hh : HasDeHaanAuxiliaryTail μ h) {c : ℝ} (hc : 0 < c) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Iic 0) = 0 ∧
      rightEndpoint ν = ⊤ ∧ HasDeHaanAuxiliaryTail ν h ∧
      Tendsto (fun u ↦ survivalFun ν u / (c * (u / h u) * survivalFun μ u)) atTop (𝓝 1) := by
  set h₀ : ℝ → ℝ := meanResidualLife μ
  have hh₀_meas := measurable_meanResidualLife μ
  have hh₀ := hasDeHaanAuxiliaryTail_meanResidualLife htop hh
  have hh₀_rat := tendsto_meanResidualLife_div_scale_one htop hh
  obtain ⟨hh_pos, _⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh
  obtain ⟨hh₀_pos, _⟩ := (hasDeHaanAuxiliaryTail_atTop_iff htop).mp hh₀
  let g : ℝ → ℝ := fun t ↦ c * (t / (h₀ t) ^ 2) * survivalFun μ t
  have hg_nn : ∀ t ≥ 0, 0 ≤ g t := fun t ht ↦
    mul_nonneg (mul_nonneg hc.le (div_nonneg ht (sq_nonneg _))) (survivalFun_nonneg μ t)
  obtain ⟨⟨T₀, hT₀_pos, hg_int⟩, hg_asymp⟩ := tendsto_auxDensity_integral_div htop hh₀ hh₀_meas hc
  have hIT_lim : Tendsto (fun u ↦ ∫ t in Ioi u, g t) atTop (𝓝 0) := by
    have hprod := hg_asymp.mul
      ((tendsto_rpow_id_div_scale_mul_survivalFun_zero htop hh₀ 1).const_mul c)
    rw [one_mul, mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop T₀, hh₀_pos] with u hu hh₀u
    have hu_pos := hT₀_pos.trans_le hu
    have hSu_pos := survivalFun_pos_of_rightEndpoint_eq_top htop u
    have hh₀u' : h₀ u ≠ 0 := hh₀u.ne'
    rw [rpow_one]
    change (∫ t in Ioi u, g t) / (c * (u / h₀ u) * survivalFun μ u) *
        (c * ((u / h₀ u) * survivalFun μ u)) = ∫ t in Ioi u, g t
    field_simp [hc.ne', hu_pos.ne', hh₀u', hSu_pos.ne']
  obtain ⟨T, hT_ge, hT_lt1⟩ := ((eventually_ge_atTop T₀).and
    (hIT_lim.eventually (Iio_mem_nhds one_pos))).exists
  have hT_pos : 0 < T := hT₀_pos.trans_le hT_ge
  set I_T : ℝ := ∫ t in Ioi T, g t
  let f : ℝ → ℝ := fun t ↦ if T < t then g t else if 0 < t then (1 - I_T) / T else 0
  have hf_nn : ∀ t, 0 ≤ f t := fun t ↦ by
    dsimp only [f]; split_ifs with h1 h2
    · exact hg_nn t (hT_pos.trans h1).le
    · exact div_nonneg (by linarith) hT_pos.le
    · exact le_rfl
  have hf_eq_g : ∀ t ∈ Ioi T, f t = g t := fun t ht ↦ ite_eq_left ht
  have hf_eq_c : ∀ t ∈ Ioc 0 T, f t = (1 - I_T) / T := fun t ht ↦ by
    dsimp only [f]; rw [ite_eq_right (not_lt.mpr ht.2), ite_eq_left ht.1]
  have hf_eq_0 : ∀ t ∈ Iic 0, f t = 0 := fun t ht ↦ by
    dsimp only [f]; rw [ite_eq_right (by linarith [ht.out]), ite_eq_right (not_lt.mpr ht.out)]
  have hf_int_Ioc : IntegrableOn f (Ioc 0 T) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 - I_T) / T)).congr_fun
      (fun t ht ↦ (hf_eq_c t ht).symm) measurableSet_Ioc
  have hf_int_Ioi : IntegrableOn f (Ioi T) :=
    (hg_int T hT_ge).congr_fun (fun t ht ↦ (hf_eq_g t ht).symm) measurableSet_Ioi
  have hf_int_Iic : IntegrableOn f (Iic 0) :=
    (integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
      (fun t ht ↦ (hf_eq_0 t ht).symm) measurableSet_Iic
  have huniv : (Iic (0 : ℝ) ∪ Ioc 0 T) ∪ Ioi T = univ := by
    rw [Iic_union_Ioc_eq_Iic hT_pos.le, Iic_union_Ioi]
  have hf_int : Integrable f := by
    rw [← integrableOn_univ, ← huniv]; exact (hf_int_Iic.union hf_int_Ioc).union hf_int_Ioi
  have hf_integral : ∫ t, f t = 1 := by
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union (by rw [Iic_union_Ioc_eq_Iic hT_pos.le]; exact Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi (hf_int_Iic.union hf_int_Ioc) hf_int_Ioi,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hf_int_Iic hf_int_Ioc,
      setIntegral_congr_fun measurableSet_Iic hf_eq_0, integral_zero, zero_add,
      setIntegral_congr_fun measurableSet_Ioc hf_eq_c,
      setIntegral_congr_fun measurableSet_Ioi hf_eq_g]
    simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT_pos.le, sub_zero]
    rw [mul_div_cancel₀ _ hT_pos.ne']; ring
  let ν : Measure ℝ := volume.withDensity fun t ↦ ENNReal.ofReal (f t)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf_integral,
      ENNReal.ofReal_one]⟩
  have hν_Iic : ν (Iic 0) = 0 := by
    rw [withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic
        (fun t ht ↦ by rw [hf_eq_0 t ht, ENNReal.ofReal_zero]),
      lintegral_zero]
  have hν_surv : ∀ u ≥ T, survivalFun ν u = ∫ t in Ioi u, g t := fun u hu ↦ by
    rw [survivalFun_eq_measureReal_Ioi, TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ hf_nn) measurableSet_Ioi.nullMeasurableSet hf_int.integrableOn.aemeasurable]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hf_eq_g t (hu.trans_lt ht)
  have hν_asymp : Tendsto (fun u ↦ survivalFun ν u / (c * (u / h u) * survivalFun μ u))
      atTop (𝓝 1) := by
    have hquot := hg_asymp.div hh₀_rat one_ne_zero; rw [div_one] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop T, hh₀_pos, hh_pos] with u hu hh₀u hhu
    have hu_pos := hT_pos.trans_le hu; have hSu := survivalFun_pos_of_rightEndpoint_eq_top htop u
    have hh₀u' : h₀ u ≠ 0 := hh₀u.ne'
    dsimp only [Pi.div_apply]; rw [hν_surv u hu]
    change (∫ t in Ioi u, g t) / (c * (u / h₀ u) * survivalFun μ u) / (h₀ u / h u) =
      (∫ t in Ioi u, g t) / (c * (u / h u) * survivalFun μ u)
    field_simp [hc.ne', hu_pos.ne', hh₀u', hhu.ne', hSu.ne']
  have htransfer := hasDeHaanAuxiliaryTail_of_tendsto_mul_survivalFun (a := fun u ↦ c * (u / h u))
    one_pos htop hh
    (by filter_upwards [eventually_gt_atTop (0 : ℝ), hh_pos] with u hu hhu using by positivity)
    (fun y ↦ by
      have hu_rat : Tendsto (fun u ↦ (u + y * h u) / u) atTop (𝓝 1) := by
        have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_scale_div_id_zero htop hh).const_mul y)
        rw [mul_zero, add_zero] at h1
        exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by field_simp [hu.ne'])
      have hscale_inv : Tendsto (fun u ↦ h u / h (u + y * h u)) atTop (𝓝 1) := by
        have h1 := (tendsto_scale_shift_div_one htop hh y).inv₀ one_ne_zero; rw [inv_one] at h1
        exact h1.congr fun u ↦ inv_div (h (u + y * h u)) (h u)
      have hprod := hu_rat.mul hscale_inv; rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), hh_pos,
        (tendsto_add_mul_scale_atTop htop hh y).eventually hh_pos] with u hu hhu hhuy
      field_simp [hc.ne', hu.ne', hhu.ne', hhuy.ne'])
    hν_asymp
  exact ⟨ν, hν_prob, hν_Iic, htransfer.1, htransfer.2, hν_asymp⟩

/-! ### 5. Chi Radial Tail Asymptotics and Gumbel Scaling -/

private lemma chiPDFReal_shift_div_eq {k u y : ℝ} (hk : 0 < k) (hu : 0 < u) (hy : 0 < y) :
    u⁻¹ * chiPDFReal k 1 (u + y * u⁻¹) /
        ((u ^ (k - 2) / (2 ^ (k / 2 - 1) * Real.Gamma (k / 2))) * exp (-u ^ 2 / 2)) =
      (1 + y / u ^ 2) ^ (k - 1) * exp (-y) * exp (-y ^ 2 / (2 * u ^ 2)) := by
  have huy : 0 < u + y * u⁻¹ := by positivity
  have hGamma : 0 < Real.Gamma (k / 2) := Real.Gamma_pos_of_pos (half_pos hk)
  rw [chiPDFReal_of_pos hk one_pos huy]; simp only [div_one]
  have h1 : (u + y * u⁻¹) ^ (k - 1) = u ^ (k - 1) * (1 + y / u ^ 2) ^ (k - 1) := by
    rw [← mul_rpow hu.le (by positivity), mul_add, mul_one,
      show u * (y / u ^ 2) = y * u⁻¹ by field_simp [hu.ne']]
  have h2 : exp (-(u + y * u⁻¹) ^ 2 / 2) =
      exp (-u ^ 2 / 2) * exp (-y) * exp (-y ^ 2 / (2 * u ^ 2)) := by
    rw [← exp_add, ← exp_add]; congr 1; field_simp [hu.ne']; ring
  have h3 : (2 : ℝ) ^ (1 - k / 2) = ((2 : ℝ) ^ (k / 2 - 1))⁻¹ := by
    rw [← rpow_neg two_pos.le]; congr 1; ring
  have h4 : u⁻¹ * u ^ (k - 1) = u ^ (k - 2) := by
    rw [← rpow_neg_one, ← rpow_add hu]; congr 1; ring
  rw [h1, h2, h3]
  have h2ne : (2 : ℝ) ^ (k / 2 - 1) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hnum : u⁻¹ * (((2 : ℝ) ^ (k / 2 - 1))⁻¹ / Real.Gamma (k / 2) *
        (u ^ (k - 1) * (1 + y / u ^ 2) ^ (k - 1)) *
        (exp (-u ^ 2 / 2) * exp (-y) * exp (-y ^ 2 / (2 * u ^ 2)))) =
      ((u ^ (k - 2) / (2 ^ (k / 2 - 1) * Real.Gamma (k / 2))) * exp (-u ^ 2 / 2)) *
        ((1 + y / u ^ 2) ^ (k - 1) * exp (-y) * exp (-y ^ 2 / (2 * u ^ 2))) := by
    rw [← h4]; field_simp [h2ne, hGamma.ne']
  rw [hnum, mul_div_cancel_left₀ _ (by positivity)]

/-- Exact tail asymptotic for the standard chi distribution `chiMeasure k 1` (`k > 0`):
`survivalFun (chiMeasure k 1) u` is asymptotically equivalent to
`(u ^ (k - 2) / (2 ^ (k / 2 - 1) * Gamma (k / 2))) * exp (-u ^ 2 / 2)` as `u → +∞`. -/
theorem tendsto_survivalFun_chiMeasure {k : ℝ} (hk : 0 < k) :
    Tendsto (fun u ↦ survivalFun (chiMeasure k 1) u /
        ((u ^ (k - 2) / (2 ^ (k / 2 - 1) * Real.Gamma (k / 2))) * exp (-u ^ 2 / 2)))
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (chiMeasure k 1) := isProbabilityMeasure_chiMeasure hk.le one_pos
  have hdens : chiMeasure k 1 = volume.withDensity fun t ↦ ENNReal.ofReal (chiPDFReal k 1 t) := by
    rw [chiMeasure_eq_withDensity hk]; congr 1; funext t; exact chiPDF_eq_ofReal k 1 t
  have hpdf_int : Integrable (chiPDFReal k 1) :=
    TauCeti.MeasureTheory.integrable_of_eq_withDensity hdens
      (measurable_chiPDFReal k 1).aemeasurable (ae_of_all _ (chiPDFReal_nonneg k 1))
  let F : ℝ → ℝ → ℝ := fun u y ↦
    (1 + y / u ^ 2) ^ (k - 1) * exp (-y) * exp (-y ^ 2 / (2 * u ^ 2))
  set m : ℕ := Nat.ceil (max (k - 1) 0)
  let bound : ℝ → ℝ := fun y ↦ (1 + y) ^ m * exp (-y)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hexp_poly : ∀ j : ℕ, IntegrableOn (fun y : ℝ ↦ y ^ j * exp (-y)) (Ioi 0) := fun j ↦
      (Real.GammaIntegral_convergent (s := (j : ℝ) + 1) (by positivity)).congr_fun
        (fun y _ ↦ by dsimp only; rw [add_sub_cancel_right, rpow_natCast, mul_comm])
        measurableSet_Ioi
    have hpoly : bound = fun y ↦ ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (y ^ j * exp (-y)) := by
      ext y; dsimp only [bound]; rw [add_comm 1 y, add_pow, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpoly]
    induction Finset.range (m + 1) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hexp_poly a).const_mul _).add ih
  have hlim_int : Tendsto (fun u ↦ ∫ y in Ioi (0 : ℝ), F u y) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), exp (-y))) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun u ↦
        (by dsimp only [F]; fun_prop : Measurable (F u)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      have h1y_ge : (1 : ℝ) ≤ 1 + y / u ^ 2 := by linarith [div_nonneg hy.le (sq_nonneg u)]
      rw [Real.norm_of_nonneg (by dsimp only [F]; positivity)]
      have hexp2 : exp (-y ^ 2 / (2 * u ^ 2)) ≤ 1 :=
        exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) (by positivity))
      have hpow : (1 + y / u ^ 2) ^ (k - 1) ≤ (1 + y) ^ m := by
        have h1 := rpow_le_rpow_of_exponent_le h1y_ge (le_max_left (k - 1) 0)
        have h2 := rpow_le_rpow (by linarith : (0 : ℝ) ≤ 1 + y / u ^ 2)
          (by linarith [div_le_self hy.le (one_le_pow₀ hu : 1 ≤ u ^ 2)] : 1 + y / u ^ 2 ≤ 1 + y)
          (le_max_right (k - 1) 0)
        have h3 := rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + y)
          (Nat.le_ceil (max (k - 1) 0))
        exact (h1.trans h2).trans (by rwa [rpow_natCast] at h3)
      dsimp only [F, bound]
      exact (mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_right hpow (exp_pos _).le)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y _ ↦ ?_
      have hinv2 : Tendsto (fun u : ℝ ↦ (u ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      have h1 : Tendsto (fun u : ℝ ↦ (1 + y / u ^ 2) ^ (k - 1)) atTop (𝓝 1) := by
        have harg : Tendsto (fun u : ℝ ↦ 1 + y / u ^ 2) atTop (𝓝 1) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv2.const_mul y)
        simpa using harg.rpow_const (p := k - 1) (Or.inl one_ne_zero)
      have h2 : Tendsto (fun u : ℝ ↦ exp (-y ^ 2 / (2 * u ^ 2))) atTop (𝓝 1) := by
        have harg : Tendsto (fun u : ℝ ↦ -y ^ 2 / (2 * u ^ 2)) atTop (𝓝 0) := by
          have h0 := hinv2.const_mul (-y ^ 2 / 2); rw [mul_zero] at h0
          exact h0.congr fun u ↦ by ring
        simpa only [Function.comp_def, exp_zero] using (continuous_exp.tendsto 0).comp harg
      simpa [F] using (h1.mul tendsto_const_nhds).mul h2
  rw [show ∫ y in Ioi (0 : ℝ), exp (-y) = 1 by
    simpa [Real.Gamma_one] using (Real.Gamma_eq_integral one_pos).symm] at hlim_int
  refine hlim_int.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hsurv_eq : survivalFun (chiMeasure k 1) u = ∫ t in Ioi u, chiPDFReal k 1 t := by
    rw [survivalFun_eq_measureReal_Ioi, hdens]
    exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ (chiPDFReal_nonneg k 1)) measurableSet_Ioi.nullMeasurableSet
      hpdf_int.integrableOn.aemeasurable
  have hshift : ∫ t in Ioi u, chiPDFReal k 1 t = ∫ z in Ioi (0 : ℝ), chiPDFReal k 1 (u + z) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_left_eq_self (fun t ↦ (Ioi u).indicator (chiPDFReal k 1) t) u]
    congr 1; ext z
    by_cases hz : 0 < z <;> simp [indicator, hz, lt_add_iff_pos_right]
  have hsub : ∫ t in Ioi u, chiPDFReal k 1 t =
      u⁻¹ * ∫ y in Ioi (0 : ℝ), chiPDFReal k 1 (u + y * u⁻¹) := by
    have hmul := MeasureTheory.integral_comp_mul_right_Ioi' (fun z ↦ chiPDFReal k 1 (u + z))
      (0 : ℝ) (inv_pos.mpr hu)
    simp only [zero_mul, smul_eq_mul] at hmul
    rw [hshift, hmul]
  rw [hsurv_eq, hsub, mul_div_right_comm, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  dsimp only [F]; rw [← chiPDFReal_shift_div_eq hk hu hy]; ring

/-- Every positive-degree chi distribution `chiMeasure k 1` has infinite right endpoint. -/
theorem rightEndpoint_chiMeasure {k : ℝ} (hk : 0 < k) :
    rightEndpoint (chiMeasure k 1) = ⊤ :=
  rightEndpoint_eq_top_of_tendsto_div_pos one_pos
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hu ↦ by
      have := Real.Gamma_pos_of_pos (half_pos hk); positivity)
    (tendsto_survivalFun_chiMeasure hk)

/-- Every positive-degree chi distribution `chiMeasure k 1` satisfies `HasDeHaanAuxiliaryTail` with
auxiliary scale `fun u ↦ u⁻¹` (reciprocal scaling `w u = u`). -/
theorem hasDeHaanAuxiliaryTail_chiMeasure {k : ℝ} (hk : 0 < k) :
    HasDeHaanAuxiliaryTail (chiMeasure k 1) (fun u ↦ u⁻¹) := by
  have htop := rightEndpoint_chiMeasure hk
  refine (hasDeHaanAuxiliaryTail_atTop_iff htop).mpr
    ⟨(eventually_gt_atTop (0 : ℝ)).mono fun _ hu ↦ inv_pos.mpr hu, fun y ↦ ?_⟩
  let g : ℝ → ℝ := fun u ↦
    (u ^ (k - 2) / (2 ^ (k / 2 - 1) * Real.Gamma (k / 2))) * exp (-u ^ 2 / 2)
  have hGamma := Real.Gamma_pos_of_pos (half_pos hk)
  have hg_pos : ∀ u > 0, 0 < g u := fun u hu ↦ by dsimp only [g]; positivity
  have hasymp : Tendsto (fun u ↦ survivalFun (chiMeasure k 1) u / g u) atTop (𝓝 1) :=
    tendsto_survivalFun_chiMeasure hk
  have hshift : Tendsto (fun u : ℝ ↦ u + y * u⁻¹) atTop atTop :=
    tendsto_id.atTop_add (by simpa using tendsto_inv_atTop_zero.const_mul y)
  have hinv2 : Tendsto (fun u : ℝ ↦ (u ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hg_rat : Tendsto (fun u ↦ g (u + y * u⁻¹) / g u) atTop (𝓝 (exp (-y))) := by
    have h1 : Tendsto (fun u : ℝ ↦ (1 + y / u ^ 2) ^ (k - 2)) atTop (𝓝 1) := by
      have harg : Tendsto (fun u : ℝ ↦ 1 + y / u ^ 2) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv2.const_mul y)
      simpa using harg.rpow_const (p := k - 2) (Or.inl one_ne_zero)
    have h2 : Tendsto (fun u : ℝ ↦ exp (-y - y ^ 2 / (2 * u ^ 2))) atTop (𝓝 (exp (-y))) := by
      have harg : Tendsto (fun u : ℝ ↦ -y - y ^ 2 / (2 * u ^ 2)) atTop (𝓝 (-y)) := by
        have h0 : Tendsto (fun u : ℝ ↦ y ^ 2 / (2 * u ^ 2)) atTop (𝓝 0) := by
          have hm := hinv2.const_mul (y ^ 2 / 2); rw [mul_zero] at hm
          exact hm.congr fun u ↦ by ring
        simpa using (tendsto_const_nhds (x := -y)).sub h0
      exact (continuous_exp.tendsto (-y)).comp harg
    have hprod := h1.mul h2; rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hshift.eventually (eventually_gt_atTop (0 : ℝ))] with u hu huy
    dsimp only [g]
    have hpow : (u + y * u⁻¹) ^ (k - 2) / u ^ (k - 2) = (1 + y / u ^ 2) ^ (k - 2) := by
      rw [← div_rpow huy.le hu.le]; congr 1; field_simp [hu.ne']
    have hexp : exp (-(u + y * u⁻¹) ^ 2 / 2) / exp (-u ^ 2 / 2) =
        exp (-y - y ^ 2 / (2 * u ^ 2)) := by rw [← exp_sub]; congr 1; field_simp [hu.ne']; ring
    rw [← hpow, ← hexp]
    have hC_ne : (2 : ℝ) ^ (k / 2 - 1) * Real.Gamma (k / 2) ≠ 0 := by positivity
    field_simp [hC_ne, (rpow_pos_of_pos hu (k - 2)).ne', (exp_pos _).ne']
  have hcomb := ((hasymp.comp hshift).mul hg_rat).div hasymp one_ne_zero
  rw [one_mul, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hshift.eventually (eventually_gt_atTop (0 : ℝ))] with u hu huy
  dsimp only [Pi.div_apply, Function.comp_apply]
  have hgu := (hg_pos u hu).ne'; have hguy := (hg_pos (u + y * u⁻¹) huy).ne'
  rw [div_mul_div_comm, mul_comm (g (u + y * u⁻¹)) (g u), mul_div_mul_right _ _ hguy,
    div_div_div_cancel_right₀ hgu]

/-- Every positive-degree chi distribution `chiMeasure k 1` belongs to the Gumbel maximum domain of
attraction `InMaxDomainOfAttraction (chiMeasure k 1) (gumbelMeasure 0 1)`. -/
theorem inMaxDomainOfAttraction_chiMeasure {k : ℝ} (hk : 0 < k) :
    InMaxDomainOfAttraction (chiMeasure k 1) (gumbelMeasure 0 1) := by
  let _ : IsProbabilityMeasure (chiMeasure k 1) := isProbabilityMeasure_chiMeasure hk.le one_pos
  exact (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail _).mpr
    ⟨_, hasDeHaanAuxiliaryTail_chiMeasure hk⟩

end ProbabilityTheory
