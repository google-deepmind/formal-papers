module

public import PaperLib.Probability.ExtremeValue.MaxStability
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.GeneralizedPareto.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.ExtremeValue.ThresholdExcess
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.GeneralizedPareto.Cdf
import TauCeti.Probability.Distributions.Weibull.Hazard

/-!
# De Haan Auxiliary Tails, Von Mises's Criterion, and Gaussian Maxima
De Haan auxiliary tail condition `HasDeHaanAuxiliaryTail`, Gnedenko–de Haan auxiliary-function and
quantile characterizations of the Gumbel domain of attraction `InMaxDomainOfAttraction μ
(gumbelMeasure 0 1)`, Von Mises's reciprocal-hazard differential criterion, two-sided Gaussian
Mills' ratio bounds, and Gumbel attraction of Gaussian, exponential, and Weibull laws.

## Main declarations
* `ProbabilityTheory.HasDeHaanAuxiliaryTail`,
  `ProbabilityTheory.inMaxDomainOfAttraction_gumbelMeasure_iff`,
  `ProbabilityTheory.tfae_inMaxDomainOfAttraction_gumbelMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail`,
  `ProbabilityTheory.inMaxDomainOfAttraction_gumbelMeasure_iff_quantile`.
* `ProbabilityTheory.hasDeHaanAuxiliaryTail_of_vonMises`,
  `ProbabilityTheory.inMaxDomainOfAttraction_gumbelMeasure_of_vonMises`.
* `ProbabilityTheory.sub_inv_cube_mul_gaussianPDFReal_le_one_sub_cdf`,
  `ProbabilityTheory.one_sub_cdf_gaussianReal_zero_one_le_inv_mul`,
  `ProbabilityTheory.tendsto_mul_one_sub_cdf_div_gaussianPDFReal_zero_one`,
  `ProbabilityTheory.inMaxDomainOfAttraction_gaussianReal`,
  `ProbabilityTheory.inMaxDomainOfAttraction_expMeasure`,
  `ProbabilityTheory.inMaxDomainOfAttraction_weibullMeasure`.
-/

public section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. De Haan Auxiliary Tail Condition -/

/-- The *de Haan auxiliary tail condition* for a measure `μ` on `ℝ` with auxiliary scale function `h
: ℝ → ℝ`: `0 < h t` eventually along `rightEndpointLeftFilter μ` and, for every `y : ℝ`,
`survivalFun μ (t + y * h t) / survivalFun μ t → exp (-y)` along `rightEndpointLeftFilter μ`. -/
def HasDeHaanAuxiliaryTail (μ : Measure ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ᶠ t in rightEndpointLeftFilter μ, 0 < h t) ∧
    ∀ y : ℝ, Tendsto (fun t ↦ survivalFun μ (t + y * h t) / survivalFun μ t)
      (rightEndpointLeftFilter μ) (𝓝 (exp (-y)))

/-- Equivalence characterization of `HasDeHaanAuxiliaryTail`. -/
@[simp, grind =] theorem hasDeHaanAuxiliaryTail_iff {μ : Measure ℝ} {h : ℝ → ℝ} :
    HasDeHaanAuxiliaryTail μ h ↔ (∀ᶠ t in rightEndpointLeftFilter μ, 0 < h t) ∧
      ∀ y : ℝ, Tendsto (fun t ↦ survivalFun μ (t + y * h t) / survivalFun μ t)
        (rightEndpointLeftFilter μ) (𝓝 (exp (-y))) := Iff.rfl

/-- Every positive-rate exponential law `expMeasure r` (`0 < r`) satisfies `HasDeHaanAuxiliaryTail`
with constant auxiliary scale `fun _ ↦ r⁻¹`. -/
theorem hasDeHaanAuxiliaryTail_expMeasure {r : ℝ} (hr : 0 < r) : HasDeHaanAuxiliaryTail (expMeasure
    r) (fun _ ↦ r⁻¹) := by
  have htop := (rightEndpoint_eq_top_iff _).mpr (cdf_expMeasure_lt_one hr)
  refine hasDeHaanAuxiliaryTail_iff.mpr ⟨Eventually.of_forall fun _ ↦ inv_pos.mpr hr, fun y ↦ ?_⟩
  rw [rightEndpointLeftFilter_of_eq_top htop]; refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max 0 (-y * r⁻¹))] with t ht
  rw [survivalFun_expMeasure_of_nonneg hr ((le_max_right 0 _).trans ht |> fun h ↦ by linarith),
    survivalFun_expMeasure_of_nonneg hr ((le_max_left 0 _).trans ht), ← exp_sub]
  congr 1; field_simp [hr.ne']; ring

/-! ### 2. Gnedenko–de Haan Auxiliary-Function Characterization of Gumbel Attraction -/

/-- For any location `m : ℝ` and positive scale `0 < s`, membership in `InMaxDomainOfAttraction μ`
for `gumbelMeasure m s` is equivalent to membership for `gumbelMeasure 0 1`. -/
theorem inMaxDomainOfAttraction_gumbelMeasure_iff (μ : Measure ℝ) {s : ℝ} (hs : 0 < s) (m : ℝ) :
    InMaxDomainOfAttraction μ (gumbelMeasure m s) ↔ InMaxDomainOfAttraction μ (gumbelMeasure 0 1) :=
    by
  simpa only [generalizedExtremeValueMeasure_zero] using
    inMaxDomainOfAttraction_generalizedExtremeValueMeasure_iff μ hs m 0

/-- For any location `m : ℝ` and positive scale `0 < s`, `InMaxDomainOfAttraction μ` for
`generalizedExtremeValueMeasure m s 0` is equivalent to `gumbelMeasure 0 1`. -/
theorem inMaxDomainOfAttraction_generalizedExtremeValueMeasure_zero_iff (μ : Measure ℝ) {s : ℝ} (hs
    : 0 < s) (m : ℝ) : InMaxDomainOfAttraction μ (generalizedExtremeValueMeasure m s 0) ↔
    InMaxDomainOfAttraction μ (gumbelMeasure 0 1) := by
  rw [generalizedExtremeValueMeasure_zero]; exact inMaxDomainOfAttraction_gumbelMeasure_iff μ hs m

private theorem tendsto_survivalFun_zero_of_hasDeHaanAuxiliaryTail {μ : Measure ℝ} {h : ℝ → ℝ} (hh :
    HasDeHaanAuxiliaryTail μ h) : Tendsto (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 0) := by
  obtain ⟨_, hlim⟩ := hasDeHaanAuxiliaryTail_iff.mp hh
  let Sset : Set ℝ := survivalFun μ '' {t : ℝ | (t : EReal) < rightEndpoint μ}
  obtain ⟨t₀, ht₀⟩ := (eventually_cdf_lt_one_rightEndpointLeftFilter μ).exists
  have hS_ne : Sset.Nonempty := ⟨survivalFun μ t₀, t₀, (coe_lt_rightEndpoint_iff μ).mpr ht₀, rfl⟩
  have hS_bdd : BddBelow Sset := ⟨0, by rintro _ ⟨t, -, rfl⟩; exact survivalFun_nonneg μ t⟩
  let L : ℝ := sInf Sset
  have hlim_L : Tendsto (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 L) :=
    tendsto_order.2 ⟨fun c hc ↦ (eventually_cdf_lt_one_rightEndpointLeftFilter μ).mono fun t ht ↦
      hc.trans_le (csInf_le hS_bdd ⟨t, (coe_lt_rightEndpoint_iff μ).mpr ht, rfl⟩), fun d hd ↦ by
      obtain ⟨_, ⟨t₁, ht₁, rfl⟩, ht₁d⟩ := exists_lt_of_csInf_lt hS_ne hd
      exact (eventually_gt_rightEndpointLeftFilter ht₁).mono fun t ht ↦
        (antitone_survivalFun μ ht.le).trans_lt ht₁d⟩
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne
      (le_csInf hS_ne (by rintro _ ⟨t, -, rfl⟩; exact survivalFun_nonneg μ t)) (Ne.symm hne)
    let r : ℝ := (1 + exp (-1)) / 2; have hr_pos : 0 < r := by dsimp [r]; positivity
    have hexp1 : exp (-1 : ℝ) < 1 := exp_lt_one_iff.mpr (by norm_num)
    have hexp_lt_r : exp (-1 : ℝ) < r := by dsimp [r]; linarith
    have hr_lt1 : r < 1 := by dsimp [r]; linarith
    have hev : ∀ᶠ t in rightEndpointLeftFilter μ, cdf μ t < 1 ∧
        0 < survivalFun μ (t + 1 * h t) / survivalFun μ t ∧
        survivalFun μ (t + 1 * h t) / survivalFun μ t < r ∧ survivalFun μ t < L / r := by
      filter_upwards [eventually_cdf_lt_one_rightEndpointLeftFilter μ,
        (hlim 1).eventually (Ioo_mem_nhds (exp_pos _) hexp_lt_r),
        hlim_L.eventually (Iio_mem_nhds (show L < L / r from
          (lt_div_iff₀ hr_pos).mpr (by nlinarith)))]
        with t ht hrat hclose using ⟨ht, hrat.1, hrat.2, hclose⟩
    obtain ⟨t, ht_cdf, hrat_pos, hrat_lt, hclose⟩ := hev.exists
    have hSt_pos := survivalFun_pos_iff_cdf_lt_one.mpr ht_cdf
    have hS1_pos : 0 < survivalFun μ (t + 1 * h t) := by
      linarith [(lt_div_iff₀ hSt_pos).mp hrat_pos]
    have hL_le : L ≤ survivalFun μ (t + 1 * h t) := csInf_le hS_bdd ⟨t + 1 * h t,
      (coe_lt_rightEndpoint_iff μ).mpr (survivalFun_pos_iff_cdf_lt_one.mp hS1_pos), rfl⟩
    linarith [(div_lt_iff₀ hSt_pos).mp hrat_lt, (lt_div_iff₀ hr_pos).mp hclose]
  rwa [hL_zero] at hlim_L

private theorem tendsto_quantile_and_mul_survivalFun_of_hasDeHaanAuxiliaryTail
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hh : HasDeHaanAuxiliaryTail μ h) :
    let b : ℕ → ℝ := fun n ↦ μ.quantile (1 - (n : ℝ)⁻¹)
    let a : ℕ → ℝ := fun n ↦ if 2 ≤ n ∧ 0 < h (b n) then h (b n) else 1
    (∀ᶠ n : ℕ in atTop, 0 < h (b n)) ∧
      ∀ x : ℝ, Tendsto (fun n : ℕ ↦ cdf μ (b n + a n * x) ^ n) atTop (𝓝 (exp (-exp (-x)))) := by
  intro b a; have hS_zero := tendsto_survivalFun_zero_of_hasDeHaanAuxiliaryTail hh
  obtain ⟨hh_pos, hlim⟩ := hasDeHaanAuxiliaryTail_iff.mp hh
  have hlevel : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ)⁻¹) atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_gt_atTop 0).mono fun n hn ↦
      mem_Iio.mpr (by linarith [inv_pos.mpr (Nat.cast_pos.mpr hn : (0 : ℝ) < n)])⟩
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hp_mem : ∀ᶠ n : ℕ in atTop, 0 < 1 - (n : ℝ)⁻¹ ∧ 1 - (n : ℝ)⁻¹ < 1 :=
    (eventually_ge_atTop (2 : ℕ)).mono fun n hn ↦ by
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      exact ⟨by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < n)],
        by linarith [inv_pos.mpr (by linarith : (0 : ℝ) < n)]⟩
  have hcdf_lt1 : ∀ᶠ n : ℕ in atTop, cdf μ (b n) < 1 := by
    filter_upwards [hp_mem, eventually_gt_atTop 0] with n hn hn0
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
    obtain ⟨u, hu_lt1, hu_small⟩ := ((eventually_cdf_lt_one_rightEndpointLeftFilter μ).and
      (hS_zero.eventually (Iio_mem_nhds (by positivity : 0 < (2 * (n : ℝ))⁻¹)))).exists
    have hhalf : (2 * (n : ℝ))⁻¹ ≤ (n : ℝ)⁻¹ := inv_anti₀ hnR (by linarith)
    exact (monotone_cdf μ ((Measure.quantile_le_iff μ hn.1 hn.2).mpr
      (by rw [survivalFun_def] at hu_small; linarith))).trans_lt hu_lt1
  have hb_end := tendsto_rightEndpointLeftFilter_of_tendsto_lt
    ((tendsto_quantile_nhdsLT_one_rightEndpoint μ).comp hlevel) hcdf_lt1
  have hhb_pos : ∀ᶠ n : ℕ in atTop, 0 < h (b n) := hb_end.eventually hh_pos
  have ha_eq : a =ᶠ[atTop] fun n ↦ h (b n) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ), hhb_pos] with _ hn hp; exact ite_eq_left ⟨hn, hp⟩
  have hn_surv : Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (b n)) atTop (𝓝 1) := by
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
    · rcases le_or_gt c 0 with hc0 | hc_pos
      · filter_upwards [hcdf_lt1, eventually_gt_atTop 0] with n hlt1 hn0
        exact hc0.trans_lt (mul_pos (Nat.cast_pos.mpr hn0)
          (survivalFun_pos_iff_cdf_lt_one.mpr hlt1))
      · have hlog_pos : 0 < -log c := neg_pos.mpr (log_neg hc_pos hc)
        let ε : ℝ := (-log c) / 2; have hε_pos : 0 < ε := half_pos hlog_pos
        have hexp_lt : exp ε < c⁻¹ := by
          rw [← exp_log hc_pos, ← exp_neg]; exact exp_lt_exp.mpr (half_lt_self hlog_pos)
        have hrat_eps := (hlim (-ε)).comp hb_end; rw [neg_neg] at hrat_eps
        filter_upwards [hp_mem, hcdf_lt1, hhb_pos, eventually_gt_atTop 0,
          hrat_eps.eventually (Iio_mem_nhds hexp_lt)] with n hn hlt1 hhbn hn0 hrat
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
        have hSb_pos : 0 < survivalFun μ (b n) := survivalFun_pos_iff_cdf_lt_one.mpr hlt1
        have hsurv_step : (n : ℝ)⁻¹ < survivalFun μ (b n + -ε * h (b n)) := by
          have hlt_b : b n + -ε * h (b n) < b n := by nlinarith
          rw [survivalFun_def]; linarith [(Measure.lt_quantile_iff μ hn.1 hn.2).mp hlt_b]
        have h2 : ((n : ℝ) * survivalFun μ (b n))⁻¹ < c⁻¹ := by
          simpa [mul_inv_rev, div_eq_mul_inv, mul_comm] using
            ((div_lt_div_iff_of_pos_right hSb_pos).mpr hsurv_step).trans hrat
        exact (inv_lt_inv₀ (mul_pos hnR hSb_pos) hc_pos).mp h2
    · filter_upwards [hp_mem, eventually_gt_atTop 0] with n hn hn0
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
      have hS_le : survivalFun μ (b n) ≤ (n : ℝ)⁻¹ := by
        rw [survivalFun_def]; linarith [Measure.le_cdf_quantile μ hn.2]
      exact ((mul_le_mul_of_nonneg_left hS_le hnR.le).trans_eq
        (mul_inv_cancel₀ hnR.ne')).trans_lt hd
  refine ⟨hhb_pos, fun x ↦ ?_⟩
  rw [tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
    (Eventually.of_forall fun _ ↦ ⟨cdf_nonneg μ _, cdf_le_one μ _⟩)]
  have hprod := hn_surv.mul ((hlim x).comp hb_end); rw [one_mul] at hprod
  refine hprod.congr' ?_; filter_upwards [hcdf_lt1, ha_eq] with n hlt1 han
  have hSb_ne := (survivalFun_pos_iff_cdf_lt_one.mpr hlt1).ne'
  dsimp only [Function.comp_apply]; rw [han, mul_comm (h (b n)) x, ← survivalFun_def]
  change (n : ℝ) * survivalFun μ (b n) *
    (survivalFun μ (b n + x * h (b n)) / survivalFun μ (b n)) = _; field_simp [hSb_ne]

private theorem exists_hasDeHaanAuxiliaryTail_of_inMaxDomainOfAttraction {μ : Measure ℝ} (hdoa :
    InMaxDomainOfAttraction μ (gumbelMeasure 0 1)) : ∃ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ h := by
  obtain ⟨a, b, hdoa_ab⟩ := inMaxDomainOfAttraction_iff.mp hdoa
  obtain ⟨_, _, ha_pos, hlim⟩ := inMaxDomainOfAttractionAlong_iff.mp hdoa_ab
  let _ := isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  have hcont_gum : Continuous (cdf (gumbelMeasure 0 1)) := by
    rw [funext (cdf_gumbelMeasure_eq zero_lt_one 0)]; fun_prop
  have htail (z : ℝ) :
      Tendsto (fun n : ℕ ↦ (n : ℝ) * survivalFun μ (b n + a n * z)) atTop (𝓝 (exp (-z))) := by
    have hcdf_eq : cdf (gumbelMeasure 0 1) z = exp (-exp (-z)) := by
      simpa using cdf_gumbelMeasure_eq zero_lt_one 0 z
    have hm := (tendsto_cdf_pow_iff_tendsto_mul_one_sub_cdf a b (hcdf_eq ▸ exp_pos _)).mp
      (hlim z hcont_gum.continuousAt)
    simp_rw [← survivalFun_def] at hm; rwa [hcdf_eq, log_exp, neg_neg] at hm
  have hS_zero : Tendsto (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    have h0 := htail 0; rw [neg_zero, exp_zero] at h0
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((h0.eventually (Ioo_mem_nhds zero_lt_one one_lt_two)).and
      (eventually_gt_atTop (⌈2 / δ⌉₊ + 1)))
    obtain ⟨⟨h1, h2⟩, hNgt⟩ := hN N le_rfl; rw [mul_zero, add_zero] at h1 h2
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_trans (Nat.succ_pos _) hNgt)
    have hSN_pos : 0 < survivalFun μ (b N) := pos_of_mul_pos_right h1 hNpos.le
    have hSN_lt : survivalFun μ (b N) < δ := by
      have hδN := (div_lt_iff₀ hδ).mp (by linarith [Nat.le_ceil (2 / δ),
        (by exact_mod_cast hNgt.le : (⌈2 / δ⌉₊ : ℝ) + 1 ≤ N)] : 2 / δ < (N : ℝ))
      nlinarith
    filter_upwards [eventually_gt_rightEndpointLeftFilter
      ((coe_lt_rightEndpoint_iff μ).mpr (survivalFun_pos_iff_cdf_lt_one.mp hSN_pos))] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (survivalFun_nonneg μ t)]
    exact (antitone_survivalFun μ ht.le).trans_lt hSN_lt
  let nu : ℝ → ℕ := fun t ↦ max ⌊(survivalFun μ t)⁻¹⌋₊ 1; let h : ℝ → ℝ := fun t ↦ a (nu t)
  have hh_pos (t : ℝ) : 0 < h t := ha_pos (nu t) (le_max_right _ _)
  have hS_pos_ev : ∀ᶠ t in rightEndpointLeftFilter μ, 0 < survivalFun μ t :=
    (eventually_cdf_lt_one_rightEndpointLeftFilter μ).mono fun _ ht ↦
      survivalFun_pos_iff_cdf_lt_one.mpr ht
  have hnu_atTop : Tendsto nu (rightEndpointLeftFilter μ) atTop := tendsto_atTop.mpr fun m ↦ by
    have hinv : Tendsto (fun t ↦ (survivalFun μ t)⁻¹) (rightEndpointLeftFilter μ) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hS_zero, hS_pos_ev⟩)
    filter_upwards [hinv.eventually (eventually_ge_atTop ((m : ℝ) + 1))] with t ht
    exact le_trans (Nat.le_floor (by linarith)) (le_max_left _ _)
  have hnu_mul : Tendsto (fun t ↦ (nu t : ℝ) * survivalFun μ t)
      (rightEndpointLeftFilter μ) (𝓝 1) := by
    have h_bounds : ∀ᶠ t in rightEndpointLeftFilter μ,
        1 - survivalFun μ t ≤ (nu t : ℝ) * survivalFun μ t ∧ (nu t : ℝ) * survivalFun μ t ≤ 1 := by
      filter_upwards [hS_pos_ev, hS_zero.eventually (Iio_mem_nhds zero_lt_one)] with t hpos hlt1
      rw [show nu t = ⌊(survivalFun μ t)⁻¹⌋₊ from
        max_eq_left (Nat.le_floor (by exact_mod_cast (one_le_inv₀ hpos).mpr hlt1.le))]
      have h1 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (survivalFun μ t)⁻¹).le hpos.le
      have h2 := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hpos.le)) hpos.le
      rw [inv_mul_cancel₀ hpos.ne', add_mul, one_mul] at h1; rw [inv_mul_cancel₀ hpos.ne'] at h2
      exact ⟨by linarith, h2⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hS_zero)
      tendsto_const_nhds (h_bounds.mono fun _ hb ↦ hb.1) (h_bounds.mono fun _ hb ↦ hb.2)
  have hshift_zero : Tendsto (fun t ↦ (t - b (nu t)) / h t) (rightEndpointLeftFilter μ) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let δ : ℝ := ε / 2; have hδ_pos : 0 < δ := half_pos hε; have hδ_lt_ε : δ < ε := half_lt_self hε
    have ht_lt : exp (-δ) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hδ_pos)
    have ht_gt : 1 < exp (- -δ) := by rw [neg_neg]; exact one_lt_exp_iff.mpr hδ_pos
    filter_upwards [
      (hnu_mul.sub ((htail δ).comp hnu_atTop)).eventually (Ioi_mem_nhds (sub_pos.mpr ht_lt)),
      (((htail (-δ)).comp hnu_atTop).sub hnu_mul).eventually (Ioi_mem_nhds (sub_pos.mpr ht_gt)),
      hnu_atTop.eventually (eventually_gt_atTop 0)] with t h1 h2 hnu0
    have hnR_pos : (0 : ℝ) < nu t := Nat.cast_pos.mpr hnu0
    have ht_lt_b : t < b (nu t) + h t * δ := by
      by_contra! hge; have hle := mul_le_mul_of_nonneg_left (antitone_survivalFun μ hge) hnR_pos.le
      have h1' : 0 < (nu t : ℝ) * survivalFun μ t -
        (nu t : ℝ) * survivalFun μ (b (nu t) + h t * δ) := h1; linarith
    have ht_gt_b : b (nu t) + h t * (-δ) < t := by
      by_contra! hle'
      have hle := mul_le_mul_of_nonneg_left (antitone_survivalFun μ hle') hnR_pos.le
      have h2' : 0 < (nu t : ℝ) * survivalFun μ (b (nu t) + h t * (-δ)) -
        (nu t : ℝ) * survivalFun μ t := h2; linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (hh_pos t), div_lt_iff₀ (hh_pos t), abs_lt]
    exact ⟨by nlinarith [hh_pos t, hδ_lt_ε], by nlinarith [hh_pos t, hδ_lt_ε]⟩
  refine ⟨h, hasDeHaanAuxiliaryTail_iff.mpr ⟨Eventually.of_forall hh_pos, fun y ↦ ?_⟩⟩
  have hnum : Tendsto (fun t ↦ (nu t : ℝ) * survivalFun μ (t + y * h t))
      (rightEndpointLeftFilter μ) (𝓝 (exp (-y))) := tendsto_order.2 ⟨fun c hc ↦ ?_, fun d hd ↦ ?_⟩
  · have hquot := hnum.div hnu_mul one_ne_zero; rw [div_one] at hquot
    exact hquot.congr' ((hnu_atTop.eventually (eventually_gt_atTop 0)).mono fun _ hnu0 ↦
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hnu0.ne'))
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (((continuous_exp.comp continuous_neg).continuousAt (x := y)).eventually (Ioi_mem_nhds hc))
    have hc_p : c < exp (-(y + r / 2)) := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)
    filter_upwards [hshift_zero.eventually (Iio_mem_nhds (half_pos hr)),
      ((htail (y + r / 2)).comp hnu_atTop).eventually (Ioi_mem_nhds hc_p)] with t hsh hlim_t
    exact lt_of_lt_of_le hlim_t (mul_le_mul_of_nonneg_left (antitone_survivalFun μ
      (by linarith [(div_lt_iff₀ (hh_pos t)).mp hsh])) (Nat.cast_nonneg _))
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (((continuous_exp.comp continuous_neg).continuousAt (x := y)).eventually (Iio_mem_nhds hd))
    have hd_m : exp (-(y - r / 2)) < d := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr)
    filter_upwards [hshift_zero.eventually (Ioi_mem_nhds (neg_neg_of_pos (half_pos hr))),
      ((htail (y - r / 2)).comp hnu_atTop).eventually (Iio_mem_nhds hd_m)] with t hsh hlim_t
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (antitone_survivalFun μ
      (by linarith [(lt_div_iff₀ (hh_pos t)).mp hsh])) (Nat.cast_nonneg _)) hlim_t

/-- **Gnedenko–de Haan auxiliary-function theorem** (`List.TFAE` form): for any Borel probability
measure `μ` on `ℝ`, the following three statements are equivalent:
1. `InMaxDomainOfAttraction μ (gumbelMeasure 0 1)`;
2. `∃ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ h`;
3. `∃ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ h`, and for every `h` satisfying
   `HasDeHaanAuxiliaryTail μ h`, setting `b n = μ.quantile (1 - (n : ℝ)⁻¹)` and
   `a n = if 2 ≤ n ∧ 0 < h (b n) then h (b n) else 1`, one has `0 < h (b n)` eventually and
   `cdf μ (b n + a n * x) ^ n → exp (-exp (-x))` for every `x : ℝ`. -/
theorem tfae_inMaxDomainOfAttraction_gumbelMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    List.TFAE [ InMaxDomainOfAttraction μ (gumbelMeasure 0 1), ∃ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ
    h, (∃ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ h) ∧ ∀ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ h → (∀ᶠ n :
    ℕ in atTop, 0 < h (μ.quantile (1 - (n : ℝ)⁻¹))) ∧ ∀ x : ℝ, Tendsto (fun n : ℕ ↦ cdf μ
    (μ.quantile (1 - (n : ℝ)⁻¹) + (if 2 ≤ n ∧ 0 < h (μ.quantile (1 - (n : ℝ)⁻¹)) then h (μ.quantile
    (1 - (n : ℝ)⁻¹)) else 1) * x) ^ n) atTop (𝓝 (exp (-exp (-x)))) ] := by
  let _ := isProbabilityMeasure_gumbelMeasure zero_lt_one 0
  tfae_have 1 → 2
  | hdoa => exists_hasDeHaanAuxiliaryTail_of_inMaxDomainOfAttraction hdoa
  tfae_have 2 → 3
  | ⟨h, hh⟩ => ⟨⟨h, hh⟩, fun _ hh' ↦
      tendsto_quantile_and_mul_survivalFun_of_hasDeHaanAuxiliaryTail hh'⟩
  tfae_have 3 → 1
  | ⟨⟨h, hh⟩, hquant⟩ => by
    obtain ⟨_, hlim⟩ := hquant h hh
    refine inMaxDomainOfAttraction_iff.mpr ⟨fun n ↦
      if 2 ≤ n ∧ 0 < h (μ.quantile (1 - (n : ℝ)⁻¹)) then h (μ.quantile (1 - (n : ℝ)⁻¹)) else 1,
      fun n ↦ μ.quantile (1 - (n : ℝ)⁻¹),
      inMaxDomainOfAttractionAlong_iff.mpr ⟨inferInstance, inferInstance,
        fun _ _ ↦ by split_ifs with hc; exacts [hc.2, zero_lt_one],
        fun x _ ↦ by simpa [cdf_gumbelMeasure_eq zero_lt_one 0 x] using hlim x⟩⟩
  tfae_finish

/-- Pairwise equivalence between `InMaxDomainOfAttraction μ (gumbelMeasure 0 1)` and existence of a
de Haan auxiliary tail function `HasDeHaanAuxiliaryTail μ h`. -/
theorem inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : InMaxDomainOfAttraction μ (gumbelMeasure 0 1) ↔
      ∃ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ h :=
  (tfae_inMaxDomainOfAttraction_gumbelMeasure μ).out 1 2

/-- Pairwise equivalence between `InMaxDomainOfAttraction μ (gumbelMeasure 0 1)` and the canonical
quantile normalization formula across all de Haan auxiliary tail functions. -/
theorem inMaxDomainOfAttraction_gumbelMeasure_iff_quantile (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : InMaxDomainOfAttraction μ (gumbelMeasure 0 1) ↔
      (∃ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ h) ∧ ∀ h : ℝ → ℝ, HasDeHaanAuxiliaryTail μ h →
        (∀ᶠ n : ℕ in atTop, 0 < h (μ.quantile (1 - (n : ℝ)⁻¹))) ∧ ∀ x : ℝ, Tendsto (fun n : ℕ ↦
          cdf μ (μ.quantile (1 - (n : ℝ)⁻¹) + (if 2 ≤ n ∧ 0 < h (μ.quantile (1 - (n : ℝ)⁻¹)) then
            h (μ.quantile (1 - (n : ℝ)⁻¹)) else 1) * x) ^ n) atTop (𝓝 (exp (-exp (-x)))) :=
  (tfae_inMaxDomainOfAttraction_gumbelMeasure μ).out 1 3

/-- For any nonzero shape `ξ ≠ 0` and positive scale `0 < s`, `generalizedParetoMeasure s ξ` admits
no de Haan auxiliary tail function. -/
theorem not_hasDeHaanAuxiliaryTail_generalizedParetoMeasure {s ξ : ℝ} (hs : 0 < s) (hξ : ξ ≠ 0) (h :
    ℝ → ℝ) : ¬ HasDeHaanAuxiliaryTail (generalizedParetoMeasure s ξ) h := by
  let _ := isProbabilityMeasure_generalizedParetoMeasure hs ξ; intro hh
  have hgum : InMaxDomainOfAttraction (generalizedParetoMeasure s ξ)
      (generalizedExtremeValueMeasure 0 1 0) := by
    rw [generalizedExtremeValueMeasure_zero]
    exact (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail _).mpr ⟨h, hh⟩
  let _ := isNonDegenerateLaw_generalizedExtremeValueMeasure zero_lt_one 0 ξ
  let _ := isNonDegenerateLaw_generalizedExtremeValueMeasure zero_lt_one 0 0
  exact hξ ((samePosAffineType_generalizedExtremeValueMeasure_iff zero_lt_one zero_lt_one).mp
    (samePosAffineType_of_inMaxDomainOfAttraction
      (inMaxDomainOfAttraction_generalizedParetoMeasure hs ξ) hgum))

/-- Active non-vacuity witness for `HasDeHaanAuxiliaryTail` on a non-degenerate Borel probability
measure on `ℝ`. -/
theorem exists_hasDeHaanAuxiliaryTail : ∃ μ : Measure ℝ, ∃ h : ℝ → ℝ, IsProbabilityMeasure μ ∧
    IsNonDegenerateLaw μ ∧ HasDeHaanAuxiliaryTail μ h := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have hnd : IsNonDegenerateLaw (expMeasure 1) := by
    refine isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mpr ⟨1, ?_, cdf_expMeasure_lt_one one_pos 1⟩
    rw [cdf_expMeasure_eq one_pos, ite_eq_left zero_le_one]
    linarith [exp_lt_one_iff.mpr (by norm_num : -(1 * (1 : ℝ)) < 0)]
  exact ⟨expMeasure 1, fun _ ↦ 1⁻¹, inferInstance, hnd, hasDeHaanAuxiliaryTail_expMeasure one_pos⟩

/-- Non-tautology witness: there exists a non-degenerate Borel probability measure on `ℝ` admitting
no de Haan auxiliary tail function (`generalizedParetoMeasure 1 1`). -/
theorem exists_isProbabilityMeasure_forall_not_hasDeHaanAuxiliaryTail : ∃ μ : Measure ℝ,
    IsProbabilityMeasure μ ∧ IsNonDegenerateLaw μ ∧ ∀ h : ℝ → ℝ, ¬ HasDeHaanAuxiliaryTail μ h := by
  let _ := isProbabilityMeasure_generalizedParetoMeasure zero_lt_one 1
  have hnd : IsNonDegenerateLaw (generalizedParetoMeasure 1 1) :=
    isNonDegenerateLaw_iff_exists_cdf_mem_Ioo.mpr ⟨1,
      by rw [cdf_generalizedParetoMeasure_of_shape_ne_zero zero_lt_one one_ne_zero zero_le_one
          (by norm_num)]; norm_num,
      by rw [cdf_generalizedParetoMeasure_lt_one_iff zero_lt_one zero_le_one]; norm_num⟩
  exact ⟨generalizedParetoMeasure 1 1, inferInstance, hnd,
    not_hasDeHaanAuxiliaryTail_generalizedParetoMeasure zero_lt_one one_ne_zero⟩

/-! ### 3. Von Mises Differential Criterion -/

private theorem tendsto_div_id_zero_of_tendsto_deriv_atTop {h : ℝ → ℝ} {x₀ : ℝ} (hdiff : ∀ t > x₀,
    DifferentiableAt ℝ h t) (hderiv : Tendsto (deriv h) atTop (𝓝 0)) : Tendsto (fun t ↦ h t / t)
    atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_; have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hderiv.eventually (Metric.ball_mem_nhds 0 hε2))
  let A : ℝ := max (max x₀ 0 + 1) M; let C : ℝ := (|h A| + (ε / 2) * A + 1) / (ε / 2)
  have hA_gt_x0 : x₀ < A := lt_of_lt_of_le (by linarith [le_max_left x₀ 0]) (le_max_left _ _)
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith [le_max_right x₀ 0]) (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (max (A + 1) C)] with t ht
  have ht_gt_A : A < t := by linarith [le_max_left (A + 1) C]
  have ht_pos : 0 < t := hA_pos.trans ht_gt_A
  have hbound : |h t - h A| ≤ (ε / 2) * |t - A| := by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := h)
      (fun u hu ↦ hdiff u (hA_gt_x0.trans_le (uIcc_of_le ht_gt_A.le ▸ hu).1))
      (fun u hu ↦ by
        have hm := hM u ((le_max_right _ _).trans (uIcc_of_le ht_gt_A.le ▸ hu).1)
        rw [Real.dist_eq, sub_zero] at hm; exact hm.le)
      (convex_uIcc A t) left_mem_uIcc right_mem_uIcc
  rw [abs_of_pos (sub_pos.mpr ht_gt_A)] at hbound
  have habs_h : |h t| ≤ |h A| + (ε / 2) * (t - A) := by
    linarith [abs_sub_abs_le_abs_sub (h t) (h A)]
  have hmul_B : |h A| + (ε / 2) * A + 1 ≤ t * (ε / 2) :=
    (div_le_iff₀ hε2).mp ((le_max_right (A + 1) C).trans ht)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos, div_lt_iff₀ ht_pos]
  nlinarith [ht_pos, hε]

private theorem tendsto_div_sub_zero_of_vonMises_nhdsLT {μ : Measure ℝ} {f h : ℝ → ℝ} {x₀ x_star :
    ℝ} (hx₀ : x₀ < x_star) (hh_eq : ∀ t ∈ Ioo x₀ x_star, h t = survivalFun μ t / f t) (hS_pos : ∀ t
    ∈ Ioo x₀ x_star, 0 < survivalFun μ t) (hf_deriv : ∀ t ∈ Ioo x₀ x_star, HasDerivAt (cdf μ) (f t)
    t) (hf_pos : ∀ t ∈ Ioo x₀ x_star, 0 < f t) (hS_zero : Tendsto (survivalFun μ) (𝓝[<] x_star) (𝓝
    0)) (hdiff : ∀ t ∈ Ioo x₀ x_star, DifferentiableAt ℝ h t) (hderiv : Tendsto (deriv h) (𝓝[<]
    x_star) (𝓝 0)) : Tendsto (fun t ↦ h t / (x_star - t)) (𝓝[<] x_star) (𝓝 0) := by
  have hh_pos (t : ℝ) (ht : t ∈ Ioo x₀ x_star) : 0 < h t :=
    hh_eq t ht ▸ div_pos (hS_pos t ht) (hf_pos t ht)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (hderiv.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let a₁ : ℝ := max ((x₀ + x_star) / 2) (x_star - δ₁ / 2)
  have ha₁_gt : x₀ < a₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ha₁_lt : a₁ < x_star := max_lt (by linarith) (by linarith)
  have hcauchy : Cauchy (map h (𝓝[<] x_star)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε ↦ ?_⟩
    let r : ℝ := min (x_star - a₁) (ε / 2)
    refine ⟨h '' Ioo (x_star - r) x_star, image_mem_map
      (Ioo_mem_nhdsLT (sub_lt_self x_star (lt_min (sub_pos.mpr ha₁_lt) (half_pos hε)))), ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hw_in {w : ℝ} (hw : w ∈ uIcc u v) : a₁ < w ∧ w < x_star := by
      rcases le_total u v with huv | hvu
      · exact ⟨by linarith [min_le_left (x_star - a₁) (ε / 2), hu.1, (uIcc_of_le huv ▸ hw).1],
          (uIcc_of_le huv ▸ hw).2.trans_lt hv.2⟩
      · exact ⟨by linarith [min_le_left (x_star - a₁) (ε / 2), hv.1, (uIcc_of_ge hvu ▸ hw).1],
          (uIcc_of_ge hvu ▸ hw).2.trans_lt hu.2⟩
    have hlip : |h v - h u| ≤ 1 * |v - u| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := h)
        (fun w hw ↦ hdiff w ⟨ha₁_gt.trans (hw_in hw).1, (hw_in hw).2⟩)
        (fun w hw ↦ by
          have hm : deriv h w ∈ Metric.ball (0 : ℝ) 1 := hball₁ ⟨by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr (hw_in hw).2)]
            linarith [le_max_right ((x₀ + x_star) / 2) (x_star - δ₁ / 2), (hw_in hw).1],
            (hw_in hw).2⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hm; exact hm.le)
        (convex_uIcc u v) left_mem_uIcc right_mem_uIcc
    rw [Real.dist_eq, abs_sub_comm]
    refine (hlip.trans_eq (one_mul _)).trans_lt (abs_lt.mpr ⟨?_, ?_⟩) <;>
      linarith [min_le_right (x_star - a₁) (ε / 2), hu.1, hu.2, hv.1, hv.2]
  obtain ⟨Lh, hLh⟩ := cauchy_map_iff_exists_tendsto.mp hcauchy; have hLh_zero : Lh = 0 := by
    have hLh_nn : 0 ≤ Lh := ge_of_tendsto hLh <| by
      filter_upwards [Ioo_mem_nhdsLT hx₀] with t ht using (hh_pos t ht).le
    by_contra hne; have hLh_pos : 0 < Lh := lt_of_le_of_ne hLh_nn (Ne.symm hne)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp
      (hLh.eventually (Ioi_mem_nhds (half_lt_self hLh_pos)))
    let a₂ : ℝ := max ((x₀ + x_star) / 2) (x_star - δ₂ / 2)
    have ha₂_gt : x₀ < a₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ha₂_lt : a₂ < x_star := max_lt (by linarith) (by linarith)
    let H : ℝ → ℝ := fun u ↦ -log (survivalFun μ u)
    have hH_deriv (u : ℝ) (hu : u ∈ Ioo x₀ x_star) : HasDerivAt H ((h u)⁻¹) u := by
      have hsurv_d : HasDerivAt (survivalFun μ) (-f u) u := by
        rw [funext (survivalFun_def μ)]; simpa using (hf_deriv u hu).const_sub 1
      refine (hsurv_d.log (hS_pos u hu).ne').neg.congr_deriv ?_
      rw [hh_eq u hu]; field_simp [(hS_pos u hu).ne', (hf_pos u hu).ne']
    have hH_atTop : Tendsto H (𝓝[<] x_star) atTop := tendsto_neg_atBot_atTop.comp
      (tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hS_zero, Filter.Eventually.mono (Ioo_mem_nhdsLT hx₀) fun u hu ↦ hS_pos u hu⟩))
    obtain ⟨t, ⟨ha₂_t, ht_lt⟩, ht_big⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT ha₂_lt)
      (hH_atTop.eventually (eventually_gt_atTop (H a₂ + (x_star - a₂) / (Lh / 2) + 1)))).exists
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope H (fun u ↦ (h u)⁻¹) ha₂_t
      (fun u hu ↦
        (hH_deriv u ⟨ha₂_gt.trans_le hu.1, hu.2.trans_lt ht_lt⟩).continuousAt.continuousWithinAt)
      (fun u hu ↦ hH_deriv u ⟨ha₂_gt.trans hu.1, hu.2.trans ht_lt⟩)
    have hc_h : Lh / 2 < h c := hball₂ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr (hc_mem.2.trans ht_lt))]
      linarith [le_max_right ((x₀ + x_star) / 2) (x_star - δ₂ / 2), hc_mem.1],
      hc_mem.2.trans ht_lt⟩
    have hinv_le : (h c)⁻¹ < (Lh / 2)⁻¹ := inv_strictAnti₀ (half_pos hLh_pos) hc_h
    have hinc : H t - H a₂ ≤ (t - a₂) * (Lh / 2)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left hinv_le.le (sub_pos.mpr ha₂_t).le
      rwa [hc_eq, mul_div_cancel₀ _ (sub_pos.mpr ha₂_t).ne'] at hm
    have hspan : (t - a₂) * (Lh / 2)⁻¹ ≤ (x_star - a₂) / (Lh / 2) := by
      rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_right (by linarith) (half_pos hLh_pos).le
    linarith
  rw [hLh_zero] at hLh; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ₃, hδ₃, hball₃⟩ := Metric.mem_nhdsWithin_iff.mp
    (hderiv.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self x_star (lt_min (sub_pos.mpr hx₀) hδ₃))] with t ht
  have ht_x0 : x₀ < t := by linarith [min_le_left (x_star - x₀) δ₃, ht.1]
  have hbound_s (s : ℝ) (hs : s ∈ Ioo t x_star) : |h t - h s| ≤ (ε / 2) * (x_star - t) := by
    have hb : |h s - h t| ≤ (ε / 2) * |s - t| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := h)
        (fun w hw ↦ hdiff w ⟨ht_x0.trans_le (uIcc_of_le hs.1.le ▸ hw).1,
          (uIcc_of_le hs.1.le ▸ hw).2.trans_lt hs.2⟩)
        (fun w hw ↦ by
          have hw' := uIcc_of_le hs.1.le ▸ hw
          have hm : deriv h w ∈ Metric.ball (0 : ℝ) (ε / 2) := hball₃ ⟨by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr (hw'.2.trans_lt hs.2))]
            linarith [min_le_right (x_star - x₀) δ₃, ht.1, hw'.1], hw'.2.trans_lt hs.2⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hm; exact hm.le)
        (convex_uIcc t s) left_mem_uIcc right_mem_uIcc
    rw [abs_of_pos (sub_pos.mpr hs.1), abs_sub_comm] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (half_pos hε).le)
  have hle : |h t| ≤ (ε / 2) * (x_star - t) := by
    simpa only [sub_zero] using le_of_tendsto
      ((continuous_abs.tendsto _).comp (tendsto_const_nhds.sub hLh))
      (Filter.Eventually.mono (Ioo_mem_nhdsLT ht.2) fun s hs ↦ hbound_s s hs)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sub_pos.mpr ht.2),
    div_lt_iff₀ (sub_pos.mpr ht.2)]; nlinarith [sub_pos.mpr ht.2, hε]

private theorem eventually_uIcc_subset_and_abs_deriv_lt_of_vonMises {μ : Measure ℝ} {f : ℝ → ℝ}
    {x₀ : ℝ} (hx₀ : (x₀ : EReal) < rightEndpoint μ)
    (hf_deriv : ∀ t, x₀ < t → (t : EReal) < rightEndpoint μ → HasDerivAt (cdf μ) (f t) t)
    (hf_pos : ∀ t, x₀ < t → (t : EReal) < rightEndpoint μ → 0 < f t)
    (hS_zero : Tendsto (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 0))
    (hh_diff : ∀ t, x₀ < t → (t : EReal) < rightEndpoint μ → DifferentiableAt ℝ
      (fun u ↦ if x₀ < u ∧ (u : EReal) < rightEndpoint μ then survivalFun μ u / f u else 1) t)
    (hh_deriv : Tendsto (deriv
      (fun u ↦ if x₀ < u ∧ (u : EReal) < rightEndpoint μ then survivalFun μ u / f u else 1))
      (rightEndpointLeftFilter μ) (𝓝 0)) (y r : ℝ) (hr : 0 < r) :
    let h : ℝ → ℝ := fun u ↦ if x₀ < u ∧ (u : EReal) < rightEndpoint μ then
      survivalFun μ u / f u else 1
    ∀ᶠ t in rightEndpointLeftFilter μ,
      uIcc t (t + y * h t) ⊆ {u : ℝ | x₀ < u ∧ (u : EReal) < rightEndpoint μ} ∧
        ∀ w ∈ uIcc t (t + y * h t), |deriv h w| < r := by
  intro h; set I : Set ℝ := {u : ℝ | x₀ < u ∧ (u : EReal) < rightEndpoint μ}
  have hS_pos_I (u : ℝ) (hu : u ∈ I) :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μ).mp hu.2)
  have hball_r : ∀ᶠ u in rightEndpointLeftFilter μ, |deriv h u| < r :=
    (hh_deriv.eventually (Metric.ball_mem_nhds 0 hr)).mono fun u hu ↦ by
      rw [Real.dist_eq, sub_zero] at hu; exact hu
  rcases eq_or_ne (rightEndpoint μ) ⊤ with htop | hntop
  · rw [rightEndpointLeftFilter_of_eq_top htop] at hh_deriv hball_r ⊢
    obtain ⟨M, hM⟩ := eventually_atTop.mp hball_r
    have hdiv0 := tendsto_div_id_zero_of_tendsto_deriv_atTop
      (fun t ht ↦ hh_diff t ht (htop ▸ EReal.coe_lt_top t)) hh_deriv
    have hratio : Tendsto (fun t ↦ 1 + y * (h t / t)) atTop (𝓝 (1 + y * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hdiv0)
    rw [mul_zero, add_zero] at hratio; let K : ℝ := max (max x₀ M) 0 + 1
    filter_upwards [eventually_gt_atTop (2 * K),
      hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with t ht hrat
    have hK_pos : 0 < K := by dsimp [K]; linarith [le_max_right (max x₀ M) 0]
    have ht_pos : 0 < t := by linarith
    have hsum : t / 2 < t + y * h t := by
      have hm := mul_lt_mul_of_pos_left hrat ht_pos
      rw [mul_add, mul_one, show t * (y * (h t / t)) = y * h t by field_simp [ht_pos.ne']] at hm
      linarith
    have hw_gt_K (w : ℝ) (hw : w ∈ uIcc t (t + y * h t)) : K < w := by
      rcases le_total t (t + y * h t) with hle | hge
      · linarith [(uIcc_of_le hle ▸ hw).1]
      · linarith [(uIcc_of_ge hge ▸ hw).1]
    have hx₀_K : x₀ < K := by dsimp [K]; linarith [le_max_left x₀ M, le_max_left (max x₀ M) 0]
    have hM_K : M < K := by dsimp [K]; linarith [le_max_right x₀ M, le_max_left (max x₀ M) 0]
    exact ⟨fun w hw ↦ ⟨hx₀_K.trans (hw_gt_K w hw), htop ▸ EReal.coe_lt_top w⟩,
      fun w hw ↦ hM w (hM_K.le.trans (hw_gt_K w hw).le)⟩
  · obtain ⟨x_star, hxs⟩ : ∃ x_star : ℝ, rightEndpoint μ = (x_star : EReal) :=
      ⟨(rightEndpoint μ).toReal, (EReal.coe_toReal hntop (bot_lt_rightEndpoint μ).ne').symm⟩
    rw [rightEndpointLeftFilter_of_eq_coe hxs] at hS_zero hh_deriv hball_r ⊢
    obtain ⟨δ, hδ, hball_d⟩ := Metric.mem_nhdsWithin_iff.mp hball_r
    have hx₀_lt : x₀ < x_star := EReal.coe_lt_coe_iff.mp (hxs ▸ hx₀)
    have hI_coe (u : ℝ) : u ∈ I ↔ u ∈ Ioo x₀ x_star :=
      ⟨fun hu ↦ ⟨hu.1, EReal.coe_lt_coe_iff.mp (hxs ▸ hu.2)⟩,
        fun hu ↦ ⟨hu.1, hxs ▸ EReal.coe_lt_coe_iff.mpr hu.2⟩⟩
    have hdiv0 := tendsto_div_sub_zero_of_vonMises_nhdsLT hx₀_lt
      (fun u hu ↦ ite_eq_left ((hI_coe u).mpr hu)) (fun u hu ↦ hS_pos_I u ((hI_coe u).mpr hu))
      (fun u hu ↦ hf_deriv u hu.1 (hxs ▸ EReal.coe_lt_coe_iff.mpr hu.2))
      (fun u hu ↦ hf_pos u hu.1 (hxs ▸ EReal.coe_lt_coe_iff.mpr hu.2)) hS_zero
      (fun u hu ↦ hh_diff u hu.1 (hxs ▸ EReal.coe_lt_coe_iff.mpr hu.2)) hh_deriv
    have hratio : Tendsto (fun t ↦ 1 - y * (h t / (x_star - t))) (𝓝[<] x_star)
        (𝓝 (1 - y * 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul hdiv0)
    rw [mul_zero, sub_zero] at hratio
    have hsub_zero : Tendsto (fun t ↦ x_star - t) (𝓝[<] x_star) (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x_star - t) x_star := by fun_prop
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio x_star))
    have hlim_ty : Tendsto (fun t ↦ t + y * h t) (𝓝[<] x_star) (𝓝 x_star) := by
      have h0 := hsub_zero.mul hratio; rw [zero_mul] at h0
      have h1 := (tendsto_const_nhds (x := x_star)).sub h0; rw [sub_zero] at h1
      refine h1.congr' ?_; filter_upwards [self_mem_nhdsWithin] with t (ht : t < x_star)
      field_simp [(sub_pos.mpr ht).ne']; ring
    let a₀ : ℝ := max x₀ (x_star - δ)
    have ha₀_lt : a₀ < x_star := max_lt hx₀_lt (sub_lt_self x_star hδ)
    filter_upwards [Ioo_mem_nhdsLT ha₀_lt,
      hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hlim_ty.eventually (Ioi_mem_nhds ha₀_lt)] with t ht hrat hty_gt
    have hty_lt : t + y * h t < x_star := by
      have hm := mul_lt_mul_of_pos_left hrat (sub_pos.mpr ht.2)
      rw [show (x_star - t) * (1 - y * (h t / (x_star - t))) = x_star - (t + y * h t) by
        field_simp [(sub_pos.mpr ht.2).ne']; ring] at hm; linarith [ht.2]
    have hw_bounds (w : ℝ) (hw : w ∈ uIcc t (t + y * h t)) : a₀ < w ∧ w < x_star := by
      rcases le_total t (t + y * h t) with hle | hge
      · exact ⟨ht.1.trans_le (uIcc_of_le hle ▸ hw).1, (uIcc_of_le hle ▸ hw).2.trans_lt hty_lt⟩
      · exact ⟨hty_gt.trans_le (uIcc_of_ge hge ▸ hw).1, (uIcc_of_ge hge ▸ hw).2.trans_lt ht.2⟩
    refine ⟨fun w hw ↦ (hI_coe w).mpr ⟨(le_max_left x₀ _).trans_lt (hw_bounds w hw).1,
      (hw_bounds w hw).2⟩, fun w hw ↦ hball_d ⟨?_, (hw_bounds w hw).2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr (hw_bounds w hw).2)]
    linarith [le_max_right x₀ (x_star - δ), (hw_bounds w hw).1]

/-- **Von Mises differential criterion** for the de Haan auxiliary tail condition: if `x₀ : ℝ`
satisfies `(x₀ : EReal) < rightEndpoint μ`, on the open interval `I = {t : ℝ | x₀ < t ∧ (t : EReal)
< rightEndpoint μ}` the cumulative distribution function `cdf μ` has strictly positive derivative `f
t > 0` with `survivalFun μ → 0` along `rightEndpointLeftFilter μ`, and `h t = if t ∈ I then
survivalFun μ t / f t else 1` is differentiable on `I` with `deriv h → 0` along
`rightEndpointLeftFilter μ`, then `HasDeHaanAuxiliaryTail μ h`. -/
theorem hasDeHaanAuxiliaryTail_of_vonMises {μ : Measure ℝ} {f : ℝ → ℝ} {x₀ : ℝ} (hx₀ : (x₀ : EReal)
    < rightEndpoint μ) (hf_deriv : ∀ t, x₀ < t → (t : EReal) < rightEndpoint μ → HasDerivAt (cdf μ)
    (f t) t) (hf_pos : ∀ t, x₀ < t → (t : EReal) < rightEndpoint μ → 0 < f t) (hS_zero : Tendsto
    (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 0)) (hh_diff : ∀ t, x₀ < t → (t : EReal) <
    rightEndpoint μ → DifferentiableAt ℝ (fun u ↦ if x₀ < u ∧ (u : EReal) < rightEndpoint μ then
    survivalFun μ u / f u else 1) t) (hh_deriv : Tendsto (deriv (fun u ↦ if x₀ < u ∧ (u : EReal) <
    rightEndpoint μ then survivalFun μ u / f u else 1)) (rightEndpointLeftFilter μ) (𝓝 0)) :
    HasDeHaanAuxiliaryTail μ (fun u ↦ if x₀ < u ∧ (u : EReal) < rightEndpoint μ then survivalFun μ u
    / f u else 1) := by
  set I : Set ℝ := {u : ℝ | x₀ < u ∧ (u : EReal) < rightEndpoint μ}
  set h : ℝ → ℝ := fun u ↦ if x₀ < u ∧ (u : EReal) < rightEndpoint μ then
    survivalFun μ u / f u else 1
  have hI_mem : ∀ᶠ t in rightEndpointLeftFilter μ, t ∈ I := by
    filter_upwards [eventually_gt_rightEndpointLeftFilter hx₀,
      eventually_cdf_lt_one_rightEndpointLeftFilter μ] with t ht1 ht2
    exact ⟨ht1, (coe_lt_rightEndpoint_iff μ).mpr ht2⟩
  have hS_pos_I (u : ℝ) (hu : u ∈ I) : 0 < survivalFun μ u :=
    survivalFun_pos_iff_cdf_lt_one.mpr ((coe_lt_rightEndpoint_iff μ).mp hu.2)
  have hh_pos_I (u : ℝ) (hu : u ∈ I) : 0 < h u := by
    rw [show h u = survivalFun μ u / f u from ite_eq_left hu]
    exact div_pos (hS_pos_I u hu) (hf_pos u hu.1 hu.2)
  let H : ℝ → ℝ := fun u ↦ -log (survivalFun μ u)
  have hH_deriv_I (u : ℝ) (hu : u ∈ I) : HasDerivAt H ((h u)⁻¹) u := by
    have hsurv_d : HasDerivAt (survivalFun μ) (-f u) u := by
      rw [funext (survivalFun_def μ)]; simpa using (hf_deriv u hu.1 hu.2).const_sub 1
    refine (hsurv_d.log (hS_pos_I u hu).ne').neg.congr_deriv ?_
    rw [show h u = survivalFun μ u / f u from ite_eq_left hu]
    field_simp [(hS_pos_I u hu).ne', (hf_pos u hu.1 hu.2).ne']
  have hseg_ev (y r : ℝ) (hr : 0 < r) :=
    eventually_uIcc_subset_and_abs_deriv_lt_of_vonMises hx₀ hf_deriv hf_pos hS_zero hh_diff
      hh_deriv y r hr
  refine hasDeHaanAuxiliaryTail_iff.mpr ⟨hI_mem.mono fun t ht ↦ hh_pos_I t ht, fun y ↦ ?_⟩
  by_cases hy0 : y = 0
  · subst hy0; simp only [zero_mul, add_zero, neg_zero, exp_zero]
    exact tendsto_const_nhds.congr' (hI_mem.mono fun t ht ↦ (div_self (hS_pos_I t ht).ne').symm)
  have hH_diff_lim : Tendsto (fun t ↦ H (t + y * h t) - H t) (rightEndpointLeftFilter μ) (𝓝 y) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    let η : ℝ := min (1 / 2) (ε / (2 * (|y| + 1)))
    have hη_pos : 0 < η := lt_min one_half_pos (by positivity)
    have hr_pos : 0 < η / (|y| + 1) := div_pos hη_pos (by linarith [abs_nonneg y])
    filter_upwards [hI_mem, hseg_ev y (η / (|y| + 1)) hr_pos] with t htI ⟨hsubI, hder_w⟩
    have hht_pos : 0 < h t := hh_pos_I t htI
    have hne_end : t ≠ t + y * h t := fun heq ↦ mul_ne_zero hy0 hht_pos.ne' (by linarith)
    obtain ⟨c, hc_mem, hc_eq⟩ : ∃ c ∈ uIcc t (t + y * h t),
        H (t + y * h t) - H t = (y * h t) * (h c)⁻¹ := by
      rcases lt_or_gt_of_ne hne_end with hlt | hgt
      · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope H (fun u ↦ (h u)⁻¹) hlt
          (fun u hu ↦
            (hH_deriv_I u (hsubI (uIcc_of_le hlt.le ▸ hu))).continuousAt.continuousWithinAt)
          (fun u hu ↦ hH_deriv_I u (hsubI (uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hu)))
        exact ⟨c, uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hc, by
          have hs' := (eq_div_iff (sub_pos.mpr hlt).ne').mp hs
          rw [add_sub_cancel_left] at hs'; linarith⟩
      · obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope H (fun u ↦ (h u)⁻¹) hgt
          (fun u hu ↦
            (hH_deriv_I u (hsubI (uIcc_of_ge hgt.le ▸ hu))).continuousAt.continuousWithinAt)
          (fun u hu ↦ hH_deriv_I u (hsubI (uIcc_of_ge hgt.le ▸ Ioo_subset_Icc_self hu)))
        exact ⟨c, uIcc_of_ge hgt.le ▸ Ioo_subset_Icc_self hc, by
          have hs' := (eq_div_iff (sub_pos.mpr hgt).ne').mp hs
          rw [sub_add_cancel_left] at hs'; linarith⟩
    have hhc_pos : 0 < h c := hh_pos_I c (hsubI hc_mem)
    have hc_eq : H (t + y * h t) - H t = y * h t / h c := by
      rw [hc_eq, ← div_eq_mul_inv]
    have hct_sub : uIcc t c ⊆ uIcc t (t + y * h t) := uIcc_subset_uIcc left_mem_uIcc hc_mem
    have hdiff_hc : |h c - h t| ≤ (η / (|y| + 1)) * |c - t| := by
      simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := h)
        (fun w hw ↦ by have hwI := hsubI (hct_sub hw); exact hh_diff w hwI.1 hwI.2)
        (fun w hw ↦ (hder_w w (hct_sub hw)).le)
        (convex_uIcc t c) left_mem_uIcc right_mem_uIcc
    have hct_len : |c - t| ≤ |y| * h t := by
      rcases le_total t (t + y * h t) with hle | hge
      · obtain ⟨h1, h2⟩ := uIcc_of_le hle ▸ hc_mem
        rw [abs_of_nonneg (sub_nonneg.mpr h1),
          abs_of_nonneg (nonneg_of_mul_nonneg_left (by linarith) hht_pos)]; linarith
      · obtain ⟨h1, h2⟩ := uIcc_of_ge hge ▸ hc_mem
        rw [abs_of_nonpos (sub_nonpos.mpr h2),
          abs_of_nonpos (nonpos_of_mul_nonpos_left (by linarith) hht_pos)]; linarith
    have hrel_err : |h c / h t - 1| ≤ η := by
      rw [show h c / h t - 1 = (h c - h t) / h t by field_simp [hht_pos.ne'],
        abs_div, abs_of_pos hht_pos, div_le_iff₀ hht_pos]
      refine (hdiff_hc.trans (mul_le_mul_of_nonneg_left hct_len hr_pos.le)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [abs_nonneg y])]
      nlinarith [abs_nonneg y, hη_pos, hht_pos]
    have hhc_div_ge : 1 / 2 ≤ h c / h t := by
      linarith [min_le_left (1 / 2) (ε / (2 * (|y| + 1))), (abs_le.mp hrel_err).1]
    rw [Real.dist_eq, hc_eq, show y * h t / h c - y = y * (1 - h c / h t) / (h c / h t) by
      field_simp [hht_pos.ne', hhc_pos.ne'], abs_div, abs_mul, abs_sub_comm 1,
      abs_of_pos (div_pos hhc_pos hht_pos)]
    have hdiv_le : |y| * |h c / h t - 1| / (h c / h t) ≤ 2 * (|y| * η) := by
      rw [div_le_iff₀ (div_pos hhc_pos hht_pos)]
      linarith [mul_le_mul_of_nonneg_left hrel_err (abs_nonneg y),
        mul_le_mul_of_nonneg_left hhc_div_ge (by positivity : 0 ≤ 2 * (|y| * η))]
    refine hdiv_le.trans_lt ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg y)) zero_le_two).trans_lt ?_)
    rw [show 2 * (|y| * (ε / (2 * (|y| + 1)))) = ε * (2 * |y|) / (2 * (|y| + 1)) by ring,
      div_lt_iff₀ (by linarith [abs_nonneg y])]
    nlinarith [abs_nonneg y, hε]
  refine ((continuous_exp.tendsto _).comp hH_diff_lim.neg).congr' ?_
  filter_upwards [hI_mem, hseg_ev y 1 zero_lt_one] with t htI ⟨hsubI, _⟩
  dsimp only [Function.comp_apply, H]
  rw [show -(-log (survivalFun μ (t + y * h t)) - -log (survivalFun μ t)) =
      log (survivalFun μ (t + y * h t)) - log (survivalFun μ t) by ring,
    exp_sub, exp_log (hS_pos_I _ (hsubI right_mem_uIcc)), exp_log (hS_pos_I _ htI)]

/-- **Von Mises differential criterion** for Gumbel maximum domain-of-attraction membership
`InMaxDomainOfAttraction μ (gumbelMeasure 0 1)`. -/
theorem inMaxDomainOfAttraction_gumbelMeasure_of_vonMises {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {x₀ : ℝ} (hx₀ : (x₀ : EReal) < rightEndpoint μ)
    (hf_deriv : ∀ t, x₀ < t → (t : EReal) < rightEndpoint μ → HasDerivAt (cdf μ) (f t) t)
    (hf_pos : ∀ t, x₀ < t → (t : EReal) < rightEndpoint μ → 0 < f t)
    (hS_zero : Tendsto (survivalFun μ) (rightEndpointLeftFilter μ) (𝓝 0))
    (hh_diff : ∀ t, x₀ < t → (t : EReal) < rightEndpoint μ → DifferentiableAt ℝ
      (fun u ↦ if x₀ < u ∧ (u : EReal) < rightEndpoint μ then survivalFun μ u / f u else 1) t)
    (hh_deriv : Tendsto (deriv
      (fun u ↦ if x₀ < u ∧ (u : EReal) < rightEndpoint μ then survivalFun μ u / f u else 1))
      (rightEndpointLeftFilter μ) (𝓝 0)) :
    InMaxDomainOfAttraction μ (gumbelMeasure 0 1) :=
  (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail μ).mpr
    ⟨_, hasDeHaanAuxiliaryTail_of_vonMises hx₀ hf_deriv hf_pos hS_zero hh_diff hh_deriv⟩

/-! ### 4. Gaussian Mills' Ratio and Gumbel Attraction of Gaussian, Exponential, and Weibull Laws -/

/-- Upper Gaussian Mills' ratio bound: for every `0 < t`, `1 - cdf (gaussianReal 0 1) t ≤ t⁻¹ *
gaussianPDFReal 0 1 t`. -/
theorem one_sub_cdf_gaussianReal_zero_one_le_inv_mul {t : ℝ} (ht : 0 < t) : 1 - cdf (gaussianReal 0
    1) t ≤ t⁻¹ * gaussianPDFReal 0 1 t := by
  simpa only [div_eq_inv_mul] using (one_sub_cdf_gaussianReal_lt_gaussianPDFReal_div ht).le

/-- Lower Gaussian Mills' ratio bound: for every `0 < t`, `(t⁻¹ - (t ^ 3)⁻¹) * gaussianPDFReal 0 1 t
≤ 1 - cdf (gaussianReal 0 1) t`. -/
theorem sub_inv_cube_mul_gaussianPDFReal_le_one_sub_cdf {t : ℝ} (ht : 0 < t) : (t⁻¹ - (t ^ 3)⁻¹) *
    gaussianPDFReal 0 1 t ≤ 1 - cdf (gaussianReal 0 1) t := by
  have h1 : t⁻¹ - (t ^ 3)⁻¹ ≤ t / (1 + t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have hpow : 0 < (t ^ 3)⁻¹ := by positivity
    nlinarith [show (t⁻¹ - (t ^ 3)⁻¹) * (1 + t ^ 2) = t - (t ^ 3)⁻¹ by field_simp [ht.ne']; ring]
  calc (t⁻¹ - (t ^ 3)⁻¹) * gaussianPDFReal 0 1 t
      ≤ (t / (1 + t ^ 2)) * gaussianPDFReal 0 1 t :=
        mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 1 t)
    _ = (t * gaussianPDFReal 0 1 t) / (1 + t ^ 2) := by ring
    _ ≤ 1 - cdf (gaussianReal 0 1) t :=
        (div_le_iff₀' (by positivity)).mpr (mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf t)

/-- Asymptotic Gaussian Mills' ratio: `t * (1 - cdf (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t →
1` as `t → +∞`. -/
theorem tendsto_mul_one_sub_cdf_div_gaussianPDFReal_zero_one : Tendsto (fun t ↦ t * (1 - cdf
    (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t) atTop (𝓝 1) := by
  have hlo_lim : Tendsto (fun t : ℝ ↦ 1 - (t ^ 2)⁻¹) atTop (𝓝 1) := by
    have hp : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [le_div_iff₀ (gaussianPDFReal_pos 0 1 t one_ne_zero)]
    calc (1 - (t ^ 2)⁻¹) * gaussianPDFReal 0 1 t
        = t * ((t⁻¹ - (t ^ 3)⁻¹) * gaussianPDFReal 0 1 t) := by field_simp [ht.ne']
      _ ≤ t * (1 - cdf (gaussianReal 0 1) t) :=
          mul_le_mul_of_nonneg_left (sub_inv_cube_mul_gaussianPDFReal_le_one_sub_cdf ht) ht.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [div_le_iff₀ (gaussianPDFReal_pos 0 1 t one_ne_zero), one_mul]
    have h2 := mul_le_mul_of_nonneg_left (one_sub_cdf_gaussianReal_zero_one_le_inv_mul ht) ht.le
    rwa [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at h2

/-- Derivative of the standard Gaussian reciprocal hazard `hΦ t = (1 - cdf (gaussianReal 0 1) t) /
gaussianPDFReal 0 1 t`: `HasDerivAt hΦ (t * hΦ t - 1) t` at every `t : ℝ`. -/
theorem hasDerivAt_one_sub_cdf_div_gaussianPDFReal_zero_one (t : ℝ) : HasDerivAt (fun u ↦ (1 - cdf
    (gaussianReal 0 1) u) / gaussianPDFReal 0 1 u) (t * ((1 - cdf (gaussianReal 0 1) t) /
    gaussianPDFReal 0 1 t) - 1) t := by
  have hφ_ne : gaussianPDFReal 0 1 t ≠ 0 := (gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
  have hd_num : HasDerivAt (fun u ↦ 1 - cdf (gaussianReal 0 1) u) (-gaussianPDFReal 0 1 t) t := by
    simpa using (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_sub 1
  have hd_den := hasDerivAt_gaussianPDFReal 0 1 t
  simp only [sub_zero, NNReal.coe_one, div_one] at hd_den
  refine (hd_num.div hd_den hφ_ne).congr_deriv ?_; field_simp [hφ_ne]; ring

/-- Vanishing derivative at `+∞` for the standard Gaussian reciprocal hazard `u ↦ (1 - cdf
(gaussianReal 0 1) u) / gaussianPDFReal 0 1 u`. -/
theorem tendsto_deriv_one_sub_cdf_div_gaussianPDFReal_zero_one : Tendsto (deriv fun u ↦ (1 - cdf
    (gaussianReal 0 1) u) / gaussianPDFReal 0 1 u) atTop (𝓝 0) := by
  have hlim := tendsto_mul_one_sub_cdf_div_gaussianPDFReal_zero_one.sub
    (tendsto_const_nhds (x := (1 : ℝ)))
  rw [sub_self] at hlim; exact hlim.congr fun t ↦ by
    rw [(hasDerivAt_one_sub_cdf_div_gaussianPDFReal_zero_one t).deriv, mul_div_assoc]

/-- The standard Gaussian law `gaussianReal 0 1` satisfies `HasDeHaanAuxiliaryTail` with its
reciprocal hazard `(1 - cdf (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t`. -/
theorem hasDeHaanAuxiliaryTail_gaussianReal_zero_one : HasDeHaanAuxiliaryTail (gaussianReal 0 1)
    (fun t ↦ (1 - cdf (gaussianReal 0 1) t) / gaussianPDFReal 0 1 t) := by
  have htop := (rightEndpoint_eq_top_iff _).mpr (cdf_gaussianReal_lt_one 0 one_ne_zero)
  have hx₀ : ((0 : ℝ) : EReal) < rightEndpoint (gaussianReal 0 1) := htop ▸ EReal.coe_lt_top 0
  set hΦ : ℝ → ℝ := fun u ↦ (1 - cdf (gaussianReal 0 1) u) / gaussianPDFReal 0 1 u
  have heq_pos {u : ℝ} (hu : 0 < u) :
      (if 0 < u ∧ (u : EReal) < rightEndpoint (gaussianReal 0 1) then
        survivalFun (gaussianReal 0 1) u / gaussianPDFReal 0 1 u else 1) = hΦ u := by
    rw [ite_eq_left ⟨hu, htop ▸ EReal.coe_lt_top u⟩, survivalFun_def]
  have hev_eq (u : ℝ) (hu : 0 < u) : HasDerivAt
      (fun v : ℝ ↦ if 0 < v ∧ (v : EReal) < rightEndpoint (gaussianReal 0 1) then
        survivalFun (gaussianReal 0 1) v / gaussianPDFReal 0 1 v else 1) (deriv hΦ u) u := by
    have hd := (hasDerivAt_one_sub_cdf_div_gaussianPDFReal_zero_one u).deriv ▸
      hasDerivAt_one_sub_cdf_div_gaussianPDFReal_zero_one u
    exact hd.congr_of_eventuallyEq ((eventually_gt_nhds hu).mono fun _ hv ↦ heq_pos hv)
  have hvm := hasDeHaanAuxiliaryTail_of_vonMises (μ := gaussianReal 0 1)
    (f := gaussianPDFReal 0 1) hx₀
    (fun t _ _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
    (fun t _ _ ↦ gaussianPDFReal_pos 0 1 t one_ne_zero)
    (by rw [rightEndpointLeftFilter_of_eq_top htop]; exact tendsto_survivalFun_atTop _)
    (fun t ht _ ↦ (hev_eq t ht).differentiableAt)
    (by
      rw [rightEndpointLeftFilter_of_eq_top htop]
      exact tendsto_deriv_one_sub_cdf_div_gaussianPDFReal_zero_one.congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ((hev_eq u hu).deriv).symm))
  obtain ⟨hpos, hlim⟩ := hasDeHaanAuxiliaryTail_iff.mp hvm
  rw [rightEndpointLeftFilter_of_eq_top htop] at hpos hlim
  refine hasDeHaanAuxiliaryTail_iff.mpr ⟨?_, fun y ↦ ?_⟩ <;>
    rw [rightEndpointLeftFilter_of_eq_top htop]
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with t ht hp; rwa [← heq_pos ht]
  · exact (hlim y).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by rw [heq_pos ht])

/-- The standard normal law `gaussianReal 0 1` belongs to the Gumbel maximum domain of attraction
`InMaxDomainOfAttraction (gaussianReal 0 1) (gumbelMeasure 0 1)`. -/
theorem inMaxDomainOfAttraction_gaussianReal_zero_one :
    InMaxDomainOfAttraction (gaussianReal 0 1) (gumbelMeasure 0 1) :=
  (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail _).mpr
    ⟨_, hasDeHaanAuxiliaryTail_gaussianReal_zero_one⟩

/-- Every non-degenerate Gaussian law `gaussianReal m v` (`v ≠ 0`) on `ℝ` belongs to the Gumbel
maximum domain of attraction `InMaxDomainOfAttraction (gaussianReal m v) (gumbelMeasure 0 1)`. -/
theorem inMaxDomainOfAttraction_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (m : ℝ) :
    InMaxDomainOfAttraction (gaussianReal m v) (gumbelMeasure 0 1) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hmap := gaussianReal_map_const_add_const_mul 0 1 m (√(v : ℝ))
  have hv_eq : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1 = v :=
    NNReal.coe_injective (by simp [Real.sq_sqrt hv_pos.le])
  rw [mul_zero, add_zero, hv_eq] at hmap
  exact inMaxDomainOfAttraction_gaussianReal_zero_one.of_samePosAffineType_left
    (samePosAffineType_iff.mpr ⟨√(v : ℝ), Real.sqrt_pos.mpr hv_pos, m, hmap⟩)

/-- Every positive-rate exponential law `expMeasure r` (`0 < r`) belongs to the Gumbel maximum
domain of attraction `InMaxDomainOfAttraction (expMeasure r) (gumbelMeasure 0 1)`. -/
theorem inMaxDomainOfAttraction_expMeasure {r : ℝ} (hr : 0 < r) : InMaxDomainOfAttraction
    (expMeasure r) (gumbelMeasure 0 1) := by
  let _ := isProbabilityMeasure_expMeasure hr
  exact (inMaxDomainOfAttraction_gumbelMeasure_iff_exists_hasDeHaanAuxiliaryTail _).mpr
    ⟨_, hasDeHaanAuxiliaryTail_expMeasure hr⟩

/-- Every Weibull law `weibullMeasure k s` with positive shape `0 < k` and positive scale `0 < s`
belongs to the Gumbel maximum domain of attraction `InMaxDomainOfAttraction (weibullMeasure k s)
(gumbelMeasure 0 1)`. -/
theorem inMaxDomainOfAttraction_weibullMeasure {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    InMaxDomainOfAttraction (weibullMeasure k s) (gumbelMeasure 0 1) := by
  let _ := isProbabilityMeasure_weibullMeasure hk hs
  have htop := (rightEndpoint_eq_top_iff _).mpr (cdf_weibullMeasure_lt_one hk hs)
  have hx₀ : ((0 : ℝ) : EReal) < rightEndpoint (weibullMeasure k s) := htop ▸ EReal.coe_lt_top 0
  have hcdf_deriv {t : ℝ} (ht : 0 < t) :
      HasDerivAt (cdf (weibullMeasure k s)) (weibullPDFReal k s t) t := by
    have hpow := (((hasDerivAt_id t).div_const s).rpow_const (p := k)
      (Or.inl (div_pos ht hs).ne')).neg.exp
    have hd : HasDerivAt (fun u ↦ 1 - exp (-(u / s) ^ k)) (weibullPDFReal k s t) t := by
      rw [weibullPDFReal_of_pos hk hs ht]; refine (hpow.const_sub 1).congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]; ring
    refine hd.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun u hu ↦ ?_)
    rw [cdf_weibullMeasure_eq hk hs, ite_eq_right hu.not_ge]
  let h_explicit : ℝ → ℝ := fun u ↦ (s / k) * (u / s) ^ (1 - k)
  have hh_eq {u : ℝ} (hu : 0 < u) :
      (if 0 < u ∧ (u : EReal) < rightEndpoint (weibullMeasure k s) then
        survivalFun (weibullMeasure k s) u / weibullPDFReal k s u else 1) = h_explicit u := by
    dsimp only [h_explicit]; rw [ite_eq_left ⟨hu, htop ▸ EReal.coe_lt_top u⟩, survivalFun_def]
    have hinv := congrArg Inv.inv (weibullPDFReal_div_one_sub_cdf hk hs hu)
    rw [inv_div] at hinv
    rw [hinv, mul_inv, inv_div, ← rpow_neg (div_pos hu hs).le, show -(k - 1) = 1 - k by ring]
  have hh_deriv_pos {u : ℝ} (hu : 0 < u) : HasDerivAt
      (fun v : ℝ ↦ if 0 < v ∧ (v : EReal) < rightEndpoint (weibullMeasure k s) then
        survivalFun (weibullMeasure k s) v / weibullPDFReal k s v else 1)
      (((1 - k) / k) * (u / s) ^ (-k)) u := by
    have hd_div : HasDerivAt (fun v : ℝ ↦ v / s) (1 / s) u := by
      simpa [one_div] using (hasDerivAt_id u).div_const s
    have hd2 : HasDerivAt h_explicit (((1 - k) / k) * (u / s) ^ (-k)) u := by
      refine ((hd_div.rpow_const (p := 1 - k) (Or.inl (div_pos hu hs).ne')).const_mul
        (s / k)).congr_deriv ?_
      rw [show 1 - k - 1 = -k by ring]; field_simp [hs.ne', hk.ne']
    exact hd2.congr_of_eventuallyEq ((eventually_gt_nhds hu).mono fun _ hv ↦ hh_eq hv)
  refine inMaxDomainOfAttraction_gumbelMeasure_of_vonMises hx₀
    (fun _ ht _ ↦ hcdf_deriv ht) (fun _ ht _ ↦ (weibullPDFReal_pos_iff hk hs).mpr ht)
    (by rw [rightEndpointLeftFilter_of_eq_top htop]; exact tendsto_survivalFun_atTop _)
    (fun _ ht _ ↦ (hh_deriv_pos ht).differentiableAt) ?_
  rw [rightEndpointLeftFilter_of_eq_top htop]
  have hlim0 : Tendsto (fun u : ℝ ↦ ((1 - k) / k) * (u / s) ^ (-k)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hk).comp
      (tendsto_id.atTop_div_const hs)).const_mul ((1 - k) / k)
  exact hlim0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hu ↦ ((hh_deriv_pos hu).deriv).symm)

end ProbabilityTheory
