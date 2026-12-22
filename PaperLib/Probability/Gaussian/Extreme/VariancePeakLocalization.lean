module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.Gaussian.DyadicChaining
import PaperLib.Probability.GaussianTail.BorellConcentration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Variance Peak Localization and Non-Stationary Pair Bounds for Gaussian Processes

Reusable building blocks for variance continuity, Borell–TIS sub-threshold tail negligibility, and
Piterbarg's non-stationary bivariate Gaussian interval-pair exceedance bounds under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.ProbabilityTheory.continuousOn_variance_of_holder_inc`: continuity of
  `t ↦ Var[X t; P]` on `[a, b]` for general `L²` processes on finite measure spaces under Hölder
  increment control.
* `PaperLib.ProbabilityTheory.continuousOn_variance_of_isGaussianProcess`: continuity of
  `t ↦ Var[X t; P]` on `[a, b]` for almost-surely continuous Gaussian processes without centeredness
  or Hölder increment assumptions.
* `PaperLib.ProbabilityTheory.borell_tis_Icc_tail_negligible_one`: Borell–TIS super-exponential
  tail negligibility on a compact interval `[c, d]` with `Var[X t; P] < 1`.
* `PaperLib.ProbabilityTheory.borell_tis_Icc_tail_negligible`: Borell–TIS super-exponential tail
  negligibility relative to `u ^ p * gaussianQ (u / σ)` on `[c, d]` with `Var[X t; P] < σ ^ 2`.
* `PaperLib.ProbabilityTheory.piterbarg_outside_peak_tail_negligible`: Borell–TIS
  super-exponential tail negligibility outside `[t₀ - δ, t₀ + δ]` around a unit variance peak `t₀`.
* `PaperLib.ProbabilityTheory.nonstationary_gaussian_pair_box_bound`: uniform short-interval
  joint exceedance bound without stationarity for arbitrary upper increment constant `C₂ > 0`.
* `PaperLib.ProbabilityTheory.nonstationary_gaussian_pair_separated_bound`: canonical
  single-threshold separated-interval pair exceedance bound with arbitrary `c₁, c₂ > 0`.
* `PaperLib.ProbabilityTheory.nonstationary_gaussian_pair_separated_block_bound`: separated-block
  grid corollary at threshold `v ∈ [u, 2 u]`.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  Springer, New York, 2007, Ch. 2 & Ch. 4, doi:10.1007/978-0-387-48116-6,
  ISBN 978-0-387-48112-8.
* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Translations of Mathematical Monographs, Vol. 148, Amer. Math. Soc., 1996, ISBN 0-8218-0423-5.
* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace PaperLib.ProbabilityTheory

section ContinuityAndOutsidePeak

private lemma covariance_abs_le_sqrt_variance_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    |cov[U, V; P]| ≤ Real.sqrt Var[U; P] * Real.sqrt Var[V; P] := by
  let f : Ω → ℝ := fun ω ↦ U ω - ∫ x, U x ∂P
  let g : Ω → ℝ := fun ω ↦ V ω - ∫ x, V x ∂P
  have hf : MemLp f 2 P := hU.sub (memLp_const _)
  have hg : MemLp g 2 P := hV.sub (memLp_const _)
  have hcov_eq : cov[U, V; P] = ∫ ω, f ω * g ω ∂P := rfl
  have hvarU_eq : Var[U; P] = ∫ ω, f ω ^ 2 ∂P := by
    rw [← covariance_self hU.aemeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp [f]; ring)
  have hvarV_eq : Var[V; P] = ∫ ω, g ω ^ 2 ∂P := by
    rw [← covariance_self hV.aemeasurable]
    exact integral_congr_ae (.of_forall fun ω ↦ by dsimp [g]; ring)
  have hsq := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg
  rw [← hcov_eq, ← hvarU_eq, ← hvarV_eq] at hsq
  rw [← Real.sq_sqrt (mul_nonneg (variance_nonneg U P) (variance_nonneg V P))] at hsq
  have habs := abs_le.mpr (abs_le_of_sq_le_sq' hsq (Real.sqrt_nonneg _))
  rwa [Real.sqrt_mul (variance_nonneg U P)] at habs

private lemma variance_sub_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    |Var[U; P] - Var[V; P]| ≤
      Real.sqrt Var[U - V; P] * (Real.sqrt Var[U; P] + Real.sqrt Var[V; P]) := by
  have hdiff_eq : Var[U; P] - Var[V; P] = cov[U - V, U + V; P] := by
    rw [covariance_sub_left hU hV (hU.add hV), covariance_add_right hU hU hV,
      covariance_add_right hV hU hV, covariance_self hU.aemeasurable,
      covariance_self hV.aemeasurable, covariance_comm V U]
    ring
  have hcs := covariance_abs_le_sqrt_variance_mul (hU.sub hV) (hU.add hV)
  rw [← hdiff_eq] at hcs
  have hcs2 := (le_abs_self _).trans (covariance_abs_le_sqrt_variance_mul hU hV)
  have hadd : Var[U + V; P] = Var[U; P] + 2 * cov[U, V; P] + Var[V; P] :=
    variance_add hU hV
  have hsq_rhs : (Real.sqrt Var[U; P] + Real.sqrt Var[V; P]) ^ 2 =
      Var[U; P] + 2 * (Real.sqrt Var[U; P] * Real.sqrt Var[V; P]) + Var[V; P] := by
    rw [add_sq, Real.sq_sqrt (variance_nonneg U P), Real.sq_sqrt (variance_nonneg V P)]; ring
  have htri : Real.sqrt Var[U + V; P] ≤ Real.sqrt Var[U; P] + Real.sqrt Var[V; P] :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  exact hcs.trans (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _))

/-- Continuity of the variance function `t ↦ Var[X t; P]` on `[a, b]` for a general `L²` process
on a finite measure space with `L²` Hölder increments (`0 ≤ G`, `0 < γ`). -/
theorem continuousOn_variance_of_holder_inc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} {a b G γ : ℝ}
    (hL2 : ∀ t ∈ Set.Icc a b, MemLp (X t) 2 P) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hinc : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, Var[X t - X s; P] ≤ G * |t - s| ^ γ) :
    ContinuousOn (fun t : ℝ ↦ Var[X t; P]) (Set.Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Set.Icc_eq_empty_of_lt hba]; exact continuousOn_empty _
  have ha : a ∈ Set.Icc a b := left_mem_Icc.mpr hab
  set G' : ℝ := G + 1
  have hG' : 0 < G' := by linarith
  have hinc' : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, Var[X t - X s; P] ≤ G' * |t - s| ^ γ :=
    fun s hs t ht ↦ (hinc s hs t ht).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
  have hsqrt_ub : ∀ t ∈ Set.Icc a b,
      Real.sqrt Var[X t; P] ≤ Real.sqrt Var[X a; P] + Real.sqrt (G' * (b - a) ^ γ) := by
    intro t ht
    have hXt_eq : X t = X a + (X t - X a) := by ext ω; simp
    have hadd_var : Var[X t; P] =
        Var[X a; P] + 2 * cov[X a, X t - X a; P] + Var[X t - X a; P] := by
      conv_lhs => rw [hXt_eq]
      exact variance_add (hL2 a ha) ((hL2 t ht).sub (hL2 a ha))
    have hcs := (le_abs_self _).trans
      (covariance_abs_le_sqrt_variance_mul (hL2 a ha) ((hL2 t ht).sub (hL2 a ha)))
    have hsq : Var[X t; P] ≤ (Real.sqrt Var[X a; P] + Real.sqrt Var[X t - X a; P]) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
      linarith
    have htri : Real.sqrt Var[X t; P] ≤ Real.sqrt Var[X a; P] + Real.sqrt Var[X t - X a; P] :=
      (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have h2 : |t - a| ^ γ ≤ (b - a) ^ γ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact Real.rpow_le_rpow (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 a) hγ.le
    have hdiff_le : Var[X t - X a; P] ≤ G' * (b - a) ^ γ :=
      (hinc' a ha t ht).trans (mul_le_mul_of_nonneg_left h2 hG'.le)
    linarith [Real.sqrt_le_sqrt hdiff_le]
  set B : ℝ := 2 * (Real.sqrt Var[X a; P] + Real.sqrt (G' * (b - a) ^ γ)) + 1
  have hB_pos : 0 < B := by positivity
  rw [Metric.continuousOn_iff]
  intro s hs ε hε
  refine ⟨(ε / (B * Real.sqrt G')) ^ (2 / γ),
    Real.rpow_pos_of_pos (div_pos hε (mul_pos hB_pos (Real.sqrt_pos.mpr hG'))) _, fun t ht hts ↦ ?_⟩
  have hsub := variance_sub_abs_le (hL2 t ht) (hL2 s hs)
  have hsum_sqrt : Real.sqrt Var[X t; P] + Real.sqrt Var[X s; P] ≤ B := by
    linarith [hsqrt_ub t ht, hsqrt_ub s hs]
  have hvar_diff : Real.sqrt Var[X t - X s; P] ≤ Real.sqrt G' * |t - s| ^ (γ / 2) := by
    refine ((Real.sqrt_le_sqrt (hinc' s hs t ht)).trans_eq (Real.sqrt_mul hG'.le _)).trans_eq ?_
    congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _), mul_one_div]
  have hts_pow : |t - s| ^ (γ / 2) < ε / (B * Real.sqrt G') := by
    rw [Real.dist_eq] at hts
    refine (Real.rpow_lt_rpow (abs_nonneg _) hts (by positivity : 0 < γ / 2)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), show (2 / γ) * (γ / 2) = 1 by field_simp [hγ.ne'],
      Real.rpow_one]
  rw [Real.dist_eq]
  have hG'_ne : Real.sqrt G' ≠ 0 := (Real.sqrt_pos.mpr hG').ne'
  calc |Var[X t; P] - Var[X s; P]|
      ≤ Real.sqrt Var[X t - X s; P] * (Real.sqrt Var[X t; P] + Real.sqrt Var[X s; P]) := hsub
    _ ≤ (Real.sqrt G' * |t - s| ^ (γ / 2)) * B :=
          mul_le_mul hvar_diff hsum_sqrt (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (by positivity)
    _ < (Real.sqrt G' * (ε / (B * Real.sqrt G'))) * B := by gcongr
    _ = ε := by field_simp [hB_pos.ne', hG'_ne]

/-- Continuity of the variance function `t ↦ Var[X t; P]` on `[a, b]` for an almost-surely
continuous Gaussian process (without centeredness or Hölder increment assumptions). -/
theorem continuousOn_variance_of_isGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ → Ω → ℝ} {a b : ℝ} (hgp : IsGaussianProcess X P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc a b)) :
    ContinuousOn (fun t : ℝ ↦ Var[X t; P]) (Set.Icc a b) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u s hus
  let φ (t : ℝ) : ℂ := ∫ ω, Complex.exp ((X t ω : ℂ) * Complex.I) ∂P
  have hφ_norm (t : ℝ) : ‖φ t‖ = Real.exp (-(Var[X t; P] / 2)) := by
    have hcf : charFun (P.map (X t)) 1 = φ t := by
      rw [charFun_apply_real]
      simpa [φ] using integral_map (hgp.aemeasurable t)
        (f := fun z : ℝ ↦ Complex.exp ((1 : ℝ) * (z : ℂ) * Complex.I))
        ((by fun_prop : Continuous fun z : ℝ ↦
          Complex.exp ((1 : ℝ) * (z : ℂ) * Complex.I)).aestronglyMeasurable)
    rw [← hcf, (hgp.hasGaussianLaw_eval t).map_eq_gaussianReal, charFun_gaussianReal,
      Complex.norm_exp]
    simp [Real.coe_toNNReal _ (variance_nonneg _ P)]
  have hφ_lim : Tendsto (fun n ↦ φ (u n).val) atTop (𝓝 (φ s.val)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).aestronglyMeasurable.comp_aemeasurable
        (hgp.aemeasurable (u n).val))) (integrable_const (1 : ℝ))
      (fun _ ↦ .of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [hcont] with ω hω
    have hlim_u : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝[Set.Icc a b] (s : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_subtypeVal.tendsto s).comp hus) (.of_forall fun n ↦ (u n).property)
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((hω s.val s.property).tendsto.comp hlim_u)).mul_const Complex.I)
  have hvar_eq (t : ℝ) : Var[X t; P] = -2 * Real.log ‖φ t‖ := by
    rw [hφ_norm t, Real.log_exp]; ring
  have hcont_fn : ContinuousAt (fun z : ℂ ↦ -2 * Real.log ‖z‖) (φ s.val) :=
    continuousAt_const.mul ((Real.continuousAt_log (norm_ne_zero_iff.mpr
      (by rw [← norm_ne_zero_iff, hφ_norm s.val]; exact (Real.exp_pos _).ne'))).comp
        continuous_norm.continuousAt)
  simpa only [Function.comp_def, Set.domRestrict_apply, hvar_eq] using hcont_fn.tendsto.comp hφ_lim

private lemma tendsto_exp_neg_div_gaussianQ_mul_rpow {v p : ℝ} (hv0 : 0 < v) (hv1 : v < 1)
    (m : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v) / (u ^ p * gaussianQ u))
      atTop (𝓝 0) := by
  have hv_gap : 0 < 1 / (2 * v) - 1 / 2 := by
    rw [sub_pos, one_div, one_div]; exact inv_strictAnti₀ (by positivity) (by linarith)
  set c : ℝ := (1 / (2 * v) - 1 / 2) / 2
  have hc_pos : 0 < c := by positivity
  set K : ℝ := 2 * Real.sqrt (2 * Real.pi) * Real.exp (-m ^ 2 / (2 * v))
  have hQ_lb : ∀ᶠ u : ℝ in atTop,
      (2 * u)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) ≤ gaussianQ u := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hmills : (2 * u)⁻¹ ≤ millsRatio u :=
      ((inv_eq_one_div _).trans_le ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith))).trans (div_add_one_lt_millsRatio u).le
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(u ^ 2 / 2) = -u ^ 2 / 2 by ring, mul_assoc]
    exact mul_le_mul_of_nonneg_right hmills (by positivity)
  have hdom : ∀ᶠ u : ℝ in atTop,
      Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v) / (u ^ p * gaussianQ u) ≤
        K * (u ^ (1 - p) * Real.exp (-c * u ^ 2)) := by
    filter_upwards [eventually_ge_atTop (max 1 (2 * |m| / (v * c) + 1)), hQ_lb] with u hu hQ
    have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
    have hu_pos : 0 < u := by linarith
    have hm_u : m * u / v ≤ (c / 2) * u ^ 2 := by
      have h1 : 2 * |m| ≤ u * (v * c) :=
        (div_le_iff₀ (by positivity)).mp (by linarith [(le_max_right _ _).trans hu])
      have h2 : |m| / v ≤ (c / 2) * u := by rw [div_le_iff₀ hv0]; linarith
      calc m * u / v ≤ (|m| / v) * u := by
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self m) hv0.le)
              hu_pos.le
        _ ≤ ((c / 2) * u) * u := mul_le_mul_of_nonneg_right h2 hu_pos.le
        _ = (c / 2) * u ^ 2 := by ring
    have hexp_num : -(1 / 2 : ℝ) * (u - m) ^ 2 / v + u ^ 2 / 2 ≤ -m ^ 2 / (2 * v) - c * u ^ 2 := by
      have hsub : -(1 / 2 : ℝ) * (u - m) ^ 2 / v + u ^ 2 / 2 =
          -m ^ 2 / (2 * v) - (2 * c) * u ^ 2 + m * u / v := by
        simp only [c]; field_simp [hv0.ne']; ring
      have hcu : 0 ≤ c * u ^ 2 := by positivity
      linarith
    have h1 : Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v) / (u ^ p * gaussianQ u) ≤
        Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v) /
          (u ^ p * ((2 * u)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg hu_pos.le _))
    have hdiv_eq : Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v) /
          (u ^ p * ((2 * u)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2))) =
        2 * Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v + u ^ 2 / 2) *
          u ^ (1 - p) := by
      have hu_eq : u * (u ^ p)⁻¹ = u ^ (1 - p) := by
        rw [← Real.rpow_neg hu_pos.le p, ← Real.rpow_one u, Real.rpow_one,
          show u * u ^ (-p) = u ^ (1 : ℝ) * u ^ (-p) by rw [Real.rpow_one],
          ← Real.rpow_add hu_pos, sub_eq_add_neg]
      have hexp_inv : (Real.exp (-u ^ 2 / 2))⁻¹ = Real.exp (u ^ 2 / 2) := by
        rw [← Real.exp_neg]; congr 1; ring
      have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v) /
            (u ^ p * ((2 * u)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2)))
          = 2 * Real.sqrt (2 * Real.pi) *
              (Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v) * (Real.exp (-u ^ 2 / 2))⁻¹) *
              (u * (u ^ p)⁻¹) := by
            field_simp [hu_pos.ne', hsqrt_ne, (Real.rpow_pos_of_pos hu_pos p).ne',
              Real.exp_ne_zero (-u ^ 2 / 2)]
        _ = 2 * Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v + u ^ 2 / 2) *
              u ^ (1 - p) := by rw [hexp_inv, ← Real.exp_add, hu_eq]
    calc Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v) / (u ^ p * gaussianQ u)
        ≤ 2 * Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v + u ^ 2 / 2) *
            u ^ (1 - p) := h1.trans_eq hdiv_eq
      _ ≤ 2 * Real.sqrt (2 * Real.pi) * Real.exp (-m ^ 2 / (2 * v) - c * u ^ 2) *
            u ^ (1 - p) := by gcongr
      _ = K * (u ^ (1 - p) * Real.exp (-c * u ^ 2)) := by
          rw [sub_eq_add_neg, Real.exp_add]; dsimp only [K]; ring_nf
  have hlim0 : Tendsto (fun u : ℝ ↦ K * (u ^ (1 - p) * Real.exp (-c * u ^ 2))) atTop (𝓝 0) := by
    have hsq_tend :
        Tendsto (fun u : ℝ ↦ (u ^ 2) ^ ((1 - p) / 2) * Real.exp (-c * u ^ 2)) atTop (𝓝 0) :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 - p) / 2) c hc_pos).comp
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have hcongr : (fun u : ℝ ↦ u ^ (1 - p) * Real.exp (-c * u ^ 2)) =ᶠ[atTop]
        fun u : ℝ ↦ (u ^ 2) ^ ((1 - p) / 2) * Real.exp (-c * u ^ 2) :=
      eventually_ge_atTop (0 : ℝ) |>.mono fun u hu ↦ by
        dsimp only
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu,
          show ((2 : ℕ) : ℝ) * ((1 - p) / 2) = 1 - p by ring]
    simpa only [mul_zero] using (hsq_tend.congr' hcongr.symm).const_mul K
  refine squeeze_zero' ?_ hdom hlim0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact div_nonneg (Real.exp_nonneg _) (mul_nonneg (Real.rpow_nonneg hu.le _) (gaussianQ_nonneg u))

/-- Borell–TIS super-exponential tail negligibility relative to `u ^ p * gaussianQ u` on a compact
interval `[c, d]` where `Var[X t; P] < 1`. -/
theorem borell_tis_Icc_tail_negligible_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {c d p : ℝ} (hgp : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Set.Icc c d, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc c d)) (hcd : c ≤ d)
    (hvar_lt : ∀ t ∈ Set.Icc c d, Var[X t; P] < 1) :
    Tendsto
      (fun u : ℝ ↦ P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc c d)} / (u ^ p * gaussianQ u))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hcd)
    (continuousOn_variance_of_isGaussianProcess hgp hcont)
  set v_max : ℝ := Var[X t_max; P]
  have hv_nn : 0 ≤ v_max := variance_nonneg _ _
  have hv_lt1 : v_max < 1 := hvar_lt t_max ht_max_mem
  have hv_le : ∀ t ∈ Set.Icc c d, Var[X t; P] ≤ v_max := fun t ht ↦ ht_max ht
  rcases eq_or_lt_of_le hv_nn with hv0 | hv_pos
  · obtain ⟨D, hD_cnt, hD_sub, hD_clos⟩ :=
      TopologicalSpace.exists_countable_dense_subset (Set.Icc c d)
    have : Countable D := hD_cnt.to_subtype
    have hD_zero : ∀ q : D, ∀ᵐ ω ∂P, X q.val ω = 0 := fun q ↦ by
      have hae := ae_eq_integral_of_variance_eq_zero (hgp.hasGaussianLaw_eval q.val).memLp_two
        (le_antisymm ((hv_le q.val (hD_sub q.property)).trans_eq hv0.symm) (variance_nonneg _ _))
      rwa [hmean q.val (hD_sub q.property)] at hae
    have hae_sup0 : ∀ᵐ ω ∂P, sSup ((X · ω) '' Set.Icc c d) = 0 := by
      filter_upwards [hcont, ae_all_iff.mpr hD_zero] with ω hω_cont hω_zero
      have hzero_Icc : ∀ t ∈ Set.Icc c d, X t ω = 0 := fun t ht ↦ eq_of_forall_dist_le fun ε hε ↦ by
        obtain ⟨δ, hδ, hdist⟩ := Metric.continuousOn_iff.mp hω_cont t ht ε hε
        obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp (hD_clos ht) δ hδ
        have hlt := hdist q (hD_sub hq_mem) (by rwa [dist_comm])
        rw [hω_zero ⟨q, hq_mem⟩, Real.dist_eq, zero_sub, abs_neg] at hlt
        simpa [Real.dist_eq] using hlt.le
      have himg : (X · ω) '' Set.Icc c d = {0} := by
        ext y; constructor
        · rintro ⟨t, ht, rfl⟩; exact mem_singleton_iff.mpr (hzero_Icc t ht)
        · intro hy; exact ⟨c, left_mem_Icc.mpr hcd, by
            dsimp only; rw [hzero_Icc c (left_mem_Icc.mpr hcd), mem_singleton_iff.mp hy]⟩
      rw [himg, csSup_singleton]
    have hev0 : ∀ᶠ u : ℝ in atTop,
        P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc c d)} / (u ^ p * gaussianQ u) = 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      have hsub : {ω | u ≤ sSup ((X · ω) '' Set.Icc c d)} ⊆
          {ω | sSup ((X · ω) '' Set.Icc c d) ≠ 0} := fun ω (hω : u ≤ _) h0 ↦ by linarith
      simp [Measure.real, measure_mono_null hsub (ae_iff.mp hae_sup0)]
    exact tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm)
  · set T := Set.Icc c d
    have : Nonempty T := ⟨⟨c, left_mem_Icc.mpr hcd⟩⟩
    have : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
    set X' : T → Ω → ℝ := fun t ω ↦ X t.val ω
    have hX'_sup_eq : ∀ ω, (⨆ t : T, X' t ω) = sSup ((X · ω) '' Set.Icc c d) := fun ω ↦ by
      rw [iSup, show range (fun t : T ↦ X' t ω) = (X · ω) '' Set.Icc c d by ext y; simp [X', T]]
    set m : ℝ := ∫ ω', ⨆ t : T, X' t ω' ∂P
    have hvar_bdd : BddAbove (range fun t : T ↦ Var[X' t; P]) :=
      ⟨v_max, Set.forall_mem_range.mpr fun t ↦ hv_le t.val t.property⟩
    have hvar_sup_pos : 0 < ⨆ t : T, Var[X' t; P] :=
      lt_of_lt_of_le hv_pos (le_ciSup hvar_bdd ⟨t_max, ht_max_mem⟩)
    refine squeeze_zero'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun u hu ↦
        div_nonneg measureReal_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (gaussianQ_nonneg u)))
      ?_ (tendsto_exp_neg_div_gaussianQ_mul_rpow (p := p) hv_pos hv_lt1 m)
    filter_upwards [eventually_ge_atTop (max 1 m)] with u hu
    have hu_pos : 0 < u := by linarith [le_max_left 1 m]
    have hconc := measureReal_iSup_sub_integral_ge_le (hgp.comp_right Subtype.val)
      (fun t ↦ hmean t.val t.property)
      (hcont.mono fun ω hω ↦ continuousOn_iff_continuous_domRestrict.mp hω)
      (by linarith [le_max_right 1 m] : 0 ≤ u - m)
    have hborell : P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc c d)} ≤
        Real.exp (-(1 / 2 : ℝ) * (u - m) ^ 2 / v_max) := by
      rw [show {ω | u ≤ sSup ((X · ω) '' Set.Icc c d)} =
          {ω | u - m ≤ (⨆ t : T, X' t ω) - m} by ext ω; simp [hX'_sup_eq ω]]
      refine hconc.trans (Real.exp_le_exp.mpr ?_)
      change -(1 / 2 : ℝ) * ((u - m) ^ 2 / ⨆ t : T, Var[X' t; P]) ≤
        -(1 / 2 : ℝ) * (u - m) ^ 2 / v_max
      rw [show -(1 / 2 : ℝ) * ((u - m) ^ 2 / ⨆ t : T, Var[X' t; P]) =
          -((1 / 2 : ℝ) * (u - m) ^ 2 / (⨆ t : T, Var[X' t; P])) by ring,
        show -(1 / 2 : ℝ) * (u - m) ^ 2 / v_max = -((1 / 2 : ℝ) * (u - m) ^ 2 / v_max) by ring,
        neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hvar_sup_pos
        (ciSup_le fun t ↦ hv_le t.val t.property)
    exact div_le_div_of_nonneg_right hborell
      (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (gaussianQ_nonneg u))

/-- Borell–TIS super-exponential tail negligibility relative to `u ^ p * gaussianQ (u / σ)` on a
compact interval `[c, d]` where `Var[X t; P] < σ ^ 2` (`0 < σ`). -/
theorem borell_tis_Icc_tail_negligible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {c d σ p : ℝ} (hgp : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Set.Icc c d, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc c d)) (hcd : c ≤ d) (hσ : 0 < σ)
    (hvar_lt : ∀ t ∈ Set.Icc c d, Var[X t; P] < σ ^ 2) :
    Tendsto
      (fun u : ℝ ↦
        P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc c d)} / (u ^ p * gaussianQ (u / σ)))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let Y : ℝ → Ω → ℝ := fun t ω ↦ σ⁻¹ * X t ω
  have hY_gp : IsGaussianProcess Y P := hgp.smul (fun _ ↦ σ⁻¹)
  have hY_mean : ∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ∂P = 0 := fun t ht ↦ by
    simp only [Y, integral_const_mul, hmean t ht, mul_zero]
  have hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d) :=
    hcont.mono fun _ω hω ↦ continuousOn_const.mul hω
  have hY_var : ∀ t ∈ Set.Icc c d, Var[Y t; P] < 1 := fun t ht ↦ by
    have hmul := mul_lt_mul_of_pos_left (hvar_lt t ht) (inv_pos.mpr (sq_pos_of_pos hσ))
    simpa only [Y, variance_const_mul, inv_pow,
      inv_mul_cancel₀ (sq_pos_of_pos hσ).ne'] using hmul
  have hY_tend := (borell_tis_Icc_tail_negligible_one (p := p) hY_gp hY_mean hY_cont hcd
    hY_var).comp (tendsto_id.atTop_div_const hσ)
  have hlim : Tendsto
      (fun u : ℝ ↦ σ ^ (-p) *
        (P.real {ω | u / σ ≤ sSup ((Y · ω) '' Set.Icc c d)} /
          ((u / σ) ^ p * gaussianQ (u / σ))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using hY_tend.const_mul (σ ^ (-p))
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hae : ∀ᵐ ω ∂P,
      (ω ∈ {ω | u ≤ sSup ((X · ω) '' Set.Icc c d)} ↔
       ω ∈ {ω | u / σ ≤ sSup ((Y · ω) '' Set.Icc c d)}) := by
    filter_upwards [hcont] with ω hω
    have hne : ((X · ω) '' Set.Icc c d).Nonempty := (nonempty_Icc.mpr hcd).image _
    have hbdd : BddAbove ((X · ω) '' Set.Icc c d) :=
      (isCompact_Icc.image_of_continuousOn hω).bddAbove
    have hneY : ((Y · ω) '' Set.Icc c d).Nonempty := (nonempty_Icc.mpr hcd).image _
    have hbddY : BddAbove ((Y · ω) '' Set.Icc c d) :=
      (isCompact_Icc.image_of_continuousOn (continuousOn_const.mul hω)).bddAbove
    have hsup_eq : sSup ((Y · ω) '' Set.Icc c d) = σ⁻¹ * sSup ((X · ω) '' Set.Icc c d) := by
      refine le_antisymm ?_ ?_
      · refine csSup_le hneY ?_
        rintro _ ⟨t, ht, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨t, ht, rfl⟩) (inv_nonneg.mpr hσ.le)
      · rw [← div_eq_inv_mul, div_le_iff₀ hσ, mul_comm]
        refine csSup_le hne ?_
        rintro _ ⟨t, ht, rfl⟩
        have hle : Y t ω ≤ sSup ((Y · ω) '' Set.Icc c d) := le_csSup hbddY ⟨t, ht, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left hle hσ.le
        simpa only [Y, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] using hmul
    simp only [hsup_eq, div_eq_inv_mul]
    exact ⟨fun h ↦ mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hσ.le),
      fun h ↦ by
        have := mul_le_mul_of_nonneg_left h hσ.le
        rwa [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul,
          ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul] at this⟩
  have hP_eq : P.real {ω | u ≤ sSup ((X · ω) '' Set.Icc c d)} =
      P.real {ω | u / σ ≤ sSup ((Y · ω) '' Set.Icc c d)} := by
    simp only [Measure.real, measure_congr (Filter.eventuallyEqSet_iff.mpr hae)]
  have hrpow : (u / σ) ^ p = u ^ p * σ ^ (-p) := by
    rw [Real.div_rpow hu.le hσ.le, Real.rpow_neg hσ.le, div_eq_mul_inv]
  rw [hP_eq, hrpow]
  have hσp_ne : σ ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hσ (-p)).ne'
  field_simp [hσp_ne]

/-- Borell–TIS super-exponential tail negligibility outside a neighborhood `[t₀ - δ, t₀ + δ]` of
a point `t₀` where `Var[X t; P] < 1` for all `t ∈ [a, b] \ {t₀}`. -/
theorem piterbarg_outside_peak_tail_negligible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {a t₀ b δ p : ℝ} (hgp : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Set.Icc a b, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc a b))
    (hvar_lt : ∀ t ∈ Set.Icc a b, t ≠ t₀ → Var[X t; P] < 1)
    (hδ0 : 0 < δ) (hδa : a ≤ t₀ - δ) (hδb : t₀ + δ ≤ b) :
    Tendsto
      (fun u : ℝ ↦
        P.real {ω | u ≤ sSup ((X · ω) '' (Set.Icc a (t₀ - δ) ∪ Set.Icc (t₀ + δ) b))} /
          (u ^ p * gaussianQ u))
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hsub1 : Set.Icc a (t₀ - δ) ⊆ Set.Icc a b := Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : Set.Icc (t₀ + δ) b ⊆ Set.Icc a b := Icc_subset_Icc (by linarith) le_rfl
  have ht1 := borell_tis_Icc_tail_negligible_one (p := p) hgp (fun t ht ↦ hmean t (hsub1 ht))
    (hcont.mono fun _ω hω ↦ hω.mono hsub1) hδa
    (fun t ht ↦ hvar_lt t (hsub1 ht) (by linarith [ht.2]))
  have ht2 := borell_tis_Icc_tail_negligible_one (p := p) hgp (fun t ht ↦ hmean t (hsub2 ht))
    (hcont.mono fun _ω hω ↦ hω.mono hsub2) hδb
    (fun t ht ↦ hvar_lt t (hsub2 ht) (by linarith [ht.1]))
  refine squeeze_zero'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun u hu ↦
      div_nonneg measureReal_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (gaussianQ_nonneg u)))
    ?_ (by simpa only [add_zero] using ht1.add ht2)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hsub :
      ∀ᵐ ω ∂P, ω ∈ {ω | u ≤ sSup ((X · ω) '' (Set.Icc a (t₀ - δ) ∪ Set.Icc (t₀ + δ) b))} →
        ω ∈ {ω | u ≤ sSup ((X · ω) '' Set.Icc a (t₀ - δ))} ∪
          {ω | u ≤ sSup ((X · ω) '' Set.Icc (t₀ + δ) b)} := by
    filter_upwards [hcont] with ω hω (hω_le : u ≤ _)
    have hbdd1 := (isCompact_Icc.image_of_continuousOn (hω.mono hsub1)).bddAbove
    have hbdd2 := (isCompact_Icc.image_of_continuousOn (hω.mono hsub2)).bddAbove
    rw [image_union, csSup_union hbdd1 ((nonempty_Icc.mpr hδa).image _) hbdd2
      ((nonempty_Icc.mpr hδb).image _)] at hω_le
    exact le_max_iff.mp hω_le
  have hmeas := (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)).trans
    (measureReal_union_le _ _)
  rw [← add_div]
  exact div_le_div_of_nonneg_right hmeas
    (mul_nonneg (Real.rpow_nonneg hu.le _) (gaussianQ_nonneg u))

end ContinuityAndOutsidePeak

section NonstationaryPairBounds

private lemma measureReal_mono_ae_of_isProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s t : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ s → ω ∈ t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma isGaussianProcess_add_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} (hY : IsGaussianProcess Y P) :
    IsGaussianProcess (fun (p : ℝ × ℝ) ω ↦ Y p.1 ω + Y p.2 ω) P := by
  classical
  refine hY.of_isGaussianProcess fun p ↦ ⟨{p.1, p.2},
    ContinuousLinearMap.proj ⟨p.1, Finset.mem_insert_self p.1 {p.2}⟩ +
      ContinuousLinearMap.proj ⟨p.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)⟩,
    fun _ ↦ by simp⟩

private lemma ae_continuousOn_add_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {c d a₁ b₁ a₂ b₂ : ℝ}
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d))
    (ha₁b₁ : Set.Icc a₁ b₁ ⊆ Set.Icc c d) (ha₂b₂ : Set.Icc a₂ b₂ ⊆ Set.Icc c d) :
    ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ ↦ Y p.1 ω + Y p.2 ω) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
  hY_cont.mono fun _ω hω ↦
    ((hω.mono ha₁b₁).comp continuous_fst.continuousOn (fun _ hp ↦ (mem_prod.mp hp).1)).add
      ((hω.mono ha₂b₂).comp continuous_snd.continuousOn (fun _ hp ↦ (mem_prod.mp hp).2))

private lemma centered_variance_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : MemLp Z 2 P) (hE : ∫ ω, Z ω ∂P = 0) :
    Var[Z; P] = ∫ ω, Z ω ^ 2 ∂P := by
  rw [variance_eq_sub hZ, hE, zero_pow two_ne_zero, sub_zero]; rfl

private lemma gaussian_centered_upper_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P) (hmean : ∫ ω, Z ω ∂P = 0) {v r : ℝ} (hr : 0 < r)
    (hvar : ∫ ω, Z ω ^ 2 ∂P ≤ v) :
    P.real {ω | r ≤ Z ω} ≤ (1 / 2) * Real.exp (-r ^ 2 / (2 * v)) := by
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hVar_nn : 0 ≤ Var[Z; P] := variance_nonneg Z P
  have hVar_le : Var[Z; P] ≤ v :=
    (centered_variance_eq_integral_sq hZ.memLp_two hmean).le.trans hvar
  have hmeas : P {ω | r ≤ Z ω} = (gaussianReal 0 Var[Z; P].toNNReal) (Ici r) := by
    rw [← hmean, ← hZ.map_eq_gaussianReal,
      Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ici]; rfl
  rw [Measure.real, hmeas]
  rcases eq_or_lt_of_le hVar_nn with hzero | hpos
  · rw [show Var[Z; P].toNNReal = 0 by rw [← hzero]; simp, gaussianReal_zero_var,
      Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (by simp [hr.not_ge] : (0 : ℝ) ∉ Ici r), ENNReal.toReal_zero]
    positivity
  · set v₀ : ℝ≥0 := Var[Z; P].toNNReal
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by linarith [Real.toNNReal_eq_zero.mp h]
    have hIci : gaussianReal 0 v₀ (Ici r) = gaussianReal 0 v₀ (Ioi r) := by
      have : NullSingletonClass (gaussianReal 0 v₀) := nullSingletonClass_gaussianReal hv₀_ne
      refine le_antisymm ?_ (measure_mono Ioi_subset_Ici_self)
      rw [show Ici r = Ioi r ∪ {r} by ext x; simp [le_iff_eq_or_lt]]
      exact (measure_union_le _ _).trans (by simp [measure_singleton r])
    rw [hIci, show (gaussianReal 0 v₀ (Ioi r)).toReal = gaussianQ (r / Real.sqrt (v₀ : ℝ)) by
        change (gaussianReal 0 v₀).real (Ioi r) = _
        rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 hv₀_ne r, gaussianQ_eq_erfc_div_two]
        congr 2; rw [sub_zero, div_div, ← Real.sqrt_mul (NNReal.coe_nonneg v₀), mul_comm]]
    refine (gaussianQ_le_half_mul_exp_neg_sq_div_two
      (div_nonneg hr.le (Real.sqrt_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [div_pow, Real.sq_sqrt (NNReal.coe_nonneg v₀), Real.coe_toNNReal _ hVar_nn,
      show -(r ^ 2 / Var[Z; P]) / 2 = -(r ^ 2 / (2 * Var[Z; P])) by ring, neg_div]
    linarith [div_le_div_of_nonneg_left (sq_nonneg r) (by positivity)
      (by linarith : 2 * Var[Z; P] ≤ 2 * v)]

private lemma exp_neg_nine_eighths_le_gaussianQ_sqrt_two {u : ℝ} (hu : 72 ≤ u) :
    Real.exp (-(9 / 8 : ℝ) * u ^ 2) ≤ gaussianQ (Real.sqrt 2 * u) := by
  have hu_pos : 0 < u := by linarith
  have hQ_gt := (gaussianQ_eq_millsRatio_mul_gaussianPDFReal (Real.sqrt 2 * u)).symm ▸
    mul_lt_mul_of_pos_right (div_add_one_lt_millsRatio (Real.sqrt 2 * u))
      (gaussianPDFReal_pos 0 1 _ one_ne_zero)
  have hsq : (Real.sqrt 2 * u) ^ 2 = 2 * u ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hpdf : gaussianPDFReal 0 1 (Real.sqrt 2 * u) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, hsq]; congr 2; ring
  have hsqrt_pi : Real.sqrt (2 * Real.pi) ≤ 3 :=
    (Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four] : 2 * Real.pi ≤ 3 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hfrac1 : 1 / (3 * u) ≤ Real.sqrt 2 * u / (2 * u ^ 2 + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  have hfrac2 : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]; exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_pi
  have hlower : (9 * u)⁻¹ * Real.exp (-u ^ 2) ≤ gaussianQ (Real.sqrt 2 * u) := by
    have hprod : (9 * u)⁻¹ ≤
        (Real.sqrt 2 * u / (2 * u ^ 2 + 1)) * (Real.sqrt (2 * Real.pi))⁻¹ :=
      (by ring : (9 * u)⁻¹ = (1 / (3 * u)) * (1 / 3)).trans_le
        (mul_le_mul hfrac1 hfrac2 (by positivity) (by positivity))
    calc (9 * u)⁻¹ * Real.exp (-u ^ 2)
        ≤ (Real.sqrt 2 * u / (2 * u ^ 2 + 1)) * (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-u ^ 2) := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
      _ = (Real.sqrt 2 * u / ((Real.sqrt 2 * u) ^ 2 + 1)) *
            gaussianPDFReal 0 1 (Real.sqrt 2 * u) := by rw [hsq, hpdf, mul_assoc]
      _ ≤ gaussianQ (Real.sqrt 2 * u) := hQ_gt.le
  have hexp_dom : 9 * u ≤ Real.exp ((1 / 8 : ℝ) * u ^ 2) := by
    linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * u ^ 2), show 9 * u ≤ (1 / 8 : ℝ) * u ^ 2 + 1 by
      nlinarith]
  have hexp_le : Real.exp (-(9 / 8 : ℝ) * u ^ 2) ≤ (9 * u)⁻¹ * Real.exp (-u ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hexp_dom (Real.exp_nonneg _)).trans_eq
      (by rw [← Real.exp_add]; congr 1; ring)
  exact hexp_le.trans hlower

private lemma exists_mem_Icc_ge_sSup_of_continuousOn {f : ℝ → ℝ} {a b u : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hu : u ≤ sSup (f '' Icc a b)) :
    ∃ s ∈ Icc a b, u ≤ f s := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf
  exact ⟨s, hs, hu.trans (csSup_le ((nonempty_Icc.mpr hab).image f)
    (fun _ ⟨_, hx, hx_eq⟩ ↦ hx_eq ▸ hmax hx))⟩

private lemma Icc_subset_iUnion_grid (c : ℝ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) :
    Icc c (c + L) ⊆
      ⋃ i : Fin N, Icc (c + (i : ℝ) * (L / N)) (c + ((i : ℝ) + 1) * (L / N)) := by
  intro x ⟨hcx, hxcL⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rcases eq_or_lt_of_le hxcL with rfl | hlt
  · refine mem_iUnion.mpr ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_, ?_⟩
    · have : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; linarith
      rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      nlinarith [show ((N : ℝ) - 1) * (L / N) = (((N : ℝ) - 1) / N) * L by ring]
    · rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one,
        show ((N : ℝ) - 1 + 1) * (L / N) = L by field_simp [hN_pos.ne']; ring]
  · set q : ℝ := (x - c) * (N : ℝ) / L
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt : q < (N : ℝ) := by simp only [q]; rw [div_lt_iff₀ hL]; nlinarith
    set k : ℕ := Nat.floor q
    have hk_lt : k < N := by exact_mod_cast (Nat.floor_le hq_nn).trans_lt hq_lt
    refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · have h2 : (k : ℝ) * L ≤ (x - c) * (N : ℝ) := (le_div_iff₀ hL).mp (Nat.floor_le hq_nn)
      linarith [show (k : ℝ) * (L / N) ≤ x - c by
        rwa [show (k : ℝ) * (L / N) = ((k : ℝ) * L) / N by ring, div_le_iff₀ hN_pos]]
    · have h2 : (x - c) * (N : ℝ) ≤ ((k : ℝ) + 1) * L :=
        ((div_lt_iff₀ hL).mp (Nat.lt_floor_add_one q)).le
      linarith [show x - c ≤ ((k : ℝ) + 1) * (L / N) by
        rwa [show ((k : ℝ) + 1) * (L / N) = (((k : ℝ) + 1) * L) / N by ring, le_div_iff₀ hN_pos]]

private lemma normalized_diff_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} {d₁ d₂ C₂ D : ℝ} (hZ₁ : MemLp Z₁ 2 P) (hZ₂ : MemLp Z₂ 2 P)
    (hd₁ : Real.sqrt (1 / 2) ≤ d₁) (hd₂ : Real.sqrt (1 / 2) ≤ d₂) (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D)
    (hdiff : ∫ ω, (Z₁ ω - Z₂ ω) ^ 2 ∂P ≤ 4 * C₂ * D) (hsq2 : ∫ ω, Z₂ ω ^ 2 ∂P ≤ 4)
    (hd_diff : (d₂ ^ 2 - d₁ ^ 2) ^ 2 ≤ 16 * C₂ * D) :
    ∫ ω, (d₁⁻¹ * Z₁ ω - d₂⁻¹ * Z₂ ω) ^ 2 ∂P ≤ 1000 * C₂ * D := by
  have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hd₁
  have hd₂_pos : 0 < d₂ := lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) hd₂
  have hpt : ∀ ω, (d₁⁻¹ * Z₁ ω - d₂⁻¹ * Z₂ ω) ^ 2 ≤
      2 * (d₁⁻¹ ^ 2 * (Z₁ ω - Z₂ ω) ^ 2) + 2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * Z₂ ω ^ 2) := fun ω ↦ by
    rw [show d₁⁻¹ * Z₁ ω - d₂⁻¹ * Z₂ ω = d₁⁻¹ * (Z₁ ω - Z₂ ω) + (d₁⁻¹ - d₂⁻¹) * Z₂ ω by ring]
    nlinarith [sq_nonneg (d₁⁻¹ * (Z₁ ω - Z₂ ω) - (d₁⁻¹ - d₂⁻¹) * Z₂ ω)]
  have hint1 : Integrable (fun ω ↦ 2 * (d₁⁻¹ ^ 2 * (Z₁ ω - Z₂ ω) ^ 2)) P :=
    ((hZ₁.sub hZ₂).integrable_sq.const_mul _).const_mul _
  have hint2 : Integrable (fun ω ↦ 2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * Z₂ ω ^ 2)) P :=
    (hZ₂.integrable_sq.const_mul _).const_mul _
  have hinv_le : d₁⁻¹ ^ 2 ≤ 2 := by
    have hd₁_sq_lb : (1 / 2 : ℝ) ≤ d₁ ^ 2 :=
      (Real.sq_sqrt (by norm_num)).symm.le.trans
        (sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]) hd₁)
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hterm1 : 2 * (d₁⁻¹ ^ 2 * ∫ ω, (Z₁ ω - Z₂ ω) ^ 2 ∂P) ≤ 16 * C₂ * D := by
    have hnn : 0 ≤ ∫ ω, (Z₁ ω - Z₂ ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [mul_le_mul hinv_le hdiff hnn (by norm_num)]
  have hinv_diff_sq : (d₁⁻¹ - d₂⁻¹) ^ 2 ≤ 32 * C₂ * D := by
    have hsum_ne : d₁ + d₂ ≠ 0 := by linarith
    have hdiff_inv : d₁⁻¹ - d₂⁻¹ = (d₂ ^ 2 - d₁ ^ 2) / (d₁ * d₂ * (d₁ + d₂)) := by
      field_simp [hd₁_pos.ne', hd₂_pos.ne', hsum_ne]; ring
    have h3 : (1 / 2 : ℝ) ≤ d₁ * d₂ :=
      (Real.mul_self_sqrt (by norm_num)).symm.le.trans
        (mul_le_mul hd₁ hd₂ (Real.sqrt_nonneg _) hd₁_pos.le)
    have h4 : (2 : ℝ) ≤ (d₁ + d₂) ^ 2 :=
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num :
        (2 : ℝ) = (2 * Real.sqrt (1 / 2)) ^ 2).le.trans
        (sq_le_sq' (by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]) (by linarith))
    have hden_lb : (1 / 2 : ℝ) ≤ (d₁ * d₂ * (d₁ + d₂)) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (d₁ * d₂)]
    rw [hdiff_inv, div_pow]
    exact (div_le_div₀ (by positivity) hd_diff (by norm_num) hden_lb).trans_eq (by ring)
  have hterm2 : 2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * ∫ ω, Z₂ ω ^ 2 ∂P) ≤ 256 * C₂ * D := by
    have hnn : 0 ≤ ∫ ω, Z₂ ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith [mul_le_mul hinv_diff_sq hsq2 hnn (by positivity)]
  have hC₂D_nn : 0 ≤ C₂ * D := mul_nonneg hC₂ hD
  calc ∫ ω, (d₁⁻¹ * Z₁ ω - d₂⁻¹ * Z₂ ω) ^ 2 ∂P
      ≤ ∫ ω, (2 * (d₁⁻¹ ^ 2 * (Z₁ ω - Z₂ ω) ^ 2) + 2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * Z₂ ω ^ 2)) ∂P :=
        integral_mono ((hZ₁.const_mul d₁⁻¹).sub (hZ₂.const_mul d₂⁻¹)).integrable_sq
          (hint1.add hint2) hpt
    _ = 2 * (d₁⁻¹ ^ 2 * ∫ ω, (Z₁ ω - Z₂ ω) ^ 2 ∂P) +
        2 * ((d₁⁻¹ - d₂⁻¹) ^ 2 * ∫ ω, Z₂ ω ^ 2 ∂P) := by
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
          integral_const_mul, integral_const_mul]
    _ ≤ 1000 * C₂ * D := by nlinarith

private lemma gaussianQ_le_two_mul_exp_mul_gaussianQ_aux {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    gaussianQ v ≤ 2 * Real.exp (-(v ^ 2 - u ^ 2) / 2) * gaussianQ u := by
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
  have hQv_le : gaussianQ v ≤ u⁻¹ * gaussianPDFReal 0 1 v := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    exact mul_le_mul_of_nonneg_right
      ((millsRatio_lt_inv hv_pos).le.trans (inv_anti₀ hu_pos huv))
      (gaussianPDFReal_pos 0 1 v one_ne_zero).le
  have hpdf_ratio :
      gaussianPDFReal 0 1 v = Real.exp (-(v ^ 2 - u ^ 2) / 2) * gaussianPDFReal 0 1 u := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hQu_ge : u⁻¹ * gaussianPDFReal 0 1 u ≤ 2 * gaussianQ u := by
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
    have hmills : (2 * u)⁻¹ ≤ millsRatio u :=
      ((inv_eq_one_div _).trans_le ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith))).trans (div_add_one_lt_millsRatio u).le
    have h2 : u⁻¹ ≤ 2 * millsRatio u := by
      have := mul_le_mul_of_nonneg_left hmills (by norm_num : (0 : ℝ) ≤ 2)
      rwa [show 2 * (2 * u)⁻¹ = u⁻¹ by field_simp [hu_pos.ne']] at this
    calc u⁻¹ * gaussianPDFReal 0 1 u
        ≤ (2 * millsRatio u) * gaussianPDFReal 0 1 u :=
          mul_le_mul_of_nonneg_right h2 (gaussianPDFReal_pos 0 1 u one_ne_zero).le
      _ = 2 * (millsRatio u * gaussianPDFReal 0 1 u) := by ring
  calc gaussianQ v ≤ u⁻¹ * gaussianPDFReal 0 1 v := hQv_le
    _ = Real.exp (-(v ^ 2 - u ^ 2) / 2) * (u⁻¹ * gaussianPDFReal 0 1 u) := by
          rw [hpdf_ratio]; ring
    _ ≤ Real.exp (-(v ^ 2 - u ^ 2) / 2) * (2 * gaussianQ u) :=
          mul_le_mul_of_nonneg_left hQu_ge (Real.exp_nonneg _)
    _ = 2 * Real.exp (-(v ^ 2 - u ^ 2) / 2) * gaussianQ u := by ring

private lemma nonstationary_pair_box_case_nondeg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {c d α C₂ a₁ b₁ a₂ b₂ r_bound u : ℝ}
    (hY_gp : IsGaussianProcess Y P)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d))
    (ha₁b₁ : Set.Icc a₁ b₁ ⊆ Set.Icc c d) (ha₂b₂ : Set.Icc a₂ b₂ ⊆ Set.Icc c d)
    (hα0 : 0 < α) (hC₂ : 0 < C₂) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hr0 : 0 ≤ r_bound) (hu1 : 1 ≤ u)
    (hZ_mean : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∫ ω, (Y p.1 ω + Y p.2 ω) ∂P = 0)
    (hZ_sq : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      ∫ ω, (Y p.1 ω + Y p.2 ω) ^ 2 ∂P = 2 + 2 * cov[Y p.1, Y p.2; P])
    (hZ_sq_le4 : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∫ ω, (Y p.1 ω + Y p.2 ω) ^ 2 ∂P ≤ 4)
    (hZ_var : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      ∫ ω, ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2 ∂P ≤
        4 * C₂ * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α))
    (hcov_diff_sq : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      (cov[Y p.1, Y p.2; P] - cov[Y q.1, Y q.2; P]) ^ 2 ≤
        4 * C₂ * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α))
    (hvar_lb : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, (1 / 2 : ℝ) ≤ 2 + 2 * cov[Y p.1, Y p.2; P])
    (hsmall_box : 1000 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) ≤ (1 / 2) * (u ^ 2)⁻¹)
    (hcov_le : ∀ s ∈ Icc a₁ b₁, ∀ t ∈ Icc a₂ b₂, cov[Y s, Y t; P] ≤ r_bound) :
    P.real {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
                u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} ≤
      gaussianRectSupConst α 1 * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) := by
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  set R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  set Z : ℝ × ℝ → Ω → ℝ := fun p ω ↦ Y p.1 ω + Y p.2 ω
  have hZ_gp : IsGaussianProcess Z P := isGaussianProcess_add_pair hY_gp
  have hZ_cont := ae_continuousOn_add_pair hY_cont ha₁b₁ ha₂b₂
  set d_fn : ℝ × ℝ → ℝ := fun p ↦ Real.sqrt (2 + 2 * cov[Y p.1, Y p.2; P])
  set W : ℝ × ℝ → Ω → ℝ := fun p ω ↦ (d_fn p)⁻¹ * Z p ω
  have hd_sq : ∀ p ∈ R, d_fn p ^ 2 = 2 + 2 * cov[Y p.1, Y p.2; P] := fun p hp ↦
    Real.sq_sqrt (by linarith [hvar_lb p hp])
  have hd_pos : ∀ p ∈ R, 0 < d_fn p := fun p hp ↦ Real.sqrt_pos.mpr (by linarith [hvar_lb p hp])
  have hcov_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cov[Y p.1, Y p.2; P]) R := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    set δ : ℝ := (ε ^ 2 / (8 * C₂)) ^ (1 / α)
    refine ⟨δ, Real.rpow_pos_of_pos (by positivity) _, fun q hq hqp ↦ ?_⟩
    have hδα : δ ^ α = ε ^ 2 / (8 * C₂) := by
      dsimp only [δ]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne',
        Real.rpow_one]
    have h1 : |q.1 - p.1| < δ :=
      (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hqp)
    have h2 : |q.2 - p.2| < δ :=
      (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, Real.dist_eq] using hqp)
    have hlt : (cov[Y q.1, Y q.2; P] - cov[Y p.1, Y p.2; P]) ^ 2 < ε ^ 2 := by
      calc (cov[Y q.1, Y q.2; P] - cov[Y p.1, Y p.2; P]) ^ 2
          ≤ 4 * C₂ * (|q.1 - p.1| ^ α + |q.2 - p.2| ^ α) := hcov_diff_sq q hq p hp
        _ < 4 * C₂ * (δ ^ α + δ ^ α) := by gcongr
        _ = ε ^ 2 := by rw [hδα]; field_simp [hC₂.ne']; ring
    rw [Real.dist_eq]; exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hlt hε.le)
  have hW_cont : ∀ᵐ ω ∂P, ContinuousOn (fun p ↦ W p ω) R :=
    hZ_cont.mono fun ω hω ↦
      (((continuousOn_const.add (continuousOn_const.mul hcov_cont)).sqrt).inv₀
        fun p hp ↦ (hd_pos p hp).ne').mul hω
  have hW_unit : ∀ p ∈ R, ∫ ω, W p ω ^ 2 ∂P = 1 := fun p hp ↦ by
    simp only [W, Z, mul_pow, integral_const_mul, hZ_sq p hp, ← hd_sq p hp]
    have hne : d_fn p ≠ 0 := (hd_pos p hp).ne'; field_simp [hne]
  have hW_var : ∀ p ∈ R, ∀ q ∈ R,
      ∫ ω, (W p ω - W q ω) ^ 2 ∂P ≤ 1000 * C₂ * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) :=
    fun p hp q hq ↦ by
      have hnum_ub : (d_fn q ^ 2 - d_fn p ^ 2) ^ 2 ≤
          16 * C₂ * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := by
        rw [hd_sq q hq, hd_sq p hp, show (2 + 2 * cov[Y q.1, Y q.2; P]) -
            (2 + 2 * cov[Y p.1, Y p.2; P]) =
            -2 * (cov[Y p.1, Y p.2; P] - cov[Y q.1, Y q.2; P]) by ring, mul_pow]
        nlinarith [hcov_diff_sq p hp q hq]
      exact normalized_diff_integral_sq_le
        (hZ_gp.hasGaussianLaw_eval p).memLp_two (hZ_gp.hasGaussianLaw_eval q).memLp_two
        (Real.sqrt_le_sqrt (hvar_lb p hp)) (Real.sqrt_le_sqrt (hvar_lb q hq)) hC₂.le
        (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
        (hZ_var p hp q hq) (hZ_sq_le4 q hq) hnum_ub
  set σ_max : ℝ := 1 / (Real.sqrt 2 * u)
  have hσ_le : σ_max ≤ 1 := by
    simp only [σ_max]; rw [div_le_one (by positivity)]
    nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  have hsmall : 1000 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) ≤ σ_max ^ 2 := by
    rwa [show σ_max ^ 2 = (1 / 2) * (u ^ 2)⁻¹ by
      simp only [σ_max, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring]
  set u' : ℝ := u * Real.sqrt (2 / (1 + r_bound))
  have hu'_le : u' ≤ Real.sqrt 2 * u := by
    have h2 : Real.sqrt (2 / (1 + r_bound)) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by rw [div_le_iff₀ (by linarith)]; linarith)
    nlinarith
  have hW_tail := gaussian_rect_sup_tail_le_mul_gaussianQ (hZ_gp.smul (fun p ↦ (d_fn p)⁻¹))
    hab₁ hab₂ (by positivity : 0 < 1000 * C₂) hα0
    (fun p hp ↦ by
      change ∫ ω, (d_fn p)⁻¹ * (Y p.1 ω + Y p.2 ω) ∂P = 0
      rw [integral_const_mul, hZ_mean p hp, mul_zero])
    hW_cont hW_unit hW_var (by positivity) hσ_le hsmall
    (mul_pos hu_pos (Real.sqrt_pos.mpr (by positivity)))
    ((mul_le_mul_of_nonneg_right hu'_le (by positivity)).trans_eq
      (mul_one_div_cancel (by positivity)))
  have hsub :
      ∀ᵐ ω ∂P, ω ∈ {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
          u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} →
        ω ∈ {ω | u' ≤ sSup ((fun p ↦ W p ω) '' R)} := by
    filter_upwards [hY_cont, hW_cont] with ω hω hωW ⟨h1, h2⟩
    obtain ⟨s, hs, hYs⟩ := exists_mem_Icc_ge_sSup_of_continuousOn hab₁.le (hω.mono ha₁b₁) h1
    obtain ⟨t, ht, hYt⟩ := exists_mem_Icc_ge_sSup_of_continuousOn hab₂.le (hω.mono ha₂b₂) h2
    have hratio : 2 / Real.sqrt (2 * (1 + r_bound)) = Real.sqrt (2 / (1 + r_bound)) := by
      have hsq1 : (2 / Real.sqrt (2 * (1 + r_bound))) ^ 2 = 2 / (1 + r_bound) := by
        rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [show 1 + r_bound ≠ 0 by linarith]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / Real.sqrt (2 * (1 + r_bound))), hsq1]
    have hinv_ge := inv_anti₀ (hd_pos (s, t) ⟨hs, ht⟩)
      (Real.sqrt_le_sqrt (by linarith [hcov_le s hs t ht] : 2 + 2 * cov[Y s, Y t; P] ≤
        2 * (1 + r_bound)))
    have hW_ge : u' ≤ W (s, t) ω := by
      have hu'_eq : u' = (Real.sqrt (2 * (1 + r_bound)))⁻¹ * (2 * u) := by
        dsimp only [u']; rw [← hratio]; ring
      exact hu'_eq.trans_le (mul_le_mul hinv_ge (by simp only [Z]; linarith : 2 * u ≤ Z (s, t) ω)
        (by positivity) (inv_nonneg.mpr (hd_pos (s, t) ⟨hs, ht⟩).le))
    have hbdd := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hωW).bddAbove
    exact hW_ge.trans (le_csSup hbdd ⟨(s, t), ⟨hs, ht⟩, rfl⟩)
  exact (measureReal_mono_ae_of_isProb hsub).trans hW_tail

private lemma nonstationary_pair_box_case_deg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {c d α C₂ a₁ b₁ a₂ b₂ r_bound u : ℝ}
    (hY_gp : IsGaussianProcess Y P)
    (hY_cont : ∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d))
    (ha₁b₁ : Set.Icc a₁ b₁ ⊆ Set.Icc c d) (ha₂b₂ : Set.Icc a₂ b₂ ⊆ Set.Icc c d)
    (hα0 : 0 < α) (hC₂ : 0 < C₂) (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hr0 : 0 ≤ r_bound) (hu72 : 72 ≤ u)
    (hu_cα : 1 / Real.sqrt (dyadicChainingRate α) ≤ u)
    (hZ_mean : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∫ ω, (Y p.1 ω + Y p.2 ω) ∂P = 0)
    (hZ_p0_var : ∫ ω, (Y a₁ ω + Y a₂ ω) ^ 2 ∂P ≤ 1)
    (hZ_var : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂, ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
      ∫ ω, ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2 ∂P ≤
        4 * C₂ * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α))
    (hden_le : 4 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) ≤ (1 / 500 : ℝ) * (u ^ 2)⁻¹) :
    P.real {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
                u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} ≤
      (1 + max 8 (Real.exp (8 / α))) * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) := by
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  have hu_pos : 0 < u := by linarith
  set R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  set Z : ℝ × ℝ → Ω → ℝ := fun p ω ↦ Y p.1 ω + Y p.2 ω
  set p₀ : ℝ × ℝ := (a₁, a₂)
  have hp₀ : p₀ ∈ R := ⟨left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hab₂.le⟩
  have hZ_gp : IsGaussianProcess Z P := isGaussianProcess_add_pair hY_gp
  have hZ_cont := ae_continuousOn_add_pair hY_cont ha₁b₁ ha₂b₂
  have hterm1 : P.real {ω | (3 / 2 : ℝ) * u ≤ Z p₀ ω} ≤
      (1 / 2) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) :=
    (gaussian_centered_upper_tail_le (hZ_gp.hasGaussianLaw_eval p₀) (hZ_mean p₀ hp₀)
      (by positivity : 0 < (3 / 2 : ℝ) * u) hZ_p0_var).trans_eq (by congr 2; ring)
  have hterm2 : P.real {ω | (1 / 2 : ℝ) * u ≤ sSup ((fun p ↦ |Z p ω - Z p₀ ω|) '' R)} ≤
      max 8 (Real.exp (8 / α)) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) := by
    refine (gaussian_sup_sub_corner_tail_2d hZ_gp hab₁ hab₂ (by positivity : 0 < 4 * C₂) hα0
      hZ_mean hZ_cont hZ_var (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * u)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    set c_α : ℝ := dyadicChainingRate α
    have hcα_pos : 0 < c_α := dyadicChainingRate_pos hα0
    have hden_pos : 0 < 4 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) :=
      mul_pos (by positivity) (add_pos (Real.rpow_pos_of_pos (sub_pos.mpr hab₁) α)
        (Real.rpow_pos_of_pos (sub_pos.mpr hab₂) α))
    have hcαu : 1 ≤ c_α * u ^ 2 := by
      have h1 : 1 ≤ u * Real.sqrt c_α := (div_le_iff₀ (Real.sqrt_pos.mpr hcα_pos)).mp hu_cα
      have h2 := sq_le_sq' (by linarith [mul_pos hu_pos (Real.sqrt_pos.mpr hcα_pos)]) h1
      rwa [one_pow, mul_pow, Real.sq_sqrt hcα_pos.le, mul_comm] at h2
    have hdiv_ge : 500 * c_α * u ^ 2 ≤ c_α / (4 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α)) :=
      (by field_simp [hu_pos.ne'] : 500 * c_α * u ^ 2 = c_α / ((1 / 500 : ℝ) * (u ^ 2)⁻¹)).trans_le
        (div_le_div_of_nonneg_left hcα_pos.le hden_pos hden_le)
    have hexp_ge : (9 / 8 : ℝ) * u ^ 2 ≤
        (c_α / (4 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α))) * ((1 / 2 : ℝ) * u) ^ 2 := by
      calc (9 / 8 : ℝ) * u ^ 2 ≤ 125 * (c_α * u ^ 2) * u ^ 2 := by nlinarith
        _ = (500 * c_α * u ^ 2) * ((1 / 2 : ℝ) * u) ^ 2 := by ring
        _ ≤ (c_α / (4 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α))) * ((1 / 2 : ℝ) * u) ^ 2 :=
              mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg _)
    linarith
  have hsub :
      ∀ᵐ ω ∂P, ω ∈ {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
          u ≤ sSup ((Y · ω) '' Icc a₂ b₂)} →
        ω ∈ {ω | (3 / 2 : ℝ) * u ≤ Z p₀ ω} ∪
          {ω | (1 / 2 : ℝ) * u ≤ sSup ((fun p ↦ |Z p ω - Z p₀ ω|) '' R)} := by
    filter_upwards [hY_cont, hZ_cont] with ω hω hωZ ⟨h1, h2⟩
    obtain ⟨s, hs, hYs⟩ := exists_mem_Icc_ge_sSup_of_continuousOn hab₁.le (hω.mono ha₁b₁) h1
    obtain ⟨t, ht, hYt⟩ := exists_mem_Icc_ge_sSup_of_continuousOn hab₂.le (hω.mono ha₂b₂) h2
    by_cases hz : (3 / 2 : ℝ) * u ≤ Z p₀ ω
    · exact Or.inl hz
    · refine Or.inr ?_
      have hdiff : (1 / 2 : ℝ) * u ≤ |Z (s, t) ω - Z p₀ ω| :=
        (by simp only [Z]; linarith : (1 / 2 : ℝ) * u ≤ Z (s, t) ω - Z p₀ ω).trans (le_abs_self _)
      have hbdd := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hωZ.sub (continuousOn_const (c := Z p₀ ω))).abs).bddAbove
      exact hdiff.trans (le_csSup hbdd ⟨(s, t), ⟨hs, ht⟩, rfl⟩)
  have hmeas_le := (measureReal_mono_ae_of_isProb hsub).trans (measureReal_union_le _ _)
  have hu'_le : u * Real.sqrt (2 / (1 + r_bound)) ≤ Real.sqrt 2 * u := by
    have h2 := Real.sqrt_le_sqrt (by rw [div_le_iff₀ (by linarith)]; linarith :
      2 / (1 + r_bound) ≤ 2)
    nlinarith
  have hexp_Q : Real.exp (-(9 / 8 : ℝ) * u ^ 2) ≤ gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) :=
    (exp_neg_nine_eighths_le_gaussianQ_sqrt_two hu72).trans (antitone_gaussianQ hu'_le)
  calc P.real {ω | u ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧ u ≤ sSup ((Y · ω) '' Icc a₂ b₂)}
      ≤ (1 / 2) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) +
          max 8 (Real.exp (8 / α)) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) := by linarith
    _ ≤ (1 + max 8 (Real.exp (8 / α))) * Real.exp (-(9 / 8 : ℝ) * u ^ 2) := by
          linarith [Real.exp_nonneg (-(9 / 8 : ℝ) * u ^ 2)]
    _ ≤ (1 + max 8 (Real.exp (8 / α))) * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) :=
          mul_le_mul_of_nonneg_left hexp_Q (by positivity)

private lemma cov_diff_sq_le_of_unit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {c d α C₂ : ℝ}
    (hY_gp : IsGaussianProcess Y P) (hY_unit : ∀ t ∈ Set.Icc c d, Var[Y t; P] = 1)
    (hY_ub : ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d, 1 - cov[Y s, Y t; P] ≤ C₂ * |s - t| ^ α)
    {p₁ p₂ q₁ q₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc c d) (hp₂ : p₂ ∈ Set.Icc c d)
    (hq₁ : q₁ ∈ Set.Icc c d) (hq₂ : q₂ ∈ Set.Icc c d) :
    (cov[Y p₁, Y p₂; P] - cov[Y q₁, Y q₂; P]) ^ 2 ≤
      4 * C₂ * (|p₁ - q₁| ^ α + |p₂ - q₂| ^ α) := by
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  have hm_p1 := (hY_gp.hasGaussianLaw_eval p₁).memLp_two
  have hm_p2 := (hY_gp.hasGaussianLaw_eval p₂).memLp_two
  have hm_q1 := (hY_gp.hasGaussianLaw_eval q₁).memLp_two
  have hm_q2 := (hY_gp.hasGaussianLaw_eval q₂).memLp_two
  have hcs1 := covariance_abs_le_sqrt_variance_mul (hm_p1.sub hm_q1) hm_p2
  have hcs2 := covariance_abs_le_sqrt_variance_mul hm_q1 (hm_p2.sub hm_q2)
  rw [covariance_sub_left hm_p1 hm_q1 hm_p2, hY_unit p₂ hp₂, Real.sqrt_one, mul_one] at hcs1
  rw [covariance_sub_right hm_q1 hm_p2 hm_q2, hY_unit q₁ hq₁, Real.sqrt_one, one_mul] at hcs2
  have hvar1 : Var[Y p₁ - Y q₁; P] = 2 * (1 - cov[Y p₁, Y q₁; P]) := by
    rw [variance_sub hm_p1 hm_q1, hY_unit p₁ hp₁, hY_unit q₁ hq₁]; ring
  have hvar2 : Var[Y p₂ - Y q₂; P] = 2 * (1 - cov[Y p₂, Y q₂; P]) := by
    rw [variance_sub hm_p2 hm_q2, hY_unit p₂ hp₂, hY_unit q₂ hq₂]; ring
  have hsq1 : (cov[Y p₁, Y p₂; P] - cov[Y q₁, Y p₂; P]) ^ 2 ≤ 2 * (1 - cov[Y p₁, Y q₁; P]) := by
    have h := sq_le_sq' (by linarith [Real.sqrt_nonneg Var[Y p₁ - Y q₁; P],
      (abs_le.mp hcs1).1]) (abs_le.mp hcs1).2
    rwa [Real.sq_sqrt (variance_nonneg _ _), hvar1] at h
  have hsq2 : (cov[Y q₁, Y p₂; P] - cov[Y q₁, Y q₂; P]) ^ 2 ≤ 2 * (1 - cov[Y p₂, Y q₂; P]) := by
    have h := sq_le_sq' (by linarith [Real.sqrt_nonneg Var[Y p₂ - Y q₂; P],
      (abs_le.mp hcs2).1]) (abs_le.mp hcs2).2
    rwa [Real.sq_sqrt (variance_nonneg _ _), hvar2] at h
  have hcomb : (cov[Y p₁, Y p₂; P] - cov[Y q₁, Y q₂; P]) ^ 2 ≤
      2 * (cov[Y p₁, Y p₂; P] - cov[Y q₁, Y p₂; P]) ^ 2 +
      2 * (cov[Y q₁, Y p₂; P] - cov[Y q₁, Y q₂; P]) ^ 2 := by
    rw [show cov[Y p₁, Y p₂; P] - cov[Y q₁, Y q₂; P] =
      (cov[Y p₁, Y p₂; P] - cov[Y q₁, Y p₂; P]) +
        (cov[Y q₁, Y p₂; P] - cov[Y q₁, Y q₂; P]) by ring]
    nlinarith [sq_nonneg ((cov[Y p₁, Y p₂; P] - cov[Y q₁, Y p₂; P]) -
      (cov[Y q₁, Y p₂; P] - cov[Y q₁, Y q₂; P]))]
  linarith [hY_ub p₁ hp₁ q₁ hq₁, hY_ub p₂ hp₂ q₂ hq₂]

/-- Non-stationary sub-rectangle Gaussian joint exceedance bound on short intervals for arbitrary
upper increment constant `C₂ > 0`. -/
theorem nonstationary_gaussian_pair_box_bound {α C₂ : ℝ} (hα0 : 0 < α) (hC₂ : 0 < C₂) :
    ∃ h > 0, ∃ K > 0, ∃ u₀ ≥ (1 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {c d : ℝ},
        IsGaussianProcess Y P →
        (∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ∂P = 0) →
        (∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d)) →
        (∀ t ∈ Set.Icc c d, Var[Y t; P] = 1) →
        (∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d, 1 - cov[Y s, Y t; P] ≤ C₂ * |s - t| ^ α) →
        ∀ (a₁ b₁ a₂ b₂ r_bound u : ℝ),
          a₁ ∈ Set.Icc c d → b₁ ∈ Set.Icc c d → a₂ ∈ Set.Icc c d → b₂ ∈ Set.Icc c d →
          a₁ < b₁ → a₂ < b₂ → 0 ≤ r_bound → r_bound < 1 → u₀ ≤ u →
          b₁ - a₁ ≤ h * u ^ (-(2 / α)) → b₂ - a₂ ≤ h * u ^ (-(2 / α)) →
          (∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, cov[Y s, Y t; P] ≤ r_bound) →
          P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc a₁ b₁) ∧
                      u ≤ sSup ((Y · ω) '' Set.Icc a₂ b₂)} ≤
            K * gaussianQ (u * Real.sqrt (2 / (1 + r_bound))) := by
  set h : ℝ := min (1 / 2) ((1 / (4000 * C₂)) ^ (1 / α))
  have hh_pos : 0 < h := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hh_pow : h ^ α ≤ 1 / (4000 * C₂) :=
    (Real.rpow_le_rpow hh_pos.le (min_le_right _ _) hα0.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one])
  set K : ℝ := max (gaussianRectSupConst α 1) (1 + max 8 (Real.exp (8 / α)))
  set u₀ : ℝ := max 72 (1 / Real.sqrt (dyadicChainingRate α))
  refine ⟨h, hh_pos, K, lt_of_lt_of_le (gaussianRectSupConst_pos hα0 zero_le_one) (le_max_left _ _),
    u₀, (by norm_num : (1 : ℝ) ≤ 72).trans (le_max_left _ _), ?_⟩
  intro Ω _ P Y c d hY_gp hY_mean hY_cont hY_unit hY_ub
    a₁ b₁ a₂ b₂ r_bound u ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ hr0 _hr1 hu hb₁' hb₂' hcov_le
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  have ha₁b₁ : Set.Icc a₁ b₁ ⊆ Set.Icc c d := Icc_subset_Icc ha₁.1 hb₁.2
  have ha₂b₂ : Set.Icc a₂ b₂ ⊆ Set.Icc c d := Icc_subset_Icc ha₂.1 hb₂.2
  have hu72 : 72 ≤ u := (le_max_left _ _).trans hu
  have hu_pos : 0 < u := by linarith
  have hu_rpow_pow : (u ^ (-(2 / α))) ^ α = (u ^ 2)⁻¹ := by
    rw [← Real.rpow_mul hu_pos.le, show -(2 / α) * α = (-2 : ℝ) by field_simp [hα0.ne'],
      Real.rpow_neg hu_pos.le, Real.rpow_two]
  set R : Set (ℝ × ℝ) := Icc a₁ b₁ ×ˢ Icc a₂ b₂
  have hZ_gp := isGaussianProcess_add_pair hY_gp
  have hZ_mean : ∀ p ∈ R, ∫ ω, (Y p.1 ω + Y p.2 ω) ∂P = 0 := fun p hp ↦ by
    rw [integral_add (hY_gp.hasGaussianLaw_eval p.1).integrable
      (hY_gp.hasGaussianLaw_eval p.2).integrable,
      hY_mean p.1 (ha₁b₁ hp.1), hY_mean p.2 (ha₂b₂ hp.2), add_zero]
  have hY_sq1 : ∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ^ 2 ∂P = 1 := fun t ht ↦ by
    rw [← centered_variance_eq_integral_sq (hY_gp.hasGaussianLaw_eval t).memLp_two (hY_mean t ht),
      hY_unit t ht]
  have hY_mul_cov : ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
      ∫ ω, Y s ω * Y t ω ∂P = cov[Y s, Y t; P] := fun s hs t ht ↦ by
    rw [covariance_eq_sub (hY_gp.hasGaussianLaw_eval s).memLp_two
      (hY_gp.hasGaussianLaw_eval t).memLp_two, hY_mean s hs, hY_mean t ht, mul_zero, sub_zero]; rfl
  have hY_sub_sq : ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
      ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P = 2 * (1 - cov[Y s, Y t; P]) := fun s hs t ht ↦ by
    have hms := (hY_gp.hasGaussianLaw_eval s).memLp_two
    have hmt := (hY_gp.hasGaussianLaw_eval t).memLp_two
    have hi1 := hms.integrable_sq
    have hi2 : Integrable (fun ω ↦ 2 * (Y s ω * Y t ω)) P := (hms.integrable_mul hmt).const_mul 2
    rw [show (fun ω ↦ (Y s ω - Y t ω) ^ 2) =
        fun ω ↦ (Y s ω ^ 2 - 2 * (Y s ω * Y t ω)) + Y t ω ^ 2 by ext _; ring,
      integral_add (f := fun ω ↦ Y s ω ^ 2 - 2 * (Y s ω * Y t ω)) (hi1.sub hi2) hmt.integrable_sq,
      integral_sub (f := fun ω ↦ Y s ω ^ 2) (g := fun ω ↦ 2 * (Y s ω * Y t ω)) hi1 hi2,
      integral_const_mul, hY_sq1 s hs, hY_sq1 t ht, hY_mul_cov s hs t ht]; ring
  have hZ_sq : ∀ p ∈ R, ∫ ω, (Y p.1 ω + Y p.2 ω) ^ 2 ∂P = 2 + 2 * cov[Y p.1, Y p.2; P] :=
    fun p hp ↦ by
      have hm1 := (hY_gp.hasGaussianLaw_eval p.1).memLp_two
      have hm2 := (hY_gp.hasGaussianLaw_eval p.2).memLp_two
      have hi1 := hm1.integrable_sq
      have hi2 : Integrable (fun ω ↦ 2 * (Y p.1 ω * Y p.2 ω)) P :=
        (hm1.integrable_mul hm2).const_mul 2
      rw [show (fun ω ↦ (Y p.1 ω + Y p.2 ω) ^ 2) =
          fun ω ↦ (Y p.1 ω ^ 2 + 2 * (Y p.1 ω * Y p.2 ω)) + Y p.2 ω ^ 2 by ext _; ring,
        integral_add (f := fun ω ↦ Y p.1 ω ^ 2 + 2 * (Y p.1 ω * Y p.2 ω))
          (hi1.add hi2) hm2.integrable_sq,
        integral_add (f := fun ω ↦ Y p.1 ω ^ 2) (g := fun ω ↦ 2 * (Y p.1 ω * Y p.2 ω)) hi1 hi2,
        integral_const_mul, hY_sq1 p.1 (ha₁b₁ hp.1), hY_sq1 p.2 (ha₂b₂ hp.2),
        hY_mul_cov p.1 (ha₁b₁ hp.1) p.2 (ha₂b₂ hp.2)]; ring
  have hZ_sq_le4 : ∀ p ∈ R, ∫ ω, (Y p.1 ω + Y p.2 ω) ^ 2 ∂P ≤ 4 := fun p hp ↦ by
    have hcs := covariance_abs_le_sqrt_variance_mul
      (hY_gp.hasGaussianLaw_eval p.1).memLp_two (hY_gp.hasGaussianLaw_eval p.2).memLp_two
    rw [hY_unit p.1 (ha₁b₁ hp.1), hY_unit p.2 (ha₂b₂ hp.2), Real.sqrt_one, mul_one] at hcs
    rw [hZ_sq p hp]; linarith [(le_abs_self _).trans hcs]
  have hZ_var : ∀ p ∈ R, ∀ q ∈ R,
      ∫ ω, ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2 ∂P ≤
        4 * C₂ * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := fun p hp q hq ↦ by
    have hm1 :=
      (hY_gp.hasGaussianLaw_eval p.1).memLp_two.sub (hY_gp.hasGaussianLaw_eval q.1).memLp_two
    have hm2 :=
      (hY_gp.hasGaussianLaw_eval p.2).memLp_two.sub (hY_gp.hasGaussianLaw_eval q.2).memLp_two
    have hint1 : Integrable (fun ω ↦ 2 * (Y p.1 ω - Y q.1 ω) ^ 2) P := hm1.integrable_sq.const_mul 2
    have hint2 : Integrable (fun ω ↦ 2 * (Y p.2 ω - Y q.2 ω) ^ 2) P := hm2.integrable_sq.const_mul 2
    calc ∫ ω, ((Y p.1 ω + Y p.2 ω) - (Y q.1 ω + Y q.2 ω)) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Y p.1 ω - Y q.1 ω) ^ 2 + 2 * (Y p.2 ω - Y q.2 ω) ^ 2) ∂P :=
          integral_mono ((hZ_gp.hasGaussianLaw_eval p).memLp_two.sub
            (hZ_gp.hasGaussianLaw_eval q).memLp_two).integrable_sq (hint1.add hint2)
            fun ω ↦ by nlinarith [sq_nonneg ((Y p.1 ω - Y q.1 ω) - (Y p.2 ω - Y q.2 ω))]
      _ = 4 * (1 - cov[Y p.1, Y q.1; P]) + 4 * (1 - cov[Y p.2, Y q.2; P]) := by
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
            hY_sub_sq p.1 (ha₁b₁ hp.1) q.1 (ha₁b₁ hq.1),
            hY_sub_sq p.2 (ha₂b₂ hp.2) q.2 (ha₂b₂ hq.2)]; ring
      _ ≤ 4 * C₂ * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := by
          linarith [hY_ub p.1 (ha₁b₁ hp.1) q.1 (ha₁b₁ hq.1),
            hY_ub p.2 (ha₂b₂ hp.2) q.2 (ha₂b₂ hq.2)]
  have hbox_rpow : (b₁ - a₁) ^ α + (b₂ - a₂) ^ α ≤ (1 / (2000 * C₂)) * (u ^ 2)⁻¹ := by
    have h1 : (b₁ - a₁) ^ α ≤ h ^ α * (u ^ 2)⁻¹ :=
      (Real.rpow_le_rpow (sub_nonneg.mpr hab₁.le) hb₁' hα0.le).trans_eq
        (by rw [Real.mul_rpow hh_pos.le (Real.rpow_nonneg hu_pos.le _), hu_rpow_pow])
    have h2 : (b₂ - a₂) ^ α ≤ h ^ α * (u ^ 2)⁻¹ :=
      (Real.rpow_le_rpow (sub_nonneg.mpr hab₂.le) hb₂' hα0.le).trans_eq
        (by rw [Real.mul_rpow hh_pos.le (Real.rpow_nonneg hu_pos.le _), hu_rpow_pow])
    have h2h : 2 * h ^ α ≤ 1 / (2000 * C₂) := by
      have := mul_le_mul_of_nonneg_left hh_pow (by norm_num : (0 : ℝ) ≤ 2)
      refine this.trans_eq ?_
      field_simp [hC₂.ne']; norm_num
    linarith [mul_le_mul_of_nonneg_right h2h (by positivity : 0 ≤ (u ^ 2)⁻¹)]
  have hC₂_cancel1 : 1000 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) ≤ (1 / 2 : ℝ) * (u ^ 2)⁻¹ := by
    calc 1000 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α)
        ≤ 1000 * C₂ * ((1 / (2000 * C₂)) * (u ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hbox_rpow (by positivity)
      _ = (1 / 2 : ℝ) * (u ^ 2)⁻¹ := by field_simp [hC₂.ne']; norm_num
  have hC₂_cancel2 : 4 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) ≤ (1 / 500 : ℝ) * (u ^ 2)⁻¹ := by
    calc 4 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α)
        ≤ 4 * C₂ * ((1 / (2000 * C₂)) * (u ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hbox_rpow (by positivity)
      _ = (1 / 500 : ℝ) * (u ^ 2)⁻¹ := by field_simp [hC₂.ne']; norm_num
  by_cases hcase : -1 / 2 ≤ cov[Y a₁, Y a₂; P]
  · have hcov_diff_sq : ∀ p ∈ R, ∀ q ∈ R,
        (cov[Y p.1, Y p.2; P] - cov[Y q.1, Y q.2; P]) ^ 2 ≤
          4 * C₂ * (|p.1 - q.1| ^ α + |p.2 - q.2| ^ α) := fun p hp q hq ↦
      cov_diff_sq_le_of_unit hY_gp hY_unit hY_ub
        (ha₁b₁ hp.1) (ha₂b₂ hp.2) (ha₁b₁ hq.1) (ha₂b₂ hq.2)
    have hvar_lb : ∀ p ∈ R, (1 / 2 : ℝ) ≤ 2 + 2 * cov[Y p.1, Y p.2; P] := fun p hp ↦ by
      have hsq := hcov_diff_sq p hp (a₁, a₂) ⟨left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hab₂.le⟩
      have h1 : |p.1 - a₁| ^ α ≤ (b₁ - a₁) ^ α := by
        rw [abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
        exact Real.rpow_le_rpow (sub_nonneg.mpr hp.1.1) (by linarith [hp.1.2]) hα0.le
      have h2 : |p.2 - a₂| ^ α ≤ (b₂ - a₂) ^ α := by
        rw [abs_of_nonneg (sub_nonneg.mpr hp.2.1)]
        exact Real.rpow_le_rpow (sub_nonneg.mpr hp.2.1) (by linarith [hp.2.2]) hα0.le
      have hu2_inv : (u ^ 2)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; nlinarith
      have hsmall : (cov[Y p.1, Y p.2; P] - cov[Y a₁, Y a₂; P]) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        calc (cov[Y p.1, Y p.2; P] - cov[Y a₁, Y a₂; P]) ^ 2
            ≤ 4 * C₂ * ((b₁ - a₁) ^ α + (b₂ - a₂) ^ α) := by
              nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0 ≤ 4 * C₂)]
          _ ≤ (1 / 500 : ℝ) * (u ^ 2)⁻¹ := hC₂_cancel2
          _ ≤ (1 / 500 : ℝ) * 1 := by linarith
          _ ≤ (1 / 4 : ℝ) ^ 2 := by norm_num
      have habs : |cov[Y p.1, Y p.2; P] - cov[Y a₁, Y a₂; P]| ≤ 1 / 4 := by
        nlinarith [sq_abs (cov[Y p.1, Y p.2; P] - cov[Y a₁, Y a₂; P]),
          abs_nonneg (cov[Y p.1, Y p.2; P] - cov[Y a₁, Y a₂; P])]
      linarith [(abs_le.mp habs).1]
    exact (nonstationary_pair_box_case_nondeg hY_gp hY_cont ha₁b₁ ha₂b₂ hα0 hC₂ hab₁ hab₂ hr0
      (by linarith) hZ_mean hZ_sq hZ_sq_le4 hZ_var hcov_diff_sq hvar_lb hC₂_cancel1
      hcov_le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (gaussianQ_nonneg _))
  · push Not at hcase
    have hp₀ : (a₁, a₂) ∈ R := ⟨left_mem_Icc.mpr hab₁.le, left_mem_Icc.mpr hab₂.le⟩
    exact (nonstationary_pair_box_case_deg hY_gp hY_cont ha₁b₁ ha₂b₂ hα0 hC₂ hab₁ hab₂ hr0 hu72
      ((le_max_right _ _).trans hu) hZ_mean (by rw [hZ_sq (a₁, a₂) hp₀]; linarith) hZ_var
      hC₂_cancel2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (gaussianQ_nonneg _))

private lemma grid_partition_props {c d a b L v α h : ℝ} {N : ℕ}
    (ha : a ∈ Icc c d) (hb : b ∈ Icc c d) (hab : a < b) (hv_pos : 0 < v)
    (hlen : b - a ≤ L * v ^ (-(2 / α))) (hL_le : L ≤ h * (N : ℝ)) (hN : 0 < N) :
    ((b - a) / (N : ℝ) ≤ h * v ^ (-(2 / α))) ∧
    (∀ i : Fin N, a + (i : ℝ) * ((b - a) / N) ∈ Icc c d ∧
      a + ((i : ℝ) + 1) * ((b - a) / N) ∈ Icc c d) ∧
    (∀ i : Fin N, a + (i : ℝ) * ((b - a) / N) < a + ((i : ℝ) + 1) * ((b - a) / N)) ∧
    (∀ i : Fin N, Icc (a + (i : ℝ) * ((b - a) / N)) (a + ((i : ℝ) + 1) * ((b - a) / N)) ⊆
      Icc a b) ∧
    (Icc a b ⊆ ⋃ i : Fin N,
      Icc (a + (i : ℝ) * ((b - a) / N)) (a + ((i : ℝ) + 1) * ((b - a) / N))) := by
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hL_pos : 0 < b - a := sub_pos.mpr hab
  have hstep : (b - a) / (N : ℝ) ≤ h * v ^ (-(2 / α)) := by
    calc (b - a) / (N : ℝ) ≤ (L * v ^ (-(2 / α))) / (N : ℝ) :=
          div_le_div_of_nonneg_right hlen hN_real_pos.le
      _ = (L / (N : ℝ)) * v ^ (-(2 / α)) := by ring
      _ ≤ h * v ^ (-(2 / α)) :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ hN_real_pos).mpr hL_le)
            (Real.rpow_nonneg hv_pos.le _)
  have hhi_le : ∀ i : Fin N, a + ((i : ℝ) + 1) * ((b - a) / N) ≤ b := fun i ↦ by
    have hi_le : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    linarith [(mul_le_mul_of_nonneg_right hi_le (by positivity)).trans_eq
      (mul_div_cancel₀ (b - a) hN_real_pos.ne')]
  refine ⟨hstep, fun i ↦ ?_, fun i ↦ ?_, fun i _ ⟨hx1, hx2⟩ ↦ ?_, ?_⟩
  · have hlo : a ≤ a + (i : ℝ) * ((b - a) / N) := by
      linarith [show (0 : ℝ) ≤ (i : ℝ) * ((b - a) / N) by positivity]
    have hmid : a + (i : ℝ) * ((b - a) / N) ≤ a + ((i : ℝ) + 1) * ((b - a) / N) := by
      linarith [show (0 : ℝ) ≤ (b - a) / N by positivity]
    exact ⟨⟨ha.1.trans hlo, hmid.trans ((hhi_le i).trans hb.2)⟩,
      ⟨ha.1.trans (hlo.trans hmid), (hhi_le i).trans hb.2⟩⟩
  · linarith [div_pos hL_pos hN_real_pos]
  · exact ⟨by linarith [show (0 : ℝ) ≤ (i : ℝ) * ((b - a) / N) by positivity], hx2.trans (hhi_le i)⟩
  · simpa [add_sub_cancel] using Icc_subset_iUnion_grid a hL_pos hN

/-- Canonical single-threshold non-stationary separated-interval Gaussian pair exceedance bound
under two-sided increment control `c₁ |s - t| ^ α ≤ 1 - cov[Y s, Y t; P] ≤ c₂ |s - t| ^ α`. -/
theorem nonstationary_gaussian_pair_separated_bound {α c₁ c₂ : ℝ} (hα0 : 0 < α)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C > 0, ∃ u₀ ≥ (1 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {c d : ℝ},
        IsGaussianProcess Y P →
        (∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ∂P = 0) →
        (∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d)) →
        (∀ t ∈ Set.Icc c d, Var[Y t; P] = 1) →
        (∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
          c₁ * |s - t| ^ α ≤ 1 - cov[Y s, Y t; P]) →
        (∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
          1 - cov[Y s, Y t; P] ≤ c₂ * |s - t| ^ α) →
        ∀ (L D v a₁ b₁ a₂ b₂ : ℝ),
          0 < L → 0 < D → u₀ ≤ v →
          a₁ ∈ Set.Icc c d → b₁ ∈ Set.Icc c d → a₂ ∈ Set.Icc c d → b₂ ∈ Set.Icc c d →
          a₁ < b₁ → a₂ < b₂ →
          b₁ - a₁ ≤ L * v ^ (-(2 / α)) → b₂ - a₂ ≤ L * v ^ (-(2 / α)) →
          (∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂,
            D * v ^ (-(2 / α)) ≤ |t - s|) →
          P.real {ω | v ≤ sSup ((Y · ω) '' Set.Icc a₁ b₁) ∧
                      v ≤ sSup ((Y · ω) '' Set.Icc a₂ b₂)} ≤
            C * (L + 1) ^ 2 * Real.exp (-(c₁ / 4) * D ^ α) * gaussianQ v := by
  obtain ⟨h, hh_pos, K, hK_pos, u₀, hu₀, hbox⟩ :=
    nonstationary_gaussian_pair_box_bound hα0 hc₂
  set M : ℝ := 1 / h
  have hM_pos : 0 < M := by positivity
  set C : ℝ := 2 * K * (max 1 M) ^ 2
  refine ⟨C, mul_pos (mul_pos two_pos hK_pos)
    (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))), u₀, hu₀, ?_⟩
  intro Ω _ P Y c d hY_gp hY_mean hY_cont hY_unit hY_lb hY_ub
    L D v a₁ b₁ a₂ b₂ hL hD hv ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ hlen₁ hlen₂ hsep
  have : IsProbabilityMeasure P := hY_gp.isProbabilityMeasure
  have hv1 : 1 ≤ v := hu₀.trans hv
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv1
  have ha₁b₁ : Set.Icc a₁ b₁ ⊆ Set.Icc c d := Icc_subset_Icc ha₁.1 hb₁.2
  have ha₂b₂ : Set.Icc a₂ b₂ ⊆ Set.Icc c d := Icc_subset_Icc ha₂.1 hb₂.2
  set A : ℝ := D ^ α
  have hA_pos : 0 < A := Real.rpow_pos_of_pos hD α
  have hA_div_eq : (D * v ^ (-(2 / α))) ^ α = A / v ^ 2 := by
    rw [Real.mul_rpow hD.le (Real.rpow_nonneg hv_pos.le _),
      ← Real.rpow_mul hv_pos.le, show -(2 / α) * α = (-2 : ℝ) by field_simp [hα0.ne'],
      Real.rpow_neg hv_pos.le, Real.rpow_two, div_eq_mul_inv]
  have hA_ub : c₁ * (A / v ^ 2) ≤ 2 := by
    have hsep0 : D * v ^ (-(2 / α)) ≤ |a₁ - a₂| := by
      rw [abs_sub_comm]
      exact hsep a₁ (left_mem_Icc.mpr hab₁.le) a₂ (left_mem_Icc.mpr hab₂.le)
    have hpow0 : A / v ^ 2 ≤ |a₁ - a₂| ^ α :=
      hA_div_eq ▸ Real.rpow_le_rpow (by positivity) hsep0 hα0.le
    have hlb0 := hY_lb a₁ ha₁ a₂ ha₂
    have hcs0 := covariance_abs_le_sqrt_variance_mul
      (hY_gp.hasGaussianLaw_eval a₁).memLp_two (hY_gp.hasGaussianLaw_eval a₂).memLp_two
    rw [hY_unit a₁ ha₁, hY_unit a₂ ha₂, Real.sqrt_one, mul_one] at hcs0
    linarith [mul_le_mul_of_nonneg_left hpow0 hc₁.le, (abs_le.mp hcs0).1]
  have hcA_le : (c₁ / 4) * A ≤ v ^ 2 / 2 := by
    have h1 : c₁ * A ≤ 2 * v ^ 2 := by
      rwa [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hv_pos)] at hA_ub
    linarith
  set r_bound : ℝ := max 0 (1 - c₁ * (A / v ^ 2))
  have hr0 : 0 ≤ r_bound := le_max_left _ _
  have hr1 : r_bound < 1 := max_lt zero_lt_one
    (by linarith [mul_pos hc₁ (div_pos hA_pos (sq_pos_of_pos hv_pos))])
  have hcov_le : ∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, cov[Y s, Y t; P] ≤ r_bound := by
    intro s hs t ht
    have hsep1 : D * v ^ (-(2 / α)) ≤ |s - t| := by
      rw [abs_sub_comm]; exact hsep s hs t ht
    have hpow_le : A / v ^ 2 ≤ |s - t| ^ α :=
      hA_div_eq ▸ Real.rpow_le_rpow (by positivity) hsep1 hα0.le
    have hlb := hY_lb s (ha₁b₁ hs) t (ha₂b₂ ht)
    have hcmul := mul_le_mul_of_nonneg_left hpow_le hc₁.le
    exact (by linarith : cov[Y s, Y t; P] ≤ 1 - c₁ * (A / v ^ 2)).trans (le_max_right _ _)
  set N : ℕ := Nat.ceil (M * L)
  have hN_pos : 0 < N := Nat.ceil_pos.mpr (mul_pos hM_pos hL)
  have hN_le : (N : ℝ) ≤ max 1 M * (L + 1) := by
    have hceil : (N : ℝ) < M * L + 1 := Nat.ceil_lt_add_one (mul_nonneg hM_pos.le hL.le)
    have h1 : M * L ≤ max 1 M * L := mul_le_mul_of_nonneg_right (le_max_right _ _) hL.le
    have h2 : (1 : ℝ) ≤ max 1 M * 1 := by simp
    linarith
  have hL_le : L ≤ h * (N : ℝ) := by
    have hML_le := mul_le_mul_of_nonneg_left (Nat.le_ceil (M * L)) hh_pos.le
    rwa [show h * (M * L) = L by simp only [M]; field_simp [hh_pos.ne']] at hML_le
  obtain ⟨hstep1, hI_mem, hI_lt, hI_sub, hcover_I⟩ :=
    grid_partition_props ha₁ hb₁ hab₁ hv_pos hlen₁ hL_le hN_pos
  obtain ⟨hstep2, hJ_mem, hJ_lt, hJ_sub, hcover_J⟩ :=
    grid_partition_props ha₂ hb₂ hab₂ hv_pos hlen₂ hL_le hN_pos
  set L₁ : ℝ := b₁ - a₁
  set L₂ : ℝ := b₂ - a₂
  set I : Fin N → Set ℝ := fun i ↦ Icc (a₁ + (i : ℝ) * (L₁ / N)) (a₁ + ((i : ℝ) + 1) * (L₁ / N))
  set J : Fin N → Set ℝ := fun j ↦ Icc (a₂ + (j : ℝ) * (L₂ / N)) (a₂ + ((j : ℝ) + 1) * (L₂ / N))
  set E : Fin N × Fin N → Set Ω := fun p ↦
    {ω | v ≤ sSup ((Y · ω) '' I p.1) ∧ v ≤ sSup ((Y · ω) '' J p.2)}
  have hsub :
      ∀ᵐ ω ∂P, ω ∈ {ω | v ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧
          v ≤ sSup ((Y · ω) '' Icc a₂ b₂)} →
        ω ∈ ⋃ p : Fin N × Fin N, E p := by
    filter_upwards [hY_cont] with ω hω ⟨h1, h2⟩
    obtain ⟨s, hs, hYs⟩ := exists_mem_Icc_ge_sSup_of_continuousOn hab₁.le (hω.mono ha₁b₁) h1
    obtain ⟨t, ht, hYt⟩ := exists_mem_Icc_ge_sSup_of_continuousOn hab₂.le (hω.mono ha₂b₂) h2
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover_I hs)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover_J ht)
    refine mem_iUnion.mpr ⟨(i, j), ?_, ?_⟩
    · exact hYs.trans (le_csSup (isCompact_Icc.image_of_continuousOn
        ((hω.mono ha₁b₁).mono (hI_sub i))).bddAbove ⟨s, hi, rfl⟩)
    · exact hYt.trans (le_csSup (isCompact_Icc.image_of_continuousOn
        ((hω.mono ha₂b₂).mono (hJ_sub j))).bddAbove ⟨t, hj, rfl⟩)
  set w : ℝ := v * Real.sqrt (2 / (1 + r_bound))
  have hvw : v ≤ w := by
    have h2 := Real.one_le_sqrt.mpr
      (by rw [le_div_iff₀ (by linarith)]; linarith : (1 : ℝ) ≤ 2 / (1 + r_bound))
    nlinarith
  have hw_sq : w ^ 2 = v ^ 2 * (2 / (1 + r_bound)) := by
    simp only [w, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 / (1 + r_bound))]
  have hexp_gap : (c₁ / 4) * A ≤ (w ^ 2 - v ^ 2) / 2 := by
    have hgap_eq : (w ^ 2 - v ^ 2) / 2 = v ^ 2 * (1 - r_bound) / (2 * (1 + r_bound)) := by
      rw [hw_sq]; field_simp [show (1 + r_bound) ≠ 0 by linarith]; ring
    rw [hgap_eq]
    by_cases hpos_r : 0 ≤ 1 - c₁ * (A / v ^ 2)
    · have hnum : v ^ 2 * (1 - r_bound) = c₁ * A := by
        dsimp only [r_bound]; rw [max_eq_right hpos_r]; field_simp [hv_pos.ne']; ring
      rw [hnum]
      exact (by ring : (c₁ / 4) * A = (c₁ * A) / 4).trans_le
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [hr1]))
    · push Not at hpos_r
      have hr0_eq : r_bound = 0 := by dsimp only [r_bound]; exact max_eq_left hpos_r.le
      rw [hr0_eq]; ring_nf; linarith
  have hQ_le : gaussianQ w ≤ 2 * Real.exp (-(c₁ / 4) * A) * gaussianQ v :=
    (gaussianQ_le_two_mul_exp_mul_gaussianQ_aux hv1 hvw).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
        (gaussianQ_nonneg v))
  have hterm : ∀ p : Fin N × Fin N, P.real (E p) ≤ K * gaussianQ w := fun ⟨i, j⟩ ↦
    hbox hY_gp hY_mean hY_cont hY_unit hY_ub
      (a₁ + (i : ℝ) * (L₁ / N)) (a₁ + ((i : ℝ) + 1) * (L₁ / N))
      (a₂ + (j : ℝ) * (L₂ / N)) (a₂ + ((j : ℝ) + 1) * (L₂ / N)) r_bound v
      (hI_mem i).1 (hI_mem i).2 (hJ_mem j).1 (hJ_mem j).2
      (hI_lt i) (hJ_lt j) hr0 hr1 hv
      (by linarith) (by linarith) (fun s hs t ht ↦ hcov_le s (hI_sub i hs) t (hJ_sub j ht))
  calc P.real {ω | v ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧ v ≤ sSup ((Y · ω) '' Icc a₂ b₂)}
      ≤ ∑ p : Fin N × Fin N, P.real (E p) :=
          (measureReal_mono_ae_of_isProb hsub).trans (measureReal_iUnion_fintype_le E)
    _ ≤ ∑ _p : Fin N × Fin N, K * gaussianQ w := Finset.sum_le_sum fun p _ ↦ hterm p
    _ = ((N : ℝ) ^ 2) * (K * gaussianQ w) := by simp [sq]
    _ ≤ ((max 1 M * (L + 1)) ^ 2) * (K * (2 * Real.exp (-(c₁ / 4) * A) * gaussianQ v)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hN_le 2)
            (mul_le_mul_of_nonneg_left hQ_le hK_pos.le)
            (mul_nonneg hK_pos.le (gaussianQ_nonneg w)) (by positivity)
    _ = C * (L + 1) ^ 2 * Real.exp (-(c₁ / 4) * D ^ α) * gaussianQ v := by
          simp only [C, A]; ring

/-- Non-stationary separated-block pair exceedance bound at threshold `v ∈ [u, 2 u]` for blocks of
length at most `S u ^ (-(2 / α))` separated by at least `((k : ℝ) - 1) * S * u ^ (-(2 / α))`
(`2 ≤ k`). -/
theorem nonstationary_gaussian_pair_separated_block_bound {α c₁ c₂ : ℝ} (hα0 : 0 < α)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C > 0, ∃ u₀ ≥ (1 : ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {c d : ℝ},
        IsGaussianProcess Y P →
        (∀ t ∈ Set.Icc c d, ∫ ω, Y t ω ∂P = 0) →
        (∀ᵐ ω ∂P, ContinuousOn (Y · ω) (Set.Icc c d)) →
        (∀ t ∈ Set.Icc c d, Var[Y t; P] = 1) →
        (∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
          c₁ * |s - t| ^ α ≤ 1 - cov[Y s, Y t; P]) →
        (∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d,
          1 - cov[Y s, Y t; P] ≤ c₂ * |s - t| ^ α) →
        ∀ (S u v a₁ b₁ a₂ b₂ : ℝ) (k : ℕ),
          0 < S → u₀ ≤ u → u ≤ v → v ≤ 2 * u → 2 ≤ k →
          a₁ ∈ Set.Icc c d → b₁ ∈ Set.Icc c d → a₂ ∈ Set.Icc c d → b₂ ∈ Set.Icc c d →
          a₁ < b₁ → a₂ < b₂ →
          b₁ - a₁ ≤ S * u ^ (-(2 / α)) → b₂ - a₂ ≤ S * u ^ (-(2 / α)) →
          (∀ s ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂,
            ((k : ℝ) - 1) * S * u ^ (-(2 / α)) ≤ |t - s|) →
          P.real {ω | v ≤ sSup ((Y · ω) '' Set.Icc a₁ b₁) ∧
                      v ≤ sSup ((Y · ω) '' Set.Icc a₂ b₂)} ≤
            C * (S + 1) ^ 2 * Real.exp (-(c₁ / 4) * (((k : ℝ) - 1) * S) ^ α) * gaussianQ v := by
  obtain ⟨C', hC', u₀, hu₀, hsep⟩ := nonstationary_gaussian_pair_separated_bound hα0 hc₁ hc₂
  set s2 : ℝ := (2 : ℝ) ^ (2 / α)
  have hs2_ge1 : 1 ≤ s2 := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨C' * s2 ^ 2, by positivity, u₀, hu₀, ?_⟩
  intro Ω _ P Y c d hY_gp hY_mean hY_cont hY_unit hY_lb hY_ub
    S u v a₁ b₁ a₂ b₂ k hS hu huv hvu hk ha₁ hb₁ ha₂ hb₂ hab₁ hab₂ hlen₁ hlen₂ hdist
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hu_v_pow : u ^ (-(2 / α)) ≤ s2 * v ^ (-(2 / α)) := by
    have h1 : u ^ (-(2 / α)) ≤ (v / 2) ^ (-(2 / α)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [div_pos two_pos hα0])
    have h2 : (v / 2) ^ (-(2 / α)) = s2 * v ^ (-(2 / α)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hv_pos.le (by positivity), Real.inv_rpow two_pos.le,
        Real.rpow_neg two_pos.le, inv_inv, mul_comm]
    exact h1.trans_eq h2
  have hv_u_pow : v ^ (-(2 / α)) ≤ u ^ (-(2 / α)) :=
    Real.rpow_le_rpow_of_nonpos hu_pos huv (by linarith [div_pos two_pos hα0])
  have hbd := hsep hY_gp hY_mean hY_cont hY_unit hY_lb hY_ub
    (s2 * S) (((k : ℝ) - 1) * S) v a₁ b₁ a₂ b₂ (mul_pos (by positivity) hS)
    (mul_pos hk1_pos hS) (hu.trans huv) ha₁ hb₁ ha₂ hb₂ hab₁ hab₂
    (hlen₁.trans (by nlinarith)) (hlen₂.trans (by nlinarith))
    (fun s hs t ht ↦ (mul_le_mul_of_nonneg_left hv_u_pow (by positivity)).trans (hdist s hs t ht))
  have hL_le : (s2 * S + 1) ^ 2 ≤ s2 ^ 2 * (S + 1) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  calc P.real {ω | v ≤ sSup ((Y · ω) '' Icc a₁ b₁) ∧ v ≤ sSup ((Y · ω) '' Icc a₂ b₂)}
      ≤ C' * (s2 * S + 1) ^ 2 * Real.exp (-(c₁ / 4) * (((k : ℝ) - 1) * S) ^ α) * gaussianQ v :=
          hbd
    _ ≤ C' * (s2 ^ 2 * (S + 1) ^ 2) *
          Real.exp (-(c₁ / 4) * (((k : ℝ) - 1) * S) ^ α) * gaussianQ v := by
        gcongr
        exact gaussianQ_nonneg v
    _ = C' * s2 ^ 2 * (S + 1) ^ 2 *
          Real.exp (-(c₁ / 4) * (((k : ℝ) - 1) * S) ^ α) * gaussianQ v := by ring

end NonstationaryPairBounds

end PaperLib.ProbabilityTheory
