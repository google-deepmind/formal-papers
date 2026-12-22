module

public import PaperLib.Probability.Concentration.KmtEmpiricalBridge
public import PaperLib.Probability.ExtremeValue.JaeschkeSupremum
public import PaperLib.Probability.ExtremeValue.PickandsSubexp

import PaperLib.Probability.ExtremeValue.OrnsteinUhlenbeckGumbel
import PaperLib.Probability.ExtremeValue.UniformEmpiricalBoundary

/-!
# Komlós--Major--Tusnády Bridge Reduction for Jaeschke's Theorem

Combines the Komlós--Major--Tusnády (KMT) empirical-bridge strong coupling, the pointwise
Lamperti--projective isomorphism between the standardized Brownian bridge and the stationary
Ornstein--Uhlenbeck process, the two-sided Ornstein--Uhlenbeck Gumbel limit, and boundary
negligibility of the standardized uniform empirical process to prove pointwise convergence of the
canonical product-space cumulative distribution functions of the normalized Jaeschke statistic to
`exp (-2 * exp (-x))`, under standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.uniformUnitMeasure_eq_uniformMeasure`: identification of
  `ProbabilityTheory.uniformUnitMeasure` (Lebesgue measure restricted to `[0, 1]`) with
  `TauCeti.Probability.uniformMeasure 0 1`.
* `isCenteredStationaryGaussianProcess_ornsteinUhlenbeckProcess_of_isBrownianReal`:
  the Lamperti transform `ornsteinUhlenbeckProcess W` of a standard real Brownian motion `W` is a
  centered stationary Gaussian process with covariance `t ↦ exp (-|t|)`.
* `PaperLib.ProbabilityTheory.ornsteinUhlenbeckProcess_projectiveBrownian_eq_stdBridge`:
  pointwise identity `ornsteinUhlenbeckProcess (projectiveBrownian 1 W) s ω =
  brownianBridge 1 W ⟨t, _⟩ ω / √(t * (1 - t))` for `t = exp (2 * s) / (1 + exp (2 * s))`.
* `PaperLib.ProbabilityTheory.tendsto_pickandsPiterbargRHS_jaeschke`: divergence of the normalized
  Jaeschke threshold `u_n(x)` and convergence of the Pickands--Piterbarg intensity
  `pickandsPiterbargRHS 1 1 1 (T_n) (u_n(x))` to `exp (-x)`.
* `PaperLib.ProbabilityTheory.tendsto_cdf_jaeschke_canonical`: pointwise convergence of the
  canonical product-space CDF of `jaeschkeScale n * stdUniformEmpiricalSup n - jaeschkeShift n`
  to `exp (-2 * exp (-x))`.

## References

* D. Jaeschke, *The asymptotic distribution of the supremum of the standardized empirical
  distribution function on subintervals*, Ann. Statist. **7** (1979), no. 1, 108--115.
* J. Komlós, P. Major, and G. Tusnády, *An approximation of partial sums of independent RV's,
  and the sample DF. I*, Z. Wahrsch. Verw. Gebiete **32** (1975), 111--131.
* G. R. Shorack and J. A. Wellner, *Empirical Processes with Applications to Statistics*,
  Wiley, New York, 1986, Chapter 16.
* Dietmar Ferger, *On the supremum and its location of the standardized uniform empirical
  process*, arXiv:2512.17674 (2025) (source licensed under CC BY 4.0).
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace PaperLib.ProbabilityTheory
public section

/-! ### Measure identification and Ornstein--Uhlenbeck realization -/

/-- Lebesgue measure restricted to `[0, 1]` coincides with `uniformMeasure 0 1`. -/
theorem uniformUnitMeasure_eq_uniformMeasure :
    uniformUnitMeasure = uniformMeasure 0 1 := by
  rw [uniformUnitMeasure_def, uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- Given any standard real Brownian motion `W` on `(Ω, P)`, its Lamperti transform
`ornsteinUhlenbeckProcess W` is a centered stationary Gaussian process with covariance
`t ↦ exp (-|t|)`. -/
theorem isCenteredStationaryGaussianProcess_ornsteinUhlenbeckProcess_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    IsCenteredStationaryGaussianProcess (ornsteinUhlenbeckProcess W) P
      (fun t ↦ Real.exp (-|t|)) where
  isGaussianProcess := by
    have h := (hW.isGaussianProcess.comp_right (fun t : ℝ ↦ (Real.exp (2 * t)).toNNReal)).smul
      (fun t : ℝ ↦ Real.exp (-t))
    simpa [Function.comp_def, ornsteinUhlenbeckProcess_def] using h
  integral_eval t := by
    rw [ornsteinUhlenbeckProcess_def, integral_const_mul, hW.integral_eval, mul_zero]
  covariance_eval s t := by
    rw [ornsteinUhlenbeckProcess_def, covariance_const_mul_left, covariance_const_mul_right,
      hW.covariance_eval]
    have hmin : ((min (Real.exp (2 * s)).toNNReal (Real.exp (2 * t)).toNNReal : ℝ≥0) : ℝ) =
        min (Real.exp (2 * s)) (Real.exp (2 * t)) := by
      rw [NNReal.coe_min, Real.coe_toNNReal _ (Real.exp_pos _).le,
        Real.coe_toNNReal _ (Real.exp_pos _).le]
    rw [hmin]
    rcases le_total s t with hst | hts
    · rw [min_eq_left (Real.exp_le_exp.mpr (by linarith)), abs_of_nonpos (sub_nonpos.mpr hst),
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    · rw [min_eq_right (Real.exp_le_exp.mpr (by linarith)), abs_of_nonneg (sub_nonneg.mpr hts),
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
  ae_continuous := hW.cont.mono fun ω hω ↦ by
    simp only [ornsteinUhlenbeckProcess_apply]
    exact (Real.continuous_exp.comp continuous_neg).mul
      (hω.comp (continuous_real_toNNReal.comp
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))))

/-- Pointwise Lamperti--projective identity: applying the Ornstein--Uhlenbeck transform to the
projective Brownian motion `projectiveBrownian 1 W` yields the standardized unit-horizon Brownian
bridge evaluated at the logistic time `t = exp (2 * s) / (1 + exp (2 * s))`. -/
theorem ornsteinUhlenbeckProcess_projectiveBrownian_eq_stdBridge {Ω : Type*}
    (W : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω) :
    let t : ℝ := Real.exp (2 * s) / (1 + Real.exp (2 * s))
    ornsteinUhlenbeckProcess (projectiveBrownian 1 W) s ω =
      brownianBridge 1 W ⟨t, by positivity⟩ ω / Real.sqrt (t * (1 - t)) := by
  intro t
  rw [ornsteinUhlenbeckProcess_apply, projectiveBrownian_of_pos zero_lt_one]
  set e : ℝ := Real.exp (2 * s)
  have he : 0 < e := Real.exp_pos (2 * s)
  have h1e : 0 < 1 + e := by positivity
  have hnn : ((e.toNNReal : ℝ≥0) : ℝ) = e := Real.coe_toNNReal e he.le
  have harg : (⟨((1 : ℝ≥0) : ℝ) * ((e.toNNReal : ℝ≥0) : ℝ) /
      (((1 : ℝ≥0) : ℝ) + ((e.toNNReal : ℝ≥0) : ℝ)), by positivity⟩ : ℝ≥0) =
      ⟨t, by positivity⟩ := by
    ext
    simp [t, e, hnn]
  rw [harg]
  have hsqrt : Real.sqrt (t * (1 - t)) = Real.exp s / (1 + e) := by
    have hsq : Real.exp s ^ 2 = e := by
      dsimp only [e]
      rw [sq, ← Real.exp_add, two_mul]
    have hprod : t * (1 - t) = (Real.exp s / (1 + e)) ^ 2 := by
      have ht_eq : t = e / (1 + e) := rfl
      rw [ht_eq, div_pow, hsq]
      field_simp [h1e.ne']
      ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  simp only [NNReal.coe_one, div_one, hnn]
  have hexp : Real.exp (-s) * Real.exp s = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp [h1e.ne', (Real.exp_pos s).ne']
  rw [mul_right_comm, hexp, one_mul]

/-! ### Pickands--Piterbarg rate asymptotics for Jaeschke scaling -/

private lemma exp_half_log {y : ℝ} (hy : 0 < y) :
    Real.exp ((1 / 2 : ℝ) * Real.log y) = Real.sqrt y := by
  rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add]
  congr 1
  have h : (1 / 2 : ℝ) * Real.log y + (1 / 2 : ℝ) * Real.log y = Real.log y := by ring
  rw [h, Real.exp_log hy]

private lemma exp_neg_half_log {y : ℝ} (hy : 0 < y) :
    Real.exp (-(1 / 2 : ℝ) * Real.log y) = (Real.sqrt y)⁻¹ := by
  rw [show -(1 / 2 : ℝ) * Real.log y = -((1 / 2 : ℝ) * Real.log y) by ring,
    Real.exp_neg, exp_half_log hy]

private lemma tendsto_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_nat_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat_atTop

private lemma tendsto_delta_zero :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, one_mul, add_zero] using
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp tendsto_natCast_atTop_atTop

private lemma tendsto_jaeschke_u_div_scale (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ((jaeschkeShift n + x) / jaeschkeScale n) / jaeschkeScale n)
      atTop (𝓝 1) := by
  have hsq : Tendsto (fun n : ℕ ↦ x / jaeschkeScale n ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_jaeschkeScale_atTop)
  have hsum := tendsto_jaeschkeShift_div_jaeschkeScale_sq.add hsq
  rw [add_zero] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [div_div, sq, add_div]

/-- Divergence of the normalized Jaeschke threshold `u_n(x) = (b_n + x) / a_n` and convergence
of the associated Pickands--Piterbarg intensity `pickandsPiterbargRHS 1 1 1 (T_n) (u_n(x))` to
`exp (-x)` along the truncation horizon `T_n = log ((1 - δ_n) / δ_n)` with
`δ_n = (log n)^4 / n`. -/
theorem tendsto_pickandsPiterbargRHS_jaeschke (x : ℝ) :
    let δ : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ)) ^ 4 / (n : ℝ)
    let T : ℕ → ℝ := fun n ↦ Real.log ((1 - δ n) / δ n)
    let u : ℕ → ℝ := fun n ↦ (jaeschkeShift n + x) / jaeschkeScale n
    Tendsto u atTop atTop ∧
      Tendsto (fun n ↦ pickandsPiterbargRHS 1 1 1 (T n) (u n)) atTop (𝓝 (Real.exp (-x))) := by
  intro δ T u
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop := tendsto_log_nat_atTop
  have hL : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    tendsto_log_log_nat_atTop
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_delta_zero
  have hu_top : Tendsto u atTop atTop := by
    have hrem : Tendsto (fun n : ℕ ↦ x / jaeschkeScale n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_jaeschkeScale_atTop
    exact (tendsto_jaeschkeShift_div_jaeschkeScale_atTop.atTop_add hrem).congr fun n ↦ by
      dsimp only [u]; rw [add_div]
  refine ⟨hu_top, ?_⟩
  let L : ℕ → ℝ := fun n ↦ Real.log (Real.log (n : ℝ))
  let r : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * Real.log (L n) - (1 / 2 : ℝ) * Real.log Real.pi + x
  have hT_div : Tendsto (fun n : ℕ ↦ T n / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (1 - δ n) / Real.log (n : ℝ)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n : ℕ ↦ 1 - δ n) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hδ
      have hnum : Tendsto (fun n : ℕ ↦ Real.log (1 - δ n)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hsub
      exact hnum.div_atTop hlog
    have h2 : Tendsto (fun n : ℕ ↦ 4 * (L n / Real.log (n : ℝ))) atTop (𝓝 0) := by
      have hlog1 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
        simpa only [pow_one, one_mul, add_zero] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa using (hlog1.comp hlog).const_mul (4 : ℝ)
    have hcomb : Tendsto (fun n : ℕ ↦
        Real.log (1 - δ n) / Real.log (n : ℝ) + 1 - 4 * (L n / Real.log (n : ℝ)))
        atTop (𝓝 1) := by
      simpa using (h1.add tendsto_const_nhds).sub h2
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (16 : ℕ), hlog.eventually (eventually_gt_atTop 1),
      hδ.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with
      n hn hlog1 hδ1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hδ_pos : 0 < δ n := div_pos (pow_pos hlog_pos 4) hn_pos
    have h1δ_pos : 0 < 1 - δ n := sub_pos.mpr hδ1.2
    have hT_eq : T n = Real.log (1 - δ n) + Real.log (n : ℝ) - 4 * L n := by
      dsimp only [T, δ, L]
      rw [Real.log_div h1δ_pos.ne' hδ_pos.ne', Real.log_div (pow_pos hlog_pos 4).ne' hn_pos.ne',
        Real.log_pow]
      push_cast
      ring
    rw [hT_eq]
    field_simp [hlog_pos.ne']
  have hr_sq : Tendsto (fun n : ℕ ↦ (r n) ^ 2 / (4 * L n)) atTop (𝓝 0) := by
    have hlog2 : Tendsto (fun y : ℝ ↦ (Real.log y) ^ 2 / y) atTop (𝓝 0) := by
      simpa only [one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have hlog1 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    set c : ℝ := -(1 / 2 : ℝ) * Real.log Real.pi + x
    have ht1 : Tendsto (fun n : ℕ ↦ (1 / 16 : ℝ) * ((Real.log (L n)) ^ 2 / L n)) atTop (𝓝 0) := by
      simpa using (hlog2.comp hL).const_mul (1 / 16 : ℝ)
    have ht2 : Tendsto (fun n : ℕ ↦ (c / 4 : ℝ) * (Real.log (L n) / L n)) atTop (𝓝 0) := by
      simpa using (hlog1.comp hL).const_mul (c / 4 : ℝ)
    have ht3 : Tendsto (fun n : ℕ ↦ (c ^ 2 / 4 : ℝ) / L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL
    have hsum := (ht1.add ht2).add ht3
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hLn
    have hreq : r n = (1 / 2 : ℝ) * Real.log (L n) + c := by dsimp only [r, c]; ring
    rw [hreq]
    field_simp [hLn.ne']
    ring
  have hexp_rem : Tendsto (fun n : ℕ ↦ Real.exp (-((r n) ^ 2 / (4 * L n)))) atTop (𝓝 1) := by
    simpa [Function.comp_def, neg_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hr_sq.neg
  have hprod : Tendsto (fun n : ℕ ↦
      (T n / Real.log (n : ℝ)) * (u n / jaeschkeScale n) *
        Real.exp (-((r n) ^ 2 / (4 * L n))) * Real.exp (-x))
      atTop (𝓝 (Real.exp (-x))) := by
    simpa using (((hT_div.mul (tendsto_jaeschke_u_div_scale x)).mul hexp_rem).mul
      (tendsto_const_nhds (x := Real.exp (-x))))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (16 : ℕ), hlog.eventually (eventually_gt_atTop 1),
    hL.eventually (eventually_gt_atTop 0)] with n hn hlog1 hLn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have ha_sq : jaeschkeScale n ^ 2 = 2 * L n := jaeschkeScale_sq_of_sixteen_le hn
  have hu_sq_half : -(u n ^ 2) / 2 =
      -L n + (-(1 / 2 : ℝ) * Real.log (L n)) + (1 / 2 : ℝ) * Real.log Real.pi +
        (-x) + (-((r n) ^ 2 / (4 * L n))) := by
    have hnum : jaeschkeShift n + x = 2 * L n + r n := by
      rw [jaeschkeShift_def]; dsimp only [L, r]; ring
    dsimp only [u]
    rw [hnum, div_pow, ha_sq]
    dsimp only [r]
    have hLn' : L n ≠ 0 := hLn.ne'
    field_simp [hLn']
    ring
  have hexp_L : Real.exp (-L n) = (Real.log (n : ℝ))⁻¹ := by
    dsimp only [L]
    rw [Real.exp_neg, Real.exp_log hlog_pos]
  rw [pickandsPiterbargRHS_apply, pickandsConst_one, div_one, one_rpow, mul_one,
    show (2 : ℝ) / 1 - 1 = 1 by norm_num, div_one, Real.rpow_one, one_pow, mul_one, hu_sq_half,
    Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
    hexp_L, exp_neg_half_log hLn, exp_half_log Real.pi_pos]
  have hsqrt_scale : jaeschkeScale n = Real.sqrt 2 * Real.sqrt (L n) := by
    rw [jaeschkeScale_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi
  rw [hsqrt_scale, hsqrt_2pi]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqL : Real.sqrt (L n) ≠ 0 := (Real.sqrt_pos.mpr hLn).ne'
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hlog_pos.ne', hsq2, hsqL, hsqpi]
  rfl

/-! ### Auxiliary lemmas for the KMT and Ornstein--Uhlenbeck reduction -/

private lemma logistic_mapsTo_Icc {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {s : ℝ}
    (hs : s ∈ Set.Icc (-((1 / 2 : ℝ) * Real.log ((1 - δ) / δ)))
      ((1 / 2 : ℝ) * Real.log ((1 - δ) / δ))) :
    Real.exp (2 * s) / (1 + Real.exp (2 * s)) ∈ Set.Icc δ (1 - δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  have he_pos : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
  have h1e_pos : 0 < 1 + Real.exp (2 * s) := by positivity
  have hlo_e : δ / (1 - δ) ≤ Real.exp (2 * s) := by
    have h1 : -Real.log ((1 - δ) / δ) ≤ 2 * s := by linarith [hs.1]
    calc δ / (1 - δ) = ((1 - δ) / δ)⁻¹ := by field_simp [hδ0.ne', h1δ.ne']
      _ = Real.exp (-Real.log ((1 - δ) / δ)) := by
          rw [Real.exp_neg, Real.exp_log (div_pos h1δ hδ0)]
      _ ≤ Real.exp (2 * s) := Real.exp_le_exp.mpr h1
  have hhi_e : Real.exp (2 * s) ≤ (1 - δ) / δ := by
    have h2 : 2 * s ≤ Real.log ((1 - δ) / δ) := by linarith [hs.2]
    calc Real.exp (2 * s) ≤ Real.exp (Real.log ((1 - δ) / δ)) := Real.exp_le_exp.mpr h2
      _ = (1 - δ) / δ := Real.exp_log (div_pos h1δ hδ0)
  constructor
  · rw [le_div_iff₀ h1e_pos]
    have := (div_le_iff₀ h1δ).mp hlo_e
    nlinarith
  · rw [div_le_iff₀ h1e_pos]
    have := (le_div_iff₀ hδ0).mp hhi_e
    nlinarith

private lemma logistic_surjOn_Icc {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {t : ℝ}
    (ht : t ∈ Set.Icc δ (1 - δ)) :
    ∃ s ∈ Set.Icc (-((1 / 2 : ℝ) * Real.log ((1 - δ) / δ)))
        ((1 / 2 : ℝ) * Real.log ((1 - δ) / δ)),
      Real.exp (2 * s) / (1 + Real.exp (2 * s)) = t := by
  have h1δ : 0 < 1 - δ := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le hδ0 ht.1
  have ht1 : 0 < 1 - t := by linarith [ht.2]
  refine ⟨(1 / 2 : ℝ) * Real.log (t / (1 - t)), ⟨?_, ?_⟩, ?_⟩
  · have hrat_lo : δ / (1 - δ) ≤ t / (1 - t) := by
      rw [div_le_div_iff₀ h1δ ht1]
      nlinarith [ht.1, ht.2]
    have hlog_lo : -Real.log ((1 - δ) / δ) ≤ Real.log (t / (1 - t)) := by
      rw [← Real.log_inv, inv_div]
      exact Real.log_le_log (div_pos hδ0 h1δ) hrat_lo
    linarith
  · have hrat_hi : t / (1 - t) ≤ (1 - δ) / δ := by
      rw [div_le_div_iff₀ ht1 hδ0]
      nlinarith [ht.1, ht.2]
    have hlog_hi : Real.log (t / (1 - t)) ≤ Real.log ((1 - δ) / δ) :=
      Real.log_le_log (div_pos ht0 ht1) hrat_hi
    linarith
  · have h2s : 2 * ((1 / 2 : ℝ) * Real.log (t / (1 - t))) = Real.log (t / (1 - t)) := by ring
    rw [h2s, Real.exp_log (div_pos ht0 ht1)]
    have hdenom : 1 + t / (1 - t) = 1 / (1 - t) := by field_simp [ht1.ne']; ring
    rw [hdenom]
    field_simp [ht1.ne']

private lemma stdUniformEmpiricalProcess_eq_abs_uniformEmpiricalBridge_div {Ω : Type*}
    (U : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) (t : ℝ) :
    stdUniformEmpiricalProcess n (fun i : Fin n ↦ U i.val ω) t =
      |uniformEmpiricalBridge U n t ω| / Real.sqrt (t * (1 - t)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [stdUniformEmpiricalProcess_apply_of_pos hn, uniformEmpiricalBridge_def,
    uniformEmpiricalCdf_def, empiricalCdfOfFintype_apply, Fintype.card_fin]
  congr 3
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Set.Iic t).indicator (1 : ℝ → ℝ) (U k ω)) n]
  rfl

private lemma measureReal_preimage_le_of_hasLaw {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {μ : Measure α} [IsFiniteMeasure μ]
    {f : Ω → α} (hf : HasLaw f μ P) (S : Set α) :
    P.real (f ⁻¹' S) ≤ μ.real S := by
  rw [Measure.real_def, Measure.real_def]
  refine ENNReal.toReal_mono (measure_ne_top μ S) ?_
  calc P (f ⁻¹' S) ≤ (P.map f) S := Measure.le_map_apply hf.aemeasurable S
    _ = μ S := by rw [hf.map_eq]

private lemma ae_mem_Ioo_of_hasLaw_uniformMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (uniformMeasure 0 1) P) :
    ∀ᵐ ω ∂P, X ω ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ae_iff]
  change P (X ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioo.compl, hX.map_eq,
    uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]

private lemma continuous_abs_ou_projectiveBrownian {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun t : ℝ≥0 ↦ brownianBridge 1 W t ω)) :
    Continuous (fun s : ℝ ↦ |ornsteinUhlenbeckProcess (projectiveBrownian 1 W) s ω|) := by
  have heq : (fun s : ℝ ↦ |ornsteinUhlenbeckProcess (projectiveBrownian 1 W) s ω|) =
      fun s : ℝ ↦ |brownianBridge 1 W
          ⟨Real.exp (2 * s) / (1 + Real.exp (2 * s)), by positivity⟩ ω /
        Real.sqrt ((Real.exp (2 * s) / (1 + Real.exp (2 * s))) *
          (1 - Real.exp (2 * s) / (1 + Real.exp (2 * s))))| :=
    funext fun s ↦ congrArg abs (ornsteinUhlenbeckProcess_projectiveBrownian_eq_stdBridge W s ω)
  rw [heq]
  have hphi_cont : Continuous (fun s : ℝ ↦ Real.exp (2 * s) / (1 + Real.exp (2 * s))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div
      (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      fun s ↦ (by positivity : 0 < 1 + Real.exp (2 * s)).ne'
  have hnum : Continuous (fun s : ℝ ↦
      brownianBridge 1 W ⟨Real.exp (2 * s) / (1 + Real.exp (2 * s)), by positivity⟩ ω) :=
    hcont.comp (Continuous.nonnegMk hphi_cont _)
  have hden : Continuous (fun s : ℝ ↦
      Real.sqrt ((Real.exp (2 * s) / (1 + Real.exp (2 * s))) *
        (1 - Real.exp (2 * s) / (1 + Real.exp (2 * s))))) :=
    Real.continuous_sqrt.comp (hphi_cont.mul (continuous_const.sub hphi_cont))
  refine (hnum.div hden fun s ↦ ?_).abs
  have he : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
  have h1e : 0 < 1 + Real.exp (2 * s) := by positivity
  have ht0 : 0 < Real.exp (2 * s) / (1 + Real.exp (2 * s)) := div_pos he h1e
  have ht1 : 0 < 1 - Real.exp (2 * s) / (1 + Real.exp (2 * s)) := by
    rw [sub_pos, div_lt_one h1e]; linarith
  exact (Real.sqrt_pos.mpr (mul_pos ht0 ht1)).ne'

private lemma tendsto_ou_mid_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hW : ∀ n, IsBrownianReal (W n) P) (y : ℝ) :
    let δ : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ)) ^ 4 / (n : ℝ)
    let L : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * Real.log ((1 - δ n) / δ n)
    let u : ℕ → ℝ := fun n ↦ (jaeschkeShift n + y) / jaeschkeScale n
    Tendsto (fun n : ℕ ↦ P.real {ω |
      sSup ((fun s ↦ |ornsteinUhlenbeckProcess (projectiveBrownian 1 (W n)) s ω|) ''
        Set.Icc (-L n) (L n)) ≤ u n})
      atTop (𝓝 (Real.exp (-2 * Real.exp (-y)))) := by
  intro δ L u
  let T : ℕ → ℝ := fun n ↦ Real.log ((1 - δ n) / δ n)
  let UOU : ℕ → ℝ → Ω → ℝ := fun n ↦ ornsteinUhlenbeckProcess (projectiveBrownian 1 (W n))
  have hUOU (n : ℕ) : IsCenteredStationaryGaussianProcess (UOU n) P (fun t ↦ Real.exp (-|t|)) :=
    isCenteredStationaryGaussianProcess_ornsteinUhlenbeckProcess_of_isBrownianReal
      (isBrownianReal_projectiveBrownian (hW n) zero_lt_one)
  have hT_pos : ∀ᶠ n : ℕ in atTop, 0 < T n := by
    filter_upwards [tendsto_log_nat_atTop.eventually (eventually_gt_atTop 1),
      tendsto_delta_zero.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 4))] with n hlog1 hδ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra h
      have hn0 : n = 0 := by
        have : (n : ℝ) ≤ 0 := le_of_not_gt h
        exact Nat.eq_zero_of_le_zero (by exact_mod_cast this)
      subst hn0
      simp at hlog1
      linarith
    have hδ0 : 0 < δ n := div_pos (pow_pos (by linarith) 4) hn_pos
    have hgt1 : 1 < (1 - δ n) / δ n := by rw [one_lt_div hδ0]; linarith [hδ.2]
    exact Real.log_pos hgt1
  obtain ⟨hu_top, hΨ⟩ := tendsto_pickandsPiterbargRHS_jaeschke y
  have hlim0 := tendsto_measureReal_abs_ornsteinUhlenbeck_le (hUOU 0) hT_pos hu_top
    (Real.exp_pos (-y)) hΨ
  refine hlim0.congr' ?_
  filter_upwards [hT_pos] with n hTn
  have hident := identDistrib_sSup_abs_ornsteinUhlenbeck (hUOU 0) (hUOU n) 0 (-L n) hTn.le (u n)
  have hlen : -L n + T n = L n := by dsimp only [L, T]; ring
  simpa only [zero_add, hlen] using hident

private lemma tendsto_jaeschkeScale_div_log :
    Tendsto (fun n : ℕ ↦ jaeschkeScale n / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop := tendsto_log_nat_atTop
  have hL : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    tendsto_log_log_nat_atTop
  have hup : Tendsto (fun n : ℕ ↦
      (1 : ℝ) / Real.log (n : ℝ) + 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    have h2 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using h1.add ((h2.comp hlog).const_mul (2 : ℝ))
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with n hlog_pos
    exact div_nonneg (jaeschkeScale_nonneg n) hlog_pos.le
  · filter_upwards [hlog.eventually (eventually_gt_atTop 0),
      hL.eventually (eventually_gt_atTop 0)] with n hlog_pos hLn
    rw [jaeschkeScale_def]
    have hsq : Real.sqrt (2 * Real.log (Real.log (n : ℝ))) ≤
        1 + 2 * Real.log (Real.log (n : ℝ)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      nlinarith
    calc Real.sqrt (2 * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ)
        ≤ (1 + 2 * Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hsq hlog_pos.le
      _ = 1 / Real.log (n : ℝ) + 2 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
          ring

private lemma eventually_boundary_threshold_le_jaeschke_u (x : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt ((3 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        (jaeschkeShift n + x) / jaeschkeScale n := by
  have hsqrt_lt : Real.sqrt (3 / 4 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  filter_upwards [eventually_ge_atTop (16 : ℕ),
    (tendsto_jaeschke_u_div_scale x).eventually (lt_mem_nhds hsqrt_lt)] with n hn hrat
  have ha_pos : 0 < jaeschkeScale n := jaeschkeScale_pos_of_sixteen_le hn
  have hlam_eq : Real.sqrt ((3 / 2 : ℝ) * Real.log (Real.log (n : ℝ))) =
      Real.sqrt (3 / 4 : ℝ) * jaeschkeScale n := by
    rw [jaeschkeScale_def, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    congr 1; ring
  rw [hlam_eq]
  exact ((lt_div_iff₀ ha_pos).mp hrat).le

/-! ### Canonical product-space CDF limit -/

/-- **Canonical product-space CDF limit for the normalized Jaeschke statistic.**
Under the `n`-fold product of `uniformMeasure 0 1`, the probability that
`jaeschkeScale n * stdUniformEmpiricalSup n z - jaeschkeShift n ≤ x` converges to
`exp (-2 * exp (-x))` for every `x : ℝ`. -/
theorem tendsto_cdf_jaeschke_canonical (x : ℝ) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {z : Fin n → ℝ | jaeschkeScale n * stdUniformEmpiricalSup n z - jaeschkeShift n ≤ x})
      atTop (𝓝 (Real.exp (-2 * Real.exp (-x)))) := by
  obtain ⟨C, hC, K, _hK, lam, hlam, Ω, mΩ, P, hP, U, W, hU_indep, hU_law, hW, htail⟩ :=
    komlos_major_tusnady_empirical_bridge
  have hU_law' : ∀ k, HasLaw (U k) (uniformMeasure 0 1) P := fun k ↦
    uniformUnitMeasure_eq_uniformMeasure ▸ hU_law k
  let Un : (n : ℕ) → Ω → (Fin n → ℝ) := fun n ω i ↦ U i.val ω
  have hUn_law (n : ℕ) : HasLaw (Un n) (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1) P :=
    (hU_indep.precomp Fin.val_injective).hasLaw_pi fun i : Fin n ↦ hU_law' i.val
  let δ : ℕ → ℝ := fun n ↦ (Real.log (n : ℝ)) ^ 4 / (n : ℝ)
  let L : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * Real.log ((1 - δ n) / δ n)
  let lamB : ℕ → ℝ := fun n ↦ Real.sqrt ((3 / 2 : ℝ) * Real.log (Real.log (n : ℝ)))
  let u : ℝ → ℕ → ℝ := fun y n ↦ (jaeschkeShift n + y) / jaeschkeScale n
  let C₁ : ℝ := C + 2 / lam
  have hC₁ : 0 < C₁ := by positivity
  let η : ℕ → ℝ := fun n ↦ (2 * C₁ / Real.sqrt 3) / Real.log (n : ℝ)
  let G : ℕ → Set Ω := fun n ↦
    {ω | kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω ≤
          C₁ * Real.log (n : ℝ) / Real.sqrt (n : ℝ) ∧
      Continuous (fun t : ℝ≥0 ↦ brownianBridge 1 (W n) t ω) ∧
      ∀ i : Fin n, U i.val ω ∈ Set.Ioo (0 : ℝ) 1}
  have hGc_zero : Tendsto (fun n : ℕ ↦ P.real (G n)ᶜ) atTop (𝓝 0) := by
    have hK_zero : Tendsto (fun n : ℕ ↦ K / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hK_zero
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    let B₁ : Set Ω := {ω | C₁ * Real.log (n : ℝ) / Real.sqrt (n : ℝ) <
      kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω}
    let B₂ : Set Ω := {ω | ¬ Continuous (fun t : ℝ≥0 ↦ brownianBridge 1 (W n) t ω)}
    let B₃ : Set Ω := {ω | ¬ ∀ i : Fin n, U i.val ω ∈ Set.Ioo (0 : ℝ) 1}
    have hsub : (G n)ᶜ ⊆ B₁ ∪ B₂ ∪ B₃ := by
      intro ω hω
      by_contra hmem
      simp only [mem_union, not_or, B₁, B₂, B₃, mem_ofPred_eq, not_lt, not_not] at hmem
      exact hω ⟨hmem.1.1, hmem.1.2, hmem.2⟩
    have hB₂ : P.real B₂ = 0 := by
      rw [Measure.real_def, show P B₂ = 0 from ae_continuous_brownianBridge (hW n) 1,
        ENNReal.toReal_zero]
    have hB₃ : P.real B₃ = 0 := by
      have hae : ∀ᵐ ω ∂P, ∀ i : Fin n, U i.val ω ∈ Set.Ioo (0 : ℝ) 1 :=
        ae_all_iff.mpr fun i : Fin n ↦ ae_mem_Ioo_of_hasLaw_uniformMeasure (hU_law' i.val)
      rw [Measure.real_def, show P B₃ = 0 from hae, ENNReal.toReal_zero]
    have hr_nonneg : 0 ≤ (2 / lam) * Real.log (n : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hn))
    have hB₁ : P.real B₁ ≤ K / (n : ℝ) ^ 2 := by
      have hkt := htail n hn ((2 / lam) * Real.log (n : ℝ)) hr_nonneg
      have harg : (C * Real.log (n : ℝ) + (2 / lam) * Real.log (n : ℝ)) / Real.sqrt (n : ℝ) =
          C₁ * Real.log (n : ℝ) / Real.sqrt (n : ℝ) := by
        dsimp only [C₁]; ring
      have hexp : Real.exp (-lam * ((2 / lam) * Real.log (n : ℝ))) = ((n : ℝ) ^ 2)⁻¹ := by
        rw [show -lam * ((2 / lam) * Real.log (n : ℝ)) = -(2 * Real.log (n : ℝ)) by
          field_simp [hlam.ne'], Real.exp_neg, show (2 : ℝ) * Real.log (n : ℝ) =
            ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num, exp_natCast_mul, Real.exp_log hn_pos]
      rw [harg, hexp, ← div_eq_mul_inv] at hkt
      exact hkt
    calc P.real (G n)ᶜ ≤ P.real (B₁ ∪ B₂ ∪ B₃) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ P.real (B₁ ∪ B₂) + P.real B₃ := measureReal_union_le _ _
      _ ≤ P.real B₁ + P.real B₂ + P.real B₃ := by linarith [measureReal_union_le (μ := P) B₁ B₂]
      _ ≤ K / (n : ℝ) ^ 2 := by linarith
  let Eedge : (n : ℕ) → Set (Fin n → ℝ) := fun n ↦
    {z : Fin n → ℝ | (∀ i, z i ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∃ t ∈ Set.Ioc (0 : ℝ) (δ n) ∪ Set.Ico (1 - δ n) 1,
        lamB n < stdUniformEmpiricalProcess n z t}
  have hEdge_zero : Tendsto (fun n : ℕ ↦ P.real (Un n ⁻¹' Eedge n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_preimage_le_of_hasLaw (hUn_law n) (Eedge n))
      tendsto_measureReal_stdUniformEmpiricalSup_boundary
  let F : ℝ → ℝ := fun y ↦ Real.exp (-2 * Real.exp (-y))
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  have hF_cont : Continuous F := by fun_prop
  obtain ⟨ε, hε_pos, hε_close⟩ :=
    Metric.tendsto_nhds_nhds.mp (hF_cont.continuousAt (x := x)) (ε₀ / 2) (half_pos hε₀)
  set d : ℝ := ε / 2
  have hd_pos : 0 < d := half_pos hε_pos
  have hF_hi : F (x + d) < F x + ε₀ / 2 := by
    have hlt := hε_close (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]; exact half_lt_self hε_pos)
    rw [Real.dist_eq] at hlt
    linarith [(le_abs_self _).trans_lt hlt]
  have hF_lo : F x - ε₀ / 2 < F (x - d) := by
    have hlt := hε_close (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]
      exact half_lt_self hε_pos)
    rw [Real.dist_eq] at hlt
    linarith [(neg_le_abs _).trans_lt hlt]
  have hOU_hi := tendsto_ou_mid_cdf hW (x + d)
  have hOU_lo := tendsto_ou_mid_cdf hW (x - d)
  have haη_zero : Tendsto (fun n : ℕ ↦ jaeschkeScale n * η n) atTop (𝓝 0) := by
    have h := tendsto_jaeschkeScale_div_log.const_mul (2 * C₁ / Real.sqrt 3)
    rw [mul_zero] at h
    exact h.congr fun n ↦ by dsimp only [η]; ring
  refine eventually_atTop.mp ?_
  filter_upwards [eventually_ge_atTop (16 : ℕ),
    tendsto_log_nat_atTop.eventually (eventually_gt_atTop 1),
    tendsto_delta_zero.eventually (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1 / 4)),
    haη_zero.eventually (gt_mem_nhds hd_pos),
    eventually_boundary_threshold_le_jaeschke_u x,
    hOU_hi.eventually (gt_mem_nhds (by linarith : F (x + d) < F (x + d) + ε₀ / 4)),
    hOU_lo.eventually (lt_mem_nhds (by linarith : F (x - d) - ε₀ / 4 < F (x - d))),
    hGc_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₀ / 8)),
    hEdge_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₀ / 8))] with
    n hn hlog1 hδ_bd haη hlam_le hhi_lim hlo_lim hGc_lt hEdge_lt
  have hn_pos : 0 < n := by omega
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hδ_pos : 0 < δ n := div_pos (pow_pos hlog_pos 4) hn_rpos
  have hδ_half : δ n < 1 / 2 := by linarith [hδ_bd.2]
  have ha_pos : 0 < jaeschkeScale n := jaeschkeScale_pos_of_sixteen_le hn
  have hL_pos : 0 < L n := by
    have hgt1 : 1 < (1 - δ n) / δ n := by rw [one_lt_div hδ_pos]; linarith [hδ_bd.2]
    exact mul_pos (by norm_num) (Real.log_pos hgt1)
  have hu_step_hi : u x n + η n ≤ u (x + d) n := by
    have hη_le : η n ≤ d / jaeschkeScale n := (le_div_iff₀' ha_pos).mpr haη.le
    dsimp only [u]
    linarith [show (jaeschkeShift n + (x + d)) / jaeschkeScale n =
      (jaeschkeShift n + x) / jaeschkeScale n + d / jaeschkeScale n by ring]
  have hu_step_lo : u (x - d) n + η n ≤ u x n := by
    have hη_le : η n ≤ d / jaeschkeScale n := (le_div_iff₀' ha_pos).mpr haη.le
    dsimp only [u]
    linarith [show (jaeschkeShift n + (x - d)) / jaeschkeScale n =
      (jaeschkeShift n + x) / jaeschkeScale n - d / jaeschkeScale n by ring]
  have hdev_bound {ω : Ω} (hω : ω ∈ G n) {t : ℝ} (ht : t ∈ Set.Icc (δ n) (1 - δ n)) :
      kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω / Real.sqrt (t * (1 - t)) ≤ η n := by
    have hprod_ge : (3 / 4 : ℝ) * δ n ≤ t * (1 - t) := by
      have h1 : δ n * (1 - δ n) ≤ t * (1 - t) := by nlinarith [ht.1, ht.2]
      have h2 : (3 / 4 : ℝ) * δ n ≤ δ n * (1 - δ n) := by nlinarith [hδ_pos, hδ_bd.2]
      exact h2.trans h1
    have hsqrt_ge : (Real.sqrt 3 / 2) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤
        Real.sqrt (t * (1 - t)) := by
      have hrhs : (3 / 4 : ℝ) * δ n =
          ((Real.sqrt 3 / 2) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) ^ 2 := by
        dsimp only [δ]
        rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt hn_rpos.le]
        ring
      rw [← Real.sqrt_sq (by positivity :
        0 ≤ (Real.sqrt 3 / 2) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)), ← hrhs]
      exact Real.sqrt_le_sqrt hprod_ge
    have hdenom_pos : 0 < (Real.sqrt 3 / 2) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) := by
      positivity
    calc kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω / Real.sqrt (t * (1 - t))
        ≤ (C₁ * Real.log (n : ℝ) / Real.sqrt (n : ℝ)) /
            ((Real.sqrt 3 / 2) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ)) :=
          div_le_div₀ (by positivity) hω.1 hdenom_pos hsqrt_ge
      _ = η n := by
          dsimp only [η]
          have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_rpos).ne'
          field_simp [hlog_pos.ne', hsq3, hsqn]
  have hcdf_eq : (Measure.pi fun _ : Fin n ↦ uniformMeasure 0 1).real
        {z : Fin n → ℝ | jaeschkeScale n * stdUniformEmpiricalSup n z - jaeschkeShift n ≤ x} =
      P.real {ω | stdUniformEmpiricalSup n (Un n ω) ≤ u x n} := by
    have hmeas_set : MeasurableSet
        {z : Fin n → ℝ | jaeschkeScale n * stdUniformEmpiricalSup n z - jaeschkeShift n ≤ x} :=
      ((measurable_const.mul (measurable_stdUniformEmpiricalSup n)).sub measurable_const)
        measurableSet_Iic
    rw [Measure.real_def, ← (hUn_law n).map_eq,
      Measure.map_apply_of_aemeasurable (hUn_law n).aemeasurable hmeas_set, ← Measure.real_def]
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, u, sub_le_iff_le_add', le_div_iff₀' ha_pos, add_comm]
  let Aemp : Set Ω := {ω | stdUniformEmpiricalSup n (Un n ω) ≤ u x n}
  let Amid : ℝ → Set Ω := fun y ↦ {ω |
    sSup ((fun s ↦ |ornsteinUhlenbeckProcess (projectiveBrownian 1 (W n)) s ω|) ''
      Set.Icc (-L n) (L n)) ≤ u y n}
  have hsub_hi : Aemp ⊆ Amid (x + d) ∪ (G n)ᶜ := by
    intro ω hω
    by_cases hG : ω ∈ G n
    · left
      change sSup ((fun s ↦ |ornsteinUhlenbeckProcess (projectiveBrownian 1 (W n)) s ω|) ''
        Set.Icc (-L n) (L n)) ≤ u (x + d) n
      refine csSup_le ((nonempty_Icc.mpr (show -L n ≤ L n by linarith)).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      set t : ℝ := Real.exp (2 * s) / (1 + Real.exp (2 * s))
      have ht_mid : t ∈ Set.Icc (δ n) (1 - δ n) := logistic_mapsTo_Icc hδ_pos hδ_half hs
      have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hδ_pos ht_mid.1, by linarith [ht_mid.2]⟩
      have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_oo.1.le, ht_oo.2.le⟩
      have hsq_pos : 0 < Real.sqrt (t * (1 - t)) :=
        Real.sqrt_pos.mpr (mul_pos ht_oo.1 (sub_pos.mpr ht_oo.2))
      have hou_eq : |ornsteinUhlenbeckProcess (projectiveBrownian 1 (W n)) s ω| =
          |brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω| / Real.sqrt (t * (1 - t)) := by
        rw [ornsteinUhlenbeckProcess_projectiveBrownian_eq_stdBridge (W n) s ω, abs_div,
          abs_of_pos hsq_pos]
      have htri : |brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω| ≤
          |uniformEmpiricalBridge U n t ω| +
            kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω := by
        have h1 := abs_sub_le (brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω)
          (uniformEmpiricalBridge U n t ω) 0
        rw [sub_zero, sub_zero, abs_sub_comm] at h1
        linarith [abs_sub_le_kmtEmpiricalMaxDeviation U n hG.2.1 ht_cc]
      have hW_le : stdUniformEmpiricalProcess n (Un n ω) t ≤ u x n :=
        (stdUniformEmpiricalProcess_le_stdUniformEmpiricalSup hn_pos hG.2.2 ht_oo).trans hω
      dsimp only
      rw [hou_eq]
      calc |brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω| / Real.sqrt (t * (1 - t))
          ≤ (|uniformEmpiricalBridge U n t ω| +
              kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω) /
              Real.sqrt (t * (1 - t)) :=
            div_le_div_of_nonneg_right htri hsq_pos.le
        _ = stdUniformEmpiricalProcess n (Un n ω) t +
              kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω /
                Real.sqrt (t * (1 - t)) := by
            rw [add_div, stdUniformEmpiricalProcess_eq_abs_uniformEmpiricalBridge_div U hn_pos ω t]
        _ ≤ u x n + η n := add_le_add hW_le (hdev_bound hG ht_mid)
        _ ≤ u (x + d) n := hu_step_hi
    · right; exact hG
  have hsub_lo : Amid (x - d) ⊆ Aemp ∪ (G n)ᶜ ∪ (Un n ⁻¹' Eedge n) := by
    intro ω hω
    by_cases hG : ω ∈ G n
    · by_cases hE : ω ∈ Un n ⁻¹' Eedge n
      · right; exact hE
      · left; left
        change stdUniformEmpiricalSup n (Un n ω) ≤ u x n
        rw [stdUniformEmpiricalSup_of_pos_of_mem_Ioo hn_pos hG.2.2]
        have hne : ((fun t : Set.Ioo (0 : ℝ) 1 ↦
            stdUniformEmpiricalProcess n (Un n ω) t.val) '' Set.univ).Nonempty :=
          ⟨_, ⟨⟨1 / 2, by norm_num, by norm_num⟩, mem_univ _, rfl⟩⟩
        refine csSup_le hne ?_
        rintro _ ⟨⟨t, ht_oo⟩, -, rfl⟩
        dsimp only
        by_cases ht_mid : t ∈ Set.Icc (δ n) (1 - δ n)
        · obtain ⟨s, hs, hst⟩ := logistic_surjOn_Icc hδ_pos hδ_half ht_mid
          have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_oo.1.le, ht_oo.2.le⟩
          have hsq_pos : 0 < Real.sqrt (t * (1 - t)) :=
            Real.sqrt_pos.mpr (mul_pos ht_oo.1 (sub_pos.mpr ht_oo.2))
          have hou_eq : |ornsteinUhlenbeckProcess (projectiveBrownian 1 (W n)) s ω| =
              |brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω| / Real.sqrt (t * (1 - t)) := by
            rw [ornsteinUhlenbeckProcess_projectiveBrownian_eq_stdBridge (W n) s ω, abs_div]
            simp only [hst, abs_of_pos hsq_pos]
          have hbdd : BddAbove ((fun s ↦
              |ornsteinUhlenbeckProcess (projectiveBrownian 1 (W n)) s ω|) ''
              Set.Icc (-L n) (L n)) :=
            (isCompact_Icc.image_of_continuousOn
              (continuous_abs_ou_projectiveBrownian hG.2.1).continuousOn).bddAbove
          have hou_le : |brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω| /
              Real.sqrt (t * (1 - t)) ≤ u (x - d) n := by
            rw [← hou_eq]
            exact (le_csSup hbdd ⟨s, hs, rfl⟩).trans hω
          have htri : |uniformEmpiricalBridge U n t ω| ≤
              |brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω| +
                kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω := by
            have h1 := abs_sub_le (uniformEmpiricalBridge U n t ω)
              (brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω) 0
            rw [sub_zero, sub_zero] at h1
            linarith [abs_sub_le_kmtEmpiricalMaxDeviation U n hG.2.1 ht_cc]
          rw [stdUniformEmpiricalProcess_eq_abs_uniformEmpiricalBridge_div U hn_pos ω t]
          calc |uniformEmpiricalBridge U n t ω| / Real.sqrt (t * (1 - t))
              ≤ (|brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω| +
                  kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω) /
                  Real.sqrt (t * (1 - t)) :=
                div_le_div_of_nonneg_right htri hsq_pos.le
            _ = |brownianBridge 1 (W n) ⟨t, ht_oo.1.le⟩ ω| / Real.sqrt (t * (1 - t)) +
                  kmtEmpiricalMaxDeviation U (brownianBridge 1 (W n)) n ω /
                    Real.sqrt (t * (1 - t)) := add_div _ _ _
            _ ≤ u (x - d) n + η n := add_le_add hou_le (hdev_bound hG ht_mid)
            _ ≤ u x n := hu_step_lo
        · have ht_edge : t ∈ Set.Ioc (0 : ℝ) (δ n) ∪ Set.Ico (1 - δ n) 1 := by
            simp only [mem_Icc, not_and_or, not_le] at ht_mid
            rcases ht_mid with hlt | hgt
            · left; exact ⟨ht_oo.1, hlt.le⟩
            · right; exact ⟨hgt.le, ht_oo.2⟩
          have hnotgt : ¬ lamB n < stdUniformEmpiricalProcess n (Un n ω) t := fun hgt ↦
            hE ⟨hG.2.2, t, ht_edge, hgt⟩
          exact (le_of_not_gt hnotgt).trans hlam_le
    · left; right; exact hG
  have hhi_prob : P.real Aemp ≤ P.real (Amid (x + d)) + P.real (G n)ᶜ :=
    (measureReal_mono hsub_hi (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hlo_prob : P.real (Amid (x - d)) ≤
      P.real Aemp + P.real (G n)ᶜ + P.real (Un n ⁻¹' Eedge n) := by
    calc P.real (Amid (x - d))
        ≤ P.real (Aemp ∪ (G n)ᶜ ∪ (Un n ⁻¹' Eedge n)) :=
          measureReal_mono hsub_lo (measure_ne_top P _)
      _ ≤ P.real (Aemp ∪ (G n)ᶜ) + P.real (Un n ⁻¹' Eedge n) := measureReal_union_le _ _
      _ ≤ P.real Aemp + P.real (G n)ᶜ + P.real (Un n ⁻¹' Eedge n) := by
          linarith [measureReal_union_le (μ := P) Aemp (G n)ᶜ]
  rw [hcdf_eq, Real.dist_eq, abs_lt]
  have hhi_lim' : P.real (Amid (x + d)) < F (x + d) + ε₀ / 4 := hhi_lim
  have hlo_lim' : F (x - d) - ε₀ / 4 < P.real (Amid (x - d)) := hlo_lim
  change -ε₀ < P.real Aemp - F x ∧ P.real Aemp - F x < ε₀
  exact ⟨by linarith, by linarith⟩

end
end PaperLib.ProbabilityTheory
