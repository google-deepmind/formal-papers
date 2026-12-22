module

public import PaperLib.Probability.Gaussian.Ehrhard.Kernel

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Extended Gaussian Quantile and Borell's Parabolic Maximum Principle

This module defines `PaperLib.ProbabilityTheory.stdNormalQuantileEReal` and proves the
compact-set Ehrhard–Borell inequality (`PaperLib.ProbabilityTheory.stdGaussian_ehrhard_compact` and
`PaperLib.ProbabilityTheory.stdGaussian_ehrhard_compact_real`) via Borell's parabolic maximum
principle on distance-barrier approximations of nonempty compact sets in
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `PaperLib.ProbabilityTheory.stdNormalQuantileEReal`,
  `PaperLib.ProbabilityTheory.stdNormalQuantileEReal_def`,
  `PaperLib.ProbabilityTheory.stdNormalQuantileEReal_zero`,
  `PaperLib.ProbabilityTheory.stdNormalQuantileEReal_one`,
  `PaperLib.ProbabilityTheory.stdNormalQuantileEReal_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.stdNormalQuantileEReal_of_nonpos`,
  `PaperLib.ProbabilityTheory.stdNormalQuantileEReal_of_one_le`,
  `PaperLib.ProbabilityTheory.monotone_stdNormalQuantileEReal`,
  `PaperLib.ProbabilityTheory.strictMonoOn_stdNormalQuantileEReal`,
  `PaperLib.ProbabilityTheory.continuousOn_stdNormalQuantileEReal_Icc`,
  `PaperLib.ProbabilityTheory.continuousOn_stdNormalQuantileEReal_Ioc`,
  `PaperLib.ProbabilityTheory.stdNormalQuantileEReal_cdf_gaussianReal`,
  `PaperLib.ProbabilityTheory.stdNormalQuantileEReal_gaussianQ`,
  `PaperLib.ProbabilityTheory.toReal_stdNormalQuantileEReal`,
  `PaperLib.ProbabilityTheory.cdf_gaussianReal_le_iff_le_stdNormalQuantileEReal`,
  `PaperLib.ProbabilityTheory.le_cdf_gaussianReal_iff_stdNormalQuantileEReal_le`.
- `PaperLib.ProbabilityTheory.stdGaussian_ehrhard_compact`,
  `PaperLib.ProbabilityTheory.stdGaussian_ehrhard_compact_real`.

## References

* Colin B. Fogarty, *Gaussian comparison above the median*, arXiv:2607.06874 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal Pointwise RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### Extended standard normal quantile `stdNormalQuantileEReal` -/

section ExtendedQuantile

/-- Extended standard normal quantile `Φ⁻¹ : ℝ → EReal`, sending `p ≤ 0` to `⊥`, `p ≥ 1` to `⊤`,
and `p ∈ (0, 1)` to `(stdNormalQuantile p : EReal)`. -/
def stdNormalQuantileEReal (p : ℝ) : EReal :=
  if p ≤ 0 then ⊥ else if 1 ≤ p then ⊤ else (stdNormalQuantile p : EReal)

/-- Unfolding formula for `PaperLib.ProbabilityTheory.stdNormalQuantileEReal`. -/
theorem stdNormalQuantileEReal_def (p : ℝ) :
    stdNormalQuantileEReal p =
      if p ≤ 0 then ⊥ else if 1 ≤ p then ⊤ else (stdNormalQuantile p : EReal) := by rfl

/-- At `0`, `PaperLib.ProbabilityTheory.stdNormalQuantileEReal` equals `⊥`. -/
@[simp, grind =]
theorem stdNormalQuantileEReal_zero : stdNormalQuantileEReal 0 = ⊥ := by
  simp [stdNormalQuantileEReal_def]

/-- At `1`, `PaperLib.ProbabilityTheory.stdNormalQuantileEReal` equals `⊤`. -/
@[simp, grind =]
theorem stdNormalQuantileEReal_one : stdNormalQuantileEReal 1 = ⊤ := by
  simp [stdNormalQuantileEReal_def]

/-- On `Set.Ioo 0 1`, `PaperLib.ProbabilityTheory.stdNormalQuantileEReal` coerces
`stdNormalQuantile`. -/
theorem stdNormalQuantileEReal_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    stdNormalQuantileEReal p = (stdNormalQuantile p : EReal) := by
  rw [stdNormalQuantileEReal_def, ite_eq_right (not_le.mpr hp.1), ite_eq_right (not_le.mpr hp.2)]

/-- For `p ≤ 0`, `PaperLib.ProbabilityTheory.stdNormalQuantileEReal p = ⊥`. -/
theorem stdNormalQuantileEReal_of_nonpos {p : ℝ} (hp : p ≤ 0) : stdNormalQuantileEReal p = ⊥ := by
  rw [stdNormalQuantileEReal_def, ite_eq_left hp]

/-- For `1 ≤ p`, `PaperLib.ProbabilityTheory.stdNormalQuantileEReal p = ⊤`. -/
theorem stdNormalQuantileEReal_of_one_le {p : ℝ} (hp : 1 ≤ p) : stdNormalQuantileEReal p = ⊤ := by
  rw [stdNormalQuantileEReal_def, ite_eq_right (by linarith), ite_eq_left hp]

/-- `PaperLib.ProbabilityTheory.stdNormalQuantileEReal` is globally monotone on `ℝ`. -/
theorem monotone_stdNormalQuantileEReal : Monotone stdNormalQuantileEReal := by
  intro p q hpq
  by_cases hp0 : p ≤ 0
  · rw [stdNormalQuantileEReal_of_nonpos hp0]; exact bot_le
  by_cases hq1 : 1 ≤ q
  · rw [stdNormalQuantileEReal_of_one_le hq1]; exact le_top
  have hp_pos : 0 < p := not_le.mp hp0
  have hq_lt : q < 1 := not_le.mp hq1
  rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hp_pos, hpq.trans_lt hq_lt⟩,
    stdNormalQuantileEReal_of_mem_Ioo ⟨hp_pos.trans_le hpq, hq_lt⟩, EReal.coe_le_coe_iff]
  exact strictMonoOn_stdNormalQuantile.monotoneOn
    ⟨hp_pos, hpq.trans_lt hq_lt⟩ ⟨hp_pos.trans_le hpq, hq_lt⟩ hpq

/-- `PaperLib.ProbabilityTheory.stdNormalQuantileEReal` is strictly increasing on
`Set.Icc 0 1`. -/
theorem strictMonoOn_stdNormalQuantileEReal :
    StrictMonoOn stdNormalQuantileEReal (Set.Icc 0 1) := by
  intro p hp q hq hpq
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · rw [stdNormalQuantileEReal_zero]
    rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
    · rw [stdNormalQuantileEReal_one]; exact bot_lt_top
    · rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hpq, hq_lt⟩]; exact EReal.bot_lt_coe _
  · rcases eq_or_lt_of_le hq.2 with rfl | hq_lt
    · rw [stdNormalQuantileEReal_one, stdNormalQuantileEReal_of_mem_Ioo ⟨hp_pos, hpq⟩]
      exact EReal.coe_lt_top _
    · rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hp_pos, hpq.trans hq_lt⟩,
        stdNormalQuantileEReal_of_mem_Ioo ⟨hp_pos.trans hpq, hq_lt⟩, EReal.coe_lt_coe_iff]
      exact strictMonoOn_stdNormalQuantile ⟨hp_pos, hpq.trans hq_lt⟩
        ⟨hp_pos.trans hpq, hq_lt⟩ hpq

/-- `PaperLib.ProbabilityTheory.stdNormalQuantileEReal` is continuous on `Set.Icc 0 1`. -/
theorem continuousOn_stdNormalQuantileEReal_Icc :
    ContinuousOn stdNormalQuantileEReal (Set.Icc 0 1) := by
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp_pos
  · have hlim : Tendsto stdNormalQuantileEReal (𝓝[>] (0 : ℝ)) (𝓝 ⊥) := by
      have hcoe : Tendsto (fun q : ℝ ↦ (stdNormalQuantile q : EReal)) (𝓝[>] 0) (𝓝 ⊥) :=
        EReal.tendsto_coe_nhds_bot_iff.2 tendsto_stdNormalQuantile_nhdsGT_zero
      refine hcoe.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with q hq
      exact (stdNormalQuantileEReal_of_mem_Ioo hq).symm
    have hmem : Set.Icc (0 : ℝ) 1 ⊆ insert 0 (Set.Ioi 0) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · exact Or.inl rfl
      · exact Or.inr hx_pos
    refine ContinuousWithinAt.mono ?_ hmem
    rw [ContinuousWithinAt, stdNormalQuantileEReal_zero, nhdsWithin_insert]
    exact tendsto_sup.2 ⟨by
      simpa only [stdNormalQuantileEReal_zero] using tendsto_pure_nhds stdNormalQuantileEReal 0,
      hlim⟩
  · rcases eq_or_lt_of_le hp.2 with rfl | hp_lt
    · have hlim : Tendsto stdNormalQuantileEReal (𝓝[<] (1 : ℝ)) (𝓝 ⊤) := by
        have hcoe : Tendsto (fun q : ℝ ↦ (stdNormalQuantile q : EReal)) (𝓝[<] 1) (𝓝 ⊤) :=
          EReal.tendsto_coe_nhds_top_iff.2 tendsto_stdNormalQuantile_nhdsLT_one
        refine hcoe.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
        exact (stdNormalQuantileEReal_of_mem_Ioo hq).symm
      have hmem : Set.Icc (0 : ℝ) 1 ⊆ insert 1 (Set.Iio 1) := by
        intro x hx
        rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
        · exact Or.inl rfl
        · exact Or.inr hx_lt
      refine ContinuousWithinAt.mono ?_ hmem
      rw [ContinuousWithinAt, stdNormalQuantileEReal_one, nhdsWithin_insert]
      exact tendsto_sup.2 ⟨by
        simpa only [stdNormalQuantileEReal_one] using tendsto_pure_nhds stdNormalQuantileEReal 1,
        hlim⟩
    · have hcont : ContinuousAt stdNormalQuantileEReal p := by
        have hq : ContinuousAt stdNormalQuantile p :=
          continuousOn_stdNormalQuantile_Ioo.continuousAt (Ioo_mem_nhds hp_pos hp_lt)
        have hcoe : ContinuousAt (fun q : ℝ ↦ (stdNormalQuantile q : EReal)) p :=
          (continuous_coe_real_ereal.continuousAt).comp hq
        exact hcoe.congr (by
          filter_upwards [Ioo_mem_nhds hp_pos hp_lt] with q hq
          exact (stdNormalQuantileEReal_of_mem_Ioo hq).symm)
      exact hcont.continuousWithinAt

/-- `PaperLib.ProbabilityTheory.stdNormalQuantileEReal` is continuous on `Set.Ioc 0 1`. -/
theorem continuousOn_stdNormalQuantileEReal_Ioc :
    ContinuousOn stdNormalQuantileEReal (Set.Ioc 0 1) :=
  continuousOn_stdNormalQuantileEReal_Icc.mono Set.Ioc_subset_Icc_self

/-- `PaperLib.ProbabilityTheory.stdNormalQuantileEReal` left-inverts `cdf (gaussianReal 0 1)` into
`EReal`. -/
@[simp, grind =]
theorem stdNormalQuantileEReal_cdf_gaussianReal (x : ℝ) :
    stdNormalQuantileEReal (cdf (gaussianReal 0 1) x) = (x : EReal) := by
  rw [stdNormalQuantileEReal_of_mem_Ioo
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x⟩,
    stdNormalQuantile_cdf_gaussianReal]

/-- `PaperLib.ProbabilityTheory.stdNormalQuantileEReal (gaussianQ x) = (-x : EReal)`. -/
@[simp, grind =]
theorem stdNormalQuantileEReal_gaussianQ (x : ℝ) :
    stdNormalQuantileEReal (gaussianQ x) = (-x : EReal) := by
  rw [gaussianQ_eq_cdf_neg, stdNormalQuantileEReal_cdf_gaussianReal, EReal.coe_neg]

/-- On `Set.Ioo 0 1`, `(stdNormalQuantileEReal p).toReal = stdNormalQuantile p`. -/
theorem toReal_stdNormalQuantileEReal {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (stdNormalQuantileEReal p).toReal = stdNormalQuantile p := by
  rw [stdNormalQuantileEReal_of_mem_Ioo hp, EReal.toReal_coe]

/-- Galois-left equivalence:
`cdf (gaussianReal 0 1) x ≤ p ↔ (x : EReal) ≤ stdNormalQuantileEReal p`. -/
theorem cdf_gaussianReal_le_iff_le_stdNormalQuantileEReal (x p : ℝ) :
    cdf (gaussianReal 0 1) x ≤ p ↔ (x : EReal) ≤ stdNormalQuantileEReal p := by
  have hx_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
  have hx_lt := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x
  by_cases hp0 : p ≤ 0
  · simp [stdNormalQuantileEReal_of_nonpos hp0, (hp0.trans_lt hx_pos).not_ge]
  by_cases hp1 : 1 ≤ p
  · simp [stdNormalQuantileEReal_of_one_le hp1, hx_lt.le.trans hp1]
  have hp : p ∈ Set.Ioo 0 1 := ⟨not_le.mp hp0, not_le.mp hp1⟩
  rw [stdNormalQuantileEReal_of_mem_Ioo hp, EReal.coe_le_coe_iff,
    ← cdf_gaussianReal_stdNormalQuantile hp.1 hp.2,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
    cdf_gaussianReal_stdNormalQuantile hp.1 hp.2]

/-- Galois-right equivalence:
`p ≤ cdf (gaussianReal 0 1) x ↔ stdNormalQuantileEReal p ≤ (x : EReal)`. -/
theorem le_cdf_gaussianReal_iff_stdNormalQuantileEReal_le (p x : ℝ) :
    p ≤ cdf (gaussianReal 0 1) x ↔ stdNormalQuantileEReal p ≤ (x : EReal) := by
  have hx_pos := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x
  have hx_lt := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x
  by_cases hp0 : p ≤ 0
  · simp [stdNormalQuantileEReal_of_nonpos hp0, hp0.trans hx_pos.le]
  by_cases hp1 : 1 ≤ p
  · simp [stdNormalQuantileEReal_of_one_le hp1, (hx_lt.trans_le hp1).not_ge]
  have hp : p ∈ Set.Ioo 0 1 := ⟨not_le.mp hp0, not_le.mp hp1⟩
  rw [stdNormalQuantileEReal_of_mem_Ioo hp, EReal.coe_le_coe_iff,
    ← cdf_gaussianReal_stdNormalQuantile hp.1 hp.2,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
    cdf_gaussianReal_stdNormalQuantile hp.1 hp.2]

end ExtendedQuantile

/-! ### Borell's quantile heat flow, PDE, coercivity, and compact Ehrhard–Borell -/

section BorellMaximumPrinciple

private lemma continuous_cdf_gaussianReal_std : Continuous (cdf (gaussianReal 0 1)) :=
  Differentiable.continuous fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).differentiableAt

private lemma sqrt_one_add_inv_sq_mul_div {c r a : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Real.sqrt (1 + (c * r)⁻¹ ^ 2) * (c * a) / Real.sqrt (1 + c ^ 2 * r ^ 2) = a / r := by
  have hcr : 0 < c * r := mul_pos hc hr
  have hid : Real.sqrt (1 + (c * r)⁻¹ ^ 2) * (c * r) = Real.sqrt (1 + c ^ 2 * r ^ 2) := by
    have hsq_cr : (c * r) ^ 2 = c ^ 2 * r ^ 2 := mul_pow c r 2
    have hcr_eq : c * r = Real.sqrt ((c * r) ^ 2) := (Real.sqrt_sq hcr.le).symm
    calc Real.sqrt (1 + (c * r)⁻¹ ^ 2) * (c * r)
        = Real.sqrt (1 + (c * r)⁻¹ ^ 2) * Real.sqrt ((c * r) ^ 2) := by rw [← hcr_eq]
      _ = Real.sqrt ((1 + (c * r)⁻¹ ^ 2) * (c * r) ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (1 + c ^ 2 * r ^ 2) := by
          congr 1; rw [inv_pow, hsq_cr]; field_simp [hc.ne', hr.ne']; ring
  have hden : 0 < Real.sqrt (1 + c ^ 2 * r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_eq_div_iff hden.ne' hr.ne']
  calc Real.sqrt (1 + (c * r)⁻¹ ^ 2) * (c * a) * r
      = (Real.sqrt (1 + (c * r)⁻¹ ^ 2) * (c * r)) * a := by ring
    _ = a * Real.sqrt (1 + c ^ 2 * r ^ 2) := by rw [hid, mul_comm]

private lemma stdGaussian_compact_lt_one {d : ℕ} [NeZero d]
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).real A < 1 := by
  obtain ⟨R, hAR⟩ := hA.isBounded.subset_closedBall 0
  let r : ℝ := max R 0 + 1
  let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 r
  have hx_norm : ‖x‖ = r := by
    have hsq : ‖x‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [x, PiLp.single_apply]
    have hr : 0 ≤ r := by dsimp [r]; positivity
    nlinarith [norm_nonneg x]
  have hball_sub : Metric.ball x (1 / 2) ⊆ Aᶜ := by
    intro y hy hyA
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hAR hyA
    have hyx : ‖x - y‖ < 1 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy
    have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - y) y
    dsimp [r] at hx_norm
    linarith [le_max_left R 0]
  have hmem : x ∈ (stdGaussian (EuclideanSpace ℝ (Fin d))).support := by
    rw [TauCeti.Probability.support_stdGaussian]
    trivial
  have hpos_ball : 0 < (stdGaussian (EuclideanSpace ℝ (Fin d))) (Metric.ball x (1 / 2)) :=
    (Measure.mem_support_iff_forall _).mp hmem _ (Metric.ball_mem_nhds x (by norm_num))
  have hpos_compl : 0 < (stdGaussian (EuclideanSpace ℝ (Fin d))).real Aᶜ :=
    ENNReal.toReal_pos (hpos_ball.trans_le (measure_mono hball_sub)).ne' (measure_ne_top _ _)
  have hsum : (stdGaussian (EuclideanSpace ℝ (Fin d))).real A +
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA.measurableSet]
    simp
  linarith

private lemma integral_cdf_gaussianReal_sub_mul (a b : ℝ) :
    ∫ ξ : ℝ, cdf (gaussianReal 0 1) (a - b * ξ) ∂(gaussianReal 0 1) =
      cdf (gaussianReal 0 1) (a / Real.sqrt (1 + b ^ 2)) := by
  let s : ℝ := Real.sqrt (1 + b ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hcomb : (b / s) ^ 2 + (1 / s) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hs_sq]
    field_simp [hs_pos.ne']
    ring
  let μ2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hmap : μ2.map (fun p : ℝ × ℝ ↦ (b / s) * p.1 + (1 / s) * p.2) = gaussianReal 0 1 :=
    TauCeti.Probability.gaussianReal_map_linear_combination (b / s) (1 / s) hcomb
  have hpre : (fun p : ℝ × ℝ ↦ (b / s) * p.1 + (1 / s) * p.2) ⁻¹' Set.Iic (a / s) =
      {p : ℝ × ℝ | p.2 ≤ a - b * p.1} := by
    ext p
    have hmul2 : ((b / s) * p.1 + (1 / s) * p.2) * s = b * p.1 + p.2 := by field_simp [hs_pos.ne']
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, le_div_iff₀ hs_pos]
    exact ⟨fun hp ↦ by linarith, fun hp ↦ by linarith⟩
  have hS_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ a - b * p.1} :=
    measurableSet_le measurable_snd (measurable_const.sub (measurable_const.mul measurable_fst))
  have hprod_eq : μ2 {p : ℝ × ℝ | p.2 ≤ a - b * p.1} =
      ∫⁻ ξ : ℝ, ENNReal.ofReal (cdf (gaussianReal 0 1) (a - b * ξ)) ∂(gaussianReal 0 1) := by
    rw [Measure.prod_apply hS_meas]
    refine lintegral_congr fun ξ ↦ ?_
    have hslice : Prod.mk ξ ⁻¹' {p : ℝ × ℝ | p.2 ≤ a - b * p.1} = Set.Iic (a - b * ξ) := by
      ext η; rfl
    rw [hslice, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hint_cdf :
      Integrable (fun ξ : ℝ ↦ cdf (gaussianReal 0 1) (a - b * ξ)) (gaussianReal 0 1) :=
    Integrable.of_bound (continuous_cdf_gaussianReal_std.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _)
  have h1 : (gaussianReal 0 1).real (Set.Iic (a / s)) =
      ∫ ξ : ℝ, cdf (gaussianReal 0 1) (a - b * ξ) ∂(gaussianReal 0 1) := by
    nth_rw 1 [← hmap]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, hpre, measureReal_def, hprod_eq,
      ← ofReal_integral_eq_lintegral_ofReal hint_cdf (ae_of_all _ fun _ ↦ cdf_nonneg _ _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ cdf_nonneg _ _)]
  rw [← h1, ← cdf_eq_real]

private def qFlow {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stdNormalQuantile (gaussianHeatFlow f t x)

private def qFlowTimeDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gaussianPDFReal 0 1 (qFlow f t x))⁻¹ * gaussianHeatFlowTimeDeriv f t x

private def qFlowCoordDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gaussianPDFReal 0 1 (qFlow f t x))⁻¹ * gaussianHeatFlowCoordDeriv f i t x

private def qFlowCoordSecondDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  qFlow f t x * qFlowCoordDeriv f i t x ^ 2 +
    (gaussianPDFReal 0 1 (qFlow f t x))⁻¹ * gaussianHeatFlowCoordSecondDeriv f i t x

private lemma continuousOn_qFlow {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ qFlow f p.1 p.2)
      (Set.Icc 0 1 ×ˢ Set.univ) :=
  continuousOn_stdNormalQuantile_Ioo.comp (continuousOn_gaussianHeatFlow hf_cont hf_rng)
    fun p _ ↦ ⟨gaussianHeatFlow_pos hf_cont hf_rng p.1 p.2,
      gaussianHeatFlow_lt_one hf_cont hf_rng p.1 p.2⟩

private lemma hasDerivAt_qFlow_time {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) {t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ qFlow f s x) (qFlowTimeDeriv f t x) t :=
  (hasDerivAt_stdNormalQuantile ⟨gaussianHeatFlow_pos hf_cont hf_rng t x,
    gaussianHeatFlow_lt_one hf_cont hf_rng t x⟩).comp t
      (hasDerivAt_gaussianHeatFlow_time hf_cont hf_rng ht x)

private lemma hasDerivAt_qFlow_coord {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) {t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ qFlow f t (x + r • EuclideanSpace.single i 1))
      (qFlowCoordDeriv f i t (x + s • EuclideanSpace.single i 1)) s := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hu : HasDerivAt (fun r : ℝ ↦ gaussianHeatFlow f t (x + r • e))
      (gaussianHeatFlowCoordDeriv f i t (x + s • e)) s := by
    have h0 := hasDerivAt_gaussianHeatFlow_coord hf_cont hf_rng ht (x + s • e) i
    have hshift : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := by simpa using (hasDerivAt_id s).sub_const s
    refine ((h0.comp_of_eq s hshift (by ring)).congr_deriv (mul_one _)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ ?_)
    simp only [Function.comp_def, add_assoc]
    congr 2
    rw [← add_smul, add_sub_cancel]
  exact (hasDerivAt_stdNormalQuantile ⟨gaussianHeatFlow_pos hf_cont hf_rng t (x + s • e),
    gaussianHeatFlow_lt_one hf_cont hf_rng t (x + s • e)⟩).comp s hu

private lemma hasDerivAt_qFlowCoordDeriv_coord {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) {t : ℝ} (ht : t < 1)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasDerivAt (fun r : ℝ ↦ qFlowCoordDeriv f i t (x + r • EuclideanSpace.single i 1))
      (qFlowCoordSecondDeriv f i t x) 0 := by
  have hinv := (hasDerivAt_inv_gaussianPDFReal_stdNormalQuantile
    ⟨gaussianHeatFlow_pos hf_cont hf_rng t x,
      gaussianHeatFlow_lt_one hf_cont hf_rng t x⟩).comp_of_eq 0
    (hasDerivAt_gaussianHeatFlow_coord hf_cont hf_rng ht x i) (by simp)
  have h2 := hasDerivAt_coord_deriv_gaussianHeatFlow hf_cont hf_rng ht x i
  refine (hinv.mul h2).congr_deriv ?_
  dsimp only [qFlowCoordSecondDeriv, qFlowCoordDeriv, qFlow]
  simp only [Function.comp_apply, zero_smul, add_zero]
  ring

private lemma qFlow_pde {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_rng : ∀ y, f y ∈ Set.Ioo 0 1) {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    qFlowTimeDeriv f t x + (1 / 2 : ℝ) * ∑ i : Fin d, qFlowCoordSecondDeriv f i t x =
      (1 / 2 : ℝ) * qFlow f t x * ∑ i : Fin d, qFlowCoordDeriv f i t x ^ 2 := by
  have hheat := gaussianHeatFlow_heat_eq hf_cont hf_rng ht x
  dsimp only [qFlowTimeDeriv, qFlowCoordSecondDeriv]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcancel : (gaussianPDFReal 0 1 (qFlow f t x))⁻¹ * gaussianHeatFlowTimeDeriv f t x +
      (1 / 2 : ℝ) * ((gaussianPDFReal 0 1 (qFlow f t x))⁻¹ *
        ∑ i : Fin d, gaussianHeatFlowCoordSecondDeriv f i t x) = 0 := by
    calc _ = (gaussianPDFReal 0 1 (qFlow f t x))⁻¹ *
          (gaussianHeatFlowTimeDeriv f t x +
            (1 / 2 : ℝ) * ∑ i : Fin d, gaussianHeatFlowCoordSecondDeriv f i t x) := by ring
      _ = 0 := by rw [hheat, mul_zero]
  linarith

private lemma qFlow_upper_bound {d : ℕ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cont : Continuous u₀) {C₀ c_u : ℝ} (hC₀ : 0 ≤ C₀) (hc_u : 0 < c_u)
    (hu₀_le : ∀ y, u₀ y ≤ C₀ - c_u * ‖y‖) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    qFlow (cdf (gaussianReal 0 1) ∘ u₀) t x ≤
      C₀ - c_u / Real.sqrt (1 + c_u ^ 2 * (1 - t)) * ‖x‖ := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := cdf (gaussianReal 0 1) ∘ u₀
  have hf_cont : Continuous f := continuous_cdf_gaussianReal_std.comp hu₀_cont
  have hf_rng : ∀ y, f y ∈ Set.Ioo 0 1 := fun y ↦
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (u₀ y),
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (u₀ y)⟩
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hden_ge : 1 ≤ Real.sqrt (1 + c_u ^ 2 * (1 - t)) :=
    Real.le_sqrt_of_sq_le (by rw [one_pow]; linarith [mul_nonneg (sq_nonneg c_u) h1mt])
  have hmono_cdf : Monotone (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
  have hmono_q : MonotoneOn stdNormalQuantile (Set.Ioo 0 1) :=
    strictMonoOn_stdNormalQuantile.monotoneOn
  have hu_mem : gaussianHeatFlow f t x ∈ Set.Ioo 0 1 :=
    ⟨gaussianHeatFlow_pos hf_cont hf_rng t x, gaussianHeatFlow_lt_one hf_cont hf_rng t x⟩
  by_cases hx : x = 0
  · subst hx
    have hu₀_le' : ∀ y, u₀ y ≤ C₀ := fun y ↦
      (hu₀_le y).trans (sub_le_self C₀ (mul_nonneg hc_u.le (norm_nonneg y)))
    have h1 : gaussianHeatFlow f t 0 ≤ cdf (gaussianReal 0 1) C₀ := by
      rw [gaussianHeatFlow_def]
      calc ∫ z, f (0 + Real.sqrt (1 - t) • z) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
          ≤ ∫ _z, cdf (gaussianReal 0 1) C₀ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
            refine integral_mono (Integrable.of_bound
              (hf_cont.comp (by fun_prop)).aestronglyMeasurable 1
              (ae_of_all _ fun z ↦ by
                rw [Real.norm_eq_abs, abs_of_pos (hf_rng _).1]; exact (hf_rng _).2.le))
              (integrable_const _) fun z ↦ hmono_cdf (hu₀_le' _)
        _ = cdf (gaussianReal 0 1) C₀ := by simp
    have hC_mem : cdf (gaussianReal 0 1) C₀ ∈ Set.Ioo 0 1 :=
      ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero C₀,
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero C₀⟩
    have hq := hmono_q hu_mem hC_mem h1
    rw [stdNormalQuantile_cdf_gaussianReal] at hq
    simpa [qFlow] using hq
  · let e : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
    have he_inner_self : ⟪e, x⟫ = ‖x‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hx_pos.ne', one_mul]
    let r : ℝ := Real.sqrt (1 - t)
    have hr_sq : r ^ 2 = 1 - t := Real.sq_sqrt h1mt
    have hnorm_ge : ∀ ζ : EuclideanSpace ℝ (Fin d), ‖x‖ + r * ⟪e, ζ⟫ ≤ ‖x + r • ζ‖ := by
      intro ζ
      have hcs := real_inner_le_norm e (x + r • ζ)
      rw [he_norm, one_mul, inner_add_right, he_inner_self, real_inner_smul_right] at hcs
      exact hcs
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (innerSL ℝ e) =
        gaussianReal 0 1 := by
      have hgauss := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
        (innerSL ℝ e)
      rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian,
        innerSL_apply_norm, he_norm, one_pow] at hgauss
      simpa using hgauss
    have hpt : ∀ ζ : EuclideanSpace ℝ (Fin d),
        f (x + r • ζ) ≤ cdf (gaussianReal 0 1) ((C₀ - c_u * ‖x‖) - (c_u * r) * ⟪e, ζ⟫) := by
      intro ζ
      refine hmono_cdf ((hu₀_le (x + r • ζ)).trans ?_)
      linarith [mul_le_mul_of_nonneg_left (hnorm_ge ζ) hc_u.le]
    have hint1 : Integrable (fun ζ ↦ f (x + r • ζ)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      Integrable.of_bound (hf_cont.comp (by fun_prop)).aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (hf_rng _).1]; exact (hf_rng _).2.le)
    have hflow_le : gaussianHeatFlow f t x ≤
        cdf (gaussianReal 0 1) ((C₀ - c_u * ‖x‖) / Real.sqrt (1 + c_u ^ 2 * (1 - t))) := by
      rw [gaussianHeatFlow_def]
      calc ∫ ζ, f (x + r • ζ) ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))
          ≤ ∫ ζ, cdf (gaussianReal 0 1) ((C₀ - c_u * ‖x‖) - (c_u * r) * innerSL ℝ e ζ)
              ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
            refine integral_mono hint1 (Integrable.of_bound
              (continuous_cdf_gaussianReal_std.comp (by fun_prop)).aestronglyMeasurable 1
              (ae_of_all _ fun _ ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _))
              fun ζ ↦ by simpa [innerSL_apply_apply] using hpt ζ
        _ = ∫ ξ, cdf (gaussianReal 0 1) ((C₀ - c_u * ‖x‖) - (c_u * r) * ξ) ∂(gaussianReal 0 1) := by
            rw [← hmap, integral_map (innerSL ℝ e).continuous.measurable.aemeasurable]
            rw [hmap]
            exact (continuous_cdf_gaussianReal_std.comp (by fun_prop)).aestronglyMeasurable
        _ = cdf (gaussianReal 0 1) ((C₀ - c_u * ‖x‖) / Real.sqrt (1 + (c_u * r) ^ 2)) :=
            integral_cdf_gaussianReal_sub_mul _ _
        _ = cdf (gaussianReal 0 1) ((C₀ - c_u * ‖x‖) / Real.sqrt (1 + c_u ^ 2 * (1 - t))) := by
            rw [mul_pow, hr_sq]
    let rhs_arg : ℝ := (C₀ - c_u * ‖x‖) / Real.sqrt (1 + c_u ^ 2 * (1 - t))
    have hC_mem : cdf (gaussianReal 0 1) rhs_arg ∈ Set.Ioo 0 1 :=
      ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero rhs_arg,
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero rhs_arg⟩
    have hq := hmono_q hu_mem hC_mem hflow_le
    rw [stdNormalQuantile_cdf_gaussianReal] at hq
    have hdiv_le : C₀ / Real.sqrt (1 + c_u ^ 2 * (1 - t)) ≤ C₀ := div_le_self hC₀ hden_ge
    calc qFlow f t x ≤ rhs_arg := hq
      _ = C₀ / Real.sqrt (1 + c_u ^ 2 * (1 - t)) -
            c_u / Real.sqrt (1 + c_u ^ 2 * (1 - t)) * ‖x‖ := by ring
      _ ≤ C₀ - c_u / Real.sqrt (1 + c_u ^ 2 * (1 - t)) * ‖x‖ := by linarith

private lemma qFlow_lower_bound_ortho {m : ℕ} {w₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hw₀_cont : Continuous w₀) {C₀ c_w : ℝ} (hc_w : 0 < c_w)
    (hw₀_ge : ∀ y, -c_w * ‖y‖ - C₀ ≤ w₀ y) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz_pos : 0 < ‖z‖) :
    let ν_perp : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
    let B_perp : Set (Fin m → ℝ) :=
      Set.univ.pi fun _ : Fin m ↦ Set.Icc (-(1 / (m + 1 : ℝ))) (1 / (m + 1 : ℝ))
    let r : ℝ := Real.sqrt (1 - t)
    ν_perp.real B_perp *
        (gaussianQ ((c_w * ‖z‖ + (C₀ + c_w)) / Real.sqrt (1 + c_w ^ 2 * r ^ 2)) -
          gaussianQ (‖z‖ / r)) ≤
      gaussianHeatFlow (cdf (gaussianReal 0 1) ∘ w₀) t z := by
  intro ν_perp B_perp r
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := cdf (gaussianReal 0 1) ∘ w₀
  have hf_cont : Continuous f := continuous_cdf_gaussianReal_std.comp hw₀_cont
  have hf_rng : ∀ y, f y ∈ Set.Ioo 0 1 := fun y ↦
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (w₀ y),
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (w₀ y)⟩
  have hmono_cdf : Monotone (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
  have hB_meas : MeasurableSet B_perp := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let p_d : ℝ := ν_perp.real B_perp
  have hp_d_nn : 0 ≤ p_d := measureReal_nonneg
  let C₁ : ℝ := C₀ + c_w
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1])
  let e : EuclideanSpace ℝ (Fin (m + 1)) := ‖z‖⁻¹ • z
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
  let s₀ : Set (Fin (m + 1)) := {(0 : Fin (m + 1))}
  let v₀ : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun i ↦ if i = 0 then e else 0
  have hv₀_orth : Orthonormal ℝ (s₀.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.val = 0 := a.property
    have hb : b.val = 0 := b.property
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab; simp [s₀, v₀, ha, he_norm]
  obtain ⟨b, hb0⟩ := hv₀_orth.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace_fin.trans (Fintype.card_fin _).symm)
  have hb_zero : b 0 = e := by simpa [v₀] using hb0 0 (Set.mem_singleton 0)
  let eπ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have heπ_mp : MeasurePreserving eπ
      ((gaussianReal 0 1).prod ν_perp) (Measure.pi fun _ : Fin (m + 1) ↦ gaussianReal 0 1) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ gaussianReal 0 1) 0).symm
  have hstd_eq : stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
      ((gaussianReal 0 1).prod ν_perp).map
        (fun p : ℝ × (Fin m → ℝ) ↦ ∑ i : Fin (m + 1), eπ p i • b i) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b, ← heπ_mp.map_eq,
      Measure.map_map (by fun_prop) eπ.measurable]; rfl
  have hz_eq : z = ‖z‖ • b 0 := by
    rw [hb_zero, smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
  have hperp_bound : ∀ η ∈ B_perp, ‖∑ j : Fin m, η j • b (Fin.succ j)‖ ≤ 1 := fun η hη ↦
    calc ‖∑ j : Fin m, η j • b (Fin.succ j)‖
        ≤ ∑ j : Fin m, ‖η j • b (Fin.succ j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, |η j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 (Fin.succ j), mul_one]
      _ ≤ ∑ _j : Fin m, (1 / (m + 1 : ℝ)) := Finset.sum_le_sum fun j _ ↦
            abs_le.mpr ⟨(hη j (Set.mem_univ j)).1, (hη j (Set.mem_univ j)).2⟩
      _ = (m : ℝ) / (m + 1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hpt_bound : ∀ p ∈ Set.Ioi (-‖z‖ / r) ×ˢ B_perp,
      cdf (gaussianReal 0 1) (-c_w * (‖z‖ + r * p.1) - C₁) ≤
        f (z + r • ∑ i : Fin (m + 1), eπ p i • b i) := by
    rintro ⟨ξ, η⟩ ⟨hξ, hη⟩
    have hξ_pos : 0 ≤ ‖z‖ + r * ξ := by
      have h1 : -‖z‖ < ξ * r := (div_lt_iff₀ hr_pos).mp (by simpa [neg_div] using hξ)
      linarith
    have hsum_split : ∑ i : Fin (m + 1), eπ (ξ, η) i • b i =
        ξ • b 0 + ∑ j : Fin m, η j • b (Fin.succ j) := by rw [Fin.sum_univ_succ]; simp [eπ]
    have hnorm_le : ‖z + r • ∑ i : Fin (m + 1), eπ (ξ, η) i • b i‖ ≤ ‖z‖ + r * ξ + 1 := by
      have heq : z + r • ∑ i : Fin (m + 1), eπ (ξ, η) i • b i =
          (‖z‖ + r * ξ) • b 0 + r • ∑ j : Fin m, η j • b (Fin.succ j) := by
        nth_rw 1 [hz_eq]
        rw [hsum_split, smul_add, smul_smul, ← add_assoc, ← add_smul]
      rw [heq]
      calc ‖(‖z‖ + r * ξ) • b 0 + r • ∑ j : Fin m, η j • b (Fin.succ j)‖
          ≤ ‖(‖z‖ + r * ξ) • b 0‖ + ‖r • ∑ j : Fin m, η j • b (Fin.succ j)‖ := norm_add_le _ _
        _ = (‖z‖ + r * ξ) * 1 + r * ‖∑ j : Fin m, η j • b (Fin.succ j)‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hξ_pos,
              Real.norm_of_nonneg hr_pos.le, b.orthonormal.1 0]
        _ ≤ ‖z‖ + r * ξ + 1 := by nlinarith [hperp_bound η hη]
    refine hmono_cdf ?_
    have := hw₀_ge (z + r • ∑ i : Fin (m + 1), eπ (ξ, η) i • b i)
    dsimp [C₁]; nlinarith
  let g_ξ : ℝ → ℝ := fun ξ ↦ cdf (gaussianReal 0 1) (-c_w * (‖z‖ + r * ξ) - C₁)
  have hg_int : Integrable g_ξ (gaussianReal 0 1) :=
    Integrable.of_bound (continuous_cdf_gaussianReal_std.comp (by fun_prop)).aestronglyMeasurable 1
      (ae_of_all _ fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
  have hbasis_meas : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
      ∑ i : Fin (m + 1), eπ p i • b i) := by
    have hc : Continuous (fun y : Fin (m + 1) → ℝ ↦ ∑ i, y i • b i) := by fun_prop
    exact hc.measurable.comp eπ.measurable
  have hf_aesm : AEStronglyMeasurable
      (fun z₁ : EuclideanSpace ℝ (Fin (m + 1)) ↦ f (z + r • z₁))
      (Measure.map (fun p ↦ ∑ i, eπ p i • b i) ((gaussianReal 0 1).prod ν_perp)) := by
    rw [← hstd_eq]; exact (hf_cont.comp (by fun_prop)).aestronglyMeasurable
  have hint_flow : Integrable
      (fun p : ℝ × (Fin m → ℝ) ↦ f (z + r • ∑ i : Fin (m + 1), eπ p i • b i))
      ((gaussianReal 0 1).prod ν_perp) :=
    Integrable.of_bound
      ((hf_cont.comp (by fun_prop : Continuous fun z₁ ↦ z + r • z₁)).measurable.comp
        hbasis_meas).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hf_rng _).1]; exact (hf_rng _).2.le)
  have hint_g_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ g_ξ p.1 * 1)
      ((gaussianReal 0 1).prod ν_perp) := by
    have hc : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ g_ξ p.1 * 1) :=
      (continuous_cdf_gaussianReal_std.comp
        (by fun_prop : Continuous fun p : ℝ × (Fin m → ℝ) ↦
          -c_w * (‖z‖ + r * p.1) - C₁)).mul continuous_const
    exact Integrable.of_bound hc.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp only [g_ξ]; rw [mul_one, Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _)
  have hw_ge_prod : (∫ ξ in Set.Ioi (-‖z‖ / r), g_ξ ξ ∂(gaussianReal 0 1)) * p_d ≤
      gaussianHeatFlow f t z := by
    have hflow_eq : gaussianHeatFlow f t z =
        ∫ p, f (z + r • ∑ i : Fin (m + 1), eπ p i • b i)
          ∂((gaussianReal 0 1).prod ν_perp) := by
      rw [gaussianHeatFlow_def, hstd_eq]; exact integral_map hbasis_meas.aemeasurable hf_aesm
    rw [hflow_eq]
    calc (∫ ξ in Set.Ioi (-‖z‖ / r), g_ξ ξ ∂(gaussianReal 0 1)) * p_d
        = (∫ ξ in Set.Ioi (-‖z‖ / r), g_ξ ξ ∂(gaussianReal 0 1)) *
            ∫ _η in B_perp, (1 : ℝ) ∂ν_perp := by simp [p_d]
      _ = ∫ p in Set.Ioi (-‖z‖ / r) ×ˢ B_perp, g_ξ p.1 * 1
            ∂((gaussianReal 0 1).prod ν_perp) :=
          (setIntegral_prod_mul g_ξ (fun _ ↦ (1 : ℝ)) (Set.Ioi (-‖z‖ / r)) B_perp).symm
      _ ≤ ∫ p in Set.Ioi (-‖z‖ / r) ×ˢ B_perp,
            f (z + r • ∑ i : Fin (m + 1), eπ p i • b i) ∂((gaussianReal 0 1).prod ν_perp) :=
          setIntegral_mono_on hint_g_prod.integrableOn hint_flow.integrableOn
            (measurableSet_Ioi.prod hB_meas) fun p hp ↦ by simpa [g_ξ, mul_one] using hpt_bound p hp
      _ ≤ ∫ p, f (z + r • ∑ i : Fin (m + 1), eπ p i • b i) ∂((gaussianReal 0 1).prod ν_perp) :=
          setIntegral_le_integral hint_flow (ae_of_all _ fun _ ↦ (hf_rng _).1.le)
  have hsplit : (∫ ξ in Set.Iic (-‖z‖ / r), g_ξ ξ ∂(gaussianReal 0 1)) +
      ∫ ξ in Set.Ioi (-‖z‖ / r), g_ξ ξ ∂(gaussianReal 0 1) =
      ∫ ξ, g_ξ ξ ∂(gaussianReal 0 1) := by
    rw [← Set.compl_Iic]; exact integral_add_compl measurableSet_Iic hg_int
  have hint_all : ∫ ξ, g_ξ ξ ∂(gaussianReal 0 1) =
      gaussianQ ((c_w * ‖z‖ + C₁) / Real.sqrt (1 + c_w ^ 2 * r ^ 2)) := by
    have hrew : g_ξ = fun ξ ↦ cdf (gaussianReal 0 1) ((-c_w * ‖z‖ - C₁) - (c_w * r) * ξ) := by
      ext ξ; dsimp [g_ξ]; ring_nf
    rw [hrew, integral_cdf_gaussianReal_sub_mul, gaussianQ_eq_cdf_neg]
    congr 1; rw [mul_pow, ← neg_div]; ring_nf
  have hint_left : ∫ ξ in Set.Iic (-‖z‖ / r), g_ξ ξ ∂(gaussianReal 0 1) ≤ gaussianQ (‖z‖ / r) :=
    calc ∫ ξ in Set.Iic (-‖z‖ / r), g_ξ ξ ∂(gaussianReal 0 1)
        ≤ ∫ _ξ in Set.Iic (-‖z‖ / r), (1 : ℝ) ∂(gaussianReal 0 1) :=
          setIntegral_mono_on hg_int.integrableOn (integrable_const 1).integrableOn
            measurableSet_Iic fun ξ _ ↦ cdf_le_one _ _
      _ = (gaussianReal 0 1).real (Set.Iic (-‖z‖ / r)) := by simp
      _ = gaussianQ (‖z‖ / r) := by rw [← cdf_eq_real, neg_div, gaussianQ_eq_cdf_neg]
  have hdiff : gaussianQ ((c_w * ‖z‖ + C₁) / Real.sqrt (1 + c_w ^ 2 * r ^ 2)) -
      gaussianQ (‖z‖ / r) ≤ ∫ ξ in Set.Ioi (-‖z‖ / r), g_ξ ξ ∂(gaussianReal 0 1) := by
    linarith only [hsplit, hint_all, hint_left]
  calc p_d * (gaussianQ ((c_w * ‖z‖ + C₁) / Real.sqrt (1 + c_w ^ 2 * r ^ 2)) -
        gaussianQ (‖z‖ / r))
      = (gaussianQ ((c_w * ‖z‖ + C₁) / Real.sqrt (1 + c_w ^ 2 * r ^ 2)) -
        gaussianQ (‖z‖ / r)) * p_d := mul_comm _ _
    _ ≤ (∫ ξ in Set.Ioi (-‖z‖ / r), g_ξ ξ ∂(gaussianReal 0 1)) * p_d :=
        mul_le_mul_of_nonneg_right hdiff hp_d_nn
    _ ≤ gaussianHeatFlow f t z := hw_ge_prod

private lemma qFlow_lower_bound {d : ℕ} [NeZero d] {w₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw₀_cont : Continuous w₀) {C₀ c_w : ℝ} (hC₀ : 0 ≤ C₀) (hc_w : 0 < c_w)
    (hw₀_ge : ∀ y, -c_w * ‖y‖ - C₀ ≤ w₀ y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C₃ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : EuclideanSpace ℝ (Fin d),
      -(1 + δ) * (c_w / Real.sqrt (1 + c_w ^ 2 * (1 - t))) * ‖z‖ - C₃ ≤
        qFlow (cdf (gaussianReal 0 1) ∘ w₀) t z := by
  cases d with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := cdf (gaussianReal 0 1) ∘ w₀
    have hf_cont : Continuous f := continuous_cdf_gaussianReal_std.comp hw₀_cont
    have hf_rng : ∀ y, f y ∈ Set.Ioo 0 1 := fun y ↦
      ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (w₀ y),
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (w₀ y)⟩
    have hmono_q : MonotoneOn stdNormalQuantile (Set.Ioo 0 1) :=
      strictMonoOn_stdNormalQuantile.monotoneOn
    let ν_perp : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
    let I_perp : Set ℝ := Set.Icc (-(1 / (m + 1 : ℝ))) (1 / (m + 1 : ℝ))
    let B_perp : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ I_perp
    let p_d : ℝ := ν_perp.real B_perp
    have hp_d_pos : 0 < p_d := by
      have h1 : 0 < (gaussianReal 0 1).real I_perp :=
        TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
          (EReal.coe_lt_coe_iff.2 (neg_lt_self (by positivity : (0 : ℝ) < 1 / (m + 1 : ℝ))))
          (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self)
      have hprod : p_d = ((gaussianReal 0 1).real I_perp) ^ m := by
        simp only [p_d, measureReal_def, B_perp, ν_perp, Measure.pi_pi,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
      rw [hprod]; exact pow_pos h1 m
    have hp_d_le : p_d ≤ 1 := measureReal_le_one
    have hp_mem : p_d / 2 ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
    let C₁ : ℝ := C₀ + c_w
    have _hC₁_pos : 0 < C₁ := by dsimp [C₁]; linarith
    let S_c : ℝ := Real.sqrt (1 + c_w⁻¹ ^ 2)
    have hS_c_gt : 1 < S_c := Real.lt_sqrt_of_sq_lt
      (by rw [one_pow]; linarith [sq_pos_of_pos (inv_pos.mpr hc_w)])
    let γ₀ : ℝ := (1 + S_c) / 2
    have hγ₀_gt : 1 < γ₀ := by dsimp [γ₀]; linarith
    have hγ₀_lt : γ₀ < S_c := by dsimp [γ₀]; linarith
    obtain ⟨X₁, hX₁⟩ := eventually_atTop.1
      (eventually_gaussianQ_mul_le_of_one_lt hγ₀_gt (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨X₂, hX₂⟩ := eventually_atTop.1
      (eventually_stdNormalQuantile_mul_gaussianQ_ge hp_mem hδ)
    let X₀ : ℝ := max 1 (max X₁ X₂)
    let R₁ : ℝ := max 1 (max (X₀ * Real.sqrt (1 + c_w ^ 2) / c_w)
      (γ₀ * C₁ / ((S_c - γ₀) * c_w)))
    have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlarge : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ z : EuclideanSpace ℝ (Fin (m + 1)), R₁ ≤ ‖z‖ →
        -(1 + δ) * (c_w / Real.sqrt (1 + c_w ^ 2 * (1 - t))) * ‖z‖ - (1 + δ) * C₁ ≤
          qFlow f t z := by
      intro t ht z hz
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR₁_pos hz
      let r : ℝ := Real.sqrt (1 - t)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
      have hr_le : r ≤ 1 := Real.sqrt_le_one.mpr (by linarith [ht.1])
      have hr_sq : r ^ 2 = 1 - t := Real.sq_sqrt (sub_pos.mpr ht.2).le
      let Xtz : ℝ := (c_w * ‖z‖ + C₁) / Real.sqrt (1 + c_w ^ 2 * r ^ 2)
      have hr_sq_le : r ^ 2 ≤ 1 := by nlinarith [hr_pos, hr_le]
      have hden_le : Real.sqrt (1 + c_w ^ 2 * r ^ 2) ≤ Real.sqrt (1 + c_w ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c_w, hr_sq_le])
      have hden_ge : 1 ≤ Real.sqrt (1 + c_w ^ 2 * r ^ 2) :=
        Real.le_sqrt_of_sq_le (by rw [one_pow]; linarith [mul_nonneg (sq_nonneg c_w) (sq_nonneg r)])
      have hXtz_ge : X₀ ≤ Xtz := by
        have hR1 : X₀ * Real.sqrt (1 + c_w ^ 2) / c_w ≤ ‖z‖ :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hz
        have h1 : X₀ ≤ c_w * ‖z‖ / Real.sqrt (1 + c_w ^ 2) := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
          linarith [(div_le_iff₀ hc_w).mp hR1]
        exact h1.trans ((div_le_div_of_nonneg_right (by linarith)
          (Real.sqrt_pos.mpr (by positivity)).le).trans
          (div_le_div_of_nonneg_left (by positivity) (lt_of_lt_of_le zero_lt_one hden_ge) hden_le))
      have hratio_ge : γ₀ * Xtz ≤ ‖z‖ / r := by
        have hR2 : γ₀ * C₁ / ((S_c - γ₀) * c_w) ≤ ‖z‖ :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans hz
        have hlin : γ₀ * C₁ ≤ (S_c - γ₀) * c_w * ‖z‖ := by
          linarith [(div_le_iff₀ (mul_pos (sub_pos.mpr hγ₀_lt) hc_w)).mp hR2]
        have hnum : γ₀ * (c_w * ‖z‖ + C₁) ≤ S_c * (c_w * ‖z‖) := by nlinarith
        have hSc_le : S_c ≤ Real.sqrt (1 + (c_w * r)⁻¹ ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          have hinv_le : c_w⁻¹ ≤ (c_w * r)⁻¹ :=
            inv_anti₀ (mul_pos hc_w hr_pos) (mul_le_of_le_one_right hc_w.le hr_le)
          linarith [sq_le_sq₀ (inv_nonneg.mpr hc_w.le) (by positivity) |>.mpr hinv_le]
        calc γ₀ * Xtz = (γ₀ * (c_w * ‖z‖ + C₁)) / Real.sqrt (1 + c_w ^ 2 * r ^ 2) := by
              dsimp [Xtz]; ring
          _ ≤ (Real.sqrt (1 + (c_w * r)⁻¹ ^ 2) * (c_w * ‖z‖)) /
                Real.sqrt (1 + c_w ^ 2 * r ^ 2) :=
              div_le_div_of_nonneg_right
                (hnum.trans (mul_le_mul_of_nonneg_right hSc_le (by positivity)))
                (lt_of_lt_of_le zero_lt_one hden_ge).le
          _ = ‖z‖ / r := sqrt_one_add_inv_sq_mul_div hc_w hr_pos
      have hQ_le : gaussianQ (‖z‖ / r) ≤ (1 / 2) * gaussianQ Xtz :=
        (antitone_gaussianQ hratio_ge).trans (hX₁ Xtz (le_trans (le_trans (le_max_left _ _)
          (le_max_right _ _)) hXtz_ge))
      have hortho := qFlow_lower_bound_ortho hw₀_cont hc_w hw₀_ge ht hz_pos
      have hw_lb : (p_d / 2) * gaussianQ Xtz ≤ gaussianHeatFlow f t z :=
        (show (p_d / 2) * gaussianQ Xtz ≤ p_d * (gaussianQ Xtz - gaussianQ (‖z‖ / r)) by
          nlinarith [hp_d_pos, hQ_le]).trans hortho
      have hX_lb : -(1 + δ) * Xtz ≤ stdNormalQuantile ((p_d / 2) * gaussianQ Xtz) :=
        hX₂ Xtz ((le_max_right _ _).trans (le_max_right _ _) |>.trans hXtz_ge)
      have hq_lt : p_d / 2 * gaussianQ Xtz < 1 := by
        nlinarith [hp_mem.2, gaussianQ_pos Xtz, gaussianQ_lt_one Xtz]
      have hq_lb : -(1 + δ) * Xtz ≤ qFlow f t z := hX_lb.trans (hmono_q
        ⟨mul_pos hp_mem.1 (gaussianQ_pos _), hq_lt⟩
        ⟨gaussianHeatFlow_pos hf_cont hf_rng t z, gaussianHeatFlow_lt_one hf_cont hf_rng t z⟩
        hw_lb)
      have hC_div : (1 + δ) * C₁ / Real.sqrt (1 + c_w ^ 2 * (1 - t)) ≤ (1 + δ) * C₁ :=
        div_le_self (by positivity) (by rwa [← hr_sq])
      calc -(1 + δ) * (c_w / Real.sqrt (1 + c_w ^ 2 * (1 - t))) * ‖z‖ - (1 + δ) * C₁
          ≤ -(1 + δ) * (c_w / Real.sqrt (1 + c_w ^ 2 * r ^ 2)) * ‖z‖ -
              (1 + δ) * C₁ / Real.sqrt (1 + c_w ^ 2 * r ^ 2) := by
            rw [hr_sq]; linarith
        _ = -(1 + δ) * Xtz := by dsimp [Xtz]; ring
        _ ≤ qFlow f t z := hq_lb
    let K_box : Set (ℝ × EuclideanSpace ℝ (Fin (m + 1))) :=
      Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R₁
    have hK_cpct : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall 0 R₁)
    have hK_ne : K_box.Nonempty := ⟨(0, 0), ⟨left_mem_Icc.2 zero_le_one,
      Metric.mem_closedBall_self hR₁_pos.le⟩⟩
    obtain ⟨p₀, _, hp₀_min⟩ := hK_cpct.exists_isMinOn hK_ne
      ((continuousOn_qFlow hf_cont hf_rng).mono (Set.prod_mono_right (Set.subset_univ _)))
    refine ⟨max ((1 + δ) * C₁) (-qFlow f p₀.1 p₀.2), fun t ht z ↦ ?_⟩
    by_cases hz : R₁ ≤ ‖z‖
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · have hq1 : qFlow f 1 z = w₀ z := by
          simp only [qFlow, gaussianHeatFlow_one, f, Function.comp_apply,
            stdNormalQuantile_cdf_gaussianReal]
        rw [hq1]
        have h1 : -c_w * ‖z‖ - C₀ ≤ w₀ z := hw₀_ge z
        have h2 : c_w * ‖z‖ ≤ (1 + δ) * c_w * ‖z‖ := by
          nlinarith [mul_nonneg hc_w.le (norm_nonneg z)]
        have h3 : (1 + δ) * C₁ ≤ max ((1 + δ) * C₁) (-qFlow f p₀.1 p₀.2) := le_max_left _ _
        have h4 : C₀ ≤ (1 + δ) * C₁ := by dsimp [C₁]; nlinarith
        simp only [sub_self, mul_zero, add_zero, Real.sqrt_one, div_one]
        linarith
      · exact (le_trans (sub_le_sub_left (le_max_left _ _) _) (hlarge t ⟨ht.1, ht_lt⟩ z hz))
    · have hp_mem_box : (t, z) ∈ K_box := ⟨ht, by
        simpa [Metric.mem_closedBall, dist_zero_right] using (not_le.mp hz).le⟩
      have hmin : qFlow f p₀.1 p₀.2 ≤ qFlow f t z := hp₀_min hp_mem_box
      have hle1 : -max ((1 + δ) * C₁) (-qFlow f p₀.1 p₀.2) ≤ qFlow f p₀.1 p₀.2 := by
        linarith [le_max_right ((1 + δ) * C₁) (-qFlow f p₀.1 p₀.2)]
      have hle2 : -(1 + δ) * (c_w / Real.sqrt (1 + c_w ^ 2 * (1 - t))) * ‖z‖ ≤ 0 := by
        have : 0 ≤ (1 + δ) * (c_w / Real.sqrt (1 + c_w ^ 2 * (1 - t))) * ‖z‖ := by positivity
        linarith
      linarith

private lemma second_deriv_nonneg_of_global_min {φ φ' : ℝ → ℝ} {φ''₀ : ℝ}
    (hmin : ∀ r, φ 0 ≤ φ r) (hderiv : ∀ r ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt φ (φ' r) r)
    (hderiv2 : HasDerivAt φ' φ''₀ 0) (hcrit : φ' 0 = 0) : 0 ≤ φ''₀ := by
  by_contra hneg
  have hlt : φ''₀ < 0 := not_le.mp hneg
  have hlim := hderiv2.tendsto_slope_zero_right
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, h⁻¹ * (φ' h - φ' 0) < 0 := by
    have := hlim.eventually (Iio_mem_nhds hlt)
    refine this.mono fun h hh ↦ ?_
    simpa [smul_eq_mul] using hh
  obtain ⟨s, hs, h⟩ := Filter.eventually_iff_exists_mem.mp hev
  obtain ⟨b, hb_pos, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
  have hb : ∀ r ∈ Set.Ioo 0 b, r⁻¹ * (φ' r - φ' 0) < 0 := fun r hr ↦
    h r (hsub ⟨by simpa [Real.dist_eq, abs_of_pos hr.1] using hr.2, hr.1⟩)
  let δ : ℝ := min b 1 / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith [min_le_right b 1]
  have hδ_ltb : δ < b := by dsimp [δ]; linarith [min_le_left b 1]
  have hcont : ContinuousOn φ (Set.Icc 0 δ) := fun r hr ↦
    (hderiv r ⟨by linarith [hr.1], by linarith [hr.2]⟩).continuousAt.continuousWithinAt
  have hdiff : ∀ r ∈ Set.Ioo 0 δ, HasDerivAt φ (φ' r) r := fun r hr ↦
    hderiv r ⟨by linarith [hr.1], hr.2.trans hδ_lt1⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hδ_pos hcont hdiff
  have hc_neg : φ' c < 0 := by
    have hc_b : c ∈ Set.Ioo 0 b := ⟨hc.1, hc.2.trans hδ_ltb⟩
    have h1 := hb c hc_b
    rw [hcrit, sub_zero] at h1
    exact ((mul_neg_iff.mp h1).resolve_right fun ⟨h_inv, _⟩ ↦
      (inv_pos.mpr hc.1).not_ge h_inv.le).2
  have hle := hmin δ
  have h2 : φ δ - φ 0 = φ' c * (δ - 0) := by
    rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hδ_pos.ne')]
  nlinarith

private lemma borell_maximum_principle {d : ℕ} {u₀ v₀ w₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cont : Continuous u₀) (hv₀_cont : Continuous v₀) (hw₀_cont : Continuous w₀)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hterm : ∀ x y, t * u₀ x + (1 - t) * v₀ y ≤ w₀ (t • x + (1 - t) • y))
    (hcoer : ∀ C_b : ℝ, ∃ R_b > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∀ x y : EuclideanSpace ℝ (Fin d), R_b ≤ max ‖x‖ ‖y‖ →
        C_b ≤ qFlow (cdf (gaussianReal 0 1) ∘ w₀) s (t • x + (1 - t) • y) -
          t * qFlow (cdf (gaussianReal 0 1) ∘ u₀) s x -
          (1 - t) * qFlow (cdf (gaussianReal 0 1) ∘ v₀) s y) :
    0 ≤ qFlow (cdf (gaussianReal 0 1) ∘ w₀) 0 0 -
      t * qFlow (cdf (gaussianReal 0 1) ∘ u₀) 0 0 -
      (1 - t) * qFlow (cdf (gaussianReal 0 1) ∘ v₀) 0 0 := by
  let f_u : EuclideanSpace ℝ (Fin d) → ℝ := cdf (gaussianReal 0 1) ∘ u₀
  let f_v : EuclideanSpace ℝ (Fin d) → ℝ := cdf (gaussianReal 0 1) ∘ v₀
  let f_w : EuclideanSpace ℝ (Fin d) → ℝ := cdf (gaussianReal 0 1) ∘ w₀
  have hfu_cont : Continuous f_u := continuous_cdf_gaussianReal_std.comp hu₀_cont
  have hfv_cont : Continuous f_v := continuous_cdf_gaussianReal_std.comp hv₀_cont
  have hfw_cont : Continuous f_w := continuous_cdf_gaussianReal_std.comp hw₀_cont
  have hrng : ∀ (g₀ : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)),
      (cdf (gaussianReal 0 1) ∘ g₀) y ∈ Set.Ioo 0 1 := fun g₀ y ↦
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (g₀ y),
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero (g₀ y)⟩
  let C_fn : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun s x y ↦
    qFlow f_w s (t • x + (1 - t) • y) - t * qFlow f_u s x - (1 - t) * qFlow f_v s y
  have hC_one : ∀ x y, 0 ≤ C_fn 1 x y := fun x y ↦ by
    simp only [C_fn, qFlow, gaussianHeatFlow_one, f_u, f_v, f_w, Function.comp_apply,
      stdNormalQuantile_cdf_gaussianReal]
    linarith [hterm x y]
  have hkey : ∀ δ₀ > 0, 0 ≤ C_fn 0 0 0 + δ₀ := by
    intro δ₀ hδ₀
    by_contra hneg
    let F : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ C_fn p.1 p.2.1 p.2.2 + δ₀ * (1 - p.1)
    have hF_0 : F (0, 0, 0) < 0 := by
      have : C_fn 0 0 0 + δ₀ < 0 := not_le.mp hneg
      simpa [F] using this
    obtain ⟨R_b, hR_b, hcoer_b⟩ := hcoer 0
    let S_box : Set (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_b ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_b
    have hS_cpct : IsCompact S_box :=
      isCompact_Icc.prod ((isCompact_closedBall 0 R_b).prod (isCompact_closedBall 0 R_b))
    have hS_ne : S_box.Nonempty := ⟨(0, 0, 0), ⟨left_mem_Icc.2 zero_le_one,
      Metric.mem_closedBall_self hR_b.le, Metric.mem_closedBall_self hR_b.le⟩⟩
    have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
      let gW : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          ℝ × EuclideanSpace ℝ (Fin d) := fun p ↦ (p.1, t • p.2.1 + (1 - t) • p.2.2)
      let gU : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          ℝ × EuclideanSpace ℝ (Fin d) := fun p ↦ (p.1, p.2.1)
      let gV : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          ℝ × EuclideanSpace ℝ (Fin d) := fun p ↦ (p.1, p.2.2)
      have hgW : Continuous gW := by dsimp [gW]; fun_prop
      have hgU : Continuous gU := by dsimp [gU]; fun_prop
      have hgV : Continuous gV := by dsimp [gV]; fun_prop
      have hW : ContinuousOn (fun p ↦ qFlow f_w (gW p).1 (gW p).2) (Set.Icc 0 1 ×ˢ Set.univ) :=
        (continuousOn_qFlow hfw_cont (hrng w₀)).comp hgW.continuousOn
          fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩
      have hU : ContinuousOn (fun p ↦ qFlow f_u (gU p).1 (gU p).2) (Set.Icc 0 1 ×ˢ Set.univ) :=
        (continuousOn_qFlow hfu_cont (hrng u₀)).comp hgU.continuousOn
          fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩
      have hV : ContinuousOn (fun p ↦ qFlow f_v (gV p).1 (gV p).2) (Set.Icc 0 1 ×ˢ Set.univ) :=
        (continuousOn_qFlow hfv_cont (hrng v₀)).comp hgV.continuousOn
          fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩
      exact ((hW.sub (continuousOn_const.mul hU)).sub (continuousOn_const.mul hV)).add
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst))
    obtain ⟨⟨s, x, y⟩, hs_mem, hmin_box⟩ := hS_cpct.exists_isMinOn hS_ne
      (hF_cont.mono (Set.prod_mono_right (Set.subset_univ _)))
    have hmin_glob : ∀ s' ∈ Set.Icc (0 : ℝ) 1, ∀ x' y', F (s, x, y) ≤ F (s', x', y') := by
      intro s' hs' x' y'
      by_cases hxy : max ‖x'‖ ‖y'‖ ≤ R_b
      · have hx' : x' ∈ Metric.closedBall 0 R_b := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (le_max_left ‖x'‖ ‖y'‖).trans hxy
        have hy' : y' ∈ Metric.closedBall 0 R_b := by
          simpa [Metric.mem_closedBall, dist_zero_right] using (le_max_right ‖x'‖ ‖y'‖).trans hxy
        exact hmin_box ⟨hs', hx', hy'⟩
      · have h0_le : 0 ≤ F (s', x', y') := by
          have hc := hcoer_b s' hs' x' y' (not_le.mp hxy).le
          have hd : 0 ≤ δ₀ * (1 - s') := mul_nonneg hδ₀.le (sub_nonneg.mpr hs'.2)
          dsimp [F, C_fn]
          linarith
        have hF_neg : F (s, x, y) < 0 :=
          (hmin_box ⟨left_mem_Icc.2 zero_le_one, Metric.mem_closedBall_self hR_b.le,
            Metric.mem_closedBall_self hR_b.le⟩).trans_lt hF_0
        exact hF_neg.le.trans h0_le
    have hs_lt : s < 1 := by
      by_contra hge
      have hs1 : s = 1 := le_antisymm hs_mem.1.2 (not_lt.mp hge)
      have hF1 : 0 ≤ F (s, x, y) := by
        rw [hs1]; simpa [F] using hC_one x y
      have hF_neg : F (s, x, y) < 0 := (hmin_glob 0 (left_mem_Icc.2 zero_le_one) 0 0).trans_lt hF_0
      linarith
    have hs_ico : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs_mem.1.1, hs_lt⟩
    let z : EuclideanSpace ℝ (Fin d) := t • x + (1 - t) • y
    have htime_deriv : HasDerivAt (fun r ↦ F (r, x, y))
        (qFlowTimeDeriv f_w s z - t * qFlowTimeDeriv f_u s x -
          (1 - t) * qFlowTimeDeriv f_v s y - δ₀) s := by
      have hw := hasDerivAt_qFlow_time hfw_cont (hrng w₀) hs_lt z
      have hu := (hasDerivAt_qFlow_time hfu_cont (hrng u₀) hs_lt x).const_mul t
      have hv := (hasDerivAt_qFlow_time hfv_cont (hrng v₀) hs_lt y).const_mul (1 - t)
      have hd := ((hasDerivAt_id s).const_sub 1).const_mul δ₀
      exact (((hw.sub hu).sub hv).add hd).congr_deriv (by ring)
    have htime_nonneg : 0 ≤ qFlowTimeDeriv f_w s z - t * qFlowTimeDeriv f_u s x -
        (1 - t) * qFlowTimeDeriv f_v s y - δ₀ := by
      have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (F (s + h, x, y) - F (s, x, y))) (𝓝[>] 0)
          (𝓝 (qFlowTimeDeriv f_w s z - t * qFlowTimeDeriv f_u s x -
            (1 - t) * qFlowTimeDeriv f_v s y - δ₀)) := by
        simpa [smul_eq_mul] using htime_deriv.tendsto_slope_zero_right
      refine ge_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hs_lt)] with h hh
      exact mul_nonneg (inv_nonneg.mpr hh.1.le)
        (sub_nonneg.mpr (hmin_glob (s + h) ⟨by linarith [hs_mem.1.1, hh.1], by linarith [hh.2]⟩
          x y))
    have hx_crit : ∀ i : Fin d, qFlowCoordDeriv f_w i s z = qFlowCoordDeriv f_u i s x := fun i ↦ by
      let e := EuclideanSpace.single i (1 : ℝ)
      have hlin : HasDerivAt (fun r : ℝ ↦ t * r) t 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul t
      have hw0 := (hasDerivAt_qFlow_coord hfw_cont (hrng w₀) hs_lt z i 0).comp_of_eq 0 hlin
        (by simp)
      have hw1 : HasDerivAt ((fun r ↦ qFlow f_w s (z + r • e)) ∘ fun r ↦ t * r)
          (t * qFlowCoordDeriv f_w i s z) 0 :=
        hw0.congr_deriv (by simp only [zero_smul, add_zero, mul_comm])
      have hw : HasDerivAt (fun r : ℝ ↦ qFlow f_w s (t • (x + r • e) + (1 - t) • y))
          (t * qFlowCoordDeriv f_w i s z) 0 := by
        refine hw1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
        dsimp only [Function.comp_def]; congr 1; dsimp only [z]; module
      have hu : HasDerivAt (fun r : ℝ ↦ t * qFlow f_u s (x + r • e))
          (t * qFlowCoordDeriv f_u i s x) 0 := by
        simpa only [zero_smul, add_zero] using
          (hasDerivAt_qFlow_coord hfu_cont (hrng u₀) hs_lt x i 0).const_mul t
      have hderiv_x : HasDerivAt (fun r : ℝ ↦ F (s, x + r • e, y))
          (t * qFlowCoordDeriv f_w i s z - t * qFlowCoordDeriv f_u i s x) 0 :=
        HasDerivAt.congr_of_eventuallyEq
          (((hw.sub hu).sub_const ((1 - t) * qFlow f_v s y)).add_const (δ₀ * (1 - s)))
          (Eventually.of_forall fun _ ↦ rfl)
      have hisMin : IsLocalMin (fun r : ℝ ↦ F (s, x + r • e, y)) 0 :=
        Eventually.of_forall fun r ↦ by
          simpa only [zero_smul, add_zero] using hmin_glob s hs_mem.1 (x + r • e) y
      have hzero := hisMin.hasDerivAt_eq_zero hderiv_x
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        t * (qFlowCoordDeriv f_w i s z - qFlowCoordDeriv f_u i s x) = 0)).resolve_left ht.1.ne')
    have hy_crit : ∀ i : Fin d, qFlowCoordDeriv f_w i s z = qFlowCoordDeriv f_v i s y := fun i ↦ by
      let e := EuclideanSpace.single i (1 : ℝ)
      have hlin : HasDerivAt (fun r : ℝ ↦ (1 - t) * r) (1 - t) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 - t)
      have hw0 := (hasDerivAt_qFlow_coord hfw_cont (hrng w₀) hs_lt z i 0).comp_of_eq 0 hlin
        (by simp)
      have hw1 : HasDerivAt ((fun r ↦ qFlow f_w s (z + r • e)) ∘ fun r ↦ (1 - t) * r)
          ((1 - t) * qFlowCoordDeriv f_w i s z) 0 :=
        hw0.congr_deriv (by simp only [zero_smul, add_zero, mul_comm])
      have hw : HasDerivAt (fun r : ℝ ↦ qFlow f_w s (t • x + (1 - t) • (y + r • e)))
          ((1 - t) * qFlowCoordDeriv f_w i s z) 0 := by
        refine hw1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
        dsimp only [Function.comp_def]; congr 1; dsimp only [z]; module
      have hv : HasDerivAt (fun r : ℝ ↦ (1 - t) * qFlow f_v s (y + r • e))
          ((1 - t) * qFlowCoordDeriv f_v i s y) 0 := by
        simpa only [zero_smul, add_zero] using
          (hasDerivAt_qFlow_coord hfv_cont (hrng v₀) hs_lt y i 0).const_mul (1 - t)
      have hderiv_y : HasDerivAt (fun r : ℝ ↦ F (s, x, y + r • e))
          ((1 - t) * qFlowCoordDeriv f_w i s z - (1 - t) * qFlowCoordDeriv f_v i s y) 0 :=
        HasDerivAt.congr_of_eventuallyEq
          (((hw.sub_const (t * qFlow f_u s x)).sub hv).add_const (δ₀ * (1 - s)))
          (Eventually.of_forall fun _ ↦ rfl)
      have hisMin : IsLocalMin (fun r : ℝ ↦ F (s, x, y + r • e)) 0 :=
        Eventually.of_forall fun r ↦ by
          simpa only [zero_smul, add_zero] using hmin_glob s hs_mem.1 x (y + r • e)
      have hzero := hisMin.hasDerivAt_eq_zero hderiv_y
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        (1 - t) * (qFlowCoordDeriv f_w i s z - qFlowCoordDeriv f_v i s y) = 0)).resolve_left
        (sub_pos.mpr ht.2).ne')
    have hsec_nonneg : ∀ i : Fin d,
        0 ≤ qFlowCoordSecondDeriv f_w i s z - t * qFlowCoordSecondDeriv f_u i s x -
          (1 - t) * qFlowCoordSecondDeriv f_v i s y := by
      intro i
      let e := EuclideanSpace.single i (1 : ℝ)
      let φ : ℝ → ℝ := fun r ↦ F (s, x + r • e, y + r • e)
      let φ' : ℝ → ℝ := fun r ↦ qFlowCoordDeriv f_w i s (z + r • e) -
        t * qFlowCoordDeriv f_u i s (x + r • e) -
        (1 - t) * qFlowCoordDeriv f_v i s (y + r • e)
      have hφ_eq : ∀ r : ℝ, t • (x + r • e) + (1 - t) • (y + r • e) = z + r • e := fun r ↦ by
        simp only [z, smul_add, smul_smul]; module
      refine second_deriv_nonneg_of_global_min (φ := φ) (φ' := φ')
        (fun r ↦ by
          simpa only [φ, zero_smul, add_zero] using hmin_glob s hs_mem.1 (x + r • e) (y + r • e))
        (fun r _ ↦ ?_) ?_ ?_
      · have hw := hasDerivAt_qFlow_coord hfw_cont (hrng w₀) hs_lt z i r
        have hu := (hasDerivAt_qFlow_coord hfu_cont (hrng u₀) hs_lt x i r).const_mul t
        have hv := (hasDerivAt_qFlow_coord hfv_cont (hrng v₀) hs_lt y i r).const_mul (1 - t)
        refine (((hw.sub hu).sub hv).add_const (δ₀ * (1 - s))).congr_of_eventuallyEq
          (Eventually.of_forall fun r' ↦ by simp only [φ, F, C_fn, hφ_eq, e, Pi.sub_apply])
      · have hw2 := hasDerivAt_qFlowCoordDeriv_coord hfw_cont (hrng w₀) hs_lt z i
        have hu2 := (hasDerivAt_qFlowCoordDeriv_coord hfu_cont (hrng u₀) hs_lt x i).const_mul t
        have hv2 :=
          (hasDerivAt_qFlowCoordDeriv_coord hfv_cont (hrng v₀) hs_lt y i).const_mul (1 - t)
        exact (hw2.sub hu2).sub hv2
      · simp only [φ', zero_smul, add_zero, ← hx_crit i, ← hy_crit i]
        ring
    have hsum_sec : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin d,
        (qFlowCoordSecondDeriv f_w i s z - t * qFlowCoordSecondDeriv f_u i s x -
          (1 - t) * qFlowCoordSecondDeriv f_v i s y) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hsec_nonneg i)
    have hpde_w := qFlow_pde hfw_cont (hrng w₀) hs_ico z
    have hpde_u := qFlow_pde hfu_cont (hrng u₀) hs_ico x
    have hpde_v := qFlow_pde hfv_cont (hrng v₀) hs_ico y
    have hsum_grad_u : ∑ i : Fin d, qFlowCoordDeriv f_u i s x ^ 2 =
        ∑ i : Fin d, qFlowCoordDeriv f_w i s z ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hx_crit i]
    have hsum_grad_v : ∑ i : Fin d, qFlowCoordDeriv f_v i s y ^ 2 =
        ∑ i : Fin d, qFlowCoordDeriv f_w i s z ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hy_crit i]
    have hcomb : δ₀ ≤ (1 / 2 : ℝ) * C_fn s x y * ∑ i : Fin d, qFlowCoordDeriv f_w i s z ^ 2 := by
      let Gw : ℝ := ∑ i : Fin d, qFlowCoordDeriv f_w i s z ^ 2
      have hpde_w' : qFlowTimeDeriv f_w s z + (1 / 2 : ℝ) * ∑ i, qFlowCoordSecondDeriv f_w i s z =
          (1 / 2 : ℝ) * qFlow f_w s z * Gw := hpde_w
      have hpde_u' : qFlowTimeDeriv f_u s x + (1 / 2 : ℝ) * ∑ i, qFlowCoordSecondDeriv f_u i s x =
          (1 / 2 : ℝ) * qFlow f_u s x * Gw := by rw [hpde_u, hsum_grad_u]
      have hpde_v' : qFlowTimeDeriv f_v s y + (1 / 2 : ℝ) * ∑ i, qFlowCoordSecondDeriv f_v i s y =
          (1 / 2 : ℝ) * qFlow f_v s y * Gw := by rw [hpde_v, hsum_grad_v]
      have hpde_t_u := congrArg (t * ·) hpde_u'
      have hpde_t_v := congrArg ((1 - t) * ·) hpde_v'
      have hsum_eq : ∑ i : Fin d, (qFlowCoordSecondDeriv f_w i s z -
          t * qFlowCoordSecondDeriv f_u i s x - (1 - t) * qFlowCoordSecondDeriv f_v i s y) =
          (∑ i : Fin d, qFlowCoordSecondDeriv f_w i s z) -
          t * (∑ i : Fin d, qFlowCoordSecondDeriv f_u i s x) -
          (1 - t) * (∑ i : Fin d, qFlowCoordSecondDeriv f_v i s y) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum_eq] at hsum_sec
      change δ₀ ≤ (1 / 2 : ℝ) *
        (qFlow f_w s z - t * qFlow f_u s x - (1 - t) * qFlow f_v s y) * Gw
      linarith [htime_nonneg, hsum_sec, hpde_w', hpde_t_u, hpde_t_v]
    have hC_neg : C_fn s x y < 0 := by
      have hF_neg : F (s, x, y) < 0 := (hmin_glob 0 (left_mem_Icc.2 zero_le_one) 0 0).trans_lt hF_0
      have hd_nn : 0 ≤ δ₀ * (1 - s) := mul_nonneg hδ₀.le (sub_nonneg.mpr hs_lt.le)
      dsimp [F] at hF_neg
      linarith
    have hsq_nn : 0 ≤ ∑ i : Fin d, qFlowCoordDeriv f_w i s z ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    nlinarith
  have hle : ∀ δ₀ > 0, -C_fn 0 0 0 ≤ δ₀ := fun δ₀ hδ₀ ↦ by linarith [hkey δ₀ hδ₀]
  have h0_le : -C_fn 0 0 0 ≤ 0 := by
    by_contra hpos
    have hhalf := hle ((-C_fn 0 0 0) / 2) (by linarith [not_le.mp hpos])
    linarith [not_le.mp hpos]
  dsimp [C_fn, f_u, f_v, f_w] at h0_le
  simpa only [smul_zero, add_zero] using neg_nonpos.mp h0_le

private lemma tendsto_gaussianHeatFlow_distance_barrier {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) (hAne : A.Nonempty) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ gaussianHeatFlow
        (cdf (gaussianReal 0 1) ∘ fun y : EuclideanSpace ℝ (Fin d) ↦
          (n + 1 : ℝ) - (n + 1 : ℝ) ^ 2 * Metric.infDist y A - c * Real.sqrt (1 + ‖y‖ ^ 2)) 0 0)
      atTop (𝓝 ((stdGaussian (EuclideanSpace ℝ (Fin d))).real A)) := by
  let u₀ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y ↦
    (n + 1 : ℝ) - (n + 1 : ℝ) ^ 2 * Metric.infDist y A - c * Real.sqrt (1 + ‖y‖ ^ 2)
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hlim_pt : ∀ y : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ cdf (gaussianReal 0 1) (u₀ n y)) atTop
        (𝓝 (A.indicator (fun _ ↦ (1 : ℝ)) y)) := by
    intro y
    by_cases hy : y ∈ A
    · have hinf : Metric.infDist y A = 0 := Metric.infDist_zero_of_mem hy
      have hu_top : Tendsto (fun n : ℕ ↦ u₀ n y) atTop atTop := by
        simp only [u₀, hinf, mul_zero, sub_zero]
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
          tendsto_const_nhds
      have hcdf_top : Tendsto (cdf (gaussianReal 0 1)) atTop (𝓝 1) := by
        have hq : Tendsto (fun s : ℝ ↦ 1 - gaussianQ s) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_gaussianQ_atTop
        simpa [gaussianQ_eq_one_sub_cdf] using hq
      rw [Set.indicator_of_mem hy]
      exact hcdf_top.comp hu_top
    · have hpos : 0 < Metric.infDist y A := (hA.isClosed.notMem_iff_infDist_pos hAne).mp hy
      have hu_bot : Tendsto (fun n : ℕ ↦ u₀ n y) atTop atBot := by
        rw [tendsto_atBot]
        intro B_lim
        let C_y : ℝ := max (-B_lim) 0 + |c| * Real.sqrt (1 + ‖y‖ ^ 2)
        have _hC_y : 0 ≤ C_y := by dsimp [C_y]; positivity
        obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / Metric.infDist y A) C_y)
        refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
        have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hM1 : 2 / Metric.infDist y A < (n : ℝ) + 1 := by
          linarith [le_max_left (2 / Metric.infDist y A) C_y]
        have hM2 : C_y < (n : ℝ) + 1 := by
          linarith [le_max_right (2 / Metric.infDist y A) C_y]
        have hdM : 2 < ((n : ℝ) + 1) * Metric.infDist y A := (div_lt_iff₀ hpos).mp hM1
        have hquad : 2 * ((n : ℝ) + 1) < ((n : ℝ) + 1) ^ 2 * Metric.infDist y A := by
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hc_le : -c * Real.sqrt (1 + ‖y‖ ^ 2) ≤ |c| * Real.sqrt (1 + ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (neg_le_abs c) (Real.sqrt_nonneg _)
        dsimp [u₀, C_y] at *
        linarith [le_max_left (-B_lim) 0]
      have hcdf_bot : Tendsto (cdf (gaussianReal 0 1)) atBot (𝓝 0) := by
        have hq : Tendsto (fun s : ℝ ↦ 1 - gaussianQ s) atBot (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_gaussianQ_atBot
        simpa [gaussianQ_eq_one_sub_cdf] using hq
      rw [Set.indicator_of_notMem hy]
      exact hcdf_bot.comp hu_bot
  have hdom := tendsto_integral_of_dominated_convergence (μ := γ) (fun _ ↦ (1 : ℝ))
    (fun n ↦ (continuous_cdf_gaussianReal_std.comp (by
      dsimp [u₀]; fun_prop : Continuous (u₀ n))).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ ae_of_all _ fun y ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
    (ae_of_all _ hlim_pt)
  have hgoal : (fun n : ℕ ↦ gaussianHeatFlow (cdf (gaussianReal 0 1) ∘ u₀ n) 0 0) =
      fun n ↦ ∫ y, cdf (gaussianReal 0 1) (u₀ n y) ∂γ := by
    ext n; simp [gaussianHeatFlow_zero, γ]
  rw [hgoal]
  simpa [measureReal_def, integral_indicator hA.measurableSet] using hdom

/-- **Compact-set Ehrhard–Borell inequality (`EReal`)**: for nonempty compact sets `A, B` in
`EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) and `t ∈ Set.Icc 0 1`,
`(t : EReal) * Φ⁻¹(γ(A)) + ((1 - t : ℝ) : EReal) * Φ⁻¹(γ(B)) ≤ Φ⁻¹(γ(t • A + (1 - t) • B))`. -/
theorem stdGaussian_ehrhard_compact {d : ℕ} [NeZero d]
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) (hAne : A.Nonempty)
    (hB : IsCompact B) (hBne : B.Nonempty) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (t : EReal) * stdNormalQuantileEReal ((stdGaussian (EuclideanSpace ℝ (Fin d))).real A) +
        ((1 - t : ℝ) : EReal) *
          stdNormalQuantileEReal ((stdGaussian (EuclideanSpace ℝ (Fin d))).real B) ≤
      stdNormalQuantileEReal
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).real (t • A + (1 - t) • B)) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [Set.zero_smul_set hAne]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · simp [Set.zero_smul_set hBne]
  have ht_ioo : t ∈ Set.Ioo 0 1 := ⟨ht0, ht1⟩
  by_cases hA0 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real A = 0
  · rw [hA0, stdNormalQuantileEReal_zero, EReal.coe_mul_bot_of_pos ht0, EReal.bot_add]
    exact bot_le
  by_cases hB0 : (stdGaussian (EuclideanSpace ℝ (Fin d))).real B = 0
  · rw [hB0, stdNormalQuantileEReal_zero, EReal.coe_mul_bot_of_pos (sub_pos.mpr ht1),
      add_comm, EReal.bot_add]
    exact bot_le
  have hA_mem : γ.real A ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0), stdGaussian_compact_lt_one hA⟩
  have hB_mem : γ.real B ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0), stdGaussian_compact_lt_one hB⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := t • A + (1 - t) • B
  have hK_cpct : IsCompact K := (hA.smul t).add (hB.smul (1 - t))
  have hK_ne : K.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    exact ⟨t • a + (1 - t) • b, Set.add_mem_add (Set.smul_mem_smul_set ha)
      (Set.smul_mem_smul_set hb)⟩
  obtain ⟨Ra, hRa⟩ := hA.isBounded.subset_closedBall 0
  obtain ⟨Rb, hRb⟩ := hB.isBounded.subset_closedBall 0
  let R : ℝ := max 1 (max Ra Rb)
  have _hR_ge : 1 ≤ R := le_max_left _ _
  have hAR : ∀ a ∈ A, ‖a‖ ≤ R := fun a ha ↦ by
    have ha' : ‖a‖ ≤ Ra := by simpa [Metric.mem_closedBall, dist_zero_right] using hRa ha
    exact ha'.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hBR : ∀ b ∈ B, ‖b‖ ≤ R := fun b hb ↦ by
    have hb' : ‖b‖ ≤ Rb := by simpa [Metric.mem_closedBall, dist_zero_right] using hRb hb
    exact hb'.trans ((le_max_right _ _).trans (le_max_right _ _))
  have hKR : ∀ k ∈ K, ‖k‖ ≤ R := by
    rintro k ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    calc ‖t • a + (1 - t) • b‖ ≤ ‖t • a‖ + ‖(1 - t) • b‖ := norm_add_le _ _
      _ = t * ‖a‖ + (1 - t) * ‖b‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le,
            Real.norm_of_nonneg (sub_pos.mpr ht1).le]
      _ ≤ t * R + (1 - t) * R :=
          add_le_add (mul_le_mul_of_nonneg_left (hAR a ha) ht0.le)
            (mul_le_mul_of_nonneg_left (hBR b hb) (sub_pos.mpr ht1).le)
      _ = R := by ring
  let u₀ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦
    (n + 1 : ℝ) - (n + 1 : ℝ) ^ 2 * Metric.infDist x A - 1 * Real.sqrt (1 + ‖x‖ ^ 2)
  let v₀ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n y ↦
    (n + 1 : ℝ) - (n + 1 : ℝ) ^ 2 * Metric.infDist y B - 1 * Real.sqrt (1 + ‖y‖ ^ 2)
  let w₀ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n z ↦
    (n + 1 : ℝ) - (n + 1 : ℝ) ^ 2 * Metric.infDist z K - (1 / 2 : ℝ) * Real.sqrt (1 + ‖z‖ ^ 2)
  have hM_ineq : ∀ n : ℕ,
      t * qFlow (cdf (gaussianReal 0 1) ∘ u₀ n) 0 0 +
        (1 - t) * qFlow (cdf (gaussianReal 0 1) ∘ v₀ n) 0 0 ≤
      qFlow (cdf (gaussianReal 0 1) ∘ w₀ n) 0 0 := by
    intro n
    let M : ℝ := (n + 1 : ℝ)
    have _hM : 1 ≤ M := by dsimp [M]; linarith
    let c_u : ℝ := M ^ 2 + 1
    let c_w : ℝ := M ^ 2 + 1 / 2
    have hcu_pos : 0 < c_u := by positivity
    have hcw_pos : 0 < c_w := by positivity
    have hu_cont : Continuous (u₀ n) := by dsimp [u₀]; fun_prop
    have hv_cont : Continuous (v₀ n) := by dsimp [v₀]; fun_prop
    have hw_cont : Continuous (w₀ n) := by dsimp [w₀]; fun_prop
    have hterm : ∀ x y, t * u₀ n x + (1 - t) * v₀ n y ≤ w₀ n (t • x + (1 - t) • y) := by
      intro x y
      obtain ⟨a, ha, hda⟩ := hA.exists_infDist_eq_dist hAne x
      obtain ⟨b, hb, hdb⟩ := hB.exists_infDist_eq_dist hBne y
      have hkab : t • a + (1 - t) • b ∈ K :=
        Set.add_mem_add (Set.smul_mem_smul_set ha) (Set.smul_mem_smul_set hb)
      have htri_comb : ∀ u v : EuclideanSpace ℝ (Fin d),
          ‖t • u + (1 - t) • v‖ ≤ t * ‖u‖ + (1 - t) * ‖v‖ := fun u v ↦
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le,
            Real.norm_of_nonneg (sub_pos.mpr ht1).le])
      have hinf_le : Metric.infDist (t • x + (1 - t) • y) K ≤
          t * Metric.infDist x A + (1 - t) * Metric.infDist y B := by
        calc Metric.infDist (t • x + (1 - t) • y) K
            ≤ ‖t • (x - a) + (1 - t) • (y - b)‖ := by
              refine (Metric.infDist_le_dist_of_mem hkab).trans_eq ?_
              rw [dist_eq_norm]; congr 1; module
          _ ≤ t * Metric.infDist x A + (1 - t) * Metric.infDist y B := by
              simpa [← dist_eq_norm, hda, hdb] using htri_comb (x - a) (y - b)
      have hsqrt_le : Real.sqrt (1 + ‖t • x + (1 - t) • y‖ ^ 2) ≤
          t * Real.sqrt (1 + ‖x‖ ^ 2) + (1 - t) * Real.sqrt (1 + ‖y‖ ^ 2) := by
        have hprod_sqrt : 1 + ‖x‖ * ‖y‖ ≤
            Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have h1 := sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (htri_comb x y)
        have h2 : (t * Real.sqrt (1 + ‖x‖ ^ 2) + (1 - t) * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 =
            t ^ 2 * (1 + ‖x‖ ^ 2) + (1 - t) ^ 2 * (1 + ‖y‖ ^ 2) +
              2 * t * (1 - t) * (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) := by
          rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          ring
        nlinarith [mul_pos ht0 (sub_pos.mpr ht1)]
      have hhalf : (1 / 2 : ℝ) * Real.sqrt (1 + ‖t • x + (1 - t) • y‖ ^ 2) ≤
          Real.sqrt (1 + ‖t • x + (1 - t) • y‖ ^ 2) := by
        linarith [Real.sqrt_nonneg (1 + ‖t • x + (1 - t) • y‖ ^ 2)]
      dsimp only [u₀, v₀, w₀]
      nlinarith [sq_nonneg M]
    have h_ub : ∀ (S : Set (EuclideanSpace ℝ (Fin d))), IsCompact S → S.Nonempty →
        (∀ a ∈ S, ‖a‖ ≤ R) → ∀ y,
          M - M ^ 2 * Metric.infDist y S - 1 * Real.sqrt (1 + ‖y‖ ^ 2) ≤
            (M + M ^ 2 * R) - c_u * ‖y‖ := fun S hSc hSne hSR y ↦ by
      obtain ⟨a, ha, hda⟩ := hSc.exists_infDist_eq_dist hSne y
      have hinf : ‖y‖ - R ≤ Metric.infDist y S := by
        have := norm_sub_norm_le y a
        rw [← dist_eq_norm, ← hda] at this
        linarith [hSR a ha]
      have hsq : ‖y‖ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      dsimp only [c_u]
      nlinarith [sq_nonneg M]
    have hu_ub : ∀ y, u₀ n y ≤ (M + M ^ 2 * R) - c_u * ‖y‖ := h_ub A hA hAne hAR
    have hv_ub : ∀ y, v₀ n y ≤ (M + M ^ 2 * R) - c_u * ‖y‖ := h_ub B hB hBne hBR
    have hw_lb : ∀ y, -c_w * ‖y‖ - (M ^ 2 * R + 1 / 2) ≤ w₀ n y := fun y ↦ by
      obtain ⟨k₀, hk₀⟩ := hK_ne
      have hinf : Metric.infDist y K ≤ ‖y‖ + R :=
        (Metric.infDist_le_dist_of_mem hk₀).trans
          ((dist_eq_norm y k₀ ▸ norm_sub_le y k₀).trans (add_le_add_right (hKR k₀ hk₀) ‖y‖))
      have hsq : Real.sqrt (1 + ‖y‖ ^ 2) ≤ ‖y‖ + 1 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg y]⟩
      dsimp only [w₀, M, c_w]
      nlinarith [sq_nonneg (n + 1 : ℝ)]
    have hid_gap : ∀ s : ℝ, 0 ≤ s →
        c_u / Real.sqrt (1 + c_u ^ 2 * s) - c_w / Real.sqrt (1 + c_w ^ 2 * s) =
          (c_u ^ 2 - c_w ^ 2) /
            (Real.sqrt (1 + c_u ^ 2 * s) * Real.sqrt (1 + c_w ^ 2 * s) *
              (c_u * Real.sqrt (1 + c_w ^ 2 * s) + c_w * Real.sqrt (1 + c_u ^ 2 * s))) := by
      intro s hs
      let Au := Real.sqrt (1 + c_u ^ 2 * s)
      let Aw := Real.sqrt (1 + c_w ^ 2 * s)
      have hAu_pos : 0 < Au :=
        Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) hs))
      have hAw_pos : 0 < Aw :=
        Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) hs))
      have hdiff : (c_u * Aw - c_w * Au) * (c_u * Aw + c_w * Au) = c_u ^ 2 - c_w ^ 2 := by
        have : Au ^ 2 = 1 + c_u ^ 2 * s :=
          Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hs))
        have : Aw ^ 2 = 1 + c_w ^ 2 * s :=
          Real.sq_sqrt (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) hs))
        nlinarith
      change c_u / Au - c_w / Aw = (c_u ^ 2 - c_w ^ 2) / (Au * Aw * (c_u * Aw + c_w * Au))
      rw [div_sub_div _ _ hAu_pos.ne' hAw_pos.ne', ← hdiff]
      field_simp [hAu_pos.ne', hAw_pos.ne']
    let η_M : ℝ := c_u / Real.sqrt (1 + c_u ^ 2) - c_w / Real.sqrt (1 + c_w ^ 2)
    have hη_M : 0 < η_M := by
      have hid1 := hid_gap 1 zero_le_one
      simp only [mul_one] at hid1
      dsimp [η_M]
      rw [hid1]
      exact div_pos (by dsimp [c_u, c_w]; nlinarith) (by positivity)
    have hgap : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        η_M ≤ c_u / Real.sqrt (1 + c_u ^ 2 * s) - c_w / Real.sqrt (1 + c_w ^ 2 * s) := by
      intro s hs
      have hid1 := hid_gap 1 zero_le_one
      simp only [mul_one] at hid1
      dsimp [η_M]
      rw [hid_gap s hs.1, hid1]
      have hAu_le : Real.sqrt (1 + c_u ^ 2 * s) ≤ Real.sqrt (1 + c_u ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c_u, hs.2])
      have hAw_le : Real.sqrt (1 + c_w ^ 2 * s) ≤ Real.sqrt (1 + c_w ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg c_w, hs.2])
      have hAu_pos : 0 < Real.sqrt (1 + c_u ^ 2 * s) :=
        Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) hs.1))
      have hAw_pos : 0 < Real.sqrt (1 + c_w ^ 2 * s) :=
        Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg _) hs.1))
      refine div_le_div_of_nonneg_left (by dsimp [c_u, c_w]; nlinarith) (by positivity) ?_
      gcongr
    let δ : ℝ := η_M / (2 * c_w)
    have hδ : 0 < δ := by positivity
    obtain ⟨C₃, hC₃⟩ := qFlow_lower_bound hw_cont (by positivity : 0 ≤ M ^ 2 * R + 1 / 2) hcw_pos
      hw_lb hδ
    have hcoer : ∀ C_b : ℝ, ∃ R_b > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∀ x y : EuclideanSpace ℝ (Fin d), R_b ≤ max ‖x‖ ‖y‖ →
          C_b ≤ qFlow (cdf (gaussianReal 0 1) ∘ w₀ n) s (t • x + (1 - t) • y) -
            t * qFlow (cdf (gaussianReal 0 1) ∘ u₀ n) s x -
            (1 - t) * qFlow (cdf (gaussianReal 0 1) ∘ v₀ n) s y := by
      intro C_b
      let t_min : ℝ := min t (1 - t)
      have _ht_min : 0 < t_min := lt_min ht0 (sub_pos.mpr ht1)
      let C_const : ℝ := M + M ^ 2 * R + C₃
      let R_b : ℝ := max 1 ((C_b + C_const) / ((η_M / 2) * t_min))
      refine ⟨R_b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs x y hxy ↦ ?_⟩
      have hu_s := qFlow_upper_bound hu_cont (by positivity : 0 ≤ M + M ^ 2 * R) hcu_pos hu_ub hs x
      have hv_s := qFlow_upper_bound hv_cont (by positivity : 0 ≤ M + M ^ 2 * R) hcu_pos hv_ub hs y
      have hw_s := hC₃ s hs (t • x + (1 - t) • y)
      have h1ms : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
      have hgap_s := hgap (1 - s) h1ms
      have hden_w : 1 ≤ Real.sqrt (1 + c_w ^ 2 * (1 - s)) :=
        Real.le_sqrt_of_sq_le (by rw [one_pow]; linarith [mul_nonneg (sq_nonneg c_w) h1ms.1])
      have hδ_le : δ * (c_w / Real.sqrt (1 + c_w ^ 2 * (1 - s))) ≤ η_M / 2 :=
        (mul_le_mul_of_nonneg_left (div_le_self hcw_pos.le hden_w) hδ.le).trans_eq
          (by dsimp [δ]; field_simp [hcw_pos.ne'])
      have hcoeff : η_M / 2 ≤ c_u / Real.sqrt (1 + c_u ^ 2 * (1 - s)) -
          (1 + δ) * (c_w / Real.sqrt (1 + c_w ^ 2 * (1 - s))) := by linarith
      have htri : ‖t • x + (1 - t) • y‖ ≤ t * ‖x‖ + (1 - t) * ‖y‖ :=
        (norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0.le,
            Real.norm_of_nonneg (sub_pos.mpr ht1).le])
      have hsum_norm : t_min * max ‖x‖ ‖y‖ ≤ t * ‖x‖ + (1 - t) * ‖y‖ := by
        rcases le_total ‖x‖ ‖y‖ with h | h
        · rw [max_eq_right h, ← zero_add (t_min * ‖y‖)]
          exact add_le_add (by positivity)
            (mul_le_mul_of_nonneg_right (min_le_right t (1 - t)) (norm_nonneg y))
        · rw [max_eq_left h, ← add_zero (t_min * ‖x‖)]
          exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left t (1 - t)) (norm_nonneg x))
            (by positivity)
      have hRb_le : C_b + C_const ≤ (η_M / 2) * (t_min * max ‖x‖ ‖y‖) := by
        linarith [(div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans hxy)]
      let k_u : ℝ := c_u / Real.sqrt (1 + c_u ^ 2 * (1 - s))
      let k_w : ℝ := (1 + δ) * (c_w / Real.sqrt (1 + c_w ^ 2 * (1 - s)))
      have hkw_nn : 0 ≤ k_w := by positivity
      have hw_comb : -k_w * (t * ‖x‖ + (1 - t) * ‖y‖) ≤ -k_w * ‖t • x + (1 - t) • y‖ := by
        linarith [mul_le_mul_of_nonneg_left htri hkw_nn]
      have hcu_comb : (η_M / 2) * (t_min * max ‖x‖ ‖y‖) ≤
          (k_u - k_w) * (t * ‖x‖ + (1 - t) * ‖y‖) :=
        (mul_le_mul_of_nonneg_left hsum_norm (by positivity)).trans
          (mul_le_mul_of_nonneg_right hcoeff (by positivity))
      have hu_t : t * qFlow (cdf (gaussianReal 0 1) ∘ u₀ n) s x ≤
          t * (M + M ^ 2 * R - k_u * ‖x‖) := mul_le_mul_of_nonneg_left hu_s ht0.le
      have hv_t : (1 - t) * qFlow (cdf (gaussianReal 0 1) ∘ v₀ n) s y ≤
          (1 - t) * (M + M ^ 2 * R - k_u * ‖y‖) :=
        mul_le_mul_of_nonneg_left hv_s (sub_pos.mpr ht1).le
      have hw_s' : -k_w * ‖t • x + (1 - t) • y‖ - C₃ ≤
          qFlow (cdf (gaussianReal 0 1) ∘ w₀ n) s (t • x + (1 - t) • y) := by
        simpa only [k_w, neg_mul] using hw_s
      have hC_def' : C_const = M + M ^ 2 * R + C₃ := rfl
      linarith [hRb_le, hcu_comb, hw_comb, hu_t, hv_t, hw_s', hC_def']
    linarith [borell_maximum_principle hu_cont hv_cont hw_cont ht_ioo hterm hcoer]
  have hlim_u := tendsto_gaussianHeatFlow_distance_barrier hA hAne 1
  have hlim_v := tendsto_gaussianHeatFlow_distance_barrier hB hBne 1
  have hlim_w := tendsto_gaussianHeatFlow_distance_barrier hK_cpct hK_ne (1 / 2)
  have hq_u : Tendsto (fun n ↦ qFlow (cdf (gaussianReal 0 1) ∘ u₀ n) 0 0) atTop
      (𝓝 (stdNormalQuantile (γ.real A))) :=
    (continuousOn_stdNormalQuantile_Ioo.continuousAt
      (Ioo_mem_nhds hA_mem.1 hA_mem.2)).tendsto.comp hlim_u
  have hq_v : Tendsto (fun n ↦ qFlow (cdf (gaussianReal 0 1) ∘ v₀ n) 0 0) atTop
      (𝓝 (stdNormalQuantile (γ.real B))) :=
    (continuousOn_stdNormalQuantile_Ioo.continuousAt
      (Ioo_mem_nhds hB_mem.1 hB_mem.2)).tendsto.comp hlim_v
  have hq_lhs : Tendsto (fun n ↦
      t * qFlow (cdf (gaussianReal 0 1) ∘ u₀ n) 0 0 +
        (1 - t) * qFlow (cdf (gaussianReal 0 1) ∘ v₀ n) 0 0) atTop
      (𝓝 (t * stdNormalQuantile (γ.real A) + (1 - t) * stdNormalQuantile (γ.real B))) :=
    (tendsto_const_nhds.mul hq_u).add (tendsto_const_nhds.mul hq_v)
  have hK_pos : 0 < γ.real K := by
    by_contra hK0
    have hK_eq : γ.real K = 0 := le_antisymm (not_lt.mp hK0) measureReal_nonneg
    rw [hK_eq] at hlim_w
    have hlim_nhdsGT : Tendsto (fun n ↦
        gaussianHeatFlow (cdf (gaussianReal 0 1) ∘ w₀ n) 0 0) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim_w, Eventually.of_forall fun n ↦
        gaussianHeatFlow_pos (continuous_cdf_gaussianReal_std.comp (by dsimp [w₀]; fun_prop))
          (fun _ ↦ ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
            TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩) 0 0⟩
    have hbot : Tendsto (fun n ↦ qFlow (cdf (gaussianReal 0 1) ∘ w₀ n) 0 0) atTop atBot :=
      tendsto_stdNormalQuantile_nhdsGT_zero.comp hlim_nhdsGT
    obtain ⟨M_l, hM_l⟩ := eventually_atTop.1
      (hq_lhs.eventually (Ioi_mem_nhds (sub_lt_self _ zero_lt_one)))
    obtain ⟨M_r, hM_r⟩ := eventually_atTop.1
      (hbot.eventually (Iio_mem_atBot (t * stdNormalQuantile (γ.real A) +
        (1 - t) * stdNormalQuantile (γ.real B) - 1)))
    have h1 := hM_l (max M_l M_r) (le_max_left _ _)
    have h2 := hM_r (max M_l M_r) (le_max_right _ _)
    have h3 := hM_ineq (max M_l M_r)
    linarith
  have hK_mem : γ.real K ∈ Set.Ioo 0 1 := ⟨hK_pos, stdGaussian_compact_lt_one hK_cpct⟩
  have hq_w : Tendsto (fun n ↦ qFlow (cdf (gaussianReal 0 1) ∘ w₀ n) 0 0) atTop
      (𝓝 (stdNormalQuantile (γ.real K))) :=
    (continuousOn_stdNormalQuantile_Ioo.continuousAt
      (Ioo_mem_nhds hK_mem.1 hK_mem.2)).tendsto.comp hlim_w
  have hreal : t * stdNormalQuantile (γ.real A) + (1 - t) * stdNormalQuantile (γ.real B) ≤
      stdNormalQuantile (γ.real K) :=
    le_of_tendsto_of_tendsto hq_lhs hq_w (Eventually.of_forall hM_ineq)
  rw [stdNormalQuantileEReal_of_mem_Ioo hA_mem, stdNormalQuantileEReal_of_mem_Ioo hB_mem,
    stdNormalQuantileEReal_of_mem_Ioo hK_mem]
  exact_mod_cast hreal

/-- **Real-valued compact-set Ehrhard–Borell inequality**: for compact sets `A, B` of positive
standard Gaussian measure in `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) and `t ∈ Set.Icc 0 1`,
`t * Φ⁻¹(γ(A)) + (1 - t) * Φ⁻¹(γ(B)) ≤ Φ⁻¹(γ(t • A + (1 - t) • B))`. -/
theorem stdGaussian_ehrhard_compact_real {d : ℕ} [NeZero d]
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) (hA_pos : 0 <
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real A)
    (hB : IsCompact B) (hB_pos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin d))).real B)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t * stdNormalQuantile ((stdGaussian (EuclideanSpace ℝ (Fin d))).real A) +
        (1 - t) * stdNormalQuantile ((stdGaussian (EuclideanSpace ℝ (Fin d))).real B) ≤
      stdNormalQuantile ((stdGaussian (EuclideanSpace ℝ (Fin d))).real (t • A + (1 - t) • B)) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hne : ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, 0 < γ.real S → S.Nonempty := fun hS ↦
    nonempty_of_measure_ne_zero (μ := γ) fun h ↦ by simp [measureReal_def, h] at hS
  have hA_mem : γ.real A ∈ Set.Ioo 0 1 := ⟨hA_pos, stdGaussian_compact_lt_one hA⟩
  have hB_mem : γ.real B ∈ Set.Ioo 0 1 := ⟨hB_pos, stdGaussian_compact_lt_one hB⟩
  have hE := stdGaussian_ehrhard_compact hA (hne hA_pos) hB (hne hB_pos) ht
  rw [stdNormalQuantileEReal_of_mem_Ioo hA_mem, stdNormalQuantileEReal_of_mem_Ioo hB_mem] at hE
  have hK_lt : γ.real (t • A + (1 - t) • B) < 1 :=
    stdGaussian_compact_lt_one ((hA.smul t).add (hB.smul (1 - t)))
  have hK_pos : 0 < γ.real (t • A + (1 - t) • B) := by
    by_contra h0
    rw [le_antisymm (not_lt.mp h0) measureReal_nonneg, stdNormalQuantileEReal_zero] at hE
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp only [EReal.coe_zero, zero_mul, sub_zero, EReal.coe_one, one_mul, zero_add] at hE
      exact not_le.mpr (EReal.bot_lt_coe _) hE
    rcases eq_or_lt_of_le ht.2 with rfl | _ht1
    · simp only [EReal.coe_one, one_mul, sub_self, EReal.coe_zero, zero_mul, add_zero] at hE
      exact not_le.mpr (EReal.bot_lt_coe _) hE
    exact not_le.mpr (EReal.bot_lt_coe _)
      (by simpa only [← EReal.coe_mul, ← EReal.coe_add] using hE)
  rw [stdNormalQuantileEReal_of_mem_Ioo ⟨hK_pos, hK_lt⟩] at hE
  exact_mod_cast hE

end BorellMaximumPrinciple

end PaperLib.ProbabilityTheory
