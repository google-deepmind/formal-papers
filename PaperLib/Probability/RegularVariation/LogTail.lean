module

public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Logarithmic Product-Tail Asymptotics for Regularly Varying Laws

This module establishes the logarithmic-factor product-tail asymptotic for regularly varying
distributions with identical index $\alpha > 0$ (Cline 1986, Theorem 4 in the $\beta = \gamma = 0$
pure power-law tail regime), its independent random-variable specializations, and unit Pareto
non-vacuity and sharpness witnesses. For the resulting $(m \log m)^{1/\alpha}$ symmetric
$\alpha$-stable central limit theorem on $\mathbb{R}$, see
`PaperLib.Probability.CentralLimitTheorem.LogStableCLT`.

## Main declarations

- **Measure-level logarithmic product tail**:
  `MeasureTheory.Measure.tendsto_rpow_div_log_map_mul_Ioi`: for finite Borel measures
  $\mu, \nu$ on $\mathbb{R}$ with $\nu((-\infty, 0)) = 0$ and
  $r^\alpha \mu((r, \infty)) \to c_1$, $r^\alpha \nu((r, \infty)) \to c_2$ ($\alpha > 0$),
  $(r^\alpha / \log r)\,((\mu \otimes \nu) \circ ((x, y) \mapsto x y)^{-1})((r, \infty)) \to
  c_1 c_2 \alpha$.
- **Random-variable product-tail specializations**:
  `ProbabilityTheory.IndepFun.tendsto_rpow_div_log_mul_gt` (one a.s. nonnegative factor),
  `ProbabilityTheory.IndepFun.tendsto_rpow_div_log_abs_mul_gt` (two-sided modulus tails), and
  `ProbabilityTheory.IndepFun.tendsto_rpow_div_log_signed_mul_gt` (signed upper tail with
  balance constants $(c_1^+, c_1^-)$ and $(c_2^+, c_2^-)$).
- **Unit Pareto non-vacuity and sharpness witnesses**:
  `MeasureTheory.Measure.tendsto_div_log_map_mul_Ioi_paretoMeasure_one`,
  `ProbabilityTheory.IndepFun.tendsto_div_log_mul_gt_paretoMeasure_one`, and
  `MeasureTheory.Measure.not_tendsto_mul_map_mul_Ioi_paretoMeasure_one` showing that the
  logarithmic factor $\log r$ cannot be omitted for products of unit Pareto laws.

## References

* Stefano Favaro, Sandra Fortini, Stefano Peluchetti, *Large-width asymptotics for ReLU neural
  networks with $\alpha$-Stable initializations*, arXiv:2206.08065 (2022) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-! ### 1. Measure-Level Logarithmic Product Tail -/

private lemma measurable_measureReal_Ioi (μ : Measure ℝ) :
    Measurable (fun x : ℝ ↦ μ.real (Set.Ioi x)) :=
  ENNReal.measurable_toReal.comp
    (Antitone.measurable fun _ _ hxy ↦ measure_mono (Set.Ioi_subset_Ioi hxy))

private lemma ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio 0 by ext x; simp]
  exact h0

private lemma integrable_measureReal_Ioi_div (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (r : ℝ) :
    Integrable (fun y : ℝ ↦ μ.real (Set.Ioi (r / y))) ν := by
  refine Integrable.of_bound
    ((measurable_measureReal_Ioi μ).comp
      (measurable_const.div measurable_id)).aestronglyMeasurable
    (μ.real Set.univ) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

private lemma map_mul_measureReal_Ioi_eq_setIntegral_Ioi (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hν0 : ν (Set.Iio 0) = 0)
    {r : ℝ} (hr : 0 ≤ r) :
    ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r) =
      ∫ y in Set.Ioi (0 : ℝ), μ.real (Set.Ioi (r / y)) ∂ν := by
  have hs : MeasurableSet {p : ℝ × ℝ | r < p.1 * p.2} :=
    measurableSet_lt measurable_const continuous_mul.measurable
  have hmap : ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) (Set.Ioi r) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (μ.real (Set.Ioi (r / y))) ∂ν := by
    rw [Measure.map_apply continuous_mul.measurable measurableSet_Ioi]
    change (μ.prod ν) {p : ℝ × ℝ | r < p.1 * p.2} = _
    rw [Measure.prod_apply_symm hs, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ((ae_nonneg_of_measure_Iio_zero hν0).mono fun y hy ↦ ?_)
    rcases hy.eq_or_lt with rfl | hy_pos
    · have hemp : (fun x : ℝ ↦ (x, (0 : ℝ))) ⁻¹' {p : ℝ × ℝ | r < p.1 * p.2} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_zero, Set.mem_empty_iff_false,
          iff_false, not_lt]
        exact hr
      dsimp only
      rw [hemp, measure_empty, Set.indicator_of_notMem (Set.notMem_Ioi.mpr le_rfl)]
    · have hpre : (fun x : ℝ ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | r < p.1 * p.2} = Set.Ioi (r / y) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioi]
        exact (div_lt_iff₀ hy_pos).symm
      dsimp only
      rw [hpre, Set.indicator_of_mem hy_pos, ofReal_measureReal]
  have hofReal := ofReal_integral_eq_lintegral_ofReal
    ((integrable_measureReal_Ioi_div μ ν r).integrableOn (s := Set.Ioi 0))
    (ae_of_all _ fun _ ↦ measureReal_nonneg)
  rw [measureReal_def, hmap, ← hofReal,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg)]

private lemma setIntegral_rpow_Ioo_eq (ν : Measure ℝ) [IsFiniteMeasure ν]
    {α A B : ℝ} (hα : 0 < α) (hA : 0 < A) (_hAB : A < B) :
    ∫ y in Set.Ioo A B, y ^ α ∂ν =
      A ^ α * ν.real (Set.Ioo A B) +
        ∫ t in Set.Ioo A B, α * t ^ (α - 1) * (ν.real (Set.Ioi t) - ν.real (Set.Ici B)) := by
  let S : Set ℝ := Set.Ioo A B
  let νS : Measure ℝ := ν.restrict S
  let vS : Measure ℝ := volume.restrict S
  have hvol_fin : volume S < ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  let _ : Fact (volume S < ⊤) := ⟨hvol_fin⟩
  let _ : IsFiniteMeasure νS := inferInstance
  let _ : IsFiniteMeasure vS := inferInstance
  let K : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then α * p.2 ^ (α - 1) else 0
  have hK_meas : Measurable K :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
      (measurable_const.mul (measurable_snd.pow_const _)) measurable_const
  let M : ℝ := α * max (A ^ (α - 1)) (B ^ (α - 1))
  have hK_int : Integrable K (νS.prod vS) := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable M ?_
    have hae : ∀ᵐ p ∂(νS.prod vS), p.2 ∈ S :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
    refine hae.mono fun ⟨y, t⟩ ht ↦ ?_
    dsimp only [K]
    split_ifs with hty
    · rw [Real.norm_of_nonneg (mul_nonneg hα.le (Real.rpow_nonneg (hA.trans ht.1).le _))]
      refine mul_le_mul_of_nonneg_left ?_ hα.le
      rcases le_total 0 (α - 1) with h1 | h1
      · exact (Real.rpow_le_rpow (hA.trans ht.1).le ht.2.le h1).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hA ht.1.le h1).trans (le_max_left _ _)
    · rw [norm_zero]
      exact mul_nonneg hα.le (le_trans (Real.rpow_nonneg hA.le _) (le_max_left _ _))
  have hfub := integral_prod_symm K hK_int
  rw [integral_prod K hK_int] at hfub
  have hLHS : ∫ y, (∫ t, K (y, t) ∂vS) ∂νS =
      ∫ y in S, y ^ α ∂ν - A ^ α * ν.real S := by
    have hinner : ∀ᵐ y ∂νS, ∫ t, K (y, t) ∂vS = y ^ α - A ^ α := by
      refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_
      have hset : S ∩ Set.Iio y = Set.Ioo A y := by
        ext t
        simp only [S, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans hy.2⟩, h3⟩⟩
      have hind : ∫ t, K (y, t) ∂vS = ∫ t in Set.Ioo A y, α * t ^ (α - 1) := by
        have hcongr : (fun t : ℝ ↦ K (y, t)) =
            (Set.Iio y).indicator (fun t ↦ α * t ^ (α - 1)) := by
          ext t
          simp [K, Set.indicator_apply]
        rw [hcongr, integral_indicator measurableSet_Iio]
        dsimp only [vS]
        rw [Measure.restrict_restrict measurableSet_Iio, Set.inter_comm (Set.Iio y) S, hset]
      have hzero : (0 : ℝ) ∉ Set.uIcc A y := by
        rw [Set.uIcc_of_le hy.1.le]
        exact fun h0 ↦ (hA.trans_le h0.1).ne' rfl
      rw [hind, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.1.le,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, hzero⟩)]
      have hαne : α ≠ 0 := hα.ne'
      field_simp [hαne]
      simp [sub_add_cancel]
    have hpow_int : Integrable (fun y : ℝ ↦ y ^ α) νS := by
      refine Integrable.of_bound ((measurable_id.pow_const α).aestronglyMeasurable) (B ^ α) ?_
      refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hA.trans hy.1).le α)]
      exact Real.rpow_le_rpow (hA.trans hy.1).le hy.2.le hα.le
    rw [integral_congr_ae hinner, integral_sub hpow_int (integrable_const _), integral_const,
      smul_eq_mul, mul_comm (νS.real Set.univ), measureReal_restrict_apply_univ]
  have hRHS : ∫ t, (∫ y, K (y, t) ∂νS) ∂vS =
      ∫ t in S, α * t ^ (α - 1) * (ν.real (Set.Ioi t) - ν.real (Set.Ici B)) := by
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    have hcongr : (fun y : ℝ ↦ K (y, t)) = (Set.Ioi t).indicator (fun _ ↦ α * t ^ (α - 1)) := by
      ext y
      simp [K, Set.indicator_apply]
    dsimp only
    rw [hcongr, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    rw [measureReal_restrict_apply measurableSet_Ioi, Set.inter_comm (Set.Ioi t) S,
      show S ∩ Set.Ioi t = Set.Ioi t \ Set.Ici B by
        ext y
        simp only [S, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi, Set.mem_sdiff, Set.mem_Ici,
          not_le]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ht.1.trans h1, h2⟩, h1⟩⟩,
      measureReal_sdiff (Set.Ici_subset_Ioi.mpr ht.2) measurableSet_Ici]
  linarith only [hfub, hLHS, hRHS]

/-- **Cline (1986), Theorem 4 ($\beta = \gamma = 0$) at the measure level**:
if $\mu, \nu$ are finite Borel measures on $\mathbb{R}$ with $\nu((-\infty, 0)) = 0$ (in
particular, measures supported on $[0, \infty)$) satisfying $r^\alpha \mu((r, \infty)) \to c_1$
and $r^\alpha \nu((r, \infty)) \to c_2$ for some $\alpha > 0$, then the multiplicative
convolution $(\mu \otimes \nu) \circ ((x, y) \mapsto x y)^{-1}$ satisfies
$(r^\alpha / \log r)\,((\mu \otimes \nu) \circ ((x, y) \mapsto x y)^{-1})((r, \infty)) \to
c_1 c_2 \alpha$ as $r \to +\infty$. -/
theorem tendsto_rpow_div_log_map_mul_Ioi
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) {α c₁ c₂ : ℝ} (hα : 0 < α)
    (hμ : Tendsto (fun r : ℝ ↦ r ^ α * μ.real (Set.Ioi r)) atTop (𝓝 c₁))
    (hν : Tendsto (fun r : ℝ ↦ r ^ α * ν.real (Set.Ioi r)) atTop (𝓝 c₂)) :
    Tendsto
      (fun r : ℝ ↦
        (r ^ α / Real.log r) *
          ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r))
      atTop (𝓝 (c₁ * c₂ * α)) := by
  have hc₁ : 0 ≤ c₁ := ge_of_tendsto hμ <|
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ mul_nonneg (Real.rpow_nonneg hr.le α)
      measureReal_nonneg
  have hc₂ : 0 ≤ c₂ := ge_of_tendsto hν <|
    (eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ mul_nonneg (Real.rpow_nonneg hr.le α)
      measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hcont_hi : ContinuousAt (fun e : ℝ ↦ (c₁ + e) * (c₂ + e) * α) 0 := by fun_prop
  have hcont_lo : ContinuousAt (fun e : ℝ ↦ max 0 (c₁ - e) * max 0 (c₂ - e) * α) 0 := by fun_prop
  have hlim_lo : max 0 (c₁ - 0) * max 0 (c₂ - 0) * α = c₁ * c₂ * α := by
    simp [max_eq_right hc₁, max_eq_right hc₂]
  obtain ⟨ε₁, hε₁, hbd_hi⟩ := Metric.tendsto_nhds_nhds.mp hcont_hi (δ / 2) (half_pos hδ)
  obtain ⟨ε₂, hε₂, hbd_lo⟩ := Metric.tendsto_nhds_nhds.mp hcont_lo (δ / 2) (half_pos hδ)
  let ε : ℝ := min (ε₁ / 2) (ε₂ / 2)
  have hε : 0 < ε := lt_min (half_pos hε₁) (half_pos hε₂)
  have hhi_lt : (c₁ + ε) * (c₂ + ε) * α < c₁ * c₂ * α + δ / 2 := by
    have hd := hbd_hi (show dist ε 0 < ε₁ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁))
    dsimp only at hd
    rw [Real.dist_eq, add_zero, add_zero, abs_lt] at hd
    linarith only [hd.2]
  have hlo_gt : c₁ * c₂ * α - δ / 2 < max 0 (c₁ - ε) * max 0 (c₂ - ε) * α := by
    have hd := hbd_lo (show dist ε 0 < ε₂ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₂))
    dsimp only at hd
    rw [hlim_lo, Real.dist_eq, abs_lt] at hd
    linarith only [hd.1]
  obtain ⟨A₁, hA₁⟩ := eventually_atTop.mp (hμ.eventually (Metric.ball_mem_nhds c₁ hε))
  obtain ⟨A₂, hA₂⟩ := eventually_atTop.mp (hν.eventually (Metric.ball_mem_nhds c₂ hε))
  let A : ℝ := max (max A₁ A₂) 2
  have hA2 : 2 ≤ A := le_max_right _ _
  have hA1 : 1 < A := by linarith only [hA2]
  have hA_pos : 0 < A := by linarith only [hA2]
  have hμ_band : ∀ t ≥ A,
      max 0 (c₁ - ε) ≤ t ^ α * μ.real (Set.Ioi t) ∧
        t ^ α * μ.real (Set.Ioi t) ≤ c₁ + ε := fun t ht ↦ by
    have hd := hA₁ t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨max_le (mul_nonneg (Real.rpow_nonneg (hA_pos.trans_le ht).le α) measureReal_nonneg)
      (by linarith only [hd.1]), by linarith only [hd.2]⟩
  have hν_band : ∀ t ≥ A,
      max 0 (c₂ - ε) ≤ t ^ α * ν.real (Set.Ioi t) ∧
        t ^ α * ν.real (Set.Ioi t) ≤ c₂ + ε := fun t ht ↦ by
    have hd := hA₂ t ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨max_le (mul_nonneg (Real.rpow_nonneg (hA_pos.trans_le ht).le α) measureReal_nonneg)
      (by linarith only [hd.1]), by linarith only [hd.2]⟩
  let c₁hi : ℝ := c₁ + ε
  let c₂hi : ℝ := c₂ + ε
  let c₁lo : ℝ := max 0 (c₁ - ε)
  let c₂lo : ℝ := max 0 (c₂ - ε)
  have hc₁hi_nn : 0 ≤ c₁hi := add_nonneg hc₁ hε.le
  have hc₂hi_nn : 0 ≤ c₂hi := add_nonneg hc₂ hε.le
  have hc₁lo_nn : 0 ≤ c₁lo := le_max_left _ _
  have hc₂lo_nn : 0 ≤ c₂lo := le_max_left _ _
  let K_hi : ℝ :=
    c₁hi * A ^ α * ν.real Set.univ + μ.real Set.univ * c₂hi * (2 * A) ^ α +
      c₁hi * A ^ α * ν.real Set.univ
  let K_lo : ℝ := c₁lo * c₂hi * (2 : ℝ) ^ α
  let hiFn : ℝ → ℝ := fun r ↦
    c₁hi * c₂hi * α * ((Real.log r - 2 * Real.log A) / Real.log r) + K_hi / Real.log r
  let loFn : ℝ → ℝ := fun r ↦
    c₁lo * c₂lo * α * ((Real.log r - 2 * Real.log A) / Real.log r) - K_lo / Real.log r
  have hlog_ratio : Tendsto (fun r : ℝ ↦ (Real.log r - 2 * Real.log A) / Real.log r)
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun r : ℝ ↦ 1 - 2 * Real.log A / Real.log r) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    rw [sub_zero] at hsub
    refine hsub.congr' ((Real.tendsto_log_atTop.eventually_gt_atTop 0).mono fun r hr ↦ ?_)
    field_simp [hr.ne']
  have hhi_tendsto : Tendsto hiFn atTop (𝓝 (c₁hi * c₂hi * α)) := by
    simpa [hiFn] using
      (tendsto_const_nhds.mul hlog_ratio).add
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hlo_tendsto : Tendsto loFn atTop (𝓝 (c₁lo * c₂lo * α)) := by
    simpa [loFn] using
      (tendsto_const_nhds.mul hlog_ratio).sub
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop (2 * A ^ 2),
    hhi_tendsto.eventually (eventually_lt_nhds (by linarith only [hhi_lt, hδ] :
      c₁hi * c₂hi * α < c₁ * c₂ * α + δ)),
    hlo_tendsto.eventually (eventually_gt_nhds (by linarith only [hlo_gt, hδ] :
      c₁ * c₂ * α - δ < c₁lo * c₂lo * α))]
    with r hr hhi_r hlo_r
  have hr_pos : 0 < r := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * A ^ 2) hr.le
  have hr_gt_one : 1 < r := by
    have h1_lt : (1 : ℝ) < 2 * A ^ 2 := by nlinarith only [hA2]
    exact h1_lt.trans hr
  have hlog_pos : 0 < Real.log r := Real.log_pos hr_gt_one
  have hr_div_2A : A < r / (2 * A) := (lt_div_iff₀ (by positivity)).mpr <| by
    calc A * (2 * A) = 2 * A ^ 2 := by ring
      _ < r := hr
  have hr_div_A : A < r / A :=
    hr_div_2A.trans (div_lt_div_of_pos_left hr_pos hA_pos (lt_two_mul_self hA_pos))
  have hI_split : ∫ y in Set.Ioi (0 : ℝ), μ.real (Set.Ioi (r / y)) ∂ν =
      (∫ y in Set.Ioc 0 A, μ.real (Set.Ioi (r / y)) ∂ν) +
        (∫ y in Set.Ioo A (r / A), μ.real (Set.Ioi (r / y)) ∂ν) +
        (∫ y in Set.Ici (r / A), μ.real (Set.Ioi (r / y)) ∂ν) := by
    have hint := integrable_measureReal_Ioi_div μ ν r
    have hdisj1 : Disjoint (Set.Ioc 0 A) (Set.Ioo A (r / A)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
    have hdisj2 : Disjoint (Set.Ioc 0 A ∪ Set.Ioo A (r / A)) (Set.Ici (r / A)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases h1 with h1 | h1
        · exact (hr_div_A.trans_le h2).not_ge h1.2
        · exact h1.2.not_ge h2
    have hunion : Set.Ioi (0 : ℝ) = (Set.Ioc 0 A ∪ Set.Ioo A (r / A)) ∪ Set.Ici (r / A) := by
      ext y
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc, Set.mem_Ioo, Set.mem_Ici]
      constructor
      · intro hy
        rcases le_or_gt y A with hyA | hyA
        · exact Or.inl (Or.inl ⟨hy, hyA⟩)
        · rcases lt_or_ge y (r / A) with hyr | hyr
          · exact Or.inl (Or.inr ⟨hyA, hyr⟩)
          · exact Or.inr hyr
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | hy)
        · exact hy
        · exact hA_pos.trans hy
        · exact (hA_pos.trans hr_div_A).trans_le hy
    rw [hunion, setIntegral_union hdisj2 measurableSet_Ici hint.integrableOn hint.integrableOn,
      setIntegral_union hdisj1 measurableSet_Ioo hint.integrableOn hint.integrableOn]
  have hpart1_le : r ^ α * ∫ y in Set.Ioc 0 A, μ.real (Set.Ioi (r / y)) ∂ν ≤
      c₁hi * A ^ α * ν.real Set.univ := by
    rw [← integral_const_mul]
    have hmono : ∫ y in Set.Ioc 0 A, r ^ α * μ.real (Set.Ioi (r / y)) ∂ν ≤
        ∫ _ in Set.Ioc 0 A, c₁hi * A ^ α ∂ν := by
      refine setIntegral_mono_on ((integrable_measureReal_Ioi_div μ ν r).const_mul _).integrableOn
        (integrable_const _).integrableOn measurableSet_Ioc fun y hy ↦ ?_
      have hry_ge : A ≤ r / y :=
        hr_div_A.le.trans (div_le_div_of_nonneg_left hr_pos.le hy.1 hy.2)
      have hbd := (hμ_band (r / y) hry_ge).2
      rw [Real.div_rpow hr_pos.le hy.1.le, div_mul_eq_mul_div,
        div_le_iff₀ (Real.rpow_pos_of_pos hy.1 α)] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.1.le hy.2 hα.le) hc₁hi_nn)
    refine hmono.trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) (by positivity)
  have hν_tail : r ^ α * ν.real (Set.Ici (r / A)) ≤ c₂hi * (2 * A) ^ α := by
    have hsub : Set.Ici (r / A) ⊆ Set.Ioi (r / (2 * A)) := fun y hy ↦
      lt_of_lt_of_le (div_lt_div_of_pos_left hr_pos hA_pos (lt_two_mul_self hA_pos)) hy
    have hbd := (hν_band (r / (2 * A)) hr_div_2A.le).2
    rw [Real.div_rpow hr_pos.le (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) α)] at hbd
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub)
      (Real.rpow_nonneg hr_pos.le α)).trans hbd
  have hpart3_le : r ^ α * ∫ y in Set.Ici (r / A), μ.real (Set.Ioi (r / y)) ∂ν ≤
      μ.real Set.univ * c₂hi * (2 * A) ^ α := by
    have hmono : ∫ y in Set.Ici (r / A), μ.real (Set.Ioi (r / y)) ∂ν ≤
        μ.real Set.univ * ν.real (Set.Ici (r / A)) := by
      have h : ∫ y in Set.Ici (r / A), μ.real (Set.Ioi (r / y)) ∂ν ≤
          ∫ _ in Set.Ici (r / A), μ.real Set.univ ∂ν :=
        setIntegral_mono_on (integrable_measureReal_Ioi_div μ ν r).integrableOn
          (integrable_const (μ.real Set.univ)).integrableOn measurableSet_Ici fun _ _ ↦
            measureReal_mono (Set.subset_univ _)
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h
      exact h
    calc r ^ α * ∫ y in Set.Ici (r / A), μ.real (Set.Ioi (r / y)) ∂ν
        ≤ r ^ α * (μ.real Set.univ * ν.real (Set.Ici (r / A))) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hr_pos.le α)
      _ = μ.real Set.univ * (r ^ α * ν.real (Set.Ici (r / A))) := by ring
      _ ≤ μ.real Set.univ * (c₂hi * (2 * A) ^ α) :=
          mul_le_mul_of_nonneg_left hν_tail measureReal_nonneg
      _ = μ.real Set.univ * c₂hi * (2 * A) ^ α := by ring
  have hpow_int : IntegrableOn (fun y : ℝ ↦ y ^ α) (Set.Ioo A (r / A)) ν := by
    refine (integrable_const ((r / A) ^ α)).integrableOn.mono'
      (measurable_id.pow_const α).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hA_pos.trans hy.1).le α)]
    exact Real.rpow_le_rpow (hA_pos.trans hy.1).le hy.2.le hα.le
  have hpart2_band :
      c₁lo * ∫ y in Set.Ioo A (r / A), y ^ α ∂ν ≤
          r ^ α * ∫ y in Set.Ioo A (r / A), μ.real (Set.Ioi (r / y)) ∂ν ∧
        r ^ α * ∫ y in Set.Ioo A (r / A), μ.real (Set.Ioi (r / y)) ∂ν ≤
          c₁hi * ∫ y in Set.Ioo A (r / A), y ^ α ∂ν := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine ⟨setIntegral_mono_on (hpow_int.const_mul _)
      ((integrable_measureReal_Ioi_div μ ν r).const_mul _).integrableOn measurableSet_Ioo
      fun y hy ↦ ?_,
      setIntegral_mono_on ((integrable_measureReal_Ioi_div μ ν r).const_mul _).integrableOn
      (hpow_int.const_mul _) measurableSet_Ioo fun y hy ↦ ?_⟩
    · have hy_pos : 0 < y := hA_pos.trans hy.1
      have hry_ge : A ≤ r / y := (le_div_iff₀ hy_pos).mpr ((mul_le_mul_of_nonneg_left hy.2.le
        hA_pos.le).trans_eq (mul_div_cancel₀ r hA_pos.ne'))
      have hbd := (hμ_band (r / y) hry_ge).1
      rw [Real.div_rpow hr_pos.le hy_pos.le, div_mul_eq_mul_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hy_pos α)] at hbd
      exact hbd
    · have hy_pos : 0 < y := hA_pos.trans hy.1
      have hry_ge : A ≤ r / y := (le_div_iff₀ hy_pos).mpr ((mul_le_mul_of_nonneg_left hy.2.le
        hA_pos.le).trans_eq (mul_div_cancel₀ r hA_pos.ne'))
      have hbd := (hμ_band (r / y) hry_ge).2
      rw [Real.div_rpow hr_pos.le hy_pos.le, div_mul_eq_mul_div,
        div_le_iff₀ (Real.rpow_pos_of_pos hy_pos α)] at hbd
      exact hbd
  have hzero_Icc : (0 : ℝ) ∉ Set.uIcc A (r / A) := by
    rw [Set.uIcc_of_le hr_div_A.le]
    exact fun h0 ↦ (hA_pos.trans_le h0.1).ne' rfl
  have hlog_int : ∫ t in Set.Ioo A (r / A), t⁻¹ = Real.log r - 2 * Real.log A := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_div_A.le,
      integral_inv hzero_Icc, Real.log_div (div_ne_zero hr_pos.ne' hA_pos.ne') hA_pos.ne',
      Real.log_div hr_pos.ne' hA_pos.ne']
    ring
  have hfub := setIntegral_rpow_Ioo_eq ν hα hA_pos hr_div_A
  have hint_diff :
      IntegrableOn
        (fun t : ℝ ↦ α * t ^ (α - 1) * (ν.real (Set.Ioi t) - ν.real (Set.Ici (r / A))))
        (Set.Ioo A (r / A)) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ α * t ^ (α - 1)) (Set.Icc A (r / A)) :=
      continuousOn_const.mul
        (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hA_pos.trans_le ht.1).ne')
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC A ⟨le_rfl, hr_div_A.le⟩)
    refine (integrableOn_const (C := C * (2 * ν.real Set.univ))
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono' ?_ ?_
    · exact ((measurable_const.mul (measurable_id.pow_const _)).mul
        ((measurable_measureReal_Ioi ν).sub measurable_const)).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hC t ⟨ht.1.le, ht.2.le⟩) ?_ (abs_nonneg _) hC_nn
      refine (abs_sub _ _).trans ?_
      have hm1 := measureReal_mono (μ := ν) (Set.subset_univ (Set.Ioi t))
      have hm2 := measureReal_mono (μ := ν) (Set.subset_univ (Set.Ici (r / A)))
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
      linarith only [hm1, hm2]
  have hmain_int_hi :
      ∫ t in Set.Ioo A (r / A), α * t ^ (α - 1) * (ν.real (Set.Ioi t) - ν.real (Set.Ici (r / A))) ≤
        c₂hi * α * (Real.log r - 2 * Real.log A) := by
    have hint2 : IntegrableOn (fun t : ℝ ↦ (c₂hi * α) * t⁻¹) (Set.Ioo A (r / A)) volume :=
      ((intervalIntegrable_inv_iff.mpr (Or.inr hzero_Icc)).const_mul
        (c₂hi * α)).1.mono_set Set.Ioo_subset_Ioc_self
    calc ∫ t in Set.Ioo A (r / A),
          α * t ^ (α - 1) * (ν.real (Set.Ioi t) - ν.real (Set.Ici (r / A)))
        ≤ ∫ t in Set.Ioo A (r / A), (c₂hi * α) * t⁻¹ := by
          refine setIntegral_mono_on hint_diff hint2 measurableSet_Ioo fun t ht ↦ ?_
          have ht_pos : 0 < t := hA_pos.trans ht.1
          have hsub_le : ν.real (Set.Ioi t) - ν.real (Set.Ici (r / A)) ≤ c₂hi * t ^ (-α) := by
            have h1 := (hν_band t ht.1.le).2
            rw [← le_div_iff₀' (Real.rpow_pos_of_pos ht_pos α), div_eq_mul_inv,
              ← Real.rpow_neg ht_pos.le] at h1
            exact (sub_le_self _ measureReal_nonneg).trans h1
          calc α * t ^ (α - 1) * (ν.real (Set.Ioi t) - ν.real (Set.Ici (r / A)))
              ≤ α * t ^ (α - 1) * (c₂hi * t ^ (-α)) :=
                mul_le_mul_of_nonneg_left hsub_le
                  (mul_nonneg hα.le (Real.rpow_nonneg ht_pos.le _))
            _ = (c₂hi * α) * (t ^ (α - 1) * t ^ (-α)) := by ring
            _ = (c₂hi * α) * t⁻¹ := by
                rw [← Real.rpow_add ht_pos, show (α - 1) + -α = (-1 : ℝ) by ring,
                  Real.rpow_neg_one]
      _ = c₂hi * α * (Real.log r - 2 * Real.log A) := by
          rw [integral_const_mul, hlog_int]
  have hmain_int_lo :
      c₂lo * α * (Real.log r - 2 * Real.log A) - c₂hi * (2 : ℝ) ^ α ≤
        ∫ t in Set.Ioo A (r / A),
          α * t ^ (α - 1) * (ν.real (Set.Ioi t) - ν.real (Set.Ici (r / A))) := by
    have hint_pow : IntegrableOn (fun t : ℝ ↦ α * t ^ (α - 1)) (Set.Ioo A (r / A)) volume :=
      ((intervalIntegral.intervalIntegrable_rpow (Or.inr hzero_Icc)).const_mul
        α).1.mono_set Set.Ioo_subset_Ioc_self
    have hint_inv : IntegrableOn (fun t : ℝ ↦ (c₂lo * α) * t⁻¹) (Set.Ioo A (r / A)) volume :=
      ((intervalIntegrable_inv_iff.mpr (Or.inr hzero_Icc)).const_mul
        (c₂lo * α)).1.mono_set Set.Ioo_subset_Ioc_self
    have hint_lo : IntegrableOn (fun t : ℝ ↦ (c₂lo * α) * t⁻¹ -
        (ν.real (Set.Ici (r / A))) * (α * t ^ (α - 1))) (Set.Ioo A (r / A)) volume :=
      hint_inv.sub (hint_pow.const_mul _)
    have hpow_eval : ∫ t in Set.Ioo A (r / A), α * t ^ (α - 1) = (r / A) ^ α - A ^ α := by
      have hα1 : α - 1 ≠ -1 := by linarith only [hα]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr_div_A.le,
        intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hα1, hzero_Icc⟩)]
      have hαne : α ≠ 0 := hα.ne'
      field_simp [hαne]
      simp [sub_add_cancel]
    have hrem_le : ν.real (Set.Ici (r / A)) * ((r / A) ^ α - A ^ α) ≤ c₂hi * (2 : ℝ) ^ α := by
      calc ν.real (Set.Ici (r / A)) * ((r / A) ^ α - A ^ α)
          ≤ ν.real (Set.Ici (r / A)) * (r / A) ^ α :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (Real.rpow_nonneg hA_pos.le α))
              measureReal_nonneg
        _ = (r ^ α * ν.real (Set.Ici (r / A))) / A ^ α := by
            rw [Real.div_rpow hr_pos.le hA_pos.le]
            ring
        _ ≤ (c₂hi * (2 * A) ^ α) / A ^ α :=
            div_le_div_of_nonneg_right hν_tail (Real.rpow_nonneg hA_pos.le α)
        _ = c₂hi * (2 : ℝ) ^ α := by
            rw [Real.mul_rpow zero_le_two hA_pos.le]
            have hAα_ne : A ^ α ≠ 0 := (Real.rpow_pos_of_pos hA_pos α).ne'
            field_simp [hAα_ne]
    calc c₂lo * α * (Real.log r - 2 * Real.log A) - c₂hi * (2 : ℝ) ^ α
        ≤ c₂lo * α * (Real.log r - 2 * Real.log A) -
            ν.real (Set.Ici (r / A)) * ((r / A) ^ α - A ^ α) :=
          sub_le_sub_left hrem_le _
      _ = ∫ t in Set.Ioo A (r / A),
            ((c₂lo * α) * t⁻¹ - ν.real (Set.Ici (r / A)) * (α * t ^ (α - 1))) := by
          rw [integral_sub hint_inv (hint_pow.const_mul _), integral_const_mul,
            integral_const_mul, hlog_int, hpow_eval]
      _ ≤ ∫ t in Set.Ioo A (r / A),
            α * t ^ (α - 1) * (ν.real (Set.Ioi t) - ν.real (Set.Ici (r / A))) := by
          refine setIntegral_mono_on hint_lo hint_diff measurableSet_Ioo fun t ht ↦ ?_
          have ht_pos : 0 < t := hA_pos.trans ht.1
          have h1 := (hν_band t ht.1.le).1
          rw [← div_le_iff₀' (Real.rpow_pos_of_pos ht_pos α), div_eq_mul_inv,
            ← Real.rpow_neg ht_pos.le] at h1
          have h2 : c₂lo * α * t⁻¹ = α * t ^ (α - 1) * (c₂lo * t ^ (-α)) := by
            calc c₂lo * α * t⁻¹ = c₂lo * α * t ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
              _ = c₂lo * α * t ^ ((α - 1) + -α) := by
                  rw [show (-1 : ℝ) = (α - 1) + -α by ring]
              _ = c₂lo * α * (t ^ (α - 1) * t ^ (-α)) := by rw [Real.rpow_add ht_pos]
              _ = α * t ^ (α - 1) * (c₂lo * t ^ (-α)) := by ring
          have hαt_nn : 0 ≤ α * t ^ (α - 1) := mul_nonneg hα.le (Real.rpow_nonneg ht_pos.le _)
          calc (c₂lo * α) * t⁻¹ - ν.real (Set.Ici (r / A)) * (α * t ^ (α - 1))
              = α * t ^ (α - 1) * (c₂lo * t ^ (-α) - ν.real (Set.Ici (r / A))) := by
                rw [h2]; ring
            _ ≤ α * t ^ (α - 1) * (ν.real (Set.Ioi t) - ν.real (Set.Ici (r / A))) :=
                mul_le_mul_of_nonneg_left (sub_le_sub_right h1 _) hαt_nn
  have hmain_upper :
      (r ^ α / Real.log r) *
          ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r) ≤ hiFn r := by
    have hmap_eq :
        r ^ α * ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r) ≤
          c₁hi * c₂hi * α * (Real.log r - 2 * Real.log A) + K_hi := by
      rw [map_mul_measureReal_Ioi_eq_setIntegral_Ioi μ ν hν0 hr_pos.le, hI_split, mul_add, mul_add]
      have hA_term : A ^ α * ν.real (Set.Ioo A (r / A)) ≤ A ^ α * ν.real Set.univ :=
        mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _))
          (Real.rpow_nonneg hA_pos.le α)
      have h2_le : r ^ α * ∫ y in Set.Ioo A (r / A), μ.real (Set.Ioi (r / y)) ∂ν ≤
          c₁hi * (A ^ α * ν.real Set.univ + c₂hi * α * (Real.log r - 2 * Real.log A)) :=
        hpart2_band.2.trans (mul_le_mul_of_nonneg_left (hfub ▸ add_le_add hA_term hmain_int_hi)
          hc₁hi_nn)
      calc r ^ α * ∫ y in Set.Ioc 0 A, μ.real (Set.Ioi (r / y)) ∂ν +
              r ^ α * ∫ y in Set.Ioo A (r / A), μ.real (Set.Ioi (r / y)) ∂ν +
              r ^ α * ∫ y in Set.Ici (r / A), μ.real (Set.Ioi (r / y)) ∂ν
          ≤ c₁hi * A ^ α * ν.real Set.univ +
              c₁hi * (A ^ α * ν.real Set.univ + c₂hi * α * (Real.log r - 2 * Real.log A)) +
              μ.real Set.univ * c₂hi * (2 * A) ^ α :=
            add_le_add (add_le_add hpart1_le h2_le) hpart3_le
        _ = c₁hi * c₂hi * α * (Real.log r - 2 * Real.log A) + K_hi := by
            dsimp only [K_hi]; ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hlog_pos]
    calc r ^ α * ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r)
        ≤ c₁hi * c₂hi * α * (Real.log r - 2 * Real.log A) + K_hi := hmap_eq
      _ = hiFn r * Real.log r := by dsimp only [hiFn]; field_simp [hlog_pos.ne']
  have hmain_lower :
      loFn r ≤
        (r ^ α / Real.log r) *
          ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r) := by
    have hmap_ge :
        c₁lo * c₂lo * α * (Real.log r - 2 * Real.log A) - K_lo ≤
          r ^ α * ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r) := by
      rw [map_mul_measureReal_Ioi_eq_setIntegral_Ioi μ ν hν0 hr_pos.le, hI_split, mul_add, mul_add]
      have h1_nn : 0 ≤ r ^ α * ∫ y in Set.Ioc 0 A, μ.real (Set.Ioi (r / y)) ∂ν :=
        mul_nonneg (Real.rpow_nonneg hr_pos.le α)
          (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ measureReal_nonneg)
      have h3_nn : 0 ≤ r ^ α * ∫ y in Set.Ici (r / A), μ.real (Set.Ioi (r / y)) ∂ν :=
        mul_nonneg (Real.rpow_nonneg hr_pos.le α)
          (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ measureReal_nonneg)
      have hA_nn : 0 ≤ A ^ α * ν.real (Set.Ioo A (r / A)) :=
        mul_nonneg (Real.rpow_nonneg hA_pos.le α) measureReal_nonneg
      have h2_ge : c₁lo * (c₂lo * α * (Real.log r - 2 * Real.log A) - c₂hi * (2 : ℝ) ^ α) ≤
          r ^ α * ∫ y in Set.Ioo A (r / A), μ.real (Set.Ioi (r / y)) ∂ν :=
        (mul_le_mul_of_nonneg_left
          (hfub ▸ le_add_of_nonneg_of_le hA_nn hmain_int_lo) hc₁lo_nn).trans hpart2_band.1
      calc c₁lo * c₂lo * α * (Real.log r - 2 * Real.log A) - K_lo
          = c₁lo * (c₂lo * α * (Real.log r - 2 * Real.log A) - c₂hi * (2 : ℝ) ^ α) := by
            dsimp only [K_lo]; ring
        _ ≤ r ^ α * ∫ y in Set.Ioo A (r / A), μ.real (Set.Ioi (r / y)) ∂ν := h2_ge
        _ ≤ r ^ α * ∫ y in Set.Ioc 0 A, μ.real (Set.Ioi (r / y)) ∂ν +
              r ^ α * ∫ y in Set.Ioo A (r / A), μ.real (Set.Ioi (r / y)) ∂ν +
              r ^ α * ∫ y in Set.Ici (r / A), μ.real (Set.Ioi (r / y)) ∂ν := by
            linarith only [h1_nn, h3_nn]
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog_pos]
    calc loFn r * Real.log r
        = c₁lo * c₂lo * α * (Real.log r - 2 * Real.log A) - K_lo := by
          dsimp only [loFn]; field_simp [hlog_pos.ne']
      _ ≤ r ^ α * ((μ.prod ν).map (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r) := hmap_ge
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hmain_lower, hlo_r], by linarith only [hmain_upper, hhi_r]⟩

end MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 2. Random-Variable Product-Tail Theorems -/

private lemma map_Iio_zero_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (h0 : 0 ≤ᵐ[P] X) :
    (P.map X) (Set.Iio 0) = 0 := by
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iio,
    show X ⁻¹' Set.Iio 0 = {ω : Ω | ¬ (0 : ℝ) ≤ X ω} by ext ω; simp, ← ae_iff]
  exact h0

private lemma map_mul_eq_prod_map_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    P.map (fun ω ↦ X ω * Y ω) = ((P.map X).prod (P.map Y)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hXY.map_prod_eq_prod_map_map hX hY
  have hcomp : (fun ω ↦ X ω * Y ω) =
      (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
  rw [hcomp, ← continuous_mul.measurable.aemeasurable.map_map_of_aemeasurable (hX.prodMk hY), hprod]

/-- **Cline (1986), Theorem 4 ($\beta = \gamma = 0$) for independent random variables**:
if $X, Y$ are independent a.e. measurable random variables with $Y \ge 0$ a.s.,
$r^\alpha \mathbb{P}(X > r) \to c_1$, and $r^\alpha \mathbb{P}(Y > r) \to c_2$ ($\alpha > 0$), then
$(r^\alpha / \log r)\,\mathbb{P}(X Y > r) \to c_1 c_2 \alpha$ as $r \to +\infty$. -/
theorem IndepFun.tendsto_rpow_div_log_mul_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hY0 : 0 ≤ᵐ[P] Y) {α c₁ c₂ : ℝ} (hα : 0 < α)
    (htailX : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < X ω}) atTop (𝓝 c₁))
    (htailY : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < Y ω}) atTop (𝓝 c₂)) :
    Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * P.real {ω | r < X ω * Y ω})
      atTop (𝓝 (c₁ * c₂ * α)) := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  let _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hX_tail : Tendsto (fun r : ℝ ↦ r ^ α * (P.map X).real (Set.Ioi r)) atTop (𝓝 c₁) :=
    htailX.congr fun r ↦ by
      rw [map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]; rfl
  have hY_tail : Tendsto (fun r : ℝ ↦ r ^ α * (P.map Y).real (Set.Ioi r)) atTop (𝓝 c₂) :=
    htailY.congr fun r ↦ by
      rw [map_measureReal_apply_of_aemeasurable hY measurableSet_Ioi]; rfl
  have hmap := Measure.tendsto_rpow_div_log_map_mul_Ioi
    (map_Iio_zero_of_ae_nonneg hY hY0) hα hX_tail hY_tail
  have hXY_meas : AEMeasurable (fun ω ↦ X ω * Y ω) P := hX.mul hY
  refine hmap.congr fun r ↦ ?_
  rw [← map_mul_eq_prod_map_of_indepFun hXY hX hY,
    map_measureReal_apply_of_aemeasurable hXY_meas measurableSet_Ioi]
  rfl

/-- **Two-sided modulus product tail with logarithmic factor**:
if $X, Y$ are independent a.e. measurable random variables with
$r^\alpha \mathbb{P}(|X| > r) \to c_1$ and $r^\alpha \mathbb{P}(|Y| > r) \to c_2$ ($\alpha > 0$),
then $(r^\alpha / \log r)\,\mathbb{P}(|X Y| > r) \to c_1 c_2 \alpha$ as $r \to +\infty$. -/
theorem IndepFun.tendsto_rpow_div_log_abs_mul_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {α c₁ c₂ : ℝ} (hα : 0 < α)
    (htailX : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < |X ω|}) atTop (𝓝 c₁))
    (htailY : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < |Y ω|}) atTop (𝓝 c₂)) :
    Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * P.real {ω | r < |X ω * Y ω|})
      atTop (𝓝 (c₁ * c₂ * α)) := by
  have habs :=
    (hXY.comp continuous_abs.measurable continuous_abs.measurable).tendsto_rpow_div_log_mul_gt
      (continuous_abs.measurable.comp_aemeasurable hX)
      (continuous_abs.measurable.comp_aemeasurable hY)
      (ae_of_all _ fun _ ↦ abs_nonneg _) hα htailX htailY
  refine habs.congr fun r ↦ ?_
  simp_rw [Function.comp_apply, abs_mul]

/-- **Signed upper-tail Cline (1986), Theorem 4 ($\beta = \gamma = 0$)**:
if $X, Y$ are independent a.e. measurable random variables with upper and lower power-law tail
constants $(c_1^+, c_1^-)$ and $(c_2^+, c_2^-)$ of index $\alpha > 0$, then
$(r^\alpha / \log r)\,\mathbb{P}(X Y > r) \to (c_1^+ c_2^+ + c_1^- c_2^-)\,\alpha$ as
$r \to +\infty$. -/
theorem IndepFun.tendsto_rpow_div_log_signed_mul_gt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {α c₁pos c₁neg c₂pos c₂neg : ℝ} (hα : 0 < α)
    (htailX_pos : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < X ω}) atTop (𝓝 c₁pos))
    (htailX_neg : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | X ω < -r}) atTop (𝓝 c₁neg))
    (htailY_pos : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < Y ω}) atTop (𝓝 c₂pos))
    (htailY_neg : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | Y ω < -r}) atTop (𝓝 c₂neg)) :
    Tendsto (fun r : ℝ ↦ (r ^ α / Real.log r) * P.real {ω | r < X ω * Y ω})
      atTop (𝓝 ((c₁pos * c₂pos + c₁neg * c₂neg) * α)) := by
  let Xp : Ω → ℝ := fun ω ↦ max (X ω) 0
  let Xm : Ω → ℝ := fun ω ↦ max (-X ω) 0
  let Yp : Ω → ℝ := fun ω ↦ max (Y ω) 0
  let Ym : Ω → ℝ := fun ω ↦ max (-Y ω) 0
  have hmp : Measurable (fun x : ℝ ↦ max x 0) := measurable_id.max measurable_const
  have hmm : Measurable (fun x : ℝ ↦ max (-x) 0) := measurable_neg.max measurable_const
  have hXYp : Xp ⟂ᵢ[P] Yp := hXY.comp hmp hmp
  have hXYm : Xm ⟂ᵢ[P] Ym := hXY.comp hmm hmm
  have hXp_tail : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < Xp ω}) atTop (𝓝 c₁pos) := by
    refine htailX_pos.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    congr 2; ext ω; simp [Xp, hr.not_gt]
  have hYp_tail : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < Yp ω}) atTop (𝓝 c₂pos) := by
    refine htailY_pos.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    congr 2; ext ω; simp [Yp, hr.not_gt]
  have hXm_tail : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < Xm ω}) atTop (𝓝 c₁neg) := by
    refine htailX_neg.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    congr 2; ext ω; simp [Xm, hr.not_gt, lt_neg]
  have hYm_tail : Tendsto (fun r : ℝ ↦ r ^ α * P.real {ω | r < Ym ω}) atTop (𝓝 c₂neg) := by
    refine htailY_neg.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
    congr 2; ext ω; simp [Ym, hr.not_gt, lt_neg]
  have hp_lim := hXYp.tendsto_rpow_div_log_mul_gt (hmp.comp_aemeasurable hX)
    (hmp.comp_aemeasurable hY) (ae_of_all _ fun _ ↦ le_max_right _ _) hα hXp_tail hYp_tail
  have hm_lim := hXYm.tendsto_rpow_div_log_mul_gt (hmm.comp_aemeasurable hX)
    (hmm.comp_aemeasurable hY) (ae_of_all _ fun _ ↦ le_max_right _ _) hα hXm_tail hYm_tail
  have hsum := hp_lim.add hm_lim
  rw [show c₁pos * c₂pos * α + c₁neg * c₂neg * α = (c₁pos * c₂pos + c₁neg * c₂neg) * α by ring]
    at hsum
  refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  have hunion : {ω : Ω | r < X ω * Y ω} =
      {ω : Ω | r < Xp ω * Yp ω} ∪ {ω : Ω | r < Xm ω * Ym ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Xp, Yp, Xm, Ym]
    rcases lt_trichotomy (X ω) 0 with hx | hx | hx <;>
      rcases lt_trichotomy (Y ω) 0 with hy | hy | hy
    · have h0 : max (X ω) 0 * max (Y ω) 0 = 0 := by simp [max_eq_right hx.le]
      have h1 : max (-X ω) 0 * max (-Y ω) 0 = X ω * Y ω := by
        rw [max_eq_left (neg_nonneg.mpr hx.le), max_eq_left (neg_nonneg.mpr hy.le), neg_mul_neg]
      simp [h0, h1, hr.not_gt]
    · simp [hy, hr.not_gt]
    · have h0 : max (X ω) 0 * max (Y ω) 0 = 0 := by simp [max_eq_right hx.le]
      have h1 : max (-X ω) 0 * max (-Y ω) 0 = 0 := by simp [max_eq_right (neg_nonpos.mpr hy.le)]
      have hxy : X ω * Y ω < 0 := mul_neg_of_neg_of_pos hx hy
      simp [h0, h1, (hxy.trans hr).not_gt, hr.not_gt]
    · simp [hx, hr.not_gt]
    · simp [hx, hy, hr.not_gt]
    · simp [hx, hr.not_gt]
    · have h0 : max (X ω) 0 * max (Y ω) 0 = 0 := by simp [max_eq_right hy.le]
      have h1 : max (-X ω) 0 * max (-Y ω) 0 = 0 := by simp [max_eq_right (neg_nonpos.mpr hx.le)]
      have hxy : X ω * Y ω < 0 := mul_neg_of_pos_of_neg hx hy
      simp [h0, h1, (hxy.trans hr).not_gt, hr.not_gt]
    · simp [hy, hr.not_gt]
    · have h0 : max (X ω) 0 * max (Y ω) 0 = X ω * Y ω := by
        rw [max_eq_left hx.le, max_eq_left hy.le]
      have h1 : max (-X ω) 0 * max (-Y ω) 0 = 0 := by simp [max_eq_right (neg_nonpos.mpr hx.le)]
      simp [h0, h1, hr.not_gt]
  have hdisj : Disjoint {ω : Ω | r < Xp ω * Yp ω} {ω : Ω | r < Xm ω * Ym ω} := by
    rw [Set.disjoint_left]
    intro ω hp hm
    simp only [Set.mem_ofPred_eq, Xp, Yp, Xm, Ym] at hp hm
    have hXp_pos : 0 < max (X ω) 0 := by
      by_contra hle
      have h0 : max (X ω) 0 = 0 := le_antisymm (not_lt.mp hle) (le_max_right _ _)
      rw [h0, zero_mul] at hp
      exact hr.not_gt hp
    have hX_pos : 0 < X ω := lt_max_iff.mp hXp_pos |>.resolve_right (lt_irrefl 0)
    have hXm0 : max (-X ω) 0 = 0 := max_eq_right (neg_nonpos.mpr hX_pos.le)
    rw [hXm0, zero_mul] at hm
    exact hr.not_gt hm
  have hmeas_m : NullMeasurableSet {ω : Ω | r < Xm ω * Ym ω} P :=
    nullMeasurableSet_lt aemeasurable_const
      ((hmm.comp_aemeasurable hX).mul (hmm.comp_aemeasurable hY))
  dsimp only
  rw [hunion, measureReal_union₀ hmeas_m hdisj.aedisjoint, mul_add]

/-! ### 3. Unit Pareto Non-Vacuity and Sharpness Witnesses -/

private lemma paretoMeasure_one_Iio_zero : paretoMeasure 1 1 (Set.Iio 0) = 0 :=
  measure_mono_null (fun _ (hx : _ < 0) ↦ not_le.mpr (lt_trans hx zero_lt_one))
    (ae_iff.mp (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 1))

private lemma tendsto_rpow_one_mul_paretoMeasure_one_Ioi :
    Tendsto (fun r : ℝ ↦ r ^ (1 : ℝ) * (paretoMeasure 1 1).real (Set.Ioi r)) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_)
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hcdf : (paretoMeasure 1 1).real (Set.Ioi r) = r⁻¹ := by
    rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one r,
      ite_eq_right_iff.mpr fun hlt ↦ (hlt.not_ge hr).elim, Real.rpow_one, one_div]
    ring
  dsimp only
  rw [Real.rpow_one, hcdf, mul_inv_cancel₀ hr_pos.ne']

end ProbabilityTheory

namespace MeasureTheory.Measure

/-- **Unit Pareto non-vacuity witness (measure level)**: for the unit Pareto law
$\mu = \mathrm{Pareto}(1, 1)$, the product survival probability decays as
$\frac{\log r}{r}$: $(r / \log r)\,((\mu \otimes \mu) \circ ((x, y) \mapsto x y)^{-1})((r, \infty))
\to 1$ as $r \to +\infty$. -/
theorem tendsto_div_log_map_mul_Ioi_paretoMeasure_one :
    Tendsto
      (fun r : ℝ ↦
        (r / Real.log r) *
          (((paretoMeasure 1 1).prod (paretoMeasure 1 1)).map
            (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r))
      atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (paretoMeasure 1 1) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_one
  have hlim := tendsto_rpow_div_log_map_mul_Ioi
    ProbabilityTheory.paretoMeasure_one_Iio_zero zero_lt_one
    ProbabilityTheory.tendsto_rpow_one_mul_paretoMeasure_one_Ioi
    ProbabilityTheory.tendsto_rpow_one_mul_paretoMeasure_one_Ioi
  simpa only [Real.rpow_one, mul_one] using hlim

/-- **Sharpness witness**: the logarithmic normalizing factor $1 / \log r$ cannot be omitted for
products of unit Pareto laws, i.e., $r\,((\mu \otimes \mu) \circ ((x, y) \mapsto x y)^{-1})
((r, \infty))$ has no finite limit as $r \to +\infty$. -/
theorem not_tendsto_mul_map_mul_Ioi_paretoMeasure_one :
    ¬ ∃ L : ℝ,
      Tendsto
        (fun r : ℝ ↦
          r *
            (((paretoMeasure 1 1).prod (paretoMeasure 1 1)).map
              (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r))
        atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hlog_inv : Tendsto (fun r : ℝ ↦ (Real.log r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hzero :
      Tendsto
        (fun r : ℝ ↦
          (r / Real.log r) *
            (((paretoMeasure 1 1).prod (paretoMeasure 1 1)).map
              (fun p : ℝ × ℝ ↦ p.1 * p.2)).real (Set.Ioi r))
        atTop (𝓝 0) := by
    have hmul := hlog_inv.mul hL
    rw [zero_mul] at hmul
    refine hmul.congr fun r ↦ ?_
    ring
  exact one_ne_zero (tendsto_nhds_unique tendsto_div_log_map_mul_Ioi_paretoMeasure_one hzero)

end MeasureTheory.Measure

namespace ProbabilityTheory

/-- **Unit Pareto non-vacuity witness (random-variable level)**: if $X$ and $Y$ are independent
unit Pareto random variables (`HasLaw · (paretoMeasure 1 1) P`), then
$(r / \log r)\,\mathbb{P}(X Y > r) \to 1$ as $r \to +\infty$. -/
theorem IndepFun.tendsto_div_log_mul_gt_paretoMeasure_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X (paretoMeasure 1 1) P) (hY : HasLaw Y (paretoMeasure 1 1) P) :
    Tendsto (fun r : ℝ ↦ (r / Real.log r) * P.real {ω | r < X ω * Y ω}) atTop (𝓝 1) := by
  have hXY_meas : AEMeasurable (fun ω ↦ X ω * Y ω) P := hX.aemeasurable.mul hY.aemeasurable
  have hmap : P.map (fun ω ↦ X ω * Y ω) =
      ((paretoMeasure 1 1).prod (paretoMeasure 1 1)).map (fun p : ℝ × ℝ ↦ p.1 * p.2) := by
    rw [map_mul_eq_prod_map_of_indepFun hXY hX.aemeasurable hY.aemeasurable,
      hX.map_eq, hY.map_eq]
  refine Measure.tendsto_div_log_map_mul_Ioi_paretoMeasure_one.congr fun r ↦ ?_
  rw [← hmap, map_measureReal_apply_of_aemeasurable hXY_meas measurableSet_Ioi]
  rfl

end ProbabilityTheory

end

end
