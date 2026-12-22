module

public import TauCeti.Probability.Distributions.TruncatedNormal.Basic
public import PaperLib.Probability.Filtering.BoltzmannGibbs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Total-Variation Stability of Truncated Normal Distributions

Lipschitz continuity in total variation distance with respect to the location parameter for
univariate normal distributions of positive variance truncated to a compact interval `[a, b]`
(`a < b`). Specifically, for `v > 0` and `m₁, m₂ ∈ ℝ`,
$$\mathrm{d}_{\mathrm{TV}}(\mathcal{N}_{[a,b]}(m_1, v), \mathcal{N}_{[a,b]}(m_2, v))
  \le \frac{\sqrt{2}}{\sqrt{v}\sqrt{\pi}} |m_1 - m_2|,$$
where $\mathrm{d}_{\mathrm{TV}}$ is the unnormalized total variation distance
(`MeasureTheory.tvDist`, taking values in $[0, 2]$ on probability measures).

The proof expresses the total variation distance as the $L^1([a, b])$ distance between the
renormalized truncated densities, differentiates the truncated density with respect to the
location parameter $m$ to obtain
$\partial_m p_m(x) = p_m(x)\,(x - \bar{\mu}(m)) / v$, applies the Fundamental Theorem of
Calculus and Fubini's theorem on the compact rectangle $[a, b] \times [\min(m_1, m_2),
\max(m_1, m_2)]$, and bounds the mean absolute deviation of a standardized truncated normal
random variable by $\sqrt{2/\pi}$.

## Main declarations

- `ProbabilityTheory.tvDist_truncatedNormalMeasure_Icc_le`: total-variation Lipschitz bound for
  normal distributions truncated to `[a, b]` (`a < b`).
- `ProbabilityTheory.tvDist_truncatedNormalMeasure_unitIcc_le`: specialization to the unit
  interval `[0, 1]`.
- `ProbabilityTheory.exists_tvDist_truncatedNormalMeasure_Icc_pos`: non-vacuity witness showing
  strictly positive total variation distance for distinct location parameters.

## References

* Yunus Emre Demirci, Ali Devran Kara, Serdar Yüksel, *Refined Bounds on Near Optimality Finite
  Window Policies in POMDPs and Their Reinforcement Learning*, arXiv:2409.04351 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Interval

namespace ProbabilityTheory

open TauCeti.Probability

section DensityTv

private theorem tvDist_withDensity_ofReal_eq_integral {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hg_nonneg : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f) (hg_int : Integrable g) :
    tvDist (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, |g x - f x| := by
  set μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  set ν := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hf_lint : (∫⁻ x, ENNReal.ofReal (f x)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nonneg)]
    exact ENNReal.ofReal_ne_top
  have hg_lint : (∫⁻ x, ENNReal.ofReal (g x)) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg)]
    exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity hf_lint
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hg_lint
  let s : Set ℝ := {x | f x ≤ g x}
  have hs : MeasurableSet s := measurableSet_le hf_meas hg_meas
  have hhahn : IsHahnDecomposition μ ν s := by
    refine ⟨hs, ?_, ?_⟩
    · rw [restrict_withDensity hs, restrict_withDensity hs]
      refine withDensity_mono ?_
      filter_upwards [ae_restrict_mem hs] with x hx
      exact ENNReal.ofReal_le_ofReal hx
    · rw [restrict_withDensity hs.compl, restrict_withDensity hs.compl]
      refine withDensity_mono ?_
      filter_upwards [ae_restrict_mem hs.compl] with x hx
      simp only [s, mem_compl_iff, mem_ofPred_eq, not_le] at hx
      exact ENNReal.ofReal_le_ofReal hx.le
  rw [hhahn.tvDist_eq,
    withDensity_real_apply_eq_integral hf_meas.ennreal_ofReal.aemeasurable.restrict
      (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) hs.nullMeasurableSet,
    withDensity_real_apply_eq_integral hg_meas.ennreal_ofReal.aemeasurable.restrict
      (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) hs.nullMeasurableSet,
    withDensity_real_apply_eq_integral hf_meas.ennreal_ofReal.aemeasurable.restrict
      (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) hs.compl.nullMeasurableSet,
    withDensity_real_apply_eq_integral hg_meas.ennreal_ofReal.aemeasurable.restrict
      (ae_of_all _ fun _ _ ↦ ENNReal.ofReal_lt_top) hs.compl.nullMeasurableSet]
  simp only [ENNReal.toReal_ofReal (hf_nonneg _), ENNReal.toReal_ofReal (hg_nonneg _)]
  rw [← integral_sub hg_int.integrableOn hf_int.integrableOn,
    ← integral_sub hf_int.integrableOn hg_int.integrableOn]
  have h1 : ∫ x in s, (g x - f x) = ∫ x in s, |g x - f x| := by
    refine setIntegral_congr_fun hs fun x hx ↦ ?_
    exact (abs_of_nonneg (sub_nonneg.mpr hx)).symm
  have h2 : ∫ x in sᶜ, (f x - g x) = ∫ x in sᶜ, |g x - f x| := by
    refine setIntegral_congr_fun hs.compl fun x hx ↦ ?_
    simp only [s, mem_compl_iff, mem_ofPred_eq, not_le] at hx
    rw [abs_of_neg (sub_neg.mpr hx), neg_sub]
  rw [h1, h2]
  simpa only [Pi.sub_apply] using integral_add_compl hs (hg_int.sub hf_int).abs

private theorem integrable_truncatedNormalPDFReal (m : ℝ) (v : ℝ≥0) {a b : ℝ} :
    Integrable (truncatedNormalPDFReal m v (Icc a b)) := by
  have h_eq : truncatedNormalPDFReal m v (Icc a b) =
      (Icc a b).indicator
        (fun x ↦ gaussianPDFReal m v x / (gaussianReal m v).real (Icc a b)) := by
    ext x
    by_cases hx : x ∈ Icc a b <;> simp [hx, truncatedNormalPDFReal_of_mem,
      truncatedNormalPDFReal_of_notMem]
  rw [h_eq]
  exact ((integrable_gaussianPDFReal m v).div_const _).indicator measurableSet_Icc

private theorem tvDist_truncatedNormalMeasure_Icc_eq {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a b : ℝ} (hab : a < b) (m₁ m₂ : ℝ) :
    tvDist (truncatedNormalMeasure m₁ v (Icc a b))
      (truncatedNormalMeasure m₂ v (Icc a b)) =
      ∫ x in a..b,
        |truncatedNormalPDFReal m₂ v (Icc a b) x - truncatedNormalPDFReal m₁ v (Icc a b) x| := by
  have hv0 : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  rw [truncatedNormalMeasure_eq_withDensity m₁ hv0 measurableSet_Icc,
    truncatedNormalMeasure_eq_withDensity m₂ hv0 measurableSet_Icc]
  have hp1 : truncatedNormalPDF m₁ v (Icc a b) =
      fun x ↦ ENNReal.ofReal (truncatedNormalPDFReal m₁ v (Icc a b) x) :=
    funext fun x ↦ truncatedNormalPDF_eq_ofReal m₁ v (Icc a b) x
  have hp2 : truncatedNormalPDF m₂ v (Icc a b) =
      fun x ↦ ENNReal.ofReal (truncatedNormalPDFReal m₂ v (Icc a b) x) :=
    funext fun x ↦ truncatedNormalPDF_eq_ofReal m₂ v (Icc a b) x
  rw [hp1, hp2, tvDist_withDensity_ofReal_eq_integral
    (measurable_truncatedNormalPDFReal m₁ v measurableSet_Icc)
    (measurable_truncatedNormalPDFReal m₂ v measurableSet_Icc)
    (truncatedNormalPDFReal_nonneg m₁ v (Icc a b))
    (truncatedNormalPDFReal_nonneg m₂ v (Icc a b))
    (integrable_truncatedNormalPDFReal m₁ v)
    (integrable_truncatedNormalPDFReal m₂ v)]
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  simp [truncatedNormalPDFReal_of_notMem hx]

end DensityTv

section ParametricDerivative

private def truncNormMass (m : ℝ) (v : ℝ≥0) (a b : ℝ) : ℝ :=
  ∫ x in a..b, gaussianPDFReal m v x

private def truncNormMean (m : ℝ) (v : ℝ≥0) (a b : ℝ) : ℝ :=
  (∫ x in a..b, x * gaussianPDFReal m v x) / truncNormMass m v a b

private theorem continuous_gaussianPDFReal (m : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal m v) := by
  have h : gaussianPDFReal m v =
      fun x ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) := by
    ext x
    rw [gaussianPDFReal_def]
  rw [h]
  fun_prop

private theorem continuous_gaussianPDFReal_mean (v : ℝ≥0) (x : ℝ) :
    Continuous fun m ↦ gaussianPDFReal m v x := by
  have h : (fun m ↦ gaussianPDFReal m v x) =
      fun m ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) := by
    ext m
    rw [gaussianPDFReal_def]
  rw [h]
  fun_prop

private theorem continuous_gaussianPDFReal_uncurry (v : ℝ≥0) :
    Continuous fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 v p.2 := by
  have h : (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 v p.2) =
      fun p ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(p.2 - p.1) ^ 2 / (2 * (v : ℝ))) := by
    ext p
    rw [gaussianPDFReal_def]
  rw [h]
  fun_prop

private theorem truncNormMass_pos {v : ℝ≥0} (hv : 0 < (v : ℝ)) {a b : ℝ} (hab : a < b) (m : ℝ) :
    0 < truncNormMass m v a b := by
  have hv0 : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  rw [truncNormMass, intervalIntegral.integral_of_le hab.le]
  rw [integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg m v x)
    (integrable_gaussianPDFReal m v).integrableOn]
  have hsupp : Function.support (gaussianPDFReal m v) = univ := by
    ext x
    simp [(gaussianPDFReal_pos m v x hv0).ne']
  rw [hsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

private theorem measureReal_gaussianReal_Icc_eq {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a b : ℝ} (hab : a ≤ b) (m : ℝ) :
    (gaussianReal m v).real (Icc a b) = truncNormMass m v a b := by
  have hv0 : v ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  rw [Measure.real, gaussianReal_apply_eq_integral m hv0 (Icc a b),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ ↦ gaussianPDFReal_nonneg m v x),
    integral_Icc_eq_integral_Ioc, truncNormMass, intervalIntegral.integral_of_le hab]

private theorem truncatedNormalPDFReal_Icc_eq_div {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a b : ℝ} (hab : a ≤ b) (m : ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    truncatedNormalPDFReal m v (Icc a b) x =
      gaussianPDFReal m v x / truncNormMass m v a b := by
  rw [truncatedNormalPDFReal_of_mem hx, measureReal_gaussianReal_Icc_eq hv hab m]

private theorem hasDerivAt_gaussianPDFReal_mean (v : ℝ≥0) (x m : ℝ) :
    HasDerivAt (fun m ↦ gaussianPDFReal m v x)
      ((x - m) / (v : ℝ) * gaussianPDFReal m v x) m := by
  have h1 : (fun t ↦ gaussianPDFReal t v x) =
      fun t ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - t) ^ 2 / (2 * (v : ℝ))) := by
    ext t
    rw [gaussianPDFReal_def]
  rw [h1]
  have hd_sub : HasDerivAt (fun t ↦ x - t) (-1) m := (hasDerivAt_id m).const_sub x
  have hd_sq : HasDerivAt (fun t ↦ (x - t) ^ 2) (2 * (x - m) ^ 1 * (-1)) m :=
    hd_sub.pow 2
  have hd_exp := (hd_sq.neg.div_const (2 * (v : ℝ))).exp.const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹
  convert hd_exp using 1
  rw [gaussianPDFReal_def]
  simp only [Pi.neg_apply]
  ring

private theorem hasDerivAt_truncNormMass {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a b : ℝ} (hab : a ≤ b) (m₀ : ℝ) :
    HasDerivAt (fun m ↦ truncNormMass m v a b)
      (truncNormMass m₀ v a b * (truncNormMean m₀ v a b - m₀) / (v : ℝ)) m₀ := by
  have h_eq : (fun m ↦ truncNormMass m v a b) =
      fun m ↦ ∫ x in Icc a b, gaussianPDFReal m v x := by
    ext m
    rw [truncNormMass, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [h_eq]
  let F' : ℝ → ℝ → ℝ := fun m x ↦ (x - m) / (v : ℝ) * gaussianPDFReal m v x
  have h_cont_F' : Continuous fun p : ℝ × ℝ ↦ F' p.1 p.2 := by
    dsimp [F']
    exact ((continuous_snd.sub continuous_fst).div_const _).mul
      (continuous_gaussianPDFReal_uncurry v)
  let K : Set (ℝ × ℝ) := Icc (m₀ - 1) (m₀ + 1) ×ˢ Icc a b
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨(m₀, a), ⟨by linarith, by linarith⟩, left_mem_Icc.mpr hab⟩
  obtain ⟨⟨m_max, x_max⟩, _, hmax⟩ :=
    hK_compact.exists_isMaxOn hK_ne h_cont_F'.norm.continuousOn
  let B : ℝ := ‖F' m_max x_max‖
  have h_bound : ∀ m ∈ Ioo (m₀ - 1) (m₀ + 1), ∀ x ∈ Icc a b, ‖F' m x‖ ≤ B := by
    intro m hm x hx
    exact hmax (mk_mem_prod (Ioo_subset_Icc_self hm) hx)
  have h_nhds : Ioo (m₀ - 1) (m₀ + 1) ∈ 𝓝 m₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have h_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Icc a b))
    (F := fun m x ↦ gaussianPDFReal m v x)
    (F' := F')
    (bound := fun _ ↦ B)
    h_nhds
    (Eventually.of_forall fun m ↦ (continuous_gaussianPDFReal m v).aestronglyMeasurable)
    (integrable_gaussianPDFReal m₀ v).integrableOn
    ((continuous_gaussianPDFReal m₀ v).aestronglyMeasurable.mul
      (((continuous_id.sub continuous_const).div_const _).aestronglyMeasurable)
      |>.congr (ae_of_all _ fun x ↦ mul_comm _ _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx m hm
      exact h_bound m hm x hx)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (ae_of_all _ fun x m _ ↦ hasDerivAt_gaussianPDFReal_mean v x m)
  convert h_deriv.2 using 1
  have h_int_eq : ∫ x in Icc a b, F' m₀ x = ∫ x in a..b, F' m₀ x := by
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  rw [h_int_eq]
  have h1 : IntervalIntegrable (fun x ↦ x * gaussianPDFReal m₀ v x) volume a b :=
    (continuous_id.mul (continuous_gaussianPDFReal m₀ v)).intervalIntegrable a b
  have h3 : IntervalIntegrable (fun x ↦ gaussianPDFReal m₀ v x) volume a b :=
    (continuous_gaussianPDFReal m₀ v).intervalIntegrable a b
  have h_split : (fun x ↦ F' m₀ x) =
      fun x ↦ (x * gaussianPDFReal m₀ v x - m₀ * gaussianPDFReal m₀ v x) / (v : ℝ) := by
    ext x
    dsimp [F']
    ring
  rw [h_split, intervalIntegral.integral_div,
    intervalIntegral.integral_sub h1 (h3.const_mul m₀), intervalIntegral.integral_const_mul]
  rw [← truncNormMass]
  by_cases hlt : a < b
  · have hmass_pos := truncNormMass_pos hv hlt m₀
    rw [truncNormMean]
    field_simp [hmass_pos.ne', hv.ne']
  · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
    simp [truncNormMass, truncNormMean, heq]

private theorem hasDerivAt_truncatedNormalPDFReal_mean {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) (m : ℝ) :
    HasDerivAt (fun m ↦ truncatedNormalPDFReal m v (Icc a b) x)
      (truncatedNormalPDFReal m v (Icc a b) x * (x - truncNormMean m v a b) / (v : ℝ)) m := by
  have h_eq : (fun t ↦ truncatedNormalPDFReal t v (Icc a b) x) =
      fun t ↦ gaussianPDFReal t v x / truncNormMass t v a b := by
    ext t
    exact truncatedNormalPDFReal_Icc_eq_div hv hab.le t hx
  rw [h_eq]
  have hZ := truncNormMass_pos hv hab m
  have hd := (hasDerivAt_gaussianPDFReal_mean v x m).div
    (hasDerivAt_truncNormMass hv hab.le m) hZ.ne'
  convert hd using 1
  rw [truncatedNormalPDFReal_Icc_eq_div hv hab.le m hx]
  field_simp [hZ.ne', hv.ne']
  ring

end ParametricDerivative

section MeanAbsDevBound

private theorem tendsto_setIntegral_Iic_atTop {f : ℝ → ℝ} (hf : Integrable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) :
    Tendsto (fun t : ℝ ↦ ∫ z in Iic t, f z) atTop (𝓝 (∫ z, f z)) := by
  have h_nat : Tendsto (fun n : ℕ ↦ ∫ z in Iic (n : ℝ), f z) atTop (𝓝 (∫ z, f z)) := by
    simp_rw [← integral_indicator measurableSet_Iic]
    refine tendsto_integral_of_dominated_convergence f
      (fun n ↦ (hf.aestronglyMeasurable.indicator measurableSet_Iic)) hf
      (fun n ↦ ae_of_all _ fun z ↦ ?_)
      (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' (by
        obtain ⟨N, hN⟩ := exists_nat_ge z
        filter_upwards [eventually_ge_atTop N] with n hn
        have hzn : z ≤ (n : ℝ) := le_trans hN (Nat.cast_le.mpr hn)
        simp [hzn]))
    rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ hf_nonneg _) _)]
    exact Set.indicator_le_self' (fun x _ ↦ hf_nonneg x) z
  have h_floor : Tendsto (fun b : ℝ ↦ ∫ z in Iic ((⌊b⌋₊ : ℕ) : ℝ), f z) atTop (𝓝 (∫ z, f z)) :=
    h_nat.comp tendsto_nat_floor_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_floor tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    exact setIntegral_mono_set hf.integrableOn (ae_of_all _ hf_nonneg)
      (Eventually.of_forall (Iic_subset_Iic.mpr (Nat.floor_le hb)))
  · filter_upwards with b
    exact setIntegral_le_integral hf (ae_of_all _ hf_nonneg)

private theorem tendsto_setIntegral_Ioi_atTop {f : ℝ → ℝ} (hf : Integrable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) :
    Tendsto (fun t : ℝ ↦ ∫ z in Ioi t, f z) atTop (𝓝 0) := by
  have h_eq : (fun t : ℝ ↦ ∫ z in Ioi t, f z) = fun t ↦ (∫ z, f z) - ∫ z in Iic t, f z := by
    ext t
    have h := integral_add_compl (measurableSet_Iic (a := t)) hf
    rw [compl_Iic] at h
    linarith
  rw [h_eq]
  simpa using (tendsto_const_nhds (x := ∫ z, f z)).sub (tendsto_setIntegral_Iic_atTop hf hf_nonneg)

private theorem integral_Ioi_zero_gaussianPDFReal :
    ∫ z in Ioi (0 : ℝ), gaussianPDFReal 0 1 z = 1 / 2 := by
  have h_tot := integral_gaussianPDFReal_eq_one 0 one_ne_zero
  rw [← integral_add_compl (measurableSet_Iic (a := (0 : ℝ)))
    (integrable_gaussianPDFReal 0 1), compl_Iic] at h_tot
  have h_symm : ∫ z in Iic (0 : ℝ), gaussianPDFReal 0 1 z =
      ∫ z in Ioi (0 : ℝ), gaussianPDFReal 0 1 z := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (gaussianPDFReal 0 1) (Ioi (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext z
      simp
    rw [hpre] at h1
    simp only [gaussianPDFReal_zero_neg] at h1
    rw [integral_Iic_eq_integral_Iio, ← h1]
  linarith

private theorem hasDerivAt_integral_Ioi_gaussianPDFReal (t : ℝ) :
    HasDerivAt (fun u ↦ ∫ z in Ioi u, gaussianPDFReal 0 1 z) (-gaussianPDFReal 0 1 t) t := by
  have h_half : ∫ z in Iio (0 : ℝ), gaussianPDFReal 0 1 z = 1 / 2 := by
    rw [← integral_Iic_eq_integral_Iio]
    have h := integral_add_compl (measurableSet_Iic (a := (0 : ℝ)))
      (integrable_gaussianPDFReal 0 1)
    rw [compl_Iic, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
      integral_Ioi_zero_gaussianPDFReal] at h
    linarith
  have h_eq : (fun u ↦ ∫ z in Ioi u, gaussianPDFReal 0 1 z) =
      fun u ↦ 1 / 2 - ∫ z in (0 : ℝ)..u, gaussianPDFReal 0 1 z := by
    ext u
    have h := integral_add_compl (measurableSet_Iic (a := u)) (integrable_gaussianPDFReal 0 1)
    rw [compl_Iic, integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
    by_cases hu : 0 ≤ u
    · rw [intervalIntegral.integral_of_le hu]
      rw [← Iic_union_Ioc_eq_Iic hu,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrable_gaussianPDFReal 0 1).integrableOn
          (integrable_gaussianPDFReal 0 1).integrableOn,
        integral_Iic_eq_integral_Iio, h_half] at h
      linarith
    · push Not at hu
      have h_split : ∫ z in Iio (0 : ℝ), gaussianPDFReal 0 1 z =
          (∫ z in Iic u, gaussianPDFReal 0 1 z) + ∫ z in Ioc u 0, gaussianPDFReal 0 1 z := by
        rw [← integral_Iic_eq_integral_Iio, ← Iic_union_Ioc_eq_Iic hu.le,
          setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            (integrable_gaussianPDFReal 0 1).integrableOn
            (integrable_gaussianPDFReal 0 1).integrableOn]
      rw [intervalIntegral.integral_of_ge hu.le]
      linarith
  rw [h_eq]
  have hd_sub := (hasDerivAt_const t (1 / 2 : ℝ)).sub
    ((continuous_gaussianPDFReal 0 1).integral_hasStrictDerivAt 0 t).hasDerivAt
  convert hd_sub using 1
  ring

private theorem tendsto_mul_integral_Ioi_gaussianPDFReal_atTop (c : ℝ) :
    Tendsto (fun t : ℝ ↦ (t + c) * ∫ z in Ioi t, gaussianPDFReal 0 1 z) atTop (𝓝 0) := by
  have hint_z : Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by positivity)
      (s := 1) (by norm_num)
    have h_eq : (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) =
        fun z ↦ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
          (z ^ (1 : ℝ) * Real.exp (-(1 / 2) * z ^ 2)) := by
      ext z
      rw [gaussianPDFReal_def, Real.rpow_one]
      simp only [NNReal.coe_one, mul_one]
      ring_nf
    rw [h_eq]
    exact h.const_mul _
  have hint : Integrable (fun z : ℝ ↦ (z + |c|) * gaussianPDFReal 0 1 z) := by
    have h_eq : (fun z : ℝ ↦ (z + |c|) * gaussianPDFReal 0 1 z) =
        fun z ↦ z * gaussianPDFReal 0 1 z + |c| * gaussianPDFReal 0 1 z := by
      ext z; ring
    rw [h_eq]
    exact hint_z.add ((integrable_gaussianPDFReal 0 1).const_mul |c|)
  have h_tendsto := tendsto_setIntegral_Ioi_atTop hint.norm fun z ↦ norm_nonneg _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun t : ℝ ↦ (t + c) * ∫ z in Ioi t, gaussianPDFReal 0 1 z)
    tendsto_const_nhds h_tendsto ?_ ?_
  · filter_upwards [eventually_ge_atTop (-c)] with t ht
    exact mul_nonneg (by linarith)
      (setIntegral_nonneg measurableSet_Ioi fun z _ ↦ gaussianPDFReal_nonneg _ _ _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).integrableOn.const_mul _)
      hint.norm.integrableOn measurableSet_Ioi fun z hz ↦ ?_
    rw [mem_Ioi] at hz
    have h1 : t + c ≤ z + |c| := by linarith [le_abs_self c, hz]
    exact (mul_le_mul_of_nonneg_right h1 (gaussianPDFReal_nonneg 0 1 z)).trans
      (Real.le_norm_self _)

private theorem tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have h_eq : gaussianPDFReal 0 1 =
      fun u ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-((1 / 2) * u ^ 2)) := by
    ext u
    rw [gaussianPDFReal_zero_one]
    ring_nf
  rw [h_eq]
  simpa using tendsto_const_nhds.mul
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop (by norm_num)))))

private theorem tail_hazard_bound_zero {t : ℝ} (ht : 0 ≤ t) :
    gaussianPDFReal 0 1 t ≤
      (t + Real.sqrt (2 / Real.pi)) * ∫ z in Ioi t, gaussianPDFReal 0 1 z := by
  set c : ℝ := Real.sqrt (2 / Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  set Θ : ℝ → ℝ := fun u ↦
    (u + c) * (∫ z in Ioi u, gaussianPDFReal 0 1 z) - gaussianPDFReal 0 1 u
  set Θ' : ℝ → ℝ := fun u ↦
    (∫ z in Ioi u, gaussianPDFReal 0 1 z) - c * gaussianPDFReal 0 1 u
  have hΘ_deriv : ∀ u : ℝ, HasDerivAt Θ (Θ' u) u := by
    intro u
    have hd1 := ((hasDerivAt_id u).add_const c).mul (hasDerivAt_integral_Ioi_gaussianPDFReal u)
    have hd2 := hasDerivAt_gaussianPDFReal 0 1 u
    have hsub := hd1.sub hd2
    have hval : (1 * ∫ z in Ioi u, gaussianPDFReal 0 1 z) +
        (id u + c) * -gaussianPDFReal 0 1 u - -(u - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 u =
        Θ' u := by
      dsimp [Θ']
      simp only [sub_zero, div_one]
      ring
    rwa [hval] at hsub
  have hΘ'_deriv : ∀ u : ℝ, HasDerivAt Θ' ((c * u - 1) * gaussianPDFReal 0 1 u) u := by
    intro u
    have hd1 := hasDerivAt_integral_Ioi_gaussianPDFReal u
    have hd2 := (hasDerivAt_gaussianPDFReal 0 1 u).const_mul c
    have hsub := hd1.sub hd2
    have hval : -gaussianPDFReal 0 1 u - c * (-(u - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 u) =
        (c * u - 1) * gaussianPDFReal 0 1 u := by
      simp only [sub_zero, NNReal.coe_one, div_one]
      ring
    rwa [hval] at hsub
  have hΘ_cont : Continuous Θ :=
    continuous_iff_continuousAt.mpr fun u ↦ (hΘ_deriv u).continuousAt
  have hΘ'_cont : Continuous Θ' :=
    continuous_iff_continuousAt.mpr fun u ↦ (hΘ'_deriv u).continuousAt
  have hΘ_zero : Θ 0 = 0 := by
    dsimp [Θ, c]
    rw [zero_add, integral_Ioi_zero_gaussianPDFReal, gaussianPDFReal_zero_one]
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : Real.sqrt (2 / Real.pi) * (1 / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hspi, hs2_ne]
      linarith
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
    rw [h1, sub_self]
  have hΘ_tendsto : Tendsto Θ atTop (𝓝 0) := by
    simpa [Θ] using (tendsto_mul_integral_Ioi_gaussianPDFReal_atTop c).sub
      tendsto_gaussianPDFReal_zero_one_atTop
  have hΘ'_tendsto : Tendsto Θ' atTop (𝓝 0) := by
    simpa [Θ'] using
      (tendsto_setIntegral_Ioi_atTop (integrable_gaussianPDFReal 0 1)
        (gaussianPDFReal_nonneg 0 1)).sub
        (tendsto_const_nhds.mul tendsto_gaussianPDFReal_zero_one_atTop)
  have hΘ'_mono_tail : MonotoneOn Θ' (Ici (1 / c)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici (1 / c)) hΘ'_cont.continuousOn
      (fun u _ ↦ (hΘ'_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Ici, mem_Ioi] at hu
    rw [(hΘ'_deriv u).deriv]
    refine mul_nonneg ?_ (gaussianPDFReal_nonneg 0 1 u)
    have hcu : 1 ≤ c * u := by
      have h1 := (div_le_iff₀' hc_pos).mp hu.le
      linarith
    linarith
  have hΘ'_nonpos_tail : ∀ u ≥ 1 / c, Θ' u ≤ 0 := by
    intro u hu
    have hu_nonneg : 0 ≤ u := le_trans (by positivity) hu
    have h_arg : Tendsto (fun s : ℝ ↦ u + max 0 s) atTop atTop :=
      tendsto_atTop_mono (fun s ↦ le_trans (le_max_right 0 s) (le_add_of_nonneg_left hu_nonneg))
        tendsto_id
    have h_shift : Tendsto (fun s : ℝ ↦ Θ' (u + max 0 s)) atTop (𝓝 0) :=
      hΘ'_tendsto.comp h_arg
    refine ge_of_tendsto h_shift ?_
    filter_upwards with s
    exact hΘ'_mono_tail hu (le_trans hu (le_add_of_nonneg_right (le_max_left 0 s)))
      (le_add_of_nonneg_right (le_max_left 0 s))
  have hΘ'_anti_head : AntitoneOn Θ' (Icc 0 (1 / c)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / c)) hΘ'_cont.continuousOn
      (fun u _ ↦ (hΘ'_deriv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [interior_Icc, mem_Ioo] at hu
    rw [(hΘ'_deriv u).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (gaussianPDFReal_nonneg 0 1 u)
    have hcu : c * u ≤ 1 := by
      have h1 := (le_div_iff₀' hc_pos).mp hu.2.le
      linarith
    linarith
  have hΘ'_zero_pos : 0 ≤ Θ' 0 := by
    dsimp [Θ', c]
    rw [integral_Ioi_zero_gaussianPDFReal, gaussianPDFReal_zero_one]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hprod : Real.sqrt (2 / Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ = 1 / Real.pi := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
      have hspi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
      have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
      have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hspi_ne, hs2_ne]
      linarith
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
    rw [hprod]
    have hpi3 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hinv : 1 / Real.pi ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpi3
    linarith
  obtain ⟨t_star, ht_star_mem, ht_star_eq⟩ := intermediate_value_Icc'
    (by positivity : (0 : ℝ) ≤ 1 / c) hΘ'_cont.continuousOn
    ⟨hΘ'_nonpos_tail (1 / c) le_rfl, hΘ'_zero_pos⟩
  have hΘ_nonneg : ∀ u ≥ 0, 0 ≤ Θ u := by
    intro u hu
    by_cases hu_le : u ≤ t_star
    · have h_mono : MonotoneOn Θ (Icc 0 t_star) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t_star) hΘ_cont.continuousOn
          (fun y _ ↦ (hΘ_deriv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
        rw [interior_Icc, mem_Ioo] at hy
        rw [(hΘ_deriv y).deriv, ← ht_star_eq]
        exact hΘ'_anti_head ⟨hy.1.le, le_trans hy.2.le ht_star_mem.2⟩ ht_star_mem hy.2.le
      rw [← hΘ_zero]
      exact h_mono ⟨le_rfl, ht_star_mem.1⟩ ⟨hu, hu_le⟩ hu
    · push Not at hu_le
      have h_anti : AntitoneOn Θ (Ici t_star) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici t_star) hΘ_cont.continuousOn
          (fun y _ ↦ (hΘ_deriv y).differentiableAt.differentiableWithinAt) fun y hy ↦ ?_
        rw [interior_Ici, mem_Ioi] at hy
        rw [(hΘ_deriv y).deriv]
        by_cases hy_head : y ≤ 1 / c
        · rw [← ht_star_eq]
          exact hΘ'_anti_head ht_star_mem ⟨le_trans ht_star_mem.1 hy.le, hy_head⟩ hy.le
        · push Not at hy_head
          exact hΘ'_nonpos_tail y hy_head.le
      refine le_of_tendsto hΘ_tendsto ?_
      filter_upwards [eventually_ge_atTop u] with y hy
      exact h_anti hu_le.le (le_trans hu_le.le hy) hy
  linarith [hΘ_nonneg t ht]

private theorem trunc_hazard_bound_nonneg {z₀ β : ℝ} (hz₀ : 0 ≤ z₀) (hβ : z₀ ≤ β) :
    gaussianPDFReal 0 1 z₀ - gaussianPDFReal 0 1 β ≤
      (z₀ + Real.sqrt (2 / Real.pi)) * ∫ z in z₀..β, gaussianPDFReal 0 1 z := by
  set c : ℝ := Real.sqrt (2 / Real.pi)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  set Ψ : ℝ → ℝ := fun b ↦
    (z₀ + c) * (∫ z in z₀..b, gaussianPDFReal 0 1 z) -
      (gaussianPDFReal 0 1 z₀ - gaussianPDFReal 0 1 b)
  have hΨ_deriv : ∀ b : ℝ, HasDerivAt Ψ ((z₀ + c - b) * gaussianPDFReal 0 1 b) b := by
    intro b
    have hd1 :=
      ((continuous_gaussianPDFReal 0 1).integral_hasStrictDerivAt z₀ b).hasDerivAt.const_mul
        (z₀ + c)
    have hd2 := hasDerivAt_gaussianPDFReal 0 1 b
    have hsub := hd1.sub ((hasDerivAt_const b (gaussianPDFReal 0 1 z₀)).sub hd2)
    have hval : (z₀ + c) * gaussianPDFReal 0 1 b -
        (0 - -(b - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 b) =
        (z₀ + c - b) * gaussianPDFReal 0 1 b := by
      simp only [sub_zero, NNReal.coe_one, div_one]
      ring
    rwa [hval] at hsub
  have hΨ_cont : Continuous Ψ :=
    continuous_iff_continuousAt.mpr fun b ↦ (hΨ_deriv b).continuousAt
  have hΨ_zero : Ψ z₀ = 0 := by simp [Ψ]
  by_cases hβ_head : β ≤ z₀ + c
  · have h_mono : MonotoneOn Ψ (Icc z₀ (z₀ + c)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc z₀ (z₀ + c)) hΨ_cont.continuousOn
        (fun b _ ↦ (hΨ_deriv b).differentiableAt.differentiableWithinAt) fun b hb ↦ ?_
      rw [interior_Icc, mem_Ioo] at hb
      rw [(hΨ_deriv b).deriv]
      exact mul_nonneg (by linarith [hb.2]) (gaussianPDFReal_nonneg 0 1 b)
    have h0 : 0 ≤ Ψ β := by
      rw [← hΨ_zero]
      exact h_mono ⟨le_rfl, by linarith⟩ ⟨hβ, hβ_head⟩ hβ
    linarith
  · push Not at hβ_head
    have h_anti : AntitoneOn Ψ (Ici (z₀ + c)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici (z₀ + c)) hΨ_cont.continuousOn
        (fun b _ ↦ (hΨ_deriv b).differentiableAt.differentiableWithinAt) fun b hb ↦ ?_
      rw [interior_Ici, mem_Ioi] at hb
      rw [(hΨ_deriv b).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hb]) (gaussianPDFReal_nonneg 0 1 b)
    have h_tendsto : Tendsto Ψ atTop
        (𝓝 ((z₀ + c) * (∫ z in Ioi z₀, gaussianPDFReal 0 1 z) - gaussianPDFReal 0 1 z₀)) := by
      have h_int_lim : Tendsto (fun b : ℝ ↦ ∫ z in z₀..b, gaussianPDFReal 0 1 z) atTop
          (𝓝 (∫ z in Ioi z₀, gaussianPDFReal 0 1 z)) := by
        have h1 := tendsto_setIntegral_Iic_atTop (integrable_gaussianPDFReal 0 1)
          (gaussianPDFReal_nonneg 0 1)
        have h_eq : ∀ᶠ b in atTop,
            (∫ z in Iic b, gaussianPDFReal 0 1 z) - (∫ z in Iic z₀, gaussianPDFReal 0 1 z) =
              ∫ z in z₀..b, gaussianPDFReal 0 1 z := by
          filter_upwards [eventually_ge_atTop z₀] with b hb
          rw [intervalIntegral.integral_of_le hb, ← Iic_union_Ioc_eq_Iic hb,
            setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              (integrable_gaussianPDFReal 0 1).integrableOn
              (integrable_gaussianPDFReal 0 1).integrableOn]
          ring
        have h_lim2 :=
          (h1.sub (tendsto_const_nhds (x := ∫ z in Iic z₀, gaussianPDFReal 0 1 z))).congr' h_eq
        have h_tot := integral_add_compl (measurableSet_Iic (a := z₀))
          (integrable_gaussianPDFReal 0 1)
        rw [compl_Iic] at h_tot
        convert h_lim2 using 2
        linarith
      simpa [Ψ] using (tendsto_const_nhds.mul h_int_lim).sub
        (tendsto_const_nhds.sub tendsto_gaussianPDFReal_zero_one_atTop)
    have h_lim_nonneg : 0 ≤ (z₀ + c) * (∫ z in Ioi z₀, gaussianPDFReal 0 1 z) -
        gaussianPDFReal 0 1 z₀ := by
      linarith [tail_hazard_bound_zero hz₀]
    have h0 : 0 ≤ Ψ β := le_trans h_lim_nonneg (le_of_tendsto h_tendsto (by
      filter_upwards [eventually_ge_atTop β] with b hb
      exact h_anti hβ_head.le (le_trans hβ_head.le hb) hb))
    linarith

private theorem integral_mul_gaussianPDFReal_zero_one (a b : ℝ) :
    ∫ z in a..b, z * gaussianPDFReal 0 1 z =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b := by
  have hint : IntervalIntegrable
      (fun z : ℝ ↦ -(-(z - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 z)) volume a b := by
    have h0 : IntervalIntegrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) volume a b :=
      (continuous_id.mul (continuous_gaussianPDFReal 0 1)).intervalIntegrable a b
    refine h0.congr fun z _ ↦ by simp
  have h : ∫ z in a..b, -(-(z - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 z) =
      (-gaussianPDFReal 0 1) b - (-gaussianPDFReal 0 1) a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ (hasDerivAt_gaussianPDFReal 0 1 z).neg) hint
  have h_eq : (fun z : ℝ ↦ -(-(z - 0) / ((1 : ℝ≥0) : ℝ) * gaussianPDFReal 0 1 z)) =
      fun z ↦ z * gaussianPDFReal 0 1 z := by
    ext z; simp
  rw [h_eq] at h
  simp only [Pi.neg_apply] at h
  linarith

private theorem truncNormMean_mem_Ioo {α β : ℝ} (hαβ : α < β) :
    truncNormMean 0 1 α β ∈ Ioo α β := by
  have hZ := truncNormMass_pos (v := 1) zero_lt_one hαβ 0
  rw [truncNormMean, mem_Ioo]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hZ]
    have h_diff : 0 < ∫ z in α..β, (z - α) * gaussianPDFReal 0 1 z := by
      rw [intervalIntegral.integral_of_le hαβ.le]
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦
          mul_nonneg (sub_nonneg.mpr hz.1.le) (gaussianPDFReal_nonneg 0 1 z))
        ((continuous_id.sub continuous_const).mul
          (continuous_gaussianPDFReal 0 1)).integrableOn_Ioc]
      have hsub : Ioo α β ⊆
          Function.support (fun z ↦ (z - α) * gaussianPDFReal 0 1 z) ∩ Ioc α β := by
        intro z hz
        refine ⟨?_, Ioo_subset_Ioc_self hz⟩
        simp [ne_of_gt (sub_pos.mpr hz.1), (gaussianPDFReal_pos 0 1 z one_ne_zero).ne']
      have h_vol : (volume.restrict (Ioc α β)) (Ioo α β) = volume (Ioo α β) := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self]
      have h_pos : 0 < (volume.restrict (Ioc α β)) (Ioo α β) := by
        rw [h_vol, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hαβ)
      exact h_pos.trans_le (measure_mono fun z hz ↦ (hsub hz).1)
    have h_split : ∫ z in α..β, (z - α) * gaussianPDFReal 0 1 z =
        (∫ z in α..β, z * gaussianPDFReal 0 1 z) - α * truncNormMass 0 1 α β := by
      have h1 : IntervalIntegrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) volume α β :=
        (continuous_id.mul (continuous_gaussianPDFReal 0 1)).intervalIntegrable α β
      have h2 : IntervalIntegrable (fun z : ℝ ↦ α * gaussianPDFReal 0 1 z) volume α β :=
        ((continuous_gaussianPDFReal 0 1).const_mul α).intervalIntegrable α β
      have heq : (fun z : ℝ ↦ (z - α) * gaussianPDFReal 0 1 z) =
          fun z ↦ z * gaussianPDFReal 0 1 z - α * gaussianPDFReal 0 1 z := by ext z; ring
      rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
      rfl
    linarith
  · rw [div_lt_iff₀ hZ]
    have h_diff : 0 < ∫ z in α..β, (β - z) * gaussianPDFReal 0 1 z := by
      rw [intervalIntegral.integral_of_le hαβ.le]
      rw [integral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦
          mul_nonneg (sub_nonneg.mpr hz.2) (gaussianPDFReal_nonneg 0 1 z))
        ((continuous_const.sub continuous_id).mul
          (continuous_gaussianPDFReal 0 1)).integrableOn_Ioc]
      have hsub : Ioo α β ⊆
          Function.support (fun z ↦ (β - z) * gaussianPDFReal 0 1 z) ∩ Ioc α β := by
        intro z hz
        refine ⟨?_, Ioo_subset_Ioc_self hz⟩
        simp [ne_of_gt (sub_pos.mpr hz.2), (gaussianPDFReal_pos 0 1 z one_ne_zero).ne']
      have h_vol : (volume.restrict (Ioc α β)) (Ioo α β) = volume (Ioo α β) := by
        rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioc_self]
      have h_pos : 0 < (volume.restrict (Ioc α β)) (Ioo α β) := by
        rw [h_vol, Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hαβ)
      exact h_pos.trans_le (measure_mono fun z hz ↦ (hsub hz).1)
    have h_split : ∫ z in α..β, (β - z) * gaussianPDFReal 0 1 z =
        β * truncNormMass 0 1 α β - ∫ z in α..β, z * gaussianPDFReal 0 1 z := by
      have h1 : IntervalIntegrable (fun z : ℝ ↦ β * gaussianPDFReal 0 1 z) volume α β :=
        ((continuous_gaussianPDFReal 0 1).const_mul β).intervalIntegrable α β
      have h2 : IntervalIntegrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) volume α β :=
        (continuous_id.mul (continuous_gaussianPDFReal 0 1)).intervalIntegrable α β
      have heq : (fun z : ℝ ↦ (β - z) * gaussianPDFReal 0 1 z) =
          fun z ↦ β * gaussianPDFReal 0 1 z - z * gaussianPDFReal 0 1 z := by ext z; ring
      rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
      rfl
    linarith

private theorem truncNormMass_right_le_left_of_mean_nonneg {α β : ℝ} (hαβ : α < β)
    (hz_nonneg : 0 ≤ truncNormMean 0 1 α β) :
    (∫ z in truncNormMean 0 1 α β..β, gaussianPDFReal 0 1 z) ≤
      ∫ z in α..truncNormMean 0 1 α β, gaussianPDFReal 0 1 z := by
  set z₀ := truncNormMean 0 1 α β
  have hz₀_mem := truncNormMean_mem_Ioo hαβ
  have hZ := truncNormMass_pos (v := 1) zero_lt_one hαβ 0
  set Lm := z₀ - α
  set Lp := β - z₀
  have hLm : 0 < Lm := sub_pos.mpr hz₀_mem.1
  have hLp : 0 < Lp := sub_pos.mpr hz₀_mem.2
  let fp : ℝ → ℝ := fun u ↦ gaussianPDFReal 0 1 (z₀ + u)
  let fm : ℝ → ℝ := fun u ↦ gaussianPDFReal 0 1 (z₀ - u)
  have h_le_f : ∀ u ≥ 0, fp u ≤ fm u := by
    intro u hu
    dsimp [fp, fm]
    rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    nlinarith
  have h_int_P : (∫ z in z₀..β, gaussianPDFReal 0 1 z) = ∫ u in (0 : ℝ)..Lp, fp u := by
    have h := intervalIntegral.integral_comp_add_left (gaussianPDFReal 0 1) z₀ (a := 0) (b := Lp)
    dsimp [Lp] at h
    simp only [add_zero, add_sub_cancel] at h
    exact h.symm
  have h_int_Q : (∫ z in α..z₀, gaussianPDFReal 0 1 z) = ∫ u in (0 : ℝ)..Lm, fm u := by
    have h := intervalIntegral.integral_comp_sub_left (gaussianPDFReal 0 1) z₀ (a := 0) (b := Lm)
    dsimp [Lm] at h
    simp only [sub_zero, sub_sub_cancel] at h
    exact h.symm
  have h_mom : ∫ u in (0 : ℝ)..Lp, u * fp u = ∫ u in (0 : ℝ)..Lm, u * fm u := by
    have h_zero : ∫ z in α..β, (z - z₀) * gaussianPDFReal 0 1 z = 0 := by
      have h1 : IntervalIntegrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) volume α β :=
        (continuous_id.mul (continuous_gaussianPDFReal 0 1)).intervalIntegrable α β
      have h2 : IntervalIntegrable (fun z : ℝ ↦ z₀ * gaussianPDFReal 0 1 z) volume α β :=
        ((continuous_gaussianPDFReal 0 1).const_mul z₀).intervalIntegrable α β
      have heq : (fun z : ℝ ↦ (z - z₀) * gaussianPDFReal 0 1 z) =
          fun z ↦ z * gaussianPDFReal 0 1 z - z₀ * gaussianPDFReal 0 1 z := by ext z; ring
      rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
      have hz₀_def : z₀ * truncNormMass 0 1 α β = ∫ z in α..β, z * gaussianPDFReal 0 1 z := by
        dsimp [z₀]
        rw [truncNormMean, div_mul_cancel₀ _ hZ.ne']
      change (∫ z in α..β, z * gaussianPDFReal 0 1 z) - z₀ * truncNormMass 0 1 α β = 0
      linarith
    have hint_sub : ∀ x y, IntervalIntegrable (fun z ↦ (z - z₀) * gaussianPDFReal 0 1 z)
        volume x y := fun x y ↦
      ((continuous_id.sub continuous_const).mul
        (continuous_gaussianPDFReal 0 1)).intervalIntegrable x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub α z₀) (hint_sub z₀ β)]
      at h_zero
    have h_right :
        ∫ z in z₀..β, (z - z₀) * gaussianPDFReal 0 1 z = ∫ u in (0 : ℝ)..Lp, u * fp u := by
      have h := intervalIntegral.integral_comp_add_left
        (fun z ↦ (z - z₀) * gaussianPDFReal 0 1 z) z₀ (a := 0) (b := Lp)
      dsimp [Lp] at h
      simp only [add_zero, add_sub_cancel] at h
      have heq : (fun x : ℝ ↦ (z₀ + x - z₀) * gaussianPDFReal 0 1 (z₀ + x)) =
          fun x ↦ x * fp x := by ext x; dsimp [fp]; ring
      rw [heq] at h
      exact h.symm
    have h_left :
        ∫ z in α..z₀, (z - z₀) * gaussianPDFReal 0 1 z = -∫ u in (0 : ℝ)..Lm, u * fm u := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun z ↦ (z - z₀) * gaussianPDFReal 0 1 z) z₀ (a := 0) (b := Lm)
      have heq : (fun u : ℝ ↦ (z₀ - u - z₀) * gaussianPDFReal 0 1 (z₀ - u)) =
          fun u ↦ -(u * fm u) := by ext u; dsimp [fm]; ring
      rw [heq, intervalIntegral.integral_neg] at h
      dsimp [Lm] at h
      simp only [sub_zero, sub_sub_cancel] at h
      exact h.symm
    linarith
  rw [h_int_P, h_int_Q]
  have hfp_int : ∀ x y, IntervalIntegrable fp volume x y := fun x y ↦
    ((continuous_gaussianPDFReal 0 1).comp
      (continuous_const.add continuous_id)).intervalIntegrable x y
  have hfm_int : ∀ x y, IntervalIntegrable fm volume x y := fun x y ↦
    ((continuous_gaussianPDFReal 0 1).comp
      (continuous_const.sub continuous_id)).intervalIntegrable x y
  by_cases h_cmp : Lp ≤ Lm
  · calc ∫ u in (0 : ℝ)..Lp, fp u
        ≤ ∫ u in (0 : ℝ)..Lp, fm u :=
          intervalIntegral.integral_mono_on hLp.le (hfp_int 0 Lp) (hfm_int 0 Lp)
            fun u hu ↦ h_le_f u hu.1
      _ ≤ ∫ u in (0 : ℝ)..Lm, fm u :=
          intervalIntegral.integral_mono_interval le_rfl hLp.le h_cmp
            (ae_of_all _ fun u ↦ gaussianPDFReal_nonneg _ _ _) (hfm_int 0 Lm)
  · push Not at h_cmp
    have hufp_int : ∀ x y, IntervalIntegrable (fun u ↦ u * fp u) volume x y := fun x y ↦
      (continuous_id.mul ((continuous_gaussianPDFReal 0 1).comp
        (continuous_const.add continuous_id))).intervalIntegrable x y
    have hufm_int : ∀ x y, IntervalIntegrable (fun u ↦ u * fm u) volume x y := fun x y ↦
      (continuous_id.mul ((continuous_gaussianPDFReal 0 1).comp
        (continuous_const.sub continuous_id))).intervalIntegrable x y
    have hudiff_int : IntervalIntegrable (fun u ↦ u * (fm u - fp u)) volume 0 Lm :=
      (continuous_id.mul (((continuous_gaussianPDFReal 0 1).comp
        (continuous_const.sub continuous_id)).sub
        ((continuous_gaussianPDFReal 0 1).comp
          (continuous_const.add continuous_id)))).intervalIntegrable 0 Lm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfp_int 0 Lm) (hfp_int Lm Lp)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hufp_int 0 Lm) (hufp_int Lm Lp)]
      at h_mom
    have h_tail_le : ∫ u in Lm..Lp, fp u ≤ ∫ u in (0 : ℝ)..Lm, (fm u - fp u) := by
      have h1 : Lm * ∫ u in Lm..Lp, fp u ≤ ∫ u in Lm..Lp, u * fp u := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on h_cmp.le
          ((hfp_int Lm Lp).const_mul Lm) (hufp_int Lm Lp) fun u hu ↦ ?_
        exact mul_le_mul_of_nonneg_right hu.1 (gaussianPDFReal_nonneg _ _ _)
      have h2 : ∫ u in (0 : ℝ)..Lm, u * (fm u - fp u) ≤ Lm * ∫ u in (0 : ℝ)..Lm, (fm u - fp u) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hLm.le
          hudiff_int ((hfm_int 0 Lm).sub (hfp_int 0 Lm) |>.const_mul Lm) fun u hu ↦ ?_
        exact mul_le_mul_of_nonneg_right hu.2 (sub_nonneg.mpr (h_le_f u hu.1))
      have h3 : ∫ u in Lm..Lp, u * fp u = ∫ u in (0 : ℝ)..Lm, u * (fm u - fp u) := by
        have heq : (fun u ↦ u * (fm u - fp u)) = fun u ↦ u * fm u - u * fp u := by ext u; ring
        rw [heq, intervalIntegral.integral_sub (hufm_int 0 Lm) (hufp_int 0 Lm)]
        linarith
      have h4 : Lm * ∫ u in Lm..Lp, fp u ≤ Lm * ∫ u in (0 : ℝ)..Lm, (fm u - fp u) := by linarith
      exact le_of_mul_le_mul_left h4 hLm
    rw [intervalIntegral.integral_sub (hfm_int 0 Lm) (hfp_int 0 Lm)] at h_tail_le
    linarith

private theorem stdTruncNorm_meanAbsDev_le_of_nonneg {α β : ℝ} (hαβ : α < β)
    (hz_nonneg : 0 ≤ truncNormMean 0 1 α β) :
    (∫ z in α..β, gaussianPDFReal 0 1 z * |z - truncNormMean 0 1 α β|) /
        truncNormMass 0 1 α β ≤
      Real.sqrt (2 / Real.pi) := by
  set z₀ := truncNormMean 0 1 α β
  have hz₀_mem := truncNormMean_mem_Ioo hαβ
  have hZ := truncNormMass_pos (v := 1) zero_lt_one hαβ 0
  set P := ∫ z in z₀..β, gaussianPDFReal 0 1 z
  set Q := ∫ z in α..z₀, gaussianPDFReal 0 1 z
  have hP_pos : 0 < P := truncNormMass_pos (v := 1) zero_lt_one hz₀_mem.2 0
  have hZ_split : truncNormMass 0 1 α β = Q + P := by
    rw [truncNormMass, ← intervalIntegral.integral_add_adjacent_intervals
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable α z₀)
      ((continuous_gaussianPDFReal 0 1).intervalIntegrable z₀ β)]
  have hP_le_Q := truncNormMass_right_le_left_of_mean_nonneg hαβ hz_nonneg
  have h2P_le_Z : 2 * P ≤ truncNormMass 0 1 α β := by linarith
  have h_abs_eq : ∫ z in α..β, gaussianPDFReal 0 1 z * |z - z₀| =
      2 * (gaussianPDFReal 0 1 z₀ - gaussianPDFReal 0 1 β - z₀ * P) := by
    have hint_abs : ∀ x y, IntervalIntegrable (fun z ↦ gaussianPDFReal 0 1 z * |z - z₀|)
        volume x y := fun x y ↦
      ((continuous_gaussianPDFReal 0 1).mul
        (continuous_id.sub continuous_const).abs).intervalIntegrable x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_abs α z₀) (hint_abs z₀ β)]
    have h_left : ∫ z in α..z₀, gaussianPDFReal 0 1 z * |z - z₀| =
        ∫ z in α..z₀, (z₀ - z) * gaussianPDFReal 0 1 z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hz₀_mem.1.le] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2), neg_sub, mul_comm]
    have h_right : ∫ z in z₀..β, gaussianPDFReal 0 1 z * |z - z₀| =
        ∫ z in z₀..β, (z - z₀) * gaussianPDFReal 0 1 z := by
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [Set.uIcc_of_le hz₀_mem.2.le] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1), mul_comm]
    have h_zero : ∫ z in α..β, (z - z₀) * gaussianPDFReal 0 1 z = 0 := by
      have h1 : IntervalIntegrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) volume α β :=
        (continuous_id.mul (continuous_gaussianPDFReal 0 1)).intervalIntegrable α β
      have h2 : IntervalIntegrable (fun z : ℝ ↦ z₀ * gaussianPDFReal 0 1 z) volume α β :=
        ((continuous_gaussianPDFReal 0 1).const_mul z₀).intervalIntegrable α β
      have heq : (fun z : ℝ ↦ (z - z₀) * gaussianPDFReal 0 1 z) =
          fun z ↦ z * gaussianPDFReal 0 1 z - z₀ * gaussianPDFReal 0 1 z := by ext z; ring
      rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
      have hz₀_def : z₀ * truncNormMass 0 1 α β = ∫ z in α..β, z * gaussianPDFReal 0 1 z := by
        dsimp [z₀]
        rw [truncNormMean, div_mul_cancel₀ _ hZ.ne']
      change (∫ z in α..β, z * gaussianPDFReal 0 1 z) - z₀ * truncNormMass 0 1 α β = 0
      linarith
    have hint_sub : ∀ x y, IntervalIntegrable (fun z ↦ (z - z₀) * gaussianPDFReal 0 1 z)
        volume x y := fun x y ↦
      ((continuous_id.sub continuous_const).mul
        (continuous_gaussianPDFReal 0 1)).intervalIntegrable x y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub α z₀) (hint_sub z₀ β)]
      at h_zero
    have h_eval : ∫ z in z₀..β, (z - z₀) * gaussianPDFReal 0 1 z =
        gaussianPDFReal 0 1 z₀ - gaussianPDFReal 0 1 β - z₀ * P := by
      have h1 : IntervalIntegrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) volume z₀ β :=
        (continuous_id.mul (continuous_gaussianPDFReal 0 1)).intervalIntegrable z₀ β
      have h2 : IntervalIntegrable (fun z : ℝ ↦ z₀ * gaussianPDFReal 0 1 z) volume z₀ β :=
        ((continuous_gaussianPDFReal 0 1).const_mul z₀).intervalIntegrable z₀ β
      have heq : (fun z : ℝ ↦ (z - z₀) * gaussianPDFReal 0 1 z) =
          fun z ↦ z * gaussianPDFReal 0 1 z - z₀ * gaussianPDFReal 0 1 z := by ext z; ring
      rw [heq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        integral_mul_gaussianPDFReal_zero_one]
    have h_flip : ∫ z in α..z₀, (z₀ - z) * gaussianPDFReal 0 1 z =
        -(∫ z in α..z₀, (z - z₀) * gaussianPDFReal 0 1 z) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      ring
    rw [h_left, h_right, h_flip]
    linarith
  have h_haz := trunc_hazard_bound_nonneg hz_nonneg hz₀_mem.2.le
  rw [h_abs_eq, div_le_iff₀ hZ]
  calc 2 * (gaussianPDFReal 0 1 z₀ - gaussianPDFReal 0 1 β - z₀ * P)
      ≤ Real.sqrt (2 / Real.pi) * (2 * P) := by linarith
    _ ≤ Real.sqrt (2 / Real.pi) * truncNormMass 0 1 α β :=
        mul_le_mul_of_nonneg_left h2P_le_Z (Real.sqrt_nonneg _)

private theorem stdTruncNorm_meanAbsDev_le {α β : ℝ} (hαβ : α < β) :
    (∫ z in α..β, gaussianPDFReal 0 1 z * |z - truncNormMean 0 1 α β|) /
        truncNormMass 0 1 α β ≤
      Real.sqrt (2 / Real.pi) := by
  by_cases hz : 0 ≤ truncNormMean 0 1 α β
  · exact stdTruncNorm_meanAbsDev_le_of_nonneg hαβ hz
  · push Not at hz
    have h_mass_neg : truncNormMass 0 1 (-β) (-α) = truncNormMass 0 1 α β := by
      have h := intervalIntegral.integral_comp_neg (gaussianPDFReal 0 1) (a := -β) (b := -α)
      simp only [neg_neg, gaussianPDFReal_zero_neg] at h
      exact h
    have h_mean_neg : truncNormMean 0 1 (-β) (-α) = -truncNormMean 0 1 α β := by
      rw [truncNormMean, truncNormMean, h_mass_neg]
      have h := intervalIntegral.integral_comp_neg (fun z ↦ z * gaussianPDFReal 0 1 z)
        (a := -β) (b := -α)
      have heq : (fun z : ℝ ↦ -z * gaussianPDFReal 0 1 (-z)) =
          fun z ↦ -(z * gaussianPDFReal 0 1 z) := by
        ext z; rw [gaussianPDFReal_zero_neg]; ring
      simp only [neg_neg] at h
      rw [heq, intervalIntegral.integral_neg] at h
      have h_int_neg : ∫ x in (-β)..(-α), x * gaussianPDFReal 0 1 x =
          -∫ x in α..β, x * gaussianPDFReal 0 1 x := by linarith
      rw [h_int_neg, neg_div]
    have h_mad_neg :
        (∫ z in (-β)..(-α), gaussianPDFReal 0 1 z * |z - truncNormMean 0 1 (-β) (-α)|) =
          ∫ z in α..β, gaussianPDFReal 0 1 z * |z - truncNormMean 0 1 α β| := by
      rw [h_mean_neg]
      have h := intervalIntegral.integral_comp_neg
        (fun z ↦ gaussianPDFReal 0 1 z * |z - truncNormMean 0 1 α β|) (a := -β) (b := -α)
      have heq : (fun z : ℝ ↦ gaussianPDFReal 0 1 (-z) * |-z - truncNormMean 0 1 α β|) =
          fun z ↦ gaussianPDFReal 0 1 z * |z - -truncNormMean 0 1 α β| := by
        ext z
        rw [gaussianPDFReal_zero_neg,
          show -z - truncNormMean 0 1 α β = -(z - -truncNormMean 0 1 α β) by ring, abs_neg]
      simp only [neg_neg] at h
      rw [heq] at h
      exact h
    rw [← h_mad_neg, ← h_mass_neg]
    exact stdTruncNorm_meanAbsDev_le_of_nonneg (neg_lt_neg hαβ) (by linarith)

private theorem truncNorm_meanAbsDev_le {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a b : ℝ} (hab : a < b) (m : ℝ) :
    ∫ x in a..b, truncatedNormalPDFReal m v (Icc a b) x * |x - truncNormMean m v a b| ≤
      Real.sqrt (v : ℝ) * Real.sqrt (2 / Real.pi) := by
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hv
  set α : ℝ := (a - m) / σ
  set β : ℝ := (b - m) / σ
  have hαβ : α < β := div_lt_div_of_pos_right (sub_lt_sub_right hab m) hσ
  have h_sub_id : ∀ f : ℝ → ℝ, ∫ x in a..b, f x = σ * ∫ z in α..β, f (m + σ * z) := by
    intro f
    have h := intervalIntegral.integral_comp_mul_add f hσ.ne' m (a := α) (b := β)
    have hα : σ * α + m = a := by dsimp [α]; field_simp [hσ.ne']; ring
    have hβ : σ * β + m = b := by dsimp [β]; field_simp [hσ.ne']; ring
    rw [hα, hβ] at h
    have heq : (fun z : ℝ ↦ f (σ * z + m)) = fun z ↦ f (m + σ * z) := by ext z; ring_nf
    rw [heq] at h
    simp only [smul_eq_mul] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  have h_pdf_scale : ∀ z : ℝ, gaussianPDFReal m v (m + σ * z) = gaussianPDFReal 0 1 z / σ := by
    intro z
    rw [gaussianPDFReal_eq_gaussianPDFReal_zero_one]
    have harg : (m + σ * z - m) / σ = z := by field_simp [hσ.ne']; ring
    rw [harg]
  have h_mass : truncNormMass m v a b = truncNormMass 0 1 α β := by
    rw [truncNormMass, truncNormMass, h_sub_id (gaussianPDFReal m v)]
    simp_rw [h_pdf_scale, div_eq_inv_mul, intervalIntegral.integral_const_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
  have h_mean : truncNormMean m v a b = m + σ * truncNormMean 0 1 α β := by
    rw [truncNormMean, truncNormMean, h_mass, h_sub_id (fun x ↦ x * gaussianPDFReal m v x)]
    have heq : (fun z : ℝ ↦ (m + σ * z) * gaussianPDFReal m v (m + σ * z)) =
        fun z ↦ σ⁻¹ * (m * gaussianPDFReal 0 1 z + σ * (z * gaussianPDFReal 0 1 z)) := by
      ext z
      rw [h_pdf_scale]
      field_simp [hσ.ne']
    have hint1 : IntervalIntegrable (fun z : ℝ ↦ m * gaussianPDFReal 0 1 z) volume α β :=
      ((continuous_gaussianPDFReal 0 1).const_mul m).intervalIntegrable α β
    have hint2 : IntervalIntegrable (fun z : ℝ ↦ σ * (z * gaussianPDFReal 0 1 z)) volume α β :=
      ((continuous_id.mul (continuous_gaussianPDFReal 0 1)).const_mul σ).intervalIntegrable α β
    rw [heq, intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hZ := (truncNormMass_pos (v := 1) zero_lt_one hαβ 0).ne'
    change (m * truncNormMass 0 1 α β + σ * ∫ z in α..β, z * gaussianPDFReal 0 1 z) /
      truncNormMass 0 1 α β = _
    field_simp [hZ]
  have h_congr :
      ∫ x in a..b, truncatedNormalPDFReal m v (Icc a b) x * |x - truncNormMean m v a b| =
      ∫ x in a..b,
        (gaussianPDFReal m v x / truncNormMass m v a b) * |x - truncNormMean m v a b| := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hx
    rw [truncatedNormalPDFReal_Icc_eq_div hv hab.le m hx]
  rw [h_congr, h_sub_id]
  have heq2 : (fun z : ℝ ↦
      (gaussianPDFReal m v (m + σ * z) / truncNormMass m v a b) *
        |m + σ * z - truncNormMean m v a b|) =
      fun z ↦ (gaussianPDFReal 0 1 z * |z - truncNormMean 0 1 α β|) / truncNormMass 0 1 α β := by
    ext z
    rw [h_pdf_scale, h_mass, h_mean]
    have hsub : m + σ * z - (m + σ * truncNormMean 0 1 α β) =
        σ * (z - truncNormMean 0 1 α β) := by ring
    rw [hsub, abs_mul, abs_of_pos hσ]
    field_simp [hσ.ne']
  rw [heq2, intervalIntegral.integral_div]
  exact mul_le_mul_of_nonneg_left (stdTruncNorm_meanAbsDev_le hαβ) hσ.le

end MeanAbsDevBound

section MainTheorems

/-- Total-variation Lipschitz bound with respect to the location parameter for normal
distributions of variance `v > 0` truncated to a compact interval `[a, b]` (`a < b`):
$$\mathrm{d}_{\mathrm{TV}}(\mathcal{N}_{[a,b]}(m_1, v), \mathcal{N}_{[a,b]}(m_2, v))
  \le \frac{\sqrt{2}}{\sqrt{v}\sqrt{\pi}} |m_1 - m_2|.$$ -/
theorem tvDist_truncatedNormalMeasure_Icc_le {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {a b : ℝ} (hab : a < b) (m₁ m₂ : ℝ) :
    tvDist (truncatedNormalMeasure m₁ v (Icc a b))
        (truncatedNormalMeasure m₂ v (Icc a b)) ≤
      (Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi)) * |m₁ - m₂| := by
  wlog hm : m₁ ≤ m₂ generalizing m₁ m₂
  · push Not at hm
    rw [tvDist_comm, abs_sub_comm]
    exact this (m₁ := m₂) (m₂ := m₁) hm.le
  rw [tvDist_truncatedNormalMeasure_Icc_eq hv hab m₁ m₂, abs_sub_comm m₁ m₂,
    abs_of_nonneg (sub_nonneg.mpr hm)]
  let G : ℝ → ℝ → ℝ := fun x m ↦
    truncatedNormalPDFReal m v (Icc a b) x * (x - truncNormMean m v a b) / (v : ℝ)
  let H : ℝ → ℝ → ℝ := fun x m ↦
    truncatedNormalPDFReal m v (Icc a b) x * |x - truncNormMean m v a b| / (v : ℝ)
  have h_cont_mass : Continuous fun m ↦ truncNormMass m v a b :=
    continuous_iff_continuousAt.mpr fun m ↦ (hasDerivAt_truncNormMass hv hab.le m).continuousAt
  have h_cont_mean : Continuous fun m ↦ truncNormMean m v a b := by
    have h_num : Continuous fun m ↦ ∫ x in a..b, x * gaussianPDFReal m v x := by
      have h_eq : (fun m ↦ ∫ x in a..b, x * gaussianPDFReal m v x) =
          fun m ↦ (v : ℝ) * (truncNormMass m v a b * (truncNormMean m v a b - m) / (v : ℝ)) +
            m * truncNormMass m v a b := by
        ext m
        have hZ := (truncNormMass_pos hv hab m).ne'
        rw [truncNormMean]
        field_simp [hv.ne', hZ]
        ring
      rw [h_eq]
      have h_deriv_cont : Continuous fun m ↦
          truncNormMass m v a b * (truncNormMean m v a b - m) / (v : ℝ) := by
        have h_eq2 :
            (fun m ↦ truncNormMass m v a b * (truncNormMean m v a b - m) / (v : ℝ)) =
            fun m ↦ ∫ x in a..b, (x - m) / (v : ℝ) * gaussianPDFReal m v x := by
          ext m
          have h1 : IntervalIntegrable (fun x : ℝ ↦ x * gaussianPDFReal m v x) volume a b :=
            (continuous_id.mul (continuous_gaussianPDFReal m v)).intervalIntegrable a b
          have h2 : IntervalIntegrable (fun x : ℝ ↦ m * gaussianPDFReal m v x) volume a b :=
            ((continuous_gaussianPDFReal m v).const_mul m).intervalIntegrable a b
          have heq : (fun x : ℝ ↦ (x - m) / (v : ℝ) * gaussianPDFReal m v x) =
              fun x ↦ (x * gaussianPDFReal m v x - m * gaussianPDFReal m v x) / (v : ℝ) := by
            ext x; ring
          rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_sub h1 h2,
            intervalIntegral.integral_const_mul]
          have hZ := (truncNormMass_pos hv hab m).ne'
          change _ =
            ((∫ x in a..b, x * gaussianPDFReal m v x) - m * truncNormMass m v a b) / (v : ℝ)
          rw [truncNormMean]
          field_simp [hv.ne', hZ]
        rw [h_eq2]
        have h_cont_ker : Continuous
            (Function.uncurry fun m x ↦ (x - m) / (v : ℝ) * gaussianPDFReal m v x) :=
          ((continuous_snd.sub continuous_fst).div_const (v : ℝ)).mul
            (continuous_gaussianPDFReal_uncurry v)
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h_cont_ker a b
      exact (continuous_const.mul h_deriv_cont).add (continuous_id.mul h_cont_mass)
    exact h_num.div h_cont_mass fun m ↦ (truncNormMass_pos hv hab m).ne'
  have h_cont_H : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc m₁ m₂) := by
    have h_eq : EqOn (Function.uncurry H)
        (fun p : ℝ × ℝ ↦
          (gaussianPDFReal p.2 v p.1 / truncNormMass p.2 v a b) *
            |p.1 - truncNormMean p.2 v a b| / (v : ℝ))
        (Icc a b ×ˢ Icc m₁ m₂) := by
      intro p hp
      dsimp [Function.uncurry, H]
      rw [truncatedNormalPDFReal_Icc_eq_div hv hab.le p.2 hp.1]
    refine ContinuousOn.congr ?_ h_eq
    exact (((continuous_gaussianPDFReal_uncurry v).comp (continuous_snd.prodMk continuous_fst)
      |>.div (h_cont_mass.comp continuous_snd) fun p ↦ (truncNormMass_pos hv hab p.2).ne').mul
      (continuous_fst.sub (h_cont_mean.comp continuous_snd)).abs).div_const _ |>.continuousOn
  have h_ptwise : ∀ x ∈ Icc a b,
      |truncatedNormalPDFReal m₂ v (Icc a b) x - truncatedNormalPDFReal m₁ v (Icc a b) x| ≤
        ∫ m in m₁..m₂, H x m := by
    intro x hx
    have hG_cont : Continuous fun m ↦ G x m := by
      have h_eq : (fun m ↦ G x m) = fun m ↦
          (gaussianPDFReal m v x / truncNormMass m v a b) *
            (x - truncNormMean m v a b) / (v : ℝ) := by
        ext m
        dsimp [G]
        rw [truncatedNormalPDFReal_Icc_eq_div hv hab.le m hx]
      rw [h_eq]
      exact (((continuous_gaussianPDFReal_mean v x).div h_cont_mass
        fun m ↦ (truncNormMass_pos hv hab m).ne').mul
        (continuous_const.sub h_cont_mean)).div_const _
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun m _ ↦ hasDerivAt_truncatedNormalPDFReal_mean hv hab hx m)
      (hG_cont.intervalIntegrable m₁ m₂)
    rw [← h_ftc]
    calc |∫ m in m₁..m₂, G x m|
        ≤ ∫ m in m₁..m₂, |G x m| := intervalIntegral.abs_integral_le_integral_abs hm
      _ = ∫ m in m₁..m₂, H x m := by
          refine intervalIntegral.integral_congr fun m _ ↦ ?_
          dsimp [G, H]
          rw [abs_div, abs_mul, abs_of_nonneg (truncatedNormalPDFReal_nonneg m v (Icc a b) x),
            abs_of_pos hv]
  have h_int_H : Integrable (Function.uncurry H)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc m₁ m₂))) := by
    have h_sub_ab : uIoc a b ⊆ Icc a b := by
      rw [uIoc_of_le hab.le]
      exact Ioc_subset_Icc_self
    have h_sub_m : uIoc m₁ m₂ ⊆ Icc m₁ m₂ := by
      rw [uIoc_of_le hm]
      exact Ioc_subset_Icc_self
    have h_comp : IsCompact (Icc a b ×ˢ Icc m₁ m₂) := isCompact_Icc.prod isCompact_Icc
    rw [Measure.prod_restrict]
    exact (h_cont_H.integrableOn_compact h_comp).mono_set (Set.prod_mono h_sub_ab h_sub_m)
  have h_int_left : IntervalIntegrable (fun x ↦ ∫ m in m₁..m₂, H x m) volume a b := by
    rw [intervalIntegrable_iff]
    have h_prod := h_int_H.integral_prod_left
    simp only [uIoc_of_le hm, ← intervalIntegral.integral_of_le hm] at h_prod
    exact h_prod
  have h_int_right : IntervalIntegrable (fun m ↦ ∫ x in a..b, H x m) volume m₁ m₂ := by
    rw [intervalIntegrable_iff]
    have h_prod := h_int_H.integral_prod_right
    simp only [uIoc_of_le hab.le, ← intervalIntegral.integral_of_le hab.le] at h_prod
    exact h_prod
  have h_mono : ∫ x in a..b,
      |truncatedNormalPDFReal m₂ v (Icc a b) x - truncatedNormalPDFReal m₁ v (Icc a b) x| ≤
      ∫ x in a..b, ∫ m in m₁..m₂, H x m := by
    refine intervalIntegral.integral_mono_on hab.le ?_ h_int_left fun x hx ↦ h_ptwise x hx
    exact ((((continuous_gaussianPDFReal m₂ v).div_const (truncNormMass m₂ v a b)).sub
      ((continuous_gaussianPDFReal m₁ v).div_const (truncNormMass m₁ v a b))).abs
      |>.intervalIntegrable a b).congr fun x hx ↦ by
        rw [uIoc_of_le hab.le] at hx
        have hx' := Ioc_subset_Icc_self hx
        simp [truncatedNormalPDFReal_Icc_eq_div hv hab.le _ hx']
  have h_swap : ∫ x in a..b, ∫ m in m₁..m₂, H x m = ∫ m in m₁..m₂, ∫ x in a..b, H x m := by
    have hs := intervalIntegral_integral_swap (f := H) h_int_H
    simpa only [uIoc_of_le hm, ← intervalIntegral.integral_of_le hm] using hs
  rw [h_swap] at h_mono
  have h_inner : ∀ m ∈ Icc m₁ m₂,
      ∫ x in a..b, H x m ≤ Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi) := by
    intro m _
    have h_eq : ∫ x in a..b, H x m =
        (∫ x in a..b, truncatedNormalPDFReal m v (Icc a b) x * |x - truncNormMean m v a b|) /
          (v : ℝ) := by
      dsimp [H]
      exact intervalIntegral.integral_div (v : ℝ) _
    rw [h_eq]
    have h_bound := truncNorm_meanAbsDev_le hv hab m
    have h_div :
        (∫ x in a..b, truncatedNormalPDFReal m v (Icc a b) x * |x - truncNormMean m v a b|) /
        (v : ℝ) ≤ (Real.sqrt (v : ℝ) * Real.sqrt (2 / Real.pi)) / (v : ℝ) :=
      div_le_div_of_nonneg_right h_bound hv.le
    refine h_div.trans_eq ?_
    have hσ_ne : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hv_sq : Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ) = (v : ℝ) := Real.mul_self_sqrt hv.le
    rw [Real.sqrt_div (by norm_num)]
    calc (Real.sqrt (v : ℝ) * (Real.sqrt 2 / Real.sqrt Real.pi)) / (v : ℝ)
        = (Real.sqrt (v : ℝ) * Real.sqrt 2) /
            (Real.sqrt Real.pi * (Real.sqrt (v : ℝ) * Real.sqrt (v : ℝ))) := by
          rw [hv_sq]; ring
      _ = Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi) := by
          field_simp [hσ_ne, hpi_ne]
  have h_outer : ∫ m in m₁..m₂, ∫ x in a..b, H x m ≤
      ∫ _ in m₁..m₂, (Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi)) :=
    intervalIntegral.integral_mono_on hm h_int_right intervalIntegrable_const h_inner
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h_outer
  exact h_mono.trans h_outer

/-- Specialization of `tvDist_truncatedNormalMeasure_Icc_le` to the unit interval `[0, 1]`. -/
theorem tvDist_truncatedNormalMeasure_unitIcc_le {v : ℝ≥0} (hv : 0 < (v : ℝ)) (m₁ m₂ : ℝ) :
    tvDist (truncatedNormalMeasure m₁ v (Icc (0 : ℝ) 1))
        (truncatedNormalMeasure m₂ v (Icc (0 : ℝ) 1)) ≤
      (Real.sqrt 2 / (Real.sqrt (v : ℝ) * Real.sqrt Real.pi)) * |m₁ - m₂| :=
  tvDist_truncatedNormalMeasure_Icc_le hv zero_lt_one m₁ m₂

/-- Non-vacuity witness: there exist variance `v > 0`, endpoints `a < b`, and distinct location
parameters `m₁, m₂` for which the total variation distance between the truncated normal laws is
strictly positive. -/
theorem exists_tvDist_truncatedNormalMeasure_Icc_pos :
    ∃ (v : ℝ≥0) (a b m₁ m₂ : ℝ),
      0 < (v : ℝ) ∧ a < b ∧
      0 < tvDist (truncatedNormalMeasure m₁ v (Icc a b))
        (truncatedNormalMeasure m₂ v (Icc a b)) := by
  refine ⟨1, 0, 1, 0, 1, zero_lt_one, zero_lt_one, ?_⟩
  by_contra h_not_pos
  push Not at h_not_pos
  have h_zero : tvDist (truncatedNormalMeasure 0 1 (Icc (0 : ℝ) 1))
      (truncatedNormalMeasure 1 1 (Icc (0 : ℝ) 1)) = 0 :=
    le_antisymm h_not_pos tvDist_nonneg
  have : IsProbabilityMeasure (truncatedNormalMeasure 0 1 (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_truncatedNormalMeasure_of_lt (l := 0) (r := 1) one_ne_zero
      (EReal.coe_lt_coe_iff.mpr zero_lt_one)
      (fun x hx ↦ Ioo_subset_Icc_self
        ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩)
  have : IsProbabilityMeasure (truncatedNormalMeasure 1 1 (Icc (0 : ℝ) 1)) :=
    isProbabilityMeasure_truncatedNormalMeasure_of_lt (l := 0) (r := 1) one_ne_zero
      (EReal.coe_lt_coe_iff.mpr zero_lt_one)
      (fun x hx ↦ Ioo_subset_Icc_self
        ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩)
  have h_meas_eq : truncatedNormalMeasure 0 1 (Icc (0 : ℝ) 1) =
      truncatedNormalMeasure 1 1 (Icc (0 : ℝ) 1) :=
    (tvDist_eq_zero_iff).mp h_zero
  have h_ae := (rnDeriv_truncatedNormalMeasure 0 measurableSet_Icc (v := 1)).symm.trans
    (h_meas_eq ▸ rnDeriv_truncatedNormalMeasure 1 measurableSet_Icc (v := 1))
  have h_cont0 : ContinuousOn (truncatedNormalPDFReal 0 1 (Icc (0 : ℝ) 1)) (Ioo 0 1) := by
    refine ((continuous_gaussianPDFReal 0 1).div_const
      ((gaussianReal 0 1).real (Icc (0 : ℝ) 1))).continuousOn.congr fun x hx ↦ ?_
    exact truncatedNormalPDFReal_of_mem (Ioo_subset_Icc_self hx)
  have h_cont1 : ContinuousOn (truncatedNormalPDFReal 1 1 (Icc (0 : ℝ) 1)) (Ioo 0 1) := by
    refine ((continuous_gaussianPDFReal 1 1).div_const
      ((gaussianReal 1 1).real (Icc (0 : ℝ) 1))).continuousOn.congr fun x hx ↦ ?_
    exact truncatedNormalPDFReal_of_mem (Ioo_subset_Icc_self hx)
  have h_ae_real : truncatedNormalPDFReal 0 1 (Icc (0 : ℝ) 1) =ᵐ[volume.restrict (Ioo 0 1)]
      truncatedNormalPDFReal 1 1 (Icc (0 : ℝ) 1) := by
    filter_upwards [ae_restrict_of_ae h_ae] with x hx
    have h1 := congrArg ENNReal.toReal hx
    simpa [toReal_truncatedNormalPDF] using h1
  have h_eq_on : EqOn (truncatedNormalPDFReal 0 1 (Icc (0 : ℝ) 1))
      (truncatedNormalPDFReal 1 1 (Icc (0 : ℝ) 1)) (Ioo 0 1) :=
    MeasureTheory.Measure.eqOn_of_ae_eq h_ae_real h_cont0 h_cont1
      (by rw [isOpen_Ioo.interior_eq]; exact subset_closure)
  have hx1 : (1 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hx2 : (3 / 4 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have he1 := h_eq_on hx1
  have he2 := h_eq_on hx2
  rw [truncatedNormalPDFReal_Icc_eq_div zero_lt_one zero_le_one 0 (Ioo_subset_Icc_self hx1),
    truncatedNormalPDFReal_Icc_eq_div zero_lt_one zero_le_one 1 (Ioo_subset_Icc_self hx1)] at he1
  rw [truncatedNormalPDFReal_Icc_eq_div zero_lt_one zero_le_one 0 (Ioo_subset_Icc_self hx2),
    truncatedNormalPDFReal_Icc_eq_div zero_lt_one zero_le_one 1 (Ioo_subset_Icc_self hx2)] at he2
  have hZ0 := (truncNormMass_pos (v := 1) zero_lt_one zero_lt_one 0).ne'
  have hZ1 := (truncNormMass_pos (v := 1) zero_lt_one zero_lt_one 1).ne'
  have h_cross : gaussianPDFReal 0 1 (1 / 4) * gaussianPDFReal 1 1 (3 / 4) =
      gaussianPDFReal 1 1 (1 / 4) * gaussianPDFReal 0 1 (3 / 4) := by
    have h1 := (div_eq_div_iff hZ0 hZ1).mp he1
    have h2 := (div_eq_div_iff hZ0 hZ1).mp he2
    have h3 : (gaussianPDFReal 0 1 (1 / 4) * gaussianPDFReal 1 1 (3 / 4)) *
        truncNormMass 1 1 0 1 =
        (gaussianPDFReal 1 1 (1 / 4) * gaussianPDFReal 0 1 (3 / 4)) *
        truncNormMass 1 1 0 1 := by
      calc (gaussianPDFReal 0 1 (1 / 4) * gaussianPDFReal 1 1 (3 / 4)) *
              truncNormMass 1 1 0 1
          = (gaussianPDFReal 0 1 (1 / 4) * truncNormMass 1 1 0 1) *
              gaussianPDFReal 1 1 (3 / 4) := by ring
        _ = (gaussianPDFReal 1 1 (1 / 4) * truncNormMass 0 1 0 1) *
              gaussianPDFReal 1 1 (3 / 4) := by rw [h1]
        _ = gaussianPDFReal 1 1 (1 / 4) *
              (gaussianPDFReal 1 1 (3 / 4) * truncNormMass 0 1 0 1) := by ring
        _ = gaussianPDFReal 1 1 (1 / 4) *
              (gaussianPDFReal 0 1 (3 / 4) * truncNormMass 1 1 0 1) := by rw [← h2]
        _ = (gaussianPDFReal 1 1 (1 / 4) * gaussianPDFReal 0 1 (3 / 4)) *
              truncNormMass 1 1 0 1 := by ring
    exact mul_right_cancel₀ hZ1 h3
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one] at h_cross
  have hnorm_ne : (√(2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp (-(1 / 4 - 0) ^ 2 / 2) * Real.exp (-(3 / 4 - 1) ^ 2 / 2) =
      Real.exp (-(1 / 4 - 1) ^ 2 / 2) * Real.exp (-(3 / 4 - 0) ^ 2 / 2) := by
    have h1 : (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 - 0) ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(3 / 4 - 1) ^ 2 / 2)) =
        ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
        (Real.exp (-(1 / 4 - 0) ^ 2 / 2) * Real.exp (-(3 / 4 - 1) ^ 2 / 2)) := by ring
    have h2 : (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 - 1) ^ 2 / 2) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(3 / 4 - 0) ^ 2 / 2)) =
        ((√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹) *
        (Real.exp (-(1 / 4 - 1) ^ 2 / 2) * Real.exp (-(3 / 4 - 0) ^ 2 / 2)) := by ring
    rw [h1, h2] at h_cross
    exact mul_left_cancel₀ (mul_ne_zero hnorm_ne hnorm_ne) h_cross
  rw [← Real.exp_add, ← Real.exp_add] at hexp
  have h_arg := Real.exp_injective hexp
  linarith

end MainTheorems

end ProbabilityTheory
