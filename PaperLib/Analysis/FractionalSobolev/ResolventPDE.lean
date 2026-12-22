module

public import PaperLib.Analysis.FractionalSobolev.RealSpace
public import PaperLib.Analysis.FractionalSobolev.ResolventKernel

import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Fractional Resolvent Fourier Multiplier, Weak Comparison, and Convolution Decay

Let `E` be a finite-dimensional real inner product space of dimension `N = Module.finrank ℝ E`
equipped with Lebesgue measure, and let `0 < s < 1` and `0 < η`. This module develops the
Fourier-multiplier representation, weak elliptic PDE theory, weak subsolution comparison
principles, Young `L^p`--`L^r` convolution regularity, `C₀(E)` continuity, and uniform cobounded
decay for `fracHeatKernel s t` and `fracResolventKernel s η` on `PaperLib.RealFracSobolev E s`:

1. **Parameter monotonicity and Fourier symbols**: `fracResolventKernel_anti_right` proves
   `G_{s,η₂}(x) ≤ G_{s,η₁}(x)` for `0 < η₁ ≤ η₂`, and Fubini's theorem gives
   `𝓕 (fracHeatKernel s t) ξ = exp (-t (2π ‖ξ‖)^{2s})` and
   `𝓕 (fracResolventKernel s η) ξ = ((2π ‖ξ‖)^{2s} + η)⁻¹`.
2. **Weak resolvent operator and `H^{2s}` regularity**: `fracResolvent s η : Lp ℝ 2 volume →L[ℝ]
   RealFracSobolev E s` (with `H^{2s}` lift `fracResolventTwoS`) agrees a.e. with
   `fracResolventConv s η f`, preserves positivity, and uniquely solves
   `u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ = ⟪f, v.toLp⟫_ℝ` (`eq_fracResolvent_iff`).
3. **Weak subsolution comparison and exterior decay**: duality testing against
   `fracResolvent s η (indicatorConstLp 2 hA hA_fin.ne 1) ≥ 0` proves
   `u.toLp ≤ᵐ[volume] fracResolventConv s η f` for every `f ∈ L^p(E)` (`1 ≤ p ≤ ∞`) without
   requiring `f ∈ L²(E)` or `2s < N`, yielding `O(‖x‖^{-N - 2s})` exterior decay for `L¹` sources.
4. **Young bounds, `C₀(E)` continuity, and uniform cobounded decay**: for `2s < N`, Young's
   inequality bounds `fracResolventConv s η f` in `L^r`, and for `N / (2s) < m < ∞`, Hölder's
   inequality and `LocallyCompact` density give continuity and uniform cobounded decay (`η_a ≥ η₀`).

## Main declarations

* `TauCeti.RealFracSobolev.fracResolventKernel_anti_right`,
  `TauCeti.RealFracSobolev.eLpNorm_one_fracResolventKernel`,
  `TauCeti.RealFracSobolev.fourier_fracHeatKernel`,
  `TauCeti.RealFracSobolev.fourier_fracResolventKernel`.
* `TauCeti.RealFracSobolev.fracResolventConv`, `TauCeti.RealFracSobolev.fracResolvent`,
  `TauCeti.RealFracSobolev.fracResolventTwoS`, `TauCeti.RealFracSobolev.fracResolvent_toLp_ae`,
  `TauCeti.RealFracSobolev.fourierLp_fracResolvent_ae`,
  `TauCeti.RealFracSobolev.fracDirichletForm_fracResolvent_add_inner`,
  `TauCeti.RealFracSobolev.eq_fracResolvent_iff`.
* `TauCeti.RealFracSobolev.fracResolvent_le_conv_of_subsolution_bdd`,
  `TauCeti.RealFracSobolev.fracResolvent_le_conv_of_subsolution`,
  `TauCeti.RealFracSobolev.fracResolvent_le_of_subsolution`,
  `TauCeti.RealFracSobolev.fracResolventConv_le_rpow_of_ae_zero_compl_closedBall`,
  `TauCeti.RealFracSobolev.exists_ae_le_rpow_of_subsolution_closedBall`.
* `TauCeti.RealFracSobolev.eLpNorm_fracResolventConv_le_inv_mul`,
  `TauCeti.RealFracSobolev.eLpNorm_fracResolventConv_le`,
  `TauCeti.RealFracSobolev.memLp_fracResolventConv`,
  `TauCeti.RealFracSobolev.abs_fracResolventConv_le`,
  `TauCeti.RealFracSobolev.eLpNorm_fracResolventConv_top_le`,
  `TauCeti.RealFracSobolev.continuous_fracResolventConv`,
  `TauCeti.RealFracSobolev.tendsto_conv_fracResolventKernel_cobounded_zero`,
  `TauCeti.RealFracSobolev.tendsto_uniform_conv_fracResolventKernel_cobounded_zero`,
  `TauCeti.RealFracSobolev.tendsto_uniform_conv_fracResolventKernel_of_le_eta`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal Real Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Parameter Monotonicity and Fourier Symbols -/

section FourierSymbols

omit [FiniteDimensional ℝ E] in
private lemma measurable_heatKernel_uncurry' :
    Measurable (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) := by
  have heq : (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x) =
      fun p : ℝ≥0 × E ↦ (4 * π * (p.1 : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖p.2‖ ^ 2 / (4 * (p.1 : ℝ))) := funext fun _ ↦ TauCeti.heatKernel_apply _ _
  rw [heq]
  have hu : Measurable (fun p : ℝ≥0 × E ↦ (p.1 : ℝ)) := measurable_fst.coe_nnreal_real
  exact ((measurable_const.mul hu).pow_const _).mul (Real.continuous_exp.measurable.comp
    (((continuous_norm.measurable.comp measurable_snd).pow_const 2).neg.div
      (measurable_const.mul hu)))

private lemma fracSubordinatorMeasure_eq_map' {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t) :
    fracSubordinatorMeasure s t =
      (fracSubordinatorMeasure s 1).map (Real.toNNReal (t ^ s⁻¹) * ·) := by
  set c : ℝ≥0 := Real.toNNReal (t ^ s⁻¹)
  have hc_val : (c : ℝ) = t ^ s⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun r : ℝ ↦ Real.exp (-r ^ s)) := by
    simpa using TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow
      (x := 1) zero_le_one hs₀.le hs₁
  rw [fracSubordinatorMeasure_def, fracSubordinatorMeasure_def,
    TauCeti.subordinatorMeasure_def, TauCeti.subordinatorMeasure_def]
  simp only [Real.toNNReal_one, NNReal.coe_one, one_mul, Real.coe_toNNReal t ht.le]
  rw [← TauCeti.bernsteinMeasure_comp_const_mul hcm c]
  refine TauCeti.eq_bernsteinMeasure _ ((TauCeti.representsLaplace_bernsteinMeasure
    ((TauCeti.isBernsteinFunction_rpow hs₀.le hs₁).isContinuousCompletelyMonotoneOnIoi_exp_neg_mul
      ht.le |>.congr fun r _ ↦ by ring_nf)).congr fun r hr ↦ ?_)
  rw [Real.mul_rpow c.coe_nonneg hr, hc_val, ← Real.rpow_mul ht.le, inv_mul_cancel₀ hs₀.ne',
    Real.rpow_one]

omit [FiniteDimensional ℝ E] in
private lemma measurable_fracHeatKernel_uncurry' (s : ℝ) :
    Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦ fracHeatKernel s t x) := by
  by_cases hs : 0 < s ∧ s < 1
  · obtain ⟨hs₀, hs₁⟩ := hs
    let F : (ℝ × E) → ℝ≥0 → ℝ := fun p v ↦
      if 0 < p.1 then TauCeti.heatKernel (p.1 ^ s⁻¹ * (v : ℝ)) p.2 else 0
    have hF_meas : Measurable (Function.uncurry F) := by
      have ht_m : Measurable (fun q : (ℝ × E) × ℝ≥0 ↦
          Real.toNNReal (q.1.1 ^ s⁻¹ * (q.2 : ℝ))) :=
        ((measurable_fst.comp measurable_fst).pow_const s⁻¹).mul
          measurable_snd.coe_nnreal_real |>.real_toNNReal
      have heq_F : Function.uncurry F = fun q : (ℝ × E) × ℝ≥0 ↦
          if 0 < q.1.1 then
            TauCeti.heatKernel ((Real.toNNReal (q.1.1 ^ s⁻¹ * (q.2 : ℝ)) : ℝ≥0) : ℝ) q.1.2
          else 0 := funext fun ⟨⟨t, x⟩, v⟩ ↦ by
        dsimp only [Function.uncurry_apply_pair, F]
        split_ifs with hq
        · rw [Real.coe_toNNReal _ (mul_nonneg (Real.rpow_nonneg hq.le _) v.coe_nonneg)]
        · rfl
      rw [heq_F]
      exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
        (measurable_heatKernel_uncurry'.comp (ht_m.prodMk (measurable_snd.comp measurable_fst)))
        measurable_const
    have heq : (Function.uncurry fun (t : ℝ) (x : E) ↦ fracHeatKernel s t x) =
        fun p : ℝ × E ↦ ∫ v : ℝ≥0, F p v ∂(fracSubordinatorMeasure s 1) := funext fun ⟨t, x⟩ ↦ by
      by_cases ht : 0 < t
      · set c : ℝ≥0 := Real.toNNReal (t ^ s⁻¹)
        have hmeas_g : Measurable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x) :=
          measurable_heatKernel_uncurry'.comp (measurable_id.prodMk measurable_const)
        have hm_mul : Measurable (fun v : ℝ≥0 ↦ c * v) := measurable_const.mul measurable_id
        rw [Function.uncurry_apply_pair, fracHeatKernel_of_pos hs₀ hs₁ ht,
          fracSubordinatorMeasure_eq_map' hs₀ hs₁.le ht,
          integral_map hm_mul.aemeasurable hmeas_g.aestronglyMeasurable]
        refine integral_congr_ae (.of_forall fun v ↦ ?_)
        have hc : (c : ℝ) = t ^ s⁻¹ := Real.coe_toNNReal _ (by positivity)
        simp [F, ht, hc]
      · simp [fracHeatKernel_of_not_pos (by tauto), F, ht]
    exact heq ▸ hF_meas.stronglyMeasurable.integral_prod_right.measurable
  · have heq : (Function.uncurry fun (t : ℝ) (x : E) ↦ fracHeatKernel s t x) = 0 :=
      funext fun ⟨t, x⟩ ↦ fracHeatKernel_of_not_pos (by tauto) x
    exact heq ▸ measurable_const

private lemma integrable_heatKernel_prod' {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1) (ht : 0 < t) :
    Integrable (Function.uncurry fun (u : ℝ≥0) (x : E) ↦ TauCeti.heatKernel (u : ℝ) x)
      ((fracSubordinatorMeasure s t).prod volume) := by
  have : IsProbabilityMeasure (fracSubordinatorMeasure s t) :=
    isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁ ht.le
  have hmeas_p := measurable_heatKernel_uncurry' (E := E)
  refine ⟨hmeas_p.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas_p.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hinner : ∀ᵐ (u : ℝ≥0) ∂(fracSubordinatorMeasure s t),
      ∫⁻ x : E, ‖TauCeti.heatKernel (u : ℝ) x‖ₑ = 1 := by
    filter_upwards [compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁ ht)]
      with u hu
    have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    rw [show (∫⁻ x : E, ‖TauCeti.heatKernel (u : ℝ) x‖ₑ) =
        ∫⁻ x : E, ENNReal.ofReal (TauCeti.heatKernel (u : ℝ) x) from
        lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (TauCeti.heatKernel_pos hu_pos x).le,
      ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_heatKernel hu_pos)
        (.of_forall fun x ↦ (TauCeti.heatKernel_pos hu_pos x).le),
      TauCeti.integral_heatKernel hu_pos, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hinner, lintegral_const, measure_univ, mul_one]
  exact ENNReal.one_lt_top

private lemma integrable_resolventIntegrand_prod' {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) :
    Integrable (Function.uncurry fun (t : ℝ) (x : E) ↦
      Real.exp (-η * t) * fracHeatKernel s t x)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : Measurable (Function.uncurry fun (t : ℝ) (x : E) ↦
      Real.exp (-η * t) * fracHeatKernel s t x) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      (measurable_fracHeatKernel_uncurry' s)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
  simp only [Function.uncurry_apply_pair]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x : E, ‖Real.exp (-η * t) * fracHeatKernel s t x‖ₑ =
        ENNReal.ofReal (Real.exp (-η * t)) := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hcongr : (∫⁻ x : E, ‖Real.exp (-η * t) * fracHeatKernel s t x‖ₑ) =
        ∫⁻ x : E, ENNReal.ofReal (Real.exp (-η * t)) * ENNReal.ofReal (fracHeatKernel s t x) :=
      lintegral_congr fun x ↦ by
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_nonneg _) (fracHeatKernel_nonneg s t x)),
          ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_fracHeatKernel hs₀ hs₁ ht_pos)
        (.of_forall fun x ↦ fracHeatKernel_nonneg s t x),
      integral_fracHeatKernel hs₀ hs₁ ht_pos, ENNReal.ofReal_one, mul_one]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0)
      (.of_forall fun _ ↦ Real.exp_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- Uniform bound on `fracHeatKernel s t x` for large times `t ≥ 1`. -/
private lemma exists_fracHeatKernel_le_of_one_le {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x : E, fracHeatKernel s t x ≤ C := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, zero_le_one, fun t ht x ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have : IsProbabilityMeasure (fracSubordinatorMeasure s t) :=
      isProbabilityMeasure_fracSubordinatorMeasure hs₀ hs₁.le ht_pos.le
    rw [fracHeatKernel_of_pos hs₀ hs₁ ht_pos]
    have hle : ∀ᵐ (u : ℝ≥0) ∂(fracSubordinatorMeasure s t),
        TauCeti.heatKernel (u : ℝ) x ≤ 1 := by
      filter_upwards [compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le
        ht_pos)] with u hu
      have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
      simpa [Module.finrank_zero_of_subsingleton] using TauCeti.heatKernel_le hu_pos x
    have hint : Integrable (fun u : ℝ≥0 ↦ TauCeti.heatKernel (u : ℝ) x)
        (fracSubordinatorMeasure s t) := by
      refine (integrable_const (1 : ℝ)).mono'
        (measurable_heatKernel_uncurry'.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
      filter_upwards [hle, compl_mem_ae_iff.mpr
        (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht_pos)] with u hu₁ hu₀
      rw [Real.norm_of_nonneg
        (TauCeti.heatKernel_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu₀)) x).le]
      exact hu₁
    exact (integral_mono_ae hint (integrable_const 1) hle).trans_eq (by simp)
  · obtain ⟨C₁, hC₁, hon⟩ := exists_fracHeatKernel_onDiag_le (E := E) hs₀ hs₁
    refine ⟨C₁, hC₁.le, fun t ht x ↦ (hon t (zero_lt_one.trans_le ht) x).trans ?_⟩
    exact mul_le_of_le_one_right hC₁.le
      (Real.rpow_le_one_of_one_le_of_nonpos ht (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)))

/-- Parameter monotonicity of `fracResolventKernel`: for `0 < η₁ ≤ η₂` and every `x : E`,
`fracResolventKernel s η₂ x ≤ fracResolventKernel s η₁ x`. -/
theorem fracResolventKernel_anti_right (s : ℝ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hη : η₁ ≤ η₂)
    (x : E) :
    fracResolventKernel s η₂ x ≤ fracResolventKernel s η₁ x := by
  have hη₂ : 0 < η₂ := hη₁.trans_le hη
  by_cases hs : 0 < s ∧ s < 1
  · obtain ⟨hs₀, hs₁⟩ := hs
    rw [fracResolventKernel_of_pos hs₀ hs₁ hη₂, fracResolventKernel_of_pos hs₀ hs₁ hη₁]
    set g₁ : ℝ → ℝ := fun t ↦ Real.exp (-η₁ * t) * fracHeatKernel s t x
    set g₂ : ℝ → ℝ := fun t ↦ Real.exp (-η₂ * t) * fracHeatKernel s t x
    have hm_t : Measurable (fun t : ℝ ↦ fracHeatKernel s t x) :=
      (measurable_fracHeatKernel_uncurry' (E := E) s).comp (measurable_id.prodMk measurable_const)
    have hm₁ : AEStronglyMeasurable g₁ (volume.restrict (Ioi 0)) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        hm_t).aestronglyMeasurable.restrict
    have hm₂ : AEStronglyMeasurable g₂ (volume.restrict (Ioi 0)) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        hm_t).aestronglyMeasurable.restrict
    have hpt : ∀ t ∈ Ioi (0 : ℝ), g₂ t ≤ g₁ t := fun t (ht : 0 < t) ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
        (fracHeatKernel_nonneg s t x)
    by_cases hint₂ : IntegrableOn g₂ (Ioi 0) volume
    · have hint₁ : IntegrableOn g₁ (Ioi 0) volume := by
        rw [(Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)).symm, integrableOn_union]
        constructor
        · refine ((hint₂.mono_set Ioc_subset_Ioi_self).const_mul (Real.exp (η₂ - η₁))).mono'
            (hm₁.mono_set Ioc_subset_Ioi_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
            (fracHeatKernel_nonneg s t x))]
          calc Real.exp (-η₁ * t) * fracHeatKernel s t x
              = Real.exp ((η₂ - η₁) * t) * g₂ t := by
                simp only [g₂, ← mul_assoc, ← Real.exp_add]; congr 2; ring
            _ ≤ Real.exp (η₂ - η₁) * g₂ t :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
                  (mul_nonneg (Real.exp_nonneg _) (fracHeatKernel_nonneg s t x))
        · obtain ⟨C, _, hC⟩ := exists_fracHeatKernel_le_of_one_le (E := E) hs₀ hs₁
          refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη₁) 1).const_mul C).mono'
            (hm₁.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
            (fracHeatKernel_nonneg s t x)), mul_comm C]
          exact mul_le_mul_of_nonneg_left (hC t ht.le x) (Real.exp_nonneg _)
      exact setIntegral_mono_on hint₂ hint₁ measurableSet_Ioi hpt
    · have hint₁ : ¬IntegrableOn g₁ (Ioi 0) volume := fun h₁ ↦ hint₂ <|
        h₁.mono' hm₂ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (fracHeatKernel_nonneg s t x))]
          exact hpt t ht)
      rw [integral_undef hint₂, integral_undef hint₁]
  · rw [fracResolventKernel_of_not_pos (by tauto), fracResolventKernel_of_not_pos (by tauto)]

/-- Exact `L¹` norm `eLpNorm (fracResolventKernel s η) 1 volume = ofReal η⁻¹`. -/
@[simp]
theorem eLpNorm_one_fracResolventKernel {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η) :
    eLpNorm (fracResolventKernel s η : E → ℝ) 1 volume = ENNReal.ofReal η⁻¹ := by
  have hint := integrable_fracResolventKernel (E := E) hs₀ hs₁ hη
  rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    show (∫⁻ x : E, ‖fracResolventKernel s η x‖ₑ) =
      ∫⁻ x : E, ENNReal.ofReal (fracResolventKernel s η x) from
      lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (fracResolventKernel_nonneg s η x),
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall (fracResolventKernel_nonneg s η)),
    integral_fracResolventKernel hs₀ hs₁ hη]

/-- **Fourier transform of `fracHeatKernel`.** For `0 < s < 1`, `0 < t`, and all `ξ : E`,
`𝓕 (fracHeatKernel s t) ξ = exp (-(t * (2 * π * ‖ξ‖) ^ (2 * s)))`. -/
theorem fourier_fracHeatKernel {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t) (ξ : E) :
    𝓕 (fun x : E ↦ (fracHeatKernel s t x : ℂ)) ξ =
      ((Real.exp (-(t * (2 * π * ‖ξ‖) ^ (2 * s))) : ℝ) : ℂ) := by
  set μ := fracSubordinatorMeasure s t
  set F : ℝ≥0 → E → ℂ := fun u x ↦
    Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (TauCeti.heatKernel (u : ℝ) x : ℂ)
  have hbase := integrable_heatKernel_prod' (E := E) hs₀ hs₁.le ht
  have hF_int : Integrable (Function.uncurry F) (μ.prod volume) := by
    have hchar : Continuous (fun p : ℝ≥0 × E ↦ (Real.fourierChar (-(⟪p.2, ξ⟫_ℝ : ℝ)) : ℂ)) :=
      (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
        (continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg
    refine hbase.norm.mono'
      (hchar.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hbase.aestronglyMeasurable))
      (.of_forall fun ⟨u, x⟩ ↦ by simp [F, Circle.smul_def])
  rw [Real.fourier_eq]
  have hrew : (∫ x : E, Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (fracHeatKernel s t x : ℂ)) =
      ∫ x : E, ∫ u : ℝ≥0, F u x ∂μ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [fracHeatKernel_of_pos hs₀ hs₁ ht, ← integral_complex_ofReal,
      Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    rfl
  rw [hrew, ← integral_integral_swap hF_int]
  have hinner : ∀ᵐ u ∂μ, (∫ x : E, F u x) =
      ((Real.exp (-((2 * π * ‖ξ‖) ^ 2 * (u : ℝ))) : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.mpr (fracSubordinatorMeasure_singleton_zero hs₀ hs₁.le ht)]
      with u hu
    have hu_pos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)
    change 𝓕 (fun x : E ↦ (TauCeti.heatKernel (u : ℝ) x : ℂ)) ξ = _
    rw [TauCeti.fourier_heatKernel hu_pos ξ]; congr 2; ring
  rw [integral_congr_ae hinner, integral_complex_ofReal, ← TauCeti.laplaceTransform_apply,
    laplaceTransform_fracSubordinatorMeasure hs₀.le hs₁.le ht.le (sq_nonneg _)]
  have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  rw [← Real.rpow_natCast (2 * π * ‖ξ‖) 2, ← Real.rpow_mul hnn, Nat.cast_ofNat]

/-- Inverse Fourier transform of `fracHeatKernel` (identical by spatial evenness). -/
theorem fourierInv_fracHeatKernel {s t : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (ht : 0 < t) (ξ : E) :
    𝓕⁻ (fun x : E ↦ (fracHeatKernel s t x : ℂ)) ξ =
      ((Real.exp (-(t * (2 * π * ‖ξ‖) ^ (2 * s))) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_fracHeatKernel hs₀ hs₁ ht, norm_neg]

/-- **Fourier transform of `fracResolventKernel`.** For `0 < s < 1`, `0 < η`, and all `ξ : E`,
`𝓕 (fracResolventKernel s η) ξ = ((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹`. -/
theorem fourier_fracResolventKernel {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η) (ξ : E) :
    𝓕 (fun x : E ↦ (fracResolventKernel s η x : ℂ)) ξ =
      ((((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ : ℝ) : ℂ) := by
  set F : ℝ → E → ℂ := fun t x ↦
    Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) •
      ((Real.exp (-η * t) * fracHeatKernel s t x : ℝ) : ℂ)
  have hbase := integrable_resolventIntegrand_prod' (E := E) hs₀ hs₁ hη
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hchar : Continuous (fun p : ℝ × E ↦ (Real.fourierChar (-(⟪p.2, ξ⟫_ℝ : ℝ)) : ℂ)) :=
      (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
        (continuous_inner.comp (continuous_snd.prodMk continuous_const)).neg
    refine hbase.norm.mono'
      (hchar.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hbase.aestronglyMeasurable))
      (.of_forall fun ⟨t, x⟩ ↦ ?_)
    simp only [F, Function.uncurry_apply_pair, Circle.smul_def, smul_eq_mul, norm_mul,
      Circle.norm_coe, one_mul, Complex.norm_real]
    exact le_rfl
  rw [Real.fourier_eq]
  have hrew : (∫ x : E, Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (fracResolventKernel s η x : ℂ)) =
      ∫ x : E, ∫ t in Ioi (0 : ℝ), F t x := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [fracResolventKernel_of_pos hs₀ hs₁ hη, ← integral_complex_ofReal,
      Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    rfl
  rw [hrew, ← integral_integral_swap hF_int]
  set A : ℝ := (2 * π * ‖ξ‖) ^ (2 * s) + η
  have hA_pos : 0 < A := by linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * π * ‖ξ‖) (2 * s)]
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      (∫ x : E, F t x) = ((Real.exp (-A * t) : ℝ) : ℂ) := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hfac : ∀ x : E, F t x = (Real.exp (-η * t) : ℂ) *
        (Real.fourierChar (-(⟪x, ξ⟫_ℝ : ℝ)) • (fracHeatKernel s t x : ℂ)) := fun x ↦ by
      simp only [F, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]; ring
    simp_rw [hfac, integral_const_mul, ← Real.fourier_eq, fourier_fracHeatKernel hs₀ hs₁ ht_pos ξ,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; simp only [A]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal]
  have heval : ∫ t in Ioi (0 : ℝ), Real.exp (-A * t) = A⁻¹ := by
    simpa [mul_zero, Real.exp_zero, neg_neg, div_eq_inv_mul] using
      integral_exp_mul_Ioi (neg_lt_zero.mpr hA_pos) 0
  rw [heval]

/-- Inverse Fourier transform of `fracResolventKernel` (identical by spatial evenness). -/
theorem fourierInv_fracResolventKernel {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    (ξ : E) :
    𝓕⁻ (fun x : E ↦ (fracResolventKernel s η x : ℂ)) ξ =
      ((((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_fracResolventKernel hs₀ hs₁ hη, norm_neg]

end FourierSymbols

/-! ### 2. Weak Resolvent Operator and `H^{2s}` Regularity -/

section WeakResolvent

/-- Pointwise fractional resolvent convolution
`(G_{s,η} * f)(x) = ∫ y : E, fracResolventKernel s η (x - y) * f y`. -/
def fracResolventConv (s η : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, fracResolventKernel s η (x - y) * f y

/-- Definitional formula for `fracResolventConv`. -/
theorem fracResolventConv_def (s η : ℝ) (f : E → ℝ) :
    fracResolventConv s η f = fun x ↦ ∫ y : E, fracResolventKernel s η (x - y) * f y := by rfl

/-- Pointwise evaluation of `fracResolventConv`. -/
@[simp, grind =]
theorem fracResolventConv_apply (s η : ℝ) (f : E → ℝ) (x : E) :
    fracResolventConv s η f x = ∫ y : E, fracResolventKernel s η (x - y) * f y := by rfl

/-- Identification of `fracResolventConv` with Mathlib's `MeasureTheory.convolution`. -/
theorem fracResolventConv_eq_convolution (s η : ℝ) (f : E → ℝ) :
    fracResolventConv s η f =
      (fracResolventKernel s η) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f := by
  ext x; rw [fracResolventConv_apply, convolution_lsmul_swap]; rfl

/-- Nonnegativity of `fracResolventConv` for almost everywhere nonnegative inputs. -/
theorem fracResolventConv_nonneg_of_ae (s η : ℝ) {f : E → ℝ} (hf : 0 ≤ᵐ[volume] f) (x : E) :
    0 ≤ fracResolventConv s η f x :=
  integral_nonneg_of_ae (hf.mono fun y hy ↦ mul_nonneg (fracResolventKernel_nonneg s η (x - y)) hy)

/-- `L¹` Young convolution inequality for `fracResolventConv`: for `0 < s < 1`, `0 < η`, and
`1 ≤ p ≤ ⊤`, `eLpNorm (fracResolventConv s η f) p ≤ ofReal η⁻¹ * eLpNorm f p`. -/
theorem eLpNorm_fracResolventConv_le_inv_mul {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fracResolventConv s η f) p volume ≤
      ENNReal.ofReal η⁻¹ * eLpNorm f p volume := by
  have hk := integrable_fracResolventKernel (E := E) hs₀ hs₁ hη
  rw [fracResolventConv_eq_convolution]
  calc eLpNorm ((fracResolventKernel s η) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) p volume
      ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ‖ₑ * eLpNorm (fracResolventKernel s η) 1 volume *
          eLpNorm f p volume :=
        eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ) hk.aestronglyMeasurable hf hp
    _ ≤ 1 * ENNReal.ofReal η⁻¹ * eLpNorm f p volume := by
        rw [eLpNorm_one_fracResolventKernel hs₀ hs₁ hη]
        gcongr
        exact ENNReal.coe_le_one_iff.mpr ContinuousLinearMap.opNNNorm_lsmul_le
    _ = ENNReal.ofReal η⁻¹ * eLpNorm f p volume := by rw [one_mul]

/-- Underlying `L²` convolution operator `f ↦ G_{s,η} ⋆ f`. -/
private def fracResolventLp (s η : ℝ) :
    Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
  TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (fracResolventKernel s η) volume

/-- Fourier transform of `fracResolventLp s η f` for `0 < s < 1` and `0 < η`. -/
private lemma fourier_fracResolventLp_ae {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    (f : Lp ℝ 2 (volume : Measure E)) :
    (𝓕 (Complex.ofRealCLM.compLp (fracResolventLp s η f)) : Lp ℂ 2 (volume : Measure E))
      =ᵐ[volume]
      fun ξ : E ↦ ((((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ : ℝ) : ℂ) *
        (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ := by
  have hcomm : Complex.ofRealCLM.compLp (fracResolventLp s η f) =
      TauCeti.convolutionLp (F := ℂ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (fracResolventKernel s η) volume (Complex.ofRealCLM.compLp f) :=
    TauCeti.compLpL_convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (fracResolventKernel s η) Complex.ofRealCLM f
  rw [hcomm]
  filter_upwards [TauCeti.coeFn_fourier_convolutionLp (F := ℂ)
    (integrable_fracResolventKernel hs₀ hs₁ hη) (Complex.ofRealCLM.compLp f)] with ξ hξ
  rw [hξ, smul_eq_mul, fourier_fracResolventKernel hs₀ hs₁ hη ξ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma rpow_mul_inv_add_le_max {s η r : ℝ} (hη : 0 < η) (hr₀ : 0 ≤ r) (hrs : r ≤ 2 * s)
    (ξ : E) :
    (2 * π * ‖ξ‖) ^ r * ((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ ≤ max 1 η⁻¹ := by
  have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
  have hden : 0 < (2 * π * ‖ξ‖) ^ (2 * s) + η := by linarith [Real.rpow_nonneg hnn (2 * s)]
  by_cases h1 : 2 * π * ‖ξ‖ ≤ 1
  · exact (mul_le_mul (Real.rpow_le_one hnn h1 hr₀)
      ((inv_le_inv₀ hden hη).mpr (by linarith [Real.rpow_nonneg hnn (2 * s)]))
      (inv_nonneg.mpr hden.le) zero_le_one).trans (by simp)
  · push Not at h1
    exact ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1.le hrs)
      (inv_nonneg.mpr hden.le)).trans
      ((mul_inv_le_iff₀ hden).mpr (by linarith))).trans (le_max_left 1 η⁻¹)

/-- Sobolev membership of `fracResolventLp s η f` in `H^{r, 2}(E)` when `r ≤ 2 * s` on the active
parameter regime. -/
private lemma memSobolev_fracResolventLp {s η r : ℝ}
    (h : 0 < s ∧ s < 1 ∧ 0 < η → 0 ≤ r ∧ r ≤ 2 * s) (f : Lp ℝ 2 (volume : Measure E)) :
    TemperedDistribution.MemSobolev r 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp (fracResolventLp s η f))) := by
  by_cases hact : 0 < s ∧ s < 1 ∧ 0 < η
  · obtain ⟨hs₀, hs₁, hη⟩ := hact
    obtain ⟨hr₀, hrs⟩ := h ⟨hs₀, hs₁, hη⟩
    rw [memSobolev_iff_memLp_rpow_smul_fourier hr₀]
    set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp f)
    set G : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp (fracResolventLp s η f))
    have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ((2 * π * ‖ξ‖) ^ r : ℝ) • G ξ) volume :=
      ((continuous_const.mul continuous_norm).rpow_const
        (fun _ ↦ Or.inr hr₀)).aestronglyMeasurable.smul (Lp.aestronglyMeasurable G)
    refine ((Lp.memLp F).const_smul (max 1 η⁻¹)).mono hmeas ?_
    filter_upwards [fourier_fracResolventLp_ae hs₀ hs₁ hη f] with ξ hξ
    have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
    have hden : 0 < (2 * π * ‖ξ‖) ^ (2 * s) + η := by linarith [Real.rpow_nonneg hnn (2 * s)]
    change ‖((2 * π * ‖ξ‖) ^ r : ℝ) • G ξ‖ ≤ ‖(max 1 η⁻¹) • F ξ‖
    rw [show G ξ = ((((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ : ℝ) : ℂ) * F ξ from hξ,
      norm_smul, norm_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hnn r),
      Real.norm_of_nonneg (inv_nonneg.mpr hden.le),
      Real.norm_of_nonneg (lt_of_lt_of_le zero_lt_one (le_max_left 1 η⁻¹)).le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rpow_mul_inv_add_le_max hη hr₀ hrs ξ) (norm_nonneg _)
  · have h0 : (fracResolventKernel s η : E → ℝ) = 0 := funext (fracResolventKernel_of_not_pos hact)
    have hLp0 : fracResolventLp s η f = (0 : RealFracSobolev E r).toLp := by
      simp [fracResolventLp, h0]
    exact hLp0 ▸ (0 : RealFracSobolev E r).mem_sobolev

/-- Underlying `RealFracSobolev E s` element for `fracResolvent s η f`. -/
private def fracResolventFun (s η : ℝ) (f : Lp ℝ 2 (volume : Measure E)) : RealFracSobolev E s :=
  ⟨fracResolventLp s η f, memSobolev_fracResolventLp (fun h ↦ ⟨h.1.le, by linarith [h.1]⟩) f⟩

/-- Norm bound for `fracResolventFun s η f` in `RealFracSobolev E s`. -/
private lemma norm_fracResolventFun_le (s η : ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    ‖fracResolventFun s η f‖ ≤ Real.sqrt ((max 1 η⁻¹) ^ 2 + η⁻¹ ^ 2) * ‖f‖ := by
  set u := fracResolventFun s η f
  by_cases hact : 0 < s ∧ s < 1 ∧ 0 < η
  · obtain ⟨hs₀, hs₁, hη⟩ := hact
    have hLp_le : ‖u.toLp‖ ≤ η⁻¹ * ‖f‖ := by
      have h1 := (fracResolventLp (E := E) s η).le_opNorm f
      have h2 := TauCeti.norm_convolutionLp_le (F := ℝ) (p := 2) (μ := (volume : Measure E))
        (by norm_num) (fracResolventKernel s η : E → ℝ)
      have h3 : (∫ y : E, ‖fracResolventKernel s η y‖) = η⁻¹ := by
        rw [← integral_fracResolventKernel (E := E) hs₀ hs₁ hη]
        exact integral_congr_ae (.of_forall fun y ↦
          Real.norm_of_nonneg (fracResolventKernel_nonneg s η y))
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans_eq h3) (norm_nonneg f))
    set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp f)
    have hF_norm : ‖F‖ = ‖f‖ := by
      rw [Lp.norm_fourier_eq, Lp.norm_def, Lp.norm_def]
      congr 1
      refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx; simp [hx]
    have hC_pos : 0 < max 1 η⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 η⁻¹)
    have hwf_le : ‖u.weightedFourier‖ ≤ max 1 η⁻¹ * ‖f‖ := by
      rw [← hF_norm]
      have hle_eLp : eLpNorm (u.weightedFourier : E → ℂ) 2 volume ≤
          ENNReal.ofReal (max 1 η⁻¹) * eLpNorm (F : E → ℂ) 2 volume := by
        calc eLpNorm (u.weightedFourier : E → ℂ) 2 volume
            ≤ eLpNorm ((max 1 η⁻¹ : ℝ) • (F : E → ℂ)) 2 volume := by
              refine eLpNorm_mono_ae (Lp.aestronglyMeasurable u.weightedFourier) ?_
              filter_upwards [u.weightedFourier_ae hs₀.le, fourier_fracResolventLp_ae hs₀ hs₁ hη f]
                with ξ h1 h2
              rw [h1, fourierLp_def, show u.toLp = fracResolventLp s η f from rfl, h2]
              have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
              have hden : 0 < (2 * π * ‖ξ‖) ^ (2 * s) + η := by
                linarith [Real.rpow_nonneg hnn (2 * s)]
              change ‖((2 * π * ‖ξ‖) ^ s : ℝ) •
                  (((((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ : ℝ) : ℂ) * F ξ)‖ ≤
                ‖(max 1 η⁻¹ : ℝ) • F ξ‖
              rw [norm_smul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (Real.rpow_nonneg hnn s),
                Real.norm_of_nonneg (inv_nonneg.mpr hden.le), ← mul_assoc, norm_smul,
                Real.norm_of_nonneg hC_pos.le]
              exact mul_le_mul_of_nonneg_right
                (rpow_mul_inv_add_le_max hη hs₀.le (by linarith) ξ) (norm_nonneg _)
          _ = ENNReal.ofReal (max 1 η⁻¹) * eLpNorm (F : E → ℂ) 2 volume := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC_pos.le]
      rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hC_pos.le, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top F))
        hle_eLp
    have hsq : ‖u‖ ^ 2 ≤ ((max 1 η⁻¹) ^ 2 + η⁻¹ ^ 2) * ‖f‖ ^ 2 := by
      rw [u.norm_sq_eq, u.fracSeminormSq_eq_norm_sq]
      linarith [pow_le_pow_left₀ (norm_nonneg _) hwf_le 2,
        pow_le_pow_left₀ (norm_nonneg _) hLp_le 2,
        show (max 1 η⁻¹ * ‖f‖) ^ 2 + (η⁻¹ * ‖f‖) ^ 2 =
          ((max 1 η⁻¹) ^ 2 + η⁻¹ ^ 2) * ‖f‖ ^ 2 by ring]
    have hsq' : ‖u‖ ^ 2 ≤ (Real.sqrt ((max 1 η⁻¹) ^ 2 + η⁻¹ ^ 2) * ‖f‖) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_of_sq_le_sq hsq' (by positivity)
  · have h0 : (fracResolventKernel s η : E → ℝ) = 0 := funext (fracResolventKernel_of_not_pos hact)
    have hu0 : u = 0 := RealFracSobolev.ext <| by
      change fracResolventLp s η f = 0; simp [fracResolventLp, h0]
    rw [hu0, norm_zero]; positivity

/-- The continuous real-linear **fractional resolvent operator**
`fracResolvent s η : Lp ℝ 2 volume →L[ℝ] RealFracSobolev E s` representing `((-Δ)^s + η)⁻¹` for
`0 < s < 1` and `0 < η` (and `0` outside that parameter regime). -/
def fracResolvent (s η : ℝ) : Lp ℝ 2 (volume : Measure E) →L[ℝ] RealFracSobolev E s :=
  LinearMap.mkContinuous
    { toFun := fracResolventFun s η
      map_add' f g := RealFracSobolev.ext (map_add (fracResolventLp s η) f g)
      map_smul' c f := RealFracSobolev.ext (map_smul (fracResolventLp s η) c f) }
    (Real.sqrt ((max 1 η⁻¹) ^ 2 + η⁻¹ ^ 2))
    (norm_fracResolventFun_le s η)

/-- Underlying `L²` convolution definition of `(fracResolvent s η f).toLp`. -/
theorem fracResolvent_toLp_def (s η : ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    (fracResolvent s η f).toLp =
      TauCeti.convolutionLp (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (fracResolventKernel s η) volume f := by rfl

@[simp]
private lemma fracResolvent_toLp_eq (s η : ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    (fracResolvent s η f).toLp = fracResolventLp s η f := by rfl

/-- Elliptic `H^{2s}` lift of `fracResolvent s η f` for `0 ≤ s`. -/
def fracResolventTwoS {s : ℝ} (hs₀ : 0 ≤ s) (η : ℝ) (f : Lp ℝ 2 (volume : Measure E)) :
    RealFracSobolev E (2 * s) :=
  ⟨(fracResolvent s η f).toLp,
    memSobolev_fracResolventLp (fun _ ↦ ⟨mul_nonneg zero_le_two hs₀, le_rfl⟩) f⟩

/-- Definitional `L²` identity for `fracResolventTwoS`. -/
theorem fracResolventTwoS_def {s : ℝ} (hs₀ : 0 ≤ s) (η : ℝ)
    (f : Lp ℝ 2 (volume : Measure E)) :
    (fracResolventTwoS hs₀ η f).toLp = (fracResolvent s η f).toLp := by rfl

/-- The `H^{2s}` lift `fracResolventTwoS` has the same underlying `L²` function as
`fracResolvent s η f`. -/
@[simp, grind =]
theorem fracResolventTwoS_toLp {s : ℝ} (hs₀ : 0 ≤ s) (η : ℝ)
    (f : Lp ℝ 2 (volume : Measure E)) :
    (fracResolventTwoS hs₀ η f).toLp = (fracResolvent s η f).toLp := by rfl

/-- Almost-everywhere agreement of `(fracResolvent s η f).toLp` with the pointwise convolution
`fracResolventConv s η g` for any representative `f =ᵐ[volume] g`. -/
theorem fracResolvent_toLp_ae_of_ae {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    (f : Lp ℝ 2 (volume : Measure E)) {g : E → ℝ} (hfg : (f : E → ℝ) =ᵐ[volume] g) :
    ((fracResolvent s η f).toLp : E → ℝ) =ᵐ[volume] fracResolventConv s η g := by
  have hk := integrable_fracResolventKernel (E := E) hs₀ hs₁ hη
  have hg_mem : MemLp g 2 volume := (Lp.memLp f).ae_eq hfg
  have hf_eq : f = hg_mem.toLp g := Lp.ext (hfg.trans hg_mem.coeFn_toLp.symm)
  rw [fracResolvent_toLp_eq, hf_eq, fracResolventLp, fracResolventConv_eq_convolution]
  exact TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hk hg_mem

/-- Almost-everywhere agreement of `(fracResolvent s η f).toLp` with `fracResolventConv s η f`. -/
theorem fracResolvent_toLp_ae {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    (f : Lp ℝ 2 (volume : Measure E)) :
    ((fracResolvent s η f).toLp : E → ℝ) =ᵐ[volume] fracResolventConv s η f :=
  fracResolvent_toLp_ae_of_ae hs₀ hs₁ hη f EventuallyEq.rfl

/-- Fourier multiplier formula for `fracResolvent s η f`: almost everywhere in `ξ`,
`(fracResolvent s η f).fourierLp ξ = (((2π ‖ξ‖)^{2s} + η)⁻¹ : ℂ) * 𝓕 f(ξ)`. -/
theorem fourierLp_fracResolvent_ae {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    (f : Lp ℝ 2 (volume : Measure E)) :
    (fracResolvent s η f).fourierLp =ᵐ[volume]
      fun ξ : E ↦ ((((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ : ℝ) : ℂ) *
        (𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)) ξ := by
  rw [fourierLp_def, fracResolvent_toLp_eq]
  exact fourier_fracResolventLp_ae hs₀ hs₁ hη f

/-- Positivity preservation: if `0 ≤ᵐ[volume] f`, then `0 ≤ᵐ[volume] (fracResolvent s η f).toLp`. -/
theorem fracResolvent_nonneg_ae {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    {f : Lp ℝ 2 (volume : Measure E)} (hf : 0 ≤ᵐ[volume] (f : E → ℝ)) :
    0 ≤ᵐ[volume] ((fracResolvent s η f).toLp : E → ℝ) := by
  filter_upwards [fracResolvent_toLp_ae hs₀ hs₁ hη f] with x hx
  rw [Pi.zero_apply, hx]
  exact fracResolventConv_nonneg_of_ae s η hf x

/-- Real `L²` inner product equals the real part of the complexified Fourier `L²` inner product. -/
private lemma real_inner_eq_re_fourier_inner (f g : Lp ℝ 2 (volume : Measure E)) :
    ⟪f, g⟫_ℝ = RCLike.re ⟪(𝓕 (Complex.ofRealCLM.compLp f) : Lp ℂ 2 (volume : Measure E)),
      (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 (volume : Measure E))⟫_ℂ := by
  rw [Lp.inner_fourier_eq, L2.inner_def, L2.inner_def, RCLike.re_to_complex]
  change ∫ x : E, ⟪f x, g x⟫_ℝ =
    Complex.reCLM (∫ x : E, ⟪(Complex.ofRealCLM.compLp f) x, (Complex.ofRealCLM.compLp g) x⟫_ℂ)
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f, Complex.ofRealCLM.coeFn_compLp g] with x hx hy
  simp [hx, hy, mul_comm]

/-- **Weak PDE identity for `fracResolvent`.** For `0 < s < 1`, `0 < η`, `f ∈ L²(E; ℝ)`, and all
`v : RealFracSobolev E s`,
`(fracResolvent s η f).fracDirichletForm v + η * ⟪(fracResolvent s η f).toLp, v.toLp⟫_ℝ =
  ⟪f, v.toLp⟫_ℝ`. -/
theorem fracDirichletForm_fracResolvent_add_inner {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) (f : Lp ℝ 2 (volume : Measure E)) (v : RealFracSobolev E s) :
    (fracResolvent s η f).fracDirichletForm v +
      η * ⟪(fracResolvent s η f).toLp, v.toLp⟫_ℝ = ⟪f, v.toLp⟫_ℝ := by
  set u := fracResolvent s η f
  set F : Lp ℂ 2 (volume : Measure E) := 𝓕 (Complex.ofRealCLM.compLp f)
  have hdir := u.fracDirichletForm_eq_integral hs₀.le v
  have hin_uv : ⟪u.toLp, v.toLp⟫_ℝ = ∫ ξ : E, (u.fourierLp ξ * star (v.fourierLp ξ)).re := by
    rw [real_inner_eq_re_fourier_inner, ← u.fourierLp_def, ← v.fourierLp_def,
      L2.inner_def, RCLike.re_to_complex]
    change Complex.reCLM (∫ ξ : E, ⟪u.fourierLp ξ, v.fourierLp ξ⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [mul_comm])
  have hin_fv : ⟪f, v.toLp⟫_ℝ = ∫ ξ : E, (F ξ * star (v.fourierLp ξ)).re := by
    rw [real_inner_eq_re_fourier_inner, ← v.fourierLp_def, L2.inner_def, RCLike.re_to_complex]
    change Complex.reCLM (∫ ξ : E, ⟪F ξ, v.fourierLp ξ⟫_ℂ) = _
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    exact integral_congr_ae (.of_forall fun ξ ↦ by simp [mul_comm])
  have hint1 : Integrable (fun ξ : E ↦
      (2 * π * ‖ξ‖) ^ (2 * s) * (u.fourierLp ξ * star (v.fourierLp ξ)).re) volume := by
    have hi := L2.integrable_inner (𝕜 := ℂ) u.weightedFourier v.weightedFourier
    refine (Complex.reCLM.integrable_comp hi).congr ?_
    filter_upwards [u.weightedFourier_ae hs₀.le, v.weightedFourier_ae hs₀.le] with ξ hu hv
    change Complex.reCLM ⟪u.weightedFourier ξ, v.weightedFourier ξ⟫_ℂ = _
    rw [Complex.reCLM_apply, hu, hv]
    have hnn : 0 ≤ 2 * π * ‖ξ‖ := by positivity
    have hpow : (2 * π * ‖ξ‖) ^ s * (2 * π * ‖ξ‖) ^ s = (2 * π * ‖ξ‖) ^ (2 * s) := by
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hnn, Nat.cast_ofNat, mul_comm s 2]
    simp only [RCLike.inner_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
    have hre : ((((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) * v.fourierLp ξ *
        ((((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) * starRingEnd ℂ (u.fourierLp ξ))) =
        ((((2 * π * ‖ξ‖) ^ s * (2 * π * ‖ξ‖) ^ s : ℝ) : ℂ)) *
          (v.fourierLp ξ * starRingEnd ℂ (u.fourierLp ξ)) := by push_cast; ring
    rw [hre, Complex.re_ofReal_mul, hpow]
    simp [mul_comm]
  have hint2 : Integrable (fun ξ : E ↦ (u.fourierLp ξ * star (v.fourierLp ξ)).re) volume :=
    (Complex.reCLM.integrable_comp
      (L2.integrable_inner (𝕜 := ℂ) u.fourierLp v.fourierLp)).congr
      (.of_forall fun ξ ↦ by simp [mul_comm])
  rw [hdir, hin_uv, hin_fv, ← integral_const_mul, ← integral_add hint1 (hint2.const_mul η)]
  refine integral_congr_ae ?_
  filter_upwards [fourierLp_fracResolvent_ae hs₀ hs₁ hη f] with ξ hξ
  have hden : 0 < (2 * π * ‖ξ‖) ^ (2 * s) + η := by
    linarith [Real.rpow_nonneg (by positivity : 0 ≤ 2 * π * ‖ξ‖) (2 * s)]
  have hterm : (u.fourierLp ξ * star (v.fourierLp ξ)).re =
      ((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ * (F ξ * star (v.fourierLp ξ)).re := by
    change ((fracResolvent s η f).fourierLp ξ * star (v.fourierLp ξ)).re = _
    rw [hξ, mul_assoc]
    exact Complex.re_ofReal_mul _ _
  change (2 * π * ‖ξ‖) ^ (2 * s) * (u.fourierLp ξ * star (v.fourierLp ξ)).re +
      η * (u.fourierLp ξ * star (v.fourierLp ξ)).re = (F ξ * star (v.fourierLp ξ)).re
  rw [hterm]
  calc (2 * π * ‖ξ‖) ^ (2 * s) * (((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ *
          (F ξ * star (v.fourierLp ξ)).re) +
        η * (((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹ * (F ξ * star (v.fourierLp ξ)).re)
      = (((2 * π * ‖ξ‖) ^ (2 * s) + η) * ((2 * π * ‖ξ‖) ^ (2 * s) + η)⁻¹) *
          (F ξ * star (v.fourierLp ξ)).re := by ring
    _ = (F ξ * star (v.fourierLp ξ)).re := by rw [mul_inv_cancel₀ hden.ne', one_mul]

/-- Symmetric form of the weak PDE identity:
`u.fracDirichletForm (fracResolvent s η φ) + η * ⟪u.toLp, (fracResolvent s η φ).toLp⟫_ℝ =
  ⟪u.toLp, φ⟫_ℝ`. -/
theorem fracDirichletForm_fracResolvent_right_add_inner {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) (u : RealFracSobolev E s) (φ : Lp ℝ 2 (volume : Measure E)) :
    u.fracDirichletForm (fracResolvent s η φ) +
      η * ⟪u.toLp, (fracResolvent s η φ).toLp⟫_ℝ = ⟪u.toLp, φ⟫_ℝ := by
  rw [fracDirichletForm_symm, real_inner_comm (fracResolvent s η φ).toLp u.toLp,
    real_inner_comm φ u.toLp]
  exact fracDirichletForm_fracResolvent_add_inner hs₀ hs₁ hη φ u

/-- **Unique weak PDE characterization of `fracResolvent`.** For `0 < s < 1`, `0 < η`, and
`f ∈ L²(E; ℝ)`, an element `u : RealFracSobolev E s` solves
`u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ = ⟪f, v.toLp⟫_ℝ` for all `v : RealFracSobolev E s`
if and only if `u = fracResolvent s η f`. -/
theorem eq_fracResolvent_iff {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    (f : Lp ℝ 2 (volume : Measure E)) (u : RealFracSobolev E s) :
    (∀ v : RealFracSobolev E s,
      u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ = ⟪f, v.toLp⟫_ℝ) ↔
      u = fracResolvent s η f := by
  refine ⟨fun hu ↦ ?_, fun h v ↦ h ▸ fracDirichletForm_fracResolvent_add_inner hs₀ hs₁ hη f v⟩
  set u₀ := fracResolvent s η f
  set w := u - u₀
  have hw0 : w.fracDirichletForm w + η * ⟪w.toLp, w.toLp⟫_ℝ = 0 := by
    have hd : w.fracDirichletForm w = u.fracDirichletForm w - u₀.fracDirichletForm w :=
      fracDirichletForm_sub_left u u₀ w
    have hi : ⟪w.toLp, w.toLp⟫_ℝ = ⟪u.toLp, w.toLp⟫_ℝ - ⟪u₀.toLp, w.toLp⟫_ℝ := by
      conv_lhs => rw [show w.toLp = u.toLp - u₀.toLp from rfl]
      exact inner_sub_left u.toLp u₀.toLp w.toLp
    rw [hd, hi]
    linarith [hu w, fracDirichletForm_fracResolvent_add_inner hs₀ hs₁ hη f w]
  have hsemi : 0 ≤ w.fracDirichletForm w := w.fracSeminormSq_def ▸ w.fracSeminormSq_nonneg
  have hlp_zero : ⟪w.toLp, w.toLp⟫_ℝ = 0 := by nlinarith [real_inner_self_nonneg (x := w.toLp)]
  exact sub_eq_zero.mp (toLp_injective ((inner_self_eq_zero.mp hlp_zero).trans toLp_zero.symm))

end WeakResolvent

/-! ### 3. Weak Subsolution Comparison Principle and Exterior Tail Decay -/

section SubsolutionComparison

/-- For any measurable set `A` of finite measure, `fracResolventConv s η (A.indicator 1)` belongs to
both `L¹(E)` and `L^∞(E)`. -/
private lemma memLp_one_and_top_fracResolventConv_indicator {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) {A : Set E} (hA : MeasurableSet A) (hA_fin : volume A < ⊤) :
    MemLp (fracResolventConv s η (A.indicator (1 : E → ℝ))) 1 volume ∧
      MemLp (fracResolventConv s η (A.indicator (1 : E → ℝ))) ⊤ volume := by
  have hk := integrable_fracResolventKernel (E := E) hs₀ hs₁ hη
  have h1A_int : Integrable (A.indicator (1 : E → ℝ)) volume :=
    (integrableOn_const hA_fin.ne).integrable_indicator hA
  have hconv_int : Integrable (fracResolventConv s η (A.indicator (1 : E → ℝ))) volume := by
    rw [fracResolventConv_eq_convolution]
    exact hk.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) h1A_int
  refine ⟨memLp_one_iff_integrable.mpr hconv_int,
    memLp_top_of_bound hconv_int.aestronglyMeasurable η⁻¹ (.of_forall fun x ↦ ?_)⟩
  have hnn : 0 ≤ fracResolventConv s η (A.indicator (1 : E → ℝ)) x :=
    fracResolventConv_nonneg_of_ae s η
      (.of_forall fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y) x
  rw [Real.norm_of_nonneg hnn, fracResolventConv_apply]
  refine (integral_mono_of_nonneg
    (.of_forall fun y ↦ mul_nonneg (fracResolventKernel_nonneg s η (x - y))
      (indicator_nonneg (fun _ _ ↦ zero_le_one) y))
    (hk.comp_sub_left x) (.of_forall fun y ↦ ?_)).trans_eq ?_
  · by_cases hy : y ∈ A <;> simp [hy, fracResolventKernel_nonneg]
  · rw [integral_sub_left_eq_self _ volume x, integral_fracResolventKernel hs₀ hs₁ hη]

/-- **General `L^p` weak subsolution comparison principle (bounded-integrable test form).**
Let `0 < s < 1`, `0 < η`, `1 ≤ p ≤ ⊤`, `u : RealFracSobolev E s`, and `f : E → ℝ` with
`MemLp f p volume`. Suppose
`u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤ ∫ x, f x * v.toLp x`
holds for every `v : RealFracSobolev E s` satisfying `0 ≤ᵐ[volume] v.toLp`, `MemLp v.toLp 1 volume`,
and `MemLp v.toLp ⊤ volume`. Then `u.toLp ≤ᵐ[volume] fracResolventConv s η f`. -/
theorem fracResolvent_le_conv_of_subsolution_bdd {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) {p : ℝ≥0∞} (hp : 1 ≤ p) (u : RealFracSobolev E s) {f : E → ℝ}
    (hf : MemLp f p volume)
    (hsub : ∀ v : RealFracSobolev E s, 0 ≤ᵐ[volume] (v.toLp : E → ℝ) →
      MemLp v.toLp 1 volume → MemLp v.toLp ⊤ volume →
      u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤ ∫ x : E, f x * v.toLp x) :
    (u.toLp : E → ℝ) ≤ᵐ[volume] fracResolventConv s η f := by
  have hk := integrable_fracResolventKernel (E := E) hs₀ hs₁ hη
  have hconv_memLp : MemLp (fracResolventConv s η f) p volume :=
    (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr
      ((eLpNorm_fracResolventConv_le_inv_mul hs₀ hs₁ hη hp
        hf.aestronglyMeasurable).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))
  rw [← eventually_sub_nonneg]
  have : Fact (1 ≤ p) := ⟨hp⟩
  refine ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite
    (fun A _ hA_fin ↦ ?_) (fun A hA hA_fin ↦ ?_)
  · have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA_fin.ne
    exact ((hconv_memLp.restrict A).integrable hp).sub
      (((Lp.memLp u.toLp).restrict A).integrable one_le_two)
  · have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hA_fin.ne
    set φ_A : Lp ℝ 2 (volume : Measure E) := indicatorConstLp 2 hA hA_fin.ne (1 : ℝ)
    set v_A : RealFracSobolev E s := fracResolvent s η φ_A
    set K_A : E → ℝ := fracResolventConv s η (A.indicator (1 : E → ℝ))
    have hφ_ae : (φ_A : E → ℝ) =ᵐ[volume] A.indicator (1 : E → ℝ) := indicatorConstLp_coeFn
    have hv_ae : (v_A.toLp : E → ℝ) =ᵐ[volume] K_A :=
      fracResolvent_toLp_ae_of_ae hs₀ hs₁ hη φ_A hφ_ae
    have hφ_nn : 0 ≤ᵐ[volume] (φ_A : E → ℝ) :=
      hφ_ae.mono fun x hx ↦ by
        rw [Pi.zero_apply, hx]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hv_nn : 0 ≤ᵐ[volume] (v_A.toLp : E → ℝ) := fracResolvent_nonneg_ae hs₀ hs₁ hη hφ_nn
    obtain ⟨hKA_1, hKA_top⟩ := memLp_one_and_top_fracResolventConv_indicator hs₀ hs₁ hη hA hA_fin
    have hlhs : u.fracDirichletForm v_A + η * ⟪u.toLp, v_A.toLp⟫_ℝ = ∫ x in A, u.toLp x := by
      rw [fracDirichletForm_fracResolvent_right_add_inner hs₀ hs₁ hη u φ_A,
        real_inner_comm, L2.inner_indicatorConstLp_one hA hA_fin.ne u.toLp]
    have htest := hsub v_A hv_nn (hKA_1.ae_eq hv_ae.symm) (hKA_top.ae_eq hv_ae.symm)
    rw [hlhs] at htest
    set q : ℝ≥0∞ := ENNReal.conjExponent p
    have : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp
    have hKA_q : MemLp K_A q volume :=
      hKA_1.of_le_of_le hKA_top one_ne_zero (ENNReal.HolderConjugate.one_le q p) le_top
    have hfKA_int : Integrable (fun x : E ↦ ‖f x‖ * K_A x) volume :=
      memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hf.norm hKA_q)
    have hprod_int : Integrable (Function.uncurry fun (x y : E) ↦
        f x * fracResolventKernel s η (x - y))
        (volume.prod (volume.restrict A)) := by
      have hmeas_p : AEStronglyMeasurable
          (Function.uncurry fun (x y : E) ↦ f x * fracResolventKernel s η (x - y))
          (volume.prod (volume.restrict A)) :=
        ((hf.aestronglyMeasurable.comp_fst).mul
          (hk.aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub volume volume))).mono_measure
          (Measure.prod_mono le_rfl Measure.restrict_le_self)
      refine (integrable_prod_iff hmeas_p).mpr ⟨.of_forall fun x ↦
        ((hk.comp_sub_left x).const_mul (f x)).integrableOn, ?_⟩
      refine hfKA_int.mono' hmeas_p.norm.integral_prod_right' (.of_forall fun x ↦ ?_)
      simp only [Function.uncurry_apply_pair, norm_mul, integral_const_mul,
        Real.norm_of_nonneg (fracResolventKernel_nonneg s η _)]
      have hKA_eq : ∫ y in A, fracResolventKernel s η (x - y) = K_A x := by
        rw [← integral_indicator hA]
        exact integral_congr_ae (.of_forall fun y ↦ by by_cases hy : y ∈ A <;> simp [hy])
      have hKA_nn : 0 ≤ K_A x :=
        fracResolventConv_nonneg_of_ae s η
          (.of_forall fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y) x
      rw [hKA_eq, norm_norm, Real.norm_of_nonneg hKA_nn]
    have hrhs : ∫ x : E, f x * v_A.toLp x = ∫ y in A, fracResolventConv s η f y := by
      have hcongr : (∫ x : E, f x * v_A.toLp x) = ∫ x : E, f x * K_A x :=
        integral_congr_ae (hv_ae.mono fun x hx ↦ by dsimp only; rw [hx])
      have hKA_inner : ∀ x : E, f x * K_A x =
          ∫ y in A, f x * fracResolventKernel s η (x - y) := fun x ↦ by
        rw [integral_const_mul]; congr 1
        simp only [K_A, fracResolventConv_apply, ← integral_indicator hA]
        exact integral_congr_ae (.of_forall fun y ↦ by by_cases hy : y ∈ A <;> simp [hy])
      rw [hcongr, show (∫ x : E, f x * K_A x) =
          ∫ x : E, ∫ y in A, f x * fracResolventKernel s η (x - y) from
          integral_congr_ae (.of_forall hKA_inner),
        integral_integral_swap hprod_int]
      refine setIntegral_congr_fun hA fun y _ ↦ ?_
      simp only [fracResolventConv_apply]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; rw [show x - y = -(y - x) by abel, fracResolventKernel_neg, mul_comm]
    rw [Pi.sub_def, integral_sub ((hconv_memLp.restrict A).integrable hp)
      (((Lp.memLp u.toLp).restrict A).integrable one_le_two)]
    linarith [htest.trans_eq hrhs]

/-- **General `L^p` weak subsolution comparison principle (`1 ≤ p ≤ ⊤`).**
If `u : RealFracSobolev E s` and `f ∈ L^p(E)` satisfy
`u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤ ∫ x, f x * v.toLp x`
for every nonnegative `v : RealFracSobolev E s`, then
`u.toLp ≤ᵐ[volume] fracResolventConv s η f`. -/
theorem fracResolvent_le_conv_of_subsolution {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) {p : ℝ≥0∞} (hp : 1 ≤ p) (u : RealFracSobolev E s) {f : E → ℝ}
    (hf : MemLp f p volume)
    (hsub : ∀ v : RealFracSobolev E s, 0 ≤ᵐ[volume] (v.toLp : E → ℝ) →
      u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤ ∫ x : E, f x * v.toLp x) :
    (u.toLp : E → ℝ) ≤ᵐ[volume] fracResolventConv s η f :=
  fracResolvent_le_conv_of_subsolution_bdd hs₀ hs₁ hη hp u hf fun v hv _ _ ↦ hsub v hv

/-- **`L²` weak subsolution comparison principle.** For `0 < s < 1`, `0 < η`,
`u : RealFracSobolev E s`, and `f : Lp ℝ 2 volume`, if
`u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤ ⟪f, v.toLp⟫_ℝ` for all `v : RealFracSobolev E s`
with `0 ≤ᵐ[volume] v.toLp`, then `u.toLp ≤ᵐ[volume] (fracResolvent s η f).toLp` and
`u.toLp ≤ᵐ[volume] fracResolventConv s η f`. -/
theorem fracResolvent_le_of_subsolution {s η : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hη : 0 < η)
    (u : RealFracSobolev E s) (f : Lp ℝ 2 (volume : Measure E))
    (hsub : ∀ v : RealFracSobolev E s, 0 ≤ᵐ[volume] (v.toLp : E → ℝ) →
      u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤ ⟪f, v.toLp⟫_ℝ) :
    ((u.toLp : E → ℝ) ≤ᵐ[volume] ((fracResolvent s η f).toLp : E → ℝ)) ∧
      ((u.toLp : E → ℝ) ≤ᵐ[volume] fracResolventConv s η f) := by
  have hconv : (u.toLp : E → ℝ) ≤ᵐ[volume] fracResolventConv s η f :=
    fracResolvent_le_conv_of_subsolution hs₀ hs₁ hη one_le_two u (Lp.memLp f) fun v hv ↦ by
      simpa [L2.inner_def, mul_comm] using hsub v hv
  refine ⟨?_, hconv⟩
  filter_upwards [hconv, fracResolvent_toLp_ae hs₀ hs₁ hη f] with x hx1 hx2
  exact hx1.trans_eq hx2.symm

/-- Pointwise `O(‖x‖^{-N - 2s})` tail bound for `fracResolventConv s η f` when `f ≥ 0` is
integrable and vanishes a.e. outside `closedBall 0 R`. -/
theorem fracResolventConv_le_rpow_of_ae_zero_compl_closedBall {s η R : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hη : 0 < η) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : E → ℝ}, 0 ≤ᵐ[volume] f → Integrable f volume →
      (∀ᵐ y : E ∂volume, y ∉ closedBall (0 : E) R → f y = 0) →
      ∀ x : E, 2 * R ≤ ‖x‖ →
        fracResolventConv s η f x ≤
          C * (∫ y : E, f y) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨K₁, hK₁_pos, htail⟩ := exists_fracResolventKernel_tail_le (E := E) hs₀ hs₁ hη
  refine ⟨K₁ * (2 : ℝ) ^ (N + 2 * s), by positivity, fun {f} hf_nn hf_int hf_supp x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := by linarith
  have hx2_pos : 0 < ‖x‖ / 2 := half_pos hx_pos
  rw [fracResolventConv_apply]
  set M : ℝ := K₁ * (2 : ℝ) ^ (N + 2 * s) * ‖x‖ ^ (-N - 2 * s)
  have hbd_ae : ∀ᵐ y : E ∂volume,
      fracResolventKernel s η (x - y) * f y ≤ M * f y := by
    filter_upwards [hf_nn, hf_supp] with y hy_nn hy_supp
    by_cases hyB : y ∈ closedBall (0 : E) R
    · have hy_norm : ‖y‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hyB
      have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
      have hxy_ne : x - y ≠ 0 := norm_pos_iff.mp (hx2_pos.trans_le hxy_ge)
      have hpow : ‖x - y‖ ^ (-N - 2 * s) ≤ (2 : ℝ) ^ (N + 2 * s) * ‖x‖ ^ (-N - 2 * s) := by
        calc ‖x - y‖ ^ (-N - 2 * s)
            ≤ (‖x‖ / 2) ^ (-N - 2 * s) :=
              Real.rpow_le_rpow_of_nonpos hx2_pos hxy_ge (by linarith)
          _ = (2 : ℝ) ^ (N + 2 * s) * ‖x‖ ^ (-N - 2 * s) := by
              rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
                show -(-N - 2 * s) = N + 2 * s by ring, mul_comm]
      have hK_le : fracResolventKernel s η (x - y) ≤ M :=
        (htail (x - y) hxy_ne).trans (by
          dsimp only [M, N]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow hK₁_pos.le)
      exact mul_le_mul_of_nonneg_right hK_le hy_nn
    · rw [hy_supp hyB, mul_zero, mul_zero]
  by_cases hconv_int : Integrable (fun y : E ↦ fracResolventKernel s η (x - y) * f y) volume
  · exact (integral_mono_ae hconv_int (hf_int.const_mul M) hbd_ae).trans_eq
      (by rw [integral_const_mul]; dsimp only [M, N]; ring)
  · rw [integral_undef hconv_int]
    exact mul_nonneg (mul_nonneg (by positivity) (integral_nonneg_of_ae hf_nn))
      (Real.rpow_nonneg hx_pos.le _)

/-- **Exterior `O(‖x‖^{-N - 2s})` decay for weak subsolutions with compactly supported source.**
If `u : RealFracSobolev E s` satisfies `u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤ ∫ f * v`
for all nonnegative `v : RealFracSobolev E s`, where `0 ≤ᵐ f`, `Integrable f volume`, and `f = 0`
a.e. outside `closedBall 0 R` (`0 < R`), then there exists `C > 0` such that
`u.toLp x ≤ C * ‖x‖ ^ (-N - 2 * s)` for almost every `x` with `2 * R ≤ ‖x‖`. -/
theorem exists_ae_le_rpow_of_subsolution_closedBall {s η R : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hη : 0 < η) (hR : 0 < R) (u : RealFracSobolev E s) {f : E → ℝ}
    (hf_nn : 0 ≤ᵐ[volume] f) (hf_int : Integrable f volume)
    (hf_supp : ∀ᵐ y : E ∂volume, y ∉ closedBall (0 : E) R → f y = 0)
    (hsub : ∀ v : RealFracSobolev E s, 0 ≤ᵐ[volume] (v.toLp : E → ℝ) →
      u.fracDirichletForm v + η * ⟪u.toLp, v.toLp⟫_ℝ ≤ ∫ x : E, f x * v.toLp x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : E ∂volume, 2 * R ≤ ‖x‖ →
      u.toLp x ≤ C * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) := by
  obtain ⟨C₀, hC₀_pos, htail⟩ :=
    fracResolventConv_le_rpow_of_ae_zero_compl_closedBall (E := E) hs₀ hs₁ hη hR
  have hcomp := fracResolvent_le_conv_of_subsolution hs₀ hs₁ hη le_rfl u
    (memLp_one_iff_integrable.mpr hf_int) hsub
  have hint_nn : 0 ≤ ∫ y : E, f y := integral_nonneg_of_ae hf_nn
  refine ⟨C₀ * (∫ y : E, f y) + 1, by positivity, ?_⟩
  filter_upwards [hcomp] with x hx hnorm
  calc u.toLp x ≤ fracResolventConv s η f x := hx
    _ ≤ C₀ * (∫ y : E, f y) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) :=
        htail hf_nn hf_int hf_supp x hnorm
    _ ≤ (C₀ * (∫ y : E, f y) + 1) * ‖x‖ ^ (-(Module.finrank ℝ E : ℝ) - 2 * s) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg x) _)

end SubsolutionComparison

/-! ### 4. Young Convolution Regularity, `C₀(E)` Continuity, and Uniform Cobounded Decay -/

section ConvolutionDecay

/-- General Young convolution inequality for `fracResolventConv`: when `2 * s < dim E`,
`1 ≤ q < dim E / (dim E - 2 * s)`, `1 ≤ p ≤ ⊤`, and `(ofReal q)⁻¹ + p⁻¹ = 1 + r⁻¹`,
`eLpNorm (fracResolventConv s η f) r ≤ eLpNorm (fracResolventKernel s η) (ofReal q) * eLpNorm f p`.
-/
theorem eLpNorm_fracResolventConv_le {s η q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) (hq₁ : 1 ≤ q)
    (hq₂ : q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hpqr : (ENNReal.ofReal q)⁻¹ + p⁻¹ = 1 + r⁻¹)
    {f : E → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fracResolventConv s η f) r volume ≤
      eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal q) volume *
        eLpNorm f p volume := by
  have hk_q := memLp_fracResolventKernel (E := E) hs₀ hs₁ hN hη hq₁ hq₂
  have hq_enn : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.mpr hq₁
  rw [fracResolventConv_eq_convolution]
  calc eLpNorm ((fracResolventKernel s η) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) r volume
      ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ‖ₑ *
          eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal q) volume *
            eLpNorm f p volume :=
        eLpNorm_convolution_le_of_inv_add_inv_eq (ContinuousLinearMap.lsmul ℝ ℝ)
          hq_enn hp hpqr hk_q.aestronglyMeasurable hf
    _ ≤ 1 * eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal q) volume *
          eLpNorm f p volume := by
        gcongr
        exact ENNReal.coe_le_one_iff.mpr ContinuousLinearMap.opNNNorm_lsmul_le
    _ = eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal q) volume *
          eLpNorm f p volume := by rw [one_mul]

/-- `MemLp` consequence of Young's convolution inequality for `fracResolventConv`. -/
theorem memLp_fracResolventConv {s η q : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η) (hq₁ : 1 ≤ q)
    (hq₂ : q < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2 * s))
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hpqr : (ENNReal.ofReal q)⁻¹ + p⁻¹ = 1 + r⁻¹)
    {f : E → ℝ} (hf : MemLp f p volume) :
    MemLp (fracResolventConv s η f) r volume := by
  have hk_q := memLp_fracResolventKernel (E := E) hs₀ hs₁ hN hη hq₁ hq₂
  have hr₀ : r ≠ 0 := by
    rintro rfl
    have hq_inv : (ENNReal.ofReal q)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (ENNReal.one_le_ofReal.mpr hq₁)
    have hp_inv : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
    simp only [ENNReal.inv_zero, add_top] at hpqr
    have hlt : (ENNReal.ofReal q)⁻¹ + p⁻¹ < ⊤ :=
      ENNReal.add_lt_top.mpr
        ⟨hq_inv.trans_lt ENNReal.one_lt_top, hp_inv.trans_lt ENNReal.one_lt_top⟩
    exact hlt.ne hpqr
  exact (memLp_iff_eLpNorm_of_ne_zero hr₀).mpr
    ((eLpNorm_fracResolventConv_le hs₀ hs₁ hN hη hq₁ hq₂ hp hpqr hf.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top hk_q.eLpNorm_lt_top hf.eLpNorm_lt_top))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Arithmetic helper: if `2 * s < N` and `N / (2 * s) < m`, then `1 < m`, `1 < m.conjExponent`,
`m.conjExponent < N / (N - 2 * s)`, and `(ofReal m.conjExponent).HolderConjugate (ofReal m)`. -/
private lemma conjExponent_lt_critDual {s m : ℝ} (hs₀ : 0 < s)
    (hN : 2 * s < Module.finrank ℝ E)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m) :
    1 < m ∧ 1 < m.conjExponent ∧
      m.conjExponent < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2 * s) ∧
      (ENNReal.ofReal m.conjExponent).HolderConjugate (ENNReal.ofReal m) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hs2 : 0 < 2 * s := by positivity
  have hNs : 0 < N - 2 * s := by linarith
  have hm1 : 1 < m := ((one_lt_div hs2).mpr hN).trans hm
  have hm'_gt1 : 1 < m.conjExponent := by
    rw [Real.conjExponent, one_lt_div (by linarith)]; linarith
  have hconj_r : m.conjExponent.HolderConjugate m :=
    (Real.HolderConjugate.conjExponent hm1).symm
  refine ⟨hm1, hm'_gt1, ?_, ENNReal.HolderConjugate.of_toReal ?_⟩
  · rw [Real.conjExponent, div_lt_div_iff₀ (by linarith) hNs]
    nlinarith [(div_lt_iff₀ hs2).mp hm]
  · rwa [ENNReal.toReal_ofReal hconj_r.pos.le, ENNReal.toReal_ofReal (zero_lt_one.trans hm1).le]

/-- `MemLp` of `fracResolventKernel s η` at the conjugate exponent `m.conjExponent` whenever
`2 * s < dim E` and `dim E / (2 * s) < m`. -/
theorem memLp_conjExponent_fracResolventKernel {s η m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m) :
    MemLp (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent) volume := by
  obtain ⟨_, hm'1, hm'2, _⟩ := conjExponent_lt_critDual (E := E) hs₀ hN hm
  exact memLp_fracResolventKernel hs₀ hs₁ hN hη hm'1.le hm'2

/-- Pointwise integrability of `y ↦ fracResolventKernel s η (x - y) * g y` for `g ∈ L^m(E)` with
`dim E / (2 * s) < m`. -/
private lemma integrable_fracResolventKernel_sub_mul {s η m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m) {g : E → ℝ}
    (hg : MemLp g (ENNReal.ofReal m) volume) (x : E) :
    Integrable (fun y : E ↦ fracResolventKernel s η (x - y) * g y) volume := by
  obtain ⟨_, _, _, hconj⟩ := conjExponent_lt_critDual (E := E) hs₀ hN hm
  have hk_m' :=
    (memLp_conjExponent_fracResolventKernel (E := E) hs₀ hs₁ hN hη hm).comp_measurePreserving
      (Measure.measurePreserving_sub_left volume x)
  exact memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hk_m' hg)

/-- Uniform pointwise Hölder bound for `fracResolventConv s η g` when `dim E / (2 * s) < m`:
for every `x : E`, `|fracResolventConv s η g x|` is bounded by
`(eLpNorm (fracResolventKernel s η) (ofReal m.conjExponent) * eLpNorm g (ofReal m)).toReal`. -/
theorem abs_fracResolventConv_le {s η m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m) {g : E → ℝ}
    (hg : MemLp g (ENNReal.ofReal m) volume) (x : E) :
    |fracResolventConv s η g x| ≤
      (eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent) volume *
        eLpNorm g (ENNReal.ofReal m) volume).toReal := by
  obtain ⟨_, _, _, hconj⟩ := conjExponent_lt_critDual (E := E) hs₀ hN hm
  have hk_m' := memLp_conjExponent_fracResolventKernel (E := E) hs₀ hs₁ hN hη hm
  have htr : eLpNorm (fun y : E ↦ fracResolventKernel s η (x - y))
      (ENNReal.ofReal m.conjExponent) volume =
      eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent) volume :=
    eLpNorm_comp_measurePreserving hk_m'.aestronglyMeasurable
      (Measure.measurePreserving_sub_left volume x)
  have hle_enorm : ‖fracResolventConv s η g x‖ₑ ≤
      eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent) volume *
        eLpNorm g (ENNReal.ofReal m) volume := by
    rw [fracResolventConv_apply]
    exact (TauCeti.enorm_integral_mul_le (p := ENNReal.ofReal m.conjExponent)
      (q := ENNReal.ofReal m)).trans_eq (congrArg (· * eLpNorm g (ENNReal.ofReal m) volume) htr)
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top hk_m'.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne) hle_enorm

/-- `L^∞` bound for `fracResolventConv s η g` when `dim E / (2 * s) < m`. -/
theorem eLpNorm_fracResolventConv_top_le {s η m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m) {g : E → ℝ}
    (hg : AEStronglyMeasurable g volume) :
    eLpNorm (fracResolventConv s η g) ⊤ volume ≤
      eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent) volume *
        eLpNorm g (ENNReal.ofReal m) volume := by
  obtain ⟨hm1, hm'1, hm'2, hconj⟩ := conjExponent_lt_critDual (E := E) hs₀ hN hm
  have hpqr : (ENNReal.ofReal m.conjExponent)⁻¹ + (ENNReal.ofReal m)⁻¹ = 1 + (⊤ : ℝ≥0∞)⁻¹ := by
    simpa using ENNReal.HolderConjugate.inv_add_inv_eq_one
      (ENNReal.ofReal m.conjExponent) (ENNReal.ofReal m)
  exact eLpNorm_fracResolventConv_le hs₀ hs₁ hN hη hm'1.le hm'2
    (ENNReal.one_le_ofReal.mpr hm1.le) hpqr hg

/-- Pointwise subtraction linearity of `fracResolventConv s η` on `L^m(E)` (`m > N / (2s)`). -/
private lemma fracResolventConv_sub_apply {s η m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m) {g₁ g₂ : E → ℝ}
    (hg₁ : MemLp g₁ (ENNReal.ofReal m) volume) (hg₂ : MemLp g₂ (ENNReal.ofReal m) volume) (x : E) :
    fracResolventConv s η g₁ x - fracResolventConv s η g₂ x =
      fracResolventConv s η (g₁ - g₂) x := by
  rw [fracResolventConv_apply, fracResolventConv_apply, fracResolventConv_apply,
    ← integral_sub (integrable_fracResolventKernel_sub_mul hs₀ hs₁ hN hη hm hg₁ x)
      (integrable_fracResolventKernel_sub_mul hs₀ hs₁ hN hη hm hg₂ x)]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [mul_sub])

/-- Uniform error estimate `|fracResolventConv s η g₁ x - fracResolventConv s η g₂ x| ≤ ...` when
`eLpNorm (g₁ - g₂) (ofReal m) ≤ ofReal δ`. -/
private lemma abs_fracResolventConv_sub_le_of_eLpNorm_le {s η m δ : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m) (hδ : 0 ≤ δ) {g₁ g₂ : E → ℝ}
    (hg₁ : MemLp g₁ (ENNReal.ofReal m) volume) (hg₂ : MemLp g₂ (ENNReal.ofReal m) volume)
    (hdist : eLpNorm (g₁ - g₂) (ENNReal.ofReal m) volume ≤ ENNReal.ofReal δ) (x : E) :
    |fracResolventConv s η g₁ x - fracResolventConv s η g₂ x| ≤
      ((eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent) volume).toReal +
        1) * δ := by
  have hk_m' := memLp_conjExponent_fracResolventKernel (E := E) hs₀ hs₁ hN hη hm
  rw [fracResolventConv_sub_apply hs₀ hs₁ hN hη hm hg₁ hg₂ x]
  calc |fracResolventConv s η (g₁ - g₂) x|
      ≤ (eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent) volume *
          eLpNorm (g₁ - g₂) (ENNReal.ofReal m) volume).toReal :=
        abs_fracResolventConv_le hs₀ hs₁ hN hη hm (hg₁.sub hg₂) x
    _ ≤ (eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent) volume *
          ENNReal.ofReal δ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hk_m'.eLpNorm_lt_top.ne ENNReal.ofReal_ne_top)
          (by gcongr)
    _ = (eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent) volume).toReal *
          δ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hδ

/-- Cobounded vanishing of `fracResolventConv s η φ` for continuous compactly supported `φ`. -/
private lemma tendsto_fracResolventConv_cobounded_zero_of_hasCompactSupport {s η : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    Tendsto (fracResolventConv s η φ) (Bornology.cobounded E) (𝓝 0) := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  obtain ⟨R, hR_sub⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : E)
  set R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hφ_zero : ∀ y : E, y ∉ closedBall (0 : E) R₁ → φ y = 0 := fun y hy ↦ by
    by_contra hne
    exact hy (closedBall_subset_closedBall (le_max_left R 1)
      (hR_sub (subset_tsupport φ (Function.mem_support.mpr hne))))
  have hφ_int : Integrable (fun y : E ↦ |φ y|) volume :=
    hφ_cont.abs.integrable_of_hasCompactSupport hφ_supp.norm
  obtain ⟨C, _, htail⟩ :=
    fracResolventConv_le_rpow_of_ae_zero_compl_closedBall (E := E) hs₀ hs₁ hη hR₁_pos
  set α : ℝ := (Module.finrank ℝ E : ℝ) + 2 * s
  have hα_pos : 0 < α := by linarith
  have hlim : Tendsto (fun x : E ↦ C * (∫ y : E, |φ y|) * ‖x‖ ^ (-α))
      (Bornology.cobounded E) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hα_pos).comp tendsto_norm_cobounded_atTop).const_mul
        (C * ∫ y : E, |φ y|)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ?_ hlim)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop (2 * R₁))]
    with x hx
  have hpt_eq : ∀ y : E, ‖fracResolventKernel s η (x - y) * φ y‖ =
      fracResolventKernel s η (x - y) * |φ y| := fun y ↦ by
    rw [norm_mul, Real.norm_of_nonneg (fracResolventKernel_nonneg s η (x - y)), Real.norm_eq_abs]
  have hle_abs : ‖fracResolventConv s η φ x‖ ≤ fracResolventConv s η (fun y ↦ |φ y|) x := by
    rw [fracResolventConv_apply, fracResolventConv_apply]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall hpt_eq))
  rw [show -α = -(Module.finrank ℝ E : ℝ) - 2 * s by simp only [α]; ring]
  exact hle_abs.trans (htail (.of_forall fun _ ↦ abs_nonneg _) hφ_int
    (.of_forall fun y hy ↦ by simp [hφ_zero y hy]) x hx)

/-- **Continuity of `fracResolventConv s η g`** for `g ∈ L^m(E)` in the subcritical regime
`dim E / (2 * s) < m < ∞`. -/
theorem continuous_fracResolventConv {s η m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m) {g : E → ℝ}
    (hg : MemLp g (ENNReal.ofReal m) volume) :
    Continuous (fracResolventConv s η g) := by
  have hk_loc : LocallyIntegrable (fracResolventKernel s η : E → ℝ) volume :=
    (integrable_fracResolventKernel hs₀ hs₁ hη).locallyIntegrable
  set Knorm : ℝ := (eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent)
    volume).toReal
  have hK_nn : 0 ≤ Knorm := ENNReal.toReal_nonneg
  refine Metric.continuous_iff.mpr fun x₀ ε hε ↦ ?_
  set δ : ℝ := ε / (3 * (Knorm + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨φ, hφ_supp, hφ_dist, hφ_cont, hφ_mem⟩ :=
    hg.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hφ_conv_cont : Continuous (fracResolventConv s η φ) :=
    fracResolventConv_eq_convolution s η φ ▸
      hφ_supp.continuous_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hk_loc hφ_cont
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuous_iff.mp hφ_conv_cont x₀ (ε / 3) (by positivity)
  have herr : ∀ x : E, |fracResolventConv s η g x - fracResolventConv s η φ x| ≤ ε / 3 := fun x ↦
    (abs_fracResolventConv_sub_le_of_eLpNorm_le hs₀ hs₁ hN hη hm hδ_pos.le hg hφ_mem hφ_dist
      x).trans_eq (by simp only [δ, Knorm]; field_simp)
  refine ⟨r, hr_pos, fun x hx ↦ ?_⟩
  rw [Real.dist_eq]
  have hmid : |fracResolventConv s η φ x - fracResolventConv s η φ x₀| < ε / 3 := by
    simpa [Real.dist_eq] using hr x hx
  linarith [abs_sub_le (fracResolventConv s η g x) (fracResolventConv s η φ x)
    (fracResolventConv s η g x₀), abs_sub_le (fracResolventConv s η φ x)
    (fracResolventConv s η φ x₀) (fracResolventConv s η g x₀),
    abs_sub_comm (fracResolventConv s η φ x₀) (fracResolventConv s η g x₀), herr x, herr x₀]

/-- **Vanishing at infinity (`C₀(E)` decay) of `fracResolventConv s η g`** for `g ∈ L^m(E)` when
`2 * s < dim E` and `dim E / (2 * s) < m < ∞`. -/
theorem tendsto_conv_fracResolventKernel_cobounded_zero {s η m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m) {g : E → ℝ}
    (hg : MemLp g (ENNReal.ofReal m) volume) :
    Tendsto (fracResolventConv s η g) (Bornology.cobounded E) (𝓝 0) := by
  set Knorm : ℝ := (eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent)
    volume).toReal
  have hK_nn : 0 ≤ Knorm := ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (Knorm + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨φ, hφ_supp, hφ_dist, hφ_cont, hφ_mem⟩ :=
    hg.exists_hasCompactSupport_eLpNorm_sub_le_of_locallyCompactSpace ENNReal.ofReal_ne_top
      (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  have hφ_tendsto :=
    tendsto_fracResolventConv_cobounded_zero_of_hasCompactSupport hs₀ hs₁ hN hη hφ_cont hφ_supp
  filter_upwards [(Metric.tendsto_nhds.mp hφ_tendsto) (ε / 2) (half_pos hε)] with x hx
  rw [Real.dist_eq, sub_zero] at hx ⊢
  have herr : |fracResolventConv s η g x - fracResolventConv s η φ x| ≤ ε / 2 :=
    (abs_fracResolventConv_sub_le_of_eLpNorm_le hs₀ hs₁ hN hη hm hδ_pos.le hg hφ_mem hφ_dist
      x).trans_eq (by simp only [δ, Knorm]; field_simp)
  have htri := abs_sub_le (fracResolventConv s η g x) (fracResolventConv s η φ x) 0
  rw [sub_zero, sub_zero] at htri; linarith

/-- **Uniform cobounded decay for an `L^m`-convergent sequence (`m > dim E / (2s)`).**
If `gseq n ∈ L^m(E)`, `g ∈ L^m(E)`, and `eLpNorm (gseq n - g) (ofReal m) volume → 0` as
`n → ∞`, then `fracResolventConv s η (gseq n) x → 0` as `x → cobounded E` uniformly in `n : ℕ`. -/
theorem tendsto_uniform_conv_fracResolventKernel_cobounded_zero {s η m : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E) (hη : 0 < η)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m)
    {gseq : ℕ → E → ℝ} {g : E → ℝ}
    (hgseq : ∀ n : ℕ, MemLp (gseq n) (ENNReal.ofReal m) volume)
    (hg : MemLp g (ENNReal.ofReal m) volume)
    (hconv : Tendsto (fun n : ℕ ↦ eLpNorm (gseq n - g) (ENNReal.ofReal m) volume) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : E in Bornology.cobounded E, ∀ n : ℕ,
      |fracResolventConv s η (gseq n) x| < ε := by
  set Knorm : ℝ := (eLpNorm (fracResolventKernel s η : E → ℝ) (ENNReal.ofReal m.conjExponent)
    volume).toReal
  have hK_nn : 0 ≤ Knorm := ENNReal.toReal_nonneg
  intro ε hε
  set δ : ℝ := ε / (2 * (Knorm + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hconv.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos)))
  have hg_ev : ∀ᶠ x : E in Bornology.cobounded E, |fracResolventConv s η g x| < ε / 2 := by
    simpa [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (tendsto_conv_fracResolventKernel_cobounded_zero hs₀ hs₁ hN hη hm hg))
        (ε / 2) (half_pos hε)
  have hfin_ev : ∀ᶠ x : E in Bornology.cobounded E, ∀ n ∈ Finset.range N₀,
      |fracResolventConv s η (gseq n) x| < ε := by
    rw [Filter.eventually_all_finset]; intro n _
    simpa [Real.dist_eq] using
      (Metric.tendsto_nhds.mp
        (tendsto_conv_fracResolventKernel_cobounded_zero hs₀ hs₁ hN hη hm (hgseq n))) ε hε
  filter_upwards [hg_ev, hfin_ev] with x hxg hxf n
  by_cases hn : n < N₀
  · exact hxf n (Finset.mem_range.mpr hn)
  · have herr : |fracResolventConv s η (gseq n) x - fracResolventConv s η g x| ≤ ε / 2 :=
      (abs_fracResolventConv_sub_le_of_eLpNorm_le hs₀ hs₁ hN hη hm hδ_pos.le (hgseq n) hg
        (hN₀ n (le_of_not_gt hn)).le x).trans_eq (by simp only [δ, Knorm]; field_simp)
    have htri := abs_sub_le (fracResolventConv s η (gseq n) x) (fracResolventConv s η g x) 0
    rw [sub_zero, sub_zero] at htri; linarith

/-- **Uniform cobounded decay along an arbitrary filter `l` with varying parameters
`η_a ≥ η₀ > 0`.**
If `η₀ ≤ η a` eventually along `l` and `eLpNorm (ga a - g) (ofReal m) volume → 0` along `l`
(`m > dim E / (2s)`), then for every `ε > 0` there exist `R > 0` and an `l`-eventual set `S ∈ l`
such that `|fracResolventConv s (η a) (ga a) x| < ε` for all `a ∈ S` and all `x` with `R ≤ ‖x‖`. -/
theorem tendsto_uniform_conv_fracResolventKernel_of_le_eta {ι : Type*} {l : Filter ι}
    {s η₀ m : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hN : 2 * s < Module.finrank ℝ E) (hη₀ : 0 < η₀)
    (hm : (Module.finrank ℝ E : ℝ) / (2 * s) < m)
    {η : ι → ℝ} (hη : ∀ᶠ a in l, η₀ ≤ η a)
    {ga : ι → E → ℝ} {g : E → ℝ}
    (hga : ∀ᶠ a in l, MemLp (ga a) (ENNReal.ofReal m) volume)
    (hg : MemLp g (ENNReal.ofReal m) volume)
    (hconv : Tendsto (fun a : ι ↦ eLpNorm (ga a - g) (ENNReal.ofReal m) volume) l (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ a in l, ∀ x : E, R ≤ ‖x‖ →
      |fracResolventConv s (η a) (ga a) x| < ε := by
  have hN_pos : (0 : ℝ) < Module.finrank ℝ E := by linarith
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hN_pos)
  set Knorm : ℝ := (eLpNorm (fracResolventKernel s η₀ : E → ℝ) (ENNReal.ofReal m.conjExponent)
    volume).toReal
  have hK_nn : 0 ≤ Knorm := ENNReal.toReal_nonneg
  intro ε hε
  set δ : ℝ := ε / (2 * (Knorm + 1))
  have hδ_pos : 0 < δ := by positivity
  have hg_abs : MemLp (fun y : E ↦ |g y|) (ENNReal.ofReal m) volume := hg.norm
  have hcob : ∀ᶠ x : E in Bornology.cobounded E,
      |fracResolventConv s η₀ (fun y ↦ |g y|) x| < ε / 2 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp
      (tendsto_conv_fracResolventKernel_cobounded_zero hs₀ hs₁ hN hη₀ hm hg_abs))
        (ε / 2) (half_pos hε)
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff] at hcob
  obtain ⟨R₀, -, hR₀⟩ := hcob
  refine ⟨max R₀ 0 + 1, by positivity, ?_⟩
  filter_upwards [hη, hga, hconv.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))]
    with a hη_a hga_a hdist_a x hx
  have hηa_pos : 0 < η a := hη₀.trans_le hη_a
  have hint_a := integrable_fracResolventKernel_sub_mul hs₀ hs₁ hN hηa_pos hm hga_a.norm x
  have hint_0 := integrable_fracResolventKernel_sub_mul hs₀ hs₁ hN hη₀ hm hga_a.norm x
  have hmono_eta : |fracResolventConv s (η a) (ga a) x| ≤
      fracResolventConv s η₀ (fun y ↦ |ga a y|) x := by
    rw [← Real.norm_eq_abs, fracResolventConv_apply, fracResolventConv_apply]
    calc ‖∫ y : E, fracResolventKernel s (η a) (x - y) * ga a y‖
        ≤ ∫ y : E, ‖fracResolventKernel s (η a) (x - y) * ga a y‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ y : E, fracResolventKernel s (η a) (x - y) * ‖ga a y‖ :=
          integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [norm_mul,
            Real.norm_of_nonneg (fracResolventKernel_nonneg s (η a) (x - y))])
      _ ≤ ∫ y : E, fracResolventKernel s η₀ (x - y) * ‖ga a y‖ :=
          integral_mono hint_a hint_0 fun y ↦
            mul_le_mul_of_nonneg_right (fracResolventKernel_anti_right s hη₀ hη_a (x - y))
              (norm_nonneg _)
      _ = ∫ y : E, fracResolventKernel s η₀ (x - y) * |ga a y| := by simp_rw [Real.norm_eq_abs]
  have hdiff_le : eLpNorm ((fun y ↦ |ga a y|) - fun y ↦ |g y|) (ENNReal.ofReal m) volume ≤
      ENNReal.ofReal δ :=
    (eLpNorm_mono_ae (hga_a.norm.sub hg_abs).aestronglyMeasurable (.of_forall fun y ↦ by
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      exact abs_abs_sub_abs_le_abs_sub (ga a y) (g y))).trans hdist_a.le
  have herr : |fracResolventConv s η₀ (fun y ↦ |ga a y|) x -
      fracResolventConv s η₀ (fun y ↦ |g y|) x| ≤ ε / 2 :=
    (abs_fracResolventConv_sub_le_of_eLpNorm_le hs₀ hs₁ hN hη₀ hm hδ_pos.le hga_a.norm hg_abs
      hdiff_le x).trans_eq (by simp only [δ, Knorm]; field_simp)
  have hx_out : x ∈ (closedBall (0 : E) R₀)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; linarith [le_max_left R₀ 0]
  have hxg : |fracResolventConv s η₀ (fun y ↦ |g y|) x| < ε / 2 := hR₀ hx_out
  have htri := abs_sub_le (fracResolventConv s η₀ (fun y ↦ |ga a y|) x)
    (fracResolventConv s η₀ (fun y ↦ |g y|) x) 0
  rw [sub_zero, sub_zero] at htri
  linarith [le_abs_self (fracResolventConv s η₀ (fun y ↦ |ga a y|) x)]

end ConvolutionDecay

end TauCeti.RealFracSobolev
