module

public import PaperLib.Analysis.Sobolev.DegenerateClamped

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Singular Bending-Moment Integration by Parts and Rellich Multiplier Identities

This module establishes the bounded `H^1(0, 1)` multiplier lift `u ↦ x u'` on
`MeasureTheory.DegenerateH2`, vanishing of weakly differentiable bending moments `σ u''` at the
strongly degenerate boundary `x = 0`, unified first-order bending-moment integration by parts on
`MeasureTheory.DegenerateH2Clamped`, and the degenerate Rellich multiplier identity on `(0, 1)`
under standard Lean axioms (F. Alabau-Boussouira, P. Cannarsa, and G. Leugering,
*SIAM J. Control Optim.* 55 (2017), 2052--2087; P. Cannarsa, P. Martinez, and
J. Vancostenoble, *Mem. Amer. Math. Soc.* 239 (2016), no. 1133).

## Main declarations

* `MeasureTheory.IsDegenerateWeight.div_sqrt_le`
* `MeasureTheory.DegenerateH2.mulIdDerivW1pL`,
  `MeasureTheory.DegenerateH2.value_mulIdDerivW1pL_ae`,
  `MeasureTheory.DegenerateH2.value_mulIdDerivW1pL_ae_derivRep`,
  `MeasureTheory.DegenerateH2.gradient_mulIdDerivW1pL_ae`,
  `MeasureTheory.DegenerateH2.intervalRepresentativeL_mulIdDerivW1pL_zero`,
  `MeasureTheory.DegenerateH2.intervalRepresentativeL_mulIdDerivW1pL_one`
* `MeasureTheory.DegenerateH2.bendingMoment_zero_of_isStronglyDegenerate`,
  `MeasureTheory.DegenerateH2.integral_bendingMoment_gradient_mul_derivL_of_isWeaklyDegenerate`,
  `MeasureTheory.DegenerateH2.integral_bendingMoment_gradient_mul_derivL_of_isStronglyDegenerate`,
  `MeasureTheory.DegenerateH2Clamped.integral_bendingMoment_gradient_mul_derivL`
* `MeasureTheory.DegenerateH2.tendsto_mul_bendingMoment_sq_div_zero`,
  `MeasureTheory.DegenerateH2.integral_mul_id_bendingMoment_grad_mul_weightedSecondDeriv_div_sqrt`,
  `MeasureTheory.DegenerateH2Clamped.integral_bendingMoment_gradient_mul_gradient_mulIdDeriv`

## References

* Ben Bakary Junior Siriki, Adama Coulibaly, *Boundary Stabilization of a Degenerate
  Euler-Bernoulli Beam under Axial Force and Time Delay*, arXiv:2512.18179 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval NNReal Topology

namespace MeasureTheory

/-- Local `1 ≤ 2` exponent fact for `Lp` and `W1p` operations. -/
local instance instFactOneLeTwoDegRellich : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Local finite-measure instance for Lebesgue measure restricted to `(0, 1)`. -/
local instance instIsFiniteMeasureIoo01DegRellich :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩

/-- Because `K_σ < 2`, every degenerate weight satisfies `x / √(σ x) ≤ 1 / √(σ 1)` on `(0, 1]`. -/
theorem IsDegenerateWeight.div_sqrt_le {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    x / Real.sqrt (σ x) ≤ 1 / Real.sqrt (σ 1) := by
  have hσ1 : 0 < σ 1 := hσ.apply_one_pos
  have hσx : 0 < σ x := hσ.pos_of_mem_Ioc hx
  have hrpow : x ^ (2 : ℝ) ≤ x ^ degeneracyConst σ :=
    Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 hσ.degeneracyConst_lt_two.le
  have hsq : σ 1 * x ^ 2 ≤ σ x := by
    calc
      σ 1 * x ^ 2 = σ 1 * x ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ ≤ σ 1 * x ^ degeneracyConst σ := mul_le_mul_of_nonneg_left hrpow hσ1.le
      _ ≤ σ x := hσ.mul_rpow_le ⟨hx.1.le, hx.2⟩
  have hsqrt : Real.sqrt (σ 1) * x ≤ Real.sqrt (σ x) := by
    calc
      Real.sqrt (σ 1) * x = Real.sqrt (σ 1) * Real.sqrt (x ^ 2) := by rw [Real.sqrt_sq hx.1.le]
      _ = Real.sqrt (σ 1 * x ^ 2) := (Real.sqrt_mul hσ1.le (x ^ 2)).symm
      _ ≤ Real.sqrt (σ x) := Real.sqrt_le_sqrt hsq
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hσx) (Real.sqrt_pos.mpr hσ1), one_mul, mul_comm]
  exact hsqrt

private lemma abs_setIntegral_Ioo_le_sqrt_mul_norm_rellich
    (g : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |∫ s in Set.Ioo (0 : ℝ) t, g s| ≤ Real.sqrt t * ‖g‖ := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp
  have hsub : Set.Ioo (0 : ℝ) t ⊆ Set.Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl ht1
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) t)) := ⟨by simp⟩
  let fLp := ((Lp.memLp g).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp g
  let gLp : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) t)) :=
    Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) t)) (1 : ℝ)
  have hinner : ⟪fLp, gLp⟫_ℝ = ∫ s in Set.Ioo (0 : ℝ) t, g s := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((Lp.memLp g).mono_measure
      (Measure.restrict_mono hsub le_rfl)).coeFn_toLp,
      Lp.coeFn_const 2 (volume.restrict (Set.Ioo (0 : ℝ) t)) (1 : ℝ)] with s hs1 hs2
    simp only [fLp, gLp, RCLike.inner_apply, conj_trivial, hs1, hs2,
      Function.const_apply, one_mul]
  have hcs := abs_real_inner_le_norm fLp gLp
  rw [hinner] at hcs
  have hf_le : ‖fLp‖ ≤ ‖g‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))
  have hg_eq : ‖gLp‖ = Real.sqrt t := by
    have hsq := (Lp.integral_norm_sq_eq_norm_sq gLp).symm
    have hc : ∫ s in Set.Ioo (0 : ℝ) t, ‖gLp s‖ ^ 2 = ∫ _ in Set.Ioo (0 : ℝ) t, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Set.Ioo (0 : ℝ) t)) (1 : ℝ)] with s hs
      rw [show gLp s = _ from hs]; simp
    rw [hc, setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal ht_pos.le] at hsq
    rw [← Real.sqrt_sq (norm_nonneg gLp), hsq]
  rw [hg_eq, mul_comm] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hf_le (Real.sqrt_nonneg _))

private lemma continuousOn_id_div_sqrt {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ) :
    ContinuousOn (fun x ↦ x / Real.sqrt (σ x)) (Set.Ioo (0 : ℝ) 1) :=
  continuousOn_id.div
    (Real.continuous_sqrt.comp_continuousOn (hσ.continuousOn_Icc.mono Ioo_subset_Icc_self))
    fun _ hx ↦ (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx))).ne'

private lemma abs_id_div_sqrt_le {σ : ℝ → ℝ} (hσ : IsDegenerateWeight σ)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |x / Real.sqrt (σ x)| ≤ 1 / Real.sqrt (σ 1) := by
  rw [abs_of_nonneg (div_nonneg hx.1.le (Real.sqrt_nonneg _))]
  exact hσ.div_sqrt_le (Ioo_subset_Ioc_self hx)

private lemma integrableOn_lp_mul_testFun
    (g : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (ψ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ)) :
    IntegrableOn (fun x ↦ g x * (ψ : ℝ → ℝ) x) (Set.Ioo (0 : ℝ) 1) volume := by
  refine (L2.integrable_inner (𝕜 := ℝ) g (TauCeti.testFunctionLp (mu := volume) 2 ψ)).congr ?_
  filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ] with x hx
  simp [RCLike.inner_apply, hx, mul_comm]

private lemma tendsto_intervalIntegral_right_zero {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    Tendsto (fun ε ↦ ∫ x in ε..1, g x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in Set.Ioo (0 : ℝ) 1, g x)) := by
  have hint : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hg
  have hac := hint.absolutelyContinuousOnInterval_intervalIntegral'
    (c := (1 : ℝ)) (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)
  have hcont : ContinuousOn (fun ε ↦ ∫ x in ε..1, g x) (Set.Icc (0 : ℝ) 1) :=
    ((uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hac.continuousOn).neg).congr
      fun x _ ↦ by simp [integral_symm 1 x]
  have h0 : ∫ x in (0 : ℝ)..1, g x = ∫ x in Set.Ioo (0 : ℝ) 1, g x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [← h0]
  refine (hcont 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left ?_
  rw [nhdsWithin_le_iff]
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
  exact Ioc_subset_Icc_self hx

private lemma not_integrableOn_inv_Ioo {δ : ℝ} (hδ : 0 < δ) :
    ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo 0 δ) volume := by
  intro hint
  set B := ∫ x in Set.Ioo 0 δ, ‖x⁻¹‖
  let ε := min (δ / 2) (Real.exp (Real.log δ - (B + 1)))
  have hε0 : 0 < ε := lt_min (half_pos hδ) (Real.exp_pos _)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hsub : Set.Ioo ε δ ⊆ Set.Ioo 0 δ := Ioo_subset_Ioo hε0.le le_rfl
  have hcont_inv : ContinuousOn (fun x : ℝ ↦ x⁻¹) (Set.uIcc ε δ) := by
    rw [uIcc_of_le hεδ.le]
    exact continuousOn_inv₀.mono fun x hx ↦ (hε0.trans_le hx.1).ne'
  have hftc : ∫ x in ε..δ, x⁻¹ = Real.log δ - Real.log ε :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ Real.hasDerivAt_log (hε0.trans_le (uIcc_of_le hεδ.le ▸ hx).1).ne')
      hcont_inv.intervalIntegrable
  have hle1 : Real.log δ - Real.log ε ≤ ∫ x in Set.Ioo ε δ, ‖x⁻¹‖ := by
    rw [← hftc, intervalIntegral.integral_of_le hεδ.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on (hint.mono_set hsub) ((hint.mono_set hsub).norm) measurableSet_Ioo
      fun x hx ↦ by rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hε0.trans hx.1))]
  have hle2 : ∫ x in Set.Ioo ε δ, ‖x⁻¹‖ ≤ B :=
    setIntegral_mono_set hint.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hlog_ε : Real.log ε ≤ Real.log δ - (B + 1) :=
    (Real.log_le_log hε0 (min_le_right _ _)).trans_eq (Real.log_exp _)
  linarith

private lemma le_zero_of_tendsto_nhdsGT_of_integrable_div {H g : ℝ → ℝ} {L : ℝ}
    (hL : Tendsto H (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume)
    (hle : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), H x / x ≤ g x) :
    L ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), L / 2 < H x := hL.eventually (Ioi_mem_nhds (half_lt_self hpos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  let δ := min (r / 2) 1
  have hδ0 : 0 < δ := lt_min (half_pos hr) zero_lt_one
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ Set.Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl (min_le_right _ _)
  have hint_inv_mul : IntegrableOn (fun x : ℝ ↦ (L / 2) * x⁻¹) (Set.Ioo 0 δ) volume := by
    refine (hg.mono_set hsub).mono'
      ((continuousOn_const.mul (continuousOn_inv₀.mono fun x (hx : x ∈ Set.Ioo 0 δ) ↦ hx.1.ne'))
        |>.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hle,
      ae_restrict_mem measurableSet_Ioo] with x hx_le hxIoo
    have hxlt : x < r / 2 := hxIoo.2.trans_le (min_le_left (r / 2) 1)
    have hHx : L / 2 < H x := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hxIoo.1]
      exact lt_trans hxlt (half_lt_self hr)) hxIoo.1
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (half_pos hpos) (inv_pos.mpr hxIoo.1)),
      ← div_eq_mul_inv]
    exact ((div_le_div_iff_of_pos_right hxIoo.1).mpr hHx.le).trans hx_le
  have hint_inv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo 0 δ) volume :=
    (hint_inv_mul.const_mul ((L / 2)⁻¹)).congr (Filter.Eventually.of_forall fun x ↦ by
      field_simp [(half_pos hpos).ne'])
  exact not_integrableOn_inv_Ioo hδ0 hint_inv

namespace DegenerateH2

section MultiplierAndMoment

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

private lemma memLp_mul_of_continuousOn_bound {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Ioo (0 : ℝ) 1)) {B : ℝ}
    (hB : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |w x| ≤ B)
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    MemLp (fun x ↦ w x * f x) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine (Lp.memLp f).of_le_mul (c := max B 0)
    ((hw.aestronglyMeasurable measurableSet_Ioo).mul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_left B 0)) (abs_nonneg _)

private def mulBoundedLpL (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Ioo (0 : ℝ) 1))
    (B : ℝ) (hB : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |w x| ≤ B) :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun f := (memLp_mul_of_continuousOn_bound hw hB f).toLp _
      map_add' f g := by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
    B fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(memLp_mul_of_continuousOn_bound hw hB f).coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
      rw [LinearMap.coe_mk, AddHom.coe_mk, hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB x hxIoo) (abs_nonneg _)

private def mulIdLpL :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  mulBoundedLpL (fun x ↦ x) continuousOn_id 1 fun x hx ↦ by
    rw [abs_of_pos hx.1]; exact hx.2.le

private def mulDivSqrtLpL (hσ : IsDegenerateWeight σ) :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  mulBoundedLpL (fun x ↦ x / Real.sqrt (σ x)) (continuousOn_id_div_sqrt hσ)
    (1 / Real.sqrt (σ 1)) fun _ hx ↦ abs_id_div_sqrt_le hσ hx

private lemma hasWeakFDerivOn_mulIdDeriv (u : DegenerateH2 hσ) :
    TauCeti.HasWeakFDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (mulIdLpL (derivL u))
      (fun x ↦ innerSL ℝ ((derivL u + mulDivSqrtLpL hσ (weightedSecondDerivL u)) x)) := by
  have hw_raw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun x ↦ x * derivL u x)
      (fun x ↦ derivL u x + (x / Real.sqrt (σ x)) * weightedSecondDerivL u x) 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hi0 : IntegrableOn (fun x ↦ derivL u x) (Set.Ioo (0 : ℝ) 1) volume :=
      (Lp.memLp (derivL u)).integrable (by norm_num)
    have hi1 : IntegrableOn (fun x ↦ x * derivL u x) (Set.Ioo (0 : ℝ) 1) volume :=
      (memLp_mul_of_continuousOn_bound (w := fun x ↦ x) continuousOn_id
        (fun x hx ↦ by rw [abs_of_pos hx.1]; exact hx.2.le) (derivL u)).integrable (by norm_num)
    have hi2_b : IntegrableOn (fun x ↦ (x / Real.sqrt (σ x)) * weightedSecondDerivL u x)
        (Set.Ioo (0 : ℝ) 1) volume :=
      (memLp_mul_of_continuousOn_bound (continuousOn_id_div_sqrt hσ)
        (fun _ hx ↦ abs_id_div_sqrt_le hσ hx) (weightedSecondDerivL u)).integrable (by norm_num)
    refine ⟨inferInstance, hi1.locallyIntegrableOn, (hi0.add hi2_b).locallyIntegrableOn, fun φ ↦ ?_⟩
    let ψ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) :=
      ⟨fun x ↦ x * (φ : ℝ → ℝ) x, contDiff_id.mul φ.contDiff, φ.hasCompactSupport.mul_left,
        tsupport_mul_subset_right.trans φ.tsupport_subset⟩
    have hdψ : ∀ x : ℝ, deriv (ψ : ℝ → ℝ) x = (φ : ℝ → ℝ) x + x * deriv (φ : ℝ → ℝ) x :=
      fun x ↦ by
        have h : deriv (fun y ↦ y * (φ : ℝ → ℝ) y) x =
            1 * (φ : ℝ → ℝ) x + x * deriv (φ : ℝ → ℝ) x :=
          ((hasDerivAt_id x).mul
            (((φ.contDiff.of_le (by simp)).differentiable one_ne_zero) x).hasDerivAt).deriv
        simpa [ψ] using h
    let dφ : 𝓓(⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩, ℝ) := TestFunction.lineDerivCLM ℝ (1 : ℝ) φ
    have hdφ : ∀ x : ℝ, (dφ : ℝ → ℝ) x = deriv (φ : ℝ → ℝ) x := fun x ↦ by
      simpa using (TestFunction.lineDerivCLM_apply_of_le (n := ⊤) (k := ⊤) (v := (1 : ℝ))
        (f := φ) (x := x) le_top)
    have hint_φ1 := integrableOn_lp_mul_testFun (derivL u) φ
    have hint_φ2 : IntegrableOn (fun x ↦ (x * derivL u x) * deriv (φ : ℝ → ℝ) x)
        (Set.Ioo (0 : ℝ) 1) volume := by
      refine (integrableOn_lp_mul_testFun (mulIdLpL (derivL u)) dφ).congr ?_
      filter_upwards [(memLp_mul_of_continuousOn_bound (w := fun x ↦ x) continuousOn_id
        (fun x hx ↦ by rw [abs_of_pos hx.1]; exact hx.2.le) (derivL u)).coeFn_toLp] with x hx
      rw [show mulIdLpL (derivL u) x = _ from hx, hdφ x]
    have hint_φ3 : IntegrableOn
        (fun x ↦ ((x / Real.sqrt (σ x)) * weightedSecondDerivL u x) * (φ : ℝ → ℝ) x)
        (Set.Ioo (0 : ℝ) 1) volume := by
      refine (integrableOn_lp_mul_testFun (mulDivSqrtLpL hσ (weightedSecondDerivL u)) φ).congr ?_
      filter_upwards [(memLp_mul_of_continuousOn_bound (continuousOn_id_div_sqrt hσ)
        (fun _ hx ↦ abs_id_div_sqrt_le hσ hx) (weightedSecondDerivL u)).coeFn_toLp] with x hx
      rw [show mulDivSqrtLpL hσ (weightedSecondDerivL u) x = _ from hx]
    have hL_split : ∫ x in Set.Ioo (0 : ℝ) 1, derivL u x * deriv (ψ : ℝ → ℝ) x =
        (∫ x in Set.Ioo (0 : ℝ) 1, derivL u x * (φ : ℝ → ℝ) x) +
          ∫ x in Set.Ioo (0 : ℝ) 1, (x * derivL u x) * deriv (φ : ℝ → ℝ) x := by
      rw [← integral_add hint_φ1 hint_φ2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hdψ x]; ring)
    have hR_eq : ∫ x in Set.Ioo (0 : ℝ) 1,
        (weightedSecondDerivL u x / Real.sqrt (σ x)) * (ψ : ℝ → ℝ) x =
        ∫ x in Set.Ioo (0 : ℝ) 1,
          ((x / Real.sqrt (σ x)) * weightedSecondDerivL u x) * (φ : ℝ → ℝ) x :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        change (weightedSecondDerivL u x / Real.sqrt (σ x)) * (x * (φ : ℝ → ℝ) x) = _; ring)
    have hL : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • (x * derivL u x) =
        ∫ x in Set.Ioo (0 : ℝ) 1, (x * derivL u x) * deriv (φ : ℝ → ℝ) x := by
      rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp [smul_eq_mul, mul_comm])
    have hR : ∫ x, (φ : ℝ → ℝ) x •
        (derivL u x + (x / Real.sqrt (σ x)) * weightedSecondDerivL u x) =
        (∫ x in Set.Ioo (0 : ℝ) 1, derivL u x * (φ : ℝ → ℝ) x) +
          ∫ x in Set.Ioo (0 : ℝ) 1,
            ((x / Real.sqrt (σ x)) * weightedSecondDerivL u x) * (φ : ℝ → ℝ) x := by
      rw [← TauCeti.setIntegral_smul_eq_integral_smul, ← integral_add hint_φ1 hint_φ3]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp only [smul_eq_mul]; ring)
    linarith [integral_derivL_mul_deriv_eq u ψ, hL_split, hR_eq, hL, hR]
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hw_v : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun x ↦ x * derivL u x)
      (fun x ↦ innerSL ℝ (derivL u x + (x / Real.sqrt (σ x)) * weightedSecondDerivL u x) v) v := by
    have h : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (fun x ↦ x * derivL u x)
        (fun x ↦ innerSL ℝ
          (derivL u x + (x / Real.sqrt (σ x)) * weightedSecondDerivL u x) v)
        (v • (1 : ℝ)) :=
      (hw_raw.smul_direction v).congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, coe_innerSL_apply, RCLike.inner_apply,
          conj_trivial])
    rwa [smul_eq_mul, mul_one] at h
  have hae1 : (fun x ↦ x * derivL u x) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      mulIdLpL (derivL u) :=
    (memLp_mul_of_continuousOn_bound (w := fun x ↦ x) continuousOn_id
      (fun x hx ↦ by rw [abs_of_pos hx.1]; exact hx.2.le) (derivL u)).coeFn_toLp.symm
  have hae2 : (fun x ↦ innerSL ℝ
        (derivL u x + (x / Real.sqrt (σ x)) * weightedSecondDerivL u x) v)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ innerSL ℝ ((derivL u + mulDivSqrtLpL hσ (weightedSecondDerivL u)) x) v := by
    filter_upwards [Lp.coeFn_add (derivL u) (mulDivSqrtLpL hσ (weightedSecondDerivL u)),
      (memLp_mul_of_continuousOn_bound (continuousOn_id_div_sqrt hσ)
        (fun _ hx ↦ abs_id_div_sqrt_le hσ hx) (weightedSecondDerivL u)).coeFn_toLp]
      with x hx_add hx_mul
    rw [hx_add, Pi.add_apply, show mulDivSqrtLpL hσ (weightedSecondDerivL u) x = _ from hx_mul]
  exact (hw_v.congr_ae hae1).congr_ae_deriv hae2

private def mulIdDerivW1pAux (u : DegenerateH2 hσ) :
    TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  TauCeti.W1p.mk (mulIdLpL (derivL u))
    (derivL u + mulDivSqrtLpL hσ (weightedSecondDerivL u)) (hasWeakFDerivOn_mulIdDeriv u)

/-- Continuous linear multiplier lift `u ↦ x u'` from `DegenerateH2 hσ` into `H^1(0, 1)`. -/
def mulIdDerivW1pL :
    DegenerateH2 hσ →L[ℝ] TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  let C : ℝ := ‖mulIdLpL‖ + 1 + ‖mulDivSqrtLpL hσ‖
  LinearMap.mkContinuous
    { toFun := mulIdDerivW1pAux (hσ := hσ)
      map_add' u v := by
        apply TauCeti.W1p.ext_value
        simp only [map_add, mulIdDerivW1pAux, TauCeti.W1p.value_mk]
      map_smul' c u := by
        apply TauCeti.W1p.ext_value
        simp only [RingHom.id_apply, map_smul, mulIdDerivW1pAux, TauCeti.W1p.value_mk] }
    C fun u ↦ by
      have h1 : ‖mulIdLpL (derivL u)‖ ≤ ‖mulIdLpL‖ * ‖u‖ :=
        (mulIdLpL.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_derivL_le u) (norm_nonneg _))
      have h2 : ‖derivL u + mulDivSqrtLpL hσ (weightedSecondDerivL u)‖ ≤
          (1 + ‖mulDivSqrtLpL hσ‖) * ‖u‖ := by
        calc
          ‖derivL u + mulDivSqrtLpL hσ (weightedSecondDerivL u)‖ ≤
              ‖derivL u‖ + ‖mulDivSqrtLpL hσ (weightedSecondDerivL u)‖ := norm_add_le _ _
          _ ≤ 1 * ‖u‖ + ‖mulDivSqrtLpL hσ‖ * ‖u‖ := add_le_add (by simpa using norm_derivL_le u)
              (((mulDivSqrtLpL hσ).le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (norm_weightedSecondDerivL_le u) (norm_nonneg _)))
          _ = (1 + ‖mulDivSqrtLpL hσ‖) * ‖u‖ := by ring
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [LinearMap.coe_mk, AddHom.coe_mk,
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mulIdDerivW1pAux,
        TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsq2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have hcross : 0 ≤ 2 * ‖mulIdLpL‖ * (1 + ‖mulDivSqrtLpL hσ‖) * ‖u‖ ^ 2 := by positivity
      dsimp only [C]; nlinarith

/-- Almost everywhere on `(0, 1)`, `W1p.value (mulIdDerivW1pL u)` equals `x ↦ x * derivL u x`. -/
theorem value_mulIdDerivW1pL_ae (u : DegenerateH2 hσ) :
    (TauCeti.W1p.value (mulIdDerivW1pL u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ x * derivL u x := by
  have hval : TauCeti.W1p.value (mulIdDerivW1pL u) = mulIdLpL (derivL u) :=
    TauCeti.W1p.value_mk _ _ _
  rw [hval]
  exact (memLp_mul_of_continuousOn_bound (w := fun x ↦ x) continuousOn_id
    (fun x hx ↦ by rw [abs_of_pos hx.1]; exact hx.2.le) (derivL u)).coeFn_toLp

/-- Almost everywhere on `(0, 1)`, `W1p.value (mulIdDerivW1pL u)` equals `x ↦ x * derivRep u x`. -/
theorem value_mulIdDerivW1pL_ae_derivRep (u : DegenerateH2 hσ) :
    (TauCeti.W1p.value (mulIdDerivW1pL u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ x * derivRep u x := by
  filter_upwards [value_mulIdDerivW1pL_ae u, derivL_ae_eq_derivRep u] with x hx1 hx2
  rw [hx1, hx2]

/-- Almost everywhere on `(0, 1)`, `W1p.gradient (mulIdDerivW1pL u)` equals
`x ↦ derivL u x + (x / √(σ x)) * weightedSecondDerivL u x`. -/
theorem gradient_mulIdDerivW1pL_ae (u : DegenerateH2 hσ) :
    (TauCeti.W1p.gradient (mulIdDerivW1pL u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ derivL u x + (x / Real.sqrt (σ x)) * weightedSecondDerivL u x := by
  have hgrad : TauCeti.W1p.gradient (mulIdDerivW1pL u) =
      derivL u + mulDivSqrtLpL hσ (weightedSecondDerivL u) := TauCeti.W1p.gradient_mk _ _ _
  rw [hgrad]
  filter_upwards [Lp.coeFn_add (derivL u) (mulDivSqrtLpL hσ (weightedSecondDerivL u)),
    (memLp_mul_of_continuousOn_bound (continuousOn_id_div_sqrt hσ)
      (fun _ hx ↦ abs_id_div_sqrt_le hσ hx) (weightedSecondDerivL u)).coeFn_toLp] with x hx1 hx2
  rw [hx1, Pi.add_apply, show mulDivSqrtLpL hσ (weightedSecondDerivL u) x = _ from hx2]

private lemma intervalRepresentativeL_mulIdDerivW1pL_eq (u : DegenerateH2 hσ) :
    ∃ w : C(Set.Icc (0 : ℝ) 1, ℝ),
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) (mulIdDerivW1pL u) = w ∧
      ∀ t : Set.Icc (0 : ℝ) 1, w t = t.val * derivRep u (max t.val 0) := by
  let f : ℝ → ℝ := fun x ↦ x * derivRep u (max x 0)
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · have hle0 : Tendsto (fun y : ℝ ↦ y * derivRep u 0) (𝓝[≤] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun y : ℝ ↦ y * derivRep u 0) := continuous_id.mul continuous_const
        simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≤] (0 : ℝ) ≤ 𝓝 0)
      have hle : Tendsto f (𝓝[≤] (0 : ℝ)) (𝓝 0) := by
        refine hle0.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : y ≤ 0)
        simp [f, max_eq_right hy]
      have hgt : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hsqrt0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using Real.continuous_sqrt.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
        have hprod : Tendsto (fun y : ℝ ↦ Real.sqrt y * (Real.sqrt y * derivRep u y))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [mul_zero] using hsqrt0.mul (tendsto_sqrt_mul_derivRep_zero u)
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
        simp [f, max_eq_left hy.le, ← mul_assoc, Real.mul_self_sqrt hy.le]
      have hf0 : f 0 = 0 := by simp [f]
      have hsup : Tendsto f (𝓝[≤] (0 : ℝ) ⊔ 𝓝[>] 0) (𝓝 0) := tendsto_sup.mpr ⟨hle, hgt⟩
      rw [nhdsLE_sup_nhdsGT (0 : ℝ)] at hsup
      change Tendsto f (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 (f 0))
      rw [hf0]
      exact hsup.mono_left nhdsWithin_le_nhds
    · have hc_Ioc : ContinuousOn (fun y ↦ y * derivRep u y) (Set.Ioc (0 : ℝ) 1) :=
        continuousOn_id.mul (continuousOn_derivRep_Ioc u)
      have hc_at : ContinuousWithinAt (fun y ↦ y * derivRep u y) (Set.Icc (0 : ℝ) 1) x := by
        refine (hc_Ioc x ⟨hx0, hx.2⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hx0), self_mem_nhdsWithin] with y hy1 hy2
        exact ⟨hy1, hy2.2⟩
      refine hc_at.congr (fun y hy ↦ ?_) (by simp [f, max_eq_left hx0.le])
      simp [f, max_eq_left hy.1]
  let w : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun t ↦ f t.val, hcont.comp_continuous continuous_subtypeVal fun t ↦ t.property⟩
  refine ⟨w, ?_, fun _ ↦ rfl⟩
  rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
  filter_upwards [value_mulIdDerivW1pL_ae_derivRep u, ae_restrict_mem measurableSet_Ioo]
    with x hx hxIoo
  rw [hx]
  simp [w, f, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxIoo), max_eq_left hxIoo.1.le]

/-- The continuous representative of `mulIdDerivW1pL u` vanishes at `x = 0`. -/
@[grind =]
theorem intervalRepresentativeL_mulIdDerivW1pL_zero (u : DegenerateH2 hσ) :
    TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) (mulIdDerivW1pL u)
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
  obtain ⟨w, hw, hval⟩ := intervalRepresentativeL_mulIdDerivW1pL_eq u
  rw [hw, hval]; simp

/-- The continuous representative of `mulIdDerivW1pL u` evaluates to `derivOneL u` at `x = 1`. -/
@[grind =]
theorem intervalRepresentativeL_mulIdDerivW1pL_one (u : DegenerateH2 hσ) :
    TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) (mulIdDerivW1pL u)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ = derivOneL u := by
  obtain ⟨w, hw, hval⟩ := intervalRepresentativeL_mulIdDerivW1pL_eq u
  rw [hw, hval]; simp

private lemma ae_eq_sqrt_mul_weightedSecondDerivL (u : DegenerateH2 hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u) :
    (fun x ↦ TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
      (projIcc (0 : ℝ) 1 zero_le_one x)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ Real.sqrt (σ x) * weightedSecondDerivL u x :=
  (TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M).symm.trans
    (hM ▸ weightedCurvatureL_ae_eq u)

/-- Under strong degeneracy, any bending moment `M ∈ H^1(0, 1)` representing `σ u''` has
vanishing left-endpoint trace `M(0) = 0`. -/
theorem bendingMoment_zero_of_isStronglyDegenerate (hsd : IsStronglyDegenerate σ)
    (u : DegenerateH2 hσ) (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u) :
    TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
      ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
  let mRep := TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
  obtain ⟨C, hC0, hC⟩ := hsd.exists_le_mul
  have hcont : Continuous (fun x : ℝ ↦ (mRep (projIcc (0 : ℝ) 1 zero_le_one x)) ^ 2 / C) :=
    ((mRep.continuous.comp continuous_projIcc).pow 2).div_const C
  have hlim : Tendsto (fun x : ℝ ↦ (mRep (projIcc (0 : ℝ) 1 zero_le_one x)) ^ 2 / C)
      (𝓝[>] 0) (𝓝 ((mRep ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2 / C)) := by
    have h0 : (mRep ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2 / C =
        (mRep (projIcc (0 : ℝ) 1 zero_le_one 0)) ^ 2 / C := by simp
    rw [h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hle : (mRep ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2 / C ≤ 0 :=
    le_zero_of_tendsto_nhdsGT_of_integrable_div hlim
      (Lp.memLp (weightedSecondDerivL u)).integrable_sq (by
        filter_upwards [ae_eq_sqrt_mul_weightedSecondDerivL u M hM,
          ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
        have hσx : 0 < σ x := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo)
        rw [hx, div_div, mul_pow, Real.sq_sqrt hσx.le]
        exact (div_le_iff₀ (mul_pos hC0 hxIoo.1)).mpr (by
          calc σ x * (weightedSecondDerivL u x) ^ 2 ≤
              (C * x) * (weightedSecondDerivL u x) ^ 2 :=
                mul_le_mul_of_nonneg_right (hC x (Ioo_subset_Icc_self hxIoo)) (sq_nonneg _)
            _ = (weightedSecondDerivL u x) ^ 2 * (C * x) := mul_comm _ _))
  have hsq_le : (mRep ⟨0, left_mem_Icc.2 zero_le_one⟩) ^ 2 ≤ 0 := by
    have := mul_le_mul_of_nonneg_right hle hC0.le
    rwa [div_mul_cancel₀ _ hC0.ne', zero_mul] at this
  exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))

private lemma integral_bendingMoment_gradient_mul_derivRep_Icc (u v : DegenerateH2 hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ x in ε..1, TauCeti.W1p.gradient M x * derivL v x =
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩ * derivOneL v -
        TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M ⟨ε, ⟨hε0.le, hε1⟩⟩ *
          derivRep v ε -
        ∫ x in ε..1, weightedSecondDerivL u x * weightedSecondDerivL v x := by
  let fM : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
    (projIcc (0 : ℝ) 1 zero_le_one x)
  have hsub_uIcc : uIcc ε 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hε1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl
  have hac_M : AbsolutelyContinuousOnInterval fM ε 1 :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL
      (zero_lt_one : (0 : ℝ) < 1) M).mono hsub_uIcc
  have hder_M : ∀ᵐ x, x ∈ uIoc ε 1 → HasDerivAt fM (TauCeti.W1p.gradient M x) x := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL
      (zero_lt_one : (0 : ℝ) < 1) M] with x hx hxmem
    refine hx ?_
    rw [uIoc_of_le zero_le_one]; rw [uIoc_of_le hε1] at hxmem
    exact ⟨hε0.trans hxmem.1, hxmem.2⟩
  have hder_v : ∀ᵐ x, x ∈ uIoc ε 1 →
      HasDerivAt (derivRep v) (weightedSecondDerivL v x / Real.sqrt (σ x)) x := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (ae_hasDerivAt_derivRep v),
      volume.ae_ne (1 : ℝ)] with x hx hne1 hxmem
    rw [uIoc_of_le hε1] at hxmem
    exact hx ⟨hε0.trans hxmem.1, lt_of_le_of_ne hxmem.2 hne1⟩
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hac_M (absolutelyContinuousOnInterval_derivRep v hε0 hε1) hder_M hder_v
  have hcongr1 : ∫ x in ε..1, TauCeti.W1p.gradient M x * derivRep v x =
      ∫ x in ε..1, TauCeti.W1p.gradient M x * derivL v x := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hε1]
    rcases eq_or_lt_of_le hε1 with rfl | _
    · simp
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (derivL_ae_eq_derivRep v),
        volume.ae_ne (1 : ℝ)] with x hx hne1 hxIoc
      rw [hx ⟨hε0.trans hxIoc.1, lt_of_le_of_ne hxIoc.2 hne1⟩]
  have hcongr2 : ∫ x in ε..1, fM x * (weightedSecondDerivL v x / Real.sqrt (σ x)) =
      ∫ x in ε..1, weightedSecondDerivL u x * weightedSecondDerivL v x := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hε1]
    rcases eq_or_lt_of_le hε1 with rfl | _
    · simp
    · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
        (ae_eq_sqrt_mul_weightedSecondDerivL u M hM), volume.ae_ne (1 : ℝ)] with x hx hne1 hxIoc
      have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0.trans hxIoc.1, lt_of_le_of_ne hxIoc.2 hne1⟩
      have hpos : Real.sqrt (σ x) ≠ 0 :=
        (Real.sqrt_pos.mpr (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo))).ne'
      dsimp only [fM]
      rw [hx hxIoo]; field_simp [hpos]
  rw [hcongr2, hcongr1] at hibp
  have hf1 : fM 1 = TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
      ⟨1, right_mem_Icc.2 zero_le_one⟩ := by simp [fM]
  have hfε : fM ε = TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
      ⟨ε, ⟨hε0.le, hε1⟩⟩ := by simp [fM, projIcc_of_mem zero_le_one ⟨hε0.le, hε1⟩]
  rw [hf1, hfε, derivRep_one] at hibp
  linarith

private lemma integral_bendingMoment_gradient_mul_derivL_of_tendsto (u v : DegenerateH2 hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u) {L₀ : ℝ}
    (hbd : Tendsto (fun ε : ℝ ↦ TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
      (projIcc (0 : ℝ) 1 zero_le_one ε) * derivRep v ε) (𝓝[>] 0) (𝓝 L₀)) :
    ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M x * derivL v x =
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩ * derivOneL v - L₀ -
        ∫ x in Set.Ioo (0 : ℝ) 1, weightedSecondDerivL u x * weightedSecondDerivL v x := by
  have hi_L : IntegrableOn (fun x ↦ TauCeti.W1p.gradient M x * derivL v x)
      (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (TauCeti.W1p.gradient M)).integrable_mul (Lp.memLp (derivL v))
  have hi_R : IntegrableOn (fun x ↦ weightedSecondDerivL u x * weightedSecondDerivL v x)
      (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (weightedSecondDerivL u)).integrable_mul (Lp.memLp (weightedSecondDerivL v))
  refine tendsto_nhds_unique (tendsto_intervalIntegral_right_zero hi_L)
    (((tendsto_const_nhds.sub hbd).sub (tendsto_intervalIntegral_right_zero hi_R)).congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  rcases hε with ⟨hε0, hε1⟩
  simpa [projIcc_of_mem zero_le_one ⟨hε0.le, hε1⟩] using
    (integral_bendingMoment_gradient_mul_derivRep_Icc u v M hM hε0 hε1).symm

/-- First-order bending-moment integration by parts under weak degeneracy. -/
theorem integral_bendingMoment_gradient_mul_derivL_of_isWeaklyDegenerate
    (hwd : IsWeaklyDegenerate σ) (u v : DegenerateH2 hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u) :
    ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M x * derivL v x =
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩ * derivOneL v -
        TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨0, left_mem_Icc.2 zero_le_one⟩ * derivZeroWL hwd v -
        ∫ x in Set.Ioo (0 : ℝ) 1, weightedSecondDerivL u x * weightedSecondDerivL v x := by
  let mRep := TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
  have h1 : Tendsto (fun ε : ℝ ↦ mRep (projIcc (0 : ℝ) 1 zero_le_one ε))
      (𝓝[>] 0) (𝓝 (mRep ⟨0, left_mem_Icc.2 zero_le_one⟩)) := by
    have h0 : mRep ⟨0, left_mem_Icc.2 zero_le_one⟩ = mRep (projIcc (0 : ℝ) 1 zero_le_one 0) := by
      simp
    rw [h0]
    exact (mRep.continuous.comp continuous_projIcc).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (derivRep v) (𝓝[>] 0) (𝓝 (derivZeroWL hwd v)) := by
    rw [derivZeroWL_apply]
    refine (continuousOn_derivRep_Icc_of_isWeaklyDegenerate hwd v 0
      (left_mem_Icc.2 zero_le_one)).tendsto.mono_left ?_
    rw [nhdsWithin_le_iff]
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
    exact Ioc_subset_Icc_self hx
  exact integral_bendingMoment_gradient_mul_derivL_of_tendsto u v M hM (h1.mul h2)

/-- First-order bending-moment integration by parts under strong degeneracy (requiring no
boundary condition on `v` at `x = 0`). -/
theorem integral_bendingMoment_gradient_mul_derivL_of_isStronglyDegenerate
    (hsd : IsStronglyDegenerate σ) (u v : DegenerateH2 hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u) :
    ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M x * derivL v x =
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩ * derivOneL v -
        ∫ x in Set.Ioo (0 : ℝ) 1, weightedSecondDerivL u x * weightedSecondDerivL v x := by
  let mRep := TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
  have hm0 : mRep ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 :=
    bendingMoment_zero_of_isStronglyDegenerate hsd u M hM
  have hbd : Tendsto (fun ε : ℝ ↦ mRep (projIcc (0 : ℝ) 1 zero_le_one ε) * derivRep v ε)
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [mul_zero] using
          ((tendsto_sqrt_mul_derivRep_zero v).norm.const_mul ‖TauCeti.W1p.gradient M‖))
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    rcases hε with ⟨hε0, hε1⟩
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
      (zero_lt_one : (0 : ℝ) < 1) M ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨ε, ⟨hε0.le, hε1⟩⟩
    rw [hm0, sub_zero, intervalIntegral.integral_of_le hε0.le, integral_Ioc_eq_integral_Ioo]
      at hftc
    have hm_le : |mRep ⟨ε, ⟨hε0.le, hε1⟩⟩| ≤ Real.sqrt ε * ‖TauCeti.W1p.gradient M‖ := by
      rw [← hftc]
      exact abs_setIntegral_Ioo_le_sqrt_mul_norm_rellich (TauCeti.W1p.gradient M) hε0.le hε1
    have hm_le' : |mRep (projIcc (0 : ℝ) 1 zero_le_one ε)| ≤
        Real.sqrt ε * ‖TauCeti.W1p.gradient M‖ := by
      simpa [projIcc_of_mem (zero_le_one : (0 : ℝ) ≤ 1)
        (show ε ∈ Set.Icc (0 : ℝ) 1 from ⟨hε0.le, hε1⟩)] using hm_le
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |mRep (projIcc (0 : ℝ) 1 zero_le_one ε)| * |derivRep v ε| ≤
          (Real.sqrt ε * ‖TauCeti.W1p.gradient M‖) * |derivRep v ε| :=
        mul_le_mul_of_nonneg_right hm_le' (abs_nonneg _)
      _ = ‖TauCeti.W1p.gradient M‖ * (|Real.sqrt ε| * |derivRep v ε|) := by
        rw [abs_of_nonneg (Real.sqrt_nonneg ε)]; ring
  simpa using integral_bendingMoment_gradient_mul_derivL_of_tendsto u v M hM hbd

private lemma rellich_ibp_Icc (u : DegenerateH2 hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε * (TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
        (projIcc (0 : ℝ) 1 zero_le_one ε)) ^ 2 / σ ε =
      (TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 / σ 1 -
        (∫ x in ε..1, 2 * (x * TauCeti.W1p.gradient M x *
          (weightedSecondDerivL u x / Real.sqrt (σ x)))) -
        ∫ x in ε..1, (1 - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2 := by
  rcases eq_or_lt_of_le hε1 with rfl | hεlt
  · simp
  let fM : ℝ → ℝ := fun x ↦ TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
    (projIcc (0 : ℝ) 1 zero_le_one x)
  have hsub_Ioc : Set.Icc ε 1 ⊆ Set.Ioc 0 1 := fun x hx ↦ ⟨hε0.trans_le hx.1, hx.2⟩
  have hc1_σ : ContDiffOn ℝ 1 σ (Set.Icc ε 1) := hσ.contDiffOn_Ioc.mono hsub_Ioc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc1_σ.continuousOn_derivWithin (uniqueDiffOn_Icc hεlt) le_rfl)
  let L_nn : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hac_σ : AbsolutelyContinuousOnInterval σ ε 1 := by
    have hlip : LipschitzOnWith L_nn σ (Set.uIcc ε 1) := by
      rw [uIcc_of_le hεlt.le]
      exact (convex_Icc ε 1).lipschitzOnWith_of_nnNorm_derivWithin_le
        (hc1_σ.differentiableOn one_ne_zero) fun y hy ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact (hC y hy).trans (le_max_left C 0)
    exact hlip.absolutelyContinuousOnInterval
  have hac_div : AbsolutelyContinuousOnInterval (fun x ↦ x / σ x) ε 1 :=
    (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).div hac_σ
      fun x hx ↦ (hσ.pos_of_mem_Ioc (hsub_Ioc (uIcc_of_le hεlt.le ▸ hx))).ne'
  have hac_M : AbsolutelyContinuousOnInterval fM ε 1 :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL
      (zero_lt_one : (0 : ℝ) < 1) M).mono (by
        rw [uIcc_of_le hεlt.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hε0.le le_rfl)
  have hac_sq : AbsolutelyContinuousOnInterval (fun x ↦ (fM x) ^ 2) ε 1 :=
    hac_M.comp_of_contDiffAt (φ := fun y : ℝ ↦ y ^ 2) fun _ _ ↦ (contDiff_id.pow 2).contDiffAt
  have hder_div : ∀ᵐ x, x ∈ uIoc ε 1 →
      HasDerivAt (fun y ↦ y / σ y) ((1 - x * deriv σ x / σ x) / σ x) x := by
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hne1 hxmem
    rw [uIoc_of_le hεlt.le] at hxmem
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0.trans hxmem.1, lt_of_le_of_ne hxmem.2 hne1⟩
    have hσx : σ x ≠ 0 := (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo)).ne'
    have hdσ : HasDerivAt σ (deriv σ x) x :=
      (((hσ.contDiffOn_Ioc x (Ioo_subset_Ioc_self hxIoo)).contDiffAt
        (Ioc_mem_nhds hxIoo.1 hxIoo.2)).differentiableAt one_ne_zero).hasDerivAt
    refine ((hasDerivAt_id x).div hdσ hσx).congr_deriv ?_
    change (1 * σ x - x * deriv σ x) / σ x ^ 2 = (1 - x * deriv σ x / σ x) / σ x
    field_simp [hσx]
  have hder_sq : ∀ᵐ x, x ∈ uIoc ε 1 →
      HasDerivAt (fun y ↦ (fM y) ^ 2) (2 * fM x * TauCeti.W1p.gradient M x) x := by
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL
      (zero_lt_one : (0 : ℝ) < 1) M] with x hx hxmem
    have hx01 : x ∈ uIoc 0 1 := by
      rw [uIoc_of_le zero_le_one]; rw [uIoc_of_le hεlt.le] at hxmem
      exact ⟨hε0.trans hxmem.1, hxmem.2⟩
    refine ((hx hx01).pow 2).congr_deriv ?_
    change ↑2 * fM x ^ (2 - 1) * TauCeti.W1p.gradient M x = 2 * fM x * TauCeti.W1p.gradient M x
    ring
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    hac_div hac_sq hder_div hder_sq
  have hcongr1 : ∫ x in ε..1, (x / σ x) * (2 * fM x * TauCeti.W1p.gradient M x) =
      ∫ x in ε..1, 2 * (x * TauCeti.W1p.gradient M x *
        (weightedSecondDerivL u x / Real.sqrt (σ x))) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hε1]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_eq_sqrt_mul_weightedSecondDerivL u M hM), volume.ae_ne (1 : ℝ)] with x hx hne1 hxIoc
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0.trans hxIoc.1, lt_of_le_of_ne hxIoc.2 hne1⟩
    have hσpos : 0 < σ x := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo)
    have hsqrt_ne : Real.sqrt (σ x) ≠ 0 := (Real.sqrt_pos.mpr hσpos).ne'
    dsimp only [fM]
    rw [hx hxIoo]
    calc
      (x / σ x) * (2 * (Real.sqrt (σ x) * weightedSecondDerivL u x) *
          TauCeti.W1p.gradient M x) =
        (x / (Real.sqrt (σ x) * Real.sqrt (σ x))) *
          (2 * (Real.sqrt (σ x) * weightedSecondDerivL u x) * TauCeti.W1p.gradient M x) := by
            rw [Real.mul_self_sqrt hσpos.le]
      _ = 2 * (x * TauCeti.W1p.gradient M x *
          (weightedSecondDerivL u x / Real.sqrt (σ x))) := by field_simp [hsqrt_ne]
  have hcongr2 : ∫ x in ε..1, ((1 - x * deriv σ x / σ x) / σ x) * (fM x) ^ 2 =
      ∫ x in ε..1, (1 - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hε1]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
      (ae_eq_sqrt_mul_weightedSecondDerivL u M hM), volume.ae_ne (1 : ℝ)] with x hx hne1 hxIoc
    have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε0.trans hxIoc.1, lt_of_le_of_ne hxIoc.2 hne1⟩
    have hσpos : 0 < σ x := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo)
    dsimp only [fM]
    rw [hx hxIoo, mul_pow, Real.sq_sqrt hσpos.le]
    field_simp [hσpos.ne']
  rw [hcongr2, hcongr1] at hibp
  have hf1 : fM 1 = TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
      ⟨1, right_mem_Icc.2 zero_le_one⟩ := by simp [fM]
  have h1 : (1 : ℝ) / σ 1 * fM 1 ^ 2 =
      (TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
        ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 / σ 1 := by rw [hf1]; ring
  have h2 : ε / σ ε * fM ε ^ 2 =
      ε * (TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
        (projIcc (0 : ℝ) 1 zero_le_one ε)) ^ 2 / σ ε := by
    change ε / σ ε * fM ε ^ 2 = ε * fM ε ^ 2 / σ ε; ring
  rw [h1, h2] at hibp
  linarith [hibp]

private lemma integrableOn_rellich_grad_term (u : DegenerateH2 hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    IntegrableOn (fun x ↦ x * TauCeti.W1p.gradient M x *
      (weightedSecondDerivL u x / Real.sqrt (σ x))) (Set.Ioo (0 : ℝ) 1) volume := by
  have hmem := memLp_mul_of_continuousOn_bound (continuousOn_id_div_sqrt hσ)
    (fun _ hx ↦ abs_id_div_sqrt_le hσ hx) (weightedSecondDerivL u)
  refine ((Lp.memLp (TauCeti.W1p.gradient M)).integrable_mul hmem).congr ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    change TauCeti.W1p.gradient M x * ((x / Real.sqrt (σ x)) * weightedSecondDerivL u x) = _; ring

private lemma integrableOn_sub_ratio_mul_weightedSecondDeriv_sq (u : DegenerateH2 hσ) (c : ℝ) :
    IntegrableOn (fun x ↦ (c - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := by
  have hd_cont : ContinuousOn (deriv σ) (Set.Ioo (0 : ℝ) 1) :=
    ((hσ.contDiffOn_Ioc.mono Ioo_subset_Ioc_self).continuousOn_derivWithin
      isOpen_Ioo.uniqueDiffOn le_rfl).congr fun x hx ↦ (derivWithin_of_isOpen isOpen_Ioo hx).symm
  have hcont : ContinuousOn (fun x ↦ c - x * deriv σ x / σ x) (Set.Ioo (0 : ℝ) 1) :=
    continuousOn_const.sub ((continuousOn_id.mul hd_cont).div
      (hσ.continuousOn_Icc.mono Ioo_subset_Icc_self) fun x hx ↦
        (hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)).ne')
  have hxi_sq : IntegrableOn (fun x ↦ (weightedSecondDerivL u x) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := (Lp.memLp (weightedSecondDerivL u)).integrable_sq
  refine (hxi_sq.const_mul (|c| + degeneracyConst σ)).mono'
    ((hcont.aestronglyMeasurable measurableSet_Ioo).mul hxi_sq.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hσx : 0 < σ x := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hx)
  have hrat : |x * deriv σ x / σ x| ≤ degeneracyConst σ := by
    rw [abs_div, abs_mul, abs_of_pos hx.1, abs_of_pos hσx, div_le_iff₀ hσx]
    exact hσ.mul_abs_deriv_le hx
  have htri : |c - x * deriv σ x / σ x| ≤ |c| + degeneracyConst σ :=
    (abs_sub _ _).trans (add_le_add_right hrat |c|)
  rw [Real.norm_eq_abs, abs_mul, abs_sq]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right htri (sq_nonneg _)

private lemma tendsto_mul_bendingMoment_sq_div_rellich (u : DegenerateH2 hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u) :
    Tendsto (fun ε ↦ ε * (TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
        (projIcc (0 : ℝ) 1 zero_le_one ε)) ^ 2 / σ ε) (𝓝[>] 0)
      (𝓝 ((TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 / σ 1 -
        (∫ x in Set.Ioo (0 : ℝ) 1, 2 * (x * TauCeti.W1p.gradient M x *
          (weightedSecondDerivL u x / Real.sqrt (σ x)))) -
        ∫ x in Set.Ioo (0 : ℝ) 1, (1 - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2)) := by
  have hi1 : IntegrableOn (fun x ↦ 2 * (x * TauCeti.W1p.gradient M x *
      (weightedSecondDerivL u x / Real.sqrt (σ x)))) (Set.Ioo (0 : ℝ) 1) volume :=
    (integrableOn_rellich_grad_term u M).const_mul (2 : ℝ)
  have hi2 := integrableOn_sub_ratio_mul_weightedSecondDeriv_sq u 1
  refine (((tendsto_const_nhds).sub (tendsto_intervalIntegral_right_zero hi1)).sub
    (tendsto_intervalIntegral_right_zero hi2)).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  rcases hε with ⟨hε0, hε1⟩
  simpa only [Pi.sub_apply] using (rellich_ibp_Icc u M hM hε0 hε1).symm

/-- Singular boundary vanishing `lim_{ε → 0⁺} ε * M(ε)^2 / σ(ε) = 0` for any bending moment
`M ∈ H^1(0, 1)` representing `σ u''`. -/
theorem tendsto_mul_bendingMoment_sq_div_zero (u : DegenerateH2 hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u) :
    Tendsto (fun ε ↦ ε * (TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
      (projIcc (0 : ℝ) 1 zero_le_one ε)) ^ 2 / σ ε) (𝓝[>] 0) (𝓝 0) := by
  let mRep := TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
  set L := (mRep ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 / σ 1 -
    (∫ x in Set.Ioo (0 : ℝ) 1, 2 * (x * TauCeti.W1p.gradient M x *
      (weightedSecondDerivL u x / Real.sqrt (σ x)))) -
    ∫ x in Set.Ioo (0 : ℝ) 1, (1 - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2
  have htend : Tendsto (fun ε ↦ ε * (mRep (projIcc (0 : ℝ) 1 zero_le_one ε)) ^ 2 / σ ε)
      (𝓝[>] 0) (𝓝 L) := tendsto_mul_bendingMoment_sq_div_rellich u M hM
  have hL_le : L ≤ 0 :=
    le_zero_of_tendsto_nhdsGT_of_integrable_div htend
      (Lp.memLp (weightedSecondDerivL u)).integrable_sq (by
        filter_upwards [ae_eq_sqrt_mul_weightedSecondDerivL u M hM,
          ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
        have hσx : 0 < σ x := hσ.pos_of_mem_Ioc (Ioo_subset_Ioc_self hxIoo)
        rw [hx, mul_pow, Real.sq_sqrt hσx.le]
        exact le_of_eq (by field_simp [hxIoo.1.ne', hσx.ne']))
  have hL_ge : 0 ≤ L := ge_of_tendsto htend <| by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
    exact div_nonneg (mul_nonneg hε.1.le (sq_nonneg _)) (hσ.pos_of_mem_Ioc hε).le
  rwa [le_antisymm hL_le hL_ge] at htend

/-- Degenerate Rellich multiplier identity for a bending moment `M ∈ H^1(0, 1)` representing
`σ u''`. -/
theorem integral_mul_id_bendingMoment_grad_mul_weightedSecondDeriv_div_sqrt
    (u : DegenerateH2 hσ) (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = weightedCurvatureL u) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x * TauCeti.W1p.gradient M x *
        (weightedSecondDerivL u x / Real.sqrt (σ x)) =
      (TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 / (2 * σ 1) -
        (1 / 2) * ∫ x in Set.Ioo (0 : ℝ) 1,
          (1 - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2 := by
  let mRep := TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
  have heq := tendsto_nhds_unique (tendsto_mul_bendingMoment_sq_div_rellich u M hM)
    (tendsto_mul_bendingMoment_sq_div_zero u M hM)
  have hmul : ∫ x in Set.Ioo (0 : ℝ) 1, 2 * (x * TauCeti.W1p.gradient M x *
      (weightedSecondDerivL u x / Real.sqrt (σ x))) =
      2 * ∫ x in Set.Ioo (0 : ℝ) 1, x * TauCeti.W1p.gradient M x *
        (weightedSecondDerivL u x / Real.sqrt (σ x)) :=
    MeasureTheory.integral_const_mul _ _
  rw [hmul] at heq
  have hdiv : (mRep ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 / (2 * σ 1) =
      (1 / 2) * ((mRep ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 / σ 1) := by ring
  linarith

end MultiplierAndMoment

end DegenerateH2

namespace DegenerateH2Clamped

variable {σ : ℝ → ℝ} {hσ : IsDegenerateWeight σ}

/-- Unified first-order bending-moment integration by parts against any clamped test state
`v : DegenerateH2Clamped hσ`, valid across both weak and strong degeneracy. -/
theorem integral_bendingMoment_gradient_mul_derivL (u : DegenerateH2 hσ)
    (v : DegenerateH2Clamped hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = DegenerateH2.weightedCurvatureL u) :
    ∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M x * derivL v x =
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩ * derivOneL v -
        ∫ x in Set.Ioo (0 : ℝ) 1,
          DegenerateH2.weightedSecondDerivL u x * weightedSecondDerivL v x := by
  rcases (isDegenerateWeight_iff σ).mp hσ with hwd | hsd
  · have h := DegenerateH2.integral_bendingMoment_gradient_mul_derivL_of_isWeaklyDegenerate
      hwd u (toDegenerateH2L v) M hM
    rw [derivZero_eq_zero_of_isWeaklyDegenerate hwd v, mul_zero, sub_zero] at h
    simpa only [← derivL_eq, ← derivOneL_eq, ← weightedSecondDerivL_eq] using h
  · have h := DegenerateH2.integral_bendingMoment_gradient_mul_derivL_of_isStronglyDegenerate
      hsd u (toDegenerateH2L v) M hM
    simpa only [← derivL_eq, ← derivOneL_eq, ← weightedSecondDerivL_eq] using h

/-- Combined Rellich gradient-multiplier identity for a clamped state `u : DegenerateH2Clamped hσ`
and bending moment `M ∈ H^1(0, 1)` representing `σ u''`. -/
theorem integral_bendingMoment_gradient_mul_gradient_mulIdDeriv (u : DegenerateH2Clamped hσ)
    (M : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    (hM : TauCeti.W1p.value M = DegenerateH2.weightedCurvatureL (toDegenerateH2L u)) :
    ∫ x in Set.Ioo (0 : ℝ) 1,
        TauCeti.W1p.gradient M x *
          TauCeti.W1p.gradient (DegenerateH2.mulIdDerivW1pL (toDegenerateH2L u)) x =
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩ * derivOneL u +
        (TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) M
          ⟨1, right_mem_Icc.2 zero_le_one⟩) ^ 2 / (2 * σ 1) -
        (1 / 2) * ∫ x in Set.Ioo (0 : ℝ) 1,
          (3 - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2 := by
  have hi_1 : IntegrableOn (fun x ↦ TauCeti.W1p.gradient M x * derivL u x)
      (Set.Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp (TauCeti.W1p.gradient M)).integrable_mul (Lp.memLp (derivL u))
  have hi_2 : IntegrableOn (fun x ↦ x * TauCeti.W1p.gradient M x *
      (weightedSecondDerivL u x / Real.sqrt (σ x))) (Set.Ioo (0 : ℝ) 1) volume := by
    rw [weightedSecondDerivL_eq]
    exact DegenerateH2.integrableOn_rellich_grad_term (toDegenerateH2L u) M
  have hsplit : ∫ x in Set.Ioo (0 : ℝ) 1,
      TauCeti.W1p.gradient M x *
        TauCeti.W1p.gradient (DegenerateH2.mulIdDerivW1pL (toDegenerateH2L u)) x =
      (∫ x in Set.Ioo (0 : ℝ) 1, TauCeti.W1p.gradient M x * derivL u x) +
        ∫ x in Set.Ioo (0 : ℝ) 1, x * TauCeti.W1p.gradient M x *
          (weightedSecondDerivL u x / Real.sqrt (σ x)) := by
    rw [← integral_add hi_1 hi_2]
    refine integral_congr_ae ?_
    filter_upwards [DegenerateH2.gradient_mulIdDerivW1pL_ae (toDegenerateH2L u)] with x hx
    rw [hx, ← derivL_eq, ← weightedSecondDerivL_eq]; ring
  have hibp1 := integral_bendingMoment_gradient_mul_derivL (toDegenerateH2L u) u M hM
  have hibp2 := DegenerateH2.integral_mul_id_bendingMoment_grad_mul_weightedSecondDeriv_div_sqrt
    (toDegenerateH2L u) M hM
  have hxi_sq : IntegrableOn (fun x ↦ (weightedSecondDerivL u x) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := (Lp.memLp (weightedSecondDerivL u)).integrable_sq
  have hi_r1 : IntegrableOn (fun x ↦ (1 - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2)
      (Set.Ioo (0 : ℝ) 1) volume := by
    rw [weightedSecondDerivL_eq]
    exact DegenerateH2.integrableOn_sub_ratio_mul_weightedSecondDeriv_sq (toDegenerateH2L u) 1
  have hcomb : (∫ x in Set.Ioo (0 : ℝ) 1, (weightedSecondDerivL u x) ^ 2) +
      (1 / 2) * ∫ x in Set.Ioo (0 : ℝ) 1,
        (1 - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2 =
      (1 / 2) * ∫ x in Set.Ioo (0 : ℝ) 1,
        (3 - x * deriv σ x / σ x) * (weightedSecondDerivL u x) ^ 2 := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
      ← integral_add hxi_sq (hi_r1.const_mul (1 / 2))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hsq_eq : ∫ x in Set.Ioo (0 : ℝ) 1,
      DegenerateH2.weightedSecondDerivL (toDegenerateH2L u) x * weightedSecondDerivL u x =
      ∫ x in Set.Ioo (0 : ℝ) 1, (weightedSecondDerivL u x) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [← weightedSecondDerivL_eq, sq])
  rw [hsq_eq] at hibp1
  rw [← weightedSecondDerivL_eq] at hibp2
  linarith [hsplit, hibp1, hibp2, hcomb]

end DegenerateH2Clamped

end MeasureTheory
