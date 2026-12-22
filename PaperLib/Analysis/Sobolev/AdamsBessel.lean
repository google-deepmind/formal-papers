module

public import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
public import PaperLib.MeasureTheory.Function.MaximalRearrangement
public import PaperLib.Probability.ParabolicSPDE.BesselCalculus
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
public import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
public import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
public import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint

import PaperLib.Analysis.NonlinearParabolicRegularity.HeatResolventKernel
import PaperLib.Analysis.Sobolev.Rellich
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Four-Dimensional Shifted Bessel Kernel Bounds and Adams' Exponential Lemma

This module establishes sharp pointwise and rearrangement upper bounds for the four-dimensional
shifted Bessel potential kernel `G_2^{(λ)}` of order `2` on `EuclideanSpace ℝ (Fin 4)`, the
shifted Bessel potential representation on `TauCeti.LaplacianH2Space`, and Adams' one-dimensional
exponential integrability estimate for convolution with the logarithmic kernel
`K(r) = if 0 ≤ r then 1 else B * exp (r / 2)`.

## Main declarations

* `ProbabilityTheory.shiftedBesselKernel_two_le_inv_four_pi_sq_norm_sq`,
  `ProbabilityTheory.shiftedBesselKernel_two_four_pos`: pointwise upper bound
  `G_2^{(λ)}(x) ≤ (4 π² ‖x‖²)⁻¹` and strict positivity for `λ > 0` and `x ≠ 0` in
  `EuclideanSpace ℝ (Fin 4)`.
* `ProbabilityTheory.decreasingRearrangement_shiftedBesselKernel_two_le`,
  `ProbabilityTheory.maximalRearrangement_shiftedBesselKernel_two_le`: sharp decreasing and
  maximal rearrangement bounds `(4 √2 π)⁻¹ s^{-1/2}` and `(2 √2 π)⁻¹ t^{-1/2}` on
  `EuclideanSpace ℝ (Fin 4)`.
* `ProbabilityTheory.toL2CLM_eq_convolutionLp_shiftedBesselKernel_negLaplacianAddConstCLM`:
  shifted Bessel potential representation `u = G_2^{(λ)} ⋆ (-Δ u + λ u)` on
  `TauCeti.LaplacianH2Space E`.
* `Real.adamsExpKernel`, `Real.adamsExpKernel_def`, `Real.adamsExpKernel_of_nonneg`,
  `Real.adamsExpKernel_of_neg`, `Real.adamsExpKernel_nonneg`, `Real.measurable_adamsExpKernel`:
  Adams' one-dimensional exponential kernel and its basic API.
* `Real.lintegral_exp_adams_kernel_le`, `Real.lintegral_exp_adams_kernel_zero`,
  `Real.lintegral_exp_adams_kernel_indicator_Ioo_pos`: uniform exponential integrability bound
  for `L²(0, ∞)` densities together with zero and strictly positive witnesses.

## References

* Yunyan Yang, *Adams type inequalities and related elliptic partial differential equations in
  dimension four*, arXiv:1105.1528 (2011) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal FourierTransform NNReal Real

namespace ProbabilityTheory

section FourDimBessel

private lemma hasDerivAt_neg_exp_neg_div {c t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u : ℝ ↦ -Real.exp (-(c / u)))
      (-c * t ^ (-2 : ℝ) * Real.exp (-(c / t))) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(c / u)) (-(c * -(t ^ 2)⁻¹)) t := by
    have heq : (fun u : ℝ ↦ -(c / u)) = fun u : ℝ ↦ -(c * u⁻¹) := by ext u; simp [div_eq_mul_inv]
    rw [heq]; exact ((hasDerivAt_inv ht).const_mul c).neg
  have hpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
    calc t ^ (-2 : ℝ) = t ^ (-((2 : ℕ) : ℝ)) := by norm_num
      _ = (t ^ (2 : ℕ))⁻¹ := Real.rpow_neg_natCast t 2
      _ = (t ^ 2)⁻¹ := by norm_cast
  convert h1.exp.neg using 1; rw [hpow]; ring

private lemma tendsto_neg_exp_neg_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u : ℝ ↦ -Real.exp (-(c / u))) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun u : ℝ ↦ -(c * u⁻¹)) (𝓝[>] 0) atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hc)
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(c / u))) (𝓝[>] 0) (𝓝 0) := by
    convert Real.tendsto_exp_atBot.comp hmul using 1; ext u; simp [div_eq_mul_inv]
  simpa using hexp.neg

private lemma tendsto_neg_exp_neg_div_atTop (c : ℝ) :
    Tendsto (fun u : ℝ ↦ -Real.exp (-(c / u))) atTop (𝓝 (-1)) := by
  have hdiv : Tendsto (fun u : ℝ ↦ -(c / u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id (a := c)).neg
  convert ((Real.continuous_exp.tendsto 0).comp hdiv).neg using 1
  · rfl
  · congr 1; norm_num

private lemma integrableOn_and_integral_Ioi_rpow_neg_two_mul_exp_neg_div {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ) * Real.exp (-(c / t))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(c / t)) = c⁻¹ := by
  let g : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else -Real.exp (-(c / u))
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    have hlim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
      refine (tendsto_neg_exp_neg_div_nhdsGT_zero hc).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact (ite_eq_right_iff.2 fun h ↦ (hu.not_ge h).elim).symm
    have h0 : g 0 = 0 := ite_eq_left_iff.2 fun h ↦ (h le_rfl).elim
    rw [ContinuousWithinAt, ← insert_Ioi, nhdsWithin_insert, tendsto_sup]
    exact ⟨tendsto_pure_nhds g 0, by rwa [h0]⟩
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g (-c * t ^ (-2 : ℝ) * Real.exp (-(c / t))) t := by
    intro t (ht : 0 < t)
    refine (hasDerivAt_neg_exp_neg_div ht.ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
    exact ite_eq_right_iff.2 fun h ↦ (hu.not_ge h).elim
  have hg_nonpos : ∀ t ∈ Ioi (0 : ℝ), -c * t ^ (-2 : ℝ) * Real.exp (-(c / t)) ≤ 0 := by
    intro t (ht : 0 < t)
    have : 0 ≤ c * t ^ (-2 : ℝ) * Real.exp (-(c / t)) := by positivity
    linarith
  have hg_top : Tendsto g atTop (𝓝 (-1)) := by
    refine (tendsto_neg_exp_neg_div_atTop c).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
    exact (ite_eq_right_iff.2 fun h ↦ (hu.not_ge h).elim).symm
  have hint_neg : IntegrableOn (fun t : ℝ ↦ -c * t ^ (-2 : ℝ) * Real.exp (-(c / t))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonpos hg_cont hg_deriv hg_nonpos hg_top
  have hval_neg := integral_Ioi_of_hasDerivAt_of_nonpos hg_cont hg_deriv hg_nonpos hg_top
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ) * Real.exp (-(c / t))) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ (-c)⁻¹ * (-c * t ^ (-2 : ℝ) * Real.exp (-(c / t))))
        (Ioi 0) := hint_neg.const_mul (-c)⁻¹
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hc.ne'), one_mul]
  refine ⟨hint, ?_⟩
  have hmul : -c * ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(c / t)) = -1 := by
    rw [← integral_const_mul]
    simpa [g, mul_assoc] using hval_neg
  calc
    ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(c / t))
        = (-c)⁻¹ * (-c * ∫ t in Ioi (0 : ℝ), t ^ (-2 : ℝ) * Real.exp (-(c / t))) := by
          rw [inv_mul_cancel_left₀ (neg_ne_zero.mpr hc.ne')]
    _ = (-c)⁻¹ * (-1) := by rw [hmul]
    _ = c⁻¹ := by ring

/-- Pointwise upper bound for the 4-dimensional shifted Bessel potential kernel of order `2`:
`G_2^{(λ)}(x) ≤ (4 π² ‖x‖²)⁻¹` for `λ > 0` and `x ≠ 0` in `EuclideanSpace ℝ (Fin 4)`. -/
theorem shiftedBesselKernel_two_le_inv_four_pi_sq_norm_sq {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    shiftedBesselKernel lam 2 x ≤ (4 * π ^ 2 * ‖x‖ ^ 2)⁻¹ := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set c : ℝ := ‖x‖ ^ 2 / 4
  have hc : 0 < c := by positivity
  obtain ⟨hdom_int, hdom_val⟩ := integrableOn_and_integral_Ioi_rpow_neg_two_mul_exp_neg_div hc
  have hsub_int := integrableOn_shiftedBesselSubordinate (E := EuclideanSpace ℝ (Fin 4))
    hlam zero_lt_two (Or.inl hx)
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) = 4 := by
    simp [finrank_euclideanSpace]
  rw [shiftedBesselKernel_def]
  have hγ : (Real.Gamma ((2 : ℝ) / 2))⁻¹ = 1 := by norm_num
  rw [hγ, one_mul]
  have hmono :
      ∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x ≤
        ∫ t in Ioi (0 : ℝ), (4 * π) ^ (-2 : ℝ) * (t ^ (-2 : ℝ) * Real.exp (-(c / t))) := by
    refine setIntegral_mono_on hsub_int (hdom_int.const_mul _) measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have hexp_le : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hpow0 : t ^ ((2 : ℝ) / 2 - 1) = 1 := by norm_num
    rw [hpow0, one_mul, heatKernel_apply, hfin,
      Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht0.le]
    have hneg2 : -(4 : ℝ) / 2 = -2 := by norm_num
    have hexp_c : -‖x‖ ^ 2 / (4 * t) = -(c / t) := by simp only [c]; ring
    rw [hneg2, hexp_c]
    calc Real.exp (-(lam * t)) *
          ((4 * π) ^ (-2 : ℝ) * t ^ (-2 : ℝ) * Real.exp (-(c / t)))
        ≤ 1 * ((4 * π) ^ (-2 : ℝ) * t ^ (-2 : ℝ) * Real.exp (-(c / t))) := by gcongr
      _ = (4 * π) ^ (-2 : ℝ) * (t ^ (-2 : ℝ) * Real.exp (-(c / t))) := by ring
  refine hmono.trans_eq ?_
  rw [integral_const_mul, hdom_val]
  have hpow4 : (4 * π) ^ (-2 : ℝ) = ((4 * π) ^ 2)⁻¹ := by
    calc (4 * π) ^ (-2 : ℝ) = (4 * π) ^ (-((2 : ℕ) : ℝ)) := by norm_num
      _ = ((4 * π) ^ (2 : ℕ))⁻¹ := Real.rpow_neg_natCast _ 2
      _ = ((4 * π) ^ 2)⁻¹ := by norm_cast
  rw [hpow4]
  simp only [c]
  field_simp

/-- Strict positivity of the 4-dimensional shifted Bessel kernel of order `2` away from `0`. -/
theorem shiftedBesselKernel_two_four_pos {lam : ℝ} (hlam : 0 < lam)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    0 < shiftedBesselKernel lam 2 x := by
  rw [shiftedBesselKernel_def]
  have hγ : (Real.Gamma ((2 : ℝ) / 2))⁻¹ = 1 := by norm_num
  rw [hγ, one_mul]
  have hsub_int := integrableOn_shiftedBesselSubordinate (E := EuclideanSpace ℝ (Fin 4))
    hlam zero_lt_two (Or.inl hx)
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hsub_int).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hK := (heatKernel_pos ht x).le
    positivity
  · have hsupp : Function.support
        (fun t : ℝ ↦ t ^ ((2 : ℝ) / 2 - 1) * Real.exp (-(lam * t)) * heatKernel t x) ∩
        Ioi 0 = Ioi 0 := by
      ext t
      simp only [mem_inter_iff, Function.mem_support, ne_eq, mem_Ioi, and_iff_right_iff_imp]
      intro ht
      have hK := heatKernel_pos ht x
      positivity
    rw [hsupp]
    simp

/-- Sharp decreasing rearrangement upper bound for the 4-dimensional shifted Bessel kernel
of order `2`: `G_2^{(λ)*}(s) ≤ (4 √2 π s^{1/2})⁻¹` for all `λ > 0` and `s > 0`. -/
theorem decreasingRearrangement_shiftedBesselKernel_two_le {lam s : ℝ} (hlam : 0 < lam)
    (hs : 0 < s) :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))).decreasingRearrangement
        (fun x ↦ ENNReal.ofReal (shiftedBesselKernel lam 2 x)) s ≤
      ENNReal.ofReal ((4 * Real.sqrt 2 * π * s ^ (1 / 2 : ℝ))⁻¹) := by
  rw [Measure.decreasingRearrangement_le_iff]
  set y : ℝ := (4 * Real.sqrt 2 * π * s ^ (1 / 2 : ℝ))⁻¹
  have hy : 0 < y := by positivity
  set r : ℝ := (4 * π ^ 2 * y) ^ (-(1 / 2 : ℝ))
  have hr : 0 < r := by positivity
  have hsub : {x : EuclideanSpace ℝ (Fin 4) |
      ENNReal.ofReal y < ENNReal.ofReal (shiftedBesselKernel lam 2 x)} ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) r := by
    intro x hx
    have hlt : y < shiftedBesselKernel lam 2 x :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hy.le).1 hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      have h0 : shiftedBesselKernel lam 2 (0 : EuclideanSpace ℝ (Fin 4)) = 0 := by
        rw [shiftedBesselKernel_def]
        have hnot : ¬ IntegrableOn (fun t : ℝ ↦
            t ^ ((2 : ℝ) / 2 - 1) * Real.exp (-(lam * t)) *
              heatKernel t (0 : EuclideanSpace ℝ (Fin 4))) (Ioi 0) := by
          intro hint
          have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) = 4 := by
            simp [finrank_euclideanSpace]
          have h1 : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioc (0 : ℝ) 1) := by
            refine ((hint.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)).const_mul
              ((4 * π) ^ (2 : ℝ) * Real.exp lam)).mono'
              ((measurable_id.pow_const (-2 : ℝ)).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ⟨ht0, ht1⟩
            rw [Real.norm_of_nonneg (by positivity), heatKernel_apply, hfin,
              Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht0.le,
              show (2 : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero, one_mul,
              show -(4 : ℝ) / 2 = -2 by norm_num]
            simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              neg_zero, zero_div, Real.exp_zero, mul_one]
            have hexp_ge : Real.exp (-lam) ≤ Real.exp (-(lam * t)) :=
              Real.exp_le_exp.2 (by nlinarith)
            have hcancel : (4 * π) ^ (2 : ℝ) * (4 * π) ^ (-2 : ℝ) = 1 := by
              rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
            have hexp_cancel : Real.exp lam * Real.exp (-lam) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            calc t ^ (-2 : ℝ)
                = ((4 * π) ^ (2 : ℝ) * (4 * π) ^ (-2 : ℝ)) * t ^ (-2 : ℝ) *
                    (Real.exp lam * Real.exp (-lam)) := by rw [hcancel, hexp_cancel]; ring
              _ ≤ ((4 * π) ^ (2 : ℝ) * (4 * π) ^ (-2 : ℝ)) * t ^ (-2 : ℝ) *
                    (Real.exp lam * Real.exp (-(lam * t))) := by gcongr
              _ = (4 * π) ^ (2 : ℝ) * Real.exp lam *
                    (Real.exp (-(lam * t)) * ((4 * π) ^ (-2 : ℝ) * t ^ (-2 : ℝ))) := by ring
          have hnot_rpow : ¬ IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioc (0 : ℝ) 1) := by
            intro hint1
            have hbound : ∀ n : ℕ, (n : ℝ) ≤ ∫ t in Ioc (0 : ℝ) 1, t ^ (-2 : ℝ) := by
              intro n
              set a : ℝ := ((n : ℝ) + 1)⁻¹
              have ha0 : 0 < a := by positivity
              have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              have hderiv : ∀ t ∈ uIcc a 1,
                  HasDerivAt (fun u : ℝ ↦ -u⁻¹) (t ^ (-2 : ℝ)) t := by
                intro t ht
                rw [uIcc_of_le ha1] at ht
                have ht0 : t ≠ 0 := (ha0.trans_le ht.1).ne'
                have hpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
                  calc t ^ (-2 : ℝ) = t ^ (-((2 : ℕ) : ℝ)) := by norm_num
                    _ = (t ^ (2 : ℕ))⁻¹ := Real.rpow_neg_natCast t 2
                    _ = (t ^ 2)⁻¹ := by norm_cast
                rw [hpow]
                convert (hasDerivAt_inv ht0).neg using 1; ring
              have hint_sub : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℝ)) volume a 1 :=
                (intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).2
                  (hint1.mono_set (Ioc_subset_Ioc_left ha0.le))
              have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sub
              rw [intervalIntegral.integral_of_le ha1] at hftc
              have hle : ∫ t in Ioc a 1, t ^ (-2 : ℝ) ≤ ∫ t in Ioc (0 : ℝ) 1, t ^ (-2 : ℝ) :=
                setIntegral_mono_set hint1
                  ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ Real.rpow_nonneg ht.1.le _)
                  (Ioc_subset_Ioc_left ha0.le).eventuallySubset
              have ha_inv : a⁻¹ = (n : ℝ) + 1 := inv_inv _
              linarith
            obtain ⟨N, hN⟩ := exists_nat_gt (∫ t in Ioc (0 : ℝ) 1, t ^ (-2 : ℝ))
            linarith [hbound N]
          exact hnot_rpow h1
        rw [integral_undef hnot, mul_zero]
      linarith
    have hbd := shiftedBesselKernel_two_le_inv_four_pi_sq_norm_sq hlam hx0
    have hinv_lt : 4 * π ^ 2 * ‖x‖ ^ 2 < y⁻¹ :=
      (lt_inv_comm₀ hy (by positivity)).1 (hlt.trans_le hbd)
    have hnorm_sq : ‖x‖ ^ 2 < r ^ 2 := by
      have hr_sq : r ^ 2 = (4 * π ^ 2 * y)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_two]; simp only [r]
        rw [← Real.rpow_mul (by positivity)]; norm_num
      rw [hr_sq]
      have hmul : 4 * π ^ 2 * ‖x‖ ^ 2 * y < 1 := by
        calc 4 * π ^ 2 * ‖x‖ ^ 2 * y < y⁻¹ * y := by gcongr
          _ = 1 := inv_mul_cancel₀ hy.ne'
      calc ‖x‖ ^ 2 = (4 * π ^ 2 * ‖x‖ ^ 2 * y) * (4 * π ^ 2 * y)⁻¹ := by field_simp
        _ < 1 * (4 * π ^ 2 * y)⁻¹ := by gcongr
        _ = (4 * π ^ 2 * y)⁻¹ := one_mul _
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg x]
  refine (measure_mono hsub).trans_eq ?_
  rw [EuclideanSpace.volume_ball (Fin 4) 0 r, Fintype.card_fin,
    show (↑(4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Real.Gamma_nat_eq_factorial, Nat.factorial_two]
  have hpi4 : √π ^ (4 : ℕ) = π ^ 2 := by
    calc √π ^ (4 : ℕ) = (√π ^ 2) ^ 2 := by ring
      _ = π ^ 2 := by rw [Real.sq_sqrt Real.pi_pos.le]
  rw [hpi4, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hr4 : r ^ (4 : ℕ) = ((4 * π ^ 2 * y) ^ 2)⁻¹ := by
    calc r ^ (4 : ℕ) = (4 * π ^ 2 * y) ^ (-(1 / 2 : ℝ) * (4 : ℕ)) := by
          simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ = (4 * π ^ 2 * y) ^ (-((2 : ℕ) : ℝ)) := by norm_num
      _ = ((4 * π ^ 2 * y) ^ 2)⁻¹ := by rw [Real.rpow_neg_natCast]; norm_cast
  have hy2 : y ^ 2 = (32 * π ^ 2 * s)⁻¹ := by
    simp only [y]
    rw [inv_pow]
    congr 1
    have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs2 : (s ^ (1 / 2 : ℝ)) ^ 2 = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
    calc (4 * Real.sqrt 2 * π * s ^ (1 / 2 : ℝ)) ^ 2
        = 16 * (Real.sqrt 2 ^ 2) * π ^ 2 * ((s ^ (1 / 2 : ℝ)) ^ 2) := by ring
      _ = 32 * π ^ 2 * s := by rw [hsqrt2, hs2]; ring
  rw [hr4]
  calc ((4 * π ^ 2 * y) ^ 2)⁻¹ * (π ^ 2 / (2 : ℕ))
      = (32 * π ^ 2 * y ^ 2)⁻¹ := by push_cast; field_simp; ring
    _ = (32 * π ^ 2 * (32 * π ^ 2 * s)⁻¹)⁻¹ := by rw [hy2]
    _ = s := by field_simp

/-- Sharp maximal rearrangement upper bound for the 4-dimensional shifted Bessel kernel
of order `2`: `G_2^{(λ)**}(t) ≤ (2 √2 π t^{1/2})⁻¹` for all `λ > 0` and `t > 0`. -/
theorem maximalRearrangement_shiftedBesselKernel_two_le {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) :
    (volume : Measure (EuclideanSpace ℝ (Fin 4))).maximalRearrangement
        (fun x ↦ ENNReal.ofReal (shiftedBesselKernel lam 2 x)) t ≤
      ENNReal.ofReal ((2 * Real.sqrt 2 * π * t ^ (1 / 2 : ℝ))⁻¹) := by
  rw [(volume : Measure (EuclideanSpace ℝ (Fin 4))).maximalRearrangement_of_pos _ ht]
  set c₀ : ℝ := (4 * Real.sqrt 2 * π)⁻¹
  have hc₀ : 0 < c₀ := by positivity
  have hmono :
      ∫⁻ s in Ioc (0 : ℝ) t,
        (volume : Measure (EuclideanSpace ℝ (Fin 4))).decreasingRearrangement
          (fun x ↦ ENNReal.ofReal (shiftedBesselKernel lam 2 x)) s ≤
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal c₀ * ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) := by
    refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
    have hs0 : 0 < s := hs.1
    refine (decreasingRearrangement_shiftedBesselKernel_two_le hlam hs0).trans_eq ?_
    rw [← ENNReal.ofReal_mul hc₀.le]
    congr 1
    rw [Real.rpow_neg hs0.le]
    simp only [c₀]
    field_simp
  calc (ENNReal.ofReal t)⁻¹ *
        ∫⁻ s in Ioc (0 : ℝ) t,
          (volume : Measure (EuclideanSpace ℝ (Fin 4))).decreasingRearrangement
            (fun x ↦ ENNReal.ofReal (shiftedBesselKernel lam 2 x)) s
      ≤ (ENNReal.ofReal t)⁻¹ *
          ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal c₀ * ENNReal.ofReal (s ^ (-(1 / 2 : ℝ))) :=
        mul_le_mul_right hmono _
    _ = (ENNReal.ofReal t)⁻¹ *
          (ENNReal.ofReal c₀ * ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (s ^ (-(1 / 2 : ℝ)))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    _ = ENNReal.ofReal ((2 * Real.sqrt 2 * π * t ^ (1 / 2 : ℝ))⁻¹) := by
        rw [TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)) ht.le,
          ← ENNReal.ofReal_inv_of_pos ht, ← ENNReal.ofReal_mul hc₀.le,
          ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
        congr 1
        have ht_fac : t⁻¹ * t ^ (1 / 2 : ℝ) = (t ^ (1 / 2 : ℝ))⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add ht, ← Real.rpow_neg ht.le]
          congr 1; norm_num
        simp only [c₀]
        calc t⁻¹ * ((4 * Real.sqrt 2 * π)⁻¹ * (t ^ (1 / 2 : ℝ) / (1 / 2)))
            = (2 * (4 * Real.sqrt 2 * π)⁻¹) * (t⁻¹ * t ^ (1 / 2 : ℝ)) := by ring
          _ = (2 * Real.sqrt 2 * π)⁻¹ * (t ^ (1 / 2 : ℝ))⁻¹ := by rw [ht_fac]; ring
          _ = (2 * Real.sqrt 2 * π * t ^ (1 / 2 : ℝ))⁻¹ := by rw [← mul_inv]

end FourDimBessel

section BesselResolventRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Shifted Bessel potential representation on `TauCeti.LaplacianH2Space E`**: for `lam > 0`
and `u : TauCeti.LaplacianH2Space E`, `u` agrees almost everywhere with the `L²` convolution
`G_2^{(λ)} ⋆ (-Δ u + λ u)`. -/
theorem toL2CLM_eq_convolutionLp_shiftedBesselKernel_negLaplacianAddConstCLM
    {lam : ℝ} (hlam : 0 < lam) (u : TauCeti.LaplacianH2Space E) :
    (u.toL2CLM : E → ℝ) =ᵐ[volume]
      TauCeti.convolutionLp ENNReal.ofNat_ne_top (shiftedBesselKernel lam 2) volume
        (TauCeti.castLpₗᵢ (𝕜 := ℝ) (by simp) (u.negLaplacianAddConstCLM lam)) := by
  let g : Lp ℝ 2 (volume : Measure E) :=
    TauCeti.castLpₗᵢ (𝕜 := ℝ) (by simp) (u.negLaplacianAddConstCLM lam)
  let v : Lp ℝ 2 (volume : Measure E) :=
    TauCeti.convolutionLp ENNReal.ofNat_ne_top (shiftedBesselKernel lam 2) volume g
  have hG : Integrable (shiftedBesselKernel lam 2 : E → ℝ) volume :=
    integrable_shiftedBesselKernel hlam zero_lt_two
  let sym : E → ℂ := fun ξ ↦ (((lam + 4 * π ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)
  have hsym_cont : Continuous sym := by
    have hpos : ∀ ξ : E, lam + 4 * π ^ 2 * ‖ξ‖ ^ 2 ≠ 0 := fun ξ ↦ by positivity
    fun_prop (disch := assumption)
  have hsym_bd : ∀ ξ : E, ‖sym ξ‖ ≤ lam⁻¹ := fun ξ ↦ by
    simp only [sym, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ hlam (by linarith [show 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2 by positivity])
  let m : Lp ℂ ∞ (volume : Measure E) :=
    (memLp_top_of_bound hsym_cont.aestronglyMeasurable lam⁻¹ (.of_forall hsym_bd)).toLp sym
  have hm_ae : m =ᵐ[volume] 𝓕 (fun x : E ↦ (shiftedBesselKernel lam 2 x : ℂ)) := by
    filter_upwards [(memLp_top_of_bound hsym_cont.aestronglyMeasurable lam⁻¹
      (.of_forall hsym_bd)).coeFn_toLp] with ξ hξ
    rw [hξ, fourier_shiftedBesselKernel hlam zero_lt_two ξ]
    simp only [sym]
    congr 1
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  have hconv_C :
      Complex.ofRealCLM.compLp v =
        TauCeti.convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
          (shiftedBesselKernel lam 2) volume (Complex.ofRealCLM.compLp g) := by
    apply Lp.ext
    have h1 := TauCeti.convolutionLp_ae_eq_convolution (F := ℝ) (p := 2) ENNReal.ofNat_ne_top
      hG (Lp.memLp g)
    have h2 := TauCeti.convolutionLp_ae_eq_convolution (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
      hG (Lp.memLp (Complex.ofRealCLM.compLp g))
    rw [Lp.toLp_coeFn] at h1 h2
    filter_upwards [Complex.ofRealCLM.coeFn_compLp v, h1, h2] with x hcv hv h2x
    rw [hcv, Complex.ofRealCLM_apply, hv, h2x]
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      (Complex.ofRealCLM.coeFn_compLp g)] with y hgy
    rw [hgy, Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.real_smul]
  have hv_four :
      (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 volume) =ᵐ[volume]
        fun ξ : E ↦ sym ξ * (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 volume) ξ := by
    have hmult := congrFun (congrArg DFunLike.coe
      (TauCeti.PDE.convolutionLp_eq_fourierMultiplierCLM hG hm_ae)) (Complex.ofRealCLM.compLp g)
    have heq : Complex.ofRealCLM.compLp v =
        Lp.fourierMultiplierCLM ℂ m (Complex.ofRealCLM.compLp g) := hconv_C.trans hmult
    rw [heq, Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) m (𝓕 (Complex.ofRealCLM.compLp g)),
      (memLp_top_of_bound hsym_cont.aestronglyMeasurable lam⁻¹
        (.of_forall hsym_bd)).coeFn_toLp] with ξ hsmul hmξ
    rw [hsmul, Pi.smul_apply', hmξ, smul_eq_mul]
  have hg_eq : Complex.ofRealCLM.compLp g =
      ((-1 : ℝ) : ℂ) • TauCeti.toComplexLp (TauCeti.Wkp.weakLaplacianCLM u.toWkp) +
        (lam : ℂ) • TauCeti.toComplexLp u.toL2CLM := by
    have hlap : u.laplacianCLM = TauCeti.Wkp.weakLaplacianCLM u.toWkp := by
      ext1
      rw [u.laplacianCLM_apply, TauCeti.Wkp.laplacianL2_apply,
        TauCeti.Wkp.weakLaplacianCLM_def, ContinuousLinearMap.comp_apply,
        TauCeti.Wkp.iteratedGradientL_apply]
    have hg0 : TauCeti.toComplexLp (u.negLaplacianAddConstCLM lam) =
        Complex.ofRealCLM.compLp g := rfl
    rw [← hg0, u.negLaplacianAddConstCLM_apply, ← neg_one_smul ℝ u.laplacianCLM,
      TauCeti.toComplexLp_add, TauCeti.toComplexLp_smul (-1), TauCeti.toComplexLp_smul lam, hlap]
  have hg_four : (𝓕 (Complex.ofRealCLM.compLp g) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ : E ↦ ((lam + 4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) *
        (𝓕 (TauCeti.toComplexLp u.toL2CLM) : Lp ℂ 2 volume) ξ := by
    have hF_lin :
        𝓕 (((-1 : ℝ) : ℂ) • TauCeti.toComplexLp (TauCeti.Wkp.weakLaplacianCLM u.toWkp) +
          (lam : ℂ) • TauCeti.toComplexLp u.toL2CLM) =
        ((-1 : ℝ) : ℂ) • 𝓕 (TauCeti.toComplexLp (TauCeti.Wkp.weakLaplacianCLM u.toWkp)) +
          (lam : ℂ) • 𝓕 (TauCeti.toComplexLp u.toL2CLM) := by
      change Lp.fourierTransformₗᵢ E ℂ _ = _; rw [map_add, map_smul, map_smul]; rfl
    rw [hg_eq, hF_lin]
    filter_upwards [Lp.coeFn_add
        (((-1 : ℝ) : ℂ) • 𝓕 (TauCeti.toComplexLp (TauCeti.Wkp.weakLaplacianCLM u.toWkp)))
        ((lam : ℂ) • 𝓕 (TauCeti.toComplexLp u.toL2CLM)),
      Lp.coeFn_smul (((-1 : ℝ) : ℂ))
        (𝓕 (TauCeti.toComplexLp (TauCeti.Wkp.weakLaplacianCLM u.toWkp))),
      Lp.coeFn_smul (lam : ℂ) (𝓕 (TauCeti.toComplexLp u.toL2CLM)),
      TauCeti.Wkp.fourier_toComplexLp_weakLaplacianCLM_ae_eq u.toWkp] with ξ hadd hsm1 hsm2 hlap
    rw [← u.toL2CLM_apply] at hlap
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, Pi.smul_apply, hlap,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hfour_eq :
      (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 volume) = 𝓕 (TauCeti.toComplexLp u.toL2CLM) := by
    apply Lp.ext
    filter_upwards [hv_four, hg_four] with ξ hv1 hg1
    rw [hv1, hg1]; simp only [sym]
    have hpos : (lam + 4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
    have hposC : ((lam + 4 * π ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos
    rw [Complex.ofReal_inv, ← mul_assoc, inv_mul_cancel₀ hposC, one_mul]
  have hLp_eq := (Lp.fourierTransformₗᵢ E ℂ).injective hfour_eq
  filter_upwards [Lp.ext_iff.mp hLp_eq, Complex.ofRealCLM.coeFn_compLp v,
    TauCeti.coeFn_toComplexLp u.toL2CLM] with x hx hcv hcu
  rw [hcv, Complex.ofRealCLM_apply, hcu] at hx
  exact (Complex.ofReal_injective hx).symm

end BesselResolventRepresentation

end ProbabilityTheory

namespace Real

section AdamsExp

/-- Adams' one-dimensional exponential kernel `K_B(r) = 1` for `r ≥ 0` and
`K_B(r) = B exp(r / 2)` for `r < 0`. -/
@[expose]
noncomputable def adamsExpKernel (B r : ℝ) : ℝ :=
  if 0 ≤ r then 1 else B * Real.exp (r / 2)

/-- Definitional formula for `Real.adamsExpKernel`. -/
theorem adamsExpKernel_def (B r : ℝ) :
    adamsExpKernel B r = if 0 ≤ r then 1 else B * Real.exp (r / 2) := rfl

/-- On `[0, ∞)`, `Real.adamsExpKernel B` is identically `1`. -/
@[simp]
theorem adamsExpKernel_of_nonneg (B : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    adamsExpKernel B r = 1 :=
  ite_eq_left_iff.2 fun h ↦ (h hr).elim

/-- On `(-∞, 0)`, `Real.adamsExpKernel B` equals `B * exp (r / 2)`. -/
@[simp]
theorem adamsExpKernel_of_neg (B : ℝ) {r : ℝ} (hr : r < 0) :
    adamsExpKernel B r = B * Real.exp (r / 2) :=
  ite_eq_right_iff.2 fun h ↦ (hr.not_ge h).elim

/-- Nonnegativity of `Real.adamsExpKernel B` for `0 ≤ B`. -/
theorem adamsExpKernel_nonneg {B : ℝ} (hB : 0 ≤ B) (r : ℝ) :
    0 ≤ adamsExpKernel B r := by
  rw [adamsExpKernel_def]
  split_ifs
  · exact zero_le_one
  · positivity

/-- Borel measurability of `Real.adamsExpKernel B`. -/
@[fun_prop]
theorem measurable_adamsExpKernel (B : ℝ) : Measurable (adamsExpKernel B) :=
  Measurable.ite measurableSet_Ici measurable_const
    (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_id.div_const 2)))

private noncomputable def adamsConv (B : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), adamsExpKernel B (t - s) * φ s

private lemma measurable_adamsConv (B : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (adamsConv B φ) := by
  have hm : Measurable (Function.uncurry fun t s : ℝ ↦ adamsExpKernel B (t - s) * φ s) :=
    ((measurable_adamsExpKernel B).comp (measurable_fst.sub measurable_snd)).mul
      (hφ.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private lemma integrableOn_sq_of_lintegral_le {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_le : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s ^ 2) ≤ 1) :
    IntegrableOn (fun s : ℝ ↦ φ s ^ 2) (Ioi 0) ∧
      0 ≤ ∫ s in Ioi (0 : ℝ), φ s ^ 2 ∧ ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1 := by
  have hfin : (∫⁻ s in Ioi (0 : ℝ), ‖φ s ^ 2‖ₑ) < ⊤ := by
    rw [lintegral_congr fun s ↦ Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact lt_of_le_of_lt hφ_le ENNReal.one_lt_top
  have hint : IntegrableOn (fun s : ℝ ↦ φ s ^ 2) (Ioi 0) :=
    ⟨(hφ.pow_const 2).aestronglyMeasurable, hfin⟩
  have hle : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _), ENNReal.ofReal_one]
    exact hφ_le
  exact ⟨hint, setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _, hle⟩

private lemma integral_adamsExpKernel_sq_Ioc {B a t : ℝ} (hat : a ≤ t) :
    IntegrableOn (fun s : ℝ ↦ adamsExpKernel B (t - s) ^ 2) (Ioc a t) ∧
      ∫ s in Ioc a t, adamsExpKernel B (t - s) ^ 2 = t - a := by
  have heq : EqOn (fun s : ℝ ↦ adamsExpKernel B (t - s) ^ 2) (fun _ ↦ 1) (Ioc a t) := by
    intro s hs; dsimp only; rw [adamsExpKernel_of_nonneg B (sub_nonneg.2 hs.2), one_pow]
  refine ⟨(integrableOn_const measure_Ioc_lt_top.ne).congr_fun heq.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const]
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hat)]

private lemma integral_adamsExpKernel_sq_Ioi {B : ℝ} (_hB : 0 ≤ B) (t : ℝ) :
    IntegrableOn (fun s : ℝ ↦ adamsExpKernel B (t - s) ^ 2) (Ioi t) ∧
      ∫ s in Ioi t, adamsExpKernel B (t - s) ^ 2 = B ^ 2 := by
  have heq : EqOn (fun s : ℝ ↦ adamsExpKernel B (t - s) ^ 2)
      (fun s : ℝ ↦ B ^ 2 * Real.exp (t - s)) (Ioi t) := by
    intro s hs; have hs' : t < s := hs; dsimp only
    rw [adamsExpKernel_of_neg B (sub_neg.2 hs'), mul_pow, ← exp_natCast_mul]; congr 2; ring
  have hderiv : ∀ s ∈ Ioi t, HasDerivAt (fun u : ℝ ↦ -Real.exp (t - u)) (Real.exp (t - s)) s := by
    intro s _; convert (by simpa using (hasDerivAt_id s).const_sub t :
      HasDerivAt (fun u : ℝ ↦ t - u) (-1) s).exp.neg using 1; ring
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ -Real.exp (t - u)) (Ici t) t :=
    ((Real.continuous_exp.comp
      (continuous_const.sub continuous_id)).neg).continuousAt.continuousWithinAt
  have htop : Tendsto (fun u : ℝ ↦ -Real.exp (t - u)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ ↦ t - u) atTop atBot := by
      simpa [sub_eq_add_neg, add_comm] using
        Filter.tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := t))
    simpa using (Real.tendsto_exp_atBot.comp hlim).neg
  have hint_exp :=
    integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun s _ ↦ (Real.exp_pos _).le) htop
  refine ⟨IntegrableOn.congr_fun (hint_exp.const_mul (B ^ 2)) heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun s _ ↦ (Real.exp_pos _).le) htop]
  simp

private lemma integral_mul_le_sqrt_mul_sqrt {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hf_nn : ∀ s, 0 ≤ f s) (hg_nn : ∀ s, 0 ≤ g s)
    (hf2 : Integrable (fun s ↦ f s ^ 2) μ) (hg2 : Integrable (fun s ↦ g s ^ 2) μ) :
    Integrable (fun s ↦ f s * g s) μ ∧
      ∫ s, f s * g s ∂μ ≤ Real.sqrt (∫ s, f s ^ 2 ∂μ) * Real.sqrt (∫ s, g s ^ 2 ∂μ) := by
  have hmf : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2
  have hmg : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hg2
  refine ⟨hmf.integrable_mul hmg, ?_⟩
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall hf_nn) (.of_forall hg_nn) (h2 ▸ hmf) (h2 ▸ hmg)
  have hf_eq : (∫ s, f s ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Real.sqrt (∫ s, f s ^ 2 ∂μ) := by
    simp_rw [Real.rpow_two]; exact (Real.sqrt_eq_rpow _).symm
  have hg_eq : (∫ s, g s ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Real.sqrt (∫ s, g s ^ 2 ∂μ) := by
    simp_rw [Real.rpow_two]; exact (Real.sqrt_eq_rpow _).symm
  rwa [hf_eq, hg_eq] at hcs

private lemma adamsConv_le_split {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    0 ≤ adamsConv B φ t ∧
      adamsConv B φ t ≤
        Real.sqrt (a * (1 - ∫ s in Ioi a, φ s ^ 2)) +
          Real.sqrt ((t - a + B ^ 2) * ∫ s in Ioi a, φ s ^ 2) := by
  have hk_meas : Measurable (fun s : ℝ ↦ adamsExpKernel B (t - s)) :=
    (measurable_adamsExpKernel B).comp (measurable_const.sub measurable_id)
  have hk_nn : ∀ s : ℝ, 0 ≤ adamsExpKernel B (t - s) := fun s ↦ adamsExpKernel_nonneg hB _
  have hk1_eq : EqOn (fun s : ℝ ↦ adamsExpKernel B (t - s) ^ 2) (fun _ ↦ 1) (Ioc 0 a) := by
    intro s hs
    dsimp only
    rw [adamsExpKernel_of_nonneg B (by linarith [hs.2] : 0 ≤ t - s), one_pow]
  have hk1_int : IntegrableOn (fun s : ℝ ↦ adamsExpKernel B (t - s) ^ 2) (Ioc 0 a) :=
    (integrableOn_const measure_Ioc_lt_top.ne).congr_fun hk1_eq.symm measurableSet_Ioc
  have hk1_val : ∫ s in Ioc 0 a, adamsExpKernel B (t - s) ^ 2 = a := by
    rw [setIntegral_congr_fun measurableSet_Ioc hk1_eq, setIntegral_const]
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal ha]
  obtain ⟨hk2a_int, hk2a_val⟩ := integral_adamsExpKernel_sq_Ioc (B := B) hat
  obtain ⟨hk2b_int, hk2b_val⟩ := integral_adamsExpKernel_sq_Ioi hB t
  have hk2_int : IntegrableOn (fun s : ℝ ↦ adamsExpKernel B (t - s) ^ 2) (Ioi a) := by
    rw [← Ioc_union_Ioi_eq_Ioi hat]; exact hk2a_int.union hk2b_int
  have hk2_val : ∫ s in Ioi a, adamsExpKernel B (t - s) ^ 2 = t - a + B ^ 2 := by
    rw [← Ioc_union_Ioi_eq_Ioi hat, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hk2a_int hk2b_int, hk2a_val, hk2b_val]
  have hφ1_int : IntegrableOn (fun s : ℝ ↦ φ s ^ 2) (Ioc 0 a) := hφ_sq.mono_set Ioc_subset_Ioi_self
  have hφ2_int : IntegrableOn (fun s : ℝ ↦ φ s ^ 2) (Ioi a) :=
    hφ_sq.mono_set (Ioi_subset_Ioi ha)
  obtain ⟨hprod1, hcs1⟩ := integral_mul_le_sqrt_mul_sqrt hk_meas hφ hk_nn hφ_nn hk1_int hφ1_int
  obtain ⟨hprod2, hcs2⟩ := integral_mul_le_sqrt_mul_sqrt hk_meas hφ hk_nn hφ_nn hk2_int hφ2_int
  have hconv_nn : 0 ≤ adamsConv B φ t :=
    setIntegral_nonneg measurableSet_Ioi fun s _ ↦ mul_nonneg (hk_nn s) (hφ_nn s)
  have hsplit_φ : (∫ s in Ioc 0 a, φ s ^ 2) + ∫ s in Ioi a, φ s ^ 2 ≤ 1 := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hφ1_int hφ2_int,
      Ioc_union_Ioi_eq_Ioi ha]
    exact hφ_le
  have h1_le : ∫ s in Ioc 0 a, φ s ^ 2 ≤ 1 - ∫ s in Ioi a, φ s ^ 2 := by linarith
  refine ⟨hconv_nn, ?_⟩
  rw [hk1_val] at hcs1
  rw [hk2_val] at hcs2
  rw [adamsConv, ← Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hprod1 hprod2]
  have hcs1' : Real.sqrt a * Real.sqrt (∫ s in Ioc 0 a, φ s ^ 2) ≤
      Real.sqrt (a * (1 - ∫ s in Ioi a, φ s ^ 2)) := by
    rw [← Real.sqrt_mul ha]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1_le ha)
  have hcs2' : Real.sqrt (t - a + B ^ 2) * Real.sqrt (∫ s in Ioi a, φ s ^ 2) =
      Real.sqrt ((t - a + B ^ 2) * ∫ s in Ioi a, φ s ^ 2) := by
    symm; exact Real.sqrt_mul (by linarith [sq_nonneg B]) _
  linarith

private lemma adamsConv_le_sqrt_add {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    adamsConv B φ t ≤ Real.sqrt t + B := by
  have h := (adamsConv_le_split hB hφ hφ_nn hφ_sq hφ_le ht le_rfl).2
  have hv_nn : 0 ≤ ∫ s in Ioi t, φ s ^ 2 :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hv_le : ∫ s in Ioi t, φ s ^ 2 ≤ 1 :=
    (setIntegral_mono_set hφ_sq (.of_forall fun _ ↦ sq_nonneg _)
      (Ioi_subset_Ioi ht).eventuallySubset).trans hφ_le
  have h1 : Real.sqrt (t * (1 - ∫ s in Ioi t, φ s ^ 2)) ≤ Real.sqrt t :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt ((t - t + B ^ 2) * ∫ s in Ioi t, φ s ^ 2) ≤ B := by
    rw [sub_self, zero_add]
    calc Real.sqrt (B ^ 2 * ∫ s in Ioi t, φ s ^ 2)
        ≤ Real.sqrt (B ^ 2 * 1) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg B])
      _ = B := by rw [mul_one, Real.sqrt_sq hB]
  linarith

private lemma layercake_exp_sq_sub_one {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp (x ^ 2) - 1) =
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (if y < x then 2 * y * Real.exp (y ^ 2) else 0) := by
  rcases hx.eq_or_lt with rfl | hx0
  · have hzero : EqOn (fun y : ℝ ↦ ENNReal.ofReal (if y < 0 then 2 * y * Real.exp (y ^ 2) else 0))
        (fun _ ↦ 0) (Ioi 0) := fun y hy ↦ by
      have hy0 : 0 < y := hy
      simp [not_lt.2 hy0.le]
    rw [setLIntegral_congr_fun measurableSet_Ioi hzero]; simp
  have heq : EqOn (fun y : ℝ ↦ ENNReal.ofReal (if y < x then 2 * y * Real.exp (y ^ 2) else 0))
      ((Ioo 0 x).indicator fun y : ℝ ↦ ENNReal.ofReal (2 * y * Real.exp (y ^ 2))) (Ioi 0) := by
    intro y hy
    have hy0 : 0 < y := hy
    dsimp only
    by_cases hyx : y < x
    · rw [ite_eq_left_iff.2 fun h ↦ (h hyx).elim,
        Set.indicator_of_mem (show y ∈ Ioo 0 x from ⟨hy0, hyx⟩)]
    · rw [ite_eq_right_iff.2 fun h ↦ (hyx h).elim, ENNReal.ofReal_zero,
        Set.indicator_of_notMem (show y ∉ Ioo 0 x from fun h ↦ hyx h.2)]
  rw [setLIntegral_congr_fun measurableSet_Ioi heq, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hderiv : ∀ y ∈ uIcc 0 x,
      HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2)) (2 * y * Real.exp (y ^ 2)) y := by
    intro y _; convert (by simpa using hasDerivAt_pow 2 y :
      HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * y) y).exp using 1; ring
  have hint : IntegrableOn (fun y : ℝ ↦ 2 * y * Real.exp (y ^ 2)) (Ioc 0 x) :=
    ((continuous_const.mul continuous_id).mul
      (Real.continuous_exp.comp (continuous_id.pow 2))).integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ by have : 0 < y := hy.1; positivity),
    ← intervalIntegral.integral_of_le hx0.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx0.le).2 hint)]
  simp

private lemma tonelli_adamsConv {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) :
    ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((Real.exp (adamsConv B φ t ^ 2) - 1) * Real.exp (-t)) =
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (2 * y * Real.exp (y ^ 2)) *
      ∫⁻ t in {t : ℝ | 0 < t ∧ y < adamsConv B φ t}, ENNReal.ofReal (Real.exp (-t)) := by
  have hF_meas : Measurable (adamsConv B φ) := measurable_adamsConv B hφ
  let G : ℝ → ℝ → ℝ≥0∞ := fun t y ↦
    ENNReal.ofReal (if y < adamsConv B φ t then 2 * y * Real.exp (y ^ 2) * Real.exp (-t) else 0)
  have hG_meas : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < adamsConv B φ p.1} :=
      measurableSet_lt measurable_snd (hF_meas.comp measurable_fst)
    exact ENNReal.measurable_ofReal.comp (Measurable.ite hset (by fun_prop) measurable_const)
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal ((Real.exp (adamsConv B φ t ^ 2) - 1) * Real.exp (-t)) =
        ∫⁻ y in Ioi (0 : ℝ), G t y := by
    intro t ht; have ht0 : 0 < t := ht
    have hnn := (adamsConv_le_split hB hφ hφ_nn hφ_sq hφ_le ht0.le le_rfl).1
    rw [ENNReal.ofReal_mul (sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))),
      layercake_exp_sq_sub_one hnn, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy0 ↦ ?_
    have hy_pos : 0 < y := hy0; dsimp only [G]
    by_cases hy : y < adamsConv B φ t
    · rw [ite_eq_left_iff.2 fun h ↦ (h hy).elim, ite_eq_left_iff.2 fun h ↦ (h hy).elim,
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * y * Real.exp (y ^ 2))]
    · simp [hy]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t,
    lintegral_lintegral_swap hG_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun y hy0 ↦ ?_
  have hy_pos : 0 < y := hy0
  have hslice : EqOn (fun t : ℝ ↦ G t y)
      ({t : ℝ | y < adamsConv B φ t}.indicator fun t : ℝ ↦
        ENNReal.ofReal (2 * y * Real.exp (y ^ 2)) * ENNReal.ofReal (Real.exp (-t))) (Ioi 0) := by
    intro t _; dsimp only [G]
    by_cases hyt : y < adamsConv B φ t
    · rw [ite_eq_left_iff.2 fun h ↦ (h hyt).elim,
        Set.indicator_of_mem (show t ∈ {t | y < adamsConv B φ t} from hyt),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * y * Real.exp (y ^ 2))]
    · rw [ite_eq_right_iff.2 fun h ↦ (hyt h).elim, ENNReal.ofReal_zero,
        Set.indicator_of_notMem (show t ∉ {t | y < adamsConv B φ t} from hyt)]
  have hmeas_set : MeasurableSet {t : ℝ | y < adamsConv B φ t} :=
    measurableSet_lt measurable_const hF_meas
  rw [setLIntegral_congr_fun measurableSet_Ioi hslice, lintegral_indicator hmeas_set,
    Measure.restrict_restrict hmeas_set, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Set.inter_comm]
  rfl

private lemma adams_level_lower_bound {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) {y t : ℝ}
    (hy : 100 * (100 * max B 1 ^ 2) ≤ y) (ht : 0 < t) (hyt : y < adamsConv B φ t) :
    y ^ 2 - 3 * max B 1 * y < t ∧ y ^ 2 / 2 < t := by
  set B₀ := max B 1
  have hB₀ : 1 ≤ B₀ := le_max_right B 1
  have hBB₀ : B ≤ B₀ := le_max_left B 1
  have hbd : adamsConv B φ t ≤ Real.sqrt t + B₀ :=
    (adamsConv_le_sqrt_add hB hφ hφ_nn hφ_sq hφ_le ht.le).trans (by linarith)
  have hsub : 0 < y - B₀ := by nlinarith
  have hsq : (y - B₀) ^ 2 < t := by
    calc (y - B₀) ^ 2 < Real.sqrt t ^ 2 := by nlinarith
      _ = t := Real.sq_sqrt ht.le
  refine ⟨by nlinarith, by nlinarith⟩

private lemma adams_tail_mass_dyadic_le {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) {y t δ : ℝ}
    (hy : 100 * (100 * max B 1 ^ 2) ≤ y) (hδ : 1 ≤ δ) (ht : 0 < t)
    (hyt : y < adamsConv B φ t) (ht_hi : t < y ^ 2 + 2 * δ) :
    ∫ s in Ioi t, φ s ^ 2 ≤ (4 * max B 1 + 2) ^ 2 * δ / y ^ 2 := by
  set v := ∫ s in Ioi t, φ s ^ 2
  have hv_nn : 0 ≤ v := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hv_le : v ≤ 1 :=
    (setIntegral_mono_set hφ_sq (.of_forall fun _ ↦ sq_nonneg _)
      (Ioi_subset_Ioi ht.le).eventuallySubset).trans hφ_le
  have hr_nn : 0 ≤ Real.sqrt v := Real.sqrt_nonneg v
  have hr_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_nn
  have hr_le : Real.sqrt v ≤ 1 := Real.sqrt_le_one.2 hv_le
  have hsp := (adamsConv_le_split hB hφ hφ_nn hφ_sq hφ_le ht.le le_rfl).2
  rw [sub_self, zero_add] at hsp
  have hB₀ : 1 ≤ max B 1 := le_max_right B 1
  have h2 : Real.sqrt (B ^ 2 * v) ≤ max B 1 * Real.sqrt v := by
    rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
    exact mul_le_mul_of_nonneg_right (le_max_left B 1) hr_nn
  have ht_lo := (adams_level_lower_bound hB hφ hφ_nn hφ_sq hφ_le hy ht hyt).2
  have hsδ_nn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg δ
  have hsδ_sq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt (zero_le_one.trans hδ)
  generalize max B 1 = B₀ at hy hB₀ h2 ⊢
  have hB₀_sq : 1 ≤ B₀ ^ 2 := by nlinarith only [hB₀]
  have hy_pos : 0 < y := by nlinarith only [hy, hB₀_sq]
  have hy_sub : 0 < y - B₀ * Real.sqrt v := by
    have hmul : B₀ * Real.sqrt v ≤ B₀ := mul_le_of_le_one_right (by linarith only [hB₀]) hr_le
    have hBy : B₀ + 1 ≤ y := by nlinarith only [hB₀, hB₀_sq, hy]
    linarith only [hmul, hBy]
  have hlt1 : y - B₀ * Real.sqrt v < Real.sqrt (t * (1 - v)) := by linarith only [hyt, hsp, h2]
  have hsq : (y - B₀ * Real.sqrt v) ^ 2 < t * (1 - v) := by
    calc (y - B₀ * Real.sqrt v) ^ 2 < Real.sqrt (t * (1 - v)) ^ 2 :=
          pow_lt_pow_left₀ hlt1 hy_sub.le (by norm_num)
      _ = t * (1 - v) := Real.sq_sqrt (mul_nonneg ht.le (sub_nonneg.2 hv_le))
  have hexp_lhs : (y - B₀ * Real.sqrt v) ^ 2 = y ^ 2 - 2 * B₀ * y * Real.sqrt v + B₀ ^ 2 * v := by
    calc (y - B₀ * Real.sqrt v) ^ 2 =
          y ^ 2 - 2 * B₀ * y * Real.sqrt v + B₀ ^ 2 * (Real.sqrt v ^ 2) := by ring
      _ = y ^ 2 - 2 * B₀ * y * Real.sqrt v + B₀ ^ 2 * v := by rw [hr_sq]
  have hB_sq : 0 ≤ B₀ ^ 2 * v := mul_nonneg (sq_nonneg B₀) hv_nn
  have hquad1 : t * v < 2 * δ + 2 * B₀ * y * Real.sqrt v := by
    linarith only [hsq, hexp_lhs, ht_hi, hB_sq, show t * (1 - v) = t - t * v by ring]
  have hquad2 : (y * Real.sqrt v) ^ 2 < 4 * δ + 4 * B₀ * (y * Real.sqrt v) := by
    have : (y ^ 2 / 2) * v ≤ t * v := mul_le_mul_of_nonneg_right ht_lo.le hv_nn
    rw [mul_pow, hr_sq]
    linarith only [this, hquad1, show (y ^ 2 / 2) * v * 2 = y ^ 2 * v by ring,
      show 4 * B₀ * (y * Real.sqrt v) = 4 * B₀ * y * Real.sqrt v by ring]
  have hsδ_ge : 1 ≤ Real.sqrt δ := by nlinarith only [hδ, hsδ_nn, hsδ_sq]
  have hw_nn : 0 ≤ y * Real.sqrt v := mul_nonneg hy_pos.le hr_nn
  have hlin2 : y * Real.sqrt v < (4 * B₀ + 2) * Real.sqrt δ := by
    by_contra hge
    push Not at hge
    generalize y * Real.sqrt v = w at hquad2 hge hw_nn
    generalize Real.sqrt δ = sδ at hsδ_sq hsδ_ge hge hsδ_nn
    have h1 : 4 * B₀ * w ≤ 4 * B₀ * sδ * w :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hsδ_ge) hw_nn
    have h2a : (4 * B₀ + 2) * sδ ^ 2 ≤ sδ * w := by nlinarith only [hge, hsδ_nn]
    have h2 : 4 * δ ≤ 2 * sδ * w := by nlinarith only [h2a, hsδ_sq, hB₀, hδ]
    have h3 : (4 * B₀ + 2) * sδ * w ≤ w ^ 2 := by nlinarith only [hge, hw_nn]
    linarith only [hquad2, h1, h2, h3,
      show (4 * B₀ + 2) * sδ * w = 4 * B₀ * sδ * w + 2 * sδ * w by ring]
  have hsq_fin : y ^ 2 * v ≤ (4 * B₀ + 2) ^ 2 * δ := by
    calc y ^ 2 * v = (y * Real.sqrt v) ^ 2 := by rw [mul_pow, hr_sq]
      _ ≤ ((4 * B₀ + 2) * Real.sqrt δ) ^ 2 :=
          pow_le_pow_left₀ hw_nn hlin2.le 2
      _ = (4 * B₀ + 2) ^ 2 * δ := by rw [mul_pow, hsδ_sq]
  rw [le_div_iff₀ (sq_pos_of_pos hy_pos)]
  linarith only [hsq_fin]

private lemma adams_doubling_jump {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) {y t_y u t_u : ℝ}
    (hy : 100000 * max B 1 ^ 4 ≤ y) (hty : 0 < t_y) (hy_conv : y < adamsConv B φ t_y)
    (hty_hi : t_y < y ^ 2 + (100 * max B 1 ^ 2) * y + 1) (hyu : 2 * y ≤ u)
    (htu : 0 < t_u) (hu_conv : u < adamsConv B φ t_u) :
    u ^ 2 + (100 * max B 1 ^ 2) * u + 1 < t_u := by
  have hB₀ : 1 ≤ max B 1 := le_max_right B 1
  have hBB₀ : B ≤ max B 1 := le_max_left B 1
  have hB_le : B ^ 2 ≤ max B 1 ^ 2 := by nlinarith only [hB, hBB₀]
  have hB₀_sq0 : 1 ≤ max B 1 ^ 2 := by nlinarith only [hB₀]
  have hy_small : 100 * (100 * max B 1 ^ 2) ≤ y := by nlinarith only [hy, hB₀_sq0]
  have hu_ge : 100 * (100 * max B 1 ^ 2) ≤ u := by
    have : 0 ≤ 100 * (100 * max B 1 ^ 2) := by positivity
    linarith only [hy_small, hyu, this]
  have htu_lo := (adams_level_lower_bound hB hφ hφ_nn hφ_sq hφ_le hu_ge htu hu_conv).1
  have hδ1 : 1 ≤ 100 * max B 1 ^ 2 * y := by nlinarith only [hy_small, hB₀_sq0]
  have hty_hi2 : t_y < y ^ 2 + 2 * (100 * max B 1 ^ 2 * y) := by linarith only [hty_hi, hδ1]
  have hv0 := adams_tail_mass_dyadic_le hB hφ hφ_nn hφ_sq hφ_le hy_small hδ1 hty hy_conv hty_hi2
  have hty_le_tu : t_y ≤ t_u := by
    generalize max B 1 = B₀ at hy_small hty_hi htu_lo hB₀
    have hB₀_sq : 1 ≤ B₀ ^ 2 := by nlinarith only [hB₀]
    have hy_ge : 10000 ≤ y := by nlinarith only [hy_small, hB₀_sq]
    have hy_sq_pos : 0 < y ^ 2 := sq_pos_of_pos (by linarith only [hy_ge])
    have hty_ub : t_y < 2 * y ^ 2 := by
      have : 100 * B₀ ^ 2 * y + 1 ≤ y ^ 2 := by nlinarith only [hy_small, hB₀_sq, hy_ge]
      linarith only [hty_hi, this]
    have htu_lb : 3 * y ^ 2 < t_u := by
      have h3B : 12 * B₀ ≤ u := by nlinarith only [hyu, hy_small, hB₀, hB₀_sq]
      have h1 : 3 * B₀ * u ≤ u ^ 2 / 4 := by nlinarith only [h3B, hyu, hy_ge]
      have h2 : 4 * y ^ 2 ≤ u ^ 2 := by nlinarith only [hyu, hy_ge]
      linarith only [htu_lo, h1, h2]
    linarith only [hty_ub, htu_lb, hy_sq_pos]
  have hsp := (adamsConv_le_split hB hφ hφ_nn hφ_sq hφ_le hty.le hty_le_tu).2
  set v := ∫ s in Ioi t_y, φ s ^ 2
  have hv_nn : 0 ≤ v := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  generalize max B 1 = B₀ at hy hy_small hty_hi hB₀ hB_le hv0 ⊢
  have hB₀_sq : 1 ≤ B₀ ^ 2 := by nlinarith only [hB₀]
  have hy_ge : 10000 ≤ y := by nlinarith only [hy_small, hB₀_sq]
  have hy_pos : 0 < y := by linarith
  have hu_ge' : 20000 ≤ u := by linarith
  have hv : v ≤ (4 * B₀ + 2) ^ 2 * (100 * B₀ ^ 2) / y := by
    refine hv0.trans_eq ?_; field_simp
  have hv_le1 : v ≤ 1 := (setIntegral_mono_set hφ_sq (.of_forall fun _ ↦ sq_nonneg _)
    (Ioi_subset_Ioi hty.le).eventuallySubset).trans hφ_le
  have h1 : Real.sqrt (t_y * (1 - v)) < y + 100 * B₀ ^ 2 := by
    have hty_sub : t_y * (1 - v) ≤ t_y := mul_le_of_le_one_right hty.le (sub_le_self 1 hv_nn)
    have hlt_sq : t_y * (1 - v) < (y + 100 * B₀ ^ 2) ^ 2 := by
      have : 0 < (100 * B₀ ^ 2) ^ 2 := by positivity
      linarith only [hty_sub, hty_hi, this, hy_ge, hB₀_sq,
        show (y + 100 * B₀ ^ 2) ^ 2 = y ^ 2 + 200 * B₀ ^ 2 * y + (100 * B₀ ^ 2) ^ 2 by ring,
        show (1 : ℝ) ≤ 100 * B₀ ^ 2 * y by nlinarith only [hB₀_sq, hy_ge]]
    exact (Real.sqrt_lt_sqrt (mul_nonneg hty.le (sub_nonneg.2 hv_le1)) hlt_sq).trans_eq
      (Real.sqrt_sq (by positivity))
  have hlt2 : (2 / 5 : ℝ) * u < Real.sqrt ((t_u - t_y + B ^ 2) * v) := by
    have h1' : 100 * B₀ ^ 2 ≤ u / 200 := by linarith only [hy_small, hyu, hB₀_sq]
    linarith only [hu_conv, hsp, h1, hyu, h1', hu_ge']
  have htdiff_nn : 0 ≤ t_u - t_y + B ^ 2 := by
    have := sq_nonneg B; linarith only [hty_le_tu, this]
  have hsq : (4 / 25 : ℝ) * u ^ 2 < (t_u - t_y + B ^ 2) * v := by
    calc (4 / 25 : ℝ) * u ^ 2 = ((2 / 5 : ℝ) * u) ^ 2 := by ring
      _ < Real.sqrt ((t_u - t_y + B ^ 2) * v) ^ 2 :=
          pow_lt_pow_left₀ hlt2 (by positivity) (by norm_num)
      _ = (t_u - t_y + B ^ 2) * v := Real.sq_sqrt (mul_nonneg htdiff_nn hv_nn)
  have hmul_y :
      (4 / 25 : ℝ) * u ^ 2 * y < (t_u - t_y + B ^ 2) * ((4 * B₀ + 2) ^ 2 * (100 * B₀ ^ 2)) := by
    have h3 : (4 / 25 : ℝ) * u ^ 2 <
        (t_u - t_y + B ^ 2) * ((4 * B₀ + 2) ^ 2 * (100 * B₀ ^ 2) / y) :=
      hsq.trans_le (mul_le_mul_of_nonneg_left hv htdiff_nn)
    calc (4 / 25 : ℝ) * u ^ 2 * y
        < (t_u - t_y + B ^ 2) * ((4 * B₀ + 2) ^ 2 * (100 * B₀ ^ 2) / y) * y :=
          (mul_lt_mul_iff_left₀ hy_pos).2 h3
      _ = (t_u - t_y + B ^ 2) * ((4 * B₀ + 2) ^ 2 * (100 * B₀ ^ 2)) := by field_simp
  by_contra hle; push Not at hle
  have htdiff_hi : t_u - t_y + B ^ 2 ≤ 2 * u ^ 2 := by
    have h1' : 100 * B₀ ^ 2 ≤ u / 2 := by linarith only [hy_small, hyu, hB₀_sq]
    have h2' : 100 * B₀ ^ 2 * u ≤ u ^ 2 / 2 := by nlinarith only [h1', hu_ge']
    have hB₀_u : B₀ ^ 2 ≤ u := by linarith only [hy_small, hyu, hB₀_sq]
    have h3' : 1 + B ^ 2 ≤ u ^ 2 / 2 := by nlinarith only [hB_le, hB₀_u, hu_ge']
    linarith only [hle, hty, h2', h3']
  have hrhs_le :
      (t_u - t_y + B ^ 2) * ((4 * B₀ + 2) ^ 2 * (100 * B₀ ^ 2)) ≤ 7200 * B₀ ^ 4 * u ^ 2 := by
    have h36 : (4 * B₀ + 2) ^ 2 ≤ 36 * B₀ ^ 2 := by nlinarith only [hB₀]
    have hC1 : (4 * B₀ + 2) ^ 2 * (100 * B₀ ^ 2) ≤ 3600 * B₀ ^ 4 := by
      have := sq_nonneg B₀; nlinarith only [this, h36]
    calc (t_u - t_y + B ^ 2) * ((4 * B₀ + 2) ^ 2 * (100 * B₀ ^ 2))
        ≤ (2 * u ^ 2) * ((4 * B₀ + 2) ^ 2 * (100 * B₀ ^ 2)) :=
          mul_le_mul_of_nonneg_right htdiff_hi (by positivity)
      _ ≤ (2 * u ^ 2) * (3600 * B₀ ^ 4) := mul_le_mul_of_nonneg_left hC1 (by positivity)
      _ = 7200 * B₀ ^ 4 * u ^ 2 := by ring
  have hlhs_ge : 16000 * B₀ ^ 4 * u ^ 2 ≤ (4 / 25 : ℝ) * u ^ 2 * y := by
    have : (4 / 25 : ℝ) * u ^ 2 * (100000 * B₀ ^ 4) ≤ (4 / 25 : ℝ) * u ^ 2 * y :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    linarith only [this,
      show (4 / 25 : ℝ) * u ^ 2 * (100000 * B₀ ^ 4) = 16000 * B₀ ^ 4 * u ^ 2 by ring]
  have hpos_coeff : 0 < B₀ ^ 4 * u ^ 2 := by positivity
  linarith only [hmul_y, hrhs_le, hlhs_ge, hpos_coeff]

private lemma lintegral_exp_neg_Ici (a : ℝ) :
    ∫⁻ t in Ici a, ENNReal.ofReal (Real.exp (-t)) = ENNReal.ofReal (Real.exp (-a)) := by
  have hderiv : ∀ t ∈ Ioi a, HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := by
    intro t _; convert (hasDerivAt_neg t).exp.neg using 1; ring
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ -Real.exp (-u)) (Ici a) a :=
    (Real.continuous_exp.comp continuous_neg).neg.continuousAt.continuousWithinAt
  have htop : Tendsto (fun u : ℝ ↦ -Real.exp (-u)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun t _ ↦ (Real.exp_pos _).le) htop)
      (.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv (fun t _ ↦ (Real.exp_pos _).le) htop]
  simp

private lemma lintegral_two_mul_id_mul_exp_neg :
    ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (2 * y * Real.exp (-y)) = ENNReal.ofReal 2 := by
  have hderiv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -2 * (u + 1) * Real.exp (-u)) (2 * y * Real.exp (-y)) y := by
    intro y _
    have h1 : HasDerivAt (fun u : ℝ ↦ -2 * (u + 1)) (-2) y := by
      simpa using ((hasDerivAt_id y).add_const (1 : ℝ)).const_mul (-2 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-y)) y := by
      convert (hasDerivAt_neg y).exp using 1; ring
    convert h1.mul h2 using 1; ring
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ -2 * (u + 1) * Real.exp (-u)) (Ici 0) 0 :=
    ((continuous_const.mul (continuous_id.add continuous_const)).mul
      (Real.continuous_exp.comp continuous_neg)).continuousAt.continuousWithinAt
  have htop : Tendsto (fun u : ℝ ↦ -2 * (u + 1) * Real.exp (-u)) atTop (𝓝 0) := by
    have hpow1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hpow0 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hcomb := (hpow1.const_mul (-2 : ℝ)).add (hpow0.const_mul (-2 : ℝ))
    simp only [mul_zero, add_zero] at hcomb
    exact hcomb.congr fun u ↦ by ring
  have hnn : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ 2 * y * Real.exp (-y) := fun y hy ↦ by
    have hy0 : 0 < y := hy; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn htop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ hnn y hy),
    integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnn htop]
  simp

private lemma summable_two_pow_mul_exp_neg_two_pow :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * Real.exp (-(2 : ℝ) ^ k)) := by
  have hr_lt : (2 : ℝ) * Real.exp (-1) < 1 := by
    have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    calc (2 : ℝ) * Real.exp (-1) < Real.exp 1 * Real.exp (-1) := by gcongr
      _ = Real.exp (1 + -1) := (Real.exp_add 1 (-1)).symm
      _ = 1 := by norm_num
  refine (summable_geometric_of_lt_one (by positivity) hr_lt).of_nonneg_of_le
    (fun k ↦ by positivity) (fun k ↦ ?_)
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  have hexp_le : Real.exp (-(2 : ℝ) ^ k) ≤ (Real.exp (-1)) ^ k := by
    rw [← exp_natCast_mul]; exact Real.exp_le_exp.2 (by nlinarith)
  calc (2 : ℝ) ^ k * Real.exp (-(2 : ℝ) ^ k)
      ≤ (2 : ℝ) ^ k * (Real.exp (-1)) ^ k := by gcongr
    _ = ((2 : ℝ) * Real.exp (-1)) ^ k := (mul_pow _ _ k).symm

private lemma adamsConv_sq_le {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    adamsConv B φ t ^ 2 ≤ t + B ^ 2 := by
  have h := adamsConv_le_split hB hφ hφ_nn hφ_sq hφ_le ht le_rfl
  set v := ∫ s in Ioi t, φ s ^ 2
  have hv_nn : 0 ≤ v := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hv_le : v ≤ 1 := (setIntegral_mono_set hφ_sq (.of_forall fun _ ↦ sq_nonneg _)
    (Ioi_subset_Ioi ht).eventuallySubset).trans hφ_le
  have h1 : Real.sqrt (t * (1 - v)) = Real.sqrt t * Real.sqrt (1 - v) := Real.sqrt_mul ht _
  have h2 : Real.sqrt ((t - t + B ^ 2) * v) = B * Real.sqrt v := by
    rw [sub_self, zero_add, Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
  have hcs : (Real.sqrt t * Real.sqrt (1 - v) + B * Real.sqrt v) ^ 2 ≤
      (Real.sqrt t ^ 2 + B ^ 2) * (Real.sqrt (1 - v) ^ 2 + Real.sqrt v ^ 2) := by
    nlinarith [sq_nonneg (Real.sqrt t * Real.sqrt v - B * Real.sqrt (1 - v))]
  have hs1 := Real.sq_sqrt ht
  have hs2 := Real.sq_sqrt (sub_nonneg.2 hv_le)
  have hs3 := Real.sq_sqrt hv_nn
  have hle : adamsConv B φ t ≤ Real.sqrt t * Real.sqrt (1 - v) + B * Real.sqrt v :=
    by linarith [h.2]
  have hsq : adamsConv B φ t ^ 2 ≤ (Real.sqrt t * Real.sqrt (1 - v) + B * Real.sqrt v) ^ 2 := by
    nlinarith [h.1]
  nlinarith

private lemma sInf_adamsLevel_props {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) {y : ℝ} (hy : 0 < y)
    (hne : {t : ℝ | 0 < t ∧ y < adamsConv B φ t}.Nonempty) :
    max 0 (y ^ 2 - B ^ 2) ≤ sInf {t : ℝ | 0 < t ∧ y < adamsConv B φ t} ∧
      (∫⁻ t in {t : ℝ | 0 < t ∧ y < adamsConv B φ t}, ENNReal.ofReal (Real.exp (-t))) ≤
        ENNReal.ofReal (Real.exp (-sInf {t : ℝ | 0 < t ∧ y < adamsConv B φ t})) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ t : ℝ, 0 < t ∧ y < adamsConv B φ t ∧
          t < sInf {t : ℝ | 0 < t ∧ y < adamsConv B φ t} + ε := by
  set S := {t : ℝ | 0 < t ∧ y < adamsConv B φ t}
  have hlow : ∀ t ∈ S, max 0 (y ^ 2 - B ^ 2) ≤ t := by
    intro t ht
    have hsq1 : y ^ 2 < adamsConv B φ t ^ 2 := by nlinarith [ht.2]
    have hsq2 := adamsConv_sq_le hB hφ hφ_nn hφ_sq hφ_le ht.1.le
    exact max_le ht.1.le (by linarith)
  have hbdd : BddBelow S := ⟨max 0 (y ^ 2 - B ^ 2), hlow⟩
  refine ⟨le_csInf hne hlow,
    (lintegral_mono_set fun t ht ↦ csInf_le hbdd ht).trans_eq (lintegral_exp_neg_Ici (sInf S)),
    fun ε hε ↦ ?_⟩
  obtain ⟨t, htS, htlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hε)
  exact ⟨t, htS.1, htS.2, htlt⟩

private noncomputable def adamsSliceConst (B : ℝ) : ℝ :=
  12 * (4 * max B 1 + 2) ^ 2 + 8 * (1 + max B 1 ^ 2) * (4 * max B 1 + 2) ^ 2 + 3

private lemma adams_dyadic_step {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) {δ y₁ t₁ u t₂ : ℝ}
    (hδ : 1 ≤ δ) (hy₁ : 100000 * max B 1 ^ 4 ≤ y₁) (hδy₁ : δ ≤ y₁)
    (ht₁ : 0 < t₁) (hy₁_conv : y₁ < adamsConv B φ t₁) (ht₁_hi : t₁ < y₁ ^ 2 + 2 * δ)
    (hy₁u : y₁ < u) (hδu : δ ≤ u) (ht₂ : 0 < t₂) (hu_conv : u < adamsConv B φ t₂)
    (ht₂_hi : t₂ < u ^ 2 + 2 * δ) :
    u - y₁ ≤ adamsSliceConst B * (δ / y₁) := by
  have hB₀ : 1 ≤ max B 1 := le_max_right B 1
  have hBB₀ : B ≤ max B 1 := le_max_left B 1
  have hB_sq_le : B ^ 2 ≤ max B 1 ^ 2 := by nlinarith only [hB, hBB₀]
  have hy₁_small : 100 * (100 * max B 1 ^ 2) ≤ y₁ := by
    have : 1 ≤ max B 1 ^ 2 := by nlinarith only [hB₀]
    nlinarith only [hy₁, this]
  have hu_lt_2y₁ : u < 2 * y₁ := by
    by_contra hge; push Not at hge
    have h100 : (2 : ℝ) ≤ 100 * max B 1 ^ 2 := by nlinarith only [hB₀]
    have ht₁_hi' : t₁ < y₁ ^ 2 + (100 * max B 1 ^ 2) * y₁ + 1 := by
      have : 2 * δ ≤ (100 * max B 1 ^ 2) * y₁ := by nlinarith only [h100, hδy₁, hδ]
      linarith only [ht₁_hi, this]
    have hjump := adams_doubling_jump hB hφ hφ_nn hφ_sq hφ_le hy₁ ht₁ hy₁_conv ht₁_hi'
      hge ht₂ hu_conv
    have h2 : 2 * δ ≤ (100 * max B 1 ^ 2) * u := by nlinarith only [h100, hδu, hδ]
    linarith only [ht₂_hi, hjump, h2]
  have ht₁_lo : y₁ ^ 2 - B ^ 2 < t₁ := by
    have hsq1 : y₁ ^ 2 < adamsConv B φ t₁ ^ 2 := by nlinarith only [hy₁_conv, hy₁_small, hB₀]
    linarith only [hsq1, adamsConv_sq_le hB hφ hφ_nn hφ_sq hφ_le ht₁.le]
  have ht₂_lo : u ^ 2 - B ^ 2 < t₂ := by
    have hsq1 : u ^ 2 < adamsConv B φ t₂ ^ 2 := by nlinarith only [hu_conv, hy₁u, hy₁_small, hB₀]
    linarith only [hsq1, adamsConv_sq_le hB hφ hφ_nn hφ_sq hφ_le ht₂.le]
  rcases lt_or_ge t₂ t₁ with ht₂_lt | ht₁_le_t₂
  · rw [adamsSliceConst]; generalize max B 1 = B₀ at hy₁_small hB₀ hB_sq_le ⊢
    have hB₀_sq : 1 ≤ B₀ ^ 2 := by nlinarith only [hB₀]
    have hy₁_pos : 0 < y₁ := by nlinarith only [hy₁_small, hB₀_sq]
    have hdiff_sq : (u - y₁) * (u + y₁) < (2 + B₀ ^ 2) * δ := by
      have : u ^ 2 - y₁ ^ 2 < 2 * δ + B ^ 2 := by linarith only [ht₁_hi, ht₂_lo, ht₂_lt]
      nlinarith only [this, hB_sq_le, hδ, show (u - y₁) * (u + y₁) = u ^ 2 - y₁ ^ 2 by ring]
    have hstep1 : u - y₁ ≤ (2 + B₀ ^ 2) * (δ / y₁) := by
      have hlt_y : (u - y₁) * y₁ < (u - y₁) * (u + y₁) :=
        mul_lt_mul_of_pos_left (by linarith only [hy₁_pos, hy₁u]) (by linarith only [hy₁u])
      rw [← mul_div_assoc]; exact (le_div_iff₀ hy₁_pos).2 (hlt_y.trans hdiff_sq).le
    have hC₂_ge : 2 + B₀ ^ 2 ≤ 12 * (4 * B₀ + 2) ^ 2 + 8 * (1 + B₀ ^ 2) * (4 * B₀ + 2) ^ 2 + 3 := by
      have : 1 ≤ (4 * B₀ + 2) ^ 2 := by nlinarith only [hB₀]
      nlinarith only [this, sq_nonneg B₀]
    exact hstep1.trans (mul_le_mul_of_nonneg_right hC₂_ge (by positivity))
  · rcases le_or_gt (u - y₁) (2 * (δ / y₁)) with hsmall | hlarge
    · rw [adamsSliceConst]; generalize max B 1 = B₀ at hy₁_small hB₀ ⊢
      have hB₀_sq : 1 ≤ B₀ ^ 2 := by nlinarith only [hB₀]
      have hy₁_pos : 0 < y₁ := by nlinarith only [hy₁_small, hB₀_sq]
      have hC₂_ge2 : 2 ≤ 12 * (4 * B₀ + 2) ^ 2 + 8 * (1 + B₀ ^ 2) * (4 * B₀ + 2) ^ 2 + 3 := by
        nlinarith only [sq_nonneg (4 * B₀ + 2), sq_nonneg B₀]
      exact hsmall.trans (mul_le_mul_of_nonneg_right hC₂_ge2 (by positivity))
    · set v₁ := ∫ s in Ioi t₁, φ s ^ 2
      have hv₁_nn : 0 ≤ v₁ := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
      have hv₁_le1 : v₁ ≤ 1 := (setIntegral_mono_set hφ_sq (.of_forall fun _ ↦ sq_nonneg _)
        (Ioi_subset_Ioi ht₁.le).eventuallySubset).trans hφ_le
      have hv₁_le :=
        adams_tail_mass_dyadic_le hB hφ hφ_nn hφ_sq hφ_le hy₁_small hδ ht₁ hy₁_conv ht₁_hi
      have hsp := (adamsConv_le_split hB hφ hφ_nn hφ_sq hφ_le ht₁.le ht₁_le_t₂).2
      rw [adamsSliceConst]; generalize max B 1 = B₀ at hy₁_small hB₀ hB_sq_le hv₁_le ⊢
      have hB₀_sq : 1 ≤ B₀ ^ 2 := by nlinarith only [hB₀]
      have hy₁_pos : 0 < y₁ := by nlinarith only [hy₁_small, hB₀_sq]
      have h1 : Real.sqrt (t₁ * (1 - v₁)) < y₁ + δ / y₁ := by
        have hlt_sq : t₁ * (1 - v₁) < (y₁ + δ / y₁) ^ 2 := by
          have hsub_le : t₁ * (1 - v₁) ≤ t₁ := mul_le_of_le_one_right ht₁.le (sub_le_self 1 hv₁_nn)
          have hsq_exp : (y₁ + δ / y₁) ^ 2 = y₁ ^ 2 + 2 * δ + (δ / y₁) ^ 2 := by field_simp; ring
          have : 0 < (δ / y₁) ^ 2 := sq_pos_of_pos (by positivity)
          linarith only [hsub_le, ht₁_hi, hsq_exp, this]
        exact (Real.sqrt_lt_sqrt (mul_nonneg ht₁.le (sub_nonneg.2 hv₁_le1)) hlt_sq).trans_eq
          (Real.sqrt_sq (by positivity))
      have hhalf_pos : 0 < (u - y₁) / 2 := by linarith only [hlarge, show 0 < δ / y₁ by positivity]
      have h2 : (u - y₁) / 2 < Real.sqrt ((t₂ - t₁ + B ^ 2) * v₁) := by
        linarith only [hu_conv, hsp, h1, hlarge]
      have htdiff_nn : 0 ≤ t₂ - t₁ + B ^ 2 := by
        have := sq_nonneg B; linarith only [ht₁_le_t₂, this]
      have hsq_u : (u - y₁) ^ 2 / 4 < (t₂ - t₁ + B ^ 2) * v₁ := by
        calc (u - y₁) ^ 2 / 4 = ((u - y₁) / 2) ^ 2 := by ring
          _ < Real.sqrt ((t₂ - t₁ + B ^ 2) * v₁) ^ 2 :=
              pow_lt_pow_left₀ h2 hhalf_pos.le (by norm_num)
          _ = (t₂ - t₁ + B ^ 2) * v₁ := Real.sq_sqrt (mul_nonneg htdiff_nn hv₁_nn)
      have htdiff : t₂ - t₁ + B ^ 2 < 3 * y₁ * (u - y₁) + 2 * (1 + B₀ ^ 2) * δ := by
        have h1' : t₂ - t₁ + B ^ 2 < (u - y₁) * (u + y₁) + 2 * δ + 2 * B ^ 2 := by
          linarith only [ht₂_hi, ht₁_lo, show (u - y₁) * (u + y₁) = u ^ 2 - y₁ ^ 2 by ring]
        have h2' : (u - y₁) * (u + y₁) ≤ (u - y₁) * (3 * y₁) :=
          mul_le_mul_of_nonneg_left (by linarith only [hu_lt_2y₁]) (by linarith only [hy₁u])
        nlinarith only [h1', h2', hB_sq_le, hδ]
      have hprod_id :
          (3 * y₁ * (u - y₁) + 2 * (1 + B₀ ^ 2) * δ) * ((4 * B₀ + 2) ^ 2 * δ / y₁ ^ 2) =
            3 * (4 * B₀ + 2) ^ 2 * (δ / y₁) * (u - y₁) +
              2 * (1 + B₀ ^ 2) * (4 * B₀ + 2) ^ 2 * (δ / y₁) ^ 2 := by field_simp
      have hquad_u : (u - y₁) ^ 2 <
          12 * (4 * B₀ + 2) ^ 2 * (δ / y₁) * (u - y₁) +
            8 * (1 + B₀ ^ 2) * (4 * B₀ + 2) ^ 2 * (δ / y₁) ^ 2 := by
        have hprod_le := mul_le_mul htdiff.le hv₁_le hv₁_nn (by positivity)
        linarith only [hsq_u, hprod_le, hprod_id]
      by_contra hgt; push Not at hgt
      have hδy_pos : 0 < δ / y₁ := by positivity
      have hC_ge : 1 ≤ 12 * (4 * B₀ + 2) ^ 2 + 8 * (1 + B₀ ^ 2) * (4 * B₀ + 2) ^ 2 + 3 := by
        nlinarith only [sq_nonneg (4 * B₀ + 2), sq_nonneg B₀]
      have hsq_le : (δ / y₁) ^ 2 ≤ (δ / y₁) * (u - y₁) := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hgt, hδy_pos, hC_ge]) hδy_pos.le
      have hcoeff_nn : 0 ≤ 8 * (1 + B₀ ^ 2) * (4 * B₀ + 2) ^ 2 := by positivity
      nlinarith only [hquad_u, hgt, hsq_le, hcoeff_nn, hy₁u]

private lemma adams_slice_integral_le {B : ℝ} (hB : 0 ≤ B) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_nn : ∀ s, 0 ≤ φ s) (hφ_sq : IntegrableOn (fun s ↦ φ s ^ 2) (Ioi 0))
    (hφ_le : ∫ s in Ioi (0 : ℝ), φ s ^ 2 ≤ 1) {δ H : ℝ}
    (hδ : 1 ≤ δ) (hH : 0 ≤ H) (M : Set ℝ)
    (hM_mem : ∀ y ∈ M, 100000 * max B 1 ^ 4 ≤ y ∧
      {t : ℝ | 0 < t ∧ y < adamsConv B φ t}.Nonempty ∧ δ ≤ y ∧
      sInf {t : ℝ | 0 < t ∧ y < adamsConv B φ t} < y ^ 2 + 2 * δ)
    (hM_ht : ∀ y ∈ M, y ≤ sInf M + 2 * adamsSliceConst B →
      2 * y * Real.exp (y ^ 2 - sInf {t : ℝ | 0 < t ∧ y < adamsConv B φ t}) ≤
        (sInf M + 2 * adamsSliceConst B) * H) :
    ∫⁻ y in M, ENNReal.ofReal (2 * y * Real.exp (y ^ 2)) *
        ∫⁻ t in {t : ℝ | 0 < t ∧ y < adamsConv B φ t}, ENNReal.ofReal (Real.exp (-t)) ≤
      ENNReal.ofReal (2 * adamsSliceConst B * (1 + 2 * adamsSliceConst B) * H * δ) := by
  have hY₀_pos : 0 < 100000 * max B 1 ^ 4 := by
    have : 1 ≤ max B 1 := le_max_right B 1; positivity
  have hC₂_ge : 2 ≤ adamsSliceConst B := by
    rw [adamsSliceConst]; nlinarith [sq_nonneg (4 * max B 1 + 2), sq_nonneg (max B 1)]
  rcases M.eq_empty_or_nonempty with rfl | hne
  · simp
  set y' := sInf M
  have hbdd : BddBelow M := ⟨100000 * max B 1 ^ 4, fun y hy ↦ (hM_mem y hy).1⟩
  have hy'_ge : 100000 * max B 1 ^ 4 ≤ y' := le_csInf hne fun y hy ↦ (hM_mem y hy).1
  have hδ_le_y' : δ ≤ y' := le_csInf hne fun y hy ↦ (hM_mem y hy).2.2.1
  have hy'_pos : 0 < y' := hY₀_pos.trans_le hy'_ge
  set L := adamsSliceConst B * (δ / y')
  have hL_pos : 0 < L := by positivity
  obtain ⟨y₁, hy₁M, hy₁_lt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right y' hL_pos)
  obtain ⟨hy₁_ge, hy₁_ne, hδy₁, ha₁_lt⟩ := hM_mem y₁ hy₁M
  obtain ⟨t₁, ht₁, hy₁_conv, ht₁_lt⟩ := (sInf_adamsLevel_props hB hφ hφ_nn hφ_sq hφ_le
    (hY₀_pos.trans_le hy₁_ge) hy₁_ne).2.2 _ (sub_pos.2 ha₁_lt)
  have hsub : M ⊆ Icc y' (y' + 2 * L) := by
    intro u huM; refine ⟨csInf_le hbdd huM, ?_⟩
    rcases le_or_gt u y₁ with hu_le | hy₁_lt_u
    · linarith
    · obtain ⟨hu_ge, hu_ne, hδu, hau_lt⟩ := hM_mem u huM
      obtain ⟨t₂, ht₂, hu_conv, ht₂_lt⟩ := (sInf_adamsLevel_props hB hφ hφ_nn hφ_sq hφ_le
        (hY₀_pos.trans_le hu_ge) hu_ne).2.2 _ (sub_pos.2 hau_lt)
      have hstep := adams_dyadic_step hB hφ hφ_nn hφ_sq hφ_le hδ hy₁_ge hδy₁
        ht₁ hy₁_conv (by linarith) hy₁_lt_u hδu ht₂ hu_conv (by linarith)
      have hy'_le_y₁ : y' ≤ y₁ := csInf_le hbdd hy₁M
      have hL_mono : adamsSliceConst B * (δ / y₁) ≤ L := by dsimp only [L]; gcongr
      linarith
  have h2L_le : 2 * L ≤ 2 * adamsSliceConst B := by
    dsimp only [L]; have : δ / y' ≤ 1 := (div_le_one hy'_pos).2 hδ_le_y'; nlinarith
  have hpt : ∀ u ∈ M, ENNReal.ofReal (2 * u * Real.exp (u ^ 2)) *
      (∫⁻ t in {t : ℝ | 0 < t ∧ u < adamsConv B φ t}, ENNReal.ofReal (Real.exp (-t))) ≤
      ENNReal.ofReal ((y' + 2 * adamsSliceConst B) * H) := by
    intro u huM; obtain ⟨hu_ge, hu_ne, _, _⟩ := hM_mem u huM
    have hu_pos : 0 < u := hY₀_pos.trans_le hu_ge
    have hinner := (sInf_adamsLevel_props hB hφ hφ_nn hφ_sq hφ_le hu_pos hu_ne).2.1
    calc ENNReal.ofReal (2 * u * Real.exp (u ^ 2)) *
          (∫⁻ t in {t : ℝ | 0 < t ∧ u < adamsConv B φ t}, ENNReal.ofReal (Real.exp (-t)))
        ≤ ENNReal.ofReal (2 * u * Real.exp (u ^ 2)) *
            ENNReal.ofReal (Real.exp (-sInf {t : ℝ | 0 < t ∧ u < adamsConv B φ t})) :=
          mul_le_mul_right hinner _
      _ = ENNReal.ofReal
            (2 * u * Real.exp (u ^ 2 - sInf {t : ℝ | 0 < t ∧ u < adamsConv B φ t})) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ ENNReal.ofReal ((y' + 2 * adamsSliceConst B) * H) :=
          ENNReal.ofReal_le_ofReal (hM_ht u huM ((hsub huM).2.trans (by linarith)))
  calc ∫⁻ y in M, ENNReal.ofReal (2 * y * Real.exp (y ^ 2)) *
          ∫⁻ t in {t : ℝ | 0 < t ∧ y < adamsConv B φ t}, ENNReal.ofReal (Real.exp (-t))
      ≤ ∫⁻ _ in M, ENNReal.ofReal ((y' + 2 * adamsSliceConst B) * H) :=
          setLIntegral_mono measurable_const hpt
    _ ≤ ∫⁻ _ in Icc y' (y' + 2 * L), ENNReal.ofReal ((y' + 2 * adamsSliceConst B) * H) :=
          lintegral_mono_set hsub
    _ = ENNReal.ofReal ((y' + 2 * adamsSliceConst B) * H * (2 * adamsSliceConst B * (δ / y'))) := by
          rw [setLIntegral_const, Real.volume_Icc, add_sub_cancel_left,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [L]; ring
    _ ≤ ENNReal.ofReal (2 * adamsSliceConst B * (1 + 2 * adamsSliceConst B) * H * δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hid : (y' + 2 * adamsSliceConst B) * H * (2 * adamsSliceConst B * (δ / y')) =
              2 * adamsSliceConst B * (1 + 2 * adamsSliceConst B / y') * H * δ := by field_simp
          rw [hid]
          have hdiv1 : 2 * adamsSliceConst B / y' ≤ 2 * adamsSliceConst B :=
            div_le_self (by positivity) (by linarith)
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * adamsSliceConst B)
            (mul_nonneg hH (zero_le_one.trans hδ))]

/-- **Adams' one-dimensional exponential integral lemma**: for every `B ≥ 0`, there exists a
finite constant `C > 0` depending only on `B` such that for every measurable `φ : ℝ → ℝ` with
`φ ≥ 0` and `∫_{(0, ∞)} φ(s)² ds ≤ 1`,
`∫_{(0, ∞)} (exp((∫_{(0, ∞)} K_B(t - s) φ(s) ds)²) - 1) exp(-t) dt ≤ C`. -/
theorem lintegral_exp_adams_kernel_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ s, 0 ≤ φ s) →
      (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s ^ 2)) ≤ 1 →
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((Real.exp ((∫ s in Ioi (0 : ℝ),
            adamsExpKernel B (t - s) * φ s) ^ 2) - 1) * Real.exp (-t)) ≤
          ENNReal.ofReal C := by
  set Y₀ := 100000 * max B 1 ^ 4
  set C₂ := adamsSliceConst B
  have hY₀_ge : 100000 ≤ Y₀ := by
    have : 1 ≤ max B 1 ^ 4 := one_le_pow₀ (le_max_right B 1); dsimp only [Y₀]; linarith
  have hY₀_pos : 0 < Y₀ := by linarith
  have hC₂_ge : 2 ≤ C₂ := by
    dsimp only [C₂, adamsSliceConst]; nlinarith [sq_nonneg (4 * max B 1 + 2), sq_nonneg (max B 1)]
  set Tsum := ∑' k : ℕ, (2 : ℝ) ^ k * Real.exp (-(2 : ℝ) ^ k)
  have hTsum_nn : 0 ≤ Tsum := tsum_nonneg fun _ ↦ by positivity
  let C : ℝ := (Real.exp (Y₀ ^ 2) - 1) + 2 +
    4 * C₂ * (1 + 2 * C₂) * Real.exp (B ^ 2) + 4 * C₂ * (1 + 2 * C₂) * Tsum
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ Real.exp (Y₀ ^ 2) - 1 := sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))
    dsimp only [C]; positivity
  refine ⟨C, hC_pos, fun {φ} hφ hφ_nn hφ_lint ↦ ?_⟩
  obtain ⟨hφ_sq, _, hφ_le⟩ := integrableOn_sq_of_lintegral_le hφ hφ_lint
  change ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((Real.exp (adamsConv B φ t ^ 2) - 1) * Real.exp (-t)) ≤ ENNReal.ofReal C
  rw [tonelli_adamsConv hB hφ hφ_nn hφ_sq hφ_le]
  let S : ℝ → Set ℝ := fun y ↦ {t : ℝ | 0 < t ∧ y < adamsConv B φ t}
  let a : ℝ → ℝ := fun y ↦ sInf (S y)
  let F : ℝ → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (2 * y * Real.exp (y ^ 2)) * ∫⁻ t in S y, ENNReal.ofReal (Real.exp (-t))
  let E_empty : Set ℝ := {y : ℝ | Y₀ < y ∧ ¬ (S y).Nonempty}
  let E_far : Set ℝ := {y : ℝ | Y₀ < y ∧ (S y).Nonempty ∧ y ^ 2 + y ≤ a y}
  let M_neg : Set ℝ := {y : ℝ | Y₀ < y ∧ (S y).Nonempty ∧ a y < y ^ 2 + 1}
  let M_dyad : ℕ → Set ℝ := fun k ↦
    {y : ℝ | Y₀ < y ∧ (S y).Nonempty ∧ (2 : ℝ) ^ k ≤ y ∧
      y ^ 2 + (2 : ℝ) ^ k ≤ a y ∧ a y < y ^ 2 + (2 : ℝ) ^ (k + 1)}
  have hcover : Ioi (0 : ℝ) ⊆ Ioc 0 Y₀ ∪ (E_empty ∪ (E_far ∪ (M_neg ∪ ⋃ k : ℕ, M_dyad k))) := by
    intro y hy; have hy0 : 0 < y := hy
    rcases le_or_gt y Y₀ with hy_le | hy_gt
    · exact Or.inl ⟨hy0, hy_le⟩
    · refine Or.inr ?_
      by_cases hne : (S y).Nonempty
      · refine Or.inr ?_
        rcases le_or_gt (y ^ 2 + y) (a y) with hfar | hnear
        · exact Or.inl ⟨hy_gt, hne, hfar⟩
        · refine Or.inr ?_
          rcases lt_or_ge (a y) (y ^ 2 + 1) with hneg | hge1
          · exact Or.inl ⟨hy_gt, hne, hneg⟩
          · refine Or.inr (mem_iUnion.2 ?_)
            set d := a y - y ^ 2; have hd1 : (1 : ℝ) ≤ d := by linarith
            set n := ⌊d⌋₊; have hn_pos : 1 ≤ n := Nat.le_floor (by exact_mod_cast hd1)
            set k := Nat.log 2 n
            have hk_le_d : (2 : ℝ) ^ k ≤ d :=
              (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0) : (2 : ℝ) ^ k ≤ n).trans
                (Nat.floor_le (zero_le_one.trans hd1))
            have hn1_le : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
              exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n)
            exact ⟨k, hy_gt, hne, by linarith, by linarith,
              by linarith [Nat.lt_floor_add_one d]⟩
      · exact Or.inl ⟨hy_gt, hne⟩
  have hIoc : ∫⁻ y in Ioc (0 : ℝ) Y₀, F y ≤ ENNReal.ofReal (Real.exp (Y₀ ^ 2) - 1) := by
    calc ∫⁻ y in Ioc (0 : ℝ) Y₀, F y
        ≤ ∫⁻ y in Ioc (0 : ℝ) Y₀, ENNReal.ofReal (2 * y * Real.exp (y ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun y _ ↦ ?_
          have hinner : ∫⁻ t in S y, ENNReal.ofReal (Real.exp (-t)) ≤ 1 :=
            (lintegral_mono_set fun t ht ↦ (show 0 < t ∧ y < adamsConv B φ t from ht).1.le).trans_eq
              (by rw [lintegral_exp_neg_Ici 0]; simp)
          exact (mul_le_mul_right hinner _).trans_eq (mul_one _)
      _ ≤ ∫⁻ y in Ioi (0 : ℝ),
            ENNReal.ofReal (if y < Y₀ then 2 * y * Real.exp (y ^ 2) else 0) := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
            setLIntegral_congr_fun (g := fun y ↦
              ENNReal.ofReal (if y < Y₀ then 2 * y * Real.exp (y ^ 2) else 0))
              measurableSet_Ioo fun y hy ↦ by
                dsimp only; rw [ite_eq_left_iff.2 fun h ↦ (h hy.2).elim]]
          exact lintegral_mono_set Ioo_subset_Ioi_self
      _ = ENNReal.ofReal (Real.exp (Y₀ ^ 2) - 1) := (layercake_exp_sq_sub_one hY₀_pos.le).symm
  have hEmpty : ∫⁻ y in E_empty, F y = 0 := by
    simpa using (setLIntegral_mono measurable_const fun y hy ↦ by
      simp [F, Set.not_nonempty_iff_eq_empty.1 hy.2] :
        ∫⁻ y in E_empty, F y ≤ ∫⁻ _ in E_empty, (0 : ℝ≥0∞))
  have hFar : ∫⁻ y in E_far, F y ≤ ENNReal.ofReal 2 := by
    calc ∫⁻ y in E_far, F y
        ≤ ∫⁻ y in E_far, ENNReal.ofReal (2 * y * Real.exp (-y)) := by
          refine setLIntegral_mono (ENNReal.measurable_ofReal.comp (by fun_prop)) fun y hy ↦ ?_
          have hy_pos : 0 < y := hY₀_pos.trans hy.1
          have hinner := (sInf_adamsLevel_props hB hφ hφ_nn hφ_sq hφ_le hy_pos hy.2.1).2.1
          calc F y ≤ ENNReal.ofReal (2 * y * Real.exp (y ^ 2)) *
                ENNReal.ofReal (Real.exp (-a y)) := mul_le_mul_right hinner _
            _ = ENNReal.ofReal (2 * y * Real.exp (y ^ 2 - a y)) := by
                rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add, sub_eq_add_neg]
            _ ≤ ENNReal.ofReal (2 * y * Real.exp (-y)) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have : Real.exp (y ^ 2 - a y) ≤ Real.exp (-y) :=
                  Real.exp_le_exp.2 (by linarith [hy.2.2])
                gcongr
      _ ≤ ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (2 * y * Real.exp (-y)) :=
          lintegral_mono_set fun y hy ↦ hY₀_pos.trans hy.1
      _ = ENNReal.ofReal 2 := lintegral_two_mul_id_mul_exp_neg
  have hMneg : ∫⁻ y in M_neg, F y ≤ ENNReal.ofReal (4 * C₂ * (1 + 2 * C₂) * Real.exp (B ^ 2)) := by
    refine (adams_slice_integral_le hB hφ hφ_nn hφ_sq hφ_le
      (δ := 1) (H := 2 * Real.exp (B ^ 2)) le_rfl (by positivity) M_neg
      (fun y hy ↦ ⟨hy.1.le, hy.2.1, by linarith [hy.1], by linarith [hy.2.2]⟩)
      (fun y hy _ ↦ by
        have hy'_nn : 0 ≤ sInf M_neg := le_csInf ⟨y, hy⟩ fun z hz ↦ (hY₀_pos.trans hz.1).le
        have ha_lo := (sInf_adamsLevel_props hB hφ hφ_nn hφ_sq hφ_le
          (hY₀_pos.trans hy.1) hy.2.1).1
        have hexp : Real.exp (y ^ 2 - a y) ≤ Real.exp (B ^ 2) :=
          Real.exp_le_exp.2 (by linarith [(le_max_right 0 _).trans ha_lo])
        calc 2 * y * Real.exp (y ^ 2 - a y)
            ≤ 2 * (sInf M_neg + 2 * C₂) * Real.exp (B ^ 2) := by gcongr
          _ = (sInf M_neg + 2 * C₂) * (2 * Real.exp (B ^ 2)) := by ring)).trans_eq ?_
    congr 1; ring
  have hMdyad : ∀ k : ℕ, ∫⁻ y in M_dyad k, F y ≤
      ENNReal.ofReal (4 * C₂ * (1 + 2 * C₂) * ((2 : ℝ) ^ k * Real.exp (-(2 : ℝ) ^ k))) := by
    intro k; have hδ : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    refine (adams_slice_integral_le hB hφ hφ_nn hφ_sq hφ_le
      (δ := (2 : ℝ) ^ k) (H := 2 * Real.exp (-(2 : ℝ) ^ k)) hδ (by positivity) (M_dyad k)
      (fun y hy ↦ ⟨hy.1.le, hy.2.1, hy.2.2.1, by
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        linarith [hy.2.2.2.2]⟩)
      (fun y hy _ ↦ by
        have hy'_nn : 0 ≤ sInf (M_dyad k) :=
          le_csInf ⟨y, hy⟩ fun z hz ↦ (hY₀_pos.trans hz.1).le
        have hexp : Real.exp (y ^ 2 - a y) ≤ Real.exp (-(2 : ℝ) ^ k) :=
          Real.exp_le_exp.2 (by linarith [hy.2.2.2.1])
        calc 2 * y * Real.exp (y ^ 2 - a y)
            ≤ 2 * (sInf (M_dyad k) + 2 * C₂) * Real.exp (-(2 : ℝ) ^ k) := by gcongr
          _ = (sInf (M_dyad k) + 2 * C₂) * (2 * Real.exp (-(2 : ℝ) ^ k)) := by ring)).trans_eq ?_
    congr 1; ring
  have hUnion :
      ∫⁻ y in ⋃ k : ℕ, M_dyad k, F y ≤ ENNReal.ofReal (4 * C₂ * (1 + 2 * C₂) * Tsum) := by
    calc ∫⁻ y in ⋃ k : ℕ, M_dyad k, F y
        ≤ ∑' k : ℕ, ∫⁻ y in M_dyad k, F y := lintegral_iUnion_le M_dyad F
      _ ≤ ∑' k : ℕ,
            ENNReal.ofReal (4 * C₂ * (1 + 2 * C₂) * ((2 : ℝ) ^ k * Real.exp (-(2 : ℝ) ^ k))) :=
          tsum_le_tsum hMdyad
      _ = ENNReal.ofReal (4 * C₂ * (1 + 2 * C₂) * Tsum) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            (summable_two_pow_mul_exp_neg_two_pow.mul_left _), tsum_mul_left]
  calc ∫⁻ y in Ioi (0 : ℝ), F y
      ≤ ∫⁻ y in Ioc 0 Y₀ ∪ (E_empty ∪ (E_far ∪ (M_neg ∪ ⋃ k : ℕ, M_dyad k))), F y :=
        lintegral_mono_set hcover
    _ ≤ (∫⁻ y in Ioc 0 Y₀, F y) + ((∫⁻ y in E_empty, F y) +
          ((∫⁻ y in E_far, F y) + ((∫⁻ y in M_neg, F y) + ∫⁻ y in ⋃ k : ℕ, M_dyad k, F y))) := by
        refine (lintegral_union_le _ _ _).trans (add_le_add_right ?_ _)
        refine (lintegral_union_le _ _ _).trans (add_le_add_right ?_ _)
        refine (lintegral_union_le _ _ _).trans (add_le_add_right ?_ _)
        exact lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (Real.exp (Y₀ ^ 2) - 1) + (0 + (ENNReal.ofReal 2 +
          (ENNReal.ofReal (4 * C₂ * (1 + 2 * C₂) * Real.exp (B ^ 2)) +
            ENNReal.ofReal (4 * C₂ * (1 + 2 * C₂) * Tsum)))) := by rw [hEmpty]; gcongr
    _ = ENNReal.ofReal C := by
        rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add zero_le_two (by positivity),
          ← ENNReal.ofReal_add (sub_nonneg.2 (Real.one_le_exp (sq_nonneg _))) (by positivity)]
        congr 1; dsimp only [C]; ring

/-- Zero-density witness for `Real.lintegral_exp_adams_kernel_le`. -/
theorem lintegral_exp_adams_kernel_zero (B : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((Real.exp ((∫ s in Ioi (0 : ℝ),
        adamsExpKernel B (t - s) * (0 : ℝ)) ^ 2) - 1) * Real.exp (-t)) = 0 := by simp

/-- Strictly positive witness for `Real.lintegral_exp_adams_kernel_le` using the unit-norm
indicator `φ = 1_{(0, 1)}`. -/
theorem lintegral_exp_adams_kernel_indicator_Ioo_pos {B : ℝ} (_hB : 0 ≤ B) :
    let φ : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (φ s ^ 2)) ≤ 1 ∧
      0 < ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((Real.exp ((∫ s in Ioi (0 : ℝ),
          adamsExpKernel B (t - s) * φ s) ^ 2) - 1) * Real.exp (-t)) := by
  intro φ; refine ⟨?_, ?_⟩
  · have heq : EqOn (fun s : ℝ ↦ ENNReal.ofReal (φ s ^ 2))
        ((Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ≥0∞)) (Ioi 0) := by
      intro s _; by_cases hs : s ∈ Ioo (0 : ℝ) 1 <;> simp [φ, hs]
    rw [setLIntegral_congr_fun measurableSet_Ioi heq, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self,
      setLIntegral_const, Real.volume_Ioo]
    simp
  · refine lt_of_lt_of_le ?_
      (lintegral_mono_set (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one) :
        Ioo (1 : ℝ) 2 ⊆ Ioi 0))
    have hlow : ∀ t ∈ Ioo (1 : ℝ) 2, ENNReal.ofReal ((Real.exp 1 - 1) * Real.exp (-2)) ≤
        ENNReal.ofReal ((Real.exp ((∫ s in Ioi (0 : ℝ),
          adamsExpKernel B (t - s) * φ s) ^ 2) - 1) * Real.exp (-t)) := by
      intro t ht
      have hconv_eq : ∫ s in Ioi (0 : ℝ), adamsExpKernel B (t - s) * φ s = 1 := by
        have heq_s : EqOn (fun s : ℝ ↦ adamsExpKernel B (t - s) * φ s)
            ((Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)) (Ioi 0) := by
          intro s _; by_cases hs : s ∈ Ioo (0 : ℝ) 1
          · have hts : 0 ≤ t - s := by linarith [ht.1, hs.2]
            simp [φ, hs, hts]
          · simp [φ, hs]
        rw [setIntegral_congr_fun measurableSet_Ioi heq_s, integral_indicator measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Ioi_self,
          setIntegral_const]
        simp [Measure.real, Real.volume_Ioo]
      rw [hconv_eq, one_pow]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [ht.2])) (sub_nonneg.2 (Real.one_le_exp zero_le_one)))
    calc 0 < ENNReal.ofReal ((Real.exp 1 - 1) * Real.exp (-2)) * volume (Ioo (1 : ℝ) 2) := by
          rw [Real.volume_Ioo, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, mul_one,
            ENNReal.ofReal_pos]
          have : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
          have : 0 < Real.exp (-2) := Real.exp_pos _; positivity
      _ = ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal ((Real.exp 1 - 1) * Real.exp (-2)) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ t in Ioo (1 : ℝ) 2, ENNReal.ofReal ((Real.exp ((∫ s in Ioi (0 : ℝ),
            adamsExpKernel B (t - s) * φ s) ^ 2) - 1) * Real.exp (-t)) :=
          setLIntegral_mono' measurableSet_Ioo hlow

end AdamsExp

end Real

end
