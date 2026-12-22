module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.ODE.QuasiFejer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Integrating-Factor Limit Lemma for Damped Second-Order Differential Inequalities

Scalar Lyapunov functions (such as squared anchor distances `w(t) = (1 / 2) * ‖x(t) - x*‖ ^ 2`)
along damped second-order dynamical systems satisfy linear second-order differential inequalities
`p(t) * w''(t) + q(t) * w'(t) ≤ k(t)` on `[t₀, ∞)`.

This module establishes integrability of the positive part `t ↦ max (deriv w t) 0` and existence of
a finite real limit `lim_{t → ∞} w t` under standard Lean axioms for locally absolutely continuous
(and `C²`) solutions via integrating factors, Tonelli's theorem, and continuous-time quasi-Fejér
monotonicity (`PaperLib.Analysis.ODE.QuasiFejer`), concluding with positive exponential and
unbounded-below sharpness witnesses.

## Main declarations

* `ODE.integrableOn_posPart_deriv_and_exists_tendsto_of_damped_second_order`
* `ODE.integrableOn_posPart_deriv_and_exists_tendsto_of_contDiffOn_two`
* `ODE.damped_second_order_exp_neg_witness`
* `ODE.damped_second_order_unbounded_below_counterexample`

## References

* Szilárd Csaba László, *On the strong convergence of the trajectories of a Tikhonov regularized
  second order dynamical system with asymptotically vanishing damping*, arXiv:2202.08980 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ODE

section DampedSecondOrder

private lemma intervalIntegrable_of_locallyIntegrableOn {f : ℝ → ℝ} {t₀ a b : ℝ}
    (hf : LocallyIntegrableOn f (Ici t₀) volume) (ha : t₀ ≤ a) (hab : a ≤ b) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (hf.integrableOn_compact_subset (fun _ hs ↦ ha.trans hs.1) isCompact_Icc)

private lemma continuousOn_Ici_of_forall_Icc {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ b, t₀ ≤ b → ContinuousOn f (Icc t₀ b)) :
    ContinuousOn f (Ici t₀) := fun t ht ↦ by
  have hmem : Icc t₀ (t + 1) ∈ 𝓝[Ici t₀] t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))]
      with u hu₁ hu₂
    exact ⟨hu₁, hu₂.le⟩
  exact ((hf (t + 1) (by linarith [mem_Ici.mp ht])).continuousWithinAt
    ⟨ht, le_add_of_nonneg_right zero_le_one⟩).mono_of_mem_nhdsWithin hmem

private lemma setLIntegral_indicator_subset {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hst : t ⊆ s) (f g : ℝ → ℝ≥0∞)
    (hfg : ∀ x ∈ s, f x = t.indicator g x) :
    (∫⁻ x, f x ∂volume.restrict s) = ∫⁻ x in t, g x := by
  have h1 : (∫⁻ x, f x ∂volume.restrict s) = ∫⁻ x, t.indicator g x ∂volume.restrict s :=
    setLIntegral_congr_fun hs hfg
  rw [h1, lintegral_indicator ht, Measure.restrict_restrict ht, inter_eq_self_of_subset_left hst]

private lemma posPart_derivWithin_le_of_damped_second_order {t₀ T : ℝ} {w p q k : ℝ → ℝ}
    (hdw_ac : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval (derivWithin w (Ici t₀)) a b)
    (hp_pos : ∀ t ≥ t₀, 0 < p t)
    (hk_nn : ∀ t ≥ t₀, 0 ≤ k t)
    (hqp_loc : LocallyIntegrableOn (fun s ↦ q s / p s) (Ici t₀) volume)
    (hkp_loc : LocallyIntegrableOn (fun s ↦ k s / p s) (Ici t₀) volume)
    (hdiff : ∀ᵐ t ∂volume.restrict (Ioi t₀),
      p t * deriv (derivWithin w (Ici t₀)) t + q t * derivWithin w (Ici t₀) t ≤ k t)
    (hT : t₀ ≤ T) :
    max (derivWithin w (Ici t₀) T) 0 ≤
      |derivWithin w (Ici t₀) t₀| * (Real.exp (∫ s in t₀..T, q s / p s))⁻¹ +
        (Real.exp (∫ s in t₀..T, q s / p s))⁻¹ *
          ∫ t in Ioo t₀ T, (Real.exp (∫ s in t₀..t, q s / p s) / p t) * k t := by
  let r : ℝ → ℝ := fun s ↦ q s / p s
  let I : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, r s
  let E : ℝ → ℝ := fun t ↦ Real.exp (I t)
  let v : ℝ → ℝ := derivWithin w (Ici t₀)
  let B : ℝ → ℝ := fun t ↦ (E t / p t) * k t
  have hr_int : IntervalIntegrable r volume t₀ T :=
    intervalIntegrable_of_locallyIntegrableOn hqp_loc le_rfl hT
  have hkp_int : IntervalIntegrable (fun s ↦ k s / p s) volume t₀ T :=
    intervalIntegrable_of_locallyIntegrableOn hkp_loc le_rfl hT
  have hI_ac : AbsolutelyContinuousOnInterval I t₀ T :=
    hr_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval E t₀ T :=
    hI_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hv_ac : AbsolutelyContinuousOnInterval v t₀ T := hdw_ac t₀ T le_rfl hT
  have hEv_ac : AbsolutelyContinuousOnInterval (fun t ↦ E t * v t) t₀ T := hE_ac.fun_mul hv_ac
  have hB_int : IntervalIntegrable B volume t₀ T := by
    have heq : B = fun t ↦ E t * (k t / p t) := by ext t; dsimp [B]; ring
    rw [heq]
    exact hkp_int.continuousOn_mul hE_ac.continuousOn
  have hae_Ioc : ∀ᵐ t ∂volume.restrict (Ioc t₀ T), deriv (fun u ↦ E u * v u) t ≤ B t := by
    have hdiff_Ioc : ∀ᵐ t ∂volume.restrict (Ioc t₀ T),
        p t * deriv v t + q t * v t ≤ k t :=
      ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) hdiff
    have hI_der : ∀ᵐ t ∂volume.restrict (Ioc t₀ T), HasDerivAt I (r t) t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hr_int.ae_hasDerivAt_integral] with t ht ht_mem
      exact ht (uIcc_of_le hT ▸ Ioc_subset_Icc_self ht_mem) t₀ left_mem_uIcc
    have hv_der : ∀ᵐ t ∂volume.restrict (Ioc t₀ T), DifferentiableAt ℝ v t := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hv_ac.ae_differentiableAt] with t ht ht_mem
      exact ht (uIcc_of_le hT ▸ Ioc_subset_Icc_self ht_mem)
    filter_upwards [hdiff_Ioc, hI_der, hv_der, ae_restrict_mem measurableSet_Ioc]
      with t hle hId hvd ht_mem
    have hp_t : 0 < p t := hp_pos t ht_mem.1.le
    have hEd : HasDerivAt E (E t * r t) t := hId.exp
    have hprod : HasDerivAt (fun u ↦ E u * v u) (E t * r t * v t + E t * deriv v t) t :=
      hEd.fun_mul hvd.hasDerivAt
    rw [hprod.deriv]
    have hdiv : deriv v t + r t * v t ≤ k t / p t := by
      dsimp [r]
      rw [div_mul_eq_mul_div, ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hp_t]
      linarith
    calc E t * r t * v t + E t * deriv v t
      _ = E t * (deriv v t + r t * v t) := by ring
      _ ≤ E t * (k t / p t) := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
      _ = B t := by dsimp [B]; ring
  have hint_le : ∫ t in t₀..T, deriv (fun u ↦ E u * v u) t ≤ ∫ t in t₀..T, B t := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    exact setIntegral_mono_ae_restrict hEv_ac.intervalIntegrable_deriv.1 hB_int.1 hae_Ioc
  have hEt₀ : E t₀ = 1 := by simp [E, I]
  rw [hEv_ac.integral_deriv_eq_sub, hEt₀, one_mul, intervalIntegral.integral_of_le hT,
    integral_Ioc_eq_integral_Ioo] at hint_le
  have hET_inv_pos : 0 < (E T)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  have hvT_le : v T ≤ |v t₀| * (E T)⁻¹ + (E T)⁻¹ * ∫ t in Ioo t₀ T, B t := by
    have h1 : E T * v T ≤ |v t₀| + ∫ t in Ioo t₀ T, B t := by
      linarith [le_abs_self (v t₀)]
    have h2 := mul_le_mul_of_nonneg_left h1 hET_inv_pos.le
    have hcancel : (E T)⁻¹ * (E T * v T) = v T := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    linarith
  have hB_nonneg : ∀ t ∈ Ioo t₀ T, 0 ≤ B t := fun t ht ↦
    mul_nonneg (div_nonneg (Real.exp_pos _).le (hp_pos t ht.1.le).le) (hk_nn t ht.1.le)
  have hint_nn : 0 ≤ ∫ t in Ioo t₀ T, B t :=
    setIntegral_nonneg measurableSet_Ioo hB_nonneg
  have hrhs_nn : 0 ≤ |v t₀| * (E T)⁻¹ + (E T)⁻¹ * ∫ t in Ioo t₀ T, B t :=
    add_nonneg (mul_nonneg (abs_nonneg _) hET_inv_pos.le) (mul_nonneg hET_inv_pos.le hint_nn)
  exact max_le hvT_le hrhs_nn

/-- **Damped second-order differential inequality limit lemma (locally AC form).**
Let `w : ℝ → ℝ` be locally absolutely continuous and bounded below on `[t₀, ∞)` with locally
absolutely continuous right-ray derivative `v := derivWithin w (Set.Ici t₀)` on `[t₀, ∞)`. Suppose
`p > 0` and `k ≥ 0` on `[t₀, ∞)`, `q / p` and `k / p` are locally integrable on `[t₀, ∞)`, both
`t ↦ (exp (∫_{t₀}^t q / p))⁻¹` and the integrated forcing kernel
`t ↦ (∫_{T > t} (exp (∫_{t₀}^T q / p))⁻¹) * (exp (∫_{t₀}^t q / p) / p t) * k t` are integrable on
`[t₀, ∞)`, and `p t * v' t + q t * v t ≤ k t` for almost every `t > t₀`. Then
`t ↦ max (deriv w t) 0` is integrable on `[t₀, ∞)` and `w t` converges to a finite real limit as
`t → ∞`. -/
theorem integrableOn_posPart_deriv_and_exists_tendsto_of_damped_second_order
    {t₀ : ℝ} {w p q k : ℝ → ℝ}
    (hw_ac : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval w a b)
    (hw_bdd : BddBelow (w '' Set.Ici t₀))
    (hdw_ac : ∀ a b, t₀ ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval (derivWithin w (Set.Ici t₀)) a b)
    (hp_pos : ∀ t ≥ t₀, 0 < p t)
    (hk_nn : ∀ t ≥ t₀, 0 ≤ k t)
    (hqp_loc : LocallyIntegrableOn (fun s ↦ q s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hkp_loc : LocallyIntegrableOn (fun s ↦ k s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hexp_int : IntegrableOn (fun t ↦ (Real.exp (∫ s in t₀..t, q s / p s))⁻¹)
      (Set.Ici t₀) MeasureTheory.volume)
    (hker_int : IntegrableOn
      (fun t ↦ (∫ T in Set.Ioi t, (Real.exp (∫ s in t₀..T, q s / p s))⁻¹) *
        (Real.exp (∫ s in t₀..t, q s / p s) / p t) * k t)
      (Set.Ici t₀) MeasureTheory.volume)
    (hdiff : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioi t₀),
      p t * deriv (derivWithin w (Set.Ici t₀)) t + q t * derivWithin w (Set.Ici t₀) t ≤ k t) :
    IntegrableOn (fun t ↦ max (deriv w t) 0) (Set.Ici t₀) MeasureTheory.volume ∧
      ∃ L : ℝ, Filter.Tendsto w Filter.atTop (nhds L) := by
  let E : ℝ → ℝ := fun t ↦ Real.exp (∫ s in t₀..t, q s / p s)
  let A : ℝ → ℝ := fun t ↦ (E t)⁻¹
  let B : ℝ → ℝ := fun t ↦ (E t / p t) * k t
  let v : ℝ → ℝ := derivWithin w (Ici t₀)
  let μ : Measure ℝ := volume.restrict (Ioi t₀)
  have hE_cont : ContinuousOn E (Ici t₀) :=
    continuousOn_Ici_of_forall_Icc fun b hb ↦ by
      have hr := intervalIntegrable_of_locallyIntegrableOn hqp_loc le_rfl hb
      have hI := hr.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
      exact uIcc_of_le hb ▸
        (hI.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt).continuousOn
  have hv_cont : ContinuousOn v (Ici t₀) :=
    continuousOn_Ici_of_forall_Icc fun b hb ↦ uIcc_of_le hb ▸ (hdw_ac t₀ b le_rfl hb).continuousOn
  have hA_int_Ioi : IntegrableOn A (Ioi t₀) volume := hexp_int.mono_set Ioi_subset_Ici_self
  have hker_int_Ioi : IntegrableOn (fun t ↦ (∫ T in Ioi t, A T) * B t) (Ioi t₀) volume := by
    refine (hker_int.mono_set Ioi_subset_Ici_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp [A, B, E]; ring
  have hB_meas : AEMeasurable (fun t ↦ ENNReal.ofReal (B t)) μ := by
    have hE_m : AEStronglyMeasurable E μ :=
      (hE_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    have hkp_m : AEStronglyMeasurable (fun t ↦ k t / p t) μ :=
      hkp_loc.aestronglyMeasurable.mono_measure (Measure.restrict_mono Ioi_subset_Ici_self le_rfl)
    have hB_eq : B = fun t ↦ E t * (k t / p t) := by ext t; dsimp [B]; ring
    rw [hB_eq]
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hE_m.mul hkp_m).aemeasurable
  have hA_meas : AEMeasurable (fun T ↦ ENNReal.ofReal (A T)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hA_int_Ioi.aestronglyMeasurable.aemeasurable
  let K : ℝ → ℝ → ℝ≥0∞ := fun t T ↦
    ({z : ℝ × ℝ | z.1 < z.2}).indicator
      (fun z ↦ ENNReal.ofReal (B z.1) * ENNReal.ofReal (A z.2)) (t, T)
  have hK_meas : AEMeasurable (Function.uncurry K) (μ.prod μ) := by
    have hprod : AEMeasurable (fun z : ℝ × ℝ ↦
        ENNReal.ofReal (B z.1) * ENNReal.ofReal (A z.2)) (μ.prod μ) :=
      (hB_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
        (hA_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact hprod.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hB_int_Ioo (T : ℝ) (hT : t₀ < T) : IntegrableOn B (Ioo t₀ T) volume := by
    have hkp_int : IntervalIntegrable (fun s ↦ k s / p s) volume t₀ T :=
      intervalIntegrable_of_locallyIntegrableOn hkp_loc le_rfl hT.le
    have hprod : IntervalIntegrable (fun t ↦ E t * (k t / p t)) volume t₀ T :=
      hkp_int.continuousOn_mul
        (uIcc_of_le hT.le ▸ hE_cont.mono fun (_ : ℝ) (hs : _ ∈ Icc t₀ T) ↦ hs.1)
    have heq : B = fun t ↦ E t * (k t / p t) := by ext t; dsimp [B]; ring
    rw [heq]
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hprod).mono_set
      Ioo_subset_Icc_self
  have hB_nn (t : ℝ) (ht : t₀ ≤ t) : 0 ≤ B t :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le (hp_pos t ht).le) (hk_nn t ht)
  have htonelli_lhs : (∫⁻ T, ENNReal.ofReal (A T * ∫ t in Ioo t₀ T, B t) ∂μ) =
      ∫⁻ T, (∫⁻ t, K t T ∂μ) ∂μ := by
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun T hT ↦ ?_)
    have hint_nn : 0 ≤ ∫ t in Ioo t₀ T, B t :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦ hB_nn t ht.1.le
    have hofReal_int : ENNReal.ofReal (∫ t in Ioo t₀ T, B t) =
        ∫⁻ t in Ioo t₀ T, ENNReal.ofReal (B t) :=
      ofReal_integral_eq_lintegral_ofReal (hB_int_Ioo T hT)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hB_nn t ht.1.le)
    have hind_eq : (∫⁻ t, K t T ∂μ) =
        ∫⁻ t in Ioo t₀ T, ENNReal.ofReal (B t) * ENNReal.ofReal (A T) := by
      refine setLIntegral_indicator_subset measurableSet_Ioi measurableSet_Ioo
        Ioo_subset_Ioi_self (fun t ↦ K t T) _ fun t ht ↦ ?_
      by_cases htT : t < T
      · have hmem : t ∈ Ioo t₀ T := ⟨ht, htT⟩
        simp [K, hmem, htT]
      · have hnmem : t ∉ Ioo t₀ T := fun h ↦ htT h.2
        simp [K, hnmem, htT]
    dsimp only
    rw [hind_eq, lintegral_mul_const'' _ (hB_meas.mono_measure
      (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)), ← hofReal_int,
      ← ENNReal.ofReal_mul hint_nn, mul_comm]
  have htonelli_rhs : (∫⁻ t, (∫⁻ T, K t T ∂μ) ∂μ) =
      ∫⁻ t, ENNReal.ofReal ((∫ T in Ioi t, A T) * B t) ∂μ := by
    refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have hA_Ioi_t : IntegrableOn A (Ioi t) volume :=
      hexp_int.mono_set fun T hT ↦ ht.le.trans hT.le
    have hofReal_J : ENNReal.ofReal (∫ T in Ioi t, A T) =
        ∫⁻ T in Ioi t, ENNReal.ofReal (A T) :=
      ofReal_integral_eq_lintegral_ofReal hA_Ioi_t
        (Eventually.of_forall fun _ ↦ (inv_pos.mpr (Real.exp_pos _)).le)
    have hind_eq : (∫⁻ T, K t T ∂μ) =
        ∫⁻ T in Ioi t, ENNReal.ofReal (B t) * ENNReal.ofReal (A T) := by
      refine setLIntegral_indicator_subset measurableSet_Ioi measurableSet_Ioi
        (Ioi_subset_Ioi ht.le) (fun T ↦ K t T) _ fun T _ ↦ ?_
      by_cases htT : t < T <;> simp [K, mem_Ioi, htT]
    dsimp only
    rw [hind_eq, lintegral_const_mul'' _ (hA_meas.mono_measure
      (Measure.restrict_mono (Ioi_subset_Ioi ht.le) le_rfl)), ← hofReal_J,
      ← ENNReal.ofReal_mul (hB_nn t ht.le), mul_comm]
  have hofReal_le_enorm (x : ℝ) : ENNReal.ofReal x ≤ ‖x‖ₑ :=
    (ENNReal.ofReal_le_ofReal (Real.le_norm_self x)).trans_eq (ofReal_norm x)
  have hterm2_lt : (∫⁻ T, ENNReal.ofReal (A T * ∫ t in Ioo t₀ T, B t) ∂μ) < ⊤ := by
    rw [htonelli_lhs, ← lintegral_lintegral_swap hK_meas, htonelli_rhs]
    exact lt_of_le_of_lt (lintegral_mono fun t ↦ hofReal_le_enorm _) hker_int_Ioi.hasFiniteIntegral
  have hterm1_lt : (∫⁻ T, ENNReal.ofReal (|v t₀| * A T) ∂μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun T ↦ hofReal_le_enorm _)
      (hA_int_Ioi.const_mul |v t₀|).hasFiniteIntegral
  have hv_pos_int_Ioi : IntegrableOn (fun T ↦ max (v T) 0) (Ioi t₀) volume := by
    have hmeas : AEStronglyMeasurable (fun T ↦ max (v T) 0) μ :=
      ((hv_cont.mono Ioi_subset_Ici_self).sup continuousOn_const).aestronglyMeasurable
        measurableSet_Ioi
    refine ⟨hmeas, ?_⟩
    have hbound : (∫⁻ T, ‖max (v T) 0‖ₑ ∂μ) ≤
        ∫⁻ T, (ENNReal.ofReal (|v t₀| * A T) +
          ENNReal.ofReal (A T * ∫ t in Ioo t₀ T, B t)) ∂μ := by
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun T hT ↦ ?_)
      rw [Real.eNorm_eq_ofReal (le_max_right _ _)]
      have hle := posPart_derivWithin_le_of_damped_second_order hdw_ac hp_pos hk_nn hqp_loc
        hkp_loc hdiff hT.le
      have h1_nn : 0 ≤ |v t₀| * A T := mul_nonneg (abs_nonneg _) (inv_pos.mpr (Real.exp_pos _)).le
      have h2_nn : 0 ≤ A T * ∫ t in Ioo t₀ T, B t :=
        mul_nonneg (inv_pos.mpr (Real.exp_pos _)).le
          (setIntegral_nonneg measurableSet_Ioo fun t ht ↦ hB_nn t ht.1.le)
      rw [← ENNReal.ofReal_add h1_nn h2_nn]
      exact ENNReal.ofReal_le_ofReal hle
    have h1_m : AEMeasurable (fun T ↦ ENNReal.ofReal (|v t₀| * A T)) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hA_int_Ioi.const_mul |v t₀|).aestronglyMeasurable.aemeasurable
    refine lt_of_le_of_lt hbound ?_
    rw [lintegral_add_left' h1_m]
    exact ENNReal.add_lt_top.mpr ⟨hterm1_lt, hterm2_lt⟩
  have hpos_int : IntegrableOn (fun t ↦ max (deriv w t) 0) (Ici t₀) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hv_pos_int_Ioi.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    dsimp [v]
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  refine ⟨hpos_int, exists_tendsto_of_ae_deriv_le_integrableOn hw_ac hw_bdd hpos_int ?_⟩
  exact Eventually.of_forall fun t ↦ le_max_left (deriv w t) 0

/-- **Damped second-order differential inequality limit lemma (`C²` specialization).**
If `w : ℝ → ℝ` is `C²` and bounded below on `[t₀, ∞)`, `p > 0` and `k ≥ 0` on `[t₀, ∞)`, `q / p`
and `k / p` are locally integrable on `[t₀, ∞)`, both `t ↦ (exp (∫_{t₀}^t q / p))⁻¹` and
`t ↦ (∫_{T > t} (exp (∫_{t₀}^T q / p))⁻¹) * (exp (∫_{t₀}^t q / p) / p t) * k t` are integrable on
`[t₀, ∞)`, and `p t * deriv (deriv w) t + q t * deriv w t ≤ k t` for all `t > t₀`, then
`t ↦ max (deriv w t) 0` is integrable on `[t₀, ∞)` and `w t` converges to a finite real limit as
`t → ∞`. -/
theorem integrableOn_posPart_deriv_and_exists_tendsto_of_contDiffOn_two
    {t₀ : ℝ} {w p q k : ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (Set.Ici t₀))
    (hw_bdd : BddBelow (w '' Set.Ici t₀))
    (hp_pos : ∀ t ≥ t₀, 0 < p t)
    (hk_nn : ∀ t ≥ t₀, 0 ≤ k t)
    (hqp_loc : LocallyIntegrableOn (fun s ↦ q s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hkp_loc : LocallyIntegrableOn (fun s ↦ k s / p s) (Set.Ici t₀) MeasureTheory.volume)
    (hexp_int : IntegrableOn (fun t ↦ (Real.exp (∫ s in t₀..t, q s / p s))⁻¹)
      (Set.Ici t₀) MeasureTheory.volume)
    (hker_int : IntegrableOn
      (fun t ↦ (∫ T in Set.Ioi t, (Real.exp (∫ s in t₀..T, q s / p s))⁻¹) *
        (Real.exp (∫ s in t₀..t, q s / p s) / p t) * k t)
      (Set.Ici t₀) MeasureTheory.volume)
    (hdiff : ∀ t > t₀, p t * deriv (deriv w) t + q t * deriv w t ≤ k t) :
    IntegrableOn (fun t ↦ max (deriv w t) 0) (Set.Ici t₀) MeasureTheory.volume ∧
      ∃ L : ℝ, Filter.Tendsto w Filter.atTop (nhds L) := by
  have hw_c1 : ContDiffOn ℝ 1 w (Ici t₀) := hw.of_le (by norm_num)
  have hdw_c1 : ContDiffOn ℝ 1 (derivWithin w (Ici t₀)) (Ici t₀) :=
    hw.derivWithin (uniqueDiffOn_Ici t₀) (by norm_num)
  have hw_ac : ∀ a b, t₀ ≤ a → a ≤ b → AbsolutelyContinuousOnInterval w a b := fun a b ha hab ↦
    (TauCeti.IsPiecewiseC1On.of_contDiffOn
      (hw_c1.mono fun _ hs ↦ ha.trans (uIcc_of_le hab ▸ hs).1)).absolutelyContinuousOnInterval
  have hdw_ac : ∀ a b, t₀ ≤ a → a ≤ b →
      AbsolutelyContinuousOnInterval (derivWithin w (Ici t₀)) a b := fun a b ha hab ↦
    (TauCeti.IsPiecewiseC1On.of_contDiffOn
      (hdw_c1.mono fun _ hs ↦ ha.trans (uIcc_of_le hab ▸ hs).1)).absolutelyContinuousOnInterval
  have hae : ∀ᵐ t ∂volume.restrict (Ioi t₀),
      p t * deriv (derivWithin w (Ici t₀)) t + q t * derivWithin w (Ici t₀) t ≤ k t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hev : derivWithin w (Ici t₀) =ᶠ[𝓝 t] deriv w :=
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun u hu ↦
        derivWithin_of_mem_nhds (Ici_mem_nhds hu)
    rw [hev.deriv_eq, derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hdiff t ht
  exact integrableOn_posPart_deriv_and_exists_tendsto_of_damped_second_order
    hw_ac hw_bdd hdw_ac hp_pos hk_nn hqp_loc hkp_loc hexp_int hker_int hae

end DampedSecondOrder

section Witnesses

/-- Concrete `C²` witness for `ODE.integrableOn_posPart_deriv_and_exists_tendsto_of_contDiffOn_two`
on `[1, ∞)` with `w t = Real.exp (-t)`, `p = 1`, `q = 1`, and `k = 0`. -/
theorem damped_second_order_exp_neg_witness :
    let w : ℝ → ℝ := fun t ↦ Real.exp (-t)
    ContDiffOn ℝ 2 w (Ici 1) ∧
      BddBelow (w '' Ici 1) ∧
      IntegrableOn (fun t ↦ (Real.exp (∫ _ in (1 : ℝ)..t, (1 : ℝ) / 1))⁻¹) (Ici 1) volume ∧
      (∀ t > (1 : ℝ), 1 * deriv (deriv w) t + 1 * deriv w t ≤ 0) ∧
      IntegrableOn (fun t ↦ max (deriv w t) 0) (Ici 1) volume ∧
      ∃ L : ℝ, Tendsto w atTop (𝓝 L) := by
  intro w
  have hw : ContDiffOn ℝ 2 w (Ici 1) := (Real.contDiff_exp.comp contDiff_neg).contDiffOn
  have hw_bdd : BddBelow (w '' Ici 1) := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact (Real.exp_pos _).le⟩
  have hd1 : deriv w = fun t ↦ -Real.exp (-t) := by
    ext t
    have h : HasDerivAt w (-Real.exp (-t)) t := by
      simpa [w] using (hasDerivAt_id t).fun_neg.exp
    exact h.deriv
  have hd2 : deriv (deriv w) = fun t ↦ Real.exp (-t) := by
    rw [hd1]; ext t
    have h : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).fun_neg.exp).fun_neg
    exact h.deriv
  have hdiff : ∀ t > (1 : ℝ), 1 * deriv (deriv w) t + 1 * deriv w t ≤ 0 := fun t _ ↦ by
    rw [hd2, hd1]; linarith
  have hexp_int : IntegrableOn (fun t ↦ (Real.exp (∫ _ in (1 : ℝ)..t, (1 : ℝ) / 1))⁻¹)
      (Ici 1) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hbase : IntegrableOn (fun t : ℝ ↦ Real.exp 1 * Real.exp (-1 * t)) (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).const_mul (Real.exp 1)
    refine hbase.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [div_one, intervalIntegral.integral_const, smul_eq_mul, mul_one, ← Real.exp_neg,
      ← Real.exp_add]
    congr 1; ring
  have hker_int : IntegrableOn
      (fun t ↦ (∫ T in Ioi t, (Real.exp (∫ _ in (1 : ℝ)..T, (1 : ℝ) / 1))⁻¹) *
        (Real.exp (∫ _ in (1 : ℝ)..t, (1 : ℝ) / 1) / 1) * (0 : ℝ)) (Ici 1) volume := by
    simp only [mul_zero]
    exact integrableOn_zero
  have hmain := integrableOn_posPart_deriv_and_exists_tendsto_of_contDiffOn_two
    hw hw_bdd (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ le_rfl)
    ((locallyIntegrable_const _).locallyIntegrableOn _)
    ((locallyIntegrable_const _).locallyIntegrableOn _) hexp_int hker_int hdiff
  exact ⟨hw, hw_bdd, hexp_int, hdiff, hmain.1, hmain.2⟩

/-- Sharpness witness for `hw_bdd` in
`ODE.integrableOn_posPart_deriv_and_exists_tendsto_of_contDiffOn_two`: on `[1, ∞)`, `w t = -t` with
`p = 1`, `q = 1`, `k = 0` is `C²` and satisfies `w'' t + w' t = -1 ≤ 0` and integrability of
`max (deriv w t) 0 = 0`, yet fails to be bounded below and has no finite limit as `t → ∞`. -/
theorem damped_second_order_unbounded_below_counterexample :
    let w : ℝ → ℝ := fun t ↦ -t
    ContDiffOn ℝ 2 w (Ici 1) ∧
      (∀ t > (1 : ℝ), 1 * deriv (deriv w) t + 1 * deriv w t ≤ 0) ∧
      IntegrableOn (fun t ↦ max (deriv w t) 0) (Ici 1) volume ∧
      ¬ BddBelow (w '' Ici 1) ∧
      ¬ ∃ L : ℝ, Tendsto w atTop (𝓝 L) := by
  intro w
  have hw : ContDiffOn ℝ 2 w (Ici 1) := contDiff_neg.contDiffOn
  have hd1 : deriv w = fun _ ↦ (-1 : ℝ) := by
    ext t; exact (hasDerivAt_id t).fun_neg.deriv
  have hd2 : deriv (deriv w) = fun _ ↦ (0 : ℝ) := by
    rw [hd1]; ext t; exact (hasDerivAt_const t (-1 : ℝ)).deriv
  have hpos : IntegrableOn (fun t ↦ max (deriv w t) 0) (Ici 1) volume := by
    rw [hd1]
    have heq : (fun _ : ℝ ↦ max (-1 : ℝ) 0) = fun _ ↦ (0 : ℝ) := by ext; norm_num
    rw [heq]
    exact integrableOn_zero
  have hnbdd : ¬ BddBelow (w '' Ici 1) := by
    rintro ⟨m, hm⟩
    have hmem : w (max 1 (1 - m)) ∈ w '' Ici 1 := ⟨max 1 (1 - m), le_max_left _ _, rfl⟩
    have hle := hm hmem
    dsimp [w] at hle
    linarith [le_max_right (1 : ℝ) (1 - m)]
  have hnlim : ¬ ∃ L : ℝ, Tendsto w atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have hbot : Tendsto w atTop atBot := tendsto_neg_atTop_atBot
    exact not_tendsto_nhds_of_tendsto_atBot hbot L hL
  exact ⟨hw, fun t _ ↦ by rw [hd2, hd1]; norm_num, hpos, hnbdd, hnlim⟩

end Witnesses

end ODE
