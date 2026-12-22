module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Prestarlike.DiscMultiplier
import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import PaperLib.Analysis.UnivalentFunctions.Convexity
import PaperLib.Analysis.UnivalentFunctions.DifferentialSubordinationExtra
import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Hallenbeck–Ruscheweyh Linear Differential Subordination

Develops the Hallenbeck–Ruscheweyh integral-series transform and linear differential
subordination theory on `Metric.ball (0 : ℂ) 1`:

1. **Transform definition and analytic representations**: series definition
   `Complex.hallenbeckRuscheweyhTransform`, formal power series and holomorphicity on
   `Metric.ball (0 : ℂ) 1` for `0 ≤ μ.re`, `μ ≠ 0`, first-order linear ODE
   `q(z) + μ⁻¹ z q'(z) = h(z)`, Euler integral representation for `0 < μ.re`, and positive
   real-axis integral form.
2. **Univalence and convexity preservation**: via Hadamard convolution with the convex kernel
   `∑_{n ≥ 1} ((μ + 1) / (μ + n)) z^n`, `Complex.hallenbeckRuscheweyhTransform μ h` is injective
   and has real-convex image whenever `h` is convex univalent and `0 ≤ μ.re`, `μ ≠ 0`.
3. **Hallenbeck–Ruscheweyh linear differential subordination and best dominance**: for convex
   univalent `h` and `0 ≤ μ.re`, `μ ≠ 0`, `φ(z) + μ⁻¹ z φ'(z) ≺ h` implies
   `φ ≺ hallenbeckRuscheweyhTransform μ h ≺ h`, and `hallenbeckRuscheweyhTransform μ h` is the
   best dominant.

All results are proved under standard Lean axioms.

## Main declarations

- `Complex.hallenbeckRuscheweyhTransform`, `Complex.hallenbeckRuscheweyhTransform_def`,
  `Complex.hallenbeckRuscheweyhTransform_apply`, `Complex.hallenbeckRuscheweyhTransform_zero`.
- `Complex.hasFPowerSeriesOnBall_hallenbeckRuscheweyhTransform`,
  `Complex.hasSum_hallenbeckRuscheweyhTransform`,
  `Complex.differentiableOn_hallenbeckRuscheweyhTransform`,
  `Complex.taylorCoeffZero_hallenbeckRuscheweyhTransform`,
  `Complex.hallenbeckRuscheweyhTransform_add_inv_mul_deriv`,
  `Complex.hallenbeckRuscheweyhTransform_eq_integral`,
  `Complex.hallenbeckRuscheweyhTransform_ofReal_pos`.
- `Complex.injOn_hallenbeckRuscheweyhTransform`,
  `Complex.convex_image_hallenbeckRuscheweyhTransform`.
- `Complex.hallenbeckRuscheweyh_subordination`, `Complex.hallenbeckRuscheweyh_bestDominant`.
- Witnesses: `Complex.hallenbeckRuscheweyhTransform_one_add_half_id`,
  `Complex.not_isSubordinate_add_two_mul_of_neg_one`.

## References

* Asena Cetinkaya, Sahsene Altinkaya, *Briot-Bouquet differential subordinations of analytic
  functions involving the Mittag-Leffler function defined in Cardioid domain*, arXiv:2510.23560
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal

namespace Complex

/-! ### Private analytic and geometric helpers -/

private lemma combo_mem_open_convex_of_mem_closure {U : Set ℂ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {u w : ℂ} (hu : u ∈ closure U) (hw : w ∈ U)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : (1 - t) • u + t • w ∈ U := by
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt
  · simpa using hw
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open w hw
  have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
  obtain ⟨v, hvU, hvu⟩ := Metric.mem_closure_iff.mp hu _ (by positivity : 0 < t / (1 - t) * δ)
  let w' : ℂ := w + ((1 - t) / t) • (u - v)
  have hw'_mem : w' ∈ U := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, show w' - w = ((1 - t) / t) • (u - v) by simp [w'],
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖u - v‖ < t / (1 - t) * δ := by rwa [dist_eq_norm] at hvu
    calc (1 - t) / t * ‖u - v‖ < (1 - t) / t * (t / (1 - t) * δ) :=
          mul_lt_mul_of_pos_left hnorm (by positivity)
      _ = δ := by field_simp [ht0.ne', h1t.ne']
  have hcomb : (1 - t) • v + t • w' = (1 - t) • u + t • w := by
    simp only [w', Complex.real_smul]; push_cast; field_simp [ht0.ne']; ring
  exact hcomb ▸ hU_conv hvU hw'_mem h1t.le ht0.le (by ring)

private lemma subset_of_open_subset_closure_of_open_convex {U V : Set ℂ} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hU_ne : U.Nonempty) (hV_open : IsOpen V) (hVU : V ⊆ closure U) :
    V ⊆ U := fun x hx ↦ by
  obtain ⟨w, hw⟩ := hU_ne
  by_cases hxw : x = w
  · exact hxw ▸ hw
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV_open x hx
  have hnorm_pos : 0 < ‖x - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxw)
  let t : ℝ := δ / (2 * ‖x - w‖)
  have ht_pos : 0 < t := by positivity
  let y : ℂ := x + t • (x - w)
  have hy_mem : y ∈ closure U := hVU <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, show y - x = t • (x - w) by simp [y], norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    dsimp [t]; field_simp [hnorm_pos.ne']; linarith
  have hcomb : (1 - t / (1 + t)) • y + (t / (1 + t)) • w = x := by
    have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + t ≠ 0)
    simp only [y, Complex.real_smul, ofReal_sub, ofReal_one, ofReal_div, ofReal_add]
    field_simp [h1t]; ring
  exact hcomb ▸ combo_mem_open_convex_of_mem_closure hU_open hU_conv hy_mem hw
    (div_pos ht_pos (by linarith)) ((div_le_one (by linarith)).mpr (by linarith))

private lemma hasDerivAt_normSq_real {u : ℝ → ℂ} {u' : ℂ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s : ℝ ↦ normSq (u s)) (2 * (starRingEnd ℂ (u t) * u').re) t := by
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t hu
  refine (((hre.fun_mul hre).fun_add (him.fun_mul him)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by
      simp [normSq_apply, reCLM_apply, imCLM_apply])).congr_deriv ?_
  simp only [Function.comp_apply, reCLM_apply, imCLM_apply, mul_re, conj_re, conj_im, neg_mul,
    sub_neg_eq_add]; ring

private lemma exists_ball_subset_open_of_closedBall_subset {r : ℝ} (hr : 0 ≤ r) {U : Set ℂ}
    (hU : IsOpen U) (hsub : Metric.closedBall (0 : ℂ) r ⊆ U) :
    ∃ ε > 0, Metric.ball (0 : ℂ) (r + ε) ⊆ U := by
  by_cases hUc : Uᶜ = ∅
  · refine ⟨1, zero_lt_one, fun z _ ↦ ?_⟩
    by_contra hz; exact (Set.eq_empty_iff_forall_notMem.mp hUc z) hz
  obtain ⟨z, hz_cb, hz_min⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMinOn
    ⟨0, mem_closedBall_self hr⟩ (Metric.continuous_infDist_pt Uᶜ).continuousOn
  have hd_pos : 0 < Metric.infDist z Uᶜ :=
    (hU.isClosed_compl.notMem_iff_infDist_pos (Set.ne_empty_iff_nonempty.mp hUc)).mp
      (not_not.mpr (hsub hz_cb))
  refine ⟨Metric.infDist z Uᶜ / 2, half_pos hd_pos, fun w hw ↦ ?_⟩
  by_cases hwr : ‖w‖ ≤ r
  · exact hsub (mem_closedBall_zero_iff.mpr hwr)
  push Not at hwr
  have hw0 : w ≠ 0 := norm_pos_iff.mp (hr.trans_lt hwr)
  let v : ℂ := ((r / ‖w‖ : ℝ) : ℂ) * w
  have hv_cb : v ∈ Metric.closedBall (0 : ℂ) r := by
    rw [mem_closedBall_zero_iff, norm_mul, norm_real,
      Real.norm_of_nonneg (div_nonneg hr (norm_nonneg w)),
      div_mul_cancel₀ _ (norm_pos_iff.mpr hw0).ne']
  have hmin : Metric.infDist z Uᶜ ≤ Metric.infDist v Uᶜ := hz_min hv_cb
  have hdist : dist w v < Metric.infDist v Uᶜ := by
    have hvw : w - v = ((1 - r / ‖w‖ : ℝ) : ℂ) * w := by simp [v]; ring
    rw [dist_eq_norm, hvw, norm_mul, norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one (norm_pos_iff.mpr hw0)).mpr hwr.le)),
      sub_mul, one_mul, div_mul_cancel₀ _ (norm_pos_iff.mpr hw0).ne']
    linarith [hmin, mem_ball_zero_iff.mp hw, hd_pos]
  by_contra hw_not
  have hle := Metric.infDist_le_dist_of_mem (x := v) (y := w) (Set.mem_compl hw_not)
  rw [dist_comm] at hle; linarith

private lemma hasDerivAt_ofReal_cpow_const {u : ℝ} (hu : 0 < u) (s : ℂ) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
  have h1 := (Complex.hasStrictDerivAt_cpow_const (c := s) (x := (u : ℂ))
    (Or.inl (by simpa using hu))).hasDerivAt
  exact (h1.scomp u (hasDerivAt_id' u).ofReal_comp).congr_deriv (by simp [smul_eq_mul])

private lemma tendsto_cpow_zero_right {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun u : ℝ ↦ (u : ℂ) ^ s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hc := (Complex.continuous_ofReal_cpow_const hs).continuousAt (x := (0 : ℝ))
  simpa [Complex.zero_cpow hs_ne] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma intervalIntegrable_cpow_sub_one_mul {s : ℂ} (hs : 0 < s.re) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Set.Icc 0 1)) :
    IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * φ u) volume 0 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hφ.norm).bddAbove
  have hpow : IntervalIntegrable (fun u : ℝ ↦ u ^ (s.re - 1) * M) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re - 1)).mul_const M
  refine hpow.mono_fun' ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1)) (Set.Ioo (0 : ℝ) 1) :=
      fun u hu ↦ (Complex.continuousAt_ofReal_cpow_const u (s - 1)
        (Or.inr hu.1.ne')).continuousWithinAt
    have hmeas_pow : AEStronglyMeasurable (fun u : ℝ ↦ (u : ℂ) ^ (s - 1))
        (volume.restrict (uIoc (0 : ℝ) 1)) := by
      rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hcont.aestronglyMeasurable isOpen_Ioo.measurableSet
    have hmeas_φ : AEStronglyMeasurable φ (volume.restrict (uIoc (0 : ℝ) 1)) := by
      rw [uIoc_of_le zero_le_one]
      exact (hφ.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    exact hmeas_pow.mul hmeas_φ
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le zero_le_one] at hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re]
    exact mul_le_mul_of_nonneg_left (hM ⟨u, Ioc_subset_Icc_self hu, rfl⟩)
      (Real.rpow_nonneg hu.1.le _)

private lemma integral_cpow_sub_one_zero_one {s : ℂ} (hs : 0 < s.re) :
    ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (s - 1) = s⁻¹ := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ s / s
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F ((u : ℂ) ^ (s - 1)) u := fun u hu ↦
    ((hasDerivAt_ofReal_cpow_const hu.1 s).div_const s).congr_deriv
      (by simp [mul_div_cancel_left₀ _ hs_ne])
  have h0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [F] using (tendsto_cpow_zero_right hs).div_const s
  have h1 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 s⁻¹) := by
    have hc : ContinuousAt F 1 :=
      (Complex.continuousAt_ofReal_cpow_const 1 s (Or.inr one_ne_zero)).div_const s
    simpa [F] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hint : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ) ^ (s - 1)) volume 0 1 := by
    simpa using intervalIntegrable_cpow_sub_one_mul hs (φ := fun _ ↦ 1) continuousOn_const
  simpa using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint h0 h1

private lemma cpow_eq_mul_cpow_sub_one {x : ℂ} (hx : x ≠ 0) (s : ℂ) :
    x ^ s = x * x ^ (s - 1) := by
  conv_lhs => rw [show s = 1 + (s - 1) by ring]
  rw [cpow_add _ _ hx, cpow_one]

private lemma hasSum_nat_mul_taylorCoeffZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) * taylorCoeffZero f n) * z ^ n) (z * deriv f z) := by
  have hr2 := hasSum_ruscheweyhOp 2 hf hz
  rw [ruscheweyhOp_two_eqOn hf hz] at hr2
  have hshift : HasSum
      (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1)) * z ^ (n + 1))
      (z * deriv f z) := hr2.congr_fun fun n ↦ by
    have hp : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1).factorial : ℝ) := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring
    rw [hp, Nat.factorial_succ, Nat.cast_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), ofReal_natCast]
  exact (hasSum_nat_add_iff' 1).mp (by simpa [Finset.sum_range_one] using hshift)

/-! ### Section 1: Hallenbeck–Ruscheweyh Transform and Analytic Properties -/

section Transform

/-- The Hallenbeck–Ruscheweyh integral-series transform
`q(z) = ∑_{n ≥ 0} (μ / (μ + n)) a_n z^n`, solving `q(z) + μ⁻¹ z q'(z) = h(z)`. -/
noncomputable def hallenbeckRuscheweyhTransform (μ : ℂ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, μ / (μ + (n : ℂ)) * taylorCoeffZero h n * z ^ n

/-- Definitional formula for `Complex.hallenbeckRuscheweyhTransform`. -/
theorem hallenbeckRuscheweyhTransform_def (μ : ℂ) (h : ℂ → ℂ) :
    hallenbeckRuscheweyhTransform μ h =
      fun z ↦ ∑' n : ℕ, μ / (μ + (n : ℂ)) * taylorCoeffZero h n * z ^ n := by
  funext z; rw [hallenbeckRuscheweyhTransform]

/-- Pointwise evaluation formula for `Complex.hallenbeckRuscheweyhTransform`. -/
@[simp, grind =]
theorem hallenbeckRuscheweyhTransform_apply (μ : ℂ) (h : ℂ → ℂ) (z : ℂ) :
    hallenbeckRuscheweyhTransform μ h z =
      ∑' n : ℕ, μ / (μ + (n : ℂ)) * taylorCoeffZero h n * z ^ n := by
  rw [hallenbeckRuscheweyhTransform_def]

/-- Evaluation at `0`: for `μ ≠ 0`, `hallenbeckRuscheweyhTransform μ h 0 = h 0`. -/
theorem hallenbeckRuscheweyhTransform_zero {μ : ℂ} (hμ : μ ≠ 0) (h : ℂ → ℂ) :
    hallenbeckRuscheweyhTransform μ h 0 = h 0 := by
  rw [hallenbeckRuscheweyhTransform_apply,
    tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]
  simp [div_self hμ]

private lemma add_nat_ne_zero_of_re_nonneg {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0) (n : ℕ) :
    μ + (n : ℂ) ≠ 0 := by
  cases n with
  | zero => simpa using hμ_ne
  | succ k =>
    intro h0; have hre := congrArg re h0
    simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma norm_div_add_nat_le_one {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0) (n : ℕ) :
    ‖μ / (μ + (n : ℂ))‖ ≤ 1 := by
  have hne := add_nat_ne_zero_of_re_nonneg hμ_re hμ_ne n
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [add_re, add_im, natCast_re, natCast_im, add_zero]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Formal power series representation of `Complex.hallenbeckRuscheweyhTransform μ h` on
`Metric.ball (0 : ℂ) 1` for `0 ≤ μ.re`, `μ ≠ 0`. -/
theorem hasFPowerSeriesOnBall_hallenbeckRuscheweyhTransform {μ : ℂ} (hμ_re : 0 ≤ μ.re)
    (hμ_ne : μ ≠ 0) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    HasFPowerSeriesOnBall (hallenbeckRuscheweyhTransform μ h)
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ ↦ μ / (μ + (n : ℂ)) * taylorCoeffZero h n)) 0 1 := by
  let c : ℕ → ℂ := fun n ↦ μ / (μ + (n : ℂ)) * taylorCoeffZero h n
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    obtain ⟨C, -, hC⟩ :=
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero h)).norm_mul_pow_le_of_lt_radius
        (hρ.trans_le (hasFPowerSeriesOnBall_taylorCoeffZero hh).r_le)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    have h1 := hC n; rw [FormalMultilinearSeries.ofScalars_norm] at h1 ⊢
    calc ‖c n‖ * (ρ : ℝ) ^ n
        = ‖μ / (μ + (n : ℂ))‖ * (‖taylorCoeffZero h n‖ * (ρ : ℝ) ^ n) := by
          simp only [c, norm_mul]; ring
      _ ≤ 1 * (‖taylorCoeffZero h n‖ * (ρ : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_right (norm_div_add_nat_le_one hμ_re hμ_ne n) (by positivity)
      _ ≤ C := by simpa using h1
  refine (((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) c z = hallenbeckRuscheweyhTransform μ h z
  simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul,
    hallenbeckRuscheweyhTransform_apply, c]

/-- Convergent power series for `Complex.hallenbeckRuscheweyhTransform μ h` on
`Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_hallenbeckRuscheweyhTransform {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ μ / (μ + (n : ℂ)) * taylorCoeffZero h n * z ^ n)
      (hallenbeckRuscheweyhTransform μ h z) := by
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))
  rw [← heball] at hz
  have hs := (hasFPowerSeriesOnBall_hallenbeckRuscheweyhTransform hμ_re hμ_ne hh).hasSum hz
  rw [zero_add] at hs
  exact hs.congr_fun fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- `Complex.hallenbeckRuscheweyhTransform μ h` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hallenbeckRuscheweyhTransform {μ : ℂ} (hμ_re : 0 ≤ μ.re)
    (hμ_ne : μ ≠ 0) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    DifferentiableOn ℂ (hallenbeckRuscheweyhTransform μ h) (Metric.ball 0 1) := by
  have heball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
    simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))
  rw [← heball]
  exact (hasFPowerSeriesOnBall_hallenbeckRuscheweyhTransform hμ_re hμ_ne
    hh).analyticOnNhd.differentiableOn

/-- Taylor coefficients at `0` of `Complex.hallenbeckRuscheweyhTransform μ h`. -/
theorem taylorCoeffZero_hallenbeckRuscheweyhTransform {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (hallenbeckRuscheweyhTransform μ h) n =
      μ / (μ + (n : ℂ)) * taylorCoeffZero h n :=
  taylorCoeffZero_eq_of_hasSum_on_ball
    (fun _ hz ↦ hasSum_hallenbeckRuscheweyhTransform hμ_re hμ_ne hh hz) n

/-- First-order linear ODE satisfied by `Complex.hallenbeckRuscheweyhTransform μ h`:
`q z + μ⁻¹ * (z * deriv q z) = h z` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem hallenbeckRuscheweyhTransform_add_inv_mul_deriv {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hallenbeckRuscheweyhTransform μ h z +
        μ⁻¹ * (z * deriv (hallenbeckRuscheweyhTransform μ h) z) = h z := by
  have hq_diff := differentiableOn_hallenbeckRuscheweyhTransform hμ_re hμ_ne hh
  have hq_sum := hasSum_hallenbeckRuscheweyhTransform hμ_re hμ_ne hh hz
  have hzd_sum := (hasSum_nat_mul_taylorCoeffZero hq_diff hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_hallenbeckRuscheweyhTransform hμ_re hμ_ne hh n]
  have hcomb : HasSum (fun n : ℕ ↦ taylorCoeffZero h n * z ^ n)
      (hallenbeckRuscheweyhTransform μ h z +
        μ⁻¹ * (z * deriv (hallenbeckRuscheweyhTransform μ h) z)) :=
    (hq_sum.add (hzd_sum.mul_left μ⁻¹)).congr_fun fun n ↦ by
      have hne := add_nat_ne_zero_of_re_nonneg hμ_re hμ_ne n
      field_simp [hμ_ne, hne]
  exact hcomb.unique (hasSum_taylorCoeffZero_mul_pow hh hz)

/-- **Euler integral representation of `Complex.hallenbeckRuscheweyhTransform`.** For `0 < μ.re`
and `h` holomorphic on `Metric.ball (0 : ℂ) 1`,
`hallenbeckRuscheweyhTransform μ h z = μ * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (μ - 1) * h ((u : ℂ) * z)`.
-/
theorem hallenbeckRuscheweyhTransform_eq_integral {μ : ℂ} (hμ : 0 < μ.re) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hallenbeckRuscheweyhTransform μ h z =
      μ * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (μ - 1) * h ((u : ℂ) * z) := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖taylorCoeffZero h n‖ * ‖z‖ ^ n) := by
    simpa [FormalMultilinearSeries.ofScalars_norm] using
      (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero h)).summable_norm_mul_pow
        ((show (‖z‖₊ : ℝ≥0∞) < 1 by exact_mod_cast hz1).trans_le
          (hasFPowerSeriesOnBall_taylorCoeffZero hh).r_le)
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hint_n : ∀ n : ℕ, Integrable
      (fun u : ℝ ↦ (u : ℂ) ^ (μ - 1) * (taylorCoeffZero h n * ((u : ℂ) * z) ^ n)) ν := fun n ↦
    (intervalIntegrable_cpow_sub_one_mul hμ
      (continuous_const.mul ((continuous_ofReal.mul continuous_const).pow n)).continuousOn).1
  have hpow_int : Integrable (fun u : ℝ ↦ u ^ (μ.re - 1)) ν :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < μ.re - 1)).1
  have hbound : Summable (fun n : ℕ ↦
      ∫ u : ℝ, ‖(u : ℂ) ^ (μ - 1) * (taylorCoeffZero h n * ((u : ℂ) * z) ^ n)‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hnorm_sum.mul_left (∫ u : ℝ, u ^ (μ.re - 1) ∂ν))
    calc ∫ u : ℝ, ‖(u : ℂ) ^ (μ - 1) * (taylorCoeffZero h n * ((u : ℂ) * z) ^ n)‖ ∂ν
        ≤ ∫ u : ℝ, u ^ (μ.re - 1) * (‖taylorCoeffZero h n‖ * ‖z‖ ^ n) ∂ν := by
          refine integral_mono_ae (hint_n n).norm (hpow_int.mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, sub_re, one_re, norm_mul,
            norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hu.1.le, mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hu.1.le _)
          calc ‖taylorCoeffZero h n‖ * (u ^ n * ‖z‖ ^ n)
              = u ^ n * (‖taylorCoeffZero h n‖ * ‖z‖ ^ n) := by ring
            _ ≤ 1 * (‖taylorCoeffZero h n‖ * ‖z‖ ^ n) :=
                mul_le_mul_of_nonneg_right (pow_le_one₀ hu.1.le hu.2) (by positivity)
            _ = ‖taylorCoeffZero h n‖ * ‖z‖ ^ n := one_mul _
      _ = (∫ u : ℝ, u ^ (μ.re - 1) ∂ν) * (‖taylorCoeffZero h n‖ * ‖z‖ ^ n) :=
          integral_mul_const _ _
  have hswap := hasSum_integral_of_summable_integral_norm hint_n hbound
  have htsum_eq : (∫ u : ℝ,
      ∑' n : ℕ, (u : ℂ) ^ (μ - 1) * (taylorCoeffZero h n * ((u : ℂ) * z) ^ n) ∂ν) =
      ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (μ - 1) * h ((u : ℂ) * z) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huz : (u : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hu.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg z) hu.2).trans_lt hz1
    exact ((hasSum_taylorCoeffZero_mul_pow hh huz).mul_left ((u : ℂ) ^ (μ - 1))).tsum_eq
  rw [htsum_eq] at hswap
  have hterm : ∀ n : ℕ, (∫ u : ℝ,
      (u : ℂ) ^ (μ - 1) * (taylorCoeffZero h n * ((u : ℂ) * z) ^ n) ∂ν) =
      (μ + (n : ℂ))⁻¹ * taylorCoeffZero h n * z ^ n := fun n ↦ by
    have heq : (∫ u : ℝ, (u : ℂ) ^ (μ - 1) * (taylorCoeffZero h n * ((u : ℂ) * z) ^ n) ∂ν) =
        (taylorCoeffZero h n * z ^ n) * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (μ + (n : ℂ) - 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [mul_pow, ← cpow_natCast (u : ℂ) n,
        show μ + (n : ℂ) - 1 = (μ - 1) + (n : ℂ) by ring,
        cpow_add _ _ (ofReal_ne_zero.mpr hu.1.ne')]; ring
    rw [heq, integral_cpow_sub_one_zero_one (by
      rw [add_re, natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n])]; ring
  exact (hasSum_hallenbeckRuscheweyhTransform hμ.le hμ_ne hh hz).unique <|
    (hswap.mul_left μ).congr_fun fun n ↦ by rw [hterm n]; ring

/-- Positive real-axis integral form of `Complex.hallenbeckRuscheweyhTransform`: for `0 < μ.re`
and `0 < x < 1`,
`(μ / (x : ℂ) ^ μ) * ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (μ - 1) * h t =
hallenbeckRuscheweyhTransform μ h x`. -/
theorem hallenbeckRuscheweyhTransform_ofReal_pos {μ : ℂ} (hμ : 0 < μ.re) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (μ / (x : ℂ) ^ μ) * ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (μ - 1) * h t =
      hallenbeckRuscheweyhTransform μ h x := by
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hx0.le]; exact hx1
  rw [hallenbeckRuscheweyhTransform_eq_integral hμ hh hx_ball]
  have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  have hsub := intervalIntegral.integral_comp_mul_left (f := fun t : ℝ ↦ (t : ℂ) ^ (μ - 1) * h t)
    (a := 0) (b := 1) (c := x) hx0.ne'
  simp only [mul_zero, mul_one, Complex.real_smul, ofReal_inv] at hsub
  have hmul_int : ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (μ - 1) * h t =
      (x : ℂ) ^ μ * ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (μ - 1) * h ((u : ℂ) * (x : ℂ)) := by
    have hstep : (x : ℂ) * ∫ u in (0 : ℝ)..1, (((x * u : ℝ) : ℂ)) ^ (μ - 1) * h (x * u) =
        ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (μ - 1) * h t := by
      have h1 := congrArg (fun v : ℂ ↦ (x : ℂ) * v) hsub
      simpa [← mul_assoc, mul_inv_cancel₀ hx_ne] using h1
    rw [← hstep, cpow_eq_mul_cpow_sub_one hx_ne, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [ofReal_mul, ofReal_mul_cpow hx0.le, mul_comm (x : ℂ) (u : ℂ)]
    ring
  have hxp_ne : (x : ℂ) ^ μ ≠ 0 :=
    fun h0 ↦ hx_ne ((cpow_eq_zero_iff _ _).mp h0).1
  rw [hmul_int, ← mul_assoc, div_mul_cancel₀ _ hxp_ne]

end Transform

/-! ### Section 2: Univalence and Convexity Preservation -/

section ConvexityPreservation

private noncomputable def hrKernel (μ : ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (μ + 1) / (μ + ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)

private lemma hasSum_hrKernel {μ : ℂ} (hμ_re : 0 ≤ μ.re) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (μ + 1) / (μ + ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)) (hrKernel μ z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsum_norm : Summable
      (fun n : ℕ ↦ ‖(μ + 1) / (μ + ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left (‖μ + 1‖ * ‖z‖))
    have hre_ge : (1 : ℝ) ≤ (μ + ((n + 1 : ℕ) : ℂ)).re := by
      simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [norm_mul, norm_div, norm_pow, pow_succ]
    have hdiv := div_le_self (norm_nonneg (μ + 1)) (hre_ge.trans (re_le_norm _))
    nlinarith [mul_nonneg (pow_nonneg (norm_nonneg z) n) (norm_nonneg z)]
  exact hsum_norm.of_norm.hasSum

private lemma hrKernel_eq_hallenbeck {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0) :
    Set.EqOn (hrKernel μ)
      (fun z ↦ ((μ + 1) / μ) * hallenbeckRuscheweyhTransform μ (ruscheweyhKernel 1) z)
      (Metric.ball 0 1) := fun z hz ↦ by
  have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_hallenbeckRuscheweyhTransform hμ_re hμ_ne
    (isNormalizedHolomorphicOn_ball_ruscheweyhKernel 1).1 hz)
  simp only [Finset.sum_range_one, taylorCoeffZero_ruscheweyhKernel_zero, mul_zero, zero_mul,
    sub_zero, taylorCoeffZero_ruscheweyhKernel_succ, ascPochhammer_eval_one] at h1
  exact (hasSum_hrKernel hμ_re hz).unique <| (h1.mul_left ((μ + 1) / μ)).congr_fun fun n ↦ by
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), ofReal_one, mul_one]
    field_simp [hμ_ne, add_nat_ne_zero_of_re_nonneg hμ_re hμ_ne (n + 1)]

private lemma deriv_ne_zero_on_closedBall_of_re_pos {f : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hgood : ∀ w ∈ Metric.ball (0 : ℂ) r,
      deriv f w ≠ 0 ∧ 0 < (1 + w * deriv (deriv f) w / deriv f w).re) :
    ∀ w ∈ Metric.closedBall (0 : ℂ) r, deriv f w ≠ 0 := by
  intro w hw
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hw) with hwn | hwn
  · have hw_ne : w ≠ 0 := norm_pos_iff.mp (hwn ▸ hr0)
    let g : ℝ → ℂ := fun t ↦ (t : ℂ) * w * deriv f ((t : ℂ) * w)
    let ψ : ℝ → ℝ := fun t ↦ normSq (g t)
    have hψ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt ψ (2 / t * normSq (g t) *
          (1 + ((t : ℂ) * w) * deriv (deriv f) ((t : ℂ) * w) / deriv f ((t : ℂ) * w)).re) t :=
      fun t ht ↦ by
        have htw_r : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
          rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1.le, hwn]
          exact mul_lt_of_lt_one_left hr0 ht.2
        have hray : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
          simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
        have hdf_at : HasDerivAt (deriv f) (deriv (deriv f) ((t : ℂ) * w)) ((t : ℂ) * w) :=
          ((hf.deriv isOpen_ball).differentiableAt
            (isOpen_ball.mem_nhds (Metric.ball_subset_ball hr1.le htw_r))).hasDerivAt
        have hd_comp : HasDerivAt (fun s : ℝ ↦ deriv f ((s : ℂ) * w))
            (w * deriv (deriv f) ((t : ℂ) * w)) t := by
          have h1 := hdf_at.scomp t hray
          exact h1.congr_deriv (by simp [smul_eq_mul])
        refine (hasDerivAt_normSq_real (hray.fun_mul hd_comp)).congr_deriv ?_
        have hdw_ne := (hgood _ htw_r).1
        have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
        have hcg : starRingEnd ℂ (g t) * g t = (normSq (g t) : ℂ) := by rw [mul_comm, mul_conj]
        have hg_eq : w * deriv f ((t : ℂ) * w) +
            ((t : ℂ) * w) * (w * deriv (deriv f) ((t : ℂ) * w)) =
            ((t⁻¹ : ℝ) : ℂ) * (g t *
              (1 + ((t : ℂ) * w) * deriv (deriv f) ((t : ℂ) * w) / deriv f ((t : ℂ) * w))) := by
          simp only [g, ofReal_inv]
          set d := deriv f ((t : ℂ) * w)
          set d2 := deriv (deriv f) ((t : ℂ) * w)
          field_simp [ht_ne, hdw_ne]
        rw [hg_eq]
        have halg : starRingEnd ℂ (g t) * (((t⁻¹ : ℝ) : ℂ) * (g t *
            (1 + ((t : ℂ) * w) * deriv (deriv f) ((t : ℂ) * w) / deriv f ((t : ℂ) * w)))) =
            ((t⁻¹ * normSq (g t) : ℝ) : ℂ) *
              (1 + ((t : ℂ) * w) * deriv (deriv f) ((t : ℂ) * w) / deriv f ((t : ℂ) * w)) := by
          push_cast
          linear_combination ((t⁻¹ : ℂ) *
            (1 + ((t : ℂ) * w) * deriv (deriv f) ((t : ℂ) * w) / deriv f ((t : ℂ) * w))) * hcg
        rw [halg, re_ofReal_mul]; ring
    have hψ_cont : ContinuousOn ψ (Set.Icc (1 / 2 : ℝ) 1) :=
      Complex.continuous_normSq.continuousOn.comp
        ((continuous_ofReal.mul continuous_const).continuousOn.mul
          ((hf.deriv isOpen_ball).continuousOn.comp
            (continuous_ofReal.mul continuous_const).continuousOn fun t ht ↦ by
              rw [mem_ball_zero_iff, norm_mul, norm_real,
                Real.norm_of_nonneg (by linarith [ht.1]), hwn]
              exact (mul_le_of_le_one_left hr0.le ht.2).trans_lt hr1)) (mapsTo_univ _ _)
    have hmono : MonotoneOn ψ (Set.Icc (1 / 2 : ℝ) 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc _ _) hψ_cont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hψ_deriv t ⟨by linarith [ht.1], ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(hψ_deriv t ⟨by linarith [ht.1], ht.2⟩).deriv]
          have htw_r : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
            rw [mem_ball_zero_iff, norm_mul, norm_real,
              Real.norm_of_nonneg (by linarith [ht.1]), hwn]
            exact mul_lt_of_lt_one_left hr0 ht.2
          have := (hgood _ htw_r).2; have : 0 < t := by linarith [ht.1]
          have := normSq_nonneg (g t); positivity)
    have hhalf_pos : 0 < ψ (1 / 2) := normSq_pos.mpr <|
      mul_ne_zero (mul_ne_zero (by norm_num) hw_ne) (hgood _ (by
        rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg (by norm_num), hwn]
        linarith)).1
    have h1_pos := hhalf_pos.trans_le
      (hmono (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num))
    intro hdw0; simp only [ψ, g, ofReal_one, one_mul, hdw0, mul_zero, map_zero] at h1_pos
    exact lt_irrefl 0 h1_pos
  · exact (hgood w (mem_ball_zero_iff.mpr hwn)).1

private lemma exists_neg_real_mul_deriv_of_re_zero {P : ℂ → ℂ} {r ρ : ℝ}
    (hr0 : 0 < r) (hrρ : r < ρ) (hP : DifferentiableOn ℂ P (Metric.ball 0 ρ)) (hP0 : P 0 = 1)
    (hP_nonneg : ∀ w ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (P w).re)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = r) (hPz₀ : (P z₀).re = 0) :
    ∃ c : ℝ, 0 < c ∧ z₀ * deriv P z₀ = -(c : ℂ) := by
  have hP1_open : IsOpen (Metric.ball (0 : ℂ) ρ ∩ {w | P w + 1 ≠ 0}) :=
    (hP.continuousOn.add continuousOn_const).isOpen_inter_preimage isOpen_ball isOpen_ne
  obtain ⟨ε, hε_pos, hε_sub⟩ := exists_ball_subset_open_of_closedBall_subset hr0.le hP1_open
    fun w hw ↦ ⟨Metric.closedBall_subset_ball hrρ hw, fun h0 ↦ by
      have hre := congrArg re h0; simp only [add_re, one_re, zero_re] at hre
      linarith [hP_nonneg w hw]⟩
  let ρ' : ℝ := min (r + ε) ρ
  have hr_lt_ρ' : r < ρ' := lt_min (by linarith) hrρ
  let ω : ℂ → ℂ := fun w ↦ (P w - 1) / (P w + 1)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 ρ') :=
    ((hP.mono (Metric.ball_subset_ball (min_le_right _ _))).sub (differentiableOn_const 1)).div
      ((hP.mono (Metric.ball_subset_ball (min_le_right _ _))).add (differentiableOn_const 1))
      fun w hw ↦ (hε_sub (Metric.ball_subset_ball (min_le_left _ _) hw)).2
  have hω0 : ω 0 = 0 := by simp [ω, hP0]
  have hnorm_ω : ∀ w ∈ Metric.closedBall (0 : ℂ) r, ‖ω w‖ ≤ 1 := fun w hw ↦ by
    have hP1 : P w + 1 ≠ 0 := (hε_sub (Metric.closedBall_subset_ball (by linarith) hw)).2
    rw [norm_div, div_le_one (norm_pos_iff.mpr hP1), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, sub_zero, add_zero]
    nlinarith [hP_nonneg w hw]
  have hωz₀_norm : ‖ω z₀‖ = 1 := by
    have hP1 : P z₀ + 1 ≠ 0 := fun h0 ↦ by have := congrArg re h0; simp [hPz₀] at this
    rw [norm_div, div_eq_one_iff_eq (norm_pos_iff.mpr hP1).ne',
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]; simp [hPz₀]
  have hωz₀_ne : ω z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨k, hk1, hk_eq⟩ := jacks_lemma hr0 hr_lt_ρ' hω_diff hω0 hz₀
    (fun w hw ↦ (hnorm_ω w hw).trans_eq hωz₀_norm.symm) hωz₀_ne
  have hz₀_ρ' : z₀ ∈ Metric.ball (0 : ℂ) ρ' := by rw [mem_ball_zero_iff, hz₀]; exact hr_lt_ρ'
  have h1ω_ne : 1 - ω z₀ ≠ 0 := by
    have hP1 : P z₀ + 1 ≠ 0 := (hε_sub (Metric.ball_subset_ball (min_le_left _ _) hz₀_ρ')).2
    rw [show 1 - ω z₀ = 2 / (P z₀ + 1) by dsimp [ω]; field_simp [hP1]; ring]
    exact div_ne_zero two_ne_zero hP1
  have hP_eq_ω : P =ᶠ[𝓝 z₀] fun w ↦ (1 + ω w) / (1 - ω w) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_ρ') fun w hw ↦ by
      have hP1 : P w + 1 ≠ 0 := (hε_sub (Metric.ball_subset_ball (min_le_left _ _) hw)).2
      have h1ω : 1 - ω w ≠ 0 := by
        rw [show 1 - ω w = 2 / (P w + 1) by dsimp [ω]; field_simp [hP1]; ring]
        exact div_ne_zero two_ne_zero hP1
      dsimp only [ω]; field_simp [hP1, h1ω]; ring
  have hdP : deriv P z₀ = 2 * deriv ω z₀ / (1 - ω z₀) ^ 2 := by
    have hω_at := (hω_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ρ')).hasDerivAt
    rw [hP_eq_ω.deriv_eq, ((hω_at.const_add 1).fun_div (hω_at.const_sub 1) h1ω_ne).deriv]
    field_simp [h1ω_ne]; ring
  refine ⟨2 * k / normSq (1 - ω z₀), div_pos (by linarith) (normSq_pos.mpr h1ω_ne), ?_⟩
  have hsq_id : (1 - ω z₀) ^ 2 = -ω z₀ * (normSq (1 - ω z₀) : ℂ) := by
    have h1 : ω z₀ * starRingEnd ℂ (ω z₀) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hωz₀_norm]; norm_num
    have h2 : (1 - ω z₀) * (1 - starRingEnd ℂ (ω z₀)) = (normSq (1 - ω z₀) : ℂ) := by
      simpa [map_sub, map_one] using mul_conj (1 - ω z₀)
    linear_combination -(1 - ω z₀) * h1 - ω z₀ * h2
  have hns_ne : (normSq (1 - ω z₀) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (normSq_pos.mpr h1ω_ne).ne'
  rw [hdP, mul_div_assoc', ← mul_assoc, mul_comm z₀ 2, mul_assoc, (div_eq_iff hωz₀_ne).mp hk_eq,
    hsq_id]
  push_cast; field_simp [hωz₀_ne, hns_ne]

private lemma isPrestarlikeOfOrder_zero_hrKernel {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0) :
    IsPrestarlikeOfOrder 0 (hrKernel μ) := by
  have hμ1_ne : μ + 1 ≠ 0 := by simpa using add_nat_ne_zero_of_re_nonneg hμ_re hμ_ne 1
  have hheq := hrKernel_eq_hallenbeck hμ_re hμ_ne
  have hk_diff : DifferentiableOn ℂ (hrKernel μ) (Metric.ball 0 1) :=
    ((differentiableOn_const ((μ + 1) / μ)).mul
      (differentiableOn_hallenbeckRuscheweyhTransform hμ_re hμ_ne
        (isNormalizedHolomorphicOn_ball_ruscheweyhKernel 1).1)).congr fun z hz ↦ hheq hz
  have hk0 : hrKernel μ 0 = 0 := by
    rw [hheq (mem_ball_self one_pos)]
    dsimp only
    rw [hallenbeckRuscheweyhTransform_zero hμ_ne, ruscheweyhKernel_zero, mul_zero]
  have hk_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      μ * hrKernel μ z + z * deriv (hrKernel μ) z = (μ + 1) * ruscheweyhKernel 1 z := fun z hz ↦ by
    have hq_at := (differentiableOn_hallenbeckRuscheweyhTransform hμ_re hμ_ne
      (isNormalizedHolomorphicOn_ball_ruscheweyhKernel 1).1).differentiableAt
        (isOpen_ball.mem_nhds hz)
    have hev : hrKernel μ =ᶠ[𝓝 z]
        fun w ↦ ((μ + 1) / μ) * hallenbeckRuscheweyhTransform μ (ruscheweyhKernel 1) w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hheq
    have hd : deriv (hrKernel μ) z =
        ((μ + 1) / μ) * deriv (hallenbeckRuscheweyhTransform μ (ruscheweyhKernel 1)) z := by
      rw [hev.deriv_eq, (hq_at.hasDerivAt.const_mul ((μ + 1) / μ)).deriv]
    have hode := hallenbeckRuscheweyhTransform_add_inv_mul_deriv hμ_re hμ_ne
      (isNormalizedHolomorphicOn_ball_ruscheweyhKernel 1).1 hz
    rw [hheq hz, hd]; dsimp only
    calc μ * ((μ + 1) / μ * hallenbeckRuscheweyhTransform μ (ruscheweyhKernel 1) z) +
          z * ((μ + 1) / μ * deriv (hallenbeckRuscheweyhTransform μ (ruscheweyhKernel 1)) z)
        = (μ + 1) * (hallenbeckRuscheweyhTransform μ (ruscheweyhKernel 1) z +
            μ⁻¹ * (z * deriv (hallenbeckRuscheweyhTransform μ (ruscheweyhKernel 1)) z)) := by
          field_simp [hμ_ne]
      _ = (μ + 1) * ruscheweyhKernel 1 z := by rw [hode]
  have hk'_ode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (μ + 1) * deriv (hrKernel μ) z + z * deriv (deriv (hrKernel μ)) z =
        (μ + 1) / (1 - z) ^ 2 := fun z hz ↦ by
    have h1 := ((hk_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul μ).fun_add
      ((hasDerivAt_id' z).fun_mul
        ((hk_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
    have h1z : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
    have hrk : (fun w ↦ (μ + 1) * ruscheweyhKernel 1 w) =ᶠ[𝓝 z]
        fun w ↦ (μ + 1) * (w / (1 - w)) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w _ ↦ by
        simp [ruscheweyhKernel_apply, div_eq_mul_inv, cpow_neg_one]
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    have h2 : HasDerivAt (fun w ↦ (μ + 1) * ruscheweyhKernel 1 w) ((μ + 1) / (1 - z) ^ 2) z :=
      ((((hasDerivAt_id' z).fun_div hsub h1z).const_mul (μ + 1)).congr_of_eventuallyEq
        hrk).congr_deriv (by field_simp [h1z]; ring)
    have hev_ode : (fun w ↦ μ * hrKernel μ w + w * deriv (hrKernel μ) w) =ᶠ[𝓝 z]
        fun w ↦ (μ + 1) * ruscheweyhKernel 1 w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hk_ode
    have heq := h1.deriv.symm.trans (hev_ode.deriv_eq.trans h2.deriv)
    linear_combination heq
  have hk'0 : deriv (hrKernel μ) 0 = 1 := by
    have h0 := hk'_ode 0 (mem_ball_self one_pos)
    simp only [zero_mul, add_zero, sub_zero, one_pow, div_one] at h0
    exact mul_left_cancel₀ hμ1_ne (h0.trans (mul_one _).symm)
  let P : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv (hrKernel μ)) z / deriv (hrKernel μ) z
  suffices hmain : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (hrKernel μ) z ≠ 0 ∧ 0 < (P z).re by
    exact isConvexAnalytic_iff_isPrestarlikeOfOrder_zero.mp <| isConvexAnalytic_iff.mpr
      ⟨isNormalizedAnalytic_iff.mpr ⟨hk_diff, hk0, hk'0⟩, fun z hz ↦ (hmain z hz).1,
        fun z hz ↦ (hmain z hz).2⟩
  by_contra hnot; push Not at hnot
  obtain ⟨z_bad, hz_bad, hbad⟩ := hnot
  have hbad_or : deriv (hrKernel μ) z_bad = 0 ∨ (P z_bad).re ≤ 0 :=
    if h0 : deriv (hrKernel μ) z_bad = 0 then Or.inl h0 else Or.inr (hbad h0)
  let E : Set ℂ := {w ∈ Metric.closedBall (0 : ℂ) ‖z_bad‖ |
    deriv (hrKernel μ) w = 0 ∨ (P w).re ≤ 0}
  have hE_closed : IsClosed E := isSeqClosed_iff_isClosed.mp fun u w hu hlim ↦ by
    have hw_cb := isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hu n).1)
    refine ⟨hw_cb, ?_⟩
    by_cases hdw0 : deriv (hrKernel μ) w = 0
    · exact Or.inl hdw0
    right
    have hw_1 := Metric.closedBall_subset_ball (mem_ball_zero_iff.mp hz_bad) hw_cb
    have hcont_d :=
      (hk_diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds hw_1)
    have hev_ne := (hcont_d.tendsto.comp hlim).eventually (isOpen_ne.mem_nhds hdw0)
    have hcont_P : ContinuousAt (fun v ↦ (P v).re) w := Complex.continuous_re.continuousAt.comp <|
      continuousAt_const.add <| (continuousAt_id.mul
        (((hk_diff.deriv isOpen_ball).deriv isOpen_ball).continuousOn.continuousAt
          (isOpen_ball.mem_nhds hw_1))).div hcont_d hdw0
    exact le_of_tendsto (hcont_P.tendsto.comp hlim)
      (hev_ne.mono fun n hne ↦ (hu n).2.resolve_left hne)
  obtain ⟨z₀, hz₀_E, hz₀_min⟩ := ((isCompact_closedBall 0 ‖z_bad‖).of_isClosed_subset hE_closed
    fun _ hw ↦ hw.1).exists_isMinOn ⟨z_bad, mem_closedBall_zero_iff.mpr le_rfl, hbad_or⟩
      continuous_norm.continuousOn
  set r : ℝ := ‖z₀‖
  have hr_pos : 0 < r := by
    by_contra h0
    have hz₀0 : z₀ = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg z₀))
    rcases hz₀_E.2 with hd0 | hP0
    · rw [hz₀0, hk'0] at hd0; exact one_ne_zero hd0
    · simp [P, hz₀0] at hP0; linarith
  have hr_lt : r < 1 :=
    (mem_closedBall_zero_iff.mp hz₀_E.1).trans_lt (mem_ball_zero_iff.mp hz_bad)
  have hgood_ball : ∀ w ∈ Metric.ball (0 : ℂ) r, deriv (hrKernel μ) w ≠ 0 ∧ 0 < (P w).re := by
    intro w hw
    have hw_cb : w ∈ Metric.closedBall (0 : ℂ) ‖z_bad‖ := mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hw).le.trans (mem_closedBall_zero_iff.mp hz₀_E.1))
    have hw_notE : w ∉ E := fun h ↦ by
      have hle : ‖z₀‖ ≤ ‖w‖ := hz₀_min h
      linarith [mem_ball_zero_iff.mp hw]
    by_contra h; push Not at h
    exact hw_notE ⟨hw_cb, by by_cases h0 : deriv (hrKernel μ) w = 0 <;> tauto⟩
  have hderiv_cb_ne := deriv_ne_zero_on_closedBall_of_re_pos hr_pos hr_lt hk_diff hgood_ball
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := exists_ball_subset_open_of_closedBall_subset hr_pos.le
    ((hk_diff.deriv isOpen_ball).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ne)
    fun w hw ↦ ⟨Metric.closedBall_subset_ball hr_lt hw, hderiv_cb_ne w hw⟩
  let ρ₁ : ℝ := min (r + ε₁) ((r + 1) / 2)
  have hr_lt_ρ₁ : r < ρ₁ := lt_min (by linarith) (by linarith)
  have hρ₁_le1 : ρ₁ ≤ 1 := (min_le_right _ _).trans (by linarith)
  have hP_diff : DifferentiableOn ℂ P (Metric.ball 0 ρ₁) := (differentiableOn_const 1).add
    ((differentiableOn_id.mul (((hk_diff.deriv isOpen_ball).deriv isOpen_ball).mono
      (Metric.ball_subset_ball hρ₁_le1))).div
      ((hk_diff.deriv isOpen_ball).mono (Metric.ball_subset_ball hρ₁_le1))
      fun w hw ↦ (hε₁_sub (Metric.ball_subset_ball (min_le_left _ _) hw)).2)
  have hP_cb_nonneg : ∀ w ∈ Metric.closedBall (0 : ℂ) r, 0 ≤ (P w).re := fun w hw ↦ by
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp
      (by rwa [closure_ball (0 : ℂ) hr_pos.ne'] : w ∈ closure (Metric.ball (0 : ℂ) r))
    have hcont := Complex.continuous_re.continuousAt.comp
      (hP_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball hr_lt_ρ₁ hw)))
    exact ge_of_tendsto (hcont.tendsto.comp hu_lim)
      (Eventually.of_forall fun n ↦ (hgood_ball (u n) (hu_mem n)).2.le)
  have hPz₀_re : (P z₀).re = 0 :=
    le_antisymm (hz₀_E.2.resolve_left (hderiv_cb_ne z₀ (mem_closedBall_zero_iff.mpr le_rfl)))
      (hP_cb_nonneg z₀ (mem_closedBall_zero_iff.mpr le_rfl))
  obtain ⟨c, hc_pos, hzdP⟩ := exists_neg_real_mul_deriv_of_re_zero hr_pos hr_lt_ρ₁ hP_diff
    (by simp [P]) hP_cb_nonneg rfl hPz₀_re
  have hz₀_ρ₁ : z₀ ∈ Metric.ball (0 : ℂ) ρ₁ := by rw [mem_ball_zero_iff]; exact hr_lt_ρ₁
  have hz₀_1 : z₀ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hρ₁_le1 hz₀_ρ₁
  have hode_P : ∀ w ∈ Metric.ball (0 : ℂ) ρ₁,
      deriv (hrKernel μ) w * (μ + P w) = (μ + 1) / (1 - w) ^ 2 := fun w hw ↦ by
    have hdw_ne : deriv (hrKernel μ) w ≠ 0 :=
      (hε₁_sub (Metric.ball_subset_ball (min_le_left _ _) hw)).2
    have h := hk'_ode w (Metric.ball_subset_ball hρ₁_le1 hw)
    dsimp [P]; field_simp [hdw_ne]; linear_combination h
  have h1z₀_ne : 1 - z₀ ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz₀_1)
  have hμP_ne : μ + P z₀ ≠ 0 := fun h0 ↦ by
    have h := hode_P z₀ hz₀_ρ₁; rw [h0, mul_zero] at h
    exact div_ne_zero hμ1_ne (pow_ne_zero 2 h1z₀_ne) h.symm
  have hP_briot : P z₀ + z₀ * deriv P z₀ / (μ + P z₀) = (1 + z₀) / (1 - z₀) := by
    have hL := ((hk_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds hz₀_1)).hasDerivAt.fun_mul
        ((hP_diff.differentiableAt (isOpen_ball.mem_nhds hz₀_ρ₁)).hasDerivAt.const_add μ)
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z₀ := by
      simpa using (hasDerivAt_id' z₀).const_sub (1 : ℂ)
    have hR : HasDerivAt (fun w : ℂ ↦ (μ + 1) / (1 - w) ^ 2)
        (2 * (μ + 1) / (1 - z₀) ^ 3) z₀ :=
      (((hsub.fun_pow 2).fun_inv (pow_ne_zero 2 h1z₀_ne)).const_mul (μ + 1)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by rw [div_eq_mul_inv]) |>.congr_deriv (by
          field_simp [h1z₀_ne]; ring)
    have hev_P : (fun w ↦ deriv (hrKernel μ) w * (μ + P w)) =ᶠ[𝓝 z₀]
        fun w ↦ (μ + 1) / (1 - w) ^ 2 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀_ρ₁) hode_P
    have hdiff_eq := hL.deriv.symm.trans (hev_P.deriv_eq.trans hR.deriv)
    have hdw_ne : deriv (hrKernel μ) z₀ ≠ 0 := hderiv_cb_ne z₀ (mem_closedBall_zero_iff.mpr le_rfl)
    have hbase := hode_P z₀ hz₀_ρ₁
    have hquot : (deriv (deriv (hrKernel μ)) z₀ * (μ + P z₀) +
        deriv (hrKernel μ) z₀ * deriv P z₀) / (deriv (hrKernel μ) z₀ * (μ + P z₀)) =
        (2 * (μ + 1) / (1 - z₀) ^ 3) / ((μ + 1) / (1 - z₀) ^ 2) := by rw [hdiff_eq, hbase]
    have hstep : deriv (deriv (hrKernel μ)) z₀ / deriv (hrKernel μ) z₀ +
        deriv P z₀ / (μ + P z₀) = 2 / (1 - z₀) := by
      have h1 : (deriv (deriv (hrKernel μ)) z₀ * (μ + P z₀) +
          deriv (hrKernel μ) z₀ * deriv P z₀) / (deriv (hrKernel μ) z₀ * (μ + P z₀)) =
          deriv (deriv (hrKernel μ)) z₀ / deriv (hrKernel μ) z₀ + deriv P z₀ / (μ + P z₀) := by
        field_simp [hdw_ne, hμP_ne]
      have h2 : (2 * (μ + 1) / (1 - z₀) ^ 3) / ((μ + 1) / (1 - z₀) ^ 2) = 2 / (1 - z₀) := by
        field_simp [hμ1_ne, h1z₀_ne]
      rw [← h1, ← h2, hquot]
    dsimp [P] at hstep ⊢
    field_simp [h1z₀_ne, hdw_ne, hμP_ne] at hstep ⊢
    linear_combination z₀ * hstep
  have hre_rhs : 0 < ((1 + z₀) / (1 - z₀)).re := by
    simpa [cayleyCaratheodoryKernel_apply] using
      isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos hz₀_1
  have hre_lhs : (P z₀ + z₀ * deriv P z₀ / (μ + P z₀)).re ≤ 0 := by
    rw [add_re, hPz₀_re, zero_add, hzdP, neg_div, neg_re, div_eq_mul_inv, re_ofReal_mul, inv_re,
      add_re, hPz₀_re, add_zero]
    nlinarith [mul_nonneg hc_pos.le (div_nonneg hμ_re (normSq_nonneg (μ + P z₀)))]
  rw [hP_briot] at hre_lhs; linarith

private lemma hallenbeck_eq_affine_hadamard {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hd0 : deriv h 0 ≠ 0) :
    Set.EqOn (hallenbeckRuscheweyhTransform μ h)
      (fun z ↦ h 0 + (μ / (μ + 1) * deriv h 0) *
        hadamardProd (hrKernel μ) (fun w ↦ (h w - h 0) / deriv h 0) z)
      (Metric.ball 0 1) := by
  have hμ1_ne : μ + 1 ≠ 0 := by simpa using add_nat_ne_zero_of_re_nonneg hμ_re hμ_ne 1
  let f : ℂ → ℂ := fun w ↦ (h w - h 0) / deriv h 0
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (hh.sub (differentiableOn_const _)).div_const _
  have hk_pre := isPrestarlikeOfOrder_zero_hrKernel hμ_re hμ_ne
  have hk_coeff0 : taylorCoeffZero (hrKernel μ) 0 = 0 := by
    rw [taylorCoeffZero_zero, hk_pre.1.2.1]
  have hk_coeff : ∀ n : ℕ,
      taylorCoeffZero (hrKernel μ) (n + 1) = (μ + 1) / (μ + ((n + 1 : ℕ) : ℂ)) := fun n ↦ by
    let a : ℕ → ℂ := fun k ↦ match k with
      | 0 => 0
      | m + 1 => (μ + 1) / (μ + ((m + 1 : ℕ) : ℂ))
    exact taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦
      (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by
        simpa [a] using hasSum_hrKernel hμ_re hz)) (n + 1)
  have hf_coeff : ∀ n : ℕ, taylorCoeffZero f (n + 1) = taylorCoeffZero h (n + 1) / deriv h 0 := by
    intro n
    let b : ℕ → ℂ := fun k ↦ match k with
      | 0 => 0
      | m + 1 => taylorCoeffZero h (m + 1) / deriv h 0
    exact taylorCoeffZero_eq_of_hasSum_on_ball (a := b) (fun z hz ↦ by
      have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hh hz)
      simp only [Finset.sum_range_one, taylorCoeffZero_zero, pow_zero, mul_one] at h1
      have h2 : HasSum (fun k : ℕ ↦ b (k + 1) * z ^ (k + 1)) (f z) :=
        (h1.div_const (deriv h 0)).congr_fun fun k ↦ by simp [b, div_mul_eq_mul_div]
      exact (hasSum_nat_add_iff' (f := fun k ↦ b k * z ^ k) 1).mp (by
        simpa [b, Finset.sum_range_one] using h2)) (n + 1)
  intro z hz
  have hhad := (hasSum_nat_add_iff' 1).mpr (hasSum_hadamardProd hk_pre.1.1 hf_diff hz)
  simp only [Finset.sum_range_one, hk_coeff0, zero_mul, sub_zero] at hhad
  have hq := (hasSum_nat_add_iff' 1).mpr (hasSum_hallenbeckRuscheweyhTransform hμ_re hμ_ne hh hz)
  simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, div_self hμ_ne, one_mul,
    taylorCoeffZero_zero, pow_zero, mul_one] at hq
  have hmul : HasSum
      (fun n : ℕ ↦ μ / (μ + ((n + 1 : ℕ) : ℂ)) * taylorCoeffZero h (n + 1) * z ^ (n + 1))
      (μ / (μ + 1) * deriv h 0 * hadamardProd (hrKernel μ) f z) :=
    (hhad.mul_left (μ / (μ + 1) * deriv h 0)).congr_fun fun n ↦ by
      rw [hk_coeff n, hf_coeff n]
      field_simp [hμ1_ne, hd0, add_nat_ne_zero_of_re_nonneg hμ_re hμ_ne (n + 1)]
  dsimp only
  linear_combination hq.unique hmul

/-- **Univalence preservation of the Hallenbeck–Ruscheweyh transform.** For `0 ≤ μ.re`, `μ ≠ 0`,
and convex univalent `h` on `Metric.ball (0 : ℂ) 1`, `hallenbeckRuscheweyhTransform μ h` is
injective on `Metric.ball (0 : ℂ) 1`. -/
theorem injOn_hallenbeckRuscheweyhTransform {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hinj : Set.InjOn h (Metric.ball 0 1))
    (hconv : Convex ℝ (h '' Metric.ball 0 1)) :
    Set.InjOn (hallenbeckRuscheweyhTransform μ h) (Metric.ball 0 1) := by
  have hd0 := TauCeti.deriv_ne_zero_of_injOn hh isOpen_ball hinj (mem_ball_self one_pos)
  have hμ1_ne : μ + 1 ≠ 0 := by simpa using add_nat_ne_zero_of_re_nonneg hμ_re hμ_ne 1
  have hc_ne : μ / (μ + 1) * deriv h 0 ≠ 0 := mul_ne_zero (div_ne_zero hμ_ne hμ1_ne) hd0
  have hconv_had : IsConvexAnalytic
      (hadamardProd (hrKernel μ) (fun w ↦ (h w - h 0) / deriv h 0)) :=
    isConvexAnalytic_iff_isPrestarlikeOfOrder_zero.mpr <|
      (isPrestarlikeOfOrder_zero_hrKernel hμ_re hμ_ne).hadamardProd
        (isPrestarlikeOfOrder_zero_normalized_of_convex_image hh hinj hconv)
  have heq := hallenbeck_eq_affine_hadamard hμ_re hμ_ne hh hd0
  intro z₁ hz₁ z₂ hz₂ hqz
  rw [heq hz₁, heq hz₂] at hqz
  exact hconv_had.isSchlicht.injOn hz₁ hz₂ (mul_left_cancel₀ hc_ne (add_left_cancel hqz))

/-- **Convexity preservation of the Hallenbeck–Ruscheweyh transform.** For `0 ≤ μ.re`, `μ ≠ 0`,
and convex univalent `h` on `Metric.ball (0 : ℂ) 1`, the image of `Metric.ball (0 : ℂ) 1` under
`hallenbeckRuscheweyhTransform μ h` is real-convex. -/
theorem convex_image_hallenbeckRuscheweyhTransform {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hinj : Set.InjOn h (Metric.ball 0 1))
    (hconv : Convex ℝ (h '' Metric.ball 0 1)) :
    Convex ℝ (hallenbeckRuscheweyhTransform μ h '' Metric.ball 0 1) := by
  have hd0 := TauCeti.deriv_ne_zero_of_injOn hh isOpen_ball hinj (mem_ball_self one_pos)
  have hconv_had := (isConvexAnalytic_iff_isPrestarlikeOfOrder_zero.mpr <|
    (isPrestarlikeOfOrder_zero_hrKernel hμ_re hμ_ne).hadamardProd
      (isPrestarlikeOfOrder_zero_normalized_of_convex_image hh hinj hconv)).convex_image_ball
  have heq := hallenbeck_eq_affine_hadamard hμ_re hμ_ne hh hd0
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  obtain ⟨z, hz, hcomb⟩ := hconv_had (mem_image_of_mem _ hz₁) (mem_image_of_mem _ hz₂) ha hb hab
  refine ⟨z, hz, ?_⟩
  rw [heq hz, heq hz₁, heq hz₂]; simp only [Complex.real_smul] at hcomb ⊢
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  linear_combination (μ / (μ + 1) * deriv h 0) * hcomb + h 0 * hab'.symm

end ConvexityPreservation

/-! ### Section 3: Hallenbeck–Ruscheweyh Subordination and Best Dominance -/

section Subordination

private lemma hallenbeck_eq_of_ode {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) :
    Set.EqOn (hallenbeckRuscheweyhTransform μ (fun z ↦ φ z + μ⁻¹ * (z * deriv φ z))) φ
      (Metric.ball 0 1) := by
  let g : ℂ → ℂ := fun z ↦ φ z + μ⁻¹ * (z * deriv φ z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hφ.add ((differentiableOn_const μ⁻¹).mul (differentiableOn_id.mul (hφ.deriv isOpen_ball)))
  have hcoeff_g : ∀ n : ℕ, taylorCoeffZero g n = (μ + (n : ℂ)) / μ * taylorCoeffZero φ n :=
    taylorCoeffZero_eq_of_hasSum_on_ball (a := fun k : ℕ ↦ (μ + (k : ℂ)) / μ * taylorCoeffZero φ k)
      fun z hz ↦ by
        have hsum_g : HasSum
            (fun k : ℕ ↦ taylorCoeffZero φ k * z ^ k +
              μ⁻¹ * (((k : ℂ) * taylorCoeffZero φ k) * z ^ k)) (g z) :=
          (hasSum_taylorCoeffZero_mul_pow hφ hz).add
            ((hasSum_nat_mul_taylorCoeffZero hφ hz).mul_left μ⁻¹)
        exact hsum_g.congr_fun fun k ↦ by field_simp [hμ_ne]
  intro z hz
  exact ((hasSum_hallenbeckRuscheweyhTransform hμ_re hμ_ne hg_diff hz).congr_fun fun n ↦ by
    rw [hcoeff_g n]; field_simp [hμ_ne, add_nat_ne_zero_of_re_nonneg hμ_re hμ_ne n]).unique
      (hasSum_taylorCoeffZero_mul_pow hφ hz)

private lemma norm_hallenbeck_sub_le {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0) {ε : ℝ}
    (hε : 0 < ε) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r) :
    ‖hallenbeckRuscheweyhTransform (μ + (ε : ℂ)) f z -
        hallenbeckRuscheweyhTransform μ f z‖ ≤
      ε * ∑' k : ℕ, ‖taylorCoeffZero f k‖ * r ^ k := by
  have hμε_re : 0 ≤ (μ + (ε : ℂ)).re := by rw [add_re, ofReal_re]; linarith
  have hμε_ne : μ + (ε : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg re h0; simp only [add_re, ofReal_re, zero_re] at this; linarith
  have hz_ball := Metric.closedBall_subset_ball hr1 hz
  have hdiff := (hasSum_hallenbeckRuscheweyhTransform hμε_re hμε_ne hf hz_ball).sub
    (hasSum_hallenbeckRuscheweyhTransform hμ_re hμ_ne hf hz_ball)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖taylorCoeffZero f k‖ * r ^ k) := by
    let rn : ℝ≥0 := ⟨r, hr0⟩
    have hr_nn : (rn : ℝ≥0∞) < 1 := by exact_mod_cast hr1
    have hsum := (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero f)).summable_norm_mul_pow
      (hr_nn.trans_le (hasFPowerSeriesOnBall_taylorCoeffZero hf).r_le)
    exact hsum.congr fun k ↦ by rw [FormalMultilinearSeries.ofScalars_norm]; rfl
  have hterm_le : ∀ k : ℕ,
      ‖(μ + (ε : ℂ)) / (μ + (ε : ℂ) + (k : ℂ)) * taylorCoeffZero f k * z ^ k -
        μ / (μ + (k : ℂ)) * taylorCoeffZero f k * z ^ k‖ ≤
      ε * (‖taylorCoeffZero f k‖ * r ^ k) := fun k ↦ by
    rw [show (μ + (ε : ℂ)) / (μ + (ε : ℂ) + (k : ℂ)) * taylorCoeffZero f k * z ^ k -
        μ / (μ + (k : ℂ)) * taylorCoeffZero f k * z ^ k =
        ((μ + (ε : ℂ)) / (μ + (ε : ℂ) + (k : ℂ)) - μ / (μ + (k : ℂ))) *
          (taylorCoeffZero f k * z ^ k) by ring, norm_mul, norm_mul, norm_pow]
    have hcoef_le : ‖(μ + (ε : ℂ)) / (μ + (ε : ℂ) + (k : ℂ)) - μ / (μ + (k : ℂ))‖ ≤ ε := by
      cases k with
      | zero => simp [div_self hμε_ne, div_self hμ_ne, hε.le]
      | succ m =>
        have hne1 := add_nat_ne_zero_of_re_nonneg hμε_re hμε_ne (m + 1)
        have hne2 := add_nat_ne_zero_of_re_nonneg hμ_re hμ_ne (m + 1)
        have hsub : (μ + (ε : ℂ)) / (μ + (ε : ℂ) + ((m + 1 : ℕ) : ℂ)) -
            μ / (μ + ((m + 1 : ℕ) : ℂ)) =
            (((m + 1 : ℕ) : ℂ) * (ε : ℂ)) /
              ((μ + (ε : ℂ) + ((m + 1 : ℕ) : ℂ)) * (μ + ((m + 1 : ℕ) : ℂ))) := by
          field_simp [hne1, hne2]; ring
        rw [hsub, norm_div, norm_mul, norm_mul, norm_natCast, norm_real, Real.norm_of_nonneg hε.le]
        have hge1 : ((m + 1 : ℕ) : ℝ) ≤ ‖μ + (ε : ℂ) + ((m + 1 : ℕ) : ℂ)‖ :=
          le_trans (by simp only [add_re, ofReal_re, natCast_re]; linarith) (re_le_norm _)
        have hge2 : (1 : ℝ) ≤ ‖μ + ((m + 1 : ℕ) : ℂ)‖ := le_trans (by
          simp only [add_re, natCast_re, Nat.cast_add, Nat.cast_one, one_re]
          linarith [Nat.cast_nonneg (α := ℝ) m]) (re_le_norm _)
        have hprod : ((m + 1 : ℕ) : ℝ) ≤
            ‖μ + (ε : ℂ) + ((m + 1 : ℕ) : ℂ)‖ * ‖μ + ((m + 1 : ℕ) : ℂ)‖ := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
        rw [div_le_iff₀ (mul_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2))]
        nlinarith
    have hpow_le := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.mp hz) k)
      (norm_nonneg (taylorCoeffZero f k))
    exact mul_le_mul hcoef_le hpow_le (by positivity) hε.le
  have hsum_norm : Summable (fun k : ℕ ↦
      ‖(μ + (ε : ℂ)) / (μ + (ε : ℂ) + (k : ℂ)) * taylorCoeffZero f k * z ^ k -
        μ / (μ + (k : ℂ)) * taylorCoeffZero f k * z ^ k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le (hnorm_sum.mul_left ε)
  rw [← hdiff.tsum_eq, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (hsum_norm.tsum_le_tsum hterm_le (hnorm_sum.mul_left ε))

/-- **Hallenbeck–Ruscheweyh linear differential subordination theorem (1975).** For `0 ≤ μ.re`,
`μ ≠ 0`, convex univalent `h` on `Metric.ball (0 : ℂ) 1`, and holomorphic `φ` on
`Metric.ball (0 : ℂ) 1` with `φ 0 = h 0`, if `φ z + μ⁻¹ * (z * deriv φ z) ≺ h`, then
`φ ≺ hallenbeckRuscheweyhTransform μ h` and `hallenbeckRuscheweyhTransform μ h ≺ h`. -/
theorem hallenbeckRuscheweyh_subordination {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0)
    {h φ : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hh_inj : Set.InjOn h (Metric.ball 0 1)) (hh_conv : Convex ℝ (h '' Metric.ball 0 1))
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = h 0)
    (hsub : IsSubordinate (fun z ↦ φ z + μ⁻¹ * (z * deriv φ z)) h) :
    IsSubordinate φ (hallenbeckRuscheweyhTransform μ h) ∧
      IsSubordinate (hallenbeckRuscheweyhTransform μ h) h := by
  have hpos_case : ∀ {ν : ℂ} (hν : 0 < ν.re) {ψ : ℂ → ℂ},
      DifferentiableOn ℂ ψ (Metric.ball 0 1) → ψ 0 = h 0 →
      IsSubordinate (fun z ↦ ψ z + ν⁻¹ * (z * deriv ψ z)) h →
      IsSubordinate ψ (hallenbeckRuscheweyhTransform ν h) ∧
        IsSubordinate (hallenbeckRuscheweyhTransform ν h) h := by
    intro ν hν ψ hψ hψ0 hψ_sub
    have hν_ne : ν ≠ 0 := fun h0 ↦ by simp [h0] at hν
    exact isSubordinate_of_ode_convex_image (F := fun _ ↦ ν) hh hh_inj hh_conv (fun _ _ ↦ hν)
      (differentiableOn_hallenbeckRuscheweyhTransform hν.le hν_ne hh)
      (injOn_hallenbeckRuscheweyhTransform hν.le hν_ne hh hh_inj hh_conv)
      (hallenbeckRuscheweyhTransform_zero hν_ne h)
      (fun z hz ↦ by
        rw [div_eq_inv_mul]
        exact hallenbeckRuscheweyhTransform_add_inv_mul_deriv hν.le hν_ne hh hz)
      hψ hψ0 (hψ_sub.congr_left fun _ _ ↦ by rw [div_eq_inv_mul])
  rcases hμ_re.lt_or_eq with hμ_pos | _
  · exact hpos_case hμ_pos hφ hφ0 hsub
  let g : ℂ → ℂ := fun z ↦ φ z + μ⁻¹ * (z * deriv φ z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hφ.add ((differentiableOn_const μ⁻¹).mul (differentiableOn_id.mul (hφ.deriv isOpen_ball)))
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let μn : ℕ → ℂ := fun n ↦ μ + (ε n : ℂ)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hμn_re : ∀ n : ℕ, 0 < (μn n).re := fun n ↦ by
    simp only [μn, add_re, ofReal_re]; linarith [hε_pos n]
  have hμn_ne : ∀ n : ℕ, μn n ≠ 0 := fun n h0 ↦ by have := hμn_re n; simp [h0] at this
  have hn_sub : ∀ n : ℕ,
      IsSubordinate (hallenbeckRuscheweyhTransform (μn n) g)
        (hallenbeckRuscheweyhTransform (μn n) h) ∧
      IsSubordinate (hallenbeckRuscheweyhTransform (μn n) h) h := fun n ↦
    hpos_case (hμn_re n)
      (differentiableOn_hallenbeckRuscheweyhTransform (hμn_re n).le (hμn_ne n) hg_diff)
      ((hallenbeckRuscheweyhTransform_zero (hμn_ne n) g).trans (by simp [g, hφ0]))
      (hsub.congr_left fun z hz ↦
        (hallenbeckRuscheweyhTransform_add_inv_mul_deriv (hμn_re n).le (hμn_ne n) hg_diff hz).symm)
  let q := hallenbeckRuscheweyhTransform μ h
  have hq_diff := differentiableOn_hallenbeckRuscheweyhTransform hμ_re hμ_ne hh
  have hq_inj := injOn_hallenbeckRuscheweyhTransform hμ_re hμ_ne hh hh_inj hh_conv
  have hq_sub : q '' Metric.ball 0 1 ⊆ h '' Metric.ball 0 1 :=
    subset_of_open_subset_closure_of_open_convex
      (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hh hh_inj) hh_conv
      ⟨h 0, mem_image_of_mem h (mem_ball_self one_pos)⟩
      (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hq_diff hq_inj) (by
        rintro _ ⟨z, hz, rfl⟩
        have hlim : Tendsto (fun n ↦ hallenbeckRuscheweyhTransform (μn n) h z) atTop (𝓝 (q z)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦
            norm_hallenbeck_sub_le hμ_re hμ_ne (hε_pos n) hh (norm_nonneg z)
              (mem_ball_zero_iff.mp hz) (mem_closedBall_zero_iff.mpr le_rfl)) ?_
          simpa using hε_lim.mul_const (∑' k : ℕ, ‖taylorCoeffZero h k‖ * ‖z‖ ^ k)
        exact mem_closure_of_tendsto hlim
          (Eventually.of_forall fun n ↦ (hn_sub n).2.image_subset (mem_image_of_mem _ hz)))
  have hφ_sub : φ '' Metric.ball 0 1 ⊆ q '' Metric.ball 0 1 := by
    rintro _ ⟨z, hz, rfl⟩
    let r : ℝ := ‖z‖; have hr1 : r < 1 := mem_ball_zero_iff.mp hz
    choose ω hω hω_eq using fun n ↦ isSubordinate_iff.mp (hn_sub n).1
    obtain ⟨w, hw_cb, σ, hσ_mono, hσ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) r).tendsto_subseq fun n ↦
        mem_closedBall_zero_iff.mpr ((hω n).norm_le_norm hz)
    have hw_ball := Metric.closedBall_subset_ball hr1 hw_cb
    have hφ_lim :
        Tendsto (fun j ↦ hallenbeckRuscheweyhTransform (μn (σ j)) g z) atTop (𝓝 (φ z)) := by
      rw [← hallenbeck_eq_of_ode hμ_re hμ_ne hφ hz, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦
        norm_hallenbeck_sub_le hμ_re hμ_ne (hε_pos (σ j)) hg_diff (norm_nonneg z) hr1
          (mem_closedBall_zero_iff.mpr le_rfl)) ?_
      simpa using (hε_lim.comp hσ_mono.tendsto_atTop).mul_const
        (∑' k : ℕ, ‖taylorCoeffZero g k‖ * r ^ k)
    have hq_unif : Tendsto (fun j ↦ hallenbeckRuscheweyhTransform (μn (σ j)) h (ω (σ j) z) -
        q (ω (σ j) z)) atTop (𝓝 (0 : ℂ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦
        norm_hallenbeck_sub_le hμ_re hμ_ne (hε_pos (σ j)) hh (norm_nonneg z) hr1
          (mem_closedBall_zero_iff.mpr ((hω (σ j)).norm_le_norm hz))) ?_
      simpa using (hε_lim.comp hσ_mono.tendsto_atTop).mul_const
        (∑' k : ℕ, ‖taylorCoeffZero h k‖ * r ^ k)
    have hq_tot : Tendsto (fun j ↦ hallenbeckRuscheweyhTransform (μn (σ j)) h (ω (σ j) z))
        atTop (𝓝 (q w)) := by
      have hadd := hq_unif.add
        ((hq_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds hw_ball)).tendsto.comp hσ_lim)
      rw [zero_add] at hadd
      exact hadd.congr fun _ ↦ by dsimp only [q, Function.comp_apply]; ring
    exact ⟨w, hw_ball, tendsto_nhds_unique hq_tot (hφ_lim.congr fun j ↦ hω_eq (σ j) hz)⟩
  exact ⟨isSubordinate_of_injOn hφ hq_diff hq_inj
      (hφ0.trans (hallenbeckRuscheweyhTransform_zero hμ_ne h).symm) hφ_sub,
    isSubordinate_of_injOn hq_diff hh hh_inj (hallenbeckRuscheweyhTransform_zero hμ_ne h) hq_sub⟩

/-- **Best-dominant optimality of `Complex.hallenbeckRuscheweyhTransform`.** Any `q` dominating
every holomorphic solution `ψ` of `ψ + μ⁻¹ z ψ' ≺ h` with `ψ 0 = h 0` is itself dominated by
`hallenbeckRuscheweyhTransform μ h`. -/
theorem hallenbeckRuscheweyh_bestDominant {μ : ℂ} (hμ_re : 0 ≤ μ.re) (hμ_ne : μ ≠ 0)
    {h q : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hq_dom : ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball 0 1) → ψ 0 = h 0 →
      IsSubordinate (fun z ↦ ψ z + μ⁻¹ * (z * deriv ψ z)) h → IsSubordinate ψ q) :
    IsSubordinate (hallenbeckRuscheweyhTransform μ h) q :=
  hq_dom (hallenbeckRuscheweyhTransform μ h)
    (differentiableOn_hallenbeckRuscheweyhTransform hμ_re hμ_ne hh)
    (hallenbeckRuscheweyhTransform_zero hμ_ne h)
    ((IsSubordinate.refl h).congr_left fun _ hz ↦
      (hallenbeckRuscheweyhTransform_add_inv_mul_deriv hμ_re hμ_ne hh hz).symm)

end Subordination

/-! ### Section 4: Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness for the Hallenbeck–Ruscheweyh transform and subordination:** on the convex
univalent disc map `h z = 1 + (1 / 2) * z`, `hallenbeckRuscheweyhTransform 1 h z = 1 + (1 / 4) * z`
throughout `Metric.ball (0 : ℂ) 1` and `1 + (1 / 4) * z ≺ 1 + (1 / 2) * z`. -/
theorem hallenbeckRuscheweyhTransform_one_add_half_id :
    Set.EqOn (hallenbeckRuscheweyhTransform 1 (fun z : ℂ ↦ 1 + (1 / 2 : ℂ) * z))
      (fun z : ℂ ↦ 1 + (1 / 4 : ℂ) * z) (Metric.ball 0 1) ∧
    IsSubordinate (fun z : ℂ ↦ 1 + (1 / 4 : ℂ) * z) (fun z : ℂ ↦ 1 + (1 / 2 : ℂ) * z) := by
  let h : ℂ → ℂ := fun z ↦ 1 + (1 / 2 : ℂ) * z
  let q : ℂ → ℂ := fun z ↦ 1 + (1 / 4 : ℂ) * z
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (differentiableOn_const 1).add ((differentiableOn_const (1 / 4 : ℂ)).mul differentiableOn_id)
  have hq_ode : Set.EqOn (fun z ↦ q z + (1 : ℂ)⁻¹ * (z * deriv q z)) h (Metric.ball 0 1) :=
    fun z _ ↦ by
      have hd : HasDerivAt q (1 / 4 : ℂ) z := by
        simpa [q] using ((hasDerivAt_id z).const_mul (1 / 4 : ℂ)).const_add 1
      dsimp only [q, h]; rw [hd.deriv]; ring
  have heq : Set.EqOn (hallenbeckRuscheweyhTransform 1 h) q (Metric.ball 0 1) := fun z hz ↦ by
    have hev : h =ᶠ[𝓝 (0 : ℂ)] fun w ↦ q w + (1 : ℂ)⁻¹ * (w * deriv q w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hq_ode.symm
    have hcongr : hallenbeckRuscheweyhTransform 1 h z =
        hallenbeckRuscheweyhTransform 1 (fun w ↦ q w + (1 : ℂ)⁻¹ * (w * deriv q w)) z := by
      simp only [hallenbeckRuscheweyhTransform_apply]
      congr 1 with n
      rw [taylorCoeffZero_def h, taylorCoeffZero_def (fun w ↦ q w + (1 : ℂ)⁻¹ * (w * deriv q w)),
        hev.iteratedDeriv_eq]
    rw [hcongr]
    exact hallenbeck_eq_of_ode (μ := 1) (by simp) one_ne_zero hq_diff hz
  refine ⟨heq, isSubordinate_iff.mpr ⟨fun z ↦ (1 / 2 : ℂ) * z, isSchwarzMap_iff.mpr
    ⟨(differentiableOn_const _).mul differentiableOn_id, fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_div, norm_one, norm_ofNat]
      linarith [mem_ball_zero_iff.mp hz], by simp⟩,
    fun z _ ↦ by dsimp only [Function.comp_apply, h, q]; ring⟩⟩

/-- **Sharpness witness for `0 ≤ μ.re` in Hallenbeck–Ruscheweyh subordination:** at `μ = -1`,
`h z = 1 + z` is convex univalent and `φ z = 1 + 2 * z` satisfies
`φ z + (-1)⁻¹ * (z * deriv φ z) = 1 ≺ h`, yet `¬ IsSubordinate φ h`. -/
theorem not_isSubordinate_add_two_mul_of_neg_one :
    IsSubordinate (fun z : ℂ ↦ (1 + 2 * z) + (-1 : ℂ)⁻¹ * (z * deriv (fun w ↦ 1 + 2 * w) z))
      (fun z : ℂ ↦ 1 + z) ∧
    ¬ IsSubordinate (fun z : ℂ ↦ 1 + 2 * z) (fun z : ℂ ↦ 1 + z) := by
  refine ⟨isSubordinate_iff.mpr ⟨fun _ ↦ 0, isSchwarzMap_zero, fun z _ ↦ ?_⟩, fun hsub ↦ ?_⟩
  · have hd : HasDerivAt (fun w : ℂ ↦ 1 + 2 * w) 2 z := by
      simpa using ((hasDerivAt_id z).const_mul (2 : ℂ)).const_add 1
    simp only [Function.comp_apply, hd.deriv]; ring
  · obtain ⟨w, hw, hweq⟩ := hsub.image_subset
      (mem_image_of_mem (fun z : ℂ ↦ 1 + 2 * z) (show (3 / 4 : ℂ) ∈ Metric.ball (0 : ℂ) 1 by
        rw [mem_ball_zero_iff]; norm_num))
    have hlt := mem_ball_zero_iff.mp hw
    rw [show w = (3 / 2 : ℂ) by linear_combination hweq] at hlt
    norm_num at hlt

end Witnesses

end Complex
