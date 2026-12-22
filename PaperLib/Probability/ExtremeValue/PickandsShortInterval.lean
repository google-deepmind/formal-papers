module

public import PaperLib.Probability.ExtremeValue.PickandsGridWindow
public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.Order.Monotone

/-!
# Short-Interval Pickands Asymptotics for Stationary Gaussian Processes

Establishes Pickands's short-interval exceedance asymptotic for centered stationary Gaussian
processes with locally regular covariance `ρ(t) = 1 - |t|^α + o(|t|^α)` (`0 < α ≤ 2`) on both
the level-`m` dyadic grid and the full interval `[0, S u^(-2/α)]`, strictly under standard Lean
axioms:

* `pickands_short_interval_grid_asymp`: short-interval exceedance asymptotic on the level-`m`
  dyadic grid of `[0, S u^(-2/α)]`, converging to `pickandsConstWindowGrid α S m`.
* `pickands_short_interval_asymp`: short-interval exceedance asymptotic on the full interval
  `[0, S u^(-2/α)]`, proved by conditioning on `Y 0` via `measureReal_indep_gaussian_change_var`,
  finite-dimensional Gaussian Portmanteau coupling via `gaussian_max_drift_portmanteau`, uniform
  dyadic chaining bounds, and dominated convergence.
* `ornsteinUhlenbeck_short_interval_asymp` and `exists_ornsteinUhlenbeck_short_interval_asymp`:
  concrete instantiation on the stationary Ornstein–Uhlenbeck process (`α = 1`).

## References

* J. Pickands III, *Upcrossing probabilities for stationary Gaussian processes*, Trans. Amer.
  Math. Soc. **145** (1969), 51–73.
* M. R. Leadbetter, G. Lindgren, H. Rootzén, *Extremes and Related Properties of Random
  Sequences and Processes*, Springer, 1983.
* V. I. Piterbarg, *Asymptotic Methods in the Theory of Gaussian Processes and Fields*,
  Amer. Math. Soc., 1996.
* Nikita Karagodin, Mikhail Lifshits, *On the distribution of the last exit time over a slowly
  growing linear boundary for a Gaussian process*, arXiv:2012.03222 (2020) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Local measurability and supremum helpers -/

section Helpers

private lemma measureReal_mono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s t : Set Ω} (h : s ≤ᵐ[P] t) : P.real s ≤ P.real t :=
  ENNReal.toReal_mono (measure_ne_top P t) (measure_mono_ae h)

private lemma probReal_le_one' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq probReal_univ

private lemma measurable_finset_sup' {ι α : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t _ ih =>
    by_cases ht : t.Nonempty
    · have h : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) :=
        funext fun _ ↦ Finset.sup'_insert ht _
      rw [h]; exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_singleton_self a)

private lemma aemeasurable_univ_sup' {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (hne : (Finset.univ : Finset ι).Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i, AEMeasurable (f i) P) :
    AEMeasurable (fun ω ↦ Finset.univ.sup' hne (fun i ↦ f i ω)) P :=
  (measurable_finset_sup' hne fun i _ ↦ (continuous_apply i).measurable).comp_aemeasurable
    (AEMeasurable.of_eval hf)

private lemma sSup_image_Icc_eq_iSup_dyadic {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    sSup (f '' Icc a b) =
      ⨆ d : (n : ℕ) × Fin (2 ^ n + 1), f (dyadicGridPoint a b d.1 d.2) := by
  have hbdd : BddAbove (f '' Icc a b) := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  have hle_d (d : (n : ℕ) × Fin (2 ^ n + 1)) :
      f (dyadicGridPoint a b d.1 d.2) ≤ sSup (f '' Icc a b) :=
    le_csSup hbdd ⟨_, dyadicGridPoint_mem_Icc hab d.1 d.2, rfl⟩
  have hbdd_d : BddAbove (range fun d : (n : ℕ) × Fin (2 ^ n + 1) ↦
      f (dyadicGridPoint a b d.1 d.2)) := ⟨_, by rintro _ ⟨d, rfl⟩; exact hle_d d⟩
  refine le_antisymm ?_ (ciSup_le hle_d)
  rw [sSup_image_Icc_eq_iSup_dyadicGridPoint hab hf]
  exact ciSup_le fun m ↦ Finset.sup'_le _ _ fun j _ ↦ le_ciSup hbdd_d ⟨m, j⟩

private lemma dyadicGridPoint_zero_mul (S δ : ℝ) (m : ℕ) (j : Fin (2 ^ m + 1)) :
    dyadicGridPoint 0 (S * δ) m j = δ * dyadicGridPoint 0 S m j := by
  simp only [dyadicGridPoint_apply, zero_add, sub_zero]; ring

private lemma sSup_image_affine_pos {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    sSup ((fun x ↦ c * x + d) '' S) = c * sSup S + d := by
  have hbdd' : BddAbove ((fun x ↦ c * x + d) '' S) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨c * M + d, by
      rintro _ ⟨x, hx, rfl⟩; linarith [mul_le_mul_of_nonneg_left (hM hx) hc.le]⟩
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ by
    linarith [mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc.le]) ?_
  have hle : sSup S ≤ (sSup ((fun x ↦ c * x + d) '' S) - d) / c :=
    csSup_le hne fun x hx ↦ (le_div_iff₀ hc).mpr <| by linarith [le_csSup hbdd' ⟨x, hx, rfl⟩]
  have hmul := mul_le_mul_of_nonneg_left hle hc.le
  rw [mul_div_cancel₀ _ hc.ne'] at hmul; linarith

end Helpers

/-! ### Stationary residual process and local covariance scaling -/

section ResidualAndScaling

private def stationaryResidual {Ω : Type*} (Y : ℝ → Ω → ℝ) (ρ : ℝ → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Y t ω - ρ t * Y 0 ω

private def rescaledDrift {Ω : Type*} (Y : ℝ → Ω → ℝ) (ρ : ℝ → ℝ) (α u w t : ℝ) (ω : Ω) : ℝ :=
  u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω -
    u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t)) + w * (1 - ρ (u ^ (-(2 / α)) * t))

private lemma continuous_rescaledDrift {Ω : Type*} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) {ω : Ω} (hω : Continuous (Y · ω)) (α u w : ℝ) :
    Continuous (fun t : ℝ ↦ rescaledDrift Y ρ α u w t ω) := by
  have h1 : Continuous (fun t : ℝ ↦ ρ (u ^ (-(2 / α)) * t)) :=
    hρ.comp (continuous_const.mul continuous_id)
  have h2 : Continuous (fun t : ℝ ↦ Y (u ^ (-(2 / α)) * t) ω) :=
    hω.comp (continuous_const.mul continuous_id)
  exact ((continuous_const.mul (h2.sub (h1.mul continuous_const))).sub
    (continuous_const.mul (continuous_const.sub h1))).add
    (continuous_const.mul (continuous_const.sub h1))

private lemma isGaussianProcess_sumElim_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) :
    IsGaussianProcess (Sum.elim (fun _ : Unit ↦ Y 0) (stationaryResidual Y ρ)) P := by
  classical
  refine hY.isGaussianProcess.of_isGaussianProcess fun s ↦ ?_
  cases s with
  | inl _ =>
      exact ⟨{0}, ContinuousLinearMap.proj ⟨0, Finset.mem_singleton_self 0⟩, fun _ ↦ by simp⟩
  | inr t => exact ⟨{t, 0}, ContinuousLinearMap.proj ⟨t, Finset.mem_insert_self t {0}⟩ -
      ρ t • ContinuousLinearMap.proj ⟨0, Finset.mem_insert_of_mem (Finset.mem_singleton_self 0)⟩,
      fun _ ↦ by simp [stationaryResidual]⟩

private lemma isGaussianProcess_residual {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) :
    IsGaussianProcess (stationaryResidual Y ρ) P :=
  (isGaussianProcess_sumElim_residual hY).comp_right Sum.inr

private lemma integral_residual_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (t : ℝ) :
    ∫ ω, stationaryResidual Y ρ t ω ∂P = 0 := by
  dsimp [stationaryResidual]
  rw [integral_sub (hY.integrable_eval t) ((hY.integrable_eval 0).const_mul _),
    integral_const_mul, hY.integral_eval t, hY.integral_eval 0, mul_zero, sub_zero]

private lemma covariance_residual_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (s t : ℝ) :
    cov[stationaryResidual Y ρ s, stationaryResidual Y ρ t; P] = ρ (s - t) - ρ s * ρ t := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hs := (hY.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have ht := (hY.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have h0 := (hY.isGaussianProcess.hasGaussianLaw_eval 0).memLp_two
  have htsub : MemLp (fun ω ↦ Y t ω - ρ t * Y 0 ω) 2 P := ht.sub (h0.const_mul _)
  change cov[fun ω ↦ Y s ω - ρ s * Y 0 ω, fun ω ↦ Y t ω - ρ t * Y 0 ω; P] = _
  rw [covariance_fun_sub_left hs (h0.const_mul _) htsub,
    covariance_fun_sub_right hs ht (h0.const_mul _),
    covariance_fun_sub_right (h0.const_mul _) ht (h0.const_mul _),
    covariance_const_mul_left, covariance_const_mul_left,
    covariance_const_mul_right, covariance_const_mul_right,
    hY.covariance_eval s t, hY.covariance_eval s 0, hY.covariance_eval 0 t,
    hY.covariance_eval 0 0, sub_zero, zero_sub, sub_self, hY.cov_even t, hρ0]; ring

private lemma integral_sub_sq_residual_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (s t : ℝ) :
    ∫ ω, (stationaryResidual Y ρ s ω - stationaryResidual Y ρ t ω) ^ 2 ∂P ≤
      2 * (1 - ρ (s - t)) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hR := isGaussianProcess_residual hY
  have hRs := (hR.hasGaussianLaw_eval s).memLp_two
  have hRt := (hR.hasGaussianLaw_eval t).memLp_two
  have hdiff_lp : MemLp (fun ω ↦ stationaryResidual Y ρ s ω - stationaryResidual Y ρ t ω) 2 P :=
    hRs.sub hRt
  have hvar_eq : ∫ ω, (stationaryResidual Y ρ s ω - stationaryResidual Y ρ t ω) ^ 2 ∂P =
      Var[fun ω ↦ stationaryResidual Y ρ s ω - stationaryResidual Y ρ t ω; P] := by
    rw [variance_eq_sub hdiff_lp]; simp only [Pi.pow_apply]
    rw [integral_sub (hRs.integrable one_le_two) (hRt.integrable one_le_two),
      integral_residual_eq_zero hY s, integral_residual_eq_zero hY t, sub_self,
      zero_pow two_ne_zero, sub_zero]
  rw [hvar_eq, ← covariance_self hdiff_lp.aemeasurable,
    covariance_fun_sub_left hRs hRt hdiff_lp,
    covariance_fun_sub_right hRs hRs hRt, covariance_fun_sub_right hRt hRs hRt,
    covariance_residual_eval hY hρ0 s s, covariance_residual_eval hY hρ0 s t,
    covariance_residual_eval hY hρ0 t s, covariance_residual_eval hY hρ0 t t,
    show t - s = -(s - t) by ring, hY.cov_even (s - t)]
  simp only [sub_self, hρ0]; nlinarith [sq_nonneg (ρ s - ρ t)]

private lemma indepFun_eval_zero_residual_pi {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (pt : ι → ℝ) :
    IndepFun (Y 0) (fun ω (i : ι) ↦ stationaryResidual Y ρ (pt i) ω) P := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hjoint : IsGaussianProcess
      (Sum.elim (fun _ : Unit ↦ Y 0) (fun i : ι ↦ stationaryResidual Y ρ (pt i))) P := by
    convert (isGaussianProcess_sumElim_residual hY).comp_right (Sum.map id pt)
    ext (u | i) ω <;> rfl
  have hcov0 : ∀ (_ : Unit) (i : ι), cov[Y 0, stationaryResidual Y ρ (pt i); P] = 0 :=
    fun _ i ↦ by
    have h0 := (hY.isGaussianProcess.hasGaussianLaw_eval 0).memLp_two
    have hi := (hY.isGaussianProcess.hasGaussianLaw_eval (pt i)).memLp_two
    change cov[Y 0, fun ω ↦ Y (pt i) ω - ρ (pt i) * Y 0 ω; P] = 0
    rw [covariance_fun_sub_right h0 hi (h0.const_mul _), covariance_const_mul_right,
      hY.covariance_eval 0 (pt i), hY.covariance_eval 0 0, zero_sub, sub_self,
      hY.cov_even, hρ0, mul_one, sub_self]
  exact (hjoint.indepFun_of_covariance_eq_zero (fun _ ↦ hY.aemeasurable 0)
    (fun i ↦ (isGaussianProcess_residual hY).aemeasurable (pt i)) hcov0).comp
    (measurable_pi_apply ()) measurable_id

private lemma continuous_cov_of_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} {α : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1) (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    Continuous ρ := by
  refine hY.continuous_cov_of_continuousAt_zero ?_
  have habs_lim : Tendsto (fun t : ℝ ↦ |t| ^ α) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, abs_zero, Real.zero_rpow hα0.ne'] using
      ((Real.continuous_rpow_const hα0.le).comp continuous_abs).tendsto 0
  have h1 := (hloc.trans_tendsto habs_lim).add ((tendsto_const_nhds (x := (1 : ℝ))).sub habs_lim)
  rw [ContinuousAt, hρ0]; simpa using h1

private lemma tendsto_rpow_neg_two_div {α : ℝ} (hα0 : 0 < α) :
    Tendsto (fun u : ℝ ↦ u ^ (-(2 / α))) atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop (div_pos two_pos hα0)

private lemma sq_mul_rpow_delta {α u x : ℝ} (hα0 : 0 < α) (hu : 0 < u) (hx : 0 ≤ x) :
    u ^ 2 * (u ^ (-(2 / α)) * x) ^ α = x ^ α := by
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hu _).le hx,
    ← Real.rpow_mul hu.le, show -(2 / α) * α = -(2 : ℝ) by field_simp [hα0.ne'],
    Real.rpow_neg hu.le, Real.rpow_two, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hu.ne'),
    one_mul]

private lemma eventually_local_cov_bounds {ρ : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t| ≤ η →
      0 ≤ 1 - ρ t ∧ 1 - ρ t ≤ 2 * |t| ^ α ∧ (1 / 2 : ℝ) ≤ ρ t := by
  obtain ⟨η₁, hη₁, hball⟩ := Metric.eventually_nhds_iff.mp
    (hloc.bound (by norm_num : (0 : ℝ) < 1 / 2))
  set η : ℝ := min (η₁ / 2) ((1 / 4 : ℝ) ^ (1 / α))
  refine ⟨η, lt_min (half_pos hη₁) (Real.rpow_pos_of_pos (by norm_num) _), fun t ht ↦ ?_⟩
  have hb := hball (by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt ht (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₁)))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) α)] at hb
  have hpow_le : |t| ^ α ≤ 1 / 4 := by
    calc |t| ^ α ≤ ((1 / 4 : ℝ) ^ (1 / α)) ^ α :=
          Real.rpow_le_rpow (abs_nonneg t) (ht.trans (min_le_right _ _)) hα0.le
      _ = 1 / 4 := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hα0.ne', Real.rpow_one]
  exact ⟨by linarith [(abs_le.mp hb).2, Real.rpow_nonneg (abs_nonneg t) α],
    by linarith [(abs_le.mp hb).1, Real.rpow_nonneg (abs_nonneg t) α],
    by linarith [(abs_le.mp hb).1, hpow_le]⟩

private lemma eventually_sq_mul_one_sub_cov_close {ρ : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ x : ℝ, |x| ≤ M →
      |u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * x)) - |x| ^ α| < ε := by
  set c : ℝ := ε / (M ^ α + 1)
  have hc : 0 < c := div_pos hε (by positivity)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (hloc.bound hc)
  have hlim : Tendsto (fun u : ℝ ↦ u ^ (-(2 / α)) * M) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_two_div hα0).mul_const M
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (gt_mem_nhds hη)] with u hu hδM x hx
  have hδ_pos : 0 < u ^ (-(2 / α)) := Real.rpow_pos_of_pos hu _
  have hb := @hball (u ^ (-(2 / α)) * x) (by
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx hδ_pos.le) hδM)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) α)] at hb
  have hpow : u ^ 2 * |u ^ (-(2 / α)) * x| ^ α = |x| ^ α := by
    rw [abs_mul, abs_of_pos hδ_pos]; exact sq_mul_rpow_delta hα0 hu (abs_nonneg x)
  rw [show u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * x)) - |x| ^ α =
      -(u ^ 2 * (ρ (u ^ (-(2 / α)) * x) - (1 - |u ^ (-(2 / α)) * x| ^ α))) by rw [← hpow]; ring,
    abs_neg, abs_mul, abs_of_pos (sq_pos_of_pos hu)]
  calc u ^ 2 * |ρ (u ^ (-(2 / α)) * x) - (1 - |u ^ (-(2 / α)) * x| ^ α)|
      ≤ u ^ 2 * (c * |u ^ (-(2 / α)) * x| ^ α) := mul_le_mul_of_nonneg_left hb (sq_nonneg u)
    _ = c * |x| ^ α := by rw [← hpow]; ring
    _ ≤ c * M ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg x) hx hα0.le) hc.le
    _ < ε := by
        dsimp [c]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < M ^ α + 1)]
        nlinarith [Real.rpow_nonneg hM α]

private lemma tendsto_sq_mul_one_sub_cov_delta {ρ : ℝ → ℝ} {α : ℝ} (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) (x : ℝ) :
    Tendsto (fun u : ℝ ↦ u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * x))) atTop (𝓝 (|x| ^ α)) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ eventually_atTop.mp <|
    (eventually_sq_mul_one_sub_cov_close hα0 hloc (abs_nonneg x) hε).mono fun _ hu ↦
      by rw [Real.dist_eq]; exact hu x le_rfl

private lemma eventually_uniform_drift_close {ρ : ℝ → ℝ} {α S : ℝ} (hα0 : 0 < α) (hS : 0 < S)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    (w : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop, ∀ t ∈ Icc 0 S,
      |(-u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t)) + w * (1 - ρ (u ^ (-(2 / α)) * t))) -
        (-(t ^ α))| ≤ ε := by
  obtain ⟨η, hη, hcov⟩ := eventually_local_cov_bounds hα0 hloc
  have hlim1 : Tendsto (fun u : ℝ ↦ u ^ (-(2 / α)) * S) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_two_div hα0).mul_const S
  have hlim2 : Tendsto (fun u : ℝ ↦ |w| * (2 * (u ^ (-(2 / α)) * S) ^ α)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun u : ℝ ↦ (u ^ (-(2 / α)) * S) ^ α) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow hα0.ne'] using
        ((Real.continuous_rpow_const hα0.le).tendsto 0).comp hlim1
    simpa using (h0.const_mul 2).const_mul |w|
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_sq_mul_one_sub_cov_close hα0 hloc hS.le (half_pos hε),
    hlim1.eventually (gt_mem_nhds hη), hlim2.eventually (gt_mem_nhds (half_pos hε))] with
      u hu hsq hδS hw_small t ht
  have hδ_pos : 0 < u ^ (-(2 / α)) := Real.rpow_pos_of_pos hu _
  have hδt_nn : 0 ≤ u ^ (-(2 / α)) * t := mul_nonneg hδ_pos.le ht.1
  have hδt_le : u ^ (-(2 / α)) * t ≤ u ^ (-(2 / α)) * S :=
    mul_le_mul_of_nonneg_left ht.2 hδ_pos.le
  have ht1 : |u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t)) - t ^ α| ≤ ε / 2 := by
    have := hsq t (by rw [abs_of_nonneg ht.1]; exact ht.2)
    rw [abs_of_nonneg ht.1] at this; exact this.le
  have hcb := hcov _ (by rw [abs_of_nonneg hδt_nn]; exact hδt_le.trans hδS.le)
  have ht2 : |w * (1 - ρ (u ^ (-(2 / α)) * t))| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg hcb.1]
    have h1 : 1 - ρ (u ^ (-(2 / α)) * t) ≤ 2 * (u ^ (-(2 / α)) * t) ^ α := by
      simpa [abs_of_nonneg hδt_nn] using hcb.2.1
    calc |w| * (1 - ρ (u ^ (-(2 / α)) * t))
        ≤ |w| * (2 * (u ^ (-(2 / α)) * S) ^ α) := mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδt_nn hδt_le hα0.le)
              zero_le_two)) (abs_nonneg w)
      _ ≤ ε / 2 := hw_small.le
  have htri := abs_add_le (-(u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t)) - t ^ α))
    (w * (1 - ρ (u ^ (-(2 / α)) * t)))
  rw [abs_neg] at htri
  have heq : (-u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t)) + w * (1 - ρ (u ^ (-(2 / α)) * t))) -
      (-(t ^ α)) = -(u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t)) - t ^ α) +
      w * (1 - ρ (u ^ (-(2 / α)) * t)) := by ring
  rw [heq]; linarith

private lemma tendsto_rescaled_residual_cov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} {α : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1) (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Tendsto
      (fun u : ℝ ↦
        cov[fun ω ↦ u * stationaryResidual Y ρ (u ^ (-(2 / α)) * s) ω,
            fun ω ↦ u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω; P])
      atTop (𝓝 (2 * fbmCov (α / 2) s.toNNReal t.toNNReal)) := by
  have hcov_eq (u : ℝ) :
      cov[fun ω ↦ u * stationaryResidual Y ρ (u ^ (-(2 / α)) * s) ω,
          fun ω ↦ u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω; P] =
        u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * s)) + u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t)) -
        u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * (s - t))) -
        (u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * s))) * (1 - ρ (u ^ (-(2 / α)) * t)) := by
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_residual_eval hY hρ0,
      show u ^ (-(2 / α)) * s - u ^ (-(2 / α)) * t = u ^ (-(2 / α)) * (s - t) by ring]; ring
  simp_rw [hcov_eq]
  have h1 := tendsto_sq_mul_one_sub_cov_delta hα0 hloc s
  have h2 := tendsto_sq_mul_one_sub_cov_delta hα0 hloc t
  have h3 := tendsto_sq_mul_one_sub_cov_delta hα0 hloc (s - t)
  have h4 : Tendsto (fun u : ℝ ↦ 1 - ρ (u ^ (-(2 / α)) * t)) atTop (𝓝 0) := by
    have hρ_lim : Tendsto (fun u : ℝ ↦ ρ (u ^ (-(2 / α)) * t)) atTop (𝓝 1) := by
      rw [← hρ0]
      exact ((continuous_cov_of_local hY hρ0 hα0 hloc).tendsto 0).comp
        (by simpa using (tendsto_rpow_neg_two_div hα0).mul_const t)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ_lim
  convert ((h1.add h2).sub h3).sub (h1.mul h4) using 2
  rw [fbmCov_apply, Real.coe_toNNReal s hs, Real.coe_toNNReal t ht,
    show 2 * (α / 2) = α by ring, abs_of_nonneg hs, abs_of_nonneg ht, abs_sub_comm]; ring

private lemma pickands_dom_integrable {α S : ℝ} (hα0 : 0 < α) (hS : 0 < S) :
    Integrable (fun w : ℝ ↦ if w ≤ 0 then exp w
      else max 4 (exp (4 / α)) * exp (w - (dyadicChainingRate α / (16 * S ^ α)) * w ^ 2))
      volume := by
  set C₀ : ℝ := max 4 (exp (4 / α))
  set c₀ : ℝ := dyadicChainingRate α / (16 * S ^ α)
  have hc₀ : 0 < c₀ := div_pos (dyadicChainingRate_pos hα0) (by positivity)
  have h1 : IntegrableOn (fun w : ℝ ↦ if w ≤ 0 then exp w else C₀ * exp (w - c₀ * w ^ 2))
      (Iic 0) volume :=
    (integrableOn_exp_Iic 0).congr_fun (fun w hw ↦ by simp [Set.mem_Iic.mp hw]) measurableSet_Iic
  have hgauss : Integrable (fun w : ℝ ↦ C₀ * exp (w - c₀ * w ^ 2)) volume :=
    (((integrable_exp_neg_mul_sq hc₀).comp_sub_right (2 * c₀)⁻¹).const_mul
      (C₀ * exp (1 / (4 * c₀)))).congr (.of_forall fun w ↦ by
        dsimp only; rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hc₀.ne']; ring)
  have h2 : IntegrableOn (fun w : ℝ ↦ if w ≤ 0 then exp w else C₀ * exp (w - c₀ * w ^ 2))
      (Ioi 0) volume :=
    hgauss.integrableOn.congr_fun
      (fun w hw ↦ by simp [not_le.mpr (Set.mem_Ioi.mp hw)]) measurableSet_Ioi
  have hunion := h1.union h2; rwa [Iic_union_Ioi, integrableOn_univ] at hunion

private lemma grid_tail_portmanteau_bounds {Ω ΩB : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ΩB] {P : Measure Ω} {PB : Measure ΩB} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {B : ℝ≥0 → ΩB → ℝ} {α S : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1) (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    (hS : 0 < S) (hB : IsFractionalBrownianMotion (α / 2) B PB) (m : ℕ) (w y : ℝ)
    {η : ℝ} (hη : 0 < η) :
    (∀ᶠ u : ℝ in atTop,
      PB.real {ω | y < pickandsDriftGridMax α S m B ω} - η ≤
        P.real {ω | y ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
          rescaledDrift Y ρ α u w (dyadicGridPoint 0 S m j) ω)}) ∧
    (∀ᶠ u : ℝ in atTop,
      P.real {ω | y ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
        rescaledDrift Y ρ α u w (dyadicGridPoint 0 S m j) ω)} ≤
        PB.real {ω | y ≤ pickandsDriftGridMax α S m B ω} + η) := by
  let N : ℕ := 2 ^ m + 1
  let t : Fin N → ℝ := dyadicGridPoint 0 S m
  have ht_nn (j : Fin N) : 0 ≤ t j := (dyadicGridPoint_mem_Icc hS.le m j).1
  let X (u : ℝ) (j : Fin N) (ω : Ω) : ℝ := u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t j) ω
  have hX_gp (u : ℝ) : IsGaussianProcess (X u) P :=
    (isGaussianProcess_residual hY).of_isGaussianProcess fun j ↦
      ⟨{u ^ (-(2 / α)) * t j}, u • ContinuousLinearMap.proj ⟨_, Finset.mem_singleton_self _⟩,
        fun _ ↦ by simp [X]⟩
  have hX_mean (u : ℝ) (j : Fin N) : ∫ ω, X u j ω ∂P = 0 := by
    dsimp [X]; rw [integral_const_mul, integral_residual_eq_zero hY, mul_zero]
  let V (j : Fin N) (ω : ΩB) : ℝ := Real.sqrt 2 * B (t j).toNNReal ω
  have hV_gp : IsGaussianProcess V PB :=
    hB.isGaussianProcess.of_isGaussianProcess fun j ↦
      ⟨{(t j).toNNReal}, Real.sqrt 2 • ContinuousLinearMap.proj ⟨_, Finset.mem_singleton_self _⟩,
        fun _ ↦ by simp [V]⟩
  have hV_mean (j : Fin N) : ∫ ω, V j ω ∂PB = 0 := by
    dsimp [V]; rw [integral_const_mul, hB.integral_eval, mul_zero]
  let d (u : ℝ) (j : Fin N) : ℝ :=
    -u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t j)) + w * (1 - ρ (u ^ (-(2 / α)) * t j))
  let d₀ (j : Fin N) : ℝ := -(t j) ^ α
  have hcov (i j : Fin N) :
      Tendsto (fun u ↦ cov[X u i, X u j; P]) atTop (𝓝 cov[V i, V j; PB]) := by
    have hVcov : cov[V i, V j; PB] = 2 * fbmCov (α / 2) (t i).toNNReal (t j).toNNReal := by
      dsimp only [V]
      rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval,
        ← mul_assoc, Real.mul_self_sqrt zero_le_two]
    rw [hVcov]; exact tendsto_rescaled_residual_cov hY hρ0 hα0 hloc (ht_nn i) (ht_nn j)
  have hd (j : Fin N) : Tendsto (fun u ↦ d u j) atTop (𝓝 (d₀ j)) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ eventually_atTop.mp <|
      (eventually_uniform_drift_close hα0 hS hloc w (half_pos hε)).mono fun _ hu ↦
        lt_of_le_of_lt (hu (t j) (dyadicGridPoint_mem_Icc hS.le m j)) (half_lt_self hε)
  have ⟨hlow, hupp⟩ := gaussian_max_drift_portmanteau hX_gp hX_mean hV_gp hV_mean hcov hd y hη
  have hXeq (u : ℝ) (ω : Ω) :
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ X u j ω + d u j) =
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦
          rescaledDrift Y ρ α u w (t j) ω) :=
    Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by dsimp only [X, d, rescaledDrift]; ring
  have hVeq (ω : ΩB) :
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ V j ω + d₀ j) =
        pickandsDriftGridMax α S m B ω := by
    rw [pickandsDriftGridMax_apply]
    exact Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by
      dsimp only [V, d₀, t]; exact (sub_eq_add_neg _ _).symm
  simp_rw [hXeq, hVeq] at hlow hupp
  exact ⟨hlow, hupp⟩

end ResidualAndScaling

/-! ### Short-interval Pickands asymptotics -/

section ShortIntervalAsymptotics

private lemma tendsto_pdf_div_u_div_gaussianQ :
    Tendsto (fun u : ℝ ↦ (gaussianPDFReal 0 1 u / u) / gaussianQ u) atTop (𝓝 1) := by
  have hlim : Tendsto (fun u : ℝ ↦ (u * millsRatio u)⁻¹) atTop (𝓝 1) := by
    simpa [inv_one] using tendsto_mul_millsRatio_atTop.inv₀ one_ne_zero
  refine hlim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
  dsimp only
  rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal]
  have hpdf : gaussianPDFReal 0 1 u ≠ 0 := (gaussianPDFReal_pos 0 (1 : ℝ≥0) u one_ne_zero).ne'
  field_simp [hu.ne', hpdf, millsRatio_ne_zero u]

private lemma tendsto_exp_sub_sq_div (w : ℝ) :
    Tendsto (fun u : ℝ ↦ exp (w - w ^ 2 / (2 * u ^ 2))) atTop (𝓝 (exp w)) := by
  have hdiv : Tendsto (fun u : ℝ ↦ w ^ 2 / (2 * u ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).const_mul_atTop zero_lt_two)
  have hsub : Tendsto (fun u : ℝ ↦ w - w ^ 2 / (2 * u ^ 2)) atTop (𝓝 w) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := w)).sub hdiv
  exact (Real.continuous_exp.tendsto w).comp hsub

private lemma eventually_rescaled_residual_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} {α S : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1) (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) (hS : 0 < S) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ≥ u₀,
      (∀ t ∈ Icc 0 S, (1 / 2 : ℝ) ≤ ρ (u ^ (-(2 / α)) * t)) ∧
      (∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
        ∫ ω, (u * stationaryResidual Y ρ (u ^ (-(2 / α)) * s) ω -
          u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω) ^ 2 ∂P ≤ 4 * |s - t| ^ α) ∧
      (∀ w : ℝ, exp (w - w ^ 2 / (2 * u ^ 2)) *
        P.real {ω | w ≤ sSup ((fun t : ℝ ↦ rescaledDrift Y ρ α u w t ω) '' Icc 0 S)} ≤
        if w ≤ 0 then exp w
        else max 4 (exp (4 / α)) * exp (w - (dyadicChainingRate α / (16 * S ^ α)) * w ^ 2)) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hcont_ρ := continuous_cov_of_local hY hρ0 hα0 hloc
  obtain ⟨η, hη, hcov⟩ := eventually_local_cov_bounds hα0 hloc
  obtain ⟨u₁, hu₁⟩ := eventually_atTop.mp
    ((by simpa using (tendsto_rpow_neg_two_div hα0).mul_const S :
      Tendsto (fun u : ℝ ↦ u ^ (-(2 / α)) * S) atTop (𝓝 0)).eventually (gt_mem_nhds hη))
  refine ⟨max u₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hu)
  have hδ_pos : 0 < u ^ (-(2 / α)) := Real.rpow_pos_of_pos hu_pos _
  have hδS : u ^ (-(2 / α)) * S < η := hu₁ u ((le_max_left _ _).trans hu)
  have hρ_half : ∀ t ∈ Icc 0 S, (1 / 2 : ℝ) ≤ ρ (u ^ (-(2 / α)) * t) := fun t ht ↦
    (hcov _ (by
      rw [abs_of_nonneg (mul_nonneg hδ_pos.le ht.1)]
      exact (mul_le_mul_of_nonneg_left ht.2 hδ_pos.le).trans hδS.le)).2.2
  have hvar : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ∫ ω, (u * stationaryResidual Y ρ (u ^ (-(2 / α)) * s) ω -
        u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω) ^ 2 ∂P ≤ 4 * |s - t| ^ α := by
    intro s hs t ht
    rw [show (fun ω ↦ (u * stationaryResidual Y ρ (u ^ (-(2 / α)) * s) ω -
        u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω) ^ 2) =
        fun ω ↦ u ^ 2 * (stationaryResidual Y ρ (u ^ (-(2 / α)) * s) ω -
          stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω) ^ 2 from funext fun _ ↦ by ring,
      integral_const_mul]
    have hle_diff : |u ^ (-(2 / α)) * s - u ^ (-(2 / α)) * t| ≤ η := by
      rw [← mul_sub, abs_mul, abs_of_pos hδ_pos]
      have hst : |s - t| ≤ S := abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      exact (mul_le_mul_of_nonneg_left hst hδ_pos.le).trans hδS.le
    have hpow : u ^ 2 * |u ^ (-(2 / α)) * s - u ^ (-(2 / α)) * t| ^ α = |s - t| ^ α := by
      rw [← mul_sub, abs_mul, abs_of_pos hδ_pos]
      exact sq_mul_rpow_delta hα0 hu_pos (abs_nonneg _)
    calc u ^ 2 * ∫ ω, (stationaryResidual Y ρ (u ^ (-(2 / α)) * s) ω -
            stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω) ^ 2 ∂P
        ≤ u ^ 2 * (2 * (1 - ρ (u ^ (-(2 / α)) * s - u ^ (-(2 / α)) * t))) :=
            mul_le_mul_of_nonneg_left (integral_sub_sq_residual_le hY hρ0 _ _) (sq_nonneg u)
      _ ≤ u ^ 2 * (2 * (2 * |u ^ (-(2 / α)) * s - u ^ (-(2 / α)) * t| ^ α)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hcov _ hle_diff).2.1 zero_le_two) (sq_nonneg u)
      _ = 4 * |s - t| ^ α := by rw [← hpow]; ring
  refine ⟨hρ_half, hvar, fun w ↦ ?_⟩
  have hexp_le : exp (w - w ^ 2 / (2 * u ^ 2)) ≤ exp w :=
    exp_le_exp.mpr (by linarith [div_nonneg (sq_nonneg w) (by positivity : (0 : ℝ) ≤ 2 * u ^ 2)])
  by_cases hw : w ≤ 0
  · simp only [hw, ↓reduceIte]
    exact (mul_le_of_le_one_right (exp_pos _).le (probReal_le_one' _)).trans hexp_le
  · simp only [hw, ↓reduceIte]
    have hw_pos : 0 < w := not_le.mp hw
    let Xu : ℝ → Ω → ℝ := fun t ω ↦ u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω
    have hXu_gp : IsGaussianProcess Xu P :=
      (isGaussianProcess_residual hY).of_isGaussianProcess fun t ↦
        ⟨{u ^ (-(2 / α)) * t}, u • ContinuousLinearMap.proj ⟨_, Finset.mem_singleton_self _⟩,
          fun _ ↦ by simp [Xu]⟩
    have hXu_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Xu t ω) (Icc 0 S) :=
      hY.ae_continuous.mono fun ω hω ↦
        (continuous_const.mul ((hω.comp (continuous_const.mul continuous_id)).sub
          ((hcont_ρ.comp (continuous_const.mul continuous_id)).mul
            continuous_const))).continuousOn
    have hsub_ae :
        P.real {ω | w ≤ sSup ((fun t : ℝ ↦ rescaledDrift Y ρ α u w t ω) '' Icc 0 S)} ≤
        P.real {ω | w / 2 ≤ sSup ((fun t : ℝ ↦ |Xu t ω - Xu 0 ω|) '' Icc 0 S)} :=
      measureReal_mono_ae (hXu_cont.mono fun ω hω hge ↦ by
        dsimp only [mem_ofPred_eq] at hge ⊢
        have hbdd_abs := (isCompact_Icc.image_of_continuousOn
          ((hω.sub (continuousOn_const (c := Xu 0 ω))).abs)).bddAbove
        have hXu0 : Xu 0 ω = 0 := by simp [Xu, stationaryResidual, hρ0]
        have hsup_le : sSup ((fun t : ℝ ↦ rescaledDrift Y ρ α u w t ω) '' Icc 0 S) ≤
            sSup ((fun t : ℝ ↦ |Xu t ω - Xu 0 ω|) '' Icc 0 S) + w / 2 :=
          csSup_le ((nonempty_Icc.mpr hS.le).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ by
            have h1ρ_nn : 0 ≤ 1 - ρ (u ^ (-(2 / α)) * t) := by
              linarith [(abs_le.mp (hY.abs_cov_le_cov_zero (u ^ (-(2 / α)) * t))).2, hρ0]
            have h1ρ_half : 1 - ρ (u ^ (-(2 / α)) * t) ≤ 1 / 2 := by linarith [hρ_half t ht]
            have hX_le : Xu t ω ≤ sSup ((fun t : ℝ ↦ |Xu t ω - Xu 0 ω|) '' Icc 0 S) :=
              (le_abs_self _).trans <| by
                rw [show |Xu t ω| = |Xu t ω - Xu 0 ω| by rw [hXu0, sub_zero]]
                exact le_csSup hbdd_abs ⟨t, ht, rfl⟩
            dsimp only [rescaledDrift, Xu] at hX_le ⊢; nlinarith
        linarith)
    have htail := gaussian_sup_sub_left_tail hXu_gp hS (by norm_num : (0 : ℝ) < 4) hα0
      (fun t _ ↦ by dsimp [Xu]; rw [integral_const_mul, integral_residual_eq_zero hY, mul_zero])
      hXu_cont hvar (r := w / 2) (by linarith)
    rw [sub_zero] at htail
    calc exp (w - w ^ 2 / (2 * u ^ 2)) *
            P.real {ω | w ≤ sSup ((fun t : ℝ ↦ rescaledDrift Y ρ α u w t ω) '' Icc 0 S)}
        ≤ exp w * (max 4 (exp (4 / α)) *
            exp (-(dyadicChainingRate α / (4 * S ^ α)) * (w / 2) ^ 2)) :=
            mul_le_mul hexp_le (hsub_ae.trans htail) measureReal_nonneg (exp_pos w).le
      _ = max 4 (exp (4 / α)) * exp (w - (dyadicChainingRate α / (16 * S ^ α)) * w ^ 2) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **Short-interval Pickands asymptotic on the level-`m` dyadic grid**: for a centered stationary
Gaussian process `Y` with `ρ 0 = 1` and `ρ t = 1 - |t|^α + o(|t|^α)` as `t → 0` (`0 < α ≤ 2`),
the exceedance probability of the maximum over the level-`m` dyadic grid of `[0, S u^(-2/α)]`
divided by `gaussianQ u` converges to `pickandsConstWindowGrid α S m` as `u → ∞`. -/
theorem pickands_short_interval_grid_asymp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α S : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    (hS : 0 < S) (m : ℕ) :
    Tendsto
      (fun u : ℝ ↦
        P.real {ω | u ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m + 1) ↦
          Y (dyadicGridPoint 0 (S * u ^ (-(2 / α))) m j) ω)} / gaussianQ u)
      atTop (𝓝 (pickandsConstWindowGrid α S m)) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hcont_ρ := continuous_cov_of_local hY hρ0 hα0 hloc
  obtain ⟨PB, _, B, hB, _⟩ := exists_continuous_isFractionalBrownianMotion
    (H := α / 2) (by linarith) (by linarith)
  obtain ⟨u₀, hu₀, hdom_all⟩ := eventually_rescaled_residual_tail_bound hY hρ0 hα0 hloc hS
  let N : ℕ := 2 ^ m + 1
  let t : Fin N → ℝ := dyadicGridPoint 0 S m
  let M_grid (u w : ℝ) (ω : Ω) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun j : Fin N ↦ rescaledDrift Y ρ α u w (t j) ω
  let F_u (u w : ℝ) : ℝ := exp (w - w ^ 2 / (2 * u ^ 2)) * P.real {ω | w ≤ M_grid u w ω}
  let F₀ (w : ℝ) : ℝ := exp w * PB.real {ω | w ≤ pickandsDriftGridMax α S m B ω}
  have hcond (u : ℝ) (hu : 0 < u) :
      P.real {ω | u ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦
        Y (dyadicGridPoint 0 (S * u ^ (-(2 / α))) m j) ω)} =
        (gaussianPDFReal 0 1 u / u) * ∫ w : ℝ, F_u u w := by
    let Z : Ω → (Fin N → ℝ) := fun ω j ↦ stationaryResidual Y ρ (u ^ (-(2 / α)) * t j) ω
    let E : Set (ℝ × (Fin N → ℝ)) :=
      {p | u ≤ Finset.univ.sup' Finset.univ_nonempty fun j : Fin N ↦
        ρ (u ^ (-(2 / α)) * t j) * p.1 + p.2 j}
    have hE : MeasurableSet E :=
      measurableSet_le measurable_const (measurable_finset_sup' Finset.univ_nonempty fun j _ ↦
        (measurable_const.mul measurable_fst).add ((measurable_pi_apply j).comp measurable_snd))
    have hcv := measureReal_indep_gaussian_change_var (by simpa [hρ0] using hY.hasLaw_eval 0)
      (AEMeasurable.of_eval fun j ↦ (isGaussianProcess_residual hY).aemeasurable _)
      (indepFun_eval_zero_residual_pi hY hρ0 (fun j ↦ u ^ (-(2 / α)) * t j)) hE hu
    have hLHS : {ω | u ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦
        Y (dyadicGridPoint 0 (S * u ^ (-(2 / α))) m j) ω)} = {ω | (Y 0 ω, Z ω) ∈ E} := by
      ext ω; simp only [mem_ofPred_eq, E, Z, stationaryResidual]
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦
          Y (dyadicGridPoint 0 (S * u ^ (-(2 / α))) m j) ω) =
          Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦
            ρ (u ^ (-(2 / α)) * t j) * Y 0 ω +
              (Y (u ^ (-(2 / α)) * t j) ω - ρ (u ^ (-(2 / α)) * t j) * Y 0 ω)) :=
        Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by
          rw [dyadicGridPoint_zero_mul]; ring
      rw [hsup]
    rw [hLHS, hcv]; congr 1
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [F_u]; congr 1; refine measureReal_congr (.of_forall fun ω ↦ ?_)
    simp only [E, M_grid, rescaledDrift]
    let g (j : Fin N) : ℝ := ρ (u ^ (-(2 / α)) * t j) * (u - w / u) +
      stationaryResidual Y ρ (u ^ (-(2 / α)) * t j) ω
    have haff : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦
        u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t j) ω -
          u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t j)) + w * (1 - ρ (u ^ (-(2 / α)) * t j))) =
        Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ u * g j + (w - u ^ 2)) :=
      Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ by dsimp [g]; field_simp [hu.ne']; ring
    have hsup_eq : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u * g j + (w - u ^ 2)) =
        u * Finset.univ.sup' Finset.univ_nonempty g + (w - u ^ 2) := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦
        by nlinarith [Finset.le_sup' g (Finset.mem_univ j)]) ?_
      have h2 : Finset.univ.sup' Finset.univ_nonempty g ≤
          (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ u * g j + (w - u ^ 2)) -
            (w - u ^ 2)) / u := Finset.sup'_le _ _ fun j _ ↦ (le_div_iff₀ hu).mpr <| by
        linarith [Finset.le_sup' (fun j ↦ u * g j + (w - u ^ 2)) (Finset.mem_univ j)]
      have h3 := mul_le_mul_of_nonneg_left h2 hu.le
      rw [mul_div_cancel₀ _ hu.ne'] at h3; linarith
    dsimp only [mem_ofPred_eq]; rw [haff, hsup_eq]; constructor <;> intro h <;> nlinarith
  have hint_lim : Tendsto (fun u : ℝ ↦ ∫ w : ℝ, F_u u w) atTop (𝓝 (∫ w : ℝ, F₀ w)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (pickands_dom_integrable hα0 hS) ?_
    · filter_upwards [eventually_ge_atTop u₀] with u hu
      have hρ_half := (hdom_all u hu).1
      have hanti : Antitone (fun w : ℝ ↦ P.real {ω | w ≤ M_grid u w ω}) := fun w₁ w₂ hw ↦
        measureReal_mono fun ω hω ↦ by
          dsimp only [mem_ofPred_eq] at hω ⊢
          have hsub_le : M_grid u w₂ ω - w₂ ≤ M_grid u w₁ ω - w₁ := by
            rw [sub_le_iff_le_add]
            refine Finset.sup'_le _ _ fun j _ ↦ ?_
            have hρ_nn : 0 ≤ ρ (u ^ (-(2 / α)) * t j) :=
              by linarith [hρ_half (t j) (dyadicGridPoint_mem_Icc hS.le m j)]
            have hj := Finset.le_sup' (fun j ↦ rescaledDrift Y ρ α u w₁ (t j) ω)
              (Finset.mem_univ j)
            dsimp only [M_grid, rescaledDrift] at hj ⊢; nlinarith
          linarith
      exact ((Real.continuous_exp.measurable.comp
        (measurable_id.sub ((measurable_id.pow_const 2).div_const _))).mul
        hanti.measurable).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop u₀] with u hu
      refine .of_forall fun w ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le measureReal_nonneg)]
      have hle_sup : P.real {ω | w ≤ M_grid u w ω} ≤
          P.real {ω | w ≤ sSup ((fun s : ℝ ↦ rescaledDrift Y ρ α u w s ω) '' Icc 0 S)} :=
        measureReal_mono_ae (hY.ae_continuous.mono fun ω hω hge ↦ by
          dsimp only [mem_ofPred_eq] at hge ⊢
          have hbdd := ((isCompact_Icc (a := (0 : ℝ)) (b := S)).image_of_continuousOn
            (continuous_rescaledDrift hcont_ρ hω α u w).continuousOn).bddAbove
          exact hge.trans (Finset.sup'_le _ _ fun j _ ↦
            le_csSup hbdd ⟨t j, dyadicGridPoint_mem_Icc hS.le m j, rfl⟩))
      exact (mul_le_mul_of_nonneg_left hle_sup (exp_pos _).le).trans ((hdom_all u hu).2.2 w)
    · have hMB_meas : AEMeasurable (pickandsDriftGridMax α S m B) PB := by
        rw [pickandsDriftGridMax_def]
        exact aemeasurable_univ_sup' Finset.univ_nonempty fun j ↦
          ((hB.aemeasurable _).const_mul _).sub aemeasurable_const
      have hae_atom : ∀ᵐ w : ℝ ∂volume, PB {ω | pickandsDriftGridMax α S m B ω = w} = 0 := by
        rw [ae_iff]
        exact measure_mono_null (fun w hw ↦ pos_iff_ne_zero.mpr hw)
          ((Measure.countable_meas_level_set_pos₀ hMB_meas.nullMeasurable).measure_zero volume)
      filter_upwards [hae_atom] with w hw
      refine (tendsto_exp_sub_sq_div w).mul (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
      have ⟨hlow, hupp⟩ := grid_tail_portmanteau_bounds hY hρ0 hα0 hloc hS hB m w w (half_pos hε)
      have hlt_eq : PB.real {ω | w < pickandsDriftGridMax α S m B ω} =
          PB.real {ω | w ≤ pickandsDriftGridMax α S m B ω} := by
        have : IsProbabilityMeasure PB := hB.isProbabilityMeasure
        have hne : ∀ᵐ ω ∂PB, pickandsDriftGridMax α S m B ω ≠ w := by rw [ae_iff]; simpa using hw
        exact measureReal_congr (hne.mono fun _ hω ↦ by
          dsimp only [mem_ofPred_eq]
          exact ⟨fun h ↦ le_of_lt h, fun hle ↦ lt_of_le_of_ne hle (Ne.symm hω)⟩)
      obtain ⟨u₁, hu₁⟩ := eventually_atTop.mp (hlow.and hupp)
      exact ⟨u₁, fun u hu ↦ by
        have ⟨h1, h2⟩ := hu₁ u hu; rw [hlt_eq] at h1
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩⟩
  have hprod := tendsto_pdf_div_u_div_gaussianQ.mul hint_lim
  rw [one_mul, ← pickandsConstWindowGrid_eq_integral_tail hα0 hα2 hS.le m hB] at hprod
  exact hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
    dsimp only; rw [hcond u hu]; ring)

private lemma tendsto_two_pow_mul_exp_neg_rpow_pow {α c : ℝ} (hα0 : 0 < α) (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m * exp (-c * ((2 : ℝ) ^ α) ^ m)) atTop (𝓝 0) := by
  set r : ℝ := (2 : ℝ) ^ α
  have hr : 1 < r := Real.one_lt_rpow one_lt_two hα0
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hm_div : Tendsto (fun m : ℕ ↦ (m : ℝ) / r ^ m) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hlogr)
    have h2 : Tendsto (fun m : ℕ ↦ (Real.log r)⁻¹ * (((m : ℝ) * Real.log r) ^ 1 *
        exp (-((m : ℝ) * Real.log r)))) atTop (𝓝 0) := by simpa using h1.const_mul (Real.log r)⁻¹
    refine h2.congr fun m ↦ ?_
    rw [pow_one, Real.exp_neg, mul_comm (m : ℝ) (Real.log r), Real.exp_mul,
      Real.exp_log (zero_lt_one.trans hr), Real.rpow_natCast]
    field_simp [hlogr.ne', (pow_pos (zero_lt_one.trans hr) m).ne']
  have hbase_lt : 2 * exp (-2) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos 2)]
    linarith [Real.add_one_le_exp (2 : ℝ)]
  refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase_lt)
  filter_upwards [hm_div.eventually (gt_mem_nhds (half_pos hc))] with m hm
  have h2m : 2 * (m : ℝ) ≤ c * r ^ m := by
    have := (div_lt_iff₀ (pow_pos (zero_lt_one.trans hr) m)).mp hm; linarith
  calc (2 : ℝ) ^ m * exp (-c * r ^ m)
      ≤ (2 : ℝ) ^ m * exp (-(2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
    _ = (2 * exp (-2)) ^ m := by rw [mul_pow, ← exp_natCast_mul]; congr 2; ring

private lemma subinterval_discretization_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} {α S : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1) (hα0 : 0 < α)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α)) (hS : 0 < S)
    {u : ℝ} (hvar : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 S,
      ∫ ω, (u * stationaryResidual Y ρ (u ^ (-(2 / α)) * s) ω -
        u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω) ^ 2 ∂P ≤ 4 * |s - t| ^ α)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real (⋃ k : Fin (2 ^ m),
      {ω | ε ≤ sSup ((fun t : ℝ ↦
        |u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω -
          u * stationaryResidual Y ρ (u ^ (-(2 / α)) *
            dyadicGridPoint 0 S m ⟨k.val, by omega⟩) ω|) ''
        Icc (dyadicGridPoint 0 S m ⟨k.val, by omega⟩)
          (dyadicGridPoint 0 S m ⟨k.val + 1, by omega⟩))}) ≤
      (2 : ℝ) ^ m * max 4 (exp (4 / α)) *
        exp (-(dyadicChainingRate α * ε ^ 2 / (4 * S ^ α)) * ((2 : ℝ) ^ α) ^ m) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hcont_ρ := continuous_cov_of_local hY hρ0 hα0 hloc
  let Xu : ℝ → Ω → ℝ := fun t ω ↦ u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω
  have hXu_gp : IsGaussianProcess Xu P :=
    (isGaussianProcess_residual hY).of_isGaussianProcess fun t ↦
      ⟨{u ^ (-(2 / α)) * t}, u • ContinuousLinearMap.proj ⟨_, Finset.mem_singleton_self _⟩,
        fun _ ↦ by simp [Xu]⟩
  have hXu_cont : ∀ᵐ ω ∂P, Continuous (Xu · ω) := hY.ae_continuous.mono fun ω hω ↦
    continuous_const.mul ((hω.comp (continuous_const.mul continuous_id)).sub
      ((hcont_ρ.comp (continuous_const.mul continuous_id)).mul continuous_const))
  let Ev (k : Fin (2 ^ m)) : Set Ω := {ω | ε ≤ sSup ((fun t : ℝ ↦
    |Xu t ω - Xu (dyadicGridPoint 0 S m ⟨k.val, by omega⟩) ω|) ''
    Icc (dyadicGridPoint 0 S m ⟨k.val, by omega⟩) (dyadicGridPoint 0 S m ⟨k.val + 1, by omega⟩))}
  have hunion : P.real (⋃ k : Fin (2 ^ m), Ev k) ≤ ∑ k : Fin (2 ^ m), P.real (Ev k) := by
    simp_rw [Measure.real]
    rw [← ENNReal.toReal_sum (fun k _ ↦ measure_ne_top P _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top P _)
      (measure_iUnion_fintype_le P Ev)
  refine hunion.trans ?_
  have hterm (k : Fin (2 ^ m)) : P.real (Ev k) ≤ max 4 (exp (4 / α)) *
      exp (-(dyadicChainingRate α * ε ^ 2 / (4 * S ^ α)) * ((2 : ℝ) ^ α) ^ m) := by
    set a : ℝ := dyadicGridPoint 0 S m ⟨k.val, by omega⟩
    set b : ℝ := dyadicGridPoint 0 S m ⟨k.val + 1, by omega⟩
    have hba : b - a = S / (2 : ℝ) ^ m := by
      simp only [a, b, dyadicGridPoint_apply, zero_add, sub_zero, Nat.cast_add, Nat.cast_one]
      ring
    have hsub_Icc : Icc a b ⊆ Icc 0 S := Icc_subset_Icc
      (dyadicGridPoint_mem_Icc hS.le m ⟨k.val, by omega⟩).1
      (dyadicGridPoint_mem_Icc hS.le m ⟨k.val + 1, by omega⟩).2
    have htail := gaussian_sup_sub_left_tail hXu_gp (by rw [← sub_pos, hba]; positivity)
      (by norm_num : (0 : ℝ) < 4) hα0
      (fun t _ ↦ by dsimp [Xu]; rw [integral_const_mul, integral_residual_eq_zero hY, mul_zero])
      (hXu_cont.mono fun _ hω ↦ hω.continuousOn)
      (fun s hs t ht ↦ hvar s (hsub_Icc hs) t (hsub_Icc ht)) hε.le
    refine htail.trans_eq ?_; congr 2
    rw [hba, Real.div_rpow hS.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m),
      ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul two_pos.le, mul_comm (m : ℝ) α,
      Real.rpow_mul two_pos.le, Real.rpow_natCast]
    field_simp [show ((2 : ℝ) ^ α) ^ m ≠ 0 by positivity, (Real.rpow_pos_of_pos hS α).ne']
  calc ∑ k : Fin (2 ^ m), P.real (Ev k)
      ≤ ∑ _k : Fin (2 ^ m), max 4 (exp (4 / α)) *
          exp (-(dyadicChainingRate α * ε ^ 2 / (4 * S ^ α)) * ((2 : ℝ) ^ α) ^ m) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (2 : ℝ) ^ m * max 4 (exp (4 / α)) *
          exp (-(dyadicChainingRate α * ε ^ 2 / (4 * S ^ α)) * ((2 : ℝ) ^ α) ^ m) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Short-interval Pickands asymptotic on the full interval**: for a centered stationary
Gaussian process `Y` with `ρ 0 = 1` and `ρ t = 1 - |t|^α + o(|t|^α)` as `t → 0` (`0 < α ≤ 2`),
the exceedance probability over `[0, S u^(-2/α)]` divided by `gaussianQ u` converges to
`pickandsConstWindow α S` as `u → ∞`. -/
theorem pickands_short_interval_asymp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α S : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ) (hρ0 : ρ 0 = 1)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : (fun t : ℝ ↦ ρ t - (1 - |t| ^ α)) =o[𝓝 0] (fun t : ℝ ↦ |t| ^ α))
    (hS : 0 < S) :
    Tendsto
      (fun u : ℝ ↦
        P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 (S * u ^ (-(2 / α))))} / gaussianQ u)
      atTop (𝓝 (pickandsConstWindow α S)) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hcont_ρ := continuous_cov_of_local hY hρ0 hα0 hloc
  obtain ⟨PB, _, B, hB, _⟩ := exists_continuous_isFractionalBrownianMotion
    (H := α / 2) (by linarith) (by linarith)
  have : IsProbabilityMeasure PB := hB.isProbabilityMeasure
  obtain ⟨u₀, hu₀, hdom_all⟩ := eventually_rescaled_residual_tail_bound hY hρ0 hα0 hloc hS
  let M_full (u w : ℝ) (ω : Ω) : ℝ :=
    sSup ((fun t : ℝ ↦ rescaledDrift Y ρ α u w t ω) '' Icc 0 S)
  let F_u (u w : ℝ) : ℝ := exp (w - w ^ 2 / (2 * u ^ 2)) * P.real {ω | w ≤ M_full u w ω}
  let F₀ (w : ℝ) : ℝ := exp w * PB.real {ω | w ≤ pickandsDriftSup α B S ω}
  have hcond (u : ℝ) (hu : 0 < u) :
      P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (S * u ^ (-(2 / α))))} =
        (gaussianPDFReal 0 1 u / u) * ∫ w : ℝ, F_u u w := by
    let D := (n : ℕ) × Fin (2 ^ n + 1)
    let pt (d : D) : ℝ := dyadicGridPoint 0 S d.1 d.2
    let Z : Ω → (D → ℝ) := fun ω d ↦ stationaryResidual Y ρ (u ^ (-(2 / α)) * pt d) ω
    let E : Set (ℝ × (D → ℝ)) := {p | u ≤ ⨆ d : D, (ρ (u ^ (-(2 / α)) * pt d) * p.1 + p.2 d)}
    have hE : MeasurableSet E := measurableSet_le measurable_const (Measurable.iSup fun d : D ↦
      (measurable_const.mul measurable_fst).add ((measurable_pi_apply d).comp measurable_snd))
    have hcv := measureReal_indep_gaussian_change_var (by simpa [hρ0] using hY.hasLaw_eval 0)
      (AEMeasurable.of_eval fun d ↦ (isGaussianProcess_residual hY).aemeasurable _)
      (indepFun_eval_zero_residual_pi hY hρ0 (fun d ↦ u ^ (-(2 / α)) * pt d)) hE hu
    have hδ_pos : 0 < u ^ (-(2 / α)) := Real.rpow_pos_of_pos hu _
    have hLHS : P.real {ω | u ≤ sSup ((Y · ω) '' Icc 0 (S * u ^ (-(2 / α))))} =
        P.real {ω | (Y 0 ω, Z ω) ∈ E} := by
      refine measureReal_congr (hY.ae_continuous.mono fun ω hω ↦ ?_)
      have himg : ((Y · ω) '' Icc 0 (S * u ^ (-(2 / α)))) =
          (fun t : ℝ ↦ Y (u ^ (-(2 / α)) * t) ω) '' Icc 0 S := by
        ext z; constructor
        · rintro ⟨s, hs, rfl⟩
          exact ⟨s / u ^ (-(2 / α)), ⟨div_nonneg hs.1 hδ_pos.le, (div_le_iff₀ hδ_pos).mpr hs.2⟩,
            by dsimp only; rw [mul_div_cancel₀ _ hδ_pos.ne']⟩
        · rintro ⟨t, ht, rfl⟩
          exact ⟨u ^ (-(2 / α)) * t, ⟨mul_nonneg hδ_pos.le ht.1,
            by linarith [mul_le_mul_of_nonneg_left ht.2 hδ_pos.le]⟩, rfl⟩
      have hsup_eq : sSup ((Y · ω) '' Icc 0 (S * u ^ (-(2 / α)))) =
          ⨆ d : D, (ρ (u ^ (-(2 / α)) * pt d) * Y 0 ω + Z ω d) := by
        rw [himg, sSup_image_Icc_eq_iSup_dyadic hS.le (f := fun t ↦ Y (u ^ (-(2 / α)) * t) ω)
          (hω.comp (continuous_const.mul continuous_id)).continuousOn]
        congr 1; ext d; simp [Z, stationaryResidual, pt]
      simp only [mem_ofPred_eq, E, hsup_eq]
    rw [hLHS, hcv]; congr 1
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only [F_u]; congr 1
    refine measureReal_congr (hY.ae_continuous.mono fun ω hω ↦ ?_)
    let f (t : ℝ) : ℝ :=
      ρ (u ^ (-(2 / α)) * t) * (u - w / u) + stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω
    have hf_cont : ContinuousOn f (Icc 0 S) := by
      have h1 : Continuous (fun t : ℝ ↦ ρ (u ^ (-(2 / α)) * t)) :=
        hcont_ρ.comp (continuous_const.mul continuous_id)
      have h2 : Continuous (fun t : ℝ ↦ Y (u ^ (-(2 / α)) * t) ω) :=
        hω.comp (continuous_const.mul continuous_id)
      exact ((h1.mul continuous_const).add (h2.sub (h1.mul continuous_const))).continuousOn
    have hsup1 : (⨆ d : D, (ρ (u ^ (-(2 / α)) * pt d) * (u - w / u) + Z ω d)) =
        sSup (f '' Icc 0 S) := (sSup_image_Icc_eq_iSup_dyadic hS.le hf_cont).symm
    have haff_img : (fun t : ℝ ↦ rescaledDrift Y ρ α u w t ω) '' Icc 0 S =
        (fun x ↦ u * x + (w - u ^ 2)) '' (f '' Icc 0 S) := by
      rw [← Set.image_comp]; congr 1; ext t; dsimp [rescaledDrift, f]; field_simp [hu.ne']; ring
    have hM_eq : M_full u w ω = u * sSup (f '' Icc 0 S) + (w - u ^ 2) := by
      dsimp only [M_full]; rw [haff_img]
      exact sSup_image_affine_pos ((nonempty_Icc.mpr hS.le).image f)
        (isCompact_Icc.image_of_continuousOn hf_cont).bddAbove hu (w - u ^ 2)
    simp only [mem_ofPred_eq, E, hM_eq]
    rw [hsup1]; constructor <;> intro h <;> nlinarith
  have hint_lim : Tendsto (fun u : ℝ ↦ ∫ w : ℝ, F_u u w) atTop (𝓝 (∫ w : ℝ, F₀ w)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (pickands_dom_integrable hα0 hS) ?_
    · filter_upwards [eventually_ge_atTop u₀] with u hu
      have hρ_half := (hdom_all u hu).1
      have hanti : Antitone (fun w : ℝ ↦ P.real {ω | w ≤ M_full u w ω}) := fun w₁ w₂ hw ↦
        measureReal_mono_ae (hY.ae_continuous.mono fun ω hω hge ↦ by
          dsimp only [mem_ofPred_eq] at hge ⊢
          have hbdd₁ := ((isCompact_Icc (a := (0 : ℝ)) (b := S)).image_of_continuousOn
            (continuous_rescaledDrift hcont_ρ hω α u w₁).continuousOn).bddAbove
          have hsub : M_full u w₂ ω - w₂ ≤ M_full u w₁ ω - w₁ := by
            rw [sub_le_iff_le_add]
            refine csSup_le ((nonempty_Icc.mpr hS.le).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_
            have hρ_nn : 0 ≤ ρ (u ^ (-(2 / α)) * t) := by linarith [hρ_half t ht]
            have ht_le : rescaledDrift Y ρ α u w₁ t ω ≤ M_full u w₁ ω :=
              le_csSup hbdd₁ ⟨t, ht, rfl⟩
            dsimp only [rescaledDrift] at ht_le ⊢; nlinarith
          linarith)
      exact ((Real.continuous_exp.measurable.comp
        (measurable_id.sub ((measurable_id.pow_const 2).div_const _))).mul
        hanti.measurable).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop u₀] with u hu
      exact .of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le measureReal_nonneg)]
        exact (hdom_all u hu).2.2 w
    · let FB : ℝ → ℝ := fun y ↦ PB.real {ω | y ≤ pickandsDriftSup α B S ω}
      have hae_cont : ∀ᵐ w : ℝ ∂volume, ContinuousAt FB w := by
        rw [ae_iff]
        exact (Antitone.countable_not_continuousAt (f := FB) fun _ _ hy ↦
          measureReal_mono fun _ hω ↦ hy.trans hω).measure_zero volume
      filter_upwards [hae_cont] with w hw_cont
      refine (tendsto_exp_sub_sq_div w).mul (Metric.tendsto_atTop.mpr fun η₀ hη₀ ↦ ?_)
      set η : ℝ := η₀ / 4
      have hη : 0 < η := by positivity
      obtain ⟨δc, hδc, hFB_close⟩ := Metric.continuousAt_iff.mp hw_cont η hη
      set ε : ℝ := δc / 4
      have hε : 0 < ε := by positivity
      have h2ε : 2 * ε < δc := by dsimp [ε]; linarith
      have hFB_low : FB w - η ≤ FB (w + 2 * ε) := by
        have hd : dist (w + 2 * ε) w < δc := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; exact h2ε
        linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hFB_close hd)).1]
      have hFB_upp : FB (w - 2 * ε) ≤ FB w + η := by
        have hd : dist (w - 2 * ε) w < δc := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; exact h2ε
        linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hFB_close hd)).2]
      have hgrid_union : Tendsto
          (fun m : ℕ ↦ PB {ω | w + ε < pickandsDriftGridMax α S m B ω}) atTop
          (𝓝 (PB (⋃ m : ℕ, {ω | w + ε < pickandsDriftGridMax α S m B ω}))) :=
        tendsto_measure_iUnion_atTop fun _ _ hm ω hω ↦ by
          simp only [mem_ofPred_eq, pickandsDriftGridMax_apply] at hω ⊢
          exact lt_of_lt_of_le hω (dyadicGridPoint_mono_sup
            (fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α) hm)
      have hunion_eq : PB (⋃ m : ℕ, {ω | w + ε < pickandsDriftGridMax α S m B ω}) =
          PB {ω | w + ε < pickandsDriftSup α B S ω} :=
        measure_congr (hB.ae_continuous.mono fun ω hω ↦ by
          have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt 2 * B t.toNNReal ω - t ^ α)
              (Icc 0 S) :=
            ((continuous_const.mul (hω.comp continuous_real_toNNReal)).sub
              (Real.continuous_rpow_const hα0.le)).continuousOn
          have hbdd : BddAbove (range fun m : ℕ ↦ pickandsDriftGridMax α S m B ω) :=
            ⟨pickandsDriftSup α B S ω, by
              rintro _ ⟨m, rfl⟩; dsimp only
              rw [pickandsDriftSup_apply, pickandsDriftGridMax_apply]
              exact Finset.sup'_le _ _ fun j _ ↦
                le_csSup (isCompact_Icc.image_of_continuousOn hcont).bddAbove
                  ⟨dyadicGridPoint 0 S m j, dyadicGridPoint_mem_Icc hS.le m j, rfl⟩⟩
          simp only [mem_iUnion, mem_ofPred_eq, pickandsDriftSup_apply,
            sSup_image_Icc_eq_iSup_dyadicGridPoint hS.le hcont]
          simp_rw [← pickandsDriftGridMax_apply]
          exact (lt_ciSup_iff hbdd).symm)
      rw [hunion_eq] at hgrid_union
      obtain ⟨m₁, hm₁⟩ := (((ENNReal.continuousAt_toReal (measure_ne_top PB _)).tendsto.comp
        hgrid_union).eventually (lt_mem_nhds (sub_lt_self _ hη))).exists
      dsimp only [Function.comp_def] at hm₁
      rw [← Measure.real, ← Measure.real] at hm₁
      have hlow_ev := (grid_tail_portmanteau_bounds hY hρ0 hα0 hloc hS hB m₁ w w hη).1
      obtain ⟨δd, hδd, hdrift_uc⟩ := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc (a := (0 : ℝ)) (b := S)).uniformContinuousOn_of_continuous
          (Real.continuous_rpow_const hα0.le).continuousOn) (ε / 2) (half_pos hε)
      have hstep_lim : Tendsto (fun m : ℕ ↦ S / (2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have hchain_lim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ m * max 4 (exp (4 / α)) *
          exp (-(dyadicChainingRate α * ε ^ 2 / (4 * S ^ α)) * ((2 : ℝ) ^ α) ^ m))
          atTop (𝓝 0) := by
        have hc : 0 < dyadicChainingRate α * ε ^ 2 / (4 * S ^ α) :=
          div_pos (mul_pos (dyadicChainingRate_pos hα0) (sq_pos_of_pos hε)) (by positivity)
        simpa [mul_assoc, mul_left_comm] using
          (tendsto_two_pow_mul_exp_neg_rpow_pow hα0 hc).const_mul (max 4 (exp (4 / α)))
      obtain ⟨m₂, hm₂_step, hm₂_tail⟩ :=
        ((hstep_lim.eventually (gt_mem_nhds hδd)).and
          (hchain_lim.eventually (gt_mem_nhds hη))).exists
      have hupp_ev := (grid_tail_portmanteau_bounds hY hρ0 hα0 hloc hS hB m₂ w (w - 2 * ε) hη).2
      have hdrift_ev := eventually_uniform_drift_close hα0 hS hloc w (by positivity : 0 < ε / 4)
      obtain ⟨u₁, hu₁⟩ := eventually_atTop.mp
        (((eventually_ge_atTop u₀).and hlow_ev).and (hupp_ev.and hdrift_ev))
      refine ⟨u₁, fun u hu ↦ ?_⟩
      obtain ⟨⟨hu_ge, hlow_u⟩, ⟨hupp_u, hdrift_u⟩⟩ := hu₁ u hu
      have hgrid_le_full :
          P.real {ω | w ≤ Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m₁ + 1) ↦
            rescaledDrift Y ρ α u w (dyadicGridPoint 0 S m₁ j) ω)} ≤
            P.real {ω | w ≤ M_full u w ω} :=
        measureReal_mono_ae (hY.ae_continuous.mono fun ω hω hge ↦ by
          dsimp only [mem_ofPred_eq] at hge ⊢
          have hbdd := ((isCompact_Icc (a := (0 : ℝ)) (b := S)).image_of_continuousOn
            (continuous_rescaledDrift hcont_ρ hω α u w).continuousOn).bddAbove
          exact hge.trans (Finset.sup'_le _ _ fun j _ ↦
            le_csSup hbdd ⟨dyadicGridPoint 0 S m₁ j, dyadicGridPoint_mem_Icc hS.le m₁ j, rfl⟩))
      have hlower_final : FB w - 3 * η ≤ P.real {ω | w ≤ M_full u w ω} := by
        have h1 : PB.real {ω | w + ε < pickandsDriftGridMax α S m₁ B ω} ≤
            PB.real {ω | w < pickandsDriftGridMax α S m₁ B ω} :=
          measureReal_mono fun _ hω ↦ by dsimp only [mem_ofPred_eq] at hω ⊢; linarith
        have h2 : FB (w + 2 * ε) ≤ PB.real {ω | w + ε < pickandsDriftSup α B S ω} :=
          measureReal_mono fun _ hω ↦ by dsimp only [mem_ofPred_eq] at hω ⊢; linarith
        linarith [hFB_low, hm₁, hlow_u, hgrid_le_full]
      let Bad : Set Ω := ⋃ k : Fin (2 ^ m₂),
        {ω | ε ≤ sSup ((fun t : ℝ ↦
          |u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω -
            u * stationaryResidual Y ρ (u ^ (-(2 / α)) *
              dyadicGridPoint 0 S m₂ ⟨k.val, by omega⟩) ω|) ''
          Icc (dyadicGridPoint 0 S m₂ ⟨k.val, by omega⟩)
            (dyadicGridPoint 0 S m₂ ⟨k.val + 1, by omega⟩))}
      have hbad_le : P.real Bad ≤ η :=
        (subinterval_discretization_tail_bound hY hρ0 hα0 hloc hS
          (hdom_all u hu_ge).2.1 m₂ hε).trans hm₂_tail.le
      have hfull_sub : P.real {ω | w ≤ M_full u w ω} ≤
          P.real {ω | w - 2 * ε ≤ Finset.univ.sup' Finset.univ_nonempty
            (fun j : Fin (2 ^ m₂ + 1) ↦
              rescaledDrift Y ρ α u w (dyadicGridPoint 0 S m₂ j) ω)} + P.real Bad := by
        refine (measureReal_mono_ae (hY.ae_continuous.mono fun ω hω hge ↦ ?_)).trans
          (measureReal_union_le _ _)
        dsimp only [mem_ofPred_eq] at hge
        by_cases hbad : ω ∈ Bad
        · exact Or.inr hbad
        · refine Or.inl ?_
          dsimp only [mem_ofPred_eq]
          simp only [Bad, mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hbad
          have hM_le : M_full u w ω ≤
              Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (2 ^ m₂ + 1) ↦
                rescaledDrift Y ρ α u w (dyadicGridPoint 0 S m₂ j) ω) + 2 * ε := by
            refine csSup_le ((nonempty_Icc.mpr hS.le).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ ?_
            obtain ⟨k, hk_mem⟩ := exists_dyadic_subinterval hS ht m₂
            set tk : ℝ := dyadicGridPoint 0 S m₂ ⟨k.val, by omega⟩
            set tk1 : ℝ := dyadicGridPoint 0 S m₂ ⟨k.val + 1, by omega⟩
            have htk_mem : tk ∈ Icc 0 S := dyadicGridPoint_mem_Icc hS.le m₂ ⟨k.val, by omega⟩
            have hdist_tk : dist t tk < δd := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk_mem.1)]
              have hgap : tk1 - tk = S / (2 : ℝ) ^ m₂ := by
                simp only [tk, tk1, dyadicGridPoint_apply, zero_add, sub_zero, Nat.cast_add,
                  Nat.cast_one]; ring
              linarith [hk_mem.2]
            have hpow_diff : |t ^ α - tk ^ α| < ε / 2 := by
              simpa [Real.dist_eq] using hdrift_uc t ht tk htk_mem hdist_tk
            have hdrift_diff :
                (-u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * t)) + w * (1 - ρ (u ^ (-(2 / α)) * t))) -
                (-u ^ 2 * (1 - ρ (u ^ (-(2 / α)) * tk)) + w * (1 - ρ (u ^ (-(2 / α)) * tk))) ≤
                  ε := by
              linarith [(abs_le.mp (hdrift_u t ht)).2, (abs_le.mp (hdrift_u tk htk_mem)).1,
                (abs_lt.mp hpow_diff).1]
            have hcont_abs : ContinuousOn (fun s : ℝ ↦
                |u * stationaryResidual Y ρ (u ^ (-(2 / α)) * s) ω -
                  u * stationaryResidual Y ρ (u ^ (-(2 / α)) * tk) ω|) (Icc tk tk1) :=
              (((continuous_const.mul ((hω.comp (continuous_const.mul continuous_id)).sub
                ((hcont_ρ.comp (continuous_const.mul continuous_id)).mul continuous_const))).sub
                continuous_const).abs).continuousOn
            have hX_diff :
                u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω -
                  u * stationaryResidual Y ρ (u ^ (-(2 / α)) * tk) ω ≤ ε := by
              have h2 := le_csSup (isCompact_Icc.image_of_continuousOn hcont_abs).bddAbove
                ⟨t, hk_mem, rfl⟩
              linarith [le_abs_self (u * stationaryResidual Y ρ (u ^ (-(2 / α)) * t) ω -
                u * stationaryResidual Y ρ (u ^ (-(2 / α)) * tk) ω), hbad k]
            have hgrid_k := Finset.le_sup' (f := fun j : Fin (2 ^ m₂ + 1) ↦
              rescaledDrift Y ρ α u w (dyadicGridPoint 0 S m₂ j) ω)
              (Finset.mem_univ ⟨k.val, by omega⟩)
            dsimp only [rescaledDrift] at hgrid_k ⊢; linarith
          linarith
      have hgrid_B_le : PB.real {ω | w - 2 * ε ≤ pickandsDriftGridMax α S m₂ B ω} ≤
          FB (w - 2 * ε) :=
        measureReal_mono_ae
          ((pickandsDriftGridMax_le_pickandsDriftSup_ae hα0 hS.le m₂ hB).mono fun _ hω hge ↦
            hge.trans hω)
      rw [Real.dist_eq, abs_lt]
      dsimp only [FB, η] at hlower_final hFB_upp hgrid_B_le hupp_u hbad_le ⊢
      exact ⟨by linarith, by linarith⟩
  have hprod := tendsto_pdf_div_u_div_gaussianQ.mul hint_lim
  rw [one_mul, ← pickandsConstWindow_eq_integral_tail hα0 hα2 hS.le hB] at hprod
  exact hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ by
    dsimp only; rw [hcond u hu]; ring)

end ShortIntervalAsymptotics

/-! ### Concrete Ornstein–Uhlenbeck witness -/

section OrnsteinUhlenbeckWitness

/-- **Short-interval Pickands asymptotic for the stationary Ornstein–Uhlenbeck process**
(`α = 1`): for any stationary Gaussian process with covariance `ρ(t) = exp (-|t|)` and `S > 0`,
`P(sup_{t ∈ [0, S u^(-2)]} Y(t) ≥ u) / gaussianQ u → pickandsConstWindow 1 S` as `u → ∞`. -/
theorem ornsteinUhlenbeck_short_interval_asymp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {S : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P (fun t ↦ exp (-|t|))) (hS : 0 < S) :
    Tendsto
      (fun u : ℝ ↦
        P.real {ω | u ≤ sSup ((Y · ω) '' Set.Icc 0 (S * u ^ (-2 : ℝ)))} / gaussianQ u)
      atTop (𝓝 (pickandsConstWindow 1 S)) := by
  have hloc : (fun t : ℝ ↦ exp (-|t|) - (1 - |t| ^ (1 : ℝ))) =o[𝓝 0]
      (fun t : ℝ ↦ |t| ^ (1 : ℝ)) := by
    simpa only [Real.rpow_one] using ornsteinUhlenbeck_local_cov
  have h := pickands_short_interval_asymp hY (by simp) zero_lt_one one_le_two hloc hS
  simpa only [show -(2 / (1 : ℝ)) = (-2 : ℝ) by norm_num] using h

/-- **Concrete non-vacuity witness**: there exists a stationary Ornstein–Uhlenbeck process
satisfying the short-interval Pickands asymptotic for any given `S > 0`. -/
theorem exists_ornsteinUhlenbeck_short_interval_asymp {S : ℝ} (hS : 0 < S) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : ℝ → Ω → ℝ),
      IsCenteredStationaryGaussianProcess U P (fun t ↦ exp (-|t|)) ∧
      Tendsto
        (fun u : ℝ ↦
          P.real {ω | u ≤ sSup ((U · ω) '' Set.Icc 0 (S * u ^ (-2 : ℝ)))} / gaussianQ u)
        atTop (𝓝 (pickandsConstWindow 1 S)) := by
  obtain ⟨Ω, _, P, hP, U, hU, _⟩ := exists_stationaryOrnsteinUhlenbeck
  exact ⟨Ω, _, P, hP, U, hU, ornsteinUhlenbeck_short_interval_asymp hU hS⟩

end OrnsteinUhlenbeckWitness

end ProbabilityTheory

end
