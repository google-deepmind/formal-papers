/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.MeasureTheory.Group.TypeTags

/-!
# Sub-Exponential Haar Volume Growth, Unimodularity, and Right Følner Families

This module develops sub-exponential Haar volume growth on proper pseudometric groups, automatic
unimodularity, $L^1$ integrability of exponentially decaying functions, right Følner averaging
families and double-integral convolution convergence, and canonical positive and negative witnesses
on `Multiplicative (EuclideanSpace ℝ (Fin d))` and `Multiplicative ℤ`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth`: sub-exponential ball-volume growth
  for a measure finite and strictly positive on large metric balls.
- `PaperLib.MeasureTheory.IsRightFolnerFamily`: compact right Følner families with positive
  finite measure along an arbitrary index filter.
- `PaperLib.MeasureTheory.multiplicativeVolume`, `PaperLib.MeasureTheory.expCountMeasure`:
  canonical Lebesgue and exponentially weighted counting measures for positive and negative
  witnesses on `Multiplicative (EuclideanSpace ℝ (Fin d))` and `Multiplicative ℤ`.

## Main results

- `PaperLib.MeasureTheory.hasSubexponentialVolumeGrowth_def`,
  `PaperLib.MeasureTheory.hasSubexponentialVolumeGrowth_iff`,
  `PaperLib.MeasureTheory.hasSubexponentialVolumeGrowth_iff_limsup_le_zero`,
  `PaperLib.MeasureTheory.hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp`,
  `PaperLib.MeasureTheory.hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp_closedBall`,
  `PaperLib.MeasureTheory.hasSubexponentialVolumeGrowth_iff_closedBall`: equivalent
  characterizations of sub-exponential volume growth.
- `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth.tendsto_log_ball_div`,
  `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth.tendsto_log_closedBall_div`,
  `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth.limsup_real_eq_zero`,
  `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth.tendsto_rpow_inv_closedBall`,
  `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth.tendsto_closedBall_log_rpow_div_rpow`,
  `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth.tendsto_ball_log_rpow_div_rpow`:
  asymptotic volume limits and general polynomial-power vs. logarithmic-ball growth ratios.
- `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth.modularCharacter_eq_one`,
  `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth.isMulRightInvariant`: automatic
  unimodularity for left-invariant proper metrics of sub-exponential growth.
- `PaperLib.MeasureTheory.integrable_of_ae_norm_le_exp_neg_dist`,
  `PaperLib.MeasureTheory.integrable_of_norm_le_exp_neg_dist`: Bochner integrability of
  exponentially decaying functions via annular decomposition.
- `PaperLib.MeasureTheory.isRightFolnerFamily_def`,
  `PaperLib.MeasureTheory.isRightFolnerFamily_iff`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.isCompact`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.nonempty_interior`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.measure_pos`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.measure_ne_top`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.measure_toReal_pos`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.tendsto_symmDiff_div`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.tendsto_inter_div_one`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.tendsto_double_integral_mul_inv_of_measurableSet`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.tendsto_double_integral_mul_inv`,
  `PaperLib.MeasureTheory.IsRightFolnerFamily.tendsto_double_integral_mul_inv_real`:
  right Følner overlap and double-integral convolution convergence.
- `PaperLib.MeasureTheory.hasSubexponentialVolumeGrowth_multiplicative_euclideanSpace`,
  `PaperLib.MeasureTheory.isRightFolnerFamily_closedBall_multiplicative_euclideanSpace`,
  `PaperLib.MeasureTheory.tendsto_volume_closedBall_multiplicative_euclideanSpace`,
  `PaperLib.MeasureTheory.not_isRightFolnerFamily_const_closedBall_multiplicative_euclideanSpace`,
  `PaperLib.MeasureTheory.expCountMeasure_singleton`,
  `PaperLib.MeasureTheory.isFiniteMeasureOnCompacts_expCountMeasure`,
  `PaperLib.MeasureTheory.isOpenPosMeasure_expCountMeasure`,
  `PaperLib.MeasureTheory.not_hasSubexponentialVolumeGrowth_expCountMeasure`: positive and
  negative witnesses.

## References

* Y. Guivarc'h, *Croissance polynomiale et périodes des fonctions harmoniques*,
  Bull. Soc. Math. France **101** (1973), 333–379, `doi:10.24033/bsmf.1764`.
* J. W. Jenkins, *Growth of connected locally compact groups*,
  J. Funct. Anal. **12** (1973), 113–127, `doi:10.1016/0022-1236(73)90092-x`.
* A. L. T. Paterson, *Amenability*, Mathematical Surveys and Monographs **29**,
  American Mathematical Society, Providence, 1988, `doi:10.1090/surv/029`.
* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2015,
  `doi:10.1201/b19172`.
-/

public section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

namespace PaperLib.MeasureTheory

/-! ### 1. Sub-exponential volume growth -/

section SubexponentialDef

variable (H : Type*) [Group H] [PseudoMetricSpace H] [MeasurableSpace H] (μ : Measure H)

/-- A measure `μ` on a pseudometric group `H` has **sub-exponential volume growth** if large
open metric balls `B(1, R)` have strictly positive finite measure and
$\varlimsup_{R \to \infty} R^{-1} \log \mu(B(1, R)) = 0$ in `EReal`. Requiring `0 < μ(B(1, R)) < ∞`
eventually avoids `.toReal` / `Real.log 0` degeneracies on infinite-measure balls, and taking the
limit superior in `EReal` ensures super-exponentially growing measures have `limsup = ⊤ ≠ 0`. -/
@[expose] def HasSubexponentialVolumeGrowth : Prop :=
  (∀ᶠ R in Filter.atTop, 0 < μ (Metric.ball (1 : H) R) ∧ μ (Metric.ball (1 : H) R) ≠ ⊤) ∧
    Filter.limsup
      (fun R : ℝ ↦ ((Real.log (μ (Metric.ball (1 : H) R)).toReal / R : ℝ) : EReal))
      Filter.atTop = 0

/-- Definitional characterization of `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth`. -/
theorem hasSubexponentialVolumeGrowth_def : HasSubexponentialVolumeGrowth H μ ↔
    (∀ᶠ R in Filter.atTop, 0 < μ (Metric.ball (1 : H) R) ∧ μ (Metric.ball (1 : H) R) ≠ ⊤) ∧
      Filter.limsup
        (fun R : ℝ ↦ ((Real.log (μ (Metric.ball (1 : H) R)).toReal / R : ℝ) : EReal))
        Filter.atTop = 0 := Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth`. -/
theorem hasSubexponentialVolumeGrowth_iff : HasSubexponentialVolumeGrowth H μ ↔
    (∀ᶠ R in Filter.atTop, 0 < μ (Metric.ball (1 : H) R) ∧ μ (Metric.ball (1 : H) R) ≠ ⊤) ∧
      Filter.limsup
        (fun R : ℝ ↦ ((Real.log (μ (Metric.ball (1 : H) R)).toReal / R : ℝ) : EReal))
        Filter.atTop = 0 := Iff.rfl

end SubexponentialDef

section SubexponentialBasic

private lemma ereal_le_zero_of_forall_pos {x : EReal}
    (hx : ∀ ε : ℝ, 0 < ε → x ≤ (ε : EReal)) : x ≤ 0 := by
  induction x with
  | bot => exact bot_le
  | top => exact absurd (hx 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top 1))
  | coe r =>
    exact_mod_cast le_of_forall_pos_le_add fun ε hε ↦ by
      linarith [EReal.coe_le_coe_iff.mp (hx ε hε)]

private lemma limsup_log_div_le_zero_iff {f : ℝ → ℝ} (hf : ∀ R, 0 < R → 0 < f R) :
    Filter.limsup (fun R : ℝ ↦ ((Real.log (f R) / R : ℝ) : EReal)) Filter.atTop ≤ 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R in Filter.atTop, f R ≤ Real.exp (ε * R) := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ereal_le_zero_of_forall_pos fun ε hε ↦ ?_⟩
  · have hlt : Filter.limsup (fun R : ℝ ↦ ((Real.log (f R) / R : ℝ) : EReal)) Filter.atTop <
        (ε : EReal) := lt_of_le_of_lt h (by exact_mod_cast hε)
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt, Filter.eventually_gt_atTop (0 : ℝ)]
      with R hR hRpos
    have hR' : Real.log (f R) / R < ε := by exact_mod_cast hR
    exact (Real.exp_log (hf R hRpos)).symm.trans_le
      (Real.exp_le_exp.mpr (le_of_lt ((div_lt_iff₀ hRpos).mp hR')))
  · refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h ε hε, Filter.eventually_gt_atTop (0 : ℝ)] with R hR hRpos
    exact EReal.coe_le_coe_iff.mpr <| (div_le_iff₀ hRpos).mpr <|
      (Real.log_le_log (hf R hRpos) hR).trans_eq (Real.log_exp _)

variable {H : Type*} [Group H] [PseudoMetricSpace H] [ProperSpace H]
  [MeasurableSpace H] {μ : Measure H} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

omit [μ.IsOpenPosMeasure] in
private lemma ball_one_measure_ne_top (R : ℝ) : μ (Metric.ball (1 : H) R) ≠ ⊤ :=
  ne_top_of_le_ne_top (isCompact_closedBall (1 : H) R).measure_lt_top.ne
    (measure_mono Metric.ball_subset_closedBall)

private lemma ball_one_toReal_pos {R : ℝ} (hR : 0 < R) :
    0 < (μ (Metric.ball (1 : H) R)).toReal :=
  ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos μ ⟨1, Metric.mem_ball_self hR⟩).ne'
    (ball_one_measure_ne_top R)

private lemma closedBall_one_toReal_pos {R : ℝ} (hR : 0 < R) :
    0 < (μ (Metric.closedBall (1 : H) R)).toReal :=
  (ball_one_toReal_pos (μ := μ) hR).trans_le
    (ENNReal.toReal_mono (isCompact_closedBall (1 : H) R).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall))

private lemma zero_le_liminf_log_ball_div :
    (0 : EReal) ≤ Filter.liminf
      (fun R : ℝ ↦ ((Real.log (μ (Metric.ball (1 : H) R)).toReal / R : ℝ) : EReal))
      Filter.atTop := by
  have htend : Tendsto
      (fun R : ℝ ↦ ((Real.log (μ (Metric.ball (1 : H) 1)).toReal / R : ℝ) : EReal))
      Filter.atTop (𝓝 (0 : EReal)) := by
    simpa only [EReal.coe_zero, id_eq] using
      EReal.tendsto_coe.mpr (tendsto_const_nhds.div_atTop tendsto_id)
  rw [← htend.liminf_eq]; refine Filter.liminf_le_liminf ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
  exact EReal.coe_le_coe_iff.mpr <| div_le_div_of_nonneg_right
    (Real.log_le_log (ball_one_toReal_pos zero_lt_one)
      (ENNReal.toReal_mono (ball_one_measure_ne_top R)
        (measure_mono (Metric.ball_subset_ball hR)))) (by linarith)

private lemma zero_le_liminf_log_closedBall_div :
    (0 : EReal) ≤ Filter.liminf
      (fun R : ℝ ↦ ((Real.log (μ (Metric.closedBall (1 : H) R)).toReal / R : ℝ) : EReal))
      Filter.atTop := by
  refine (zero_le_liminf_log_ball_div (μ := μ)).trans (Filter.liminf_le_liminf ?_)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  exact EReal.coe_le_coe_iff.mpr <| div_le_div_of_nonneg_right
    (Real.log_le_log (ball_one_toReal_pos hR)
      (ENNReal.toReal_mono (isCompact_closedBall (1 : H) R).measure_lt_top.ne
        (measure_mono Metric.ball_subset_closedBall))) hR.le

/-- For a measure finite on compacts and positive on nonempty open sets in a proper pseudometric
group, `limsup ≤ 0` automatically implies `HasSubexponentialVolumeGrowth`. -/
theorem hasSubexponentialVolumeGrowth_iff_limsup_le_zero :
    HasSubexponentialVolumeGrowth H μ ↔
      Filter.limsup (fun R : ℝ ↦ ((Real.log (μ (Metric.ball (1 : H) R)).toReal / R : ℝ) : EReal))
        Filter.atTop ≤ 0 := by
  rw [hasSubexponentialVolumeGrowth_iff]
  refine ⟨fun h ↦ h.2.le, fun h ↦ ⟨?_, le_antisymm h
    ((zero_le_liminf_log_ball_div (μ := μ)).trans Filter.liminf_le_limsup)⟩⟩
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
  exact ⟨Metric.isOpen_ball.measure_pos μ ⟨1, Metric.mem_ball_self hR⟩,
    ball_one_measure_ne_top R⟩

/-- Sub-exponential volume growth is equivalent to the eventual exponential bound
$\mu(B(1, R)) \le e^{\varepsilon R}$ for every $\varepsilon > 0$. -/
theorem hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp :
    HasSubexponentialVolumeGrowth H μ ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R in Filter.atTop,
        (μ (Metric.ball (1 : H) R)).toReal ≤ Real.exp (ε * R) :=
  (hasSubexponentialVolumeGrowth_iff_limsup_le_zero (μ := μ)).trans
    (limsup_log_div_le_zero_iff fun _ hR ↦ ball_one_toReal_pos hR)

/-- Sub-exponential volume growth is equivalent to the eventual exponential bound
$\mu(\overline{B}(1, R)) \le e^{\varepsilon R}$ on closed balls for every $\varepsilon > 0$. -/
theorem hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp_closedBall :
    HasSubexponentialVolumeGrowth H μ ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R in Filter.atTop,
        (μ (Metric.closedBall (1 : H) R)).toReal ≤ Real.exp (ε * R) := by
  rw [hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hshift := (tendsto_id.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).eventually
      (h (ε / 2) (half_pos hε))
    filter_upwards [hshift, Filter.eventually_ge_atTop (1 : ℝ)] with R hR hR1
    dsimp only [id] at hR
    exact ((ENNReal.toReal_mono (ball_one_measure_ne_top (R + 1))
      (measure_mono (Metric.closedBall_subset_ball (by linarith)))).trans hR).trans
      (Real.exp_le_exp.mpr (by nlinarith))
  · filter_upwards [h ε hε] with R hR
    exact (ENNReal.toReal_mono (isCompact_closedBall (1 : H) R).measure_lt_top.ne
      (measure_mono Metric.ball_subset_closedBall)).trans hR

/-- Sub-exponential volume growth on open balls is equivalent to the same `limsup = 0` condition on
closed balls. -/
theorem hasSubexponentialVolumeGrowth_iff_closedBall :
    HasSubexponentialVolumeGrowth H μ ↔
      Filter.limsup
        (fun R : ℝ ↦ ((Real.log (μ (Metric.closedBall (1 : H) R)).toReal / R : ℝ) : EReal))
        Filter.atTop = 0 := by
  rw [hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp_closedBall,
    ← limsup_log_div_le_zero_iff (fun _ hR ↦ closedBall_one_toReal_pos (μ := μ) hR)]
  exact ⟨fun h ↦ le_antisymm h
    ((zero_le_liminf_log_closedBall_div (μ := μ)).trans Filter.liminf_le_limsup), le_of_eq⟩

/-- Under sub-exponential volume growth, $R^{-1} \log \mu(B(1, R)) \to 0$ as $R \to \infty$. -/
theorem HasSubexponentialVolumeGrowth.tendsto_log_ball_div
    (hgrowth : HasSubexponentialVolumeGrowth H μ) :
    Tendsto (fun R : ℝ ↦ Real.log (μ (Metric.ball (1 : H) R)).toReal / R) Filter.atTop (𝓝 0) := by
  simpa only [EReal.coe_zero] using EReal.tendsto_coe.mp <|
    tendsto_of_le_liminf_of_limsup_le (zero_le_liminf_log_ball_div (μ := μ)) (le_of_eq hgrowth.2)

/-- Under sub-exponential volume growth, $R^{-1} \log \mu(\overline{B}(1, R)) \to 0$ as
$R \to \infty$. -/
theorem HasSubexponentialVolumeGrowth.tendsto_log_closedBall_div
    (hgrowth : HasSubexponentialVolumeGrowth H μ) :
    Tendsto (fun R : ℝ ↦ Real.log (μ (Metric.closedBall (1 : H) R)).toReal / R)
      Filter.atTop (𝓝 0) := by
  simpa only [EReal.coe_zero] using EReal.tendsto_coe.mp <|
    tendsto_of_le_liminf_of_limsup_le (zero_le_liminf_log_closedBall_div (μ := μ))
      (le_of_eq ((hasSubexponentialVolumeGrowth_iff_closedBall (μ := μ)).mp hgrowth))

/-- Bridge to real-valued `Filter.limsup`: under sub-exponential volume growth on a proper space,
the real-valued limit superior of $R^{-1} \log \mu(B(1, R))$ is $0$. -/
theorem HasSubexponentialVolumeGrowth.limsup_real_eq_zero
    (hgrowth : HasSubexponentialVolumeGrowth H μ) :
    Filter.limsup (fun R : ℝ ↦ Real.log (μ (Metric.ball (1 : H) R)).toReal / R) Filter.atTop = 0 :=
  hgrowth.tendsto_log_ball_div.limsup_eq

/-- Under sub-exponential volume growth, $\mu(\overline{B}(1, n + 1))^{1/n} \to 1$ as
$n \to \infty$. -/
theorem HasSubexponentialVolumeGrowth.tendsto_rpow_inv_closedBall
    (hgrowth : HasSubexponentialVolumeGrowth H μ) :
    Tendsto (fun n : ℕ ↦ (μ (Metric.closedBall (1 : H) ((n : ℝ) + 1))).toReal ^ ((n : ℝ)⁻¹))
      Filter.atTop (𝓝 1) := by
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) Filter.atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹) Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine h1.congr' <| Filter.eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp
  have hprod : Tendsto
      (fun n : ℕ ↦ Real.log (μ (Metric.closedBall (1 : H) ((n : ℝ) + 1))).toReal * (n : ℝ)⁻¹)
      Filter.atTop (𝓝 0) := by
    have h0 := (hgrowth.tendsto_log_closedBall_div.comp hnat).mul hratio
    rw [zero_mul] at h0
    refine h0.congr' <| Filter.eventually_ge_atTop 1 |>.mono fun n _ ↦ by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [Function.comp_apply]; field_simp
  have hexp := (Real.continuous_exp.tendsto 0).comp hprod
  rw [Real.exp_zero] at hexp
  exact hexp.congr' <| Filter.eventually_ge_atTop 1 |>.mono fun n _ ↦
    (Real.rpow_def_of_pos (closedBall_one_toReal_pos (by positivity)) _).symm

/-- Under sub-exponential volume growth, for every $\beta \ge 0$, $\alpha > 0$, $c > 0$, and
$M_T \to \infty$, $\mu(\overline{B}(1, c \log M_T))^\beta / M_T^\alpha \to 0$. -/
theorem HasSubexponentialVolumeGrowth.tendsto_closedBall_log_rpow_div_rpow
    (hgrowth : HasSubexponentialVolumeGrowth H μ) {ι : Type*} {l : Filter ι}
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) {c : ℝ} (hc : 0 < c) {M : ι → ℝ}
    (hM : Tendsto M l Filter.atTop) :
    Tendsto (fun T ↦ (μ (Metric.closedBall (1 : H) (c * Real.log (M T)))).toReal ^ β /
        (M T) ^ α) l (𝓝 0) := by
  rcases hβ.eq_or_lt with rfl | hβpos
  · refine ((tendsto_rpow_neg_atTop hα).comp hM).congr' ?_
    filter_upwards [hM.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with T hMT
    simp only [Function.comp_apply, Real.rpow_zero, one_div, Real.rpow_neg hMT.le]
  · set ε : ℝ := α / (2 * c * β)
    have hbound_ev := ((Real.tendsto_log_atTop.comp hM).const_mul_atTop hc).eventually
      ((hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp_closedBall (μ := μ)).mp
        hgrowth ε (by positivity))
    refine squeeze_zero'
      ((hM.eventually (Filter.eventually_gt_atTop (0 : ℝ))).mono fun _ hMT ↦
        div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hMT.le _))
      ?_ ((tendsto_rpow_neg_atTop (half_pos hα)).comp hM)
    filter_upwards [hbound_ev, hM.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with T hT hMT
    have hpow : (μ (Metric.closedBall (1 : H) (c * Real.log (M T)))).toReal ^ β ≤
        (M T) ^ (α / 2) :=
      (Real.rpow_le_rpow ENNReal.toReal_nonneg hT hβpos.le).trans_eq <| by
        rw [Real.rpow_def_of_pos (Real.exp_pos _) β, Real.log_exp,
          Real.rpow_def_of_pos hMT (α / 2)]
        congr 1
        have := hc.ne'; have := hβpos.ne'; simp only [ε, Function.comp_apply]; field_simp
    refine (div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hMT.le _)).trans_eq ?_
    rw [← Real.rpow_sub hMT]; simp only [Function.comp_apply]; congr 1; ring

/-- Open-ball variant of `HasSubexponentialVolumeGrowth.tendsto_closedBall_log_rpow_div_rpow`. -/
theorem HasSubexponentialVolumeGrowth.tendsto_ball_log_rpow_div_rpow
    (hgrowth : HasSubexponentialVolumeGrowth H μ) {ι : Type*} {l : Filter ι}
    {β α : ℝ} (hβ : 0 ≤ β) (hα : 0 < α) {c : ℝ} (hc : 0 < c) {M : ι → ℝ}
    (hM : Tendsto M l Filter.atTop) :
    Tendsto (fun T ↦ (μ (Metric.ball (1 : H) (c * Real.log (M T)))).toReal ^ β /
        (M T) ^ α) l (𝓝 0) :=
  squeeze_zero'
    ((hM.eventually (Filter.eventually_gt_atTop (0 : ℝ))).mono fun _ hMT ↦
      div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg hMT.le _))
    ((hM.eventually (Filter.eventually_gt_atTop (0 : ℝ))).mono fun _ hMT ↦
      div_le_div_of_nonneg_right (Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (isCompact_closedBall (1 : H) _).measure_lt_top.ne
          (measure_mono Metric.ball_subset_closedBall)) hβ) (Real.rpow_nonneg hMT.le _))
    (hgrowth.tendsto_closedBall_log_rpow_div_rpow hβ hα hc hM)

end SubexponentialBasic

/-! ### 2. Automatic unimodularity from sub-exponential volume growth -/

section Unimodularity

private lemma dist_pow_one_le {H : Type*} [Group H] [PseudoMetricSpace H]
    (hdist : ∀ g x y : H, dist (g * x) (g * y) = dist x y) (h₀ : H) (n : ℕ) :
    dist (h₀ ^ n) 1 ≤ (n : ℝ) * dist h₀ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc dist (h₀ ^ (n + 1)) 1 = dist (h₀ * h₀ ^ n) 1 := by rw [pow_succ']
      _ ≤ dist (h₀ * h₀ ^ n) (h₀ * 1) + dist h₀ 1 := by rw [mul_one]; exact dist_triangle _ _ _
      _ = dist (h₀ ^ n) 1 + dist h₀ 1 := by rw [hdist]
      _ ≤ ((n + 1 : ℕ) : ℝ) * dist h₀ 1 := by push_cast; linarith

private lemma image_mul_right_closedBall_subset {H : Type*} [Group H] [PseudoMetricSpace H]
    (hdist : ∀ g x y : H, dist (g * x) (g * y) = dist x y) (h₀ : H) (n : ℕ) :
    (· * h₀ ^ n) '' Metric.closedBall (1 : H) 1 ⊆
      Metric.closedBall (1 : H) (((n : ℝ) + 1) * (dist h₀ 1 + 1)) := by
  rintro _ ⟨x, hx, rfl⟩; rw [Metric.mem_closedBall] at hx ⊢
  have h1 : dist (x * h₀ ^ n) 1 = dist (h₀ ^ n) x⁻¹ := by
    simpa [inv_mul_cancel_left] using (hdist x⁻¹ (x * h₀ ^ n) 1).symm
  have h2 : dist (1 : H) x⁻¹ = dist x 1 := by simpa [mul_inv_cancel] using (hdist x 1 x⁻¹).symm
  calc dist (x * h₀ ^ n) 1 = dist (h₀ ^ n) x⁻¹ := h1
    _ ≤ dist (h₀ ^ n) 1 + dist x 1 := by rw [← h2]; exact dist_triangle _ _ _
    _ ≤ (n : ℝ) * dist h₀ 1 + 1 := add_le_add (dist_pow_one_le hdist h₀ n) hx
    _ ≤ ((n : ℝ) + 1) * (dist h₀ 1 + 1) := by nlinarith [dist_nonneg (x := h₀) (y := 1)]

variable {H : Type*} [Group H] [PseudoMetricSpace H] [IsTopologicalGroup H] [ProperSpace H]
  [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsHaarMeasure]

private lemma measure_image_mul_right_eq (g : H) (s : Set H) :
    μ ((· * g) '' s) = (Measure.modularCharacter g⁻¹ : ℝ≥0∞) * μ s := by
  have heq : (· * g) '' s = (· * g⁻¹) ⁻¹' s := by
    ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa [mul_assoc] using hy,
      fun hx ↦ ⟨x * g⁻¹, hx, by simp [mul_assoc]⟩⟩
  have hme := (MeasurableEquiv.mulRight g⁻¹).map_apply (μ := μ) s
  rw [MeasurableEquiv.coe_mulRight] at hme
  rw [heq, ← hme, congrArg (fun ν : Measure H ↦ ν s)
    (Measure.map_right_mul_eq_modularCharacterFun_smul μ g⁻¹), smul_apply, ENNReal.smul_def,
    smul_eq_mul]; rfl

/-- If a left Haar measure on a proper pseudometric topological group with a left-invariant metric
has sub-exponential volume growth, then the modular character is identically `1`. -/
theorem HasSubexponentialVolumeGrowth.modularCharacter_eq_one
    (hgrowth : HasSubexponentialVolumeGrowth H μ)
    (hdist : ∀ g x y : H, dist (g * x) (g * y) = dist x y) (h₀ : H) :
    Measure.modularCharacter h₀ = 1 := by
  have hle : ∀ g : H, (Measure.modularCharacter g⁻¹ : ℝ) ≤ 1 := by
    intro g; by_contra hgt; push Not at hgt
    set Δ : ℝ := (Measure.modularCharacter g⁻¹ : ℝ)
    set d : ℝ := dist g 1 + 1
    have hd : 0 < d := by linarith [dist_nonneg (x := g) (y := 1)]
    set ε : ℝ := Real.log Δ / (2 * d)
    have hlogΔ : 0 < Real.log Δ := Real.log_pos hgt
    have hUpos := closedBall_one_toReal_pos (μ := μ) zero_lt_one
    have hev := ((tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const hd).eventually
      ((hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp_closedBall (μ := μ)).mp
        hgrowth ε (by positivity))
    have hcontra : ∀ᶠ n : ℕ in Filter.atTop,
        ((n : ℝ) - 1) * (Real.log Δ / 2) +
          Real.log (μ (Metric.closedBall (1 : H) 1)).toReal ≤ 0 := by
      filter_upwards [hev] with n hn
      have hmeas : Δ ^ n * (μ (Metric.closedBall (1 : H) 1)).toReal ≤
          (μ (Metric.closedBall (1 : H) (((n : ℝ) + 1) * d))).toReal := by
        have hsub := measure_mono (μ := μ) (image_mul_right_closedBall_subset hdist g n)
        rw [measure_image_mul_right_eq (μ := μ) (g ^ n)] at hsub
        have hfin := ENNReal.toReal_mono (isCompact_closedBall (1 : H) _).measure_lt_top.ne hsub
        have hpc : (Measure.modularCharacter (g ^ n)⁻¹ : ℝ≥0∞).toReal = Δ ^ n := by
          rw [← inv_pow, map_pow, ENNReal.coe_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
        rwa [ENNReal.toReal_mul, hpc] at hfin
      have hlog_le := (Real.log_le_log (mul_pos (pow_pos (by linarith) n) hUpos)
        (hmeas.trans hn)).trans_eq (Real.log_exp _)
      rw [Real.log_mul (pow_pos (by linarith) n).ne' hUpos.ne', Real.log_pow] at hlog_le
      have hεd : ε * (((n : ℝ) + 1) * d) = ((n : ℝ) + 1) * (Real.log Δ / 2) := by
        have := hd.ne'; simp only [ε]; field_simp
      linarith
    have hdiv : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) * (Real.log Δ / 2) +
        Real.log (μ (Metric.closedBall (1 : H) 1)).toReal) Filter.atTop Filter.atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (half_pos hlogΔ)).atTop_add tendsto_const_nhds
    obtain ⟨_, hn1, hn2⟩ :=
      (hcontra.and (hdiv.eventually (Filter.eventually_gt_atTop (0 : ℝ)))).exists
    linarith
  have h1 : (Measure.modularCharacter h₀ : ℝ) ≤ 1 := by simpa using hle h₀⁻¹
  have h2 : (Measure.modularCharacter h₀⁻¹ : ℝ) ≤ 1 := hle h₀
  have hmul : (Measure.modularCharacter h₀ : ℝ) * (Measure.modularCharacter h₀⁻¹ : ℝ) = 1 := by
    exact_mod_cast (show Measure.modularCharacter h₀ * Measure.modularCharacter h₀⁻¹ = 1 by
      rw [← map_mul, mul_inv_cancel, map_one])
  have hpos : (0 : ℝ) < (Measure.modularCharacter h₀ : ℝ) := by
    exact_mod_cast Measure.modularCharacterFun_pos h₀
  exact_mod_cast (show (Measure.modularCharacter h₀ : ℝ) = 1 by nlinarith)

/-- A left Haar measure of sub-exponential volume growth on a proper pseudometric topological group
with a left-invariant metric is automatically right-invariant (unimodular). -/
theorem HasSubexponentialVolumeGrowth.isMulRightInvariant
    (hgrowth : HasSubexponentialVolumeGrowth H μ)
    (hdist : ∀ g x y : H, dist (g * x) (g * y) = dist x y) : μ.IsMulRightInvariant :=
  ⟨fun g ↦ by
    rw [Measure.map_right_mul_eq_modularCharacterFun_smul μ g]
    change (Measure.modularCharacter g) • μ = μ
    rw [hgrowth.modularCharacter_eq_one hdist g, one_smul]⟩

end Unimodularity

/-! ### 3. Exponential-decay $L^1$ integrability -/

section ExponentialDecayIntegrability

variable {H E : Type*} [Group H] [PseudoMetricSpace H] [ProperSpace H]
  [MeasurableSpace H] [BorelSpace H] {μ : Measure H}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] [NormedAddCommGroup E]

/-- On a proper Borel pseudometric group with sub-exponential volume growth, any a.e. strongly
measurable function bounded a.e. by $C e^{-\alpha d(h, 1)}$ ($\alpha > 0$) is Bochner integrable. -/
theorem integrable_of_ae_norm_le_exp_neg_dist (hgrowth : HasSubexponentialVolumeGrowth H μ)
    {φ : H → E} (hφ : AEStronglyMeasurable φ μ) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hbound : ∀ᵐ h ∂μ, ‖φ h‖ ≤ C * Real.exp (-α * dist h 1)) : Integrable φ μ := by
  refine ⟨hφ, ?_⟩; rw [HasFiniteIntegral]
  set A : ℕ → Set H := fun n ↦ {h : H | (n : ℝ) ≤ dist h 1 ∧ dist h 1 < (n : ℝ) + 1}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    (measurableSet_le measurable_const (continuous_id.dist continuous_const).measurable).inter
      (measurableSet_lt (continuous_id.dist continuous_const).measurable measurable_const)
  have huniv : (⋃ n : ℕ, A n) = Set.univ := by
    ext h; simp only [mem_iUnion, mem_univ, iff_true, A, Set.mem_ofPred_eq]
    exact ⟨⌊dist h 1⌋₊, Nat.floor_le dist_nonneg, Nat.lt_floor_add_one (dist h 1)⟩
  have hstep : ∫⁻ h, ‖φ h‖ₑ ∂μ ≤ ∑' n : ℕ, ENNReal.ofReal (C * Real.exp (-α * (n : ℝ)) *
      (μ (Metric.closedBall (1 : H) ((n : ℝ) + 1))).toReal) := by
    calc ∫⁻ h, ‖φ h‖ₑ ∂μ
        ≤ ∫⁻ h, ENNReal.ofReal (C * Real.exp (-α * dist h 1)) ∂μ :=
          lintegral_mono_ae <| hbound.mono fun h hh ↦ by
            rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hh
      _ = ∫⁻ h in ⋃ n : ℕ, A n, ENNReal.ofReal (C * Real.exp (-α * dist h 1)) ∂μ := by
          rw [huniv, Measure.restrict_univ]
      _ ≤ ∑' n : ℕ, ∫⁻ h in A n, ENNReal.ofReal (C * Real.exp (-α * dist h 1)) ∂μ :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * Real.exp (-α * (n : ℝ)) *
            (μ (Metric.closedBall (1 : H) ((n : ℝ) + 1))).toReal) := by
          refine tsum_le_tsum fun n ↦ ?_
          have hsub : A n ⊆ Metric.closedBall (1 : H) ((n : ℝ) + 1) := fun _ hh ↦
            Metric.mem_closedBall.mpr hh.2.le
          calc ∫⁻ h in A n, ENNReal.ofReal (C * Real.exp (-α * dist h 1)) ∂μ
              ≤ ∫⁻ _ in A n, ENNReal.ofReal (C * Real.exp (-α * (n : ℝ))) ∂μ :=
                lintegral_mono_ae (ae_restrict_of_forall_mem (hA_meas n) fun _ hh ↦
                  ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hh.1])) hC))
            _ = ENNReal.ofReal (C * Real.exp (-α * (n : ℝ))) * μ (A n) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (C * Real.exp (-α * (n : ℝ))) *
                  μ (Metric.closedBall (1 : H) ((n : ℝ) + 1)) := by gcongr
            _ = ENNReal.ofReal (C * Real.exp (-α * (n : ℝ)) *
                  (μ (Metric.closedBall (1 : H) ((n : ℝ) + 1))).toReal) := by
                symm; rw [ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_toReal (isCompact_closedBall (1 : H) _).measure_lt_top.ne]
  have hsumm : Summable (fun n : ℕ ↦
      C * Real.exp (-α * (n : ℝ)) * (μ (Metric.closedBall (1 : H) ((n : ℝ) + 1))).toReal) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually
        ((hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp_closedBall (μ := μ)).mp
          hgrowth (α / 2) (half_pos hα))
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦
      (mul_le_mul_of_nonneg_left (hN (n + N) (Nat.le_add_left N n)) (by positivity)).trans_eq <| by
        dsimp only [Function.comp_apply]
        rw [← Real.exp_natCast_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; push_cast; ring)
      (((summable_geometric_of_lt_one (Real.exp_nonneg (-(α / 2)))
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left
        (C * Real.exp (α / 2))).comp_injective (add_left_injective N))
  exact hstep.trans_lt <| by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm]; exact ENNReal.ofReal_lt_top

/-- Pointwise version of `PaperLib.MeasureTheory.integrable_of_ae_norm_le_exp_neg_dist`. -/
theorem integrable_of_norm_le_exp_neg_dist (hgrowth : HasSubexponentialVolumeGrowth H μ)
    {φ : H → E} (hφ : AEStronglyMeasurable φ μ) {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hbound : ∀ h : H, ‖φ h‖ ≤ C * Real.exp (-α * dist h 1)) : Integrable φ μ :=
  integrable_of_ae_norm_le_exp_neg_dist hgrowth hφ hC hα (Filter.Eventually.of_forall hbound)

end ExponentialDecayIntegrability

/-! ### 4. Right Følner families and double-integral convolution convergence -/

section RightFolnerDef

section
variable {ι H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  (μ : Measure H) (F : ι → Set H) (l : Filter ι)

/-- A family `F : ι → Set H` is a **right Følner family** with respect to `μ : Measure H` along a
filter `l : Filter ι` if every `F T` is compact with nonempty interior, satisfies
`0 < μ (F T)` and `μ (F T) ≠ ⊤`, and satisfies $\mu(F_T \triangle F_T h) / \mu(F_T) \to 0$
along `l` for every `h : H`. Requiring `0 < μ (F T) < ∞` prevents vacuous `0 / 0` satisfaction under
`ENNReal.toReal ⊤ = 0` or null-measure families. -/
@[expose] def IsRightFolnerFamily : Prop :=
  (∀ T, IsCompact (F T)) ∧ (∀ T, (interior (F T)).Nonempty) ∧
    (∀ T, 0 < μ (F T)) ∧ (∀ T, μ (F T) ≠ ⊤) ∧
    ∀ h : H, Tendsto
      (fun T ↦ (μ (symmDiff (F T) ((· * h) '' F T))).toReal / (μ (F T)).toReal) l (𝓝 0)

/-- Definitional characterization of `PaperLib.MeasureTheory.IsRightFolnerFamily`. -/
theorem isRightFolnerFamily_def : IsRightFolnerFamily μ F l ↔
    (∀ T, IsCompact (F T)) ∧ (∀ T, (interior (F T)).Nonempty) ∧
      (∀ T, 0 < μ (F T)) ∧ (∀ T, μ (F T) ≠ ⊤) ∧
      ∀ h : H, Tendsto
        (fun T ↦ (μ (symmDiff (F T) ((· * h) '' F T))).toReal / (μ (F T)).toReal) l (𝓝 0) :=
  Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.IsRightFolnerFamily`. -/
theorem isRightFolnerFamily_iff : IsRightFolnerFamily μ F l ↔
    (∀ T, IsCompact (F T)) ∧ (∀ T, (interior (F T)).Nonempty) ∧
      (∀ T, 0 < μ (F T)) ∧ (∀ T, μ (F T) ≠ ⊤) ∧
      ∀ h : H, Tendsto
        (fun T ↦ (μ (symmDiff (F T) ((· * h) '' F T))).toReal / (μ (F T)).toReal) l (𝓝 0) :=
  Iff.rfl
end

namespace IsRightFolnerFamily

private lemma mul_section_eq {H : Type*} [Group H] (A : Set H) (h : H) :
    {h₁ : H | h₁ ∈ A ∧ h₁ * h ∈ A} = A ∩ (· * h⁻¹) '' A := by
  ext h₁; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_image]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h₁ * h, h2, by simp [mul_assoc]⟩,
    fun ⟨h1, y, hy, hyx⟩ ↦ ⟨h1, by rw [← hyx, inv_mul_cancel_right]; exact hy⟩⟩

private lemma measurable_measure_inter_mul_inv {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [SigmaFinite μ] {A : Set H} (hA : MeasurableSet A) :
    Measurable (fun h : H ↦ μ (A ∩ (· * h⁻¹) '' A)) := by
  classical
  set S : Set (H × H) := {p : H × H | p.1 ∈ A ∧ p.1 * p.2 ∈ A}
  have hS : MeasurableSet S := (measurable_fst hA).inter (measurable_mul hA)
  let k : H → H → ℝ≥0∞ := fun h₁ h ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h₁, h)
  have hk : Measurable (Function.uncurry k) := measurable_const.indicator hS
  convert hk.lintegral_prod_left (μ := μ) using 1
  ext h
  have hsec : MeasurableSet (A ∩ (· * h⁻¹) '' A) := by
    rw [← mul_section_eq]; exact measurable_prodMk_right hS
  have hfun : (fun h₁ ↦ k h₁ h) = (A ∩ (· * h⁻¹) '' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext h₁; simp only [k, indicator, S, Set.mem_ofPred_eq]
    exact if_congr (Set.ext_iff.mp (mul_section_eq A h) h₁) rfl rfl
  rw [hfun]; exact (lintegral_indicator_one hsec).symm

variable {ι H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  {μ : Measure H} {F : ι → Set H} {l : Filter ι}

/-- Every member of a right Følner family is compact. -/
theorem isCompact (hF : IsRightFolnerFamily μ F l) (T : ι) : IsCompact (F T) := hF.1 T

/-- Every member of a right Følner family has nonempty interior. -/
theorem nonempty_interior (hF : IsRightFolnerFamily μ F l) (T : ι) :
    (interior (F T)).Nonempty := hF.2.1 T

/-- Every member of a right Følner family has strictly positive measure. -/
theorem measure_pos (hF : IsRightFolnerFamily μ F l) (T : ι) : 0 < μ (F T) := hF.2.2.1 T

/-- Every member of a right Følner family has finite measure. -/
theorem measure_ne_top (hF : IsRightFolnerFamily μ F l) (T : ι) : μ (F T) ≠ ⊤ := hF.2.2.2.1 T

/-- Every member of a right Følner family has strictly positive finite real measure. -/
theorem measure_toReal_pos (hF : IsRightFolnerFamily μ F l) (T : ι) : 0 < (μ (F T)).toReal :=
  ENNReal.toReal_pos (hF.measure_pos T).ne' (hF.measure_ne_top T)

/-- Relative right-translation symmetric-difference decay along `l`. -/
theorem tendsto_symmDiff_div (hF : IsRightFolnerFamily μ F l) (h : H) :
    Tendsto (fun T ↦ (μ (symmDiff (F T) ((· * h) '' F T))).toReal / (μ (F T)).toReal) l (𝓝 0) :=
  hF.2.2.2.2 h

/-- For a right Følner family, the relative overlap $\mu(F_T \cap F_T h^{-1}) / \mu(F_T)$ converges
to $1$ for every $h \in H$. -/
theorem tendsto_inter_div_one [ContinuousMul H] [IsFiniteMeasureOnCompacts μ]
    (hF : IsRightFolnerFamily μ F l) (h : H) :
    Tendsto (fun T ↦ (μ (F T ∩ (· * h⁻¹) '' F T)).toReal / (μ (F T)).toReal) l (𝓝 1) := by
  have hlow : Tendsto
      (fun T ↦ 1 - (μ (symmDiff (F T) ((· * h⁻¹) '' F T))).toReal / (μ (F T)).toReal)
      l (𝓝 1) := by simpa using tendsto_const_nhds.sub (hF.tendsto_symmDiff_div h⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun T ↦ ?_)
    (fun T ↦ (div_le_one (hF.measure_toReal_pos T)).mpr
      (ENNReal.toReal_mono (hF.measure_ne_top T) (measure_mono inter_subset_left)))
  have hFT_ne := hF.measure_ne_top T
  have hsymm_ne : μ (symmDiff (F T) ((· * h⁻¹) '' F T)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨hFT_ne, ((hF.isCompact T).image (continuous_mul_const h⁻¹)).measure_lt_top.ne⟩)
      ((measure_mono fun _ hx ↦ symmDiff_subset_union hx).trans (measure_union_le _ _))
  have hinter_ne : μ (F T ∩ (· * h⁻¹) '' F T) ≠ ⊤ :=
    ne_top_of_le_ne_top hFT_ne (measure_mono inter_subset_left)
  have hcov : μ (F T) ≤
      μ (F T ∩ (· * h⁻¹) '' F T) + μ (symmDiff (F T) ((· * h⁻¹) '' F T)) :=
    ((measure_mono fun x hx ↦ by by_cases h' : x ∈ (· * h⁻¹) '' F T <;> simp [hx]).trans
      (measure_union_le _ _)).trans (add_le_add le_rfl (measure_mono subset_union_left))
  have hreal : (μ (F T)).toReal ≤
      (μ (F T ∩ (· * h⁻¹) '' F T)).toReal + (μ (symmDiff (F T) ((· * h⁻¹) '' F T))).toReal := by
    rw [← ENNReal.toReal_add hinter_ne hsymm_ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hinter_ne, hsymm_ne⟩) hcov
  rw [sub_le_iff_le_add, ← add_div, one_le_div (hF.measure_toReal_pos T)]; linarith

/-- **Følner double-integral convolution limit** (assuming each `F T` is measurable): for any
`φ ∈ L¹(μ; E)` on a second-countable Borel topological group with a σ-finite left-invariant
measure, $\mu(F_T)^{-1} \int_{F_T} \int_{F_T} \varphi(h_1^{-1} h_2)\,d\mu(h_2)\,d\mu(h_1) \to
\int_H \varphi\,d\mu$ along a countably generated filter `l`. -/
theorem tendsto_double_integral_mul_inv_of_measurableSet
    [IsTopologicalGroup H] [SecondCountableTopology H] [BorelSpace H]
    [SigmaFinite μ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    [l.IsCountablyGenerated] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hF : IsRightFolnerFamily μ F l) (hF_meas : ∀ T, MeasurableSet (F T))
    {φ : H → E} (hφ : Integrable φ μ) :
    Tendsto (fun T ↦ (μ (F T)).toReal⁻¹ • ∫ h₁ in F T, ∫ h₂ in F T, φ (h₁⁻¹ * h₂) ∂μ ∂μ)
      l (𝓝 (∫ h, φ h ∂μ)) := by
  classical
  by_cases hE : CompleteSpace E
  · have hrewrite : ∀ T,
        (μ (F T)).toReal⁻¹ • ∫ h₁ in F T, ∫ h₂ in F T, φ (h₁⁻¹ * h₂) ∂μ ∂μ =
          ∫ h, ((μ (F T ∩ (· * h⁻¹) '' F T)).toReal / (μ (F T)).toReal) • φ h ∂μ := by
      intro T
      set S : Set (H × H) := {p : H × H | p.1 ∈ F T ∧ p.1 * p.2 ∈ F T}
      have hS_meas : MeasurableSet S :=
        (measurable_fst (hF_meas T)).inter (measurable_mul (hF_meas T))
      let g : H → H → E := fun h₁ h ↦ S.indicator (fun p : H × H ↦ φ p.2) (h₁, h)
      have h_inner : ∀ h₁,
          (F T).indicator (fun h₁ ↦ ∫ h₂ in F T, φ (h₁⁻¹ * h₂) ∂μ) h₁ = ∫ h, g h₁ h ∂μ := by
        intro h₁; by_cases hh₁ : h₁ ∈ F T
        · simp only [indicator_of_mem hh₁]
          rw [← integral_indicator (hF_meas T), ← integral_mul_left_eq_self _ h₁]
          congr 1 with h; by_cases h12 : h₁ * h ∈ F T
          · simp [g, indicator_of_mem h12, indicator_of_mem (show (h₁, h) ∈ S from ⟨hh₁, h12⟩)]
          · simp [g, indicator_of_notMem h12,
              indicator_of_notMem (show (h₁, h) ∉ S from fun h' ↦ h12 h'.2)]
        · simp only [indicator_of_notMem hh₁]
          simp [show ∀ h, g h₁ h = 0 from fun h ↦
            indicator_of_notMem (fun h' : (h₁, h) ∈ S ↦ hh₁ h'.1) _]
      have hprod_int : Integrable (Function.uncurry g) (μ.prod μ) := by
        change Integrable (S.indicator (fun p : H × H ↦ φ p.2)) (μ.prod μ)
        refine ⟨(hφ.aestronglyMeasurable.comp_snd).indicator hS_meas, ?_⟩
        rw [HasFiniteIntegral, lintegral_prod _
          ((hφ.aestronglyMeasurable.comp_snd).indicator hS_meas).eNorm]
        calc ∫⁻ h₁, ∫⁻ h, ‖S.indicator (fun p : H × H ↦ φ p.2) (h₁, h)‖ₑ ∂μ ∂μ
            ≤ ∫⁻ h₁, (F T).indicator (fun _ ↦ ∫⁻ h, ‖φ h‖ₑ ∂μ) h₁ ∂μ := by
              refine lintegral_mono fun h₁ ↦ ?_; by_cases hh₁ : h₁ ∈ F T
              · simp only [indicator_of_mem hh₁]
                exact lintegral_mono fun h ↦ by by_cases hm : (h₁, h) ∈ S <;> simp [hm]
              · simp only [indicator_of_notMem hh₁]
                simp [show ∀ h, ‖S.indicator (fun p : H × H ↦ φ p.2) (h₁, h)‖ₑ = 0 from fun h ↦ by
                  simp [indicator_of_notMem (show (h₁, h) ∉ S from fun h' ↦ hh₁ h'.1)]]
          _ = (∫⁻ h, ‖φ h‖ₑ ∂μ) * μ (F T) := by
              rw [lintegral_indicator (hF_meas T), setLIntegral_const]
          _ < ⊤ := ENNReal.mul_lt_top hφ.2 (lt_top_iff_ne_top.mpr (hF.measure_ne_top T))
      have hswap : ∫ h₁ in F T, ∫ h₂ in F T, φ (h₁⁻¹ * h₂) ∂μ ∂μ =
          ∫ h, (μ (F T ∩ (· * h⁻¹) '' F T)).toReal • φ h ∂μ := by
        rw [← integral_indicator (hF_meas T)]; simp_rw [h_inner]
        rw [integral_integral_swap hprod_int]; congr 1 with h
        have hsec : MeasurableSet (F T ∩ (· * h⁻¹) '' F T) := by
          rw [← mul_section_eq]; exact measurable_prodMk_right hS_meas
        have hfun : (fun h₁ ↦ g h₁ h) = (F T ∩ (· * h⁻¹) '' F T).indicator (fun _ ↦ φ h) := by
          ext h₁; simp only [g, indicator, S, Set.mem_ofPred_eq]
          exact if_congr (Set.ext_iff.mp (mul_section_eq (F T) h) h₁) rfl rfl
        rw [hfun, integral_indicator_const (φ h) hsec]; rfl
      rw [hswap, ← integral_smul]; congr 1 with h; rw [smul_smul, div_eq_inv_mul]
    simp_rw [hrewrite]
    refine tendsto_integral_filter_of_dominated_convergence (fun h ↦ ‖φ h‖)
      (Filter.Eventually.of_forall fun T ↦
        ((measurable_measure_inter_mul_inv (μ := μ) (hF_meas T)).ennreal_toReal.div_const
          _).aestronglyMeasurable.smul hφ.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun T ↦ Filter.Eventually.of_forall fun h ↦ ?_) hφ.norm
      (Filter.Eventually.of_forall fun h ↦ by
        simpa using (hF.tendsto_inter_div_one h).smul_const (φ h))
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    have hle1 : (μ (F T ∩ (· * h⁻¹) '' F T)).toReal / (μ (F T)).toReal ≤ 1 :=
      (div_le_one (hF.measure_toReal_pos T)).mpr
        (ENNReal.toReal_mono (hF.measure_ne_top T) (measure_mono inter_subset_left))
    exact (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)).trans_eq (one_mul _)
  · simp [integral_of_not_completeSpace hE, tendsto_const_nhds]

/-- **Følner double-integral convolution limit** on a Hausdorff second-countable Borel topological
group: for any `φ ∈ L¹(μ; E)`,
$\mu(F_T)^{-1} \int_{F_T} \int_{F_T} \varphi(h_1^{-1} h_2)\,d\mu(h_2)\,d\mu(h_1) \to
\int_H \varphi\,d\mu$. -/
theorem tendsto_double_integral_mul_inv
    [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H] [BorelSpace H]
    [SigmaFinite μ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    [l.IsCountablyGenerated] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hF : IsRightFolnerFamily μ F l) {φ : H → E} (hφ : Integrable φ μ) :
    Tendsto (fun T ↦ (μ (F T)).toReal⁻¹ • ∫ h₁ in F T, ∫ h₂ in F T, φ (h₁⁻¹ * h₂) ∂μ ∂μ)
      l (𝓝 (∫ h, φ h ∂μ)) :=
  hF.tendsto_double_integral_mul_inv_of_measurableSet
    (fun T ↦ (hF.isCompact T).isClosed.measurableSet) hφ

/-- Real-valued scalar-multiplication form of
`PaperLib.MeasureTheory.IsRightFolnerFamily.tendsto_double_integral_mul_inv`. -/
theorem tendsto_double_integral_mul_inv_real
    [IsTopologicalGroup H] [T2Space H] [SecondCountableTopology H] [BorelSpace H]
    [SigmaFinite μ] [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    [l.IsCountablyGenerated]
    (hF : IsRightFolnerFamily μ F l) {φ : H → ℝ} (hφ : Integrable φ μ) :
    Tendsto (fun T ↦ (μ (F T)).toReal⁻¹ * ∫ h₁ in F T, ∫ h₂ in F T, φ (h₁⁻¹ * h₂) ∂μ ∂μ)
      l (𝓝 (∫ h, φ h ∂μ)) :=
  hF.tendsto_double_integral_mul_inv hφ

end IsRightFolnerFamily

end RightFolnerDef

/-! ### 5. Canonical positive and negative witnesses -/

section Witnesses

/-- Lebesgue measure viewed as a Haar measure on `Multiplicative (EuclideanSpace ℝ (Fin d))`. -/
@[expose] noncomputable def multiplicativeVolume (d : ℕ) :
    Measure (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- Definitional equation for `PaperLib.MeasureTheory.multiplicativeVolume`. -/
theorem multiplicativeVolume_def (d : ℕ) :
    multiplicativeVolume d = (volume : Measure (EuclideanSpace ℝ (Fin d))) := rfl

local instance instIsFiniteMeasureOnCompactsMultiplicativeVolume (d : ℕ) :
    IsFiniteMeasureOnCompacts (multiplicativeVolume d) :=
  TauCeti.instIsFiniteMeasureOnCompactsMultiplicative (volume : Measure (EuclideanSpace ℝ (Fin d)))

local instance instIsOpenPosMeasureMultiplicativeVolume (d : ℕ) :
    (multiplicativeVolume d).IsOpenPosMeasure :=
  TauCeti.instIsOpenPosMeasureMultiplicative (volume : Measure (EuclideanSpace ℝ (Fin d)))

private lemma volume_ball_mult_euc_toReal {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    (multiplicativeVolume d
      (Metric.ball (1 : Multiplicative (EuclideanSpace ℝ (Fin d))) r)).toReal =
      r ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  change (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal = _
  rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin d)) hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d)]

private lemma volume_closedBall_mult_euc_toReal {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    (multiplicativeVolume d
      (Metric.closedBall (1 : Multiplicative (EuclideanSpace ℝ (Fin d))) r)).toReal =
      r ^ d * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  change (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)).toReal = _
  rw [Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin d)) hr,
    Measure.addHaar_closedBall_eq_addHaar_ball, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d)]

/-- `Multiplicative (EuclideanSpace ℝ (Fin d))` (`1 ≤ d`) equipped with Lebesgue measure has
sub-exponential volume growth. -/
theorem hasSubexponentialVolumeGrowth_multiplicative_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    HasSubexponentialVolumeGrowth (Multiplicative (EuclideanSpace ℝ (Fin d)))
      (multiplicativeVolume d) := by
  rw [hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp]; intro ε hε
  set c : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hc_pos : 0 < c := ball_one_toReal_pos (μ := multiplicativeVolume d) zero_lt_one
  have hlog : Tendsto (fun R : ℝ ↦ (d : ℝ) * (Real.log R / R) + Real.log c / R)
      Filter.atTop (𝓝 0) := by
    have h0 : Tendsto (fun R : ℝ ↦ Real.log R / R) Filter.atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using (tendsto_const_nhds.mul h0).add (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [hlog.eventually (eventually_le_nhds hε), Filter.eventually_gt_atTop (0 : ℝ)]
    with R hR hRpos
  rw [volume_ball_mult_euc_toReal hd hRpos.le]
  refine (Real.exp_log (mul_pos (pow_pos hRpos d) hc_pos)).symm.trans_le (Real.exp_le_exp.mpr ?_)
  rw [Real.log_mul (pow_pos hRpos d).ne' hc_pos.ne', Real.log_pow]
  exact (div_le_iff₀ hRpos).mp (by simpa [add_div, mul_div_assoc] using hR)

/-- Closed balls of diverging positive radii in `Multiplicative (EuclideanSpace ℝ (Fin d))`
(`1 ≤ d`) form a right Følner family with respect to Lebesgue measure. -/
theorem isRightFolnerFamily_closedBall_multiplicative_euclideanSpace
    {ι : Type*} {l : Filter ι} {d : ℕ} (hd : 1 ≤ d) {R : ι → ℝ}
    (hRpos : ∀ T, 0 < R T) (hR : Tendsto R l Filter.atTop) :
    IsRightFolnerFamily (multiplicativeVolume d)
      (fun T ↦ Metric.closedBall (1 : Multiplicative (EuclideanSpace ℝ (Fin d))) (R T)) l := by
  let B : ℝ → Set (Multiplicative (EuclideanSpace ℝ (Fin d))) := Metric.closedBall 1
  refine ⟨fun _ ↦ isCompact_closedBall _ _,
    fun T ↦ ⟨1, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 1 (hRpos T))⟩,
    fun T ↦ (isOpen_interior.measure_pos (multiplicativeVolume d)
      ⟨1, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 1 (hRpos T))⟩).trans_le
      (measure_mono interior_subset),
    fun _ ↦ (isCompact_closedBall _ _).measure_lt_top.ne, fun h ↦ ?_⟩
  set a : ℝ := dist h (1 : Multiplicative (EuclideanSpace ℝ (Fin d)))
  have ha : 0 ≤ a := dist_nonneg
  set c : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hc_pos : 0 < c := closedBall_one_toReal_pos (μ := multiplicativeVolume d) zero_lt_one
  have hupper : Tendsto (fun T ↦ (1 + a / R T) ^ d - (1 - a / R T) ^ d) l (𝓝 0) := by
    have hdiv : Tendsto (fun T ↦ a / R T) l (𝓝 0) := tendsto_const_nhds.div_atTop hR
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add hdiv).pow d).sub
      ((tendsto_const_nhds (x := (1 : ℝ)).sub hdiv).pow d)
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ?_ hupper
  filter_upwards [hR.eventually (Filter.eventually_gt_atTop a)] with T hRT
  have hRTpos : 0 < R T := hRpos T
  have hsub_u : B (R T) ∪ (· * h) '' B (R T) ⊆ B (R T + a) := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact Metric.closedBall_subset_closedBall (by linarith) hx
    · rw [Metric.mem_closedBall] at hy ⊢
      have hdr : dist (y * h) h = dist y 1 := by
        change dist (y.toAdd + h.toAdd) h.toAdd = dist y.toAdd 0; simp [dist_eq_norm]
      linarith [dist_triangle (y * h) h 1]
  have hsub_i : B (R T - a) ⊆ B (R T) ∩ (· * h) '' B (R T) := by
    intro x hx; rw [Metric.mem_closedBall] at hx
    refine ⟨Metric.mem_closedBall.mpr (by linarith), x * h⁻¹, Metric.mem_closedBall.mpr ?_, by simp⟩
    have hdi : dist (x * h⁻¹) 1 = dist x h := by
      change dist (x.toAdd + -h.toAdd) 0 = dist x.toAdd h.toAdd; simp [dist_eq_norm, sub_eq_add_neg]
    linarith [dist_triangle x 1 h, dist_comm (1 : Multiplicative (EuclideanSpace ℝ (Fin d))) h]
  have hsymm_sub : symmDiff (B (R T)) ((· * h) '' B (R T)) ⊆ B (R T + a) \ B (R T - a) := by
    rintro x (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
    · exact ⟨hsub_u (Or.inl hx1), fun h' ↦ hx2 (hsub_i h').2⟩
    · exact ⟨hsub_u (Or.inr hx1), fun h' ↦ hx2 (hsub_i h').1⟩
  have hdiff_le : (multiplicativeVolume d (symmDiff (B (R T)) ((· * h) '' B (R T)))).toReal ≤
      ((R T + a) ^ d - (R T - a) ^ d) * c := by
    have hle := ENNReal.toReal_mono
      (ne_top_of_le_ne_top (isCompact_closedBall _ _).measure_lt_top.ne tsub_le_self)
      ((measure_mono (μ := multiplicativeVolume d) hsymm_sub).trans_eq
        (measure_sdiff (Metric.closedBall_subset_closedBall (by linarith))
          Metric.isClosed_closedBall.nullMeasurableSet
          (isCompact_closedBall _ _).measure_lt_top.ne))
    rw [ENNReal.toReal_sub_of_le (measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
      (isCompact_closedBall _ _).measure_lt_top.ne,
      volume_closedBall_mult_euc_toReal hd (by linarith),
      volume_closedBall_mult_euc_toReal hd (by linarith)] at hle
    linarith
  rw [volume_closedBall_mult_euc_toReal hd hRTpos.le]
  refine (div_le_div_of_nonneg_right hdiff_le (by positivity)).trans_eq ?_
  rw [mul_div_mul_right _ _ hc_pos.ne', sub_div, ← div_pow, ← div_pow, add_div, sub_div,
    div_self hRTpos.ne']

/-- In positive dimension `1 ≤ d`, closed balls of diverging radii in
`Multiplicative (EuclideanSpace ℝ (Fin d))` have volume tending to `∞`. -/
theorem tendsto_volume_closedBall_multiplicative_euclideanSpace
    {ι : Type*} {l : Filter ι} {d : ℕ} (hd : 1 ≤ d) {R : ι → ℝ} (hR : Tendsto R l Filter.atTop) :
    Tendsto (fun T ↦ (multiplicativeVolume d
        (Metric.closedBall (1 : Multiplicative (EuclideanSpace ℝ (Fin d))) (R T))).toReal)
      l Filter.atTop :=
  (((tendsto_pow_atTop (by omega : d ≠ 0)).comp hR).atTop_mul_const
    (closedBall_one_toReal_pos (μ := multiplicativeVolume d) zero_lt_one)).congr' <|
    (hR.eventually (Filter.eventually_ge_atTop (0 : ℝ))).mono fun _ hRT ↦
      (volume_closedBall_mult_euc_toReal hd hRT).symm

/-- Negative witness for `PaperLib.MeasureTheory.IsRightFolnerFamily`: on
`Multiplicative (EuclideanSpace ℝ (Fin d))` (`1 ≤ d`), the constant unit-ball family is not a
right Følner family along `Filter.atTop`. -/
theorem not_isRightFolnerFamily_const_closedBall_multiplicative_euclideanSpace
    {d : ℕ} (hd : 1 ≤ d) :
    ¬ IsRightFolnerFamily (multiplicativeVolume d)
        (fun _ : ℕ ↦ Metric.closedBall (1 : Multiplicative (EuclideanSpace ℝ (Fin d))) 1)
        Filter.atTop := by
  let B : Set (Multiplicative (EuclideanSpace ℝ (Fin d))) := Metric.closedBall 1 1
  intro hF
  let v : EuclideanSpace ℝ (Fin d) := (3 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let h : Multiplicative (EuclideanSpace ℝ (Fin d)) := Multiplicative.ofAdd v
  have hv_norm : ‖v‖ = 3 := by
    simp [v, norm_smul, EuclideanSpace.orthonormal_single.1 (⟨0, by omega⟩ : Fin d)]
  have hdisj : Disjoint B ((· * h) '' B) := by
    rw [Set.disjoint_left]; rintro x hx ⟨y, hy, rfl⟩
    have h1 : ‖y.toAdd + v‖ ≤ 1 := by
      simpa [dist_eq_norm] using (show dist (y.toAdd + v) 0 ≤ 1 from hx)
    have h2 : ‖y.toAdd‖ ≤ 1 := by simpa [dist_eq_norm] using (show dist y.toAdd 0 ≤ 1 from hy)
    linarith [show ‖v‖ ≤ ‖y.toAdd + v‖ + ‖y.toAdd‖ by
      simpa [add_sub_cancel_left] using norm_sub_le (y.toAdd + v) y.toAdd]
  have hvol_shift : multiplicativeVolume d ((· * h) '' B) = multiplicativeVolume d B := by
    have hpre : (· * h) '' B = (· + -v) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      ext x; simp only [B, mem_image, Metric.mem_closedBall]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨Multiplicative.ofAdd (x.toAdd + -v), hx, ?_⟩⟩
      · subst hyx; change dist (y.toAdd + v + -v) 0 ≤ 1; simpa [add_assoc] using hy
      · change Multiplicative.ofAdd (x.toAdd + -v + v) = x; simp
    change volume _ = volume _; rw [hpre]; exact measure_preimage_add_right volume (-v) _
  have hmeas_symm : (multiplicativeVolume d (symmDiff B ((· * h) '' B))).toReal /
      (multiplicativeVolume d B).toReal = 2 := by
    have hm : MeasurableSet ((· * h) '' B) :=
      ((isCompact_closedBall _ _).image (continuous_mul_const h)).isClosed.measurableSet
    rw [hdisj.symmDiff_eq_sup, measure_union hdisj hm, hvol_shift,
      ENNReal.toReal_add (hF.measure_ne_top 0) (hF.measure_ne_top 0),
      ← two_mul, mul_div_cancel_right₀ _ (hF.measure_toReal_pos 0).ne']
  linarith [tendsto_nhds_unique (tendsto_const_nhds (x := (2 : ℝ)))
    ((hF.tendsto_symmDiff_div h).congr fun _ ↦ hmeas_symm)]

/-- Exponentially weighted counting measure on `Multiplicative ℤ` assigning mass $e^{|k|}$ to
each integer $k \in \mathbb{Z}$, serving as a negative witness for
`PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth`. -/
@[expose] noncomputable def expCountMeasure : Measure (Multiplicative ℤ) :=
  Measure.count.withDensity
    (fun x : Multiplicative ℤ ↦ ENNReal.ofReal (Real.exp |((Multiplicative.toAdd x : ℤ) : ℝ)|))

/-- Definitional equation for `PaperLib.MeasureTheory.expCountMeasure`. -/
theorem expCountMeasure_def :
    expCountMeasure = Measure.count.withDensity
      (fun x : Multiplicative ℤ ↦
        ENNReal.ofReal (Real.exp |((Multiplicative.toAdd x : ℤ) : ℝ)|)) := rfl

/-- Singleton evaluation of `PaperLib.MeasureTheory.expCountMeasure`:
$\nu(\{x\}) = e^{|x|}$. -/
@[simp]
theorem expCountMeasure_singleton (x : Multiplicative ℤ) :
    expCountMeasure {x} = ENNReal.ofReal (Real.exp |((Multiplicative.toAdd x : ℤ) : ℝ)|) := by
  have : MeasurableSingletonClass (Multiplicative ℤ) := inferInstanceAs (MeasurableSingletonClass ℤ)
  rw [expCountMeasure_def, withDensity_apply _ isClosed_singleton.measurableSet,
    lintegral_singleton, Measure.count_singleton x, mul_one]

/-- `expCountMeasure` is finite on compact (i.e., finite) subsets of `Multiplicative ℤ`. -/
theorem isFiniteMeasureOnCompacts_expCountMeasure :
    IsFiniteMeasureOnCompacts expCountMeasure := by
  have : MeasurableSingletonClass (Multiplicative ℤ) := inferInstanceAs (MeasurableSingletonClass ℤ)
  refine ⟨fun K hK ↦ ?_⟩
  have hfin : K.Finite := hK.finite_of_discrete
  rw [expCountMeasure_def, withDensity_apply _ hfin.measurableSet,
    ← lintegral_indicator hfin.measurableSet, lintegral_count,
    tsum_eq_sum (s := hfin.toFinset) fun x hx ↦ Set.indicator_of_notMem (by simpa using hx) _]
  exact ENNReal.sum_lt_top.mpr fun x _ ↦ by by_cases hx : x ∈ K <;> simp [hx]

/-- `expCountMeasure` assigns positive measure to every nonempty open subset of
`Multiplicative ℤ`. -/
theorem isOpenPosMeasure_expCountMeasure : expCountMeasure.IsOpenPosMeasure :=
  ⟨fun _ _ ⟨x, hx⟩ ↦ ((expCountMeasure_singleton x ▸ ENNReal.ofReal_pos.mpr
    (Real.exp_pos _)).trans_le (measure_mono (singleton_subset_iff.mpr hx))).ne'⟩

/-- Negative witness for `PaperLib.MeasureTheory.HasSubexponentialVolumeGrowth`: `expCountMeasure`
on the nontrivial proper metric group `Multiplicative ℤ` has exponential growth, hence does not
have sub-exponential volume growth. -/
theorem not_hasSubexponentialVolumeGrowth_expCountMeasure :
    ¬ HasSubexponentialVolumeGrowth (Multiplicative ℤ) expCountMeasure := by
  have := isFiniteMeasureOnCompacts_expCountMeasure
  have := isOpenPosMeasure_expCountMeasure
  rw [hasSubexponentialVolumeGrowth_iff_forall_eventually_le_exp]; intro h
  obtain ⟨R, hR, hR5⟩ := ((h (1 / 2) (by norm_num)).and (Filter.eventually_ge_atTop (5 : ℝ))).exists
  set k : ℕ := ⌊R - 1⌋₊
  have hk_lt : (k : ℝ) < R := by linarith [Nat.floor_le (show 0 ≤ R - 1 by linarith)]
  have hk_gt : R - 2 < (k : ℝ) := by linarith [Nat.lt_floor_add_one (R - 1)]
  have hx_mem : Multiplicative.ofAdd (k : ℤ) ∈ Metric.ball (1 : Multiplicative ℤ) R := by
    rw [Metric.mem_ball]; change dist (k : ℤ) 0 < R
    rwa [Int.dist_eq, Int.cast_zero, sub_zero, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hge :
      Real.exp (k : ℝ) ≤ (expCountMeasure (Metric.ball (1 : Multiplicative ℤ) R)).toReal := by
    have hfin := ENNReal.toReal_mono (ball_one_measure_ne_top (μ := expCountMeasure) R)
      (expCountMeasure_singleton _ ▸
        measure_mono (μ := expCountMeasure) (singleton_subset_iff.mpr hx_mem))
    rwa [ENNReal.toReal_ofReal (Real.exp_nonneg _), toAdd_ofAdd, Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)] at hfin
  linarith [Real.exp_le_exp.mp (hge.trans hR)]

end Witnesses

end PaperLib.MeasureTheory
