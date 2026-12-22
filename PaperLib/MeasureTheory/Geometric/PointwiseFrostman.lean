module

public import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Pointwise Lower Local Dimension and Mass Distribution Principle

This module defines the extended-real lower local dimension of a measure on a pseudometric
measurable space and proves the pointwise mass distribution principle (Rogers–Taylor–Tricot
density theorem) deriving Hausdorff measure positivity and Hausdorff dimension lower bounds from
pointwise small-ball mass bounds.

To avoid Mathlib's totalization `Real.log 0 = 0`, the logarithmic density ratio
`MeasureTheory.lowerLocalDimRatio μ x r` takes values in `EReal`: for `r ∈ (0, 1)` (where
`Real.log r < 0`), `μ (Metric.ball x r) = 0` maps to `⊤`, `μ (Metric.ball x r) = ⊤` maps to `⊥`,
and `0 < μ (Metric.ball x r) < ⊤` maps to
`((Real.log (μ (Metric.ball x r)).toReal / Real.log r : ℝ) : EReal)`. Its lower limit
`MeasureTheory.lowerLocalDim μ x` along `𝓝[>] (0 : ℝ)` is characterized identically by eventual
power-law bounds on open balls `Metric.ball` or closed balls `Metric.closedBall`.

On a Borel pseudometric space, a pointwise eventual power-law bound on an arbitrary (not
necessarily measurable) set `E` with `μ E ≠ 0` extracts a positive-mass subset `F ⊆ E` on which
`μ.restrict F` is a uniform `MeasureTheory.IsFrostmanMeasure`, immediately yielding `μH[t] E ≠ 0`
and `ENNReal.ofReal s ≤ dimH E` on Borel metric spaces.

## Main declarations

- `MeasureTheory.lowerLocalDimRatio`, `MeasureTheory.lowerLocalDim`: guarded `EReal`-valued
  logarithmic density ratio and lower local dimension along `𝓝[>] (0 : ℝ)`.
- `MeasureTheory.coe_le_lowerLocalDimRatio_iff`, `MeasureTheory.coe_lt_lowerLocalDimRatio_iff`,
  `MeasureTheory.lowerLocalDimRatio_le_coe_iff`, `MeasureTheory.lowerLocalDimRatio_anti`:
  pointwise order equivalences and antitonicity on `(0, 1)`.
- `MeasureTheory.le_lowerLocalDim_iff`, `MeasureTheory.le_lowerLocalDim_iff_closedBall`,
  `MeasureTheory.lowerLocalDim_anti`, `MeasureTheory.lowerLocalDim_le_restrict`,
  `MeasureTheory.lowerLocalDim_zero`, `MeasureTheory.lowerLocalDim_smul`,
  `MeasureTheory.lowerLocalDim_nonneg_of_exists_ball_ne_top`: API and open/closed-ball equivalence.
- `MeasureTheory.lowerLocalDim_eq_liminf_coe_log_div_log`,
  `MeasureTheory.coe_liminf_log_div_log_le_lowerLocalDim`: guarded bridges to `EReal`- and
  `ℝ`-valued `liminf` quotients.
- `MeasureTheory.exists_restrict_isFrostmanMeasure_of_eventually_measure_ball_le`: extraction of a
  positive-mass subset `F ⊆ E` whose restriction is a `MeasureTheory.IsFrostmanMeasure`.
- `MeasureTheory.hausdorffMeasure_ne_zero_of_eventually_measure_ball_le`,
  `MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le`,
  `MeasureTheory.ofReal_le_dimH_of_eventually_measure_closedBall_le`,
  `MeasureTheory.ofReal_le_dimH_of_le_lowerLocalDim`,
  `MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul`,
  `MeasureTheory.ofReal_le_dimH_of_eventually_measure_closedBall_le_mul`,
  `MeasureTheory.ofReal_le_dimH_of_liminf_coe_log_div_log`,
  `MeasureTheory.ofReal_le_dimH_of_liminf_log_div_log`: pointwise mass distribution principle.
- `MeasureTheory.ofReal_le_dimH_euclideanSpace_of_le_lowerLocalDim`,
  `MeasureTheory.ofReal_le_dimH_euclideanSpace_of_liminf_log_div_log`,
  `MeasureTheory.ofReal_le_dimH_real_of_le_lowerLocalDim`,
  `MeasureTheory.ofReal_le_dimH_real_of_liminf_log_div_log`: specializations to `ℝ^n` and `ℝ`.
- `MeasureTheory.lowerLocalDim_dirac_self`, `MeasureTheory.lowerLocalDim_dirac_ne`,
  `MeasureTheory.lowerLocalDim_volume_restrict_Icc`,
  `MeasureTheory.one_le_dimH_Icc_of_pointwiseFrostman`,
  `MeasureTheory.not_le_lowerLocalDim_dirac_zero`: positive and negative witnesses.

## References

* Mumtaz Hussain, Benjamin Ward, *Liminf approximation sets for abstract rationals*,
  arXiv:2309.13338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

section Helpers

private lemma eventually_Ioo_zero_one : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 :=
  Ioo_mem_nhdsGT zero_lt_one

private lemma ereal_coe_le_of_forall_lt {s : ℝ} {a : EReal}
    (h : ∀ t : ℝ, t < s → (t : EReal) ≤ a) : (s : EReal) ≤ a := by
  by_contra hlt
  push Not at hlt
  cases a using EReal.rec with
  | bot => exact EReal.coe_ne_bot (s - 1) (le_bot_iff.mp (h (s - 1) (by linarith)))
  | top => exact not_top_lt hlt
  | coe u =>
    have hus : u < s := EReal.coe_lt_coe_iff.mp hlt
    have : (u + s) / 2 ≤ u := EReal.coe_le_coe_iff.mp (h ((u + s) / 2) (by linarith))
    linarith

private lemma ereal_le_of_forall_coe_le {a b : EReal}
    (h : ∀ s : ℝ, (s : EReal) ≤ a → (s : EReal) ≤ b) : a ≤ b := by
  cases a using EReal.rec with
  | bot => exact bot_le
  | coe u => exact h u le_rfl
  | top =>
    cases b using EReal.rec with
    | bot => exact False.elim (EReal.coe_ne_bot 0 (le_bot_iff.mp (h 0 le_top)))
    | top => exact le_rfl
    | coe u =>
      have : (u + 1 : ℝ) ≤ u := EReal.coe_le_coe_iff.mp (h (u + 1) le_top)
      linarith

private lemma eventually_mul_rpow_le_rpow {C t t' : ℝ} (hC : 0 < C) (htt' : t < t') :
    ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), C * r ^ t' ≤ r ^ t := by
  have hd : 0 < t' - t := sub_pos.mpr htt'
  have htend : Tendsto (fun r : ℝ ↦ r ^ (t' - t)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ (t' - t)) 0 :=
      (Real.continuous_rpow_const hd.le).continuousAt
    simpa [Real.zero_rpow hd.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [htend.eventually (gt_mem_nhds (inv_pos.mpr hC)), self_mem_nhdsWithin] with
    r hr hrpos
  have hr0 : 0 < r := hrpos
  have h1 : C * r ^ (t' - t) ≤ 1 := by
    simpa [mul_inv_cancel₀ hC.ne'] using mul_le_mul_of_nonneg_left hr.le hC.le
  calc C * r ^ t'
      = (C * r ^ (t' - t)) * r ^ t := by
          rw [mul_assoc, ← Real.rpow_add hr0, sub_add_cancel]
    _ ≤ 1 * r ^ t := mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hr0 t).le
    _ = r ^ t := one_mul _

end Helpers

section LowerLocalDim

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Guarded extended-real logarithmic density ratio `log (μ (B(x, r))) / log r` for a measure `μ`
at `x` and scale `r`. For `r ∈ (0, 1)` (where `Real.log r < 0`), `μ (Metric.ball x r) = 0` maps
to `⊤`, `μ (Metric.ball x r) = ⊤` maps to `⊥`, and positive finite ball mass maps to
`((Real.log (μ (Metric.ball x r)).toReal / Real.log r : ℝ) : EReal)`. Outside `(0, 1)` it returns
`0`. -/
noncomputable def lowerLocalDimRatio (μ : Measure X) (x : X) (r : ℝ) : EReal :=
  if 0 < r ∧ r < 1 then
    if μ (Metric.ball x r) = 0 then ⊤
    else if μ (Metric.ball x r) = ⊤ then ⊥
    else ((Real.log (μ (Metric.ball x r)).toReal / Real.log r : ℝ) : EReal)
  else 0

/-- Definitional unfolding of `MeasureTheory.lowerLocalDimRatio`. -/
lemma lowerLocalDimRatio_def (μ : Measure X) (x : X) (r : ℝ) :
    lowerLocalDimRatio μ x r =
      if 0 < r ∧ r < 1 then
        if μ (Metric.ball x r) = 0 then ⊤
        else if μ (Metric.ball x r) = ⊤ then ⊥
        else ((Real.log (μ (Metric.ball x r)).toReal / Real.log r : ℝ) : EReal)
      else 0 :=
  rfl

/-- Outside `(0, 1)`, `MeasureTheory.lowerLocalDimRatio` evaluates to `0`. -/
lemma lowerLocalDimRatio_eq_zero_of_not_mem (μ : Measure X) (x : X) {r : ℝ}
    (hr : ¬ (0 < r ∧ r < 1)) : lowerLocalDimRatio μ x r = 0 := by
  simp [lowerLocalDimRatio_def, hr]

/-- For `r ∈ (0, 1)`, zero ball mass yields `lowerLocalDimRatio μ x r = ⊤`. -/
lemma lowerLocalDimRatio_eq_top_of_measure_eq_zero {μ : Measure X} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (h0 : μ (Metric.ball x r) = 0) :
    lowerLocalDimRatio μ x r = ⊤ := by
  simp [lowerLocalDimRatio_def, hr0, hr1, h0]

/-- For `r ∈ (0, 1)`, infinite ball mass yields `lowerLocalDimRatio μ x r = ⊥`. -/
lemma lowerLocalDimRatio_eq_bot_of_measure_eq_top {μ : Measure X} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (htop : μ (Metric.ball x r) = ⊤) :
    lowerLocalDimRatio μ x r = ⊥ := by
  simp [lowerLocalDimRatio_def, hr0, hr1, htop]

/-- For `r ∈ (0, 1)` and `0 < μ (Metric.ball x r) < ⊤`, `lowerLocalDimRatio` equals the genuine
real quotient `log (μ (B(x, r))) / log r` coerced to `EReal`. -/
lemma lowerLocalDimRatio_eq_coe {μ : Measure X} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hpos : 0 < μ (Metric.ball x r))
    (htop : μ (Metric.ball x r) ≠ ⊤) :
    lowerLocalDimRatio μ x r =
      ((Real.log (μ (Metric.ball x r)).toReal / Real.log r : ℝ) : EReal) := by
  simp [lowerLocalDimRatio_def, hr0, hr1, hpos.ne', htop]

/-- The zero measure has logarithmic density ratio `⊤` on `(0, 1)` and `0` elsewhere. -/
@[simp]
lemma lowerLocalDimRatio_zero_measure (x : X) (r : ℝ) :
    lowerLocalDimRatio (0 : Measure X) x r = if 0 < r ∧ r < 1 then ⊤ else 0 := by
  by_cases hr : 0 < r ∧ r < 1 <;> simp [lowerLocalDimRatio_def, hr]

/-- Exact pointwise characterization of `(t : EReal) ≤ lowerLocalDimRatio μ x r` for `r ∈ (0, 1)`
by the ball-mass bound `μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)`. -/
theorem coe_le_lowerLocalDimRatio_iff {μ : Measure X} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    (t : EReal) ≤ lowerLocalDimRatio μ x r ↔ μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t) := by
  have hrt : 0 < r ^ t := Real.rpow_pos_of_pos hr0 t
  by_cases h0 : μ (Metric.ball x r) = 0
  · simp [lowerLocalDimRatio_eq_top_of_measure_eq_zero hr0 hr1 h0, h0]
  by_cases htop : μ (Metric.ball x r) = ⊤
  · simp [lowerLocalDimRatio_eq_bot_of_measure_eq_top hr0 hr1 htop, htop, EReal.coe_ne_bot]
  rw [lowerLocalDimRatio_eq_coe hr0 hr1 (pos_iff_ne_zero.mpr h0) htop, EReal.coe_le_coe_iff]
  calc t ≤ Real.log (μ (Metric.ball x r)).toReal / Real.log r
      ↔ Real.log (μ (Metric.ball x r)).toReal ≤ t * Real.log r :=
        le_div_iff_of_neg (Real.log_neg hr0 hr1)
    _ ↔ Real.log (μ (Metric.ball x r)).toReal ≤ Real.log (r ^ t) := by rw [Real.log_rpow hr0]
    _ ↔ (μ (Metric.ball x r)).toReal ≤ r ^ t :=
        Real.log_le_log_iff (ENNReal.toReal_pos h0 htop) hrt
    _ ↔ ENNReal.ofReal (μ (Metric.ball x r)).toReal ≤ ENNReal.ofReal (r ^ t) :=
        (ENNReal.ofReal_le_ofReal_iff hrt.le).symm
    _ ↔ μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t) := by rw [ENNReal.ofReal_toReal htop]

/-- Exact pointwise characterization of `(t : EReal) < lowerLocalDimRatio μ x r` for `r ∈ (0, 1)`
by the strict ball-mass bound `μ (Metric.ball x r) < ENNReal.ofReal (r ^ t)`. -/
theorem coe_lt_lowerLocalDimRatio_iff {μ : Measure X} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    (t : EReal) < lowerLocalDimRatio μ x r ↔ μ (Metric.ball x r) < ENNReal.ofReal (r ^ t) := by
  have hrt : 0 < r ^ t := Real.rpow_pos_of_pos hr0 t
  by_cases h0 : μ (Metric.ball x r) = 0
  · simp [lowerLocalDimRatio_eq_top_of_measure_eq_zero hr0 hr1 h0, h0, hrt]
  by_cases htop : μ (Metric.ball x r) = ⊤
  · simp [lowerLocalDimRatio_eq_bot_of_measure_eq_top hr0 hr1 htop, htop]
  rw [lowerLocalDimRatio_eq_coe hr0 hr1 (pos_iff_ne_zero.mpr h0) htop, EReal.coe_lt_coe_iff]
  calc t < Real.log (μ (Metric.ball x r)).toReal / Real.log r
      ↔ Real.log (μ (Metric.ball x r)).toReal < t * Real.log r :=
        lt_div_iff_of_neg (Real.log_neg hr0 hr1)
    _ ↔ Real.log (μ (Metric.ball x r)).toReal < Real.log (r ^ t) := by rw [Real.log_rpow hr0]
    _ ↔ (μ (Metric.ball x r)).toReal < r ^ t :=
        Real.log_lt_log_iff (ENNReal.toReal_pos h0 htop) hrt
    _ ↔ ENNReal.ofReal (μ (Metric.ball x r)).toReal < ENNReal.ofReal (r ^ t) :=
        (ENNReal.ofReal_lt_ofReal_iff hrt).symm
    _ ↔ μ (Metric.ball x r) < ENNReal.ofReal (r ^ t) := by rw [ENNReal.ofReal_toReal htop]

/-- Exact pointwise characterization of `lowerLocalDimRatio μ x r ≤ (t : EReal)` for `r ∈ (0, 1)`
by the lower ball-mass bound `ENNReal.ofReal (r ^ t) ≤ μ (Metric.ball x r)`. -/
theorem lowerLocalDimRatio_le_coe_iff {μ : Measure X} {x : X} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (t : ℝ) :
    lowerLocalDimRatio μ x r ≤ (t : EReal) ↔ ENNReal.ofReal (r ^ t) ≤ μ (Metric.ball x r) := by
  rw [← not_lt, coe_lt_lowerLocalDimRatio_iff hr0 hr1 t, not_lt]

/-- `lowerLocalDimRatio` is antitone in the measure on `(0, 1)`. -/
theorem lowerLocalDimRatio_anti {μ ν : Measure X} (hμν : μ ≤ ν) (x : X) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    lowerLocalDimRatio ν x r ≤ lowerLocalDimRatio μ x r :=
  ereal_le_of_forall_coe_le fun t ht ↦
    (coe_le_lowerLocalDimRatio_iff hr0 hr1 t).mpr <|
      (Measure.le_iff'.mp hμν _).trans ((coe_le_lowerLocalDimRatio_iff hr0 hr1 t).mp ht)

/-- The **lower local dimension** of a measure `μ` at a point `x`, defined as the extended-real
`liminf` of `lowerLocalDimRatio μ x r` as `r → 0⁺`. -/
noncomputable def lowerLocalDim (μ : Measure X) (x : X) : EReal :=
  Filter.liminf (lowerLocalDimRatio μ x) (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `MeasureTheory.lowerLocalDim`. -/
lemma lowerLocalDim_def (μ : Measure X) (x : X) :
    lowerLocalDim μ x = Filter.liminf (lowerLocalDimRatio μ x) (𝓝[>] (0 : ℝ)) :=
  rfl

/-- `lowerLocalDim` is antitone in the measure: `μ ≤ ν` implies
`lowerLocalDim ν x ≤ lowerLocalDim μ x`. -/
theorem lowerLocalDim_anti {μ ν : Measure X} (hμν : μ ≤ ν) (x : X) :
    lowerLocalDim ν x ≤ lowerLocalDim μ x := by
  refine Filter.liminf_le_liminf ?_
  filter_upwards [eventually_Ioo_zero_one] with r ⟨hr0, hr1⟩
  exact lowerLocalDimRatio_anti hμν x hr0 hr1

/-- Restricting a measure can only increase its lower local dimension. -/
theorem lowerLocalDim_le_restrict (μ : Measure X) (s : Set X) (x : X) :
    lowerLocalDim μ x ≤ lowerLocalDim (μ.restrict s) x :=
  lowerLocalDim_anti Measure.restrict_le_self x

/-- The zero measure has lower local dimension `⊤` at every point. -/
@[simp]
theorem lowerLocalDim_zero (x : X) : lowerLocalDim (0 : Measure X) x = ⊤ := by
  have hev : (fun r ↦ lowerLocalDimRatio (0 : Measure X) x r) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ ⊤ := by
    filter_upwards [eventually_Ioo_zero_one] with r ⟨hr0, hr1⟩
    simp [hr0, hr1]
  rw [lowerLocalDim_def, Filter.liminf_congr hev, Filter.liminf_const]

/-- Exact characterization of `(s : EReal) ≤ lowerLocalDim μ x` by eventual power-law upper bounds
on open metric balls `Metric.ball x r`. -/
theorem le_lowerLocalDim_iff {μ : Measure X} {x : X} {s : ℝ} :
    (s : EReal) ≤ lowerLocalDim μ x ↔
      ∀ t : ℝ, t < s → ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t) := by
  constructor
  · intro hs t hts
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), (t : EReal) < lowerLocalDimRatio μ x r :=
      Filter.eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hts).trans_le hs)
    filter_upwards [hev, eventually_Ioo_zero_one] with r hr ⟨hr0, hr1⟩
    exact (coe_le_lowerLocalDimRatio_iff hr0 hr1 t).mp hr.le
  · intro h
    refine ereal_coe_le_of_forall_lt fun t hts ↦ Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [h t hts, eventually_Ioo_zero_one] with r hr ⟨hr0, hr1⟩
    exact (coe_le_lowerLocalDimRatio_iff hr0 hr1 t).mpr hr

/-- Exact characterization of `(s : EReal) ≤ lowerLocalDim μ x` by eventual power-law upper bounds
on closed metric balls `Metric.closedBall x r`. -/
theorem le_lowerLocalDim_iff_closedBall {μ : Measure X} {x : X} {s : ℝ} :
    (s : EReal) ≤ lowerLocalDim μ x ↔
      ∀ t : ℝ, t < s →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ t) := by
  rw [le_lowerLocalDim_iff]
  constructor
  · intro h t hts
    have hscale : Tendsto (fun r : ℝ ↦ 2 * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using ((continuous_const_mul (2 : ℝ)).continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos two_pos hr
    have hball2 : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        μ (Metric.ball x (2 * r)) ≤ ENNReal.ofReal ((2 * r) ^ ((t + s) / 2)) :=
      hscale.eventually (h ((t + s) / 2) (by linarith))
    have hpow : ∀ᶠ r in 𝓝[>] (0 : ℝ), (2 : ℝ) ^ ((t + s) / 2) * r ^ ((t + s) / 2) ≤ r ^ t :=
      eventually_mul_rpow_le_rpow (Real.rpow_pos_of_pos two_pos _) (by linarith)
    filter_upwards [hball2, hpow, self_mem_nhdsWithin] with r hr2 hrpow hrpos
    have hr0 : 0 < r := hrpos
    calc μ (Metric.closedBall x r)
        ≤ μ (Metric.ball x (2 * r)) :=
          measure_mono (Metric.closedBall_subset_ball (by linarith))
      _ ≤ ENNReal.ofReal ((2 * r) ^ ((t + s) / 2)) := hr2
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((t + s) / 2) * r ^ ((t + s) / 2)) := by
          rw [Real.mul_rpow (by norm_num) hr0.le]
      _ ≤ ENNReal.ofReal (r ^ t) := ENNReal.ofReal_le_ofReal hrpow
  · intro h t hts
    filter_upwards [h t hts] with r hr
    exact (measure_mono Metric.ball_subset_closedBall).trans hr

/-- Scaling a measure by a positive finite constant leaves `lowerLocalDim` unchanged. -/
theorem lowerLocalDim_smul {μ : Measure X} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (x : X) :
    lowerLocalDim (c • μ) x = lowerLocalDim μ x := by
  have hle : ∀ {ν : Measure X} {a : ℝ≥0∞}, a ≠ 0 → a ≠ ⊤ →
      lowerLocalDim ν x ≤ lowerLocalDim (a • ν) x := fun {ν a} ha0 hatop ↦
    ereal_le_of_forall_coe_le fun s hs ↦ by
      have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha0 hatop
      rw [le_lowerLocalDim_iff] at hs ⊢
      intro t hts
      filter_upwards [hs ((t + s) / 2) (by linarith),
        eventually_mul_rpow_le_rpow ha_pos (show t < (t + s) / 2 by linarith)] with r hr hrpow
      calc (a • ν) (Metric.ball x r) = a * ν (Metric.ball x r) := by simp
        _ ≤ ENNReal.ofReal a.toReal * ENNReal.ofReal (r ^ ((t + s) / 2)) := by
            rw [ENNReal.ofReal_toReal hatop]
            exact mul_le_mul_right hr a
        _ = ENNReal.ofReal (a.toReal * r ^ ((t + s) / 2)) := (ENNReal.ofReal_mul ha_pos.le).symm
        _ ≤ ENNReal.ofReal (r ^ t) := ENNReal.ofReal_le_ofReal hrpow
  refine le_antisymm ?_ (hle hc0 hctop)
  have hinv : c⁻¹ • (c • μ) = μ := by
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
  have h := hle (ν := c • μ) (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.inv_ne_top.mpr hc0)
  rwa [hinv] at h

/-- An eventual open-ball bound `μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)` with `C > 0`
implies `(s : EReal) ≤ lowerLocalDim μ x`. -/
theorem le_lowerLocalDim_of_eventually_measure_ball_le_mul {μ : Measure X} {x : X} {C s : ℝ}
    (hC : 0 < C)
    (hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    (s : EReal) ≤ lowerLocalDim μ x := by
  rw [le_lowerLocalDim_iff]
  intro t hts
  filter_upwards [hball, eventually_mul_rpow_le_rpow hC hts] with r hr hrpow
  exact hr.trans (ENNReal.ofReal_le_ofReal hrpow)

/-- An eventual closed-ball bound `μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)` with
`C > 0` implies `(s : EReal) ≤ lowerLocalDim μ x`. -/
theorem le_lowerLocalDim_of_eventually_measure_closedBall_le_mul {μ : Measure X} {x : X} {C s : ℝ}
    (hC : 0 < C)
    (hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    (s : EReal) ≤ lowerLocalDim μ x :=
  le_lowerLocalDim_of_eventually_measure_ball_le_mul hC <|
    hball.mono fun _ hr ↦ (measure_mono Metric.ball_subset_closedBall).trans hr

/-- An eventual lower bound `ENNReal.ofReal (C * r ^ s) ≤ μ (Metric.ball x r)` with `C > 0` implies
`lowerLocalDim μ x ≤ (s : EReal)`. -/
theorem lowerLocalDim_le_of_eventually_measure_ball_ge_mul {μ : Measure X} {x : X} {C s : ℝ}
    (hC : 0 < C)
    (hball : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (C * r ^ s) ≤ μ (Metric.ball x r)) :
    lowerLocalDim μ x ≤ (s : EReal) := by
  by_contra hlt
  push Not at hlt
  have hex : ∃ t : ℝ, s < t ∧ (t : EReal) < lowerLocalDim μ x := by
    cases hl : lowerLocalDim μ x using EReal.rec with
    | bot => rw [hl] at hlt; exact False.elim (not_lt_bot hlt)
    | top => exact ⟨s + 1, by linarith, EReal.coe_lt_top _⟩
    | coe v =>
      rw [hl] at hlt
      have hsv : s < v := EReal.coe_lt_coe_iff.mp hlt
      exact ⟨(s + v) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  obtain ⟨t, hst, ht⟩ := hex
  have hup : ∀ᶠ r in 𝓝[>] (0 : ℝ), (t : EReal) < lowerLocalDimRatio μ x r :=
    Filter.eventually_lt_of_lt_liminf ht
  have hdom : ∀ᶠ r in 𝓝[>] (0 : ℝ), C⁻¹ * r ^ t ≤ r ^ s :=
    eventually_mul_rpow_le_rpow (inv_pos.mpr hC) hst
  have hcomb : ∀ᶠ r in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [hball, hup, hdom, eventually_Ioo_zero_one] with r hlo hhi hd ⟨hr0, hr1⟩
    have hlt_m : μ (Metric.ball x r) < ENNReal.ofReal (r ^ t) :=
      (coe_lt_lowerLocalDimRatio_iff hr0 hr1 t).mp hhi
    have hlt_r : C * r ^ s < r ^ t :=
      (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hr0 t)).mp (hlo.trans_lt hlt_m)
    have hle_r : r ^ t ≤ C * r ^ s := by
      calc r ^ t = C * (C⁻¹ * r ^ t) := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]
        _ ≤ C * r ^ s := mul_le_mul_of_nonneg_left hd hC.le
    linarith
  exact hcomb.exists.elim fun _ h ↦ h

/-- If `μ` assigns finite mass to some positive-radius ball centered at `x`, then
`0 ≤ lowerLocalDim μ x`. -/
theorem lowerLocalDim_nonneg_of_exists_ball_ne_top {μ : Measure X} {x : X}
    (hfin : ∃ r₀ > 0, μ (Metric.ball x r₀) ≠ ⊤) :
    (0 : EReal) ≤ lowerLocalDim μ x := by
  obtain ⟨r₀, hr₀, htop⟩ := hfin
  refine le_lowerLocalDim_of_eventually_measure_ball_le_mul
    (C := (μ (Metric.ball x r₀)).toReal + 1) (s := 0) (by positivity) ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨_, hrr₀⟩
  calc μ (Metric.ball x r)
      ≤ μ (Metric.ball x r₀) := measure_mono (Metric.ball_subset_ball hrr₀.le)
    _ = ENNReal.ofReal (μ (Metric.ball x r₀)).toReal := (ENNReal.ofReal_toReal htop).symm
    _ ≤ ENNReal.ofReal (((μ (Metric.ball x r₀)).toReal + 1) * r ^ (0 : ℝ)) := by
        rw [Real.rpow_zero, mul_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- When `0 < μ (Metric.ball x r) < ⊤` eventually as `r → 0⁺`, `lowerLocalDim μ x` equals the
extended-real `liminf` of `log (μ (B(x, r))) / log r`. -/
theorem lowerLocalDim_eq_liminf_coe_log_div_log {μ : Measure X} {x : X}
    (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) ≠ ⊤) :
    lowerLocalDim μ x =
      Filter.liminf
        (fun r ↦ ((Real.log (μ (Metric.ball x r)).toReal / Real.log r : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) := by
  rw [lowerLocalDim_def]
  refine Filter.liminf_congr ?_
  filter_upwards [hpos, eventually_Ioo_zero_one] with r ⟨h0, htop⟩ ⟨hr0, hr1⟩
  exact lowerLocalDimRatio_eq_coe hr0 hr1 h0 htop

/-- When `0 < μ (Metric.ball x r) < ⊤` eventually as `r → 0⁺`, the real-valued `liminf` of
`log (μ (B(x, r))) / log r` is bounded below automatically (by local finiteness and monotonicity
of `μ` on balls) and satisfies `((liminf : ℝ) : EReal) ≤ lowerLocalDim μ x`. -/
theorem coe_liminf_log_div_log_le_lowerLocalDim {μ : Measure X} {x : X}
    (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) ≠ ⊤) :
    ((Filter.liminf (fun r ↦ Real.log (μ (Metric.ball x r)).toReal / Real.log r)
      (𝓝[>] (0 : ℝ)) : ℝ) : EReal) ≤ lowerLocalDim μ x := by
  have hex : ∃ r₀ > 0, μ (Metric.ball x r₀) ≠ ⊤ := by
    obtain ⟨r₀, htop, hr₀⟩ := (hpos.and self_mem_nhdsWithin).exists
    exact ⟨r₀, hr₀, htop.2⟩
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun r ↦ Real.log (μ (Metric.ball x r)).toReal / Real.log r) := by
    refine ⟨-1, ?_⟩
    rw [Filter.eventually_map]
    have hm1 := (le_lowerLocalDim_iff.mp (lowerLocalDim_nonneg_of_exists_ball_ne_top hex))
      (-1) (by norm_num)
    filter_upwards [hm1, hpos, eventually_Ioo_zero_one] with r hr ⟨h0, htop⟩ ⟨hr0, hr1⟩
    have hcoe := (coe_le_lowerLocalDimRatio_iff hr0 hr1 (-1)).mpr hr
    rwa [lowerLocalDimRatio_eq_coe hr0 hr1 h0 htop, EReal.coe_le_coe_iff] at hcoe
  rw [le_lowerLocalDim_iff]
  intro t hts
  filter_upwards [Filter.eventually_lt_of_lt_liminf hts hbdd, hpos, eventually_Ioo_zero_one] with
    r hr ⟨h0, htop⟩ ⟨hr0, hr1⟩
  have hcoe : (t : EReal) ≤ lowerLocalDimRatio μ x r := by
    rw [lowerLocalDimRatio_eq_coe hr0 hr1 h0 htop, EReal.coe_le_coe_iff]
    exact hr.le
  exact (coe_le_lowerLocalDimRatio_iff hr0 hr1 t).mp hcoe

end LowerLocalDim

section FrostmanExtraction

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Pointwise-to-uniform Frostman extraction**: if `0 ≤ t`, `μ E ≠ 0`, and every `x ∈ E`
eventually satisfies `μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)` as `r → 0⁺`, then there exists
a subset `F ⊆ E` (not necessarily measurable) with `μ F ≠ 0` and a cutoff radius `r₀ > 0` such that
the restricted measure `μ.restrict F` is a `(t, 3 ^ t, r₀)`-Frostman measure. -/
theorem exists_restrict_isFrostmanMeasure_of_eventually_measure_ball_le
    {μ : Measure X} {E : Set X} {t : ℝ} (ht : 0 ≤ t) (hμE : μ E ≠ 0)
    (hball : ∀ x ∈ E, ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)) :
    ∃ (F : Set X) (r₀ : ℝ≥0∞), F ⊆ E ∧ μ F ≠ 0 ∧
      IsFrostmanMeasure (μ.restrict F) t ((3 : ℝ≥0∞) ^ t) r₀ := by
  let Ek : ℕ → Set X := fun k ↦
    {x ∈ E | ∀ r : ℝ, 0 < r → r ≤ 1 / ((k : ℝ) + 1) →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)}
  have hcover : E ⊆ ⋃ k : ℕ, Ek k := by
    intro x hx
    obtain ⟨δ, hδ, hδ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hball x hx)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.mpr ⟨k, hx, fun r hr0 hrr ↦ hδ_sub ⟨hr0, hrr.trans_lt hk⟩⟩
  have hex : ∃ k : ℕ, μ (Ek k) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hμE (measure_mono_null hcover (measure_iUnion_null hall))
  obtain ⟨k, hk_ne⟩ := hex
  let r₀ : ℝ≥0∞ := ENNReal.ofReal (1 / (3 * ((k : ℝ) + 1)))
  refine ⟨Ek k, r₀, fun _ hx ↦ hx.1, hk_ne, ENNReal.ofReal_pos.mpr (by positivity),
    ENNReal.rpow_ne_top_of_nonneg ht ENNReal.ofNat_ne_top, fun z r hrr₀ ↦ ?_⟩
  rw [Measure.restrict_apply Metric.isClosed_closedEBall.measurableSet]
  rcases (Metric.closedEBall z r ∩ Ek k).eq_empty_or_nonempty with hemp | ⟨x, hxz, hxEk⟩
  · rw [hemp, measure_empty]
    exact zero_le
  rcases eq_or_ne r 0 with rfl | hr_ne0
  · have hsub : ∀ δ : ℝ, 0 < δ → Metric.closedEBall z 0 ⊆ Metric.ball x δ := by
      intro δ hδ y hy
      have hyz : edist y z = 0 := le_bot_iff.mp hy
      have hxz0 : edist x z = 0 := le_bot_iff.mp hxz
      have hyx : edist y x = 0 := le_bot_iff.mp <|
        (edist_triangle y z x).trans <| by rw [edist_comm z x, hyz, hxz0, add_zero]; rfl
      rw [Metric.mem_ball, dist_edist, hyx, ENNReal.toReal_zero]
      exact hδ
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      calc μ (Metric.closedEBall z 0 ∩ Ek k)
          ≤ μ (Metric.ball x (1 / ((k : ℝ) + 1))) :=
            measure_mono (inter_subset_left.trans (hsub _ hkpos))
        _ ≤ ENNReal.ofReal ((1 / ((k : ℝ) + 1)) ^ (0 : ℝ)) := hxEk.2 _ hkpos le_rfl
        _ = (3 : ℝ≥0∞) ^ (0 : ℝ) * (0 : ℝ≥0∞) ^ (0 : ℝ) := by simp
    · simp only [ENNReal.zero_rpow_of_pos ht_pos, mul_zero, nonpos_iff_eq_zero]
      by_contra hne0
      have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun δ : ℝ ↦ δ ^ t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [Real.zero_rpow ht_pos.ne'] using
            ((Real.continuous_rpow_const ht).continuousAt (x := 0)).tendsto.mono_left
              nhdsWithin_le_nhds
        simpa [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h1
      have hev := (htend.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hne0))).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity))
      obtain ⟨δ, hδ_lt, hδ0, hδk⟩ := hev.exists
      exact hδ_lt.not_ge <|
        (measure_mono (inter_subset_left.trans (hsub δ hδ0))).trans (hxEk.2 δ hδ0 hδk.le)
  · have hr_top : r ≠ ⊤ := (hrr₀.trans_lt ENNReal.ofReal_lt_top).ne
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr_ne0 hr_top
    have hr_le : r.toReal ≤ 1 / (3 * ((k : ℝ) + 1)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrr₀
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hρ_le : 3 * r.toReal ≤ 1 / ((k : ℝ) + 1) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      calc 3 * r.toReal ≤ 3 * (1 / (3 * ((k : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hr_le (by norm_num)
        _ = 1 / ((k : ℝ) + 1) := by field_simp
    have hsub : Metric.closedEBall z r ⊆ Metric.ball x (3 * r.toReal) := by
      intro y hy
      have htri : edist y x ≤ r + r :=
        (edist_triangle y z x).trans (by rw [edist_comm z x]; exact add_le_add hy hxz)
      have hdist : dist y x ≤ r.toReal + r.toReal := by
        rw [dist_edist]
        simpa [ENNReal.toReal_add hr_top hr_top] using
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hr_top, hr_top⟩) htri
      rw [Metric.mem_ball]
      linarith
    calc μ (Metric.closedEBall z r ∩ Ek k)
        ≤ μ (Metric.ball x (3 * r.toReal)) := measure_mono (inter_subset_left.trans hsub)
      _ ≤ ENNReal.ofReal ((3 * r.toReal) ^ t) :=
          hxEk.2 _ (mul_pos (by norm_num) hr_pos) hρ_le
      _ = ENNReal.ofReal ((3 : ℝ) ^ t) * ENNReal.ofReal (r.toReal ^ t) := by
          rw [Real.mul_rpow (by norm_num) hr_pos.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) t)]
      _ = (3 : ℝ≥0∞) ^ t * r ^ t := by
          rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_toReal hr_top]

end FrostmanExtraction

section PointwiseMassDistribution

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If `0 ≤ t`, `μ E ≠ 0`, and every `x ∈ E` eventually satisfies
`μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)` as `r → 0⁺`, then `μH[t] E ≠ 0`. -/
theorem hausdorffMeasure_ne_zero_of_eventually_measure_ball_le
    {μ : Measure X} {E : Set X} {t : ℝ} (ht : 0 ≤ t) (hμE : μ E ≠ 0)
    (hball : ∀ x ∈ E, ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)) :
    μH[t] E ≠ 0 := by
  obtain ⟨F, _, hFE, hμF, hFrost⟩ :=
    exists_restrict_isFrostmanMeasure_of_eventually_measure_ball_le ht hμE hball
  have hHF : μH[t] F ≠ 0 :=
    hFrost.hausdorffMeasure_ne_zero (by rwa [Measure.restrict_apply_self])
  exact fun hHE ↦ hHF (measure_mono_null hFE hHE)

/-- **Pointwise Mass Distribution Principle (power-law form)**: if `μ E ≠ 0` and every `x ∈ E`
eventually satisfies `μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)` as `r → 0⁺`, then
`ENNReal.ofReal t ≤ dimH E` (for any `t : ℝ`, without assuming measurability of `E`). -/
theorem ofReal_le_dimH_of_eventually_measure_ball_le
    {μ : Measure X} {E : Set X} {t : ℝ} (hμE : μ E ≠ 0)
    (hball : ∀ x ∈ E, ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t)) :
    ENNReal.ofReal t ≤ dimH E := by
  by_cases ht : 0 ≤ t
  · obtain ⟨F, _, hFE, hμF, hFrost⟩ :=
      exists_restrict_isFrostmanMeasure_of_eventually_measure_ball_le ht hμE hball
    exact (hFrost.ofReal_le_dimH (by rwa [Measure.restrict_apply_self])).trans (dimH_mono hFE)
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ht)]

/-- **Pointwise Mass Distribution Principle (closed-ball power-law form)**: if `μ E ≠ 0` and every
`x ∈ E` eventually satisfies `μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ t)` as `r → 0⁺`,
then `ENNReal.ofReal t ≤ dimH E`. -/
theorem ofReal_le_dimH_of_eventually_measure_closedBall_le
    {μ : Measure X} {E : Set X} {t : ℝ} (hμE : μ E ≠ 0)
    (hball : ∀ x ∈ E, ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r ^ t)) :
    ENNReal.ofReal t ≤ dimH E :=
  ofReal_le_dimH_of_eventually_measure_ball_le hμE fun x hx ↦
    (hball x hx).mono fun _ hr ↦ (measure_mono Metric.ball_subset_closedBall).trans hr

/-- **Pointwise Mass Distribution Principle (Rogers–Taylor–Tricot / lower local dimension form)**:
if `μ E ≠ 0` and `(s : EReal) ≤ lowerLocalDim μ x` for every `x ∈ E`, then
`ENNReal.ofReal s ≤ dimH E` (without assuming measurability of `E`). -/
theorem ofReal_le_dimH_of_le_lowerLocalDim
    {μ : Measure X} {E : Set X} {s : ℝ} (hμE : μ E ≠ 0)
    (hdim : ∀ x ∈ E, (s : EReal) ≤ lowerLocalDim μ x) :
    ENNReal.ofReal s ≤ dimH E := by
  by_cases hs : 0 < s
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    by_cases hεs : (ε : ℝ) < s
    · have hdim_t : ENNReal.ofReal (s - (ε : ℝ)) ≤ dimH E :=
        ofReal_le_dimH_of_eventually_measure_ball_le hμE fun x hx ↦
          (le_lowerLocalDim_iff.mp (hdim x hx)) (s - (ε : ℝ))
            (sub_lt_self s (NNReal.coe_pos.mpr hε))
      calc ENNReal.ofReal s
          = ENNReal.ofReal ((s - (ε : ℝ)) + (ε : ℝ)) := by congr 1; ring
        _ = ENNReal.ofReal (s - (ε : ℝ)) + (ε : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (sub_nonneg.mpr hεs.le) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ ≤ dimH E + (ε : ℝ≥0∞) := by gcongr
    · calc ENNReal.ofReal s ≤ (ε : ℝ≥0∞) := by
            simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (not_lt.mp hεs)
        _ ≤ dimH E + (ε : ℝ≥0∞) := le_add_self
  · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hs)]

/-- **Pointwise Mass Distribution Principle (eventual pointwise constant form)**: if `μ E ≠ 0` and
each `x ∈ E` admits a constant `C > 0` such that eventually
`μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)` as `r → 0⁺`, then
`ENNReal.ofReal s ≤ dimH E`. -/
theorem ofReal_le_dimH_of_eventually_measure_ball_le_mul
    {μ : Measure X} {E : Set X} {s : ℝ} (hμE : μ E ≠ 0)
    (hball : ∀ x ∈ E, ∃ C > 0,
      ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_le_lowerLocalDim hμE fun x hx ↦ by
    obtain ⟨C, hC, h⟩ := hball x hx
    exact le_lowerLocalDim_of_eventually_measure_ball_le_mul hC h

/-- Closed-ball version of `MeasureTheory.ofReal_le_dimH_of_eventually_measure_ball_le_mul`. -/
theorem ofReal_le_dimH_of_eventually_measure_closedBall_le_mul
    {μ : Measure X} {E : Set X} {s : ℝ} (hμE : μ E ≠ 0)
    (hball : ∀ x ∈ E, ∃ C > 0,
      ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_le_lowerLocalDim hμE fun x hx ↦ by
    obtain ⟨C, hC, h⟩ := hball x hx
    exact le_lowerLocalDim_of_eventually_measure_closedBall_le_mul hC h

/-- **Pointwise Mass Distribution Principle (`EReal`-valued `liminf` ratio form)**: under explicit
positivity and finiteness guards preventing `Real.log 0 = 0` and `ENNReal.toReal ⊤ = 0`, an
extended-real `liminf` bound on `log (μ (B(x, r))) / log r` implies `ENNReal.ofReal s ≤ dimH E`. -/
theorem ofReal_le_dimH_of_liminf_coe_log_div_log
    {μ : Measure X} {E : Set X} {s : ℝ} (hμE : μ E ≠ 0)
    (hpos : ∀ x ∈ E, ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) ≠ ⊤)
    (hlim : ∀ x ∈ E, (s : EReal) ≤
      Filter.liminf
        (fun r ↦ ((Real.log (μ (Metric.ball x r)).toReal / Real.log r : ℝ) : EReal))
        (𝓝[>] (0 : ℝ))) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_le_lowerLocalDim hμE fun x hx ↦ by
    rw [lowerLocalDim_eq_liminf_coe_log_div_log (hpos x hx)]
    exact hlim x hx

/-- **Pointwise Mass Distribution Principle (`ℝ`-valued `liminf` ratio form)**: under explicit
positivity and finiteness guards preventing `Real.log 0 = 0` and `ENNReal.toReal ⊤ = 0`, a real
`liminf` bound `s ≤ liminf_{r → 0⁺} (log (μ (B(x, r))) / log r)` for all `x ∈ E` with `μ E ≠ 0`
implies `ENNReal.ofReal s ≤ dimH E`. -/
theorem ofReal_le_dimH_of_liminf_log_div_log
    {μ : Measure X} {E : Set X} {s : ℝ} (hμE : μ E ≠ 0)
    (hpos : ∀ x ∈ E, ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) ≠ ⊤)
    (hlim : ∀ x ∈ E, s ≤
      Filter.liminf (fun r ↦ Real.log (μ (Metric.ball x r)).toReal / Real.log r)
        (𝓝[>] (0 : ℝ))) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_le_lowerLocalDim hμE fun x hx ↦
    (EReal.coe_le_coe_iff.mpr (hlim x hx)).trans
      (coe_liminf_log_div_log_le_lowerLocalDim (hpos x hx))

end PointwiseMassDistribution

section Specializations

/-- Specialization of the pointwise mass distribution principle to `EuclideanSpace ℝ (Fin n)`. -/
theorem ofReal_le_dimH_euclideanSpace_of_le_lowerLocalDim {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {E : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (hμE : μ E ≠ 0) (hdim : ∀ x ∈ E, (s : EReal) ≤ lowerLocalDim μ x) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_le_lowerLocalDim hμE hdim

/-- Specialization of the real-`liminf` pointwise mass distribution principle to
`EuclideanSpace ℝ (Fin n)`. -/
theorem ofReal_le_dimH_euclideanSpace_of_liminf_log_div_log {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} {E : Set (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (hμE : μ E ≠ 0)
    (hpos : ∀ x ∈ E, ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) ≠ ⊤)
    (hlim : ∀ x ∈ E, s ≤
      Filter.liminf (fun r ↦ Real.log (μ (Metric.ball x r)).toReal / Real.log r)
        (𝓝[>] (0 : ℝ))) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_liminf_log_div_log hμE hpos hlim

/-- Specialization of the pointwise mass distribution principle to `ℝ`. -/
theorem ofReal_le_dimH_real_of_le_lowerLocalDim {μ : Measure ℝ} {E : Set ℝ} {s : ℝ}
    (hμE : μ E ≠ 0) (hdim : ∀ x ∈ E, (s : EReal) ≤ lowerLocalDim μ x) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_le_lowerLocalDim hμE hdim

/-- Specialization of the real-`liminf` pointwise mass distribution principle to `ℝ`. -/
theorem ofReal_le_dimH_real_of_liminf_log_div_log {μ : Measure ℝ} {E : Set ℝ} {s : ℝ}
    (hμE : μ E ≠ 0)
    (hpos : ∀ x ∈ E, ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) ≠ ⊤)
    (hlim : ∀ x ∈ E, s ≤
      Filter.liminf (fun r ↦ Real.log (μ (Metric.ball x r)).toReal / Real.log r)
        (𝓝[>] (0 : ℝ))) :
    ENNReal.ofReal s ≤ dimH E :=
  ofReal_le_dimH_of_liminf_log_div_log hμE hpos hlim

end Specializations

section Witnesses

/-- A Dirac point mass `Measure.dirac x` has lower local dimension `0` at its atom `x`. -/
theorem lowerLocalDim_dirac_self {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (x : X) :
    lowerLocalDim (Measure.dirac x) x = 0 := by
  have hev : (fun r ↦ lowerLocalDimRatio (Measure.dirac x) x r) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [eventually_Ioo_zero_one] with r ⟨hr0, hr1⟩
    have hdir : Measure.dirac x (Metric.ball x r) = 1 :=
      Measure.dirac_apply_of_mem (Metric.mem_ball_self hr0)
    rw [lowerLocalDimRatio_eq_coe hr0 hr1 (by simp [hdir]) (by simp [hdir]), hdir]
    simp
  rw [lowerLocalDim_def, Filter.liminf_congr hev, Filter.liminf_const]

/-- Away from its atom (`x ≠ y`), `Measure.dirac y` on a Borel metric space has lower local
dimension `⊤` at `x`. -/
theorem lowerLocalDim_dirac_ne {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {x y : X} (hxy : x ≠ y) :
    lowerLocalDim (Measure.dirac y) x = ⊤ := by
  have hmem := Ioo_mem_nhdsGT (lt_min zero_lt_one (dist_pos.mpr hxy))
  have hev : (fun r ↦ lowerLocalDimRatio (Measure.dirac y) x r) =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ ⊤ := by
    filter_upwards [hmem] with r ⟨hr0, hrm⟩
    have hry : y ∉ Metric.ball x r := by
      rw [Metric.mem_ball, dist_comm]
      exact not_lt.mpr (hrm.trans_le (min_le_right _ _)).le
    have hdir : Measure.dirac y (Metric.ball x r) = 0 := by
      rw [Measure.dirac_apply' y Metric.isOpen_ball.measurableSet, indicator_of_notMem hry]
    exact lowerLocalDimRatio_eq_top_of_measure_eq_zero hr0 (hrm.trans_le (min_le_left _ _)) hdir
  rw [lowerLocalDim_def, Filter.liminf_congr hev, Filter.liminf_const]

/-- Lebesgue measure restricted to `[0, 1] ⊆ ℝ` has lower local dimension `1` at every interior
point `x ∈ (0, 1)`. -/
theorem lowerLocalDim_volume_restrict_Icc {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    lowerLocalDim (volume.restrict (Icc (0 : ℝ) 1)) x = 1 := by
  have hδ : 0 < min x (1 - x) := lt_min hx.1 (sub_pos.mpr hx.2)
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (volume.restrict (Icc (0 : ℝ) 1)) (Metric.ball x r) = ENNReal.ofReal (2 * r ^ (1 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨_, hrδ⟩
    have hsub : Metric.ball x r ⊆ Icc (0 : ℝ) 1 := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hrx : r < x := hrδ.trans_le (min_le_left _ _)
      have hr1x : r < 1 - x := hrδ.trans_le (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, inter_eq_left.mpr hsub,
      Real.volume_ball, Real.rpow_one]
  exact le_antisymm
    (lowerLocalDim_le_of_eventually_measure_ball_ge_mul (C := 2) (s := 1) two_pos
      (heq.mono fun _ h ↦ h.ge))
    (le_lowerLocalDim_of_eventually_measure_ball_le_mul (C := 2) (s := 1) two_pos
      (heq.mono fun _ h ↦ h.le))

/-- Nontrivial positive witness on `ℝ`: the pointwise mass distribution principle applied to
`volume.restrict (Icc 0 1)` on `(0, 1)` yields `1 ≤ dimH (Icc (0 : ℝ) 1)`. -/
theorem one_le_dimH_Icc_of_pointwiseFrostman : (1 : ℝ≥0∞) ≤ dimH (Icc (0 : ℝ) 1) := by
  have hμ : (volume.restrict (Icc (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Icc_self,
      Real.volume_Ioo]
    simp
  have h1 : ENNReal.ofReal 1 ≤ dimH (Ioo (0 : ℝ) 1) :=
    ofReal_le_dimH_real_of_le_lowerLocalDim hμ fun x hx ↦
      (lowerLocalDim_volume_restrict_Icc hx).ge
  simpa using h1.trans (dimH_mono Ioo_subset_Icc_self)

/-- Nontrivial negative witness on `ℝ`: the Dirac mass at `0` has `lowerLocalDim = 0` at `0`, so
the pointwise lower local dimension hypothesis fails for every `s > 0` (matching sharpness, since
`dimH ({0} : Set ℝ) = 0`). -/
theorem not_le_lowerLocalDim_dirac_zero {s : ℝ} (hs : 0 < s) :
    ¬ ((s : EReal) ≤ lowerLocalDim (Measure.dirac (0 : ℝ)) 0) := by
  rw [lowerLocalDim_dirac_self]
  exact not_le.mpr (EReal.coe_pos.mpr hs)

end Witnesses

end MeasureTheory
