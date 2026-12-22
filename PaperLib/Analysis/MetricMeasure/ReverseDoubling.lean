module

public import PaperLib.Analysis.MetricMeasure.AnnularDecay
public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Globally Reverse Doubling Measures and Dyadic Scale Integrals

This module formalizes globally reverse doubling measures on pseudometric spaces
(`MeasureTheory.IsReverseDoublingMeasureWith` and `MeasureTheory.IsReverseDoublingMeasure`),
iterated reverse doubling volume bounds across scales below the diameter, annular volume lower
bounds and atomlessness, open-ball iterated doubling lower bounds across centers, the dyadic
scale-invariant integral equivalence for doubling measures, and concrete positive and negative
witnesses on $\mathbb{R}$.

## Main declarations

* `MeasureTheory.IsReverseDoublingMeasureWith`,
  `MeasureTheory.isReverseDoublingMeasureWith_def`,
  `MeasureTheory.isReverseDoublingMeasureWith_iff`,
  `MeasureTheory.IsReverseDoublingMeasure`,
  `MeasureTheory.isReverseDoublingMeasure_iff`,
  `MeasureTheory.reverseDoublingMeasureConstant`,
  `MeasureTheory.isReverseDoublingMeasureWith_reverseDoublingMeasureConstant`: global open-ball
  reverse doubling predicate, typeclass, and chosen constant.
* `MeasureTheory.IsReverseDoublingMeasureWith.measure_ball_le_pow`,
  `MeasureTheory.IsReverseDoublingMeasureWith.exists_iterated_bound`,
  `MeasureTheory.IsReverseDoublingMeasureWith.measure_annulus_ge`,
  `MeasureTheory.IsReverseDoublingMeasureWith.measure_singleton_eq_zero`: dyadic iteration,
  quantitative reverse doubling across scales, annular lower bounds, and atomlessness.
* `MeasureTheory.IsDoublingMeasureWith.exists_iterated_ball_lower_bound`,
  `MeasureTheory.IsDoublingMeasureWith.integral_rpow_ball_div_le`,
  `MeasureTheory.IsDoublingMeasureWith.integral_rpow_ball_div_ge`: open-ball quantitative doubling
  across centers and scales, and dyadic scale-interval integral bounds.
* `MeasureTheory.isReverseDoublingMeasureWith_half_volume_real`,
  `MeasureTheory.instIsReverseDoublingMeasureVolumeReal`,
  `MeasureTheory.not_isReverseDoublingMeasure_dirac_real`,
  `MeasureTheory.exists_isReverseDoublingMeasure_real`,
  `MeasureTheory.exists_not_isReverseDoublingMeasure_real`: positive and negative witnesses on
  $\mathbb{R}$.

## References

* Angha Agarwal, *Sharp Capacity Estimates and Volume Growth for Fractional Sobolev Spaces*,
  arXiv:2610.24752 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Definitions and Basic API (`def:mm-reverse-doubling`) -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` on a pseudometric space `X` is *globally reverse doubling with constant `c`*
(`c : ℝ≥0`) if `0 < c < 1` and `μ (ball x r) ≤ c * μ (ball x (2 * r))` whenever `0 < r` and
`ENNReal.ofReal (2 * r) < ediam (Set.univ : Set X)`. -/
@[expose] def IsReverseDoublingMeasureWith (c : ℝ≥0) (μ : Measure X) : Prop :=
  0 < c ∧ c < 1 ∧ ∀ (x : X) {r : ℝ}, 0 < r → ENNReal.ofReal (2 * r) < ediam (univ : Set X) →
    μ (ball x r) ≤ (c : ℝ≥0∞) * μ (ball x (2 * r))

/-- Definitional unfolding of `MeasureTheory.IsReverseDoublingMeasureWith`. -/
theorem isReverseDoublingMeasureWith_def (c : ℝ≥0) (μ : Measure X) :
    IsReverseDoublingMeasureWith c μ = (0 < c ∧ c < 1 ∧
      ∀ (x : X) {r : ℝ}, 0 < r → ENNReal.ofReal (2 * r) < ediam (univ : Set X) →
        μ (ball x r) ≤ (c : ℝ≥0∞) * μ (ball x (2 * r))) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsReverseDoublingMeasureWith`. -/
@[grind =]
theorem isReverseDoublingMeasureWith_iff {c : ℝ≥0} {μ : Measure X} :
    IsReverseDoublingMeasureWith c μ ↔ 0 < c ∧ c < 1 ∧
      ∀ (x : X) {r : ℝ}, 0 < r → ENNReal.ofReal (2 * r) < ediam (univ : Set X) →
        μ (ball x r) ≤ (c : ℝ≥0∞) * μ (ball x (2 * r)) :=
  Iff.rfl

/-- Strict positivity of `c` in `IsReverseDoublingMeasureWith c μ`. -/
theorem IsReverseDoublingMeasureWith.pos {c : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingMeasureWith c μ) : 0 < c :=
  h.1

/-- Strict upper bound `c < 1` in `IsReverseDoublingMeasureWith c μ`. -/
theorem IsReverseDoublingMeasureWith.lt_one {c : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingMeasureWith c μ) : c < 1 :=
  h.2.1

/-- Open-ball reverse doubling inequality from `IsReverseDoublingMeasureWith`. -/
theorem IsReverseDoublingMeasureWith.measure_ball_le {c : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingMeasureWith c μ) (x : X) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal (2 * r) < ediam (univ : Set X)) :
    μ (ball x r) ≤ (c : ℝ≥0∞) * μ (ball x (2 * r)) :=
  h.2.2 x hr hdiam

/-- Typeclass asserting that `μ` is globally reverse doubling for some constant `c ∈ (0, 1)`. -/
class IsReverseDoublingMeasure (μ : Measure X) : Prop where
  /-- Existence of a global reverse doubling constant `c ∈ (0, 1)` for `μ`. -/
  exists_isReverseDoublingMeasureWith : ∃ c : ℝ≥0, IsReverseDoublingMeasureWith c μ

/-- Logical characterization of `MeasureTheory.IsReverseDoublingMeasure`. -/
@[grind =]
theorem isReverseDoublingMeasure_iff {μ : Measure X} :
    IsReverseDoublingMeasure μ ↔ ∃ c : ℝ≥0, IsReverseDoublingMeasureWith c μ :=
  ⟨fun h ↦ h.exists_isReverseDoublingMeasureWith, fun h ↦ ⟨h⟩⟩

/-- Forgetful constructor from `IsReverseDoublingMeasureWith` to `IsReverseDoublingMeasure`. -/
theorem IsReverseDoublingMeasureWith.isReverseDoublingMeasure {c : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingMeasureWith c μ) : IsReverseDoublingMeasure μ :=
  ⟨⟨c, h⟩⟩

/-- Chosen global reverse doubling constant of `[IsReverseDoublingMeasure μ]`. -/
noncomputable def reverseDoublingMeasureConstant (μ : Measure X) [IsReverseDoublingMeasure μ] :
    ℝ≥0 :=
  (IsReverseDoublingMeasure.exists_isReverseDoublingMeasureWith (μ := μ)).choose

/-- Specification of `reverseDoublingMeasureConstant`. -/
theorem isReverseDoublingMeasureWith_reverseDoublingMeasureConstant (μ : Measure X)
    [IsReverseDoublingMeasure μ] :
    IsReverseDoublingMeasureWith (reverseDoublingMeasureConstant μ) μ :=
  (IsReverseDoublingMeasure.exists_isReverseDoublingMeasureWith (μ := μ)).choose_spec

/-- Monotonicity of `IsReverseDoublingMeasureWith` in the constant `c₁ ≤ c₂ < 1`. -/
theorem IsReverseDoublingMeasureWith.mono {c₁ c₂ : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingMeasureWith c₁ μ) (hc : c₁ ≤ c₂) (hc1 : c₂ < 1) :
    IsReverseDoublingMeasureWith c₂ μ :=
  ⟨h.pos.trans_le hc, hc1, fun x {_} hr hdiam ↦
    (h.measure_ball_le x hr hdiam).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hc) _)⟩

/-- Scalar invariance of `IsReverseDoublingMeasureWith` under `a • μ` (`a : ℝ≥0∞`). -/
theorem IsReverseDoublingMeasureWith.smul {c : ℝ≥0} {μ : Measure X}
    (h : IsReverseDoublingMeasureWith c μ) (a : ℝ≥0∞) :
    IsReverseDoublingMeasureWith c (a • μ) := by
  refine ⟨h.pos, h.lt_one, fun x r hr hdiam ↦ ?_⟩
  simp only [smul_apply, smul_eq_mul]
  exact (mul_le_mul_right (h.measure_ball_le x hr hdiam) a).trans_eq (mul_left_comm _ _ _)

/-- Rescaling a reverse doubling measure preserves `IsReverseDoublingMeasure`. -/
theorem IsReverseDoublingMeasure.smul {μ : Measure X} [IsReverseDoublingMeasure μ] (a : ℝ≥0∞) :
    IsReverseDoublingMeasure (a • μ) :=
  ((isReverseDoublingMeasureWith_reverseDoublingMeasureConstant μ).smul a).isReverseDoublingMeasure

end Definitions

/-! ### 2. Iterated Reverse Doubling, Annuli, and Atomlessness (`thm:mm-iterated-reverse-doubling`)
-/

section IteratedReverseDoubling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {c : ℝ≥0} {μ : Measure X}

/-- Dyadic iteration of reverse doubling: for `k : ℕ`, `0 < r`, and
`ENNReal.ofReal (2 ^ k * r) < ediam univ`, we have
`μ (ball x r) ≤ c ^ k * μ (ball x (2 ^ k * r))`. -/
theorem IsReverseDoublingMeasureWith.measure_ball_le_pow (h : IsReverseDoublingMeasureWith c μ)
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal ((2 : ℝ) ^ k * r) < ediam (univ : Set X)) :
    μ (ball x r) ≤ (c : ℝ≥0∞) ^ k * μ (ball x ((2 : ℝ) ^ k * r)) := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    have hdiam2 : ENNReal.ofReal (2 * r) < ediam (univ : Set X) := by
      refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hdiam
      have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
        simpa using pow_le_pow_right₀ one_le_two (Nat.succ_pos k)
      exact mul_le_mul_of_nonneg_right h2k hr.le
    have hmul : (2 : ℝ) ^ k * (2 * r) = (2 : ℝ) ^ (k + 1) * r := by rw [pow_succ']; ring
    have hdiam_tail : ENNReal.ofReal ((2 : ℝ) ^ k * (2 * r)) < ediam (univ : Set X) := by
      rwa [hmul]
    calc μ (ball x r)
      _ ≤ (c : ℝ≥0∞) * μ (ball x (2 * r)) := h.measure_ball_le x hr hdiam2
      _ ≤ (c : ℝ≥0∞) * ((c : ℝ≥0∞) ^ k * μ (ball x ((2 : ℝ) ^ k * (2 * r)))) :=
        mul_le_mul_right (ih (mul_pos two_pos hr) hdiam_tail) _
      _ = (c : ℝ≥0∞) ^ (k + 1) * μ (ball x ((2 : ℝ) ^ (k + 1) * r)) := by
        rw [hmul, pow_succ' (c : ℝ≥0∞), mul_assoc]

/-- Quantitative iterated reverse doubling across arbitrary scales `0 < r < r₀` with
`ENNReal.ofReal r₀ < ediam univ`: there exist `σ > 0` and `cσ > 0` (depending only on `c`)
such that `μ (ball x r) ≤ ENNReal.ofReal (cσ * (r / r₀) ^ σ) * μ (ball x r₀)`. -/
theorem IsReverseDoublingMeasureWith.exists_iterated_bound
    (h : IsReverseDoublingMeasureWith c μ) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ cσ : ℝ, 0 < cσ ∧ ∀ (x : X) {r r₀ : ℝ}, 0 < r → r < r₀ →
      ENNReal.ofReal r₀ < ediam (univ : Set X) →
      μ (ball x r) ≤ ENNReal.ofReal (cσ * (r / r₀) ^ σ) * μ (ball x r₀) := by
  let σ : ℝ := Real.log ((c : ℝ)⁻¹) / Real.log 2
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast h.pos
  have hc_lt : (c : ℝ) < 1 := by exact_mod_cast h.lt_one
  have hc_inv_gt : (1 : ℝ) < (c : ℝ)⁻¹ := one_lt_inv₀ hc_pos |>.mpr hc_lt
  have hσ_pos : 0 < σ := div_pos (Real.log_pos hc_inv_gt) (Real.log_pos one_lt_two)
  refine ⟨σ, hσ_pos, (c : ℝ)⁻¹, inv_pos.mpr hc_pos, fun x {r r₀} hr hr₀ hdiam ↦ ?_⟩
  let q : ℝ := r₀ / r
  have hq_ge : 1 ≤ q := (one_le_div hr).mpr hr₀.le
  let n : ℕ := ⌊q⌋₊
  have hn_ne : n ≠ 0 := (Nat.floor_pos.mpr hq_ge).ne'
  let k : ℕ := Nat.log 2 n
  have h2k_le_q : (2 : ℝ) ^ k ≤ q :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hn_ne : (2 : ℝ) ^ k ≤ n).trans
      (Nat.floor_le (zero_le_one.trans hq_ge))
  have hq_lt_2k1 : q < (2 : ℝ) ^ (k + 1) :=
    (Nat.lt_floor_add_one q).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  have h2kr_le : (2 : ℝ) ^ k * r ≤ r₀ := (le_div_iff₀ hr).mp h2k_le_q
  have hdiam_k : ENNReal.ofReal ((2 : ℝ) ^ k * r) < ediam (univ : Set X) :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal h2kr_le) hdiam
  have htwo_neg_σ : (2 : ℝ) ^ (-σ) = (c : ℝ) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_def_of_pos zero_lt_two,
      mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (inv_pos.mpr hc_pos),
      inv_inv]
  have hpow_le : (c : ℝ) ^ k ≤ (c : ℝ)⁻¹ * (r / r₀) ^ σ := by
    have hr₀_pos : 0 < r₀ := hr.trans hr₀
    have hinv_lt : ((2 : ℝ) ^ (k + 1))⁻¹ < r / r₀ := by
      rw [← one_div, div_lt_div_iff₀ (by positivity) hr₀_pos, one_mul, mul_comm, ← div_lt_iff₀ hr]
      exact hq_lt_2k1
    have hstep : (((2 : ℝ) ^ (k + 1))⁻¹) ^ σ ≤ (r / r₀) ^ σ :=
      Real.rpow_le_rpow (by positivity) hinv_lt.le hσ_pos.le
    have hlhs : (((2 : ℝ) ^ (k + 1))⁻¹) ^ σ = (c : ℝ) ^ (k + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_neg zero_le_two,
        ← Real.rpow_mul zero_le_two, mul_comm (-(k + 1 : ℕ) : ℝ) σ,
        show σ * (-(k + 1 : ℕ) : ℝ) = (-σ) * (k + 1 : ℕ) by ring,
        Real.rpow_mul zero_le_two, Real.rpow_natCast, htwo_neg_σ]
    rw [hlhs] at hstep
    calc (c : ℝ) ^ k = (c : ℝ)⁻¹ * (c : ℝ) ^ (k + 1) := by
          rw [pow_succ']; field_simp [hc_pos.ne']
      _ ≤ (c : ℝ)⁻¹ * (r / r₀) ^ σ := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hc_pos.le)
  have hcoe : ((c : ℝ≥0∞) ^ k) ≤ ENNReal.ofReal ((c : ℝ)⁻¹ * (r / r₀) ^ σ) := by
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
    exact ENNReal.ofReal_le_ofReal hpow_le
  calc μ (ball x r)
    _ ≤ (c : ℝ≥0∞) ^ k * μ (ball x ((2 : ℝ) ^ k * r)) := h.measure_ball_le_pow k x hr hdiam_k
    _ ≤ (c : ℝ≥0∞) ^ k * μ (ball x r₀) :=
      mul_le_mul_right (measure_mono (ball_subset_ball h2kr_le)) _
    _ ≤ ENNReal.ofReal ((c : ℝ)⁻¹ * (r / r₀) ^ σ) * μ (ball x r₀) := mul_le_mul_left hcoe _

/-- Annular measure lower bound from reverse doubling: when `0 < r`,
`ENNReal.ofReal (2 * r) < ediam univ`, and `[IsFiniteMeasureOnBounded μ]`, we have
`(1 - (c : ℝ≥0∞)) * μ (ball x (2 * r)) ≤ μ (ball x (2 * r) \ ball x r)`. -/
theorem IsReverseDoublingMeasureWith.measure_annulus_ge [OpensMeasurableSpace X]
    [IsFiniteMeasureOnBounded μ] (h : IsReverseDoublingMeasureWith c μ) (x : X) {r : ℝ}
    (hr : 0 < r) (hdiam : ENNReal.ofReal (2 * r) < ediam (univ : Set X)) :
    (1 - (c : ℝ≥0∞)) * μ (ball x (2 * r)) ≤ μ (ball x (2 * r) \ ball x r) := by
  have hsub : ball x r ⊆ ball x (2 * r) := ball_subset_ball (by linarith)
  have hfin : μ (ball x r) ≠ ∞ := measure_ball_ne_top_of_bounded
  have hdiff : μ (ball x (2 * r) \ ball x r) = μ (ball x (2 * r)) - μ (ball x r) :=
    measure_sdiff hsub measurableSet_ball.nullMeasurableSet hfin
  rw [hdiff]
  have hle : μ (ball x r) ≤ (c : ℝ≥0∞) * μ (ball x (2 * r)) := h.measure_ball_le x hr hdiam
  calc (1 - (c : ℝ≥0∞)) * μ (ball x (2 * r))
    _ = 1 * μ (ball x (2 * r)) - (c : ℝ≥0∞) * μ (ball x (2 * r)) :=
      ENNReal.sub_mul (fun _ _ ↦ measure_ball_ne_top_of_bounded)
    _ = μ (ball x (2 * r)) - (c : ℝ≥0∞) * μ (ball x (2 * r)) := by rw [one_mul]
    _ ≤ μ (ball x (2 * r)) - μ (ball x r) := tsub_le_tsub_left hle _

/-- Atomlessness: every boundedly finite reverse doubling measure on a pseudometric space with
`0 < ediam univ` assigns measure zero to every singleton `{x}`. -/
theorem IsReverseDoublingMeasureWith.measure_singleton_eq_zero [IsFiniteMeasureOnBounded μ]
    (h : IsReverseDoublingMeasureWith c μ) (hdiam : 0 < ediam (univ : Set X)) (x : X) :
    μ {x} = 0 := by
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < ediam (univ : Set X) := by
    rcases eq_or_ne (ediam (univ : Set X)) ⊤ with htop | hntop
    · exact ⟨1, one_pos, by simp [htop]⟩
    · have hreal_pos : 0 < (ediam (univ : Set X)).toReal := ENNReal.toReal_pos hdiam.ne' hntop
      refine ⟨(ediam (univ : Set X)).toReal / 2, half_pos hreal_pos, ?_⟩
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hntop]
      linarith
  have hc_lt : (c : ℝ≥0∞) < 1 := ENNReal.coe_lt_coe.mpr h.lt_one
  have htend : Tendsto (fun k : ℕ ↦ (c : ℝ≥0∞) ^ k * μ (ball x r₀)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ (c : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc_lt
    simpa only [zero_mul] using
      ENNReal.Tendsto.mul_const hpow (Or.inr measure_ball_ne_top_of_bounded)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_) zero_le
  set r : ℝ := r₀ / (2 : ℝ) ^ k
  have hr_pos : 0 < r := div_pos hr₀_pos (by positivity)
  have h2kr : (2 : ℝ) ^ k * r = r₀ := by
    dsimp [r]; rw [mul_div_cancel₀ _ (by positivity)]
  have hdiam_k : ENNReal.ofReal ((2 : ℝ) ^ k * r) < ediam (univ : Set X) := h2kr ▸ hr₀_lt
  calc μ {x}
    _ ≤ μ (ball x r) := measure_mono (singleton_subset_iff.mpr (mem_ball_self hr_pos))
    _ ≤ (c : ℝ≥0∞) ^ k * μ (ball x ((2 : ℝ) ^ k * r)) := h.measure_ball_le_pow k x hr_pos hdiam_k
    _ = (c : ℝ≥0∞) ^ k * μ (ball x r₀) := by rw [h2kr]

end IteratedReverseDoubling

/-! ### 3. Open-Ball Iterated Doubling and Scale Integrals (`prop:mm-doubling-scale-integral`) -/

section DoublingScaleIntegral

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {C : ℝ≥0} {μ : Measure X}

/-- Quantitative iterated doubling lower bound for open balls across centers and scales:
if `IsDoublingMeasureWith C μ`, `[IsFiniteMeasureOnBounded μ]`, and `[μ.IsOpenPosMeasure]`, then
there exist `Q > 0` and `cQ > 0` (depending only on `C`) such that whenever `y ∈ ball x r₀` and
`0 < r < r₀`, `ENNReal.ofReal (cQ * (r / r₀) ^ Q) * μ (ball x r₀) ≤ μ (ball y r)`. -/
theorem IsDoublingMeasureWith.exists_iterated_ball_lower_bound
    (h : IsDoublingMeasureWith C μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    (hne : Nonempty X) :
    ∃ Q : ℝ, 0 < Q ∧ ∃ cQ : ℝ, 0 < cQ ∧ ∀ {x y : X} {r r₀ : ℝ}, y ∈ ball x r₀ → 0 < r → r < r₀ →
      ENNReal.ofReal (cQ * (r / r₀) ^ Q) * μ (ball x r₀) ≤ μ (ball y r) := by
  let x₀ := Classical.arbitrary X
  have hC1 : 1 ≤ C := h.one_le_of_exists_closedBall_pos_ne_top
    ⟨x₀, 1, one_pos, (measure_ball_pos_of_openPos μ x₀ one_pos).trans_le
      (measure_mono ball_subset_closedBall), measure_closedBall_ne_top_of_bounded⟩
  let Q : ℝ := max 1 (Real.log C / Real.log 2)
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCQ : (C : ℝ) ≤ (2 : ℝ) ^ Q := by
    have hlog_le : Real.log C / Real.log 2 ≤ Q := le_max_right _ _
    have hC_pos : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans_le hC1
    calc (C : ℝ) = (2 : ℝ) ^ (Real.log C / Real.log 2) := by
          rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
            Real.exp_log hC_pos]
      _ ≤ (2 : ℝ) ^ Q := Real.rpow_le_rpow_of_exponent_le one_le_two hlog_le
  let cQ : ℝ := ((C : ℝ) * (4 : ℝ) ^ Q)⁻¹
  have hC_pos : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans_le hC1
  have hcQ_pos : 0 < cQ := by positivity
  refine ⟨Q, hQ_pos, cQ, hcQ_pos, fun {x y r r₀} hy hr hr₀ ↦ ?_⟩
  have hcomp := h.measure_closedBall_le_mul_rpow hQ_pos.le hCQ y x (r := r / 2) (R := r₀)
    (half_pos hr) (by linarith)
  have hdist : dist y x < r₀ := by simpa [mem_ball, dist_comm] using hy
  have hr₀_pos : 0 < r₀ := hr.trans hr₀
  have h4r₀ : (r₀ + dist y x) / (r / 2) ≤ 4 * (r₀ / r) := by
    rw [div_div_eq_mul_div, ← mul_div_assoc, div_le_div_iff_of_pos_right hr]
    linarith
  have hrpow : ((r₀ + dist y x) / (r / 2)) ^ Q ≤ (4 : ℝ) ^ Q * (r₀ / r) ^ Q := by
    rw [← Real.mul_rpow (by positivity) (div_nonneg hr₀_pos.le hr.le)]
    exact Real.rpow_le_rpow (div_nonneg (by linarith [@dist_nonneg _ _ y x, hr.le, hr₀])
      (half_pos hr).le) h4r₀ hQ_pos.le
  have hball_le : μ (ball x r₀) ≤
      ENNReal.ofReal ((C : ℝ) * (4 : ℝ) ^ Q * (r₀ / r) ^ Q) * μ (ball y r) := by
    calc μ (ball x r₀)
      _ ≤ μ (closedBall x r₀) := measure_mono ball_subset_closedBall
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (((r₀ + dist y x) / (r / 2)) ^ Q) *
          μ (closedBall y (r / 2)) := hcomp
      _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((4 : ℝ) ^ Q * (r₀ / r) ^ Q) * μ (ball y r) := by
        refine mul_le_mul (mul_le_mul_right (ENNReal.ofReal_le_ofReal hrpow) _)
          (measure_mono (closedBall_subset_ball (half_lt_self hr))) zero_le zero_le
      _ = ENNReal.ofReal ((C : ℝ) * (4 : ℝ) ^ Q * (r₀ / r) ^ Q) * μ (ball y r) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hprod_eq : (cQ * (r / r₀) ^ Q) * ((C : ℝ) * (4 : ℝ) ^ Q * (r₀ / r) ^ Q) = 1 := by
    dsimp [cQ]
    rw [← inv_div r₀ r, Real.inv_rpow (div_pos hr₀_pos hr).le]
    have h4 : (4 : ℝ) ^ Q ≠ 0 := by positivity
    have hq : (r₀ / r) ^ Q ≠ 0 := by positivity
    field_simp [hC_pos.ne', h4, hq]
  have hmul := mul_le_mul_right hball_le (ENNReal.ofReal (cQ * (r / r₀) ^ Q))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hcQ_pos.le (by positivity)), hprod_eq,
    ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- Helper: iterated open-ball doubling for `2 ^ k * r` (`k : ℕ`). -/
private lemma measure_ball_two_pow_mul_le {C : ℝ≥0} {μ : Measure X}
    (h : IsDoublingMeasureWith C μ) (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (ball x ((2 : ℝ) ^ k * r)) ≤ (C : ℝ≥0∞) ^ (2 * k) * μ (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (ball x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (ball x (2 * ((2 : ℝ) ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ (C : ℝ≥0∞) ^ 2 * μ (ball x ((2 : ℝ) ^ k * r)) :=
        h.measure_ball_two_mul_le x (by positivity)
      _ ≤ (C : ℝ≥0∞) ^ 2 * ((C : ℝ≥0∞) ^ (2 * k) * μ (ball x r)) := mul_le_mul_right ih _
      _ = (C : ℝ≥0∞) ^ (2 * (k + 1)) * μ (ball x r) := by
        rw [← mul_assoc, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]

/-- Upper scale-invariant dyadic integral bound (`Lemma 8.1` of Björn–Björn) for doubling
measures: for `0 < Θ₁ < Θ₂`, `0 < lam`, `α : ℝ`, and `0 < r`,
`∫ r' in Θ₁ * r..Θ₂ * r, ((r' ^ α / μ.real (ball x r')) ^ lam / r')` is bounded above by
`K * (r ^ α / μ.real (ball x r)) ^ lam` with `K > 0` depending only on `Θ₁`, `Θ₂`, `α`, `lam`,
and `C`. -/
theorem IsDoublingMeasureWith.integral_rpow_ball_div_le
    (h : IsDoublingMeasureWith C μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {Θ₁ Θ₂ α lam : ℝ} (hΘ₁ : 0 < Θ₁) (hΘ : Θ₁ < Θ₂) (hlam : 0 < lam) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      (∫ r' in (Θ₁ * r)..(Θ₂ * r), (r' ^ α / μ.real (ball x r')) ^ lam / r') ≤
        K * (r ^ α / μ.real (ball x r)) ^ lam := by
  by_cases hne : Nonempty X
  · obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, (2 : ℝ) ^ (-(k₁ : ℤ)) ≤ Θ₁ := by
      obtain ⟨k₁, hk⟩ := pow_unbounded_of_one_lt Θ₁⁻¹ one_lt_two
      refine ⟨k₁, ?_⟩
      rw [zpow_neg, zpow_natCast, inv_le_comm₀ (by positivity) hΘ₁]
      exact hk.le
    have hC1 : 1 ≤ C := h.one_le_of_exists_closedBall_pos_ne_top
      ⟨Classical.arbitrary X, 1, one_pos, (measure_ball_pos_of_openPos μ _ one_pos).trans_le
        (measure_mono ball_subset_closedBall), measure_closedBall_ne_top_of_bounded⟩
    have hC_pos : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans_le hC1
    let M_num : ℝ := max (Θ₁ ^ α) (Θ₂ ^ α)
    have hM_num_pos : 0 < M_num := lt_of_lt_of_le (Real.rpow_pos_of_pos hΘ₁ α) (le_max_left _ _)
    let K : ℝ := (M_num * (C : ℝ) ^ (2 * k₁)) ^ lam * Real.log (Θ₂ / Θ₁)
    have hlog_pos : 0 < Real.log (Θ₂ / Θ₁) := Real.log_pos ((one_lt_div hΘ₁).mpr hΘ)
    have hK_pos : 0 < K := by positivity
    refine ⟨K, hK_pos, fun x {r} hr ↦ ?_⟩
    have hΘ₁r : 0 < Θ₁ * r := mul_pos hΘ₁ hr
    have hΘ₂r : 0 < Θ₂ * r := lt_trans hΘ₁r (mul_lt_mul_of_pos_right hΘ hr)
    have hΘr_le : Θ₁ * r ≤ Θ₂ * r := mul_le_mul_of_nonneg_right hΘ.le hr.le
    have hμ_r_pos : 0 < μ.real (ball x r) := measureReal_ball_pos μ x hr
    have hball_lb : ∀ r' ∈ Icc (Θ₁ * r) (Θ₂ * r),
        μ.real (ball x r) ≤ (C : ℝ) ^ (2 * k₁) * μ.real (ball x r') := fun r' hr' ↦ by
      have h2k_r_le_r' : r ≤ (2 : ℝ) ^ k₁ * r' := by
        calc r = (2 : ℝ) ^ k₁ * ((2 : ℝ) ^ (-(k₁ : ℤ)) * r) := by
              rw [zpow_neg, zpow_natCast]; field_simp
          _ ≤ (2 : ℝ) ^ k₁ * (Θ₁ * r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk₁ hr.le) (by positivity)
          _ ≤ (2 : ℝ) ^ k₁ * r' := mul_le_mul_of_nonneg_left hr'.1 (by positivity)
      have hr'_pos : 0 < r' := hΘ₁r.trans_le hr'.1
      have hle_enn : μ (ball x r) ≤ ((C : ℝ≥0∞) ^ (2 * k₁)) * μ (ball x r') :=
        (measure_mono (ball_subset_ball h2k_r_le_r')).trans
          (measure_ball_two_pow_mul_le h k₁ x hr'_pos)
      have hne_top : ((C : ℝ≥0∞) ^ (2 * k₁)) * μ (ball x r') ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) measure_ball_ne_top_of_bounded
      have hreal := ENNReal.toReal_mono hne_top hle_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ← measureReal_def,
        ← measureReal_def] at hreal
    have hnum_ub : ∀ r' ∈ Icc (Θ₁ * r) (Θ₂ * r), (r' ^ α) ≤ M_num * r ^ α := fun r' hr' ↦ by
      have hr'_pos : 0 < r' := hΘ₁r.trans_le hr'.1
      have hdiv_mem : r' / r ∈ Icc Θ₁ Θ₂ :=
        ⟨(le_div_iff₀ hr).mpr hr'.1, (div_le_iff₀ hr).mpr hr'.2⟩
      have hrpow_div : (r' / r) ^ α ≤ M_num := by
        by_cases hα : 0 ≤ α
        · exact (Real.rpow_le_rpow (by positivity) hdiv_mem.2 hα).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos hΘ₁ hdiv_mem.1 (le_of_not_ge hα)).trans
            (le_max_left _ _)
      calc r' ^ α = (r' / r) ^ α * r ^ α := by
            rw [Real.div_rpow hr'_pos.le hr.le,
              div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr α).ne']
        _ ≤ M_num * r ^ α := mul_le_mul_of_nonneg_right hrpow_div (Real.rpow_nonneg hr.le α)
    have hpt : ∀ r' ∈ Icc (Θ₁ * r) (Θ₂ * r),
        (r' ^ α / μ.real (ball x r')) ^ lam / r' ≤
          (M_num * (C : ℝ) ^ (2 * k₁)) ^ lam * (r ^ α / μ.real (ball x r)) ^ lam * r'⁻¹ := by
      intro r' hr'
      have hr'_pos : 0 < r' := hΘ₁r.trans_le hr'.1
      have hμ_r'_pos : 0 < μ.real (ball x r') := measureReal_ball_pos μ x hr'_pos
      have hquo : r' ^ α / μ.real (ball x r') ≤
          (M_num * (C : ℝ) ^ (2 * k₁)) * (r ^ α / μ.real (ball x r)) := by
        rw [mul_div_assoc', div_le_div_iff₀ hμ_r'_pos hμ_r_pos]
        have h1 := hnum_ub r' hr'
        have h2 := hball_lb r' hr'
        calc r' ^ α * μ.real (ball x r)
          _ ≤ (M_num * r ^ α) * ((C : ℝ) ^ (2 * k₁) * μ.real (ball x r')) :=
            mul_le_mul h1 h2 measureReal_nonneg (by positivity)
          _ = M_num * (C : ℝ) ^ (2 * k₁) * r ^ α * μ.real (ball x r') := by ring
      have hpow := Real.rpow_le_rpow (by positivity) hquo hlam.le
      rw [Real.mul_rpow (mul_nonneg hM_num_pos.le (by positivity)) (by positivity)] at hpow
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hr'_pos.le)
    have hmeas_μ : Measurable fun r' : ℝ ↦ μ.real (ball x r') :=
      Monotone.measurable fun _ _ hle ↦
        measureReal_mono (ball_subset_ball hle) measure_ball_ne_top_of_bounded
    have hint_lhs : IntervalIntegrable
        (fun r' ↦ (r' ^ α / μ.real (ball x r')) ^ lam / r') volume (Θ₁ * r) (Θ₂ * r) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΘr_le]
      refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((Measurable.pow_const (measurable_id.pow_const α |>.div hmeas_μ) lam).div
          measurable_id).aestronglyMeasurable
        ((M_num * (C : ℝ) ^ (2 * k₁)) ^ lam * (r ^ α / μ.real (ball x r)) ^ lam * (Θ₁ * r)⁻¹) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun r' hr' ↦ ?_
      have hr'_pos : 0 < r' := hΘ₁r.trans_le hr'.1
      rw [Real.norm_of_nonneg (by positivity)]
      exact (hpt r' hr').trans (mul_le_mul_of_nonneg_left ((inv_le_inv₀ hr'_pos hΘ₁r).mpr hr'.1)
        (by positivity))
    have hint_inv : IntervalIntegrable (fun r' : ℝ ↦ r'⁻¹) volume (Θ₁ * r) (Θ₂ * r) :=
      intervalIntegral.intervalIntegrable_inv (fun _ hmem ↦
        (hΘ₁r.trans_le (uIcc_of_le hΘr_le ▸ hmem).1).ne') continuousOn_id
    have hint_rhs : IntervalIntegrable (fun r' ↦ (M_num * (C : ℝ) ^ (2 * k₁)) ^ lam *
        (r ^ α / μ.real (ball x r)) ^ lam * r'⁻¹) volume (Θ₁ * r) (Θ₂ * r) := by
      simpa only [mul_assoc] using hint_inv.const_mul
        ((M_num * (C : ℝ) ^ (2 * k₁)) ^ lam * (r ^ α / μ.real (ball x r)) ^ lam)
    calc ∫ r' in (Θ₁ * r)..(Θ₂ * r), (r' ^ α / μ.real (ball x r')) ^ lam / r'
      _ ≤ ∫ r' in (Θ₁ * r)..(Θ₂ * r), (M_num * (C : ℝ) ^ (2 * k₁)) ^ lam *
          (r ^ α / μ.real (ball x r)) ^ lam * r'⁻¹ :=
        intervalIntegral.integral_mono_on hΘr_le hint_lhs hint_rhs hpt
      _ = ((M_num * (C : ℝ) ^ (2 * k₁)) ^ lam * (r ^ α / μ.real (ball x r)) ^ lam) *
          ∫ r' in (Θ₁ * r)..(Θ₂ * r), r'⁻¹ := by
        simpa only [mul_assoc] using intervalIntegral.integral_const_mul
          ((M_num * (C : ℝ) ^ (2 * k₁)) ^ lam * (r ^ α / μ.real (ball x r)) ^ lam)
          (fun r' : ℝ ↦ r'⁻¹)
      _ = K * (r ^ α / μ.real (ball x r)) ^ lam := by
        rw [integral_inv_of_pos hΘ₁r hΘ₂r,
          show (Θ₂ * r) / (Θ₁ * r) = Θ₂ / Θ₁ by field_simp [hr.ne']]
        dsimp [K]; ring
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨1, one_pos, fun x ↦ IsEmpty.elim this x⟩

/-- Lower scale-invariant dyadic integral bound (`Lemma 8.1` of Björn–Björn) for doubling
measures: for `0 < Θ₁ < Θ₂`, `0 < lam`, `α : ℝ`, and `0 < r`,
`k * (r ^ α / μ.real (ball x r)) ^ lam` is bounded above by
`∫ r' in Θ₁ * r..Θ₂ * r, ((r' ^ α / μ.real (ball x r')) ^ lam / r')` with `k > 0` depending only
on `Θ₁`, `Θ₂`, `α`, `lam`, and `C`. -/
theorem IsDoublingMeasureWith.integral_rpow_ball_div_ge
    (h : IsDoublingMeasureWith C μ) [IsFiniteMeasureOnBounded μ] [μ.IsOpenPosMeasure]
    {Θ₁ Θ₂ α lam : ℝ} (hΘ₁ : 0 < Θ₁) (hΘ : Θ₁ < Θ₂) (hlam : 0 < lam) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x : X) {r : ℝ}, 0 < r →
      k * (r ^ α / μ.real (ball x r)) ^ lam ≤
        ∫ r' in (Θ₁ * r)..(Θ₂ * r), (r' ^ α / μ.real (ball x r')) ^ lam / r' := by
  by_cases hne : Nonempty X
  · obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℕ, Θ₂ ≤ (2 : ℝ) ^ k₂ := by
      obtain ⟨k₂, hk⟩ := pow_unbounded_of_one_lt Θ₂ one_lt_two
      exact ⟨k₂, hk.le⟩
    have hC1 : 1 ≤ C := h.one_le_of_exists_closedBall_pos_ne_top
      ⟨Classical.arbitrary X, 1, one_pos, (measure_ball_pos_of_openPos μ _ one_pos).trans_le
        (measure_mono ball_subset_closedBall), measure_closedBall_ne_top_of_bounded⟩
    have hC_pos : (0 : ℝ) < C := by exact_mod_cast zero_lt_one.trans_le hC1
    let m_num : ℝ := min (Θ₁ ^ α) (Θ₂ ^ α)
    have hm_num_pos : 0 < m_num := lt_min (Real.rpow_pos_of_pos hΘ₁ α)
      (Real.rpow_pos_of_pos (hΘ₁.trans hΘ) α)
    let c_low : ℝ := m_num / (C : ℝ) ^ (2 * k₂)
    have hc_low_pos : 0 < c_low := by positivity
    let k : ℝ := c_low ^ lam * Real.log (Θ₂ / Θ₁)
    have hlog_pos : 0 < Real.log (Θ₂ / Θ₁) := Real.log_pos ((one_lt_div hΘ₁).mpr hΘ)
    have hk_pos : 0 < k := by positivity
    refine ⟨k, hk_pos, fun x {r} hr ↦ ?_⟩
    have hΘ₁r : 0 < Θ₁ * r := mul_pos hΘ₁ hr
    have hΘ₂r : 0 < Θ₂ * r := lt_trans hΘ₁r (mul_lt_mul_of_pos_right hΘ hr)
    have hΘr_le : Θ₁ * r ≤ Θ₂ * r := mul_le_mul_of_nonneg_right hΘ.le hr.le
    have hμ_r_pos : 0 < μ.real (ball x r) := measureReal_ball_pos μ x hr
    have hball_ub : ∀ r' ∈ Icc (Θ₁ * r) (Θ₂ * r),
        μ.real (ball x r') ≤ (C : ℝ) ^ (2 * k₂) * μ.real (ball x r) := fun r' hr' ↦ by
      have hr'_le_2kr : r' ≤ (2 : ℝ) ^ k₂ * r :=
        hr'.2.trans (mul_le_mul_of_nonneg_right hk₂ hr.le)
      have hle_enn : μ (ball x r') ≤ ((C : ℝ≥0∞) ^ (2 * k₂)) * μ (ball x r) :=
        (measure_mono (ball_subset_ball hr'_le_2kr)).trans
          (measure_ball_two_pow_mul_le h k₂ x hr)
      have hne_top : ((C : ℝ≥0∞) ^ (2 * k₂)) * μ (ball x r) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) measure_ball_ne_top_of_bounded
      have hreal := ENNReal.toReal_mono hne_top hle_enn
      rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ← measureReal_def,
        ← measureReal_def] at hreal
    have hnum_lb : ∀ r' ∈ Icc (Θ₁ * r) (Θ₂ * r), m_num * r ^ α ≤ r' ^ α := fun r' hr' ↦ by
      have hr'_pos : 0 < r' := hΘ₁r.trans_le hr'.1
      have hdiv_mem : r' / r ∈ Icc Θ₁ Θ₂ :=
        ⟨(le_div_iff₀ hr).mpr hr'.1, (div_le_iff₀ hr).mpr hr'.2⟩
      have hrpow_div : m_num ≤ (r' / r) ^ α := by
        by_cases hα : 0 ≤ α
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow hΘ₁.le hdiv_mem.1 hα)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_rpow_of_nonpos (div_pos hr'_pos hr) hdiv_mem.2 (le_of_not_ge hα))
      calc m_num * r ^ α ≤ (r' / r) ^ α * r ^ α :=
            mul_le_mul_of_nonneg_right hrpow_div (Real.rpow_nonneg hr.le α)
        _ = r' ^ α := by
          rw [Real.div_rpow hr'_pos.le hr.le,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr α).ne']
    have hpt : ∀ r' ∈ Icc (Θ₁ * r) (Θ₂ * r),
        c_low ^ lam * (r ^ α / μ.real (ball x r)) ^ lam * r'⁻¹ ≤
          (r' ^ α / μ.real (ball x r')) ^ lam / r' := fun r' hr' ↦ by
      have hr'_pos : 0 < r' := hΘ₁r.trans_le hr'.1
      have hμ_r'_pos : 0 < μ.real (ball x r') := measureReal_ball_pos μ x hr'_pos
      have hquo : c_low * (r ^ α / μ.real (ball x r)) ≤ r' ^ α / μ.real (ball x r') := by
        rw [mul_div_assoc', div_le_div_iff₀ hμ_r_pos hμ_r'_pos]
        have h1 := hnum_lb r' hr'
        have h2 := hball_ub r' hr'
        calc c_low * r ^ α * μ.real (ball x r')
          _ ≤ (c_low * r ^ α) * ((C : ℝ) ^ (2 * k₂) * μ.real (ball x r)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (m_num * r ^ α) * μ.real (ball x r) := by
            dsimp [c_low]; field_simp [hC_pos.ne']
          _ ≤ r' ^ α * μ.real (ball x r) := mul_le_mul_of_nonneg_right h1 measureReal_nonneg
      have hpow := Real.rpow_le_rpow (by positivity) hquo hlam.le
      rw [Real.mul_rpow hc_low_pos.le (by positivity)] at hpow
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hr'_pos.le)
    have hmeas_μ : Measurable fun r' : ℝ ↦ μ.real (ball x r') :=
      Monotone.measurable fun _ _ hle ↦
        measureReal_mono (ball_subset_ball hle) measure_ball_ne_top_of_bounded
    have hint_inv : IntervalIntegrable (fun r' : ℝ ↦ r'⁻¹) volume (Θ₁ * r) (Θ₂ * r) :=
      intervalIntegral.intervalIntegrable_inv (fun _ hmem ↦
        (hΘ₁r.trans_le (uIcc_of_le hΘr_le ▸ hmem).1).ne') continuousOn_id
    have hint_lhs : IntervalIntegrable (fun r' ↦ c_low ^ lam * (r ^ α / μ.real (ball x r)) ^ lam *
        r'⁻¹) volume (Θ₁ * r) (Θ₂ * r) := by
      simpa only [mul_assoc] using hint_inv.const_mul
        (c_low ^ lam * (r ^ α / μ.real (ball x r)) ^ lam)
    have hint_rhs : IntervalIntegrable
        (fun r' ↦ (r' ^ α / μ.real (ball x r')) ^ lam / r') volume (Θ₁ * r) (Θ₂ * r) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hΘr_le]
      refine IntegrableOn.mono_set ?_ Ioc_subset_Icc_self
      refine IntegrableOn.of_bound measure_Icc_lt_top
        ((Measurable.pow_const (measurable_id.pow_const α |>.div hmeas_μ) lam).div
          measurable_id).aestronglyMeasurable
        ((max (Θ₁ ^ α) (Θ₂ ^ α) * r ^ α / μ.real (ball x (Θ₁ * r))) ^ lam * (Θ₁ * r)⁻¹) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun r' hr' ↦ ?_
      have hr'_pos : 0 < r' := hΘ₁r.trans_le hr'.1
      have hμ_lo : 0 < μ.real (ball x (Θ₁ * r)) := measureReal_ball_pos μ x hΘ₁r
      have hμ_le : μ.real (ball x (Θ₁ * r)) ≤ μ.real (ball x r') :=
        measureReal_mono (ball_subset_ball hr'.1) measure_ball_ne_top_of_bounded
      have hrpow_ub : r' ^ α ≤ max (Θ₁ ^ α) (Θ₂ ^ α) * r ^ α := by
        have hdiv_mem : r' / r ∈ Icc Θ₁ Θ₂ :=
          ⟨(le_div_iff₀ hr).mpr hr'.1, (div_le_iff₀ hr).mpr hr'.2⟩
        have hd : (r' / r) ^ α ≤ max (Θ₁ ^ α) (Θ₂ ^ α) := by
          by_cases hα : 0 ≤ α
          · exact (Real.rpow_le_rpow (by positivity) hdiv_mem.2 hα).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos hΘ₁ hdiv_mem.1 (le_of_not_ge hα)).trans
              (le_max_left _ _)
        calc r' ^ α = (r' / r) ^ α * r ^ α := by
              rw [Real.div_rpow hr'_pos.le hr.le,
                div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr α).ne']
          _ ≤ max (Θ₁ ^ α) (Θ₂ ^ α) * r ^ α :=
            mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg hr.le α)
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      refine mul_le_mul (Real.rpow_le_rpow (by positivity) ?_ hlam.le)
        ((inv_le_inv₀ hr'_pos hΘ₁r).mpr hr'.1) (inv_nonneg.mpr hr'_pos.le) (by positivity)
      exact div_le_div₀ (by positivity) hrpow_ub hμ_lo hμ_le
    calc k * (r ^ α / μ.real (ball x r)) ^ lam
      _ = (c_low ^ lam * (r ^ α / μ.real (ball x r)) ^ lam) *
          ∫ r' in (Θ₁ * r)..(Θ₂ * r), r'⁻¹ := by
        rw [integral_inv_of_pos hΘ₁r hΘ₂r,
          show (Θ₂ * r) / (Θ₁ * r) = Θ₂ / Θ₁ by field_simp [hr.ne']]
        dsimp [k]; ring
      _ = ∫ r' in (Θ₁ * r)..(Θ₂ * r),
          c_low ^ lam * (r ^ α / μ.real (ball x r)) ^ lam * r'⁻¹ := by
        simpa only [mul_assoc] using (intervalIntegral.integral_const_mul
          (c_low ^ lam * (r ^ α / μ.real (ball x r)) ^ lam) (fun r' : ℝ ↦ r'⁻¹)).symm
      _ ≤ ∫ r' in (Θ₁ * r)..(Θ₂ * r), (r' ^ α / μ.real (ball x r')) ^ lam / r' :=
        intervalIntegral.integral_mono_on hΘr_le hint_lhs hint_rhs hpt
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact ⟨1, one_pos, fun x ↦ IsEmpty.elim this x⟩

end DoublingScaleIntegral

/-! ### 4. Nontrivial Positive and Negative Witnesses on $\mathbb{R}$
(`ex:mm-reverse-doubling-witnesses`) -/

section Witnesses

/-- One-dimensional Lebesgue measure `volume : Measure ℝ` is globally reverse doubling with
constant `1 / 2`. -/
theorem isReverseDoublingMeasureWith_half_volume_real :
    IsReverseDoublingMeasureWith (1 / 2 : ℝ≥0) (volume : Measure ℝ) := by
  refine ⟨by norm_num, by norm_num, fun x r hr _ ↦ ?_⟩
  simp only [Real.volume_ball, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hcoe : ((1 / 2 : ℝ≥0) : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ := by norm_num
  rw [hcoe, ← mul_assoc, ← mul_assoc, mul_comm (2 : ℝ≥0∞)⁻¹ 2,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- One-dimensional Lebesgue measure `volume : Measure ℝ` is globally reverse doubling. -/
instance instIsReverseDoublingMeasureVolumeReal :
    IsReverseDoublingMeasure (volume : Measure ℝ) :=
  isReverseDoublingMeasureWith_half_volume_real.isReverseDoublingMeasure

/-- No Dirac point mass `Measure.dirac x₀` on `ℝ` is globally reverse doubling. -/
theorem not_isReverseDoublingMeasure_dirac_real (x₀ : ℝ) :
    ¬ IsReverseDoublingMeasure (Measure.dirac x₀) := by
  rw [isReverseDoublingMeasure_iff]
  rintro ⟨c, hc⟩
  have hediam : ENNReal.ofReal (2 * (1 : ℝ)) < ediam (univ : Set ℝ) := by
    have h3 : ENNReal.ofReal (2 * (1 : ℝ)) < edist x₀ (x₀ + 3) := by
      rw [edist_dist, Real.dist_eq, show x₀ - (x₀ + 3) = (-3 : ℝ) by ring, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
    exact h3.trans_le (Metric.edist_le_ediam_of_mem (mem_univ x₀) (mem_univ (x₀ + 3)))
  have hle := hc.measure_ball_le x₀ one_pos hediam
  have h1 : x₀ ∈ ball x₀ (1 : ℝ) := mem_ball_self one_pos
  have h2 : x₀ ∈ ball x₀ (2 * (1 : ℝ)) := mem_ball_self (mul_pos two_pos one_pos)
  rw [Measure.dirac_apply' _ measurableSet_ball, Measure.dirac_apply' _ measurableSet_ball,
    indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, mul_one] at hle
  have hc1 : (c : ℝ≥0∞) < 1 := ENNReal.coe_lt_coe.mpr hc.lt_one
  exact (not_le_of_gt hc1) hle

/-- Nontrivial positive witness: `volume : Measure ℝ` is globally reverse doubling. -/
theorem exists_isReverseDoublingMeasure_real : ∃ μ : Measure ℝ, IsReverseDoublingMeasure μ :=
  ⟨volume, inferInstance⟩

/-- Nontrivial negative witness: `Measure.dirac 0` on `ℝ` is not globally reverse doubling. -/
theorem exists_not_isReverseDoublingMeasure_real :
    ∃ μ : Measure ℝ, ¬ IsReverseDoublingMeasure μ :=
  ⟨Measure.dirac 0, not_isReverseDoublingMeasure_dirac_real 0⟩

end Witnesses

end MeasureTheory

end
