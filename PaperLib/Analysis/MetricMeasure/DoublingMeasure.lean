module

public import PaperLib.Topology.MetricSpace.AssouadDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic

import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Globally Doubling Measures, Relative Volume Comparison, and Coifman–Weiss Dimension Theory

This module formalizes globally doubling measures (`MeasureTheory.IsDoublingMeasureWith` and
`MeasureTheory.IsDoublingMeasure`) on pseudometric spaces, open-versus-closed ball volume
comparisons, quantitative relative ball-volume comparison across centers and scales, the universal
inequality $\dim_{\mathrm{H}}(A) \le \dim_{\mathrm{A}}(A)$ between Hausdorff and Assouad dimensions,
the Coifman–Weiss metric doubling and Assouad–Hausdorff dimension theorem for doubling measures,
reverse volume doubling on connected spaces, and nontrivial positive and negative witnesses on
$\mathbb{R}$.

## Main declarations

* `MeasureTheory.IsDoublingMeasureWith`, `MeasureTheory.isDoublingMeasureWith_def`,
  `MeasureTheory.isDoublingMeasureWith_iff`, `MeasureTheory.IsDoublingMeasure`,
  `MeasureTheory.isDoublingMeasure_iff`, `MeasureTheory.IsDoublingMeasureWith.isDoublingMeasure`,
  `MeasureTheory.doublingMeasureConstant`,
  `MeasureTheory.isDoublingMeasureWith_doublingMeasureConstant`: global closed-ball doubling
  predicate, typeclass, and chosen doubling constant.
* `MeasureTheory.IsDoublingMeasureWith.mono`, `MeasureTheory.isDoublingMeasureWith_zero`,
  `MeasureTheory.instIsDoublingMeasureZero`, `MeasureTheory.IsDoublingMeasureWith.smul`,
  `MeasureTheory.IsDoublingMeasure.smul`,
  `MeasureTheory.IsDoublingMeasureWith.measure_closedBall_two_pow_mul_le`: monotonicity, zero and
  scalar stability, and $k$-fold dyadic closed-ball scaling.
* `MeasureTheory.IsDoublingMeasureWith.measure_closedBall_le_mul_ball`,
  `MeasureTheory.IsDoublingMeasureWith.measure_ball_two_mul_le`,
  `MeasureTheory.IsDoublingMeasureWith.measure_closedBall_four_mul_le_ball`,
  `MeasureTheory.isDoublingMeasureWith_of_ball_two_mul_le`,
  `MeasureTheory.instIsUnifLocDoublingMeasureOfIsDoublingMeasure`: closed-to-open and open-ball
  doubling equivalence, and bridge to `IsUnifLocDoublingMeasure`.
* `MeasureTheory.IsDoublingMeasureWith.pos_of_exists_closedBall_pos`,
  `MeasureTheory.IsDoublingMeasureWith.one_le_of_exists_closedBall_pos_ne_top`,
  `MeasureTheory.IsDoublingMeasureWith.measure_ball_pos`,
  `MeasureTheory.IsDoublingMeasureWith.measure_closedBall_pos`,
  `MeasureTheory.IsDoublingMeasureWith.isOpenPosMeasure_of_exists_closedBall_pos`,
  `TauCeti.MetricMeasureSpace.isOpenPosMeasure_reference_of_isDoublingMeasure`,
  `TauCeti.MetricMeasureSpace.support_eq_univ_of_isDoublingMeasure`: full-support / open-positivity
  dichotomy and bridge to `TauCeti.MetricMeasureSpace`.
* `MeasureTheory.IsDoublingMeasureWith.measure_closedBall_le_mul_rpow`,
  `MeasureTheory.IsDoublingMeasureWith.measure_closedBall_le_mul_two_mul_rpow`,
  `MeasureTheory.IsDoublingMeasureWith.measure_closedBall_le_mul_rpow_log`: quantitative relative
  ball-volume comparison across centers and scales.
* `Metric.dimH_le_assouadDim`, `Metric.assouadDim_image_separationQuotient_mk`,
  `Metric.dimH_image_separationQuotient_mk_le_assouadDim`,
  `MeasureTheory.IsDoublingMeasureWith.isAssouadHomogeneous_univ`,
  `MeasureTheory.IsDoublingMeasureWith.isDoubling`,
  `MeasureTheory.IsDoublingMeasureWith.assouadDim_univ_le`,
  `MeasureTheory.IsDoublingMeasureWith.assouadDim_univ_le_log`,
  `MeasureTheory.IsDoublingMeasureWith.dimH_univ_le`,
  `MeasureTheory.IsDoublingMeasureWith.dimH_univ_le_log`,
  `MeasureTheory.IsDoublingMeasureWith.dimH_separationQuotient_univ_le`,
  `MeasureTheory.IsDoublingMeasureWith.dimH_separationQuotient_univ_le_log`: universal
  Hausdorff–Assouad inequality and Coifman–Weiss metric doubling and dimension bounds (on metric
  spaces and via `SeparationQuotient` on general pseudometric spaces).
* `MeasureTheory.IsDoublingMeasureWith.mul_measure_closedBall_le_diff_of_compl_nonempty`,
  `MeasureTheory.IsDoublingMeasureWith.one_add_inv_pow_mul_closedBall_le_of_compl_nonempty`,
  `MeasureTheory.IsDoublingMeasureWith.mul_measure_closedBall_le_diff_of_lt_ediam`,
  `MeasureTheory.IsDoublingMeasureWith.one_add_inv_pow_mul_closedBall_le_of_lt_ediam`: annular and
  ball reverse doubling on connected pseudometric spaces.
* `MeasureTheory.isDoublingMeasureWith_two_volume_real`, `Real.instIsDoublingMeasureVolume`,
  `MeasureTheory.not_isDoublingMeasureWith_dirac_real`,
  `MeasureTheory.not_isDoublingMeasure_dirac_real`, `MeasureTheory.exists_isDoublingMeasure_real`,
  `MeasureTheory.exists_not_isDoublingMeasure_real`: nontrivial positive and negative witnesses on
  $\mathbb{R}$.

## References

* Claudio A. DiMarco, *Zygmund graphs are thin for doubling measures*, arXiv:2306.12852 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Definition and Foundational API (`def:mm-doubling-measure`) -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure `μ` on a pseudometric space `X` is *globally doubling with constant `C`* (`C : ℝ≥0`)
if `μ (closedBall x (2 * r)) ≤ C * μ (closedBall x r)` for every center `x : X` and `0 < r`. -/
def IsDoublingMeasureWith (C : ℝ≥0) (μ : Measure X) : Prop :=
  ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x (2 * r)) ≤ C * μ (closedBall x r)

/-- Definitional unfolding of `MeasureTheory.IsDoublingMeasureWith`. -/
theorem isDoublingMeasureWith_def (C : ℝ≥0) (μ : Measure X) :
    IsDoublingMeasureWith C μ =
      (∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x (2 * r)) ≤ C * μ (closedBall x r)) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsDoublingMeasureWith`. -/
@[grind =]
theorem isDoublingMeasureWith_iff {C : ℝ≥0} {μ : Measure X} :
    IsDoublingMeasureWith C μ ↔
      ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x (2 * r)) ≤ C * μ (closedBall x r) :=
  Iff.rfl

/-- Typeclass asserting that a measure `μ` on a pseudometric space `X` is globally doubling for
some constant `C : ℝ≥0`. -/
class IsDoublingMeasure (μ : Measure X) : Prop where
  /-- Existence of a global closed-ball doubling constant `C : ℝ≥0` for `μ`. -/
  exists_isDoublingMeasureWith : ∃ C : ℝ≥0, IsDoublingMeasureWith C μ

/-- Logical characterization of `MeasureTheory.IsDoublingMeasure`. -/
theorem isDoublingMeasure_iff {μ : Measure X} :
    IsDoublingMeasure μ ↔ ∃ C : ℝ≥0, IsDoublingMeasureWith C μ :=
  ⟨fun h ↦ h.exists_isDoublingMeasureWith, fun h ↦ ⟨h⟩⟩

/-- Every measure satisfying `IsDoublingMeasureWith C μ` satisfies `IsDoublingMeasure μ`. -/
theorem IsDoublingMeasureWith.isDoublingMeasure {C : ℝ≥0} {μ : Measure X}
    (h : IsDoublingMeasureWith C μ) : IsDoublingMeasure μ :=
  ⟨⟨C, h⟩⟩

/-- Chosen global closed-ball doubling constant of a globally doubling measure `μ`. -/
noncomputable def doublingMeasureConstant (μ : Measure X) [IsDoublingMeasure μ] : ℝ≥0 :=
  (IsDoublingMeasure.exists_isDoublingMeasureWith (μ := μ)).choose

/-- A globally doubling measure `μ` satisfies `IsDoublingMeasureWith (doublingMeasureConstant μ) μ`.
-/
theorem isDoublingMeasureWith_doublingMeasureConstant (μ : Measure X) [IsDoublingMeasure μ] :
    IsDoublingMeasureWith (doublingMeasureConstant μ) μ :=
  (IsDoublingMeasure.exists_isDoublingMeasureWith (μ := μ)).choose_spec

end Definitions

/-! ### 2. Open–Closed Ball Comparison and Full Support (`prop:mm-doubling-basic`) -/

section BasicProperties

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {C C₁ C₂ : ℝ≥0} {μ : Measure X}

/-- Monotonicity of `IsDoublingMeasureWith` in the doubling constant (`C₁ ≤ C₂`). -/
theorem IsDoublingMeasureWith.mono (h : IsDoublingMeasureWith C₁ μ) (hC : C₁ ≤ C₂) :
    IsDoublingMeasureWith C₂ μ :=
  fun x _ hr ↦ (h x hr).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)

/-- The zero measure on any pseudometric space is globally doubling with any constant `C : ℝ≥0`. -/
theorem isDoublingMeasureWith_zero (C : ℝ≥0) : IsDoublingMeasureWith C (0 : Measure X) :=
  fun _ _ _ ↦ by simp

/-- The zero measure on any pseudometric space is globally doubling. -/
instance instIsDoublingMeasureZero : IsDoublingMeasure (0 : Measure X) :=
  (isDoublingMeasureWith_zero 0).isDoublingMeasure

/-- Scalar invariance of `IsDoublingMeasureWith` under multiplication by `c : ℝ≥0∞`. -/
theorem IsDoublingMeasureWith.smul (h : IsDoublingMeasureWith C μ) (c : ℝ≥0∞) :
    IsDoublingMeasureWith C (c • μ) := by
  intro x r hr
  simp only [smul_apply, smul_eq_mul]
  exact (mul_le_mul_right (h x hr) c).trans_eq (mul_left_comm _ _ _)

/-- Rescaling a globally doubling measure by `c : ℝ≥0∞` preserves `IsDoublingMeasure`. -/
theorem IsDoublingMeasure.smul [IsDoublingMeasure μ] (c : ℝ≥0∞) :
    IsDoublingMeasure (c • μ) :=
  ((isDoublingMeasureWith_doublingMeasureConstant μ).smul c).isDoublingMeasure

/-- Dyadic iteration: `μ (closedBall x (2 ^ k * r)) ≤ C ^ k * μ (closedBall x r)` for `0 < r`. -/
theorem IsDoublingMeasureWith.measure_closedBall_two_pow_mul_le (h : IsDoublingMeasureWith C μ)
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (closedBall x ((2 : ℝ) ^ k * r)) ≤ (C : ℝ≥0∞) ^ k * μ (closedBall x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (closedBall x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (closedBall x (2 * ((2 : ℝ) ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ (C : ℝ≥0∞) * μ (closedBall x ((2 : ℝ) ^ k * r)) := h x (by positivity)
      _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) ^ k * μ (closedBall x r)) := mul_le_mul_right ih _
      _ = (C : ℝ≥0∞) ^ (k + 1) * μ (closedBall x r) := by rw [pow_succ', mul_assoc]

/-- Closed-to-open ball volume comparison: `μ (closedBall x r) ≤ C * μ (ball x r)` for `0 < r`. -/
theorem IsDoublingMeasureWith.measure_closedBall_le_mul_ball (h : IsDoublingMeasureWith C μ)
    (x : X) {r : ℝ} (hr : 0 < r) :
    μ (closedBall x r) ≤ (C : ℝ≥0∞) * μ (ball x r) := by
  calc μ (closedBall x r)
    _ = μ (closedBall x (2 * (r / 2))) := by rw [mul_div_cancel₀ r two_ne_zero]
    _ ≤ (C : ℝ≥0∞) * μ (closedBall x (r / 2)) := h x (half_pos hr)
    _ ≤ (C : ℝ≥0∞) * μ (ball x r) :=
      mul_le_mul_right (measure_mono (closedBall_subset_ball (half_lt_self hr))) _

/-- Open-ball doubling: `μ (ball x (2 * r)) ≤ C ^ 2 * μ (ball x r)` for `0 < r`. -/
theorem IsDoublingMeasureWith.measure_ball_two_mul_le (h : IsDoublingMeasureWith C μ)
    (x : X) {r : ℝ} (hr : 0 < r) :
    μ (ball x (2 * r)) ≤ (C : ℝ≥0∞) ^ 2 * μ (ball x r) :=
  calc μ (ball x (2 * r))
    _ ≤ μ (closedBall x (2 * r)) := measure_mono ball_subset_closedBall
    _ ≤ (C : ℝ≥0∞) * μ (closedBall x r) := h x hr
    _ ≤ (C : ℝ≥0∞) * ((C : ℝ≥0∞) * μ (ball x r)) :=
      mul_le_mul_right (h.measure_closedBall_le_mul_ball x hr) _
    _ = (C : ℝ≥0∞) ^ 2 * μ (ball x r) := by rw [sq, mul_assoc]

/-- Fourfold closed-to-open ball bound: `μ (closedBall x (4 * r)) ≤ C ^ 3 * μ (ball x r)` (`0 < r`).
-/
theorem IsDoublingMeasureWith.measure_closedBall_four_mul_le_ball (h : IsDoublingMeasureWith C μ)
    (x : X) {r : ℝ} (hr : 0 < r) :
    μ (closedBall x (4 * r)) ≤ (C : ℝ≥0∞) ^ 3 * μ (ball x r) := by
  have h4 : (4 : ℝ) * r = (2 : ℝ) ^ 2 * r := by ring
  calc μ (closedBall x (4 * r))
    _ = μ (closedBall x ((2 : ℝ) ^ 2 * r)) := by rw [h4]
    _ ≤ (C : ℝ≥0∞) ^ 2 * μ (closedBall x r) := h.measure_closedBall_two_pow_mul_le 2 x hr
    _ ≤ (C : ℝ≥0∞) ^ 2 * ((C : ℝ≥0∞) * μ (ball x r)) :=
      mul_le_mul_right (h.measure_closedBall_le_mul_ball x hr) _
    _ = (C : ℝ≥0∞) ^ 3 * μ (ball x r) := by ring

/-- Converse equivalence from open-ball doubling: if `μ (ball x (2 * r)) ≤ K * μ (ball x r)` for all
`x : X` and `0 < r`, then `IsDoublingMeasureWith (K ^ 2) μ`. -/
theorem isDoublingMeasureWith_of_ball_two_mul_le {K : ℝ≥0}
    (h : ∀ (x : X) {r : ℝ}, 0 < r → μ (ball x (2 * r)) ≤ (K : ℝ≥0∞) * μ (ball x r)) :
    IsDoublingMeasureWith (K ^ 2) μ := by
  intro x r hr
  calc μ (closedBall x (2 * r))
    _ ≤ μ (ball x (2 * (2 * r))) := measure_mono (closedBall_subset_ball (by linarith))
    _ ≤ (K : ℝ≥0∞) * μ (ball x (2 * r)) := h x (by positivity)
    _ ≤ (K : ℝ≥0∞) * ((K : ℝ≥0∞) * μ (ball x r)) := mul_le_mul_right (h x hr) _
    _ ≤ (K : ℝ≥0∞) * ((K : ℝ≥0∞) * μ (closedBall x r)) :=
      mul_le_mul_right (mul_le_mul_right (measure_mono ball_subset_closedBall) _) _
    _ = ((K ^ 2 : ℝ≥0) : ℝ≥0∞) * μ (closedBall x r) := by rw [ENNReal.coe_pow, sq, mul_assoc]

/-- Every globally doubling measure is uniformly locally doubling (`IsUnifLocDoublingMeasure`). -/
instance instIsUnifLocDoublingMeasureOfIsDoublingMeasure [IsDoublingMeasure μ] :
    IsUnifLocDoublingMeasure μ where
  exists_measure_closedBall_le_mul'' :=
    ⟨doublingMeasureConstant μ,
      eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun _ hr x ↦
        isDoublingMeasureWith_doublingMeasureConstant μ x hr⟩

/-- If `IsDoublingMeasureWith C μ` and at least one closed ball of positive radius has positive
measure, then `0 < C`. -/
theorem IsDoublingMeasureWith.pos_of_exists_closedBall_pos (h : IsDoublingMeasureWith C μ)
    (hpos : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀)) : 0 < C := by
  rcases hpos with ⟨x₀, r₀, hr₀, hμ₀⟩
  by_contra hC
  have hC0 : C = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hC)
  have hle : μ (closedBall x₀ r₀) ≤ 0 :=
    (measure_mono (closedBall_subset_closedBall (by linarith))).trans
      ((h x₀ hr₀).trans_eq (by simp [hC0]))
  exact (not_lt_of_ge hle) hμ₀

/-- If `IsDoublingMeasureWith C μ` and some closed ball `closedBall x₀ r₀` (`0 < r₀`) has both
positive and finite measure, then `1 ≤ C`. -/
theorem IsDoublingMeasureWith.one_le_of_exists_closedBall_pos_ne_top
    (h : IsDoublingMeasureWith C μ)
    (hpos : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀) ∧ μ (closedBall x₀ r₀) ≠ ⊤) :
    1 ≤ C := by
  rcases hpos with ⟨x₀, r₀, hr₀, hμ₀_pos, hμ₀_top⟩
  have hle : ((1 : ℝ≥0) : ℝ≥0∞) * μ (closedBall x₀ r₀) ≤ (C : ℝ≥0∞) * μ (closedBall x₀ r₀) := by
    rw [ENNReal.coe_one, one_mul]
    exact (measure_mono (closedBall_subset_closedBall (by linarith))).trans (h x₀ hr₀)
  exact ENNReal.coe_le_coe.mp ((ENNReal.mul_le_mul_iff_left hμ₀_pos.ne' hμ₀_top).mp hle)

/-- Full-support dichotomy (open balls): if `IsDoublingMeasureWith C μ` and some closed ball of
positive radius has positive measure, then `0 < μ (ball x r)` for all `x : X` and `0 < r`. -/
theorem IsDoublingMeasureWith.measure_ball_pos (h : IsDoublingMeasureWith C μ)
    (hpos : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀)) (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ (ball x r) := by
  rcases hpos with ⟨x₀, r₀, hr₀, hμ₀⟩
  let R : ℝ := r₀ + dist x₀ x
  have hsub₀ : closedBall x₀ r₀ ⊆ closedBall x R := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    exact (dist_triangle z x₀ x).trans (by dsimp [R]; linarith)
  have hr2 : 0 < r / 2 := half_pos hr
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R / (r / 2)) one_lt_two
  have hR_le : R ≤ (2 : ℝ) ^ k * (r / 2) := ((div_lt_iff₀ hr2).mp hk).le
  have hchain : μ (closedBall x₀ r₀) ≤ (C : ℝ≥0∞) ^ k * μ (ball x r) := calc
    μ (closedBall x₀ r₀) ≤ μ (closedBall x R) := measure_mono hsub₀
    _ ≤ μ (closedBall x ((2 : ℝ) ^ k * (r / 2))) :=
      measure_mono (closedBall_subset_closedBall hR_le)
    _ ≤ (C : ℝ≥0∞) ^ k * μ (closedBall x (r / 2)) := h.measure_closedBall_two_pow_mul_le k x hr2
    _ ≤ (C : ℝ≥0∞) ^ k * μ (ball x r) :=
      mul_le_mul_right (measure_mono (closedBall_subset_ball (half_lt_self hr))) _
  by_contra hball
  rw [nonpos_iff_eq_zero.mp (le_of_not_gt hball), mul_zero] at hchain
  exact (not_lt_of_ge hchain) hμ₀

/-- Full-support dichotomy (closed balls): if `IsDoublingMeasureWith C μ` and some closed ball of
positive radius has positive measure, then `0 < μ (closedBall x r)` for all `x : X` and `0 < r`. -/
theorem IsDoublingMeasureWith.measure_closedBall_pos (h : IsDoublingMeasureWith C μ)
    (hpos : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀)) (x : X) {r : ℝ}
    (hr : 0 < r) : 0 < μ (closedBall x r) :=
  (h.measure_ball_pos hpos x hr).trans_le (measure_mono ball_subset_closedBall)

/-- Full-support dichotomy (`IsOpenPosMeasure`): if `IsDoublingMeasureWith C μ` and some closed ball
of positive radius has positive measure, then `μ` is positive on every nonempty open set. -/
theorem IsDoublingMeasureWith.isOpenPosMeasure_of_exists_closedBall_pos
    (h : IsDoublingMeasureWith C μ)
    (hpos : ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀)) :
    μ.IsOpenPosMeasure where
  open_pos U hU := by
    rintro ⟨x, hx⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    exact ((h.measure_ball_pos hpos x hr).trans_le (measure_mono hball)).ne'

end BasicProperties

end MeasureTheory

namespace TauCeti.MetricMeasureSpace

section SupportDichotomy

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- If the reference measure of a `TauCeti.MetricMeasureSpace` is globally doubling and nonzero,
then it is positive on every nonempty open set (`IsOpenPosMeasure`). -/
theorem isOpenPosMeasure_reference_of_isDoublingMeasure (M : MetricMeasureSpace X)
    [IsDoublingMeasure M.reference] (hne : M.reference ≠ 0) :
    M.reference.IsOpenPosMeasure := by
  have huniv_pos : 0 < M.reference univ := Measure.measure_univ_pos.mpr hne
  have hne_X : Nonempty X := by
    by_contra hempty
    have : IsEmpty X := not_nonempty_iff.mp hempty
    exact huniv_pos.ne' (by simp [eq_empty_of_isEmpty (univ : Set X)])
  obtain ⟨x₀⟩ := hne_X
  have hcov : (univ : Set X) = ⋃ n : ℕ, closedBall x₀ ((n + 1 : ℕ) : ℝ) := by
    ext y
    simp only [mem_univ, mem_iUnion, mem_closedBall, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist y x₀)
    exact ⟨n, hn.le.trans (by exact_mod_cast Nat.le_succ n)⟩
  have hex : ∃ n : ℕ, 0 < M.reference (closedBall x₀ ((n + 1 : ℕ) : ℝ)) := by
    by_contra! hall
    rw [hcov, measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hall n)] at huniv_pos
    exact lt_irrefl 0 huniv_pos
  obtain ⟨n, hn_pos⟩ := hex
  exact (isDoublingMeasureWith_doublingMeasureConstant M.reference)
    |>.isOpenPosMeasure_of_exists_closedBall_pos
    ⟨x₀, (n + 1 : ℕ), by exact_mod_cast Nat.succ_pos n, hn_pos⟩

/-- If the reference measure of a `TauCeti.MetricMeasureSpace` is globally doubling and nonzero,
then its topological support equals the whole space `Set.univ`. -/
theorem support_eq_univ_of_isDoublingMeasure (M : MetricMeasureSpace X)
    [IsDoublingMeasure M.reference] (hne : M.reference ≠ 0) :
    M.support = Set.univ := by
  have := M.isOpenPosMeasure_reference_of_isDoublingMeasure hne
  rw [M.support_def]
  exact Measure.support_eq_univ

end SupportDichotomy

end TauCeti.MetricMeasureSpace

namespace MeasureTheory

/-! ### 3. Quantitative Relative Ball-Volume Comparison (`thm:mm-volume-comparison`) -/

section VolumeComparison

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {C : ℝ≥0} {μ : Measure X}

/-- Quantitative relative ball-volume comparison across centers and scales: if
`IsDoublingMeasureWith C μ`, `0 ≤ s`, and `(C : ℝ) ≤ 2 ^ s`, then for all `x y : X` and `0 < r ≤ R`,
`μ (closedBall y R) ≤ C * ENNReal.ofReal (((R + dist x y) / r) ^ s) * μ (closedBall x r)`. -/
theorem IsDoublingMeasureWith.measure_closedBall_le_mul_rpow (h : IsDoublingMeasureWith C μ)
    {s : ℝ} (hs : 0 ≤ s) (hCs : (C : ℝ) ≤ (2 : ℝ) ^ s) (x y : X) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    μ (closedBall y R) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (((R + dist x y) / r) ^ s) * μ (closedBall x r) := by
  let ρ : ℝ := R + dist x y
  let q : ℝ := ρ / r
  have hq_ge_one : 1 ≤ q := (one_le_div hr).mpr (hrR.trans (le_add_of_nonneg_right dist_nonneg))
  let n : ℕ := ⌊q⌋₊
  have hn_ne : n ≠ 0 := (Nat.floor_pos.mpr hq_ge_one).ne'
  let m : ℕ := Nat.log 2 n
  have hq_lt : q < (2 : ℝ) ^ (m + 1) :=
    (Nat.lt_floor_add_one q).trans_le
      (by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two n)
  have hρ_le : ρ ≤ (2 : ℝ) ^ (m + 1) * r := ((div_lt_iff₀ hr).mp hq_lt).le
  have hsub_y : closedBall y R ⊆ closedBall x ρ := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ ≤ R + dist x y := by rw [dist_comm y x]; linarith
  have h2m_le_q : (2 : ℝ) ^ m ≤ q :=
    (by exact_mod_cast Nat.pow_log_le_self 2 hn_ne : (2 : ℝ) ^ m ≤ n).trans
      (Nat.floor_le (zero_le_one.trans hq_ge_one))
  have hCm_le : ((C : ℝ) ^ m) ≤ q ^ s := calc
    (C : ℝ) ^ m ≤ ((2 : ℝ) ^ s) ^ m := pow_le_pow_left₀ C.coe_nonneg hCs m
    _ = ((2 : ℝ) ^ m) ^ s := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ s) m, ← Real.rpow_mul zero_le_two,
        mul_comm s (m : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
    _ ≤ q ^ s := Real.rpow_le_rpow (by positivity) h2m_le_q hs
  have hC_factor : ((C : ℝ≥0∞) ^ (m + 1)) ≤ (C : ℝ≥0∞) * ENNReal.ofReal (q ^ s) := by
    have hpow_eq : ((C : ℝ≥0∞) ^ m) = ENNReal.ofReal ((C : ℝ) ^ m) := by
      rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
    rw [pow_succ', hpow_eq]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hCm_le) (C : ℝ≥0∞)
  calc μ (closedBall y R)
    _ ≤ μ (closedBall x ρ) := measure_mono hsub_y
    _ ≤ μ (closedBall x ((2 : ℝ) ^ (m + 1) * r)) :=
      measure_mono (closedBall_subset_closedBall hρ_le)
    _ ≤ (C : ℝ≥0∞) ^ (m + 1) * μ (closedBall x r) :=
      h.measure_closedBall_two_pow_mul_le (m + 1) x hr
    _ ≤ ((C : ℝ≥0∞) * ENNReal.ofReal (q ^ s)) * μ (closedBall x r) :=
      mul_le_mul_left hC_factor _

/-- Nearby-center specialization of relative ball-volume comparison: when `dist x y ≤ R` and
`0 < r ≤ R`, `μ (closedBall y R) ≤ C * ENNReal.ofReal ((2 * R / r) ^ s) * μ (closedBall x r)`. -/
theorem IsDoublingMeasureWith.measure_closedBall_le_mul_two_mul_rpow
    (h : IsDoublingMeasureWith C μ) {s : ℝ} (hs : 0 ≤ s) (hCs : (C : ℝ) ≤ (2 : ℝ) ^ s)
    {x y : X} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hxy : dist x y ≤ R) :
    μ (closedBall y R) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal ((2 * R / r) ^ s) * μ (closedBall x r) := by
  have hrpow : ((R + dist x y) / r) ^ s ≤ (2 * R / r) ^ s :=
    Real.rpow_le_rpow (div_nonneg (by linarith [hr.le, hrR, @dist_nonneg _ _ x y]) hr.le)
      (div_le_div_of_nonneg_right (by linarith) hr.le) hs
  exact (h.measure_closedBall_le_mul_rpow hs hCs x y hr hrR).trans <|
    mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hrpow) _) _

/-- Helper: when `1 ≤ C`, the logarithmic exponent `s = Real.log C / Real.log 2` satisfies
`0 ≤ s` and `(C : ℝ) ≤ 2 ^ s`. -/
private lemma log_div_log_two_nonneg_and_le_rpow (hC : 1 ≤ C) :
    0 ≤ Real.log C / Real.log 2 ∧ (C : ℝ) ≤ (2 : ℝ) ^ (Real.log C / Real.log 2) := by
  have hC_real : (1 : ℝ) ≤ C := by exact_mod_cast hC
  refine ⟨div_nonneg (Real.log_nonneg hC_real) (Real.log_nonneg one_le_two), ?_⟩
  rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (zero_lt_one.trans_le hC_real)]

/-- Logarithmic-exponent specialization of relative ball-volume comparison: when `1 ≤ C`, taking
`s = Real.log C / Real.log 2` yields `μ (closedBall y R)` bounded by
`C * ENNReal.ofReal (((R + dist x y) / r) ^ (Real.log C / Real.log 2)) * μ (closedBall x r)`. -/
theorem IsDoublingMeasureWith.measure_closedBall_le_mul_rpow_log (h : IsDoublingMeasureWith C μ)
    (hC : 1 ≤ C) (x y : X) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    μ (closedBall y R) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal (((R + dist x y) / r) ^ (Real.log C / Real.log 2)) *
        μ (closedBall x r) := by
  obtain ⟨hs, h2s⟩ := log_div_log_two_nonneg_and_le_rpow hC
  exact h.measure_closedBall_le_mul_rpow hs h2s x y hr hrR

end VolumeComparison

end MeasureTheory

/-! ### 4. Universal Hausdorff–Assouad Bound and Coifman–Weiss Theorem (`thm:mm-coifman-weiss`) -/

namespace Metric

/-- Extract an explicit finite closed-ball cover from a finite `ℝ≥0` bound on
`Metric.externalCoveringNumber`. -/
private lemma exists_finset_cover_of_externalCoveringNumber_le {X : Type*} [PseudoMetricSpace X]
    {r B_bound : ℝ≥0} {B : Set X}
    (h : (externalCoveringNumber r B : ℝ≥0∞) ≤ B_bound) :
    ∃ F : Finset X, (F.card : ℝ≥0) ≤ B_bound ∧ B ⊆ ⋃ y ∈ F, closedBall y r := by
  have hlt : externalCoveringNumber r B < ⊤ :=
    ENat.toENNReal_lt.mp (h.trans_lt ENNReal.coe_lt_top)
  rw [externalCoveringNumber, iInf_lt_iff] at hlt
  obtain ⟨C₀, hlt₀⟩ := hlt
  rw [iInf_lt_iff] at hlt₀
  have : Nonempty {C : Set X // IsCover r B C} := ⟨⟨C₀, hlt₀.1⟩⟩
  obtain ⟨⟨C, hcov⟩, hC_eq⟩ := ENat.exists_eq_iInf
    (fun C : {C : Set X // IsCover r B C} ↦ C.val.encard)
  have hencard_eq : C.encard = externalCoveringNumber r B := by
    rw [hC_eq, externalCoveringNumber, iInf_subtype]
  have hC_fin : C.Finite := Set.encard_lt_top_iff.mp <|
    ENat.toENNReal_lt.mp (hencard_eq ▸ h.trans_lt ENNReal.coe_lt_top)
  refine ⟨hC_fin.toFinset, ENNReal.coe_le_coe.mp ?_, ?_⟩
  · calc ((hC_fin.toFinset.card : ℝ≥0) : ℝ≥0∞)
      _ = (C.encard : ℝ≥0∞) := by
        rw [hC_fin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ENNReal.coe_natCast]
      _ = (externalCoveringNumber r B : ℝ≥0∞) := by rw [hencard_eq]
      _ ≤ B_bound := h
  · rw [isCover_iff_subset_iUnion_closedBall] at hcov
    simpa using hcov

/-- Universal dimension inequality: for every subset `A` of a metric space `X`, its Hausdorff
dimension is bounded above by its Assouad dimension (`dimH A ≤ Metric.assouadDim A`). -/
theorem dimH_le_assouadDim {X : Type*} [MetricSpace X] (A : Set X) :
    dimH A ≤ assouadDim A := by
  borelize X
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun (b : ℝ≥0∞) hb ↦ ?_
    obtain ⟨t, hst, htb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    have hst_real : (s : ℝ) < (t : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp hst
    have hcov_union : A = ⋃ m : ℕ, (A ∩ closedBall x₀ ((m + 1 : ℕ) : ℝ)) := by
      ext z
      simp only [mem_iUnion, mem_inter_iff, mem_closedBall]
      refine ⟨fun hz ↦ ?_, fun ⟨_, hz, _⟩ ↦ hz⟩
      obtain ⟨m, hm⟩ := exists_nat_gt (dist z x₀)
      exact ⟨m, hz, hm.le.trans (by exact_mod_cast Nat.le_succ m)⟩
    refine (?_ : dimH A ≤ t).trans_lt htb
    rw [hcov_union, dimH_iUnion]
    refine iSup_le fun m ↦ dimH_le_of_hausdorffMeasure_ne_top ?_
    have hzero : μH[(t : ℝ)] (A ∩ closedBall x₀ ((m + 1 : ℕ) : ℝ)) ≤ 0 := by
      refine TauCeti.hausdorffMeasure_le_of_forall_exists_closedBall_cover
        fun δ hδ ε hε ↦ ?_
      let R : ℝ≥0 := (m + 1 : ℕ)
      have hR_pos : 0 < R := Nat.cast_pos.mpr (Nat.succ_pos m)
      have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
      have htend_enn : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((C : ℝ) * (2 * (R : ℝ)) ^ (t : ℝ) *
          (((k : ℝ) + 1) ^ (-((t : ℝ) - s))))) atTop (𝓝 0) := by
        have htend_real : Tendsto (fun k : ℕ ↦ (C : ℝ) * (2 * (R : ℝ)) ^ (t : ℝ) *
            (((k : ℝ) + 1) ^ (-((t : ℝ) - s)))) atTop (𝓝 0) := by
          simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hst_real)).comp h1).const_mul _
        simpa using ENNReal.tendsto_ofReal htend_real
      have hev1 := htend_enn.eventually (gt_mem_nhds hε)
      have hev2 : ∀ᶠ k : ℕ in atTop, (R : ℝ) / ((k : ℝ) + 1) ≤ δ :=
        ((tendsto_const_nhds.div_atTop h1).eventually (gt_mem_nhds hδ)).mono fun _ hk ↦ hk.le
      obtain ⟨k, hk_ε, hk_δ⟩ := (hev1.and hev2).exists
      let r : ℝ≥0 := R / (k + 1 : ℕ)
      have hr_pos : 0 < r := div_pos hR_pos (Nat.cast_pos.mpr (Nat.succ_pos k))
      have hrR : r ≤ R := div_le_self zero_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
      obtain ⟨F, hF_card, hF_cov⟩ :=
        exists_finset_cover_of_externalCoveringNumber_le (hC hx₀ hr_pos hrR)
      refine ⟨{y : X // y ∈ F}, inferInstance, fun i ↦ i.val, fun _ ↦ (r : ℝ),
        fun _ ↦ by dsimp [r]; push_cast; exact hk_δ, fun z hz ↦ ?_, ?_⟩
      · rcases mem_iUnion₂.mp (hF_cov (by simpa [R] using hz)) with ⟨y, hyF, hzy⟩
        exact mem_iUnion.mpr ⟨⟨y, hyF⟩, hzy⟩
      · calc ∑' _i : {y : X // y ∈ F}, ENNReal.ofReal (2 * (r : ℝ)) ^ (t : ℝ)
          _ = (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * (r : ℝ)) ^ (t : ℝ) := by
            rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal ((C : ℝ) * (2 * (R : ℝ)) ^ (t : ℝ) *
                (((k : ℝ) + 1) ^ (-((t : ℝ) - s)))) := by
            have hRr : (R / r : ℝ≥0) = (k + 1 : ℕ) := by
              dsimp [r]
              ext
              have hR_ne : (R : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hR_pos).ne'
              have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
              push_cast
              field_simp [hR_ne, hk_ne]
            have hcard_real : (F.card : ℝ) ≤ (C : ℝ) * ((k : ℝ) + 1) ^ (s : ℝ) := by
              rw [hRr] at hF_card
              exact_mod_cast hF_card
            have hr_real_pos : (0 : ℝ) < 2 * (r : ℝ) := by
              have : (0 : ℝ) < r := hr_pos
              linarith
            rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hr_real_pos,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg F.card)]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2r : 2 * (r : ℝ) = (2 * (R : ℝ)) * ((k : ℝ) + 1)⁻¹ := by
              dsimp [r]; push_cast; ring
            calc (F.card : ℝ) * (2 * (r : ℝ)) ^ (t : ℝ)
              _ ≤ ((C : ℝ) * ((k : ℝ) + 1) ^ (s : ℝ)) * (2 * (r : ℝ)) ^ (t : ℝ) :=
                mul_le_mul_of_nonneg_right hcard_real (Real.rpow_nonneg hr_real_pos.le _)
              _ = (C : ℝ) * (2 * (R : ℝ)) ^ (t : ℝ) *
                    (((k : ℝ) + 1) ^ (s : ℝ) * (((k : ℝ) + 1)⁻¹) ^ (t : ℝ)) := by
                rw [h2r, Real.mul_rpow (by positivity) (by positivity)]; ring
              _ = (C : ℝ) * (2 * (R : ℝ)) ^ (t : ℝ) *
                    (((k : ℝ) + 1) ^ (-((t : ℝ) - s))) := by
                congr 1
                have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                rw [Real.inv_rpow hk1_pos.le, ← Real.rpow_neg hk1_pos.le, ← Real.rpow_add hk1_pos]
                congr 1; ring
          _ ≤ 0 + ε := by rw [zero_add]; exact hk_ε.le
    exact (nonpos_iff_eq_zero.mp hzero) ▸ ENNReal.zero_ne_top

/-- Isometric invariance of Assouad dimension under the canonical quotient map
`SeparationQuotient.mk : X → SeparationQuotient X` of a pseudometric space `X`. -/
@[simp]
theorem assouadDim_image_separationQuotient_mk {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    assouadDim (SeparationQuotient.mk '' A) = assouadDim A :=
  (Isometry.of_dist_eq (f := SeparationQuotient.mk)
    SeparationQuotient.dist_mk).biLipschitzOnWith.assouadDim_image

/-- Universal Hausdorff–Assouad dimension inequality on a pseudometric space `X`: since
`MeasureTheory.dimH` is defined on `EMetricSpace` carriers and
`SeparationQuotient.mk : X → SeparationQuotient X` preserves all distances and diameters, the
Hausdorff dimension `dimH (SeparationQuotient.mk '' A)` in the metric quotient is bounded above by
`Metric.assouadDim A`. -/
theorem dimH_image_separationQuotient_mk_le_assouadDim {X : Type*} [PseudoMetricSpace X]
    (A : Set X) :
    dimH (SeparationQuotient.mk '' A) ≤ assouadDim A :=
  (dimH_le_assouadDim (SeparationQuotient.mk '' A)).trans_eq
    (assouadDim_image_separationQuotient_mk A)

end Metric

namespace MeasureTheory

section CoifmanWeiss

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {C : ℝ≥0} {μ : Measure X}

/-- Coifman–Weiss quantitative Assouad homogeneity: if `μ` is an opens-measurable measure on `X`
satisfying `IsDoublingMeasureWith C μ`, finite on closed balls of positive radius, and either `X`
is empty or `μ` assigns positive mass to at least one closed ball of positive radius, then for every
`s : ℝ≥0` with `(C : ℝ) ≤ 2 ^ (s : ℝ)`, the whole space `Set.univ : Set X` is
`(C * 5 ^ (s : ℝ), s)`-Assouad homogeneous. -/
theorem IsDoublingMeasureWith.isAssouadHomogeneous_univ (h : IsDoublingMeasureWith C μ)
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) ≠ ∞)
    (hpos : IsEmpty X ∨ ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀))
    {s : ℝ≥0} (hCs : (C : ℝ) ≤ (2 : ℝ) ^ (s : ℝ)) :
    Metric.IsAssouadHomogeneous (C * (5 : ℝ≥0) ^ (s : ℝ)) s (univ : Set X) := by
  rcases hpos with hEmpty | hBallPos
  · exact fun x ↦ hEmpty.elim x
  · intro x _ r R hr hrR
    rw [univ_inter]
    let K : ℝ≥0 := C * (5 : ℝ≥0) ^ (s : ℝ) * (R / r) ^ (s : ℝ)
    have hpack : (packingNumber r (closedBall x R) : ℝ≥0∞) ≤ K := by
      refine TauCeti.packingNumber_le_of_forall_finset_card_le ENNReal.coe_ne_top
        fun F hF_sub hF_sep ↦ ?_
      have hr_real : (0 : ℝ) < r := hr
      have hr2_real : (0 : ℝ) < (r : ℝ) / 2 := half_pos hr_real
      have hR_real : (0 : ℝ) < R := hr.trans_le hrR
      have h32R_pos : (0 : ℝ) < (3 / 2 : ℝ) * R := by positivity
      have hr2_le_32R : (r : ℝ) / 2 ≤ (3 / 2 : ℝ) * R := by
        have : (r : ℝ) ≤ R := hrR; linarith
      have hdisj : (F : Set X).PairwiseDisjoint (fun y ↦ closedBall y ((r : ℝ) / 2)) :=
        fun y hy z hz hyz ↦ disjoint_left.mpr fun w hwy hwz ↦ by
          have hed : (r : ℝ≥0∞) < edist y z := hF_sep hy hz hyz
          rw [eDist_nnDist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnDist] at hed
          rw [mem_closedBall] at hwy hwz
          linarith [dist_triangle_left y z w]
      have hsub_union :
          (⋃ y ∈ F, closedBall y ((r : ℝ) / 2)) ⊆ closedBall x ((3 / 2 : ℝ) * R) :=
        iUnion₂_subset fun y hy w hw ↦ by
          have hyx : dist y x ≤ R := mem_closedBall.mp (hF_sub hy)
          have hwy : dist w y ≤ (r : ℝ) / 2 := mem_closedBall.mp hw
          have hrR' : (r : ℝ) ≤ R := hrR
          rw [mem_closedBall]
          linarith [dist_triangle w y x]
      have hvol_each : ∀ y ∈ F,
          μ (closedBall x ((3 / 2 : ℝ) * R)) ≤
            (K : ℝ≥0∞) * μ (closedBall y ((r : ℝ) / 2)) := by
        intro y hy
        have hyx : dist y x ≤ R := mem_closedBall.mp (hF_sub hy)
        have hratio_le : (((3 / 2 : ℝ) * R + dist y x) / ((r : ℝ) / 2)) ≤ 5 * ((R : ℝ) / r) := by
          rw [div_le_iff₀ hr2_real]
          calc (3 / 2 : ℝ) * R + dist y x ≤ (5 / 2 : ℝ) * R := by linarith
            _ = 5 * ((R : ℝ) / r) * ((r : ℝ) / 2) := by field_simp [hr_real.ne']
        have hrpow_le := Real.rpow_le_rpow (by positivity) hratio_le s.coe_nonneg
        have hK_coe :
            (C : ℝ≥0∞) * ENNReal.ofReal (((5 : ℝ) * ((R : ℝ) / r)) ^ (s : ℝ)) = K := by
          dsimp [K]
          have h5Rr : ENNReal.ofReal (((5 : ℝ) * ((R : ℝ) / r)) ^ (s : ℝ)) =
              (((5 : ℝ≥0) ^ (s : ℝ) * (R / r) ^ (s : ℝ) : ℝ≥0) : ℝ≥0∞) := by
            rw [← NNReal.mul_rpow, ← ENNReal.ofReal_coe_nnreal]; push_cast; rfl
          rw [h5Rr]; push_cast; ring
        calc μ (closedBall x ((3 / 2 : ℝ) * R))
          _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal
                ((((3 / 2 : ℝ) * R + dist y x) / ((r : ℝ) / 2)) ^ (s : ℝ)) *
                μ (closedBall y ((r : ℝ) / 2)) :=
            h.measure_closedBall_le_mul_rpow s.coe_nonneg hCs y x hr2_real hr2_le_32R
          _ ≤ ((C : ℝ≥0∞) * ENNReal.ofReal (((5 : ℝ) * ((R : ℝ) / r)) ^ (s : ℝ))) *
                μ (closedBall y ((r : ℝ) / 2)) :=
            mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hrpow_le) _) _
          _ = (K : ℝ≥0∞) * μ (closedBall y ((r : ℝ) / 2)) := by rw [hK_coe]
      have hM_pos : 0 < μ (closedBall x ((3 / 2 : ℝ) * R)) :=
        h.measure_closedBall_pos hBallPos x h32R_pos
      have hmul_M : (F.card : ℝ≥0∞) * μ (closedBall x ((3 / 2 : ℝ) * R)) ≤
          (K : ℝ≥0∞) * μ (closedBall x ((3 / 2 : ℝ) * R)) := calc
        (F.card : ℝ≥0∞) * μ (closedBall x ((3 / 2 : ℝ) * R))
          = ∑ _y ∈ F, μ (closedBall x ((3 / 2 : ℝ) * R)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ F, (K : ℝ≥0∞) * μ (closedBall y ((r : ℝ) / 2)) := Finset.sum_le_sum hvol_each
        _ = (K : ℝ≥0∞) * μ (⋃ y ∈ F, closedBall y ((r : ℝ) / 2)) := by
          rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall]
        _ ≤ (K : ℝ≥0∞) * μ (closedBall x ((3 / 2 : ℝ) * R)) :=
          mul_le_mul_right (measure_mono hsub_union) _
      exact (ENNReal.mul_le_mul_iff_left hM_pos.ne' (hfin x h32R_pos)).mp hmul_M
    exact (ENat.toENNReal_mono ((externalCoveringNumber_le_coveringNumber r _).trans
      (coveringNumber_le_packingNumber r _))).trans hpack

/-- Coifman–Weiss metric doubling theorem: if `μ` is an opens-measurable globally doubling measure
on `X` that is finite on closed balls of positive radius, and either `X` is empty or `μ` assigns
positive mass to at least one closed ball of positive radius, then `X` is metric doubling
(`Metric.IsDoubling X`). -/
theorem IsDoublingMeasureWith.isDoubling (h : IsDoublingMeasureWith C μ)
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) ≠ ∞)
    (hpos : IsEmpty X ∨ ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀)) :
    Metric.IsDoubling X := by
  let C₁ : ℝ≥0 := max C 1
  obtain ⟨hs, h2s⟩ := log_div_log_two_nonneg_and_le_rpow (le_max_right C 1)
  let s : ℝ≥0 := Real.toNNReal (Real.log C₁ / Real.log 2)
  have hCs : (C₁ : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) := by rwa [Real.coe_toNNReal _ hs]
  have hass := (h.mono (le_max_left C 1)).isAssouadHomogeneous_univ hfin hpos hCs
  exact Metric.isDoubling_iff_assouadDim_univ_lt_top.mpr
    (lt_of_le_of_lt (Metric.assouadDim_le_of_isAssouadHomogeneous hass) ENNReal.coe_lt_top)

/-- Global Assouad dimension bound from measure doubling: under the Coifman–Weiss hypotheses, every
`s : ℝ≥0` with `(C : ℝ) ≤ 2 ^ (s : ℝ)` satisfies `Metric.assouadDim (Set.univ : Set X) ≤ s`. -/
theorem IsDoublingMeasureWith.assouadDim_univ_le (h : IsDoublingMeasureWith C μ)
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) ≠ ∞)
    (hpos : IsEmpty X ∨ ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀))
    {s : ℝ≥0} (hCs : (C : ℝ) ≤ (2 : ℝ) ^ (s : ℝ)) :
    Metric.assouadDim (univ : Set X) ≤ s :=
  Metric.assouadDim_le_of_isAssouadHomogeneous (h.isAssouadHomogeneous_univ hfin hpos hCs)

/-- Logarithmic Assouad dimension bound from measure doubling: when `1 ≤ C`,
`Metric.assouadDim (Set.univ : Set X) ≤ ENNReal.ofReal (Real.log C / Real.log 2)`. -/
theorem IsDoublingMeasureWith.assouadDim_univ_le_log (h : IsDoublingMeasureWith C μ)
    (hC : 1 ≤ C) (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) ≠ ∞)
    (hpos : IsEmpty X ∨ ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀)) :
    Metric.assouadDim (univ : Set X) ≤ ENNReal.ofReal (Real.log C / Real.log 2) := by
  obtain ⟨hs, h2s⟩ := log_div_log_two_nonneg_and_le_rpow hC
  let s : ℝ≥0 := Real.toNNReal (Real.log C / Real.log 2)
  have hCs : (C : ℝ) ≤ (2 : ℝ) ^ (s : ℝ) := by rwa [Real.coe_toNNReal _ hs]
  exact h.assouadDim_univ_le hfin hpos hCs

/-- Global Hausdorff dimension bound from measure doubling on a metric space: under the
Coifman–Weiss hypotheses, `dimH (Set.univ : Set Y) ≤ s` whenever `(C : ℝ) ≤ 2 ^ (s : ℝ)`. -/
theorem IsDoublingMeasureWith.dimH_univ_le {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} (h : IsDoublingMeasureWith C ν)
    (hfin : ∀ (x : Y) {r : ℝ}, 0 < r → ν (closedBall x r) ≠ ∞)
    (hpos : IsEmpty Y ∨ ∃ (x₀ : Y) (r₀ : ℝ), 0 < r₀ ∧ 0 < ν (closedBall x₀ r₀))
    {s : ℝ≥0} (hCs : (C : ℝ) ≤ (2 : ℝ) ^ (s : ℝ)) :
    dimH (univ : Set Y) ≤ s :=
  (Metric.dimH_le_assouadDim univ).trans (h.assouadDim_univ_le hfin hpos hCs)

/-- Logarithmic Hausdorff dimension bound from measure doubling on a metric space: when `1 ≤ C`,
`dimH (Set.univ : Set Y) ≤ ENNReal.ofReal (Real.log C / Real.log 2)`. -/
theorem IsDoublingMeasureWith.dimH_univ_le_log {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} (h : IsDoublingMeasureWith C ν) (hC : 1 ≤ C)
    (hfin : ∀ (x : Y) {r : ℝ}, 0 < r → ν (closedBall x r) ≠ ∞)
    (hpos : IsEmpty Y ∨ ∃ (x₀ : Y) (r₀ : ℝ), 0 < r₀ ∧ 0 < ν (closedBall x₀ r₀)) :
    dimH (univ : Set Y) ≤ ENNReal.ofReal (Real.log C / Real.log 2) :=
  (Metric.dimH_le_assouadDim univ).trans (h.assouadDim_univ_le_log hC hfin hpos)

/-- Global Hausdorff dimension bound from measure doubling on a general pseudometric space `X` (via
its metric quotient `SeparationQuotient X`): under the Coifman–Weiss hypotheses,
`dimH (Set.univ : Set (SeparationQuotient X)) ≤ s` whenever `(C : ℝ) ≤ 2 ^ (s : ℝ)`. -/
theorem IsDoublingMeasureWith.dimH_separationQuotient_univ_le (h : IsDoublingMeasureWith C μ)
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) ≠ ∞)
    (hpos : IsEmpty X ∨ ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀))
    {s : ℝ≥0} (hCs : (C : ℝ) ≤ (2 : ℝ) ^ (s : ℝ)) :
    dimH (univ : Set (SeparationQuotient X)) ≤ s := by
  rw [← SeparationQuotient.surjective_mk.range_eq, ← image_univ]
  exact (Metric.dimH_image_separationQuotient_mk_le_assouadDim univ).trans
    (h.assouadDim_univ_le hfin hpos hCs)

/-- Logarithmic Hausdorff dimension bound from measure doubling on a general pseudometric space `X`
(via `SeparationQuotient X`): when `1 ≤ C`,
`dimH (Set.univ : Set (SeparationQuotient X)) ≤ ENNReal.ofReal (Real.log C / Real.log 2)`. -/
theorem IsDoublingMeasureWith.dimH_separationQuotient_univ_le_log (h : IsDoublingMeasureWith C μ)
    (hC : 1 ≤ C) (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) ≠ ∞)
    (hpos : IsEmpty X ∨ ∃ (x₀ : X) (r₀ : ℝ), 0 < r₀ ∧ 0 < μ (closedBall x₀ r₀)) :
    dimH (univ : Set (SeparationQuotient X)) ≤ ENNReal.ofReal (Real.log C / Real.log 2) := by
  rw [← SeparationQuotient.surjective_mk.range_eq, ← image_univ]
  exact (Metric.dimH_image_separationQuotient_mk_le_assouadDim univ).trans
    (h.assouadDim_univ_le_log hC hfin hpos)

end CoifmanWeiss

/-! ### 5. Connected Reverse Doubling (`prop:mm-reverse-doubling`) -/

section ReverseDoublingHelpers

/-- In a connected pseudometric space, if `(ball x (3 * r))ᶜ` is nonempty (`0 < r`), then the
sphere `{y : X | dist y x = 2 * r}` is nonempty. -/
private lemma exists_dist_eq_two_mul_of_compl_ball_nonempty {X : Type*} [PseudoMetricSpace X]
    [ConnectedSpace X] (x : X) {r : ℝ} (hr : 0 < r) (hne : (ball x (3 * r))ᶜ.Nonempty) :
    ∃ y : X, dist y x = 2 * r := by
  obtain ⟨z, hz⟩ := hne
  rw [mem_compl_iff, mem_ball, not_lt] at hz
  have hconn : OrdConnected ((fun w : X ↦ dist w x) '' univ) :=
    (isPreconnected_univ.image _ (continuous_id.dist continuous_const).continuousOn).ordConnected
  have h2r : 2 * r ∈ Icc (0 : ℝ) (dist z x) := ⟨by linarith, by linarith⟩
  rcases hconn.out ⟨x, mem_univ x, dist_self x⟩ ⟨z, mem_univ z, rfl⟩ h2r with ⟨y, -, hy⟩
  exact ⟨y, hy⟩

/-- If `ENNReal.ofReal (6 * r) < ediam (Set.univ : Set X)`, then `(ball x (3 * r))ᶜ` is nonempty. -/
private lemma compl_ball_three_mul_nonempty_of_lt_ediam {X : Type*} [PseudoMetricSpace X]
    (x : X) {r : ℝ} (hdiam : ENNReal.ofReal (6 * r) < ediam (univ : Set X)) :
    (ball x (3 * r))ᶜ.Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h_empty
  refine (not_lt_of_ge (ediam_le_of_forall_dist_le fun u _ v _ ↦ ?_)) hdiam
  have hu : dist u x < 3 * r := mem_ball.mp (h_empty ▸ mem_univ u)
  have hv : dist v x < 3 * r := mem_ball.mp (h_empty ▸ mem_univ v)
  linarith [dist_triangle_right u v x]

end ReverseDoublingHelpers

section AnnularReverseDoubling

variable {X : Type*} [PseudoMetricSpace X] [ConnectedSpace X] [MeasurableSpace X]
  {C : ℝ≥0} {μ : Measure X}

/-- Annular reverse doubling on a connected pseudometric space: if `IsDoublingMeasureWith C μ` and
`[μ.IsOpenPosMeasure]`, then for every `x : X` and `0 < r` with `(ball x (3 * r))ᶜ.Nonempty`,
`((C : ℝ≥0∞) ^ 3)⁻¹ * μ (closedBall x r) ≤ μ (closedBall x (3 * r) \ closedBall x r)`. -/
theorem IsDoublingMeasureWith.mul_measure_closedBall_le_diff_of_compl_nonempty
    (h : IsDoublingMeasureWith C μ) [μ.IsOpenPosMeasure] (x : X) {r : ℝ} (hr : 0 < r)
    (hne : (ball x (3 * r))ᶜ.Nonempty) :
    ((C : ℝ≥0∞) ^ 3)⁻¹ * μ (closedBall x r) ≤ μ (closedBall x (3 * r) \ closedBall x r) := by
  obtain ⟨y, hyx⟩ := exists_dist_eq_two_mul_of_compl_ball_nonempty x hr hne
  have hball_pos : 0 < μ (ball y r) := isOpen_ball.measure_pos μ (nonempty_ball.mpr hr)
  have hC_pos : 0 < C := h.pos_of_exists_closedBall_pos
    ⟨y, r, hr, hball_pos.trans_le (measure_mono ball_subset_closedBall)⟩
  have hsub_ann : ball y r ⊆ closedBall x (3 * r) \ closedBall x r := fun w hw ↦ by
    rw [mem_ball] at hw
    refine ⟨mem_closedBall.mpr (by linarith [dist_triangle w y x]), ?_⟩
    rw [mem_closedBall, not_le]
    have htri := dist_triangle y w x
    rw [dist_comm y w] at htri
    linarith
  have hsub_four : closedBall x r ⊆ closedBall y (4 * r) := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    have htri := dist_triangle z x y
    rw [dist_comm x y] at htri
    linarith
  have hC3_ne_zero : (C : ℝ≥0∞) ^ 3 ≠ 0 := pow_ne_zero 3 (ENNReal.coe_ne_zero.mpr hC_pos.ne')
  have hC3_ne_top : (C : ℝ≥0∞) ^ 3 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hbound : μ (closedBall x r) ≤ (C : ℝ≥0∞) ^ 3 * μ (closedBall x (3 * r) \ closedBall x r) :=
    (measure_mono hsub_four).trans <|
      (h.measure_closedBall_four_mul_le_ball y hr).trans
        (mul_le_mul_right (measure_mono hsub_ann) _)
  calc ((C : ℝ≥0∞) ^ 3)⁻¹ * μ (closedBall x r)
    _ ≤ ((C : ℝ≥0∞) ^ 3)⁻¹ * ((C : ℝ≥0∞) ^ 3 * μ (closedBall x (3 * r) \ closedBall x r)) :=
      mul_le_mul_right hbound _
    _ = (((C : ℝ≥0∞) ^ 3)⁻¹ * (C : ℝ≥0∞) ^ 3) * μ (closedBall x (3 * r) \ closedBall x r) :=
      (mul_assoc _ _ _).symm
    _ = μ (closedBall x (3 * r) \ closedBall x r) := by
      rw [ENNReal.inv_mul_cancel hC3_ne_zero hC3_ne_top, one_mul]

/-- Annular reverse doubling at scales below one-sixth of the diameter: when
`ENNReal.ofReal (6 * r) < ediam (Set.univ : Set X)`,
`((C : ℝ≥0∞) ^ 3)⁻¹ * μ (closedBall x r) ≤ μ (closedBall x (3 * r) \ closedBall x r)`. -/
theorem IsDoublingMeasureWith.mul_measure_closedBall_le_diff_of_lt_ediam
    (h : IsDoublingMeasureWith C μ) [μ.IsOpenPosMeasure] (x : X) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal (6 * r) < ediam (univ : Set X)) :
    ((C : ℝ≥0∞) ^ 3)⁻¹ * μ (closedBall x r) ≤ μ (closedBall x (3 * r) \ closedBall x r) :=
  h.mul_measure_closedBall_le_diff_of_compl_nonempty x hr
    (compl_ball_three_mul_nonempty_of_lt_ediam x hdiam)

end AnnularReverseDoubling

section BallReverseDoubling

variable {X : Type*} [PseudoMetricSpace X] [ConnectedSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {C : ℝ≥0} {μ : Measure X}

/-- Ball reverse doubling on a connected pseudometric space: if `IsDoublingMeasureWith C μ` and
`[μ.IsOpenPosMeasure]`, then for every `x : X` and `0 < r` with `(ball x (3 * r))ᶜ.Nonempty`,
`(1 + ((C : ℝ≥0∞) ^ 3)⁻¹) * μ (closedBall x r) ≤ μ (closedBall x (3 * r))`. -/
theorem IsDoublingMeasureWith.one_add_inv_pow_mul_closedBall_le_of_compl_nonempty
    (h : IsDoublingMeasureWith C μ) [μ.IsOpenPosMeasure] (x : X) {r : ℝ} (hr : 0 < r)
    (hne : (ball x (3 * r))ᶜ.Nonempty) :
    (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) * μ (closedBall x r) ≤ μ (closedBall x (3 * r)) := by
  have hann := h.mul_measure_closedBall_le_diff_of_compl_nonempty x hr hne
  have hsub : closedBall x r ⊆ closedBall x (3 * r) := closedBall_subset_closedBall (by linarith)
  calc (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) * μ (closedBall x r)
    _ = μ (closedBall x r) + ((C : ℝ≥0∞) ^ 3)⁻¹ * μ (closedBall x r) := by rw [add_mul, one_mul]
    _ ≤ μ (closedBall x r) + μ (closedBall x (3 * r) \ closedBall x r) := add_le_add le_rfl hann
    _ = μ (closedBall x r ∪ (closedBall x (3 * r) \ closedBall x r)) :=
      (measure_union disjoint_sdiff_self_right
        (measurableSet_closedBall.diff measurableSet_closedBall)).symm
    _ = μ (closedBall x (3 * r)) := by rw [Set.union_sdiff_cancel hsub]

/-- Ball reverse doubling at scales below one-sixth of the diameter: when
`ENNReal.ofReal (6 * r) < ediam (Set.univ : Set X)`,
`(1 + ((C : ℝ≥0∞) ^ 3)⁻¹) * μ (closedBall x r) ≤ μ (closedBall x (3 * r))`. -/
theorem IsDoublingMeasureWith.one_add_inv_pow_mul_closedBall_le_of_lt_ediam
    (h : IsDoublingMeasureWith C μ) [μ.IsOpenPosMeasure] (x : X) {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal (6 * r) < ediam (univ : Set X)) :
    (1 + ((C : ℝ≥0∞) ^ 3)⁻¹) * μ (closedBall x r) ≤ μ (closedBall x (3 * r)) :=
  h.one_add_inv_pow_mul_closedBall_le_of_compl_nonempty x hr
    (compl_ball_three_mul_nonempty_of_lt_ediam x hdiam)

end BallReverseDoubling

/-! ### 6. Nontrivial Positive and Negative Witnesses (`ex:mm-doubling-witnesses`) -/

section Witnesses

/-- One-dimensional Lebesgue measure `volume : Measure ℝ` is globally doubling with constant `2`. -/
theorem isDoublingMeasureWith_two_volume_real :
    IsDoublingMeasureWith 2 (volume : Measure ℝ) := by
  intro x r _
  rw [Real.volume_closedBall, Real.volume_closedBall, ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat]
  exact le_of_eq (by simp)

/-- One-dimensional Lebesgue measure `volume : Measure ℝ` is a globally doubling measure. -/
instance _root_.Real.instIsDoublingMeasureVolume : IsDoublingMeasure (volume : Measure ℝ) :=
  isDoublingMeasureWith_two_volume_real.isDoublingMeasure

/-- No Dirac point mass `Measure.dirac x₀` on `ℝ` is globally doubling with any constant `C : ℝ≥0`.
-/
theorem not_isDoublingMeasureWith_dirac_real (x₀ : ℝ) (C : ℝ≥0) :
    ¬ IsDoublingMeasureWith C (Measure.dirac x₀) := by
  intro hDoub
  have hstep := hDoub (x₀ + 2) (by norm_num : (0 : ℝ) < 3 / 2)
  have hmem_two : x₀ ∈ closedBall (x₀ + 2) (2 * (3 / 2 : ℝ)) := by
    rw [Real.closedBall_eq_Icc]; exact ⟨by linarith, by linarith⟩
  have hnot_mem : x₀ ∉ closedBall (x₀ + 2) (3 / 2 : ℝ) := by
    rw [Real.closedBall_eq_Icc, mem_Icc, not_and_or]; left; linarith
  rw [Measure.dirac_apply' _ measurableSet_closedBall,
    Measure.dirac_apply' _ measurableSet_closedBall,
    indicator_of_mem hmem_two, indicator_of_notMem hnot_mem, Pi.one_apply, mul_zero] at hstep
  exact zero_lt_one.not_ge hstep

/-- No Dirac point mass `Measure.dirac x₀` on `ℝ` is globally doubling. -/
theorem not_isDoublingMeasure_dirac_real (x₀ : ℝ) :
    ¬ IsDoublingMeasure (Measure.dirac x₀) := by
  rw [isDoublingMeasure_iff]
  rintro ⟨C, hC⟩
  exact not_isDoublingMeasureWith_dirac_real x₀ C hC

/-- Nontrivial positive witness: there exists a globally doubling measure on `ℝ` (`volume`). -/
theorem exists_isDoublingMeasure_real : ∃ μ : Measure ℝ, IsDoublingMeasure μ :=
  ⟨volume, inferInstance⟩

/-- Nontrivial negative witness: there exists a nonzero Borel probability measure on `ℝ` that is not
globally doubling (`Measure.dirac 0`). -/
theorem exists_not_isDoublingMeasure_real : ∃ μ : Measure ℝ, ¬ IsDoublingMeasure μ :=
  ⟨Measure.dirac 0, not_isDoublingMeasure_dirac_real 0⟩

end Witnesses

end MeasureTheory

end
