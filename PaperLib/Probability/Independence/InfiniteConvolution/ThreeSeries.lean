module

public import PaperLib.Probability.Independence.InfiniteConvolution.Basic
public import PaperLib.Probability.Independence.KolmogorovMaximal.Basic

import PaperLib.Probability.Independence.KolmogorovMaximal.ThreeSeries
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation
import Mathlib.Analysis.PSeries

/-!
# Measure Mean, Variance, Closed-Ball Truncation, and the Jessen–Wintner Three-Series Theorem

Measure-level moment calculus (`measureMean`, `measureVariance`), closed-ball measure truncation
(`truncClosedBallMeasure`), Jessen–Wintner's distribution-level Kolmogorov three-series theorem for
`MeasureTheory.InfiniteConvExists` on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), finite uniform
(`ProbabilityTheory.uniformOn`) bridges, and nontrivial positive, negative, and radius-$0$
sharpness witnesses.

## Main declarations

* `measureMean`, `measureVariance`, `measureVariance_eq_integral_norm_sq_sub`,
  `measureVariance_le_integral_norm_sq`, `measureMean_map_continuousLinearMap`: mean and variance
  of measures on real normed and inner product spaces.
* `memLp_id_uniformOn_finset`, `measureMean_uniformOn_finset`,
  `measureVariance_uniformOn_finset_le_sup`, `measureVariance_uniformOn_finset_le_sq`: moment
  bridges for `ProbabilityTheory.uniformOn` on finite sets.
* `truncClosedBallMeasure`, `truncClosedBallMeasure_apply`, `truncClosedBallMeasure_eq_map`,
  `instIsFiniteMeasureTruncClosedBallMeasure`, `instIsProbabilityMeasureTruncClosedBallMeasure`,
  `memLp_id_truncClosedBallMeasure`, `integral_truncClosedBallMeasure`,
  `measureMean_truncClosedBallMeasure`, `measureVariance_truncClosedBallMeasure`,
  `truncClosedBallMeasure_eq_self_iff`, `truncClosedBallMeasure_uniformOn_finset_eq_self`:
  closed-ball truncated measure and its API.
* `infiniteConvExists_of_measure_threeSeries`, `infiniteConvExists_iff_measure_threeSeries`,
  `infiniteConvExists_iff_exists_measure_threeSeries`,
  `infiniteConvExists_iff_forall_measure_threeSeries`,
  `infiniteConvExists_of_eventually_compl_closedBall_eq_zero`,
  `infiniteConvExists_of_eventually_compl_closedBall_eq_zero_of_sq`: Jessen–Wintner
  distribution-level Kolmogorov three-series theorem and tail-supported corollaries.
* `infiniteConvExists_symTwoPoint_harmonic`, `not_infiniteConvExists_symTwoPoint_const`,
  `not_summable_compl_closedBall_zero_dirac_geometric`,
  `exists_infiniteConvExists_and_not_threeSeries_witness`: positive, negative, and sharpness
  witnesses.
-/

public section
noncomputable section

open ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace Finset

namespace MeasureTheory

/-! ### Mean and Variance of a Measure -/

section MeasureMeanAndVariance

section NormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The vector mean $E(\eta) = \int x\,\mathrm{d}\eta(x)$ on a real normed space $E$. -/
def measureMean (η : Measure E) : E := ∫ x, x ∂η

/-- Unfolding definition of `measureMean`. -/
theorem measureMean_def (η : Measure E) : measureMean η = ∫ x, x ∂η := by rfl

/-- The mean of the zero measure is $0$. -/
@[simp, grind =] theorem measureMean_zero : measureMean (0 : Measure E) = 0 := by
  rw [measureMean_def, integral_zero_measure]

/-- The mean of `Measure.dirac a` equals $a$ in a complete real normed space. -/
@[simp, grind =] theorem measureMean_dirac [MeasurableSingletonClass E] [CompleteSpace E] (a : E) :
    measureMean (Measure.dirac a) = a := by rw [measureMean_def, integral_dirac]

/-- Scaling a measure by $c \in [0, \infty]$ scales its mean by $c_{\mathbb{R}}$. -/
theorem measureMean_smul (c : ℝ≥0∞) (η : Measure E) :
    measureMean (c • η) = c.toReal • measureMean η := integral_smul_measure _ c

/-- Norm bound $\|E(\eta)\| \le \int \|x\|\,\mathrm{d}\eta(x)$ for `measureMean`. -/
theorem norm_measureMean_le_integral_norm (η : Measure E) :
    ‖measureMean η‖ ≤ ∫ x, ‖x‖ ∂η := norm_integral_le_integral_norm id

/-- Continuous linear equivariance of `measureMean` into a second-countable Banach space $F$:
$E(\eta \circ L^{-1}) = L(E(\eta))$ for integrable $\eta$. -/
theorem measureMean_map_continuousLinearMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [OpensMeasurableSpace E] [BorelSpace F] [SecondCountableTopology F]
    [CompleteSpace E] [CompleteSpace F] {η : Measure E} (hη : Integrable id η) (L : E →L[ℝ] F) :
    measureMean (η.map L) = L (measureMean η) := by
  rw [measureMean_def, measureMean_def,
    integral_map (φ := L) (f := fun x ↦ x) L.continuous.measurable.aemeasurable
      continuous_id.aestronglyMeasurable]
  simpa only [id_eq] using L.integral_comp_comm hη

/-- The scalar variance $V(\eta) = \int \|x - E(\eta)\|^2\,\mathrm{d}\eta(x)$ on a normed space. -/
def measureVariance (η : Measure E) : ℝ := ∫ x, ‖x - measureMean η‖ ^ 2 ∂η

/-- Unfolding definition of `measureVariance`. -/
theorem measureVariance_def (η : Measure E) :
    measureVariance η = ∫ x, ‖x - measureMean η‖ ^ 2 ∂η := by rfl

/-- For every measure $\eta$, `measureVariance η` is nonnegative. -/
theorem measureVariance_nonneg (η : Measure E) : 0 ≤ measureVariance η :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- The variance of the zero measure is $0$. -/
@[simp, grind =] theorem measureVariance_zero : measureVariance (0 : Measure E) = 0 := by
  rw [measureVariance_def, integral_zero_measure]

/-- The variance of `Measure.dirac a` is $0$ in a complete real normed space. -/
@[simp, grind =] theorem measureVariance_dirac [MeasurableSingletonClass E] [CompleteSpace E]
    (a : E) : measureVariance (Measure.dirac a) = 0 := by
  rw [measureVariance_def, measureMean_dirac, integral_dirac, sub_self, norm_zero,
    zero_pow two_ne_zero]
end NormedSpace

section InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E]

/-- Second-moment identity on a real Hilbert space:
$V(\eta) = \int \|x\|^2\,\mathrm{d}\eta(x) - \|E(\eta)\|^2$. -/
theorem measureVariance_eq_integral_norm_sq_sub (η : Measure E) [IsProbabilityMeasure η]
    (hη : MemLp id 2 η) : measureVariance η = (∫ x, ‖x‖ ^ 2 ∂η) - ‖measureMean η‖ ^ 2 := by
  set m : E := measureMean η
  have h_int : Integrable id η := hη.integrable one_le_two
  have h_sq : Integrable (fun x ↦ ‖x‖ ^ 2) η := hη.integrable_norm_pow (by norm_num)
  have h_two_inner : Integrable (fun x ↦ 2 * ⟪m, x⟫) η :=
    ((innerSL ℝ m).integrable_comp h_int).const_mul 2
  have h_inner_eq : ∫ x, ⟪m, x⟫ ∂η = ‖m‖ ^ 2 := by
    have hcomm := (innerSL ℝ m).integral_comp_comm h_int
    simp only [innerSL_apply_apply, id_eq] at hcomm
    rw [hcomm, ← measureMean_def]; exact real_inner_self_eq_norm_sq m
  have h_expand : (fun x : E ↦ ‖x - m‖ ^ 2) = fun x ↦ (‖x‖ ^ 2 - 2 * ⟪m, x⟫) + ‖m‖ ^ 2 := by
    ext x; rw [norm_sub_sq_real, real_inner_comm]
  have h_diff : Integrable (fun x ↦ ‖x‖ ^ 2 - 2 * ⟪m, x⟫) η := h_sq.sub h_two_inner
  rw [measureVariance_def, h_expand, integral_add h_diff (integrable_const (‖m‖ ^ 2)),
    integral_sub h_sq h_two_inner, integral_const_mul, h_inner_eq, integral_const]
  simp only [probReal_univ, one_smul]; ring

/-- Second-moment upper bound $V(\eta) \le \int \|x\|^2\,\mathrm{d}\eta(x)$ on a Hilbert space. -/
theorem measureVariance_le_integral_norm_sq (η : Measure E) [IsProbabilityMeasure η]
    (hη : MemLp id 2 η) : measureVariance η ≤ ∫ x, ‖x‖ ^ 2 ∂η := by
  rw [measureVariance_eq_integral_norm_sq_sub η hη]; linarith [sq_nonneg ‖measureMean η‖]
end InnerProductSpace

section UniformOnBridges

/-- The identity map lies in $\mathcal{L}^p$ against `uniformOn A` for any finite set $A$. -/
theorem memLp_id_uniformOn_finset {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (A : Finset E) (p : ℝ≥0∞) :
    MemLp id p (uniformOn (A : Set E)) := memLp_uniformOn_finset A id p

/-- Mean formula $E(\mathrm{uniformOn}\; A) = (\# A)^{-1} \sum_{a \in A} a$ on a Banach space. -/
theorem measureMean_uniformOn_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [MeasurableSingletonClass E] (A : Finset E) :
    measureMean (uniformOn (A : Set E)) = (#A : ℝ)⁻¹ • ∑ a ∈ A, a :=
  Finset.integral_uniformOn_finset A id

/-- For a nonempty finite subset $A$ of a real Hilbert space,
$V(\mathrm{uniformOn}\; A) \le \max_{a \in A} \|a\|^2$. -/
theorem measureVariance_uniformOn_finset_le_sup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {A : Finset E} (hA : A.Nonempty) :
    measureVariance (uniformOn (A : Set E)) ≤ A.sup' hA fun a ↦ ‖a‖ ^ 2 := by
  have := isProbabilityMeasure_uniformOn_finset hA
  refine (measureVariance_le_integral_norm_sq _ (memLp_id_uniformOn_finset A 2)).trans ?_
  rw [Finset.integral_uniformOn_finset A (fun a : E ↦ ‖a‖ ^ 2), smul_eq_mul,
    inv_mul_le_iff₀ (Nat.cast_pos.mpr hA.card_pos)]
  calc ∑ a ∈ A, ‖a‖ ^ 2
      ≤ ∑ _ ∈ A, A.sup' hA fun b ↦ ‖b‖ ^ 2 :=
        Finset.sum_le_sum fun a ha ↦ Finset.le_sup' (fun b ↦ ‖b‖ ^ 2) ha
    _ = (#A : ℝ) * A.sup' hA fun b ↦ ‖b‖ ^ 2 := by simp [nsmul_eq_mul]

/-- If every $a \in A$ satisfies $\|a\| \le M$ on a real Hilbert space, then
$V(\mathrm{uniformOn}\; A) \le M^2$. -/
theorem measureVariance_uniformOn_finset_le_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {A : Finset E} (hA : A.Nonempty) {M : ℝ} (hM : ∀ a ∈ A, ‖a‖ ≤ M) :
    measureVariance (uniformOn (A : Set E)) ≤ M ^ 2 :=
  (measureVariance_uniformOn_finset_le_sup hA).trans <|
    Finset.sup'_le _ _ fun a ha ↦ pow_le_pow_left₀ (norm_nonneg a) (hM a ha) 2

end UniformOnBridges
end MeasureMeanAndVariance

/-! ### Closed-Ball Truncated Measure -/

section ClosedBallTruncatedMeasure

section Seminormed
variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]

/-- Closed-ball truncated measure
$\eta_r = \eta|_{\overline{B}(0, r)} + \eta(\overline{B}(0, r)^{\mathrm{c}})\,\delta_0$. -/
def truncClosedBallMeasure (η : Measure E) (r : ℝ) : Measure E :=
  η.restrict (Metric.closedBall 0 r) + η (Metric.closedBall 0 r)ᶜ • Measure.dirac 0

/-- Unfolding definition of `truncClosedBallMeasure`. -/
theorem truncClosedBallMeasure_def (η : Measure E) (r : ℝ) :
    truncClosedBallMeasure η r =
      η.restrict (Metric.closedBall 0 r) + η (Metric.closedBall 0 r)ᶜ • Measure.dirac 0 := by rfl

/-- Setwise evaluation of `truncClosedBallMeasure` in terms of `Measure.dirac 0`. -/
theorem truncClosedBallMeasure_apply_eq [OpensMeasurableSpace E] (η : Measure E) (r : ℝ)
    (s : Set E) : truncClosedBallMeasure η r s =
      η (s ∩ Metric.closedBall 0 r) + η (Metric.closedBall 0 r)ᶜ * Measure.dirac 0 s := by
  rw [truncClosedBallMeasure_def, _root_.add_apply,
    Measure.restrict_apply' measurableSet_closedBall, _root_.smul_apply, smul_eq_mul]

/-- Measurable-set evaluation formula
$\eta_r(s) = \eta(s \cap \overline{B}(0, r)) +
\eta(\overline{B}(0, r)^{\mathrm{c}})\,\mathbf{1}_s(0)$. -/
@[simp, grind =] theorem truncClosedBallMeasure_apply [OpensMeasurableSpace E] (η : Measure E)
    (r : ℝ) {s : Set E} (hs : MeasurableSet s) :
    truncClosedBallMeasure η r s =
      η (s ∩ Metric.closedBall 0 r) + η (Metric.closedBall 0 r)ᶜ * s.indicator 1 0 := by
  rw [truncClosedBallMeasure_apply_eq, Measure.dirac_apply' 0 hs]

/-- Real-valued measurable-set evaluation formula for finite measures. -/
theorem truncClosedBallMeasure_real_apply [OpensMeasurableSpace E] (η : Measure E)
    [IsFiniteMeasure η] (r : ℝ) {s : Set E} (hs : MeasurableSet s) :
    (truncClosedBallMeasure η r).real s =
      η.real (s ∩ Metric.closedBall 0 r) +
        η.real (Metric.closedBall 0 r)ᶜ * s.indicator (1 : E → ℝ) 0 := by
  rw [measureReal_def, truncClosedBallMeasure_apply η r hs]
  by_cases h0 : (0 : E) ∈ s
  · simp [h0, measureReal_def, ENNReal.toReal_add (measure_ne_top η _) (measure_ne_top η _)]
  · simp [h0, measureReal_def]

/-- Truncating the zero measure at any radius $r$ yields the zero measure. -/
@[simp, grind =] theorem truncClosedBallMeasure_zero_measure (r : ℝ) :
    truncClosedBallMeasure (0 : Measure E) r = 0 := by rw [truncClosedBallMeasure_def]; simp

/-- Finite-measure instance for `truncClosedBallMeasure η r`. -/
instance instIsFiniteMeasureTruncClosedBallMeasure [OpensMeasurableSpace E] (η : Measure E)
    [IsFiniteMeasure η] (r : ℝ) : IsFiniteMeasure (truncClosedBallMeasure η r) where
  measure_univ_lt_top := by
    rw [truncClosedBallMeasure_apply η r MeasurableSet.univ]
    simp only [univ_inter, mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
    rw [measure_add_measure_compl measurableSet_closedBall]; exact measure_lt_top η univ

/-- Probability-measure instance for `truncClosedBallMeasure η r`. -/
instance instIsProbabilityMeasureTruncClosedBallMeasure [OpensMeasurableSpace E] (η : Measure E)
    [IsProbabilityMeasure η] (r : ℝ) : IsProbabilityMeasure (truncClosedBallMeasure η r) where
  measure_univ := by
    rw [truncClosedBallMeasure_apply η r MeasurableSet.univ]
    simp only [univ_inter, mem_univ, indicator_of_mem, Pi.one_apply, mul_one]
    rw [measure_add_measure_compl measurableSet_closedBall, measure_univ]

/-- Exact pushforward identity $\eta_r = \eta \circ \mathrm{truncClosedBall}_r^{-1}$. -/
theorem truncClosedBallMeasure_eq_map [OpensMeasurableSpace E] (η : Measure E) (r : ℝ) :
    truncClosedBallMeasure η r = η.map (truncClosedBall r) := by
  ext s hs
  rw [truncClosedBallMeasure_apply η r hs, Measure.map_apply (measurable_truncClosedBall r) hs]
  by_cases h0 : (0 : E) ∈ s
  · have hpre : truncClosedBall r ⁻¹' s =
        (s ∩ Metric.closedBall 0 r) ∪ (Metric.closedBall 0 r)ᶜ := by
      ext x; simp only [mem_preimage, truncClosedBall_apply, mem_union, mem_inter_iff,
        Metric.mem_closedBall, dist_zero_right, mem_compl_iff]
      by_cases hx : ‖x‖ ≤ r <;> simp [hx, h0]
    rw [hpre, measure_union (disjoint_compl_right.mono_left inter_subset_right)
      measurableSet_closedBall.compl, indicator_of_mem h0, Pi.one_apply, mul_one]
  · have hpre : truncClosedBall r ⁻¹' s = s ∩ Metric.closedBall 0 r := by
      ext x; simp only [mem_preimage, truncClosedBall_apply, mem_inter_iff, Metric.mem_closedBall,
        dist_zero_right]
      by_cases hx : ‖x‖ ≤ r <;> simp [hx, h0]
    rw [hpre, indicator_of_notMem h0, mul_zero, add_zero]

/-- For $r \ge 0$, `truncClosedBallMeasure η r` assigns measure $0$ outside $\overline{B}(0, r)$. -/
theorem truncClosedBallMeasure_compl_closedBall_eq_zero [OpensMeasurableSpace E] (η : Measure E)
    {r : ℝ} (hr : 0 ≤ r) : truncClosedBallMeasure η r (Metric.closedBall 0 r)ᶜ = 0 := by
  have h0 : (0 : E) ∉ (Metric.closedBall 0 r)ᶜ := by simp [hr]
  rw [truncClosedBallMeasure_apply η r measurableSet_closedBall.compl, compl_inter_self,
    measure_empty, indicator_of_notMem h0, mul_zero, add_zero]

/-- Change-of-variables formula $\int f(x)\,\mathrm{d}\eta_r(x) =
\int f(\mathrm{truncClosedBall}_r(x))\,\mathrm{d}\eta(x)$. -/
theorem integral_truncClosedBallMeasure [OpensMeasurableSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (η : Measure E) (r : ℝ) {f : E → F}
    (hf : AEStronglyMeasurable f (truncClosedBallMeasure η r)) :
    (∫ x, f x ∂truncClosedBallMeasure η r) = ∫ x, f (truncClosedBall r x) ∂η := by
  rw [truncClosedBallMeasure_eq_map] at hf ⊢
  exact integral_map (measurable_truncClosedBall r).aemeasurable hf

/-- Second-moment bridge $\int \|x\|^2\,\mathrm{d}\eta_r(x) =
\int_{\overline{B}(0, r)} \|x\|^2\,\mathrm{d}\eta(x)$. -/
theorem integral_norm_sq_truncClosedBallMeasure [OpensMeasurableSpace E] (η : Measure E) (r : ℝ) :
    (∫ x, ‖x‖ ^ 2 ∂truncClosedBallMeasure η r) = ∫ x in Metric.closedBall 0 r, ‖x‖ ^ 2 ∂η := by
  rw [integral_truncClosedBallMeasure (f := fun x ↦ ‖x‖ ^ 2) η r
      ((continuous_norm.pow 2).aestronglyMeasurable),
    ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.closedBall 0 r
  · have hle : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simp [hx, hle]
  · have hlt : r < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simp [hx, not_le.mpr hlt]

/-- Fixed-point property: if $\eta(\overline{B}(0, r)^{\mathrm{c}}) = 0$, then $\eta_r = \eta$. -/
theorem truncClosedBallMeasure_eq_self_of_compl_eq_zero {η : Measure E} {r : ℝ}
    (h : η (Metric.closedBall 0 r)ᶜ = 0) : truncClosedBallMeasure η r = η := by
  rw [truncClosedBallMeasure_def, h, zero_smul, add_zero]
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr h)

/-- For $r \ge 0$, $\eta_r = \eta$ iff $\eta(\overline{B}(0, r)^{\mathrm{c}}) = 0$. -/
theorem truncClosedBallMeasure_eq_self_iff [OpensMeasurableSpace E] {η : Measure E} {r : ℝ}
    (hr : 0 ≤ r) : truncClosedBallMeasure η r = η ↔ η (Metric.closedBall 0 r)ᶜ = 0 :=
  ⟨fun heq ↦ heq ▸ truncClosedBallMeasure_compl_closedBall_eq_zero η hr,
    truncClosedBallMeasure_eq_self_of_compl_eq_zero⟩

/-- If $\eta(s^{\mathrm{c}}) = 0$ and every $x \in s$ has $\|x\| \le r$, then $\eta_r = \eta$. -/
theorem truncClosedBallMeasure_eq_self_of_support_subset {η : Measure E} {s : Set E} {r : ℝ}
    (hs : η sᶜ = 0) (hr : ∀ x ∈ s, ‖x‖ ≤ r) : truncClosedBallMeasure η r = η :=
  truncClosedBallMeasure_eq_self_of_compl_eq_zero <|
    measure_mono_null (t := sᶜ) (fun x hx hxs ↦
      hx (by simpa [Metric.mem_closedBall, dist_zero_right] using hr x hxs)) hs

/-- If every $a \in A$ has $\|a\| \le r$, then `truncClosedBallMeasure` fixes `uniformOn A`. -/
theorem truncClosedBallMeasure_uniformOn_finset_eq_self [MeasurableSingletonClass E] {A : Finset E}
    {r : ℝ} (hr : ∀ a ∈ A, ‖a‖ ≤ r) :
    truncClosedBallMeasure (uniformOn (A : Set E)) r = uniformOn (A : Set E) := by
  refine truncClosedBallMeasure_eq_self_of_support_subset (s := (A : Set E)) ?_
    (fun x hx ↦ hr x (Finset.mem_coe.mp hx))
  rw [uniformOn_finset_eq_finset_sum_dirac, _root_.smul_apply, smul_eq_mul, _root_.sum_apply]
  have hsum : ∑ a ∈ A, Measure.dirac a (A : Set E)ᶜ = 0 := Finset.sum_eq_zero fun a ha ↦ by
    rw [Measure.dirac_apply' a A.measurableSet.compl, indicator_of_notMem (by simpa using ha)]
  rw [hsum, mul_zero]
end Seminormed

section NormedMoments
variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- For any finite measure $\eta$, radius $r$, and $p \in [0, \infty]$, `id` lies in
$\mathcal{L}^p(\eta_r)$. -/
theorem memLp_id_truncClosedBallMeasure (η : Measure E) [IsFiniteMeasure η] (r : ℝ) (p : ℝ≥0∞) :
    MemLp id p (truncClosedBallMeasure η r) := by
  rw [truncClosedBallMeasure_eq_map, memLp_map_measure_iff continuous_id.aestronglyMeasurable
    (measurable_truncClosedBall r).aemeasurable]
  exact memLp_truncClosedBall_comp aemeasurable_id r p

/-- Bochner integrability of `id` against `truncClosedBallMeasure η r` for finite $\eta$. -/
theorem integrable_id_truncClosedBallMeasure (η : Measure E) [IsFiniteMeasure η] (r : ℝ) :
    Integrable id (truncClosedBallMeasure η r) :=
  (memLp_id_truncClosedBallMeasure η r 1).integrable le_rfl

/-- The vector mean $E(\eta_r)$ equals $\int \mathrm{truncClosedBall}_r(x)\,\mathrm{d}\eta(x)$. -/
theorem measureMean_truncClosedBallMeasure [NormedSpace ℝ E] (η : Measure E) (r : ℝ) :
    measureMean (truncClosedBallMeasure η r) = ∫ x, truncClosedBall r x ∂η :=
  integral_truncClosedBallMeasure η r continuous_id.aestronglyMeasurable

/-- Set-integral representation $E(\eta_r) = \int_{\overline{B}(0, r)} x\,\mathrm{d}\eta(x)$. -/
theorem measureMean_truncClosedBallMeasure_eq_setIntegral [NormedSpace ℝ E] (η : Measure E)
    (r : ℝ) : measureMean (truncClosedBallMeasure η r) = ∫ x in Metric.closedBall 0 r, x ∂η := by
  rw [measureMean_truncClosedBallMeasure]; simp_rw [truncClosedBall_eq_indicator]
  rw [integral_indicator measurableSet_closedBall]; rfl

/-- Variance representation $V(\eta_r) = \int \|\mathrm{truncClosedBall}_r(x) -
\int \mathrm{truncClosedBall}_r\,\mathrm{d}\eta\|^2\,\mathrm{d}\eta(x)$. -/
theorem measureVariance_truncClosedBallMeasure [NormedSpace ℝ E] (η : Measure E) (r : ℝ) :
    measureVariance (truncClosedBallMeasure η r) =
      ∫ x, ‖truncClosedBall r x - ∫ x', truncClosedBall r x' ∂η‖ ^ 2 ∂η := by
  rw [measureVariance_def, measureMean_truncClosedBallMeasure]
  exact integral_truncClosedBallMeasure η r
    (((continuous_id.sub continuous_const).norm).pow 2).aestronglyMeasurable
end NormedMoments

section HilbertMoments
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Unconditional second-moment identity
$V(\eta_r) = \int \|x\|^2\,\mathrm{d}\eta_r(x) - \|E(\eta_r)\|^2$ on a separable Hilbert space. -/
theorem measureVariance_truncClosedBallMeasure_eq_sub (η : Measure E) [IsProbabilityMeasure η]
    (r : ℝ) : measureVariance (truncClosedBallMeasure η r) =
      (∫ x, ‖x‖ ^ 2 ∂truncClosedBallMeasure η r) -
        ‖measureMean (truncClosedBallMeasure η r)‖ ^ 2 :=
  measureVariance_eq_integral_norm_sq_sub (truncClosedBallMeasure η r)
    (memLp_id_truncClosedBallMeasure η r 2)

/-- For any probability measure $\eta$ on a separable Hilbert space and $r \ge 0$,
$V(\eta_r) \le r^2$. -/
theorem measureVariance_truncClosedBallMeasure_le_sq (η : Measure E) [IsProbabilityMeasure η]
    {r : ℝ} (hr : 0 ≤ r) : measureVariance (truncClosedBallMeasure η r) ≤ r ^ 2 := by
  refine (measureVariance_le_integral_norm_sq (truncClosedBallMeasure η r)
    (memLp_id_truncClosedBallMeasure η r 2)).trans ?_
  rw [integral_truncClosedBallMeasure (f := fun x ↦ ‖x‖ ^ 2) η r
    ((continuous_norm.pow 2).aestronglyMeasurable)]
  calc ∫ x, ‖truncClosedBall r x‖ ^ 2 ∂η
      ≤ ∫ _, r ^ 2 ∂η := integral_mono
          ((memLp_truncClosedBall_comp aemeasurable_id r 2).integrable_norm_pow (by norm_num))
          (integrable_const (r ^ 2)) fun x ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_truncClosedBall_le hr x) 2
    _ = r ^ 2 := by simp
end HilbertMoments
end ClosedBallTruncatedMeasure

/-! ### Jessen–Wintner Distribution-Level Kolmogorov Three-Series Theorem -/

section MeasureThreeSeriesTheorem
variable {d : ℕ}

private lemma infinitePi_real_norm_gt_eq (η : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ k, IsProbabilityMeasure (η k)] (r : ℝ) (k : ℕ) :
    (Measure.infinitePi η).real {ω | r < ‖ω k‖} = (η k).real (Metric.closedBall 0 r)ᶜ := by
  have hcompl : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ = {x | r < ‖x‖} :=
    Set.ext fun _ ↦ by simp [Metric.mem_closedBall, dist_zero_right]
  rw [hcompl, ← Measure.infinitePi_map_eval η k, map_measureReal_apply (measurable_pi_apply k)
    (isOpen_lt continuous_const continuous_norm).measurableSet]; rfl

private lemma infinitePi_integral_truncClosedBall_eq (η : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ k, IsProbabilityMeasure (η k)] (r : ℝ) (k : ℕ) :
    (∫ ω, truncClosedBall r (ω k) ∂Measure.infinitePi η) =
      measureMean (truncClosedBallMeasure (η k) r) := by
  have hint := integral_map (μ := Measure.infinitePi η)
    (φ := fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω k) (f := truncClosedBall r)
    (measurable_pi_apply k).aemeasurable (measurable_truncClosedBall r).aestronglyMeasurable
  rw [Measure.infinitePi_map_eval η k] at hint
  rw [measureMean_truncClosedBallMeasure, hint]

private lemma infinitePi_variance_truncClosedBall_eq (η : ℕ → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ k, IsProbabilityMeasure (η k)] (r : ℝ) (k : ℕ) :
    (∫ ω, ‖truncClosedBall r (ω k) -
        ∫ ω', truncClosedBall r (ω' k) ∂Measure.infinitePi η‖ ^ 2 ∂Measure.infinitePi η) =
      measureVariance (truncClosedBallMeasure (η k) r) := by
  rw [infinitePi_integral_truncClosedBall_eq, measureVariance_truncClosedBallMeasure,
    measureMean_truncClosedBallMeasure]
  set c : EuclideanSpace ℝ (Fin d) := ∫ x', truncClosedBall r x' ∂η k
  have hg : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖truncClosedBall r x - c‖ ^ 2) :=
    ((continuous_pow 2).measurable.comp continuous_norm.measurable).comp
      ((measurable_truncClosedBall r).sub measurable_const)
  have hint := integral_map (μ := Measure.infinitePi η)
    (φ := fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ω k)
    (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖truncClosedBall r x - c‖ ^ 2)
    (measurable_pi_apply k).aemeasurable hg.aestronglyMeasurable
  rw [Measure.infinitePi_map_eval η k] at hint; exact hint.symm

/-- Sufficiency direction of Jessen–Wintner's distribution-level Kolmogorov three-series criterion
for Borel probability measures $(\eta_k)_{k \in \mathbb{N}}$ on $\mathbb{R}^d$ at any radius
$r \in \mathbb{R}$. -/
theorem infiniteConvExists_of_measure_threeSeries
    {η : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ k, IsProbabilityMeasure (η k)] {r : ℝ}
    (htail : Summable (fun k : ℕ ↦ (η k).real (Metric.closedBall 0 r)ᶜ))
    (hmean : ∃ s : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, measureMean (truncClosedBallMeasure (η k) r))
        atTop (𝓝 s))
    (hvar : Summable (fun k : ℕ ↦ measureVariance (truncClosedBallMeasure (η k) r))) :
    InfiniteConvExists η := by
  rw [infiniteConvExists_iff_ae_exists_tendsto_infinitePi]
  have hind : iIndepFun (fun k (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω k) (Measure.infinitePi η) :=
    iIndepFun_infinitePi (P := η) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  refine ae_exists_tendsto_sum_range_of_threeSeries_closedBall
    (X := fun k (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω k)
    (fun k ↦ (measurable_pi_apply k).aemeasurable) hind (r := r) ?_ ?_ ?_
  · simpa only [infinitePi_real_norm_gt_eq η r] using htail
  · simpa only [infinitePi_integral_truncClosedBall_eq η r] using hmean
  · simpa only [infinitePi_variance_truncClosedBall_eq η r] using hvar

/-- **Jessen–Wintner Measure-Convolution Three-Series Theorem**: for Borel probability measures
$(\eta_k)_{k \in \mathbb{N}}$ on $\mathbb{R}^d$ and any fixed radius $r > 0$,
`InfiniteConvExists η` holds iff (i) $\sum_k \eta_k(\overline{B}(0, r)^{\mathrm{c}}) < \infty$,
(ii) $\sum_{k < n} E(\eta_{k, r})$ converges in $\mathbb{R}^d$, and
(iii) $\sum_k V(\eta_{k, r}) < \infty$. -/
theorem infiniteConvExists_iff_measure_threeSeries
    {η : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ k, IsProbabilityMeasure (η k)]
    {r : ℝ} (hr : 0 < r) :
    InfiniteConvExists η ↔
      Summable (fun k : ℕ ↦ (η k).real (Metric.closedBall 0 r)ᶜ) ∧
      (∃ s : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, measureMean (truncClosedBallMeasure (η k) r))
          atTop (𝓝 s)) ∧
      Summable (fun k : ℕ ↦ measureVariance (truncClosedBallMeasure (η k) r)) := by
  rw [infiniteConvExists_iff_ae_exists_tendsto_infinitePi]
  have hind : iIndepFun (fun k (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω k) (Measure.infinitePi η) :=
    iIndepFun_infinitePi (P := η) (X := fun _ x ↦ x) fun _ ↦ measurable_id
  rw [ae_exists_tendsto_sum_range_iff_threeSeries_closedBall
    (X := fun k (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω k)
    (fun k ↦ (measurable_pi_apply k).aemeasurable) hind hr]
  simp_rw [infinitePi_real_norm_gt_eq η r, infinitePi_variance_truncClosedBall_eq η r,
    infinitePi_integral_truncClosedBall_eq η r]

/-- Existential-radius form of the Jessen–Wintner three-series theorem on $\mathbb{R}^d$. -/
theorem infiniteConvExists_iff_exists_measure_threeSeries
    {η : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ k, IsProbabilityMeasure (η k)] :
    InfiniteConvExists η ↔ ∃ r > 0,
      Summable (fun k : ℕ ↦ (η k).real (Metric.closedBall 0 r)ᶜ) ∧
      (∃ s : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, measureMean (truncClosedBallMeasure (η k) r))
          atTop (𝓝 s)) ∧
      Summable (fun k : ℕ ↦ measureVariance (truncClosedBallMeasure (η k) r)) :=
  ⟨fun h ↦ ⟨1, one_pos, (infiniteConvExists_iff_measure_threeSeries one_pos).mp h⟩,
    fun ⟨_, hr, h3⟩ ↦ (infiniteConvExists_iff_measure_threeSeries hr).mpr h3⟩

/-- Universal-radius form of the Jessen–Wintner three-series theorem on $\mathbb{R}^d$. -/
theorem infiniteConvExists_iff_forall_measure_threeSeries
    {η : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ k, IsProbabilityMeasure (η k)] :
    InfiniteConvExists η ↔ ∀ r > 0,
      Summable (fun k : ℕ ↦ (η k).real (Metric.closedBall 0 r)ᶜ) ∧
      (∃ s : EuclideanSpace ℝ (Fin d),
        Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, measureMean (truncClosedBallMeasure (η k) r))
          atTop (𝓝 s)) ∧
      Summable (fun k : ℕ ↦ measureVariance (truncClosedBallMeasure (η k) r)) :=
  ⟨fun h _ hr ↦ (infiniteConvExists_iff_measure_threeSeries hr).mp h,
    fun h ↦ (infiniteConvExists_iff_measure_threeSeries one_pos).mpr (h 1 one_pos)⟩

private lemma exists_tendsto_sum_range_nat_add_iff {E : Type*} [NormedAddCommGroup E]
    (u : ℕ → E) (k₀ : ℕ) :
    (∃ s : E, Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, u (k₀ + j)) atTop (𝓝 s)) ↔
      ∃ s : E, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, u k) atTop (𝓝 s) := by
  have hsplit (n : ℕ) : ∑ k ∈ Finset.range (k₀ + n), u k =
      (∑ k ∈ Finset.range k₀, u k) + ∑ j ∈ Finset.range n, u (k₀ + j) := by
    rw [← Finset.sum_range_add_sum_Ico u (Nat.le_add_right k₀ n), Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left]
  refine ⟨fun ⟨s, hs⟩ ↦ ⟨(∑ k ∈ Finset.range k₀, u k) + s, (tendsto_add_atTop_iff_nat k₀).mp ?_⟩,
    fun ⟨s, hs⟩ ↦ ⟨s - ∑ k ∈ Finset.range k₀, u k, ?_⟩⟩
  · have hcomm : (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + k₀), u k) =
        fun n : ℕ ↦ (∑ k ∈ Finset.range k₀, u k) + ∑ j ∈ Finset.range n, u (k₀ + j) :=
      funext fun n ↦ by rw [Nat.add_comm n k₀, hsplit n]
    rw [hcomm]; exact tendsto_const_nhds.add hs
  · have hshift : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (k₀ + n), u k) atTop (𝓝 s) :=
      ((tendsto_add_atTop_iff_nat k₀).mpr hs).congr fun n ↦ by rw [Nat.add_comm]
    exact (hshift.sub tendsto_const_nhds).congr fun n ↦ by rw [hsplit n, add_sub_cancel_left]

/-- Practical tail-supported sufficient criterion for `InfiniteConvExists`: if
$\eta_k(\overline{B}(0, r)^{\mathrm{c}}) = 0$ for all $k \ge k_0$, the tail mean partial sums
$\sum_{j < n} E(\eta_{k_0 + j})$ converge in $\mathbb{R}^d$, and
$\sum_j V(\eta_{k_0 + j}) < \infty$, then the infinite convolution exists. -/
theorem infiniteConvExists_of_eventually_compl_closedBall_eq_zero
    {η : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ k, IsProbabilityMeasure (η k)]
    {r : ℝ} {k₀ : ℕ} (hsupp : ∀ k ≥ k₀, (η k) (Metric.closedBall 0 r)ᶜ = 0)
    (hmean : ∃ s : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, measureMean (η (k₀ + j))) atTop (𝓝 s))
    (hvar : Summable (fun j : ℕ ↦ measureVariance (η (k₀ + j)))) :
    InfiniteConvExists η := by
  have heq (j : ℕ) : truncClosedBallMeasure (η (k₀ + j)) r = η (k₀ + j) :=
    truncClosedBallMeasure_eq_self_of_compl_eq_zero (hsupp (k₀ + j) (Nat.le_add_right k₀ j))
  refine infiniteConvExists_of_measure_threeSeries (r := r)
    (summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk ↦ by
      simp [measureReal_def, hsupp k (not_lt.mp (mt Finset.mem_range.mpr hk))]) ?_ ?_
  · rw [← exists_tendsto_sum_range_nat_add_iff
      (fun k ↦ measureMean (truncClosedBallMeasure (η k) r)) k₀]
    simpa only [heq] using hmean
  · rw [← summable_nat_add_iff k₀]
    exact hvar.congr fun j ↦ by rw [Nat.add_comm j k₀, heq j]

/-- Second-moment tail-supported sufficient criterion for `InfiniteConvExists`: replaces tail
variance summability with $\sum_j \int \|x\|^2\,\mathrm{d}\eta_{k_0 + j}(x) < \infty$. -/
theorem infiniteConvExists_of_eventually_compl_closedBall_eq_zero_of_sq
    {η : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ k, IsProbabilityMeasure (η k)]
    {r : ℝ} {k₀ : ℕ} (hsupp : ∀ k ≥ k₀, (η k) (Metric.closedBall 0 r)ᶜ = 0)
    (hmean : ∃ s : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, measureMean (η (k₀ + j))) atTop (𝓝 s))
    (hsq : Summable (fun j : ℕ ↦ ∫ x, ‖x‖ ^ 2 ∂η (k₀ + j))) :
    InfiniteConvExists η := by
  refine infiniteConvExists_of_eventually_compl_closedBall_eq_zero hsupp hmean
    (Summable.of_nonneg_of_le (fun _ ↦ measureVariance_nonneg _) (fun j ↦ ?_) hsq)
  have hLp : MemLp id 2 (η (k₀ + j)) := by
    rw [← truncClosedBallMeasure_eq_self_of_compl_eq_zero
      (hsupp (k₀ + j) (Nat.le_add_right k₀ j))]
    exact memLp_id_truncClosedBallMeasure (η (k₀ + j)) r 2
  exact measureVariance_le_integral_norm_sq (η (k₀ + j)) hLp
end MeasureThreeSeriesTheorem

/-! ### Nontrivial Positive, Negative, and Sharpness Witnesses -/

section Witnesses
variable {d : ℕ}

private def symTwoPoint (a : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (-a) + (2⁻¹ : ℝ≥0∞) • Measure.dirac a

private instance instIsProbabilityMeasureSymTwoPoint (a : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (symTwoPoint a) where
  measure_univ := by
    simp only [symTwoPoint, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_of_mem (mem_univ _), Pi.one_apply,
      mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_symTwoPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (a : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x, f x ∂symTwoPoint a = (2⁻¹ : ℝ) • f (-a) + (2⁻¹ : ℝ) • f a := by
  rw [symTwoPoint, integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; simp

private lemma measureMean_symTwoPoint (a : EuclideanSpace ℝ (Fin d)) :
    measureMean (symTwoPoint a) = 0 := by
  rw [measureMean_def, integral_symTwoPoint, smul_neg, neg_add_cancel]

private lemma measureVariance_symTwoPoint (a : EuclideanSpace ℝ (Fin d)) :
    measureVariance (symTwoPoint a) = ‖a‖ ^ 2 := by
  rw [measureVariance_def, measureMean_symTwoPoint]
  simp only [sub_zero]; rw [integral_symTwoPoint]; simp only [norm_neg, smul_eq_mul]; ring

private lemma symTwoPoint_compl_closedBall_eq_zero {a : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (ha : ‖a‖ ≤ r) : symTwoPoint a (Metric.closedBall 0 r)ᶜ = 0 := by
  have h1 : -a ∉ (Metric.closedBall 0 r)ᶜ := by simp [Metric.mem_closedBall, dist_zero_right, ha]
  have h2 : a ∉ (Metric.closedBall 0 r)ᶜ := by simp [Metric.mem_closedBall, dist_zero_right, ha]
  simp [symTwoPoint, Measure.dirac_apply' _ measurableSet_closedBall.compl, h1, h2]

private lemma symTwoPoint_compl_closedBall_eq_one {a : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (ha : r < ‖a‖) : (symTwoPoint a).real (Metric.closedBall 0 r)ᶜ = 1 := by
  have h1 : -a ∈ (Metric.closedBall 0 r)ᶜ := by simp [Metric.mem_closedBall, dist_zero_right, ha]
  have h2 : a ∈ (Metric.closedBall 0 r)ᶜ := by simp [Metric.mem_closedBall, dist_zero_right, ha]
  rw [measureReal_def]; simp [symTwoPoint, Measure.dirac_apply' _ measurableSet_closedBall.compl,
    h1, h2, ENNReal.inv_two_add_inv_two]

/-- **Positive witness**: for any $v \in \mathbb{R}^d$, the harmonic-scaled symmetric two-point
measures $\eta_k = \tfrac{1}{2}\delta_{-(k+1)^{-1} v} + \tfrac{1}{2}\delta_{(k+1)^{-1} v}$ satisfy
the three-series criterion (with non-absolutely-summable step norms when $v \ne 0$), hence
`InfiniteConvExists η`. -/
theorem infiniteConvExists_symTwoPoint_harmonic (v : EuclideanSpace ℝ (Fin d)) :
    InfiniteConvExists (fun k : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-((((k : ℝ) + 1)⁻¹) • v)) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac ((((k : ℝ) + 1)⁻¹) • v)) := by
  change InfiniteConvExists (fun k : ℕ ↦ symTwoPoint ((((k : ℝ) + 1)⁻¹) • v))
  have hsupp : ∀ k : ℕ, k ≥ 0 →
      symTwoPoint ((((k : ℝ) + 1)⁻¹) • v) (Metric.closedBall 0 ‖v‖)ᶜ = 0 :=
    fun k _ ↦ symTwoPoint_compl_closedBall_eq_zero <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg v)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg' (α := ℝ) k]))
  have hmean : ∃ s : EuclideanSpace ℝ (Fin d), Tendsto (fun n : ℕ ↦
      ∑ j ∈ Finset.range n, measureMean (symTwoPoint ((((0 + j : ℕ) : ℝ) + 1)⁻¹ • v)))
      atTop (𝓝 s) :=
    ⟨0, by simpa only [measureMean_symTwoPoint, Finset.sum_const_zero] using
      (tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin d))))⟩
  have hsum_inv : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).congr fun k ↦ by
      push_cast; rw [inv_pow]
  have hvar : Summable (fun j : ℕ ↦
      measureVariance (symTwoPoint ((((0 + j : ℕ) : ℝ) + 1)⁻¹ • v))) :=
    (hsum_inv.mul_right (‖v‖ ^ 2)).congr fun j ↦ by
      simp only [zero_add, measureVariance_symTwoPoint, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
  exact infiniteConvExists_of_eventually_compl_closedBall_eq_zero (r := ‖v‖) (k₀ := 0)
    hsupp hmean hvar

/-- **Negative witness**: for any nonzero $v \in \mathbb{R}^d$, the constant symmetric two-point
sequence $\eta_k = \tfrac{1}{2}\delta_{-v} + \tfrac{1}{2}\delta_v$ (zero mean at every step) fails
the three-series criterion and does not admit an infinite convolution. -/
theorem not_infiniteConvExists_symTwoPoint_const {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ¬ InfiniteConvExists (fun _ : ℕ ↦
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-v) + (2⁻¹ : ℝ≥0∞) • Measure.dirac v) := by
  change ¬ InfiniteConvExists (fun _ : ℕ ↦ symTwoPoint v)
  intro hconv
  have hr : 0 < ‖v‖ / 2 := half_pos (norm_pos_iff.mpr hv)
  have htail := ((infiniteConvExists_iff_measure_threeSeries hr).mp hconv).1
  have hconst : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
    htail.congr fun _ ↦ symTwoPoint_compl_closedBall_eq_one (half_lt_self (norm_pos_iff.mpr hv))
  exact zero_ne_one (tendsto_nhds_unique hconst.tendsto_atTop_zero tendsto_const_nhds)

/-- **Sharpness witness for $r > 0$**: for any nonzero $v \in \mathbb{R}^d$, the geometric point
masses $\eta_k = \delta_{2^{-k} v}$ satisfy `InfiniteConvExists η`, yet at radius $r = 0$ the
tail-probability series $\sum_k \eta_k(\overline{B}(0, 0)^{\mathrm{c}})$ diverges. -/
theorem not_summable_compl_closedBall_zero_dirac_geometric {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) :
    InfiniteConvExists (fun k : ℕ ↦ Measure.dirac ((2⁻¹ : ℝ) ^ k • v)) ∧
      ¬ Summable (fun k : ℕ ↦
        (Measure.dirac ((2⁻¹ : ℝ) ^ k • v)).real (Metric.closedBall 0 0)ᶜ) := by
  refine ⟨infiniteConvExists_iff.mpr ⟨_, hasInfiniteConv_dirac_geometric v⟩, fun hsum ↦ ?_⟩
  have hconst : Summable (fun _ : ℕ ↦ (1 : ℝ)) := hsum.congr fun k ↦ by
    have hne : (2⁻¹ : ℝ) ^ k • v ≠ 0 := smul_ne_zero (by positivity) hv
    have hmem : (2⁻¹ : ℝ) ^ k • v ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 0)ᶜ := by
      simpa [Metric.closedBall_zero] using hne
    rw [measureReal_def, Measure.dirac_apply' _ measurableSet_closedBall.compl,
      indicator_of_mem hmem]; simp
  exact zero_ne_one (tendsto_nhds_unique hconst.tendsto_atTop_zero tendsto_const_nhds)

/-- Combined non-vacuity and non-tautology witness on nontrivial $\mathbb{R}^d$ (`[NeZero d]`):
there exists a nonzero vector $e \in \mathbb{R}^d$ for which the harmonic-scaled symmetric
two-point sequence admits an infinite convolution whereas the constant symmetric two-point sequence
does not. -/
theorem exists_infiniteConvExists_and_not_threeSeries_witness [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) ∧
      ∃ e : EuclideanSpace ℝ (Fin d), e ≠ 0 ∧
        InfiniteConvExists (fun k : ℕ ↦
          (2⁻¹ : ℝ≥0∞) • Measure.dirac (-((((k : ℝ) + 1)⁻¹) • e)) +
            (2⁻¹ : ℝ≥0∞) • Measure.dirac ((((k : ℝ) + 1)⁻¹) • e)) ∧
        ¬ InfiniteConvExists (fun _ : ℕ ↦
          (2⁻¹ : ℝ≥0∞) • Measure.dirac (-e) + (2⁻¹ : ℝ≥0∞) • Measure.dirac e) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have h1 : (e.ofLp 0 : ℝ) = 0 := by rw [h0]; rfl
    simp [e] at h1
  exact ⟨⟨⟨e, 0, he_ne⟩⟩, e, he_ne,
    infiniteConvExists_symTwoPoint_harmonic e, not_infiniteConvExists_symTwoPoint_const he_ne⟩

end Witnesses
end MeasureTheory
