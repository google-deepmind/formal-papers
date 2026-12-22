module

public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Single-Period Newsvendor Critical-Fractile Optimization

This module develops the Arrow–Harris–Marschak (1951) and Porteus (2002) single-period Newsvendor
inventory model on arbitrary Borel probability measures `μ : Measure ℝ` with integrable identity
(`Integrable id μ`), without any atomless, continuity, or Lebesgue-density assumptions:

1. **Pointwise Newsvendor loss and critical fractile**: piecewise-linear holding/stockout loss
   `ProbabilityTheory.newsvendorLoss`, expected cost objectives `ProbabilityTheory.newsvendorObj`
   and `ProbabilityTheory.rvNewsvendorObj`, and the critical fractile
   `ProbabilityTheory.criticalFractile` `p / (p + h) ∈ (0, 1)`, together with stop-loss affine
   decomposition, pinball-max representation, shift invariance, global Lipschitz bounds, and
   convexity.
2. **Integrability, expectation splitting, Rockafellar–Uryasev bridge, and convex order**:
   integrability of `(x - S)⁺`, `(S - x)⁺`, and `newsvendorLoss` under finite measures with
   integrable identity, Lipschitz continuity and convexity of `newsvendorObj`, the exact affine
   variational bridge to `ProbabilityTheory.rockafellarUryasevObj` and
   `ProbabilityTheory.expectedShortfall`, and convex-order demand-variability monotonicity.
3. **Critical-fractile global optimality and complete minimizer interval characterization**:
   two-sided incremental CDF difference bounds (including the sharper left-limit `Iio` upper
   bound handling atoms at the right plateau endpoint), global optimality of the lower quantile
   `μ.quantile (criticalFractile h p)` and random-variable pushforward quantile, strict
   left-optimality below the lower quantile and right-optimality above the upper quantile, least
   and greatest global minimizer characterizations, and the exact plateau characterization
   `IsMinOn (newsvendorObj μ h p) Set.univ S ↔
     criticalFractile h p ≤ cdf μ S ∧ ∀ u < S, cdf μ u ≤ criticalFractile h p`
   (equivalently `S ∈ Set.Icc (μ.quantile β) (μ.upperQuantile β)`).
4. **Concrete discrete and continuous witnesses**: flat-plateau non-uniqueness (`Set.Icc 0 2`) on
   the two-point law `(1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac 2` at
   `h = 1, p = 1`, and strict uniqueness of `criticalFractile h p` with closed-form optimal cost
   `h * p / (2 * (p + h))` on the standard uniform law `volume.restrict (Set.Icc (0 : ℝ) 1)`.

## Main declarations

* `ProbabilityTheory.newsvendorLoss`, `ProbabilityTheory.newsvendorObj`,
  `ProbabilityTheory.rvNewsvendorObj`, `ProbabilityTheory.criticalFractile`: pointwise loss,
  measure and random-variable expected cost objectives, and critical fractile `p / (p + h)`.
* `ProbabilityTheory.newsvendorLoss_eq_add_max`, `ProbabilityTheory.abs_newsvendorLoss_sub_le`,
  `ProbabilityTheory.convexOn_newsvendorLoss`: stop-loss decomposition, uniform Lipschitz bound,
  and convexity of the Newsvendor loss.
* `ProbabilityTheory.newsvendorObj_eq_add`, `ProbabilityTheory.convexOn_newsvendorObj`,
  `ProbabilityTheory.continuous_newsvendorObj`,
  `ProbabilityTheory.newsvendorObj_eq_rockafellarUryasevObj`,
  `ProbabilityTheory.newsvendorObj_quantile_eq_expectedShortfall`: expectation splitting,
  regularity, and the Rockafellar–Uryasev / Expected Shortfall bridge.
* `ProbabilityTheory.isMinOn_newsvendorObj_quantile`, `ProbabilityTheory.newsvendorObj_quantile_le`,
  `ProbabilityTheory.isMinOn_rvNewsvendorObj_quantile`,
  `ProbabilityTheory.le_newsvendorObj_sub_of_le`, `ProbabilityTheory.newsvendorObj_sub_le_of_le`,
  `ProbabilityTheory.newsvendorObj_quantile_lt_of_lt`,
  `ProbabilityTheory.isLeast_minimizers_newsvendorObj`,
  `ProbabilityTheory.isMinOn_newsvendorObj_iff`,
  `ProbabilityTheory.setOf_isMinOn_newsvendorObj_eq_Icc`: critical-fractile optimality, two-sided
  difference bounds, strict left-optimality, least minimizer, and exact minimizer interval.
* `ProbabilityTheory.setOf_isMinOn_newsvendorObj_two_point_zero_two`,
  `ProbabilityTheory.quantile_two_point_zero_two_half`,
  `ProbabilityTheory.quantile_restrict_Icc_zero_one_criticalFractile`,
  `ProbabilityTheory.isMinOn_newsvendorObj_restrict_Icc_zero_one_iff`,
  `ProbabilityTheory.existsUnique_isMinOn_newsvendorObj_restrict_Icc_zero_one`: discrete
  flat-plateau non-uniqueness and continuous uniform uniqueness witnesses.

## References

* Melvin Drent, Poulad Moradi, Joachim Arts, *Efficient Emission Reduction Through Dynamic
  Supply Mode Selection*, arXiv:2207.11099 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise Newsvendor loss, objectives, critical fractile, and algebraic calculus -/

section CoreDefsAndAlgebra

/-- Pointwise single-period **Newsvendor loss** `h * max (S - x) 0 + p * max (x - S) 0` for unit
holding (overage) cost `h`, unit stockout penalty (underage) cost `p`, realized demand `x`, and
order/stocking quantity `S`. -/
def newsvendorLoss (h p x S : ℝ) : ℝ :=
  h * max (S - x) 0 + p * max (x - S) 0

/-- Definitional unfolding of `ProbabilityTheory.newsvendorLoss`. -/
lemma newsvendorLoss_def (h p x : ℝ) :
    newsvendorLoss h p x = fun S ↦ h * max (S - x) 0 + p * max (x - S) 0 := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.newsvendorLoss`. -/
@[simp, grind =] lemma newsvendorLoss_apply (h p x S : ℝ) :
    newsvendorLoss h p x S = h * max (S - x) 0 + p * max (x - S) 0 := by rfl

/-- Expected single-period **Newsvendor cost objective** `∫ x, newsvendorLoss h p x S ∂μ` of a
Borel demand measure `μ` on `ℝ` at unit costs `h, p` and stocking quantity `S`. -/
noncomputable def newsvendorObj (μ : Measure ℝ) (h p S : ℝ) : ℝ :=
  ∫ x, newsvendorLoss h p x S ∂μ

/-- Definitional unfolding of `ProbabilityTheory.newsvendorObj`. -/
lemma newsvendorObj_def (μ : Measure ℝ) (h p : ℝ) :
    newsvendorObj μ h p = fun S ↦ ∫ x, newsvendorLoss h p x S ∂μ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.newsvendorObj`. -/
@[simp, grind =] lemma newsvendorObj_apply (μ : Measure ℝ) (h p S : ℝ) :
    newsvendorObj μ h p S = ∫ x, newsvendorLoss h p x S ∂μ := by rfl

/-- Random-variable **Newsvendor expected cost objective** `∫ ω, newsvendorLoss h p (X ω) S ∂P` for
a real-valued demand `X : Ω → ℝ` under measure `P`. -/
noncomputable def rvNewsvendorObj {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (h p S : ℝ) : ℝ :=
  ∫ ω, newsvendorLoss h p (X ω) S ∂P

/-- Definitional unfolding of `ProbabilityTheory.rvNewsvendorObj`. -/
lemma rvNewsvendorObj_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (h p : ℝ) :
    rvNewsvendorObj P X h p = fun S ↦ ∫ ω, newsvendorLoss h p (X ω) S ∂P := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.rvNewsvendorObj`. -/
@[simp, grind =] lemma rvNewsvendorObj_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (h p S : ℝ) :
    rvNewsvendorObj P X h p S = ∫ ω, newsvendorLoss h p (X ω) S ∂P := by rfl

/-- The **Newsvendor critical fractile** (or critical ratio) `p / (p + h)` balancing unit stockout
penalty `p` against total unit mismatch cost `p + h`. -/
noncomputable def criticalFractile (h p : ℝ) : ℝ :=
  p / (p + h)

/-- Definitional unfolding of `ProbabilityTheory.criticalFractile`. -/
lemma criticalFractile_def (h : ℝ) : criticalFractile h = fun p ↦ p / (p + h) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.criticalFractile`. -/
@[simp, grind =] lemma criticalFractile_apply (h p : ℝ) :
    criticalFractile h p = p / (p + h) := by rfl

/-- For `0 ≤ h` and `0 < p`, the critical fractile `criticalFractile h p` is strictly positive. -/
theorem criticalFractile_pos {h p : ℝ} (hh : 0 ≤ h) (hp : 0 < p) :
    0 < criticalFractile h p := by
  rw [criticalFractile_apply]
  exact div_pos hp (by linarith)

/-- For `0 < h` and `0 < p`, the critical fractile `criticalFractile h p` is strictly below `1`. -/
theorem criticalFractile_lt_one {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    criticalFractile h p < 1 := by
  rw [criticalFractile_apply, div_lt_one (by linarith)]
  linarith

/-- For `0 < h` and `0 < p`, `criticalFractile h p` lies in the open unit interval `Set.Ioo 0 1`. -/
theorem criticalFractile_mem_Ioo {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    criticalFractile h p ∈ Set.Ioo 0 1 :=
  ⟨criticalFractile_pos hh.le hp, criticalFractile_lt_one hh hp⟩

/-- Complementary fractile identity `1 - criticalFractile h p = h / (p + h)` for `0 < h, 0 < p`. -/
theorem one_sub_criticalFractile {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    1 - criticalFractile h p = h / (p + h) := by
  have hph : p + h ≠ 0 := by linarith
  rw [criticalFractile_apply]
  field_simp
  ring

/-- Reciprocal complementary fractile identity `(1 - criticalFractile h p)⁻¹ = (p + h) / h` for
`0 < h` and `0 < p`. -/
theorem one_sub_criticalFractile_inv {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    (1 - criticalFractile h p)⁻¹ = (p + h) / h := by
  rw [one_sub_criticalFractile hh hp, inv_div]

/-- Simultaneous nonzero rescaling of `h` and `p` leaves `criticalFractile` invariant. -/
theorem criticalFractile_mul_left {h p c : ℝ} (hc : c ≠ 0) :
    criticalFractile (c * h) (c * p) = criticalFractile h p := by
  rw [criticalFractile_apply, criticalFractile_apply, ← mul_add, mul_div_mul_left _ _ hc]

/-- Equal nonzero holding and stockout costs yield critical fractile `1 / 2`. -/
theorem criticalFractile_self {c : ℝ} (hc : c ≠ 0) :
    criticalFractile c c = 1 / 2 := by
  have h1 : c = c * 1 := (mul_one c).symm
  conv_lhs => rw [h1]
  rw [criticalFractile_mul_left hc, criticalFractile_apply]
  norm_num

/-- When stocking quantity matches realized demand (`S = x`), `newsvendorLoss` vanishes. -/
theorem newsvendorLoss_self (h p x : ℝ) : newsvendorLoss h p x x = 0 := by
  simp [newsvendorLoss_apply]

/-- In the stockout regime `S ≤ x`, `newsvendorLoss h p x S = p * (x - S)`. -/
theorem newsvendorLoss_of_le {h p x S : ℝ} (hx : S ≤ x) :
    newsvendorLoss h p x S = p * (x - S) := by
  rw [newsvendorLoss_apply, max_eq_right (sub_nonpos.mpr hx),
    max_eq_left (sub_nonneg.mpr hx), mul_zero, zero_add]

/-- In the leftover-inventory regime `x ≤ S`, `newsvendorLoss h p x S = h * (S - x)`. -/
theorem newsvendorLoss_of_ge {h p x S : ℝ} (hx : x ≤ S) :
    newsvendorLoss h p x S = h * (S - x) := by
  rw [newsvendorLoss_apply, max_eq_left (sub_nonneg.mpr hx),
    max_eq_right (sub_nonpos.mpr hx), mul_zero, add_zero]

/-- Duality swapping holding/stockout costs with demand/stocking arguments:
`newsvendorLoss p h S x = newsvendorLoss h p x S`. -/
theorem newsvendorLoss_symm (h p x S : ℝ) :
    newsvendorLoss p h S x = newsvendorLoss h p x S :=
  add_comm _ _

/-- For `0 ≤ h` and `0 ≤ p`, `newsvendorLoss h p x S` is nonnegative everywhere. -/
theorem newsvendorLoss_nonneg {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (x S : ℝ) :
    0 ≤ newsvendorLoss h p x S :=
  add_nonneg (mul_nonneg hh (le_max_right _ _)) (mul_nonneg hp (le_max_right _ _))

/-- Pinball check-loss representation: for `0 ≤ h` and `0 ≤ p`,
`newsvendorLoss h p x S = max (h * (S - x)) (p * (x - S))`. -/
theorem newsvendorLoss_eq_max {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (x S : ℝ) :
    newsvendorLoss h p x S = max (h * (S - x)) (p * (x - S)) := by
  rcases le_total x S with hx | hx
  · rw [newsvendorLoss_of_ge hx, eq_comm]
    exact max_eq_left ((mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hx)).trans
      (mul_nonneg hh (sub_nonneg.mpr hx)))
  · rw [newsvendorLoss_of_le hx, eq_comm]
    exact max_eq_right ((mul_nonpos_of_nonneg_of_nonpos hh (sub_nonpos.mpr hx)).trans
      (mul_nonneg hp (sub_nonneg.mpr hx)))

/-- Stop-loss call-hinge decomposition: for all `h, p, x, S : ℝ`,
`newsvendorLoss h p x S = h * (S - x) + (h + p) * max (x - S) 0`. -/
theorem newsvendorLoss_eq_add_max (h p x S : ℝ) :
    newsvendorLoss h p x S = h * (S - x) + (h + p) * max (x - S) 0 := by
  rcases le_total x S with hx | hx
  · rw [newsvendorLoss_of_ge hx, max_eq_right (sub_nonpos.mpr hx), mul_zero, add_zero]
  · rw [newsvendorLoss_of_le hx, max_eq_left (sub_nonneg.mpr hx)]
    ring

/-- Translation invariance of `newsvendorLoss` under simultaneous shift of demand and stock. -/
theorem newsvendorLoss_shift (h p x S c : ℝ) :
    newsvendorLoss h p (x + c) (S + c) = newsvendorLoss h p x S := by
  simp only [newsvendorLoss_apply, add_sub_add_right_eq_sub]

/-- Nonnegative scale homogeneity of `newsvendorLoss` in `(x, S)`. -/
theorem newsvendorLoss_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (h p x S : ℝ) :
    newsvendorLoss h p (c * x) (c * S) = c * newsvendorLoss h p x S := by
  have hm1 : max (c * S - c * x) 0 = c * max (S - x) 0 := by
    rw [← mul_sub, mul_max_of_nonneg (S - x) 0 hc, mul_zero]
  have hm2 : max (c * x - c * S) 0 = c * max (x - S) 0 := by
    rw [← mul_sub, mul_max_of_nonneg (x - S) 0 hc, mul_zero]
  rw [newsvendorLoss_apply, newsvendorLoss_apply, hm1, hm2]
  ring

private lemma abs_newsvendorLoss_sub_le_of_le (h p x : ℝ) {S₁ S₂ : ℝ} (hS : S₁ ≤ S₂) :
    |newsvendorLoss h p x S₁ - newsvendorLoss h p x S₂| ≤ max |h| |p| * |S₁ - S₂| := by
  have hS_abs : |S₁ - S₂| = S₂ - S₁ := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hS)]
  rcases le_total x S₁ with hx₁ | hx₁
  · rw [newsvendorLoss_of_ge hx₁, newsvendorLoss_of_ge (hx₁.trans hS),
      show h * (S₁ - x) - h * (S₂ - x) = h * (S₁ - S₂) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left |h| |p|) (abs_nonneg _)
  · rcases le_total S₂ x with hx₂ | hx₂
    · rw [newsvendorLoss_of_le hx₁, newsvendorLoss_of_le hx₂,
        show p * (x - S₁) - p * (x - S₂) = p * (S₂ - S₁) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hS), hS_abs]
      exact mul_le_mul_of_nonneg_right (le_max_right |h| |p|) (sub_nonneg.mpr hS)
    · rw [newsvendorLoss_of_le hx₁, newsvendorLoss_of_ge hx₂, hS_abs]
      calc |p * (x - S₁) - h * (S₂ - x)|
          ≤ |p * (x - S₁)| + |h * (S₂ - x)| := abs_sub _ _
        _ = |p| * (x - S₁) + |h| * (S₂ - x) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx₁),
              abs_of_nonneg (sub_nonneg.mpr hx₂)]
        _ ≤ max |h| |p| * (x - S₁) + max |h| |p| * (S₂ - x) :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hx₁))
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hx₂))
        _ = max |h| |p| * (S₂ - S₁) := by ring

/-- Global Lipschitz bound of `newsvendorLoss` in the stocking quantity `S`:
`|newsvendorLoss h p x S₁ - newsvendorLoss h p x S₂| ≤ max |h| |p| * |S₁ - S₂|`. -/
theorem abs_newsvendorLoss_sub_le (h p x S₁ S₂ : ℝ) :
    |newsvendorLoss h p x S₁ - newsvendorLoss h p x S₂| ≤ max |h| |p| * |S₁ - S₂| := by
  rcases le_total S₁ S₂ with hS | hS
  · exact abs_newsvendorLoss_sub_le_of_le h p x hS
  · rw [abs_sub_comm (newsvendorLoss h p x S₁), abs_sub_comm S₁ S₂]
    exact abs_newsvendorLoss_sub_le_of_le h p x hS

/-- Global Lipschitz bound of `newsvendorLoss` in the demand argument `x`:
`|newsvendorLoss h p x₁ S - newsvendorLoss h p x₂ S| ≤ max |h| |p| * |x₁ - x₂|`. -/
theorem abs_newsvendorLoss_sub_le_left (h p x₁ x₂ S : ℝ) :
    |newsvendorLoss h p x₁ S - newsvendorLoss h p x₂ S| ≤ max |h| |p| * |x₁ - x₂| := by
  rw [← newsvendorLoss_symm h p x₁ S, ← newsvendorLoss_symm h p x₂ S, max_comm |h| |p|]
  exact abs_newsvendorLoss_sub_le p h S x₁ x₂

/-- For `0 ≤ h`, `0 ≤ p`, and fixed demand `x : ℝ`, `S ↦ newsvendorLoss h p x S` is convex on
`Set.univ`. -/
theorem convexOn_newsvendorLoss {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (x : ℝ) :
    ConvexOn ℝ Set.univ (newsvendorLoss h p x) := by
  have heq : newsvendorLoss h p x =
      (fun S ↦ h • callPayoff x S) + fun S ↦ p • callPayoff S x := by
    ext S
    simp [newsvendorLoss_apply, callPayoff_apply, smul_eq_mul]
  rw [heq]
  exact ((convexOn_callPayoff_right x).smul hh).add ((convexOn_callPayoff_left x).smul hp)

end CoreDefsAndAlgebra

/-! ### 2. Integrability, expectation splitting, regularity, and Rockafellar–Uryasev bridge -/

section IntegrabilityAndBridge

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity, the underage excess demand
`x ↦ max (x - S) 0` is `μ`-integrable for every `S : ℝ`. -/
theorem integrable_max_sub_zero {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    (S : ℝ) : Integrable (fun x ↦ max (x - S) 0) μ := by
  simpa only [callPayoff_def] using integrable_callPayoff_of_integrable_id hμ S

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity, the overage leftover stock
`x ↦ max (S - x) 0` is `μ`-integrable for every `S : ℝ`. -/
theorem integrable_max_zero_sub {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    (S : ℝ) : Integrable (fun x ↦ max (S - x) 0) μ := by
  have heq : (fun x : ℝ ↦ max (S - x) 0) = fun x ↦ (S - x) + max (x - S) 0 := by
    ext x
    rcases le_total x S with hx | hx
    · rw [max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx), add_zero]
    · rw [max_eq_right (sub_nonpos.mpr hx), max_eq_left (sub_nonneg.mpr hx), sub_add_sub_cancel,
        sub_self]
  rw [heq]
  exact ((integrable_const S).sub hμ).add (integrable_max_sub_zero hμ S)

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity, `x ↦ newsvendorLoss h p x S`
is `μ`-integrable for all `h, p, S : ℝ`. -/
theorem integrable_newsvendorLoss {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    (h p S : ℝ) : Integrable (fun x ↦ newsvendorLoss h p x S) μ :=
  ((integrable_max_zero_sub hμ S).const_mul h).add ((integrable_max_sub_zero hμ S).const_mul p)

/-- For `0 ≤ h` and `0 ≤ p`, the expected Newsvendor cost `newsvendorObj μ h p S` is nonnegative. -/
theorem newsvendorObj_nonneg (μ : Measure ℝ) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (S : ℝ) :
    0 ≤ newsvendorObj μ h p S :=
  integral_nonneg fun x ↦ newsvendorLoss_nonneg hh hp x S

/-- Expectation splitting of `newsvendorObj` into expected leftover inventory and expected stockout
under any finite Borel measure `μ` with integrable identity. -/
theorem newsvendorObj_eq_add {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    (h p S : ℝ) :
    newsvendorObj μ h p S = h * (∫ x, max (S - x) 0 ∂μ) + p * ∫ x, max (x - S) 0 ∂μ := by
  simp_rw [newsvendorObj_apply, newsvendorLoss_apply]
  rw [integral_add ((integrable_max_zero_sub hμ S).const_mul h)
    ((integrable_max_sub_zero hμ S).const_mul p), integral_const_mul, integral_const_mul]

/-- Stop-loss call-price representation of `newsvendorObj` under a finite Borel measure `μ` with
integrable identity:
`newsvendorObj μ h p S = h * (μ.real Set.univ * S - ∫ x, x ∂μ) + (h + p) * callPriceMeasure μ S`. -/
theorem newsvendorObj_eq_add_callPriceMeasure {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (h p S : ℝ) :
    newsvendorObj μ h p S =
      h * (μ.real Set.univ * S - ∫ x, x ∂μ) + (h + p) * callPriceMeasure μ S := by
  have hμ' : Integrable (fun x : ℝ ↦ x) μ := hμ
  have h1 : Integrable (fun x ↦ h * (S - x)) μ := ((integrable_const S).sub hμ').const_mul h
  have h2 : Integrable (fun x ↦ (h + p) * max (x - S) 0) μ :=
    (integrable_max_sub_zero hμ S).const_mul (h + p)
  have heq : (fun x ↦ newsvendorLoss h p x S) =
      fun x ↦ h * (S - x) + (h + p) * max (x - S) 0 := by
    ext x; exact newsvendorLoss_eq_add_max h p x S
  rw [newsvendorObj_apply, heq, integral_add h1 h2,
    integral_const_mul, integral_sub (integrable_const S) hμ', integral_const, smul_eq_mul,
    integral_const_mul, callPriceMeasure_apply]
  simp only [callPayoff_apply]

/-- Pushforward law identity: for any `P`-almost-everywhere measurable demand `X : Ω → ℝ`,
`rvNewsvendorObj P X h p S = newsvendorObj (P.map X) h p S`. -/
theorem rvNewsvendorObj_eq_newsvendorObj_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (h p S : ℝ) :
    rvNewsvendorObj P X h p S = newsvendorObj (P.map X) h p S := by
  have hcont : Continuous fun x ↦ newsvendorLoss h p x S := by
    simp_rw [newsvendorLoss_apply]
    fun_prop
  rw [rvNewsvendorObj_apply, newsvendorObj_apply, integral_map hX hcont.aestronglyMeasurable]

private lemma integrable_id_map_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : Integrable X P) : Integrable id (P.map X) :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Random-variable expectation splitting of `rvNewsvendorObj` for integrable `X` on a finite
measure space. -/
theorem rvNewsvendorObj_eq_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) (h p S : ℝ) :
    rvNewsvendorObj P X h p S =
      h * (∫ ω, max (S - X ω) 0 ∂P) + p * ∫ ω, max (X ω - S) 0 ∂P := by
  rw [rvNewsvendorObj_eq_newsvendorObj_map hX.aemeasurable,
    newsvendorObj_eq_add (integrable_id_map_of_integrable hX),
    integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map hX.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]

/-- Global Lipschitz bound for `newsvendorObj` under a finite Borel measure `μ` with integrable
identity:
`|newsvendorObj μ h p S₁ - newsvendorObj μ h p S₂| ≤ max |h| |p| * |S₁ - S₂| * μ.real Set.univ`. -/
theorem abs_newsvendorObj_sub_le_mul_univ {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (h p S₁ S₂ : ℝ) :
    |newsvendorObj μ h p S₁ - newsvendorObj μ h p S₂| ≤
      max |h| |p| * |S₁ - S₂| * μ.real Set.univ := by
  rw [newsvendorObj_apply, newsvendorObj_apply,
    ← integral_sub (integrable_newsvendorLoss hμ h p S₁) (integrable_newsvendorLoss hμ h p S₂)]
  calc |∫ x, (newsvendorLoss h p x S₁ - newsvendorLoss h p x S₂) ∂μ|
      ≤ ∫ x, |newsvendorLoss h p x S₁ - newsvendorLoss h p x S₂| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, (max |h| |p| * |S₁ - S₂|) ∂μ :=
        integral_mono
          ((integrable_newsvendorLoss hμ h p S₁).sub (integrable_newsvendorLoss hμ h p S₂)).abs
          (integrable_const _) fun x ↦ abs_newsvendorLoss_sub_le h p x S₁ S₂
    _ = max |h| |p| * |S₁ - S₂| * μ.real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

/-- Global Lipschitz bound for `newsvendorObj` under a Borel probability measure `μ` with integrable
identity: `|newsvendorObj μ h p S₁ - newsvendorObj μ h p S₂| ≤ max |h| |p| * |S₁ - S₂|`. -/
theorem abs_newsvendorObj_sub_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    (h p S₁ S₂ : ℝ) :
    |newsvendorObj μ h p S₁ - newsvendorObj μ h p S₂| ≤ max |h| |p| * |S₁ - S₂| := by
  simpa only [probReal_univ, mul_one] using abs_newsvendorObj_sub_le_mul_univ hμ h p S₁ S₂

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity, `S ↦ newsvendorObj μ h p S`
is continuous on `ℝ` for all `h, p : ℝ`. -/
theorem continuous_newsvendorObj {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    (h p : ℝ) : Continuous (newsvendorObj μ h p) := by
  let K : ℝ≥0 := ⟨max |h| |p| * μ.real Set.univ,
    mul_nonneg ((abs_nonneg h).trans (le_max_left _ _)) measureReal_nonneg⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun S₁ S₂ ↦ ?_).continuous
  simp only [K, Real.dist_eq]
  calc |newsvendorObj μ h p S₁ - newsvendorObj μ h p S₂|
      ≤ max |h| |p| * |S₁ - S₂| * μ.real Set.univ := abs_newsvendorObj_sub_le_mul_univ hμ h p S₁ S₂
    _ = max |h| |p| * μ.real Set.univ * |S₁ - S₂| := by ring

/-- Under any finite Borel measure `μ` on `ℝ` with integrable identity and `0 ≤ h`, `0 ≤ p`,
`newsvendorObj μ h p` is convex on `Set.univ`. -/
theorem convexOn_newsvendorObj {μ : Measure ℝ} [IsFiniteMeasure μ] (hμ : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (newsvendorObj μ h p) := by
  refine ⟨convex_univ, fun S₁ _ S₂ _ a b ha hb hab ↦ ?_⟩
  simp only [newsvendorObj_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_newsvendorLoss hμ h p S₁).const_mul a)
    ((integrable_newsvendorLoss hμ h p S₂).const_mul b)]
  exact integral_mono (integrable_newsvendorLoss hμ h p (a * S₁ + b * S₂))
    (((integrable_newsvendorLoss hμ h p S₁).const_mul a).add
      ((integrable_newsvendorLoss hμ h p S₂).const_mul b))
    fun x ↦ (convexOn_newsvendorLoss hh hp x).2 (mem_univ S₁) (mem_univ S₂) ha hb hab

/-- Continuity of `S ↦ rvNewsvendorObj P X h p S` for integrable `X` on a finite measure space. -/
theorem continuous_rvNewsvendorObj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (h p : ℝ) :
    Continuous (rvNewsvendorObj P X h p) := by
  have heq : rvNewsvendorObj P X h p = newsvendorObj (P.map X) h p :=
    funext (rvNewsvendorObj_eq_newsvendorObj_map hX.aemeasurable h p)
  rw [heq]
  exact continuous_newsvendorObj (integrable_id_map_of_integrable hX) h p

/-- Convexity of `rvNewsvendorObj P X h p` on `Set.univ` for integrable `X` on a finite measure
space and `0 ≤ h`, `0 ≤ p`. -/
theorem convexOn_rvNewsvendorObj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (rvNewsvendorObj P X h p) := by
  have heq : rvNewsvendorObj P X h p = newsvendorObj (P.map X) h p :=
    funext (rvNewsvendorObj_eq_newsvendorObj_map hX.aemeasurable h p)
  rw [heq]
  exact convexOn_newsvendorObj (integrable_id_map_of_integrable hX) hh hp

/-- **Rockafellar–Uryasev variational bridge for the Newsvendor objective**: for any Borel
probability measure `μ` on `ℝ` with integrable identity, `0 < h`, `0 < p`, and `S : ℝ`,
`newsvendorObj μ h p S = h * rockafellarUryasevObj μ (criticalFractile h p) S - h * ∫ x, x ∂μ`. -/
theorem newsvendorObj_eq_rockafellarUryasevObj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (S : ℝ) :
    newsvendorObj μ h p S =
      h * rockafellarUryasevObj μ (criticalFractile h p) S - h * ∫ x, x ∂μ := by
  rw [newsvendorObj_eq_add_callPriceMeasure hμ, probReal_univ, one_mul,
    rockafellarUryasevObj_eq_add_callPriceMeasure, one_sub_criticalFractile_inv hh hp]
  field_simp [hh.ne']
  ring

/-- At the critical-fractile quantile `μ.quantile (criticalFractile h p)`, the Newsvendor objective
equals `h * (expectedShortfall μ (criticalFractile h p) - ∫ x, x ∂μ)`. -/
theorem newsvendorObj_quantile_eq_expectedShortfall {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    newsvendorObj μ h p (μ.quantile (criticalFractile h p)) =
      h * (expectedShortfall μ (criticalFractile h p) - ∫ x, x ∂μ) := by
  rw [newsvendorObj_eq_rockafellarUryasevObj hμ hh hp, ← valueAtRisk_apply,
    rockafellarUryasevObj_valueAtRisk hμ (criticalFractile_mem_Ioo hh hp)]
  ring

/-- Call-option convex order monotonicity: if `IsCallConvexOrder μ ν` holds between Borel
probability measures on `ℝ` with integrable identity, then `newsvendorObj μ h p S ≤
newsvendorObj ν h p S` for all `0 ≤ h`, `0 ≤ p`, and `S : ℝ`. -/
theorem IsCallConvexOrder.newsvendorObj_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hord : IsCallConvexOrder μ ν) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p)
    (S : ℝ) : newsvendorObj μ h p S ≤ newsvendorObj ν h p S := by
  rw [newsvendorObj_eq_add_callPriceMeasure hord.integrable_left,
    newsvendorObj_eq_add_callPriceMeasure hord.integrable_right,
    probReal_univ, probReal_univ, hord.integral_id_eq]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (hord.callPriceMeasure_le S) (add_nonneg hh hp)) _

/-- Convex stochastic order monotonicity: if `ConvexOrder μ ν` holds on `ℝ`, expected Newsvendor
cost under `μ` never exceeds that under `ν` for `0 ≤ h`, `0 ≤ p`, and `S : ℝ`. -/
theorem ConvexOrder.newsvendorObj_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hord : ConvexOrder μ ν) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p)
    (S : ℝ) : newsvendorObj μ h p S ≤ newsvendorObj ν h p S :=
  hord.isCallConvexOrder.newsvendorObj_le hh hp S

end IntegrabilityAndBridge

/-! ### 3. Critical-fractile global optimality, difference bounds, and minimizer interval -/

section OptimalityAndMinimizerInterval

private lemma newsvendorLoss_sub_eq (h p x S₁ S₂ : ℝ) :
    newsvendorLoss h p x S₂ - newsvendorLoss h p x S₁ =
      h * (S₂ - S₁) + (h + p) * (max (x - S₂) 0 - max (x - S₁) 0) := by
  rw [newsvendorLoss_eq_add_max h p x S₂, newsvendorLoss_eq_add_max h p x S₁]
  ring

private lemma neg_sub_mul_indicator_Ioi_le_max_sub {S₁ S₂ : ℝ} (hS : S₁ ≤ S₂) (x : ℝ) :
    -(S₂ - S₁) * (Set.Ioi S₁).indicator 1 x ≤ max (x - S₂) 0 - max (x - S₁) 0 := by
  by_cases hx₁ : x ∈ Set.Ioi S₁
  · rw [Set.indicator_of_mem hx₁, Pi.one_apply, mul_one,
      max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx₁).le)]
    rcases le_total x S₂ with hx₂ | hx₂
    · rw [max_eq_right (sub_nonpos.mpr hx₂)]; linarith
    · rw [max_eq_left (sub_nonneg.mpr hx₂)]; linarith
  · have hx₁' : x ≤ S₁ := not_lt.mp hx₁
    rw [Set.indicator_of_notMem hx₁, mul_zero, max_eq_right (sub_nonpos.mpr (hx₁'.trans hS)),
      max_eq_right (sub_nonpos.mpr hx₁'), sub_self]

private lemma max_sub_le_neg_sub_mul_indicator_Ici {S₁ S₂ : ℝ} (hS : S₁ ≤ S₂) (x : ℝ) :
    max (x - S₂) 0 - max (x - S₁) 0 ≤ -(S₂ - S₁) * (Set.Ici S₂).indicator 1 x := by
  by_cases hx₂ : x ∈ Set.Ici S₂
  · have hx₂' : S₂ ≤ x := hx₂
    rw [Set.indicator_of_mem hx₂, Pi.one_apply, mul_one,
      max_eq_left (sub_nonneg.mpr hx₂'), max_eq_left (sub_nonneg.mpr (hS.trans hx₂'))]
    linarith
  · have hx₂' : x < S₂ := not_le.mp hx₂
    rw [Set.indicator_of_notMem hx₂, mul_zero, max_eq_right (sub_nonpos.mpr hx₂'.le), zero_sub,
      neg_nonpos]
    exact le_max_right _ _

/-- **Lower incremental CDF difference bound**: for `0 ≤ h`, `0 ≤ p`, a Borel probability measure
`μ` with integrable identity, and `S₁ ≤ S₂`,
`(S₂ - S₁) * ((h + p) * cdf μ S₁ - p) ≤ newsvendorObj μ h p S₂ - newsvendorObj μ h p S₁`. -/
theorem le_newsvendorObj_sub_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) {S₁ S₂ : ℝ} (hS : S₁ ≤ S₂) :
    (S₂ - S₁) * ((h + p) * cdf μ S₁ - p) ≤ newsvendorObj μ h p S₂ - newsvendorObj μ h p S₁ := by
  have hind_int : Integrable ((Set.Ioi S₁).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const 1).indicator measurableSet_Ioi
  have hlow_int : Integrable (fun x ↦ h * (S₂ - S₁) +
      (h + p) * (-(S₂ - S₁) * (Set.Ioi S₁).indicator 1 x)) μ :=
    (integrable_const _).add ((hind_int.const_mul (-(S₂ - S₁))).const_mul (h + p))
  have hmono : ∫ x, (h * (S₂ - S₁) + (h + p) * (-(S₂ - S₁) * (Set.Ioi S₁).indicator 1 x)) ∂μ ≤
      ∫ x, (newsvendorLoss h p x S₂ - newsvendorLoss h p x S₁) ∂μ :=
    integral_mono hlow_int
      ((integrable_newsvendorLoss hμ h p S₂).sub (integrable_newsvendorLoss hμ h p S₁))
      fun x ↦ by
        rw [newsvendorLoss_sub_eq]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left (neg_sub_mul_indicator_Ioi_le_max_sub hS x)
            (add_nonneg hh hp)) _
  rw [integral_add (integrable_const _) ((hind_int.const_mul (-(S₂ - S₁))).const_mul (h + p)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
    integral_indicator_one measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf] at hmono
  rw [newsvendorObj_apply, newsvendorObj_apply,
    ← integral_sub (integrable_newsvendorLoss hμ h p S₂) (integrable_newsvendorLoss hμ h p S₁)]
  linarith

/-- **Sharpened left-limit upper incremental difference bound**: for `0 ≤ h`, `0 ≤ p`, a Borel
probability measure `μ` with integrable identity, and `S₁ ≤ S₂`,
`newsvendorObj μ h p S₂ - newsvendorObj μ h p S₁ ≤ (S₂ - S₁) * ((h + p) * μ.real (Iio S₂) - p)`. -/
theorem newsvendorObj_sub_le_measureReal_Iio_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) {S₁ S₂ : ℝ} (hS : S₁ ≤ S₂) :
    newsvendorObj μ h p S₂ - newsvendorObj μ h p S₁ ≤
      (S₂ - S₁) * ((h + p) * μ.real (Set.Iio S₂) - p) := by
  have hind_int : Integrable ((Set.Ici S₂).indicator (1 : ℝ → ℝ)) μ :=
    (integrable_const 1).indicator measurableSet_Ici
  have hhigh_int : Integrable (fun x ↦ h * (S₂ - S₁) +
      (h + p) * (-(S₂ - S₁) * (Set.Ici S₂).indicator 1 x)) μ :=
    (integrable_const _).add ((hind_int.const_mul (-(S₂ - S₁))).const_mul (h + p))
  have hmono : ∫ x, (newsvendorLoss h p x S₂ - newsvendorLoss h p x S₁) ∂μ ≤
      ∫ x, (h * (S₂ - S₁) + (h + p) * (-(S₂ - S₁) * (Set.Ici S₂).indicator 1 x)) ∂μ :=
    integral_mono
      ((integrable_newsvendorLoss hμ h p S₂).sub (integrable_newsvendorLoss hμ h p S₁)) hhigh_int
      fun x ↦ by
        rw [newsvendorLoss_sub_eq]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left (max_sub_le_neg_sub_mul_indicator_Ici hS x)
            (add_nonneg hh hp)) _
  have hIci : μ.real (Set.Ici S₂) = 1 - μ.real (Set.Iio S₂) := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  rw [integral_add (integrable_const _) ((hind_int.const_mul (-(S₂ - S₁))).const_mul (h + p)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul,
    integral_indicator_one measurableSet_Ici, hIci] at hmono
  rw [newsvendorObj_apply, newsvendorObj_apply,
    ← integral_sub (integrable_newsvendorLoss hμ h p S₂) (integrable_newsvendorLoss hμ h p S₁)]
  linarith

/-- **Upper incremental CDF difference bound**: for `0 ≤ h`, `0 ≤ p`, a Borel probability measure
`μ` with integrable identity, and `S₁ ≤ S₂`,
`newsvendorObj μ h p S₂ - newsvendorObj μ h p S₁ ≤ (S₂ - S₁) * ((h + p) * cdf μ S₂ - p)`. -/
theorem newsvendorObj_sub_le_of_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) {S₁ S₂ : ℝ} (hS : S₁ ≤ S₂) :
    newsvendorObj μ h p S₂ - newsvendorObj μ h p S₁ ≤
      (S₂ - S₁) * ((h + p) * cdf μ S₂ - p) := by
  refine (newsvendorObj_sub_le_measureReal_Iio_of_le hμ hh hp hS).trans ?_
  have hle : μ.real (Set.Iio S₂) ≤ cdf μ S₂ := by
    rw [cdf_eq_real]
    exact measureReal_mono Iio_subset_Iic_self
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hle (add_nonneg hh hp)) p)
    (sub_nonneg.mpr hS)

/-- Explicit `sInf` cumulative-distribution formula for the critical-fractile quantile:
`μ.quantile (criticalFractile h p) = sInf {S : ℝ | p / (p + h) ≤ cdf μ S}`. -/
theorem quantile_criticalFractile_eq_sInf (μ : Measure ℝ) (h p : ℝ) :
    μ.quantile (criticalFractile h p) = sInf {S : ℝ | p / (p + h) ≤ cdf μ S} := by
  rw [Measure.quantile_def, criticalFractile_apply]

/-- **Critical-fractile global optimality (`IsMinOn`)**: for any Borel probability measure `μ` on
`ℝ` with integrable identity and `0 < h`, `0 < p`, the lower quantile
`μ.quantile (criticalFractile h p)` globally minimizes `newsvendorObj μ h p` on `Set.univ`. -/
theorem isMinOn_newsvendorObj_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    IsMinOn (newsvendorObj μ h p) Set.univ (μ.quantile (criticalFractile h p)) := by
  have hru := isMinOn_rockafellarUryasevObj_valueAtRisk hμ (criticalFractile_mem_Ioo hh hp)
  rw [valueAtRisk_apply] at hru
  intro S hS
  simp only [Set.mem_ofPred_eq]
  have hruS : rockafellarUryasevObj μ (criticalFractile h p) (μ.quantile (criticalFractile h p)) ≤
      rockafellarUryasevObj μ (criticalFractile h p) S := hru hS
  rw [newsvendorObj_eq_rockafellarUryasevObj hμ hh hp,
    newsvendorObj_eq_rockafellarUryasevObj hμ hh hp]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hruS hh.le) _

/-- Pointwise optimality inequality for the critical-fractile quantile:
`newsvendorObj μ h p (μ.quantile (criticalFractile h p)) ≤ newsvendorObj μ h p S` for all
`S : ℝ`. -/
theorem newsvendorObj_quantile_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (S : ℝ) :
    newsvendorObj μ h p (μ.quantile (criticalFractile h p)) ≤ newsvendorObj μ h p S :=
  isMinOn_newsvendorObj_quantile hμ hh hp (mem_univ S)

/-- Under call-option convex order `IsCallConvexOrder μ ν`, the minimum Newsvendor expected cost at
`0 < h`, `0 < p` is nondecreasing from `μ` to `ν`. -/
theorem IsCallConvexOrder.newsvendorObj_quantile_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hord : IsCallConvexOrder μ ν) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    newsvendorObj μ h p (μ.quantile (criticalFractile h p)) ≤
      newsvendorObj ν h p (ν.quantile (criticalFractile h p)) :=
  (_root_.ProbabilityTheory.newsvendorObj_quantile_le hord.integrable_left hh hp _).trans
    (hord.newsvendorObj_le hh.le hp.le _)

/-- Under `ConvexOrder μ ν` on `ℝ`, the minimum Newsvendor expected cost at `0 < h`, `0 < p` is
nondecreasing from `μ` to `ν`. -/
theorem ConvexOrder.newsvendorObj_quantile_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hord : ConvexOrder μ ν) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    newsvendorObj μ h p (μ.quantile (criticalFractile h p)) ≤
      newsvendorObj ν h p (ν.quantile (criticalFractile h p)) :=
  hord.isCallConvexOrder.newsvendorObj_quantile_le hh hp

/-- Probability-threshold `sInf` representation of the critical-fractile quantile of a pushforward
demand law `P.map X`:
`(P.map X).quantile (criticalFractile h p) = sInf {S : ℝ | p / (p + h) ≤ P.real {ω | X ω ≤ S}}`. -/
theorem map_quantile_criticalFractile_eq_sInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) (h p : ℝ) :
    (P.map X).quantile (criticalFractile h p) =
      sInf {S : ℝ | p / (p + h) ≤ P.real {ω | X ω ≤ S}} := by
  rw [Measure.quantile_def, criticalFractile_apply]
  congr 1
  ext S
  simp only [Set.mem_ofPred_eq, Measure.cdf_map P X hX.aemeasurable]
  rfl

/-- **Random-variable critical-fractile global optimality (`IsMinOn`)**: for any probability space
`(Ω, P)`, `P`-integrable demand `X : Ω → ℝ`, and `0 < h`, `0 < p`,
`(P.map X).quantile (criticalFractile h p)` globally minimizes `rvNewsvendorObj P X h p`. -/
theorem isMinOn_rvNewsvendorObj_quantile {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {h p : ℝ} (hh : 0 < h)
    (hp : 0 < p) :
    IsMinOn (rvNewsvendorObj P X h p) Set.univ ((P.map X).quantile (criticalFractile h p)) := by
  let _ : IsProbabilityMeasure (P.map X) :=
    isProbabilityMeasure_map_of_aemeasurable hX.aemeasurable
  have heq : rvNewsvendorObj P X h p = newsvendorObj (P.map X) h p :=
    funext (rvNewsvendorObj_eq_newsvendorObj_map hX.aemeasurable h p)
  rw [heq]
  exact isMinOn_newsvendorObj_quantile (integrable_id_map_of_integrable hX) hh hp

/-- Pointwise optimality inequality for `rvNewsvendorObj` at
`(P.map X).quantile (criticalFractile h p)`. -/
theorem rvNewsvendorObj_quantile_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {h p : ℝ} (hh : 0 < h)
    (hp : 0 < p) (S : ℝ) :
    rvNewsvendorObj P X h p ((P.map X).quantile (criticalFractile h p)) ≤
      rvNewsvendorObj P X h p S :=
  isMinOn_rvNewsvendorObj_quantile hX hh hp (mem_univ S)

/-- **Strict left-optimality**: for `0 < h`, `0 < p`, `[IsProbabilityMeasure μ]`, `Integrable id μ`,
and every `S < μ.quantile (criticalFractile h p)`,
`newsvendorObj μ h p (μ.quantile (criticalFractile h p)) < newsvendorObj μ h p S`. -/
theorem newsvendorObj_quantile_lt_of_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) {S : ℝ}
    (hS : S < μ.quantile (criticalFractile h p)) :
    newsvendorObj μ h p (μ.quantile (criticalFractile h p)) < newsvendorObj μ h p S := by
  have hβ := criticalFractile_mem_Ioo hh hp
  let u := (S + μ.quantile (criticalFractile h p)) / 2
  have hSu : S < u := by dsimp [u]; linarith
  have huq : u < μ.quantile (criticalFractile h p) := by dsimp [u]; linarith
  have hcdf_lt : cdf μ u < p / (p + h) := by
    rw [← criticalFractile_apply]
    exact (Measure.lt_quantile_iff μ hβ.1 hβ.2).mp huq
  have hslope_neg : (h + p) * cdf μ u - p < 0 := by
    have hmul := mul_lt_mul_of_pos_left hcdf_lt (show 0 < p + h by linarith)
    rw [mul_div_cancel₀ _ (by linarith : p + h ≠ 0)] at hmul
    linarith
  have hdiff := newsvendorObj_sub_le_of_le hμ hh.le hp.le hSu.le
  have hneg : (u - S) * ((h + p) * cdf μ u - p) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hSu) hslope_neg
  exact (newsvendorObj_quantile_le hμ hh hp u).trans_lt (by linarith)

/-- **Strict right-optimality above the upper quantile**: for `0 < h`, `0 < p`,
`[IsProbabilityMeasure μ]`, `Integrable id μ`, and `μ.upperQuantile (criticalFractile h p) < S`,
`newsvendorObj μ h p (μ.quantile (criticalFractile h p)) < newsvendorObj μ h p S`. -/
theorem newsvendorObj_quantile_lt_of_upperQuantile_lt {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) {S : ℝ}
    (hS : μ.upperQuantile (criticalFractile h p) < S) :
    newsvendorObj μ h p (μ.quantile (criticalFractile h p)) < newsvendorObj μ h p S := by
  have hβ := criticalFractile_mem_Ioo hh hp
  have hIio : criticalFractile h p < μ.real (Set.Iio S) :=
    (Measure.upperQuantile_lt_iff μ hβ.1 hβ.2).mp hS
  have hex : ∃ u < S, criticalFractile h p < cdf μ u := by
    by_contra! hall
    exact hIio.not_ge ((Measure.measureReal_Iio_le_iff_forall_cdf_le μ).mpr hall)
  obtain ⟨u, huS, hcdf_gt⟩ := hex
  rw [criticalFractile_apply] at hcdf_gt
  have hslope_pos : 0 < (h + p) * cdf μ u - p := by
    have hmul := mul_lt_mul_of_pos_left hcdf_gt (show 0 < p + h by linarith)
    rw [mul_div_cancel₀ _ (by linarith : p + h ≠ 0)] at hmul
    linarith
  have hdiff := le_newsvendorObj_sub_of_le hμ hh.le hp.le huS.le
  have hpos : 0 < (S - u) * ((h + p) * cdf μ u - p) :=
    mul_pos (sub_pos.mpr huS) hslope_pos
  exact (newsvendorObj_quantile_le hμ hh hp u).trans_lt (by linarith)

/-- **Least global minimizer**: `μ.quantile (criticalFractile h p)` is the least element of the set
of global minimizers `{S : ℝ | IsMinOn (newsvendorObj μ h p) Set.univ S}`. -/
theorem isLeast_minimizers_newsvendorObj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    IsLeast {S : ℝ | IsMinOn (newsvendorObj μ h p) Set.univ S}
      (μ.quantile (criticalFractile h p)) := by
  refine ⟨isMinOn_newsvendorObj_quantile hμ hh hp, fun S hmin ↦ le_of_not_gt fun hlt ↦ ?_⟩
  exact (newsvendorObj_quantile_lt_of_lt hμ hh hp hlt).not_ge
    (hmin (mem_univ (μ.quantile (criticalFractile h p))))

/-- **Complete characterization of global Newsvendor minimizers**: for `0 < h`, `0 < p`,
`[IsProbabilityMeasure μ]`, and `Integrable id μ`, `S : ℝ` globally minimizes `newsvendorObj μ h p`
on `Set.univ` if and only if `criticalFractile h p ≤ cdf μ S` and
`∀ u < S, cdf μ u ≤ criticalFractile h p`. -/
theorem isMinOn_newsvendorObj_iff {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : Integrable id μ)
    {h p : ℝ} (hh : 0 < h) (hp : 0 < p) {S : ℝ} :
    IsMinOn (newsvendorObj μ h p) Set.univ S ↔
      criticalFractile h p ≤ cdf μ S ∧ ∀ u < S, cdf μ u ≤ criticalFractile h p := by
  have hβ := criticalFractile_mem_Ioo hh hp
  set q := μ.quantile (criticalFractile h p)
  refine ⟨fun hmin ↦ ⟨?_, fun u huS ↦ le_of_not_gt fun hgt ↦ ?_⟩, fun ⟨hcdf, hleft⟩ t _ ↦ ?_⟩
  · exact (Measure.quantile_le_iff μ hβ.1 hβ.2).mp
      ((isLeast_minimizers_newsvendorObj hμ hh hp).2 hmin)
  · rw [criticalFractile_apply] at hgt
    have hslope_pos : 0 < (h + p) * cdf μ u - p := by
      have hmul := mul_lt_mul_of_pos_left hgt (show 0 < p + h by linarith)
      rw [mul_div_cancel₀ _ (by linarith : p + h ≠ 0)] at hmul
      linarith
    have hdiff := le_newsvendorObj_sub_of_le hμ hh.le hp.le huS.le
    have hpos : 0 < (S - u) * ((h + p) * cdf μ u - p) :=
      mul_pos (sub_pos.mpr huS) hslope_pos
    exact (hmin (mem_univ u)).not_gt (by linarith)
  · have hqS : q ≤ S := (Measure.quantile_le_iff μ hβ.1 hβ.2).mpr hcdf
    have hIio : μ.real (Set.Iio S) ≤ p / (p + h) := by
      rw [← criticalFractile_apply]
      exact (Measure.measureReal_Iio_le_iff_forall_cdf_le μ).mpr hleft
    have hslope_nonpos : (h + p) * μ.real (Set.Iio S) - p ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hIio (show (0 : ℝ) ≤ p + h by linarith)
      rw [mul_div_cancel₀ _ (by linarith : p + h ≠ 0)] at hmul
      linarith
    have hdiff := newsvendorObj_sub_le_measureReal_Iio_of_le hμ hh.le hp.le hqS
    have hnonpos : (S - q) * ((h + p) * μ.real (Set.Iio S) - p) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqS) hslope_nonpos
    exact (show newsvendorObj μ h p S ≤ newsvendorObj μ h p q by linarith).trans
      (newsvendorObj_quantile_le hμ hh hp t)

/-- Closed-interval form of the global minimizer set:
`{S : ℝ | IsMinOn (newsvendorObj μ h p) Set.univ S} =
  Set.Icc (μ.quantile (criticalFractile h p)) (μ.upperQuantile (criticalFractile h p))`. -/
theorem setOf_isMinOn_newsvendorObj_eq_Icc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    {S : ℝ | IsMinOn (newsvendorObj μ h p) Set.univ S} =
      Set.Icc (μ.quantile (criticalFractile h p)) (μ.upperQuantile (criticalFractile h p)) := by
  have hβ := criticalFractile_mem_Ioo hh hp
  ext S
  rw [Set.mem_ofPred_eq, isMinOn_newsvendorObj_iff hμ hh hp, Set.mem_Icc,
    Measure.quantile_le_iff μ hβ.1 hβ.2, Measure.le_upperQuantile_iff μ hβ.1 hβ.2,
    Measure.measureReal_Iio_le_iff_forall_cdf_le μ]

/-- **Greatest global minimizer**: `μ.upperQuantile (criticalFractile h p)` is the greatest element
of `{S : ℝ | IsMinOn (newsvendorObj μ h p) Set.univ S}`. -/
theorem isGreatest_minimizers_newsvendorObj {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    IsGreatest {S : ℝ | IsMinOn (newsvendorObj μ h p) Set.univ S}
      (μ.upperQuantile (criticalFractile h p)) := by
  have hβ := criticalFractile_mem_Ioo hh hp
  rw [setOf_isMinOn_newsvendorObj_eq_Icc hμ hh hp]
  exact isGreatest_Icc (Measure.quantile_le_upperQuantile μ hβ.1 hβ.2)

/-- Random-variable least global minimizer: `(P.map X).quantile (criticalFractile h p)` is the least
global minimizer of `rvNewsvendorObj P X h p`. -/
theorem isLeast_minimizers_rvNewsvendorObj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {h p : ℝ} (hh : 0 < h)
    (hp : 0 < p) :
    IsLeast {S : ℝ | IsMinOn (rvNewsvendorObj P X h p) Set.univ S}
      ((P.map X).quantile (criticalFractile h p)) := by
  let _ : IsProbabilityMeasure (P.map X) :=
    isProbabilityMeasure_map_of_aemeasurable hX.aemeasurable
  have heq : rvNewsvendorObj P X h p = newsvendorObj (P.map X) h p :=
    funext (rvNewsvendorObj_eq_newsvendorObj_map hX.aemeasurable h p)
  rw [heq]
  exact isLeast_minimizers_newsvendorObj (integrable_id_map_of_integrable hX) hh hp

/-- Random-variable minimizer characterization for `rvNewsvendorObj P X h p` in terms of
tail-probability thresholds `P.real {ω | X ω ≤ S}`. -/
theorem isMinOn_rvNewsvendorObj_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {h p : ℝ} (hh : 0 < h)
    (hp : 0 < p) {S : ℝ} :
    IsMinOn (rvNewsvendorObj P X h p) Set.univ S ↔
      criticalFractile h p ≤ P.real {ω | X ω ≤ S} ∧
        ∀ u < S, P.real {ω | X ω ≤ u} ≤ criticalFractile h p := by
  let _ : IsProbabilityMeasure (P.map X) :=
    isProbabilityMeasure_map_of_aemeasurable hX.aemeasurable
  have heq : rvNewsvendorObj P X h p = newsvendorObj (P.map X) h p :=
    funext (rvNewsvendorObj_eq_newsvendorObj_map hX.aemeasurable h p)
  rw [heq, isMinOn_newsvendorObj_iff (integrable_id_map_of_integrable hX) hh hp,
    Measure.cdf_map P X hX.aemeasurable S]
  refine and_congr_right' (forall₂_congr fun u _ ↦ ?_)
  rw [Measure.cdf_map P X hX.aemeasurable u]
  rfl

end OptimalityAndMinimizerInterval

/-! ### 4. Concrete discrete plateau non-uniqueness and continuous uniform uniqueness witnesses -/

section ConcreteWitnesses

/-- The symmetric two-point measure `(1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) •
Measure.dirac 2` on `ℝ` is a probability measure. -/
theorem isProbabilityMeasure_two_point_zero_two :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)) := by
  refine ⟨?_⟩
  rw [FunLike.coe_add, Pi.add_apply, _root_.smul_apply, _root_.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _)]
  simp [ENNReal.inv_two_add_inv_two]

/-- The identity map on `ℝ` is integrable under
`(1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac 2`. -/
theorem integrable_id_two_point_zero_two :
    Integrable id
      ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)

/-- Explicit piecewise-linear evaluation of `newsvendorObj` on the two-point law
`(1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac 2` at `h = 1, p = 1`:
`newsvendorObj μ 1 1 S = (|S| + |S - 2|) / 2`. -/
theorem newsvendorObj_two_point_zero_two (S : ℝ) :
    newsvendorObj
      ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)) 1 1 S =
        (|S| + |S - 2|) / 2 := by
  let _ := isProbabilityMeasure_two_point_zero_two
  have hint0 : Integrable (fun x ↦ newsvendorLoss 1 1 x S)
      ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hint2 : Integrable (fun x ↦ newsvendorLoss 1 1 x S)
      ((1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have habs : ∀ a : ℝ, newsvendorLoss 1 1 a S = |S - a| := fun a ↦ by
    rcases le_total a S with ha | ha
    · rw [newsvendorLoss_of_ge ha, one_mul, abs_of_nonneg (sub_nonneg.mpr ha)]
    · rw [newsvendorLoss_of_le ha, one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha)]
  rw [newsvendorObj_apply, integral_add_measure hint0 hint2, integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac, habs 0, habs 2, sub_zero,
    NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]
  push_cast
  ring

/-- Cumulative distribution function of
`(1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac 2`. -/
theorem cdf_two_point_zero_two (S : ℝ) :
    cdf ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)) S =
      if S < 0 then 0 else if S < 2 then 1 / 2 else 1 := by
  let _ := isProbabilityMeasure_two_point_zero_two
  rw [cdf_eq_real, measureReal_def, FunLike.coe_add, Pi.add_apply,
    _root_.smul_apply, _root_.smul_apply,
    Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic,
    Set.indicator_apply, Set.indicator_apply]
  simp only [Set.mem_Iic, Pi.one_apply]
  rcases lt_or_ge S 0 with h0 | h0
  · have h0' : ¬ (0 : ℝ) ≤ S := not_le.mpr h0
    have h2' : ¬ (2 : ℝ) ≤ S := by linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2'),
      ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
    simp
  · rcases lt_or_ge S 2 with h2 | h2
    · have h2' : ¬ (2 : ℝ) ≤ S := not_le.mpr h2
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2'),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h0)),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
      simp
    · have h0' : (0 : ℝ) ≤ S := by linarith
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h0')),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h2))]
      simp [ENNReal.inv_two_add_inv_two]

/-- For the two-point law `(1 / 2 : ℝ≥0) • Measure.dirac 0 + (1 / 2 : ℝ≥0) • Measure.dirac 2`,
the median (lower quantile at `1 / 2`) equals `0`. -/
theorem quantile_two_point_zero_two_half :
    ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) +
      (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)).quantile (1 / 2) = 0 := by
  let μ := (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)
  have hle : μ.quantile (1 / 2) ≤ 0 := by
    rw [Measure.quantile_le_iff μ (by norm_num) (by norm_num), cdf_two_point_zero_two]
    norm_num
  have hge : 0 ≤ μ.quantile (1 / 2) := by
    by_contra! hlt
    have hval := Measure.le_cdf_quantile μ (t := 1 / 2) (by norm_num)
    rw [cdf_two_point_zero_two, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hval
    linarith
  exact le_antisymm hle hge

/-- At the least minimizer `0`, the two-point Newsvendor objective at `h = 1, p = 1` equals `1`. -/
theorem newsvendorObj_two_point_zero_two_zero :
    newsvendorObj
      ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ))
      1 1 0 = 1 := by
  rw [newsvendorObj_two_point_zero_two]
  norm_num

/-- At `μ.quantile (criticalFractile 1 1)`, the two-point Newsvendor objective equals `1`. -/
theorem newsvendorObj_two_point_zero_two_quantile :
    let μ := (1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)
    newsvendorObj μ 1 1 (μ.quantile (criticalFractile 1 1)) = 1 := by
  dsimp only
  rw [criticalFractile_self one_ne_zero, quantile_two_point_zero_two_half,
    newsvendorObj_two_point_zero_two_zero]

/-- **Flat-plateau non-uniqueness witness**: for `(1 / 2 : ℝ≥0) • Measure.dirac 0 +
(1 / 2 : ℝ≥0) • Measure.dirac 2` at `h = 1, p = 1`, the set of global minimizers is the closed
plateau interval `Set.Icc 0 2`. -/
theorem setOf_isMinOn_newsvendorObj_two_point_zero_two :
    {S : ℝ | IsMinOn (newsvendorObj
      ((1 / 2 : ℝ≥0) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0) • Measure.dirac (2 : ℝ)) 1 1)
      Set.univ S} = Set.Icc 0 2 := by
  let _ := isProbabilityMeasure_two_point_zero_two
  ext S
  rw [Set.mem_ofPred_eq, isMinOn_newsvendorObj_iff integrable_id_two_point_zero_two
    zero_lt_one zero_lt_one, criticalFractile_self one_ne_zero, Set.mem_Icc]
  refine ⟨fun ⟨hcdf, hleft⟩ ↦ ⟨?_, ?_⟩, fun ⟨h0, h2⟩ ↦ ⟨?_, fun u huS ↦ ?_⟩⟩
  · by_contra! hneg
    rw [cdf_two_point_zero_two, ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)] at hcdf
    linarith
  · by_contra! hgt2
    have hmid := hleft ((2 + S) / 2) (by linarith)
    rw [cdf_two_point_zero_two,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith))] at hmid
    linarith
  · rw [cdf_two_point_zero_two, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr h0))]
    split_ifs <;> norm_num
  · rw [cdf_two_point_zero_two]
    split_ifs with hu0 hu2
    · norm_num
    · norm_num
    · exfalso; linarith

/-- Identification of Lebesgue measure restricted to `[0, 1]` with
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem restrict_Icc_zero_one_eq_uniformMeasure :
    volume.restrict (Set.Icc (0 : ℝ) 1) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc.symm

/-- `volume.restrict (Set.Icc (0 : ℝ) 1)` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_restrict_Icc_zero_one :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  rw [restrict_Icc_zero_one_eq_uniformMeasure]
  infer_instance

/-- The identity map on `ℝ` is integrable under `volume.restrict (Set.Icc (0 : ℝ) 1)`. -/
theorem integrable_id_restrict_Icc_zero_one :
    Integrable id (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  continuous_id.integrableOn_Icc

/-- For `0 < h` and `0 < p`, the critical-fractile quantile of `volume.restrict (Set.Icc (0 : ℝ) 1)`
equals `criticalFractile h p`. -/
theorem quantile_restrict_Icc_zero_one_criticalFractile {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).quantile (criticalFractile h p) =
      criticalFractile h p := by
  rw [restrict_Icc_zero_one_eq_uniformMeasure,
    TauCeti.Probability.quantile_uniformMeasure zero_lt_one (criticalFractile_mem_Ioo hh hp)]
  ring

/-- **Continuous uniform uniqueness characterization**: for `volume.restrict (Set.Icc (0 : ℝ) 1)`
and `0 < h`, `0 < p`, `S : ℝ` globally minimizes `newsvendorObj` on `Set.univ` if and only if
`S = criticalFractile h p`. -/
theorem isMinOn_newsvendorObj_restrict_Icc_zero_one_iff {h p : ℝ} (hh : 0 < h) (hp : 0 < p)
    {S : ℝ} :
    IsMinOn (newsvendorObj (volume.restrict (Set.Icc (0 : ℝ) 1)) h p) Set.univ S ↔
      S = criticalFractile h p := by
  let _ := isProbabilityMeasure_restrict_Icc_zero_one
  have hβ := criticalFractile_mem_Ioo hh hp
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hge : criticalFractile h p ≤ S := by
      have hleast := (isLeast_minimizers_newsvendorObj integrable_id_restrict_Icc_zero_one
        hh hp).2 hmin
      rwa [quantile_restrict_Icc_zero_one_criticalFractile hh hp] at hleast
    refine le_antisymm ?_ hge
    by_contra! hgt
    have hleft := ((isMinOn_newsvendorObj_iff integrable_id_restrict_Icc_zero_one
      hh hp).mp hmin).2
    rcases le_or_gt S 1 with hS1 | hS1
    · let u := (criticalFractile h p + S) / 2
      have huS : u < S := by dsimp [u]; linarith
      have hu0 : ¬ u ≤ 0 := by dsimp [u]; linarith [hβ.1]
      have hu1 : ¬ 1 ≤ u := by dsimp [u]; linarith
      have hcdf_u := hleft u huS
      rw [restrict_Icc_zero_one_eq_uniformMeasure,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hu1),
        sub_zero, sub_zero, div_one] at hcdf_u
      dsimp [u] at hcdf_u
      linarith
    · have hcdf_1 := hleft 1 hS1
      rw [restrict_Icc_zero_one_eq_uniformMeasure,
        TauCeti.Probability.cdf_uniformMeasure zero_lt_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num)),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)] at hcdf_1
      linarith [hβ.2]
  · rintro rfl
    rw [← quantile_restrict_Icc_zero_one_criticalFractile hh hp]
    exact isMinOn_newsvendorObj_quantile integrable_id_restrict_Icc_zero_one hh hp

/-- Singleton minimizer set `{criticalFractile h p}` for `volume.restrict (Set.Icc (0 : ℝ) 1)` at
`0 < h`, `0 < p`. -/
theorem setOf_isMinOn_newsvendorObj_restrict_Icc_zero_one {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    {S : ℝ | IsMinOn (newsvendorObj (volume.restrict (Set.Icc (0 : ℝ) 1)) h p) Set.univ S} =
      {criticalFractile h p} := by
  ext S
  simp [isMinOn_newsvendorObj_restrict_Icc_zero_one_iff hh hp]

/-- Unique existence of the global Newsvendor minimizer for `volume.restrict (Set.Icc (0 : ℝ) 1)` at
`0 < h`, `0 < p`. -/
theorem existsUnique_isMinOn_newsvendorObj_restrict_Icc_zero_one {h p : ℝ} (hh : 0 < h)
    (hp : 0 < p) :
    ∃! S : ℝ, IsMinOn (newsvendorObj (volume.restrict (Set.Icc (0 : ℝ) 1)) h p) Set.univ S :=
  ⟨criticalFractile h p, (isMinOn_newsvendorObj_restrict_Icc_zero_one_iff hh hp).mpr rfl,
    fun _ hS ↦ (isMinOn_newsvendorObj_restrict_Icc_zero_one_iff hh hp).mp hS⟩

/-- Closed-form minimum expected Newsvendor cost `h * p / (2 * (p + h))` on
`volume.restrict (Set.Icc (0 : ℝ) 1)` for `0 < h`, `0 < p`. -/
theorem newsvendorObj_restrict_Icc_zero_one_criticalFractile {h p : ℝ} (hh : 0 < h) (hp : 0 < p) :
    newsvendorObj (volume.restrict (Set.Icc (0 : ℝ) 1)) h p (criticalFractile h p) =
      h * p / (2 * (p + h)) := by
  let _ := isProbabilityMeasure_restrict_Icc_zero_one
  have hβ := criticalFractile_mem_Ioo hh hp
  have hq := quantile_restrict_Icc_zero_one_criticalFractile hh hp
  conv_lhs => rw [← hq]
  rw [newsvendorObj_quantile_eq_expectedShortfall integrable_id_restrict_Icc_zero_one hh hp,
    restrict_Icc_zero_one_eq_uniformMeasure,
    TauCeti.Probability.integral_id_uniformMeasure zero_lt_one, expectedShortfall_apply]
  have hcongr : ∫ u in Set.Ioo (criticalFractile h p) 1,
      (TauCeti.Probability.uniformMeasure 0 1).quantile u =
      ∫ u in Set.Ioo (criticalFractile h p) 1, u :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [TauCeti.Probability.quantile_uniformMeasure zero_lt_one ⟨hβ.1.trans hu.1, hu.2⟩]
      ring
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hβ.2.le,
    integral_id, one_sub_criticalFractile_inv hh hp, criticalFractile_apply]
  field_simp [hh.ne', (show p + h ≠ 0 by linarith)]
  ring

end ConcreteWitnesses

end ProbabilityTheory
