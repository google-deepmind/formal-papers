module

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Ben–Tal–Hochman Mean–MAD Extremal Bounds on Bounded Intervals

This module formalizes the exact moment-ambiguity feasibility characterization and extremal
expectation theorem of Ben–Tal and Hochman (1972, Theorem 3) for probability distributions
supported on a bounded closed interval `[a, b]` with prescribed mean `μ` and mean absolute
deviation (MAD) `σ = ∫ y, |y - μ| ∂Q`:

1. **Mean–MAD ambiguity set and moment integrability**: `Optimization.meanMADAmbiguity`,
   membership characterization, and automatic `Q`-integrability of the identity, absolute
   deviation, and positive/negative deviation functions.
2. **Canonical three-point extremal measure**: `Optimization.meanMADWeights` and
   `Optimization.meanMADThreePointMeasure` supported on `{a, μ, b}` via
   `MeasureTheory.finiteProbMeasure`, with weight-vector and integration APIs.
3. **Half-deviation identities and feasibility characterization**: every `Q ∈ meanMADAmbiguity`
   satisfies `∫ y, max (y - μ) 0 ∂Q = σ / 2 = ∫ y, max (μ - y) 0 ∂Q`; for `a < μ < b`,
   `meanMADAmbiguity a b μ σ` is nonempty if and only if `0 ≤ σ` and
   `σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1`.
4. **Automatic integrability and extremal bounds for concave and convex objectives**: every
   `ConcaveOn ℝ (Set.Icc a b) g` (without any auxiliary continuity or measurability assumption)
   is bounded between `min (g a) (g b)` and `2 * g ((a + b) / 2) - min (g a) (g b)` on
   `Set.Icc a b`, is continuous on `Set.Ioo a b`, and is `Q`-integrable for every finite measure
   supported on `Set.Icc a b`. Combining its piecewise-affine minorant at `{a, μ, b}` with the
   half-deviation identities proves that `meanMADThreePointMeasure a b μ σ` minimizes `∫ g ∂Q`
   over `meanMADAmbiguity a b μ σ` for concave `g` and maximizes `∫ g ∂Q` for convex `g`.
5. **Non-vacuity and sharpness witnesses**: an asymmetric strictly curved witness on `[0, 3]` with
   `μ = 1`, `σ = 1` separating an interior feasible measure from the extremal three-point optimum,
   and a sharpness witness at `σ = 3 / 2` where individual side-weight bounds hold yet the
   combined Ben–Tal–Hochman bound fails and `meanMADAmbiguity 0 3 1 (3 / 2) = ∅`.

## Main declarations

- `Optimization.meanMADAmbiguity`, `Optimization.meanMADAmbiguity_def`,
  `Optimization.mem_meanMADAmbiguity_iff`,
  `Optimization.isProbabilityMeasure_of_mem_meanMADAmbiguity`,
  `Optimization.compl_Icc_eq_zero_of_mem_meanMADAmbiguity`,
  `Optimization.integral_id_of_mem_meanMADAmbiguity`,
  `Optimization.integral_abs_sub_of_mem_meanMADAmbiguity`,
  `Optimization.integrable_id_of_mem_meanMADAmbiguity`,
  `Optimization.integrable_abs_sub_of_mem_meanMADAmbiguity`,
  `Optimization.integrable_max_sub_zero_of_mem_meanMADAmbiguity`,
  `Optimization.integrable_max_zero_sub_of_mem_meanMADAmbiguity`.
- `Optimization.meanMADWeights`, `Optimization.meanMADWeights_def`,
  `Optimization.meanMADWeights_apply`, `Optimization.meanMADWeights_zero`,
  `Optimization.meanMADWeights_one`, `Optimization.meanMADWeights_two`,
  `Optimization.sum_meanMADWeights`, `Optimization.isWeightVec_meanMADWeights`,
  `Optimization.meanMADThreePointMeasure`, `Optimization.meanMADThreePointMeasure_def`,
  `Optimization.meanMADThreePointMeasure_apply`,
  `Optimization.instIsFiniteMeasureMeanMADThreePointMeasure`,
  `Optimization.isProbabilityMeasure_meanMADThreePointMeasure`,
  `Optimization.integral_meanMADThreePointMeasure`.
- `Optimization.integral_max_sub_zero_of_mem_meanMADAmbiguity`,
  `Optimization.integral_max_zero_sub_of_mem_meanMADAmbiguity`,
  `Optimization.mad_nonneg_of_mem_meanMADAmbiguity`,
  `Optimization.mad_weight_sum_le_one_of_mem_meanMADAmbiguity`,
  `Optimization.mad_feasible_of_mem_meanMADAmbiguity`,
  `Optimization.meanMADThreePointMeasure_mem_meanMADAmbiguity`,
  `Optimization.nonempty_meanMADAmbiguity_iff`.
- `Optimization.mem_Icc_of_concaveOn_Icc`,
  `Optimization.aestronglyMeasurable_of_concaveOn_Icc`,
  `Optimization.integrable_of_concaveOn_Icc`, `Optimization.integrable_of_convexOn_Icc`,
  `Optimization.piecewise_affine_le_of_concaveOn_Icc`,
  `Optimization.le_piecewise_affine_of_convexOn_Icc`,
  `Optimization.integral_meanMADThreePointMeasure_le_of_concaveOn`,
  `Optimization.isLeast_integral_meanMADAmbiguity_of_concaveOn`,
  `Optimization.sInf_integral_meanMADAmbiguity_of_concaveOn`,
  `Optimization.sInf_integral_meanMADAmbiguity_eq_of_concaveOn`,
  `Optimization.integral_le_meanMADThreePointMeasure_of_convexOn`,
  `Optimization.isGreatest_integral_meanMADAmbiguity_of_convexOn`,
  `Optimization.sSup_integral_meanMADAmbiguity_of_convexOn`,
  `Optimization.sSup_integral_meanMADAmbiguity_eq_of_convexOn`.
- `Optimization.meanMAD_concave_extremal_witness`,
  `Optimization.meanMAD_infeasible_excess_mad_witness`.

## References

* Panayotis P. Papavassilopoulos, Grani A. Hanasusanto, Yijie Wang, *A Distributionally Robust
  Optimization Approach to Quick Response Models under Demand Uncertainty*, arXiv:2508.00541
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set

namespace Optimization

/-! ### 1. Mean–MAD Ambiguity Set and Moment Integrability -/

section AmbiguitySet

/-- The Ben–Tal–Hochman mean–MAD ambiguity set on `[a, b]` with mean `μ` and mean absolute
deviation `σ`: Borel probability measures `Q` on `ℝ` supported on `Set.Icc a b` satisfying
`∫ y, y ∂Q = μ` and `∫ y, |y - μ| ∂Q = σ`. -/
def meanMADAmbiguity (a b μ σ : ℝ) : Set (Measure ℝ) :=
  {Q | IsProbabilityMeasure Q ∧ Q (Set.Icc a b)ᶜ = 0 ∧
    ∫ y, y ∂Q = μ ∧ ∫ y, |y - μ| ∂Q = σ}

/-- Definitional formula for `Optimization.meanMADAmbiguity`. -/
theorem meanMADAmbiguity_def (a b μ σ : ℝ) :
    meanMADAmbiguity a b μ σ =
      {Q | IsProbabilityMeasure Q ∧ Q (Set.Icc a b)ᶜ = 0 ∧
        ∫ y, y ∂Q = μ ∧ ∫ y, |y - μ| ∂Q = σ} := by
  rfl

/-- Characterization of membership in `Optimization.meanMADAmbiguity`. -/
@[simp, grind =]
theorem mem_meanMADAmbiguity_iff {a b μ σ : ℝ} {Q : Measure ℝ} :
    Q ∈ meanMADAmbiguity a b μ σ ↔
      IsProbabilityMeasure Q ∧ Q (Set.Icc a b)ᶜ = 0 ∧
        ∫ y, y ∂Q = μ ∧ ∫ y, |y - μ| ∂Q = σ := by
  rfl

/-- Every measure in `Optimization.meanMADAmbiguity` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) : IsProbabilityMeasure Q :=
  hQ.1

/-- Every measure in `Optimization.meanMADAmbiguity a b μ σ` assigns zero mass outside
`Set.Icc a b`. -/
theorem compl_Icc_eq_zero_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) : Q (Set.Icc a b)ᶜ = 0 :=
  hQ.2.1

/-- Every measure in `Optimization.meanMADAmbiguity a b μ σ` has first moment `μ`. -/
theorem integral_id_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) : ∫ y, y ∂Q = μ :=
  hQ.2.2.1

/-- Every measure in `Optimization.meanMADAmbiguity a b μ σ` has mean absolute deviation `σ`
around `μ`. -/
theorem integral_abs_sub_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) : ∫ y, |y - μ| ∂Q = σ :=
  hQ.2.2.2

/-- The identity function `fun y : ℝ ↦ y` is integrable against every measure in
`Optimization.meanMADAmbiguity`. -/
theorem integrable_id_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) : Integrable (fun y : ℝ ↦ y) Q := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanMADAmbiguity hQ
  exact Integrable.of_mem_Icc a b measurable_id.aemeasurable (ae_iff.mpr hQ.2.1)

/-- The absolute deviation `fun y : ℝ ↦ |y - μ|` is integrable against every measure in
`Optimization.meanMADAmbiguity`. -/
theorem integrable_abs_sub_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) : Integrable (fun y : ℝ ↦ |y - μ|) Q := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanMADAmbiguity hQ
  exact ((integrable_id_of_mem_meanMADAmbiguity hQ).sub (integrable_const μ)).abs

private lemma max_sub_zero_eq (x : ℝ) : max x 0 = (x + |x|) / 2 := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, abs_of_nonpos hx]; ring
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring

/-- The positive deviation `fun y : ℝ ↦ max (y - μ) 0` is integrable against every measure in
`Optimization.meanMADAmbiguity`. -/
theorem integrable_max_sub_zero_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) : Integrable (fun y : ℝ ↦ max (y - μ) 0) Q := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanMADAmbiguity hQ
  have hfun : (fun y : ℝ ↦ max (y - μ) 0) = fun y : ℝ ↦ ((y - μ) + |y - μ|) / 2 :=
    funext fun y ↦ max_sub_zero_eq (y - μ)
  rw [hfun]
  exact (((integrable_id_of_mem_meanMADAmbiguity hQ).sub (integrable_const μ)).add
    (integrable_abs_sub_of_mem_meanMADAmbiguity hQ)).div_const 2

/-- The negative deviation `fun y : ℝ ↦ max (μ - y) 0` is integrable against every measure in
`Optimization.meanMADAmbiguity`. -/
theorem integrable_max_zero_sub_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) : Integrable (fun y : ℝ ↦ max (μ - y) 0) Q := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanMADAmbiguity hQ
  have hfun : (fun y : ℝ ↦ max (μ - y) 0) = fun y : ℝ ↦ ((μ - y) + |y - μ|) / 2 :=
    funext fun y ↦ by rw [max_sub_zero_eq (μ - y), abs_sub_comm]
  rw [hfun]
  exact (((integrable_const μ).sub (integrable_id_of_mem_meanMADAmbiguity hQ)).add
    (integrable_abs_sub_of_mem_meanMADAmbiguity hQ)).div_const 2

end AmbiguitySet

/-! ### 2. Canonical Three-Point Weights and Extremal Measure -/

section ThreePointMeasure

/-- The canonical Ben–Tal–Hochman three-point probability weights at `(a, μ, b)`:
`![σ / (2 * (μ - a)), 1 - σ / (2 * (μ - a)) - σ / (2 * (b - μ)), σ / (2 * (b - μ))]`. -/
def meanMADWeights (a b μ σ : ℝ) : Fin 3 → ℝ :=
  ![σ / (2 * (μ - a)), 1 - σ / (2 * (μ - a)) - σ / (2 * (b - μ)), σ / (2 * (b - μ))]

/-- Definitional formula for `Optimization.meanMADWeights`. -/
theorem meanMADWeights_def (a b μ σ : ℝ) :
    meanMADWeights a b μ σ =
      ![σ / (2 * (μ - a)), 1 - σ / (2 * (μ - a)) - σ / (2 * (b - μ)),
        σ / (2 * (b - μ))] := by
  rfl

/-- Coordinate evaluation formula for `Optimization.meanMADWeights`. -/
theorem meanMADWeights_apply (a b μ σ : ℝ) (i : Fin 3) :
    meanMADWeights a b μ σ i =
      ![σ / (2 * (μ - a)), 1 - σ / (2 * (μ - a)) - σ / (2 * (b - μ)),
        σ / (2 * (b - μ))] i := by
  rfl

/-- Evaluation of `Optimization.meanMADWeights` at index `0`. -/
@[simp, grind =]
theorem meanMADWeights_zero (a b μ σ : ℝ) :
    meanMADWeights a b μ σ 0 = σ / (2 * (μ - a)) := by
  rfl

/-- Evaluation of `Optimization.meanMADWeights` at index `1`. -/
@[simp, grind =]
theorem meanMADWeights_one (a b μ σ : ℝ) :
    meanMADWeights a b μ σ 1 = 1 - σ / (2 * (μ - a)) - σ / (2 * (b - μ)) := by
  rfl

/-- Evaluation of `Optimization.meanMADWeights` at index `2`. -/
@[simp, grind =]
theorem meanMADWeights_two (a b μ σ : ℝ) :
    meanMADWeights a b μ σ 2 = σ / (2 * (b - μ)) := by
  rfl

/-- The entries of `Optimization.meanMADWeights` always sum to `1`. -/
theorem sum_meanMADWeights (a b μ σ : ℝ) :
    ∑ i : Fin 3, meanMADWeights a b μ σ i = 1 := by
  rw [Fin.sum_univ_three]
  simp only [meanMADWeights_zero, meanMADWeights_one, meanMADWeights_two]
  ring

/-- Under `a < μ`, `μ < b`, `0 ≤ σ`, and `σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1`,
`Optimization.meanMADWeights a b μ σ` is a valid probability weight vector. -/
theorem isWeightVec_meanMADWeights {a b μ σ : ℝ} (hμa : a < μ) (hbμ : μ < b) (hσ0 : 0 ≤ σ)
    (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1) :
    MeasureTheory.IsWeightVec (meanMADWeights a b μ σ) := by
  refine ⟨fun i ↦ ?_, sum_meanMADWeights a b μ σ⟩
  fin_cases i
  · change 0 ≤ meanMADWeights a b μ σ 0
    rw [meanMADWeights_zero]
    exact div_nonneg hσ0 (by linarith)
  · change 0 ≤ meanMADWeights a b μ σ 1
    rw [meanMADWeights_one]
    linarith
  · change 0 ≤ meanMADWeights a b μ σ 2
    rw [meanMADWeights_two]
    exact div_nonneg hσ0 (by linarith)

/-- The canonical three-point probability measure supported on `{a, μ, b}` with weights
`Optimization.meanMADWeights a b μ σ`. -/
def meanMADThreePointMeasure (a b μ σ : ℝ) : Measure ℝ :=
  MeasureTheory.finiteProbMeasure ![a, μ, b] (meanMADWeights a b μ σ)

/-- Definitional formula for `Optimization.meanMADThreePointMeasure`. -/
theorem meanMADThreePointMeasure_def (a b μ σ : ℝ) :
    meanMADThreePointMeasure a b μ σ =
      MeasureTheory.finiteProbMeasure ![a, μ, b] (meanMADWeights a b μ σ) := by
  rfl

/-- Evaluation of `Optimization.meanMADThreePointMeasure` on any set `s : Set ℝ`. -/
@[simp, grind =]
theorem meanMADThreePointMeasure_apply (a b μ σ : ℝ) (s : Set ℝ) :
    meanMADThreePointMeasure a b μ σ s =
      ∑ i : Fin 3, ENNReal.ofReal (meanMADWeights a b μ σ i) *
        s.indicator 1 (![a, μ, b] i) := by
  rw [meanMADThreePointMeasure_def]
  exact MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass
    ![a, μ, b] (meanMADWeights a b μ σ) s

/-- Every `Optimization.meanMADThreePointMeasure` is a finite measure. -/
instance instIsFiniteMeasureMeanMADThreePointMeasure (a b μ σ : ℝ) :
    IsFiniteMeasure (meanMADThreePointMeasure a b μ σ) := by
  rw [meanMADThreePointMeasure_def]
  infer_instance

/-- Under the Ben–Tal–Hochman feasibility conditions, `Optimization.meanMADThreePointMeasure` is
a probability measure. -/
theorem isProbabilityMeasure_meanMADThreePointMeasure {a b μ σ : ℝ} (hμa : a < μ) (hbμ : μ < b)
    (hσ0 : 0 ≤ σ) (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1) :
    IsProbabilityMeasure (meanMADThreePointMeasure a b μ σ) := by
  rw [meanMADThreePointMeasure_def]
  exact MeasureTheory.isProbabilityMeasure_finiteProbMeasure ![a, μ, b]
    (isWeightVec_meanMADWeights hμa hbμ hσ0 hσub)

/-- Expectation formula for `Optimization.meanMADThreePointMeasure` under feasibility. -/
theorem integral_meanMADThreePointMeasure {a b μ σ : ℝ} (hμa : a < μ) (hbμ : μ < b)
    (hσ0 : 0 ≤ σ) (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1) (f : ℝ → ℝ) :
    ∫ y, f y ∂meanMADThreePointMeasure a b μ σ =
      (σ / (2 * (μ - a))) * f a +
        (1 - σ / (2 * (μ - a)) - σ / (2 * (b - μ))) * f μ +
        (σ / (2 * (b - μ))) * f b := by
  rw [meanMADThreePointMeasure_def, MeasureTheory.integral_finiteProbMeasure _
    (isWeightVec_meanMADWeights hμa hbμ hσ0 hσub).nonneg f, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    meanMADWeights_zero, meanMADWeights_one, meanMADWeights_two, smul_eq_mul]

end ThreePointMeasure

/-! ### 3. Half-Deviation Identities and Feasibility Characterization -/

section Feasibility

/-- Every measure `Q ∈ Optimization.meanMADAmbiguity a b μ σ` has positive-deviation expectation
`∫ y, max (y - μ) 0 ∂Q = σ / 2`. -/
theorem integral_max_sub_zero_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) :
    ∫ y, max (y - μ) 0 ∂Q = σ / 2 := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanMADAmbiguity hQ
  have hfun : (fun y : ℝ ↦ max (y - μ) 0) = fun y : ℝ ↦ ((y - μ) + |y - μ|) / 2 :=
    funext fun y ↦ max_sub_zero_eq (y - μ)
  have h_id : Integrable (fun y : ℝ ↦ y) Q := integrable_id_of_mem_meanMADAmbiguity hQ
  have h_sub_int : Integrable (fun y : ℝ ↦ y - μ) Q := h_id.sub (integrable_const μ)
  have h_abs : Integrable (fun y : ℝ ↦ |y - μ|) Q :=
    integrable_abs_sub_of_mem_meanMADAmbiguity hQ
  have h_sub : ∫ y, (y - μ) ∂Q = 0 := by
    rw [integral_sub h_id (integrable_const μ), integral_id_of_mem_meanMADAmbiguity hQ,
      integral_const, probReal_univ, one_smul, sub_self]
  rw [hfun, integral_div, integral_add h_sub_int h_abs, h_sub,
    integral_abs_sub_of_mem_meanMADAmbiguity hQ, zero_add]

/-- Every measure `Q ∈ Optimization.meanMADAmbiguity a b μ σ` has negative-deviation expectation
`∫ y, max (μ - y) 0 ∂Q = σ / 2`. -/
theorem integral_max_zero_sub_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) :
    ∫ y, max (μ - y) 0 ∂Q = σ / 2 := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanMADAmbiguity hQ
  have hfun : (fun y : ℝ ↦ max (μ - y) 0) = fun y : ℝ ↦ ((μ - y) + |y - μ|) / 2 :=
    funext fun y ↦ by rw [max_sub_zero_eq (μ - y), abs_sub_comm]
  have h_id : Integrable (fun y : ℝ ↦ y) Q := integrable_id_of_mem_meanMADAmbiguity hQ
  have h_sub_int : Integrable (fun y : ℝ ↦ μ - y) Q := (integrable_const μ).sub h_id
  have h_abs : Integrable (fun y : ℝ ↦ |y - μ|) Q :=
    integrable_abs_sub_of_mem_meanMADAmbiguity hQ
  have h_sub : ∫ y, (μ - y) ∂Q = 0 := by
    rw [integral_sub (integrable_const μ) h_id, integral_const, probReal_univ, one_smul,
      integral_id_of_mem_meanMADAmbiguity hQ, sub_self]
  rw [hfun, integral_div, integral_add h_sub_int h_abs, h_sub,
    integral_abs_sub_of_mem_meanMADAmbiguity hQ, zero_add]

/-- Any feasible MAD parameter `σ` for `Optimization.meanMADAmbiguity` is nonnegative. -/
theorem mad_nonneg_of_mem_meanMADAmbiguity {a b μ σ : ℝ} {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) : 0 ≤ σ := by
  rw [← integral_abs_sub_of_mem_meanMADAmbiguity hQ]
  exact integral_nonneg fun y ↦ abs_nonneg (y - μ)

private lemma mad_pointwise_weight_le_one {a b μ y : ℝ} (hμa : a < μ) (hbμ : μ < b)
    (hy : y ∈ Set.Icc a b) :
    max (μ - y) 0 / (μ - a) + max (y - μ) 0 / (b - μ) ≤ 1 := by
  have h1 : 0 < μ - a := sub_pos.mpr hμa
  have h2 : 0 < b - μ := sub_pos.mpr hbμ
  rcases le_total y μ with hyμ | hμy
  · rw [max_eq_left (sub_nonneg.mpr hyμ), max_eq_right (sub_nonpos.mpr hyμ), zero_div, add_zero]
    exact (div_le_one h1).mpr (sub_le_sub_left hy.1 μ)
  · rw [max_eq_right (sub_nonpos.mpr hμy), max_eq_left (sub_nonneg.mpr hμy), zero_div, zero_add]
    exact (div_le_one h2).mpr (sub_le_sub_right hy.2 μ)

/-- Every measure `Q ∈ Optimization.meanMADAmbiguity a b μ σ` with `a < μ < b` forces the
Ben–Tal–Hochman feasibility inequality `σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1`. -/
theorem mad_weight_sum_le_one_of_mem_meanMADAmbiguity {a b μ σ : ℝ} (hμa : a < μ)
    (hbμ : μ < b) {Q : Measure ℝ} (hQ : Q ∈ meanMADAmbiguity a b μ σ) :
    σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1 := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanMADAmbiguity hQ
  have h_left : Integrable (fun y : ℝ ↦ max (μ - y) 0 / (μ - a)) Q :=
    (integrable_max_zero_sub_of_mem_meanMADAmbiguity hQ).div_const (μ - a)
  have h_right : Integrable (fun y : ℝ ↦ max (y - μ) 0 / (b - μ)) Q :=
    (integrable_max_sub_zero_of_mem_meanMADAmbiguity hQ).div_const (b - μ)
  have hae : ∀ᵐ y ∂Q, y ∈ Set.Icc a b := ae_iff.mpr hQ.2.1
  have hmono :
      ∫ y, (max (μ - y) 0 / (μ - a) + max (y - μ) 0 / (b - μ)) ∂Q ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
    integral_mono_ae (h_left.add h_right) (integrable_const (1 : ℝ))
      (hae.mono fun y hy ↦ mad_pointwise_weight_le_one hμa hbμ hy)
  rw [integral_add h_left h_right, integral_div, integral_div,
    integral_max_zero_sub_of_mem_meanMADAmbiguity hQ,
    integral_max_sub_zero_of_mem_meanMADAmbiguity hQ, integral_const, probReal_univ, smul_eq_mul,
    mul_one, div_div, div_div] at hmono
  exact hmono

/-- Necessary feasibility conditions for membership in `Optimization.meanMADAmbiguity` when
`a < μ < b`. -/
theorem mad_feasible_of_mem_meanMADAmbiguity {a b μ σ : ℝ} (hμa : a < μ) (hbμ : μ < b)
    {Q : Measure ℝ} (hQ : Q ∈ meanMADAmbiguity a b μ σ) :
    0 ≤ σ ∧ σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1 :=
  ⟨mad_nonneg_of_mem_meanMADAmbiguity hQ,
    mad_weight_sum_le_one_of_mem_meanMADAmbiguity hμa hbμ hQ⟩

/-- Under the Ben–Tal–Hochman feasibility conditions, `Optimization.meanMADThreePointMeasure`
belongs to `Optimization.meanMADAmbiguity a b μ σ`. -/
theorem meanMADThreePointMeasure_mem_meanMADAmbiguity {a b μ σ : ℝ} (hμa : a < μ) (hbμ : μ < b)
    (hσ0 : 0 ≤ σ) (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1) :
    meanMADThreePointMeasure a b μ σ ∈ meanMADAmbiguity a b μ σ := by
  have hμa_ne : μ - a ≠ 0 := sub_ne_zero.mpr hμa.ne'
  have hbμ_ne : b - μ ≠ 0 := sub_ne_zero.mpr hbμ.ne'
  refine ⟨isProbabilityMeasure_meanMADThreePointMeasure hμa hbμ hσ0 hσub, ?_, ?_, ?_⟩
  · rw [meanMADThreePointMeasure_apply, Fin.sum_univ_three]
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, (hμa.trans hbμ).le⟩
    have hμ_mem : μ ∈ Set.Icc a b := ⟨hμa.le, hbμ.le⟩
    have hb_mem : b ∈ Set.Icc a b := ⟨(hμa.trans hbμ).le, le_rfl⟩
    simp [ha_mem, hμ_mem, hb_mem]
  · rw [integral_meanMADThreePointMeasure hμa hbμ hσ0 hσub (fun y ↦ y)]
    field_simp
    ring
  · rw [integral_meanMADThreePointMeasure hμa hbμ hσ0 hσub (fun y ↦ |y - μ|)]
    rw [abs_of_neg (sub_neg.mpr hμa), sub_self, abs_zero, abs_of_pos (sub_pos.mpr hbμ)]
    field_simp
    ring

/-- **Ben–Tal–Hochman feasibility characterization**: for `a < μ < b`, the ambiguity set
`Optimization.meanMADAmbiguity a b μ σ` is nonempty if and only if `0 ≤ σ` and
`σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1`. -/
theorem nonempty_meanMADAmbiguity_iff {a b μ σ : ℝ} (hμa : a < μ) (hbμ : μ < b) :
    (meanMADAmbiguity a b μ σ).Nonempty ↔
      0 ≤ σ ∧ σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1 :=
  ⟨fun ⟨_, hQ⟩ ↦ mad_feasible_of_mem_meanMADAmbiguity hμa hbμ hQ,
    fun ⟨hσ0, hσub⟩ ↦ ⟨meanMADThreePointMeasure a b μ σ,
      meanMADThreePointMeasure_mem_meanMADAmbiguity hμa hbμ hσ0 hσub⟩⟩

end Feasibility

/-! ### 4. Automatic Integrability, Piecewise-Affine Bounds, and Extremal Attainment -/

section ExtremalBounds

/-- Any function concave on `Set.Icc a b` (`a ≤ b`) is automatically bounded on `Set.Icc a b`
between `min (g a) (g b)` and `2 * g ((a + b) / 2) - min (g a) (g b)`, with no continuity
assumption. -/
theorem mem_Icc_of_concaveOn_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc a b) g) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    g y ∈ Set.Icc (min (g a) (g b)) (2 * g ((a + b) / 2) - min (g a) (g b)) := by
  have hlower : ∀ z ∈ Set.Icc a b, min (g a) (g b) ≤ g z := by
    intro z hz
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have hza : z = a := le_antisymm hz.2 hz.1
      rw [hza]
      exact min_le_left _ _
    · have hba : 0 < b - a := sub_pos.mpr hlt
      let t₁ : ℝ := (b - z) / (b - a)
      let t₂ : ℝ := (z - a) / (b - a)
      have ht₁ : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hz.2) hba.le
      have ht₂ : 0 ≤ t₂ := div_nonneg (sub_nonneg.mpr hz.1) hba.le
      have hts : t₁ + t₂ = 1 := by dsimp [t₁, t₂]; field_simp; ring
      have hcomb : t₁ • a + t₂ • b = z := by
        simp only [smul_eq_mul, t₁, t₂]
        field_simp
        ring
      have hcc := hg.2 (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) ht₁ ht₂ hts
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hcc
      have hm : min (g a) (g b) ≤ t₁ * g a + t₂ * g b := by
        have h1 : t₁ * min (g a) (g b) ≤ t₁ * g a :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) ht₁
        have h2 : t₂ * min (g a) (g b) ≤ t₂ * g b :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) ht₂
        linarith [show (t₁ + t₂) * min (g a) (g b) = min (g a) (g b) by rw [hts, one_mul]]
      exact hm.trans hcc
  refine ⟨hlower y hy, ?_⟩
  let y' : ℝ := a + b - y
  have hy' : y' ∈ Set.Icc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hmid : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y' = (a + b) / 2 := by
    simp only [smul_eq_mul, y']
    ring
  have hcc : (1 / 2 : ℝ) • g y + (1 / 2 : ℝ) • g y' ≤ g ((a + b) / 2) := by
    rw [← hmid]
    exact hg.2 hy hy' (by norm_num) (by norm_num) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul] at hcc
  linarith [hlower y' hy']

/-- Any function concave on `Set.Icc a b` is almost everywhere strongly measurable with respect
to every measure `Q` on `ℝ` satisfying `Q (Set.Icc a b)ᶜ = 0`. -/
theorem aestronglyMeasurable_of_concaveOn_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc a b) g) {Q : Measure ℝ} (hsupp : Q (Set.Icc a b)ᶜ = 0) :
    AEStronglyMeasurable g Q := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have ha_eq : ({a} : Set ℝ).indicator g = ({a} : Set ℝ).indicator (fun _ ↦ g a) := by
      ext y
      by_cases hy : y = a <;> simp [hy]
    have hb_eq : ({b} : Set ℝ).indicator g = ({b} : Set ℝ).indicator (fun _ ↦ g b) := by
      ext y
      by_cases hy : y = b <;> simp [hy]
    have ha_meas : AEStronglyMeasurable (({a} : Set ℝ).indicator g) Q := by
      rw [ha_eq]
      exact (stronglyMeasurable_const.indicator (measurableSet_singleton a)).aestronglyMeasurable
    have hb_meas : AEStronglyMeasurable (({b} : Set ℝ).indicator g) Q := by
      rw [hb_eq]
      exact (stronglyMeasurable_const.indicator (measurableSet_singleton b)).aestronglyMeasurable
    have hg_cont : ContinuousOn g (Set.Ioo a b) :=
      (hg.subset Set.Ioo_subset_Icc_self (convex_Ioo a b)).continuousOn isOpen_Ioo
    have hoo_meas : AEStronglyMeasurable ((Set.Ioo a b).indicator g) Q :=
      (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
        (hg_cont.aestronglyMeasurable measurableSet_Ioo)
    have hae : ∀ᵐ y ∂Q, y ∈ Set.Icc a b := ae_iff.mpr hsupp
    refine ((ha_meas.add hoo_meas).add hb_meas).congr (hae.mono fun y hy ↦ ?_)
    dsimp only [Pi.add_apply]
    rcases eq_or_lt_of_le hy.1 with rfl | hay
    · simp [hab.ne]
    · rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · simp [hab.ne']
      · simp [hay.ne', hyb.ne, hay, hyb]
  · have hae : ∀ᵐ y ∂Q, g a = g y := by
      have hae_eq : ∀ᵐ y ∂Q, y = a := by
        simpa [Set.Icc_self] using ae_iff.mpr hsupp
      exact hae_eq.mono fun y hy ↦ by rw [hy]
    exact aestronglyMeasurable_const.congr hae
  · have huniv : Q Set.univ = 0 := by
      simpa [Set.Icc_eq_empty_of_lt hba] using hsupp
    rw [Measure.measure_univ_eq_zero.mp huniv]
    exact aestronglyMeasurable_zero_measure g

/-- Any function concave on `Set.Icc a b` is automatically integrable against every finite measure
`Q` satisfying `Q (Set.Icc a b)ᶜ = 0`, requiring no continuity or measurability hypothesis. -/
theorem integrable_of_concaveOn_Icc {a b : ℝ} {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g)
    {Q : Measure ℝ} [IsFiniteMeasure Q] (hsupp : Q (Set.Icc a b)ᶜ = 0) :
    Integrable g Q := by
  rcases le_or_gt a b with hab | hba
  · refine ⟨aestronglyMeasurable_of_concaveOn_Icc hg hsupp, ?_⟩
    have hae : ∀ᵐ y ∂Q, y ∈ Set.Icc a b := ae_iff.mpr hsupp
    exact HasFiniteIntegral.of_mem_Icc (min (g a) (g b)) (2 * g ((a + b) / 2) - min (g a) (g b))
      (hae.mono fun y hy ↦ mem_Icc_of_concaveOn_Icc hab hg hy)
  · have huniv : Q Set.univ = 0 := by
      simpa [Set.Icc_eq_empty_of_lt hba] using hsupp
    rw [Measure.measure_univ_eq_zero.mp huniv]
    exact integrable_zero_measure

/-- Any function convex on `Set.Icc a b` is automatically integrable against every finite measure
`Q` satisfying `Q (Set.Icc a b)ᶜ = 0`, requiring no continuity or measurability hypothesis. -/
theorem integrable_of_convexOn_Icc {a b : ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc a b) g)
    {Q : Measure ℝ} [IsFiniteMeasure Q] (hsupp : Q (Set.Icc a b)ᶜ = 0) :
    Integrable g Q := by
  simpa using (integrable_of_concaveOn_Icc hg.neg hsupp).neg

/-- Piecewise-affine minorant on `Set.Icc a b` for any `ConcaveOn ℝ (Set.Icc a b) g` interpolating
`(a, g a)`, `(μ, g μ)`, and `(b, g b)`. -/
theorem piecewise_affine_le_of_concaveOn_Icc {a b μ : ℝ} (hμa : a < μ) (hbμ : μ < b)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    g μ + ((g a - g μ) / (μ - a)) * max (μ - y) 0 +
        ((g b - g μ) / (b - μ)) * max (y - μ) 0 ≤
      g y := by
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, (hμa.trans hbμ).le⟩
  have hμ_mem : μ ∈ Set.Icc a b := ⟨hμa.le, hbμ.le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨(hμa.trans hbμ).le, le_rfl⟩
  rcases le_total y μ with hyμ | hμy
  · have hμa_pos : 0 < μ - a := sub_pos.mpr hμa
    let t : ℝ := (μ - y) / (μ - a)
    let s : ℝ := (y - a) / (μ - a)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyμ) hμa_pos.le
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hy.1) hμa_pos.le
    have hts : t + s = 1 := by dsimp [t, s]; field_simp; ring
    have hcomb : t • a + s • μ = y := by
      simp only [smul_eq_mul, t, s]
      field_simp
      ring
    have hcc := hg.2 ha_mem hμ_mem ht hs hts
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcc
    rw [max_eq_left (sub_nonneg.mpr hyμ), max_eq_right (sub_nonpos.mpr hyμ), mul_zero, add_zero]
    have heq : g μ + ((g a - g μ) / (μ - a)) * (μ - y) = t * g a + s * g μ := by
      dsimp [t, s]
      field_simp
      ring
    linarith
  · have hbμ_pos : 0 < b - μ := sub_pos.mpr hbμ
    let t : ℝ := (b - y) / (b - μ)
    let s : ℝ := (y - μ) / (b - μ)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.2) hbμ_pos.le
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hμy) hbμ_pos.le
    have hts : t + s = 1 := by dsimp [t, s]; field_simp; ring
    have hcomb : t • μ + s • b = y := by
      simp only [smul_eq_mul, t, s]
      field_simp
      ring
    have hcc := hg.2 hμ_mem hb_mem ht hs hts
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcc
    rw [max_eq_right (sub_nonpos.mpr hμy), max_eq_left (sub_nonneg.mpr hμy), mul_zero, add_zero]
    have heq : g μ + ((g b - g μ) / (b - μ)) * (y - μ) = t * g μ + s * g b := by
      dsimp [t, s]
      field_simp
      ring
    linarith

/-- Piecewise-affine majorant on `Set.Icc a b` for any `ConvexOn ℝ (Set.Icc a b) g` interpolating
`(a, g a)`, `(μ, g μ)`, and `(b, g b)`. -/
theorem le_piecewise_affine_of_convexOn_Icc {a b μ : ℝ} (hμa : a < μ) (hbμ : μ < b)
    {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc a b) g) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    g y ≤
      g μ + ((g a - g μ) / (μ - a)) * max (μ - y) 0 +
        ((g b - g μ) / (b - μ)) * max (y - μ) 0 := by
  have h := piecewise_affine_le_of_concaveOn_Icc hμa hbμ hg.neg hy
  simp only [Pi.neg_apply] at h
  have h1 : (-g a - -g μ) / (μ - a) = -((g a - g μ) / (μ - a)) := by ring
  have h2 : (-g b - -g μ) / (b - μ) = -((g b - g μ) / (b - μ)) := by ring
  rw [h1, h2] at h
  linarith

/-- For any `ConcaveOn ℝ (Set.Icc a b) g` and any `Q ∈ Optimization.meanMADAmbiguity a b μ σ`,
the canonical three-point measure bounds `∫ y, g y ∂Q` from below. -/
theorem integral_meanMADThreePointMeasure_le_of_concaveOn {a b μ σ : ℝ} (hμa : a < μ)
    (hbμ : μ < b) {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g) {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) :
    ∫ y, g y ∂meanMADThreePointMeasure a b μ σ ≤ ∫ y, g y ∂Q := by
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanMADAmbiguity hQ
  obtain ⟨hσ0, hσub⟩ := mad_feasible_of_mem_meanMADAmbiguity hμa hbμ hQ
  let c₀ : ℝ := g μ
  let c₁ : ℝ := (g a - g μ) / (μ - a)
  let c₂ : ℝ := (g b - g μ) / (b - μ)
  let minorant : ℝ → ℝ := fun y ↦ c₀ + c₁ * max (μ - y) 0 + c₂ * max (y - μ) 0
  have h1 : Integrable (fun _ : ℝ ↦ c₀) Q := integrable_const c₀
  have h2 : Integrable (fun y : ℝ ↦ c₁ * max (μ - y) 0) Q :=
    (integrable_max_zero_sub_of_mem_meanMADAmbiguity hQ).const_mul c₁
  have h12 : Integrable (fun y : ℝ ↦ c₀ + c₁ * max (μ - y) 0) Q := h1.add h2
  have h3 : Integrable (fun y : ℝ ↦ c₂ * max (y - μ) 0) Q :=
    (integrable_max_sub_zero_of_mem_meanMADAmbiguity hQ).const_mul c₂
  have h_min_int : Integrable minorant Q := h12.add h3
  have hg_int : Integrable g Q := integrable_of_concaveOn_Icc hg hQ.2.1
  have hae : ∀ᵐ y ∂Q, y ∈ Set.Icc a b := ae_iff.mpr hQ.2.1
  have hmono : ∫ y, minorant y ∂Q ≤ ∫ y, g y ∂Q :=
    integral_mono_ae h_min_int hg_int
      (hae.mono fun y hy ↦ piecewise_affine_le_of_concaveOn_Icc hμa hbμ hg hy)
  have h_min_eq : ∫ y, minorant y ∂Q = c₀ + c₁ * (σ / 2) + c₂ * (σ / 2) := by
    dsimp [minorant]
    rw [integral_add h12 h3, integral_add h1 h2, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul,
      integral_max_zero_sub_of_mem_meanMADAmbiguity hQ,
      integral_max_sub_zero_of_mem_meanMADAmbiguity hQ]
  rw [h_min_eq] at hmono
  have h3pt : ∫ y, g y ∂meanMADThreePointMeasure a b μ σ = c₀ + c₁ * (σ / 2) + c₂ * (σ / 2) := by
    rw [integral_meanMADThreePointMeasure hμa hbμ hσ0 hσub g]
    have hμa_ne : μ - a ≠ 0 := sub_ne_zero.mpr hμa.ne'
    have hbμ_ne : b - μ ≠ 0 := sub_ne_zero.mpr hbμ.ne'
    dsimp [c₀, c₁, c₂]
    field_simp
    ring
  linarith

/-- **Ben–Tal–Hochman concave extremal attainment (1972, Theorem 3)**: under `a < μ < b`, `0 ≤ σ`,
and `σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1`, the expected value of any
`ConcaveOn ℝ (Set.Icc a b) g` over `Optimization.meanMADAmbiguity a b μ σ` attains its least value
at `Optimization.meanMADThreePointMeasure a b μ σ`. -/
theorem isLeast_integral_meanMADAmbiguity_of_concaveOn {a b μ σ : ℝ} (hμa : a < μ)
    (hbμ : μ < b) (hσ0 : 0 ≤ σ) (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g) :
    IsLeast ((fun Q : Measure ℝ ↦ ∫ y, g y ∂Q) '' meanMADAmbiguity a b μ σ)
      (∫ y, g y ∂meanMADThreePointMeasure a b μ σ) := by
  refine ⟨⟨meanMADThreePointMeasure a b μ σ,
    meanMADThreePointMeasure_mem_meanMADAmbiguity hμa hbμ hσ0 hσub, rfl⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact integral_meanMADThreePointMeasure_le_of_concaveOn hμa hbμ hg hQ

/-- **Ben–Tal–Hochman concave infimum identity**: the infimum of `∫ y, g y ∂Q` over
`Q ∈ Optimization.meanMADAmbiguity a b μ σ` equals `∫ y, g y ∂meanMADThreePointMeasure a b μ σ`.
-/
theorem sInf_integral_meanMADAmbiguity_of_concaveOn {a b μ σ : ℝ} (hμa : a < μ)
    (hbμ : μ < b) (hσ0 : 0 ≤ σ) (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g) :
    sInf ((fun Q : Measure ℝ ↦ ∫ y, g y ∂Q) '' meanMADAmbiguity a b μ σ) =
      ∫ y, g y ∂meanMADThreePointMeasure a b μ σ :=
  (isLeast_integral_meanMADAmbiguity_of_concaveOn hμa hbμ hσ0 hσub hg).csInf_eq

/-- Explicit three-point closed form for the concave infimum over
`Optimization.meanMADAmbiguity a b μ σ`. -/
theorem sInf_integral_meanMADAmbiguity_eq_of_concaveOn {a b μ σ : ℝ} (hμa : a < μ)
    (hbμ : μ < b) (hσ0 : 0 ≤ σ) (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1)
    {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g) :
    sInf ((fun Q : Measure ℝ ↦ ∫ y, g y ∂Q) '' meanMADAmbiguity a b μ σ) =
      (σ / (2 * (μ - a))) * g a +
        (1 - σ / (2 * (μ - a)) - σ / (2 * (b - μ))) * g μ +
        (σ / (2 * (b - μ))) * g b := by
  rw [sInf_integral_meanMADAmbiguity_of_concaveOn hμa hbμ hσ0 hσub hg,
    integral_meanMADThreePointMeasure hμa hbμ hσ0 hσub g]

/-- For any `ConvexOn ℝ (Set.Icc a b) g` and any `Q ∈ Optimization.meanMADAmbiguity a b μ σ`,
the canonical three-point measure bounds `∫ y, g y ∂Q` from above. -/
theorem integral_le_meanMADThreePointMeasure_of_convexOn {a b μ σ : ℝ} (hμa : a < μ)
    (hbμ : μ < b) {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc a b) g) {Q : Measure ℝ}
    (hQ : Q ∈ meanMADAmbiguity a b μ σ) :
    ∫ y, g y ∂Q ≤ ∫ y, g y ∂meanMADThreePointMeasure a b μ σ := by
  have h := integral_meanMADThreePointMeasure_le_of_concaveOn hμa hbμ hg.neg hQ
  simp only [Pi.neg_def, integral_neg] at h
  linarith

/-- **Ben–Tal–Hochman convex extremal attainment (1972, Theorem 3)**: under `a < μ < b`, `0 ≤ σ`,
and `σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1`, the expected value of any
`ConvexOn ℝ (Set.Icc a b) g` over `Optimization.meanMADAmbiguity a b μ σ` attains its greatest
value at `Optimization.meanMADThreePointMeasure a b μ σ`. -/
theorem isGreatest_integral_meanMADAmbiguity_of_convexOn {a b μ σ : ℝ} (hμa : a < μ)
    (hbμ : μ < b) (hσ0 : 0 ≤ σ) (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1)
    {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc a b) g) :
    IsGreatest ((fun Q : Measure ℝ ↦ ∫ y, g y ∂Q) '' meanMADAmbiguity a b μ σ)
      (∫ y, g y ∂meanMADThreePointMeasure a b μ σ) := by
  refine ⟨⟨meanMADThreePointMeasure a b μ σ,
    meanMADThreePointMeasure_mem_meanMADAmbiguity hμa hbμ hσ0 hσub, rfl⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact integral_le_meanMADThreePointMeasure_of_convexOn hμa hbμ hg hQ

/-- **Ben–Tal–Hochman convex supremum identity**: the supremum of `∫ y, g y ∂Q` over
`Q ∈ Optimization.meanMADAmbiguity a b μ σ` equals `∫ y, g y ∂meanMADThreePointMeasure a b μ σ`.
-/
theorem sSup_integral_meanMADAmbiguity_of_convexOn {a b μ σ : ℝ} (hμa : a < μ)
    (hbμ : μ < b) (hσ0 : 0 ≤ σ) (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1)
    {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc a b) g) :
    sSup ((fun Q : Measure ℝ ↦ ∫ y, g y ∂Q) '' meanMADAmbiguity a b μ σ) =
      ∫ y, g y ∂meanMADThreePointMeasure a b μ σ :=
  (isGreatest_integral_meanMADAmbiguity_of_convexOn hμa hbμ hσ0 hσub hg).csSup_eq

/-- Explicit three-point closed form for the convex supremum over
`Optimization.meanMADAmbiguity a b μ σ`. -/
theorem sSup_integral_meanMADAmbiguity_eq_of_convexOn {a b μ σ : ℝ} (hμa : a < μ)
    (hbμ : μ < b) (hσ0 : 0 ≤ σ) (hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1)
    {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Icc a b) g) :
    sSup ((fun Q : Measure ℝ ↦ ∫ y, g y ∂Q) '' meanMADAmbiguity a b μ σ) =
      (σ / (2 * (μ - a))) * g a +
        (1 - σ / (2 * (μ - a)) - σ / (2 * (b - μ))) * g μ +
        (σ / (2 * (b - μ))) * g b := by
  rw [sSup_integral_meanMADAmbiguity_of_convexOn hμa hbμ hσ0 hσub hg,
    integral_meanMADThreePointMeasure hμa hbμ hσ0 hσub g]

end ExtremalBounds

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity and non-degeneracy witness on `[0, 3]`**: for `a = 0`, `b = 3`, `μ = 1`,
`σ = 1`, the ambiguity set `Optimization.meanMADAmbiguity 0 3 1 1` is nonempty and contains both
the extremal three-point measure `(1 / 2) • δ₀ + (1 / 4) • δ₁ + (1 / 4) • δ₃` (achieving
`sInf ∫ (-(y ^ 2)) ∂Q = -5 / 2` and `sSup ∫ y ^ 2 ∂Q = 5 / 2`) and the strictly interior
two-point measure `(2 / 3) • δ_{1 / 4} + (1 / 3) • δ_{5 / 2}` (giving `-17 / 8 > -5 / 2`). -/
theorem meanMAD_concave_extremal_witness :
    let a : ℝ := 0
    let b : ℝ := 3
    let μ : ℝ := 1
    let σ : ℝ := 1
    let g : ℝ → ℝ := fun y ↦ -(y ^ 2)
    let h : ℝ → ℝ := fun y ↦ y ^ 2
    let Q_int : Measure ℝ := MeasureTheory.finiteProbMeasure ![1 / 4, 5 / 2] ![2 / 3, 1 / 3]
    meanMADThreePointMeasure a b μ σ ∈ meanMADAmbiguity a b μ σ ∧
      Q_int ∈ meanMADAmbiguity a b μ σ ∧
      ∫ y, g y ∂Q_int = -17 / 8 ∧
      ∫ y, g y ∂meanMADThreePointMeasure a b μ σ = -5 / 2 ∧
      sInf ((fun Q : Measure ℝ ↦ ∫ y, g y ∂Q) '' meanMADAmbiguity a b μ σ) = -5 / 2 ∧
      sSup ((fun Q : Measure ℝ ↦ ∫ y, h y ∂Q) '' meanMADAmbiguity a b μ σ) = 5 / 2 := by
  intro a b μ σ g h Q_int
  have hμa : a < μ := by norm_num [a, μ]
  have hbμ : μ < b := by norm_num [μ, b]
  have hσ0 : 0 ≤ σ := by norm_num [σ]
  have hσub : σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1 := by norm_num [a, b, μ, σ]
  have hw_int : MeasureTheory.IsWeightVec ![2 / 3, (1 / 3 : ℝ)] := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]
    norm_num
  have hQ_int_mem : Q_int ∈ meanMADAmbiguity a b μ σ := by
    refine ⟨MeasureTheory.isProbabilityMeasure_finiteProbMeasure _ hw_int, ?_, ?_, ?_⟩
    · rw [MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass, Fin.sum_univ_two]
      simp [a, b]
      norm_num
    · rw [MeasureTheory.integral_finiteProbMeasure _ hw_int.nonneg, Fin.sum_univ_two]
      simp [μ]
      norm_num
    · rw [MeasureTheory.integral_finiteProbMeasure _ hw_int.nonneg, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, μ, σ]
      norm_num
  have hQ_int_g : ∫ y, g y ∂Q_int = -17 / 8 := by
    rw [MeasureTheory.integral_finiteProbMeasure _ hw_int.nonneg, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, g]
    norm_num
  have h_conv : ConvexOn ℝ (Set.Icc a b) h := by
    refine ⟨convex_Icc a b, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul, h]
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y)),
      show (s * x ^ 2 + t * y ^ 2) * (s + t) - (s * x + t * y) ^ 2 = s * t * (x - y) ^ 2 by ring]
  have h_conc : ConcaveOn ℝ (Set.Icc a b) g := h_conv.neg
  have h3pt_g : ∫ y, g y ∂meanMADThreePointMeasure a b μ σ = -5 / 2 := by
    rw [integral_meanMADThreePointMeasure hμa hbμ hσ0 hσub g]
    norm_num [a, b, μ, σ, g]
  have hsInf :
      sInf ((fun Q : Measure ℝ ↦ ∫ y, g y ∂Q) '' meanMADAmbiguity a b μ σ) = -5 / 2 := by
    rw [sInf_integral_meanMADAmbiguity_eq_of_concaveOn hμa hbμ hσ0 hσub h_conc]
    norm_num [a, b, μ, σ, g]
  have hsSup :
      sSup ((fun Q : Measure ℝ ↦ ∫ y, h y ∂Q) '' meanMADAmbiguity a b μ σ) = 5 / 2 := by
    rw [sSup_integral_meanMADAmbiguity_eq_of_convexOn hμa hbμ hσ0 hσub h_conv]
    norm_num [a, b, μ, σ, h]
  exact ⟨meanMADThreePointMeasure_mem_meanMADAmbiguity hμa hbμ hσ0 hσub,
    hQ_int_mem, hQ_int_g, h3pt_g, hsInf, hsSup⟩

/-- **Feasibility sharpness witness on `[0, 3]`**: for `a = 0`, `b = 3`, `μ = 1`, and
`σ = 3 / 2`, `0 ≤ σ` and both individual side-weight inequalities `σ ≤ 2 * (μ - a)` and
`σ ≤ 2 * (b - μ)` hold, yet the combined bound `σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1`
fails (`9 / 8 > 1`) and hence `Optimization.meanMADAmbiguity 0 3 1 (3 / 2) = ∅`. -/
theorem meanMAD_infeasible_excess_mad_witness :
    let a : ℝ := 0
    let b : ℝ := 3
    let μ : ℝ := 1
    let σ : ℝ := 3 / 2
    0 ≤ σ ∧ σ ≤ 2 * (μ - a) ∧ σ ≤ 2 * (b - μ) ∧
      ¬ (σ / (2 * (μ - a)) + σ / (2 * (b - μ)) ≤ 1) ∧
      meanMADAmbiguity a b μ σ = ∅ := by
  intro a b μ σ
  refine ⟨by norm_num [σ], by norm_num [a, μ, σ], by norm_num [b, μ, σ],
    by norm_num [a, b, μ, σ], ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro Q hQ
  have hfeas := (nonempty_meanMADAmbiguity_iff (by norm_num [a, μ]) (by norm_num [μ, b])).mp
    ⟨Q, hQ⟩
  norm_num [a, b, μ, σ] at hfeas

end Witnesses

end Optimization
