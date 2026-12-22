/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import PaperLib.Statistics.Dependence.Correlation
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Monotonicity and Positive Covariance of Order Statistics

This module develops coordinatewise monotonicity, `Lᵖ` integrability, and positive covariance
theorems for order statistics `TauCeti.orderStatistic` of independent real samples:

1. **Monotonicity, `Lᵖ` integrability, and positive covariance**: every order statistic is
   coordinatewise monotone on `Fin n → α`, inherits `Lᵖ` integrability from the marginal law under
   `Measure.pi`, and satisfies `0 ≤ cov[orderStatistic i, orderStatistic j; Measure.pi μ]` (and
   the corresponding i.i.d. random-variable form) by positive association of product measures.
2. **Exact two-sample identities and strict covariance**: for `n = 2`, the product identity
   `x_{(0)} x_{(1)} = x_0 x_1` and range identity `x_{(1)} - x_{(0)} = |x_0 - x_1|` yield
   `cov[orderStatistic 0, orderStatistic 1; μ⊗²] = (E|X_0 - X_1|)² / 4`, which is strictly
   positive whenever `0 < Var[id; μ]` (witnessed concretely by `uniformMeasure 0 1`).

## Main declarations

* `ProbabilityTheory.monotone_orderStatistic`: coordinatewise monotonicity of order statistics.
* `ProbabilityTheory.memLp_orderStatistic_pi`, `ProbabilityTheory.integrable_orderStatistic_pi`:
  `Lᵖ` and `L¹` integrability of order statistics under i.i.d. product laws.
* `ProbabilityTheory.cov_orderStatistic_nonneg`,
  `ProbabilityTheory.iIndepFun.cov_orderStatistic_nonneg`,
  `ProbabilityTheory.integral_orderStatistic_mul_ge`: nonnegativity of order-statistic covariances.
* `ProbabilityTheory.orderStatistic_zero_fin_two`, `ProbabilityTheory.orderStatistic_one_fin_two`,
  `ProbabilityTheory.orderStatistic_zero_add_one_fin_two`,
  `ProbabilityTheory.orderStatistic_zero_mul_one_fin_two`,
  `ProbabilityTheory.orderStatistic_one_sub_zero_fin_two`: exact `Fin 2` algebraic identities.
* `ProbabilityTheory.integral_orderStatistic_zero_mul_one_fin_two`,
  `ProbabilityTheory.covariance_orderStatistic_fin_two`,
  `ProbabilityTheory.covariance_orderStatistic_fin_two_pos`,
  `ProbabilityTheory.integral_orderStatistic_zero_mul_integral_lt_fin_two`,
  `ProbabilityTheory.covariance_orderStatistic_fin_two_uniformMeasure_pos`,
  `ProbabilityTheory.covariance_orderStatistic_fin_two_uniformMeasure`: two-sample covariance
  formula, strict positivity criterion, and uniform `[0, 1]` witness.

## Formalization notes

None.

## References

* Qingchao Li, Mohammed El-Hajjar, Ibrahim Hemadeh, Arman Shojaeifard, Alain A. M. Mourad, et
  al., *Reconfigurable Intelligent Surfaces Relying on Non-Diagonal Phase Shift Matrices*,
  arXiv:2203.08184 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Monotonicity, `Lᵖ` Integrability, and Positive Covariance -/

section PositiveCovariance

/-- Every order statistic is coordinatewise monotone on `Fin n → α`. -/
theorem monotone_orderStatistic {α : Type*} [LinearOrder α] (n : ℕ) (k : Fin n) :
    Monotone (TauCeti.orderStatistic k : (Fin n → α) → α) := by
  intro x y hxy
  rw [TauCeti.orderStatistic_le_iff]
  have hk : (k : ℕ) < #{i | y i ≤ TauCeti.orderStatistic k y} :=
    (TauCeti.orderStatistic_le_iff k y (TauCeti.orderStatistic k y)).mp le_rfl
  refine hk.trans_le (Finset.card_le_card fun i hi ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact (hxy i).trans hi

/-- If a real probability measure `μ` has finite `p`-th moment (`MemLp id p μ`), then every
order statistic of an `n`-fold independent sample from `μ` lies in `Lᵖ`. -/
theorem memLp_orderStatistic_pi {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ≥0∞} (hμ : MemLp id p μ) (k : Fin n) :
    MemLp (TauCeti.orderStatistic k) p (Measure.pi fun _ : Fin n ↦ μ) := by
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hcoord : ∀ i : Fin n, MemLp (fun x : Fin n → ℝ ↦ x i) p P := fun i ↦ by
    have hmap : P.map (fun x : Fin n → ℝ ↦ x i) = μ :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (measurable_pi_apply i).aemeasurable).mp (hmap ▸ hμ)
  have hid : MemLp (id : (Fin n → ℝ) → Fin n → ℝ) p P := memLp_pi_iff.mpr hcoord
  refine hid.mono (TauCeti.measurable_orderStatistic k).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [TauCeti.orderStatistic_def, id_eq]
  exact norm_le_pi_norm x (Tuple.sort x k)

/-- If a real probability measure `μ` has finite first moment, every order statistic of an
`n`-fold independent sample from `μ` is integrable. -/
private theorem integrable_orderStatistic_pi {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (k : Fin n) :
    Integrable (TauCeti.orderStatistic k) (Measure.pi fun _ : Fin n ↦ μ) :=
  memLp_one_iff_integrable.mp (memLp_orderStatistic_pi (memLp_one_iff_integrable.mpr hμ) k)

/-- Any two order statistics of an `n`-fold i.i.d. sample from a square-integrable real
probability measure have nonnegative covariance. -/
theorem cov_orderStatistic_nonneg {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (i j : Fin n) :
    0 ≤ cov[TauCeti.orderStatistic i, TauCeti.orderStatistic j; Measure.pi fun _ : Fin n ↦ μ] :=
  (isAssociated_id_pi _).covariance_comp_nonneg
    (monotone_orderStatistic n i) (monotone_orderStatistic n j)
    (TauCeti.measurable_orderStatistic i) (TauCeti.measurable_orderStatistic j)
    (memLp_orderStatistic_pi hμ i) (memLp_orderStatistic_pi hμ j)

/-- Random-variable form of `ProbabilityTheory.cov_orderStatistic_nonneg` for an i.i.d. family of
square-integrable real random variables. -/
theorem iIndepFun.cov_orderStatistic_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ m, HasLaw (X m) μ P) (hμ : MemLp id 2 μ)
    (i j : Fin n) :
    0 ≤ cov[fun ω ↦ TauCeti.orderStatistic i (fun m ↦ X m ω),
      fun ω ↦ TauCeti.orderStatistic j (fun m ↦ X m ω); P] := by
  have hpi := hindep.hasLaw_pi hlaw
  have hcov :
      cov[TauCeti.orderStatistic i, TauCeti.orderStatistic j; Measure.pi fun _ : Fin n ↦ μ] =
        cov[fun ω ↦ TauCeti.orderStatistic i (fun m ↦ X m ω),
          fun ω ↦ TauCeti.orderStatistic j (fun m ↦ X m ω); P] := by
    rw [← hpi.map_eq]
    exact covariance_map_fun (TauCeti.measurable_orderStatistic i).aestronglyMeasurable
      (TauCeti.measurable_orderStatistic j).aestronglyMeasurable hpi.aemeasurable
  rw [← hcov]
  exact ProbabilityTheory.cov_orderStatistic_nonneg hμ i j

/-- Expectation-product inequality for order statistics: for any square-integrable real
probability measure `μ`, `E[X_{(i)}] * E[X_{(j)}] ≤ E[X_{(i)} * X_{(j)}]`. -/
theorem integral_orderStatistic_mul_ge {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (i j : Fin n) :
    (∫ x, TauCeti.orderStatistic i x ∂(Measure.pi fun _ : Fin n ↦ μ)) *
        (∫ x, TauCeti.orderStatistic j x ∂(Measure.pi fun _ : Fin n ↦ μ)) ≤
      ∫ x, TauCeti.orderStatistic i x * TauCeti.orderStatistic j x
        ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have hcov := cov_orderStatistic_nonneg hμ i j
  rw [covariance_eq_sub (memLp_orderStatistic_pi hμ i) (memLp_orderStatistic_pi hμ j)] at hcov
  exact sub_nonneg.mp hcov

end PositiveCovariance

/-! ### 2. Exact Two-Sample Identities and Strict Covariance -/

section FinTwo

/-- For a pair `(x 0, x 1)`, the `0`-th order statistic is `min (x 0) (x 1)`. -/
theorem orderStatistic_zero_fin_two {α : Type*} [LinearOrder α] (x : Fin 2 → α) :
    TauCeti.orderStatistic 0 x = min (x 0) (x 1) := by
  rw [TauCeti.orderStatistic_zero]
  exact le_antisymm
    (le_min (Finset.inf'_le x (Finset.mem_univ 0)) (Finset.inf'_le x (Finset.mem_univ 1)))
    (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> simp)

/-- For a pair `(x 0, x 1)`, the `1`-st order statistic is `max (x 0) (x 1)`. -/
theorem orderStatistic_one_fin_two {α : Type*} [LinearOrder α] (x : Fin 2 → α) :
    TauCeti.orderStatistic 1 x = max (x 0) (x 1) := by
  change TauCeti.orderStatistic (Fin.last 1) x = max (x 0) (x 1)
  rw [TauCeti.orderStatistic_last]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
    (max_le (Finset.le_sup' x (Finset.mem_univ 0)) (Finset.le_sup' x (Finset.mem_univ 1)))

/-- Sum identity for two-sample order statistics: `x_{(0)} + x_{(1)} = x_0 + x_1`. -/
theorem orderStatistic_zero_add_one_fin_two (x : Fin 2 → ℝ) :
    TauCeti.orderStatistic 0 x + TauCeti.orderStatistic 1 x = x 0 + x 1 := by
  rw [orderStatistic_zero_fin_two, orderStatistic_one_fin_two]
  exact min_add_max (x 0) (x 1)

/-- Product identity for two-sample order statistics: `x_{(0)} * x_{(1)} = x_0 * x_1`. -/
theorem orderStatistic_zero_mul_one_fin_two (x : Fin 2 → ℝ) :
    TauCeti.orderStatistic 0 x * TauCeti.orderStatistic 1 x = x 0 * x 1 := by
  rw [orderStatistic_zero_fin_two, orderStatistic_one_fin_two]
  rcases le_total (x 0) (x 1) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, mul_comm]

/-- Range identity for two-sample order statistics: `x_{(1)} - x_{(0)} = |x_0 - x_1|`. -/
theorem orderStatistic_one_sub_zero_fin_two (x : Fin 2 → ℝ) :
    TauCeti.orderStatistic 1 x - TauCeti.orderStatistic 0 x = |x 0 - x 1| := by
  rw [orderStatistic_one_fin_two, orderStatistic_zero_fin_two]
  rcases le_total (x 0) (x 1) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]

/-- For two independent copies from an integrable law `μ`, `E[X_{(0)} X_{(1)}] = (E[X])²`. -/
theorem integral_orderStatistic_zero_mul_one_fin_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    ∫ x, TauCeti.orderStatistic 0 x * TauCeti.orderStatistic 1 x ∂(Measure.pi fun _ : Fin 2 ↦ μ) =
      (∫ u, u ∂μ) ^ 2 := by
  simp_rw [orderStatistic_zero_mul_one_fin_two]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ) 0).symm
  have heq :
      (fun p : ℝ × (Fin 1 → ℝ) ↦
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p) 0 *
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p) 1) =
        fun p : ℝ × (Fin 1 → ℝ) ↦ p.1 * p.2 0 := by
    ext p; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hint : Integrable (fun p : ℝ × (Fin 1 → ℝ) ↦ p.1 * p.2 0)
      (μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) :=
    hμ.mul_prod (integrable_eval (μ := fun _ : Fin 1 ↦ μ) hμ)
  rw [← hmp.integral_comp']
  change ∫ p, ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p) 0 *
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p) 1
      ∂(μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) = (∫ u, u ∂μ) ^ 2
  rw [heq, integral_prod _ hint]
  simp_rw [integral_const_mul, integral_eval (μ := fun _ : Fin 1 ↦ μ), integral_mul_const]
  ring

private lemma integrable_abs_sub_fin_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Integrable (fun x : Fin 2 → ℝ ↦ |x 0 - x 1|) (Measure.pi fun _ : Fin 2 ↦ μ) :=
  ((integrable_eval (μ := fun _ : Fin 2 ↦ μ) hμ).sub
    (integrable_eval (μ := fun _ : Fin 2 ↦ μ) hμ)).abs

/-- Exact two-sample order-statistic covariance identity:
`cov[X_{(0)}, X_{(1)}] = (E|X_0 - X_1|)² / 4`. -/
theorem covariance_orderStatistic_fin_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) :
    cov[TauCeti.orderStatistic 0, TauCeti.orderStatistic 1; Measure.pi fun _ : Fin 2 ↦ μ] =
      (∫ x, |x 0 - x 1| ∂(Measure.pi fun _ : Fin 2 ↦ μ)) ^ 2 / 4 := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  have hint : Integrable id μ := hμ.integrable one_le_two
  have h0L : MemLp (TauCeti.orderStatistic 0) 2 P := memLp_orderStatistic_pi hμ 0
  have h1L : MemLp (TauCeti.orderStatistic 1) 2 P := memLp_orderStatistic_pi hμ 1
  set E0 : ℝ := ∫ x, TauCeti.orderStatistic 0 x ∂P
  set E1 : ℝ := ∫ x, TauCeti.orderStatistic 1 x ∂P
  set m : ℝ := ∫ u, u ∂μ
  let Δ : ℝ := ∫ x, |x 0 - x 1| ∂P
  have hsum : E0 + E1 = 2 * m := by
    change (∫ x, TauCeti.orderStatistic 0 x ∂P) + ∫ x, TauCeti.orderStatistic 1 x ∂P = 2 * m
    rw [← integral_add (h0L.integrable one_le_two) (h1L.integrable one_le_two)]
    simp_rw [orderStatistic_zero_add_one_fin_two]
    rw [integral_add (integrable_eval (μ := fun _ : Fin 2 ↦ μ) hint)
        (integrable_eval (μ := fun _ : Fin 2 ↦ μ) hint),
      integral_eval (μ := fun _ : Fin 2 ↦ μ), integral_eval (μ := fun _ : Fin 2 ↦ μ)]
    change m + m = 2 * m; ring
  have hdiff : E1 - E0 = Δ := by
    change (∫ x, TauCeti.orderStatistic 1 x ∂P) - ∫ x, TauCeti.orderStatistic 0 x ∂P = Δ
    rw [← integral_sub (h1L.integrable one_le_two) (h0L.integrable one_le_two)]
    simp_rw [orderStatistic_one_sub_zero_fin_two]; rfl
  have hmul : ∫ x, TauCeti.orderStatistic 0 x * TauCeti.orderStatistic 1 x ∂P = m ^ 2 :=
    integral_orderStatistic_zero_mul_one_fin_two hint
  rw [covariance_eq_sub h0L h1L]
  change (∫ x, TauCeti.orderStatistic 0 x * TauCeti.orderStatistic 1 x ∂P) - E0 * E1 = Δ ^ 2 / 4
  rw [hmul]
  linarith [show 4 * (E0 * E1) = (E0 + E1) ^ 2 - (E1 - E0) ^ 2 by ring,
    show (E0 + E1) ^ 2 = 4 * m ^ 2 by rw [hsum]; ring,
    show (E1 - E0) ^ 2 = Δ ^ 2 by rw [hdiff]]

private lemma integral_abs_sub_fin_two_pos_of_variance_pos {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hvar : 0 < Var[id; μ]) :
    0 < ∫ x, |x 0 - x 1| ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ abs_nonneg _) ?_
  intro hzero
  have hae : ∀ᵐ x ∂P, |x 0 - x 1| = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (integrable_abs_sub_fin_two (hμ.integrable one_le_two))).mp hzero.symm
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
      (μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)) P :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ μ) 0).symm
  have hae_prod : ∀ᵐ p ∂(μ.prod (Measure.pi fun _ : Fin 1 ↦ μ)), |p.1 - p.2 0| = 0 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hae] with p hp
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply] using hp
  obtain ⟨a, ha⟩ := (Measure.ae_ae_of_ae_prod hae_prod).exists
  have hmap1 : (Measure.pi fun _ : Fin 1 ↦ μ).map (fun b : Fin 1 → ℝ ↦ b 0) = μ :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq
  have ha_mu : id =ᵐ[μ] fun _ ↦ a := by
    have h2 : ∀ᵐ b ∂(Measure.pi fun _ : Fin 1 ↦ μ), b 0 ∈ ({a} : Set ℝ) := by
      filter_upwards [ha] with b hb
      simpa [Set.mem_singleton_iff] using (sub_eq_zero.mp (abs_eq_zero.mp hb)).symm
    have h3 : ∀ᵐ y ∂((Measure.pi fun _ : Fin 1 ↦ μ).map (fun b : Fin 1 → ℝ ↦ b 0)),
        y ∈ ({a} : Set ℝ) :=
      (ae_map_iff (measurable_pi_apply 0).aemeasurable (measurableSet_singleton a)).mpr h2
    rw [hmap1] at h3
    filter_upwards [h3] with y hy
    simpa [Set.mem_singleton_iff] using hy
  have hvar0 : Var[id; μ] = 0 := by
    rw [variance_congr ha_mu]; simp [variance_eq_integral]
  linarith

/-- If `μ` has finite second moment and strictly positive variance, then the minimum and maximum
of two independent draws from `μ` have strictly positive covariance. -/
theorem covariance_orderStatistic_fin_two_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (hvar : 0 < Var[id; μ]) :
    0 < cov[TauCeti.orderStatistic 0, TauCeti.orderStatistic 1;
      Measure.pi fun _ : Fin 2 ↦ μ] := by
  rw [covariance_orderStatistic_fin_two hμ]
  have hpos := integral_abs_sub_fin_two_pos_of_variance_pos hμ hvar
  positivity

/-- Strict expectation-product inequality for two independent draws from a non-degenerate
square-integrable law: `E[X_{(0)}] * E[X_{(1)}] < E[X_{(0)} * X_{(1)}]`. -/
theorem integral_orderStatistic_zero_mul_integral_lt_fin_two {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (hvar : 0 < Var[id; μ]) :
    (∫ x, TauCeti.orderStatistic 0 x ∂(Measure.pi fun _ : Fin 2 ↦ μ)) *
        (∫ x, TauCeti.orderStatistic 1 x ∂(Measure.pi fun _ : Fin 2 ↦ μ)) <
      ∫ x, TauCeti.orderStatistic 0 x * TauCeti.orderStatistic 1 x
        ∂(Measure.pi fun _ : Fin 2 ↦ μ) := by
  have hpos := covariance_orderStatistic_fin_two_pos hμ hvar
  rw [covariance_eq_sub (memLp_orderStatistic_pi hμ 0) (memLp_orderStatistic_pi hμ 1)] at hpos
  exact sub_pos.mp hpos

private lemma memLp_id_uniformMeasure_zero_one :
    MemLp id 2 (TauCeti.Probability.uniformMeasure 0 1) := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hx.1], hx.2⟩

/-- Concrete non-degeneracy witness: the covariance of the two order statistics of two
independent `Uniform(0, 1)` variables is strictly positive (`> 0`). -/
theorem covariance_orderStatistic_fin_two_uniformMeasure_pos :
    0 < cov[TauCeti.orderStatistic 0, TauCeti.orderStatistic 1;
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1] := by
  have hvar : 0 < Var[id; TauCeti.Probability.uniformMeasure 0 1] := by
    rw [TauCeti.Probability.variance_id_uniformMeasure zero_le_one]; norm_num
  exact covariance_orderStatistic_fin_two_pos memLp_id_uniformMeasure_zero_one hvar

/-- Exact covariance value `1 / 36` for the minimum and maximum of two independent
`Uniform(0, 1)` random variables. -/
theorem covariance_orderStatistic_fin_two_uniformMeasure :
    cov[TauCeti.orderStatistic 0, TauCeti.orderStatistic 1;
      Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1] = 1 / 36 := by
  let U := TauCeti.Probability.uniformMeasure 0 1
  have hmem : MemLp id 2 U := memLp_id_uniformMeasure_zero_one
  rw [covariance_orderStatistic_fin_two hmem]
  have hint_abs : ∫ x, |x 0 - x 1| ∂(Measure.pi fun _ : Fin 2 ↦ U) = 1 / 3 := by
    have hmp : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm
        (U.prod (Measure.pi fun _ : Fin 1 ↦ U)) (Measure.pi fun _ : Fin 2 ↦ U) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ U) 0).symm
    rw [← hmp.integral_comp']
    have heq : (fun p : ℝ × (Fin 1 → ℝ) ↦
          |((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p) 0 -
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p) 1|) =
        fun p : ℝ × (Fin 1 → ℝ) ↦ |p.1 - p.2 0| := by
      ext p; simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    change ∫ p, ((fun x : Fin 2 → ℝ ↦ |x 0 - x 1|)
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p))
        ∂(U.prod (Measure.pi fun _ : Fin 1 ↦ U)) = 1 / 3
    dsimp only
    rw [heq]
    have hprod_int : Integrable (fun p : ℝ × (Fin 1 → ℝ) ↦ |p.1 - p.2 0|)
        (U.prod (Measure.pi fun _ : Fin 1 ↦ U)) := by
      have hi : Integrable id U := hmem.integrable one_le_two
      exact ((hi.comp_fst _).sub ((integrable_eval (μ := fun _ : Fin 1 ↦ U) hi).comp_snd _)).abs
    rw [integral_prod _ hprod_int]
    have hinner (a : ℝ) (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
        ∫ b : Fin 1 → ℝ, |a - b 0| ∂(Measure.pi fun _ : Fin 1 ↦ U) =
          a ^ 2 / 2 + (1 - a) ^ 2 / 2 := by
      have heval := measurePreserving_eval (fun _ : Fin 1 ↦ U) 0
      have habs : Continuous (fun y : ℝ ↦ |a - y|) := continuous_const.sub continuous_id |>.abs
      have h1 : (∫ y : ℝ, |a - y| ∂((Measure.pi fun _ : Fin 1 ↦ U).map (Function.eval 0))) =
          ∫ b : Fin 1 → ℝ, |a - b 0| ∂(Measure.pi fun _ : Fin 1 ↦ U) :=
        integral_map (measurable_pi_apply 0).aemeasurable habs.aestronglyMeasurable
      rw [← h1, heval.map_eq, TauCeti.Probability.integral_uniformMeasure zero_le_one]
      simp only [sub_zero, inv_one, one_smul]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (habs.intervalIntegrable 0 a) (habs.intervalIntegrable a 1)]
      have hid0a : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 a :=
        continuous_id.intervalIntegrable 0 a
      have hida1 : IntervalIntegrable (fun x : ℝ ↦ x) volume a 1 :=
        continuous_id.intervalIntegrable a 1
      have hl : ∫ y in (0 : ℝ)..a, |a - y| = a ^ 2 / 2 := by
        rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ a - y) (fun y hy ↦ by
          rw [Set.uIcc_of_le ha.1.le] at hy; exact abs_of_nonneg (sub_nonneg.mpr hy.2))]
        rw [intervalIntegral.integral_sub intervalIntegrable_const hid0a,
          intervalIntegral.integral_const, integral_id]
        simp only [sub_zero, smul_eq_mul]
        ring
      have hr : ∫ y in a..1, |a - y| = (1 - a) ^ 2 / 2 := by
        rw [intervalIntegral.integral_congr (g := fun y : ℝ ↦ y - a) (fun y hy ↦ by
          rw [Set.uIcc_of_le ha.2] at hy; rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr hy.1))]
        rw [intervalIntegral.integral_sub hida1 intervalIntegrable_const,
          integral_id, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
      rw [hl, hr]
    have houter :
        ∫ a : ℝ, (∫ b : Fin 1 → ℝ, |a - b 0| ∂(Measure.pi fun _ : Fin 1 ↦ U)) ∂U =
          ∫ a : ℝ, (a ^ 2 / 2 + (1 - a) ^ 2 / 2) ∂U :=
      integral_congr_ae
        (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun a ha ↦ hinner a ha)
    rw [houter, TauCeti.Probability.integral_uniformMeasure zero_le_one]
    simp only [sub_zero, inv_one, one_smul]
    have hi1 : IntervalIntegrable (fun a : ℝ ↦ a ^ 2 / 2) volume 0 1 :=
      ((continuous_pow 2).div_const 2).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun a : ℝ ↦ (1 - a) ^ 2 / 2) volume 0 1 :=
      (((continuous_const.sub continuous_id).pow 2).div_const 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div,
      intervalIntegral.integral_div]
    have hsub : ∫ a in (0 : ℝ)..1, (1 - a) ^ 2 = ∫ a in (0 : ℝ)..1, a ^ 2 := by
      simpa only [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ 2) 1 (a := 0) (b := 1)
    rw [hsub, integral_pow]; norm_num
  rw [hint_abs]; norm_num

end FinTwo

end ProbabilityTheory
