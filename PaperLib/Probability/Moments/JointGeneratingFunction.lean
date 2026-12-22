module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.GeneratingFunction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Bivariate Probability-Generating Functions

This module defines the bivariate (joint) probability-generating function
`ProbabilityTheory.jointPgf` of a pair of natural-number-valued random variables `(X, Y)` with
respect to a measure `μ` and develops its measure-theoretic and probabilistic calculus under
standard Lean axioms.

## Main declarations

* `ProbabilityTheory.jointPgf` and `ProbabilityTheory.jointPgf_def`:
  the bivariate probability-generating function `∫ ω, z₁ ^ X ω * z₂ ^ Y ω ∂μ`.
* `ProbabilityTheory.integrable_pow_mul_pow_of_abs_le_one`,
  `ProbabilityTheory.abs_jointPgf_le_measure_univ`, and `ProbabilityTheory.abs_jointPgf_le_one`:
  integrability and uniform bounds on the closed bidisc `|z₁| ≤ 1`, `|z₂| ≤ 1`.
* `ProbabilityTheory.jointPgf_congr`, `ProbabilityTheory.jointPgf_comm`,
  `ProbabilityTheory.jointPgf_diag`, `ProbabilityTheory.jointPgf_nonneg`,
  `ProbabilityTheory.jointPgf_one_right`, `ProbabilityTheory.jointPgf_one_left`,
  `ProbabilityTheory.jointPgf_one_one`,
  `ProbabilityTheory.jointPgf_one_one_of_isProbabilityMeasure`,
  `ProbabilityTheory.jointPgf_zero_measure`, `ProbabilityTheory.jointPgf_const`, and
  `ProbabilityTheory.jointPgf_dirac`: congruence, symmetry, diagonal, nonnegativity, and marginal
  specializations to `TauCeti.Probability.pgf`, and evaluations on zero, constant, and Dirac laws.
* `ProbabilityTheory.jointPgf_zero_one`, `ProbabilityTheory.jointPgf_one_zero`, and
  `ProbabilityTheory.jointPgf_zero_zero`: boundary mass evaluations at `(0, 1)`, `(1, 0)`, and
  `(0, 0)`.
* `ProbabilityTheory.jointPgf_map`, `ProbabilityTheory.jointPgf_fst_snd_map`,
  `ProbabilityTheory.jointPgf_comp_measurePreserving`, and
  `ProbabilityTheory.IdentDistrib.jointPgf_eq`: pushforward, measure-preserving composition, and
  joint-law invariance.
* `ProbabilityTheory.IndepFun.jointPgf_eq_mul`, `ProbabilityTheory.IndepFun.jointPgf_add`,
  `ProbabilityTheory.iIndepFun.jointPgf_sum`, and
  `ProbabilityTheory.jointPgf_sum_of_identDistrib`: factorization into marginal generating
  functions under independence and multiplicativity over sums of independent random pairs.
* `ProbabilityTheory.hasSum_jointPgf_prod`, `ProbabilityTheory.jointPgf_eq_tsum_tsum`,
  `ProbabilityTheory.jointPgf_zero_left_eq_tsum`, and
  `ProbabilityTheory.jointPgf_zero_right_eq_tsum`: bivariate power-series expansion in the joint
  atom masses on `|z₁| ≤ 1`, `|z₂| ≤ 1`.
* `ProbabilityTheory.jointPgf_prod`, `ProbabilityTheory.jointPgf_poissonMeasure_prod`, and
  `ProbabilityTheory.jointPgf_diag_poissonMeasure`: product-measure factorization and closed-form
  independent and comonotonic Poisson benchmarks.

## References

* Antonio Di Crescenzo, Paola Paraggio, *Modelling the random spreading of fake news through a
  two-dimensional time-inhomogeneous birth-death process*, arXiv:2405.06123 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Basic

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}

/-- The bivariate probability-generating function of a pair of natural-number-valued random
variables `X` and `Y` with respect to a measure `μ`, evaluated at `(z₁, z₂) ∈ ℝ × ℝ`. -/
def jointPgf (X Y : Ω → ℕ) (μ : Measure Ω) (z₁ z₂ : ℝ) : ℝ :=
  ∫ ω, z₁ ^ X ω * z₂ ^ Y ω ∂μ

/-- Defining Bochner-integral formula for `jointPgf`. -/
theorem jointPgf_def (X Y : Ω → ℕ) (μ : Measure Ω) (z₁ z₂ : ℝ) :
    jointPgf X Y μ z₁ z₂ = ∫ ω, z₁ ^ X ω * z₂ ^ Y ω ∂μ :=
  (rfl)

/-- `jointPgf` respects almost-everywhere equality in both random variables. -/
theorem jointPgf_congr {X X' Y Y' : Ω → ℕ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y')
    {z₁ z₂ : ℝ} :
    jointPgf X Y μ z₁ z₂ = jointPgf X' Y' μ z₁ z₂ := by
  rw [jointPgf_def, jointPgf_def]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hω₁ hω₂
  rw [hω₁, hω₂]

/-- Swapping the two random variables swaps the two arguments of `jointPgf`. -/
theorem jointPgf_comm (X Y : Ω → ℕ) (μ : Measure Ω) (z₁ z₂ : ℝ) :
    jointPgf X Y μ z₁ z₂ = jointPgf Y X μ z₂ z₁ := by
  simp_rw [jointPgf_def, mul_comm]

/-- When the two random variables coincide, `jointPgf X X` reduces to the univariate
probability-generating function evaluated at `z₁ * z₂`. -/
theorem jointPgf_diag (X : Ω → ℕ) (μ : Measure Ω) (z₁ z₂ : ℝ) :
    jointPgf X X μ z₁ z₂ = TauCeti.Probability.pgf X μ (z₁ * z₂) := by
  simp_rw [jointPgf_def, TauCeti.Probability.pgf_def, mul_pow]

/-- For nonnegative arguments `z₁, z₂ ≥ 0`, the bivariate probability-generating function is
nonnegative. -/
theorem jointPgf_nonneg (X Y : Ω → ℕ) (μ : Measure Ω) {z₁ z₂ : ℝ}
    (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂) :
    0 ≤ jointPgf X Y μ z₁ z₂ := by
  rw [jointPgf_def]
  exact integral_nonneg fun ω ↦ mul_nonneg (pow_nonneg hz₁ _) (pow_nonneg hz₂ _)

@[simp]
theorem jointPgf_one_right (X Y : Ω → ℕ) (μ : Measure Ω) (z₁ : ℝ) :
    jointPgf X Y μ z₁ 1 = TauCeti.Probability.pgf X μ z₁ := by
  simp [jointPgf_def, TauCeti.Probability.pgf_def]

@[simp]
theorem jointPgf_one_left (X Y : Ω → ℕ) (μ : Measure Ω) (z₂ : ℝ) :
    jointPgf X Y μ 1 z₂ = TauCeti.Probability.pgf Y μ z₂ := by
  simp [jointPgf_def, TauCeti.Probability.pgf_def]

/-- Evaluating `jointPgf` at `(1, 1)` returns the real-valued total mass of `μ`. -/
theorem jointPgf_one_one (X Y : Ω → ℕ) (μ : Measure Ω) :
    jointPgf X Y μ 1 1 = μ.real Set.univ := by
  simp

/-- Under a probability measure, evaluating `jointPgf` at `(1, 1)` gives `1`. -/
theorem jointPgf_one_one_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    (X Y : Ω → ℕ) :
    jointPgf X Y μ 1 1 = 1 := by
  simp

@[simp]
theorem jointPgf_zero_measure (X Y : Ω → ℕ) (z₁ z₂ : ℝ) :
    jointPgf X Y (0 : Measure Ω) z₁ z₂ = 0 := by
  simp [jointPgf_def]

@[simp]
theorem jointPgf_const (n k : ℕ) (μ : Measure Ω) (z₁ z₂ : ℝ) :
    jointPgf (fun _ ↦ n) (fun _ ↦ k) μ z₁ z₂ = μ.real Set.univ * (z₁ ^ n * z₂ ^ k) := by
  simp [jointPgf_def]

/-- Evaluation of `jointPgf` with respect to a Dirac point mass at `ω₀`. -/
@[simp]
theorem jointPgf_dirac [MeasurableSingletonClass Ω] (X Y : Ω → ℕ) (ω₀ : Ω) (z₁ z₂ : ℝ) :
    jointPgf X Y (Measure.dirac ω₀) z₁ z₂ = z₁ ^ X ω₀ * z₂ ^ Y ω₀ := by
  rw [jointPgf_def, integral_dirac]

private lemma norm_pow_mul_pow_le_one {z₁ z₂ : ℝ} (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1)
    (n k : ℕ) :
    ‖z₁ ^ n * z₂ ^ k‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  calc
    |z₁| ^ n * |z₂| ^ k ≤ 1 * 1 :=
      mul_le_mul (pow_le_one₀ (abs_nonneg z₁) hz₁) (pow_le_one₀ (abs_nonneg z₂) hz₂)
        (pow_nonneg (abs_nonneg z₂) k) zero_le_one
    _ = 1 := mul_one 1

/-- Under a finite measure, the bivariate generating-function integrand is integrable on the
closed bidisc `|z₁| ≤ 1`, `|z₂| ≤ 1`. -/
theorem integrable_pow_mul_pow_of_abs_le_one [IsFiniteMeasure μ] {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {z₁ z₂ : ℝ}
    (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    Integrable (fun ω ↦ z₁ ^ X ω * z₂ ^ Y ω) μ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((hX.const_pow z₁).mul (hY.const_pow z₂)).aestronglyMeasurable ?_
  filter_upwards with ω
  simpa only [norm_one] using norm_pow_mul_pow_le_one hz₁ hz₂ (X ω) (Y ω)

/-- On the closed bidisc `|z₁| ≤ 1`, `|z₂| ≤ 1`, the absolute value of `jointPgf` under a finite
measure is bounded by the total mass `μ.real Set.univ`. -/
theorem abs_jointPgf_le_measure_univ [IsFiniteMeasure μ] (X Y : Ω → ℕ) {z₁ z₂ : ℝ}
    (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    |jointPgf X Y μ z₁ z₂| ≤ μ.real Set.univ := by
  rw [jointPgf_def, ← Real.norm_eq_abs]
  simpa only [one_mul] using
    norm_integral_le_of_norm_le_const (μ := μ) (C := (1 : ℝ))
      (Filter.Eventually.of_forall fun ω ↦ norm_pow_mul_pow_le_one hz₁ hz₂ (X ω) (Y ω))

/-- On the closed bidisc `|z₁| ≤ 1`, `|z₂| ≤ 1`, the absolute value of `jointPgf` under a
probability measure is at most `1`. -/
theorem abs_jointPgf_le_one [IsProbabilityMeasure μ] (X Y : Ω → ℕ) {z₁ z₂ : ℝ}
    (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    |jointPgf X Y μ z₁ z₂| ≤ 1 :=
  (abs_jointPgf_le_measure_univ X Y hz₁ hz₂).trans_eq (by simp)

/-- Evaluating `jointPgf` at `(0, 1)` recovers the real-valued marginal atom mass
`μ.real {ω | X ω = 0}` (both sides vanish if `{ω | X ω = 0}` has infinite measure). -/
theorem jointPgf_zero_one {X : Ω → ℕ} (hX : AEMeasurable X μ) (Y : Ω → ℕ) :
    jointPgf X Y μ 0 1 = μ.real {ω | X ω = 0} := by
  have heq : ({ω | X ω = 0} : Set Ω) =ᵐ[μ] {ω | hX.mk X ω = 0} := by
    filter_upwards [hX.ae_eq_mk] with ω hω
    simp [hω]
  have hind : (fun ω ↦ (0 : ℝ) ^ hX.mk X ω) = Set.indicator {ω | hX.mk X ω = 0} 1 := by
    ext ω
    cases h : hX.mk X ω <;> simp [h]
  have hmeas : MeasurableSet {ω | hX.mk X ω = 0} := hX.measurable_mk (measurableSet_singleton 0)
  rw [jointPgf_one_right, TauCeti.Probability.pgf_congr_ae hX.ae_eq_mk,
    TauCeti.Probability.pgf_def, hind, integral_indicator_one hmeas, measureReal_congr heq]

/-- Evaluating `jointPgf` at `(1, 0)` recovers the real-valued marginal atom mass
`μ.real {ω | Y ω = 0}` (both sides vanish if `{ω | Y ω = 0}` has infinite measure). -/
theorem jointPgf_one_zero (X : Ω → ℕ) {Y : Ω → ℕ} (hY : AEMeasurable Y μ) :
    jointPgf X Y μ 1 0 = μ.real {ω | Y ω = 0} := by
  rw [jointPgf_comm, jointPgf_zero_one hY X]

/-- Evaluating `jointPgf` at `(0, 0)` recovers the real-valued joint atom mass at the origin
`μ.real {ω | X ω = 0 ∧ Y ω = 0}` (both sides vanish if the set has infinite measure). -/
theorem jointPgf_zero_zero {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) :
    jointPgf X Y μ 0 0 = μ.real {ω | X ω = 0 ∧ Y ω = 0} := by
  have heq :
      ({ω | X ω = 0 ∧ Y ω = 0} : Set Ω) =ᵐ[μ] {ω | hX.mk X ω = 0 ∧ hY.mk Y ω = 0} := by
    filter_upwards [hX.ae_eq_mk, hY.ae_eq_mk] with ω hω₁ hω₂
    simp [hω₁, hω₂]
  have hind :
      (fun ω ↦ (0 : ℝ) ^ hX.mk X ω * (0 : ℝ) ^ hY.mk Y ω) =
        Set.indicator {ω | hX.mk X ω = 0 ∧ hY.mk Y ω = 0} 1 := by
    ext ω
    cases hx : hX.mk X ω <;> cases hy : hY.mk Y ω <;> simp [hx, hy]
  have hmeas : MeasurableSet {ω | hX.mk X ω = 0 ∧ hY.mk Y ω = 0} :=
    (hX.measurable_mk (measurableSet_singleton 0)).inter
      (hY.measurable_mk (measurableSet_singleton 0))
  rw [jointPgf_congr hX.ae_eq_mk hY.ae_eq_mk, jointPgf_def, hind,
    integral_indicator_one hmeas, measureReal_congr heq]

/-- Change-of-variables formula for `jointPgf` under pushforward `Measure.map`. -/
theorem jointPgf_map {f : Ω' → Ω} {ν : Measure Ω'} (hf : AEMeasurable f ν)
    {X Y : Ω → ℕ} (hX : AEMeasurable X (ν.map f)) (hY : AEMeasurable Y (ν.map f))
    (z₁ z₂ : ℝ) :
    jointPgf X Y (ν.map f) z₁ z₂ = jointPgf (X ∘ f) (Y ∘ f) ν z₁ z₂ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ z₁ ^ X ω * z₂ ^ Y ω) (ν.map f) :=
    (hX.const_pow z₁).aestronglyMeasurable.mul (hY.const_pow z₂).aestronglyMeasurable
  rw [jointPgf_def, jointPgf_def, integral_map hf hmeas]
  rfl

/-- `jointPgf X Y μ` equals `jointPgf Prod.fst Prod.snd` on the joint law
`μ.map (fun ω ↦ (X ω, Y ω))`. -/
theorem jointPgf_fst_snd_map {X Y : Ω → ℕ} (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (z₁ z₂ : ℝ) :
    jointPgf Prod.fst Prod.snd (μ.map fun ω ↦ (X ω, Y ω)) z₁ z₂ =
      jointPgf X Y μ z₁ z₂ :=
  jointPgf_map (hX.prodMk hY) measurable_fst.aemeasurable measurable_snd.aemeasurable z₁ z₂

/-- Invariance of `jointPgf` under composition with a measure-preserving map. -/
theorem jointPgf_comp_measurePreserving {f : Ω' → Ω} {ν : Measure Ω'}
    (hf : MeasurePreserving f ν μ) {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (z₁ z₂ : ℝ) :
    jointPgf (X ∘ f) (Y ∘ f) ν z₁ z₂ = jointPgf X Y μ z₁ z₂ := by
  rw [← hf.map_eq] at hX hY ⊢
  exact (jointPgf_map hf.measurable.aemeasurable hX hY z₁ z₂).symm

/-- Identically distributed random pairs have equal bivariate probability-generating
functions. -/
theorem IdentDistrib.jointPgf_eq {X Y : Ω → ℕ} {X' Y' : Ω' → ℕ} {ν : Measure Ω'}
    (h : IdentDistrib (fun ω ↦ (X ω, Y ω)) (fun ω' ↦ (X' ω', Y' ω')) μ ν)
    (z₁ z₂ : ℝ) :
    jointPgf X Y μ z₁ z₂ = jointPgf X' Y' ν z₁ z₂ := by
  have hX : AEMeasurable X μ := measurable_fst.comp_aemeasurable h.aemeasurable_fst
  have hY : AEMeasurable Y μ := measurable_snd.comp_aemeasurable h.aemeasurable_fst
  have hX' : AEMeasurable X' ν := measurable_fst.comp_aemeasurable h.aemeasurable_snd
  have hY' : AEMeasurable Y' ν := measurable_snd.comp_aemeasurable h.aemeasurable_snd
  rw [← jointPgf_fst_snd_map hX hY, ← jointPgf_fst_snd_map hX' hY', h.map_eq]

end Basic

section Independence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If `X` and `Y` are independent almost-everywhere measurable random variables, their joint
probability-generating function factors as the product of their marginal generating functions. -/
theorem IndepFun.jointPgf_eq_mul {X Y : Ω → ℕ} (hXY : X ⟂ᵢ[μ] Y)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) (z₁ z₂ : ℝ) :
    jointPgf X Y μ z₁ z₂ =
      TauCeti.Probability.pgf X μ z₁ * TauCeti.Probability.pgf Y μ z₂ := by
  have hind : (fun ω ↦ z₁ ^ X ω) ⟂ᵢ[μ] (fun ω ↦ z₂ ^ Y ω) :=
    hXY.comp (measurable_id.const_pow z₁) (measurable_id.const_pow z₂)
  rw [jointPgf_def, TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact hind.integral_fun_mul_eq_mul_integral
    (hX.const_pow z₁).aestronglyMeasurable (hY.const_pow z₂).aestronglyMeasurable

/-- For two independent pairs `(X₁, Y₁)` and `(X₂, Y₂)` of almost-everywhere measurable
`ℕ`-valued random variables, the bivariate probability-generating function of their componentwise
sum equals the product of their bivariate probability-generating functions. -/
theorem IndepFun.jointPgf_add {X₁ Y₁ X₂ Y₂ : Ω → ℕ}
    (h : IndepFun (fun ω ↦ (X₁ ω, Y₁ ω)) (fun ω ↦ (X₂ ω, Y₂ ω)) μ)
    (hX₁ : AEMeasurable X₁ μ) (hY₁ : AEMeasurable Y₁ μ)
    (hX₂ : AEMeasurable X₂ μ) (hY₂ : AEMeasurable Y₂ μ) (z₁ z₂ : ℝ) :
    jointPgf (X₁ + X₂) (Y₁ + Y₂) μ z₁ z₂ =
      jointPgf X₁ Y₁ μ z₁ z₂ * jointPgf X₂ Y₂ μ z₁ z₂ := by
  have hφ : Measurable (fun p : ℕ × ℕ ↦ z₁ ^ p.1 * z₂ ^ p.2) :=
    (measurable_fst.const_pow z₁).mul (measurable_snd.const_pow z₂)
  have hind :
      (fun ω ↦ z₁ ^ X₁ ω * z₂ ^ Y₁ ω) ⟂ᵢ[μ] (fun ω ↦ z₁ ^ X₂ ω * z₂ ^ Y₂ ω) :=
    h.comp hφ hφ
  rw [jointPgf_def, jointPgf_def, jointPgf_def,
    ← hind.integral_fun_mul_eq_mul_integral
      ((hX₁.const_pow z₁).aestronglyMeasurable.mul (hY₁.const_pow z₂).aestronglyMeasurable)
      ((hX₂.const_pow z₁).aestronglyMeasurable.mul (hY₂.const_pow z₂).aestronglyMeasurable)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, pow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- For a mutually independent family of pairs `(X i, Y i)` of almost-everywhere measurable
`ℕ`-valued random variables, the bivariate probability-generating function of their finite
componentwise sum factors into the product of the individual bivariate generating functions. -/
theorem iIndepFun.jointPgf_sum {ι : Type*} {X Y : ι → Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ) (s : Finset ι)
    (hX : ∀ i ∈ s, AEMeasurable (X i) μ) (hY : ∀ i ∈ s, AEMeasurable (Y i) μ)
    (z₁ z₂ : ℝ) :
    jointPgf (∑ i ∈ s, X i) (∑ i ∈ s, Y i) μ z₁ z₂ =
      ∏ i ∈ s, jointPgf (X i) (Y i) μ z₁ z₂ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  classical
  let Z : s → Ω → ℝ := fun i ω ↦ z₁ ^ X i ω * z₂ ^ Y i ω
  have hZ_indep : iIndepFun Z μ := by
    have hPs : iIndepFun (fun i : s ↦ fun ω ↦ (X i ω, Y i ω)) μ :=
      iIndepFun.precomp Subtype.val_injective h_indep
    have hφ : Measurable (fun p : ℕ × ℕ ↦ z₁ ^ p.1 * z₂ ^ p.2) :=
      (measurable_fst.const_pow z₁).mul (measurable_snd.const_pow z₂)
    exact hPs.comp (fun (_ : s) (p : ℕ × ℕ) ↦ z₁ ^ p.1 * z₂ ^ p.2) fun _ ↦ hφ
  have hZ_meas : ∀ i : s, AEStronglyMeasurable (Z i) μ := fun i ↦
    (((hX i i.property).const_pow z₁).mul ((hY i i.property).const_pow z₂)).aestronglyMeasurable
  calc
    jointPgf (∑ i ∈ s, X i) (∑ i ∈ s, Y i) μ z₁ z₂ = ∫ ω, ∏ i : s, Z i ω ∂μ := by
      rw [jointPgf_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      simp only [Z, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_apply]
      rw [← Finset.sum_coe_sort s (fun i ↦ X i ω), ← Finset.sum_coe_sort s (fun i ↦ Y i ω)]
    _ = ∏ i : s, ∫ ω, Z i ω ∂μ := hZ_indep.integral_fun_prod_eq_prod_integral hZ_meas
    _ = ∏ i ∈ s, jointPgf (X i) (Y i) μ z₁ z₂ := by
      simpa only [Z, jointPgf_def] using
        (Finset.prod_coe_sort s fun i ↦ jointPgf (X i) (Y i) μ z₁ z₂)

/-- For a finite family of independent and identically distributed `ℕ × ℕ`-valued random pairs,
the bivariate probability-generating function of the componentwise sum is the `#s`-th power of
the common bivariate generating function. -/
theorem jointPgf_sum_of_identDistrib {ι : Type*} {X Y : ι → Ω → ℕ} {X₀ Y₀ : Ω → ℕ}
    (h_indep : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) μ) (s : Finset ι)
    (hident : ∀ i ∈ s, IdentDistrib (fun ω ↦ (X i ω, Y i ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) μ μ)
    (z₁ z₂ : ℝ) :
    jointPgf (∑ i ∈ s, X i) (∑ i ∈ s, Y i) μ z₁ z₂ =
      jointPgf X₀ Y₀ μ z₁ z₂ ^ s.card := by
  have hX : ∀ i ∈ s, AEMeasurable (X i) μ := fun i hi ↦
    measurable_fst.comp_aemeasurable (hident i hi).aemeasurable_fst
  have hY : ∀ i ∈ s, AEMeasurable (Y i) μ := fun i hi ↦
    measurable_snd.comp_aemeasurable (hident i hi).aemeasurable_fst
  rw [h_indep.jointPgf_sum s hX hY z₁ z₂]
  exact Finset.prod_eq_pow_card fun i hi ↦ (hident i hi).jointPgf_eq z₁ z₂

end Independence

section SeriesAndPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma summable_jointPgf_prod [IsFiniteMeasure μ] {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {z₁ z₂ : ℝ}
    (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    Summable (fun p : ℕ × ℕ ↦ μ.real {ω | X ω = p.1 ∧ Y ω = p.2} * z₁ ^ p.1 * z₂ ^ p.2) := by
  let ν : Measure (ℕ × ℕ) := μ.map fun ω ↦ (X ω, Y ω)
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.prodMk hY
  have hint : Integrable (fun p : ℕ × ℕ ↦ z₁ ^ p.1 * z₂ ^ p.2) ν :=
    integrable_pow_mul_pow_of_abs_le_one measurable_fst.aemeasurable
      measurable_snd.aemeasurable hz₁ hz₂
  have hnorm : Summable (fun p : ℕ × ℕ ↦ ν.real {p} * ‖z₁ ^ p.1 * z₂ ^ p.2‖) :=
    summable_measureReal_mul_norm_of_integrable hint
  refine Summable.of_norm ?_
  refine hnorm.congr fun p ↦ ?_
  have hmass : ν.real {p} = μ.real {ω | X ω = p.1 ∧ Y ω = p.2} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hXY (measurableSet_singleton p)]
    congr 2
    ext ω
    simp [Prod.ext_iff]
  simp only [hmass, mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]

/-- On the closed bidisc `|z₁| ≤ 1`, `|z₂| ≤ 1`, the bivariate probability-generating function
of a finite measure is the sum over `ℕ × ℕ` of the joint atom masses weighted by
`z₁ ^ n * z₂ ^ k`. -/
theorem hasSum_jointPgf_prod [IsFiniteMeasure μ] {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {z₁ z₂ : ℝ}
    (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    HasSum (fun p : ℕ × ℕ ↦ μ.real {ω | X ω = p.1 ∧ Y ω = p.2} * z₁ ^ p.1 * z₂ ^ p.2)
      (jointPgf X Y μ z₁ z₂) := by
  let ν : Measure (ℕ × ℕ) := μ.map fun ω ↦ (X ω, Y ω)
  have hXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) μ := hX.prodMk hY
  have hint : Integrable (fun p : ℕ × ℕ ↦ z₁ ^ p.1 * z₂ ^ p.2) ν :=
    integrable_pow_mul_pow_of_abs_le_one measurable_fst.aemeasurable
      measurable_snd.aemeasurable hz₁ hz₂
  have hsum := (summable_jointPgf_prod hX hY hz₁ hz₂).hasSum
  have heq :
      ∑' p : ℕ × ℕ, μ.real {ω | X ω = p.1 ∧ Y ω = p.2} * z₁ ^ p.1 * z₂ ^ p.2 =
        jointPgf X Y μ z₁ z₂ := by
    rw [← jointPgf_fst_snd_map hX hY z₁ z₂, jointPgf_def, integral_countable hint]
    refine tsum_congr fun p ↦ ?_
    rw [smul_eq_mul, mul_assoc]
    congr 1
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hXY (measurableSet_singleton p)]
    congr 2
    ext ω
    simp [Prod.ext_iff]
  rwa [heq] at hsum

/-- Iterated power-series representation of `jointPgf` on the closed bidisc `|z₁| ≤ 1`,
`|z₂| ≤ 1` under a finite measure. -/
theorem jointPgf_eq_tsum_tsum [IsFiniteMeasure μ] {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {z₁ z₂ : ℝ}
    (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    jointPgf X Y μ z₁ z₂ =
      ∑' n : ℕ, ∑' k : ℕ, μ.real {ω | X ω = n ∧ Y ω = k} * z₁ ^ n * z₂ ^ k := by
  rw [← (hasSum_jointPgf_prod hX hY hz₁ hz₂).tsum_eq]
  exact Summable.tsum_prod (summable_jointPgf_prod hX hY hz₁ hz₂)

/-- Power-series representation of `jointPgf X Y μ 0 z₂` along the slice `z₁ = 0`, `|z₂| ≤ 1`. -/
theorem jointPgf_zero_left_eq_tsum [IsFiniteMeasure μ] {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {z₂ : ℝ} (hz₂ : |z₂| ≤ 1) :
    jointPgf X Y μ 0 z₂ =
      ∑' k : ℕ, μ.real {ω | X ω = 0 ∧ Y ω = k} * z₂ ^ k := by
  have hz₀ : |(0 : ℝ)| ≤ 1 := by simp
  rw [jointPgf_eq_tsum_tsum hX hY hz₀ hz₂, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

/-- Power-series representation of `jointPgf X Y μ z₁ 0` along the slice `|z₁| ≤ 1`, `z₂ = 0`. -/
theorem jointPgf_zero_right_eq_tsum [IsFiniteMeasure μ] {X Y : Ω → ℕ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ) {z₁ : ℝ} (hz₁ : |z₁| ≤ 1) :
    jointPgf X Y μ z₁ 0 =
      ∑' n : ℕ, μ.real {ω | X ω = n ∧ Y ω = 0} * z₁ ^ n := by
  rw [jointPgf_comm, jointPgf_zero_left_eq_tsum hY hX hz₁]
  refine tsum_congr fun n ↦ ?_
  congr 2
  ext ω
  exact and_comm

/-- Under a product of probability measures on `ℕ × ℕ`, `jointPgf Prod.fst Prod.snd` factors as
the product of the two coordinate probability-generating functions. -/
theorem jointPgf_prod (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (z₁ z₂ : ℝ) :
    jointPgf Prod.fst Prod.snd (μ₁.prod μ₂) z₁ z₂ =
      TauCeti.Probability.pgf id μ₁ z₁ * TauCeti.Probability.pgf id μ₂ z₂ := by
  have hind : IndepFun (Prod.fst : ℕ × ℕ → ℕ) Prod.snd (μ₁.prod μ₂) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp [Measure.map_fst_prod, Measure.map_snd_prod]
  rw [hind.jointPgf_eq_mul measurable_fst.aemeasurable measurable_snd.aemeasurable z₁ z₂,
    ← TauCeti.Probability.pgf_map measurable_fst.aemeasurable z₁,
    ← TauCeti.Probability.pgf_map measurable_snd.aemeasurable z₂]
  simp [Measure.map_fst_prod, Measure.map_snd_prod]

/-- Benchmark evaluation of `jointPgf` on the product of two Poisson laws `Po(r₁) × Po(r₂)`. -/
theorem jointPgf_poissonMeasure_prod (r₁ r₂ : ℝ≥0) (z₁ z₂ : ℝ) :
    jointPgf Prod.fst Prod.snd ((poissonMeasure r₁).prod (poissonMeasure r₂)) z₁ z₂ =
      Real.exp ((r₁ : ℝ) * (z₁ - 1) + (r₂ : ℝ) * (z₂ - 1)) := by
  rw [jointPgf_prod, TauCeti.Probability.pgf_poissonMeasure,
    TauCeti.Probability.pgf_poissonMeasure, ← Real.exp_add]

/-- Diagonal benchmark on a single Poisson law `Po(r)`: the comonotonic pair `(id, id)` has
bivariate generating function `exp (r * (z₁ * z₂ - 1))`. -/
theorem jointPgf_diag_poissonMeasure (r : ℝ≥0) (z₁ z₂ : ℝ) :
    jointPgf id id (poissonMeasure r) z₁ z₂ = Real.exp ((r : ℝ) * (z₁ * z₂ - 1)) := by
  rw [jointPgf_diag, TauCeti.Probability.pgf_poissonMeasure]

end SeriesAndPoisson

end ProbabilityTheory
