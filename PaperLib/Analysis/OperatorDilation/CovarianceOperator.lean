/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveTrace
public import Mathlib.Topology.Bases

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pettis

/-!
# Weak Measurability and Trace-Class Covariance Operators

This module develops weak measurability for Hilbert-space-valued fields and the Hilbert–Schmidt
factorization and trace theory for Bochner-integral covariance operators:

1. **Weak measurability (`OperatorDilation.IsWeaklyMeasurable`)**: Pettis strong measurability
   `IsWeaklyMeasurable.aestronglyMeasurable` and Parseval–polarization measurability of pointwise
   norms `IsWeaklyMeasurable.measurable_norm` and inner products
   `IsWeaklyMeasurable.measurable_inner` for weakly measurable fields into a separable complex
   Hilbert space `H`.
2. **Covariance operators (`OperatorDilation.covarianceOperator`)**: Bochner-integral definition
   `C_{F, G} φ = ∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ`, matrix-element formula `inner_covarianceOperator`,
   adjoint symmetry `(covarianceOperator μ F G).adjoint = covarianceOperator μ G F`, positivity
   `isPositive_covarianceOperator`, operator norm bound `opNorm_covarianceOperator_le`,
   Hilbert–Schmidt factorization through `Lp ℂ 2 μ`, nuclear norm bound
   `nuclearENorm_covarianceOperator_le`, trace-class membership `covarianceOperator_mem_traceClass`,
   and canonical trace formula `(covarianceOperator μ F G).operatorTrace = ∫ s, ⟪F s, G s⟫_ℂ ∂μ`.
3. **Non-vacuity witness (`OperatorDilation.exists_covarianceOperator_traceClass_witness`)**:
   explicit trace-class covariance operator on `ℓ²(ℕ, ℂ)` with counting measure.

## Main declarations

* `OperatorDilation.IsWeaklyMeasurable`, `OperatorDilation.isWeaklyMeasurable_def`,
  `OperatorDilation.isWeaklyMeasurable_iff`,
  `OperatorDilation.IsWeaklyMeasurable.measurable_inner_left`,
  `OperatorDilation.IsWeaklyMeasurable.add`, `OperatorDilation.IsWeaklyMeasurable.smul`,
  `OperatorDilation.IsWeaklyMeasurable.neg`, `OperatorDilation.IsWeaklyMeasurable.sub`,
  `OperatorDilation.IsWeaklyMeasurable.aestronglyMeasurable`,
  `OperatorDilation.IsWeaklyMeasurable.measurable_norm`,
  `OperatorDilation.IsWeaklyMeasurable.measurable_inner`,
  `OperatorDilation.integrable_sq_norm_of_lintegral_lt_top`.
* `OperatorDilation.covarianceOperator`, `OperatorDilation.covarianceOperator_apply`,
  `OperatorDilation.inner_covarianceOperator`, `OperatorDilation.eq_covarianceOperator_of_inner`,
  `OperatorDilation.adjoint_covarianceOperator`, `OperatorDilation.isPositive_covarianceOperator`,
  `OperatorDilation.covarianceOperator_zero_left`, `OperatorDilation.covarianceOperator_zero_right`,
  `OperatorDilation.opNorm_covarianceOperator_le`,
  `OperatorDilation.nuclearENorm_covarianceOperator_le`,
  `OperatorDilation.covarianceOperator_mem_traceClass`,
  `OperatorDilation.operatorTrace_covarianceOperator`.
* `OperatorDilation.exists_covarianceOperator_traceClass_witness`.

## References

* Palle E. T. Jorgensen, James Tian, *From Classical to Quantum: Polymorphisms in
  Non-Commutative Probability*, arXiv:2407.11846 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Function Topology TopologicalSpace
open scoped InnerProduct InnerProductSpace ENNReal NNReal ComplexOrder ComplexConjugate lp

namespace OperatorDilation

section WeakMeasurability

/-- A map `F : S → H` from a measurable space into a complex inner product space is
**weakly measurable** if `s ↦ ⟪h, F s⟫_ℂ` is measurable for every `h : H`. -/
@[expose] def IsWeaklyMeasurable {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : S → H) : Prop :=
  ∀ h : H, Measurable fun s ↦ ⟪h, F s⟫_ℂ

/-- Definitional characterization of `OperatorDilation.IsWeaklyMeasurable`. -/
theorem isWeaklyMeasurable_def {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : S → H) :
    IsWeaklyMeasurable F = ∀ h : H, Measurable fun s ↦ ⟪h, F s⟫_ℂ :=
  rfl

/-- Characterization of `OperatorDilation.IsWeaklyMeasurable`. -/
@[simp, grind =]
theorem isWeaklyMeasurable_iff {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : S → H) :
    IsWeaklyMeasurable F ↔ ∀ h : H, Measurable fun s ↦ ⟪h, F s⟫_ℂ :=
  Iff.rfl

/-- If `F : S → H` is weakly measurable, then `s ↦ ⟪F s, h⟫_ℂ` is measurable for every
`h : H`. -/
theorem IsWeaklyMeasurable.measurable_inner_left {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : S → H}
    (hF : IsWeaklyMeasurable F) (h : H) :
    Measurable fun s ↦ ⟪F s, h⟫_ℂ := by
  rw [show (fun s ↦ ⟪F s, h⟫_ℂ) = fun s ↦ star ⟪h, F s⟫_ℂ from
    funext fun s ↦ by rw [RCLike.star_def, inner_conj_symm]]
  exact continuous_star.measurable.comp (hF h)

/-- Sum of two weakly measurable maps is weakly measurable. -/
theorem IsWeaklyMeasurable.add {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F G : S → H}
    (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G) :
    IsWeaklyMeasurable (F + G) := fun h ↦ by
  rw [show (fun s ↦ ⟪h, (F + G) s⟫_ℂ) = fun s ↦ ⟪h, F s⟫_ℂ + ⟪h, G s⟫_ℂ from
    funext fun s ↦ inner_add_right h (F s) (G s)]
  exact (hF h).add (hG h)

/-- Scalar multiple of a weakly measurable map is weakly measurable. -/
theorem IsWeaklyMeasurable.smul {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : S → H}
    (hF : IsWeaklyMeasurable F) (c : ℂ) :
    IsWeaklyMeasurable (c • F) := fun h ↦ by
  rw [show (fun s ↦ ⟪h, (c • F) s⟫_ℂ) = fun s ↦ c * ⟪h, F s⟫_ℂ from
    funext fun s ↦ inner_smul_right h (F s) c]
  exact (hF h).const_mul c

/-- Negation of a weakly measurable map is weakly measurable. -/
theorem IsWeaklyMeasurable.neg {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : S → H}
    (hF : IsWeaklyMeasurable F) :
    IsWeaklyMeasurable (-F) := fun h ↦ by
  rw [show (fun s ↦ ⟪h, (-F) s⟫_ℂ) = fun s ↦ -⟪h, F s⟫_ℂ from
    funext fun s ↦ inner_neg_right h (F s)]
  exact (hF h).neg

/-- Difference of two weakly measurable maps is weakly measurable. -/
theorem IsWeaklyMeasurable.sub {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F G : S → H}
    (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G) :
    IsWeaklyMeasurable (F - G) :=
  (sub_eq_add_neg F G) ▸ hF.add hG.neg

/-- In a separable complex inner product space, every weakly measurable function is almost
everywhere strongly measurable with respect to any measure. -/
theorem IsWeaklyMeasurable.aestronglyMeasurable {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
    {F : S → H} (hF : IsWeaklyMeasurable F) (μ : Measure S) :
    AEStronglyMeasurable F μ :=
  (TauCeti.aestronglyMeasurable_iff_forall_inner (𝕜 := ℂ)).2 fun h ↦
    (hF h).aestronglyMeasurable

private lemma countable_of_hilbertBasis {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
    (b : HilbertBasis ι ℂ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (b i) (2⁻¹ : ℝ)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 i, b.orthonormal.1 j,
      b.orthonormal.2 hij, map_zero]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

/-- In a separable complex Hilbert space, the pointwise norm `s ↦ ‖F s‖` of a weakly
measurable map `F : S → H` is measurable. -/
theorem IsWeaklyMeasurable.measurable_norm {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F : S → H} (hF : IsWeaklyMeasurable F) :
    Measurable fun s ↦ ‖F s‖ := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have : Countable (exists_hilbertBasis ℂ H).choose := countable_of_hilbertBasis b
  have hterm : ∀ i, Measurable fun s ↦ ‖⟪b i, F s⟫_ℂ‖ₑ ^ 2 := fun i ↦
    (continuous_eNorm.measurable.comp (hF (b i))).pow_const 2
  have henorm_sq : Measurable fun s ↦ ‖F s‖ₑ ^ 2 := by
    have heq : (fun s ↦ ‖F s‖ₑ ^ 2) = fun s ↦ ∑' i, ‖⟪b i, F s⟫_ℂ‖ₑ ^ 2 :=
      funext fun s ↦ (b.tsum_eNorm_inner_sq (F s)).symm
    rw [heq]
    exact Measurable.tsum hterm
  have hnorm_eq : (fun s ↦ ‖F s‖) = fun s ↦ Real.sqrt (‖F s‖ₑ ^ 2).toReal := by
    ext s
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_eq]
  exact Real.continuous_sqrt.measurable.comp henorm_sq.ennreal_toReal

/-- In a separable complex Hilbert space, the pointwise inner product `s ↦ ⟪F s, G s⟫_ℂ` of two
weakly measurable maps `F, G : S → H` is measurable. -/
theorem IsWeaklyMeasurable.measurable_inner {S H : Type*} [MeasurableSpace S]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G) :
    Measurable fun s ↦ ⟪F s, G s⟫_ℂ := by
  have h1 : Measurable fun s ↦ (RCLike.ofReal ‖F s + G s‖ : ℂ) ^ 2 :=
    (RCLike.continuous_ofReal.measurable.comp (hF.add hG).measurable_norm).pow_const 2
  have h2 : Measurable fun s ↦ (RCLike.ofReal ‖F s - G s‖ : ℂ) ^ 2 :=
    (RCLike.continuous_ofReal.measurable.comp (hF.sub hG).measurable_norm).pow_const 2
  have h3 : Measurable fun s ↦ (RCLike.ofReal ‖F s - Complex.I • G s‖ : ℂ) ^ 2 :=
    (RCLike.continuous_ofReal.measurable.comp
      (hF.sub (hG.smul Complex.I)).measurable_norm).pow_const 2
  have h4 : Measurable fun s ↦ (RCLike.ofReal ‖F s + Complex.I • G s‖ : ℂ) ^ 2 :=
    (RCLike.continuous_ofReal.measurable.comp
      (hF.add (hG.smul Complex.I)).measurable_norm).pow_const 2
  have heq : (fun s ↦ ⟪F s, G s⟫_ℂ) = fun s ↦
      (((RCLike.ofReal ‖F s + G s‖ : ℂ) ^ 2 - (RCLike.ofReal ‖F s - G s‖ : ℂ) ^ 2 +
        (((RCLike.ofReal ‖F s - Complex.I • G s‖ : ℂ) ^ 2 -
          (RCLike.ofReal ‖F s + Complex.I • G s‖ : ℂ) ^ 2) * Complex.I)) / 4) := by
    ext s
    simpa only [RCLike.I_to_complex] using
      inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (F s) (G s)
  rw [heq]
  exact (((h1.sub h2).add ((h3.sub h4).mul_const Complex.I)).div_const 4)

/-- For a weakly measurable map `F : S → H` into a separable complex Hilbert space, finiteness of
the Lebesgue integral `∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ` implies Bochner integrability of `s ↦ ‖F s‖ ^ 2`. -/
theorem integrable_sq_norm_of_lintegral_lt_top {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F : S → H} (hF : IsWeaklyMeasurable F)
    (hF_lt : (∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ) < ⊤) :
    Integrable (fun s ↦ ‖F s‖ ^ 2) μ := by
  refine ⟨(hF.measurable_norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun s ↦ ‖‖F s‖ ^ 2‖ₑ) = fun s ↦ ‖F s‖ₑ ^ 2 := by
    ext s
    rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rwa [heq]

end WeakMeasurability

section CovarianceOperator

private def IsCovarianceIntegrable {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F G : S → H) : Prop :=
  (∀ φ : H, Integrable (fun s ↦ ⟪F s, φ⟫_ℂ • G s) μ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : H, ‖∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ‖ ≤ C * ‖φ‖

private noncomputable def covarianceOperatorAux {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {F G : S → H} (h : IsCovarianceIntegrable μ F G) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ
      map_add' := fun φ₁ φ₂ ↦ by
        simp_rw [inner_add_right, add_smul]
        exact integral_add (h.1 φ₁) (h.1 φ₂)
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply]
        rw [← integral_smul c (fun s ↦ ⟪F s, φ⟫_ℂ • G s)]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only
        rw [inner_smul_right, smul_smul] }
    h.2.choose h.2.choose_spec.2

/-- The **covariance operator** `C_{F, G} : H →L[ℂ] H` of two fields `F, G : S → H` with respect
to a measure `μ`, sending `φ` to the Bochner integral `∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ` whenever the
integrand is Bochner integrable and bounded in `φ`, and defaulting to `0` otherwise. -/
noncomputable def covarianceOperator {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F G : S → H) : H →L[ℂ] H :=
  @dite _ (IsCovarianceIntegrable μ F G) (Classical.propDecidable _)
    (fun h ↦ covarianceOperatorAux μ h)
    (fun _ ↦ 0)

private lemma integrable_inner_smul_of_isWeaklyMeasurable {S H : Type*} [MeasurableSpace S]
    {μ : Measure S} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ) :
    IsCovarianceIntegrable μ F G := by
  let g : S → ℝ := fun s ↦ (1 / 2 : ℝ) * (‖F s‖ ^ 2 + ‖G s‖ ^ 2)
  have hg_int : Integrable g μ := (hF2.add hG2).const_mul (1 / 2)
  have hbound : ∀ (φ : H) (s : S), ‖⟪F s, φ⟫_ℂ • G s‖ ≤ ‖φ‖ * g s := fun φ s ↦ by
    rw [norm_smul]
    have hcs : ‖⟪F s, φ⟫_ℂ‖ * ‖G s‖ ≤ (‖F s‖ * ‖φ‖) * ‖G s‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm (F s) φ) (norm_nonneg (G s))
    have hamgm : ‖F s‖ * ‖G s‖ ≤ g s := by
      dsimp only [g]
      nlinarith [sq_nonneg (‖F s‖ - ‖G s‖)]
    calc ‖⟪F s, φ⟫_ℂ‖ * ‖G s‖ ≤ ‖φ‖ * (‖F s‖ * ‖G s‖) := by linarith
      _ ≤ ‖φ‖ * g s := mul_le_mul_of_nonneg_left hamgm (norm_nonneg φ)
  have hint : ∀ φ : H, Integrable (fun s ↦ ⟪F s, φ⟫_ℂ • G s) μ := fun φ ↦ by
    have hmeas : AEStronglyMeasurable (fun s ↦ ⟪F s, φ⟫_ℂ • G s) μ :=
      (hF.measurable_inner_left φ).aestronglyMeasurable.smul (hG.aestronglyMeasurable μ)
    exact (hg_int.const_mul ‖φ‖).mono' hmeas (ae_of_all _ (hbound φ))
  refine ⟨hint, ∫ s, g s ∂μ, integral_nonneg fun s ↦ by dsimp [g]; positivity, fun φ ↦ ?_⟩
  calc ‖∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ‖
      ≤ ∫ s, ‖⟪F s, φ⟫_ℂ • G s‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖φ‖ * g s ∂μ :=
        integral_mono (hint φ).norm (hg_int.const_mul ‖φ‖) (hbound φ)
    _ = (∫ s, g s ∂μ) * ‖φ‖ := by rw [integral_const_mul, mul_comm]

/-- Pointwise Bochner-integral evaluation of `covarianceOperator μ F G`. -/
theorem covarianceOperator_apply {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ)
    (φ : H) :
    covarianceOperator μ F G φ = ∫ s, ⟪F s, φ⟫_ℂ • G s ∂μ := by
  have h := integrable_inner_smul_of_isWeaklyMeasurable hF hG hF2 hG2
  rw [covarianceOperator, dite_eq_left h]
  rfl

/-- Matrix-element integral formula for `covarianceOperator μ F G`. -/
theorem inner_covarianceOperator {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ)
    (ψ φ : H) :
    ⟪ψ, covarianceOperator μ F G φ⟫_ℂ = ∫ s, ⟪ψ, G s⟫_ℂ * ⟪F s, φ⟫_ℂ ∂μ := by
  have hint := (integrable_inner_smul_of_isWeaklyMeasurable hF hG hF2 hG2).1 φ
  rw [covarianceOperator_apply hF hG hF2 hG2 φ, ← integral_inner hint ψ]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [inner_smul_right, mul_comm]

/-- Uniqueness of the covariance operator from its sesquilinear integral form. -/
theorem eq_covarianceOperator_of_inner {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ)
    {C : H →L[ℂ] H}
    (hC : ∀ ψ φ : H, ⟪ψ, C φ⟫_ℂ = ∫ s, ⟪ψ, G s⟫_ℂ * ⟪F s, φ⟫_ℂ ∂μ) :
    C = covarianceOperator μ F G := by
  ext φ
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [hC ψ φ, inner_covarianceOperator hF hG hF2 hG2 ψ φ]

/-- Adjoint relation `(covarianceOperator μ F G)† = covarianceOperator μ G F`. -/
theorem adjoint_covarianceOperator {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ) :
    (covarianceOperator μ F G).adjoint = covarianceOperator μ G F := by
  ext φ
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (covarianceOperator μ F G ψ) φ,
    inner_covarianceOperator hF hG hF2 hG2 φ ψ, inner_covarianceOperator hG hF hG2 hF2 ψ φ,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]

/-- Positivity of the diagonal covariance operator `covarianceOperator μ F F`. -/
theorem isPositive_covarianceOperator {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F : S → H} (hF : IsWeaklyMeasurable F) (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) :
    (covarianceOperator μ F F).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro φ
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_covarianceOperator hF hF hF2 hF2,
    inner_covarianceOperator hF hF hF2 hF2 φ φ]
  have heq : (fun s ↦ ⟪φ, F s⟫_ℂ * ⟪F s, φ⟫_ℂ) =
      fun s ↦ (RCLike.ofReal (‖⟪φ, F s⟫_ℂ‖ ^ 2) : ℂ) := by
    ext s
    rw [← inner_conj_symm (F s) φ, RCLike.mul_conj, RCLike.ofReal_pow]
  rw [heq, integral_ofReal (𝕜 := ℂ), RCLike.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ ↦ sq_nonneg _⟩

/-- Left zero simplification for `covarianceOperator`. -/
@[simp]
theorem covarianceOperator_zero_left {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (G : S → H) :
    covarianceOperator μ (0 : S → H) G = 0 := by
  have h : IsCovarianceIntegrable μ (0 : S → H) G := by
    refine ⟨fun φ ↦ ?_, 0, le_rfl, fun φ ↦ ?_⟩
    · simp only [Pi.zero_apply, inner_zero_left, zero_smul]
      exact integrable_zero S H μ
    · simp only [Pi.zero_apply, inner_zero_left, zero_smul, integral_zero, norm_zero, zero_mul,
        le_rfl]
  rw [covarianceOperator, dite_eq_left h]
  ext φ
  simp [covarianceOperatorAux]

/-- Right zero simplification for `covarianceOperator`. -/
@[simp]
theorem covarianceOperator_zero_right {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (F : S → H) :
    covarianceOperator μ F (0 : S → H) = 0 := by
  have h : IsCovarianceIntegrable μ F (0 : S → H) := by
    refine ⟨fun φ ↦ ?_, 0, le_rfl, fun φ ↦ ?_⟩
    · simp only [Pi.zero_apply, smul_zero]
      exact integrable_zero S H μ
    · simp only [Pi.zero_apply, smul_zero, integral_zero, norm_zero, zero_mul, le_rfl]
  rw [covarianceOperator, dite_eq_left h]
  ext φ
  simp [covarianceOperatorAux]

private lemma memLp_inner_apply {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : S → H}
    (hF : IsWeaklyMeasurable F) (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (φ : H) :
    MemLp (fun s ↦ ⟪F s, φ⟫_ℂ) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun s ↦ ⟪F s, φ⟫_ℂ) μ :=
    (hF.measurable_inner_left φ).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (hF2.const_mul (‖φ‖ ^ 2)).mono' (hmeas.norm.pow 2) (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : ‖⟪F s, φ⟫_ℂ‖ ≤ ‖F s‖ * ‖φ‖ := norm_inner_le_norm (F s) φ
  calc ‖⟪F s, φ⟫_ℂ‖ ^ 2 ≤ (‖F s‖ * ‖φ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖φ‖ ^ 2 * ‖F s‖ ^ 2 := by ring

private lemma norm_sq_toLp_inner_apply {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : S → H}
    (hF : IsWeaklyMeasurable F) (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (φ : H) :
    ‖(memLp_inner_apply μ hF hF2 φ).toLp (fun s ↦ ⟪F s, φ⟫_ℂ)‖ ^ 2 =
      ∫ s, ‖⟪F s, φ⟫_ℂ‖ ^ 2 ∂μ := by
  let u := (memLp_inner_apply μ hF hF2 φ).toLp (fun s ↦ ⟪F s, φ⟫_ℂ)
  have hin1 : ⟪u, u⟫_ℂ = ∫ s, (RCLike.ofReal (‖⟪F s, φ⟫_ℂ‖ ^ 2) : ℂ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_inner_apply μ hF hF2 φ)] with s hs
    rw [hs, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  have hin2 : ⟪u, u⟫_ℂ = (RCLike.ofReal (∫ s, ‖⟪F s, φ⟫_ℂ‖ ^ 2 ∂μ) : ℂ) :=
    hin1.trans (integral_ofReal (𝕜 := ℂ))
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at hin2
  exact RCLike.ofReal_injective hin2

private noncomputable def covarianceAnalysisCLM {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {F : S → H}
    (hF : IsWeaklyMeasurable F) (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) :
    H →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (memLp_inner_apply μ hF hF2 φ).toLp (fun s ↦ ⟪F s, φ⟫_ℂ)
      map_add' := fun φ₁ φ₂ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_inner_apply μ hF hF2 (φ₁ + φ₂)),
          Lp.coeFn_add ((memLp_inner_apply μ hF hF2 φ₁).toLp _)
            ((memLp_inner_apply μ hF hF2 φ₂).toLp _),
          MemLp.coeFn_toLp (memLp_inner_apply μ hF hF2 φ₁),
          MemLp.coeFn_toLp (memLp_inner_apply μ hF hF2 φ₂)] with s h hadd h1 h2
        rw [h, hadd, Pi.add_apply, h1, h2, inner_add_right]
      map_smul' := fun c φ ↦ by
        rw [Lp.ext_iff]
        filter_upwards [MemLp.coeFn_toLp (memLp_inner_apply μ hF hF2 (c • φ)),
          Lp.coeFn_smul c ((memLp_inner_apply μ hF hF2 φ).toLp _),
          MemLp.coeFn_toLp (memLp_inner_apply μ hF hF2 φ)] with s h hsmul h1
        simp only [RingHom.id_apply]
        rw [h, hsmul, Pi.smul_apply, h1, inner_smul_right, smul_eq_mul] }
    (Real.sqrt (∫ s, ‖F s‖ ^ 2 ∂μ))
    fun φ ↦ by
      have hint_nonneg : 0 ≤ ∫ s, ‖F s‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq : ‖(memLp_inner_apply μ hF hF2 φ).toLp (fun s ↦ ⟪F s, φ⟫_ℂ)‖ ^ 2 ≤
          (Real.sqrt (∫ s, ‖F s‖ ^ 2 ∂μ) * ‖φ‖) ^ 2 := by
        rw [norm_sq_toLp_inner_apply μ hF hF2 φ, mul_pow, Real.sq_sqrt hint_nonneg,
          ← integral_mul_const]
        refine integral_mono
          ((memLp_inner_apply μ hF hF2 φ).integrable_norm_pow (by norm_num))
          (hF2.mul_const (‖φ‖ ^ 2)) fun s ↦ ?_
        have hle : ‖⟪F s, φ⟫_ℂ‖ ≤ ‖F s‖ * ‖φ‖ := norm_inner_le_norm (F s) φ
        exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg φ))).mp hsq

private lemma covarianceOperator_eq_adjoint_comp {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ) :
    covarianceOperator μ F G =
      (covarianceAnalysisCLM μ hG hG2).adjoint ∘L covarianceAnalysisCLM μ hF hF2 := by
  ext φ
  refine ext_inner_left ℂ fun ψ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_covarianceOperator hF hG hF2 hG2 ψ φ, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_inner_apply μ hG hG2 ψ),
    MemLp.coeFn_toLp (memLp_inner_apply μ hF hF2 φ)] with s hGs hFs
  dsimp only [covarianceAnalysisCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [hGs, hFs, RCLike.inner_apply, inner_conj_symm, mul_comm]

private lemma isHilbertSchmidt_and_norm_covarianceAnalysisCLM
    {S H : Type*} [MeasurableSpace S] (μ : Measure S)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F : S → H} (hF : IsWeaklyMeasurable F) (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) :
    (covarianceAnalysisCLM μ hF hF2).IsHilbertSchmidt ∧
      (covarianceAnalysisCLM μ hF hF2).hilbertSchmidtNorm =
        Real.sqrt (∫ s, ‖F s‖ ^ 2 ∂μ) := by
  let T := covarianceAnalysisCLM μ hF hF2
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have : Countable (exists_hilbertBasis ℂ H).choose := countable_of_hilbertBasis b
  have hterm : ∀ i, ‖T (b i)‖ₑ ^ 2 = ∫⁻ s, ‖⟪b i, F s⟫_ℂ‖ₑ ^ 2 ∂μ := fun i ↦ by
    have hi_int : Integrable (fun s ↦ ‖⟪b i, F s⟫_ℂ‖ ^ 2) μ := by
      simpa only [norm_inner_symm (b i)] using
        (memLp_inner_apply μ hF hF2 (b i)).integrable_norm_pow (by norm_num)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    dsimp only [T, covarianceAnalysisCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [norm_sq_toLp_inner_apply μ hF hF2 (b i)]
    simp_rw [norm_inner_symm (F _) (b i)]
    rw [ofReal_integral_eq_lintegral_ofReal hi_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun s ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hmeas : ∀ i, AEMeasurable (fun s ↦ ‖⟪b i, F s⟫_ℂ‖ₑ ^ 2) μ := fun i ↦
    ((continuous_eNorm.measurable.comp (hF (b i))).pow_const 2).aemeasurable
  have henergy : T.hilbertSchmidtEnergy b = ENNReal.ofReal (∫ s, ‖F s‖ ^ 2 ∂μ) := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
    simp_rw [hterm]
    rw [← lintegral_tsum hmeas]
    simp_rw [b.tsum_eNorm_inner_sq]
    rw [ofReal_integral_eq_lintegral_ofReal hF2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun s ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hHS : T.IsHilbertSchmidt :=
    (T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).2
      (by rw [henergy]; exact ENNReal.ofReal_ne_top)
  have hnorm : T.hilbertSchmidtNorm = Real.sqrt (∫ s, ‖F s‖ ^ 2 ∂μ) := by
    rw [T.hilbertSchmidtNorm_eq_sqrt b, henergy,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact ⟨hHS, hnorm⟩

/-- **Operator norm bound for the covariance operator.** For weakly measurable square-integrable
fields `F, G : S → H` into a separable complex Hilbert space `H`,
`‖covarianceOperator μ F G‖ ≤ √(∫ s, ‖F s‖ ^ 2 ∂μ) * √(∫ s, ‖G s‖ ^ 2 ∂μ)`. -/
theorem opNorm_covarianceOperator_le {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ) :
    ‖covarianceOperator μ F G‖ ≤
      Real.sqrt (∫ s, ‖F s‖ ^ 2 ∂μ) * Real.sqrt (∫ s, ‖G s‖ ^ 2 ∂μ) := by
  rw [covarianceOperator_eq_adjoint_comp hF hG hF2 hG2]
  have h1 : ‖covarianceAnalysisCLM μ hF hF2‖ ≤ Real.sqrt (∫ s, ‖F s‖ ^ 2 ∂μ) :=
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have h2 : ‖covarianceAnalysisCLM μ hG hG2‖ ≤ Real.sqrt (∫ s, ‖G s‖ ^ 2 ∂μ) :=
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  calc ‖(covarianceAnalysisCLM μ hG hG2).adjoint ∘L covarianceAnalysisCLM μ hF hF2‖
      ≤ ‖(covarianceAnalysisCLM μ hG hG2).adjoint‖ * ‖covarianceAnalysisCLM μ hF hF2‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖covarianceAnalysisCLM μ hG hG2‖ * ‖covarianceAnalysisCLM μ hF hF2‖ := by
        rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
    _ ≤ Real.sqrt (∫ s, ‖G s‖ ^ 2 ∂μ) * Real.sqrt (∫ s, ‖F s‖ ^ 2 ∂μ) :=
        mul_le_mul h2 h1 (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (∫ s, ‖F s‖ ^ 2 ∂μ) * Real.sqrt (∫ s, ‖G s‖ ^ 2 ∂μ) :=
        mul_comm _ _

/-- **Nuclear norm bound for the covariance operator.** For weakly measurable square-integrable
fields `F, G : S → H` into a separable complex Hilbert space `H`,
`‖covarianceOperator μ F G‖₁ ≤ (∫ s, ‖F s‖ ^ 2 ∂μ) ^ (1 / 2) * (∫ s, ‖G s‖ ^ 2 ∂μ) ^ (1 / 2)`. -/
theorem nuclearENorm_covarianceOperator_le {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ) :
    (covarianceOperator μ F G).nuclearENorm ≤
      ENNReal.ofReal (Real.sqrt (∫ s, ‖F s‖ ^ 2 ∂μ) * Real.sqrt (∫ s, ‖G s‖ ^ 2 ∂μ)) := by
  obtain ⟨hTF_hs, hTF_norm⟩ := isHilbertSchmidt_and_norm_covarianceAnalysisCLM μ hF hF2
  obtain ⟨hTG_hs, hTG_norm⟩ := isHilbertSchmidt_and_norm_covarianceAnalysisCLM μ hG hG2
  rw [covarianceOperator_eq_adjoint_comp hF hG hF2 hG2]
  have hle := hTG_hs.adjoint.nuclearENorm_comp_le_ofReal hTF_hs
  rwa [ContinuousLinearMap.hilbertSchmidtNorm_adjoint, hTG_norm, hTF_norm, mul_comm] at hle

/-- **Trace-class membership of the covariance operator.** For weakly measurable square-integrable
fields `F, G : S → H` into a separable complex Hilbert space `H`, `covarianceOperator μ F G`
belongs to the trace-class operator ideal. -/
theorem covarianceOperator_mem_traceClass {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ) :
    covarianceOperator μ F G ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  obtain ⟨hTF_hs, _⟩ := isHilbertSchmidt_and_norm_covarianceAnalysisCLM μ hF hF2
  obtain ⟨hTG_hs, _⟩ := isHilbertSchmidt_and_norm_covarianceAnalysisCLM μ hG hG2
  rw [covarianceOperator_eq_adjoint_comp hF hG hF2 hG2]
  exact hTG_hs.adjoint.comp_mem_traceClass hTF_hs

/-- **Canonical trace formula for the covariance operator.** For weakly measurable
square-integrable fields `F, G : S → H` into a separable complex Hilbert space `H`,
`(covarianceOperator μ F G).operatorTrace = ∫ s, ⟪F s, G s⟫_ℂ ∂μ`. -/
theorem operatorTrace_covarianceOperator {S H : Type*} [MeasurableSpace S] {μ : Measure S}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    {F G : S → H} (hF : IsWeaklyMeasurable F) (hG : IsWeaklyMeasurable G)
    (hF2 : Integrable (fun s ↦ ‖F s‖ ^ 2) μ) (hG2 : Integrable (fun s ↦ ‖G s‖ ^ 2) μ) :
    (covarianceOperator μ F G).operatorTrace = ∫ s, ⟪F s, G s⟫_ℂ ∂μ := by
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  have : Countable (exists_hilbertBasis ℂ H).choose := countable_of_hilbertBasis b
  have hmem := covarianceOperator_mem_traceClass hF hG hF2 hG2
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b]
  let f : (exists_hilbertBasis ℂ H).choose → S → ℂ := fun i s ↦ ⟪F s, b i⟫_ℂ * ⟪b i, G s⟫_ℂ
  have hdiag : ∀ i, ⟪b i, covarianceOperator μ F G (b i)⟫_ℂ = ∫ s, f i s ∂μ := fun i ↦ by
    rw [inner_covarianceOperator hF hG hF2 hG2 (b i) (b i)]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [f]
    exact mul_comm _ _
  simp_rw [hdiag]
  have hf_meas : ∀ i, AEStronglyMeasurable (f i) μ := fun i ↦
    ((hF.measurable_inner_left (b i)).mul (hG (b i))).aestronglyMeasurable
  have hnorm_meas : ∀ i, AEMeasurable (fun s ↦ ‖f i s‖ₑ) μ := fun i ↦
    (hf_meas i).eNorm
  have hpt_le : ∀ s : S,
      (∑' i, ‖f i s‖ₑ) ≤ ‖F s‖ₑ ^ 2 + ‖G s‖ₑ ^ 2 := fun s ↦ by
    have hterm : ∀ i, ‖f i s‖ₑ ≤ ‖⟪b i, F s⟫_ℂ‖ₑ ^ 2 + ‖⟪b i, G s⟫_ℂ‖ₑ ^ 2 := fun i ↦ by
      dsimp only [f]
      rw [eNorm_mul, ← ofReal_norm, norm_inner_symm (F s) (b i), ofReal_norm]
      rcases le_total ‖⟪b i, F s⟫_ℂ‖ₑ ‖⟪b i, G s⟫_ℂ‖ₑ with hle | hle
      · calc ‖⟪b i, F s⟫_ℂ‖ₑ * ‖⟪b i, G s⟫_ℂ‖ₑ
            ≤ ‖⟪b i, G s⟫_ℂ‖ₑ * ‖⟪b i, G s⟫_ℂ‖ₑ := by gcongr
          _ = ‖⟪b i, G s⟫_ℂ‖ₑ ^ 2 := (sq _).symm
          _ ≤ ‖⟪b i, F s⟫_ℂ‖ₑ ^ 2 + ‖⟪b i, G s⟫_ℂ‖ₑ ^ 2 := le_add_self
      · calc ‖⟪b i, F s⟫_ℂ‖ₑ * ‖⟪b i, G s⟫_ℂ‖ₑ
            ≤ ‖⟪b i, F s⟫_ℂ‖ₑ * ‖⟪b i, F s⟫_ℂ‖ₑ := by gcongr
          _ = ‖⟪b i, F s⟫_ℂ‖ₑ ^ 2 := (sq _).symm
          _ ≤ ‖⟪b i, F s⟫_ℂ‖ₑ ^ 2 + ‖⟪b i, G s⟫_ℂ‖ₑ ^ 2 := le_self_add
    calc ∑' i, ‖f i s‖ₑ
        ≤ ∑' i, (‖⟪b i, F s⟫_ℂ‖ₑ ^ 2 + ‖⟪b i, G s⟫_ℂ‖ₑ ^ 2) :=
          tsum_le_tsum hterm
      _ = (∑' i, ‖⟪b i, F s⟫_ℂ‖ₑ ^ 2) + (∑' i, ‖⟪b i, G s⟫_ℂ‖ₑ ^ 2) :=
          Summable.tsum_add CompleteLattice.summable CompleteLattice.summable
      _ = ‖F s‖ₑ ^ 2 + ‖G s‖ₑ ^ 2 := by
          rw [b.tsum_eNorm_inner_sq (F s), b.tsum_eNorm_inner_sq (G s)]
  have hF_lin : (∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ) < ⊤ := by
    have heq : (fun s ↦ ‖F s‖ₑ ^ 2) = fun s ↦ ENNReal.ofReal (‖F s‖ ^ 2) :=
      funext fun s ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hF2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hG_lin : (∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ) < ⊤ := by
    have heq : (fun s ↦ ‖G s‖ₑ ^ 2) = fun s ↦ ENNReal.ofReal (‖G s‖ ^ 2) :=
      funext fun s ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hG2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hsum_ne_top : (∑' i, ∫⁻ s, ‖f i s‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum hnorm_meas]
    have h1 : (∫⁻ s, ∑' i, ‖f i s‖ₑ ∂μ) ≤ ∫⁻ s, (‖F s‖ₑ ^ 2 + ‖G s‖ₑ ^ 2) ∂μ :=
      lintegral_mono hpt_le
    have h2 : (∫⁻ s, (‖F s‖ₑ ^ 2 + ‖G s‖ₑ ^ 2) ∂μ) =
        (∫⁻ s, ‖F s‖ₑ ^ 2 ∂μ) + (∫⁻ s, ‖G s‖ₑ ^ 2 ∂μ) :=
      lintegral_add_left' ((hF.aestronglyMeasurable μ).eNorm.pow_const 2) _
    exact (h1.trans_eq h2).trans_lt (ENNReal.add_lt_top.2 ⟨hF_lin, hG_lin⟩) |>.ne
  rw [← integral_tsum hf_meas hsum_ne_top]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  exact b.tsum_inner_mul_inner (F s) (G s)

end CovarianceOperator

section NonVacuityWitness

/-- **Non-vacuity witness for trace-class covariance operators:** on the infinite-dimensional
separable Hilbert space `ℓ²(ℕ, ℂ)` over `Measure.count`, the geometric sequence field
`F n = 2⁻ⁿ • eₙ` is weakly measurable and square-integrable, and its covariance operator is
nonzero, belongs to the trace-class ideal, and has canonical trace `4 / 3`. -/
theorem exists_covarianceOperator_traceClass_witness :
    ∃ F : ℕ → ℓ^2(ℕ, ℂ),
      IsWeaklyMeasurable F ∧
      Integrable (fun n : ℕ ↦ ‖F n‖ ^ 2) Measure.count ∧
      covarianceOperator Measure.count F F ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
          ℓ^2(ℕ, ℂ) ℓ^2(ℕ, ℂ)).finiteSubmodule ∧
      (covarianceOperator Measure.count F F).operatorTrace = (4 / 3 : ℂ) ∧
      covarianceOperator Measure.count F F ≠ 0 := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : SeparableSpace ℓ^2(ℕ, ℂ) := lp.separableSpace ENNReal.ofNat_ne_top
  let F : ℕ → ℓ^2(ℕ, ℂ) := fun n ↦ ((2⁻¹ : ℝ) ^ n : ℂ) • lp.single (2 : ℝ≥0∞) n (1 : ℂ)
  have hF_meas : IsWeaklyMeasurable F := fun _ ↦ measurable_of_countable _
  have hF_norm_sq : (fun n : ℕ ↦ ‖F n‖ ^ 2) = fun n : ℕ ↦ (4⁻¹ : ℝ) ^ n := by
    ext n
    dsimp only [F]
    rw [norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one,
      ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2⁻¹ : ℝ) ^ n),
      ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  have hF_sum : Summable fun n : ℕ ↦ ‖F n‖ ^ 2 := by
    rw [hF_norm_sq]
    exact summable_geometric_of_lt_one (by positivity) (by norm_num)
  have hF2 : Integrable (fun n : ℕ ↦ ‖F n‖ ^ 2) Measure.count := by
    change Integrable (fun n ↦ ‖F n‖ ^ 2) (Measure.sum Measure.dirac)
    exact integrable_sum_measure (fun _ ↦ integrable_dirac (by simp)) (by simpa using hF_sum)
  have hmem := covarianceOperator_mem_traceClass hF_meas hF_meas hF2 hF2
  have htr : (covarianceOperator Measure.count F F).operatorTrace = (4 / 3 : ℂ) := by
    rw [operatorTrace_covarianceOperator hF_meas hF_meas hF2 hF2]
    have hinner : (fun n : ℕ ↦ ⟪F n, F n⟫_ℂ) =
        fun n : ℕ ↦ (RCLike.ofReal (‖F n‖ ^ 2) : ℂ) := by
      ext n
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
    rw [hinner, integral_ofReal (𝕜 := ℂ)]
    have hint_r : ∫ n : ℕ, ‖F n‖ ^ 2 ∂Measure.count = (4 / 3 : ℝ) := by
      change ∫ n : ℕ, ‖F n‖ ^ 2 ∂Measure.sum Measure.dirac = (4 / 3 : ℝ)
      rw [integral_sum_measure hF2]
      simp_rw [integral_dirac]
      rw [hF_norm_sq, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      norm_num
    rw [hint_r]
    norm_num
  have hne : covarianceOperator Measure.count F F ≠ 0 := fun h0 ↦ by
    have htr0 : (covarianceOperator Measure.count F F).operatorTrace = 0 := by
      rw [h0, ContinuousLinearMap.operatorTrace_zero]
    rw [htr] at htr0
    norm_num at htr0
  exact ⟨F, hF_meas, hF2, hmem, htr, hne⟩

end NonVacuityWitness

end OperatorDilation
