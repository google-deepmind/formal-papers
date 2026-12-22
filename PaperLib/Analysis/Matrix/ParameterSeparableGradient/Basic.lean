module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Parameter-Separable Matrix Models: Definitions, Admissibility, Openness, and Integrability

Core Layer 3 infrastructure for parameter-separable matrix models `A(p) = ∑ i, α i p • A i`,
`B(p) = ∑ j, β j p • B j`, `C(p) = ∑ k, γ k p • C k`, primal/dual states `x(p) = A(p)⁻¹ * B(p)`,
`x_d(p) = (A(p)ᴴ)⁻¹ * C(p)ᴴ`, output `ŷ(p) = C(p) * x(p)`, and squared `L²(μ)` Frobenius error
`J(A, B, C) = ∫ p, ‖y p - ŷ(p)‖ ^ 2 ∂μ` (using `TauCeti.Analysis.Matrix.Frobenius`).

This module covers definitions, admissibility, Neumann-series openness of the admissible set,
candidate complex gradients, and `L¹`/`L²` integrability bounds. Differentiability (Fréchet
derivatives, real Frobenius gradients), conjugation symmetry, first-order optimality at local
minimizers, and concrete witnesses live in the companion module
`PaperLib.Analysis.Matrix.ParameterSeparableGradient.Differentiability`.

## Main declarations

* `Matrix.paramSepAssemble`, `Matrix.ofRealMatrixTuple`, `Matrix.paramSepState`,
  `Matrix.paramSepDualState`, `Matrix.paramSepOutput`: assembly, real-to-complex lift, states,
  and output.
* `Matrix.paramSepSqError`, `Matrix.paramSepRealSqError`: squared `L²(μ)` Frobenius error.
* `Matrix.IsParamSepAdmissible`, `Matrix.IsParamSepAdmissible.of_ratio_integrable`: admissibility
  and ratio-bound constructor.
* `Matrix.isUnit_add_of_norm_inv_mul_lt_one`, `Matrix.norm_inv_add_le_of_norm_inv_mul_lt_one`,
  `Matrix.norm_inv_add_le_two_mul_of_le_half`, `Matrix.paramSepAssemble_perturbation_bound`:
  Neumann-series perturbation bounds.
* `Matrix.isOpen_paramSepAdmissibleSet`, `Matrix.isOpen_paramSepAdmissibleSet_prod`,
  `Matrix.isOpen_paramSepRealAdmissibleSet`, `Matrix.isOpen_paramSepRealAdmissibleSet_prod`:
  openness of admissible sets.
* `Matrix.paramSepGradC`, `Matrix.paramSepGradB`, `Matrix.paramSepGradA`: candidate complex
  gradients and integrability (`integrable_paramSepGradC/B/A`,
  `integrable_paramSepSqError_integrand`).
* `Matrix.paramSepWeightedSqSum`, `Matrix.integrable_paramSepWeightedSqSum`,
  `Matrix.norm_paramSepOutput_sq_le`, `Matrix.norm_gamma_mul_paramSepState_sq_le`,
  `Matrix.norm_beta_mul_paramSepDualState_sq_le`, `Matrix.norm_alpha_dualState_state_sq_le`:
  quadratic majorant API exported for dominated convergence in the companion module.
-/

@[expose] public section
noncomputable section
open MeasureTheory Topology Filter
open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius
namespace Matrix

/-- Frobenius `ContinuousENorm` aligned with `Matrix`'s default product topology. -/
@[instance_reducible]
def frobeniusContinuousENorm {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
      frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)

namespace Norms.Frobenius
attribute [scoped instance] Matrix.frobeniusContinuousENorm
end Norms.Frobenius
open scoped Matrix.Norms.Frobenius

/-! ### Section 1: Parameter-Separable Assembly, States, and Outputs -/
section Assembly
variable {ι P m n r nIn nOut ιA ιB ιC : Type*}

section Assemble
variable [Fintype ι] (w : ι → P → ℂ)
/-- Parameter-separable matrix assembly `∑ i, w i p • M i`. -/
def paramSepAssemble (M : ι → Matrix m n ℂ) (p : P) : Matrix m n ℂ := ∑ i, w i p • M i

theorem paramSepAssemble_def (M : ι → Matrix m n ℂ) (p : P) :
    paramSepAssemble w M p = ∑ i, w i p • M i := rfl

@[simp, grind =] theorem paramSepAssemble_apply (M : ι → Matrix m n ℂ) (p : P) (a : m) (b : n) :
    paramSepAssemble w M p a b = ∑ i, w i p * M i a b := by
  simp [paramSepAssemble, Matrix.sum_apply, smul_eq_mul]

@[simp] theorem paramSepAssemble_zero (p : P) :
    paramSepAssemble w (0 : ι → Matrix m n ℂ) p = 0 := by
  rw [paramSepAssemble_def]; exact Finset.sum_eq_zero fun _ _ ↦ by simp

@[simp] theorem paramSepAssemble_add (M N : ι → Matrix m n ℂ) (p : P) :
    paramSepAssemble w (M + N) p = paramSepAssemble w M p + paramSepAssemble w N p := by
  simp only [paramSepAssemble_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[simp] theorem paramSepAssemble_sub (M N : ι → Matrix m n ℂ) (p : P) :
    paramSepAssemble w (M - N) p = paramSepAssemble w M p - paramSepAssemble w N p := by
  simp only [paramSepAssemble_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

@[simp] theorem paramSepAssemble_smul (c : ℂ) (M : ι → Matrix m n ℂ) (p : P) :
    paramSepAssemble w (c • M) p = c • paramSepAssemble w M p := by
  ext a b; simp [paramSepAssemble_apply, Finset.mul_sum, mul_left_comm]

theorem norm_paramSepAssemble_le [Fintype m] [Fintype n] (M : ι → Matrix m n ℂ) (p : P) :
    ‖paramSepAssemble w M p‖ ≤ ∑ i, ‖w i p‖ * ‖M i‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_smul (w i p) (M i)).le)

theorem map_star_paramSepAssemble (M : ι → Matrix m n ℂ) (p : P) :
    (paramSepAssemble w M p).map star =
      paramSepAssemble (fun i p ↦ star (w i p)) (fun i ↦ (M i).map star) p := by
  ext a b; simp [paramSepAssemble_apply, map_sum, map_mul]
end Assemble

/-- Lift a tuple of real matrices entrywise to complex matrices via `Complex.ofReal`. -/
def ofRealMatrixTuple (M : ι → Matrix m n ℝ) : ι → Matrix m n ℂ := fun i ↦ (M i).map Complex.ofReal

theorem ofRealMatrixTuple_def (M : ι → Matrix m n ℝ) :
    ofRealMatrixTuple M = fun i ↦ (M i).map Complex.ofReal := rfl

@[simp, grind =] theorem ofRealMatrixTuple_apply (M : ι → Matrix m n ℝ) (i : ι) (a : m) (b : n) :
    ofRealMatrixTuple M i a b = (M i a b : ℂ) := rfl

@[simp] theorem ofRealMatrixTuple_zero : ofRealMatrixTuple (0 : ι → Matrix m n ℝ) = 0 := by
  ext i a b; simp [ofRealMatrixTuple]

@[simp] theorem ofRealMatrixTuple_add (M N : ι → Matrix m n ℝ) :
    ofRealMatrixTuple (M + N) = ofRealMatrixTuple M + ofRealMatrixTuple N := by
  ext i a b; simp [ofRealMatrixTuple]

@[simp] theorem ofRealMatrixTuple_smul (c : ℝ) (M : ι → Matrix m n ℝ) :
    ofRealMatrixTuple (c • M) = c • ofRealMatrixTuple M := by
  ext i a b; simp [ofRealMatrixTuple, Complex.real_smul]

theorem map_star_ofRealMatrixTuple (M : ι → Matrix m n ℝ) (i : ι) :
    (ofRealMatrixTuple M i).map star = ofRealMatrixTuple M i := by
  ext a b; simp [ofRealMatrixTuple]

theorem norm_ofRealMatrixTuple [Fintype m] [Fintype n] (M : ι → Matrix m n ℝ) (i : ι) :
    ‖ofRealMatrixTuple M i‖ = ‖M i‖ := frobenius_norm_map_eq (M i) Complex.ofReal Complex.norm_real

theorem map_star_paramSepAssemble_ofRealMatrixTuple [Fintype ι] (w : ι → P → ℂ)
    (M : ι → Matrix m n ℝ) (p : P) : (paramSepAssemble w (ofRealMatrixTuple M) p).map star =
      paramSepAssemble (fun i p ↦ star (w i p)) (ofRealMatrixTuple M) p := by
  rw [map_star_paramSepAssemble]; congr 1; funext i; exact map_star_ofRealMatrixTuple M i

theorem conjTranspose_paramSepAssemble_ofRealMatrixTuple [Fintype ι] (w : ι → P → ℂ)
    (M : ι → Matrix m n ℝ) (p : P) : (paramSepAssemble w (ofRealMatrixTuple M) p)ᴴ =
      paramSepAssemble (fun i p ↦ star (w i p)) (ofRealMatrixTuple (fun i ↦ (M i)ᵀ)) p := by
  ext b a; simp [paramSepAssemble_apply, Matrix.conjTranspose_apply]

section States
variable [Fintype ιA] [Fintype r] [DecidableEq r]
  (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ)
  (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ)

/-- Primal state `x(p) = A(p)⁻¹ * B(p)` of a parameter-separable matrix model. -/
def paramSepState [Fintype ιB] (p : P) : Matrix r nIn ℂ :=
  (paramSepAssemble α A p)⁻¹ * paramSepAssemble β B p

theorem paramSepState_def [Fintype ιB] (p : P) :
    paramSepState α β A B p = (paramSepAssemble α A p)⁻¹ * paramSepAssemble β B p := rfl

theorem paramSepAssemble_mul_paramSepState [Fintype ιB] (p : P)
    (hA : IsUnit (paramSepAssemble α A p)) :
    paramSepAssemble α A p * paramSepState α β A B p = paramSepAssemble β B p := by
  rw [paramSepState_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mul]

/-- Dual state `x_d(p) = (A(p)ᴴ)⁻¹ * C(p)ᴴ` of a parameter-separable matrix model. -/
def paramSepDualState [Fintype ιC] (p : P) : Matrix r nOut ℂ :=
  (paramSepAssemble α A p)ᴴ⁻¹ * (paramSepAssemble γ C p)ᴴ

theorem paramSepDualState_def [Fintype ιC] (p : P) :
    paramSepDualState α γ A C p = (paramSepAssemble α A p)ᴴ⁻¹ * (paramSepAssemble γ C p)ᴴ := rfl

theorem conjTranspose_paramSepDualState [Fintype ιC] (p : P) :
    (paramSepDualState α γ A C p)ᴴ = paramSepAssemble γ C p * (paramSepAssemble α A p)⁻¹ := by
  rw [paramSepDualState_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]

theorem conjTranspose_paramSepAssemble_mul_dualState [Fintype ιC] (p : P)
    (hA : IsUnit (paramSepAssemble α A p)) :
    (paramSepAssemble α A p)ᴴ * paramSepDualState α γ A C p = (paramSepAssemble γ C p)ᴴ := by
  rw [paramSepDualState_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hA).map (starRingEnd ℂ)), Matrix.one_mul]

/-- Output `ŷ(p) = C(p) * x(p)` of a parameter-separable matrix model. -/
def paramSepOutput [Fintype ιB] [Fintype ιC] (p : P) : Matrix nOut nIn ℂ :=
  paramSepAssemble γ C p * paramSepState α β A B p

theorem paramSepOutput_def [Fintype ιB] [Fintype ιC] (p : P) :
    paramSepOutput α β γ A B C p = paramSepAssemble γ C p * paramSepState α β A B p := rfl

theorem paramSepOutput_eq_dualState_conjTranspose_mul [Fintype ιB] [Fintype ιC] (p : P) :
    paramSepOutput α β γ A B C p = (paramSepDualState α γ A C p)ᴴ * paramSepAssemble β B p := by
  rw [paramSepOutput_def, paramSepState_def, conjTranspose_paramSepDualState, Matrix.mul_assoc]
end States
end Assembly

/-! ### Section 2: Squared Frobenius Error Functional -/
section SqError
variable {P ιA ιB ιC r nIn nOut : Type*} [MeasurableSpace P] [Fintype ιA] [Fintype ιB]
  [Fintype ιC] [Fintype r] [DecidableEq r] [Fintype nIn] [Fintype nOut]
  (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ) (y : P → Matrix nOut nIn ℂ) (μ : Measure P)

section ComplexSq
variable (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ)
/-- Squared `L²(μ)` Frobenius error `∫ p, ‖y p - paramSepOutput α β γ A B C p‖ ^ 2 ∂μ`. -/
def paramSepSqError : ℝ := ∫ p, ‖y p - paramSepOutput α β γ A B C p‖ ^ 2 ∂μ

theorem paramSepSqError_def :
    paramSepSqError α β γ y μ A B C = ∫ p, ‖y p - paramSepOutput α β γ A B C p‖ ^ 2 ∂μ := rfl

theorem paramSepSqError_nonneg : 0 ≤ paramSepSqError α β γ y μ A B C :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem paramSepSqError_eq_zero_iff
    (hint : Integrable (fun p ↦ ‖y p - paramSepOutput α β γ A B C p‖ ^ 2) μ) :
    paramSepSqError α β γ y μ A B C = 0 ↔ paramSepOutput α β γ A B C =ᵐ[μ] y := by
  rw [paramSepSqError_def, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint]
  exact ⟨fun h ↦ h.mono fun _ hp ↦ (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))).symm,
    fun h ↦ h.mono fun _ hp ↦ by simp [hp]⟩
end ComplexSq

section RealSq
variable (A : ιA → Matrix r r ℝ) (B : ιB → Matrix r nIn ℝ) (C : ιC → Matrix nOut r ℝ)
/-- Squared `L²(μ)` Frobenius error for real coefficient matrix tuples lifted to `ℂ`. -/
def paramSepRealSqError : ℝ :=
  paramSepSqError α β γ y μ (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C)

theorem paramSepRealSqError_def : paramSepRealSqError α β γ y μ A B C = paramSepSqError α β γ y μ
    (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) := rfl

theorem paramSepRealSqError_nonneg : 0 ≤ paramSepRealSqError α β γ y μ A B C :=
  paramSepSqError_nonneg _ _ _ _ _ _ _ _

theorem paramSepRealSqError_eq_zero_iff (hint : Integrable (fun p ↦ ‖y p - paramSepOutput α β γ
    (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) p‖ ^ 2) μ) :
    paramSepRealSqError α β γ y μ A B C = 0 ↔ paramSepOutput α β γ
      (ofRealMatrixTuple A) (ofRealMatrixTuple B) (ofRealMatrixTuple C) =ᵐ[μ] y :=
  paramSepSqError_eq_zero_iff _ _ _ _ _ _ _ _ hint
end RealSq
end SqError

/-! ### Section 3: Admissibility Predicate and Ratio-Bound Constructor -/
section Admissible
variable {P ιA ιB ιC r nIn nOut : Type*} [MeasurableSpace P]
  [Fintype ιA] [Fintype r] [DecidableEq r] [Fintype nIn] [Fintype nOut]

/-- Admissibility conditions for a parameter-separable matrix model (independent of `B`, `C`):
measurability of `y, α, β, γ`, `y ∈ L²(μ)`, a.e. invertibility of `A(p)`, essential boundedness
of `α i p • A(p)⁻¹`, and `L²(μ)` integrability of `‖β j p‖ * ‖γ k p‖ * ‖A(p)⁻¹‖`. -/
structure IsParamSepAdmissible (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ)
    (y : P → Matrix nOut nIn ℂ) (μ : Measure P) (A : ιA → Matrix r r ℂ) : Prop where
  aestronglyMeasurable_y : AEStronglyMeasurable y μ
  aestronglyMeasurable_alpha : ∀ i, AEStronglyMeasurable (α i) μ
  aestronglyMeasurable_beta : ∀ j, AEStronglyMeasurable (β j) μ
  aestronglyMeasurable_gamma : ∀ k, AEStronglyMeasurable (γ k) μ
  integrable_y_sq : Integrable (fun p ↦ ‖y p‖ ^ 2) μ
  ae_isUnit : ∀ᵐ p ∂μ, IsUnit (paramSepAssemble α A p)
  essBound_alpha_inv : ∀ i, ∃ M : ℝ, ∀ᵐ p ∂μ, ‖α i p • (paramSepAssemble α A p)⁻¹‖ ≤ M
  integrable_weighted_sq : ∀ j k,
    Integrable (fun p ↦ (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) ^ 2) μ

@[simp] theorem isParamSepAdmissible_iff (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ)
    (y : P → Matrix nOut nIn ℂ) (μ : Measure P) (A : ιA → Matrix r r ℂ) :
    IsParamSepAdmissible α β γ y μ A ↔
      AEStronglyMeasurable y μ ∧ (∀ i, AEStronglyMeasurable (α i) μ) ∧
      (∀ j, AEStronglyMeasurable (β j) μ) ∧ (∀ k, AEStronglyMeasurable (γ k) μ) ∧
      Integrable (fun p ↦ ‖y p‖ ^ 2) μ ∧ (∀ᵐ p ∂μ, IsUnit (paramSepAssemble α A p)) ∧
      (∀ i, ∃ M : ℝ, ∀ᵐ p ∂μ, ‖α i p • (paramSepAssemble α A p)⁻¹‖ ≤ M) ∧
      (∀ j k, Integrable (fun p ↦ (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) ^ 2) μ) :=
  ⟨fun h ↦ ⟨h.aestronglyMeasurable_y, h.aestronglyMeasurable_alpha, h.aestronglyMeasurable_beta,
    h.aestronglyMeasurable_gamma, h.integrable_y_sq, h.ae_isUnit, h.essBound_alpha_inv,
      h.integrable_weighted_sq⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- `paramSepAssemble w M` is a.e. strongly measurable when each weight `w i` is. -/
theorem aestronglyMeasurable_paramSepAssemble {ι m n : Type*} [Fintype ι]
    {w : ι → P → ℂ} {μ : Measure P} (hw : ∀ i, AEStronglyMeasurable (w i) μ)
    (M : ι → Matrix m n ℂ) : AEStronglyMeasurable (paramSepAssemble w M) μ :=
  Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hw i).smul_const (M i)

/-- The matrix inverse `(paramSepAssemble α A p)⁻¹` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_inv_paramSepAssemble {α : ιA → P → ℂ} {μ : Measure P}
    (hα : ∀ i, AEStronglyMeasurable (α i) μ) (A : ιA → Matrix r r ℂ) :
    AEStronglyMeasurable (fun p ↦ (paramSepAssemble α A p)⁻¹) μ := by
  have hA := aestronglyMeasurable_paramSepAssemble hα A
  rw [show (fun p ↦ (paramSepAssemble α A p)⁻¹) =
    fun p ↦ ((paramSepAssemble α A p).det)⁻¹ • (paramSepAssemble α A p).adjugate from
    funext fun p ↦ by rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((Continuous.matrix_det continuous_id).comp_aestronglyMeasurable
    hA).aemeasurable.inv.aestronglyMeasurable.smul
    ((Continuous.matrix_adjugate continuous_id).comp_aestronglyMeasurable hA)

/-- Constructor for `IsParamSepAdmissible` from the ratio square-integrability bound
`((∑ |β_j|) * (∑ |γ_k|) / ∑ |α_i|)² ∈ L¹(μ)` and positive denominator `0 < ∑ |α_i|` a.e. -/
theorem IsParamSepAdmissible.of_ratio_integrable [Fintype ιB] [Fintype ιC]
    {α : ιA → P → ℂ} {β : ιB → P → ℂ} {γ : ιC → P → ℂ} {y : P → Matrix nOut nIn ℂ}
    {μ : Measure P} {A : ιA → Matrix r r ℂ} (hy_meas : AEStronglyMeasurable y μ)
    (hα_meas : ∀ i, AEStronglyMeasurable (α i) μ) (hβ_meas : ∀ j, AEStronglyMeasurable (β j) μ)
    (hγ_meas : ∀ k, AEStronglyMeasurable (γ k) μ) (hy_int : Integrable (fun p ↦ ‖y p‖ ^ 2) μ)
    (hunit : ∀ᵐ p ∂μ, IsUnit (paramSepAssemble α A p))
    (hess : ∀ i, ∃ M : ℝ, ∀ᵐ p ∂μ, ‖α i p • (paramSepAssemble α A p)⁻¹‖ ≤ M)
    (hpos : ∀ᵐ p ∂μ, 0 < ∑ i, ‖α i p‖) (hratio : Integrable
      (fun p ↦ ((∑ j, ‖β j p‖) * (∑ k, ‖γ k p‖) / (∑ i, ‖α i p‖)) ^ 2) μ) :
    IsParamSepAdmissible α β γ y μ A := by
  refine ⟨hy_meas, hα_meas, hβ_meas, hγ_meas, hy_int, hunit, hess, fun j k ↦ ?_⟩
  choose M hM using hess
  let C : ℝ := ∑ i, max (M i) 0
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hall : ∀ᵐ p ∂μ, ∀ i, ‖α i p • (paramSepAssemble α A p)⁻¹‖ ≤ max (M i) 0 :=
    ae_all_iff.mpr fun i ↦ (hM i).mono fun _ hp ↦ hp.trans (le_max_left _ _)
  refine (hratio.const_mul (C ^ 2)).mono' ((((hβ_meas j).norm.mul (hγ_meas k).norm).mul
      (aestronglyMeasurable_inv_paramSepAssemble hα_meas A).norm).pow 2) ?_
  filter_upwards [hall, hpos] with p hp hposp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hinv_le : ‖(paramSepAssemble α A p)⁻¹‖ ≤ C / (∑ i, ‖α i p‖) :=
    (le_div_iff₀ hposp).mpr <| by
      rw [mul_comm, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ ↦ by simpa only [norm_smul] using hp i
  have hβ_le : ‖β j p‖ ≤ ∑ j', ‖β j' p‖ :=
    Finset.single_le_sum (f := fun j' ↦ ‖β j' p‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  have hγ_le : ‖γ k p‖ ≤ ∑ k', ‖γ k' p‖ :=
    Finset.single_le_sum (f := fun k' ↦ ‖γ k' p‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)
  have h1 : ‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖ ≤
      C * (((∑ j', ‖β j' p‖) * ∑ k', ‖γ k' p‖) / ∑ i, ‖α i p‖) :=
    calc ‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖
        ≤ (∑ j', ‖β j' p‖) * (∑ k', ‖γ k' p‖) * (C / ∑ i, ‖α i p‖) := by
          have hβs : 0 ≤ ∑ j', ‖β j' p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          have hγs : 0 ≤ ∑ k', ‖γ k' p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          exact mul_le_mul (mul_le_mul hβ_le hγ_le (norm_nonneg _) hβs) hinv_le
            (norm_nonneg _) (mul_nonneg hβs hγs)
      _ = C * (((∑ j', ‖β j' p‖) * ∑ k', ‖γ k' p‖) / ∑ i, ‖α i p‖) := by ring
  exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)
end Admissible

/-! ### Section 4: Neumann-Series Perturbation and Openness of the Admissible Set -/
section Perturbation
variable {r : Type*} [Fintype r] [DecidableEq r]

/-- If `A` is invertible and `‖A⁻¹ * Δ‖ < 1` in Frobenius norm, then `A + Δ` is invertible. -/
theorem isUnit_add_of_norm_inv_mul_lt_one (A Δ : Matrix r r ℂ) (hA : IsUnit A)
    (h : ‖A⁻¹ * Δ‖ < 1) : IsUnit (A + Δ) := by
  let u := hA.unit; let v := Units.oneSub (-(A⁻¹ * Δ)) (by simpa only [norm_neg] using h)
  have hval : (u * v : (Matrix r r ℂ)ˣ).val = A + Δ := by
    simp only [Units.val_mul, u, v, IsUnit.unit_spec, Units.val_oneSub, sub_neg_eq_add,
      mul_add, mul_one, ← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mul]
  exact hval ▸ (u * v).isUnit

/-- Neumann-series inverse norm bound: `‖(A + Δ)⁻¹‖ ≤ (1 - ‖A⁻¹ * Δ‖)⁻¹ * ‖A⁻¹‖`. -/
theorem norm_inv_add_le_of_norm_inv_mul_lt_one (A Δ : Matrix r r ℂ) (hA : IsUnit A)
    (h : ‖A⁻¹ * Δ‖ < 1) : ‖(A + Δ)⁻¹‖ ≤ (1 - ‖A⁻¹ * Δ‖)⁻¹ * ‖A⁻¹‖ := by
  have hmul := Matrix.mul_nonsing_inv (A + Δ)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_add_of_norm_inv_mul_lt_one A Δ hA h))
  have hid : (A + Δ)⁻¹ = A⁻¹ - (A⁻¹ * Δ) * (A + Δ)⁻¹ := by
    have h1 : A⁻¹ * ((A + Δ) * (A + Δ)⁻¹) = A⁻¹ := by rw [hmul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.nonsing_inv_mul A
      ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.add_mul, Matrix.one_mul] at h1
    exact eq_sub_of_add_eq h1
  have hnorm : ‖(A + Δ)⁻¹‖ ≤ ‖A⁻¹‖ + ‖A⁻¹ * Δ‖ * ‖(A + Δ)⁻¹‖ :=
    (congrArg norm hid).le.trans ((norm_sub_le _ _).trans (by gcongr; exact frobenius_norm_mul _ _))
  rw [← div_eq_inv_mul]; exact (le_div_iff₀' (sub_pos.mpr h)).mpr (by linarith)

/-- Specialized Neumann bound: if `‖A⁻¹ * Δ‖ ≤ 1 / 2`, then `‖(A + Δ)⁻¹‖ ≤ 2 * ‖A⁻¹‖`. -/
theorem norm_inv_add_le_two_mul_of_le_half (A Δ : Matrix r r ℂ) (hA : IsUnit A)
    (h : ‖A⁻¹ * Δ‖ ≤ 1 / 2) : ‖(A + Δ)⁻¹‖ ≤ 2 * ‖A⁻¹‖ :=
  (norm_inv_add_le_of_norm_inv_mul_lt_one A Δ hA (by linarith)).trans (mul_le_mul_of_nonneg_right
    ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)) (norm_nonneg _))

/-- Pointwise Neumann-series invertibility and factor-`2` inverse norm bound under small
matrix-tuple perturbation `‖A' - A‖ < (2 * (∑ i, M i + 1))⁻¹`. -/
theorem paramSepAssemble_perturbation_bound {P ιA : Type*} [Fintype ιA] {α : ιA → P → ℂ}
    {A A' : ιA → Matrix r r ℂ} {M : ιA → ℝ} {p : P} (hM_nn : ∀ i, 0 ≤ M i)
    (hunit : IsUnit (paramSepAssemble α A p))
    (hp : ∀ i, ‖α i p • (paramSepAssemble α A p)⁻¹‖ ≤ M i)
    (hdist : ‖A' - A‖ < (2 * (∑ i, M i + 1))⁻¹) : IsUnit (paramSepAssemble α A' p) ∧
      ‖(paramSepAssemble α A' p)⁻¹‖ ≤ 2 * ‖(paramSepAssemble α A p)⁻¹‖ := by
  have hS_nn : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ ↦ hM_nn i
  set δ := (2 * (∑ i, M i + 1))⁻¹
  have hnorm_mul : ‖(paramSepAssemble α A p)⁻¹ * paramSepAssemble α (A' - A) p‖ ≤ 1 / 2 := by
    rw [paramSepAssemble_def α (A' - A) p, Matrix.mul_sum,
      Finset.sum_congr rfl fun i _ ↦ (by simp [Pi.sub_apply] : (paramSepAssemble α A p)⁻¹ *
        (α i p • (A' - A) i) = (α i p • (paramSepAssemble α A p)⁻¹) * (A' i - A i))]
    calc _ ≤ ∑ i, ‖α i p • (paramSepAssemble α A p)⁻¹‖ * ‖A' i - A i‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ frobenius_norm_mul _ _)
      _ ≤ ∑ i, M i * δ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul (hp i) ((norm_le_pi_norm (A' - A) i).trans hdist.le) (norm_nonneg _) (hM_nn i)
      _ = (∑ i, M i) * δ := by rw [← Finset.sum_mul]
      _ ≤ (∑ i, M i + 1) * δ := by nlinarith [inv_pos.mpr (show 0 < 2 * (∑ i, M i + 1) by linarith)]
      _ = 1 / 2 := by simp only [δ]; field_simp
  rw [show paramSepAssemble α A' p = paramSepAssemble α A p + paramSepAssemble α (A' - A) p from by
    rw [← paramSepAssemble_add, add_sub_cancel]]
  exact ⟨isUnit_add_of_norm_inv_mul_lt_one _ _ hunit (by linarith),
    norm_inv_add_le_two_mul_of_le_half _ _ hunit hnorm_mul⟩

section OpenSets
variable {P ιA ιB ιC nIn nOut : Type*} [MeasurableSpace P] [Fintype ιA] [Fintype nIn] [Fintype nOut]
  (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ) (y : P → Matrix nOut nIn ℂ) (μ : Measure P)

/-- The set of admissible complex matrix tuples `A : ιA → Matrix r r ℂ` is open. -/
theorem isOpen_paramSepAdmissibleSet :
    IsOpen {A : ιA → Matrix r r ℂ | IsParamSepAdmissible α β γ y μ A} := by
  refine Metric.isOpen_iff.mpr fun A hA ↦ ?_
  choose M0 hM0 using hA.essBound_alpha_inv
  let M : ιA → ℝ := fun i ↦ max (M0 i) 0
  have hM_nn : ∀ i, 0 ≤ M i := fun _ ↦ le_max_right _ _
  have hS_nn : 0 ≤ ∑ i, M i := Finset.sum_nonneg fun i _ ↦ hM_nn i
  refine ⟨(2 * (∑ i, M i + 1))⁻¹, inv_pos.mpr (by linarith), fun A' hA' ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hA'
  have hall : ∀ᵐ p ∂μ, ∀ i, ‖α i p • (paramSepAssemble α A p)⁻¹‖ ≤ M i :=
    ae_all_iff.mpr fun i ↦ (hM0 i).mono fun _ hp ↦ hp.trans (le_max_left _ _)
  have hp : ∀ᵐ p ∂μ, IsUnit (paramSepAssemble α A' p) ∧
      ‖(paramSepAssemble α A' p)⁻¹‖ ≤ 2 * ‖(paramSepAssemble α A p)⁻¹‖ := by
    filter_upwards [hA.ae_isUnit, hall] with p hu hm
    exact paramSepAssemble_perturbation_bound hM_nn hu hm hA'
  refine ⟨hA.aestronglyMeasurable_y, hA.aestronglyMeasurable_alpha, hA.aestronglyMeasurable_beta,
    hA.aestronglyMeasurable_gamma, hA.integrable_y_sq, hp.mono fun _ h ↦ h.1, fun i ↦ ?_,
      fun j k ↦ ?_⟩
  · obtain ⟨B0, hB0⟩ := hA.essBound_alpha_inv i; refine ⟨2 * max B0 0, ?_⟩
    filter_upwards [hB0, hp] with p h1 h2
    rw [norm_smul] at h1 ⊢; nlinarith [norm_nonneg (α i p), h1.trans (le_max_left B0 0), h2.2]
  · refine ((hA.integrable_weighted_sq j k).const_mul 4).mono'
      ((((hA.aestronglyMeasurable_beta j).norm.mul
      (hA.aestronglyMeasurable_gamma k).norm).mul
        (aestronglyMeasurable_inv_paramSepAssemble hA.aestronglyMeasurable_alpha A').norm).pow 2) ?_
    filter_upwards [hp] with p hb; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A' p)⁻¹‖ ≤
        2 * (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) :=
      (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans_eq (by ring)
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by ring)

/-- The set of admissible complex triples `(A, B, C)` is open. -/
theorem isOpen_paramSepAdmissibleSet_prod :
    IsOpen {X : (ιA → Matrix r r ℂ) × (ιB → Matrix r nIn ℂ) × (ιC → Matrix nOut r ℂ) |
      IsParamSepAdmissible α β γ y μ X.1} :=
  (isOpen_paramSepAdmissibleSet α β γ y μ).preimage continuous_fst

omit [MeasurableSpace P] [Fintype ιA] [Fintype nIn] [Fintype nOut] [Fintype r] [DecidableEq r] in
/-- The lifting map `ofRealMatrixTuple` is continuous. -/
theorem continuous_ofRealMatrixTuple {ι m n : Type*} :
    Continuous (ofRealMatrixTuple : (ι → Matrix m n ℝ) → (ι → Matrix m n ℂ)) :=
  continuous_pi fun i ↦ continuous_matrix fun a b ↦
    Complex.continuous_ofReal.comp ((continuous_apply_apply a b).comp (continuous_apply i))

/-- The set of admissible real matrix tuples `A : ιA → Matrix r r ℝ` is open. -/
theorem isOpen_paramSepRealAdmissibleSet :
    IsOpen {A : ιA → Matrix r r ℝ | IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple A)} :=
  (isOpen_paramSepAdmissibleSet α β γ y μ).preimage continuous_ofRealMatrixTuple

/-- The set of admissible real triples `(A, B, C)` is open. -/
theorem isOpen_paramSepRealAdmissibleSet_prod :
    IsOpen {X : (ιA → Matrix r r ℝ) × (ιB → Matrix r nIn ℝ) × (ιC → Matrix nOut r ℝ) |
      IsParamSepAdmissible α β γ y μ (ofRealMatrixTuple X.1)} :=
  (isOpen_paramSepRealAdmissibleSet α β γ y μ).preimage continuous_fst
end OpenSets
end Perturbation

/-! ### Section 5: Candidate Complex Gradients and Integrability -/
section Gradients
variable {P ιA ιB ιC r nIn nOut : Type*} [Fintype ιA] [Fintype ιB] [Fintype ιC]
  [Fintype r] [DecidableEq r] [Fintype nIn] [Fintype nOut]

section GradDefs
variable [MeasurableSpace P] (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ)
  (y : P → Matrix nOut nIn ℂ) (μ : Measure P)
  (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ)
/-- Complex gradient of `paramSepSqError` with respect to `C k`. -/
def paramSepGradC (k : ιC) : Matrix nOut r ℂ := (2 : ℂ) • ∫ p, (star (γ k p)) •
  ((paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ) ∂μ

theorem paramSepGradC_def (k : ιC) : paramSepGradC α β γ y μ A B C k = (2 : ℂ) • ∫ p,
    (star (γ k p)) • ((paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ) ∂μ := rfl

/-- Complex gradient of `paramSepSqError` with respect to `B j`. -/
def paramSepGradB (j : ιB) : Matrix r nIn ℂ := (2 : ℂ) • ∫ p, (star (β j p)) •
  (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p)) ∂μ

theorem paramSepGradB_def (j : ιB) : paramSepGradB α β γ y μ A B C j = (2 : ℂ) • ∫ p,
    (star (β j p)) • (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p)) ∂μ := rfl

/-- Complex gradient of `paramSepSqError` with respect to `A i`. -/
def paramSepGradA (i : ιA) : Matrix r r ℂ := (-2 : ℂ) • ∫ p, (star (α i p)) •
  (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p) *
    (paramSepState α β A B p)ᴴ) ∂μ

theorem paramSepGradA_def (i : ιA) : paramSepGradA α β γ y μ A B C i = (-2 : ℂ) • ∫ p,
    (star (α i p)) • (paramSepDualState α γ A C p *
      (paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ) ∂μ := rfl

theorem paramSepGradA_eq_two_smul (i : ιA) : paramSepGradA α β γ y μ A B C i = (2 : ℂ) • ∫ p,
    (star (α i p)) • (paramSepDualState α γ A C p *
      (y p - paramSepOutput α β γ A B C p) * (paramSepState α β A B p)ᴴ) ∂μ := by
  rw [paramSepGradA_def, neg_smul, ← smul_neg, ← integral_neg]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [← smul_neg]; congr 1; simp [Matrix.mul_sub, Matrix.sub_mul]
end GradDefs

section Norms
variable (α : ιA → P → ℂ) (β : ιB → P → ℂ) (γ : ιC → P → ℂ)
/-- Sum of squared weighted inverse norms `∑ j, ∑ k, (‖β j p‖ * ‖γ k p‖ * ‖A(p)⁻¹‖)²`. -/
def paramSepWeightedSqSum (A : ιA → Matrix r r ℂ) (p : P) : ℝ :=
  ∑ j : ιB, ∑ k : ιC, (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) ^ 2

theorem paramSepWeightedSqSum_def (A : ιA → Matrix r r ℂ) (p : P) :
    paramSepWeightedSqSum α β γ A p =
      ∑ j : ιB, ∑ k : ιC, (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) ^ 2 := rfl

/-- `paramSepWeightedSqSum` is everywhere nonnegative. -/
theorem paramSepWeightedSqSum_nonneg (A : ιA → Matrix r r ℂ) (p : P) :
    0 ≤ paramSepWeightedSqSum α β γ A p :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem norm_state_le (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ) (p : P) :
    ‖paramSepState α β A B p‖ ≤ ‖(paramSepAssemble α A p)⁻¹‖ * ∑ j, ‖β j p‖ * ‖B j‖ :=
  (frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_left (norm_paramSepAssemble_le β B p) (norm_nonneg _))

private theorem norm_dualState_le (A : ιA → Matrix r r ℂ) (C : ιC → Matrix nOut r ℂ) (p : P) :
    ‖paramSepDualState α γ A C p‖ ≤ ‖(paramSepAssemble α A p)⁻¹‖ * ∑ k, ‖γ k p‖ * ‖C k‖ :=
  (frobenius_norm_mul _ _).trans (by
    rw [← Matrix.conjTranspose_nonsing_inv, frobenius_norm_conjTranspose,
      frobenius_norm_conjTranspose]; gcongr; exact norm_paramSepAssemble_le γ C p)

private theorem sq_sum_prod_le {f g : ιB → ιC → ℝ} :
    (∑ j, ∑ k, f j k * g j k) ^ 2 ≤ (∑ j, ∑ k, (f j k) ^ 2) * (∑ j, ∑ k, (g j k) ^ 2) := by
  simpa only [Fintype.sum_prod_type] using Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (ιB × ιC)) (fun q ↦ f q.1 q.2) (fun q ↦ g q.1 q.2)

omit [Fintype ιC] in
private theorem norm_gamma_mul_state_sq_le_row (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (k : ιC) (p : P) : (‖γ k p‖ * ‖paramSepState α β A B p‖) ^ 2 ≤
      (∑ j, ‖B j‖ ^ 2) * ∑ j, (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) ^ 2 :=
  (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left (norm_state_le α β A B p)
    (norm_nonneg _)).trans_eq (by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Squared norm bound for `‖γ k p‖ * ‖paramSepState α β A B p‖` via `paramSepWeightedSqSum`. -/
theorem norm_gamma_mul_paramSepState_sq_le (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (k : ιC) (p : P) :
    (‖γ k p‖ * ‖paramSepState α β A B p‖) ^ 2 ≤
      (∑ j, ‖B j‖ ^ 2) * paramSepWeightedSqSum α β γ A p :=
  (norm_gamma_mul_state_sq_le_row α β γ A B k p).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum
      (f := fun k' ↦ (‖β j p‖ * ‖γ k' p‖ * ‖(paramSepAssemble α A p)⁻¹‖) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

omit [Fintype ιB] in
private theorem norm_beta_mul_dualState_sq_le_col (A : ιA → Matrix r r ℂ) (C : ιC → Matrix nOut r ℂ)
    (j : ιB) (p : P) : (‖β j p‖ * ‖paramSepDualState α γ A C p‖) ^ 2 ≤
      (∑ k, ‖C k‖ ^ 2) * ∑ k, (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) ^ 2 :=
  (pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left (norm_dualState_le α γ A C p)
    (norm_nonneg _)).trans_eq (by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

/-- Squared norm bound for `‖β j p‖ * ‖paramSepDualState α γ A C p‖` via `paramSepWeightedSqSum`. -/
theorem norm_beta_mul_paramSepDualState_sq_le (A : ιA → Matrix r r ℂ) (C : ιC → Matrix nOut r ℂ)
    (j : ιB) (p : P) :
    (‖β j p‖ * ‖paramSepDualState α γ A C p‖) ^ 2 ≤
      (∑ k, ‖C k‖ ^ 2) * paramSepWeightedSqSum α β γ A p :=
  (norm_beta_mul_dualState_sq_le_col α β γ A C j p).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum
      (f := fun j' ↦ ∑ k, (‖β j' p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private theorem double_sum_bound (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (p : P) :
    (∑ j, ‖β j p‖ * ‖B j‖) * (∑ k, ‖γ k p‖ * ‖C k‖) * ‖(paramSepAssemble α A p)⁻¹‖ =
      ∑ j, ∑ k, (‖C k‖ * ‖B j‖) * (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Squared Frobenius norm bound for `paramSepOutput` via `paramSepWeightedSqSum`. -/
theorem norm_paramSepOutput_sq_le (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (p : P) : ‖paramSepOutput α β γ A B C p‖ ^ 2 ≤
      (∑ j, ∑ k, (‖C k‖ * ‖B j‖) ^ 2) * paramSepWeightedSqSum α β γ A p :=
  (pow_le_pow_left₀ (norm_nonneg _) (((frobenius_norm_mul _ _).trans (mul_le_mul
    (norm_paramSepAssemble_le γ C p) (norm_state_le α β A B p) (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans_eq
    (by rw [← double_sum_bound α β γ A B C p]; ring)) 2).trans sq_sum_prod_le

/-- Squared norm bound for `‖α i p‖ * ‖x_d(p)‖ * ‖x(p)‖` via `paramSepWeightedSqSum`. -/
theorem norm_alpha_dualState_state_sq_le (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (i : ιA) (p : P) :
    (‖α i p‖ * ‖paramSepDualState α γ A C p‖ * ‖paramSepState α β A B p‖) ^ 2 ≤
      ‖α i p • (paramSepAssemble α A p)⁻¹‖ ^ 2 * (∑ j, ∑ k, (‖C k‖ * ‖B j‖) ^ 2) *
        paramSepWeightedSqSum α β γ A p := by
  have h1 : ‖α i p‖ * ‖paramSepDualState α γ A C p‖ * ‖paramSepState α β A B p‖ ≤
      ‖α i p • (paramSepAssemble α A p)⁻¹‖ *
        ∑ j, ∑ k, (‖C k‖ * ‖B j‖) * (‖β j p‖ * ‖γ k p‖ * ‖(paramSepAssemble α A p)⁻¹‖) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_dualState_le α γ A C p) (norm_nonneg _))
      (norm_state_le α β A B p) (norm_nonneg _) (mul_nonneg (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)))).trans_eq
      (by rw [← double_sum_bound α β γ A B C p, norm_smul]; ring)
  exact ((pow_le_pow_left₀ (by positivity) h1 2).trans_eq (mul_pow _ _ 2)).trans
    ((mul_le_mul_of_nonneg_left sq_sum_prod_le (sq_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
end Norms

section MeasHelpers
variable [MeasurableSpace P]
private theorem aestronglyMeasurable_mul {l m n : Type*} [Fintype m] {μ : Measure P}
    {f : P → Matrix l m ℂ} {g : P → Matrix m n ℂ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun p ↦ f p * g p) μ :=
  (continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable (hf.prodMk hg)

private theorem aestronglyMeasurable_conjTranspose {m n : Type*} {μ : Measure P}
    {f : P → Matrix m n ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun p ↦ (f p)ᴴ) μ :=
  continuous_id.matrix_conjTranspose.comp_aestronglyMeasurable hf

omit [Fintype nIn] in
/-- `paramSepState α β A B` is a.e. strongly measurable when `α` and `β` are. -/
theorem aestronglyMeasurable_paramSepState {α : ιA → P → ℂ} {β : ιB → P → ℂ}
    {μ : Measure P} (hα : ∀ i, AEStronglyMeasurable (α i) μ)
    (hβ : ∀ j, AEStronglyMeasurable (β j) μ) (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ) :
    AEStronglyMeasurable (paramSepState α β A B) μ :=
  aestronglyMeasurable_mul (aestronglyMeasurable_inv_paramSepAssemble hα A)
    (aestronglyMeasurable_paramSepAssemble hβ B)

omit [Fintype nOut] in
/-- `paramSepDualState α γ A C` is a.e. strongly measurable when `α` and `γ` are. -/
theorem aestronglyMeasurable_paramSepDualState {α : ιA → P → ℂ} {γ : ιC → P → ℂ}
    {μ : Measure P} (hα : ∀ i, AEStronglyMeasurable (α i) μ)
    (hγ : ∀ k, AEStronglyMeasurable (γ k) μ) (A : ιA → Matrix r r ℂ) (C : ιC → Matrix nOut r ℂ) :
    AEStronglyMeasurable (paramSepDualState α γ A C) μ := by
  rw [show paramSepDualState α γ A C =
    fun p ↦ ((paramSepAssemble α A p)⁻¹)ᴴ * (paramSepAssemble γ C p)ᴴ from
    funext fun p ↦ by rw [paramSepDualState_def, Matrix.conjTranspose_nonsing_inv]]
  exact aestronglyMeasurable_mul (aestronglyMeasurable_conjTranspose
    (aestronglyMeasurable_inv_paramSepAssemble hα A))
    (aestronglyMeasurable_conjTranspose (aestronglyMeasurable_paramSepAssemble hγ C))

omit [Fintype nIn] [Fintype nOut] in
/-- `paramSepOutput α β γ A B C` is a.e. strongly measurable when `α, β, γ` are. -/
theorem aestronglyMeasurable_paramSepOutput {α : ιA → P → ℂ} {β : ιB → P → ℂ}
    {γ : ιC → P → ℂ} {μ : Measure P} (hα : ∀ i, AEStronglyMeasurable (α i) μ)
    (hβ : ∀ j, AEStronglyMeasurable (β j) μ) (hγ : ∀ k, AEStronglyMeasurable (γ k) μ)
    (A : ιA → Matrix r r ℂ) (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ) :
    AEStronglyMeasurable (paramSepOutput α β γ A B C) μ :=
  aestronglyMeasurable_mul (aestronglyMeasurable_paramSepAssemble hγ C)
    (aestronglyMeasurable_paramSepState hα hβ A B)
end MeasHelpers

section Integrability
variable [MeasurableSpace P] {α : ιA → P → ℂ} {β : ιB → P → ℂ} {γ : ιC → P → ℂ}
  {y : P → Matrix nOut nIn ℂ} {μ : Measure P} {A : ιA → Matrix r r ℂ}

/-- `paramSepWeightedSqSum α β γ A` is integrable under admissibility. -/
theorem integrable_paramSepWeightedSqSum (hAdm : IsParamSepAdmissible α β γ y μ A) :
    Integrable (paramSepWeightedSqSum α β γ A) μ :=
  integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hAdm.integrable_weighted_sq j k

/-- Square-integrability of `paramSepOutput` under admissibility. -/
theorem integrable_paramSepOutput_sq (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ)
    (hAdm : IsParamSepAdmissible α β γ y μ A) :
    Integrable (fun p ↦ ‖paramSepOutput α β γ A B C p‖ ^ 2) μ :=
  ((integrable_paramSepWeightedSqSum hAdm).const_mul (∑ j, ∑ k, (‖C k‖ * ‖B j‖) ^ 2)).mono'
    ((aestronglyMeasurable_paramSepOutput hAdm.aestronglyMeasurable_alpha
      hAdm.aestronglyMeasurable_beta hAdm.aestronglyMeasurable_gamma A B C).norm.pow 2)
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_paramSepOutput_sq_le α β γ A B C p)

/-- Integrability of the squared Frobenius error integrand `‖y p - paramSepOutput ... p‖ ^ 2`. -/
theorem integrable_paramSepSqError_integrand (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ)
    (hAdm : IsParamSepAdmissible α β γ y μ A) :
    Integrable (fun p ↦ ‖y p - paramSepOutput α β γ A B C p‖ ^ 2) μ := by
  refine ((hAdm.integrable_y_sq.add (integrable_paramSepOutput_sq B C hAdm)).const_mul 2).mono'
    ((hAdm.aestronglyMeasurable_y.sub
      (aestronglyMeasurable_paramSepOutput hAdm.aestronglyMeasurable_alpha
      hAdm.aestronglyMeasurable_beta hAdm.aestronglyMeasurable_gamma A B C)).norm.pow 2)
    (Eventually.of_forall fun p ↦ ?_)
  change ‖‖y p - paramSepOutput α β γ A B C p‖ ^ 2‖ ≤
    2 * (‖y p‖ ^ 2 + ‖paramSepOutput α β γ A B C p‖ ^ 2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖y p‖ - ‖paramSepOutput α β γ A B C p‖)])

private theorem integrable_matrix_of_prod_L2 {m n : Type*} [Fintype m] [Fintype n]
    {f : P → Matrix m n ℂ} {u v a b : P → ℝ} (hf : AEStronglyMeasurable f μ)
    (ha : Integrable a μ) (hb : Integrable b μ) (h1 : ∀ᵐ p ∂μ, ‖f p‖ ≤ u p * v p)
    (h2 : ∀ᵐ p ∂μ, u p ^ 2 ≤ a p) (h3 : ∀ᵐ p ∂μ, v p ^ 2 ≤ b p) : Integrable f μ := by
  refine ((ha.add hb).const_mul (1 / 2 : ℝ)).mono' hf ?_
  filter_upwards [h1, h2, h3] with p hp hu hv
  change ‖f p‖ ≤ 1 / 2 * (a p + b p); nlinarith [sq_nonneg (u p - v p)]

omit [Fintype ιC] in
private theorem integrable_gradC_term (B : ιB → Matrix r nIn ℂ) (k : ιC)
    {z : P → Matrix nOut nIn ℂ} (hAdm : IsParamSepAdmissible α β γ y μ A)
    (hz_m : AEStronglyMeasurable z μ) (hz_i : Integrable (fun p ↦ ‖z p‖ ^ 2) μ) :
    Integrable (fun p ↦ (star (γ k p)) • (z p * (paramSepState α β A B p)ᴴ)) μ :=
  integrable_matrix_of_prod_L2 (v := fun p ↦ ‖γ k p‖ * ‖paramSepState α β A B p‖)
    ((continuous_star.comp_aestronglyMeasurable (hAdm.aestronglyMeasurable_gamma k)).smul
      (aestronglyMeasurable_mul hz_m
      (aestronglyMeasurable_conjTranspose
        (aestronglyMeasurable_paramSepState hAdm.aestronglyMeasurable_alpha
        hAdm.aestronglyMeasurable_beta A B))))
    hz_i ((integrable_finsetSum _ fun j _ ↦ hAdm.integrable_weighted_sq j k).const_mul _)
    (Eventually.of_forall fun p ↦ by
      rw [norm_smul, norm_star]
      exact (mul_le_mul_of_nonneg_left (frobenius_norm_mul _ _) (norm_nonneg _)).trans_eq
        (by rw [frobenius_norm_conjTranspose]; ring))
    (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun p ↦ norm_gamma_mul_state_sq_le_row α β γ A B k p)

/-- Integrability of the weighted output term `(star (γ k p)) • (ŷ(p) * x(p)ᴴ)`. -/
theorem integrable_weighted_output_mul_state_conjTranspose (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (k : ιC) (hAdm : IsParamSepAdmissible α β γ y μ A) :
    Integrable (fun p ↦ (star (γ k p)) •
      (paramSepOutput α β γ A B C p * (paramSepState α β A B p)ᴴ)) μ :=
  integrable_gradC_term B k hAdm
    (aestronglyMeasurable_paramSepOutput hAdm.aestronglyMeasurable_alpha
    hAdm.aestronglyMeasurable_beta hAdm.aestronglyMeasurable_gamma A B C)
    (integrable_paramSepOutput_sq B C hAdm)

omit [Fintype ιC] in
/-- Integrability of the weighted target term `(star (γ k p)) • (y(p) * x(p)ᴴ)`. -/
theorem integrable_weighted_target_mul_state_conjTranspose (B : ιB → Matrix r nIn ℂ) (k : ιC)
    (hAdm : IsParamSepAdmissible α β γ y μ A) :
    Integrable (fun p ↦ (star (γ k p)) • (y p * (paramSepState α β A B p)ᴴ)) μ :=
  integrable_gradC_term B k hAdm hAdm.aestronglyMeasurable_y hAdm.integrable_y_sq

/-- Integrability of the `C`-gradient integrand under admissibility. -/
theorem integrable_paramSepGradC (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ) (k : ιC)
    (hAdm : IsParamSepAdmissible α β γ y μ A) : Integrable (fun p ↦ (star (γ k p)) •
      ((paramSepOutput α β γ A B C p - y p) * (paramSepState α β A B p)ᴴ)) μ :=
  ((integrable_weighted_output_mul_state_conjTranspose B C k hAdm).sub
    (integrable_weighted_target_mul_state_conjTranspose B k hAdm)).congr
    (Eventually.of_forall fun _ ↦ by simp [Matrix.sub_mul, smul_sub])

omit [Fintype ιB] in
private theorem integrable_gradB_term (C : ιC → Matrix nOut r ℂ) (j : ιB)
    {z : P → Matrix nOut nIn ℂ} (hAdm : IsParamSepAdmissible α β γ y μ A)
    (hz_m : AEStronglyMeasurable z μ) (hz_i : Integrable (fun p ↦ ‖z p‖ ^ 2) μ) :
    Integrable (fun p ↦ (star (β j p)) • (paramSepDualState α γ A C p * z p)) μ :=
  integrable_matrix_of_prod_L2 (v := fun p ↦ ‖β j p‖ * ‖paramSepDualState α γ A C p‖)
    ((continuous_star.comp_aestronglyMeasurable (hAdm.aestronglyMeasurable_beta j)).smul
      (aestronglyMeasurable_mul
        (aestronglyMeasurable_paramSepDualState hAdm.aestronglyMeasurable_alpha
        hAdm.aestronglyMeasurable_gamma A C) hz_m))
    hz_i ((integrable_finsetSum _ fun k _ ↦ hAdm.integrable_weighted_sq j k).const_mul _)
    (Eventually.of_forall fun p ↦ by
      rw [norm_smul, norm_star]
      exact (mul_le_mul_of_nonneg_left (frobenius_norm_mul _ _) (norm_nonneg _)).trans_eq (by ring))
    (Eventually.of_forall fun _ ↦ le_rfl)
    (Eventually.of_forall fun p ↦ norm_beta_mul_dualState_sq_le_col α β γ A C j p)

/-- Integrability of the weighted output term `(star (β j p)) • (x_d(p) * ŷ(p))`. -/
theorem integrable_weighted_dualState_mul_output (B : ιB → Matrix r nIn ℂ)
    (C : ιC → Matrix nOut r ℂ) (j : ιB) (hAdm : IsParamSepAdmissible α β γ y μ A) :
    Integrable (fun p ↦ (star (β j p)) •
      (paramSepDualState α γ A C p * paramSepOutput α β γ A B C p)) μ :=
  integrable_gradB_term C j hAdm
    (aestronglyMeasurable_paramSepOutput hAdm.aestronglyMeasurable_alpha
    hAdm.aestronglyMeasurable_beta hAdm.aestronglyMeasurable_gamma A B C)
    (integrable_paramSepOutput_sq B C hAdm)

omit [Fintype ιB] in
/-- Integrability of the weighted target term `(star (β j p)) • (x_d(p) * y(p))`. -/
theorem integrable_weighted_dualState_mul_target (C : ιC → Matrix nOut r ℂ) (j : ιB)
    (hAdm : IsParamSepAdmissible α β γ y μ A) :
    Integrable (fun p ↦ (star (β j p)) • (paramSepDualState α γ A C p * y p)) μ :=
  integrable_gradB_term C j hAdm hAdm.aestronglyMeasurable_y hAdm.integrable_y_sq

/-- Integrability of the `B`-gradient integrand under admissibility. -/
theorem integrable_paramSepGradB (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ) (j : ιB)
    (hAdm : IsParamSepAdmissible α β γ y μ A) : Integrable (fun p ↦ (star (β j p)) •
      (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p))) μ :=
  ((integrable_weighted_dualState_mul_output B C j hAdm).sub
    (integrable_weighted_dualState_mul_target C j hAdm)).congr
    (Eventually.of_forall fun _ ↦ by simp [Matrix.mul_sub, smul_sub])

private theorem integrable_gradA_term (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ) (i : ιA)
    {z : P → Matrix nOut nIn ℂ} (hAdm : IsParamSepAdmissible α β γ y μ A)
    (hz_m : AEStronglyMeasurable z μ) (hz_i : Integrable (fun p ↦ ‖z p‖ ^ 2) μ) :
    Integrable (fun p ↦ (star (α i p)) •
      (paramSepDualState α γ A C p * z p * (paramSepState α β A B p)ᴴ)) μ := by
  obtain ⟨M0, hM0⟩ := hAdm.essBound_alpha_inv i
  refine integrable_matrix_of_prod_L2
    (v := fun p ↦ ‖α i p‖ * ‖paramSepDualState α γ A C p‖ * ‖paramSepState α β A B p‖)
    ((continuous_star.comp_aestronglyMeasurable (hAdm.aestronglyMeasurable_alpha i)).smul
      (aestronglyMeasurable_mul
      (aestronglyMeasurable_mul
        (aestronglyMeasurable_paramSepDualState hAdm.aestronglyMeasurable_alpha
        hAdm.aestronglyMeasurable_gamma A C) hz_m)
      (aestronglyMeasurable_conjTranspose
        (aestronglyMeasurable_paramSepState hAdm.aestronglyMeasurable_alpha
        hAdm.aestronglyMeasurable_beta A B))))
    hz_i ((integrable_paramSepWeightedSqSum hAdm).const_mul
      ((max M0 0) ^ 2 * ∑ j, ∑ k, (‖C k‖ * ‖B j‖) ^ 2))
    (Eventually.of_forall fun p ↦ by
      rw [norm_smul, norm_star]
      have h1 : ‖paramSepDualState α γ A C p * z p * (paramSepState α β A B p)ᴴ‖ ≤
          ‖paramSepDualState α γ A C p‖ * ‖z p‖ * ‖paramSepState α β A B p‖ :=
        (frobenius_norm_mul (paramSepDualState α γ A C p * z p)
          (paramSepState α β A B p)ᴴ).trans <| by
            rw [frobenius_norm_conjTranspose]
            exact mul_le_mul_of_nonneg_right (frobenius_norm_mul _ _) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (by ring))
    (Eventually.of_forall fun _ ↦ le_rfl) ?_
  filter_upwards [hM0] with p hp
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (hp.trans (le_max_left M0 0)) 2
  have hnn : 0 ≤ (∑ j, ∑ k, (‖C k‖ * ‖B j‖) ^ 2) * paramSepWeightedSqSum α β γ A p :=
    mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (paramSepWeightedSqSum_nonneg α β γ A p)
  exact (norm_alpha_dualState_state_sq_le α β γ A B C i p).trans <| by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hpow hnn

/-- Integrability of the weighted output term `(star (α i p)) • (x_d(p) * ŷ(p) * x(p)ᴴ)`. -/
theorem integrable_weighted_dualState_mul_output_mul_state_conjTranspose
    (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ) (i : ιA)
    (hAdm : IsParamSepAdmissible α β γ y μ A) :
    Integrable (fun p ↦ (star (α i p)) •
      (paramSepDualState α γ A C p * paramSepOutput α β γ A B C p *
        (paramSepState α β A B p)ᴴ)) μ :=
  integrable_gradA_term B C i hAdm
    (aestronglyMeasurable_paramSepOutput hAdm.aestronglyMeasurable_alpha
    hAdm.aestronglyMeasurable_beta hAdm.aestronglyMeasurable_gamma A B C)
    (integrable_paramSepOutput_sq B C hAdm)

/-- Integrability of the weighted target term `(star (α i p)) • (x_d(p) * y(p) * x(p)ᴴ)`. -/
theorem integrable_weighted_dualState_mul_target_mul_state_conjTranspose
    (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ) (i : ιA)
    (hAdm : IsParamSepAdmissible α β γ y μ A) : Integrable (fun p ↦ (star (α i p)) •
      (paramSepDualState α γ A C p * y p * (paramSepState α β A B p)ᴴ)) μ :=
  integrable_gradA_term B C i hAdm hAdm.aestronglyMeasurable_y hAdm.integrable_y_sq

/-- Integrability of the `A`-gradient integrand under admissibility. -/
theorem integrable_paramSepGradA (B : ιB → Matrix r nIn ℂ) (C : ιC → Matrix nOut r ℂ) (i : ιA)
    (hAdm : IsParamSepAdmissible α β γ y μ A) : Integrable (fun p ↦ (star (α i p)) •
      (paramSepDualState α γ A C p * (paramSepOutput α β γ A B C p - y p) *
        (paramSepState α β A B p)ᴴ)) μ :=
  ((integrable_weighted_dualState_mul_output_mul_state_conjTranspose B C i hAdm).sub
    (integrable_weighted_dualState_mul_target_mul_state_conjTranspose B C i hAdm)).congr
    (Eventually.of_forall fun _ ↦ by simp [Matrix.mul_sub, Matrix.sub_mul, smul_sub])
end Integrability
end Gradients

end Matrix
