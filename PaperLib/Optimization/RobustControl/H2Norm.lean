/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Conic.SProcedure
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Continuous-Time $\mathcal{H}_2$ Norm, Controllability Gramian, and Strict Lyapunov LMIs

For strictly proper continuous-time linear time-invariant (LTI) state-space realizations
`(A, B, C)` over `ℝ`, this module develops the impulse-response matrix, the squared
$\mathcal{H}_2$ norm, its improper Frobenius-norm representation, its exact trace formula via the
infinite-horizon controllability Gramian under Hurwitz stability, converse strict Lyapunov
stability and Loewner domination over the controllability Gramian, exact equivalences with strict
Lyapunov and two-block Schur-complement linear matrix inequalities (LMIs), and explicit two-state
benchmark and sharpness witnesses on `Fin 2`.

## Main declarations

- `Matrix.impulseResponse`, `Matrix.impulseResponse_def`, `Matrix.impulseResponse_zero`,
  `Matrix.impulseResponse_apply`, `Matrix.continuous_impulseResponse`, `Matrix.h2NormSq`,
  `Matrix.h2NormSq_def`, `Matrix.h2NormSq_nonneg`,
  `Matrix.h2NormSq_eq_integral_frobenius_norm_sq`: continuous-time impulse response
  `C * exp (t • A) * B` and squared $\mathcal{H}_2$ norm.
- `Matrix.IsHurwitzStable.integrableOn_trace_impulseResponse_mul_transpose`,
  `Matrix.IsHurwitzStable.integrableOn_frobenius_norm_sq_impulseResponse`,
  `Matrix.IsHurwitzStable.h2NormSq_eq_trace_infiniteControllabilityGramian`,
  `Matrix.IsHurwitzStable.h2NormSq_eq_trace_transpose_mul_infiniteControllabilityGramian`:
  improper integrability and controllability-Gramian trace representations for Hurwitz `A`.
- `Matrix.isHurwitzStable_of_posDef_of_neg_lyapunov_posDef`,
  `Matrix.isHurwitzStable_of_posDef_of_neg_transpose_lyapunov_posDef`,
  `Matrix.isHurwitzStable_of_posDef_of_neg_lyapunov_add_mul_transpose_posDef`,
  `Matrix.posDef_sub_infiniteControllabilityGramian_of_neg_lyapunov_posDef`,
  `Matrix.trace_infiniteControllabilityGramian_le_of_neg_lyapunov_posDef`,
  `Matrix.h2NormSq_le_trace_of_posDef_of_neg_lyapunov_posDef`: converse strict Lyapunov Hurwitz
  stability, strict Gramian domination `P - W_c > 0`, and $\mathcal{H}_2$ trace upper bound.
- `Matrix.h2NormSq_lt_sq_iff_exists_posDef_lyapunov`,
  `Matrix.exists_posDef_lyapunov_iff_exists_posDef_lmi`,
  `Matrix.h2NormSq_lt_sq_iff_exists_posDef_lmi`: strict Lyapunov and block-LMI characterizations
  of `A.IsHurwitzStable ∧ h2NormSq A B C < γ ^ 2` for `γ > 0` without `[Nonempty]` hypotheses.
- `Matrix.h2WitnessA`, `Matrix.h2WitnessB`, `Matrix.h2WitnessC`, `Matrix.h2WitnessGramian`,
  `Matrix.isHurwitzStable_h2WitnessA`, `Matrix.infiniteControllabilityGramian_h2Witness`,
  `Matrix.h2NormSq_h2Witness`, `Matrix.exists_posDef_lmi_h2Witness_of_lt`,
  `Matrix.exists_posDef_lmi_h2Witness_one`, `Matrix.not_exists_posDef_lmi_h2Witness_of_le`,
  `Matrix.not_exists_posDef_lmi_h2Witness_half`: concrete two-state benchmark and sharpness
  witnesses on `Fin 2`.

## References

* Eliot Nychka, Raktim Bhattacharya, *Optimal Sensing Precision for Celestial Navigation Systems
  in Cislunar Space using LPV Framework*, arXiv:2410.02013 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Impulse Response and Squared $\mathcal{H}_2$ Norm -/

section ImpulseResponse

open scoped Matrix.Norms.L2Operator

variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- The continuous-time impulse-response matrix `C * exp (t • A) * B` of a strictly proper
state-space realization `(A, B, C)` at time `t : ℝ`. -/
def impulseResponse (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (t : ℝ) :
    Matrix p m ℝ :=
  C * NormedSpace.exp (t • A) * B

/-- Definitional expansion of `Matrix.impulseResponse`. -/
theorem impulseResponse_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (t : ℝ) :
    impulseResponse A B C t = C * NormedSpace.exp (t • A) * B := by
  rfl

/-- At `t = 0`, the impulse response reduces to `C * B`. -/
@[simp, grind =]
theorem impulseResponse_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    impulseResponse A B C 0 = C * B := by
  simp [impulseResponse_def]

/-- Entrywise evaluation of `Matrix.impulseResponse`. -/
@[simp, grind =]
theorem impulseResponse_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (t : ℝ) (i : p) (j : m) :
    impulseResponse A B C t i j = (C * NormedSpace.exp (t • A) * B) i j := by
  rfl

/-- With zero input matrix `B = 0`, the impulse response vanishes identically. -/
@[simp, grind =]
theorem impulseResponse_zero_right (A : Matrix n n ℝ) (C : Matrix p n ℝ) (t : ℝ) :
    impulseResponse A (0 : Matrix n m ℝ) C t = 0 := by
  simp [impulseResponse_def]

/-- With zero output matrix `C = 0`, the impulse response vanishes identically. -/
@[simp, grind =]
theorem impulseResponse_zero_left (A : Matrix n n ℝ) (B : Matrix n m ℝ) (t : ℝ) :
    impulseResponse A B (0 : Matrix p n ℝ) t = 0 := by
  simp [impulseResponse_def]

/-- Continuity of `t ↦ impulseResponse A B C t` on `ℝ`. -/
theorem continuous_impulseResponse (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    Continuous (impulseResponse A B C) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  exact (continuous_const.matrix_mul hexp).matrix_mul continuous_const

/-- Pointwise Gram factorization of `impulseResponse A B C t * (impulseResponse A B C t)ᵀ`. -/
theorem impulseResponse_mul_transpose [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (t : ℝ) :
    impulseResponse A B C t * (impulseResponse A B C t)ᵀ =
      C * (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)) * Cᵀ := by
  rw [impulseResponse_def, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
    Matrix.transpose_smul]
  simp only [Matrix.mul_assoc]

end ImpulseResponse

section H2NormSq

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- The squared $\mathcal{H}_2$ norm of a strictly proper continuous-time realization `(A, B, C)`,
defined as the improper integral `∫ t in Set.Ici 0, (impulseResponse A B C t *
(impulseResponse A B C t)ᵀ).trace`. -/
def h2NormSq (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), (impulseResponse A B C t * (impulseResponse A B C t)ᵀ).trace

/-- Definitional expansion of `Matrix.h2NormSq`. -/
theorem h2NormSq_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    h2NormSq A B C =
      ∫ t in Set.Ici (0 : ℝ), (impulseResponse A B C t * (impulseResponse A B C t)ᵀ).trace := by
  rfl

/-- With zero input matrix `B = 0`, `Matrix.h2NormSq` vanishes. -/
@[simp, grind =]
theorem h2NormSq_zero_right (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    h2NormSq A (0 : Matrix n m ℝ) C = 0 := by
  simp [h2NormSq_def]

/-- With zero output matrix `C = 0`, `Matrix.h2NormSq` vanishes. -/
@[simp, grind =]
theorem h2NormSq_zero_left (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    h2NormSq A B (0 : Matrix p n ℝ) = 0 := by
  simp [h2NormSq_def]

private lemma trace_mul_transpose_self_nonneg (M : Matrix p m ℝ) :
    0 ≤ (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (M i j)

/-- The squared $\mathcal{H}_2$ norm `h2NormSq A B C` is always nonnegative. -/
theorem h2NormSq_nonneg (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    0 ≤ h2NormSq A B C := by
  rw [h2NormSq_def]
  exact setIntegral_nonneg measurableSet_Ici fun t _ ↦
    trace_mul_transpose_self_nonneg (impulseResponse A B C t)

open scoped Matrix.Norms.Frobenius in
private lemma trace_mul_transpose_self_eq_frobenius_norm_sq (M : Matrix p m ℝ) :
    (M * Mᵀ).trace = ‖M‖ ^ 2 := by
  rw [Matrix.trace_mul_comm, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]

open scoped Matrix.Norms.Frobenius in
/-- Integral representation of `Matrix.h2NormSq` in terms of the squared Frobenius norm of the
impulse response on `[0, ∞)`. -/
theorem h2NormSq_eq_integral_frobenius_norm_sq (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) :
    h2NormSq A B C = ∫ t in Set.Ici (0 : ℝ), ‖impulseResponse A B C t‖ ^ 2 := by
  simp only [h2NormSq_def, trace_mul_transpose_self_eq_frobenius_norm_sq]

end H2NormSq

/-! ### 2. Gramian Trace Identity and Strict Lyapunov Domination -/

section GramianTrace

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

open scoped Matrix.Norms.L2Operator in
private def conjTraceCLM (C : Matrix p n ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (C * X * Cᵀ).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r X ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply] }

/-- If `A` is Hurwitz stable, `t ↦ (impulseResponse A B C t * (impulseResponse A B C t)ᵀ).trace`
is integrable on `[0, ∞)`. -/
theorem IsHurwitzStable.integrableOn_trace_impulseResponse_mul_transpose
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    IntegrableOn (fun t : ℝ ↦ (impulseResponse A B C t * (impulseResponse A B C t)ᵀ).trace)
      (Set.Ici (0 : ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  have hf := hA.integrableOn_exp_smul_mul_exp_smul_transpose (B * Bᵀ)
  open scoped Matrix.Norms.L2Operator in
  have hcomp : IntegrableOn
      (fun t : ℝ ↦ conjTraceCLM C (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)))
      (Set.Ici (0 : ℝ)) :=
    (conjTraceCLM C).integrable_comp hf
  refine hcomp.congr_fun (fun t _ ↦ ?_) measurableSet_Ici
  open scoped Matrix.Norms.L2Operator in
  exact (congrArg Matrix.trace (impulseResponse_mul_transpose A B C t)).symm

open scoped Matrix.Norms.Frobenius in
/-- If `A` is Hurwitz stable, `t ↦ ‖impulseResponse A B C t‖ ^ 2` (in the Frobenius norm) is
integrable on `[0, ∞)`. -/
theorem IsHurwitzStable.integrableOn_frobenius_norm_sq_impulseResponse
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    IntegrableOn (fun t : ℝ ↦ ‖impulseResponse A B C t‖ ^ 2) (Set.Ici (0 : ℝ)) := by
  simpa only [trace_mul_transpose_self_eq_frobenius_norm_sq] using
    hA.integrableOn_trace_impulseResponse_mul_transpose B C

/-- **Controllability-Gramian trace formula for the $\mathcal{H}_2$ norm**: if `A` is Hurwitz
stable, `h2NormSq A B C = (C * infiniteControllabilityGramian A B * Cᵀ).trace`. -/
theorem IsHurwitzStable.h2NormSq_eq_trace_infiniteControllabilityGramian
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    h2NormSq A B C = (C * infiniteControllabilityGramian A B * Cᵀ).trace := by
  open scoped Matrix.Norms.L2Operator in
  have hf := hA.integrableOn_exp_smul_mul_exp_smul_transpose (B * Bᵀ)
  open scoped Matrix.Norms.L2Operator in
  have hcomm := (conjTraceCLM C).integral_comp_comm hf
  rw [h2NormSq_def, infiniteControllabilityGramian_def]
  open scoped Matrix.Norms.L2Operator in
  change (∫ t in Set.Ici (0 : ℝ),
      (impulseResponse A B C t * (impulseResponse A B C t)ᵀ).trace) =
    conjTraceCLM C
      (∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ))
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  exact congrArg Matrix.trace (impulseResponse_mul_transpose A B C t)

/-- Cyclic-trace form of `IsHurwitzStable.h2NormSq_eq_trace_infiniteControllabilityGramian`:
if `A` is Hurwitz stable, `h2NormSq A B C = (Cᵀ * C * infiniteControllabilityGramian A B).trace`. -/
theorem IsHurwitzStable.h2NormSq_eq_trace_transpose_mul_infiniteControllabilityGramian
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) :
    h2NormSq A B C = (Cᵀ * C * infiniteControllabilityGramian A B).trace := by
  rw [hA.h2NormSq_eq_trace_infiniteControllabilityGramian,
    Matrix.trace_mul_comm (C * infiniteControllabilityGramian A B) Cᵀ, Matrix.mul_assoc]

end GramianTrace

section LyapunovDomination

variable {n m p : Type*} [Fintype n]

private lemma re_star_dotProduct_map_real (S : Matrix n n ℝ) (z : n → ℂ) :
    (star z ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ z)).re =
      (fun i ↦ (z i).re) ⬝ᵥ (S *ᵥ fun i ↦ (z i).re) +
        (fun i ↦ (z i).im) ⬝ᵥ (S *ᵥ fun i ↦ (z i).im) := by
  simp only [dotProduct, mulVec, map_apply, Complex.coe_algebraMap, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma posDef_re_star_dotProduct_map_pos {S : Matrix n n ℝ} (hS : S.PosDef)
    {z : n → ℂ} (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ ((S.map (algebraMap ℝ ℂ)) *ᵥ z)).re := by
  rw [re_star_dotProduct_map_real]
  set u : n → ℝ := fun i ↦ (z i).re
  set v : n → ℝ := fun i ↦ (z i).im
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hu_nn : 0 ≤ u ⬝ᵥ (S *ᵥ u) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg u
  have hv_nn : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by simpa using hS.posSemidef.dotProduct_mulVec_nonneg v
  rcases huv with hu | hv
  · exact add_pos_of_pos_of_nonneg (by simpa using hS.dotProduct_mulVec_pos hu) hv_nn
  · exact add_pos_of_nonneg_of_pos hu_nn (by simpa using hS.dotProduct_mulVec_pos hv)

private lemma exists_cholesky_factor_real {R : Matrix n n ℝ} (hR : R.PosDef) :
    ∃ E : Matrix n n ℝ, R = E * Eᵀ := by
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have hRf : (R.submatrix e.symm e.symm).PosSemidef := hR.posSemidef.submatrix e.symm
  obtain ⟨L, -, -, hL⟩ := hRf.exists_isLowerTriangular_mul_transpose_self
  refine ⟨L.submatrix e e, ?_⟩
  have hmul : L.submatrix e e * (L.submatrix e e)ᵀ = (L * Lᵀ).submatrix e e := by
    rw [transpose_submatrix, ← submatrix_mul_equiv L Lᵀ e e e]
  rw [hmul, ← hL]
  ext i j
  simp

section WithDecidableEq

variable [DecidableEq n]

/-- **Strict continuous Lyapunov Hurwitz criterion (controllability/covariance form)**:
if `P.PosDef` and `(-(A * P + P * Aᵀ)).PosDef`, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_posDef_of_neg_lyapunov_posDef {A P : Matrix n n ℝ}
    (hP : P.PosDef) (hLyap : (-(A * P + P * Aᵀ)).PosDef) : A.IsHurwitzStable := by
  suffices hAt : Aᵀ.IsHurwitzStable by simpa using hAt.transpose
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro μ z hz hAtz
  let Aℂ : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  let Pℂ : Matrix n n ℂ := P.map (algebraMap ℝ ℂ)
  have hAt_map : Aᵀ.map (algebraMap ℝ ℂ) = Aℂᴴ := by
    ext i j
    simp [Aℂ]
  rw [hAt_map] at hAtz
  have hp : 0 < (star z ⬝ᵥ (Pℂ *ᵥ z)).re := posDef_re_star_dotProduct_map_pos hP hz
  have hq : 0 < (star z ⬝ᵥ (((-(A * P + P * Aᵀ)).map (algebraMap ℝ ℂ)) *ᵥ z)).re :=
    posDef_re_star_dotProduct_map_pos hLyap hz
  have hmap_neg : (-(A * P + P * Aᵀ)).map (algebraMap ℝ ℂ) = -(Aℂ * Pℂ + Pℂ * Aℂᴴ) := by
    ext i j
    simp [Aℂ, Pℂ, Matrix.mul_apply]
  have h1 : star z ⬝ᵥ ((Pℂ * Aℂᴴ) *ᵥ z) = μ * (star z ⬝ᵥ (Pℂ *ᵥ z)) := by
    rw [← mulVec_mulVec, hAtz, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : star z ⬝ᵥ ((Aℂ * Pℂ) *ᵥ z) = starRingEnd ℂ μ * (star z ⬝ᵥ (Pℂ *ᵥ z)) := by
    have hAconj : Aℂᴴᴴ = Aℂ := conjTranspose_conjTranspose Aℂ
    rw [← hAconj, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star, hAtz,
      star_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def]
  have hident :
      (star z ⬝ᵥ (((-(A * P + P * Aᵀ)).map (algebraMap ℝ ℂ)) *ᵥ z)).re =
        -(2 * μ.re * (star z ⬝ᵥ (Pℂ *ᵥ z)).re) := by
    rw [hmap_neg, neg_mulVec, dotProduct_neg, Complex.neg_re, add_mulVec, dotProduct_add,
      h2, h1, ← add_mul, add_comm (starRingEnd ℂ μ) μ, Complex.add_conj, Complex.re_ofReal_mul]
  rw [hident] at hq
  nlinarith

/-- **Strict continuous Lyapunov Hurwitz criterion (observability/storage form)**:
if `X.PosDef` and `(-(X * A + Aᵀ * X)).PosDef`, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_posDef_of_neg_transpose_lyapunov_posDef {A X : Matrix n n ℝ}
    (hX : X.PosDef) (hLyap : (-(X * A + Aᵀ * X)).PosDef) : A.IsHurwitzStable := by
  have hAt : Aᵀ.IsHurwitzStable :=
    isHurwitzStable_of_posDef_of_neg_lyapunov_posDef hX
      (by rwa [transpose_transpose, add_comm])
  simpa using hAt.transpose

private lemma isControllable_of_det_ne_zero (A E : Matrix n n ℝ) (hE : E.det ≠ 0) :
    A.IsControllable E := by
  rw [Matrix.isControllable_iff_forall_exists_control_zero]
  intro x
  refine ⟨1, fun _ ↦ E⁻¹ *ᵥ x, ?_⟩
  rw [controlTrajectory_succ, controlTrajectory_zero, Matrix.mulVec_zero, zero_add,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hE),
    Matrix.one_mulVec]

section WithInput

variable [Fintype m]

private lemma posSemidef_mul_transpose_self_real {q r : Type*} [Finite q] [Fintype r]
    (M : Matrix q r ℝ) : (M * Mᵀ).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self Mᵀ
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h

/-- If `P.PosDef` and `(-(A * P + P * Aᵀ + B * Bᵀ)).PosDef`, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_posDef_of_neg_lyapunov_add_mul_transpose_posDef
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} (hP : P.PosDef)
    (hLyap : (-(A * P + P * Aᵀ + B * Bᵀ)).PosDef) :
    A.IsHurwitzStable := by
  refine isHurwitzStable_of_posDef_of_neg_lyapunov_posDef hP ?_
  have hdecomp : -(A * P + P * Aᵀ) = -(A * P + P * Aᵀ + B * Bᵀ) + B * Bᵀ := by abel
  rw [hdecomp]
  exact hLyap.add_posSemidef (posSemidef_mul_transpose_self_real B)

/-- **Strict Lyapunov Gramian domination**: if `P.PosDef` and
`(-(A * P + P * Aᵀ + B * Bᵀ)).PosDef`, then `(P - infiniteControllabilityGramian A B).PosDef`. -/
theorem posDef_sub_infiniteControllabilityGramian_of_neg_lyapunov_posDef
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} (hP : P.PosDef)
    (hLyap : (-(A * P + P * Aᵀ + B * Bᵀ)).PosDef) :
    (P - infiniteControllabilityGramian A B).PosDef := by
  have hA : A.IsHurwitzStable :=
    isHurwitzStable_of_posDef_of_neg_lyapunov_add_mul_transpose_posDef hP hLyap
  obtain ⟨E, hE⟩ := exists_cholesky_factor_real hLyap
  have hE_det : E.det ≠ 0 := by
    intro h0
    have hRdet : (-(A * P + P * Aᵀ + B * Bᵀ)).det = 0 := by
      rw [hE, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
    exact hLyap.det_pos.ne' hRdet
  have hdiff_lyap :
      A * (P - infiniteControllabilityGramian A B) +
        (P - infiniteControllabilityGramian A B) * Aᵀ = -(E * Eᵀ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← hE, neg_neg]
    have hW := hA.mul_infiniteControllabilityGramian_add_mul_transpose B
    have hrearr :
        A * P - A * infiniteControllabilityGramian A B +
          (P * Aᵀ - infiniteControllabilityGramian A B * Aᵀ) =
          (A * P + P * Aᵀ) -
            (A * infiniteControllabilityGramian A B +
              infiniteControllabilityGramian A B * Aᵀ) := by
      abel
    rw [hrearr, hW]
    abel
  have hEq : P - infiniteControllabilityGramian A B = infiniteControllabilityGramian A E :=
    hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hdiff_lyap
  rw [hEq]
  exact hA.posDef_infiniteControllabilityGramian (isControllable_of_det_ne_zero A E hE_det)

/-- If `P.PosDef` and `(-(A * P + P * Aᵀ + B * Bᵀ)).PosDef`, then
`(C * infiniteControllabilityGramian A B * Cᵀ).trace ≤ (C * P * Cᵀ).trace`. -/
theorem trace_infiniteControllabilityGramian_le_of_neg_lyapunov_posDef [Fintype p]
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} (C : Matrix p n ℝ) (hP : P.PosDef)
    (hLyap : (-(A * P + P * Aᵀ + B * Bᵀ)).PosDef) :
    (C * infiniteControllabilityGramian A B * Cᵀ).trace ≤ (C * P * Cᵀ).trace := by
  have hsub := posDef_sub_infiniteControllabilityGramian_of_neg_lyapunov_posDef hP hLyap
  have hCsub : (C * (P - infiniteControllabilityGramian A B) * Cᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsub.posSemidef.mul_mul_conjTranspose_same C
  have htr : 0 ≤ (C * (P - infiniteControllabilityGramian A B) * Cᵀ).trace :=
    hCsub.trace_nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at htr
  exact htr

/-- **Strict Lyapunov $\mathcal{H}_2$ upper bound**: if `P.PosDef` and
`(-(A * P + P * Aᵀ + B * Bᵀ)).PosDef`, then `h2NormSq A B C ≤ (C * P * Cᵀ).trace`. -/
theorem h2NormSq_le_trace_of_posDef_of_neg_lyapunov_posDef [Fintype p]
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} (C : Matrix p n ℝ) (hP : P.PosDef)
    (hLyap : (-(A * P + P * Aᵀ + B * Bᵀ)).PosDef) :
    h2NormSq A B C ≤ (C * P * Cᵀ).trace := by
  have hA : A.IsHurwitzStable :=
    isHurwitzStable_of_posDef_of_neg_lyapunov_add_mul_transpose_posDef hP hLyap
  rw [hA.h2NormSq_eq_trace_infiniteControllabilityGramian]
  exact trace_infiniteControllabilityGramian_le_of_neg_lyapunov_posDef C hP hLyap

end WithInput

end WithDecidableEq

end LyapunovDomination

/-! ### 3. Strict Lyapunov and Block-LMI Equivalences -/

section StrictLMIEquivalences

private lemma isSymm_eq_of_posDef_real {q : Type*} {M : Matrix q q ℝ} (hM : M.PosDef) :
    Mᵀ = M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq

private lemma posDef_conjTranspose_mul_mul {q : Type*} [Fintype q]
    {R M : Matrix q q ℝ} (hR : R.PosDef) (hM : Function.Injective M.mulVec) :
    (Mᴴ * R * M).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_conjTranspose_mul_mul M hR.isHermitian)
    fun x hx ↦ ?_
  have hMx : M *ᵥ x ≠ 0 := fun h0 ↦ hx (hM (by rwa [Matrix.mulVec_zero]))
  have hpos := hR.dotProduct_mulVec_pos hMx
  simpa only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose] using hpos

section LyapunovEquiv

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- **Strict Lyapunov characterization of the continuous-time $\mathcal{H}_2$ norm**:
for any `γ > 0`, `A` is Hurwitz stable and `h2NormSq A B C < γ ^ 2` if and only if there exists
`P : Matrix n n ℝ` such that `P.PosDef`, `(-(A * P + P * Aᵀ + B * Bᵀ)).PosDef`, and
`(C * P * Cᵀ).trace < γ ^ 2`. -/
theorem h2NormSq_lt_sq_iff_exists_posDef_lyapunov
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {γ : ℝ} (hγ : 0 < γ) :
    (A.IsHurwitzStable ∧ h2NormSq A B C < γ ^ 2) ↔
      ∃ P : Matrix n n ℝ, P.PosDef ∧ (-(A * P + P * Aᵀ + B * Bᵀ)).PosDef ∧
        (C * P * Cᵀ).trace < γ ^ 2 := by
  constructor
  · rintro ⟨hA, hlt⟩
    let P₀ : Matrix n n ℝ := infiniteControllabilityGramian A (1 : Matrix n n ℝ)
    have hP₀ : P₀.PosDef :=
      hA.posDef_infiniteControllabilityGramian
        (isControllable_of_det_ne_zero A 1 (by simp))
    have hP₀_lyap : A * P₀ + P₀ * Aᵀ = -1 := by
      simpa using hA.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix n n ℝ)
    let W : Matrix n n ℝ := infiniteControllabilityGramian A B
    have hW_psd : W.PosSemidef := posSemidef_infiniteControllabilityGramian A B
    have hW_lyap : A * W + W * Aᵀ = -(B * Bᵀ) :=
      hA.mul_infiniteControllabilityGramian_add_mul_transpose B
    by_cases hp : IsEmpty p
    · refine ⟨P₀ + W, hP₀.add_posSemidef hW_psd, ?_, ?_⟩
      · have hcalc : -(A * (P₀ + W) + (P₀ + W) * Aᵀ + B * Bᵀ) = (1 : Matrix n n ℝ) := by
          rw [Matrix.mul_add, Matrix.add_mul]
          have h1 : A * P₀ + A * W + (P₀ * Aᵀ + W * Aᵀ) + B * Bᵀ =
              (A * P₀ + P₀ * Aᵀ) + (A * W + W * Aᵀ + B * Bᵀ) := by abel
          rw [h1, hP₀_lyap, hW_lyap]
          abel
        rw [hcalc]
        exact PosDef.one
      · have htr0 : (C * (P₀ + W) * Cᵀ).trace = 0 := by simp [Matrix.trace]
        rw [htr0]
        exact sq_pos_of_pos hγ
    · have hCP₀_psd : (C * P₀ * Cᵀ).PosSemidef := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
        exact hP₀.posSemidef.mul_mul_conjTranspose_same C
      have hT₀_nn : 0 ≤ (C * P₀ * Cᵀ).trace := hCP₀_psd.trace_nonneg
      let T₀ : ℝ := (C * P₀ * Cᵀ).trace
      let ε : ℝ := (γ ^ 2 - h2NormSq A B C) / (2 * (T₀ + 1))
      have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by linarith)
      refine ⟨ε • P₀ + W, (hP₀.smul hε).add_posSemidef hW_psd, ?_, ?_⟩
      · have hcalc : -(A * (ε • P₀ + W) + (ε • P₀ + W) * Aᵀ + B * Bᵀ) =
            ε • (1 : Matrix n n ℝ) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
          have h1 : ε • (A * P₀) + A * W + (ε • (P₀ * Aᵀ) + W * Aᵀ) + B * Bᵀ =
              ε • (A * P₀ + P₀ * Aᵀ) + (A * W + W * Aᵀ + B * Bᵀ) := by
            rw [smul_add]
            abel
          rw [h1, hP₀_lyap, hW_lyap, smul_neg, neg_add_cancel, add_zero, neg_neg]
        rw [hcalc]
        exact PosDef.one.smul hε
      · have htr_split :
            (C * (ε • P₀ + W) * Cᵀ).trace = ε * T₀ + h2NormSq A B C := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
            Matrix.trace_smul, smul_eq_mul,
            ← hA.h2NormSq_eq_trace_infiniteControllabilityGramian B C]
        rw [htr_split]
        have hεT : ε * T₀ ≤ ε * (T₀ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hε.le
        have hεT1 : ε * (T₀ + 1) = (γ ^ 2 - h2NormSq A B C) / 2 := by
          dsimp [ε]
          have hne : T₀ + 1 ≠ 0 := by linarith
          field_simp
        linarith
  · rintro ⟨P, hP, hLyap, htr⟩
    exact ⟨isHurwitzStable_of_posDef_of_neg_lyapunov_add_mul_transpose_posDef hP hLyap,
      (h2NormSq_le_trace_of_posDef_of_neg_lyapunov_posDef C hP hLyap).trans_lt htr⟩

end LyapunovEquiv

section BlockLMI

variable {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m] [Fintype p]

/-- Equivalence between the strict Lyapunov inequality and the two-block strict Schur-complement
LMIs in `(X, Q)` with `X = P⁻¹` for `γ > 0`. -/
theorem exists_posDef_lyapunov_iff_exists_posDef_lmi
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {γ : ℝ} (hγ : 0 < γ) :
    (∃ P : Matrix n n ℝ, P.PosDef ∧ (-(A * P + P * Aᵀ + B * Bᵀ)).PosDef ∧
      (C * P * Cᵀ).trace < γ ^ 2) ↔
      ∃ (X : Matrix n n ℝ) (Q : Matrix p p ℝ),
        X.PosDef ∧ Q.PosDef ∧
        (-fromBlocks (X * A + Aᵀ * X) (X * B) (Bᵀ * X) (-1)).PosDef ∧
        (-fromBlocks (-Q) C Cᵀ (-X)).PosDef ∧
        Q.trace < γ ^ 2 := by
  classical
  constructor
  · rintro ⟨P, hP, hLyap, htr⟩
    let _ : Invertible P := hP.isUnit.invertible
    let X : Matrix n n ℝ := P⁻¹
    have hX : X.PosDef := hP.inv
    have hX_symm : Xᵀ = X := isSymm_eq_of_posDef_real hX
    have hXinv : X⁻¹ = P := Matrix.inv_inv_of_invertible P
    have hXP : X * P = 1 := Matrix.inv_mul_of_invertible P
    have hPX : P * X = 1 := Matrix.mul_inv_of_invertible P
    have hXB_tr : (X * B)ᵀ = Bᵀ * X := by rw [Matrix.transpose_mul, hX_symm]
    have hLMI₁ : (-fromBlocks (X * A + Aᵀ * X) (X * B) (Bᵀ * X) (-1)).PosDef := by
      rw [← hXB_tr, neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ PosDef.one]
      have hcong :
          -(X * A + Aᵀ * X + X * B * (1 : Matrix m m ℝ)⁻¹ * (X * B)ᵀ) =
            Xᴴ * (-(A * P + P * Aᵀ + B * Bᵀ)) * X := by
        rw [conjTranspose_eq_transpose_of_trivial, hX_symm, hXB_tr, inv_one,
          Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_inj,
          Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
        have h1 : X * (A * P) * X = X * A := by
          calc X * (A * P) * X
              = (X * A) * (P * X) := by simp only [Matrix.mul_assoc]
            _ = X * A := by rw [hPX, Matrix.mul_one]
        have h2 : X * (P * Aᵀ) * X = Aᵀ * X := by
          rw [← Matrix.mul_assoc X P Aᵀ, hXP, Matrix.one_mul]
        have h3 : X * (B * Bᵀ) * X = X * B * (Bᵀ * X) := by
          simp only [Matrix.mul_assoc]
        rw [h1, h2, h3]
      rw [hcong]
      exact posDef_conjTranspose_mul_mul hLyap hX.mulVec_injective
    have hCPC_psd : (C * P * Cᵀ).PosSemidef := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hP.posSemidef.mul_mul_conjTranspose_same C
    by_cases hp : Fintype.card p = 0
    · have : IsEmpty p := Fintype.card_eq_zero_iff.mp hp
      let Q : Matrix p p ℝ := (1 : Matrix p p ℝ) + C * P * Cᵀ
      refine ⟨X, Q, hX, PosDef.one.add_posSemidef hCPC_psd, hLMI₁, ?_, ?_⟩
      · rw [neg_fromBlocks_posDef_iff_of_posDef₂₂ (-Q) C hX, hXinv]
        have hQeq : -(-Q + C * P * Cᵀ) = (1 : Matrix p p ℝ) := by dsimp [Q]; abel
        rw [hQeq]
        exact PosDef.one
      · have hQtr : Q.trace = 0 := by simp [Matrix.trace]
        rw [hQtr]
        exact sq_pos_of_pos hγ
    · have hcard_pos : 0 < (Fintype.card p : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
      let δ : ℝ := (γ ^ 2 - (C * P * Cᵀ).trace) / (2 * (Fintype.card p : ℝ))
      have hδ : 0 < δ := div_pos (sub_pos.mpr htr) (by positivity)
      let Q : Matrix p p ℝ := δ • (1 : Matrix p p ℝ) + C * P * Cᵀ
      refine ⟨X, Q, hX, (PosDef.one.smul hδ).add_posSemidef hCPC_psd, hLMI₁, ?_, ?_⟩
      · rw [neg_fromBlocks_posDef_iff_of_posDef₂₂ (-Q) C hX, hXinv]
        have hQeq : -(-Q + C * P * Cᵀ) = δ • (1 : Matrix p p ℝ) := by dsimp [Q]; abel
        rw [hQeq]
        exact PosDef.one.smul hδ
      · have hQtr : Q.trace = δ * (Fintype.card p : ℝ) + (C * P * Cᵀ).trace := by
          dsimp [Q]
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
        have hδp : δ * (Fintype.card p : ℝ) = (γ ^ 2 - (C * P * Cᵀ).trace) / 2 := by
          dsimp [δ]
          have hne : (Fintype.card p : ℝ) ≠ 0 := hcard_pos.ne'
          field_simp
        rw [hQtr, hδp]
        linarith
  · rintro ⟨X, Q, hX, _, hLMI₁, hLMI₂, hQtr⟩
    let _ : Invertible X := hX.isUnit.invertible
    let P : Matrix n n ℝ := X⁻¹
    have hP : P.PosDef := hX.inv
    have hX_symm : Xᵀ = X := isSymm_eq_of_posDef_real hX
    have hP_symm : Pᵀ = P := isSymm_eq_of_posDef_real hP
    have hPX : P * X = 1 := Matrix.inv_mul_of_invertible X
    have hXP : X * P = 1 := Matrix.mul_inv_of_invertible X
    have hXB_tr : (X * B)ᵀ = Bᵀ * X := by rw [Matrix.transpose_mul, hX_symm]
    rw [← hXB_tr, neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ PosDef.one] at hLMI₁
    have hLyap : (-(A * P + P * Aᵀ + B * Bᵀ)).PosDef := by
      have hcong :
          -(A * P + P * Aᵀ + B * Bᵀ) =
            Pᴴ * (-(X * A + Aᵀ * X + X * B * (1 : Matrix m m ℝ)⁻¹ * (X * B)ᵀ)) * P := by
        rw [conjTranspose_eq_transpose_of_trivial, hP_symm, hXB_tr, inv_one,
          Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_inj,
          Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
        have h1 : P * (X * A) * P = A * P := by
          rw [← Matrix.mul_assoc P X A, hPX, Matrix.one_mul]
        have h2 : P * (Aᵀ * X) * P = P * Aᵀ := by
          calc P * (Aᵀ * X) * P
              = (P * Aᵀ) * (X * P) := by simp only [Matrix.mul_assoc]
            _ = P * Aᵀ := by rw [hXP, Matrix.mul_one]
        have h3 : P * (X * B * (Bᵀ * X)) * P = B * Bᵀ := by
          calc P * (X * B * (Bᵀ * X)) * P
              = (P * X) * (B * Bᵀ) * (X * P) := by simp only [Matrix.mul_assoc]
            _ = B * Bᵀ := by rw [hPX, hXP, Matrix.one_mul, Matrix.mul_one]
        rw [h1, h2, h3]
      rw [hcong]
      exact posDef_conjTranspose_mul_mul hLMI₁ hP.mulVec_injective
    rw [neg_fromBlocks_posDef_iff_of_posDef₂₂ (-Q) C hX] at hLMI₂
    have hQsub : (Q - C * P * Cᵀ).PosDef := by
      have heq : Q - C * P * Cᵀ = -(-Q + C * X⁻¹ * Cᵀ) := by dsimp [P]; abel
      rwa [heq]
    have htr_le : (C * P * Cᵀ).trace ≤ Q.trace := by
      have hnn := hQsub.posSemidef.trace_nonneg
      rwa [Matrix.trace_sub, sub_nonneg] at hnn
    exact ⟨P, hP, hLyap, htr_le.trans_lt hQtr⟩

end BlockLMI

section H2BlockLMI

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]

/-- **Strict LMI characterization of the continuous-time $\mathcal{H}_2$ norm**:
for any `γ > 0`, `A` is Hurwitz stable and `h2NormSq A B C < γ ^ 2` if and only if there exist
`X : Matrix n n ℝ` and `Q : Matrix p p ℝ` with `X.PosDef`, `Q.PosDef`,
`(-fromBlocks (X * A + Aᵀ * X) (X * B) (Bᵀ * X) (-1)).PosDef`,
`(-fromBlocks (-Q) C Cᵀ (-X)).PosDef`, and `Q.trace < γ ^ 2`. -/
theorem h2NormSq_lt_sq_iff_exists_posDef_lmi
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {γ : ℝ} (hγ : 0 < γ) :
    (A.IsHurwitzStable ∧ h2NormSq A B C < γ ^ 2) ↔
      ∃ (X : Matrix n n ℝ) (Q : Matrix p p ℝ),
        X.PosDef ∧ Q.PosDef ∧
        (-fromBlocks (X * A + Aᵀ * X) (X * B) (Bᵀ * X) (-1)).PosDef ∧
        (-fromBlocks (-Q) C Cᵀ (-X)).PosDef ∧
        Q.trace < γ ^ 2 :=
  (h2NormSq_lt_sq_iff_exists_posDef_lyapunov hγ).trans
    (exists_posDef_lyapunov_iff_exists_posDef_lmi hγ)

end H2BlockLMI

end StrictLMIEquivalences

/-! ### 4. Concrete Two-State Benchmark and Sharpness Witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- Decoupled Hurwitz state matrix `diagonal ![-1, -2]` for the two-state $\mathcal{H}_2$
benchmark. -/
def h2WitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(-1 : ℝ), -2]

/-- Definitional expansion of `Matrix.h2WitnessA`. -/
theorem h2WitnessA_def : h2WitnessA = Matrix.diagonal ![(-1 : ℝ), -2] := by
  rfl

/-- Single-channel input matrix `[[1], [1]]` for the two-state $\mathcal{H}_2$ benchmark. -/
def h2WitnessB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional expansion of `Matrix.h2WitnessB`. -/
theorem h2WitnessB_def : h2WitnessB = Matrix.of fun _ _ ↦ 1 := by
  rfl

/-- Entrywise evaluation of `Matrix.h2WitnessB`. -/
@[simp, grind =]
theorem h2WitnessB_apply (i : Fin 2) (j : Fin 1) : h2WitnessB i j = 1 := by
  rfl

/-- First-coordinate output matrix `[[1, 0]]` for the two-state $\mathcal{H}_2$ benchmark. -/
def h2WitnessC : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional expansion of `Matrix.h2WitnessC`. -/
theorem h2WitnessC_def : h2WitnessC = Matrix.of fun _ j ↦ if j = 0 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.h2WitnessC`. -/
@[simp, grind =]
theorem h2WitnessC_apply (i : Fin 1) (j : Fin 2) :
    h2WitnessC i j = if j = 0 then 1 else 0 := by
  rfl

/-- Explicit infinite-horizon controllability Gramian `[[1/2, 1/3], [1/3, 1/4]]` of
`(h2WitnessA, h2WitnessB)`. -/
def h2WitnessGramian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1 / 2
    | 0, 1 => 1 / 3
    | 1, 0 => 1 / 3
    | 1, 1 => 1 / 4

/-- Definitional expansion of `Matrix.h2WitnessGramian`. -/
theorem h2WitnessGramian_def :
    h2WitnessGramian =
      Matrix.of fun
        | 0, 0 => 1 / 2
        | 0, 1 => 1 / 3
        | 1, 0 => 1 / 3
        | 1, 1 => 1 / 4 := by
  rfl

/-- The benchmark drift matrix `h2WitnessA` is Hurwitz stable. -/
theorem isHurwitzStable_h2WitnessA : h2WitnessA.IsHurwitzStable := by
  rw [h2WitnessA_def, isHurwitzStable_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- Exact computation of the infinite-horizon controllability Gramian for
`(h2WitnessA, h2WitnessB)`. -/
theorem infiniteControllabilityGramian_h2Witness :
    infiniteControllabilityGramian h2WitnessA h2WitnessB = h2WitnessGramian := by
  symm
  refine isHurwitzStable_h2WitnessA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h2WitnessA, h2WitnessB, h2WitnessGramian, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- Exact squared $\mathcal{H}_2$ norm of `(h2WitnessA, h2WitnessB, h2WitnessC)`:
`h2NormSq h2WitnessA h2WitnessB h2WitnessC = 1 / 2`. -/
theorem h2NormSq_h2Witness : h2NormSq h2WitnessA h2WitnessB h2WitnessC = 1 / 2 := by
  rw [isHurwitzStable_h2WitnessA.h2NormSq_eq_trace_infiniteControllabilityGramian,
    infiniteControllabilityGramian_h2Witness]
  simp [h2WitnessGramian, Matrix.trace, Matrix.mul_apply]

/-- For every attenuation bound `γ > 1 / √2`, the strict $\mathcal{H}_2$ block LMI is feasible on
`(h2WitnessA, h2WitnessB, h2WitnessC)`. -/
theorem exists_posDef_lmi_h2Witness_of_lt {γ : ℝ} (hγ : 1 / Real.sqrt 2 < γ) :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ),
      X.PosDef ∧ Q.PosDef ∧
      (-fromBlocks (X * h2WitnessA + h2WitnessAᵀ * X)
        (X * h2WitnessB) (h2WitnessBᵀ * X) (-1)).PosDef ∧
      (-fromBlocks (-Q) h2WitnessC h2WitnessCᵀ (-X)).PosDef ∧
      Q.trace < γ ^ 2 := by
  have hpos_bound : 0 < 1 / Real.sqrt 2 := by positivity
  have hγ_pos : 0 < γ := hpos_bound.trans hγ
  refine (h2NormSq_lt_sq_iff_exists_posDef_lmi hγ_pos).mp ⟨isHurwitzStable_h2WitnessA, ?_⟩
  rw [h2NormSq_h2Witness]
  have hsq : (1 / Real.sqrt 2) ^ 2 < γ ^ 2 := sq_lt_sq' (by linarith) hγ
  have hval : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- Concrete feasibility witness at `γ = 1` for the strict $\mathcal{H}_2$ block LMI on
`(h2WitnessA, h2WitnessB, h2WitnessC)`. -/
theorem exists_posDef_lmi_h2Witness_one :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ),
      X.PosDef ∧ Q.PosDef ∧
      (-fromBlocks (X * h2WitnessA + h2WitnessAᵀ * X)
        (X * h2WitnessB) (h2WitnessBᵀ * X) (-1)).PosDef ∧
      (-fromBlocks (-Q) h2WitnessC h2WitnessCᵀ (-X)).PosDef ∧
      Q.trace < (1 : ℝ) ^ 2 := by
  refine exists_posDef_lmi_h2Witness_of_lt ?_
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact (div_lt_one (by positivity)).mpr h1

/-- For every `γ ∈ (0, 1 / √2]`, the strict $\mathcal{H}_2$ block LMI is infeasible on
`(h2WitnessA, h2WitnessB, h2WitnessC)`. -/
theorem not_exists_posDef_lmi_h2Witness_of_le {γ : ℝ} (hγ₀ : 0 < γ)
    (hγ : γ ≤ 1 / Real.sqrt 2) :
    ¬ ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ),
      X.PosDef ∧ Q.PosDef ∧
      (-fromBlocks (X * h2WitnessA + h2WitnessAᵀ * X)
        (X * h2WitnessB) (h2WitnessBᵀ * X) (-1)).PosDef ∧
      (-fromBlocks (-Q) h2WitnessC h2WitnessCᵀ (-X)).PosDef ∧
      Q.trace < γ ^ 2 := by
  intro hfeas
  have hlt := ((h2NormSq_lt_sq_iff_exists_posDef_lmi hγ₀).mpr hfeas).2
  rw [h2NormSq_h2Witness] at hlt
  have hsq : γ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ hγ₀.le hγ 2
  have hval : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linarith

/-- Concrete sharpness/infeasibility witness at `γ = 1 / 2` for the strict $\mathcal{H}_2$ block
LMI on `(h2WitnessA, h2WitnessB, h2WitnessC)`. -/
theorem not_exists_posDef_lmi_h2Witness_half :
    ¬ ∃ (X : Matrix (Fin 2) (Fin 2) ℝ) (Q : Matrix (Fin 1) (Fin 1) ℝ),
      X.PosDef ∧ Q.PosDef ∧
      (-fromBlocks (X * h2WitnessA + h2WitnessAᵀ * X)
        (X * h2WitnessB) (h2WitnessBᵀ * X) (-1)).PosDef ∧
      (-fromBlocks (-Q) h2WitnessC h2WitnessCᵀ (-X)).PosDef ∧
      Q.trace < (1 / 2 : ℝ) ^ 2 := by
  refine not_exists_posDef_lmi_h2Witness_of_le (by norm_num) ?_
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact one_div_le_one_div_of_le (by positivity) hsqrt

end FinTwoWitnesses

end Matrix
