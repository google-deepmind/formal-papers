/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The Förstner–Moonen Metric on Positive Definite Matrices

For finite-dimensional positive definite matrices $A, B$ over an `RCLike` scalar field `𝕜`, this
module develops the Förstner–Moonen Riemannian (affine-invariant) metric
$$d_{\mathrm{F}}(A, B) = \sqrt{\mathrm{Re}\,\mathrm{Tr}\!\left(
\bigl(\log(A^{-1/2} B A^{-1/2})\bigr)^2\right)}$$
via the congruence middle `Matrix.forstnerMiddle A B = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹`, the
squared Förstner distance `Matrix.forstnerDistSq`, and the Förstner distance
`Matrix.forstnerDist`.

## Main declarations

- **Definitions and basic properties**: `Matrix.forstnerMiddle`, `Matrix.forstnerMiddle_def`,
  `Matrix.forstnerMiddle_one_left`, `Matrix.forstnerMiddle_one_right`,
  `Matrix.forstnerMiddle_self`, `Matrix.forstnerMiddle_eq_one_iff`,
  `Matrix.isHermitian_forstnerMiddle`, `Matrix.posSemidef_forstnerMiddle`,
  `Matrix.posDef_forstnerMiddle`, `Matrix.forstnerMiddle_inv`,
  `Matrix.forstnerDistSq`, `Matrix.forstnerDistSq_def`, `Matrix.forstnerDistSq_nonneg`,
  `Matrix.forstnerDistSq_self`, `Matrix.forstnerDistSq_one_one`, `Matrix.forstnerDistSq_one_left`,
  `Matrix.forstnerDistSq_one_right`, `Matrix.forstnerDist`, `Matrix.forstnerDist_def`,
  `Matrix.forstnerDist_nonneg`, `Matrix.forstnerDist_sq`, `Matrix.forstnerDist_self`,
  `Matrix.forstnerDist_one_one`.
- **Spectral characterization, separation, and invariances**:
  `Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues`,
  `Matrix.forstnerDistSq_eq_sum_sq_log_eigenvalues₀`,
  `Matrix.forstnerDistSq_eq_zero_iff`, `Matrix.forstnerDist_eq_zero_iff`,
  `Matrix.forstnerDistSq_eq_sum_sq_log_of_isPencilEigenbasis`,
  `Matrix.forstnerDistSq_eq_sum_sq_log_of_isPencilEigenbasis_comm`,
  `Matrix.forstnerDistSq_comm`, `Matrix.forstnerDist_comm`,
  `Matrix.forstnerDistSq_inv`, `Matrix.forstnerDist_inv`,
  `Matrix.forstnerDistSq_conj_of_isUnit`, `Matrix.forstnerDist_conj_of_isUnit`,
  `Matrix.forstnerDistSq_smul_smul`, `Matrix.forstnerDist_smul_smul`.
- **Trace upper bounds for KL and posterior error analysis**:
  `Matrix.forstnerDistSq_le_re_trace_inv_mul_add`,
  `Matrix.forstnerDistSq_le_re_trace_sub_mul_inv_sub`,
  `Matrix.forstnerDistSq_le_re_trace_sub_mul_inv_sub_comm`.
- **Concrete `Fin 2` witnesses**:
  `Matrix.exists_forstnerDist_pos_fin_two`,
  `Matrix.exists_forstnerDist_pencil_separation_fin_two`,
  `Matrix.exists_forstnerDist_posSemidef_boundary_fin_two`.

## References

* Haibo Li, *Data-informed posterior approximation for Bayesian linear inverse problems*,
  arXiv:2605.20770 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder MatrixOrder

namespace Matrix

open PaperLib.Matrix (IsPencilEigenbasis isPencilEigenbasis_iff)

/-! ### Private Algebraic and Scalar Helpers -/

section Helpers

private lemma sq_log_le_add_inv_sub_two {t : ℝ} (ht : 0 < t) :
    (Real.log t) ^ 2 ≤ t + t⁻¹ - 2 := by
  let f : ℝ → ℝ := fun x ↦ Real.exp x - Real.exp (-x) - 2 * x
  have hderiv : ∀ x : ℝ, HasDerivAt f (Real.exp x + Real.exp (-x) - 2) x := fun x ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
      (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have h3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1; ring
  have hnonneg : ∀ x : ℝ, 0 ≤ Real.exp x + Real.exp (-x) - 2 := fun x ↦ by
    have hexp : Real.exp x + Real.exp (-x) - 2 =
        (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
      have hpos : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add, add_halves]
      have hneg : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
        rw [← Real.exp_add]; ring_nf
      have hmid : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination -hpos - hneg + 2 * hmid
    rw [hexp]; exact sq_nonneg _
  have hmono : Monotone f :=
    monotone_of_deriv_nonneg (fun x ↦ (hderiv x).differentiableAt) fun x ↦ by
      rw [(hderiv x).deriv]; exact hnonneg x
  set x : ℝ := Real.log t / 2
  have hsq : (2 * x) ^ 2 ≤ (Real.exp x - Real.exp (-x)) ^ 2 := by
    rcases le_total 0 x with hx | hx
    · have hf0 : f 0 ≤ f x := hmono hx
      have hle : 2 * x ≤ Real.exp x - Real.exp (-x) := by
        simp only [f, Real.exp_zero, neg_zero, sub_self, mul_zero] at hf0; linarith
      exact sq_le_sq' (by linarith) hle
    · have hfx : f x ≤ f 0 := hmono hx
      have hle : Real.exp x - Real.exp (-x) ≤ 2 * x := by
        simp only [f, Real.exp_zero, neg_zero, sub_self, mul_zero] at hfx; linarith
      have hsq_neg : (-(2 * x)) ^ 2 ≤ (-(Real.exp x - Real.exp (-x))) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      simpa only [neg_sq] using hsq_neg
  have hrhs : (Real.exp x - Real.exp (-x)) ^ 2 = t + t⁻¹ - 2 := by
    have hx1 : Real.exp x * Real.exp x = t := by
      rw [← Real.exp_add]; simp only [x, add_halves, Real.exp_log ht]
    have hx2 : Real.exp (-x) * Real.exp (-x) = t⁻¹ := by
      rw [← Real.exp_add, show -x + -x = -Real.log t by simp only [x]; ring,
        Real.exp_neg, Real.exp_log ht]
    have hx3 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination hx1 + hx2 - 2 * hx3
  simpa only [x, show 2 * (Real.log t / 2) = Real.log t by ring, hrhs] using hsq

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma isHermitian_inv_cfcSqrt (A : Matrix ι ι 𝕜) : ((CFC.sqrt A)⁻¹).IsHermitian := by
  have hsq : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  rw [IsHermitian, conjTranspose_nonsing_inv, hsq.eq]

private lemma isUnit_inv_cfcSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    IsUnit ((CFC.sqrt A)⁻¹ : Matrix ι ι 𝕜) :=
  Matrix.isUnit_nonsing_inv_iff.mpr (hA.isStrictlyPositive.isUnit_cfcSqrt A)

private lemma cfcSqrt_mul_inv_cfcSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma inv_cfcSqrt_mul_cfcSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma inv_cfcSqrt_mul_inv_cfcSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc
    A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹)
      = CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹ := by
          nth_rw 1 [← hsq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [cfcSqrt_mul_inv_cfcSqrt hA, Matrix.mul_one, cfcSqrt_mul_inv_cfcSqrt hA]

private lemma posDef_inv_eq_cfc {M : Matrix ι ι 𝕜} (hM : M.PosDef) :
    M⁻¹ = cfc (fun t : ℝ ↦ t⁻¹) M := by
  have hinv := cfc_inv (fun t : ℝ ↦ t) M
    (fun t ht ↦ (hM.isStrictlyPositive.spectrum_pos ht).ne')
    continuousOn_id hM.isHermitian.isSelfAdjoint
  rw [cfc_id' ℝ M hM.isHermitian.isSelfAdjoint, ← Matrix.nonsing_inv_eq_ringInverse] at hinv
  exact hinv.symm

private lemma cfc_sq_log_inv_eq {M : Matrix ι ι 𝕜} (hM : M.PosDef) :
    cfc (fun t : ℝ ↦ (Real.log t) ^ 2) M⁻¹ = cfc (fun t : ℝ ↦ (Real.log t) ^ 2) M := by
  rw [posDef_inv_eq_cfc hM, ← cfc_comp' (fun t : ℝ ↦ (Real.log t) ^ 2) (fun t : ℝ ↦ t⁻¹) M
    ((M.finite_real_spectrum.image _).continuousOn _)
    (M.finite_real_spectrum.continuousOn _) hM.isHermitian.isSelfAdjoint]
  refine cfc_congr fun t _ ↦ ?_
  rw [Real.log_inv, neg_sq]

private lemma sum_map_eigenvalues_eq {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {d : ι → ℝ}
    (hchar : A.charpoly = (diagonal d).charpoly) (f : ℝ → ℝ) :
    ∑ i : ι, f (hA.eigenvalues i) = ∑ i : ι, f (d i) := by
  have hroots : Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map d Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues
    have h2 : (diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
      rw [charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
    simp only [RCLike.ofReal_real_eq_id, Function.comp_apply, id_eq] at h1
    rw [← h1, hchar, h2]
  change (Multiset.map (f ∘ hA.eigenvalues) Finset.univ.val).sum =
    (Multiset.map (f ∘ d) Finset.univ.val).sum
  rw [← Multiset.map_map f, ← Multiset.map_map f, hroots]

end Helpers

/-! ### 1. Congruence Middle and Förstner Distance Definitions -/

section BasicDefs

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The congruence middle `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` used to form the
Förstner–Moonen Riemannian distance between positive definite matrices `A` and `B`. -/
def forstnerMiddle (A B : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 :=
  (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹

/-- Definitional unfolding of `Matrix.forstnerMiddle`. -/
lemma forstnerMiddle_def (A B : Matrix ι ι 𝕜) :
    forstnerMiddle A B = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := rfl

/-- At `A = 1`, `forstnerMiddle 1 B = B`. -/
@[simp, grind =]
theorem forstnerMiddle_one_left (B : Matrix ι ι 𝕜) : forstnerMiddle (1 : Matrix ι ι 𝕜) B = B := by
  simp only [forstnerMiddle_def, CFC.sqrt_one, inv_one, Matrix.one_mul, Matrix.mul_one]

/-- At `B = 1` with `A` positive definite, `forstnerMiddle A 1 = A⁻¹`. -/
theorem forstnerMiddle_one_right {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    forstnerMiddle A 1 = A⁻¹ := by
  rw [forstnerMiddle_def, Matrix.mul_one, inv_cfcSqrt_mul_inv_cfcSqrt hA]

/-- For positive definite `A`, `forstnerMiddle A A = 1`. -/
theorem forstnerMiddle_self {A : Matrix ι ι 𝕜} (hA : A.PosDef) : forstnerMiddle A A = 1 := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc
    forstnerMiddle A A = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
      rw [forstnerMiddle_def]; nth_rw 2 [← hsq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [inv_cfcSqrt_mul_cfcSqrt hA, cfcSqrt_mul_inv_cfcSqrt hA, Matrix.mul_one]

/-- If `B` is Hermitian, then `forstnerMiddle A B` is Hermitian. -/
theorem isHermitian_forstnerMiddle (A : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    (forstnerMiddle A B).IsHermitian := by
  rw [forstnerMiddle_def]
  simpa only [(isHermitian_inv_cfcSqrt A).eq] using
    isHermitian_conjTranspose_mul_mul (CFC.sqrt A)⁻¹ hB

/-- If `B` is positive semidefinite, then `forstnerMiddle A B` is positive semidefinite. -/
theorem posSemidef_forstnerMiddle (A : Matrix ι ι 𝕜) {B : Matrix ι ι 𝕜} (hB : B.PosSemidef) :
    (forstnerMiddle A B).PosSemidef := by
  rw [forstnerMiddle_def]
  simpa only [(isHermitian_inv_cfcSqrt A).eq] using hB.conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹

/-- If `A` and `B` are positive definite, then `forstnerMiddle A B` is positive definite. -/
theorem posDef_forstnerMiddle {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (forstnerMiddle A B).PosDef := by
  rw [forstnerMiddle_def]
  have hstar : star ((CFC.sqrt A)⁻¹ : Matrix ι ι 𝕜) = (CFC.sqrt A)⁻¹ := by
    rw [star_eq_conjTranspose, (isHermitian_inv_cfcSqrt A).eq]
  nth_rewrite 1 [← hstar]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (isUnit_inv_cfcSqrt hA)).mpr hB

/-- For positive definite `A`, `forstnerMiddle A B = 1 ↔ A = B`. -/
theorem forstnerMiddle_eq_one_iff {A B : Matrix ι ι 𝕜} (hA : A.PosDef) :
    forstnerMiddle A B = 1 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ forstnerMiddle_self hA⟩
  have hmul := congrArg (fun M ↦ CFC.sqrt A * M * CFC.sqrt A) h
  rw [Matrix.mul_one, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, forstnerMiddle_def] at hmul
  have hlhs : CFC.sqrt A * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A = B := by
    calc
      CFC.sqrt A * ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A
        = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * B * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
            simp only [Matrix.mul_assoc]
      _ = B := by
            rw [cfcSqrt_mul_inv_cfcSqrt hA, inv_cfcSqrt_mul_cfcSqrt hA, Matrix.one_mul,
              Matrix.mul_one]
  exact hmul.symm.trans hlhs

/-- Inversion identity for the congruence middle:
`forstnerMiddle A⁻¹ B⁻¹ = (forstnerMiddle A B)⁻¹` for positive definite `A` and `B`. -/
theorem forstnerMiddle_inv {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    forstnerMiddle A⁻¹ B⁻¹ = (forstnerMiddle A B)⁻¹ := by
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hsqrt_inv : (CFC.sqrt A⁻¹)⁻¹ = CFC.sqrt A := by
    rw [← hA.posSemidef.inv_sqrt]
    exact Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))
  rw [forstnerMiddle_def, hsqrt_inv]
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [forstnerMiddle_def]
  calc
    ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * (CFC.sqrt A * B⁻¹ * CFC.sqrt A)
      = (CFC.sqrt A)⁻¹ * (B * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * B⁻¹) * CFC.sqrt A := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [inv_cfcSqrt_mul_cfcSqrt hA, Matrix.mul_one, Matrix.mul_nonsing_inv B hB_det,
            Matrix.mul_one, inv_cfcSqrt_mul_cfcSqrt hA]

/-- The squared Förstner–Moonen distance
`RCLike.re (cfc (fun t : ℝ ↦ (Real.log t) ^ 2) (forstnerMiddle A B)).trace`
between matrices `A` and `B`. -/
def forstnerDistSq (A B : Matrix ι ι 𝕜) : ℝ :=
  RCLike.re (cfc (fun t : ℝ ↦ (Real.log t) ^ 2) (forstnerMiddle A B)).trace

/-- Definitional unfolding of `Matrix.forstnerDistSq`. -/
lemma forstnerDistSq_def (A B : Matrix ι ι 𝕜) :
    forstnerDistSq A B =
      RCLike.re (cfc (fun t : ℝ ↦ (Real.log t) ^ 2) (forstnerMiddle A B)).trace := rfl

/-- Nonnegativity of `Matrix.forstnerDistSq` for all square matrices `A, B`. -/
theorem forstnerDistSq_nonneg (A B : Matrix ι ι 𝕜) : 0 ≤ forstnerDistSq A B := by
  rw [forstnerDistSq_def]
  by_cases hM : (forstnerMiddle A B).IsHermitian
  · rw [hM.trace_cfc, map_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [RCLike.ofReal_re]
    exact sq_nonneg _
  · have hM' : ¬ IsSelfAdjoint (forstnerMiddle A B) := by
      rwa [← Matrix.isHermitian_iff_isSelfAdjoint]
    rw [cfc_apply_of_not_predicate _ hM', trace_zero, map_zero]

/-- For positive definite `A`, `forstnerDistSq A A = 0`. -/
theorem forstnerDistSq_self {A : Matrix ι ι 𝕜} (hA : A.PosDef) : forstnerDistSq A A = 0 := by
  rw [forstnerDistSq_def, forstnerMiddle_self hA, cfc_apply_one, Real.log_one,
    zero_pow two_ne_zero, map_zero, trace_zero, map_zero]

/-- At `1`, `forstnerDistSq 1 1 = 0`. -/
@[simp, grind =]
theorem forstnerDistSq_one_one : forstnerDistSq (1 : Matrix ι ι 𝕜) 1 = 0 :=
  forstnerDistSq_self PosDef.one

/-- Left identity specialization `forstnerDistSq 1 B`. -/
theorem forstnerDistSq_one_left (B : Matrix ι ι 𝕜) :
    forstnerDistSq (1 : Matrix ι ι 𝕜) B =
      RCLike.re (cfc (fun t : ℝ ↦ (Real.log t) ^ 2) B).trace := by
  rw [forstnerDistSq_def, forstnerMiddle_one_left]

/-- Right identity specialization `forstnerDistSq A 1` for positive definite `A`. -/
theorem forstnerDistSq_one_right {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    forstnerDistSq A (1 : Matrix ι ι 𝕜) =
      RCLike.re (cfc (fun t : ℝ ↦ (Real.log t) ^ 2) A).trace := by
  rw [forstnerDistSq_def, forstnerMiddle_one_right hA, cfc_sq_log_inv_eq hA]

/-- The Förstner–Moonen Riemannian distance `Real.sqrt (forstnerDistSq A B)` between matrices `A`
and `B`. -/
def forstnerDist (A B : Matrix ι ι 𝕜) : ℝ := Real.sqrt (forstnerDistSq A B)

/-- Definitional unfolding of `Matrix.forstnerDist`. -/
lemma forstnerDist_def (A B : Matrix ι ι 𝕜) :
    forstnerDist A B = Real.sqrt (forstnerDistSq A B) := rfl

/-- Nonnegativity of `Matrix.forstnerDist`. -/
theorem forstnerDist_nonneg (A B : Matrix ι ι 𝕜) : 0 ≤ forstnerDist A B :=
  Real.sqrt_nonneg _

/-- Squaring `Matrix.forstnerDist` recovers `Matrix.forstnerDistSq`. -/
@[simp]
theorem forstnerDist_sq (A B : Matrix ι ι 𝕜) : (forstnerDist A B) ^ 2 = forstnerDistSq A B :=
  Real.sq_sqrt (forstnerDistSq_nonneg A B)

/-- For positive definite `A`, `forstnerDist A A = 0`. -/
theorem forstnerDist_self {A : Matrix ι ι 𝕜} (hA : A.PosDef) : forstnerDist A A = 0 := by
  rw [forstnerDist_def, forstnerDistSq_self hA, Real.sqrt_zero]

/-- At `1`, `forstnerDist 1 1 = 0`. -/
@[simp, grind =]
theorem forstnerDist_one_one : forstnerDist (1 : Matrix ι ι 𝕜) 1 = 0 :=
  forstnerDist_self PosDef.one

end BasicDefs

/-! ### 2. Spectral Characterization, Separation, and Geometric Invariances -/

section SpectralAndInvariance

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Spectral formula for `forstnerDistSq`** in terms of `eigenvalues` of `forstnerMiddle A B`. -/
theorem forstnerDistSq_eq_sum_sq_log_eigenvalues {A B : Matrix ι ι 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDistSq A B =
      ∑ i : ι, (Real.log ((posDef_forstnerMiddle hA hB).isHermitian.eigenvalues i)) ^ 2 := by
  rw [forstnerDistSq_def, (posDef_forstnerMiddle hA hB).isHermitian.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re]

/-- **Sorted spectral formula for `forstnerDistSq`** in terms of `eigenvalues₀` of
`forstnerMiddle A B`. -/
theorem forstnerDistSq_eq_sum_sq_log_eigenvalues₀ {A B : Matrix ι ι 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDistSq A B =
      ∑ i : Fin (Fintype.card ι),
        (Real.log ((posDef_forstnerMiddle hA hB).isHermitian.eigenvalues₀ i)) ^ 2 := by
  rw [forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
  rw [(posDef_forstnerMiddle hA hB).isHermitian.eigenvalues_apply_equivOfCardEq]

/-- **Zero-separation for `forstnerDistSq`**: for positive definite `A, B`,
`forstnerDistSq A B = 0 ↔ A = B`. -/
theorem forstnerDistSq_eq_zero_iff {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDistSq A B = 0 ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ forstnerDistSq_self hA⟩
  rw [forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
  have heig : ∀ i : ι, (posDef_forstnerMiddle hA hB).isHermitian.eigenvalues i = 1 := fun i ↦ by
    have hsq := h i (Finset.mem_univ i)
    have hlog : Real.log ((posDef_forstnerMiddle hA hB).isHermitian.eigenvalues i) = 0 :=
      sq_eq_zero_iff.mp hsq
    have hpos : 0 < (posDef_forstnerMiddle hA hB).isHermitian.eigenvalues i :=
      (posDef_forstnerMiddle hA hB).eigenvalues_pos i
    exact ((Real.log_eq_zero.mp hlog).resolve_left hpos.ne').resolve_right (by linarith)
  have hmid : forstnerMiddle A B = 1 := by
    have hspec := (posDef_forstnerMiddle hA hB).isHermitian.spectral_theorem
    have hdiag :
        diagonal (RCLike.ofReal ∘ (posDef_forstnerMiddle hA hB).isHermitian.eigenvalues) =
          (1 : Matrix ι ι 𝕜) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [heig i]
      · simp [hij]
    rw [hdiag, map_one] at hspec
    exact hspec
  exact (forstnerMiddle_eq_one_iff hA).mp hmid

/-- **Zero-separation for `forstnerDist`**: for positive definite `A, B`,
`forstnerDist A B = 0 ↔ A = B`. -/
theorem forstnerDist_eq_zero_iff {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDist A B = 0 ↔ A = B := by
  rw [forstnerDist_def, Real.sqrt_eq_zero (forstnerDistSq_nonneg A B)]
  exact forstnerDistSq_eq_zero_iff hA hB

/-- **Symmetry of `forstnerDistSq`**: for positive definite `A, B`,
`forstnerDistSq A B = forstnerDistSq B A`. -/
theorem forstnerDistSq_comm {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDistSq A B = forstnerDistSq B A := by
  let M : Matrix ι ι 𝕜 := (CFC.sqrt A)⁻¹ * CFC.sqrt B
  have hB_herm : (CFC.sqrt B).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hM_conj : Mᴴ = CFC.sqrt B * (CFC.sqrt A)⁻¹ := by
    simp only [M, conjTranspose_mul, (isHermitian_inv_cfcSqrt A).eq, hB_herm.eq]
  have hMM : M * Mᴴ = forstnerMiddle A B := by
    rw [hM_conj, forstnerMiddle_def]
    calc
      ((CFC.sqrt A)⁻¹ * CFC.sqrt B) * (CFC.sqrt B * (CFC.sqrt A)⁻¹)
        = (CFC.sqrt A)⁻¹ * (CFC.sqrt B * CFC.sqrt B) * (CFC.sqrt A)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg]
  have hMM' : Mᴴ * M = (forstnerMiddle B A)⁻¹ := by
    have hMM'_eq : Mᴴ * M = CFC.sqrt B * A⁻¹ * CFC.sqrt B := by
      rw [hM_conj]
      calc
        (CFC.sqrt B * (CFC.sqrt A)⁻¹) * ((CFC.sqrt A)⁻¹ * CFC.sqrt B)
          = CFC.sqrt B * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) * CFC.sqrt B := by
              simp only [Matrix.mul_assoc]
        _ = CFC.sqrt B * A⁻¹ * CFC.sqrt B := by
              rw [inv_cfcSqrt_mul_inv_cfcSqrt hA]
    rw [hMM'_eq]
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [forstnerMiddle_def]
    calc
      ((CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹) * (CFC.sqrt B * A⁻¹ * CFC.sqrt B)
        = (CFC.sqrt B)⁻¹ * (A * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * A⁻¹) * CFC.sqrt B := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [inv_cfcSqrt_mul_cfcSqrt hB, Matrix.mul_one,
              Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
              Matrix.mul_one, inv_cfcSqrt_mul_cfcSqrt hB]
  have hchar :
      (forstnerMiddle A B).charpoly =
        Polynomial.X ^ 0 * (forstnerMiddle B A)⁻¹.charpoly := by
    rw [pow_zero, one_mul, ← hMM, ← hMM', charpoly_mul_comm]
  rw [forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB,
    (posDef_forstnerMiddle hA hB).isHermitian.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul
      (posDef_forstnerMiddle hB hA).inv.isHermitian hchar (fun t : ℝ ↦ (Real.log t) ^ 2),
    zero_smul, zero_add]
  rw [forstnerDistSq_def, ← cfc_sq_log_inv_eq (posDef_forstnerMiddle hB hA),
    (posDef_forstnerMiddle hB hA).inv.isHermitian.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re]

/-- **Symmetry of `forstnerDist`**: for positive definite `A, B`,
`forstnerDist A B = forstnerDist B A`. -/
theorem forstnerDist_comm {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDist A B = forstnerDist B A := by
  rw [forstnerDist_def, forstnerDist_def, forstnerDistSq_comm hA hB]

/-- **Inversion invariance of `forstnerDistSq`**: for positive definite `A, B`,
`forstnerDistSq A⁻¹ B⁻¹ = forstnerDistSq A B`. -/
theorem forstnerDistSq_inv {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDistSq A⁻¹ B⁻¹ = forstnerDistSq A B := by
  rw [forstnerDistSq_def, forstnerMiddle_inv hA hB,
    cfc_sq_log_inv_eq (posDef_forstnerMiddle hA hB), ← forstnerDistSq_def]

/-- **Inversion invariance of `forstnerDist`**: for positive definite `A, B`,
`forstnerDist A⁻¹ B⁻¹ = forstnerDist A B`. -/
theorem forstnerDist_inv {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDist A⁻¹ B⁻¹ = forstnerDist A B := by
  rw [forstnerDist_def, forstnerDist_def, forstnerDistSq_inv hA hB]

/-- **Affine congruence invariance of `forstnerDistSq`**: for positive definite `A, B` and
invertible `N`, `forstnerDistSq (N * A * Nᴴ) (N * B * Nᴴ) = forstnerDistSq A B`. -/
theorem forstnerDistSq_conj_of_isUnit {A B N : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hN : IsUnit N) :
    forstnerDistSq (N * A * Nᴴ) (N * B * Nᴴ) = forstnerDistSq A B := by
  let A' : Matrix ι ι 𝕜 := N * A * Nᴴ
  let B' : Matrix ι ι 𝕜 := N * B * Nᴴ
  have hA' : A'.PosDef := by
    simpa only [A', star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hN).mpr hA
  have hB' : B'.PosDef := by
    simpa only [B', star_eq_conjTranspose] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hN).mpr hB
  let U : Matrix ι ι 𝕜 := (CFC.sqrt A')⁻¹ * N * CFC.sqrt A
  have hA_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hU_conj : Uᴴ = CFC.sqrt A * Nᴴ * (CFC.sqrt A')⁻¹ := by
    simp only [U, conjTranspose_mul, hA_herm.eq, (isHermitian_inv_cfcSqrt A').eq,
      Matrix.mul_assoc]
  have hUU : U * Uᴴ = 1 := by
    rw [hU_conj]
    calc
      ((CFC.sqrt A')⁻¹ * N * CFC.sqrt A) * (CFC.sqrt A * Nᴴ * (CFC.sqrt A')⁻¹)
        = (CFC.sqrt A')⁻¹ * (N * (CFC.sqrt A * CFC.sqrt A) * Nᴴ) * (CFC.sqrt A')⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = forstnerMiddle A' A' := by
            rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]; rfl
      _ = 1 := forstnerMiddle_self hA'
  have hU_mem : U ∈ unitaryGroup ι 𝕜 :=
    mem_unitaryGroup_iff.mpr (by simpa only [star_eq_conjTranspose] using hUU)
  have hU'U : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU_mem
  have hconj : forstnerMiddle A' B' = U * forstnerMiddle A B * Uᴴ := by
    rw [hU_conj]
    calc
      forstnerMiddle A' B'
        = (CFC.sqrt A')⁻¹ * N * (1 * B * 1) * Nᴴ * (CFC.sqrt A')⁻¹ := by
            rw [Matrix.one_mul, Matrix.mul_one]
            simp only [forstnerMiddle_def, B', Matrix.mul_assoc]
      _ = (CFC.sqrt A')⁻¹ * N * ((CFC.sqrt A * (CFC.sqrt A)⁻¹) * B *
            ((CFC.sqrt A)⁻¹ * CFC.sqrt A)) * Nᴴ * (CFC.sqrt A')⁻¹ := by
            rw [cfcSqrt_mul_inv_cfcSqrt hA, inv_cfcSqrt_mul_cfcSqrt hA]
      _ = U * forstnerMiddle A B * (CFC.sqrt A * Nᴴ * (CFC.sqrt A')⁻¹) := by
            simp only [U, forstnerMiddle_def, Matrix.mul_assoc]
  have hchar :
      (forstnerMiddle A' B').charpoly =
        Polynomial.X ^ 0 * (forstnerMiddle A B).charpoly := by
    rw [pow_zero, one_mul, hconj, charpoly_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul]
  rw [forstnerDistSq_eq_sum_sq_log_eigenvalues hA' hB',
    forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB,
    (posDef_forstnerMiddle hA' hB').isHermitian.sum_comp_eigenvalues_of_charpoly_eq_X_pow_mul
      (posDef_forstnerMiddle hA hB).isHermitian hchar (fun t : ℝ ↦ (Real.log t) ^ 2),
    zero_smul, zero_add]

/-- **Affine congruence invariance of `forstnerDist`**: for positive definite `A, B` and
invertible `N`, `forstnerDist (N * A * Nᴴ) (N * B * Nᴴ) = forstnerDist A B`. -/
theorem forstnerDist_conj_of_isUnit {A B N : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hN : IsUnit N) :
    forstnerDist (N * A * Nᴴ) (N * B * Nᴴ) = forstnerDist A B := by
  rw [forstnerDist_def, forstnerDist_def, forstnerDistSq_conj_of_isUnit hA hB hN]

/-- **Positive scaling invariance of `forstnerDistSq`**: for `0 < c` and positive definite `A, B`,
`forstnerDistSq (c • A) (c • B) = forstnerDistSq A B`. -/
theorem forstnerDistSq_smul_smul {c : ℝ} (hc : 0 < c) {A B : Matrix ι ι 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDistSq (c • A) (c • B) = forstnerDistSq A B := by
  let s : ℝ := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
  let N : Matrix ι ι 𝕜 := s • (1 : Matrix ι ι 𝕜)
  have hN_unit : IsUnit N := by
    refine ⟨⟨N, s⁻¹ • (1 : Matrix ι ι 𝕜), ?_, ?_⟩, rfl⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ hs_pos.ne', one_smul]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        inv_mul_cancel₀ hs_pos.ne', one_smul]
  have hN_conj : Nᴴ = N := by rw [conjTranspose_smul, conjTranspose_one, star_trivial]
  have hconj : ∀ M : Matrix ι ι 𝕜, N * M * Nᴴ = c • M := fun M ↦ by
    rw [hN_conj, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Real.mul_self_sqrt hc.le]
  rw [← hconj A, ← hconj B]
  exact forstnerDistSq_conj_of_isUnit hA hB hN_unit

/-- **Positive scaling invariance of `forstnerDist`**: for `0 < c` and positive definite `A, B`,
`forstnerDist (c • A) (c • B) = forstnerDist A B`. -/
theorem forstnerDist_smul_smul {c : ℝ} (hc : 0 < c) {A B : Matrix ι ι 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    forstnerDist (c • A) (c • B) = forstnerDist A B := by
  rw [forstnerDist_def, forstnerDist_def, forstnerDistSq_smul_smul hc hA hB]

end SpectralAndInvariance

section PencilReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Generalized pencil eigenbasis formula for `forstnerDistSq`** over `ℝ`:
if `IsPencilEigenbasis B A V σ` (meaning `Vᵀ * A * V = 1` and `Vᵀ * B * V = diagonal σ`), then
`forstnerDistSq A B = ∑ i : ι, (Real.log (σ i)) ^ 2`. -/
theorem forstnerDistSq_eq_sum_sq_log_of_isPencilEigenbasis {A B V : Matrix ι ι ℝ} {σ : ι → ℝ}
    (hA : A.PosDef) (hB : B.PosDef) (hV : IsPencilEigenbasis B A V σ) :
    forstnerDistSq A B = ∑ i : ι, (Real.log (σ i)) ^ 2 := by
  rw [isPencilEigenbasis_iff] at hV
  set R : Matrix ι ι ℝ := CFC.sqrt A
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hR_tr : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial, hR_herm.eq]
  let U : Matrix ι ι ℝ := R * V
  have hU_mul : Uᵀ * U = 1 := by
    calc Uᵀ * U = Vᵀ * (R * R) * V := by simp only [U, transpose_mul, hR_tr, Matrix.mul_assoc]
      _ = Vᵀ * A * V := by rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
      _ = 1 := hV.1
  have hU_mem : U ∈ unitaryGroup ι ℝ :=
    mem_unitaryGroup_iff'.mpr (by simpa only [star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hU_mul)
  have hU_right : U * Uᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hU_mem
  have hforst : forstnerMiddle A B = R⁻¹ * B * R⁻¹ := rfl
  have hconj_diag : Uᵀ * forstnerMiddle A B * U = diagonal σ := by
    rw [hforst]
    calc Uᵀ * (R⁻¹ * B * R⁻¹) * U
        = Vᵀ * (R * R⁻¹) * B * (R⁻¹ * R) * V := by
            simp only [U, transpose_mul, hR_tr, Matrix.mul_assoc]
      _ = Vᵀ * B * V := by
            rw [cfcSqrt_mul_inv_cfcSqrt hA, inv_cfcSqrt_mul_cfcSqrt hA, Matrix.mul_one,
              Matrix.mul_one]
      _ = diagonal σ := hV.2
  have hmid : forstnerMiddle A B = U * diagonal σ * Uᵀ := by
    calc forstnerMiddle A B = (U * Uᵀ) * forstnerMiddle A B * (U * Uᵀ) := by
          rw [hU_right, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * forstnerMiddle A B * U) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * diagonal σ * Uᵀ := by rw [hconj_diag]
  have hchar : (forstnerMiddle A B).charpoly = (diagonal σ).charpoly := by
    rw [hmid, charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  rw [forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB]
  exact sum_map_eigenvalues_eq (posDef_forstnerMiddle hA hB).isHermitian hchar
    (fun t : ℝ ↦ (Real.log t) ^ 2)

/-- **Swapped generalized pencil eigenbasis formula for `forstnerDistSq`** over `ℝ`:
if `IsPencilEigenbasis A B V σ` (meaning `Vᵀ * B * V = 1` and `Vᵀ * A * V = diagonal σ`), then
`forstnerDistSq A B = ∑ i : ι, (Real.log (σ i)) ^ 2`. -/
theorem forstnerDistSq_eq_sum_sq_log_of_isPencilEigenbasis_comm {A B V : Matrix ι ι ℝ}
    {σ : ι → ℝ} (hA : A.PosDef) (hB : B.PosDef) (hV : IsPencilEigenbasis A B V σ) :
    forstnerDistSq A B = ∑ i : ι, (Real.log (σ i)) ^ 2 := by
  rw [forstnerDistSq_comm hA hB]
  exact forstnerDistSq_eq_sum_sq_log_of_isPencilEigenbasis hB hA hV

end PencilReal

/-! ### 3. Trace Upper Bounds for KL and Posterior Error Analysis -/

section UpperBounds

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma trace_sub_mul_inv_sub_eq {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    ((B - A) * A⁻¹ * (B - A) * B⁻¹).trace =
      (A⁻¹ * B).trace + (B⁻¹ * A).trace - 2 * Fintype.card ι := by
  have hAA : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hAA' : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hBB' : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
  have hL : (B - A) * A⁻¹ = B * A⁻¹ - 1 := by rw [Matrix.sub_mul, hAA']
  have hR : (B - A) * B⁻¹ = 1 - A * B⁻¹ := by rw [Matrix.sub_mul, hBB']
  have hprod : (B - A) * A⁻¹ * (B - A) * B⁻¹ = B * A⁻¹ + A * B⁻¹ - 2 • (1 : Matrix ι ι 𝕜) := by
    calc (B - A) * A⁻¹ * (B - A) * B⁻¹
        = ((B - A) * A⁻¹) * ((B - A) * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (B * A⁻¹ - 1) * (1 - A * B⁻¹) := by rw [hL, hR]
      _ = B * A⁻¹ - B * (A⁻¹ * A) * B⁻¹ - 1 + A * B⁻¹ := by noncomm_ring
      _ = B * A⁻¹ - 1 - 1 + A * B⁻¹ := by rw [hAA, Matrix.mul_one, hBB']
      _ = B * A⁻¹ + A * B⁻¹ - 2 • (1 : Matrix ι ι 𝕜) := by rw [two_smul]; abel
  rw [hprod, trace_sub, trace_add, trace_smul, trace_one, nsmul_eq_mul, Nat.cast_ofNat,
    trace_mul_comm B A⁻¹, trace_mul_comm A B⁻¹]

/-- **Symmetrized trace-ratio upper bound** on `forstnerDistSq`:
for positive definite `A, B`,
`forstnerDistSq A B ≤ RCLike.re (A⁻¹ * B).trace + RCLike.re (B⁻¹ * A).trace - 2 * Fintype.card ι`.
-/
theorem forstnerDistSq_le_re_trace_inv_mul_add {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    forstnerDistSq A B ≤
      RCLike.re (A⁻¹ * B).trace + RCLike.re (B⁻¹ * A).trace - 2 * Fintype.card ι := by
  have hM : (forstnerMiddle A B).PosDef := posDef_forstnerMiddle hA hB
  have htrM : RCLike.re (forstnerMiddle A B).trace = RCLike.re (A⁻¹ * B).trace := by
    congr 1
    rw [forstnerMiddle_def, trace_mul_cycle, inv_cfcSqrt_mul_inv_cfcSqrt hA]
  have htrMinv : RCLike.re (forstnerMiddle A B)⁻¹.trace = RCLike.re (B⁻¹ * A).trace := by
    congr 1
    rw [← forstnerMiddle_inv hA hB, forstnerMiddle_def, ← hA.posSemidef.inv_sqrt,
      Matrix.nonsing_inv_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A))]
    exact hA.posSemidef.trace_sqrt_mul_mul_sqrt B⁻¹
  have hsum_eig : RCLike.re (forstnerMiddle A B).trace =
      ∑ i : ι, hM.isHermitian.eigenvalues i := by
    rw [hM.isHermitian.trace_eq_sum_eigenvalues, map_sum]; simp only [RCLike.ofReal_re]
  have hsum_inv : RCLike.re (forstnerMiddle A B)⁻¹.trace =
      ∑ i : ι, (hM.isHermitian.eigenvalues i)⁻¹ := by
    rw [posDef_inv_eq_cfc hM, hM.isHermitian.trace_cfc, map_sum]; simp only [RCLike.ofReal_re]
  calc
    forstnerDistSq A B
      = ∑ i : ι, (Real.log (hM.isHermitian.eigenvalues i)) ^ 2 :=
          forstnerDistSq_eq_sum_sq_log_eigenvalues hA hB
    _ ≤ ∑ i : ι, (hM.isHermitian.eigenvalues i + (hM.isHermitian.eigenvalues i)⁻¹ - 2) :=
          Finset.sum_le_sum fun i _ ↦ sq_log_le_add_inv_sub_two (hM.eigenvalues_pos i)
    _ = (∑ i : ι, hM.isHermitian.eigenvalues i) + (∑ i : ι, (hM.isHermitian.eigenvalues i)⁻¹) -
          2 * Fintype.card ι := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card ι : ℝ) 2]
    _ = RCLike.re (A⁻¹ * B).trace + RCLike.re (B⁻¹ * A).trace - 2 * Fintype.card ι := by
          rw [← hsum_eig, ← hsum_inv, htrM, htrMinv]

/-- **Quadratic difference trace upper bound** on `forstnerDistSq`:
for positive definite `A, B`,
`forstnerDistSq A B ≤ RCLike.re (((B - A) * A⁻¹ * (B - A) * B⁻¹).trace)`. -/
theorem forstnerDistSq_le_re_trace_sub_mul_inv_sub {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    forstnerDistSq A B ≤ RCLike.re (((B - A) * A⁻¹ * (B - A) * B⁻¹).trace) := by
  have heq : RCLike.re (((B - A) * A⁻¹ * (B - A) * B⁻¹).trace) =
      RCLike.re (A⁻¹ * B).trace + RCLike.re (B⁻¹ * A).trace - 2 * Fintype.card ι := by
    rw [trace_sub_mul_inv_sub_eq hA hB, map_sub, map_add,
      show (2 : 𝕜) * (Fintype.card ι : 𝕜) = ((2 * (Fintype.card ι : ℝ) : ℝ) : 𝕜) by
        push_cast; rfl,
      RCLike.ofReal_re]
  rw [heq]
  exact forstnerDistSq_le_re_trace_inv_mul_add hA hB

/-- **Swapped quadratic difference trace upper bound** on `forstnerDistSq`:
for positive definite `A, B`,
`forstnerDistSq A B ≤ RCLike.re (((A - B) * B⁻¹ * (A - B) * A⁻¹).trace)`. -/
theorem forstnerDistSq_le_re_trace_sub_mul_inv_sub_comm {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    forstnerDistSq A B ≤ RCLike.re (((A - B) * B⁻¹ * (A - B) * A⁻¹).trace) := by
  rw [forstnerDistSq_comm hA hB]
  exact forstnerDistSq_le_re_trace_sub_mul_inv_sub hB hA

end UpperBounds

/-! ### 4. Concrete `Fin 2` Positive, Separation, and Sharpness Witnesses -/

section Witnesses

private lemma fin_two_nonneg_of_re_conj_mul_self {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    0 ≤ RCLike.re (star z * z) := by
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact sq_nonneg _

private lemma fin_two_pos_of_re_conj_mul_self {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : z ≠ 0) :
    0 < RCLike.re (star z * z) := by
  rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  exact sq_pos_of_pos (norm_pos_iff.mpr hz)

/-- **Non-diagonal `2 × 2` SPD positive distance, congruence, inversion, and scaling witness**:
for non-diagonal non-commuting SPD matrices `A` and `B` over any `RCLike` field `𝕜` and
non-unitary invertible shear `N`, `0 < forstnerDist A B`, while congruence by `N`, inversion,
scaling, and symmetry preserve `forstnerDist`. -/
theorem exists_forstnerDist_pos_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i = j then 2 else 1
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1
    let N : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of fun i j ↦ if i = j ∨ (i = 0 ∧ j = 1) then 1 else 0
    A.PosDef ∧ B.PosDef ∧ A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ A * B ≠ B * A ∧
      IsUnit N ∧ N * Nᴴ ≠ 1 ∧
      0 < forstnerDist A B ∧
      forstnerDist A B = forstnerDist B A ∧
      forstnerDist A A = 0 ∧
      forstnerDist (N * A * Nᴴ) (N * B * Nᴴ) = forstnerDist A B ∧
      forstnerDist A⁻¹ B⁻¹ = forstnerDist A B ∧
      forstnerDist ((2 : ℝ) • A) ((2 : ℝ) • B) = forstnerDist A B := by
  intro A B N
  have hA_herm : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_herm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hA : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hA_herm fun x hx ↦ RCLike.pos_iff.mpr ⟨?_, ?_⟩
    · have h01_ne : (0 : Fin 2) ≠ 1 := by decide
      have h10_ne : (1 : Fin 2) ≠ 0 := by decide
      have hre : RCLike.re (star (x 1) * x 0) = RCLike.re (star (x 0) * x 1) := by
        rw [← RCLike.conj_re (star (x 1) * x 0), ← RCLike.star_def, star_mul, star_star]
      have hsum : RCLike.re (star x ⬝ᵥ A *ᵥ x) =
          RCLike.re (star (x 0) * x 0) + RCLike.re (star (x 1) * x 1) +
            RCLike.re (star (x 0 + x 1) * (x 0 + x 1)) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, A, Matrix.of_apply, ↓reduceIte, h01_ne,
          h10_ne, one_mul, two_mul, mul_add, add_mul, map_add, star_add, Pi.star_apply, hre]
        ring
      rw [hsum]
      have h0 := fin_two_nonneg_of_re_conj_mul_self (x 0)
      have h1 := fin_two_nonneg_of_re_conj_mul_self (x 1)
      have h2 := fin_two_nonneg_of_re_conj_mul_self (x 0 + x 1)
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> assumption)
        linarith [fin_two_pos_of_re_conj_mul_self hx1]
      · linarith [fin_two_pos_of_re_conj_mul_self hx0]
    · exact hA_herm.im_star_dotProduct_mulVec_self x
  have hB : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hB_herm fun x hx ↦ RCLike.pos_iff.mpr ⟨?_, ?_⟩
    · have h01_ne : (0 : Fin 2) ≠ 1 := by decide
      have hre : RCLike.re (star (x 1) * x 0) = RCLike.re (star (x 0) * x 1) := by
        rw [← RCLike.conj_re (star (x 1) * x 0), ← RCLike.star_def, star_mul, star_star]
      have hsum : RCLike.re (star x ⬝ᵥ B *ᵥ x) =
          RCLike.re (star (x 0 + x 1) * (x 0 + x 1)) + RCLike.re (star (x 1) * x 1) := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, B, Matrix.of_apply, h01_ne, false_and,
          and_false, and_self, ↓reduceIte, one_mul, two_mul, mul_add, add_mul, map_add, star_add,
          Pi.star_apply, hre]
        ring
      rw [hsum]
      have h1 := fin_two_nonneg_of_re_conj_mul_self (x 1)
      have h2 := fin_two_nonneg_of_re_conj_mul_self (x 0 + x 1)
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> assumption)
        have hx01 : x 0 + x 1 ≠ 0 := by simpa [hx1] using hx0
        linarith [fin_two_pos_of_re_conj_mul_self hx01]
      · linarith [fin_two_pos_of_re_conj_mul_self hx1]
    · exact hB_herm.im_star_dotProduct_mulVec_self x
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hB01 : B 0 1 ≠ 0 := by simp [B]
  have hne : A ≠ B := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    simp [A, B] at h00
  have hnoncomm : A * B ≠ B * A := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hN_det : N.det = 1 := by
    simp [N, Matrix.det_fin_two]
  have hN_unit : IsUnit N := (Matrix.isUnit_iff_isUnit_det N).mpr (hN_det ▸ isUnit_one)
  have hN_nonunit : N * Nᴴ ≠ 1 := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    simp [N, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply] at h00
  have hpos : 0 < forstnerDist A B :=
    lt_of_le_of_ne (forstnerDist_nonneg A B)
      (Ne.symm (mt (forstnerDist_eq_zero_iff hA hB).mp hne))
  exact ⟨hA, hB, hA01, hB01, hnoncomm, hN_unit, hN_nonunit, hpos,
    forstnerDist_comm hA hB, forstnerDist_self hA,
    forstnerDist_conj_of_isUnit hA hB hN_unit, forstnerDist_inv hA hB,
    forstnerDist_smul_smul (by norm_num) hA hB⟩

private lemma fin_two_posDef_shear {c : ℝ} (hc : 0 < c) :
    (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 + c else 1).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 + c else 1
  have hM_symm : M.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  refine PosDef.of_dotProduct_mulVec_pos hM_symm fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ M *ᵥ x = (x 0 + x 1) ^ 2 + c * (x 1) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, M]; ring
  rw [hsum]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [hx1, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact sq_pos_of_ne_zero hx0
  · have h1 : 0 < c * x 1 ^ 2 := mul_pos hc (sq_pos_of_ne_zero hx1)
    linarith [sq_nonneg (x 0 + x 1)]

/-- **Non-diagonal `Fin 2` pencil-eigenbasis computation and strict separation witness** over `ℝ`:
for `A = Wᵀ * W = [[1, 1], [1, 2]]` and `B = Wᵀ * diag(1, 4) * W = [[1, 1], [1, 5]]` with
`W = [[1, 1], [0, 1]]`, `A` and `B` are non-diagonal non-commuting SPD matrices with explicit
pencil eigenbasis `V = W⁻¹`, exact distance `forstnerDistSq A B = (Real.log 4) ^ 2 > 0`, and
strict quadratic trace separation `forstnerDistSq A B < (((B - A) * A⁻¹ * (B - A) * B⁻¹).trace)`.
-/
theorem exists_forstnerDist_pencil_separation_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 5 else 1
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
    A.PosDef ∧ B.PosDef ∧ A * B ≠ B * A ∧
      IsPencilEigenbasis B A V ![1, (4 : ℝ)] ∧
      forstnerDistSq A B = (Real.log 4) ^ 2 ∧
      0 < forstnerDist A B ∧
      (((B - A) * A⁻¹ * (B - A) * B⁻¹).trace) = (9 : ℝ) / 4 ∧
      forstnerDistSq A B < (((B - A) * A⁻¹ * (B - A) * B⁻¹).trace) := by
  intro A B V
  have hA : A.PosDef := by
    convert fin_two_posDef_shear (c := 1) zero_lt_one using 2; norm_num
  have hB : B.PosDef := by
    convert fin_two_posDef_shear (c := 4) (by norm_num) using 2; norm_num
  have hnoncomm : A * B ≠ B * A := fun h ↦ by
    have h01 := congr_fun₂ h 0 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hV : IsPencilEigenbasis B A V ![1, (4 : ℝ)] := by
    rw [isPencilEigenbasis_iff]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [V, A, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
      norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [V, B, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
      norm_num
  have hdistSq : forstnerDistSq A B = (Real.log 4) ^ 2 := by
    rw [forstnerDistSq_eq_sum_sq_log_of_isPencilEigenbasis hA hB hV, Fin.sum_univ_two]
    simp [Real.log_one]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpos : 0 < forstnerDist A B := by
    rw [forstnerDist_def, hdistSq, Real.sqrt_sq hlog4_pos.le]
    exact hlog4_pos
  have hA_inv : A⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (2 : ℝ) else if i = j then 1 else -1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hB_inv : B⁻¹ = Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (5 / 4 : ℝ) else if i = j then (1 / 4 : ℝ) else -(1 / 4 : ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have htr : (((B - A) * A⁻¹ * (B - A) * B⁻¹).trace) = (9 : ℝ) / 4 := by
    rw [hA_inv, hB_inv, trace]
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hstrict : forstnerDistSq A B < (((B - A) * A⁻¹ * (B - A) * B⁻¹).trace) := by
    rw [hdistSq, htr]
    have hexp_gt : (2 : ℝ) ^ 4 < Real.exp 3 := by
      have hexp1 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : ((27 : ℝ) / 10) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      rw [← Real.exp_natCast_mul] at hpow
      norm_num at hpow
      linarith
    have hlog2_lt : Real.log 2 < (3 : ℝ) / 4 := by
      have h1 : (2 : ℝ) ^ 4 < (Real.exp ((3 : ℝ) / 4)) ^ 4 := by
        rw [← Real.exp_natCast_mul]; simpa [show (4 : ℝ) * (3 / 4) = 3 by ring] using hexp_gt
      have h2 : (2 : ℝ) < Real.exp ((3 : ℝ) / 4) := by
        by_contra hle; push Not at hle
        exact absurd (pow_le_pow_left₀ (Real.exp_pos _).le hle 4) h1.not_ge
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2
    have hlog4_lt : Real.log 4 < (3 : ℝ) / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; linarith
    have hsq_lt : (Real.log 4) ^ 2 < ((3 : ℝ) / 2) ^ 2 :=
      pow_lt_pow_left₀ hlog4_lt hlog4_pos.le (by norm_num)
    linarith [show ((3 : ℝ) / 2) ^ 2 = (9 : ℝ) / 4 by norm_num]
  exact ⟨hA, hB, hnoncomm, hV, hdistSq, hpos, htr, hstrict⟩

/-- **Boundary sharpness witness for `PosDef`**: when `A = diag(1, 0)` (only `PosSemidef`, not
`PosDef`) and `B = diag(2, 2)` (`PosDef`), totalized defaults give `forstnerDist A B = 0` despite
`A ≠ B`, and break symmetry `forstnerDist A B ≠ forstnerDist B A`. -/
theorem exists_forstnerDist_posSemidef_boundary_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
    A.PosSemidef ∧ ¬ A.PosDef ∧ B.PosDef ∧ A ≠ B ∧
      forstnerDist A B = 0 ∧ 0 < forstnerDist B A ∧ forstnerDist A B ≠ forstnerDist B A := by
  intro A B
  have hA_psd : A.PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hA_npd : ¬ A.PosDef := by
    rw [posDef_diagonal_iff]; push Not; exact ⟨1, by norm_num⟩
  have hB_pd : B.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hne : A ≠ B := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    simp [A, B] at h00
  have hAB : forstnerDist A B = 0 := by
    have hdet : (CFC.sqrt A).det = 0 := by
      rw [hA_psd.det_sqrt]
      have hAdet : A.det = 0 := by simp [A]
      simp [hAdet]
    have hinv : (CFC.sqrt A)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ (by
      intro hdet_unit
      exact absurd (hdet ▸ hdet_unit) not_isUnit_zero)
    rw [forstnerDist_def, forstnerDistSq_def, forstnerMiddle_def, hinv, Matrix.zero_mul,
      Matrix.zero_mul, cfc_apply_zero, Real.log_zero, zero_pow two_ne_zero, map_zero, trace_zero,
      map_zero, Real.sqrt_zero]
  have hBA_pos : 0 < forstnerDist B A := by
    have hsqrtB : CFC.sqrt B = diagonal ![Real.sqrt 2, Real.sqrt 2] := by
      refine (CFC.sqrt_eq_iff B _ hB_pd.posSemidef.nonneg
        (PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp [Real.sqrt_nonneg]).nonneg).mpr ?_
      rw [diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrtB_inv : (CFC.sqrt B)⁻¹ = diagonal ![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hsqrtB, diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hmidBA : forstnerMiddle B A = diagonal ![((1 : ℝ) / 2), 0] := by
      rw [forstnerMiddle_def, hsqrtB_inv, diagonal_mul_diagonal, diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j
      · simp only [Fin.isValue, Fin.zero_eta, diagonal_apply_eq, cons_val_zero, mul_one, one_div]
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      · simp
      · simp
      · simp
    have hM_herm : (forstnerMiddle B A).IsHermitian :=
      isHermitian_forstnerMiddle B hA_psd.isHermitian
    have hsqBA : forstnerDistSq B A = (Real.log ((1 : ℝ) / 2)) ^ 2 := by
      rw [forstnerDistSq_def, hM_herm.trace_cfc, map_sum]; simp only [RCLike.ofReal_re]
      rw [sum_map_eigenvalues_eq hM_herm (by rw [hmidBA]) (fun t : ℝ ↦ (Real.log t) ^ 2),
        Fin.sum_univ_two]
      simp [Real.log_zero]
    rw [forstnerDist_def, hsqBA]
    have hlog_ne : Real.log ((1 : ℝ) / 2) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
    exact Real.sqrt_pos.mpr (sq_pos_of_ne_zero hlog_ne)
  exact ⟨hA_psd, hA_npd, hB_pd, hne, hAB, hBA_pos, by rw [hAB]; exact hBA_pos.ne⟩

end Witnesses

end Matrix
