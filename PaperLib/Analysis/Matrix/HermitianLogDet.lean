/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Finset.Basic
public import TauCeti.Analysis.Matrix.Realify

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Data.Fintype.Order
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Log-Determinant Calculus, Realification Concavity, and SIC Identities for Hermitian Matrices

This module develops the real-valued log-determinant theory for Hermitian positive-definite
matrices over an `RCLike` field `𝕜` (in particular `ℂ`), connecting realification to strict
concavity and establishing matrix-algebraic identities and inequalities for regularized covariance
pencils.

## Main declarations

- **Regularized Gram perturbations & Loewner monotonicity (`HermitianDetPositivity`)**:
  `Matrix.PosDef.one_add_mul_conjTranspose_self`,
  `Matrix.PosDef.one_add_conjTranspose_mul_self`, `Matrix.PosDef.one_add_sum_smul_vecMulVec`,
  `Matrix.PosDef.re_det_le_of_sub_posSemidef`, `Matrix.PosDef.log_re_det_le_of_sub_posSemidef`.
- **Realification & strict concavity (`HermitianLogDetConcavity`)**:
  `Matrix.log_re_det_realify`, `Matrix.log_det_re_realify`,
  `Matrix.strictConcaveOn_log_re_det_posDef`, `Matrix.concaveOn_log_re_det_posDef`,
  `Matrix.strictConcaveOn_log_det_posDef_complex`, `Matrix.concaveOn_log_det_posDef_complex`,
  `Matrix.log_det_re_convex_combination_ge`, `Matrix.log_det_re_convex_combination_gt`.
- **Successive interference cancellation & time-sharing (`HermitianSICTelescoping`)**:
  `Matrix.log_det_re_one_add_add_eq`, `Matrix.log_det_re_one_add_sum_eq_sum_filter`,
  `Matrix.sum_log_det_re_sic_filter_perm_eq`, `Matrix.log_det_re_one_add_sum_eq_sum_sic`,
  `Matrix.sum_log_det_re_sic_perm_eq`, `Matrix.sum_smul_log_det_re_one_add_le`.
- **Two-dimensional complex Hermitian witnesses (`HermitianLogDetWitnesses`)**:
  `Matrix.strictConcave_log_det_re_witness_finTwo`, `Matrix.sic_log_det_re_witness_finTwo`,
  `Matrix.timeSharing_log_det_re_witness_finTwo`.

## References

* Zhiguo Ding, H. Vincent Poor, *Advantages of NOMA for Multi-User BackCom Networks*,
  arXiv:2105.14830 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder

namespace Matrix

/-! ### Regularized Perturbations and Loewner Monotonicity -/

section HermitianDetPositivity

/-- For any rectangular matrix `B` over an `RCLike` field, `1 + B * Bᴴ` is positive definite. -/
theorem PosDef.one_add_mul_conjTranspose_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq m] (B : Matrix m n 𝕜) :
    (1 + B * Bᴴ).PosDef :=
  PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose B)

/-- For any rectangular matrix `B` over an `RCLike` field, `1 + Bᴴ * B` is positive definite. -/
theorem PosDef.one_add_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq n] (B : Matrix m n 𝕜) :
    (1 + Bᴴ * B).PosDef :=
  PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self B)

/-- For nonnegative real weights `a i ≥ 0` and vectors `v i`, the identity-shifted outer-product
sum `1 + ∑ i, (a i : 𝕜) • vecMulVec (v i) (star (v i))` is positive definite. -/
theorem PosDef.one_add_sum_smul_vecMulVec {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq m] {a : n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (v : n → (m → 𝕜)) :
    (1 + ∑ i, (a i : 𝕜) • vecMulVec (v i) (star (v i))).PosDef := by
  refine PosDef.one.add_posSemidef (posSemidef_sum Finset.univ fun i _ ↦ ?_)
  exact (posSemidef_vecMulVec_self_star (v i)).smul (RCLike.ofReal_nonneg.mpr (ha i))

private lemma one_le_re_det_one_add_of_posSemidef {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {P : Matrix ι ι 𝕜} (hP : P.PosSemidef) :
    1 ≤ RCLike.re (1 + P).det := by
  have hM : (1 + P).PosDef := PosDef.one.add_posSemidef hP
  let U : Matrix ι ι 𝕜 := (hM.isHermitian.eigenvectorUnitary : Matrix ι ι 𝕜)
  have hmul_U : star U * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hdiag : diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) =
      1 + star U * P * U := by
    have hspec := hM.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    calc diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues)
        = (star U * U) * diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * (star U * U) := by
          rw [hmul_U, one_mul, mul_one]
      _ = star U * (U * diagonal (RCLike.ofReal ∘ hM.isHermitian.eigenvalues) * star U) * U := by
          simp only [Matrix.mul_assoc]
      _ = star U * (1 + P) * U := by rw [← hspec]
      _ = 1 + star U * P * U := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hmul_U, Matrix.mul_assoc]
  have heig : ∀ i : ι, 1 ≤ hM.isHermitian.eigenvalues i := by
    intro i
    have hi := congr_arg RCLike.re (congr_fun₂ hdiag i i)
    have hpsd : (star U * P * U).PosSemidef := hP.conjTranspose_mul_mul_same U
    have hnonneg : 0 ≤ RCLike.re ((star U * P * U) i i) :=
      (RCLike.nonneg_iff.mp hpsd.diag_nonneg).1
    simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_re, Matrix.add_apply,
      Matrix.one_apply_eq, map_add, RCLike.one_re] at hi
    linarith
  have hdet : RCLike.re (1 + P).det = ∏ i : ι, hM.isHermitian.eigenvalues i := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    rw [← RCLike.ofReal_prod, RCLike.ofReal_re]
  rw [hdet]
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (heig a) ih

/-- **Loewner monotonicity of the determinant**: if `A` is positive definite and `B - A` is
positive semidefinite, then `RCLike.re A.det ≤ RCLike.re B.det`. -/
theorem PosDef.re_det_le_of_sub_posSemidef {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    RCLike.re A.det ≤ RCLike.re B.det := by
  open scoped MatrixOrder in
  let S : Matrix ι ι 𝕜 := CFC.sqrt A
  let T : Matrix ι ι 𝕜 := S⁻¹
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hS_unit : IsUnit S := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hST : S * T = 1 := Matrix.mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS_unit)
  have hTS : T * S = 1 := Matrix.nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp hS_unit)
  have hT_herm : Tᴴ = T := by
    rw [Matrix.conjTranspose_nonsing_inv,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq]
  let P : Matrix ι ι 𝕜 := T * (B - A) * Tᴴ
  have hP : P.PosSemidef := hBA.mul_mul_conjTranspose_same T
  have hB_eq : B = S * (1 + P) * S := by
    symm
    calc S * (1 + P) * S
        = S * S + (S * T) * (B - A) * (Tᴴ * S) := by
          simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = A + (B - A) := by rw [hS_sq, hT_herm, hST, hTS, one_mul, mul_one]
      _ = B := add_sub_cancel A B
  have hB_det : B.det = A.det * (1 + P).det := by
    calc B.det = (S * (1 + P) * S).det := by rw [hB_eq]
      _ = S.det * (1 + P).det * S.det := by simp only [det_mul]
      _ = (S * S).det * (1 + P).det := by rw [det_mul]; ring
      _ = A.det * (1 + P).det := by rw [hS_sq]
  have hB_pd : B.PosDef := add_sub_cancel A B ▸ hA.add_posSemidef hBA
  have hM_pd : (1 + P).PosDef := PosDef.one.add_posSemidef hP
  have hre_mul : RCLike.re B.det = RCLike.re A.det * RCLike.re (1 + P).det := by
    have h1 := hA.isHermitian.ofReal_re_det
    have h2 := hM_pd.isHermitian.ofReal_re_det
    have h3 : ((RCLike.re B.det : ℝ) : 𝕜) =
        (((RCLike.re A.det * RCLike.re (1 + P).det : ℝ) : 𝕜)) := by
      rw [hB_pd.isHermitian.ofReal_re_det, hB_det, RCLike.ofReal_mul, h1, h2]
    exact RCLike.ofReal_injective h3
  rw [hre_mul]
  exact le_mul_of_one_le_right (PaperLib.Matrix.PosDef.re_det_pos hA).le
    (one_le_re_det_one_add_of_posSemidef hP)

/-- **Loewner monotonicity of `log det`**: if `A` is positive definite and `B - A` is positive
semidefinite, then `Real.log (RCLike.re A.det) ≤ Real.log (RCLike.re B.det)`. -/
theorem PosDef.log_re_det_le_of_sub_posSemidef {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) :
    Real.log (RCLike.re A.det) ≤ Real.log (RCLike.re B.det) :=
  Real.log_le_log (PaperLib.Matrix.PosDef.re_det_pos hA) (hA.re_det_le_of_sub_posSemidef hBA)

end HermitianDetPositivity

/-! ### Realification and Strict Concavity of the Hermitian Log-Determinant -/

section HermitianLogDetConcavity

/-- For any positive-definite matrix `A` over an `RCLike` field,
`Real.log (RCLike.re A.det) = (1 / 2 : ℝ) * Real.log A.realify.det`. -/
theorem log_re_det_realify {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    Real.log (RCLike.re A.det) = (1 / 2 : ℝ) * Real.log A.realify.det := by
  have hdet_eq : ((RCLike.re A.det : ℝ) : 𝕜) = A.det := hA.isHermitian.ofReal_re_det
  have hnormSq : RCLike.normSq A.det = RCLike.re A.det ^ 2 := by
    rw [← hdet_eq, RCLike.normSq_apply, RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, add_zero, sq]
  rw [det_realify, hnormSq, Real.log_pow, Nat.cast_ofNat]
  ring

/-- For a complex positive-definite matrix `A`,
`Real.log A.det.re = (1 / 2 : ℝ) * Real.log A.realify.det`. -/
theorem log_det_re_realify {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    Real.log A.det.re = (1 / 2 : ℝ) * Real.log A.realify.det :=
  log_re_det_realify hA

/-- `A ↦ Real.log (RCLike.re A.det)` is strictly concave on the positive-definite cone over `ℝ`
for any `RCLike` field `𝕜`. -/
theorem strictConcaveOn_log_re_det_posDef {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] :
    StrictConcaveOn ℝ {A : Matrix ι ι 𝕜 | A.PosDef} (fun A ↦ Real.log (RCLike.re A.det)) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, ?_⟩
  intro A hA B hB hne a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hA hB
  have hA_re : A.realify.PosDef := posDef_realify_iff.mpr hA
  have hB_re : B.realify.PosDef := posDef_realify_iff.mpr hB
  have hne_re : A.realify ≠ B.realify := realify_injective.ne hne
  have hAB : (a • A + b • B).PosDef := (hA.smul ha).add (hB.smul hb)
  have hlt := strictConcaveOn_log_det_posDef.2 hA_re hB_re hne_re ha hb hab
  rw [← realify_smul a A, ← realify_smul b B, ← realify_add] at hlt
  simp only [smul_eq_mul] at hlt ⊢
  rw [log_re_det_realify hA, log_re_det_realify hB, log_re_det_realify hAB]
  linarith

/-- `A ↦ Real.log (RCLike.re A.det)` is concave on the positive-definite cone over `ℝ`. -/
theorem concaveOn_log_re_det_posDef {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] :
    ConcaveOn ℝ {A : Matrix ι ι 𝕜 | A.PosDef} (fun A ↦ Real.log (RCLike.re A.det)) :=
  strictConcaveOn_log_re_det_posDef.concaveOn

/-- `A ↦ Real.log A.det.re` is strictly concave on the complex positive-definite cone
`{A : Matrix ι ι ℂ | A.PosDef}`. -/
theorem strictConcaveOn_log_det_posDef_complex {ι : Type*} [Fintype ι] [DecidableEq ι] :
    StrictConcaveOn ℝ {A : Matrix ι ι ℂ | A.PosDef} (fun A ↦ Real.log A.det.re) :=
  strictConcaveOn_log_re_det_posDef

/-- `A ↦ Real.log A.det.re` is concave on the complex positive-definite cone
`{A : Matrix ι ι ℂ | A.PosDef}`. -/
theorem concaveOn_log_det_posDef_complex {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ConcaveOn ℝ {A : Matrix ι ι ℂ | A.PosDef} (fun A ↦ Real.log A.det.re) :=
  strictConcaveOn_log_det_posDef_complex.concaveOn

/-- Convex-combination concavity inequality for `A ↦ Real.log A.det.re` on complex
positive-definite matrices. -/
theorem log_det_re_convex_combination_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log A.det.re + b * Real.log B.det.re ≤ Real.log (a • A + b • B).det.re :=
  concaveOn_log_det_posDef_complex.2 hA hB ha hb hab

/-- Strict convex-combination concavity inequality for `A ↦ Real.log A.det.re` on distinct
complex positive-definite matrices. -/
theorem log_det_re_convex_combination_gt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hne : A ≠ B)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * Real.log A.det.re + b * Real.log B.det.re < Real.log (a • A + b • B).det.re :=
  strictConcaveOn_log_det_posDef_complex.2 hA hB hne ha hb hab

end HermitianLogDetConcavity

/-! ### Successive Interference Cancellation Telescoping and Time-Sharing Bounds -/

section HermitianSICTelescoping

/-- Binary log-determinant update identity for positive-semidefinite matrices `A` and `B`:
`Real.log (RCLike.re (1 + (A + B)).det) = Real.log (RCLike.re (1 + A).det) +
Real.log (RCLike.re (1 + (1 + A)⁻¹ * B).det)`. -/
theorem log_det_re_one_add_add_eq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Real.log (RCLike.re (1 + (A + B)).det) =
      Real.log (RCLike.re (1 + A).det) +
        Real.log (RCLike.re (1 + (1 + A)⁻¹ * B).det) := by
  let R : Matrix ι ι 𝕜 := 1 + A
  let S : Matrix ι ι 𝕜 := 1 + (A + B)
  let Q : Matrix ι ι 𝕜 := 1 + R⁻¹ * B
  have hR : R.PosDef := PosDef.one.add_posSemidef hA
  have hS : S.PosDef := PosDef.one.add_posSemidef (hA.add hB)
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
  have hfac : R * Q = S := by
    calc R * Q = R * 1 + (R * R⁻¹) * B := by simp only [Q, Matrix.mul_add, Matrix.mul_assoc]
      _ = R + B := by rw [Matrix.mul_one, hRRinv, Matrix.one_mul]
      _ = S := by simp only [R, S, add_assoc]
  have hdet : S.det = R.det * Q.det := by rw [← hfac, det_mul]
  let r : ℝ := RCLike.re R.det
  let s : ℝ := RCLike.re S.det
  have hr : 0 < r := PaperLib.Matrix.PosDef.re_det_pos hR
  have hs : 0 < s := PaperLib.Matrix.PosDef.re_det_pos hS
  have hQ_eq : Q.det = ((s / r : ℝ) : 𝕜) := by
    have h1 : ((s : ℝ) : 𝕜) = S.det := hS.isHermitian.ofReal_re_det
    have h2 : ((r : ℝ) : 𝕜) = R.det := hR.isHermitian.ofReal_re_det
    have hsr : ((r : ℝ) : 𝕜) * Q.det = ((s : ℝ) : 𝕜) := by rw [h1, h2, ← hdet]
    calc Q.det = ((r⁻¹ : ℝ) : 𝕜) * (((r : ℝ) : 𝕜) * Q.det) := by
          rw [← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr.ne', RCLike.ofReal_one, one_mul]
      _ = ((r⁻¹ : ℝ) : 𝕜) * ((s : ℝ) : 𝕜) := by rw [hsr]
      _ = ((s / r : ℝ) : 𝕜) := by rw [← RCLike.ofReal_mul, div_eq_inv_mul]
  have hQ_re : RCLike.re Q.det = s / r := by rw [hQ_eq, RCLike.ofReal_re]
  rw [show RCLike.re (1 + (A + B)).det = s from rfl,
    show RCLike.re (1 + A).det = r from rfl,
    show RCLike.re (1 + (1 + A)⁻¹ * B).det = RCLike.re Q.det from rfl,
    hQ_re, Real.log_div hs.ne' hr.ne']
  ring

/-- **Successive interference cancellation (SIC) telescoping identity** (filtered-sum form):
for any finite linearly ordered family of positive-semidefinite matrices `B : κ → Matrix ι ι 𝕜`,
`∑ m : κ, Real.log (RCLike.re (1 + (1 + ∑ i ∈ Finset.univ.filter (m < ·), B i)⁻¹ * B m).det) =
Real.log (RCLike.re (1 + ∑ m : κ, B m).det)`. -/
theorem log_det_re_one_add_sum_eq_sum_filter {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ]
    {B : κ → Matrix ι ι 𝕜} (hB : ∀ i, (B i).PosSemidef) :
    ∑ m : κ,
        Real.log (RCLike.re (1 + (1 + ∑ i ∈ Finset.univ.filter (m < ·), B i)⁻¹ * B m).det) =
      Real.log (RCLike.re (1 + ∑ m : κ, B m).det) := by
  let n : ℕ := Fintype.card κ
  let e : Fin n ≃o κ := Fintype.orderIsoFinOfCardEq κ rfl
  let suf : ℕ → Matrix ι ι 𝕜 := fun k ↦
    ∑ j : Fin n, if k ≤ (j : ℕ) then B (e j) else 0
  have hsuf_psd : ∀ k : ℕ, (suf k).PosSemidef := fun k ↦
    posSemidef_sum Finset.univ fun j _ ↦ by
      split_ifs
      · exact hB (e j)
      · exact PosSemidef.zero
  have hsuf_zero : suf 0 = ∑ m : κ, B m := by
    simp only [suf, Nat.zero_le, ↓reduceIte]
    exact e.toEquiv.sum_comp B
  have hsuf_card : suf n = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [not_le.mpr j.isLt]
  have hsuf_step : ∀ k : ℕ, (hk : k < n) →
      suf k = suf (k + 1) + B (e ⟨k, hk⟩) := by
    intro k hk
    let k₀ : Fin n := ⟨k, hk⟩
    have hsplit : ∀ j : Fin n,
        (if k ≤ (j : ℕ) then B (e j) else 0) =
          (if k + 1 ≤ (j : ℕ) then B (e j) else 0) +
            (if j = k₀ then B (e k₀) else 0) := by
      intro j
      by_cases hj : j = k₀
      · subst hj
        simp [k₀]
      · have hne_val : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
        have hle_iff : k ≤ (j : ℕ) ↔ k + 1 ≤ (j : ℕ) := by omega
        simp [hj, hle_iff]
    simp only [suf]
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib]
    simp [k₀]
  have hsuf_gt : ∀ k : ℕ, (hk : k < n) →
      suf (k + 1) = ∑ i ∈ Finset.univ.filter (e ⟨k, hk⟩ < ·), B i := by
    intro k hk
    let k₀ : Fin n := ⟨k, hk⟩
    have hmap : ∀ j : Fin n,
        (if k + 1 ≤ (j : ℕ) then B (e j) else 0) =
          if e k₀ < e j then B (e j) else 0 := by
      intro j
      have hmem : e k₀ < e j ↔ k + 1 ≤ (j : ℕ) := by
        rw [e.lt_iff_lt, Fin.lt_def]
        exact Nat.succ_le_iff.symm
      simp [hmem]
    simp only [suf]
    rw [Finset.sum_congr rfl fun j _ ↦ hmap j]
    trans ∑ i : κ, if e k₀ < i then B i else 0
    · exact e.toEquiv.sum_comp (fun i ↦ if e k₀ < i then B i else 0)
    · rw [Finset.sum_filter]
  let f : ℕ → ℝ := fun k ↦ Real.log (RCLike.re (1 + suf k).det)
  let g : ℕ → ℝ := fun k ↦
    if hk : k < n then
      Real.log (RCLike.re
        (1 + (1 + ∑ i ∈ Finset.univ.filter (e ⟨k, hk⟩ < ·), B i)⁻¹ * B (e ⟨k, hk⟩)).det)
    else 0
  have hterm : ∀ k : ℕ, (hk : k < n) → g k = f k - f (k + 1) := by
    intro k hk
    have hbin := log_det_re_one_add_add_eq (hsuf_psd (k + 1)) (hB (e ⟨k, hk⟩))
    rw [← hsuf_step k hk, hsuf_gt k hk] at hbin
    have hsub : f (k + 1) =
        Real.log (RCLike.re (1 + ∑ i ∈ Finset.univ.filter (e ⟨k, hk⟩ < ·), B i).det) := by
      simp only [f, hsuf_gt k hk]
    simp only [g, dite_eq_left hk, f]
    linarith
  have hsum_eq : ∑ m : κ,
      Real.log (RCLike.re (1 + (1 + ∑ i ∈ Finset.univ.filter (m < ·), B i)⁻¹ * B m).det) =
      ∑ k ∈ Finset.range n, g k := by
    have h1 : (∑ m : κ, Real.log (RCLike.re
          (1 + (1 + ∑ i ∈ Finset.univ.filter (m < ·), B i)⁻¹ * B m).det)) =
        ∑ k : Fin n, Real.log (RCLike.re
          (1 + (1 + ∑ i ∈ Finset.univ.filter (e k < ·), B i)⁻¹ * B (e k)).det) :=
      (e.toEquiv.sum_comp (fun m ↦ Real.log (RCLike.re
        (1 + (1 + ∑ i ∈ Finset.univ.filter (m < ·), B i)⁻¹ * B m).det))).symm
    have h2 : (∑ k : Fin n, Real.log (RCLike.re
          (1 + (1 + ∑ i ∈ Finset.univ.filter (e k < ·), B i)⁻¹ * B (e k)).det)) =
        ∑ k : Fin n, g k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [g, dite_eq_left k.isLt]
    rw [h1, h2, Fin.sum_univ_eq_sum_range]
  rw [hsum_eq, Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_range.mp hk),
    Finset.sum_range_sub' f n]
  have hf0 : f 0 = Real.log (RCLike.re (1 + ∑ m : κ, B m).det) := by
    simp only [f, hsuf_zero]
  have hfn : f n = 0 := by
    simp only [f, hsuf_card, add_zero, det_one, RCLike.one_re, Real.log_one]
  rw [hf0, hfn, sub_zero]

/-- **Order invariance of the filtered SIC sum**: permuting the decoding order by any
`π : Equiv.Perm κ` leaves the filtered SIC log-determinant sum unchanged. -/
theorem sum_log_det_re_sic_filter_perm_eq {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ]
    {B : κ → Matrix ι ι 𝕜} (hB : ∀ i, (B i).PosSemidef) (π : Equiv.Perm κ) :
    ∑ m : κ, Real.log (RCLike.re
        (1 + (1 + ∑ i ∈ Finset.univ.filter (m < ·), B (π i))⁻¹ * B (π m)).det) =
      ∑ m : κ, Real.log (RCLike.re
        (1 + (1 + ∑ i ∈ Finset.univ.filter (m < ·), B i)⁻¹ * B m).det) := by
  rw [log_det_re_one_add_sum_eq_sum_filter (fun m ↦ hB (π m)),
    log_det_re_one_add_sum_eq_sum_filter hB, Equiv.sum_comp π B]

/-- **Successive interference cancellation (SIC) telescoping identity**: for any finite linearly
ordered family of positive-semidefinite matrices `B : κ → Matrix ι ι 𝕜`,
`∑ m : κ, Real.log (RCLike.re (1 + (1 + ∑ i ∈ Finset.Ioi m, B i)⁻¹ * B m).det) =
Real.log (RCLike.re (1 + ∑ m : κ, B m).det)`. -/
theorem log_det_re_one_add_sum_eq_sum_sic {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderTop κ]
    {B : κ → Matrix ι ι 𝕜} (hB : ∀ i, (B i).PosSemidef) :
    ∑ m : κ, Real.log (RCLike.re (1 + (1 + ∑ i ∈ Finset.Ioi m, B i)⁻¹ * B m).det) =
      Real.log (RCLike.re (1 + ∑ m : κ, B m).det) := by
  have hIoi : ∀ m : κ, Finset.Ioi m = Finset.univ.filter (m < ·) := fun m ↦ by
    ext i
    simp
  simp_rw [hIoi]
  exact log_det_re_one_add_sum_eq_sum_filter hB

/-- **Order invariance of the SIC sum**: permuting the decoding order by any `π : Equiv.Perm κ`
leaves the successive interference cancellation log-determinant sum unchanged. -/
theorem sum_log_det_re_sic_perm_eq {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [LinearOrder κ] [LocallyFiniteOrderTop κ]
    {B : κ → Matrix ι ι 𝕜} (hB : ∀ i, (B i).PosSemidef) (π : Equiv.Perm κ) :
    ∑ m : κ, Real.log (RCLike.re (1 + (1 + ∑ i ∈ Finset.Ioi m, B (π i))⁻¹ * B (π m)).det) =
      ∑ m : κ, Real.log (RCLike.re (1 + (1 + ∑ i ∈ Finset.Ioi m, B i)⁻¹ * B m).det) := by
  rw [log_det_re_one_add_sum_eq_sum_sic (fun m ↦ hB (π m)),
    log_det_re_one_add_sum_eq_sum_sic hB, Equiv.sum_comp π B]

/-- **Concavity and Loewner time-sharing inequality**: for nonnegative weights `θ : κ → ℝ`
with `∑ m, θ m ≤ 1` and positive-semidefinite matrices `B : κ → Matrix ι ι 𝕜`,
`∑ m : κ, θ m * Real.log (RCLike.re (1 + B m).det) ≤
Real.log (RCLike.re (1 + ∑ m : κ, B m).det)`. -/
theorem sum_smul_log_det_re_one_add_le {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {θ : κ → ℝ} (hθ : ∀ m, 0 ≤ θ m) (hθ_sum : ∑ m, θ m ≤ 1)
    {B : κ → Matrix ι ι 𝕜} (hB : ∀ m, (B m).PosSemidef) :
    ∑ m : κ, θ m * Real.log (RCLike.re (1 + B m).det) ≤
      Real.log (RCLike.re (1 + ∑ m : κ, B m).det) := by
  let w : Option κ → ℝ := fun x ↦ Option.elim x (1 - ∑ m, θ m) θ
  let M : Option κ → Matrix ι ι 𝕜 := fun x ↦ Option.elim x 1 (fun m ↦ 1 + B m)
  have hw_nonneg : ∀ x ∈ (Finset.univ : Finset (Option κ)), 0 ≤ w x := by
    intro x _
    cases x with
    | none => exact sub_nonneg.mpr hθ_sum
    | some m => exact hθ m
  have hw_sum : ∑ x ∈ (Finset.univ : Finset (Option κ)), w x = 1 := by
    rw [Fintype.sum_option]
    simp [w]
  have hM_pd : ∀ x ∈ (Finset.univ : Finset (Option κ)),
      M x ∈ {A : Matrix ι ι 𝕜 | A.PosDef} := by
    intro x _
    cases x with
    | none => exact PosDef.one
    | some m => exact PosDef.one.add_posSemidef (hB m)
  have hjensen := concaveOn_log_re_det_posDef.le_map_sum hw_nonneg hw_sum hM_pd
  have hlhs : ∑ x ∈ (Finset.univ : Finset (Option κ)), w x • Real.log (RCLike.re (M x).det) =
      ∑ m : κ, θ m * Real.log (RCLike.re (1 + B m).det) := by
    rw [Fintype.sum_option]
    simp [w, M, smul_eq_mul]
  have hrhs_mat : ∑ x ∈ (Finset.univ : Finset (Option κ)), w x • M x =
      1 + ∑ m : κ, θ m • B m := by
    rw [Fintype.sum_option]
    simp only [w, M, Option.elim_none, Option.elim_some, smul_add, Finset.sum_add_distrib]
    have hones : (1 - ∑ m : κ, θ m) • (1 : Matrix ι ι 𝕜) + ∑ m : κ, θ m • (1 : Matrix ι ι 𝕜) =
        1 := by
      rw [← Finset.sum_smul, ← add_smul, sub_add_cancel, one_smul]
    rw [← add_assoc, hones]
  have hconc : ∑ m : κ, θ m * Real.log (RCLike.re (1 + B m).det) ≤
      Real.log (RCLike.re (1 + ∑ m : κ, θ m • B m).det) := by
    rw [hlhs, hrhs_mat] at hjensen
    exact hjensen
  have hA_pd : (1 + ∑ m : κ, θ m • B m).PosDef :=
    PosDef.one.add_posSemidef (posSemidef_sum Finset.univ fun m _ ↦ (hB m).smul (hθ m))
  have hdiff_psd : ((1 + ∑ m : κ, B m) - (1 + ∑ m : κ, θ m • B m)).PosSemidef := by
    have hdiff_eq : (1 + ∑ m : κ, B m) - (1 + ∑ m : κ, θ m • B m) =
        ∑ m : κ, (1 - θ m) • B m := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [sub_smul, one_smul]
    rw [hdiff_eq]
    refine posSemidef_sum Finset.univ fun m _ ↦ (hB m).smul (sub_nonneg.mpr ?_)
    exact (Finset.single_le_sum (fun k _ ↦ hθ k) (Finset.mem_univ m)).trans hθ_sum
  exact hconc.trans (hA_pd.log_re_det_le_of_sub_posSemidef hdiff_psd)

end HermitianSICTelescoping

/-! ### Concrete Two-Dimensional Complex Hermitian Witnesses -/

section HermitianLogDetWitnesses

private def witnessVecZero : Fin 2 → ℂ := ![1, Complex.I]

private def witnessVecOne : Fin 2 → ℂ := ![1, -Complex.I]

private lemma det_finTwo_witness_one :
    (1 + vecMulVec witnessVecOne (star witnessVecOne) :
      Matrix (Fin 2) (Fin 2) ℂ).det = 3 := by
  rw [Matrix.det_fin_two]
  simp only [witnessVecOne, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, vecMulVec_apply, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_one, map_neg, Complex.conj_I,
    neg_neg]
  ring_nf
  simp only [Complex.I_sq]
  norm_num

private lemma det_finTwo_witness_zero :
    (1 + vecMulVec witnessVecZero (star witnessVecZero) :
      Matrix (Fin 2) (Fin 2) ℂ).det = 3 := by
  rw [Matrix.det_fin_two]
  simp only [witnessVecZero, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, vecMulVec_apply, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_one, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  norm_num

private lemma det_finTwo_witness_sum :
    (1 + (vecMulVec witnessVecZero (star witnessVecZero) +
      vecMulVec witnessVecOne (star witnessVecOne)) :
      Matrix (Fin 2) (Fin 2) ℂ).det = 9 := by
  rw [Matrix.det_fin_two]
  simp only [witnessVecZero, witnessVecOne, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, vecMulVec_apply, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_one, map_neg, Complex.conj_I,
    neg_neg]
  ring_nf
  simp only [Complex.I_sq]
  norm_num

/-- Concrete `Fin 2` complex Hermitian strict concavity witness: the non-diagonal complex Hermitian
matrices `A₁ = 1 + ![1, -I] ⊗ ![1, I]` and `A₂ = 1 + ![1, I] ⊗ ![1, -I]` are distinct,
positive definite, and satisfy
`(1 / 2) * log A₁.det.re + (1 / 2) * log A₂.det.re < log ((1 / 2) • A₁ + (1 / 2) • A₂).det.re`. -/
theorem strictConcave_log_det_re_witness_finTwo :
    let v₁ : Fin 2 → ℂ := ![1, -Complex.I]
    let v₂ : Fin 2 → ℂ := ![1, Complex.I]
    let A₁ : Matrix (Fin 2) (Fin 2) ℂ := 1 + vecMulVec v₁ (star v₁)
    let A₂ : Matrix (Fin 2) (Fin 2) ℂ := 1 + vecMulVec v₂ (star v₂)
    A₁.PosDef ∧ A₂.PosDef ∧ A₁ ≠ A₂ ∧
      (1 / 2 : ℝ) * Real.log A₁.det.re + (1 / 2 : ℝ) * Real.log A₂.det.re <
        Real.log ((1 / 2 : ℝ) • A₁ + (1 / 2 : ℝ) • A₂).det.re := by
  intro v₁ v₂ A₁ A₂
  have hA₁ : A₁.PosDef := PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star v₁)
  have hA₂ : A₂.PosDef := PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star v₂)
  have hne : A₁ ≠ A₂ := by
    intro h
    have h01 := congr_arg Complex.im (congr_fun₂ h 0 1)
    simp only [A₁, A₂, v₁, v₂, Matrix.add_apply,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), zero_add, vecMulVec_apply, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_neg, Complex.conj_I,
      neg_neg, one_mul, Complex.I_im, Complex.neg_im] at h01
    linarith
  exact ⟨hA₁, hA₂, hne,
    log_det_re_convex_combination_gt (A := A₁) (B := A₂) hA₁ hA₂ hne
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- Concrete `Fin 2` complex Hermitian SIC telescoping witness: for the orthogonal rank-one
complex Hermitian outer products `B 0 = ![1, I] ⊗ ![1, -I]` and `B 1 = ![1, -I] ⊗ ![1, I]`,
the SIC sum telescopes to `Real.log (1 + ∑ m : Fin 2, B m).det.re = Real.log 9`. -/
theorem sic_log_det_re_witness_finTwo :
    let v₀ : Fin 2 → ℂ := ![1, Complex.I]
    let v₁ : Fin 2 → ℂ := ![1, -Complex.I]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![vecMulVec v₀ (star v₀), vecMulVec v₁ (star v₁)]
    (∀ m, (B m).PosSemidef) ∧
      (∑ m : Fin 2, Real.log (1 + (1 + ∑ i ∈ Finset.Ioi m, B i)⁻¹ * B m).det.re =
        Real.log (1 + ∑ m : Fin 2, B m).det.re) ∧
      Real.log (1 + ∑ m : Fin 2, B m).det.re = Real.log 9 := by
  intro v₀ v₁ B
  have hB : ∀ m, (B m).PosSemidef := fun m ↦ by
    fin_cases m
    · exact posSemidef_vecMulVec_self_star v₀
    · exact posSemidef_vecMulVec_self_star v₁
  have hsic := log_det_re_one_add_sum_eq_sum_sic hB
  have htot : (1 + ∑ m : Fin 2, B m).det = 9 := by
    rw [Fin.sum_univ_two]
    exact det_finTwo_witness_sum
  refine ⟨hB, hsic, ?_⟩
  rw [htot]
  norm_num

/-- Concrete `Fin 2` complex Hermitian time-sharing witness: for the orthogonal rank-one outer
products `B` above and weights `θ = ![1 / 2, 1 / 2]`, the time-sharing bound holds strictly:
`∑ m : Fin 2, θ m * Real.log (1 + B m).det.re = Real.log 3 < Real.log 9`. -/
theorem timeSharing_log_det_re_witness_finTwo :
    let v₀ : Fin 2 → ℂ := ![1, Complex.I]
    let v₁ : Fin 2 → ℂ := ![1, -Complex.I]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![vecMulVec v₀ (star v₀), vecMulVec v₁ (star v₁)]
    let θ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ∑ m : Fin 2, θ m * Real.log (1 + B m).det.re ≤
        Real.log (1 + ∑ m : Fin 2, B m).det.re ∧
      ∑ m : Fin 2, θ m * Real.log (1 + B m).det.re <
        Real.log (1 + ∑ m : Fin 2, B m).det.re := by
  intro v₀ v₁ B θ
  have hB : ∀ m, (B m).PosSemidef := fun m ↦ by
    fin_cases m
    · exact posSemidef_vecMulVec_self_star v₀
    · exact posSemidef_vecMulVec_self_star v₁
  have hθ0 : ∀ m : Fin 2, 0 ≤ θ m := fun m ↦ by fin_cases m <;> norm_num [θ]
  have hθ1 : ∑ m : Fin 2, θ m ≤ 1 := by simp [Fin.sum_univ_two, θ]; norm_num
  have hle := sum_smul_log_det_re_one_add_le hθ0 hθ1 hB
  have h0 : (1 + B 0).det = 3 := det_finTwo_witness_zero
  have h1 : (1 + B 1).det = 3 := det_finTwo_witness_one
  have htot : (1 + ∑ m : Fin 2, B m).det = 9 := by
    rw [Fin.sum_univ_two]
    exact det_finTwo_witness_sum
  refine ⟨hle, ?_⟩
  rw [Fin.sum_univ_two]
  simp only [θ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h0, h1, htot]
  norm_num
  have hlt : Real.log 3 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end HermitianLogDetWitnesses

end Matrix
