module

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hankel Moment Matrices, Hankel--Hadamard Positivity, and Determinantal Projections

This module develops the determinantal theory of monic orthogonal polynomial systems under
standard Lean axioms: Hankel moment matrices `H_i^{(j)} = (m_{i + r + c})_{0 \le r, c < j}`
(factored onto `PaperLib.Polynomial.hankelMatrix`),
Hankel--Hadamard determinants `\Delta_i^{(j)} = \det H_i^{(j)}`, quadratic form representations,
Heine's determinantal representations for monic orthogonal polynomials and their squared norms,
strict positivity of `\Delta_0^{(j)}` and `\Delta_1^{(j)}`, and the determinantal formula for
orthonormal projections `\langle P_j / \sqrt{h_j}, \Psi \rangle`.

## Main declarations

* `Polynomial.hankelMomentMatrix`, `Polynomial.hankelMomentMatrix_eq_hankelMatrix`,
  `Polynomial.hankelMomentMatrix_zero_eq_hankelMatrix`, `Polynomial.hankelDet`,
  `Polynomial.hankelMomentMatrix_quadForm`:
  the shifted `j × j` Hankel moment matrix, its bridge to `PaperLib.Polynomial.hankelMatrix`,
  its determinant, and its quadratic form identity.
* `Polynomial.hankelPolyMatrix`, `Polynomial.hankelProjMatrix`: bordered `(j + 1) × (j + 1)`
  Hankel matrices for monic orthogonal polynomials and moment projections.
* `Polynomial.IsMonicOrthogonalOn.hankelPolyMatrix_det_eq`,
  `Polynomial.IsMonicOrthogonalOn.hankelDet_zero_succ_eq`,
  `Polynomial.IsMonicOrthogonalOn.hankelDet_zero_pos`,
  `Polynomial.IsMonicOrthogonalOn.eval_eq_hankelPolyMatrix_det_div`,
  `Polynomial.IsMonicOrthogonalOn.normSq_eq_hankelDet_div`: Heine's determinantal identities
  and Hankel--Hadamard positivity for monic orthogonal polynomial systems.
* `Polynomial.IsMonicOrthogonalOn.hankelDet_one_pos_ae`,
  `Polynomial.IsMonicOrthogonalOn.hankelDet_one_pos`: positivity of shifted Hankel--Hadamard
  determinants `\Delta_1^{(j)}` for nonnegative weights on `Set.Ioi 0`.
* `Polynomial.IsMonicOrthogonalOn.orthonormal_integral_eq_hankelProjMatrix_det_div`: determinantal
  representation of orthonormal projection integrals.
* `Polynomial.hankelDet_uniform_values`,
  `Polynomial.not_hankelDet_pos_of_zero_moments`,
  `Polynomial.not_hankelDet_one_pos_of_signed_weight`: positive non-vacuity and sharpness
  witnesses.

## References

* Carlos R. Handy, Daniel Vrinceanu, Rahul Gupta, *A Moments' Analysis of Quasi-Exactly Solvable
  Systems: A New Perspective on the Sextic Anharmonic and Bender-Dunne Potentials*,
  arXiv:1402.5868 (2014) (source licensed under CC BY 3.0).
-/

public section

open Finset MeasureTheory
open scoped Polynomial

namespace Polynomial

/-! ### Hankel moment matrices and Hankel--Hadamard determinants -/

/-- The `j × j` Hankel moment matrix `(m (i + r + c))_{0 ≤ r, c < j}` with index shift `i`,
factored onto `PaperLib.Polynomial.hankelMatrix` via the shifted `momentFunctional`. -/
@[expose] noncomputable def hankelMomentMatrix (m : ℕ → ℝ) (i j : ℕ) :
    Matrix (Fin j) (Fin j) ℝ :=
  PaperLib.Polynomial.hankelMatrix
    (PaperLib.Polynomial.momentFunctional fun k ↦ m (i + k)) j

/-- Bridge theorem: `hankelMomentMatrix m i j` coincides with `PaperLib.Polynomial.hankelMatrix`
of the `i`-shifted moment functional. -/
theorem hankelMomentMatrix_eq_hankelMatrix (m : ℕ → ℝ) (i j : ℕ) :
    hankelMomentMatrix m i j =
      PaperLib.Polynomial.hankelMatrix
        (PaperLib.Polynomial.momentFunctional fun k ↦ m (i + k)) j :=
  rfl

/-- Unshifted specialization: `hankelMomentMatrix m 0 j` coincides with
`PaperLib.Polynomial.hankelMatrix (PaperLib.Polynomial.momentFunctional m) j`. -/
theorem hankelMomentMatrix_zero_eq_hankelMatrix (m : ℕ → ℝ) (j : ℕ) :
    hankelMomentMatrix m 0 j =
      PaperLib.Polynomial.hankelMatrix (PaperLib.Polynomial.momentFunctional m) j := by
  simp [hankelMomentMatrix]

theorem hankelMomentMatrix_def (m : ℕ → ℝ) (i j : ℕ) :
    hankelMomentMatrix m i j = Matrix.of fun r c ↦ m (i + r.val + c.val) := by
  ext r c
  simp [hankelMomentMatrix, add_assoc]

@[simp, grind =]
theorem hankelMomentMatrix_apply (m : ℕ → ℝ) (i j : ℕ) (r c : Fin j) :
    hankelMomentMatrix m i j r c = m (i + r.val + c.val) := by
  simp [hankelMomentMatrix, add_assoc]

/-- The `j × j` Hankel--Hadamard determinant `\det (m (i + r + c))_{0 ≤ r, c < j}`. -/
@[expose] noncomputable def hankelDet (m : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (hankelMomentMatrix m i j).det

theorem hankelDet_def (m : ℕ → ℝ) (i j : ℕ) :
    hankelDet m i j = (hankelMomentMatrix m i j).det :=
  rfl

@[simp, grind =]
theorem hankelDet_zero (m : ℕ → ℝ) (i : ℕ) :
    hankelDet m i 0 = 1 := by
  simp [hankelDet_def]

@[simp, grind =]
theorem hankelDet_one (m : ℕ → ℝ) (i : ℕ) :
    hankelDet m i 1 = m i := by
  simp [hankelDet_def]

/-- Quadratic form identity for Hankel moment matrices: if `m k = ∫ x in s, x ^ k * w x` for all
`k`, then `∑ r, ∑ c, v r * hankelMomentMatrix m i j r c * v c` equals
`∫ x in s, (∑ r, v r * x ^ r) ^ 2 * (x ^ i * w x)`. -/
theorem hankelMomentMatrix_quadForm {s : Set ℝ} {w : ℝ → ℝ} {m : ℕ → ℝ}
    (hInt : ∀ k, IntegrableOn (fun x ↦ x ^ k * w x) s)
    (hm : ∀ k, m k = ∫ x in s, x ^ k * w x) (i j : ℕ) (v : Fin j → ℝ) :
    ∑ r : Fin j, ∑ c : Fin j, v r * hankelMomentMatrix m i j r c * v c =
      ∫ x in s, (∑ r : Fin j, v r * x ^ r.val) ^ 2 * (x ^ i * w x) := by
  have hterm : ∀ r c : Fin j,
      v r * hankelMomentMatrix m i j r c * v c =
        ∫ x in s, (v r * v c) * (x ^ (i + r.val + c.val) * w x) := by
    intro r c
    rw [hankelMomentMatrix_apply, hm (i + r.val + c.val), mul_right_comm, ← integral_const_mul]
  simp_rw [hterm]
  have hsum_c : ∀ r : Fin j,
      ∑ c : Fin j, ∫ x in s, (v r * v c) * (x ^ (i + r.val + c.val) * w x) =
        ∫ x in s, ∑ c : Fin j, (v r * v c) * (x ^ (i + r.val + c.val) * w x) := by
    intro r
    exact (integral_finsetSum Finset.univ fun c _ ↦
      (hInt (i + r.val + c.val)).const_mul (v r * v c)).symm
  simp_rw [hsum_c]
  rw [← integral_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun c _ ↦ (hInt (i + r.val + c.val)).const_mul (v r * v c)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  calc
    ∑ r : Fin j, ∑ c : Fin j, (v r * v c) * (x ^ (i + r.val + c.val) * w x)
        = (∑ r : Fin j, ∑ c : Fin j, (v r * x ^ r.val) * (v c * x ^ c.val)) * (x ^ i * w x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [pow_add, pow_add]
      ring
    _ = ((∑ r : Fin j, v r * x ^ r.val) * (∑ c : Fin j, v c * x ^ c.val)) * (x ^ i * w x) := by
      rw [Finset.sum_mul_sum]
    _ = (∑ r : Fin j, v r * x ^ r.val) ^ 2 * (x ^ i * w x) := by
      rw [sq]

/-! ### Bordered Hankel polynomial and projection matrices -/

/-- The `(j + 1) × (j + 1)` bordered Hankel polynomial matrix whose first `j` rows are the moments
`m (r + c)` and whose last row is the monomial basis `x ^ c`. -/
@[expose] def hankelPolyMatrix (m : ℕ → ℝ) (j : ℕ) (x : ℝ) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
  Matrix.of fun r c ↦ if r.val < j then m (r.val + c.val) else x ^ c.val

theorem hankelPolyMatrix_def (m : ℕ → ℝ) (j : ℕ) (x : ℝ) :
    hankelPolyMatrix m j x =
      Matrix.of fun r c ↦ if r.val < j then m (r.val + c.val) else x ^ c.val :=
  rfl

@[simp, grind =]
theorem hankelPolyMatrix_apply_lt (m : ℕ → ℝ) (j : ℕ) (x : ℝ)
    {r : Fin (j + 1)} (hr : r.val < j) (c : Fin (j + 1)) :
    hankelPolyMatrix m j x r c = m (r.val + c.val) := by
  simp [hankelPolyMatrix, hr]

@[simp, grind =]
theorem hankelPolyMatrix_apply_last (m : ℕ → ℝ) (j : ℕ) (x : ℝ) (c : Fin (j + 1)) :
    hankelPolyMatrix m j x (Fin.last j) c = x ^ c.val := by
  simp [hankelPolyMatrix]

/-- The `(j + 1) × (j + 1)` bordered Hankel projection matrix whose first `j` rows are the moments
`m (r + c)` and whose last row is the target moment sequence `μ c`. -/
@[expose] def hankelProjMatrix (m μ : ℕ → ℝ) (j : ℕ) : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ :=
  Matrix.of fun r c ↦ if r.val < j then m (r.val + c.val) else μ c.val

theorem hankelProjMatrix_def (m μ : ℕ → ℝ) (j : ℕ) :
    hankelProjMatrix m μ j =
      Matrix.of fun r c ↦ if r.val < j then m (r.val + c.val) else μ c.val :=
  rfl

@[simp, grind =]
theorem hankelProjMatrix_apply_lt (m μ : ℕ → ℝ) (j : ℕ)
    {r : Fin (j + 1)} (hr : r.val < j) (c : Fin (j + 1)) :
    hankelProjMatrix m μ j r c = m (r.val + c.val) := by
  simp [hankelProjMatrix, hr]

@[simp, grind =]
theorem hankelProjMatrix_apply_last (m μ : ℕ → ℝ) (j : ℕ) (c : Fin (j + 1)) :
    hankelProjMatrix m μ j (Fin.last j) c = μ c.val := by
  simp [hankelProjMatrix]

/-! ### Private determinantal and polynomial helpers -/

private noncomputable def hankelMinorCoeff (m : ℕ → ℝ) (j : ℕ) (c : Fin (j + 1)) : ℝ :=
  (-1) ^ (j + c.val) *
    ((hankelPolyMatrix m j 0).submatrix (Fin.last j).succAbove c.succAbove).det

private lemma hankelPolyMatrix_submatrix_eq (m : ℕ → ℝ) (j : ℕ) (x : ℝ) (c : Fin (j + 1)) :
    (hankelPolyMatrix m j x).submatrix (Fin.last j).succAbove c.succAbove =
      (hankelPolyMatrix m j 0).submatrix (Fin.last j).succAbove c.succAbove := by
  ext r k
  simp only [Matrix.submatrix_apply, Fin.succAbove_last]
  rw [hankelPolyMatrix_apply_lt m j x r.isLt, hankelPolyMatrix_apply_lt m j 0 r.isLt]

private lemma hankelPolyMatrix_det_eq_sum (m : ℕ → ℝ) (j : ℕ) (x : ℝ) :
    (hankelPolyMatrix m j x).det =
      ∑ c : Fin (j + 1), hankelMinorCoeff m j c * x ^ c.val := by
  rw [Matrix.det_succ_row (hankelPolyMatrix m j x) (Fin.last j)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Fin.val_last, hankelPolyMatrix_apply_last, hankelPolyMatrix_submatrix_eq,
    hankelMinorCoeff]
  ring

private lemma hankelPolyMatrix_updateRow_last_det_eq_sum (m : ℕ → ℝ) (j : ℕ)
    (row : Fin (j + 1) → ℝ) :
    ((hankelPolyMatrix m j 0).updateRow (Fin.last j) row).det =
      ∑ c : Fin (j + 1), hankelMinorCoeff m j c * row c := by
  rw [Matrix.det_succ_row ((hankelPolyMatrix m j 0).updateRow (Fin.last j) row) (Fin.last j)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hsub : ((hankelPolyMatrix m j 0).updateRow (Fin.last j) row).submatrix
      (Fin.last j).succAbove c.succAbove =
      (hankelPolyMatrix m j 0).submatrix (Fin.last j).succAbove c.succAbove := by
    ext r k
    simp only [Matrix.submatrix_apply, Fin.succAbove_last]
    exact congrFun (Matrix.updateRow_ne (Fin.castSucc_lt_last r).ne) _
  simp only [Fin.val_last, Matrix.updateRow_self, hsub, hankelMinorCoeff]
  ring

private lemma hankelMinorCoeff_last (m : ℕ → ℝ) (j : ℕ) :
    hankelMinorCoeff m j (Fin.last j) = hankelDet m 0 j := by
  have hsign : (-1 : ℝ) ^ (j + (Fin.last j : ℕ)) = 1 := by
    simp only [Fin.val_last]
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsub : (hankelPolyMatrix m j 0).submatrix (Fin.last j).succAbove (Fin.last j).succAbove =
      hankelMomentMatrix m 0 j := by
    ext r k
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, hankelMomentMatrix_apply, zero_add]
    exact hankelPolyMatrix_apply_lt m j 0 r.isLt (Fin.castSucc k)
  rw [hankelMinorCoeff, hsign, one_mul, hsub, hankelDet_def]

private noncomputable def hankelBorderPoly (m : ℕ → ℝ) (j : ℕ) : ℝ[X] :=
  ∑ c : Fin (j + 1), C (hankelMinorCoeff m j c) * X ^ c.val

private lemma hankelBorderPoly_eval (m : ℕ → ℝ) (j : ℕ) (x : ℝ) :
    (hankelBorderPoly m j).eval x = (hankelPolyMatrix m j x).det := by
  rw [hankelBorderPoly, eval_finsetSum]
  simp_rw [eval_mul, eval_C, eval_pow, eval_X]
  exact (hankelPolyMatrix_det_eq_sum m j x).symm

private lemma hankelBorderPoly_natDegree_le (m : ℕ → ℝ) (j : ℕ) :
    (hankelBorderPoly m j).natDegree ≤ j := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [hankelBorderPoly, ← lcoeff_apply (R := ℝ), map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hc : k ≠ c.val := by omega
  simp [hc]

private lemma hankelBorderPoly_coeff_self (m : ℕ → ℝ) (j : ℕ) :
    (hankelBorderPoly m j).coeff j = hankelDet m 0 j := by
  rw [hankelBorderPoly, ← lcoeff_apply (R := ℝ), map_sum]
  simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single (Fin.last j)]
  · simp [hankelMinorCoeff_last]
  · intro c _ hc
    have hne : j ≠ c.val := fun h ↦ hc (Fin.ext h.symm)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ (Fin.last j)) hmem

private lemma integral_hankelPolyMatrix_det_mul {s : Set ℝ} (m : ℕ → ℝ) (j : ℕ)
    {g : ℝ → ℝ} {ν : Fin (j + 1) → ℝ}
    (hg : ∀ c : Fin (j + 1), IntegrableOn (fun x ↦ x ^ c.val * g x) s)
    (hν : ∀ c : Fin (j + 1), ν c = ∫ x in s, x ^ c.val * g x) :
    ∫ x in s, (hankelPolyMatrix m j x).det * g x =
      ((hankelPolyMatrix m j 0).updateRow (Fin.last j) ν).det := by
  have hfun : (fun x ↦ (hankelPolyMatrix m j x).det * g x) =
      fun x ↦ ∑ c : Fin (j + 1), hankelMinorCoeff m j c * (x ^ c.val * g x) := by
    ext x
    rw [hankelPolyMatrix_det_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hfun, integral_finsetSum Finset.univ fun c _ ↦ (hg c).const_mul (hankelMinorCoeff m j c)]
  simp_rw [integral_const_mul, ← hν]
  exact (hankelPolyMatrix_updateRow_last_det_eq_sum m j ν).symm

private lemma hankelPolyMatrix_updateRow_last_eq_momentMatrix (m : ℕ → ℝ) (j : ℕ) :
    (hankelPolyMatrix m j 0).updateRow (Fin.last j) (fun c ↦ m (j + c.val)) =
      hankelMomentMatrix m 0 (j + 1) := by
  ext r c
  rw [hankelMomentMatrix_apply, zero_add]
  rcases eq_or_ne r (Fin.last j) with rfl | hr
  · simp
  · have hlt : r.val < j := lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) (fun h ↦ hr (Fin.ext h))
    rw [Matrix.updateRow_ne hr, hankelPolyMatrix_apply_lt m j 0 hlt]

private lemma hankelPolyMatrix_updateRow_last_eq_projMatrix (m μ : ℕ → ℝ) (j : ℕ) :
    (hankelPolyMatrix m j 0).updateRow (Fin.last j) (fun c ↦ μ c.val) =
      hankelProjMatrix m μ j := by
  ext r c
  rcases eq_or_ne r (Fin.last j) with rfl | hr
  · simp
  · have hlt : r.val < j := lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) (fun h ↦ hr (Fin.ext h))
    rw [Matrix.updateRow_ne hr, hankelPolyMatrix_apply_lt m j 0 hlt,
      hankelProjMatrix_apply_lt m μ j hlt]

/-! ### Determinantal orthogonal polynomial, norm, positivity, and projection theorems -/

namespace IsMonicOrthogonalOn

section Hankel

variable {s : Set ℝ} {w : ℝ → ℝ} {P : ℕ → ℝ[X]} {h : ℕ → ℝ}
  (hO : IsMonicOrthogonalOn s w P h)

include hO

private lemma integral_pow_mul_hankelPolyMatrix_det_eq_zero {m : ℕ → ℝ}
    (hm : ∀ k, m k = ∫ x in s, x ^ k * w x) {j r : ℕ} (hrj : r < j) :
    ∫ x in s, x ^ r * (hankelPolyMatrix m j x).det * w x = 0 := by
  have hcomm : (fun x ↦ x ^ r * (hankelPolyMatrix m j x).det * w x) =
      fun x ↦ (hankelPolyMatrix m j x).det * (x ^ r * w x) := by
    ext x
    ring
  rw [hcomm]
  have hg : ∀ c : Fin (j + 1), IntegrableOn (fun x ↦ x ^ c.val * (x ^ r * w x)) s := by
    intro c
    have heq : (fun x ↦ x ^ c.val * (x ^ r * w x)) = fun x ↦ x ^ (r + c.val) * w x := by
      ext x
      rw [pow_add]
      ring
    rw [heq]
    exact hO.integrableOn_pow_mul_weight (r + c.val)
  have hν : ∀ c : Fin (j + 1), m (r + c.val) = ∫ x in s, x ^ c.val * (x ^ r * w x) := by
    intro c
    have heq : (fun x ↦ x ^ c.val * (x ^ r * w x)) = fun x ↦ x ^ (r + c.val) * w x := by
      ext x
      rw [pow_add]
      ring
    rw [heq, hm (r + c.val)]
  rw [integral_hankelPolyMatrix_det_mul m j hg hν]
  let r' : Fin (j + 1) := ⟨r, Nat.lt_succ_of_lt hrj⟩
  have hr'_ne : r' ≠ Fin.last j := fun heq ↦ hrj.ne (congrArg Fin.val heq)
  refine Matrix.det_zero_of_row_eq hr'_ne ?_
  ext c
  rw [Matrix.updateRow_ne hr'_ne, Matrix.updateRow_self, hankelPolyMatrix_apply_lt m j 0 hrj]

/-- Heine's determinantal identity: the determinant of the bordered Hankel matrix
`hankelPolyMatrix m j x` equals `hankelDet m 0 j * (P j).eval x`. -/
theorem hankelPolyMatrix_det_eq {m : ℕ → ℝ} (hm : ∀ k, m k = ∫ x in s, x ^ k * w x)
    (j : ℕ) (x : ℝ) :
    (hankelPolyMatrix m j x).det = hankelDet m 0 j * (P j).eval x := by
  let Q : ℝ[X] := hankelBorderPoly m j
  let D : ℝ := hankelDet m 0 j
  let R : ℝ[X] := Q - C D * P j
  have hR_zero : R = 0 := by
    have hcoeff_ge : ∀ k, j ≤ k → R.coeff k = 0 := by
      intro k hk
      simp only [R, coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le hk with hkj | hlt
      · subst hkj
        have hP1 : (P j).coeff j = 1 := by
          have := (hO.monic j).coeff_natDegree
          rwa [hO.natDegree j] at this
        rw [hankelBorderPoly_coeff_self, hP1, mul_one, sub_self]
      · have hQk : Q.coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hankelBorderPoly_natDegree_le m j) hlt)
        have hPk : (P j).coeff k = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [hO.natDegree j]; exact hlt)
        rw [hQk, hPk, mul_zero, sub_zero]
    cases j with
    | zero =>
      have hdeg0 : R.natDegree = 0 := Nat.le_zero.mp
        (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hcoeff_ge k (Nat.zero_le k))
      rw [eq_C_of_natDegree_eq_zero hdeg0, hcoeff_ge 0 (le_refl 0), map_zero]
    | succ n =>
      have hdeg_le : R.natDegree ≤ n :=
        natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ hcoeff_ge k hk
      rw [hO.eq_sum_proj R n hdeg_le]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : i < n + 1 := Finset.mem_range.mp hi
      have hint : ∫ y in s, R.eval y * (P i).eval y * w y = 0 := by
        have hsub : (fun y ↦ R.eval y * (P i).eval y * w y) =
            fun y ↦ (P i).eval y * Q.eval y * w y -
              D * ((P i).eval y * (P (n + 1)).eval y * w y) := by
          ext y
          simp only [R, eval_sub, eval_mul, eval_C]
          ring
        rw [hsub, integral_sub]
        · have h1 : ∫ y in s, (P i).eval y * Q.eval y * w y = 0 := by
            have hsum : (fun y ↦ (P i).eval y * Q.eval y * w y) =
                fun y ↦ ∑ r ∈ Finset.range (i + 1),
                  (P i).coeff r * (y ^ r * (hankelPolyMatrix m (n + 1) y).det * w y) := by
              ext y
              conv_lhs => rw [(P i).eval_eq_sum_range, hO.natDegree i]
              rw [hankelBorderPoly_eval, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              ring
            rw [hsum, integral_finsetSum]
            · refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hrj : r < n + 1 := Nat.lt_of_lt_of_le (Finset.mem_range.mp hr) hij
              rw [integral_const_mul,
                hO.integral_pow_mul_hankelPolyMatrix_det_eq_zero hm hrj, mul_zero]
            · intro r _
              have hint_r : IntegrableOn
                  (fun y ↦ y ^ r * (hankelPolyMatrix m (n + 1) y).det * w y) s := by
                have heq : (fun y ↦ y ^ r * (hankelPolyMatrix m (n + 1) y).det * w y) =
                    fun y ↦ (X ^ r * Q).eval y * w y := by
                  ext y
                  simp only [eval_mul, eval_pow, eval_X, Q, hankelBorderPoly_eval]
                rw [heq]
                exact hO.integrableOn_eval_mul_weight (X ^ r * Q)
              exact hint_r.const_mul ((P i).coeff r)
          have h2 : ∫ y in s, (P i).eval y * (P (n + 1)).eval y * w y = 0 :=
            hO.integral_mul_eq_zero (Nat.ne_of_lt hij)
          rw [integral_const_mul, h1, h2, mul_zero, sub_zero]
        · have heq : (fun y ↦ (P i).eval y * Q.eval y * w y) =
              fun y ↦ (P i * Q).eval y * w y := by
            ext y
            simp only [eval_mul]
          rw [heq]
          exact hO.integrableOn_eval_mul_weight (P i * Q)
        · exact (hO.integrable i (n + 1)).const_mul D
      rw [hint]
      simp
  have hQ_eq : Q = C D * P j := sub_eq_zero.mp hR_zero
  have heval := congrArg (eval x) hQ_eq
  simpa [Q, D, hankelBorderPoly_eval] using heval

/-- Recursive determinant identity: `hankelDet m 0 (j + 1) = hankelDet m 0 j * h j`. -/
theorem hankelDet_zero_succ_eq {m : ℕ → ℝ} (hm : ∀ k, m k = ∫ x in s, x ^ k * w x) (j : ℕ) :
    hankelDet m 0 (j + 1) = hankelDet m 0 j * h j := by
  have hg : ∀ c : Fin (j + 1), IntegrableOn (fun x ↦ x ^ c.val * (x ^ j * w x)) s := by
    intro c
    have heq : (fun x ↦ x ^ c.val * (x ^ j * w x)) = fun x ↦ x ^ (j + c.val) * w x := by
      ext x
      rw [pow_add]
      ring
    rw [heq]
    exact hO.integrableOn_pow_mul_weight (j + c.val)
  have hν : ∀ c : Fin (j + 1), m (j + c.val) = ∫ x in s, x ^ c.val * (x ^ j * w x) := by
    intro c
    have heq : (fun x ↦ x ^ c.val * (x ^ j * w x)) = fun x ↦ x ^ (j + c.val) * w x := by
      ext x
      rw [pow_add]
      ring
    rw [heq, hm (j + c.val)]
  have h1 : ∫ x in s, (hankelPolyMatrix m j x).det * (x ^ j * w x) = hankelDet m 0 (j + 1) := by
    rw [integral_hankelPolyMatrix_det_mul m j hg hν,
      hankelPolyMatrix_updateRow_last_eq_momentMatrix, hankelDet_def]
  have h2 : ∫ x in s, (hankelPolyMatrix m j x).det * (x ^ j * w x) = hankelDet m 0 j * h j := by
    have heq : (fun x ↦ (hankelPolyMatrix m j x).det * (x ^ j * w x)) =
        fun x ↦ hankelDet m 0 j * (x ^ j * (P j).eval x * w x) := by
      ext x
      rw [hO.hankelPolyMatrix_det_eq hm j x]
      ring
    rw [heq, integral_const_mul, hO.integral_pow_mul_eq_normSq j]
  exact h1.symm.trans h2

/-- Strict positivity of all principal Hankel--Hadamard determinants `hankelDet m 0 j`. -/
theorem hankelDet_zero_pos {m : ℕ → ℝ} (hm : ∀ k, m k = ∫ x in s, x ^ k * w x) (j : ℕ) :
    0 < hankelDet m 0 j := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [hO.hankelDet_zero_succ_eq hm n]
    exact mul_pos ih (hO.normSq_pos n)

/-- Heine's determinantal formula for the monic orthogonal polynomial `(P j).eval x`. -/
theorem eval_eq_hankelPolyMatrix_det_div {m : ℕ → ℝ}
    (hm : ∀ k, m k = ∫ x in s, x ^ k * w x) (j : ℕ) (x : ℝ) :
    (P j).eval x = (hankelPolyMatrix m j x).det / hankelDet m 0 j := by
  rw [hO.hankelPolyMatrix_det_eq hm j x,
    mul_div_cancel_left₀ _ (hO.hankelDet_zero_pos hm j).ne']

/-- Determinantal ratio for the squared norm `h j = hankelDet m 0 (j + 1) / hankelDet m 0 j`. -/
theorem normSq_eq_hankelDet_div {m : ℕ → ℝ} (hm : ∀ k, m k = ∫ x in s, x ^ k * w x) (j : ℕ) :
    h j = hankelDet m 0 (j + 1) / hankelDet m 0 j := by
  rw [hO.hankelDet_zero_succ_eq hm j,
    mul_div_cancel_left₀ _ (hO.hankelDet_zero_pos hm j).ne']

/-- Almost-everywhere version of `hankelDet_one_pos`: if `s ⊆ Set.Ioi 0` and `0 ≤ w x` almost
everywhere on `s`, then all shifted Hankel--Hadamard determinants `hankelDet m 1 j` are strictly
positive. -/
theorem hankelDet_one_pos_ae {m : ℕ → ℝ} (hm : ∀ k, m k = ∫ x in s, x ^ k * w x)
    (hs : s ⊆ Set.Ioi 0) (hw : ∀ᵐ x ∂volume.restrict s, 0 ≤ w x) (j : ℕ) :
    0 < hankelDet m 1 j := by
  let w₁ : ℝ → ℝ := fun x ↦ x * w x
  have hInt₁ : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * w₁ x) s := by
    intro k
    have heq : (fun x ↦ x ^ k * w₁ x) = fun x ↦ x ^ (k + 1) * w x := by
      ext x
      simp only [w₁, pow_succ]
      ring
    rw [heq]
    exact hO.integrableOn_pow_mul_weight (k + 1)
  have hx_pos : ∀ᵐ x ∂volume.restrict s, 0 < x :=
    ae_restrict_of_ae_restrict_of_subset hs (ae_restrict_mem measurableSet_Ioi)
  have hPos₁ : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in s, (Q.eval x) ^ 2 * w₁ x := by
    intro Q hQ
    have hIntQ : IntegrableOn (fun x ↦ (Q.eval x) ^ 2 * w₁ x) s := by
      have heq : (fun x ↦ (Q.eval x) ^ 2 * w₁ x) = fun x ↦ (Q ^ 2 * X).eval x * w x := by
        ext x
        simp only [w₁, eval_mul, eval_pow, eval_X]
        ring
      rw [heq]
      exact hO.integrableOn_eval_mul_weight (Q ^ 2 * X)
    have hnonneg : ∀ᵐ x ∂volume.restrict s, 0 ≤ (Q.eval x) ^ 2 * w₁ x := by
      filter_upwards [hx_pos, hw] with x hx hwx
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hx.le hwx)
    have hint_nonneg : 0 ≤ ∫ x in s, (Q.eval x) ^ 2 * w₁ x := integral_nonneg_of_ae hnonneg
    by_contra! hle
    have hint0 : ∫ x in s, (Q.eval x) ^ 2 * w₁ x = 0 := le_antisymm hle hint_nonneg
    have hae0 : ∀ᵐ x ∂volume.restrict s, (Q.eval x) ^ 2 * w₁ x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hIntQ).mp hint0
    have hroots_null : (volume.restrict s) (Q.roots.toFinset : Set ℝ) = 0 :=
      le_antisymm ((Measure.restrict_apply_le s _).trans
        (Q.roots.toFinset.finite_toSet.measure_zero volume).le) zero_le
    have hQ_ne0 : ∀ᵐ x ∂volume.restrict s, Q.eval x ≠ 0 := by
      rw [ae_iff]
      have hsub : {x : ℝ | ¬ Q.eval x ≠ 0} ⊆ (Q.roots.toFinset : Set ℝ) := by
        intro x hx
        simp only [Set.mem_ofPred_eq, not_not] at hx
        simp [Multiset.mem_toFinset, mem_roots hQ, hx]
      exact measure_mono_null hsub hroots_null
    have hw_zero : ∀ᵐ x ∂volume.restrict s, w x = 0 := by
      filter_upwards [hx_pos, hQ_ne0, hae0] with x hx hQx hprod
      have hfac : (Q.eval x) ^ 2 * x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hQx) hx.ne'
      have hprod' : ((Q.eval x) ^ 2 * x) * w x = 0 := by
        simpa [w₁, mul_assoc] using hprod
      exact (mul_eq_zero.mp hprod').resolve_left hfac
    have hh0 : h 0 = 0 := by
      rw [← hO.integral_sq_eq 0, hO.poly_zero_eq_one]
      have hzero_ae : (fun x ↦ ((1 : ℝ[X]).eval x) ^ 2 * w x) =ᵐ[volume.restrict s]
          fun _ ↦ 0 := by
        filter_upwards [hw_zero] with x hwx
        simp [hwx]
      rw [integral_congr_ae hzero_ae, integral_zero]
    exact (hO.normSq_pos 0).ne' hh0
  have hO₁ := isMonicOrthogonalOn_gramSchmidt s w₁ hInt₁ hPos₁
  let m₁ : ℕ → ℝ := fun k ↦ m (1 + k)
  have hm₁ : ∀ k, m₁ k = ∫ x in s, x ^ k * w₁ x := by
    intro k
    have heq : (fun x ↦ x ^ k * w₁ x) = fun x ↦ x ^ (1 + k) * w x := by
      ext x
      simp only [w₁, pow_add, pow_one]
      ring
    rw [heq]
    exact hm (1 + k)
  have hmat : hankelMomentMatrix m 1 j = hankelMomentMatrix m₁ 0 j := by
    ext r c
    simp [m₁, add_assoc]
  rw [hankelDet_def, hmat, ← hankelDet_def]
  exact hO₁.hankelDet_zero_pos hm₁ j

/-- If `s ⊆ Set.Ioi 0` and the weight `w` is nonnegative on `s`, then all shifted
Hankel--Hadamard determinants `hankelDet m 1 j` are strictly positive. -/
theorem hankelDet_one_pos {m : ℕ → ℝ} (hm : ∀ k, m k = ∫ x in s, x ^ k * w x)
    (hs : s ⊆ Set.Ioi 0) (hw : ∀ x ∈ s, 0 ≤ w x) (j : ℕ) :
    0 < hankelDet m 1 j := by
  have hw_int : Integrable (fun x ↦ w x) (volume.restrict s) := by
    have h0 : IntegrableOn (fun x ↦ (P 0).eval x * (P 0).eval x * w x) s := hO.integrable 0 0
    have heq : (fun x ↦ (P 0).eval x * (P 0).eval x * w x) = fun x ↦ w x := by
      ext x
      simp [hO.poly_zero_eq_one]
    rwa [heq] at h0
  have hmeas : AEMeasurable w (volume.restrict s) := hw_int.aestronglyMeasurable.aemeasurable
  let g : ℝ → ℝ := hmeas.mk w
  have hg_meas : Measurable g := hmeas.measurable_mk
  have hwg : w =ᵐ[volume.restrict s] g := hmeas.ae_eq_mk
  let M : Set ℝ := toMeasurable (volume.restrict s) {x : ℝ | w x ≠ g x}
  have hM_meas : MeasurableSet M := measurableSet_toMeasurable _ _
  have hM_sub : {x : ℝ | w x ≠ g x} ⊆ M := subset_toMeasurable _ _
  have hM_null : (volume.restrict s) M = 0 :=
    (measure_toMeasurable _).trans (ae_iff.mp hwg)
  let E : Set ℝ := {x : ℝ | g x < 0} \ M
  have hE_meas : MeasurableSet E := (hg_meas measurableSet_Iio).diff hM_meas
  have hEs : E ∩ s = ∅ := by
    ext x
    simp only [E, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro ⟨hgx, hxM⟩ hxs
    have hxg : w x = g x := by
      by_contra hne
      exact hxM (hM_sub hne)
    linarith [hw x hxs]
  have hE_null : (volume.restrict s) E = 0 := by
    rw [Measure.restrict_apply hE_meas, hEs, measure_empty]
  have hw_ae : ∀ᵐ x ∂volume.restrict s, 0 ≤ w x := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ 0 ≤ w x} ⊆ M ∪ E := by
      intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      by_cases hxM : x ∈ M
      · exact Or.inl hxM
      · have hxg : w x = g x := by
          by_contra hne
          exact hxM (hM_sub hne)
        refine Or.inr ⟨?_, hxM⟩
        simp only [Set.mem_ofPred_eq, ← hxg]
        exact hx
    exact measure_mono_null hsub (measure_union_null hM_null hE_null)
  exact hO.hankelDet_one_pos_ae hm hs hw_ae j

/-- Determinantal formula for the orthonormal projection integral
`(h j)⁻¹/² * ∫ x in s, P_j(x) Ψ(x)` when `Ψ` has moments `μ k = ∫ x in s, x ^ k * Ψ x` for
all `k ≤ j`. -/
theorem orthonormal_integral_eq_hankelProjMatrix_det_div {m μ : ℕ → ℝ} {Ψ : ℝ → ℝ}
    {j : ℕ} (hm : ∀ k, m k = ∫ x in s, x ^ k * w x)
    (hΨ : ∀ k ≤ j, IntegrableOn (fun x ↦ x ^ k * Ψ x) s)
    (hμ : ∀ k ≤ j, μ k = ∫ x in s, x ^ k * Ψ x) :
    (Real.sqrt (h j))⁻¹ * ∫ x in s, (P j).eval x * Ψ x =
      (hankelProjMatrix m μ j).det /
        Real.sqrt (hankelDet m 0 j * hankelDet m 0 (j + 1)) := by
  have hg : ∀ c : Fin (j + 1), IntegrableOn (fun x ↦ x ^ c.val * Ψ x) s :=
    fun c ↦ hΨ c.val (Nat.le_of_lt_succ c.isLt)
  have hν : ∀ c : Fin (j + 1), μ c.val = ∫ x in s, x ^ c.val * Ψ x :=
    fun c ↦ hμ c.val (Nat.le_of_lt_succ c.isLt)
  have h1 : ∫ x in s, (hankelPolyMatrix m j x).det * Ψ x = (hankelProjMatrix m μ j).det := by
    rw [integral_hankelPolyMatrix_det_mul m j hg hν,
      hankelPolyMatrix_updateRow_last_eq_projMatrix]
  have h2 : ∫ x in s, (hankelPolyMatrix m j x).det * Ψ x =
      hankelDet m 0 j * ∫ x in s, (P j).eval x * Ψ x := by
    have heq : (fun x ↦ (hankelPolyMatrix m j x).det * Ψ x) =
        fun x ↦ hankelDet m 0 j * ((P j).eval x * Ψ x) := by
      ext x
      rw [hO.hankelPolyMatrix_det_eq hm j x, mul_assoc]
    rw [heq, integral_const_mul]
  have hdet_eq : (hankelProjMatrix m μ j).det =
      hankelDet m 0 j * ∫ x in s, (P j).eval x * Ψ x :=
    h1.symm.trans h2
  have hD_pos : 0 < hankelDet m 0 j := hO.hankelDet_zero_pos hm j
  have hsqrt : Real.sqrt (hankelDet m 0 j * hankelDet m 0 (j + 1)) =
      hankelDet m 0 j * Real.sqrt (h j) := by
    rw [hO.hankelDet_zero_succ_eq hm j, ← mul_assoc, ← sq,
      Real.sqrt_mul (sq_nonneg (hankelDet m 0 j)), Real.sqrt_sq hD_pos.le]
  rw [hdet_eq, hsqrt, mul_div_mul_left _ _ hD_pos.ne', div_eq_inv_mul]

end Hankel

end IsMonicOrthogonalOn

/-! ### Non-vacuity witnesses -/

private lemma integral_Ioo_zero_one_pow (k : ℕ) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * (1 : ℝ) = 1 / ((k : ℝ) + 1) := by
  simp_rw [mul_one]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) * ((k : ℝ) + 1)⁻¹) (x ^ k) x := by
    intro x _
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    convert (hasDerivAt_pow (k + 1) x).mul_const ((k : ℝ) + 1)⁻¹ using 1
    push_cast
    field_simp [hk1]
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ k) volume 0 1 :=
    (continuous_pow k).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- Exact values `1`, `1`, `1 / 12` of the principal Hankel--Hadamard determinants `hankelDet m 0 j`
for `j = 0, 1, 2` under the uniform weight `w = 1` on `Set.Ioo (0 : ℝ) 1`. -/
theorem hankelDet_uniform_values :
    let m : ℕ → ℝ := fun k ↦ ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * (1 : ℝ)
    hankelDet m 0 0 = 1 ∧ hankelDet m 0 1 = 1 ∧ hankelDet m 0 2 = 1 / 12 := by
  intro m
  have hm : ∀ k, m k = 1 / ((k : ℝ) + 1) := integral_Ioo_zero_one_pow
  refine ⟨by simp, ?_, ?_⟩
  · rw [hankelDet_one, hm 0]
    norm_num
  · rw [hankelDet_def, Matrix.det_fin_two]
    simp only [hankelMomentMatrix_apply, Fin.val_zero, Fin.val_one, zero_add, add_zero]
    rw [hm 0, hm 1, hm 2]
    norm_num

/-- Positive non-vacuity witness: for the uniform weight `w = 1` on `Set.Ioo (0 : ℝ) 1`, the
principal Hankel--Hadamard determinants `hankelDet m 0 j` for `j = 0, 1, 2` are strictly
positive. -/
example :
    let m : ℕ → ℝ := fun k ↦ ∫ x in Set.Ioo (0 : ℝ) 1, x ^ k * (1 : ℝ)
    0 < hankelDet m 0 0 ∧ 0 < hankelDet m 0 1 ∧ 0 < hankelDet m 0 2 := by
  rcases hankelDet_uniform_values with ⟨h0, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- For the identically zero moment sequence, the `1 × 1` Hankel--Hadamard determinant vanishes. -/
theorem hankelDet_zero_moments_one :
    hankelDet (fun _ ↦ 0) 0 1 = 0 := by
  simp

/-- Negative non-vacuity witness: the identically zero moment sequence fails Hankel--Hadamard
positivity at order `j = 1`. -/
theorem not_hankelDet_pos_of_zero_moments :
    ¬ 0 < hankelDet (fun _ ↦ 0) 0 1 := by
  simp

private noncomputable def signedAntiderivC (a : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  -(∑ j ∈ Finset.range (n + 1),
    ((Nat.descFactorial n j : ℝ) : ℂ) / a ^ (j + 1) * ((t ^ (n - j) : ℝ) : ℂ)) *
    Complex.exp (-a * (t : ℂ))

private lemma hasDerivAt_signedAntiderivC {a : ℂ} (ha : a ≠ 0) (n : ℕ) (t : ℝ) :
    HasDerivAt (signedAntiderivC a n) (((t ^ n : ℝ) : ℂ) * Complex.exp (-a * (t : ℂ))) t := by
  let f : ℕ → ℝ → ℂ := fun j y ↦
    ((Nat.descFactorial n j : ℝ) : ℂ) / a ^ (j + 1) * ((y ^ (n - j) : ℝ) : ℂ)
  let f' : ℕ → ℝ → ℂ := fun j y ↦
    if j < n then
      ((Nat.descFactorial n (j + 1) : ℝ) : ℂ) / a ^ (j + 1) * ((y ^ (n - (j + 1)) : ℝ) : ℂ)
    else 0
  have hfj : ∀ j ∈ Finset.range (n + 1), HasDerivAt (f j) (f' j t) t := by
    intro j _
    have hpow : HasDerivAt (fun y : ℝ ↦ ((y ^ (n - j) : ℝ) : ℂ))
        ((((n - j : ℕ) : ℝ) * t ^ (n - j - 1) : ℝ) : ℂ) t :=
      (hasDerivAt_pow (n - j) t).ofReal_comp
    refine (hpow.const_mul _).congr_deriv ?_
    dsimp only [f']
    split_ifs with hjn
    · have hdesc : Nat.descFactorial n (j + 1) = (n - j) * Nat.descFactorial n j :=
        Nat.descFactorial_succ n j
      have hsub : n - j - 1 = n - (j + 1) := by omega
      push_cast
      rw [hsub, hdesc]
      push_cast
      ring
    · have h0 : n - j = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hjn)
      rw [h0]
      simp
  have hS : HasDerivAt (fun y : ℝ ↦ ∑ j ∈ Finset.range (n + 1), f j y)
      (∑ j ∈ Finset.range (n + 1), f' j t) t := by
    convert HasDerivAt.sum hfj using 1
    ext y
    simp
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-a * (y : ℂ)))
      (Complex.exp (-a * (t : ℂ)) * (-a * 1)) t :=
    (Complex.ofRealCLM.hasDerivAt.const_mul (-a)).cexp
  refine (hS.neg.mul hexp).congr_deriv ?_
  have hS'_eq : ∑ j ∈ Finset.range (n + 1), f' j t =
      ∑ j ∈ Finset.range n,
        ((Nat.descFactorial n (j + 1) : ℝ) : ℂ) / a ^ (j + 1) *
          ((t ^ (n - (j + 1)) : ℝ) : ℂ) := by
    rw [Finset.sum_range_succ]
    simp only [f', lt_irrefl, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Finset.mem_range.mp hj]
  have haS : a * (∑ j ∈ Finset.range (n + 1), f j t) =
      ∑ j ∈ Finset.range (n + 1),
        ((Nat.descFactorial n j : ℝ) : ℂ) / a ^ j * ((t ^ (n - j) : ℝ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, pow_succ']
    field_simp [ha]
  have hsplit : ∑ j ∈ Finset.range (n + 1),
      ((Nat.descFactorial n j : ℝ) : ℂ) / a ^ j * ((t ^ (n - j) : ℝ) : ℂ) =
      (∑ j ∈ Finset.range (n + 1), f' j t) + ((t ^ n : ℝ) : ℂ) := by
    rw [Finset.sum_range_succ', hS'_eq]
    simp [Nat.descFactorial_zero]
  calc
    -(∑ j ∈ Finset.range (n + 1), f' j t) * Complex.exp (-a * (t : ℂ)) +
        -(∑ j ∈ Finset.range (n + 1), f j t) * (Complex.exp (-a * (t : ℂ)) * (-a * 1))
        = (a * (∑ j ∈ Finset.range (n + 1), f j t) -
            ∑ j ∈ Finset.range (n + 1), f' j t) * Complex.exp (-a * (t : ℂ)) := by ring
    _ = ((t ^ n : ℝ) : ℂ) * Complex.exp (-a * (t : ℂ)) := by rw [haS, hsplit, add_sub_cancel_left]

private lemma tendsto_signedAntiderivC {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    Filter.Tendsto (signedAntiderivC a n) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let B : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range (n + 1),
    ‖((Nat.descFactorial n j : ℝ) : ℂ) / a ^ (j + 1)‖ *
      (t ^ ((n - j : ℕ) : ℝ) * Real.exp (-a.re * t))
  have hB : Filter.Tendsto B Filter.atTop (nhds 0) := by
    suffices ∀ m : ℕ, Filter.Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range m,
        ‖((Nat.descFactorial n j : ℝ) : ℂ) / a ^ (j + 1)‖ *
          (t ^ ((n - j : ℕ) : ℝ) * Real.exp (-a.re * t))) Filter.atTop (nhds 0) from
      this (n + 1)
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      rw [← add_zero (0 : ℝ)]
      exact ih.add (by
        simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
          ((n - m : ℕ) : ℝ) a.re ha).const_mul
          ‖((Nat.descFactorial n m : ℝ) : ℂ) / a ^ (m + 1)‖)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have hexp_norm : ‖Complex.exp (-a * (t : ℂ))‖ = Real.exp (-a.re * t) := by
    rw [Complex.norm_exp]
    simp
  rw [signedAntiderivC, norm_mul, norm_neg, hexp_norm]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht _), Real.rpow_natCast]
  ring_nf
  rfl

private lemma integrableOn_Ioi_pow_mul_exp_neg {r : ℝ} (hr : 0 < r) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-r * t)) (Set.Ioi 0) := by
  have ha_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  refine integrableOn_Ioi_deriv_of_nonneg' (g := fun t ↦ (signedAntiderivC r n t).re) ?_
    (fun t ht ↦ mul_nonneg (pow_nonneg ht.le n) (Real.exp_pos _).le)
    ((Complex.continuous_re.tendsto 0).comp
      (tendsto_signedAntiderivC (a := (r : ℂ)) (by simpa using hr) n))
  intro t _
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_signedAntiderivC ha_ne n t)
  refine hd.congr_deriv ?_
  dsimp [Function.comp_def]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma integral_Ioi_pow_mul_cexp {a : ℂ} (ha : 0 < a.re) (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), ((t ^ n : ℝ) : ℂ) * Complex.exp (-a * (t : ℂ)) =
      ((Nat.factorial n : ℝ) : ℂ) / a ^ (n + 1) := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hint : IntegrableOn (fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ) * Complex.exp (-a * (t : ℂ)))
      (Set.Ioi 0) := by
    refine (integrableOn_Ioi_pow_mul_exp_neg ha n).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (continuous_pow n)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.le n),
        Complex.norm_exp]
      simp
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_signedAntiderivC ha_ne n t)
    hint (tendsto_signedAntiderivC ha n)]
  have h0 : signedAntiderivC a n 0 = -(((Nat.factorial n : ℝ) : ℂ) / a ^ (n + 1)) := by
    simp only [signedAntiderivC, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      neg_inj]
    rw [Finset.sum_eq_single n]
    · simp [Nat.descFactorial_self]
    · intro j hj hjn
      have hlt : j < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn
      have hne0 : n - j ≠ 0 := by omega
      simp [zero_pow hne0]
    · intro hn
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn
  rw [h0, zero_sub, neg_neg]

private lemma integral_Ioi_pow_mul_exp_neg_mul_cos (k : ℕ) :
    let c : ℝ := (Real.sqrt 2)⁻¹
    ∫ t in Set.Ioi (0 : ℝ), t ^ (4 * k + 3) * Real.exp (-c * t) * Real.cos (c * t) =
      (-1 : ℝ) ^ (k + 1) * (Nat.factorial (4 * k + 3) : ℝ) := by
  intro c
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  let z : ℂ := ⟨c, c⟩
  have hz_re : 0 < z.re := hc_pos
  have hintC := integral_Ioi_pow_mul_cexp hz_re (4 * k + 3)
  have hint_int : Integrable (fun t : ℝ ↦ ((t ^ (4 * k + 3) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    refine (integrableOn_Ioi_pow_mul_exp_neg hz_re (4 * k + 3)).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (continuous_pow (4 * k + 3))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.le _), Complex.norm_exp]
      simp
  have hre_int := congrArg Complex.re hintC
  change RCLike.re (∫ t in Set.Ioi (0 : ℝ),
      ((t ^ (4 * k + 3) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) = _ at hre_int
  rw [← integral_re hint_int] at hre_int
  have hfun : (fun t : ℝ ↦
      (((t ^ (4 * k + 3) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))).re) =
      fun t : ℝ ↦ t ^ (4 * k + 3) * Real.exp (-c * t) * Real.cos (c * t) := by
    ext t
    have hexp_eq : -z * (t : ℂ) = ↑(-c * t) + ↑(-c * t) * Complex.I := by
      apply Complex.ext <;> simp [z]
    have hre_prod : ∀ u v : ℝ,
        (↑u * (↑(Real.exp v) * (↑(Real.cos v) + ↑(Real.sin v) * Complex.I))).re =
          u * Real.exp v * Real.cos v := by
      intro u v
      rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    rw [hexp_eq, Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, hre_prod, show -c * t = -(c * t) by ring, Real.cos_neg]
  change (∫ t in Set.Ioi (0 : ℝ),
      (((t ^ (4 * k + 3) : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))).re) = _ at hre_int
  rw [hfun] at hre_int
  have hc2 : c * c = 1 / 2 := by
    simp only [c, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  have hz2 : z ^ 2 = Complex.I := by
    apply Complex.ext
    · simp [z, sq, hc2]
    · simp only [z, sq, Complex.mul_im, Complex.I_im]
      linarith
  have hz4 : z ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hz2, Complex.I_sq]
  have hzpow : z ^ (4 * k + 3 + 1) = (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
    rw [show 4 * k + 3 + 1 = 4 * (k + 1) by omega, pow_mul, hz4]
    push_cast
    rfl
  have hinv_neg : ((-1 : ℝ) ^ (k + 1))⁻¹ = (-1 : ℝ) ^ (k + 1) :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; simp)
  rw [hzpow, ← Complex.ofReal_div, Complex.ofReal_re] at hre_int
  rw [hre_int, div_eq_mul_inv, hinv_neg, mul_comm]

private lemma integral_Ioi_pow_mul_exp_neg (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (4 * k + 3) * Real.exp (-t) =
      (Nat.factorial (4 * k + 3) : ℝ) := by
  have hintC := integral_Ioi_pow_mul_cexp (a := (1 : ℂ)) (by simp) (4 * k + 3)
  have hint_int : Integrable
      (fun t : ℝ ↦ ((t ^ (4 * k + 3) : ℝ) : ℂ) * Complex.exp (-(1 : ℂ) * (t : ℂ)))
      (volume.restrict (Set.Ioi 0)) := by
    refine (integrableOn_Ioi_pow_mul_exp_neg one_pos (4 * k + 3)).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.comp (continuous_pow (4 * k + 3))).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t (ht : 0 < t)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.le _), Complex.norm_exp]
      simp
  have hre_int := congrArg Complex.re hintC
  change RCLike.re (∫ t in Set.Ioi (0 : ℝ),
      ((t ^ (4 * k + 3) : ℝ) : ℂ) * Complex.exp (-(1 : ℂ) * (t : ℂ))) = _ at hre_int
  rw [← integral_re hint_int] at hre_int
  have hfun : (fun t : ℝ ↦
      (((t ^ (4 * k + 3) : ℝ) : ℂ) * Complex.exp (-(1 : ℂ) * (t : ℂ))).re) =
      fun t : ℝ ↦ t ^ (4 * k + 3) * Real.exp (-t) := by
    ext t
    rw [neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  change (∫ t in Set.Ioi (0 : ℝ),
      (((t ^ (4 * k + 3) : ℝ) : ℂ) * Complex.exp (-(1 : ℂ) * (t : ℂ))).re) = _ at hre_int
  rw [hfun] at hre_int
  simpa using hre_int

private lemma rpow4_rpow_quarter {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = t := by
  rw [← Real.rpow_mul ht]
  norm_num

private lemma rpow4_pow_nat {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (t ^ (4 : ℝ)) ^ k = t ^ (4 * k) := by
  rw [← Real.rpow_natCast (t ^ (4 : ℝ)) k, ← Real.rpow_mul ht]
  have h4k : (4 : ℝ) * (k : ℝ) = ((4 * k : ℕ) : ℝ) := by push_cast; ring
  rw [h4k, Real.rpow_natCast]

/-- Negative sharpness witness for `hankelDet_one_pos`: without nonnegativity of the weight `w`,
there exists a signed weight `w` on `Set.Ioi (0 : ℝ)` admitting a monic orthogonal polynomial
system `IsMonicOrthogonalOn (Set.Ioi 0) w P h` whose shifted Hankel--Hadamard determinant
`hankelDet m 1 1` is strictly negative. -/
theorem not_hankelDet_one_pos_of_signed_weight :
    ∃ (w : ℝ → ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ),
      IsMonicOrthogonalOn (Set.Ioi (0 : ℝ)) w P h ∧
        (let m : ℕ → ℝ := fun k ↦ ∫ x in Set.Ioi (0 : ℝ), x ^ k * w x
        ¬ 0 < hankelDet m 1 1) := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  let w : ℝ → ℝ := fun x ↦ -Real.exp (-c * x ^ (1 / 4 : ℝ)) * Real.cos (c * x ^ (1 / 4 : ℝ))
  let w₀ : ℝ → ℝ := fun x ↦ Real.exp (-x ^ (1 / 4 : ℝ))
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hInt_w : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ k * w x) (Set.Ioi 0) := by
    intro k
    rw [← integrableOn_Ioi_comp_rpow_iff _ (p := 4) (by norm_num)]
    have hnorm : IntegrableOn
        (fun t : ℝ ↦ 4 * (t ^ (4 * k + 3) * Real.exp (-c * t))) (Set.Ioi 0) :=
      (integrableOn_Ioi_pow_mul_exp_neg hc_pos (4 * k + 3)).const_mul 4
    refine hnorm.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      fun_prop
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with t (ht : 0 < t)
      dsimp only [w]
      rw [smul_eq_mul, rpow4_rpow_quarter ht.le, rpow4_pow_nat ht.le k,
        show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg]
      simp only [abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (pow_nonneg ht.le _),
        abs_of_pos (Real.exp_pos _)]
      calc
        4 * t ^ 3 * (t ^ (4 * k) * (Real.exp (-c * t) * |Real.cos (c * t)|))
            ≤ 4 * t ^ 3 * (t ^ (4 * k) * (Real.exp (-c * t) * 1)) := by
          gcongr
          exact Real.abs_cos_le_one _
        _ = 4 * (t ^ (4 * k + 3) * Real.exp (-c * t)) := by
          rw [pow_add]
          ring
  have hm_w : ∀ k : ℕ, ∫ x in Set.Ioi (0 : ℝ), x ^ k * w x =
      4 * (-1 : ℝ) ^ k * (Nat.factorial (4 * k + 3) : ℝ) := by
    intro k
    rw [← integral_comp_rpow_Ioi (fun x : ℝ ↦ x ^ k * w x) (p := 4) (by norm_num)]
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ (|4| * t ^ ((4 : ℝ) - 1)) • ((t ^ (4 : ℝ)) ^ k * w (t ^ (4 : ℝ))))
        (fun t : ℝ ↦ -4 * (t ^ (4 * k + 3) * Real.exp (-c * t) * Real.cos (c * t)))
        (Set.Ioi 0) := by
      intro t (ht : 0 < t)
      dsimp only [w]
      rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), rpow4_rpow_quarter ht.le,
        rpow4_pow_nat ht.le k, show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast,
        pow_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_pow_mul_exp_neg_mul_cos k, pow_succ]
    ring
  have hInt_w₀ : ∀ k : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ k * w₀ x) (Set.Ioi 0) := by
    intro k
    rw [← integrableOn_Ioi_comp_rpow_iff _ (p := 4) (by norm_num)]
    have hnorm : IntegrableOn
        (fun t : ℝ ↦ 4 * (t ^ (4 * k + 3) * Real.exp (-t))) (Set.Ioi 0) := by
      have h1 : IntegrableOn
          (fun t : ℝ ↦ 4 * (t ^ (4 * k + 3) * Real.exp (-1 * t))) (Set.Ioi 0) :=
        (integrableOn_Ioi_pow_mul_exp_neg one_pos (4 * k + 3)).const_mul 4
      exact h1.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
    refine hnorm.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    dsimp only [w₀]
    rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), rpow4_rpow_quarter ht.le,
      rpow4_pow_nat ht.le k, show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, pow_add]
    ring
  have hm_w₀ : ∀ k : ℕ, ∫ x in Set.Ioi (0 : ℝ), x ^ k * w₀ x =
      4 * (Nat.factorial (4 * k + 3) : ℝ) := by
    intro k
    rw [← integral_comp_rpow_Ioi (fun x : ℝ ↦ x ^ k * w₀ x) (p := 4) (by norm_num)]
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ (|4| * t ^ ((4 : ℝ) - 1)) • ((t ^ (4 : ℝ)) ^ k * w₀ (t ^ (4 : ℝ))))
        (fun t : ℝ ↦ 4 * (t ^ (4 * k + 3) * Real.exp (-t))) (Set.Ioi 0) := by
      intro t (ht : 0 < t)
      dsimp only [w₀]
      rw [smul_eq_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), rpow4_rpow_quarter ht.le,
        rpow4_pow_nat ht.le k, show (4 : ℝ) - 1 = (3 : ℕ) by norm_num, Real.rpow_natCast, pow_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_pow_mul_exp_neg k]
  have hPos_w : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x in Set.Ioi (0 : ℝ), (Q.eval x) ^ 2 * w x := by
    intro Q hQ
    let Q₁ : ℝ[X] := Q.comp (-X)
    have hQ₁ : Q₁ ≠ 0 := by
      intro h0
      obtain ⟨y, hy⟩ := (Set.infinite_univ.sdiff Q.roots.toFinset.finite_toSet).nonempty
      have hy_ne : Q.eval y ≠ 0 := by
        intro heval
        apply hy.2
        simp [Multiset.mem_toFinset, mem_roots hQ, heval]
      have h := congrArg (eval (-y)) h0
      simp only [Q₁, eval_comp, eval_neg, eval_X, neg_neg, eval_zero] at h
      exact hy_ne h
    let d : ℕ := max Q.natDegree Q₁.natDegree
    have hd1 : Q.natDegree < d + 1 := Nat.lt_succ_of_le (le_max_left Q.natDegree Q₁.natDegree)
    have hd2 : Q₁.natDegree < d + 1 := Nat.lt_succ_of_le (le_max_right Q.natDegree Q₁.natDegree)
    have hint_eq : ∫ x in Set.Ioi (0 : ℝ), (Q.eval x) ^ 2 * w x =
        ∫ x in Set.Ioi (0 : ℝ), (Q₁.eval x) ^ 2 * w₀ x := by
      have hfun1 : (fun x : ℝ ↦ (Q.eval x) ^ 2 * w x) =
          fun x : ℝ ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            (Q.coeff i * Q.coeff j) * (x ^ (i + j) * w x) := by
        ext x
        rw [eval_eq_sum_range' hd1, sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]
        ring
      have hfun2 : (fun x : ℝ ↦ (Q₁.eval x) ^ 2 * w₀ x) =
          fun x : ℝ ↦ ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
            (Q₁.coeff i * Q₁.coeff j) * (x ^ (i + j) * w₀ x) := by
        ext x
        rw [eval_eq_sum_range' hd2, sq, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_add]
        ring
      rw [hfun1, hfun2, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hInt_w (i + j)).const_mul _]
      rw [integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (hInt_w₀ (i + j)).const_mul _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ (hInt_w (i + j)).const_mul _,
        integral_finsetSum _ fun j _ ↦ (hInt_w₀ (i + j)).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_const_mul, hm_w (i + j), hm_w₀ (i + j)]
      have hcoeff_Q₁ : ∀ k : ℕ, Q₁.coeff k = (-1 : ℝ) ^ k * Q.coeff k := by
        intro k
        have hcomp : Q₁ = ∑ r ∈ Finset.range (Q.natDegree + 1),
            C ((-1 : ℝ) ^ r * Q.coeff r) * X ^ r := by
          rw [show Q₁ = Q.eval₂ C (-X) from rfl, eval₂_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [neg_eq_neg_one_mul (X : ℝ[X]), mul_pow, ← map_one C, ← map_neg C, ← map_pow C,
            ← mul_assoc, ← map_mul, mul_comm (Q.coeff r)]
        rw [hcomp, ← lcoeff_apply (R := ℝ), map_sum]
        simp only [lcoeff_apply, coeff_C_mul, coeff_X_pow]
        by_cases hk : k < Q.natDegree + 1
        · rw [Finset.sum_eq_single k]
          · simp
          · intro r _ hrk
            simp [hrk.symm]
          · intro hmem
            exact absurd (Finset.mem_range.mpr hk) hmem
        · have hk_gt : Q.natDegree < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt hk_gt, mul_zero]
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hrk : k ≠ r := by
            have := Finset.mem_range.mp hr
            omega
          simp [hrk]
      rw [hcoeff_Q₁ i, hcoeff_Q₁ j, pow_add]
      ring
    rw [hint_eq]
    have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
    obtain ⟨x₀, hx₀_pos, hx₀_not_root⟩ :=
      (hinf.sdiff Q₁.roots.toFinset.finite_toSet).nonempty
    have hx₀_gt : (0 : ℝ) < x₀ := hx₀_pos
    have hx₀_ne : Q₁.eval x₀ ≠ 0 := by
      intro heval
      apply hx₀_not_root
      simp [Multiset.mem_toFinset, mem_roots hQ₁, heval]
    have hpos_x₀ : 0 < (Q₁.eval x₀) ^ 2 * w₀ x₀ :=
      mul_pos (sq_pos_of_ne_zero hx₀_ne) (Real.exp_pos _)
    let a : ℝ := x₀ / 2
    let b : ℝ := 3 * x₀ / 2
    have ha_pos : 0 < a := by positivity
    have hab : a < b := by dsimp [a, b]; linarith
    have hx₀_mem : x₀ ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hcont : ContinuousOn (fun x : ℝ ↦ (Q₁.eval x) ^ 2 * w₀ x) (Set.Icc a b) := by
      refine ContinuousOn.mul (Q₁.continuous.pow 2).continuousOn ?_
      refine Real.continuous_exp.comp_continuousOn (ContinuousOn.neg ?_)
      exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha_pos.trans_le hx.1).ne'
    have hint_ab : 0 < ∫ x in a..b, (Q₁.eval x) ^ 2 * w₀ x :=
      intervalIntegral.integral_pos hab hcont (fun x _ ↦ mul_nonneg (sq_nonneg _)
        (Real.exp_pos _).le) ⟨x₀, hx₀_mem, hpos_x₀⟩
    rw [intervalIntegral.integral_of_le hab.le] at hint_ab
    have hint_w₀_Q₁ : IntegrableOn (fun x : ℝ ↦ (Q₁.eval x) ^ 2 * w₀ x) (Set.Ioi 0) := by
      have hfun : (fun x : ℝ ↦ (Q₁.eval x) ^ 2 * w₀ x) =
          fun x : ℝ ↦ ∑ k ∈ Finset.range ((Q₁ ^ 2).natDegree + 1),
            (Q₁ ^ 2).coeff k * (x ^ k * w₀ x) := by
        ext x
        rw [← eval_pow, eval_eq_sum_range, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hfun]
      exact integrable_finsetSum _ fun k _ ↦ (hInt_w₀ k).const_mul _
    refine lt_of_lt_of_le hint_ab (setIntegral_mono_set hint_w₀_Q₁ ?_ ?_)
    · change ∀ᵐ x ∂volume.restrict (Set.Ioi 0), 0 ≤ (Q₁.eval x) ^ 2 * w₀ x
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x _
      exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall fun x hx ↦ ha_pos.trans hx.1
  refine ⟨w, gramSchmidtMonicPoly (Set.Ioi 0) w, gramSchmidtNormSq (Set.Ioi 0) w,
    isMonicOrthogonalOn_gramSchmidt (Set.Ioi 0) w hInt_w hPos_w, ?_⟩
  intro m
  rw [hankelDet_one]
  dsimp only [m]
  rw [hm_w 1]
  norm_num

end Polynomial

end
