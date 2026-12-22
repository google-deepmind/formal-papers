/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PositiveDefiniteTaylor
public import PaperLib.Geometry.Riemannian.QuotientAffineCorrelation

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Quotient-Affine Distance on Full-Rank Correlation Matrices

This module under standard Lean axioms defines the quotient-affine distance `quotientAffineDist`
on `Matrix.PosDefMatrix n` obtained by minimizing the affine-invariant Riemannian distance over
positive diagonal congruence orbits $\Sigma \mapsto D \Sigma D$, establishes its pseudometric and
positive-diagonal congruence invariance properties, and proves the closed-form bivariate formula
$d_Q(C(\rho_1), C(\rho_2)) = \sqrt{2}\,|\mathrm{fisherZ}(\rho_2) -
\mathrm{fisherZ}(\rho_1)|$.

## Main declarations

* `Matrix.PosDefMatrix.diagPosCongr`, `Matrix.PosDefMatrix.quotientAffineDist`: positive diagonal
  congruence action and the quotient-affine distance `inf_{d > 0} dist P (diagPosCongr hd Q)`.
* `Matrix.PosDefMatrix.quotientAffineDist_nonneg`, `Matrix.PosDefMatrix.quotientAffineDist_self`,
  `Matrix.PosDefMatrix.quotientAffineDist_le_dist`,
  `Matrix.PosDefMatrix.quotientAffineDist_congr_diag_right`,
  `Matrix.PosDefMatrix.quotientAffineDist_congr_diag_left`,
  `Matrix.PosDefMatrix.quotientAffineDist_comm`,
  `Matrix.PosDefMatrix.quotientAffineDist_triangle`: pseudometric properties and positive-diagonal
  congruence invariance.
* `Real.fisherZ`, `Matrix.PosDefCorrMatrix.bivariate`,
  `Matrix.PosDefMatrix.quotientAffineDist_bivariate`: Fisher's $z$-transformation and the exact
  bivariate quotient-affine distance formula.

## References

* Argyn Kuketayev, *Connecting Riemannian Geometry and Statistical Inference for Correlation
  Matrices*, arXiv:2608.27209 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Real

/-- Fisher's `z`-transformation `z(ρ) = (1 / 2) * log ((1 + ρ) / (1 - ρ))` (inverse hyperbolic
tangent on `(-1, 1)`). -/
@[expose] def fisherZ (ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + ρ) / (1 - ρ))

theorem fisherZ_def (ρ : ℝ) :
    fisherZ ρ = (1 / 2 : ℝ) * Real.log ((1 + ρ) / (1 - ρ)) := rfl

@[simp]
theorem fisherZ_zero : fisherZ 0 = 0 := by
  simp [fisherZ_def]

theorem fisherZ_neg (ρ : ℝ) : fisherZ (-ρ) = -fisherZ ρ := by
  rw [fisherZ_def, fisherZ_def]
  have h : (1 + -ρ) / (1 - -ρ) = ((1 + ρ) / (1 - ρ))⁻¹ := by
    rw [inv_div]; ring_nf
  rw [h, Real.log_inv]
  ring

end Real

namespace Matrix

namespace PosDefMatrix

/-! ### 1. Quotient-affine distance and positive-diagonal congruence invariance -/

section QuotientDist

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Congruence by a strictly positive diagonal matrix `diagonal d` (`d i > 0`). -/
def diagPosCongr {d : n → ℝ} (hd : ∀ i : n, 0 < d i) (Q : PosDefMatrix n) : PosDefMatrix n :=
  PosDefMatrix.congr (Matrix.diagonal d)
    (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd i).ne'.isUnit)) Q

@[simp]
theorem coe_diagPosCongr {d : n → ℝ} (hd : ∀ i : n, 0 < d i) (Q : PosDefMatrix n) :
    (diagPosCongr hd Q : Matrix n n ℝ) =
      Matrix.diagonal d * (Q : Matrix n n ℝ) * Matrix.diagonal d := by
  simp [diagPosCongr, coe_congr]

@[simp]
theorem diagPosCongr_one (Q : PosDefMatrix n) :
    diagPosCongr (fun _ : n ↦ zero_lt_one) Q = Q := by
  ext : 1
  simp [coe_diagPosCongr, Matrix.diagonal_one]

theorem diagPosCongr_diagPosCongr {d₁ d₂ : n → ℝ} (hd₁ : ∀ i : n, 0 < d₁ i)
    (hd₂ : ∀ i : n, 0 < d₂ i) (Q : PosDefMatrix n) :
    diagPosCongr hd₁ (diagPosCongr hd₂ Q) =
      diagPosCongr (d := fun i ↦ d₁ i * d₂ i) (fun i ↦ mul_pos (hd₁ i) (hd₂ i)) Q := by
  ext : 1
  simp only [coe_diagPosCongr, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal d₁) (Matrix.diagonal d₂),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 2
  ext i j
  simp [Matrix.diagonal_apply, mul_comm]

theorem dist_diagPosCongr_diagPosCongr {d : n → ℝ} (hd : ∀ i : n, 0 < d i)
    (P Q : PosDefMatrix n) :
    dist (diagPosCongr hd P) (diagPosCongr hd Q) = dist P Q :=
  dist_congr (Matrix.diagonal d)
    (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hd i).ne'.isUnit)) P Q

/-- The quotient-affine distance between positive definite matrices `P` and `Q`, defined as the
infimum of the affine-invariant distance `dist P (diagPosCongr hd Q)` over all strictly positive
diagonal scalings `d`. -/
@[expose] def quotientAffineDist (P Q : PosDefMatrix n) : ℝ :=
  sInf (Set.range fun d : {d : n → ℝ // ∀ i : n, 0 < d i} ↦ dist P (diagPosCongr d.property Q))

theorem quotientAffineDist_def (P Q : PosDefMatrix n) :
    quotientAffineDist P Q =
      sInf (Set.range fun d : {d : n →
          ℝ // ∀ i : n, 0 < d i} ↦ dist P (diagPosCongr d.property Q)) :=
  rfl

private lemma bddBelow_range_diagCongrDist (P Q : PosDefMatrix n) :
    BddBelow (Set.range fun d : {d : n →
        ℝ // ∀ i : n, 0 < d i} ↦ dist P (diagPosCongr d.property Q)) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩

private lemma nonempty_range_diagCongrDist (P Q : PosDefMatrix n) :
    (Set.range fun d : {d : n →
        ℝ // ∀ i : n, 0 < d i} ↦ dist P (diagPosCongr d.property Q)).Nonempty :=
  ⟨_, ⟨⟨fun _ ↦ 1, fun _ ↦ zero_lt_one⟩, rfl⟩⟩

/-- The quotient-affine distance is nonnegative. -/
theorem quotientAffineDist_nonneg (P Q : PosDefMatrix n) : 0 ≤ quotientAffineDist P Q :=
  Real.sInf_nonneg fun _ ⟨_, h⟩ ↦ h ▸ dist_nonneg

/-- Upper bound on the quotient-affine distance by any positive diagonal scaling of `Q`. -/
theorem quotientAffineDist_le_dist_diagPosCongr (P Q : PosDefMatrix n) {d : n → ℝ}
    (hd : ∀ i : n, 0 < d i) :
    quotientAffineDist P Q ≤ dist P (diagPosCongr hd Q) :=
  csInf_le (bddBelow_range_diagCongrDist P Q) ⟨⟨d, hd⟩, rfl⟩

/-- The quotient-affine distance is bounded above by the ambient affine-invariant distance. -/
theorem quotientAffineDist_le_dist (P Q : PosDefMatrix n) :
    quotientAffineDist P Q ≤ dist P Q := by
  simpa only [diagPosCongr_one] using
    quotientAffineDist_le_dist_diagPosCongr P Q fun _ ↦ zero_lt_one

/-- The quotient-affine distance from a matrix to itself is zero. -/
@[simp]
theorem quotientAffineDist_self (P : PosDefMatrix n) : quotientAffineDist P P = 0 :=
  le_antisymm ((quotientAffineDist_le_dist P P).trans_eq (dist_self P))
    (quotientAffineDist_nonneg P P)

/-- Right invariance of `quotientAffineDist` under positive diagonal congruence. -/
theorem quotientAffineDist_congr_diag_right (P Q : PosDefMatrix n) {d : n → ℝ}
    (hd : ∀ i : n, 0 < d i) :
    quotientAffineDist P (diagPosCongr hd Q) = quotientAffineDist P Q := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (nonempty_range_diagCongrDist P Q) ?_
    rintro _ ⟨v, rfl⟩
    dsimp only
    let u : n → ℝ := fun i ↦ v.val i * (d i)⁻¹
    have hu : ∀ i, 0 < u i := fun i ↦ mul_pos (v.property i) (inv_pos.mpr (hd i))
    have hmul : diagPosCongr hu (diagPosCongr hd Q) = diagPosCongr v.property Q := by
      rw [diagPosCongr_diagPosCongr hu hd Q]
      congr 1
      ext i
      simp [u, mul_assoc, inv_mul_cancel₀ (hd i).ne']
    rw [← hmul]
    exact quotientAffineDist_le_dist_diagPosCongr P (diagPosCongr hd Q) hu
  · refine le_csInf (nonempty_range_diagCongrDist P (diagPosCongr hd Q)) ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [diagPosCongr_diagPosCongr u.property hd Q]
    exact quotientAffineDist_le_dist_diagPosCongr P Q fun i ↦ mul_pos (u.property i) (hd i)

/-- Left invariance of `quotientAffineDist` under positive diagonal congruence. -/
theorem quotientAffineDist_congr_diag_left (P Q : PosDefMatrix n) {d : n → ℝ}
    (hd : ∀ i : n, 0 < d i) :
    quotientAffineDist (diagPosCongr hd P) Q = quotientAffineDist P Q := by
  let dinv : n → ℝ := fun i ↦ (d i)⁻¹
  have hdinv : ∀ i, 0 < dinv i := fun i ↦ inv_pos.mpr (hd i)
  have hcancel : ∀ {u : n → ℝ} (hu : ∀ i, 0 < u i),
      dist (diagPosCongr hd P) (diagPosCongr hu Q) =
      dist P (diagPosCongr (fun i ↦ mul_pos (hdinv i) (hu i)) Q) := by
    intro u hu
    have h1 : diagPosCongr hdinv (diagPosCongr hd P) = P := by
      rw [diagPosCongr_diagPosCongr hdinv hd P]
      have h1' : (fun i ↦ dinv i * d i) = fun _ ↦ (1 : ℝ) := by
        ext i; simp [dinv, inv_mul_cancel₀ (hd i).ne']
      simp only [h1', diagPosCongr_one]
    rw [← dist_diagPosCongr_diagPosCongr hdinv, h1, diagPosCongr_diagPosCongr hdinv hu Q]
  refine le_antisymm ?_ ?_
  · refine le_csInf (nonempty_range_diagCongrDist P Q) ?_
    rintro _ ⟨v, rfl⟩
    dsimp only
    let u : n → ℝ := fun i ↦ d i * v.val i
    have hu : ∀ i, 0 < u i := fun i ↦ mul_pos (hd i) (v.property i)
    have heq : (fun i ↦ dinv i * u i) = v.val := by
      ext i; simp [dinv, u, ← mul_assoc, inv_mul_cancel₀ (hd i).ne']
    have hstep := quotientAffineDist_le_dist_diagPosCongr (diagPosCongr hd P) Q hu
    rw [hcancel hu] at hstep
    simpa only [heq] using hstep
  · refine le_csInf (nonempty_range_diagCongrDist (diagPosCongr hd P) Q) ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [hcancel u.property]
    exact quotientAffineDist_le_dist_diagPosCongr P Q fun i ↦ mul_pos (hdinv i) (u.property i)

/-- Symmetry of the quotient-affine distance: `d_Q(P, Q) = d_Q(Q, P)`. -/
theorem quotientAffineDist_comm (P Q : PosDefMatrix n) :
    quotientAffineDist P Q = quotientAffineDist Q P := by
  have hle : ∀ A B : PosDefMatrix n, quotientAffineDist A B ≤ quotientAffineDist B A := by
    intro A B
    refine le_csInf (nonempty_range_diagCongrDist B A) ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    let uinv : n → ℝ := fun i ↦ (u.val i)⁻¹
    have huinv : ∀ i, 0 < uinv i := fun i ↦ inv_pos.mpr (u.property i)
    have hcongr : dist B (diagPosCongr u.property A) = dist A (diagPosCongr huinv B) := by
      rw [← dist_diagPosCongr_diagPosCongr huinv, diagPosCongr_diagPosCongr huinv u.property A,
          dist_comm]
      have h1 : (fun i ↦ uinv i * u.val i) = fun _ ↦ (1 : ℝ) := by
        ext i; simp [uinv, inv_mul_cancel₀ (u.property i).ne']
      simp only [h1, diagPosCongr_one]
    rw [hcongr]
    exact quotientAffineDist_le_dist_diagPosCongr A B huinv
  exact le_antisymm (hle P Q) (hle Q P)

/-- Triangle inequality for the quotient-affine distance:
`d_Q(P, R) ≤ d_Q(P, Q) + d_Q(Q, R)`. -/
theorem quotientAffineDist_triangle (P Q R : PosDefMatrix n) :
    quotientAffineDist P R ≤ quotientAffineDist P Q + quotientAffineDist Q R := by
  have hstep1 : ∀ v : {v : n → ℝ // ∀ i : n, 0 < v i},
      quotientAffineDist P R - dist Q (diagPosCongr v.property R) ≤ quotientAffineDist P Q := by
    intro v
    refine le_csInf (nonempty_range_diagCongrDist P Q) ?_
    rintro _ ⟨u, rfl⟩
    dsimp only
    rw [sub_le_iff_le_add]
    have huv : ∀ i, 0 < u.val i * v.val i := fun i ↦ mul_pos (u.property i) (v.property i)
    calc
      quotientAffineDist P R ≤ dist P (diagPosCongr huv R) :=
        quotientAffineDist_le_dist_diagPosCongr P R huv
      _ ≤ dist P (diagPosCongr u.property Q) +
            dist (diagPosCongr u.property Q) (diagPosCongr huv R) := dist_triangle _ _ _
      _ = dist P (diagPosCongr u.property Q) + dist Q (diagPosCongr v.property R) := by
            rw [← diagPosCongr_diagPosCongr u.property v.property R,
              dist_diagPosCongr_diagPosCongr u.property Q (diagPosCongr v.property R)]
  have hstep2 : quotientAffineDist P R - quotientAffineDist P Q ≤ quotientAffineDist Q R := by
    refine le_csInf (nonempty_range_diagCongrDist Q R) ?_
    rintro _ ⟨v, rfl⟩
    dsimp only
    rw [sub_le_iff_le_add, add_comm]
    linarith [hstep1 v]
  linarith

end QuotientDist

end PosDefMatrix

/-! ### 2. Closed-form bivariate quotient-affine distance -/

namespace PosDefCorrMatrix

/-- The bivariate `2 × 2` full-rank correlation matrix `C(ρ) = [[1, ρ], [ρ, 1]]` for
`ρ ∈ (-1, 1)`. -/
@[expose] def bivariate (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) : PosDefCorrMatrix (Fin 2) where
  val :=
    ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else ρ, by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · ext i j
        fin_cases i <;> fin_cases j <;> simp
      · have hquad : star x ⬝ᵥ (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else ρ).mulVec x =
            (x 0 + ρ * x 1) ^ 2 + (1 - ρ ^ 2) * x 1 ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, star_trivial]
          norm_num
          ring
        rw [hquad]
        have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
        by_cases hx1 : x 1 = 0
        · have hx0 : x 0 ≠ 0 := by
            intro h0
            apply hx
            ext i
            fin_cases i <;> simp [h0, hx1]
          rw [hx1]
          nlinarith [sq_pos_of_ne_zero hx0]
        · nlinarith [sq_nonneg (x 0 + ρ * x 1), sq_pos_of_ne_zero hx1]⟩
  diag_eq_one i := by fin_cases i <;> simp

@[simp]
theorem coe_bivariate_apply (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (i j : Fin 2) :
    ((bivariate ρ hρ : PosDefMatrix (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      if i = j then 1 else ρ := rfl

end PosDefCorrMatrix

namespace PosDefMatrix

section Bivariate

private lemma trace_eq_sum_eigenvalues_two {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsHermitian) :
    B.trace = hB.eigenvalues 0 + hB.eigenvalues 1 := by
  have hspec := hB.spectral_theorem
  have hU : (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hdiag : (diagonal (RCLike.ofReal ∘ hB.eigenvalues) : Matrix (Fin 2) (Fin 2) ℝ) =
      diagonal hB.eigenvalues := by
    ext i j; simp
  conv_lhs => rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, hdiag]
  rw [trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal, Fin.sum_univ_two]

private lemma det_eq_prod_eigenvalues_two {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.IsHermitian) :
    B.det = hB.eigenvalues 0 * hB.eigenvalues 1 := by
  have hspec := hB.spectral_theorem
  have hU : (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ) *
      (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hUdet : (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ).det *
      ((hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).det = 1 := by
    rw [← Matrix.det_mul, hU, Matrix.det_one]
  have hdiag : (diagonal (RCLike.ofReal ∘ hB.eigenvalues) : Matrix (Fin 2) (Fin 2) ℝ) =
      diagonal hB.eigenvalues := by
    ext i j; simp
  conv_lhs => rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, hdiag, Matrix.det_mul, Matrix.det_diagonal,
    Fin.prod_univ_two]
  calc
    (hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ).det *
        (hB.eigenvalues 0 * hB.eigenvalues 1) *
        ((hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).det
        = ((hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ).det *
            ((hB.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).det) *
          (hB.eigenvalues 0 * hB.eigenvalues 1) := by ring
    _ = hB.eigenvalues 0 * hB.eigenvalues 1 := by rw [hUdet, one_mul]

private lemma inv_bivariate (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    (((PosDefCorrMatrix.bivariate ρ hρ : PosDefMatrix (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ (if i = j then 1 else -ρ) / (1 - ρ ^ 2) := by
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_apply, PosDefCorrMatrix.coe_bivariate_apply, Matrix.of_apply,
    Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

private lemma abs_log_ge_of_add_inv_ge {t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hle : u + u⁻¹ ≤ t + t⁻¹) : |Real.log u| ≤ |Real.log t| := by
  have hprod : (t - u) * (t - u⁻¹) ≥ 0 := by
    have h1 : (t - u) * (t - u⁻¹) = t * ((t + t⁻¹) - (u + u⁻¹)) := by
      field_simp [ht.ne', hu.ne']
      ring
    rw [h1]
    exact mul_nonneg ht.le (sub_nonneg.mpr hle)
  rcases mul_nonneg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have htu : u ≤ t := sub_nonneg.mp h1
    have htu' : u⁻¹ ≤ t := sub_nonneg.mp h2
    have hlog1 : Real.log u ≤ Real.log t := Real.log_le_log hu htu
    have hlog2 : -Real.log u ≤ Real.log t := by
      rw [← Real.log_inv]
      exact Real.log_le_log (inv_pos.mpr hu) htu'
    exact abs_le.mpr
      ⟨by linarith [neg_le_neg (le_abs_self (Real.log t))], hlog1.trans (le_abs_self _)⟩
  · have htu : t ≤ u := sub_nonpos.mp h1
    have htu' : t ≤ u⁻¹ := sub_nonpos.mp h2
    have hlog1 : Real.log t ≤ Real.log u := Real.log_le_log ht htu
    have hlog2 : Real.log t ≤ -Real.log u := by
      rw [← Real.log_inv]
      exact Real.log_le_log ht htu'
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · by_cases hlogt : 0 ≤ Real.log t
      · linarith [abs_of_nonneg hlogt]
      · push Not at hlogt
        rw [abs_of_neg hlogt]
        linarith
    · by_cases hlogt : 0 ≤ Real.log t
      · rw [abs_of_nonneg hlogt]
        linarith [abs_of_nonneg (hlogt.trans hlog1)]
      · push Not at hlogt
        rw [abs_of_neg hlogt]
        linarith

private lemma exp_fisherZ_diff_add_inv {ρ₁ ρ₂ : ℝ} (h₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (h₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.exp (Real.fisherZ ρ₂ - Real.fisherZ ρ₁) +
        (Real.exp (Real.fisherZ ρ₂ - Real.fisherZ ρ₁))⁻¹ =
      2 * (1 - ρ₁ * ρ₂) / Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) := by
  have h1p : 0 < 1 + ρ₁ := by linarith [h₁.1]
  have h1m : 0 < 1 - ρ₁ := by linarith [h₁.2]
  have h2p : 0 < 1 + ρ₂ := by linarith [h₂.1]
  have h2m : 0 < 1 - ρ₂ := by linarith [h₂.2]
  let r : ℝ := ((1 + ρ₂) * (1 - ρ₁)) / ((1 - ρ₂) * (1 + ρ₁))
  have hr : 0 < r := by positivity
  have hexp : Real.exp (Real.fisherZ ρ₂ - Real.fisherZ ρ₁) = Real.sqrt r := by
    have hdiff : Real.fisherZ ρ₂ - Real.fisherZ ρ₁ = (1 / 2 : ℝ) * Real.log r := by
      rw [Real.fisherZ_def, Real.fisherZ_def, ← mul_sub,
        ← Real.log_div (div_pos h2p h2m).ne' (div_pos h1p h1m).ne']
      congr 2
      dsimp [r]
      field_simp [h1p.ne', h1m.ne', h2p.ne', h2m.ne']
    rw [hdiff, mul_comm, Real.exp_mul, Real.exp_log hr, Real.sqrt_eq_rpow]
  rw [hexp]
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hden : Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) =
      Real.sqrt ((1 - ρ₂) * (1 + ρ₁)) * Real.sqrt ((1 + ρ₂) * (1 - ρ₁)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rw [hden]
  have h1 : Real.sqrt r * Real.sqrt ((1 - ρ₂) * (1 + ρ₁)) =
      Real.sqrt ((1 + ρ₂) * (1 - ρ₁)) := by
    rw [← Real.sqrt_mul hr.le]
    congr 1
    dsimp [r]
    field_simp [h1p.ne', h2m.ne']
  have h2 : (Real.sqrt r)⁻¹ * Real.sqrt ((1 + ρ₂) * (1 - ρ₁)) =
      Real.sqrt ((1 - ρ₂) * (1 + ρ₁)) := by
    rw [inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne', h1]
  have ha : 0 < Real.sqrt ((1 - ρ₂) * (1 + ρ₁)) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt ((1 + ρ₂) * (1 - ρ₁)) := Real.sqrt_pos.mpr (by positivity)
  rw [eq_div_iff (mul_pos ha hb).ne']
  calc
    (Real.sqrt r + (Real.sqrt r)⁻¹) *
        (Real.sqrt ((1 - ρ₂) * (1 + ρ₁)) * Real.sqrt ((1 + ρ₂) * (1 - ρ₁)))
        = (Real.sqrt r * Real.sqrt ((1 - ρ₂) * (1 + ρ₁))) * Real.sqrt ((1 + ρ₂) * (1 - ρ₁)) +
            ((Real.sqrt r)⁻¹ * Real.sqrt ((1 + ρ₂) * (1 - ρ₁))) *
              Real.sqrt ((1 - ρ₂) * (1 + ρ₁)) := by ring
    _ = Real.sqrt ((1 + ρ₂) * (1 - ρ₁)) ^ 2 + Real.sqrt ((1 - ρ₂) * (1 + ρ₁)) ^ 2 := by
          rw [h1, h2]; ring
    _ = (1 + ρ₂) * (1 - ρ₁) + (1 - ρ₂) * (1 + ρ₁) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    _ = 2 * (1 - ρ₁ * ρ₂) := by ring

/-- Closed-form quotient-affine distance between two bivariate correlation matrices:
`d_Q(C(ρ₁), C(ρ₂)) = √2 * |fisherZ ρ₂ - fisherZ ρ₁|` (Thanwerdas and Pennec 2021, Theorem 6). -/
theorem quotientAffineDist_bivariate (ρ₁ ρ₂ : ℝ) (h₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (h₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    quotientAffineDist (PosDefCorrMatrix.bivariate ρ₁ h₁ : PosDefMatrix (Fin 2))
        (PosDefCorrMatrix.bivariate ρ₂ h₂ : PosDefMatrix (Fin 2)) =
      Real.sqrt 2 * |Real.fisherZ ρ₂ - Real.fisherZ ρ₁| := by
  let C₁ : PosDefMatrix (Fin 2) := PosDefCorrMatrix.bivariate ρ₁ h₁
  let C₂ : PosDefMatrix (Fin 2) := PosDefCorrMatrix.bivariate ρ₂ h₂
  have h1ρ₁ : 0 < 1 - ρ₁ ^ 2 := by nlinarith [h₁.1, h₁.2]
  have h1ρ₂ : 0 < 1 - ρ₂ ^ 2 := by nlinarith [h₂.1, h₂.2]
  let δ : ℝ := Real.fisherZ ρ₂ - Real.fisherZ ρ₁
  let u : ℝ := Real.exp δ
  have hu : 0 < u := Real.exp_pos δ
  have hu_sum : u + u⁻¹ = 2 * (1 - ρ₁ * ρ₂) / Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) :=
    exp_fisherZ_diff_add_inv h₁ h₂
  have hPinv_sq : (C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ) *
      (C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ) = (C₁ : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
    have hmul : ((C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ) *
        (C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ)) * (C₁ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← C₁.sqrt_mul_sqrt]
      calc
        ((C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ) *
            (C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ)) *
            ((C₁.sqrt : Matrix (Fin 2) (Fin 2) ℝ) *
              (C₁.sqrt : Matrix (Fin 2) (Fin 2) ℝ))
            = (C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ) *
                (((C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ) *
                  (C₁.sqrt : Matrix (Fin 2) (Fin 2) ℝ)) *
                  (C₁.sqrt : Matrix (Fin 2) (Fin 2) ℝ)) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [C₁.invSqrt_mul_sqrt, Matrix.one_mul, C₁.invSqrt_mul_sqrt]
    exact (Matrix.inv_eq_left_inv hmul).symm
  have hformula : ∀ {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i),
      let M : PosDefMatrix (Fin 2) :=
        PosDefMatrix.congr (C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ)
          C₁.invSqrt.prop.isUnit (diagPosCongr hd C₂)
      (M : Matrix (Fin 2) (Fin 2) ℝ).trace =
          (d 0 ^ 2 + d 1 ^ 2 - 2 * ρ₁ * ρ₂ * d 0 * d 1) / (1 - ρ₁ ^ 2) ∧
        (M : Matrix (Fin 2) (Fin 2) ℝ).det =
          (1 - ρ₂ ^ 2) / (1 - ρ₁ ^ 2) * (d 0 * d 1) ^ 2 := by
    intro d hd
    dsimp only
    let Pinv : Matrix (Fin 2) (Fin 2) ℝ := (C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ)
    let Q : Matrix (Fin 2) (Fin 2) ℝ := diagPosCongr hd C₂
    have hM_eq : (PosDefMatrix.congr Pinv C₁.invSqrt.prop.isUnit (diagPosCongr hd C₂) :
        Matrix (Fin 2) (Fin 2) ℝ) = Pinv * Q * Pinv := by
      rw [coe_congr, ← conjTranspose_eq_transpose_of_trivial, C₁.invSqrt.prop.1.eq]
    have hPinv_det : Pinv.det * Pinv.det = ((C₁ : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).det := by
      rw [← Matrix.det_mul, hPinv_sq]
    have hC₁_det : ((C₁ : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 - ρ₁ ^ 2 := by
      simp [C₁, Matrix.det_fin_two]; ring
    have hC₂_det : ((C₂ : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 - ρ₂ ^ 2 := by
      simp [C₂, Matrix.det_fin_two]; ring
    have hQ_det : Q.det = (1 - ρ₂ ^ 2) * (d 0 * d 1) ^ 2 := by
      simp only [Q, coe_diagPosCongr, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two,
        hC₂_det]
      ring
    rw [hM_eq]
    refine ⟨?_, ?_⟩
    · have htr : (Pinv * Q * Pinv).trace = ((C₁ : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * Q).trace := by
        rw [trace_mul_cycle Pinv, hPinv_sq]
      rw [htr, inv_bivariate ρ₁ h₁]
      simp only [Q, coe_diagPosCongr, trace, diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two]
      simp only [C₂, PosDefCorrMatrix.coe_bivariate_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
      field_simp [h1ρ₁.ne']
      ring
    · rw [Matrix.det_mul, Matrix.det_mul]
      calc
        Pinv.det * Q.det * Pinv.det = (Pinv.det * Pinv.det) * Q.det := by ring
        _ = ((C₁ : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).det * Q.det := by rw [hPinv_det]
        _ = (1 - ρ₁ ^ 2)⁻¹ * ((1 - ρ₂ ^ 2) * (d 0 * d 1) ^ 2) := by
              rw [Matrix.det_nonsing_inv, hC₁_det, hQ_det]; simp
        _ = (1 - ρ₂ ^ 2) / (1 - ρ₁ ^ 2) * (d 0 * d 1) ^ 2 := by ring
  refine le_antisymm ?_ ?_
  · let s : ℝ := Real.sqrt ((1 - ρ₁ ^ 2) / (1 - ρ₂ ^ 2))
    have hs : 0 < s := Real.sqrt_pos.mpr (div_pos h1ρ₁ h1ρ₂)
    let d : Fin 2 → ℝ := fun _ ↦ Real.sqrt s
    have hd : ∀ i, 0 < d i := fun _ ↦ Real.sqrt_pos.mpr hs
    let M : PosDefMatrix (Fin 2) :=
      PosDefMatrix.congr (C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ)
        C₁.invSqrt.prop.isUnit (diagPosCongr hd C₂)
    have hM_eq : (M : Matrix (Fin 2) (Fin 2) ℝ) =
        (C₁ : Matrix (Fin 2) (Fin 2) ℝ) ^ (-(1 / 2 : ℝ)) *
          (diagPosCongr hd C₂ : Matrix (Fin 2) (Fin 2) ℝ) *
          (C₁ : Matrix (Fin 2) (Fin 2) ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [coe_congr, ← conjTranspose_eq_transpose_of_trivial, C₁.invSqrt.prop.1.eq, coe_invSqrt]
    obtain ⟨htr, hdet⟩ := hformula hd
    have htr_ev := trace_eq_sum_eigenvalues_two M.prop.1
    have hdet_ev := det_eq_prod_eigenvalues_two M.prop.1
    have hs_sq : s ^ 2 = (1 - ρ₁ ^ 2) / (1 - ρ₂ ^ 2) := Real.sq_sqrt (div_pos h1ρ₁ h1ρ₂).le
    have hd_sq : d 0 * d 1 = s := Real.mul_self_sqrt hs.le
    have hprod1 : M.prop.1.eigenvalues 0 * M.prop.1.eigenvalues 1 = 1 := by
      rw [← hdet_ev, hdet, hd_sq, hs_sq]
      field_simp [h1ρ₁.ne', h1ρ₂.ne']
    have hsum_u : M.prop.1.eigenvalues 0 + M.prop.1.eigenvalues 1 = u + u⁻¹ := by
      rw [← htr_ev, htr, hu_sum]
      have hd0 : d 0 ^ 2 = s := Real.sq_sqrt hs.le
      rw [hd0, mul_assoc (2 * ρ₁ * ρ₂), hd_sq]
      have hs_eq : s / (1 - ρ₁ ^ 2) = 1 / Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) := by
        dsimp [s]
        rw [Real.sqrt_div h1ρ₁.le, Real.sqrt_mul h1ρ₁.le]
        have hsq : Real.sqrt (1 - ρ₁ ^ 2) ^ 2 = 1 - ρ₁ ^ 2 := Real.sq_sqrt h1ρ₁.le
        field_simp [(Real.sqrt_pos.mpr h1ρ₁).ne', (Real.sqrt_pos.mpr h1ρ₂).ne']
        nlinarith [hsq]
      calc
        (s + s - 2 * ρ₁ * ρ₂ * s) / (1 - ρ₁ ^ 2)
            = 2 * (1 - ρ₁ * ρ₂) * (s / (1 - ρ₁ ^ 2)) := by ring
        _ = 2 * (1 - ρ₁ * ρ₂) / Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) := by
              rw [hs_eq]; ring
    have hev0_pos : 0 < M.prop.1.eigenvalues 0 := M.prop.eigenvalues_pos 0
    have hev1_eq : M.prop.1.eigenvalues 1 = (M.prop.1.eigenvalues 0)⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod1
    have hquad : (M.prop.1.eigenvalues 0 - u) * (M.prop.1.eigenvalues 0 - u⁻¹) = 0 := by
      have h1 : M.prop.1.eigenvalues 0 + (M.prop.1.eigenvalues 0)⁻¹ = u + u⁻¹ := by
        rwa [← hev1_eq]
      calc
        (M.prop.1.eigenvalues 0 - u) * (M.prop.1.eigenvalues 0 - u⁻¹)
            = M.prop.1.eigenvalues 0 * (M.prop.1.eigenvalues 0 + (M.prop.1.eigenvalues 0)⁻¹ -
                (u + u⁻¹)) := by
              field_simp [hev0_pos.ne', hu.ne']; ring
        _ = 0 := by rw [h1, sub_self, mul_zero]
    have habs_log : |Real.log (M.prop.1.eigenvalues 0)| = |δ| := by
      rcases mul_eq_zero.mp hquad with h0 | h0
      · rw [sub_eq_zero.mp h0]
        simp [u]
      · rw [sub_eq_zero.mp h0, Real.log_inv, abs_neg]
        simp [u]
    have hdist : dist C₁ (diagPosCongr hd C₂) = Real.sqrt 2 * |δ| := by
      rw [dist_def, ← hM_eq, ← dist_one_right_eq_frobNorm M, dist_one_right M, Fin.sum_univ_two,
        hev1_eq, Real.log_inv, neg_sq, ← two_mul, Real.sqrt_mul zero_le_two,
        Real.sqrt_sq_eq_abs, habs_log]
    exact (quotientAffineDist_le_dist_diagPosCongr C₁ C₂ hd).trans_eq hdist
  · refine le_csInf (nonempty_range_diagCongrDist C₁ C₂) ?_
    rintro _ ⟨d, rfl⟩
    dsimp only
    let M : PosDefMatrix (Fin 2) :=
      PosDefMatrix.congr (C₁.invSqrt : Matrix (Fin 2) (Fin 2) ℝ)
        C₁.invSqrt.prop.isUnit (diagPosCongr d.property C₂)
    have hM_eq : (M : Matrix (Fin 2) (Fin 2) ℝ) =
        (C₁ : Matrix (Fin 2) (Fin 2) ℝ) ^ (-(1 / 2 : ℝ)) *
          (diagPosCongr d.property C₂ : Matrix (Fin 2) (Fin 2) ℝ) *
          (C₁ : Matrix (Fin 2) (Fin 2) ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [coe_congr, ← conjTranspose_eq_transpose_of_trivial, C₁.invSqrt.prop.1.eq, coe_invSqrt]
    obtain ⟨htr, hdet⟩ := hformula d.property
    have htr_ev := trace_eq_sum_eigenvalues_two M.prop.1
    have hdet_ev := det_eq_prod_eigenvalues_two M.prop.1
    let μ₀ : ℝ := M.prop.1.eigenvalues 0
    let μ₁ : ℝ := M.prop.1.eigenvalues 1
    have hμ₀ : 0 < μ₀ := M.prop.eigenvalues_pos 0
    have hμ₁ : 0 < μ₁ := M.prop.eigenvalues_pos 1
    let t : ℝ := Real.sqrt (μ₀ / μ₁)
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hμ₀ hμ₁)
    have ht_sum : t + t⁻¹ = (μ₀ + μ₁) / Real.sqrt (μ₀ * μ₁) := by
      have h1 : t * Real.sqrt (μ₀ * μ₁) = μ₀ := by
        dsimp [t]
        rw [← Real.sqrt_mul (div_pos hμ₀ hμ₁).le]
        have : μ₀ / μ₁ * (μ₀ * μ₁) = μ₀ ^ 2 := by field_simp [hμ₁.ne']
        rw [this, Real.sqrt_sq hμ₀.le]
      have hsq : μ₁ * Real.sqrt (μ₀ / μ₁) = Real.sqrt (μ₀ * μ₁) := by
        calc
          μ₁ * Real.sqrt (μ₀ / μ₁) = Real.sqrt (μ₁ ^ 2) * Real.sqrt (μ₀ / μ₁) := by
            rw [Real.sqrt_sq hμ₁.le]
          _ = Real.sqrt (μ₁ ^ 2 * (μ₀ / μ₁)) :=
            (Real.sqrt_mul (sq_nonneg μ₁) (μ₀ / μ₁)).symm
          _ = Real.sqrt (μ₀ * μ₁) := by congr 1; field_simp [hμ₁.ne']
      have h2 : t⁻¹ * Real.sqrt (μ₀ * μ₁) = μ₁ := by
        rw [inv_mul_eq_iff_eq_mul₀ ht.ne']
        dsimp [t]
        linarith [hsq]
      have hden : 0 < Real.sqrt (μ₀ * μ₁) := Real.sqrt_pos.mpr (mul_pos hμ₀ hμ₁)
      calc
        t + t⁻¹ = (t * Real.sqrt (μ₀ * μ₁) + t⁻¹ * Real.sqrt (μ₀ * μ₁)) / Real.sqrt (μ₀ * μ₁) := by
          field_simp [hden.ne']
        _ = (μ₀ + μ₁) / Real.sqrt (μ₀ * μ₁) := by rw [h1, h2]
    have hle_sum : u + u⁻¹ ≤ t + t⁻¹ := by
      rw [hu_sum, ht_sum, ← htr_ev, ← hdet_ev, htr, hdet]
      have hdprod : 0 < d.val 0 * d.val 1 := mul_pos (d.property 0) (d.property 1)
      have hden : Real.sqrt ((1 - ρ₂ ^ 2) / (1 - ρ₁ ^ 2) * (d.val 0 * d.val 1) ^ 2) =
          d.val 0 * d.val 1 * Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) / (1 - ρ₁ ^ 2) := by
        rw [Real.sqrt_mul (div_pos h1ρ₂ h1ρ₁).le, Real.sqrt_sq hdprod.le,
          Real.sqrt_div h1ρ₂.le, Real.sqrt_mul h1ρ₁.le]
        have hsq : Real.sqrt (1 - ρ₁ ^ 2) ^ 2 = 1 - ρ₁ ^ 2 := Real.sq_sqrt h1ρ₁.le
        field_simp [(Real.sqrt_pos.mpr h1ρ₁).ne', (Real.sqrt_pos.mpr h1ρ₂).ne']
        nlinarith [hsq]
      rw [hden]
      have h1ρ₁ρ₂ : 0 < 1 - ρ₁ * ρ₂ := by nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]
      have hnum : 2 * (1 - ρ₁ * ρ₂) * (d.val 0 * d.val 1) ≤
          d.val 0 ^ 2 + d.val 1 ^ 2 - 2 * ρ₁ * ρ₂ * d.val 0 * d.val 1 := by
        nlinarith [sq_nonneg (d.val 0 - d.val 1), h1ρ₁ρ₂]
      have hden_pos : 0 < Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) :=
        Real.sqrt_pos.mpr (mul_pos h1ρ₁ h1ρ₂)
      rw [div_div_eq_mul_div, div_le_div_iff₀ hden_pos (mul_pos hdprod hden_pos)]
      have hmul_le := mul_le_mul_of_nonneg_right hnum hden_pos.le
      calc
        2 * (1 - ρ₁ * ρ₂) * (d.val 0 * d.val 1 * Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)))
            = (2 * (1 - ρ₁ * ρ₂) * (d.val 0 * d.val 1)) *
                Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) := by ring
        _ ≤ (d.val 0 ^ 2 + d.val 1 ^ 2 - 2 * ρ₁ * ρ₂ * d.val 0 * d.val 1) *
              Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) := hmul_le
        _ = (d.val 0 ^ 2 + d.val 1 ^ 2 - 2 * ρ₁ * ρ₂ * d.val 0 * d.val 1) / (1 - ρ₁ ^ 2) *
              (1 - ρ₁ ^ 2) * Real.sqrt ((1 - ρ₁ ^ 2) * (1 - ρ₂ ^ 2)) := by
            field_simp [h1ρ₁.ne']
    have hlogt : Real.log t = (1 / 2 : ℝ) * (Real.log μ₀ - Real.log μ₁) := by
      dsimp [t]
      rw [Real.sqrt_eq_rpow, Real.log_rpow (div_pos hμ₀ hμ₁), Real.log_div hμ₀.ne' hμ₁.ne']
    have habs_diff : |δ| ≤ |(1 / 2 : ℝ) * (Real.log μ₀ - Real.log μ₁)| := by
      rw [← hlogt]
      simpa [u] using abs_log_ge_of_add_inv_ge ht hu hle_sum
    have hsq_bound : 2 * δ ^ 2 ≤ Real.log μ₀ ^ 2 + Real.log μ₁ ^ 2 := by
      have h1 : δ ^ 2 ≤ ((1 / 2 : ℝ) * (Real.log μ₀ - Real.log μ₁)) ^ 2 :=
        sq_le_sq.mpr habs_diff
      nlinarith [sq_nonneg (Real.log μ₀ + Real.log μ₁)]
    rw [dist_def, ← hM_eq, ← dist_one_right_eq_frobNorm M, dist_one_right M, Fin.sum_univ_two,
      ← Real.sqrt_sq_eq_abs δ, ← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt hsq_bound

end Bivariate

end PosDefMatrix

end Matrix
