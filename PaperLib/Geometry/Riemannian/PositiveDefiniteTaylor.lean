/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Local Third-Order Taylor Expansion of Affine-Invariant Distance

This module under standard Lean axioms establishes Frobenius norm inequalities, spectral
logarithmic remainder bounds, local Lipschitz continuity of the matrix inverse square root on
`Matrix.PosDefMatrix n`, and the local third-order Taylor expansion of the squared
affine-invariant Riemannian distance around `(C, C)`:
$$d_{\mathrm{AI}}(A, B)^2 = G_C(B - A, B - A) +
  O\bigl((\|A - C\|_F + \|B - C\|_F)\,\|B - A\|_F^2\bigr).$$

## Main declarations

* `Matrix.PosDefMatrix.frobNorm_add_le`, `Matrix.PosDefMatrix.frobNorm_sub_le`,
  `Matrix.PosDefMatrix.abs_frobNorm_sub_le`, `Matrix.PosDefMatrix.abs_apply_le_frobNorm`,
  `Matrix.PosDefMatrix.frobNorm_mul_le`, `Matrix.PosDefMatrix.frobNorm_smul_eq`,
  `Matrix.PosDefMatrix.frobNorm_sum_le`: Frobenius norm submultiplicativity and triangle bounds.
* `Matrix.PosDefMatrix.dist_sq_sub_traceMetric_le`: local third-order Taylor expansion of
  `dist A B ^ 2` around `(C, C)` in terms of `traceMetric C (B - A) (B - A)`.

## References

* Argyn Kuketayev, *Connecting Riemannian Geometry and Statistical Inference for Correlation
  Matrices*, arXiv:2608.27209 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Matrix

namespace PosDefMatrix

/-! ### 1. Frobenius norm inequalities -/

section FrobNorm

variable {n : Type*} [Fintype n]

/-- Triangle inequality for the Frobenius norm on real matrices. -/
theorem frobNorm_add_le (A B : Matrix n n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hnonneg : 0 ≤ frobNorm A + frobNorm B :=
    add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  rw [← Real.sqrt_sq hnonneg, frobNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hcs : (∑ i : n, ∑ j : n, A i j * B i j) ^ 2 ≤ frobNormSq A * frobNormSq B := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
      (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
    simpa only [frobNormSq_def, Fintype.sum_prod_type] using h1
  have hcs' : ∑ i : n, ∑ j : n, A i j * B i j ≤ frobNorm A * frobNorm B := by
    rw [frobNorm_def, frobNorm_def, ← Real.sqrt_mul (frobNormSq_nonneg A)]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : frobNormSq (A + B) =
      frobNorm A ^ 2 + 2 * (∑ i : n, ∑ j : n, A i j * B i j) + frobNorm B ^ 2 := by
    rw [frobNorm_sq, frobNorm_sq]
    simp only [frobNormSq_def, Matrix.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  nlinarith

/-- Triangle inequality for matrix subtraction in the Frobenius norm. -/
theorem frobNorm_sub_le (A B : Matrix n n ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg, ← frobNorm_neg B]
  exact frobNorm_add_le A (-B)

/-- Reverse triangle inequality for the Frobenius norm. -/
theorem abs_frobNorm_sub_le (A B : Matrix n n ℝ) :
    |frobNorm A - frobNorm B| ≤ frobNorm (A - B) := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 := frobNorm_add_le (B - A) A
    rw [sub_add_cancel, ← neg_sub A B, frobNorm_neg] at h1
    linarith
  · have h2 := frobNorm_add_le (A - B) B
    rw [sub_add_cancel] at h2
    linarith

/-- Each matrix entry is bounded in absolute value by the Frobenius norm. -/
theorem abs_apply_le_frobNorm (A : Matrix n n ℝ) (i j : n) : |A i j| ≤ frobNorm A := by
  rw [frobNorm_def, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSq_def]
  have hinner : A i j ^ 2 ≤ ∑ j' : n, A i j' ^ 2 :=
    Finset.single_le_sum (fun j' _ ↦ sq_nonneg (A i j')) (Finset.mem_univ j)
  exact hinner.trans
    (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ sq_nonneg (A i' j'))
      (Finset.mem_univ i))

/-- Submultiplicativity of the Frobenius norm under matrix multiplication. -/
theorem frobNorm_mul_le (A B : Matrix n n ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  rw [frobNorm_def, frobNorm_def, frobNorm_def, ← Real.sqrt_mul (frobNormSq_nonneg A)]
  refine Real.sqrt_le_sqrt ?_
  simp only [frobNormSq_def, Matrix.mul_apply]
  calc
    ∑ i : n, ∑ j : n, (∑ k : n, A i k * B k j) ^ 2
        ≤ ∑ i : n, ∑ j : n, (∑ k : n, A i k ^ 2) * (∑ k : n, B k j ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ B k j)
    _ = (∑ i : n, ∑ k : n, A i k ^ 2) * (∑ j : n, ∑ k : n, B k j ^ 2) := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ i : n, ∑ k : n, A i k ^ 2) * (∑ k : n, ∑ j : n, B k j ^ 2) := by
          congr 1; exact Finset.sum_comm

/-- Scalar homogeneity of the Frobenius norm. -/
theorem frobNorm_smul_eq (c : ℝ) (A : Matrix n n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  simp only [frobNorm_def, frobNormSq_def, Matrix.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Finite sum triangle inequality for the Frobenius norm. -/
theorem frobNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (frobNorm_add_le _ _).trans (add_le_add_right ih (frobNorm (f a)))

section L2Op

variable [DecidableEq n]

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_frobNorm (X : Matrix n n ℝ) : ‖X‖ ≤ frobNorm X := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg X) fun v ↦ ?_
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (frobNorm_nonneg X) (norm_nonneg v))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow, frobNorm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.toEuclideanLin, Real.norm_eq_abs, sq_abs, frobNormSq_def]
  change ∑ i : n, (∑ j : n, X i j * v.ofLp j) ^ 2 ≤
    (∑ i : n, ∑ j : n, X i j ^ 2) * (∑ j : n, v.ofLp j ^ 2)
  calc
    ∑ i : n, (∑ j : n, X i j * v.ofLp j) ^ 2
        ≤ ∑ i : n, (∑ j : n, X i j ^ 2) * (∑ j : n, v.ofLp j ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ X i j) (fun j ↦ v.ofLp j)
    _ = (∑ i : n, ∑ j : n, X i j ^ 2) * (∑ j : n, v.ofLp j ^ 2) := by
          rw [← Finset.sum_mul]

private lemma frobNorm_le_card_mul_l2_opNorm (X : Matrix n n ℝ) :
    frobNorm X ≤ (Fintype.card n : ℝ) * ‖X‖ := by
  have hnonneg : 0 ≤ (Fintype.card n : ℝ) * ‖X‖ :=
    mul_nonneg (Nat.cast_nonneg _) (norm_nonneg X)
  rw [frobNorm_def, ← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [frobNormSq_def]
  calc
    ∑ i : n, ∑ j : n, X i j ^ 2 ≤ ∑ _i : n, ∑ _j : n, ‖X‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hij : |X i j| ≤ ‖X‖ := by
        simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm X i j
      nlinarith [abs_nonneg (X i j), norm_nonneg X, sq_abs (X i j)]
    _ = ((Fintype.card n : ℝ) * ‖X‖) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end L2Op

end FrobNorm

/-! ### 2. Spectral logarithmic expansion and local Taylor bound -/

section LocalTaylor

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma frobNormSq_diagonal (d : n → ℝ) :
    frobNormSq (Matrix.diagonal d) = ∑ i : n, d i ^ 2 := by
  simp only [frobNormSq_def, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma cfc_diagonal_apply (f : ℝ → ℝ) (d : n → ℝ) :
    cfc f (Matrix.diagonal d) = Matrix.diagonal (fun i : n ↦ f (d i)) := by
  have hdiag : Matrix.IsHermitian (Matrix.diagonal d) := by
    ext i j
    simp only [conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    split_ifs <;> simp_all
  ext i j
  have heig : (Matrix.diagonal d).toEuclideanLin (EuclideanSpace.single j 1) =
      (d j : ℝ) • EuclideanSpace.single j 1 := by
    ext k
    simp [Matrix.toEuclideanLin, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
  have hcfc := Matrix.IsHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul hdiag f heig
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ n ↦ v.ofLp i) hcfc
  simp only [Matrix.toEuclideanLin, EuclideanSpace.single, PiLp.single_apply,
    PiLp.smul_apply, smul_eq_mul, toLpLin_apply, mulVec, dotProduct,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoord
  by_cases hij : i = j
  · simp only [Matrix.diagonal_apply, hij, ↓reduceIte] at hcoord ⊢
    exact hcoord
  · simp only [Matrix.diagonal_apply, hij, ↓reduceIte] at hcoord ⊢
    exact hcoord

private lemma frobNormSq_eq_sum_eigenvalues_sq {E : Matrix n n ℝ} (hE : E.IsHermitian) :
    frobNormSq E = ∑ i : n, hE.eigenvalues i ^ 2 := by
  have hspec := hE.spectral_theorem
  have hU2 : (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ *
      (hE.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hE.eigenvectorUnitary
  have hdiag : (diagonal (RCLike.ofReal ∘ hE.eigenvalues) : Matrix n n ℝ) =
      diagonal hE.eigenvalues := by
    ext i j; simp
  let U : Matrix n n ℝ := hE.eigenvectorUnitary
  let D : Matrix n n ℝ := diagonal hE.eigenvalues
  have hE_eq : E = U * D * Uᵀ := by
    conv_lhs => rw [hspec]
    simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, hdiag, U, D]
  rw [frobNormSq_eq_trace_transpose_mul]
  conv_lhs => rw [hE_eq]
  have hEt : (U * D * Uᵀ)ᵀ = U * D * Uᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc]
  rw [hEt]
  have h1 : (U * D * Uᵀ) * (U * D * Uᵀ) = U * D * D * Uᵀ := by
    calc
      (U * D * Uᵀ) * (U * D * Uᵀ)
          = U * D * ((Uᵀ * U) * (D * Uᵀ)) := by simp only [Matrix.mul_assoc]
      _ = U * D * (D * Uᵀ) := by rw [hU2, Matrix.one_mul]
      _ = U * D * D * Uᵀ := by rw [← Matrix.mul_assoc]
  rw [h1, trace_mul_cycle]
  dsimp only [U, D]
  simp only [← Matrix.mul_assoc, hU2, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
    trace_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ (sq (hE.eigenvalues i)).symm

private lemma abs_eigenvalue_le_frobNorm {E : Matrix n n ℝ} (hE : E.IsHermitian) (i : n) :
    |hE.eigenvalues i| ≤ frobNorm E := by
  rw [frobNorm_def, frobNormSq_eq_sum_eigenvalues_sq hE, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (hE.eigenvalues j)) (Finset.mem_univ i))

private lemma abs_log_one_add_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  rw [abs_le] at hx
  have h1x : 0 < 1 + x := by linarith
  have hupper : Real.log (1 + x) - x ≤ 2 * x ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos h1x
    nlinarith [sq_nonneg x]
  have hlower : -(2 * x ^ 2) ≤ Real.log (1 + x) - x := by
    have hinv : 0 < (1 + x)⁻¹ := inv_pos.mpr h1x
    have h1 := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at h1
    have h2 : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := by linarith
    have h3 : (1 + x)⁻¹ ≤ 1 - x + 2 * x ^ 2 := by
      have hpos : 0 < 1 - x + 2 * x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 4)]
      rw [inv_le_comm₀ h1x hpos, inv_le_iff_one_le_mul₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma isUnit_transpose_eigenvectorUnitary {E : Matrix n n ℝ} (hE : E.IsHermitian) :
    IsUnit ((hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have hd : ((hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ).det *
      (hE.eigenvectorUnitary : Matrix n n ℝ).det = 1 := by
    rw [← Matrix.det_mul]
    have hU2 : (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ *
        (hE.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_star_mul_self hE.eigenvectorUnitary
    rw [hU2, Matrix.det_one]
  rw [h0, zero_mul] at hd
  exact zero_ne_one hd

private lemma one_add_eq_conj_diagonal {E : Matrix n n ℝ} (hE : E.IsHermitian) :
    1 + E = (hE.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal (fun i : n ↦ 1 + hE.eigenvalues i) *
      (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have hspec := hE.spectral_theorem
  have hdiag : (diagonal (RCLike.ofReal ∘ hE.eigenvalues) : Matrix n n ℝ) =
      diagonal hE.eigenvalues := by
    ext i j; simp
  have hU1 : (hE.eigenvectorUnitary : Matrix n n ℝ) *
      (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have h1d : (1 : Matrix n n ℝ) + diagonal hE.eigenvalues =
      diagonal (fun i : n ↦ 1 + hE.eigenvalues i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  calc
    1 + E = (hE.eigenvectorUnitary : Matrix n n ℝ) * (1 : Matrix n n ℝ) *
          (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ +
        (hE.eigenvectorUnitary : Matrix n n ℝ) * diagonal hE.eigenvalues *
          (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
        rw [Matrix.mul_one, hU1]
        conv_lhs => rhs; rw [hspec]
        simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
          conjTranspose_eq_transpose_of_trivial, hdiag]
    _ = ((hE.eigenvectorUnitary : Matrix n n ℝ) * (1 : Matrix n n ℝ) +
          (hE.eigenvectorUnitary : Matrix n n ℝ) * diagonal hE.eigenvalues) *
          (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
        rw [Matrix.add_mul]
    _ = (hE.eigenvectorUnitary : Matrix n n ℝ) *
          ((1 : Matrix n n ℝ) + diagonal hE.eigenvalues) *
          (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
        rw [Matrix.mul_add]
    _ = (hE.eigenvectorUnitary : Matrix n n ℝ) *
          diagonal (fun i : n ↦ 1 + hE.eigenvalues i) *
          (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
        rw [h1d]

private lemma posDef_one_add_of_frobNorm_le_half {E : Matrix n n ℝ} (hE : E.IsHermitian)
    (hsmall : frobNorm E ≤ 1 / 2) : (1 + E).PosDef := by
  have hpos : (diagonal (fun i : n ↦ 1 + hE.eigenvalues i)).PosDef := by
    refine PosDef.diagonal fun i ↦ ?_
    have hle := (abs_eigenvalue_le_frobNorm hE i).trans hsmall
    linarith [(abs_le.mp hle).1]
  rw [one_add_eq_conj_diagonal hE]
  have hUunit := isUnit_transpose_eigenvectorUnitary hE
  have hconj := hpos.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hUunit)
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hconj

private lemma dist_one_right_sq_sub_frobNormSq_le {E : Matrix n n ℝ} (hE : E.IsHermitian)
    (hsmall : frobNorm E ≤ 1 / 2) :
    |dist (⟨1 + E, posDef_one_add_of_frobNorm_le_half hE hsmall⟩ : PosDefMatrix n) 1 ^ 2 -
        frobNormSq E| ≤ 6 * frobNorm E ^ 3 := by
  have hU1 : (hE.eigenvectorUnitary : Matrix n n ℝ) *
      (hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have hUunit := isUnit_transpose_eigenvectorUnitary hE
  let D : PosDefMatrix n :=
    ⟨diagonal (fun i : n ↦ 1 + hE.eigenvalues i), PosDef.diagonal fun i ↦ by
      have hle := (abs_eigenvalue_le_frobNorm hE i).trans hsmall
      linarith [(abs_le.mp hle).1]⟩
  have hcongr_D : PosDefMatrix.congr ((hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ) hUunit D =
      ⟨1 + E, posDef_one_add_of_frobNorm_le_half hE hsmall⟩ := by
    ext : 1
    rw [coe_congr, transpose_transpose]
    exact (one_add_eq_conj_diagonal hE).symm
  have hcongr_one : PosDefMatrix.congr ((hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ) hUunit 1 = 1 := by
    ext : 1
    rw [coe_congr, transpose_transpose, coe_one, Matrix.mul_one, hU1]
  have hdist_eq : dist (⟨1 + E, posDef_one_add_of_frobNorm_le_half hE hsmall⟩ : PosDefMatrix n) 1 =
      dist D 1 := by
    calc
      dist (⟨1 + E, posDef_one_add_of_frobNorm_le_half hE hsmall⟩ : PosDefMatrix n) 1
          = dist (PosDefMatrix.congr ((hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ) hUunit D)
              (PosDefMatrix.congr ((hE.eigenvectorUnitary : Matrix n n ℝ)ᵀ) hUunit 1) := by
            rw [hcongr_D, hcongr_one]
      _ = dist D 1 := dist_congr _ hUunit D 1
  have hdist_D : dist D 1 ^ 2 = ∑ i : n, Real.log (1 + hE.eigenvalues i) ^ 2 := by
    rw [dist_one_right_eq_frobNorm D, frobNorm_sq]
    have hcfc : cfc Real.log (D : Matrix n n ℝ) =
        diagonal (fun i : n ↦ Real.log (1 + hE.eigenvalues i)) :=
      cfc_diagonal_apply Real.log (fun i : n ↦ 1 + hE.eigenvalues i)
    rw [hcfc, frobNormSq_diagonal]
  rw [hdist_eq, hdist_D, frobNormSq_eq_sum_eigenvalues_sq hE, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i : n, |Real.log (1 + hE.eigenvalues i) ^ 2 - hE.eigenvalues i ^ 2|
        ≤ ∑ i : n, 6 * frobNorm E * hE.eigenvalues i ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          let x := hE.eigenvalues i
          have hx_le : |x| ≤ frobNorm E := abs_eigenvalue_le_frobNorm hE i
          have hx_half : |x| ≤ 1 / 2 := hx_le.trans hsmall
          have hr : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := abs_log_one_add_sub_self_le hx_half
          have hsum_abs : |Real.log (1 + x) + x| ≤ 3 * |x| := by
            have h1 : Real.log (1 + x) + x = (Real.log (1 + x) - x) + 2 * x := by ring
            rw [h1]
            calc
              |(Real.log (1 + x) - x) + 2 * x|
                  ≤ |Real.log (1 + x) - x| + |2 * x| := abs_add_le _ _
              _ ≤ 2 * x ^ 2 + 2 * |x| := by
                    rw [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
                    linarith
              _ = 2 * |x| ^ 2 + 2 * |x| := by rw [sq_abs]
              _ ≤ 3 * |x| := by nlinarith [abs_nonneg x, hx_half]
          have hdiff : Real.log (1 + x) ^ 2 - x ^ 2 =
              (Real.log (1 + x) - x) * (Real.log (1 + x) + x) := by ring
          rw [hdiff, abs_mul]
          calc
            |Real.log (1 + x) - x| * |Real.log (1 + x) + x|
                ≤ (2 * x ^ 2) * (3 * |x|) :=
                  mul_le_mul hr hsum_abs (abs_nonneg _) (by positivity)
            _ = 6 * |x| * x ^ 2 := by ring
            _ ≤ 6 * frobNorm E * x ^ 2 := by gcongr
    _ = 6 * frobNorm E * (∑ i : n, hE.eigenvalues i ^ 2) := by
          rw [← Finset.mul_sum]
    _ = 6 * frobNorm E ^ 3 := by
          rw [← frobNormSq_eq_sum_eigenvalues_sq hE, ← frobNorm_sq]
          ring

private lemma exists_invSqrt_lipschitz (C : PosDefMatrix n) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ L₀ : ℝ, 0 ≤ L₀ ∧
      ∀ A : PosDefMatrix n,
        frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₀ →
        frobNorm ((A.invSqrt : Matrix n n ℝ) - (C.invSqrt : Matrix n n ℝ)) ≤
          L₀ * frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
  open scoped Matrix.Norms.L2Operator in
  have hconv : Convex ℝ {P : Matrix n n ℝ | P.PosDef} := by
    intro P hP Q hQ a b ha hb hab
    by_cases ha0 : a = 0
    · subst ha0
      simp only [zero_add] at hab
      subst hab
      simpa using hQ
    · by_cases hb0 : b = 0
      · subst hb0
        simp only [add_zero] at hab
        subst hab
        simpa using hP
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        exact (hP.smul ha_pos).add (hQ.smul hb_pos)
  have hcont : ContDiffWithinAt ℝ 1 (fun P : Matrix n n ℝ ↦ P ^ (-(1 / 2 : ℝ)))
      {P | P.PosDef} (C : Matrix n n ℝ) :=
    (Matrix.contDiffOn_rpow (n := n) (𝕜 := ℝ) (k := 1) (-(1 / 2 : ℝ))) _ C.prop
  obtain ⟨Klip, t, ht, hlip⟩ := hcont.exists_lipschitzOnWith hconv
  obtain ⟨u, hu_nhds, hu_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ht
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu_nhds
  refine ⟨r, hr_pos, (Fintype.card n : ℝ) * (Klip : ℝ), by positivity, fun A hA ↦ ?_⟩
  have hA_ball : (A : Matrix n n ℝ) ∈ Metric.closedBall (C : Matrix n n ℝ) r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (l2_opNorm_le_frobNorm _).trans hA
  have hC_ball : (C : Matrix n n ℝ) ∈ Metric.closedBall (C : Matrix n n ℝ) r :=
    Metric.mem_closedBall_self hr_pos.le
  have hdist_rpow :
      ‖(A : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) - (C : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))‖ ≤
        (Klip : ℝ) * ‖(A : Matrix n n ℝ) - (C : Matrix n n ℝ)‖ := by
    simpa only [dist_eq_norm] using
      hlip.dist_le_mul _ (hu_sub ⟨hr_sub hA_ball, A.prop⟩) _ (hu_sub ⟨hr_sub hC_ball, C.prop⟩)
  calc
    frobNorm ((A.invSqrt : Matrix n n ℝ) - (C.invSqrt : Matrix n n ℝ))
        ≤ (Fintype.card n : ℝ) *
            ‖(A : Matrix n n ℝ) ^ (-(1 / 2 : ℝ)) - (C : Matrix n n ℝ) ^ (-(1 / 2 : ℝ))‖ := by
          simpa only [coe_invSqrt] using frobNorm_le_card_mul_l2_opNorm _
    _ ≤ (Fintype.card n : ℝ) * ((Klip : ℝ) * ‖(A : Matrix n n ℝ) - (C : Matrix n n ℝ)‖) := by
          gcongr
    _ ≤ ((Fintype.card n : ℝ) * (Klip : ℝ)) *
          frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
          rw [mul_assoc]
          gcongr
          exact l2_opNorm_le_frobNorm _

/-- Local third-order Taylor expansion of the squared affine-invariant Riemannian distance around
`(C, C)`: there exist `δ₁ > 0` and `K₁ ≥ 0` such that for all `A, B : PosDefMatrix n` within
Frobenius distance `δ₁` of `C`,
`|dist A B ^ 2 - traceMetric C (B - A) (B - A)| ≤
  K₁ * (frobNorm (A - C) + frobNorm (B - C)) * frobNorm (B - A) ^ 2`. -/
theorem dist_sq_sub_traceMetric_le (C : PosDefMatrix n) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      ∀ A B : PosDefMatrix n,
        frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ →
        frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ →
        |dist A B ^ 2 -
            traceMetric C ((B : Matrix n n ℝ) - (A : Matrix n n ℝ))
              ((B : Matrix n n ℝ) - (A : Matrix n n ℝ))| ≤
          K₁ * (frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
              frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) *
            frobNorm ((B : Matrix n n ℝ) - (A : Matrix n n ℝ)) ^ 2 := by
  obtain ⟨δ₀, hδ₀, L₀, hL₀, hlip⟩ := exists_invSqrt_lipschitz C
  let p₀ : ℝ := frobNorm (C.invSqrt : Matrix n n ℝ)
  have hp₀ : 0 ≤ p₀ := frobNorm_nonneg _
  let M : ℝ := p₀ + L₀ * δ₀
  have hM : 0 ≤ M := by positivity
  let δ₁ : ℝ := min δ₀ (1 / (4 * (M ^ 2 + 1)))
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (by positivity)
  let K₁ : ℝ := 6 * M ^ 6 + L₀ * (M + p₀) * (M ^ 2 + p₀ ^ 2)
  refine ⟨δ₁, hδ₁, K₁, by positivity, fun A B hAC hBC ↦ ?_⟩
  have hAC₀ : frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₀ :=
    hAC.trans (min_le_left _ _)
  have hAinv_diff :
      frobNorm ((A.invSqrt : Matrix n n ℝ) - (C.invSqrt : Matrix n n ℝ)) ≤
        L₀ * frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) := hlip A hAC₀
  have hAinv_le : frobNorm (A.invSqrt : Matrix n n ℝ) ≤ M := by
    have htri := frobNorm_add_le
      ((A.invSqrt : Matrix n n ℝ) - (C.invSqrt : Matrix n n ℝ)) (C.invSqrt : Matrix n n ℝ)
    rw [sub_add_cancel] at htri
    have hL : L₀ * frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ L₀ * δ₀ :=
      mul_le_mul_of_nonneg_left hAC₀ hL₀
    linarith
  let Y : Matrix n n ℝ := (B : Matrix n n ℝ) - (A : Matrix n n ℝ)
  have hY_le : frobNorm Y ≤
      frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
    have h1 : Y = ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) -
        ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by ext i j; simp [Y]
    rw [h1, add_comm]
    exact frobNorm_sub_le _ _
  let E : Matrix n n ℝ :=
    (A.invSqrt : Matrix n n ℝ) * Y * (A.invSqrt : Matrix n n ℝ)
  let E₀ : Matrix n n ℝ :=
    (C.invSqrt : Matrix n n ℝ) * Y * (C.invSqrt : Matrix n n ℝ)
  have hE_norm : frobNorm E ≤ M ^ 2 * frobNorm Y := by
    calc
      frobNorm E ≤ frobNorm ((A.invSqrt : Matrix n n ℝ) * Y) *
          frobNorm (A.invSqrt : Matrix n n ℝ) := frobNorm_mul_le _ _
      _ ≤ (frobNorm (A.invSqrt : Matrix n n ℝ) * frobNorm Y) *
          frobNorm (A.invSqrt : Matrix n n ℝ) :=
        mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
      _ ≤ (M * frobNorm Y) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_right hAinv_le (frobNorm_nonneg _)) hAinv_le
          (frobNorm_nonneg _) (mul_nonneg hM (frobNorm_nonneg _))
      _ = M ^ 2 * frobNorm Y := by ring
  have hE₀_norm : frobNorm E₀ ≤ p₀ ^ 2 * frobNorm Y := by
    calc
      frobNorm E₀ ≤ frobNorm ((C.invSqrt : Matrix n n ℝ) * Y) *
          frobNorm (C.invSqrt : Matrix n n ℝ) := frobNorm_mul_le _ _
      _ ≤ (frobNorm (C.invSqrt : Matrix n n ℝ) * frobNorm Y) *
          frobNorm (C.invSqrt : Matrix n n ℝ) :=
        mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
      _ = p₀ ^ 2 * frobNorm Y := by ring
  have hE_small : frobNorm E ≤ 1 / 2 := by
    have hδ₁_le : δ₁ ≤ 1 / (4 * (M ^ 2 + 1)) := min_le_right _ _
    have h1 : M ^ 2 * frobNorm Y ≤ M ^ 2 * (2 * (1 / (4 * (M ^ 2 + 1)))) := by
      have : frobNorm Y ≤ 2 * (1 / (4 * (M ^ 2 + 1))) := by linarith
      exact mul_le_mul_of_nonneg_left this (sq_nonneg M)
    have h2 : M ^ 2 * (2 * (1 / (4 * (M ^ 2 + 1)))) ≤ 1 / 2 := by
      have hrew : M ^ 2 * (2 * (1 / (4 * (M ^ 2 + 1)))) = (2 * M ^ 2) / (4 * (M ^ 2 + 1)) := by
        ring
      rw [hrew, div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [sq_nonneg M]
    linarith
  have hE_herm : E.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    have hAt : ((A.invSqrt : Matrix n n ℝ))ᵀ = (A.invSqrt : Matrix n n ℝ) := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact A.invSqrt.prop.1.eq
    have hYt : Yᵀ = Y := by
      have hBt : ((B : Matrix n n ℝ))ᵀ = (B : Matrix n n ℝ) := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact B.prop.1.eq
      have hAt' : ((A : Matrix n n ℝ))ᵀ = (A : Matrix n n ℝ) := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact A.prop.1.eq
      simp only [Y, transpose_sub, hBt, hAt']
    simp only [E, transpose_mul, hAt, hYt, Matrix.mul_assoc]
  have h1E_eq : (PosDefMatrix.congr (A.invSqrt : Matrix n n ℝ) A.invSqrt.prop.isUnit B :
      Matrix n n ℝ) = 1 + E := by
    have hAt : ((A.invSqrt : Matrix n n ℝ))ᵀ = (A.invSqrt : Matrix n n ℝ) := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact A.invSqrt.prop.1.eq
    have hcongrA : (PosDefMatrix.congr (A.invSqrt : Matrix n n ℝ) A.invSqrt.prop.isUnit A :
        Matrix n n ℝ) = 1 := by
      rw [← coe_one, congr_invSqrt_self A]
    have hB_eq : (B : Matrix n n ℝ) = (A : Matrix n n ℝ) + Y := by
      ext i j; simp [Y]
    rw [coe_congr, hAt]
    calc
      (A.invSqrt : Matrix n n ℝ) * (B : Matrix n n ℝ) * (A.invSqrt : Matrix n n ℝ)
          = (A.invSqrt : Matrix n n ℝ) * (A : Matrix n n ℝ) * (A.invSqrt : Matrix n n ℝ) +
              (A.invSqrt : Matrix n n ℝ) * Y * (A.invSqrt : Matrix n n ℝ) := by
            rw [hB_eq, Matrix.mul_add, Matrix.add_mul]
      _ = 1 + E := by
            have hA1 : (A.invSqrt : Matrix n n ℝ) * (A : Matrix n n ℝ) *
                (A.invSqrt : Matrix n n ℝ) = 1 := by
              simpa only [coe_congr, hAt] using hcongrA
            rw [hA1]
  have hdist_AB : dist A B =
      dist (⟨1 + E, posDef_one_add_of_frobNorm_le_half hE_herm hE_small⟩ : PosDefMatrix n) 1 := by
    have h1 : PosDefMatrix.congr (A.invSqrt : Matrix n n ℝ) A.invSqrt.prop.isUnit B =
        ⟨1 + E, posDef_one_add_of_frobNorm_le_half hE_herm hE_small⟩ := by
      ext : 1; exact h1E_eq
    calc
      dist A B = dist (PosDefMatrix.congr (A.invSqrt : Matrix n n ℝ) A.invSqrt.prop.isUnit A)
          (PosDefMatrix.congr (A.invSqrt : Matrix n n ℝ) A.invSqrt.prop.isUnit B) :=
        (dist_congr _ A.invSqrt.prop.isUnit A B).symm
      _ = dist 1
            (⟨1 + E, posDef_one_add_of_frobNorm_le_half hE_herm hE_small⟩ : PosDefMatrix n) := by
        rw [congr_invSqrt_self A, h1]
      _ = dist (⟨1 + E, posDef_one_add_of_frobNorm_le_half hE_herm hE_small⟩ : PosDefMatrix n) 1 :=
        dist_comm _ _
  have hE₀_tr : frobNormSq E₀ = traceMetric C Y Y := by
    have hCt : ((C.invSqrt : Matrix n n ℝ))ᵀ = (C.invSqrt : Matrix n n ℝ) := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact C.invSqrt.prop.1.eq
    have hYt : Yᵀ = Y := by
      have hBt : ((B : Matrix n n ℝ))ᵀ = (B : Matrix n n ℝ) := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact B.prop.1.eq
      have hAt' : ((A : Matrix n n ℝ))ᵀ = (A : Matrix n n ℝ) := by
        rw [← conjTranspose_eq_transpose_of_trivial]; exact A.prop.1.eq
      simp only [Y, transpose_sub, hBt, hAt']
    have hCinv_sq : (C.invSqrt : Matrix n n ℝ) * (C.invSqrt : Matrix n n ℝ) =
        (C : Matrix n n ℝ)⁻¹ := by
      have hmul : ((C.invSqrt : Matrix n n ℝ) * (C.invSqrt : Matrix n n ℝ)) *
          (C : Matrix n n ℝ) = 1 := by
        rw [← C.sqrt_mul_sqrt]
        calc
          ((C.invSqrt : Matrix n n ℝ) * (C.invSqrt : Matrix n n ℝ)) *
              ((C.sqrt : Matrix n n ℝ) * (C.sqrt : Matrix n n ℝ))
              = (C.invSqrt : Matrix n n ℝ) *
                  (((C.invSqrt : Matrix n n ℝ) * (C.sqrt : Matrix n n ℝ)) *
                    (C.sqrt : Matrix n n ℝ)) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [C.invSqrt_mul_sqrt, Matrix.one_mul, C.invSqrt_mul_sqrt]
      exact (Matrix.inv_eq_left_inv hmul).symm
    rw [frobNormSq_eq_trace_transpose_mul, traceMetric_def]
    simp only [E₀, transpose_mul, hCt, hYt, Matrix.mul_assoc]
    calc
      ((C.invSqrt : Matrix n n ℝ) * (Y * ((C.invSqrt : Matrix n n ℝ) *
          ((C.invSqrt : Matrix n n ℝ) * (Y * (C.invSqrt : Matrix n n ℝ)))))).trace
          = ((C.invSqrt : Matrix n n ℝ) * (Y * ((C : Matrix n n ℝ)⁻¹ *
              (Y * (C.invSqrt : Matrix n n ℝ))))).trace := by
            rw [← Matrix.mul_assoc (C.invSqrt : Matrix n n ℝ) (C.invSqrt : Matrix n n ℝ),
              hCinv_sq]
      _ = (((C.invSqrt : Matrix n n ℝ) * Y * (C : Matrix n n ℝ)⁻¹) * Y *
            (C.invSqrt : Matrix n n ℝ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((C.invSqrt : Matrix n n ℝ) *
            ((C.invSqrt : Matrix n n ℝ) * Y * (C : Matrix n n ℝ)⁻¹) * Y).trace :=
            trace_mul_cycle ((C.invSqrt : Matrix n n ℝ) * Y * (C : Matrix n n ℝ)⁻¹) Y
              (C.invSqrt : Matrix n n ℝ)
      _ = ((C : Matrix n n ℝ)⁻¹ * (Y * ((C : Matrix n n ℝ)⁻¹ * Y))).trace := by
            simp only [← Matrix.mul_assoc, hCinv_sq]
  have hY_nonneg : 0 ≤ frobNorm Y := frobNorm_nonneg _
  have hE_nonneg : 0 ≤ frobNorm E := frobNorm_nonneg _
  have hE_diff : frobNorm (E - E₀) ≤
      L₀ * (M + p₀) * frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) * frobNorm Y := by
    let Δ := (A.invSqrt : Matrix n n ℝ) - (C.invSqrt : Matrix n n ℝ)
    have hsplit : E - E₀ = Δ * Y * (A.invSqrt : Matrix n n ℝ) +
        (C.invSqrt : Matrix n n ℝ) * Y * Δ := by
      simp only [E, E₀, Δ, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hsplit]
    have h1 : frobNorm (Δ * Y * (A.invSqrt : Matrix n n ℝ)) ≤
        frobNorm Δ * frobNorm Y * M := by
      calc
        frobNorm (Δ * Y * (A.invSqrt : Matrix n n ℝ))
            ≤ frobNorm (Δ * Y) * frobNorm (A.invSqrt : Matrix n n ℝ) := frobNorm_mul_le _ _
        _ ≤ (frobNorm Δ * frobNorm Y) * M :=
          mul_le_mul (frobNorm_mul_le _ _) hAinv_le (frobNorm_nonneg _)
            (mul_nonneg (frobNorm_nonneg _) hY_nonneg)
    have h2 : frobNorm ((C.invSqrt : Matrix n n ℝ) * Y * Δ) ≤
        p₀ * frobNorm Y * frobNorm Δ := by
      calc
        frobNorm ((C.invSqrt : Matrix n n ℝ) * Y * Δ)
            ≤ frobNorm ((C.invSqrt : Matrix n n ℝ) * Y) * frobNorm Δ := frobNorm_mul_le _ _
        _ ≤ (p₀ * frobNorm Y) * frobNorm Δ :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _)
    calc
      frobNorm (Δ * Y * (A.invSqrt : Matrix n n ℝ) + (C.invSqrt : Matrix n n ℝ) * Y * Δ)
          ≤ frobNorm (Δ * Y * (A.invSqrt : Matrix n n ℝ)) +
              frobNorm ((C.invSqrt : Matrix n n ℝ) * Y * Δ) := frobNorm_add_le _ _
      _ ≤ frobNorm Δ * frobNorm Y * M + p₀ * frobNorm Y * frobNorm Δ := by linarith
      _ = frobNorm Δ * (M + p₀) * frobNorm Y := by ring
      _ ≤ (L₀ * frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ))) * (M + p₀) * frobNorm Y := by
            gcongr
      _ = L₀ * (M + p₀) * frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) * frobNorm Y := by
            ring
  have hpart1 : |dist A B ^ 2 - frobNormSq E| ≤
      6 * M ^ 6 * (frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) * frobNorm Y ^ 2 := by
    rw [hdist_AB]
    refine (dist_one_right_sq_sub_frobNormSq_le hE_herm hE_small).trans ?_
    calc
      6 * frobNorm E ^ 3 ≤ 6 * (M ^ 2 * frobNorm Y) ^ 3 := by gcongr
      _ = 6 * M ^ 6 * frobNorm Y * frobNorm Y ^ 2 := by ring
      _ ≤ 6 * M ^ 6 * (frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) * frobNorm Y ^ 2 := by
          gcongr
  have hpart2 : |frobNormSq E - frobNormSq E₀| ≤
      L₀ * (M + p₀) * (M ^ 2 + p₀ ^ 2) *
        (frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
          frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) * frobNorm Y ^ 2 := by
    rw [← frobNorm_sq, ← frobNorm_sq,
      show frobNorm E ^ 2 - frobNorm E₀ ^ 2 =
        (frobNorm E - frobNorm E₀) * (frobNorm E + frobNorm E₀) by ring, abs_mul]
    have hsum_nonneg : 0 ≤ frobNorm E + frobNorm E₀ :=
      add_nonneg hE_nonneg (frobNorm_nonneg _)
    have hp₀_sq : 0 ≤ M ^ 2 + p₀ ^ 2 := by positivity
    rw [abs_of_nonneg hsum_nonneg]
    calc
      |frobNorm E - frobNorm E₀| * (frobNorm E + frobNorm E₀)
          ≤ frobNorm (E - E₀) * (M ^ 2 * frobNorm Y + p₀ ^ 2 * frobNorm Y) :=
            mul_le_mul (abs_frobNorm_sub_le E E₀) (by linarith) hsum_nonneg (frobNorm_nonneg _)
      _ ≤ (L₀ * (M + p₀) * frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) * frobNorm Y) *
            ((M ^ 2 + p₀ ^ 2) * frobNorm Y) := by
            have h1 : M ^ 2 * frobNorm Y + p₀ ^ 2 * frobNorm Y =
                (M ^ 2 + p₀ ^ 2) * frobNorm Y := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right hE_diff (mul_nonneg hp₀_sq hY_nonneg)
      _ = L₀ * (M + p₀) * (M ^ 2 + p₀ ^ 2) *
            frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) * frobNorm Y ^ 2 := by ring
      _ ≤ L₀ * (M + p₀) * (M ^ 2 + p₀ ^ 2) *
            (frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
              frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) * frobNorm Y ^ 2 := by
            have hnn : 0 ≤ frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ)) := frobNorm_nonneg _
            gcongr
            linarith
  rw [← hE₀_tr]
  calc
    |dist A B ^ 2 - frobNormSq E₀|
        = |(dist A B ^ 2 - frobNormSq E) + (frobNormSq E - frobNormSq E₀)| := by ring_nf
    _ ≤ |dist A B ^ 2 - frobNormSq E| + |frobNormSq E - frobNormSq E₀| := abs_add_le _ _
    _ ≤ K₁ * (frobNorm ((A : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
          frobNorm ((B : Matrix n n ℝ) - (C : Matrix n n ℝ))) * frobNorm Y ^ 2 := by
          dsimp [K₁]
          linarith

end LocalTaylor

end PosDefMatrix

end Matrix
