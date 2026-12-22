/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PositiveDefiniteTaylor
public import PaperLib.Geometry.Riemannian.QuotientAffineDistance

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Upper Third-Order Taylor Bound for Quotient-Affine Distance

This module under standard Lean axioms establishes the local upper third-order Taylor bound for
the squared quotient-affine distance around `(C, C)` on `Matrix.PosDefMatrix n`, together with
coercivity and operator-norm bounds for the vertical and horizontal subspaces of the quotient-affine
metric.

## Main declarations

* `Matrix.PosDefMatrix.exists_quotientAffineDist_sq_sub_quotientAffineMetric_upper`: local
  upper third-order Taylor bound for `quotientAffineDist C₁ C₂ ^ 2` around `(C, C)`.

## References

* Argyn Kuketayev, *Connecting Riemannian Geometry and Statistical Inference for Correlation
  Matrices*, arXiv:2608.27209 (2026) (source licensed under CC BY 4.0).
-/

noncomputable section

open Matrix
open scoped MatrixOrder Topology

namespace Matrix

namespace PosDefMatrix

section QuotientTaylorUpper

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Squared Frobenius norm of a diagonal matrix. -/
public lemma frobNormSq_diagonal (d : n → ℝ) :
    frobNormSq (Matrix.diagonal d) = ∑ i : n, d i ^ 2 := by
  simp only [frobNormSq_def, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Ne.symm hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Frobenius norm of a diagonal matrix as the Euclidean norm of its diagonal entries. -/
public lemma frobNorm_diagonal_eq_sqrt_sum_sq (d : n → ℝ) :
    frobNorm (Matrix.diagonal d) = Real.sqrt (∑ i : n, d i ^ 2) := by
  rw [frobNorm_def, frobNormSq_diagonal]

/-- Frobenius norm of a diagonal matrix bounded by the L1 norm of its diagonal. -/
public lemma frobNorm_diagonal_le_sum (d : n → ℝ) :
    frobNorm (Matrix.diagonal d) ≤ ∑ i : n, |d i| := by
  rw [frobNorm_diagonal_eq_sqrt_sum_sq]
  have hnonneg : 0 ≤ ∑ i : n, |d i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : n, d i ^ 2 = ∑ i : n, |d i| ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq_abs (d i)).symm
    _ ≤ (∑ i : n, |d i|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (d i)

omit [DecidableEq n] in
/-- Euclidean triangle inequality on finite index types. -/
public lemma l2_vec_triangle (a b : n → ℝ) :
    Real.sqrt (∑ i : n, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : n, a i ^ 2) + Real.sqrt (∑ i : n, b i ^ 2) := by
  have ha : 0 ≤ ∑ i : n, a i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hb : 0 ≤ ∑ i : n, b i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hnonneg : 0 ≤ Real.sqrt (∑ i : n, a i ^ 2) + Real.sqrt (∑ i : n, b i ^ 2) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  have hcs : ∑ i : n, a i * b i ≤ Real.sqrt (∑ i : n, a i ^ 2) * Real.sqrt (∑ i : n, b i ^ 2) := by
    rw [← Real.sqrt_mul ha]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hexp : ∑ i : n, (a i + b i) ^ 2 =
      (∑ i : n, a i ^ 2) + 2 * (∑ i : n, a i * b i) + (∑ i : n, b i ^ 2) := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  rw [hexp, add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith

/-- Frobenius operator bound for the affine-invariant trace metric. -/
public lemma abs_traceMetric_le (C : PosDefMatrix n) (U V : Matrix n n ℝ) :
    |traceMetric C U V| ≤ frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2 * frobNorm U * frobNorm V := by
  rw [traceMetric_def]
  have htr_cs : ∀ A B : Matrix n n ℝ, |(A * B).trace| ≤ frobNorm A * frobNorm B := by
    intro A B
    simp only [trace, diag_apply, Matrix.mul_apply]
    calc
      |∑ i : n, ∑ j : n, A i j * B j i|
          ≤ ∑ i : n, ∑ j : n, |A i j| * |B j i| := by
            refine (Finset.abs_sum_le_sum_abs (f := fun i : n ↦ ∑ j : n, A i j * B j i)
              Finset.univ).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            simpa only [abs_mul] using
              Finset.abs_sum_le_sum_abs (f := fun j : n ↦ A i j * B j i) Finset.univ
      _ ≤ frobNorm A * frobNorm B := by
            rw [frobNorm_def, frobNorm_def, ← Real.sqrt_mul (frobNormSq_nonneg A)]
            refine Real.le_sqrt_of_sq_le ?_
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
              (fun p ↦ |A p.1 p.2|) (fun p ↦ |B p.2 p.1|)
            simp only [Fintype.sum_prod_type, sq_abs] at hcs
            calc
              (∑ i : n, ∑ j : n, |A i j| * |B j i|) ^ 2
                  ≤ (∑ i : n, ∑ j : n, A i j ^ 2) * ∑ i : n, ∑ j : n, B j i ^ 2 := hcs
              _ = frobNormSq A * frobNormSq B := by
                    rw [frobNormSq_def, frobNormSq_def,
                      Finset.sum_comm (f := fun i j ↦ B i j ^ 2)]
  rw [Matrix.mul_assoc ((C : Matrix n n ℝ)⁻¹ * U) (C : Matrix n n ℝ)⁻¹ V]
  calc
    |(((C : Matrix n n ℝ)⁻¹ * U) * ((C : Matrix n n ℝ)⁻¹ * V)).trace|
        ≤ frobNorm ((C : Matrix n n ℝ)⁻¹ * U) *
            frobNorm ((C : Matrix n n ℝ)⁻¹ * V) := htr_cs _ _
    _ ≤ (frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm U) *
          (frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm V) :=
        mul_le_mul (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
          (frobNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _))
    _ = frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2 * frobNorm U * frobNorm V := by ring

/-- Second-order expansion of a positive diagonal congruence perturbation. -/
public lemma diagPosCongr_sub_eq {d : n → ℝ} (hd : ∀ i, 0 < d i) (C C₂ : PosDefMatrix n) :
    (diagPosCongr hd C₂ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ) =
      (∑ k : n, (d k - 1) • C.verticalScaleDir k) +
        (Matrix.diagonal (fun k ↦ d k - 1) * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
          ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal (fun k ↦ d k - 1) +
          Matrix.diagonal (fun k ↦ d k - 1) * (C₂ : Matrix n n ℝ) *
            Matrix.diagonal (fun k ↦ d k - 1)) := by
  ext i j
  simp only [coe_diagPosCongr, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
    verticalScaleDir_apply, mul_add, sub_mul, mul_sub, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Coercivity of the trace metric along vertical log-scale directions. -/
public lemma exists_vertical_coercive (C : PosDefMatrix n) :
    ∃ c_vert : ℝ, 0 < c_vert ∧
      ∀ β : n → ℝ,
        c_vert * (∑ k : n, β k ^ 2) ≤
          traceMetric C (∑ k : n, β k • C.verticalScaleDir k)
            (∑ k : n, β k • C.verticalScaleDir k) := by
  by_cases hn : Nonempty n
  · let Tmat : Matrix n n ℝ := C.scaleInfoMatrix
    have hTpos : Tmat.PosDef := scaleInfoMatrix_posDef C
    let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : n ↦ hTpos.1.eigenvalues i)
    have hlam_pos : 0 < lamMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hTpos.eigenvalues_pos i
    refine ⟨2 * lamMin, by positivity, fun β ↦ ?_⟩
    rw [traceMetric_sum_left]
    simp only [traceMetric_sum_right, traceMetric_verticalScaleDir]
    have hspec := hTpos.1.spectral_theorem
    have hdiag : (diagonal (RCLike.ofReal ∘ hTpos.1.eigenvalues) : Matrix n n ℝ) =
        diagonal hTpos.1.eigenvalues := by
      ext i j; simp
    have hU1 : (hTpos.1.eigenvectorUnitary : Matrix n n ℝ) *
        (hTpos.1.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        Unitary.coe_mul_star_self hTpos.1.eigenvectorUnitary
    let U : Matrix n n ℝ := hTpos.1.eigenvectorUnitary
    let γ : n → ℝ := Uᵀ.mulVec β
    have hγ_norm : ∑ i : n, γ i ^ 2 = ∑ k : n, β k ^ 2 := by
      have hdot : dotProduct γ γ = dotProduct β β := by
        calc
          dotProduct γ γ = dotProduct (Uᵀ.mulVec β) (Uᵀ.mulVec β) := rfl
          _ = dotProduct β (U.mulVec (Uᵀ.mulVec β)) := by
                rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
          _ = dotProduct β ((U * Uᵀ).mulVec β) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct β β := by rw [hU1, Matrix.one_mulVec]
      simpa only [dotProduct, sq] using hdot
    have hquad : ∑ k : n, β k * ∑ l : n, β l * (2 * C.scaleInfoMatrix k l) =
        2 * ∑ i : n, hTpos.1.eigenvalues i * γ i ^ 2 := by
      have hT_eq : Tmat = U * diagonal hTpos.1.eigenvalues * Uᵀ := by
        calc
          Tmat = ((Unitary.conjStarAlgAut ℝ (Matrix n n ℝ)) hTpos.1.eigenvectorUnitary)
              (diagonal (RCLike.ofReal ∘ hTpos.1.eigenvalues)) := hspec
          _ = U * diagonal hTpos.1.eigenvalues * Uᵀ := by
              simp only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
                conjTranspose_eq_transpose_of_trivial, hdiag, U]
      have hT_mul : Tmat.mulVec β = (U * diagonal hTpos.1.eigenvalues * Uᵀ).mulVec β :=
        congrArg (·.mulVec β) hT_eq
      have h1 : dotProduct β (Tmat.mulVec β) =
          ∑ i : n, hTpos.1.eigenvalues i * γ i ^ 2 := by
        calc
          dotProduct β (Tmat.mulVec β)
              = dotProduct β ((U * diagonal hTpos.1.eigenvalues * Uᵀ).mulVec β) := by
                  rw [hT_mul]
          _ = dotProduct β ((U * (diagonal hTpos.1.eigenvalues * Uᵀ)).mulVec β) := by
                  rw [Matrix.mul_assoc]
          _ = dotProduct β (U.mulVec ((diagonal hTpos.1.eigenvalues).mulVec γ)) := by
                  simp only [γ, Matrix.mulVec_mulVec]
          _ = dotProduct γ ((diagonal hTpos.1.eigenvalues).mulVec γ) := by
                  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = ∑ i : n, hTpos.1.eigenvalues i * γ i ^ 2 := by
                  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply]
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [Finset.sum_eq_single i]
                  · simp only [↓reduceIte]; ring
                  · intro j _ hji; simp [Ne.symm hji]
                  · intro hi; exact (hi (Finset.mem_univ i)).elim
      calc
        ∑ k : n, β k * ∑ l : n, β l * (2 * C.scaleInfoMatrix k l)
            = 2 * dotProduct β (Tmat.mulVec β) := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Tmat]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
        _ = 2 * ∑ i : n, hTpos.1.eigenvalues i * γ i ^ 2 := by rw [h1]
    rw [hquad, ← hγ_norm, Finset.mul_sum (a := 2), Finset.mul_sum (a := 2 * lamMin)]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : lamMin ≤ hTpos.1.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
    have hmul : lamMin * γ i ^ 2 ≤ hTpos.1.eigenvalues i * γ i ^ 2 :=
      mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmul zero_le_two
  · rw [not_nonempty_iff] at hn
    refine ⟨1, zero_lt_one, fun β ↦ by simp [traceMetric_def]⟩

/-- Entrywise Frobenius bound on the vertical projection coefficients. -/
public lemma scaleInfoInv_mulVec_diagInvMul_le (C : PosDefMatrix n) (Y : Matrix n n ℝ) (k : n) :
    |((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y)) k| ≤
      ((Fintype.card n : ℝ) + 1) * frobNorm (C.scaleInfoMatrix)⁻¹ *
        frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm Y := by
  have hq_bound : ∀ j : n, |C.diagInvMul Y j| ≤
      frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm Y := by
    intro j
    rw [diagInvMul_apply]
    exact (abs_apply_le_frobNorm ((C : Matrix n n ℝ)⁻¹ * Y) j j).trans (frobNorm_mul_le _ _)
  change |∑ j : n, (C.scaleInfoMatrix)⁻¹ k j * C.diagInvMul Y j| ≤ _
  calc
    |∑ j : n, (C.scaleInfoMatrix)⁻¹ k j * C.diagInvMul Y j|
        ≤ ∑ j : n, |(C.scaleInfoMatrix)⁻¹ k j * C.diagInvMul Y j| :=
          Finset.abs_sum_le_sum_abs (f := fun j : n ↦ (C.scaleInfoMatrix)⁻¹ k j *
            C.diagInvMul Y j) Finset.univ
    _ ≤ ∑ _j : n, frobNorm (C.scaleInfoMatrix)⁻¹ *
          (frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm Y) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (abs_apply_le_frobNorm _ k j) (hq_bound j) (abs_nonneg _)
          (frobNorm_nonneg _)
    _ = (Fintype.card n : ℝ) * (frobNorm (C.scaleInfoMatrix)⁻¹ *
          (frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm Y)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((Fintype.card n : ℝ) + 1) * frobNorm (C.scaleInfoMatrix)⁻¹ *
          frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm Y := by
        have hnn : 0 ≤ frobNorm (C.scaleInfoMatrix)⁻¹ *
            frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm Y :=
          mul_nonneg (mul_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) (frobNorm_nonneg _)
        nlinarith only [hnn]

/-- Frobenius norm bound on each vertical log-scale generator. -/
public lemma frobNorm_verticalScaleDir_le (C : PosDefMatrix n) (k : n) :
    frobNorm (C.verticalScaleDir k) ≤ 2 * frobNorm (C : Matrix n n ℝ) + 1 := by
  rw [verticalScaleDir_def]
  have hd1 : frobNorm (Matrix.diagonal (Pi.single k (1 : ℝ))) = 1 := by
    rw [frobNorm_diagonal_eq_sqrt_sum_sq]
    calc
      √(∑ i : n, (Pi.single (M := fun _ : n ↦ ℝ) k 1 i) ^ 2)
          = √1 := by
            congr 1
            rw [Finset.sum_eq_single k]
            · simp
            · intro i _ hik; simp [hik]
            · intro hk; exact (hk (Finset.mem_univ k)).elim
      _ = 1 := Real.sqrt_one
  calc
    frobNorm (Matrix.diagonal (Pi.single k 1) * (C : Matrix n n ℝ) +
        (C : Matrix n n ℝ) * Matrix.diagonal (Pi.single k 1))
        ≤ frobNorm (Matrix.diagonal (Pi.single k 1) * (C : Matrix n n ℝ)) +
            frobNorm ((C : Matrix n n ℝ) * Matrix.diagonal (Pi.single k 1)) :=
          frobNorm_add_le _ _
    _ ≤ frobNorm (Matrix.diagonal (Pi.single k 1)) * frobNorm (C : Matrix n n ℝ) +
          frobNorm (C : Matrix n n ℝ) * frobNorm (Matrix.diagonal (Pi.single k 1)) :=
        add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
    _ ≤ 2 * frobNorm (C : Matrix n n ℝ) + 1 := by
        nlinarith only [hd1, frobNorm_nonneg (C : Matrix n n ℝ)]

/-- Simultaneous Frobenius bounds for horizontal lift, vertical generators, and quotient metric. -/
public lemma exists_horizontal_and_metric_bounds (C : PosDefMatrix n) :
    ∃ cAlpha cE cCinv cH cMetric : ℝ,
      0 ≤ cAlpha ∧ 0 < cE ∧ 0 ≤ cCinv ∧ 0 < cH ∧ 0 ≤ cMetric ∧
      (∀ Y : Matrix n n ℝ, ∀ k : n,
        |((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y)) k| ≤ cAlpha * frobNorm Y) ∧
      (∀ k : n, frobNorm (C.verticalScaleDir k) ≤ cE) ∧
      (∀ U V : Matrix n n ℝ, |traceMetric C U V| ≤ cCinv * frobNorm U * frobNorm V) ∧
      (∀ Y : Matrix n n ℝ, Y.IsSymm → frobNorm (C.horizontalLift Y) ≤ cH * frobNorm Y) ∧
      (∀ Y : Matrix n n ℝ, Y.IsSymm → C.quotientAffineMetric Y Y ≤ cMetric * frobNorm Y ^ 2) := by
  have hp0 : 0 ≤ (Fintype.card n : ℝ) := Nat.cast_nonneg _
  have h10 : (0 : ℝ) < 1 := zero_lt_one
  have hnC : 0 ≤ frobNorm (C : Matrix n n ℝ) := frobNorm_nonneg _
  have hnCinv : 0 ≤ frobNorm (C : Matrix n n ℝ)⁻¹ := frobNorm_nonneg _
  have hnTinv : 0 ≤ frobNorm (C.scaleInfoMatrix)⁻¹ := frobNorm_nonneg _
  refine ⟨((Fintype.card n : ℝ) + 1) * frobNorm (C.scaleInfoMatrix)⁻¹ *
      frobNorm (C : Matrix n n ℝ)⁻¹,
    2 * frobNorm (C : Matrix n n ℝ) + 1,
    frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2,
    1 + (Fintype.card n : ℝ) * (((Fintype.card n : ℝ) + 1) * frobNorm (C.scaleInfoMatrix)⁻¹ *
      frobNorm (C : Matrix n n ℝ)⁻¹) * (2 * frobNorm (C : Matrix n n ℝ) + 1),
    frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2 *
      (1 + (Fintype.card n : ℝ) * (((Fintype.card n : ℝ) + 1) * frobNorm (C.scaleInfoMatrix)⁻¹ *
        frobNorm (C : Matrix n n ℝ)⁻¹) * (2 * frobNorm (C : Matrix n n ℝ) + 1)) ^ 2,
    by positivity, by positivity, by positivity, by positivity, by positivity,
    scaleInfoInv_mulVec_diagInvMul_le C,
    frobNorm_verticalScaleDir_le C,
    abs_traceMetric_le C,
    ?_, ?_⟩
  · intro Y _
    have hnY : 0 ≤ frobNorm Y := frobNorm_nonneg _
    rw [C.horizontalLift_def]
    have hα := scaleInfoInv_mulVec_diagInvMul_le C Y
    generalize (C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y) = α at hα ⊢
    calc
      frobNorm (Y - ∑ k : n, α k • C.verticalScaleDir k)
          ≤ frobNorm Y + frobNorm (∑ k : n, α k • C.verticalScaleDir k) := frobNorm_sub_le _ _
      _ ≤ frobNorm Y + ∑ k : n, frobNorm (α k • C.verticalScaleDir k) :=
            add_le_add_right (frobNorm_sum_le Finset.univ fun k ↦ α k • C.verticalScaleDir k) _
      _ ≤ frobNorm Y + ∑ _k : n, (((Fintype.card n : ℝ) + 1) * frobNorm (C.scaleInfoMatrix)⁻¹ *
            frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm Y) *
            (2 * frobNorm (C : Matrix n n ℝ) + 1) := by
          refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
          rw [frobNorm_smul_eq]
          exact mul_le_mul (hα k) (frobNorm_verticalScaleDir_le C k) (frobNorm_nonneg _)
            (by positivity)
      _ = (1 + (Fintype.card n : ℝ) * (((Fintype.card n : ℝ) + 1) *
            frobNorm (C.scaleInfoMatrix)⁻¹ * frobNorm (C : Matrix n n ℝ)⁻¹) *
            (2 * frobNorm (C : Matrix n n ℝ) + 1)) * frobNorm Y := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro Y hY
    have hnY : 0 ≤ frobNorm Y := frobNorm_nonneg _
    rw [C.quotientAffineMetric_eq_traceMetric_horizontalLift hY hY]
    have hH : frobNorm (C.horizontalLift Y) ≤
        (1 + (Fintype.card n : ℝ) * (((Fintype.card n : ℝ) + 1) * frobNorm (C.scaleInfoMatrix)⁻¹ *
          frobNorm (C : Matrix n n ℝ)⁻¹) * (2 * frobNorm (C : Matrix n n ℝ) + 1)) *
          frobNorm Y := by
      rw [C.horizontalLift_def]
      have hα := scaleInfoInv_mulVec_diagInvMul_le C Y
      generalize (C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y) = α at hα ⊢
      calc
        frobNorm (Y - ∑ k : n, α k • C.verticalScaleDir k)
            ≤ frobNorm Y + frobNorm (∑ k : n, α k • C.verticalScaleDir k) := frobNorm_sub_le _ _
        _ ≤ frobNorm Y + ∑ k : n, frobNorm (α k • C.verticalScaleDir k) :=
              add_le_add_right (frobNorm_sum_le Finset.univ fun k ↦ α k • C.verticalScaleDir k) _
        _ ≤ frobNorm Y + ∑ _k : n, (((Fintype.card n : ℝ) + 1) * frobNorm (C.scaleInfoMatrix)⁻¹ *
              frobNorm (C : Matrix n n ℝ)⁻¹ * frobNorm Y) *
              (2 * frobNorm (C : Matrix n n ℝ) + 1) := by
            refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
            rw [frobNorm_smul_eq]
            exact mul_le_mul (hα k) (frobNorm_verticalScaleDir_le C k) (frobNorm_nonneg _)
              (by positivity)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    calc
      traceMetric C (C.horizontalLift Y) (C.horizontalLift Y)
          ≤ |traceMetric C (C.horizontalLift Y) (C.horizontalLift Y)| := le_abs_self _
      _ ≤ frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2 * frobNorm (C.horizontalLift Y) *
            frobNorm (C.horizontalLift Y) := abs_traceMetric_le C _ _
      _ ≤ frobNorm (C : Matrix n n ℝ)⁻¹ ^ 2 *
            ((1 + (Fintype.card n : ℝ) * (((Fintype.card n : ℝ) + 1) *
              frobNorm (C.scaleInfoMatrix)⁻¹ * frobNorm (C : Matrix n n ℝ)⁻¹) *
              (2 * frobNorm (C : Matrix n n ℝ) + 1)) * frobNorm Y) *
            ((1 + (Fintype.card n : ℝ) * (((Fintype.card n : ℝ) + 1) *
              frobNorm (C.scaleInfoMatrix)⁻¹ * frobNorm (C : Matrix n n ℝ)⁻¹) *
              (2 * frobNorm (C : Matrix n n ℝ) + 1)) * frobNorm Y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hH (sq_nonneg _)) hH
            (frobNorm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Local diagonal congruence approximation achieving the horizontal lift up to second order. -/
private lemma exists_horizontal_lift_approx (C : PosDefMatrix n) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ δ_up : ℝ, 0 < δ_up ∧ δ_up ≤ δ₁ ∧ ∃ cBopt cRopt : ℝ, 0 ≤ cBopt ∧ 0 ≤ cRopt ∧
      ∀ C₁ C₂ : PosDefMatrix n,
        frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_up →
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_up →
        ∃ (d_opt : n → ℝ) (hd_opt : ∀ k, 0 < d_opt k),
          let B_opt := diagPosCongr hd_opt C₂
          let Y : Matrix n n ℝ := (C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)
          frobNorm ((B_opt : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ ∧
          frobNorm ((B_opt : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) ≤ cBopt * frobNorm Y ∧
          frobNorm (((B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) + C.horizontalLift Y) ≤
            cRopt * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
              frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
  obtain ⟨cAlpha, cE, _, _, _, hcAlpha, hcE, _, _, _,
    hα_bound, hEk_bound, _, _, _⟩ := exists_horizontal_and_metric_bounds C
  let p : ℝ := (Fintype.card n : ℝ)
  have hp : 0 ≤ p := Nat.cast_nonneg _
  let cC : ℝ := frobNorm (C : Matrix n n ℝ) + 1
  have hcC : 0 < cC := by dsimp [cC]; linarith only [frobNorm_nonneg (C : Matrix n n ℝ)]
  let cOpt : ℝ := 2 * cAlpha ^ 2 + cAlpha + 1
  have hcOpt : 0 < cOpt := by positivity
  let cBopt : ℝ := 3 * cC * p * cOpt
  have hcBopt : 0 ≤ cBopt := by positivity
  let cRopt : ℝ := 4 * p * cE * cAlpha ^ 2 + 6 * p * cOpt + 2 * cC * (p * cOpt) ^ 2
  have hcRopt : 0 ≤ cRopt := by dsimp [cRopt]; positivity
  let δ_up : ℝ := min (δ₁ / (4 * cBopt + 4 * p * cOpt + 4))
    (min (1 / (4 * (cAlpha + 1))) (1 / (4 * p * cOpt + 4)))
  have hδ_up : 0 < δ_up := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ_δ₁ : δ_up * (4 * cBopt + 4 * p * cOpt + 4) ≤ δ₁ :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hδ_le_δ₁ : δ_up ≤ δ₁ := by
    have hnn : 0 ≤ δ_up * (4 * cBopt + 4 * p * cOpt + 3) := by positivity
    linarith only [hδ_δ₁, hnn]
  refine ⟨δ_up, hδ_up, hδ_le_δ₁, cBopt, cRopt, hcBopt, hcRopt, fun C₁ C₂ hC₁ hC₂ ↦ ?_⟩
  let Y : Matrix n n ℝ := (C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)
  have hY_nonneg : 0 ≤ frobNorm Y := frobNorm_nonneg _
  have hY_le : frobNorm Y ≤
      frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
    have h1 : Y = ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) -
        ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by ext i j; simp [Y]
    rw [h1]
    exact frobNorm_sub_le _ _
  have hY_2δ : frobNorm Y ≤ 2 * δ_up := by linarith only [hY_le, hC₁, hC₂]
  have hp_cOpt_nn : 0 ≤ p * cOpt := mul_nonneg hp hcOpt.le
  have hδ_1 : δ_up ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      (div_le_self zero_le_one (by linarith only [hp_cOpt_nn])))
  have hC₂_norm : frobNorm (C₂ : Matrix n n ℝ) ≤ cC := by
    have htri := frobNorm_add_le
      ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) (C : Matrix n n ℝ)
    rw [sub_add_cancel] at htri
    dsimp [cC]; linarith only [htri, hC₂, hδ_1]
  let α : n → ℝ := (C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y)
  let d_opt : n → ℝ := fun k ↦ Real.exp (α k)
  have hd_opt : ∀ k, 0 < d_opt k := fun k ↦ Real.exp_pos (α k)
  let B_opt : PosDefMatrix n := diagPosCongr hd_opt C₂
  have hα_small : ∀ k, |α k| ≤ 1 / 2 := by
    intro k
    have h2 : δ_up ≤ 1 / (4 * (cAlpha + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc
      |α k| ≤ cAlpha * frobNorm Y := hα_bound Y k
      _ ≤ cAlpha * (2 * (1 / (4 * (cAlpha + 1)))) := by
          gcongr; linarith only [hY_2δ, h2]
      _ ≤ 1 / 2 := by
        have hrew : cAlpha * (2 * (1 / (4 * (cAlpha + 1)))) =
            (2 * cAlpha) / (4 * (cAlpha + 1)) := by ring
        rw [hrew, div_le_div_iff₀ (by positivity) zero_lt_two]
        nlinarith only [hcAlpha]
  have hexp_sub : ∀ k, |d_opt k - 1 - α k| ≤ 2 * (cAlpha * frobNorm Y) ^ 2 := by
    intro k
    have hx : |α k| ≤ 1 / 2 := hα_small k
    rw [abs_le] at hx
    have h1 : Real.exp (α k) - 1 - α k ≤ 2 * α k ^ 2 := by
      have hexp_pos : 0 < Real.exp (α k) := Real.exp_pos _
      have hpos : 0 < 1 - α k := by linarith only [hx.2]
      have hle1 : Real.exp (α k) ≤ (1 - α k)⁻¹ := by
        rw [le_inv_comm₀ hexp_pos hpos]
        linarith only [Real.add_one_le_exp (-α k), Real.exp_neg (α k)]
      have hle2 : (1 - α k)⁻¹ ≤ 1 + α k + 2 * α k ^ 2 := by
        have hpos2 : 0 < 1 + α k + 2 * α k ^ 2 := by nlinarith only [sq_nonneg (α k + 1 / 4)]
        rw [inv_le_comm₀ hpos hpos2, inv_le_iff_one_le_mul₀ hpos2]
        nlinarith only [hx.1, hx.2, sq_nonneg (α k)]
      linarith only [hle1, hle2]
    have h2 : -(2 * α k ^ 2) ≤ Real.exp (α k) - 1 - α k := by
      linarith only [Real.add_one_le_exp (α k), sq_nonneg (α k)]
    calc
      |d_opt k - 1 - α k| ≤ 2 * α k ^ 2 := abs_le.mpr ⟨h2, h1⟩
      _ ≤ 2 * (cAlpha * frobNorm Y) ^ 2 := by
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (hα_bound Y k) 2
          rw [sq_abs] at hsq
          linarith only [hsq]
  let Δ_opt : n → ℝ := fun k ↦ d_opt k - 1
  have hδ_opt_prod : δ_up * (4 * p * cOpt + 4) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hexp_lin : ∀ k, |Δ_opt k| ≤ cOpt * frobNorm Y := by
    intro k
    have h1 : Δ_opt k = (d_opt k - 1 - α k) + α k := by dsimp [Δ_opt]; ring
    rw [h1]
    have hY_1 : frobNorm Y ≤ 1 := by
      have hnn : 0 ≤ δ_up * (4 * p * cOpt + 2) := by positivity
      linarith only [hY_2δ, hδ_opt_prod, hnn]
    have hY_sq : frobNorm Y ^ 2 ≤ frobNorm Y := by
      nlinarith only [hY_nonneg, hY_1]
    have hrew : 2 * (cAlpha * frobNorm Y) ^ 2 = 2 * cAlpha ^ 2 * frobNorm Y ^ 2 := by ring
    have hsq_cAlpha : 2 * cAlpha ^ 2 * frobNorm Y ^ 2 ≤ 2 * cAlpha ^ 2 * frobNorm Y :=
      mul_le_mul_of_nonneg_left hY_sq (by positivity)
    have hsum_lin : 2 * (cAlpha * frobNorm Y) ^ 2 + cAlpha * frobNorm Y ≤ cOpt * frobNorm Y := by
      have hrew2 : cOpt * frobNorm Y =
          2 * cAlpha ^ 2 * frobNorm Y + cAlpha * frobNorm Y + frobNorm Y := by
        dsimp [cOpt]; ring
      linarith only [hY_nonneg, hrew, hsq_cAlpha, hrew2]
    exact (abs_add_le _ _).trans ((add_le_add (hexp_sub k) (hα_bound Y k)).trans hsum_lin)
  have hdiag_opt : frobNorm (Matrix.diagonal Δ_opt) ≤ p * cOpt * frobNorm Y := by
    refine (frobNorm_diagonal_le_sum Δ_opt).trans ?_
    calc
      ∑ i : n, |Δ_opt i| ≤ ∑ _i : n, cOpt * frobNorm Y :=
        Finset.sum_le_sum fun i _ ↦ hexp_lin i
      _ = p * cOpt * frobNorm Y := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, p]; ring
  have hdiag_opt_1 : p * cOpt * frobNorm Y ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hY_2δ (mul_nonneg hp hcOpt.le)
    have hnn : 0 ≤ (2 * p * cOpt + 4) * δ_up := by positivity
    linarith only [hmul, hδ_opt_prod, hnn]
  have hBopt_C₂ : frobNorm ((B_opt : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) ≤
      cBopt * frobNorm Y := by
    have hsub : (B_opt : Matrix n n ℝ) - (C₂ : Matrix n n ℝ) =
        Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) +
          (C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt +
          Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt := by
      ext i j
      simp only [B_opt, coe_diagPosCongr, Matrix.sub_apply, Matrix.add_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Δ_opt, mul_ite, ite_mul, mul_zero, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hsub]
    have hsq : (p * cOpt * frobNorm Y) ^ 2 ≤ p * cOpt * frobNorm Y := by
      have hnn : 0 ≤ p * cOpt * frobNorm Y := by positivity
      nlinarith only [hnn, hdiag_opt_1]
    have hrew : ((p * cOpt * frobNorm Y) * cC) * (p * cOpt * frobNorm Y) =
        cC * (p * cOpt * frobNorm Y) ^ 2 := by ring
    calc
      frobNorm (Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) +
          (C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt +
          Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt)
          ≤ frobNorm (Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) +
              (C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt) +
            frobNorm (Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) *
              Matrix.diagonal Δ_opt) := frobNorm_add_le _ _
      _ ≤ (frobNorm (Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ)) +
            frobNorm ((C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt)) +
          frobNorm (Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ)) *
            frobNorm (Matrix.diagonal Δ_opt) :=
          add_le_add (frobNorm_add_le _ _) (frobNorm_mul_le _ _)
      _ ≤ ((p * cOpt * frobNorm Y) * cC + cC * (p * cOpt * frobNorm Y)) +
            ((p * cOpt * frobNorm Y) * cC) * (p * cOpt * frobNorm Y) := by
          have h1 := (frobNorm_mul_le (Matrix.diagonal Δ_opt) (C₂ : Matrix n n ℝ)).trans
            (mul_le_mul hdiag_opt hC₂_norm (frobNorm_nonneg _) (by positivity))
          have h2 := (frobNorm_mul_le (C₂ : Matrix n n ℝ) (Matrix.diagonal Δ_opt)).trans
            (mul_le_mul hC₂_norm hdiag_opt (frobNorm_nonneg _) (by positivity))
          have h3 := mul_le_mul h1 hdiag_opt (frobNorm_nonneg _) (by positivity)
          linarith only [h1, h2, h3]
      _ ≤ cBopt * frobNorm Y := by
          dsimp [cBopt]
          nlinarith only [hcC, hsq, hrew]
  have hBopt_C : frobNorm ((B_opt : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ := by
    have htri := frobNorm_add_le
      ((B_opt : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))
      ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    rw [sub_add_sub_cancel] at htri
    have hnn : 0 ≤ δ_up * (2 * cBopt + 4 * p * cOpt + 3) := by positivity
    nlinarith only [htri, hBopt_C₂, hC₂, hY_2δ, hδ_δ₁, hcBopt, hnn]
  let R_opt : Matrix n n ℝ :=
    (∑ k : n, (Δ_opt k - α k) • C.verticalScaleDir k) +
      (Matrix.diagonal Δ_opt * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal Δ_opt +
        Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt)
  have hRopt_norm : frobNorm R_opt ≤
      cRopt * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
    have h1 : frobNorm (∑ k : n, (Δ_opt k - α k) • C.verticalScaleDir k) ≤
        2 * p * cE * cAlpha ^ 2 * frobNorm Y ^ 2 := by
      calc
        frobNorm (∑ k : n, (Δ_opt k - α k) • C.verticalScaleDir k)
            ≤ ∑ k : n, frobNorm ((Δ_opt k - α k) • C.verticalScaleDir k) :=
              frobNorm_sum_le Finset.univ fun k ↦ (Δ_opt k - α k) • C.verticalScaleDir k
        _ ≤ ∑ _k : n, 2 * (cAlpha * frobNorm Y) ^ 2 * cE := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [frobNorm_smul_eq]
              exact mul_le_mul (hexp_sub k) (hEk_bound k) (frobNorm_nonneg _) (by positivity)
        _ = 2 * p * cE * cAlpha ^ 2 * frobNorm Y ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, p]; ring
    have h2 : frobNorm (Matrix.diagonal Δ_opt * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ≤
        p * cOpt * (frobNorm Y ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
      have hmul : frobNorm (Matrix.diagonal Δ_opt * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ≤
          (p * cOpt) * (frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) := by
        refine (frobNorm_mul_le _ _).trans ?_
        calc
          frobNorm (Matrix.diagonal Δ_opt) * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
              ≤ (p * cOpt * frobNorm Y) * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) :=
                mul_le_mul_of_nonneg_right hdiag_opt (frobNorm_nonneg _)
          _ = (p * cOpt) * (frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) := by
                ring
      have hamgm : 2 * (frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ≤
          frobNorm Y ^ 2 + frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 := by
        rw [← mul_assoc]
        exact two_mul_le_add_sq (frobNorm Y)
          (frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))
      have hprod_le : frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤
          frobNorm Y ^ 2 + frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 := by
        have hnn : 0 ≤ frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) :=
          mul_nonneg hY_nonneg (frobNorm_nonneg _)
        linarith only [hamgm, hnn]
      calc
        frobNorm (Matrix.diagonal Δ_opt * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))
            ≤ (p * cOpt) *
                (frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) := hmul
        _ ≤ (p * cOpt) * (frobNorm Y ^ 2 +
              frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_le hp_cOpt_nn
    have h3 : frobNorm (((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal Δ_opt) ≤
        p * cOpt * (frobNorm Y ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) := by
      have hmul : frobNorm (((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal Δ_opt) ≤
          (p * cOpt) * (frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) := by
        refine (frobNorm_mul_le _ _).trans ?_
        calc
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * frobNorm (Matrix.diagonal Δ_opt)
              ≤ frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * (p * cOpt * frobNorm Y) :=
                mul_le_mul_of_nonneg_left hdiag_opt (frobNorm_nonneg _)
          _ = (p * cOpt) * (frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) := by
                ring
      have hamgm : 2 * (frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ≤
          frobNorm Y ^ 2 + frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 := by
        rw [← mul_assoc]
        exact two_mul_le_add_sq (frobNorm Y)
          (frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))
      have hprod_le : frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤
          frobNorm Y ^ 2 + frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 := by
        have hnn : 0 ≤ frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) :=
          mul_nonneg hY_nonneg (frobNorm_nonneg _)
        linarith only [hamgm, hnn]
      calc
        frobNorm (((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal Δ_opt)
            ≤ (p * cOpt) *
                (frobNorm Y * frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) := hmul
        _ ≤ (p * cOpt) * (frobNorm Y ^ 2 +
              frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_le hp_cOpt_nn
    have h4 : frobNorm (Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt) ≤
        cC * (p * cOpt) ^ 2 * frobNorm Y ^ 2 := by
      have hmul1 : frobNorm (Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ)) ≤
          (p * cOpt * frobNorm Y) * cC :=
        (frobNorm_mul_le _ _).trans
          (mul_le_mul hdiag_opt hC₂_norm (frobNorm_nonneg _) (by positivity))
      have hmul2 : frobNorm (Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt) ≤
          ((p * cOpt * frobNorm Y) * cC) * (p * cOpt * frobNorm Y) :=
        (frobNorm_mul_le _ _).trans
          (mul_le_mul hmul1 hdiag_opt (frobNorm_nonneg _) (by positivity))
      have hrew : ((p * cOpt * frobNorm Y) * cC) * (p * cOpt * frobNorm Y) =
          cC * (p * cOpt) ^ 2 * frobNorm Y ^ 2 := by ring
      linarith only [hmul2, hrew]
    let M1 : Matrix n n ℝ := ∑ k : n, (Δ_opt k - α k) • C.verticalScaleDir k
    let M2 : Matrix n n ℝ := Matrix.diagonal Δ_opt * ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    let M3 : Matrix n n ℝ := ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) * Matrix.diagonal Δ_opt
    let M4 : Matrix n n ℝ := Matrix.diagonal Δ_opt * (C₂ : Matrix n n ℝ) * Matrix.diagonal Δ_opt
    have hR_tri : frobNorm R_opt ≤
        frobNorm M1 + (frobNorm M2 + frobNorm M3 + frobNorm M4) := by
      have hR_def : R_opt = M1 + (M2 + M3 + M4) := rfl
      rw [hR_def]
      calc
        frobNorm (M1 + (M2 + M3 + M4))
            ≤ frobNorm M1 + frobNorm (M2 + M3 + M4) := frobNorm_add_le _ _
        _ ≤ frobNorm M1 + (frobNorm (M2 + M3) + frobNorm M4) := by
              gcongr; exact frobNorm_add_le _ _
        _ ≤ frobNorm M1 + (frobNorm M2 + frobNorm M3 + frobNorm M4) := by
              gcongr; exact frobNorm_add_le _ _
    let a : ℝ := frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    let b : ℝ := frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    have ha : 0 ≤ a := frobNorm_nonneg _
    have hb : 0 ≤ b := frobNorm_nonneg _
    have hY_sq : frobNorm Y ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      have hY_ab : frobNorm Y ≤ a + b := hY_le
      nlinarith only [hY_nonneg, hY_ab, sq_nonneg (a - b)]
    have h1' : frobNorm M1 ≤ 2 * p * cE * cAlpha ^ 2 * frobNorm Y ^ 2 := h1
    have h2' : frobNorm M2 ≤ p * cOpt * (frobNorm Y ^ 2 + b ^ 2) := h2
    have h3' : frobNorm M3 ≤ p * cOpt * (frobNorm Y ^ 2 + b ^ 2) := h3
    have h4' : frobNorm M4 ≤ cC * (p * cOpt) ^ 2 * frobNorm Y ^ 2 := h4
    change frobNorm R_opt ≤ cRopt * (a ^ 2 + b ^ 2)
    dsimp [cRopt]
    refine hR_tri.trans ?_
    have hcoeff : 0 ≤ 2 * p * cE * cAlpha ^ 2 + 2 * p * cOpt + cC * (p * cOpt) ^ 2 := by positivity
    have hY_mul := mul_le_mul_of_nonneg_left hY_sq hcoeff
    have ha2 : 0 ≤ 2 * p * cOpt * a ^ 2 := by positivity
    linarith only [h1', h2', h3', h4', hY_mul, ha2]
  have hBopt_C₁_split : ((B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) + C.horizontalLift Y =
      R_opt := by
    have hsub := diagPosCongr_sub_eq hd_opt C C₂
    rw [C.horizontalLift_def]
    dsimp [B_opt, R_opt, Y, Δ_opt] at hsub ⊢
    simp only [sub_smul, Finset.sum_sub_distrib] at hsub ⊢
    calc
      ((diagPosCongr hd_opt C₂ : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) +
          (((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) -
            ∑ x : n, ((C.scaleInfoMatrix)⁻¹.mulVec
              (C.diagInvMul ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)))) x •
                C.verticalScaleDir x)
          = ((diagPosCongr hd_opt C₂ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) -
              ∑ x : n, ((C.scaleInfoMatrix)⁻¹.mulVec
                (C.diagInvMul ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)))) x •
                  C.verticalScaleDir x := by abel
      _ = _ := by rw [hsub]; abel
  refine ⟨d_opt, hd_opt, hBopt_C, hBopt_C₂, ?_⟩
  rw [hBopt_C₁_split]
  exact hRopt_norm

/-- Local upper third-order Taylor bound for `quotientAffineDist C₁ C₂ ^ 2` around `(C, C)`. -/
public theorem exists_quotientAffineDist_sq_sub_quotientAffineMetric_upper (C : PosDefMatrix n) :
    ∃ δ_up : ℝ, 0 < δ_up ∧ ∃ K_up : ℝ, 0 ≤ K_up ∧
      ∀ C₁ C₂ : PosDefMatrix n,
        frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_up →
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_up →
        quotientAffineDist C₁ C₂ ^ 2 -
            C.quotientAffineMetric ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))
              ((C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) ≤
          K_up * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3) := by
  obtain ⟨δ₁, hδ₁, K₁, hK₁, hdist_taylor⟩ := dist_sq_sub_traceMetric_le C
  obtain ⟨_, _, cCinv, cH, _, _, _, hcCinv, hcH, _,
    _, _, hTM_bound, hH_bound, _⟩ := exists_horizontal_and_metric_bounds C
  obtain ⟨δ_raw, hδ_raw, hδ_le_δ₁, cBopt, cRopt, hcBopt, hcRopt, happrox⟩ :=
    exists_horizontal_lift_approx C hδ₁
  let δ_up : ℝ := min δ_raw 1
  have hδ_up : 0 < δ_up := lt_min hδ_raw zero_lt_one
  let K_up : ℝ := 4 * K₁ * (1 + 2 * cBopt) ^ 3 + 4 * cCinv * cRopt * (2 * cH + cRopt)
  refine ⟨δ_up, hδ_up, K_up, by positivity, fun C₁ C₂ hC₁ hC₂ ↦ ?_⟩
  have hC₁_raw : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_raw :=
    hC₁.trans (min_le_left _ _)
  have hC₂_raw : frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ_raw :=
    hC₂.trans (min_le_left _ _)
  have hδ_1 : δ_up ≤ 1 := min_le_right _ _
  have hC₁_δ₁ : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤ δ₁ :=
    hC₁_raw.trans hδ_le_δ₁
  obtain ⟨d_opt, hd_opt, hBopt_C, hBopt_C₂, hRopt_norm⟩ := happrox C₁ C₂ hC₁_raw hC₂_raw
  let B_opt : PosDefMatrix n := diagPosCongr hd_opt C₂
  let Y : Matrix n n ℝ := (C₁ : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)
  let R_opt : Matrix n n ℝ := ((B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) + C.horizontalLift Y
  have hY_symm : Y.IsSymm := by
    have h1 : ((C₁ : Matrix n n ℝ))ᵀ = (C₁ : Matrix n n ℝ) := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact C₁.prop.1.eq
    have h2 : ((C₂ : Matrix n n ℝ))ᵀ = (C₂ : Matrix n n ℝ) := by
      rw [← conjTranspose_eq_transpose_of_trivial]; exact C₂.prop.1.eq
    dsimp only [Y, Matrix.IsSymm]; rw [Matrix.transpose_sub, h1, h2]
  have hY_nonneg : 0 ≤ frobNorm Y := frobNorm_nonneg _
  have hY_le : frobNorm Y ≤
      frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
    have h1 : Y = ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) -
        ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by ext i j; simp [Y]
    rw [h1]
    exact frobNorm_sub_le _ _
  have hBopt_C₁_split : (B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ) =
      -C.horizontalLift Y + R_opt := by
    dsimp [R_opt]; abel
  have htr_opt : traceMetric C ((B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ))
      ((B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) - C.quotientAffineMetric Y Y ≤
      4 * cCinv * cRopt * (2 * cH + cRopt) *
        (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3) := by
    rw [hBopt_C₁_split, C.quotientAffineMetric_eq_traceMetric_horizontalLift hY_symm hY_symm]
    have hexp : traceMetric C (-C.horizontalLift Y + R_opt) (-C.horizontalLift Y + R_opt) -
        traceMetric C (C.horizontalLift Y) (C.horizontalLift Y) =
        -2 * traceMetric C (C.horizontalLift Y) R_opt + traceMetric C R_opt R_opt := by
      have hsym : ((C : Matrix n n ℝ)⁻¹ * R_opt * (C : Matrix n n ℝ)⁻¹ * C.horizontalLift Y).trace =
          ((C : Matrix n n ℝ)⁻¹ * C.horizontalLift Y * (C : Matrix n n ℝ)⁻¹ * R_opt).trace := by
        calc
          ((C : Matrix n n ℝ)⁻¹ * R_opt * (C : Matrix n n ℝ)⁻¹ * C.horizontalLift Y).trace
              = (((C : Matrix n n ℝ)⁻¹ * R_opt) *
                  ((C : Matrix n n ℝ)⁻¹ * C.horizontalLift Y)).trace := by
                simp only [Matrix.mul_assoc]
          _ = (((C : Matrix n n ℝ)⁻¹ * C.horizontalLift Y) *
                ((C : Matrix n n ℝ)⁻¹ * R_opt)).trace := Matrix.trace_mul_comm _ _
          _ = ((C : Matrix n n ℝ)⁻¹ * C.horizontalLift Y *
                (C : Matrix n n ℝ)⁻¹ * R_opt).trace := by
                simp only [Matrix.mul_assoc]
      simp only [traceMetric_def, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
        Matrix.trace_add, Matrix.trace_neg, hsym]
      ring
    rw [hexp]
    have h1 : |-2 * traceMetric C (C.horizontalLift Y) R_opt + traceMetric C R_opt R_opt| ≤
        cCinv * (2 * frobNorm (C.horizontalLift Y) + frobNorm R_opt) * frobNorm R_opt := by
      calc
        |-2 * traceMetric C (C.horizontalLift Y) R_opt + traceMetric C R_opt R_opt|
            ≤ |-2 * traceMetric C (C.horizontalLift Y) R_opt| +
                |traceMetric C R_opt R_opt| := abs_add_le _ _
        _ ≤ 2 * (cCinv * frobNorm (C.horizontalLift Y) * frobNorm R_opt) +
              cCinv * frobNorm R_opt * frobNorm R_opt := by
              rw [abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
              exact add_le_add (mul_le_mul_of_nonneg_left (hTM_bound _ _) zero_le_two)
                (hTM_bound _ _)
        _ = cCinv * (2 * frobNorm (C.horizontalLift Y) + frobNorm R_opt) * frobNorm R_opt := by
              ring
    have ha := frobNorm_nonneg ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    have hb := frobNorm_nonneg ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    have hH_Y := hH_bound Y hY_symm
    have h2 : 2 * frobNorm (C.horizontalLift Y) + frobNorm R_opt ≤
        (2 * cH + cRopt) * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) := by
      have hsq_lin : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 ≤
          frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) := by
        nlinarith only [ha, hb, hC₁, hC₂, hδ_1]
      nlinarith only [hH_Y, hY_le, hRopt_norm, hsq_lin, hcH, hcRopt, ha, hb]
    have h3 : (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) *
        (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2) ≤
        2 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3) := by
      nlinarith only [ha, hb, sq_nonneg (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) -
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))]
    have hmul : cCinv * (2 * frobNorm (C.horizontalLift Y) + frobNorm R_opt) * frobNorm R_opt ≤
        (cCinv * (2 * cH + cRopt) * cRopt) *
          ((frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) *
            (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
              frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2)) := by
      have h0 := mul_le_mul (mul_le_mul_of_nonneg_left h2 hcCinv) hRopt_norm
        (frobNorm_nonneg _) (by positivity)
      calc
        cCinv * (2 * frobNorm (C.horizontalLift Y) + frobNorm R_opt) * frobNorm R_opt
            ≤ cCinv * ((2 * cH + cRopt) *
                (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
                  frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))) *
                (cRopt * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2 +
                  frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 2)) := h0
        _ = _ := by ring
    have h4 : 0 ≤ cCinv * (2 * cH + cRopt) * cRopt := by positivity
    have h3_mul := mul_le_mul_of_nonneg_left h3 h4
    have h5 :=
      le_abs_self (-2 * traceMetric C (C.horizontalLift Y) R_opt + traceMetric C R_opt R_opt)
    have h6 : 0 ≤ 2 * cCinv * cRopt * (2 * cH + cRopt) *
        (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3) := by positivity
    linarith only [h5, h1, hmul, h3_mul, h6]
  have hdist_up : quotientAffineDist C₁ C₂ ^ 2 ≤ dist C₁ B_opt ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (quotientAffineDist_nonneg _ _), abs_of_nonneg dist_nonneg]
      exact quotientAffineDist_le_dist_diagPosCongr C₁ C₂ hd_opt)
  have htay_opt := hdist_taylor C₁ B_opt hC₁_δ₁ hBopt_C
  have ha := frobNorm_nonneg ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ))
  have hb := frobNorm_nonneg ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
  have hBopt_C₁_norm : frobNorm ((B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) ≤
      (1 + 2 * cBopt) * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) := by
    have h1 : (B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ) =
        ((B_opt : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) - Y := by ext i j; simp [Y]
    rw [h1]
    have htri := frobNorm_sub_le ((B_opt : Matrix n n ℝ) - (C₂ : Matrix n n ℝ)) Y
    nlinarith only [htri, hBopt_C₂, hY_le, hY_nonneg, hcBopt]
  have hBopt_C_sum : frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
      frobNorm ((B_opt : Matrix n n ℝ) - (C : Matrix n n ℝ)) ≤
      (1 + 2 * cBopt) * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) := by
    have htri := frobNorm_add_le
      ((B_opt : Matrix n n ℝ) - (C₂ : Matrix n n ℝ))
      ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))
    rw [sub_add_sub_cancel] at htri
    nlinarith only [htri, hBopt_C₂, hY_le, hcBopt, ha, hb]
  have hcub_sum : (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
      frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ^ 3 ≤
      4 * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
        frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3) := by
    nlinarith only [ha, hb, sq_nonneg (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) -
      frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))]
  have htay_bound : K₁ * (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
      frobNorm ((B_opt : Matrix n n ℝ) - (C : Matrix n n ℝ))) *
      frobNorm ((B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) ^ 2 ≤
      4 * K₁ * (1 + 2 * cBopt) ^ 3 *
        (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3 +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)) ^ 3) := by
    have hsq : frobNorm ((B_opt : Matrix n n ℝ) - (C₁ : Matrix n n ℝ)) ^ 2 ≤
        ((1 + 2 * cBopt) *
          (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg (frobNorm_nonneg _), abs_of_nonneg (by positivity)]
        exact hBopt_C₁_norm)
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hBopt_C_sum hK₁) hsq
      (sq_nonneg _) (by positivity)
    have hrew : K₁ * ((1 + 2 * cBopt) *
        (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
          frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))) *
        ((1 + 2 * cBopt) *
          (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ)))) ^ 2 =
        K₁ * (1 + 2 * cBopt) ^ 3 *
          (frobNorm ((C₁ : Matrix n n ℝ) - (C : Matrix n n ℝ)) +
            frobNorm ((C₂ : Matrix n n ℝ) - (C : Matrix n n ℝ))) ^ 3 := by ring
    have h1 : 0 ≤ K₁ * (1 + 2 * cBopt) ^ 3 := by positivity
    nlinarith only [hmul, hrew, hcub_sum, h1]
  dsimp [K_up]
  linarith only [hdist_up, (abs_le.mp htay_opt).2, htay_bound, htr_opt]


end QuotientTaylorUpper

end PosDefMatrix

end Matrix
