/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Planar Lagrangian Flow Perturbation, 2D Adjugate Algebra, and Pullback Strain Operators

Matrix perturbation algebra, pullback differential operator bounds, characteristic separation, and
Bochner–Minkowski $L^p(\mathbb{R}^2)$ ($1 \le p \le \infty$) Jacobian stability on
`EuclideanSpace ℝ (Fin 2)` and `Matrix (Fin 2) (Fin 2) ℝ`.

## Main declarations

* `frobeniusNorm`, `adjugate2`, `adjugate2LinearIsometryEquiv`,
  `lipschitz_det_inv_of_frobeniusNorm_sub_one_le`, `pullbackSymmStrain`, `pullbackDiv`.
* `norm_sub_trajectory_bounds_of_eq_add_intervalIntegral`, `eLpNorm_integral_prod_left_le`,
  `lagrangianDeformationGrad`, `eLpNorm_lagrangianFlow_pullback_sub_le`,
  `eLpNorm_lagrangianFlow_diff_le`, `planarShearMatrix`, `planarRotationMatrix`,
  `rankLossProjection2`.

## References

* Sagbo Marcel Zodji, *Discontinuous solutions for the Navier-Stokes equations with
  density-dependent viscosity*, arXiv:2312.07578 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace TauCeti.PDE
open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Matrix Matrix.Norms.Frobenius NNReal Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℝ

/-! ### Section 1: 2D Adjugate, Inverse, and Determinant Perturbation Algebra -/
section MatrixPerturbation
/-- Frobenius norm $\sqrt{\sum_{i,j} (M_{ij})^2}$ on finite real matrices. -/
@[expose] def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ := ‖M‖

lemma frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M = ‖M‖ := rfl

/-- `frobeniusNorm M` equals $\sqrt{\sum_{i,j} (M_{ij})^2}$. -/
theorem frobeniusNorm_eq_sqrt_sum {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm M = Real.sqrt (∑ i, ∑ j, (M i j) ^ 2) := by
  rw [frobeniusNorm_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Squared Frobenius norm identity `(frobeniusNorm M)^2 = ∑ i, ∑ j, (M i j)^2`. -/
theorem frobeniusNorm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    (frobeniusNorm M) ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 :=
  (congrArg (· ^ 2) (frobeniusNorm_eq_sqrt_sum M)).trans <|
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma frobeniusNorm_sq_fin_two (M : Mat₂) :
    (frobeniusNorm M) ^ 2 = (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2 := by
  rw [frobeniusNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; ring

lemma frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobeniusNorm M := norm_nonneg M

@[simp] lemma frobeniusNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (M : Matrix m n ℝ) :
    frobeniusNorm (c • M) = |c| * frobeniusNorm M := by
  rw [frobeniusNorm_def, frobeniusNorm_def, norm_smul, Real.norm_eq_abs]

@[simp] lemma frobeniusNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNorm Mᵀ = frobeniusNorm M := Matrix.frobenius_norm_transpose M

lemma frobeniusNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := Matrix.frobenius_norm_mul A B

@[simp] lemma frobeniusNorm_one_fin_two : frobeniusNorm (1 : Mat₂) = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq_fin_two]; norm_num

/-- Planar $2 \times 2$ adjugate matrix `Matrix.adjugate M`, coinciding entrywise with
`![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]]`. -/
@[expose] def adjugate2 (M : Mat₂) : Mat₂ := Matrix.adjugate M

lemma adjugate2_def (M : Mat₂) : adjugate2 M = Matrix.of fun i j ↦
    match i, j with | 0, 0 => M 1 1 | 0, 1 => -M 0 1 | 1, 0 => -M 1 0 | 1, 1 => M 0 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate2, Matrix.adjugate_fin_two]

@[simp, grind =] lemma adjugate2_apply (M : Mat₂) (i j : Fin 2) : adjugate2 M i j =
    match i, j with | 0, 0 => M 1 1 | 0, 1 => -M 0 1 | 1, 0 => -M 1 0 | 1, 1 => M 0 0 := by
  fin_cases i <;> fin_cases j <;> simp [adjugate2, Matrix.adjugate_fin_two]

/-- `adjugate2 M` equals `Matrix.adjugate M`. -/
theorem adjugate2_eq_adjugate (M : Mat₂) : adjugate2 M = Matrix.adjugate M := rfl

@[simp, grind =] lemma adjugate2_one : adjugate2 1 = 1 := Matrix.adjugate_one

@[simp, grind =] lemma adjugate2_adjugate2 (M : Mat₂) : adjugate2 (adjugate2 M) = M := by
  simpa [adjugate2] using Matrix.adjugate_adjugate' M

@[simp, grind =] lemma adjugate2_add (M N : Mat₂) :
    adjugate2 (M + N) = adjugate2 M + adjugate2 N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] lemma adjugate2_sub (M N : Mat₂) :
    adjugate2 (M - N) = adjugate2 M - adjugate2 N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp, grind =] lemma adjugate2_smul (c : ℝ) (M : Mat₂) : adjugate2 (c • M) = c • adjugate2 M := by
  simpa [adjugate2] using Matrix.adjugate_smul c M

/-- `adjugate2` preserves the Frobenius norm. -/
@[simp, grind =] theorem frobeniusNorm_adjugate2 (M : Mat₂) :
    frobeniusNorm (adjugate2 M) = frobeniusNorm M := by
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), ← Real.sqrt_sq (frobeniusNorm_nonneg M),
    frobeniusNorm_sq_fin_two, frobeniusNorm_sq_fin_two]; simp only [adjugate2_apply]; ring_nf

/-- Bundled $\mathbb{R}$-linear equivalence realizing `adjugate2` as a Frobenius linear isometry. -/
@[expose] def adjugate2LinearIsometryEquiv : Mat₂ ≃ₗᵢ[ℝ] Mat₂ where
  toFun := adjugate2; map_add' := adjugate2_add; map_smul' := adjugate2_smul
  invFun := adjugate2; left_inv := adjugate2_adjugate2; right_inv := adjugate2_adjugate2
  norm_map' := frobeniusNorm_adjugate2

@[simp, grind =] lemma adjugate2LinearIsometryEquiv_apply (M : Mat₂) :
    adjugate2LinearIsometryEquiv M = adjugate2 M := rfl

@[simp, grind =] lemma adjugate2LinearIsometryEquiv_symm_apply (M : Mat₂) :
    adjugate2LinearIsometryEquiv.symm M = adjugate2 M := rfl

/-- `adjugate2` preserves Frobenius distances. -/
theorem frobeniusNorm_adjugate2_sub (M₁ M₂ : Mat₂) :
    frobeniusNorm (adjugate2 M₁ - adjugate2 M₂) = frobeniusNorm (M₁ - M₂) := by
  rw [← adjugate2_sub, frobeniusNorm_adjugate2]

/-- Right Cramer identity `M * adjugate2 M = (Matrix.det M) • 1`. -/
theorem mul_adjugate2 (M : Mat₂) : M * adjugate2 M = (Matrix.det M) • 1 :=
  Matrix.mul_adjugate M

/-- Left Cramer identity `adjugate2 M * M = (Matrix.det M) • 1`. -/
theorem adjugate2_mul (M : Mat₂) : adjugate2 M * M = (Matrix.det M) • 1 :=
  Matrix.adjugate_mul M

/-- Explicit $2 \times 2$ inverse formula `M⁻¹ = (Matrix.det M)⁻¹ • adjugate2 M`. -/
theorem inv_eq_inv_det_smul_adjugate2 (M : Mat₂) : M⁻¹ = (Matrix.det M)⁻¹ • adjugate2 M := by
  rw [Matrix.inv_def, adjugate2_eq_adjugate, Ring.inverse_eq_inv']

/-- Invertibility and Frobenius norm of `M⁻¹` when `Matrix.det M ≠ 0`. -/
theorem mul_inv_and_frobeniusNorm_inv_of_det_ne_zero {M : Mat₂} (hdet : Matrix.det M ≠ 0) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ frobeniusNorm M⁻¹ = |Matrix.det M|⁻¹ * frobeniusNorm M := by
  have hu : IsUnit (Matrix.det M) := isUnit_iff_ne_zero.mpr hdet
  refine ⟨Matrix.mul_nonsing_inv M hu, Matrix.nonsing_inv_mul M hu, ?_⟩
  rw [inv_eq_inv_det_smul_adjugate2, frobeniusNorm_smul, abs_inv, frobeniusNorm_adjugate2]

/-- Frobenius Hadamard bound `|Matrix.det M| ≤ (frobeniusNorm M) ^ 2 / 2`. -/
theorem abs_det_le_half_frobeniusNorm_sq (M : Mat₂) :
    |Matrix.det M| ≤ (frobeniusNorm M) ^ 2 / 2 := by
  rw [Matrix.det_fin_two, frobeniusNorm_sq_fin_two, abs_le]
  constructor <;> nlinarith [sq_nonneg (M 0 0 + M 1 1), sq_nonneg (M 0 0 - M 1 1),
    sq_nonneg (M 0 1 + M 1 0), sq_nonneg (M 0 1 - M 1 0)]

/-- Polarization Lipschitz bound for $2 \times 2$ determinants. -/
theorem abs_det_sub_le_half_add_frobeniusNorm_mul (M₁ M₂ : Mat₂) : |Matrix.det M₁ - Matrix.det M₂| ≤
    ((frobeniusNorm M₁ + frobeniusNorm M₂) / 2) * frobeniusNorm (M₁ - M₂) := by
  let S := M₁ + M₂; let H := M₁ - M₂
  have hpol : 2 * (Matrix.det M₁ - Matrix.det M₂) =
      S 1 1 * H 0 0 - S 0 1 * H 1 0 - S 1 0 * H 0 1 + S 0 0 * H 1 1 := by
    simp only [Matrix.det_fin_two, S, H, Matrix.add_apply, Matrix.sub_apply]; ring
  have hcs : (2 * |Matrix.det M₁ - Matrix.det M₂|) ^ 2 ≤
      (frobeniusNorm S * frobeniusNorm H) ^ 2 := by
    rw [mul_pow, sq_abs, ← mul_pow, hpol, mul_pow, frobeniusNorm_sq_fin_two S,
      frobeniusNorm_sq_fin_two H]
    nlinarith [sq_nonneg (S 1 1 * H 1 0 + S 0 1 * H 0 0), sq_nonneg (S 1 1 * H 0 1 + S 1 0 * H 0 0),
      sq_nonneg (S 1 1 * H 1 1 - S 0 0 * H 0 0), sq_nonneg (S 0 1 * H 0 1 - S 1 0 * H 1 0),
      sq_nonneg (S 0 1 * H 1 1 + S 0 0 * H 1 0), sq_nonneg (S 1 0 * H 1 1 + S 0 0 * H 0 1)]
  have habs := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (by positivity),
    Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg S) (frobeniusNorm_nonneg H))] at habs
  have hS : frobeniusNorm S ≤ frobeniusNorm M₁ + frobeniusNorm M₂ := norm_add_le M₁ M₂
  nlinarith [hS, frobeniusNorm_nonneg H]

private lemma abs_trace_le_sqrt_two_frobeniusNorm (E : Mat₂) :
    |E 0 0 + E 1 1| ≤ Real.sqrt 2 * frobeniusNorm E := by
  rw [← Real.sqrt_sq (abs_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) (frobeniusNorm_nonneg E))]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), frobeniusNorm_sq_fin_two E]
  nlinarith [sq_nonneg (E 0 0 - E 1 1), sq_nonneg (E 0 1), sq_nonneg (E 1 0)]

private lemma frobeniusNorm_le_sqrt_two_add {M : Mat₂} {k : ℝ} (h : frobeniusNorm (M - 1) ≤ k) :
    frobeniusNorm M ≤ Real.sqrt 2 + k := by
  rw [show M = 1 + (M - 1) by simp]
  exact (norm_add_le (1 : Mat₂) (M - 1)).trans (by
    change frobeniusNorm 1 + frobeniusNorm (M - 1) ≤ _
    rw [frobeniusNorm_one_fin_two]; linarith)

/-- Universal lower and upper bounds for `Matrix.det M` in terms of `frobeniusNorm (M - 1)`. -/
theorem det_bounds_of_frobeniusNorm_sub_one (M : Mat₂) :
    (1 - (frobeniusNorm (M - 1)) ^ 2) / 2 ≤ Matrix.det M ∧
      Matrix.det M ≤ (1 + frobeniusNorm (M - 1) / Real.sqrt 2) ^ 2 := by
  let E := M - 1; have hEsq := frobeniusNorm_sq_fin_two E
  have hdet : Matrix.det M = (1 + E 0 0) * (1 + E 1 1) - E 0 1 * E 1 0 := by
    rw [show M = 1 + E by simp [E], Matrix.det_fin_two]; simp
  refine ⟨by nlinarith [sq_nonneg (1 + E 0 0 + E 1 1), sq_nonneg (E 0 1 - E 1 0)], ?_⟩
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  rw [show (1 + frobeniusNorm E / Real.sqrt 2) ^ 2 =
      1 + Real.sqrt 2 * frobeniusNorm E + (frobeniusNorm E) ^ 2 / 2 by
    field_simp [hs2]; nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]]
  nlinarith [(abs_le.mp (abs_trace_le_sqrt_two_frobeniusNorm E)).2,
    sq_nonneg (E 0 0 - E 1 1), sq_nonneg (E 0 1 + E 1 0)]

/-- Sharper lower bound `1 - √2 * k + k^2 / 2 ≤ Matrix.det M` when `‖M - 1‖_F ≤ k ≤ (√2)⁻¹`. -/
theorem det_ge_of_frobeniusNorm_sub_one_le_inv_sqrt_two {M : Mat₂} {k : ℝ}
    (hk_le : frobeniusNorm (M - 1) ≤ k) (hk_top : k ≤ (Real.sqrt 2)⁻¹) :
    1 - Real.sqrt 2 * k + k ^ 2 / 2 ≤ Matrix.det M := by
  let E := M - 1; have hE_nn := frobeniusNorm_nonneg E
  have hdet : Matrix.det M = (1 + E 0 0) * (1 + E 1 1) - E 0 1 * E 1 0 := by
    rw [show M = 1 + E by simp [E], Matrix.det_fin_two]; simp
  have hs2_mul : Real.sqrt 2 * k ≤ 1 := (mul_le_mul_of_nonneg_left hk_top
    (Real.sqrt_nonneg 2)).trans_eq (mul_inv_cancel₀ (by positivity))
  have hE_s2 := mul_le_mul_of_nonneg_left hk_le (Real.sqrt_nonneg 2)
  have htr_ge := (abs_le.mp (abs_trace_le_sqrt_two_frobeniusNorm E)).1
  have hprod : 0 ≤ (2 - Real.sqrt 2 * frobeniusNorm E + (E 0 0 + E 1 1)) *
      ((E 0 0 + E 1 1) + Real.sqrt 2 * frobeniusNorm E) := mul_nonneg (by linarith) (by linarith)
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hdiff : 0 ≤ (k - frobeniusNorm E) * (Real.sqrt 2 - (k + frobeniusNorm E) / 2) :=
    mul_nonneg (sub_nonneg.mpr hk_le) (by nlinarith)
  nlinarith [sq_nonneg (E 0 1 - E 1 0), frobeniusNorm_sq_fin_two E]

/-- Positive determinant lower and upper bounds under `frobeniusNorm (M - 1) ≤ k < 1`. -/
theorem det_pos_and_bounds_of_frobeniusNorm_sub_one_le {M : Mat₂} {k : ℝ}
    (hk_le : frobeniusNorm (M - 1) ≤ k) (hk_lt : k < 1) :
    0 < (1 - k ^ 2) / 2 ∧ (1 - k ^ 2) / 2 ≤ Matrix.det M ∧
      Matrix.det M ≤ (1 + k / Real.sqrt 2) ^ 2 := by
  have hE_nn : 0 ≤ frobeniusNorm (M - 1) := frobeniusNorm_nonneg _
  have hk_nn : 0 ≤ k := hE_nn.trans hk_le
  obtain ⟨hlow, hupp⟩ := det_bounds_of_frobeniusNorm_sub_one M
  have hsq_le : (frobeniusNorm (M - 1)) ^ 2 ≤ k ^ 2 := sq_le_sq' (by linarith) hk_le
  exact ⟨by nlinarith, by linarith, hupp.trans (by gcongr)⟩

/-- Frobenius norm and perturbation bounds on `M⁻¹` and `M⁻¹ - 1` when `‖M - 1‖_F ≤ k < 1`. -/
theorem frobeniusNorm_inv_and_sub_one_le {M : Mat₂} {k : ℝ}
    (hk_le : frobeniusNorm (M - 1) ≤ k) (hk_lt : k < 1) :
    frobeniusNorm M⁻¹ ≤ 2 * (Real.sqrt 2 + k) / (1 - k ^ 2) ∧
      frobeniusNorm (M⁻¹ - 1) ≤
        (2 * (Real.sqrt 2 + k) / (1 - k ^ 2)) * frobeniusNorm (M - 1) := by
  obtain ⟨hpos, hdet_ge, _⟩ := det_pos_and_bounds_of_frobeniusNorm_sub_one_le hk_le hk_lt
  have hdet_pos : 0 < Matrix.det M := hpos.trans_le hdet_ge
  have h1k : 0 < 1 - k ^ 2 := by linarith
  obtain ⟨_, hinv_mul, hnorm_inv⟩ := mul_inv_and_frobeniusNorm_inv_of_det_ne_zero hdet_pos.ne'
  have hinv_le : frobeniusNorm M⁻¹ ≤ 2 * (Real.sqrt 2 + k) / (1 - k ^ 2) := by
    rw [hnorm_inv, abs_of_pos hdet_pos]
    have hdet_inv : (Matrix.det M)⁻¹ ≤ 2 / (1 - k ^ 2) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hdet_pos h1k]; linarith
    exact (mul_le_mul hdet_inv (frobeniusNorm_le_sqrt_two_add hk_le) (frobeniusNorm_nonneg M)
      (by positivity)).trans_eq (by ring)
  refine ⟨hinv_le, ?_⟩
  rw [show M⁻¹ - 1 = M⁻¹ * (1 - M) by rw [mul_sub, mul_one, hinv_mul]]
  exact (frobeniusNorm_mul_le _ _).trans <| by
    change frobeniusNorm M⁻¹ * ‖1 - M‖ ≤ _
    rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right hinv_le (frobeniusNorm_nonneg _)

/-- Quantitative Lipschitz stability for `Matrix.det`, `(Matrix.det)⁻¹`, and `M⁻¹`. -/
theorem lipschitz_det_inv_of_frobeniusNorm_sub_one_le {M₁ M₂ : Mat₂} {k : ℝ}
    (h₁ : frobeniusNorm (M₁ - 1) ≤ k) (h₂ : frobeniusNorm (M₂ - 1) ≤ k) (hk_lt : k < 1) :
    |Matrix.det M₁ - Matrix.det M₂| ≤ (Real.sqrt 2 + k) * frobeniusNorm (M₁ - M₂) ∧
      |(Matrix.det M₁)⁻¹ - (Matrix.det M₂)⁻¹| ≤
        (4 * (Real.sqrt 2 + k) / (1 - k ^ 2) ^ 2) * frobeniusNorm (M₁ - M₂) ∧
      frobeniusNorm (M₁⁻¹ - M₂⁻¹) ≤
        (4 * (Real.sqrt 2 + k) ^ 2 / (1 - k ^ 2) ^ 2) * frobeniusNorm (M₁ - M₂) := by
  have hk_nn : 0 ≤ k := (frobeniusNorm_nonneg _).trans h₁
  obtain ⟨hpos, hdet₁_ge, _⟩ := det_pos_and_bounds_of_frobeniusNorm_sub_one_le h₁ hk_lt
  obtain ⟨_, hdet₂_ge, _⟩ := det_pos_and_bounds_of_frobeniusNorm_sub_one_le h₂ hk_lt
  have hd₁ : 0 < Matrix.det M₁ := hpos.trans_le hdet₁_ge
  have hd₂ : 0 < Matrix.det M₂ := hpos.trans_le hdet₂_ge
  have h1k : 0 < 1 - k ^ 2 := by linarith
  have hdet_lip : |Matrix.det M₁ - Matrix.det M₂| ≤ (Real.sqrt 2 + k) * frobeniusNorm (M₁ - M₂) :=
    (abs_det_sub_le_half_add_frobeniusNorm_mul M₁ M₂).trans <| mul_le_mul_of_nonneg_right
      (by linarith [frobeniusNorm_le_sqrt_two_add h₁, frobeniusNorm_le_sqrt_two_add h₂])
      (frobeniusNorm_nonneg _)
  have hinv_det_lip : |(Matrix.det M₁)⁻¹ - (Matrix.det M₂)⁻¹| ≤
      (4 * (Real.sqrt 2 + k) / (1 - k ^ 2) ^ 2) * frobeniusNorm (M₁ - M₂) := by
    have hprod_ge : ((1 - k ^ 2) / 2) ^ 2 ≤ Matrix.det M₁ * Matrix.det M₂ := by
      rw [sq]; exact mul_le_mul hdet₁_ge hdet₂_ge hpos.le hd₁.le
    rw [show (Matrix.det M₁)⁻¹ - (Matrix.det M₂)⁻¹ =
        (Matrix.det M₂ - Matrix.det M₁) / (Matrix.det M₁ * Matrix.det M₂) by
      field_simp [hd₁.ne', hd₂.ne'], abs_div, abs_sub_comm, abs_of_pos (mul_pos hd₁ hd₂)]
    exact (div_le_div₀ (mul_nonneg (by positivity) (frobeniusNorm_nonneg _)) hdet_lip
      (pow_pos hpos 2) hprod_ge).trans_eq (by field_simp [h1k.ne']; ring)
  refine ⟨hdet_lip, hinv_det_lip, ?_⟩
  obtain ⟨hinv₁_le, _⟩ := frobeniusNorm_inv_and_sub_one_le h₁ hk_lt
  obtain ⟨hinv₂_le, _⟩ := frobeniusNorm_inv_and_sub_one_le h₂ hk_lt
  rw [show M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (M₂ - M₁) * M₂⁻¹ by
    calc M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (M₂ * M₂⁻¹) - (M₁⁻¹ * M₁) * M₂⁻¹ := by
          rw [Matrix.mul_nonsing_inv M₂ (isUnit_iff_ne_zero.mpr hd₂.ne'),
            Matrix.nonsing_inv_mul M₁ (isUnit_iff_ne_zero.mpr hd₁.ne'), mul_one, one_mul]
      _ = M₁⁻¹ * (M₂ - M₁) * M₂⁻¹ := by simp only [Matrix.mul_assoc, ← sub_mul, ← mul_sub]]
  exact ((frobeniusNorm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (frobeniusNorm_mul_le _ _) (frobeniusNorm_nonneg _))).trans (by
      change frobeniusNorm M₁⁻¹ * ‖M₂ - M₁‖ * frobeniusNorm M₂⁻¹ ≤ _
      rw [norm_sub_rev M₂ M₁, mul_right_comm]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul hinv₁_le hinv₂_le (frobeniusNorm_nonneg _) (by positivity))
        (frobeniusNorm_nonneg _)).trans_eq (by field_simp [h1k.ne']; ring))
end MatrixPerturbation

/-! ### Section 2: Pullback Strain and Divergence Operators -/
section PullbackOperators
/-- Pullback symmetric strain `(1 / 2 : ℝ) • (Dz * A + Aᵀ * Dzᵀ)` on $2 \times 2$ matrices. -/
@[expose] def pullbackSymmStrain (A Dz : Mat₂) : Mat₂ := (1 / 2 : ℝ) • (Dz * A + Aᵀ * Dzᵀ)

lemma pullbackSymmStrain_def (A Dz : Mat₂) :
    pullbackSymmStrain A Dz = (1 / 2 : ℝ) • (Dz * A + Aᵀ * Dzᵀ) := rfl

@[simp, grind =] lemma pullbackSymmStrain_apply (A Dz : Mat₂) (i j : Fin 2) :
    pullbackSymmStrain A Dz i j = (1 / 2 : ℝ) * ((Dz * A) i j + (Aᵀ * Dzᵀ) i j) := by
  simp [pullbackSymmStrain]

@[simp, grind =] lemma pullbackSymmStrain_one_left (Dz : Mat₂) :
    pullbackSymmStrain 1 Dz = (1 / 2 : ℝ) • (Dz + Dzᵀ) := by simp [pullbackSymmStrain]

@[simp] lemma pullbackSymmStrain_transpose (A Dz : Mat₂) :
    (pullbackSymmStrain A Dz)ᵀ = pullbackSymmStrain A Dz := by
  rw [pullbackSymmStrain_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose, add_comm]

lemma pullbackSymmStrain_sub_left (A₁ A₂ Dz : Mat₂) :
    pullbackSymmStrain A₁ Dz - pullbackSymmStrain A₂ Dz = pullbackSymmStrain (A₁ - A₂) Dz := by
  simp only [pullbackSymmStrain_def, ← smul_sub, Matrix.transpose_sub, mul_sub, sub_mul]
  congr 1; abel

/-- Pullback scalar divergence $\mathrm{div}_A(G) = \mathrm{tr}(G A)$. -/
@[expose] def pullbackDiv (A Dz : Mat₂) : ℝ := Matrix.trace (Dz * A)

lemma pullbackDiv_def (A Dz : Mat₂) : pullbackDiv A Dz = Matrix.trace (Dz * A) := rfl

@[simp, grind =] lemma pullbackDiv_one_left (Dz : Mat₂) : pullbackDiv 1 Dz = Matrix.trace Dz := by
  simp [pullbackDiv]

lemma pullbackDiv_sub_left (A₁ A₂ Dz : Mat₂) :
    pullbackDiv A₁ Dz - pullbackDiv A₂ Dz = pullbackDiv (A₁ - A₂) Dz := by
  simp only [pullbackDiv_def, ← Matrix.trace_sub, ← mul_sub]

/-- Frobenius bound on `pullbackSymmStrain A Dz`. -/
theorem frobeniusNorm_pullbackSymmStrain_le (A Dz : Mat₂) :
    frobeniusNorm (pullbackSymmStrain A Dz) ≤ frobeniusNorm A * frobeniusNorm Dz := by
  rw [pullbackSymmStrain_def, frobeniusNorm_smul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
  have h1 := frobeniusNorm_mul_le Dz A
  have h2 : frobeniusNorm (Aᵀ * Dzᵀ) ≤ frobeniusNorm Dz * frobeniusNorm A := by
    rw [← Matrix.transpose_mul, frobeniusNorm_transpose]; exact h1
  have hadd : frobeniusNorm (Dz * A + Aᵀ * Dzᵀ) ≤
      frobeniusNorm (Dz * A) + frobeniusNorm (Aᵀ * Dzᵀ) := norm_add_le (Dz * A) (Aᵀ * Dzᵀ)
  linarith

/-- Pointwise bilinear difference bound for `pullbackSymmStrain` in the metric `A`. -/
theorem frobeniusNorm_pullbackSymmStrain_sub_left_le (A₁ A₂ Dz : Mat₂) :
    frobeniusNorm (pullbackSymmStrain A₁ Dz - pullbackSymmStrain A₂ Dz) ≤
      frobeniusNorm (A₁ - A₂) * frobeniusNorm Dz :=
  pullbackSymmStrain_sub_left A₁ A₂ Dz ▸ frobeniusNorm_pullbackSymmStrain_le (A₁ - A₂) Dz

/-- Pointwise Cauchy–Schwarz bound `|pullbackDiv A Dz| ≤ frobeniusNorm A * frobeniusNorm Dz`. -/
theorem abs_pullbackDiv_le (A Dz : Mat₂) :
    |pullbackDiv A Dz| ≤ frobeniusNorm A * frobeniusNorm Dz := by
  have hexp : pullbackDiv A Dz =
      Dz 0 0 * A 0 0 + Dz 0 1 * A 1 0 + Dz 1 0 * A 0 1 + Dz 1 1 * A 1 1 := by
    simp only [pullbackDiv_def, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [← Real.sqrt_sq (abs_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg Dz))]
  refine Real.sqrt_le_sqrt ?_
  rw [sq_abs, mul_pow, frobeniusNorm_sq_fin_two, frobeniusNorm_sq_fin_two, hexp]
  nlinarith [sq_nonneg (Dz 0 0 * A 1 0 - Dz 0 1 * A 0 0),
    sq_nonneg (Dz 0 0 * A 0 1 - Dz 1 0 * A 0 0), sq_nonneg (Dz 0 0 * A 1 1 - Dz 1 1 * A 0 0),
    sq_nonneg (Dz 0 1 * A 0 1 - Dz 1 0 * A 1 0), sq_nonneg (Dz 0 1 * A 1 1 - Dz 1 1 * A 1 0),
    sq_nonneg (Dz 1 0 * A 1 1 - Dz 1 1 * A 0 1)]

/-- Pointwise bilinear difference bound for `pullbackDiv` in the metric `A`. -/
theorem abs_pullbackDiv_sub_left_le (A₁ A₂ Dz : Mat₂) :
    |pullbackDiv A₁ Dz - pullbackDiv A₂ Dz| ≤ frobeniusNorm (A₁ - A₂) * frobeniusNorm Dz :=
  pullbackDiv_sub_left A₁ A₂ Dz ▸ abs_pullbackDiv_le (A₁ - A₂) Dz

/-- Pointwise adjugate-weighted perturbation bound for `pullbackSymmStrain`. -/
theorem frobeniusNorm_adjugate2_mul_pullbackSymmStrain_sub_le (M A Dz : Mat₂) :
    frobeniusNorm (adjugate2 M * pullbackSymmStrain A Dz - (1 / 2 : ℝ) • (Dz + Dzᵀ)) ≤
      (1 + frobeniusNorm A) * (frobeniusNorm (M - 1) + frobeniusNorm (A - 1)) *
        frobeniusNorm Dz := by
  have h1 : frobeniusNorm (adjugate2 (M - 1) * pullbackSymmStrain A Dz) ≤
      frobeniusNorm (M - 1) * (frobeniusNorm A * frobeniusNorm Dz) :=
    (frobeniusNorm_mul_le _ _).trans <| by
      rw [frobeniusNorm_adjugate2]
      exact mul_le_mul_of_nonneg_left (frobeniusNorm_pullbackSymmStrain_le A Dz) (norm_nonneg _)
  have h2 := frobeniusNorm_pullbackSymmStrain_le (A - 1) Dz
  have hlin : frobeniusNorm (M - 1) * frobeniusNorm A + frobeniusNorm (A - 1) ≤
      (1 + frobeniusNorm A) * (frobeniusNorm (M - 1) + frobeniusNorm (A - 1)) := by
    nlinarith [frobeniusNorm_nonneg (M - 1), frobeniusNorm_nonneg (A - 1), frobeniusNorm_nonneg A]
  rw [show adjugate2 M * pullbackSymmStrain A Dz - (1 / 2 : ℝ) • (Dz + Dzᵀ) =
      adjugate2 (M - 1) * pullbackSymmStrain A Dz + pullbackSymmStrain (A - 1) Dz by
    rw [adjugate2_sub, adjugate2_one, sub_mul, one_mul, ← pullbackSymmStrain_one_left Dz,
      ← pullbackSymmStrain_sub_left]; abel]
  have hadd : frobeniusNorm (adjugate2 (M - 1) * pullbackSymmStrain A Dz +
      pullbackSymmStrain (A - 1) Dz) ≤
      frobeniusNorm (adjugate2 (M - 1) * pullbackSymmStrain A Dz) +
        frobeniusNorm (pullbackSymmStrain (A - 1) Dz) :=
    norm_add_le _ _
  exact hadd.trans ((by linarith : _ ≤ (frobeniusNorm (M - 1) * frobeniusNorm A +
      frobeniusNorm (A - 1)) * frobeniusNorm Dz).trans
    (mul_le_mul_of_nonneg_right hlin (frobeniusNorm_nonneg Dz)))

/-- Pointwise adjugate-weighted perturbation bound for `pullbackDiv`. -/
theorem frobeniusNorm_pullbackDiv_smul_adjugate2_sub_le (M A Dz : Mat₂) :
    frobeniusNorm (pullbackDiv A Dz • adjugate2 M - (Matrix.trace Dz) • 1) ≤
      (Real.sqrt 2 + frobeniusNorm A) * (frobeniusNorm (M - 1) + frobeniusNorm (A - 1)) *
        frobeniusNorm Dz := by
  have h1 : frobeniusNorm (pullbackDiv A Dz • adjugate2 (M - 1)) ≤
      (frobeniusNorm A * frobeniusNorm Dz) * frobeniusNorm (M - 1) := by
    rw [frobeniusNorm_smul, frobeniusNorm_adjugate2]
    exact mul_le_mul_of_nonneg_right (abs_pullbackDiv_le A Dz) (frobeniusNorm_nonneg _)
  have h2 : frobeniusNorm (pullbackDiv (A - 1) Dz • (1 : Mat₂)) ≤
      (frobeniusNorm (A - 1) * frobeniusNorm Dz) * Real.sqrt 2 := by
    rw [frobeniusNorm_smul, frobeniusNorm_one_fin_two]
    exact mul_le_mul_of_nonneg_right (abs_pullbackDiv_le (A - 1) Dz) (Real.sqrt_nonneg 2)
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hlin : frobeniusNorm (M - 1) * frobeniusNorm A + Real.sqrt 2 * frobeniusNorm (A - 1) ≤
      (Real.sqrt 2 + frobeniusNorm A) * (frobeniusNorm (M - 1) + frobeniusNorm (A - 1)) := by
    nlinarith [frobeniusNorm_nonneg (M - 1), frobeniusNorm_nonneg (A - 1), frobeniusNorm_nonneg A]
  rw [show pullbackDiv A Dz • adjugate2 M - (Matrix.trace Dz) • 1 =
      pullbackDiv A Dz • adjugate2 (M - 1) + pullbackDiv (A - 1) Dz • 1 by
    rw [adjugate2_sub, adjugate2_one, smul_sub, ← pullbackDiv_one_left Dz, ← pullbackDiv_sub_left,
      sub_smul]; abel]
  have hadd : frobeniusNorm (pullbackDiv A Dz • adjugate2 (M - 1) +
      pullbackDiv (A - 1) Dz • (1 : Mat₂)) ≤
      frobeniusNorm (pullbackDiv A Dz • adjugate2 (M - 1)) +
        frobeniusNorm (pullbackDiv (A - 1) Dz • (1 : Mat₂)) :=
    norm_add_le _ _
  exact hadd.trans ((by linarith : _ ≤ (frobeniusNorm (M - 1) * frobeniusNorm A +
      Real.sqrt 2 * frobeniusNorm (A - 1)) * frobeniusNorm Dz).trans
    (mul_le_mul_of_nonneg_right hlin (frobeniusNorm_nonneg Dz)))

private lemma eLpNorm_le_const_mul_sum_top_mul_eLpNorm {α F₁ F₂ : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : α → F₁} {M A : α → Mat₂} {g : α → F₂} {C : ℝ} (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f μ) (hM : AEStronglyMeasurable M μ) (hA : AEStronglyMeasurable A μ)
    (hpt : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * (frobeniusNorm (M x - 1) + frobeniusNorm (A x - 1)) * ‖g x‖) :
    eLpNorm f p μ ≤ ENNReal.ofReal C *
      (eLpNorm (fun x ↦ M x - 1) ∞ μ + eLpNorm (fun x ↦ A x - 1) ∞ μ) * eLpNorm g p μ := by
  let φ : α → ℝ := fun x ↦ ‖M x - 1‖ + ‖A x - 1‖
  have hpt' : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖(C • (φ • g)) x‖ := hpt.mono fun x hx ↦ by
    change ‖f x‖ ≤ ‖C • (φ x • g x)‖
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), ← mul_assoc]
  refine (eLpNorm_mono_ae hf hpt').trans ?_
  rw [eLpNorm_const_smul C (φ • g) p μ, Real.eNorm_eq_ofReal hC, mul_assoc]
  exact mul_le_mul_right ((eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos p
    (zero_lt_one.trans_le hp)).trans (mul_le_mul_left ((eLpNorm_add_le (by simp)).trans_eq (by
      rw [eLpNorm_norm (fun x ↦ M x - 1) (hM.sub aestronglyMeasurable_const),
        eLpNorm_norm (fun x ↦ A x - 1) (hA.sub aestronglyMeasurable_const)]; rfl)) _)) _

/-- Global $L^p(\mu)$ (`1 ≤ p ≤ ∞`) perturbation bound for `pullbackSymmStrain`. -/
theorem eLpNorm_adjugate2_mul_pullbackSymmStrain_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {M A Dz : α → Mat₂} {K_A : ℝ}
    (hM : AEStronglyMeasurable M μ) (hA : AEStronglyMeasurable A μ)
    (hDz : AEStronglyMeasurable Dz μ) (hKA : ∀ᵐ x ∂μ, frobeniusNorm (A x) ≤ K_A) :
    eLpNorm (fun x ↦ adjugate2 (M x) * pullbackSymmStrain (A x) (Dz x) -
        (1 / 2 : ℝ) • (Dz x + (Dz x)ᵀ)) p μ ≤ ENNReal.ofReal (1 + max K_A 0) *
      (eLpNorm (fun x ↦ M x - 1) ∞ μ + eLpNorm (fun x ↦ A x - 1) ∞ μ) * eLpNorm Dz p μ := by
  have hsc : Continuous (Function.uncurry pullbackSymmStrain) := by
    change Continuous fun q : Mat₂ × Mat₂ ↦ (1 / 2 : ℝ) • (q.2 * q.1 + q.1ᵀ * q.2ᵀ); fun_prop
  have hsym : Continuous fun B : Mat₂ ↦ (1 / 2 : ℝ) • (B + Bᵀ) := by fun_prop
  exact eLpNorm_le_const_mul_sum_top_mul_eLpNorm hp (by positivity)
    (((adjugate2LinearIsometryEquiv.continuous.comp_aestronglyMeasurable hM).mul
      (hsc.comp_aestronglyMeasurable₂ hA hDz)).sub (hsym.comp_aestronglyMeasurable hDz)) hM hA
    (hKA.mono fun x hx ↦
      (frobeniusNorm_adjugate2_mul_pullbackSymmStrain_sub_le (M x) (A x) (Dz x)).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_max_left K_A 0])
        (add_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _))) (frobeniusNorm_nonneg _))

/-- Global $L^p(\mu)$ (`1 ≤ p ≤ ∞`) perturbation bound for `pullbackDiv`. -/
theorem eLpNorm_pullbackDiv_smul_adjugate2_sub_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) {M A Dz : α → Mat₂} {K_A : ℝ}
    (hM : AEStronglyMeasurable M μ) (hA : AEStronglyMeasurable A μ)
    (hDz : AEStronglyMeasurable Dz μ) (hKA : ∀ᵐ x ∂μ, frobeniusNorm (A x) ≤ K_A) :
    eLpNorm (fun x ↦ pullbackDiv (A x) (Dz x) • adjugate2 (M x) -
        (Matrix.trace (Dz x)) • (1 : Mat₂)) p μ ≤ ENNReal.ofReal (Real.sqrt 2 + max K_A 0) *
      (eLpNorm (fun x ↦ M x - 1) ∞ μ + eLpNorm (fun x ↦ A x - 1) ∞ μ) * eLpNorm Dz p μ := by
  have hdc : Continuous (Function.uncurry pullbackDiv) :=
    Continuous.matrix_trace (continuous_snd.mul continuous_fst)
  exact eLpNorm_le_const_mul_sum_top_mul_eLpNorm hp (by positivity)
    (((hdc.comp_aestronglyMeasurable₂ hA hDz).smul
      (adjugate2LinearIsometryEquiv.continuous.comp_aestronglyMeasurable hM)).sub
      (((Continuous.matrix_trace continuous_id).comp_aestronglyMeasurable hDz).smul
        aestronglyMeasurable_const)) hM hA
    (hKA.mono fun x hx ↦
      (frobeniusNorm_pullbackDiv_smul_adjugate2_sub_le (M x) (A x) (Dz x)).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [le_max_left K_A 0])
        (add_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _))) (frobeniusNorm_nonneg _))
end PullbackOperators

/-! ### Section 3: Lagrangian Characteristic Separation and Jacobian $L^p$ Perturbation -/
section FlowPerturbation
/-- **Two-sided $L^1$-Grönwall separation of characteristic trajectories.** -/
theorem norm_sub_trajectory_bounds_of_eq_add_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ℝ → E → E} {L : ℝ → ℝ}
    {X₁ X₂ : ℝ → E} {y₁ y₂ : E} {a b : ℝ} (hL_int : IntegrableOn L (Icc a b))
    (hL_nn : ∀ᵐ τ ∂volume.restrict (Icc a b), 0 ≤ L τ)
    (hlip : ∀ᵐ τ ∂volume.restrict (Icc a b), ∀ x₁ x₂ : E, ‖v τ x₁ - v τ x₂‖ ≤ L τ * ‖x₁ - x₂‖)
    (hX₁_cont : ContinuousOn X₁ (Icc a b)) (hX₂_cont : ContinuousOn X₂ (Icc a b))
    (hv₁_int : IntegrableOn (fun τ ↦ v τ (X₁ τ)) (Icc a b))
    (hv₂_int : IntegrableOn (fun τ ↦ v τ (X₂ τ)) (Icc a b))
    (hX₁_eq : ∀ t ∈ Icc a b, X₁ t = y₁ + ∫ τ in a..t, v τ (X₁ τ))
    (hX₂_eq : ∀ t ∈ Icc a b, X₂ t = y₂ + ∫ τ in a..t, v τ (X₂ τ))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    Real.exp (-∫ τ in s..t, L τ) * ‖X₁ s - X₂ s‖ ≤ ‖X₁ t - X₂ t‖ ∧
      ‖X₁ t - X₂ t‖ ≤ Real.exp (∫ τ in s..t, L τ) * ‖X₁ s - X₂ s‖ := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hu_cont : ContinuousOn (fun r ↦ ‖X₁ r - X₂ r‖) (Icc s t) :=
    (hX₁_cont.sub hX₂_cont).norm.mono hsub
  have hL_st : IntegrableOn L (Icc s t) := hL_int.mono_set hsub
  have hL_nn_st := ae_restrict_of_ae_restrict_of_subset hsub hL_nn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  have hLu_st : IntegrableOn (fun τ ↦ L τ * ‖X₁ τ - X₂ τ‖) (Icc s t) :=
    (hL_st.norm.mul_const (max M 0)).mono'
      (hL_st.aestronglyMeasurable.mul (hu_cont.aestronglyMeasurable measurableSet_Icc))
      ((ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hM τ hτ).trans (le_max_left M 0)) (norm_nonneg _))
  have hi_sub : ∀ {g : ℝ → E}, IntegrableOn g (Icc a b) → ∀ p q, p ∈ Icc a b → q ∈ Icc a b →
      IntervalIntegrable g volume p q := fun hg p q hp hq ↦ by
    rcases le_total p q with hle | hge
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
        (hg.mono_set (Icc_subset_Icc hp.1 hq.2))
    · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hge).mpr
        (hg.mono_set (Icc_subset_Icc hq.1 hp.2))).symm
  have hshift : ∀ r₁ r₂, r₁ ∈ Icc a b → r₂ ∈ Icc a b →
      (X₁ r₂ - X₂ r₂) - (X₁ r₁ - X₂ r₁) = ∫ τ in r₁..r₂, (v τ (X₁ τ) - v τ (X₂ τ)) := by
    intro r₁ r₂ hr₁ hr₂; have ha : a ∈ Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
    rw [hX₁_eq r₂ hr₂, hX₂_eq r₂ hr₂, hX₁_eq r₁ hr₁, hX₂_eq r₁ hr₁,
      ← intervalIntegral.integral_add_adjacent_intervals (hi_sub hv₁_int a r₁ ha hr₁)
          (hi_sub hv₁_int r₁ r₂ hr₁ hr₂),
      ← intervalIntegral.integral_add_adjacent_intervals (hi_sub hv₂_int a r₁ ha hr₁)
          (hi_sub hv₂_int r₁ r₂ hr₁ hr₂),
      intervalIntegral.integral_sub (hi_sub hv₁_int r₁ r₂ hr₁ hr₂)
        (hi_sub hv₂_int r₁ r₂ hr₁ hr₂)]; abel
  have hint_le : ∀ {p q : ℝ} (hpq : p ≤ q) (hsub_pq : Icc p q ⊆ Icc s t),
      ‖∫ τ in p..q, (v τ (X₁ τ) - v τ (X₂ τ))‖ ≤ ∫ τ in p..q, L τ * ‖X₁ τ - X₂ τ‖ :=
    fun hpq hsub_pq ↦ intervalIntegral.norm_integral_le_of_norm_le hpq
      (((ae_restrict_iff' measurableSet_Icc).mp hlip).mono fun _ hτ hτr ↦
        hτ (hsub (hsub_pq ⟨hτr.1.le, hτr.2⟩)) _ _)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr (hLu_st.mono_set hsub_pq))
  have hfwd : ∀ r ∈ Icc s t, ‖X₁ r - X₂ r‖ ≤ ‖X₁ s - X₂ s‖ + ∫ τ in s..r, L τ * ‖X₁ τ - X₂ τ‖ :=
    fun r hr ↦ by
      rw [show X₁ r - X₂ r = (X₁ s - X₂ s) + ∫ τ in s..r, (v τ (X₁ τ) - v τ (X₂ τ)) by
        rw [← hshift s r hs (hsub hr)]; abel]
      exact (norm_add_le _ _).trans (add_le_add_right (hint_le hr.1 (Icc_subset_Icc_right hr.2)) _)
  have hbwd : ∀ r ∈ Icc s t, ‖X₁ r - X₂ r‖ ≤ ‖X₁ t - X₂ t‖ + ∫ τ in r..t, L τ * ‖X₁ τ - X₂ τ‖ :=
    fun r hr ↦ by
      rw [show X₁ r - X₂ r = (X₁ t - X₂ t) - ∫ τ in r..t, (v τ (X₁ τ) - v τ (X₂ τ)) by
        rw [← hshift r t (hsub hr) ht]; abel]
      exact (norm_sub_le _ _).trans (add_le_add_right (hint_le hr.2 (Icc_subset_Icc_left hr.1)) _)
  refine ⟨?_, by
    rw [mul_comm]
    exact ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hu_cont hL_st hL_nn_st hfwd
      t ⟨hst, le_rfl⟩⟩
  have hlow := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hu_cont hL_st hL_nn_st
    hbwd s ⟨le_rfl, hst⟩
  exact (mul_le_mul_of_nonneg_left hlow (Real.exp_nonneg _)).trans_eq (by
    rw [mul_comm ‖X₁ t - X₂ t‖, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul])

/-- Planar trajectory separation from initial time `0` to `t ∈ [0, T]`. -/
theorem norm_sub_planarTrajectory_initial_bounds {v : ℝ → E₂ → E₂} {L : ℝ → ℝ}
    {X₁ X₂ : ℝ → E₂} {y₁ y₂ : E₂} {T t : ℝ} (ht : t ∈ Icc 0 T) (hL_int : IntegrableOn L (Icc 0 T))
    (hL_nn : ∀ᵐ τ ∂volume.restrict (Icc 0 T), 0 ≤ L τ)
    (hlip : ∀ᵐ τ ∂volume.restrict (Icc 0 T), ∀ x₁ x₂ : E₂, ‖v τ x₁ - v τ x₂‖ ≤ L τ * ‖x₁ - x₂‖)
    (hX₁_cont : ContinuousOn X₁ (Icc 0 T)) (hX₂_cont : ContinuousOn X₂ (Icc 0 T))
    (hv₁_int : IntegrableOn (fun τ ↦ v τ (X₁ τ)) (Icc 0 T))
    (hv₂_int : IntegrableOn (fun τ ↦ v τ (X₂ τ)) (Icc 0 T))
    (hX₁_eq : ∀ r ∈ Icc 0 T, X₁ r = y₁ + ∫ τ in (0 : ℝ)..r, v τ (X₁ τ))
    (hX₂_eq : ∀ r ∈ Icc 0 T, X₂ r = y₂ + ∫ τ in (0 : ℝ)..r, v τ (X₂ τ)) :
    Real.exp (-∫ τ in (0 : ℝ)..t, L τ) * ‖y₁ - y₂‖ ≤ ‖X₁ t - X₂ t‖ ∧
      ‖X₁ t - X₂ t‖ ≤ Real.exp (∫ τ in (0 : ℝ)..t, L τ) * ‖y₁ - y₂‖ := by
  have h0T : 0 ≤ T := ht.1.trans ht.2
  have hx₁0 : X₁ 0 = y₁ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hX₁_eq 0 ⟨le_rfl, h0T⟩
  have hx₂0 : X₂ 0 = y₂ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hX₂_eq 0 ⟨le_rfl, h0T⟩
  simpa only [hx₁0, hx₂0] using norm_sub_trajectory_bounds_of_eq_add_intervalIntegral
    hL_int hL_nn hlip hX₁_cont hX₂_cont hv₁_int hv₂_int hX₁_eq hX₂_eq ⟨le_rfl, h0T⟩ ht ht.1

private lemma aestronglyMeasurable_integral_prod_left {α β F : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν : Measure α} {μ : Measure β} [SFinite ν] [SFinite μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : α × β → F}
    (hH : AEStronglyMeasurable H (ν.prod μ)) : AEStronglyMeasurable (fun y ↦ ∫ τ, H (τ, y) ∂ν) μ :=
  (hH.comp_quasiMeasurePreserving
    (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving).integral_prod_right'

/-- **Bochner–Minkowski integral inequality on `L^p` (`1 ≤ p ≤ ∞`).** -/
theorem eLpNorm_integral_prod_left_le {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {μ : Measure β} [SFinite ν] [SFinite μ]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {H : α × β → F} (hH : AEStronglyMeasurable H (ν.prod μ)) :
    eLpNorm (fun y ↦ ∫ τ, H (τ, y) ∂ν) p μ ≤ ∫⁻ τ, eLpNorm (fun y ↦ H (τ, y)) p μ ∂ν := by
  have hI_meas := aestronglyMeasurable_integral_prod_left hH
  have hpt : ∀ y, ‖∫ τ, H (τ, y) ∂ν‖ₑ ≤ ∫⁻ τ, ‖H (τ, y)‖ₑ ∂ν :=
    fun _ ↦ eNorm_integral_le_lintegral_eNorm _
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hI_meas]
    set g : α × β → ℝ≥0∞ := hH.eNorm.mk _
    have hg_meas : Measurable g := hH.eNorm.measurable_mk
    have hfg : ∀ᵐ z ∂ν.prod μ, ‖H z‖ₑ = g z := hH.eNorm.ae_eq_mk
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
    have hslice_y : ∀ᵐ y ∂μ, ∫⁻ τ, ‖H (τ, y)‖ₑ ∂ν = ∫⁻ τ, g (τ, y) ∂ν :=
      (Measure.ae_ae_of_ae_prod (hswap.ae hfg)).mono fun _ ↦ lintegral_congr_ae
    have hslice_τ : ∀ᵐ τ ∂ν, eLpNorm (fun y ↦ H (τ, y)) ∞ μ = eLpNorm (fun y ↦ g (τ, y)) ∞ μ := by
      filter_upwards [hH.prodMk_left, Measure.ae_ae_of_ae_prod hfg] with τ hτ hτg
      rw [← eLpNorm_eNorm _ hτ]; exact eLpNorm_congr_ae hτg
    have hg_sec : ∀ τ, AEStronglyMeasurable (fun y ↦ g (τ, y)) μ :=
      fun τ ↦ (hg_meas.comp measurable_prodMk_left).aestronglyMeasurable
    have hae_prod : ∀ᵐ z ∂ν.prod μ, g z ≤ eLpNorm (fun y ↦ g (z.1, y)) ∞ μ := by
      refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hg_meas
        ((hg_meas.eLpNorm_prod_right (p := ∞) (ν := μ)).comp measurable_fst))).2
        (ae_of_all _ fun τ ↦ ?_)
      filter_upwards [ae_le_eLpNormEssSup (f := fun y ↦ g (τ, y)) (μ := μ)] with y hy
      rw [eNorm_eq_self] at hy; dsimp only [Function.comp_apply]
      rwa [eLpNorm_exponent_top (hg_sec τ)]
    rw [lintegral_congr_ae hslice_τ]; refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hslice_y, Measure.ae_ae_of_ae_prod (hswap.ae hae_prod)] with y hy_eq hy_le
    exact (hpt y).trans (hy_eq.le.trans (lintegral_mono_ae hy_le))
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpR : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp_top hp
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hI_meas]
    refine (ENNReal.rpow_le_rpow
      (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hpt y) (by positivity))
      (by positivity)).trans ((TauCeti.lintegral_Lp_lintegral_le (f := fun y τ ↦ ‖H (τ, y)‖ₑ)
        (hH.eNorm.comp_quasiMeasurePreserving
          (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving) hpR).trans_eq
      (lintegral_congr_ae <| hH.prodMk_left.mono fun _ hτ ↦
        (eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hτ).symm))

/-- Time-integrated Lagrangian deformation gradient $D X_w(t, y) = I_2 + \int_0^t G_w(\tau, y)$. -/
@[expose] def lagrangianDeformationGrad (G : ℝ → E₂ → Mat₂) (t : ℝ) (y : E₂) : Mat₂ :=
  1 + ∫ τ in Ioo 0 t, G τ y

lemma lagrangianDeformationGrad_def (G : ℝ → E₂ → Mat₂) (t : ℝ) (y : E₂) :
    lagrangianDeformationGrad G t y = 1 + ∫ τ in Ioo 0 t, G τ y := rfl

@[simp, grind =] lemma lagrangianDeformationGrad_zero (G : ℝ → E₂ → Mat₂) (y : E₂) :
    lagrangianDeformationGrad G 0 y = 1 := by simp [lagrangianDeformationGrad]

lemma lagrangianDeformationGrad_sub_one (G : ℝ → E₂ → Mat₂) (t : ℝ) (y : E₂) :
    lagrangianDeformationGrad G t y - 1 = ∫ τ in Ioo 0 t, G τ y := by
  simp [lagrangianDeformationGrad]

/-- Universal perturbation constant $C_k = \frac{4(\sqrt{2} + 2)^2}{(1 - k^2)^2} > 0$. -/
@[expose] def lagrangianFlowConst (k : ℝ) : ℝ := 4 * (Real.sqrt 2 + 2) ^ 2 / (1 - k ^ 2) ^ 2

lemma lagrangianFlowConst_def (k : ℝ) :
    lagrangianFlowConst k = 4 * (Real.sqrt 2 + 2) ^ 2 / (1 - k ^ 2) ^ 2 := rfl

/-- Positivity of `lagrangianFlowConst k` for `0 ≤ k < 1`. -/
theorem lagrangianFlowConst_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    0 < lagrangianFlowConst k := by
  rw [lagrangianFlowConst_def]; have : 0 < 1 - k ^ 2 := by nlinarith
  positivity

private lemma aestronglyMeasurable_inv_det {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M : α → Mat₂} (hM : AEStronglyMeasurable M μ) :
    AEStronglyMeasurable (fun y ↦ (Matrix.det (M y))⁻¹) μ :=
  ((Continuous.matrix_det continuous_id).comp_aestronglyMeasurable
    hM).aemeasurable.inv.aestronglyMeasurable

private lemma aestronglyMeasurable_inv_fin_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M : α → Mat₂} (hM : AEStronglyMeasurable M μ) : AEStronglyMeasurable (fun y ↦ (M y)⁻¹) μ := by
  rw [show (fun y ↦ (M y)⁻¹) = fun y ↦ (Matrix.det (M y))⁻¹ • adjugate2 (M y) from
    funext fun y ↦ inv_eq_inv_det_smul_adjugate2 (M y)]
  exact (aestronglyMeasurable_inv_det hM).smul
    (adjugate2LinearIsometryEquiv.continuous.comp_aestronglyMeasurable hM)

private lemma eLpNorm_le_const_mul_eLpNorm {α E₁ F₁ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {p : ℝ≥0∞} {c : ℝ}
    (hc : 0 ≤ c) {f : α → E₁} {g : α → F₁} (hf : AEStronglyMeasurable f μ)
    (hpt : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) : eLpNorm f p μ ≤ ENNReal.ofReal c * eLpNorm g p μ := by
  refine (eLpNorm_mono_ae (g := c • g) hf (hpt.mono fun x hx ↦ ?_)).trans ?_
  · change ‖f x‖ ≤ ‖c • g x‖; rwa [norm_smul, Real.norm_of_nonneg hc]
  · rw [← Real.eNorm_eq_ofReal hc]; exact eLpNorm_const_smul_le

private lemma lagrangianDeformationGrad_meas_and_ae_le {G : ℝ → E₂ → Mat₂} {k t : ℝ} (hk0 : 0 ≤ k)
    (hG_meas : AEStronglyMeasurable (Function.uncurry G) ((volume.restrict (Ioo 0 t)).prod volume))
    (hk : eLpNorm (fun y ↦ lagrangianDeformationGrad G t y - 1) ∞ volume ≤ ENNReal.ofReal k) :
    AEStronglyMeasurable (lagrangianDeformationGrad G t) volume ∧
      ∀ᵐ y ∂volume, frobeniusNorm (lagrangianDeformationGrad G t y - 1) ≤ k := by
  have hsub : AEStronglyMeasurable (fun y ↦ lagrangianDeformationGrad G t y - 1) volume := by
    have h := aestronglyMeasurable_integral_prod_left (H := Function.uncurry G) hG_meas
    dsimp only [Function.uncurry_apply_pair] at h
    rwa [show (fun y ↦ lagrangianDeformationGrad G t y - 1) = fun y ↦ ∫ τ in Ioo 0 t, G τ y from
      funext fun y ↦ lagrangianDeformationGrad_sub_one G t y]
  rw [eLpNorm_exponent_top hsub] at hk; refine ⟨?_, ?_⟩
  · rw [show lagrangianDeformationGrad G t = fun y ↦ (lagrangianDeformationGrad G t y - 1) + 1 from
      funext fun _ ↦ (sub_add_cancel _ _).symm]
    exact hsub.add aestronglyMeasurable_const
  · filter_upwards [ae_le_eLpNormEssSup
      (f := fun y ↦ lagrangianDeformationGrad G t y - 1) (μ := volume)] with y hy
    have hle := hy.trans hk; rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hk0] at hle

/-- **Single-flow $L^p(\mathbb{R}^2)$ (`1 ≤ p ≤ ∞`) pullback strain and divergence bounds.** -/
theorem eLpNorm_lagrangianFlow_pullback_sub_le {G_w : ℝ → E₂ → Mat₂} {Dz : E₂ → Mat₂}
    {k t : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hG_meas : AEStronglyMeasurable (Function.uncurry G_w)
      ((volume.restrict (Ioo 0 t)).prod volume)) (hDz_meas : AEStronglyMeasurable Dz volume)
    (hk_bound : eLpNorm (fun y ↦ lagrangianDeformationGrad G_w t y - 1) ∞ volume ≤
      ENNReal.ofReal k) :
    let DX := lagrangianDeformationGrad G_w t; let A := fun y ↦ (DX y)⁻¹
    eLpNorm (fun y ↦ adjugate2 (DX y) * pullbackSymmStrain (A y) (Dz y) -
        (1 / 2 : ℝ) • (Dz y + (Dz y)ᵀ)) p volume ≤ ENNReal.ofReal (lagrangianFlowConst k) *
      (∫⁻ τ in Ioo 0 t, eLpNorm (G_w τ) ∞ volume) * eLpNorm Dz p volume ∧
    eLpNorm (fun y ↦ pullbackDiv (A y) (Dz y) • adjugate2 (DX y) -
        (Matrix.trace (Dz y)) • (1 : Mat₂)) p volume ≤ ENNReal.ofReal (lagrangianFlowConst k) *
      (∫⁻ τ in Ioo 0 t, eLpNorm (G_w τ) ∞ volume) * eLpNorm Dz p volume := by
  intro DX A
  obtain ⟨hDX_meas, hae_k⟩ := lagrangianDeformationGrad_meas_and_ae_le hk0 hG_meas hk_bound
  have hA_meas : AEStronglyMeasurable A volume := aestronglyMeasurable_inv_fin_two hDX_meas
  let K_inv : ℝ := 2 * (Real.sqrt 2 + k) / (1 - k ^ 2)
  have h1k : 0 < 1 - k ^ 2 := by nlinarith
  have hK_inv_nn : 0 ≤ K_inv := by positivity
  have hae_A := hae_k.mono fun _ hy ↦ frobeniusNorm_inv_and_sub_one_le hy hk1
  have hA_sub_top : eLpNorm (fun y ↦ A y - 1) ∞ volume ≤
      ENNReal.ofReal K_inv * eLpNorm (fun y ↦ DX y - 1) ∞ volume :=
    eLpNorm_le_const_mul_eLpNorm hK_inv_nn (hA_meas.sub aestronglyMeasurable_const)
      (hae_A.mono fun _ hy ↦ hy.2)
  have hDX_mink : eLpNorm (fun y ↦ DX y - 1) ∞ volume ≤
      ∫⁻ τ in Ioo 0 t, eLpNorm (G_w τ) ∞ volume := by
    have h := eLpNorm_integral_prod_left_le (ν := volume.restrict (Ioo 0 t)) (μ := volume)
      (H := Function.uncurry G_w) le_top hG_meas
    dsimp only [Function.uncurry_apply_pair] at h
    rwa [show (fun y ↦ DX y - 1) = fun y ↦ ∫ τ in Ioo 0 t, G_w τ y from
      funext fun y ↦ lagrangianDeformationGrad_sub_one G_w t y]
  have hsum_top : eLpNorm (fun y ↦ DX y - 1) ∞ volume + eLpNorm (fun y ↦ A y - 1) ∞ volume ≤
      ENNReal.ofReal (1 + K_inv) * (∫⁻ τ in Ioo 0 t, eLpNorm (G_w τ) ∞ volume) := by
    refine (add_le_add_right hA_sub_top _).trans ?_
    rw [ENNReal.ofReal_add zero_le_one hK_inv_nn, ENNReal.ofReal_one, add_mul, one_mul]; gcongr
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hs2_le2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hC_bound : (Real.sqrt 2 + max K_inv 0) * (1 + K_inv) ≤ lagrangianFlowConst k := by
    rw [max_eq_left hK_inv_nn, lagrangianFlowConst_def]
    have hnum1 : Real.sqrt 2 + K_inv ≤ 2 * (Real.sqrt 2 + 2) / (1 - k ^ 2) := by
      dsimp [K_inv]; rw [le_div_iff₀ h1k, add_mul, div_mul_cancel₀ _ h1k.ne']
      nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (sq_nonneg k)]
    exact (mul_le_mul hnum1 (by linarith) (by positivity) (by positivity)).trans_eq
      (by field_simp [h1k.ne']; ring)
  have hfinish : ∀ {c : ℝ}, 0 ≤ c → c * (1 + K_inv) ≤ lagrangianFlowConst k →
      ENNReal.ofReal c *
        (eLpNorm (fun x ↦ DX x - 1) ∞ volume + eLpNorm (fun x ↦ A x - 1) ∞ volume) *
        eLpNorm Dz p volume ≤ ENNReal.ofReal (lagrangianFlowConst k) *
      (∫⁻ τ in Ioo 0 t, eLpNorm (G_w τ) ∞ volume) * eLpNorm Dz p volume := fun {c} hc hcle ↦ by
    refine (mul_le_mul_left (mul_le_mul_right hsum_top _) _).trans ?_
    rw [← mul_assoc (ENNReal.ofReal c), ← ENNReal.ofReal_mul hc]; gcongr
  exact ⟨(eLpNorm_adjugate2_mul_pullbackSymmStrain_sub_le hp hDX_meas hA_meas hDz_meas
      (hae_A.mono fun _ h ↦ h.1)).trans (hfinish (by positivity)
        ((mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hC_bound)),
    (eLpNorm_pullbackDiv_smul_adjugate2_sub_le hp hDX_meas hA_meas hDz_meas
      (hae_A.mono fun _ h ↦ h.1)).trans (hfinish (by positivity) hC_bound)⟩

/-- **Two-flow $L^p(\mathbb{R}^2)$ (`1 ≤ p ≤ ∞`) difference bounds for inverse metric, adjugate,
determinant, and reciprocal determinant** (for all `0 ≤ k < 1`, in particular `k < 1 / 2`). -/
theorem eLpNorm_lagrangianFlow_diff_le {G_u G_v : ℝ → E₂ → Mat₂} {k t : ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hk0 : 0 ≤ k) (hk1 : k < 1)
    (hGu_meas : AEStronglyMeasurable (Function.uncurry G_u)
      ((volume.restrict (Ioo 0 t)).prod volume))
    (hGv_meas : AEStronglyMeasurable (Function.uncurry G_v)
      ((volume.restrict (Ioo 0 t)).prod volume))
    (hGu_int : ∀ᵐ y ∂volume, ∀ i j, IntegrableOn (fun τ ↦ G_u τ y i j) (Ioo 0 t) volume)
    (hGv_int : ∀ᵐ y ∂volume, ∀ i j, IntegrableOn (fun τ ↦ G_v τ y i j) (Ioo 0 t) volume)
    (hku : eLpNorm (fun y ↦ lagrangianDeformationGrad G_u t y - 1) ∞ volume ≤ ENNReal.ofReal k)
    (hkv : eLpNorm (fun y ↦ lagrangianDeformationGrad G_v t y - 1) ∞ volume ≤ ENNReal.ofReal k) :
    let DX_u := lagrangianDeformationGrad G_u t; let DX_v := lagrangianDeformationGrad G_v t
    let R := ∫⁻ τ in Ioo 0 t, eLpNorm (fun y ↦ G_u τ y - G_v τ y) p volume
    eLpNorm (fun y ↦ (DX_u y)⁻¹ - (DX_v y)⁻¹) p volume ≤
      ENNReal.ofReal (lagrangianFlowConst k) * R ∧
    eLpNorm (fun y ↦ adjugate2 (DX_u y) - adjugate2 (DX_v y)) p volume ≤ R ∧
    eLpNorm (fun y ↦ Matrix.det (DX_u y) - Matrix.det (DX_v y)) p volume ≤
      ENNReal.ofReal (lagrangianFlowConst k) * R ∧
    eLpNorm (fun y ↦ (Matrix.det (DX_u y))⁻¹ - (Matrix.det (DX_v y))⁻¹) p volume ≤
      ENNReal.ofReal (lagrangianFlowConst k) * R := by
  intro DX_u DX_v R
  obtain ⟨hDX_u_meas, hae_ku⟩ := lagrangianDeformationGrad_meas_and_ae_le hk0 hGu_meas hku
  obtain ⟨hDX_v_meas, hae_kv⟩ := lagrangianDeformationGrad_meas_and_ae_le hk0 hGv_meas hkv
  let _ : ContinuousENorm Mat₂ := SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm
  have hmat_int : ∀ {F : ℝ → Mat₂}, (∀ i j, IntegrableOn (fun τ ↦ F τ i j) (Ioo 0 t) volume) →
      IntegrableOn F (Ioo 0 t) volume := fun {F} hF ↦ by
    rw [show F = ((fun τ ↦ F τ 0 0 • Matrix.single 0 0 (1 : ℝ)) +
          (fun τ ↦ F τ 0 1 • Matrix.single 0 1 (1 : ℝ))) +
        ((fun τ ↦ F τ 1 0 • Matrix.single 1 0 (1 : ℝ)) +
          (fun τ ↦ F τ 1 1 • Matrix.single 1 1 (1 : ℝ))) by
      ext τ i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]]
    exact (((hF 0 0).smul_const _).add ((hF 0 1).smul_const _)).add
      (((hF 1 0).smul_const _).add ((hF 1 1).smul_const _))
  have hdiff_ae : (fun y ↦ DX_u y - DX_v y) =ᵐ[volume]
      fun y ↦ ∫ τ in Ioo 0 t, (G_u τ y - G_v τ y) := by
    filter_upwards [hGu_int, hGv_int] with y hyu hyv
    dsimp only [DX_u, DX_v, lagrangianDeformationGrad]
    rw [add_sub_add_left_eq_sub, ← integral_sub (hmat_int hyu) (hmat_int hyv)]
  have hDX_mink : eLpNorm (fun y ↦ DX_u y - DX_v y) p volume ≤ R := by
    rw [eLpNorm_congr_ae hdiff_ae]
    have h := eLpNorm_integral_prod_left_le (ν := volume.restrict (Ioo 0 t)) (μ := volume)
      (H := Function.uncurry fun τ y ↦ G_u τ y - G_v τ y) hp (hGu_meas.sub hGv_meas)
    dsimp only [Function.uncurry_apply_pair] at h; exact h
  have hCk_pos : 0 ≤ lagrangianFlowConst k := (lagrangianFlowConst_pos hk0 hk1).le
  have h1k : 0 < 1 - k ^ 2 := by nlinarith
  have h1k_sq_le : (1 - k ^ 2) ^ 2 ≤ 1 := by nlinarith
  have hconst_det : Real.sqrt 2 + k ≤ lagrangianFlowConst k := by
    rw [lagrangianFlowConst_def, le_div_iff₀ (pow_pos h1k 2)]
    nlinarith [Real.sqrt_nonneg 2,
      mul_nonneg (by positivity : 0 ≤ Real.sqrt 2 + k) (sub_nonneg.mpr h1k_sq_le)]
  have hconst_inv_det : 4 * (Real.sqrt 2 + k) / (1 - k ^ 2) ^ 2 ≤ lagrangianFlowConst k :=
    div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 2]) (by positivity)
  have hconst_inv : 4 * (Real.sqrt 2 + k) ^ 2 / (1 - k ^ 2) ^ 2 ≤ lagrangianFlowConst k :=
    div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 2]) (by positivity)
  have hscale : ∀ {E : Type} [NormedAddCommGroup E] {f : E₂ → E}, AEStronglyMeasurable f volume →
      (∀ᵐ y ∂volume, ‖f y‖ ≤ lagrangianFlowConst k * ‖DX_u y - DX_v y‖) →
      eLpNorm f p volume ≤ ENNReal.ofReal (lagrangianFlowConst k) * R := fun hf_meas hpt ↦
    (eLpNorm_le_const_mul_eLpNorm hCk_pos hf_meas hpt).trans (mul_le_mul_right hDX_mink _)
  refine ⟨hscale ((aestronglyMeasurable_inv_fin_two hDX_u_meas).sub
      (aestronglyMeasurable_inv_fin_two hDX_v_meas)) ?_, ?_,
    hscale (((Continuous.matrix_det continuous_id).comp_aestronglyMeasurable hDX_u_meas).sub
      ((Continuous.matrix_det continuous_id).comp_aestronglyMeasurable hDX_v_meas)) ?_,
    hscale ((aestronglyMeasurable_inv_det hDX_u_meas).sub
      (aestronglyMeasurable_inv_det hDX_v_meas)) ?_⟩
  · filter_upwards [hae_ku, hae_kv] with y hyu hyv
    exact (lipschitz_det_inv_of_frobeniusNorm_sub_one_le hyu hyv hk1).2.2.trans
      (mul_le_mul_of_nonneg_right hconst_inv (frobeniusNorm_nonneg _))
  · exact (eLpNorm_mono_ae
      ((adjugate2LinearIsometryEquiv.continuous.comp_aestronglyMeasurable hDX_u_meas).sub
        (adjugate2LinearIsometryEquiv.continuous.comp_aestronglyMeasurable hDX_v_meas))
      (ae_of_all _ fun y ↦ (frobeniusNorm_adjugate2_sub (DX_u y) (DX_v y)).le)).trans hDX_mink
  · filter_upwards [hae_ku, hae_kv] with y hyu hyv; rw [Real.norm_eq_abs]
    exact (lipschitz_det_inv_of_frobeniusNorm_sub_one_le hyu hyv hk1).1.trans
      (mul_le_mul_of_nonneg_right hconst_det (frobeniusNorm_nonneg _))
  · filter_upwards [hae_ku, hae_kv] with y hyu hyv; rw [Real.norm_eq_abs]
    exact (lipschitz_det_inv_of_frobeniusNorm_sub_one_le hyu hyv hk1).2.1.trans
      (mul_le_mul_of_nonneg_right hconst_inv_det (frobeniusNorm_nonneg _))
end FlowPerturbation

/-! ### Section 4: standard Lean axioms Shear, Rotation, and Rank-Loss Sharpness Witnesses -/
section Witnesses
/-- Planar Couette shear matrix `![![1, γ], ![0, 1]]`. -/
@[expose] def planarShearMatrix (γ : ℝ) : Mat₂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => γ | 1, 0 => 0 | 1, 1 => 1

lemma planarShearMatrix_def (γ : ℝ) : planarShearMatrix γ = Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 | 0, 1 => γ | 1, 0 => 0 | 1, 1 => 1 := rfl

@[simp, grind =] lemma planarShearMatrix_apply (γ : ℝ) (i j : Fin 2) : planarShearMatrix γ i j =
    match i, j with | 0, 0 => 1 | 0, 1 => γ | 1, 0 => 0 | 1, 1 => 1 := rfl

/-- Volume-preserving planar shear witness (`det = 1`, exact Frobenius perturbation and inverse). -/
theorem planarShearMatrix_det_inv_and_frobeniusNorm (γ : ℝ) :
    Matrix.det (planarShearMatrix γ) = 1 ∧ frobeniusNorm (planarShearMatrix γ - 1) = |γ| ∧
      (planarShearMatrix γ)⁻¹ = planarShearMatrix (-γ) := by
  have hdet : Matrix.det (planarShearMatrix γ) = 1 := by simp [Matrix.det_fin_two]
  refine ⟨hdet, ?_, ?_⟩
  · rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq_fin_two]
    simp [Real.sqrt_sq_eq_abs]
  · rw [inv_eq_inv_det_smul_adjugate2, hdet, inv_one, one_smul]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Planar rigid rotation matrix `![![cos θ, -sin θ], ![sin θ, cos θ]]`. -/
@[expose] def planarRotationMatrix (θ : ℝ) : Mat₂ := Matrix.of fun i j ↦ match i, j with
  | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ

lemma planarRotationMatrix_def (θ : ℝ) : planarRotationMatrix θ = Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ := rfl

@[simp, grind =] lemma planarRotationMatrix_apply (θ : ℝ) (i j : Fin 2) :
    planarRotationMatrix θ i j = match i, j with
      | 0, 0 => Real.cos θ | 0, 1 => -Real.sin θ | 1, 0 => Real.sin θ | 1, 1 => Real.cos θ := rfl

/-- Volume-preserving planar rotation witness (`det = 1` and exact inverse). -/
theorem planarRotationMatrix_det_and_inv (θ : ℝ) : Matrix.det (planarRotationMatrix θ) = 1 ∧
    (planarRotationMatrix θ)⁻¹ = planarRotationMatrix (-θ) := by
  have hdet : Matrix.det (planarRotationMatrix θ) = 1 := by
    rw [Matrix.det_fin_two]; simp only [planarRotationMatrix_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  refine ⟨hdet, by rw [inv_eq_inv_det_smul_adjugate2, hdet, inv_one, one_smul]; ext i j
                   fin_cases i <;> fin_cases j <;> simp⟩

/-- Rank-one projection `![![0, 0], ![0, 1]]` witnessing rank loss at unit perturbation. -/
@[expose] def rankLossProjection2 : Mat₂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

lemma rankLossProjection2_def : rankLossProjection2 = Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := rfl

@[simp, grind =] lemma rankLossProjection2_apply (i j : Fin 2) : rankLossProjection2 i j =
    match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := rfl

/-- Sharpness counterexample at unit Frobenius perturbation (`‖P - 1‖_F = 1` and `det P = 0`). -/
theorem rankLossProjection2_frobeniusNorm_sub_one_and_det_eq_zero :
    frobeniusNorm (rankLossProjection2 - 1) = 1 ∧
      Matrix.det rankLossProjection2 = 0 ∧ ¬ IsUnit rankLossProjection2 := by
  have hdet : Matrix.det rankLossProjection2 = 0 := by simp [Matrix.det_fin_two]
  refine ⟨by rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), frobeniusNorm_sq_fin_two]; norm_num,
    hdet, by rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero⟩
end Witnesses
end TauCeti.PDE
end
