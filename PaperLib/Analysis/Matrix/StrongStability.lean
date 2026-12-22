/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Discrete-Time Matrix Strong Stability and Neumann Series

This module develops discrete-time $(\kappa, \gamma)$-strong stability for real square matrices
under the Euclidean $\ell^2$ operator norm (`Matrix.Norms.L2Operator`), together with the
corresponding exponential power decay and Neumann series invertibility of $I - A$, as well as
the general complex Neumann series for matrices with spectral radius strictly less than $1$ via
Gelfand's spectral radius formula.

## Main definitions

- `Matrix.IsStrongStable`: predicate asserting that `A : Matrix n n ℝ` satisfies `0 < κ`,
  `0 < γ ≤ 1`, and `A = H * J * H⁻¹` for an invertible matrix `H` and a matrix `J` with
  `‖J‖ ≤ 1 - γ` and `‖H‖ * ‖H⁻¹‖ ≤ κ`.

## Main results

- `Matrix.isStrongStable_def`, `Matrix.isStrongStable_iff`,
  `Matrix.isStrongStable_of_l2_opNorm_le`, `Matrix.IsStrongStable.mono`,
  `Matrix.IsStrongStable.pos_kappa`, `Matrix.IsStrongStable.pos_gamma`,
  `Matrix.IsStrongStable.gamma_le_one`, `Matrix.IsStrongStable.one_le_kappa`.
- `Matrix.IsStrongStable.l2_opNorm_pow_le`: exponential decay `‖A ^ k‖ ≤ κ * (1 - γ) ^ k`.
- `Matrix.IsStrongStable.l2_opNorm_one_sub_le`: resolvent-argument bound `‖1 - A‖ ≤ 2 * κ`.
- `Matrix.IsStrongStable.summable_pow`, `Matrix.IsStrongStable.isUnit_one_sub`,
  `Matrix.IsStrongStable.isUnit_det_one_sub`, `Matrix.IsStrongStable.tsum_pow_eq_inv_one_sub`:
  summability of the Neumann series and invertibility of `1 - A`.
- `Matrix.summable_pow_of_spectralRadius_lt_one`,
  `Matrix.isUnit_one_sub_of_spectralRadius_lt_one`,
  `Matrix.isUnit_det_one_sub_of_spectralRadius_lt_one`,
  `Matrix.tsum_pow_eq_inv_one_sub_of_spectralRadius_lt_one`: general complex Neumann series
  when `spectralRadius ℂ A < 1` via Gelfand's formula.
- `Matrix.finTwo_upperTriangular_isStrongStable`,
  `Matrix.finTwo_upperTriangular_isStrongStable_of_cond_eight`,
  `Matrix.not_isStrongStable_finTwo_four_quarter`,
  `Matrix.exists_not_l2_opNorm_pow_le_without_cond`: non-vacuity and sharpness witnesses on
  `Fin 2`.

## References

* Vijeth Hebbar, Cédric Langbort, *Revisiting Regret Benchmarks in Online Non-Stochastic
  Control*, arXiv:2504.16581 (2025) (source licensed under CC BY 4.0).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace Matrix

/-! ### Definition and Basic API for `(κ, γ)`-Strong Stability -/

section Definition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix `A` is `(κ, γ)`-strongly stable with respect to the Euclidean operator
norm if `0 < κ`, `0 < γ ≤ 1`, and `A = H * J * H⁻¹` for an invertible matrix `H` and a matrix `J`
satisfying `‖J‖ ≤ 1 - γ` and `‖H‖ * ‖H⁻¹‖ ≤ κ`. -/
@[expose] public def IsStrongStable (A : Matrix n n ℝ) (κ γ : ℝ) : Prop :=
  0 < κ ∧ 0 < γ ∧ γ ≤ 1 ∧
    ∃ H J : Matrix n n ℝ,
      IsUnit H.det ∧ A = H * J * H⁻¹ ∧ ‖J‖ ≤ 1 - γ ∧ ‖H‖ * ‖H⁻¹‖ ≤ κ

/-- Definitional characterization of `Matrix.IsStrongStable`. -/
public theorem isStrongStable_def (A : Matrix n n ℝ) (κ γ : ℝ) :
    IsStrongStable A κ γ ↔
      0 < κ ∧ 0 < γ ∧ γ ≤ 1 ∧
        ∃ H J : Matrix n n ℝ,
          IsUnit H.det ∧ A = H * J * H⁻¹ ∧ ‖J‖ ≤ 1 - γ ∧ ‖H‖ * ‖H⁻¹‖ ≤ κ :=
  Iff.rfl

/-- Characterization of `Matrix.IsStrongStable` in terms of the similarity matrix `H` alone. -/
public theorem isStrongStable_iff (A : Matrix n n ℝ) (κ γ : ℝ) :
    IsStrongStable A κ γ ↔
      0 < κ ∧ 0 < γ ∧ γ ≤ 1 ∧
        ∃ H : Matrix n n ℝ,
          IsUnit H.det ∧ ‖H⁻¹ * A * H‖ ≤ 1 - γ ∧ ‖H‖ * ‖H⁻¹‖ ≤ κ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hκ, hγ0, hγ1, H, J, hH, rfl, hJ, hcond⟩
    refine ⟨hκ, hγ0, hγ1, H, hH, ?_, hcond⟩
    have hconj : H⁻¹ * (H * J * H⁻¹) * H = J := by
      calc H⁻¹ * (H * J * H⁻¹) * H
          = (H⁻¹ * H) * J * (H⁻¹ * H) := by simp only [Matrix.mul_assoc]
        _ = 1 * J * 1 := by rw [Matrix.nonsing_inv_mul H hH]
        _ = J := by simp only [Matrix.one_mul, Matrix.mul_one]
    rwa [hconj]
  · rintro ⟨hκ, hγ0, hγ1, H, hH, hJ, hcond⟩
    refine ⟨hκ, hγ0, hγ1, H, H⁻¹ * A * H, hH, ?_, hJ, hcond⟩
    calc A
        = 1 * A * 1 := by simp only [Matrix.one_mul, Matrix.mul_one]
      _ = (H * H⁻¹) * A * (H * H⁻¹) := by rw [Matrix.mul_nonsing_inv H hH]
      _ = H * (H⁻¹ * A * H) * H⁻¹ := by simp only [Matrix.mul_assoc]

/-- Every strict Euclidean contraction `‖A‖ ≤ 1 - γ` with `0 < γ ≤ 1` is `(κ, γ)`-strongly
stable for any `κ ≥ 1`. -/
public theorem isStrongStable_of_l2_opNorm_le {A : Matrix n n ℝ} {κ γ : ℝ}
    (hκ : 1 ≤ κ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hA : ‖A‖ ≤ 1 - γ) :
    IsStrongStable A κ γ := by
  refine ⟨lt_of_lt_of_le zero_lt_one hκ, hγ0, hγ1, 1, A, by simp, by simp, hA, ?_⟩
  have hone : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  calc ‖(1 : Matrix n n ℝ)‖ * ‖(1 : Matrix n n ℝ)⁻¹‖
      = ‖(1 : Matrix n n ℝ)‖ * ‖(1 : Matrix n n ℝ)‖ := by simp
    _ ≤ 1 * 1 := mul_le_mul hone hone (norm_nonneg _) zero_le_one
    _ ≤ κ := by linarith

/-- Monotonicity of `(κ, γ)`-strong stability: enlarging `κ` and shrinking `γ ∈ (0, 1]`
preserves strong stability. -/
public theorem IsStrongStable.mono {A : Matrix n n ℝ} {κ κ' γ γ' : ℝ}
    (h : IsStrongStable A κ γ) (hκ : κ ≤ κ') (hγ0 : 0 < γ') (hγ : γ' ≤ γ) :
    IsStrongStable A κ' γ' := by
  obtain ⟨hκ0, _, hγ1, H, J, hH, hA, hJ, hcond⟩ := h
  exact ⟨lt_of_lt_of_le hκ0 hκ, hγ0, hγ.trans hγ1, H, J, hH, hA,
    hJ.trans (sub_le_sub_left hγ 1), hcond.trans hκ⟩

/-- Positivity of the condition-number parameter `κ`. -/
public theorem IsStrongStable.pos_kappa {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) : 0 < κ :=
  h.1

/-- Positivity of the decay-rate parameter `γ`. -/
public theorem IsStrongStable.pos_gamma {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) : 0 < γ :=
  h.2.1

/-- Upper bound `γ ≤ 1` on the decay-rate parameter. -/
public theorem IsStrongStable.gamma_le_one {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) : γ ≤ 1 :=
  h.2.2.1

/-- In nonempty dimension, any `(κ, γ)`-strongly stable matrix satisfies `1 ≤ κ`. -/
public theorem IsStrongStable.one_le_kappa [Nonempty n] {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) : 1 ≤ κ := by
  obtain ⟨_, _, _, H, _, hH, _, _, hcond⟩ := h
  have hone : (1 : ℝ) ≤ ‖(1 : Matrix n n ℝ)‖ := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact le_trans (by simp) (norm_le_pi_norm (fun _ : n ↦ (1 : ℝ)) (Classical.arbitrary n))
  calc (1 : ℝ)
      ≤ ‖(1 : Matrix n n ℝ)‖ := hone
    _ = ‖H * H⁻¹‖ := by rw [Matrix.mul_nonsing_inv H hH]
    _ ≤ ‖H‖ * ‖H⁻¹‖ := Matrix.l2_opNorm_mul H H⁻¹
    _ ≤ κ := hcond

end Definition

/-! ### Power Decay and Neumann Series for `(κ, γ)`-Strongly Stable Matrices -/

section StrongStabilityNeumann

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma conj_pow_eq {𝕜 : Type*} [Field 𝕜] (H J : Matrix n n 𝕜)
    (hH : IsUnit H.det) (k : ℕ) :
    (H * J * H⁻¹) ^ k = H * J ^ k * H⁻¹ := by
  induction k with
  | zero =>
    simp [Matrix.mul_nonsing_inv H hH]
  | succ k ih =>
    calc (H * J * H⁻¹) ^ (k + 1)
        = (H * J * H⁻¹) ^ k * (H * J * H⁻¹) := pow_succ _ k
      _ = (H * J ^ k * H⁻¹) * (H * J * H⁻¹) := by rw [ih]
      _ = H * J ^ k * (H⁻¹ * H) * J * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H * J ^ k * 1 * J * H⁻¹ := by rw [Matrix.nonsing_inv_mul H hH]
      _ = H * (J ^ k * J) * H⁻¹ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = H * J ^ (k + 1) * H⁻¹ := by rw [← pow_succ]

private lemma l2_opNorm_pow_le_pow {𝕜 : Type*} [RCLike 𝕜] (J : Matrix n n 𝕜) (k : ℕ) :
    ‖J ^ k‖ ≤ ‖J‖ ^ k := by
  induction k with
  | zero =>
    simpa using (Matrix.l2_opNorm_one_le : ‖(1 : Matrix n n 𝕜)‖ ≤ 1)
  | succ k ih =>
    calc ‖J ^ (k + 1)‖
        = ‖J ^ k * J‖ := by rw [pow_succ]
      _ ≤ ‖J ^ k‖ * ‖J‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖J‖ ^ k * ‖J‖ := mul_le_mul_of_nonneg_right ih (norm_nonneg J)
      _ = ‖J‖ ^ (k + 1) := by rw [← pow_succ]

/-- **Exponential norm decay**: for any `(κ, γ)`-strongly stable matrix `A` and every `k : ℕ`,
`‖A ^ k‖ ≤ κ * (1 - γ) ^ k`. -/
public theorem IsStrongStable.l2_opNorm_pow_le {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) (k : ℕ) :
    ‖A ^ k‖ ≤ κ * (1 - γ) ^ k := by
  obtain ⟨hκ, _, _, H, J, hH, rfl, hJ, hcond⟩ := h
  have hJpow : ‖J ^ k‖ ≤ (1 - γ) ^ k :=
    (l2_opNorm_pow_le_pow J k).trans (pow_le_pow_left₀ (norm_nonneg J) hJ k)
  calc ‖(H * J * H⁻¹) ^ k‖
      = ‖H * J ^ k * H⁻¹‖ := by rw [conj_pow_eq H J hH k]
    _ ≤ ‖H * J ^ k‖ * ‖H⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖H‖ * ‖J ^ k‖) * ‖H⁻¹‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul H (J ^ k)) (norm_nonneg _)
    _ = (‖H‖ * ‖H⁻¹‖) * ‖J ^ k‖ := by ring
    _ ≤ κ * (1 - γ) ^ k := mul_le_mul hcond hJpow (norm_nonneg _) hκ.le

/-- **Resolvent-argument norm bound**: if `A` is `(κ, γ)`-strongly stable, then
`‖1 - A‖ ≤ 2 * κ`. -/
public theorem IsStrongStable.l2_opNorm_one_sub_le {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) :
    ‖1 - A‖ ≤ 2 * κ := by
  have h0 : ‖(1 : Matrix n n ℝ)‖ ≤ κ := by
    simpa using h.l2_opNorm_pow_le 0
  have h1 : ‖A‖ ≤ κ * (1 - γ) := by
    simpa using h.l2_opNorm_pow_le 1
  have hle : κ * (1 - γ) ≤ κ :=
    mul_le_of_le_one_right h.pos_kappa.le (sub_le_self 1 h.pos_gamma.le)
  have htri : ‖(1 : Matrix n n ℝ) - A‖ ≤ ‖(1 : Matrix n n ℝ)‖ + ‖A‖ := norm_sub_le _ _
  linarith

/-- If `A` is `(κ, γ)`-strongly stable, then its power series `∑' k, A ^ k` is summable. -/
public theorem IsStrongStable.summable_pow {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) :
    Summable (fun k : ℕ ↦ A ^ k) := by
  have hgeom : Summable (fun k : ℕ ↦ κ * (1 - γ) ^ k) :=
    (summable_geometric_of_lt_one (sub_nonneg.mpr h.gamma_le_one)
      (sub_lt_self 1 h.pos_gamma)).mul_left κ
  exact hgeom.of_norm_bounded h.l2_opNorm_pow_le

/-- If `A` is `(κ, γ)`-strongly stable, then `1 - A` is invertible in `Matrix n n ℝ`. -/
public theorem IsStrongStable.isUnit_one_sub {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) :
    IsUnit (1 - A) :=
  ⟨⟨1 - A, ∑' k : ℕ, A ^ k,
    h.summable_pow.one_sub_mul_tsum_pow, h.summable_pow.tsum_pow_mul_one_sub⟩, rfl⟩

/-- If `A` is `(κ, γ)`-strongly stable, then `(1 - A).det` is a unit in `ℝ`. -/
public theorem IsStrongStable.isUnit_det_one_sub {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) :
    IsUnit (1 - A).det :=
  Matrix.isUnit_det_of_right_inverse h.summable_pow.one_sub_mul_tsum_pow

/-- **Neumann series identity**: if `A` is `(κ, γ)`-strongly stable, then
`∑' k : ℕ, A ^ k = (1 - A)⁻¹`. -/
public theorem IsStrongStable.tsum_pow_eq_inv_one_sub {A : Matrix n n ℝ} {κ γ : ℝ}
    (h : IsStrongStable A κ γ) :
    ∑' k : ℕ, A ^ k = (1 - A)⁻¹ :=
  (Matrix.inv_eq_right_inv h.summable_pow.one_sub_mul_tsum_pow).symm

end StrongStabilityNeumann

/-! ### Complex Neumann Series via Gelfand's Formula -/

section SpectralRadiusNeumann

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Summability of complex matrix powers via Gelfand's formula**: if `A : Matrix n n ℂ` has
`spectralRadius ℂ A < 1`, then `fun k : ℕ ↦ A ^ k` is summable. -/
public theorem summable_pow_of_spectralRadius_lt_one (A : Matrix n n ℂ)
    (hρ : spectralRadius ℂ A < 1) :
    Summable (fun k : ℕ ↦ A ^ k) := by
  have hreal : (spectralRadius ℂ A).toReal < 1 :=
    (ENNReal.toReal_lt_toReal (ne_top_of_lt hρ) ENNReal.one_ne_top).mpr (by simpa using hρ)
  set r : ℝ := ((spectralRadius ℂ A).toReal + 1) / 2
  have hr_gt : (spectralRadius ℂ A).toReal < r := by
    dsimp [r]
    linarith
  have hr0 : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr_gt
  have hr1 : r < 1 := by
    dsimp [r]
    linarith
  have hgelf : gelfandRadius A < r := by
    have heq : spectralRadius ℂ A = ENNReal.ofReal (gelfandRadius A) :=
      spectrum.spectralRadius_eq_gelfandRadius A
    have htoReal : gelfandRadius A = (spectralRadius ℂ A).toReal := by
      rw [heq, ENNReal.toReal_ofReal (gelfandRadius_nonneg A)]
    exact htoReal ▸ hr_gt
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt A hgelf
  have hgeom : Summable (fun k : ℕ ↦ C * r ^ k) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left C
  exact hgeom.of_norm_bounded hC

/-- If `A : Matrix n n ℂ` has `spectralRadius ℂ A < 1`, then `1 - A` is invertible. -/
public theorem isUnit_one_sub_of_spectralRadius_lt_one (A : Matrix n n ℂ)
    (hρ : spectralRadius ℂ A < 1) :
    IsUnit (1 - A) :=
  have hsum := summable_pow_of_spectralRadius_lt_one A hρ
  ⟨⟨1 - A, ∑' k : ℕ, A ^ k, hsum.one_sub_mul_tsum_pow, hsum.tsum_pow_mul_one_sub⟩, rfl⟩

/-- If `A : Matrix n n ℂ` has `spectralRadius ℂ A < 1`, then `(1 - A).det` is a unit in `ℂ`. -/
theorem isUnit_det_one_sub_of_spectralRadius_lt_one (A : Matrix n n ℂ)
    (hρ : spectralRadius ℂ A < 1) :
    IsUnit (1 - A).det :=
  Matrix.isUnit_det_of_right_inverse
    (summable_pow_of_spectralRadius_lt_one A hρ).one_sub_mul_tsum_pow

/-- **Complex Neumann series identity**: if `A : Matrix n n ℂ` has `spectralRadius ℂ A < 1`,
then `∑' k : ℕ, A ^ k = (1 - A)⁻¹`. -/
theorem tsum_pow_eq_inv_one_sub_of_spectralRadius_lt_one (A : Matrix n n ℂ)
    (hρ : spectralRadius ℂ A < 1) :
    ∑' k : ℕ, A ^ k = (1 - A)⁻¹ :=
  (Matrix.inv_eq_right_inv
    (summable_pow_of_spectralRadius_lt_one A hρ).one_sub_mul_tsum_pow).symm

end SpectralRadiusNeumann

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma l2_opNorm_finTwo_le {J : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hquad : ∀ x₀ x₁ : ℝ,
      (J 0 0 * x₀ + J 0 1 * x₁) ^ 2 + (J 1 0 * x₀ + J 1 1 * x₁) ^ 2 ≤
        c ^ 2 * (x₀ ^ 2 + x₁ ^ 2)) :
    ‖J‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg x))).mp ?_
  have hx : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  have hJx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J x‖ ^ 2 =
      (J 0 0 * x.ofLp 0 + J 0 1 * x.ofLp 1) ^ 2 +
        (J 1 0 * x.ofLp 0 + J 1 1 * x.ofLp 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two,
      Matrix.row_apply, Real.norm_eq_abs, sq_abs]
  rw [hJx, mul_pow, hx]
  exact hquad (x.ofLp 0) (x.ofLp 1)

private lemma l2_opNorm_finTwo_upper_half_half :
    ‖!![(1 / 2 : ℝ), 1 / 2; 0, 1 / 2]‖ ≤ 1 - (1 / 6 : ℝ) := by
  refine l2_opNorm_finTwo_le (by norm_num) fun x₀ x₁ ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : 0 ≤ (4 * x₀ - 9 / 4 * x₁) ^ 2 + 31 / 16 * x₁ ^ 2 := by positivity
  linarith

private lemma l2_opNorm_finTwo_upper_half_quarter :
    ‖!![(1 / 2 : ℝ), 1 / 4; 0, 1 / 2]‖ ≤ 1 - (1 / 4 : ℝ) := by
  refine l2_opNorm_finTwo_le (by norm_num) fun x₀ x₁ ↦ ?_
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq : 0 ≤ 4 * x₀ ^ 2 + (x₀ - 2 * x₁) ^ 2 := by positivity
  linarith

/-- Non-vacuity witness: the non-contractive upper-triangular matrix
`A = !![(1 / 2 : ℝ), 2; 0, 1 / 2]` (which satisfies `‖A‖ ≥ 2 > 1`) is `(4, 1 / 6)`-strongly
stable via `H = Matrix.diagonal ![4, (1 : ℝ)]` and `J = !![(1 / 2 : ℝ), 1 / 2; 0, 1 / 2]`. -/
theorem finTwo_upperTriangular_isStrongStable :
    IsStrongStable !![(1 / 2 : ℝ), 2; 0, 1 / 2] 4 (1 / 6) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, (1 : ℝ)]
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 0, 1 / 2]
  have hHdet : IsUnit H.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [H]
  have hHinv : H⁻¹ = Matrix.diagonal ![1 / 4, (1 : ℝ)] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hconj : !![(1 / 2 : ℝ), 2; 0, 1 / 2] = H * J * H⁻¹ := by
    rw [hHinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, J, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hHnorm : ‖H‖ ≤ 4 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num
  have hHinv_norm : ‖H⁻¹‖ ≤ 1 := by
    rw [hHinv, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num
  have hcond : ‖H‖ * ‖H⁻¹‖ ≤ 4 := by
    calc ‖H‖ * ‖H⁻¹‖
        ≤ 4 * 1 := mul_le_mul hHnorm hHinv_norm (norm_nonneg _) (by norm_num)
      _ = 4 := by ring
  exact ⟨by norm_num, by norm_num, by norm_num, H, J, hHdet, hconj,
    l2_opNorm_finTwo_upper_half_half, hcond⟩

/-- Enlarging the condition-number bound from `κ = 4` to `κ = 8` via
`H = Matrix.diagonal ![8, (1 : ℝ)]` yields `(8, 1 / 4)`-strong stability for
`A = !![(1 / 2 : ℝ), 2; 0, 1 / 2]`. -/
theorem finTwo_upperTriangular_isStrongStable_of_cond_eight :
    IsStrongStable !![(1 / 2 : ℝ), 2; 0, 1 / 2] 8 (1 / 4) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![8, (1 : ℝ)]
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 4; 0, 1 / 2]
  have hHdet : IsUnit H.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [H]
  have hHinv : H⁻¹ = Matrix.diagonal ![1 / 8, (1 : ℝ)] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hconj : !![(1 / 2 : ℝ), 2; 0, 1 / 2] = H * J * H⁻¹ := by
    rw [hHinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H, J, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hHnorm : ‖H‖ ≤ 8 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num
  have hHinv_norm : ‖H⁻¹‖ ≤ 1 := by
    rw [hHinv, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i <;> norm_num
  have hcond : ‖H‖ * ‖H⁻¹‖ ≤ 8 := by
    calc ‖H‖ * ‖H⁻¹‖
        ≤ 8 * 1 := mul_le_mul hHnorm hHinv_norm (norm_nonneg _) (by norm_num)
      _ = 8 := by ring
  exact ⟨by norm_num, by norm_num, by norm_num, H, J, hHdet, hconj,
    l2_opNorm_finTwo_upper_half_quarter, hcond⟩

private lemma quadratic_nonneg_imp_det_nonneg {α β δ : ℝ}
    (h : ∀ x₀ x₁ : ℝ, 0 ≤ α * x₀ ^ 2 + 2 * β * x₀ * x₁ + δ * x₁ ^ 2) :
    0 ≤ α * δ - β ^ 2 := by
  have hα : 0 ≤ α := by simpa using h 1 0
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hβ : β = 0 := by
      by_contra hne
      have htest := h (-(δ + 1) / (2 * β)) 1
      have hid : 0 * (-(δ + 1) / (2 * β)) ^ 2 +
          2 * β * (-(δ + 1) / (2 * β)) * 1 + δ * 1 ^ 2 = -1 := by
        field_simp [hne]
        ring
      linarith
    simp [hβ]
  · have htest := h (-β) α
    have hid : α * (-β) ^ 2 + 2 * β * (-β) * α + δ * α ^ 2 = α * (α * δ - β ^ 2) := by ring
    rw [hid] at htest
    exact nonneg_of_mul_nonneg_right htest hα_pos

/-- Sharpness of the parameter pair: `A = !![(1 / 2 : ℝ), 2; 0, 1 / 2]` is not
`(4, 1 / 4)`-strongly stable, because any similarity `H⁻¹ * A * H` with `‖H‖ * ‖H⁻¹‖ ≤ 4`
has operator norm at least `(1 + √5) / 4 > 3 / 4`. -/
theorem not_isStrongStable_finTwo_four_quarter :
    ¬ IsStrongStable !![(1 / 2 : ℝ), 2; 0, 1 / 2] 4 (1 / 4) := by
  rintro ⟨_, _, _, H, J, hH, hA, hJ, hcond⟩
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 2; 0, 1 / 2]
  change A = H * J * H⁻¹ at hA
  let N : Matrix (Fin 2) (Fin 2) ℝ := A - (1 / 2 : ℝ) • 1
  let M : Matrix (Fin 2) (Fin 2) ℝ := J - (1 / 2 : ℝ) • 1
  have hNM : N = H * M * H⁻¹ := by
    calc N
        = H * J * H⁻¹ - (1 / 2 : ℝ) • (H * 1 * H⁻¹) := by
          simp [N, ← hA, Matrix.mul_nonsing_inv H hH]
      _ = H * (J - (1 / 2 : ℝ) • 1) * H⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = H * M * H⁻¹ := rfl
  have hN2 : N ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, A, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hM2 : M ^ 2 = 0 := by
    have hconj : N ^ 2 = H * M ^ 2 * H⁻¹ := by
      rw [hNM]
      exact conj_pow_eq H M hH 2
    rw [hN2] at hconj
    calc M ^ 2
        = (H⁻¹ * H) * M ^ 2 * (H⁻¹ * H) := by
          rw [Matrix.nonsing_inv_mul H hH, Matrix.one_mul, Matrix.mul_one]
      _ = H⁻¹ * (H * M ^ 2 * H⁻¹) * H := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * 0 * H := by rw [← hconj]
      _ = 0 := by simp
  have hM_norm : (1 / 2 : ℝ) ≤ ‖M‖ := by
    have hN_ge : (2 : ℝ) ≤ ‖N‖ := by
      have h01 : N 0 1 = 2 := by simp [N, A]
      simpa [h01] using Matrix.norm_apply_le_l2_opNorm N 0 1
    have hN_le : ‖N‖ ≤ 4 * ‖M‖ := by
      calc ‖N‖
          = ‖H * M * H⁻¹‖ := by rw [hNM]
        _ ≤ ‖H * M‖ * ‖H⁻¹‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖H‖ * ‖M‖) * ‖H⁻¹‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul H M) (norm_nonneg _)
        _ = (‖H‖ * ‖H⁻¹‖) * ‖M‖ := by ring
        _ ≤ 4 * ‖M‖ := mul_le_mul_of_nonneg_right hcond (norm_nonneg _)
    linarith
  set a : ℝ := M 0 0
  set b : ℝ := M 0 1
  set c : ℝ := M 1 0
  set d : ℝ := M 1 1
  have hM_frob : (1 / 4 : ℝ) ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    have hle : ‖M‖ ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      refine l2_opNorm_finTwo_le (Real.sqrt_nonneg _) fun x₀ x₁ ↦ ?_
      rw [Real.sq_sqrt (by positivity)]
      have hcs0 : (a * x₀ + b * x₁) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x₀ ^ 2 + x₁ ^ 2) := by
        nlinarith [sq_nonneg (a * x₁ - b * x₀)]
      have hcs1 : (c * x₀ + d * x₁) ^ 2 ≤ (c ^ 2 + d ^ 2) * (x₀ ^ 2 + x₁ ^ 2) := by
        nlinarith [sq_nonneg (c * x₁ - d * x₀)]
      linarith
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (hM_norm.trans hle) 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hm00 : a ^ 2 + b * c = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) hM2
    simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, a, b, c] using h
  have hm01 : b * (a + d) = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 1) hM2
    have h' : a * b + b * d = 0 := by
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, a, b, d] using h
    linarith
  have hm10 : c * (a + d) = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 1 0) hM2
    have h' : c * a + d * c = 0 := by
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, a, c, d] using h
    linarith
  have hm11 : d ^ 2 + b * c = 0 := by
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 1 1) hM2
    have h' : c * b + d * d = 0 := by
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two, b, c, d] using h
    linarith
  have had : d = -a := by
    by_cases hsum : a + d = 0
    · linarith
    · have hb0 : b = 0 := (mul_eq_zero.mp hm01).resolve_right hsum
      have hc0 : c = 0 := (mul_eq_zero.mp hm10).resolve_right hsum
      simp [hb0, hc0] at hm00 hm11
      linarith
  have hJ_quad : ∀ x₀ x₁ : ℝ,
      0 ≤ (9 / 16 - ((1 / 2 + a) ^ 2 + c ^ 2)) * x₀ ^ 2 +
        2 * (-((1 / 2 + a) * b + c * (1 / 2 - a))) * x₀ * x₁ +
        (9 / 16 - (b ^ 2 + (1 / 2 - a) ^ 2)) * x₁ ^ 2 := by
    intro x₀ x₁
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]
    have hJx : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J x‖ ≤ ‖J‖ * ‖x‖ :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ) J).le_opNorm x
    have hJx' : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J x‖ ≤ (3 / 4 : ℝ) * ‖x‖ :=
      hJx.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
    have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J x‖ ^ 2 ≤ ((3 / 4 : ℝ) * ‖x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hJx' 2
    have hx2 : ‖x‖ ^ 2 = x₀ ^ 2 + x₁ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x, Real.norm_eq_abs, sq_abs]
    have hJ00 : J 0 0 = 1 / 2 + a := by simp [a, M]
    have hJ01 : J 0 1 = b := by simp [b, M]
    have hJ10 : J 1 0 = c := by simp [c, M]
    have hJ11 : J 1 1 = 1 / 2 - a := by
      have hd : M 1 1 = -a := had
      simp [M] at hd ⊢
      linarith
    have hJx2 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J x‖ ^ 2 =
        ((1 / 2 + a) * x₀ + b * x₁) ^ 2 + (c * x₀ + (1 / 2 - a) * x₁) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_two,
        Matrix.row_apply, Real.norm_eq_abs, sq_abs]
      simp [x, hJ00, hJ01, hJ10, hJ11]
    rw [hJx2, mul_pow, hx2] at hsq
    linarith
  have hdet := quadratic_nonneg_imp_det_nonneg hJ_quad
  have hident :
      (9 / 16 - ((1 / 2 + a) ^ 2 + c ^ 2)) * (9 / 16 - (b ^ 2 + (1 / 2 - a) ^ 2)) -
        (-((1 / 2 + a) * b + c * (1 / 2 - a))) ^ 2 =
      25 / 256 - (9 / 16) * (2 * a ^ 2 + b ^ 2 + c ^ 2) +
        (b * c + a ^ 2) * (b * c + a ^ 2 - 1 / 2) := by
    ring
  rw [hident, show b * c + a ^ 2 = 0 by linarith] at hdet
  have hfrob' : (1 / 4 : ℝ) ≤ 2 * a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [had] at hM_frob
    linarith
  linarith

/-- Condition-number sharpness witness: `A = !![(1 / 2 : ℝ), 2; 0, 1 / 2]` admits a
similarity `A = H * J * H⁻¹` with `‖J‖ ≤ 1 - 1 / 4`, yet fails the unconditioned contraction
bound `‖A ^ 1‖ ≤ (1 - 1 / 4) ^ 1`. -/
theorem exists_not_l2_opNorm_pow_le_without_cond :
    ∃ A H J : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit H.det ∧ A = H * J * H⁻¹ ∧ ‖J‖ ≤ 1 - (1 / 4 : ℝ) ∧
        ¬ (‖A ^ 1‖ ≤ (1 - (1 / 4 : ℝ)) ^ 1) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 2; 0, 1 / 2]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![8, (1 : ℝ)]
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 4; 0, 1 / 2]
  have hHdet : IsUnit H.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num [H]
  have hHinv : H⁻¹ = Matrix.diagonal ![1 / 8, (1 : ℝ)] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H]
  have hconj : A = H * J * H⁻¹ := by
    rw [hHinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, H, J, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨A, H, J, hHdet, hconj, l2_opNorm_finTwo_upper_half_quarter, ?_⟩
  have h2 : (2 : ℝ) ≤ ‖A‖ := by
    simpa [A] using Matrix.norm_apply_le_l2_opNorm A 0 1
  rw [pow_one, pow_one]
  linarith

end Witnesses

end Matrix
