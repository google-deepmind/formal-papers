module

public import PaperLib.NumericalAnalysis.FloatingPoint.BlockedDot
public import PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant
public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Tactic.Positivity

/-!
# Higham's $\widetilde{\gamma}_n$ Constants, Spectral Matrix-Multiplication Bounds, and FP8 Formats

This module extends `PaperLib.NumericalAnalysis.FloatingPoint.BlockedDot`,
`PaperLib.NumericalAnalysis.FloatingPoint.ErrorConstant`, and
`PaperLib.NumericalAnalysis.FloatingPoint.MatrixError` with Higham's scaled rounding-error
constants, Euclidean spectral-norm forward error bounds for matrix multiplication, and 8-bit FP8
low-precision format constants:

1. **Higham's scaled $\widetilde{\gamma}_n$ constant** (`highamTildeGamma`): bridge to `gammaReal`
   and `gammaConst` (`highamTildeGamma_eq_gammaReal`, `highamTildeGamma_one`), positivity,
   monotonicity in the constant factor and dimension, first-order lower bound, scaling absorption
   $c\,\gamma_n(u) \le \widetilde{\gamma}_n^{(c)}(u)$ for $c \ge 1$
   (`mul_gammaConst_le_highamTildeGamma`), and sign-flip breakdown above the pole $c n u = 1$
   (`highamTildeGamma_neg_of_gt_one`).
2. **Forward error bounds for `flMatMul` via `gammaConst` and `highamTildeGamma`**: entrywise
   matrix multiplication (`entryAbs_mul_sub_flMatMul_le_gammaConst`), squared and unsquared
   Frobenius trace-norm bounds (`trace_transpose_mul_sub_flMatMul_le_gammaConst_sq`,
   `sqrt_trace_sub_flMatMul_le_gammaConst`), and Euclidean `Matrix.Norms.L2Operator` spectral-norm
   bounds (`l2_opNorm_sub_flMatMul_le_gammaConst_frobenius`,
   `l2_opNorm_sub_flMatMul_le_gammaConst_opNorm`,
   `l2_opNorm_sub_flMatMul_le_gammaConst_of_orthonormal`,
   `l2_opNorm_sub_flMatMul_le_gammaConst_of_orthonormal_card_one`,
   `l2_opNorm_sub_flMatMul_le_highamTildeGamma_of_orthonormal`).
3. **FP8 low-precision constants, precision hierarchy, and `Fin 2` witness**: significand
   precisions, unit roundoffs, and machine epsilons for FP8 E4M3 ($p = 4$) and FP8 E5M2 ($p = 3$),
   strict antitonicity of `unitRoundoff` (`unitRoundoff_strictAnti`) and strict ordering from
   `binary64` through `binary32`, `binary16`, `fp8E4M3`, and `fp8E5M2`.

## Main declarations

- `FloatingPoint.highamTildeGamma`, `FloatingPoint.highamTildeGamma_eq_gammaReal`,
  `FloatingPoint.highamTildeGamma_one`, `FloatingPoint.highamTildeGamma_nonneg`,
  `FloatingPoint.highamTildeGamma_pos`, `FloatingPoint.highamTildeGamma_mono_const`,
  `FloatingPoint.highamTildeGamma_mono_nat`, `FloatingPoint.mul_le_highamTildeGamma`,
  `FloatingPoint.mul_gammaConst_le_highamTildeGamma`,
  `FloatingPoint.highamTildeGamma_neg_of_gt_one`.
- `FloatingPoint.entryAbs_mul_sub_flMatMul_le_gammaConst`,
  `FloatingPoint.trace_transpose_mul_sub_flMatMul_le_gammaConst_sq`,
  `FloatingPoint.sqrt_trace_sub_flMatMul_le_gammaConst`,
  `FloatingPoint.l2_opNorm_sub_flMatMul_le_gammaConst_frobenius`,
  `FloatingPoint.l2_opNorm_sub_flMatMul_le_gammaConst_opNorm`,
  `FloatingPoint.l2_opNorm_sub_flMatMul_le_gammaConst_of_orthonormal`,
  `FloatingPoint.l2_opNorm_sub_flMatMul_le_gammaConst_of_orthonormal_card_one`,
  `FloatingPoint.l2_opNorm_sub_flMatMul_le_highamTildeGamma_of_orthonormal`.
- `FloatingPoint.unitRoundoff_strictAnti`, `FloatingPoint.fp8E4M3Precision`,
  `FloatingPoint.fp8E4M3UnitRoundoff`, `FloatingPoint.fp8E4M3MachineEps`,
  `FloatingPoint.fp8E5M2Precision`, `FloatingPoint.fp8E5M2UnitRoundoff`,
  `FloatingPoint.fp8E5M2MachineEps`, `FloatingPoint.binary64UnitRoundoff_lt_binary32UnitRoundoff`,
  `FloatingPoint.binary32UnitRoundoff_lt_binary16UnitRoundoff`,
  `FloatingPoint.binary16UnitRoundoff_lt_fp8E4M3UnitRoundoff`,
  `FloatingPoint.fp8E4M3UnitRoundoff_lt_fp8E5M2UnitRoundoff`.

## References

* Erin Carson, Ieva Daužickaitė, *Single-pass Nyström approximation in mixed precision*,
  arXiv:2205.13355 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace FloatingPoint

/-! ### Higham's scaled $\widetilde{\gamma}_n$ rounding-error constant -/

section HighamTildeGamma

/-- Higham's scaled rounding-error constant `γ̃_n^(c)(u) = c * n * u / (1 - c * n * u)`. -/
@[expose] noncomputable def highamTildeGamma (c : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  gammaReal (c * (n : ℝ)) u

/-- Definitional expansion of `FloatingPoint.highamTildeGamma`. -/
theorem highamTildeGamma_def (c : ℝ) (n : ℕ) (u : ℝ) :
    highamTildeGamma c n u = c * (n : ℝ) * u / (1 - c * (n : ℝ) * u) := by rfl

/-- `highamTildeGamma c n u` agrees with `gammaReal (c * (n : ℝ)) u`. -/
theorem highamTildeGamma_eq_gammaReal (c : ℝ) (n : ℕ) (u : ℝ) :
    highamTildeGamma c n u = gammaReal (c * (n : ℝ)) u := by rfl

@[simp, grind =] theorem highamTildeGamma_one (n : ℕ) (u : ℝ) :
    highamTildeGamma 1 n u = gammaConst n u := by
  simp [highamTildeGamma_def, gammaConst_def]

@[simp, grind =] theorem highamTildeGamma_zero_left (n : ℕ) (u : ℝ) :
    highamTildeGamma 0 n u = 0 := by
  simp [highamTildeGamma_def]

@[simp, grind =] theorem highamTildeGamma_zero_mid (c : ℝ) (u : ℝ) :
    highamTildeGamma c 0 u = 0 := by
  simp [highamTildeGamma_def]

@[simp, grind =] theorem highamTildeGamma_zero_right (c : ℝ) (n : ℕ) :
    highamTildeGamma c n 0 = 0 := by
  simp [highamTildeGamma_def]

/-- `highamTildeGamma c n u` is nonnegative when `0 ≤ c`, `0 ≤ u`, and `c * (n : ℝ) * u < 1`. -/
theorem highamTildeGamma_nonneg {c : ℝ} {n : ℕ} {u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hcnu : c * (n : ℝ) * u < 1) : 0 ≤ highamTildeGamma c n u := by
  rw [highamTildeGamma_eq_gammaReal]
  exact gammaReal_nonneg (mul_nonneg hc (Nat.cast_nonneg n)) hu hcnu

/-- `highamTildeGamma c n u` is strictly positive when `0 < c`, `1 ≤ n`, `0 < u`, and
`c * (n : ℝ) * u < 1`. -/
theorem highamTildeGamma_pos {c : ℝ} {n : ℕ} {u : ℝ} (hc : 0 < c) (hn : 1 ≤ n) (hu : 0 < u)
    (hcnu : c * (n : ℝ) * u < 1) : 0 < highamTildeGamma c n u := by
  rw [highamTildeGamma_eq_gammaReal]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact gammaReal_pos (mul_pos hc hn_pos) hu hcnu

/-- `highamTildeGamma c n u` is monotone in the constant factor `c ≥ 0` when `0 ≤ u` and
`c₂ * (n : ℝ) * u < 1`. -/
theorem highamTildeGamma_mono_const {c₁ c₂ : ℝ} {n : ℕ} {u : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂)
    (hu : 0 ≤ u) (hc₂nu : c₂ * (n : ℝ) * u < 1) :
    highamTildeGamma c₁ n u ≤ highamTildeGamma c₂ n u := by
  rw [highamTildeGamma_eq_gammaReal, highamTildeGamma_eq_gammaReal]
  exact gammaReal_mono_left (mul_nonneg hc₁ (Nat.cast_nonneg n))
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)) hu hc₂nu

/-- `highamTildeGamma c n u` is monotone in `n : ℕ` when `0 ≤ c`, `0 ≤ u`, and
`c * (n : ℝ) * u < 1`. -/
theorem highamTildeGamma_mono_nat {c : ℝ} {m n : ℕ} (hmn : m ≤ n) {u : ℝ} (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hcnu : c * (n : ℝ) * u < 1) :
    highamTildeGamma c m u ≤ highamTildeGamma c n u := by
  rw [highamTildeGamma_eq_gammaReal, highamTildeGamma_eq_gammaReal]
  exact gammaReal_mono_left (mul_nonneg hc (Nat.cast_nonneg m))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hc) hu hcnu

/-- First-order lower bound `c * (n : ℝ) * u ≤ highamTildeGamma c n u` when `0 ≤ c`, `0 ≤ u`, and
`c * (n : ℝ) * u < 1`. -/
theorem mul_le_highamTildeGamma {c : ℝ} {n : ℕ} {u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hcnu : c * (n : ℝ) * u < 1) : c * (n : ℝ) * u ≤ highamTildeGamma c n u := by
  rw [highamTildeGamma_eq_gammaReal]
  exact mul_le_gammaReal (mul_nonneg hc (Nat.cast_nonneg n)) hu hcnu

/-- Absorbing a constant factor `c ≥ 1` into `highamTildeGamma`: when `1 ≤ c`, `0 ≤ u`, and
`c * (n : ℝ) * u < 1`, `c * gammaConst n u ≤ highamTildeGamma c n u`. -/
theorem mul_gammaConst_le_highamTildeGamma {c : ℝ} {n : ℕ} {u : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u)
    (hcnu : c * (n : ℝ) * u < 1) : c * gammaConst n u ≤ highamTildeGamma c n u := by
  rw [gammaConst_def, highamTildeGamma_def]
  have hnu_nn : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu
  have hcnu_nn : 0 ≤ c * (n : ℝ) * u := mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n)) hu
  have hnu_le : (n : ℝ) * u ≤ c * (n : ℝ) * u := by
    calc (n : ℝ) * u = 1 * ((n : ℝ) * u) := (one_mul _).symm
      _ ≤ c * ((n : ℝ) * u) := mul_le_mul_of_nonneg_right hc hnu_nn
      _ = c * (n : ℝ) * u := (mul_assoc _ _ _).symm
  calc c * ((n : ℝ) * u / (1 - (n : ℝ) * u))
      = (c * (n : ℝ) * u) / (1 - (n : ℝ) * u) := by ring
    _ ≤ (c * (n : ℝ) * u) / (1 - c * (n : ℝ) * u) :=
        div_le_div_of_nonneg_left hcnu_nn (sub_pos.mpr hcnu) (by linarith)

/-- Beyond the pole `c * (n : ℝ) * u = 1`, `highamTildeGamma c n u` is strictly negative. -/
theorem highamTildeGamma_neg_of_gt_one {c : ℝ} {n : ℕ} {u : ℝ} (hcnu : 1 < c * (n : ℝ) * u) :
    highamTildeGamma c n u < 0 := by
  rw [highamTildeGamma_eq_gammaReal]
  exact gammaReal_neg_of_gt_one hcnu

end HighamTildeGamma

/-! ### Entrywise and Frobenius trace bounds for matrix multiplication -/

section FrobeniusMatrixMul

/-- Entrywise forward error bound for conventional floating-point matrix multiplication in terms of
`gammaConst n u`. -/
theorem entryAbs_mul_sub_flMatMul_le_gammaConst {I J : Type*} {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (B : Matrix (Fin n) J ℝ) (δ η : I → J → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u < 1) (hδ : ∀ i j k, |δ i j k| ≤ u) (hη : ∀ i j k, |η i j k| ≤ u)
    (i : I) (j : J) :
    Matrix.entryAbs (A * B - flMatMul A B δ η) i j ≤
      gammaConst n u * (Matrix.entryAbs A * Matrix.entryAbs B) i j := by
  have herr := entryAbs_mul_sub_flMatMul_le_mul A B δ η hu hδ hη i j
  simp only [Matrix.smul_apply, smul_eq_mul] at herr
  have hprod_nn : 0 ≤ (Matrix.entryAbs A * Matrix.entryAbs B) i j := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Matrix.entryAbs_nonneg A i k) (Matrix.entryAbs_nonneg B k j)
  exact herr.trans
    (mul_le_mul_of_nonneg_right (one_add_pow_sub_one_le_gammaConst n hu hnu) hprod_nn)

private lemma trace_transpose_mul_eq_sum_sq {m r : Type*} [Fintype m] [Fintype r]
    (M : Matrix m r ℝ) :
    (Mᵀ * M).trace = ∑ i : m, ∑ j : r, (M i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
  exact Finset.sum_comm

private lemma trace_transpose_mul_self_nonneg {m r : Type*} [Fintype m] [Fintype r]
    (M : Matrix m r ℝ) : 0 ≤ (Mᵀ * M).trace := by
  rw [trace_transpose_mul_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Frobenius-trace forward error bound for conventional floating-point matrix
multiplication:
`((A * B - flMatMul A B δ η)ᵀ * (A * B - flMatMul A B δ η)).trace ≤
  gammaConst n u ^ 2 * (Aᵀ * A).trace * (Bᵀ * B).trace`. -/
theorem trace_transpose_mul_sub_flMatMul_le_gammaConst_sq {I K : Type*} [Fintype I] [Fintype K]
    {n : ℕ} (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) K ℝ) (δ η : I → K → Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) (hδ : ∀ i k j, |δ i k j| ≤ u)
    (hη : ∀ i k j, |η i k j| ≤ u) :
    ((A * B - flMatMul A B δ η)ᵀ * (A * B - flMatMul A B δ η)).trace ≤
      gammaConst n u ^ 2 * (Aᵀ * A).trace * (Bᵀ * B).trace := by
  set E : Matrix I K ℝ := A * B - flMatMul A B δ η
  have htrE := trace_transpose_mul_eq_sum_sq E
  have htrA := trace_transpose_mul_eq_sum_sq A
  have htrB : (Bᵀ * B).trace = ∑ k : K, ∑ j : Fin n, (B j k) ^ 2 := by
    rw [trace_transpose_mul_eq_sum_sq, Finset.sum_comm]
  rw [htrE, htrA, htrB]
  have hentry_sq : ∀ (i : I) (k : K),
      (E i k) ^ 2 ≤
        gammaConst n u ^ 2 * (∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, (B j k) ^ 2) :=
    fun i k ↦ by
      have habs : |E i k| ≤ gammaConst n u * ∑ j : Fin n, |A i j| * |B j k| := by
        simpa only [E, Matrix.entryAbs_apply, Matrix.mul_apply] using
          entryAbs_mul_sub_flMatMul_le_gammaConst A B δ η hu hnu hδ hη i k
      have hsq1 : (E i k) ^ 2 ≤ (gammaConst n u * ∑ j : Fin n, |A i j| * |B j k|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hcs : (∑ j : Fin n, |A i j| * |B j k|) ^ 2 ≤
          (∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, (B j k) ^ 2) := by
        simpa only [sq_abs] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |A i j|) (fun j ↦ |B j k|)
      calc (E i k) ^ 2
          ≤ gammaConst n u ^ 2 * (∑ j : Fin n, |A i j| * |B j k|) ^ 2 := by
            linarith [show (gammaConst n u * ∑ j : Fin n, |A i j| * |B j k|) ^ 2 =
              gammaConst n u ^ 2 * (∑ j : Fin n, |A i j| * |B j k|) ^ 2 by ring]
        _ ≤ gammaConst n u ^ 2 * ((∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, (B j k) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = gammaConst n u ^ 2 * (∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, (B j k) ^ 2) := by
            ring
  calc ∑ i : I, ∑ k : K, (E i k) ^ 2
      ≤ ∑ i : I, ∑ k : K,
          gammaConst n u ^ 2 * (∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, (B j k) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hentry_sq i k
    _ = gammaConst n u ^ 2 * (∑ i : I, ∑ j : Fin n, (A i j) ^ 2) *
          (∑ k : K, ∑ j : Fin n, (B j k) ^ 2) := by
        calc ∑ i : I, ∑ k : K,
              gammaConst n u ^ 2 * (∑ j : Fin n, (A i j) ^ 2) * (∑ j : Fin n, (B j k) ^ 2)
            = ∑ i : I, (gammaConst n u ^ 2 * (∑ j : Fin n, (A i j) ^ 2)) *
                (∑ k : K, ∑ j : Fin n, (B j k) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.mul_sum]
          _ = (∑ i : I, gammaConst n u ^ 2 * (∑ j : Fin n, (A i j) ^ 2)) *
                (∑ k : K, ∑ j : Fin n, (B j k) ^ 2) := by
              rw [← Finset.sum_mul]
          _ = gammaConst n u ^ 2 * (∑ i : I, ∑ j : Fin n, (A i j) ^ 2) *
                (∑ k : K, ∑ j : Fin n, (B j k) ^ 2) := by
              rw [← Finset.mul_sum]

/-- Frobenius-norm forward error bound for conventional floating-point matrix multiplication:
`√tr((A B - fl(A B))ᵀ (A B - fl(A B))) ≤ gammaConst n u * √tr(Aᵀ A) * √tr(Bᵀ B)`. -/
theorem sqrt_trace_sub_flMatMul_le_gammaConst {I K : Type*} [Fintype I] [Fintype K] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) K ℝ) (δ η : I → K → Fin n → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) (hδ : ∀ i k j, |δ i k j| ≤ u)
    (hη : ∀ i k j, |η i k j| ≤ u) :
    Real.sqrt (((A * B - flMatMul A B δ η)ᵀ * (A * B - flMatMul A B δ η)).trace) ≤
      gammaConst n u * Real.sqrt ((Aᵀ * A).trace) * Real.sqrt ((Bᵀ * B).trace) := by
  have hsq :=
    Real.sqrt_le_sqrt (trace_transpose_mul_sub_flMatMul_le_gammaConst_sq A B δ η hu hnu hδ hη)
  have hγ_nn : 0 ≤ gammaConst n u := gammaConst_nonneg n hu hnu
  have htrA_nn : 0 ≤ (Aᵀ * A).trace := trace_transpose_mul_self_nonneg A
  rwa [Real.sqrt_mul (mul_nonneg (sq_nonneg _) htrA_nn), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hγ_nn] at hsq

end FrobeniusMatrixMul

/-! ### Euclidean `L2Operator` spectral-norm bounds for matrix multiplication -/

section L2OpNormBounds

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_le_sqrt_trace_transpose_mul {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq K] (M : Matrix I K ℝ) :
    ‖M‖ ≤ Real.sqrt ((Mᵀ * M).trace) := by
  rw [Matrix.l2_opNorm_def]
  have htr_eq := trace_transpose_mul_eq_sum_sq M
  have htr_nn := trace_transpose_mul_self_nonneg M
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hnorm_sq :
      ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := I) (n := K)).trans
        LinearMap.toContinuousLinearMap) M v‖ ^ 2 ≤
        (Mᵀ * M).trace * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, htr_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ((M *ᵥ v.ofLp) i) ^ 2 ≤ (∑ k : K, (M i k) ^ 2) * ∑ k : K, (v.ofLp k) ^ 2
    simpa only [Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ M i k) (fun k ↦ v.ofLp k)
  have hsqrt := Real.sqrt_le_sqrt hnorm_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul htr_nn, Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma trace_transpose_mul_le_card_right_mul_l2_opNorm_sq {I K : Type*} [Fintype I]
    [Fintype K] [DecidableEq K] (B : Matrix I K ℝ) :
    (Bᵀ * B).trace ≤ (Fintype.card K : ℝ) * ‖B‖ ^ 2 := by
  have htr : (Bᵀ * B).trace = ∑ k : K, ∑ i : I, (B i k) ^ 2 := by
    rw [trace_transpose_mul_eq_sum_sq, Finset.sum_comm]
  rw [htr]
  have hcol : ∀ k : K, ∑ i : I, (B i k) ^ 2 ≤ ‖B‖ ^ 2 := fun k ↦ by
    let e : EuclideanSpace ℝ K := EuclideanSpace.single k 1
    have he : ‖e‖ = 1 := by simp [e]
    let v : EuclideanSpace ℝ I := (EuclideanSpace.equiv I ℝ).symm (B *ᵥ e.ofLp)
    have hv_sq : ‖v‖ ^ 2 = ∑ i : I, (B i k) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvi : v.ofLp i = B i k := by
        simp [v, e, EuclideanSpace.single, PiLp.ofLp_single]
      rw [hvi]
    have hv_le : ‖v‖ ≤ ‖B‖ := by
      have hmul := B.l2_opNorm_mulVec e
      rwa [he, mul_one] at hmul
    rw [← hv_sq]
    exact pow_le_pow_left₀ (norm_nonneg v) hv_le 2
  calc ∑ k : K, ∑ i : I, (B i k) ^ 2
      ≤ ∑ _k : K, ‖B‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hcol k
    _ = (Fintype.card K : ℝ) * ‖B‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma trace_transpose_mul_le_card_left_mul_l2_opNorm_sq {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) :
    (Aᵀ * A).trace ≤ (Fintype.card I : ℝ) * ‖A‖ ^ 2 := by
  classical
  have htr : (Aᵀ * A).trace = (Aᴴᵀ * Aᴴ).trace := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
    exact Matrix.trace_mul_comm Aᵀ A
  rw [htr, ← Matrix.l2_opNorm_conjTranspose A]
  exact trace_transpose_mul_le_card_right_mul_l2_opNorm_sq Aᴴ

/-- Euclidean operator-norm forward error bound for floating-point matrix multiplication controlled
by the Frobenius norms of the factors:
`‖A * B - flMatMul A B δ η‖ ≤ gammaConst n u * √tr(Aᵀ A) * √tr(Bᵀ B)`. -/
theorem l2_opNorm_sub_flMatMul_le_gammaConst_frobenius {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq K] {n : ℕ} (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) K ℝ)
    (δ η : I → K → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hδ : ∀ i k j, |δ i k j| ≤ u) (hη : ∀ i k j, |η i k j| ≤ u) :
    ‖A * B - flMatMul A B δ η‖ ≤
      gammaConst n u * Real.sqrt ((Aᵀ * A).trace) * Real.sqrt ((Bᵀ * B).trace) :=
  (l2_opNorm_le_sqrt_trace_transpose_mul _).trans
    (sqrt_trace_sub_flMatMul_le_gammaConst A B δ η hu hnu hδ hη)

/-- Euclidean operator-norm forward error bound for floating-point matrix multiplication in terms
of the Euclidean operator norms of both factors:
`‖A * B - flMatMul A B δ η‖ ≤ √(|I|) * √(|K|) * gammaConst n u * ‖A‖ * ‖B‖`. -/
theorem l2_opNorm_sub_flMatMul_le_gammaConst_opNorm {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq K] {n : ℕ} (A : Matrix I (Fin n) ℝ) (B : Matrix (Fin n) K ℝ)
    (δ η : I → K → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hδ : ∀ i k j, |δ i k j| ≤ u) (hη : ∀ i k j, |η i k j| ≤ u) :
    ‖A * B - flMatMul A B δ η‖ ≤
      Real.sqrt (Fintype.card I) * Real.sqrt (Fintype.card K) * gammaConst n u * ‖A‖ * ‖B‖ := by
  have hA : Real.sqrt ((Aᵀ * A).trace) ≤ Real.sqrt (Fintype.card I) * ‖A‖ := by
    calc Real.sqrt ((Aᵀ * A).trace)
        ≤ Real.sqrt ((Fintype.card I : ℝ) * ‖A‖ ^ 2) :=
          Real.sqrt_le_sqrt (trace_transpose_mul_le_card_left_mul_l2_opNorm_sq A)
      _ = Real.sqrt (Fintype.card I) * ‖A‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg A)]
  have hB : Real.sqrt ((Bᵀ * B).trace) ≤ Real.sqrt (Fintype.card K) * ‖B‖ := by
    calc Real.sqrt ((Bᵀ * B).trace)
        ≤ Real.sqrt ((Fintype.card K : ℝ) * ‖B‖ ^ 2) :=
          Real.sqrt_le_sqrt (trace_transpose_mul_le_card_right_mul_l2_opNorm_sq B)
      _ = Real.sqrt (Fintype.card K) * ‖B‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg B)]
  have hγ : 0 ≤ gammaConst n u := gammaConst_nonneg n hu hnu
  calc ‖A * B - flMatMul A B δ η‖
      ≤ gammaConst n u * Real.sqrt ((Aᵀ * A).trace) * Real.sqrt ((Bᵀ * B).trace) :=
        l2_opNorm_sub_flMatMul_le_gammaConst_frobenius A B δ η hu hnu hδ hη
    _ ≤ gammaConst n u * (Real.sqrt (Fintype.card I) * ‖A‖) *
          (Real.sqrt (Fintype.card K) * ‖B‖) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hA hγ) hB (Real.sqrt_nonneg _)
          (mul_nonneg hγ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A)))
    _ = Real.sqrt (Fintype.card I) * Real.sqrt (Fintype.card K) * gammaConst n u * ‖A‖ * ‖B‖ := by
        ring

/-- Euclidean operator-norm forward error bound when multiplying on the right by an
orthonormal-column matrix `Q` (`Qᵀ * Q = 1`):
`‖A * Q - flMatMul A Q δ η‖ ≤ √(|I|) * √(|K|) * gammaConst n u * ‖A‖`. -/
theorem l2_opNorm_sub_flMatMul_le_gammaConst_of_orthonormal {I K : Type*} [Fintype I] [Fintype K]
    [DecidableEq K] {n : ℕ} (A : Matrix I (Fin n) ℝ) (Q : Matrix (Fin n) K ℝ) (hQ : Qᵀ * Q = 1)
    (δ η : I → K → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (hδ : ∀ i k j, |δ i k j| ≤ u) (hη : ∀ i k j, |η i k j| ≤ u) :
    ‖A * Q - flMatMul A Q δ η‖ ≤
      Real.sqrt (Fintype.card I) * Real.sqrt (Fintype.card K) * gammaConst n u * ‖A‖ := by
  have hA : Real.sqrt ((Aᵀ * A).trace) ≤ Real.sqrt (Fintype.card I) * ‖A‖ := by
    calc Real.sqrt ((Aᵀ * A).trace)
        ≤ Real.sqrt ((Fintype.card I : ℝ) * ‖A‖ ^ 2) :=
          Real.sqrt_le_sqrt (trace_transpose_mul_le_card_left_mul_l2_opNorm_sq A)
      _ = Real.sqrt (Fintype.card I) * ‖A‖ := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg A)]
  have htrQ : (Qᵀ * Q).trace = (Fintype.card K : ℝ) := by
    rw [hQ, Matrix.trace_one]
  have hγ : 0 ≤ gammaConst n u := gammaConst_nonneg n hu hnu
  calc ‖A * Q - flMatMul A Q δ η‖
      ≤ gammaConst n u * Real.sqrt ((Aᵀ * A).trace) * Real.sqrt ((Qᵀ * Q).trace) :=
        l2_opNorm_sub_flMatMul_le_gammaConst_frobenius A Q δ η hu hnu hδ hη
    _ = gammaConst n u * Real.sqrt ((Aᵀ * A).trace) * Real.sqrt (Fintype.card K) := by
        rw [htrQ]
    _ ≤ gammaConst n u * (Real.sqrt (Fintype.card I) * ‖A‖) * Real.sqrt (Fintype.card K) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hγ) (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card I) * Real.sqrt (Fintype.card K) * gammaConst n u * ‖A‖ := by
        ring

/-- Single-column specialization (`Fintype.card K = 1`) of the orthonormal-column matrix
multiplication bound: `‖A * Q - flMatMul A Q δ η‖ ≤ √(|I|) * gammaConst n u * ‖A‖`. -/
theorem l2_opNorm_sub_flMatMul_le_gammaConst_of_orthonormal_card_one {I K : Type*} [Fintype I]
    [Fintype K] [DecidableEq K] {n : ℕ} (hK : Fintype.card K = 1) (A : Matrix I (Fin n) ℝ)
    (Q : Matrix (Fin n) K ℝ) (hQ : Qᵀ * Q = 1) (δ η : I → K → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u < 1) (hδ : ∀ i k j, |δ i k j| ≤ u) (hη : ∀ i k j, |η i k j| ≤ u) :
    ‖A * Q - flMatMul A Q δ η‖ ≤ Real.sqrt (Fintype.card I) * gammaConst n u * ‖A‖ := by
  have h := l2_opNorm_sub_flMatMul_le_gammaConst_of_orthonormal A Q hQ δ η hu hnu hδ hη
  rwa [hK, Nat.cast_one, Real.sqrt_one, mul_one] at h

/-- Euclidean operator-norm forward error bound in terms of `highamTildeGamma (√(|K|)) n u` when
multiplying on the right by a nonempty orthonormal-column matrix `Q` (`Qᵀ * Q = 1`) under
`√(|K|) * (n : ℝ) * u < 1`. -/
theorem l2_opNorm_sub_flMatMul_le_highamTildeGamma_of_orthonormal {I K : Type*} [Fintype I]
    [Fintype K] [DecidableEq K] [Nonempty K] {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (Q : Matrix (Fin n) K ℝ) (hQ : Qᵀ * Q = 1) (δ η : I → K → Fin n → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (hKnu : Real.sqrt (Fintype.card K) * (n : ℝ) * u < 1)
    (hδ : ∀ i k j, |δ i k j| ≤ u) (hη : ∀ i k j, |η i k j| ≤ u) :
    ‖A * Q - flMatMul A Q δ η‖ ≤
      Real.sqrt (Fintype.card I) * highamTildeGamma (Real.sqrt (Fintype.card K)) n u * ‖A‖ := by
  have hc : 1 ≤ Real.sqrt (Fintype.card K) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos (α := K)
  have hnu : (n : ℝ) * u < 1 := by
    have hle : (n : ℝ) * u ≤ Real.sqrt (Fintype.card K) * (n : ℝ) * u := by
      calc (n : ℝ) * u = 1 * ((n : ℝ) * u) := (one_mul _).symm
        _ ≤ Real.sqrt (Fintype.card K) * ((n : ℝ) * u) :=
            mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg n) hu)
        _ = Real.sqrt (Fintype.card K) * (n : ℝ) * u := (mul_assoc _ _ _).symm
    exact lt_of_le_of_lt hle hKnu
  have htilde := mul_gammaConst_le_highamTildeGamma hc hu hKnu
  calc ‖A * Q - flMatMul A Q δ η‖
      ≤ Real.sqrt (Fintype.card I) * Real.sqrt (Fintype.card K) * gammaConst n u * ‖A‖ :=
        l2_opNorm_sub_flMatMul_le_gammaConst_of_orthonormal A Q hQ δ η hu hnu hδ hη
    _ = Real.sqrt (Fintype.card I) * (Real.sqrt (Fintype.card K) * gammaConst n u) * ‖A‖ := by
        ring
    _ ≤ Real.sqrt (Fintype.card I) *
          highamTildeGamma (Real.sqrt (Fintype.card K)) n u * ‖A‖ := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htilde (Real.sqrt_nonneg _)) (norm_nonneg A)

end L2OpNormBounds

/-! ### FP8 low-precision format constants, precision hierarchy, and `Fin 2` witness -/

section LowPrecisionFormats

/-- `unitRoundoff` is strictly decreasing in the significand precision `p : ℕ`. -/
theorem unitRoundoff_strictAnti : StrictAnti unitRoundoff := fun _ _ hpq ↦ by
  rw [unitRoundoff_def, unitRoundoff_def]
  exact zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)

/-- Significand precision `p = 4` (1 implicit bit + 3 mantissa bits) of 8-bit FP8 E4M3. -/
def fp8E4M3Precision : ℕ := 4

theorem fp8E4M3Precision_def : fp8E4M3Precision = 4 := by rfl

/-- Unit roundoff `u = 2 ^ (-4) = 1 / 16` of FP8 E4M3. -/
noncomputable def fp8E4M3UnitRoundoff : ℝ := unitRoundoff fp8E4M3Precision

theorem fp8E4M3UnitRoundoff_def : fp8E4M3UnitRoundoff = unitRoundoff fp8E4M3Precision := by rfl

/-- Machine epsilon `ε_mach = 2 ^ (-3) = 1 / 8` of FP8 E4M3. -/
noncomputable def fp8E4M3MachineEps : ℝ := machineEps fp8E4M3Precision

theorem fp8E4M3MachineEps_def : fp8E4M3MachineEps = machineEps fp8E4M3Precision := by rfl

/-- Exact value `fp8E4M3UnitRoundoff = 1 / 16`. -/
theorem fp8E4M3UnitRoundoff_eq : fp8E4M3UnitRoundoff = 1 / 16 := by
  rw [fp8E4M3UnitRoundoff_def, fp8E4M3Precision_def, unitRoundoff_def]
  norm_num

/-- Exact value `fp8E4M3MachineEps = 1 / 8`. -/
theorem fp8E4M3MachineEps_eq : fp8E4M3MachineEps = 1 / 8 := by
  rw [fp8E4M3MachineEps_def, fp8E4M3Precision_def, machineEps_def]
  norm_num

/-- Significand precision `p = 3` (1 implicit bit + 2 mantissa bits) of 8-bit FP8 E5M2. -/
def fp8E5M2Precision : ℕ := 3

theorem fp8E5M2Precision_def : fp8E5M2Precision = 3 := by rfl

/-- Unit roundoff `u = 2 ^ (-3) = 1 / 8` of FP8 E5M2. -/
noncomputable def fp8E5M2UnitRoundoff : ℝ := unitRoundoff fp8E5M2Precision

theorem fp8E5M2UnitRoundoff_def : fp8E5M2UnitRoundoff = unitRoundoff fp8E5M2Precision := by rfl

/-- Machine epsilon `ε_mach = 2 ^ (-2) = 1 / 4` of FP8 E5M2. -/
noncomputable def fp8E5M2MachineEps : ℝ := machineEps fp8E5M2Precision

theorem fp8E5M2MachineEps_def : fp8E5M2MachineEps = machineEps fp8E5M2Precision := by rfl

/-- Exact value `fp8E5M2UnitRoundoff = 1 / 8`. -/
theorem fp8E5M2UnitRoundoff_eq : fp8E5M2UnitRoundoff = 1 / 8 := by
  rw [fp8E5M2UnitRoundoff_def, fp8E5M2Precision_def, unitRoundoff_def]
  norm_num

/-- Exact value `fp8E5M2MachineEps = 1 / 4`. -/
theorem fp8E5M2MachineEps_eq : fp8E5M2MachineEps = 1 / 4 := by
  rw [fp8E5M2MachineEps_def, fp8E5M2Precision_def, machineEps_def]
  norm_num

/-- Strict ordering `binary64UnitRoundoff < binary32UnitRoundoff`. -/
theorem binary64UnitRoundoff_lt_binary32UnitRoundoff :
    binary64UnitRoundoff < binary32UnitRoundoff := by
  rw [binary64UnitRoundoff_def]
  exact unitRoundoff_strictAnti (by decide : binary32Precision < 53)

/-- Strict ordering `binary32UnitRoundoff < binary16UnitRoundoff`. -/
theorem binary32UnitRoundoff_lt_binary16UnitRoundoff :
    binary32UnitRoundoff < binary16UnitRoundoff :=
  unitRoundoff_strictAnti (by decide : binary16Precision < binary32Precision)

/-- Strict ordering `binary16UnitRoundoff < fp8E4M3UnitRoundoff`. -/
theorem binary16UnitRoundoff_lt_fp8E4M3UnitRoundoff :
    binary16UnitRoundoff < fp8E4M3UnitRoundoff := by
  rw [fp8E4M3UnitRoundoff_def, fp8E4M3Precision_def]
  exact unitRoundoff_strictAnti (by decide : 4 < binary16Precision)

/-- Strict ordering `fp8E4M3UnitRoundoff < fp8E5M2UnitRoundoff`. -/
theorem fp8E4M3UnitRoundoff_lt_fp8E5M2UnitRoundoff :
    fp8E4M3UnitRoundoff < fp8E5M2UnitRoundoff := by
  rw [fp8E4M3UnitRoundoff_def, fp8E5M2UnitRoundoff_def, fp8E4M3Precision_def,
    fp8E5M2Precision_def]
  exact unitRoundoff_strictAnti (by omega)

open scoped Matrix.Norms.L2Operator in
/-- Nontrivial `Fin 2 × Fin 2` matrix-multiplication witness in FP8 E5M2 demonstrating:
1. Active non-vacuity at inner dimension `n = 2`: `(2 : ℝ) * fp8E5M2UnitRoundoff < 1`,
   `gammaConst 2 fp8E5M2UnitRoundoff = 1 / 3`, and a nonzero rounding error satisfying both
   the `gammaConst` and `highamTildeGamma` orthonormal-column spectral-norm bounds.
2. Low-precision validity breakdown: `(5 : ℝ) * fp8E5M2UnitRoundoff < 1` holds (while
   `1 < (5 : ℝ) * fp8E5M2MachineEps`), whereas at `n = 9` we have
   `1 < (9 : ℝ) * fp8E5M2UnitRoundoff` and `gammaConst 9 fp8E5M2UnitRoundoff < 0`, showing
   sharpness of the denominator hypothesis `(n : ℝ) * u < 1`. -/
private theorem exists_flMatMul_highamTildeGamma_witness_fin_two :
    ∃ (A Q : Matrix (Fin 2) (Fin 2) ℝ) (δ η : Fin 2 → Fin 2 → Fin 2 → ℝ),
      A ≠ 0 ∧ Qᵀ * Q = 1 ∧
      (∀ i k j, |δ i k j| ≤ fp8E5M2UnitRoundoff) ∧
      (∀ i k j, |η i k j| ≤ fp8E5M2UnitRoundoff) ∧
      (2 : ℝ) * fp8E5M2UnitRoundoff < 1 ∧
      gammaConst 2 fp8E5M2UnitRoundoff = 1 / 3 ∧
      0 < ‖A * Q - flMatMul A Q δ η‖ ∧
      ‖A * Q - flMatMul A Q δ η‖ ≤
        Real.sqrt (Fintype.card (Fin 2)) * Real.sqrt (Fintype.card (Fin 2)) *
          gammaConst 2 fp8E5M2UnitRoundoff * ‖A‖ ∧
      ‖A * Q - flMatMul A Q δ η‖ ≤
        Real.sqrt (Fintype.card (Fin 2)) *
          highamTildeGamma (Real.sqrt (Fintype.card (Fin 2))) 2 fp8E5M2UnitRoundoff * ‖A‖ ∧
      (5 : ℝ) * fp8E5M2UnitRoundoff < 1 ∧
      1 < (5 : ℝ) * fp8E5M2MachineEps ∧
      1 < (9 : ℝ) * fp8E5M2UnitRoundoff ∧
      gammaConst 9 fp8E5M2UnitRoundoff < 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let δ : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ fp8E5M2UnitRoundoff
  let η : Fin 2 → Fin 2 → Fin 2 → ℝ := 0
  have hu_nn : 0 ≤ fp8E5M2UnitRoundoff := by rw [fp8E5M2UnitRoundoff_eq]; norm_num
  have h2u : (2 : ℝ) * fp8E5M2UnitRoundoff < 1 := by rw [fp8E5M2UnitRoundoff_eq]; norm_num
  have hsq2u : Real.sqrt (Fintype.card (Fin 2)) * (2 : ℝ) * fp8E5M2UnitRoundoff < 1 := by
    rw [Fintype.card_fin, Nat.cast_ofNat, fp8E5M2UnitRoundoff_eq]
    have hsq2 : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    nlinarith
  have hQ : Qᵀ * Q = 1 := by simp [Q]
  have hδ : ∀ i k j, |δ i k j| ≤ fp8E5M2UnitRoundoff := fun _ _ _ ↦ by
    simp [δ, abs_of_nonneg hu_nn]
  have hη : ∀ i k j, |η i k j| ≤ fp8E5M2UnitRoundoff := fun _ _ _ ↦ by simp [η, hu_nn]
  have herr_ne : A * Q - flMatMul A Q δ η ≠ 0 := by
    intro hzero
    have h00 : (A * Q - flMatMul A Q δ η) 0 0 = 0 := by rw [hzero]; rfl
    have hfl00 : flMatMul A Q δ η 0 0 = 9 / 8 := by
      rw [flMatMul_apply, flDot_def]
      change flSum _ 0 = 9 / 8
      rw [flSum_zero_pert, Fin.sum_univ_two]
      simp [A, Q, δ, fp8E5M2UnitRoundoff_eq]
      norm_num
    have hAQ00 : (A * Q) 0 0 = 1 := by simp [A, Q]
    rw [Matrix.sub_apply, hAQ00, hfl00] at h00
    norm_num at h00
  refine ⟨A, Q, δ, η, one_ne_zero, hQ, hδ, hη, h2u, ?_, norm_pos_iff.mpr herr_ne,
    l2_opNorm_sub_flMatMul_le_gammaConst_of_orthonormal A Q hQ δ η
      hu_nn (by exact_mod_cast h2u) hδ hη,
    l2_opNorm_sub_flMatMul_le_highamTildeGamma_of_orthonormal A Q hQ δ η
      hu_nn hsq2u hδ hη, ?_, ?_, ?_, ?_⟩
  · rw [gammaConst_def, fp8E5M2UnitRoundoff_eq]; norm_num
  · rw [fp8E5M2UnitRoundoff_eq]; norm_num
  · rw [fp8E5M2MachineEps_eq]; norm_num
  · rw [fp8E5M2UnitRoundoff_eq]; norm_num
  · rw [gammaConst_def, fp8E5M2UnitRoundoff_eq]; norm_num

end LowPrecisionFormats

end FloatingPoint
