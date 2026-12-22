/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Pick's Inequality, Skew-Symmetric Determinant Ratios, and Log-Determinant Perturbation

This module develops three related spectral and determinant tools for real square matrices:

1. **Pick's inequality (1922) and skew-symmetric spectral norm bounds**:
   For any real matrix `A : Matrix ι ι ℝ` on a nonempty finite index type `ι` with
   `|A i j - A j i| / 2 ≤ g`, every complex eigenvalue `μ` of `A` satisfies
   `|μ.im| ≤ g * Real.cot (Real.pi / (2 * Fintype.card ι))`. The proof explicitly diagonalizes
   the transitive tournament Seidel matrix `U_N` via its orthogonal skew-circulant eigenbasis,
   yielding `‖U_N‖ = Real.cot (Real.pi / (2 * N))` and the sharp entrywise-to-spectral bounds
   `‖C‖ ≤ g * Real.cot (Real.pi / (2 * Fintype.card ι))` and
   `‖C‖ ≤ (2 / Real.pi) * g * Fintype.card ι` for real skew-symmetric `C`.

2. **Skew-symmetric determinant ratio `Z(K)` and odd-power trace series**:
   For a real skew-symmetric matrix `K` (`Kᵀ = -K`) with Euclidean operator norm `‖K‖ < 1`,
   `det (1 - i K) = √(det (1 - Kᵀ * K)) > 0`, `det (1 - K) > 0`, the ratio
   `Matrix.skewDetRatio K = (1 - K).det / ((1 - Complex.I • K.map Complex.ofReal).det).re`
   satisfies `skewDetRatio K ≥ 1`, and its logarithm admits the convergent trace series
   `Real.log (skewDetRatio K) = ∑' s : ℕ, ((Kᵀ * K) ^ (2 * s + 1)).trace / (2 * s + 1 : ℝ)`.

3. **Jacobi log-determinant perturbation estimates**:
   Integrating Jacobi's formula along a `C¹` nonsingular real matrix path yields the
   non-symmetric perturbation bound
   `|Real.log (1 - B).det - Real.log (1 - K).det + (B - K).trace| ≤`
   `(1 - r)⁻¹ * (‖B‖_F + ‖K‖_F) * ‖B - K‖_F`, its `K = 0` specialization, and the symmetric Gram
   perturbation bound
   `|Real.log (1 - Bᵀ * B).det - Real.log (1 - Kᵀ * K).det| ≤`
   `(1 - r ^ 2)⁻¹ * (‖B‖_F + ‖K‖_F) * ‖B - K‖_F` whenever `‖B‖_op ≤ r`, `‖K‖_op ≤ r`, `r < 1`.

## Main declarations

- **Pick's inequality & tournament spectrum**: `Matrix.tournamentSeidel`,
  `Matrix.tournamentSeidel_def`, `Matrix.tournamentSeidel_apply`,
  `Matrix.tournamentSeidel_transpose`, `Matrix.l2_opNorm_tournamentSeidel`,
  `Matrix.abs_im_eigenvalue_le_cot_pi_div_two_mul`,
  `Matrix.abs_im_eigenvalue_le_cot_pi_div_two_mul_fintype`,
  `Matrix.l2_opNorm_le_cot_pi_div_two_mul_of_skew`,
  `Matrix.l2_opNorm_le_two_div_pi_mul_card_of_skew`.
- **Skew-symmetric determinant ratio**: `Matrix.skewDetRatio`, `Matrix.skewDetRatio_def`,
  `Matrix.skewDetRatio_zero`, `Matrix.det_one_sub_I_smul_eq_ofReal_sqrt_det_one_sub_transpose_mul`,
  `Matrix.det_one_sub_pos_of_skew`, `Matrix.det_one_sub_transpose_mul_pos_of_l2_opNorm_lt_one`,
  `Matrix.skewDetRatio_eq_div_sqrt`, `Matrix.one_le_skewDetRatio`,
  `Matrix.hasSum_log_skewDetRatio`, `Matrix.log_skewDetRatio_eq_tsum_trace`.
- **Log-determinant perturbation**: `Matrix.log_det_sub_eq_integral_trace_of_det_ne_zero`,
  `Matrix.det_one_sub_pos_of_l2_opNorm_lt_one`,
  `Matrix.l2_opNorm_inv_one_sub_le`, `Matrix.abs_log_det_one_sub_sub_add_trace_le`,
  `Matrix.abs_log_det_one_sub_add_trace_le`,
  `Matrix.abs_log_det_one_sub_transpose_mul_sub_le`.
- **Witnesses**: `Matrix.tournamentSeidel_finTwo_l2_opNorm`,
  `Matrix.skewDetRatio_half_finTwo`, `Matrix.log_det_perturbation_witness_finTwo`.
-/

public section

noncomputable section

open Complex Filter Finset Topology
open scoped ComplexConjugate

namespace Matrix

/-! ### Transitive Tournament Matrix and Pick's Inequality -/

section PickInequality

/-- The `N × N` transitive tournament Seidel matrix `U_N` with entries `1` above the diagonal
(`i < j`), `-1` below the diagonal (`j < i`), and `0` on the diagonal (`i = j`). -/
def tournamentSeidel (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if i < j then 1 else if j < i then -1 else 0

/-- Definitional unfolding of `tournamentSeidel`. -/
lemma tournamentSeidel_def (N : ℕ) :
    tournamentSeidel N = Matrix.of fun i j ↦ if i < j then 1 else if j < i then -1 else 0 := by
  rfl

@[simp, grind =]
lemma tournamentSeidel_apply (N : ℕ) (i j : Fin N) :
    tournamentSeidel N i j = if i < j then 1 else if j < i then -1 else 0 := by
  rfl

/-- The transitive tournament Seidel matrix is skew-symmetric. -/
theorem tournamentSeidel_transpose (N : ℕ) :
    (tournamentSeidel N)ᵀ = -tournamentSeidel N := by
  ext i j
  simp only [transpose_apply, tournamentSeidel_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

private lemma isHermitian_I_smul_of_skew {ι : Type*} {S : Matrix ι ι ℝ} (hS : Sᵀ = -S) :
    (Complex.I • S.map Complex.ofReal).IsHermitian := by
  ext i j
  have hij : S j i = -S i j := by simpa [transpose_apply] using congrFun (congrFun hS i) j
  simp [conjTranspose_apply, map_apply, hij]

private lemma cot_nonneg_pi_div_two_mul {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ Real.cot (Real.pi / (2 * N)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : 0 ≤ Real.pi / (2 * N) := by positivity
  rw [Real.cot_eq_cos_div_sin]
  refine div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, ?_⟩)
    (Real.sin_nonneg_of_mem_Icc ⟨h0, ?_⟩)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

/-- For `θ / 2 ∈ (0, π)`, letting `ω = exp(i θ)`, we have `ω ≠ 1` and
`-i * (-(ω + 1) / (ω - 1)) = cot(θ / 2)`. -/
private lemma cot_half_eq_neg_I_mul_div {θ : ℝ} (h0 : 0 < θ / 2) (hpi : θ / 2 < Real.pi) :
    let ω : ℂ := Complex.exp (θ * Complex.I)
    ω ≠ 1 ∧ -Complex.I * (-(ω + 1) / (ω - 1)) = ((Real.cot (θ / 2) : ℝ) : ℂ) := by
  intro ω
  set z : ℂ := Complex.exp ((θ / 2 : ℝ) * Complex.I)
  have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
  have hz_sq : z * z = ω := by dsimp [z, ω]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hz_inv : Complex.exp (-(θ / 2 : ℝ) * Complex.I) * z = 1 := by
    dsimp [z]; rw [← Complex.exp_add]; simp
  have hcos : ((Real.cos (θ / 2) : ℝ) : ℂ) = (z + Complex.exp (-(θ / 2 : ℝ) * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, show (↑(θ / 2) : ℂ) * Complex.I = (θ / 2 : ℝ) * Complex.I
      from rfl, show -(↑(θ / 2) : ℂ) * Complex.I = -(θ / 2 : ℝ) * Complex.I by ring]
  have hsin : ((Real.sin (θ / 2) : ℝ) : ℂ) =
      (z - Complex.exp (-(θ / 2 : ℝ) * Complex.I)) / (2 * Complex.I) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : ((θ / 2 : ℝ) : ℂ) * Complex.I = (θ / 2 : ℝ) * Complex.I := rfl
    have h2 : -((θ / 2 : ℝ) : ℂ) * Complex.I = -(θ / 2 : ℝ) * Complex.I := by ring
    change (Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2 = _
    rw [h1, h2, neg_mul]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    dsimp only [z]
    field_simp [h2I]
    linear_combination (Complex.exp (-((θ / 2 : ℝ) * Complex.I)) -
      Complex.exp ((θ / 2 : ℝ) * Complex.I)) * Complex.I_sq
  have hsin_ne : ((Real.sin (θ / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi h0 hpi).ne'
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
  have hω_sub_eq : ω - 1 = 2 * Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ) * z := by
    rw [hsin, mul_div_cancel₀ _ h2I]; linear_combination -hz_sq + hz_inv
  have hω_add_eq : ω + 1 = 2 * ((Real.cos (θ / 2) : ℝ) : ℂ) * z := by
    rw [hcos]; linear_combination -hz_sq - hz_inv
  have hω_ne : ω ≠ 1 := by
    intro h1; rw [h1, sub_self] at hω_sub_eq
    rcases mul_eq_zero.mp hω_sub_eq.symm with hl | hr
    · rcases mul_eq_zero.mp hl with h2 | hs
      · exact h2I h2
      · exact hsin_ne hs
    · exact hz_ne hr
  refine ⟨hω_ne, ?_⟩
  rw [hω_add_eq, hω_sub_eq, Real.cot_eq_cos_div_sin, Complex.ofReal_div]
  field_simp [hsin_ne, hz_ne, h2I]

/-- Eigenvalue equation for the skew-circulant modes `ω_m = exp(i π (2m + 1) / N)` of `-i U_N`. -/
private lemma mulVec_tournamentSeidel_mode {N : ℕ} (hN : 1 ≤ N) (m : Fin N) :
    ((-Complex.I) • (tournamentSeidel N).map Complex.ofReal) *ᵥ
        (fun k : Fin N ↦
          Complex.exp ((Real.pi * (2 * (m : ℝ) + 1) / N : ℝ) * Complex.I) ^ (k : ℕ)) =
      ((Real.cot (Real.pi * (2 * (m : ℝ) + 1) / (2 * N)) : ℝ) : ℂ) •
        (fun k : Fin N ↦
          Complex.exp ((Real.pi * (2 * (m : ℝ) + 1) / N : ℝ) * Complex.I) ^ (k : ℕ)) := by
  set θ : ℝ := Real.pi * (2 * (m : ℝ) + 1) / N
  set ω : ℂ := Complex.exp ((θ : ℝ) * Complex.I)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hθ_pos : 0 < θ / 2 := by
    dsimp [θ]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; have := Real.pi_pos; positivity
  have hθ_lt : θ / 2 < Real.pi := by
    dsimp [θ]; have hm : (m : ℝ) + 1 ≤ N := by exact_mod_cast m.isLt
    have := Real.pi_pos; rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith
  have ⟨hω_ne_one, hcot_id⟩ := cot_half_eq_neg_I_mul_div hθ_pos hθ_lt
  have hω_pow_N : ω ^ N = -1 := by
    dsimp [ω, θ]; rw [← exp_natCast_mul]
    have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    rw [show (N : ℂ) * (↑(Real.pi * (2 * (m : ℝ) + 1) / N) * Complex.I) =
        Real.pi * Complex.I + (m : ℕ) * (2 * Real.pi * Complex.I) by
      push_cast; field_simp [hNne]; ring,
      Complex.exp_add, exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one,
      Complex.exp_pi_mul_I]
  rw [show Real.pi * (2 * (m : ℝ) + 1) / (2 * N) = θ / 2 by dsimp [θ]; ring]
  ext i
  simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [← hcot_id, mul_assoc]
  congr 1
  simp only [mulVec, dotProduct, map_apply, tournamentSeidel_apply]
  have hsplit : (∑ j : Fin N,
      ((if i < j then (1 : ℝ) else if j < i then -1 else 0 : ℝ) : ℂ) * ω ^ (j : ℕ)) =
      (∑ j ∈ Finset.Ioi i, ω ^ (j : ℕ)) - (∑ j ∈ Finset.Iio i, ω ^ (j : ℕ)) := by
    have h1 : ∀ j : Fin N,
        ((if i < j then (1 : ℝ) else if j < i then -1 else 0 : ℝ) : ℂ) * ω ^ (j : ℕ) =
          (if i < j then ω ^ (j : ℕ) else 0) - (if j < i then ω ^ (j : ℕ) else 0) := fun j ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, not_lt.mpr h.le]
      · simp
      · simp [h, not_lt.mpr h.le]
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_filter]
    congr 1 <;> (refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext j; simp)
  have hIio : ∑ j ∈ Finset.Iio i, ω ^ (j : ℕ) = ∑ k ∈ Finset.range (i : ℕ), ω ^ k :=
    Finset.sum_bij (fun j _ ↦ (j : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hj)))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) i.isLt⟩,
        Finset.mem_Iio.mpr (Fin.lt_def.mpr (Finset.mem_range.mp hk)), rfl⟩)
      (fun _ _ ↦ rfl)
  have hIoi : ∑ j ∈ Finset.Ioi i, ω ^ (j : ℕ) =
      (∑ k ∈ Finset.range N, ω ^ k) - (∑ k ∈ Finset.range ((i : ℕ) + 1), ω ^ k) := by
    have hsdiff : ∑ j ∈ Finset.Ioi i, ω ^ (j : ℕ) =
        ∑ k ∈ Finset.range N \ Finset.range ((i : ℕ) + 1), ω ^ k :=
      Finset.sum_bij (fun j _ ↦ (j : ℕ))
        (fun j hj ↦ by
          rw [Finset.mem_Ioi, Fin.lt_def] at hj
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr j.isLt,
            by rw [Finset.mem_range]; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ by
          obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
          rw [Finset.mem_range] at hk1 hk2
          exact ⟨⟨k, hk1⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by dsimp; omega)), rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsdiff, eq_sub_iff_add_eq, Finset.sum_sdiff (Finset.range_mono (Nat.succ_le_of_lt i.isLt))]
  rw [hsplit, hIio, hIoi, geom_sum_eq hω_ne_one, geom_sum_eq hω_ne_one, geom_sum_eq hω_ne_one,
    hω_pow_N]
  have hω_sub : ω - 1 ≠ 0 := sub_ne_zero.mpr hω_ne_one
  field_simp [hω_sub]; ring

/-- The skew-circulant modes `w_m` (`m : Fin N`) are pairwise orthogonal with squared norm `N`. -/
private lemma tournamentSeidel_modes_ortho {N : ℕ} (hN : 1 ≤ N) (m₁ m₂ : Fin N) :
    (∑ k : Fin N,
      star (Complex.exp ((Real.pi * (2 * (m₁ : ℝ) + 1) / N : ℝ) * Complex.I) ^ (k : ℕ)) *
      Complex.exp ((Real.pi * (2 * (m₂ : ℝ) + 1) / N : ℝ) * Complex.I) ^ (k : ℕ)) =
      if m₁ = m₂ then (N : ℂ) else 0 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm (k : Fin N) :
      star (Complex.exp ((Real.pi * (2 * (m₁ : ℝ) + 1) / N : ℝ) * Complex.I) ^ (k : ℕ)) *
        Complex.exp ((Real.pi * (2 * (m₂ : ℝ) + 1) / N : ℝ) * Complex.I) ^ (k : ℕ) =
        (Complex.exp ((2 * Real.pi * ((m₂ : ℝ) - (m₁ : ℝ)) / N : ℝ) * Complex.I)) ^ (k : ℕ) := by
    rw [star_pow, ← mul_pow]; congr 1
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (Complex.exp _) ^ k)]
  by_cases hm : m₁ = m₂
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    set ζ : ℂ := Complex.exp ((2 * Real.pi * ((m₂ : ℝ) - (m₁ : ℝ)) / N : ℝ) * Complex.I)
    have hζ_ne_one : ζ ≠ 1 := by
      intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨n, hn⟩ := h1
      have hre : (2 * Real.pi * ((m₂ : ℝ) - (m₁ : ℝ)) / N : ℝ) = n * (2 * Real.pi) := by
        simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using congrArg Complex.im hn
      have hdiff : ((m₂ : ℝ) - (m₁ : ℝ)) = n * N := by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hNpos.ne'] at hre; nlinarith
      have hdiffZ : ((m₂ : ℤ) - (m₁ : ℤ)) = n * (N : ℤ) := by exact_mod_cast hdiff
      have hlt : |((m₂ : ℤ) - (m₁ : ℤ))| < (N : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      rw [hdiffZ, abs_mul, abs_of_pos (by exact_mod_cast hN : (0 : ℤ) < N)] at hlt
      have hn0 : n = 0 := by
        have h1 : |n| < 1 := lt_of_mul_lt_mul_right (by simpa using hlt) (by omega)
        have := abs_lt.mp h1; omega
      rw [hn0, zero_mul] at hdiffZ; exact hm (Fin.ext (by omega))
    rw [geom_sum_eq hζ_ne_one]
    have hζ_pow : ζ ^ N = 1 := by
      dsimp [ζ]; rw [← exp_natCast_mul]
      have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
      rw [show (N : ℂ) * (↑(2 * Real.pi * ((m₂ : ℝ) - (m₁ : ℝ)) / N) * Complex.I) =
          (((m₂ : ℤ) - (m₁ : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; field_simp [hNne]]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [hζ_pow, sub_self, zero_div]

/-- `|Real.cot (Real.pi * (2m + 1) / (2N))| ≤ Real.cot (Real.pi / (2N))` for `m < N`. -/
private lemma abs_cot_mode_le {N : ℕ} (hN : 1 ≤ N) (m : Fin N) :
    |Real.cot (Real.pi * (2 * (m : ℝ) + 1) / (2 * N))| ≤ Real.cot (Real.pi / (2 * N)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpi : 0 < Real.pi := Real.pi_pos
  set α : ℝ := Real.pi / (2 * N)
  set φ : ℝ := Real.pi * (2 * (m : ℝ) + 1) / (2 * N)
  have hα_pos : 0 < α := by positivity
  have hφ_ge : α ≤ φ := by
    dsimp [α, φ]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hφ_le : φ ≤ Real.pi - α := by
    dsimp [α, φ]; have hm : (m : ℝ) + 1 ≤ N := by exact_mod_cast m.isLt
    rw [show Real.pi - Real.pi / (2 * N) = Real.pi * (2 * N - 1) / (2 * N) by
      field_simp [hNpos.ne']]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  suffices hmono : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ≤ Real.pi / 2 → Real.cot y ≤ Real.cot x by
    rcases le_total φ (Real.pi / 2) with hle | hge
    · rw [abs_of_nonneg (by
        rw [Real.cot_eq_cos_div_sin]
        exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩)
          (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩))]
      exact hmono hα_pos hφ_ge hle
    · rw [show Real.cot φ = -Real.cot (Real.pi - φ) by
        rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub]
        ring, abs_neg, abs_of_nonneg (by
        rw [Real.cot_eq_cos_div_sin]
        exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
          (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩))]
      exact hmono hα_pos (by linarith) (by linarith)
  intro x y hx hxy hy
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    div_le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hx hxy) (by linarith))
      (Real.sin_pos_of_pos_of_lt_pi hx (by linarith))]
  have hdiff : Real.cos x * Real.sin y - Real.cos y * Real.sin x = Real.sin (y - x) := by
    rw [Real.sin_sub]; ring
  linarith [Real.sin_nonneg_of_mem_Icc (x := y - x) ⟨by linarith, by linarith⟩]

/-- Quadratic form bound for `-i U_N`:
`re (vᴴ (-i U_N) v) ≤ Real.cot (Real.pi / (2N)) * ∑ k, ‖v k‖ ^ 2`. -/
private lemma re_quadratic_tournamentSeidel_le {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℂ) :
    ((star v ⬝ᵥ ((-Complex.I) • (tournamentSeidel N).map Complex.ofReal) *ᵥ v).re) ≤
      Real.cot (Real.pi / (2 * N)) * ∑ k : Fin N, ‖v k‖ ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set H : Matrix (Fin N) (Fin N) ℂ := (-Complex.I) • (tournamentSeidel N).map Complex.ofReal
  let θ : Fin N → ℝ := fun m ↦ Real.pi * (2 * (m : ℝ) + 1) / N
  let w : Fin N → Fin N → ℂ := fun m k ↦ Complex.exp ((θ m : ℝ) * Complex.I) ^ (k : ℕ)
  let e : Fin N → EuclideanSpace ℂ (Fin N) := fun m ↦
    WithLp.toLp 2 (fun k ↦ ((Real.sqrt N : ℝ)⁻¹ : ℂ) * w m k)
  have hortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; intro m₁ m₂
    simp only [PiLp.inner_apply, RCLike.inner_apply, e]
    have hpull : (∑ k : Fin N,
        ((Real.sqrt N : ℝ)⁻¹ : ℂ) * w m₂ k *
          (starRingEnd ℂ) (((Real.sqrt N : ℝ)⁻¹ : ℂ) * w m₁ k)) =
        (((Real.sqrt N : ℝ)⁻¹ : ℂ) * ((Real.sqrt N : ℝ)⁻¹ : ℂ)) *
          ∑ k : Fin N, star (w m₁ k) * w m₂ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, map_inv₀, Complex.conj_ofReal, RCLike.star_def]; ring
    rw [hpull, tournamentSeidel_modes_ortho hN m₁ m₂]
    split_ifs
    · norm_cast; rw [← mul_inv, Real.mul_self_sqrt hNpos.le, inv_mul_cancel₀ hNpos.ne']
    · simp
  let b : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hortho (by
      have htop : Submodule.span ℂ (Set.range e) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [finrank_span_eq_card hortho.linearIndependent, finrank_euclideanSpace])
      rw [htop, Submodule.top_orthogonal_eq_bot])
  have hHb (m : Fin N) :
      H.toEuclideanLin (b m) =
        ((Real.cot (Real.pi * (2 * (m : ℝ) + 1) / (2 * N)) : ℝ) : ℂ) • b m := by
    rw [show b m = e m by simp [b]]
    apply WithLp.ofLp_injective 2; ext k
    have hmul := congrFun (mulVec_tournamentSeidel_mode hN m) k
    have hscale : (H *ᵥ fun j ↦ ((Real.sqrt N : ℝ)⁻¹ : ℂ) * w m j) k =
        ((Real.sqrt N : ℝ)⁻¹ : ℂ) * (H *ᵥ w m) k := by
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, e]
    change (H *ᵥ fun j ↦ ((Real.sqrt N : ℝ)⁻¹ : ℂ) * w m j) k = _
    rw [hscale, hmul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
  set x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 v
  let c : Fin N → ℂ := fun m ↦ inner ℂ (b m) x
  have hx_repr : x = ∑ m : Fin N, c m • b m := (b.sum_repr' x).symm
  have hinner_eq : (star v ⬝ᵥ H *ᵥ v) = inner ℂ x (H.toEuclideanLin x) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, RCLike.star_def,
      toLpLin_apply, x]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hHx : H.toEuclideanLin x =
      ∑ m : Fin N,
        (((Real.cot (Real.pi * (2 * (m : ℝ) + 1) / (2 * N)) : ℝ) : ℂ) * c m) • b m := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, hHb m, smul_smul, mul_comm]
  have hquad : inner ℂ x (H.toEuclideanLin x) =
      ∑ m : Fin N,
        ((Real.cot (Real.pi * (2 * (m : ℝ) + 1) / (2 * N)) : ℝ) : ℂ) * ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
    rw [hHx]; conv_lhs => rw [hx_repr]
    rw [b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_left_comm, RCLike.conj_mul, Complex.ofReal_pow]; rfl
  have hre : (star v ⬝ᵥ H *ᵥ v).re =
      ∑ m : Fin N, Real.cot (Real.pi * (2 * (m : ℝ) + 1) / (2 * N)) * ‖c m‖ ^ 2 := by
    rw [hinner_eq, hquad, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by norm_cast
  have hnorm_eq : ∑ m : Fin N, ‖c m‖ ^ 2 = ∑ k : Fin N, ‖v k‖ ^ 2 := by
    have h1 : ‖b.repr x‖ ^ 2 = ‖x‖ ^ 2 := by rw [b.repr.norm_map x]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
    simpa [c, x, b.repr_apply_apply] using h1
  rw [hre, ← hnorm_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun m _ ↦
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_cot_mode_le hN m)) (sq_nonneg _)

/-- Every complex number `z` admits a sign `s ∈ {1, -1}` and angle `θ ∈ [0, π)` such that
`s * z = ‖z‖ * exp(i θ)`. -/
private lemma exists_sign_angle_in_Ico (z : ℂ) :
    ∃ (s : ℝ) (θ : ℝ), (s = 1 ∨ s = -1) ∧ 0 ≤ θ ∧ θ < Real.pi ∧
      (s : ℂ) * z = (‖z‖ : ℂ) * Complex.exp ((θ : ℝ) * Complex.I) := by
  by_cases hz : z = 0
  · exact ⟨1, 0, Or.inl rfl, le_rfl, Real.pi_pos, by simp [hz]⟩
  · rcases le_or_gt 0 z.arg with harg | harg
    · rcases eq_or_lt_of_le (Complex.arg_le_pi z) with hpi | hlt
      · refine ⟨-1, 0, Or.inr rfl, le_rfl, Real.pi_pos, ?_⟩
        have hrepr := Complex.norm_mul_exp_arg_mul_I z
        rw [hpi, Complex.exp_pi_mul_I] at hrepr
        simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, zero_mul,
          Complex.exp_zero, mul_one]
        linear_combination hrepr
      · exact ⟨1, z.arg, Or.inl rfl, harg, hlt, by simp [Complex.norm_mul_exp_arg_mul_I z]⟩
    · have hgt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
      refine ⟨-1, z.arg + Real.pi, Or.inr rfl, by linarith, by linarith, ?_⟩
      have hrepr := Complex.norm_mul_exp_arg_mul_I z
      have hexp : Complex.exp (((z.arg + Real.pi : ℝ) : ℂ) * Complex.I) =
          -Complex.exp ((z.arg : ℂ) * Complex.I) := by
        rw [show ((z.arg + Real.pi : ℝ) : ℂ) * Complex.I =
            (z.arg : ℂ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I]; ring
      rw [hexp]; simp only [Complex.ofReal_neg, Complex.ofReal_one]; linear_combination hrepr

/-- **Pick's inequality (1922) on `Fin N`**: if `A : Matrix (Fin N) (Fin N) ℝ` (`N ≥ 1`) satisfies
`|A i j - A j i| / 2 ≤ g` for all `i, j`, and `μ : ℂ` is an eigenvalue of `A.map Complex.ofReal`
with nonzero eigenvector `v`, then `|μ.im| ≤ g * Real.cot (Real.pi / (2 * N))`. -/
theorem abs_im_eigenvalue_le_cot_pi_div_two_mul {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℝ} {g : ℝ} (hg : ∀ i j, |A i j - A j i| / 2 ≤ g)
    {μ : ℂ} {v : Fin N → ℂ} (hv : v ≠ 0)
    (heig : A.map Complex.ofReal *ᵥ v = μ • v) :
    |μ.im| ≤ g * Real.cot (Real.pi / (2 * N)) := by
  have hg_nonneg : 0 ≤ g := by simpa using hg ⟨0, hN⟩ ⟨0, hN⟩
  have hnorm_pos : 0 < ∑ k : Fin N, ‖v k‖ ^ 2 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin N, v k ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (norm_pos_iff.mpr hk₀)⟩
  let S : Matrix (Fin N) (Fin N) ℝ := fun i j ↦ (A i j - A j i) / 2
  have hquad_A : star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v) =
      μ * ((∑ k : Fin N, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
    rw [heig, dotProduct_smul, smul_eq_mul]; congr 1
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [RCLike.star_def, Complex.conj_mul']
  have hquad_At : star v ⬝ᵥ (Aᵀ.map Complex.ofReal *ᵥ v) =
      star μ * ((∑ k : Fin N, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
    have hconj : star (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)) =
        star v ⬝ᵥ (Aᵀ.map Complex.ofReal *ᵥ v) := by
      simp only [dotProduct, mulVec, map_sum, map_mul, Pi.star_apply, map_apply, transpose_apply,
        RCLike.star_def, Complex.conj_ofReal]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        rw [Complex.conj_conj]; ring
    rw [← hconj, hquad_A, star_mul', RCLike.star_def, Complex.conj_ofReal, mul_comm]
  have him_eq : μ.im * (∑ k : Fin N, ‖v k‖ ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, S i j * (star (v i) * v j).im := by
    have hsub : star v ⬝ᵥ ((A - Aᵀ).map Complex.ofReal *ᵥ v) =
        (μ - star μ) * ((∑ k : Fin N, ‖v k‖ ^ 2 : ℝ) : ℂ) := by
      have hmap : (A - Aᵀ).map Complex.ofReal =
          A.map Complex.ofReal - Aᵀ.map Complex.ofReal := by ext i j; simp
      rw [hmap, sub_mulVec, dotProduct_sub, hquad_A, hquad_At, sub_mul]
    have hIm := congrArg Complex.im hsub
    have hLHS : (star v ⬝ᵥ ((A - Aᵀ).map Complex.ofReal *ᵥ v)).im =
        ∑ i : Fin N, ∑ j : Fin N, (A i j - A j i) * (star (v i) * v j).im := by
      simp only [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum, Pi.star_apply, map_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : (A - Aᵀ) i j = A i j - A j i := rfl
      rw [hentry, show star (v i) * ((↑(A i j - A j i) : ℂ) * v j) =
          (↑(A i j - A j i) : ℂ) * (star (v i) * v j) by ring, Complex.im_ofReal_mul]
    have hRHS : ((μ - star μ) * ((∑ k : Fin N, ‖v k‖ ^ 2 : ℝ) : ℂ)).im =
        2 * μ.im * (∑ k : Fin N, ‖v k‖ ^ 2) := by
      rw [mul_comm, Complex.im_ofReal_mul]; simp [RCLike.star_def]; ring
    rw [hLHS, hRHS] at hIm
    rw [show μ.im * (∑ k : Fin N, ‖v k‖ ^ 2) =
        (∑ i : Fin N, ∑ j : Fin N, (A i j - A j i) * (star (v i) * v j).im) / 2 by linarith,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [S]; ring
  have habs_le : |μ.im| * (∑ k : Fin N, ‖v k‖ ^ 2) ≤
      g * ∑ i : Fin N, ∑ j : Fin N, |(star (v i) * v j).im| := by
    rw [← abs_of_pos hnorm_pos, ← abs_mul, him_eq]
    calc |∑ i : Fin N, ∑ j : Fin N, S i j * (star (v i) * v j).im|
        ≤ ∑ i : Fin N, ∑ j : Fin N, |S i j * (star (v i) * v j).im| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, g * |(star (v i) * v j).im| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            simpa [S, abs_div] using hg i j
      _ = g * ∑ i : Fin N, ∑ j : Fin N, |(star (v i) * v j).im| := by simp_rw [← Finset.mul_sum]
  choose s θ hs hθ0 hθpi hrepr using fun k : Fin N ↦ exists_sign_angle_in_Ico (v k)
  let σ : Equiv.Perm (Fin N) := Tuple.sort θ
  have hmono : Monotone (θ ∘ σ) := Tuple.monotone_sort θ
  let u : Fin N → ℂ := fun k ↦ (s (σ k) : ℂ) * v (σ k)
  have hu_norm (k : Fin N) : ‖u k‖ = ‖v (σ k)‖ := by
    dsimp [u]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases hs (σ k) with h1 | h1 <;> simp [h1]
  have hu_sum_norm : ∑ k : Fin N, ‖u k‖ ^ 2 = ∑ k : Fin N, ‖v k‖ ^ 2 := by
    simp_rw [hu_norm]; exact Equiv.sum_comp σ (fun k ↦ ‖v k‖ ^ 2)
  have him_inv (i j : Fin N) : |(star (u i) * u j).im| = |(star (v (σ i)) * v (σ j)).im| := by
    have hmul : star (u i) * u j =
        ((s (σ i) * s (σ j) : ℝ) : ℂ) * (star (v (σ i)) * v (σ j)) := by
      dsimp [u]
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [hmul, Complex.im_ofReal_mul, abs_mul]
    rcases hs (σ i) with h1 | h1 <;> rcases hs (σ j) with h2 | h2 <;> simp [h1, h2]
  have him_u_sign (i j : Fin N) (hij : i < j) : 0 ≤ (star (u i) * u j).im := by
    have hprod : star (u i) * u j =
        ((‖v (σ i)‖ * ‖v (σ j)‖ : ℝ) : ℂ) *
          Complex.exp (((θ (σ j) - θ (σ i) : ℝ) : ℂ) * Complex.I) := by
      rw [show u i = _ from hrepr (σ i), show u j = _ from hrepr (σ j),
        RCLike.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      rw [show ((‖v (σ i)‖ : ℂ) * Complex.exp (-(↑(θ (σ i)) * Complex.I))) *
          ((‖v (σ j)‖ : ℂ) * Complex.exp (↑(θ (σ j)) * Complex.I)) =
          ((‖v (σ i)‖ * ‖v (σ j)‖ : ℝ) : ℂ) *
            (Complex.exp (-(↑(θ (σ i)) * Complex.I)) * Complex.exp (↑(θ (σ j)) * Complex.I)) by
        push_cast; ring, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hprod, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_nonneg (by positivity) (Real.sin_nonneg_of_mem_Icc
      ⟨sub_nonneg.mpr (hmono hij.le), by linarith [hθ0 (σ i), hθpi (σ j)]⟩)
  have hsum_eq : ∑ i : Fin N, ∑ j : Fin N, |(star (v i) * v j).im| =
      (star u ⬝ᵥ ((-Complex.I) • (tournamentSeidel N).map Complex.ofReal) *ᵥ u).re := by
    have hperm : ∑ i : Fin N, ∑ j : Fin N, |(star (v i) * v j).im| =
        ∑ i : Fin N, ∑ j : Fin N, |(star (u i) * u j).im| := by
      rw [← Equiv.sum_comp σ (fun i ↦ ∑ j : Fin N, |(star (v i) * v j).im|)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Equiv.sum_comp σ (fun j ↦ |(star (v (σ i)) * v j).im|)]
      exact Finset.sum_congr rfl fun j _ ↦ (him_inv i j).symm
    rw [hperm]
    have hRHS : (star u ⬝ᵥ ((-Complex.I) • (tournamentSeidel N).map Complex.ofReal) *ᵥ u).re =
        ∑ i : Fin N, ∑ j : Fin N, tournamentSeidel N i j * (star (u i) * u j).im := by
      simp only [dotProduct, mulVec, Complex.re_sum, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hentry : ((-Complex.I) • (tournamentSeidel N).map Complex.ofReal) i j =
          -Complex.I * (tournamentSeidel N i j : ℂ) := rfl
      rw [hentry, show star (u i) * (-Complex.I * (tournamentSeidel N i j : ℂ) * u j) =
          (tournamentSeidel N i j : ℂ) * (-Complex.I * (star (u i) * u j)) by ring,
        Complex.re_ofReal_mul, show (-Complex.I * (star (u i) * u j)).re = (star (u i) * u j).im by
          simp [Complex.mul_re]]
    rw [hRHS]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [tournamentSeidel_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceIte, one_mul]; exact abs_of_nonneg (him_u_sign i j hij)
    · simp [RCLike.star_def, Complex.mul_im]; ring
    · simp only [not_lt.mpr hji.le, ↓reduceIte, hji, neg_one_mul]
      have hskew : (star (u i) * u j).im = -(star (u j) * u i).im := by
        simp [RCLike.star_def, Complex.mul_im]; ring
      rw [hskew, neg_neg, abs_neg]; exact abs_of_nonneg (him_u_sign j i hji)
  exact le_of_mul_le_mul_right (by
    calc |μ.im| * (∑ k : Fin N, ‖v k‖ ^ 2)
        ≤ g * (star u ⬝ᵥ ((-Complex.I) • (tournamentSeidel N).map Complex.ofReal) *ᵥ u).re :=
          hsum_eq ▸ habs_le
      _ ≤ g * (Real.cot (Real.pi / (2 * N)) * ∑ k : Fin N, ‖u k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (re_quadratic_tournamentSeidel_le hN u) hg_nonneg
      _ = g * Real.cot (Real.pi / (2 * N)) * (∑ k : Fin N, ‖v k‖ ^ 2) := by
          rw [hu_sum_norm]; ring) hnorm_pos

/-- **Pick's inequality on any nonempty finite index type `ι`**: if `|A i j - A j i| / 2 ≤ g`
for all `i, j : ι` and `μ : ℂ` is an eigenvalue of `A.map Complex.ofReal`, then
`|μ.im| ≤ g * Real.cot (Real.pi / (2 * Fintype.card ι))`. -/
theorem abs_im_eigenvalue_le_cot_pi_div_two_mul_fintype {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {g : ℝ} (hg : ∀ i j, |A i j - A j i| / 2 ≤ g)
    {μ : ℂ} {v : ι → ℂ} (hv : v ≠ 0)
    (heig : A.map Complex.ofReal *ᵥ v = μ • v) :
    |μ.im| ≤ g * Real.cot (Real.pi / (2 * Fintype.card ι)) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hv' : v ∘ e.symm ≠ 0 := fun h ↦ hv (funext fun i ↦ by
    simpa [Function.comp_apply] using congrFun h (e i))
  have heig' : (A.submatrix e.symm e.symm).map Complex.ofReal *ᵥ (v ∘ e.symm) =
      μ • (v ∘ e.symm) := by
    ext i
    simp only [mulVec, dotProduct, map_apply, submatrix_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Equiv.sum_comp e.symm (fun j ↦ (A (e.symm i) j : ℂ) * v j)]
    simpa [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun heig (e.symm i)
  exact abs_im_eigenvalue_le_cot_pi_div_two_mul Fintype.card_pos
    (fun i j ↦ hg (e.symm i) (e.symm j)) hv' heig'

open scoped Matrix.Norms.L2Operator in
/-- **Pick's spectral norm bound for real skew-symmetric matrices**: if `C : Matrix ι ι ℝ` on a
nonempty finite index type `ι` is skew-symmetric (`Cᵀ = -C`) and `|C i j| ≤ g` for all `i, j`,
then `‖C‖ ≤ g * Real.cot (Real.pi / (2 * Fintype.card ι))`. -/
theorem l2_opNorm_le_cot_pi_div_two_mul_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {C : Matrix ι ι ℝ} (hC : Cᵀ = -C) {g : ℝ} (hg : ∀ i j, |C i j| ≤ g) :
    ‖C‖ ≤ g * Real.cot (Real.pi / (2 * Fintype.card ι)) := by
  have hg_nn : 0 ≤ g := (abs_nonneg _).trans (hg (Classical.arbitrary ι) (Classical.arbitrary ι))
  set H : Matrix ι ι ℂ := Complex.I • C.map Complex.ofReal
  have hH : H.IsHermitian := isHermitian_I_smul_of_skew hC
  rw [show ‖C‖ = ‖H‖ by rw [← l2_opNorm_map_ofReal C]; simp [H, norm_smul],
    hH.l2_opNorm_eq_norm_eigenvalues]
  have hbound_nn : 0 ≤ g * Real.cot (Real.pi / (2 * Fintype.card ι)) :=
    mul_nonneg hg_nn (cot_nonneg_pi_div_two_mul Fintype.card_pos)
  refine (pi_norm_le_iff_of_nonneg hbound_nn).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs]
  let v : ι → ℂ := fun k ↦ (hH.eigenvectorBasis j).ofLp k
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 := hH.eigenvectorBasis.norm_eq_one j
    have h0 : hH.eigenvectorBasis j = 0 := WithLp.ofLp_injective 2 (by simpa [v] using hv0)
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have heig : C.map Complex.ofReal *ᵥ v = ((-Complex.I * (hH.eigenvalues j : ℂ)) : ℂ) • v := by
    have hHv : (Complex.I • C.map Complex.ofReal) *ᵥ v = ((hH.eigenvalues j : ℝ) : ℂ) • v := by
      simpa [H, v, RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis j
    have hscale := congrArg (fun u ↦ (-Complex.I) • u) hHv
    rw [smul_mulVec, smul_smul, smul_smul] at hscale
    simpa [Complex.I_mul_I] using hscale
  have hskew_bound : ∀ a b, |C a b - C b a| / 2 ≤ g := fun a b ↦ by
    have hba : C b a = -C a b := by simpa [transpose_apply] using congrFun (congrFun hC a) b
    rw [hba, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hg a b
  have hpick := abs_im_eigenvalue_le_cot_pi_div_two_mul_fintype hskew_bound hv_ne heig
  simpa [Complex.mul_im] using hpick

open scoped Matrix.Norms.L2Operator in
/-- Exact Euclidean operator norm of the `N × N` transitive tournament Seidel matrix:
`‖tournamentSeidel N‖ = Real.cot (Real.pi / (2 * N))` for `N ≥ 1`. -/
theorem l2_opNorm_tournamentSeidel {N : ℕ} (hN : 1 ≤ N) :
    ‖tournamentSeidel N‖ = Real.cot (Real.pi / (2 * N)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  apply le_antisymm
  · simpa [Fintype.card_fin] using l2_opNorm_le_cot_pi_div_two_mul_of_skew
      (tournamentSeidel_transpose N) (g := 1) fun _ _ ↦ by
        simp only [tournamentSeidel_apply]; split_ifs <;> norm_num
  · let m₀ : Fin N := ⟨0, hN⟩
    have hmode := mulVec_tournamentSeidel_mode hN m₀
    rw [show Real.pi * (2 * (m₀ : ℝ) + 1) / (2 * N) = Real.pi / (2 * N) by
      dsimp [m₀]; ring] at hmode
    set w : Fin N → ℂ := fun k ↦
      Complex.exp ((Real.pi * (2 * (m₀ : ℝ) + 1) / N : ℝ) * Complex.I) ^ (k : ℕ)
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 w
    have hx_norm : ‖x‖ = Real.sqrt N := (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
      simp only [EuclideanSpace.norm_sq_eq, x, w, norm_pow, Complex.norm_exp_ofReal_mul_I,
        one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Real.sq_sqrt (Nat.cast_nonneg N)])
    have hx_pos : 0 < ‖x‖ := by rw [hx_norm]; exact Real.sqrt_pos.mpr (by exact_mod_cast hN)
    have hstep := (((-Complex.I) • (tournamentSeidel N).map Complex.ofReal)).l2_opNorm_mulVec x
    have hLHS : ‖WithLp.toLp 2
        (((-Complex.I) • (tournamentSeidel N).map Complex.ofReal) *ᵥ x.ofLp)‖ =
        Real.cot (Real.pi / (2 * N)) * ‖x‖ := by
      rw [show WithLp.toLp 2
          (((-Complex.I) • (tournamentSeidel N).map Complex.ofReal) *ᵥ x.ofLp) =
          ((Real.cot (Real.pi / (2 * N)) : ℝ) : ℂ) • x from WithLp.ofLp_injective 2 hmode,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (cot_nonneg_pi_div_two_mul hN)]
    rw [hLHS, norm_smul, norm_neg, Complex.norm_I, one_mul, l2_opNorm_map_ofReal] at hstep
    exact le_of_mul_le_mul_right hstep hx_pos

open scoped Matrix.Norms.L2Operator in
/-- Linear-in-dimension consequence of Pick's bound: for a real skew-symmetric matrix `C` with
`|C i j| ≤ g`, `‖C‖ ≤ (2 / Real.pi) * g * Fintype.card ι` (valid for all `ι`, including empty). -/
theorem l2_opNorm_le_two_div_pi_mul_card_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : Cᵀ = -C) {g : ℝ} (hg0 : 0 ≤ g) (hg : ∀ i j, |C i j| ≤ g) :
    ‖C‖ ≤ (2 / Real.pi) * g * Fintype.card ι := by
  by_cases hι : Nonempty ι
  · have hpick := l2_opNorm_le_cot_pi_div_two_mul_of_skew hC hg
    have hN : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    have hpi : 0 < Real.pi := Real.pi_pos
    have hcot_le : Real.cot (Real.pi / (2 * Fintype.card ι)) ≤
        (2 / Real.pi) * Fintype.card ι := by
      rcases eq_or_lt_of_le hN with h1 | hgt
      · rw [← h1, mul_one, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]; positivity
      · set x : ℝ := Real.pi / (2 * Fintype.card ι)
        have hx_pos : 0 < x := by positivity
        have hx_lt : x < Real.pi / 2 := by
          dsimp [x]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have hcot_inv : (Real.tan x)⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos (Real.lt_tan hx_pos hx_lt).le
        rw [← Real.cot_inv_eq_tan, inv_inv] at hcot_inv
        exact hcot_inv.trans_eq (by dsimp [x]; field_simp [hpi.ne'])
    exact hpick.trans (by
      calc g * Real.cot (Real.pi / (2 * Fintype.card ι))
          ≤ g * ((2 / Real.pi) * Fintype.card ι) := mul_le_mul_of_nonneg_left hcot_le hg0
        _ = (2 / Real.pi) * g * Fintype.card ι := by ring)
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have hC0 : C = 0 := Subsingleton.elim _ _
    simp [hC0]

end PickInequality

/-! ### Skew-Symmetric Determinant Ratio and Trace Series -/

section SkewDetRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The skew-symmetric determinant ratio `Z(K) = det (1 - K) / Re (det (1 - i K))` for a real
square matrix `K`. When `Kᵀ = -K` and `‖K‖ < 1`, the denominator is positive and equals
`√(det (1 - Kᵀ * K))`, so `Z(K) ≥ 1` and `log Z(K) = ∑' s, tr((Kᵀ * K)^{2s+1}) / (2s+1)`. -/
def skewDetRatio (K : Matrix ι ι ℝ) : ℝ :=
  (1 - K).det / ((1 - Complex.I • K.map Complex.ofReal).det).re

/-- Definitional unfolding of `skewDetRatio`. -/
lemma skewDetRatio_def (K : Matrix ι ι ℝ) :
    skewDetRatio K = (1 - K).det / ((1 - Complex.I • K.map Complex.ofReal).det).re := by
  rfl

@[simp, grind =]
lemma skewDetRatio_zero : skewDetRatio (0 : Matrix ι ι ℝ) = 1 := by
  simp [skewDetRatio]

private lemma det_map_ofReal (A : Matrix ι ι ℝ) :
    ((A.map Complex.ofReal).det : ℂ) = (A.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom A).symm

/-- Helper: for skew-symmetric `K`, `H = i K` satisfies `H * H = (Kᵀ * K).map ofReal` and
`(1 - H) * (1 + H) = (1 - Kᵀ * K).map ofReal`. -/
private lemma one_sub_mul_one_add_I_smul_of_skew {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) :
    let H : Matrix ι ι ℂ := Complex.I • K.map Complex.ofReal
    H * H = (Kᵀ * K).map Complex.ofReal ∧ (1 - H) * (1 + H) = (1 - Kᵀ * K).map Complex.ofReal := by
  intro H
  have hHH : H * H = (Kᵀ * K).map Complex.ofReal := by
    have hmap_mul : (Kᵀ * K).map Complex.ofReal =
        (-K.map Complex.ofReal) * K.map Complex.ofReal := by
      rw [hK]; ext i j; simp [Matrix.mul_apply]
    rw [hmap_mul]; dsimp [H]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.neg_mul]
  refine ⟨hHH, ?_⟩
  rw [show (1 - H) * (1 + H) = 1 - H * H by noncomm_ring, hHH]
  ext i j
  change (1 : Matrix ι ι ℂ) i j - ((Kᵀ * K) i j : ℂ) =
    (((1 : Matrix ι ι ℝ) i j - (Kᵀ * K) i j : ℝ) : ℂ)
  simp only [Matrix.one_apply, Complex.ofReal_sub]
  split_ifs <;> simp

/-- Helper: for skew-symmetric `K`, `(1 - Kᵀ * K).det = ∏ j, (1 - λ_j ^ 2)` where `λ_j` are the
eigenvalues of `H = i K`. -/
private lemma det_one_sub_transpose_mul_eq_prod {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) :
    let H : Matrix ι ι ℂ := Complex.I • K.map Complex.ofReal
    let hH : H.IsHermitian := isHermitian_I_smul_of_skew hK
    (1 - Kᵀ * K).det = ∏ j : ι, (1 - hH.eigenvalues j ^ 2) := by
  intro H hH
  apply Complex.ofReal_injective
  rw [← det_map_ofReal, ← (one_sub_mul_one_add_I_smul_of_skew hK).2, det_mul]
  have h1 := hH.det_one_sub_smul (1 : ℂ)
  have h2 := hH.det_one_sub_smul (-1 : ℂ)
  simp only [one_smul, one_mul, neg_one_smul, sub_neg_eq_add, neg_one_mul] at h1 h2
  rw [h1, h2, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  change (1 - (hH.eigenvalues j : ℂ)) * (1 + (hH.eigenvalues j : ℂ)) =
    ((1 - hH.eigenvalues j ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]; ring

/-- For a real skew-symmetric matrix `K`, the Hermitian matrix `H = i K` has negation-symmetric
eigenvalue multiset. -/
private lemma eigenvalues_I_smul_neg_symm {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) :
    let H : Matrix ι ι ℂ := Complex.I • K.map Complex.ofReal
    let hH : H.IsHermitian := isHermitian_I_smul_of_skew hK
    (Finset.univ.val.map fun j ↦ -hH.eigenvalues j) = Finset.univ.val.map hH.eigenvalues := by
  intro H hH
  have hH_neg : (-H).IsHermitian := hH.neg
  have hH_trans : Hᵀ = -H := by
    ext i j
    have hij : K j i = -K i j := by simpa [transpose_apply] using congrFun (congrFun hK i) j
    simp [H, hij]
  have hchar : (-H).charpoly = H.charpoly := by rw [← hH_trans, Matrix.charpoly_transpose]
  have hroots_eq : Finset.univ.val.map (RCLike.ofReal (K := ℂ) ∘ hH_neg.eigenvalues) =
      Finset.univ.val.map (RCLike.ofReal (K := ℂ) ∘ hH.eigenvalues) := by
    rw [← hH_neg.roots_charpoly_eq_eigenvalues, ← hH.roots_charpoly_eq_eigenvalues, hchar]
  have hspec_neg : (-H) = Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
      (diagonal (fun j ↦ ((-(hH.eigenvalues j) : ℝ) : ℂ))) := by
    have h1 := congrArg Neg.neg hH.spectral_theorem
    rw [← map_neg] at h1
    convert h1 using 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hchar_neg : (-H).charpoly =
      ∏ j : ι, (Polynomial.X - Polynomial.C ((-(hH.eigenvalues j) : ℝ) : ℂ)) := by
    conv_lhs => rw [hspec_neg]
    rw [Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots_neg : Finset.univ.val.map (RCLike.ofReal (K := ℂ) ∘ hH_neg.eigenvalues) =
      Finset.univ.val.map (fun j ↦ ((-(hH.eigenvalues j) : ℝ) : ℂ)) := by
    rw [← hH_neg.roots_charpoly_eq_eigenvalues, hchar_neg,
      Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp
  have hC : Finset.univ.val.map (fun j ↦ ((-(hH.eigenvalues j) : ℝ) : ℂ)) =
      Finset.univ.val.map (fun j ↦ ((hH.eigenvalues j : ℝ) : ℂ)) := by
    rw [← hroots_neg, hroots_eq]; rfl
  exact Multiset.map_injective Complex.ofReal_injective (by
    simpa [Multiset.map_map, Function.comp_def] using hC)

/-- For a real skew-symmetric matrix `K`, `((1 - K).det : ℝ) ^ 2 = ∏ j, (1 + λ_j ^ 2)` where
`λ_j` are the eigenvalues of `H = i K`. -/
private lemma det_one_sub_sq_eq_prod_one_add_sq {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) :
    let H : Matrix ι ι ℂ := Complex.I • K.map Complex.ofReal
    let hH : H.IsHermitian := isHermitian_I_smul_of_skew hK
    (1 - K).det ^ 2 = ∏ j : ι, (1 + hH.eigenvalues j ^ 2) := by
  intro H hH
  have h1 : (1 - K).map Complex.ofReal = 1 + Complex.I • H := by
    ext i j
    change (((1 : Matrix ι ι ℝ) i j - K i j : ℝ) : ℂ) =
      (1 : Matrix ι ι ℂ) i j + Complex.I * (Complex.I * (K i j : ℂ))
    simp only [Matrix.one_apply, Complex.ofReal_sub, ← mul_assoc, Complex.I_mul_I]
    split_ifs <;> simp [sub_eq_add_neg]
  have hdet1 : ((1 - K).det : ℂ) = ∏ j : ι, (1 + Complex.I * (hH.eigenvalues j : ℂ)) := by
    rw [← det_map_ofReal, h1, show (1 + Complex.I • H : Matrix ι ι ℂ) = 1 - (-Complex.I) • H by
      simp [sub_eq_add_neg], hH.det_one_sub_smul]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    change 1 - -Complex.I * (hH.eigenvalues j : ℂ) = 1 + Complex.I * (hH.eigenvalues j : ℂ)
    ring
  have hdet2 : ((1 - K).det : ℂ) = ∏ j : ι, (1 - Complex.I * (hH.eigenvalues j : ℂ)) := by
    have hconj := congrArg (starRingEnd ℂ) hdet1
    simp only [Complex.conj_ofReal, map_prod, map_add, map_one, map_mul, Complex.conj_I,
      neg_mul] at hconj
    simpa [sub_eq_add_neg] using hconj
  apply Complex.ofReal_injective
  push_cast
  calc ((1 - K).det : ℂ) ^ 2 = ((1 - K).det : ℂ) * ((1 - K).det : ℂ) := sq _
    _ = (∏ j : ι, (1 + Complex.I * (hH.eigenvalues j : ℂ))) *
          (∏ j : ι, (1 - Complex.I * (hH.eigenvalues j : ℂ))) := congrArg₂ (· * ·) hdet1 hdet2
    _ = ∏ j : ι, (1 + (hH.eigenvalues j : ℂ) ^ 2) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ by ring_nf; simp [Complex.I_sq]

/-- For a real skew-symmetric matrix `K`, `det (1 - K) > 0`. -/
theorem det_one_sub_pos_of_skew {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) :
    0 < (1 - K).det := by
  have hsq_pos : ∀ t : ℝ, 0 < (1 - t • K).det ^ 2 := fun t ↦ by
    rw [det_one_sub_sq_eq_prod_one_add_sq (by rw [transpose_smul, hK, smul_neg])]
    exact Finset.prod_pos fun _ _ ↦ by positivity
  have hne : ∀ t : ℝ, (1 - t • K).det ≠ 0 := fun t h0 ↦ (hsq_pos t).ne' (by simp [h0])
  have hcont : Continuous (fun t : ℝ ↦ (1 - t • K).det) :=
    continuous_id.matrix_det.comp (by fun_prop)
  by_contra hle; push Not at hle
  obtain ⟨t, -, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hcont.continuousOn ⟨(lt_of_le_of_ne (by simpa using hle) (hne 1)).le, by simp⟩
  exact hne t ht0

open scoped Matrix.Norms.L2Operator in
/-- For any real matrix `B` with `‖B‖ < 1`, `1 - Bᵀ * B` is positive definite, hence
`0 < (1 - Bᵀ * B).det`. -/
theorem det_one_sub_transpose_mul_pos_of_l2_opNorm_lt_one {B : Matrix ι ι ℝ} (hB : ‖B‖ < 1) :
    0 < (1 - Bᵀ * B).det := by
  have hG : (Bᵀ * B).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self B
  have hG_norm : ‖Bᵀ * B‖ < 1 := by
    have h := l2_opNorm_conjTranspose_mul_self B
    rw [conjTranspose_eq_transpose_of_trivial] at h
    rw [h]; nlinarith [norm_nonneg B]
  have hpd : (1 - (1 : ℝ) • (Bᵀ * B)).PosDef := by
    rw [hG.posDef_one_sub_smul_iff]
    intro j; rw [one_mul]
    have hle : |hG.eigenvalues j| ≤ ‖Bᵀ * B‖ := by
      rw [hG.l2_opNorm_eq_norm_eigenvalues]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm hG.eigenvalues j
    linarith [(le_abs_self _).trans hle]
  simpa using hpd.det_pos

open scoped Matrix.Norms.L2Operator in
/-- For a real skew-symmetric matrix `K` (`Kᵀ = -K`) with `‖K‖ < 1`,
`(1 - Complex.I • K.map Complex.ofReal).det = (Real.sqrt (1 - Kᵀ * K).det : ℂ)`. -/
theorem det_one_sub_I_smul_eq_ofReal_sqrt_det_one_sub_transpose_mul {K : Matrix ι ι ℝ}
    (hK : Kᵀ = -K) (hKnorm : ‖K‖ < 1) :
    (1 - Complex.I • K.map Complex.ofReal).det = (Real.sqrt (1 - Kᵀ * K).det : ℂ) := by
  set H : Matrix ι ι ℂ := Complex.I • K.map Complex.ofReal
  have hH : H.IsHermitian := isHermitian_I_smul_of_skew hK
  have hH_norm : ‖H‖ < 1 := by
    rwa [show ‖H‖ = ‖K‖ by rw [← l2_opNorm_map_ofReal K]; simp [H, norm_smul]]
  have hlam : ∀ j : ι, |hH.eigenvalues j| < 1 := fun j ↦
    lt_of_le_of_lt (by
      rw [hH.l2_opNorm_eq_norm_eigenvalues]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j) hH_norm
  have hdetH : (1 - H).det = ((∏ j : ι, (1 - hH.eigenvalues j) : ℝ) : ℂ) := by
    have h := hH.det_one_sub_smul (1 : ℂ)
    simp only [one_smul, one_mul] at h; rw [h]; push_cast; rfl
  have hprod_pos : 0 < ∏ j : ι, (1 - hH.eigenvalues j) :=
    Finset.prod_pos fun j _ ↦ by linarith [(le_abs_self _).trans_lt (hlam j)]
  have hdet_plus : (1 + H).det = (1 - H).det := by
    have h := hH.det_one_sub_smul (-1 : ℂ)
    simp only [neg_one_smul, sub_neg_eq_add, neg_one_mul] at h
    rw [h, hdetH]
    have hprod_eq : (∏ j : ι, (1 + hH.eigenvalues j)) = ∏ j : ι, (1 - hH.eigenvalues j) := by
      have h1 := congrArg (fun s : Multiset ℝ ↦ (s.map fun x ↦ (1 : ℝ) + x).prod)
        (eigenvalues_I_smul_neg_symm hK)
      simp only [Multiset.map_map, Function.comp_def, ← sub_eq_add_neg] at h1
      rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]; exact h1.symm
    simpa [Complex.ofReal_prod] using congrArg Complex.ofReal hprod_eq
  have hsq : (∏ j : ι, (1 - hH.eigenvalues j)) ^ 2 = (1 - Kᵀ * K).det := by
    apply Complex.ofReal_injective
    have hmul := congrArg Matrix.det (one_sub_mul_one_add_I_smul_of_skew hK).2
    rw [det_mul, hdet_plus, hdetH, det_map_ofReal] at hmul
    simpa [sq, Complex.ofReal_pow] using hmul
  rw [hdetH, ← hsq, Real.sqrt_sq hprod_pos.le]

open scoped Matrix.Norms.L2Operator in
/-- Explicit real square-root formula for `skewDetRatio K` when `Kᵀ = -K` and `‖K‖ < 1`:
`skewDetRatio K = (1 - K).det / Real.sqrt (1 - Kᵀ * K).det`. -/
theorem skewDetRatio_eq_div_sqrt {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) (hKnorm : ‖K‖ < 1) :
    skewDetRatio K = (1 - K).det / Real.sqrt (1 - Kᵀ * K).det := by
  rw [skewDetRatio_def, det_one_sub_I_smul_eq_ofReal_sqrt_det_one_sub_transpose_mul hK hKnorm,
    Complex.ofReal_re]

open scoped Matrix.Norms.L2Operator in
/-- For a real skew-symmetric matrix `K` with `‖K‖ < 1`, `1 ≤ skewDetRatio K`. -/
theorem one_le_skewDetRatio {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) (hKnorm : ‖K‖ < 1) :
    1 ≤ skewDetRatio K := by
  rw [skewDetRatio_eq_div_sqrt hK hKnorm]
  have hden_pos : 0 < Real.sqrt (1 - Kᵀ * K).det :=
    Real.sqrt_pos.mpr (det_one_sub_transpose_mul_pos_of_l2_opNorm_lt_one hKnorm)
  rw [one_le_div hden_pos]
  refine (sq_le_sq₀ hden_pos.le (det_one_sub_pos_of_skew hK).le).mp ?_
  rw [Real.sq_sqrt (det_one_sub_transpose_mul_pos_of_l2_opNorm_lt_one hKnorm).le,
    det_one_sub_transpose_mul_eq_prod hK, det_one_sub_sq_eq_prod_one_add_sq hK]
  set H : Matrix ι ι ℂ := Complex.I • K.map Complex.ofReal
  have hH : H.IsHermitian := isHermitian_I_smul_of_skew hK
  have hH_norm : ‖H‖ < 1 := by
    rwa [show ‖H‖ = ‖K‖ by rw [← l2_opNorm_map_ofReal K]; simp [H, norm_smul]]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ by nlinarith [sq_nonneg (hH.eigenvalues j)])
  have hle : |hH.eigenvalues j| ≤ ‖H‖ := by
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j
  have hsq_lt : hH.eigenvalues j ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (hH.eigenvalues j), lt_of_le_of_lt hle hH_norm]
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Convergent trace series for `Real.log (skewDetRatio K)`**: if `K : Matrix ι ι ℝ` is
skew-symmetric (`Kᵀ = -K`) with `‖K‖ < 1`, then the odd-power trace series
`∑' s : ℕ, ((Kᵀ * K) ^ (2 * s + 1)).trace / (2 * s + 1)` sums to `Real.log (skewDetRatio K)`. -/
theorem hasSum_log_skewDetRatio {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) (hKnorm : ‖K‖ < 1) :
    HasSum (fun s : ℕ ↦ ((Kᵀ * K) ^ (2 * s + 1)).trace / (2 * s + 1 : ℝ))
      (Real.log (skewDetRatio K)) := by
  set H : Matrix ι ι ℂ := Complex.I • K.map Complex.ofReal
  have hH : H.IsHermitian := isHermitian_I_smul_of_skew hK
  have hH_norm : ‖H‖ < 1 := by
    rwa [show ‖H‖ = ‖K‖ by rw [← l2_opNorm_map_ofReal K]; simp [H, norm_smul]]
  have hlam_sq : ∀ j : ι, |hH.eigenvalues j ^ 2| < 1 := fun j ↦ by
    have hle : |hH.eigenvalues j| ≤ ‖H‖ := by
      rw [hH.l2_opNorm_eq_norm_eigenvalues]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues j
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (hH.eigenvalues j), lt_of_le_of_lt hle hH_norm]
  have hlog_eq : Real.log (skewDetRatio K) =
      ∑ j : ι, (1 / 2 : ℝ) *
        (Real.log (1 + hH.eigenvalues j ^ 2) - Real.log (1 - hH.eigenvalues j ^ 2)) := by
    have hgram_pos : 0 < (1 - Kᵀ * K).det :=
      det_one_sub_transpose_mul_pos_of_l2_opNorm_lt_one hKnorm
    rw [skewDetRatio_eq_div_sqrt hK hKnorm,
      Real.log_div (det_one_sub_pos_of_skew hK).ne' (Real.sqrt_pos.mpr hgram_pos).ne',
      Real.log_sqrt hgram_pos.le]
    have hlog_num : Real.log (1 - K).det =
        (1 / 2 : ℝ) * ∑ j : ι, Real.log (1 + hH.eigenvalues j ^ 2) := by
      have h2 : 2 * Real.log (1 - K).det = Real.log ((1 - K).det ^ 2) := by rw [Real.log_pow]; ring
      rw [det_one_sub_sq_eq_prod_one_add_sq hK, Real.log_prod fun _ _ ↦ by positivity] at h2
      linarith
    have hlog_gram : Real.log (1 - Kᵀ * K).det =
        ∑ j : ι, Real.log (1 - hH.eigenvalues j ^ 2) := by
      rw [det_one_sub_transpose_mul_eq_prod hK,
        Real.log_prod fun j _ ↦ by linarith [(abs_lt.mp (hlam_sq j)).2]]
    rw [hlog_num, hlog_gram, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
  have htr_pow : ∀ s : ℕ, ((Kᵀ * K) ^ (2 * s + 1)).trace =
      ∑ j : ι, (hH.eigenvalues j ^ 2) ^ (2 * s + 1) := fun s ↦ by
    have hHH : H ^ 2 = (Kᵀ * K).map Complex.ofReal := by
      rw [sq]; exact (one_sub_mul_one_add_I_smul_of_skew hK).1
    have hpow : H ^ (2 * (2 * s + 1)) = ((Kᵀ * K) ^ (2 * s + 1)).map Complex.ofReal := by
      rw [pow_mul, hHH]
      exact ((RingHom.mapMatrix Complex.ofRealHom).map_pow (Kᵀ * K) (2 * s + 1)).symm
    apply Complex.ofReal_injective
    have htr := hH.trace_pow_eq_sum_eigenvalues_pow (2 * (2 * s + 1))
    rw [hpow, show (((Kᵀ * K) ^ (2 * s + 1)).map Complex.ofReal).trace =
        ((((Kᵀ * K) ^ (2 * s + 1)).trace : ℝ) : ℂ) by
      simp [Matrix.trace, Matrix.diag_apply]] at htr
    rw [htr, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((hH.eigenvalues j : ℂ)) ^ (2 * (2 * s + 1)) =
      (((hH.eigenvalues j ^ 2) ^ (2 * s + 1) : ℝ) : ℂ)
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow]
  have hterm (j : ι) :
      HasSum (fun s : ℕ ↦ (hH.eigenvalues j ^ 2) ^ (2 * s + 1) / (2 * s + 1 : ℝ))
        ((1 / 2 : ℝ) * (Real.log (1 + hH.eigenvalues j ^ 2) -
          Real.log (1 - hH.eigenvalues j ^ 2))) :=
    ((Real.hasSum_log_sub_log_of_abs_lt_one (hlam_sq j)).mul_left (1 / 2 : ℝ)).congr_fun
      fun _ ↦ by ring
  rw [hlog_eq]
  exact (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j).congr_fun fun s ↦ by
    rw [htr_pow s, Finset.sum_div]

open scoped Matrix.Norms.L2Operator in
/-- `tsum` form of `hasSum_log_skewDetRatio`: for `Kᵀ = -K` and `‖K‖ < 1`,
`Real.log (skewDetRatio K) = ∑' s : ℕ, ((Kᵀ * K) ^ (2 * s + 1)).trace / (2 * s + 1 : ℝ)`. -/
theorem log_skewDetRatio_eq_tsum_trace {K : Matrix ι ι ℝ} (hK : Kᵀ = -K) (hKnorm : ‖K‖ < 1) :
    Real.log (skewDetRatio K) =
      ∑' s : ℕ, ((Kᵀ * K) ^ (2 * s + 1)).trace / (2 * s + 1 : ℝ) :=
  (hasSum_log_skewDetRatio hK hKnorm).tsum_eq.symm

end SkewDetRatio

/-! ### Jacobi Log-Determinant Perturbation Estimates -/

section LogDetPerturbation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **General Jacobi integral formula along a `C¹` nonsingular matrix path**: if
`M : ℝ → Matrix ι ι ℝ` has derivative `M' t` and nonzero determinant at every `t ∈ [0, 1]`, with
`M'` continuous on `[0, 1]`, then
`Real.log (M 1).det - Real.log (M 0).det = ∫ t in (0 : ℝ)..1, ((M t)⁻¹ * M' t).trace`. -/
theorem log_det_sub_eq_integral_trace_of_det_ne_zero {M M' : ℝ → Matrix ι ι ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt M (M' t) t)
    (hcont' : ContinuousOn M' (Set.Icc (0 : ℝ) 1))
    (hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0) :
    Real.log (M 1).det - Real.log (M 0).det =
      ∫ t in (0 : ℝ)..1, ((M t)⁻¹ * M' t).trace := by
  let := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  let := Matrix.linftyOpNormedSpace (m := ι) (n := ι) (R := ℝ) (α := ℝ)
  let := Matrix.linftyOpNormedRing (n := ι) (α := ℝ)
  let := Matrix.linftyOpNormedAlgebra (n := ι) (R := ℝ) (α := ℝ)
  have hlog : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.log (M s).det) (((M t)⁻¹ * M' t).trace) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact ((hasFDerivAt_log_det_of_det_ne_zero (hdet t ht)).comp_hasDerivAt t
      (hderiv t ht)).congr_deriv rfl
  have hc : ContinuousOn (fun t : ℝ ↦ ((M t)⁻¹ * M' t).trace) (Set.Icc 0 1) := fun t ht ↦ by
    have hinv : ContinuousAt (fun s : ℝ ↦ (M s)⁻¹) t :=
      (continuousAt_matrix_inv (M t)
        (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet t ht))).comp
        (hderiv t ht).continuousAt
    exact (continuous_id.matrix_trace.continuousAt.comp_continuousWithinAt
      (hinv.continuousWithinAt.mul (hcont' t ht)))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hlog
    (hc.intervalIntegrable_of_Icc zero_le_one)).symm

open scoped Matrix.Norms.L2Operator in
private lemma isUnit_one_sub_of_l2_opNorm_lt_one {B : Matrix ι ι ℝ} (hB : ‖B‖ < 1) :
    IsUnit (1 - B) := by
  have : CompleteSpace (Matrix ι ι ℝ) := inferInstanceAs (CompleteSpace (ι → ι → ℝ))
  exact isUnit_one_sub_of_norm_lt_one hB

open scoped Matrix.Norms.L2Operator in
/-- If `‖B‖ < 1` in `Matrix.Norms.L2Operator`, then `(1 - B).det > 0`. -/
theorem det_one_sub_pos_of_l2_opNorm_lt_one {B : Matrix ι ι ℝ} (hB : ‖B‖ < 1) :
    0 < (1 - B).det := by
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t • B).det ≠ 0 := fun t ht ↦ by
    have htnorm : ‖t • B‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖B‖ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < 1 := by linarith
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_l2_opNorm_lt_one htnorm)).ne_zero
  have hcont : Continuous (fun t : ℝ ↦ (1 - t • B).det) :=
    continuous_id.matrix_det.comp (by fun_prop)
  by_contra hle; push Not at hle
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn
    ⟨(lt_of_le_of_ne (by simpa using hle) (hne 1 ⟨zero_le_one, le_rfl⟩)).le, by simp⟩
  exact hne t ht ht0

open scoped Matrix.Norms.L2Operator in
/-- **Neumann series operator norm bound**: if `‖B‖ < 1` in `Matrix.Norms.L2Operator`, then
`‖(1 - B)⁻¹‖ ≤ (1 - ‖B‖)⁻¹`. -/
theorem l2_opNorm_inv_one_sub_le {B : Matrix ι ι ℝ} (hB : ‖B‖ < 1) :
    ‖(1 - B)⁻¹‖ ≤ (1 - ‖B‖)⁻¹ := by
  have : CompleteSpace (Matrix ι ι ℝ) := inferInstanceAs (CompleteSpace (ι → ι → ℝ))
  have hdet : IsUnit (1 - B).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_l2_opNorm_lt_one hB)
  let u : (Matrix ι ι ℝ)ˣ := ⟨1 - B, (1 - B)⁻¹, mul_nonsing_inv _ hdet, nonsing_inv_mul _ hdet⟩
  have hinv_eq : (1 - B)⁻¹ = Ring.inverse (1 - B) := by
    change (↑(u⁻¹) : Matrix ι ι ℝ) = Ring.inverse (↑u : Matrix ι ι ℝ)
    rw [Ring.inverse_unit]
  rw [hinv_eq, ← geom_series_eq_inverse B hB]
  have hpow_le : ∀ n : ℕ, ‖B ^ n‖ ≤ ‖B‖ ^ n := fun n ↦ by
    cases n with
    | zero => simpa using (l2_opNorm_one_le (n := ι) (𝕜 := ℝ))
    | succ k => exact norm_pow_le' B (Nat.succ_pos k)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖B ^ n‖) :=
    (summable_geometric_of_lt_one (norm_nonneg B) hB).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hpow_le
  calc ‖∑' n : ℕ, B ^ n‖
      ≤ ∑' n : ℕ, ‖B ^ n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, ‖B‖ ^ n :=
        hsum_norm.tsum_le_tsum hpow_le (summable_geometric_of_lt_one (norm_nonneg B) hB)
    _ = (1 - ‖B‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg B) hB

private lemma l2_opNorm_nonneg_aux (M : Matrix ι ι ℝ) :
    0 ≤ @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm M := by
  let := instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℝ)
  exact norm_nonneg M

omit [DecidableEq ι] in
private lemma frob_norm_nonneg_aux (M : Matrix ι ι ℝ) :
    0 ≤ @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm M := by
  let := frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  exact norm_nonneg M

omit [DecidableEq ι] in
private lemma abs_trace_mul_le_frobenius (X Y : Matrix ι ι ℝ) :
    |(X * Y).trace| ≤
      @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm X *
        @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm Y := by
  let := frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  let := frobeniusInnerProductSpace (𝕜 := ℝ) (m := ι) (n := ι) (E := ℝ)
  rw [show (X * Y).trace = inner ℝ Xᵀ Y by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]]
  simpa [frobenius_norm_transpose] using abs_real_inner_le_norm Xᵀ Y

private lemma frobenius_norm_mul_le_l2_opNorm_mul (X Y : Matrix ι ι ℝ) :
    @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (X * Y) ≤
      @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm X *
        @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm Y := by
  let := frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  have hsq_eq : ∀ M : Matrix ι ι ℝ, ‖M‖ ^ 2 = ∑ j : ι, ‖WithLp.toLp 2 (M.col j)‖ ^ 2 := fun M ↦ by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, EuclideanSpace.norm_sq_eq, Matrix.col_apply]
    exact Finset.sum_comm
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (l2_opNorm_nonneg_aux X) (norm_nonneg Y))).mp ?_
  rw [hsq_eq (X * Y), mul_pow, hsq_eq Y, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : (WithLp.toLp 2 ((X * Y).col j) : EuclideanSpace ℝ ι) =
      (EuclideanSpace.equiv ι ℝ).symm (X *ᵥ WithLp.toLp 2 (Y.col j)) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (X.l2_opNorm_mulVec (WithLp.toLp 2 (Y.col j))) 2

private lemma frobenius_norm_mul_le_mul_l2_opNorm (X Y : Matrix ι ι ℝ) :
    @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (X * Y) ≤
      @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm X *
        @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm Y := by
  let := frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
  rw [← frobenius_norm_transpose (X * Y), transpose_mul, mul_comm]
  have hY : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm Yᵀ =
      @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm Y := by
    simp
  simpa [hY, frobenius_norm_transpose] using frobenius_norm_mul_le_l2_opNorm_mul Yᵀ Xᵀ

private lemma l2_opNorm_convex_combo_le {A B : Matrix ι ι ℝ} {r t : ℝ}
    (hA : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm A ≤ r)
    (hB : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm B ≤ r)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm ((1 - t) • A + t • B) ≤ r := by
  let := instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℝ)
  let := instL2OpNormedSpace (m := ι) (n := ι) (𝕜 := ℝ)
  calc ‖(1 - t) • A + t • B‖
      ≤ ‖(1 - t) • A‖ + ‖t • B‖ := norm_add_le _ _
    _ = (1 - t) * ‖A‖ + t * ‖B‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]
    _ ≤ (1 - t) * r + t * r := by
        gcongr
        · exact sub_nonneg.mpr ht.2
        · exact ht.1
    _ = r := by ring

/-- **Non-symmetric Jacobi log-determinant perturbation bound**: if `B, K : Matrix ι ι ℝ` satisfy
`‖B‖_op ≤ r` and `‖K‖_op ≤ r` with `r < 1`, then
`|Real.log (1 - B).det - Real.log (1 - K).det + (B - K).trace| ≤`
`(1 - r)⁻¹ * (‖B‖_F + ‖K‖_F) * ‖B - K‖_F`. -/
theorem abs_log_det_one_sub_sub_add_trace_le {B K : Matrix ι ι ℝ} {r : ℝ}
    (hB : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm B ≤ r)
    (hK : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm K ≤ r) (hr : r < 1) :
    |Real.log (1 - B).det - Real.log (1 - K).det + (B - K).trace| ≤
      (1 - r)⁻¹ *
        (@Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm B +
          @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm K) *
        @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (B - K) := by
  let Bt : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t) • K + t • B
  let M : ℝ → Matrix ι ι ℝ := fun t ↦ 1 - Bt t
  have hBt_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm (Bt t) ≤ r := fun t ht ↦
    l2_opNorm_convex_combo_le hK hB ht
  have hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht ↦
    (det_one_sub_pos_of_l2_opNorm_lt_one (lt_of_le_of_lt (hBt_norm t ht) hr)).ne'
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt M (-(B - K)) t := fun t _ ↦ by
    let := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let := Matrix.linftyOpNormedSpace (m := ι) (n := ι) (R := ℝ) (α := ℝ)
    rw [show M = fun s : ℝ ↦ (1 - K) + s • (-(B - K)) by funext s; simp only [M, Bt]; module]
    exact HasDerivAt.const_add (1 - K)
      (by simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (-(B - K)))
  have hint := log_det_sub_eq_integral_trace_of_det_ne_zero hderiv continuousOn_const hdet
  rw [show M 0 = 1 - K by simp [M, Bt], show M 1 = 1 - B by simp [M, Bt]] at hint
  have hrem_int : Real.log (1 - B).det - Real.log (1 - K).det + (B - K).trace =
      ∫ t in (0 : ℝ)..1, -((M t)⁻¹ * Bt t * (B - K)).trace := by
    have hadd : (B - K).trace = ∫ _t in (0 : ℝ)..1, (B - K).trace := by simp
    rw [hint, hadd, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hident : (M t)⁻¹ - 1 = (M t)⁻¹ * Bt t := by
        calc (M t)⁻¹ - 1 = (M t)⁻¹ - (M t)⁻¹ * (1 - Bt t) := by
              rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet t ht))]
          _ = (M t)⁻¹ * Bt t := by rw [mul_sub, mul_one, sub_sub_cancel]
      calc ((M t)⁻¹ * -(B - K)).trace + (B - K).trace
          = -(((M t)⁻¹ * (B - K)).trace - (B - K).trace) := by
            rw [mul_neg, trace_neg]; ring
        _ = -(((M t)⁻¹ - 1) * (B - K)).trace := by
            rw [sub_mul, one_mul, trace_sub ((M t)⁻¹ * (B - K)) (B - K)]
        _ = -((M t)⁻¹ * Bt t * (B - K)).trace := by rw [hident]
    · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht ↦ ?_
      have hMcont : ContinuousAt M t := (show Continuous M by dsimp [M, Bt]; fun_prop).continuousAt
      have hinv : ContinuousAt (fun s : ℝ ↦ (M s)⁻¹) t :=
        (continuousAt_matrix_inv (M t)
          (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (hdet t ht))).comp hMcont
      exact (continuous_id.matrix_trace.continuousAt.comp
        (hinv.mul continuousAt_const)).continuousWithinAt
    · exact intervalIntegrable_const
  rw [hrem_int]
  set C : ℝ := (1 - r)⁻¹ *
      (@Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm B +
        @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm K) *
      @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (B - K)
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖-((M t)⁻¹ * Bt t * (B - K)).trace‖ ≤ C := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_neg]
    have hinv_op : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm (M t)⁻¹ ≤
        (1 - r)⁻¹ :=
      (l2_opNorm_inv_one_sub_le (lt_of_le_of_lt (hBt_norm t ht) hr)).trans
        (inv_anti₀ (sub_pos.mpr hr) (sub_le_sub_left (hBt_norm t ht) 1))
    have hBt_frob : @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (Bt t) ≤
        @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm B +
          @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm K := by
      let := frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
      let := frobeniusNormedSpace (m := ι) (n := ι) (R := ℝ) (α := ℝ)
      calc ‖(1 - t) • K + t • B‖
          ≤ ‖(1 - t) • K‖ + ‖t • B‖ := norm_add_le _ _
        _ = (1 - t) * ‖K‖ + t * ‖B‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
        _ ≤ 1 * ‖K‖ + 1 * ‖B‖ := by
            gcongr
            · linarith [ht.1]
            · exact ht.2
        _ = ‖B‖ + ‖K‖ := by ring
    have hprod := (frobenius_norm_mul_le_l2_opNorm_mul (M t)⁻¹ (Bt t)).trans
      (mul_le_mul hinv_op hBt_frob (frob_norm_nonneg_aux _) (inv_nonneg.mpr (sub_pos.mpr hr).le))
    exact (abs_trace_mul_le_frobenius ((M t)⁻¹ * Bt t) (B - K)).trans
      (mul_le_mul_of_nonneg_right hprod (frob_norm_nonneg_aux _))
  have habs := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := C) fun t ht ↦ hpoint t (by rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩)
  simpa [Real.norm_eq_abs] using habs

/-- **Zero-baseline specialization of the Jacobi perturbation bound**: if `‖B‖_op ≤ r < 1`, then
`|Real.log (1 - B).det + B.trace| ≤ (1 - r)⁻¹ * ‖B‖_F ^ 2`. -/
theorem abs_log_det_one_sub_add_trace_le {B : Matrix ι ι ℝ} {r : ℝ}
    (hB : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm B ≤ r) (hr : r < 1) :
    |Real.log (1 - B).det + B.trace| ≤
      (1 - r)⁻¹ * (@Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm B) ^ 2 := by
  have hr0 : 0 ≤ r := (l2_opNorm_nonneg_aux B).trans hB
  have hK : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm (0 : Matrix ι ι ℝ) ≤ r := by
    let := instL2OpNormedAddCommGroup (m := ι) (n := ι) (𝕜 := ℝ); simpa using hr0
  have hzero : @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (0 : Matrix ι ι ℝ) =
      0 := by let := frobeniusSeminormedAddCommGroup (m := ι) (n := ι) (α := ℝ); exact norm_zero
  simpa [hzero, sq, mul_assoc] using abs_log_det_one_sub_sub_add_trace_le hB hK hr

/-- **Symmetric Gram log-determinant perturbation bound**: if `B, K : Matrix ι ι ℝ` satisfy
`‖B‖_op ≤ r` and `‖K‖_op ≤ r` with `r < 1`, then
`|Real.log (1 - Bᵀ * B).det - Real.log (1 - Kᵀ * K).det| ≤`
`(1 - r ^ 2)⁻¹ * (‖B‖_F + ‖K‖_F) * ‖B - K‖_F`. -/
theorem abs_log_det_one_sub_transpose_mul_sub_le {B K : Matrix ι ι ℝ} {r : ℝ}
    (hB : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm B ≤ r)
    (hK : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm K ≤ r) (hr : r < 1) :
    |Real.log (1 - Bᵀ * B).det - Real.log (1 - Kᵀ * K).det| ≤
      (1 - r ^ 2)⁻¹ *
        (@Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm B +
          @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm K) *
        @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (B - K) := by
  have hr0 : 0 ≤ r := (l2_opNorm_nonneg_aux B).trans hB
  have hr2 : r ^ 2 < 1 := by nlinarith
  let G0 : Matrix ι ι ℝ := Kᵀ * K
  let G1 : Matrix ι ι ℝ := Bᵀ * B
  let Gt : ℝ → Matrix ι ι ℝ := fun t ↦ (1 - t) • G0 + t • G1
  let M : ℝ → Matrix ι ι ℝ := fun t ↦ 1 - Gt t
  have hG0_norm : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm G0 ≤ r ^ 2 := by
    have h := l2_opNorm_conjTranspose_mul_self K
    rw [conjTranspose_eq_transpose_of_trivial] at h
    change @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm (Kᵀ * K) ≤ r ^ 2
    rw [h, ← sq]; exact pow_le_pow_left₀ (l2_opNorm_nonneg_aux K) hK 2
  have hG1_norm : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm G1 ≤ r ^ 2 := by
    have h := l2_opNorm_conjTranspose_mul_self B
    rw [conjTranspose_eq_transpose_of_trivial] at h
    change @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm (Bᵀ * B) ≤ r ^ 2
    rw [h, ← sq]; exact pow_le_pow_left₀ (l2_opNorm_nonneg_aux B) hB 2
  have hGt_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm (Gt t) ≤ r ^ 2 := fun t ht ↦
    l2_opNorm_convex_combo_le hG0_norm hG1_norm ht
  have hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (M t).det ≠ 0 := fun t ht ↦
    (det_one_sub_pos_of_l2_opNorm_lt_one (lt_of_le_of_lt (hGt_norm t ht) hr2)).ne'
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt M (-(G1 - G0)) t := fun t _ ↦ by
    let := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι) (α := ℝ)
    let := Matrix.linftyOpNormedSpace (m := ι) (n := ι) (R := ℝ) (α := ℝ)
    rw [show M = fun s : ℝ ↦ (1 - G0) + s • (-(G1 - G0)) by funext s; simp only [M, Gt]; module]
    exact HasDerivAt.const_add (1 - G0)
      (by simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (-(G1 - G0)))
  have hint := log_det_sub_eq_integral_trace_of_det_ne_zero hderiv continuousOn_const hdet
  rw [show M 0 = 1 - Kᵀ * K by simp [M, Gt, G0], show M 1 = 1 - Bᵀ * B by simp [M, Gt, G1]] at hint
  rw [hint]
  set C : ℝ := (1 - r ^ 2)⁻¹ *
      (@Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm B +
        @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm K) *
      @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (B - K)
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖((M t)⁻¹ * -(G1 - G0)).trace‖ ≤ C := fun t ht ↦ by
    rw [Real.norm_eq_abs, mul_neg, trace_neg, abs_neg]
    have hinv_op : @Norm.norm (Matrix ι ι ℝ) instL2OpNormedAddCommGroup.toNorm (M t)⁻¹ ≤
        (1 - r ^ 2)⁻¹ :=
      (l2_opNorm_inv_one_sub_le (lt_of_le_of_lt (hGt_norm t ht) hr2)).trans
        (inv_anti₀ (sub_pos.mpr hr2) (sub_le_sub_left (hGt_norm t ht) 1))
    have hsplit : G1 - G0 = (B - K)ᵀ * B + Kᵀ * (B - K) := by
      dsimp [G1, G0]; rw [transpose_sub, sub_mul, mul_sub]; abel
    rw [hsplit, mul_add, trace_add]
    have htr1 : |((M t)⁻¹ * ((B - K)ᵀ * B)).trace| ≤
        (1 - r ^ 2)⁻¹ *
          @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm B *
          @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (B - K) := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm ((M t)⁻¹ * (B - K)ᵀ) B, ← Matrix.mul_assoc]
      have h1 := abs_trace_mul_le_frobenius (B * (M t)⁻¹) (B - K)ᵀ
      rw [show @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (B - K)ᵀ =
          @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (B - K) from
        frobenius_norm_transpose (B - K)] at h1
      have hprod := (frobenius_norm_mul_le_mul_l2_opNorm B (M t)⁻¹).trans
        (mul_le_mul_of_nonneg_left hinv_op (frob_norm_nonneg_aux B))
      exact (h1.trans (mul_le_mul_of_nonneg_right hprod (frob_norm_nonneg_aux _))).trans_eq
        (by ring)
    have htr2 : |((M t)⁻¹ * (Kᵀ * (B - K))).trace| ≤
        (1 - r ^ 2)⁻¹ *
          @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm K *
          @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm (B - K) := by
      rw [← Matrix.mul_assoc]
      have h2 := frobenius_norm_mul_le_l2_opNorm_mul (M t)⁻¹ Kᵀ
      rw [show @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm Kᵀ =
          @Norm.norm (Matrix ι ι ℝ) frobeniusSeminormedAddCommGroup.toNorm K from
        frobenius_norm_transpose K] at h2
      exact (abs_trace_mul_le_frobenius ((M t)⁻¹ * Kᵀ) (B - K)).trans
        (mul_le_mul_of_nonneg_right
          (h2.trans (mul_le_mul_of_nonneg_right hinv_op (frob_norm_nonneg_aux K)))
          (frob_norm_nonneg_aux _))
    exact (abs_add_le _ _).trans ((add_le_add htr1 htr2).trans_eq (by dsimp [C]; ring))
  have habs := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := C) fun t ht ↦ hpoint t (by rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩)
  simpa [Real.norm_eq_abs] using habs

end LogDetPerturbation

/-! ### Concrete Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section SkewSpectrumWitnesses

open scoped Matrix.Norms.L2Operator in
/-- Sharpness witness for Pick's inequality on `Fin 2`: `‖tournamentSeidel 2‖ = 1 = cot(π / 4)`. -/
theorem tournamentSeidel_finTwo_l2_opNorm :
    ‖tournamentSeidel 2‖ = 1 ∧ Real.cot (Real.pi / (2 * (2 : ℕ))) = 1 := by
  have hcot : Real.cot (Real.pi / (2 * (2 : ℕ))) = 1 := by
    rw [show Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by norm_num,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  exact ⟨(l2_opNorm_tournamentSeidel (by norm_num)).trans hcot, hcot⟩

open scoped Matrix.Norms.L2Operator in
/-- Concrete `Fin 2` witness for `skewDetRatio`: at `K = (1 / 2) • tournamentSeidel 2`,
one has `Kᵀ = -K`, `‖K‖ = 1 / 2 < 1`, and `skewDetRatio K = 5 / 3`. -/
theorem skewDetRatio_half_finTwo :
    let K : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • tournamentSeidel 2
    Kᵀ = -K ∧ ‖K‖ = 1 / 2 ∧ skewDetRatio K = 5 / 3 := by
  intro K
  have hK : Kᵀ = -K := by
    change ((1 / 2 : ℝ) • tournamentSeidel 2)ᵀ = -((1 / 2 : ℝ) • tournamentSeidel 2)
    rw [transpose_smul, tournamentSeidel_transpose, smul_neg]
  have hnorm : ‖K‖ = 1 / 2 := by
    dsimp [K]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), tournamentSeidel_finTwo_l2_opNorm.1, mul_one]
  have hdet1 : (1 - K).det = 5 / 4 := by
    rw [Matrix.det_fin_two]; simp [K, tournamentSeidel_apply]; norm_num
  have hdetG : (1 - Kᵀ * K).det = 9 / 16 := by
    rw [Matrix.det_fin_two]
    simp [K, Matrix.mul_apply, Fin.sum_univ_two, tournamentSeidel_apply]; norm_num
  have hratio : skewDetRatio K = 5 / 3 := by
    rw [skewDetRatio_eq_div_sqrt hK (by rw [hnorm]; norm_num), hdet1, hdetG,
      show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hK, hnorm, hratio⟩

/-- Concrete `Fin 2` non-vacuity witness for the Jacobi log-determinant perturbation bound at
`B = (1 / 2) • tournamentSeidel 2` and `K = 0` (`r = 1 / 2`). -/
theorem log_det_perturbation_witness_finTwo :
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • tournamentSeidel 2
    @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) instL2OpNormedAddCommGroup.toNorm B = 1 / 2 ∧
      |Real.log (1 - B).det + B.trace| ≤
        (1 - (1 / 2 : ℝ))⁻¹ *
          (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) frobeniusSeminormedAddCommGroup.toNorm B) ^ 2 := by
  intro B
  have hnorm : @Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) instL2OpNormedAddCommGroup.toNorm B = 1 / 2 :=
    skewDetRatio_half_finTwo.2.1
  exact ⟨hnorm, abs_log_det_one_sub_add_trace_le (r := 1 / 2) hnorm.le (by norm_num)⟩

end SkewSpectrumWitnesses

end Matrix
