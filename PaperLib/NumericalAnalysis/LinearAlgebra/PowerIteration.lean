module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.GapBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Normalized Power Iteration and Hermitian Top-Eigenvector Perturbation

This module develops normalized power iteration ray dynamics, quantitative convergence bounds for
symmetric positive-semidefinite leading eigenvector computation (following Blum, Hopcroft, and
Kannan, *Foundations of Data Science*), and one-dimensional Hermitian top-eigenvector perturbation
theory (following Davis and Kahan, *SIAM J. Numer. Anal.* 1970, and Yu, Wang, and Samworth,
*Biometrika* 2015):

1. **Normalized power iteration ray dynamics** (`Matrix.normalizedPowerStep`,
   `Matrix.normalizedPowerIter`): single-step Euclidean normalization `v ↦ ‖A v‖⁻¹ • A v`,
   iterated ray dynamics, and the exact ray-power identity
   `A.normalizedPowerIter τ v₀ = ‖(A ^ τ) v₀‖⁻¹ • (A ^ τ) v₀` whenever `(A ^ τ) v₀ ≠ 0`.
2. **Symmetric power iteration convergence**: orthogonal-complement contraction bridge for
   positive-semidefinite matrices (`Matrix.PosSemidef.norm_toEuclideanLin_le_of_orth_eigenvector`),
   exact operator-norm identification (`Matrix.IsHermitian.l2_opNorm_eq_of_contract_orth`),
   geometric inner-product, Euclidean distance, and Rayleigh-norm convergence bounds at rate
   `((lam - Δ) / lam) ^ τ / δ`, logarithmic iteration complexity bounds, and unoriented sign
   alignment corollaries under `δ ≤ |⟪u, v₀⟫_ℝ|`.
3. **One-dimensional Hermitian eigenvector perturbation**: canonical leading eigenindex and unit
   top eigenvector (`Matrix.IsHermitian.topEigenIndex`, `Matrix.IsHermitian.topEigenvector`),
   exact spectral gap formula `λ₀ - λ₁`, residual-to-vector `√2` perturbation bounds, and the
   `2 √2 ‖A - B‖ / Δ` top-eigenvector perturbation bound in the Euclidean operator norm
   (`Matrix.Norms.L2Operator`).
4. **Perturbation sharpness**: a concrete `Fin 2` sharpness example on `Matrix.diagonal ![4, 1]`
   exhibiting exact attainment of the `√2` factor in the residual-to-eigenvector distance bound.

## Main declarations

* `Matrix.normalizedPowerStep`, `Matrix.normalizedPowerIter`,
  `Matrix.normalizedPowerIter_eq_normalize_pow`, `Matrix.norm_normalizedPowerIter`,
  `Matrix.normalizedPowerIter_eq_normalize_pow_of_norm_eq_one`,
  `Matrix.norm_normalizedPowerIter_of_norm_eq_one`.
* `Matrix.abs_norm_toEuclideanLin_sub_le_l2_opNorm_mul`,
  `Matrix.PosSemidef.norm_toEuclideanLin_le_of_orth_eigenvector`,
  `Matrix.IsHermitian.l2_opNorm_eq_of_contract_orth`,
  `Matrix.IsHermitian.pow_toEuclideanLin_ne_zero_of_inner_pos`,
  `Matrix.IsHermitian.one_sub_le_inner_normalizedPowerIter`,
  `Matrix.IsHermitian.norm_normalizedPowerIter_sub_le`,
  `Matrix.IsHermitian.abs_norm_toEuclideanLin_normalizedPowerIter_sub_le`,
  `Matrix.IsHermitian.inner_normalizedPowerIter_ge_of_log_le`,
  `Matrix.IsHermitian.norm_normalizedPowerIter_sub_le_of_log_le`,
  `Matrix.IsHermitian.abs_norm_toEuclideanLin_normalizedPowerIter_sub_le_of_log_le`,
  `Matrix.IsHermitian.exists_sign_normalizedPowerIter_of_abs_inner_ge`,
  `Matrix.IsHermitian.exists_sign_normalizedPowerIter_of_log_le`.
* `Matrix.IsHermitian.topEigenIndex`, `Matrix.IsHermitian.topEigenvector`,
  `Matrix.IsHermitian.eigengap_topEigenIndex`,
  `Matrix.IsHermitian.exists_sign_eigenvector_sub_le_of_gap`,
  `Matrix.IsHermitian.exists_sign_eigenvector_sub_le_of_residual`,
  `Matrix.IsHermitian.exists_sign_topEigenvector_sub_le`,
  `Matrix.IsHermitian.exists_sign_topEigenvector_sub_le_of_eigengap`.
* `Matrix.IsHermitian.residual_perturbation_sharp_finTwo`.

## References

* Yihan He, Yuan Cao, Hong-Yu Chen, Dennis Wu, Jianqing Fan, et al., *Learning Spectral Methods
  by Transformers*, arXiv:2501.01312 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

/-! ### Private analytic and Euclidean helpers -/

private lemma ne_zero_of_norm_eq_one {E : Type*} [NormedAddCommGroup E] {v : E} (hv : ‖v‖ = 1) :
    v ≠ 0 := by
  intro h0
  rw [h0, norm_zero] at hv
  exact zero_ne_one hv

private lemma normalize_smul_pos {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (z : E) :
    (‖c • z‖)⁻¹ • (c • z) = (‖z‖)⁻¹ • z := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  congr 1
  field_simp [hc.ne']

private lemma toEuclideanLin_pow_succ {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (τ : ℕ) (v : EuclideanSpace ℝ n) :
    (A ^ (τ + 1)).toEuclideanLin v = A.toEuclideanLin ((A ^ τ).toEuclideanLin v) := by
  rw [pow_succ', Matrix.toLpLin_mul_same]
  rfl

private lemma inner_toEuclideanLin_symm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (x y : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪A.toEuclideanLin x, y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.eq]

private lemma one_sub_half_le_inv_sqrt_one_add {t : ℝ} (ht : 0 ≤ t) :
    1 - t / 2 ≤ 1 / √(1 + t) := by
  set s := √(1 + t)
  have hs_ge : 1 ≤ s := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + t)
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  rw [le_div_iff₀ hs_pos]
  have hfac : 1 - (1 - t / 2) * s = (s - 1) ^ 2 * (s + 2) / 2 := by
    linear_combination -(s / 2) * hs_sq
  have hnonneg : 0 ≤ (s - 1) ^ 2 * (s + 2) / 2 := by positivity
  linarith

private lemma pow_eigenvector_apply {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {u : EuclideanSpace ℝ n} {lam : ℝ}
    (hAu : A.toEuclideanLin u = lam • u) (τ : ℕ) :
    (A ^ τ).toEuclideanLin u = (lam ^ τ) • u := by
  induction τ with
  | zero => simp
  | succ k ih =>
    rw [toEuclideanLin_pow_succ, ih, map_smul, hAu, smul_smul, pow_succ]

private lemma pow_orth_and_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {u : EuclideanSpace ℝ n} {lam Δ : ℝ}
    (hAu : A.toEuclideanLin u = lam • u) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    {w : EuclideanSpace ℝ n} (hw : ⟪u, w⟫_ℝ = 0) (τ : ℕ) :
    ⟪u, (A ^ τ).toEuclideanLin w⟫_ℝ = 0 ∧
      ‖(A ^ τ).toEuclideanLin w‖ ≤ (lam - Δ) ^ τ * ‖w‖ := by
  induction τ with
  | zero => simp [hw]
  | succ k ih =>
    obtain ⟨horth_k, hnorm_k⟩ := ih
    rw [toEuclideanLin_pow_succ]
    refine ⟨?_, ?_⟩
    · rw [inner_toEuclideanLin_symm hA, hAu, inner_smul_left, RCLike.conj_to_real, horth_k,
        mul_zero]
    · calc
        ‖A.toEuclideanLin ((A ^ k).toEuclideanLin w)‖
            ≤ (lam - Δ) * ‖(A ^ k).toEuclideanLin w‖ := hcontract _ horth_k
        _ ≤ (lam - Δ) * ((lam - Δ) ^ k * ‖w‖) :=
              mul_le_mul_of_nonneg_left hnorm_k (sub_nonneg.mpr hΔ_le)
        _ = (lam - Δ) ^ (k + 1) * ‖w‖ := by rw [pow_succ', mul_assoc]

private lemma ratio_pow_div_le_sqrt_of_log_le {lam Δ ε₀ δ : ℝ} {τ : ℕ}
    (hlam : 0 < lam) (hΔ : 0 < Δ) (hΔ_le : Δ ≤ lam) (hε : 0 < ε₀) (hδ : 0 < δ)
    (hτ : (lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2)) ≤ (τ : ℝ)) :
    ((lam - Δ) / lam) ^ τ / δ ≤ √ε₀ := by
  have hbase_nonneg : 0 ≤ (lam - Δ) / lam := div_nonneg (sub_nonneg.mpr hΔ_le) hlam.le
  have hbase_exp : (lam - Δ) / lam ≤ Real.exp (-(Δ / lam)) := by
    have heq : (lam - Δ) / lam = -(Δ / lam) + 1 := by
      field_simp [hlam.ne']
      ring
    rw [heq]
    exact Real.add_one_le_exp (-(Δ / lam))
  have hpow_le : (((lam - Δ) / lam) ^ τ) ^ 2 ≤ Real.exp (-(2 * (τ : ℝ) * Δ / lam)) := by
    calc
      (((lam - Δ) / lam) ^ τ) ^ 2 = ((lam - Δ) / lam) ^ (2 * τ) := by rw [mul_comm, pow_mul]
      _ ≤ (Real.exp (-(Δ / lam))) ^ (2 * τ) := pow_le_pow_left₀ hbase_nonneg hbase_exp (2 * τ)
      _ = Real.exp ((2 * τ : ℕ) * (-(Δ / lam))) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (-(2 * (τ : ℝ) * Δ / lam)) := by push_cast; ring_nf
  have hlog_le : -(2 * (τ : ℝ) * Δ / lam) ≤ Real.log (ε₀ * δ ^ 2) := by
    have hmul : (2 * Δ / lam) * ((lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2))) ≤
        (2 * Δ / lam) * (τ : ℝ) :=
      mul_le_mul_of_nonneg_left hτ (by positivity)
    have hcancel : (2 * Δ / lam) * (lam / (2 * Δ)) = 1 := by
      field_simp [hlam.ne', hΔ.ne']
    have hrhs : (2 * Δ / lam) * (τ : ℝ) = 2 * (τ : ℝ) * Δ / lam := by ring
    rw [← mul_assoc, hcancel, one_mul, one_div, Real.log_inv, hrhs] at hmul
    linarith
  have hexp_le : Real.exp (-(2 * (τ : ℝ) * Δ / lam)) ≤ (√ε₀ * δ) ^ 2 := by
    calc
      Real.exp (-(2 * (τ : ℝ) * Δ / lam)) ≤ Real.exp (Real.log (ε₀ * δ ^ 2)) :=
        Real.exp_le_exp.mpr hlog_le
      _ = ε₀ * δ ^ 2 := Real.exp_log (by positivity)
      _ = (√ε₀ * δ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le]
  have hle_mul : ((lam - Δ) / lam) ^ τ ≤ √ε₀ * δ :=
    (sq_le_sq₀ (pow_nonneg hbase_nonneg τ) (by positivity)).mp (hpow_le.trans hexp_le)
  exact (div_le_iff₀ hδ).mpr hle_mul

/-! ### 1. Normalized Power Iteration Ray Dynamics -/

section RayDynamics

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One step of Euclidean normalized power iteration `v ↦ ‖A v‖⁻¹ • A v` for a square real
matrix `A`. -/
noncomputable def normalizedPowerStep (A : Matrix n n ℝ)
    (v : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  (‖A.toEuclideanLin v‖)⁻¹ • A.toEuclideanLin v

/-- Definitional expansion of `Matrix.normalizedPowerStep`. -/
theorem normalizedPowerStep_def (A : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    A.normalizedPowerStep v = (‖A.toEuclideanLin v‖)⁻¹ • A.toEuclideanLin v := by
  rfl

@[simp]
theorem normalizedPowerStep_zero (A : Matrix n n ℝ) :
    A.normalizedPowerStep 0 = 0 := by
  simp [normalizedPowerStep_def]

@[simp]
theorem zero_normalizedPowerStep (v : EuclideanSpace ℝ n) :
    (0 : Matrix n n ℝ).normalizedPowerStep v = 0 := by
  simp [normalizedPowerStep_def]

/-- Whenever `A.toEuclideanLin v ≠ 0`, `A.normalizedPowerStep v` has unit Euclidean norm. -/
theorem norm_normalizedPowerStep {A : Matrix n n ℝ} {v : EuclideanSpace ℝ n}
    (hAv : A.toEuclideanLin v ≠ 0) :
    ‖A.normalizedPowerStep v‖ = 1 := by
  have hpos : 0 < ‖A.toEuclideanLin v‖ := norm_pos_iff.mpr hAv
  rw [normalizedPowerStep_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- The `τ`-th iterate `(A.normalizedPowerStep)^[τ] v₀` of Euclidean normalized power iteration
starting from `v₀`. -/
noncomputable def normalizedPowerIter (A : Matrix n n ℝ) (τ : ℕ)
    (v₀ : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  (A.normalizedPowerStep)^[τ] v₀

/-- Definitional expansion of `Matrix.normalizedPowerIter`. -/
theorem normalizedPowerIter_def (A : Matrix n n ℝ) (τ : ℕ) (v₀ : EuclideanSpace ℝ n) :
    A.normalizedPowerIter τ v₀ = (A.normalizedPowerStep)^[τ] v₀ := by
  rfl

@[simp]
theorem normalizedPowerIter_zero (A : Matrix n n ℝ) (v₀ : EuclideanSpace ℝ n) :
    A.normalizedPowerIter 0 v₀ = v₀ := by
  rfl

/-- Recurrence `v_{τ+1} = normalizedPowerStep A v_τ` for normalized power iteration. -/
theorem normalizedPowerIter_succ (A : Matrix n n ℝ) (τ : ℕ) (v₀ : EuclideanSpace ℝ n) :
    A.normalizedPowerIter (τ + 1) v₀ = A.normalizedPowerStep (A.normalizedPowerIter τ v₀) := by
  rw [normalizedPowerIter_def, normalizedPowerIter_def, Function.iterate_succ_apply']

@[simp]
theorem normalizedPowerIter_one (A : Matrix n n ℝ) (v₀ : EuclideanSpace ℝ n) :
    A.normalizedPowerIter 1 v₀ = A.normalizedPowerStep v₀ := by
  rw [normalizedPowerIter_succ, normalizedPowerIter_zero]

/-- **Ray power identity**: for `1 ≤ τ` and `(A ^ τ).toEuclideanLin v₀ ≠ 0`, `τ` steps of
normalized power iteration coincide with normalizing `(A ^ τ).toEuclideanLin v₀` once at the
end. -/
theorem normalizedPowerIter_eq_normalize_pow (A : Matrix n n ℝ) {τ : ℕ} (hτ : 1 ≤ τ)
    {v₀ : EuclideanSpace ℝ n} (hpow : (A ^ τ).toEuclideanLin v₀ ≠ 0) :
    A.normalizedPowerIter τ v₀ =
      (‖(A ^ τ).toEuclideanLin v₀‖)⁻¹ • (A ^ τ).toEuclideanLin v₀ := by
  induction τ, hτ using Nat.le_induction with
  | base => rw [normalizedPowerIter_one, normalizedPowerStep_def, pow_one]
  | succ k hk ih =>
    have hpow_k : (A ^ k).toEuclideanLin v₀ ≠ 0 := by
      intro h0
      apply hpow
      rw [toEuclideanLin_pow_succ, h0, map_zero]
    have hc : 0 < (‖(A ^ k).toEuclideanLin v₀‖)⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr hpow_k)
    rw [normalizedPowerIter_succ, ih hpow_k, normalizedPowerStep_def, map_smul,
      ← toEuclideanLin_pow_succ, normalize_smul_pos hc]

/-- Under `1 ≤ τ` and `(A ^ τ).toEuclideanLin v₀ ≠ 0`, the `τ`-th normalized power iterate has
unit Euclidean norm. -/
theorem norm_normalizedPowerIter {A : Matrix n n ℝ} {τ : ℕ} (hτ : 1 ≤ τ)
    {v₀ : EuclideanSpace ℝ n} (hpow : (A ^ τ).toEuclideanLin v₀ ≠ 0) :
    ‖A.normalizedPowerIter τ v₀‖ = 1 := by
  have hpos : 0 < ‖(A ^ τ).toEuclideanLin v₀‖ := norm_pos_iff.mpr hpow
  rw [normalizedPowerIter_eq_normalize_pow A hτ hpow, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- **Unit-vector ray power identity**: for a unit initial vector `‖v₀‖ = 1`, the identity
`A.normalizedPowerIter τ v₀ = ‖(A ^ τ) v₀‖⁻¹ • (A ^ τ) v₀` holds for every `τ : ℕ` (including
`τ = 0`) whenever `(A ^ τ).toEuclideanLin v₀ ≠ 0`. -/
theorem normalizedPowerIter_eq_normalize_pow_of_norm_eq_one (A : Matrix n n ℝ) (τ : ℕ)
    {v₀ : EuclideanSpace ℝ n} (hv₀ : ‖v₀‖ = 1) (hpow : (A ^ τ).toEuclideanLin v₀ ≠ 0) :
    A.normalizedPowerIter τ v₀ =
      (‖(A ^ τ).toEuclideanLin v₀‖)⁻¹ • (A ^ τ).toEuclideanLin v₀ := by
  rcases Nat.eq_zero_or_pos τ with rfl | hpos
  · simp [hv₀]
  · exact normalizedPowerIter_eq_normalize_pow A hpos hpow

/-- For a unit initial vector `‖v₀‖ = 1` with `(A ^ τ).toEuclideanLin v₀ ≠ 0`, the iterate
`A.normalizedPowerIter τ v₀` has unit Euclidean norm for all `τ : ℕ`. -/
theorem norm_normalizedPowerIter_of_norm_eq_one {A : Matrix n n ℝ} (τ : ℕ)
    {v₀ : EuclideanSpace ℝ n} (hv₀ : ‖v₀‖ = 1) (hpow : (A ^ τ).toEuclideanLin v₀ ≠ 0) :
    ‖A.normalizedPowerIter τ v₀‖ = 1 := by
  rcases Nat.eq_zero_or_pos τ with rfl | hpos
  · simpa using hv₀
  · exact norm_normalizedPowerIter hpos hpow

/-- If `u` is a unit eigenvector of `A` with nonnegative eigenvalue `lam`, then for any vector
`v` and sign `s ∈ {1, -1}`, `|‖A v‖ - lam| ≤ ‖A‖ * ‖v - s • u‖`. -/
theorem abs_norm_toEuclideanLin_sub_le_l2_opNorm_mul (A : Matrix n n ℝ)
    {u v : EuclideanSpace ℝ n} {lam s : ℝ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 ≤ lam) (hs : s = 1 ∨ s = -1) :
    |‖A.toEuclideanLin v‖ - lam| ≤ ‖A‖ * ‖v - s • u‖ := by
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm_su : ‖A.toEuclideanLin (s • u)‖ = lam := by
    rw [map_smul, hAu, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hs_abs, one_mul,
      abs_of_nonneg hlam, hu, mul_one]
  calc
    |‖A.toEuclideanLin v‖ - lam| = |‖A.toEuclideanLin v‖ - ‖A.toEuclideanLin (s • u)‖| := by
      rw [hnorm_su]
    _ ≤ ‖A.toEuclideanLin v - A.toEuclideanLin (s • u)‖ := abs_norm_sub_norm_le _ _
    _ = ‖A.toEuclideanLin (v - s • u)‖ := by rw [← map_sub]
    _ ≤ ‖A‖ * ‖v - s • u‖ := A.l2_opNorm_mulVec (WithLp.ofLp (v - s • u))

end RayDynamics

/-! ### 2. Symmetric Positive-Semidefinite Power Iteration Convergence -/

section PSDPowerIteration

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Positive-semidefinite orthogonal contraction bridge**: if `A` is positive semidefinite and
every eigenvalue `λ_j` (`j ≠ i₀`) is at most `λ_{i₀} - Δ` (`Δ ≤ λ_{i₀}`), then `A` contracts
the orthogonal complement of the `i₀`-th eigenvector by at most `λ_{i₀} - Δ`. -/
theorem PosSemidef.norm_toEuclideanLin_le_of_orth_eigenvector {A : Matrix n n ℝ}
    (hPSD : A.PosSemidef) (i₀ : n) {Δ : ℝ} (hΔ_le : Δ ≤ hPSD.isHermitian.eigenvalues i₀)
    (hgap : ∀ j ≠ i₀, hPSD.isHermitian.eigenvalues j ≤ hPSD.isHermitian.eigenvalues i₀ - Δ)
    {w : EuclideanSpace ℝ n} (hw : ⟪(hPSD.isHermitian.eigenvectorBasis i₀ :
      EuclideanSpace ℝ n), w⟫_ℝ = 0) :
    ‖A.toEuclideanLin w‖ ≤ (hPSD.isHermitian.eigenvalues i₀ - Δ) * ‖w‖ := by
  let hA := hPSD.isHermitian
  let b := hA.eigenvectorBasis
  have hsub_nonneg : 0 ≤ hA.eigenvalues i₀ - Δ := sub_nonneg.mpr hΔ_le
  have hsq : ‖A.toEuclideanLin w‖ ^ 2 ≤ ((hA.eigenvalues i₀ - Δ) * ‖w‖) ^ 2 := by
    rw [mul_pow, ← b.sum_sq_norm_inner_right (A.toEuclideanLin w),
      ← b.sum_sq_norm_inner_right w, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hinner : ⟪b j, A.toEuclideanLin w⟫_ℝ = hA.eigenvalues j * ⟪b j, w⟫_ℝ := by
      dsimp only [b]
      rw [inner_toEuclideanLin_symm hA, hA.toEuclideanLin_eigenvectorBasis j,
        inner_smul_left]
      simp
    rw [hinner, norm_mul, mul_pow]
    by_cases hji : j = i₀
    · subst hji
      rw [hw, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · have hj_nonneg : 0 ≤ hA.eigenvalues j := hPSD.eigenvalues_nonneg j
      have hj_le : ‖hA.eigenvalues j‖ ≤ hA.eigenvalues i₀ - Δ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hj_nonneg]
        exact hgap j hji
      exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) hsub_nonneg).mpr hj_le) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsub_nonneg (norm_nonneg w))).mp hsq

namespace IsHermitian

/-- If `A` is real symmetric with unit eigenvector `u` at eigenvalue `lam ≥ 0` and contracts
`{u}ᗮ` by `lam - Δ` (`0 ≤ Δ ≤ lam`), then `‖A‖ = lam`. -/
theorem l2_opNorm_eq_of_contract_orth {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {u : EuclideanSpace ℝ n} {lam Δ : ℝ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hΔ : 0 ≤ Δ) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖) :
    ‖A‖ = lam := by
  have hlam : 0 ≤ lam := hΔ.trans hΔ_le
  refine le_antisymm ?_ ?_
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hlam fun x ↦ ?_
    let α : ℝ := ⟪u, x⟫_ℝ
    let w : EuclideanSpace ℝ n := x - α • u
    have hw_orth : ⟪u, w⟫_ℝ = 0 := by
      simp [w, α, inner_sub_right, inner_smul_right, hu]
    have hx_decomp : α • u + w = x := add_sub_cancel _ _
    have hnorm_x : ‖x‖ ^ 2 = α ^ 2 + ‖w‖ ^ 2 := by
      have horth_u : ⟪α • u, w⟫_ℝ = 0 := by rw [inner_smul_left, hw_orth, mul_zero]
      rw [← hx_decomp, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_u,
        norm_smul, Real.norm_eq_abs, hu, mul_one, ← sq, ← sq, sq_abs]
    have hAw_orth : ⟪(α * lam) • u, A.toEuclideanLin w⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_toEuclideanLin_symm hA, hAu, inner_smul_left,
        RCLike.conj_to_real, hw_orth, mul_zero, mul_zero]
    have hAx : A.toEuclideanLin x = (α * lam) • u + A.toEuclideanLin w := by
      rw [← hx_decomp, map_add, map_smul, hAu, smul_smul]
    have hnorm_Ax : ‖A.toEuclideanLin x‖ ^ 2 = (α * lam) ^ 2 + ‖A.toEuclideanLin w‖ ^ 2 := by
      rw [hAx, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hAw_orth,
        norm_smul, Real.norm_eq_abs, hu, mul_one, ← sq, ← sq, sq_abs]
    have hAw_le : ‖A.toEuclideanLin w‖ ≤ lam * ‖w‖ :=
      (hcontract w hw_orth).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w))
    have hAw_sq : ‖A.toEuclideanLin w‖ ^ 2 ≤ lam ^ 2 * ‖w‖ ^ 2 := by
      simpa only [mul_pow] using
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam (norm_nonneg w))).mpr hAw_le
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam (norm_nonneg x))).mp ?_
    change ‖A.toEuclideanLin x‖ ^ 2 ≤ (lam * ‖x‖) ^ 2
    rw [hnorm_Ax, mul_pow, mul_pow, hnorm_x]
    linarith
  · have h : ‖A.toEuclideanLin u‖ ≤ ‖A‖ * ‖u‖ := A.l2_opNorm_mulVec (WithLp.ofLp u)
    rw [hAu, norm_smul, Real.norm_eq_abs, abs_of_nonneg hlam, hu, mul_one, mul_one] at h
    exact h

/-- If `A` is real symmetric and `u` is an eigenvector with positive eigenvalue `0 < lam`, then
for any `v₀` with `0 < ⟪u, v₀⟫_ℝ`, every matrix power iterate `(A ^ τ).toEuclideanLin v₀` is
nonzero. -/
theorem pow_toEuclideanLin_ne_zero_of_inner_pos {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {u v₀ : EuclideanSpace ℝ n} {lam : ℝ} (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam)
    (hinner : 0 < ⟪u, v₀⟫_ℝ) (τ : ℕ) :
    (A ^ τ).toEuclideanLin v₀ ≠ 0 := by
  have hpow_inner : ⟪u, (A ^ τ).toEuclideanLin v₀⟫_ℝ = lam ^ τ * ⟪u, v₀⟫_ℝ := by
    induction τ with
    | zero => simp
    | succ k ih =>
      rw [toEuclideanLin_pow_succ, inner_toEuclideanLin_symm hA, hAu, inner_smul_left,
        RCLike.conj_to_real, ih, ← mul_assoc, ← pow_succ']
  intro h0
  rw [h0, inner_zero_right] at hpow_inner
  have hpos : 0 < lam ^ τ * ⟪u, v₀⟫_ℝ := mul_pos (pow_pos hlam τ) hinner
  linarith

/-- **Geometric inner-product convergence of symmetric normalized power iteration**: for a real
symmetric matrix `A` with unit eigenvector `u` (`A u = lam • u`, `0 < lam`, `Δ ≤ lam`) contracting
`{u}ᗮ` by `lam - Δ`, and any unit initial vector `v₀` with `0 < δ ≤ ⟪u, v₀⟫_ℝ`,
`1 - (((lam - Δ) / lam) ^ τ / δ) ^ 2 / 2 ≤ ⟪u, A.normalizedPowerIter τ v₀⟫_ℝ`. -/
theorem one_sub_le_inner_normalizedPowerIter {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {u v₀ : EuclideanSpace ℝ n} {lam Δ δ : ℝ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ ⟪u, v₀⟫_ℝ) (τ : ℕ) :
    1 - (((lam - Δ) / lam) ^ τ / δ) ^ 2 / 2 ≤ ⟪u, A.normalizedPowerIter τ v₀⟫_ℝ := by
  let α : ℝ := ⟪u, v₀⟫_ℝ
  have hα_pos : 0 < α := hδ_pos.trans_le hδ
  let w : EuclideanSpace ℝ n := v₀ - α • u
  have hw_orth : ⟪u, w⟫_ℝ = 0 := by
    simp [w, α, inner_sub_right, inner_smul_right, hu]
  have hv₀_decomp : α • u + w = v₀ := add_sub_cancel _ _
  have hw_norm_le : ‖w‖ ≤ 1 := by
    have horth_u : ⟪α • u, w⟫_ℝ = 0 := by rw [inner_smul_left, hw_orth, mul_zero]
    have hpyth : α ^ 2 + ‖w‖ ^ 2 = 1 := by
      have h1 : ‖α • u + w‖ ^ 2 = 1 := by rw [hv₀_decomp, hv₀, one_pow]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_u,
        norm_smul, Real.norm_eq_abs, hu, mul_one, ← sq, ← sq, sq_abs] at h1
      exact h1
    exact (sq_le_one_iff₀ (norm_nonneg w)).mp (by linarith [sq_nonneg α])
  have hpow_ne : (A ^ τ).toEuclideanLin v₀ ≠ 0 :=
    hA.pow_toEuclideanLin_ne_zero_of_inner_pos hAu hlam hα_pos τ
  obtain ⟨hwτ_orth, hwτ_norm⟩ := pow_orth_and_norm_le hA hAu hΔ_le hcontract hw_orth τ
  let zτ : EuclideanSpace ℝ n := (A ^ τ).toEuclideanLin v₀
  let wτ : EuclideanSpace ℝ n := (A ^ τ).toEuclideanLin w
  let c : ℝ := α * lam ^ τ
  have hc_pos : 0 < c := mul_pos hα_pos (pow_pos hlam τ)
  have hzτ_eq : zτ = c • u + wτ := by
    dsimp only [zτ, wτ, c]
    rw [← hv₀_decomp, map_add, map_smul, pow_eigenvector_apply hAu τ, smul_smul]
  have hzτ_norm_sq : ‖zτ‖ ^ 2 = c ^ 2 + ‖wτ‖ ^ 2 := by
    have horth_c : ⟪c • u, wτ⟫_ℝ = 0 := by rw [inner_smul_left, hwτ_orth, mul_zero]
    rw [hzτ_eq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_c,
      norm_smul, Real.norm_eq_abs, hu, mul_one, ← sq, ← sq, sq_abs]
  have hzτ_norm : ‖zτ‖ = c * √(1 + (‖wτ‖ / c) ^ 2) := by
    have hsq : (c * √(1 + (‖wτ‖ / c) ^ 2)) ^ 2 = ‖zτ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hzτ_norm_sq]
      field_simp [hc_pos.ne']
    exact ((sq_eq_sq₀ (by positivity) (norm_nonneg zτ)).mp hsq).symm
  have hinner_iter : ⟪u, A.normalizedPowerIter τ v₀⟫_ℝ = 1 / √(1 + (‖wτ‖ / c) ^ 2) := by
    rw [normalizedPowerIter_eq_normalize_pow_of_norm_eq_one A τ hv₀ hpow_ne]
    change ⟪u, (‖zτ‖)⁻¹ • zτ⟫_ℝ = _
    rw [inner_smul_right, hzτ_norm]
    rw [hzτ_eq, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one, hwτ_orth, add_zero]
    field_simp [hc_pos.ne']
  have hratio_le : ‖wτ‖ / c ≤ ((lam - Δ) / lam) ^ τ / δ := by
    have hbase_nonneg : 0 ≤ lam - Δ := sub_nonneg.mpr hΔ_le
    have hwτ_le : ‖wτ‖ ≤ (lam - Δ) ^ τ :=
      hwτ_norm.trans ((mul_le_of_le_one_right (pow_nonneg hbase_nonneg τ) hw_norm_le))
    have hc_ge : δ * lam ^ τ ≤ c :=
      mul_le_mul_of_nonneg_right hδ (pow_nonneg hlam.le τ)
    calc
      ‖wτ‖ / c ≤ (lam - Δ) ^ τ / c := div_le_div_of_nonneg_right hwτ_le hc_pos.le
      _ ≤ (lam - Δ) ^ τ / (δ * lam ^ τ) :=
            div_le_div_of_nonneg_left (pow_nonneg hbase_nonneg τ)
              (mul_pos hδ_pos (pow_pos hlam τ)) hc_ge
      _ = ((lam - Δ) / lam) ^ τ / δ := by
            rw [div_pow]
            field_simp [hδ_pos.ne', (pow_pos hlam τ).ne']
  have hsq_le : (‖wτ‖ / c) ^ 2 ≤ (((lam - Δ) / lam) ^ τ / δ) ^ 2 :=
    (sq_le_sq₀ (by positivity) (div_nonneg (pow_nonneg (div_nonneg (sub_nonneg.mpr hΔ_le)
      hlam.le) τ) hδ_pos.le)).mpr hratio_le
  calc
    1 - (((lam - Δ) / lam) ^ τ / δ) ^ 2 / 2 ≤ 1 - (‖wτ‖ / c) ^ 2 / 2 := by linarith
    _ ≤ 1 / √(1 + (‖wτ‖ / c) ^ 2) := one_sub_half_le_inv_sqrt_one_add (sq_nonneg _)
    _ = ⟪u, A.normalizedPowerIter τ v₀⟫_ℝ := hinner_iter.symm

/-- **Geometric Euclidean distance bound for symmetric normalized power iteration**: under the
hypotheses of `Matrix.IsHermitian.one_sub_le_inner_normalizedPowerIter`,
`‖A.normalizedPowerIter τ v₀ - u‖ ≤ ((lam - Δ) / lam) ^ τ / δ`. -/
theorem norm_normalizedPowerIter_sub_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {u v₀ : EuclideanSpace ℝ n} {lam Δ δ : ℝ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ ⟪u, v₀⟫_ℝ) (τ : ℕ) :
    ‖A.normalizedPowerIter τ v₀ - u‖ ≤ ((lam - Δ) / lam) ^ τ / δ := by
  have hpow_ne : (A ^ τ).toEuclideanLin v₀ ≠ 0 :=
    hA.pow_toEuclideanLin_ne_zero_of_inner_pos hAu hlam (hδ_pos.trans_le hδ) τ
  have hnorm_iter : ‖A.normalizedPowerIter τ v₀‖ = 1 :=
    norm_normalizedPowerIter_of_norm_eq_one τ hv₀ hpow_ne
  have hinner := hA.one_sub_le_inner_normalizedPowerIter hu hAu hlam hΔ_le hcontract hv₀ hδ_pos
    hδ τ
  set r := ((lam - Δ) / lam) ^ τ / δ
  have hr_nonneg : 0 ≤ r :=
    div_nonneg (pow_nonneg (div_nonneg (sub_nonneg.mpr hΔ_le) hlam.le) τ) hδ_pos.le
  refine (sq_le_sq₀ (norm_nonneg _) hr_nonneg).mp ?_
  rw [norm_sub_sq_real, hnorm_iter, hu, real_inner_comm]
  linarith

/-- **Geometric eigenvalue-norm estimate for symmetric normalized power iteration**: under the
hypotheses of `Matrix.IsHermitian.norm_normalizedPowerIter_sub_le` with `0 ≤ Δ`,
`|‖A (normalizedPowerIter A τ v₀)‖ - lam| ≤ lam * (((lam - Δ) / lam) ^ τ / δ)`. -/
theorem abs_norm_toEuclideanLin_normalizedPowerIter_sub_le {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {u v₀ : EuclideanSpace ℝ n} {lam Δ δ : ℝ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ : 0 ≤ Δ) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ ⟪u, v₀⟫_ℝ) (τ : ℕ) :
    |‖A.toEuclideanLin (A.normalizedPowerIter τ v₀)‖ - lam| ≤
      lam * (((lam - Δ) / lam) ^ τ / δ) := by
  have hspec : ‖A‖ = lam :=
    hA.l2_opNorm_eq_of_contract_orth hu hAu hΔ hΔ_le hcontract
  have hdist := hA.norm_normalizedPowerIter_sub_le hu hAu hlam hΔ_le hcontract hv₀ hδ_pos hδ τ
  have habs := abs_norm_toEuclideanLin_sub_le_l2_opNorm_mul A
    (v := A.normalizedPowerIter τ v₀) (s := 1) hu hAu hlam.le (Or.inl rfl)
  rw [one_smul, hspec] at habs
  exact habs.trans (mul_le_mul_of_nonneg_left hdist hlam.le)

/-- **Logarithmic inner-product complexity of symmetric normalized power iteration**: if
`(lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2)) ≤ (τ : ℝ)` with `0 < ε₀` and `0 < Δ ≤ lam`,
then `1 - ε₀ / 2 ≤ ⟪u, A.normalizedPowerIter τ v₀⟫_ℝ`. -/
theorem inner_normalizedPowerIter_ge_of_log_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {u v₀ : EuclideanSpace ℝ n} {lam Δ δ ε₀ : ℝ} {τ : ℕ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ : 0 < Δ) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ ⟪u, v₀⟫_ℝ) (hε : 0 < ε₀)
    (hτ : (lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2)) ≤ (τ : ℝ)) :
    1 - ε₀ / 2 ≤ ⟪u, A.normalizedPowerIter τ v₀⟫_ℝ := by
  have hr_le : ((lam - Δ) / lam) ^ τ / δ ≤ √ε₀ :=
    ratio_pow_div_le_sqrt_of_log_le hlam hΔ hΔ_le hε hδ_pos hτ
  have hr_nonneg : 0 ≤ ((lam - Δ) / lam) ^ τ / δ :=
    div_nonneg (pow_nonneg (div_nonneg (sub_nonneg.mpr hΔ_le) hlam.le) τ) hδ_pos.le
  have hr_sq : (((lam - Δ) / lam) ^ τ / δ) ^ 2 ≤ ε₀ := by
    calc
      (((lam - Δ) / lam) ^ τ / δ) ^ 2 ≤ (√ε₀) ^ 2 :=
        (sq_le_sq₀ hr_nonneg (Real.sqrt_nonneg ε₀)).mpr hr_le
      _ = ε₀ := Real.sq_sqrt hε.le
  have hgeom := hA.one_sub_le_inner_normalizedPowerIter hu hAu hlam hΔ_le hcontract hv₀ hδ_pos
    hδ τ
  linarith

/-- **Logarithmic Euclidean distance complexity of symmetric normalized power iteration**: if
`(lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2)) ≤ (τ : ℝ)` with `0 < ε₀` and `0 < Δ ≤ lam`,
then `‖A.normalizedPowerIter τ v₀ - u‖ ≤ √ε₀`. -/
theorem norm_normalizedPowerIter_sub_le_of_log_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {u v₀ : EuclideanSpace ℝ n} {lam Δ δ ε₀ : ℝ} {τ : ℕ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ : 0 < Δ) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ ⟪u, v₀⟫_ℝ) (hε : 0 < ε₀)
    (hτ : (lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2)) ≤ (τ : ℝ)) :
    ‖A.normalizedPowerIter τ v₀ - u‖ ≤ √ε₀ := by
  exact (hA.norm_normalizedPowerIter_sub_le hu hAu hlam hΔ_le hcontract hv₀ hδ_pos hδ τ).trans
    (ratio_pow_div_le_sqrt_of_log_le hlam hΔ hΔ_le hε hδ_pos hτ)

/-- **Logarithmic eigenvalue-norm complexity of symmetric normalized power iteration**: under the
hypotheses of `Matrix.IsHermitian.norm_normalizedPowerIter_sub_le_of_log_le`,
`|‖A (normalizedPowerIter A τ v₀)‖ - lam| ≤ lam * √ε₀`. -/
theorem abs_norm_toEuclideanLin_normalizedPowerIter_sub_le_of_log_le {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {u v₀ : EuclideanSpace ℝ n} {lam Δ δ ε₀ : ℝ} {τ : ℕ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ : 0 < Δ) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ ⟪u, v₀⟫_ℝ) (hε : 0 < ε₀)
    (hτ : (lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2)) ≤ (τ : ℝ)) :
    |‖A.toEuclideanLin (A.normalizedPowerIter τ v₀)‖ - lam| ≤ lam * √ε₀ := by
  exact (hA.abs_norm_toEuclideanLin_normalizedPowerIter_sub_le hu hAu hlam hΔ.le hΔ_le hcontract
    hv₀ hδ_pos hδ τ).trans
    (mul_le_mul_of_nonneg_left (ratio_pow_div_le_sqrt_of_log_le hlam hΔ hΔ_le hε hδ_pos hτ)
      hlam.le)

/-- **Unoriented geometric power iteration convergence**: if `0 < δ ≤ |⟪u, v₀⟫_ℝ|`, there exists a
sign `s ∈ {1, -1}` aligning `s • u` with `A.normalizedPowerIter τ v₀` at geometric rate
`((lam - Δ) / lam) ^ τ / δ`. -/
theorem exists_sign_normalizedPowerIter_of_abs_inner_ge {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {u v₀ : EuclideanSpace ℝ n} {lam Δ δ : ℝ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ : 0 ≤ Δ) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ |⟪u, v₀⟫_ℝ|) (τ : ℕ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      1 - (((lam - Δ) / lam) ^ τ / δ) ^ 2 / 2 ≤ ⟪s • u, A.normalizedPowerIter τ v₀⟫_ℝ ∧
      ‖A.normalizedPowerIter τ v₀ - s • u‖ ≤ ((lam - Δ) / lam) ^ τ / δ ∧
      |‖A.toEuclideanLin (A.normalizedPowerIter τ v₀)‖ - lam| ≤
        lam * (((lam - Δ) / lam) ^ τ / δ) := by
  by_cases hnonneg : 0 ≤ ⟪u, v₀⟫_ℝ
  · have hδ' : δ ≤ ⟪u, v₀⟫_ℝ := by rwa [abs_of_nonneg hnonneg] at hδ
    refine ⟨1, Or.inl rfl, ?_, ?_, ?_⟩
    · simpa only [one_smul] using
        hA.one_sub_le_inner_normalizedPowerIter hu hAu hlam hΔ_le hcontract hv₀ hδ_pos hδ' τ
    · simpa only [one_smul] using
        hA.norm_normalizedPowerIter_sub_le hu hAu hlam hΔ_le hcontract hv₀ hδ_pos hδ' τ
    · exact hA.abs_norm_toEuclideanLin_normalizedPowerIter_sub_le hu hAu hlam hΔ hΔ_le hcontract
        hv₀ hδ_pos hδ' τ
  · have hneg : ⟪u, v₀⟫_ℝ < 0 := lt_of_not_ge hnonneg
    let u' : EuclideanSpace ℝ n := (-1 : ℝ) • u
    have hu' : ‖u'‖ = 1 := by simp [u', hu]
    have hAu' : A.toEuclideanLin u' = lam • u' := by
      simp [u', hAu]
    have hcontract' : ∀ w : EuclideanSpace ℝ n, ⟪u', w⟫_ℝ = 0 →
        ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖ := by
      intro w hw
      apply hcontract w
      simpa [u', inner_smul_left] using hw
    have hδ' : δ ≤ ⟪u', v₀⟫_ℝ := by
      rw [abs_of_neg hneg] at hδ
      simpa [u', inner_smul_left] using hδ
    refine ⟨-1, Or.inr rfl, ?_, ?_, ?_⟩
    · exact hA.one_sub_le_inner_normalizedPowerIter hu' hAu' hlam hΔ_le hcontract' hv₀ hδ_pos
        hδ' τ
    · exact hA.norm_normalizedPowerIter_sub_le hu' hAu' hlam hΔ_le hcontract' hv₀ hδ_pos hδ' τ
    · exact hA.abs_norm_toEuclideanLin_normalizedPowerIter_sub_le hu' hAu' hlam hΔ hΔ_le
        hcontract' hv₀ hδ_pos hδ' τ

/-- **Unoriented logarithmic power iteration convergence**: if `0 < δ ≤ |⟪u, v₀⟫_ℝ|` and
`(lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2)) ≤ (τ : ℝ)`, there exists `s ∈ {1, -1}` with
`1 - ε₀ / 2 ≤ ⟪s • u, v_τ⟫_ℝ`, `‖v_τ - s • u‖ ≤ √ε₀`, and `|‖A v_τ‖ - lam| ≤ lam * √ε₀`. -/
theorem exists_sign_normalizedPowerIter_of_log_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {u v₀ : EuclideanSpace ℝ n} {lam Δ δ ε₀ : ℝ} {τ : ℕ} (hu : ‖u‖ = 1)
    (hAu : A.toEuclideanLin u = lam • u) (hlam : 0 < lam) (hΔ : 0 < Δ) (hΔ_le : Δ ≤ lam)
    (hcontract : ∀ w : EuclideanSpace ℝ n, ⟪u, w⟫_ℝ = 0 →
      ‖A.toEuclideanLin w‖ ≤ (lam - Δ) * ‖w‖)
    (hv₀ : ‖v₀‖ = 1) (hδ_pos : 0 < δ) (hδ : δ ≤ |⟪u, v₀⟫_ℝ|) (hε : 0 < ε₀)
    (hτ : (lam / (2 * Δ)) * Real.log (1 / (ε₀ * δ ^ 2)) ≤ (τ : ℝ)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      1 - ε₀ / 2 ≤ ⟪s • u, A.normalizedPowerIter τ v₀⟫_ℝ ∧
      ‖A.normalizedPowerIter τ v₀ - s • u‖ ≤ √ε₀ ∧
      |‖A.toEuclideanLin (A.normalizedPowerIter τ v₀)‖ - lam| ≤ lam * √ε₀ := by
  obtain ⟨s, hs, hinner, hdist, heig⟩ :=
    hA.exists_sign_normalizedPowerIter_of_abs_inner_ge hu hAu hlam hΔ.le hΔ_le hcontract hv₀
      hδ_pos hδ τ
  have hr_le : ((lam - Δ) / lam) ^ τ / δ ≤ √ε₀ :=
    ratio_pow_div_le_sqrt_of_log_le hlam hΔ hΔ_le hε hδ_pos hτ
  have hr_nonneg : 0 ≤ ((lam - Δ) / lam) ^ τ / δ :=
    div_nonneg (pow_nonneg (div_nonneg (sub_nonneg.mpr hΔ_le) hlam.le) τ) hδ_pos.le
  have hr_sq : (((lam - Δ) / lam) ^ τ / δ) ^ 2 ≤ ε₀ := by
    calc
      (((lam - Δ) / lam) ^ τ / δ) ^ 2 ≤ (√ε₀) ^ 2 :=
        (sq_le_sq₀ hr_nonneg (Real.sqrt_nonneg ε₀)).mpr hr_le
      _ = ε₀ := Real.sq_sqrt hε.le
  exact ⟨s, hs, by linarith, hdist.trans hr_le,
    heig.trans (mul_le_mul_of_nonneg_left hr_le hlam.le)⟩

end IsHermitian

end PSDPowerIteration

/-! ### 3. One-Dimensional Hermitian Top-Eigenvector Perturbation -/

namespace IsHermitian

section TopEigenpair

variable {n 𝕜 : Type*} [Fintype n] [Nonempty n] [RCLike 𝕜]
variable {A : Matrix n n 𝕜}

/-- The matrix index in `n` corresponding to the largest sorted eigenvalue
`hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩` (`= hA.maxEigenvalue`). -/
noncomputable def topEigenIndex (_hA : A.IsHermitian) : n :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩

/-- Definitional expansion of `Matrix.IsHermitian.topEigenIndex`. -/
theorem topEigenIndex_def (hA : A.IsHermitian) :
    hA.topEigenIndex =
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩ := by
  rfl

variable [DecidableEq n]

@[simp]
theorem eigenvalues_topEigenIndex (hA : A.IsHermitian) :
    hA.eigenvalues hA.topEigenIndex = hA.maxEigenvalue := by
  rw [topEigenIndex_def, hA.eigenvalues_apply_equivOfCardEq, hA.maxEigenvalue_def]

/-- The canonical unit eigenvector `hA.eigenvectorBasis hA.topEigenIndex` associated with
`hA.maxEigenvalue`. -/
noncomputable def topEigenvector (hA : A.IsHermitian) : EuclideanSpace 𝕜 n :=
  hA.eigenvectorBasis hA.topEigenIndex

/-- Definitional expansion of `Matrix.IsHermitian.topEigenvector`. -/
theorem topEigenvector_def (hA : A.IsHermitian) :
    hA.topEigenvector = hA.eigenvectorBasis hA.topEigenIndex := by
  rfl

@[simp]
theorem norm_topEigenvector (hA : A.IsHermitian) :
    ‖hA.topEigenvector‖ = 1 := by
  rw [topEigenvector_def]
  exact hA.eigenvectorBasis.norm_eq_one hA.topEigenIndex

/-- Eigenpair equation `A (topEigenvector hA) = maxEigenvalue hA • topEigenvector hA`. -/
theorem toEuclideanLin_topEigenvector (hA : A.IsHermitian) :
    A.toEuclideanLin hA.topEigenvector = (hA.maxEigenvalue : 𝕜) • hA.topEigenvector := by
  rw [topEigenvector_def, hA.toEuclideanLin_eigenvectorBasis, eigenvalues_topEigenIndex]

end TopEigenpair

section TopEigengap

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Nontrivial n] [RCLike 𝕜]
variable {A : Matrix n n 𝕜}

/-- On a nontrivial index type, the spectral gap `hA.eigengap hA.maxEigenvalue hA.topEigenIndex`
coincides with the leading sorted eigenvalue gap `λ₀(A) - λ₁(A)`. -/
theorem eigengap_topEigenIndex (hA : A.IsHermitian) :
    hA.eigengap hA.maxEigenvalue hA.topEigenIndex =
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ - hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  refine le_antisymm ?_ ?_
  · have hne : e ⟨1, Fintype.one_lt_card⟩ ≠ hA.topEigenIndex := by
      rw [topEigenIndex_def]
      exact e.injective.ne (Fin.ne_of_val_ne (by simp))
    have hev : hA.eigenvalues (e ⟨1, Fintype.one_lt_card⟩) =
        hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ :=
      hA.eigenvalues_apply_equivOfCardEq ⟨1, Fintype.one_lt_card⟩
    have hanti : hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ ≤
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hA.eigenvalues₀_antitone (Fin.zero_le _)
    calc
      hA.eigengap hA.maxEigenvalue hA.topEigenIndex
          ≤ |hA.maxEigenvalue - hA.eigenvalues (e ⟨1, Fintype.one_lt_card⟩)| :=
            hA.eigengap_le hA.maxEigenvalue hA.topEigenIndex hne
      _ = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ -
            hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ := by
            rw [hev, hA.maxEigenvalue_def, abs_of_nonneg (sub_nonneg.mpr hanti)]
  · rw [hA.le_eigengap_iff]
    intro j hj
    have hj_symm : e.symm j ≠ ⟨0, Fintype.card_pos⟩ := by
      intro h0
      apply hj
      rw [topEigenIndex_def, ← h0, Equiv.apply_symm_apply]
    have hj_ge_one : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card n)) ≤ e.symm j :=
      Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj_symm)
    have hj_ev : hA.eigenvalues j = hA.eigenvalues₀ (e.symm j) := by
      conv_lhs => rw [← e.apply_symm_apply j]
      exact hA.eigenvalues_apply_equivOfCardEq (e.symm j)
    have hanti₁ : hA.eigenvalues₀ (e.symm j) ≤ hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ :=
      hA.eigenvalues₀_antitone hj_ge_one
    have hanti₀ : hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ ≤
        hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hA.eigenvalues₀_antitone (Fin.zero_le _)
    rw [hj_ev, hA.maxEigenvalue_def, abs_of_nonneg (sub_nonneg.mpr (hanti₁.trans hanti₀))]
    linarith

end TopEigengap

section RealPerturbation

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Residual-to-eigenvector distance bound**: for a real symmetric matrix `A`, an eigenindex
`i₀` separated by `0 < Δ ≤ |λ_{i₀} - λ_j|` for all `j ≠ i₀`, and any unit vector `v`, there
exists `s ∈ {1, -1}` such that `‖v - s • u_{i₀}‖ ≤ √2 * ‖A v - λ_{i₀} • v‖ / Δ`. -/
theorem exists_sign_eigenvector_sub_le_of_gap {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (i₀ : n) {Δ : ℝ} (hΔ_pos : 0 < Δ)
    (hgap : ∀ j ≠ i₀, Δ ≤ |hA.eigenvalues i₀ - hA.eigenvalues j|)
    {v : EuclideanSpace ℝ n} (hv : ‖v‖ = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖v - s • (hA.eigenvectorBasis i₀ : EuclideanSpace ℝ n)‖ ≤
        √2 * ‖A.toEuclideanLin v - (hA.eigenvalues i₀) • v‖ / Δ := by
  let u : EuclideanSpace ℝ n := hA.eigenvectorBasis i₀
  have hu : ‖u‖ = 1 := hA.eigenvectorBasis.norm_eq_one i₀
  have hsin_le : Real.sin (Submodule.vecAngle ℝ v u) ≤
      ‖A.toEuclideanLin v - (hA.eigenvalues i₀) • v‖ / Δ :=
    Matrix.sin_vecAngle_le_norm_sub_smul_div_of_orthonormal A hA.eigenvectorBasis hA.eigenvalues
      hA.toEuclideanLin_eigenvectorBasis hv i₀ (hA.eigenvalues i₀) Δ hΔ_pos hgap
  have hsin_nonneg : 0 ≤ Real.sin (Submodule.vecAngle ℝ v u) := by
    rw [Submodule.vecAngle_def, Submodule.sin_maxPrincipalAngle]
    exact Submodule.projectionGap_nonneg _ _
  let c : ℝ := ⟪v, u⟫_ℝ
  have hc_abs : |c| ≤ 1 := by
    simpa [c, hv, hu] using abs_real_inner_le_norm v u
  have hsin_sq : Real.sin (Submodule.vecAngle ℝ v u) ^ 2 = 1 - c ^ 2 := by
    rw [Submodule.sin_vecAngle_eq ℝ (ne_zero_of_norm_eq_one hv) (ne_zero_of_norm_eq_one hu),
      hv, div_one, Submodule.starProjection_unit_singleton ℝ hu v, norm_sub_sq_real, hv,
      inner_smul_right, real_inner_comm u v, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
      real_inner_comm v u]
    dsimp only [c]
    ring
  let s : ℝ := if 0 ≤ c then 1 else -1
  have hs_cases : s = 1 ∨ s = -1 := by
    dsimp only [s]
    split_ifs <;> simp
  have hs_sq : s ^ 2 = 1 := by rcases hs_cases with h | h <;> simp [h]
  have hs_mul : s * c = |c| := by
    dsimp only [s]
    split_ifs with hc
    · rw [one_mul, abs_of_nonneg hc]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hc)]
  have hdist_sq :
      ‖v - s • u‖ ^ 2 ≤ (√2 * ‖A.toEuclideanLin v - (hA.eigenvalues i₀) • v‖ / Δ) ^ 2 :=
    calc
      ‖v - s • u‖ ^ 2 = 2 * (1 - |c|) := by
        rw [norm_sub_sq_real, hv, inner_smul_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
          sq_abs, hs_sq]
        dsimp only [c]
        linarith [hs_mul]
      _ ≤ 2 * (1 - c ^ 2) := by
        have h1 : 0 ≤ 1 - |c| := by linarith
        have h2 : 0 ≤ |c| := abs_nonneg c
        have h3 : |c| ^ 2 = c ^ 2 := sq_abs c
        nlinarith
      _ = 2 * Real.sin (Submodule.vecAngle ℝ v u) ^ 2 := by rw [hsin_sq]
      _ ≤ 2 * (‖A.toEuclideanLin v - (hA.eigenvalues i₀) • v‖ / Δ) ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ hsin_nonneg (by positivity)).mpr hsin_le) (by norm_num)
      _ = (√2 * ‖A.toEuclideanLin v - (hA.eigenvalues i₀) • v‖ / Δ) ^ 2 := by
        rw [mul_div_assoc, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact ⟨s, hs_cases, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hdist_sq⟩

/-- **Residual-to-eigenvector distance bound via `eigengap`**: on a nontrivial index type, if
`0 < Δ ≤ hA.eigengap (hA.eigenvalues i₀) i₀` and `‖v‖ = 1`, there exists `s ∈ {1, -1}` with
`‖v - s • u_{i₀}‖ ≤ √2 * ‖A v - λ_{i₀} • v‖ / Δ`. -/
theorem exists_sign_eigenvector_sub_le_of_residual [Nontrivial n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) (i₀ : n) {Δ : ℝ} (hΔ_pos : 0 < Δ)
    (hgap : Δ ≤ hA.eigengap (hA.eigenvalues i₀) i₀)
    {v : EuclideanSpace ℝ n} (hv : ‖v‖ = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖v - s • (hA.eigenvectorBasis i₀ : EuclideanSpace ℝ n)‖ ≤
        √2 * ‖A.toEuclideanLin v - (hA.eigenvalues i₀) • v‖ / Δ := by
  exact hA.exists_sign_eigenvector_sub_le_of_gap i₀ hΔ_pos ((hA.le_eigengap_iff _ i₀ Δ).mp hgap) hv

/-- **One-dimensional symmetric top-eigenvector perturbation bound**: for real symmetric matrices
`A, B` on a nonempty index type such that `Δ ≤ hA.maxEigenvalue - hA.eigenvalues i` for all
`i ≠ hA.topEigenIndex` (`0 < Δ`), there exists `s ∈ {1, -1}` such that
`‖hB.topEigenvector - s • hA.topEigenvector‖ ≤ 2 * √2 * ‖A - B‖ / Δ`. -/
theorem exists_sign_topEigenvector_sub_le [Nonempty n] {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {Δ : ℝ} (hΔ_pos : 0 < Δ)
    (hgap : ∀ i ≠ hA.topEigenIndex, Δ ≤ hA.maxEigenvalue - hA.eigenvalues i) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖hB.topEigenvector - s • hA.topEigenvector‖ ≤ 2 * √2 * ‖A - B‖ / Δ := by
  have hgap_abs : ∀ i ≠ hA.topEigenIndex,
      Δ ≤ |hA.eigenvalues hA.topEigenIndex - hA.eigenvalues i| := by
    intro i hi
    rw [hA.eigenvalues_topEigenIndex]
    exact (hgap i hi).trans (le_abs_self _)
  obtain ⟨s, hs, hdist⟩ :=
    hA.exists_sign_eigenvector_sub_le_of_gap hA.topEigenIndex hΔ_pos hgap_abs
      hB.norm_topEigenvector
  rw [← hA.topEigenvector_def, hA.eigenvalues_topEigenIndex] at hdist
  have hres_eq : A.toEuclideanLin hB.topEigenvector - hA.maxEigenvalue • hB.topEigenvector =
      (A - B).toEuclideanLin hB.topEigenvector +
        (hB.maxEigenvalue - hA.maxEigenvalue) • hB.topEigenvector := by
    have hB_ev : B.toEuclideanLin hB.topEigenvector = hB.maxEigenvalue • hB.topEigenvector := by
      simpa using hB.toEuclideanLin_topEigenvector
    rw [map_sub, LinearMap.sub_apply, hB_ev, sub_smul]
    abel
  have hres_le : ‖A.toEuclideanLin hB.topEigenvector - hA.maxEigenvalue • hB.topEigenvector‖ ≤
      2 * ‖A - B‖ := by
    rw [hres_eq]
    have h1 : ‖(A - B).toEuclideanLin hB.topEigenvector‖ ≤ ‖A - B‖ := by
      have h : ‖(A - B).toEuclideanLin hB.topEigenvector‖ ≤ ‖A - B‖ * ‖hB.topEigenvector‖ :=
        (A - B).l2_opNorm_mulVec (WithLp.ofLp hB.topEigenvector)
      rwa [hB.norm_topEigenvector, mul_one] at h
    have h2 : ‖(hB.maxEigenvalue - hA.maxEigenvalue) • hB.topEigenvector‖ ≤ ‖A - B‖ := by
      rw [norm_smul, Real.norm_eq_abs, hB.norm_topEigenvector, mul_one, abs_sub_comm]
      exact hA.abs_maxEigenvalue_sub_le_l2_opNorm hB
    linarith [norm_add_le ((A - B).toEuclideanLin hB.topEigenvector)
      ((hB.maxEigenvalue - hA.maxEigenvalue) • hB.topEigenvector)]
  refine ⟨s, hs, hdist.trans ?_⟩
  calc
    √2 * ‖A.toEuclideanLin hB.topEigenvector - hA.maxEigenvalue • hB.topEigenvector‖ / Δ
        ≤ √2 * (2 * ‖A - B‖) / Δ :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hres_le (Real.sqrt_nonneg 2)) hΔ_pos.le
    _ = 2 * √2 * ‖A - B‖ / Δ := by ring

/-- **One-dimensional symmetric top-eigenvector perturbation bound via `eigengap`**: on a
nontrivial index type, if `0 < Δ ≤ hA.eigengap hA.maxEigenvalue hA.topEigenIndex`, there exists
`s ∈ {1, -1}` with
`‖hB.topEigenvector - s • hA.topEigenvector‖ ≤ 2 * √2 * ‖A - B‖ / Δ`. -/
theorem exists_sign_topEigenvector_sub_le_of_eigengap [Nontrivial n] {A B : Matrix n n ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {Δ : ℝ} (hΔ_pos : 0 < Δ)
    (hgap : Δ ≤ hA.eigengap hA.maxEigenvalue hA.topEigenIndex) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖hB.topEigenvector - s • hA.topEigenvector‖ ≤ 2 * √2 * ‖A - B‖ / Δ := by
  refine hA.exists_sign_topEigenvector_sub_le hB hΔ_pos fun i hi ↦ ?_
  have hle := ((hA.le_eigengap_iff hA.maxEigenvalue hA.topEigenIndex Δ).mp hgap) i hi
  rwa [abs_of_nonneg (sub_nonneg.mpr (hA.eigenvalues_le_maxEigenvalue i))] at hle

end RealPerturbation

end IsHermitian

/-! ### 4. Perturbation Sharpness Example -/

section Witnesses

/-- Sharpness witness on `A = Matrix.diagonal ![4, 1]` showing that the `√2` constant in
`Matrix.IsHermitian.exists_sign_eigenvector_sub_le_of_residual` is attained with exact equality
for both signs `s ∈ {1, -1}` when `v` is the second unit eigenvector. -/
theorem IsHermitian.residual_perturbation_sharp_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    ∃ (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin 2)),
      A.PosSemidef ∧
      hA.maxEigenvalue = 4 ∧
      hA.eigengap hA.maxEigenvalue hA.topEigenIndex = 3 ∧
      ‖v‖ = 1 ∧
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
        ‖v - s • hA.topEigenvector‖ =
          √2 * ‖A.toEuclideanLin v - (hA.eigenvalues hA.topEigenIndex) • v‖ /
            hA.eigengap (hA.eigenvalues hA.topEigenIndex) hA.topEigenIndex := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  have hPSD : A.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  let hA := hPSD.isHermitian
  have htr : A.trace = 5 := by
    simp [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  have hdet : A.det = 4 := by
    simp [A, Matrix.det_diagonal, Fin.prod_univ_two]
  have hsqrt : Real.sqrt ((5 : ℝ) ^ 2 - 4 * 4) = 3 := by
    rw [show (5 : ℝ) ^ 2 - 4 * 4 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : hA.maxEigenvalue = 4 := by
    have h := hA.maxEigenvalue_fin_two
    simp only [RCLike.re_to_real, htr, hdet] at h
    rw [hsqrt] at h
    linarith
  have hmin : hA.minEigenvalue = 1 := by
    have h := hA.minEigenvalue_fin_two
    simp only [RCLike.re_to_real, htr, hdet] at h
    rw [hsqrt] at h
    linarith
  have hev1 : hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ = 1 := by
    have h := hA.minEigenvalue_eq_eigenvalues₀_last
    simpa [Fintype.card_fin] using h.symm.trans hmin
  have hgap : hA.eigengap hA.maxEigenvalue hA.topEigenIndex = 3 := by
    rw [hA.eigengap_topEigenIndex, ← hA.maxEigenvalue_def, hmax, hev1]
    norm_num
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))
  let j₁ : Fin 2 := e ⟨1, Fintype.one_lt_card⟩
  let v : EuclideanSpace ℝ (Fin 2) := hA.eigenvectorBasis j₁
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one j₁
  have hj₁_ne : j₁ ≠ hA.topEigenIndex := by
    rw [hA.topEigenIndex_def]
    exact e.injective.ne (by decide)
  have horth : ⟪v, hA.topEigenvector⟫_ℝ = 0 := by
    rw [hA.topEigenvector_def]
    exact hA.eigenvectorBasis.inner_eq_zero hj₁_ne
  have hj₁_ev : hA.eigenvalues j₁ = 1 := by
    dsimp only [j₁, e]
    rw [hA.eigenvalues_apply_equivOfCardEq, hev1]
  have hres : ‖A.toEuclideanLin v - hA.maxEigenvalue • v‖ = 3 := by
    have hAv : A.toEuclideanLin v = (1 : ℝ) • v := by
      dsimp only [v]
      rw [hA.toEuclideanLin_eigenvectorBasis j₁, hj₁_ev]
      simp
    rw [hAv, hmax, ← sub_smul, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
    norm_num
  refine ⟨hA, v, hPSD, hmax, hgap, hv_norm, fun s hs ↦ ?_⟩
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdist : ‖v - s • hA.topEigenvector‖ = √2 := by
    have hsq : ‖v - s • hA.topEigenvector‖ ^ 2 = (√2) ^ 2 := by
      rw [norm_sub_sq_real, hv_norm, inner_smul_right, horth, mul_zero, mul_zero, sub_zero,
        norm_smul, Real.norm_eq_abs, hA.norm_topEigenvector, mul_one, sq_abs, hs_sq,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq
  rw [hA.eigenvalues_topEigenIndex, hdist, hres, hgap]
  ring

end Witnesses

end Matrix
