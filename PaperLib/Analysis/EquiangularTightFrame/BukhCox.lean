module

public import PaperLib.Analysis.EquiangularTightFrame.CoherenceBounds

import Mathlib.Analysis.RCLike.Lemmas

/-!
# Base Cases and Sharpness for the Bukh–Cox Coherence Bound

Base cases and hypothesis-sharpness results for the Bukh–Cox worst-case pairwise coherence lower
bound (Boris Bukh and Christopher Cox, *Israel Journal of Mathematics* 238(1):359–388, 2020,
Theorem 2) for `n > d` unit vectors in a `d`-dimensional inner product space over an `RCLike`
scalar field `𝕜` (`ℝ` or `ℂ`): the simplex excess specialization `n = d + 1`, the one-dimensional
specialization `d = 1`, zero coherence for orthonormal families, and a sharpness counterexample at
`n = d = 2`.

## Main declarations

- `InnerProductSpace.bukh_cox_bound_succ_finrank`: proof for `n = Module.finrank 𝕜 H + 1`,
  reducing the Bukh–Cox ratio to `1 / d` via `welch_first_order_bound`.
- `InnerProductSpace.bukh_cox_bound_finrank_eq_one`: proof when `Module.finrank 𝕜 H = 1` and
  `1 < n`, showing `maxCoherence 𝕜 _ τ = 1` and verifying that the Bukh–Cox ratio is at most `1`.
- `InnerProductSpace.maxCoherence_eq_zero_of_orthonormal`: any orthonormal family of `n > 1`
  vectors has `maxCoherence = 0`.
- `InnerProductSpace.bukh_cox_sharpness_le_finrank`: sharpness witness on
  `EuclideanSpace ℝ (Fin 2)` (`n = d = 2`) with `maxCoherence ℝ _ τ = 0`, refuting any positive
  coherence lower bound when the strict excess hypothesis `d < n` is relaxed to `d ≤ n`.

## References

* K. Mahesh Krishna, *Discrete and Continuous Welch Bounds for Banach Spaces with Applications*,
  arXiv:2201.00980 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Module
open scoped ComplexConjugate InnerProductSpace

namespace InnerProductSpace

/-! ### Base cases and hypothesis sharpness -/

private lemma rcLike_finrank_eq_one_or_two (𝕜 : Type*) [RCLike 𝕜] :
    Module.finrank ℝ 𝕜 = 1 ∨ Module.finrank ℝ 𝕜 = 2 := by
  have hpos : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  have hle : Module.finrank ℝ 𝕜 ≤ 2 := RCLike.finrank_le_two 𝕜
  omega

/-- Base case `n = Module.finrank 𝕜 H + 1` of the Bukh–Cox coherence inequality: for excess
`q = 1`, the Bukh–Cox bound simplifies to `1 / d` and follows from the first-order Welch bound. -/
theorem bukh_cox_bound_succ_finrank {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] {n : ℕ}
    (hd : 0 < Module.finrank 𝕜 H) (hn_eq : n = Module.finrank 𝕜 H + 1)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    let d := Module.finrank 𝕜 H
    let q : ℝ := (n : ℝ) - (d : ℝ)
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    let Z : ℝ := (gerzonBound 𝕜 (n - d) : ℝ)
    (Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) = 1 / (d : ℝ)) ∧
      Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) ≤
        maxCoherence 𝕜 (by omega) τ := by
  intro d q m Z
  have hsub : n - d = 1 := by omega
  have hZ : Z = 1 := by simp [Z, hsub]
  have hq : q = 1 := by
    dsimp [q, d]
    rw [hn_eq]
    push_cast
    ring
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlhs : Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) = 1 / (d : ℝ) := by
    rw [hZ, hq, sub_self, mul_zero, zero_mul, add_zero, mul_one]
    have hn_sub : (n : ℝ) - 1 = (d : ℝ) := by
      dsimp [d]
      rw [hn_eq]
      push_cast
      ring
    rw [hn_sub]
  refine ⟨hlhs, ?_⟩
  rw [hlhs]
  have hwelch := welch_first_order_bound (𝕜 := 𝕜) hd (by omega) (by omega) τ hunit
  have hrad : ((n : ℝ) - (d : ℝ)) / ((d : ℝ) * ((n : ℝ) - 1)) = (1 / (d : ℝ)) ^ 2 := by
    have hd_ne : (finrank 𝕜 H : ℝ) ≠ 0 := hd_pos.ne'
    dsimp [d]
    rw [hn_eq]
    push_cast
    field_simp [hd_ne]
    ring
  rw [hrad, Real.sqrt_sq (by positivity)] at hwelch
  exact hwelch

/-- One-dimensional base case `Module.finrank 𝕜 H = 1` (`1 < n`) of the Bukh–Cox coherence
inequality: every pair of unit vectors in a one-dimensional space has inner-product magnitude `1`,
while the Bukh–Cox lower bound never exceeds `1`. -/
theorem bukh_cox_bound_finrank_eq_one {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H] {n : ℕ}
    (hd1 : Module.finrank 𝕜 H = 1) (hn : 1 < n)
    (τ : Fin n → H) (hunit : ∀ j, ‖τ j‖ = 1) :
    let d := Module.finrank 𝕜 H
    let q : ℝ := (n : ℝ) - (d : ℝ)
    let m : ℝ := (Module.finrank ℝ 𝕜 : ℝ) / 2
    let Z : ℝ := (gerzonBound 𝕜 (n - d) : ℝ)
    maxCoherence 𝕜 hn τ = 1 ∧
      Z / ((n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z) ≤ maxCoherence 𝕜 hn τ := by
  intro d q m Z
  have hcoh : maxCoherence 𝕜 hn τ = 1 := by
    apply le_antisymm
    · rw [maxCoherence_le_iff]
      intro j k _
      calc
        ‖⟪τ j, τ k⟫_𝕜‖ ≤ ‖τ j‖ * ‖τ k‖ := norm_inner_le_norm (τ j) (τ k)
        _ = 1 := by rw [hunit j, hunit k, mul_one]
    · let e := stdOrthonormalBasis 𝕜 H
      let idx0 : Fin (Module.finrank 𝕜 H) := ⟨0, by omega⟩
      have huniq : (Finset.univ : Finset (Fin (Module.finrank 𝕜 H))) = {idx0} := by
        ext ⟨i, hi⟩
        simp [idx0, Fin.ext_iff]; omega
      have hcoord : ∀ j : Fin n, ‖e.repr (τ j) idx0‖ = 1 := fun j ↦ by
        have hsq : ‖e.repr (τ j)‖ ^ 2 = 1 := by
          rw [LinearIsometryEquiv.norm_map, hunit j, one_pow]
        rw [EuclideanSpace.norm_sq_eq, huniq, Finset.sum_singleton] at hsq
        have h := congrArg Real.sqrt hsq
        simpa [Real.sqrt_sq (norm_nonneg _)] using h
      let j0 : Fin n := ⟨0, by omega⟩
      let j1 : Fin n := ⟨1, by omega⟩
      have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
      have hnorm01 : ‖⟪τ j0, τ j1⟫_𝕜‖ = 1 := by
        rw [← e.repr.inner_map_map (τ j0) (τ j1)]
        simp only [PiLp.inner_apply, RCLike.inner_apply, huniq, Finset.sum_singleton, norm_mul,
          RCLike.norm_conj, hcoord j0, hcoord j1, mul_one]
      rw [← hnorm01]
      exact norm_inner_le_maxCoherence hn τ hj01
  refine ⟨hcoh, ?_⟩
  rw [hcoh]
  have hsub_cast : ((n - d : ℕ) : ℝ) = q := by
    dsimp [q, d]; rw [Nat.cast_sub (by omega)]
  have hZ_eq : Z = q + m * q * (q - 1) := by
    dsimp [Z, m]
    rw [cast_gerzonBound, hsub_cast]
  have hn_q : (n : ℝ) = q + 1 := by
    dsimp [q, d]; rw [hd1]; push_cast; ring
  have hq_ge1 : (1 : ℝ) ≤ q := by
    dsimp [q, d]; rw [hd1]; push_cast
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm_cases := rcLike_finrank_eq_one_or_two 𝕜
  have hm_pos : 0 < m := by
    rcases hm_cases with h1 | h2
    · simp [m, h1]
    · simp [m, h2]
  have hsqrt_gt1 : 1 ≤ Real.sqrt (m⁻¹ + q) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    rcases hm_cases with h1 | h2
    · have hm_val : m = 1 / 2 := by simp [m, h1]
      rw [hm_val]; linarith
    · have hm_val : m = 1 := by simp [m, h2]
      rw [hm_val]; linarith
  have hden_pos : 0 < (n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) - Z := by
    have hmul_ge : m * (q - 1) ≤ m * (q - 1) * Real.sqrt (m⁻¹ + q) :=
      le_mul_of_one_le_right (mul_nonneg hm_pos.le (by linarith)) hsqrt_gt1
    rw [hn_q, hZ_eq]
    nlinarith
  rw [div_le_one hden_pos]
  suffices h2Z : 2 * Z ≤ (n : ℝ) * (1 + m * (q - 1) * Real.sqrt (m⁻¹ + q)) by linarith
  rw [hn_q, hZ_eq]
  rcases eq_or_lt_of_le (show 1 ≤ n - 1 by omega) with hq1_nat | hq2_nat
  · have hq1 : q = 1 := by
      dsimp [q, d]; rw [hd1]
      have : n = 2 := by omega
      rw [this]; norm_num
    rw [hq1]; norm_num
  · have hq2 : (2 : ℝ) ≤ q := by
      dsimp [q, d]; rw [hd1]; push_cast
      have : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
      linarith
    have hq1_pos : 0 < q - 1 := by linarith
    suffices hcore : 1 + 2 * m * q ≤ m * (q + 1) * Real.sqrt (m⁻¹ + q) by
      have hmul := mul_le_mul_of_nonneg_left hcore hq1_pos.le
      nlinarith
    have hlhs_nonneg : 0 ≤ 1 + 2 * m * q := by positivity
    have hrhs_nonneg : 0 ≤ m * (q + 1) * Real.sqrt (m⁻¹ + q) := by positivity
    rw [← Real.sqrt_sq hlhs_nonneg, ← Real.sqrt_sq hrhs_nonneg]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    rcases hm_cases with h1 | h2
    · have hm_val : m = 1 / 2 := by simp [m, h1]
      rw [hm_val]
      have hdiff : (1 / 2 * (q + 1)) ^ 2 * ((1 / 2 : ℝ)⁻¹ + q) - (1 + 2 * (1 / 2) * q) ^ 2 =
          (1 / 4) * (q - 2) * (q + 1) ^ 2 := by ring
      have hnonneg : 0 ≤ (1 / 4) * (q - 2) * (q + 1) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
      linarith
    · have hm_val : m = 1 := by simp [m, h2]
      rw [hm_val]
      have hdiff : (1 * (q + 1)) ^ 2 * ((1 : ℝ)⁻¹ + q) - (1 + 2 * 1 * q) ^ 2 =
          q * ((q - 2) * (q + 1) + 1) := by ring
      have hnonneg : 0 ≤ q * ((q - 2) * (q + 1) + 1) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith

/-- Any orthonormal family of `n > 1` vectors has zero maximum pairwise coherence. -/
theorem maxCoherence_eq_zero_of_orthonormal {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {n : ℕ} (hn : 1 < n) {τ : Fin n → H}
    (hτ : Orthonormal 𝕜 τ) : maxCoherence 𝕜 hn τ = 0 := by
  apply le_antisymm _ (maxCoherence_nonneg 𝕜 hn τ)
  rw [maxCoherence_le_iff]
  intro j k hjk
  rw [hτ.2 hjk, norm_zero]

/-- Hypothesis-sharpness counterexample for the Bukh–Cox coherence bound: on
`EuclideanSpace ℝ (Fin 2)` (`d = 2`), the standard orthonormal basis (`n = 2 = d`) consists of
unit vectors with `maxCoherence = 0`, showing that no positive worst-case coherence lower bound
holds when `Module.finrank 𝕜 H < n` is weakened to `Module.finrank 𝕜 H ≤ n`. -/
theorem bukh_cox_sharpness_le_finrank :
    let H := EuclideanSpace ℝ (Fin 2)
    let τ : Fin 2 → H := fun j ↦ EuclideanSpace.basisFun (Fin 2) ℝ j
    0 < Module.finrank ℝ H ∧
      Module.finrank ℝ H ≤ 2 ∧
      (∀ j, ‖τ j‖ = 1) ∧
      maxCoherence ℝ (by decide : 1 < 2) τ = 0 := by
  refine ⟨?_, ?_, fun j ↦ (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 j, ?_⟩
  · rw [finrank_euclideanSpace_fin]; decide
  · rw [finrank_euclideanSpace_fin]
  · exact maxCoherence_eq_zero_of_orthonormal (by decide : 1 < 2)
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal

end InnerProductSpace
