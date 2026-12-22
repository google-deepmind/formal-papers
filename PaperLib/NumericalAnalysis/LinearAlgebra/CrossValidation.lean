module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Squared-Parameter Tikhonov Regularization, Tall SVDs, and Generalized Cross-Validation

This module develops the variational, spectral, and trace-based theory of squared-parameter
Tikhonov regularization and generalized cross-validation (GCV / weighted GCV) for overdetermined
and projected `(k + 1) × k` rectangular linear systems:

1. **Squared-parameter damped Tikhonov operator (`Matrix.dampedTikhonovMatrix`)**: the operator
   `(Hᴴ * H + ((lam ^ 2 : ℝ) : 𝕜) • 1)⁻¹ * Hᴴ` over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`), evenness in
   `lam`, collapse to `H.pinv` at `lam = 0` under full column rank (`Function.Injective H.mulVec`),
   push-through duality, unique minimization of
   `y ↦ ‖d - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2` for `lam ≠ 0`, unique minimization of
   `y ↦ ‖d - H.toEuclideanLin y‖ ^ 2` at `lam = 0` when `H.mulVec` is injective, and
   punctured-neighborhood convergence to `H.pinv` as `lam → 0`.
2. **Tall `(k + 1) × k` full singular value decomposition (`Matrix.tallDiag`,
   `Matrix.IsTallFullSVD`)**: rectangular `(k + 1) × k` diagonal matrices `tallDiag σ`, full
   orthogonal factorization `H = U * tallDiag σ * Vᵀ` (`U ∈ O(k + 1)`, `V ∈ O(k)`), universal
   existence `exists_isTallFullSVD`, and exact spectral filter-factor formulas for the damped Gram
   matrix, its inverse, `H.dampedTikhonovMatrix lam`, its vector action, residual norm squared
   (including `β • e_0`), and the weighted influence trace together with `1 ≤ Matrix.trace (...)`
   whenever `lam ≠ 0` and `ω ≤ 1`.
3. **Weighted and standard generalized cross-validation (`Matrix.weightedGCV`,
   `Matrix.standardGCV`)**: general rectangular GCV functionals, nonnegativity, evenness, quadratic
   scaling, exact `(k + 1) × k` SVD spectral closed forms for arbitrary `d` and for
   `β • EuclideanSpace.single 0 1`, and intrinsic strict positivity when `0 < k`, `d ≠ 0`,
   `lam ≠ 0`, and `ω ≤ 1`.

## Main declarations

- `Matrix.dampedTikhonovMatrix`, `Matrix.isLeast_dampedTikhonovObjective`,
  `Matrix.dampedTikhonovObjective_eq_iff`, `Matrix.isLeast_norm_sub_sq_dampedTikhonovMatrix_zero`,
  `Matrix.norm_sub_sq_eq_dampedTikhonovMatrix_zero_iff`.
- `Matrix.tallDiag`, `Matrix.IsTallFullSVD`, `Matrix.exists_isTallFullSVD`,
  `Matrix.dampedTikhonovMatrix_eq_of_isTallFullSVD`,
  `Matrix.norm_one_sub_mul_dampedTikhonovMatrix_smul_single_zero_sq_of_isTallFullSVD`,
  `Matrix.trace_one_sub_smul_mul_dampedTikhonovMatrix_of_isTallFullSVD`,
  `Matrix.one_le_trace_one_sub_smul_mul_dampedTikhonovMatrix`.
- `Matrix.weightedGCV`, `Matrix.standardGCV`, `Matrix.weightedGCV_eq_of_isTallFullSVD`,
  `Matrix.weightedGCV_smul_single_zero_eq_of_isTallFullSVD`, `Matrix.weightedGCV_pos`,
  `Matrix.standardGCV_pos`.

## References

* Ariana N. Brown, Julianne Chung, James G. Nagy, Malena Sabaté Landman, *Inner Product Free
  Krylov Methods for Large-Scale Inverse Problems*, arXiv:2409.05239 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix ComplexOrder InnerProductSpace Topology

namespace Matrix

/-! ### 1. Squared-parameter damped Tikhonov regularization -/

/-- For `lam ≠ 0`, the damped Gram matrix `Hᴴ * H + ((lam ^ 2 : ℝ) : 𝕜) • 1` is Hermitian positive
definite. -/
theorem posDef_conjTranspose_mul_self_add_sq_smul_one {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Finite n] [DecidableEq n] (H : Matrix m n 𝕜) {lam : ℝ} (hlam : lam ≠ 0) :
    (Hᴴ * H + ((lam ^ 2 : ℝ) : 𝕜) • 1).PosDef :=
  posDef_conjTranspose_mul_self_add_smul_one H (sq_pos_of_ne_zero hlam)

section DampedTikhonovDefs

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The *squared-parameter damped Tikhonov operator*
`(Hᴴ * H + ((lam ^ 2 : ℝ) : 𝕜) • 1)⁻¹ * Hᴴ : Matrix n m 𝕜` associated with `H : Matrix m n 𝕜` and
regularization parameter `lam : ℝ`. -/
@[expose] noncomputable def dampedTikhonovMatrix (H : Matrix m n 𝕜) (lam : ℝ) : Matrix n m 𝕜 :=
  (Hᴴ * H + ((lam ^ 2 : ℝ) : 𝕜) • 1)⁻¹ * Hᴴ

/-- Definitional formula for `Matrix.dampedTikhonovMatrix`. -/
theorem dampedTikhonovMatrix_def (H : Matrix m n 𝕜) (lam : ℝ) :
    H.dampedTikhonovMatrix lam = (Hᴴ * H + ((lam ^ 2 : ℝ) : 𝕜) • 1)⁻¹ * Hᴴ := rfl

/-- `H.dampedTikhonovMatrix lam` equals `H.tikhonovMatrix (lam ^ 2)`. -/
theorem dampedTikhonovMatrix_eq_tikhonovMatrix (H : Matrix m n 𝕜) (lam : ℝ) :
    H.dampedTikhonovMatrix lam = H.tikhonovMatrix (lam ^ 2) := by
  rw [dampedTikhonovMatrix_def, tikhonovMatrix_def]

/-- The squared-parameter Tikhonov operator of the zero matrix vanishes for every `lam : ℝ`. -/
@[simp, grind =] theorem dampedTikhonovMatrix_zero_left (lam : ℝ) :
    (0 : Matrix m n 𝕜).dampedTikhonovMatrix lam = 0 := by
  rw [dampedTikhonovMatrix_eq_tikhonovMatrix, tikhonovMatrix_zero_matrix]

/-- Evenness of the squared-parameter Tikhonov operator: replacing `lam` by `-lam` leaves
`H.dampedTikhonovMatrix` unchanged. -/
@[simp, grind =] theorem dampedTikhonovMatrix_neg (H : Matrix m n 𝕜) (lam : ℝ) :
    H.dampedTikhonovMatrix (-lam) = H.dampedTikhonovMatrix lam := by
  rw [dampedTikhonovMatrix_def, dampedTikhonovMatrix_def, neg_sq]

/-- When `H.mulVec` is injective (full column rank), the undamped operator
`H.dampedTikhonovMatrix 0` coincides with the Moore–Penrose pseudoinverse `H.pinv`. -/
theorem dampedTikhonovMatrix_zero_of_mulVec_injective {H : Matrix m n 𝕜}
    (hH : Function.Injective H.mulVec) :
    H.dampedTikhonovMatrix 0 = H.pinv := by
  rw [dampedTikhonovMatrix_def, pinv_eq_of_mulVec_injective hH]; simp

/-- For `lam ≠ 0`, the damped Gram matrix `Hᴴ * H + ((lam ^ 2 : ℝ) : 𝕜) • 1` is nonsingular. -/
theorem isUnit_conjTranspose_mul_self_add_sq_smul_one (H : Matrix m n 𝕜) {lam : ℝ}
    (hlam : lam ≠ 0) :
    IsUnit (Hᴴ * H + ((lam ^ 2 : ℝ) : 𝕜) • 1) :=
  isUnit_conjTranspose_mul_self_add_smul_one H (sq_pos_of_ne_zero hlam)

/-- As `lam → 0` through `𝓝[≠] 0`, `H.dampedTikhonovMatrix lam` converges to `H.pinv`. -/
theorem tendsto_dampedTikhonovMatrix_nhdsWithin_ne_zero (H : Matrix m n 𝕜) :
    Tendsto (fun lam : ℝ ↦ H.dampedTikhonovMatrix lam) (𝓝[≠] 0) (𝓝 H.pinv) := by
  have hsq : Tendsto (fun lam : ℝ ↦ lam ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall
      fun lam hlam ↦ Set.mem_Ioi.mpr (sq_pos_of_ne_zero hlam)⟩
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, dampedTikhonovMatrix_eq_tikhonovMatrix] using
    (tendsto_tikhonovMatrix_nhdsWithin_zero H).comp hsq

end DampedTikhonovDefs

section DampedTikhonovOptimality

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Push-through identity for squared-parameter Tikhonov regularization.** For `lam ≠ 0`,
`H.dampedTikhonovMatrix lam = Hᴴ * (H * Hᴴ + ((lam ^ 2 : ℝ) : 𝕜) • 1)⁻¹`. -/
theorem dampedTikhonovMatrix_eq_conjTranspose_mul_inv (H : Matrix m n 𝕜) {lam : ℝ}
    (hlam : lam ≠ 0) :
    H.dampedTikhonovMatrix lam = Hᴴ * (H * Hᴴ + ((lam ^ 2 : ℝ) : 𝕜) • 1)⁻¹ := by
  rw [dampedTikhonovMatrix_eq_tikhonovMatrix]
  exact tikhonovMatrix_eq_conjTranspose_mul_inv H (sq_pos_of_ne_zero hlam)

/-- **Exact quadratic excess identity for squared-parameter Tikhonov regularization.** For
`lam ≠ 0` and `y_lam := (H.dampedTikhonovMatrix lam).toEuclideanLin d`, every
`y : EuclideanSpace 𝕜 n` satisfies
`(‖d - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2) -
  (‖d - H.toEuclideanLin y_lam‖ ^ 2 + lam ^ 2 * ‖y_lam‖ ^ 2) =
  ‖H.toEuclideanLin (y - y_lam)‖ ^ 2 + lam ^ 2 * ‖y - y_lam‖ ^ 2`. -/
theorem dampedTikhonovObjective_sub_dampedTikhonovMatrix (H : Matrix m n 𝕜)
    (d : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : lam ≠ 0) (y : EuclideanSpace 𝕜 n) :
    let y_lam := (H.dampedTikhonovMatrix lam).toEuclideanLin d
    (‖d - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2) -
        (‖d - H.toEuclideanLin y_lam‖ ^ 2 + lam ^ 2 * ‖y_lam‖ ^ 2) =
      ‖H.toEuclideanLin (y - y_lam)‖ ^ 2 + lam ^ 2 * ‖y - y_lam‖ ^ 2 := by
  intro y_lam
  have hid := tikhonovObjective_sub_tikhonovMatrix H d (sq_pos_of_ne_zero hlam) y
  dsimp only at hid
  rw [tikhonovObjective_def, tikhonovObjective_def, ← dampedTikhonovMatrix_eq_tikhonovMatrix,
    norm_sub_rev (H.toEuclideanLin y) d, norm_sub_rev (H.toEuclideanLin y_lam) d] at hid
  exact hid

/-- **Global optimality of `(H.dampedTikhonovMatrix lam).toEuclideanLin d`.** For `lam ≠ 0`,
`y_lam = (H.dampedTikhonovMatrix lam).toEuclideanLin d` minimizes
`y ↦ ‖d - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2` over `EuclideanSpace 𝕜 n`. -/
theorem isLeast_dampedTikhonovObjective (H : Matrix m n 𝕜) (d : EuclideanSpace 𝕜 m) {lam : ℝ}
    (hlam : lam ≠ 0) :
    IsLeast (Set.range fun y : EuclideanSpace 𝕜 n ↦
        ‖d - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2)
      (‖d - H.toEuclideanLin ((H.dampedTikhonovMatrix lam).toEuclideanLin d)‖ ^ 2 +
        lam ^ 2 * ‖(H.dampedTikhonovMatrix lam).toEuclideanLin d‖ ^ 2) := by
  have h := isLeast_tikhonovObjective H d (sq_pos_of_ne_zero hlam)
  have hfun : H.tikhonovObjective d (lam ^ 2) =
      fun y : EuclideanSpace 𝕜 n ↦ ‖d - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 := by
    ext y; rw [tikhonovObjective_def, norm_sub_rev]
  rwa [hfun, ← dampedTikhonovMatrix_eq_tikhonovMatrix] at h

/-- **Uniqueness of the damped Tikhonov minimizer.** For `lam ≠ 0`, a vector
`y : EuclideanSpace 𝕜 n` attains the minimum of
`y ↦ ‖d - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2` if and only if
`y = (H.dampedTikhonovMatrix lam).toEuclideanLin d`. -/
theorem dampedTikhonovObjective_eq_iff (H : Matrix m n 𝕜) (d : EuclideanSpace 𝕜 m) {lam : ℝ}
    (hlam : lam ≠ 0) (y : EuclideanSpace 𝕜 n) :
    ‖d - H.toEuclideanLin y‖ ^ 2 + lam ^ 2 * ‖y‖ ^ 2 =
      ‖d - H.toEuclideanLin ((H.dampedTikhonovMatrix lam).toEuclideanLin d)‖ ^ 2 +
        lam ^ 2 * ‖(H.dampedTikhonovMatrix lam).toEuclideanLin d‖ ^ 2 ↔
      y = (H.dampedTikhonovMatrix lam).toEuclideanLin d := by
  simpa only [tikhonovObjective_def, norm_sub_rev _ d,
    ← dampedTikhonovMatrix_eq_tikhonovMatrix] using
    tikhonovObjective_eq_iff H d (sq_pos_of_ne_zero hlam) y

/-- When `H.mulVec` is injective, `(H.dampedTikhonovMatrix 0).toEuclideanLin d` equals
`H.pinv.toEuclideanLin d`. -/
theorem dampedTikhonovMatrix_zero_toEuclideanLin_of_mulVec_injective {H : Matrix m n 𝕜}
    (hH : Function.Injective H.mulVec) (d : EuclideanSpace 𝕜 m) :
    (H.dampedTikhonovMatrix 0).toEuclideanLin d = H.pinv.toEuclideanLin d := by
  rw [dampedTikhonovMatrix_zero_of_mulVec_injective hH]

/-- **Undamped full-column-rank least-squares optimality.** When `H.mulVec` is injective,
`(H.dampedTikhonovMatrix 0).toEuclideanLin d` minimizes `y ↦ ‖d - H.toEuclideanLin y‖ ^ 2` over
`EuclideanSpace 𝕜 n`. -/
theorem isLeast_norm_sub_sq_dampedTikhonovMatrix_zero {H : Matrix m n 𝕜}
    (hH : Function.Injective H.mulVec) (d : EuclideanSpace 𝕜 m) :
    IsLeast (Set.range fun y : EuclideanSpace 𝕜 n ↦ ‖d - H.toEuclideanLin y‖ ^ 2)
      (‖d - H.toEuclideanLin ((H.dampedTikhonovMatrix 0).toEuclideanLin d)‖ ^ 2) := by
  refine ⟨⟨(H.dampedTikhonovMatrix 0).toEuclideanLin d, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  dsimp only
  rw [dampedTikhonovMatrix_zero_of_mulVec_injective hH, norm_sub_rev d, norm_sub_rev d]
  exact pow_le_pow_left₀ (norm_nonneg _) (isLeastSquaresSol_pinv H d y) 2

/-- **Uniqueness of the undamped full-column-rank least-squares minimizer.** When `H.mulVec` is
injective, a vector `y : EuclideanSpace 𝕜 n` attains the minimum squared residual
`‖d - H.toEuclideanLin ((H.dampedTikhonovMatrix 0).toEuclideanLin d)‖ ^ 2` if and only if
`y = (H.dampedTikhonovMatrix 0).toEuclideanLin d`. -/
theorem norm_sub_sq_eq_dampedTikhonovMatrix_zero_iff {H : Matrix m n 𝕜}
    (hH : Function.Injective H.mulVec) (d : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n) :
    ‖d - H.toEuclideanLin y‖ ^ 2 =
      ‖d - H.toEuclideanLin ((H.dampedTikhonovMatrix 0).toEuclideanLin d)‖ ^ 2 ↔
      y = (H.dampedTikhonovMatrix 0).toEuclideanLin d := by
  rw [dampedTikhonovMatrix_zero_of_mulVec_injective hH]
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (fun z ↦ ‖d - H.toEuclideanLin z‖ ^ 2) h⟩
  rw [norm_sub_rev d, norm_sub_rev d, norm_toEuclideanLin_sub_sq_eq_pinv H d y,
    norm_toEuclideanLin_sub_sq_eq_pinv H d (H.pinv.toEuclideanLin d), sub_self, map_zero,
    norm_zero, zero_pow two_ne_zero, zero_add] at heq
  have hHy : H.toEuclideanLin (y - H.pinv.toEuclideanLin d) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hmv : H.mulVec (y - H.pinv.toEuclideanLin d).ofLp = H.mulVec 0 := by
    simpa only [toLpLin_apply, WithLp.toLp_eq_zero, mulVec_zero] using hHy
  exact sub_eq_zero.mp ((WithLp.ofLp_injective 2) (hH hmv))

/-- As `lam → 0` through `𝓝[≠] 0`, `(H.dampedTikhonovMatrix lam).toEuclideanLin d` converges to
`H.pinv.toEuclideanLin d` in `EuclideanSpace 𝕜 n`. -/
theorem tendsto_dampedTikhonovMatrix_toEuclideanLin_nhdsWithin_ne_zero (H : Matrix m n 𝕜)
    (d : EuclideanSpace 𝕜 m) :
    Tendsto (fun lam : ℝ ↦ (H.dampedTikhonovMatrix lam).toEuclideanLin d)
      (𝓝[≠] 0) (𝓝 (H.pinv.toEuclideanLin d)) := by
  have hsq : Tendsto (fun lam : ℝ ↦ lam ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall
      fun lam hlam ↦ Set.mem_Ioi.mpr (sq_pos_of_ne_zero hlam)⟩
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, dampedTikhonovMatrix_eq_tikhonovMatrix] using
    (tendsto_tikhonovMatrix_toEuclideanLin_nhdsWithin_zero H d).comp hsq

end DampedTikhonovOptimality

/-! ### 2. Tall `(k + 1) × k` full singular value decomposition and Tikhonov spectral filters -/

section TallDiagZero

variable {k : ℕ} {R : Type*} [Zero R]

/-- The tall `(k + 1) × k` rectangular diagonal matrix with diagonal entries `σ : Fin k → R` in its
leading `k × k` block and a zero bottom row. -/
@[expose] def tallDiag (σ : Fin k → R) : Matrix (Fin (k + 1)) (Fin k) R :=
  Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) then σ j else 0

/-- Definitional formula for `Matrix.tallDiag`. -/
theorem tallDiag_def (σ : Fin k → R) :
    tallDiag σ =
      Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) then σ j else 0 := rfl

@[simp, grind =] theorem tallDiag_apply (σ : Fin k → R) (i : Fin (k + 1)) (j : Fin k) :
    tallDiag σ i j = if (i : ℕ) = (j : ℕ) then σ j else 0 := rfl

@[simp, grind =] theorem tallDiag_zero : tallDiag (0 : Fin k → R) = 0 := by ext i j; simp

/-- The `(j.castSucc, j)`-entry of `tallDiag σ` is `σ j`. -/
theorem tallDiag_castSucc_self (σ : Fin k → R) (j : Fin k) :
    tallDiag σ j.castSucc j = σ j := by simp

/-- Every entry in the last row `Fin.last k` of `tallDiag σ` vanishes. -/
theorem tallDiag_last_left (σ : Fin k → R) (j : Fin k) :
    tallDiag σ (Fin.last k) j = 0 := by simp [ne_of_gt j.isLt]

end TallDiagZero

section TallDiagSemiring

variable {k : ℕ} {R : Type*} [Semiring R]

private lemma transpose_tallDiag_mulVec (σ : Fin k → R) (y : Fin (k + 1) → R) (j : Fin k) :
    ((tallDiag σ)ᵀ *ᵥ y) j = σ j * y j.castSucc := by
  simp only [mulVec, dotProduct, transpose_apply, tallDiag_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single j.castSucc]
  · simp
  · intro i _ hi
    have hne : (i : ℕ) ≠ (j : ℕ) := fun hval ↦ hi (Fin.ext (by simpa using hval))
    simp [hne]
  · simp

/-- The Gram product `(tallDiag σ)ᵀ * tallDiag σ` of a tall `(k + 1) × k` diagonal matrix is the
`k × k` diagonal matrix `diagonal (fun i ↦ σ i ^ 2)`. -/
@[simp, grind =] theorem tallDiag_transpose_mul_self (σ : Fin k → R) :
    (tallDiag σ)ᵀ * tallDiag σ = diagonal fun i ↦ σ i ^ 2 := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, tallDiag_apply]
  rcases eq_or_ne i j with rfl | hij
  · rw [diagonal_apply_eq, Finset.sum_eq_single i.castSucc]
    · simp [sq]
    · intro r _ hr
      have hne : (r : ℕ) ≠ (i : ℕ) := fun hval ↦ hr (Fin.ext (by simpa using hval))
      simp [hne]
    · simp
  · rw [diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hri : (r : ℕ) = (i : ℕ)
    · have hrj : (r : ℕ) ≠ (j : ℕ) := fun hrj ↦ hij (Fin.ext (hri.symm.trans hrj))
      simp [hrj]
    · simp [hri]

private lemma diagonal_mul_transpose_tallDiag (d σ : Fin k → R) :
    diagonal d * (tallDiag σ)ᵀ = (tallDiag fun i ↦ d i * σ i)ᵀ := by
  ext i j
  simp only [diagonal_mul, transpose_apply, tallDiag_apply, mul_ite, mul_zero]

private lemma tallDiag_mul_transpose_tallDiag (σ τ : Fin k → R) :
    tallDiag σ * (tallDiag τ)ᵀ = diagonal (Fin.lastCases 0 fun i ↦ σ i * τ i) := by
  ext r s
  simp only [Matrix.mul_apply, transpose_apply, tallDiag_apply]
  rcases eq_or_ne r s with rfl | hrs
  · rw [diagonal_apply_eq]
    refine Fin.lastCases ?_ (fun i ↦ ?_) r
    · rw [Fin.lastCases_last]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [ne_of_gt j.isLt]
    · rw [Fin.lastCases_castSucc, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Fin.val_ne_of_ne hj.symm]
      · simp
  · rw [diagonal_apply_ne _ hrs]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hrj : (r : ℕ) = (j : ℕ)
    · have hsj : (s : ℕ) ≠ (j : ℕ) := fun hsj ↦ hrs (Fin.ext (hrj.trans hsj.symm))
      simp [hsj]
    · simp [hrj]

end TallDiagSemiring

section TallFullSVDDefs

private lemma mul_transpose_of_mem_orthogonalGroup {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff m ℝ).mp hQ

private lemma transpose_mul_of_mem_orthogonalGroup {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' m ℝ).mp hQ

private lemma real_conjTranspose_eq_transpose {m n : Type*} (M : Matrix m n ℝ) : Mᴴ = Mᵀ := by
  ext i j; simp

private lemma norm_orthogonal_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) (x : EuclideanSpace ℝ m) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have h := (UnitaryGroup.toLinearIsometryEquiv ⟨Q, hQ⟩).norm_map x
  rwa [UnitaryGroup.toLinearIsometryEquiv_apply, ← toLpLin_apply] at h

private lemma trace_orthogonal_conj {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) (M : Matrix m m ℝ) :
    Matrix.trace (Q * M * Qᵀ) = Matrix.trace M := by
  rw [Matrix.trace_mul_comm (Q * M) Qᵀ, ← Matrix.mul_assoc, transpose_mul_of_mem_orthogonalGroup hQ,
    Matrix.one_mul]

/-- A matrix `H : Matrix (Fin (k + 1)) (Fin k) ℝ` admits `(U, σ, V)` as a *tall full singular value
decomposition* if `U ∈ O(k + 1)`, `V ∈ O(k)`, and `H = U * tallDiag σ * Vᵀ`. This factorization
predicate does not constrain the signs or ordering of `σ`; see `Matrix.exists_isTallFullSVD` for
a decomposition with `∀ i, 0 ≤ σ i`. -/
@[expose] def IsTallFullSVD {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (σ : Fin k → ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  U ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ ∧
    V ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧ H = U * tallDiag σ * Vᵀ

/-- Definitional unfolding of `Matrix.IsTallFullSVD`. -/
theorem isTallFullSVD_def {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (σ : Fin k → ℝ)
    (V : Matrix (Fin k) (Fin k) ℝ) :
    H.IsTallFullSVD U σ V ↔
      U ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ ∧
        V ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧ H = U * tallDiag σ * Vᵀ := Iff.rfl

/-- Characterization of `Matrix.IsTallFullSVD` in terms of orthogonal factors `U`, `V` and
`H = U * tallDiag σ * Vᵀ`. -/
theorem isTallFullSVD_iff {k : ℕ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ}
    {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} {σ : Fin k → ℝ}
    {V : Matrix (Fin k) (Fin k) ℝ} :
    H.IsTallFullSVD U σ V ↔
      U ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ ∧
        V ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧ H = U * tallDiag σ * Vᵀ := Iff.rfl

/-- **Canonical tall full SVD with operator singular values.** Every matrix
`H : Matrix (Fin (k + 1)) (Fin k) ℝ` admits orthogonal matrices `U ∈ O(k + 1)` and `V ∈ O(k)` such
that `H.IsTallFullSVD U (fun i ↦ (toEuclideanLin H).singularValues i) V`. -/
theorem exists_isTallFullSVD_singularValues {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) ℝ) :
    ∃ U V, H.IsTallFullSVD U (fun i ↦ (toEuclideanLin H).singularValues i) V := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  let f := EuclideanSpace.basisFun (Fin (k + 1)) ℝ
  obtain ⟨U_op, V_op, hH⟩ := (toEuclideanLin H).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  have hcE (W : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
      (W : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k)) =
        W.toLinearEquiv.toLinearMap := rfl
  have hcF (W : EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :
      (W : EuclideanSpace ℝ (Fin (k + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1))) =
        W.toLinearEquiv.toLinearMap := rfl
  have hd : (Matrix.of fun (j : Fin (k + 1)) (i : Fin k) ↦
      if (j : ℕ) = (i : ℕ) then RCLike.ofReal ((toEuclideanLin H).singularValues i) else 0) =
      tallDiag (fun i ↦ (toEuclideanLin H).singularValues i) := by ext j i; simp
  rw [hcF U_op, hcE V_op, hd] at hH
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := U_op.toMatrix f.toBasis f.toBasis
  let W : Matrix (Fin k) (Fin k) ℝ := V_op.toMatrix e.toBasis e.toBasis
  have hU : U ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ := U_op.toMatrix_mem_unitaryGroup f f
  have hV : Wᵀ ∈ Matrix.orthogonalGroup (Fin k) ℝ :=
    transpose_mem_unitaryGroup_iff.mpr (V_op.toMatrix_mem_unitaryGroup e e)
  refine ⟨U, Wᵀ, hU, hV, ?_⟩
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hH
  simpa only [e, f, U, W, transpose_transpose, toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
    LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
    LinearMap.toMatrix_toLin, Matrix.mul_assoc] using hmat

/-- **Existence of tall `(k + 1) × k` full singular value decompositions.** Every matrix
`H : Matrix (Fin (k + 1)) (Fin k) ℝ` admits `U ∈ O(k + 1)`, nonnegative singular values
`σ : Fin k → ℝ` (`∀ i, 0 ≤ σ i`), and `V ∈ O(k)` satisfying `H.IsTallFullSVD U σ V`. -/
theorem exists_isTallFullSVD {k : ℕ} (H : Matrix (Fin (k + 1)) (Fin k) ℝ) :
    ∃ U σ V, (∀ i, 0 ≤ σ i) ∧ H.IsTallFullSVD U σ V :=
  let ⟨U, V, h⟩ := H.exists_isTallFullSVD_singularValues
  ⟨U, _, V, fun i ↦ (toEuclideanLin H).singularValues_nonneg i, h⟩

/-- Whenever `lam ≠ 0`, every denominator `σ i ^ 2 + lam ^ 2` is strictly positive and hence
nonzero. -/
theorem forall_sq_add_sq_ne_zero_of_ne_zero {ι : Type*} (σ : ι → ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (i : ι) : σ i ^ 2 + lam ^ 2 ≠ 0 :=
  (add_pos_of_nonneg_of_pos (sq_nonneg (σ i)) (sq_pos_of_ne_zero hlam)).ne'

end TallFullSVDDefs

section TallFullSVDFilters

variable {k : ℕ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ} {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
  {σ : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}

/-- Under `H.IsTallFullSVD U σ V`, the damped Gram matrix diagonalizes in the right singular basis
`V` as `Hᵀ * H + (lam ^ 2) • 1 = V * diagonal (fun i ↦ σ i ^ 2 + lam ^ 2) * Vᵀ`. -/
theorem transpose_mul_self_add_sq_smul_one_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) (lam : ℝ) :
    Hᵀ * H + (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) =
      V * diagonal (fun i ↦ σ i ^ 2 + lam ^ 2) * Vᵀ := by
  obtain ⟨hU, hV, rfl⟩ := hH
  have hUtU : Uᵀ * U = 1 := transpose_mul_of_mem_orthogonalGroup hU
  have hVVt : V * Vᵀ = 1 := mul_transpose_of_mem_orthogonalGroup hV
  have hgram : (U * tallDiag σ * Vᵀ)ᵀ * (U * tallDiag σ * Vᵀ) =
      V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by
    calc (U * tallDiag σ * Vᵀ)ᵀ * (U * tallDiag σ * Vᵀ)
        = V * (tallDiag σ)ᵀ * (Uᵀ * U) * tallDiag σ * Vᵀ := by
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = V * ((tallDiag σ)ᵀ * tallDiag σ) * Vᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_assoc V (tallDiag σ)ᵀ (tallDiag σ)]
      _ = V * diagonal (fun i ↦ σ i ^ 2) * Vᵀ := by rw [tallDiag_transpose_mul_self]
  have hd : diagonal (fun _ : Fin k ↦ lam ^ 2) = (lam ^ 2) • 1 := by
    ext i j; rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hshift : (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ) =
      V * diagonal (fun _ ↦ lam ^ 2) * Vᵀ := by
    rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVVt]
  rw [hgram, hshift, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

/-- Under `H.IsTallFullSVD U σ V` and `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, the inverse damped Gram matrix
is `V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * Vᵀ`. -/
theorem inv_transpose_mul_self_add_sq_smul_one_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) :
    (Hᵀ * H + (lam ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ =
      V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * Vᵀ := by
  rw [transpose_mul_self_add_sq_smul_one_eq_of_isTallFullSVD hH lam]
  have hVtV : Vᵀ * V = 1 := transpose_mul_of_mem_orthogonalGroup hH.2.1
  have hVVt : V * Vᵀ = 1 := mul_transpose_of_mem_orthogonalGroup hH.2.1
  refine inv_eq_right_inv ?_
  calc (V * diagonal (fun i ↦ σ i ^ 2 + lam ^ 2) * Vᵀ) *
        (V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * Vᵀ)
      = V * diagonal (fun i ↦ σ i ^ 2 + lam ^ 2) * (Vᵀ * V) *
          diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * (diagonal (fun i ↦ σ i ^ 2 + lam ^ 2) *
          diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹)) * Vᵀ := by
          rw [hVtV, Matrix.mul_one, Matrix.mul_assoc V]
    _ = V * 1 * Vᵀ := by
          rw [diagonal_mul_diagonal]
          have h1 : (diagonal fun i : Fin k ↦ (σ i ^ 2 + lam ^ 2) * (σ i ^ 2 + lam ^ 2)⁻¹) = 1 := by
            rw [← diagonal_one]
            exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (hden i))
          rw [h1]
    _ = 1 := by rw [Matrix.mul_one, hVVt]

/-- **Spectral Tikhonov operator factorization.** Under `H.IsTallFullSVD U σ V` and
`∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`,
`H.dampedTikhonovMatrix lam = V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * (tallDiag σ)ᵀ * Uᵀ`. -/
theorem dampedTikhonovMatrix_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) :
    H.dampedTikhonovMatrix lam =
      V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * (tallDiag σ)ᵀ * Uᵀ := by
  have hVtV : Vᵀ * V = 1 := transpose_mul_of_mem_orthogonalGroup hH.2.1
  rw [dampedTikhonovMatrix_def, real_conjTranspose_eq_transpose, RCLike.ofReal_real_eq_id, id_eq,
    inv_transpose_mul_self_add_sq_smul_one_eq_of_isTallFullSVD hH hden]
  conv_lhs => enter [2]; rw [hH.2.2]
  calc (V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * Vᵀ) * (U * tallDiag σ * Vᵀ)ᵀ
      = V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * (Vᵀ * V) * (tallDiag σ)ᵀ * Uᵀ := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * (tallDiag σ)ᵀ * Uᵀ := by
          rw [hVtV, Matrix.mul_one]

/-- **Spectral filter-factor vector action (`mulVec`).** Under `H.IsTallFullSVD U σ V` and
`∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, for every `d : Fin (k + 1) → ℝ`,
`(H.dampedTikhonovMatrix lam) *ᵥ d =
  V *ᵥ fun i ↦ (σ i / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d) i.castSucc`. -/
theorem dampedTikhonovMatrix_mulVec_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0)
    (d : Fin (k + 1) → ℝ) :
    (H.dampedTikhonovMatrix lam) *ᵥ d =
      V *ᵥ fun i ↦ (σ i / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d) i.castSucc := by
  rw [dampedTikhonovMatrix_eq_of_isTallFullSVD hH hden, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec]
  congr 1; ext i; rw [mulVec_diagonal, transpose_tallDiag_mulVec]; ring

/-- **Spectral filter-factor vector action (`toEuclideanLin`).** Under `H.IsTallFullSVD U σ V` and
`∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, for every `d : EuclideanSpace ℝ (Fin (k + 1))`,
`(H.dampedTikhonovMatrix lam).toEuclideanLin d =
  V.toEuclideanLin (WithLp.toLp 2 fun i ↦ (σ i / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d.ofLp) i.castSucc)`.
-/
theorem dampedTikhonovMatrix_toEuclideanLin_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0)
    (d : EuclideanSpace ℝ (Fin (k + 1))) :
    (H.dampedTikhonovMatrix lam).toEuclideanLin d =
      V.toEuclideanLin (WithLp.toLp 2 fun i ↦
        (σ i / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d.ofLp) i.castSucc) :=
  (WithLp.ofLp_injective 2) (dampedTikhonovMatrix_mulVec_of_isTallFullSVD hH hden d.ofLp)

/-- **Spectral factorization of the Tikhonov influence matrix `H * H.dampedTikhonovMatrix lam`.**
Under `H.IsTallFullSVD U σ V` and `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`,
`H * H.dampedTikhonovMatrix lam =
  U * diagonal (Fin.lastCases 0 fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam ^ 2)) * Uᵀ`. -/
theorem mul_dampedTikhonovMatrix_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) :
    H * H.dampedTikhonovMatrix lam =
      U * diagonal (Fin.lastCases 0 fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam ^ 2)) * Uᵀ := by
  have hVtV : Vᵀ * V = 1 := transpose_mul_of_mem_orthogonalGroup hH.2.1
  rw [dampedTikhonovMatrix_eq_of_isTallFullSVD hH hden]
  conv_lhs => enter [1]; rw [hH.2.2]
  calc (U * tallDiag σ * Vᵀ) *
        (V * diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * (tallDiag σ)ᵀ * Uᵀ)
      = U * tallDiag σ * (Vᵀ * V) *
          (diagonal (fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹) * (tallDiag σ)ᵀ) * Uᵀ := by
          simp only [Matrix.mul_assoc]
    _ = U * (tallDiag σ * (tallDiag fun i ↦ (σ i ^ 2 + lam ^ 2)⁻¹ * σ i)ᵀ) * Uᵀ := by
          rw [hVtV, Matrix.mul_one, diagonal_mul_transpose_tallDiag, Matrix.mul_assoc U]
    _ = U * diagonal (Fin.lastCases 0 fun i ↦ σ i ^ 2 / (σ i ^ 2 + lam ^ 2)) * Uᵀ := by
          rw [tallDiag_mul_transpose_tallDiag]; congr 2
          refine congrArg diagonal (funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ ?_) j)
          simp only [Fin.lastCases_castSucc]; ring

/-- **Spectral factorization of the weighted residual influence matrix.** Under
`H.IsTallFullSVD U σ V` and `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, for every weight `ω : ℝ`,
`1 - ω • (H * H.dampedTikhonovMatrix lam) =
  U * diagonal (Fin.lastCases 1 fun i ↦ ((1 - ω) * σ i ^ 2 + lam ^ 2) / (σ i ^ 2 + lam ^ 2)) * Uᵀ`.
-/
theorem one_sub_smul_mul_dampedTikhonovMatrix_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) (ω : ℝ) :
    1 - ω • (H * H.dampedTikhonovMatrix lam) =
      U * diagonal
        (Fin.lastCases 1 fun i ↦ ((1 - ω) * σ i ^ 2 + lam ^ 2) / (σ i ^ 2 + lam ^ 2)) * Uᵀ := by
  have hUUt : U * Uᵀ = 1 := mul_transpose_of_mem_orthogonalGroup hH.1
  have hone : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) = U * diagonal (fun _ ↦ 1) * Uᵀ := by
    rw [diagonal_one, Matrix.mul_one, hUUt]
  have hsmul (f : Fin (k + 1) → ℝ) :
      ω • (U * diagonal f * Uᵀ) = U * diagonal (fun j ↦ ω * f j) * Uᵀ := by
    have hdf : ω • diagonal f = diagonal (fun j ↦ ω * f j) := by
      ext i j; rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    rw [← hdf, Matrix.mul_smul, Matrix.smul_mul]
  rw [mul_dampedTikhonovMatrix_eq_of_isTallFullSVD hH hden, hsmul]
  conv_lhs => enter [1]; rw [hone]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]; congr 2
  refine congrArg diagonal (funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ ?_) j)
  simp only [Fin.lastCases_castSucc]; have hi := hden i; field_simp [hi]; ring

/-- **Spectral factorization of `1 - H * H.dampedTikhonovMatrix lam`.** Under
`H.IsTallFullSVD U σ V` and `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`,
`1 - H * H.dampedTikhonovMatrix lam =
  U * diagonal (Fin.lastCases 1 fun i ↦ lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * Uᵀ`. -/
theorem one_sub_mul_dampedTikhonovMatrix_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) :
    1 - H * H.dampedTikhonovMatrix lam =
      U * diagonal (Fin.lastCases 1 fun i ↦ lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * Uᵀ := by
  simpa only [one_smul, sub_self, zero_mul, zero_add] using
    one_sub_smul_mul_dampedTikhonovMatrix_eq_of_isTallFullSVD hH hden 1

/-- **Spectral Tikhonov residual norm squared identity.** Under `H.IsTallFullSVD U σ V` and
`∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, for every `d : EuclideanSpace ℝ (Fin (k + 1))`,
`‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin d‖ ^ 2 =
  (∑ i : Fin k, ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d.ofLp) i.castSucc) ^ 2) +
    ((Uᵀ *ᵥ d.ofLp) (Fin.last k)) ^ 2`. -/
theorem norm_one_sub_mul_dampedTikhonovMatrix_toEuclideanLin_sq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0)
    (d : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin d‖ ^ 2 =
      (∑ i : Fin k, ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d.ofLp) i.castSucc) ^ 2) +
        ((Uᵀ *ᵥ d.ofLp) (Fin.last k)) ^ 2 := by
  let f : Fin (k + 1) → ℝ := Fin.lastCases 1 fun i ↦ lam ^ 2 / (σ i ^ 2 + lam ^ 2)
  rw [one_sub_mul_dampedTikhonovMatrix_eq_of_isTallFullSVD hH hden]
  have hcomp : (U * diagonal f * Uᵀ).toEuclideanLin d =
      U.toEuclideanLin ((diagonal f).toEuclideanLin (Uᵀ.toEuclideanLin d)) := by
    simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  rw [hcomp, norm_orthogonal_toEuclideanLin hH.1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [f, toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, Real.norm_eq_abs, sq_abs,
    Fin.lastCases_castSucc, Fin.lastCases_last, one_mul]

/-- **Spectral residual norm squared for scaled first basis vectors `β • e_0`.** Under
`H.IsTallFullSVD U σ V` and `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, for every `β : ℝ`,
`‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin (β • EuclideanSpace.single 0 1)‖ ^ 2 =
  β ^ 2 * ((∑ i : Fin k, ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2) +
    (U 0 (Fin.last k)) ^ 2)`. -/
theorem norm_one_sub_mul_dampedTikhonovMatrix_smul_single_zero_sq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) (β : ℝ) :
    ‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin
        (β • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ))‖ ^ 2 =
      β ^ 2 * ((∑ i : Fin k, ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2) +
        (U 0 (Fin.last k)) ^ 2) := by
  rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_one_sub_mul_dampedTikhonovMatrix_toEuclideanLin_sq_of_isTallFullSVD hH hden]
  have hcol (j : Fin (k + 1)) :
      (Uᵀ *ᵥ (EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)).ofLp) j = U 0 j := by
    rw [EuclideanSpace.single, PiLp.ofLp_single, mulVec_single_one]; rfl
  simp only [hcol]

/-- **Spectral trace of the Tikhonov influence matrix.** Under `H.IsTallFullSVD U σ V` and
`∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`,
`Matrix.trace (H * H.dampedTikhonovMatrix lam) = ∑ i : Fin k, (σ i ^ 2 / (σ i ^ 2 + lam ^ 2))`. -/
theorem trace_mul_dampedTikhonovMatrix_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) :
    Matrix.trace (H * H.dampedTikhonovMatrix lam) =
      ∑ i : Fin k, (σ i ^ 2 / (σ i ^ 2 + lam ^ 2)) := by
  rw [mul_dampedTikhonovMatrix_eq_of_isTallFullSVD hH hden, trace_orthogonal_conj hH.1,
    trace_diagonal, Fin.sum_univ_castSucc]; simp

/-- **Complementary spectral trace formula for `H * H.dampedTikhonovMatrix lam`.** Under
`H.IsTallFullSVD U σ V` and `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`,
`Matrix.trace (H * H.dampedTikhonovMatrix lam) =
  (k : ℝ) - ∑ i : Fin k, (lam ^ 2 / (σ i ^ 2 + lam ^ 2))`. -/
theorem trace_mul_dampedTikhonovMatrix_eq_sub_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) :
    Matrix.trace (H * H.dampedTikhonovMatrix lam) =
      (k : ℝ) - ∑ i : Fin k, (lam ^ 2 / (σ i ^ 2 + lam ^ 2)) := by
  rw [trace_mul_dampedTikhonovMatrix_of_isTallFullSVD hH hden]
  have hterm (i : Fin k) :
      σ i ^ 2 / (σ i ^ 2 + lam ^ 2) = 1 - lam ^ 2 / (σ i ^ 2 + lam ^ 2) := by
    have hi := hden i; field_simp [hi]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- **Weighted influence trace identity.** Under `H.IsTallFullSVD U σ V` and
`∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, for every weight `ω : ℝ`,
`Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam)) =
  1 + ∑ i : Fin k, (((1 - ω) * σ i ^ 2 + lam ^ 2) / (σ i ^ 2 + lam ^ 2))`. -/
theorem trace_one_sub_smul_mul_dampedTikhonovMatrix_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) (ω : ℝ) :
    Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam)) =
      1 + ∑ i : Fin k, (((1 - ω) * σ i ^ 2 + lam ^ 2) / (σ i ^ 2 + lam ^ 2)) := by
  rw [one_sub_smul_mul_dampedTikhonovMatrix_eq_of_isTallFullSVD hH hden ω,
    trace_orthogonal_conj hH.1, trace_diagonal, Fin.sum_univ_castSucc]; simp [add_comm]

/-- **Standard (`ω = 1`) residual influence trace identity.** Under `H.IsTallFullSVD U σ V` and
`∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`,
`Matrix.trace (1 - H * H.dampedTikhonovMatrix lam) =
  1 + ∑ i : Fin k, (lam ^ 2 / (σ i ^ 2 + lam ^ 2))`. -/
theorem trace_one_sub_mul_dampedTikhonovMatrix_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) :
    Matrix.trace (1 - H * H.dampedTikhonovMatrix lam) =
      1 + ∑ i : Fin k, (lam ^ 2 / (σ i ^ 2 + lam ^ 2)) := by
  simpa only [one_smul, sub_self, zero_mul, zero_add] using
    trace_one_sub_smul_mul_dampedTikhonovMatrix_of_isTallFullSVD hH hden 1

/-- Under `H.IsTallFullSVD U σ V`, `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, and `ω ≤ 1`, the weighted
influence trace is bounded below by `1`. -/
theorem one_le_trace_one_sub_smul_mul_dampedTikhonovMatrix_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam ω : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0)
    (hω : ω ≤ 1) : 1 ≤ Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam)) := by
  rw [trace_one_sub_smul_mul_dampedTikhonovMatrix_of_isTallFullSVD hH hden ω]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ ?_)
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω
  exact div_nonneg (by positivity) (by positivity)

end TallFullSVDFilters

section TallFullSVDIntrinsic

/-- **Intrinsic lower bound `1 ≤ tr(1 - ω H H_lam†)` on `(k + 1) × k` matrices.** For every
`H : Matrix (Fin (k + 1)) (Fin k) ℝ`, `lam ≠ 0`, and `ω ≤ 1`,
`1 ≤ Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam))`. -/
theorem one_le_trace_one_sub_smul_mul_dampedTikhonovMatrix {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam ω : ℝ} (hlam : lam ≠ 0) (hω : ω ≤ 1) :
    1 ≤ Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam)) := by
  obtain ⟨U, σ, V, -, hH⟩ := H.exists_isTallFullSVD
  exact one_le_trace_one_sub_smul_mul_dampedTikhonovMatrix_of_isTallFullSVD hH
    (forall_sq_add_sq_ne_zero_of_ne_zero σ hlam) hω

/-- For every `H : Matrix (Fin (k + 1)) (Fin k) ℝ` and `lam ≠ 0`,
`1 ≤ Matrix.trace (1 - H * H.dampedTikhonovMatrix lam)`. -/
theorem one_le_trace_one_sub_mul_dampedTikhonovMatrix {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    1 ≤ Matrix.trace (1 - H * H.dampedTikhonovMatrix lam) := by
  simpa only [one_smul] using
    one_le_trace_one_sub_smul_mul_dampedTikhonovMatrix H hlam le_rfl

/-- Strict positivity of the weighted influence trace for `lam ≠ 0` and `ω ≤ 1`, ensuring that the
weighted GCV denominator never triggers division by zero. -/
theorem trace_one_sub_smul_mul_dampedTikhonovMatrix_pos {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam ω : ℝ} (hlam : lam ≠ 0) (hω : ω ≤ 1) :
    0 < Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam)) :=
  zero_lt_one.trans_le (one_le_trace_one_sub_smul_mul_dampedTikhonovMatrix H hlam hω)

/-- Nonvanishing of the squared weighted influence trace denominator for `lam ≠ 0` and `ω ≤ 1`. -/
theorem sq_trace_one_sub_smul_mul_dampedTikhonovMatrix_ne_zero {k : ℕ}
    (H : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam ω : ℝ} (hlam : lam ≠ 0) (hω : ω ≤ 1) :
    (Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam))) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (trace_one_sub_smul_mul_dampedTikhonovMatrix_pos H hlam hω).ne'

end TallFullSVDIntrinsic

/-! ### 3. Weighted and standard generalized cross-validation (`weightedGCV`, `standardGCV`) -/

section GCVDefs

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The *weighted generalized cross-validation* (WGCV) functional for `H : Matrix m n ℝ`, data
`d : EuclideanSpace ℝ m`, relaxation weight `ω : ℝ`, and damping parameter `lam : ℝ`, defined as
`n * ‖(1 - H * H_lam) d‖ ^ 2 / (tr(1 - ω • (H * H_lam))) ^ 2` where
`H_lam = H.dampedTikhonovMatrix lam`. -/
@[expose] noncomputable def weightedGCV (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (ω lam : ℝ) : ℝ :=
  (Fintype.card n : ℝ) * ‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin d‖ ^ 2 /
    (Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam))) ^ 2

/-- Definitional formula for `Matrix.weightedGCV`. -/
theorem weightedGCV_def (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (ω lam : ℝ) :
    H.weightedGCV d ω lam =
      (Fintype.card n : ℝ) * ‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin d‖ ^ 2 /
        (Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam))) ^ 2 := rfl

/-- The *standard generalized cross-validation* (GCV) functional `H.standardGCV d lam`, defined as
`H.weightedGCV d 1 lam`. -/
@[expose] noncomputable def standardGCV (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (lam : ℝ) : ℝ :=
  H.weightedGCV d 1 lam

/-- Definitional formula for `Matrix.standardGCV`. -/
theorem standardGCV_def (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (lam : ℝ) :
    H.standardGCV d lam = H.weightedGCV d 1 lam := rfl

/-- At unit weight `ω = 1`, `Matrix.weightedGCV` reduces to `Matrix.standardGCV`. -/
@[simp, grind =] theorem weightedGCV_one (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (lam : ℝ) :
    H.weightedGCV d 1 lam = H.standardGCV d lam := rfl

/-- Expanded ratio formula for `Matrix.standardGCV`. -/
theorem standardGCV_eq (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (lam : ℝ) :
    H.standardGCV d lam =
      (Fintype.card n : ℝ) * ‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin d‖ ^ 2 /
        (Matrix.trace (1 - H * H.dampedTikhonovMatrix lam)) ^ 2 := by
  rw [standardGCV_def, weightedGCV_def, one_smul]

@[simp, grind =] theorem weightedGCV_zero_vec (H : Matrix m n ℝ) (ω lam : ℝ) :
    H.weightedGCV 0 ω lam = 0 := by simp [weightedGCV_def]

@[simp, grind =] theorem standardGCV_zero_vec (H : Matrix m n ℝ) (lam : ℝ) :
    H.standardGCV 0 lam = 0 := by rw [standardGCV_def, weightedGCV_zero_vec]

@[simp, grind =] theorem weightedGCV_neg_lam (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m)
    (ω lam : ℝ) :
    H.weightedGCV d ω (-lam) = H.weightedGCV d ω lam := by simp [weightedGCV_def]

@[simp, grind =] theorem standardGCV_neg_lam (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (lam : ℝ) :
    H.standardGCV d (-lam) = H.standardGCV d lam := by
  rw [standardGCV_def, weightedGCV_neg_lam, standardGCV_def]

/-- Quadratic homogeneity of `Matrix.weightedGCV` in the data vector `d`. -/
theorem weightedGCV_smul_vec (H : Matrix m n ℝ) (c : ℝ) (d : EuclideanSpace ℝ m) (ω lam : ℝ) :
    H.weightedGCV (c • d) ω lam = c ^ 2 * H.weightedGCV d ω lam := by
  rw [weightedGCV_def, weightedGCV_def, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Quadratic homogeneity of `Matrix.standardGCV` in the data vector `d`. -/
theorem standardGCV_smul_vec (H : Matrix m n ℝ) (c : ℝ) (d : EuclideanSpace ℝ m) (lam : ℝ) :
    H.standardGCV (c • d) lam = c ^ 2 * H.standardGCV d lam :=
  H.weightedGCV_smul_vec c d 1 lam

/-- `Matrix.weightedGCV` is nonnegative for all matrices, data vectors, weights, and parameters. -/
theorem weightedGCV_nonneg (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (ω lam : ℝ) :
    0 ≤ H.weightedGCV d ω lam := by rw [weightedGCV_def]; positivity

/-- `Matrix.standardGCV` is nonnegative for all matrices, data vectors, and parameters. -/
theorem standardGCV_nonneg (H : Matrix m n ℝ) (d : EuclideanSpace ℝ m) (lam : ℝ) :
    0 ≤ H.standardGCV d lam :=
  H.weightedGCV_nonneg d 1 lam

end GCVDefs

section GCVTallSVD

variable {k : ℕ} {H : Matrix (Fin (k + 1)) (Fin k) ℝ} {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
  {σ : Fin k → ℝ} {V : Matrix (Fin k) (Fin k) ℝ}

/-- **Closed-form SVD formula for `Matrix.weightedGCV` on `(k + 1) × k` matrices.** Under
`H.IsTallFullSVD U σ V` and `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, `H.weightedGCV d ω lam` is expressed
purely in terms of the singular values `σ` and rotated data `Uᵀ *ᵥ d.ofLp`. -/
theorem weightedGCV_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0)
    (d : EuclideanSpace ℝ (Fin (k + 1))) (ω : ℝ) :
    H.weightedGCV d ω lam = (k : ℝ) *
      ((∑ i : Fin k, ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d.ofLp) i.castSucc) ^ 2) +
        ((Uᵀ *ᵥ d.ofLp) (Fin.last k)) ^ 2) /
      (1 + ∑ i : Fin k, (((1 - ω) * σ i ^ 2 + lam ^ 2) / (σ i ^ 2 + lam ^ 2))) ^ 2 := by
  rw [weightedGCV_def, Fintype.card_fin,
    norm_one_sub_mul_dampedTikhonovMatrix_toEuclideanLin_sq_of_isTallFullSVD hH hden d,
    trace_one_sub_smul_mul_dampedTikhonovMatrix_of_isTallFullSVD hH hden ω]

/-- **Closed-form SVD formula for `Matrix.weightedGCV` on `β • e_0`.** Under
`H.IsTallFullSVD U σ V` and `∀ i, σ i ^ 2 + lam ^ 2 ≠ 0`, for every `β ω : ℝ`,
`H.weightedGCV (β • EuclideanSpace.single 0 1) ω lam` factors out `β ^ 2` and depends only on `σ`
and the top row `U 0` of `U`. -/
theorem weightedGCV_smul_single_zero_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) (β ω : ℝ) :
    H.weightedGCV (β • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) ω lam = (k : ℝ) * β ^ 2 *
      ((∑ i : Fin k, ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2) +
        (U 0 (Fin.last k)) ^ 2) /
      (1 + ∑ i : Fin k, (((1 - ω) * σ i ^ 2 + lam ^ 2) / (σ i ^ 2 + lam ^ 2))) ^ 2 := by
  rw [weightedGCV_def, Fintype.card_fin,
    norm_one_sub_mul_dampedTikhonovMatrix_smul_single_zero_sq_of_isTallFullSVD hH hden β,
    trace_one_sub_smul_mul_dampedTikhonovMatrix_of_isTallFullSVD hH hden ω, ← mul_assoc]

/-- **Closed-form SVD formula for `Matrix.standardGCV` on `(k + 1) × k` matrices.** -/
theorem standardGCV_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0)
    (d : EuclideanSpace ℝ (Fin (k + 1))) :
    H.standardGCV d lam = (k : ℝ) *
      ((∑ i : Fin k, ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d.ofLp) i.castSucc) ^ 2) +
        ((Uᵀ *ᵥ d.ofLp) (Fin.last k)) ^ 2) /
      (1 + ∑ i : Fin k, (lam ^ 2 / (σ i ^ 2 + lam ^ 2))) ^ 2 := by
  simpa only [standardGCV_def, sub_self, zero_mul, zero_add] using
    weightedGCV_eq_of_isTallFullSVD hH hden d 1

/-- **Closed-form SVD formula for `Matrix.standardGCV` on `β • e_0`.** -/
theorem standardGCV_smul_single_zero_eq_of_isTallFullSVD
    (hH : H.IsTallFullSVD U σ V) {lam : ℝ} (hden : ∀ i : Fin k, σ i ^ 2 + lam ^ 2 ≠ 0) (β : ℝ) :
    H.standardGCV (β • EuclideanSpace.single (0 : Fin (k + 1)) (1 : ℝ)) lam = (k : ℝ) * β ^ 2 *
      ((∑ i : Fin k, ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * U 0 i.castSucc) ^ 2) +
        (U 0 (Fin.last k)) ^ 2) /
      (1 + ∑ i : Fin k, (lam ^ 2 / (σ i ^ 2 + lam ^ 2))) ^ 2 := by
  simpa only [standardGCV_def, sub_self, zero_mul, zero_add] using
    weightedGCV_smul_single_zero_eq_of_isTallFullSVD hH hden β 1

end GCVTallSVD

section GCVPositivity

/-- **Intrinsic strict positivity of `Matrix.weightedGCV` on `(k + 1) × k` matrices.** Whenever
`0 < k`, `d ≠ 0`, `lam ≠ 0`, and `ω ≤ 1`, both the residual numerator and the squared trace
denominator are strictly positive, so `0 < H.weightedGCV d ω lam`. -/
theorem weightedGCV_pos {k : ℕ} (hk : 0 < k) (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    {d : EuclideanSpace ℝ (Fin (k + 1))} (hd : d ≠ 0) {ω lam : ℝ} (hω : ω ≤ 1) (hlam : lam ≠ 0) :
    0 < H.weightedGCV d ω lam := by
  obtain ⟨U, σ, V, -, hH⟩ := H.exists_isTallFullSVD
  have hden := forall_sq_add_sq_ne_zero_of_ne_zero σ hlam
  have hUt : Uᵀ ∈ Matrix.orthogonalGroup (Fin (k + 1)) ℝ := transpose_mem_unitaryGroup_iff.mpr hH.1
  have hUtd : Uᵀ.toEuclideanLin d ≠ 0 := fun h0 ↦ by
    have hnorm := norm_orthogonal_toEuclideanLin hUt d; rw [h0, norm_zero] at hnorm
    exact hd (norm_eq_zero.mp hnorm.symm)
  have hex : ∃ j : Fin (k + 1), (Uᵀ *ᵥ d.ofLp) j ≠ 0 := by
    by_contra! hall
    exact hUtd ((WithLp.ofLp_injective 2) (funext hall))
  obtain ⟨j, hj⟩ := hex
  have hres_pos : 0 < ‖(1 - H * H.dampedTikhonovMatrix lam).toEuclideanLin d‖ ^ 2 := by
    rw [norm_one_sub_mul_dampedTikhonovMatrix_toEuclideanLin_sq_of_isTallFullSVD hH hden d]
    refine Fin.lastCases (fun hjlast ↦ ?_) (fun i hji ↦ ?_) j hj
    · have hsq : 0 < ((Uᵀ *ᵥ d.ofLp) (Fin.last k)) ^ 2 := sq_pos_of_ne_zero hjlast
      have hsum : 0 ≤ ∑ i : Fin k,
          ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d.ofLp) i.castSucc) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    · have hfrac : lam ^ 2 / (σ i ^ 2 + lam ^ 2) ≠ 0 :=
        div_ne_zero (pow_ne_zero 2 hlam) (hden i)
      have hterm : 0 < ((lam ^ 2 / (σ i ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d.ofLp) i.castSucc) ^ 2 :=
        sq_pos_of_ne_zero (mul_ne_zero hfrac hji)
      let g : Fin k → ℝ := fun r ↦
        ((lam ^ 2 / (σ r ^ 2 + lam ^ 2)) * (Uᵀ *ᵥ d.ofLp) r.castSucc) ^ 2
      have hsum : g i ≤ ∑ r : Fin k, g r :=
        Finset.single_le_sum (f := g) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hlast : 0 ≤ ((Uᵀ *ᵥ d.ofLp) (Fin.last k)) ^ 2 := sq_nonneg _
      dsimp only [g] at hsum; linarith
  have htr_pos : 0 < (Matrix.trace (1 - ω • (H * H.dampedTikhonovMatrix lam))) ^ 2 :=
    sq_pos_of_pos (trace_one_sub_smul_mul_dampedTikhonovMatrix_pos H hlam hω)
  have hk_pos : (0 : ℝ) < Fintype.card (Fin k) := by
    rw [Fintype.card_fin]; exact Nat.cast_pos.mpr hk
  rw [weightedGCV_def]
  exact div_pos (mul_pos hk_pos hres_pos) htr_pos

/-- **Intrinsic strict positivity of `Matrix.standardGCV` on `(k + 1) × k` matrices.** -/
theorem standardGCV_pos {k : ℕ} (hk : 0 < k) (H : Matrix (Fin (k + 1)) (Fin k) ℝ)
    {d : EuclideanSpace ℝ (Fin (k + 1))} (hd : d ≠ 0) {lam : ℝ} (hlam : lam ≠ 0) :
    0 < H.standardGCV d lam :=
  weightedGCV_pos hk H hd le_rfl hlam

end GCVPositivity

/-! ### 4. Concrete `Fin 2 × Fin 1` and `Fin 3 × Fin 2` witnesses -/

section Witnesses

/-- Explicit `Fin 2 × Fin 1` tall full SVD witness: `tallDiag ![1]` has SVD `(1, ![1], 1)`. -/
theorem isTallFullSVD_fin_two_one_witness :
    (tallDiag ![(1 : ℝ)]).IsTallFullSVD 1 ![(1 : ℝ)] 1 :=
  ⟨Submonoid.one_mem _, Submonoid.one_mem _, by simp⟩

/-- Explicit `Fin 2 × Fin 1` evaluation and strict positivity witness for `Matrix.standardGCV`:
for `H = tallDiag ![1]`, `d = EuclideanSpace.single 0 1`, and `lam = 1`,
`H.standardGCV d 1 = 1 / 9 > 0`. -/
theorem standardGCV_fin_two_one_witness :
    let H : Matrix (Fin 2) (Fin 1) ℝ := tallDiag ![(1 : ℝ)]
    let d : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    H.standardGCV d 1 = 1 / 9 ∧ 0 < H.standardGCV d 1 := by
  intro H d
  have hd : d = (1 : ℝ) • EuclideanSpace.single 0 1 := (one_smul ℝ _).symm
  have heval : H.standardGCV d 1 = 1 / 9 := by
    rw [hd, standardGCV_smul_single_zero_eq_of_isTallFullSVD isTallFullSVD_fin_two_one_witness
      (forall_sq_add_sq_ne_zero_of_ne_zero ![(1 : ℝ)] one_ne_zero) 1]
    simp only [Nat.cast_one, Fin.sum_univ_one, Fin.castSucc_zero, Fin.last, Matrix.one_apply]
    norm_num
  exact ⟨heval, heval ▸ by norm_num⟩

/-- Positive witness for `Matrix.IsTallFullSVD` on nontrivial `Fin 3 × Fin 2` spaces, with a
non-identity left orthogonal factor `U` swapping the first two coordinates. -/
theorem exists_isTallFullSVD_fin_three_two :
    ∃ (H : Matrix (Fin 3) (Fin 2) ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (σ : Fin 2 → ℝ)
      (V : Matrix (Fin 2) (Fin 2) ℝ),
      H ≠ 0 ∧ U ≠ 1 ∧ (∀ i, 0 < σ i) ∧ H.IsTallFullSVD U σ V := by
  let U : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]
  let σ : Fin 2 → ℝ := ![2, 1]
  let H : Matrix (Fin 3) (Fin 2) ℝ := U * tallDiag σ
  have hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hH0 : H ≠ 0 := by
    intro h0
    have h10 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 1 0) h0
    simp only [H, U, σ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      tallDiag_apply, Matrix.zero_apply] at h10
    norm_num at h10
  have hU1 : U ≠ 1 := by
    intro h1
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h1
    simp [U] at h00
  have hσ : ∀ i : Fin 2, 0 < σ i := fun i ↦ by fin_cases i <;> norm_num [σ]
  exact ⟨H, U, σ, 1, hH0, hU1, hσ, hU, Submonoid.one_mem _, by simp [H]⟩

/-- Negative witnesses for `Matrix.IsTallFullSVD` on `Fin 3 × Fin 2`: both non-orthogonal factors
(`U = 0`) and mismatched singular values with orthogonal factors (`U = 1`, `V = 1`, `σ = 0`) fail
`Matrix.IsTallFullSVD`. -/
theorem exists_not_isTallFullSVD_fin_three_two :
    (∃ (H : Matrix (Fin 3) (Fin 2) ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (σ : Fin 2 → ℝ)
        (V : Matrix (Fin 2) (Fin 2) ℝ), ¬ H.IsTallFullSVD U σ V) ∧
      ¬ (tallDiag ![(2 : ℝ), 1]).IsTallFullSVD 1 0 1 := by
  refine ⟨⟨tallDiag ![(2 : ℝ), 1], 0, ![(2 : ℝ), 1], 1, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0)
      (mul_transpose_of_mem_orthogonalGroup h.1)
    simp at h00
  · have heq := h.2.2
    simp only [tallDiag_zero, Matrix.mul_zero, Matrix.zero_mul] at heq
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 0 0) heq; simp at h00

/-- Explicit `Fin 3 × Fin 2` rational evaluation and weight-separation witness for
`Matrix.weightedGCV` and `Matrix.standardGCV`: for `H = tallDiag ![2, 1]`,
`d = EuclideanSpace.single 0 1`, and `lam = 1`, `H.weightedGCV d (1 / 2) 1 = 32 / 2209`,
`H.standardGCV d 1 = 8 / 289`, and both are strictly positive and distinct. -/
theorem weightedGCV_fin_three_two_witness :
    let H : Matrix (Fin 3) (Fin 2) ℝ := tallDiag ![(2 : ℝ), 1]
    let d : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    H.weightedGCV d (1 / 2) 1 = 32 / 2209 ∧ H.standardGCV d 1 = 8 / 289 ∧
      0 < H.weightedGCV d (1 / 2) 1 ∧ H.weightedGCV d (1 / 2) 1 ≠ H.standardGCV d 1 := by
  intro H d
  have hsvd : H.IsTallFullSVD 1 ![(2 : ℝ), 1] 1 :=
    ⟨Submonoid.one_mem _, Submonoid.one_mem _, by simp [H]⟩
  have hden := forall_sq_add_sq_ne_zero_of_ne_zero ![(2 : ℝ), 1] one_ne_zero
  have hd : d = (1 : ℝ) • EuclideanSpace.single 0 1 := (one_smul ℝ _).symm
  have hw : H.weightedGCV d (1 / 2) 1 = 32 / 2209 := by
    rw [hd, weightedGCV_smul_single_zero_eq_of_isTallFullSVD hsvd hden 1 (1 / 2)]
    simp only [Nat.cast_ofNat, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one, Fin.last,
      Matrix.one_apply]; norm_num
  have hs : H.standardGCV d 1 = 8 / 289 := by
    rw [hd, standardGCV_smul_single_zero_eq_of_isTallFullSVD hsvd hden 1]
    simp only [Nat.cast_ofNat, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one, Fin.last,
      Matrix.one_apply]; norm_num
  exact ⟨hw, hs, hw ▸ by norm_num, by rw [hw, hs]; norm_num⟩

/-- Existential strict positivity witness `0 < H.weightedGCV d ω lam` on `Fin 3 × Fin 2`. -/
theorem exists_weightedGCV_pos_fin_three_two :
    ∃ (H : Matrix (Fin 3) (Fin 2) ℝ) (d : EuclideanSpace ℝ (Fin 3)) (ω lam : ℝ),
      ω ≠ 1 ∧ 0 < H.weightedGCV d ω lam :=
  ⟨tallDiag ![(2 : ℝ), 1], EuclideanSpace.single 0 1, 1 / 2, 1, by norm_num,
    weightedGCV_fin_three_two_witness.2.2.1⟩

end Witnesses

end Matrix
