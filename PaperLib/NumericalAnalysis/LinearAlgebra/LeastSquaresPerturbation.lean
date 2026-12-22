module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
public import PaperLib.NumericalAnalysis.PseudoinverseConditioning
public import Mathlib.Algebra.Order.Star.Real

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Least-Squares Perturbation Theory, LSQR Stopping Bounds, and Backward Error

This module develops Euclidean perturbation theory, range-projection error estimates, and backward
perturbation analysis for real linear least-squares problems `min_x ‖A x - b‖_2` on
`Matrix m n ℝ` and `EuclideanSpace ℝ m`, built on `Matrix.spectralNorm`, `Matrix.pinv`,
`PaperLib.Matrix.rectCondNumber` (`Matrix.pinvL2CondNumber`),
`Matrix.pinv_mul_self_eq_one_of_mulVec_injective`
(`PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank`), and `Matrix.IsLeastSquaresSol`:

1. **Pseudoinverse spectral condition number identities (`Matrix.pinvL2CondNumber`)**:
   bridge to `PaperLib.Matrix.rectCondNumber` and `Matrix.spectralNorm`
   (`pinvL2CondNumber_eq_rectCondNumber`, `pinvL2CondNumber_eq_spectralNorm_mul`), together with
   transpose, pseudoinverse, nonzero-scalar, nonzero-matrix division, and identity-matrix
   invariance identities delegating to
   `PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation`.
2. **Direct LSQR range-projection error and stopping criterion bounds**:
   the exact identity `A A⁺ b - A x_bar = (A⁺)ᵀ Aᵀ (b - A x_bar)`, operator-norm bound
   `‖A A⁺ b - A x_bar‖ ≤ ‖A⁺‖_2 ‖Aᵀ r_bar‖`, Pythagorean residual splitting
   `‖r_bar‖^2 = ‖r‖^2 + ‖A A⁺ b - A x_bar‖^2`, and quantitative bounds under the relative
   normal-equation stopping criterion `‖Aᵀ r_bar‖ ≤ τ ‖A‖_2 ‖r_bar‖` with `κ_2^+(A) τ < 1`.
3. **Paige–Saunders rank-at-most-one backward perturbation (`Matrix.lsqrBackwardPerturb`)**:
   explicit construction `E = -(1 / ‖r_bar‖^2) r_bar (Aᵀ r_bar)ᵀ` (for `r_bar ≠ 0`), exact spectral
   norm `‖E‖_2 = ‖Aᵀ r_bar‖ / ‖r_bar‖`, exact orthogonality `(A + E)ᵀ r_bar = 0`, unconditional
   least-squares optimality `(A + E).IsLeastSquaresSol b x_bar`, and exact residual preservation
   when `⟪r_bar, A x_bar⟫_ℝ = 0`.
4. **Full-column-rank least-squares perturbation bounds (`Δb = 0`)**:
   preservation of full column rank and the pseudoinverse norm bound
   `‖(A + E)⁺‖_2 ≤ ‖A⁺‖_2 / (1 - κ_2^+(A) ε)` under `‖E‖_2 ≤ ε ‖A‖_2` and `κ_2^+(A) ε < 1`
   (via `PaperLib.Matrix.mulVec_injective_add_and_l2_opNorm_pinv_le`), forward solution sensitivity
   bounds (both the `‖A⁺‖_2` form and the `κ_2^+(A) / ‖A‖_2` form, plus the consistent `A x = b`
   specialization), and range-projector / residual perturbation bounds
   `‖r - r_hat‖ ≤ min 1 (κ_2^+(A) ε / (1 - κ_2^+(A) ε)) ‖b‖ ≤ 2 κ_2^+(A) ε ‖b‖`.
5. **Sharpness witness on `Fin 3 × Fin 2`**:
   concrete `Fin 3 × Fin 2` witness showing that `κ_2^+(A) ε = 1` admits a rank-deficient
   perturbation `A + E` (alongside internal non-vacuity checks for forward sensitivity and LSQR
   stopping).

## Main declarations

- `Matrix.pinvL2CondNumber_eq_rectCondNumber`, `Matrix.pinvL2CondNumber_eq_spectralNorm_mul`,
  `Matrix.pinvL2CondNumber_transpose`, `Matrix.pinvL2CondNumber_pinv`,
  `Matrix.pinvL2CondNumber_smul_of_ne_zero`, `Matrix.pinvL2CondNumber_div_spectralNorm_of_ne_zero`,
  `Matrix.pinvL2CondNumber_one`.
- `Matrix.rangeProj_sub_eq_pinv_transpose_mul`, `Matrix.norm_rangeProj_sub_le`,
  `Matrix.norm_sq_residual_eq_add`, `Matrix.norm_rangeProj_sub_le_of_lsqr_stop`,
  `Matrix.norm_rangeProj_sub_le_three_mul`.
- `Matrix.lsqrBackwardPerturb`, `Matrix.lsqrBackwardPerturb_def`,
  `Matrix.spectralNorm_lsqrBackwardPerturb`,
  `Matrix.transpose_add_lsqrBackwardPerturb_mulVec_residual`,
  `Matrix.isLeastSquaresSol_add_lsqrBackwardPerturb`,
  `Matrix.add_lsqrBackwardPerturb_residual_eq_of_inner_eq_zero`.
- `Matrix.mulVec_injective_add_of_pinvL2CondNumber_mul_lt_one`,
  `Matrix.spectralNorm_pinv_add_le`, `Matrix.norm_pinv_add_apply_sub_le`,
  `Matrix.norm_pinv_add_apply_sub_le_cond_div_spectralNorm`,
  `Matrix.norm_pinv_add_apply_sub_le_of_consistent`, `Matrix.norm_residual_add_sub_le`.
- `Matrix.exists_rank_deficient_at_cond_mul_eq_one_fin_three_two`.

## References

* Haibo Li, *The Joint Bidiagonalization of a Matrix Pair with Inaccurate Inner Iterations*,
  arXiv:2303.06943 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder

namespace Matrix

/-! ### Private Euclidean and algebraic helpers -/

section PrivateHelpers

private lemma mul_toEuclideanLin_apply {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma one_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private lemma inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  rw [← conjTranspose_eq_transpose_of_trivial A, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right]

private lemma mul_pinv_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (A * A.pinv)ᵀ = A * A.pinv := by
  rw [← conjTranspose_eq_transpose_of_trivial (A * A.pinv), (isHermitian_mul_pinv A).eq]

private lemma pinv_transpose_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : A.pinvᵀ * Aᵀ = A * A.pinv := by
  rw [← transpose_mul, mul_pinv_transpose]

private lemma mul_pinv_idem {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (A * A.pinv) * (A * A.pinv) = A * A.pinv := by
  rw [← Matrix.mul_assoc, mul_pinv_mul_self]

private lemma transpose_mul_one_sub_mul_pinv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) : Aᵀ * (1 - A * A.pinv) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← mul_pinv_transpose, ← transpose_mul, mul_pinv_mul_self,
    sub_self]

private lemma mul_pinv_mul_one_sub_mul_pinv {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) : (A * A.pinv) * (1 - A * A.pinv) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, mul_pinv_idem, sub_self]

private lemma inner_mul_pinv_one_sub_mul_pinv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) (u v : EuclideanSpace ℝ m) :
    ⟪(A * A.pinv).toEuclideanLin u, (1 - A * A.pinv).toEuclideanLin v⟫_ℝ = 0 := by
  rw [inner_toEuclideanLin_transpose, mul_pinv_transpose, ← mul_toEuclideanLin_apply,
    mul_pinv_mul_one_sub_mul_pinv, map_zero, LinearMap.zero_apply, inner_zero_right]

private lemma norm_sq_eq_norm_mul_pinv_sq_add_norm_one_sub_sq {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    ‖v‖ ^ 2 = ‖(A * A.pinv).toEuclideanLin v‖ ^ 2 + ‖(1 - A * A.pinv).toEuclideanLin v‖ ^ 2 := by
  have hsplit : (A * A.pinv).toEuclideanLin v + (1 - A * A.pinv).toEuclideanLin v = v := by
    rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply]; abel
  conv_lhs => rw [← hsplit]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _
    (inner_mul_pinv_one_sub_mul_pinv A v v), ← sq, ← sq]

private lemma norm_mul_pinv_toEuclideanLin_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    ‖(A * A.pinv).toEuclideanLin v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_norm_mul_pinv_sq_add_norm_one_sub_sq A v]
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma norm_one_sub_mul_pinv_toEuclideanLin_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n ℝ) (v : EuclideanSpace ℝ m) :
    ‖(1 - A * A.pinv).toEuclideanLin v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_norm_mul_pinv_sq_add_norm_one_sub_sq A v]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma inner_toEuclideanLin_one_sub_mul_pinv_real {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (y : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin y, (1 - A * A.pinv).toEuclideanLin v⟫_ℝ = 0 := by
  rw [inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_apply, transpose_mul_one_sub_mul_pinv,
    map_zero, LinearMap.zero_apply, inner_zero_right]

private lemma vecMulVec_toEuclideanLin_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (u : EuclideanSpace ℝ m) (v y : EuclideanSpace ℝ n) :
    (Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin y = ⟪v, y⟫_ℝ • u := by
  ext i
  simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma spectralNorm_vecMulVec {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n) :
    spectralNorm (Matrix.vecMulVec u.ofLp v.ofLp) = ‖u‖ * ‖v‖ := by
  refine le_antisymm ?_ ?_
  · refine (spectralNorm_le_iff (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr fun y ↦ ?_
    rw [vecMulVec_toEuclideanLin_apply, norm_smul, Real.norm_eq_abs]
    calc |⟪v, y⟫_ℝ| * ‖u‖ ≤ (‖v‖ * ‖y‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v y) (norm_nonneg u)
      _ = ‖u‖ * ‖v‖ * ‖y‖ := by ring
  · by_cases hv : v = 0
    · rw [hv, norm_zero, mul_zero]; exact spectralNorm_nonneg _
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let y : EuclideanSpace ℝ n := ‖v‖⁻¹ • v
      have hy_norm : ‖y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      have hact : ‖(Matrix.vecMulVec u.ofLp v.ofLp).toEuclideanLin y‖ = ‖u‖ * ‖v‖ := by
        rw [vecMulVec_toEuclideanLin_apply, inner_smul_right, real_inner_self_eq_norm_sq,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
        field_simp
      have hle := norm_toEuclideanLin_le_spectralNorm (Matrix.vecMulVec u.ofLp v.ofLp) y
      rwa [hact, hy_norm, mul_one] at hle

private lemma one_sub_sq_mul_le_of_sq_add_sq_le {a b ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hdisc : a ^ 2 + b ^ 2 ≤ ρ ^ 2) :
    (1 - ρ ^ 2) * b ≤ ρ * ((1 - a) ^ 2 + b ^ 2) := by
  let r₀ : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr0_nn : 0 ≤ r₀ := Real.sqrt_nonneg _
  have hr0_sq : r₀ ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hr0_le : r₀ ≤ ρ := Real.sqrt_le_iff.mpr ⟨hρ0, hdisc⟩
  have h1r0_pos : 0 < 1 - r₀ ^ 2 := by nlinarith
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  have hcs_sq : (2 * r₀ * a + (1 - r₀ ^ 2) * b) ^ 2 ≤ (r₀ * (1 + r₀ ^ 2)) ^ 2 := by
    have hdiff : (r₀ * (1 + r₀ ^ 2)) ^ 2 - (2 * r₀ * a + (1 - r₀ ^ 2) * b) ^ 2 =
        (2 * r₀ * b - (1 - r₀ ^ 2) * a) ^ 2 := by
      have hsq4 : (r₀ ^ 2) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by rw [hr0_sq]
      linear_combination (1 + r₀ ^ 2) ^ 2 * hr0_sq
    linarith [sq_nonneg (2 * r₀ * b - (1 - r₀ ^ 2) * a)]
  have hcs : 2 * r₀ * a + (1 - r₀ ^ 2) * b ≤ r₀ * (1 + r₀ ^ 2) :=
    (abs_le.mp (abs_le_of_sq_le_sq hcs_sq (by positivity))).2
  have hstep1 : (1 - r₀ ^ 2) * b ≤ r₀ * ((1 - a) ^ 2 + b ^ 2) := by
    have : r₀ * (1 + r₀ ^ 2) - 2 * r₀ * a = r₀ * ((1 - a) ^ 2 + b ^ 2) := by
      rw [hr0_sq]; ring
    linarith
  have hmono : (1 - ρ ^ 2) * r₀ ≤ ρ * (1 - r₀ ^ 2) := by nlinarith
  have hmul : (1 - r₀ ^ 2) * ((1 - ρ ^ 2) * b) ≤ (1 - r₀ ^ 2) * (ρ * ((1 - a) ^ 2 + b ^ 2)) := by
    calc (1 - r₀ ^ 2) * ((1 - ρ ^ 2) * b)
        = (1 - ρ ^ 2) * ((1 - r₀ ^ 2) * b) := by ring
      _ ≤ (1 - ρ ^ 2) * (r₀ * ((1 - a) ^ 2 + b ^ 2)) :=
            mul_le_mul_of_nonneg_left hstep1 h1ρ_pos.le
      _ = ((1 - ρ ^ 2) * r₀) * ((1 - a) ^ 2 + b ^ 2) := by ring
      _ ≤ (ρ * (1 - r₀ ^ 2)) * ((1 - a) ^ 2 + b ^ 2) :=
            mul_le_mul_of_nonneg_right hmono (by positivity)
      _ = (1 - r₀ ^ 2) * (ρ * ((1 - a) ^ 2 + b ^ 2)) := by ring
  exact le_of_mul_le_mul_left hmul h1r0_pos

end PrivateHelpers

/-! ### 1. Pseudoinverse spectral condition number identities -/

section PinvL2CondNumberGeneral

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Bridge identifying `Matrix.pinvL2CondNumber` with the canonical rectangular condition number
carrier `PaperLib.Matrix.rectCondNumber`. -/
theorem pinvL2CondNumber_eq_rectCondNumber (A : Matrix m n 𝕜) :
    A.pinvL2CondNumber = PaperLib.Matrix.rectCondNumber A := by
  rw [pinvL2CondNumber_def, PaperLib.Matrix.rectCondNumber_def]

/-- Taking the Moore–Penrose pseudoinverse preserves `Matrix.pinvL2CondNumber`. -/
@[simp, grind =] theorem pinvL2CondNumber_pinv (A : Matrix m n 𝕜) :
    A.pinv.pinvL2CondNumber = A.pinvL2CondNumber := by
  rw [pinvL2CondNumber_eq_rectCondNumber, pinvL2CondNumber_eq_rectCondNumber,
    PaperLib.Matrix.rectCondNumber_pinv]

/-- Scaling by any nonzero scalar preserves `Matrix.pinvL2CondNumber`. -/
theorem pinvL2CondNumber_smul_of_ne_zero (A : Matrix m n 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    (c • A).pinvL2CondNumber = A.pinvL2CondNumber := by
  rw [pinvL2CondNumber_eq_rectCondNumber, pinvL2CondNumber_eq_rectCondNumber,
    PaperLib.Matrix.rectCondNumber_smul_of_ne_zero A hc]

end PinvL2CondNumberGeneral

section PinvL2CondNumberGeneralSquare

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- On a nonempty finite index type, the identity matrix has `pinvL2CondNumber = 1`. -/
@[simp, grind =] theorem pinvL2CondNumber_one [Nonempty n] :
    (1 : Matrix n n 𝕜).pinvL2CondNumber = 1 := by
  rw [pinvL2CondNumber_eq_rectCondNumber, PaperLib.Matrix.rectCondNumber_one]

end PinvL2CondNumberGeneralSquare

section PinvL2CondNumberReal

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Expresses `A.pinvL2CondNumber` in terms of `Matrix.spectralNorm`. -/
theorem pinvL2CondNumber_eq_spectralNorm_mul (A : Matrix m n ℝ) :
    A.pinvL2CondNumber = spectralNorm A * spectralNorm A.pinv :=
  rfl

/-- Transposition of a real matrix preserves `Matrix.pinvL2CondNumber`. -/
@[simp, grind =] theorem pinvL2CondNumber_transpose (A : Matrix m n ℝ) :
    Aᵀ.pinvL2CondNumber = A.pinvL2CondNumber := by
  rw [pinvL2CondNumber_eq_rectCondNumber, pinvL2CondNumber_eq_rectCondNumber,
    PaperLib.Matrix.rectCondNumber_transpose]

/-- For any nonzero real matrix `A`,
`A.pinvL2CondNumber / spectralNorm A = spectralNorm A.pinv`. -/
theorem pinvL2CondNumber_div_spectralNorm_of_ne_zero {A : Matrix m n ℝ} (hA : A ≠ 0) :
    A.pinvL2CondNumber / spectralNorm A = spectralNorm A.pinv := by
  rw [pinvL2CondNumber_eq_spectralNorm_mul,
    mul_div_cancel_left₀ _ (mt (spectralNorm_eq_zero_iff A).mp hA)]

end PinvL2CondNumberReal

/-! ### 2. Direct LSQR range-projection error and stopping criterion bounds -/

section RangeProjectionBounds

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Exact range-projection residual identity**: for every `A : Matrix m n ℝ`,
`b : EuclideanSpace ℝ m`, and `x_bar : EuclideanSpace ℝ n`,
`(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar =
  A.pinvᵀ.toEuclideanLin (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar))`. -/
theorem rangeProj_sub_eq_pinv_transpose_mul (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) :
    (A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar =
      A.pinvᵀ.toEuclideanLin (Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar)) := by
  rw [← mul_toEuclideanLin_apply, pinv_transpose_mul_transpose, map_sub,
    ← mul_toEuclideanLin_apply, mul_pinv_mul_self]

/-- **Direct range-projection error bound**: for every `A : Matrix m n ℝ`, `b`, and `x_bar`,
`‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖ ≤
  spectralNorm A.pinv * ‖Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar)‖`. -/
theorem norm_rangeProj_sub_le (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) :
    ‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖ ≤
      spectralNorm A.pinv * ‖Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar)‖ := by
  rw [rangeProj_sub_eq_pinv_transpose_mul]
  exact (norm_toEuclideanLin_le_spectralNorm A.pinvᵀ _).trans_eq (by rw [spectralNorm_transpose])

/-- **Pythagorean residual splitting**: for every `A : Matrix m n ℝ`, `b`, and `x_bar`,
`‖b - A.toEuclideanLin x_bar‖ ^ 2 =
  ‖b - (A * A.pinv).toEuclideanLin b‖ ^ 2 +
    ‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖ ^ 2`. -/
theorem norm_sq_residual_eq_add (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) :
    ‖b - A.toEuclideanLin x_bar‖ ^ 2 =
      ‖b - (A * A.pinv).toEuclideanLin b‖ ^ 2 +
        ‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖ ^ 2 := by
  have h := norm_toEuclideanLin_sub_sq_eq_pinv A b x_bar
  have h1 : ‖b - A.toEuclideanLin x_bar‖ = ‖A.toEuclideanLin x_bar - b‖ := norm_sub_rev _ _
  have h2 : ‖(1 - A * A.pinv).toEuclideanLin b‖ = ‖b - (A * A.pinv).toEuclideanLin b‖ := by
    rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply]
  have h3 : ‖A.toEuclideanLin (x_bar - A.pinv.toEuclideanLin b)‖ =
      ‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖ := by
    rw [map_sub, ← mul_toEuclideanLin_apply, norm_sub_rev]
  rw [h1, h, h2, h3, add_comm]

/-- **LSQR stopping criterion range-projection error bounds**: if `0 ≤ τ`,
`A.pinvL2CondNumber * τ < 1`, and the relative normal-equation stopping criterion
`‖Aᵀ.toEuclideanLin r_bar‖ ≤ τ * spectralNorm A * ‖r_bar‖` holds for
`r_bar = b - A.toEuclideanLin x_bar`, then the range-projection error satisfies both the optimal
residual-scaled bound `(κ τ / √(1 - (κ τ)^2)) * ‖r‖` and the right-hand-side bound
`(κ τ / (1 - κ τ)) * ‖b‖`. -/
theorem norm_rangeProj_sub_le_of_lsqr_stop (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hκτ : A.pinvL2CondNumber * τ < 1)
    (hstop : ‖Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar)‖ ≤
      τ * spectralNorm A * ‖b - A.toEuclideanLin x_bar‖) :
    ‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖ ≤
      (A.pinvL2CondNumber * τ / Real.sqrt (1 - (A.pinvL2CondNumber * τ) ^ 2)) *
        ‖b - (A * A.pinv).toEuclideanLin b‖ ∧
    ‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖ ≤
      (A.pinvL2CondNumber * τ / (1 - A.pinvL2CondNumber * τ)) * ‖b‖ := by
  set α : ℝ := A.pinvL2CondNumber * τ
  set e : ℝ := ‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖
  set ρ : ℝ := ‖b - (A * A.pinv).toEuclideanLin b‖
  set ρ_bar : ℝ := ‖b - A.toEuclideanLin x_bar‖
  have hα0 : 0 ≤ α := mul_nonneg A.pinvL2CondNumber_nonneg hτ
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hκτ
  have h1α2_pos : 0 < 1 - α ^ 2 := by nlinarith
  have he_le : e ≤ α * ρ_bar := by
    calc e ≤ spectralNorm A.pinv * ‖Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar)‖ :=
            norm_rangeProj_sub_le A b x_bar
      _ ≤ spectralNorm A.pinv * (τ * spectralNorm A * ρ_bar) :=
            mul_le_mul_of_nonneg_left hstop (spectralNorm_nonneg A.pinv)
      _ = α * ρ_bar := by
            dsimp only [α]
            rw [pinvL2CondNumber_eq_spectralNorm_mul]
            ring
  have hpyth : ρ_bar ^ 2 = ρ ^ 2 + e ^ 2 := norm_sq_residual_eq_add A b x_bar
  have he_sq : (1 - α ^ 2) * e ^ 2 ≤ α ^ 2 * ρ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) he_le 2
    rw [mul_pow, hpyth] at hsq
    linarith
  have hbound1 : e ≤ (α / Real.sqrt (1 - α ^ 2)) * ρ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, div_pow, Real.sq_sqrt h1α2_pos.le, ← mul_div_right_comm, le_div_iff₀ h1α2_pos]
    linarith
  have hρ_le_b : ρ ≤ ‖b‖ := by
    have hsub : b - (A * A.pinv).toEuclideanLin b = (1 - A * A.pinv).toEuclideanLin b := by
      rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply]
    simpa only [ρ, hsub] using norm_one_sub_mul_pinv_toEuclideanLin_le A b
  have hsqrt_ge : 1 - α ≤ Real.sqrt (1 - α ^ 2) :=
    (Real.le_sqrt h1α_pos.le h1α2_pos.le).mpr (by nlinarith)
  have hcoeff_le : α / Real.sqrt (1 - α ^ 2) ≤ α / (1 - α) :=
    div_le_div_of_nonneg_left hα0 h1α_pos hsqrt_ge
  have hbound2 : e ≤ (α / (1 - α)) * ‖b‖ :=
    hbound1.trans (mul_le_mul hcoeff_le hρ_le_b (norm_nonneg _) (by positivity))
  exact ⟨hbound1, hbound2⟩

/-- **Relaxed three-term LSQR stopping bound**: under the same hypotheses as
`Matrix.norm_rangeProj_sub_le_of_lsqr_stop`,
`‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖ ≤
  (3 * A.pinvL2CondNumber * τ +
    2 * (A.pinvL2CondNumber * τ) ^ 2 / (1 - A.pinvL2CondNumber * τ)) * ‖b‖`. -/
theorem norm_rangeProj_sub_le_three_mul (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) {τ : ℝ} (hτ : 0 ≤ τ)
    (hκτ : A.pinvL2CondNumber * τ < 1)
    (hstop : ‖Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar)‖ ≤
      τ * spectralNorm A * ‖b - A.toEuclideanLin x_bar‖) :
    ‖(A * A.pinv).toEuclideanLin b - A.toEuclideanLin x_bar‖ ≤
      (3 * A.pinvL2CondNumber * τ +
        2 * (A.pinvL2CondNumber * τ) ^ 2 / (1 - A.pinvL2CondNumber * τ)) * ‖b‖ := by
  have hbase := (norm_rangeProj_sub_le_of_lsqr_stop A b x_bar hτ hκτ hstop).2
  set α : ℝ := A.pinvL2CondNumber * τ
  have hα0 : 0 ≤ α := mul_nonneg A.pinvL2CondNumber_nonneg hτ
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hκτ
  have hcoeff : α / (1 - α) ≤ 3 * α + 2 * α ^ 2 / (1 - α) := by
    have hdiff : (3 * α + 2 * α ^ 2 / (1 - α)) - α / (1 - α) =
        α * (2 - α) / (1 - α) := by
      have hne : 1 - α ≠ 0 := h1α_pos.ne'
      field_simp; ring
    have hnn : 0 ≤ α * (2 - α) / (1 - α) := div_nonneg (by nlinarith) h1α_pos.le
    linarith
  have hrew : 3 * A.pinvL2CondNumber * τ +
      2 * (A.pinvL2CondNumber * τ) ^ 2 / (1 - A.pinvL2CondNumber * τ) =
      3 * α + 2 * α ^ 2 / (1 - α) := by simp only [α]; ring
  rw [hrew]
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg b))

end RangeProjectionBounds

/-! ### 3. Paige–Saunders backward perturbation matrix -/

section PaigeSaundersBackward

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The *Paige–Saunders backward perturbation matrix* associated with `(A, b, x_bar)`:
`0` when `r_bar := b - A.toEuclideanLin x_bar` vanishes, and otherwise
`-((1 / ‖r_bar‖ ^ 2) • Matrix.vecMulVec r_bar.ofLp (Aᵀ *ᵥ r_bar.ofLp))`. -/
noncomputable def lsqrBackwardPerturb (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) : Matrix m n ℝ :=
  let r_bar := b - A.toEuclideanLin x_bar
  if r_bar = 0 then 0
  else -((1 / ‖r_bar‖ ^ 2 : ℝ) • Matrix.vecMulVec r_bar.ofLp (Aᵀ *ᵥ r_bar.ofLp))

/-- Definitional formula for `Matrix.lsqrBackwardPerturb`. -/
theorem lsqrBackwardPerturb_def (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) :
    A.lsqrBackwardPerturb b x_bar =
      let r_bar := b - A.toEuclideanLin x_bar
      if r_bar = 0 then 0
      else -((1 / ‖r_bar‖ ^ 2 : ℝ) • Matrix.vecMulVec r_bar.ofLp (Aᵀ *ᵥ r_bar.ofLp)) := by rfl

/-- When `b = A.toEuclideanLin x_bar`, the Paige–Saunders backward perturbation vanishes. -/
@[simp, grind =] theorem lsqrBackwardPerturb_self (A : Matrix m n ℝ)
    (x_bar : EuclideanSpace ℝ n) :
    A.lsqrBackwardPerturb (A.toEuclideanLin x_bar) x_bar = 0 := by
  simp [lsqrBackwardPerturb_def]

/-- For the zero matrix, the Paige–Saunders backward perturbation vanishes. -/
@[simp, grind =] theorem lsqrBackwardPerturb_zero_matrix (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) :
    (0 : Matrix m n ℝ).lsqrBackwardPerturb b x_bar = 0 := by
  rw [lsqrBackwardPerturb_def]
  dsimp only
  split_ifs
  · rfl
  · ext i j; simp

/-- The Paige–Saunders backward perturbation matrix always has rank at most `1`. -/
theorem rank_lsqrBackwardPerturb_le_one (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) : (A.lsqrBackwardPerturb b x_bar).rank ≤ 1 := by
  rw [lsqrBackwardPerturb_def]
  dsimp only
  split_ifs with hr
  · rw [rank_zero]; exact Nat.zero_le 1
  · let r_bar := b - A.toEuclideanLin x_bar
    let L : Matrix m (Fin 1) ℝ := Matrix.of fun i _ ↦ -(1 / ‖r_bar‖ ^ 2) * r_bar.ofLp i
    let R : Matrix (Fin 1) n ℝ := Matrix.of fun _ j ↦ (Aᵀ *ᵥ r_bar.ofLp) j
    refine ((_ : Matrix m n ℝ).rank_le_iff_exists_eq_mul 1).mpr ⟨L, R, ?_⟩
    ext i j
    simp [L, R, r_bar, Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]

end PaigeSaundersBackward

section PaigeSaundersBackwardFull

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Exact spectral norm of the Paige–Saunders backward perturbation**:
`spectralNorm (A.lsqrBackwardPerturb b x_bar)` equals `0` when `r_bar = b - A x_bar = 0`, and
`‖Aᵀ.toEuclideanLin r_bar‖ / ‖r_bar‖` otherwise. -/
theorem spectralNorm_lsqrBackwardPerturb (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x_bar : EuclideanSpace ℝ n) :
    spectralNorm (A.lsqrBackwardPerturb b x_bar) =
      if b - A.toEuclideanLin x_bar = 0 then 0
      else ‖Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar)‖ / ‖b - A.toEuclideanLin x_bar‖ := by
  rw [lsqrBackwardPerturb_def]
  dsimp only
  split_ifs with hr
  · exact spectralNorm_zero
  · set r_bar := b - A.toEuclideanLin x_bar
    have hr_pos : 0 < ‖r_bar‖ := norm_pos_iff.mpr hr
    have hofLp : Aᵀ *ᵥ r_bar.ofLp = (Aᵀ.toEuclideanLin r_bar).ofLp := rfl
    rw [hofLp, spectralNorm_neg, spectralNorm_smul, spectralNorm_vecMulVec,
      abs_of_nonneg (by positivity)]
    have hr_ne : ‖r_bar‖ ≠ 0 := hr_pos.ne'
    field_simp

/-- **Orthogonality of the residual to the perturbed column space**: for `E = A.lsqrBackwardPerturb
b x_bar`, `(A + E)ᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar) = 0`. -/
theorem transpose_add_lsqrBackwardPerturb_mulVec_residual (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x_bar : EuclideanSpace ℝ n) :
    (A + A.lsqrBackwardPerturb b x_bar)ᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar) = 0 := by
  set r_bar := b - A.toEuclideanLin x_bar
  by_cases hr : r_bar = 0
  · rw [hr, map_zero]
  · have hr_pos : 0 < ‖r_bar‖ := norm_pos_iff.mpr hr
    have hE : A.lsqrBackwardPerturb b x_bar =
        -((1 / ‖r_bar‖ ^ 2 : ℝ) • Matrix.vecMulVec r_bar.ofLp (Aᵀ.toEuclideanLin r_bar).ofLp) := by
      rw [lsqrBackwardPerturb_def]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)
    have hET : (A.lsqrBackwardPerturb b x_bar)ᵀ =
        -((1 / ‖r_bar‖ ^ 2 : ℝ) • Matrix.vecMulVec (Aᵀ.toEuclideanLin r_bar).ofLp r_bar.ofLp) := by
      rw [hE, transpose_neg, transpose_smul, transpose_vecMulVec]
    rw [transpose_add, map_add, LinearMap.add_apply, hET, map_neg, LinearMap.neg_apply, map_smul,
      LinearMap.smul_apply, vecMulVec_toEuclideanLin_apply, real_inner_self_eq_norm_sq, smul_smul,
      one_div, inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'), one_smul, add_neg_cancel]

omit [DecidableEq m] in
/-- **Unconditional Paige–Saunders backward optimality**: for every `A`, `b`, and `x_bar`,
`x_bar` is a Euclidean least-squares minimizer of `(A + A.lsqrBackwardPerturb b x_bar, b)`. -/
theorem isLeastSquaresSol_add_lsqrBackwardPerturb (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x_bar : EuclideanSpace ℝ n) :
    (A + A.lsqrBackwardPerturb b x_bar).IsLeastSquaresSol b x_bar := by
  classical
  set E := A.lsqrBackwardPerturb b x_bar
  set r_bar := b - A.toEuclideanLin x_bar
  rw [isLeastSquaresSol_iff_normal_eq, conjTranspose_eq_transpose_of_trivial (A + E)]
  have hEx : ∃ c : ℝ, E.toEuclideanLin x_bar = c • r_bar := by
    by_cases hr : r_bar = 0
    · refine ⟨0, ?_⟩
      have hE0 : E = 0 := by
        rw [show E = A.lsqrBackwardPerturb b x_bar from rfl, lsqrBackwardPerturb_def]
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hr)
      simp [hE0]
    · have hE : E = -((1 / ‖r_bar‖ ^ 2 : ℝ) •
          Matrix.vecMulVec r_bar.ofLp (Aᵀ.toEuclideanLin r_bar).ofLp) := by
        rw [show E = A.lsqrBackwardPerturb b x_bar from rfl, lsqrBackwardPerturb_def]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)
      refine ⟨-(1 / ‖r_bar‖ ^ 2) * ⟪Aᵀ.toEuclideanLin r_bar, x_bar⟫_ℝ, ?_⟩
      rw [hE, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
        vecMulVec_toEuclideanLin_apply, smul_smul, ← neg_smul]
      congr 1; ring
  obtain ⟨c, hc⟩ := hEx
  have hres : b - (A + E).toEuclideanLin x_bar = (1 - c) • r_bar := by
    rw [map_add, LinearMap.add_apply, hc, sub_smul, one_smul, ← sub_sub]
  have hzero : (A + E)ᵀ.toEuclideanLin (b - (A + E).toEuclideanLin x_bar) = 0 := by
    rw [hres, map_smul, transpose_add_lsqrBackwardPerturb_mulVec_residual, smul_zero]
  rw [map_sub] at hzero
  rw [mul_toEuclideanLin_apply]
  exact (sub_eq_zero.mp hzero).symm

omit [DecidableEq m] in
/-- **Residual preservation under Galerkin orthogonality**: if
`⟪b - A.toEuclideanLin x_bar, A.toEuclideanLin x_bar⟫_ℝ = 0`, then the Paige–Saunders backward
perturbation annihilates `x_bar` and leaves the residual unchanged. -/
theorem add_lsqrBackwardPerturb_residual_eq_of_inner_eq_zero (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x_bar : EuclideanSpace ℝ n)
    (horth : ⟪b - A.toEuclideanLin x_bar, A.toEuclideanLin x_bar⟫_ℝ = 0) :
    (A.lsqrBackwardPerturb b x_bar).toEuclideanLin x_bar = 0 ∧
      b - (A + A.lsqrBackwardPerturb b x_bar).toEuclideanLin x_bar =
        b - A.toEuclideanLin x_bar := by
  classical
  set E := A.lsqrBackwardPerturb b x_bar
  set r_bar := b - A.toEuclideanLin x_bar
  have hEx : E.toEuclideanLin x_bar = 0 := by
    by_cases hr : r_bar = 0
    · have hE0 : E = 0 := by
        rw [show E = A.lsqrBackwardPerturb b x_bar from rfl, lsqrBackwardPerturb_def]
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hr)
      simp [hE0]
    · have hE : E = -((1 / ‖r_bar‖ ^ 2 : ℝ) •
          Matrix.vecMulVec r_bar.ofLp (Aᵀ.toEuclideanLin r_bar).ofLp) := by
        rw [show E = A.lsqrBackwardPerturb b x_bar from rfl, lsqrBackwardPerturb_def]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hr h)
      have hinner : ⟪Aᵀ.toEuclideanLin r_bar, x_bar⟫_ℝ = 0 := by
        rw [real_inner_comm, ← inner_toEuclideanLin_transpose, real_inner_comm, horth]
      rw [hE, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply,
        vecMulVec_toEuclideanLin_apply, hinner, zero_smul, smul_zero, neg_zero]
  refine ⟨hEx, ?_⟩
  rw [map_add, LinearMap.add_apply, hEx, add_zero]

end PaigeSaundersBackwardFull

/-! ### 4. Full-column-rank least-squares perturbation bounds (`Δb = 0`) -/

section LeastSquaresPerturbationBounds

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma l2_opNorm_pinv_mul_le_of_spectralNorm_le {A E : Matrix m n ℝ} {ε : ℝ}
    (hE : spectralNorm E ≤ ε * spectralNorm A) :
    (open scoped Matrix.Norms.L2Operator in ‖A.pinv‖ * ‖E‖) ≤ A.pinvL2CondNumber * ε := by
  open scoped Matrix.Norms.L2Operator in
  calc ‖A.pinv‖ * ‖E‖ ≤ ‖A.pinv‖ * (ε * ‖A‖) :=
        mul_le_mul_of_nonneg_left hE (norm_nonneg A.pinv)
    _ = A.pinvL2CondNumber * ε := by rw [pinvL2CondNumber_def]; ring

/-- **Full-column-rank stability under normwise perturbation**: if `A.mulVec` is injective,
`spectralNorm E ≤ ε * spectralNorm A`, and `A.pinvL2CondNumber * ε < 1`, then `(A + E).mulVec` is
injective. -/
theorem mulVec_injective_add_of_pinvL2CondNumber_mul_lt_one {A E : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ}
    (hE : spectralNorm E ≤ ε * spectralNorm A) (hκ : A.pinvL2CondNumber * ε < 1) :
    Function.Injective (A + E).mulVec :=
  (PaperLib.Matrix.mulVec_injective_add_and_l2_opNorm_pinv_le hA
    ((l2_opNorm_pinv_mul_le_of_spectralNorm_le hE).trans_lt hκ)).1

/-- Under full column rank of `A`, `spectralNorm E ≤ ε * spectralNorm A`, and
`A.pinvL2CondNumber * ε < 1`, the perturbed matrix satisfies `(A + E).rank = Fintype.card n`. -/
theorem rank_add_eq_card_of_pinvL2CondNumber_mul_lt_one {A E : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ}
    (hE : spectralNorm E ≤ ε * spectralNorm A) (hκ : A.pinvL2CondNumber * ε < 1) :
    (A + E).rank = Fintype.card n :=
  (A + E).rank_eq_card_iff_mulVec_injective.mpr
    (mulVec_injective_add_of_pinvL2CondNumber_mul_lt_one hA hE hκ)

/-- Under full column rank of `A`, `spectralNorm E ≤ ε * spectralNorm A`, and
`A.pinvL2CondNumber * ε < 1`, the perturbed pseudoinverse satisfies `(A + E).pinv * (A + E) = 1`. -/
theorem pinv_add_mul_self_eq_one_of_pinvL2CondNumber_mul_lt_one {A E : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ}
    (hE : spectralNorm E ≤ ε * spectralNorm A) (hκ : A.pinvL2CondNumber * ε < 1) :
    (A + E).pinv * (A + E) = 1 :=
  pinv_mul_self_eq_one_of_mulVec_injective
    (mulVec_injective_add_of_pinvL2CondNumber_mul_lt_one hA hE hκ)

/-- **Perturbed pseudoinverse spectral-norm bound**: if `A.mulVec` is injective,
`spectralNorm E ≤ ε * spectralNorm A`, and `A.pinvL2CondNumber * ε < 1`, then
`spectralNorm (A + E).pinv ≤ spectralNorm A.pinv / (1 - A.pinvL2CondNumber * ε)`. -/
theorem spectralNorm_pinv_add_le {A E : Matrix m n ℝ} (hA : Function.Injective A.mulVec) {ε : ℝ}
    (hE : spectralNorm E ≤ ε * spectralNorm A) (hκ : A.pinvL2CondNumber * ε < 1) :
    spectralNorm (A + E).pinv ≤ spectralNorm A.pinv / (1 - A.pinvL2CondNumber * ε) := by
  open scoped Matrix.Norms.L2Operator in
  have hle : ‖A.pinv‖ * ‖E‖ ≤ A.pinvL2CondNumber * ε :=
    l2_opNorm_pinv_mul_le_of_spectralNorm_le hE
  exact (PaperLib.Matrix.mulVec_injective_add_and_l2_opNorm_pinv_le hA (hle.trans_lt hκ)).2.trans
    (div_le_div_of_nonneg_left (norm_nonneg A.pinv) (sub_pos.mpr hκ) (sub_le_sub_left hle 1))

/-- **Refined residual-forcing perturbation bound**: under full column rank of `A`, `0 ≤ ε`,
`spectralNorm E ≤ ε * spectralNorm A`, and `A.pinvL2CondNumber * ε < 1`, the residual forcing term
`(A + E).pinv.toEuclideanLin r` for `r = b - A.toEuclideanLin (A.pinv.toEuclideanLin b)` satisfies
`‖(A + E).pinv.toEuclideanLin r‖ ≤
  (A.pinvL2CondNumber * ε / (1 - (A.pinvL2CondNumber * ε) ^ 2)) * spectralNorm A.pinv * ‖r‖`. -/
theorem norm_pinv_add_apply_residual_le {A E : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    {ε : ℝ} (hε : 0 ≤ ε) (hE : spectralNorm E ≤ ε * spectralNorm A)
    (hκ : A.pinvL2CondNumber * ε < 1) (b : EuclideanSpace ℝ m) :
    ‖(A + E).pinv.toEuclideanLin (b - A.toEuclideanLin (A.pinv.toEuclideanLin b))‖ ≤
      (A.pinvL2CondNumber * ε / (1 - (A.pinvL2CondNumber * ε) ^ 2)) *
        spectralNorm A.pinv * ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ := by
  set r : EuclideanSpace ℝ m := b - A.toEuclideanLin (A.pinv.toEuclideanLin b)
  set y : EuclideanSpace ℝ n := (A + E).pinv.toEuclideanLin r
  set ρ : ℝ := A.pinvL2CondNumber * ε
  have hρ0 : 0 ≤ ρ := mul_nonneg A.pinvL2CondNumber_nonneg hε
  have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
  by_cases hy : y = 0
  · rw [hy, norm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg hρ0 h1ρ2_pos.le) (spectralNorm_nonneg A.pinv))
      (norm_nonneg r)
  by_cases hApinv : spectralNorm A.pinv = 0
  · exfalso
    have hpinv0 : A.pinv = 0 := (spectralNorm_eq_zero_iff A.pinv).mp hApinv
    have h1 : (1 : Matrix n n ℝ) = 0 := by
      rw [← pinv_mul_self_eq_one_of_mulVec_injective hA, hpinv0, Matrix.zero_mul]
    have hy0 : y = 0 := by
      rw [← one_toEuclideanLin_apply y, h1, map_zero, LinearMap.zero_apply]
    exact hy hy0
  have hApinv_pos : 0 < spectralNorm A.pinv :=
    lt_of_le_of_ne (spectralNorm_nonneg A.pinv) (Ne.symm hApinv)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  set σ : ℝ := (spectralNorm A.pinv)⁻¹
  have hσ_pos : 0 < σ := inv_pos.mpr hApinv_pos
  have hσy_pos : 0 < σ * ‖y‖ := mul_pos hσ_pos hy_pos
  have hleft : A.pinv * A = 1 := pinv_mul_self_eq_one_of_mulVec_injective hA
  have hAy_lower : σ * ‖y‖ ≤ ‖A.toEuclideanLin y‖ := by
    have h1 : ‖y‖ ≤ spectralNorm A.pinv * ‖A.toEuclideanLin y‖ := by
      conv_lhs => rw [← one_toEuclideanLin_apply y, ← hleft, mul_toEuclideanLin_apply]
      exact norm_toEuclideanLin_le_spectralNorm A.pinv _
    rw [show σ * ‖y‖ = ‖y‖ / spectralNorm A.pinv by rw [inv_mul_eq_div]]
    exact (div_le_iff₀ hApinv_pos).mpr (by linarith)
  have hE_le_ρσ : spectralNorm E ≤ ρ * σ := by
    rw [show ρ * σ = (A.pinvL2CondNumber * ε) / spectralNorm A.pinv by rw [div_eq_mul_inv]]
    exact (le_div_iff₀ hApinv_pos).mpr (by
      calc spectralNorm E * spectralNorm A.pinv
          ≤ (ε * spectralNorm A) * spectralNorm A.pinv :=
              mul_le_mul_of_nonneg_right hE (spectralNorm_nonneg A.pinv)
        _ = A.pinvL2CondNumber * ε := by
            rw [pinvL2CondNumber_eq_spectralNorm_mul]; ring)
  set P : Matrix m m ℝ := A * A.pinv
  set u₁ : EuclideanSpace ℝ m := P.toEuclideanLin (E.toEuclideanLin y)
  set u₂ : EuclideanSpace ℝ m := (1 - P).toEuclideanLin (E.toEuclideanLin y)
  set p : ℝ := ‖u₁‖
  set q : ℝ := ‖u₂‖
  have hEy_pyth : p ^ 2 + q ^ 2 = ‖E.toEuclideanLin y‖ ^ 2 :=
    (norm_sq_eq_norm_mul_pinv_sq_add_norm_one_sub_sq A (E.toEuclideanLin y)).symm
  have hEy_le : ‖E.toEuclideanLin y‖ ≤ ρ * (σ * ‖y‖) := by
    calc ‖E.toEuclideanLin y‖
        ≤ spectralNorm E * ‖y‖ := norm_toEuclideanLin_le_spectralNorm E y
      _ ≤ (ρ * σ) * ‖y‖ := mul_le_mul_of_nonneg_right hE_le_ρσ hy_pos.le
      _ = ρ * (σ * ‖y‖) := by ring
  have hr_eq : r = (1 - P).toEuclideanLin b := by
    dsimp only [r, P]
    rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply, mul_toEuclideanLin_apply]
  have hQ_inner : ‖(A + E).toEuclideanLin y‖ ^ 2 = ⟪(A + E).toEuclideanLin y, r⟫_ℝ := by
    have hQy : (A + E).toEuclideanLin y = ((A + E) * (A + E).pinv).toEuclideanLin r := by
      dsimp only [y]; rw [mul_toEuclideanLin_apply]
    rw [hQy, ← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose, mul_pinv_transpose,
      ← mul_toEuclideanLin_apply, mul_pinv_idem, real_inner_comm]
  have hsplit_AEy : (A + E).toEuclideanLin y = (A.toEuclideanLin y + u₁) + u₂ := by
    have hEy : E.toEuclideanLin y = u₁ + u₂ := by
      dsimp only [u₁, u₂, P]
      rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply]; abel
    rw [map_add, LinearMap.add_apply, hEy, add_assoc]
  have horth_AEy : ⟪A.toEuclideanLin y + u₁, u₂⟫_ℝ = 0 := by
    rw [inner_add_left, inner_toEuclideanLin_one_sub_mul_pinv_real A y (E.toEuclideanLin y),
      inner_mul_pinv_one_sub_mul_pinv A (E.toEuclideanLin y) (E.toEuclideanLin y), add_zero]
  have hnorm_AEy : ‖(A + E).toEuclideanLin y‖ ^ 2 = ‖A.toEuclideanLin y + u₁‖ ^ 2 + q ^ 2 := by
    rw [hsplit_AEy, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _ horth_AEy, ← sq, ← sq]
  have hinner_r : ⟪(A + E).toEuclideanLin y, r⟫_ℝ = ⟪u₂, r⟫_ℝ := by
    rw [hsplit_AEy, inner_add_left, hr_eq, inner_add_left,
      inner_toEuclideanLin_one_sub_mul_pinv_real A y b,
      inner_mul_pinv_one_sub_mul_pinv A (E.toEuclideanLin y) b, add_zero, zero_add]
  have hp_le_σy : p ≤ σ * ‖y‖ := by
    have hp_le_Ey : p ≤ ‖E.toEuclideanLin y‖ := norm_mul_pinv_toEuclideanLin_le A _
    have hρ_le1 : ρ ≤ 1 := hκ.le
    calc p ≤ ‖E.toEuclideanLin y‖ := hp_le_Ey
      _ ≤ ρ * (σ * ‖y‖) := hEy_le
      _ ≤ 1 * (σ * ‖y‖) := mul_le_mul_of_nonneg_right hρ_le1 hσy_pos.le
      _ = σ * ‖y‖ := one_mul _
  have hrev_tri : σ * ‖y‖ - p ≤ ‖A.toEuclideanLin y + u₁‖ := by
    have h1 : ‖A.toEuclideanLin y‖ - ‖u₁‖ ≤ ‖A.toEuclideanLin y + u₁‖ := by
      have := norm_sub_norm_le (A.toEuclideanLin y + u₁) u₁
      simpa only [add_sub_cancel_right] using (by
        have h2 := norm_add_le (A.toEuclideanLin y + u₁) (-u₁)
        rw [add_neg_cancel_right, norm_neg] at h2
        linarith)
    linarith
  have hquad : (σ * ‖y‖ - p) ^ 2 + q ^ 2 ≤ q * ‖r‖ := by
    calc (σ * ‖y‖ - p) ^ 2 + q ^ 2
        ≤ ‖A.toEuclideanLin y + u₁‖ ^ 2 + q ^ 2 :=
            add_le_add (pow_le_pow_left₀ (sub_nonneg.mpr hp_le_σy) hrev_tri 2) le_rfl
      _ = ‖(A + E).toEuclideanLin y‖ ^ 2 := hnorm_AEy.symm
      _ = ⟪u₂, r⟫_ℝ := hQ_inner.trans hinner_r
      _ ≤ q * ‖r‖ := real_inner_le_norm u₂ r
  set a : ℝ := p / (σ * ‖y‖)
  set b_ : ℝ := q / (σ * ‖y‖)
  have hdisc : a ^ 2 + b_ ^ 2 ≤ ρ ^ 2 := by
    have hsum : a ^ 2 + b_ ^ 2 = (p ^ 2 + q ^ 2) / (σ * ‖y‖) ^ 2 := by
      simp only [a, b_, div_pow, add_div]
    rw [hsum, hEy_pyth, div_le_iff₀ (sq_pos_of_pos hσy_pos)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hEy_le 2
    linarith [mul_pow ρ (σ * ‖y‖) 2]
  have halg := one_sub_sq_mul_le_of_sq_add_sq_le hρ0 hκ hdisc
  have hscaled : ((1 - a) ^ 2 + b_ ^ 2) * (σ * ‖y‖) ≤ b_ * ‖r‖ := by
    have hne : σ * ‖y‖ ≠ 0 := hσy_pos.ne'
    have hrew1 : ((1 - a) ^ 2 + b_ ^ 2) * (σ * ‖y‖) ^ 2 = (σ * ‖y‖ - p) ^ 2 + q ^ 2 := by
      simp only [a, b_]; field_simp
    have hrew2 : (b_ * ‖r‖) * (σ * ‖y‖) = q * ‖r‖ := by
      simp only [b_]; field_simp
    refine le_of_mul_le_mul_right ?_ hσy_pos
    calc ((1 - a) ^ 2 + b_ ^ 2) * (σ * ‖y‖) * (σ * ‖y‖)
        = ((1 - a) ^ 2 + b_ ^ 2) * (σ * ‖y‖) ^ 2 := by ring
      _ = (σ * ‖y‖ - p) ^ 2 + q ^ 2 := hrew1
      _ ≤ q * ‖r‖ := hquad
      _ = (b_ * ‖r‖) * (σ * ‖y‖) := hrew2.symm
  have ha_lt1 : a < 1 := by
    have ha_le : a ^ 2 ≤ ρ ^ 2 := by linarith [sq_nonneg b_]
    have ha_le_ρ : a ≤ ρ := (abs_le.mp (abs_le_of_sq_le_sq ha_le hρ0)).2
    exact ha_le_ρ.trans_lt hκ
  have hden_pos : 0 < (1 - a) ^ 2 + b_ ^ 2 := by nlinarith [sq_nonneg b_]
  have hmain : (1 - ρ ^ 2) * (σ * ‖y‖) ≤ ρ * ‖r‖ := by
    refine le_of_mul_le_mul_left ?_ hden_pos
    calc ((1 - a) ^ 2 + b_ ^ 2) * ((1 - ρ ^ 2) * (σ * ‖y‖))
        = (1 - ρ ^ 2) * (((1 - a) ^ 2 + b_ ^ 2) * (σ * ‖y‖)) := by ring
      _ ≤ (1 - ρ ^ 2) * (b_ * ‖r‖) := mul_le_mul_of_nonneg_left hscaled h1ρ2_pos.le
      _ = ((1 - ρ ^ 2) * b_) * ‖r‖ := by ring
      _ ≤ (ρ * ((1 - a) ^ 2 + b_ ^ 2)) * ‖r‖ := mul_le_mul_of_nonneg_right halg (norm_nonneg r)
      _ = ((1 - a) ^ 2 + b_ ^ 2) * (ρ * ‖r‖) := by ring
  have hy_bound : (1 - ρ ^ 2) * ‖y‖ ≤ ρ * spectralNorm A.pinv * ‖r‖ := by
    have hmul := mul_le_mul_of_nonneg_left hmain hApinv_pos.le
    have hinv : spectralNorm A.pinv * σ = 1 := mul_inv_cancel₀ hApinv_pos.ne'
    calc (1 - ρ ^ 2) * ‖y‖
        = (1 - ρ ^ 2) * ((spectralNorm A.pinv * σ) * ‖y‖) := by rw [hinv, one_mul]
      _ = spectralNorm A.pinv * ((1 - ρ ^ 2) * (σ * ‖y‖)) := by ring
      _ ≤ spectralNorm A.pinv * (ρ * ‖r‖) := hmul
      _ = ρ * spectralNorm A.pinv * ‖r‖ := by ring
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ h1ρ2_pos]
  linarith

/-- **Full-column-rank least-squares forward perturbation bound (`‖A⁺‖` form, `Δb = 0`)**:
if `A.mulVec` is injective, `0 ≤ ε`, `spectralNorm E ≤ ε * spectralNorm A`, and
`A.pinvL2CondNumber * ε < 1`, then for every `b : EuclideanSpace ℝ m`,
`‖A.pinv.toEuclideanLin b - (A + E).pinv.toEuclideanLin b‖ ≤
  (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) *
    (‖A.pinv.toEuclideanLin b‖ +
      spectralNorm A.pinv * ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖)`. -/
theorem norm_pinv_add_apply_sub_le {A E : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    {ε : ℝ} (hε : 0 ≤ ε) (hE : spectralNorm E ≤ ε * spectralNorm A)
    (hκ : A.pinvL2CondNumber * ε < 1) (b : EuclideanSpace ℝ m) :
    ‖A.pinv.toEuclideanLin b - (A + E).pinv.toEuclideanLin b‖ ≤
      (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) *
        (‖A.pinv.toEuclideanLin b‖ +
          spectralNorm A.pinv * ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖) := by
  set x := A.pinv.toEuclideanLin b
  set r := b - A.toEuclideanLin x
  set x_hat := (A + E).pinv.toEuclideanLin b
  set ρ := A.pinvL2CondNumber * ε
  have hρ0 : 0 ≤ ρ := mul_nonneg A.pinvL2CondNumber_nonneg hε
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hκ
  have hleft_AE : (A + E).pinv * (A + E) = 1 :=
    pinv_add_mul_self_eq_one_of_pinvL2CondNumber_mul_lt_one hA hE hκ
  have hdiff : x_hat - x =
      (A + E).pinv.toEuclideanLin r - (A + E).pinv.toEuclideanLin (E.toEuclideanLin x) := by
    have hbx : r - E.toEuclideanLin x = b - (A + E).toEuclideanLin x := by
      dsimp only [r]; rw [map_add, LinearMap.add_apply]; abel
    rw [← map_sub, hbx, map_sub, ← mul_toEuclideanLin_apply, hleft_AE, one_toEuclideanLin_apply]
  have hterm1 : ‖(A + E).pinv.toEuclideanLin (E.toEuclideanLin x)‖ ≤
      (ρ / (1 - ρ)) * ‖x‖ := by
    calc ‖(A + E).pinv.toEuclideanLin (E.toEuclideanLin x)‖
        ≤ spectralNorm (A + E).pinv * ‖E.toEuclideanLin x‖ :=
            norm_toEuclideanLin_le_spectralNorm _ _
      _ ≤ spectralNorm (A + E).pinv * (spectralNorm E * ‖x‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm E x)
              (spectralNorm_nonneg _)
      _ ≤ (spectralNorm A.pinv / (1 - ρ)) * ((ε * spectralNorm A) * ‖x‖) :=
            mul_le_mul (spectralNorm_pinv_add_le hA hE hκ)
              (mul_le_mul_of_nonneg_right hE (norm_nonneg x))
              (mul_nonneg (spectralNorm_nonneg E) (norm_nonneg x))
              (div_nonneg (spectralNorm_nonneg A.pinv) h1ρ_pos.le)
      _ = (ρ / (1 - ρ)) * ‖x‖ := by
            dsimp only [ρ]
            rw [pinvL2CondNumber_eq_spectralNorm_mul]
            ring
  have hterm2 : ‖(A + E).pinv.toEuclideanLin r‖ ≤ (ρ / (1 - ρ)) * (spectralNorm A.pinv * ‖r‖) := by
    have h1 := norm_pinv_add_apply_residual_le hA hε hE hκ b
    have hfrac : ρ / (1 - ρ ^ 2) ≤ ρ / (1 - ρ) :=
      div_le_div_of_nonneg_left hρ0 h1ρ_pos (by nlinarith)
    calc ‖(A + E).pinv.toEuclideanLin r‖
        ≤ (ρ / (1 - ρ ^ 2)) * spectralNorm A.pinv * ‖r‖ := h1
      _ = (ρ / (1 - ρ ^ 2)) * (spectralNorm A.pinv * ‖r‖) := by ring
      _ ≤ (ρ / (1 - ρ)) * (spectralNorm A.pinv * ‖r‖) :=
            mul_le_mul_of_nonneg_right hfrac
              (mul_nonneg (spectralNorm_nonneg A.pinv) (norm_nonneg r))
  calc ‖x - x_hat‖
      = ‖x_hat - x‖ := norm_sub_rev x x_hat
    _ = ‖(A + E).pinv.toEuclideanLin r - (A + E).pinv.toEuclideanLin (E.toEuclideanLin x)‖ :=
          congrArg norm hdiff
    _ ≤ ‖(A + E).pinv.toEuclideanLin r‖ +
          ‖(A + E).pinv.toEuclideanLin (E.toEuclideanLin x)‖ := norm_sub_le _ _
    _ ≤ (ρ / (1 - ρ)) * (spectralNorm A.pinv * ‖r‖) + (ρ / (1 - ρ)) * ‖x‖ :=
          add_le_add hterm2 hterm1
    _ = (ρ / (1 - ρ)) * (‖x‖ + spectralNorm A.pinv * ‖r‖) := by ring

/-- **Full-column-rank least-squares forward perturbation bound (`κ / ‖A‖` form, `Δb = 0`)**:
on `[Nonempty n]`, if `A.mulVec` is injective, `0 ≤ ε`, `spectralNorm E ≤ ε * spectralNorm A`, and
`A.pinvL2CondNumber * ε < 1`, then `0 < spectralNorm A` and
`‖A.pinv.toEuclideanLin b - (A + E).pinv.toEuclideanLin b‖ ≤
  (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) *
    (‖A.pinv.toEuclideanLin b‖ +
      (A.pinvL2CondNumber / spectralNorm A) *
        ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖)`. -/
theorem norm_pinv_add_apply_sub_le_cond_div_spectralNorm [Nonempty n] {A E : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : spectralNorm E ≤ ε * spectralNorm A) (hκ : A.pinvL2CondNumber * ε < 1)
    (b : EuclideanSpace ℝ m) :
    0 < spectralNorm A ∧
      ‖A.pinv.toEuclideanLin b - (A + E).pinv.toEuclideanLin b‖ ≤
        (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) *
          (‖A.pinv.toEuclideanLin b‖ +
            (A.pinvL2CondNumber / spectralNorm A) *
              ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖) := by
  have hAne : A ≠ 0 := by
    intro h0
    obtain ⟨j₀⟩ := ‹Nonempty n›
    have hmul : A *ᵥ (Pi.single j₀ (1 : ℝ) : n → ℝ) = A *ᵥ 0 := by
      rw [h0, Matrix.zero_mulVec, Matrix.zero_mulVec]
    have heq : (Pi.single j₀ (1 : ℝ) : n → ℝ) = 0 := hA hmul
    simpa using congrFun heq j₀
  have hA_pos : 0 < spectralNorm A :=
    lt_of_le_of_ne (spectralNorm_nonneg A) (Ne.symm (mt (spectralNorm_eq_zero_iff A).mp hAne))
  refine ⟨hA_pos, ?_⟩
  rw [pinvL2CondNumber_div_spectralNorm_of_ne_zero hAne]
  exact norm_pinv_add_apply_sub_le hA hε hE hκ b

/-- **Consistent least-squares perturbation specialization**: if `A.mulVec` is injective, `0 ≤ ε`,
`spectralNorm E ≤ ε * spectralNorm A`, `A.pinvL2CondNumber * ε < 1`, and `A.toEuclideanLin x = b`,
then `‖x - (A + E).pinv.toEuclideanLin b‖ ≤
  (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) * ‖x‖`. -/
theorem norm_pinv_add_apply_sub_le_of_consistent {A E : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : spectralNorm E ≤ ε * spectralNorm A) (hκ : A.pinvL2CondNumber * ε < 1)
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} (hcons : A.toEuclideanLin x = b) :
    ‖x - (A + E).pinv.toEuclideanLin b‖ ≤
      (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) * ‖x‖ := by
  have hx : A.pinv.toEuclideanLin b = x := by
    rw [← hcons, ← mul_toEuclideanLin_apply,
      pinv_mul_self_eq_one_of_mulVec_injective hA, one_toEuclideanLin_apply]
  have h := norm_pinv_add_apply_sub_le hA hε hE hκ b
  rwa [hx, hcons, sub_self, norm_zero, mul_zero, add_zero] at h

/-- **Range-projector spectral-norm perturbation bound**: if `A.mulVec` is injective, `0 ≤ ε`,
`spectralNorm E ≤ ε * spectralNorm A`, and `A.pinvL2CondNumber * ε < 1`, then
`spectralNorm ((A + E) * (A + E).pinv - A * A.pinv) ≤
  min 1 (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε))`. -/
theorem spectralNorm_rangeProj_add_sub_le {A E : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : spectralNorm E ≤ ε * spectralNorm A) (hκ : A.pinvL2CondNumber * ε < 1) :
    spectralNorm ((A + E) * (A + E).pinv - A * A.pinv) ≤
      min 1 (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) := by
  set P : Matrix m m ℝ := A * A.pinv
  set P_hat : Matrix m m ℝ := (A + E) * (A + E).pinv
  set ρ : ℝ := A.pinvL2CondNumber * ε
  have hρ0 : 0 ≤ ρ := mul_nonneg A.pinvL2CondNumber_nonneg hε
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hκ
  have hdecomp : ∀ v : EuclideanSpace ℝ m,
      ‖(P_hat - P).toEuclideanLin v‖ ^ 2 =
        ‖P_hat.toEuclideanLin ((1 - P).toEuclideanLin v)‖ ^ 2 +
          ‖(1 - P_hat).toEuclideanLin (P.toEuclideanLin v)‖ ^ 2 := fun v ↦ by
    have hsplit : (P_hat - P).toEuclideanLin v =
        P_hat.toEuclideanLin ((1 - P).toEuclideanLin v) -
          (1 - P_hat).toEuclideanLin (P.toEuclideanLin v) := by
      simp only [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply]; abel
    have horth : ⟪P_hat.toEuclideanLin ((1 - P).toEuclideanLin v),
        (1 - P_hat).toEuclideanLin (P.toEuclideanLin v)⟫_ℝ = 0 :=
      inner_mul_pinv_one_sub_mul_pinv (A + E) _ _
    rw [hsplit, sub_eq_add_neg, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) _ _
        (by rw [inner_neg_right, horth, neg_zero]),
      norm_neg, ← sq, ← sq]
  refine le_min ?_ ?_
  · refine (spectralNorm_le_iff zero_le_one).mpr fun v ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have h1 : ‖P_hat.toEuclideanLin ((1 - P).toEuclideanLin v)‖ ≤ ‖(1 - P).toEuclideanLin v‖ :=
      norm_mul_pinv_toEuclideanLin_le (A + E) ((1 - P).toEuclideanLin v)
    have h2 : ‖(1 - P_hat).toEuclideanLin (P.toEuclideanLin v)‖ ≤ ‖P.toEuclideanLin v‖ :=
      norm_one_sub_mul_pinv_toEuclideanLin_le (A + E) (P.toEuclideanLin v)
    rw [hdecomp v, norm_sq_eq_norm_mul_pinv_sq_add_norm_one_sub_sq A v,
      add_comm (‖(A * A.pinv).toEuclideanLin v‖ ^ 2)]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  · refine (spectralNorm_le_iff (div_nonneg hρ0 h1ρ_pos.le)).mpr fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (div_nonneg hρ0 h1ρ_pos.le) (norm_nonneg v))).mp ?_
    have hterm1 : ‖P_hat.toEuclideanLin ((1 - P).toEuclideanLin v)‖ ≤
        (ρ / (1 - ρ)) * ‖(1 - P).toEuclideanLin v‖ := by
      set w := (1 - P).toEuclideanLin v
      set z := P_hat.toEuclideanLin w
      set y := (A + E).pinv.toEuclideanLin w
      by_cases hz : z = 0
      · rw [hz, norm_zero]
        exact mul_nonneg (div_nonneg hρ0 h1ρ_pos.le) (norm_nonneg w)
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hz_eq : z = (A + E).toEuclideanLin y := by
        dsimp only [z, y, P_hat]; rw [mul_toEuclideanLin_apply]
      have hz_sq : ‖z‖ ^ 2 = ⟪E.toEuclideanLin y, w⟫_ℝ := by
        calc ‖z‖ ^ 2
            = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
          _ = ⟪z, w⟫_ℝ := by
                dsimp only [z, P_hat]
                rw [inner_toEuclideanLin_transpose, mul_pinv_transpose, ← mul_toEuclideanLin_apply,
                  mul_pinv_idem, real_inner_comm]
          _ = ⟪(A + E).toEuclideanLin y, w⟫_ℝ := by rw [hz_eq]
          _ = ⟪A.toEuclideanLin y, w⟫_ℝ + ⟪E.toEuclideanLin y, w⟫_ℝ := by
                rw [map_add, LinearMap.add_apply, inner_add_left]
          _ = ⟪E.toEuclideanLin y, w⟫_ℝ := by
                rw [inner_toEuclideanLin_one_sub_mul_pinv_real A y v, zero_add]
      have hy_eq : y = (A + E).pinv.toEuclideanLin z := by
        have hmul := mul_toEuclideanLin_apply (A + E).pinv ((A + E) * (A + E).pinv) w
        rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv] at hmul
        exact hmul
      have hsq_le : ‖z‖ ^ 2 ≤ ((ρ / (1 - ρ)) * ‖w‖) * ‖z‖ := by
        calc ‖z‖ ^ 2
            = ⟪E.toEuclideanLin y, w⟫_ℝ := hz_sq
          _ ≤ ‖E.toEuclideanLin y‖ * ‖w‖ := real_inner_le_norm _ _
          _ ≤ (spectralNorm E * ‖y‖) * ‖w‖ :=
                mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_spectralNorm E y) (norm_nonneg w)
          _ ≤ (spectralNorm E * (spectralNorm (A + E).pinv * ‖z‖)) * ‖w‖ := by
                rw [hy_eq]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm _ z)
                    (spectralNorm_nonneg E)) (norm_nonneg w)
          _ ≤ ((ε * spectralNorm A) * ((spectralNorm A.pinv / (1 - ρ)) * ‖z‖)) * ‖w‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hE
                    (mul_le_mul_of_nonneg_right (spectralNorm_pinv_add_le hA hE hκ) hz_pos.le)
                    (mul_nonneg (spectralNorm_nonneg _) hz_pos.le)
                    (mul_nonneg hε (spectralNorm_nonneg A)))
                  (norm_nonneg w)
          _ = ((ρ / (1 - ρ)) * ‖w‖) * ‖z‖ := by
                dsimp only [ρ]
                rw [pinvL2CondNumber_eq_spectralNorm_mul]
                ring
      exact le_of_mul_le_mul_right (by rwa [sq] at hsq_le) hz_pos
    have hterm2 : ‖(1 - P_hat).toEuclideanLin (P.toEuclideanLin v)‖ ≤
        (ρ / (1 - ρ)) * ‖P.toEuclideanLin v‖ := by
      have h1P_AE : (1 - P_hat) * (A + E) = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self]
      set u : EuclideanSpace ℝ n := A.pinv.toEuclideanLin (P.toEuclideanLin v)
      have hAP : P.toEuclideanLin v = A.toEuclideanLin u := by
        change (A * A.pinv).toEuclideanLin v =
          A.toEuclideanLin (A.pinv.toEuclideanLin ((A * A.pinv).toEuclideanLin v))
        rw [← mul_toEuclideanLin_apply, ← mul_toEuclideanLin_apply, ← Matrix.mul_assoc,
          mul_pinv_mul_self]
      have hact : (1 - P_hat).toEuclideanLin (P.toEuclideanLin v) =
          -(1 - P_hat).toEuclideanLin (E.toEuclideanLin u) := by
        have hzero : (1 - P_hat).toEuclideanLin ((A + E).toEuclideanLin u) = 0 := by
          rw [← mul_toEuclideanLin_apply, h1P_AE, map_zero, LinearMap.zero_apply]
        rw [map_add, LinearMap.add_apply, map_add, ← hAP] at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      have hρ_le : ρ ≤ ρ / (1 - ρ) :=
        (le_div_iff₀ h1ρ_pos).mpr (by nlinarith)
      calc ‖(1 - P_hat).toEuclideanLin (P.toEuclideanLin v)‖
          = ‖(1 - P_hat).toEuclideanLin (E.toEuclideanLin u)‖ := by
              rw [hact, norm_neg]
        _ ≤ ‖E.toEuclideanLin u‖ :=
              norm_one_sub_mul_pinv_toEuclideanLin_le (A + E) _
        _ ≤ spectralNorm E * ‖u‖ :=
              norm_toEuclideanLin_le_spectralNorm E _
        _ ≤ spectralNorm E * (spectralNorm A.pinv * ‖P.toEuclideanLin v‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_spectralNorm A.pinv _)
                (spectralNorm_nonneg E)
        _ ≤ (ε * spectralNorm A) * (spectralNorm A.pinv * ‖P.toEuclideanLin v‖) :=
              mul_le_mul_of_nonneg_right hE
                (mul_nonneg (spectralNorm_nonneg A.pinv) (norm_nonneg _))
        _ = ρ * ‖P.toEuclideanLin v‖ := by
              dsimp only [ρ]
              rw [pinvL2CondNumber_eq_spectralNorm_mul]
              ring
        _ ≤ (ρ / (1 - ρ)) * ‖P.toEuclideanLin v‖ :=
              mul_le_mul_of_nonneg_right hρ_le (norm_nonneg _)
    rw [hdecomp v, mul_pow, norm_sq_eq_norm_mul_pinv_sq_add_norm_one_sub_sq A v]
    refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hterm1 2)
      (pow_le_pow_left₀ (norm_nonneg _) hterm2 2)).trans_eq ?_
    dsimp only [P]
    ring

/-- **Least-squares residual perturbation bounds (`Δb = 0`)**: under full column rank of `A`,
`0 ≤ ε`, `spectralNorm E ≤ ε * spectralNorm A`, and `A.pinvL2CondNumber * ε < 1`, the optimal
residuals `r = b - A (A⁺ b)` and `r_hat = b - (A + E) ((A + E)⁺ b)` satisfy both
`‖r - r_hat‖ ≤ min 1 (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) * ‖b‖` and
`‖r - r_hat‖ ≤ 2 * A.pinvL2CondNumber * ε * ‖b‖`. -/
theorem norm_residual_add_sub_le {A E : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    {ε : ℝ} (hε : 0 ≤ ε) (hE : spectralNorm E ≤ ε * spectralNorm A)
    (hκ : A.pinvL2CondNumber * ε < 1) (b : EuclideanSpace ℝ m) :
    ‖(b - A.toEuclideanLin (A.pinv.toEuclideanLin b)) -
        (b - (A + E).toEuclideanLin ((A + E).pinv.toEuclideanLin b))‖ ≤
      min 1 (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) * ‖b‖ ∧
    ‖(b - A.toEuclideanLin (A.pinv.toEuclideanLin b)) -
        (b - (A + E).toEuclideanLin ((A + E).pinv.toEuclideanLin b))‖ ≤
      2 * A.pinvL2CondNumber * ε * ‖b‖ := by
  have hdiff : (b - A.toEuclideanLin (A.pinv.toEuclideanLin b)) -
      (b - (A + E).toEuclideanLin ((A + E).pinv.toEuclideanLin b)) =
      ((A + E) * (A + E).pinv - A * A.pinv).toEuclideanLin b := by
    rw [map_sub, LinearMap.sub_apply, mul_toEuclideanLin_apply, mul_toEuclideanLin_apply]; abel
  have h1 : ‖(b - A.toEuclideanLin (A.pinv.toEuclideanLin b)) -
      (b - (A + E).toEuclideanLin ((A + E).pinv.toEuclideanLin b))‖ ≤
      min 1 (A.pinvL2CondNumber * ε / (1 - A.pinvL2CondNumber * ε)) * ‖b‖ := by
    rw [hdiff]
    exact (norm_toEuclideanLin_le_spectralNorm _ b).trans
      (mul_le_mul_of_nonneg_right (spectralNorm_rangeProj_add_sub_le hA hε hE hκ) (norm_nonneg b))
  set ρ : ℝ := A.pinvL2CondNumber * ε
  have hmin_le : min 1 (ρ / (1 - ρ)) ≤ 2 * ρ := by
    rcases le_or_gt ρ (1 / 2) with hle | hgt
    · refine min_le_of_right_le ?_
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hκ
      rw [div_le_iff₀ h1ρ]
      have hρ0 : 0 ≤ ρ := mul_nonneg A.pinvL2CondNumber_nonneg hε
      nlinarith
    · exact min_le_of_left_le (by linarith)
  have h2 : ‖(b - A.toEuclideanLin (A.pinv.toEuclideanLin b)) -
      (b - (A + E).toEuclideanLin ((A + E).pinv.toEuclideanLin b))‖ ≤
      2 * A.pinvL2CondNumber * ε * ‖b‖ := by
    have hrew : 2 * A.pinvL2CondNumber * ε = 2 * ρ := by simp only [ρ]; ring
    rw [hrew]
    exact h1.trans (mul_le_mul_of_nonneg_right hmin_le (norm_nonneg b))
  exact ⟨h1, h2⟩

end LeastSquaresPerturbationBounds

/-! ### 5. Non-vacuity and sharpness witnesses on `Fin 3 × Fin 2` -/

section Witnesses

private def witnessA : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![2, 0], ![0, 1], ![0, 0]]

private noncomputable def witnessG : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1 / 2, 0, 0], ![0, 1, 0]]

private lemma witnessG_mul_witnessA : witnessG * witnessA = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessA, witnessG, Matrix.mul_apply, Fin.sum_univ_three]

private lemma witnessA_pinv : witnessA.pinv = witnessG := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, witnessG_mul_witnessA, Matrix.mul_one]
  · rw [witnessG_mul_witnessA, Matrix.one_mul]
  · refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [witnessA, witnessG, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [witnessG_mul_witnessA]; exact isHermitian_one

private lemma witnessA_mulVec_injective : Function.Injective witnessA.mulVec := by
  intro u v huv
  have h := congrArg (witnessG *ᵥ ·) huv
  simpa only [Matrix.mulVec_mulVec, witnessG_mul_witnessA, Matrix.one_mulVec] using h

private lemma spectralNorm_witnessA : spectralNorm witnessA = 2 := by
  refine le_antisymm ?_ ?_
  · refine (spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, witnessA, Matrix.of_apply,
      WithLp.ofLp_toLp, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add,
      one_mul, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
    have hAe₀ : ‖witnessA.toEuclideanLin e₀‖ = 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp [witnessA, e₀, toEuclideanLin, toLpLin_apply]
    have hle := norm_toEuclideanLin_le_spectralNorm witnessA e₀
    rwa [hAe₀, he₀, mul_one] at hle

private lemma spectralNorm_witnessA_pinv : spectralNorm witnessA.pinv = 1 := by
  rw [witnessA_pinv]
  refine le_antisymm ?_ ?_
  · refine (spectralNorm_le_iff zero_le_one).mpr fun y ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, witnessG, Matrix.of_apply,
      WithLp.ofLp_toLp, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add,
      one_mul, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1), sq_nonneg (y.ofLp 2)]
  · let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    have he₁ : ‖e₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [e₁]
    have hGe₁ : ‖witnessG.toEuclideanLin e₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [witnessG, e₁, toEuclideanLin, toLpLin_apply]
    have hle := norm_toEuclideanLin_le_spectralNorm witnessG e₁
    rwa [hGe₁, he₁, mul_one] at hle

private lemma pinvL2CondNumber_witnessA : witnessA.pinvL2CondNumber = 2 := by
  rw [pinvL2CondNumber_eq_spectralNorm_mul, spectralNorm_witnessA, spectralNorm_witnessA_pinv,
    mul_one]

/- **Non-vacuity witness for full-column-rank least-squares perturbation on `Fin 3 × Fin 2`**:
there exist `A, E : Matrix (Fin 3) (Fin 2) ℝ`, `b : EuclideanSpace ℝ (Fin 3)`, and `ε ≥ 0` with
`A.rank = 2`, `A.pinvL2CondNumber = 2`, nonzero optimal residual `r ≠ 0`, nonzero perturbation
`E ≠ 0` satisfying `spectralNorm E ≤ ε * spectralNorm A` and `A.pinvL2CondNumber * ε < 1`, such
that `(A + E).rank = 2` and both the least-squares solution and optimal residual strictly change. -/
example :
    ∃ (A E : Matrix (Fin 3) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 3)) (ε : ℝ),
      Function.Injective A.mulVec ∧ A.rank = 2 ∧ A.pinvL2CondNumber = 2 ∧
      b - A.toEuclideanLin (A.pinv.toEuclideanLin b) ≠ 0 ∧
      E ≠ 0 ∧ 0 ≤ ε ∧ spectralNorm E ≤ ε * spectralNorm A ∧ A.pinvL2CondNumber * ε < 1 ∧
      Function.Injective (A + E).mulVec ∧ (A + E).rank = 2 ∧
      A.pinv.toEuclideanLin b ≠ (A + E).pinv.toEuclideanLin b ∧
      (b - A.toEuclideanLin (A.pinv.toEuclideanLin b)) ≠
        (b - (A + E).toEuclideanLin ((A + E).pinv.toEuclideanLin b)) := by
  let E : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![0, 1 / 2]]
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 1]
  have hArank : witnessA.rank = 2 := by
    simpa only [Fintype.card_fin] using
      witnessA.rank_eq_card_iff_mulVec_injective.mpr witnessA_mulVec_injective
  have hE_ne : E ≠ 0 := fun h ↦ by
    have h21 := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℝ ↦ M 2 1) h
    simp [E] at h21
  have hE_norm : spectralNorm E ≤ (1 / 4 : ℝ) * spectralNorm witnessA := by
    rw [spectralNorm_witnessA]
    refine (spectralNorm_le_iff (by norm_num)).mpr fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_two]
    simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, E, Matrix.of_apply,
      WithLp.ofLp_toLp, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  have hκ : witnessA.pinvL2CondNumber * (1 / 4 : ℝ) < 1 := by
    rw [pinvL2CondNumber_witnessA]; norm_num
  have hAE_inj := mulVec_injective_add_of_pinvL2CondNumber_mul_lt_one
    witnessA_mulVec_injective hE_norm hκ
  have hAE_rank : (witnessA + E).rank = 2 := by
    simpa only [Fintype.card_fin] using
      rank_add_eq_card_of_pinvL2CondNumber_mul_lt_one witnessA_mulVec_injective hE_norm hκ
  have hx_eq : witnessA.pinv.toEuclideanLin b = WithLp.toLp 2 ![1, 1] := by
    rw [witnessA_pinv]
    ext i; fin_cases i <;> simp [witnessG, b, toEuclideanLin, toLpLin_apply]
  have hr_ne : b - witnessA.toEuclideanLin (witnessA.pinv.toEuclideanLin b) ≠ 0 := by
    rw [hx_eq]
    intro h0
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h0
    simp [witnessA, b, toEuclideanLin, toLpLin_apply] at h2
  have hx_ne : witnessA.pinv.toEuclideanLin b ≠ (witnessA + E).pinv.toEuclideanLin b := by
    intro heq
    have hsol : (witnessA + E).IsLeastSquaresSol b (witnessA.pinv.toEuclideanLin b) := by
      rw [heq]; exact isLeastSquaresSol_pinv (witnessA + E) b
    rw [isLeastSquaresSol_iff_normal_mulVec, conjTranspose_eq_transpose_of_trivial (witnessA + E),
      hx_eq] at hsol
    have h1 := congrFun hsol 1
    simp [witnessA, E, b, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three] at h1
  have hr_chg : (b - witnessA.toEuclideanLin (witnessA.pinv.toEuclideanLin b)) ≠
      (b - (witnessA + E).toEuclideanLin ((witnessA + E).pinv.toEuclideanLin b)) := by
    intro heq
    set y : EuclideanSpace ℝ (Fin 2) := (witnessA + E).pinv.toEuclideanLin b
    have hproj : witnessA.toEuclideanLin (witnessA.pinv.toEuclideanLin b) =
        (witnessA + E).toEuclideanLin y := sub_right_injective heq
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hproj
    have hlhs : (witnessA.toEuclideanLin (witnessA.pinv.toEuclideanLin b)).ofLp 2 = 0 := by
      rw [hx_eq]; simp [witnessA, toEuclideanLin, toLpLin_apply]
    have hrhs : ((witnessA + E).toEuclideanLin y).ofLp 2 = (1 / 2 : ℝ) * y.ofLp 1 := by
      change ((witnessA + E) *ᵥ y.ofLp) 2 = (1 / 2 : ℝ) * y.ofLp 1
      simp [witnessA, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hy1 : y.ofLp 1 = 0 := by linarith
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hproj
    have hlhs1 : (witnessA.toEuclideanLin (witnessA.pinv.toEuclideanLin b)).ofLp 1 = 1 := by
      rw [hx_eq]; simp [witnessA, toEuclideanLin, toLpLin_apply]
    have hrhs1 : ((witnessA + E).toEuclideanLin y).ofLp 1 = y.ofLp 1 := by
      change ((witnessA + E) *ᵥ y.ofLp) 1 = y.ofLp 1
      simp [witnessA, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linarith
  exact ⟨witnessA, E, b, 1 / 4, witnessA_mulVec_injective, hArank, pinvL2CondNumber_witnessA,
    hr_ne, hE_ne, by norm_num, hE_norm, hκ, hAE_inj, hAE_rank, hx_ne, hr_chg⟩

/- **Non-vacuity witness for LSQR stopping bounds and Paige–Saunders backward perturbation on
`Fin 3 × Fin 2`**: there exist `A : Matrix (Fin 3) (Fin 2) ℝ`, `b`, `x_bar`, and `τ ≥ 0` with
`A.pinvL2CondNumber = 2`, `A.pinvL2CondNumber * τ < 1`, nonzero residual `r_bar ≠ 0`, nonzero
range-projection error `(A * A.pinv) b ≠ A x_bar`, satisfying the relative normal-equation stopping
criterion with nonzero backward perturbation `A.lsqrBackwardPerturb b x_bar ≠ 0`. -/
example :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 3))
      (x_bar : EuclideanSpace ℝ (Fin 2)) (τ : ℝ),
      A.pinvL2CondNumber = 2 ∧ 0 ≤ τ ∧ A.pinvL2CondNumber * τ < 1 ∧
      b - A.toEuclideanLin x_bar ≠ 0 ∧
      (A * A.pinv).toEuclideanLin b ≠ A.toEuclideanLin x_bar ∧
      ‖Aᵀ.toEuclideanLin (b - A.toEuclideanLin x_bar)‖ ≤
        τ * spectralNorm A * ‖b - A.toEuclideanLin x_bar‖ ∧
      A.lsqrBackwardPerturb b x_bar ≠ 0 ∧
      (A + A.lsqrBackwardPerturb b x_bar).IsLeastSquaresSol b x_bar := by
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 1]
  let x_bar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  have hr_eq : b - witnessA.toEuclideanLin x_bar = WithLp.toLp 2 ![0, 1 / 2, 1] := by
    ext i; fin_cases i <;> simp [witnessA, b, x_bar, toEuclideanLin, toLpLin_apply]; norm_num
  have hr_ne : b - witnessA.toEuclideanLin x_bar ≠ 0 := by
    rw [hr_eq]; intro h0
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) h0
    simp at h2
  have hproj_ne : (witnessA * witnessA.pinv).toEuclideanLin b ≠ witnessA.toEuclideanLin x_bar := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) h
    rw [witnessA_pinv] at h1
    simp [witnessA, witnessG, b, x_bar, toEuclideanLin, toLpLin_apply] at h1
  have hATr : witnessAᵀ.toEuclideanLin (b - witnessA.toEuclideanLin x_bar) =
      WithLp.toLp 2 ![0, 1 / 2] := by
    rw [hr_eq]
    ext i; fin_cases i <;>
      simp [witnessA, toEuclideanLin, toLpLin_apply]
  have hstop : ‖witnessAᵀ.toEuclideanLin (b - witnessA.toEuclideanLin x_bar)‖ ≤
      (1 / 4 : ℝ) * spectralNorm witnessA * ‖b - witnessA.toEuclideanLin x_bar‖ := by
    rw [spectralNorm_witnessA, hATr, hr_eq]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_three]
    norm_num
  have hE_ne : witnessA.lsqrBackwardPerturb b x_bar ≠ 0 := by
    intro hE0
    have hnorm := congrArg spectralNorm hE0
    rw [spectralNorm_lsqrBackwardPerturb, ite_eq_right_iff.mpr fun h ↦ False.elim (hr_ne h),
      spectralNorm_zero, hATr] at hnorm
    have hnum : ‖(WithLp.toLp 2 ![0, 1 / 2] : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := by
      intro h0
      have hv := norm_eq_zero.mp h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hv
      simp at h1
    have hden : ‖b - witnessA.toEuclideanLin x_bar‖ ≠ 0 := norm_ne_zero_iff.mpr hr_ne
    exact (div_ne_zero hnum hden) hnorm
  exact ⟨witnessA, b, x_bar, 1 / 4, pinvL2CondNumber_witnessA, by norm_num,
    by rw [pinvL2CondNumber_witnessA]; norm_num, hr_ne, hproj_ne, hstop, hE_ne,
    isLeastSquaresSol_add_lsqrBackwardPerturb witnessA b x_bar⟩

/-- **Sharpness witness at `κ_2^+(A) * ε = 1` on `Fin 3 × Fin 2`**: for `A = witnessA` with
`A.rank = 2` and `A.pinvL2CondNumber = 2`, there exist `E` and `ε = 1 / 2 ≥ 0` achieving
`spectralNorm E = ε * spectralNorm A` and `A.pinvL2CondNumber * ε = 1` such that `A + E` is
rank-deficient (`¬ Function.Injective (A + E).mulVec` and `(A + E).rank < 2`). -/
theorem exists_rank_deficient_at_cond_mul_eq_one_fin_three_two :
    ∃ (A E : Matrix (Fin 3) (Fin 2) ℝ) (ε : ℝ),
      Function.Injective A.mulVec ∧ A.rank = 2 ∧ A.pinvL2CondNumber = 2 ∧
      0 ≤ ε ∧ spectralNorm E = ε * spectralNorm A ∧ A.pinvL2CondNumber * ε = 1 ∧
      ¬ Function.Injective (A + E).mulVec ∧ (A + E).rank < 2 := by
  let E : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, -1], ![0, 0]]
  have hArank : witnessA.rank = 2 := by
    simpa only [Fintype.card_fin] using
      witnessA.rank_eq_card_iff_mulVec_injective.mpr witnessA_mulVec_injective
  have hEnorm : spectralNorm E = 1 := by
    refine le_antisymm ?_ ?_
    · refine (spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_two]
      simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, E, Matrix.of_apply,
        WithLp.ofLp_toLp, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add,
        neg_mul, one_mul, Real.norm_eq_abs, abs_neg, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have he₁ : ‖e₁‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
      have hEe₁ : ‖E.toEuclideanLin e₁‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp [E, e₁, toEuclideanLin, toLpLin_apply]
      have hle := norm_toEuclideanLin_le_spectralNorm E e₁
      rwa [hEe₁, he₁, mul_one] at hle
  have hnot_inj : ¬ Function.Injective (witnessA + E).mulVec := by
    intro hinj
    have hmul : (witnessA + E) *ᵥ (![0, 1] : Fin 2 → ℝ) = (witnessA + E) *ᵥ 0 := by
      ext i; fin_cases i <;>
        simp [witnessA, E, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 := congrFun (hinj hmul) 1
    simp at h1
  have hrank_lt : (witnessA + E).rank < 2 := by
    have hle : (witnessA + E).rank ≤ 2 := by
      simpa only [Fintype.card_fin] using (witnessA + E).rank_le_card_width
    have hne : (witnessA + E).rank ≠ 2 := by
      intro heq
      exact hnot_inj ((witnessA + E).rank_eq_card_iff_mulVec_injective.mp (by simpa using heq))
    omega
  exact ⟨witnessA, E, 1 / 2, witnessA_mulVec_injective, hArank, pinvL2CondNumber_witnessA,
    by norm_num, by rw [hEnorm, spectralNorm_witnessA]; norm_num,
    by rw [pinvL2CondNumber_witnessA]; norm_num, hnot_inj, hrank_lt⟩

end Witnesses

end Matrix
