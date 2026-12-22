module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.TotalLeastSquares.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Robust Least Squares, Kronecker Vectorization, and Regularized Formulations

This module develops minimum-Frobenius-norm matrix least squares, column-major Kronecker
vectorization, the exact El Ghaoui–Lebret vector robust least-squares theorem with its
augmented-perturbation total-least-squares bridge, matrix robust Frobenius perturbation bounds,
regularized matrix least-squares objectives with SOCP epigraph formulations, and concrete
separation witnesses over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Minimum-Frobenius-norm `A.pinv * B` solution**: columnwise Pythagorean Frobenius norm
   identity `‖K‖_F^2 = ‖A⁺ B‖_F^2 + ‖K - A⁺ B‖_F^2` for `A.IsMatrixLeastSquaresSol B K`, global
   Frobenius-norm minimality, and `∃!` uniqueness of `A⁺ B` among matrix least-squares minimizers.
2. **Column-major Kronecker vectorization**: `(1 ⊗ₖ A) *ᵥ K.vec = (A * K).vec`, Euclidean `ℓ₂`
   isometry `‖toLp 2 M.vec‖_2 = ‖M‖_F`, residual preservation
   `‖(1 ⊗ₖ A) *ᵥ K.vec - B.vec‖_2 = ‖A * K - B‖_F`, and equivalence of matrix least-squares
   solutions with vectorized Euclidean least-squares solutions.
3. **Exact El Ghaoui–Lebret vector robust least-squares theorem**: exact `IsGreatest` closed form
   `robustLsVectorWorstCase A b lam x = ‖A x - b‖_2 + lam * √(‖x‖_2^2 + 1)` via Cauchy–Schwarz
   and an explicit rank-one perturbation witness, continuity, convexity, coercivity (`0 < lam`),
   global minimizer existence, and the real `PaperLib.Matrix.tlsAugmentedPerturbation` /
   `PaperLib.Matrix.isLeast_tls_fixed` bridge.
4. **Matrix robust Frobenius perturbation bounds and regularized matrix least squares**:
   tight operator-norm and Frobenius worst-case upper bounds
   `‖(A + δA) K - (B + δB)‖_F ≤ ‖A K - B‖_F + lam * √(‖K‖_{2→2}^2 + 1) ≤ robustLsOffsetObjective`,
   convexity, coercivity, and global minimizer existence for `robustLsObjective` and
   `robustLsOffsetObjective`, the zero-threshold sparsity criterion `‖A‖_{2→2} ≤ lam` (with strict
   uniqueness of `0` under `< lam`), unconstrained-to-constrained Frobenius-ball equivalence,
   `lam`-antitonicity of optimal Frobenius norms, and exact min-`θ` SOCP epigraph equivalences.
5. **Nontrivial separation witnesses**: `Fin 2` Kronecker factor-order failure
   `(A ⊗ₖ 1) *ᵥ K.vec ≠ (A * K).vec`, `Fin 1 × Fin 1` unique-minimizer separation (`0 ≠ 1`) between
   `robustLsObjective` and `robustLsOffsetObjective`, and `Fin 2 × Fin 2` strict separation between
   the matrix Frobenius worst-case supremum and the operator-norm / vectorized bound.

## Main declarations

- `Matrix.frobenius_norm_sq_eq_norm_pinv_mul_sq_add_norm_sub_sq`,
  `Matrix.frobenius_norm_pinv_mul_le`,
  `Matrix.existsUnique_isMatrixLeastSquaresSol_frobenius_norm_eq`.
- `Matrix.norm_toLp_vec`, `Matrix.frobenius_norm_vec_sub_eq`,
  `Matrix.kronecker_one_mulVec_vec_sub_norm`, `Matrix.kronecker_one_toEuclideanLin_vec_sub_norm`,
  `Matrix.isMatrixLeastSquaresSol_iff_kronecker_isLeastSquaresSol`.
- `Matrix.robustLsVectorWorstCase`, `Matrix.isGreatest_robustLsVectorWorstCase`,
  `Matrix.robustLsVectorWorstCase_eq`, `Matrix.continuous_robustLsVectorWorstCase`,
  `Matrix.convexOn_robustLsVectorWorstCase`, `Matrix.tendsto_robustLsVectorWorstCase_cocompact`,
  `Matrix.exists_isMinOn_robustLsVectorWorstCase`, `Matrix.toEuclideanLin_tlsAugmentedPerturbation`.
- `Matrix.robustLsMatrixWorstCase`, `Matrix.robustLsObjective`, `Matrix.robustLsOffsetObjective`,
  `Matrix.frobenius_norm_add_mul_sub_add_le_opNorm`,
  `Matrix.frobenius_norm_add_mul_sub_add_le_frobenius`,
  `Matrix.convexOn_robustLsObjective`, `Matrix.exists_isMinOn_robustLsObjective`,
  `Matrix.isMinOn_zero_robustLsObjective_of_opNorm_le`,
  `Matrix.eq_zero_of_isMinOn_robustLsObjective_of_opNorm_lt`,
  `Matrix.isMinOn_residual_closedBall_of_isMinOn_robustLsObjective`,
  `Matrix.frobenius_norm_isMinOn_robustLsObjective_anti`,
  `Matrix.robustLsOffsetObjective_le_iff_exists_socp`,
  `Matrix.isMinOn_robustLsOffsetObjective_iff_isLeast_socp`.
- `Matrix.exists_kronecker_mul_right_one_mulVec_ne_vec_mul_fin_two`,
  `Matrix.exists_unique_minimizer_separation_robustLsObjective_vs_offset_fin_one`,
  `Matrix.exists_robustLsMatrixWorstCase_strict_lt_opNorm_bound_fin_two`.

## References

* Subhrajit Sinha, Umesh Vaidya, Enoch Yeung, *On Few Shot Learning of Dynamical Systems: A
  Koopman Operator Theoretic Approach*, arXiv:2103.04221 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter
open scoped Kronecker Matrix ComplexOrder

namespace Matrix

/-! ### 1. Minimum-Frobenius-norm `A.pinv * B` matrix least-squares solution -/

section MinFrobeniusNormLeastSquares

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k]

/-- **Columnwise Pythagorean Frobenius norm decomposition for matrix least squares**: if
`A.IsMatrixLeastSquaresSol B K`, then `‖K‖_F ^ 2 = ‖A.pinv * B‖_F ^ 2 + ‖K - A.pinv * B‖_F ^ 2`.
-/
theorem frobenius_norm_sq_eq_norm_pinv_mul_sq_add_norm_sub_sq {A : Matrix m n 𝕜}
    {B : Matrix m k 𝕜} {K : Matrix n k 𝕜} (hK : A.IsMatrixLeastSquaresSol B K) :
    ‖K‖ ^ 2 = ‖A.pinv * B‖ ^ 2 + ‖K - A.pinv * B‖ ^ 2 := by
  classical
  have hcol := isMatrixLeastSquaresSol_iff_forall_col.mp hK
  rw [frobenius_norm_sq_eq_sum_norm_col_sq, frobenius_norm_sq_eq_sum_norm_col_sq,
    frobenius_norm_sq_eq_sum_norm_col_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpinv_col :
      WithLp.toLp 2 ((A.pinv * B).col j) =
        A.pinv.toEuclideanLin (WithLp.toLp 2 (B.col j)) :=
    WithLp.ofLp_injective 2 (col_mul_eq_mulVec_col (M := A.pinv) (N := B) (i := j))
  have hsub_col :
      WithLp.toLp 2 ((K - A.pinv * B).col j) =
        WithLp.toLp 2 (K.col j) - A.pinv.toEuclideanLin (WithLp.toLp 2 (B.col j)) := by
    rw [← hpinv_col]
    exact WithLp.ofLp_injective 2 rfl
  rw [hpinv_col, hsub_col]
  exact norm_sq_eq_norm_pinv_sq_add_norm_sub_sq (hcol j)

/-- `A.pinv * B` has minimum Frobenius norm among all matrix least-squares minimizers of `(A, B)`.
-/
theorem frobenius_norm_pinv_mul_le {A : Matrix m n 𝕜} {B : Matrix m k 𝕜} {K : Matrix n k 𝕜}
    (hK : A.IsMatrixLeastSquaresSol B K) : ‖A.pinv * B‖ ≤ ‖K‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_norm_pinv_mul_sq_add_norm_sub_sq hK]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Among matrix least-squares minimizers of `(A, B)`, equality `‖K‖_F = ‖A.pinv * B‖_F` holds if
and only if `K = A.pinv * B`. -/
theorem frobenius_norm_eq_norm_pinv_mul_iff {A : Matrix m n 𝕜} {B : Matrix m k 𝕜}
    {K : Matrix n k 𝕜} (hK : A.IsMatrixLeastSquaresSol B K) :
    ‖K‖ = ‖A.pinv * B‖ ↔ K = A.pinv * B := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg norm h⟩
  have hsq := frobenius_norm_sq_eq_norm_pinv_mul_sq_add_norm_sub_sq hK
  rw [heq] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- `‖A.pinv * B‖_F` is the least Frobenius norm among all matrix least-squares minimizers of
`(A, B)`. -/
theorem isLeast_frobenius_norm_isMatrixLeastSquaresSol (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) :
    IsLeast { r : ℝ | ∃ K : Matrix n k 𝕜, A.IsMatrixLeastSquaresSol B K ∧ r = ‖K‖ }
      ‖A.pinv * B‖ :=
  ⟨⟨A.pinv * B, isMatrixLeastSquaresSol_pinv_mul A B, rfl⟩,
    fun _ ⟨_, hK, hEq⟩ ↦ hEq ▸ frobenius_norm_pinv_mul_le hK⟩

/-- `A.pinv * B` is the unique matrix least-squares minimizer for `(A, B)` whose Frobenius norm
equals `‖A.pinv * B‖_F`. -/
theorem existsUnique_isMatrixLeastSquaresSol_frobenius_norm_eq (A : Matrix m n 𝕜)
    (B : Matrix m k 𝕜) :
    ∃! K : Matrix n k 𝕜, A.IsMatrixLeastSquaresSol B K ∧ ‖K‖ = ‖A.pinv * B‖ :=
  ⟨A.pinv * B, ⟨isMatrixLeastSquaresSol_pinv_mul A B, rfl⟩,
    fun _ ⟨hK, hnorm⟩ ↦ (frobenius_norm_eq_norm_pinv_mul_iff hK).mp hnorm⟩

/-- `A.pinv * B` is the unique matrix least-squares minimizer for `(A, B)` of minimal Frobenius
norm. -/
theorem existsUnique_isMatrixLeastSquaresSol_frobenius_norm_min (A : Matrix m n 𝕜)
    (B : Matrix m k 𝕜) :
    ∃! K : Matrix n k 𝕜,
      A.IsMatrixLeastSquaresSol B K ∧
        ∀ N : Matrix n k 𝕜, A.IsMatrixLeastSquaresSol B N → ‖K‖ ≤ ‖N‖ :=
  ⟨A.pinv * B, ⟨isMatrixLeastSquaresSol_pinv_mul A B, fun _ hN ↦ frobenius_norm_pinv_mul_le hN⟩,
    fun _ ⟨hK, hmin⟩ ↦ (frobenius_norm_eq_norm_pinv_mul_iff hK).mp
      (le_antisymm (hmin _ (isMatrixLeastSquaresSol_pinv_mul A B))
        (frobenius_norm_pinv_mul_le hK))⟩

end MinFrobeniusNormLeastSquares

/-! ### 2. Column-major Kronecker vectorization for matrix least squares -/

section KroneckerVectorization

section FrobeniusVec

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k]

/-- **Euclidean `ℓ₂`–Frobenius vectorization isometry**: the `ℓ₂` norm of the stacked column
vector `WithLp.toLp 2 M.vec : EuclideanSpace 𝕜 (k × m)` equals the Frobenius norm `‖M‖_F`. -/
@[simp, grind =]
theorem norm_toLp_vec (M : Matrix m k 𝕜) :
    ‖(WithLp.toLp 2 M.vec : EuclideanSpace 𝕜 (k × m))‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hL : ‖(WithLp.toLp 2 M.vec : EuclideanSpace 𝕜 (k × m))‖ ^ 2 =
      ∑ p : k × m, ‖M.vec p‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  rw [hL, Fintype.sum_prod_type, frobenius_norm_sq_eq_sum_norm_col_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (M.col j))).symm

/-- Vectorized Euclidean difference norm equals the matrix Frobenius difference norm:
`‖toLp 2 (M.vec - N.vec)‖_2 = ‖M - N‖_F`. -/
theorem frobenius_norm_vec_sub_eq (M N : Matrix m k 𝕜) :
    ‖(WithLp.toLp 2 (M.vec - N.vec) : EuclideanSpace 𝕜 (k × m))‖ = ‖M - N‖ := by
  rw [← vec_sub, norm_toLp_vec]

/-- **Vectorized matrix least-squares residual identity (`mulVec` form)**:
`‖toLp 2 (((1 : Matrix k k 𝕜) ⊗ₖ A) *ᵥ K.vec - B.vec)‖_2 = ‖A * K - B‖_F`. -/
theorem kronecker_one_mulVec_vec_sub_norm [DecidableEq k] (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    (K : Matrix n k 𝕜) :
    ‖(WithLp.toLp 2 (((1 : Matrix k k 𝕜) ⊗ₖ A) *ᵥ K.vec - B.vec) :
        EuclideanSpace 𝕜 (k × m))‖ =
      ‖A * K - B‖ := by
  rw [← vec_mul_eq_mulVec, frobenius_norm_vec_sub_eq]

/-- **Vectorized matrix least-squares residual identity (`toEuclideanLin` form)**:
`‖((1 ⊗ₖ A).toEuclideanLin (toLp 2 K.vec)) - toLp 2 B.vec‖_2 = ‖A * K - B‖_F`. -/
theorem kronecker_one_toEuclideanLin_vec_sub_norm [DecidableEq n] [DecidableEq k]
    (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (K : Matrix n k 𝕜) :
    ‖((1 : Matrix k k 𝕜) ⊗ₖ A).toEuclideanLin (WithLp.toLp 2 K.vec) -
        WithLp.toLp 2 B.vec‖ =
      ‖A * K - B‖ := by
  have hsub :
      ((1 : Matrix k k 𝕜) ⊗ₖ A).toEuclideanLin (WithLp.toLp 2 K.vec) - WithLp.toLp 2 B.vec =
        WithLp.toLp 2 (((1 : Matrix k k 𝕜) ⊗ₖ A) *ᵥ K.vec - B.vec) := by
    apply WithLp.ofLp_injective 2
    rfl
  rw [hsub, kronecker_one_mulVec_vec_sub_norm]

/-- **Vectorization equivalence for matrix least squares**: `K` is a Frobenius matrix least-squares
minimizer for `(A, B)` if and only if `WithLp.toLp 2 K.vec` is a Euclidean vector least-squares
minimizer for `((1 ⊗ₖ A), WithLp.toLp 2 B.vec)`. -/
theorem isMatrixLeastSquaresSol_iff_kronecker_isLeastSquaresSol [DecidableEq n] [DecidableEq k]
    {A : Matrix m n 𝕜} {B : Matrix m k 𝕜} {K : Matrix n k 𝕜} :
    A.IsMatrixLeastSquaresSol B K ↔
      ((1 : Matrix k k 𝕜) ⊗ₖ A).IsLeastSquaresSol
        (WithLp.toLp 2 B.vec) (WithLp.toLp 2 K.vec) := by
  constructor
  · intro hK y
    let N : Matrix n k 𝕜 := Matrix.of fun i j ↦ y.ofLp (j, i)
    have hy : y = WithLp.toLp 2 N.vec := WithLp.ofLp_injective 2 rfl
    rw [hy, kronecker_one_toEuclideanLin_vec_sub_norm, kronecker_one_toEuclideanLin_vec_sub_norm]
    exact hK N
  · intro hK N
    rw [← kronecker_one_toEuclideanLin_vec_sub_norm A B K,
      ← kronecker_one_toEuclideanLin_vec_sub_norm A B N]
    exact hK (WithLp.toLp 2 N.vec)

end FrobeniusVec

end KroneckerVectorization

/-! ### 3. Exact El Ghaoui–Lebret vector robust least-squares theorem -/

section VectorRobustLeastSquares

open scoped Matrix.Norms.Frobenius

/-- **Convexity of `x ↦ √(‖x‖ ^ 2 + c)`** for `0 ≤ c` on any real normed vector space. -/
theorem convexOn_sqrt_norm_sq_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x : E ↦ Real.sqrt (‖x‖ ^ 2 + c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hcs : ‖x‖ * ‖y‖ + c ≤ Real.sqrt (‖x‖ ^ 2 + c) * Real.sqrt (‖y‖ ^ 2 + c) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [Real.sq_sqrt (by positivity)]
  have hsq1 : ‖a • x + b • y‖ ^ 2 + c ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 + (a + b) ^ 2 * c := by
    rw [hab, one_pow, one_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) le_rfl
  have hid :
      (a * Real.sqrt (‖x‖ ^ 2 + c) + b * Real.sqrt (‖y‖ ^ 2 + c)) ^ 2 -
          ((a * ‖x‖ + b * ‖y‖) ^ 2 + (a + b) ^ 2 * c) =
        2 * a * b * (Real.sqrt (‖x‖ ^ 2 + c) * Real.sqrt (‖y‖ ^ 2 + c) - (‖x‖ * ‖y‖ + c)) := by
    have hx2 : Real.sqrt (‖x‖ ^ 2 + c) ^ 2 = ‖x‖ ^ 2 + c := Real.sq_sqrt (by positivity)
    have hy2 : Real.sqrt (‖y‖ ^ 2 + c) ^ 2 = ‖y‖ ^ 2 + c := Real.sq_sqrt (by positivity)
    linear_combination a ^ 2 * hx2 + b ^ 2 * hy2
  have hnonneg :
      0 ≤ 2 * a * b *
        (Real.sqrt (‖x‖ ^ 2 + c) * Real.sqrt (‖y‖ ^ 2 + c) - (‖x‖ * ‖y‖ + c)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hcs)
  dsimp only
  simp only [smul_eq_mul]
  linarith

section VectorWorstCase

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **El Ghaoui–Lebret worst-case perturbed residual** for `(A, b)` at Frobenius uncertainty radius
`lam : ℝ`:
`sSup { ‖(A + δA) x - (b + δb)‖_2 | ‖δA‖_F^2 + ‖δb‖_2^2 ≤ lam^2 }`. -/
noncomputable def robustLsVectorWorstCase (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (lam : ℝ) (x : EuclideanSpace 𝕜 n) : ℝ :=
  sSup { r : ℝ | ∃ (δA : Matrix m n 𝕜) (δb : EuclideanSpace 𝕜 m),
    ‖δA‖ ^ 2 + ‖δb‖ ^ 2 ≤ lam ^ 2 ∧ r = ‖(A + δA).toEuclideanLin x - (b + δb)‖ }

/-- Definitional expansion of `Matrix.robustLsVectorWorstCase`. -/
theorem robustLsVectorWorstCase_def (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (lam : ℝ) (x : EuclideanSpace 𝕜 n) :
    A.robustLsVectorWorstCase b lam x =
      sSup { r : ℝ | ∃ (δA : Matrix m n 𝕜) (δb : EuclideanSpace 𝕜 m),
        ‖δA‖ ^ 2 + ‖δb‖ ^ 2 ≤ lam ^ 2 ∧ r = ‖(A + δA).toEuclideanLin x - (b + δb)‖ } := rfl

/-- At uncertainty radius `lam = 0`, `Matrix.robustLsVectorWorstCase` reduces to the nominal
residual norm `‖A.toEuclideanLin x - b‖`. -/
@[simp, grind =]
theorem robustLsVectorWorstCase_zero_param (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    (x : EuclideanSpace 𝕜 n) :
    A.robustLsVectorWorstCase b 0 x = ‖A.toEuclideanLin x - b‖ := by
  have hset :
      { r : ℝ | ∃ (δA : Matrix m n 𝕜) (δb : EuclideanSpace 𝕜 m),
          ‖δA‖ ^ 2 + ‖δb‖ ^ 2 ≤ (0 : ℝ) ^ 2 ∧
            r = ‖(A + δA).toEuclideanLin x - (b + δb)‖ } =
        {‖A.toEuclideanLin x - b‖} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨0, 0, by simp, by simp [hr]⟩⟩
    rintro ⟨δA, δb, hle, rfl⟩
    have hδA : δA = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖δb‖]))
    have hδb : δb = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖δA‖]))
    simp [hδA, hδb]
  rw [robustLsVectorWorstCase_def, hset, csSup_singleton]

/-- **Cauchy–Schwarz upper bound for vector robust least squares**: for every `0 ≤ lam` and every
perturbation `(δA, δb)` with `‖δA‖_F^2 + ‖δb‖_2^2 ≤ lam^2`,
`‖(A + δA) x - (b + δb)‖_2 ≤ ‖A x - b‖_2 + lam * √(‖x‖_2^2 + 1)`. -/
theorem norm_add_toEuclideanLin_sub_add_le (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace 𝕜 n) {δA : Matrix m n 𝕜}
    {δb : EuclideanSpace 𝕜 m} (hbound : ‖δA‖ ^ 2 + ‖δb‖ ^ 2 ≤ lam ^ 2) :
    ‖(A + δA).toEuclideanLin x - (b + δb)‖ ≤
      ‖A.toEuclideanLin x - b‖ + lam * Real.sqrt (‖x‖ ^ 2 + 1) := by
  have hsplit : (A + δA).toEuclideanLin x - (b + δb) =
      (A.toEuclideanLin x - b) + (δA.toEuclideanLin x - δb) := by
    rw [map_add, LinearMap.add_apply]; abel
  have hδAx : ‖δA.toEuclideanLin x‖ ≤ ‖δA‖ * ‖x‖ :=
    (δA.toEuclideanLin.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (opNorm_toEuclideanLin_le_frobenius_norm δA) (norm_nonneg x))
  have hpert : ‖δA‖ * ‖x‖ + ‖δb‖ ≤ lam * Real.sqrt (‖x‖ ^ 2 + 1) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hcs : (‖δA‖ * ‖x‖ + ‖δb‖) ^ 2 ≤ (‖δA‖ ^ 2 + ‖δb‖ ^ 2) * (‖x‖ ^ 2 + 1) := by
      nlinarith [sq_nonneg (‖δA‖ - ‖δb‖ * ‖x‖)]
    exact hcs.trans (mul_le_mul_of_nonneg_right hbound (by positivity))
  calc ‖(A + δA).toEuclideanLin x - (b + δb)‖
      ≤ ‖A.toEuclideanLin x - b‖ + ‖δA.toEuclideanLin x - δb‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖A.toEuclideanLin x - b‖ + (‖δA.toEuclideanLin x‖ + ‖δb‖) :=
        add_le_add le_rfl (norm_sub_le _ _)
    _ ≤ ‖A.toEuclideanLin x - b‖ + (‖δA‖ * ‖x‖ + ‖δb‖) :=
        add_le_add le_rfl (add_le_add hδAx le_rfl)
    _ ≤ ‖A.toEuclideanLin x - b‖ + lam * Real.sqrt (‖x‖ ^ 2 + 1) :=
        add_le_add le_rfl hpert

private noncomputable def robustUnitDir [Nonempty m] (v : EuclideanSpace 𝕜 m) :
    EuclideanSpace 𝕜 m :=
  by
    classical
    exact if v = 0 then EuclideanSpace.single (Classical.arbitrary m) (1 : 𝕜)
      else ((‖v‖⁻¹ : ℝ) : 𝕜) • v

private lemma norm_robustUnitDir [Nonempty m] (v : EuclideanSpace 𝕜 m) :
    ‖robustUnitDir v‖ = 1 := by
  classical
  dsimp [robustUnitDir]
  split_ifs with hv
  · simp [PiLp.norm_single]
  · have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hvp), inv_mul_cancel₀ hvp.ne']

private lemma eq_norm_smul_robustUnitDir [Nonempty m] (v : EuclideanSpace 𝕜 m) :
    v = ((‖v‖ : ℝ) : 𝕜) • robustUnitDir v := by
  classical
  dsimp [robustUnitDir]
  split_ifs with hv
  · simp [hv]
  · have hvp : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
    rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hvp, RCLike.ofReal_one, one_smul]

/-- **Rank-one El Ghaoui–Lebret attainment (`IsGreatest`)**: when `[Nonempty m]` and `0 ≤ lam`,
the worst-case perturbed residual set has greatest element
`‖A.toEuclideanLin x - b‖ + lam * √(‖x‖^2 + 1)`, attained by a rank-at-most-one perturbation
`[δA | -δb]`. -/
theorem isGreatest_robustLsVectorWorstCase [Nonempty m] (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace 𝕜 n) :
    IsGreatest
      { r : ℝ | ∃ (δA : Matrix m n 𝕜) (δb : EuclideanSpace 𝕜 m),
        ‖δA‖ ^ 2 + ‖δb‖ ^ 2 ≤ lam ^ 2 ∧ r = ‖(A + δA).toEuclideanLin x - (b + δb)‖ }
      (‖A.toEuclideanLin x - b‖ + lam * Real.sqrt (‖x‖ ^ 2 + 1)) := by
  refine ⟨?_, fun r ⟨δA, δb, hle, hr⟩ ↦ hr ▸ norm_add_toEuclideanLin_sub_add_le A b hlam x hle⟩
  let u : EuclideanSpace 𝕜 m := robustUnitDir (A.toEuclideanLin x - b)
  have hu_norm : ‖u‖ = 1 := norm_robustUnitDir _
  have hu_dir : A.toEuclideanLin x - b = ((‖A.toEuclideanLin x - b‖ : ℝ) : 𝕜) • u :=
    eq_norm_smul_robustUnitDir _
  let den : ℝ := Real.sqrt (‖x‖ ^ 2 + 1)
  have hden_pos : 0 < den := Real.sqrt_pos.mpr (by positivity)
  have hden_sq : den ^ 2 = ‖x‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  let s : ℝ := lam / den
  have hs_nn : 0 ≤ s := div_nonneg hlam hden_pos.le
  let δA : Matrix m n 𝕜 := (s : 𝕜) • Matrix.of fun i j ↦ u.ofLp i * star (x.ofLp j)
  let δb : EuclideanSpace 𝕜 m := -(s : 𝕜) • u
  have hnorm_u_sq : ∑ i : m, ‖u.ofLp i‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu_norm, one_pow] at h
    exact h.symm
  have hnorm_x_sq : ∑ j : n, ‖x.ofLp j‖ ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.norm_sq_eq x).symm
  have hδA_sq : ‖δA‖ ^ 2 = s ^ 2 * ‖x‖ ^ 2 := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two, δA, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, norm_mul,
      RCLike.norm_ofReal, abs_of_nonneg hs_nn, norm_star, mul_pow]
    calc ∑ i : m, ∑ j : n, s ^ 2 * (‖u.ofLp i‖ ^ 2 * ‖x.ofLp j‖ ^ 2)
        = s ^ 2 * ((∑ i : m, ‖u.ofLp i‖ ^ 2) * (∑ j : n, ‖x.ofLp j‖ ^ 2)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = s ^ 2 * ‖x‖ ^ 2 := by rw [hnorm_u_sq, one_mul, hnorm_x_sq]
  have hδb_sq : ‖δb‖ ^ 2 = s ^ 2 := by
    rw [show δb = -(s : 𝕜) • u from rfl, norm_smul, norm_neg, RCLike.norm_ofReal,
      abs_of_nonneg hs_nn, hu_norm, mul_one]
  have hbudget : ‖δA‖ ^ 2 + ‖δb‖ ^ 2 ≤ lam ^ 2 := by
    rw [hδA_sq, hδb_sq, ← mul_add_one, ← hden_sq]
    dsimp [s]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden_pos.ne')]
  have hδAx : δA.toEuclideanLin x = ((s * ‖x‖ ^ 2 : ℝ) : 𝕜) • u := by
    apply WithLp.ofLp_injective 2
    ext i
    have hsum_star : ∑ j : n, star (x.ofLp j) * x.ofLp j = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
      calc ∑ j : n, star (x.ofLp j) * x.ofLp j
          = ∑ j : n, ((‖x.ofLp j‖ ^ 2 : ℝ) : 𝕜) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [RCLike.star_def, RCLike.conj_mul]
            norm_cast
        _ = ((∑ j : n, ‖x.ofLp j‖ ^ 2 : ℝ) : 𝕜) := (RCLike.ofReal_sum _ _).symm
        _ = ((‖x‖ ^ 2 : ℝ) : 𝕜) := congrArg (RCLike.ofReal (K := 𝕜)) hnorm_x_sq
    simp only [toLpLin_apply, mulVec, dotProduct, δA, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, PiLp.smul_apply]
    calc ∑ j : n, (s : 𝕜) * (u.ofLp i * star (x.ofLp j)) * x.ofLp j
        = (s : 𝕜) * u.ofLp i * ∑ j : n, star (x.ofLp j) * x.ofLp j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((s * ‖x‖ ^ 2 : ℝ) : 𝕜) * u.ofLp i := by
          rw [hsum_star, RCLike.ofReal_mul]; ring
  have hres_eq :
      (A + δA).toEuclideanLin x - (b + δb) =
        ((‖A.toEuclideanLin x - b‖ + lam * den : ℝ) : 𝕜) • u := by
    have hsden : s * (‖x‖ ^ 2 + 1) = lam * den := by
      dsimp [s]
      rw [← hden_sq, div_mul_eq_mul_div, sq, ← mul_assoc,
        mul_div_cancel_right₀ _ hden_pos.ne']
    rw [map_add, LinearMap.add_apply]
    calc A.toEuclideanLin x + δA.toEuclideanLin x - (b + δb)
        = (A.toEuclideanLin x - b) + (δA.toEuclideanLin x - δb) := by abel
      _ = ((‖A.toEuclideanLin x - b‖ : ℝ) : 𝕜) • u +
            (((s * ‖x‖ ^ 2 : ℝ) : 𝕜) • u - (-(s : 𝕜) • u)) := by
          conv_lhs => rw [hu_dir, hδAx]
      _ = ((‖A.toEuclideanLin x - b‖ + s * (‖x‖ ^ 2 + 1) : ℝ) : 𝕜) • u := by
          rw [neg_smul, sub_neg_eq_add, ← add_smul, ← add_smul]
          congr 1
          push_cast
          ring
      _ = ((‖A.toEuclideanLin x - b‖ + lam * den : ℝ) : 𝕜) • u := by rw [hsden]
  refine ⟨δA, δb, hbudget, ?_⟩
  rw [hres_eq, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity), hu_norm, mul_one]

/-- **El Ghaoui–Lebret exact closed-form theorem**: for `[Nonempty m]` and `0 ≤ lam`,
`robustLsVectorWorstCase A b lam x = ‖A.toEuclideanLin x - b‖ + lam * √(‖x‖^2 + 1)`. -/
theorem robustLsVectorWorstCase_eq [Nonempty m] (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace 𝕜 n) :
    A.robustLsVectorWorstCase b lam x =
      ‖A.toEuclideanLin x - b‖ + lam * Real.sqrt (‖x‖ ^ 2 + 1) :=
  (isGreatest_robustLsVectorWorstCase A b hlam x).csSup_eq

/-- Evaluation of `Matrix.robustLsVectorWorstCase` at `x = 0` when `[Nonempty m]` and `0 ≤ lam`.
-/
theorem robustLsVectorWorstCase_at_zero [Nonempty m] (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 ≤ lam) :
    A.robustLsVectorWorstCase b lam 0 = ‖b‖ + lam := by
  rw [robustLsVectorWorstCase_eq A b hlam 0]
  simp

private lemma robustLsVectorWorstCase_eq_zero_of_isEmpty [IsEmpty m] (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) (lam : ℝ) (x : EuclideanSpace 𝕜 n) :
    A.robustLsVectorWorstCase b lam x = 0 := by
  have hset :
      { r : ℝ | ∃ (δA : Matrix m n 𝕜) (δb : EuclideanSpace 𝕜 m),
          ‖δA‖ ^ 2 + ‖δb‖ ^ 2 ≤ lam ^ 2 ∧
            r = ‖(A + δA).toEuclideanLin x - (b + δb)‖ } = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨0, 0, by simp [sq_nonneg lam], ?_⟩⟩
    · rintro ⟨δA, δb, _, rfl⟩
      exact norm_eq_zero.mpr (Subsingleton.elim _ _)
    · rw [hr]
      exact (norm_eq_zero.mpr (Subsingleton.elim _ _)).symm
  rw [robustLsVectorWorstCase_def, hset, csSup_singleton]

/-- Continuity of `Matrix.robustLsVectorWorstCase` in `x : EuclideanSpace 𝕜 n` for `0 ≤ lam`. -/
@[continuity, fun_prop]
theorem continuous_robustLsVectorWorstCase (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    Continuous (A.robustLsVectorWorstCase b lam) := by
  by_cases hm : IsEmpty m
  · have hzero : A.robustLsVectorWorstCase b lam = fun _ ↦ 0 :=
      funext (robustLsVectorWorstCase_eq_zero_of_isEmpty A b lam)
    rw [hzero]
    exact continuous_const
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hm
    have heq : A.robustLsVectorWorstCase b lam =
        fun x ↦ ‖A.toEuclideanLin x - b‖ + lam * Real.sqrt (‖x‖ ^ 2 + 1) :=
      funext (@robustLsVectorWorstCase_eq _ _ _ _ _ _ _ ⟨i₀⟩ A b _ hlam)
    rw [heq]
    have hlin : Continuous (fun x : EuclideanSpace 𝕜 n ↦ A.toEuclideanLin x) :=
      A.toEuclideanLin.continuous_of_finiteDimensional
    fun_prop

/-- **Convexity of the El Ghaoui–Lebret vector robust least-squares objective** on `Set.univ`
for all `0 ≤ lam`. -/
theorem convexOn_robustLsVectorWorstCase (A : Matrix m n 𝕜) (b : EuclideanSpace 𝕜 m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (A.robustLsVectorWorstCase b lam) := by
  by_cases hm : IsEmpty m
  · have hzero : A.robustLsVectorWorstCase b lam = fun _ ↦ 0 :=
      funext (robustLsVectorWorstCase_eq_zero_of_isEmpty A b lam)
    rw [hzero]
    exact convexOn_const 0 convex_univ
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hm
    have heq : A.robustLsVectorWorstCase b lam =
        fun x ↦ ‖A.toEuclideanLin x - b‖ + lam * Real.sqrt (‖x‖ ^ 2 + 1) :=
      funext (@robustLsVectorWorstCase_eq _ _ _ _ _ _ _ ⟨i₀⟩ A b _ hlam)
    rw [heq]
    have h1 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace 𝕜 n ↦ ‖A.toEuclideanLin x - b‖) := by
      refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
      have hsmul (r : ℝ) (v : EuclideanSpace 𝕜 n) :
          A.toEuclideanLin (r • v) = r • A.toEuclideanLin v := by
        apply WithLp.ofLp_injective 2
        ext i
        simp only [toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
          mul_smul_comm, ← Finset.smul_sum]
      have hsplit :
          A.toEuclideanLin (a • x + c • y) - b =
            a • (A.toEuclideanLin x - b) + c • (A.toEuclideanLin y - b) := by
        rw [map_add, hsmul, hsmul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac,
          one_smul]
      calc ‖A.toEuclideanLin (a • x + c • y) - b‖
          = ‖a • (A.toEuclideanLin x - b) + c • (A.toEuclideanLin y - b)‖ := by rw [hsplit]
        _ ≤ ‖a • (A.toEuclideanLin x - b)‖ + ‖c • (A.toEuclideanLin y - b)‖ := norm_add_le _ _
        _ = a • ‖A.toEuclideanLin x - b‖ + c • ‖A.toEuclideanLin y - b‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hc,
              smul_eq_mul, smul_eq_mul]
    have h2 : ConvexOn ℝ Set.univ (fun x : EuclideanSpace 𝕜 n ↦ lam * Real.sqrt (‖x‖ ^ 2 + 1)) :=
      (convexOn_sqrt_norm_sq_add (E := EuclideanSpace 𝕜 n) zero_le_one).smul hlam
    exact h1.add h2

/-- **Norm coercivity of `Matrix.robustLsVectorWorstCase`** when `[Nonempty m]` and `0 < lam`:
for every bound `M : ℝ`, there exists `R : ℝ` such that `R ≤ ‖x‖ → M ≤ robustLsVectorWorstCase`. -/
theorem exists_norm_le_robustLsVectorWorstCase [Nonempty m] (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 < lam) (M : ℝ) :
    ∃ R : ℝ, ∀ x : EuclideanSpace 𝕜 n, R ≤ ‖x‖ → M ≤ A.robustLsVectorWorstCase b lam x := by
  refine ⟨max 0 (M / lam), fun x hx ↦ ?_⟩
  have h1 : M / lam ≤ ‖x‖ := (le_max_right 0 (M / lam)).trans hx
  have h2 : M ≤ lam * ‖x‖ := (div_le_iff₀' hlam).mp h1
  have h3 : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + 1) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [robustLsVectorWorstCase_eq A b hlam.le x]
  have h4 : lam * ‖x‖ ≤ lam * Real.sqrt (‖x‖ ^ 2 + 1) := mul_le_mul_of_nonneg_left h3 hlam.le
  linarith [norm_nonneg (A.toEuclideanLin x - b)]

/-- **Cocompact coercivity of `Matrix.robustLsVectorWorstCase`** when `[Nonempty m]` and
`0 < lam`. -/
theorem tendsto_robustLsVectorWorstCase_cocompact [Nonempty m] (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (A.robustLsVectorWorstCase b lam) (cocompact (EuclideanSpace 𝕜 n)) atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨R, hR⟩ := exists_norm_le_robustLsVectorWorstCase A b hlam M
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : EuclideanSpace 𝕜 n) R,
    isCompact_closedBall _ _, fun x hx ↦ hR x ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx.le

/-- **Existence of a global minimizer** for `Matrix.robustLsVectorWorstCase` over
`EuclideanSpace 𝕜 n` whenever `[Nonempty m]` and `0 ≤ lam`. -/
theorem exists_isMinOn_robustLsVectorWorstCase [Nonempty m] (A : Matrix m n 𝕜)
    (b : EuclideanSpace 𝕜 m) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ xOpt : EuclideanSpace 𝕜 n, IsMinOn (A.robustLsVectorWorstCase b lam) Set.univ xOpt := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · classical
    refine ⟨A.pinv.toEuclideanLin b, fun x _ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, robustLsVectorWorstCase_zero_param]
    exact isLeastSquaresSol_pinv A b x
  · let R : ℝ := max 0 (A.robustLsVectorWorstCase b lam 0 / lam)
    have hR : 0 ≤ R := le_max_left _ _
    obtain ⟨xOpt, _, hxOpt⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace 𝕜 n) R).exists_isMinOn
        (Metric.nonempty_closedBall.mpr hR)
        (continuous_robustLsVectorWorstCase A b hlam_pos.le).continuousOn
    refine ⟨xOpt, fun x _ ↦ ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace 𝕜 n) R
    · exact hxOpt hx
    · have hgt : R < ‖x‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
      have hmin0 : A.robustLsVectorWorstCase b lam xOpt ≤ A.robustLsVectorWorstCase b lam 0 :=
        hxOpt (Metric.mem_closedBall_self hR)
      have hdiv : A.robustLsVectorWorstCase b lam 0 / lam ≤ ‖x‖ :=
        (le_max_right 0 _).trans hgt.le
      have hmul : A.robustLsVectorWorstCase b lam 0 ≤ lam * ‖x‖ :=
        (div_le_iff₀' hlam_pos).mp hdiv
      have hsqrt : ‖x‖ ≤ Real.sqrt (‖x‖ ^ 2 + 1) := by
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg x)]
        exact Real.sqrt_le_sqrt (by linarith)
      have htail : A.robustLsVectorWorstCase b lam 0 ≤ A.robustLsVectorWorstCase b lam x := by
        rw [robustLsVectorWorstCase_eq A b hlam_pos.le x]
        have := mul_le_mul_of_nonneg_left hsqrt hlam_pos.le
        linarith [norm_nonneg (A.toEuclideanLin x - b)]
      exact hmin0.trans htail

end VectorWorstCase

section RealTLSBridge

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] in
/-- **Augmented TLS–robust-least-squares action identity over `ℝ`**: acting by
`PaperLib.Matrix.tlsAugmentedPerturbation δA δb = [δA | -δb]` on `[x; 1]` produces `δA x - δb`. -/
theorem toEuclideanLin_tlsAugmentedPerturbation (δA : Matrix m n ℝ) (δb : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    (PaperLib.Matrix.tlsAugmentedPerturbation δA δb).toEuclideanLin
        (WithLp.toLp 2 (Sum.elim x.ofLp (fun _ ↦ 1))) =
      δA.toEuclideanLin x - δb := by
  apply WithLp.ofLp_injective 2
  ext i
  simp [PaperLib.Matrix.tlsAugmentedPerturbation_def, toLpLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_sum_type, sub_eq_add_neg]

omit [DecidableEq n] in
/-- **Augmented perturbation norm equivalence**:
`‖[δA | -δb]‖_F ≤ lam ↔ ‖δA‖_F^2 + ‖δb‖_2^2 ≤ lam^2` for `0 ≤ lam`. -/
theorem norm_tlsAugmentedPerturbation_le_iff (δA : Matrix m n ℝ) (δb : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    ‖PaperLib.Matrix.tlsAugmentedPerturbation δA δb‖ ≤ lam ↔
      ‖δA‖ ^ 2 + ‖δb‖ ^ 2 ≤ lam ^ 2 := by
  rw [← PaperLib.Matrix.frobenius_norm_sq_tlsAugmentedPerturbation δA δb]
  exact (sq_le_sq₀ (norm_nonneg _) hlam).symm

/-- **TLS infeasibility / backward-error bound**: any `(δA, δb)` rendering `(A + δA) x = b + δb`
consistent satisfies `‖A x - b‖_2^2 / (‖x‖_2^2 + 1) ≤ ‖δA‖_F^2 + ‖δb‖_2^2`. -/
theorem tls_infeasible_of_norm_lt (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) {δA : Matrix m n ℝ} {δb : EuclideanSpace ℝ m}
    (hsol : (A + δA).toEuclideanLin x = b + δb) :
    ‖A.toEuclideanLin x - b‖ ^ 2 / (‖x‖ ^ 2 + 1) ≤ ‖δA‖ ^ 2 + ‖δb‖ ^ 2 :=
  (PaperLib.Matrix.isLeast_tls_fixed A b x).2 ⟨δA, δb, hsol, rfl⟩

end RealTLSBridge

end VectorRobustLeastSquares

/-! ### 4. Matrix robust Frobenius bounds, regularized matrix LS, and SOCP epigraphs -/

section MatrixRobustLeastSquares

open scoped Matrix.Norms.Frobenius

section MatrixDefinitions

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k]

/-- **Matrix robust least-squares worst-case Frobenius residual**:
`sSup { ‖(A + δA) * K - (B + δB)‖_F | ‖δA‖_F^2 + ‖δB‖_F^2 ≤ lam^2 }`. -/
noncomputable def robustLsMatrixWorstCase (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (lam : ℝ)
    (K : Matrix n k 𝕜) : ℝ :=
  sSup { r : ℝ | ∃ (δA : Matrix m n 𝕜) (δB : Matrix m k 𝕜),
    ‖δA‖ ^ 2 + ‖δB‖ ^ 2 ≤ lam ^ 2 ∧ r = ‖(A + δA) * K - (B + δB)‖ }

/-- Definitional expansion of `Matrix.robustLsMatrixWorstCase`. -/
theorem robustLsMatrixWorstCase_def (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (lam : ℝ)
    (K : Matrix n k 𝕜) :
    A.robustLsMatrixWorstCase B lam K =
      sSup { r : ℝ | ∃ (δA : Matrix m n 𝕜) (δB : Matrix m k 𝕜),
        ‖δA‖ ^ 2 + ‖δB‖ ^ 2 ≤ lam ^ 2 ∧ r = ‖(A + δA) * K - (B + δB)‖ } := rfl

/-- At `lam = 0`, `Matrix.robustLsMatrixWorstCase` equals the nominal residual `‖A * K - B‖_F`. -/
@[simp, grind =]
theorem robustLsMatrixWorstCase_zero_param (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    (K : Matrix n k 𝕜) :
    A.robustLsMatrixWorstCase B 0 K = ‖A * K - B‖ := by
  have hset :
      { r : ℝ | ∃ (δA : Matrix m n 𝕜) (δB : Matrix m k 𝕜),
          ‖δA‖ ^ 2 + ‖δB‖ ^ 2 ≤ (0 : ℝ) ^ 2 ∧ r = ‖(A + δA) * K - (B + δB)‖ } =
        {‖A * K - B‖} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨0, 0, by simp, by simp [hr]⟩⟩
    rintro ⟨δA, δB, hle, rfl⟩
    have hδA : δA = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖δB‖]))
    have hδB : δB = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖δA‖]))
    simp [hδA, hδB]
  rw [robustLsMatrixWorstCase_def, hset, csSup_singleton]

/-- **Tight spectral-norm robust matrix perturbation bound**: for `0 ≤ lam` and
`‖δA‖_F^2 + ‖δB‖_F^2 ≤ lam^2`,
`‖(A + δA) * K - (B + δB)‖_F ≤ ‖A * K - B‖_F + lam * √(‖K‖_{2 → 2}^2 + 1)`. -/
theorem frobenius_norm_add_mul_sub_add_le_opNorm [DecidableEq k] (A : Matrix m n 𝕜)
    (B : Matrix m k 𝕜) {lam : ℝ} (hlam : 0 ≤ lam) (K : Matrix n k 𝕜) {δA : Matrix m n 𝕜}
    {δB : Matrix m k 𝕜} (hbound : ‖δA‖ ^ 2 + ‖δB‖ ^ 2 ≤ lam ^ 2) :
    ‖(A + δA) * K - (B + δB)‖ ≤
      ‖A * K - B‖ + lam * Real.sqrt (‖K.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) := by
  have hsplit : (A + δA) * K - (B + δB) = (A * K - B) + (δA * K - δB) := by
    rw [Matrix.add_mul]; abel
  have hδAK : ‖δA * K‖ ≤ ‖δA‖ * ‖K.toEuclideanLin.toContinuousLinearMap‖ :=
    frobenius_norm_mul_le_mul_opNorm δA K
  have hpert :
      ‖δA‖ * ‖K.toEuclideanLin.toContinuousLinearMap‖ + ‖δB‖ ≤
        lam * Real.sqrt (‖K.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hcs :
        (‖δA‖ * ‖K.toEuclideanLin.toContinuousLinearMap‖ + ‖δB‖) ^ 2 ≤
          (‖δA‖ ^ 2 + ‖δB‖ ^ 2) * (‖K.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) := by
      nlinarith [sq_nonneg (‖δA‖ - ‖δB‖ * ‖K.toEuclideanLin.toContinuousLinearMap‖)]
    exact hcs.trans (mul_le_mul_of_nonneg_right hbound (by positivity))
  calc ‖(A + δA) * K - (B + δB)‖
      ≤ ‖A * K - B‖ + ‖δA * K - δB‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖A * K - B‖ + (‖δA * K‖ + ‖δB‖) := add_le_add le_rfl (norm_sub_le _ _)
    _ ≤ ‖A * K - B‖ + (‖δA‖ * ‖K.toEuclideanLin.toContinuousLinearMap‖ + ‖δB‖) :=
        add_le_add le_rfl (add_le_add hδAK le_rfl)
    _ ≤ ‖A * K - B‖ + lam * Real.sqrt (‖K.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) :=
        add_le_add le_rfl hpert

/-- **Frobenius robust matrix perturbation bound**: for `0 ≤ lam` and
`‖δA‖_F^2 + ‖δB‖_F^2 ≤ lam^2`,
`‖(A + δA) * K - (B + δB)‖_F ≤ ‖A * K - B‖_F + lam * √(‖K‖_F^2 + 1)`. -/
theorem frobenius_norm_add_mul_sub_add_le_frobenius (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam : ℝ} (hlam : 0 ≤ lam) (K : Matrix n k 𝕜) {δA : Matrix m n 𝕜} {δB : Matrix m k 𝕜}
    (hbound : ‖δA‖ ^ 2 + ‖δB‖ ^ 2 ≤ lam ^ 2) :
    ‖(A + δA) * K - (B + δB)‖ ≤ ‖A * K - B‖ + lam * Real.sqrt (‖K‖ ^ 2 + 1) := by
  classical
  have h1 := frobenius_norm_add_mul_sub_add_le_opNorm A B hlam K hbound
  have h2 : ‖K.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖K‖ :=
    opNorm_toEuclideanLin_le_frobenius_norm K
  have hsqrt :
      Real.sqrt (‖K.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) ≤ Real.sqrt (‖K‖ ^ 2 + 1) :=
    Real.sqrt_le_sqrt
      (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h2 2) le_rfl)
  exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsqrt hlam))

/-- Upper bound for `Matrix.robustLsMatrixWorstCase` in terms of `‖K‖_{2 → 2}`. -/
theorem robustLsMatrixWorstCase_le_opNorm [DecidableEq k] (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam : ℝ} (hlam : 0 ≤ lam) (K : Matrix n k 𝕜) :
    A.robustLsMatrixWorstCase B lam K ≤
      ‖A * K - B‖ + lam * Real.sqrt (‖K.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) := by
  refine csSup_le ⟨‖A * K - B‖, 0, 0, by simp [sq_nonneg lam], by simp⟩ ?_
  rintro r ⟨δA, δB, hle, rfl⟩
  exact frobenius_norm_add_mul_sub_add_le_opNorm A B hlam K hle

/-- Regularized Frobenius matrix least-squares objective
`robustLsObjective A B lam K = ‖A * K - B‖_F + lam * ‖K‖_F`. -/
noncomputable def robustLsObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (lam : ℝ)
    (K : Matrix n k 𝕜) : ℝ :=
  ‖A * K - B‖ + lam * ‖K‖

/-- Definitional expansion of `Matrix.robustLsObjective`. -/
theorem robustLsObjective_def (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (lam : ℝ)
    (K : Matrix n k 𝕜) :
    robustLsObjective A B lam K = ‖A * K - B‖ + lam * ‖K‖ := rfl

/-- At `lam = 0`, `Matrix.robustLsObjective` reduces to the residual norm `‖A * K - B‖_F`. -/
@[simp, grind =]
theorem robustLsObjective_zero_param (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (K : Matrix n k 𝕜) :
    robustLsObjective A B 0 K = ‖A * K - B‖ := by simp [robustLsObjective]

/-- Evaluating `Matrix.robustLsObjective` at `K = 0` yields `‖B‖_F`. -/
@[simp, grind =]
theorem robustLsObjective_at_zero (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (lam : ℝ) :
    robustLsObjective A B lam 0 = ‖B‖ := by simp [robustLsObjective]

/-- Nonnegativity of `Matrix.robustLsObjective` for `0 ≤ lam`. -/
theorem robustLsObjective_nonneg (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) {lam : ℝ}
    (hlam : 0 ≤ lam) (K : Matrix n k 𝕜) :
    0 ≤ robustLsObjective A B lam K :=
  add_nonneg (norm_nonneg _) (mul_nonneg hlam (norm_nonneg _))

/-- Offset regularized Frobenius matrix least-squares objective
`robustLsOffsetObjective A B lam c K = ‖A * K - B‖_F + lam * √(‖K‖_F^2 + c)`. -/
noncomputable def robustLsOffsetObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    (lam c : ℝ) (K : Matrix n k 𝕜) : ℝ :=
  ‖A * K - B‖ + lam * Real.sqrt (‖K‖ ^ 2 + c)

/-- Definitional expansion of `Matrix.robustLsOffsetObjective`. -/
theorem robustLsOffsetObjective_def (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (lam c : ℝ)
    (K : Matrix n k 𝕜) :
    robustLsOffsetObjective A B lam c K = ‖A * K - B‖ + lam * Real.sqrt (‖K‖ ^ 2 + c) := rfl

/-- At `c = 0`, `Matrix.robustLsOffsetObjective` coincides with `Matrix.robustLsObjective`. -/
@[simp, grind =]
theorem robustLsOffsetObjective_zero_offset (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    (lam : ℝ) (K : Matrix n k 𝕜) :
    robustLsOffsetObjective A B lam 0 K = robustLsObjective A B lam K := by
  simp [robustLsOffsetObjective, robustLsObjective, Real.sqrt_sq (norm_nonneg K)]

/-- At `lam = 0`, `Matrix.robustLsOffsetObjective` reduces to `‖A * K - B‖_F`. -/
@[simp, grind =]
theorem robustLsOffsetObjective_zero_param (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    (c : ℝ) (K : Matrix n k 𝕜) :
    robustLsOffsetObjective A B 0 c K = ‖A * K - B‖ := by simp [robustLsOffsetObjective]

/-- Evaluating `Matrix.robustLsOffsetObjective` at `K = 0` gives `‖B‖_F + lam * √c`. -/
theorem robustLsOffsetObjective_at_zero (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    (lam c : ℝ) :
    robustLsOffsetObjective A B lam c 0 = ‖B‖ + lam * Real.sqrt c := by
  simp [robustLsOffsetObjective]

/-- Nonnegativity of `Matrix.robustLsOffsetObjective` for `0 ≤ lam`. -/
theorem robustLsOffsetObjective_nonneg (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) {lam : ℝ}
    (hlam : 0 ≤ lam) (c : ℝ) (K : Matrix n k 𝕜) :
    0 ≤ robustLsOffsetObjective A B lam c K :=
  add_nonneg (norm_nonneg _) (mul_nonneg hlam (Real.sqrt_nonneg _))

/-- Monotonicity in the offset (`0 ≤ lam`, `0 ≤ c`): `robustLsObjective ≤ robustLsOffsetObjective`.
-/
theorem robustLsObjective_le_robustLsOffsetObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (K : Matrix n k 𝕜) :
    robustLsObjective A B lam K ≤ robustLsOffsetObjective A B lam c K := by
  rw [← robustLsOffsetObjective_zero_offset]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith)) hlam)

/-- `robustLsOffsetObjective A B lam 1` dominates `robustLsMatrixWorstCase A B lam`. -/
theorem robustLsMatrixWorstCase_le_offsetObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam : ℝ} (hlam : 0 ≤ lam) (K : Matrix n k 𝕜) :
    A.robustLsMatrixWorstCase B lam K ≤ robustLsOffsetObjective A B lam 1 K := by
  refine csSup_le ⟨‖A * K - B‖, 0, 0, by simp [sq_nonneg lam], by simp⟩ ?_
  rintro r ⟨δA, δB, hle, rfl⟩
  exact frobenius_norm_add_mul_sub_add_le_frobenius A B hlam K hle

end MatrixDefinitions

section MatrixConvexityCoercivitySparsity

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k]

omit [Fintype m] [Fintype k] in
/-- Continuity of `fun K ↦ A * K` in the Frobenius norm topology. -/
private lemma continuous_matrix_mul_left (A : Matrix m n 𝕜) :
    Continuous (fun K : Matrix n k 𝕜 ↦ A * K) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

/-- Continuity of `Matrix.robustLsOffsetObjective A B lam c` in `K`. -/
@[continuity, fun_prop]
theorem continuous_robustLsOffsetObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    (lam c : ℝ) : Continuous (robustLsOffsetObjective A B lam c) := by
  unfold robustLsOffsetObjective
  have hmul : Continuous (fun K : Matrix n k 𝕜 ↦ A * K) := continuous_matrix_mul_left A
  fun_prop

/-- Continuity of `Matrix.robustLsObjective A B lam` in `K`. -/
@[continuity, fun_prop]
theorem continuous_robustLsObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) (lam : ℝ) :
    Continuous (robustLsObjective A B lam) := by
  have heq : robustLsObjective A B lam = robustLsOffsetObjective A B lam 0 :=
    funext fun K ↦ (robustLsOffsetObjective_zero_offset A B lam K).symm
  rw [heq]
  exact continuous_robustLsOffsetObjective A B lam 0

/-- **Convexity of `Matrix.robustLsOffsetObjective`** on `Set.univ` for `0 ≤ lam` and `0 ≤ c`. -/
theorem convexOn_robustLsOffsetObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) {lam c : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (robustLsOffsetObjective A B lam c) := by
  have h1 : ConvexOn ℝ Set.univ (fun K : Matrix n k 𝕜 ↦ ‖A * K - B‖) := by
    refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
    have hsmul_mul (r : ℝ) (M : Matrix n k 𝕜) : A * (r • M) = r • (A * M) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, mul_smul_comm, ← Finset.smul_sum]
    have hsplit : A * (a • K₁ + b • K₂) - B = a • (A * K₁ - B) + b • (A * K₂ - B) := by
      rw [Matrix.mul_add, hsmul_mul, hsmul_mul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul,
        hab, one_smul]
    calc ‖A * (a • K₁ + b • K₂) - B‖
        = ‖a • (A * K₁ - B) + b • (A * K₂ - B)‖ := by rw [hsplit]
      _ ≤ ‖a • (A * K₁ - B)‖ + ‖b • (A * K₂ - B)‖ := norm_add_le _ _
      _ = a • ‖A * K₁ - B‖ + b • ‖A * K₂ - B‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            smul_eq_mul, smul_eq_mul]
  have h2 :
      ConvexOn ℝ Set.univ (fun K : Matrix n k 𝕜 ↦ lam * Real.sqrt (‖K‖ ^ 2 + c)) :=
    (convexOn_sqrt_norm_sq_add (E := Matrix n k 𝕜) hc).smul hlam
  exact h1.add h2

/-- **Convexity of `Matrix.robustLsObjective`** on `Set.univ` for `0 ≤ lam`. -/
theorem convexOn_robustLsObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (robustLsObjective A B lam) := by
  have heq : robustLsObjective A B lam = robustLsOffsetObjective A B lam 0 :=
    funext fun K ↦ (robustLsOffsetObjective_zero_offset A B lam K).symm
  rw [heq]
  exact convexOn_robustLsOffsetObjective A B hlam le_rfl

/-- **Cocompact coercivity of `Matrix.robustLsOffsetObjective`** for `0 < lam` and `0 ≤ c`. -/
theorem tendsto_robustLsOffsetObjective_cocompact (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) :
    Tendsto (robustLsOffsetObjective A B lam c) (cocompact (Matrix n k 𝕜)) atTop := by
  rw [tendsto_atTop]
  intro M
  refine Filter.mem_cocompact.mpr
    ⟨Metric.closedBall (0 : Matrix n k 𝕜) (max 0 (M / lam)), isCompact_closedBall _ _,
      fun K hK ↦ ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hK
  have hM : M ≤ lam * ‖K‖ := (div_le_iff₀' hlam).mp ((le_max_right 0 _).trans hK.le)
  have hsqrt : ‖K‖ ≤ Real.sqrt (‖K‖ ^ 2 + c) := by
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg K)]
    exact Real.sqrt_le_sqrt (by linarith)
  dsimp [robustLsOffsetObjective]
  have := mul_le_mul_of_nonneg_left hsqrt hlam.le
  linarith [norm_nonneg (A * K - B)]

/-- **Cocompact coercivity of `Matrix.robustLsObjective`** for `0 < lam`. -/
theorem tendsto_robustLsObjective_cocompact (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (robustLsObjective A B lam) (cocompact (Matrix n k 𝕜)) atTop := by
  have heq : robustLsObjective A B lam = robustLsOffsetObjective A B lam 0 :=
    funext fun K ↦ (robustLsOffsetObjective_zero_offset A B lam K).symm
  rw [heq]
  exact tendsto_robustLsOffsetObjective_cocompact A B hlam le_rfl

/-- **Existence of a global minimizer** for `Matrix.robustLsOffsetObjective` whenever `0 ≤ lam`
and `0 ≤ c`. -/
theorem exists_isMinOn_robustLsOffsetObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    ∃ KOpt : Matrix n k 𝕜, IsMinOn (robustLsOffsetObjective A B lam c) Set.univ KOpt := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · refine ⟨A.pinv * B, fun K _ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, robustLsOffsetObjective_zero_param]
    exact isMatrixLeastSquaresSol_pinv_mul A B K
  · let R : ℝ := max 0 (robustLsOffsetObjective A B lam c 0 / lam)
    have hR : 0 ≤ R := le_max_left _ _
    obtain ⟨KOpt, _, hKOpt⟩ :=
      (isCompact_closedBall (0 : Matrix n k 𝕜) R).exists_isMinOn
        (Metric.nonempty_closedBall.mpr hR)
        (continuous_robustLsOffsetObjective A B lam c).continuousOn
    refine ⟨KOpt, fun K _ ↦ ?_⟩
    by_cases hK : K ∈ Metric.closedBall (0 : Matrix n k 𝕜) R
    · exact hKOpt hK
    · have hgt : R < ‖K‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hK
      have hmin0 : robustLsOffsetObjective A B lam c KOpt ≤
          robustLsOffsetObjective A B lam c 0 :=
        hKOpt (Metric.mem_closedBall_self hR)
      have hmul : robustLsOffsetObjective A B lam c 0 ≤ lam * ‖K‖ :=
        (div_le_iff₀' hlam_pos).mp ((le_max_right 0 _).trans hgt.le)
      have hsqrt : ‖K‖ ≤ Real.sqrt (‖K‖ ^ 2 + c) := by
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg K)]
        exact Real.sqrt_le_sqrt (by linarith)
      have htail : robustLsOffsetObjective A B lam c 0 ≤
          robustLsOffsetObjective A B lam c K := by
        have h1 : lam * ‖K‖ ≤ lam * Real.sqrt (‖K‖ ^ 2 + c) :=
          mul_le_mul_of_nonneg_left hsqrt hlam_pos.le
        have h2 : 0 ≤ ‖A * K - B‖ := norm_nonneg _
        change robustLsOffsetObjective A B lam c 0 ≤
          ‖A * K - B‖ + lam * Real.sqrt (‖K‖ ^ 2 + c)
        linarith
      exact hmin0.trans htail

/-- **Existence of a global minimizer** for `Matrix.robustLsObjective` whenever `0 ≤ lam`. -/
theorem exists_isMinOn_robustLsObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    ∃ KOpt : Matrix n k 𝕜, IsMinOn (robustLsObjective A B lam) Set.univ KOpt := by
  have heq : robustLsObjective A B lam = robustLsOffsetObjective A B lam 0 :=
    funext fun K ↦ (robustLsOffsetObjective_zero_offset A B lam K).symm
  rw [heq]
  exact exists_isMinOn_robustLsOffsetObjective A B hlam le_rfl

/-- **Zero-threshold sparsity criterion**: whenever `‖A‖_{2 → 2} ≤ lam`, the zero matrix
`0 : Matrix n k 𝕜` is a global minimizer of `Matrix.robustLsObjective A B lam`. -/
theorem isMinOn_zero_robustLsObjective_of_opNorm_le [DecidableEq n] (A : Matrix m n 𝕜)
    (B : Matrix m k 𝕜) {lam : ℝ} (hlam : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ lam) :
    IsMinOn (robustLsObjective A B lam) Set.univ 0 := by
  rw [isMinOn_iff]
  intro K _
  rw [robustLsObjective_at_zero, robustLsObjective_def]
  have hrev : ‖B‖ - ‖A * K‖ ≤ ‖A * K - B‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le B (A * K)
  have hmul : ‖A * K‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖K‖ :=
    frobenius_norm_mul_le_opNorm_mul A K
  have hlamK : ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖K‖ ≤ lam * ‖K‖ :=
    mul_le_mul_of_nonneg_right hlam (norm_nonneg K)
  linarith

/-- **Strict zero-threshold uniqueness**: whenever `‖A‖_{2 → 2} < lam`, every global minimizer of
`Matrix.robustLsObjective A B lam` equals `0`. -/
theorem eq_zero_of_isMinOn_robustLsObjective_of_opNorm_lt [DecidableEq n] {A : Matrix m n 𝕜}
    {B : Matrix m k 𝕜} {lam : ℝ} (hlam : ‖A.toEuclideanLin.toContinuousLinearMap‖ < lam)
    {K : Matrix n k 𝕜} (hK : IsMinOn (robustLsObjective A B lam) Set.univ K) :
    K = 0 := by
  have hle0 : robustLsObjective A B lam K ≤ robustLsObjective A B lam 0 := hK (Set.mem_univ 0)
  rw [robustLsObjective_def, robustLsObjective_at_zero] at hle0
  have hrev : ‖B‖ - ‖A * K‖ ≤ ‖A * K - B‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le B (A * K)
  have hmul : ‖A * K‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖K‖ :=
    frobenius_norm_mul_le_opNorm_mul A K
  have hdiff_pos : 0 < lam - ‖A.toEuclideanLin.toContinuousLinearMap‖ := sub_pos.mpr hlam
  have hprod_le : (lam - ‖A.toEuclideanLin.toContinuousLinearMap‖) * ‖K‖ ≤ 0 := by linarith
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hprod_le hdiff_pos)
    (norm_nonneg K))

/-- Whenever `‖A‖_{2 → 2} < lam`, `0` is the unique global minimizer of
`Matrix.robustLsObjective A B lam`. -/
theorem existsUnique_isMinOn_robustLsObjective_of_opNorm_lt [DecidableEq n] (A : Matrix m n 𝕜)
    (B : Matrix m k 𝕜) {lam : ℝ} (hlam : ‖A.toEuclideanLin.toContinuousLinearMap‖ < lam) :
    ∃! K : Matrix n k 𝕜, IsMinOn (robustLsObjective A B lam) Set.univ K :=
  ⟨0, isMinOn_zero_robustLsObjective_of_opNorm_le A B hlam.le,
    fun _ hK ↦ eq_zero_of_isMinOn_robustLsObjective_of_opNorm_lt hlam hK⟩

/-- **Unconstrained-to-constrained norm-ball equivalence** for `Matrix.robustLsObjective`: any
global minimizer `K_star` (with `0 ≤ lam`) minimizes the unregularized Frobenius residual
`‖A * K - B‖_F` over the closed Frobenius ball `{ K | ‖K‖_F ≤ ‖K_star‖_F }`. -/
theorem isMinOn_residual_closedBall_of_isMinOn_robustLsObjective {A : Matrix m n 𝕜}
    {B : Matrix m k 𝕜} {lam : ℝ} (hlam : 0 ≤ lam) {K_star : Matrix n k 𝕜}
    (hK : IsMinOn (robustLsObjective A B lam) Set.univ K_star) :
    IsMinOn (fun K ↦ ‖A * K - B‖) { K : Matrix n k 𝕜 | ‖K‖ ≤ ‖K_star‖ } K_star := by
  rw [isMinOn_iff] at hK ⊢
  intro K hK_mem
  have hmin := hK K (Set.mem_univ K)
  dsimp only [robustLsObjective] at hmin
  have hpen : lam * ‖K‖ ≤ lam * ‖K_star‖ := mul_le_mul_of_nonneg_left hK_mem hlam
  linarith

/-- **Unconstrained-to-constrained norm-ball equivalence** for `Matrix.robustLsOffsetObjective`. -/
theorem isMinOn_residual_closedBall_of_isMinOn_robustLsOffsetObjective {A : Matrix m n 𝕜}
    {B : Matrix m k 𝕜} {lam c : ℝ} (hlam : 0 ≤ lam) {K_star : Matrix n k 𝕜}
    (hK : IsMinOn (robustLsOffsetObjective A B lam c) Set.univ K_star) :
    IsMinOn (fun K ↦ ‖A * K - B‖) { K : Matrix n k 𝕜 | ‖K‖ ≤ ‖K_star‖ } K_star := by
  rw [isMinOn_iff] at hK ⊢
  intro K hK_mem
  have hmin := hK K (Set.mem_univ K)
  dsimp only [robustLsOffsetObjective] at hmin
  have hsqrt : Real.sqrt (‖K‖ ^ 2 + c) ≤ Real.sqrt (‖K_star‖ ^ 2 + c) :=
    Real.sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hK_mem 2) le_rfl)
  have hpen : lam * Real.sqrt (‖K‖ ^ 2 + c) ≤ lam * Real.sqrt (‖K_star‖ ^ 2 + c) :=
    mul_le_mul_of_nonneg_left hsqrt hlam
  linarith

/-- **`lam`-antitonicity of optimal Frobenius norms** for `Matrix.robustLsObjective`: if
`lam₁ < lam₂`, then any minimizer `K₂` at `lam₂` satisfies `‖K₂‖_F ≤ ‖K₁‖_F` against any
minimizer `K₁` at `lam₁`. -/
theorem frobenius_norm_isMinOn_robustLsObjective_anti {A : Matrix m n 𝕜} {B : Matrix m k 𝕜}
    {lam₁ lam₂ : ℝ} (hlam : lam₁ < lam₂) {K₁ K₂ : Matrix n k 𝕜}
    (h₁ : IsMinOn (robustLsObjective A B lam₁) Set.univ K₁)
    (h₂ : IsMinOn (robustLsObjective A B lam₂) Set.univ K₂) :
    ‖K₂‖ ≤ ‖K₁‖ := by
  rw [isMinOn_iff] at h₁ h₂
  have h12 := h₁ K₂ (Set.mem_univ K₂)
  have h21 := h₂ K₁ (Set.mem_univ K₁)
  dsimp only [robustLsObjective] at h12 h21
  have hpos : 0 < lam₂ - lam₁ := sub_pos.mpr hlam
  have hmul : (lam₂ - lam₁) * ‖K₂‖ ≤ (lam₂ - lam₁) * ‖K₁‖ := by linarith
  exact le_of_mul_le_mul_left hmul hpos

/-- **`lam`-antitonicity of optimal Frobenius norms** for `Matrix.robustLsOffsetObjective`. -/
theorem frobenius_norm_isMinOn_robustLsOffsetObjective_anti {A : Matrix m n 𝕜}
    {B : Matrix m k 𝕜} {lam₁ lam₂ c : ℝ} (hc : 0 ≤ c) (hlam : lam₁ < lam₂) {K₁ K₂ : Matrix n k 𝕜}
    (h₁ : IsMinOn (robustLsOffsetObjective A B lam₁ c) Set.univ K₁)
    (h₂ : IsMinOn (robustLsOffsetObjective A B lam₂ c) Set.univ K₂) :
    ‖K₂‖ ≤ ‖K₁‖ := by
  rw [isMinOn_iff] at h₁ h₂
  have h12 := h₁ K₂ (Set.mem_univ K₂)
  have h21 := h₂ K₁ (Set.mem_univ K₁)
  dsimp only [robustLsOffsetObjective] at h12 h21
  have hpos : 0 < lam₂ - lam₁ := sub_pos.mpr hlam
  have hmul :
      (lam₂ - lam₁) * Real.sqrt (‖K₂‖ ^ 2 + c) ≤
        (lam₂ - lam₁) * Real.sqrt (‖K₁‖ ^ 2 + c) := by linarith
  have hsqrt : Real.sqrt (‖K₂‖ ^ 2 + c) ≤ Real.sqrt (‖K₁‖ ^ 2 + c) :=
    le_of_mul_le_mul_left hmul hpos
  have hsq : ‖K₂‖ ^ 2 + c ≤ ‖K₁‖ ^ 2 + c := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at this
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- **`lam`-monotonicity of optimal residuals** for `Matrix.robustLsObjective`. -/
theorem residual_isMinOn_robustLsObjective_mono {A : Matrix m n 𝕜} {B : Matrix m k 𝕜}
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 ≤ lam₁) (hlam : lam₁ < lam₂) {K₁ K₂ : Matrix n k 𝕜}
    (h₁ : IsMinOn (robustLsObjective A B lam₁) Set.univ K₁)
    (h₂ : IsMinOn (robustLsObjective A B lam₂) Set.univ K₂) :
    ‖A * K₁ - B‖ ≤ ‖A * K₂ - B‖ := by
  have hanti : ‖K₂‖ ≤ ‖K₁‖ := frobenius_norm_isMinOn_robustLsObjective_anti hlam h₁ h₂
  rw [isMinOn_iff] at h₁
  have h12 := h₁ K₂ (Set.mem_univ K₂)
  dsimp only [robustLsObjective] at h12
  nlinarith

end MatrixConvexityCoercivitySparsity

section SocpEpigraph

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k]

/-- **SOCP epigraph equivalence** for `Matrix.robustLsOffsetObjective`: for `0 ≤ lam` and `0 ≤ c`,
`robustLsOffsetObjective A B lam c K ≤ θ` if and only if there exists `τ : ℝ` with
`√(‖K‖_F^2 + c) ≤ τ` and `‖A * K - B‖_F ≤ θ - lam * τ`. -/
theorem robustLsOffsetObjective_le_iff_exists_socp (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (K : Matrix n k 𝕜) (θ : ℝ) :
    robustLsOffsetObjective A B lam c K ≤ θ ↔
      ∃ τ : ℝ, Real.sqrt (‖K‖ ^ 2 + c) ≤ τ ∧ ‖A * K - B‖ ≤ θ - lam * τ := by
  have _ := hc
  constructor
  · intro hle
    refine ⟨Real.sqrt (‖K‖ ^ 2 + c), le_rfl, ?_⟩
    dsimp [robustLsOffsetObjective] at hle
    linarith
  · rintro ⟨τ, hτ, hres⟩
    dsimp [robustLsOffsetObjective]
    have hmul : lam * Real.sqrt (‖K‖ ^ 2 + c) ≤ lam * τ := mul_le_mul_of_nonneg_left hτ hlam
    linarith

/-- **SOCP epigraph equivalence** for `Matrix.robustLsObjective` (`c = 0`): for `0 ≤ lam`,
`robustLsObjective A B lam K ≤ θ` if and only if there exists `τ : ℝ` with
`‖K‖_F ≤ τ` and `‖A * K - B‖_F ≤ θ - lam * τ`. -/
theorem robustLsObjective_le_iff_exists_socp (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam : ℝ} (hlam : 0 ≤ lam) (K : Matrix n k 𝕜) (θ : ℝ) :
    robustLsObjective A B lam K ≤ θ ↔
      ∃ τ : ℝ, ‖K‖ ≤ τ ∧ ‖A * K - B‖ ≤ θ - lam * τ := by
  simpa [robustLsOffsetObjective_zero_offset, Real.sqrt_sq (norm_nonneg K)] using
    robustLsOffsetObjective_le_iff_exists_socp A B hlam le_rfl K θ

/-- At fixed `K`, `robustLsOffsetObjective A B lam c K` is the least SOCP epigraph height `θ`. -/
theorem isLeast_socp_theta_fixed (A : Matrix m n 𝕜) (B : Matrix m k 𝕜) {lam c : ℝ}
    (hlam : 0 ≤ lam) (hc : 0 ≤ c) (K : Matrix n k 𝕜) :
    IsLeast
      { θ : ℝ | ∃ τ : ℝ, Real.sqrt (‖K‖ ^ 2 + c) ≤ τ ∧ ‖A * K - B‖ ≤ θ - lam * τ }
      (robustLsOffsetObjective A B lam c K) := by
  refine ⟨(robustLsOffsetObjective_le_iff_exists_socp A B hlam hc K _).mp le_rfl, ?_⟩
  rintro θ hθ
  exact (robustLsOffsetObjective_le_iff_exists_socp A B hlam hc K θ).mpr hθ

/-- **Exact min-`θ` SOCP global optimality equivalence** for `Matrix.robustLsOffsetObjective`:
`K_star` is a global minimizer of `robustLsOffsetObjective A B lam c` if and only if
`robustLsOffsetObjective A B lam c K_star` is the least `θ` over all SOCP-feasible `(K, τ, θ)`. -/
theorem isMinOn_robustLsOffsetObjective_iff_isLeast_socp (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) (K_star : Matrix n k 𝕜) :
    IsMinOn (robustLsOffsetObjective A B lam c) Set.univ K_star ↔
      IsLeast
        { θ : ℝ | ∃ (K : Matrix n k 𝕜) (τ : ℝ),
          Real.sqrt (‖K‖ ^ 2 + c) ≤ τ ∧ ‖A * K - B‖ ≤ θ - lam * τ }
        (robustLsOffsetObjective A B lam c K_star) := by
  constructor
  · intro hmin
    refine ⟨⟨K_star, (robustLsOffsetObjective_le_iff_exists_socp A B hlam hc K_star _).mp le_rfl⟩,
      ?_⟩
    rintro θ ⟨K, hK⟩
    exact (hmin (Set.mem_univ K)).trans
      ((robustLsOffsetObjective_le_iff_exists_socp A B hlam hc K θ).mpr hK)
  · intro hleast K _
    exact hleast.2 ⟨K, (robustLsOffsetObjective_le_iff_exists_socp A B hlam hc K _).mp le_rfl⟩

/-- **Exact min-`θ` SOCP global optimality equivalence** for `Matrix.robustLsObjective` (`c = 0`).
-/
theorem isMinOn_robustLsObjective_iff_isLeast_socp (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam : ℝ} (hlam : 0 ≤ lam) (K_star : Matrix n k 𝕜) :
    IsMinOn (robustLsObjective A B lam) Set.univ K_star ↔
      IsLeast
        { θ : ℝ | ∃ (K : Matrix n k 𝕜) (τ : ℝ), ‖K‖ ≤ τ ∧ ‖A * K - B‖ ≤ θ - lam * τ }
        (robustLsObjective A B lam K_star) := by
  have heq : robustLsObjective A B lam = robustLsOffsetObjective A B lam 0 :=
    funext fun K ↦ (robustLsOffsetObjective_zero_offset A B lam K).symm
  rw [heq]
  simpa only [robustLsOffsetObjective_zero_offset, add_zero, Real.sqrt_sq_eq_abs, abs_norm] using
    isMinOn_robustLsOffsetObjective_iff_isLeast_socp A B hlam le_rfl K_star

/-- Global SOCP infimum equals the infimum of `Matrix.robustLsOffsetObjective`. -/
theorem sInf_socp_eq_sInf_range_robustLsOffsetObjective (A : Matrix m n 𝕜) (B : Matrix m k 𝕜)
    {lam c : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    sInf { θ : ℝ | ∃ (K : Matrix n k 𝕜) (τ : ℝ),
        Real.sqrt (‖K‖ ^ 2 + c) ≤ τ ∧ ‖A * K - B‖ ≤ θ - lam * τ } =
      sInf (Set.range (robustLsOffsetObjective A B lam c)) := by
  obtain ⟨KOpt, hKOpt⟩ := exists_isMinOn_robustLsOffsetObjective A B hlam hc
  have h1 :
      IsLeast { θ : ℝ | ∃ (K : Matrix n k 𝕜) (τ : ℝ),
          Real.sqrt (‖K‖ ^ 2 + c) ≤ τ ∧ ‖A * K - B‖ ≤ θ - lam * τ }
        (robustLsOffsetObjective A B lam c KOpt) :=
    (isMinOn_robustLsOffsetObjective_iff_isLeast_socp A B hlam hc KOpt).mp hKOpt
  have h2 :
      IsLeast (Set.range (robustLsOffsetObjective A B lam c))
        (robustLsOffsetObjective A B lam c KOpt) :=
    ⟨⟨KOpt, rfl⟩, fun _ ⟨K, hK⟩ ↦ hK ▸ hKOpt (Set.mem_univ K)⟩
  rw [h1.csInf_eq, h2.csInf_eq]

end SocpEpigraph

end MatrixRobustLeastSquares

/-! ### 5. Concrete separation witnesses -/

section SeparationWitnesses

/-- **Kronecker factor-order separation witness on `Fin 2 × Fin 2`**:
taking `A = E_{01}` and `K = diag(0, 1)`, we have `A ≠ 0`, `K ≠ 0`, `A * K ≠ 0`, and
`(A ⊗ₖ 1) *ᵥ K.vec ≠ (A * K).vec`. -/
theorem exists_kronecker_mul_right_one_mulVec_ne_vec_mul_fin_two :
    ∃ A K : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ 0 ∧ K ≠ 0 ∧ A * K ≠ 0 ∧
        (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ K.vec ≠ (A * K).vec := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have hA : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 1
  have hK : K ≠ 0 := fun h ↦ by simpa [K] using congrFun (congrFun h 1) 1
  have hAK01 : (A * K) 0 1 = 1 := by
    simp [A, K, Matrix.mul_apply]
  have hAK : A * K ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) 1
    simp [hAK01] at h0
  refine ⟨A, K, hA, hK, hAK, fun h ↦ ?_⟩
  have hcoord := congrFun h (1, 0)
  rw [kronecker_mulVec_vec, Matrix.one_mul] at hcoord
  have hLHS : (K * Aᵀ).vec (1, 0) = 0 := by
    simp [vec, K, A, Matrix.mul_apply]
  have hRHS : (A * K).vec (1, 0) = 1 := by
    simpa [vec] using hAK01
  linarith

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_finOne (M : Matrix (Fin 1) (Fin 1) ℝ) : ‖M‖ = |M 0 0| := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [Real.sqrt_sq_eq_abs]

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_one_finOne :
    ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  change ‖(toEuclideanLin.trans LinearMap.toContinuousLinearMap) (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ =
    1
  rw [← l2_opNorm_def]
  simp

/-- **Unique-minimizer separation witness on `Fin 1 × Fin 1`**: for `A = 1`, `B = 1`, and
`lam = 6 / 5`, `robustLsObjective A B lam` has unique global minimizer `0`, whereas
`robustLsOffsetObjective A B lam 1` has unique global minimizer `1`, and `0 ≠ 1`. -/
theorem exists_unique_minimizer_separation_robustLsObjective_vs_offset_fin_one :
    open scoped Matrix.Norms.Frobenius in
    ∃ A B : Matrix (Fin 1) (Fin 1) ℝ, ∃ lam : ℝ,
      0 < lam ∧
        (IsMinOn (robustLsObjective A B lam) Set.univ 0 ∧
          ∀ K : Matrix (Fin 1) (Fin 1) ℝ, IsMinOn (robustLsObjective A B lam) Set.univ K → K = 0) ∧
        (IsMinOn (robustLsOffsetObjective A B lam 1) Set.univ 1 ∧
          ∀ K : Matrix (Fin 1) (Fin 1) ℝ,
            IsMinOn (robustLsOffsetObjective A B lam 1) Set.univ K → K = 1) ∧
        (0 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 1 := by
  open scoped Matrix.Norms.Frobenius in
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let lam : ℝ := 6 / 5
  have hnormA : ‖A.toEuclideanLin.toContinuousLinearMap‖ = 1 := opNorm_one_finOne
  have hlam_gt : ‖A.toEuclideanLin.toContinuousLinearMap‖ < lam := by
    rw [hnormA]; norm_num [lam]
  have h1_min_part1 : IsMinOn (robustLsObjective A B lam) Set.univ 0 :=
    isMinOn_zero_robustLsObjective_of_opNorm_le A B hlam_gt.le
  have h1_min_part2 : ∀ K : Matrix (Fin 1) (Fin 1) ℝ,
      IsMinOn (robustLsObjective A B lam) Set.univ K → K = 0 :=
    fun _ hK ↦ eq_zero_of_isMinOn_robustLsObjective_of_opNorm_lt hlam_gt hK
  have heval_K (K : Matrix (Fin 1) (Fin 1) ℝ) :
      robustLsOffsetObjective A B lam 1 K =
        |K 0 0 - 1| + (6 / 5 : ℝ) * Real.sqrt ((K 0 0) ^ 2 + 1) := by
    rw [robustLsOffsetObjective_def, frobenius_norm_finOne (A * K - B),
      frobenius_norm_finOne K, sq_abs]
    have hAKB : (A * K - B) 0 0 = K 0 0 - 1 := by simp [A, B]
    rw [hAKB]
  have hstrict_gt_one : ∀ K : Matrix (Fin 1) (Fin 1) ℝ, K ≠ 1 →
      robustLsOffsetObjective A B lam 1 1 < robustLsOffsetObjective A B lam 1 K := by
    intro K hKne
    rw [heval_K 1, heval_K K]
    simp only [Matrix.one_apply_eq, sub_self, abs_zero, one_pow, zero_add]
    set k : ℝ := K 0 0
    have hk_ne : k ≠ 1 := fun hk1 ↦ hKne <| by
      ext i j; fin_cases i; fin_cases j; simpa [k] using hk1
    have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h11_sq : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h11_sq]
    rcases lt_trichotomy k 1 with hlt | heq | hgt
    · have hcs : (k + 1) / Real.sqrt 2 ≤ Real.sqrt (k ^ 2 + 1) := by
        rw [div_le_iff₀ hr2_pos]
        by_cases hk1 : k + 1 ≤ 0
        · exact hk1.trans (mul_nonneg (Real.sqrt_nonneg _) hr2_pos.le)
        · refine (sq_le_sq₀ (not_le.mp hk1).le
            (mul_nonneg (Real.sqrt_nonneg _) hr2_pos.le)).mp ?_
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)]
          nlinarith [sq_nonneg (k - 1)]
      have h6_lt : (6 : ℝ) < 5 * Real.sqrt 2 := by
        refine (sq_lt_sq₀ (by norm_num) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hgap : (0 : ℝ) < (1 - 6 / (5 * Real.sqrt 2)) * (1 - k) := by
        refine mul_pos ?_ (sub_pos.mpr hlt)
        rw [sub_pos, div_lt_one (mul_pos (by norm_num) hr2_pos)]
        exact h6_lt
      have hrewrite :
          (1 - k) + (6 / 5 : ℝ) * ((k + 1) / Real.sqrt 2) =
            (6 / 5 : ℝ) * Real.sqrt 2 + (1 - 6 / (5 * Real.sqrt 2)) * (1 - k) := by
        have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp [hr2_pos.ne']
        nlinarith [hr2_sq]
      have habs : |k - 1| = 1 - k := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
      have hmul : (6 / 5 : ℝ) * ((k + 1) / Real.sqrt 2) ≤ (6 / 5 : ℝ) * Real.sqrt (k ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
      linarith
    · exact absurd heq hk_ne
    · have hsq_lt : (2 : ℝ) < k ^ 2 + 1 := by nlinarith
      have hsqrt_lt : Real.sqrt 2 < Real.sqrt (k ^ 2 + 1) := Real.sqrt_lt_sqrt (by norm_num) hsq_lt
      have habs_pos : 0 < |k - 1| := abs_pos.mpr (sub_ne_zero.mpr hk_ne)
      nlinarith
  have h2_min_part1 : IsMinOn (robustLsOffsetObjective A B lam 1) Set.univ 1 := by
    rw [isMinOn_iff]
    intro K _
    by_cases hK : K = 1
    · rw [hK]
    · exact (hstrict_gt_one K hK).le
  have h2_min_part2 : ∀ K : Matrix (Fin 1) (Fin 1) ℝ,
      IsMinOn (robustLsOffsetObjective A B lam 1) Set.univ K → K = 1 := by
    intro K hK
    by_contra hKne
    exact (hstrict_gt_one K hKne).not_ge (hK (Set.mem_univ 1))
  have h01 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  exact ⟨A, B, lam, by norm_num [lam], ⟨h1_min_part1, h1_min_part2⟩,
    ⟨h2_min_part1, h2_min_part2⟩, h01⟩

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_diagonal_two_zero :
    ‖(Matrix.diagonal ![2, (0 : ℝ)]).toEuclideanLin.toContinuousLinearMap‖ = 2 := by
  change ‖(toEuclideanLin.trans LinearMap.toContinuousLinearMap) (Matrix.diagonal ![2, (0 : ℝ)])‖ =
    2
  rw [← l2_opNorm_def, l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> norm_num
  · simpa using norm_le_pi_norm ![2, (0 : ℝ)] 0

/-- **Strict gap witness between matrix Frobenius worst-case supremum and the operator-norm /
vectorized bound on `Fin 2 × Fin 2`**: for `K = diag(2, 0)`, `A = 0`, `B = -1`, and `lam = 1`,
`‖B‖_F = √2`, `‖K‖_F = ‖K‖_{2 → 2} = 2`,
`‖A * K - B‖_F + 1 * √(‖K‖_{2 → 2}^2 + 1) = ‖B‖_F + √5`, and
`A.robustLsMatrixWorstCase B 1 K < ‖B‖_F + √5`. -/
theorem exists_robustLsMatrixWorstCase_strict_lt_opNorm_bound_fin_two :
    open scoped Matrix.Norms.Frobenius in
    ∃ K A B : Matrix (Fin 2) (Fin 2) ℝ,
      ‖K‖ = 2 ∧
        ‖K.toEuclideanLin.toContinuousLinearMap‖ = 2 ∧
        ‖B‖ = Real.sqrt 2 ∧
        ‖A * K - B‖ + 1 * Real.sqrt (‖K.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) =
          ‖B‖ + Real.sqrt 5 ∧
        A.robustLsMatrixWorstCase B 1 K < ‖B‖ + Real.sqrt 5 ∧
        A.robustLsMatrixWorstCase B 1 K <
          ‖A * K - B‖ + 1 * Real.sqrt (‖K.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) := by
  open scoped Matrix.Norms.Frobenius in
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (0 : ℝ)]
  let A : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := -1
  have hK_frob : ‖K‖ = 2 := by
    rw [frobenius_norm_diagonal, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hK_op : ‖K.toEuclideanLin.toContinuousLinearMap‖ = 2 := opNorm_diagonal_two_zero
  have hB_frob : ‖B‖ = Real.sqrt 2 := by
    rw [show B = -1 from rfl, norm_neg, frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp [Fin.sum_univ_two]
    norm_num
  have hAKB : ‖A * K - B‖ = ‖B‖ := by simp [A, B]
  have hrhs :
      ‖A * K - B‖ + 1 * Real.sqrt (‖K.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + 1) =
        ‖B‖ + Real.sqrt 5 := by
    rw [hAKB, hK_op, one_mul]
    norm_num
  have hsup_le : A.robustLsMatrixWorstCase B 1 K ≤ 7 / 2 := by
    refine csSup_le ⟨‖A * K - B‖, 0, 0, by norm_num, by simp⟩ ?_
    rintro r ⟨δA, δB, hle, rfl⟩
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    have hδA_sq : ‖δA‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, δA i j ^ 2 := by
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp
    have hδB_sq : ‖δB‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, δB i j ^ 2 := by
      rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp
    rw [hδA_sq, hδB_sq] at hle
    simp_rw [Fin.sum_univ_two] at hle ⊢
    simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, A, B, K, zero_add, Matrix.sub_apply,
      Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.isValue] at hle ⊢
    norm_num at hle ⊢
    set a := δA 0 0
    set b := δA 1 0
    set p := δB 0 0
    set q := δB 1 0
    set r01 := δB 0 1
    set s := δB 1 1
    have ha2p2 : (2 * a - p) ^ 2 ≤ 5 * (a ^ 2 + p ^ 2) := by
      nlinarith [sq_nonneg (a + 2 * p)]
    have hb2q2 : (2 * b - q) ^ 2 ≤ 5 * (b ^ 2 + q ^ 2) := by
      nlinarith [sq_nonneg (b + 2 * q)]
    have hsum_le : a ^ 2 + b ^ 2 + p ^ 2 + q ^ 2 + r01 ^ 2 + s ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (δA 0 1), sq_nonneg (δA 1 1)]
    have h2ap_abs : |2 * a - p| ≤ 5 / 2 := by
      refine (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp ?_
      rw [sq_abs]
      nlinarith [sq_nonneg b, sq_nonneg q, sq_nonneg r01, sq_nonneg s]
    have h2ap_bound : 2 * (2 * a - p) ≤ 5 := by
      nlinarith [(abs_le.mp h2ap_abs).2]
    have hs_quad : -4 * s ^ 2 - 2 * s ≤ 1 / 4 := by
      nlinarith [sq_nonneg (2 * s + 1 / 2)]
    nlinarith
  have hlt : (7 / 2 : ℝ) < ‖B‖ + Real.sqrt 5 := by
    rw [hB_frob]
    have hsqrt2 : (13 / 10 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt5 : (11 / 5 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨K, A, B, hK_frob, hK_op, hB_frob, hrhs, hsup_le.trans_lt hlt, ?_⟩
  rw [hrhs]
  exact hsup_le.trans_lt hlt

end SeparationWitnesses

end Matrix
