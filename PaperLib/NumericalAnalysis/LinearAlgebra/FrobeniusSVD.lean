module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Trace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Two-Sided Orthogonal Projections, Range Orthonormalization, and Frobenius-Tail SVD Truncation

This module develops two-sided Frobenius orthogonal geometry, unconditional orthonormal column
extraction for arbitrary subspaces and rectangular matrices, and cumulative Frobenius-tail
truncated singular value approximation inside `namespace Matrix`:

1. **Two-sided orthogonal projection and Pythagorean best approximation
   (`Matrix.twoSidedOuterProj`)**:
   Frobenius inner-product adjointness `⟪U * S * Vᴴ, A⟫_𝕜 = ⟪S, Uᴴ * A * V⟫_𝕜` over
   `[RCLike 𝕜]`, idempotence and orthogonal-projection optimality of
   `twoSidedOuterProj U V A = U * Uᴴ * A * V * Vᴴ` when `U.IsUnitaryCols` and `V.IsUnitaryCols`,
   Frobenius norm preservation `‖U * S * Vᴴ‖_F = ‖S‖_F`, contraction bounds, and subspace-inclusion
   reproduction when column and row spaces lie inside the ranges of `U` and `V`.
2. **Unconditional orthonormal range bases (`Matrix.exists_isUnitaryCols_of_submodule`,
   `Matrix.exists_isUnitaryCols_range_eq`)**: extraction of an orthonormal column basis `Q`
   (`Qᴴ * Q = 1`) of exact dimension `Module.finrank 𝕜 W` for any subspace `W ≤ (m → 𝕜)`, and
   rank-revealing thin factorization `A = Q * (Qᴴ * A)` with `Q : Matrix m (Fin A.rank) 𝕜` for
   arbitrary rectangular (including wide) matrices.
3. **Energy identity and two-sided singular-value equivariance**:
   Pythagorean splitting `‖A‖_F^2 = ‖A.truncatedSVD k‖_F^2 + ‖A - A.truncatedSVD k‖_F^2`,
   contractions `‖A.truncatedSVD k‖_F ≤ ‖A‖_F` and `‖A - A.truncatedSVD k‖_F ≤ ‖A‖_F`, exact
   recovery `A.truncatedSVD k = A` for `A.rank ≤ k`, and singular-value/rank invariance under
   two-sided unitary-column multiplication `U * S * Vᴴ`.
4. **Frobenius-tail tolerance SVD (`Matrix.frobeniusTolRank`, `Matrix.frobeniusTolSVD`)**: minimal
   rank `sInf {k | ‖A - A.truncatedSVD k‖_F ≤ ε}`, negative-tolerance guard (`sInf ∅ = 0`),
   zero-tolerance equality with `A.rank`, Mirsky–Eckart–Young Frobenius optimality, two-sided
   unitary-column rank equivariance, and strict-gap matrix commutation
   `(U * S * Vᴴ).truncatedSVD k = U * S.truncatedSVD k * Vᴴ`.
5. **Concrete `Fin` separation and benchmark witnesses**: explicit Frobenius-tail ranks and
   truncations on `diagonal ![4, 3]` across tolerances (`0`, `3`, `5`, `-1`), a wide `2 × 3`
   orthonormal range-basis witness, and a two-sided projection witness.

## Main declarations

- `Matrix.twoSidedOuterProj`, `Matrix.frobenius_inner_mul_conjTranspose_twoSided`,
  `Matrix.IsUnitaryCols.frobenius_norm_twoSided`,
  `Matrix.IsUnitaryCols.frobenius_norm_sq_sub_twoSided`,
  `Matrix.IsUnitaryCols.twoSidedOuterProj_eq_self`.
- `Matrix.exists_isUnitaryCols_of_submodule`, `Matrix.exists_isUnitaryCols_range_eq`.
- `Matrix.IsUnitaryCols.singularValues_mul_conjTranspose`,
  `Matrix.IsUnitaryCols.singularValues_twoSided`, `Matrix.IsUnitaryCols.rank_twoSided`,
  `Matrix.frobenius_norm_sq_truncatedSVD_add_sub`, `Matrix.frobenius_norm_truncatedSVD_le`,
  `Matrix.truncatedSVD_of_rank_le`.
- `Matrix.frobeniusTolRank`, `Matrix.frobeniusTolSVD`, `Matrix.frobeniusTolRank_of_neg`,
  `Matrix.frobeniusTolRank_zero`, `Matrix.frobeniusTolRank_le_iff`,
  `Matrix.frobenius_norm_sub_frobeniusTolSVD_le`, `Matrix.frobenius_norm_frobeniusTolSVD_le`,
  `Matrix.frobeniusTolRank_le_of_rank_le`, `Matrix.frobeniusTolRank_twoSided`,
  `Matrix.IsUnitaryCols.truncatedSVD_twoSided_of_gap`.
- `Matrix.frobeniusTolRank_diag_four_three_*`, `Matrix.frobeniusTolSVD_diag_four_three_three`,
  `Matrix.exists_isUnitaryCols_range_eq_wide_fin_two_three`,
  `Matrix.twoSidedOuterProj_witness_fin_two`.

## References

* Daniel Appelö, Yingda Cheng, *Robust Implicit Adaptive Low Rank Time-Stepping Methods for
  Matrix Differential Equations*, arXiv:2402.05347 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Two-sided orthogonal projections and Frobenius best approximation -/

section TwoSidedOuterProjBasic

variable {𝕜 m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [Semiring 𝕜] [StarRing 𝕜]

/-- The two-sided outer matrix projection `U * Uᴴ * A * V * Vᴴ` onto matrices whose column space
lies in `range U` and row space lies in `range V`. -/
def twoSidedOuterProj (U : Matrix m p 𝕜) (V : Matrix n q 𝕜) (A : Matrix m n 𝕜) :
    Matrix m n 𝕜 :=
  U * Uᴴ * A * V * Vᴴ

/-- Definitional unfolding of `Matrix.twoSidedOuterProj`. -/
theorem twoSidedOuterProj_def (U : Matrix m p 𝕜) (V : Matrix n q 𝕜) (A : Matrix m n 𝕜) :
    twoSidedOuterProj U V A = U * Uᴴ * A * V * Vᴴ := rfl

@[simp, grind =] theorem twoSidedOuterProj_zero (U : Matrix m p 𝕜) (V : Matrix n q 𝕜) :
    twoSidedOuterProj U V 0 = 0 := by simp [twoSidedOuterProj_def]

@[simp, grind =] theorem twoSidedOuterProj_zero_left (V : Matrix n q 𝕜) (A : Matrix m n 𝕜) :
    twoSidedOuterProj (0 : Matrix m p 𝕜) V A = 0 := by simp [twoSidedOuterProj_def]

@[simp, grind =] theorem twoSidedOuterProj_zero_right (U : Matrix m p 𝕜) (A : Matrix m n 𝕜) :
    twoSidedOuterProj U (0 : Matrix n q 𝕜) A = 0 := by simp [twoSidedOuterProj_def]

@[simp, grind =] theorem twoSidedOuterProj_add (U : Matrix m p 𝕜) (V : Matrix n q 𝕜)
    (A B : Matrix m n 𝕜) :
    twoSidedOuterProj U V (A + B) = twoSidedOuterProj U V A + twoSidedOuterProj U V B := by
  simp [twoSidedOuterProj_def, Matrix.mul_add, Matrix.add_mul]

/-- The two-sided projection commutes with conjugate transposition up to swapping `U` and `V`. -/
theorem conjTranspose_twoSidedOuterProj (U : Matrix m p 𝕜) (V : Matrix n q 𝕜)
    (A : Matrix m n 𝕜) :
    (twoSidedOuterProj U V A)ᴴ = twoSidedOuterProj V U Aᴴ := by
  simp [twoSidedOuterProj_def, conjTranspose_mul, Matrix.mul_assoc]

end TwoSidedOuterProjBasic

section TwoSidedOuterProjCore

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- Entrywise scaling compatibility for `Matrix.twoSidedOuterProj` over
`[CommSemiring]` / `[RCLike]`. -/
@[simp, grind =] theorem twoSidedOuterProj_smul (U : Matrix m p 𝕜) (V : Matrix n q 𝕜) (c : 𝕜)
    (A : Matrix m n 𝕜) : twoSidedOuterProj U V (c • A) = c • twoSidedOuterProj U V A := by
  simp [twoSidedOuterProj_def]

/-- **Two-sided Frobenius inner-product adjoint identity over `𝕜 ∈ {ℝ, ℂ}`:**
`⟪U * S * Vᴴ, A⟫_𝕜 = ⟪S, Uᴴ * A * V⟫_𝕜`. -/
theorem frobenius_inner_mul_conjTranspose_twoSided (U : Matrix m p 𝕜) (S : Matrix p q 𝕜)
    (V : Matrix n q 𝕜) (A : Matrix m n 𝕜) :
    ⟪U * S * Vᴴ, A⟫_𝕜 = ⟪S, Uᴴ * A * V⟫_𝕜 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (V * (Sᴴ * Uᴴ) * A).trace
      = (V * (Sᴴ * (Uᴴ * A))).trace := by simp only [Matrix.mul_assoc]
    _ = ((Sᴴ * (Uᴴ * A)) * V).trace := trace_mul_comm V _
    _ = (Sᴴ * (Uᴴ * A * V)).trace := by simp only [Matrix.mul_assoc]

/-- Column-space inclusion `range X.mulVecLin ≤ range U.mulVecLin` is equivalent to factoring
`X = U * C` over any field. -/
theorem range_mulVecLin_le_iff_exists_mul {K m₀ n₀ p₀ : Type*} [Field K] [Fintype n₀]
    [Fintype p₀] (X : Matrix m₀ n₀ K) (U : Matrix m₀ p₀ K) :
    LinearMap.range X.mulVecLin ≤ LinearMap.range U.mulVecLin ↔
      ∃ C : Matrix p₀ n₀ K, X = U * C := by
  classical
  constructor
  · intro hrange
    have hcol : ∀ j : n₀, ∃ c : p₀ → K, U *ᵥ c = X *ᵥ Pi.single j 1 := fun j ↦ by
      have hj : X.mulVecLin (Pi.single j 1) ∈ LinearMap.range U.mulVecLin :=
        hrange ⟨Pi.single j 1, rfl⟩
      simpa only [LinearMap.mem_range, mulVecLin_apply] using hj
    choose c hc using hcol
    refine ⟨Matrix.of fun i j ↦ c j i, ?_⟩
    ext i j
    have hij := congr_fun (hc j) i
    simp only [mulVec_single, MulOpposite.op_one, one_smul] at hij
    change (U *ᵥ c j) i = X i j at hij
    simpa only [Matrix.mul_apply, of_apply, mulVec, dotProduct] using hij.symm
  · rintro ⟨C, rfl⟩ y ⟨x, rfl⟩
    refine ⟨C *ᵥ x, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec]

variable [DecidableEq p] [DecidableEq q]

/-- Left-orthonormal column absorption: if `U.IsUnitaryCols` and
`range X.mulVecLin ≤ range U.mulVecLin`, then `U * Uᴴ * X = X`. -/
theorem IsUnitaryCols.mul_conjTranspose_mul_eq_self {U : Matrix m p 𝕜} (hU : U.IsUnitaryCols)
    {X : Matrix m n 𝕜} (hcol : LinearMap.range X.mulVecLin ≤ LinearMap.range U.mulVecLin) :
    U * Uᴴ * X = X := by
  obtain ⟨C, rfl⟩ := (range_mulVecLin_le_iff_exists_mul X U).mp hcol
  calc U * Uᴴ * (U * C) = U * ((Uᴴ * U) * C) := by simp only [Matrix.mul_assoc]
    _ = U * C := by rw [isUnitaryCols_iff.mp hU, Matrix.one_mul]

/-- Right-orthonormal row absorption: if `V.IsUnitaryCols` and
`range Xᴴ.mulVecLin ≤ range V.mulVecLin`, then `X * V * Vᴴ = X`. -/
theorem IsUnitaryCols.mul_mul_conjTranspose_eq_self {V : Matrix n q 𝕜} (hV : V.IsUnitaryCols)
    {X : Matrix m n 𝕜} (hrow : LinearMap.range Xᴴ.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    X * V * Vᴴ = X := by
  have hconj := hV.mul_conjTranspose_mul_eq_self hrow
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using
    congrArg conjTranspose hconj

/-- **Two-sided subspace reproduction**: if `U` and `V` have unitary columns spanning the column
and row spaces of `X`, then `twoSidedOuterProj U V X = X`. -/
theorem IsUnitaryCols.twoSidedOuterProj_eq_self {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) {X : Matrix m n 𝕜}
    (hcol : LinearMap.range X.mulVecLin ≤ LinearMap.range U.mulVecLin)
    (hrow : LinearMap.range Xᴴ.mulVecLin ≤ LinearMap.range V.mulVecLin) :
    twoSidedOuterProj U V X = X := by
  rw [twoSidedOuterProj_def, hU.mul_conjTranspose_mul_eq_self hcol,
    hV.mul_mul_conjTranspose_eq_self hrow]

/-- Matrices factored as `U * S * Vᴴ` are fixed by `twoSidedOuterProj U V`. -/
theorem IsUnitaryCols.twoSidedOuterProj_mul_conjTranspose {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜) :
    twoSidedOuterProj U V (U * S * Vᴴ) = U * S * Vᴴ := by
  rw [twoSidedOuterProj_def]
  calc U * Uᴴ * (U * S * Vᴴ) * V * Vᴴ
      = U * (Uᴴ * U) * S * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = U * S * Vᴴ := by
        rw [isUnitaryCols_iff.mp hU, isUnitaryCols_iff.mp hV, Matrix.mul_one, Matrix.mul_one]

/-- Idempotence of `twoSidedOuterProj U V` for unitary-column `U, V`. -/
theorem IsUnitaryCols.twoSidedOuterProj_idem {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (A : Matrix m n 𝕜) :
    twoSidedOuterProj U V (twoSidedOuterProj U V A) = twoSidedOuterProj U V A := by
  simpa only [twoSidedOuterProj_def, Matrix.mul_assoc] using
    hU.twoSidedOuterProj_mul_conjTranspose hV (Uᴴ * A * V)

/-- Compressing `twoSidedOuterProj U V A` back to `(Uᴴ * · * V)` recovers `Uᴴ * A * V`. -/
theorem IsUnitaryCols.conjTranspose_mul_twoSidedOuterProj_mul {U : Matrix m p 𝕜}
    {V : Matrix n q 𝕜} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (A : Matrix m n 𝕜) :
    Uᴴ * twoSidedOuterProj U V A * V = Uᴴ * A * V := by
  rw [twoSidedOuterProj_def]
  calc Uᴴ * (U * Uᴴ * A * V * Vᴴ) * V
      = (Uᴴ * U) * (Uᴴ * A * V) * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
    _ = Uᴴ * A * V := by
        rw [isUnitaryCols_iff.mp hU, isUnitaryCols_iff.mp hV, Matrix.one_mul, Matrix.mul_one]

/-- **Frobenius inner-product orthogonality** of the two-sided projection residual `A - Π(A)` to
every factored matrix `U * S * Vᴴ`. -/
theorem IsUnitaryCols.frobenius_inner_sub_twoSidedOuterProj {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (A : Matrix m n 𝕜) (S : Matrix p q 𝕜) :
    ⟪A - twoSidedOuterProj U V A, U * S * Vᴴ⟫_𝕜 = 0 := by
  rw [← inner_conj_symm, frobenius_inner_mul_conjTranspose_twoSided, Matrix.mul_sub,
    Matrix.sub_mul, hU.conjTranspose_mul_twoSidedOuterProj_mul hV, sub_self, inner_zero_right,
    map_zero]

/-- **Two-sided unitary Frobenius norm preservation:** `‖U * S * Vᴴ‖_F = ‖S‖_F`. -/
theorem IsUnitaryCols.frobenius_norm_twoSided {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜) :
    ‖U * S * Vᴴ‖ = ‖S‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hin : ⟪U * S * Vᴴ, U * S * Vᴴ⟫_𝕜 = ⟪S, S⟫_𝕜 := by
    rw [frobenius_inner_mul_conjTranspose_twoSided]
    have hid : Uᴴ * (U * S * Vᴴ) * V = S := by
      calc Uᴴ * (U * S * Vᴴ) * V
          = (Uᴴ * U) * S * (Vᴴ * V) := by simp only [Matrix.mul_assoc]
        _ = S := by
            rw [isUnitaryCols_iff.mp hU, isUnitaryCols_iff.mp hV, Matrix.one_mul, Matrix.mul_one]
    rw [hid]
  have hre := congrArg RCLike.re hin
  simpa only [inner_self_eq_norm_sq] using hre

/-- Pythagorean decomposition of `‖A‖_F^2` along `twoSidedOuterProj U V`. -/
theorem IsUnitaryCols.frobenius_norm_sq_add_sub_twoSidedOuterProj {U : Matrix m p 𝕜}
    {V : Matrix n q 𝕜} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ‖twoSidedOuterProj U V A‖ ^ 2 + ‖A - twoSidedOuterProj U V A‖ ^ 2 := by
  have hsplit :
      A = twoSidedOuterProj U V A + (A - twoSidedOuterProj U V A) := (add_sub_cancel _ _).symm
  have horth : ⟪twoSidedOuterProj U V A, A - twoSidedOuterProj U V A⟫_𝕜 = 0 := by
    rw [← inner_conj_symm]
    have horth0 := hU.frobenius_inner_sub_twoSidedOuterProj hV A (Uᴴ * A * V)
    have hproj : U * (Uᴴ * A * V) * Vᴴ = twoSidedOuterProj U V A := by
      simp only [twoSidedOuterProj_def, Matrix.mul_assoc]
    rw [hproj] at horth0
    rw [horth0, map_zero]
  conv_lhs => rw [hsplit]
  rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- Two-sided projection is a Frobenius contraction: `‖twoSidedOuterProj U V A‖_F ≤ ‖A‖_F`. -/
theorem IsUnitaryCols.frobenius_norm_twoSidedOuterProj_le {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (A : Matrix m n 𝕜) :
    ‖twoSidedOuterProj U V A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hU.frobenius_norm_sq_add_sub_twoSidedOuterProj hV A]
  linarith [sq_nonneg ‖A - twoSidedOuterProj U V A‖]

/-- Complementary two-sided projection is a Frobenius contraction:
`‖A - twoSidedOuterProj U V A‖_F ≤ ‖A‖_F`. -/
theorem IsUnitaryCols.frobenius_norm_sub_twoSidedOuterProj_le {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (A : Matrix m n 𝕜) :
    ‖A - twoSidedOuterProj U V A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hU.frobenius_norm_sq_add_sub_twoSidedOuterProj hV A]
  linarith [sq_nonneg ‖twoSidedOuterProj U V A‖]

/-- **Pythagorean best-approximation identity on `W_{U, V}`:**
`‖A - U * S * Vᴴ‖_F^2 = ‖A - twoSidedOuterProj U V A‖_F^2 + ‖Uᴴ * A * V - S‖_F^2`. -/
theorem IsUnitaryCols.frobenius_norm_sq_sub_twoSided {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (A : Matrix m n 𝕜) (S : Matrix p q 𝕜) :
    ‖A - U * S * Vᴴ‖ ^ 2 = ‖A - twoSidedOuterProj U V A‖ ^ 2 + ‖Uᴴ * A * V - S‖ ^ 2 := by
  have hsplit :
      A - U * S * Vᴴ = (A - twoSidedOuterProj U V A) + U * (Uᴴ * A * V - S) * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, twoSidedOuterProj_def]
    simp only [Matrix.mul_assoc]
    abel
  have horth : ⟪A - twoSidedOuterProj U V A, U * (Uᴴ * A * V - S) * Vᴴ⟫_𝕜 = 0 :=
    hU.frobenius_inner_sub_twoSidedOuterProj hV A (Uᴴ * A * V - S)
  rw [hsplit, norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero,
    hU.frobenius_norm_twoSided hV]

/-- **Frobenius optimality of `twoSidedOuterProj U V`:**
`‖A - twoSidedOuterProj U V A‖_F ≤ ‖A - U * S * Vᴴ‖_F`. -/
theorem IsUnitaryCols.frobenius_norm_sub_twoSidedOuterProj_le_sub {U : Matrix m p 𝕜}
    {V : Matrix n q 𝕜} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (A : Matrix m n 𝕜)
    (S : Matrix p q 𝕜) :
    ‖A - twoSidedOuterProj U V A‖ ≤ ‖A - U * S * Vᴴ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hU.frobenius_norm_sq_sub_twoSided hV A S]
  linarith [sq_nonneg ‖Uᴴ * A * V - S‖]

end TwoSidedOuterProjCore

/-! ### 2. Unconditional orthonormal basis extraction for subspaces and matrices -/

section UnconditionalOrthonormalBasis

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- **Unconditional orthonormal column extraction for arbitrary subspaces:** any submodule
`W ≤ (m → 𝕜)` admits a matrix `Q : Matrix m (Fin (Module.finrank 𝕜 W)) 𝕜` with unitary columns
(`Qᴴ * Q = 1`) whose column space `LinearMap.range Q.mulVecLin` equals `W`. -/
theorem exists_isUnitaryCols_of_submodule (W : Submodule 𝕜 (m → 𝕜)) :
    ∃ Q : Matrix m (Fin (Module.finrank 𝕜 W)) 𝕜,
      Q.IsUnitaryCols ∧ LinearMap.range Q.mulVecLin = W := by
  classical
  let e : (m → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 m := (WithLp.linearEquiv 2 𝕜 (m → 𝕜)).symm
  let S : Submodule 𝕜 (EuclideanSpace 𝕜 m) := Submodule.map e.toLinearMap W
  have hfin : Module.finrank 𝕜 S = Module.finrank 𝕜 W := e.finrank_map_eq W
  let b := stdOrthonormalBasis 𝕜 S
  let bW : Fin (Module.finrank 𝕜 W) → S := fun j ↦ b (Fin.cast hfin.symm j)
  let Q : Matrix m (Fin (Module.finrank 𝕜 W)) 𝕜 := Matrix.of fun i j ↦ (bW j).val.ofLp i
  refine ⟨Q, ?_, ?_⟩
  · rw [isUnitaryCols_iff]
    ext j k
    have hinner : (Qᴴ * Q) j k = ⟪(bW j).val, (bW k).val⟫_𝕜 := by
      simp only [Matrix.mul_apply, conjTranspose_apply, Q, of_apply,
        PiLp.inner_apply, RCLike.inner_apply', RCLike.star_def]
    have hb_eq : ⟪(bW j).val, (bW k).val⟫_𝕜 = ⟪bW j, bW k⟫_𝕜 := rfl
    rw [hinner, hb_eq, orthonormal_iff_ite.mp b.orthonormal]
    simp [Matrix.one_apply]
  · have hmulVec (c : Fin (Module.finrank 𝕜 W) → 𝕜) :
        Q *ᵥ c = ∑ j : Fin (Module.finrank 𝕜 W), c j • (bW j).val.ofLp := by
      ext i
      simp only [mulVec, dotProduct, Q, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    ext w
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨c, rfl⟩
      rw [hmulVec]
      refine Submodule.sum_mem W fun j _ ↦ Submodule.smul_mem W _ ?_
      obtain ⟨w₀, hw₀, hw₀_eq⟩ := (bW j).property
      have hw₀_coe : (bW j).val.ofLp = w₀ := by simpa [e] using congrArg WithLp.ofLp hw₀_eq.symm
      rwa [hw₀_coe]
    · intro hw
      let xS : S := ⟨e w, Submodule.mem_map_of_mem hw⟩
      have hrepr : xS = ∑ j' : Fin (Module.finrank 𝕜 S), ⟪b j', xS⟫_𝕜 • b j' :=
        (b.sum_repr' xS).symm
      let c : Fin (Module.finrank 𝕜 W) → 𝕜 := fun j ↦ ⟪bW j, xS⟫_𝕜
      refine ⟨c, ?_⟩
      rw [hmulVec]
      have hreindex : (∑ j : Fin (Module.finrank 𝕜 W), c j • (bW j).val) = e w := by
        calc (∑ j : Fin (Module.finrank 𝕜 W), c j • (bW j).val)
            = (∑ j : Fin (Module.finrank 𝕜 W),
                ⟪b (Fin.cast hfin.symm j), xS⟫_𝕜 • (b (Fin.cast hfin.symm j)).val) := rfl
          _ = ∑ j' : Fin (Module.finrank 𝕜 S), ⟪b j', xS⟫_𝕜 • (b j').val :=
              Fintype.sum_equiv (finCongr hfin.symm) _ _ fun _ ↦ rfl
          _ = xS.val := by
              simpa only [Submodule.coe_sum, SetLike.val_smul] using
                congrArg Subtype.val hrepr.symm
          _ = e w := rfl
      simpa [e] using congrArg WithLp.ofLp hreindex

/-- **Unconditional rank-revealing orthonormal range basis:** for EVERY matrix `A : Matrix m n 𝕜`
(with no `|n| ≤ |m|` assumption), there exists `Q : Matrix m (Fin A.rank) 𝕜` with unitary
columns, matching column space, and exact thin reconstruction `Q * (Qᴴ * A) = A`. -/
theorem exists_isUnitaryCols_range_eq (A : Matrix m n 𝕜) :
    ∃ Q : Matrix m (Fin A.rank) 𝕜,
      Q.IsUnitaryCols ∧
      LinearMap.range Q.mulVecLin = LinearMap.range A.mulVecLin ∧
      Q * (Qᴴ * A) = A := by
  have h := exists_isUnitaryCols_of_submodule (LinearMap.range A.mulVecLin)
  rw [A.finrank_range_mulVecLin] at h
  obtain ⟨Q, hQ, hrange⟩ := h
  refine ⟨Q, hQ, hrange, ?_⟩
  rw [← Matrix.mul_assoc]
  exact hQ.mul_conjTranspose_mul_eq_self (le_of_eq hrange.symm)

end UnconditionalOrthonormalBasis

/-! ### 3. Singular-value invariance and Frobenius Pythagorean truncation identity -/

section SingularValueAndEnergy

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq p] [DecidableEq q]

omit [DecidableEq p] in
/-- **Right unitary-column singular-value invariance:** if `V.IsUnitaryCols`, then
`(S * Vᴴ).toEuclideanLin.singularValues = S.toEuclideanLin.singularValues`. -/
theorem IsUnitaryCols.singularValues_mul_conjTranspose [DecidableEq n] {V : Matrix n q 𝕜}
    (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜) :
    (S * Vᴴ).toEuclideanLin.singularValues = S.toEuclideanLin.singularValues := by
  classical
  rw [← LinearMap.singularValues_adjoint, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_mul, conjTranspose_conjTranspose, hV.singularValues_mul Sᴴ,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- **Two-sided unitary-column singular-value invariance:** if `U.IsUnitaryCols` and
`V.IsUnitaryCols`, then `(U * S * Vᴴ).toEuclideanLin` and `S.toEuclideanLin` have identical
singular values. -/
theorem IsUnitaryCols.singularValues_twoSided [DecidableEq n] {U : Matrix m p 𝕜}
    {V : Matrix n q 𝕜} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜) :
    (U * S * Vᴴ).toEuclideanLin.singularValues = S.toEuclideanLin.singularValues := by
  rw [Matrix.mul_assoc, hU.singularValues_mul, hV.singularValues_mul_conjTranspose]

/-- **Two-sided unitary-column rank preservation:** if `U.IsUnitaryCols` and `V.IsUnitaryCols`,
then `(U * S * Vᴴ).rank = S.rank`. -/
theorem IsUnitaryCols.rank_twoSided {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜) :
    (U * S * Vᴴ).rank = S.rank := by
  classical
  rw [rank_eq_finrank_range_toEuclideanLin, rank_eq_finrank_range_toEuclideanLin,
    ← LinearMap.card_support_singularValues, ← LinearMap.card_support_singularValues,
    hU.singularValues_twoSided hV]

end SingularValueAndEnergy

section TruncatedSVDEnergy

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Truncated SVD Frobenius energy:** `‖A.truncatedSVD k‖_F^2 = ∑_{j < k} σ_j(A)^2`. -/
private theorem frobenius_norm_truncatedSVD_sq (A : Matrix m n 𝕜) (k : ℕ) :
    ‖A.truncatedSVD k‖ ^ 2 = ∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ (j : ℕ) < k),
      ((toEuclideanLin A).singularValues j) ^ 2 := by
  let L := A.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  let e := EuclideanSpace.basisFun n 𝕜
  let f := EuclideanSpace.basisFun m 𝕜
  have hF : ‖A.truncatedSVD k‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
        (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (toEuclideanLin (A.truncatedSVD k)) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e f, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [hF, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v]
  have happly (i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      ‖toEuclideanLin (A.truncatedSVD k) (v i)‖ ^ 2 =
        if (i : ℕ) < k then L.singularValues i ^ 2 else 0 := by
    have htr : toEuclideanLin (A.truncatedSVD k) (v i) = L (V.starProjection (v i)) := by
      simp [truncatedSVD_def, L, V, v]
    rw [htr]
    by_cases hi : (i : ℕ) < k
    · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi),
        L.norm_apply_rightSingularBasis i]
      simp only [hi, ↓reduceIte]
    · have horth : v i ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
      rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero, norm_zero,
        zero_pow two_ne_zero]
      simp only [hi, ↓reduceIte]
  simp_rw [happly, ← Finset.sum_filter]
  have hn : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) = Fintype.card m := finrank_euclideanSpace
  have hle : min (Fintype.card n) (Fintype.card m) ≤ Module.finrank 𝕜 (EuclideanSpace 𝕜 n) :=
    hn ▸ Nat.min_le_left _ _
  symm
  refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hle j) ?_ ?_ ?_ ?_
  · intro j hj _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hj ⊢
    exact hj
  · intro _ _ _ _ _ _ h
    exact Fin.castLE_injective hle h
  · intro i hi hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have him : (i : ℕ) < min (Fintype.card n) (Fintype.card m) := by
      refine lt_min (hn ▸ i.isLt) (lt_of_not_ge fun hge ↦ hne ?_)
      rw [L.singularValues_of_finrank_le_right (hm ▸ hge), zero_pow two_ne_zero]
    exact ⟨⟨i, him⟩, by simp [hi], hne, by ext; rfl⟩
  · intro _ _ _
    rfl

/-- **Pythagorean Frobenius splitting of `Matrix.truncatedSVD`:**
`‖A‖_F^2 = ‖A.truncatedSVD k‖_F^2 + ‖A - A.truncatedSVD k‖_F^2`. -/
theorem frobenius_norm_sq_truncatedSVD_add_sub (A : Matrix m n 𝕜) (k : ℕ) :
    ‖A‖ ^ 2 = ‖A.truncatedSVD k‖ ^ 2 + ‖A - A.truncatedSVD k‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq_singularValues, min_comm, ← Fin.sum_univ_eq_sum_range,
    frobenius_norm_truncatedSVD_sq, frobenius_norm_sub_truncatedSVD_sq]
  simpa only [← not_lt] using
    (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin _))
      (fun j ↦ (j : ℕ) < k) (fun j ↦ ((toEuclideanLin A).singularValues j) ^ 2)).symm

/-- Truncated SVD is a Frobenius contraction: `‖A.truncatedSVD k‖_F ≤ ‖A‖_F`. -/
theorem frobenius_norm_truncatedSVD_le (A : Matrix m n 𝕜) (k : ℕ) :
    ‖A.truncatedSVD k‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_truncatedSVD_add_sub A k]
  linarith [sq_nonneg ‖A - A.truncatedSVD k‖]

/-- Truncated SVD residual never exceeds `‖A‖_F`: `‖A - A.truncatedSVD k‖_F ≤ ‖A‖_F`. -/
theorem frobenius_norm_sub_truncatedSVD_le (A : Matrix m n 𝕜) (k : ℕ) :
    ‖A - A.truncatedSVD k‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_truncatedSVD_add_sub A k]
  linarith [sq_nonneg ‖A.truncatedSVD k‖]

/-- Whenever `A.rank ≤ k`, `A.truncatedSVD k = A`. -/
theorem truncatedSVD_of_rank_le {A : Matrix m n 𝕜} {k : ℕ} (hk : A.rank ≤ k) :
    A.truncatedSVD k = A := by
  have hsq : ‖A - A.truncatedSVD k‖ ^ 2 = 0 := by
    rw [frobenius_norm_sub_truncatedSVD_sq]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_ge : A.rank ≤ (j : ℕ) := hk.trans (Finset.mem_filter.mp hj).2
    have hzero : (toEuclideanLin A).singularValues j = 0 := by
      rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin]
      exact hj_ge
    rw [hzero, zero_pow two_ne_zero]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm

/-- At exact rank, `A.truncatedSVD A.rank = A`. -/
theorem truncatedSVD_rank (A : Matrix m n 𝕜) : A.truncatedSVD A.rank = A :=
  truncatedSVD_of_rank_le le_rfl

end TruncatedSVDEnergy

/-! ### 4. Frobenius-tail tolerance rank and SVD approximation -/

section FrobeniusTolSVD

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Minimal rank `sInf {k : ℕ | ‖A - A.truncatedSVD k‖_F ≤ ε}` achieving Frobenius tail error at
most `ε`. For `ε < 0`, the defining set is empty and the totalized `Nat.sInf` returns `0`
(`Matrix.frobeniusTolRank_of_neg`). -/
noncomputable def frobeniusTolRank (A : Matrix m n 𝕜) (ε : ℝ) : ℕ :=
  sInf {k : ℕ | ‖A - A.truncatedSVD k‖ ≤ ε}

/-- Cumulative Frobenius-tail truncated SVD `A.truncatedSVD (A.frobeniusTolRank ε)`. -/
noncomputable def frobeniusTolSVD (A : Matrix m n 𝕜) (ε : ℝ) : Matrix m n 𝕜 :=
  A.truncatedSVD (A.frobeniusTolRank ε)

/-- Definitional unfolding of `Matrix.frobeniusTolRank`. -/
theorem frobeniusTolRank_def (A : Matrix m n 𝕜) (ε : ℝ) :
    A.frobeniusTolRank ε = sInf {k : ℕ | ‖A - A.truncatedSVD k‖ ≤ ε} := rfl

/-- Definitional unfolding of `Matrix.frobeniusTolSVD`. -/
theorem frobeniusTolSVD_def (A : Matrix m n 𝕜) (ε : ℝ) :
    A.frobeniusTolSVD ε = A.truncatedSVD (A.frobeniusTolRank ε) := rfl

/-- Totalized-value guard: for `ε < 0`, `A.frobeniusTolRank ε = 0`. -/
theorem frobeniusTolRank_of_neg (A : Matrix m n 𝕜) {ε : ℝ} (hε : ε < 0) :
    A.frobeniusTolRank ε = 0 := by
  rw [frobeniusTolRank_def]
  have hempty : {k : ℕ | ‖A - A.truncatedSVD k‖ ≤ ε} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact hε.trans_le (norm_nonneg _)
  rw [hempty, Nat.sInf_empty]

/-- Totalized-value guard: for `ε < 0`, `A.frobeniusTolSVD ε = 0`. -/
theorem frobeniusTolSVD_of_neg (A : Matrix m n 𝕜) {ε : ℝ} (hε : ε < 0) :
    A.frobeniusTolSVD ε = 0 := by
  rw [frobeniusTolSVD_def, frobeniusTolRank_of_neg A hε, truncatedSVD_zero]

/-- The zero matrix has Frobenius tolerance rank `0` for every `ε : ℝ`. -/
@[simp, grind =] theorem frobeniusTolRank_zero_matrix (ε : ℝ) :
    (0 : Matrix m n 𝕜).frobeniusTolRank ε = 0 := by
  by_cases hε : ε < 0
  · exact frobeniusTolRank_of_neg 0 hε
  · rw [frobeniusTolRank_def]
    refine Nat.eq_zero_of_le_zero (Nat.sInf_le ?_)
    simpa [truncatedSVD_zero] using not_lt.mp hε

/-- The Frobenius-tail truncated SVD of the zero matrix is `0` for every `ε : ℝ`. -/
@[simp, grind =] theorem frobeniusTolSVD_zero_matrix (ε : ℝ) :
    (0 : Matrix m n 𝕜).frobeniusTolSVD ε = 0 := by
  rw [frobeniusTolSVD_def, frobeniusTolRank_zero_matrix, truncatedSVD_zero]

private lemma frobenius_norm_sub_truncatedSVD_anti (A : Matrix m n 𝕜) :
    Antitone fun k ↦ ‖A - A.truncatedSVD k‖ := fun k₁ k₂ hle ↦ by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_truncatedSVD_sq, frobenius_norm_sub_truncatedSVD_sq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hle.trans hj

private lemma frobeniusTolRank_set_nonempty (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    {k : ℕ | ‖A - A.truncatedSVD k‖ ≤ ε}.Nonempty :=
  ⟨A.rank, by simpa only [Set.mem_ofPred_eq, truncatedSVD_rank, sub_self, norm_zero] using hε⟩

/-- For every `ε : ℝ`, `A.frobeniusTolRank ε ≤ A.rank`. -/
theorem frobeniusTolRank_le_rank (A : Matrix m n 𝕜) (ε : ℝ) :
    A.frobeniusTolRank ε ≤ A.rank := by
  by_cases hε : ε < 0
  · rw [frobeniusTolRank_of_neg A hε]; exact Nat.zero_le _
  · refine Nat.sInf_le ?_
    simpa only [Set.mem_ofPred_eq, truncatedSVD_rank, sub_self, norm_zero] using not_lt.mp hε

/-- For every `ε : ℝ`, `A.frobeniusTolRank ε ≤ min (Fintype.card m) (Fintype.card n)`. -/
theorem frobeniusTolRank_le_min_card (A : Matrix m n 𝕜) (ε : ℝ) :
    A.frobeniusTolRank ε ≤ min (Fintype.card m) (Fintype.card n) :=
  (A.frobeniusTolRank_le_rank ε).trans (le_min A.rank_le_card_height A.rank_le_card_width)

/-- For `0 ≤ ε`, `A.frobeniusTolRank ε ≤ k ↔ ‖A - A.truncatedSVD k‖_F ≤ ε`. -/
theorem frobeniusTolRank_le_iff (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    A.frobeniusTolRank ε ≤ k ↔ ‖A - A.truncatedSVD k‖ ≤ ε :=
  ⟨fun hle ↦ (A.frobenius_norm_sub_truncatedSVD_anti hle).trans
    (Nat.sInf_mem (frobeniusTolRank_set_nonempty A hε)),
   fun hk ↦ Nat.sInf_le hk⟩

/-- Strict-threshold characterization for `0 ≤ ε`:
`k < A.frobeniusTolRank ε ↔ ε < ‖A - A.truncatedSVD k‖_F`. -/
theorem lt_frobeniusTolRank_iff (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) :
    k < A.frobeniusTolRank ε ↔ ε < ‖A - A.truncatedSVD k‖ := by
  rw [← not_le, ← not_le, frobeniusTolRank_le_iff A hε k]

/-- For `0 ≤ ε`, `A.frobeniusTolRank ε = 0 ↔ ‖A‖_F ≤ ε`. -/
theorem frobeniusTolRank_eq_zero_iff (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    A.frobeniusTolRank ε = 0 ↔ ‖A‖ ≤ ε := by
  rw [← Nat.le_zero, frobeniusTolRank_le_iff A hε 0, truncatedSVD_zero, sub_zero]

/-- At zero tolerance, `A.frobeniusTolRank 0 = A.rank`. -/
@[simp, grind =] theorem frobeniusTolRank_zero (A : Matrix m n 𝕜) :
    A.frobeniusTolRank 0 = A.rank := by
  refine le_antisymm (A.frobeniusTolRank_le_rank 0) ?_
  by_contra hlt
  have hlt' : A.frobeniusTolRank 0 < A.rank := Nat.lt_of_not_ge hlt
  have hmin : A.frobeniusTolRank 0 < min (Fintype.card n) (Fintype.card m) :=
    hlt'.trans_le (le_min A.rank_le_card_width A.rank_le_card_height)
  let j₀ : Fin (min (Fintype.card n) (Fintype.card m)) := ⟨A.frobeniusTolRank 0, hmin⟩
  have hσ_pos : 0 < (toEuclideanLin A).singularValues j₀ := by
    refine lt_of_le_of_ne (LinearMap.singularValues_nonneg _ _) fun h0 ↦ ?_
    have hj_ge := (LinearMap.singularValues_eq_zero_iff_le_finrank_range
      (toEuclideanLin A)).mp h0.symm
    rw [← rank_eq_finrank_range_toEuclideanLin] at hj_ge
    exact hlt'.not_ge hj_ge
  have hzero : ‖A - A.truncatedSVD (A.frobeniusTolRank 0)‖ ≤ 0 :=
    (frobeniusTolRank_le_iff A le_rfl _).mp le_rfl
  have hsq_pos : 0 < ‖A - A.truncatedSVD (A.frobeniusTolRank 0)‖ ^ 2 := by
    rw [frobenius_norm_sub_truncatedSVD_sq]
    have hj₀_mem : j₀ ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ A.frobeniusTolRank 0 ≤ (j : ℕ)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, le_rfl⟩
    have hle : ((toEuclideanLin A).singularValues j₀) ^ 2 ≤
        ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
            A.frobeniusTolRank 0 ≤ (j : ℕ)),
          ((toEuclideanLin A).singularValues j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦
        ((toEuclideanLin A).singularValues j) ^ 2) (fun _ _ ↦ sq_nonneg _) hj₀_mem
    exact lt_of_lt_of_le (sq_pos_of_pos hσ_pos) hle
  nlinarith [norm_nonneg (A - A.truncatedSVD (A.frobeniusTolRank 0))]

/-- At zero tolerance, `A.frobeniusTolSVD 0 = A`. -/
@[simp, grind =] theorem frobeniusTolSVD_zero (A : Matrix m n 𝕜) :
    A.frobeniusTolSVD 0 = A := by
  rw [frobeniusTolSVD_def, frobeniusTolRank_zero, truncatedSVD_rank]

/-- **Accuracy bound for `frobeniusTolSVD`:** for `0 ≤ ε`, `‖A - A.frobeniusTolSVD ε‖_F ≤ ε`. -/
theorem frobenius_norm_sub_frobeniusTolSVD_le (A : Matrix m n 𝕜) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖A - A.frobeniusTolSVD ε‖ ≤ ε :=
  (frobeniusTolRank_le_iff A hε (A.frobeniusTolRank ε)).mp le_rfl

/-- Unconditional residual contraction: `‖A - A.frobeniusTolSVD ε‖_F ≤ ‖A‖_F`. -/
theorem frobenius_norm_sub_frobeniusTolSVD_le_norm (A : Matrix m n 𝕜) (ε : ℝ) :
    ‖A - A.frobeniusTolSVD ε‖ ≤ ‖A‖ :=
  frobenius_norm_sub_truncatedSVD_le A (A.frobeniusTolRank ε)

/-- Unconditional norm contraction: `‖A.frobeniusTolSVD ε‖_F ≤ ‖A‖_F`. -/
theorem frobenius_norm_frobeniusTolSVD_le (A : Matrix m n 𝕜) (ε : ℝ) :
    ‖A.frobeniusTolSVD ε‖ ≤ ‖A‖ :=
  frobenius_norm_truncatedSVD_le A (A.frobeniusTolRank ε)

/-- Rank bound: `(A.frobeniusTolSVD ε).rank ≤ A.frobeniusTolRank ε`. -/
theorem rank_frobeniusTolSVD_le (A : Matrix m n 𝕜) (ε : ℝ) :
    (A.frobeniusTolSVD ε).rank ≤ A.frobeniusTolRank ε :=
  rank_truncatedSVD_le A (A.frobeniusTolRank ε)

/-- Tolerance antitonicity: if `0 ≤ ε₁ ≤ ε₂`, then
`A.frobeniusTolRank ε₂ ≤ A.frobeniusTolRank ε₁`. -/
theorem frobeniusTolRank_anti (A : Matrix m n 𝕜) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hle : ε₁ ≤ ε₂) :
    A.frobeniusTolRank ε₂ ≤ A.frobeniusTolRank ε₁ :=
  (frobeniusTolRank_le_iff A (hε₁.trans hle) _).mpr
    ((A.frobenius_norm_sub_frobeniusTolSVD_le hε₁).trans hle)

/-- **Mirsky–Eckart–Young rank minimality for `frobeniusTolRank`:** if `Q` approximates `A`
within Frobenius error `‖A - Q‖_F ≤ ε`, then `A.frobeniusTolRank ε ≤ Q.rank`. -/
theorem frobeniusTolRank_le_of_rank_le {A Q : Matrix m n 𝕜} {ε : ℝ} (hQ : ‖A - Q‖ ≤ ε) :
    A.frobeniusTolRank ε ≤ Q.rank := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hQ
  rw [frobeniusTolRank_le_iff A hε Q.rank]
  refine (sq_le_sq₀ (norm_nonneg _) hε).mp ?_
  rw [frobenius_norm_sub_truncatedSVD_sq]
  exact (sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A le_rfl).trans
    (pow_le_pow_left₀ (norm_nonneg _) hQ 2)

end FrobeniusTolSVD

section TwoSidedEquivarianceNorm

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq p] [DecidableEq q]

/-- Frobenius residual error of factored core truncation: for `0 ≤ ε`,
`‖U * S * Vᴴ - U * S.frobeniusTolSVD ε * Vᴴ‖_F ≤ ε`. -/
theorem IsUnitaryCols.frobenius_norm_sub_mul_frobeniusTolSVD_le {U : Matrix m p 𝕜}
    {V : Matrix n q 𝕜} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ‖U * S * Vᴴ - U * S.frobeniusTolSVD ε * Vᴴ‖ ≤ ε := by
  have hdiff : U * S * Vᴴ - U * S.frobeniusTolSVD ε * Vᴴ = U * (S - S.frobeniusTolSVD ε) * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff, hU.frobenius_norm_twoSided hV]
  exact S.frobenius_norm_sub_frobeniusTolSVD_le hε

end TwoSidedEquivarianceNorm

section TwoSidedEquivarianceCfc

private lemma cfc_zero_of_map_zero' {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {f : ℝ → ℝ} (hf : f 0 = 0) :
    cfc f (0 : Matrix n n 𝕜) = 0 := by
  have h0 : (0 : Matrix n n 𝕜).IsHermitian := isHermitian_zero
  rw [h0.cfc_eq, IsHermitian.cfc]
  have heig : ∀ j : n, f (h0.eigenvalues j) = 0 := fun j ↦ by
    have : Nontrivial (Matrix n n 𝕜) := ⟨0, 1, fun h ↦ by simpa using congr_fun₂ h j j⟩
    have hzero : h0.eigenvalues j = 0 := by
      simpa [spectrum.zero_eq] using h0.eigenvalues_mem_spectrum_real j
    rw [hzero, hf]
  have hdiag : diagonal (RCLike.ofReal ∘ f ∘ h0.eigenvalues) = (0 : Matrix n n 𝕜) := by
    ext i j; simp [diagonal, heig]
  rw [hdiag, map_zero]

private lemma cfc_conj_isUnitaryCols {𝕜 n q : Type*} [RCLike 𝕜] [Fintype n] [Fintype q]
    [DecidableEq n] [DecidableEq q] {V : Matrix n q 𝕜} {D : Matrix q q 𝕜}
    (hV : V.IsUnitaryCols) (hD : D.IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    cfc f (V * D * Vᴴ) = V * cfc f D * Vᴴ := by
  have hM : (V * D * Vᴴ).IsHermitian := isHermitian_mul_mul_conjTranspose V hD
  have hV_inter : (V * D * Vᴴ) * V = V * D := by
    rw [Matrix.mul_assoc V D Vᴴ, Matrix.mul_assoc V (D * Vᴴ) V, Matrix.mul_assoc D Vᴴ V,
      isUnitaryCols_iff.mp hV, Matrix.mul_one]
  have hcomp_inter : (V * D * Vᴴ) * (1 - V * Vᴴ) = (1 - V * Vᴴ) * (0 : Matrix n n 𝕜) := by
    rw [Matrix.mul_zero, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (V * D * Vᴴ) V Vᴴ,
      hV_inter, sub_self]
  have h1 : cfc f (V * D * Vᴴ) * V = V * cfc f D :=
    Matrix.IsHermitian.cfc_mul_eq_mul_cfc hM hD hV_inter f
  have h2 : cfc f (V * D * Vᴴ) * (1 - V * Vᴴ) = 0 := by
    rw [Matrix.IsHermitian.cfc_mul_eq_mul_cfc hM isHermitian_zero hcomp_inter f,
      cfc_zero_of_map_zero' hf0, Matrix.mul_zero]
  calc cfc f (V * D * Vᴴ)
      = cfc f (V * D * Vᴴ) * (V * Vᴴ) + cfc f (V * D * Vᴴ) * (1 - V * Vᴴ) := by
          rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    _ = V * cfc f D * Vᴴ := by rw [h2, add_zero, ← Matrix.mul_assoc, h1]

end TwoSidedEquivarianceCfc

section TwoSidedEquivarianceSVD

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n p q : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq n] [DecidableEq p] [DecidableEq q]

/-- **Two-sided unitary-column invariance of Frobenius residual error:** for every `k : ℕ`,
`‖(U * S * Vᴴ) - (U * S * Vᴴ).truncatedSVD k‖_F = ‖S - S.truncatedSVD k‖_F`. -/
theorem IsUnitaryCols.frobenius_norm_sub_truncatedSVD_twoSided {U : Matrix m p 𝕜}
    {V : Matrix n q 𝕜} (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜)
    (k : ℕ) :
    ‖U * S * Vᴴ - (U * S * Vᴴ).truncatedSVD k‖ = ‖S - S.truncatedSVD k‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_truncatedSVD_sq, frobenius_norm_sub_truncatedSVD_sq,
    hU.singularValues_twoSided hV]
  have hsum (r : ℕ) :
      (∑ j ∈ Finset.univ.filter (fun j : Fin r ↦ k ≤ (j : ℕ)),
        ((toEuclideanLin S).singularValues j) ^ 2) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min r S.rank) ↦ k ≤ (j : ℕ)),
        ((toEuclideanLin S).singularValues j) ^ 2 := by
    by_cases hle : min r S.rank = r
    · rw [hle]
    · have hrank_le : S.rank ≤ r := le_of_lt (lt_of_not_ge fun hge ↦ hle (min_eq_left hge))
      rw [min_eq_right hrank_le]
      symm
      refine Finset.sum_bij_ne_zero (fun j _ _ ↦ Fin.castLE hrank_le j) ?_ ?_ ?_ ?_
      · intro j hj _
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] using hj
      · intro _ _ _ _ _ _ h
        exact Fin.castLE_injective hrank_le h
      · intro j hj hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hlt : (j : ℕ) < S.rank := by
          by_contra hge
          have hz : (toEuclideanLin S).singularValues j = 0 := by
            rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
              ← rank_eq_finrank_range_toEuclideanLin]
            exact not_lt.mp hge
          exact hne (by rw [hz, zero_pow two_ne_zero])
        exact ⟨⟨j, hlt⟩, by simp [hj], hne, by ext; rfl⟩
      · intro _ _ _
        rfl
  have hmin1 : min (min (Fintype.card n) (Fintype.card m)) S.rank = S.rank :=
    min_eq_right (le_min (S.rank_le_card_width.trans hV.card_le)
      (S.rank_le_card_height.trans hU.card_le))
  have hmin2 : min (min (Fintype.card q) (Fintype.card p)) S.rank = S.rank :=
    min_eq_right (le_min S.rank_le_card_width S.rank_le_card_height)
  rw [hsum (min (Fintype.card n) (Fintype.card m)), hsum (min (Fintype.card q) (Fintype.card p)),
    hmin1, hmin2]

/-- **Two-sided unitary-column invariance of `frobeniusTolRank`:**
`(U * S * Vᴴ).frobeniusTolRank ε = S.frobeniusTolRank ε`. -/
theorem IsUnitaryCols.frobeniusTolRank_twoSided {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜) (ε : ℝ) :
    (U * S * Vᴴ).frobeniusTolRank ε = S.frobeniusTolRank ε := by
  rw [frobeniusTolRank_def, frobeniusTolRank_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, hU.frobenius_norm_sub_truncatedSVD_twoSided hV S k]

private theorem IsUnitaryCols.truncSvdTol_twoSided {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜) (tol : ℝ) :
    (U * S * Vᴴ).truncSvdTol tol = U * S.truncSvdTol tol * Vᴴ := by
  have hgram : (U * S * Vᴴ)ᴴ * (U * S * Vᴴ) = V * (Sᴴ * S) * Vᴴ := by
    calc (U * S * Vᴴ)ᴴ * (U * S * Vᴴ)
        = (V * Sᴴ * Uᴴ) * (U * S * Vᴴ) := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = V * (Sᴴ * (Uᴴ * U) * S) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Sᴴ * S) * Vᴴ := by rw [isUnitaryCols_iff.mp hU, Matrix.mul_one]
  have hproj : (U * S * Vᴴ).truncSvdProj tol = V * S.truncSvdProj tol * Vᴴ := by
    rw [truncSvdProj_def, truncSvdProj_def, hgram]
    exact cfc_conj_isUnitaryCols hV (isHermitian_conjTranspose_mul_self S) (by simp)
  rw [truncSvdTol_def, truncSvdTol_def, hproj]
  calc (U * S * Vᴴ) * (V * S.truncSvdProj tol * Vᴴ)
      = U * S * (Vᴴ * V) * S.truncSvdProj tol * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (S * S.truncSvdProj tol) * Vᴴ := by
        rw [isUnitaryCols_iff.mp hV, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

/-- **Strict-gap two-sided commutation of `Matrix.truncatedSVD`:** whenever `k = 0`, `S.rank ≤ k`,
or `(toEuclideanLin S).singularValues k < (toEuclideanLin S).singularValues (k - 1)` (i.e.
whenever there is no split across a repeated positive singular value),
`(U * S * Vᴴ).truncatedSVD k = U * S.truncatedSVD k * Vᴴ`. -/
theorem IsUnitaryCols.truncatedSVD_twoSided_of_gap {U : Matrix m p 𝕜} {V : Matrix n q 𝕜}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (S : Matrix p q 𝕜) {k : ℕ}
    (hgap : k = 0 ∨ S.rank ≤ k ∨
      (toEuclideanLin S).singularValues k < (toEuclideanLin S).singularValues (k - 1)) :
    (U * S * Vᴴ).truncatedSVD k = U * S.truncatedSVD k * Vᴴ := by
  rcases hgap with rfl | hrank | hstrict
  · simp
  · have hrank_uv : (U * S * Vᴴ).rank ≤ k := (hU.rank_twoSided hV S).symm ▸ hrank
    rw [truncatedSVD_of_rank_le hrank_uv, truncatedSVD_of_rank_le hrank]
  · rcases k with _ | k'
    · exact False.elim ((lt_irrefl _) hstrict)
    · simp only [Nat.add_one_sub_one] at hstrict
      let σ := (toEuclideanLin S).singularValues
      let tol : ℝ := (σ (k' + 1) + σ k') / 2
      have hlo : ∀ i : ℕ, i < k' + 1 → tol ≤ σ i := fun i hi ↦ by
        have hmid : tol ≤ σ k' := by dsimp [tol]; linarith
        exact hmid.trans (S.toEuclideanLin.singularValues_antitone (Nat.lt_succ_iff.mp hi))
      have hhi : σ (k' + 1) < tol := by dsimp [tol]; linarith
      have hlo_uv : ∀ i : ℕ, i < k' + 1 →
          tol ≤ (toEuclideanLin (U * S * Vᴴ)).singularValues i := by
        simpa only [hU.singularValues_twoSided hV] using hlo
      have hhi_uv : (toEuclideanLin (U * S * Vᴴ)).singularValues (k' + 1) < tol := by
        simpa only [hU.singularValues_twoSided hV] using hhi
      rw [← truncSvdTol_eq_truncatedSVD S hlo hhi,
        ← truncSvdTol_eq_truncatedSVD (U * S * Vᴴ) hlo_uv hhi_uv,
        hU.truncSvdTol_twoSided hV S tol]

end TwoSidedEquivarianceSVD

/-! ### 5. Concrete `Fin` separation and benchmark witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius

private lemma antitone_norm_four_three :
    Antitone (fun i : Fin 2 ↦ ‖(![(4 : ℝ), 3] : Fin 2 → ℝ) i‖) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  norm_num

private lemma sv_diag_four_three (j : Fin 2) :
    (toEuclideanLin (diagonal ![(4 : ℝ), 3])).singularValues j = ![(4 : ℝ), 3] j := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hnorm (i : Fin 2) : ‖(![(4 : ℝ), 3] : Fin 2 → ℝ) i‖ = ![(4 : ℝ), 3] i := by
    fin_cases i <;> norm_num
  simpa only [toEuclideanLin_eq_toLin_orthonormal, Equiv.refl_apply, hnorm] using
    Matrix.singularValues_toLin_diagonal e ![4, 3] (Equiv.refl (Fin 2))
      antitone_norm_four_three j

private lemma norm_sub_truncatedSVD_diag_four_three_zero :
    ‖diagonal ![(4 : ℝ), 3] - (diagonal ![(4 : ℝ), 3]).truncatedSVD 0‖ = 5 := by
  have hsq : ‖diagonal ![(4 : ℝ), 3] - (diagonal ![(4 : ℝ), 3]).truncatedSVD 0‖ ^ 2 = 5 ^ 2 := by
    rw [frobenius_norm_sub_truncatedSVD_sq, Finset.filter_true_of_mem fun _ _ ↦ Nat.zero_le _]
    have hcard : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp
    have hsum : (∑ j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))),
        ((toEuclideanLin (diagonal ![(4 : ℝ), 3])).singularValues (j : ℕ)) ^ 2) =
        ∑ j : Fin 2, ((toEuclideanLin (diagonal ![(4 : ℝ), 3])).singularValues j) ^ 2 :=
      Fintype.sum_equiv (finCongr hcard) _ _ fun j ↦ by rfl
    rw [hsum, Fin.sum_univ_two, sv_diag_four_three 0, sv_diag_four_three 1]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

private lemma norm_sub_truncatedSVD_diag_four_three_one :
    ‖diagonal ![(4 : ℝ), 3] - (diagonal ![(4 : ℝ), 3]).truncatedSVD 1‖ = 3 := by
  have hsq : ‖diagonal ![(4 : ℝ), 3] - (diagonal ![(4 : ℝ), 3]).truncatedSVD 1‖ ^ 2 = 3 ^ 2 := by
    rw [frobenius_norm_sub_truncatedSVD_sq]
    have hcard : min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) = 2 := by simp
    have hfilt : Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦ 1 ≤ (j : ℕ)) =
        {Fin.cast hcard.symm 1} := by
      ext j
      obtain ⟨j', rfl⟩ := (finCongr hcard).symm.surjective j
      fin_cases j' <;> simp [finCongr]
    rw [hfilt, Finset.sum_singleton]
    let j₁ : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) := Fin.cast hcard.symm 1
    have hj1 : (j₁ : ℕ) = 1 := rfl
    have hsv : (toEuclideanLin (diagonal ![(4 : ℝ), 3])).singularValues (j₁ : ℕ) = 3 := by
      rw [hj1]
      simpa using sv_diag_four_three 1
    change ((toEuclideanLin (diagonal ![(4 : ℝ), 3])).singularValues (j₁ : ℕ)) ^ 2 = 3 ^ 2
    rw [hsv]
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

/-- Concrete `Fin 2` witness: `diag(4, 3)` has Frobenius `0`-tolerance rank equal to `2`. -/
theorem frobeniusTolRank_diag_four_three_zero :
    (diagonal ![(4 : ℝ), 3]).frobeniusTolRank 0 = 2 := by
  rw [frobeniusTolRank_zero, rank_diagonal]
  have hne : ∀ i : Fin 2, (![(4 : ℝ), 3] i) ≠ 0 := fun i ↦ by fin_cases i <;> norm_num
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hne), Fintype.card_fin]

/-- Concrete `Fin 2` witness: `diag(4, 3)` has Frobenius `3`-tolerance rank equal to `1`. -/
theorem frobeniusTolRank_diag_four_three_three :
    (diagonal ![(4 : ℝ), 3]).frobeniusTolRank 3 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [frobeniusTolRank_le_iff _ (by norm_num) 1, norm_sub_truncatedSVD_diag_four_three_one]
  · refine Nat.succ_le_of_lt ((lt_frobeniusTolRank_iff _ (by norm_num) 0).mpr ?_)
    rw [norm_sub_truncatedSVD_diag_four_three_zero]
    norm_num

/-- Concrete `Fin 2` witness: `diag(4, 3)` has Frobenius `5`-tolerance rank equal to `0`. -/
theorem frobeniusTolRank_diag_four_three_five :
    (diagonal ![(4 : ℝ), 3]).frobeniusTolRank 5 = 0 := by
  rw [← Nat.le_zero, frobeniusTolRank_le_iff _ (by norm_num) 0,
    norm_sub_truncatedSVD_diag_four_three_zero]

/-- Negative-tolerance guard witness: `diag(4, 3)` returns the totalized value `0` at `ε = -1`. -/
theorem frobeniusTolRank_diag_four_three_neg :
    (diagonal ![(4 : ℝ), 3]).frobeniusTolRank (-1) = 0 :=
  frobeniusTolRank_of_neg _ (by norm_num)

/-- Concrete `Fin 2` witness: `(diagonal ![4, 3]).frobeniusTolSVD 3 = diagonal ![4, 0]`. -/
theorem frobeniusTolSVD_diag_four_three_three :
    (diagonal ![(4 : ℝ), 3]).frobeniusTolSVD 3 = diagonal ![(4 : ℝ), 0] := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(4 : ℝ), 3]
  have htol : A.frobeniusTolSVD 3 = A.truncatedSVD 1 := by
    rw [frobeniusTolSVD_def, frobeniusTolRank_diag_four_three_three]
  have hgap : A.truncSvdTol (7 / 2) = A.truncatedSVD 1 := by
    refine truncSvdTol_eq_truncatedSVD A (fun i hi ↦ ?_) ?_
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
      have h0 : (toEuclideanLin A).singularValues (0 : ℕ) = 4 := by
        simpa [A] using sv_diag_four_three 0
      linarith
    · have h1 : (toEuclideanLin A).singularValues (1 : ℕ) = 3 := by
        simpa [A] using sv_diag_four_three 1
      linarith
  have hdiag : A.truncSvdTol (7 / 2) = diagonal ![(4 : ℝ), 0] := by
    have hnn : ∀ i : Fin 2, 0 ≤ (![(4 : ℝ), 3] i) := fun i ↦ by fin_cases i <;> norm_num
    have heq := truncSvdTol_diagonal_ofReal (𝕜 := ℝ) hnn (7 / 2)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at heq
    rw [show A = diagonal ![(4 : ℝ), 3] from rfl, heq]
    congr 1; funext i; fin_cases i <;> norm_num
  exact htol.trans (hgap.symm.trans hdiag)

/-- Wide `2 × 3` matrix witness (`m < n`): `exists_isUnitaryCols_range_eq` produces a thin
orthonormal range basis `Q` reconstructing `A = Q * (Qᴴ * A)`. -/
theorem exists_isUnitaryCols_range_eq_wide_fin_two_three :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 2, 3], ![0, 0, 0]]
    ∃ Q : Matrix (Fin 2) (Fin A.rank) ℝ,
      A.rank = 1 ∧ Q.IsUnitaryCols ∧ Q * (Qᴴ * A) = A := by
  intro A
  obtain ⟨Q, hQ, -, hrec⟩ := exists_isUnitaryCols_range_eq A
  have hrank : A.rank = 1 := by
    refine le_antisymm ?_ ?_
    · rw [rank_eq_finrank_range_toEuclideanLin]
      have hle : LinearMap.range A.toEuclideanLin ≤
          Submodule.span ℝ {EuclideanSpace.single 0 1} := by
        rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨(A.toEuclideanLin x).ofLp 0, ?_⟩
        ext i; fin_cases i
        · simp [toEuclideanLin, toLpLin_apply]
        · simp [A, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_three]
      calc Module.finrank ℝ (LinearMap.range A.toEuclideanLin)
          ≤ Module.finrank ℝ (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}) :=
            Submodule.finrank_mono hle
        _ ≤ 1 := (finrank_span_le_card _).trans (by simp)
    · rw [Nat.succ_le_iff, rank_eq_finrank_range_toEuclideanLin, Module.finrank_pos_iff]
      refine ⟨⟨A.toEuclideanLin (EuclideanSpace.single 0 1), ⟨_, rfl⟩⟩, 0, fun h0 ↦ ?_⟩
      have h00 := congr_fun (congrArg (fun v : LinearMap.range A.toEuclideanLin ↦ v.val.ofLp) h0) 0
      simp [A, toEuclideanLin, toLpLin_apply] at h00
  exact ⟨Q, hrank, hQ, hrec⟩

/-- Positive and non-subspace benchmark witness for `twoSidedOuterProj` on `Fin 2`. -/
theorem twoSidedOuterProj_witness_fin_two :
    let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 5]]
    U.IsUnitaryCols ∧ twoSidedOuterProj U U A = Matrix.of ![![3, 0], ![0, 0]] ∧
      twoSidedOuterProj U U A ≠ A := by
  intro U A
  have hU : U.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply]
  have hproj : twoSidedOuterProj U U A = Matrix.of ![![3, 0], ![0, 0]] := by
    rw [twoSidedOuterProj_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, U, A,
        Fin.sum_univ_one, Fin.sum_univ_two, star_trivial] <;> norm_num
  refine ⟨hU, hproj, fun heq ↦ ?_⟩
  have h11 := congr_fun₂ (hproj.symm.trans heq) 1 1
  simp [A] at h11

end Witnesses

end Matrix
