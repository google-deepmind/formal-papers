module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.MeasurableSpace

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank.Closed
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.Instances.Matrix

/-!
# Low-Rank Matrix Tangent Projections, Curvature, and Measurable Best Rank-`r` Approximation

This module develops the geometric and analytic toolkit for low-rank matrix recovery and
Riemannian / iterative hard thresholding over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Matrix Frobenius, spectral, and nuclear norm inequalities**: explicit Frobenius norm
   `Matrix.matrixFrobNorm` and nuclear norm `Matrix.matrixNuclearNorm` coexisting with the scoped
   `L2Operator` spectral norm `‖A‖`, rank-sharp norm bounds, nuclear–spectral Hölder trace duality
   `‖(Aᴴ * Z).trace‖ ≤ ‖A‖ * matrixNuclearNorm Z`, and Frobenius–spectral submultiplicativity.
2. **Borel-measurable column/row orthogonal projectors and low-rank tangent space**:
   orthogonal projectors `Matrix.colProj` and `Matrix.rowProj` with Borel measurability via the
   heat-flow limit `1 - exp (-k • (L * Lᴴ)) → colProj L`, tangent projector
   `Matrix.lowRankTangentProj` and subspace `Matrix.lowRankTangentSubspace`, Frobenius
   self-adjointness and orthogonal-projection characterization, Pythagorean splitting,
   contraction bounds, rank bound `≤ 2 * L.rank`, and joint Borel measurability.
3. **Wei–Cai–Chan–Leung curvature bounds and Weyl rank preservation**:
   `Matrix.rthSingularValue`, Weyl rank preservation under spectral perturbation below
   `X.minPosSingularValue`, and the Frobenius and spectral normal-curvature bounds
   `matrixFrobNorm (X - lowRankTangentProj L X) ≤
   matrixFrobNorm (L - X) ^ 2 / X.minPosSingularValue`
   and `‖X - lowRankTangentProj L X‖ ≤ ‖L - X‖ ^ 2 / X.minPosSingularValue`.
4. **Borel-measurable simultaneous Frobenius/spectral best rank-`r` approximation**:
   `Matrix.bestRankApprox`, constructed via Kuratowski–Ryll-Nardzewski measurable selection on the
   closed-graph Mirsky–Eckart–Young optimal correspondence, giving a Borel-measurable rank-`≤ r`
   truncation attaining exact Frobenius tail error and spectral error `σ_r(W)`.
5. **Nontrivial separation witnesses on `Fin 2`**: positive and negative membership witnesses for
   `Matrix.lowRankTangentSubspace`, sharp `2 * L.rank` attainment, and strict truncation witnesses
   for `Matrix.bestRankApprox`.

## Main declarations

- `Matrix.matrixFrobNorm`, `Matrix.matrixNuclearNorm`, `Matrix.l2_opNorm_le_matrixFrobNorm`,
  `Matrix.matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm`,
  `Matrix.matrixFrobNorm_le_sqrt_card_mul_l2_opNorm`,
  `Matrix.matrixNuclearNorm_le_sqrt_rank_mul_matrixFrobNorm`,
  `Matrix.norm_trace_conjTranspose_mul_le_l2_opNorm_mul_matrixNuclearNorm`,
  `Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul`, `Matrix.matrixFrobNorm_mul_le_mul_l2_opNorm`.
- `Matrix.colProj`, `Matrix.rowProj`, `Matrix.tendsto_one_sub_exp_neg_smul_mul_conjTranspose`,
  `Matrix.measurable_colProj`, `Matrix.measurable_rowProj`.
- `Matrix.lowRankTangentProj`, `Matrix.lowRankTangentProjLinearMap`,
  `Matrix.lowRankTangentSubspace`, `Matrix.mem_lowRankTangentSubspace_iff`,
  `Matrix.mem_lowRankTangentSubspace_iff_compl_eq_zero`,
  `Matrix.eq_lowRankTangentProj_iff_mem_and_trace_orthogonal`,
  `Matrix.matrixFrobNorm_sq_eq_add_lowRankTangentProj`,
  `Matrix.matrixFrobNorm_lowRankTangentProj_le`, `Matrix.matrixFrobNorm_sub_lowRankTangentProj_le`,
  `Matrix.norm_lowRankTangentProj_le_two_mul`, `Matrix.rank_lowRankTangentProj_le`,
  `Matrix.measurable_lowRankTangentProj`.
- `Matrix.rthSingularValue`, `Matrix.minPosSingularValue_pos_iff_rank_pos`,
  `Matrix.rank_eq_of_rank_le_of_norm_sub_lt_minPosSingularValue`,
  `Matrix.matrixFrobNorm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue`,
  `Matrix.norm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue`.
- `Matrix.singularValues_le_l2_opNorm_sub_of_rank_le`, `Matrix.exists_measurable_bestRankApprox`,
  `Matrix.bestRankApprox`, `Matrix.measurable_bestRankApprox`, `Matrix.rank_bestRankApprox_le`,
  `Matrix.matrixFrobNorm_bestRankApprox_sub_sq`, `Matrix.l2_opNorm_bestRankApprox_sub`,
  `Matrix.matrixFrobNorm_bestRankApprox_sub_le`, `Matrix.l2_opNorm_bestRankApprox_sub_le`,
  `Matrix.matrixFrobNorm_bestRankApprox_sub_le_two_mul_of_rank_le`,
  `Matrix.l2_opNorm_bestRankApprox_sub_le_two_mul_of_rank_le`,
  `Matrix.bestRankApprox_eq_self_of_rank_le`.
- `Matrix.exists_mem_lowRankTangentSubspace_fin_two`,
  `Matrix.exists_not_mem_lowRankTangentSubspace_fin_two`,
  `Matrix.exists_bestRankApprox_ne_self_fin_two`.

## References

* Junhyung Lyle Kim, George Kollias, Amir Kalev, Ken X. Wei, Anastasios Kyrillidis, *Fast
  quantum state reconstruction via accelerated non-convex programming*, arXiv:2104.07006 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator ComplexOrder MatrixOrder ENNReal

namespace Matrix

/-! ### 1. Singular-Value, Frobenius, Spectral, and Nuclear Norm Inequalities -/

section NormsAndInequalities

variable {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype l] [Fintype m] [Fintype n]

/-- The canonical Frobenius norm `√(∑ i, ∑ j, ‖A i j‖ ^ 2)` of a matrix over `𝕜`, written as an
explicit function so `‖A‖` simultaneously denotes the Euclidean spectral (`L2Operator`) norm. -/
def matrixFrobNorm (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2)

/-- Definitional expansion of `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_def (A : Matrix m n 𝕜) :
    matrixFrobNorm A = Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) := rfl

/-- Bridge from `Matrix.matrixFrobNorm` to the scoped norm of `Matrix.frobeniusInnerProductSpace`
(`Matrix.frobeniusSeminormedAddCommGroup`). -/
theorem matrixFrobNorm_eq_frobenius_norm (A : Matrix m n 𝕜) :
    matrixFrobNorm A = @norm (Matrix m n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  open scoped Matrix.Norms.Frobenius in
  change matrixFrobNorm A = ‖A‖
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]

/-- `Matrix.matrixFrobNorm` is unconditionally nonnegative. -/
theorem matrixFrobNorm_nonneg (A : Matrix m n 𝕜) : 0 ≤ matrixFrobNorm A :=
  Real.sqrt_nonneg _

/-- Squared Frobenius norm as the entrywise sum of squared norms. -/
theorem matrixFrobNorm_sq (A : Matrix m n 𝕜) :
    matrixFrobNorm A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Squared Frobenius norm as the real part of the trace of `Aᴴ * A`. -/
theorem matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul (A : Matrix m n 𝕜) :
    matrixFrobNorm A ^ 2 = RCLike.re (Aᴴ * A).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, ← norm_sq_eq_re_inner (𝕜 := 𝕜),
    ← matrixFrobNorm_eq_frobenius_norm]

/-- The Frobenius norm of the zero matrix is `0`. -/
@[simp] theorem matrixFrobNorm_zero : matrixFrobNorm (0 : Matrix m n 𝕜) = 0 := by
  simp [matrixFrobNorm_def]

/-- `matrixFrobNorm A = 0` if and only if `A = 0`. -/
@[simp] theorem matrixFrobNorm_eq_zero_iff {A : Matrix m n 𝕜} : matrixFrobNorm A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in rw [matrixFrobNorm_eq_frobenius_norm]; exact norm_eq_zero

/-- Negation invariance of `Matrix.matrixFrobNorm`. -/
@[simp] theorem matrixFrobNorm_neg (A : Matrix m n 𝕜) : matrixFrobNorm (-A) = matrixFrobNorm A := by
  simp [matrixFrobNorm_def]

/-- Conjugate-transpose invariance of `Matrix.matrixFrobNorm`. -/
@[simp] theorem matrixFrobNorm_conjTranspose (A : Matrix m n 𝕜) :
    matrixFrobNorm Aᴴ = matrixFrobNorm A := by
  simp only [matrixFrobNorm_def, conjTranspose_apply, norm_star]; rw [Finset.sum_comm]

/-- Scalar homogeneity of `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    matrixFrobNorm (c • A) = ‖c‖ * matrixFrobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm]; exact norm_smul c A

/-- Triangle inequality for `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_add_le (A B : Matrix m n 𝕜) :
    matrixFrobNorm (A + B) ≤ matrixFrobNorm A + matrixFrobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm,
    matrixFrobNorm_eq_frobenius_norm]; exact norm_add_le A B

/-- Continuity of `Matrix.matrixFrobNorm`. -/
@[fun_prop] theorem continuous_matrixFrobNorm : Continuous (matrixFrobNorm : Matrix m n 𝕜 → ℝ) := by
  unfold matrixFrobNorm; fun_prop

section DecidableCol

/-- Bridge from `Matrix.matrixFrobNorm` to `TauCeti.UnitarilyInvariantSeminorm.frobenius`. -/
theorem matrixFrobNorm_eq_tauCeti_frobenius [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixFrobNorm A =
      TauCeti.UnitarilyInvariantSeminorm.frobenius
        𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm,
    ← LinearMap.frobenius_norm_toMatrix _ (EuclideanSpace.basisFun n 𝕜)
      (EuclideanSpace.basisFun m 𝕜),
    toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- Bridge from `Matrix.matrixFrobNorm` to `Matrix.schattenNorm 2`. -/
theorem matrixFrobNorm_eq_schattenNorm_two [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixFrobNorm A = schattenNorm 2 A := by
  refine (sq_eq_sq₀ (matrixFrobNorm_nonneg A) (schattenNorm_nonneg 2 A)).mp ?_
  rw [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]

/-- The spectral norm is bounded above by the Frobenius norm: `‖A‖ ≤ matrixFrobNorm A`. -/
theorem l2_opNorm_le_matrixFrobNorm [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ≤ matrixFrobNorm A := (l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).1

/-- Rank-sharp Frobenius-to-spectral bound: `matrixFrobNorm A ≤ √(rank A) * ‖A‖`. -/
theorem matrixFrobNorm_le_sqrt_rank_mul_l2_opNorm [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixFrobNorm A ≤ Real.sqrt A.rank * ‖A‖ :=
  (l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).2

/-- Entry-count Frobenius-to-spectral bound: `matrixFrobNorm A ≤ √(|m| · |n|) * ‖A‖`. -/
theorem matrixFrobNorm_le_sqrt_card_mul_l2_opNorm [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixFrobNorm A ≤ Real.sqrt ((Fintype.card m * Fintype.card n : ℕ) : ℝ) * ‖A‖ := by
  rw [matrixFrobNorm_def, ← Real.sqrt_sq (norm_nonneg A), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt <| (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_l2_opNorm A i j) 2).trans_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]

/-- The canonical nuclear (trace / Schatten-`1`) norm `∑ i, σᵢ(A)` of a matrix over `𝕜`. -/
def matrixNuclearNorm [DecidableEq n] (A : Matrix m n 𝕜) : ℝ :=
  ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i

/-- Definitional expansion of `Matrix.matrixNuclearNorm`. -/
theorem matrixNuclearNorm_def [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixNuclearNorm A = ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i := rfl

/-- Bridge from `Matrix.matrixNuclearNorm` to `Matrix.schattenNorm 1`. -/
theorem matrixNuclearNorm_eq_schattenNorm_one [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixNuclearNorm A = schattenNorm 1 A := (schattenNorm_one A).symm

/-- Bridge from `Matrix.matrixNuclearNorm` to `TauCeti.UnitarilyInvariantSeminorm.nuclear`. -/
theorem matrixNuclearNorm_eq_tauCeti_nuclear [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixNuclearNorm A =
      TauCeti.UnitarilyInvariantSeminorm.nuclear
        𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) A.toEuclideanLin := by
  rw [matrixNuclearNorm_eq_schattenNorm_one]
  simpa using schattenNorm_eq_tauCeti_schatten (p := 1) ENNReal.one_ne_top A

/-- `Matrix.matrixNuclearNorm` is unconditionally nonnegative. -/
theorem matrixNuclearNorm_nonneg [DecidableEq n] (A : Matrix m n 𝕜) :
    0 ≤ matrixNuclearNorm A := by
  rw [matrixNuclearNorm_eq_schattenNorm_one]; exact schattenNorm_nonneg 1 A

/-- The nuclear norm of the zero matrix is `0`. -/
@[simp] theorem matrixNuclearNorm_zero [DecidableEq n] :
    matrixNuclearNorm (0 : Matrix m n 𝕜) = 0 := by simp [matrixNuclearNorm_def]

/-- `matrixNuclearNorm A = 0` if and only if `A = 0`. -/
@[simp] theorem matrixNuclearNorm_eq_zero_iff [DecidableEq n] {A : Matrix m n 𝕜} :
    matrixNuclearNorm A = 0 ↔ A = 0 := by
  rw [matrixNuclearNorm_eq_schattenNorm_one]; exact schattenNorm_eq_zero_iff zero_lt_one

/-- Scalar homogeneity of `Matrix.matrixNuclearNorm`. -/
theorem matrixNuclearNorm_smul [DecidableEq n] (c : 𝕜) (A : Matrix m n 𝕜) :
    matrixNuclearNorm (c • A) = ‖c‖ * matrixNuclearNorm A := by
  rw [matrixNuclearNorm_eq_schattenNorm_one, matrixNuclearNorm_eq_schattenNorm_one]
  exact schattenNorm_smul zero_lt_one c A

/-- Negation invariance of `Matrix.matrixNuclearNorm`. -/
@[simp] theorem matrixNuclearNorm_neg [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixNuclearNorm (-A) = matrixNuclearNorm A := by simpa using matrixNuclearNorm_smul (-1 : 𝕜) A

/-- Triangle inequality for `Matrix.matrixNuclearNorm`. -/
theorem matrixNuclearNorm_add_le [DecidableEq n] (A B : Matrix m n 𝕜) :
    matrixNuclearNorm (A + B) ≤ matrixNuclearNorm A + matrixNuclearNorm B := by
  rw [matrixNuclearNorm_eq_schattenNorm_one, matrixNuclearNorm_eq_schattenNorm_one,
    matrixNuclearNorm_eq_schattenNorm_one]; exact schattenNorm_add_le le_rfl A B

/-- Conjugate-transpose invariance of `Matrix.matrixNuclearNorm`. -/
@[simp] theorem matrixNuclearNorm_conjTranspose [DecidableEq m] [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixNuclearNorm Aᴴ = matrixNuclearNorm A := by
  rw [matrixNuclearNorm_eq_schattenNorm_one, matrixNuclearNorm_eq_schattenNorm_one]
  exact schattenNorm_conjTranspose zero_lt_one A

/-- The Frobenius norm is bounded above by the nuclear norm. -/
theorem matrixFrobNorm_le_matrixNuclearNorm [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixFrobNorm A ≤ matrixNuclearNorm A := by
  rw [matrixFrobNorm_eq_schattenNorm_two, matrixNuclearNorm_eq_schattenNorm_one]
  exact schattenNorm_anti_left zero_lt_one one_le_two A

/-- **Rank-sharp nuclear-to-Frobenius bound**:
`matrixNuclearNorm A ≤ √(rank A) * matrixFrobNorm A`. -/
theorem matrixNuclearNorm_le_sqrt_rank_mul_matrixFrobNorm [DecidableEq n] (A : Matrix m n 𝕜) :
    matrixNuclearNorm A ≤ Real.sqrt A.rank * matrixFrobNorm A := by
  rw [matrixNuclearNorm_eq_tauCeti_nuclear, matrixFrobNorm_eq_tauCeti_frobenius,
    A.rank_eq_finrank_range_toEuclideanLin]
  exact TauCeti.UnitarilyInvariantSeminorm.nuclear_apply_le_sqrt_finrank_range_mul_frobenius_apply
    A.toEuclideanLin

/-- **Von Neumann / nuclear–spectral Hölder trace duality**:
`‖(Aᴴ * Z).trace‖ ≤ ‖A‖ * matrixNuclearNorm Z` over any `RCLike` scalar field `𝕜`. -/
theorem norm_trace_conjTranspose_mul_le_l2_opNorm_mul_matrixNuclearNorm [DecidableEq n]
    (A Z : Matrix m n 𝕜) :
    ‖(Aᴴ * Z).trace‖ ≤ ‖A‖ * matrixNuclearNorm Z := by
  classical
  let d := Module.finrank 𝕜 (EuclideanSpace 𝕜 n)
  let T := Z.toEuclideanLin
  let v := T.rightSingularBasis
  have htr : (Aᴴ * Z).trace =
      LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) (LinearMap.adjoint A.toEuclideanLin ∘ₗ T) := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint,
      show toEuclideanLin Aᴴ ∘ₗ T = toEuclideanLin (Aᴴ * Z) from
        (toLpLin_mul (p := 2) (q := 2) (r := 2) Aᴴ Z).symm,
      toEuclideanLin_eq_toLin_orthonormal]
    exact (Matrix.trace_toLin_eq (Aᴴ * Z) (EuclideanSpace.basisFun n 𝕜).toBasis).symm
  rw [htr, LinearMap.trace_eq_sum_inner _ v]
  have hsum : ∑ i : Fin d, ⟪v i, (LinearMap.adjoint A.toEuclideanLin ∘ₗ T) (v i)⟫_𝕜 =
      ∑ i : Fin d, (T.singularValues i : 𝕜) * ⟪A.toEuclideanLin (v i), T.leftSingularVector i⟫_𝕜 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, T.apply_rightSingularBasis,
        inner_smul_right]
  rw [hsum]
  have hbound :
      ‖∑ i : Fin d,
          (T.singularValues i : 𝕜) * ⟪A.toEuclideanLin (v i), T.leftSingularVector i⟫_𝕜‖ ≤
        ∑ i : Fin d, T.singularValues i * ‖A‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (T.singularValues_nonneg i)]
    refine mul_le_mul_of_nonneg_left ?_ (T.singularValues_nonneg i)
    calc ‖⟪A.toEuclideanLin (v i), T.leftSingularVector i⟫_𝕜‖
        ≤ ‖A.toEuclideanLin (v i)‖ * ‖T.leftSingularVector i‖ := norm_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖v i‖) * 1 := mul_le_mul
          (((toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm (v i))
          (T.norm_leftSingularVector_le_one i) (norm_nonneg _) (by positivity)
      _ = ‖A‖ := by rw [v.orthonormal.1 i, mul_one, mul_one]
  calc ‖∑ i : Fin d,
          (T.singularValues i : 𝕜) * ⟪A.toEuclideanLin (v i), T.leftSingularVector i⟫_𝕜‖
      ≤ ∑ i : Fin d, T.singularValues i * ‖A‖ := hbound
    _ = (∑ i : Fin d, T.singularValues i) * ‖A‖ := (Finset.sum_mul ..).symm
    _ = ‖A‖ * matrixNuclearNorm Z := by
      rw [mul_comm, matrixNuclearNorm_def]
      congr 1
      exact Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp [T]

/-- Real-part corollary of nuclear–spectral Hölder trace duality:
`re (Aᴴ * Z).trace ≤ ‖A‖ * matrixNuclearNorm Z`. -/
theorem re_trace_conjTranspose_mul_le_l2_opNorm_mul_matrixNuclearNorm [DecidableEq n]
    (A Z : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * Z).trace ≤ ‖A‖ * matrixNuclearNorm Z :=
  (RCLike.re_le_norm _).trans (norm_trace_conjTranspose_mul_le_l2_opNorm_mul_matrixNuclearNorm A Z)

/-- **Left Frobenius–spectral submultiplicativity**:
`matrixFrobNorm (A * B) ≤ ‖A‖ * matrixFrobNorm B`. -/
theorem matrixFrobNorm_mul_le_l2_opNorm_mul [DecidableEq m] (A : Matrix l m 𝕜)
    (B : Matrix m n 𝕜) :
    matrixFrobNorm (A * B) ≤ ‖A‖ * matrixFrobNorm B := by
  classical
  rw [matrixFrobNorm_eq_tauCeti_frobenius, matrixFrobNorm_eq_tauCeti_frobenius,
    toEuclideanLin, toLpLin_mul, ← TauCeti.UnitarilyInvariantSeminorm.schatten_two,
    ← TauCeti.UnitarilyInvariantSeminorm.schatten_two]
  exact TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_left 2 A.toEuclideanLin B.toEuclideanLin
    fun y ↦ ((toEuclideanLin.trans LinearMap.toContinuousLinearMap) A).le_opNorm y

/-- **Right Frobenius–spectral submultiplicativity**:
`matrixFrobNorm (A * B) ≤ matrixFrobNorm A * ‖B‖`. -/
theorem matrixFrobNorm_mul_le_mul_l2_opNorm [DecidableEq n] (A : Matrix l m 𝕜)
    (B : Matrix m n 𝕜) :
    matrixFrobNorm (A * B) ≤ matrixFrobNorm A * ‖B‖ := by
  classical
  rw [← matrixFrobNorm_conjTranspose (A * B), conjTranspose_mul, ← matrixFrobNorm_conjTranspose A,
    ← l2_opNorm_conjTranspose B, mul_comm (matrixFrobNorm Aᴴ)]
  exact matrixFrobNorm_mul_le_l2_opNorm_mul Bᴴ Aᴴ

end DecidableCol

end NormsAndInequalities

/-! ### 2. Canonical Borel-Measurable Column/Row Orthogonal Projectors & Low-Rank Tangent Space -/

section ProjectorsAndTangent

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The orthogonal projection matrix onto the column space `LinearMap.range L.toEuclideanLin` of
`L : Matrix m n 𝕜`. -/
def colProj (L : Matrix m n 𝕜) : Matrix m m 𝕜 :=
  (toEuclideanCLM (n := m) (𝕜 := 𝕜)).symm (LinearMap.range L.toEuclideanLin).starProjection

/-- Definitional expansion of `Matrix.colProj`. -/
theorem colProj_def (L : Matrix m n 𝕜) :
    colProj L =
      (toEuclideanCLM (n := m) (𝕜 := 𝕜)).symm (LinearMap.range L.toEuclideanLin).starProjection :=
  rfl

/-- The orthogonal projection matrix onto the row space `LinearMap.range Lᴴ.toEuclideanLin` of
`L : Matrix m n 𝕜`. -/
def rowProj (L : Matrix m n 𝕜) : Matrix n n 𝕜 := colProj Lᴴ

/-- Definitional expansion of `Matrix.rowProj`. -/
theorem rowProj_def (L : Matrix m n 𝕜) : rowProj L = colProj Lᴴ := rfl

/-- `toEuclideanCLM (colProj L)` is the orthogonal projection onto `range L.toEuclideanLin`. -/
@[simp] theorem toEuclideanCLM_colProj (L : Matrix m n 𝕜) :
    toEuclideanCLM (n := m) (𝕜 := 𝕜) (colProj L) =
      (LinearMap.range L.toEuclideanLin).starProjection :=
  (toEuclideanCLM (n := m) (𝕜 := 𝕜)).apply_symm_apply _

/-- `toEuclideanLin (colProj L)` is the linear map of `(range L.toEuclideanLin).starProjection`. -/
theorem toEuclideanLin_colProj (L : Matrix m n 𝕜) :
    (colProj L).toEuclideanLin =
      ((LinearMap.range L.toEuclideanLin).starProjection : _ →ₗ[𝕜] _) := by
  rw [← coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_colProj]

/-- Column projector of the zero matrix is `0`. -/
@[simp] theorem colProj_zero : colProj (0 : Matrix m n 𝕜) = 0 := by simp [colProj_def]

/-- Row projector of the zero matrix is `0`. -/
@[simp] theorem rowProj_zero : rowProj (0 : Matrix m n 𝕜) = 0 := by simp [rowProj_def]

/-- Row projector of `Lᴴ` recovers `colProj L`. -/
@[simp] theorem rowProj_conjTranspose (L : Matrix m n 𝕜) : rowProj Lᴴ = colProj L := by
  rw [rowProj_def, conjTranspose_conjTranspose]

/-- Column projector of `Lᴴ` is `rowProj L`. -/
@[simp] theorem colProj_conjTranspose (L : Matrix m n 𝕜) : colProj Lᴴ = rowProj L := rfl

/-- `colProj L` is a star projection (`P * P = P` and `Pᴴ = P`). -/
theorem isStarProjection_colProj (L : Matrix m n 𝕜) : IsStarProjection (colProj L) := by
  have h := isStarProjection_starProjection (U := LinearMap.range L.toEuclideanLin)
  refine ⟨?_, ?_⟩
  · apply (toEuclideanCLM (n := m) (𝕜 := 𝕜)).injective
    change toEuclideanCLM (n := m) (𝕜 := 𝕜) (colProj L * colProj L) =
      toEuclideanCLM (n := m) (𝕜 := 𝕜) (colProj L)
    rw [map_mul, toEuclideanCLM_colProj]; exact h.isIdempotentElem
  · apply (toEuclideanCLM (n := m) (𝕜 := 𝕜)).injective
    change toEuclideanCLM (n := m) (𝕜 := 𝕜) (star (colProj L)) =
      toEuclideanCLM (n := m) (𝕜 := 𝕜) (colProj L)
    rw [map_star, toEuclideanCLM_colProj]; exact h.isSelfAdjoint

/-- `rowProj L` is a star projection (`P * P = P` and `Pᴴ = P`). -/
theorem isStarProjection_rowProj (L : Matrix m n 𝕜) : IsStarProjection (rowProj L) :=
  isStarProjection_colProj Lᴴ

/-- `colProj L` is Hermitian: `(colProj L)ᴴ = colProj L`. -/
theorem isHermitian_colProj (L : Matrix m n 𝕜) : (colProj L).IsHermitian :=
  (isStarProjection_colProj L).isSelfAdjoint

/-- `@[simp]` conjugate-transpose equation `(colProj L)ᴴ = colProj L`. -/
@[simp] theorem conjTranspose_colProj (L : Matrix m n 𝕜) : (colProj L)ᴴ = colProj L :=
  (isHermitian_colProj L).eq

/-- `rowProj L` is Hermitian: `(rowProj L)ᴴ = rowProj L`. -/
theorem isHermitian_rowProj (L : Matrix m n 𝕜) : (rowProj L).IsHermitian :=
  (isStarProjection_rowProj L).isSelfAdjoint

/-- `@[simp]` conjugate-transpose equation `(rowProj L)ᴴ = rowProj L`. -/
@[simp] theorem conjTranspose_rowProj (L : Matrix m n 𝕜) : (rowProj L)ᴴ = rowProj L :=
  (isHermitian_rowProj L).eq

/-- `colProj L` is idempotent: `colProj L * colProj L = colProj L`. -/
@[simp] theorem colProj_mul_self (L : Matrix m n 𝕜) : colProj L * colProj L = colProj L :=
  (isStarProjection_colProj L).isIdempotentElem.eq

/-- `rowProj L` is idempotent: `rowProj L * rowProj L = rowProj L`. -/
@[simp] theorem rowProj_mul_self (L : Matrix m n 𝕜) : rowProj L * rowProj L = rowProj L :=
  (isStarProjection_rowProj L).isIdempotentElem.eq

/-- Left absorption: `colProj L * L = L`. -/
@[simp] theorem colProj_mul_self_matrix (L : Matrix m n 𝕜) : colProj L * L = L := by
  apply toEuclideanLin.injective
  refine LinearMap.ext fun x ↦ ?_
  have hmul : (colProj L * L).toEuclideanLin = (colProj L).toEuclideanLin ∘ₗ L.toEuclideanLin :=
    toLpLin_mul (p := 2) (q := 2) (r := 2) (colProj L) L
  rw [hmul, LinearMap.comp_apply, toEuclideanLin_colProj]
  exact Submodule.starProjection_eq_self_iff.mpr (LinearMap.mem_range_self L.toEuclideanLin x)

/-- Right absorption: `L * rowProj L = L`. -/
@[simp] theorem mul_rowProj_self_matrix (L : Matrix m n 𝕜) : L * rowProj L = L := by
  apply conjTranspose_injective
  rw [conjTranspose_mul, conjTranspose_rowProj, rowProj_def, colProj_mul_self_matrix]

/-- Left annihilation by the orthogonal complement projector: `(1 - colProj L) * L = 0`. -/
@[simp] theorem one_sub_colProj_mul_self (L : Matrix m n 𝕜) : (1 - colProj L) * L = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, colProj_mul_self_matrix, sub_self]

/-- Right annihilation by the orthogonal complement projector: `L * (1 - rowProj L) = 0`. -/
@[simp] theorem mul_one_sub_rowProj_self (L : Matrix m n 𝕜) : L * (1 - rowProj L) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, mul_rowProj_self_matrix, sub_self]

/-- The rank of `colProj L` equals the rank of `L`. -/
@[simp] theorem rank_colProj (L : Matrix m n 𝕜) : (colProj L).rank = L.rank := by
  rw [(colProj L).rank_eq_finrank_range_toEuclideanLin, L.rank_eq_finrank_range_toEuclideanLin,
    toEuclideanLin_colProj]
  have hrange : LinearMap.range
      ((LinearMap.range L.toEuclideanLin).starProjection : _ →ₗ[𝕜] _) =
      LinearMap.range L.toEuclideanLin :=
    le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ Submodule.starProjection_apply_mem _ x)
      fun x hx ↦ ⟨x, Submodule.starProjection_eq_self_iff.mpr hx⟩
  rw [hrange]

/-- The rank of `rowProj L` equals the rank of `L`. -/
@[simp] theorem rank_rowProj (L : Matrix m n 𝕜) : (rowProj L).rank = L.rank := by
  rw [rowProj_def, rank_colProj, rank_conjTranspose]

/-- Spectral contraction of `colProj L`: `‖colProj L‖ ≤ 1`. -/
theorem norm_colProj_le_one (L : Matrix m n 𝕜) : ‖colProj L‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM, toEuclideanCLM_colProj]; exact Submodule.starProjection_norm_le _

/-- Spectral contraction of `rowProj L`: `‖rowProj L‖ ≤ 1`. -/
theorem norm_rowProj_le_one (L : Matrix m n 𝕜) : ‖rowProj L‖ ≤ 1 := norm_colProj_le_one Lᴴ

/-- Spectral contraction of `1 - colProj L`: `‖1 - colProj L‖ ≤ 1`. -/
theorem norm_one_sub_colProj_le_one (L : Matrix m n 𝕜) : ‖1 - colProj L‖ ≤ 1 := by
  rw [← l2_opNorm_toEuclideanCLM, map_sub, map_one, toEuclideanCLM_colProj,
    ContinuousLinearMap.one_def, ← Submodule.starProjection_orthogonal]
  exact Submodule.starProjection_norm_le _

/-- Spectral contraction of `1 - rowProj L`: `‖1 - rowProj L‖ ≤ 1`. -/
theorem norm_one_sub_rowProj_le_one (L : Matrix m n 𝕜) : ‖1 - rowProj L‖ ≤ 1 :=
  norm_one_sub_colProj_le_one Lᴴ

/-- Heat-flow / matrix-exponential limit identity for the column-space projector:
`1 - exp (-(k : ℝ) • (L * Lᴴ)) → colProj L` as `k → ∞`. -/
theorem tendsto_one_sub_exp_neg_smul_mul_conjTranspose (L : Matrix m n 𝕜) :
    Tendsto (fun k : ℕ ↦ (1 : Matrix m m 𝕜) - NormedSpace.exp (-(k : ℝ) • (L * Lᴴ)))
      atTop (𝓝 (colProj L)) := by
  let G : Matrix m m 𝕜 := L * Lᴴ
  have hG_psd : G.PosSemidef := posSemidef_self_mul_conjTranspose L
  have hG : G.IsHermitian := hG_psd.isHermitian
  have hsub_eq : Module.End.pointSpectralSubspace G.toEuclideanLin ({(0 : ℝ)}ᶜ) =
      LinearMap.range L.toEuclideanLin := by
    have hGL : G.toEuclideanLin = L.toEuclideanLin ∘ₗ LinearMap.adjoint L.toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      exact toLpLin_mul (p := 2) (q := 2) (r := 2) L Lᴴ
    have hsymm := isSymmetric_toEuclideanLin_iff.mpr hG
    have horth := (hsymm.orthogonal_pointSpectralSubspace {(0 : ℝ)}).symm
    have hzero : Module.End.pointSpectralSubspace G.toEuclideanLin {(0 : ℝ)} =
        LinearMap.ker G.toEuclideanLin := by
      simp [Module.End.pointSpectralSubspace_eq_iSup, Module.End.eigenspace_zero]
    rw [horth, hzero, LinearMap.orthogonal_ker, hsymm.adjoint_eq, hGL,
      LinearMap.range_self_comp_adjoint]
  have hcol_cfc : colProj L = cfc (fun t : ℝ ↦ if 0 < t then 1 else 0) G := by
    have hcfc_lin : (cfc (({(0 : ℝ)}ᶜ : Set ℝ).indicator 1) G).toEuclideanLin =
        (colProj L).toEuclideanLin := by
      rw [hG.toEuclideanLin_cfc_indicator, toEuclideanLin_colProj]
      exact congrArg
        (fun S : Submodule 𝕜 (EuclideanSpace 𝕜 m) ↦
          ContinuousLinearMap.toLinearMap S.starProjection)
        hsub_eq
    rw [← toEuclideanLin.injective hcfc_lin]
    refine cfc_congr fun t ht ↦ ?_
    rcases (spectrum_nonneg_of_nonneg hG_psd.nonneg ht).eq_or_lt with rfl | htpos
    · simp
    · simp [htpos, htpos.ne']
  have hterm' (k : ℕ) :
      (1 : Matrix m m 𝕜) - NormedSpace.exp (-(k : ℝ) • G) =
        cfc (fun t : ℝ ↦ 1 - Real.exp (-(k : ℝ) * max 0 t)) G := by
    let : NormedAlgebra ℝ (Matrix m m 𝕜) := Matrix.l2OpNormedAlgebraReal
    have hself : IsSelfAdjoint (-(k : ℝ) • G) := by
      rw [isSelfAdjoint_iff]
      change (-(k : ℝ) • G)ᴴ = -(k : ℝ) • G
      rw [conjTranspose_smul, RCLike.star_def, conj_trivial, hG.eq]
    rw [← CFC.real_exp_eq_normedSpace_exp hself,
      ← cfc_comp_smul (-(k : ℝ)) Real.exp G
        (Real.continuous_exp.continuousOn) hG.isSelfAdjoint]
    have h1 : (1 : Matrix m m 𝕜) = cfc (fun _ : ℝ ↦ (1 : ℝ)) G :=
      (cfc_const_one ℝ G hG.isSelfAdjoint).symm
    conv_lhs => rw [h1]
    rw [← cfc_sub (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ Real.exp ((-(k : ℝ)) • t)) G
      continuousOn_const (by fun_prop)]
    refine cfc_congr fun t ht ↦ ?_
    rw [smul_eq_mul, max_eq_right (spectrum_nonneg_of_nonneg hG_psd.nonneg ht)]
  rw [hcol_cfc]
  refine (TauCeti.tendsto_matrix_cfc_fun (fun t ↦ ?_) G).congr fun k ↦ (hterm' k).symm
  by_cases htpos : 0 < t
  · simp only [htpos, ↓reduceIte, max_eq_right htpos.le]
    have hexp0 : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <|
        (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const htpos)).congr fun k ↦ by dsimp; ring
    simpa only [sub_zero] using tendsto_const_nhds.sub hexp0
  · simp only [htpos, ↓reduceIte, max_eq_left (not_lt.mp htpos), mul_zero, Real.exp_zero, sub_self]
    exact tendsto_const_nhds

/-- **Borel measurability of `Matrix.colProj`**, proved via the heat-kernel limit
`colProj L = lim_{k → ∞} (1 - exp (-k • (L * Lᴴ)))` and `measurable_of_tendsto_metrizable`. -/
@[fun_prop] theorem measurable_colProj : Measurable (colProj : Matrix m n 𝕜 → Matrix m m 𝕜) := by
  refine measurable_of_tendsto_metrizable (f := fun k (L : Matrix m n 𝕜) ↦
      (1 : Matrix m m 𝕜) - NormedSpace.exp (-(k : ℝ) • (L * Lᴴ))) (fun k ↦ ?_)
    (tendsto_pi_nhds.mpr tendsto_one_sub_exp_neg_smul_mul_conjTranspose)
  open scoped Matrix.Norms.Operator in exact Continuous.measurable (by fun_prop)

/-- **Borel measurability of `Matrix.rowProj`**. -/
@[fun_prop] theorem measurable_rowProj : Measurable (rowProj : Matrix m n 𝕜 → Matrix n n 𝕜) :=
  measurable_colProj.comp (Continuous.matrix_conjTranspose continuous_id).measurable

/-- The orthogonal projection `P_T(L)(H) = P_col(L) H + H P_row(L) - P_col(L) H P_row(L)` onto the
first-order tangent space to the rank-`L.rank` determinantal variety at `L`. -/
def lowRankTangentProj (L H : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  colProj L * H + H * rowProj L - colProj L * H * rowProj L

/-- Definitional expansion of `Matrix.lowRankTangentProj`. -/
theorem lowRankTangentProj_def (L H : Matrix m n 𝕜) :
    lowRankTangentProj L H = colProj L * H + H * rowProj L - colProj L * H * rowProj L := rfl

/-- Complement factorization:
`H - lowRankTangentProj L H = (1 - colProj L) * H * (1 - rowProj L)`. -/
theorem sub_lowRankTangentProj_eq (L H : Matrix m n 𝕜) :
    H - lowRankTangentProj L H = (1 - colProj L) * H * (1 - rowProj L) := by
  rw [lowRankTangentProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mul, Matrix.mul_one, Matrix.mul_one]
  abel

/-- Equivalent `1 - (1 - P_col) H (1 - P_row)` formula for `lowRankTangentProj`. -/
theorem lowRankTangentProj_eq_sub_compl (L H : Matrix m n 𝕜) :
    lowRankTangentProj L H = H - (1 - colProj L) * H * (1 - rowProj L) := by
  rw [← sub_lowRankTangentProj_eq, sub_sub_cancel]

/-- Decomposed orthogonal-sum formula:
`lowRankTangentProj L H = colProj L * H + (1 - colProj L) * H * rowProj L`. -/
theorem lowRankTangentProj_eq_add_one_sub_colProj (L H : Matrix m n 𝕜) :
    lowRankTangentProj L H = colProj L * H + (1 - colProj L) * H * rowProj L := by
  rw [lowRankTangentProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul]
  abel

/-- `lowRankTangentProj L` fixes `L` itself: `lowRankTangentProj L L = L`. -/
@[simp]
theorem lowRankTangentProj_self (L : Matrix m n 𝕜) : lowRankTangentProj L L = L := by
  rw [lowRankTangentProj_eq_sub_compl, one_sub_colProj_mul_self, Matrix.zero_mul, sub_zero]

/-- `lowRankTangentProj 0` is identically zero. -/
@[simp]
theorem lowRankTangentProj_zero_left (H : Matrix m n 𝕜) :
    lowRankTangentProj (0 : Matrix m n 𝕜) H = 0 := by
  simp [lowRankTangentProj_def]

/-- `lowRankTangentProj L 0 = 0`. -/
@[simp]
theorem lowRankTangentProj_zero_right (L : Matrix m n 𝕜) :
    lowRankTangentProj L 0 = 0 := by
  simp [lowRankTangentProj_def]

/-- Additivity of `lowRankTangentProj L` in `H`. -/
theorem lowRankTangentProj_add (L H₁ H₂ : Matrix m n 𝕜) :
    lowRankTangentProj L (H₁ + H₂) = lowRankTangentProj L H₁ + lowRankTangentProj L H₂ := by
  simp only [lowRankTangentProj_def, Matrix.mul_add, Matrix.add_mul]
  abel

/-- Negation equivariance of `lowRankTangentProj L` in `H`. -/
@[simp]
theorem lowRankTangentProj_neg (L H : Matrix m n 𝕜) :
    lowRankTangentProj L (-H) = -lowRankTangentProj L H := by
  simp only [lowRankTangentProj_def, Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- Subtraction linearity of `lowRankTangentProj L` in `H`. -/
theorem lowRankTangentProj_sub (L H₁ H₂ : Matrix m n 𝕜) :
    lowRankTangentProj L (H₁ - H₂) = lowRankTangentProj L H₁ - lowRankTangentProj L H₂ := by
  rw [sub_eq_add_neg, lowRankTangentProj_add, lowRankTangentProj_neg, ← sub_eq_add_neg]

/-- Scalar homogeneity of `lowRankTangentProj L` in `H`. -/
theorem lowRankTangentProj_smul (L : Matrix m n 𝕜) (c : 𝕜) (H : Matrix m n 𝕜) :
    lowRankTangentProj L (c • H) = c • lowRankTangentProj L H := by
  simp only [lowRankTangentProj_def, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]

/-- Bundled `𝕜`-linear map `H ↦ lowRankTangentProj L H`. -/
def lowRankTangentProjLinearMap (L : Matrix m n 𝕜) : Matrix m n 𝕜 →ₗ[𝕜] Matrix m n 𝕜 where
  toFun := lowRankTangentProj L
  map_add' := lowRankTangentProj_add L
  map_smul' := lowRankTangentProj_smul L

/-- `@[simp]` evaluation of `lowRankTangentProjLinearMap`. -/
@[simp]
theorem lowRankTangentProjLinearMap_apply (L H : Matrix m n 𝕜) :
    lowRankTangentProjLinearMap L H = lowRankTangentProj L H := rfl

/-- Conjugate-transpose equivariance: `(lowRankTangentProj L H)ᴴ = lowRankTangentProj Lᴴ Hᴴ`. -/
theorem conjTranspose_lowRankTangentProj (L H : Matrix m n 𝕜) :
    (lowRankTangentProj L H)ᴴ = lowRankTangentProj Lᴴ Hᴴ := by
  simp only [lowRankTangentProj_def, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
    conjTranspose_rowProj, conjTranspose_colProj, rowProj_conjTranspose, colProj_conjTranspose,
    Matrix.mul_assoc]
  rw [add_comm]

/-- Idempotence of `lowRankTangentProj L`:
`lowRankTangentProj L (lowRankTangentProj L H) = lowRankTangentProj L H`. -/
@[simp]
theorem lowRankTangentProj_idem (L H : Matrix m n 𝕜) :
    lowRankTangentProj L (lowRankTangentProj L H) = lowRankTangentProj L H := by
  have hzero : ∀ (P : Matrix m m 𝕜) (Q : Matrix n n 𝕜),
      P * P = P → Q * Q = Q → P * (H - P * H * Q) * Q = 0 := fun P Q hP hQ ↦ by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc P (P * H) Q, ← Matrix.mul_assoc P P H,
      hP, Matrix.mul_assoc (P * H) Q Q, hQ, sub_self]
  have hP : (1 - colProj L) * (1 - colProj L) = 1 - colProj L := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, colProj_mul_self]
    abel
  have hQ : (1 - rowProj L) * (1 - rowProj L) = 1 - rowProj L := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, rowProj_mul_self]
    abel
  calc lowRankTangentProj L (lowRankTangentProj L H)
      = lowRankTangentProj L H - (1 - colProj L) * (lowRankTangentProj L H) * (1 - rowProj L) :=
          lowRankTangentProj_eq_sub_compl L (lowRankTangentProj L H)
    _ = lowRankTangentProj L H -
          (1 - colProj L) * (H - (1 - colProj L) * H * (1 - rowProj L)) * (1 - rowProj L) := by
          rw [lowRankTangentProj_eq_sub_compl L H]
    _ = lowRankTangentProj L H := by rw [hzero _ _ hP hQ, sub_zero]

/-- Self-adjointness of `lowRankTangentProj L` with respect to the Frobenius inner product
`⟪A, B⟫_F = (Aᴴ * B).trace`. -/
theorem trace_conjTranspose_lowRankTangentProj_mul (L A B : Matrix m n 𝕜) :
    ((lowRankTangentProj L A)ᴴ * B).trace = (Aᴴ * lowRankTangentProj L B).trace := by
  simp only [lowRankTangentProj_def, conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
    conjTranspose_rowProj, conjTranspose_colProj, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_add, trace_sub, trace_add]
  have h1 : (Aᴴ * colProj L * B).trace = (Aᴴ * (colProj L * B)).trace := by
    rw [Matrix.mul_assoc]
  have h2 : (rowProj L * Aᴴ * B).trace = (Aᴴ * (B * rowProj L)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm (rowProj L) (Aᴴ * B), Matrix.mul_assoc]
  have h3 : (rowProj L * (Aᴴ * colProj L) * B).trace =
      (Aᴴ * (colProj L * B * rowProj L)).trace := by
    rw [Matrix.mul_assoc (rowProj L), trace_mul_comm (rowProj L), Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, h2, h3]

/-- Scoped `Matrix.Norms.Frobenius` inner-product self-adjointness of `lowRankTangentProj L`. -/
theorem frobenius_inner_lowRankTangentProj_left (L A B : Matrix m n 𝕜) :
    (open scoped Matrix.Norms.Frobenius in ⟪lowRankTangentProj L A, B⟫_𝕜) =
      (open scoped Matrix.Norms.Frobenius in ⟪A, lowRankTangentProj L B⟫_𝕜) := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul]
  exact trace_conjTranspose_lowRankTangentProj_mul L A B

/-- The low-rank tangent subspace `T_L = range (lowRankTangentProj L)` at `L : Matrix m n 𝕜`. -/
def lowRankTangentSubspace (L : Matrix m n 𝕜) : Submodule 𝕜 (Matrix m n 𝕜) :=
  LinearMap.range (lowRankTangentProjLinearMap L)

/-- Definitional expansion of `Matrix.lowRankTangentSubspace`. -/
theorem lowRankTangentSubspace_def (L : Matrix m n 𝕜) :
    lowRankTangentSubspace L = LinearMap.range (lowRankTangentProjLinearMap L) := rfl

/-- Membership characterization for `lowRankTangentSubspace L`:
`Z ∈ lowRankTangentSubspace L ↔ lowRankTangentProj L Z = Z ↔ (1 - P_col) Z (1 - P_row) = 0`. -/
theorem mem_lowRankTangentSubspace_iff {L Z : Matrix m n 𝕜} :
    Z ∈ lowRankTangentSubspace L ↔ lowRankTangentProj L Z = Z := by
  rw [lowRankTangentSubspace_def, LinearMap.mem_range]
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun hZ ↦ ⟨Z, hZ⟩⟩
  rw [← hH, lowRankTangentProjLinearMap_apply, lowRankTangentProj_idem]

/-- Normal-space characterization of `lowRankTangentSubspace L`:
`Z ∈ lowRankTangentSubspace L ↔ (1 - colProj L) * Z * (1 - rowProj L) = 0`. -/
theorem mem_lowRankTangentSubspace_iff_compl_eq_zero {L Z : Matrix m n 𝕜} :
    Z ∈ lowRankTangentSubspace L ↔ (1 - colProj L) * Z * (1 - rowProj L) = 0 := by
  rw [mem_lowRankTangentSubspace_iff, eq_comm, ← sub_eq_zero (a := Z), sub_lowRankTangentProj_eq]

/-- `L` itself belongs to `lowRankTangentSubspace L`. -/
theorem self_mem_lowRankTangentSubspace (L : Matrix m n 𝕜) : L ∈ lowRankTangentSubspace L :=
  mem_lowRankTangentSubspace_iff.mpr (lowRankTangentProj_self L)

/-- Every tangent projection lies in `lowRankTangentSubspace L`. -/
theorem lowRankTangentProj_mem_lowRankTangentSubspace (L H : Matrix m n 𝕜) :
    lowRankTangentProj L H ∈ lowRankTangentSubspace L :=
  ⟨H, rfl⟩

/-- **Orthogonal-projection characterization** of `lowRankTangentProj L` onto
`lowRankTangentSubspace L` with respect to the Frobenius inner product: `P = lowRankTangentProj L H`
is the unique element of `lowRankTangentSubspace L` such that `H - P` is Frobenius-orthogonal to
every `Z ∈ lowRankTangentSubspace L`. -/
theorem eq_lowRankTangentProj_iff_mem_and_trace_orthogonal {L H P : Matrix m n 𝕜} :
    P = lowRankTangentProj L H ↔
      P ∈ lowRankTangentSubspace L ∧
        ∀ Z ∈ lowRankTangentSubspace L, ((H - P)ᴴ * Z).trace = 0 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨lowRankTangentProj_mem_lowRankTangentSubspace L H, fun Z hZ ↦ ?_⟩
    have hZeq : lowRankTangentProj L Z = Z := mem_lowRankTangentSubspace_iff.mp hZ
    rw [conjTranspose_sub, Matrix.sub_mul, trace_sub,
      trace_conjTranspose_lowRankTangentProj_mul L H Z, hZeq, sub_self]
  · rintro ⟨hP, horth⟩
    have hdiff_mem : P - lowRankTangentProj L H ∈ lowRankTangentSubspace L :=
      (lowRankTangentSubspace L).sub_mem hP (lowRankTangentProj_mem_lowRankTangentSubspace L H)
    have hZ := horth (P - lowRankTangentProj L H) hdiff_mem
    have hH : ((H - lowRankTangentProj L H)ᴴ * (P - lowRankTangentProj L H)).trace = 0 := by
      have hdeq : lowRankTangentProj L (P - lowRankTangentProj L H) =
          P - lowRankTangentProj L H := mem_lowRankTangentSubspace_iff.mp hdiff_mem
      rw [conjTranspose_sub, Matrix.sub_mul, trace_sub,
        trace_conjTranspose_lowRankTangentProj_mul L H _, hdeq, sub_self]
    have hsub : ((P - lowRankTangentProj L H)ᴴ * (P - lowRankTangentProj L H)).trace = 0 := by
      have hid : H - P = (H - lowRankTangentProj L H) - (P - lowRankTangentProj L H) := by abel
      rw [hid, conjTranspose_sub, Matrix.sub_mul, trace_sub, hH, zero_sub, neg_eq_zero] at hZ
      exact hZ
    open scoped Matrix.Norms.Frobenius in
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_zero, sub_eq_zero] at hsub
    exact hsub

/-- **Pythagorean Frobenius identity** for `lowRankTangentProj`:
`matrixFrobNorm H ^ 2 = matrixFrobNorm (lowRankTangentProj L H) ^ 2 +
  matrixFrobNorm (H - lowRankTangentProj L H) ^ 2`. -/
theorem matrixFrobNorm_sq_eq_add_lowRankTangentProj (L H : Matrix m n 𝕜) :
    matrixFrobNorm H ^ 2 =
      matrixFrobNorm (lowRankTangentProj L H) ^ 2 +
        matrixFrobNorm (H - lowRankTangentProj L H) ^ 2 := by
  have horth : ((H - lowRankTangentProj L H)ᴴ * lowRankTangentProj L H).trace = 0 :=
    ((eq_lowRankTangentProj_iff_mem_and_trace_orthogonal (L := L) (H := H)
      (P := lowRankTangentProj L H)).mp rfl).2 _ (lowRankTangentProj_mem_lowRankTangentSubspace L H)
  have horth' : ((lowRankTangentProj L H)ᴴ * (H - lowRankTangentProj L H)).trace = 0 := by
    have hstar := congrArg star horth
    simpa only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, star_zero]
      using hstar
  have hsplit : H = lowRankTangentProj L H + (H - lowRankTangentProj L H) := by abel
  conv_lhs => rw [hsplit]
  simp only [matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_add, Matrix.add_mul,
    Matrix.mul_add, trace_add, horth, horth', add_zero, zero_add, map_add]

/-- **Frobenius contraction** of `lowRankTangentProj`:
`matrixFrobNorm (lowRankTangentProj L H) ≤ matrixFrobNorm H`. -/
theorem matrixFrobNorm_lowRankTangentProj_le (L H : Matrix m n 𝕜) :
    matrixFrobNorm (lowRankTangentProj L H) ≤ matrixFrobNorm H := by
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq_eq_add_lowRankTangentProj L H]
  linarith [sq_nonneg (matrixFrobNorm (H - lowRankTangentProj L H))]

/-- **Frobenius contraction** of the normal-space projection `H - lowRankTangentProj L H`:
`matrixFrobNorm (H - lowRankTangentProj L H) ≤ matrixFrobNorm H`. -/
theorem matrixFrobNorm_sub_lowRankTangentProj_le (L H : Matrix m n 𝕜) :
    matrixFrobNorm (H - lowRankTangentProj L H) ≤ matrixFrobNorm H := by
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_sq_eq_add_lowRankTangentProj L H]
  linarith [sq_nonneg (matrixFrobNorm (lowRankTangentProj L H))]

/-- **Spectral norm bound** on `lowRankTangentProj`:
`‖lowRankTangentProj L H‖ ≤ 2 * ‖H‖`. -/
theorem norm_lowRankTangentProj_le_two_mul (L H : Matrix m n 𝕜) :
    ‖lowRankTangentProj L H‖ ≤ 2 * ‖H‖ := by
  rw [lowRankTangentProj_eq_sub_compl]
  calc ‖H - (1 - colProj L) * H * (1 - rowProj L)‖
      ≤ ‖H‖ + ‖(1 - colProj L) * H * (1 - rowProj L)‖ := norm_sub_le _ _
    _ ≤ ‖H‖ + ‖(1 - colProj L) * H‖ * ‖1 - rowProj L‖ :=
        add_le_add le_rfl (l2_opNorm_mul _ _)
    _ ≤ ‖H‖ + (‖1 - colProj L‖ * ‖H‖) * ‖1 - rowProj L‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ‖H‖ + (1 * ‖H‖) * 1 := by
        refine add_le_add le_rfl (mul_le_mul ?_ (norm_one_sub_rowProj_le_one L)
          (norm_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right (norm_one_sub_colProj_le_one L) (norm_nonneg H)
    _ = 2 * ‖H‖ := by ring

/-- **Rank bound** on `lowRankTangentProj`: `(lowRankTangentProj L H).rank ≤ 2 * L.rank`. -/
theorem rank_lowRankTangentProj_le (L H : Matrix m n 𝕜) :
    (lowRankTangentProj L H).rank ≤ 2 * L.rank := by
  rw [lowRankTangentProj_eq_add_one_sub_colProj]
  calc (colProj L * H + (1 - colProj L) * H * rowProj L).rank
      ≤ (colProj L * H).rank + ((1 - colProj L) * H * rowProj L).rank := rank_add_le _ _
    _ ≤ (colProj L).rank + (rowProj L).rank :=
        add_le_add (rank_mul_le_left _ _) (rank_mul_le_right _ _)
    _ = 2 * L.rank := by rw [rank_colProj, rank_rowProj, two_mul]

/-- Every element `Z ∈ lowRankTangentSubspace L` has rank at most `2 * L.rank`. -/
theorem rank_le_two_mul_of_mem_lowRankTangentSubspace {L Z : Matrix m n 𝕜}
    (hZ : Z ∈ lowRankTangentSubspace L) : Z.rank ≤ 2 * L.rank := by
  rw [← mem_lowRankTangentSubspace_iff.mp hZ]
  exact rank_lowRankTangentProj_le L Z

/-- **Joint Borel measurability** of `(L, H) ↦ lowRankTangentProj L H`. -/
@[fun_prop]
theorem measurable_lowRankTangentProj :
    Measurable (fun p : Matrix m n 𝕜 × Matrix m n 𝕜 ↦ lowRankTangentProj p.1 p.2) := by
  have hm1 : Measurable (fun p : Matrix m n 𝕜 × Matrix m n 𝕜 ↦ colProj p.1 * p.2) :=
    TauCeti.measurable_matrix_mul.comp ((measurable_colProj.comp measurable_fst).prodMk
      measurable_snd)
  have hm2 : Measurable (fun p : Matrix m n 𝕜 × Matrix m n 𝕜 ↦ p.2 * rowProj p.1) :=
    TauCeti.measurable_matrix_mul.comp (measurable_snd.prodMk
      (measurable_rowProj.comp measurable_fst))
  have hm3 : Measurable (fun p : Matrix m n 𝕜 × Matrix m n 𝕜 ↦ colProj p.1 * p.2 * rowProj p.1) :=
    TauCeti.measurable_matrix_mul.comp (hm1.prodMk (measurable_rowProj.comp measurable_fst))
  rw [Matrix.measurable_iff]
  intro i j
  exact ((hm1.eval_matrix (i := i) (j := j)).add (hm2.eval_matrix (i := i) (j := j))).sub
    (hm3.eval_matrix (i := i) (j := j))

end ProjectorsAndTangent

/-! ### 3. Wei–Cai–Chan–Leung Curvature Bound & Weyl Rank Preservation -/

section CurvatureAndRankPreservation

section NoDecidableRow

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The `r`-th largest (`1`-indexed) singular value `σ_{r - 1}(X)` of `X : Matrix m n 𝕜` for
`1 ≤ r`, guarded to `0` at `r = 0`. -/
def rthSingularValue (r : ℕ) (X : Matrix m n 𝕜) : ℝ :=
  if 1 ≤ r then X.toEuclideanLin.singularValues (r - 1) else 0

/-- Definitional expansion of `Matrix.rthSingularValue`. -/
theorem rthSingularValue_def (r : ℕ) (X : Matrix m n 𝕜) :
    rthSingularValue r X = if 1 ≤ r then X.toEuclideanLin.singularValues (r - 1) else 0 := rfl

/-- At `r = 0`, `rthSingularValue 0 X = 0`. -/
@[simp]
theorem rthSingularValue_zero_left (X : Matrix m n 𝕜) : rthSingularValue 0 X = 0 := by
  simp [rthSingularValue_def]

/-- For `1 ≤ r`, `rthSingularValue r X` equals `X.toEuclideanLin.singularValues (r - 1)`. -/
theorem rthSingularValue_of_one_le {r : ℕ} (hr : 1 ≤ r) (X : Matrix m n 𝕜) :
    rthSingularValue r X = X.toEuclideanLin.singularValues (r - 1) := by
  simp [rthSingularValue_def, hr]

/-- The `r`-th singular value of the zero matrix is `0`. -/
@[simp]
theorem rthSingularValue_zero_right (r : ℕ) : rthSingularValue r (0 : Matrix m n 𝕜) = 0 := by
  simp [rthSingularValue_def]

/-- `rthSingularValue r X` is unconditionally nonnegative. -/
theorem rthSingularValue_nonneg (r : ℕ) (X : Matrix m n 𝕜) : 0 ≤ rthSingularValue r X := by
  by_cases hr : 1 ≤ r <;> simp [rthSingularValue_def, hr, X.toEuclideanLin.singularValues_nonneg]

/-- When `0 < X.rank`, `minPosSingularValue X` equals `rthSingularValue X.rank X`. -/
theorem minPosSingularValue_eq_rthSingularValue_rank {X : Matrix m n 𝕜} (hX : 0 < X.rank) :
    X.minPosSingularValue = rthSingularValue X.rank X := by
  rw [rthSingularValue_of_one_le hX, minPosSingularValue_def]

/-- Strict positivity of `X.minPosSingularValue` is equivalent to `0 < X.rank`. -/
theorem minPosSingularValue_pos_iff_rank_pos {X : Matrix m n 𝕜} :
    0 < X.minPosSingularValue ↔ 0 < X.rank := by
  simp only [minPosSingularValue_pos_iff, Nat.pos_iff_ne_zero, ne_eq,
    X.rank_eq_finrank_range_toEuclideanLin, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]

/-- **Weyl rank preservation**: if `X.rank = r` with `1 ≤ r`, `L.rank ≤ r`, and
`‖L - X‖ < X.minPosSingularValue`, then `L.rank = r`. -/
theorem rank_eq_of_rank_le_of_norm_sub_lt_minPosSingularValue {L X : Matrix m n 𝕜} {r : ℕ}
    (hX : X.rank = r) (hr : 1 ≤ r) (hL : L.rank ≤ r) (hpert : ‖L - X‖ < X.minPosSingularValue) :
    L.rank = r := by
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    L.toEuclideanLin X.toEuclideanLin (r - 1)
  have hnorm : ‖LinearMap.toContinuousLinearMap (L.toEuclideanLin - X.toEuclideanLin)‖ =
      ‖L - X‖ := by
    rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, ← map_sub]
  rw [hnorm] at hweyl
  rw [minPosSingularValue_def, hX] at hpert
  have hpos : 0 < L.toEuclideanLin.singularValues (r - 1) := by
    linarith [(abs_lt.mp (hweyl.trans_lt hpert)).1]
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← L.rank_eq_finrank_range_toEuclideanLin] at hpos
  omega

end NoDecidableRow

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Any matrix `B` whose `toEuclideanLin` is a Moore–Penrose inverse of `X.toEuclideanLin` satisfies
`‖B‖ ≤ (X.minPosSingularValue)⁻¹`. -/
private lemma norm_le_inv_minPosSingularValue_of_isMoorePenroseInverse {X : Matrix m n 𝕜}
    {B : Matrix n m 𝕜} (hMP : X.toEuclideanLin.IsMoorePenroseInverse B.toEuclideanLin) :
    ‖B‖ ≤ (X.minPosSingularValue)⁻¹ := by
  rcases eq_or_ne X 0 with rfl | hX0
  · have hB0 : B = 0 := toEuclideanLin.injective <| by
      rw [map_zero] at hMP
      simpa using (hMP.unique LinearMap.isMoorePenroseInverse_zero)
    simp [hB0]
  have hσpos : 0 < X.minPosSingularValue := minPosSingularValue_pos_iff.mpr hX0
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσpos.le) fun y ↦ ?_
  have hap : ((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B) y = B.toEuclideanLin y := rfl
  rw [hap]
  have hmem : B.toEuclideanLin y ∈ (LinearMap.ker X.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    calc ⟪u, B.toEuclideanLin y⟫_𝕜
        = ⟪u, (B.toEuclideanLin ∘ₗ X.toEuclideanLin) (B.toEuclideanLin y)⟫_𝕜 := by
          rw [LinearMap.comp_apply, hMP.apply_apply_apply' y]
      _ = ⟪(B.toEuclideanLin ∘ₗ X.toEuclideanLin) u, B.toEuclideanLin y⟫_𝕜 :=
          (hMP.isSymmetric_comp' u _).symm
      _ = 0 := by rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hu, map_zero, inner_zero_left]
  have hcoerc := X.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker hmem
  have hproj : X.toEuclideanLin (B.toEuclideanLin y) =
      (LinearMap.range X.toEuclideanLin).starProjection y := by
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self _ _) ?_
    rintro _ ⟨u, rfl⟩
    rw [inner_sub_left, ← LinearMap.comp_apply (f := X.toEuclideanLin),
      hMP.isSymmetric_comp y (X.toEuclideanLin u), LinearMap.comp_apply,
      hMP.apply_apply_apply u, sub_self]
  have hle_y : ‖X.toEuclideanLin (B.toEuclideanLin y)‖ ≤ ‖y‖ :=
    hproj ▸ (LinearMap.range X.toEuclideanLin).norm_starProjection_apply_le y
  exact (le_inv_mul_iff₀ hσpos).mpr (hcoerc.trans hle_y)

/-- Private Euclidean spectral norm bound `‖X⁺‖ ≤ (minPosSingularValue X)⁻¹` for the Moore–Penrose
pseudoinverse matrix `toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse`. -/
private lemma norm_moorePenroseInverse_matrix_le (X : Matrix m n 𝕜) :
    ‖toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse‖ ≤ (X.minPosSingularValue)⁻¹ :=
  norm_le_inv_minPosSingularValue_of_isMoorePenroseInverse
    (by simpa only [LinearEquiv.apply_symm_apply] using
      X.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse)

/-- Moore–Penrose normal-error factorization:
`X - lowRankTangentProj L X = (1 - colProj L) * (X - L) * X⁺ * (X - L) * (1 - rowProj L)`. -/
private lemma sub_lowRankTangentProj_self_eq_moorePenrose (L X : Matrix m n 𝕜) :
    X - lowRankTangentProj L X =
      (1 - colProj L) * (X - L) *
        toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse *
          (X - L) * (1 - rowProj L) := by
  let Xplus : Matrix n m 𝕜 := toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse
  have hmp : X * Xplus * X = X := by
    apply toEuclideanLin.injective
    have h1 : (X * Xplus * X).toEuclideanLin =
        X.toEuclideanLin ∘ₗ Xplus.toEuclideanLin ∘ₗ X.toEuclideanLin := by
      rw [toEuclideanLin, toLpLin_mul, toLpLin_mul, LinearMap.comp_assoc]
    rw [h1]
    simpa only [Xplus, LinearEquiv.apply_symm_apply] using
      X.toEuclideanLin.isMoorePenroseInverse_moorePenroseInverse.comp_comp_self
  have hleft : (1 - colProj L) * (X - L) = (1 - colProj L) * X := by
    rw [Matrix.mul_sub, one_sub_colProj_mul_self, sub_zero]
  have hright : (X - L) * (1 - rowProj L) = X * (1 - rowProj L) := by
    rw [Matrix.sub_mul, mul_one_sub_rowProj_self, sub_zero]
  calc X - lowRankTangentProj L X
      = (1 - colProj L) * X * (1 - rowProj L) := sub_lowRankTangentProj_eq L X
    _ = (1 - colProj L) * (X * Xplus * X) * (1 - rowProj L) := by rw [hmp]
    _ = ((1 - colProj L) * X) * Xplus * (X * (1 - rowProj L)) := by simp only [Matrix.mul_assoc]
    _ = ((1 - colProj L) * (X - L)) * Xplus * ((X - L) * (1 - rowProj L)) := by rw [hleft, hright]
    _ = (1 - colProj L) * (X - L) * Xplus * (X - L) * (1 - rowProj L) := by
        simp only [Matrix.mul_assoc]

/-- **Wei–Cai–Chan–Leung Frobenius curvature bound**: for any `L X : Matrix m n 𝕜`
with `0 < X.rank`, `matrixFrobNorm (X - lowRankTangentProj L X) ≤
  matrixFrobNorm (L - X) ^ 2 / X.minPosSingularValue`. -/
theorem matrixFrobNorm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue
    (L : Matrix m n 𝕜) {X : Matrix m n 𝕜} (hX : 0 < X.rank) :
    matrixFrobNorm (X - lowRankTangentProj L X) ≤
      matrixFrobNorm (L - X) ^ 2 / X.minPosSingularValue := by
  have hσ : 0 < X.minPosSingularValue := minPosSingularValue_pos_iff_rank_pos.mpr hX
  rw [le_div_iff₀ hσ, sub_lowRankTangentProj_self_eq_moorePenrose L X]
  let Xplus : Matrix n m 𝕜 := toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse
  have hsymmF : matrixFrobNorm (X - L) = matrixFrobNorm (L - X) := by
    rw [← neg_sub L X, matrixFrobNorm_neg]
  have hbound : matrixFrobNorm ((1 - colProj L) * (X - L) * Xplus * (X - L) * (1 - rowProj L)) ≤
      (1 * matrixFrobNorm (L - X) * (X.minPosSingularValue)⁻¹) * matrixFrobNorm (L - X) :=
    calc matrixFrobNorm ((1 - colProj L) * (X - L) * Xplus * (X - L) * (1 - rowProj L))
        ≤ matrixFrobNorm ((1 - colProj L) * (X - L) * Xplus * (X - L)) * ‖1 - rowProj L‖ :=
          matrixFrobNorm_mul_le_mul_l2_opNorm _ _
      _ ≤ matrixFrobNorm ((1 - colProj L) * (X - L) * Xplus * (X - L)) * 1 :=
          mul_le_mul_of_nonneg_left (norm_one_sub_rowProj_le_one L) (matrixFrobNorm_nonneg _)
      _ = matrixFrobNorm (((1 - colProj L) * (X - L) * Xplus) * (X - L)) := mul_one _
      _ ≤ ‖(1 - colProj L) * (X - L) * Xplus‖ * matrixFrobNorm (X - L) :=
          matrixFrobNorm_mul_le_l2_opNorm_mul _ _
      _ ≤ (‖1 - colProj L‖ * ‖X - L‖ * ‖Xplus‖) * matrixFrobNorm (X - L) :=
          mul_le_mul_of_nonneg_right ((l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)))
            (matrixFrobNorm_nonneg _)
      _ ≤ (1 * matrixFrobNorm (L - X) * (X.minPosSingularValue)⁻¹) * matrixFrobNorm (L - X) := by
          rw [hsymmF, norm_sub_rev X L]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (norm_one_sub_colProj_le_one L)
            (l2_opNorm_le_matrixFrobNorm (L - X)) (norm_nonneg _) zero_le_one)
            (norm_moorePenroseInverse_matrix_le X) (norm_nonneg _)
            (mul_nonneg zero_le_one (matrixFrobNorm_nonneg _))) (matrixFrobNorm_nonneg _)
  refine (mul_le_mul_of_nonneg_right hbound hσ.le).trans_eq ?_
  linear_combination (matrixFrobNorm (L - X)) ^ 2 * inv_mul_cancel₀ hσ.ne'

/-- **Wei–Cai–Chan–Leung spectral curvature bound**: for any `L X : Matrix m n 𝕜`
with `0 < X.rank`, `‖X - lowRankTangentProj L X‖ ≤ ‖L - X‖ ^ 2 / X.minPosSingularValue`. -/
theorem norm_sub_lowRankTangentProj_le_sq_div_minPosSingularValue
    (L : Matrix m n 𝕜) {X : Matrix m n 𝕜} (hX : 0 < X.rank) :
    ‖X - lowRankTangentProj L X‖ ≤ ‖L - X‖ ^ 2 / X.minPosSingularValue := by
  have hσ : 0 < X.minPosSingularValue := minPosSingularValue_pos_iff_rank_pos.mpr hX
  rw [le_div_iff₀ hσ, sub_lowRankTangentProj_self_eq_moorePenrose L X]
  let Xplus : Matrix n m 𝕜 := toEuclideanLin.symm X.toEuclideanLin.moorePenroseInverse
  have hbound : ‖(1 - colProj L) * (X - L) * Xplus * (X - L) * (1 - rowProj L)‖ ≤
      (1 * ‖L - X‖ * (X.minPosSingularValue)⁻¹) * ‖L - X‖ :=
    calc ‖(1 - colProj L) * (X - L) * Xplus * (X - L) * (1 - rowProj L)‖
        ≤ ‖(1 - colProj L) * (X - L) * Xplus * (X - L)‖ * ‖1 - rowProj L‖ := l2_opNorm_mul _ _
      _ ≤ ‖(1 - colProj L) * (X - L) * Xplus * (X - L)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_one_sub_rowProj_le_one L) (norm_nonneg _)
      _ = ‖((1 - colProj L) * (X - L) * Xplus) * (X - L)‖ := mul_one _
      _ ≤ ‖(1 - colProj L) * (X - L) * Xplus‖ * ‖X - L‖ := l2_opNorm_mul _ _
      _ ≤ (‖1 - colProj L‖ * ‖X - L‖ * ‖Xplus‖) * ‖X - L‖ :=
          mul_le_mul_of_nonneg_right ((l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))) (norm_nonneg _)
      _ ≤ (1 * ‖L - X‖ * (X.minPosSingularValue)⁻¹) * ‖L - X‖ := by
          rw [norm_sub_rev X L]
          exact mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_right (norm_one_sub_colProj_le_one L) (norm_nonneg _))
            (norm_moorePenroseInverse_matrix_le X) (norm_nonneg _)
            (mul_nonneg zero_le_one (norm_nonneg _))) (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right hbound hσ.le).trans_eq ?_
  linear_combination ‖L - X‖ ^ 2 * inv_mul_cancel₀ hσ.ne'

end CurvatureAndRankPreservation

/-! ### 4. Borel-Measurable Simultaneous Best Rank-`r` Approximation -/

section BestRankApprox

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Eckart–Young spectral lower bound**: for every `r : ℕ` and `X : Matrix m n 𝕜` with
`X.rank ≤ r`, `W.toEuclideanLin.singularValues r ≤ ‖X - W‖`. -/
theorem singularValues_le_l2_opNorm_sub_of_rank_le (W : Matrix m n 𝕜) {X : Matrix m n 𝕜} {r : ℕ}
    (hX : X.rank ≤ r) :
    W.toEuclideanLin.singularValues r ≤ ‖X - W‖ := by
  have hXz : X.toEuclideanLin.singularValues r = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin]
    exact hX
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    W.toEuclideanLin X.toEuclideanLin r
  have hnorm : ‖LinearMap.toContinuousLinearMap (W.toEuclideanLin - X.toEuclideanLin)‖ =
      ‖X - W‖ := by
    rw [norm_sub_rev X W, Matrix.l2_opNorm_def, LinearEquiv.trans_apply, ← map_sub]
  rw [hXz, sub_zero, abs_of_nonneg (W.toEuclideanLin.singularValues_nonneg r), hnorm] at hweyl
  exact hweyl

/-- **Existence of a Borel-measurable simultaneous Frobenius and spectral best rank-`r`
approximation** via Kuratowski–Ryll-Nardzewski measurable selection on the closed-graph
Mirsky–Eckart–Young optimal correspondence. -/
theorem exists_measurable_bestRankApprox (r : ℕ) :
    ∃ T : Matrix m n 𝕜 → Matrix m n 𝕜,
      Measurable T ∧
      ∀ W : Matrix m n 𝕜,
        (T W).rank ≤ r ∧
        matrixFrobNorm (T W - W) ^ 2 =
          (∑ j ∈ Finset.univ.filter
              (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)),
            ((toEuclideanLin W).singularValues j) ^ 2) ∧
        ‖T W - W‖ = W.toEuclideanLin.singularValues r := by
  have : PolishSpace (Matrix m n 𝕜) := inferInstance
  set S : Matrix m n 𝕜 → Set (Matrix m n 𝕜) := fun W ↦
    {X : Matrix m n 𝕜 | X.rank ≤ r ∧
      (∀ Y : Matrix m n 𝕜, Y.rank ≤ r → matrixFrobNorm (X - W) ≤ matrixFrobNorm (Y - W)) ∧
      (∀ Y : Matrix m n 𝕜, Y.rank ≤ r → ‖X - W‖ ≤ ‖Y - W‖)}
  have hFrob_sq (A : Matrix m n 𝕜) :
      matrixFrobNorm A ^ 2 =
        (@norm (Matrix m n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm A) ^ 2 := by
    rw [matrixFrobNorm_eq_frobenius_norm]
  have hmem_iff (W X : Matrix m n 𝕜) :
      X ∈ S W ↔
        X.rank ≤ r ∧
        matrixFrobNorm (X - W) ^ 2 =
          (∑ j ∈ Finset.univ.filter
              (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)),
            ((toEuclideanLin W).singularValues j) ^ 2) ∧
        ‖X - W‖ = W.toEuclideanLin.singularValues r := by
    refine ⟨fun ⟨hrk, hF, hOp⟩ ↦ ⟨hrk, ?_, ?_⟩, fun ⟨hrk, hF, hOp⟩ ↦ ⟨hrk, ?_, ?_⟩⟩
    · refine le_antisymm ?_ ?_
      · calc matrixFrobNorm (X - W) ^ 2
            ≤ matrixFrobNorm (W.truncatedSVD r - W) ^ 2 :=
              pow_le_pow_left₀ (matrixFrobNorm_nonneg _)
                (hF (W.truncatedSVD r) (W.rank_truncatedSVD_le r)) 2
          _ = matrixFrobNorm (W - W.truncatedSVD r) ^ 2 := by
              rw [← neg_sub W (W.truncatedSVD r), matrixFrobNorm_neg]
          _ = _ := by rw [hFrob_sq]; exact W.frobenius_norm_sub_truncatedSVD_sq r
      · calc _ ≤ (@norm (Matrix m n 𝕜) Matrix.frobeniusSeminormedAddCommGroup.toNorm
              (W - X)) ^ 2 := W.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hrk
          _ = matrixFrobNorm (X - W) ^ 2 := by
              rw [← hFrob_sq, ← neg_sub X W, matrixFrobNorm_neg]
    · refine le_antisymm ?_ (singularValues_le_l2_opNorm_sub_of_rank_le W hrk)
      have h1 := hOp (W.truncatedSVD r) (W.rank_truncatedSVD_le r)
      rwa [norm_sub_rev (W.truncatedSVD r) W, W.l2_opNorm_sub_truncatedSVD r] at h1
    · intro Y hY
      refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
      rw [hF, ← neg_sub W Y, matrixFrobNorm_neg, hFrob_sq]
      exact W.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hY
    · intro Y hY; rw [hOp]; exact singularValues_le_l2_opNorm_sub_of_rank_le W hY
  have hne (W : Matrix m n 𝕜) : (S W).Nonempty := by
    refine ⟨W.truncatedSVD r, (hmem_iff W _).mpr ⟨W.rank_truncatedSVD_le r, ?_, ?_⟩⟩
    · rw [← neg_sub W (W.truncatedSVD r), matrixFrobNorm_neg, hFrob_sq]
      exact W.frobenius_norm_sub_truncatedSVD_sq r
    · rw [norm_sub_rev (W.truncatedSVD r) W]; exact W.l2_opNorm_sub_truncatedSVD r
  have hgF : IsClosed {q : Matrix m n 𝕜 × Matrix m n 𝕜 |
      ∀ Y : Matrix m n 𝕜, Y.rank ≤ r → matrixFrobNorm (q.2 - q.1) ≤ matrixFrobNorm (Y - q.1)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun Y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_matrixFrobNorm.comp (continuous_snd.sub continuous_fst))
        (continuous_matrixFrobNorm.comp (continuous_const.sub continuous_fst))
  have hgOp : IsClosed {q : Matrix m n 𝕜 × Matrix m n 𝕜 |
      ∀ Y : Matrix m n 𝕜, Y.rank ≤ r → ‖q.2 - q.1‖ ≤ ‖Y - q.1‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun Y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_norm.comp (continuous_snd.sub continuous_fst))
        (continuous_norm.comp (continuous_const.sub continuous_fst))
  have hgraph : IsClosed {q : Matrix m n 𝕜 × Matrix m n 𝕜 | q.2 ∈ S q.1} :=
    ((isClosed_setOfPred_rank_le r).preimage continuous_snd).inter (hgF.inter hgOp)
  have hclosed (W : Matrix m n 𝕜) : IsClosed (S W) :=
    hgraph.preimage (continuous_const.prodMk continuous_id)
  have hK {K : Set (Matrix m n 𝕜)} (hK : IsCompact K) :
      IsClosed {W : Matrix m n 𝕜 | (S W ∩ K).Nonempty} := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hc : IsClosed {q : Matrix m n 𝕜 × K | (q.2 : Matrix m n 𝕜) ∈ S q.1} :=
      hgraph.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
    convert isClosedMap_fst_of_compactSpace _ hc using 1
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
      Subtype.exists, exists_prop]
    exact ⟨fun ⟨X, hXS, hXK⟩ ↦ ⟨X, hXK, hXS⟩, fun ⟨X, hXK, hXS⟩ ↦ ⟨X, hXS, hXK⟩⟩
  have hSmeas (U : Set (Matrix m n 𝕜)) (hU : IsOpen U) :
      MeasurableSet {W : Matrix m n 𝕜 | (S W ∩ U).Nonempty} := by
    obtain ⟨C, hCc, -, hCU, -⟩ := hU.exists_iUnion_isClosed
    set K : ℕ → ℕ → Set (Matrix m n 𝕜) := fun k j ↦ C k ∩ compactCovering (Matrix m n 𝕜) j
    have hKc (k j : ℕ) : IsCompact (K k j) :=
      (isCompact_compactCovering (Matrix m n 𝕜) j).inter_left (hCc k)
    have hKU : {W : Matrix m n 𝕜 | (S W ∩ U).Nonempty} =
        ⋃ k, ⋃ j, {W : Matrix m n 𝕜 | (S W ∩ K k j).Nonempty} := by
      ext W
      simp only [K, Set.mem_ofPred_eq, Set.mem_iUnion, ← Set.nonempty_iUnion, ← Set.inter_iUnion,
        iUnion_compactCovering, Set.inter_univ, ← hCU]
    rw [hKU]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun j ↦ (hK (hKc k j)).measurableSet
  obtain ⟨T, hT, hTS⟩ := TauCeti.exists_measurable_forall_mem hclosed hne hSmeas
  exact ⟨T, hT, fun W ↦ (hmem_iff W (T W)).mp (hTS W)⟩

/-- **Borel-measurable simultaneous Frobenius and spectral best rank-`r` approximation**
`Matrix.bestRankApprox r W`, chosen canonically via Kuratowski–Ryll-Nardzewski measurable
selection. -/
def bestRankApprox (r : ℕ) : Matrix m n 𝕜 → Matrix m n 𝕜 :=
  (exists_measurable_bestRankApprox (𝕜 := 𝕜) (m := m) (n := n) r).choose

/-- Definitional unfolding of `Matrix.bestRankApprox`. -/
theorem bestRankApprox_def (r : ℕ) :
    bestRankApprox (𝕜 := 𝕜) (m := m) (n := n) r =
      (exists_measurable_bestRankApprox (𝕜 := 𝕜) (m := m) (n := n) r).choose := rfl

/-- **Borel measurability of `Matrix.bestRankApprox r`**. -/
@[fun_prop]
theorem measurable_bestRankApprox (r : ℕ) :
    Measurable (bestRankApprox r : Matrix m n 𝕜 → Matrix m n 𝕜) :=
  (exists_measurable_bestRankApprox (𝕜 := 𝕜) (m := m) (n := n) r).choose_spec.1

/-- `bestRankApprox r W` has rank at most `r`. -/
theorem rank_bestRankApprox_le (r : ℕ) (W : Matrix m n 𝕜) :
    (bestRankApprox r W).rank ≤ r :=
  ((exists_measurable_bestRankApprox r).choose_spec.2 W).1

/-- **Exact Frobenius tail error** of `Matrix.bestRankApprox`:
`matrixFrobNorm (bestRankApprox r W - W) ^ 2 = ∑_{j ≥ r} σ_j(W) ^ 2`. -/
theorem matrixFrobNorm_bestRankApprox_sub_sq (r : ℕ) (W : Matrix m n 𝕜) :
    matrixFrobNorm (bestRankApprox r W - W) ^ 2 =
      ∑ j ∈ Finset.univ.filter
          (fun j : Fin (min (Fintype.card n) (Fintype.card m)) ↦ r ≤ (j : ℕ)),
        ((toEuclideanLin W).singularValues j) ^ 2 :=
  ((exists_measurable_bestRankApprox r).choose_spec.2 W).2.1

/-- **Exact Euclidean spectral error** of `Matrix.bestRankApprox`:
`‖bestRankApprox r W - W‖ = σ_r(W)`. -/
theorem l2_opNorm_bestRankApprox_sub (r : ℕ) (W : Matrix m n 𝕜) :
    ‖bestRankApprox r W - W‖ = W.toEuclideanLin.singularValues r :=
  ((exists_measurable_bestRankApprox r).choose_spec.2 W).2.2

/-- **Eckart–Young Frobenius optimality** of `Matrix.bestRankApprox`: for every `X` with
`X.rank ≤ r`, `matrixFrobNorm (bestRankApprox r W - W) ≤ matrixFrobNorm (X - W)`. -/
theorem matrixFrobNorm_bestRankApprox_sub_le {r : ℕ} (W : Matrix m n 𝕜) {X : Matrix m n 𝕜}
    (hX : X.rank ≤ r) :
    matrixFrobNorm (bestRankApprox r W - W) ≤ matrixFrobNorm (X - W) := by
  refine (sq_le_sq₀ (matrixFrobNorm_nonneg _) (matrixFrobNorm_nonneg _)).mp ?_
  rw [matrixFrobNorm_bestRankApprox_sub_sq, ← neg_sub W X, matrixFrobNorm_neg,
    matrixFrobNorm_eq_frobenius_norm]
  exact W.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le hX

/-- **Eckart–Young spectral optimality** of `Matrix.bestRankApprox`: for every `X` with
`X.rank ≤ r`, `‖bestRankApprox r W - W‖ ≤ ‖X - W‖`. -/
theorem l2_opNorm_bestRankApprox_sub_le {r : ℕ} (W : Matrix m n 𝕜) {X : Matrix m n 𝕜}
    (hX : X.rank ≤ r) :
    ‖bestRankApprox r W - W‖ ≤ ‖X - W‖ := by
  rw [l2_opNorm_bestRankApprox_sub]
  exact singularValues_le_l2_opNorm_sub_of_rank_le W hX

/-- **Frobenius `2`-quasi-optimality** of `Matrix.bestRankApprox`: for every `X` with `X.rank ≤ r`,
`matrixFrobNorm (bestRankApprox r W - X) ≤ 2 * matrixFrobNorm (W - X)`. -/
theorem matrixFrobNorm_bestRankApprox_sub_le_two_mul_of_rank_le {r : ℕ} (W : Matrix m n 𝕜)
    {X : Matrix m n 𝕜} (hX : X.rank ≤ r) :
    matrixFrobNorm (bestRankApprox r W - X) ≤ 2 * matrixFrobNorm (W - X) := by
  have hsplit : bestRankApprox r W - X = (bestRankApprox r W - W) + (W - X) := by abel
  have hsymm : matrixFrobNorm (X - W) = matrixFrobNorm (W - X) := by
    rw [← neg_sub W X, matrixFrobNorm_neg]
  calc matrixFrobNorm (bestRankApprox r W - X)
      ≤ matrixFrobNorm (bestRankApprox r W - W) + matrixFrobNorm (W - X) :=
        hsplit ▸ matrixFrobNorm_add_le _ _
    _ ≤ matrixFrobNorm (X - W) + matrixFrobNorm (W - X) :=
        add_le_add (matrixFrobNorm_bestRankApprox_sub_le W hX) le_rfl
    _ = 2 * matrixFrobNorm (W - X) := by rw [hsymm]; ring

/-- **Spectral `2`-quasi-optimality** of `Matrix.bestRankApprox`: for every `X` with `X.rank ≤ r`,
`‖bestRankApprox r W - X‖ ≤ 2 * ‖W - X‖`. -/
theorem l2_opNorm_bestRankApprox_sub_le_two_mul_of_rank_le {r : ℕ} (W : Matrix m n 𝕜)
    {X : Matrix m n 𝕜} (hX : X.rank ≤ r) :
    ‖bestRankApprox r W - X‖ ≤ 2 * ‖W - X‖ := by
  calc ‖bestRankApprox r W - X‖
      = ‖(bestRankApprox r W - W) + (W - X)‖ := by abel_nf
    _ ≤ ‖bestRankApprox r W - W‖ + ‖W - X‖ := norm_add_le _ _
    _ ≤ ‖X - W‖ + ‖W - X‖ := add_le_add (l2_opNorm_bestRankApprox_sub_le W hX) le_rfl
    _ = 2 * ‖W - X‖ := by rw [norm_sub_rev X W, two_mul]

/-- If `W.rank ≤ r`, `bestRankApprox r W` reproduces `W` exactly. -/
theorem bestRankApprox_eq_self_of_rank_le {r : ℕ} {W : Matrix m n 𝕜} (hW : W.rank ≤ r) :
    bestRankApprox r W = W := by
  have hle := matrixFrobNorm_bestRankApprox_sub_le W hW
  rw [sub_self, matrixFrobNorm_zero] at hle
  exact sub_eq_zero.mp (matrixFrobNorm_eq_zero_iff.mp
    (le_antisymm hle (matrixFrobNorm_nonneg _)))

/-- At `r = 0`, `bestRankApprox 0 W = 0`. -/
@[simp]
theorem bestRankApprox_zero (W : Matrix m n 𝕜) : bestRankApprox 0 W = 0 := by
  by_contra hne
  have hpos : 0 < (bestRankApprox 0 W).rank :=
    minPosSingularValue_pos_iff_rank_pos.mp (minPosSingularValue_pos_iff.mpr hne)
  have hle := rank_bestRankApprox_le 0 W
  omega

/-- `bestRankApprox r 0 = 0` for every `r : ℕ`. -/
@[simp]
theorem bestRankApprox_zero_right (r : ℕ) : bestRankApprox r (0 : Matrix m n 𝕜) = 0 :=
  bestRankApprox_eq_self_of_rank_le (by simp)

end BestRankApprox

/-! ### 5. Nontrivial Separation Witnesses on `Fin 2` -/

section SeparationWitnesses

private lemma colProj_diag_one_zero_fin_two :
    colProj (Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) = Matrix.of ![![(1 : ℝ), 0], ![0, 0]] := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  have hLH : L.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  have hLidem : L * L = L := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hsym : L.toEuclideanLin.IsSymmetricProjection := by
    refine ⟨?_, isSymmetric_toEuclideanLin_iff.mpr hLH⟩
    change L.toEuclideanLin ∘ₗ L.toEuclideanLin = L.toEuclideanLin
    rw [← toLpLin_mul (p := 2) (q := 2) (r := 2) L L, hLidem]
  rcases LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hsym with ⟨_, heq⟩
  apply toEuclideanLin.injective
  rw [toEuclideanLin_colProj, ← heq]

private lemma rank_diag_one_zero_fin_two :
    (Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).rank = 1 := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  have hne : L ≠ 0 := fun h ↦ by simpa [L] using congrArg (fun M ↦ M 0 0) h
  have hpos : 0 < L.rank :=
    minPosSingularValue_pos_iff_rank_pos.mp (minPosSingularValue_pos_iff.mpr hne)
  have hdet0 : L.det = 0 := by rw [Matrix.det_fin_two]; norm_num [L]
  have hne2 : L.rank ≠ 2 := fun h2 ↦ by
    have hinj : Function.Injective L.mulVec :=
      L.rank_eq_card_iff_mulVec_injective.mp (by simpa using h2)
    exact ((L.isUnit_iff_isUnit_det).mp (L.mulVec_injective_iff_isUnit.mp hinj)).ne_zero hdet0
  have hle2 : L.rank ≤ 2 := (L.rank_le_card_width).trans_eq (Fintype.card_fin 2)
  exact le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne hle2 hne2)) hpos

/-- **Positive witness on `Fin 2`** for `Matrix.lowRankTangentSubspace` and sharp attainment of
`rank ≤ 2 * L.rank`: for the rank-`1` projector `L = diag(1, 0)` on `Matrix (Fin 2) (Fin 2) ℝ`,
the anti-diagonal matrix `Z = ![![0, 1], ![1, 0]]` satisfies `Z ∈ lowRankTangentSubspace L` and
`Z.rank = 2 = 2 * L.rank`. -/
theorem exists_mem_lowRankTangentSubspace_fin_two :
    ∃ L Z : Matrix (Fin 2) (Fin 2) ℝ,
      L.rank = 1 ∧ Z.rank = 2 ∧ Z ∈ lowRankTangentSubspace L := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hLH : L.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  have hrow : rowProj L = L := by rw [rowProj_def, hLH.eq, colProj_diag_one_zero_fin_two]
  have hZmem : Z ∈ lowRankTangentSubspace L := by
    rw [mem_lowRankTangentSubspace_iff, lowRankTangentProj_def, colProj_diag_one_zero_fin_two,
      hrow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Z]
  have hZrk : Z.rank = 2 := by
    have hdet : Z.det ≠ 0 := by rw [Matrix.det_fin_two]; norm_num [Z]
    exact Z.rank_of_isUnit ((Z.isUnit_iff_isUnit_det).mpr hdet.isUnit)
  exact ⟨L, Z, rank_diag_one_zero_fin_two, hZrk, hZmem⟩

/-- **Negative witness on `Fin 2`** for `Matrix.lowRankTangentSubspace`: for `L = diag(1, 0)`,
`Z = diag(0, 1)` satisfies `Z ∉ lowRankTangentSubspace L` and `lowRankTangentProj L Z = 0`. -/
theorem exists_not_mem_lowRankTangentSubspace_fin_two :
    ∃ L Z : Matrix (Fin 2) (Fin 2) ℝ,
      L ≠ 0 ∧ Z ≠ 0 ∧ Z ∉ lowRankTangentSubspace L ∧ lowRankTangentProj L Z = 0 := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![0, 1]]
  have hLH : L.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [L]
  have hrow : rowProj L = L := by rw [rowProj_def, hLH.eq, colProj_diag_one_zero_fin_two]
  have hproj0 : lowRankTangentProj L Z = 0 := by
    rw [lowRankTangentProj_def, colProj_diag_one_zero_fin_two, hrow]
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, Z]
  have hZne : Z ≠ 0 := fun h ↦ by simpa [Z] using congrArg (fun M ↦ M 1 1) h
  have hLne : L ≠ 0 := fun h ↦ by simpa [L] using congrArg (fun M ↦ M 0 0) h
  refine ⟨L, Z, hLne, hZne, fun hmem ↦ hZne ?_, hproj0⟩
  rw [← mem_lowRankTangentSubspace_iff.mp hmem, hproj0]

/-- **Strict truncation witness on `Fin 2`** for `Matrix.bestRankApprox`: for the `2 × 2` identity
matrix `1 : Matrix (Fin 2) (Fin 2) ℝ`, `bestRankApprox 1 1` has rank `1` and unit spectral
approximation error `‖bestRankApprox 1 1 - 1‖ = 1`. -/
theorem exists_bestRankApprox_ne_self_fin_two :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
      (bestRankApprox 1 W).rank = 1 ∧ bestRankApprox 1 W ≠ W ∧ ‖bestRankApprox 1 W - W‖ = 1 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨W, ?_, ?_, ?_⟩
  · have hle : (bestRankApprox 1 W).rank ≤ 1 := rank_bestRankApprox_le 1 W
    have hne0 : bestRankApprox 1 W ≠ 0 := by
      intro h0
      let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
      have hF := matrixFrobNorm_bestRankApprox_sub_le (r := 1) W
        (X := P) rank_diag_one_zero_fin_two.le
      rw [h0, zero_sub, matrixFrobNorm_neg] at hF
      have hsq := pow_le_pow_left₀ (matrixFrobNorm_nonneg _) hF 2
      have hWsq : matrixFrobNorm W ^ 2 = 2 := by
        rw [matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num [W, Matrix.one_apply]
      have hPsq : matrixFrobNorm (P - W) ^ 2 = 1 := by
        rw [matrixFrobNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num [P, W, Matrix.one_apply]
      linarith
    have hpos : 0 < (bestRankApprox 1 W).rank :=
      minPosSingularValue_pos_iff_rank_pos.mp (minPosSingularValue_pos_iff.mpr hne0)
    omega
  · intro heq
    have hle := rank_bestRankApprox_le 1 W
    rw [heq, show W = 1 from rfl, rank_one, Fintype.card_fin] at hle
    omega
  · rw [l2_opNorm_bestRankApprox_sub]
    have hinv := l2_opNorm_inv_eq_inv_singularValues_pred (A := W) isUnit_one
    have hnorm1 : ‖W⁻¹‖ = 1 := by simp [W]
    rw [hnorm1, ← inv_one] at hinv
    exact _root_.inv_inj.mp hinv.symm

end SeparationWitnesses

end Matrix

end
