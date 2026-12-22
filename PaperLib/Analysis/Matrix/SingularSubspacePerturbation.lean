module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Gap.Distance
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Matrix Singular Subspace Perturbation: Weyl, Wedin, and Rank-2 Gram Spectra

General matrix singular value and left singular subspace perturbation theory for finite real
matrices on top of `Mathlib`'s Euclidean matrix operators and `Matrix.Norms.Frobenius`,
`TauCeti`'s singular value and subspace-gap APIs, and `PaperLib`'s orthonormal-column,
Kronecker, and unitary SVD modules inside `namespace Matrix`. (The one-sided Cai–Zhang perturbation
theorems live in `PaperLib.Analysis.Matrix.CaiZhangPerturbation`.)

## Main declarations

* `Matrix.spectralNorm`, `Matrix.singularValue`, `Matrix.abs_singularValue_sub_le`: spectral norm,
  `k`-th singular value, Weyl perturbation, and rank–positivity equivalences.
* `Matrix.kronecker_isOrthonormalCols`, `Matrix.exists_isOrthonormalCols_compl`,
  `Matrix.isOrthonormalCols_kronecker_one_compl`: Kronecker preservation, orthogonal complements,
  and orthonormal invariance of spectral/Frobenius norms, singular values, and rank.
* `Matrix.rank_and_singularValue_of_proj_approx`: left-projection rank, row/column space, and
  smallest-singular-value preservation (spectral and Frobenius forms).
* `Matrix.IsTopLeftSingularBasis`, `Matrix.exists_isTopLeftSingularBasis`,
  `Matrix.isTopLeftSingularBasis_iff_of_rank_eq`, `Matrix.spectralNorm_proj_sub_le_two_mul_div`,
  `Matrix.wedin_sinTheta_bound`: top-`r` left singular subspace API, rank-`r` perturbation bound,
  and Wedin's unrestricted `sin Θ` theorem.
* `Matrix.singularValue_one_rankTwoGram`, `Matrix.singularValue_one_sq_of_mul_transpose_eq_rankTwo`,
  `Matrix.mul_div_le_rankTwo_min_eigenvalue`: exact `2 × 2` Gram eigenvalue/singular-value formula.
-/

@[expose] public section

open scoped InnerProductSpace Kronecker Matrix

namespace Matrix

/-! ### Private Euclidean Helpers -/

section PrivateHelpers

private theorem toEuclideanLin_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private theorem mul_toEuclideanLin_eq {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_eq_sum_sq_aux {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_eq_trace_aux {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq_aux, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq]

end PrivateHelpers

/-! ### 1. Spectral Norm and Matrix Singular Values -/

section SpectralAndSingularValue

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]

/-- The Euclidean spectral (operator) norm `‖A.toEuclideanLin‖` of `A : Matrix m n ℝ`. -/
noncomputable def spectralNorm [DecidableEq n] (A : Matrix m n ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖

/-- Definitional expansion of `Matrix.spectralNorm`. -/
theorem spectralNorm_def [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm A = ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ := rfl

open scoped Matrix.Norms.L2Operator in
/-- `Matrix.spectralNorm` coincides with Mathlib's scoped `Matrix.Norms.L2Operator` norm. -/
theorem spectralNorm_eq_l2OpNorm [DecidableEq n] (A : Matrix m n ℝ) : spectralNorm A = ‖A‖ := rfl

/-- `Matrix.spectralNorm` is nonnegative. -/
theorem spectralNorm_nonneg [DecidableEq n] (A : Matrix m n ℝ) : 0 ≤ spectralNorm A := norm_nonneg _

/-- The spectral norm of the zero matrix is zero. -/
@[simp] theorem spectralNorm_zero [DecidableEq n] : spectralNorm (0 : Matrix m n ℝ) = 0 := by
  simp [spectralNorm_def]

/-- `Matrix.spectralNorm A` vanishes if and only if `A = 0`. -/
@[simp] theorem spectralNorm_eq_zero_iff [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm A = 0 ↔ A = 0 := by
  rw [spectralNorm_def, norm_eq_zero]
  refine ⟨fun h ↦ Matrix.toEuclideanLin.injective ?_, fun h ↦ by subst h; ext x; simp⟩
  ext x i
  simpa using congrArg (fun v : EuclideanSpace ℝ m ↦ v i) (ContinuousLinearMap.ext_iff.mp h x)

/-- Negation preserves `Matrix.spectralNorm`. -/
@[simp] theorem spectralNorm_neg [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm (-A) = spectralNorm A := by
  rw [spectralNorm_def, spectralNorm_def, map_neg, map_neg, norm_neg]

/-- `Matrix.spectralNorm (A - B)` is symmetric in `A` and `B`. -/
theorem spectralNorm_sub_rev [DecidableEq n] (A B : Matrix m n ℝ) :
    spectralNorm (A - B) = spectralNorm (B - A) := by rw [← spectralNorm_neg, neg_sub]

/-- Triangle inequality for `Matrix.spectralNorm`. -/
theorem spectralNorm_add_le [DecidableEq n] (A B : Matrix m n ℝ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  rw [spectralNorm_def, spectralNorm_def, spectralNorm_def, map_add, map_add]; exact norm_add_le _ _

/-- Subtraction triangle inequality for `Matrix.spectralNorm`. -/
theorem spectralNorm_sub_le [DecidableEq n] (A B : Matrix m n ℝ) :
    spectralNorm (A - B) ≤ spectralNorm A + spectralNorm B := by
  rw [sub_eq_add_neg]; exact (spectralNorm_add_le A (-B)).trans_eq (by rw [spectralNorm_neg])

/-- Homogeneity of `Matrix.spectralNorm` under real scalar multiplication. -/
@[simp] theorem spectralNorm_smul [DecidableEq n] (c : ℝ) (A : Matrix m n ℝ) :
    spectralNorm (c • A) = |c| * spectralNorm A := by
  rw [spectralNorm_def, spectralNorm_def, map_smul, map_smul, norm_smul, Real.norm_eq_abs]

/-- Transposition preserves `Matrix.spectralNorm`. -/
@[simp] theorem spectralNorm_transpose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm Aᵀ = spectralNorm A := by
  rw [spectralNorm_def, spectralNorm_def,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    show Aᵀ = Aᴴ by ext i j; simp [Matrix.conjTranspose_apply],
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- Submultiplicativity of `Matrix.spectralNorm`. -/
theorem spectralNorm_mul_le [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  rw [spectralNorm_def, spectralNorm_def, spectralNorm_def,
    show LinearMap.toContinuousLinearMap (A * B).toEuclideanLin =
        (LinearMap.toContinuousLinearMap A.toEuclideanLin).comp
          (LinearMap.toContinuousLinearMap B.toEuclideanLin) from
      ContinuousLinearMap.ext fun x ↦ mul_toEuclideanLin_eq A B x]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Operator-norm bound `‖A.toEuclideanLin x‖ ≤ spectralNorm A * ‖x‖`. -/
theorem norm_toEuclideanLin_le_spectralNorm [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) : ‖A.toEuclideanLin x‖ ≤ spectralNorm A * ‖x‖ :=
  (LinearMap.toContinuousLinearMap A.toEuclideanLin).le_opNorm x

/-- Characterization of `spectralNorm A ≤ c` for `0 ≤ c` via Euclidean vector norms. -/
theorem spectralNorm_le_iff [DecidableEq n] {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c) :
    spectralNorm A ≤ c ↔ ∀ x : EuclideanSpace ℝ n, ‖A.toEuclideanLin x‖ ≤ c * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_iff hc

open scoped Matrix.Norms.Frobenius in
/-- The spectral norm never exceeds the Frobenius norm: `spectralNorm A ≤ ‖A‖`. -/
theorem spectralNorm_le_frobenius_norm [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm A ≤ ‖A‖ := (spectralNorm_le_iff (norm_nonneg A)).mpr fun x ↦
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp <| by
    rw [mul_pow, frobenius_norm_sq_eq_sum_sq_aux, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [toEuclideanLin_coord, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x.ofLp j)

/-- `C*`-identity for the real spectral norm: `spectralNorm (Aᵀ * A) = spectralNorm A ^ 2`. -/
@[simp] theorem spectralNorm_transpose_mul_self [DecidableEq n] (A : Matrix m n ℝ) :
    spectralNorm (Aᵀ * A) = spectralNorm A ^ 2 := by
  classical
  refine le_antisymm ((spectralNorm_mul_le _ _).trans_eq (by rw [spectralNorm_transpose, sq])) ?_
  have hspec : spectralNorm A ≤ Real.sqrt (spectralNorm (Aᵀ * A)) :=
    (spectralNorm_le_iff (Real.sqrt_nonneg _)).mpr fun x ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
        rw [mul_pow, Real.sq_sqrt (spectralNorm_nonneg _), ← real_inner_self_eq_norm_sq,
          inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq]
        exact (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
          (norm_toEuclideanLin_le_spectralNorm _ x) (norm_nonneg _)).trans_eq (by ring)
  exact (pow_le_pow_left₀ (spectralNorm_nonneg A) hspec 2).trans_eq
    (Real.sq_sqrt (spectralNorm_nonneg _))

/-- `C*`-identity for the right Gram matrix: `spectralNorm (A * Aᵀ) = spectralNorm A ^ 2`. -/
@[simp] theorem spectralNorm_mul_transpose_self [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) : spectralNorm (A * Aᵀ) = spectralNorm A ^ 2 := by
  simpa only [transpose_transpose, spectralNorm_transpose] using spectralNorm_transpose_mul_self Aᵀ

/-- The `k`-th singular value `σ_k(A)` (0-indexed, nonincreasing, zero-padded beyond rank) of
`A : Matrix m n ℝ`, via `LinearMap.singularValues A.toEuclideanLin`. -/
noncomputable def singularValue [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) : ℝ :=
  A.toEuclideanLin.singularValues k

/-- Definitional expansion of `Matrix.singularValue`. -/
theorem singularValue_def [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) :
    A.singularValue k = A.toEuclideanLin.singularValues k := rfl

/-- Every singular value is nonnegative. -/
theorem singularValue_nonneg [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) :
    0 ≤ A.singularValue k := A.toEuclideanLin.singularValues_nonneg k

/-- All singular values of the zero matrix vanish. -/
@[simp] theorem singularValue_zero [DecidableEq n] (k : ℕ) :
    (0 : Matrix m n ℝ).singularValue k = 0 := by simp [singularValue_def]

/-- The largest singular value `A.singularValue 0` equals `Matrix.spectralNorm A`. -/
theorem singularValue_zero_eq_spectralNorm [DecidableEq n] (A : Matrix m n ℝ) :
    A.singularValue 0 = spectralNorm A :=
  (LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero A.toEuclideanLin).symm

/-- Singular values are nonincreasing in the index `k`. -/
theorem singularValue_antitone [DecidableEq n] (A : Matrix m n ℝ) : Antitone A.singularValue :=
  A.toEuclideanLin.singularValues_antitone

/-- A real matrix and its transpose have identical singular values. -/
@[simp] theorem singularValue_transpose [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) : Aᵀ.singularValue k = A.singularValue k := by
  rw [singularValue_def, singularValue_def,
    show Aᵀ = Aᴴ by ext i j; simp [Matrix.conjTranspose_apply],
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

/-- `A.singularValue k = 0` if and only if `A.rank ≤ k`. -/
theorem singularValue_eq_zero_iff [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) :
    A.singularValue k = 0 ↔ A.rank ≤ k := by
  rw [singularValue_def, Matrix.rank_eq_finrank_range_toEuclideanLin,
    LinearMap.singularValues_eq_zero_iff_le_finrank_range]

/-- Singular values at indices `k ≥ A.rank` vanish. -/
theorem singularValue_eq_zero_of_rank_le [DecidableEq n] {A : Matrix m n ℝ} {k : ℕ}
    (hk : A.rank ≤ k) : A.singularValue k = 0 := (singularValue_eq_zero_iff A k).mpr hk

/-- `0 < A.singularValue k` if and only if `k < A.rank`. -/
theorem singularValue_pos_iff [DecidableEq n] (A : Matrix m n ℝ) (k : ℕ) :
    0 < A.singularValue k ↔ k < A.rank := by
  rw [singularValue_def, Matrix.rank_eq_finrank_range_toEuclideanLin,
    LinearMap.singularValues_pos_iff_lt_finrank_range]

/-- Singular values at indices `k < A.rank` are strictly positive. -/
theorem singularValue_pos_of_lt_rank [DecidableEq n] {A : Matrix m n ℝ} {k : ℕ}
    (hk : k < A.rank) : 0 < A.singularValue k := (singularValue_pos_iff A k).mpr hk

/-- **Weyl's singular value perturbation bound (spectral norm)**:
`|A.singularValue k - B.singularValue k| ≤ spectralNorm (A - B)`. -/
theorem abs_singularValue_sub_le [DecidableEq n] (A B : Matrix m n ℝ) (k : ℕ) :
    |A.singularValue k - B.singularValue k| ≤ spectralNorm (A - B) := by
  simpa only [singularValue_def, spectralNorm_def, map_sub] using
    LinearMap.abs_singularValues_sub_singularValues_le A.toEuclideanLin B.toEuclideanLin k

open scoped Matrix.Norms.Frobenius in
/-- **Weyl's singular value perturbation bound (Frobenius norm)**:
`|A.singularValue k - B.singularValue k| ≤ ‖A - B‖`. -/
theorem abs_singularValue_sub_le_frobenius_norm [DecidableEq n] (A B : Matrix m n ℝ) (k : ℕ) :
    |A.singularValue k - B.singularValue k| ≤ ‖A - B‖ :=
  (abs_singularValue_sub_le A B k).trans (spectralNorm_le_frobenius_norm (A - B))

/-- Lower stretch bound `A.singularValue (r - 1) * ‖x‖ ≤ ‖A.toEuclideanLin x‖` for `1 ≤ r`. -/
theorem singularValue_min_mul_norm_le_norm_apply {r : ℕ} (hr : 1 ≤ r)
    (A : Matrix m (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) :
    A.singularValue (r - 1) * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  refine A.toEuclideanLin.singularValues_mul_norm_le_norm_apply
    (A.toEuclideanLin.rightSingularBasis.mem_spanIndices_iff.mpr fun i hi ↦ False.elim ?_)
  have hi' : (i : ℕ) < r := by simpa [finrank_euclideanSpace] using i.isLt
  exact hi (by simp only [Set.mem_ofPred_eq]; omega)

end SpectralAndSingularValue

/-! ### 2. Orthonormal-Column Algebra, Complements, Projections, and Kronecker Preservation -/

section OrthonormalColsAlgebra

variable {m n r s p : Type*}

/-- The Kronecker product of two matrices with orthonormal columns has orthonormal columns. -/
theorem kronecker_isOrthonormalCols {R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq r] [DecidableEq s]
    {U : Matrix m r R} {V : Matrix n s R}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) : (U ⊗ₖ V).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, transpose_kronecker, ← mul_kronecker_mul,
    isOrthonormalCols_iff.mp hU, isOrthonormalCols_iff.mp hV, one_kronecker_one]

/-- Special case: if `U.IsOrthonormalCols`, then `(U ⊗ₖ 1).IsOrthonormalCols`. -/
theorem IsOrthonormalCols.kronecker_one {R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] [DecidableEq r] [DecidableEq n]
    {U : Matrix m r R} (hU : U.IsOrthonormalCols) :
    (U ⊗ₖ (1 : Matrix n n R)).IsOrthonormalCols :=
  kronecker_isOrthonormalCols hU isOrthonormalCols_one

/-- Orthogonal complement preservation under Kronecker product with the identity matrix `1`. -/
theorem isOrthonormalCols_kronecker_one_compl {R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] [Fintype n] [DecidableEq n]
    {U : Matrix m r R} {U_perp : Matrix m s R}
    (hU : U.IsOrthonormalCols) (hUp : U_perp.IsOrthonormalCols)
    (horth : Uᵀ * U_perp = 0) (hsum : U * Uᵀ + U_perp * U_perpᵀ = 1) :
    (U ⊗ₖ (1 : Matrix n n R)).IsOrthonormalCols ∧
    (U_perp ⊗ₖ (1 : Matrix n n R)).IsOrthonormalCols ∧
    (U ⊗ₖ (1 : Matrix n n R))ᵀ * (U_perp ⊗ₖ (1 : Matrix n n R)) = 0 ∧
    (U ⊗ₖ (1 : Matrix n n R)) * (U ⊗ₖ (1 : Matrix n n R))ᵀ +
      (U_perp ⊗ₖ (1 : Matrix n n R)) * (U_perp ⊗ₖ (1 : Matrix n n R))ᵀ = 1 := by
  refine ⟨hU.kronecker_one, hUp.kronecker_one, ?_, ?_⟩
  · rw [transpose_kronecker, ← mul_kronecker_mul, horth, zero_kronecker]
  · rw [transpose_kronecker, transpose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
      transpose_one, Matrix.mul_one, ← add_kronecker, hsum, one_kronecker_one]

section RealOrthonormalCols

variable [Fintype m] [Fintype n] [Fintype r] [Fintype s] [Fintype p]

/-- A real matrix `U` with orthonormal columns induces a `LinearIsometry` via `U.toEuclideanLin`. -/
noncomputable def IsOrthonormalCols.toLinearIsometry [DecidableEq r] {U : Matrix m r ℝ}
    (hU : U.IsOrthonormalCols) : EuclideanSpace ℝ r →ₗᵢ[ℝ] EuclideanSpace ℝ m :=
  { U.toEuclideanLin with
    norm_map' := fun x ↦ by
      classical
      have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq,
          isOrthonormalCols_iff.mp hU, one_toEuclideanLin_apply]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

/-- Left multiplication by `U` with orthonormal columns preserves Euclidean vector norms. -/
theorem IsOrthonormalCols.norm_toEuclideanLin [DecidableEq r] {U : Matrix m r ℝ}
    (hU : U.IsOrthonormalCols) (x : EuclideanSpace ℝ r) : ‖U.toEuclideanLin x‖ = ‖x‖ :=
  hU.toLinearIsometry.norm_map x

/-- For `U.IsOrthonormalCols`, `(U * Uᵀ).toEuclideanLin` is the orthogonal projection onto
`LinearMap.range U.toEuclideanLin`. -/
theorem IsOrthonormalCols.toEuclideanLin_mul_transpose_eq_starProjection
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin =
      (LinearMap.range U.toEuclideanLin).starProjection := by
  let S := LinearMap.range U.toEuclideanLin
  have hS : ∀ x ∈ S, (U * Uᵀ).toEuclideanLin x = x := by
    rintro _ ⟨y, rfl⟩
    rw [← mul_toEuclideanLin_eq, Matrix.mul_assoc, isOrthonormalCols_iff.mp hU, Matrix.mul_one]
  have hSorth : ∀ y ∈ Sᗮ, (U * Uᵀ).toEuclideanLin y = 0 := fun y hy ↦ by
    have hUT : Uᵀ.toEuclideanLin y = 0 := by
      ext j
      have h0 : ⟪U.toEuclideanLin (EuclideanSpace.single j 1), y⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (⟨EuclideanSpace.single j 1, rfl⟩ : U.toEuclideanLin _ ∈ S) hy
      rw [inner_toEuclideanLin_transpose] at h0
      simpa [EuclideanSpace.inner_single_left] using h0
    rw [mul_toEuclideanLin_eq, hUT, map_zero]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx : S.starProjection x + Sᗮ.starProjection x = x :=
    Submodule.starProjection_add_starProjection_orthogonal x
  change (U * Uᵀ).toEuclideanLin x = S.starProjection x
  conv_lhs => rw [← hx]
  rw [map_add, hS _ (S.starProjection_apply_mem x), hSorth _ (Sᗮ.starProjection_apply_mem x),
    add_zero]

/-- For `U.IsOrthonormalCols`, `(1 - U * Uᵀ).toEuclideanLin` is the orthogonal projection onto
`(LinearMap.range U.toEuclideanLin)ᗮ`. -/
theorem IsOrthonormalCols.toEuclideanLin_one_sub_mul_transpose_eq_starProjection
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    LinearMap.toContinuousLinearMap (1 - U * Uᵀ).toEuclideanLin =
      (LinearMap.range U.toEuclideanLin)ᗮ.starProjection := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 := ContinuousLinearMap.ext_iff.mp hU.toEuclideanLin_mul_transpose_eq_starProjection x
  have h2 := Submodule.starProjection_orthogonal_val (K := LinearMap.range U.toEuclideanLin) x
  change (1 - U * Uᵀ).toEuclideanLin x = _
  rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply, h2]; exact congrArg (x - ·) h1

/-- Left multiplication by an orthonormal-column matrix preserves all singular values. -/
theorem IsOrthonormalCols.singularValue_mul_left [DecidableEq r] [DecidableEq n]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (M : Matrix r n ℝ) (k : ℕ) :
    (U * M).singularValue k = M.singularValue k := by
  rw [singularValue_def, singularValue_def,
    show (U * M).toEuclideanLin = hU.toLinearIsometry.toLinearMap.comp M.toEuclideanLin from
      LinearMap.ext (mul_toEuclideanLin_eq U M), LinearMap.singularValues_linearIsometry_comp]

/-- Right multiplication by `Vᵀ` (`V.IsOrthonormalCols`) preserves all singular values. -/
theorem IsOrthonormalCols.singularValue_mul_transpose_right [DecidableEq n] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : V.IsOrthonormalCols) (M : Matrix m r ℝ) (k : ℕ) :
    (M * Vᵀ).singularValue k = M.singularValue k := by
  classical
  rw [← singularValue_transpose (M * Vᵀ), transpose_mul, transpose_transpose,
    hV.singularValue_mul_left, singularValue_transpose]

/-- Projection-compression singular value identity: `σ_k(V Vᵀ M) = σ_k(Vᵀ M)`. -/
theorem IsOrthonormalCols.singularValue_mul_transpose_mul [DecidableEq r] [DecidableEq n]
    {V : Matrix m r ℝ} (hV : V.IsOrthonormalCols) (M : Matrix m n ℝ) (k : ℕ) :
    (V * Vᵀ * M).singularValue k = (Vᵀ * M).singularValue k := by
  rw [Matrix.mul_assoc, hV.singularValue_mul_left]

/-- Left multiplication by an orthonormal-column matrix preserves `Matrix.spectralNorm`. -/
theorem IsOrthonormalCols.spectralNorm_mul_left [DecidableEq r] [DecidableEq n]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) (M : Matrix r n ℝ) :
    spectralNorm (U * M) = spectralNorm M := by
  rw [← singularValue_zero_eq_spectralNorm, ← singularValue_zero_eq_spectralNorm,
    hU.singularValue_mul_left]

/-- Right multiplication by `Vᵀ` (`V.IsOrthonormalCols`) preserves `Matrix.spectralNorm`. -/
theorem IsOrthonormalCols.spectralNorm_mul_transpose_right [DecidableEq n] [DecidableEq r]
    {V : Matrix n r ℝ} (hV : V.IsOrthonormalCols) (M : Matrix m r ℝ) :
    spectralNorm (M * Vᵀ) = spectralNorm M := by
  rw [← singularValue_zero_eq_spectralNorm, ← singularValue_zero_eq_spectralNorm,
    hV.singularValue_mul_transpose_right]

/-- An orthonormal-column matrix has spectral norm at most `1`. -/
theorem IsOrthonormalCols.spectralNorm_le_one [DecidableEq r] {U : Matrix m r ℝ}
    (hU : U.IsOrthonormalCols) : spectralNorm U ≤ 1 :=
  (spectralNorm_le_iff zero_le_one).mpr fun x ↦ by rw [hU.norm_toEuclideanLin, one_mul]

/-- The orthogonal projector `U * Uᵀ` has spectral norm at most `1`. -/
theorem IsOrthonormalCols.spectralNorm_mul_transpose_self_le_one [DecidableEq m] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) : spectralNorm (U * Uᵀ) ≤ 1 := by
  rw [spectralNorm_def, hU.toEuclideanLin_mul_transpose_eq_starProjection]
  exact Submodule.starProjection_norm_le _

/-- The complementary projector `1 - U * Uᵀ` has spectral norm at most `1`. -/
theorem IsOrthonormalCols.spectralNorm_one_sub_mul_transpose_self_le_one
    [DecidableEq m] [DecidableEq r] {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    spectralNorm (1 - U * Uᵀ) ≤ 1 := by
  rw [spectralNorm_def, hU.toEuclideanLin_one_sub_mul_transpose_eq_starProjection]
  exact Submodule.starProjection_norm_le _

open scoped Matrix.Norms.Frobenius in
/-- Left multiplication by an orthonormal-column matrix preserves the Frobenius norm. -/
theorem IsOrthonormalCols.frobenius_norm_mul_left_eq [DecidableEq r] {U : Matrix m r ℝ}
    (hU : U.IsOrthonormalCols) (M : Matrix r n ℝ) : ‖U * M‖ = ‖M‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_trace_aux, frobenius_norm_sq_eq_trace_aux, hU.transpose_mul_self_mul]

open scoped Matrix.Norms.Frobenius in
/-- Right multiplication by `Vᵀ` (`V.IsOrthonormalCols`) preserves the Frobenius norm. -/
theorem IsOrthonormalCols.frobenius_norm_mul_transpose_right [DecidableEq r] {V : Matrix n r ℝ}
    (hV : V.IsOrthonormalCols) (M : Matrix m r ℝ) : ‖M * Vᵀ‖ = ‖M‖ := by
  rw [← Matrix.frobenius_norm_transpose (M * Vᵀ), transpose_mul, transpose_transpose,
    hV.frobenius_norm_mul_left_eq, Matrix.frobenius_norm_transpose]

open scoped Matrix.Norms.Frobenius in
/-- Mixed spectral–Frobenius submultiplicativity on the left: `‖A * B‖ ≤ spectralNorm A * ‖B‖`. -/
theorem frobenius_norm_mul_le_spectralNorm_mul [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) : ‖A * B‖ ≤ spectralNorm A * ‖B‖ :=
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (spectralNorm_nonneg _) (norm_nonneg _))).mp <| by
    rw [frobenius_norm_sq_eq_sum_sq_aux, Finset.sum_comm, mul_pow, frobenius_norm_sq_eq_sum_sq_aux,
      Finset.sum_comm (s := (Finset.univ : Finset n)) (t := (Finset.univ : Finset p)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 fun k ↦ B k j
    rw [← show ‖v‖ ^ 2 = ∑ k, (B k j) ^ 2 by rw [EuclideanSpace.norm_sq_eq]; simp [v],
      ← show ‖A.toEuclideanLin v‖ ^ 2 = ∑ i, ((A * B) i j) ^ 2 by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Real.norm_eq_abs], ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_spectralNorm A v) 2

open scoped Matrix.Norms.Frobenius in
/-- Mixed Frobenius–spectral submultiplicativity on the right: `‖A * B‖ ≤ ‖A‖ * spectralNorm B`. -/
theorem frobenius_norm_mul_le_mul_spectralNorm [DecidableEq p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) : ‖A * B‖ ≤ ‖A‖ * spectralNorm B := by
  classical
  rw [← Matrix.frobenius_norm_transpose (A * B), transpose_mul, mul_comm]
  simpa only [Matrix.frobenius_norm_transpose, spectralNorm_transpose] using
    frobenius_norm_mul_le_spectralNorm_mul Bᵀ Aᵀ

omit [Fintype n] in
/-- Left multiplication by an orthonormal-column matrix preserves matrix rank. -/
theorem IsOrthonormalCols.rank_mul_left [DecidableEq r] {V : Matrix m r ℝ}
    (hV : V.IsOrthonormalCols) (M : Matrix r n ℝ) : (V * M).rank = M.rank := by
  have hinj : Function.Injective V.mulVecLin := fun x y h ↦ by
    have h' := congrArg Vᵀ.mulVecLin h
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, isOrthonormalCols_iff.mp hV,
      Matrix.one_mulVec] using h'
  have hrange : Set.range (V * M).col = V.mulVecLin '' Set.range M.col := by
    ext v
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    refine exists_congr fun j ↦ ?_
    have hcol : (V * M).col j = V.mulVecLin (M.col j) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply]
    rw [hcol]
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col, hrange,
    ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective V.mulVecLin hinj _).symm.finrank_eq

omit [Fintype n] in
/-- Projection-compression rank identity: `(V * Vᵀ * M).rank = (Vᵀ * M).rank`. -/
theorem IsOrthonormalCols.rank_mul_transpose_mul [DecidableEq r] {V : Matrix m r ℝ}
    (hV : V.IsOrthonormalCols) (M : Matrix m n ℝ) : (V * Vᵀ * M).rank = (Vᵀ * M).rank := by
  rw [Matrix.mul_assoc, hV.rank_mul_left]

/-- **Existence of an orthonormal complement** for any real orthonormal-column matrix
`U : Matrix m r ℝ`: there exists `U_perp : Matrix m (Fin (|m| - |r|)) ℝ` with orthonormal
columns, `Uᵀ * U_perp = 0`, and `U * Uᵀ + U_perp * U_perpᵀ = 1`. -/
theorem exists_isOrthonormalCols_compl_of_fintype [DecidableEq m] [DecidableEq r]
    {U : Matrix m r ℝ} (hU : U.IsOrthonormalCols) :
    ∃ U_perp : Matrix m (Fin (Fintype.card m - Fintype.card r)) ℝ,
      U_perp.IsOrthonormalCols ∧ Uᵀ * U_perp = 0 ∧ U * Uᵀ + U_perp * U_perpᵀ = 1 := by
  let S : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range U.toEuclideanLin
  have hSperp : Module.finrank ℝ (Sᗮ : Submodule ℝ (EuclideanSpace ℝ m)) =
      Fintype.card m - Fintype.card r := by
    have hadd := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
      hU.rank_eq_card] at hadd; omega
  let b : OrthonormalBasis (Fin (Fintype.card m - Fintype.card r)) ℝ Sᗮ :=
    (stdOrthonormalBasis ℝ Sᗮ).reindex (finCongr hSperp)
  let U_perp : Matrix m (Fin (Fintype.card m - Fintype.card r)) ℝ :=
    Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ m).ofLp i
  have hUp_apply : ∀ j, U_perp.toEuclideanLin (EuclideanSpace.single j 1) = (b j : _) := fun j ↦ by
    ext i; simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct, U_perp]
  have hUp_orth : U_perp.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext j k; rw [Matrix.one_apply]
    have hinner : (U_perpᵀ * U_perp) j k = ⟪b j, b k⟫_ℝ := by
      rw [Submodule.coe_inner]
      simp only [U_perp, Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
  have horth : Uᵀ * U_perp = 0 := by
    ext j k
    have hUcol : ∀ i, (U.toEuclideanLin (EuclideanSpace.single j 1)).ofLp i = U i j := fun i ↦ by
      simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct]
    have hinner : (Uᵀ * U_perp) j k =
        ⟪U.toEuclideanLin (EuclideanSpace.single j 1), (b k : EuclideanSpace ℝ m)⟫_ℝ := by
      simp only [U_perp, Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, hUcol]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact hinner.trans <| Submodule.inner_right_of_mem_orthogonal
      (⟨EuclideanSpace.single j 1, rfl⟩ : U.toEuclideanLin _ ∈ S) (b k).property
  have hrange : LinearMap.range U_perp.toEuclideanLin = Sᗮ := Submodule.eq_of_le_of_finrank_eq
    (by rintro _ ⟨y, rfl⟩
        rw [show y = ∑ j, y.ofLp j • EuclideanSpace.single j (1 : ℝ) by
          ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
        exact Submodule.sum_mem _ fun j _ ↦ by
          rw [map_smul, hUp_apply j]; exact Submodule.smul_mem _ _ (b j).property)
    (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hUp_orth.rank_eq_card,
      Fintype.card_fin, hSperp])
  have hsum : U * Uᵀ + U_perp * U_perpᵀ = 1 := by
    apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro x
    have hS : ∀ v ∈ S, (U * Uᵀ + U_perp * U_perpᵀ).toEuclideanLin v = v := by
      rintro _ ⟨y, rfl⟩
      rw [← mul_toEuclideanLin_eq, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        isOrthonormalCols_iff.mp hU, show U_perpᵀ * U = 0 by
          simpa only [transpose_mul, transpose_transpose, transpose_zero] using
            congrArg transpose horth, Matrix.mul_one, Matrix.mul_zero, add_zero]
    have hSp : ∀ v ∈ Sᗮ, (U * Uᵀ + U_perp * U_perpᵀ).toEuclideanLin v = v := by
      rw [← hrange]; rintro _ ⟨y, rfl⟩
      rw [← mul_toEuclideanLin_eq, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        horth, isOrthonormalCols_iff.mp hUp_orth, Matrix.mul_zero, Matrix.mul_one, zero_add]
    rw [one_toEuclideanLin_apply]
    conv_lhs => rw [← Submodule.starProjection_add_starProjection_orthogonal (K := S) x]
    rw [map_add, hS _ (S.starProjection_apply_mem x), hSp _ (Sᗮ.starProjection_apply_mem x),
      Submodule.starProjection_add_starProjection_orthogonal]
  exact ⟨U_perp, hUp_orth, horth, hsum⟩

/-- **Existence of an orthonormal complement** on `Fin m × Fin r`: for
`U : Matrix (Fin m) (Fin r) ℝ` with `U.IsOrthonormalCols`, there exists
`U_perp : Matrix (Fin m) (Fin (m - r)) ℝ` with orthonormal columns, `Uᵀ * U_perp = 0`, and
`U * Uᵀ + U_perp * U_perpᵀ = 1`. -/
theorem exists_isOrthonormalCols_compl {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) :
    ∃ U_perp : Matrix (Fin m) (Fin (m - r)) ℝ,
      U_perp.IsOrthonormalCols ∧ Uᵀ * U_perp = 0 ∧ U * Uᵀ + U_perp * U_perpᵀ = 1 := by
  generalize hk : m - r = k
  have hk' : k = Fintype.card (Fin m) - Fintype.card (Fin r) := by simp [← hk]
  subst hk'; exact exists_isOrthonormalCols_compl_of_fintype hU

/-- Equal-rank projector difference norm equals the complementary cross-product norm
`spectralNorm (Uhat_perpᵀ * U)` (the `sin Θ` spectral norm). -/
theorem spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul [DecidableEq m] [DecidableEq r]
    [DecidableEq s] {U Uhat : Matrix m r ℝ} {Uhat_perp : Matrix m s ℝ}
    (hU : U.IsOrthonormalCols) (hUhat : Uhat.IsOrthonormalCols)
    (hUp : Uhat_perp.IsOrthonormalCols) (hsum : Uhat * Uhatᵀ + Uhat_perp * Uhat_perpᵀ = 1) :
    spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) = spectralNorm (Uhat_perpᵀ * U) := by
  let L := LinearMap.range U.toEuclideanLin; let Lhat := LinearMap.range Uhat.toEuclideanLin
  have hfin : Module.finrank ℝ L = Module.finrank ℝ Lhat := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin, hU.rank_eq_card, hUhat.rank_eq_card]
  rw [spectralNorm_def, map_sub, map_sub, hU.toEuclideanLin_mul_transpose_eq_starProjection,
    hUhat.toEuclideanLin_mul_transpose_eq_starProjection, ← Submodule.projectionGap_def,
    Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq L Lhat hfin,
    Submodule.directedProjectionGap_def,
    show Lhatᗮ.starProjection ∘L L.starProjection =
      LinearMap.toContinuousLinearMap ((Uhat_perp * Uhat_perpᵀ) * (U * Uᵀ)).toEuclideanLin by
      rw [eq_sub_of_add_eq' hsum, ← hUhat.toEuclideanLin_one_sub_mul_transpose_eq_starProjection,
        ← hU.toEuclideanLin_mul_transpose_eq_starProjection]
      exact ContinuousLinearMap.ext fun x ↦ (mul_toEuclideanLin_eq _ _ x).symm,
    ← spectralNorm_def, show (Uhat_perp * Uhat_perpᵀ) * (U * Uᵀ) =
      Uhat_perp * ((Uhat_perpᵀ * U) * Uᵀ) by simp only [Matrix.mul_assoc],
    hUp.spectralNorm_mul_left, hU.spectralNorm_mul_transpose_right]

end RealOrthonormalCols
end OrthonormalColsAlgebra

/-! ### 3. Left-Projection Structure Preservation -/

section LeftProjectionPreservation

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Left-projection structure preservation**: if `A` has rank `r ≥ 1`, `U` has orthonormal
columns, and `2 * spectralNorm (U * Uᵀ * A - A) < A.singularValue (r - 1)`, then `U * Uᵀ * A`
and `Uᵀ * A` have rank `r`, `U * Uᵀ * A` preserves the row space of `A` and column space of `U`,
and `(Uᵀ * A).singularValue (r - 1) = (U * Uᵀ * A).singularValue (r - 1) ≥ σ_{r-1}(A) / 2`. -/
theorem rank_and_singularValue_of_proj_approx {r : ℕ} (hr : 1 ≤ r)
    {A : Matrix m n ℝ} (hArank : A.rank = r) {U : Matrix m (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (hpert : 2 * spectralNorm (U * Uᵀ * A - A) < A.singularValue (r - 1)) :
    (U * Uᵀ * A).rank = r ∧
    (Uᵀ * A).rank = r ∧
    LinearMap.range (U * Uᵀ * A)ᵀ.mulVecLin = LinearMap.range Aᵀ.mulVecLin ∧
    (Uᵀ * A).singularValue (r - 1) = (U * Uᵀ * A).singularValue (r - 1) ∧
    A.singularValue (r - 1) / 2 ≤ (U * Uᵀ * A).singularValue (r - 1) ∧
    LinearMap.range (U * Uᵀ * A).mulVecLin = LinearMap.range U.mulVecLin := by
  set B : Matrix m n ℝ := U * Uᵀ * A
  have hσ_pos : 0 < A.singularValue (r - 1) := singularValue_pos_of_lt_rank (by omega)
  have hB_sv_gt : A.singularValue (r - 1) / 2 < B.singularValue (r - 1) := by
    have h1 := (abs_sub_le_iff.mp (abs_singularValue_sub_le B A (r - 1))).2; linarith
  have hB_rank_ge : r ≤ B.rank := by
    have hlt := (singularValue_pos_iff B (r - 1)).mp (by linarith); omega
  have hB_rank_le : B.rank ≤ r := by
    calc B.rank = (U * (Uᵀ * A)).rank := by simp only [B, Matrix.mul_assoc]
      _ ≤ U.rank := Matrix.rank_mul_le_left U (Uᵀ * A)
      _ = r := by rw [hU.rank_eq_card, Fintype.card_fin]
  have hB_rank : B.rank = r := le_antisymm hB_rank_le hB_rank_ge
  have hrow : LinearMap.range Bᵀ.mulVecLin = LinearMap.range Aᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [show Bᵀ = Aᵀ * (U * Uᵀ) by simp only [B, transpose_mul, transpose_transpose,
        Matrix.mul_assoc], Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
        Matrix.rank_transpose, Matrix.rank_transpose, hB_rank, hArank]
  have hcol : LinearMap.range B.mulVecLin = LinearMap.range U.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [show B = U * (Uᵀ * A) by simp only [B, Matrix.mul_assoc], Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
        hB_rank, hU.rank_eq_card, Fintype.card_fin]
  exact ⟨hB_rank, by rw [← hU.rank_mul_transpose_mul A, hB_rank], hrow,
    (hU.singularValue_mul_transpose_mul A (r - 1)).symm, hB_sv_gt.le, hcol⟩

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm corollary of `Matrix.rank_and_singularValue_of_proj_approx`. -/
theorem rank_and_singularValue_of_proj_approx_frobenius_norm {r : ℕ} (hr : 1 ≤ r)
    {A : Matrix m n ℝ} (hArank : A.rank = r) {U : Matrix m (Fin r) ℝ} (hU : U.IsOrthonormalCols)
    (hpert : 2 * ‖U * Uᵀ * A - A‖ < A.singularValue (r - 1)) :
    (U * Uᵀ * A).rank = r ∧
    (Uᵀ * A).rank = r ∧
    LinearMap.range (U * Uᵀ * A)ᵀ.mulVecLin = LinearMap.range Aᵀ.mulVecLin ∧
    (Uᵀ * A).singularValue (r - 1) = (U * Uᵀ * A).singularValue (r - 1) ∧
    A.singularValue (r - 1) / 2 ≤ (U * Uᵀ * A).singularValue (r - 1) ∧
    LinearMap.range (U * Uᵀ * A).mulVecLin = LinearMap.range U.mulVecLin :=
  rank_and_singularValue_of_proj_approx hr hArank hU
    (lt_of_le_of_lt (by gcongr; exact spectralNorm_le_frobenius_norm _) hpert)

end LeftProjectionPreservation

/-! ### 4. Top-`r` Left Singular Subspace and Wedin's `sin Θ` Theorem -/

section Wedin

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- `U : Matrix m (Fin r) ℝ` is a **top-`r` left singular basis** of `A : Matrix m n ℝ` if its
columns are orthonormal, `L = range U.toEuclideanLin` is invariant under `A * Aᵀ`,
`‖Aᵀ x‖ ≥ σ_{r-1}(A) ‖x‖` on `L` (`r ≥ 1`), and `‖Aᵀ y‖ ≤ σ_r(A) ‖y‖` on `Lᗮ`. -/
def IsTopLeftSingularBasis (A : Matrix m n ℝ) (r : ℕ) (U : Matrix m (Fin r) ℝ) : Prop :=
  U.IsOrthonormalCols ∧
  (∀ x ∈ LinearMap.range U.toEuclideanLin,
    (A * Aᵀ).toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin) ∧
  (∀ x ∈ LinearMap.range U.toEuclideanLin,
    (if r = 0 then 0 else A.singularValue (r - 1)) * ‖x‖ ≤ ‖Aᵀ.toEuclideanLin x‖) ∧
  (∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
    ‖Aᵀ.toEuclideanLin y‖ ≤ A.singularValue r * ‖y‖)

/-- Definitional unfolding of `Matrix.IsTopLeftSingularBasis`. -/
theorem isTopLeftSingularBasis_def (A : Matrix m n ℝ) (r : ℕ) (U : Matrix m (Fin r) ℝ) :
    IsTopLeftSingularBasis A r U ↔
      U.IsOrthonormalCols ∧
      (∀ x ∈ LinearMap.range U.toEuclideanLin,
        (A * Aᵀ).toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin) ∧
      (∀ x ∈ LinearMap.range U.toEuclideanLin,
        (if r = 0 then 0 else A.singularValue (r - 1)) * ‖x‖ ≤
          ‖Aᵀ.toEuclideanLin x‖) ∧
      (∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
        ‖Aᵀ.toEuclideanLin y‖ ≤ A.singularValue r * ‖y‖) := Iff.rfl

/-- Every real matrix `A : Matrix m n ℝ` admits a top-`r` left singular basis whenever
`r ≤ Fintype.card m`. -/
theorem exists_isTopLeftSingularBasis (A : Matrix m n ℝ) {r : ℕ} (hr : r ≤ Fintype.card m) :
    ∃ U : Matrix m (Fin r) ℝ, IsTopLeftSingularBasis A r U := by
  let b := Aᵀ.toEuclideanLin.rightSingularBasis
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  let idx : Fin r → Fin (Module.finrank ℝ (EuclideanSpace ℝ m)) :=
    fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt (hdim ▸ hr)⟩
  let U : Matrix m (Fin r) ℝ := Matrix.of fun i j ↦ (b (idx j)).ofLp i
  have hUcol : ∀ j : Fin r,
      U.toEuclideanLin (EuclideanSpace.single j 1) = b (idx j) := fun j ↦ by
    ext i; simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct, U]
  have hUorth : U.IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext j k; rw [Matrix.one_apply]
    have hinner : (Uᵀ * U) j k = ⟪b (idx j), b (idx k)⟫_ℝ := by
      simp only [U, Matrix.mul_apply, transpose_apply, of_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]; simp [idx, Fin.ext_iff]
  let S : Set (Fin (Module.finrank ℝ (EuclideanSpace ℝ m))) := {i | (i : ℕ) < r}
  have hrange : LinearMap.range U.toEuclideanLin = b.spanIndices S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [show y = ∑ j, y.ofLp j • EuclideanSpace.single j (1 : ℝ) by
        ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [map_smul, hUcol j]; exact Submodule.smul_mem _ _ (b.mem_spanIndices_of_mem j.isLt)
    · rw [b.spanIndices_eq_span, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩; exact ⟨EuclideanSpace.single ⟨i.val, hi⟩ 1, hUcol ⟨i.val, hi⟩⟩
  have hgram_eq :
      (A * Aᵀ).toEuclideanLin = Aᵀ.toEuclideanLin.adjoint ∘ₗ Aᵀ.toEuclideanLin := by
    have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [show Aᵀ.toEuclideanLin.adjoint = A.toEuclideanLin by
      rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_adjoint]]
    exact LinearMap.ext (mul_toEuclideanLin_eq A Aᵀ)
  have hinv : ∀ x ∈ LinearMap.range U.toEuclideanLin,
      (A * Aᵀ).toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin := by
    rw [hrange, hgram_eq, b.spanIndices_eq_span]; intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun _ _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ hu) hx
    rintro _ ⟨i, hi, rfl⟩
    rw [Aᵀ.toEuclideanLin.adjoint_comp_self_rightSingularBasis i, ← b.spanIndices_eq_span]
    exact Submodule.smul_mem _ _ (b.mem_spanIndices_of_mem hi)
  have hlow : ∀ x ∈ LinearMap.range U.toEuclideanLin,
      (if r = 0 then 0 else A.singularValue (r - 1)) * ‖x‖ ≤ ‖Aᵀ.toEuclideanLin x‖ := by
    intro x hx; split_ifs with hr0
    · simp
    · rw [hrange] at hx
      simpa only [← singularValue_def, singularValue_transpose] using
        Aᵀ.toEuclideanLin.singularValues_mul_norm_le_norm_apply
          (b.spanIndices_mono (fun i hi ↦ by simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega) hx)
  have hup : ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
      ‖Aᵀ.toEuclideanLin y‖ ≤ A.singularValue r * ‖y‖ := by
    intro y hy; rw [hrange, b.orthogonal_spanIndices] at hy
    rw [show Sᶜ = {i : Fin (Module.finrank ℝ (EuclideanSpace ℝ m)) | r ≤ (i : ℕ)} by
      ext i; simp [S]] at hy
    simpa only [← singularValue_def, singularValue_transpose] using
      Aᵀ.toEuclideanLin.norm_apply_le_singularValues_mul_norm hy
  exact ⟨U, hUorth, hinv, hlow, hup⟩

private theorem proj_eq_of_isTopLeftSingularBasis_of_rank_eq {A : Matrix m n ℝ} {r : ℕ}
    (hArank : A.rank = r) {U : Matrix m (Fin r) ℝ} (hU : IsTopLeftSingularBasis A r U) :
    U * Uᵀ * A = A := by
  have hker : ∀ y ∈ (LinearMap.range U.toEuclideanLin)ᗮ,
      Aᵀ.toEuclideanLin y = 0 := fun y hy ↦ by
    have hle := hU.2.2.2 y hy
    rw [singularValue_eq_zero_of_rank_le hArank.le, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hle : LinearMap.range A.toEuclideanLin ≤ LinearMap.range U.toEuclideanLin := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range U.toEuclideanLin)]
    rintro _ ⟨v, rfl⟩ y hy
    rw [real_inner_comm, inner_toEuclideanLin_transpose, hker y hy, inner_zero_right]
  apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro v
  rw [mul_toEuclideanLin_eq]
  exact (ContinuousLinearMap.ext_iff.mp hU.1.toEuclideanLin_mul_transpose_eq_starProjection
    (A.toEuclideanLin v)).trans (Submodule.starProjection_eq_self_iff.mpr (hle ⟨v, rfl⟩))

/-- For a matrix `A` of exact rank `r`, `U : Matrix m (Fin r) ℝ` is a top-`r` left singular basis
of `A` if and only if `U` has orthonormal columns and `U * Uᵀ * A = A`. -/
theorem isTopLeftSingularBasis_iff_of_rank_eq {A : Matrix m n ℝ} {r : ℕ}
    (hArank : A.rank = r) (U : Matrix m (Fin r) ℝ) :
    IsTopLeftSingularBasis A r U ↔ U.IsOrthonormalCols ∧ U * Uᵀ * A = A := by
  refine ⟨fun h ↦ ⟨h.1, proj_eq_of_isTopLeftSingularBasis_of_rank_eq hArank h⟩, ?_⟩
  rintro ⟨hU, hUA⟩
  have hrange_eq {W : Matrix m (Fin r) ℝ} (hW : W.IsOrthonormalCols) (hWA : W * Wᵀ * A = A) :
      LinearMap.range W.toEuclideanLin = LinearMap.range A.toEuclideanLin :=
    (Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨v, rfl⟩; exact ⟨(Wᵀ * A).toEuclideanLin v, by
            rw [← mul_toEuclideanLin_eq, ← Matrix.mul_assoc, hWA]⟩)
      (by rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
        ← Matrix.rank_eq_finrank_range_toEuclideanLin, hArank, hW.rank_eq_card,
        Fintype.card_fin])).symm
  obtain ⟨U₀, hU₀⟩ := exists_isTopLeftSingularBasis A
    (by simpa only [Fintype.card_fin] using hU.card_le)
  have hsame : LinearMap.range U.toEuclideanLin = LinearMap.range U₀.toEuclideanLin :=
    (hrange_eq hU hUA).trans
      (hrange_eq hU₀.1 (proj_eq_of_isTopLeftSingularBasis_of_rank_eq hArank hU₀)).symm
  exact ⟨hU, hsame ▸ hU₀.2.1, hsame ▸ hU₀.2.2.1, hsame ▸ hU₀.2.2.2⟩

/-- **Sharp rank-`r` Wedin `sin Θ` perturbation bound**: if `A` has rank `r ≥ 1`, `U` and `Uhat`
are top-`r` left singular bases of `A` and `Ahat`, then
`spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤ 2 * spectralNorm (Ahat - A) / σ_{r-1}(A)`. -/
theorem spectralNorm_proj_sub_le_two_mul_div {A Ahat : Matrix m n ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hArank : A.rank = r) {U Uhat : Matrix m (Fin r) ℝ}
    (hU : IsTopLeftSingularBasis A r U) (hUhat : IsTopLeftSingularBasis Ahat r Uhat) :
    spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
      2 * spectralNorm (Ahat - A) / A.singularValue (r - 1) := by
  let L := LinearMap.range U.toEuclideanLin; let Lhat := LinearMap.range Uhat.toEuclideanLin
  have hσ_pos : 0 < A.singularValue (r - 1) := singularValue_pos_of_lt_rank (by omega)
  have hr0 : r ≠ 0 := by omega
  have hfin : Module.finrank ℝ L = Module.finrank ℝ Lhat := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin, hU.1.rank_eq_card, hUhat.1.rank_eq_card]
  rw [show spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) = ‖L.starProjection ∘L Lhatᗮ.starProjection‖ by
    rw [spectralNorm_def, map_sub, map_sub, hU.1.toEuclideanLin_mul_transpose_eq_starProjection,
      hUhat.1.toEuclideanLin_mul_transpose_eq_starProjection, ← Submodule.projectionGap_def,
      Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq L Lhat hfin,
      Submodule.directedProjectionGap_def, Submodule.norm_starProjection_comp_starProjection_comm]]
  have hσr_Ahat : Ahat.singularValue r ≤ spectralNorm (Ahat - A) := by
    have hw := abs_singularValue_sub_le Ahat A r
    rwa [singularValue_eq_zero_of_rank_le hArank.le, sub_zero,
      abs_of_nonneg (Ahat.singularValue_nonneg r)] at hw
  have hker_L : ∀ z ∈ Lᗮ, Aᵀ.toEuclideanLin z = 0 := fun z hz ↦ by
    have hle := hU.2.2.2 z hz; rw [singularValue_eq_zero_of_rank_le hArank.le, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _
    (div_nonneg (mul_nonneg zero_le_two (spectralNorm_nonneg _)) hσ_pos.le) fun x ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hσ_pos]
  set y : EuclideanSpace ℝ m := Lhatᗮ.starProjection x
  set w : EuclideanSpace ℝ m := L.starProjection y
  have hAw : Aᵀ.toEuclideanLin w = Aᵀ.toEuclideanLin y := by
    have hmap := congrArg Aᵀ.toEuclideanLin
      (Submodule.starProjection_add_starProjection_orthogonal (K := L) y)
    rwa [map_add, hker_L _ (Lᗮ.starProjection_apply_mem y), add_zero] at hmap
  calc A.singularValue (r - 1) * ‖(L.starProjection ∘L Lhatᗮ.starProjection) x‖
      = A.singularValue (r - 1) * ‖w‖ := rfl
    _ ≤ ‖Aᵀ.toEuclideanLin w‖ := by
        simpa only [hr0, ↓reduceIte] using hU.2.2.1 w (L.starProjection_apply_mem y)
    _ = ‖Ahatᵀ.toEuclideanLin y - (Ahat - A)ᵀ.toEuclideanLin y‖ := by
        rw [hAw, transpose_sub, map_sub, LinearMap.sub_apply, sub_sub_cancel]
    _ ≤ ‖Ahatᵀ.toEuclideanLin y‖ + ‖(Ahat - A)ᵀ.toEuclideanLin y‖ := norm_sub_le _ _
    _ ≤ Ahat.singularValue r * ‖y‖ + spectralNorm (Ahat - A)ᵀ * ‖y‖ := by
        gcongr
        · exact hUhat.2.2.2 y (Lhatᗮ.starProjection_apply_mem x)
        · exact norm_toEuclideanLin_le_spectralNorm (Ahat - A)ᵀ y
    _ ≤ 2 * spectralNorm (Ahat - A) * ‖y‖ := by
        rw [spectralNorm_transpose]; nlinarith [norm_nonneg y]
    _ ≤ 2 * spectralNorm (Ahat - A) * ‖x‖ :=
        mul_le_mul_of_nonneg_left (Lhatᗮ.norm_starProjection_apply_le x)
          (mul_nonneg zero_le_two (spectralNorm_nonneg _))

omit [DecidableEq m] in
/-- Spectral norm does not increase under two-sided compression by orthonormal-column matrices. -/
theorem spectralNorm_transpose_mul_mul_le {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {P : Matrix m a ℝ} {Q : Matrix n b ℝ}
    (hP : P.IsOrthonormalCols) (hQ : Q.IsOrthonormalCols) (M : Matrix m n ℝ) :
    spectralNorm (Pᵀ * M * Q) ≤ spectralNorm M := by
  classical
  refine (spectralNorm_mul_le _ _).trans <|
    (mul_le_mul (spectralNorm_mul_le _ _) hQ.spectralNorm_le_one (spectralNorm_nonneg _)
      (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))).trans ?_
  rw [spectralNorm_transpose, mul_one]
  exact (mul_le_mul_of_nonneg_right hP.spectralNorm_le_one (spectralNorm_nonneg _)).trans_eq
    (one_mul _)

private lemma posSemidef_orth_diag {k : Type*} [Fintype k] [DecidableEq k] {P : Matrix k k ℝ}
    (hP : P.PosSemidef) : ∃ (Qm : Matrix k k ℝ) (d : k → ℝ),
      Qmᵀ * Qm = 1 ∧ Qm * Qmᵀ = 1 ∧ (∀ i, 0 ≤ d i) ∧ P = Qm * diagonal d * Qmᵀ := by
  let U := hP.isHermitian.eigenvectorUnitary
  refine ⟨U, hP.isHermitian.eigenvalues,
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp U.property,
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp U.property,
    hP.eigenvalues_nonneg, ?_⟩
  simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
    Matrix.mul_assoc] using hP.isHermitian.spectral_theorem

/-- Symmetric positive-definite square root, inverse square root, and inverse for a symmetric matrix
`S : Matrix (Fin r) (Fin r) ℝ` satisfying the quadratic lower bound `α ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S x⟫`. -/
theorem exists_sqrt_inv_of_quad_ge {r : ℕ} {S : Matrix (Fin r) (Fin r) ℝ} {α : ℝ}
    (hα : 0 < α) (hS_symm : Sᵀ = S)
    (hS_quad : ∀ x : EuclideanSpace ℝ (Fin r), α ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ) :
    ∃ S_sqrt S_inv_sqrt S_inv : Matrix (Fin r) (Fin r) ℝ,
      S_sqrtᵀ = S_sqrt ∧ S_inv_sqrtᵀ = S_inv_sqrt ∧ S * S_inv_sqrt = S_sqrt ∧
      S_inv * S_sqrt = S_inv_sqrt ∧ S_sqrt * S_inv_sqrt = 1 ∧ S_inv_sqrt * S_sqrt = 1 ∧
      S_inv_sqrtᵀ * S * S_inv_sqrt = 1 ∧ spectralNorm S_inv_sqrt ≤ α⁻¹ ∧
      spectralNorm S_inv ≤ α⁻¹ ^ 2 ∧
      (∀ v : EuclideanSpace ℝ (Fin r), α * ‖v‖ ≤ ‖S_sqrt.toEuclideanLin v‖) := by
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hS_symm
    · let vx : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
      have hvx_pos : 0 < ‖vx‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦
        hx (funext fun i ↦ congrArg (fun w : EuclideanSpace ℝ (Fin r) ↦ w.ofLp i) h))
      have hdot : star x ⬝ᵥ (S *ᵥ x) = ⟪vx, S.toEuclideanLin vx⟫_ℝ := by
        simp only [vx, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, star_trivial,
          toEuclideanLin_coord]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hdot]; exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos hα) hvx_pos) (hS_quad vx)
  obtain ⟨Qm, d, hQl, hQr, _, hS_eq⟩ := posSemidef_orth_diag hS_pd.posSemidef
  have hQorth : Qm.IsOrthonormalCols := isOrthonormalCols_iff.mpr hQl
  have hd_ge : ∀ i, α ^ 2 ≤ d i := fun i ↦ by
    let e := Qm.toEuclideanLin (EuclideanSpace.single i 1)
    have he_norm : ‖e‖ = 1 := by rw [hQorth.norm_toEuclideanLin]; simp
    have hSe : S.toEuclideanLin e = d i • e := by
      dsimp only [e]
      rw [hS_eq, mul_toEuclideanLin_eq, mul_toEuclideanLin_eq, ← mul_toEuclideanLin_eq Qmᵀ Qm,
        hQl, one_toEuclideanLin_apply,
        show (diagonal d).toEuclideanLin (EuclideanSpace.single i 1) =
          d i • EuclideanSpace.single i 1 by
          ext j; by_cases hji : j = i <;>
            simp [hji, toEuclideanLin_coord, Matrix.mulVec_diagonal], map_smul]
    have hq := hS_quad e
    rwa [hSe, inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one,
      mul_one] at hq
  have hd_pos : ∀ i, 0 < d i := fun i ↦ lt_of_lt_of_le (sq_pos_of_pos hα) (hd_ge i)
  let S_sqrt := Qm * diagonal (fun i ↦ Real.sqrt (d i)) * Qmᵀ
  let S_inv_sqrt := Qm * diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * Qmᵀ
  let S_inv := Qm * diagonal (fun i ↦ (d i)⁻¹) * Qmᵀ
  have hmul (f g : Fin r → ℝ) : (Qm * diagonal f * Qmᵀ) * (Qm * diagonal g * Qmᵀ) =
      Qm * diagonal (fun i ↦ f i * g i) * Qmᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qmᵀ, ← Matrix.mul_assoc Qmᵀ, hQl, Matrix.one_mul,
      Matrix.mul_assoc Qm, ← Matrix.mul_assoc (diagonal f), diagonal_mul_diagonal,
      ← Matrix.mul_assoc]
  have hS_inv_sqrt_symm : S_inv_sqrtᵀ = S_inv_sqrt := by
    simp [S_inv_sqrt, transpose_mul, Matrix.mul_assoc]
  have hS_inv_sqrt_norm : spectralNorm S_inv_sqrt ≤ α⁻¹ := by
    rw [hQorth.spectralNorm_mul_transpose_right, hQorth.spectralNorm_mul_left]
    refine (spectralNorm_le_iff (inv_nonneg.mpr hα.le)).mpr fun v ↦
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [toEuclideanLin_coord, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
        have hinv_le : (Real.sqrt (d i))⁻¹ ≤ α⁻¹ := inv_anti₀ hα <| by
          rw [← Real.sqrt_sq hα.le]; exact Real.sqrt_le_sqrt (hd_ge i)
        gcongr
  refine ⟨S_sqrt, S_inv_sqrt, S_inv, by simp [S_sqrt, transpose_mul, Matrix.mul_assoc],
    hS_inv_sqrt_symm, ?_, ?_, ?_, ?_, ?_, hS_inv_sqrt_norm, ?_, ?_⟩
  · rw [hS_eq, hmul, show (fun i ↦ d i * (Real.sqrt (d i))⁻¹) = fun i ↦ Real.sqrt (d i) by
      funext i; have hne := (Real.sqrt_pos.mpr (hd_pos i)).ne'
      field_simp; exact (Real.sq_sqrt (hd_pos i).le).symm]
  · rw [hmul, show (fun i ↦ (d i)⁻¹ * Real.sqrt (d i)) = fun i ↦ (Real.sqrt (d i))⁻¹ by
      funext i; have hne := (Real.sqrt_pos.mpr (hd_pos i)).ne'; have hdne := (hd_pos i).ne'
      field_simp; exact Real.sq_sqrt (hd_pos i).le]
  · rw [hmul, show (fun i ↦ Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) = fun _ ↦ 1 by
      funext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne',
      diagonal_one, Matrix.mul_one, hQr]
  · rw [hmul, show (fun i ↦ (Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) = fun _ ↦ 1 by
      funext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne',
      diagonal_one, Matrix.mul_one, hQr]
  · rw [hS_inv_sqrt_symm, hS_eq, hmul, hmul,
      show (fun i ↦ (Real.sqrt (d i))⁻¹ * d i * (Real.sqrt (d i))⁻¹) = fun _ ↦ 1 by
        funext i; have hsq := Real.sq_sqrt (hd_pos i).le
        have hne := (Real.sqrt_pos.mpr (hd_pos i)).ne'; field_simp; linarith,
      diagonal_one, Matrix.mul_one, hQr]
  · rw [show S_inv = S_inv_sqrt * S_inv_sqrt by
      rw [hmul, show (fun i ↦ (Real.sqrt (d i))⁻¹ * (Real.sqrt (d i))⁻¹) = _ by
        funext i; rw [← mul_inv, Real.mul_self_sqrt (hd_pos i).le]], sq]
    exact (spectralNorm_mul_le _ _).trans
      (mul_le_mul hS_inv_sqrt_norm hS_inv_sqrt_norm (spectralNorm_nonneg _) (by positivity))
  · intro v; let w := Qmᵀ.toEuclideanLin v
    have hQT : Qmᵀ.IsOrthonormalCols := isOrthonormalCols_iff.mpr (by simpa using hQr)
    rw [show ‖S_sqrt.toEuclideanLin v‖ = ‖(diagonal fun i ↦ Real.sqrt (d i)).toEuclideanLin w‖ by
      simp only [S_sqrt, Matrix.mul_assoc, mul_toEuclideanLin_eq]; rw [hQorth.norm_toEuclideanLin],
      ← hQT.norm_toEuclideanLin v]
    exact (sq_le_sq₀ (mul_nonneg hα.le (norm_nonneg _)) (norm_nonneg _)).mp <| by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [toEuclideanLin_coord, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow,
        Real.sq_sqrt (hd_pos i).le]
      exact mul_le_mul_of_nonneg_right (hd_ge i) (sq_nonneg _)

private lemma topLeft_polar_right_basis {B : Matrix m n ℝ} {r : ℕ} (hr : 1 ≤ r)
    {U : Matrix m (Fin r) ℝ} (hU : IsTopLeftSingularBasis B r U)
    (hσ : 0 < B.singularValue (r - 1)) :
    ∃ (V : Matrix n (Fin r) ℝ) (S_sqrt S_inv_sqrt : Matrix (Fin r) (Fin r) ℝ),
      V.IsOrthonormalCols ∧ B * V = U * S_sqrt ∧ Bᵀ * U = V * S_sqrt ∧
      S_sqrt * S_inv_sqrt = 1 ∧ spectralNorm S_inv_sqrt ≤ (B.singularValue (r - 1))⁻¹ := by
  have hr0 : r ≠ 0 := by omega
  set S : Matrix (Fin r) (Fin r) ℝ := Uᵀ * B * Bᵀ * U
  have hS_symm : Sᵀ = S := by simp [S, transpose_mul, Matrix.mul_assoc]
  have hS_quad : ∀ x : EuclideanSpace ℝ (Fin r),
      B.singularValue (r - 1) ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S.toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hinner : ⟪x, S.toEuclideanLin x⟫_ℝ = ‖Bᵀ.toEuclideanLin (U.toEuclideanLin x)‖ ^ 2 := by
      simp only [S, Matrix.mul_assoc, mul_toEuclideanLin_eq]
      rw [real_inner_comm, inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose,
        transpose_transpose, real_inner_self_eq_norm_sq]
    rw [hinner, ← hU.1.norm_toEuclideanLin x]
    have hlow := hU.2.2.1 (U.toEuclideanLin x) ⟨x, rfl⟩
    simp only [hr0, ↓reduceIte] at hlow
    exact (mul_pow _ _ _).symm.trans_le (pow_le_pow_left₀ (by positivity) hlow 2)
  obtain ⟨S_sqrt, S_inv_sqrt, _, _, hSis_symm, hS_mul, _, hSs_mul, hSis_mul, hSis_S, hSis_norm,
    _, _⟩ := exists_sqrt_inv_of_quad_ge hσ hS_symm hS_quad
  let V : Matrix n (Fin r) ℝ := Bᵀ * U * S_inv_sqrt
  have hV_orth : V.IsOrthonormalCols := isOrthonormalCols_iff.mpr <| by
    simpa only [V, S, transpose_mul, transpose_transpose, Matrix.mul_assoc] using hSis_S
  have hUU_BB : U * Uᵀ * (B * Bᵀ * U) = B * Bᵀ * U := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    have hmem : (B * Bᵀ * U).toEuclideanLin x ∈ LinearMap.range U.toEuclideanLin := by
      simpa only [mul_toEuclideanLin_eq] using hU.2.1 (U.toEuclideanLin x) ⟨x, rfl⟩
    rw [mul_toEuclideanLin_eq]
    change (LinearMap.toContinuousLinearMap (U * Uᵀ).toEuclideanLin) _ = _
    rw [hU.1.toEuclideanLin_mul_transpose_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  refine ⟨V, S_sqrt, S_inv_sqrt, hV_orth, ?_, ?_, hSs_mul, hSis_norm⟩
  · calc B * V = (B * Bᵀ * U) * S_inv_sqrt := by simp only [V, Matrix.mul_assoc]
      _ = U * Uᵀ * (B * Bᵀ * U) * S_inv_sqrt := by rw [hUU_BB]
      _ = U * (S * S_inv_sqrt) := by simp only [S, Matrix.mul_assoc]
      _ = U * S_sqrt := by rw [hS_mul]
  · simp only [V, Matrix.mul_assoc, hSis_mul, Matrix.mul_one]

/-- **Wedin's `sin Θ` theorem** (full unrestricted form for arbitrary finite matrices `A, Ahat`):
for `1 ≤ r` and top-`r` left singular bases `U, Uhat` of `A, Ahat` with spectral gap
`0 < A.singularValue (r - 1) - A.singularValue r - spectralNorm (Ahat - A)`,
`spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
  spectralNorm (Ahat - A) / (A.singularValue (r - 1) - A.singularValue r - spectralNorm (Ahat - A))`
(strictly strengthening the factor-`2` bound in Wedin's classical statement). -/
theorem wedin_sinTheta_bound {A Ahat : Matrix m n ℝ} {r : ℕ} (hr : 1 ≤ r)
    {U Uhat : Matrix m (Fin r) ℝ}
    (hU : IsTopLeftSingularBasis A r U) (hUhat : IsTopLeftSingularBasis Ahat r Uhat)
    (hgap : 0 < A.singularValue (r - 1) - A.singularValue r - spectralNorm (Ahat - A)) :
    spectralNorm (U * Uᵀ - Uhat * Uhatᵀ) ≤
      spectralNorm (Ahat - A) /
        (A.singularValue (r - 1) - A.singularValue r - spectralNorm (Ahat - A)) := by
  set E := Ahat - A; set α := A.singularValue (r - 1); set β := Ahat.singularValue r
  have hβ_nn : 0 ≤ β := Ahat.singularValue_nonneg r
  have hα_pos : 0 < α := by linarith [A.singularValue_nonneg r, spectralNorm_nonneg E]
  have hαhat_pos : 0 < Ahat.singularValue (r - 1) := by
    have hw := (abs_sub_le_iff.mp (abs_singularValue_sub_le A Ahat (r - 1))).1
    rw [show A - Ahat = -E by simp [E], spectralNorm_neg] at hw
    linarith [A.singularValue_nonneg r]
  obtain ⟨V, S_sqrt, S_inv_sqrt, hV, hAV, hAtU, hSs_inv, hSinv_norm⟩ :=
    topLeft_polar_right_basis hr hU hα_pos
  obtain ⟨Vhat, Shat_sqrt, _, hVhat, hAhatVh, hAhattUh, _, _⟩ :=
    topLeft_polar_right_basis hr hUhat hαhat_pos
  obtain ⟨Uhat_perp, hUhp, hUhorth, hUhsum⟩ := exists_isOrthonormalCols_compl_of_fintype hUhat.1
  obtain ⟨Vhat_perp, hVhp, hVhorth, hVhsum⟩ := exists_isOrthonormalCols_compl_of_fintype hVhat
  have hUhA_Vh : Uhat_perpᵀ * Ahat * Vhat = 0 := by
    rw [Matrix.mul_assoc, hAhatVh, ← Matrix.mul_assoc,
      show Uhat_perpᵀ * Uhat = 0 by
        simpa only [transpose_mul, transpose_transpose, transpose_zero] using
          congrArg transpose hUhorth, Matrix.zero_mul]
  have hVhAt_Uh : Vhat_perpᵀ * Ahatᵀ * Uhat = 0 := by
    rw [Matrix.mul_assoc, hAhattUh, ← Matrix.mul_assoc,
      show Vhat_perpᵀ * Vhat = 0 by
        simpa only [transpose_mul, transpose_transpose, transpose_zero] using
          congrArg transpose hVhorth, Matrix.zero_mul]
  have hM22_le : spectralNorm (Uhat_perpᵀ * Ahat * Vhat_perp) ≤ β := by
    refine (spectralNorm_mul_le _ _).trans <|
      (mul_le_of_le_one_right (spectralNorm_nonneg _) hVhp.spectralNorm_le_one).trans ?_
    rw [← spectralNorm_transpose, transpose_mul, transpose_transpose]
    refine (spectralNorm_le_iff hβ_nn).mpr fun v ↦ ?_
    rw [mul_toEuclideanLin_eq]
    have hmem : Uhat_perp.toEuclideanLin v ∈ (LinearMap.range Uhat.toEuclideanLin)ᗮ := by
      rintro _ ⟨w, rfl⟩
      rw [inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq, hUhorth, map_zero,
        LinearMap.zero_apply, inner_zero_right]
    exact (hUhat.2.2.2 _ hmem).trans_eq (by rw [hUhp.norm_toEuclideanLin])
  have hXU : Uhat_perpᵀ * U =
      (Uhat_perpᵀ * Ahat * Vhat_perp * (Vhat_perpᵀ * V) - Uhat_perpᵀ * E * V) * S_inv_sqrt := by
    calc Uhat_perpᵀ * U = Uhat_perpᵀ * (U * S_sqrt) * S_inv_sqrt := by
            simp only [Matrix.mul_assoc, hSs_inv, Matrix.mul_one]
      _ = Uhat_perpᵀ * (A * V) * S_inv_sqrt := by rw [hAV]
      _ = (Uhat_perpᵀ * Ahat * V - Uhat_perpᵀ * E * V) * S_inv_sqrt := by
            rw [show A = Ahat - E by simp [E], Matrix.sub_mul, Matrix.mul_sub,
              ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = (Uhat_perpᵀ * Ahat * (Vhat * Vhatᵀ + Vhat_perp * Vhat_perpᵀ) * V -
            Uhat_perpᵀ * E * V) * S_inv_sqrt := by rw [hVhsum, Matrix.mul_one]
      _ = (Uhat_perpᵀ * Ahat * Vhat_perp * (Vhat_perpᵀ * V) - Uhat_perpᵀ * E * V) * S_inv_sqrt := by
            rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (Uhat_perpᵀ * Ahat), hUhA_Vh,
              Matrix.zero_mul, Matrix.zero_mul, zero_add]
            simp only [Matrix.mul_assoc]
  have hXV : Vhat_perpᵀ * V =
      ((Uhat_perpᵀ * Ahat * Vhat_perp)ᵀ * (Uhat_perpᵀ * U) - Vhat_perpᵀ * Eᵀ * U) * S_inv_sqrt := by
    calc Vhat_perpᵀ * V = Vhat_perpᵀ * (V * S_sqrt) * S_inv_sqrt := by
            simp only [Matrix.mul_assoc, hSs_inv, Matrix.mul_one]
      _ = Vhat_perpᵀ * (Aᵀ * U) * S_inv_sqrt := by rw [hAtU]
      _ = (Vhat_perpᵀ * Ahatᵀ * U - Vhat_perpᵀ * Eᵀ * U) * S_inv_sqrt := by
            rw [show Aᵀ = Ahatᵀ - Eᵀ by simp [E, transpose_sub], Matrix.sub_mul, Matrix.mul_sub,
              ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = (Vhat_perpᵀ * Ahatᵀ * (Uhat * Uhatᵀ + Uhat_perp * Uhat_perpᵀ) * U -
            Vhat_perpᵀ * Eᵀ * U) * S_inv_sqrt := by rw [hUhsum, Matrix.mul_one]
      _ = ((Uhat_perpᵀ * Ahat * Vhat_perp)ᵀ * (Uhat_perpᵀ * U) -
            Vhat_perpᵀ * Eᵀ * U) * S_inv_sqrt := by
            rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc (Vhat_perpᵀ * Ahatᵀ), hVhAt_Uh,
              Matrix.zero_mul, Matrix.zero_mul, zero_add]
            simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  set xU := spectralNorm (Uhat_perpᵀ * U); set xV := spectralNorm (Vhat_perpᵀ * V)
  set X := max xU xV
  have hxU : xU ≤ (β * xV + spectralNorm E) * α⁻¹ := by
    rw [show xU = spectralNorm (Uhat_perpᵀ * U) from rfl, hXU]
    refine (spectralNorm_mul_le _ _).trans <|
      mul_le_mul ((spectralNorm_sub_le _ _).trans <| add_le_add
        ((spectralNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hM22_le (spectralNorm_nonneg _)))
        (spectralNorm_transpose_mul_mul_le hUhp hV E)) hSinv_norm (spectralNorm_nonneg _)
        (add_nonneg (mul_nonneg hβ_nn (spectralNorm_nonneg _)) (spectralNorm_nonneg _))
  have hxV : xV ≤ (β * xU + spectralNorm E) * α⁻¹ := by
    rw [show xV = spectralNorm (Vhat_perpᵀ * V) from rfl, hXV]
    refine (spectralNorm_mul_le _ _).trans <|
      mul_le_mul ((spectralNorm_sub_le _ _).trans <| add_le_add
        ((spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((spectralNorm_transpose _).trans_le hM22_le) (spectralNorm_nonneg _)))
        ((spectralNorm_transpose_mul_mul_le hVhp hU.1 Eᵀ).trans_eq (spectralNorm_transpose E)))
        hSinv_norm (spectralNorm_nonneg _)
        (add_nonneg (mul_nonneg hβ_nn (spectralNorm_nonneg _)) (spectralNorm_nonneg _))
  have hX_le : X ≤ (β * X + spectralNorm E) * α⁻¹ := max_le
    (hxU.trans <| mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left (le_max_right xU xV) hβ_nn])
      (inv_nonneg.mpr hα_pos.le))
    (hxV.trans <| mul_le_mul_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left (le_max_left xU xV) hβ_nn])
      (inv_nonneg.mpr hα_pos.le))
  have hβ_weyl : β ≤ A.singularValue r + spectralNorm E := by
    have hw := (abs_sub_le_iff.mp (abs_singularValue_sub_le Ahat A r)).1; linarith
  have hX_mul : (α - A.singularValue r - spectralNorm E) * X ≤ spectralNorm E := by
    have h1 : α * X ≤ β * X + spectralNorm E := by
      have := mul_le_mul_of_nonneg_right hX_le hα_pos.le
      rwa [mul_assoc, inv_mul_cancel₀ hα_pos.ne', mul_one, mul_comm] at this
    have hX_nn : 0 ≤ X := le_trans (spectralNorm_nonneg _) (le_max_left xU xV)
    nlinarith
  rw [spectralNorm_proj_sub_eq_spectralNorm_compl_transpose_mul hU.1 hUhat.1 hUhp hUhsum]
  exact (le_max_left xU xV).trans ((le_div_iff₀' hgap).mpr hX_mul)

end Wedin

/-! ### 5. Exact Rank-2 Gram Singular-Value Formula and Non-Vacuity Witnesses -/

section RankTwoGram

private theorem singularValue_diagonal_fin_two (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (diagonal d).singularValue 0 = max (d 0) (d 1) ∧
    (diagonal d).singularValue 1 = min (d 0) (d 1) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsv (σ : Fin 2 ≃ Fin 2) (hanti : Antitone fun k : Fin 2 ↦ d (σ k)) (k : Fin 2) :
      (diagonal d).singularValue k = d (σ k) := by
    simpa only [singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Real.norm_eq_abs, abs_of_nonneg (hd _)] using
      Matrix.singularValues_toLin_diagonal e d σ
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hd _)] using hanti) k
  rcases le_total (d 1) (d 0) with hle | hle
  · have hanti : Antitone fun k : Fin 2 ↦ d (Equiv.refl (Fin 2) k) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    exact ⟨(hsv (Equiv.refl _) hanti 0).trans (max_eq_left hle).symm,
      (hsv (Equiv.refl _) hanti 1).trans (min_eq_right hle).symm⟩
  · let sw : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    have hanti : Antitone fun k : Fin 2 ↦ d (sw k) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [sw]
    exact ⟨(hsv sw hanti 0).trans (by simp [sw, max_eq_right hle]),
      (hsv sw hanti 1).trans (by simp [sw, min_eq_left hle])⟩

/-- The `2 × 2` symmetric Gram matrix `!![1 + b, √a; √a, a]` is positive semidefinite for
`0 ≤ a` and `0 ≤ b`. -/
theorem posSemidef_rankTwoGram {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (!![1 + b, Real.sqrt a; Real.sqrt a, a] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
              ext i j; fin_cases i <;> fin_cases j <;> simp), fun x ↦ ?_⟩
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hform : star x ⬝ᵥ (!![1 + b, Real.sqrt a; Real.sqrt a, a] *ᵥ x) =
      (x 0 + Real.sqrt a * x 1) ^ 2 + b * x 0 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, empty_val']
    nlinarith [sq_nonneg (x 1)]
  rw [hform]; positivity

/-- Exact smaller eigenvalue (singular value) of the `2 × 2` positive semidefinite Gram matrix
`M = !![1 + b, √a; √a, a]` for `0 ≤ a`, `0 ≤ b`. -/
theorem singularValue_one_rankTwoGram {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (!![1 + b, Real.sqrt a; Real.sqrt a, a] : Matrix (Fin 2) (Fin 2) ℝ).singularValue 1 =
      ((1 + a + b) - Real.sqrt ((1 + a + b) ^ 2 - 4 * a * b)) / 2 := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![1 + b, Real.sqrt a; Real.sqrt a, a]
  obtain ⟨Qm, d, hQl, _, hd_nonneg, (hM_eq : M = _)⟩ :=
    posSemidef_orth_diag (posSemidef_rankTwoGram ha hb)
  have hQorth : Qm.IsOrthonormalCols := isOrthonormalCols_iff.mpr hQl
  have htr : d 0 + d 1 = 1 + a + b := by
    have hMtr : M.trace = 1 + a + b := by simp [M, Matrix.trace, Fin.sum_univ_two]; ring
    rwa [hM_eq, Matrix.trace_mul_cycle, hQl, Matrix.one_mul, Matrix.trace_diagonal,
      Fin.sum_univ_two] at hMtr
  have hdet : d 0 * d 1 = a * b := by
    have hMdet : M.det = a * b := by
      rw [Matrix.det_fin_two]
      simp only [M, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
      nlinarith [Real.mul_self_sqrt ha]
    have hQdet : Qm.det * Qmᵀ.det = 1 := by rw [mul_comm, ← Matrix.det_mul, hQl, Matrix.det_one]
    have hMdet' : M.det = d 0 * d 1 := by
      rw [hM_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]
      linear_combination (d 0 * d 1) * hQdet
    linarith
  obtain ⟨h0, h1⟩ := singularValue_diagonal_fin_two d hd_nonneg
  have hsum : (diagonal d).singularValue 0 + (diagonal d).singularValue 1 = 1 + a + b := by
    rw [h0, h1, max_add_min, htr]
  have hprod : (diagonal d).singularValue 0 * (diagonal d).singularValue 1 = a * b := by
    rw [h0, h1, max_mul_min, hdet]
  have hdisc : 0 ≤ (1 + a + b) ^ 2 - 4 * a * b := by nlinarith [sq_nonneg (1 + a - b)]
  have hdiff : (diagonal d).singularValue 0 - (diagonal d).singularValue 1 =
      Real.sqrt ((1 + a + b) ^ 2 - 4 * a * b) :=
    (sq_eq_sq₀ (sub_nonneg.mpr ((diagonal d).singularValue_antitone (by decide)))
      (Real.sqrt_nonneg _)).mp <| by rw [Real.sq_sqrt hdisc]; nlinarith
  rw [hM_eq, hQorth.singularValue_mul_transpose_right, hQorth.singularValue_mul_left]; linarith

/-- Exact formula for the smaller singular value squared of any matrix `A` whose left Gram matrix
is an orthonormal compression `A * Aᵀ = U * !![1 + b, √a; √a, a] * Uᵀ`. -/
theorem singularValue_one_sq_of_mul_transpose_eq_rankTwo {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {A : Matrix m n ℝ} {U : Matrix m (Fin 2) ℝ} (hU : U.IsOrthonormalCols)
    (hgram : A * Aᵀ = U * !![1 + b, Real.sqrt a; Real.sqrt a, a] * Uᵀ) :
    A.singularValue 1 ^ 2 =
      ((1 + a + b) - Real.sqrt ((1 + a + b) ^ 2 - 4 * a * b)) / 2 := by
  classical
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![1 + b, Real.sqrt a; Real.sqrt a, a]
  obtain ⟨Qm, d, hQl, _, hd_nonneg, (hM_eq : M = _)⟩ :=
    posSemidef_orth_diag (posSemidef_rankTwoGram ha hb)
  have hQorth : Qm.IsOrthonormalCols := isOrthonormalCols_iff.mpr hQl
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ Real.sqrt (d i)
  let B : Matrix m (Fin 2) ℝ := U * Qm * D
  have hBB : B * Bᵀ = A * Aᵀ := by
    have hDD : D * Dᵀ = diagonal d := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      congr 1; funext i; exact Real.mul_self_sqrt (hd_nonneg i)
    calc B * Bᵀ = U * (Qm * (D * Dᵀ) * Qmᵀ) * Uᵀ := by
          simp only [B, transpose_mul, Matrix.mul_assoc]
      _ = A * Aᵀ := by rw [hDD, ← hM_eq, hgram]
  have hA_eq : A.singularValue 1 = D.singularValue 1 := by
    have hnorm_eq : ∀ x : EuclideanSpace ℝ m, ‖Aᵀ.toEuclideanLin x‖ = ‖Bᵀ.toEuclideanLin x‖ :=
      fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose, ← mul_toEuclideanLin_eq,
          ← mul_toEuclideanLin_eq, transpose_transpose, transpose_transpose, hBB]
    rw [← singularValue_transpose A, singularValue_def,
      LinearMap.singularValues_eq_of_norm_apply_eq hnorm_eq, ← singularValue_def,
      singularValue_transpose B]
    exact (hU.mul hQorth).singularValue_mul_left D 1
  have hD_sq : D.singularValue 1 ^ 2 = M.singularValue 1 := by
    rw [hM_eq, hQorth.singularValue_mul_transpose_right, hQorth.singularValue_mul_left,
      (singularValue_diagonal_fin_two (fun i ↦ Real.sqrt (d i)) (fun _ ↦ Real.sqrt_nonneg _)).2,
      (singularValue_diagonal_fin_two d hd_nonneg).2]
    rcases le_total (d 1) (d 0) with h | h
    · rw [min_eq_right (Real.sqrt_le_sqrt h), min_eq_right h, Real.sq_sqrt (hd_nonneg 1)]
    · rw [min_eq_left (Real.sqrt_le_sqrt h), min_eq_left h, Real.sq_sqrt (hd_nonneg 0)]
  rw [hA_eq, hD_sq, singularValue_one_rankTwoGram ha hb]

/-- Rational lower bound for the smaller eigenvalue of `!![1 + b, √a; √a, a]`. -/
theorem mul_div_le_rankTwo_min_eigenvalue {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b / (1 + a + b) ≤ ((1 + a + b) - Real.sqrt ((1 + a + b) ^ 2 - 4 * a * b)) / 2 := by
  set s := 1 + a + b; set Δ := s ^ 2 - 4 * a * b
  have hs_pos : 0 < s := by linarith
  have hΔ_nonneg : 0 ≤ Δ := by dsimp only [Δ, s]; nlinarith [sq_nonneg (1 + a - b)]
  have hsqrt_le : Real.sqrt Δ ≤ s :=
    (Real.sqrt_le_sqrt (by dsimp only [Δ]; nlinarith)).trans_eq (Real.sqrt_sq hs_pos.le)
  have hprod : ((s - Real.sqrt Δ) / 2) * ((s + Real.sqrt Δ) / 2) = a * b := by
    have hsq := Real.sq_sqrt hΔ_nonneg; dsimp only [Δ] at hsq; nlinarith
  rw [div_le_iff₀ hs_pos]
  calc a * b = ((s - Real.sqrt Δ) / 2) * ((s + Real.sqrt Δ) / 2) := hprod.symm
    _ ≤ ((s - Real.sqrt Δ) / 2) * s := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

/-- Positive witness: `!![1; 0]` is a top-1 left singular basis of `diagonal ![4, 1]`. -/
theorem isTopLeftSingularBasis_diag_fin_two_witness :
    IsTopLeftSingularBasis (diagonal (![4, 1] : Fin 2 → ℝ)) 1 !![1; 0] := by
  have hU : (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ).IsOrthonormalCols := by
    rw [isOrthonormalCols_iff]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨hsv0, hsv1⟩ := singularValue_diagonal_fin_two (![4, 1] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num)
  norm_num at hsv0 hsv1
  have hrange : ∀ x ∈ LinearMap.range
      (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin, x.ofLp 1 = 0 := by
    rintro _ ⟨y, rfl⟩; simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct]
  have horth : ∀ y ∈ (LinearMap.range
      (!![(1 : ℝ); 0] : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin)ᗮ, y.ofLp 0 = 0 := fun y hy ↦ by
    simpa [PiLp.inner_apply, Fin.sum_univ_two, toEuclideanLin_coord, Matrix.mulVec, dotProduct]
      using Submodule.inner_right_of_mem_orthogonal
        (⟨EuclideanSpace.single 0 1, rfl⟩ : _ ∈ LinearMap.range _) hy
  refine ⟨hU, fun x hx ↦ ⟨WithLp.toLp 2 ![16 * x.ofLp 0], ?_⟩, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · ext i; fin_cases i
    · simp only [toEuclideanLin_coord, diagonal_transpose, diagonal_mul_diagonal,
        Matrix.mulVec, dotProduct, Fin.sum_univ_one]; norm_num
    · simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrange x hx]
  · simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hsv0]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp <| by
      simp [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, toEuclideanLin_coord,
        Matrix.mulVec_diagonal, hrange x hx, Real.norm_eq_abs, sq_abs]
  · rw [hsv1]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      simp [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, toEuclideanLin_coord,
        Matrix.mulVec_diagonal, horth y hy, Real.norm_eq_abs]

/-- Negative witness: `!![0; 1]` is not a top-1 left singular basis of `diagonal ![4, 1]`. -/
theorem not_isTopLeftSingularBasis_diag_fin_two_witness :
    ¬ IsTopLeftSingularBasis (diagonal (![4, 1] : Fin 2 → ℝ)) 1 !![0; 1] := by
  intro h
  have hlow := h.2.2.1 (EuclideanSpace.single 1 1) ⟨EuclideanSpace.single 0 1, by
    ext i; fin_cases i <;> simp [toEuclideanLin_coord, Matrix.mulVec, dotProduct]⟩
  have h0 := (singularValue_diagonal_fin_two (![4, 1] : Fin 2 → ℝ)
    (fun i ↦ by fin_cases i <;> norm_num)).1
  norm_num at h0
  have hnormA : ‖(diagonal (![4, 1] : Fin 2 → ℝ))ᵀ.toEuclideanLin
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 := by
    rw [diagonal_transpose, show (diagonal (![4, 1] : Fin 2 → ℝ)).toEuclideanLin
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = EuclideanSpace.single 1 1 by
      ext i; fin_cases i <;> simp [toEuclideanLin_coord, Matrix.mulVec_diagonal]]; simp
  simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, h0, hnormA] at hlow; simp at hlow

/-- Concrete rank-2 Gram witness (`a = 4`, `b = 3`): exact value `2` strictly exceeds `3 / 2`. -/
theorem rankTwo_min_eigenvalue_witness :
    ((1 + (4 : ℝ) + 3) - Real.sqrt ((1 + 4 + 3) ^ 2 - 4 * 4 * 3)) / 2 = 2 ∧
    (4 : ℝ) * 3 / (1 + 4 + 3) <
      ((1 + (4 : ℝ) + 3) - Real.sqrt ((1 + 4 + 3) ^ 2 - 4 * 4 * 3)) / 2 := by
  rw [show (1 + (4 : ℝ) + 3) ^ 2 - 4 * 4 * 3 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor <;> norm_num

end RankTwoGram
end Matrix
