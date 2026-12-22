module

public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import PaperLib.LinearAlgebra.Matrix.SkewTracePairing
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Manifold
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal

/-!
# Orthogonal Group Locus, Real Cayley Transform, and Semialgebraic Dimension

Coordinate realization `RealAlgebraic.orthogonalGroupLocus n ⊆ Fin (n * n) → ℝ` of the real
orthogonal group `Matrix.orthogonalGroup (Fin n) ℝ`, together with the real skew-symmetric Cayley
transform `RealAlgebraic.realCayley`, an explicit strict-upper basis of
`Matrix.altMatrixSubmodule (Fin n) ℝ`, a topological manifold `ChartedSpace` atlas on
`RealAlgebraic.orthogonalGroupLocus n` built from left-translated Cayley charts, and the
resulting exact semialgebraic dimension formula $\dim(\mathrm{O}(n)) = n(n - 1)/2$.

## Main declarations

* `RealAlgebraic.matrixRealCoords`, `RealAlgebraic.matrixRealCoordsCLE`: linear and continuous
  linear isomorphisms `Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin (n * n) → ℝ)` and `≃L[ℝ]` via
  `finProdFinEquiv.symm`.
* `RealAlgebraic.orthogonalGroupLocus`, `RealAlgebraic.isAlgebraicSet_orthogonalGroupLocus`,
  `RealAlgebraic.isSemialgebraic_orthogonalGroupLocus`,
  `RealAlgebraic.isCompact_orthogonalGroupLocus`: coordinate locus of
  `Matrix.orthogonalGroup (Fin n) ℝ` and its algebraic, compact, and semialgebraic structure.
* `RealAlgebraic.isUnit_det_one_add_of_transpose_eq_neg`, `RealAlgebraic.realCayley`,
  `RealAlgebraic.realCayley_mem_orthogonalGroup`, `RealAlgebraic.isUnit_det_one_add_realCayley`,
  `RealAlgebraic.realCayley_transpose_eq_neg_of_mem_orthogonalGroup`,
  `RealAlgebraic.realCayley_realCayley_eq`: invertibility of `1 + A` for real skew-symmetric `A`
  and involutive algebraic properties of `A ↦ (1 - A) * (1 + A)⁻¹`.
* `RealAlgebraic.altMatrixSubmoduleBasis`, `RealAlgebraic.finrank_altMatrixSubmodule_real`:
  explicit basis for `Matrix.altMatrixSubmodule (Fin n) ℝ` indexed by
  `{p : Fin n × Fin n // p.1 < p.2}` and its dimension `n * (n - 1) / 2`.
* `RealAlgebraic.cayleyChart`, `RealAlgebraic.instChartedSpaceOrthogonalGroupLocus`,
  `RealAlgebraic.semialgebraicDim_orthogonalGroupLocus`: left-translated Cayley charts, manifold
  structure on `RealAlgebraic.orthogonalGroupLocus n`, and exact semialgebraic dimension
  `((n * (n - 1) / 2 : ℕ) : WithBot ℕ∞)`.

## References

* Ryan O'Loughlin, *Semialgebraic Dimension and Truncated Toeplitz Models for Complex Symmetric
  Matrices*, arXiv:2607.14019 (2026) (source licensed under CC0 1.0).
-/

public section

open Filter Matrix Metric MvPolynomial Set TauCeti Topology

namespace RealAlgebraic

/-! ### 1. Matrix coordinate isomorphisms and the orthogonal group locus -/

section CoordinatesAndLocus

/-- Linear isomorphism flattening `n × n` real matrices to `Fin (n * n) → ℝ` via
`finProdFinEquiv.symm`. -/
def matrixRealCoords (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin (n * n) → ℝ) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun x := Matrix.of fun i j ↦ x (finProdFinEquiv (i, j))
  left_inv A := by ext i j; simp only [Matrix.of_apply, finProdFinEquiv.symm_apply_apply]
  right_inv x := by ext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `RealAlgebraic.matrixRealCoords`. -/
theorem matrixRealCoords_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixRealCoords n A = fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rfl

/-- Coordinate evaluation of `RealAlgebraic.matrixRealCoords n A` at index
`k : Fin (n * n)`. -/
@[simp, grind =]
theorem matrixRealCoords_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (k : Fin (n * n)) :
    matrixRealCoords n A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  rfl

/-- Coordinate evaluation of `RealAlgebraic.matrixRealCoords n A` at a flattened pair
`(i, j)`. -/
theorem matrixRealCoords_apply_finProdFinEquiv (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : matrixRealCoords n A (finProdFinEquiv (i, j)) = A i j := by
  rw [matrixRealCoords_apply, finProdFinEquiv.symm_apply_apply]

/-- Definitional formula for `(RealAlgebraic.matrixRealCoords n).symm`. -/
theorem matrixRealCoords_symm_def (n : ℕ) (x : Fin (n * n) → ℝ) :
    (matrixRealCoords n).symm x = Matrix.of fun i j ↦ x (finProdFinEquiv (i, j)) := by
  rfl

/-- Matrix-entry evaluation of `(RealAlgebraic.matrixRealCoords n).symm x`. -/
@[simp, grind =]
theorem matrixRealCoords_symm_apply (n : ℕ) (x : Fin (n * n) → ℝ) (i j : Fin n) :
    (matrixRealCoords n).symm x i j = x (finProdFinEquiv (i, j)) := by
  rfl

/-- `RealAlgebraic.matrixRealCoords n` is injective. -/
theorem matrixRealCoords_injective (n : ℕ) : Function.Injective (matrixRealCoords n) :=
  (matrixRealCoords n).injective

/-- `RealAlgebraic.matrixRealCoords n` is surjective. -/
theorem matrixRealCoords_surjective (n : ℕ) : Function.Surjective (matrixRealCoords n) :=
  (matrixRealCoords n).surjective

/-- Continuous linear isomorphism flattening `n × n` real matrices to `Fin (n * n) → ℝ` via
`finProdFinEquiv.symm`. -/
def matrixRealCoordsCLE (n : ℕ) : Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin (n * n) → ℝ) where
  toLinearEquiv := matrixRealCoords n
  continuous_toFun := continuous_pi fun k ↦
    continuous_apply_apply (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  continuous_invFun := continuous_matrix fun i j ↦ continuous_apply (finProdFinEquiv (i, j))

/-- Underlying map of `RealAlgebraic.matrixRealCoordsCLE n`. -/
theorem matrixRealCoordsCLE_def (n : ℕ) :
    (matrixRealCoordsCLE n : Matrix (Fin n) (Fin n) ℝ → (Fin (n * n) → ℝ)) =
      matrixRealCoords n := by
  rfl

/-- Underlying linear equivalence of `RealAlgebraic.matrixRealCoordsCLE n`. -/
theorem matrixRealCoordsCLE_toLinearEquiv (n : ℕ) :
    (matrixRealCoordsCLE n).toLinearEquiv = matrixRealCoords n := by
  rfl

/-- Evaluation of `RealAlgebraic.matrixRealCoordsCLE n` agrees with
`RealAlgebraic.matrixRealCoords n`. -/
@[simp, grind =]
theorem matrixRealCoordsCLE_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixRealCoordsCLE n A = matrixRealCoords n A := by
  rfl

/-- Inverse evaluation of `RealAlgebraic.matrixRealCoordsCLE n` agrees with
`(RealAlgebraic.matrixRealCoords n).symm`. -/
@[simp, grind =]
theorem matrixRealCoordsCLE_symm_apply (n : ℕ) (x : Fin (n * n) → ℝ) :
    (matrixRealCoordsCLE n).symm x = (matrixRealCoords n).symm x := by
  rfl

/-- Coordinate realization of the real orthogonal group $\mathrm{O}(n) \subseteq \mathbb{R}^{n^2}$
under `RealAlgebraic.matrixRealCoords n`. -/
def orthogonalGroupLocus (n : ℕ) : Set (Fin (n * n) → ℝ) :=
  matrixRealCoords n '' (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))

/-- Definitional image formula for `RealAlgebraic.orthogonalGroupLocus`. -/
theorem orthogonalGroupLocus_def (n : ℕ) :
    orthogonalGroupLocus n =
      matrixRealCoords n ''
        (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  rfl

/-- Membership characterization for `RealAlgebraic.orthogonalGroupLocus`: `x` lies in
`orthogonalGroupLocus n` iff `(matrixRealCoords n).symm x ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
@[simp, grind =]
theorem mem_orthogonalGroupLocus_iff {n : ℕ} {x : Fin (n * n) → ℝ} :
    x ∈ orthogonalGroupLocus n ↔
      (matrixRealCoords n).symm x ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  refine ⟨fun ⟨A, hA, hx⟩ ↦ ?_, fun hx ↦ ⟨(matrixRealCoords n).symm x, hx, by simp⟩⟩
  simpa [← hx] using hA

/-- Membership characterization on matrix inputs: `matrixRealCoords n A ∈ orthogonalGroupLocus n`
iff `A ∈ Matrix.orthogonalGroup (Fin n) ℝ`. -/
@[grind =]
theorem matrixRealCoords_mem_orthogonalGroupLocus_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    matrixRealCoords n A ∈ orthogonalGroupLocus n ↔ A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  simp

/-- For every `n : ℕ`, `RealAlgebraic.orthogonalGroupLocus n` is nonempty (containing `1`). -/
theorem orthogonalGroupLocus_nonempty (n : ℕ) : (orthogonalGroupLocus n).Nonempty :=
  ⟨matrixRealCoords n 1, matrixRealCoords_mem_orthogonalGroupLocus_iff.mpr (one_mem _)⟩

/-- `RealAlgebraic.orthogonalGroupLocus n` is an affine algebraic subset of `Fin (n * n) → ℝ`,
cut out by the quadratic polynomial equations `Aᵀ * A = 1`. -/
theorem isAlgebraicSet_orthogonalGroupLocus (n : ℕ) :
    MvPolynomial.IsAlgebraicSet ℝ (orthogonalGroupLocus n) := by
  let p : Fin n × Fin n → MvPolynomial (Fin (n * n)) ℝ := fun q ↦
    (∑ k : Fin n, X (finProdFinEquiv (k, q.1)) * X (finProdFinEquiv (k, q.2))) -
      C (if q.1 = q.2 then 1 else 0)
  refine MvPolynomial.isAlgebraicSet_iff_exists_set_eval.mpr ⟨Set.range p, ?_⟩
  ext x
  simp only [mem_orthogonalGroupLocus_iff, Matrix.mem_orthogonalGroup_iff', Set.mem_ofPred_eq,
    Set.mem_range, forall_exists_index]
  constructor
  · rintro h _ q rfl
    have hq := congrFun (congrFun h q.1) q.2
    simpa [p, Matrix.mul_apply, Matrix.one_apply, sub_eq_zero] using hq
  · intro h
    ext i j
    have hq := h (p (i, j)) (i, j) rfl
    simpa [p, Matrix.mul_apply, Matrix.one_apply, sub_eq_zero] using hq

/-- `RealAlgebraic.orthogonalGroupLocus n` is semialgebraic in `Fin (n * n) → ℝ`. -/
theorem isSemialgebraic_orthogonalGroupLocus (n : ℕ) :
    IsSemialgebraic (orthogonalGroupLocus n) :=
  (isAlgebraicSet_orthogonalGroupLocus n).isSemialgebraic

/-- `RealAlgebraic.orthogonalGroupLocus n` is closed in `Fin (n * n) → ℝ`. -/
theorem isClosed_orthogonalGroupLocus (n : ℕ) : IsClosed (orthogonalGroupLocus n) :=
  (isAlgebraicSet_orthogonalGroupLocus n).isClosed

/-- `RealAlgebraic.orthogonalGroupLocus n` is a real-analytic subset of `Fin (n * n) → ℝ`. -/
theorem isRealAnalyticSet_orthogonalGroupLocus (n : ℕ) :
    IsRealAnalyticSet (orthogonalGroupLocus n) :=
  (isAlgebraicSet_orthogonalGroupLocus n).isRealAnalyticSet

/-- `RealAlgebraic.orthogonalGroupLocus n` is bounded in `Fin (n * n) → ℝ`. -/
theorem isBounded_orthogonalGroupLocus (n : ℕ) :
    Bornology.IsBounded (orthogonalGroupLocus n) := by
  rw [isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hQ : ((matrixRealCoords n).symm x)ᵀ * (matrixRealCoords n).symm x = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (mem_orthogonalGroupLocus_iff.mp hx)
  have hjj : ∑ r : Fin n, (matrixRealCoords n).symm x r j ^ 2 = 1 := by
    have h := congrFun (congrFun hQ j) j
    simpa [Matrix.mul_apply, sq] using h
  have hk2 : x (finProdFinEquiv (i, j)) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun r _ ↦ sq_nonneg ((matrixRealCoords n).symm x r j))
      (Finset.mem_univ i)).trans_eq hjj
  simpa [Real.norm_eq_abs] using abs_le_one_iff_mul_self_le_one.2 (by simpa [sq] using hk2)

/-- `RealAlgebraic.orthogonalGroupLocus n` is compact in `Fin (n * n) → ℝ`. -/
theorem isCompact_orthogonalGroupLocus (n : ℕ) : IsCompact (orthogonalGroupLocus n) :=
  isCompact_of_isClosed_isBounded (isClosed_orthogonalGroupLocus n)
    (isBounded_orthogonalGroupLocus n)

end CoordinatesAndLocus

/-! ### 2. Real skew-symmetric Cayley transform -/

section RealCayley

/-- Every real skew-symmetric matrix `Aᵀ = -A` satisfies `v ⬝ᵥ (A *ᵥ v) = 0` for all `v`. -/
theorem dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) (v : Fin n → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = 0 := by
  have hsym : v ⬝ᵥ (A *ᵥ v) = -(v ⬝ᵥ (A *ᵥ v)) := by
    calc v ⬝ᵥ (A *ᵥ v)
        = (v ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec v A v
      _ = (Aᵀ *ᵥ v) ⬝ᵥ v := by rw [← Matrix.mulVec_transpose]
      _ = ((-A) *ᵥ v) ⬝ᵥ v := by rw [hA]
      _ = -((A *ᵥ v) ⬝ᵥ v) := by rw [Matrix.neg_mulVec, neg_dotProduct]
      _ = -(v ⬝ᵥ (A *ᵥ v)) := by rw [dotProduct_comm]
  linarith

/-- For a real skew-symmetric matrix `Aᵀ = -A`, the linear map `(1 + A).mulVec` is injective. -/
theorem mulVec_one_add_injective_of_transpose_eq_neg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    Function.Injective (1 + A).mulVec := by
  intro v w hvw
  have hdiff : (1 + A) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  set u := v - w
  have huA : A *ᵥ u = -u := by
    have hadd : u + A *ᵥ u = 0 := by simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hdiff
    exact eq_neg_of_add_eq_zero_right hadd
  have hdot : u ⬝ᵥ u = 0 := by
    have h0 := dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg hA u
    rw [huA, dotProduct_neg] at h0
    linarith
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)

/-- For a real skew-symmetric matrix `Aᵀ = -A`, `(1 + A).det` is a unit. -/
theorem isUnit_det_one_add_of_transpose_eq_neg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    IsUnit (1 + A).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (mulVec_one_add_injective_of_transpose_eq_neg hA))

/-- For a real skew-symmetric matrix `Aᵀ = -A`, `(1 - A).det` is a unit. -/
theorem isUnit_det_one_sub_of_transpose_eq_neg {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    IsUnit (1 - A).det := by
  have hneg : (-A)ᵀ = -(-A) := by rw [Matrix.transpose_neg, hA]
  simpa only [sub_eq_add_neg] using isUnit_det_one_add_of_transpose_eq_neg hneg

/-- The real Cayley transform `A ↦ (1 - A) * (1 + A)⁻¹` on `Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def realCayley {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - A) * (1 + A)⁻¹

/-- Definitional formula for `RealAlgebraic.realCayley`. -/
theorem realCayley_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    realCayley A = (1 - A) * (1 + A)⁻¹ := by
  rfl

/-- The real Cayley transform maps `0` to `1`. -/
@[simp]
theorem realCayley_zero (n : ℕ) : realCayley (0 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp [realCayley_def]

/-- Whenever `IsUnit (1 + M).det`, `1 + realCayley M = (2 : ℝ) • (1 + M)⁻¹`. -/
theorem one_add_realCayley_of_isUnit_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit (1 + M).det) :
    1 + realCayley M = (2 : ℝ) • (1 + M)⁻¹ := by
  calc 1 + realCayley M
      = (1 + M) * (1 + M)⁻¹ + (1 - M) * (1 + M)⁻¹ := by
          rw [realCayley_def, Matrix.mul_nonsing_inv _ hM]
    _ = ((1 + M) + (1 - M)) * (1 + M)⁻¹ := by rw [← Matrix.add_mul]
    _ = ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) * (1 + M)⁻¹ := by
          rw [two_smul]; abel_nf
    _ = (2 : ℝ) • (1 + M)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]

/-- Whenever `IsUnit (1 + M).det`, `1 + realCayley M` has unit determinant. -/
theorem isUnit_det_one_add_realCayley_of_isUnit_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit (1 + M).det) :
    IsUnit (1 + realCayley M).det := by
  rw [one_add_realCayley_of_isUnit_det hM, Matrix.det_smul, Fintype.card_fin]
  exact (isUnit_iff_ne_zero.mpr (pow_ne_zero n two_ne_zero)).mul
    (Matrix.isUnit_nonsing_inv_det _ hM)

/-- For any real skew-symmetric matrix `Aᵀ = -A`, `(1 + realCayley A).det` is a unit. -/
theorem isUnit_det_one_add_realCayley {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    IsUnit (1 + realCayley A).det :=
  isUnit_det_one_add_realCayley_of_isUnit_det (isUnit_det_one_add_of_transpose_eq_neg hA)

/-- For any real skew-symmetric matrix `Aᵀ = -A`, `realCayley A` lies in
`Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem realCayley_mem_orthogonalGroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    realCayley A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  have hadd : IsUnit (1 + A).det := isUnit_det_one_add_of_transpose_eq_neg hA
  have hsub : IsUnit (1 - A).det := isUnit_det_one_sub_of_transpose_eq_neg hA
  have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by
    calc (1 + A) * (1 - A)
        = (1 - A * A : Matrix (Fin n) (Fin n) ℝ) := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
            abel
      _ = (1 - A) * (1 + A) := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
            abel
  rw [Matrix.mem_orthogonalGroup_iff']
  calc (realCayley A)ᵀ * realCayley A
      = ((1 + A)⁻¹)ᵀ * (1 - A)ᵀ * ((1 - A) * (1 + A)⁻¹) := by
          rw [realCayley_def, Matrix.transpose_mul]
    _ = ((1 + A)ᵀ)⁻¹ * (1 - A)ᵀ * ((1 - A) * (1 + A)⁻¹) := by
          rw [Matrix.transpose_nonsing_inv]
    _ = (1 - A)⁻¹ * (1 + A) * ((1 - A) * (1 + A)⁻¹) := by
          rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, hA,
            ← sub_eq_add_neg, sub_neg_eq_add]
    _ = (1 - A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (1 - A)⁻¹ * ((1 - A) * (1 + A)) * (1 + A)⁻¹ := by rw [hcomm]
    _ = ((1 - A)⁻¹ * (1 - A)) * ((1 + A) * (1 + A)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul _ hsub, Matrix.mul_nonsing_inv _ hadd]
    _ = 1 := one_mul 1

/-- For `R ∈ Matrix.orthogonalGroup (Fin n) ℝ` with `IsUnit (1 + R).det`, `realCayley R` is
skew-symmetric: `(realCayley R)ᵀ = -realCayley R`. -/
theorem realCayley_transpose_eq_neg_of_mem_orthogonalGroup {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hdet : IsUnit (1 + R).det) :
    (realCayley R)ᵀ = -realCayley R := by
  have hR' : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hR
  have hdetT : IsUnit (1 + Rᵀ).det := by
    have hT : (1 + Rᵀ : Matrix (Fin n) (Fin n) ℝ) = (1 + R)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_one]
    rw [hT, Matrix.det_transpose]
    exact hdet
  have hleft : (1 + Rᵀ) * (realCayley R)ᵀ * (1 + R) = R - Rᵀ := by
    have hT : (1 + Rᵀ : Matrix (Fin n) (Fin n) ℝ) = (1 + R)ᵀ := by
      rw [Matrix.transpose_add, Matrix.transpose_one]
    calc (1 + Rᵀ) * (realCayley R)ᵀ * (1 + R)
        = (1 + R)ᵀ * (((1 + R)ᵀ)⁻¹ * (1 - R)ᵀ) * (1 + R) := by
            rw [realCayley_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hT]
      _ = ((1 + R)ᵀ * ((1 + R)ᵀ)⁻¹) * (1 - Rᵀ) * (1 + R) := by
            simp only [Matrix.mul_assoc, Matrix.transpose_sub, Matrix.transpose_one]
      _ = (1 - Rᵀ) * (1 + R) := by
            rw [← hT, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mul]
      _ = R - Rᵀ := by
            simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hR']
            abel_nf
  have hright : (1 + Rᵀ) * (-realCayley R) * (1 + R) = R - Rᵀ := by
    calc (1 + Rᵀ) * (-realCayley R) * (1 + R)
        = -((1 + Rᵀ) * (((1 - R) * (1 + R)⁻¹) * (1 + R))) := by
            rw [realCayley_def, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -((1 + Rᵀ) * (1 - R)) := by
            rw [Matrix.nonsing_inv_mul_cancel_right _ _ hdet]
      _ = R - Rᵀ := by
            simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hR']
            abel_nf
  have heq : (1 + Rᵀ) * (realCayley R)ᵀ * (1 + R) = (1 + Rᵀ) * (-realCayley R) * (1 + R) :=
    hleft.trans hright.symm
  have heq1 := congrArg (fun M ↦ (1 + Rᵀ)⁻¹ * M * (1 + R)⁻¹) heq
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdet,
    Matrix.nonsing_inv_mul_cancel_left _ _ hdetT] using heq1

/-- For every orthogonal matrix `R ∈ Matrix.orthogonalGroup (Fin n) ℝ`, `realCayley R` belongs to
`Matrix.altMatrixSubmodule (Fin n) ℝ` (collapsing to `0` when `(1 + R).det = 0`). -/
theorem realCayley_mem_altMatrixSubmodule_of_mem_orthogonalGroup {n : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    realCayley R ∈ Matrix.altMatrixSubmodule (Fin n) ℝ := by
  have h2 : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr two_ne_zero
  rw [Matrix.mem_altMatrixSubmodule_iff_transpose_eq_neg h2]
  by_cases hdet : IsUnit (1 + R).det
  · exact realCayley_transpose_eq_neg_of_mem_orthogonalGroup hR hdet
  · have hzero : realCayley R = 0 := by
      rw [realCayley_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.mul_zero]
    simp [hzero]

/-- **Cayley involution law**: whenever `IsUnit (1 + M).det`, applying
`RealAlgebraic.realCayley` twice recovers `M` (in particular, for every
`R ∈ Matrix.orthogonalGroup (Fin n) ℝ` with `IsUnit (1 + R).det`). -/
theorem realCayley_realCayley_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit (1 + M).det) :
    realCayley (realCayley M) = M := by
  have hadd : 1 + realCayley M = (2 : ℝ) • (1 + M)⁻¹ := one_add_realCayley_of_isUnit_det hM
  have hsub : 1 - realCayley M = (2 : ℝ) • (M * (1 + M)⁻¹) := by
    calc 1 - realCayley M
        = (1 + M) * (1 + M)⁻¹ - (1 - M) * (1 + M)⁻¹ := by
            rw [realCayley_def, Matrix.mul_nonsing_inv _ hM]
      _ = ((1 + M) - (1 - M)) * (1 + M)⁻¹ := by rw [← Matrix.sub_mul]
      _ = ((2 : ℝ) • M) * (1 + M)⁻¹ := by rw [two_smul]; abel_nf
      _ = (2 : ℝ) • (M * (1 + M)⁻¹) := by rw [Matrix.smul_mul]
  have hinv_eq : (1 + realCayley M)⁻¹ = (2⁻¹ : ℝ) • (1 + M) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hadd, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      Matrix.nonsing_inv_mul _ hM]
  rw [realCayley_def, hsub, hinv_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ two_ne_zero, one_smul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hM,
    Matrix.mul_one]

/-- For every real skew-symmetric matrix `Aᵀ = -A`, `realCayley (realCayley A) = A`. -/
theorem realCayley_realCayley_of_transpose_eq_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) :
    realCayley (realCayley A) = A :=
  realCayley_realCayley_eq (isUnit_det_one_add_of_transpose_eq_neg hA)

end RealCayley

/-! ### 3. Strict-upper basis and dimension of `Matrix.altMatrixSubmodule (Fin n) ℝ` -/

section AltBasisAndFinrank

private lemma smul_altBasisMatrix_apply_of_lt {n : ℕ} (c : ℝ)
    (p q : {p : Fin n × Fin n // p.1 < p.2}) :
    (c • (Matrix.altBasisMatrix (R := ℝ) p.val.1 p.val.2)) q.val.1 q.val.2 =
      if p = q then c else 0 := by
  have hmat : c • Matrix.altBasisMatrix (R := ℝ) p.val.1 p.val.2 =
      Matrix.single p.val.1 p.val.2 c - Matrix.single p.val.2 p.val.1 c := by
    rw [Matrix.altBasisMatrix_def, smul_sub, Matrix.smul_single, Matrix.smul_single, smul_eq_mul,
      mul_one]
  rw [hmat, Matrix.single_sub_single_apply_of_lt p q c]

private lemma eq_sum_altBasisMatrixSubmodule {n : ℕ} (M : Matrix.altMatrixSubmodule (Fin n) ℝ) :
    M = ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      M.val p.val.1 p.val.2 • Matrix.altBasisMatrixSubmodule p.val.1 p.val.2 := by
  let S : Matrix.altMatrixSubmodule (Fin n) ℝ :=
    ∑ p : {p : Fin n × Fin n // p.1 < p.2},
      M.val p.val.1 p.val.2 • Matrix.altBasisMatrixSubmodule p.val.1 p.val.2
  change M = S
  apply Subtype.ext
  refine Matrix.ext_of_lt_of_transpose_eq_neg M.property.1 S.property.1 M.property.2 S.property.2
      fun i j hij ↦ ?_
  let q : {p : Fin n × Fin n // p.1 < p.2} := ⟨(i, j), hij⟩
  simp only [S, Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.coe_altBasisMatrixSubmodule]
  calc M.val i j
      = ∑ p : {p : Fin n × Fin n // p.1 < p.2}, if p = q then M.val p.val.1 p.val.2 else 0 := by
          simp [q]
    _ = ∑ p : {p : Fin n × Fin n // p.1 < p.2},
          (M.val p.val.1 p.val.2 • Matrix.altBasisMatrix (R := ℝ) p.val.1 p.val.2) i j := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          exact (smul_altBasisMatrix_apply_of_lt (M.val p.val.1 p.val.2) p q).symm

/-- Explicit linear basis of `Matrix.altMatrixSubmodule (Fin n) ℝ` indexed by strictly upper
coordinate pairs `{p : Fin n × Fin n // p.1 < p.2}` using `Matrix.altBasisMatrixSubmodule`. -/
noncomputable def altMatrixSubmoduleBasis (n : ℕ) :
    Module.Basis {p : Fin n × Fin n // p.1 < p.2} ℝ (Matrix.altMatrixSubmodule (Fin n) ℝ) := by
  let b : {p : Fin n × Fin n // p.1 < p.2} → Matrix.altMatrixSubmodule (Fin n) ℝ :=
    fun p ↦ Matrix.altBasisMatrixSubmodule p.val.1 p.val.2
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have hq := congrFun (congrFun (congrArg Subtype.val hc) q.val.1) q.val.2
    simp only [Submodule.coe_sum, SetLike.val_smul, Matrix.sum_apply, Matrix.smul_apply,
      ZeroMemClass.coe_zero, Matrix.zero_apply] at hq
    have hsum : (∑ p : {p : Fin n × Fin n // p.1 < p.2},
        c p • Matrix.altBasisMatrix (R := ℝ) p.val.1 p.val.2 q.val.1 q.val.2) = c q := by
      calc (∑ p : {p : Fin n × Fin n // p.1 < p.2},
              c p • Matrix.altBasisMatrix (R := ℝ) p.val.1 p.val.2 q.val.1 q.val.2)
          = ∑ p : {p : Fin n × Fin n // p.1 < p.2}, if p = q then c p else 0 := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              simpa [Matrix.smul_apply] using smul_altBasisMatrix_apply_of_lt (c p) p q
        _ = c q := by simp
    simpa [b, smul_eq_mul, ← hsum] using hq
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range b) := by
    intro M _
    rw [eq_sum_altBasisMatrixSubmodule M]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  exact Module.Basis.mk hli hsp

/-- Basis vector evaluation for `RealAlgebraic.altMatrixSubmoduleBasis n`. -/
@[simp, grind =]
theorem altMatrixSubmoduleBasis_apply (n : ℕ) (p : {p : Fin n × Fin n // p.1 < p.2}) :
    altMatrixSubmoduleBasis n p = Matrix.altBasisMatrixSubmodule p.val.1 p.val.2 := by
  simp [altMatrixSubmoduleBasis]

/-- Coordinate representation of `M : Matrix.altMatrixSubmodule (Fin n) ℝ` in
`RealAlgebraic.altMatrixSubmoduleBasis n` reads the strict-upper entry `M.1 p.1.1 p.1.2`. -/
@[simp, grind =]
theorem altMatrixSubmoduleBasis_repr_apply (n : ℕ) (M : Matrix.altMatrixSubmodule (Fin n) ℝ)
    (p : {p : Fin n × Fin n // p.1 < p.2}) :
    (altMatrixSubmoduleBasis n).repr M p = M.val p.val.1 p.val.2 := by
  have hM : M = ∑ q : {q : Fin n × Fin n // q.1 < q.2},
      M.val q.val.1 q.val.2 • altMatrixSubmoduleBasis n q := by
    simpa only [altMatrixSubmoduleBasis_apply] using eq_sum_altBasisMatrixSubmodule M
  conv_lhs => rw [hM]
  simp [-altMatrixSubmoduleBasis_apply, Finsupp.single_apply]

/-- The real skew-symmetric matrix space `Matrix.altMatrixSubmodule (Fin n) ℝ` has dimension
`n * (n - 1) / 2`. -/
theorem finrank_altMatrixSubmodule_real (n : ℕ) :
    Module.finrank ℝ (Matrix.altMatrixSubmodule (Fin n) ℝ) = n * (n - 1) / 2 := by
  rw [Module.finrank_eq_card_basis (altMatrixSubmoduleBasis n), Fintype.card_subtype,
    Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

end AltBasisAndFinrank

/-! ### 4. Left-translated Cayley manifold structure and semialgebraic dimension -/

section ManifoldAndDimension

/-- Matrix inversion `Inv.inv : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ` is
continuous at every matrix with nonzero determinant. -/
theorem continuousAt_matrix_inv_of_det_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.det ≠ 0) : ContinuousAt Inv.inv M :=
  continuousAt_matrix_inv M <| by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hM

/-- The real Cayley transform `RealAlgebraic.realCayley` is continuous on
`{M | (1 + M).det ≠ 0}`. -/
theorem continuousOn_realCayley (n : ℕ) :
    ContinuousOn (realCayley (n := n)) {M : Matrix (Fin n) (Fin n) ℝ | (1 + M).det ≠ 0} := by
  intro M hM
  have h1 : ContinuousAt (fun N : Matrix (Fin n) (Fin n) ℝ ↦ 1 - N) M :=
    (continuous_const.sub continuous_id).continuousAt
  have h2 : ContinuousAt (fun N : Matrix (Fin n) (Fin n) ℝ ↦ (1 + N)⁻¹) M :=
    (continuousAt_matrix_inv_of_det_ne_zero hM).comp
      (continuous_const.add continuous_id).continuousAt
  exact (h1.mul h2).continuousWithinAt

private lemma two_mul_one_det_ne_zero (n : ℕ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + 1).det ≠ 0 := by
  have htwo : (1 : Matrix (Fin n) (Fin n) ℝ) + 1 = (2 : ℝ) • 1 := (two_smul ℝ _).symm
  rw [htwo, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  exact pow_ne_zero n two_ne_zero

private lemma transpose_mem_orthogonalGroup_of_mem {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ

/-- Left-translated Cayley chart at `Q : Matrix.orthogonalGroup (Fin n) ℝ`, mapping
`{x ∈ orthogonalGroupLocus n | (1 + Qᵀ * R).det ≠ 0}` homeomorphically onto
`Matrix.altMatrixSubmodule (Fin n) ℝ`. -/
noncomputable def cayleyChart (n : ℕ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    OpenPartialHomeomorph (orthogonalGroupLocus n) (Matrix.altMatrixSubmodule (Fin n) ℝ) where
  toFun x :=
    ⟨realCayley (Q.valᵀ * (matrixRealCoords n).symm x.val),
      realCayley_mem_altMatrixSubmodule_of_mem_orthogonalGroup
        (Submonoid.mul_mem _ (transpose_mem_orthogonalGroup_of_mem Q.property)
          (mem_orthogonalGroupLocus_iff.mp x.property))⟩
  invFun A :=
    ⟨matrixRealCoords n (Q.val * realCayley A.val),
      matrixRealCoords_mem_orthogonalGroupLocus_iff.mpr
        (Submonoid.mul_mem _ Q.property (realCayley_mem_orthogonalGroup A.property.1))⟩
  source := {x : orthogonalGroupLocus n | (1 + Q.valᵀ * (matrixRealCoords n).symm x.val).det ≠ 0}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' A _ := by
    have hQQ : Q.valᵀ * Q.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.property
    simp only [mem_ofPred_eq, LinearEquiv.symm_apply_apply, ← Matrix.mul_assoc, hQQ,
      Matrix.one_mul]
    exact (isUnit_det_one_add_realCayley A.property.1).ne_zero
  left_inv' x hx := by
    have hQQ' : Q.val * Q.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.property
    have hdet : IsUnit (1 + Q.valᵀ * (matrixRealCoords n).symm x.val).det :=
      isUnit_iff_ne_zero.mpr hx
    apply Subtype.ext
    dsimp only
    rw [realCayley_realCayley_eq hdet, ← Matrix.mul_assoc, hQQ', Matrix.one_mul,
      LinearEquiv.apply_symm_apply]
  right_inv' A _ := by
    have hQQ : Q.valᵀ * Q.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.property
    apply Subtype.ext
    dsimp only
    rw [LinearEquiv.symm_apply_apply, ← Matrix.mul_assoc, hQQ, Matrix.one_mul,
      realCayley_realCayley_of_transpose_eq_neg A.property.1]
  open_source := by
    have hcont : Continuous fun x : orthogonalGroupLocus n ↦
        (1 + Q.valᵀ * (matrixRealCoords n).symm x.val).det :=
      (continuous_const.add
        (continuous_const.matrix_mul
          ((matrixRealCoordsCLE n).symm.continuous.comp continuous_subtypeVal))).matrix_det
    exact isOpen_ne.preimage hcont
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hmap : Continuous fun x : orthogonalGroupLocus n ↦
        Q.valᵀ * (matrixRealCoords n).symm x.val :=
      continuous_const.matrix_mul
        ((matrixRealCoordsCLE n).symm.continuous.comp continuous_subtypeVal)
    exact (continuousOn_realCayley n).comp hmap.continuousOn fun x hx ↦ hx
  continuousOn_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    have hcay : Continuous fun A : Matrix.altMatrixSubmodule (Fin n) ℝ ↦ realCayley A.val := by
      rw [← continuousOn_univ]
      exact (continuousOn_realCayley n).comp continuous_subtypeVal.continuousOn
        fun A _ ↦ (isUnit_det_one_add_of_transpose_eq_neg A.property.1).ne_zero
    exact ((matrixRealCoordsCLE n).continuous.comp
      (continuous_const.matrix_mul hcay)).continuousOn

/-- Source description of `RealAlgebraic.cayleyChart`. -/
theorem cayleyChart_source_def (n : ℕ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (cayleyChart n Q).source =
      {x : orthogonalGroupLocus n | (1 + Q.valᵀ * (matrixRealCoords n).symm x.val).det ≠ 0} := by
  rfl

/-- Target of `RealAlgebraic.cayleyChart` is `Set.univ`. -/
@[simp]
theorem cayleyChart_target_def (n : ℕ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    (cayleyChart n Q).target = Set.univ := by
  rfl

/-- Forward evaluation of `RealAlgebraic.cayleyChart n Q`. -/
@[simp, grind =]
theorem cayleyChart_coe_apply (n : ℕ) (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : orthogonalGroupLocus n) :
    ((cayleyChart n Q x : Matrix.altMatrixSubmodule (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      realCayley (Q.valᵀ * (matrixRealCoords n).symm x.val) := by
  rfl

/-- Inverse evaluation of `RealAlgebraic.cayleyChart n Q`. -/
@[simp, grind =]
theorem cayleyChart_symm_coe_apply (n : ℕ) (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix.altMatrixSubmodule (Fin n) ℝ) :
    (((cayleyChart n Q).symm A : orthogonalGroupLocus n) : Fin (n * n) → ℝ) =
      matrixRealCoords n (Q.val * realCayley A.val) := by
  rfl

/-- Every point `x : orthogonalGroupLocus n` belongs to the source of the left-translated Cayley
chart centered at `x` itself (mapping `x` to `0`). -/
theorem mem_cayleyChart_source_self (n : ℕ) (x : orthogonalGroupLocus n) :
    x ∈ (cayleyChart n
      ⟨(matrixRealCoords n).symm x.val, mem_orthogonalGroupLocus_iff.mp x.property⟩).source := by
  have hQQ : ((matrixRealCoords n).symm x.val)ᵀ * (matrixRealCoords n).symm x.val = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp (mem_orthogonalGroupLocus_iff.mp x.property)
  rw [cayleyChart_source_def, Set.mem_ofPred_eq, hQQ]
  exact two_mul_one_det_ne_zero n

/-- Topological manifold `ChartedSpace` structure on `RealAlgebraic.orthogonalGroupLocus n`
modelled on `Matrix.altMatrixSubmodule (Fin n) ℝ` via left-translated Cayley charts. -/
noncomputable instance instChartedSpaceOrthogonalGroupLocus (n : ℕ) :
    ChartedSpace (Matrix.altMatrixSubmodule (Fin n) ℝ) (orthogonalGroupLocus n) where
  atlas := Set.range (cayleyChart n)
  chartAt x :=
    cayleyChart n ⟨(matrixRealCoords n).symm x.val, mem_orthogonalGroupLocus_iff.mp x.property⟩
  mem_chart_source x := mem_cayleyChart_source_self n x
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The semialgebraic dimension of `RealAlgebraic.orthogonalGroupLocus n` equals
`n * (n - 1) / 2`. -/
theorem semialgebraicDim_orthogonalGroupLocus (n : ℕ) :
    semialgebraicDim (orthogonalGroupLocus n) = ((n * (n - 1) / 2 : ℕ) : WithBot ℕ∞) := by
  let T0 : TopologicalSpace (Matrix.altMatrixSubmodule (Fin n) ℝ) := inferInstance
  let c0 : @ChartedSpace (Matrix.altMatrixSubmodule (Fin n) ℝ) T0 (orthogonalGroupLocus n) _ :=
    instChartedSpaceOrthogonalGroupLocus n
  let fd0 : FiniteDimensional ℝ (Matrix.altMatrixSubmodule (Fin n) ℝ) :=
    Module.Finite.of_basis (altMatrixSubmoduleBasis n)
  let _ : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.linftyOpNormedSpace
  let m0 : NormedAddCommGroup (Matrix.altMatrixSubmodule (Fin n) ℝ) := inferInstance
  let ns0 : @NormedSpace ℝ (Matrix.altMatrixSubmodule (Fin n) ℝ) _
      m0.toSeminormedAddCommGroup := inferInstance
  have hsmul : ∀ (c : ℝ) (x : Matrix.altMatrixSubmodule (Fin n) ℝ),
      @norm (Matrix.altMatrixSubmodule (Fin n) ℝ) m0.toNorm (c • x) ≤
        ‖c‖ * @norm (Matrix.altMatrixSubmodule (Fin n) ℝ) m0.toNorm x :=
    ns0.norm_smul_le
  have hT : T0 = m0.toUniformSpace.toTopologicalSpace := by
    change TopologicalSpace.induced Subtype.val
        (inferInstance : TopologicalSpace (Matrix (Fin n) (Fin n) ℝ)) =
      (UniformSpace.comap Subtype.val
        (Matrix.linftyOpNormedAddCommGroup (m := Fin n) (n := Fin n)
          (α := ℝ)).toUniformSpace).toTopologicalSpace
    rw [UniformSpace.toTopologicalSpace_comap]
    rfl
  let ngrp : NormedAddCommGroup (Matrix.altMatrixSubmodule (Fin n) ℝ) :=
    { m0.toMetricSpace.replaceTopology hT with
      norm := m0.norm
      dist_eq := m0.dist_eq }
  let nsp : @NormedSpace ℝ (Matrix.altMatrixSubmodule (Fin n) ℝ) _
      ngrp.toSeminormedAddCommGroup :=
    { norm_smul_le := hsmul }
  have hdim := @semialgebraicDim_eq_finrank_of_chartedSpace (n * n) (orthogonalGroupLocus n)
    (Matrix.altMatrixSubmodule (Fin n) ℝ) ngrp nsp fd0 c0 (orthogonalGroupLocus_nonempty n)
  rw [hdim, finrank_altMatrixSubmodule_real n]

end ManifoldAndDimension

/-! ### 5. Concrete low-dimensional witnesses (`n = 0, 1, 2, 3`) -/

section Witnesses

/-- Dimension-`0` witness: `1 ∈ O(0)`, `dim(so(0)) = 0`, and
`semialgebraicDim (orthogonalGroupLocus 0) = 0`. -/
theorem orthogonalGroupLocus_fin_zero_witness :
    matrixRealCoords 0 1 ∈ orthogonalGroupLocus 0 ∧
      Module.finrank ℝ (Matrix.altMatrixSubmodule (Fin 0) ℝ) = 0 ∧
      semialgebraicDim (orthogonalGroupLocus 0) = ((0 : ℕ) : WithBot ℕ∞) := by
  refine ⟨matrixRealCoords_mem_orthogonalGroupLocus_iff.mpr (one_mem _), ?_, ?_⟩
  · rw [finrank_altMatrixSubmodule_real]
  · rw [semialgebraicDim_orthogonalGroupLocus]

/-- Dimension-`1` witness: both `1` and `-1` lie in `orthogonalGroupLocus 1`, `-1` lies outside
the identity Cayley chart (`(1 + 1ᵀ * (-1)).det = 0`) while lying inside its own left-translated
Cayley chart (`(1 + (-1)ᵀ * (-1)).det = 2 ≠ 0`), and
`semialgebraicDim (orthogonalGroupLocus 1) = 0`. -/
theorem orthogonalGroupLocus_fin_one_witness :
    let I₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let J₁ : Matrix (Fin 1) (Fin 1) ℝ := -1
    matrixRealCoords 1 I₁ ∈ orthogonalGroupLocus 1 ∧
      matrixRealCoords 1 J₁ ∈ orthogonalGroupLocus 1 ∧
      (1 + I₁ᵀ * J₁).det = 0 ∧
      (1 + J₁ᵀ * J₁).det ≠ 0 ∧
      semialgebraicDim (orthogonalGroupLocus 1) = ((0 : ℕ) : WithBot ℕ∞) := by
  dsimp only
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ := one_mem _
  have hJ : (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ Matrix.orthogonalGroup (Fin 1) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; simp
  refine ⟨matrixRealCoords_mem_orthogonalGroupLocus_iff.mpr hI,
    matrixRealCoords_mem_orthogonalGroupLocus_iff.mpr hJ, ?_, ?_, ?_⟩
  · simp
  · simp
  · rw [semialgebraicDim_orthogonalGroupLocus]

/-- Dimension-`2` witness: the basis matrix `J = altBasisMatrix 0 1` maps under `realCayley` to
the `90°` rotation `[[0, -1], [1, 0]] ∈ O(2)`, the reflection `[[1, 0], [0, -1]] ∈ O(2)` has
`(1 + S).det = 0`, the unit-determinant shear `[[1, 1], [0, 1]]` does not lie in
`orthogonalGroupLocus 2`, and `semialgebraicDim (orthogonalGroupLocus 2) = 1`. -/
theorem orthogonalGroupLocus_fin_two_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.altBasisMatrix 0 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    J ∈ Matrix.altMatrixSubmodule (Fin 2) ℝ ∧
      realCayley J = R ∧
      matrixRealCoords 2 R ∈ orthogonalGroupLocus 2 ∧
      realCayley R = J ∧
      matrixRealCoords 2 S ∈ orthogonalGroupLocus 2 ∧
      (1 + S).det = 0 ∧
      matrixRealCoords 2 B ∉ orthogonalGroupLocus 2 ∧
      semialgebraicDim (orthogonalGroupLocus 2) = ((1 : ℕ) : WithBot ℕ∞) := by
  dsimp only
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.altBasisMatrix 0 1
  set R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hJ : J ∈ Matrix.altMatrixSubmodule (Fin 2) ℝ :=
    Matrix.altBasisMatrix_mem_altMatrixSubmodule 0 1
  have hJR : realCayley J = R := by
    have hinv : (1 + J)⁻¹ = Matrix.of ![![(1 / 2 : ℝ), -(1 / 2)], ![1 / 2, 1 / 2]] := by
      refine Matrix.inv_eq_left_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [J, Matrix.altBasisMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [realCayley_def, hinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, R, Matrix.altBasisMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hR_mem : R ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    hJR ▸ realCayley_mem_orthogonalGroup hJ.1
  have hRJ : realCayley R = J := by
    rw [← hJR]
    exact realCayley_realCayley_of_transpose_eq_neg hJ.1
  have hS_mem : S ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hS_det : (1 + S).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [S]
  have hB_not : matrixRealCoords 2 B ∉ orthogonalGroupLocus 2 := by
    rw [matrixRealCoords_mem_orthogonalGroupLocus_iff, Matrix.mem_orthogonalGroup_iff']
    intro hB
    have h01 := congrFun (congrFun hB 0) 1
    simp [B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  refine ⟨hJ, hJR, matrixRealCoords_mem_orthogonalGroupLocus_iff.mpr hR_mem, hRJ,
    matrixRealCoords_mem_orthogonalGroupLocus_iff.mpr hS_mem, hS_det, hB_not, ?_⟩
  rw [semialgebraicDim_orthogonalGroupLocus]

/-- Dimension-`3` witness: the generic `3 × 3` skew-symmetric matrix with entries `(1, -2, 3)`
above the diagonal satisfies `realCayley A ∈ O(3)`, `realCayley (realCayley A) = A`,
`finrank ℝ (Matrix.altMatrixSubmodule (Fin 3) ℝ) = 3`, and
`semialgebraicDim (orthogonalGroupLocus 3) = 3`. -/
theorem orthogonalGroupLocus_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 1, -2], ![-1, 0, 3], ![2, -3, 0]]
    A ∈ Matrix.altMatrixSubmodule (Fin 3) ℝ ∧
      matrixRealCoords 3 (realCayley A) ∈ orthogonalGroupLocus 3 ∧
      realCayley (realCayley A) = A ∧
      Module.finrank ℝ (Matrix.altMatrixSubmodule (Fin 3) ℝ) = 3 ∧
      semialgebraicDim (orthogonalGroupLocus 3) = ((3 : ℕ) : WithBot ℕ∞) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1, -2], ![-1, 0, 3], ![2, -3, 0]]
  have hA : A ∈ Matrix.altMatrixSubmodule (Fin 3) ℝ := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp [A]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  refine ⟨hA, matrixRealCoords_mem_orthogonalGroupLocus_iff.mpr
      (realCayley_mem_orthogonalGroup hA.1),
    realCayley_realCayley_of_transpose_eq_neg hA.1, ?_, ?_⟩
  · rw [finrank_altMatrixSubmodule_real]
  · rw [semialgebraicDim_orthogonalGroupLocus]

end Witnesses

end RealAlgebraic
