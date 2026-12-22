module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Stiefel Manifold Uniform Measure and Sub-Gaussian Column Concentration

This module develops the canonical uniform probability measure on the real Stiefel manifold
`Matrix.Stiefel d T` of $d \times T$ matrices with orthonormal columns ($T \le d$) induced by the
normalized Haar probability measure `MeasureTheory.orthogonalHaarProbMeasure d` on
`Matrix.orthogonalGroup (Fin d) ℝ`, sub-Gaussian moment-generating and spherical tail bounds under
`MeasureTheory.orthogonalHaarProbMeasure`, and conditional cap concentration for Stiefel column
inner products given an arbitrary measurable vector function of preceding columns.

## Main declarations

- **Stiefel manifold & Euclidean column/frame operators**:
  - `Matrix.Stiefel`, `Matrix.Stiefel.transpose_mul_self`, `Matrix.Stiefel.mkOfTransposeMulSelf`,
    `Matrix.setOf_transpose_mul_self_eq_one_eq_stiefelMatrixSet`, `Matrix.instCompactSpaceStiefel`:
    real Stiefel manifold subtype of `Matrix.stiefelMatrixSet (Fin d) (Fin T)`
    ($\{U \in \mathbb{R}^{d \times T} \mid U^\top U = I_T\}$) and its scoped compactness instance.
  - `Matrix.stiefelCol`, `Matrix.norm_stiefelCol`, `Matrix.inner_stiefelCol`,
    `Matrix.orthonormal_stiefelCol`: column extraction in `EuclideanSpace ℝ (Fin d)` and
    orthonormality.
  - `Matrix.stiefelTransposeVec`, `Matrix.norm_stiefelTransposeVec_le`: analysis map
    $x \mapsto (\langle u_j, x \rangle)_{j < T}$ and Bessel's inequality
    $\|U^\top x\|_2 \le \|x\|_2$.
  - `Matrix.stiefelVec`, `Matrix.norm_stiefelVec`, `Matrix.inner_stiefelVec_left`,
    `Matrix.stiefelTransposeVec_stiefelVec`: synthesis isometry
    $y \mapsto \sum_j y_j u_j$ and adjoint identity.
  - `Matrix.orthogonalToStiefel`, `Matrix.stiefelLeftMul`, `Matrix.stiefelUniformMeasure`,
    `Matrix.instIsProbabilityMeasureStiefelUniformMeasure`,
    `Matrix.map_stiefelLeftMul_stiefelUniformMeasure`: canonical column projection
    $O(d) \to \mathrm{St}(d, T)$ and left-$O(d)$-invariant Stiefel uniform probability measure
    pushed forward from `MeasureTheory.orthogonalHaarProbMeasure d`.
- **Orthogonal Haar sub-Gaussian MGF & tail bounds**:
  - `Matrix.integral_exp_inner_orthogonalHaarProbMeasure_le`: exact spherical sub-Gaussian MGF
    bound $\int_{O(m)} \exp\langle Q_{:, j_0}, v \rangle \, d\mu_m(Q) \le \exp(\|v\|^2 / (2 m))$
    for $1 \le m$.
  - `Matrix.orthogonalHaarProbMeasure_abs_inner_gt_le`: two-sided Chernoff tail bound
    $\mu_m(\{Q \mid \tau < |\langle Q_{:, j_0}, v \rangle|\}) \le 2 \exp(-m \tau^2 / (2 R^2))$
    whenever $\|v\| \le R$.
- **Conditional Stiefel column concentration**:
  - `Matrix.blockDiagOrthogonal`: block-diagonal orthogonal embedding
    $O(d - k) \hookrightarrow O(d)$ fixing the first $k$ coordinates.
  - `Matrix.stiefelUniformMeasure_abs_inner_col_gt_le`: conditional spherical cap bound
    $\nu_{d, T}(\{U \mid \tau < |\langle u_j, w(u_0, \dots, u_{k-1}) \rangle|\}) \le
    2 \exp(-(d - k) \tau^2 / (2 R^2))$ for $k \le j < T \le d$ and $\|w(\cdot)\| \le R$.
- **Non-vacuity & sharpness witnesses**:
  - `Matrix.exists_stiefel_one_exact_sign_witness`: non-vacuous witness on `Stiefel 2 1`.
  - `Matrix.exists_stiefel_zero_codim_violation`: sharpness witness at $d = T = k = 1$ showing
    failure of sub-Gaussian decay when conditioning on an already-revealed column ($k > j$).

## References

* Yanpeng Liang, Luo Luo, *On the Complexity of Finding Stationary Points in Stochastic $(L_0,
  L_1)$-Smooth Nonconvex Optimization*, arXiv:2610.21692 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Matrix

/-- The real Stiefel manifold $\mathrm{St}(d, T)$ of $d \times T$ real matrices with orthonormal
columns, defined as the subtype of the canonical Stiefel locus
`Matrix.stiefelMatrixSet (Fin d) (Fin T)`. -/
abbrev Stiefel (d T : ℕ) : Type := Matrix.stiefelMatrixSet (Fin d) (Fin T)

noncomputable section

/-! ### 1. Stiefel Manifold Geometry, Euclidean Column Operators, and Haar Uniform Measures -/

section StiefelGeometry

/-- Orthonormality relation $U^\top U = I_T$ for any $U \in \mathrm{St}(d, T)$. -/
theorem Stiefel.transpose_mul_self {d T : ℕ} (U : Stiefel d T) : U.valᵀ * U.val = 1 :=
  Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp U.property)

/-- Construct an element of `Matrix.Stiefel d T` from $U^\top U = I_T$. -/
def Stiefel.mkOfTransposeMulSelf {d T : ℕ} {U : Matrix (Fin d) (Fin T) ℝ}
    (hU : Uᵀ * U = 1) : Stiefel d T :=
  ⟨U, Matrix.mem_stiefelMatrixSet_iff.mpr (Matrix.isOrthonormalCols_iff.mpr hU)⟩

@[simp, grind =]
theorem Stiefel.coe_mkOfTransposeMulSelf {d T : ℕ} {U : Matrix (Fin d) (Fin T) ℝ}
    (hU : Uᵀ * U = 1) : (Stiefel.mkOfTransposeMulSelf hU).val = U := rfl

/-- Identification of $\{U \in \mathbb{R}^{d \times T} \mid U^\top U = I_T\}$ with
`Matrix.stiefelMatrixSet (Fin d) (Fin T)`. -/
theorem setOf_transpose_mul_self_eq_one_eq_stiefelMatrixSet (d T : ℕ) :
    { U : Matrix (Fin d) (Fin T) ℝ | Uᵀ * U = 1 } = Matrix.stiefelMatrixSet (Fin d) (Fin T) := by
  ext U
  rw [Set.mem_ofPred_eq, Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]

/-- Every entry of a matrix $U \in \mathbb{R}^{d \times T}$ satisfying $U^\top U = I_T$ has
absolute value at most $1$. -/
theorem abs_entry_le_one_of_transpose_mul_self_eq_one {d T : ℕ}
    {U : Matrix (Fin d) (Fin T) ℝ} (hU : Uᵀ * U = 1) (i : Fin d) (j : Fin T) :
    |U i j| ≤ 1 := by
  have hdiag : (Uᵀ * U) j j = 1 := by rw [hU]; simp
  rw [Matrix.mul_apply] at hdiag
  have hsq : U i j ^ 2 ≤ ∑ k : Fin d, U k j ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (U k j)) (Finset.mem_univ i)
  have hsum : ∑ k : Fin d, U k j ^ 2 = 1 := by simpa [Matrix.transpose_apply, sq] using hdiag
  exact abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hsq.trans_eq hsum)

/-- Every entry of $U \in \mathrm{St}(d, T)$ has absolute value at most $1$. -/
theorem Stiefel.abs_apply_le_one {d T : ℕ} (U : Stiefel d T) (i : Fin d) (j : Fin T) :
    |U.val i j| ≤ 1 :=
  abs_entry_le_one_of_transpose_mul_self_eq_one U.transpose_mul_self i j

/-- The Stiefel locus $\{U \in \mathbb{R}^{d \times T} \mid U^\top U = I_T\}$ is closed in the
entrywise matrix topology. -/
theorem isClosed_setOf_transpose_mul_self_eq_one (d T : ℕ) :
    IsClosed { U : Matrix (Fin d) (Fin T) ℝ | Uᵀ * U = 1 } := by
  rw [setOf_transpose_mul_self_eq_one_eq_stiefelMatrixSet]
  exact Matrix.isClosed_stiefelMatrixSet (Fin d) (Fin T)

/-- The Stiefel locus $\{U \in \mathbb{R}^{d \times T} \mid U^\top U = I_T\}$ is compact. -/
theorem isCompact_setOf_transpose_mul_self_eq_one (d T : ℕ) :
    IsCompact { U : Matrix (Fin d) (Fin T) ℝ | Uᵀ * U = 1 } := by
  rw [setOf_transpose_mul_self_eq_one_eq_stiefelMatrixSet]
  exact Matrix.isCompact_stiefelMatrixSet (Fin d) (Fin T)

/-- Compactness of the real Stiefel manifold `Matrix.Stiefel d T`. -/
scoped instance instCompactSpaceStiefel (d T : ℕ) : CompactSpace (Stiefel d T) :=
  isCompact_iff_compactSpace.mp (Matrix.isCompact_stiefelMatrixSet (Fin d) (Fin T))

/-- Extract column `j` of `U : Stiefel d T` as a vector in `EuclideanSpace ℝ (Fin d)`. -/
def stiefelCol {d T : ℕ} (U : Stiefel d T) (j : Fin T) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ U.val i j)

theorem stiefelCol_def {d T : ℕ} (U : Stiefel d T) (j : Fin T) :
    stiefelCol U j = WithLp.toLp 2 (fun i ↦ U.val i j) := rfl

@[simp, grind =]
theorem stiefelCol_apply {d T : ℕ} (U : Stiefel d T) (j : Fin T) (i : Fin d) :
    stiefelCol U j i = U.val i j := rfl

/-- Continuity of `U ↦ stiefelCol U j` on `Stiefel d T`. -/
@[fun_prop]
theorem continuous_stiefelCol {d T : ℕ} (j : Fin T) :
    Continuous (fun U : Stiefel d T ↦ stiefelCol U j) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)

/-- Measurability of `U ↦ stiefelCol U j` on `Stiefel d T`. -/
@[fun_prop]
theorem measurable_stiefelCol {d T : ℕ} (j : Fin T) :
    Measurable (fun U : Stiefel d T ↦ stiefelCol U j) :=
  (continuous_stiefelCol j).measurable

/-- Inner product of two columns of `U : Stiefel d T`: `1` on the diagonal and `0` off-diagonal. -/
@[simp, grind =]
theorem inner_stiefelCol {d T : ℕ} (U : Stiefel d T) (i j : Fin T) :
    ⟪stiefelCol U i, stiefelCol U j⟫ = if i = j then 1 else 0 := by
  have hij := congr_fun (congr_fun U.transpose_mul_self i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hij
  rw [PiLp.inner_apply]
  simpa [Matrix.transpose_apply, mul_comm] using hij

/-- Every column of `U : Stiefel d T` has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_stiefelCol {d T : ℕ} (U : Stiefel d T) (j : Fin T) :
    ‖stiefelCol U j‖ = 1 := by
  have hsq : ‖stiefelCol U j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_stiefelCol, ite_eq_left rfl]
  nlinarith [norm_nonneg (stiefelCol U j)]

/-- The columns of `U : Stiefel d T` form an orthonormal family in `EuclideanSpace ℝ (Fin d)`. -/
theorem orthonormal_stiefelCol {d T : ℕ} (U : Stiefel d T) :
    Orthonormal ℝ (stiefelCol U) :=
  orthonormal_iff_ite.mpr (inner_stiefelCol U)

/-- Coordinate vector of inner products `(⟪u_0, x⟫, ..., ⟪u_{T-1}, x⟫)` in
`EuclideanSpace ℝ (Fin T)`. -/
def stiefelTransposeVec {d T : ℕ} (U : Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun j ↦ ⟪stiefelCol U j, x⟫)

theorem stiefelTransposeVec_def {d T : ℕ} (U : Stiefel d T) (x : EuclideanSpace ℝ (Fin d)) :
    stiefelTransposeVec U x = WithLp.toLp 2 (fun j ↦ ⟪stiefelCol U j, x⟫) := rfl

@[simp, grind =]
theorem stiefelTransposeVec_apply {d T : ℕ} (U : Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin T) :
    stiefelTransposeVec U x j = ⟪stiefelCol U j, x⟫ := rfl

@[simp] theorem stiefelTransposeVec_zero {d T : ℕ} (U : Stiefel d T) :
    stiefelTransposeVec U 0 = 0 := by ext j; simp

@[simp] theorem stiefelTransposeVec_add {d T : ℕ} (U : Stiefel d T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    stiefelTransposeVec U (x + y) = stiefelTransposeVec U x + stiefelTransposeVec U y := by
  ext j; simp [inner_add_right]

@[simp] theorem stiefelTransposeVec_sub {d T : ℕ} (U : Stiefel d T)
    (x y : EuclideanSpace ℝ (Fin d)) :
    stiefelTransposeVec U (x - y) = stiefelTransposeVec U x - stiefelTransposeVec U y := by
  ext j; simp [inner_sub_right]

@[simp] theorem stiefelTransposeVec_neg {d T : ℕ} (U : Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) :
    stiefelTransposeVec U (-x) = -stiefelTransposeVec U x := by ext j; simp

@[simp] theorem stiefelTransposeVec_smul {d T : ℕ} (U : Stiefel d T)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    stiefelTransposeVec U (c • x) = c • stiefelTransposeVec U x := by
  ext j; simp [inner_smul_right]

/-- Synthesis map `y ↦ ∑ j, y j • stiefelCol U j` from `EuclideanSpace ℝ (Fin T)` to
`EuclideanSpace ℝ (Fin d)`. -/
def stiefelVec {d T : ℕ} (U : Stiefel d T)
    (y : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin T, y j • stiefelCol U j

theorem stiefelVec_def {d T : ℕ} (U : Stiefel d T) (y : EuclideanSpace ℝ (Fin T)) :
    stiefelVec U y = ∑ j : Fin T, y j • stiefelCol U j := rfl

@[simp, grind =]
theorem stiefelVec_apply {d T : ℕ} (U : Stiefel d T)
    (y : EuclideanSpace ℝ (Fin T)) (i : Fin d) :
    stiefelVec U y i = ∑ j : Fin T, y j * U.val i j := by simp [stiefelVec_def]

@[simp] theorem stiefelVec_zero {d T : ℕ} (U : Stiefel d T) :
    stiefelVec U 0 = 0 := by simp [stiefelVec_def]

@[simp] theorem stiefelVec_add {d T : ℕ} (U : Stiefel d T)
    (y₁ y₂ : EuclideanSpace ℝ (Fin T)) :
    stiefelVec U (y₁ + y₂) = stiefelVec U y₁ + stiefelVec U y₂ := by
  simp [stiefelVec_def, add_smul, Finset.sum_add_distrib]

@[simp] theorem stiefelVec_sub {d T : ℕ} (U : Stiefel d T)
    (y₁ y₂ : EuclideanSpace ℝ (Fin T)) :
    stiefelVec U (y₁ - y₂) = stiefelVec U y₁ - stiefelVec U y₂ := by
  simp [stiefelVec_def, sub_smul, Finset.sum_sub_distrib]

@[simp] theorem stiefelVec_neg {d T : ℕ} (U : Stiefel d T) (y : EuclideanSpace ℝ (Fin T)) :
    stiefelVec U (-y) = -stiefelVec U y := by
  simp [stiefelVec_def, neg_smul, Finset.sum_neg_distrib]

@[simp] theorem stiefelVec_smul {d T : ℕ} (U : Stiefel d T)
    (c : ℝ) (y : EuclideanSpace ℝ (Fin T)) :
    stiefelVec U (c • y) = c • stiefelVec U y := by
  simp [stiefelVec_def, mul_smul, Finset.smul_sum]

/-- Adjointness of `stiefelVec U` and `stiefelTransposeVec U`:
`⟪stiefelVec U y, x⟫ = ⟪y, stiefelTransposeVec U x⟫`. -/
theorem inner_stiefelVec_left {d T : ℕ} (U : Stiefel d T)
    (y : EuclideanSpace ℝ (Fin T)) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪stiefelVec U y, x⟫ = ⟪y, stiefelTransposeVec U x⟫ := by
  rw [stiefelVec_def, sum_inner, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [real_inner_smul_left, mul_comm]

/-- Symmetric adjointness `⟪x, stiefelVec U y⟫ = ⟪stiefelTransposeVec U x, y⟫`. -/
theorem inner_stiefelVec_right {d T : ℕ} (U : Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin T)) :
    ⟪x, stiefelVec U y⟫ = ⟪stiefelTransposeVec U x, y⟫ := by
  rw [real_inner_comm, inner_stiefelVec_left, real_inner_comm]

/-- Left inverse property `stiefelTransposeVec U (stiefelVec U y) = y` from column
orthonormality. -/
@[simp]
theorem stiefelTransposeVec_stiefelVec {d T : ℕ} (U : Stiefel d T)
    (y : EuclideanSpace ℝ (Fin T)) :
    stiefelTransposeVec U (stiefelVec U y) = y := by
  ext j; simp [stiefelVec_def, inner_sum, inner_smul_right]

/-- Isometric property of `stiefelVec U`: `‖stiefelVec U y‖ = ‖y‖`. -/
@[simp, grind =]
theorem norm_stiefelVec {d T : ℕ} (U : Stiefel d T) (y : EuclideanSpace ℝ (Fin T)) :
    ‖stiefelVec U y‖ = ‖y‖ := by
  have hsq : ‖stiefelVec U y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_stiefelVec_left, stiefelTransposeVec_stiefelVec,
      real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (stiefelVec U y), norm_nonneg y]

/-- Bessel's inequality for orthonormal Stiefel columns:
`‖stiefelTransposeVec U x‖ ≤ ‖x‖`. -/
theorem norm_stiefelTransposeVec_le {d T : ℕ} (U : Stiefel d T)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖stiefelTransposeVec U x‖ ≤ ‖x‖ := by
  set y := stiefelTransposeVec U x
  have h0 : 0 ≤ ⟪x - stiefelVec U y, x - stiefelVec U y⟫ := real_inner_self_nonneg
  have h1 : ⟪x, stiefelVec U y⟫ = ‖y‖ ^ 2 := by
    rw [inner_stiefelVec_right]; exact real_inner_self_eq_norm_sq y
  have h2 : ⟪stiefelVec U y, x⟫ = ‖y‖ ^ 2 := by
    rw [inner_stiefelVec_left]; exact real_inner_self_eq_norm_sq y
  have h3 : ⟪stiefelVec U y, stiefelVec U y⟫ = ‖y‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_stiefelVec]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    h1, h2, h3] at h0
  nlinarith [norm_nonneg y, norm_nonneg x]

end StiefelGeometry

section OrthogonalHaar

/-- Canonical restriction of an orthogonal matrix `Q : orthogonalGroup (Fin d) ℝ` to its first
`T` orthonormal columns (`T ≤ d`). -/
def orthogonalToStiefel {d T : ℕ} (hTd : T ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) : Stiefel d T :=
  Stiefel.mkOfTransposeMulSelf (U := Matrix.of fun i j ↦ Q.val i (Fin.castLE hTd j)) <| by
    have hQ : Q.valᵀ * Q.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 Q.property
    ext j₁ j₂
    have hj := congr_fun (congr_fun hQ (Fin.castLE hTd j₁)) (Fin.castLE hTd j₂)
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using hj

theorem orthogonalToStiefel_def {d T : ℕ} (hTd : T ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    (orthogonalToStiefel hTd Q).val = Matrix.of fun i j ↦ Q.val i (Fin.castLE hTd j) := rfl

@[simp, grind =]
theorem orthogonalToStiefel_apply {d T : ℕ} (hTd : T ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (j : Fin T) :
    (orthogonalToStiefel hTd Q).val i j = Q.val i (Fin.castLE hTd j) := rfl

@[simp, grind =]
theorem stiefelCol_orthogonalToStiefel {d T : ℕ} (hTd : T ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (j : Fin T) :
    stiefelCol (orthogonalToStiefel hTd Q) j =
      WithLp.toLp 2 (fun i ↦ Q.val i (Fin.castLE hTd j)) := rfl

/-- Continuity of `orthogonalToStiefel hTd`. -/
@[fun_prop]
theorem continuous_orthogonalToStiefel {d T : ℕ} (hTd : T ≤ d) :
    Continuous (orthogonalToStiefel hTd) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  change Continuous (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ Q.val i (Fin.castLE hTd j))
  exact (continuous_apply (Fin.castLE hTd j)).comp
    ((continuous_apply i).comp continuous_subtypeVal)

/-- Borel measurability of `orthogonalToStiefel hTd`. -/
@[fun_prop]
theorem measurable_orthogonalToStiefel {d T : ℕ} (hTd : T ≤ d) :
    Measurable (orthogonalToStiefel hTd) :=
  (continuous_orthogonalToStiefel hTd).measurable

/-- Left action of `orthogonalGroup (Fin d) ℝ` on `Stiefel d T` by matrix multiplication. -/
def stiefelLeftMul {d T : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Stiefel d T) : Stiefel d T :=
  Stiefel.mkOfTransposeMulSelf (U := Q.val * U.val) <| by
    have hQ : Q.valᵀ * Q.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 Q.property
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q.valᵀ, hQ,
      Matrix.one_mul, U.transpose_mul_self]

theorem stiefelLeftMul_def {d T : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) (U : Stiefel d T) :
    (stiefelLeftMul Q U).val = Q.val * U.val := rfl

@[simp, grind =]
theorem stiefelLeftMul_apply {d T : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (U : Stiefel d T) (i : Fin d) (j : Fin T) :
    (stiefelLeftMul Q U).val i j = (Q.val * U.val) i j := rfl

/-- Continuity of `stiefelLeftMul Q` on `Stiefel d T`. -/
@[fun_prop]
theorem continuous_stiefelLeftMul {d T : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    Continuous (stiefelLeftMul Q : Stiefel d T → Stiefel d T) :=
  Continuous.subtype_mk (continuous_const.matrix_mul continuous_subtypeVal) _

/-- Measurability of `stiefelLeftMul Q` on `Stiefel d T`. -/
@[fun_prop]
theorem measurable_stiefelLeftMul {d T : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    Measurable (stiefelLeftMul Q : Stiefel d T → Stiefel d T) :=
  (continuous_stiefelLeftMul Q).measurable

/-- Equivariance of `orthogonalToStiefel hTd` under left multiplication by `Q ∈ O(d)`. -/
@[simp]
theorem orthogonalToStiefel_mul_left {d T : ℕ} (hTd : T ≤ d)
    (Q R : Matrix.orthogonalGroup (Fin d) ℝ) :
    orthogonalToStiefel hTd (Q * R) = stiefelLeftMul Q (orthogonalToStiefel hTd R) := by
  ext i j; simp [Matrix.mul_apply]

/-- Canonical uniform probability measure on `Stiefel d T` (`T ≤ d`), obtained as the pushforward
of `MeasureTheory.orthogonalHaarProbMeasure d` under `orthogonalToStiefel hTd`. -/
def stiefelUniformMeasure (d T : ℕ) (hTd : T ≤ d) : Measure (Stiefel d T) :=
  (orthogonalHaarProbMeasure d).map (orthogonalToStiefel hTd)

theorem stiefelUniformMeasure_def (d T : ℕ) (hTd : T ≤ d) :
    stiefelUniformMeasure d T hTd =
      (orthogonalHaarProbMeasure d).map (orthogonalToStiefel hTd) := rfl

/-- `stiefelUniformMeasure d T hTd` is a probability measure on `Stiefel d T`. -/
instance instIsProbabilityMeasureStiefelUniformMeasure (d T : ℕ) (hTd : T ≤ d) :
    IsProbabilityMeasure (stiefelUniformMeasure d T hTd) := by
  rw [stiefelUniformMeasure_def]; infer_instance

/-- Left `O(d)`-invariance of `stiefelUniformMeasure d T hTd`. -/
@[simp]
theorem map_stiefelLeftMul_stiefelUniformMeasure {d T : ℕ} (hTd : T ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    (stiefelUniformMeasure d T hTd).map (stiefelLeftMul Q) = stiefelUniformMeasure d T hTd := by
  rw [stiefelUniformMeasure_def, Measure.map_map (measurable_stiefelLeftMul Q)
    (measurable_orthogonalToStiefel hTd)]
  have hcomp : stiefelLeftMul Q ∘ orthogonalToStiefel hTd =
      orthogonalToStiefel hTd ∘ (Q * ·) :=
    funext fun R ↦ (orthogonalToStiefel_mul_left hTd Q R).symm
  rw [hcomp, ← Measure.map_map (measurable_orthogonalToStiefel hTd) (measurable_const_mul Q),
    map_mul_left_eq_self (orthogonalHaarProbMeasure d) Q]

end OrthogonalHaar

/-! ### 2. Sub-Gaussian Spherical Concentration under `orthogonalHaarProbMeasure` -/

section SubGaussianOrthogonal

private lemma continuous_orthogonalCol {m : ℕ} (j₀ : Fin m) :
    Continuous (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦
      WithLp.toLp 2 (fun i ↦ Q.val i j₀)) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (continuous_apply j₀).comp ((continuous_apply i).comp continuous_subtypeVal)

/-- Householder reflection sending any unit vector `u` to any unit vector `w`. -/
private lemma exists_orthogonal_mulVec_eq {m : ℕ}
    {u w : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    ∃ R : Matrix.orthogonalGroup (Fin m) ℝ, R.val *ᵥ u.ofLp = w.ofLp := by
  by_cases huw : u = w
  · subst huw; exact ⟨1, by simp⟩
  · have hn_pos : 0 < ‖u - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw)
    set z : EuclideanSpace ℝ (Fin m) := ‖u - w‖⁻¹ • (u - w)
    have hz_norm : ‖z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), inv_mul_cancel₀ hn_pos.ne']
    have hz_dot : z.ofLp ⬝ᵥ z.ofLp = 1 := by
      have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) z
      rw [hz_norm, one_pow] at h
      simpa [dotProduct, sq] using h.symm
    let M : Matrix (Fin m) (Fin m) ℝ := 1 - (2 : ℝ) • Matrix.vecMulVec z.ofLp z.ofLp
    have hM_mulVec : ∀ x : Fin m → ℝ, M *ᵥ x = x - (2 * (z.ofLp ⬝ᵥ x)) • z.ofLp := fun x ↦ by
      ext i
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      change x i - 2 * (Matrix.vecMulVec z.ofLp z.ofLp *ᵥ x) i =
        x i - (2 * (z.ofLp ⬝ᵥ x)) * z.ofLp i
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum,
        mul_left_comm, mul_comm]
    have hM_orth : M ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec]
      intro x y
      rw [hM_mulVec x, hM_mulVec y, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, hz_dot, mul_one, dotProduct_comm x z.ofLp]; ring
    refine ⟨⟨M, hM_orth⟩, ?_⟩
    rw [hM_mulVec]
    have hdiff_sq : ‖u - w‖ ^ 2 = 2 * (1 - ⟪w, u⟫) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hw, real_inner_comm u w]; ring
    have hz_u : 2 * (z.ofLp ⬝ᵥ u.ofLp) = ‖u - w‖ := by
      have hinner : z.ofLp ⬝ᵥ u.ofLp = ⟪z, u⟫ := by simp [PiLp.inner_apply, dotProduct, mul_comm]
      rw [hinner, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow,
        show 1 - ⟪w, u⟫ = ‖u - w‖ ^ 2 / 2 by linarith]
      field_simp [hn_pos.ne']
    rw [hz_u]; ext i
    have hzi : z.ofLp i = ‖u - w‖⁻¹ * (u.ofLp i - w.ofLp i) := rfl
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hzi]
    field_simp [hn_pos.ne']; ring

/-- Orthogonal invariance of the standard product Gaussian measure on `Fin m → ℝ`. -/
private lemma map_mulVecLin_pi_gaussianReal {m : ℕ} (M : Matrix.orthogonalGroup (Fin m) ℝ) :
    (Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)).map M.val.mulVecLin =
      Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ) := by
  let γ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)
  have hdet_or := TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup M.property
  have hdet_abs : |M.val.det| = 1 := by rcases hdet_or with h | h <;> simp [h]
  have hdet_ne : M.val.det ≠ 0 := by rcases hdet_or with h | h <;> linarith
  have hlin_meas : Measurable M.val.mulVecLin := M.val.mulVecLin.continuous_on_pi.measurable
  have hvol : (volume : Measure (Fin m → ℝ)).map M.val.mulVecLin = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne, abs_inv, hdet_abs, inv_one,
      ENNReal.ofReal_one, one_smul]
  have hpdf_inv : ∀ x : Fin m → ℝ,
      (∏ i : Fin m, gaussianPDFReal 0 1 ((M.val *ᵥ x) i)) =
        ∏ i : Fin m, gaussianPDFReal 0 1 (x i) := fun x ↦ by
    have hdot : ∑ i : Fin m, (M.val *ᵥ x) i ^ 2 = ∑ i : Fin m, x i ^ 2 := by
      simpa [dotProduct, sq] using
          (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp M.property) x x
    rw [TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin m) (M.val *ᵥ x),
      TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin m) x, hdot]
  ext s hs
  change (γ.map M.val.mulVecLin) s = γ s
  have hγ : γ = (volume : Measure (Fin m → ℝ)).withDensity
      fun x ↦ ENNReal.ofReal (∏ i : Fin m, gaussianPDFReal 0 1 (x i)) := by
    simpa only [MeasureTheory.volume_pi] using
      TauCeti.Probability.pi_gaussianReal_eq_withDensity (Fin m)
  rw [Measure.map_apply hlin_meas hs, hγ, withDensity_apply _ (hlin_meas hs),
    withDensity_apply _ hs]
  have hpre : ∫⁻ x in M.val.mulVecLin ⁻¹' s,
      ENNReal.ofReal (∏ i : Fin m, gaussianPDFReal 0 1 (x i)) =
      ∫⁻ x in M.val.mulVecLin ⁻¹' s,
        ENNReal.ofReal (∏ i : Fin m, gaussianPDFReal 0 1 ((M.val.mulVecLin x) i)) :=
    setLIntegral_congr_fun (hlin_meas hs) fun x _ ↦ by simp [hpdf_inv x]
  rw [hpre]
  have hchg := setLIntegral_map (μ := (volume : Measure (Fin m → ℝ))) hs
    (TauCeti.Probability.measurable_prod_gaussianPDFReal (Fin m)).ennreal_ofReal hlin_meas
  rw [hvol] at hchg; exact hchg.symm

/-- Even 1D standard Gaussian moment via Stein integration by parts. -/
private lemma integral_pow_two_mul_gaussianReal_zero_one :
    ∀ k : ℕ, ∫ t : ℝ, t ^ (2 * k) ∂(gaussianReal 0 1) =
      ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1)
  | 0 => by simp
  | k + 1 => by
    have hsplit : ∀ t : ℝ, t ^ (2 * (k + 1)) = t * t ^ (2 * k + 1) := fun t ↦ by
      rw [show 2 * (k + 1) = 1 + (2 * k + 1) by omega, pow_add, pow_one]
    simp_rw [hsplit]
    have hderiv_at : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ s ^ (2 * k + 1)) (((2 * (k : ℝ) + 1)) * t ^ (2 * k)) t :=
      fun t ↦ by simpa [Nat.cast_add, Nat.cast_mul] using (hasDerivAt_pow (2 * k + 1) t)
    have hderiv : deriv (fun s : ℝ ↦ s ^ (2 * k + 1)) =
        fun t : ℝ ↦ (2 * (k : ℝ) + 1) * t ^ (2 * k) := funext fun t ↦ (hderiv_at t).deriv
    have hxf : Integrable (fun t : ℝ ↦ t * t ^ (2 * k + 1)) (gaussianReal 0 1) := by
      simpa only [← hsplit] using TauCeti.integrable_pow_gaussianReal 0 1 (2 * (k + 1))
    have hdf : Integrable (deriv (fun s : ℝ ↦ s ^ (2 * k + 1))) (gaussianReal 0 1) := by
      rw [hderiv]; exact (TauCeti.integrable_pow_gaussianReal 0 1 (2 * k)).const_mul _
    rw [TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal _
      (fun t ↦ (hderiv_at t).differentiableAt) hxf hdf, hderiv, integral_const_mul,
      integral_pow_two_mul_gaussianReal_zero_one k, Finset.prod_range_succ, mul_comm]

private lemma integral_coord_pow_two_mul_pi_gaussianReal {m : ℕ} (j₀ : Fin m) (k : ℕ) :
    ∫ x : Fin m → ℝ, (x j₀) ^ (2 * k) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1) := by
  have hmp := MeasureTheory.measurePreserving_eval
    (fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)) j₀
  have hmap : ∫ t : ℝ, t ^ (2 * k) ∂(gaussianReal 0 1) =
      ∫ x : Fin m → ℝ, (x j₀) ^ (2 * k) ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map (measurable_pi_apply j₀).aemeasurable
      (continuous_pow (2 * k)).aestronglyMeasurable
  rw [← hmap, integral_pow_two_mul_gaussianReal_zero_one]

/-- Integrability of `x ↦ (∑ i, x i ^ 2) ^ k` under the product Gaussian measure on `Fin m → ℝ`. -/
private lemma integrable_sum_sq_pow_pi_gaussianReal {m : ℕ} (k : ℕ) :
    Integrable (fun x : Fin m → ℝ ↦ (∑ i : Fin m, x i ^ 2) ^ k)
      (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) := by
  let γ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  cases k with
  | zero => simp
  | succ k' =>
    have hbound : ∀ x : Fin m → ℝ,
        (∑ i : Fin m, x i ^ 2) ^ (k' + 1) ≤
          ((m : ℝ) ^ (k' + 1)) * ∑ i : Fin m, (x i) ^ (2 * (k' + 1)) := fun x ↦ by
      by_cases hm : m = 0
      · subst hm; simp
      · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ
          (fun i : Fin m ↦ x i ^ 2) ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
        have hsum_le : ∑ i : Fin m, x i ^ 2 ≤ (m : ℝ) * (x i_max ^ 2) :=
          (Finset.sum_le_sum fun i _ ↦ hi_max i (Finset.mem_univ i)).trans_eq (by simp)
        have hpow_le := pow_le_pow_left₀
          (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) hsum_le (k' + 1)
        calc (∑ i : Fin m, x i ^ 2) ^ (k' + 1)
            ≤ (m : ℝ) ^ (k' + 1) * (x i_max) ^ (2 * (k' + 1)) := by
              rwa [mul_pow, ← pow_mul] at hpow_le
          _ ≤ (m : ℝ) ^ (k' + 1) * ∑ i : Fin m, (x i) ^ (2 * (k' + 1)) := by
              gcongr
              exact Finset.single_le_sum (f := fun i : Fin m ↦ (x i) ^ (2 * (k' + 1)))
                (fun i _ ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg (x i)) (k' + 1))
                (Finset.mem_univ i_max)
    have hint_dom : Integrable
        (fun x : Fin m → ℝ ↦ (m : ℝ) ^ (k' + 1) * ∑ i : Fin m, (x i) ^ (2 * (k' + 1))) γ :=
      Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
        (MeasureTheory.measurePreserving_eval _ i).integrable_comp_of_integrable
          (TauCeti.integrable_pow_gaussianReal 0 1 (2 * (k' + 1)))) _
    have hcont : Continuous (fun x : Fin m → ℝ ↦ (∑ i : Fin m, x i ^ 2) ^ (k' + 1)) :=
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).pow 2).pow (k' + 1)
    refine hint_dom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) (k' + 1))]
    exact hbound x

/-- 1D Stein identity for `t ↦ t * (t ^ 2 + c) ^ k` under `gaussianReal 0 1`. -/
private lemma integral_mul_sq_add_pow_gaussianReal (c : ℝ) (hc : 0 ≤ c) (k : ℕ) :
    ∫ t : ℝ, t * (t * (t ^ 2 + c) ^ k) ∂(gaussianReal 0 1) =
      ∫ t : ℝ, ((t ^ 2 + c) ^ k + 2 * (k : ℝ) * t ^ 2 * (t ^ 2 + c) ^ (k - 1))
        ∂(gaussianReal 0 1) := by
  let g : ℝ → ℝ := fun t ↦ t * (t ^ 2 + c) ^ k
  have hg_deriv : ∀ t : ℝ, HasDerivAt g
      ((t ^ 2 + c) ^ k + 2 * (k : ℝ) * t ^ 2 * (t ^ 2 + c) ^ (k - 1)) t := fun t ↦ by
    cases k with
    | zero =>
      have hg0 : g = fun s : ℝ ↦ s := funext fun s ↦ by simp [g]
      rw [hg0]; simpa using hasDerivAt_id' t
    | succ k' =>
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + c) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const c
      have h2 := h1.pow (k' + 1)
      have h3 := (hasDerivAt_id' t).mul h2
      change HasDerivAt g _ t at h3 ⊢
      refine h3.congr_deriv ?_
      simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  have hderiv_eq : deriv g = fun t : ℝ ↦
      (t ^ 2 + c) ^ k + 2 * (k : ℝ) * t ^ 2 * (t ^ 2 + c) ^ (k - 1) :=
    funext fun t ↦ (hg_deriv t).deriv
  have hpoly_int : ∀ d : ℕ, Integrable (fun t : ℝ ↦ |t| ^ d) (gaussianReal 0 1) := fun d ↦ by
    simpa [Real.norm_eq_abs] using
      (memLp_id_gaussianReal' (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
        (d : ℝ≥0∞) (by simp)).integrable_norm_pow'
  have hbound_pow : ∀ r : ℕ, ∃ C : ℝ, ∀ t : ℝ,
      |(t ^ 2 + c) ^ r| ≤ C * (1 + |t| ^ (2 * r)) := fun r ↦ by
    refine ⟨(2 * max 1 c) ^ r, fun t ↦ ?_⟩
    have ht_nn : 0 ≤ t ^ 2 + c := add_nonneg (sq_nonneg t) hc
    rw [abs_of_nonneg (pow_nonneg ht_nn r)]
    have hbase : t ^ 2 + c ≤ (2 * max 1 c) * max 1 (t ^ 2) := by
      nlinarith [le_max_left 1 c, le_max_right 1 c, le_max_left 1 (t ^ 2), le_max_right 1 (t ^ 2)]
    have hpow1 := pow_le_pow_left₀ ht_nn hbase r
    rw [mul_pow] at hpow1
    refine hpow1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_total 1 (t ^ 2) with h1 | h1
    · rw [max_eq_right h1, ← sq_abs t, ← pow_mul]; linarith [pow_nonneg (abs_nonneg t) (2 * r)]
    · rw [max_eq_left h1, one_pow]; linarith [pow_nonneg (abs_nonneg t) (2 * r)]
  obtain ⟨C1, hC1⟩ := hbound_pow k
  obtain ⟨C2, hC2⟩ := hbound_pow (k - 1)
  have htg_int : Integrable (fun t : ℝ ↦ t * g t) (gaussianReal 0 1) := by
    have hdom : Integrable
        (fun t : ℝ ↦ C1 * (t ^ 2 + |t| ^ (2 * k + 2))) (gaussianReal 0 1) :=
      ((TauCeti.integrable_pow_gaussianReal 0 1 2).add (hpoly_int (2 * k + 2))).const_mul C1
    refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
    have heq : t * g t = t ^ 2 * (t ^ 2 + c) ^ k := by simp [g]; ring
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_mul_of_nonneg_left (hC1 t) (sq_nonneg t)).trans_eq
      (by rw [pow_add |t| (2 * k) 2, sq_abs]; ring)
  have hdg_int : Integrable (deriv g) (gaussianReal 0 1) := by
    rw [hderiv_eq]
    have hdom1 : Integrable (fun t : ℝ ↦ C1 * (1 + |t| ^ (2 * k))) (gaussianReal 0 1) :=
      ((integrable_const (1 : ℝ)).add (hpoly_int (2 * k))).const_mul C1
    have hdom2 : Integrable
        (fun t : ℝ ↦ 2 * (k : ℝ) * C2 * (t ^ 2 + |t| ^ (2 * (k - 1) + 2))) (gaussianReal 0 1) :=
      ((TauCeti.integrable_pow_gaussianReal 0 1 2).add
        (hpoly_int (2 * (k - 1) + 2))).const_mul (2 * (k : ℝ) * C2)
    refine (hdom1.add hdom2).mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add (hC1 t) ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k),
      abs_of_nonneg (sq_nonneg t)]
    exact (mul_le_mul_of_nonneg_left (hC2 t) (by positivity)).trans_eq
      (by dsimp only; rw [pow_add |t| (2 * (k - 1)) 2, sq_abs]; ring)
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal g
    (fun t ↦ (hg_deriv t).differentiableAt) htg_int hdg_int
  rwa [hderiv_eq] at hibp

/-- Moment of the squared Euclidean norm `(∑ i, x i ^ 2) ^ k` under the standard product Gaussian
measure on `Fin m → ℝ`. -/
private lemma integral_sum_sq_pow_pi_gaussianReal {m : ℕ} :
    ∀ k : ℕ, ∫ x : Fin m → ℝ, (∑ i : Fin m, x i ^ 2) ^ k
        ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) =
      ∏ r ∈ Finset.range k, ((m : ℝ) + 2 * (r : ℝ))
  | 0 => by simp
  | k + 1 => by
    let γ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
    have hsplit : ∀ x : Fin m → ℝ,
        (∑ i : Fin m, x i ^ 2) ^ (k + 1) =
          ∑ i : Fin m, x i * (x i * (∑ j : Fin m, x j ^ 2) ^ k) := fun x ↦ by
      rw [pow_succ', Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_term : ∀ r : ℕ, ∀ i : Fin m,
        Integrable (fun x : Fin m → ℝ ↦ x i * (x i * (∑ j : Fin m, x j ^ 2) ^ r)) γ := by
      intro r i
      have hcont : Continuous (fun x : Fin m → ℝ ↦ x i * (x i * (∑ j : Fin m, x j ^ 2) ^ r)) :=
        (continuous_apply i).mul <| (continuous_apply i).mul <|
          (continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).pow 2).pow r
      refine (integrable_sum_sq_pow_pi_gaussianReal (m := m) (r + 1)).mono'
        hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      have hnonneg : 0 ≤ x i * (x i * (∑ j : Fin m, x j ^ 2) ^ r) := by
        rw [show x i * (x i * (∑ j : Fin m, x j ^ 2) ^ r) =
          x i ^ 2 * (∑ j : Fin m, x j ^ 2) ^ r by ring]
        exact mul_nonneg (sq_nonneg _) (pow_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) r)
      rw [Real.norm_of_nonneg hnonneg, pow_succ']
      exact (by ring : x i * (x i * (∑ j : Fin m, x j ^ 2) ^ r) =
        x i ^ 2 * (∑ j : Fin m, x j ^ 2) ^ r).trans_le <|
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
          (pow_nonneg (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) r)
    have hcoord : ∀ i : Fin m,
        ∫ x : Fin m → ℝ, x i * (x i * (∑ j : Fin m, x j ^ 2) ^ k) ∂γ =
          ∫ x : Fin m → ℝ,
            ((∑ j : Fin m, x j ^ 2) ^ k +
              2 * (k : ℝ) * x i ^ 2 * (∑ j : Fin m, x j ^ 2) ^ (k - 1)) ∂γ := fun i ↦ by
      rw [← TauCeti.integral_integral_update_pi
        (fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)) i (hint_term k i)]
      have hslice : ∀ z : Fin m → ℝ,
          ∫ t : ℝ, (Function.update z i t i) *
              ((Function.update z i t i) * (∑ j : Fin m, (Function.update z i t j) ^ 2) ^ k)
              ∂(gaussianReal 0 1) =
            ∫ t : ℝ,
              ((∑ j : Fin m, (Function.update z i t j) ^ 2) ^ k +
                2 * (k : ℝ) * (Function.update z i t i) ^ 2 *
                  (∑ j : Fin m, (Function.update z i t j) ^ 2) ^ (k - 1)) ∂(gaussianReal 0 1) := by
        intro z
        set S_rest : ℝ := ∑ j ∈ Finset.univ.erase i, z j ^ 2
        have hsum_upd : ∀ t : ℝ,
            ∑ j : Fin m, (Function.update z i t j) ^ 2 = t ^ 2 + S_rest := fun t ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
          exact congrArg (t ^ 2 + ·) (Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
        simpa only [Function.update_self, hsum_upd] using
          integral_mul_sq_add_pow_gaussianReal S_rest
            (Finset.sum_nonneg fun j _ ↦ sq_nonneg (z j)) k
      simp_rw [hslice]
      have hint_rhs : Integrable (fun x : Fin m → ℝ ↦
          (∑ j : Fin m, x j ^ 2) ^ k +
            2 * (k : ℝ) * x i ^ 2 * (∑ j : Fin m, x j ^ 2) ^ (k - 1)) γ := by
        refine (integrable_sum_sq_pow_pi_gaussianReal k).add ?_
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.add_sub_cancel]
          exact ((hint_term k' i).const_mul (2 * ((k' + 1 : ℕ) : ℝ))).congr
            (Filter.Eventually.of_forall fun x ↦ by simp only [Nat.cast_add, Nat.cast_one]; ring)
      exact TauCeti.integral_integral_update_pi
        (fun _ : Fin m ↦ (gaussianReal 0 1 : Measure ℝ)) i hint_rhs
    have hlhs : ∫ x : Fin m → ℝ, (∑ i : Fin m, x i ^ 2) ^ (k + 1) ∂γ =
        ∑ i : Fin m, ∫ x : Fin m → ℝ, x i * (x i * (∑ j : Fin m, x j ^ 2) ^ k) ∂γ := by
      simp_rw [hsplit]; exact integral_finsetSum Finset.univ fun i _ ↦ hint_term k i
    rw [hlhs]; simp_rw [hcoord]
    cases k with
    | zero => simp [γ]
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      have hcombine : ∑ i : Fin m,
          ∫ x : Fin m → ℝ,
            ((∑ j : Fin m, x j ^ 2) ^ (k' + 1) +
              2 * ((k' + 1 : ℕ) : ℝ) * x i ^ 2 * (∑ j : Fin m, x j ^ 2) ^ k') ∂γ =
          ((m : ℝ) + 2 * ((k' + 1 : ℕ) : ℝ)) *
            ∫ x : Fin m → ℝ, (∑ j : Fin m, x j ^ 2) ^ (k' + 1) ∂γ := by
        have hint1 : Integrable (fun x : Fin m → ℝ ↦ (∑ j : Fin m, x j ^ 2) ^ (k' + 1)) γ :=
          integrable_sum_sq_pow_pi_gaussianReal (m := m) (k' + 1)
        have hint2 : ∀ i : Fin m,
            Integrable (fun x : Fin m → ℝ ↦
              2 * ((k' + 1 : ℕ) : ℝ) * x i ^ 2 * (∑ j : Fin m, x j ^ 2) ^ k') γ := fun i ↦
          ((hint_term k' i).const_mul (2 * ((k' + 1 : ℕ) : ℝ))).congr
            (Filter.Eventually.of_forall fun x ↦ by ring)
        rw [← integral_finsetSum (μ := γ) Finset.univ
          (f := fun (i : Fin m) (x : Fin m → ℝ) ↦
            (∑ j : Fin m, x j ^ 2) ^ (k' + 1) +
              2 * ((k' + 1 : ℕ) : ℝ) * x i ^ 2 * (∑ j : Fin m, x j ^ 2) ^ k')
          fun i _ ↦ hint1.add (hint2 i)]
        have hsum_fn : ∀ x : Fin m → ℝ,
            (∑ i : Fin m, ((∑ j : Fin m, x j ^ 2) ^ (k' + 1) +
              2 * ((k' + 1 : ℕ) : ℝ) * x i ^ 2 * (∑ j : Fin m, x j ^ 2) ^ k')) =
            ((m : ℝ) + 2 * ((k' + 1 : ℕ) : ℝ)) * (∑ j : Fin m, x j ^ 2) ^ (k' + 1) := fun x ↦ by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          have h2 : ∑ i : Fin m, 2 * ((k' + 1 : ℕ) : ℝ) * x i ^ 2 * (∑ j : Fin m, x j ^ 2) ^ k' =
              2 * ((k' + 1 : ℕ) : ℝ) * ((∑ i : Fin m, x i ^ 2) * (∑ j : Fin m, x j ^ 2) ^ k') := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [h2, ← pow_succ']; ring
        simp_rw [hsum_fn]; exact integral_const_mul _ _
      rw [hcombine, integral_sum_sq_pow_pi_gaussianReal (k' + 1),
        Finset.prod_range_succ _ (k' + 1), mul_comm]

/-- Odd spherical moments under `orthogonalHaarProbMeasure m` vanish by negation invariance
(`-1 ∈ O(m)`). -/
private lemma integral_inner_pow_odd_orthogonalHaarProbMeasure {m : ℕ} (j₀ : Fin m)
    (v : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k + 1)
        ∂(orthogonalHaarProbMeasure m) = 0 := by
  let negOne : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff']; simp⟩
  have hcont : Continuous (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦
      ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k + 1)) :=
    ((continuous_orthogonalCol j₀).inner continuous_const).pow (2 * k + 1)
  have hinv : ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k + 1) ∂(orthogonalHaarProbMeasure m) =
      ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
        ⟪WithLp.toLp 2 (fun i ↦ (negOne * Q).val i j₀), v⟫ ^ (2 * k + 1)
          ∂(orthogonalHaarProbMeasure m) := by
    conv_lhs => rw [← map_mul_left_eq_self (orthogonalHaarProbMeasure m) negOne]
    exact integral_map (measurable_const_mul negOne).aemeasurable hcont.aestronglyMeasurable
  have hneg_pt : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      ⟪WithLp.toLp 2 (fun i ↦ (negOne * Q).val i j₀), v⟫ ^ (2 * k + 1) =
        -(⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k + 1)) := fun Q ↦ by
    have hcol_neg : WithLp.toLp 2 (fun i ↦ (negOne * Q).val i j₀) =
        -WithLp.toLp 2 (fun i ↦ Q.val i j₀) := by ext i; simp [negOne]
    rw [hcol_neg, inner_neg_left, (odd_two_mul_add_one k).neg_pow]
  simp_rw [hneg_pt, integral_neg] at hinv; linarith

/-- Double-factorial identity `(2 * k)! = 2 ^ k * k! * ∏ r ∈ Finset.range k, (2 * r + 1)` in `ℝ`. -/
private lemma factorial_two_mul_eq_pow_mul_factorial_mul_prod (k : ℕ) :
    ((2 * k).factorial : ℝ) =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul,
      Finset.prod_range_succ]
    push_cast; ring

/-- Even spherical moment identity under `orthogonalHaarProbMeasure m` via Gaussian Fubini and
Householder transitivity on unit vectors. -/
private lemma mul_integral_inner_pow_two_mul_orthogonalHaarProbMeasure {m : ℕ} (j₀ : Fin m)
    (v : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    (∏ r ∈ Finset.range k, ((m : ℝ) + 2 * (r : ℝ))) *
      (∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
        ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k) ∂(orthogonalHaarProbMeasure m)) =
      ‖v‖ ^ (2 * k) * ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1) := by
  let γ : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  let μO : Measure (Matrix.orthogonalGroup (Fin m) ℝ) := orthogonalHaarProbMeasure m
  by_cases hv0 : v = 0
  · subst hv0; cases k <;> simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u_v : EuclideanSpace ℝ (Fin m) := ‖v‖⁻¹ • v
  have huv_norm : ‖u_v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  let G : (Fin m → ℝ) × Matrix.orthogonalGroup (Fin m) ℝ → ℝ :=
    fun p ↦ (∑ i : Fin m, p.2.val i j₀ * p.1 i) ^ (2 * k)
  have hG_cont : Continuous G := by
    refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).pow (2 * k)
    have hQ : Continuous (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦ Q.val i j₀) :=
      (continuous_apply j₀).comp ((continuous_apply i).comp continuous_subtypeVal)
    exact (hQ.comp continuous_snd).mul ((continuous_apply i).comp continuous_fst)
  have hG_bound : ∀ p : (Fin m → ℝ) × Matrix.orthogonalGroup (Fin m) ℝ,
      |G p| ≤ (∑ i : Fin m, p.1 i ^ 2) ^ k := by
    rintro ⟨x, Q⟩
    have hcs : |∑ i : Fin m, Q.val i j₀ * x i| ≤ ‖WithLp.toLp 2 x‖ := by
      have hinner : ∑ i : Fin m, Q.val i j₀ * x i =
          ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), WithLp.toLp 2 x⟫ := by
        simp [PiLp.inner_apply, mul_comm]
      rw [hinner]
      have hQ_unit : ‖WithLp.toLp 2 (fun i ↦ Q.val i j₀)‖ = 1 :=
        norm_stiefelCol (orthogonalToStiefel le_rfl Q) j₀
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hQ_unit, one_mul])
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hcs (2 * k)
    have hnorm_sq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin m, x i ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) (WithLp.toLp 2 x)
    dsimp [G]; rw [abs_pow]
    exact hpow.trans_eq (by rw [pow_mul, hnorm_sq])
  have hG_int : Integrable G (γ.prod μO) :=
    ((integrable_sum_sq_pow_pi_gaussianReal (m := m) k).comp_fst μO).mono'
      hG_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hG_bound p)
  have h_inner_x : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      ∫ x : Fin m → ℝ, G (x, Q) ∂γ = ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1) := fun Q ↦ by
    let Qinv : Matrix.orthogonalGroup (Fin m) ℝ := Q⁻¹
    have hQinv_coe : Qinv.val = Q.valᵀ := rfl
    have hfun : ∀ x : Fin m → ℝ, G (x, Q) = (Qinv.val.mulVecLin x j₀) ^ (2 * k) := fun x ↦ by
      simp [G, hQinv_coe, Matrix.vecMul, dotProduct, mul_comm]
    simp_rw [hfun]
    have hchg : ∫ y : Fin m → ℝ, (y j₀) ^ (2 * k) ∂(γ.map Qinv.val.mulVecLin) =
        ∫ x : Fin m → ℝ, (Qinv.val.mulVecLin x j₀) ^ (2 * k) ∂γ :=
      integral_map (μ := γ) (f := fun y : Fin m → ℝ ↦ (y j₀) ^ (2 * k))
        Qinv.val.mulVecLin.continuous_on_pi.measurable.aemeasurable
        ((continuous_apply j₀).pow (2 * k)).aestronglyMeasurable
    rw [← hchg, map_mulVecLin_pi_gaussianReal Qinv]
    exact integral_coord_pow_two_mul_pi_gaussianReal j₀ k
  have h_inner_Q_unit : ∀ u : EuclideanSpace ℝ (Fin m), ‖u‖ = 1 →
      ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
        ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u⟫ ^ (2 * k) ∂μO =
      ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
        ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u_v⟫ ^ (2 * k) ∂μO := fun u hu ↦ by
    obtain ⟨R, hR⟩ := exists_orthogonal_mulVec_eq huv_norm hu
    have hpt : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ,
        ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u⟫ =
          ⟪WithLp.toLp 2 (fun i ↦ (R⁻¹ * Q).val i j₀), u_v⟫ := fun Q ↦ by
      have hu_eq : u = WithLp.toLp 2 (R.val *ᵥ u_v.ofLp) := by ext i; exact (congr_fun hR i).symm
      rw [hu_eq, PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      change ∑ i : Fin m, (R.val *ᵥ u_v.ofLp) i * Q.val i j₀ =
        ∑ r : Fin m, u_v.ofLp r * (R.valᵀ * Q.val) r j₀
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hpt]
    have hcont_uv : Continuous (fun Q : Matrix.orthogonalGroup (Fin m) ℝ ↦
        ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u_v⟫ ^ (2 * k)) :=
      ((continuous_orthogonalCol j₀).inner continuous_const).pow (2 * k)
    rw [← integral_map (measurable_const_mul R⁻¹).aemeasurable hcont_uv.aestronglyMeasurable,
      map_mul_left_eq_self μO R⁻¹]
  have h_inner_Q : ∀ x : Fin m → ℝ,
      ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ, G (x, Q) ∂μO =
        (∑ i : Fin m, x i ^ 2) ^ k *
          ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
            ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u_v⟫ ^ (2 * k) ∂μO := fun x ↦ by
    have hGx : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ,
        G (x, Q) = ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), WithLp.toLp 2 x⟫ ^ (2 * k) := fun Q ↦ by
      dsimp [G]; congr 1; simp [PiLp.inner_apply, mul_comm]
    simp_rw [hGx]
    by_cases hx0 : WithLp.toLp 2 x = (0 : EuclideanSpace ℝ (Fin m))
    · have hx_zero : ∀ i : Fin m, x i = 0 := fun i ↦ congr_fun (congr_arg WithLp.ofLp hx0) i
      cases k <;> simp [μO, hx0, hx_zero]
    · have hx_pos : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.mpr hx0
      let u_x : EuclideanSpace ℝ (Fin m) := ‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x
      have hux_norm : ‖u_x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hx_decomp : WithLp.toLp 2 x = ‖WithLp.toLp 2 x‖ • u_x := by
        simp [u_x, smul_smul, mul_inv_cancel₀ hx_pos.ne']
      have hnorm_sq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin m, x i ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          PiLp.norm_sq_eq_of_L2 (fun _ : Fin m ↦ ℝ) (WithLp.toLp 2 x)
      have hscale : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ,
          ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), WithLp.toLp 2 x⟫ ^ (2 * k) =
            (∑ i : Fin m, x i ^ 2) ^ k *
              ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u_x⟫ ^ (2 * k) := fun Q ↦ by
        conv_lhs => rw [hx_decomp]
        rw [inner_smul_right, mul_pow, pow_mul, hnorm_sq]
      simp_rw [hscale, integral_const_mul]
      rw [h_inner_Q_unit u_x hux_norm]
  have heq_fub :
      ∫ x : Fin m → ℝ, (∫ Q : Matrix.orthogonalGroup (Fin m) ℝ, G (x, Q) ∂μO) ∂γ =
      ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ, (∫ x : Fin m → ℝ, G (x, Q) ∂γ) ∂μO :=
    (integral_prod G hG_int).symm.trans (integral_prod_symm G hG_int)
  simp_rw [h_inner_Q, h_inner_x] at heq_fub
  rw [integral_mul_const, integral_sum_sq_pow_pi_gaussianReal k, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at heq_fub
  have hv_decomp : v = ‖v‖ • u_v := by simp [u_v, smul_smul, mul_inv_cancel₀ hv_pos.ne']
  have hv_pt : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k) =
        ‖v‖ ^ (2 * k) * ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u_v⟫ ^ (2 * k) := fun Q ↦ by
    conv_lhs => rw [hv_decomp]
    rw [inner_smul_right, mul_pow]
  have hv_int : ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k) ∂(orthogonalHaarProbMeasure m) =
      ‖v‖ ^ (2 * k) * ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
        ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u_v⟫ ^ (2 * k) ∂μO := by
    change ∫ Q, ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k) ∂μO = _
    simp_rw [hv_pt]; exact integral_const_mul _ _
  rw [hv_int]
  calc (∏ r ∈ Finset.range k, ((m : ℝ) + 2 * (r : ℝ))) *
        (‖v‖ ^ (2 * k) * ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
          ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u_v⟫ ^ (2 * k) ∂μO)
      = ‖v‖ ^ (2 * k) *
          ((∏ r ∈ Finset.range k, ((m : ℝ) + 2 * (r : ℝ))) *
            ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
              ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), u_v⟫ ^ (2 * k) ∂μO) := by ring
    _ = ‖v‖ ^ (2 * k) * ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1) := by rw [heq_fub]

/-- Even Taylor-term comparison for `orthogonalHaarProbMeasure m`. -/
private lemma integral_inner_pow_two_mul_div_factorial_le {m : ℕ} (hm : 1 ≤ m) (j₀ : Fin m)
    (v : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    (∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
        ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k) ∂(orthogonalHaarProbMeasure m)) /
      ((2 * k).factorial : ℝ) ≤
      (‖v‖ ^ 2 / (2 * (m : ℝ))) ^ k / (k.factorial : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hprod_ge : (m : ℝ) ^ k ≤ ∏ r ∈ Finset.range k, ((m : ℝ) + 2 * (r : ℝ)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
        (Finset.prod_nonneg fun r _ ↦ by positivity)
  have hprod_pos : 0 < ∏ r ∈ Finset.range k, ((m : ℝ) + 2 * (r : ℝ)) :=
    Finset.prod_pos fun r _ ↦ by positivity
  have hint_eq : ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ^ (2 * k) ∂(orthogonalHaarProbMeasure m) =
      (‖v‖ ^ (2 * k) * ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1)) /
        ∏ r ∈ Finset.range k, ((m : ℝ) + 2 * (r : ℝ)) := by
    rw [eq_div_iff hprod_pos.ne', mul_comm]
    exact mul_integral_inner_pow_two_mul_orthogonalHaarProbMeasure j₀ v k
  rw [hint_eq, factorial_two_mul_eq_pow_mul_factorial_mul_prod k]
  have hnum_le :
      (‖v‖ ^ (2 * k) * ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1)) /
        ∏ r ∈ Finset.range k, ((m : ℝ) + 2 * (r : ℝ)) ≤
      (‖v‖ ^ (2 * k) * ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1)) / (m : ℝ) ^ k :=
    div_le_div_of_nonneg_left
      (mul_nonneg (pow_nonneg (norm_nonneg v) _) (Finset.prod_nonneg fun r _ ↦ by positivity))
      (pow_pos hm_pos k) hprod_ge
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k * (k.factorial : ℝ) *
      ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1) :=
    mul_pos (mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k)))
      (Finset.prod_pos fun r _ ↦ by positivity)
  refine (div_le_div_of_nonneg_right hnum_le h2k_pos.le).trans_eq ?_
  rw [pow_mul ‖v‖ 2 k, div_pow, mul_pow]
  field_simp [(Finset.prod_pos fun r (_ : r ∈ Finset.range k) ↦
      by positivity : 0 < ∏ r ∈ Finset.range k, (2 * (r : ℝ) + 1)).ne',
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0),
    pow_ne_zero k (two_ne_zero : (2 : ℝ) ≠ 0), pow_ne_zero k hm_pos.ne']

/-- **Sub-Gaussian moment-generating function bound under `orthogonalHaarProbMeasure`**:
for every $m \ge 1$, column index $j_0 \in \{0, \dots, m - 1\}$, and Euclidean vector
$v \in \mathbb{R}^m$,
$$\int_{O(m)} \exp\langle Q_{:, j_0}, v \rangle \, d\mu_m(Q) \le
  \exp\!\left(\frac{\|v\|^2}{2 m}\right).$$ -/
theorem integral_exp_inner_orthogonalHaarProbMeasure_le {m : ℕ} (hm : 1 ≤ m) (j₀ : Fin m)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∫ Q : Matrix.orthogonalGroup (Fin m) ℝ,
      Real.exp ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫ ∂(orthogonalHaarProbMeasure m) ≤
      Real.exp (‖v‖ ^ 2 / (2 * (m : ℝ))) := by
  let μO : Measure (Matrix.orthogonalGroup (Fin m) ℝ) := orthogonalHaarProbMeasure m
  let X : Matrix.orthogonalGroup (Fin m) ℝ → ℝ :=
    fun Q ↦ ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫
  have hX_cont : Continuous X := (continuous_orthogonalCol j₀).inner continuous_const
  have hX_abs : ∀ Q : Matrix.orthogonalGroup (Fin m) ℝ, |X Q| ≤ ‖v‖ := fun Q ↦ by
    have hQ_unit : ‖WithLp.toLp 2 (fun i ↦ Q.val i j₀)‖ = 1 :=
      norm_stiefelCol (orthogonalToStiefel le_rfl Q) j₀
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hQ_unit, one_mul])
  let F : ℕ → Matrix.orthogonalGroup (Fin m) ℝ → ℝ := fun n Q ↦ X Q ^ n / (n.factorial : ℝ)
  have hF_abs : ∀ (n : ℕ) (Q : Matrix.orthogonalGroup (Fin m) ℝ),
      ‖F n Q‖ ≤ ‖v‖ ^ n / (n.factorial : ℝ) := fun n Q ↦ by
    rw [Real.norm_eq_abs]; dsimp [F]
    rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hX_abs Q) n)
      (Nat.cast_nonneg _)
  have hF_int : ∀ n : ℕ, Integrable (F n) μO := fun n ↦
    (integrable_const (‖v‖ ^ n / (n.factorial : ℝ))).mono'
      ((hX_cont.pow n).div_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall (hF_abs n))
  have h_exp_series : ∀ x : ℝ, HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
    intro x; rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have hF_norm_le : ∀ n : ℕ, ∫ Q, ‖F n Q‖ ∂μO ≤ ‖v‖ ^ n / (n.factorial : ℝ) := fun n ↦
    (integral_mono (hF_int n).norm (integrable_const _) (hF_abs n)).trans_eq
      (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul])
  have hF_sum_norm : Summable (fun n : ℕ ↦ ∫ Q, ‖F n Q‖ ∂μO) :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_norm_le (h_exp_series ‖v‖).summable
  have hhasSum_lhs : HasSum (fun n : ℕ ↦ ∫ Q, F n Q ∂μO) (∫ Q, Real.exp (X Q) ∂μO) := by
    have htsum_eq : ∀ Q, (∑' n : ℕ, F n Q) = Real.exp (X Q) := fun Q ↦ (h_exp_series (X Q)).tsum_eq
    simpa only [htsum_eq] using hasSum_integral_of_summable_integral_norm hF_int hF_sum_norm
  have hpair_lhs :
      HasSum (fun k : ℕ ↦ (∫ Q, F (2 * k) Q ∂μO) + (∫ Q, F (2 * k + 1) Q ∂μO))
        (∫ Q, Real.exp (X Q) ∂μO) := by
    rw [hasSum_iff_tendsto_nat_of_summable_norm]
    · have hmono : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩
      have hsum_eq : ∀ N : ℕ,
          (∑ n ∈ Finset.range (2 * N), ∫ Q, F n Q ∂μO) =
            ∑ k ∈ Finset.range N, ((∫ Q, F (2 * k) Q ∂μO) + (∫ Q, F (2 * k + 1) Q ∂μO)) := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
          rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]
      exact (hhasSum_lhs.tendsto_sum_nat.comp hmono).congr hsum_eq
    · have hnorm_sum := hF_sum_norm.of_norm_bounded fun n ↦ norm_integral_le_integral_norm (F n)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _) ?_
      exact (hnorm_sum.norm.comp_injective (fun a b (h : 2 * a = 2 * b) ↦ by omega)).add
        (hnorm_sum.norm.comp_injective (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega))
  have hodd_zero : ∀ k : ℕ, ∫ Q, F (2 * k + 1) Q ∂μO = 0 := fun k ↦ by
    dsimp [F, X]; rw [integral_div, integral_inner_pow_odd_orthogonalHaarProbMeasure j₀ v k,
      zero_div]
  have heven_lhs : HasSum (fun k : ℕ ↦ ∫ Q, F (2 * k) Q ∂μO) (∫ Q, Real.exp (X Q) ∂μO) := by
    simpa only [hodd_zero, add_zero] using hpair_lhs
  refine hasSum_le (fun k ↦ ?_) heven_lhs (h_exp_series (‖v‖ ^ 2 / (2 * (m : ℝ))))
  dsimp [F, X]; rw [integral_div]
  exact integral_inner_pow_two_mul_div_factorial_le hm j₀ v k

/-- **Two-sided sub-Gaussian spherical tail bound under `orthogonalHaarProbMeasure`**:
for $m \ge 1$, column index $j_0$, $R > 0$, $\tau > 0$, and $v \in \mathbb{R}^m$ with
$\|v\| \le R$,
$$\mu_m\bigl(\{Q \in O(m) \mid \tau < |\langle Q_{:, j_0}, v \rangle|\}\bigr)
  \le 2 \exp\!\left(-\frac{m \tau^2}{2 R^2}\right).$$ -/
theorem orthogonalHaarProbMeasure_abs_inner_gt_le {m : ℕ} (hm : 1 ≤ m) (j₀ : Fin m)
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ ≤ R) :
    (orthogonalHaarProbMeasure m).real
      { Q : Matrix.orthogonalGroup (Fin m) ℝ |
        τ < |⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫| } ≤
      2 * Real.exp (-((m : ℝ) * τ ^ 2) / (2 * R ^ 2)) := by
  let μO : Measure (Matrix.orthogonalGroup (Fin m) ℝ) := orthogonalHaarProbMeasure m
  let X : Matrix.orthogonalGroup (Fin m) ℝ → ℝ :=
    fun Q ↦ ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), v⟫
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  set t : ℝ := (m : ℝ) * τ / R ^ 2
  have ht_pos : 0 < t := by positivity
  have hone_side : ∀ (w : EuclideanSpace ℝ (Fin m)), ‖w‖ ≤ R →
      μO.real { Q | τ ≤ ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), w⟫ } ≤
        Real.exp (-((m : ℝ) * τ ^ 2) / (2 * R ^ 2)) := fun w hw ↦ by
    let Y : Matrix.orthogonalGroup (Fin m) ℝ → ℝ :=
      fun Q ↦ ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), w⟫
    have hY_cont : Continuous Y := (continuous_orthogonalCol j₀).inner continuous_const
    have hY_int : Integrable (fun Q ↦ Real.exp (t * Y Q)) μO := by
      refine (integrable_const (Real.exp (t * R))).mono'
        (Real.continuous_exp.comp (continuous_const.mul hY_cont)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun Q ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      have hQ_unit : ‖WithLp.toLp 2 (fun i ↦ Q.val i j₀)‖ = 1 :=
        norm_stiefelCol (orthogonalToStiefel le_rfl Q) j₀
      exact (le_abs_self _).trans <|
        (abs_real_inner_le_norm _ _).trans <| by rw [hQ_unit, one_mul]; exact hw
    have hchernoff := ProbabilityTheory.measure_ge_le_exp_mul_mgf
      (μ := μO) (X := Y) τ ht_pos.le hY_int
    have hmgf_le : mgf Y μO t ≤ Real.exp ((t * R) ^ 2 / (2 * (m : ℝ))) := by
      rw [mgf]
      have hsmul : ∀ Q, t * Y Q = ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), t • w⟫ := fun Q ↦ by
        simp [Y, inner_smul_right]
      simp_rw [hsmul]
      refine (integral_exp_inner_orthogonalHaarProbMeasure_le hm j₀ (t • w)).trans ?_
      rw [Real.exp_le_exp, norm_smul, Real.norm_of_nonneg ht_pos.le]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hw ht_pos.le) 2)
        (by positivity)
    refine hchernoff.trans ?_
    calc Real.exp (-t * τ) * mgf Y μO t
        ≤ Real.exp (-t * τ) * Real.exp ((t * R) ^ 2 / (2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hmgf_le (Real.exp_pos _).le
      _ = Real.exp (-t * τ + (t * R) ^ 2 / (2 * (m : ℝ))) := (Real.exp_add _ _).symm
      _ = Real.exp (-((m : ℝ) * τ ^ 2) / (2 * R ^ 2)) := by
          congr 1; dsimp [t]
          field_simp [pow_ne_zero 2 hR.ne', hm_pos.ne']; ring
  have hsub : { Q : Matrix.orthogonalGroup (Fin m) ℝ | τ < |X Q| } ⊆
      { Q | τ ≤ X Q } ∪ { Q | τ ≤ ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), -v⟫ } := by
    intro Q hQ
    simp only [Set.mem_ofPred_eq, lt_abs] at hQ
    rcases hQ with hpos | hneg
    · exact Or.inl hpos.le
    · right; simp only [Set.mem_ofPred_eq, inner_neg_right]; linarith
  calc μO.real { Q | τ < |X Q| }
      ≤ μO.real ({ Q | τ ≤ X Q } ∪ { Q | τ ≤ ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), -v⟫ }) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μO.real { Q | τ ≤ X Q } +
          μO.real { Q | τ ≤ ⟪WithLp.toLp 2 (fun i ↦ Q.val i j₀), -v⟫ } :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-((m : ℝ) * τ ^ 2) / (2 * R ^ 2)) +
          Real.exp (-((m : ℝ) * τ ^ 2) / (2 * R ^ 2)) :=
        add_le_add (hone_side v hv) (hone_side (-v) (by simpa using hv))
    _ = 2 * Real.exp (-((m : ℝ) * τ ^ 2) / (2 * R ^ 2)) := by ring

end SubGaussianOrthogonal

/-! ### 3. Conditional Stiefel Column Concentration -/

section ConditionalStiefel

private lemma sumSub_symm_lt {d k : ℕ} (hkd : k ≤ d) {i : Fin d} (hi : i.val < k) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkd))).symm i =
      Sum.inl ⟨i.val, hi⟩ := by
  rw [Equiv.symm_apply_eq]; ext; simp

private lemma sumSub_symm_ge {d k : ℕ} (hkd : k ≤ d) {i : Fin d} (hi : k ≤ i.val) :
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkd))).symm i =
      Sum.inr ⟨i.val - k, by omega⟩ := by
  rw [Equiv.symm_apply_eq]; ext; simp; omega

/-- Block-diagonal orthogonal embedding $O(d - k) \hookrightarrow O(d)$ for $k \le d$:
acts as the identity on coordinates $< k$ and as $S \in O(d - k)$ on coordinates $\ge k$. -/
def blockDiagOrthogonal {d k : ℕ} (hkd : k ≤ d)
    (S : Matrix.orthogonalGroup (Fin (d - k)) ℝ) : Matrix.orthogonalGroup (Fin d) ℝ :=
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkd))
  ⟨Matrix.reindex e e (Matrix.fromBlocks 1 0 0 S.val), by
    have hS : S.valᵀ * S.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (d - k)) ℝ).1 S.property
    rw [Matrix.mem_orthogonalGroup_iff', Matrix.reindex_apply, Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose, Matrix.transpose_one,
      Matrix.transpose_zero, Matrix.fromBlocks_multiply]
    simp [hS, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]⟩

theorem blockDiagOrthogonal_def {d k : ℕ} (hkd : k ≤ d)
    (S : Matrix.orthogonalGroup (Fin (d - k)) ℝ) (i j : Fin d) :
    (blockDiagOrthogonal hkd S).val i j =
      if hi : i.val < k then
        if i = j then 1 else 0
      else if hj : j.val < k then
        0
      else
        S.val ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkd))
  change Matrix.fromBlocks 1 0 0 S.val (e.symm i) (e.symm j) = _
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · rw [sumSub_symm_lt hkd hi, sumSub_symm_lt hkd hj]
    simp [hi, Matrix.one_apply, Fin.ext_iff]
  · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    rw [sumSub_symm_lt hkd hi, sumSub_symm_ge hkd (Nat.le_of_not_lt hj)]
    simp [hi, hij]
  · rw [sumSub_symm_ge hkd (Nat.le_of_not_lt hi), sumSub_symm_lt hkd hj]
    simp [hi, hj]
  · rw [sumSub_symm_ge hkd (Nat.le_of_not_lt hi), sumSub_symm_ge hkd (Nat.le_of_not_lt hj)]
    simp [hi, hj]

/-- Continuity of `blockDiagOrthogonal hkd`. -/
@[fun_prop]
theorem continuous_blockDiagOrthogonal {d k : ℕ} (hkd : k ≤ d) :
    Continuous (blockDiagOrthogonal hkd) := by
  refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
  have hfn : (fun S : Matrix.orthogonalGroup (Fin (d - k)) ℝ ↦
      (blockDiagOrthogonal hkd S).val i j) =
      fun S ↦ if hi : i.val < k then (if i = j then 1 else 0)
        else if hj : j.val < k then 0
        else S.val ⟨i.val - k, by omega⟩ ⟨j.val - k, by omega⟩ :=
    funext fun S ↦ blockDiagOrthogonal_def hkd S i j
  change Continuous (fun S : Matrix.orthogonalGroup (Fin (d - k)) ℝ ↦
    (blockDiagOrthogonal hkd S).val i j)
  rw [hfn]
  by_cases hi : i.val < k
  · simp only [hi, ↓reduceDIte]; exact continuous_const
  · by_cases hj : j.val < k
    · simp only [hi, hj, ↓reduceDIte]; exact continuous_const
    · simp only [hi, hj, ↓reduceDIte]
      let i' : Fin (d - k) := ⟨i.val - k, by omega⟩
      let j' : Fin (d - k) := ⟨j.val - k, by omega⟩
      exact (continuous_apply j').comp ((continuous_apply i').comp continuous_subtypeVal)

/-- Measurability of `blockDiagOrthogonal hkd`. -/
@[fun_prop]
theorem measurable_blockDiagOrthogonal {d k : ℕ} (hkd : k ≤ d) :
    Measurable (blockDiagOrthogonal hkd) :=
  (continuous_blockDiagOrthogonal hkd).measurable

/-- Right multiplication by `blockDiagOrthogonal hkd S` fixes every column `< k`. -/
private lemma mul_blockDiagOrthogonal_col_lt {d k : ℕ} (hkd : k ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Matrix.orthogonalGroup (Fin (d - k)) ℝ)
    {j : Fin d} (hj : j.val < k) (i : Fin d) :
    (Q * blockDiagOrthogonal hkd S).val i j = Q.val i j := by
  change (Q.val * (blockDiagOrthogonal hkd S).val) i j = Q.val i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [blockDiagOrthogonal_def, hj]
  · intro r _ hrj
    by_cases hr : r.val < k <;> simp [blockDiagOrthogonal_def, hr, hj, hrj]
  · intro hj_mem; exact False.elim (hj_mem (Finset.mem_univ j))

/-- Right multiplication by `blockDiagOrthogonal hkd S` mixes the remaining `d - k` columns on
column index `j ≥ k`. -/
private lemma mul_blockDiagOrthogonal_col_ge {d k : ℕ} (hkd : k ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Matrix.orthogonalGroup (Fin (d - k)) ℝ)
    {j : Fin d} (hj : k ≤ j.val) (i : Fin d) :
    (Q * blockDiagOrthogonal hkd S).val i j =
      ∑ r : Fin (d - k),
        Q.val i ⟨k + r.val, by omega⟩ * S.val r ⟨j.val - k, by omega⟩ := by
  change (Q.val * (blockDiagOrthogonal hkd S).val) i j = _
  rw [Matrix.mul_apply]
  let emb : Fin (d - k) ↪ Fin d :=
    ⟨fun r ↦ ⟨k + r.val, by omega⟩, fun r₁ r₂ hr ↦ by
      simp only [Fin.mk.injEq] at hr; ext; omega⟩
  have hsum_emb :
      (∑ r : Fin (d - k), Q.val i ⟨k + r.val, by omega⟩ * S.val r ⟨j.val - k, by omega⟩) =
        ∑ x ∈ Finset.univ.map emb, Q.val i x * (blockDiagOrthogonal hkd S).val x j := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr_val : (emb r).val = k + r.val := rfl
    have hr_not_lt : ¬ (emb r).val < k := by omega
    have hj_not_lt : ¬ j.val < k := Nat.not_lt_of_ge hj
    have hsub : (⟨(emb r).val - k, by omega⟩ : Fin (d - k)) = r := by
      ext; change (k + r.val) - k = r.val; omega
    simp only [blockDiagOrthogonal_def, hr_not_lt, hj_not_lt, ↓reduceDIte, hsub]
    rfl
  rw [hsum_emb]; symm
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx_not ↦ ?_
  by_cases hx : x.val < k
  · have hxj : x ≠ j := fun e ↦ Nat.not_lt_of_ge hj (e ▸ hx)
    simp [blockDiagOrthogonal_def, hx, hxj]
  · exfalso; apply hx_not; rw [Finset.mem_map]
    refine ⟨⟨x.val - k, by omega⟩, Finset.mem_univ _, ?_⟩
    ext; change k + (x.val - k) = x.val; omega

/-- **Conditional Stiefel Column Concentration**:
for $T \le d$, column index $j \in \{0, \dots, T - 1\}$, $k \le j$, $R > 0$, $\tau > 0$, and any
measurable vector map $w : (\mathrm{Fin}\,k \to \mathbb{R}^d) \to \mathbb{R}^d$ uniformly bounded
by $\|w(\cdot)\| \le R$, the uniform Stiefel measure satisfies
$$\nu_{d, T}\!\left(\left\{U \in \mathrm{St}(d, T) \;\middle|\;
  \tau < \bigl|\langle u_j, w(u_0, \dots, u_{k-1}) \rangle\bigr|\right\}\right)
  \le 2 \exp\!\left(-\frac{(d - k) \tau^2}{2 R^2}\right).$$ -/
theorem stiefelUniformMeasure_abs_inner_col_gt_le {d T : ℕ} (hTd : T ≤ d) {k : ℕ}
    (j : Fin T) (hkj : k ≤ j.val) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    {w : (Fin k → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hw_meas : Measurable w) (hw_norm : ∀ cols, ‖w cols‖ ≤ R) :
    (stiefelUniformMeasure d T hTd).real
      { U : Stiefel d T |
        τ < |⟪stiefelCol U j,
          w (fun i : Fin k ↦
            stiefelCol U ⟨i.val, lt_of_lt_of_le i.isLt (hkj.trans j.isLt.le)⟩)⟫| } ≤
      2 * Real.exp (-((d - k : ℕ) : ℝ) * τ ^ 2 / (2 * R ^ 2)) := by
  have hkd : k ≤ d := hkj.trans (j.isLt.le.trans hTd)
  have hm1 : 1 ≤ d - k := by omega
  let A : Set (Stiefel d T) :=
    { U : Stiefel d T |
      τ < |⟪stiefelCol U j,
        w (fun i : Fin k ↦ stiefelCol U ⟨i.val, lt_of_lt_of_le i.isLt (hkj.trans j.isLt.le)⟩)⟫| }
  have hA_meas : MeasurableSet A := by
    have hcols : Measurable (fun U : Stiefel d T ↦
        fun i : Fin k ↦ stiefelCol U ⟨i.val, lt_of_lt_of_le i.isLt (hkj.trans j.isLt.le)⟩) :=
      Measurable.of_eval fun i ↦ measurable_stiefelCol _
    exact measurableSet_lt measurable_const <|
      continuous_abs.measurable.comp <|
        Continuous.measurable2 continuous_inner (measurable_stiefelCol j) (hw_meas.comp hcols)
  let B : Set (Matrix.orthogonalGroup (Fin d) ℝ) := orthogonalToStiefel hTd ⁻¹' A
  have hB_meas : MeasurableSet B := (measurable_orthogonalToStiefel hTd) hA_meas
  have hmap_eq : (stiefelUniformMeasure d T hTd) A = (orthogonalHaarProbMeasure d) B := by
    rw [stiefelUniformMeasure_def, Measure.map_apply (measurable_orthogonalToStiefel hTd) hA_meas]
  let E : Set (Matrix.orthogonalGroup (Fin d) ℝ × Matrix.orthogonalGroup (Fin (d - k)) ℝ) :=
    { p | p.1 * blockDiagOrthogonal hkd p.2 ∈ B }
  have hE_meas : MeasurableSet E :=
    (measurable_fst.mul ((measurable_blockDiagOrthogonal hkd).comp measurable_snd)) hB_meas
  have hprod_S : ((orthogonalHaarProbMeasure d).prod (orthogonalHaarProbMeasure (d - k))) E =
      (orthogonalHaarProbMeasure d) B := by
    rw [← Measure.prod_swap (μ := orthogonalHaarProbMeasure (d - k))
      (ν := orthogonalHaarProbMeasure d),
      Measure.map_apply measurable_swap hE_meas, Measure.prod_apply (measurable_swap hE_meas)]
    have hconst_S : ∀ S : Matrix.orthogonalGroup (Fin (d - k)) ℝ,
        (orthogonalHaarProbMeasure d) (Prod.mk S ⁻¹' (Prod.swap ⁻¹' E)) =
          (orthogonalHaarProbMeasure d) B := fun S ↦ by
      have hpre : Prod.mk S ⁻¹' (Prod.swap ⁻¹' E) =
          (· * blockDiagOrthogonal hkd S) ⁻¹' B := rfl
      rw [hpre, ← Measure.map_apply (measurable_mul_const _) hB_meas,
        map_mul_right_eq_self (orthogonalHaarProbMeasure d) (blockDiagOrthogonal hkd S)]
    simp_rw [hconst_S]; rw [lintegral_const, measure_univ, mul_one]
  let j_sub : Fin (d - k) := ⟨j.val - k, by omega⟩
  let v_of : Matrix.orthogonalGroup (Fin d) ℝ → EuclideanSpace ℝ (Fin (d - k)) := fun Q ↦
    let UQ := orthogonalToStiefel hTd Q
    let wQ := w (fun i : Fin k ↦
      stiefelCol UQ ⟨i.val, lt_of_lt_of_le i.isLt (hkj.trans j.isLt.le)⟩)
    WithLp.toLp 2 (fun r : Fin (d - k) ↦
      ⟪WithLp.toLp 2 (fun a : Fin d ↦ Q.val a ⟨k + r.val, by omega⟩), wQ⟫)
  have hslice_eq : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
      Prod.mk Q ⁻¹' E =
        { S : Matrix.orthogonalGroup (Fin (d - k)) ℝ |
          τ < |⟪WithLp.toLp 2 (fun r ↦ S.val r j_sub), v_of Q⟫| } := fun Q ↦ by
    ext S
    simp only [E, B, A, mem_preimage, Set.mem_ofPred_eq]
    have hcols_eq : (fun i : Fin k ↦
        stiefelCol (orthogonalToStiefel hTd (Q * blockDiagOrthogonal hkd S))
          ⟨i.val, lt_of_lt_of_le i.isLt (hkj.trans j.isLt.le)⟩) =
        (fun i : Fin k ↦
          stiefelCol (orthogonalToStiefel hTd Q)
            ⟨i.val, lt_of_lt_of_le i.isLt (hkj.trans j.isLt.le)⟩) := by
      funext i; ext a
      simp only [stiefelCol_apply, orthogonalToStiefel_apply]
      exact mul_blockDiagOrthogonal_col_lt hkd Q S (by simp [Fin.castLE]) a
    rw [hcols_eq]
    set wQ := w (fun i : Fin k ↦
      stiefelCol (orthogonalToStiefel hTd Q)
        ⟨i.val, lt_of_lt_of_le i.isLt (hkj.trans j.isLt.le)⟩)
    have hinner_eq :
        ⟪stiefelCol (orthogonalToStiefel hTd (Q * blockDiagOrthogonal hkd S)) j, wQ⟫ =
          ⟪WithLp.toLp 2 (fun r ↦ S.val r j_sub), v_of Q⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, stiefelCol_apply, orthogonalToStiefel_apply]
      have hcol_j : ∀ a : Fin d,
          (Q * blockDiagOrthogonal hkd S).val a (Fin.castLE hTd j) =
            ∑ r : Fin (d - k), Q.val a ⟨k + r.val, by omega⟩ * S.val r j_sub := fun a ↦
        mul_blockDiagOrthogonal_col_ge hkd Q S (by simp [Fin.castLE, hkj]) a
      simp_rw [hcol_j, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change ∑ a : Fin d, wQ.ofLp a * (Q.val a ⟨k + r.val, by omega⟩ * S.val r j_sub) =
        ⟪WithLp.toLp 2 (fun a : Fin d ↦ Q.val a ⟨k + r.val, by omega⟩), wQ⟫ * S.val r j_sub
      rw [PiLp.inner_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [hinner_eq]
  have hv_norm : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ, ‖v_of Q‖ ≤ R := fun Q ↦ by
    let U_tail : Stiefel d (d - k) :=
      Stiefel.mkOfTransposeMulSelf (U := Matrix.of fun a r ↦ Q.val a ⟨k + r.val, by omega⟩) <| by
        have hQ : Q.valᵀ * Q.val = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 Q.property
        ext r₁ r₂
        have hr := congr_fun (congr_fun hQ ⟨k + r₁.val, by omega⟩) ⟨k + r₂.val, by omega⟩
        have hinj : (⟨k + r₁.val, by omega⟩ : Fin d) = ⟨k + r₂.val, by omega⟩ ↔ r₁ = r₂ := by
          simp [Fin.ext_iff]
        simpa [Matrix.mul_apply, Matrix.one_apply, hinj] using hr
    exact (norm_stiefelTransposeVec_le U_tail _).trans (hw_norm _)
  have hslice_le : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
      (orthogonalHaarProbMeasure (d - k)) (Prod.mk Q ⁻¹' E) ≤
        ENNReal.ofReal (2 * Real.exp (-((d - k : ℕ) : ℝ) * τ ^ 2 / (2 * R ^ 2))) := fun Q ↦ by
    rw [hslice_eq Q, show -((d - k : ℕ) : ℝ) * τ ^ 2 / (2 * R ^ 2) =
      -(((d - k : ℕ) : ℝ) * τ ^ 2) / (2 * R ^ 2) by ring,
      ← ENNReal.ofReal_toReal (measure_ne_top (orthogonalHaarProbMeasure (d - k)) _)]
    exact ENNReal.ofReal_le_ofReal
      (orthogonalHaarProbMeasure_abs_inner_gt_le hm1 j_sub hR hτ (hv_norm Q))
  have hB_le : (orthogonalHaarProbMeasure d) B ≤
      ENNReal.ofReal (2 * Real.exp (-((d - k : ℕ) : ℝ) * τ ^ 2 / (2 * R ^ 2))) := by
    rw [← hprod_S, Measure.prod_apply hE_meas]
    exact (lintegral_mono hslice_le).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  rw [Measure.real, hmap_eq]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hB_le

end ConditionalStiefel

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Stiefel 2 1` (`d = 2, T = 1`): `stiefelUniformMeasure 2 1` is a
probability measure whose columns all have unit Euclidean norm and satisfy the sub-Gaussian
spherical cap concentration bound against the unit vector $e_0 \in \mathbb{R}^2$. -/
theorem exists_stiefel_one_exact_sign_witness :
    ∃ (ν : Measure (Stiefel 2 1)) (v : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure ν ∧
      ‖v‖ = 1 ∧
      (∀ U : Stiefel 2 1, ‖stiefelCol U 0‖ = 1) ∧
      ∀ τ : ℝ, 0 < τ →
        ν.real { U : Stiefel 2 1 | τ < |⟪stiefelCol U 0, v⟫| } ≤
          2 * Real.exp (-((2 : ℝ) * τ ^ 2) / 2) := by
  have h12 : 1 ≤ 2 := by decide
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have hv_norm : ‖v‖ = 1 := by
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) v
    have h1 : ∑ i : Fin 2, ‖(Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) i‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_two]; simp
    rw [h1] at hsq
    nlinarith [norm_nonneg v]
  refine ⟨stiefelUniformMeasure 2 1 h12, v, inferInstance, hv_norm,
    fun U ↦ norm_stiefelCol U 0, fun τ hτ ↦ ?_⟩
  simpa using stiefelUniformMeasure_abs_inner_col_gt_le h12 (k := 0) (0 : Fin 1) (Nat.zero_le _)
    zero_lt_one hτ (w := fun _ ↦ v) measurable_const (fun _ ↦ hv_norm.le)

/-- Sharpness witness for the positive remaining codimension / adaptedness hypothesis `k ≤ j.val`:
at `d = T = k = 1` and `j = 0` (`k = 1 > j.val = 0`), conditioning on the already-revealed column
`u_0` via the unit-norm measurable map `w(u_0) = (max 1 ‖u_0‖)⁻¹ • u_0` yields
`|⟪u_0, w(u_0)⟫| = 1 > 1 / 2` with probability `1` under `stiefelUniformMeasure 1 1`. -/
theorem exists_stiefel_zero_codim_violation :
    ∃ (w : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)),
      Measurable w ∧
      (∀ cols, ‖w cols‖ ≤ 1) ∧
      (stiefelUniformMeasure 1 1 le_rfl).real
        { U : Stiefel 1 1 | (1 / 2 : ℝ) < |⟪stiefelCol U 0, w (fun _ ↦ stiefelCol U 0)⟫| } = 1 := by
  let w_clamp : (Fin 1 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun cols ↦ (max 1 ‖cols 0‖)⁻¹ • cols 0
  have hw_clamp_cont : Continuous w_clamp := by
    have hc0 : Continuous (fun cols : Fin 1 → EuclideanSpace ℝ (Fin 1) ↦ cols 0) :=
      continuous_apply 0
    exact ((continuous_const.max hc0.norm).inv₀ fun _ ↦ by positivity).smul hc0
  have hw_clamp_norm : ∀ cols : Fin 1 → EuclideanSpace ℝ (Fin 1), ‖w_clamp cols‖ ≤ 1 :=
    fun cols ↦ by
      dsimp [w_clamp]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),
        inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right 1 ‖cols 0‖
  refine ⟨w_clamp, hw_clamp_cont.measurable, hw_clamp_norm, ?_⟩
  have hevent_univ :
      { U : Stiefel 1 1 |
        (1 / 2 : ℝ) < |⟪stiefelCol U 0, w_clamp (fun _ ↦ stiefelCol U 0)⟫| } = Set.univ := by
    ext U
    simp only [Set.mem_ofPred_eq, mem_univ, iff_true, w_clamp, norm_stiefelCol, max_self,
      inv_one, one_smul, inner_stiefelCol]
    norm_num
  rw [hevent_univ, probReal_univ]

end Witnesses

end

end Matrix
