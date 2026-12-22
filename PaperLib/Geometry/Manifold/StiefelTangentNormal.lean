/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Analysis.Normed.BestApproximation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Topology.Order.LocalExtr
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Complex Stiefel Manifold: Tangent Space, Normal Cone, and Thin SVD Procrustes

Geometry and variational analysis on the complex semi-unitary Stiefel set
$\mathrm{St}(m, n; \mathbb{C}) = \{U \in \mathbb{C}^{m \times n} \mid U^H U = I_n\}$ equipped with
the Frobenius inner product $\langle A, B \rangle_{\mathbb{C}} = \mathrm{tr}(A^H B)$:

* **Constraint set & topology**: `Matrix.semiUnitarySet`, Frobenius norm identity
  `Matrix.frobenius_norm_sq_of_mem_semiUnitarySet`, closedness, compactness, nonemptiness
  iff $|n| \le |m|$, real-to-complex embedding bridge from `Matrix.stiefelMatrixSet`, and
  left-multiplication / conjugate-transpose Frobenius norm bounds.
* **Tangent space & normal cone**: `Matrix.semiUnitaryTangentSpace`,
  `Matrix.semiUnitaryNormalCone`, orthogonality characterization
  `Matrix.mem_semiUnitaryNormalCone_iff_inner_eq_zero`, Lagrange-multiplier characterization
  `Matrix.mem_semiUnitaryNormalCone_iff_exists_isHermitian`
  ($N = U\Lambda$ with $\Lambda^H = \Lambda$), first-order optimality condition
  `Matrix.neg_grad_mem_semiUnitaryNormalCone_of_isLocalMinOn` via the matrix exponential curve
  $t \mapsto \exp(t S) U$, and graph closedness `Matrix.semiUnitaryNormalCone_closed_graph`.
* **Complex thin SVD & orthogonal Procrustes**: `Matrix.frobenius_dist_sq_eq_of_semiUnitarySet`,
  `Matrix.exists_complex_thinSVD_of_card_le`, Von Neumann trace bound
  `Matrix.re_trace_conjTranspose_mul_le_sum_of_thinSVD`, and metric projection attainment
  `Matrix.mul_conjTranspose_mem_metricProjSet_semiUnitarySet`.

## Main declarations

* `Matrix.semiUnitarySet`, `Matrix.semiUnitarySet_def`, `Matrix.mem_semiUnitarySet_iff`,
  `Matrix.frobenius_norm_sq_of_mem_semiUnitarySet`, `Matrix.isClosed_semiUnitarySet`,
  `Matrix.isCompact_semiUnitarySet`, `Matrix.semiUnitarySet_nonempty_iff`,
  `Matrix.ofReal_mem_semiUnitarySet_iff_mem_stiefelMatrixSet`,
  `Matrix.conjTranspose_mul_self_mul`, `Matrix.mul_mem_semiUnitarySet`,
  `Matrix.norm_mul_eq_of_mem_semiUnitarySet`, `Matrix.norm_conjTranspose_mul_le`.
* `Matrix.semiUnitaryTangentSpace`, `Matrix.semiUnitaryTangentSpace_def`,
  `Matrix.mem_semiUnitaryTangentSpace_iff`, `Matrix.semiUnitaryNormalCone`,
  `Matrix.semiUnitaryNormalCone_def`, `Matrix.mem_semiUnitaryNormalCone_iff`,
  `Matrix.mem_semiUnitaryNormalCone_iff_inner_eq_zero`,
  `Matrix.eq_mul_conjTranspose_mul_of_mem_semiUnitaryNormalCone`,
  `Matrix.mem_semiUnitaryNormalCone_iff_exists_isHermitian`,
  `Matrix.neg_grad_mem_semiUnitaryNormalCone_of_isLocalMinOn`,
  `Matrix.semiUnitaryNormalCone_closed_graph`.
* `Matrix.frobenius_dist_sq_eq_of_semiUnitarySet`,
  `Matrix.exists_complex_thinSVD_of_card_le`,
  `Matrix.re_trace_conjTranspose_mul_le_sum_of_thinSVD`,
  `Matrix.le_re_trace_conjTranspose_mul_of_thinSVD`,
  `Matrix.mul_conjTranspose_mem_metricProjSet_semiUnitarySet`.

## References

* Zhenting Luan, Defeng Sun, Haoning Wang, Liping Zhang, *Efficient Online Prediction for
  High-Dimensional Time Series via Joint Tensor Tucker Decomposition*, arXiv:2403.18320 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix.Norms.Frobenius
open Filter Topology WithLp

namespace Matrix

/-! ### 1. Complex semi-unitary Stiefel set -/

section SemiUnitarySet

/-- The complex semi-unitary Stiefel set $\{U \in \mathbb{C}^{m \times n} \mid U^H U = I_n\}$. -/
@[expose] def semiUnitarySet (m n : Type*) [Fintype m] [DecidableEq n] : Set (Matrix m n ℂ) :=
  {U : Matrix m n ℂ | Uᴴ * U = 1}

/-- Definitional expansion of `Matrix.semiUnitarySet`. -/
theorem semiUnitarySet_def (m n : Type*) [Fintype m] [DecidableEq n] :
    semiUnitarySet m n = {U : Matrix m n ℂ | Uᴴ * U = 1} := rfl

/-- Membership criterion for `Matrix.semiUnitarySet`. -/
@[simp, grind =]
theorem mem_semiUnitarySet_iff {m n : Type*} [Fintype m] [DecidableEq n] {U : Matrix m n ℂ} :
    U ∈ semiUnitarySet m n ↔ Uᴴ * U = 1 := Iff.rfl

/-- Real-to-complex embedding bridge: `Q.map Complex.ofReal ∈ semiUnitarySet m n` iff
`Q ∈ stiefelMatrixSet m n`. -/
theorem ofReal_mem_semiUnitarySet_iff_mem_stiefelMatrixSet {m n : Type*} [Fintype m]
    [DecidableEq n] (Q : Matrix m n ℝ) :
    Q.map Complex.ofReal ∈ semiUnitarySet m n ↔ Q ∈ stiefelMatrixSet m n := by
  rw [mem_semiUnitarySet_iff, mem_stiefelMatrixSet_iff, isOrthonormalCols_iff]
  have hmap : (Q.map Complex.ofReal)ᴴ * Q.map Complex.ofReal = (Qᵀ * Q).map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [hmap]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congr_fun (congr_fun h i) j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.one_apply_eq] using h0
    · simpa [Matrix.one_apply_ne hij] using h0
  · ext i j
    have h0 := congr_fun (congr_fun h i) j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.one_apply_eq] using h0
    · simpa [Matrix.one_apply_ne hij] using h0

/-- Left multiplication by `U ∈ semiUnitarySet m n` preserves the Gram product `Rᴴ * R`. -/
theorem conjTranspose_mul_self_mul {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℂ} (hU : U ∈ semiUnitarySet m n) (R : Matrix n p ℂ) :
    (U * R)ᴴ * (U * R) = Rᴴ * R := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ,
    mem_semiUnitarySet_iff.mp hU, Matrix.one_mul]

/-- `Matrix.semiUnitarySet` is closed under matrix multiplication. -/
theorem mul_mem_semiUnitarySet {m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [DecidableEq p] {U : Matrix m n ℂ} {R : Matrix n p ℂ}
    (hU : U ∈ semiUnitarySet m n) (hR : R ∈ semiUnitarySet n p) :
    U * R ∈ semiUnitarySet m p := by
  rw [mem_semiUnitarySet_iff, conjTranspose_mul_self_mul hU R, mem_semiUnitarySet_iff.mp hR]

private lemma frobenius_norm_sq_eq_re_trace_conjTranspose_mul {m n : Type*} [Fintype m]
    [Fintype n] (A : Matrix m n ℂ) : ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  have h : ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  exact congrArg RCLike.re h

/-- Under the Frobenius norm, every matrix in `Matrix.semiUnitarySet` has squared norm `|n|`. -/
theorem frobenius_norm_sq_of_mem_semiUnitarySet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U : Matrix m n ℂ} (hU : U ∈ semiUnitarySet m n) :
    ‖U‖ ^ 2 = Fintype.card n := by
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul, mem_semiUnitarySet_iff.mp hU,
    Matrix.trace_one]
  simp

/-- Left multiplication by `U ∈ semiUnitarySet m n` preserves the Frobenius norm. -/
theorem norm_mul_eq_of_mem_semiUnitarySet {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {U : Matrix m n ℂ} (hU : U ∈ semiUnitarySet m n) (B : Matrix n p ℂ) :
    ‖U * B‖ = ‖B‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul,
    frobenius_norm_sq_eq_re_trace_conjTranspose_mul, conjTranspose_mul_self_mul hU B]

/-- Left multiplication by `Uᴴ` for `U ∈ semiUnitarySet m n` is nonexpansive in Frobenius norm. -/
theorem norm_conjTranspose_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] {U : Matrix m n ℂ} (hU : U ∈ semiUnitarySet m n) (A : Matrix m p ℂ) :
    ‖Uᴴ * A‖ ≤ ‖A‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let P : Matrix m m ℂ := 1 - U * Uᴴ
  have hP_proj : Pᴴ * P = P := by
    have hP_herm : Pᴴ = P := by
      simp [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    rw [hP_herm]
    calc (1 - U * Uᴴ) * (1 - U * Uᴴ)
        = 1 - U * Uᴴ - U * Uᴴ + U * (Uᴴ * U) * Uᴴ := by
            simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
            abel
      _ = 1 - U * Uᴴ := by
            rw [mem_semiUnitarySet_iff.mp hU, Matrix.mul_one]
            abel
  have hpyth : ‖A‖ ^ 2 = ‖Uᴴ * A‖ ^ 2 + ‖P * A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul,
      frobenius_norm_sq_eq_re_trace_conjTranspose_mul,
      frobenius_norm_sq_eq_re_trace_conjTranspose_mul]
    have h1 : (Uᴴ * A)ᴴ * (Uᴴ * A) = Aᴴ * (U * Uᴴ) * A := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have h2 : (P * A)ᴴ * (P * A) = Aᴴ * P * A := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hP_proj,
        ← Matrix.mul_assoc]
    rw [h1, h2, ← map_add, ← Matrix.trace_add]
    congr 2
    simp [P, Matrix.mul_sub, Matrix.sub_mul]
  linarith [sq_nonneg ‖P * A‖]

/-- `Matrix.semiUnitarySet` is closed. -/
theorem isClosed_semiUnitarySet (m n : Type*) [Fintype m] [Finite n] [DecidableEq n] :
    IsClosed (semiUnitarySet m n) := by
  have : Fintype n := Fintype.ofFinite n
  rw [show semiUnitarySet m n = (fun U : Matrix m n ℂ ↦ Uᴴ * U) ⁻¹' {1} by ext U; simp]
  exact isClosed_singleton.preimage (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)

/-- `Matrix.semiUnitarySet` is compact. -/
theorem isCompact_semiUnitarySet (m n : Type*) [Fintype m] [Finite n] [DecidableEq n] :
    IsCompact (semiUnitarySet m n) := by
  have : Fintype n := Fintype.ofFinite n
  refine (isCompact_closedBall (0 : Matrix m n ℂ) (Real.sqrt (Fintype.card n))).of_isClosed_subset
    (isClosed_semiUnitarySet m n) fun U hU ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, ← Real.sqrt_sq (norm_nonneg U),
    frobenius_norm_sq_of_mem_semiUnitarySet hU]

/-- `Matrix.semiUnitarySet` is nonempty if and only if `|n| ≤ |m|`. -/
theorem semiUnitarySet_nonempty_iff (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    (semiUnitarySet m n).Nonempty ↔ Fintype.card n ≤ Fintype.card m := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · have hrank1 : (Uᴴ * U).rank = Fintype.card n := by
      rw [mem_semiUnitarySet_iff.mp hU, Matrix.rank_one, Fintype.card_eq_nat_card]
    exact hrank1 ▸ (Matrix.rank_mul_le_right Uᴴ U).trans U.rank_le_card_height
  · obtain ⟨Q, hQ⟩ := (stiefelMatrixSet_nonempty_iff m n).mpr hcard
    exact ⟨Q.map Complex.ofReal,
      (ofReal_mem_semiUnitarySet_iff_mem_stiefelMatrixSet Q).mpr hQ⟩

end SemiUnitarySet

/-! ### 2. Tangent space and normal cone of the complex Stiefel manifold -/

section TangentNormal

/-- Tangent space to the complex Stiefel manifold at $U$:
$T_U \mathrm{St}(m, n; \mathbb{C}) = \{V \in \mathbb{C}^{m \times n} \mid U^H V + V^H U = 0\}$. -/
@[expose] def semiUnitaryTangentSpace {m n : Type*} [Fintype m] (U : Matrix m n ℂ) :
    Set (Matrix m n ℂ) :=
  {V : Matrix m n ℂ | Uᴴ * V + Vᴴ * U = 0}

/-- Definitional expansion of `Matrix.semiUnitaryTangentSpace`. -/
theorem semiUnitaryTangentSpace_def {m n : Type*} [Fintype m] (U : Matrix m n ℂ) :
    semiUnitaryTangentSpace U = {V : Matrix m n ℂ | Uᴴ * V + Vᴴ * U = 0} := rfl

/-- Membership criterion for `Matrix.semiUnitaryTangentSpace`. -/
@[simp, grind =]
theorem mem_semiUnitaryTangentSpace_iff {m n : Type*} [Fintype m] {U V : Matrix m n ℂ} :
    V ∈ semiUnitaryTangentSpace U ↔ Uᴴ * V + Vᴴ * U = 0 := Iff.rfl

/-- The zero matrix lies in `Matrix.semiUnitaryTangentSpace U`. -/
theorem zero_mem_semiUnitaryTangentSpace {m n : Type*} [Fintype m] (U : Matrix m n ℂ) :
    (0 : Matrix m n ℂ) ∈ semiUnitaryTangentSpace U := by
  simp

/-- `Matrix.semiUnitaryTangentSpace U` is closed under negation. -/
theorem neg_mem_semiUnitaryTangentSpace {m n : Type*} [Fintype m] {U V : Matrix m n ℂ}
    (hV : V ∈ semiUnitaryTangentSpace U) : -V ∈ semiUnitaryTangentSpace U := by
  rw [mem_semiUnitaryTangentSpace_iff] at hV ⊢
  calc Uᴴ * (-V) + (-V)ᴴ * U = -(Uᴴ * V + Vᴴ * U) := by
        simp [Matrix.conjTranspose_neg, neg_add_rev, add_comm]
    _ = 0 := by rw [hV, neg_zero]

/-- Regular normal cone to `Matrix.semiUnitarySet m n` at $U$:
$N_{\mathrm{St}(m,n;\mathbb{C})}(U) =
\{N \in \mathbb{C}^{m \times n} \mid U \in \mathrm{St}(m, n; \mathbb{C}) \text{ and }
\forall V \in T_U\mathrm{St}(m,n;\mathbb{C}), \mathrm{Re}\langle N, V\rangle \le 0\}$. -/
@[expose] def semiUnitaryNormalCone {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) : Set (Matrix m n ℂ) :=
  {N : Matrix m n ℂ | U ∈ semiUnitarySet m n ∧
    ∀ V ∈ semiUnitaryTangentSpace U, RCLike.re ⟪N, V⟫_ℂ ≤ 0}

/-- Definitional expansion of `Matrix.semiUnitaryNormalCone`. -/
theorem semiUnitaryNormalCone_def {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) :
    semiUnitaryNormalCone U = {N : Matrix m n ℂ | U ∈ semiUnitarySet m n ∧
      ∀ V ∈ semiUnitaryTangentSpace U, RCLike.re ⟪N, V⟫_ℂ ≤ 0} := rfl

/-- Membership criterion for `Matrix.semiUnitaryNormalCone`. -/
theorem mem_semiUnitaryNormalCone_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U N : Matrix m n ℂ} :
    N ∈ semiUnitaryNormalCone U ↔
      U ∈ semiUnitarySet m n ∧ ∀ V ∈ semiUnitaryTangentSpace U, RCLike.re ⟪N, V⟫_ℂ ≤ 0 := Iff.rfl

/-- Since `Matrix.semiUnitaryTangentSpace U` is symmetric, the normal cone inequality holds iff
the real Frobenius inner product vanishes on the entire tangent space. -/
theorem mem_semiUnitaryNormalCone_iff_inner_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U N : Matrix m n ℂ} :
    N ∈ semiUnitaryNormalCone U ↔
      U ∈ semiUnitarySet m n ∧ ∀ V ∈ semiUnitaryTangentSpace U, RCLike.re ⟪N, V⟫_ℂ = 0 := by
  refine ⟨fun ⟨hU, hle⟩ ↦ ⟨hU, fun V hV ↦ le_antisymm (hle V hV) ?_⟩,
    fun ⟨hU, heq⟩ ↦ ⟨hU, fun V hV ↦ le_of_eq (heq V hV)⟩⟩
  have hneg := hle (-V) (neg_mem_semiUnitaryTangentSpace hV)
  rw [inner_neg_right, map_neg, neg_nonpos] at hneg
  exact hneg

private lemma re_inner_eq_real_inner {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : RCLike.re ⟪A, B⟫_ℂ = ⟪A, B⟫_ℝ := by
  rw [frobenius_inner_def, frobenius_inner_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  rfl

private lemma re_inner_euclidean_eq_real_inner {m : Type*} [Fintype m]
    (x y : EuclideanSpace ℂ m) : RCLike.re ⟪x, y⟫_ℂ = ⟪x, y⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, map_sum]
  rfl

private lemma skew_stiefel_lift_skew {m n : Type*} [Fintype m] [Fintype n]
    (U V : Matrix m n ℂ) (hV : V ∈ semiUnitaryTangentSpace U) :
    let S : Matrix m m ℂ := V * Uᴴ - U * Vᴴ - U * (Uᴴ * V) * Uᴴ
    Sᴴ = -S := by
  intro S
  have hVU : Vᴴ * U = -(Uᴴ * V) :=
    eq_neg_of_add_eq_zero_right (mem_semiUnitaryTangentSpace_iff.mp hV)
  simp only [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hVU, Matrix.mul_neg, Matrix.neg_mul,
    sub_neg_eq_add]
  abel

private lemma skew_stiefel_lift_mul_self {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℂ} (hU : U ∈ semiUnitarySet m n) {V : Matrix m n ℂ}
    (hV : V ∈ semiUnitaryTangentSpace U) :
    (V * Uᴴ - U * Vᴴ - U * (Uᴴ * V) * Uᴴ) * U = V := by
  have hUU : Uᴴ * U = 1 := mem_semiUnitarySet_iff.mp hU
  have htan : Uᴴ * V + Vᴴ * U = 0 := mem_semiUnitaryTangentSpace_iff.mp hV
  calc (V * Uᴴ - U * Vᴴ - U * (Uᴴ * V) * Uᴴ) * U
      = V * (Uᴴ * U) - U * (Vᴴ * U) - U * (Uᴴ * V) * (Uᴴ * U) := by
          simp [Matrix.sub_mul, Matrix.mul_assoc]
    _ = V - U * (Uᴴ * V + Vᴴ * U) := by
          rw [hUU, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add]
          abel
    _ = V := by rw [htan, Matrix.mul_zero, sub_zero]

/-- Every normal vector $N \in N_{\mathrm{St}(m,n;\mathbb{C})}(U)$ satisfies $N = U (U^H N)$
with $U^H N$ Hermitian. -/
theorem eq_mul_conjTranspose_mul_of_mem_semiUnitaryNormalCone {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {U N : Matrix m n ℂ} (hN : N ∈ semiUnitaryNormalCone U) :
    N = U * (Uᴴ * N) ∧ (Uᴴ * N)ᴴ = Uᴴ * N := by
  obtain ⟨hU, horth⟩ := mem_semiUnitaryNormalCone_iff_inner_eq_zero.mp hN
  have hUU : Uᴴ * U = 1 := mem_semiUnitarySet_iff.mp hU
  have hskew_orth : ∀ Ω : Matrix n n ℂ, Ωᴴ = -Ω → RCLike.re ⟪Uᴴ * N, Ω⟫_ℂ = 0 := by
    intro Ω hΩ
    have hUΩ : U * Ω ∈ semiUnitaryTangentSpace U := by
      rw [mem_semiUnitaryTangentSpace_iff, Matrix.conjTranspose_mul, hΩ, ← Matrix.mul_assoc,
        Matrix.mul_assoc _ Uᴴ U, hUU, Matrix.mul_one, Matrix.one_mul, add_neg_cancel]
    have h0 := horth (U * Ω) hUΩ
    rw [frobenius_inner_eq_trace_conjTranspose_mul, ← Matrix.mul_assoc,
      ← Matrix.conjTranspose_conjTranspose U, ← Matrix.conjTranspose_mul,
      ← frobenius_inner_eq_trace_conjTranspose_mul] at h0
    exact h0
  let Ω₀ : Matrix n n ℂ := Uᴴ * N - (Uᴴ * N)ᴴ
  have hΩ₀_skew : Ω₀ᴴ = -Ω₀ := by
    simp [Ω₀, Matrix.conjTranspose_sub, neg_sub]
  have h1 : RCLike.re ⟪Uᴴ * N, Ω₀⟫_ℂ = 0 := hskew_orth Ω₀ hΩ₀_skew
  have h2 : RCLike.re ⟪(Uᴴ * N)ᴴ, Ω₀⟫_ℂ = 0 := by
    have htr : ((Uᴴ * N)ᴴᴴ * Ω₀).trace = star (Ω₀ᴴ * (Uᴴ * N)ᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul Ω₀ᴴ (Uᴴ * N)ᴴ,
        Matrix.conjTranspose_conjTranspose Ω₀]
    have hre_star : RCLike.re (star (Ω₀ᴴ * (Uᴴ * N)ᴴ).trace) =
        RCLike.re (Ω₀ᴴ * (Uᴴ * N)ᴴ).trace := Complex.conj_re _
    rw [frobenius_inner_eq_trace_conjTranspose_mul, htr, hre_star,
      Matrix.trace_mul_comm Ω₀ᴴ (Uᴴ * N)ᴴ, hΩ₀_skew, Matrix.mul_neg,
      Matrix.trace_neg, map_neg, neg_eq_zero, ← frobenius_inner_eq_trace_conjTranspose_mul]
    exact h1
  have hΩ₀_norm : ‖Ω₀‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← re_inner_eq_real_inner]
    simp only [Ω₀, inner_sub_left, map_sub, h1, h2, sub_zero]
  have hΩ₀_zero : Ω₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hΩ₀_norm)
  have hherm : (Uᴴ * N)ᴴ = Uᴴ * N := (sub_eq_zero.mp hΩ₀_zero).symm
  let V₀ : Matrix m n ℂ := N - U * (Uᴴ * N)
  have hUV₀ : Uᴴ * V₀ = 0 := by
    simp [V₀, Matrix.mul_sub, ← Matrix.mul_assoc, hUU]
  have hV₀_tan : V₀ ∈ semiUnitaryTangentSpace U := by
    rw [mem_semiUnitaryTangentSpace_iff, hUV₀, zero_add]
    have hV₀U : (Uᴴ * V₀)ᴴ = 0 := by rw [hUV₀, Matrix.conjTranspose_zero]
    simpa [Matrix.conjTranspose_mul] using hV₀U
  have hNV₀ : RCLike.re ⟪N, V₀⟫_ℂ = 0 := horth V₀ hV₀_tan
  have hUUV₀ : RCLike.re ⟪U * (Uᴴ * N), V₀⟫_ℂ = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      hUV₀, Matrix.mul_zero, Matrix.trace_zero, map_zero]
  have hV₀_norm : ‖V₀‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← re_inner_eq_real_inner]
    simp only [V₀, inner_sub_left, map_sub, hNV₀, hUUV₀, sub_zero]
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hV₀_norm)), hherm⟩

/-- Lagrange-multiplier characterization of the Stiefel normal cone:
$N \in N_{\mathrm{St}(m,n;\mathbb{C})}(U)$ iff $U^H U = I_n$ and $N = U\Lambda$ for some
Hermitian $\Lambda \in \mathbb{C}^{n \times n}$. -/
theorem mem_semiUnitaryNormalCone_iff_exists_isHermitian {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {U N : Matrix m n ℂ} :
    N ∈ semiUnitaryNormalCone U ↔
      U ∈ semiUnitarySet m n ∧ ∃ Λ : Matrix n n ℂ, Λᴴ = Λ ∧ N = U * Λ := by
  refine ⟨fun hN ↦ ⟨hN.1, Uᴴ * N, (eq_mul_conjTranspose_mul_of_mem_semiUnitaryNormalCone hN).2,
    (eq_mul_conjTranspose_mul_of_mem_semiUnitaryNormalCone hN).1⟩,
    fun ⟨hU, Λ, hΛ, hN⟩ ↦ mem_semiUnitaryNormalCone_iff_inner_eq_zero.mpr ⟨hU, fun V hV ↦ ?_⟩⟩
  have hUV : Vᴴ * U = -(Uᴴ * V) :=
    eq_neg_of_add_eq_zero_right (mem_semiUnitaryTangentSpace_iff.mp hV)
  have htr : ((U * Λ)ᴴ * V).trace = (Λ * (Uᴴ * V)).trace := by
    rw [Matrix.conjTranspose_mul, hΛ, Matrix.mul_assoc]
  have hconj : star (Λ * (Uᴴ * V)).trace = -(Λ * (Uᴴ * V)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hΛ,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hUV,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
  rw [hN, frobenius_inner_eq_trace_conjTranspose_mul, htr]
  have hre := congrArg RCLike.re hconj
  change (starRingEnd ℂ (Λ * (Uᴴ * V)).trace).re = (-(Λ * (Uᴴ * V)).trace).re at hre
  rw [Complex.conj_re, Complex.neg_re] at hre
  change (Λ * (Uᴴ * V)).trace.re = 0
  linarith

/-- First-order necessary optimality condition on `Matrix.semiUnitarySet`:
if $U \in \mathrm{St}(m, n; \mathbb{C})$ is a local minimizer of $\phi$ on
$\mathrm{St}(m, n; \mathbb{C})$ with real Frobenius gradient $G$, then
$-G \in N_{\mathrm{St}(m, n; \mathbb{C})}(U)$. -/
theorem neg_grad_mem_semiUnitaryNormalCone_of_isLocalMinOn {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {ϕ : Matrix m n ℂ → ℝ} {U G : Matrix m n ℂ}
    {f' : Matrix m n ℂ →L[ℝ] ℝ} (hU : U ∈ semiUnitarySet m n)
    (hderiv : HasFDerivAt ϕ f' U) (hgrad : ∀ V : Matrix m n ℂ, f' V = RCLike.re ⟪G, V⟫_ℂ)
    (hmin : IsLocalMinOn ϕ (semiUnitarySet m n) U) :
    -G ∈ semiUnitaryNormalCone U := by
  classical
  refine mem_semiUnitaryNormalCone_iff.mpr ⟨hU, fun V hV ↦ ?_⟩
  let S : Matrix m m ℂ := V * Uᴴ - U * Vᴴ - U * (Uᴴ * V) * Uᴴ
  have hS_skew : Sᴴ = -S := skew_stiefel_lift_skew U V hV
  have hSU : S * U = V := skew_stiefel_lift_mul_self hU hV
  let expM (M : Matrix m m ℂ) : Matrix m m ℂ :=
    @NormedSpace.exp (Matrix m m ℂ) _
      Matrix.frobeniusNormedRing.toUniformSpace.toTopologicalSpace _ M
  let γ : ℝ → Matrix m n ℂ := fun t ↦ expM (t • S) * U
  have hγ_mem : ∀ t : ℝ, γ t ∈ semiUnitarySet m n := fun t ↦ by
    have htS : t • S ∈ skewAdjoint (Matrix m m ℂ) := by
      rw [skewAdjoint.mem_iff, star_eq_conjTranspose, Matrix.conjTranspose_smul,
        star_trivial, hS_skew, smul_neg]
    have hunit := Unitary.mem_iff.mp (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint htS)
    have hunit1 : (expM (t • S))ᴴ * expM (t • S) = 1 := by
      have h1 := hunit.1
      rw [star_eq_conjTranspose] at h1
      exact h1
    dsimp only [γ]
    rw [mem_semiUnitarySet_iff, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (expM (t • S))ᴴ, hunit1, Matrix.one_mul,
      mem_semiUnitarySet_iff.mp hU]
  have hγ0 : γ 0 = U := by
    simp [γ, expM]
  have hexp_deriv := hasDerivAt_exp_smul_const (𝕂 := ℝ) S (0 : ℝ)
  let mulU : Matrix m m ℂ →L[ℝ] Matrix m n ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M * U
        map_add' := fun _ _ ↦ Matrix.add_mul _ _ U
        map_smul' := fun c M ↦ Matrix.smul_mul c M U }
      (∑ i : m, ∑ k : m, ‖Matrix.single i k (1 : ℂ) * U‖)
      (fun M ↦ by
        have hM : M = ∑ i : m, ∑ k : m, M i k • Matrix.single i k (1 : ℂ) := by
          ext a b
          simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
        have hMU : M * U = ∑ i : m, ∑ k : m, M i k • (Matrix.single i k (1 : ℂ) * U) := by
          conv_lhs => rw [hM]
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ Matrix.smul_mul (M i k) (Matrix.single i k (1 : ℂ)) U
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [hMU, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, mul_comm ‖Matrix.single i k (1 : ℂ) * U‖]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq, ← Complex.normSq_eq_norm_sq]
        exact (Finset.single_le_sum (fun b _ ↦ Complex.normSq_nonneg (M i b))
          (Finset.mem_univ k)).trans (Finset.single_le_sum
            (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg (M a b))
            (Finset.mem_univ i)))
  have hcomp := mulU.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hexp_deriv
  have hV_eq : mulU (NormedSpace.exp ((0 : ℝ) • S) * S) = V := by
    change (NormedSpace.exp ((0 : ℝ) • S) * S) * U = V
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, hSU]
  have hcomp_γ : HasDerivAt γ V 0 := hV_eq ▸ hcomp
  have hϕγ_deriv : HasDerivAt (ϕ ∘ γ) (f' V) 0 := by
    rw [← hγ0] at hderiv
    exact hderiv.comp_hasDerivAt 0 hcomp_γ
  have hϕγ_min : IsLocalMin (ϕ ∘ γ) 0 := by
    rw [← hγ0] at hmin
    exact hmin.comp_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hcomp_γ.continuousAt
        (Eventually.of_forall hγ_mem))
  have hzero : f' V = 0 := hϕγ_min.hasDerivAt_eq_zero hϕγ_deriv
  rw [hgrad V] at hzero
  rw [inner_neg_left, map_neg, hzero, neg_zero]

/-- Closed-graph property of `Matrix.semiUnitaryNormalCone` along any nontrivial filter. -/
theorem semiUnitaryNormalCone_closed_graph {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {α : Type*} {l : Filter α} [NeBot l] {U N : α → Matrix m n ℂ} {U_star N_star : Matrix m n ℂ}
    (hU_lim : Tendsto U l (𝓝 U_star)) (hN_lim : Tendsto N l (𝓝 N_star))
    (hmem : ∀ᶠ k in l, N k ∈ semiUnitaryNormalCone (U k)) :
    N_star ∈ semiUnitaryNormalCone U_star := by
  have hU_star : U_star ∈ semiUnitarySet m n :=
    (isClosed_semiUnitarySet m n).mem_of_tendsto hU_lim (hmem.mono fun _ hk ↦ hk.1)
  refine mem_semiUnitaryNormalCone_iff.mpr ⟨hU_star, fun V hV ↦ ?_⟩
  let S : Matrix m m ℂ := V * U_starᴴ - U_star * Vᴴ - U_star * (U_starᴴ * V) * U_starᴴ
  have hS_skew : Sᴴ = -S := skew_stiefel_lift_skew U_star V hV
  have hSU : S * U_star = V := skew_stiefel_lift_mul_self hU_star hV
  have hVk_tan : ∀ k : α, S * U k ∈ semiUnitaryTangentSpace (U k) := fun k ↦ by
    rw [mem_semiUnitaryTangentSpace_iff, Matrix.conjTranspose_mul, hS_skew]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
  have hle_ev : ∀ᶠ k in l, RCLike.re ⟪N k, S * U k⟫_ℂ ≤ 0 :=
    hmem.mono fun k hk ↦ hk.2 (S * U k) (hVk_tan k)
  have hlim : Tendsto (fun k ↦ RCLike.re ⟪N k, S * U k⟫_ℂ) l (𝓝 (RCLike.re ⟪N_star, V⟫_ℂ)) := by
    have hSU_lim : Tendsto (fun k ↦ S * U k) l (𝓝 (S * U_star)) :=
      (continuous_const.matrix_mul continuous_id).continuousAt.tendsto.comp hU_lim
    rw [← hSU]
    exact RCLike.continuous_re.continuousAt.tendsto.comp (hN_lim.inner hSU_lim)
  exact le_of_tendsto hlim hle_ev

end TangentNormal

/-! ### 3. Complex thin SVD and orthogonal Procrustes on `semiUnitarySet` -/

section ComplexProcrustes

/-- Frobenius-norm-to-trace reduction on `Matrix.semiUnitarySet`:
$\|A - B\|_F^2 = \|A\|_F^2 - 2\,\mathrm{Re}\,\mathrm{tr}(B^H A) + |n|$ for
$B \in \mathrm{St}(m,n;\mathbb{C})$. -/
theorem frobenius_dist_sq_eq_of_semiUnitarySet {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {B : Matrix m n ℂ} (hB : B ∈ semiUnitarySet m n) :
    ‖A - B‖ ^ 2 = ‖A‖ ^ 2 - 2 * RCLike.re (Bᴴ * A).trace + Fintype.card n := by
  rw [norm_sub_sq_real, real_inner_comm B A, ← re_inner_eq_real_inner,
    frobenius_inner_eq_trace_conjTranspose_mul, frobenius_norm_sq_of_mem_semiUnitarySet hB]

private lemma norm_col_eq_one_of_mem_semiUnitarySet {m r : Type*} [Fintype m] [DecidableEq r]
    {U : Matrix m r ℂ} (hU : U ∈ semiUnitarySet m r) (k : r) :
    ‖(toLp 2 (U.col k) : EuclideanSpace ℂ m)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, ← real_inner_self_eq_norm_sq, ← re_inner_euclidean_eq_real_inner]
  have hkk : (Uᴴ * U) k k = 1 := by rw [mem_semiUnitarySet_iff.mp hU, Matrix.one_apply_eq]
  have hinner : ⟪(toLp 2 (U.col k) : EuclideanSpace ℂ m),
      (toLp 2 (U.col k) : EuclideanSpace ℂ m)⟫_ℂ = (Uᴴ * U) k k := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, Matrix.col_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hinner, hkk]
  exact Complex.one_re

private lemma norm_toLp_mulVec_of_mem_semiUnitarySet {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {B : Matrix m n ℂ} (hB : B ∈ semiUnitarySet m n) (v : n → ℂ) :
    ‖(toLp 2 (B *ᵥ v) : EuclideanSpace ℂ m)‖ = ‖(toLp 2 v : EuclideanSpace ℂ n)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← re_inner_euclidean_eq_real_inner, ← re_inner_euclidean_eq_real_inner]
  have hc : ⟪(toLp 2 (B *ᵥ v) : EuclideanSpace ℂ m),
      (toLp 2 (B *ᵥ v) : EuclideanSpace ℂ m)⟫_ℂ =
      ⟪(toLp 2 v : EuclideanSpace ℂ n), (toLp 2 v : EuclideanSpace ℂ n)⟫_ℂ := by
    have h1 : ⟪(toLp 2 (B *ᵥ v) : EuclideanSpace ℂ m),
        (toLp 2 (B *ᵥ v) : EuclideanSpace ℂ m)⟫_ℂ =
        ∑ j₁ : n, ∑ j₂ : n, starRingEnd ℂ (v j₁) * v j₂ * (Bᴴ * B) j₁ j₂ := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, Matrix.mulVec, dotProduct, map_sum,
        map_mul, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        change B _ _ * v _ * (starRingEnd ℂ (B _ _) * starRingEnd ℂ (v _)) =
          starRingEnd ℂ (v _) * v _ * (starRingEnd ℂ (B _ _) * B _ _)
        ring
    have h2 : ⟪(toLp 2 v : EuclideanSpace ℂ n), (toLp 2 v : EuclideanSpace ℂ n)⟫_ℂ =
        ∑ j : n, starRingEnd ℂ (v j) * v j := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, h2, mem_semiUnitarySet_iff.mp hB]
    simp [Matrix.one_apply]
  exact congrArg RCLike.re hc

private lemma mul_conjTranspose_mem_semiUnitarySet {m n r : Type*} [Fintype m] [Fintype r]
    [DecidableEq n] [DecidableEq r] {U : Matrix m r ℂ} {V : Matrix n r ℂ}
    (hU : U ∈ semiUnitarySet m r) (hVVh : V * Vᴴ = 1) : U * Vᴴ ∈ semiUnitarySet m n := by
  rw [mem_semiUnitarySet_iff, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, mem_semiUnitarySet_iff.mp hU, Matrix.one_mul, hVVh]

private lemma re_trace_conjTranspose_mul_of_thinSVD {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq r] {A B : Matrix m n ℂ} {U : Matrix m r ℂ} {V : Matrix n r ℂ}
    {σ : r → ℝ} (hA : A = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ) :
    RCLike.re (Bᴴ * A).trace =
      ∑ k : r, σ k * RCLike.re ⟪(toLp 2 (B *ᵥ V.col k) : EuclideanSpace ℂ m),
        (toLp 2 (U.col k) : EuclideanSpace ℂ m)⟫_ℂ := by
  have htr : (Bᴴ * A).trace =
      ∑ k : r, (σ k : ℂ) * ⟪(toLp 2 (B *ᵥ V.col k) : EuclideanSpace ℂ m),
        (toLp 2 (U.col k) : EuclideanSpace ℂ m)⟫_ℂ := by
    rw [hA, ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_assoc Bᴴ,
      Matrix.trace_mul_comm (Bᴴ * U * diagonal (fun k ↦ (σ k : ℂ))) Vᴴ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    calc ∑ j : n, star (V j k) *
          ∑ x : r, (∑ i : m, star (B i j) * U i x) * diagonal (fun l ↦ (σ l : ℂ)) x k
        = ∑ j : n, star (V j k) * ((∑ i : m, star (B i j) * U i k) * (σ k : ℂ)) :=
          Finset.sum_congr rfl fun j _ ↦ congrArg (star (V j k) * ·) (by
            simpa [Matrix.mul_apply] using
              show ((Bᴴ * U) * diagonal (fun l ↦ (σ l : ℂ))) j k =
                  (∑ i : m, star (B i j) * U i k) * (σ k : ℂ) by
                rw [Matrix.mul_diagonal]; simp [Matrix.mul_apply])
      _ = ∑ i : m, (σ k : ℂ) * (U.col k i * star ((B *ᵥ V.col k) i)) := by
          simp_rw [Matrix.mulVec, dotProduct, Matrix.col_apply, star_sum, star_mul',
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [htr, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (Complex.ofReal (σ k) * _).re = _
  rw [Complex.re_ofReal_mul]
  rfl

/-- Complex Von Neumann trace upper bound along a thin SVD:
$\mathrm{Re}\,\mathrm{tr}(B^H A) \le \sum_k \sigma_k$ for every
$B \in \mathrm{St}(m, n; \mathbb{C})$. -/
theorem re_trace_conjTranspose_mul_le_sum_of_thinSVD {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {A B : Matrix m n ℂ} {U : Matrix m r ℂ}
    {V : Matrix n r ℂ} {σ : r → ℝ} (hU : U ∈ semiUnitarySet m r) (hV : V ∈ semiUnitarySet n r)
    (hσ : ∀ k, 0 ≤ σ k) (hA : A = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ)
    (hB : B ∈ semiUnitarySet m n) :
    RCLike.re (Bᴴ * A).trace ≤ ∑ k : r, σ k := by
  rw [re_trace_conjTranspose_mul_of_thinSVD hA]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hσ k) ?_
  rw [re_inner_euclidean_eq_real_inner]
  exact (real_inner_le_norm _ _).trans_eq (by
    rw [norm_toLp_mulVec_of_mem_semiUnitarySet hB (V.col k),
      norm_col_eq_one_of_mem_semiUnitarySet hV, norm_col_eq_one_of_mem_semiUnitarySet hU, mul_one])

/-- Complex Von Neumann trace lower bound along a thin SVD:
$-\sum_k \sigma_k \le \mathrm{Re}\,\mathrm{tr}(B^H A)$ for every
$B \in \mathrm{St}(m, n; \mathbb{C})$. -/
theorem le_re_trace_conjTranspose_mul_of_thinSVD {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {A B : Matrix m n ℂ} {U : Matrix m r ℂ}
    {V : Matrix n r ℂ} {σ : r → ℝ} (hU : U ∈ semiUnitarySet m r) (hV : V ∈ semiUnitarySet n r)
    (hσ : ∀ k, 0 ≤ σ k) (hA : A = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ)
    (hB : B ∈ semiUnitarySet m n) :
    -(∑ k : r, σ k) ≤ RCLike.re (Bᴴ * A).trace := by
  have hnegA : -A = (-U) * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ := by
    rw [hA, Matrix.neg_mul, Matrix.neg_mul]
  have hnegU : -U ∈ semiUnitarySet m r := by
    rw [mem_semiUnitarySet_iff, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, mem_semiUnitarySet_iff.mp hU]
  have h := re_trace_conjTranspose_mul_le_sum_of_thinSVD hnegU hV hσ hnegA hB
  rw [Matrix.mul_neg, Matrix.trace_neg, map_neg, neg_le] at h
  exact h

private lemma frobenius_dist_sq_sub_mul_conjTranspose_eq {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {A B : Matrix m n ℂ} {U : Matrix m r ℂ}
    {V : Matrix n r ℂ} {σ : r → ℝ} (hU : U ∈ semiUnitarySet m r) (hV : V ∈ semiUnitarySet n r)
    (hVVh : V * Vᴴ = 1) (hA : A = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ)
    (hB : B ∈ semiUnitarySet m n) :
    ‖A - B‖ ^ 2 - ‖A - U * Vᴴ‖ ^ 2 =
      ∑ k : r, σ k * ‖(toLp 2 (B *ᵥ V.col k) : EuclideanSpace ℂ m) -
        (toLp 2 (U.col k) : EuclideanSpace ℂ m)‖ ^ 2 := by
  have htrUV : RCLike.re ((U * Vᴴ)ᴴ * A).trace = ∑ k : r, σ k := by
    have hprod : (U * Vᴴ)ᴴ * A = V * diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, mem_semiUnitarySet_iff.mp hU,
        Matrix.one_mul, Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm (V * diagonal (fun k ↦ (σ k : ℂ))) Vᴴ,
      ← Matrix.mul_assoc Vᴴ, mem_semiUnitarySet_iff.mp hV, Matrix.one_mul,
      Matrix.trace_diagonal, map_sum]
    simp
  rw [frobenius_dist_sq_eq_of_semiUnitarySet A hB,
    frobenius_dist_sq_eq_of_semiUnitarySet A (mul_conjTranspose_mem_semiUnitarySet hU hVVh),
    htrUV, re_trace_conjTranspose_mul_of_thinSVD hA]
  have hrhs : ∑ k : r, σ k * ‖(toLp 2 (B *ᵥ V.col k) : EuclideanSpace ℂ m) -
      (toLp 2 (U.col k) : EuclideanSpace ℂ m)‖ ^ 2 =
      2 * (∑ k : r, σ k) - 2 * ∑ k : r, σ k *
        RCLike.re ⟪(toLp 2 (B *ᵥ V.col k) : EuclideanSpace ℂ m),
          (toLp 2 (U.col k) : EuclideanSpace ℂ m)⟫_ℂ := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_sub_sq_real, ← re_inner_euclidean_eq_real_inner,
      norm_toLp_mulVec_of_mem_semiUnitarySet hB (V.col k),
      norm_col_eq_one_of_mem_semiUnitarySet hV, norm_col_eq_one_of_mem_semiUnitarySet hU]
    ring
  linarith

/-- Complex thin-SVD orthogonal Procrustes optimality: if
$A = U\,\mathrm{diag}(\sigma)\,V^H$ with $U \in \mathrm{St}(m, r; \mathbb{C})$,
$V \in \mathrm{St}(n, r; \mathbb{C})$, $V V^H = I_n$, and $\sigma \ge 0$, then
$U V^H \in P_{\mathrm{St}(m, n; \mathbb{C})}(A)$. -/
theorem mul_conjTranspose_mem_metricProjSet_semiUnitarySet {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq n] [DecidableEq r] {A : Matrix m n ℂ} {U : Matrix m r ℂ}
    {V : Matrix n r ℂ} {σ : r → ℝ} (hU : U ∈ semiUnitarySet m r) (hV : V ∈ semiUnitarySet n r)
    (hVVh : V * Vᴴ = 1) (hσ : ∀ k, 0 ≤ σ k)
    (hA : A = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ) :
    U * Vᴴ ∈ NormedSpace.metricProjSet (semiUnitarySet m n) A := by
  have hUV := mul_conjTranspose_mem_semiUnitarySet hU hVVh
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨U * Vᴴ, hUV⟩]
  refine ⟨hUV, fun B hB ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp (by
    rw [frobenius_dist_sq_sub_mul_conjTranspose_eq hU hV hVVh hA hB]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hσ k) (sq_nonneg _)))

/-- Existence of a complex thin SVD $A = U\,\mathrm{diag}(\sigma)\,V^H$ with
$U \in \mathrm{St}(m, |n|; \mathbb{C})$, $V \in \mathrm{St}(n, |n|; \mathbb{C})$,
$V V^H = I_n$, and $\sigma_k = \sigma_k(A) \ge 0$ whenever $|n| \le |m|$. -/
theorem exists_complex_thinSVD_of_card_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n ≤ Fintype.card m) (A : Matrix m n ℂ) :
    ∃ (U : Matrix m (Fin (Fintype.card n)) ℂ) (V : Matrix n (Fin (Fintype.card n)) ℂ),
      U ∈ semiUnitarySet m (Fin (Fintype.card n)) ∧
        V ∈ semiUnitarySet n (Fin (Fintype.card n)) ∧ V * Vᴴ = 1 ∧
        A = U * Matrix.diagonal (fun k : Fin (Fintype.card n) ↦
          (A.toEuclideanLin.singularValues k : ℂ)) * Vᴴ := by
  let T := A.toEuclideanLin
  let σ : Fin (Fintype.card n) → ℝ := fun k ↦ T.singularValues k
  let v := T.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)
  obtain ⟨w₀, hw₀⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let w := w₀.reindex (finCongr finrank_euclideanSpace)
  let emb : Fin (Fintype.card n) ↪ Fin (Fintype.card m) :=
    ⟨fun k ↦ ⟨k.val, lt_of_lt_of_le k.isLt hcard⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let U : Matrix m (Fin (Fintype.card n)) ℂ := Matrix.of fun i k ↦ (w (emb k)).ofLp i
  let V : Matrix n (Fin (Fintype.card n)) ℂ := Matrix.of fun j k ↦ (v k).ofLp j
  have hU_orth : U ∈ semiUnitarySet m (Fin (Fintype.card n)) :=
    mem_semiUnitarySet_iff.mpr <| Matrix.ext fun k₁ k₂ ↦ by
      have h := (orthonormal_iff_ite.mp w.orthonormal) (emb k₁) (emb k₂)
      rw [PiLp.inner_apply] at h
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U,
        RCLike.inner_apply, mul_comm, emb.injective.eq_iff] using h
  have hV_orth : V ∈ semiUnitarySet n (Fin (Fintype.card n)) :=
    mem_semiUnitarySet_iff.mpr <| Matrix.ext fun k₁ k₂ ↦ by
      have h := (orthonormal_iff_ite.mp v.orthonormal) k₁ k₂
      rw [PiLp.inner_apply] at h
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V,
        RCLike.inner_apply, mul_comm] using h
  have hVVh : V * Vᴴ = 1 := Matrix.ext fun j₁ j₂ ↦ by
    have h := v.sum_inner_mul_inner (EuclideanSpace.single j₁ (1 : ℂ))
      (EuclideanSpace.single j₂ (1 : ℂ))
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      map_one, one_mul, PiLp.single_apply] at h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, V,
      mul_comm, eq_comm] using h
  have hv_eq : ∀ k : Fin (Fintype.card n),
      v k = T.rightSingularBasis ⟨k.val, by simp [finrank_euclideanSpace]⟩ := fun k ↦ by
    simp only [v, OrthonormalBasis.reindex_apply, finCongr_symm]
    exact congrArg T.rightSingularBasis (Fin.ext rfl)
  have hTv : ∀ k : Fin (Fintype.card n), T (v k) = (σ k : ℂ) • w (emb k) := fun k ↦ by
    rw [hv_eq k, T.apply_rightSingularBasis ⟨k.val, by simp [finrank_euclideanSpace]⟩]
    by_cases hσ0 : σ k = 0
    · simp [σ, hσ0]
    have hw_eq : w (emb k) = w₀ ⟨k.val, by simp [finrank_euclideanSpace]; omega⟩ := by
      simp only [w, emb, OrthonormalBasis.reindex_apply, finCongr_symm]
      exact congrArg w₀ (Fin.ext rfl)
    rw [hw_eq, hw₀ ⟨k.val, by simp [finrank_euclideanSpace]⟩ _ rfl hσ0]
    rfl
  have hA : A = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ := by
    apply toEuclideanLin.injective
    refine v.toBasis.ext fun k ↦ ?_
    simp only [OrthonormalBasis.coe_toBasis]
    have hVhv : Vᴴ *ᵥ (v k).ofLp = fun l ↦ if l = k then 1 else 0 := funext fun l ↦ by
      have h := (orthonormal_iff_ite.mp v.orthonormal) l k
      rw [PiLp.inner_apply] at h
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, V,
        RCLike.inner_apply, mul_comm, eq_comm] using h
    refine (hTv k).trans (Eq.symm ?_)
    ext i
    change ((U * diagonal (fun l ↦ (σ l : ℂ)) * Vᴴ) *ᵥ (v k).ofLp) i =
      (σ k : ℂ) * (w (emb k)).ofLp i
    rw [← Matrix.mulVec_mulVec, hVhv]
    simp [Matrix.mulVec, dotProduct, U, mul_comm]
  exact ⟨U, V, hU_orth, hV_orth, hVVh, hA⟩

end ComplexProcrustes

end Matrix
