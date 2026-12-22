/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HilbertStiefel.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix

/-!
# The Gram–Schmidt Smooth Retraction and Quadratic Retraction Error on Hilbert–Stiefel Manifolds

Differential calculus and retraction geometry of the Gram–Schmidt $Q$-factor map on the $K$-frame
Hilbert–Stiefel manifold $S_K(E) = \{\Phi \in E^K \mid \Phi^* \Phi = I_K\}$ over a real inner
product space $E$:

1. **Openness of full-rank quasimatrices**: `fullRankSet E K`, equivalence with invertibility of
   $\det(\Phi^* \Phi)$, openness in $E^K$, inclusion $S_K(E) \subseteq \mathrm{fullRankSet}(E, K)$,
   and unconditional membership $\Phi + \eta \in \mathrm{fullRankSet}(E, K)$ along tangent lines
   $\eta \in T_\Phi S_K(E)$.
2. **Gram–Schmidt $Q$-factor map and upper-triangular $Q R$ factorization**: `qfMap`, span and
   subspace invariance `qfMap_mem_subspace`, Stiefel target `qfMap_mem_stiefelSet`, fixed-point
   identity `qfMap_eq_self_of_mem_stiefelSet`, real $C^n$ / $C^\infty$ smoothness on
   `fullRankSet E K`, upper-triangular factor `qfRMatrix` with positive diagonal entries, and exact
   factorization `rightMatMul (qfMap Φ) (qfRMatrix Φ) = Φ`.
3. **Smooth retraction and exact first derivative**: `qfRetraction Φ η = qfMap (Φ + η)`, smoothness
   along tangent spaces, and proof via differentiating the $Q R$ factorization and comparing
   skew-symmetric vs. upper-triangular $K \times K$ matrices that
   $D(\mathrm{qfRetraction}\,\Phi)(0)[\eta] = \eta$ and $D(\mathrm{qfMap})(\Phi)[\eta] = \eta$ for
   all $\Phi \in S_K(E)$ and $\eta \in T_\Phi S_K(E)$.
4. **General second-order retraction error bounds**: local uniform second-derivative bounds
   `exists_secondDeriv_bound_of_contDiffOn`, directional and ball-uniform $C^2$ quadratic
   retraction error bounds `quadratic_retraction_error` and
   `uniform_quadratic_retraction_error_on_ball` on arbitrary real normed spaces (without requiring
   completeness), and specialization `exists_qfRetraction_quadratic_error` to `qfRetraction`.

All results hold under standard Lean axioms.

## Main declarations

* `HilbertStiefel.fullRankSet`, `HilbertStiefel.mem_fullRankSet_iff`,
  `HilbertStiefel.mem_fullRankSet_iff_isUnit_det`, `HilbertStiefel.norm_col_pos_of_mem_fullRankSet`,
  `HilbertStiefel.isOpen_fullRankSet`, `HilbertStiefel.stiefelSet_subset_fullRankSet`,
  `HilbertStiefel.add_mem_fullRankSet_of_mem_tangentSubmodule`.
* `HilbertStiefel.qfMap`, `HilbertStiefel.span_range_qfMap`, `HilbertStiefel.qfMap_mem_subspace`,
  `HilbertStiefel.qfMap_mem_stiefelSet`, `HilbertStiefel.qfMap_eq_self_of_mem_stiefelSet`,
  `HilbertStiefel.contDiffAt_qfMap`, `HilbertStiefel.contDiffOn_qfMap`, `HilbertStiefel.qfRMatrix`,
  `HilbertStiefel.qfRMatrix_isUpperTriangular`, `HilbertStiefel.qfRMatrix_diag`,
  `HilbertStiefel.qfRMatrix_diag_pos`, `HilbertStiefel.rightMatMul_qfMap_qfRMatrix`.
* `HilbertStiefel.qfRetraction`, `HilbertStiefel.qfRetraction_zero`,
  `HilbertStiefel.qfRetraction_mem_stiefelSet`, `HilbertStiefel.contDiffAt_qfRetraction_tangent`,
  `HilbertStiefel.hasDerivAt_qfRetraction_line`, `HilbertStiefel.fderiv_qfRetraction_zero_apply`,
  `HilbertStiefel.fderiv_qfMap_apply_of_mem_tangentSubmodule`.
* `HilbertStiefel.exists_secondDeriv_zero_bound`,
  `HilbertStiefel.exists_secondDeriv_bound_of_contDiffOn`,
  `HilbertStiefel.quadratic_retraction_error`,
  `HilbertStiefel.uniform_quadratic_retraction_error_on_ball`,
  `HilbertStiefel.exists_qfRetraction_quadratic_error`.

## References

* Harshwardhan Praveen, Jacob Brown, Christopher Earls, *chebgreen: Learning and Interpolating
  Continuous Empirical Green's Functions from Data*, arXiv:2501.18715 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology
open scoped BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace HilbertStiefel

/-! ### 1. Openness of the Full-Rank Quasimatrix Set -/

section FullRankSet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

variable (E) (K) in
/-- The set of full-rank $K$-column quasimatrices in $E^K$, i.e., tuples $\Phi \in E^K$ whose
columns $(\Phi_1, \dots, \Phi_K)$ are linearly independent over $\mathbb{R}$. -/
def fullRankSet : Set (PiLp 2 (fun _ : Fin K ↦ E)) :=
  {Φ | LinearIndependent ℝ (⇑Φ)}

/-- Definitional expansion of `HilbertStiefel.fullRankSet`. -/
theorem fullRankSet_def :
    fullRankSet E K = {Φ : PiLp 2 (fun _ : Fin K ↦ E) | LinearIndependent ℝ (⇑Φ)} := by rfl

@[simp, grind =]
theorem mem_fullRankSet_iff {Φ : PiLp 2 (fun _ : Fin K ↦ E)} :
    Φ ∈ fullRankSet E K ↔ LinearIndependent ℝ (⇑Φ) := by rfl

private lemma outerProd_self_mulVec_eq_zero_iff (Φ : PiLp 2 (fun _ : Fin K ↦ E))
    (v : Fin K → ℝ) :
    outerProd Φ Φ *ᵥ v = 0 ↔ ∑ j : Fin K, v j • Φ j = 0 := by
  constructor
  · intro hv
    have hsq : ‖∑ j : Fin K, v j • Φ j‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : ∑ j : Fin K, v j * ⟪Φ j, Φ i⟫_ℝ = 0 := by
        have hi0 : ∑ j : Fin K, ⟪Φ i, Φ j⟫_ℝ * v j = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hv i
        simpa only [real_inner_comm (Φ _) (Φ i), mul_comm _ (v _)] using hi0
      rw [hi, mul_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hsum
    ext i
    change ∑ j : Fin K, ⟪Φ i, Φ j⟫_ℝ * v j = 0
    have h0 : ⟪Φ i, ∑ j : Fin K, v j • Φ j⟫_ℝ = 0 := by
      rw [hsum, inner_zero_right]
    simpa only [inner_sum, real_inner_smul_right, mul_comm (v _)] using h0

/-- A quasimatrix $\Phi \in E^K$ has linearly independent columns if and only if the Gram
determinant $\det(\Phi^* \Phi)$ is a unit (equivalently, nonzero in $\mathbb{R}$). -/
theorem mem_fullRankSet_iff_isUnit_det {Φ : PiLp 2 (fun _ : Fin K ↦ E)} :
    Φ ∈ fullRankSet E K ↔ IsUnit (outerProd Φ Φ).det := by
  rw [mem_fullRankSet_iff, Fintype.linearIndependent_iff, isUnit_iff_ne_zero, ne_eq,
    ← not_iff_not.mpr (Matrix.exists_mulVec_eq_zero_iff (M := outerProd Φ Φ))]
  push Not
  constructor
  · intro hli v hne hv
    exact hne (funext fun i ↦ hli v ((outerProd_self_mulVec_eq_zero_iff Φ v).mp hv) i)
  · intro hker v hv i
    have hv0 : v = 0 := by
      by_contra hne
      exact hker v hne ((outerProd_self_mulVec_eq_zero_iff Φ v).mpr hv)
    simp [hv0]

/-- Every column of a full-rank quasimatrix $\Phi \in \mathrm{fullRankSet}(E, K)$ has strictly
positive norm. -/
theorem norm_col_pos_of_mem_fullRankSet {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ fullRankSet E K) (i : Fin K) :
    0 < ‖Φ i‖ :=
  norm_pos_iff.mpr ((mem_fullRankSet_iff.mp hΦ).ne_zero i)

/-- The set `fullRankSet E K` of full-rank quasimatrices is open in $E^K$. -/
theorem isOpen_fullRankSet :
    IsOpen (fullRankSet E K) := by
  have hcont : Continuous (fun Φ : PiLp 2 (fun _ : Fin K ↦ E) ↦ (outerProd Φ Φ).det) :=
    ((contDiff_outerProd (E := E) (K := K) (n := 0)).continuous.comp
      (continuous_id.prodMk continuous_id)).matrix_det
  have hpre : fullRankSet E K =
      (fun Φ : PiLp 2 (fun _ : Fin K ↦ E) ↦ (outerProd Φ Φ).det) ⁻¹' {x : ℝ | x ≠ 0} := by
    ext Φ
    change Φ ∈ fullRankSet E K ↔ (outerProd Φ Φ).det ≠ 0
    rw [mem_fullRankSet_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [hpre]
  exact isOpen_ne.preimage hcont

/-- Every orthonormal frame $\Phi \in S_K(E)$ belongs to `fullRankSet E K`. -/
theorem stiefelSet_subset_fullRankSet :
    stiefelSet E K ⊆ fullRankSet E K :=
  fun Φ hΦ ↦ mem_fullRankSet_iff.mpr ((mem_stiefelSet_iff_orthonormal Φ).mp hΦ).linearIndependent

/-- Unconditional full rank along tangent lines: for every $\Phi \in S_K(E)$ and every
$\eta \in T_\Phi S_K(E)$ (with no smallness condition on $\|\eta\|_{E^K}$),
$\Phi + \eta \in \mathrm{fullRankSet}(E, K)$. -/
theorem add_mem_fullRankSet_of_mem_tangentSubmodule {Φ η : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hη : η ∈ tangentSubmodule E K Φ) :
    Φ + η ∈ fullRankSet E K :=
  mem_fullRankSet_iff.mpr (linearIndependent_add_of_mem_tangentSubmodule hΦ hη)

end FullRankSet

/-! ### 2. The Gram–Schmidt $Q$-Factor Map and Upper-Triangular $Q R$ Factorization -/

section GramSchmidtQR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

/-- The columnwise normalized Gram–Schmidt $Q$-factor map $\mathrm{qf} : E^K \to E^K$, sending
$\Phi = (\Phi_1, \dots, \Phi_K)$ to its orthonormalized tuple in $E^K$. -/
noncomputable def qfMap (Φ : PiLp 2 (fun _ : Fin K ↦ E)) : PiLp 2 (fun _ : Fin K ↦ E) :=
  WithLp.toLp 2 (InnerProductSpace.gramSchmidtNormed ℝ (⇑Φ))

/-- Definitional expansion of `HilbertStiefel.qfMap`. -/
theorem qfMap_def (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    qfMap Φ = WithLp.toLp 2 (InnerProductSpace.gramSchmidtNormed ℝ (⇑Φ)) := by rfl

@[simp, grind =]
theorem qfMap_apply (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (j : Fin K) :
    qfMap Φ j = InnerProductSpace.gramSchmidtNormed ℝ (⇑Φ) j := by rfl

private lemma coe_qfMap (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    ⇑(qfMap Φ) = InnerProductSpace.gramSchmidtNormed ℝ (⇑Φ) := rfl

/-- The columns of `qfMap Φ` span the exact same submodule of $E$ as the columns of $\Phi$. -/
theorem span_range_qfMap (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    Submodule.span ℝ (Set.range ⇑(qfMap Φ)) = Submodule.span ℝ (Set.range ⇑Φ) := by
  rw [coe_qfMap]
  exact (InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℝ) (⇑Φ)).trans
    (InnerProductSpace.span_gramSchmidt ℝ (⇑Φ))

private lemma span_qfMap_Iic (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (j : Fin K) :
    Submodule.span ℝ (⇑(qfMap Φ) '' Set.Iic j) = Submodule.span ℝ (⇑Φ '' Set.Iic j) := by
  rw [coe_qfMap]
  exact (InnerProductSpace.span_gramSchmidtNormed (𝕜 := ℝ) (⇑Φ) (Set.Iic j)).trans
    (InnerProductSpace.span_gramSchmidt_Iic ℝ (⇑Φ) j)

/-- Subspace invariance of `qfMap`: if every column of $\Phi$ belongs to an $\mathbb{R}$-linear
submodule $W \le E$, then every column of `qfMap Φ` also belongs to $W$. -/
theorem qfMap_mem_subspace {Φ : PiLp 2 (fun _ : Fin K ↦ E)} {W : Submodule ℝ E}
    (hW : ∀ k : Fin K, Φ k ∈ W) (k : Fin K) :
    qfMap Φ k ∈ W := by
  have hle : Submodule.span ℝ (Set.range ⇑(qfMap Φ)) ≤ W := by
    rw [span_range_qfMap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact hW j
  exact hle (Submodule.subset_span ⟨k, rfl⟩)

/-- For every full-rank quasimatrix $\Phi \in \mathrm{fullRankSet}(E, K)$, `qfMap Φ` lies on the
Hilbert–Stiefel manifold $S_K(E)$. -/
theorem qfMap_mem_stiefelSet {Φ : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ fullRankSet E K) :
    qfMap Φ ∈ stiefelSet E K := by
  rw [mem_stiefelSet_iff_orthonormal, coe_qfMap]
  exact InnerProductSpace.gramSchmidtNormed_orthonormal (mem_fullRankSet_iff.mp hΦ)

/-- Every orthonormal frame $\Phi \in S_K(E)$ is a fixed point of `qfMap`. -/
@[simp]
theorem qfMap_eq_self_of_mem_stiefelSet {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    qfMap Φ = Φ := by
  have horth : Orthonormal ℝ (⇑Φ) := (mem_stiefelSet_iff_orthonormal Φ).mp hΦ
  ext i
  rw [qfMap_apply]
  exact InnerProductSpace.gramSchmidtNormed_eq_self_of_inner_eq_zero
    (fun j hj ↦ horth.2 (ne_of_lt hj)) (horth.1 i)

/-- The Gram–Schmidt $Q$-factor map `qfMap` is $C^n$ (in particular $C^\infty$) at every full-rank
quasimatrix $\Phi \in \mathrm{fullRankSet}(E, K)$. -/
theorem contDiffAt_qfMap {n : ℕ∞ω} {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ fullRankSet E K) :
    ContDiffAt ℝ n qfMap Φ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ E)
  have hv : ∀ i : Fin K, ContDiffAt ℝ n (fun Ψ : PiLp 2 (fun _ : Fin K ↦ E) ↦ Ψ i) Φ := fun i ↦
    ((ContinuousLinearMap.proj i).comp e.toContinuousLinearMap).contDiff.contDiffAt
  have hgs : ContDiffAt ℝ n
      (fun Ψ : PiLp 2 (fun _ : Fin K ↦ E) ↦ InnerProductSpace.gramSchmidtNormed ℝ (⇑Ψ)) Φ :=
    contDiffAt_pi.mpr fun j ↦
      ContDiffAt.gramSchmidtNormed (𝕜 := ℝ) j (fun i _ ↦ hv i)
        ((mem_fullRankSet_iff.mp hΦ).linearIndepOn _)
  exact e.symm.contDiff.contDiffAt.comp Φ hgs

/-- The Gram–Schmidt $Q$-factor map `qfMap` is $C^n$ on `fullRankSet E K`. -/
theorem contDiffOn_qfMap {n : ℕ∞ω} :
    ContDiffOn ℝ n qfMap (fullRankSet E K) :=
  fun _ hΦ ↦ (contDiffAt_qfMap hΦ).contDiffWithinAt

private noncomputable def upperTriCLM (K : ℕ) :
    Matrix (Fin K) (Fin K) ℝ →L[ℝ] Matrix (Fin K) (Fin K) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ Matrix.of fun i j ↦ if i ≤ j then M i j else 0
      map_add' := fun A B ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply]
        split_ifs <;> simp
      map_smul' := fun c A ↦ by
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun M ↦ by
      rw [one_mul]
      have hsq : ‖(Matrix.of fun i j : Fin K ↦ if i ≤ j then M i j else 0)‖ ^ 2 ≤ ‖M‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        simp only [Matrix.of_apply]
        split_ifs
        · exact le_rfl
        · rw [zero_mul]
          exact mul_self_nonneg (M i j)
      exact le_of_sq_le_sq hsq (norm_nonneg M))

private lemma upperTriCLM_apply {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (i j : Fin K) :
    upperTriCLM K M i j = if i ≤ j then M i j else 0 := rfl

/-- The upper-triangular $K \times K$ Gram–Schmidt $R$-factor matrix of $\Phi \in E^K$, with
entries $R(\Phi)_{i j} = \langle (\mathrm{qf}\,\Phi)_i, \Phi_j \rangle_E$ for $i \le j$ and $0$ for
$j < i$. -/
noncomputable def qfRMatrix (Φ : PiLp 2 (fun _ : Fin K ↦ E)) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then ⟪qfMap Φ i, Φ j⟫_ℝ else 0

/-- Definitional expansion of `HilbertStiefel.qfRMatrix`. -/
theorem qfRMatrix_def (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    qfRMatrix Φ = Matrix.of fun i j ↦ if i ≤ j then ⟪qfMap Φ i, Φ j⟫_ℝ else 0 := by rfl

@[simp, grind =]
theorem qfRMatrix_apply (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (i j : Fin K) :
    qfRMatrix Φ i j = if i ≤ j then ⟪qfMap Φ i, Φ j⟫_ℝ else 0 := by rfl

private lemma qfRMatrix_eq_upperTriCLM (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    qfRMatrix Φ = upperTriCLM K (outerProd (qfMap Φ) Φ) := rfl

/-- Below-diagonal entries of `qfRMatrix Φ` vanish identically. -/
theorem qfRMatrix_apply_of_lt (Φ : PiLp 2 (fun _ : Fin K ↦ E)) {i j : Fin K} (hij : j < i) :
    qfRMatrix Φ i j = 0 := by
  rw [qfRMatrix_apply, ite_eq_right_iff]
  intro hle
  exact absurd (lt_of_le_of_lt hle hij) (lt_irrefl i)

/-- `qfRMatrix Φ` is upper-triangular for every $\Phi \in E^K$. -/
theorem qfRMatrix_isUpperTriangular (Φ : PiLp 2 (fun _ : Fin K ↦ E)) :
    (qfRMatrix Φ).IsUpperTriangular :=
  fun _ _ hij ↦ qfRMatrix_apply_of_lt Φ hij

/-- Each diagonal entry of `qfRMatrix Φ` equals the norm of the corresponding unnormalized
Gram–Schmidt residual vector. -/
theorem qfRMatrix_diag (Φ : PiLp 2 (fun _ : Fin K ↦ E)) (j : Fin K) :
    qfRMatrix Φ j j = ‖InnerProductSpace.gramSchmidt ℝ (⇑Φ) j‖ := by
  simp [qfRMatrix_apply, qfMap_apply]

/-- For every full-rank quasimatrix $\Phi \in \mathrm{fullRankSet}(E, K)$, all diagonal entries of
`qfRMatrix Φ` are strictly positive. -/
theorem qfRMatrix_diag_pos {Φ : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ fullRankSet E K)
    (j : Fin K) :
    0 < qfRMatrix Φ j j := by
  rw [qfRMatrix_diag]
  exact norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero j (mem_fullRankSet_iff.mp hΦ))

/-- At any orthonormal frame $\Phi \in S_K(E)$, the $R$-factor is the $K \times K$ identity
matrix. -/
@[simp]
theorem qfRMatrix_eq_one_of_mem_stiefelSet {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    qfRMatrix Φ = 1 := by
  ext i j
  rw [qfRMatrix_apply, qfMap_eq_self_of_mem_stiefelSet hΦ]
  have hij := congrFun (congrFun (mem_stiefelSet_iff.mp hΦ) i) j
  simp only [outerProd_apply, Matrix.one_apply] at hij ⊢
  by_cases heq : i = j
  · subst heq
    simpa using hij
  · simp only [heq, ↓reduceIte, ite_eq_right_iff] at hij ⊢
    intro _
    exact hij

/-- For $\Phi \in \mathrm{fullRankSet}(E, K)$, `qfRMatrix Φ` agrees entrywise with
`outerProd (qfMap Φ) Φ` because $(\mathrm{qf}\,\Phi)_i$ is orthogonal to $\Phi_j$ whenever
$j < i$. -/
theorem qfRMatrix_eq_outerProd_of_mem_fullRankSet {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ fullRankSet E K) :
    qfRMatrix Φ = outerProd (qfMap Φ) Φ := by
  have hQ : Orthonormal ℝ (⇑(qfMap Φ)) :=
    (mem_stiefelSet_iff_orthonormal (qfMap Φ)).mp (qfMap_mem_stiefelSet hΦ)
  ext i j
  rw [qfRMatrix_apply, outerProd_apply]
  split_ifs with hle
  · rfl
  · symm
    have hmem : Φ j ∈ Submodule.span ℝ (⇑(qfMap Φ) '' Set.Iic j) := by
      rw [span_qfMap_Iic]
      exact Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
    refine Submodule.span_induction (p := fun w _ ↦ ⟪qfMap Φ i, w⟫_ℝ = 0) ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨k, hk, rfl⟩
      exact hQ.2 (ne_of_gt (lt_of_le_of_lt (Set.mem_Iic.mp hk) (lt_of_not_ge hle)))
    · exact inner_zero_right (qfMap Φ i)
    · intro u v _ _ hu hv
      rw [inner_add_right, hu, hv, add_zero]
    · intro c u _ hu
      rw [real_inner_smul_right, hu, mul_zero]

/-- Exact upper-triangular $Q R$ factorization of full-rank quasimatrices: for every
$\Phi \in \mathrm{fullRankSet}(E, K)$, $\Phi = (\mathrm{qf}\,\Phi)\,R(\Phi)$. -/
theorem rightMatMul_qfMap_qfRMatrix {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ fullRankSet E K) :
    rightMatMul (qfMap Φ) (qfRMatrix Φ) = Φ := by
  have hQ : Orthonormal ℝ (⇑(qfMap Φ)) :=
    (mem_stiefelSet_iff_orthonormal (qfMap Φ)).mp (qfMap_mem_stiefelSet hΦ)
  rw [qfRMatrix_eq_outerProd_of_mem_fullRankSet hΦ]
  ext j
  rw [rightMatMul_apply]
  let v : E := (∑ k : Fin K, ⟪qfMap Φ k, Φ j⟫_ℝ • qfMap Φ k) - Φ j
  have hv_mem : v ∈ Submodule.span ℝ (Set.range ⇑(qfMap Φ)) := by
    refine Submodule.sub_mem _ ?_ ?_
    · exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [span_range_qfMap]
      exact Submodule.subset_span ⟨j, rfl⟩
  have hv_orth : ∀ m : Fin K, ⟪qfMap Φ m, v⟫_ℝ = 0 := fun m ↦ by
    simp only [v, inner_sub_right, inner_sum, real_inner_smul_right,
      orthonormal_iff_ite.mp hQ m]
    simp
  have hv_self : ⟪v, v⟫_ℝ = 0 := by
    refine Submodule.span_induction (p := fun w _ ↦ ⟪w, v⟫_ℝ = 0) ?_ ?_ ?_ ?_ hv_mem
    · rintro _ ⟨m, rfl⟩
      exact hv_orth m
    · exact inner_zero_left v
    · intro x y _ _ hx hy
      rw [inner_add_left, hx, hy, add_zero]
    · intro c x _ hx
      rw [real_inner_smul_left, hx, mul_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hv_self)

/-- `qfRMatrix` is $C^n$ at every full-rank quasimatrix $\Phi \in \mathrm{fullRankSet}(E, K)$. -/
theorem contDiffAt_qfRMatrix {n : ℕ∞ω} {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ fullRankSet E K) :
    ContDiffAt ℝ n qfRMatrix Φ := by
  change ContDiffAt ℝ n (fun Ψ ↦ upperTriCLM K (outerProd (qfMap Ψ) Ψ)) Φ
  exact (upperTriCLM K).contDiff.contDiffAt.comp Φ
    (contDiff_outerProd.contDiffAt.comp Φ ((contDiffAt_qfMap hΦ).prodMk contDiffAt_id))

/-- `qfRMatrix` is $C^n$ on `fullRankSet E K`. -/
theorem contDiffOn_qfRMatrix {n : ℕ∞ω} :
    ContDiffOn ℝ n qfRMatrix (fullRankSet E K) :=
  fun _ hΦ ↦ (contDiffAt_qfRMatrix hΦ).contDiffWithinAt

end GramSchmidtQR

/-! ### 3. The Gram–Schmidt Smooth Retraction and Exact First Derivative -/

section GramSchmidtRetraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}

/-- The Gram–Schmidt ($Q$-factor) retraction $\mathrm{qfRetraction}(\Phi, \eta) =
\mathrm{qf}(\Phi + \eta)$ based at $\Phi \in E^K$. -/
noncomputable def qfRetraction (Φ η : PiLp 2 (fun _ : Fin K ↦ E)) :
    PiLp 2 (fun _ : Fin K ↦ E) :=
  qfMap (Φ + η)

/-- Definitional expansion of `HilbertStiefel.qfRetraction`. -/
theorem qfRetraction_def (Φ η : PiLp 2 (fun _ : Fin K ↦ E)) :
    qfRetraction Φ η = qfMap (Φ + η) := by rfl

@[simp, grind =]
theorem qfRetraction_apply (Φ η : PiLp 2 (fun _ : Fin K ↦ E)) (j : Fin K) :
    qfRetraction Φ η j = qfMap (Φ + η) j := by rfl

/-- Centering property of the Gram–Schmidt retraction: for $\Phi \in S_K(E)$,
`qfRetraction Φ 0 = Φ`. -/
@[simp]
theorem qfRetraction_zero {Φ : PiLp 2 (fun _ : Fin K ↦ E)} (hΦ : Φ ∈ stiefelSet E K) :
    qfRetraction Φ 0 = Φ := by
  rw [qfRetraction_def, add_zero, qfMap_eq_self_of_mem_stiefelSet hΦ]

/-- Subspace invariance of `qfRetraction`: if the columns of $\Phi$ and $\eta$ belong to a
submodule $W \le E$, then every column of `qfRetraction Φ η` belongs to $W$. -/
theorem qfRetraction_mem_subspace {Φ η : PiLp 2 (fun _ : Fin K ↦ E)} {W : Submodule ℝ E}
    (hΦ : ∀ k : Fin K, Φ k ∈ W) (hη : ∀ k : Fin K, η k ∈ W) (k : Fin K) :
    qfRetraction Φ η k ∈ W :=
  qfMap_mem_subspace (fun j ↦ W.add_mem (hΦ j) (hη j)) k

/-- Global definedness on tangent spaces: for every $\Phi \in S_K(E)$ and every
$\eta \in T_\Phi S_K(E)$, `qfRetraction Φ η ∈ stiefelSet E K`. -/
theorem qfRetraction_mem_stiefelSet {Φ η : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hη : η ∈ tangentSubmodule E K Φ) :
    qfRetraction Φ η ∈ stiefelSet E K :=
  qfMap_mem_stiefelSet (add_mem_fullRankSet_of_mem_tangentSubmodule hΦ hη)

/-- `qfRetraction Φ` is $C^n$ at every perturbation $\eta$ with $\Phi + \eta \in
\mathrm{fullRankSet}(E, K)$. -/
theorem contDiffAt_qfRetraction {n : ℕ∞ω} {Φ η : PiLp 2 (fun _ : Fin K ↦ E)}
    (h : Φ + η ∈ fullRankSet E K) :
    ContDiffAt ℝ n (qfRetraction Φ) η :=
  (contDiffAt_qfMap h).comp η (contDiffAt_const.add contDiffAt_id)

/-- For $\Phi \in S_K(E)$, `qfRetraction Φ` is $C^n$ (in particular $C^\infty$) at every tangent
vector $\eta \in T_\Phi S_K(E)$. -/
theorem contDiffAt_qfRetraction_tangent {n : ℕ∞ω} {Φ η : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hη : η ∈ tangentSubmodule E K Φ) :
    ContDiffAt ℝ n (qfRetraction Φ) η :=
  contDiffAt_qfRetraction (add_mem_fullRankSet_of_mem_tangentSubmodule hΦ hη)

private lemma eq_zero_of_transpose_eq_neg_of_isUpperTriangular {K : ℕ}
    {M : Matrix (Fin K) (Fin K) ℝ} (hskew : Mᵀ = -M) (hup : M.IsUpperTriangular) :
    M = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hji_zero : M j i = 0 := hup hij
    have hentry := congrFun (congrFun hskew j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply, hji_zero] at hentry
    linarith
  · have hentry := congrFun (congrFun hskew i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hentry
    linarith
  · exact hup hji

/-- Exact directional derivative of the Gram–Schmidt retraction along any tangent ray: for
$\Phi \in S_K(E)$ and $\eta \in T_\Phi S_K(E)$, the curve $t \mapsto \mathrm{qfRetraction}(\Phi,
t \eta)$ has velocity $\eta$ at $t = 0$. -/
theorem hasDerivAt_qfRetraction_line {Φ η : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hη : η ∈ tangentSubmodule E K Φ) :
    HasDerivAt (fun t : ℝ ↦ qfRetraction Φ (t • η)) η 0 := by
  have hΦ_fr : Φ ∈ fullRankSet E K := stiefelSet_subset_fullRankSet hΦ
  let γ : ℝ → PiLp 2 (fun _ : Fin K ↦ E) := fun t ↦ Φ + t • η
  have hγ0 : γ 0 = Φ := by simp [γ]
  have hray0 : HasDerivAt (fun t : ℝ ↦ t • η) η 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const η
  have hγ_deriv : HasDerivAt γ η 0 := hray0.const_add Φ
  have hγ_smooth : ContDiffAt ℝ 1 γ 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  let q : ℝ → PiLp 2 (fun _ : Fin K ↦ E) := fun t ↦ qfMap (γ t)
  have hq0 : q 0 = Φ := by simp [q, hγ0, qfMap_eq_self_of_mem_stiefelSet hΦ]
  have hq_diff : DifferentiableAt ℝ q 0 :=
    ((contDiffAt_qfMap (n := 1) (hγ0.symm ▸ hΦ_fr)).comp 0 hγ_smooth).differentiableAt one_ne_zero
  let Q' : PiLp 2 (fun _ : Fin K ↦ E) := deriv q 0
  have hq : HasDerivAt q Q' 0 := hq_diff.hasDerivAt
  -- Differentiate `outerProd (q t) (q t) = 1` at `t = 0` to see `Q' ∈ tangentSubmodule E K Φ`.
  have hq_stiefel : ∀ t : ℝ, outerProd (q t) (q t) = 1 := fun t ↦
    mem_stiefelSet_iff.mp (qfMap_mem_stiefelSet
      (add_mem_fullRankSet_of_mem_tangentSubmodule hΦ ((tangentSubmodule E K Φ).smul_mem t hη)))
  have hgram_deriv : HasDerivAt (fun t : ℝ ↦ outerProd (q t) (q t))
      (outerProd Φ Q' + outerProd Q' Φ) 0 := by
    have hbl := (outerProdBL E K).hasDerivAt_of_bilinear (fun _ ↦ hq) (fun _ ↦ hq)
    exact (hbl.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [hq0]; rfl)
  have hgram_zero : outerProd Φ Q' + outerProd Q' Φ = 0 :=
    hgram_deriv.unique (by simp only [hq_stiefel]; exact hasDerivAt_const 0 1)
  have hQ'_tan : Q' ∈ tangentSubmodule E K Φ := by
    rw [mem_tangentSubmodule_iff]
    exact eq_neg_of_add_eq_zero_right hgram_zero
  -- Differentiate `r t = qfRMatrix (γ t) = upperTriCLM K (outerProd (q t) (γ t))` at `t = 0`.
  let m : ℝ → Matrix (Fin K) (Fin K) ℝ := fun t ↦ outerProd (q t) (γ t)
  have hm : HasDerivAt m (outerProd Φ η + outerProd Q' Φ) 0 := by
    have hbl := (outerProdBL E K).hasDerivAt_of_bilinear (fun _ ↦ hq) (fun _ ↦ hγ_deriv)
    exact (hbl.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [hq0, hγ0]; rfl)
  let R' : Matrix (Fin K) (Fin K) ℝ := upperTriCLM K (outerProd Φ η + outerProd Q' Φ)
  let r : ℝ → Matrix (Fin K) (Fin K) ℝ := fun t ↦ qfRMatrix (γ t)
  have hr0 : r 0 = 1 := by simp [r, hγ0, qfRMatrix_eq_one_of_mem_stiefelSet hΦ]
  have hr : HasDerivAt r R' 0 :=
    ((upperTriCLM K).hasFDerivAt.comp_hasDerivAt 0 hm).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hR'_up : R'.IsUpperTriangular := by
    intro i j hij
    change upperTriCLM K (outerProd Φ η + outerProd Q' Φ) i j = 0
    rw [upperTriCLM_apply, ite_eq_right_iff]
    intro hle
    exact absurd (lt_of_le_of_lt hle hij) (lt_irrefl i)
  -- Differentiate `rightMatMul (q t) (r t) = γ t` at `t = 0`.
  have hqr_eq : ∀ t : ℝ, rightMatMul (q t) (r t) = γ t := fun t ↦
    rightMatMul_qfMap_qfRMatrix
      (add_mem_fullRankSet_of_mem_tangentSubmodule hΦ ((tangentSubmodule E K Φ).smul_mem t hη))
  have hqr_deriv : HasDerivAt (fun t : ℝ ↦ rightMatMul (q t) (r t))
      (rightMatMul Φ R' + Q') 0 := by
    have hbl := (rightMatMulBL E K).hasDerivAt_of_bilinear (fun _ ↦ hq) (fun _ ↦ hr)
    exact (hbl.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [hq0, hr0]; exact congrArg (rightMatMul Φ R' + ·) (rightMatMul_one Q'))
  have hη_eq : rightMatMul Φ R' + Q' = η := by
    have hγ' : HasDerivAt (fun t : ℝ ↦ rightMatMul (q t) (r t)) η 0 := by
      simpa only [hqr_eq] using hγ_deriv
    exact hqr_deriv.unique hγ'
  -- Pairing with `Φ` shows `R' = outerProd Φ η - outerProd Φ Q'` is both skew-symmetric and
  -- upper-triangular, hence `R' = 0` and `Q' = η`.
  have hR'_eq : R' = outerProd Φ η - outerProd Φ Q' := by
    have hpair := congrArg (outerProd Φ) hη_eq
    rw [outerProd_add_right, outerProd_self_rightMatMul hΦ] at hpair
    exact eq_sub_of_add_eq hpair
  have hR'_skew : R'ᵀ = -R' := by
    rw [hR'_eq, Matrix.transpose_sub,
      (mem_tangentSubmodule_iff_transpose_eq_neg Φ η).mp hη,
      (mem_tangentSubmodule_iff_transpose_eq_neg Φ Q').mp hQ'_tan]
    abel
  have hR'_zero : R' = 0 := eq_zero_of_transpose_eq_neg_of_isUpperTriangular hR'_skew hR'_up
  have hQ'_eq : Q' = η := by
    simpa [hR'_zero] using hη_eq
  have hres : HasDerivAt q η 0 := hQ'_eq ▸ hq
  exact hres.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (qfRetraction_def Φ (t • η)).symm)

/-- The Fréchet derivative of `qfRetraction Φ` at `0` coincides with the Fréchet derivative of
`qfMap` at `Φ` whenever $\Phi \in \mathrm{fullRankSet}(E, K)$. -/
theorem fderiv_qfRetraction_zero_eq_fderiv_qfMap {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ fullRankSet E K) :
    fderiv ℝ (qfRetraction Φ) 0 = fderiv ℝ qfMap Φ := by
  have hdiff : DifferentiableAt ℝ qfMap (Φ + 0) := by
    rw [add_zero]
    exact (contDiffAt_qfMap (n := 1) hΦ).differentiableAt one_ne_zero
  have htrans : HasFDerivAt (fun η : PiLp 2 (fun _ : Fin K ↦ E) ↦ Φ + η)
      (ContinuousLinearMap.id ℝ (PiLp 2 (fun _ : Fin K ↦ E))) 0 :=
    (hasFDerivAt_id (0 : PiLp 2 (fun _ : Fin K ↦ E))).const_add Φ
  have hcomp := (hdiff.hasFDerivAt.comp 0 htrans)
  rw [add_zero, ContinuousLinearMap.comp_id] at hcomp
  exact hcomp.fderiv

/-- First-order retraction consistency: for every $\Phi \in S_K(E)$ and every tangent vector
$\eta \in T_\Phi S_K(E)$, $D(\mathrm{qfRetraction}\,\Phi)(0)[\eta] = \eta$. -/
theorem fderiv_qfRetraction_zero_apply {Φ η : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hη : η ∈ tangentSubmodule E K Φ) :
    fderiv ℝ (qfRetraction Φ) 0 η = η := by
  have hdiff0 : DifferentiableAt ℝ (qfRetraction Φ) 0 :=
    (contDiffAt_qfRetraction_tangent (n := 1) hΦ (Submodule.zero_mem _)).differentiableAt
      one_ne_zero
  have hfd0 : HasFDerivAt (qfRetraction Φ) (fderiv ℝ (qfRetraction Φ) 0) ((0 : ℝ) • η) := by
    rw [zero_smul]
    exact hdiff0.hasFDerivAt
  have hray : HasDerivAt (fun t : ℝ ↦ t • η) η 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const η
  have hchain : HasDerivAt (fun t : ℝ ↦ qfRetraction Φ (t • η))
      (fderiv ℝ (qfRetraction Φ) 0 η) 0 :=
    (hfd0.comp_hasDerivAt 0 hray).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  exact hchain.unique (hasDerivAt_qfRetraction_line hΦ hη)

/-- Tangent-identity property of $D(\mathrm{qfMap})(\Phi)$: for every $\Phi \in S_K(E)$ and every
$\eta \in T_\Phi S_K(E)$, $D(\mathrm{qfMap})(\Phi)[\eta] = \eta$. -/
theorem fderiv_qfMap_apply_of_mem_tangentSubmodule {Φ η : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) (hη : η ∈ tangentSubmodule E K Φ) :
    fderiv ℝ qfMap Φ η = η := by
  rw [← fderiv_qfRetraction_zero_eq_fderiv_qfMap (stiefelSet_subset_fullRankSet hΦ)]
  exact fderiv_qfRetraction_zero_apply hΦ hη

end GramSchmidtRetraction

/-! ### 4. Second-Order Retraction Error Bounds on Normed Spaces and Stiefel Manifolds -/

section QuadraticRetractionError

private lemma norm_bilin_self_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H →L[ℝ] H →L[ℝ] H) (v : H) :
    ‖B v v‖ ≤ ‖B‖ * ‖v‖ ^ 2 := by
  calc ‖B v v‖ ≤ ‖B v‖ * ‖v‖ := (B v).le_opNorm v
    _ ≤ (‖B‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg v)
    _ = ‖B‖ * ‖v‖ ^ 2 := by ring

private lemma abs_le_of_mem_uIcc_zero {s t : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) t) :
    |s| ≤ |t| := by
  rcases le_total (0 : ℝ) t with h0t | ht0
  · rw [Set.uIcc_of_le h0t] at hs
    rw [abs_of_nonneg hs.1, abs_of_nonneg h0t]
    exact hs.2
  · rw [Set.uIcc_of_ge ht0] at hs
    rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]
    linarith [hs.1]

private lemma convex_uIcc_real (a b : ℝ) : Convex ℝ (Set.uIcc a b) :=
  convex_Icc (min a b) (max a b)

private lemma uIcc_zero_subset {s t : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) t) :
    Set.uIcc (0 : ℝ) s ⊆ Set.uIcc (0 : ℝ) t :=
  Set.uIcc_subset_uIcc Set.left_mem_uIcc hs

/-- Pointwise quadratic bound for the second Fréchet derivative at `0`: for any map `R : H → H`
on a real normed space, $L = \max(\|D^2 R(0)\|, 1) > 0$ satisfies
$\|D^2 R(0)[\eta, \eta]\| \le L \|\eta\|^2$ for all $\eta \in H$. -/
theorem exists_secondDeriv_zero_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : H → H) :
    ∃ L > 0, ∀ η : H, ‖fderiv ℝ (fderiv ℝ R) 0 η η‖ ≤ L * ‖η‖ ^ 2 := by
  refine ⟨max ‖fderiv ℝ (fderiv ℝ R) (0 : H)‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun η ↦ ?_⟩
  exact (norm_bilin_self_le (fderiv ℝ (fderiv ℝ R) 0) η).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ‖η‖))

/-- Local uniform second-derivative bound for any map `R : H → H` that is $C^2$ on
`Metric.ball 0 ε` ($\varepsilon > 0$): by continuity of $D^2 R$ at $0$, there exist a radius
$0 < r \le \varepsilon$ and a constant $L > 0$ such that
$\|D^2 R(z)[\eta, \eta]\| \le L \|\eta\|^2$ for all $z \in B(0, r)$ and all $\eta \in H$. -/
theorem exists_secondDeriv_bound_of_contDiffOn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {R : H → H} {ε : ℝ} (hε : 0 < ε)
    (hR : ContDiffOn ℝ 2 R (Metric.ball 0 ε)) :
    ∃ r > 0, r ≤ ε ∧ ∃ L > 0, ∀ z ∈ Metric.ball (0 : H) r, ∀ η : H,
      ‖fderiv ℝ (fderiv ℝ R) z η η‖ ≤ L * ‖η‖ ^ 2 := by
  have hR0 : ContDiffAt ℝ 2 R 0 :=
    hR.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ R)) 0 :=
    ((hR0.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨r₀, hr₀, hball⟩ :=
    Metric.continuousAt_iff.mp hcont2.norm 1 zero_lt_one
  let r := min r₀ ε
  let L := ‖fderiv ℝ (fderiv ℝ R) (0 : H)‖ + 1
  refine ⟨r, lt_min hr₀ hε, min_le_right r₀ ε, L, by positivity, fun z hz η ↦ ?_⟩
  have hdist : dist z 0 < r₀ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left r₀ ε)
  have hnorm_lt : dist ‖fderiv ℝ (fderiv ℝ R) z‖ ‖fderiv ℝ (fderiv ℝ R) (0 : H)‖ < 1 :=
    hball hdist
  have hnorm_le : ‖fderiv ℝ (fderiv ℝ R) z‖ ≤ L := by
    rw [Real.dist_eq] at hnorm_lt
    linarith [ (abs_lt.mp hnorm_lt).2 ]
  exact (norm_bilin_self_le (fderiv ℝ (fderiv ℝ R) z) η).trans
    (mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg ‖η‖))

/-- **Directional $C^2$ quadratic retraction error bound**: if $R : H \to H$ on a real normed
space $H$ is $C^2$ on $B(0, \varepsilon)$ ($\varepsilon > 0$) with $R(0) = x$, and a vector
$\eta \in H$ with $\|\eta\| < \varepsilon$ satisfies $D R(0)[\eta] = \eta$ and
$\|D^2 R(0)[\eta, \eta]\| \le L \|\eta\|^2$ ($L > 0$), then there exists $\delta > 0$ such that for
all $|t| < \delta$, $\|t \eta\| < \varepsilon$ and
$\|R(t \eta) - (x + t \eta)\| \le L\,t^2\,\|\eta\|^2$. -/
theorem quadratic_retraction_error {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {R : H → H} {x η : H} {ε L : ℝ} (hε : 0 < ε)
    (hR : ContDiffOn ℝ 2 R (Metric.ball 0 ε)) (hR0 : R 0 = x)
    (hη : ‖η‖ < ε) (hDR : fderiv ℝ R 0 η = η) (hL : 0 < L)
    (hD2R : ‖fderiv ℝ (fderiv ℝ R) 0 η η‖ ≤ L * ‖η‖ ^ 2) :
    ∃ δ > 0, (∀ t : ℝ, |t| < δ → ‖t • η‖ < ε) ∧
      ∀ t : ℝ, |t| < δ → ‖R (t • η) - (x + t • η)‖ ≤ L * t ^ 2 * ‖η‖ ^ 2 := by
  by_cases hη0 : η = 0
  · refine ⟨1, zero_lt_one, fun t _ ↦ by simp [hη0, hε], fun t _ ↦ ?_⟩
    simp [hη0, hR0]
  · have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη0
    let v₂ : H := fderiv ℝ (fderiv ℝ R) 0 η η
    let q₂ : ℝ → H := fun s ↦ fderiv ℝ (fderiv ℝ R) (s • η) η η
    have hR_at0 : ContDiffAt ℝ 2 R 0 :=
      hR.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
    have hcont_D2 : ContinuousAt (fderiv ℝ (fderiv ℝ R)) 0 :=
      ((hR_at0.fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    have hline_cont : ContinuousAt (fun s : ℝ ↦ s • η) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hcomp_D2 : ContinuousAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ R) (s • η)) 0 :=
      ContinuousAt.comp (show ContinuousAt (fderiv ℝ (fderiv ℝ R)) ((0 : ℝ) • η) by
        simpa using hcont_D2) hline_cont
    have hq₂_cont : ContinuousAt q₂ 0 :=
      (ContinuousLinearMap.apply ℝ H η).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (H →L[ℝ] H) η).continuous.continuousAt.comp hcomp_D2)
    have hrad : 0 < (L / 2) * ‖η‖ ^ 2 := by positivity
    obtain ⟨δ₀, hδ₀, hosc⟩ := Metric.continuousAt_iff.mp hq₂_cont ((L / 2) * ‖η‖ ^ 2) hrad
    let δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
    have hball_mem : ∀ s : ℝ, |s| < δ → ‖s • η‖ < ε := fun s hs ↦ by
      have hs1 : |s| < 1 := lt_of_lt_of_le hs (min_le_right δ₀ 1)
      rw [norm_smul, Real.norm_eq_abs]
      calc |s| * ‖η‖ < 1 * ‖η‖ := mul_lt_mul_of_pos_right hs1 hη_pos
        _ = ‖η‖ := one_mul ‖η‖
        _ < ε := hη
    refine ⟨δ, hδ_pos, hball_mem, fun t ht ↦ ?_⟩
    let ψ₁ : ℝ → H := fun s ↦ fderiv ℝ R (s • η) η - η - s • v₂
    let ψ : ℝ → H := fun s ↦ R (s • η) - (x + s • η) - (s ^ 2 / 2) • v₂
    have hψ₁0 : ψ₁ 0 = 0 := by simp [ψ₁, hDR]
    have hψ0 : ψ 0 = 0 := by simp [ψ, hR0]
    have hderivs : ∀ s : ℝ, |s| < δ →
        HasDerivAt ψ₁ (q₂ s - v₂) s ∧ HasDerivAt ψ (ψ₁ s) s ∧
          ‖q₂ s - v₂‖ ≤ (L / 2) * ‖η‖ ^ 2 := fun s hs ↦ by
      have hs_ball : s • η ∈ Metric.ball (0 : H) ε := by
        simpa [Metric.mem_ball] using hball_mem s hs
      have hRs : ContDiffAt ℝ 2 R (s • η) :=
        hR.contDiffAt (Metric.isOpen_ball.mem_nhds hs_ball)
      have hray_s : HasDerivAt (fun u : ℝ ↦ u • η) η s := by
        simpa using (hasDerivAt_id s).smul_const η
      have hR_line : HasDerivAt (fun u : ℝ ↦ R (u • η)) (fderiv ℝ R (s • η) η) s :=
        (hRs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hray_s
      have hDR_diff : DifferentiableAt ℝ (fderiv ℝ R) (s • η) :=
        (hRs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hDR_line : HasDerivAt (fun u : ℝ ↦ fderiv ℝ R (u • η) η) (q₂ s) s :=
        (ContinuousLinearMap.apply ℝ H η).hasFDerivAt.comp_hasDerivAt s
          (hDR_diff.hasFDerivAt.comp_hasDerivAt s hray_s)
      have hv₂_ray : HasDerivAt (fun u : ℝ ↦ u • v₂) v₂ s := by
        simpa using (hasDerivAt_id s).smul_const v₂
      have hψ₁_d : HasDerivAt ψ₁ (q₂ s - v₂) s :=
        (hDR_line.sub_const η).sub hv₂_ray
      have hsq_d : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2 : ℝ) • v₂) (s • v₂) s := by
        have hsc : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          convert ((hasDerivAt_pow 2 s).div_const 2) using 1
          ring
        exact hsc.smul_const v₂
      have hψ_d : HasDerivAt ψ (ψ₁ s) s :=
        (hR_line.sub (hray_s.const_add x)).sub hsq_d
      have hs_δ₀ : dist s 0 < δ₀ := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hs (min_le_left δ₀ 1)
      have hq₂_bound : ‖q₂ s - v₂‖ ≤ (L / 2) * ‖η‖ ^ 2 := by
        have hlt := hosc hs_δ₀
        simpa only [dist_eq_norm, q₂, zero_smul, v₂] using hlt.le
      exact ⟨hψ₁_d, hψ_d, hq₂_bound⟩
    let I : Set ℝ := Set.uIcc 0 t
    have hI_lt : ∀ s ∈ I, |s| < δ := fun s hs ↦ lt_of_le_of_lt (abs_le_of_mem_uIcc_zero hs) ht
    have hψ₁_le : ∀ s ∈ I, ‖ψ₁ s‖ ≤ ((L / 2) * ‖η‖ ^ 2) * |t| := fun s hs ↦ by
      have hsub : Set.uIcc 0 s ⊆ I := uIcc_zero_subset hs
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ₁) (f' := fun u ↦ q₂ u - v₂) (s := Set.uIcc 0 s)
        (C := (L / 2) * ‖η‖ ^ 2)
        (fun u hu ↦ (hderivs u (hI_lt u (hsub hu))).1.hasDerivWithinAt)
        (fun u hu ↦ (hderivs u (hI_lt u (hsub hu))).2.2)
        (convex_uIcc_real 0 s) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [hψ₁0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      exact hmvt.trans
        (mul_le_mul_of_nonneg_left (abs_le_of_mem_uIcc_zero hs) (by positivity))
    have hψ_le : ‖ψ t‖ ≤ (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ) (f' := ψ₁) (s := I) (C := ((L / 2) * ‖η‖ ^ 2) * |t|)
        (fun s hs ↦ (hderivs s (hI_lt s hs)).2.1.hasDerivWithinAt)
        hψ₁_le (convex_uIcc_real 0 t) Set.left_mem_uIcc Set.right_mem_uIcc
      rw [hψ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      have hmul : ((L / 2) * ‖η‖ ^ 2) * |t| * |t| = (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by
        calc ((L / 2) * ‖η‖ ^ 2) * |t| * |t|
            = (L / 2) * (|t| * |t|) * ‖η‖ ^ 2 := by ring
          _ = (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by rw [← sq, sq_abs]
      exact hmvt.trans_eq hmul
    have hdecomp : R (t • η) - (x + t • η) = ψ t + (t ^ 2 / 2 : ℝ) • v₂ := by
      simp [ψ]
    rw [hdecomp]
    have hv₂_norm : ‖(t ^ 2 / 2 : ℝ) • v₂‖ ≤ (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (t ^ 2 / 2) * ‖v₂‖ ≤ (t ^ 2 / 2) * (L * ‖η‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hD2R (by positivity)
        _ = (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by ring
    calc ‖ψ t + (t ^ 2 / 2 : ℝ) • v₂‖
        ≤ ‖ψ t‖ + ‖(t ^ 2 / 2 : ℝ) • v₂‖ := norm_add_le _ _
      _ ≤ (L / 2) * t ^ 2 * ‖η‖ ^ 2 + (L / 2) * t ^ 2 * ‖η‖ ^ 2 := add_le_add hψ_le hv₂_norm
      _ = L * t ^ 2 * ‖η‖ ^ 2 := by ring

/-- **Ball-uniform $C^2$ quadratic retraction error bound**: if $R : H \to H$ on a real normed
space $H$ is $C^2$ on $B(0, \varepsilon)$ ($\varepsilon > 0$) with $R(0) = x$, then there exist a
radius $0 < r \le \varepsilon$ and a constant $C > 0$ such that every vector $v \in B(0, r)$
satisfying $D R(0)[v] = v$ obeys $\|R(v) - (x + v)\| \le C \|v\|^2$. -/
theorem uniform_quadratic_retraction_error_on_ball {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {R : H → H} {x : H} {ε : ℝ} (hε : 0 < ε)
    (hR : ContDiffOn ℝ 2 R (Metric.ball 0 ε)) (hR0 : R 0 = x) :
    ∃ r > 0, r ≤ ε ∧ ∃ C > 0, ∀ v ∈ Metric.ball (0 : H) r,
      fderiv ℝ R 0 v = v → ‖R v - (x + v)‖ ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨r, hr, hrε, L, hL, hD2⟩ := exists_secondDeriv_bound_of_contDiffOn hε hR
  refine ⟨r, hr, hrε, L, hL, fun v hv hDv ↦ ?_⟩
  have hv_norm : ‖v‖ < r := by simpa [Metric.mem_ball] using hv
  let φ₁ : ℝ → H := fun s ↦ fderiv ℝ R (s • v) v - v
  let φ : ℝ → H := fun s ↦ R (s • v) - (x + s • v)
  have hφ₁0 : φ₁ 0 = 0 := by simp [φ₁, hDv]
  have hφ0 : φ 0 = 0 := by simp [φ, hR0]
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ₁ (fderiv ℝ (fderiv ℝ R) (s • v) v v) s ∧
        HasDerivAt φ (φ₁ s) s ∧
        ‖fderiv ℝ (fderiv ℝ R) (s • v) v v‖ ≤ L * ‖v‖ ^ 2 := fun s hs ↦ by
    have hsv_r : s • v ∈ Metric.ball (0 : H) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) hs.2) hv_norm
    have hsv_ε : s • v ∈ Metric.ball (0 : H) ε := Metric.ball_subset_ball hrε hsv_r
    have hRs : ContDiffAt ℝ 2 R (s • v) :=
      hR.contDiffAt (Metric.isOpen_ball.mem_nhds hsv_ε)
    have hray : HasDerivAt (fun u : ℝ ↦ u • v) v s := by
      simpa using (hasDerivAt_id s).smul_const v
    have hR_line : HasDerivAt (fun u : ℝ ↦ R (u • v)) (fderiv ℝ R (s • v) v) s :=
      (hRs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s hray
    have hDR_diff : DifferentiableAt ℝ (fderiv ℝ R) (s • v) :=
      (hRs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hDR_line : HasDerivAt (fun u : ℝ ↦ fderiv ℝ R (u • v) v)
        (fderiv ℝ (fderiv ℝ R) (s • v) v v) s :=
      (ContinuousLinearMap.apply ℝ H v).hasFDerivAt.comp_hasDerivAt s
        (hDR_diff.hasFDerivAt.comp_hasDerivAt s hray)
    exact ⟨hDR_line.sub_const v, hR_line.sub (hray.const_add x), hD2 (s • v) hsv_r v⟩
  have hφ₁_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖φ₁ s‖ ≤ L * ‖v‖ ^ 2 := fun s hs ↦ by
    have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) 1 :=
      fun u hu ↦ ⟨hu.1, hu.2.trans hs.2⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ₁) (f' := fun u ↦ fderiv ℝ (fderiv ℝ R) (u • v) v v)
      (s := Set.Icc (0 : ℝ) s) (C := L * ‖v‖ ^ 2)
      (fun u hu ↦ (hseg u (hsub hu)).1.hasDerivWithinAt)
      (fun u hu ↦ (hseg u (hsub hu)).2.2)
      (convex_Icc 0 s) ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩
    rw [hφ₁0, sub_zero, sub_zero, Real.norm_of_nonneg hs.1] at hmvt
    exact hmvt.trans (mul_le_of_le_one_right (by positivity) hs.2)
  have hmvt_φ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := φ) (f' := φ₁) (s := Set.Icc (0 : ℝ) 1) (C := L * ‖v‖ ^ 2)
    (fun s hs ↦ (hseg s hs).2.1.hasDerivWithinAt) hφ₁_le
    (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [φ, hφ0] using hmvt_φ

/-- **Ball-uniform quadratic error of the Gram–Schmidt retraction on $S_K(E)$**: for every frame
$\Phi \in S_K(E)$, there exist $r > 0$ and $C > 0$ such that every tangent vector
$\eta \in T_\Phi S_K(E)$ with $\|\eta\|_{E^K} < r$ satisfies
$\|\mathrm{qfRetraction}(\Phi, \eta) - (\Phi + \eta)\|_{E^K} \le C \|\eta\|_{E^K}^2$. -/
theorem exists_qfRetraction_quadratic_error {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} {Φ : PiLp 2 (fun _ : Fin K ↦ E)}
    (hΦ : Φ ∈ stiefelSet E K) :
    ∃ r > 0, ∃ C > 0, ∀ η ∈ tangentSubmodule E K Φ, ‖η‖ < r →
      ‖qfRetraction Φ η - (Φ + η)‖ ≤ C * ‖η‖ ^ 2 := by
  have hopen : IsOpen ((fun v : PiLp 2 (fun _ : Fin K ↦ E) ↦ Φ + v) ⁻¹' fullRankSet E K) :=
    isOpen_fullRankSet.preimage (continuous_const.add continuous_id)
  have h0mem : (0 : PiLp 2 (fun _ : Fin K ↦ E)) ∈
      (fun v : PiLp 2 (fun _ : Fin K ↦ E) ↦ Φ + v) ⁻¹' fullRankSet E K := by
    simpa using stiefelSet_subset_fullRankSet hΦ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  have hsmooth : ContDiffOn ℝ 2 (qfRetraction Φ) (Metric.ball 0 ε) :=
    fun v hv ↦ (contDiffAt_qfRetraction (hball hv)).contDiffWithinAt
  obtain ⟨r, hr, _, C, hC, herr⟩ :=
    uniform_quadratic_retraction_error_on_ball hε hsmooth (qfRetraction_zero hΦ)
  refine ⟨r, hr, C, hC, fun η hη hηr ↦ ?_⟩
  exact herr η (by simpa [Metric.mem_ball] using hηr) (fderiv_qfRetraction_zero_apply hΦ hη)

end QuadraticRetractionError

end HilbertStiefel
