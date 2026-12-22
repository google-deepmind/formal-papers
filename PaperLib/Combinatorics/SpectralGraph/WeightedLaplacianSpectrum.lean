module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity.Finset

/-!
# Weighted Laplacian Spectrum, Connected Components, and Normalized Affinity

Spectral and combinatorial theory of the symmetric weighted graph Laplacian `S.outLaplacian`
(`D_S - S`) and the symmetric normalized affinity matrix `S.symNormAffinity` (`D_S⁻¹/² S D_S⁻¹/²`)
for real symmetric nonnegative weight matrices `S : Matrix V V ℝ`, building on
`PaperLib.Combinatorics.Digraph.WeightedLaplacian` and
`TauCeti.Analysis.Matrix.Eigenvalues.Basic`:

1. **Symmetry, Hermitian structure, and positive semidefiniteness**: `Matrix.isSymm_outLaplacian`,
   `Matrix.isHermitian_outLaplacian`, and `Matrix.posSemidef_outLaplacian`.
2. **Matrix Dirichlet trace identity**: `Matrix.trace_transpose_mul_outLaplacian_mul`, expressing
   `(Qᵀ * S.outLaplacian * Q).trace` for `Q : Matrix V (Fin c) ℝ` as half the `S`-weighted sum
   of squared Euclidean row differences.
3. **Nullspace and connected-component multiplicity**: `Matrix.outLaplacian_mulVec_eq_zero_iff_adj`,
   `Matrix.outLaplacian_mulVec_eq_zero_iff_reachable`, explicit component-indicator kernel basis
   `Matrix.outLaplacianKerBasis`,
   `Matrix.finrank_ker_toLin'_outLaplacian_eq_card_connectedComponent`,
   `Matrix.card_eigenvalues₀_eq_zero_outLaplacian_eq_card_connectedComponent`,
   `Matrix.rank_outLaplacian_eq_sub_card_connectedComponent`, and
   `Matrix.card_connectedComponent_eq_iff_rank_outLaplacian_eq`.
4. **Symmetric normalized affinity**: `Matrix.symNormAffinity`, `Matrix.isSymm_symNormAffinity`,
   `Matrix.symNormAffinity_nonneg`, `Matrix.symNormAffinity_eq_invSqrt_mul`, and
   `Matrix.symNormAffinity_eq_diagonal_mul`.
5. **Concrete `Fin 3` disconnected witness**: `Matrix.disconnectedWeighted3` with `2` connected
   components, zero-eigenvalue multiplicity `2`, and Laplacian rank `1`.

## Main declarations

- `Matrix.isSymm_outLaplacian`, `Matrix.isHermitian_outLaplacian`, `Matrix.posSemidef_outLaplacian`
- `Matrix.trace_transpose_mul_outLaplacian_mul`
- `Matrix.outLaplacian_mulVec_eq_zero_iff_adj`,
  `Matrix.outLaplacian_mulVec_eq_zero_iff_reachable`, `Matrix.outLaplacianKerBasis`,
  `Matrix.finrank_ker_toLin'_outLaplacian_eq_card_connectedComponent`,
  `Matrix.card_eigenvalues₀_eq_zero_outLaplacian_eq_card_connectedComponent`,
  `Matrix.rank_outLaplacian_eq_sub_card_connectedComponent`,
  `Matrix.card_connectedComponent_eq_iff_rank_outLaplacian_eq`
- `Matrix.symNormAffinity`, `Matrix.symNormAffinity_def`, `Matrix.symNormAffinity_apply`,
  `Matrix.isSymm_symNormAffinity`, `Matrix.symNormAffinity_nonneg`,
  `Matrix.eq_zero_of_outWeight_eq_zero`, `Matrix.symNormAffinity_eq_invSqrt_mul`,
  `Matrix.symNormAffinity_eq_diagonal_mul`
- `Matrix.disconnectedWeighted3`, `Matrix.disconnectedWeighted3_properties`

## References

* Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani, *A low-rank non-convex norm method for
  multiview graph clustering*, arXiv:2312.11157 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Symmetry, Hermitian property, positive semidefiniteness, and Dirichlet trace -/

section SymmetryAndTrace

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The out-Laplacian `S.outLaplacian` of a symmetric matrix `S` is symmetric. -/
theorem isSymm_outLaplacian {R : Type*} [AddCommGroup R] {S : Matrix V V R}
    (hS_symm : S.IsSymm) : S.outLaplacian.IsSymm :=
  (isSymm_outLaplacian_iff S).mpr hS_symm

/-- The out-Laplacian `S.outLaplacian` of a real symmetric matrix `S` is Hermitian. -/
theorem isHermitian_outLaplacian {S : Matrix V V ℝ} (hS_symm : S.IsSymm) :
    S.outLaplacian.IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_outLaplacian hS_symm)

/-- The out-Laplacian `S.outLaplacian` of a real symmetric nonnegative weight matrix `S` is
positive semidefinite. -/
theorem posSemidef_outLaplacian {S : Matrix V V ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) :
    S.outLaplacian.PosSemidef := by
  rw [← symOutLaplacian_eq_of_isSymm hS_symm]
  exact posSemidef_symOutLaplacian_of_isWeightBalanced hS_nonneg hS_symm.isWeightBalanced

/-- **Matrix Dirichlet trace identity**: for a real symmetric matrix `S` and any
`Q : Matrix V (Fin c) ℝ`, `(Qᵀ * S.outLaplacian * Q).trace` equals half the `S`-weighted sum
of squared Euclidean row differences `∑ k : Fin c, (Q i k - Q j k) ^ 2`. -/
theorem trace_transpose_mul_outLaplacian_mul {S : Matrix V V ℝ}
    (hS_symm : S.IsSymm) {c : ℕ} (Q : Matrix V (Fin c) ℝ) :
    (Qᵀ * S.outLaplacian * Q).trace =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, S i j * ∑ k : Fin c, (Q i k - Q j k) ^ 2 := by
  let qCol : Fin c → V → ℝ := fun k i ↦ Q i k
  have hdiag : ∀ k : Fin c,
      (Qᵀ * S.outLaplacian * Q) k k = qCol k ⬝ᵥ (S.outLaplacian *ᵥ qCol k) := fun k ↦ by
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, qCol]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hdiag,
    dotProduct_outLaplacian_mulVec_eq_dirichlet hS_symm.isWeightBalanced]
  rw [← Finset.mul_sum, one_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]

end SymmetryAndTrace

/-! ### Nullspace characterization and connected-component spectral multiplicity -/

section NullspaceAndComponents

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A vector `x : V → ℝ` lies in the right kernel of `S.outLaplacian` if and only if `x` agrees
on the endpoints of every edge of `S.supportDigraph.toSimpleGraphInclusive`. -/
theorem outLaplacian_mulVec_eq_zero_iff_adj {S : Matrix V V ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) (x : V → ℝ) :
    S.outLaplacian *ᵥ x = 0 ↔
      ∀ i j : V, S.supportDigraph.toSimpleGraphInclusive.Adj i j → x i = x j := by
  rw [← (posSemidef_outLaplacian hS_nonneg hS_symm).dotProduct_mulVec_zero_iff, star_trivial,
    dotProduct_outLaplacian_mulVec_eq_dirichlet hS_symm.isWeightBalanced, mul_eq_zero, inv_eq_zero,
    or_iff_right (by norm_num : (2 : ℝ) ≠ 0)]
  have hterm : ∀ i j : V, 0 ≤ S i j * (x i - x j) ^ 2 :=
    fun i j ↦ mul_nonneg (hS_nonneg i j) (sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm i j]
  simp_rw [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm _ j, Finset.mem_univ, forall_true_left,
    mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  refine ⟨fun h i j hadj ↦ ?_, fun h i j ↦ ?_⟩
  · have hpos : 0 < S i j := by
      rcases hadj.2 with hij | hji
      · exact hij
      · exact hS_symm.apply i j ▸ hji
    exact (h i j).resolve_left hpos.ne'
  · by_cases hij : i = j
    · exact Or.inr (congrArg x hij)
    · rcases eq_or_lt_of_le (hS_nonneg i j) with h0 | hpos
      · exact Or.inl h0.symm
      · exact Or.inr (h i j ⟨hij, Or.inl hpos⟩)

private lemma walk_eq_of_adj_eq {V : Type*} {G : SimpleGraph V} {x : V → ℝ}
    (hadj : ∀ u v, G.Adj u v → x u = x v) {u v : V} (w : G.Walk u v) : x u = x v := by
  induction w with
  | nil => rfl
  | cons hA _ ih => exact (hadj _ _ hA).trans ih

/-- **Nullspace characterization**: for a real symmetric nonnegative weight matrix `S`,
`S.outLaplacian *ᵥ x = 0` if and only if `x` is constant on every connected component of
`S.supportDigraph.toSimpleGraphInclusive`. -/
theorem outLaplacian_mulVec_eq_zero_iff_reachable {S : Matrix V V ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) (x : V → ℝ) :
    S.outLaplacian *ᵥ x = 0 ↔
      ∀ i j : V, S.supportDigraph.toSimpleGraphInclusive.Reachable i j → x i = x j := by
  rw [outLaplacian_mulVec_eq_zero_iff_adj hS_nonneg hS_symm]
  exact ⟨fun hadj _ _ ⟨w⟩ ↦ walk_eq_of_adj_eq hadj w,
    fun hreach _ _ hadj ↦ hreach _ _ hadj.reachable⟩

/-- Explicit basis of `LinearMap.ker (Matrix.toLin' S.outLaplacian)` formed by the component
indicator vectors `fun i ↦ if G.connectedComponentMk i = comp then 1 else 0` indexed by
`comp : G.ConnectedComponent` for `G := S.supportDigraph.toSimpleGraphInclusive`. -/
noncomputable def outLaplacianKerBasis {S : Matrix V V ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm)
    [DecidableEq S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent] :
    Module.Basis S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent ℝ
      (LinearMap.ker (Matrix.toLin' S.outLaplacian)) :=
  let bFun : S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent →
      LinearMap.ker (Matrix.toLin' S.outLaplacian) :=
    fun comp ↦ ⟨fun i ↦ if S.supportDigraph.toSimpleGraphInclusive.connectedComponentMk i = comp
        then (1 : ℝ) else 0, by
      rw [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply,
        outLaplacian_mulVec_eq_zero_iff_reachable hS_nonneg hS_symm]
      intro i j hreach
      rw [SimpleGraph.ConnectedComponent.sound hreach]⟩
  have hli : LinearIndependent ℝ bFun := by
    rw [Fintype.linearIndependent_iff]
    intro g hg comp
    rw [Subtype.ext_iff] at hg
    obtain ⟨i, rfl⟩ := Quot.exists_rep comp
    have hgi := congrFun hg i
    rw [AddSubmonoid.coe_finsetSum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hgi
    have hsingle : (∑ c, (g c • bFun c : LinearMap.ker (Matrix.toLin' S.outLaplacian)).val i) =
        g (S.supportDigraph.toSimpleGraphInclusive.connectedComponentMk i) := by
      simp only [bFun, SetLike.mk_smul_mk, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (S.supportDigraph.toSimpleGraphInclusive.connectedComponentMk i)]
      · simp
      · intro c _ hc
        simp [hc.symm]
      · intro hi
        exact absurd (Finset.mem_univ _) hi
    exact hsingle.symm.trans hgi
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range bFun) := by
    intro x _
    rw [Submodule.mem_span_range_iff_exists_fun]
    have hxker : S.outLaplacian *ᵥ x.val = 0 := by
      simpa only [LinearMap.mem_ker, toLin'_apply', mulVecLin_apply] using x.property
    let f : S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent → ℝ :=
      Quot.lift x.val
        ((outLaplacian_mulVec_eq_zero_iff_reachable hS_nonneg hS_symm x.val).mp hxker)
    refine ⟨f, ?_⟩
    ext i
    rw [AddSubmonoid.coe_finsetSum, Finset.sum_apply]
    simp only [bFun, SetLike.mk_smul_mk, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (S.supportDigraph.toSimpleGraphInclusive.connectedComponentMk i)]
    · simp only [↓reduceIte, mul_one]
      rfl
    · intro c _ hc
      simp [hc.symm]
    · intro hi
      exact absurd (Finset.mem_univ _) hi
  Module.Basis.mk hli hsp

/-- Coordinate evaluation of the component-indicator basis `Matrix.outLaplacianKerBasis`. -/
@[simp, grind =]
theorem outLaplacianKerBasis_apply {S : Matrix V V ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm)
    [DecidableEq S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent]
    (comp : S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent) (i : V) :
    (outLaplacianKerBasis hS_nonneg hS_symm comp : V → ℝ) i =
      if S.supportDigraph.toSimpleGraphInclusive.connectedComponentMk i = comp
        then (1 : ℝ) else 0 := by
  simp only [outLaplacianKerBasis, Module.Basis.coe_mk]

/-- **Zero-eigenvalue geometric multiplicity**: for a real symmetric nonnegative weight matrix `S`,
the nullspace dimension `Module.finrank ℝ (LinearMap.ker (Matrix.toLin' S.outLaplacian))` equals
the number of connected components of `S.supportDigraph.toSimpleGraphInclusive`. -/
theorem finrank_ker_toLin'_outLaplacian_eq_card_connectedComponent
    {S : Matrix V V ℝ} (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' S.outLaplacian)) =
      Fintype.card S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent := by
  classical
  rw [Module.finrank_eq_card_basis (outLaplacianKerBasis hS_nonneg hS_symm)]
  congr 1
  exact Subsingleton.elim _ _

private lemma rank_add_card_connectedComponent_eq_card
    {S : Matrix V V ℝ} (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) :
    S.outLaplacian.rank +
        Fintype.card S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent =
      Fintype.card V := by
  rw [← finrank_ker_toLin'_outLaplacian_eq_card_connectedComponent hS_nonneg hS_symm]
  have hrange : S.outLaplacian.rank =
      Module.finrank ℝ (LinearMap.range (Matrix.toLin' S.outLaplacian)) := by
    rw [Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin]
  rw [hrange]
  simpa only [Module.finrank_fintype_fun_eq_card] using
    (Matrix.toLin' S.outLaplacian).finrank_range_add_finrank_ker

/-- **Laplacian rank formula**: for a real symmetric nonnegative weight matrix `S`,
`S.outLaplacian.rank` equals `Fintype.card V` minus the number of connected components of
`S.supportDigraph.toSimpleGraphInclusive`. -/
theorem rank_outLaplacian_eq_sub_card_connectedComponent
    {S : Matrix V V ℝ} (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) :
    S.outLaplacian.rank =
      Fintype.card V - Fintype.card S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent := by
  have hker := rank_add_card_connectedComponent_eq_card hS_nonneg hS_symm
  omega

/-- **Zero-eigenvalue spectral multiplicity**: for a real symmetric nonnegative weight matrix `S`
with `hL := isHermitian_outLaplacian hS_symm`, the multiplicity of `0` in `hL.eigenvalues₀`
equals the number of connected components of `S.supportDigraph.toSimpleGraphInclusive`. -/
theorem card_eigenvalues₀_eq_zero_outLaplacian_eq_card_connectedComponent
    {S : Matrix V V ℝ} (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) :
    Fintype.card {i : Fin (Fintype.card V) //
      (isHermitian_outLaplacian hS_symm).eigenvalues₀ i = 0} =
      Fintype.card S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent := by
  let hL := isHermitian_outLaplacian hS_symm
  have hcompl : Fintype.card {i : Fin (Fintype.card V) // hL.eigenvalues₀ i ≠ 0} =
      Fintype.card V - Fintype.card {i : Fin (Fintype.card V) // hL.eigenvalues₀ i = 0} := by
    simpa only [Fintype.card_fin] using
      Fintype.card_subtype_compl (fun i : Fin (Fintype.card V) ↦ hL.eigenvalues₀ i = 0)
  have hle_eig : Fintype.card {i : Fin (Fintype.card V) // hL.eigenvalues₀ i = 0} ≤
      Fintype.card V := by
    simpa only [Fintype.card_fin] using
      Fintype.card_subtype_le (fun i : Fin (Fintype.card V) ↦ hL.eigenvalues₀ i = 0)
  have hnz : Fintype.card {i : Fin (Fintype.card V) // hL.eigenvalues₀ i ≠ 0} =
      S.outLaplacian.rank :=
    hL.rank_eq_card_non_zero_eigenvalues₀.symm
  have hker := rank_add_card_connectedComponent_eq_card hS_nonneg hS_symm
  omega

/-- **Connected-component count via Laplacian rank**: for any `c ≤ Fintype.card V`, the number
of connected components of `S.supportDigraph.toSimpleGraphInclusive` equals `c` if and only if
`S.outLaplacian.rank = Fintype.card V - c`. -/
theorem card_connectedComponent_eq_iff_rank_outLaplacian_eq
    {S : Matrix V V ℝ} (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm)
    {c : ℕ} (hc : c ≤ Fintype.card V) :
    Fintype.card S.supportDigraph.toSimpleGraphInclusive.ConnectedComponent = c ↔
      S.outLaplacian.rank = Fintype.card V - c := by
  have hker := rank_add_card_connectedComponent_eq_card hS_nonneg hS_symm
  omega

end NullspaceAndComponents

/-! ### Symmetric normalized affinity matrix -/

section SymNormAffinity

variable {V : Type*} [Fintype V]

/-- Symmetric normalized affinity matrix `D⁻¹/² S D⁻¹/²` with `(i, j)`-entry
`S i j / Real.sqrt (S.outWeight i * S.outWeight j)`. -/
noncomputable def symNormAffinity (S : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ S i j / Real.sqrt (S.outWeight i * S.outWeight j)

/-- Definitional unfolding of `Matrix.symNormAffinity`. -/
theorem symNormAffinity_def (S : Matrix V V ℝ) :
    S.symNormAffinity =
      Matrix.of fun i j ↦ S i j / Real.sqrt (S.outWeight i * S.outWeight j) :=
  rfl

/-- Entrywise evaluation of `Matrix.symNormAffinity`. -/
@[simp, grind =]
theorem symNormAffinity_apply (S : Matrix V V ℝ) (i j : V) :
    S.symNormAffinity i j = S i j / Real.sqrt (S.outWeight i * S.outWeight j) :=
  rfl

/-- The symmetric normalized affinity matrix of a symmetric matrix is symmetric. -/
theorem isSymm_symNormAffinity {S : Matrix V V ℝ} (hS_symm : S.IsSymm) :
    S.symNormAffinity.IsSymm := by
  ext i j
  simp only [transpose_apply, symNormAffinity_apply, hS_symm.apply i j,
    mul_comm (S.outWeight j)]

/-- The symmetric normalized affinity matrix of a nonnegative weight matrix is nonnegative. -/
theorem symNormAffinity_nonneg {S : Matrix V V ℝ} (hS_nonneg : S.IsNonnegWeightMatrix) :
    S.symNormAffinity.IsNonnegWeightMatrix := fun i j ↦ by
  rw [symNormAffinity_apply]
  exact div_nonneg (hS_nonneg i j) (Real.sqrt_nonneg _)

/-- In a nonnegative weight matrix, a vertex with zero out-weight has zero outgoing weights to
every vertex. -/
theorem eq_zero_of_outWeight_eq_zero {S : Matrix V V ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) {i : V} (hi : S.outWeight i = 0) (j : V) :
    S i j = 0 := by
  rw [outWeight_def] at hi
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hS_nonneg i k).mp hi j (Finset.mem_univ j)

/-- Entrywise factorization of `S.symNormAffinity` as
`(Real.sqrt (S.outWeight i))⁻¹ * S i j * (Real.sqrt (S.outWeight j))⁻¹` for a real symmetric
nonnegative weight matrix `S`, including zero-degree vertices where `S i j = 0`. -/
theorem symNormAffinity_eq_invSqrt_mul {S : Matrix V V ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) (i j : V) :
    S.symNormAffinity i j =
      (Real.sqrt (S.outWeight i))⁻¹ * S i j * (Real.sqrt (S.outWeight j))⁻¹ := by
  rw [symNormAffinity_apply]
  rcases eq_or_lt_of_le (outWeight_nonneg hS_nonneg i) with hi0 | hipos
  · have hij0 : S i j = 0 := eq_zero_of_outWeight_eq_zero hS_nonneg hi0.symm j
    simp [hij0]
  · rcases eq_or_lt_of_le (outWeight_nonneg hS_nonneg j) with hj0 | hjpos
    · have hij0 : S i j = 0 :=
        hS_symm.apply j i ▸ eq_zero_of_outWeight_eq_zero hS_nonneg hj0.symm i
      simp [hij0]
    · rw [Real.sqrt_mul hipos.le, div_eq_mul_inv, mul_inv]
      ring

/-- Matrix product form `D⁻¹/² * S * D⁻¹/²` of `Matrix.symNormAffinity` for a real symmetric
nonnegative weight matrix `S`. -/
theorem symNormAffinity_eq_diagonal_mul [DecidableEq V] {S : Matrix V V ℝ}
    (hS_nonneg : S.IsNonnegWeightMatrix) (hS_symm : S.IsSymm) :
    S.symNormAffinity =
      Matrix.diagonal (fun i ↦ (Real.sqrt (S.outWeight i))⁻¹) * S *
        Matrix.diagonal (fun j ↦ (Real.sqrt (S.outWeight j))⁻¹) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, symNormAffinity_eq_invSqrt_mul hS_nonneg hS_symm]

end SymNormAffinity

/-! ### Concrete `Fin 3` disconnected weighted similarity witness -/

section Witness

/-- Concrete `Fin 3` symmetric weighted similarity matrix with an undirected edge of weight `2`
between `0` and `1` and isolated vertex `2`. -/
def disconnectedWeighted3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 else 0

/-- Definitional unfolding of `Matrix.disconnectedWeighted3`. -/
theorem disconnectedWeighted3_def :
    disconnectedWeighted3 =
      Matrix.of fun i j ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.disconnectedWeighted3`. -/
@[simp, grind =]
theorem disconnectedWeighted3_apply (i j : Fin 3) :
    disconnectedWeighted3 i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 else 0 :=
  rfl

/-- Symmetry of `Matrix.disconnectedWeighted3`. -/
theorem disconnectedWeighted3_isSymm : disconnectedWeighted3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Concrete `Fin 3` witness verification: `disconnectedWeighted3` is nonnegative and symmetric,
its inclusive support graph has `2` connected components, its out-Laplacian has `2` zero
eigenvalues and rank `1`, and its symmetric normalized affinity satisfies `(0, 1) ↦ 1` and
`(0, 2) ↦ 0`. -/
theorem disconnectedWeighted3_properties :
    disconnectedWeighted3.IsNonnegWeightMatrix ∧
      disconnectedWeighted3.IsSymm ∧
      disconnectedWeighted3.outLaplacian.PosSemidef ∧
      Fintype.card
        disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.ConnectedComponent = 2 ∧
      Fintype.card {i : Fin (Fintype.card (Fin 3)) //
        (isHermitian_outLaplacian (S := disconnectedWeighted3)
          disconnectedWeighted3_isSymm).eigenvalues₀ i = 0} = 2 ∧
      disconnectedWeighted3.outLaplacian.rank = 1 ∧
      disconnectedWeighted3.symNormAffinity 0 1 = 1 ∧
      disconnectedWeighted3.symNormAffinity 0 2 = 0 := by
  have hnn : disconnectedWeighted3.IsNonnegWeightMatrix := fun i j ↦ by
    simp only [disconnectedWeighted3_apply]; split_ifs <;> norm_num
  have hsymm : disconnectedWeighted3.IsSymm := disconnectedWeighted3_isSymm
  have hpsd : disconnectedWeighted3.outLaplacian.PosSemidef :=
    posSemidef_outLaplacian hnn hsymm
  have hadj_iff : ∀ u v : Fin 3,
      disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.Adj u v ↔
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
    intro u v
    change (u ≠ v ∧ (0 < disconnectedWeighted3 u v ∨ 0 < disconnectedWeighted3 v u)) ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
    fin_cases u <;> fin_cases v <;> simp
  have hreach_walk : ∀ {u v : Fin 3},
      disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.Walk u v → (u = 2 ↔ v = 2) := by
    intro u v w
    induction w with
    | nil => rfl
    | cons hab _ ih =>
      rcases (hadj_iff _ _).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [Fin.reduceEq] at ih ⊢
          exact ih
  have hreach_iff : ∀ u v : Fin 3,
      disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.Reachable u v →
        (u = 2 ↔ v = 2) :=
    fun _ _ ⟨w⟩ ↦ hreach_walk w
  have h01 :
      disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.connectedComponentMk 0 =
        disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.connectedComponentMk 1 :=
    SimpleGraph.ConnectedComponent.sound ((hadj_iff 0 1).mpr (Or.inl ⟨rfl, rfl⟩)).reachable
  let e :
      disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.ConnectedComponent ≃ Fin 2 :=
    { toFun := Quot.lift (fun v : Fin 3 ↦ if v = 2 then (1 : Fin 2) else 0) (fun u v h ↦ by
        simp only [hreach_iff u v h])
      invFun :=
        ![disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.connectedComponentMk 0,
          disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.connectedComponentMk 2]
      left_inv := fun c ↦ by
        refine Quot.inductionOn c fun v ↦ ?_
        fin_cases v
        · rfl
        · exact h01
        · rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  have hcomp : Fintype.card
      disconnectedWeighted3.supportDigraph.toSimpleGraphInclusive.ConnectedComponent = 2 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  have heig : Fintype.card {i : Fin (Fintype.card (Fin 3)) //
      (isHermitian_outLaplacian (S := disconnectedWeighted3)
        disconnectedWeighted3_isSymm).eigenvalues₀ i = 0} = 2 := by
    simpa only [hcomp] using
      card_eigenvalues₀_eq_zero_outLaplacian_eq_card_connectedComponent hnn hsymm
  have hrank : disconnectedWeighted3.outLaplacian.rank = 1 := by
    rw [rank_outLaplacian_eq_sub_card_connectedComponent hnn hsymm, Fintype.card_fin, hcomp]
  have hw0 : disconnectedWeighted3.outWeight 0 = 2 := by
    rw [outWeight_def, Fin.sum_univ_three]; simp
  have hw1 : disconnectedWeighted3.outWeight 1 = 2 := by
    rw [outWeight_def, Fin.sum_univ_three]; simp
  have haff01 : disconnectedWeighted3.symNormAffinity 0 1 = 1 := by
    rw [symNormAffinity_apply, hw0, hw1, disconnectedWeighted3_apply]
    simp only [true_and, true_or, ↓reduceIte]
    rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), div_self (by norm_num)]
  have haff02 : disconnectedWeighted3.symNormAffinity 0 2 = 0 := by
    rw [symNormAffinity_apply, disconnectedWeighted3_apply]
    norm_num
  exact ⟨hnn, hsymm, hpsd, hcomp, heig, hrank, haff01, haff02⟩

end Witness

end Matrix
