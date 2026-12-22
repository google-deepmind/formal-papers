/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.InForest
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.RingTheory.GeneralizedInverse.Drazin
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import PaperLib.LinearAlgebra.Matrix.NonsymmetricLaplacian.Semiconvergence
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Nonsymmetric Laplacian Matrices, Singular M-Matrices, and the Chebotarev--Agaev Nullity Theorem

This module develops real nonsymmetric (directed) Laplacian matrices $L \in M_n(\mathbb{R})$
($L_{ij} \le 0$ for $j \ne i$ and $\sum_j L_{ij} = 0$), their correspondence with weighted digraph
out-Laplacians and row-stochastic matrices, their singular $M$-matrix and Ger\v{s}gorin positivity
properties, their index-$1$ semisimplicity at $0$, and Chebotarev and Agaev's theorem equating the
algebraic and geometric multiplicity of $0$ with the in-forest dimension of the associated digraph:

1. **Nonsymmetric Laplacian matrices and digraph/stochastic bridges**
   (`PaperLib.Matrix.IsLaplacianMatrix`, `PaperLib.Matrix.offDiagWeightMatrix`,
   `PaperLib.Matrix.laplacianDigraph`): characterization via `Matrix.IsZMatrix` and zero row
   sums, convexity, bijective correspondence with loopless nonnegative arc-weight matrices via
   `Matrix.outLaplacian`, and representation $L = \alpha(I - P)$ for $\alpha > 0$ and a
   positive-diagonal semiconvergent row-stochastic matrix $P$.
2. **Singular $M$-matrix structure, strict positive real part, and index-$1$ semisimplicity**
   (`PaperLib.Matrix.IsLaplacianMatrix.isSingularMMatrix`,
   `PaperLib.Matrix.IsLaplacianMatrix.re_pos_of_ne_zero_of_mulVec_eq_smul`,
   `PaperLib.Matrix.IsLaplacianMatrix.rank_sq_eq`,
   `PaperLib.Matrix.IsLaplacianMatrix.maxGenEigenspace_zero_eq_eigenspace`): every nonempty
   Laplacian matrix is a singular $M$-matrix, every nonzero complex eigenvalue has strictly positive
   real part, and $\mathrm{rank}(L^2) = \mathrm{rank}(L)$ (`IsGroupInvertible L`,
   `drazinIndex L ≤ 1`), so $0$ is a semisimple eigenvalue.
3. **Chebotarev--Agaev In-Forest Multiplicity Theorem**
   (`PaperLib.Matrix.IsLaplacianMatrix.const_on_sink_scc_of_mulVec_eq_zero`,
   `PaperLib.Matrix.IsLaplacianMatrix.eq_zero_of_mulVec_eq_zero_of_zero_on_sink_scc`,
   `PaperLib.Matrix.IsLaplacianMatrix.kerEquivSinkSCC`,
   `PaperLib.Matrix.IsLaplacianMatrix.finrank_ker_eq_inForestDim`,
   `PaperLib.Matrix.IsLaplacianMatrix.rank_eq_card_sub_inForestDim`,
   `PaperLib.Matrix.IsLaplacianMatrix.rootMultiplicity_zero_charpoly_eq_inForestDim`): harmonic
   extension from sink strongly connected components via $P^\infty$ defines a canonical linear
   equivalence $\ker L \simeq \mathbb{R}^{\mathrm{SinkSCC}(\Gamma)}$, proving
   $\dim \ker L = m_L(0) = d(\Gamma)$ and $\mathrm{rank}(L) = |V| - d(\Gamma)$.
4. **Concrete `Fin 3` witnesses**: internal non-vacuity and sharpness checks on `Fin 3`
   separating converging-star ($m_L(0) = 1$) and diverging-star ($m_L(0) = 2$) Laplacians.

## Main definitions

* `PaperLib.Matrix.IsLaplacianMatrix`: predicate asserting off-diagonal nonpositivity and zero row
  sums.
* `PaperLib.Matrix.offDiagWeightMatrix`: loopless off-diagonal weight matrix recovered from $-L$.
* `PaperLib.Matrix.laplacianDigraph`: associated loopless directed graph of negative off-diagonal
  entries.

## Main results

* `PaperLib.Matrix.isLaplacianMatrix_def`, `PaperLib.Matrix.isLaplacianMatrix_iff`,
  `PaperLib.Matrix.IsLaplacianMatrix.isZMatrix`, `PaperLib.Matrix.IsLaplacianMatrix.rowSum_eq_zero`,
  `PaperLib.Matrix.IsLaplacianMatrix.offDiag_nonpos`,
  `PaperLib.Matrix.IsLaplacianMatrix.diag_eq_neg_sum_erase`,
  `PaperLib.Matrix.IsLaplacianMatrix.diag_nonneg`, `PaperLib.Matrix.convex_isLaplacianMatrix`,
  `PaperLib.Matrix.IsLaplacianMatrix.outLaplacian_offDiagWeightMatrix`,
  `PaperLib.Matrix.isLaplacianMatrix_outLaplacian`,
  `PaperLib.Matrix.isLaplacianMatrix_smul_one_sub_of_mem_rowStochastic`,
  `PaperLib.Matrix.IsLaplacianMatrix.exists_pos_smul_one_sub_mem_rowStochastic`.
* `PaperLib.Matrix.IsLaplacianMatrix.isSingularMMatrix`,
  `PaperLib.Matrix.IsLaplacianMatrix.isMMatrix`,
  `PaperLib.Matrix.IsLaplacianMatrix.re_pos_of_ne_zero_of_mulVec_eq_smul`,
  `PaperLib.Matrix.IsLaplacianMatrix.rank_sq_eq`,
  `PaperLib.Matrix.IsLaplacianMatrix.isGroupInvertible`,
  `PaperLib.Matrix.IsLaplacianMatrix.drazinIndex_le_one`,
  `PaperLib.Matrix.IsLaplacianMatrix.maxGenEigenspace_zero_eq_eigenspace`,
  `PaperLib.Matrix.rootMultiplicity_charpoly_eq_finrank_eigenspace_of_rank_sq_eq`.
* `PaperLib.Matrix.IsLaplacianMatrix.const_on_sink_scc_of_mulVec_eq_zero`,
  `PaperLib.Matrix.IsLaplacianMatrix.eq_zero_of_mulVec_eq_zero_of_zero_on_sink_scc`,
  `PaperLib.Matrix.IsLaplacianMatrix.kerEquivSinkSCC`,
  `PaperLib.Matrix.IsLaplacianMatrix.finrank_ker_eq_inForestDim`,
  `PaperLib.Matrix.IsLaplacianMatrix.rank_eq_card_sub_inForestDim`,
  `PaperLib.Matrix.IsLaplacianMatrix.rootMultiplicity_zero_charpoly_eq_inForestDim`,
  `PaperLib.Matrix.IsLaplacianMatrix.rootMultiplicity_zero_charpoly_complex_eq_inForestDim`.

## References

* Pavel Chebotarev and Rafig Agaev, *Forest matrices around the Laplacian matrix*,
  Linear Algebra and its Applications 356 (2002), 253--274,
  `doi:10.1016/s0024-3795(02)00388-9`.
* Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  Classics in Applied Mathematics 9, SIAM, 1994, `doi:10.1137/1.9781611971262`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, `doi:10.1017/cbo9781139020411`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Relation

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Nonsymmetric Laplacian matrices and digraph/stochastic bridges -/

section Defs

variable {n : Type*} [Fintype n]

/-- A real square matrix $L$ is a *(nonsymmetric) Laplacian matrix* if its off-diagonal entries are
nonpositive (`L.IsZMatrix`) and every row sums to zero. -/
@[expose] def IsLaplacianMatrix (L : Matrix n n ℝ) : Prop :=
  L.IsZMatrix ∧ ∀ i : n, ∑ j : n, L i j = 0

/-- Definitional unfolding of `PaperLib.Matrix.IsLaplacianMatrix`. -/
theorem isLaplacianMatrix_def (L : Matrix n n ℝ) :
    IsLaplacianMatrix L = (L.IsZMatrix ∧ ∀ i : n, ∑ j : n, L i j = 0) := rfl

/-- Characterization of `PaperLib.Matrix.IsLaplacianMatrix`. -/
theorem isLaplacianMatrix_iff {L : Matrix n n ℝ} :
    IsLaplacianMatrix L ↔ (∀ i j : n, i ≠ j → L i j ≤ 0) ∧ ∀ i : n, ∑ j : n, L i j = 0 :=
  and_congr_left' isZMatrix_iff

/-- Every Laplacian matrix is a $Z$-matrix. -/
theorem IsLaplacianMatrix.isZMatrix {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) :
    L.IsZMatrix := hL.1

/-- Every row of a Laplacian matrix sums to zero. -/
theorem IsLaplacianMatrix.rowSum_eq_zero {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) (i : n) :
    ∑ j : n, L i j = 0 := hL.2 i

/-- Every off-diagonal entry of a Laplacian matrix is nonpositive. -/
theorem IsLaplacianMatrix.offDiag_nonpos {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) {i j : n}
    (hij : i ≠ j) : L i j ≤ 0 := hL.1.offDiag_nonpos hij

/-- Each diagonal entry of a Laplacian matrix equals minus the sum of the off-diagonal entries in
that row. -/
theorem IsLaplacianMatrix.diag_eq_neg_sum_erase [DecidableEq n] {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) (i : n) :
    L i i = -∑ j ∈ Finset.univ.erase i, L i j := by
  have hsum := hL.rowSum_eq_zero i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  linarith

/-- Every diagonal entry of a Laplacian matrix is nonnegative. -/
theorem IsLaplacianMatrix.diag_nonneg {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) (i : n) :
    0 ≤ L i i := by
  classical
  rw [hL.diag_eq_neg_sum_erase i, Left.nonneg_neg_iff]
  exact Finset.sum_nonpos fun j hj ↦ hL.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm

/-- The zero matrix is a Laplacian matrix. -/
@[simp] theorem isLaplacianMatrix_zero : IsLaplacianMatrix (0 : Matrix n n ℝ) :=
  ⟨isZMatrix_zero, fun _ ↦ by simp⟩

/-- Sums of Laplacian matrices are Laplacian matrices. -/
theorem IsLaplacianMatrix.add {L₁ L₂ : Matrix n n ℝ} (h₁ : IsLaplacianMatrix L₁)
    (h₂ : IsLaplacianMatrix L₂) : IsLaplacianMatrix (L₁ + L₂) :=
  ⟨h₁.1.add h₂.1, fun i ↦ by simp [Finset.sum_add_distrib, h₁.rowSum_eq_zero, h₂.rowSum_eq_zero]⟩

/-- Nonnegative scalar multiples of Laplacian matrices are Laplacian matrices. -/
theorem IsLaplacianMatrix.smul {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) {c : ℝ}
    (hc : 0 ≤ c) : IsLaplacianMatrix (c • L) :=
  ⟨hL.1.smul_of_nonneg hc, fun i ↦ by simp [← Finset.mul_sum, hL.rowSum_eq_zero]⟩

/-- The set of real Laplacian matrices on `n` is convex. -/
theorem convex_isLaplacianMatrix : Convex ℝ {L : Matrix n n ℝ | IsLaplacianMatrix L} :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦ (h₁.smul ha).add (h₂.smul hb)

/-- Principal reindexing along a bijection preserves `IsLaplacianMatrix`. -/
theorem IsLaplacianMatrix.submatrix_equiv {m : Type*} [Fintype m] {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) (e : m ≃ n) : IsLaplacianMatrix (L.submatrix e e) := by
  refine ⟨hL.1.submatrix_of_injective e.injective, fun i ↦ ?_⟩
  simpa [submatrix_apply] using Equiv.sum_comp e (fun j ↦ L (e i) j) |>.trans
    (hL.rowSum_eq_zero (e i))

/-- Every constant vector lies in the right kernel of a Laplacian matrix. -/
theorem IsLaplacianMatrix.mulVec_const {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) (c : ℝ) :
    L *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp [mulVec, dotProduct, ← Finset.sum_mul, hL.rowSum_eq_zero i]

end Defs

section Bridges

variable {n : Type*}

/-- The loopless off-diagonal weight matrix $W$ recovered from a matrix $L$ by $W_{ii} = 0$ and
$W_{ij} = -L_{ij}$ for $i \ne j$. -/
@[expose] def offDiagWeightMatrix [DecidableEq n] (L : Matrix n n ℝ) : Matrix n n ℝ :=
  _root_.Matrix.of fun i j ↦ if i = j then 0 else -L i j

/-- Definitional unfolding of `PaperLib.Matrix.offDiagWeightMatrix`. -/
theorem offDiagWeightMatrix_def [DecidableEq n] (L : Matrix n n ℝ) :
    offDiagWeightMatrix L = _root_.Matrix.of fun i j ↦ if i = j then 0 else -L i j := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.offDiagWeightMatrix`. -/
theorem offDiagWeightMatrix_apply [DecidableEq n] (L : Matrix n n ℝ) (i j : n) :
    offDiagWeightMatrix L i j = if i = j then 0 else -L i j := rfl

/-- Diagonal entries of `PaperLib.Matrix.offDiagWeightMatrix` vanish. -/
@[simp] theorem offDiagWeightMatrix_diag [DecidableEq n] (L : Matrix n n ℝ) (i : n) :
    offDiagWeightMatrix L i i = 0 := by simp [offDiagWeightMatrix_apply]

/-- Off-diagonal entries of `PaperLib.Matrix.offDiagWeightMatrix` equal $-L_{ij}$. -/
@[simp] theorem offDiagWeightMatrix_apply_of_ne [DecidableEq n] (L : Matrix n n ℝ) {i j : n}
    (hij : i ≠ j) : offDiagWeightMatrix L i j = -L i j := by simp [offDiagWeightMatrix_apply, hij]

/-- The loopless weighted digraph associated with a Laplacian matrix $L$: an arc $(i, j)$ exists
precisely when $i \ne j$ and $L_{ij} < 0$. -/
@[expose] def laplacianDigraph (L : Matrix n n ℝ) : Digraph n where
  Adj i j := i ≠ j ∧ L i j < 0

/-- Definitional unfolding of `PaperLib.Matrix.laplacianDigraph`. -/
theorem laplacianDigraph_def (L : Matrix n n ℝ) :
    laplacianDigraph L = { Adj := fun i j ↦ i ≠ j ∧ L i j < 0 } := rfl

/-- Adjacency characterization for `PaperLib.Matrix.laplacianDigraph`. -/
theorem laplacianDigraph_adj_iff (L : Matrix n n ℝ) (i j : n) :
    (laplacianDigraph L).Adj i j ↔ i ≠ j ∧ L i j < 0 := Iff.rfl

/-- `PaperLib.Matrix.laplacianDigraph L` is always loopless. -/
theorem isLoopless_laplacianDigraph (L : Matrix n n ℝ) : (laplacianDigraph L).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- `laplacianDigraph L` coincides with `(offDiagWeightMatrix L).supportDigraph`. -/
theorem laplacianDigraph_eq_supportDigraph_offDiagWeightMatrix [DecidableEq n]
    (L : Matrix n n ℝ) : laplacianDigraph L = (offDiagWeightMatrix L).supportDigraph := by
  ext i j
  by_cases h : i = j <;> simp [laplacianDigraph_adj_iff, supportDigraph_def, h]

/-- For any Laplacian matrix $L$, the out-Laplacian of `offDiagWeightMatrix L` recovers $L$. -/
theorem IsLaplacianMatrix.outLaplacian_offDiagWeightMatrix [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) :
    (offDiagWeightMatrix L).outLaplacian = L := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [outLaplacian_diag, offDiagWeightMatrix_diag, sub_zero, outWeight_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), offDiagWeightMatrix_diag, zero_add,
      hL.diag_eq_neg_sum_erase i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [offDiagWeightMatrix_apply_of_ne L (Finset.ne_of_mem_erase hk).symm]
  · rw [outLaplacian_apply_of_ne _ hij, offDiagWeightMatrix_apply_of_ne L hij, neg_neg]

/-- For any matrix $A$ with nonnegative off-diagonal entries, `A.outLaplacian` is a Laplacian
matrix. -/
theorem isLaplacianMatrix_outLaplacian [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : ∀ i j : n, i ≠ j → 0 ≤ A i j) : IsLaplacianMatrix A.outLaplacian := by
  refine ⟨isZMatrix_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · rw [outLaplacian_apply_of_ne _ hij]
    linarith [hA i j hij]
  · have h1 := A.outLaplacian_mulVec_const 1
    simpa [mulVec, dotProduct] using congrFun h1 i

/-- For any $\alpha \ge 0$ and row-stochastic matrix $P$, $\alpha(I - P)$ is a Laplacian matrix. -/
theorem isLaplacianMatrix_smul_one_sub_of_mem_rowStochastic [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P ∈ rowStochastic ℝ n) {α : ℝ} (hα : 0 ≤ α) :
    IsLaplacianMatrix (α • (1 - P)) := by
  refine IsLaplacianMatrix.smul ⟨isZMatrix_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩ hα
  · change (1 : Matrix n n ℝ) i j - P i j ≤ 0
    rw [one_apply_ne hij, zero_sub]
    exact neg_nonpos.mpr (nonneg_of_mem_rowStochastic hP)
  · have h1 : ∑ x : n, (1 : Matrix n n ℝ) i x = 1 :=
      sum_row_of_mem_rowStochastic (Submonoid.one_mem (rowStochastic ℝ n)) i
    change ∑ x : n, ((1 : Matrix n n ℝ) i x - P i x) = 0
    rw [Finset.sum_sub_distrib, h1, sum_row_of_mem_rowStochastic hP i, sub_self]

/-- Every Laplacian matrix $L$ can be written as $L = \alpha(I - P)$ for some $\alpha > 0$ and
some row-stochastic matrix $P$ with strictly positive diagonal (hence semiconvergent). -/
theorem IsLaplacianMatrix.exists_pos_smul_one_sub_mem_rowStochastic [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) :
    ∃ α : ℝ, 0 < α ∧ ∃ P : Matrix n n ℝ, P ∈ rowStochastic ℝ n ∧
      (∀ i : n, 0 < P i i) ∧ L = α • (1 - P) := by
  rcases isEmpty_or_nonempty n with hemp | hne
  · refine ⟨1, zero_lt_one, 1, Submonoid.one_mem _, fun i ↦ isEmptyElim i, ?_⟩
    exact Subsingleton.elim _ _
  · obtain ⟨i₀⟩ := hne
    have hne_univ : (Finset.univ : Finset n).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    set α : ℝ := 1 + Finset.univ.sup' hne_univ (fun i : n ↦ L i i)
    have hsup_nn : 0 ≤ Finset.univ.sup' hne_univ (fun i : n ↦ L i i) :=
      (hL.diag_nonneg i₀).trans (Finset.le_sup' (fun i : n ↦ L i i) (Finset.mem_univ i₀))
    have hα_pos : 0 < α := add_pos_of_pos_of_nonneg zero_lt_one hsup_nn
    set P : Matrix n n ℝ := 1 - α⁻¹ • L
    have hdiag : ∀ i : n, 0 < P i i := fun i ↦ by
      have hle : L i i ≤ Finset.univ.sup' hne_univ (fun k : n ↦ L k k) :=
        Finset.le_sup' (fun k : n ↦ L k k) (Finset.mem_univ i)
      have hlt : L i i < α := by change L i i < 1 + _; linarith
      have hdiv : α⁻¹ * L i i < 1 := by
        rw [inv_mul_lt_iff₀ hα_pos, mul_one]; exact hlt
      change 0 < (1 : Matrix n n ℝ) i i - α⁻¹ * L i i
      rw [one_apply_eq]; linarith
    have hst : P ∈ rowStochastic ℝ n := by
      rw [mem_rowStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij; exact (hdiag i).le
        · change 0 ≤ (1 : Matrix n n ℝ) i j - α⁻¹ * L i j
          rw [one_apply_ne hij, zero_sub]
          exact Left.nonneg_neg_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα_pos.le) (hL.offDiag_nonpos hij))
      · have h1 : ∑ x : n, (1 : Matrix n n ℝ) i x = 1 :=
          sum_row_of_mem_rowStochastic (Submonoid.one_mem (rowStochastic ℝ n)) i
        change ∑ x : n, ((1 : Matrix n n ℝ) i x - α⁻¹ * L i x) = 1
        rw [Finset.sum_sub_distrib, h1, ← Finset.mul_sum, hL.rowSum_eq_zero i, mul_zero, sub_zero]
    refine ⟨α, hα_pos, P, hst, hdiag, ?_⟩
    ext i j
    simp [P, mul_inv_cancel_left₀ hα_pos.ne']

end Bridges

/-! ### 2. Singular $M$-matrix structure, Geršgorin positivity, and index-$1$ semisimplicity -/

section SpectralFoundations

variable {n : Type*} [Fintype n]

/-- Every Laplacian matrix on a nonempty finite index type is a singular $M$-matrix. -/
theorem IsLaplacianMatrix.isSingularMMatrix [DecidableEq n] [Nonempty n] {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) : L.IsSingularMMatrix :=
  hL.isZMatrix.isSingularMMatrix_of_exists_pos_mulVec_eq_zero ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one,
    hL.mulVec_const 1⟩

/-- Every Laplacian matrix is an $M$-matrix. -/
theorem IsLaplacianMatrix.isMMatrix [DecidableEq n] {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) :
    L.IsMMatrix := by
  rcases isEmpty_or_nonempty n with hemp | hne
  · rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
    refine ⟨hL.isZMatrix, fun c _ ↦ ?_⟩
    rw [isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix]
    exact ⟨isZMatrix_iff.mpr fun i ↦ isEmptyElim i,
      fun s ↦ by simp [Finset.eq_empty_of_isEmpty s]⟩
  · exact @IsSingularMMatrix.isMMatrix _ _ _ _ (@IsLaplacianMatrix.isSingularMMatrix _ _ _ hne _ hL)

/-- **Strict positivity of nonzero Laplacian eigenvalues**: every nonzero complex eigenvalue
$\mu \ne 0$ of a real Laplacian matrix $L$ satisfies $0 < \mathrm{Re}(\mu)$. -/
theorem IsLaplacianMatrix.re_pos_of_ne_zero_of_mulVec_eq_smul {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) {μ : ℂ} (hμ0 : μ ≠ 0) {v : n → ℂ} (hv : v ≠ 0)
    (heig : L.map Complex.ofReal *ᵥ v = μ • v) : 0 < μ.re := by
  classical
  have hhas : Module.End.HasEigenvalue (L.map Complex.ofReal).toLin' μ := by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨v, by simpa [Module.End.mem_eigenspace_iff] using heig, hv⟩
  obtain ⟨i, hi_ball⟩ := _root_.eigenvalue_mem_ball hhas
  rw [Metric.mem_closedBall, Complex.dist_eq, _root_.Matrix.map_apply] at hi_ball
  have hrad : ∑ j ∈ Finset.univ.erase i, ‖(L.map Complex.ofReal) i j‖ = L i i := by
    calc ∑ j ∈ Finset.univ.erase i, ‖(L.map Complex.ofReal) i j‖
        = ∑ j ∈ Finset.univ.erase i, (-L i j) := Finset.sum_congr rfl fun j hj ↦ by
            rw [_root_.Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonpos (hL.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm)]
      _ = -∑ j ∈ Finset.univ.erase i, L i j := Finset.sum_neg_distrib _
      _ = L i i := (hL.diag_eq_neg_sum_erase i).symm
  rw [hrad] at hi_ball
  have hsq : ‖μ - (L i i : ℂ)‖ ^ 2 ≤ (L i i) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hi_ball 2
  have hexp : ‖μ - (L i i : ℂ)‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 - 2 * L i i * μ.re + (L i i) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hpos_norm : 0 < μ.re ^ 2 + μ.im ^ 2 := by
    have : 0 < ‖μ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hμ0)
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at this
  have hprod_pos : 0 < 2 * L i i * μ.re := by linarith
  have hdiag_nn : 0 ≤ L i i := hL.diag_nonneg i
  have hdiag_pos : 0 < L i i := by
    by_contra hle0
    have heq0 : L i i = 0 := le_antisymm (not_lt.mp hle0) hdiag_nn
    rw [heq0] at hprod_pos; norm_num at hprod_pos
  nlinarith

/-- **Index-$1$ rank identity for Laplacian matrices**: $\mathrm{rank}(L^2) = \mathrm{rank}(L)$. -/
theorem IsLaplacianMatrix.rank_sq_eq [DecidableEq n] {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) :
    (L ^ 2).rank = L.rank := by
  obtain ⟨α, hα, P, hP, _, rfl⟩ := hL.exists_pos_smul_one_sub_mem_rowStochastic
  rw [smul_pow,
    _root_.Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero 2 hα.ne')),
    _root_.Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_iff_ne_zero.mpr hα.ne')]
  exact rank_one_sub_sq_eq_of_mem_rowStochastic hP

/-- Every Laplacian matrix is group-invertible (`IsGroupInvertible L`). -/
theorem IsLaplacianMatrix.isGroupInvertible [DecidableEq n] {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) :
    IsGroupInvertible L :=
  isGroupInvertible_iff_rank_eq_rank_pow_two.mpr hL.rank_sq_eq.symm

/-- Every Laplacian matrix has Drazin index at most $1$. -/
theorem IsLaplacianMatrix.drazinIndex_le_one [DecidableEq n] {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) :
    drazinIndex L ≤ 1 := by
  have hgrp := hL.isGroupInvertible
  exact hgrp.isDrazinInvertible.isDrazinInverseOf_iff_drazinIndex_le.mp
    (IsGroupInvertible.isDrazinInverseOf_drazinInverse hgrp)

/-- General rank-stabilization criterion for semisimplicity of an eigenvalue $\mu$ of a matrix $A$
over a field $K$: if $\mathrm{rank}((\mu I - A)^2) = \mathrm{rank}(\mu I - A)$, then
`Module.End.maxGenEigenspace A.toLin' μ = Module.End.eigenspace A.toLin' μ` and the algebraic
multiplicity `A.charpoly.rootMultiplicity μ` equals the geometric multiplicity
`Module.finrank K (Module.End.eigenspace A.toLin' μ)`. -/
theorem rootMultiplicity_charpoly_eq_finrank_eigenspace_of_rank_sq_eq [DecidableEq n] {K : Type*}
    [Field K] {A : Matrix n n K} {μ : K}
    (hrank : ((μ • (1 : Matrix n n K) - A) ^ 2).rank = (μ • (1 : Matrix n n K) - A).rank) :
    Module.End.maxGenEigenspace A.toLin' μ = Module.End.eigenspace A.toLin' μ ∧
      A.charpoly.rootMultiplicity μ = Module.finrank K (Module.End.eigenspace A.toLin' μ) := by
  set B := μ • (1 : Matrix n n K) - A
  have hle : LinearMap.ker B.mulVecLin ≤ LinearMap.ker (B ^ 2).mulVecLin := fun u hu ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
    rw [sq, ← mulVec_mulVec, hu, mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (B ^ 2).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hfin : Module.finrank K (LinearMap.ker B.mulVecLin) =
      Module.finrank K (LinearMap.ker (B ^ 2).mulVecLin) := by
    rw [← _root_.Matrix.finrank_range_mulVecLin, ← _root_.Matrix.finrank_range_mulVecLin] at hrank
    omega
  have hker : LinearMap.ker B.mulVecLin = LinearMap.ker (B ^ 2).mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hle hfin
  have hgen : Module.End.genEigenspace A.toLin' μ ((1 + 1 : ℕ) : ℕ∞) =
      Module.End.genEigenspace A.toLin' μ ((1 : ℕ) : ℕ∞) := by
    rw [Module.End.genEigenspace_nat, Module.End.genEigenspace_nat]
    have hlin : A.toLin' - μ • (1 : Module.End K (n → K)) = -B.mulVecLin := by
      ext x i
      simp [B]
    rw [hlin, pow_one, show 1 + 1 = 2 from rfl, sq]
    change LinearMap.ker ((-B.mulVecLin) ∘ₗ (-B.mulVecLin)) = LinearMap.ker (-B.mulVecLin)
    rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, LinearMap.ker_neg]
    rw [← _root_.Matrix.mulVecLin_mul, ← sq, hker]
  have hmax : Module.End.maxGenEigenspace A.toLin' μ = Module.End.eigenspace A.toLin' μ :=
    Module.End.maxGenEigenspace_eq_of_genEigenspace_succ_eq hgen
  refine ⟨hmax, ?_⟩
  have hchar : A.charpoly = A.toLin'.charpoly := (_root_.Matrix.charpoly_mulVecLin A).symm
  rw [hchar, ← LinearMap.finrank_maxGenEigenspace_eq, hmax]

/-- Eigenvalue $0$ of any real Laplacian matrix $L$ is semisimple:
`Module.End.maxGenEigenspace L.toLin' 0 = Module.End.eigenspace L.toLin' 0`. -/
theorem IsLaplacianMatrix.maxGenEigenspace_zero_eq_eigenspace [DecidableEq n] {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) :
    Module.End.maxGenEigenspace L.toLin' 0 = Module.End.eigenspace L.toLin' 0 := by
  have hrank : (((0 : ℝ) • (1 : Matrix n n ℝ) - L) ^ 2).rank =
      ((0 : ℝ) • (1 : Matrix n n ℝ) - L).rank := by
    rw [zero_smul, zero_sub, sq, neg_mul_neg, ← sq, ← neg_one_smul ℝ L,
      _root_.Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)),
      hL.rank_sq_eq]
  exact (rootMultiplicity_charpoly_eq_finrank_eigenspace_of_rank_sq_eq hrank).1

end SpectralFoundations

/-! ### 3. Chebotarev--Agaev In-Forest Multiplicity Theorem -/

section ChebotarevAgaev

variable {n : Type*} [Fintype n]

/-- **Sink constancy principle for Laplacian harmonic vectors**: every right-kernel vector
`L *ᵥ x = 0` of a real Laplacian matrix $L$ is constant on each sink strongly connected component
of `laplacianDigraph L`. -/
theorem IsLaplacianMatrix.const_on_sink_scc_of_mulVec_eq_zero {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) {x : n → ℝ} (hx : L *ᵥ x = 0)
    {C : (laplacianDigraph L).SCC} (hC : C.IsSink) {u v : n}
    (hu : u ∈ C.carrier) (hv : v ∈ C.carrier) : x u = x v := by
  classical
  obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
    Finset.exists_max_image C.finset x C.finset_nonempty
  have hi₀C : i₀ ∈ C.carrier := Digraph.SCC.mem_finset.mp hi₀_mem
  have hstep : ∀ {p q : n}, p ∈ C.carrier → x p = x i₀ →
      (laplacianDigraph L).Adj p q → x q = x i₀ := by
    intro p q hp hxp hpq
    have hrow : ∑ j ∈ Finset.univ.erase p, (-L p j) * (x i₀ - x j) = 0 := by
      have hp0 : ∑ j : n, L p j * x j = 0 := congrFun hx p
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hL.diag_eq_neg_sum_erase p, hxp] at hp0
      have hlin : ∑ j ∈ Finset.univ.erase p, (-L p j) * (x i₀ - x j) =
          (-∑ j ∈ Finset.univ.erase p, L p j) * x i₀ +
            ∑ j ∈ Finset.univ.erase p, L p j * x j := by
        rw [← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      exact hlin.trans hp0
    have hnonneg : ∀ j ∈ Finset.univ.erase p, 0 ≤ (-L p j) * (x i₀ - x j) := by
      intro j hj
      have hpj_ne : p ≠ j := (Finset.ne_of_mem_erase hj).symm
      by_cases hjneg : L p j < 0
      · have hjC : j ∈ C.carrier := hC.mem_carrier_of_adj hp ⟨hpj_ne, hjneg⟩
        have hj_le : x j ≤ x i₀ := hi₀_max j (Digraph.SCC.mem_finset.mpr hjC)
        exact mul_nonneg (by linarith) (sub_nonneg.mpr hj_le)
      · have hj0 : L p j = 0 := le_antisymm (hL.offDiag_nonpos hpj_ne) (not_lt.mp hjneg)
        simp [hj0]
    have hq_erase : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq.1.symm, Finset.mem_univ q⟩
    have hq_zero : (-L p q) * (x i₀ - x q) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrow q hq_erase
    have hLpq_pos : -L p q ≠ 0 := by linarith [hpq.2]
    linarith [(mul_eq_zero.mp hq_zero).resolve_left hLpq_pos]
  have hall_eq : ∀ w : n, ReflTransGen (laplacianDigraph L).Adj i₀ w → x w = x i₀ := by
    intro w hpath
    induction hpath with
    | refl => rfl
    | @tail b c hab hbc ih =>
      exact hstep (hC.mem_carrier_of_reflTransGen hi₀C hab) ih hbc
  have hu_eq := hall_eq u (Digraph.SCC.reflTransGen_of_mem_carrier hi₀C hu)
  have hv_eq := hall_eq v (Digraph.SCC.reflTransGen_of_mem_carrier hi₀C hv)
  exact hu_eq.trans hv_eq.symm

/-- **Discrete maximum-principle uniqueness for Laplacian harmonic vectors**: if `L *ᵥ x = 0` and
`x` vanishes on every sink strongly connected component of `laplacianDigraph L`, then `x = 0`. -/
theorem IsLaplacianMatrix.eq_zero_of_mulVec_eq_zero_of_zero_on_sink_scc {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) {x : n → ℝ} (hx : L *ᵥ x = 0)
    (hzero : ∀ C : (laplacianDigraph L).SCC, C.IsSink → ∀ v ∈ C.carrier, x v = 0) :
    x = 0 := by
  classical
  have hnonpos : ∀ {y : n → ℝ}, L *ᵥ y = 0 →
      (∀ C : (laplacianDigraph L).SCC, C.IsSink → ∀ v ∈ C.carrier, y v = 0) →
      ∀ i : n, y i ≤ 0 := by
    intro y hy hy0 i₀
    by_contra hpos
    push Not at hpos
    have hne_univ : (Finset.univ : Finset n).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    set M : ℝ := Finset.univ.sup' hne_univ y
    have hM_pos : 0 < M := lt_of_lt_of_le hpos (Finset.le_sup' y (Finset.mem_univ i₀))
    let S : Set n := {i : n | y i = M}
    obtain ⟨m₀, _, hm₀_eq⟩ := Finset.exists_max_image Finset.univ y hne_univ
    have hm₀S : m₀ ∈ S := le_antisymm (Finset.le_sup' y (Finset.mem_univ m₀))
      (Finset.sup'_le _ _ fun j hj ↦ hm₀_eq j hj)
    have hclosed : ∀ p ∈ S, ∀ q : n, (laplacianDigraph L).Adj p q → q ∈ S := by
      intro p hp q hpq
      have hrow : ∑ j ∈ Finset.univ.erase p, (-L p j) * (M - y j) = 0 := by
        have hp0 : ∑ j : n, L p j * y j = 0 := congrFun hy p
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), hL.diag_eq_neg_sum_erase p,
          show y p = M from hp] at hp0
        have hlin : ∑ j ∈ Finset.univ.erase p, (-L p j) * (M - y j) =
            (-∑ j ∈ Finset.univ.erase p, L p j) * M +
              ∑ j ∈ Finset.univ.erase p, L p j * y j := by
          rw [← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        exact hlin.trans hp0
      have hnonneg : ∀ j ∈ Finset.univ.erase p, 0 ≤ (-L p j) * (M - y j) := fun j hj ↦
        mul_nonneg (neg_nonneg.mpr (hL.offDiag_nonpos (Finset.ne_of_mem_erase hj).symm))
          (sub_nonneg.mpr (Finset.le_sup' y (Finset.mem_univ j)))
      have hq_erase : q ∈ Finset.univ.erase p :=
        Finset.mem_erase.mpr ⟨hpq.1.symm, Finset.mem_univ q⟩
      have hq_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrow q hq_erase
      have hLpq_ne : -L p q ≠ 0 := by linarith [hpq.2]
      change y q = M
      linarith [(mul_eq_zero.mp hq_zero).resolve_left hLpq_ne]
    have hclosed_rt : ∀ {p q : n}, p ∈ S → ReflTransGen (laplacianDigraph L).Adj p q → q ∈ S := by
      intro p q hp hrt
      induction hrt with
      | refl => exact hp
      | tail _ hbc ih => exact hclosed _ ih _ hbc
    obtain ⟨C, hCsink, hle⟩ := (laplacianDigraph L).exists_isSink_le ((laplacianDigraph L).toSCC m₀)
    obtain ⟨r, hrC⟩ := C.carrier_nonempty
    have hpath : ReflTransGen (laplacianDigraph L).Adj m₀ r := by
      have hto : (laplacianDigraph L).toSCC r = C := hrC
      rw [← hto] at hle
      exact Digraph.toSCC_le_iff.mp hle
    have hrS : r ∈ S := hclosed_rt hm₀S hpath
    have hr0 : y r = 0 := hy0 C hCsink r hrC
    change y r = M at hrS
    linarith
  ext i
  have h1 : x i ≤ 0 := hnonpos hx hzero i
  have h2 : (-x) i ≤ 0 := hnonpos (by rw [mulVec_neg, hx, neg_zero])
    (fun C hC v hv ↦ by simp [hzero C hC v hv]) i
  simp only [Pi.neg_apply, Pi.zero_apply] at h2 ⊢
  linarith

/-- **Harmonic boundary isomorphism**: for any Laplacian matrix $L$, restriction to sink strongly
connected components of `laplacianDigraph L` defines a canonical $\mathbb{R}$-linear equivalence
between `LinearMap.ker L.mulVecLin` and functions on
`{(C : (laplacianDigraph L).SCC) // C.IsSink}`. -/
noncomputable def IsLaplacianMatrix.kerEquivSinkSCC {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) :
    LinearMap.ker L.mulVecLin ≃ₗ[ℝ] ({C : (laplacianDigraph L).SCC // C.IsSink} → ℝ) := by
  classical
  let SinkSCC := {C : (laplacianDigraph L).SCC // C.IsSink}
  have hrep_ex : ∀ C : SinkSCC, ∃ r : n, r ∈ C.val.carrier := fun C ↦ C.val.carrier_nonempty
  choose rep hrep using hrep_ex
  let res : LinearMap.ker L.mulVecLin →ₗ[ℝ] (SinkSCC → ℝ) :=
    { toFun := fun x C ↦ x.val (rep C)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective res ⟨?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext
    have hdiff : L *ᵥ (x.val - y.val) = 0 := by
      rw [mulVec_sub, show L *ᵥ x.val = 0 from x.property, show L *ᵥ y.val =
          0 from y.property, sub_self]
    have hz : x.val - y.val = 0 :=
      hL.eq_zero_of_mulVec_eq_zero_of_zero_on_sink_scc hdiff fun C hCsink v hv ↦ by
        let C' : SinkSCC := ⟨C, hCsink⟩
        have hconst := hL.const_on_sink_scc_of_mulVec_eq_zero hdiff hCsink hv (hrep C')
        have heq_rep : (x.val - y.val) (rep C') = 0 := sub_eq_zero.mpr (congrFun hxy C')
        exact hconst.trans heq_rep
    exact sub_eq_zero.mp hz
  · intro g
    obtain ⟨α, hα, P, hP, hPdiag, hLP⟩ := hL.exists_pos_smul_one_sub_mem_rowStochastic
    have hPconv : IsSemiconvergent P := isSemiconvergent_of_mem_rowStochastic_of_diag_pos hP hPdiag
    let u₀ : n → ℝ := fun i ↦
      if h : ((laplacianDigraph L).toSCC i).IsSink then g ⟨(laplacianDigraph L).toSCC i, h⟩ else 0
    let x : n → ℝ := semiconvergentLimit P *ᵥ u₀
    have hPx : P *ᵥ x = x := by
      dsimp [x]
      rw [mulVec_mulVec, hPconv.mul_semiconvergentLimit]
    have hLx : L *ᵥ x = 0 := by
      rw [hLP, smul_mulVec, sub_mulVec, one_mulVec, hPx, sub_self, smul_zero]
    have hu₀_sink : ∀ (C : SinkSCC) (i : n), i ∈ C.val.carrier → u₀ i = g C := by
      intro C i hi
      have hto : (laplacianDigraph L).toSCC i = C.val := hi
      have hs : ((laplacianDigraph L).toSCC i).IsSink := hto ▸ C.property
      simp only [u₀, dite_eq_left_of_eq_true (eq_true hs)]
      exact congrArg g (Subtype.ext hto)
    have hPu₀_pow : ∀ (k : ℕ) (C : SinkSCC) (i : n),
        i ∈ C.val.carrier → (P ^ k *ᵥ u₀) i = g C := by
      intro k
      induction k with
      | zero => intro C i hi; simpa using hu₀_sink C i hi
      | succ k ih =>
        intro C i hi
        rw [pow_succ', ← mulVec_mulVec]
        have hout_zero : ∀ j : n, j ∉ C.val.carrier → P i j = 0 := by
          intro j hj
          have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
          have hLij_ge : 0 ≤ L i j := by
            by_contra hneg
            push Not at hneg
            exact hj (C.property.mem_carrier_of_adj hi ⟨hij, hneg⟩)
          have hLij_eq : L i j = 0 := le_antisymm (hL.offDiag_nonpos hij) hLij_ge
          have hLP_ij : L i j = α * ((1 : Matrix n n ℝ) i j - P i j) := by
            simpa using congrFun (congrFun hLP i) j
          rw [hLij_eq, one_apply_ne hij, zero_sub, mul_neg] at hLP_ij
          have hmul0 : α * P i j = 0 := by linarith
          exact (mul_eq_zero.mp hmul0).resolve_left hα.ne'
        calc (P *ᵥ (P ^ k *ᵥ u₀)) i
            = ∑ j : n, P i j * (P ^ k *ᵥ u₀) j := rfl
          _ = ∑ j : n, P i j * g C := Finset.sum_congr rfl fun j _ ↦ by
              by_cases hjC : j ∈ C.val.carrier
              · rw [ih C j hjC]
              · rw [hout_zero j hjC, zero_mul, zero_mul]
          _ = (∑ j : n, P i j) * g C := (Finset.sum_mul _ _ _).symm
          _ = g C := by rw [sum_row_of_mem_rowStochastic hP i, one_mul]
    refine ⟨⟨x, hLx⟩, funext fun C ↦ ?_⟩
    change (semiconvergentLimit P *ᵥ u₀) (rep C) = g C
    have hconv_val : Tendsto (fun k : ℕ ↦ (P ^ k *ᵥ u₀) (rep C)) atTop
        (𝓝 ((semiconvergentLimit P *ᵥ u₀) (rep C))) := by
      have hsum : ∀ s : Finset n, Tendsto (fun k : ℕ ↦ ∑ j ∈ s, (P ^ k) (rep C) j * u₀ j) atTop
          (𝓝 (∑ j ∈ s, semiconvergentLimit P (rep C) j * u₀ j)) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          simp only [Finset.sum_insert hj]
          exact (((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hPconv.tendsto_pow)
            (rep C))) j).mul_const (u₀ j)).add ih
      exact hsum Finset.univ
    have hconst : Tendsto (fun k : ℕ ↦ (P ^ k *ᵥ u₀) (rep C)) atTop (𝓝 (g C)) := by
      simp [hPu₀_pow _ C (rep C) (hrep C)]
    exact tendsto_nhds_unique hconv_val hconst

/-- **Chebotarev--Agaev Nullity Theorem**: the dimension of the right kernel of a real Laplacian
matrix $L$ equals the in-forest dimension `(laplacianDigraph L).inForestDim`. -/
theorem IsLaplacianMatrix.finrank_ker_eq_inForestDim {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) :
    Module.finrank ℝ (LinearMap.ker L.mulVecLin) = (laplacianDigraph L).inForestDim := by
  have e : ({C : (laplacianDigraph L).SCC // C.IsSink} → ℝ) ≃ₗ[ℝ]
      (Fin (Nat.card {C : (laplacianDigraph L).SCC // C.IsSink}) → ℝ) :=
    LinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ)
      (Finite.equivFin {C : (laplacianDigraph L).SCC // C.IsSink})
  rw [LinearEquiv.finrank_eq (hL.kerEquivSinkSCC.trans e), Module.finrank_pi, Fintype.card_fin,
    (laplacianDigraph L).inForestDim_eq_sinkSCCCount, Digraph.sinkSCCCount_def]

/-- **Chebotarev--Agaev Rank Formula**: $\mathrm{rank}(L) = |V| - d(\Gamma)$ for every real
Laplacian matrix $L$. -/
theorem IsLaplacianMatrix.rank_eq_card_sub_inForestDim {L : Matrix n n ℝ}
    (hL : IsLaplacianMatrix L) :
    L.rank = Fintype.card n - (laplacianDigraph L).inForestDim := by
  have h1 := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  rw [Module.finrank_pi, hL.finrank_ker_eq_inForestDim,
    _root_.Matrix.finrank_range_mulVecLin] at h1
  omega

/-- **Chebotarev--Agaev Zero-Multiplicity Theorem (over $\mathbb{R}$)**: the algebraic multiplicity
of $0$ in `L.charpoly` equals `(laplacianDigraph L).inForestDim`. -/
theorem IsLaplacianMatrix.rootMultiplicity_zero_charpoly_eq_inForestDim [DecidableEq n]
    {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) :
    L.charpoly.rootMultiplicity 0 = (laplacianDigraph L).inForestDim := by
  have hrank : (((0 : ℝ) • (1 : Matrix n n ℝ) - L) ^ 2).rank =
      ((0 : ℝ) • (1 : Matrix n n ℝ) - L).rank := by
    rw [zero_smul, zero_sub, sq, neg_mul_neg, ← sq, ← neg_one_smul ℝ L,
      _root_.Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)),
      hL.rank_sq_eq]
  rw [(rootMultiplicity_charpoly_eq_finrank_eigenspace_of_rank_sq_eq hrank).2]
  have heig : Module.End.eigenspace L.toLin' 0 = LinearMap.ker L.mulVecLin := by
    ext v
    simp
  rw [heig, hL.finrank_ker_eq_inForestDim]

/-- **Chebotarev--Agaev Zero-Multiplicity Theorem (over $\mathbb{C}$)**: the algebraic multiplicity
of $0$ in `(L.map Complex.ofReal).charpoly` equals `(laplacianDigraph L).inForestDim`. -/
theorem IsLaplacianMatrix.rootMultiplicity_zero_charpoly_complex_eq_inForestDim [DecidableEq n]
    {L : Matrix n n ℝ} (hL : IsLaplacianMatrix L) :
    (L.map Complex.ofReal).charpoly.rootMultiplicity 0 = (laplacianDigraph L).inForestDim := by
  have hmap : (L.map Complex.ofReal).charpoly = L.charpoly.map Complex.ofRealHom := by
    rw [← funext Complex.ofRealHom_eq_coe, _root_.Matrix.charpoly_map]
  rw [hmap, ← map_zero Complex.ofRealHom,
    ← Polynomial.eq_rootMultiplicity_map Complex.ofRealHom.injective 0,
    hL.rootMultiplicity_zero_charpoly_eq_inForestDim]

end ChebotarevAgaev

/-! ### 4. Concrete `Fin 3` witnesses -/

section Witnesses

-- On `Fin 3`, the converging-star Laplacian with arcs $1 \to 0$ and $2 \to 0$ of unit weight has
-- nullity and zero-eigenvalue multiplicity $1$, and rank $2$.
private theorem inStarLaplacianFinThree_multiplicity :
    let L : Matrix (Fin 3) (Fin 3) ℝ := _root_.Matrix.of ![![0, 0, 0], ![-1, 1, 0], ![-1, 0, 1]]
    IsLaplacianMatrix L ∧ L.charpoly.rootMultiplicity 0 = 1 ∧ L.rank = 2 := by
  dsimp only
  set L : Matrix (Fin 3) (Fin 3) ℝ := _root_.Matrix.of ![![0, 0, 0], ![-1, 1, 0], ![-1, 0, 1]]
  have hL : IsLaplacianMatrix L := by
    refine ⟨isZMatrix_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [L]
    · fin_cases i <;> norm_num [Fin.sum_univ_three, L]
  have hdig : laplacianDigraph L = Digraph.inStar 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, laplacianDigraph_adj_iff, Digraph.inStar_def]
  refine ⟨hL, ?_, ?_⟩
  · rw [hL.rootMultiplicity_zero_charpoly_eq_inForestDim, hdig, Digraph.inForestDim_inStar_two]
  · rw [hL.rank_eq_card_sub_inForestDim, hdig, Digraph.inForestDim_inStar_two, Fintype.card_fin]

-- On `Fin 3`, the diverging-star Laplacian with arcs $0 \to 1$ and $0 \to 2$ of unit weight has
-- nullity and zero-eigenvalue multiplicity $2$, and rank $1$.
private theorem outStarLaplacianFinThree_multiplicity :
    let L : Matrix (Fin 3) (Fin 3) ℝ := _root_.Matrix.of ![![2, -1, -1], ![0, 0, 0], ![0, 0, 0]]
    IsLaplacianMatrix L ∧ L.charpoly.rootMultiplicity 0 = 2 ∧ L.rank = 1 := by
  dsimp only
  set L : Matrix (Fin 3) (Fin 3) ℝ := _root_.Matrix.of ![![2, -1, -1], ![0, 0, 0], ![0, 0, 0]]
  have hL : IsLaplacianMatrix L := by
    refine ⟨isZMatrix_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all [L]
    · fin_cases i <;> norm_num [Fin.sum_univ_three, L]
  have hdig : laplacianDigraph L = Digraph.outStar 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L, laplacianDigraph_adj_iff, Digraph.outStar_def]
  refine ⟨hL, ?_, ?_⟩
  · rw [hL.rootMultiplicity_zero_charpoly_eq_inForestDim, hdig, Digraph.inForestDim_outStar_two]
  · rw [hL.rank_eq_card_sub_inForestDim, hdig, Digraph.inForestDim_outStar_two, Fintype.card_fin]

end Witnesses

end PaperLib.Matrix
