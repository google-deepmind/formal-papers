module

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogenized Semidefinite Relaxation for Quadratically Constrained Quadratic Programs

This module formalizes the Shor rank-1 homogenization lifting from real vectors `q : ι → ℝ` to
positive semidefinite matrices on `ι ⊕ Unit` and the exact trace identity converting inhomogeneous
quadratic functions `q ⬝ᵥ (P *ᵥ q) + w ⬝ᵥ q + c` into linear matrix functionals
`Matrix.trace (M * S)`:

1. **Vector homogenization and rank-1 Gram lifting**:
   `Optimization.homogenizeVec` and `Optimization.homogenizeGram`, together with symmetry
   (`Optimization.isSymm_homogenizeGram`), positive semidefiniteness
   (`Optimization.posSemidef_homogenizeGram`), membership in the semidefinite cone
   (`Optimization.homogenizeGram_mem_psdCone`), and unit bottom-right normalization
   (`Optimization.homogenizeGram_corner`).
2. **Homogenized quadratic matrix and trace identity**:
   `Optimization.homogenizeQuadMatrix` and the fundamental identity
   `Optimization.trace_homogenizeQuadMatrix_mul_homogenizeGram` showing that
   `Matrix.trace (homogenizeQuadMatrix P w c * homogenizeGram q) = (q ⬝ᵥ (P *ᵥ q)) + (w ⬝ᵥ q) + c`.
3. **Rank-1 feasibility equivalences**:
   exact equivalences between inhomogeneous quadratic inequalities (`≤ 0`, `≤ t`) and equations
   (`= 0`) and their lifted trace counterparts on `homogenizeGram q`
   (`Optimization.trace_homogenizeQuadMatrix_nonpos_iff`,
   `Optimization.trace_homogenizeQuadMatrix_le_iff`,
   `Optimization.trace_homogenizeQuadMatrix_eq_zero_iff`).

## Main declarations

- `Optimization.homogenizeVec`, `Optimization.homogenizeVec_def`,
  `Optimization.homogenizeVec_inl`, `Optimization.homogenizeVec_inr`.
- `Optimization.homogenizeGram`, `Optimization.homogenizeGram_def`,
  `Optimization.homogenizeGram_apply`, `Optimization.isSymm_homogenizeGram`,
  `Optimization.posSemidef_homogenizeGram`, `Optimization.homogenizeGram_mem_psdCone`,
  `Optimization.homogenizeGram_corner`.
- `Optimization.homogenizeQuadMatrix`, `Optimization.homogenizeQuadMatrix_def`,
  `Optimization.trace_homogenizeQuadMatrix_mul_homogenizeGram`,
  `Optimization.trace_homogenizeQuadMatrix_nonpos_iff`,
  `Optimization.trace_homogenizeQuadMatrix_le_iff`,
  `Optimization.trace_homogenizeQuadMatrix_eq_zero_iff`.

## References

* Liangxin Qian, Jun Zhao, *User Association and Resource Allocation in Large Language Model
  Based Mobile Edge Computing System over 6G Wireless Communications*, arXiv:2310.17872 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Optimization

/-! ### Homogenized Vector and Rank-1 Gram Matrix -/

/-- Lift a vector `q : ι → ℝ` to the homogenized vector `(q, 1) : ι ⊕ Unit → ℝ`. -/
@[expose] def homogenizeVec {ι : Type*} (q : ι → ℝ) : ι ⊕ Unit → ℝ :=
  Sum.elim q (fun _ ↦ 1)

lemma homogenizeVec_def {ι : Type*} (q : ι → ℝ) :
    homogenizeVec q = Sum.elim q (fun _ ↦ 1) :=
  rfl

@[simp]
lemma homogenizeVec_inl {ι : Type*} (q : ι → ℝ) (i : ι) :
    homogenizeVec q (Sum.inl i) = q i :=
  rfl

@[simp]
lemma homogenizeVec_inr {ι : Type*} (q : ι → ℝ) (u : Unit) :
    homogenizeVec q (Sum.inr u) = 1 :=
  rfl

/-- Rank-1 homogenized Gram matrix `S(q) = (q, 1) (q, 1)ᵀ` on `ι ⊕ Unit`. -/
@[expose] def homogenizeGram {ι : Type*} (q : ι → ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.vecMulVec (homogenizeVec q) (homogenizeVec q)

lemma homogenizeGram_def {ι : Type*} (q : ι → ℝ) :
    homogenizeGram q = Matrix.vecMulVec (homogenizeVec q) (homogenizeVec q) :=
  rfl

@[simp]
lemma homogenizeGram_apply {ι : Type*} (q : ι → ℝ) (a b : ι ⊕ Unit) :
    homogenizeGram q a b = homogenizeVec q a * homogenizeVec q b :=
  rfl

/-- The rank-1 homogenized Gram matrix `homogenizeGram q` is symmetric. -/
theorem isSymm_homogenizeGram {ι : Type*} (q : ι → ℝ) :
    (homogenizeGram q).IsSymm := by
  ext a b
  simp [Matrix.transpose_apply, mul_comm]

/-- The rank-1 homogenized Gram matrix `homogenizeGram q` is positive semidefinite. -/
theorem posSemidef_homogenizeGram {ι : Type*} (q : ι → ℝ) :
    (homogenizeGram q).PosSemidef := by
  refine ⟨isSymm_homogenizeGram q, fun x ↦ ?_⟩
  simp only [star_trivial]
  have hquad :
      (x.sum fun a xa ↦ x.sum fun b xb ↦ xa * homogenizeGram q a b * xb) =
        (x.sum fun a xa ↦ xa * homogenizeVec q a) ^ 2 := by
    simp only [homogenizeGram_apply, Finsupp.sum]
    calc
      ∑ a ∈ x.support, ∑ b ∈ x.support,
          x a * (homogenizeVec q a * homogenizeVec q b) * x b
          = ∑ a ∈ x.support, ∑ b ∈ x.support,
              (x a * homogenizeVec q a) * (x b * homogenizeVec q b) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (∑ a ∈ x.support, x a * homogenizeVec q a) *
            (∑ b ∈ x.support, x b * homogenizeVec q b) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
      _ = (∑ a ∈ x.support, x a * homogenizeVec q a) ^ 2 := by ring
  rw [hquad]
  exact sq_nonneg _

/-- Membership of the symmetric wrapper of `homogenizeGram q` in `ProperCone.psdCone`. -/
theorem homogenizeGram_mem_psdCone {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    (⟨homogenizeGram q, isSymm_homogenizeGram q⟩ : Matrix.SymmFrobenius (ι ⊕ Unit)) ∈
      ProperCone.psdCone (ι ⊕ Unit) := by
  rw [ProperCone.mem_psdCone_iff]
  exact posSemidef_homogenizeGram q

/-- Unit bottom-right normalization entry of `homogenizeGram q`. -/
theorem homogenizeGram_corner {ι : Type*} (q : ι → ℝ) (u v : Unit) :
    homogenizeGram q (Sum.inr u) (Sum.inr v) = 1 := by
  simp

/-! ### Homogenized Quadratic Matrix and Exact Trace Identity -/

/-- Block matrix `[[P, (1/2) w], [(1/2) wᵀ, c]]` representing the inhomogeneous quadratic function
`q ↦ q ⬝ᵥ (P *ᵥ q) + w ⬝ᵥ q + c` in homogenized matrix form. -/
@[expose] noncomputable def homogenizeQuadMatrix {ι : Type*}
    (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks P (Matrix.replicateCol Unit ((1 / 2 : ℝ) • w))
    (Matrix.replicateRow Unit ((1 / 2 : ℝ) • w)) (Matrix.of fun _ _ ↦ c)

lemma homogenizeQuadMatrix_def {ι : Type*} (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ) :
    homogenizeQuadMatrix P w c =
      Matrix.fromBlocks P (Matrix.replicateCol Unit ((1 / 2 : ℝ) • w))
        (Matrix.replicateRow Unit ((1 / 2 : ℝ) • w)) (Matrix.of fun _ _ ↦ c) :=
  rfl

@[simp]
lemma homogenizeQuadMatrix_inl_inl {ι : Type*} (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ)
    (i j : ι) :
    homogenizeQuadMatrix P w c (Sum.inl i) (Sum.inl j) = P i j :=
  rfl

@[simp]
lemma homogenizeQuadMatrix_inl_inr {ι : Type*} (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ)
    (i : ι) (u : Unit) :
    homogenizeQuadMatrix P w c (Sum.inl i) (Sum.inr u) = (1 / 2 : ℝ) * w i :=
  rfl

@[simp]
lemma homogenizeQuadMatrix_inr_inl {ι : Type*} (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ)
    (u : Unit) (j : ι) :
    homogenizeQuadMatrix P w c (Sum.inr u) (Sum.inl j) = (1 / 2 : ℝ) * w j :=
  rfl

@[simp]
lemma homogenizeQuadMatrix_inr_inr {ι : Type*} (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ)
    (u v : Unit) :
    homogenizeQuadMatrix P w c (Sum.inr u) (Sum.inr v) = c :=
  rfl

/-- Exact Shor homogenization trace identity: for any matrix `P`, vector `w`, scalar `c`, and
vector `q`, `Matrix.trace (homogenizeQuadMatrix P w c * homogenizeGram q)` equals
`(q ⬝ᵥ (P *ᵥ q)) + (w ⬝ᵥ q) + c`. -/
theorem trace_homogenizeQuadMatrix_mul_homogenizeGram {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ) (q : ι → ℝ) :
    Matrix.trace (homogenizeQuadMatrix P w c * homogenizeGram q) =
      (q ⬝ᵥ (P *ᵥ q)) + (w ⬝ᵥ q) + c := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, homogenizeQuadMatrix_inl_inl,
    homogenizeQuadMatrix_inl_inr, homogenizeQuadMatrix_inr_inl, homogenizeQuadMatrix_inr_inr,
    homogenizeGram_apply, homogenizeVec_inl, homogenizeVec_inr, dotProduct, Matrix.mulVec]
  have h1 :
      ∑ i : ι, ((∑ j : ι, P i j * (q j * q i)) + (1 / 2 : ℝ) * w i * (1 * q i)) =
        (∑ i : ι, q i * ∑ j : ι, P i j * q j) + (1 / 2 : ℝ) * ∑ i : ι, w i * q i := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 :
      (∑ j : ι, (1 / 2 : ℝ) * w j * (q j * 1)) + c * (1 * 1) =
        (1 / 2 : ℝ) * (∑ j : ι, w j * q j) + c := by
    rw [Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  linarith

/-- Rank-1 trace nonpositivity equivalence for homogenized quadratic constraints. -/
theorem trace_homogenizeQuadMatrix_nonpos_iff {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ) (q : ι → ℝ) :
    Matrix.trace (homogenizeQuadMatrix P w c * homogenizeGram q) ≤ 0 ↔
      (q ⬝ᵥ (P *ᵥ q)) + (w ⬝ᵥ q) + c ≤ 0 := by
  rw [trace_homogenizeQuadMatrix_mul_homogenizeGram]

/-- Rank-1 trace upper-bound equivalence for homogenized quadratic constraints. -/
theorem trace_homogenizeQuadMatrix_le_iff {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ) (q : ι → ℝ) (t : ℝ) :
    Matrix.trace (homogenizeQuadMatrix P w c * homogenizeGram q) ≤ t ↔
      (q ⬝ᵥ (P *ᵥ q)) + (w ⬝ᵥ q) + c ≤ t := by
  rw [trace_homogenizeQuadMatrix_mul_homogenizeGram]

/-- Rank-1 trace equality equivalence for homogenized quadratic equality constraints. -/
theorem trace_homogenizeQuadMatrix_eq_zero_iff {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (w : ι → ℝ) (c : ℝ) (q : ι → ℝ) :
    Matrix.trace (homogenizeQuadMatrix P w c * homogenizeGram q) = 0 ↔
      (q ⬝ᵥ (P *ᵥ q)) + (w ⬝ᵥ q) + c = 0 := by
  rw [trace_homogenizeQuadMatrix_mul_homogenizeGram]

end Optimization
