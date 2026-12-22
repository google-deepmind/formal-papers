module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-!
# Completely Positive and Doubly Nonnegative Matrices

This module develops the foundational theory of doubly nonnegative matrices
(`Matrix.IsDoublyNonnegative`), completely positive matrices (`Matrix.IsCompletelyPositiveMatrix`),
and the completely positive rank (`Matrix.completelyPositiveRank`) over `ℝ`:

1. **Doubly nonnegative matrices (`Matrix.IsDoublyNonnegative`)**: symmetric positive semidefinite
   real matrices with entrywise nonnegative entries, closure under zero, addition, nonnegative
   scalar multiplication, principal submatrices, rank-one nonnegative outer products
   `Matrix.vecMulVec v v`, and nonnegative Gram products `V * Vᵀ`.
2. **Completely positive matrices (`Matrix.IsCompletelyPositiveMatrix`) and CP-rank
   (`Matrix.completelyPositiveRank`)**:
   factorization `A = V * Vᵀ` with entrywise nonnegative `V : Matrix ι (Fin m) ℝ`, equivalence
   with finite sums of rank-one nonnegative outer products `∑ k, vecMulVec (z k) (z k)`,
   convex-cone closure (`0`, `+`, `c • ·` for `0 ≤ c`, principal submatrices, diagonal matrices),
   and minimal factorization width `Matrix.completelyPositiveRank`.

## Main declarations

- `Matrix.IsDoublyNonnegative`, `Matrix.isDoublyNonnegative_def`,
  `Matrix.isDoublyNonnegative_iff`, `Matrix.isDoublyNonnegative_vecMulVec_self`,
  `Matrix.isDoublyNonnegative_mul_transpose_self`.
- `Matrix.IsCompletelyPositiveMatrix`, `Matrix.isCompletelyPositiveMatrix_def`,
  `Matrix.isCompletelyPositiveMatrix_iff`, `Matrix.isCompletelyPositiveMatrix_iff_sum_vecMulVec`,
  `Matrix.IsCompletelyPositiveMatrix.isDoublyNonnegative`, `Matrix.IsCompletelyPositiveMatrix.add`,
  `Matrix.IsCompletelyPositiveMatrix.smul`, `Matrix.IsCompletelyPositiveMatrix.submatrix`,
  `Matrix.isCompletelyPositiveMatrix_diagonal`.
- `Matrix.completelyPositiveRank`, `Matrix.completelyPositiveRank_spec`,
  `Matrix.completelyPositiveRank_le`, `Matrix.completelyPositiveRank_zero`.

## References

* Yan-Qin Bai, Chuan-Hao Guo, *Doubly nonnegative relaxation method for solving multiple
  objective quadratic programming problems*, arXiv:1211.4670 (2012) (source licensed under CC BY
  3.0).
-/


@[expose] public section

namespace Matrix

/-! ### Doubly nonnegative matrices -/

section DoublyNonnegative

/-- A real square matrix `A : Matrix ι ι ℝ` is *doubly nonnegative* if it is symmetric,
positive semidefinite, and entrywise nonnegative. -/
def IsDoublyNonnegative {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  A.IsSymm ∧ A.PosSemidef ∧ ∀ i j, 0 ≤ A i j

/-- Definitional equality for `Matrix.IsDoublyNonnegative`. -/
theorem isDoublyNonnegative_def {ι : Type*} (A : Matrix ι ι ℝ) :
    A.IsDoublyNonnegative = (A.IsSymm ∧ A.PosSemidef ∧ ∀ i j, 0 ≤ A i j) := rfl

/-- Logical characterization of `Matrix.IsDoublyNonnegative`. -/
@[simp, grind =]
theorem isDoublyNonnegative_iff {ι : Type*} {A : Matrix ι ι ℝ} :
    A.IsDoublyNonnegative ↔ A.IsSymm ∧ A.PosSemidef ∧ ∀ i j, 0 ≤ A i j := Iff.rfl

/-- Symmetry projection of a doubly nonnegative matrix. -/
theorem IsDoublyNonnegative.isSymm {ι : Type*} {A : Matrix ι ι ℝ}
    (h : A.IsDoublyNonnegative) : A.IsSymm :=
  h.1

/-- Positive semidefiniteness projection of a doubly nonnegative matrix. -/
theorem IsDoublyNonnegative.posSemidef {ι : Type*} {A : Matrix ι ι ℝ}
    (h : A.IsDoublyNonnegative) : A.PosSemidef := h.2.1

/-- Entrywise nonnegativity projection of a doubly nonnegative matrix. -/
theorem IsDoublyNonnegative.nonneg {ι : Type*} {A : Matrix ι ι ℝ}
    (h : A.IsDoublyNonnegative) (i j : ι) :
    0 ≤ A i j := h.2.2 i j

/-- Diagonal entries of a doubly nonnegative matrix are nonnegative. -/
theorem IsDoublyNonnegative.diag_nonneg {ι : Type*} {A : Matrix ι ι ℝ}
    (h : A.IsDoublyNonnegative) (i : ι) :
    0 ≤ A i i := h.nonneg i i

/-- The zero matrix is doubly nonnegative. -/
theorem isDoublyNonnegative_zero {ι : Type*} :
    (0 : Matrix ι ι ℝ).IsDoublyNonnegative :=
  ⟨isSymm_zero, PosSemidef.zero, fun _ _ ↦ le_refl 0⟩

/-- Sum of two doubly nonnegative matrices is doubly nonnegative. -/
theorem IsDoublyNonnegative.add {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : A.IsDoublyNonnegative) (hB : B.IsDoublyNonnegative) :
    (A + B).IsDoublyNonnegative :=
  ⟨hA.isSymm.add hB.isSymm, hA.posSemidef.add hB.posSemidef,
    fun i j ↦ add_nonneg (hA.nonneg i j) (hB.nonneg i j)⟩

/-- Nonnegative scalar multiple of a doubly nonnegative matrix is doubly nonnegative. -/
theorem IsDoublyNonnegative.smul {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsDoublyNonnegative) {c : ℝ} (hc : 0 ≤ c) :
    (c • A).IsDoublyNonnegative :=
  ⟨hA.isSymm.smul c, hA.posSemidef.smul hc, fun i j ↦ mul_nonneg hc (hA.nonneg i j)⟩

/-- Principal submatrix of a doubly nonnegative matrix along `e : κ → ι` is doubly nonnegative. -/
theorem IsDoublyNonnegative.submatrix {ι κ : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsDoublyNonnegative) (e : κ → ι) :
    (A.submatrix e e).IsDoublyNonnegative :=
  ⟨hA.isSymm.submatrix e, hA.posSemidef.submatrix e, fun i j ↦ hA.nonneg (e i) (e j)⟩

/-- Rank-one outer product `vecMulVec v v` of an entrywise nonnegative vector `v` is doubly
nonnegative. -/
theorem isDoublyNonnegative_vecMulVec_self {ι : Type*} [Finite ι] {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (vecMulVec v v).IsDoublyNonnegative := by
  let _ := Fintype.ofFinite ι
  refine ⟨?_, ?_, fun i j ↦ mul_nonneg (hv i) (hv j)⟩
  · ext i j; simp [vecMulVec_apply, mul_comm]
  · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; simp [vecMulVec_apply, mul_comm]
    · simp only [star_trivial]
      have hquad : x ⬝ᵥ ((vecMulVec v v) *ᵥ x) = (x ⬝ᵥ v) * (x ⬝ᵥ v) := by
        simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquad]
      exact mul_self_nonneg (x ⬝ᵥ v)

/-- Gram product `V * Vᵀ` of an entrywise nonnegative matrix `V` is doubly nonnegative. -/
theorem isDoublyNonnegative_mul_transpose_self {ι : Type*} [Finite ι] {m : ℕ}
    {V : Matrix ι (Fin m) ℝ} (hV : ∀ i k, 0 ≤ V i k) :
    (V * Vᵀ).IsDoublyNonnegative := by
  let _ := Fintype.ofFinite ι
  have hsym : (V * Vᵀ).IsSymm := by
    ext i j
    simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  refine ⟨hsym, PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_, fun i j ↦ ?_⟩
  · simp only [star_trivial]
    have hquad : x ⬝ᵥ ((V * Vᵀ) *ᵥ x) = ∑ k : Fin m, (∑ i : ι, V i k * x i) ^ 2 := by
      have hquad' :
          ∑ i : ι, x i * ∑ j : ι, (∑ k : Fin m, V i k * V j k) * x j =
          ∑ k : Fin m, (∑ i : ι, V i k * x i) * ∑ j : ι, V j k * x j := by
        calc ∑ i : ι, x i * ∑ j : ι, (∑ k : Fin m, V i k * V j k) * x j
            = ∑ i : ι, ∑ j : ι, ∑ k : Fin m, x i * (V i k * V j k * x j) := by
              simp only [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ i : ι, ∑ k : Fin m, ∑ j : ι, x i * (V i k * V j k * x j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = ∑ k : Fin m, ∑ i : ι, ∑ j : ι, x i * (V i k * V j k * x j) := Finset.sum_comm
          _ = ∑ k : Fin m, (∑ i : ι, V i k * x i) * ∑ j : ι, V j k * x j := by
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun j _ ↦ by ring
      simpa only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, sq] using hquad'
    rw [hquad]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hV i k) (hV j k)

end DoublyNonnegative

/-! ### Completely positive matrices and CP-rank -/

section CompletelyPositive

variable {ι κ : Type*}

/-- A real square matrix `A : Matrix ι ι ℝ` is *completely positive* if `A = V * Vᵀ` for some
`m : ℕ` and entrywise nonnegative matrix `V : Matrix ι (Fin m) ℝ`. -/
def IsCompletelyPositiveMatrix (A : Matrix ι ι ℝ) : Prop :=
  ∃ (m : ℕ) (V : Matrix ι (Fin m) ℝ), (∀ i k, 0 ≤ V i k) ∧ A = V * Vᵀ

/-- Definitional equality for `Matrix.IsCompletelyPositiveMatrix`. -/
theorem isCompletelyPositiveMatrix_def (A : Matrix ι ι ℝ) :
    A.IsCompletelyPositiveMatrix =
      (∃ (m : ℕ) (V : Matrix ι (Fin m) ℝ), (∀ i k, 0 ≤ V i k) ∧ A = V * Vᵀ) := rfl

/-- Logical characterization of `Matrix.IsCompletelyPositiveMatrix`. -/
@[simp, grind =]
theorem isCompletelyPositiveMatrix_iff {A : Matrix ι ι ℝ} :
    A.IsCompletelyPositiveMatrix ↔
      ∃ (m : ℕ) (V : Matrix ι (Fin m) ℝ), (∀ i k, 0 ≤ V i k) ∧ A = V * Vᵀ := Iff.rfl

/-- Characterization of complete positivity as a finite sum of rank-one nonnegative outer
products `∑ k, vecMulVec (z k) (z k)`. -/
theorem isCompletelyPositiveMatrix_iff_sum_vecMulVec {A : Matrix ι ι ℝ} :
    A.IsCompletelyPositiveMatrix ↔
      ∃ (m : ℕ) (z : Fin m → ι → ℝ),
        (∀ k i, 0 ≤ z k i) ∧ A = ∑ k : Fin m, vecMulVec (z k) (z k) := by
  constructor
  · rintro ⟨m, V, hV, rfl⟩
    refine ⟨m, fun k i ↦ V i k, fun k i ↦ hV i k, ?_⟩
    ext i j
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, vecMulVec_apply]
  · rintro ⟨m, z, hz, rfl⟩
    refine ⟨m, Matrix.of fun i k ↦ z k i, fun i k ↦ hz k i, ?_⟩
    ext i j
    simp [Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, vecMulVec_apply]

/-- Every completely positive matrix is doubly nonnegative. -/
theorem IsCompletelyPositiveMatrix.isDoublyNonnegative [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.IsCompletelyPositiveMatrix) : A.IsDoublyNonnegative := by
  rcases hA with ⟨m, V, hV, rfl⟩
  exact isDoublyNonnegative_mul_transpose_self hV

/-- Symmetry projection of a completely positive matrix. -/
theorem IsCompletelyPositiveMatrix.isSymm {A : Matrix ι ι ℝ}
    (hA : A.IsCompletelyPositiveMatrix) : A.IsSymm := by
  rcases hA with ⟨m, V, _, rfl⟩
  ext i j
  simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]

/-- Positive semidefiniteness projection of a completely positive matrix. -/
theorem IsCompletelyPositiveMatrix.posSemidef [Finite ι] {A : Matrix ι ι ℝ}
    (hA : A.IsCompletelyPositiveMatrix) : A.PosSemidef :=
  hA.isDoublyNonnegative.posSemidef

/-- Entrywise nonnegativity projection of a completely positive matrix. -/
theorem IsCompletelyPositiveMatrix.nonneg {A : Matrix ι ι ℝ}
    (hA : A.IsCompletelyPositiveMatrix) (i j : ι) :
    0 ≤ A i j := by
  rcases hA with ⟨m, V, hV, rfl⟩
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hV i k) (hV j k)

/-- The zero matrix is completely positive. -/
theorem isCompletelyPositiveMatrix_zero : (0 : Matrix ι ι ℝ).IsCompletelyPositiveMatrix :=
  ⟨0, 0, fun _ _ ↦ le_refl 0, by simp⟩

/-- Rank-one outer product `vecMulVec v v` of an entrywise nonnegative vector `v` is completely
positive. -/
theorem isCompletelyPositiveMatrix_vecMulVec_self {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (vecMulVec v v).IsCompletelyPositiveMatrix := by
  refine ⟨1, Matrix.of fun i _ ↦ v i, fun i _ ↦ hv i, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.of_apply, vecMulVec_apply]

/-- Sum of two completely positive matrices is completely positive. -/
theorem IsCompletelyPositiveMatrix.add {A B : Matrix ι ι ℝ} (hA : A.IsCompletelyPositiveMatrix)
    (hB : B.IsCompletelyPositiveMatrix) : (A + B).IsCompletelyPositiveMatrix := by
  rcases isCompletelyPositiveMatrix_iff_sum_vecMulVec.mp hA with ⟨m₁, z₁, hz₁, rfl⟩
  rcases isCompletelyPositiveMatrix_iff_sum_vecMulVec.mp hB with ⟨m₂, z₂, hz₂, rfl⟩
  refine isCompletelyPositiveMatrix_iff_sum_vecMulVec.mpr
    ⟨m₁ + m₂, Fin.append z₁ z₂, fun k i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun k₁ ↦ ?_) (fun k₂ ↦ ?_) k
    · simpa using hz₁ k₁ i
    · simpa using hz₂ k₂ i
  · rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp [Fin.append_right]

/-- Nonnegative scalar multiple of a completely positive matrix is completely positive. -/
theorem IsCompletelyPositiveMatrix.smul {A : Matrix ι ι ℝ}
    (hA : A.IsCompletelyPositiveMatrix) {c : ℝ}
    (hc : 0 ≤ c) : (c • A).IsCompletelyPositiveMatrix := by
  rcases hA with ⟨m, V, hV, rfl⟩
  refine ⟨m, Real.sqrt c • V, fun i k ↦ mul_nonneg (Real.sqrt_nonneg c) (hV i k), ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc c * (V i k * V j k) = (Real.sqrt c * Real.sqrt c) * (V i k * V j k) := by
        rw [Real.mul_self_sqrt hc]
    _ = Real.sqrt c * V i k * (Real.sqrt c * V j k) := by ring

/-- Principal submatrix of a completely positive matrix along `e : κ → ι` is completely
positive. -/
theorem IsCompletelyPositiveMatrix.submatrix {A : Matrix ι ι ℝ}
    (hA : A.IsCompletelyPositiveMatrix) (e : κ → ι) :
    (A.submatrix e e).IsCompletelyPositiveMatrix := by
  rcases hA with ⟨m, V, hV, rfl⟩
  refine ⟨m, V.submatrix e id, fun i k ↦ hV (e i) k, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Matrix.transpose_apply]

/-- Complete positivity is invariant under simultaneous index equivalence `e : κ ≃ ι`. -/
theorem isCompletelyPositiveMatrix_submatrix_equiv_iff (e : κ ≃ ι) (A : Matrix ι ι ℝ) :
    (A.submatrix e e).IsCompletelyPositiveMatrix ↔ A.IsCompletelyPositiveMatrix := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e⟩
  have hsub := h.submatrix e.symm
  convert hsub using 1
  ext i j
  simp

/-- The *completely positive rank* (CP-rank) of `A`, defined as the minimum column count `m` of a
nonnegative factorization `A = V * Vᵀ` when `A` is completely positive, and `0` otherwise. -/
noncomputable def completelyPositiveRank (A : Matrix ι ι ℝ) : ℕ := by
  classical
  exact if h : A.IsCompletelyPositiveMatrix then Nat.find h else 0

/-- Specification of `Matrix.completelyPositiveRank`: every completely positive matrix `A` admits a
nonnegative factorization `A = V * Vᵀ` with `A.completelyPositiveRank` columns. -/
theorem completelyPositiveRank_spec {A : Matrix ι ι ℝ} (hA : A.IsCompletelyPositiveMatrix) :
    ∃ V : Matrix ι (Fin A.completelyPositiveRank) ℝ, (∀ i k, 0 ≤ V i k) ∧ A = V * Vᵀ := by
  classical
  unfold completelyPositiveRank
  rw [dite_eq_left_of_eq_true (eq_true hA)]
  exact Nat.find_spec hA

/-- Any nonnegative factorization `A = V * Vᵀ` with `m` columns bounds
`A.completelyPositiveRank ≤ m`. -/
theorem completelyPositiveRank_le {m : ℕ} {V : Matrix ι (Fin m) ℝ} (hV : ∀ i k, 0 ≤ V i k) :
    (V * Vᵀ).completelyPositiveRank ≤ m := by
  classical
  have hA : (V * Vᵀ).IsCompletelyPositiveMatrix := ⟨m, V, hV, rfl⟩
  unfold completelyPositiveRank
  rw [dite_eq_left_of_eq_true (eq_true hA)]
  exact Nat.find_min' hA ⟨V, hV, rfl⟩

/-- The zero matrix has CP-rank `0`. -/
@[simp]
theorem completelyPositiveRank_zero : (0 : Matrix ι ι ℝ).completelyPositiveRank = 0 := by
  have h0 : (0 : Matrix ι ι ℝ) = (0 : Matrix ι (Fin 0) ℝ) * (0 : Matrix ι (Fin 0) ℝ)ᵀ := by simp
  exact Nat.eq_zero_of_le_zero (h0 ▸ completelyPositiveRank_le (fun _ _ ↦ le_refl 0))

end CompletelyPositive

/-! ### Diananda's decomposition theorem -/

section Diananda

/-- A diagonal matrix with nonnegative entries is completely positive. -/
theorem isCompletelyPositiveMatrix_diagonal {ι : Type*} [Finite ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) : (diagonal d).IsCompletelyPositiveMatrix := by
  classical
  let _ := Fintype.ofFinite ι
  have hsum : diagonal d = ∑ i : ι, (d i) • vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i 1) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.single_apply]
    · simp only [diagonal_apply, hab, ↓reduceIte]
      symm
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp only [Matrix.smul_apply, vecMulVec_apply, Pi.single_apply, smul_eq_mul]
      by_cases hia : a = i
      · subst hia
        simp [Ne.symm hab]
      · simp [hia]
  rw [hsum]
  refine Finset.sum_induction _ (fun M : Matrix ι ι ℝ ↦ M.IsCompletelyPositiveMatrix)
    (fun _ _ ha hb ↦ ha.add hb) isCompletelyPositiveMatrix_zero fun i _ ↦ ?_
  refine (isCompletelyPositiveMatrix_vecMulVec_self fun j ↦ ?_).smul (hd i)
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

end Diananda

end Matrix
