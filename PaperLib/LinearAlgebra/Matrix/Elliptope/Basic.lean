module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Standardized Matrices, Unit-Row Rank Decompositions, and the Elliptope

This module develops the linear-algebraic, convex, and topological foundations of the real
elliptope (the set of real correlation matrices), standardized matrices, unit-row Gram factor
spaces, rank decompositions, zero-column padding, and orthogonal column compression:

1. **Standardized matrices**: `Matrix.IsStandardized` over arbitrary unital types, with closure
   under identity, transposition, conjugate transposition, principal submatrices, reindexing,
   block diagonalization, Hadamard products, and affine/convex combinations.
2. **The elliptope and block-identity extension**: `Matrix.elliptope d` of real `d × d` positive
   semidefinite standardized matrices, entrywise Cauchy–Schwarz bounds `|R i j| ≤ 1`,
   `Matrix.blockDiagOne` padding `R ↦ diag(R, I_m)` preserving membership, convexity, closedness,
   boundedness (under the elementwise norm), compactness, and the Krein–Milman closure identity
   for `Matrix.elliptopeExtremePoints d`.
3. **Unit-row matrices and rank decompositions**: `Matrix.unitRowMatrices d k` and
   `Matrix.IsRankDecomposition R A`, showing that `R ∈ elliptope d` of rank `k` admits a full
   column-rank factor `A ∈ unitRowMatrices d k` with `R = A * Aᵀ` and an invertible `k × k` row
   submatrix of `A`.
4. **Column padding and orthogonal column compression**: `Matrix.padCols m A`, preserving unit
   rows, Gram products `A * Aᵀ`, `mulVec`, and rank for `k ≤ m`; and orthogonal
   right-compression `Matrix.exists_orthogonal_colCompression_of_mem_unitRowMatrices` reducing
   any `A ∈ unitRowMatrices d m` of rank `k` via an orthogonal `Q` to `A * Q = padCols m Ā`
   where `Ā` is a rank decomposition of `A * Aᵀ`.
5. **Non-vacuity and separation witnesses**: explicit `Fin 2` witnesses showing `1 ∈ elliptope 2`,
   the all-ones rank-one matrix belongs to `elliptope 2`, `1 ∉ elliptopeExtremePoints 2`, and
   non-members failing standardization or positive semidefiniteness.

## Main declarations

* `Matrix.IsStandardized`: predicate asserting every diagonal entry of a square matrix equals `1`.
* `Matrix.elliptope`: the set
  `{R : Matrix (Fin d) (Fin d) ℝ | R.PosSemidef ∧ R.IsStandardized}`.
* `Matrix.blockDiagOne`: block-diagonal identity extension `diag(M, I_m)` on `Fin (d + m)`.
* `Matrix.abs_apply_le_one_of_mem_elliptope`, `Matrix.mem_Icc_of_mem_elliptope`: entrywise bounds
  `|R i j| ≤ 1` for `R ∈ elliptope d`.
* `Matrix.convex_elliptope`, `Matrix.isClosed_elliptope`, `Matrix.isCompact_elliptope`,
  `Matrix.isBounded_elliptope`: convex and topological properties of `elliptope d`.
* `Matrix.elliptopeExtremePoints`: extreme points `(elliptope d).extremePoints ℝ`, with
  `Matrix.closure_convexHull_elliptopeExtremePoints`.
* `Matrix.unitRowMatrices`: set `{A : Matrix (Fin d) (Fin k) ℝ | ∀ i, ∑ s, (A i s) ^ 2 = 1}`.
* `Matrix.IsRankDecomposition`: predicate `R = A * Aᵀ ∧ A.rank = k`.
* `Matrix.exists_isRankDecomposition_of_mem_elliptope`,
  `Matrix.mem_elliptope_and_rank_eq_iff_exists_unitRowMatrices`,
  `Matrix.exists_injective_submatrix_invertible_of_isRankDecomposition`: existence of rank
  decompositions and invertible `k × k` row blocks.
* `Matrix.padCols`: zero-column padding from `Fin k` to `Fin m` columns.
* `Matrix.exists_orthogonal_colCompression_of_mem_unitRowMatrices`: orthogonal right-compression
  of a unit-row matrix to a zero-padded rank decomposition.
* `Matrix.exists_elliptope_witnesses`, `Matrix.one_notMem_elliptopeExtremePoints_two`: positive
  and negative `Fin 2` witnesses.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Standardized matrices -/

section IsStandardized

variable {m n R : Type*}

/-- A square matrix is standardized if every diagonal entry equals `1`. -/
def IsStandardized [One R] (M : Matrix n n R) : Prop :=
  ∀ i, M i i = 1

/-- Definitional equation for `Matrix.IsStandardized`. -/
theorem isStandardized_def [One R] (M : Matrix n n R) :
    M.IsStandardized ↔ ∀ i, M i i = 1 :=
  Iff.rfl

@[simp, grind =]
theorem isStandardized_iff [One R] {M : Matrix n n R} :
    M.IsStandardized ↔ ∀ i, M i i = 1 :=
  Iff.rfl

theorem IsStandardized.diag_apply [One R] {M : Matrix n n R} (hM : M.IsStandardized) (i : n) :
    M i i = 1 :=
  hM i

theorem isStandardized_one [DecidableEq n] [Zero R] [One R] :
    (1 : Matrix n n R).IsStandardized :=
  fun i ↦ one_apply_eq i

@[grind =]
theorem isStandardized_transpose_iff [One R] {M : Matrix n n R} :
    Mᵀ.IsStandardized ↔ M.IsStandardized :=
  Iff.rfl

theorem IsStandardized.transpose [One R] {M : Matrix n n R} (hM : M.IsStandardized) :
    Mᵀ.IsStandardized :=
  hM

@[grind =]
theorem isStandardized_conjTranspose_iff [Semiring R] [StarRing R] {M : Matrix n n R} :
    Mᴴ.IsStandardized ↔ M.IsStandardized := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ by simp [h i]⟩
  have hi := h i
  rw [conjTranspose_apply] at hi
  simpa using congrArg star hi

theorem IsStandardized.conjTranspose [Semiring R] [StarRing R] {M : Matrix n n R}
    (hM : M.IsStandardized) : Mᴴ.IsStandardized :=
  isStandardized_conjTranspose_iff.mpr hM

theorem IsStandardized.submatrix [One R] {M : Matrix n n R} (hM : M.IsStandardized) (e : m → n) :
    (M.submatrix e e).IsStandardized :=
  fun i ↦ hM (e i)

@[grind =]
theorem isStandardized_submatrix_equiv [One R] {M : Matrix n n R} (e : m ≃ n) :
    (M.submatrix e e).IsStandardized ↔ M.IsStandardized :=
  ⟨fun h i ↦ by simpa using h (e.symm i), fun h ↦ h.submatrix e⟩

@[grind =]
theorem isStandardized_reindex_iff [One R] {M : Matrix n n R} (e : n ≃ m) :
    (M.reindex e e).IsStandardized ↔ M.IsStandardized :=
  isStandardized_submatrix_equiv e.symm

@[grind =]
theorem isStandardized_fromBlocks_iff [One R] {A : Matrix m m R} {B : Matrix m n R}
    {C : Matrix n m R} {D : Matrix n n R} :
    (fromBlocks A B C D).IsStandardized ↔ A.IsStandardized ∧ D.IsStandardized := by
  constructor
  · intro h
    exact ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩
  · rintro ⟨hA, hD⟩ (i | j)
    · exact hA i
    · exact hD j

theorem IsStandardized.fromBlocks [One R] {A : Matrix m m R} {B : Matrix m n R}
    {C : Matrix n m R} {D : Matrix n n R} (hA : A.IsStandardized) (hD : D.IsStandardized) :
    (fromBlocks A B C D).IsStandardized :=
  isStandardized_fromBlocks_iff.mpr ⟨hA, hD⟩

theorem IsStandardized.hadamard [MulOneClass R] {A B : Matrix n n R}
    (hA : A.IsStandardized) (hB : B.IsStandardized) : (A ⊙ B).IsStandardized :=
  fun i ↦ by simp [hA i, hB i]

theorem IsStandardized.affine_comb [Semiring R] {A B : Matrix n n R}
    (hA : A.IsStandardized) (hB : B.IsStandardized) {a b : R} (hab : a + b = 1) :
    (a • A + b • B).IsStandardized := by
  intro i
  simp [hA i, hB i, hab]

theorem convex_isStandardized : Convex ℝ {M : Matrix n n ℝ | M.IsStandardized} := by
  intro A hA B hB a b _ _ hab
  exact hA.affine_comb hB hab

theorem isClosed_isStandardized [TopologicalSpace R] [T1Space R] [One R] :
    IsClosed {M : Matrix n n R | M.IsStandardized} := by
  have heq : {M : Matrix n n R | M.IsStandardized} = ⋂ i : n, {M : Matrix n n R | M i i = 1} := by
    ext M
    simp [IsStandardized]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (continuous_id.matrix_elem i i)

end IsStandardized

/-! ### 2. The elliptope and block-identity extension -/

section Elliptope

/-- The `d`-dimensional real elliptope (set of `d × d` real correlation matrices):
all real `d × d` positive semidefinite matrices with unit diagonal entries. -/
def elliptope (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {R | R.PosSemidef ∧ R.IsStandardized}

/-- Definitional equation for `Matrix.elliptope`. -/
theorem elliptope_def (d : ℕ) :
    elliptope d = {R : Matrix (Fin d) (Fin d) ℝ | R.PosSemidef ∧ R.IsStandardized} :=
  rfl

@[simp, grind =]
theorem mem_elliptope_iff {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ elliptope d ↔ R.PosSemidef ∧ R.IsStandardized :=
  Iff.rfl

theorem posSemidef_of_mem_elliptope {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) : R.PosSemidef :=
  hR.1

theorem isStandardized_of_mem_elliptope {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) : R.IsStandardized :=
  hR.2

theorem isSymm_of_mem_elliptope {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) : R.IsSymm :=
  isHermitian_iff_isSymm.mp hR.1.isHermitian

theorem diag_eq_one_of_mem_elliptope {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) (i : Fin d) : R i i = 1 :=
  hR.2 i

theorem one_mem_elliptope (d : ℕ) : (1 : Matrix (Fin d) (Fin d) ℝ) ∈ elliptope d :=
  ⟨PosSemidef.one, isStandardized_one⟩

theorem elliptope_nonempty (d : ℕ) : (elliptope d).Nonempty :=
  ⟨1, one_mem_elliptope d⟩

theorem submatrix_mem_elliptope {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) (e : Fin m → Fin d) :
    R.submatrix e e ∈ elliptope m :=
  ⟨hR.1.submatrix e, hR.2.submatrix e⟩

theorem hadamard_mem_elliptope {d : ℕ} {R S : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) (hS : S ∈ elliptope d) :
    R ⊙ S ∈ elliptope d :=
  ⟨hR.1.hadamard hS.1, hR.2.hadamard hS.2⟩

/-- Entrywise Cauchy–Schwarz bound for correlation matrices: every entry of `R ∈ elliptope d`
satisfies `|R i j| ≤ 1`. -/
theorem abs_apply_le_one_of_mem_elliptope {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) (i j : Fin d) : |R i j| ≤ 1 := by
  have hsymm : R j i = R i j := (isSymm_of_mem_elliptope hR).apply i j
  have hplus := hR.1.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  have hminus := hR.1.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, mulVec_single_one, single_dotProduct, one_mul,
    col_apply, hR.2 i, hR.2 j, hsymm] at hplus hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every entry of `R ∈ elliptope d` lies in the closed interval `[-1, 1]`. -/
theorem mem_Icc_of_mem_elliptope {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) (i j : Fin d) : R i j ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_apply_le_one_of_mem_elliptope hR i j)

/-- Block-diagonal extension of a `d × d` matrix `M` by the `m × m` identity matrix, yielding a
`(d + m) × (d + m)` matrix `diag(M, I_m)` indexed by `Fin (d + m)`. -/
def blockDiagOne {d : ℕ} {R : Type*} [Zero R] [One R] (m : ℕ) (M : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (d + m)) (Fin (d + m)) R :=
  (fromBlocks M (0 : Matrix (Fin d) (Fin m) R) (0 : Matrix (Fin m) (Fin d) R)
    (1 : Matrix (Fin m) (Fin m) R)).reindex finSumFinEquiv finSumFinEquiv

/-- Definitional equation for `Matrix.blockDiagOne`. -/
theorem blockDiagOne_def {d : ℕ} {R : Type*} [Zero R] [One R] (m : ℕ)
    (M : Matrix (Fin d) (Fin d) R) :
    blockDiagOne m M =
      (fromBlocks M (0 : Matrix (Fin d) (Fin m) R) (0 : Matrix (Fin m) (Fin d) R)
        (1 : Matrix (Fin m) (Fin m) R)).reindex finSumFinEquiv finSumFinEquiv :=
  rfl

@[simp, grind =]
theorem blockDiagOne_apply_castAdd_castAdd {d m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin d) (Fin d) R) (i j : Fin d) :
    blockDiagOne m M (Fin.castAdd m i) (Fin.castAdd m j) = M i j := by
  simp [blockDiagOne, reindex_apply]

@[simp, grind =]
theorem blockDiagOne_apply_castAdd_natAdd {d m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin d) (Fin d) R) (i : Fin d) (j : Fin m) :
    blockDiagOne m M (Fin.castAdd m i) (Fin.natAdd d j) = 0 := by
  simp [blockDiagOne, reindex_apply]

@[simp, grind =]
theorem blockDiagOne_apply_natAdd_castAdd {d m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin d) (Fin d) R) (i : Fin m) (j : Fin d) :
    blockDiagOne m M (Fin.natAdd d i) (Fin.castAdd m j) = 0 := by
  simp [blockDiagOne, reindex_apply]

@[simp, grind =]
theorem blockDiagOne_apply_natAdd_natAdd {d m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin d) (Fin d) R) (i j : Fin m) :
    blockDiagOne m M (Fin.natAdd d i) (Fin.natAdd d j) = (1 : Matrix (Fin m) (Fin m) R) i j := by
  simp [blockDiagOne, reindex_apply]

@[simp, grind =]
theorem blockDiagOne_submatrix_castAdd {d m : ℕ} {R : Type*} [Zero R] [One R]
    (M : Matrix (Fin d) (Fin d) R) :
    (blockDiagOne m M).submatrix (Fin.castAdd m) (Fin.castAdd m) = M := by
  ext i j
  exact blockDiagOne_apply_castAdd_castAdd M i j

theorem blockDiagOne_posSemidef {d m : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) : (blockDiagOne m M).PosSemidef := by
  rw [blockDiagOne, reindex_apply, posSemidef_submatrix_equiv]
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [isHermitian_iff_isSymm]
    exact (isHermitian_iff_isSymm.mp hM.isHermitian).fromBlocks transpose_zero isSymm_one
  · rw [fromBlocks_mulVec, dotProduct_block]
    have h1 := hM.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 := PosSemidef.one.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    simp only [star_trivial, zero_mulVec, add_zero, zero_add, one_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr] at h1 h2 ⊢
    exact add_nonneg h1 h2

theorem blockDiagOne_isStandardized {d m : ℕ} {R : Type*} [Zero R] [One R]
    {M : Matrix (Fin d) (Fin d) R} (hM : M.IsStandardized) :
    (blockDiagOne m M).IsStandardized := by
  rw [blockDiagOne, isStandardized_reindex_iff]
  exact hM.fromBlocks isStandardized_one

/-- Block-diagonal extension `diag(R, I_m)` preserves membership in the elliptope. -/
theorem blockDiagOne_mem_elliptope {d m : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) : blockDiagOne m R ∈ elliptope (d + m) :=
  ⟨blockDiagOne_posSemidef hR.1, blockDiagOne_isStandardized hR.2⟩

/-- The `d`-dimensional elliptope is convex. -/
theorem convex_elliptope (d : ℕ) : Convex ℝ (elliptope d) := by
  intro A hA B hB a b ha hb hab
  exact ⟨(hA.1.smul ha).add (hB.1.smul hb), hA.2.affine_comb hB.2 hab⟩

/-- The `d`-dimensional elliptope is closed in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isClosed_elliptope (d : ℕ) : IsClosed (elliptope d) :=
  isClosed_setOfPred_posSemidef.inter isClosed_isStandardized

/-- The `d`-dimensional elliptope is compact in `Matrix (Fin d) (Fin d) ℝ`. -/
theorem isCompact_elliptope (d : ℕ) : IsCompact (elliptope d) := by
  have hsub : elliptope d ⊆ Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin d ↦
      Set.Icc (-1 : ℝ) 1 := by
    intro R hR i _ j _
    exact mem_Icc_of_mem_elliptope hR i j
  have hbox : IsCompact
      (Set.univ.pi fun _ : Fin d ↦ Set.univ.pi fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset (isClosed_elliptope d) hsub

/-- The `d`-dimensional elliptope is bounded under the elementwise supremum norm. -/
theorem isBounded_elliptope (d : ℕ) :
    let _ := Matrix.seminormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)
    Bornology.IsBounded (elliptope d) := by
  let _ := Matrix.seminormedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)
  refine (Metric.isBounded_closedBall (x := (0 : Matrix (Fin d) (Fin d) ℝ)) (r := 1)).subset ?_
  intro R hR
  rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
  intro i j
  exact abs_apply_le_one_of_mem_elliptope hR i j

/-- The set of extreme points of the `d`-dimensional elliptope. -/
def elliptopeExtremePoints (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  (elliptope d).extremePoints ℝ

/-- Definitional equation for `Matrix.elliptopeExtremePoints`. -/
theorem elliptopeExtremePoints_def (d : ℕ) :
    elliptopeExtremePoints d = (elliptope d).extremePoints ℝ :=
  rfl

@[simp, grind =]
theorem mem_elliptopeExtremePoints_iff {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ elliptopeExtremePoints d ↔ R ∈ (elliptope d).extremePoints ℝ :=
  Iff.rfl

theorem elliptopeExtremePoints_subset (d : ℕ) :
    elliptopeExtremePoints d ⊆ elliptope d :=
  extremePoints_subset

theorem elliptopeExtremePoints_nonempty (d : ℕ) :
    (elliptopeExtremePoints d).Nonempty := by
  let _ := Matrix.normedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin d) (n := Fin d) (α := ℝ)
  have _ : LocallyConvexSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    NormedSpace.toLocallyConvexSpace' ℝ
  exact (isCompact_elliptope d).extremePoints_nonempty (elliptope_nonempty d)

/-- By the Krein–Milman theorem, the elliptope equals the closure of the convex hull of its
extreme points. -/
theorem closure_convexHull_elliptopeExtremePoints (d : ℕ) :
    closure (convexHull ℝ (elliptopeExtremePoints d)) = elliptope d := by
  let _ := Matrix.normedAddCommGroup (m := Fin d) (n := Fin d) (α := ℝ)
  let _ := Matrix.normedSpace (R := ℝ) (m := Fin d) (n := Fin d) (α := ℝ)
  have _ : LocallyConvexSpace ℝ (Matrix (Fin d) (Fin d) ℝ) :=
    NormedSpace.toLocallyConvexSpace' ℝ
  exact closure_convexHull_extremePoints (isCompact_elliptope d) (convex_elliptope d)

end Elliptope

/-! ### 3. Unit-row matrices and rank decompositions -/

section UnitRowAndRankDecomposition

/-- The set of real `d × k` matrices whose rows are Euclidean unit vectors in `ℝ^k`. -/
def unitRowMatrices (d k : ℕ) : Set (Matrix (Fin d) (Fin k) ℝ) :=
  {A | ∀ i, ∑ s, (A i s) ^ 2 = 1}

/-- Definitional equation for `Matrix.unitRowMatrices`. -/
theorem unitRowMatrices_def (d k : ℕ) :
    unitRowMatrices d k = {A : Matrix (Fin d) (Fin k) ℝ | ∀ i, ∑ s, (A i s) ^ 2 = 1} :=
  rfl

@[simp, grind =]
theorem mem_unitRowMatrices_iff {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ} :
    A ∈ unitRowMatrices d k ↔ ∀ i, ∑ s, (A i s) ^ 2 = 1 :=
  Iff.rfl

theorem mem_unitRowMatrices_iff_isStandardized_mul_transpose_self {d k : ℕ}
    {A : Matrix (Fin d) (Fin k) ℝ} :
    A ∈ unitRowMatrices d k ↔ (A * Aᵀ).IsStandardized := by
  simp [unitRowMatrices, IsStandardized, Matrix.mul_apply, sq]

theorem mul_transpose_self_mem_elliptope {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : A ∈ unitRowMatrices d k) : A * Aᵀ ∈ elliptope d := by
  refine ⟨?_, mem_unitRowMatrices_iff_isStandardized_mul_transpose_self.mp hA⟩
  simpa using posSemidef_self_mul_conjTranspose A

theorem mul_orthogonal_mem_unitRowMatrices {d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : A ∈ unitRowMatrices d k) {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q * Qᵀ = 1) :
    A * Q ∈ unitRowMatrices d k := by
  rw [mem_unitRowMatrices_iff_isStandardized_mul_transpose_self] at hA ⊢
  have hmul : (A * Q) * (A * Q)ᵀ = A * Aᵀ := by
    calc (A * Q) * (A * Q)ᵀ = A * (Q * Qᵀ) * Aᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = A * Aᵀ := by rw [hQ, Matrix.mul_one]
  rwa [hmul]

/-- A real `d × k` matrix `A` is a rank decomposition of a `d × d` real matrix `R` if
`R = A * Aᵀ` and `A` has full column rank `k`. -/
def IsRankDecomposition {d k : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  R = A * Aᵀ ∧ A.rank = k

/-- Definitional equation for `Matrix.IsRankDecomposition`. -/
theorem isRankDecomposition_def {d k : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin d) (Fin k) ℝ) :
    R.IsRankDecomposition A ↔ R = A * Aᵀ ∧ A.rank = k :=
  Iff.rfl

@[simp, grind =]
theorem isRankDecomposition_iff {d k : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {A : Matrix (Fin d) (Fin k) ℝ} :
    R.IsRankDecomposition A ↔ R = A * Aᵀ ∧ A.rank = k :=
  Iff.rfl

theorem IsRankDecomposition.eq_mul_transpose {d k : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {A : Matrix (Fin d) (Fin k) ℝ} (h : R.IsRankDecomposition A) :
    R = A * Aᵀ :=
  h.1

theorem IsRankDecomposition.rank_right {d k : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {A : Matrix (Fin d) (Fin k) ℝ} (h : R.IsRankDecomposition A) :
    A.rank = k :=
  h.2

theorem IsRankDecomposition.rank_left {d k : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {A : Matrix (Fin d) (Fin k) ℝ} (h : R.IsRankDecomposition A) :
    R.rank = k := by
  rw [h.1]
  have hconj : A * Aᵀ = (Aᵀ)ᴴ * Aᵀ := by simp
  rw [hconj, rank_conjTranspose_mul_self, rank_transpose, h.2]

theorem IsRankDecomposition.mem_unitRowMatrices {d k : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    {A : Matrix (Fin d) (Fin k) ℝ} (h : R.IsRankDecomposition A) (hR : R ∈ elliptope d) :
    A ∈ unitRowMatrices d k := by
  rw [mem_unitRowMatrices_iff_isStandardized_mul_transpose_self, ← h.1]
  exact hR.2

/-- Every matrix `R ∈ elliptope d` of rank `k` admits a rank decomposition
`A ∈ unitRowMatrices d k` with `R = A * Aᵀ` and `A.rank = k`. -/
theorem exists_isRankDecomposition_of_mem_elliptope {d k : ℕ} {R : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ elliptope d) (hrk : R.rank = k) :
    ∃ A : Matrix (Fin d) (Fin k) ℝ, A ∈ unitRowMatrices d k ∧ R.IsRankDecomposition A := by
  have hle : R.rank ≤ Fintype.card (Fin k) := by simp [hrk]
  obtain ⟨C, hC⟩ := hR.1.exists_eq_conjTranspose_mul_self_of_rank_le hle
  refine ⟨Cᵀ, ?_, ?_, ?_⟩
  · rw [mem_unitRowMatrices_iff_isStandardized_mul_transpose_self]
    have hEq : Cᵀ * (Cᵀ)ᵀ = R := by simpa using hC.symm
    rw [hEq]
    exact hR.2
  · simpa using hC
  · have hEq : R = Cᵀ * C := by simpa using hC
    have hcard : R.rank = Fintype.card (Fin k) := by simp [hrk]
    simpa using rank_left_factor_eq hcard hEq

/-- A `d × d` real matrix `R` belongs to `elliptope d` and has rank `k` if and only if it admits
a rank decomposition `A ∈ unitRowMatrices d k`. -/
theorem mem_elliptope_and_rank_eq_iff_exists_unitRowMatrices {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} :
    R ∈ elliptope d ∧ R.rank = k ↔
      ∃ A : Matrix (Fin d) (Fin k) ℝ,
        A ∈ unitRowMatrices d k ∧ R.IsRankDecomposition A := by
  refine ⟨fun ⟨hR, hrk⟩ ↦ exists_isRankDecomposition_of_mem_elliptope hR hrk, ?_⟩
  rintro ⟨A, hA, hdec⟩
  exact ⟨hdec.1 ▸ mul_transpose_self_mem_elliptope hA, hdec.rank_left⟩

/-- A full column-rank `d × k` factor in a rank decomposition contains an invertible `k × k` row
submatrix. -/
theorem exists_injective_submatrix_invertible_of_isRankDecomposition {d k : ℕ}
    {R : Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin k) ℝ}
    (h : R.IsRankDecomposition A) :
    ∃ r : Fin k ↪ Fin d, IsUnit (A.submatrix r id).det := by
  have hle : k ≤ A.rank := h.2.ge
  obtain ⟨r, c, hdet⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp hle
  have hbij : Function.Bijective c := (Finite.injective_iff_bijective).mp c.injective
  let e : Equiv.Perm (Fin k) := Equiv.ofBijective c hbij
  have hsub : A.submatrix r c = (A.submatrix r id).submatrix id e := by
    ext i j
    rfl
  rw [hsub, det_permute'] at hdet
  have hdet' : (A.submatrix r id).det ≠ 0 := by
    intro hzero
    exact hdet (by simp [hzero])
  exact ⟨r, isUnit_iff_ne_zero.mpr hdet'⟩

end UnitRowAndRankDecomposition

/-! ### 4. Column padding and orthogonal column compression -/

section ColumnPaddingAndCompression

/-- Pad a `d × k` matrix `A` on the right with zero columns (or truncate if `m < k`) to obtain a
`d × m` matrix. -/
def padCols (m : ℕ) {d k : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin d) (Fin k) R) :
    Matrix (Fin d) (Fin m) R :=
  of fun (i : Fin d) (s : Fin m) ↦ if h : (s : ℕ) < k then A i ⟨s, h⟩ else 0

/-- Definitional equation for `Matrix.padCols`. -/
theorem padCols_def (m : ℕ) {d k : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin d) (Fin k) R) :
    padCols m A =
      of fun (i : Fin d) (s : Fin m) ↦ if h : (s : ℕ) < k then A i ⟨s, h⟩ else 0 :=
  rfl

@[simp, grind =]
theorem padCols_apply_of_lt {m d k : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin d) (Fin k) R)
    (i : Fin d) {s : Fin m} (hs : (s : ℕ) < k) :
    padCols m A i s = A i ⟨s, hs⟩ := by
  simp [padCols, hs]

@[simp, grind =]
theorem padCols_apply_of_ge {m d k : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin d) (Fin k) R)
    (i : Fin d) {s : Fin m} (hs : k ≤ (s : ℕ)) :
    padCols m A i s = 0 := by
  simp [padCols, not_lt.mpr hs]

@[grind =]
theorem padCols_apply_castLE {m d k : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin d) (Fin k) R)
    (hkm : k ≤ m) (i : Fin d) (s : Fin k) :
    padCols m A i (Fin.castLE hkm s) = A i s := by
  simp [padCols]

@[simp, grind =]
theorem padCols_self {d k : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin d) (Fin k) R) :
    padCols k A = A := by
  ext i s
  simp [padCols]

/-- For `k ≤ m`, zero-column padding preserves the outer product `A * Aᵀ`. -/
theorem padCols_mul_transpose_self {m d k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin d) (Fin k) R) (hkm : k ≤ m) :
    padCols m A * (padCols m A)ᵀ = A * Aᵀ := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply]
  refine (Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hkm))
    (Finset.subset_univ _) fun s _ hs ↦ ?_).symm.trans ?_
  · have hge : k ≤ (s : ℕ) := by
      by_contra hlt
      exact hs (Finset.mem_image.mpr ⟨⟨s, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padCols_apply_of_ge A i hge]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hkm hab)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp

/-- For `k ≤ m`, multiplying `padCols m A` by a vector `v : Fin m → R` depends only on the first
`k` coordinates of `v`. -/
theorem padCols_mulVec {m d k : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin d) (Fin k) R) (hkm : k ≤ m) (v : Fin m → R) :
    padCols m A *ᵥ v = A *ᵥ (fun s : Fin k ↦ v (Fin.castLE hkm s)) := by
  ext i
  simp only [mulVec, dotProduct]
  refine (Finset.sum_subset (s₁ := Finset.univ.image (Fin.castLE hkm))
    (Finset.subset_univ _) fun s _ hs ↦ ?_).symm.trans ?_
  · have hge : k ≤ (s : ℕ) := by
      by_contra hlt
      exact hs (Finset.mem_image.mpr ⟨⟨s, not_le.mp hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padCols_apply_of_ge A i hge]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hkm hab)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp

theorem padCols_mem_unitRowMatrices {m d k : ℕ} {A : Matrix (Fin d) (Fin k) ℝ}
    (hA : A ∈ unitRowMatrices d k) (hkm : k ≤ m) :
    padCols m A ∈ unitRowMatrices d m := by
  rw [mem_unitRowMatrices_iff_isStandardized_mul_transpose_self,
    padCols_mul_transpose_self A hkm,
    ← mem_unitRowMatrices_iff_isStandardized_mul_transpose_self]
  exact hA

/-- For `k ≤ m`, zero-column padding preserves matrix rank over a field. -/
theorem rank_padCols {m d k : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin d) (Fin k) K) (hkm : k ≤ m) :
    (padCols m A).rank = A.rank := by
  have hrange : LinearMap.range (padCols m A).mulVecLin = LinearMap.range A.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨fun s ↦ v (Fin.castLE hkm s), (padCols_mulVec A hkm v).symm⟩
    · rintro ⟨u, rfl⟩
      refine ⟨fun s : Fin m ↦ if h : (s : ℕ) < k then u ⟨s, h⟩ else 0, ?_⟩
      rw [padCols_mulVec A hkm]
      congr 1
      ext s
      simp
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, hrange]

/-- **Orthogonal column compression**: every `d × m` unit-row matrix `A` of rank `k` can be
right-multiplied by an `m × m` orthogonal matrix `Q` (`Q * Qᵀ = 1`) to yield `padCols m Ā`,
where `Ā ∈ unitRowMatrices d k` is a rank decomposition of `A * Aᵀ`. -/
theorem exists_orthogonal_colCompression_of_mem_unitRowMatrices {d m k : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} (hA : A ∈ unitRowMatrices d m) (hrk : A.rank = k) :
    ∃ (Q : Matrix (Fin m) (Fin m) ℝ) (A_bar : Matrix (Fin d) (Fin k) ℝ),
      Q * Qᵀ = 1 ∧
      A_bar ∈ unitRowMatrices d k ∧
      (A * Aᵀ).IsRankDecomposition A_bar ∧
      A * Q = padCols m A_bar := by
  have hkm : k ≤ m := by
    rw [← hrk]
    simpa using A.rank_le_card_width
  have hRmem : A * Aᵀ ∈ elliptope d := mul_transpose_self_mem_elliptope hA
  have hRrk : (A * Aᵀ).rank = k := by
    have hconj : A * Aᵀ = (Aᵀ)ᴴ * Aᵀ := by simp
    rw [hconj, rank_conjTranspose_mul_self, rank_transpose, hrk]
  obtain ⟨A_bar, hAbar_unit, hAbar_dec⟩ :=
    exists_isRankDecomposition_of_mem_elliptope hRmem hRrk
  have hgram : (Aᵀ)ᴴ * Aᵀ = ((padCols m A_bar)ᵀ)ᴴ * (padCols m A_bar)ᵀ := by
    simpa [padCols_mul_transpose_self A_bar hkm] using hAbar_dec.1
  obtain ⟨U, hU⟩ := TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul.mp hgram
  refine ⟨(U : Matrix (Fin m) (Fin m) ℝ)ᵀ, A_bar, ?_, hAbar_unit, hAbar_dec, ?_⟩
  · have hUU : (U : Matrix (Fin m) (Fin m) ℝ)ᴴ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      mem_unitaryGroup_iff'.mp U.property
    simpa using hUU
  · have htr := congrArg transpose hU
    simpa [transpose_mul] using htr.symm

end ColumnPaddingAndCompression

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses

/-- Explicit `Fin 2` witnesses for `Matrix.elliptope`: the identity and all-ones matrix lie in
`elliptope 2`, while a zero-diagonal matrix and a standardized matrix with off-diagonal entry `2`
fail membership. -/
theorem exists_elliptope_witnesses :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ elliptope 2 ∧
    (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) ∈ elliptope 2 ∧
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ∉ elliptope 2 ∧
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else 2) ∉ elliptope 2 := by
  refine ⟨one_mem_elliptope 2, ?_, ?_, ?_⟩
  · refine ⟨?_, fun _ ↦ rfl⟩
    exact TauCeti.posSemidef_const_one (R := ℝ) (α := Fin 2)
  · intro h0
    have hdiag := h0.2 0
    simp at hdiag
  · intro hbad
    have hle := abs_apply_le_one_of_mem_elliptope hbad 0 1
    norm_num at hle

/-- In dimension `2`, the identity matrix is not an extreme point of the elliptope: it is the
midpoint of the rank-one correlation matrices `(1, 1)(1, 1)ᵀ` and `(1, -1)(1, -1)ᵀ`. -/
theorem one_notMem_elliptopeExtremePoints_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ∉ elliptopeExtremePoints 2 := by
  intro hext
  let v₁ : Matrix (Fin 2) (Fin 1) ℝ := of fun _ _ ↦ 1
  let v₂ : Matrix (Fin 2) (Fin 1) ℝ := of fun i _ ↦ if i = 0 then 1 else -1
  let J₁ : Matrix (Fin 2) (Fin 2) ℝ := v₁ * v₁ᵀ
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := v₂ * v₂ᵀ
  have hJ₁ : J₁ ∈ elliptope 2 := by
    refine mul_transpose_self_mem_elliptope ?_
    intro i
    simp [v₁]
  have hJ₂ : J₂ ∈ elliptope 2 := by
    refine mul_transpose_self_mem_elliptope ?_
    intro i
    fin_cases i <;> simp [v₂]
  have hseg : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ openSegment ℝ J₁ J₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J₁, J₂, v₁, v₂, Matrix.mul_apply] <;> norm_num
  have heq : J₁ = 1 := (mem_extremePoints.mp hext).2 J₁ hJ₁ J₂ hJ₂ hseg |>.1
  have h01 := congrFun₂ heq 0 1
  simp [J₁, v₁, Matrix.mul_apply] at h01

end Witnesses

end Matrix
