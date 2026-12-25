module

public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Order.Prod.Lex.Basic

import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Block-Tiled Left-Looking Cholesky Factorization

This module develops the unique positive-diagonal outer Cholesky factorization (`L * Lᵀ = A`) on
arbitrary finite linear orders, left matrix square roots (`X * Xᵀ = P`) together with Cholesky and
`CFC.sqrt` existence, a block-tile reindexing calculus on `Fin nb × Fin m`, and the exact
left-looking block Cholesky algorithm together with its recursive Schur-complement characterization,
uniqueness, low-rank tile update factorization identity, and concrete `2 × 2`-block (`4 × 4`)
positive and negative witnesses.

## Main declarations

- **Unique positive-diagonal outer Cholesky factor and left matrix square roots**:
  - `Matrix.PosDef.choleskyFactor`, `Matrix.PosDef.choleskyFactor_def`,
    `Matrix.PosDef.isLowerTriangular_choleskyFactor`, `Matrix.PosDef.choleskyFactor_diag_pos`,
    `Matrix.PosDef.choleskyFactor_mul_transpose`, `Matrix.PosDef.det_choleskyFactor_pos`,
    `Matrix.PosDef.isUnit_choleskyFactor`, `Matrix.PosDef.isUnit_choleskyFactor_transpose`,
    `Matrix.eq_of_isLowerTriangular_mul_transpose_eq`,
    `Matrix.PosDef.eq_choleskyFactor_of_isLowerTriangular`,
    `Matrix.PosDef.eq_choleskyFactor_iff`.
  - `Matrix.IsLeftSqrt`, `Matrix.isLeftSqrt_def`, `Matrix.isLeftSqrt_iff`,
    `Matrix.IsLeftSqrt.isSymm`, `Matrix.IsLeftSqrt.posSemidef`,
    `Matrix.isLeftSqrt_smul`, `Matrix.PosDef.isLeftSqrt_choleskyFactor`,
    `Matrix.isLeftSqrt_cfcSqrt`.
- **Block-tile reindexing on `Fin nb × Fin m`**:
  - `Matrix.tile`, `Matrix.tile_def`, `Matrix.tile_apply`,
    `Matrix.ofTiles`, `Matrix.ofTiles_def`, `Matrix.ofTiles_apply`,
    `Matrix.tile_ofTiles`, `Matrix.ofTiles_tile`,
    `Matrix.tile_zero`, `Matrix.tile_one`, `Matrix.tile_add`, `Matrix.tile_sub`,
    `Matrix.tile_neg`, `Matrix.tile_transpose`, `Matrix.tile_mul`,
    `Matrix.ofTiles_transpose`, `Matrix.ofTiles_mul`,
    `Matrix.isLowerTriangular_reindex_toLex_ofTiles_iff`,
    `Matrix.isLowerTriangular_reindex_toLex_iff`.
- **Left-looking block Cholesky algorithm**:
  - `Matrix.PosDef.reindex_toLex`,
    `Matrix.PosDef.leftLookingCholesky`, `Matrix.PosDef.leftLookingCholesky_def`,
    `Matrix.PosDef.leftLookingCholeskyTile`, `Matrix.PosDef.leftLookingCholeskyTile_def`,
    `Matrix.PosDef.leftLookingSchur`, `Matrix.PosDef.leftLookingSchur_def`,
    `Matrix.PosDef.leftLookingCholesky_mul_transpose`,
    `Matrix.PosDef.leftLookingCholesky_reindex_toLex_isLowerTriangular`,
    `Matrix.PosDef.leftLookingCholesky_diag_pos`,
    `Matrix.PosDef.leftLookingCholeskyTile_eq_zero_of_lt`,
    `Matrix.PosDef.leftLookingCholeskyTile_diag_isLowerTriangular`,
    `Matrix.PosDef.leftLookingCholeskyTile_diag_pos`,
    `Matrix.PosDef.isUnit_leftLookingCholeskyTile_diag`,
    `Matrix.PosDef.leftLookingSchur_eq_tile_mul_transpose`,
    `Matrix.PosDef.leftLookingSchur_posDef`,
    `Matrix.PosDef.leftLookingCholeskyTile_diag`,
    `Matrix.PosDef.leftLookingCholeskyTile_subdiag`,
    `Matrix.PosDef.eq_leftLookingCholeskyTile_of_recurrence`,
    `Matrix.lowRankUpdate_eq`.
- **Concrete `2 × 2`-block (`4 × 4`) witnesses**:
  - `Matrix.blockCholeskyWitnessL`, `Matrix.blockCholeskyWitnessL_def`,
    `Matrix.blockCholeskyWitnessL_apply`,
    `Matrix.blockCholeskyWitnessA`, `Matrix.blockCholeskyWitnessA_def`,
    `Matrix.blockCholeskyWitnessA_apply`,
    `Matrix.blockCholeskyWitnessA_posDef`,
    `Matrix.blockCholeskyWitness_leftLookingCholesky`,
    `Matrix.blockCholeskyIndefiniteA`, `Matrix.blockCholeskyIndefiniteA_def`,
    `Matrix.blockCholeskyIndefiniteA_apply`.

## References

* Hasnaa Alzahrani, George Turkiyyah, Omar Knio, David Keyes, *Space-Fractional Diffusion with
  Variable Order and Diffusivity: Discretization and Direct Solution Strategies*,
  arXiv:2108.12772 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Unique Positive-Diagonal Outer Cholesky Factor -/

section OuterCholesky

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- The unique lower-triangular outer Cholesky factor `L` with strictly positive diagonal entries
satisfying `L * Lᵀ = A` for a real positive-definite matrix `A`. -/
noncomputable def PosDef.choleskyFactor {A : Matrix n n ℝ} (hA : A.PosDef) : Matrix n n ℝ :=
  hA.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose

/-- Definitional expansion of `Matrix.PosDef.choleskyFactor`. -/
theorem PosDef.choleskyFactor_def {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.choleskyFactor = hA.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose := by
  rfl

/-- `hA.choleskyFactor` is lower triangular. -/
theorem PosDef.isLowerTriangular_choleskyFactor {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.choleskyFactor.IsLowerTriangular :=
  hA.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec.1

/-- Outer Cholesky reconstruction identity `hA.choleskyFactor * hA.choleskyFactorᵀ = A`. -/
@[simp, grind =]
theorem PosDef.choleskyFactor_mul_transpose {A : Matrix n n ℝ} (hA : A.PosDef) :
    hA.choleskyFactor * hA.choleskyFactorᵀ = A :=
  hA.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec.2.2.symm

/-- Every diagonal entry of `hA.choleskyFactor` is strictly positive. -/
theorem PosDef.choleskyFactor_diag_pos {A : Matrix n n ℝ} (hA : A.PosDef) (i : n) :
    0 < hA.choleskyFactor i i := by
  have hnonneg : ∀ j, 0 ≤ hA.choleskyFactor j j :=
    hA.posSemidef.exists_isLowerTriangular_mul_transpose_self.choose_spec.2.1
  have hdet_pos : 0 < A.det := hA.det_pos
  have hdet_eq : A.det = (∏ j, hA.choleskyFactor j j) ^ 2 := by
    calc
      A.det = (hA.choleskyFactor * hA.choleskyFactorᵀ).det :=
        congrArg Matrix.det hA.choleskyFactor_mul_transpose.symm
      _ = hA.choleskyFactor.det * hA.choleskyFactorᵀ.det := det_mul _ _
      _ = (∏ j, hA.choleskyFactor j j) ^ 2 := by
        rw [det_transpose, det_of_isLowerTriangular _ hA.isLowerTriangular_choleskyFactor, sq]
  have hprod_ne : (∏ j, hA.choleskyFactor j j) ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow two_ne_zero] at hdet_eq
    linarith
  have hi_ne : hA.choleskyFactor i i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  exact lt_of_le_of_ne (hnonneg i) hi_ne.symm

/-- The determinant of `hA.choleskyFactor` is strictly positive. -/
theorem PosDef.det_choleskyFactor_pos {A : Matrix n n ℝ} (hA : A.PosDef) :
    0 < hA.choleskyFactor.det := by
  rw [det_of_isLowerTriangular _ hA.isLowerTriangular_choleskyFactor]
  exact Finset.prod_pos fun i _ ↦ hA.choleskyFactor_diag_pos i

/-- `hA.choleskyFactor` is invertible. -/
theorem PosDef.isUnit_choleskyFactor {A : Matrix n n ℝ} (hA : A.PosDef) :
    IsUnit hA.choleskyFactor :=
  (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA.det_choleskyFactor_pos.ne')

/-- The transpose `hA.choleskyFactorᵀ` is invertible. -/
theorem PosDef.isUnit_choleskyFactor_transpose {A : Matrix n n ℝ} (hA : A.PosDef) :
    IsUnit hA.choleskyFactorᵀ := by
  rw [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  exact hA.isUnit_choleskyFactor

/-- Uniqueness of the positive-diagonal lower-triangular outer Cholesky factor: if `L₁` and `L₂`
are lower triangular with strictly positive diagonal entries and `L₁ * L₁ᵀ = L₂ * L₂ᵀ`, then
`L₁ = L₂`. -/
theorem eq_of_isLowerTriangular_mul_transpose_eq {L₁ L₂ : Matrix n n ℝ}
    (hL₁ : L₁.IsLowerTriangular) (hL₂ : L₂.IsLowerTriangular)
    (hpos₁ : ∀ i, 0 < L₁ i i) (hpos₂ : ∀ i, 0 < L₂ i i)
    (heq : L₁ * L₁ᵀ = L₂ * L₂ᵀ) : L₁ = L₂ :=
  hL₁.eq_of_mul_transpose_self_eq hL₂ hpos₁ hpos₂ heq

/-- Any lower-triangular real matrix `L` with strictly positive diagonal entries satisfying
`L * Lᵀ = A` equals `hA.choleskyFactor`. -/
theorem PosDef.eq_choleskyFactor_of_isLowerTriangular {A L : Matrix n n ℝ} (hA : A.PosDef)
    (hL : L.IsLowerTriangular) (hpos : ∀ i, 0 < L i i) (hgram : L * Lᵀ = A) :
    L = hA.choleskyFactor :=
  eq_of_isLowerTriangular_mul_transpose_eq hL hA.isLowerTriangular_choleskyFactor
    hpos hA.choleskyFactor_diag_pos (hgram.trans hA.choleskyFactor_mul_transpose.symm)

/-- Global uniqueness characterization of the positive-diagonal outer Cholesky factor:
`L = hA.choleskyFactor` if and only if `L` is lower triangular with strictly positive diagonal
entries and satisfies `L * Lᵀ = A`. -/
theorem PosDef.eq_choleskyFactor_iff {A L : Matrix n n ℝ} (hA : A.PosDef) :
    L = hA.choleskyFactor ↔ L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = A := by
  refine ⟨?_, fun ⟨hL, hpos, hgram⟩ ↦ hA.eq_choleskyFactor_of_isLowerTriangular hL hpos hgram⟩
  rintro rfl
  exact ⟨hA.isLowerTriangular_choleskyFactor, hA.choleskyFactor_diag_pos,
    hA.choleskyFactor_mul_transpose⟩

end OuterCholesky

section LeftSqrt

open scoped MatrixOrder

variable {ι : Type*} [Fintype ι]

/-- Predicate asserting that `X` is a left matrix square root of `P`, i.e., `X * Xᵀ = P`. -/
@[expose] def IsLeftSqrt (X P : Matrix ι ι ℝ) : Prop := X * Xᵀ = P

/-- Definitional unfolding of `IsLeftSqrt X P`. -/
theorem isLeftSqrt_def (X P : Matrix ι ι ℝ) : X.IsLeftSqrt P ↔ X * Xᵀ = P := Iff.rfl

@[simp, grind =] theorem isLeftSqrt_iff {X P : Matrix ι ι ℝ} :
    X.IsLeftSqrt P ↔ X * Xᵀ = P := Iff.rfl

/-- Any matrix `P` admitting a left square root `X` (`X * Xᵀ = P`) is symmetric. -/
theorem IsLeftSqrt.isSymm {X P : Matrix ι ι ℝ} (h : X.IsLeftSqrt P) : P.IsSymm := by
  rw [← isLeftSqrt_iff.mp h, IsSymm, transpose_mul, transpose_transpose]

/-- Any matrix `P` admitting a left square root `X` (`X * Xᵀ = P`) is positive semidefinite. -/
theorem IsLeftSqrt.posSemidef {X P : Matrix ι ι ℝ} (h : X.IsLeftSqrt P) : P.PosSemidef := by
  rw [← isLeftSqrt_iff.mp h]
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X

/-- Nonnegative scalar scaling of left matrix square roots: if `0 ≤ c` and `X.IsLeftSqrt P`, then
`(Real.sqrt c • X).IsLeftSqrt (c • P)`. -/
theorem isLeftSqrt_smul {X P : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) (h : X.IsLeftSqrt P) :
    (Real.sqrt c • X).IsLeftSqrt (c • P) := by
  rw [isLeftSqrt_iff, transpose_smul, smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
    isLeftSqrt_iff.mp h]

/-- For a symmetric positive-definite matrix `A` on a finite linear order, `hA.choleskyFactor` is
a left matrix square root of `A`. -/
theorem PosDef.isLeftSqrt_choleskyFactor [LinearOrder ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.choleskyFactor.IsLeftSqrt A :=
  hA.choleskyFactor_mul_transpose

/-- For any symmetric positive-semidefinite matrix `P` over a finite index type `ι`, its continuous
functional calculus square root `CFC.sqrt P` is a left matrix square root of `P`. -/
theorem isLeftSqrt_cfcSqrt {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (let _ := Classical.decEq ι; CFC.sqrt P).IsLeftSqrt P := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hpsd : (CFC.sqrt P).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hsymm : (CFC.sqrt P)ᵀ = CFC.sqrt P := hpsd.isHermitian
  rw [isLeftSqrt_iff, hsymm]
  exact CFC.sqrt_mul_sqrt_self P (nonneg_iff_posSemidef.mpr hP)

end LeftSqrt

/-! ### 2. Block-Tile Reindexing on `Fin nb × Fin m` -/

section BlockTiles

section BasicTiles

variable {nb m : ℕ} {R : Type*}

/-- Extract the `(i, j)`-th `m × m` block tile from a matrix indexed by `Fin nb × Fin m`. -/
@[expose] def tile (A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) (i j : Fin nb) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r c ↦ A (i, r) (j, c)

/-- Definitional expansion of `Matrix.tile`. -/
theorem tile_def (A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) (i j : Fin nb) :
    A.tile i j = Matrix.of fun r c ↦ A (i, r) (j, c) :=
  rfl

/-- Entrywise evaluation of `Matrix.tile`. -/
@[simp, grind =]
theorem tile_apply (A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) (i j : Fin nb)
    (r c : Fin m) : A.tile i j r c = A (i, r) (j, c) :=
  rfl

/-- Assemble a matrix indexed by `Fin nb × Fin m` from an `nb × nb` grid of `m × m` tiles. -/
@[expose] def ofTiles (B : Fin nb → Fin nb → Matrix (Fin m) (Fin m) R) :
    Matrix (Fin nb × Fin m) (Fin nb × Fin m) R :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

/-- Definitional expansion of `Matrix.ofTiles`. -/
theorem ofTiles_def (B : Fin nb → Fin nb → Matrix (Fin m) (Fin m) R) :
    ofTiles B = Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2 :=
  rfl

/-- Entrywise evaluation of `Matrix.ofTiles`. -/
@[simp, grind =]
theorem ofTiles_apply (B : Fin nb → Fin nb → Matrix (Fin m) (Fin m) R)
    (p q : Fin nb × Fin m) : ofTiles B p q = B p.1 q.1 p.2 q.2 :=
  rfl

/-- Extracting the `(i, j)`-th tile of `Matrix.ofTiles B` recovers `B i j`. -/
@[simp, grind =]
theorem tile_ofTiles (B : Fin nb → Fin nb → Matrix (Fin m) (Fin m) R) (i j : Fin nb) :
    (ofTiles B).tile i j = B i j := by
  ext r c
  rfl

/-- Reassembling all tiles of `A` recovers `A`. -/
@[simp, grind =]
theorem ofTiles_tile (A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) :
    ofTiles A.tile = A := by
  ext ⟨i, r⟩ ⟨j, c⟩
  rfl

/-- Extracting a tile commutes with matrix transposition, swapping tile indices. -/
@[simp, grind =]
theorem tile_transpose (A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) (i j : Fin nb) :
    Aᵀ.tile i j = (A.tile j i)ᵀ := by
  ext r c
  rfl

/-- Transposing a tile-assembled matrix transposes each tile and swaps the tile indices. -/
@[simp, grind =]
theorem ofTiles_transpose (B : Fin nb → Fin nb → Matrix (Fin m) (Fin m) R) :
    (ofTiles B)ᵀ = ofTiles fun i j ↦ (B j i)ᵀ := by
  ext ⟨i, r⟩ ⟨j, c⟩
  rfl

end BasicTiles

section TileAlgebra

variable {nb m : ℕ} {R : Type*}

@[simp, grind =]
theorem tile_zero [Zero R] (i j : Fin nb) :
    (0 : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R).tile i j = 0 := by
  ext r c
  rfl

@[simp, grind =]
theorem tile_one [Zero R] [One R] (i j : Fin nb) :
    (1 : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R).tile i j = if i = j then 1 else 0 := by
  ext r c
  by_cases hij : i = j
  · subst hij
    by_cases hrc : r = c
    · subst hrc
      simp [one_apply_eq]
    · simp [one_apply_ne, hrc]
  · simp [hij, one_apply_ne]

@[simp, grind =]
theorem tile_add [Add R] (A B : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) (i j : Fin nb) :
    (A + B).tile i j = A.tile i j + B.tile i j := by
  ext r c
  rfl

@[simp, grind =]
theorem tile_sub [Sub R] (A B : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) (i j : Fin nb) :
    (A - B).tile i j = A.tile i j - B.tile i j := by
  ext r c
  rfl

@[simp, grind =]
theorem tile_neg [Neg R] (A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) (i j : Fin nb) :
    (-A).tile i j = -(A.tile i j) := by
  ext r c
  rfl

/-- Block-matrix multiplication rule on tiles: `(A * B).tile i k = ∑ j, A.tile i j * B.tile j k`. -/
@[simp, grind =]
theorem tile_mul [NonUnitalNonAssocSemiring R]
    (A B : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) (i k : Fin nb) :
    (A * B).tile i k = ∑ j : Fin nb, A.tile i j * B.tile j k := by
  ext r c
  rw [tile_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply]
  rfl

/-- Multiplication of tile-assembled matrices is tile-assembled block multiplication. -/
@[simp, grind =]
theorem ofTiles_mul [NonUnitalNonAssocSemiring R]
    (A B : Fin nb → Fin nb → Matrix (Fin m) (Fin m) R) :
    ofTiles A * ofTiles B = ofTiles fun i k ↦ ∑ j : Fin nb, A i j * B j k := by
  rw [← ofTiles_tile (ofTiles A * ofTiles B)]
  congr 1
  funext i k
  simp only [tile_mul, tile_ofTiles]

/-- A tile-assembled matrix is lower triangular in the lexicographic order on `Fin nb ×ₗ Fin m` if
and only if all strictly upper tiles vanish (`B i j = 0` for `i < j`) and every diagonal tile
`B k k` is lower triangular. -/
theorem isLowerTriangular_reindex_toLex_ofTiles_iff [Zero R]
    (B : Fin nb → Fin nb → Matrix (Fin m) (Fin m) R) :
    ((ofTiles B).reindex toLex toLex).IsLowerTriangular ↔
      (∀ ⦃i j : Fin nb⦄, i < j → B i j = 0) ∧ ∀ k : Fin nb, (B k k).IsLowerTriangular := by
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun k r c hrc ↦ ?_⟩
    · ext r c
      have hlt : toLex (i, r) < toLex (j, c) := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hij)
      exact h (OrderDual.toDual_lt_toDual.mpr hlt)
    · have hrc' : r < c := hrc
      have hlt : toLex (k, r) < toLex (k, c) := Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hrc'⟩)
      exact h (OrderDual.toDual_lt_toDual.mpr hlt)
  · rintro ⟨hupper, hdiag⟩ p q hpq
    have hlt : p < q := OrderDual.toDual_lt_toDual.mp hpq
    rcases Prod.Lex.lt_iff.mp hlt with hlt1 | ⟨heq1, hlt2⟩
    · have h0 : B (ofLex p).1 (ofLex q).1 = 0 := hupper hlt1
      simp only [reindex_apply, submatrix_apply, toLex_symm_eq, ofTiles_apply, h0]
      rfl
    · have h0 : B (ofLex p).1 (ofLex p).1 (ofLex p).2 (ofLex q).2 = 0 :=
        hdiag (ofLex p).1 (show (ofLex p).2 < (ofLex q).2 from hlt2)
      simp only [reindex_apply, submatrix_apply, toLex_symm_eq, ofTiles_apply]
      rw [← heq1]
      exact h0

/-- Lexicographic lower-triangularity of a matrix `A` on `Fin nb × Fin m` in terms of its tiles. -/
theorem isLowerTriangular_reindex_toLex_iff [Zero R]
    (A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) R) :
    (A.reindex toLex toLex).IsLowerTriangular ↔
      (∀ ⦃i j : Fin nb⦄, i < j → A.tile i j = 0) ∧
        ∀ k : Fin nb, (A.tile k k).IsLowerTriangular := by
  simpa only [ofTiles_tile] using isLowerTriangular_reindex_toLex_ofTiles_iff A.tile

end TileAlgebra

end BlockTiles

/-! ### 3. Left-Looking Block Cholesky Algorithm -/

section LeftLookingBlockCholesky

variable {nb m : ℕ}

/-- Reindexing a positive-definite block matrix onto `Fin nb ×ₗ Fin m` preserves positive
definiteness. -/
theorem PosDef.reindex_toLex {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ}
    (hA : A.PosDef) : (A.reindex toLex toLex).PosDef := by
  simpa only [reindex_apply, toLex_symm_eq] using hA.submatrix ofLex.injective

/-- The canonical left-looking block Cholesky factor of a real positive-definite block matrix
`A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ`, obtained by pulling back the unique
lexicographically lower-triangular outer Cholesky factor along `ofLex`. -/
noncomputable def PosDef.leftLookingCholesky
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) :
    Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ :=
  hA.reindex_toLex.choleskyFactor.reindex ofLex ofLex

/-- Definitional expansion of `Matrix.PosDef.leftLookingCholesky`. -/
theorem PosDef.leftLookingCholesky_def
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) :
    hA.leftLookingCholesky = hA.reindex_toLex.choleskyFactor.reindex ofLex ofLex := by
  rfl

/-- The `(i, k)`-th `m × m` tile `L(i, k)` of the left-looking block Cholesky factor. -/
noncomputable def PosDef.leftLookingCholeskyTile
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (i k : Fin nb) :
    Matrix (Fin m) (Fin m) ℝ :=
  hA.leftLookingCholesky.tile i k

/-- Definitional expansion of `Matrix.PosDef.leftLookingCholeskyTile`. -/
theorem PosDef.leftLookingCholeskyTile_def
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (i k : Fin nb) :
    hA.leftLookingCholeskyTile i k = hA.leftLookingCholesky.tile i k := by
  rfl

/-- The `(i, k)`-th left-looking Schur update
`S(i, k) = A(i, k) - ∑_{j < k} L(i, j) * L(k, j)ᵀ` at block step `k`. -/
noncomputable def PosDef.leftLookingSchur
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (i k : Fin nb) :
    Matrix (Fin m) (Fin m) ℝ :=
  A.tile i k -
    ∑ j ∈ Finset.univ.filter (· < k),
      hA.leftLookingCholeskyTile i j * (hA.leftLookingCholeskyTile k j)ᵀ

/-- Definitional expansion of `Matrix.PosDef.leftLookingSchur`. -/
theorem PosDef.leftLookingSchur_def
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (i k : Fin nb) :
    hA.leftLookingSchur i k =
      A.tile i k -
        ∑ j ∈ Finset.univ.filter (· < k),
          hA.leftLookingCholeskyTile i j * (hA.leftLookingCholeskyTile k j)ᵀ := by
  rfl

/-- Reindexing `hA.leftLookingCholesky` back to `Fin nb ×ₗ Fin m` recovers the lexicographic
Cholesky factor. -/
private theorem leftLookingCholesky_reindex_toLex
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) :
    hA.leftLookingCholesky.reindex toLex toLex = hA.reindex_toLex.choleskyFactor := by
  ext p q
  rfl

/-- Global factorization identity `hA.leftLookingCholesky * hA.leftLookingCholeskyᵀ = A`. -/
@[simp, grind =]
theorem PosDef.leftLookingCholesky_mul_transpose
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) :
    hA.leftLookingCholesky * hA.leftLookingCholeskyᵀ = A := by
  have hlex := hA.reindex_toLex.choleskyFactor_mul_transpose
  have hre := congrArg (fun M ↦ M.reindex ofLex ofLex) hlex
  have hmul :
      (hA.reindex_toLex.choleskyFactor *
        hA.reindex_toLex.choleskyFactorᵀ).reindex ofLex ofLex =
      hA.leftLookingCholesky * hA.leftLookingCholeskyᵀ := by
    rw [reindex_apply, ofLex_symm_eq, ← submatrix_mul_equiv _ _ toLex ofLex toLex]
    rfl
  rw [hmul] at hre
  simpa only [reindex_apply, submatrix_submatrix, toLex_symm_eq, ofLex_symm_eq,
    show (ofLex ∘ toLex : Fin nb × Fin m → Fin nb × Fin m) = id from funext ofLex_toLex,
    submatrix_id_id] using hre

/-- Reindexed lexicographically, `hA.leftLookingCholesky` is lower triangular. -/
theorem PosDef.leftLookingCholesky_reindex_toLex_isLowerTriangular
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) :
    (hA.leftLookingCholesky.reindex toLex toLex).IsLowerTriangular := by
  rw [leftLookingCholesky_reindex_toLex]
  exact hA.reindex_toLex.isLowerTriangular_choleskyFactor

/-- Every diagonal entry of `hA.leftLookingCholesky` is strictly positive. -/
theorem PosDef.leftLookingCholesky_diag_pos
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (p : Fin nb × Fin m) :
    0 < hA.leftLookingCholesky p p := by
  simpa only [PosDef.leftLookingCholesky_def, reindex_apply, submatrix_apply, ofLex_symm_eq] using
    hA.reindex_toLex.choleskyFactor_diag_pos (toLex p)

/-- Strictly upper block tiles of `hA.leftLookingCholesky` vanish: `L(i, k) = 0` for `i < k`. -/
theorem PosDef.leftLookingCholeskyTile_eq_zero_of_lt
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) {i k : Fin nb}
    (hik : i < k) : hA.leftLookingCholeskyTile i k = 0 :=
  ((isLowerTriangular_reindex_toLex_iff hA.leftLookingCholesky).mp
    hA.leftLookingCholesky_reindex_toLex_isLowerTriangular).1 hik

/-- Every diagonal tile `L(k, k)` of `hA.leftLookingCholesky` is lower triangular. -/
theorem PosDef.leftLookingCholeskyTile_diag_isLowerTriangular
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (k : Fin nb) :
    (hA.leftLookingCholeskyTile k k).IsLowerTriangular :=
  ((isLowerTriangular_reindex_toLex_iff hA.leftLookingCholesky).mp
    hA.leftLookingCholesky_reindex_toLex_isLowerTriangular).2 k

/-- Every diagonal entry of every diagonal tile `L(k, k)` is strictly positive. -/
theorem PosDef.leftLookingCholeskyTile_diag_pos
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (k : Fin nb) (r : Fin m) :
    0 < hA.leftLookingCholeskyTile k k r r :=
  hA.leftLookingCholesky_diag_pos (k, r)

/-- Every diagonal tile `L(k, k)` of `hA.leftLookingCholesky` is invertible. -/
theorem PosDef.isUnit_leftLookingCholeskyTile_diag
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (k : Fin nb) :
    IsUnit (hA.leftLookingCholeskyTile k k) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    det_of_isLowerTriangular _ (hA.leftLookingCholeskyTile_diag_isLowerTriangular k)]
  exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hA.leftLookingCholeskyTile_diag_pos k r).ne'

/-- Left-looking Schur update factorization identity: for `k ≤ i` (and in fact for all `i, k`),
`S(i, k) = L(i, k) * L(k, k)ᵀ`. -/
theorem PosDef.leftLookingSchur_eq_tile_mul_transpose
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) {i k : Fin nb}
    (_hki : k ≤ i) :
    hA.leftLookingSchur i k =
      hA.leftLookingCholeskyTile i k * (hA.leftLookingCholeskyTile k k)ᵀ := by
  have htile : A.tile i k =
      ∑ j : Fin nb, hA.leftLookingCholeskyTile i j * (hA.leftLookingCholeskyTile k j)ᵀ := by
    conv_lhs => rw [← hA.leftLookingCholesky_mul_transpose]
    simp only [tile_mul, tile_transpose, PosDef.leftLookingCholeskyTile_def]
  have hsplit :
      ∑ j : Fin nb, hA.leftLookingCholeskyTile i j * (hA.leftLookingCholeskyTile k j)ᵀ =
        (∑ j ∈ Finset.univ.filter (· < k),
          hA.leftLookingCholeskyTile i j * (hA.leftLookingCholeskyTile k j)ᵀ) +
        hA.leftLookingCholeskyTile i k * (hA.leftLookingCholeskyTile k k)ᵀ := by
    have hsub : Finset.univ.filter (· ≤ k) =
        insert k (Finset.univ.filter (· < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        le_iff_eq_or_lt]
    have hnotmem : k ∉ Finset.univ.filter (· < k) := by simp
    have hvanish : ∀ j ∈ (Finset.univ : Finset (Fin nb)),
        j ∉ Finset.univ.filter (· ≤ k) →
        hA.leftLookingCholeskyTile i j * (hA.leftLookingCholeskyTile k j)ᵀ = 0 := by
      intro j _ hj
      have hkj : k < j := lt_of_not_ge (by simpa only [Finset.mem_filter, Finset.mem_univ,
        true_and] using hj)
      rw [hA.leftLookingCholeskyTile_eq_zero_of_lt hkj, transpose_zero, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ _) hvanish, hsub,
      Finset.sum_insert hnotmem, add_comm]
  rw [PosDef.leftLookingSchur_def, htile, hsplit, add_sub_cancel_left]

/-- Every diagonal left-looking Schur update `S(k, k)` is positive definite. -/
theorem PosDef.leftLookingSchur_posDef
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (k : Fin nb) :
    (hA.leftLookingSchur k k).PosDef := by
  rw [hA.leftLookingSchur_eq_tile_mul_transpose le_rfl]
  have hinj : Function.Injective (hA.leftLookingCholeskyTile k k).vecMul :=
    vecMul_injective_of_isUnit (hA.isUnit_leftLookingCholeskyTile_diag k)
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.mul_conjTranspose_self (hA.leftLookingCholeskyTile k k) hinj

/-- Diagonal update identity of Algorithm 1: `L(k, k) = chol(S(k, k))`. -/
theorem PosDef.leftLookingCholeskyTile_diag
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (k : Fin nb) :
    hA.leftLookingCholeskyTile k k = (hA.leftLookingSchur_posDef k).choleskyFactor :=
  (hA.leftLookingSchur_posDef k).eq_choleskyFactor_of_isLowerTriangular
    (hA.leftLookingCholeskyTile_diag_isLowerTriangular k)
    (hA.leftLookingCholeskyTile_diag_pos k)
    (hA.leftLookingSchur_eq_tile_mul_transpose le_rfl).symm

/-- Subdiagonal update identity of Algorithm 1: for `k < i`,
`L(i, k) = S(i, k) * (L(k, k)ᵀ)⁻¹`. -/
theorem PosDef.leftLookingCholeskyTile_subdiag
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) {i k : Fin nb}
    (hki : k < i) :
    hA.leftLookingCholeskyTile i k =
      hA.leftLookingSchur i k * ((hA.leftLookingCholeskyTile k k)ᵀ)⁻¹ := by
  have hunit : IsUnit ((hA.leftLookingCholeskyTile k k)ᵀ).det := by
    rw [det_transpose, ← isUnit_iff_isUnit_det]
    exact hA.isUnit_leftLookingCholeskyTile_diag k
  rw [hA.leftLookingSchur_eq_tile_mul_transpose hki.le, Matrix.mul_assoc,
    mul_nonsing_inv _ hunit, Matrix.mul_one]

/-- **Algorithm 1 uniqueness and recursive characterization**: any tile family `L` satisfying the
left-looking block Cholesky recurrence for `A` coincides identically with
`hA.leftLookingCholeskyTile`. -/
theorem PosDef.eq_leftLookingCholeskyTile_of_recurrence
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef)
    (L : Fin nb → Fin nb → Matrix (Fin m) (Fin m) ℝ)
    (hupper : ∀ ⦃i k : Fin nb⦄, i < k → L i k = 0)
    (hdiag_tri : ∀ k : Fin nb, (L k k).IsLowerTriangular)
    (hdiag_pos : ∀ (k : Fin nb) (r : Fin m), 0 < L k k r r)
    (hdiag_eq : ∀ k : Fin nb,
      L k k * (L k k)ᵀ =
        A.tile k k - ∑ j ∈ Finset.univ.filter (· < k), L k j * (L k j)ᵀ)
    (hsubdiag : ∀ ⦃i k : Fin nb⦄, k < i →
      L i k = (A.tile i k - ∑ j ∈ Finset.univ.filter (· < k), L i j * (L k j)ᵀ) *
        ((L k k)ᵀ)⁻¹) :
    L = hA.leftLookingCholeskyTile := by
  have hLtri : ((ofTiles L).reindex toLex toLex).IsLowerTriangular :=
    (isLowerTriangular_reindex_toLex_ofTiles_iff L).mpr ⟨hupper, hdiag_tri⟩
  have hLpos : ∀ p : Fin nb ×ₗ Fin m, 0 < ((ofTiles L).reindex toLex toLex) p p := by
    intro p
    simpa only [reindex_apply, submatrix_apply, toLex_symm_eq, ofTiles_apply] using
      hdiag_pos (ofLex p).1 (ofLex p).2
  have hunit_diag : ∀ k : Fin nb, IsUnit ((L k k)ᵀ).det := by
    intro k
    rw [det_transpose, det_of_isLowerTriangular _ (hdiag_tri k), isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ (hdiag_pos k r).ne'
  have htile_mul : ∀ i k : Fin nb,
      (∑ j : Fin nb, L i j * (L k j)ᵀ) = A.tile i k := by
    intro i k
    have hsplit : ∀ a b : Fin nb,
        (∑ j : Fin nb, L a j * (L b j)ᵀ) =
          (∑ j ∈ Finset.univ.filter (· < b), L a j * (L b j)ᵀ) + L a b * (L b b)ᵀ := by
      intro a b
      have hsub : Finset.univ.filter (· ≤ b) = insert b (Finset.univ.filter (· < b)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          le_iff_eq_or_lt]
      have hnotmem : b ∉ Finset.univ.filter (· < b) := by simp
      have hvanish : ∀ j ∈ (Finset.univ : Finset (Fin nb)),
          j ∉ Finset.univ.filter (· ≤ b) → L a j * (L b j)ᵀ = 0 := by
        intro j _ hj
        have hbj : b < j := lt_of_not_ge (by simpa only [Finset.mem_filter, Finset.mem_univ,
          true_and] using hj)
        rw [hupper hbj, transpose_zero, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ _) hvanish, hsub,
        Finset.sum_insert hnotmem, add_comm]
    rcases lt_trichotomy i k with hik | rfl | hki
    · have hsymm : A.tile i k = (A.tile k i)ᵀ := by
        have hA_symm : Aᵀ = A := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
        calc
          A.tile i k = Aᵀ.tile i k := by rw [hA_symm]
          _ = (A.tile k i)ᵀ := tile_transpose A i k
      have hki' : (∑ j : Fin nb, L k j * (L i j)ᵀ) = A.tile k i := by
        rw [hsplit k i, hsubdiag hik, Matrix.mul_assoc,
          nonsing_inv_mul _ (hunit_diag i), Matrix.mul_one, add_sub_cancel]
      rw [hsymm, ← hki', transpose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [transpose_mul, transpose_transpose]
    · rw [hsplit i i, hdiag_eq i, add_sub_cancel]
    · rw [hsplit i k, hsubdiag hki, Matrix.mul_assoc,
        nonsing_inv_mul _ (hunit_diag k), Matrix.mul_one, add_sub_cancel]
  have hgram : ofTiles L * (ofTiles L)ᵀ = A := by
    rw [ofTiles_transpose, ofTiles_mul]
    rw [← ofTiles_tile A]
    congr 1
    funext i k
    exact htile_mul i k
  have hgram_lex :
      ((ofTiles L).reindex toLex toLex) * ((ofTiles L).reindex toLex toLex)ᵀ =
        A.reindex toLex toLex := by
    have hmul :
        ((ofTiles L).reindex toLex toLex) * ((ofTiles L).reindex toLex toLex)ᵀ =
          (ofTiles L * (ofTiles L)ᵀ).reindex toLex toLex := by
      simp only [reindex_apply, toLex_symm_eq, transpose_submatrix]
      exact (submatrix_mul_equiv (ofTiles L) (ofTiles L)ᵀ ofLex toLex ofLex).symm
    rw [hmul, hgram]
  have heq_lex :
      (ofTiles L).reindex toLex toLex = hA.reindex_toLex.choleskyFactor :=
    hA.reindex_toLex.eq_choleskyFactor_of_isLowerTriangular hLtri hLpos hgram_lex
  have heq_mat : ofTiles L = hA.leftLookingCholesky := by
    rw [PosDef.leftLookingCholesky_def, ← heq_lex]
    ext p q
    rfl
  funext i k
  rw [PosDef.leftLookingCholeskyTile_def, ← heq_mat, tile_ofTiles]

/-- **Low-rank tile update factorization identity**: subtracting a sum of products of low-rank
tiles `(U j * (V j)ᵀ) * (U' j * (V' j)ᵀ)ᵀ` factors through the small inner Gram matrices
`(V j)ᵀ * V' j`. -/
theorem lowRankUpdate_eq {ι m r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂] [Fintype m]
    {R : Type*} [CommRing R] (s : Finset ι) (A_ik : Matrix m m R)
    (U : ι → Matrix m r₁ R) (V : ι → Matrix m r₁ R)
    (U' : ι → Matrix m r₂ R) (V' : ι → Matrix m r₂ R) :
    A_ik - ∑ j ∈ s, (U j * (V j)ᵀ) * (U' j * (V' j)ᵀ)ᵀ =
      A_ik - ∑ j ∈ s, U j * ((V j)ᵀ * V' j) * (U' j)ᵀ := by
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

end LeftLookingBlockCholesky

/-! ### 4. Concrete `2 × 2`-Block (`4 × 4`) Positive and Negative Witnesses -/

section Witnesses

/-- Concrete `2 × 2`-block (`4 × 4`) lower-triangular positive-diagonal witness factor `L` with
tiles `L(0, 0) = [[2, 0], [1, 2]]`, `L(1, 0) = [[1, 0], [0, 1]]`, `L(0, 1) = 0`, and
`L(1, 1) = [[3, 0], [1, 2]]`. -/
def blockCholeskyWitnessL : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  ofTiles (R := ℝ) fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => Matrix.of ![![2, 0], ![1, 2]]
    | 0, 1 => 0
    | 1, 0 => 1
    | 1, 1 => Matrix.of ![![3, 0], ![1, 2]]

/-- Definitional expansion of `Matrix.blockCholeskyWitnessL`. -/
theorem blockCholeskyWitnessL_def :
    blockCholeskyWitnessL =
      ofTiles (R := ℝ) fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => Matrix.of ![![2, 0], ![1, 2]]
        | 0, 1 => 0
        | 1, 0 => 1
        | 1, 1 => Matrix.of ![![3, 0], ![1, 2]] := by
  rfl

/-- Entrywise evaluation of `Matrix.blockCholeskyWitnessL`. -/
@[simp, grind =]
theorem blockCholeskyWitnessL_apply (p q : Fin 2 × Fin 2) :
    blockCholeskyWitnessL p q =
      (match p.1, q.1 with
        | (0 : Fin 2), (0 : Fin 2) => Matrix.of ![![(2 : ℝ), 0], ![1, 2]]
        | 0, 1 => 0
        | 1, 0 => 1
        | 1, 1 => Matrix.of ![![(3 : ℝ), 0], ![1, 2]]) p.2 q.2 := by
  rfl

/-- Concrete `2 × 2`-block (`4 × 4`) SPD witness
`A = blockCholeskyWitnessL * blockCholeskyWitnessLᵀ`. -/
def blockCholeskyWitnessA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  blockCholeskyWitnessL * blockCholeskyWitnessLᵀ

/-- Definitional expansion of `Matrix.blockCholeskyWitnessA`. -/
theorem blockCholeskyWitnessA_def :
    blockCholeskyWitnessA = blockCholeskyWitnessL * blockCholeskyWitnessLᵀ := by
  rfl

/-- Entrywise evaluation of `Matrix.blockCholeskyWitnessA`. -/
@[simp, grind =]
theorem blockCholeskyWitnessA_apply (p q : Fin 2 × Fin 2) :
    blockCholeskyWitnessA p q = (blockCholeskyWitnessL * blockCholeskyWitnessLᵀ) p q := by
  rfl

private theorem blockCholeskyWitnessL_reindex_toLex_isLowerTriangular :
    (blockCholeskyWitnessL.reindex toLex toLex).IsLowerTriangular := by
  rw [blockCholeskyWitnessL_def, isLowerTriangular_reindex_toLex_ofTiles_iff]
  refine ⟨fun i j hij ↦ ?_, fun k r c hrc ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · rfl
    · exact absurd hij (by decide)
    · exact (lt_irrefl _ hij).elim
  · have hrc' : r < c := hrc
    fin_cases k <;> fin_cases r <;> fin_cases c <;> simp at hrc' ⊢

private theorem blockCholeskyWitnessL_diag_pos (p : Fin 2 × Fin 2) :
    0 < blockCholeskyWitnessL p p := by
  rcases p with ⟨i, r⟩
  fin_cases i <;> fin_cases r <;> norm_num [blockCholeskyWitnessL_apply]

/-- `blockCholeskyWitnessA` is positive definite. -/
theorem blockCholeskyWitnessA_posDef : blockCholeskyWitnessA.PosDef := by
  have hlex_tri := blockCholeskyWitnessL_reindex_toLex_isLowerTriangular
  have hlex_unit : IsUnit (blockCholeskyWitnessL.reindex toLex toLex) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_of_isLowerTriangular _ hlex_tri]
    refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_
    simpa only [reindex_apply, submatrix_apply, toLex_symm_eq] using
      (blockCholeskyWitnessL_diag_pos (ofLex p)).ne'
  have hunit : IsUnit blockCholeskyWitnessL := by
    rw [isUnit_iff_isUnit_det] at hlex_unit ⊢
    simpa only [det_reindex_self] using hlex_unit
  rw [blockCholeskyWitnessA_def]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.mul_conjTranspose_self blockCholeskyWitnessL (vecMul_injective_of_isUnit hunit)

/-- Exact verification of the left-looking block Cholesky factor, tiles, and Schur complements on
the `2 × 2`-block (`4 × 4`) SPD witness `blockCholeskyWitnessA`. -/
theorem blockCholeskyWitness_leftLookingCholesky :
    blockCholeskyWitnessA_posDef.leftLookingCholesky = blockCholeskyWitnessL ∧
      blockCholeskyWitnessA_posDef.leftLookingCholesky *
        blockCholeskyWitnessA_posDef.leftLookingCholeskyᵀ = blockCholeskyWitnessA ∧
      blockCholeskyWitnessA_posDef.leftLookingCholeskyTile 0 0 =
        Matrix.of ![![2, 0], ![1, 2]] ∧
      blockCholeskyWitnessA_posDef.leftLookingCholeskyTile 0 1 = 0 ∧
      blockCholeskyWitnessA_posDef.leftLookingCholeskyTile 1 0 = 1 ∧
      blockCholeskyWitnessA_posDef.leftLookingCholeskyTile 1 1 =
        Matrix.of ![![3, 0], ![1, 2]] ∧
      blockCholeskyWitnessA_posDef.leftLookingSchur 1 1 =
        Matrix.of ![![9, 3], ![3, 5]] := by
  have hlex :
      blockCholeskyWitnessL.reindex toLex toLex =
        blockCholeskyWitnessA_posDef.reindex_toLex.choleskyFactor := by
    refine blockCholeskyWitnessA_posDef.reindex_toLex.eq_choleskyFactor_of_isLowerTriangular
      blockCholeskyWitnessL_reindex_toLex_isLowerTriangular
      (fun p ↦ by
        simpa only [reindex_apply, submatrix_apply, toLex_symm_eq] using
          blockCholeskyWitnessL_diag_pos (ofLex p)) ?_
    simp only [blockCholeskyWitnessA_def, reindex_apply, toLex_symm_eq, transpose_submatrix]
    exact (submatrix_mul_equiv blockCholeskyWitnessL blockCholeskyWitnessLᵀ
      ofLex toLex ofLex).symm
  have hL : blockCholeskyWitnessA_posDef.leftLookingCholesky = blockCholeskyWitnessL := by
    rw [PosDef.leftLookingCholesky_def, ← hlex]
    ext p q
    rfl
  have hS11 :
      blockCholeskyWitnessA_posDef.leftLookingSchur 1 1 = Matrix.of ![![9, 3], ![3, 5]] := by
    rw [blockCholeskyWitnessA_posDef.leftLookingSchur_eq_tile_mul_transpose le_rfl,
      PosDef.leftLookingCholeskyTile_def, hL]
    ext r c
    fin_cases r <;> fin_cases c <;>
      norm_num [tile_apply, Matrix.mul_apply, Fin.sum_univ_two, blockCholeskyWitnessL_apply]
  refine ⟨hL, blockCholeskyWitnessA_posDef.leftLookingCholesky_mul_transpose, ?_, ?_, ?_, ?_, hS11⟩
  · ext r c; fin_cases r <;> fin_cases c <;>
      simp [PosDef.leftLookingCholeskyTile_def, hL, blockCholeskyWitnessL_apply]
  · ext r c; fin_cases r <;> fin_cases c <;>
      simp [PosDef.leftLookingCholeskyTile_def, hL, blockCholeskyWitnessL_apply]
  · ext r c; fin_cases r <;> fin_cases c <;>
      simp [PosDef.leftLookingCholeskyTile_def, hL, blockCholeskyWitnessL_apply]
  · ext r c; fin_cases r <;> fin_cases c <;>
      simp [PosDef.leftLookingCholeskyTile_def, hL, blockCholeskyWitnessL_apply]

/-- Concrete `2 × 2`-block (`4 × 4`) symmetric indefinite witness with `A(0, 0) = 1`,
`A(1, 0) = A(0, 1) = 2 • 1`, and `A(1, 1) = 1`, whose Schur complement `A(1, 1) - A(1, 0) *
A(0, 0)⁻¹ * A(1, 0)ᵀ = -3 • 1` is negative definite. -/
def blockCholeskyIndefiniteA : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  ofTiles fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    | 1, 0 => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    | 1, 1 => 1

/-- Definitional expansion of `Matrix.blockCholeskyIndefiniteA`. -/
theorem blockCholeskyIndefiniteA_def :
    blockCholeskyIndefiniteA =
      ofTiles fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        | 1, 0 => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        | 1, 1 => 1 := by
  rfl

/-- Entrywise evaluation of `Matrix.blockCholeskyIndefiniteA`. -/
@[simp, grind =]
theorem blockCholeskyIndefiniteA_apply (p q : Fin 2 × Fin 2) :
    blockCholeskyIndefiniteA p q =
      (match p.1, q.1 with
        | (0 : Fin 2), (0 : Fin 2) => (1 : Matrix (Fin 2) (Fin 2) ℝ)
        | 0, 1 => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        | 1, 0 => (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        | 1, 1 => (1 : Matrix (Fin 2) (Fin 2) ℝ)) p.2 q.2 := by
  rfl

/-- Sharpness witness for positive definiteness of the Schur complement: `blockCholeskyIndefiniteA`
is symmetric with positive-definite leading tile `A(0, 0) = 1`, yet its Schur complement
`S = A(1, 1) - A(1, 0) * A(0, 0)⁻¹ * A(1, 0)ᵀ` equals `(-3) • 1` and fails `PosDef`, and
`¬ blockCholeskyIndefiniteA.PosDef`. -/
private theorem blockCholeskyIndefinite_witness :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      blockCholeskyIndefiniteA.tile 1 1 -
        blockCholeskyIndefiniteA.tile 1 0 *
          (blockCholeskyIndefiniteA.tile 0 0)⁻¹ *
          (blockCholeskyIndefiniteA.tile 1 0)ᵀ
    blockCholeskyIndefiniteA.IsSymm ∧
      blockCholeskyIndefiniteA.tile 0 0 = 1 ∧
      (blockCholeskyIndefiniteA.tile 0 0).PosDef ∧
      S = (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ¬ S.PosDef ∧
      ¬ blockCholeskyIndefiniteA.PosDef := by
  dsimp only
  have hA00 : blockCholeskyIndefiniteA.tile 0 0 = 1 := by
    ext r c; rfl
  have hA10 : blockCholeskyIndefiniteA.tile 1 0 = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext r c; rfl
  have hA11 : blockCholeskyIndefiniteA.tile 1 1 = 1 := by
    ext r c; rfl
  have hS :
      blockCholeskyIndefiniteA.tile 1 1 -
        blockCholeskyIndefiniteA.tile 1 0 *
          (blockCholeskyIndefiniteA.tile 0 0)⁻¹ *
          (blockCholeskyIndefiniteA.tile 1 0)ᵀ =
      (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hA00, hA10, hA11, inv_one, Matrix.mul_one, transpose_smul, transpose_one,
      smul_mul, Matrix.mul_smul, Matrix.mul_one]
    ext r c
    fin_cases r <;> fin_cases c <;> norm_num
  have hsymm : blockCholeskyIndefiniteA.IsSymm := by
    ext ⟨i, r⟩ ⟨j, c⟩
    fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases c <;>
      simp [blockCholeskyIndefiniteA_apply]
  have hnotS : ¬ ((-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
    intro hpos
    have h00 : 0 < ((-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := hpos.diag_pos
    norm_num at h00
  have hnotA : ¬ blockCholeskyIndefiniteA.PosDef := by
    intro hpos
    let e : (Fin 2 ⊕ Fin 2) ≃ (Fin 2 × Fin 2) :=
      { toFun := fun s ↦ match s with | Sum.inl r => (0, r) | Sum.inr r => (1, r)
        invFun := fun p ↦ if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
        left_inv := by rintro (r | r) <;> simp
        right_inv := by
          rintro ⟨i, r⟩
          fin_cases i <;> simp }
    have hblk : blockCholeskyIndefiniteA.submatrix e e =
        fromBlocks (blockCholeskyIndefiniteA.tile 0 0)
          (blockCholeskyIndefiniteA.tile 1 0)ᴴ
          (blockCholeskyIndefiniteA.tile 1 0)
          (blockCholeskyIndefiniteA.tile 1 1) := by
      ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
        simp [e, blockCholeskyIndefiniteA_apply, tile_apply]
    have hpsd : (fromBlocks (blockCholeskyIndefiniteA.tile 0 0)
        (blockCholeskyIndefiniteA.tile 1 0)ᴴ
        (blockCholeskyIndefiniteA.tile 1 0)
        (blockCholeskyIndefiniteA.tile 1 1)).PosSemidef := by
      rw [← hblk]
      exact (hpos.submatrix e.injective).posSemidef
    have hschur_psd :
        (blockCholeskyIndefiniteA.tile 1 1 -
          blockCholeskyIndefiniteA.tile 1 0 *
            (blockCholeskyIndefiniteA.tile 0 0)⁻¹ *
            (blockCholeskyIndefiniteA.tile 1 0)ᵀ).PosSemidef := by
      have hschur := hpsd.schur_complement₁₁ (P := (blockCholeskyIndefiniteA.tile 0 0)⁻¹)
        (by rw [hA00, inv_one]; exact isHermitian_one)
        (by rw [hA00, inv_one, Matrix.mul_one, Matrix.mul_one])
      simpa only [conjTranspose_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        transpose_transpose] using hschur
    rw [hS] at hschur_psd
    have h00 : 0 ≤ ((-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := hschur_psd.diag_nonneg
    norm_num at h00
  refine ⟨hsymm, hA00, hA00 ▸ PosDef.one, hS, hS ▸ hnotS, hnotA⟩

end Witnesses

end Matrix
