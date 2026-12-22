/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SignRegularity.Basic
public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Centrosymmetric Matrices, Exchange Matrix API, and Block Decompositions

This module bridges `Matrix.exchangeMatrix` (`PaperLib.Analysis.SignRegularity.Basic`) to
`PaperLib.Matrix.reversal` (`PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic`) and factors
`Matrix.IsCentrosym`, `Matrix.centrosymEvenBlock`, and `Matrix.centrosymOddBlock` onto the
canonical carriers `Matrix.IsRectCentrosymmetric` (`PaperLib.LinearAlgebra.Matrix.ReverseMatrix`),
`Matrix.IsCentrosymmetric`, `Matrix.evenBlockMatrix`, and `Matrix.oddBlockMatrix`
(`PaperLib.LinearAlgebra.Matrix.Centrosymmetric`):

1. **Exchange matrix API (`Matrix.exchangeMatrix`)**: bridges `Matrix.exchangeMatrix n R` to
   `PaperLib.Matrix.reversal n R`, deriving nonnegativity, entrywise maps, vector reversal actions
   (`J_n *ᵥ v` and `v ᵥ* J_n`), entrywise row/column reversal matrix products, two-sided
   conjugation, the conjugation bridge to `Matrix.antitranspose`, and membership in
   `Matrix.orthogonalGroup`.
2. **Centrosymmetry (`Matrix.IsCentrosym`)**: defined directly as `Matrix.IsRectCentrosymmetric`
   (and equivalent on square matrices to `Matrix.IsCentrosymmetric`), with equivalences to
   entrywise reversal, `C.submatrix Fin.rev Fin.rev = C`, `J_m * C * J_n = C`,
   `J_m * C = C * J_n`, and `Cᵀ.antitranspose = C`, together with closure under `0`, `1`,
   `diagonal`, `+`, `-`, `•`, `ᵀ`, `*`, `^`, `⁻¹`, `vecMulVec`, and entrywise maps.
3. **Canonical even and odd block decompositions**: factors `Matrix.centrosymEvenEquiv` /
   `Matrix.centrosymEvenBlock A B` onto `Matrix.evenBlockEquiv` / `Matrix.evenBlockMatrix` and
   `Matrix.centrosymOddEquiv` / `Matrix.centrosymOddBlock A B x y c` onto `Matrix.oddBlockEquiv` /
   `Matrix.oddBlockMatrix`, preserving centrosymmetry, entrywise nonnegativity equivalences, and
   complete block characterization theorems.

## Main declarations

* Exchange matrix API: `Matrix.exchangeMatrix_eq_reversal`, `Matrix.exchangeMatrix_nonneg`,
  `Matrix.exchangeMatrix_map`, `Matrix.exchangeMatrix_mulVec`,
  `Matrix.exchangeMatrix_mulVec_eq_comp`, `Matrix.vecMul_exchangeMatrix`,
  `Matrix.vecMul_exchangeMatrix_eq_comp`, `Matrix.exchangeMatrix_mulVec_eq_iff`,
  `Matrix.exchangeMatrix_mul_apply`, `Matrix.mul_exchangeMatrix_apply`,
  `Matrix.exchangeMatrix_mul_mul_exchangeMatrix`,
  `Matrix.exchangeMatrix_mul_transpose_mul_exchangeMatrix`,
  `Matrix.exchangeMatrix_mem_orthogonalGroup`.
* `Matrix.IsCentrosym`, `Matrix.isCentrosym_iff_isCentrosymmetric`, `Matrix.isCentrosym_def`,
  `Matrix.isCentrosym_iff`, `Matrix.IsCentrosym.apply`, `Matrix.isCentrosym_iff_submatrix`,
  `Matrix.isCentrosym_iff_exchangeMatrix`, `Matrix.isCentrosym_iff_exchangeMatrix_mul`,
  `Matrix.isCentrosym_iff_antitranspose_transpose`,
  `Matrix.isCentrosym_iff_transpose_antitranspose`.
* Closure lemmas: `Matrix.IsCentrosym.map`, `Matrix.isCentrosym_map_iff`,
  `Matrix.isCentrosym_zero`, `Matrix.isCentrosym_one`, `Matrix.isCentrosym_diagonal_iff`,
  `Matrix.isCentrosym_diagonal`, `Matrix.IsCentrosym.add`, `Matrix.IsCentrosym.neg`,
  `Matrix.isCentrosym_neg_iff`, `Matrix.IsCentrosym.sub`, `Matrix.IsCentrosym.smul`,
  `Matrix.IsCentrosym.transpose`, `Matrix.isCentrosym_transpose_iff`, `Matrix.IsCentrosym.mul`,
  `Matrix.IsCentrosym.pow`, `Matrix.IsCentrosym.inv`, `Matrix.isCentrosym_vecMulVec`.
* Block decompositions: `Matrix.centrosymEvenEquiv`, `Matrix.centrosymEvenEquiv_eq_evenBlockEquiv`,
  `Matrix.centrosymEvenBlock`, `Matrix.centrosymEvenBlock_eq_evenBlockMatrix`,
  `Matrix.centrosymEvenBlock_eq_fromBlocks`, `Matrix.isCentrosym_centrosymEvenBlock`,
  `Matrix.centrosymEvenBlock_nonneg_iff`, `Matrix.eq_centrosymEvenBlock_of_isCentrosym`,
  `Matrix.exists_centrosymEvenBlock_nonneg_of_isCentrosym`, `Matrix.centrosymOddEquiv`,
  `Matrix.centrosymOddEquiv_eq_oddBlockEquiv`, `Matrix.centrosymOddBlock`,
  `Matrix.centrosymOddBlock_eq_oddBlockMatrix`, `Matrix.centrosymOddBlock_eq_fromBlocks`,
  `Matrix.isCentrosym_centrosymOddBlock`, `Matrix.centrosymOddBlock_nonneg_iff`,
  `Matrix.eq_centrosymOddBlock_of_isCentrosym`,
  `Matrix.exists_centrosymOddBlock_nonneg_of_isCentrosym`.

## References

* Ana I. Julio, Oscar Rojo, Ricardo L. Soto, *Centrosymmetric nonnegative realization of
  spectra*, arXiv:1902.09354 (2019) (source licensed under CC0 1.0).
-/

public section

open scoped Matrix

namespace Matrix

/-! ### 1. Exchange matrix `J_n` API and bridge to `PaperLib.Matrix.reversal` -/

section ExchangeMatrix

/-- `Matrix.exchangeMatrix n R` coincides with `PaperLib.Matrix.reversal n R`. -/
theorem exchangeMatrix_eq_reversal (n : ℕ) (R : Type*) [Zero R] [One R] :
    exchangeMatrix n R = PaperLib.Matrix.reversal n R := by
  ext i j
  rw [exchangeMatrix_apply n R, PaperLib.Matrix.reversal_apply]
  have hiff : i.rev = j ↔ j = i.rev := eq_comm
  simp only [hiff]

/-- Every entry of `Matrix.exchangeMatrix n R` is nonnegative when `0 ≤ (1 : R)`. -/
theorem exchangeMatrix_nonneg {n : ℕ} {R : Type*} [Zero R] [One R] [Preorder R]
    [ZeroLEOneClass R] (i j : Fin n) : 0 ≤ exchangeMatrix n R i j := by
  rw [exchangeMatrix_apply n R]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

/-- Applying an entrywise map sending `0 ↦ 0` and `1 ↦ 1` to `exchangeMatrix n R` yields
`exchangeMatrix n S`. -/
@[simp]
theorem exchangeMatrix_map {n : ℕ} {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (f : R → S) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    (exchangeMatrix n R).map f = exchangeMatrix n S := by
  ext i j
  rw [map_apply, exchangeMatrix_apply n R, exchangeMatrix_apply n S]
  split_ifs <;> simp [hf0, hf1]

section Semiring

variable {m n : ℕ} {R : Type*} [Semiring R]

/-- Left multiplication of a vector `v : Fin n → R` by `exchangeMatrix n R` reverses `v` via
`Fin.rev`. -/
@[simp, grind =]
theorem exchangeMatrix_mulVec (v : Fin n → R) (i : Fin n) :
    (exchangeMatrix n R *ᵥ v) i = v i.rev := by
  rw [exchangeMatrix_eq_reversal, PaperLib.Matrix.reversal_mulVec]
  rfl

/-- Vector form of `Matrix.exchangeMatrix_mulVec`: `exchangeMatrix n R *ᵥ v = v ∘ Fin.rev`. -/
theorem exchangeMatrix_mulVec_eq_comp (v : Fin n → R) :
    exchangeMatrix n R *ᵥ v = v ∘ Fin.rev := by
  rw [exchangeMatrix_eq_reversal, PaperLib.Matrix.reversal_mulVec]

/-- Right multiplication of a row vector `v : Fin n → R` by `exchangeMatrix n R` reverses `v` via
`Fin.rev`. -/
@[simp, grind =]
theorem vecMul_exchangeMatrix (v : Fin n → R) (j : Fin n) :
    (v ᵥ* exchangeMatrix n R) j = v j.rev := by
  rw [exchangeMatrix_eq_reversal, PaperLib.Matrix.vecMul_reversal]
  rfl

/-- Vector form of `Matrix.vecMul_exchangeMatrix`: `v ᵥ* exchangeMatrix n R = v ∘ Fin.rev`. -/
theorem vecMul_exchangeMatrix_eq_comp (v : Fin n → R) :
    v ᵥ* exchangeMatrix n R = v ∘ Fin.rev := by
  rw [exchangeMatrix_eq_reversal, PaperLib.Matrix.vecMul_reversal]

/-- Symmetry equivalence for the exchange action: `J *ᵥ v = w ↔ v = J *ᵥ w`. -/
theorem exchangeMatrix_mulVec_eq_iff {v w : Fin n → R} :
    exchangeMatrix n R *ᵥ v = w ↔ v = exchangeMatrix n R *ᵥ w := by
  constructor <;> intro h <;> ext i
  · rw [exchangeMatrix_mulVec, ← h, exchangeMatrix_mulVec, Fin.rev_rev]
  · rw [exchangeMatrix_mulVec, h, exchangeMatrix_mulVec, Fin.rev_rev]

/-- Left multiplication by `exchangeMatrix m R` reverses the rows of `A` entrywise. -/
@[simp, grind =]
theorem exchangeMatrix_mul_apply {α : Type*} (A : Matrix (Fin m) α R) (i : Fin m) (j : α) :
    (exchangeMatrix m R * A) i j = A i.rev j := by
  rw [exchangeMatrix_eq_reversal, PaperLib.Matrix.reversal_mul_apply]

/-- Right multiplication by `exchangeMatrix n R` reverses the columns of `A` entrywise. -/
@[simp, grind =]
theorem mul_exchangeMatrix_apply {α : Type*} (A : Matrix α (Fin n) R) (i : α) (j : Fin n) :
    (A * exchangeMatrix n R) i j = A i j.rev := by
  rw [exchangeMatrix_eq_reversal, PaperLib.Matrix.mul_reversal_apply]

/-- Conjugating a matrix `A` by exchange matrices reverses both its rows and columns. -/
theorem exchangeMatrix_mul_mul_exchangeMatrix (A : Matrix (Fin m) (Fin n) R) :
    exchangeMatrix m R * A * exchangeMatrix n R = A.submatrix Fin.rev Fin.rev := by
  rw [exchangeMatrix_eq_reversal, exchangeMatrix_eq_reversal,
    ← rectReverse_eq_reversal_mul_mul_reversal, rectReverse_def]

/-- Conjugating `Aᵀ` by `exchangeMatrix n R` equals `TauCeti`'s `Matrix.antitranspose`. -/
theorem exchangeMatrix_mul_transpose_mul_exchangeMatrix (A : Matrix (Fin n) (Fin n) R) :
    exchangeMatrix n R * Aᵀ * exchangeMatrix n R = A.antitranspose := by
  rw [exchangeMatrix_eq_reversal, PaperLib.Matrix.reversal_mul_transpose_mul_reversal]

end Semiring

/-- Over any commutative ring `R` (in particular `R = ℝ`), `exchangeMatrix n R` belongs to
`Matrix.orthogonalGroup (Fin n) R`. -/
theorem exchangeMatrix_mem_orthogonalGroup (n : ℕ) (R : Type*) [CommRing R] :
    exchangeMatrix n R ∈ orthogonalGroup (Fin n) R := by
  rw [mem_orthogonalGroup_iff, exchangeMatrix_transpose, exchangeMatrix_mul_exchangeMatrix]

end ExchangeMatrix

/-! ### 2. Centrosymmetric matrices factored onto canonical carriers -/

section IsCentrosym

/-- A matrix `C : Matrix (Fin m) (Fin n) R` is centrosymmetric if `C i.rev j.rev = C i j` for all
row and column indices `i` and `j` (defined via the canonical `Matrix.IsRectCentrosymmetric`). -/
@[expose] def IsCentrosym {m n : ℕ} {R : Type*} (C : Matrix (Fin m) (Fin n) R) : Prop :=
  C.IsRectCentrosymmetric

/-- On square matrices, `Matrix.IsCentrosym` coincides with `Matrix.IsCentrosymmetric`. -/
theorem isCentrosym_iff_isCentrosymmetric {n : ℕ} {R : Type*} (C : Matrix (Fin n) (Fin n) R) :
    C.IsCentrosym ↔ C.IsCentrosymmetric :=
  isRectCentrosymmetric_iff_isCentrosymmetric C

/-- Definitional expansion of `Matrix.IsCentrosym`. -/
theorem isCentrosym_def {m n : ℕ} {R : Type*} (C : Matrix (Fin m) (Fin n) R) :
    C.IsCentrosym ↔ ∀ i j, C i.rev j.rev = C i j :=
  isRectCentrosymmetric_iff_apply C

/-- Characterization of `Matrix.IsCentrosym` in terms of reversed indices. -/
@[simp, grind =]
theorem isCentrosym_iff {m n : ℕ} {R : Type*} (C : Matrix (Fin m) (Fin n) R) :
    C.IsCentrosym ↔ ∀ i j, C i.rev j.rev = C i j :=
  isRectCentrosymmetric_iff_apply C

/-- Entrywise application of `Matrix.IsCentrosym`. -/
theorem IsCentrosym.apply {m n : ℕ} {R : Type*} {C : Matrix (Fin m) (Fin n) R}
    (hC : C.IsCentrosym) (i : Fin m) (j : Fin n) : C i.rev j.rev = C i j :=
  (isRectCentrosymmetric_iff_apply C).mp hC i j

/-- `C` is centrosymmetric iff `C.submatrix Fin.rev Fin.rev = C`. -/
theorem isCentrosym_iff_submatrix {m n : ℕ} {R : Type*} (C : Matrix (Fin m) (Fin n) R) :
    C.IsCentrosym ↔ C.submatrix Fin.rev Fin.rev = C := by
  rw [IsCentrosym, isRectCentrosymmetric_def, rectReverse_def]

/-- Over a semiring, `C` is centrosymmetric iff `exchangeMatrix m R * C * exchangeMatrix n R = C`.
-/
theorem isCentrosym_iff_exchangeMatrix {m n : ℕ} {R : Type*} [Semiring R]
    (C : Matrix (Fin m) (Fin n) R) :
    C.IsCentrosym ↔ exchangeMatrix m R * C * exchangeMatrix n R = C := by
  rw [exchangeMatrix_mul_mul_exchangeMatrix, isCentrosym_iff_submatrix]

/-- Over a semiring, `C` is centrosymmetric iff `exchangeMatrix m R * C = C * exchangeMatrix n R`.
-/
theorem isCentrosym_iff_exchangeMatrix_mul {m n : ℕ} {R : Type*} [Semiring R]
    (C : Matrix (Fin m) (Fin n) R) :
    C.IsCentrosym ↔ exchangeMatrix m R * C = C * exchangeMatrix n R := by
  rw [exchangeMatrix_eq_reversal, exchangeMatrix_eq_reversal]
  exact isRectCentrosymmetric_iff_reversal_mul_eq_mul_reversal C

/-- A square matrix `C` is centrosymmetric iff `Cᵀ.antitranspose = C`. -/
theorem isCentrosym_iff_antitranspose_transpose {n : ℕ} {R : Type*}
    (C : Matrix (Fin n) (Fin n) R) :
    C.IsCentrosym ↔ Cᵀ.antitranspose = C := by
  rw [isCentrosym_def, ← rectReverse_transpose_eq_antitranspose]
  constructor
  · intro h
    ext i j
    simpa [rectReverse_apply] using h i j
  · intro h i j
    simpa [rectReverse_apply] using congrFun (congrFun h i) j

/-- A square matrix `C` is centrosymmetric iff `C.antitransposeᵀ = C`. -/
theorem isCentrosym_iff_transpose_antitranspose {n : ℕ} {R : Type*}
    (C : Matrix (Fin n) (Fin n) R) :
    C.IsCentrosym ↔ C.antitransposeᵀ = C := by
  rw [isCentrosym_def, antitranspose_transpose_eq_rectReverse]
  constructor
  · intro h
    ext i j
    simpa [rectReverse_apply] using h i j
  · intro h i j
    simpa [rectReverse_apply] using congrFun (congrFun h i) j

section Closure

/-- Entrywise maps preserve centrosymmetry. -/
theorem IsCentrosym.map {m n : ℕ} {R S : Type*} {C : Matrix (Fin m) (Fin n) R}
    (hC : C.IsCentrosym) (f : R → S) : (C.map f).IsCentrosym := by
  rw [isCentrosym_iff] at hC ⊢
  intro i j
  simp [hC i j]

/-- An injective entrywise map reflects and preserves centrosymmetry. -/
theorem isCentrosym_map_iff {m n : ℕ} {R S : Type*} {C : Matrix (Fin m) (Fin n) R}
    {f : R → S} (hf : Function.Injective f) :
    (C.map f).IsCentrosym ↔ C.IsCentrosym := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f⟩
  rw [isCentrosym_iff] at h ⊢
  intro i j
  exact hf (by simpa using h i j)

/-- The zero matrix is centrosymmetric. -/
theorem isCentrosym_zero (m n : ℕ) (R : Type*) [Zero R] :
    (0 : Matrix (Fin m) (Fin n) R).IsCentrosym :=
  isRectCentrosymmetric_zero

/-- The identity matrix is centrosymmetric. -/
theorem isCentrosym_one (n : ℕ) (R : Type*) [Zero R] [One R] :
    (1 : Matrix (Fin n) (Fin n) R).IsCentrosym :=
  (isCentrosym_iff_isCentrosymmetric _).mpr isCentrosymmetric_one

/-- A diagonal matrix `diagonal d` is centrosymmetric iff `d` is palindromic (`d i.rev = d i`). -/
theorem isCentrosym_diagonal_iff {n : ℕ} {R : Type*} [Zero R] (d : Fin n → R) :
    (diagonal d).IsCentrosym ↔ ∀ i, d i.rev = d i :=
  (isCentrosym_iff_isCentrosymmetric _).trans
    ((isCentrosymmetric_diagonal_iff d).trans (isRevSymmVec_iff_apply d))

/-- A diagonal matrix with palindromic diagonal (`∀ i, d i.rev = d i`) is centrosymmetric. -/
theorem isCentrosym_diagonal {n : ℕ} {R : Type*} [Zero R] {d : Fin n → R}
    (hd : ∀ i, d i.rev = d i) : (diagonal d).IsCentrosym :=
  (isCentrosym_diagonal_iff d).mpr hd

/-- The sum of two centrosymmetric matrices is centrosymmetric. -/
theorem IsCentrosym.add {m n : ℕ} {R : Type*} [Add R] {A B : Matrix (Fin m) (Fin n) R}
    (hA : A.IsCentrosym) (hB : B.IsCentrosym) : (A + B).IsCentrosym :=
  IsRectCentrosymmetric.add hA hB

/-- The negation of a centrosymmetric matrix is centrosymmetric. -/
theorem IsCentrosym.neg {m n : ℕ} {R : Type*} [Neg R] {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsCentrosym) : (-A).IsCentrosym :=
  IsRectCentrosymmetric.neg hA

/-- Negation preserves and reflects centrosymmetry when negation is involutive. -/
theorem isCentrosym_neg_iff {m n : ℕ} {R : Type*} [InvolutiveNeg R]
    (A : Matrix (Fin m) (Fin n) R) : (-A).IsCentrosym ↔ A.IsCentrosym :=
  ⟨fun h ↦ by simpa using h.neg, IsCentrosym.neg⟩

/-- The difference of two centrosymmetric matrices is centrosymmetric. -/
theorem IsCentrosym.sub {m n : ℕ} {R : Type*} [Sub R] {A B : Matrix (Fin m) (Fin n) R}
    (hA : A.IsCentrosym) (hB : B.IsCentrosym) : (A - B).IsCentrosym :=
  IsRectCentrosymmetric.sub hA hB

/-- Scalar multiples of a centrosymmetric matrix are centrosymmetric. -/
theorem IsCentrosym.smul {m n : ℕ} {α R : Type*} [SMul α R] (c : α)
    {A : Matrix (Fin m) (Fin n) R} (hA : A.IsCentrosym) : (c • A).IsCentrosym :=
  IsRectCentrosymmetric.smul c hA

/-- The transpose of a centrosymmetric matrix is centrosymmetric. -/
theorem IsCentrosym.transpose {m n : ℕ} {R : Type*} {A : Matrix (Fin m) (Fin n) R}
    (hA : A.IsCentrosym) : Aᵀ.IsCentrosym :=
  IsRectCentrosymmetric.transpose hA

/-- Transposition preserves and reflects centrosymmetry. -/
theorem isCentrosym_transpose_iff {m n : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin n) R) :
    Aᵀ.IsCentrosym ↔ A.IsCentrosym :=
  ⟨fun h ↦ by simpa using h.transpose, IsCentrosym.transpose⟩

/-- The product of two centrosymmetric matrices (possibly rectangular) over a semiring is
centrosymmetric. -/
theorem IsCentrosym.mul {m k n : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin m) (Fin k) R} {B : Matrix (Fin k) (Fin n) R}
    (hA : A.IsCentrosym) (hB : B.IsCentrosym) : (A * B).IsCentrosym :=
  IsRectCentrosymmetric.mul hA hB

/-- Natural-number powers of a square centrosymmetric matrix over a semiring are centrosymmetric.
-/
theorem IsCentrosym.pow {n : ℕ} {R : Type*} [Semiring R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsCentrosym) (k : ℕ) : (A ^ k).IsCentrosym :=
  (isCentrosym_iff_isCentrosymmetric _).mpr
    (((isCentrosym_iff_isCentrosymmetric A).mp hA).pow k)

/-- Over a commutative ring, the inverse of an invertible centrosymmetric matrix (`IsUnit C.det`)
is centrosymmetric. -/
theorem IsCentrosym.inv {n : ℕ} {R : Type*} [CommRing R] {C : Matrix (Fin n) (Fin n) R}
    (hC : C.IsCentrosym) (_hdet : IsUnit C.det) : C⁻¹.IsCentrosym :=
  (isCentrosym_iff_isCentrosymmetric _).mpr ((isCentrosym_iff_isCentrosymmetric C).mp hC).inv

/-- Outer product `vecMulVec v w` of two symmetric vectors (`exchangeMatrix _ R *ᵥ v = v` and
`exchangeMatrix _ R *ᵥ w = w`) is centrosymmetric. -/
theorem isCentrosym_vecMulVec {m n : ℕ} {R : Type*} [Semiring R] {v : Fin m → R}
    {w : Fin n → R} (hv : exchangeMatrix m R *ᵥ v = v) (hw : exchangeMatrix n R *ᵥ w = w) :
    (vecMulVec v w).IsCentrosym := by
  rw [isCentrosym_iff]
  intro i j
  have hvi : v i.rev = v i := by rw [← exchangeMatrix_mulVec v i, hv]
  have hwj : w j.rev = w j := by rw [← exchangeMatrix_mulVec w j, hw]
  simp [vecMulVec_apply, hvi, hwj]

end Closure

end IsCentrosym

/-! ### 3. Block decompositions factored onto `Matrix.evenBlockMatrix` / `Matrix.oddBlockMatrix` -/

section BlockDecompositions

/-- Canonical block equivalence `Fin m ⊕ Fin m ≃ Fin (2 * m)`, equal to `Matrix.evenBlockEquiv m`.
-/
@[expose] def centrosymEvenEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  evenBlockEquiv m

/-- `Matrix.centrosymEvenEquiv` coincides with `Matrix.evenBlockEquiv`. -/
theorem centrosymEvenEquiv_eq_evenBlockEquiv (m : ℕ) :
    centrosymEvenEquiv m = evenBlockEquiv m :=
  rfl

/-- Coordinate formula for `Matrix.centrosymEvenEquiv` on `Sum.inl`. -/
theorem centrosymEvenEquiv_inl {m : ℕ} (i : Fin m) :
    centrosymEvenEquiv m (Sum.inl i) = (Fin.castAdd m i).cast (two_mul m).symm :=
  rfl

/-- Coordinate formula for `Matrix.centrosymEvenEquiv` on `Sum.inr`. -/
theorem centrosymEvenEquiv_inr {m : ℕ} (i : Fin m) :
    centrosymEvenEquiv m (Sum.inr i) = (Fin.natAdd m i).cast (two_mul m).symm :=
  rfl

/-- `Fin.rev` exchanges the left and right halves under `centrosymEvenEquiv`. -/
@[simp]
theorem centrosymEvenEquiv_rev_inl {m : ℕ} (i : Fin m) :
    (centrosymEvenEquiv m (Sum.inl i)).rev = centrosymEvenEquiv m (Sum.inr i.rev) :=
  rev_evenBlockEquiv_inl m i

/-- `Fin.rev` exchanges the right and left halves under `centrosymEvenEquiv`. -/
@[simp]
theorem centrosymEvenEquiv_rev_inr {m : ℕ} (i : Fin m) :
    (centrosymEvenEquiv m (Sum.inr i)).rev = centrosymEvenEquiv m (Sum.inl i.rev) :=
  rev_evenBlockEquiv_inr m i

/-- Canonical `2*m × 2*m` centrosymmetric block matrix `[A, J B J; B, J A J]` over any type `R`,
factored onto `Matrix.evenBlockMatrix`. -/
@[expose] def centrosymEvenBlock {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  evenBlockMatrix A B.rectReverse B A.rectReverse

/-- Bridge from `Matrix.centrosymEvenBlock` to `Matrix.evenBlockMatrix`. -/
theorem centrosymEvenBlock_eq_evenBlockMatrix {m : ℕ} {R : Type*}
    (A B : Matrix (Fin m) (Fin m) R) :
    centrosymEvenBlock A B = evenBlockMatrix A B.rectReverse B A.rectReverse :=
  rfl

/-- Definitional expansion of `Matrix.centrosymEvenBlock`. -/
theorem centrosymEvenBlock_def {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R) :
    centrosymEvenBlock A B =
      (fromBlocks A (B.submatrix Fin.rev Fin.rev) B (A.submatrix Fin.rev Fin.rev)).reindex
        (centrosymEvenEquiv m) (centrosymEvenEquiv m) := by
  rw [centrosymEvenBlock, evenBlockMatrix_def, centrosymEvenEquiv, rectReverse_def,
    rectReverse_def]

/-- Over any semiring, `centrosymEvenBlock A B` is the block matrix `[A, J B J; B, J A J]`. -/
theorem centrosymEvenBlock_eq_fromBlocks {m : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin m) (Fin m) R) :
    centrosymEvenBlock A B =
      (fromBlocks A (exchangeMatrix m R * B * exchangeMatrix m R) B
        (exchangeMatrix m R * A * exchangeMatrix m R)).reindex
          (centrosymEvenEquiv m) (centrosymEvenEquiv m) := by
  rw [centrosymEvenBlock_def, exchangeMatrix_mul_mul_exchangeMatrix,
    exchangeMatrix_mul_mul_exchangeMatrix]

@[simp, grind =]
theorem centrosymEvenBlock_apply_inl_inl {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (i j : Fin m) :
    centrosymEvenBlock A B (centrosymEvenEquiv m (Sum.inl i)) (centrosymEvenEquiv m (Sum.inl j)) =
      A i j :=
  evenBlockMatrix_apply_inl_inl A B.rectReverse B A.rectReverse i j

@[simp, grind =]
theorem centrosymEvenBlock_apply_inl_inr {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (i j : Fin m) :
    centrosymEvenBlock A B (centrosymEvenEquiv m (Sum.inl i)) (centrosymEvenEquiv m (Sum.inr j)) =
      B i.rev j.rev := by
  rw [centrosymEvenBlock, centrosymEvenEquiv, evenBlockMatrix_apply_inl_inr, rectReverse_apply]

@[simp, grind =]
theorem centrosymEvenBlock_apply_inr_inl {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (i j : Fin m) :
    centrosymEvenBlock A B (centrosymEvenEquiv m (Sum.inr i)) (centrosymEvenEquiv m (Sum.inl j)) =
      B i j :=
  evenBlockMatrix_apply_inr_inl A B.rectReverse B A.rectReverse i j

@[simp, grind =]
theorem centrosymEvenBlock_apply_inr_inr {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (i j : Fin m) :
    centrosymEvenBlock A B (centrosymEvenEquiv m (Sum.inr i)) (centrosymEvenEquiv m (Sum.inr j)) =
      A i.rev j.rev := by
  rw [centrosymEvenBlock, centrosymEvenEquiv, evenBlockMatrix_apply_inr_inr, rectReverse_apply]

/-- Entrywise maps commute with `Matrix.centrosymEvenBlock`. -/
@[simp]
theorem centrosymEvenBlock_map {m : ℕ} {R S : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (f : R → S) :
    (centrosymEvenBlock A B).map f = centrosymEvenBlock (A.map f) (B.map f) := by
  ext u v
  obtain ⟨u, rfl⟩ := (centrosymEvenEquiv m).surjective u
  obtain ⟨v, rfl⟩ := (centrosymEvenEquiv m).surjective v
  rcases u with i | i <;> rcases v with j | j <;> simp

/-- Every `centrosymEvenBlock A B` is centrosymmetric. -/
theorem isCentrosym_centrosymEvenBlock {m : ℕ} {R : Type*}
    (A B : Matrix (Fin m) (Fin m) R) : (centrosymEvenBlock A B).IsCentrosym := by
  rw [isCentrosym_iff]
  intro u v
  obtain ⟨u, rfl⟩ := (centrosymEvenEquiv m).surjective u
  obtain ⟨v, rfl⟩ := (centrosymEvenEquiv m).surjective v
  rcases u with i | i <;> rcases v with j | j <;> simp

/-- Entrywise nonnegativity of `centrosymEvenBlock A B` is equivalent to entrywise nonnegativity
of `A` and `B`. -/
theorem centrosymEvenBlock_nonneg_iff {m : ℕ} {R : Type*} [Zero R] [LE R]
    (A B : Matrix (Fin m) (Fin m) R) :
    (∀ i j, 0 ≤ centrosymEvenBlock A B i j) ↔ (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) := by
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa using h (centrosymEvenEquiv m (Sum.inl i)) (centrosymEvenEquiv m (Sum.inl j))
    · simpa using h (centrosymEvenEquiv m (Sum.inr i)) (centrosymEvenEquiv m (Sum.inl j))
  · rintro ⟨hA, hB⟩ u v
    obtain ⟨u, rfl⟩ := (centrosymEvenEquiv m).surjective u
    obtain ⟨v, rfl⟩ := (centrosymEvenEquiv m).surjective v
    rcases u with i | i <;> rcases v with j | j
    · simpa using hA i j
    · simpa using hB i.rev j.rev
    · simpa using hB i j
    · simpa using hA i.rev j.rev

/-- **Characterization of even-dimensional centrosymmetric matrices**: every centrosymmetric
`2*m × 2*m` matrix `C` equals `centrosymEvenBlock A B` for explicit blocks `A, B` (which are
entrywise nonnegative whenever `C` is). -/
theorem eq_centrosymEvenBlock_of_isCentrosym {m : ℕ} {R : Type*}
    {C : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hC : C.IsCentrosym) :
    let A : Matrix (Fin m) (Fin m) R :=
      C.submatrix (centrosymEvenEquiv m ∘ Sum.inl) (centrosymEvenEquiv m ∘ Sum.inl)
    let B : Matrix (Fin m) (Fin m) R :=
      C.submatrix (centrosymEvenEquiv m ∘ Sum.inr) (centrosymEvenEquiv m ∘ Sum.inl)
    C = centrosymEvenBlock A B := by
  intro A B
  ext u v
  obtain ⟨u, rfl⟩ := (centrosymEvenEquiv m).surjective u
  obtain ⟨v, rfl⟩ := (centrosymEvenEquiv m).surjective v
  rcases u with i | i <;> rcases v with j | j
  · simp [A]
  · simp only [centrosymEvenBlock_apply_inl_inr, B, submatrix_apply, Function.comp_apply]
    rw [← centrosymEvenEquiv_rev_inl i, ← centrosymEvenEquiv_rev_inr j]
    exact (hC.apply _ _).symm
  · simp [B]
  · simp only [centrosymEvenBlock_apply_inr_inr, A, submatrix_apply, Function.comp_apply]
    rw [← centrosymEvenEquiv_rev_inr i, ← centrosymEvenEquiv_rev_inr j]
    exact (hC.apply _ _).symm

/-- Nonnegativity specialization of `Matrix.eq_centrosymEvenBlock_of_isCentrosym`. -/
theorem exists_centrosymEvenBlock_nonneg_of_isCentrosym {m : ℕ} {R : Type*} [Zero R] [LE R]
    {C : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hC : C.IsCentrosym)
    (hnn : ∀ i j, 0 ≤ C i j) :
    ∃ A B : Matrix (Fin m) (Fin m) R,
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧ C = centrosymEvenBlock A B := by
  let A : Matrix (Fin m) (Fin m) R :=
    C.submatrix (centrosymEvenEquiv m ∘ Sum.inl) (centrosymEvenEquiv m ∘ Sum.inl)
  let B : Matrix (Fin m) (Fin m) R :=
    C.submatrix (centrosymEvenEquiv m ∘ Sum.inr) (centrosymEvenEquiv m ∘ Sum.inl)
  refine ⟨A, B, fun i j ↦ hnn _ _, fun i j ↦ hnn _ _,
    eq_centrosymEvenBlock_of_isCentrosym hC⟩

/-- Canonical block equivalence `Fin m ⊕ Fin 1 ⊕ Fin m ≃ Fin (2 * m + 1)`, factored onto
`Matrix.oddBlockEquiv m` via `Equiv.sumAssoc`. -/
@[expose] def centrosymOddEquiv (m : ℕ) : Fin m ⊕ Fin 1 ⊕ Fin m ≃ Fin (2 * m + 1) :=
  (Equiv.sumAssoc (Fin m) (Fin 1) (Fin m)).symm.trans (oddBlockEquiv m)

/-- `Matrix.centrosymOddEquiv` coincides with `Matrix.oddBlockEquiv` up to `Equiv.sumAssoc`. -/
theorem centrosymOddEquiv_eq_oddBlockEquiv (m : ℕ) :
    centrosymOddEquiv m = (Equiv.sumAssoc (Fin m) (Fin 1) (Fin m)).symm.trans (oddBlockEquiv m) :=
  rfl

/-- Coordinate formula for `Matrix.centrosymOddEquiv` on the upper `Fin m` block. -/
theorem centrosymOddEquiv_inl {m : ℕ} (i : Fin m) :
    centrosymOddEquiv m (Sum.inl i) =
      (Fin.castAdd (1 + m) i).cast (by omega : m + (1 + m) = 2 * m + 1) :=
  Fin.ext rfl

/-- Coordinate formula for `Matrix.centrosymOddEquiv` on the middle `Fin 1` index. -/
theorem centrosymOddEquiv_inr_inl {m : ℕ} (k : Fin 1) :
    centrosymOddEquiv m (Sum.inr (Sum.inl k)) =
      (Fin.natAdd m (Fin.castAdd m k)).cast (by omega : m + (1 + m) = 2 * m + 1) := by
  rcases Subsingleton.elim k 0 with rfl
  ext
  simp [centrosymOddEquiv, oddBlockEquiv_inl_inr_val]

/-- Coordinate formula for `Matrix.centrosymOddEquiv` on the lower `Fin m` block. -/
theorem centrosymOddEquiv_inr_inr {m : ℕ} (i : Fin m) :
    centrosymOddEquiv m (Sum.inr (Sum.inr i)) =
      (Fin.natAdd m (Fin.natAdd 1 i)).cast (by omega : m + (1 + m) = 2 * m + 1) := by
  ext
  simp [centrosymOddEquiv, oddBlockEquiv_inr_val]
  omega

/-- `Fin.rev` maps the upper `Fin m` block to the lower `Fin m` block under `centrosymOddEquiv`.
-/
@[simp]
theorem centrosymOddEquiv_rev_inl {m : ℕ} (i : Fin m) :
    (centrosymOddEquiv m (Sum.inl i)).rev = centrosymOddEquiv m (Sum.inr (Sum.inr i.rev)) :=
  rev_oddBlockEquiv_inl_inl m i

/-- `Fin.rev` fixes the middle `Fin 1` index under `centrosymOddEquiv`. -/
@[simp]
theorem centrosymOddEquiv_rev_inr_inl {m : ℕ} (k : Fin 1) :
    (centrosymOddEquiv m (Sum.inr (Sum.inl k))).rev =
      centrosymOddEquiv m (Sum.inr (Sum.inl k)) :=
  rev_oddBlockEquiv_inl_inr m k

/-- `Fin.rev` maps the lower `Fin m` block to the upper `Fin m` block under `centrosymOddEquiv`.
-/
@[simp]
theorem centrosymOddEquiv_rev_inr_inr {m : ℕ} (i : Fin m) :
    (centrosymOddEquiv m (Sum.inr (Sum.inr i))).rev = centrosymOddEquiv m (Sum.inl i.rev) :=
  rev_oddBlockEquiv_inr m i

/-- Canonical `(2*m + 1) × (2*m + 1)` centrosymmetric block matrix
`[A, x, J B J; yᵀ, c, yᵀ J; B, J x, J A J]` over any type `R`, factored onto
`Matrix.oddBlockMatrix`. -/
@[expose] def centrosymOddBlock {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (x y : Fin m → R) (c : R) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R :=
  oddBlockMatrix A B.rectReverse B A.rectReverse
    (replicateCol (Fin 1) x) (replicateCol (Fin 1) (x ∘ Fin.rev))
    (replicateRow (Fin 1) y) (replicateRow (Fin 1) (y ∘ Fin.rev)) c

/-- Bridge from `Matrix.centrosymOddBlock` to `Matrix.oddBlockMatrix`. -/
theorem centrosymOddBlock_eq_oddBlockMatrix {m : ℕ} {R : Type*}
    (A B : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) (c : R) :
    centrosymOddBlock A B x y c =
      oddBlockMatrix A B.rectReverse B A.rectReverse
        (replicateCol (Fin 1) x) (replicateCol (Fin 1) (x ∘ Fin.rev))
        (replicateRow (Fin 1) y) (replicateRow (Fin 1) (y ∘ Fin.rev)) c :=
  rfl

/-- Definitional expansion of `Matrix.centrosymOddBlock`. -/
theorem centrosymOddBlock_def {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (x y : Fin m → R) (c : R) :
    centrosymOddBlock A B x y c =
      (fromBlocks A
        (fromCols (replicateCol (Fin 1) x) (B.submatrix Fin.rev Fin.rev))
        (fromRows (replicateRow (Fin 1) y) B)
        (fromBlocks (of fun _ _ ↦ c) (replicateRow (Fin 1) (y ∘ Fin.rev))
          (replicateCol (Fin 1) (x ∘ Fin.rev)) (A.submatrix Fin.rev Fin.rev))).reindex
        (centrosymOddEquiv m) (centrosymOddEquiv m) := by
  ext u v
  obtain ⟨u, rfl⟩ := (centrosymOddEquiv m).surjective u
  obtain ⟨v, rfl⟩ := (centrosymOddEquiv m).surjective v
  change (oddBlockMatrix A B.rectReverse B A.rectReverse
      (replicateCol (Fin 1) x) (replicateCol (Fin 1) (x ∘ Fin.rev))
      (replicateRow (Fin 1) y) (replicateRow (Fin 1) (y ∘ Fin.rev)) c)
    (oddBlockEquiv m ((Equiv.sumAssoc (Fin m) (Fin 1) (Fin m)).symm u))
    (oddBlockEquiv m ((Equiv.sumAssoc (Fin m) (Fin 1) (Fin m)).symm v)) = _
  rcases u with i | (k | i) <;> rcases v with j | (l | j) <;>
    simp [rectReverse_apply]

/-- Over any semiring, `centrosymOddBlock A B x y c` equals the block matrix
`[A, x, J B J; yᵀ, c, yᵀ J; B, J x, J A J]`. -/
theorem centrosymOddBlock_eq_fromBlocks {m : ℕ} {R : Type*} [Semiring R]
    (A B : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) (c : R) :
    centrosymOddBlock A B x y c =
      (fromBlocks A
        (fromCols (replicateCol (Fin 1) x) (exchangeMatrix m R * B * exchangeMatrix m R))
        (fromRows (replicateRow (Fin 1) y) B)
        (fromBlocks (of fun _ _ ↦ c)
          (replicateRow (Fin 1) (y ᵥ* exchangeMatrix m R))
          (replicateCol (Fin 1) (exchangeMatrix m R *ᵥ x))
          (exchangeMatrix m R * A * exchangeMatrix m R))).reindex
        (centrosymOddEquiv m) (centrosymOddEquiv m) := by
  rw [centrosymOddBlock_def, exchangeMatrix_mul_mul_exchangeMatrix,
    exchangeMatrix_mul_mul_exchangeMatrix, vecMul_exchangeMatrix_eq_comp,
    exchangeMatrix_mulVec_eq_comp]

@[simp, grind =]
theorem centrosymOddBlock_apply_inl_inl {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (x y : Fin m → R) (c : R) (i j : Fin m) :
    centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inl i))
      (centrosymOddEquiv m (Sum.inl j)) = A i j := by
  simp [centrosymOddBlock_def]

@[simp, grind =]
theorem centrosymOddBlock_apply_inl_inr_inl {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (x y : Fin m → R) (c : R) (i : Fin m) (k : Fin 1) :
    centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inl i))
      (centrosymOddEquiv m (Sum.inr (Sum.inl k))) = x i := by
  simp [centrosymOddBlock_def]

@[simp, grind =]
theorem centrosymOddBlock_apply_inl_inr_inr {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (x y : Fin m → R) (c : R) (i j : Fin m) :
    centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inl i))
      (centrosymOddEquiv m (Sum.inr (Sum.inr j))) = B i.rev j.rev := by
  simp [centrosymOddBlock_def]

@[simp, grind =]
theorem centrosymOddBlock_apply_inr_inl_inl {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (x y : Fin m → R) (c : R) (k : Fin 1) (j : Fin m) :
    centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inr (Sum.inl k)))
      (centrosymOddEquiv m (Sum.inl j)) = y j := by
  simp [centrosymOddBlock_def]

@[simp, grind =]
theorem centrosymOddBlock_apply_inr_inl_inr_inl {m : ℕ} {R : Type*}
    (A B : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) (c : R) (k l : Fin 1) :
    centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inr (Sum.inl k)))
      (centrosymOddEquiv m (Sum.inr (Sum.inl l))) = c := by
  simp [centrosymOddBlock_def]

@[simp, grind =]
theorem centrosymOddBlock_apply_inr_inl_inr_inr {m : ℕ} {R : Type*}
    (A B : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) (c : R) (k : Fin 1) (j : Fin m) :
    centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inr (Sum.inl k)))
      (centrosymOddEquiv m (Sum.inr (Sum.inr j))) = y j.rev := by
  simp [centrosymOddBlock_def]

@[simp, grind =]
theorem centrosymOddBlock_apply_inr_inr_inl {m : ℕ} {R : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (x y : Fin m → R) (c : R) (i j : Fin m) :
    centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inr (Sum.inr i)))
      (centrosymOddEquiv m (Sum.inl j)) = B i j := by
  simp [centrosymOddBlock_def]

@[simp, grind =]
theorem centrosymOddBlock_apply_inr_inr_inr_inl {m : ℕ} {R : Type*}
    (A B : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) (c : R) (i : Fin m) (k : Fin 1) :
    centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inr (Sum.inr i)))
      (centrosymOddEquiv m (Sum.inr (Sum.inl k))) = x i.rev := by
  simp [centrosymOddBlock_def]

@[simp, grind =]
theorem centrosymOddBlock_apply_inr_inr_inr_inr {m : ℕ} {R : Type*}
    (A B : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) (c : R) (i j : Fin m) :
    centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inr (Sum.inr i)))
      (centrosymOddEquiv m (Sum.inr (Sum.inr j))) = A i.rev j.rev := by
  simp [centrosymOddBlock_def]

/-- Entrywise maps commute with `Matrix.centrosymOddBlock`. -/
@[simp]
theorem centrosymOddBlock_map {m : ℕ} {R S : Type*} (A B : Matrix (Fin m) (Fin m) R)
    (x y : Fin m → R) (c : R) (f : R → S) :
    (centrosymOddBlock A B x y c).map f =
      centrosymOddBlock (A.map f) (B.map f) (f ∘ x) (f ∘ y) (f c) := by
  ext u v
  obtain ⟨u, rfl⟩ := (centrosymOddEquiv m).surjective u
  obtain ⟨v, rfl⟩ := (centrosymOddEquiv m).surjective v
  rcases u with i | (k | i) <;> rcases v with j | (l | j) <;> simp

/-- Every `centrosymOddBlock A B x y c` is centrosymmetric. -/
theorem isCentrosym_centrosymOddBlock {m : ℕ} {R : Type*}
    (A B : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) (c : R) :
    (centrosymOddBlock A B x y c).IsCentrosym := by
  rw [isCentrosym_iff]
  intro u v
  obtain ⟨u, rfl⟩ := (centrosymOddEquiv m).surjective u
  obtain ⟨v, rfl⟩ := (centrosymOddEquiv m).surjective v
  rcases u with i | (k | i) <;> rcases v with j | (l | j) <;> simp

/-- Entrywise nonnegativity of `centrosymOddBlock A B x y c` is equivalent to entrywise
nonnegativity of `A`, `B`, `x`, `y`, and `c`. -/
theorem centrosymOddBlock_nonneg_iff {m : ℕ} {R : Type*} [Zero R] [LE R]
    (A B : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) (c : R) :
    (∀ i j, 0 ≤ centrosymOddBlock A B x y c i j) ↔
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧
        (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧ 0 ≤ c := by
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · simpa using h (centrosymOddEquiv m (Sum.inl i)) (centrosymOddEquiv m (Sum.inl j))
    · simpa using h (centrosymOddEquiv m (Sum.inr (Sum.inr i))) (centrosymOddEquiv m (Sum.inl j))
    · simpa using h (centrosymOddEquiv m (Sum.inl i)) (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
    · simpa using h (centrosymOddEquiv m (Sum.inr (Sum.inl 0))) (centrosymOddEquiv m (Sum.inl j))
    · simpa using h (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
        (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
  · rintro ⟨hA, hB, hx, hy, hc⟩ u v
    obtain ⟨u, rfl⟩ := (centrosymOddEquiv m).surjective u
    obtain ⟨v, rfl⟩ := (centrosymOddEquiv m).surjective v
    rcases u with i | (k | i) <;> rcases v with j | (l | j)
    · simpa using hA i j
    · simpa using hx i
    · simpa using hB i.rev j.rev
    · simpa using hy j
    · simpa using hc
    · simpa using hy j.rev
    · simpa using hB i j
    · simpa using hx i.rev
    · simpa using hA i.rev j.rev

/-- **Characterization of odd-dimensional centrosymmetric matrices**: every centrosymmetric
`(2*m + 1) × (2*m + 1)` matrix `C` equals `centrosymOddBlock A B x y c` for explicit blocks
`A, B, x, y, c` (which are nonnegative whenever `C` is). -/
theorem eq_centrosymOddBlock_of_isCentrosym {m : ℕ} {R : Type*}
    {C : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R} (hC : C.IsCentrosym) :
    let A : Matrix (Fin m) (Fin m) R :=
      C.submatrix (centrosymOddEquiv m ∘ Sum.inl) (centrosymOddEquiv m ∘ Sum.inl)
    let B : Matrix (Fin m) (Fin m) R :=
      C.submatrix (centrosymOddEquiv m ∘ Sum.inr ∘ Sum.inr) (centrosymOddEquiv m ∘ Sum.inl)
    let x : Fin m → R := fun i ↦
      C (centrosymOddEquiv m (Sum.inl i)) (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
    let y : Fin m → R := fun j ↦
      C (centrosymOddEquiv m (Sum.inr (Sum.inl 0))) (centrosymOddEquiv m (Sum.inl j))
    let c : R :=
      C (centrosymOddEquiv m (Sum.inr (Sum.inl 0))) (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
    C = centrosymOddBlock A B x y c := by
  intro A B x y c
  ext u v
  obtain ⟨u, rfl⟩ := (centrosymOddEquiv m).surjective u
  obtain ⟨v, rfl⟩ := (centrosymOddEquiv m).surjective v
  rcases u with i | (k | i) <;> rcases v with j | (l | j)
  · simp [A]
  · rcases Subsingleton.elim l 0 with rfl
    simp [x]
  · simp only [centrosymOddBlock_apply_inl_inr_inr, B, submatrix_apply, Function.comp_apply]
    rw [← centrosymOddEquiv_rev_inl i, ← centrosymOddEquiv_rev_inr_inr j]
    exact (hC.apply _ _).symm
  · rcases Subsingleton.elim k 0 with rfl
    simp [y]
  · rcases Subsingleton.elim k 0 with rfl
    rcases Subsingleton.elim l 0 with rfl
    simp [c]
  · rcases Subsingleton.elim k 0 with rfl
    simp only [centrosymOddBlock_apply_inr_inl_inr_inr, y]
    nth_rw 2 [← centrosymOddEquiv_rev_inr_inl (0 : Fin 1)]
    rw [← centrosymOddEquiv_rev_inr_inr j]
    exact (hC.apply _ _).symm
  · simp [B]
  · rcases Subsingleton.elim l 0 with rfl
    simp only [centrosymOddBlock_apply_inr_inr_inr_inl, x]
    rw [← centrosymOddEquiv_rev_inr_inr i]
    nth_rw 2 [← centrosymOddEquiv_rev_inr_inl (0 : Fin 1)]
    exact (hC.apply _ _).symm
  · simp only [centrosymOddBlock_apply_inr_inr_inr_inr, A, submatrix_apply, Function.comp_apply]
    rw [← centrosymOddEquiv_rev_inr_inr i, ← centrosymOddEquiv_rev_inr_inr j]
    exact (hC.apply _ _).symm

/-- Nonnegativity specialization of `Matrix.eq_centrosymOddBlock_of_isCentrosym`. -/
theorem exists_centrosymOddBlock_nonneg_of_isCentrosym {m : ℕ} {R : Type*} [Zero R] [LE R]
    {C : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R} (hC : C.IsCentrosym)
    (hnn : ∀ i j, 0 ≤ C i j) :
    ∃ (A B : Matrix (Fin m) (Fin m) R) (x y : Fin m → R) (c : R),
      (∀ i j, 0 ≤ A i j) ∧ (∀ i j, 0 ≤ B i j) ∧ (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧
        0 ≤ c ∧ C = centrosymOddBlock A B x y c := by
  let A : Matrix (Fin m) (Fin m) R :=
    C.submatrix (centrosymOddEquiv m ∘ Sum.inl) (centrosymOddEquiv m ∘ Sum.inl)
  let B : Matrix (Fin m) (Fin m) R :=
    C.submatrix (centrosymOddEquiv m ∘ Sum.inr ∘ Sum.inr) (centrosymOddEquiv m ∘ Sum.inl)
  let x : Fin m → R := fun i ↦
    C (centrosymOddEquiv m (Sum.inl i)) (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
  let y : Fin m → R := fun j ↦
    C (centrosymOddEquiv m (Sum.inr (Sum.inl 0))) (centrosymOddEquiv m (Sum.inl j))
  let c : R :=
    C (centrosymOddEquiv m (Sum.inr (Sum.inl 0))) (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
  refine ⟨A, B, x, y, c, fun i j ↦ hnn _ _, fun i j ↦ hnn _ _, fun i ↦ hnn _ _,
    fun j ↦ hnn _ _, hnn _ _, eq_centrosymOddBlock_of_isCentrosym hC⟩

end BlockDecompositions

end Matrix
