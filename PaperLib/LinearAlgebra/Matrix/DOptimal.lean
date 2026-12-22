module

public import PaperLib.Combinatorics.BlockDesign.Hadamard

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# `{±1}`-Matrices, D-Optimal Designs, Hadamard Optimality, and Two-Block Arrays

Theory of `{±1}`-valued matrices (`Matrix.IsPmOneMatrix`), integer D-optimal matrices maximizing
the determinant over `{±1}`-matrices of a fixed order (`Matrix.IsDOptimalMatrix` and
`Matrix.maxPmOneDet`), Hadamard's determinant inequality `M.det ^ 2 ≤ n ^ n` together with its
sharp equality characterization `M.det ^ 2 = n ^ n ↔ M.IsHadamard`, D-optimality in the Hadamard
regime, affine scalar-plus-all-ones determinants, and commuting two-block / Whiteman arrays.

## Main declarations

- `Matrix.IsPmOneMatrix`, `Matrix.allOnesSquare`, `Matrix.IsHadamard.isPmOneMatrix`,
  `Matrix.isHadamard_int_iff_isPmOneMatrix`, `Matrix.det_smul_one_add_smul_allOnesSquare`.
- `Matrix.IsDOptimalMatrix`, `Matrix.maxPmOneDet`, `Matrix.exists_isDOptimalMatrix`,
  `Matrix.isDOptimalMatrix_iff_det_eq_maxPmOneDet`, `Matrix.two_pow_pred_le_maxPmOneDet`,
  `Matrix.maxPmOneDet_pos`.
- `Matrix.IsPmOneMatrix.det_sq_le_card_pow`, `Matrix.IsPmOneMatrix.det_sq_eq_card_pow_iff`,
  `Matrix.IsHadamard.isDOptimalMatrix_of_det_pos`,
  `Matrix.isDOptimalMatrix_iff_isHadamard_and_det_pos_of_exists`,
  `Matrix.isDOptimalMatrix_pow_two_iff`, `Matrix.isDOptimalMatrix_of_four_dvd_iff`.
- `Matrix.twoBlockArray`, `Matrix.det_twoBlockArray_of_comm`, `Matrix.whitemanArray`,
  `Matrix.det_whitemanArray`.

## References

* Dragomir Ž. Djoković, *A few new orders for D-optimal matrices*, arXiv:2210.03931 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix Polynomial

/-! ### 1. `{±1}`-Matrices and All-Ones Shifts -/

section PmOneBasic

variable {m n m' n' R : Type*} [One R] [Neg R]

/-- A matrix `M` is a `{±1}`-matrix if every entry equals `1` or `-1`. -/
def IsPmOneMatrix (M : Matrix m n R) : Prop := ∀ i j, M i j = 1 ∨ M i j = -1

theorem isPmOneMatrix_def (M : Matrix m n R) :
    M.IsPmOneMatrix = (∀ i j, M i j = 1 ∨ M i j = -1) := by rfl

@[simp, grind =] theorem isPmOneMatrix_iff {M : Matrix m n R} :
    M.IsPmOneMatrix ↔ ∀ i j, M i j = 1 ∨ M i j = -1 := by rfl

/-- Every entry of a `{±1}`-matrix equals `1` or `-1`. -/
theorem IsPmOneMatrix.apply_eq_one_or_neg_one {M : Matrix m n R} (hM : M.IsPmOneMatrix)
    (i : m) (j : n) : M i j = 1 ∨ M i j = -1 := hM i j

/-- Transposing preserves `Matrix.IsPmOneMatrix`. -/
theorem IsPmOneMatrix.transpose {M : Matrix m n R} (hM : M.IsPmOneMatrix) : Mᵀ.IsPmOneMatrix :=
  fun i j ↦ hM j i

theorem isPmOneMatrix_transpose_iff {M : Matrix m n R} :
    Mᵀ.IsPmOneMatrix ↔ M.IsPmOneMatrix := ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Extracting any submatrix preserves `Matrix.IsPmOneMatrix`. -/
theorem IsPmOneMatrix.submatrix {M : Matrix m n R} (hM : M.IsPmOneMatrix)
    (f : m' → m) (g : n' → n) : (M.submatrix f g).IsPmOneMatrix := fun i j ↦ hM (f i) (g j)

/-- Reindexing rows and columns preserves `Matrix.IsPmOneMatrix`. -/
theorem IsPmOneMatrix.reindex {M : Matrix m n R} (hM : M.IsPmOneMatrix)
    (e₁ : m ≃ m') (e₂ : n ≃ n') : (reindex e₁ e₂ M).IsPmOneMatrix := hM.submatrix e₁.symm e₂.symm

theorem isPmOneMatrix_reindex_iff (e₁ : m ≃ m') (e₂ : n ≃ n') {M : Matrix m n R} :
    (reindex e₁ e₂ M).IsPmOneMatrix ↔ M.IsPmOneMatrix :=
  ⟨fun h ↦ by simpa using h.reindex e₁.symm e₂.symm, fun h ↦ h.reindex e₁ e₂⟩

/-- Assembling four `{±1}`-blocks yields a `{±1}`-matrix. -/
theorem IsPmOneMatrix.fromBlocks {A : Matrix m n R} {B : Matrix m n' R}
    {C : Matrix m' n R} {D : Matrix m' n' R} (hA : A.IsPmOneMatrix) (hB : B.IsPmOneMatrix)
    (hC : C.IsPmOneMatrix) (hD : D.IsPmOneMatrix) :
    (Matrix.fromBlocks A B C D).IsPmOneMatrix := by
  rintro (i | i) (j | j); exacts [hA i j, hB i j, hC i j, hD i j]

theorem isPmOneMatrix_fromBlocks_iff {A : Matrix m n R} {B : Matrix m n' R}
    {C : Matrix m' n R} {D : Matrix m' n' R} :
    (Matrix.fromBlocks A B C D).IsPmOneMatrix ↔
      A.IsPmOneMatrix ∧ B.IsPmOneMatrix ∧ C.IsPmOneMatrix ∧ D.IsPmOneMatrix :=
  ⟨fun h ↦ ⟨fun i j ↦ h (.inl i) (.inl j), fun i j ↦ h (.inl i) (.inr j),
    fun i j ↦ h (.inr i) (.inl j), fun i j ↦ h (.inr i) (.inr j)⟩,
    fun ⟨hA, hB, hC, hD⟩ ↦ hA.fromBlocks hB hC hD⟩

end PmOneBasic

section PmOneRingAndAllOnes

/-- Negating a matrix over an involutive negation type preserves `Matrix.IsPmOneMatrix`. -/
theorem IsPmOneMatrix.neg {m n R : Type*} [One R] [InvolutiveNeg R] {M : Matrix m n R}
    (hM : M.IsPmOneMatrix) : (-M).IsPmOneMatrix := fun i j ↦ by
  rcases hM i j with h | h; exacts [Or.inr (by simp [h]), Or.inl (by simp [h])]

theorem isPmOneMatrix_neg_iff {m n R : Type*} [One R] [InvolutiveNeg R]
    {M : Matrix m n R} : (-M).IsPmOneMatrix ↔ M.IsPmOneMatrix :=
  ⟨fun h ↦ neg_neg M ▸ h.neg, fun h ↦ h.neg⟩

/-- Over any ring, every entry of a `{±1}`-matrix squares to `1`. -/
theorem IsPmOneMatrix.sq_eq_one {m n R : Type*} [Ring R] {M : Matrix m n R}
    (hM : M.IsPmOneMatrix) (i : m) (j : n) : M i j ^ 2 = 1 := by
  rcases hM i j with h | h <;> simp [h]

/-- Over any ring, the product of any entry of a `{±1}`-matrix with itself is `1`. -/
theorem IsPmOneMatrix.mul_self_eq_one {m n R : Type*} [Ring R] {M : Matrix m n R}
    (hM : M.IsPmOneMatrix) (i : m) (j : n) : M i j * M i j = 1 := by
  simpa [sq] using hM.sq_eq_one i j

/-- Mapping a `{±1}`-matrix along a ring homomorphism yields a `{±1}`-matrix. -/
theorem IsPmOneMatrix.map_ringHom {m n R S : Type*} [Ring R] [Ring S] {M : Matrix m n R}
    (hM : M.IsPmOneMatrix) (f : R →+* S) : (M.map f).IsPmOneMatrix := fun i j ↦ by
  rcases hM i j with h | h <;> simp [h]

/-- Casting an integer `{±1}`-matrix into any ring yields a `{±1}`-matrix. -/
theorem IsPmOneMatrix.map_intCast {m n R : Type*} [Ring R] {M : Matrix m n ℤ}
    (hM : M.IsPmOneMatrix) : (M.map (Int.cast : ℤ → R)).IsPmOneMatrix := by
  simpa using hM.map_ringHom (Int.castRingHom R)

private lemma mem_unitary_int_iff {u : ℤ} : u ∈ unitary ℤ ↔ u = 1 ∨ u = -1 := by
  rw [Unitary.mem_iff, star_trivial, and_self, ← sq, sq_eq_one_iff]

/-- Every integer Hadamard matrix is a `{±1}`-matrix. -/
theorem IsHadamard.isPmOneMatrix {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℤ}
    (hM : M.IsHadamard) : M.IsPmOneMatrix :=
  fun i j ↦ mem_unitary_int_iff.mp (hM.apply_mem i j)

/-- An integer matrix `M` is Hadamard if and only if `M` is a `{±1}`-matrix satisfying
`M * Mᵀ = Fintype.card n • 1`. -/
theorem isHadamard_int_iff_isPmOneMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} :
    M.IsHadamard ↔ M.IsPmOneMatrix ∧ M * Mᵀ = (Fintype.card n : ℤ) • 1 := by
  by_cases h0 : Fintype.card n = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
    exact ⟨fun h ↦ ⟨h.isPmOneMatrix, Subsingleton.elim _ _⟩, fun _ ↦
      ⟨fun i ↦ isEmptyElim i, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  · have hne : (Fintype.card n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have hreg : IsRegular (Fintype.card n : ℤ) :=
      ⟨fun _ _ h ↦ mul_left_cancel₀ hne h, fun _ _ h ↦ mul_right_cancel₀ hne h⟩
    rw [isHadamard_iff_mul_conjTranspose hreg, conjTranspose_eq_transpose_of_trivial]
    simp only [isPmOneMatrix_iff, mem_unitary_int_iff]

/-- The square `n × n` all-ones matrix with every entry equal to `1`. -/
def allOnesSquare (n R : Type*) [One R] : Matrix n n R := Matrix.of fun _ _ ↦ 1

theorem allOnesSquare_def (n R : Type*) [One R] :
    allOnesSquare n R = Matrix.of fun _ _ ↦ 1 := by rfl

@[simp, grind =] theorem allOnesSquare_apply (n R : Type*) [One R] (i j : n) :
    allOnesSquare n R i j = 1 := by rfl

@[simp] theorem allOnesSquare_transpose (n R : Type*) [One R] :
    (allOnesSquare n R)ᵀ = allOnesSquare n R := by
  ext; simp

/-- The all-ones matrix is a `{±1}`-matrix. -/
theorem isPmOneMatrix_allOnesSquare (n R : Type*) [One R] [Neg R] :
    (allOnesSquare n R).IsPmOneMatrix :=
  fun _ _ ↦ Or.inl rfl

/-- Squaring the `n × n` all-ones matrix multiplies it by `Fintype.card n`. -/
theorem allOnesSquare_mul_allOnesSquare (n R : Type*) [Fintype n] [NonAssocSemiring R] :
    allOnesSquare n R * allOnesSquare n R = Fintype.card n • allOnesSquare n R := by
  ext; simp [Matrix.mul_apply]

/-- Determinant of a scalar shift of the all-ones matrix `a • 1 + b • J` on a nonempty finite
index type over any commutative ring. -/
theorem det_smul_one_add_smul_allOnesSquare {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (hn : 0 < Fintype.card n) (a b : R) :
    (a • (1 : Matrix n n R) + b • allOnesSquare n R).det =
      (a + Fintype.card n • b) * a ^ (Fintype.card n - 1) := by
  set k := Fintype.card n - 1
  have hcard : Fintype.card n = 1 + k := by omega
  let e : n ≃ Unit ⊕ Fin k := Fintype.equivOfCardEq (by simp [hcard])
  let B₁₂ : Matrix Unit (Fin k) R := Matrix.of fun _ _ ↦ 1
  let B₂₁ : Matrix (Fin k) Unit R := Matrix.of fun _ _ ↦ 1
  let M₀ : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) R :=
    a • 1 + b • allOnesSquare (Unit ⊕ Fin k) R
  have hre : reindex e e (a • (1 : Matrix n n R) + b • allOnesSquare n R) = M₀ := by
    ext x y; by_cases hxy : x = y <;> simp [M₀, reindex_apply, submatrix_apply, hxy]
  have hM₀ : M₀ = fromBlocks ((a + b) • 1) (b • B₁₂) (b • B₂₁)
      (a • 1 + b • allOnesSquare (Fin k) R) := by
    ext (⟨⟩ | i) (⟨⟩ | j)
    · simp [M₀]
    · simp [M₀, B₁₂]
    · simp [M₀, B₂₁]
    · by_cases hij : i = j <;> simp [M₀, hij]
  let L : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) R := fromBlocks 1 0 (-B₂₁) 1
  let U : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) R := fromBlocks 1 0 B₂₁ 1
  have hLMU : L * M₀ * U =
      fromBlocks ((a + (1 + k) • b) • (1 : Matrix Unit Unit R)) (b • B₁₂) 0
        (a • (1 : Matrix (Fin k) (Fin k) R)) := by
    rw [hM₀]; simp only [L, U, fromBlocks_multiply]; congr 1
    · ext ⟨⟩ ⟨⟩; simp [B₁₂, B₂₁, Matrix.mul_apply]; ring
    · simp
    · ext i ⟨⟩; simp [B₁₂, B₂₁, Matrix.mul_apply, Matrix.one_apply]
    · ext i j; simp [B₁₂, B₂₁, Matrix.mul_apply]
  have hdet : M₀.det = (L * M₀ * U).det := by simp [L, U, det_mul]
  rw [← det_reindex_self e, hre, hdet, hLMU, det_fromBlocks_zero₂₁, hcard]; simp

end PmOneRingAndAllOnes

/-! ### 2. D-Optimal `{±1}`-Matrices and Maximum Determinant -/

section DOptimal
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- An integer square matrix `M` is **D-optimal** if `M` is a `{±1}`-matrix whose determinant is
at least the determinant of every `{±1}`-matrix of the same order. -/
def IsDOptimalMatrix (M : Matrix n n ℤ) : Prop :=
  M.IsPmOneMatrix ∧ ∀ N : Matrix n n ℤ, N.IsPmOneMatrix → N.det ≤ M.det

theorem isDOptimalMatrix_def (M : Matrix n n ℤ) :
    M.IsDOptimalMatrix =
      (M.IsPmOneMatrix ∧ ∀ N : Matrix n n ℤ, N.IsPmOneMatrix → N.det ≤ M.det) := by rfl

@[simp, grind =] theorem isDOptimalMatrix_iff {M : Matrix n n ℤ} :
    M.IsDOptimalMatrix ↔
      M.IsPmOneMatrix ∧ ∀ N : Matrix n n ℤ, N.IsPmOneMatrix → N.det ≤ M.det := by rfl

/-- Every D-optimal matrix is a `{±1}`-matrix. -/
theorem IsDOptimalMatrix.isPmOneMatrix {M : Matrix n n ℤ} (hM : M.IsDOptimalMatrix) :
    M.IsPmOneMatrix := hM.1

/-- Every `{±1}`-matrix has determinant at most that of any D-optimal matrix of the same order. -/
theorem IsDOptimalMatrix.det_ge {M N : Matrix n n ℤ} (hM : M.IsDOptimalMatrix)
    (hN : N.IsPmOneMatrix) : N.det ≤ M.det := hM.2 N hN

/-- Any two D-optimal matrices on the same index type have equal determinants. -/
theorem IsDOptimalMatrix.det_eq_of_isDOptimalMatrix {M N : Matrix n n ℤ}
    (hM : M.IsDOptimalMatrix) (hN : N.IsDOptimalMatrix) : M.det = N.det :=
  le_antisymm (hN.det_ge hM.isPmOneMatrix) (hM.det_ge hN.isPmOneMatrix)

/-- The transpose of a D-optimal matrix is D-optimal. -/
theorem IsDOptimalMatrix.transpose {M : Matrix n n ℤ} (hM : M.IsDOptimalMatrix) :
    Mᵀ.IsDOptimalMatrix :=
  ⟨hM.isPmOneMatrix.transpose, fun N hN ↦ by rw [det_transpose]; exact hM.det_ge hN⟩

theorem isDOptimalMatrix_transpose_iff {M : Matrix n n ℤ} :
    Mᵀ.IsDOptimalMatrix ↔ M.IsDOptimalMatrix := ⟨fun h ↦ h.transpose, fun h ↦ h.transpose⟩

/-- Simultaneous row and column reindexing preserves D-optimality. -/
theorem IsDOptimalMatrix.reindex {M : Matrix n n ℤ} (hM : M.IsDOptimalMatrix) (e : n ≃ m) :
    (Matrix.reindex e e M).IsDOptimalMatrix := by
  refine ⟨hM.isPmOneMatrix.reindex e e, fun N hN ↦ ?_⟩
  rw [det_reindex_self, ← det_reindex_self e.symm N]
  exact hM.det_ge (hN.reindex e.symm e.symm)

theorem isDOptimalMatrix_reindex_iff (e : n ≃ m) {M : Matrix n n ℤ} :
    (Matrix.reindex e e M).IsDOptimalMatrix ↔ M.IsDOptimalMatrix :=
  ⟨fun h ↦ by simpa using h.reindex e.symm, fun h ↦ h.reindex e⟩

end DOptimal

section MaxPmOneDet

/-- Maximum determinant among all `n × n` integer `{±1}`-matrices. -/
def maxPmOneDet (n : ℕ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty fun B : Matrix (Fin n) (Fin n) Bool ↦
    (Matrix.of fun i j ↦ if B i j then (1 : ℤ) else -1).det

theorem maxPmOneDet_def (n : ℕ) :
    maxPmOneDet n =
      Finset.univ.sup' Finset.univ_nonempty fun B : Matrix (Fin n) (Fin n) Bool ↦
        (Matrix.of fun i j ↦ if B i j then (1 : ℤ) else -1).det := by rfl

private lemma exists_bool_matrix_of_isPmOneMatrix {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M.IsPmOneMatrix) :
    ∃ B : Matrix (Fin n) (Fin n) Bool,
      (Matrix.of fun i j ↦ if B i j then (1 : ℤ) else -1) = M :=
  ⟨Matrix.of fun i j ↦ decide (M i j = 1), by ext i j; rcases hM i j with h | h <;> simp [h]⟩

/-- Every `n × n` `{±1}`-matrix has determinant at most `Matrix.maxPmOneDet n`. -/
theorem IsPmOneMatrix.det_le_maxPmOneDet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M.IsPmOneMatrix) : M.det ≤ maxPmOneDet n := by
  obtain ⟨B, rfl⟩ := exists_bool_matrix_of_isPmOneMatrix hM
  exact Finset.le_sup' (fun B : Matrix (Fin n) (Fin n) Bool ↦
    (Matrix.of fun i j ↦ if B i j then (1 : ℤ) else -1).det) (Finset.mem_univ B)

private lemma isPmOneMatrix_updateRow_neg {n : Type*} [DecidableEq n] {R : Type*} [One R]
    [InvolutiveNeg R] {M : Matrix n n R} (hM : M.IsPmOneMatrix) (i₀ : n) :
    (M.updateRow i₀ (-M i₀)).IsPmOneMatrix := fun i j ↦ by
  by_cases hi : i = i₀
  · subst hi; rcases hM i j with h | h <;> simp [h]
  · simpa [updateRow_ne hi] using hM i j

/-- For every `n : ℕ`, the absolute determinant of any `n × n` `{±1}`-matrix is at most
`Matrix.maxPmOneDet n`. -/
theorem IsPmOneMatrix.abs_det_le_maxPmOneDet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : M.IsPmOneMatrix) : |M.det| ≤ maxPmOneDet n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hE : (1 : Matrix (Fin 0) (Fin 0) ℤ).IsPmOneMatrix := fun i _ ↦ Fin.elim0 i
    simpa using hE.det_le_maxPmOneDet
  · refine abs_le.mpr ⟨?_, hM.det_le_maxPmOneDet⟩
    have hneg := (isPmOneMatrix_updateRow_neg hM ⟨0, hn⟩).det_le_maxPmOneDet
    have hdet : (M.updateRow ⟨0, hn⟩ (-M ⟨0, hn⟩)).det = -M.det := by
      simpa using det_updateRow_smul M ⟨0, hn⟩ (-1 : ℤ) (M ⟨0, hn⟩)
    linarith

/-- For every order `n : ℕ`, there exists an `n × n` D-optimal matrix attaining
`Matrix.maxPmOneDet n`. -/
theorem exists_isDOptimalMatrix (n : ℕ) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, M.IsDOptimalMatrix ∧ M.det = maxPmOneDet n := by
  obtain ⟨B, _, hB⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun B : Matrix (Fin n) (Fin n) Bool ↦
      (Matrix.of fun i j ↦ if B i j then (1 : ℤ) else -1).det)
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ if B i j then 1 else -1
  have hM : M.IsPmOneMatrix := fun i j ↦ by by_cases h : B i j <;> simp [M, h]
  exact ⟨M, ⟨hM, fun N hN ↦ hB ▸ hN.det_le_maxPmOneDet⟩, hB.symm⟩

/-- An `n × n` matrix `M` is D-optimal if and only if `M` is a `{±1}`-matrix with
`M.det = maxPmOneDet n`. -/
theorem isDOptimalMatrix_iff_det_eq_maxPmOneDet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} :
    M.IsDOptimalMatrix ↔ M.IsPmOneMatrix ∧ M.det = maxPmOneDet n := by
  obtain ⟨M₀, hM₀, hdet₀⟩ := exists_isDOptimalMatrix n
  exact ⟨fun hM ↦ ⟨hM.isPmOneMatrix, (hM.det_eq_of_isDOptimalMatrix hM₀).trans hdet₀⟩,
    fun ⟨hpm, hdet⟩ ↦ ⟨hpm, fun N hN ↦ hdet ▸ hN.det_le_maxPmOneDet⟩⟩

/-- Every D-optimal matrix on a finite index type `ι` has determinant
`maxPmOneDet (Fintype.card ι)`. -/
theorem IsDOptimalMatrix.det_eq_maxPmOneDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.IsDOptimalMatrix) :
    M.det = maxPmOneDet (Fintype.card ι) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hre := (isDOptimalMatrix_iff_det_eq_maxPmOneDet.mp (hM.reindex e)).2
  rwa [det_reindex_self] at hre

/-- Explicit `{±1}`-tournament lower bound: `(2 : ℤ) ^ (n - 1) ≤ maxPmOneDet n` for all `n`. -/
theorem two_pow_pred_le_maxPmOneDet (n : ℕ) : (2 : ℤ) ^ (n - 1) ≤ maxPmOneDet n := by
  rcases n with _ | m
  · have hM : (1 : Matrix (Fin 0) (Fin 0) ℤ).IsPmOneMatrix := fun i _ ↦ Fin.elim0 i
    simpa using hM.det_le_maxPmOneDet
  · let B₁₂ : Matrix Unit (Fin m) ℤ := Matrix.of fun _ _ ↦ 1
    let B₂₁ : Matrix (Fin m) Unit ℤ := Matrix.of fun _ _ ↦ 1
    let U : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ if j < i then -1 else 1
    let T₀ : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℤ := fromBlocks 1 B₁₂ (-B₂₁) U
    have hT₀ : T₀.IsPmOneMatrix := IsPmOneMatrix.fromBlocks (fun ⟨⟩ ⟨⟩ ↦ Or.inl rfl)
      (fun ⟨⟩ _ ↦ Or.inl rfl) (fun _ ⟨⟩ ↦ Or.inr rfl)
      (fun i j ↦ by by_cases h : j < i <;> simp [U, h])
    let L : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℤ := fromBlocks 1 0 B₂₁ 1
    let W : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j ↦ if j < i then 0 else 2
    have hW_tri : W.BlockTriangular id := fun i j hij ↦ by have hj : j < i := hij; simp [W, hj]
    have hW_det : W.det = (2 : ℤ) ^ m := by rw [det_of_isUpperTriangular hW_tri]; simp [W]
    have hLT : L * T₀ = fromBlocks 1 B₁₂ 0 W := by
      simp only [L, T₀, fromBlocks_multiply]; congr 1
      · simp
      · simp
      · simp
      · ext i j; by_cases hij : j < i <;> simp [B₁₂, B₂₁, U, W, Matrix.mul_apply, hij]
    have hdetT₀ : T₀.det = (2 : ℤ) ^ m := by
      have h1 : (L * T₀).det = T₀.det := by simp [L, det_mul]
      rw [← h1, hLT, det_fromBlocks_zero₂₁, det_one, one_mul, hW_det]
    let e : Unit ⊕ Fin m ≃ Fin (m + 1) := Fintype.equivOfCardEq (by simp [Nat.add_comm])
    simpa [det_reindex_self, hdetT₀] using (hT₀.reindex e e).det_le_maxPmOneDet

/-- `Matrix.maxPmOneDet n` is strictly positive for every `n : ℕ`. -/
theorem maxPmOneDet_pos (n : ℕ) : 0 < maxPmOneDet n :=
  lt_of_lt_of_le (by positivity) (two_pow_pred_le_maxPmOneDet n)

@[simp] theorem maxPmOneDet_zero : maxPmOneDet 0 = 1 := by
  obtain ⟨M, _, hdet⟩ := exists_isDOptimalMatrix 0; simpa using hdet.symm

end MaxPmOneDet

/-! ### 3. Hadamard's Determinant Inequality and Hadamard-Regime Optimality -/

section HadamardRegime

private lemma eq_one_of_pos_of_log_eq_sub_one {x : ℝ} (hx : 0 < x)
    (hlog : Real.log x = x - 1) : x = 1 := by
  by_contra hne
  have hlog_ne : Real.log x ≠ 0 := fun h0 ↦ by
    rcases Real.log_eq_zero.mp h0 with rfl | rfl | rfl
    · linarith
    · exact hne rfl
    · linarith
  have hexp : Real.log x + 1 < Real.exp (Real.log x) := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hx] at hexp; linarith

/-- **Hadamard's determinant inequality for `{±1}`-matrices**: every `n × n` integer `{±1}`-matrix
satisfies `M.det ^ 2 ≤ (Fintype.card n) ^ (Fintype.card n)`. -/
theorem IsPmOneMatrix.det_sq_le_card_pow {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hM : M.IsPmOneMatrix) :
    M.det ^ 2 ≤ (Fintype.card n : ℤ) ^ Fintype.card n := by
  by_cases h0 : Fintype.card n = 0
  · have : IsEmpty n := Fintype.card_eq_zero_iff.mp h0; simp
  · let MR : Matrix n n ℝ := M.map (Int.castRingHom ℝ)
    let G : Matrix n n ℝ := MR * MRᴴ
    have hMR : MR.IsPmOneMatrix := hM.map_ringHom (Int.castRingHom ℝ)
    have hPSD : G.PosSemidef := posSemidef_self_mul_conjTranspose MR
    have hdiag : ∀ i : n, G i i = (Fintype.card n : ℝ) := fun i ↦ by
      simp [G, Matrix.mul_apply, hMR.mul_self_eq_one]
    have htr : G.trace / (Fintype.card n : ℝ) = (Fintype.card n : ℝ) := by
      have hne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      simp [Matrix.trace, hdiag, mul_div_cancel_right₀ _ hne]
    have hdetG : G.det = ((M.det ^ 2 : ℤ) : ℝ) := by
      have hmap : MR.det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm
      simp [G, det_mul, conjTranspose_eq_transpose_of_trivial, hmap, sq]
    have hbound := hPSD.det_le_trace_div_card_pow
    rw [htr, hdetG] at hbound; exact_mod_cast hbound

/-- **Equality in Hadamard's determinant inequality**: for an `n × n` integer `{±1}`-matrix `M`,
`M.det ^ 2 = (Fintype.card n) ^ (Fintype.card n)` holds if and only if `M` is Hadamard. -/
theorem IsPmOneMatrix.det_sq_eq_card_pow_iff {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hM : M.IsPmOneMatrix) :
    M.det ^ 2 = (Fintype.card n : ℤ) ^ Fintype.card n ↔ M.IsHadamard := by
  refine ⟨fun heq ↦ ?_, fun hH ↦ ?_⟩
  · by_cases h0 : Fintype.card n = 0
    · rw [isHadamard_int_iff_isPmOneMatrix]
      have : IsEmpty n := Fintype.card_eq_zero_iff.mp h0
      exact ⟨hM, Subsingleton.elim _ _⟩
    · rw [isHadamard_int_iff_isPmOneMatrix]
      refine ⟨hM, ?_⟩
      set m : ℕ := Fintype.card n with hm_def
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      let MR : Matrix n n ℝ := M.map (Int.castRingHom ℝ)
      let G : Matrix n n ℝ := MR * MRᴴ
      have hMR : MR.IsPmOneMatrix := hM.map_ringHom (Int.castRingHom ℝ)
      have hPSD : G.PosSemidef := posSemidef_self_mul_conjTranspose MR
      have hdetG : G.det = (m : ℝ) ^ m := by
        have hmap : MR.det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm
        have heqR : ((M.det ^ 2 : ℤ) : ℝ) = (m : ℝ) ^ m := by exact_mod_cast heq
        simpa [G, det_mul, conjTranspose_eq_transpose_of_trivial, hmap, sq] using heqR
      have hPD : G.PosDef :=
        hPSD.posDef_iff_det_ne_zero.mpr (by rw [hdetG]; positivity)
      have hdiag : ∀ i : n, G i i = (m : ℝ) := fun i ↦ by
        simp [G, Matrix.mul_apply, hMR.mul_self_eq_one, m]
      let ev : n → ℝ := hPD.1.eigenvalues
      have hprod_ev : ∏ i : n, ev i = (m : ℝ) ^ m := by
        simpa [ev, hdetG] using hPD.1.det_eq_prod_eigenvalues.symm
      have hsum_ev : ∑ i : n, ev i = (m : ℝ) * (m : ℝ) := by
        have htrG : G.trace = (m : ℝ) * (m : ℝ) := by simp [Matrix.trace, hdiag, m]
        simpa [ev, htrG] using hPD.1.trace_eq_sum_eigenvalues.symm
      let x : n → ℝ := fun i ↦ ev i / (m : ℝ)
      have hx_pos : ∀ i : n, 0 < x i := fun i ↦ div_pos (hPD.eigenvalues_pos i) hm_pos
      have hprod_x : ∏ i : n, x i = 1 := by
        simp only [x, Finset.prod_div_distrib, hprod_ev]
        rw [Finset.prod_const, Finset.card_univ, ← hm_def]
        exact div_self (pow_ne_zero m hm_pos.ne')
      have hsum_x : ∑ i : n, (x i - 1) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, hsum_ev, mul_div_cancel_right₀ _ hm_pos.ne']
        simp [m]
      have hsum_log : ∑ i : n, Real.log (x i) = 0 := by
        rw [← Real.log_prod (fun i _ ↦ (hx_pos i).ne'), hprod_x, Real.log_one]
      have heq_log : ∀ i ∈ (Finset.univ : Finset n), Real.log (x i) = x i - 1 :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ Real.log_le_sub_one_of_pos (hx_pos i))).mp
          (hsum_log.trans hsum_x.symm)
      have hev_eq : RCLike.ofReal ∘ ev = fun _ : n ↦ (m : ℝ) := funext fun i ↦
        (div_eq_one_iff_eq hm_pos.ne').mp
          (eq_one_of_pos_of_log_eq_sub_one (hx_pos i) (heq_log i (Finset.mem_univ i)))
      have hG_eq : G = (m : ℝ) • 1 := by
        have hspec := hPD.1.spectral_theorem; change G = _ at hspec; rw [hev_eq] at hspec
        have hdiag_m : diagonal (fun _ : n ↦ (m : ℝ)) = (m : ℝ) • (1 : Matrix n n ℝ) := by
          ext i j; by_cases h : i = j <;> simp [h]
        rwa [hdiag_m, map_smul, map_one] at hspec
      have hmapM : (M * Mᵀ).map (Int.cast : ℤ → ℝ) =
          (((m : ℤ) • (1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℝ) := by
        have h1 : (M * Mᵀ).map (Int.cast : ℤ → ℝ) = G := by
          ext i j; simp [G, MR, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
        have h2 : (((m : ℤ) • (1 : Matrix n n ℤ))).map (Int.cast : ℤ → ℝ) =
            (m : ℝ) • (1 : Matrix n n ℝ) := by
          ext i j; by_cases h : i = j <;> simp [Matrix.natCast_apply, h]
        rw [h1, hG_eq, h2]
      exact Matrix.map_injective Int.cast_injective hmapM
  · calc
      M.det ^ 2 = (M * Mᴴ).det := by simp [conjTranspose_eq_transpose_of_trivial, det_mul, sq]
      _ = ((Fintype.card n : ℤ) • (1 : Matrix n n ℤ)).det := congr_arg det hH.mul_conjTranspose
      _ = (Fintype.card n : ℤ) ^ Fintype.card n := by rw [det_smul, det_one, mul_one]

/-- Every integer Hadamard matrix with positive determinant is D-optimal. -/
theorem IsHadamard.isDOptimalMatrix_of_det_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℤ} (hH : M.IsHadamard) (hpos : 0 < M.det) : M.IsDOptimalMatrix := by
  refine ⟨hH.isPmOneMatrix, fun N hN ↦ ?_⟩
  by_cases hNpos : N.det ≤ 0; · linarith
  have hsq : N.det ^ 2 ≤ M.det ^ 2 := by
    rw [hH.isPmOneMatrix.det_sq_eq_card_pow_iff.mpr hH]; exact hN.det_sq_le_card_pow
  nlinarith

/-- If an `n × n` integer Hadamard matrix exists, there exists one with positive determinant. -/
theorem exists_isHadamard_and_det_pos_of_isHadamard {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsHadamard) : ∃ H' : Matrix (Fin n) (Fin n) ℤ, H'.IsHadamard ∧ 0 < H'.det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact ⟨H, hH, by simp⟩
  have hsq : H.det ^ 2 = (n : ℤ) ^ n := by
    simpa using hH.isPmOneMatrix.det_sq_eq_card_pow_iff.mpr hH
  have hpow_pos : 0 < (n : ℤ) ^ n := pow_pos (Nat.cast_pos.mpr hn) n
  rcases lt_trichotomy H.det 0 with hneg | hzero | hpos
  · let H' := H.updateRow ⟨0, hn⟩ (-H ⟨0, hn⟩)
    have hpm' : H'.IsPmOneMatrix := isPmOneMatrix_updateRow_neg hH.isPmOneMatrix ⟨0, hn⟩
    have hdet' : H'.det = -H.det := by
      simpa [H'] using det_updateRow_smul H ⟨0, hn⟩ (-1 : ℤ) (H ⟨0, hn⟩)
    exact ⟨H', hpm'.det_sq_eq_card_pow_iff.mp (by simpa [hdet'] using hsq), by linarith⟩
  · exfalso; rw [hzero] at hsq; norm_num at hsq; omega
  · exact ⟨H, hH, hpos⟩

/-- Whenever an `n × n` integer Hadamard matrix exists, a matrix `M` is D-optimal if and only if
`M` is Hadamard with positive determinant. -/
theorem isDOptimalMatrix_iff_isHadamard_and_det_pos_of_exists {n : ℕ}
    (hex : ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) {M : Matrix (Fin n) (Fin n) ℤ} :
    M.IsDOptimalMatrix ↔ M.IsHadamard ∧ 0 < M.det := by
  refine ⟨fun hM ↦ ?_, fun ⟨hH, hpos⟩ ↦ hH.isDOptimalMatrix_of_det_pos hpos⟩
  obtain ⟨H, hH, hHpos⟩ := hex.elim fun H hH ↦ exists_isHadamard_and_det_pos_of_isHadamard hH
  have hle : H.det ≤ M.det := hM.det_ge hH.isPmOneMatrix
  have hHsq : H.det ^ 2 = (n : ℤ) ^ n := by
    simpa using hH.isPmOneMatrix.det_sq_eq_card_pow_iff.mpr hH
  have hMsq : M.det ^ 2 ≤ (n : ℤ) ^ n := by simpa using hM.isPmOneMatrix.det_sq_le_card_pow
  have heq : M.det ^ 2 = (Fintype.card (Fin n) : ℤ) ^ Fintype.card (Fin n) := by
    simp only [Fintype.card_fin]; nlinarith
  exact ⟨hM.isPmOneMatrix.det_sq_eq_card_pow_iff.mp heq, lt_of_lt_of_le hHpos hle⟩

/-- Whenever an `n × n` integer Hadamard matrix exists, `maxPmOneDet n ^ 2 = n ^ n`. -/
theorem maxPmOneDet_sq_eq_pow_of_exists_isHadamard {n : ℕ}
    (hex : ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) :
    maxPmOneDet n ^ 2 = (n : ℤ) ^ n := by
  obtain ⟨M, hM, hdet⟩ := exists_isDOptimalMatrix n
  have hH := ((isDOptimalMatrix_iff_isHadamard_and_det_pos_of_exists hex).mp hM).1
  simpa [hdet] using hH.isPmOneMatrix.det_sq_eq_card_pow_iff.mpr hH

/-- For even `n`, existence of an `n × n` integer Hadamard matrix implies
`maxPmOneDet n = n ^ (n / 2)`. -/
theorem maxPmOneDet_eq_pow_half_of_exists_isHadamard {n : ℕ} (heven : Even n)
    (hex : ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsHadamard) :
    maxPmOneDet n = (n : ℤ) ^ (n / 2) := by
  have hsq := maxPmOneDet_sq_eq_pow_of_exists_isHadamard hex
  obtain ⟨k, rfl⟩ := heven; rw [show (k + k) / 2 = k by omega]
  rw [show ((k + k : ℕ) : ℤ) ^ (k + k) = (((k + k : ℕ) : ℤ) ^ k) ^ 2 by rw [← pow_mul, mul_two]]
    at hsq
  nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq, (maxPmOneDet_pos (k + k)).le,
    (by positivity : 0 ≤ ((k + k : ℕ) : ℤ) ^ k)]

@[simp] theorem maxPmOneDet_one : maxPmOneDet 1 = 1 := by
  have hsq := maxPmOneDet_sq_eq_pow_of_exists_isHadamard ⟨hadamardOne, isHadamard_hadamardOne⟩
  norm_num at hsq; rcases hsq with h | h; exacts [h, by linarith [maxPmOneDet_pos 1]]

@[simp] theorem maxPmOneDet_two : maxPmOneDet 2 = 2 := by
  simpa using maxPmOneDet_eq_pow_half_of_exists_isHadamard (by decide)
    ⟨hadamardTwo, isHadamard_hadamardTwo⟩

/-- Unconditional D-optimality characterization at order `1`. -/
theorem isDOptimalMatrix_fin_one_iff {M : Matrix (Fin 1) (Fin 1) ℤ} :
    M.IsDOptimalMatrix ↔ M.IsHadamard ∧ 0 < M.det :=
  isDOptimalMatrix_iff_isHadamard_and_det_pos_of_exists ⟨hadamardOne, isHadamard_hadamardOne⟩

/-- Unconditional D-optimality characterization at order `2`. -/
theorem isDOptimalMatrix_fin_two_iff {M : Matrix (Fin 2) (Fin 2) ℤ} :
    M.IsDOptimalMatrix ↔ M.IsHadamard ∧ 0 < M.det :=
  isDOptimalMatrix_iff_isHadamard_and_det_pos_of_exists ⟨hadamardTwo, isHadamard_hadamardTwo⟩

/-- Unconditional D-optimality characterization at every Sylvester order `2 ^ k`. -/
theorem isDOptimalMatrix_pow_two_iff (k : ℕ) {M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ} :
    M.IsDOptimalMatrix ↔ M.IsHadamard ∧ 0 < M.det :=
  isDOptimalMatrix_iff_isHadamard_and_det_pos_of_exists
    ⟨hadamardPowTwo k, isHadamard_hadamardPowTwo k⟩

/-- Unconditional maximum `{±1}`-determinant at Sylvester order `2 ^ (k + 1)`. -/
theorem maxPmOneDet_pow_two_succ (k : ℕ) :
    maxPmOneDet (2 ^ (k + 1)) = (2 ^ (k + 1) : ℤ) ^ (2 ^ k) := by
  have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
  simpa [hdiv] using maxPmOneDet_eq_pow_half_of_exists_isHadamard ⟨2 ^ k, by ring⟩
    ⟨hadamardPowTwo (k + 1), isHadamard_hadamardPowTwo (k + 1)⟩

/-- Conditional on `Matrix.HadamardConjectureAt (n / 4)`, D-optimality at positive order `4 ∣ n`
coincides with positive-determinant Hadamard matrices. -/
theorem isDOptimalMatrix_of_four_dvd_iff {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hconj : HadamardConjectureAt (n / 4)) {M : Matrix (Fin n) (Fin n) ℤ} :
    M.IsDOptimalMatrix ↔ M.IsHadamard ∧ 0 < M.det := by
  obtain ⟨m, rfl⟩ := h4; rw [show 4 * m / 4 = m by omega] at hconj
  exact isDOptimalMatrix_iff_isHadamard_and_det_pos_of_exists (hconj (by omega))

/-- Conditional on `Matrix.HadamardConjectureAt (n / 4)`, `maxPmOneDet n = n ^ (n / 2)` for every
multiple of `4`. -/
theorem maxPmOneDet_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) (hconj : HadamardConjectureAt (n / 4)) :
    maxPmOneDet n = (n : ℤ) ^ (n / 2) := by
  obtain ⟨m, rfl⟩ := h4
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  rw [show 4 * m / 4 = m by omega] at hconj
  exact maxPmOneDet_eq_pow_half_of_exists_isHadamard ⟨2 * m, by omega⟩ (hconj hm)

end HadamardRegime

/-! ### 4. Two-Block Commuting Arrays and Whiteman Arrays -/

section TwoBlockAndWhiteman

variable {n R : Type*}

/-- The two-block array `fromBlocks A B (-Bᵀ) Aᵀ` associated to square blocks `A, B`. -/
def twoBlockArray [Neg R] (A B : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks A B (-Bᵀ) Aᵀ

theorem twoBlockArray_def [Neg R] (A B : Matrix n n R) :
    twoBlockArray A B = Matrix.fromBlocks A B (-Bᵀ) Aᵀ := by rfl

@[simp, grind =] theorem twoBlockArray_apply_inl_inl [Neg R] (A B : Matrix n n R) (i j : n) :
    twoBlockArray A B (.inl i) (.inl j) = A i j := by rfl

@[simp, grind =] theorem twoBlockArray_apply_inl_inr [Neg R] (A B : Matrix n n R) (i j : n) :
    twoBlockArray A B (.inl i) (.inr j) = B i j := by rfl

@[simp, grind =] theorem twoBlockArray_apply_inr_inl [Neg R] (A B : Matrix n n R) (i j : n) :
    twoBlockArray A B (.inr i) (.inl j) = -B j i := by rfl

@[simp, grind =] theorem twoBlockArray_apply_inr_inr [Neg R] (A B : Matrix n n R) (i j : n) :
    twoBlockArray A B (.inr i) (.inr j) = A j i := by rfl

/-- `Matrix.twoBlockArray A B` is a `{±1}`-matrix when `A` and `B` are `{±1}`-matrices. -/
theorem IsPmOneMatrix.twoBlockArray [One R] [InvolutiveNeg R] {A B : Matrix n n R}
    (hA : A.IsPmOneMatrix) (hB : B.IsPmOneMatrix) : (Matrix.twoBlockArray A B).IsPmOneMatrix :=
  hA.fromBlocks hB hB.transpose.neg hA.transpose

theorem isPmOneMatrix_twoBlockArray_iff [One R] [InvolutiveNeg R] {A B : Matrix n n R} :
    (twoBlockArray A B).IsPmOneMatrix ↔ A.IsPmOneMatrix ∧ B.IsPmOneMatrix :=
  ⟨fun h ↦ ⟨fun i j ↦ h (.inl i) (.inl j), fun i j ↦ h (.inl i) (.inr j)⟩,
    fun ⟨hA, hB⟩ ↦ hA.twoBlockArray hB⟩

/-- Gram matrix of `Matrix.twoBlockArray A B` when `A` and `B` commute. -/
theorem twoBlockArray_mul_transpose_of_comm [Fintype n] [CommRing R] {A B : Matrix n n R}
    (hcomm : A * B = B * A) :
    twoBlockArray A B * (twoBlockArray A B)ᵀ =
      Matrix.fromBlocks (A * Aᵀ + B * Bᵀ) 0 0 (Aᵀ * A + Bᵀ * B) := by
  have hcommT : Bᵀ * Aᵀ = Aᵀ * Bᵀ := by simpa [transpose_mul] using congr_arg transpose hcomm
  simp [twoBlockArray_def, fromBlocks_transpose, fromBlocks_multiply, hcomm, hcommT, add_comm]

/-- **Determinant of a commuting two-block array**: over any commutative ring `R`, if `A` and `B`
commute (`A * B = B * A`), then `(twoBlockArray A B).det = (A * Aᵀ + B * Bᵀ).det`. -/
theorem det_twoBlockArray_of_comm [Fintype n] [DecidableEq n] [CommRing R] {A B : Matrix n n R}
    (hcomm : A * B = B * A) : (twoBlockArray A B).det = (A * Aᵀ + B * Bᵀ).det := by
  let AX : Matrix n n R[X] := (Polynomial.X : R[X]) • (1 : Matrix n n R[X]) + A.map Polynomial.C
  let BX : Matrix n n R[X] := B.map Polynomial.C
  have hmap_mul : A.map Polynomial.C * B.map Polynomial.C =
      B.map Polynomial.C * A.map Polynomial.C := Matrix.ext fun i j ↦ by
    simp only [Matrix.mul_apply, map_apply, ← Polynomial.C_mul, ← map_sum]
    exact congr_arg Polynomial.C (congr_fun (congr_fun hcomm i) j)
  have hcommX : AX * BX = BX * AX := by simp [AX, BX, add_mul, mul_add, hmap_mul]
  have hcommXT : BXᵀ * AXᵀ = AXᵀ * BXᵀ := by
    simpa [transpose_mul] using congr_arg transpose hcommX
  have hblock :
      twoBlockArray AX BX * fromBlocks AXᵀ 0 BXᵀ 1 =
        fromBlocks (AX * AXᵀ + BX * BXᵀ) BX 0 AXᵀ := by
    simp [twoBlockArray_def, fromBlocks_multiply, hcommXT]
  have hAXT : AXᵀ = charmatrix (-Aᵀ) := Matrix.ext fun i j ↦ by
    by_cases hij : i = j <;> simp [AX, hij, eq_comm]
  have hreg : IsRegular AX.det := by
    rw [← det_transpose, hAXT]; exact ((-Aᵀ).charpoly_monic).isRegular
  have hdetX : (twoBlockArray AX BX).det = (AX * AXᵀ + BX * BXᵀ).det := by
    have hdet_eq := congr_arg det hblock
    simp only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_transpose, det_one,
      mul_one] at hdet_eq
    exact hreg.right hdet_eq
  let ev0 : R[X] →+* R := Polynomial.evalRingHom 0
  have hevAX : ev0.mapMatrix AX = A := Matrix.ext fun i j ↦ by
    by_cases hij : i = j <;> simp [AX, ev0, hij]
  have hevBX : ev0.mapMatrix BX = B := Matrix.ext fun i j ↦ by simp [BX, ev0]
  have hev_lhs : ev0.mapMatrix (twoBlockArray AX BX) = twoBlockArray A B := Matrix.ext fun
    | .inl i, .inl j => by by_cases hij : i = j <;> simp [twoBlockArray_def, ev0, AX, hij]
    | .inl i, .inr j => by simp [twoBlockArray_def, ev0, BX]
    | .inr i, .inl j => by simp [twoBlockArray_def, ev0, BX]
    | .inr i, .inr j => by by_cases hij : j = i <;> simp [twoBlockArray_def, ev0, AX, hij]
  have hevAXT : ev0.mapMatrix AXᵀ = Aᵀ := hevAX ▸ rfl
  have hevBXT : ev0.mapMatrix BXᵀ = Bᵀ := hevBX ▸ rfl
  have hev_rhs : ev0.mapMatrix (AX * AXᵀ + BX * BXᵀ) = A * Aᵀ + B * Bᵀ := by
    rw [map_add, map_mul, map_mul, hevAX, hevAXT, hevBX, hevBXT]
  have heval := congr_arg ev0 hdetX
  rwa [ev0.map_det, ev0.map_det, hev_lhs, hev_rhs] at heval

/-- The Whiteman two-block array `fromBlocks S S (-S) S` associated to a square matrix `S`. -/
def whitemanArray [Neg R] (S : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks S S (-S) S

theorem whitemanArray_def [Neg R] (S : Matrix n n R) :
    whitemanArray S = Matrix.fromBlocks S S (-S) S := by rfl

@[simp, grind =] theorem whitemanArray_apply_inl_inl [Neg R] (S : Matrix n n R) (i j : n) :
    whitemanArray S (.inl i) (.inl j) = S i j := by rfl

@[simp, grind =] theorem whitemanArray_apply_inl_inr [Neg R] (S : Matrix n n R) (i j : n) :
    whitemanArray S (.inl i) (.inr j) = S i j := by rfl

@[simp, grind =] theorem whitemanArray_apply_inr_inl [Neg R] (S : Matrix n n R) (i j : n) :
    whitemanArray S (.inr i) (.inl j) = -S i j := by rfl

@[simp, grind =] theorem whitemanArray_apply_inr_inr [Neg R] (S : Matrix n n R) (i j : n) :
    whitemanArray S (.inr i) (.inr j) = S i j := by rfl

/-- `Matrix.whitemanArray S` is a `{±1}`-matrix when `S` is a `{±1}`-matrix. -/
theorem IsPmOneMatrix.whitemanArray [One R] [InvolutiveNeg R] {S : Matrix n n R}
    (hS : S.IsPmOneMatrix) : (Matrix.whitemanArray S).IsPmOneMatrix :=
  hS.fromBlocks hS hS.neg hS

theorem isPmOneMatrix_whitemanArray_iff [One R] [InvolutiveNeg R] {S : Matrix n n R} :
    (whitemanArray S).IsPmOneMatrix ↔ S.IsPmOneMatrix :=
  ⟨fun h i j ↦ h (.inl i) (.inl j), fun h ↦ h.whitemanArray⟩

/-- **Determinant of a Whiteman array**: over any commutative ring `R`,
`(whitemanArray S).det = 2 ^ Fintype.card n * S.det ^ 2`. -/
theorem det_whitemanArray [Fintype n] [DecidableEq n] [CommRing R] (S : Matrix n n R) :
    (whitemanArray S).det = 2 ^ Fintype.card n * S.det ^ 2 := by
  let L : Matrix (n ⊕ n) (n ⊕ n) R := fromBlocks 1 0 1 1
  have hmul : L * whitemanArray S = fromBlocks S S 0 ((2 : R) • S) := by
    simp [L, whitemanArray_def, fromBlocks_multiply, two_smul]
  have hdet := congr_arg det hmul
  rw [det_mul, show L.det = 1 by simp [L], one_mul, det_fromBlocks_zero₂₁, det_smul] at hdet
  linear_combination hdet

end TwoBlockAndWhiteman

end Matrix
