module

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Matrix
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The Monoid $SL_2(\mathbb{N}_0)$ of Nonnegative Integral Unimodular $2 \times 2$ Matrices

This module develops the submonoid `PaperLib.Matrix.SpecialLinearNat` ($SL_2(\mathbb{N}_0)$) of
`Matrix.SpecialLinearGroup (Fin 2) ℤ` consisting of $2 \times 2$ unimodular matrices with
nonnegative integer entries: basic entrywise/determinant API (`toNatMatrix`, `det_nat_eq`,
`ofEntries`), shear generators `genS` and `genT` (matching `PaperLib.sternMatrixR` and
`PaperLib.sternMatrixL` from `PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Matrix`),
the outer involution `comp` (conjugation by `[[0, 1], [1, 0]]`), Nathanson's Free Monoid Theorem
(`freeMonoidEquiv : FreeMonoid Bool ≃* SpecialLinearNat`), the interior semigroup `IsInterior`,
and the breadth-first binary tree enumeration `treeEnum : {k : ℕ // 1 ≤ k} ≃ SpecialLinearNat`.

## Main declarations

* `PaperLib.Matrix.SpecialLinearNat`, `PaperLib.Matrix.mem_specialLinearNat_iff`,
  `PaperLib.Matrix.SpecialLinearNat.ext`, `PaperLib.Matrix.SpecialLinearNat.ext_iff`,
  `PaperLib.Matrix.SpecialLinearNat.toNatMatrix`, `PaperLib.Matrix.SpecialLinearNat.det_nat_eq`,
  `PaperLib.Matrix.SpecialLinearNat.ofEntries`.
* `PaperLib.Matrix.SpecialLinearNat.genS`, `PaperLib.Matrix.SpecialLinearNat.genT`,
  `PaperLib.Matrix.SpecialLinearNat.coe_genS_eq_sternMatrixR`,
  `PaperLib.Matrix.SpecialLinearNat.coe_genT_eq_sternMatrixL`,
  `PaperLib.Matrix.SpecialLinearNat.genS_pow`, `PaperLib.Matrix.SpecialLinearNat.genT_pow`.
* `PaperLib.Matrix.SpecialLinearNat.comp`, `PaperLib.Matrix.SpecialLinearNat.coe_comp_eq_conj`,
  `PaperLib.Matrix.SpecialLinearNat.comp_comp`, `PaperLib.Matrix.SpecialLinearNat.comp_genS`,
  `PaperLib.Matrix.SpecialLinearNat.comp_genT`,
  `PaperLib.Matrix.SpecialLinearNat.genT_mul_eq_comp_genS_comp`,
  `PaperLib.Matrix.SpecialLinearNat.genS_mul_eq_comp_genT_comp`.
* `PaperLib.Matrix.SpecialLinearNat.left_factor_uniqueness`,
  `PaperLib.Matrix.SpecialLinearNat.left_factor_uniqueness_comp`,
  `PaperLib.Matrix.SpecialLinearNat.freeMonoidEquiv`,
  `PaperLib.Matrix.SpecialLinearNat.freeMonoidEquiv_of_false`,
  `PaperLib.Matrix.SpecialLinearNat.freeMonoidEquiv_of_true`,
  `PaperLib.Matrix.SpecialLinearNat.freeMonoidEquiv_symm_one`,
  `PaperLib.Matrix.SpecialLinearNat.freeMonoidEquiv_symm_genS_mul`,
  `PaperLib.Matrix.SpecialLinearNat.freeMonoidEquiv_symm_genT_mul`,
  `PaperLib.Matrix.SpecialLinearNat.comp_freeMonoidEquiv`.
* `PaperLib.Matrix.SpecialLinearNat.IsInterior`, `PaperLib.Matrix.SpecialLinearNat.isInterior_def`,
  `PaperLib.Matrix.SpecialLinearNat.isInterior_iff`,
  `PaperLib.Matrix.SpecialLinearNat.isInterior_iff_ne_pow`,
  `PaperLib.Matrix.SpecialLinearNat.isInterior_genS_mul_genT`,
  `PaperLib.Matrix.SpecialLinearNat.isInterior_genT_mul_genS`,
  `PaperLib.Matrix.SpecialLinearNat.IsInterior.mul_left`,
  `PaperLib.Matrix.SpecialLinearNat.IsInterior.mul_right`.
* `PaperLib.Matrix.SpecialLinearNat.treeEnum`, `PaperLib.Matrix.SpecialLinearNat.treeEnum_one`,
  `PaperLib.Matrix.SpecialLinearNat.treeEnum_two_mul`,
  `PaperLib.Matrix.SpecialLinearNat.treeEnum_two_mul_add_one`,
  `PaperLib.Matrix.SpecialLinearNat.treeEnum_two_pow`,
  `PaperLib.Matrix.SpecialLinearNat.treeEnum_two_pow_succ_sub_one`.

## References

* M. B. Nathanson, *A forest of linear fractional transformations*, Int. J. Number Theory 11
  (2015), 1275--1299.
* Anton Shakov, *Polynomials whose divisors are enumerated by $SL_2(N_0)$*, arXiv:2405.03552
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-- The submonoid $SL_2(\mathbb{N}_0)$ of `Matrix.SpecialLinearGroup (Fin 2) ℤ` consisting of
$2 \times 2$ unimodular matrices with nonnegative integer entries. -/
@[expose]
def SpecialLinearNat : Submonoid (_root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  carrier := { A | ∀ i j, 0 ≤ (A : _root_.Matrix (Fin 2) (Fin 2) ℤ) i j }
  one_mem' i j := by fin_cases i <;> fin_cases j <;> simp
  mul_mem' {A B} hA hB i j := by
    rw [SpecialLinearGroup.coe_mul, _root_.Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hA i k) (hB k j)

/-- Membership criterion for `PaperLib.Matrix.SpecialLinearNat`: all matrix entries are
nonnegative. -/
@[grind =]
theorem mem_specialLinearNat_iff (A : SpecialLinearGroup (Fin 2) ℤ) :
    A ∈ SpecialLinearNat ↔ ∀ i j, 0 ≤ (A : _root_.Matrix (Fin 2) (Fin 2) ℤ) i j :=
  Iff.rfl

namespace SpecialLinearNat

section BasicAPI

/-- Entrywise extensionality characterization for `Matrix.SpecialLinearNat`. -/
theorem ext_iff (A B : SpecialLinearNat) :
    A = B ↔ ∀ i j, ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((B : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j := by
  rw [Subtype.ext_iff, SpecialLinearGroup.ext_iff]

/-- Two elements of `Matrix.SpecialLinearNat` are equal if all corresponding entries agree. -/
@[ext]
theorem ext {A B : SpecialLinearNat}
    (h : ∀ i j, ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((B : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j) : A = B :=
  (ext_iff A B).mpr h

/-- Left multiplication in `Matrix.SpecialLinearNat` is cancellative. -/
instance instIsLeftCancelMul : IsLeftCancelMul SpecialLinearNat where
  mul_left_cancel _ _ _ h := Subtype.ext (mul_left_cancel (congrArg Subtype.val h))

/-- Right multiplication in `Matrix.SpecialLinearNat` is cancellative. -/
instance instIsRightCancelMul : IsRightCancelMul SpecialLinearNat where
  mul_right_cancel _ _ _ h := Subtype.ext (mul_right_cancel (congrArg Subtype.val h))

/-- Every entry of a matrix in `Matrix.SpecialLinearNat` is nonnegative. -/
theorem apply_nonneg (A : SpecialLinearNat) (i j : Fin 2) :
    0 ≤ ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j :=
  A.property i j

/-- Determinant of a matrix in `Matrix.SpecialLinearNat` viewed in `Matrix (Fin 2) (Fin 2) ℤ`. -/
@[grind =]
theorem det_coe (A : SpecialLinearNat) :
    (((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).det = 1 :=
  (A : SpecialLinearGroup (Fin 2) ℤ).det_coe

/-- The underlying $2 \times 2$ matrix of natural numbers for an element of
`Matrix.SpecialLinearNat`. -/
@[expose]
def toNatMatrix (A : SpecialLinearNat) : Matrix (Fin 2) (Fin 2) ℕ :=
  Matrix.of fun i j ↦ (((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j).toNat

/-- Definitional unfolding of `toNatMatrix`. -/
theorem toNatMatrix_def (A : SpecialLinearNat) :
    toNatMatrix A = Matrix.of fun i j ↦
      (((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j).toNat := rfl

/-- Entry formula for `toNatMatrix`. -/
theorem toNatMatrix_apply (A : SpecialLinearNat) (i j : Fin 2) :
    toNatMatrix A i j =
      (((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j).toNat := rfl

/-- Casting an entry of `toNatMatrix A` to `ℤ` recovers the integer matrix entry. -/
@[simp, grind =]
theorem intCast_toNatMatrix_apply (A : SpecialLinearNat) (i j : Fin 2) :
    (toNatMatrix A i j : ℤ) =
      ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j :=
  Int.toNat_of_nonneg (apply_nonneg A i j)

/-- Casting `toNatMatrix A` entrywise to `ℤ` recovers the underlying `ℤ`-matrix. -/
@[simp, grind =]
theorem map_intCast_toNatMatrix (A : SpecialLinearNat) :
    (toNatMatrix A).map (Nat.cast : ℕ → ℤ) =
      ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  exact intCast_toNatMatrix_apply A i j

/-- `toNatMatrix` sends `1` to the identity matrix over `ℕ`. -/
@[simp, grind =]
theorem toNatMatrix_one : toNatMatrix (1 : SpecialLinearNat) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toNatMatrix_apply]

/-- `toNatMatrix` preserves matrix multiplication. -/
@[simp, grind =]
theorem toNatMatrix_mul (A B : SpecialLinearNat) :
    toNatMatrix (A * B) = toNatMatrix A * toNatMatrix B := by
  ext i j; zify
  rw [intCast_toNatMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two, Submonoid.coe_mul,
    SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp [intCast_toNatMatrix_apply]

/-- `toNatMatrix` preserves powers. -/
@[simp, grind =]
theorem toNatMatrix_pow (A : SpecialLinearNat) (n : ℕ) :
    toNatMatrix (A ^ n) = toNatMatrix A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, toNatMatrix_mul, ih]

/-- `toNatMatrix` is injective on `Matrix.SpecialLinearNat`. -/
theorem toNatMatrix_injective : Function.Injective toNatMatrix := fun A B h ↦ by
  ext i j; rw [← intCast_toNatMatrix_apply A i j, ← intCast_toNatMatrix_apply B i j, h]

/-- Equality in `Matrix.SpecialLinearNat` is equivalent to equality of `toNatMatrix`. -/
@[simp, grind =]
theorem toNatMatrix_inj {A B : SpecialLinearNat} : toNatMatrix A = toNatMatrix B ↔ A = B :=
  toNatMatrix_injective.eq_iff

/-- Entrywise `ℕ`-extensionality for `Matrix.SpecialLinearNat`. -/
theorem ext_nat {A B : SpecialLinearNat} (h : ∀ i j, toNatMatrix A i j = toNatMatrix B i j) :
    A = B :=
  toNatMatrix_injective (Matrix.ext h)

/-- Natural-number determinant equation $a d = b c + 1$ for every matrix in
`Matrix.SpecialLinearNat`. -/
theorem det_nat_eq (A : SpecialLinearNat) :
    toNatMatrix A 0 0 * toNatMatrix A 1 1 = toNatMatrix A 0 1 * toNatMatrix A 1 0 + 1 := by
  have hdet := det_coe A; rw [Matrix.det_fin_two] at hdet
  zify; simp only [intCast_toNatMatrix_apply]; linarith

/-- Integer determinant equation $a d = b c + 1$ for every matrix in `Matrix.SpecialLinearNat`. -/
theorem det_int_eq (A : SpecialLinearNat) :
    ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 *
        ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
      ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 *
          ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 + 1 := by
  have hdet := det_coe A; rw [Matrix.det_fin_two] at hdet; linarith

/-- Neither row of a matrix in `Matrix.SpecialLinearNat` can vanish. -/
theorem row_nonzero (A : SpecialLinearNat) (i : Fin 2) :
    toNatMatrix A i 0 ≠ 0 ∨ toNatMatrix A i 1 ≠ 0 := by
  have hdet := det_nat_eq A
  by_contra h; simp only [not_or, not_ne_iff] at h
  rcases h with ⟨h0, h1⟩; fin_cases i <;> (dsimp at h0 h1; rw [h0, h1] at hdet; simp at hdet)

/-- Neither column of a matrix in `Matrix.SpecialLinearNat` can vanish. -/
theorem col_nonzero (A : SpecialLinearNat) (j : Fin 2) :
    toNatMatrix A 0 j ≠ 0 ∨ toNatMatrix A 1 j ≠ 0 := by
  have hdet := det_nat_eq A
  by_contra h; simp only [not_or, not_ne_iff] at h
  rcases h with ⟨h0, h1⟩; fin_cases j <;> (dsimp at h0 h1; rw [h0, h1] at hdet; simp at hdet)

/-- Construct an element of `Matrix.SpecialLinearNat` from four natural numbers $a, b, c, d$
satisfying $a d = b c + 1$. -/
@[expose]
def ofEntries (a b c d : ℕ) (h : a * d = b * c + 1) : SpecialLinearNat :=
  ⟨⟨Matrix.of ![![(a : ℤ), (b : ℤ)], ![(c : ℤ), (d : ℤ)]], by
    rw [Matrix.det_fin_two]
    have hz : (a : ℤ) * d = b * c + 1 := by exact_mod_cast h
    simp [hz]⟩,
   fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

/-- Definitional matrix of `ofEntries` over `ℤ`. -/
@[simp, grind =]
theorem coe_ofEntries (a b c d : ℕ) (h : a * d = b * c + 1) :
    ((ofEntries a b c d h : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(a : ℤ), (b : ℤ)], ![(c : ℤ), (d : ℤ)]] := rfl

/-- `toNatMatrix` of `ofEntries`. -/
@[simp, grind =]
theorem toNatMatrix_ofEntries (a b c d : ℕ) (h : a * d = b * c + 1) :
    toNatMatrix (ofEntries a b c d h) = Matrix.of ![![a, b], ![c, d]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [toNatMatrix_apply]

/-- Reconstructing `A` from its `toNatMatrix` entries yields `A`. -/
@[simp, grind =]
theorem ofEntries_toNatMatrix (A : SpecialLinearNat) :
    ofEntries (toNatMatrix A 0 0) (toNatMatrix A 0 1) (toNatMatrix A 1 0) (toNatMatrix A 1 1)
      (det_nat_eq A) = A := by
  apply ext_nat; intro i j; fin_cases i <;> fin_cases j <;> simp

/-- `ofEntries 1 0 0 1` equals the identity `1`. -/
@[simp, grind =]
theorem ofEntries_one (h : 1 * 1 = 0 * 0 + 1 := rfl) : ofEntries 1 0 0 1 h = 1 := by
  apply ext_nat; intro i j; fin_cases i <;> fin_cases j <;> simp

/-- Determinant preservation for $2 \times 2$ natural matrices satisfying $a d = b c + 1$. -/
theorem mul_det_nat_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (h₁ : a₁ * d₁ = b₁ * c₁ + 1) (h₂ : a₂ * d₂ = b₂ * c₂ + 1) :
    (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) =
      (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂) + 1 := by
  zify
  have hz₁ : (a₁ : ℤ) * d₁ = b₁ * c₁ + 1 := by exact_mod_cast h₁
  have hz₂ : (a₂ : ℤ) * d₂ = b₂ * c₂ + 1 := by exact_mod_cast h₂
  nlinarith

/-- Explicit `ofEntries` formula for multiplication in `Matrix.SpecialLinearNat`. -/
@[simp, grind =]
theorem ofEntries_mul (a₁ b₁ c₁ d₁ : ℕ) (h₁ : a₁ * d₁ = b₁ * c₁ + 1)
    (a₂ b₂ c₂ d₂ : ℕ) (h₂ : a₂ * d₂ = b₂ * c₂ + 1) :
    ofEntries a₁ b₁ c₁ d₁ h₁ * ofEntries a₂ b₂ c₂ d₂ h₂ =
      ofEntries (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) (mul_det_nat_eq h₁ h₂) := by
  apply ext_nat; intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end BasicAPI

section Generators

/-- The lower-triangular shear generator $S = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ of
`Matrix.SpecialLinearNat`. -/
@[expose]
def genS : SpecialLinearNat := ofEntries 1 0 1 1 rfl

/-- The upper-triangular shear generator $T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ of
`Matrix.SpecialLinearNat`. -/
@[expose]
def genT : SpecialLinearNat := ofEntries 1 1 0 1 rfl

/-- Definitional unfolding of `genS`. -/
theorem genS_def : genS = ofEntries 1 0 1 1 rfl := rfl

/-- Definitional unfolding of `genT`. -/
theorem genT_def : genT = ofEntries 1 1 0 1 rfl := rfl

/-- `toNatMatrix` of `genS`. -/
@[simp, grind =]
theorem toNatMatrix_genS : toNatMatrix genS = Matrix.of ![![1, 0], ![1, 1]] := by simp [genS_def]

/-- `toNatMatrix` of `genT`. -/
@[simp, grind =]
theorem toNatMatrix_genT : toNatMatrix genT = Matrix.of ![![1, 1], ![0, 1]] := by simp [genT_def]

/-- Underlying integer matrix of `genS`. -/
@[simp, grind =]
theorem coe_genS :
    ((genS : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(1 : ℤ), 0], ![1, 1]] := rfl

/-- Underlying integer matrix of `genT`. -/
@[simp, grind =]
theorem coe_genT :
    ((genT : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(1 : ℤ), 1], ![0, 1]] := rfl

/-- `genS` coincides in $M_2(\mathbb{Z})$ with `PaperLib.sternMatrixR ℤ`. -/
theorem coe_genS_eq_sternMatrixR :
    ((genS : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      PaperLib.sternMatrixR ℤ := rfl

/-- `genT` coincides in $M_2(\mathbb{Z})$ with `PaperLib.sternMatrixL ℤ`. -/
theorem coe_genT_eq_sternMatrixL :
    ((genT : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      PaperLib.sternMatrixL ℤ := rfl

/-- `genS` is distinct from `1`. -/
theorem genS_ne_one : genS ≠ 1 := fun h ↦ by
  simpa using congrArg (fun M : SpecialLinearNat ↦ toNatMatrix M 1 0) h

/-- `genT` is distinct from `1`. -/
theorem genT_ne_one : genT ≠ 1 := fun h ↦ by
  simpa using congrArg (fun M : SpecialLinearNat ↦ toNatMatrix M 0 1) h

/-- `genS` and `genT` are distinct. -/
theorem genS_ne_genT : genS ≠ genT := fun h ↦ by
  simpa using congrArg (fun M : SpecialLinearNat ↦ toNatMatrix M 0 1) h

/-- Explicit power formula $S^\alpha = \begin{pmatrix} 1 & 0 \\ \alpha & 1 \end{pmatrix}$ in
`Matrix.SpecialLinearNat`. -/
theorem genS_pow (α : ℕ) : genS ^ α = ofEntries 1 0 α 1 (by simp) := by
  apply ext; intro i j
  rw [SubmonoidClass.coe_pow, SpecialLinearGroup.coe_pow, coe_genS_eq_sternMatrixR,
    PaperLib.sternMatrixR_pow ℤ α, coe_ofEntries]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit power formula $T^\alpha = \begin{pmatrix} 1 & \alpha \\ 0 & 1 \end{pmatrix}$ in
`Matrix.SpecialLinearNat`. -/
theorem genT_pow (α : ℕ) : genT ^ α = ofEntries 1 α 0 1 (by simp) := by
  apply ext; intro i j
  rw [SubmonoidClass.coe_pow, SpecialLinearGroup.coe_pow, coe_genT_eq_sternMatrixL,
    PaperLib.sternMatrixL_pow ℤ α, coe_ofEntries]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `toNatMatrix` formula for `genS ^ α`. -/
theorem toNatMatrix_genS_pow (α : ℕ) :
    toNatMatrix (genS ^ α) = Matrix.of ![![1, 0], ![α, 1]] := by
  rw [genS_pow, toNatMatrix_ofEntries]

/-- Explicit `toNatMatrix` formula for `genT ^ α`. -/
theorem toNatMatrix_genT_pow (α : ℕ) :
    toNatMatrix (genT ^ α) = Matrix.of ![![1, α], ![0, 1]] := by
  rw [genT_pow, toNatMatrix_ofEntries]

end Generators

section Involution

/-- The outer monoid involution $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \mapsto
\begin{pmatrix} d & c \\ b & a \end{pmatrix}$ on `Matrix.SpecialLinearNat`, given on
$M_2(\mathbb{Z})$ by conjugation by $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
@[expose]
def comp : SpecialLinearNat →* SpecialLinearNat where
  toFun A := ofEntries (toNatMatrix A 1 1) (toNatMatrix A 1 0)
    (toNatMatrix A 0 1) (toNatMatrix A 0 0) (by have h := det_nat_eq A; linarith)
  map_one' := by apply ext_nat; intro i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    apply ext_nat; intro i j
    change toNatMatrix (ofEntries _ _ _ _ _) i j =
      toNatMatrix (ofEntries _ _ _ _ _ * ofEntries _ _ _ _ _) i j
    fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)

/-- `toNatMatrix` of `comp A`. -/
@[simp, grind =]
theorem toNatMatrix_comp (A : SpecialLinearNat) :
    toNatMatrix (comp A) =
      Matrix.of ![![toNatMatrix A 1 1, toNatMatrix A 1 0],
        ![toNatMatrix A 0 1, toNatMatrix A 0 0]] := by simp [comp]

/-- Action of `comp` on `ofEntries`. -/
@[simp, grind =]
theorem comp_ofEntries (a b c d : ℕ) (h : a * d = b * c + 1) :
    comp (ofEntries a b c d h) = ofEntries d c b a (by linarith) := by
  apply ext_nat; intro i j; fin_cases i <;> fin_cases j <;> simp

/-- `comp` acts on the underlying `ℤ`-matrix by conjugation by
$\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
theorem coe_comp_eq_conj (A : SpecialLinearNat) :
    ((comp A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![(0 : ℤ), 1], ![1, 0]] *
        ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        Matrix.of ![![(0 : ℤ), 1], ![1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [comp, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- `comp` is an involution: `comp (comp A) = A`. -/
@[simp, grind =]
theorem comp_comp (A : SpecialLinearNat) : comp (comp A) = A := by
  apply ext_nat; intro i j; fin_cases i <;> fin_cases j <;> simp

/-- `comp` maps `genS` to `genT`. -/
@[simp, grind =]
theorem comp_genS : comp genS = genT := by
  apply ext_nat; intro i j; fin_cases i <;> fin_cases j <;> simp

/-- `comp` maps `genT` to `genS`. -/
@[simp, grind =]
theorem comp_genT : comp genT = genS := by
  apply ext_nat; intro i j; fin_cases i <;> fin_cases j <;> simp

/-- Left multiplication by `genT` expressed via `genS` and `comp`. -/
theorem genT_mul_eq_comp_genS_comp (A : SpecialLinearNat) :
    genT * A = comp (genS * comp A) := by
  simp [map_mul]

/-- Left multiplication by `genS` expressed via `genT` and `comp`. -/
theorem genS_mul_eq_comp_genT_comp (A : SpecialLinearNat) :
    genS * A = comp (genT * comp A) := by
  simp [map_mul]

/-- `comp` as a multiplicative automorphism of `Matrix.SpecialLinearNat`. -/
@[expose]
def compAut : SpecialLinearNat ≃* SpecialLinearNat where
  toFun := comp
  invFun := comp
  left_inv := comp_comp
  right_inv := comp_comp
  map_mul' := map_mul comp

@[simp]
theorem compAut_apply (A : SpecialLinearNat) : compAut A = comp A := rfl

@[simp]
theorem compAut_symm : compAut.symm = compAut := rfl

end Involution

section FreeMonoidTheorem

/-- Left quotient $S^{-1} A$ in `Matrix.SpecialLinearNat` when row 0 is entrywise bounded by
row 1. -/
def divGenS (A : SpecialLinearNat)
    (h0 : toNatMatrix A 0 0 ≤ toNatMatrix A 1 0)
    (h1 : toNatMatrix A 0 1 ≤ toNatMatrix A 1 1) : SpecialLinearNat :=
  ofEntries (toNatMatrix A 0 0) (toNatMatrix A 0 1)
    (toNatMatrix A 1 0 - toNatMatrix A 0 0) (toNatMatrix A 1 1 - toNatMatrix A 0 1)
    (by
      have hdet := det_nat_eq A
      zify [h0, h1]
      have hz : (toNatMatrix A 0 0 : ℤ) * toNatMatrix A 1 1 =
          toNatMatrix A 0 1 * toNatMatrix A 1 0 + 1 := by exact_mod_cast hdet
      linarith)

/-- Left quotient $T^{-1} A$ in `Matrix.SpecialLinearNat` when row 1 is entrywise bounded by
row 0. -/
def divGenT (A : SpecialLinearNat)
    (h0 : toNatMatrix A 1 0 ≤ toNatMatrix A 0 0)
    (h1 : toNatMatrix A 1 1 ≤ toNatMatrix A 0 1) : SpecialLinearNat :=
  ofEntries (toNatMatrix A 0 0 - toNatMatrix A 1 0) (toNatMatrix A 0 1 - toNatMatrix A 1 1)
    (toNatMatrix A 1 0) (toNatMatrix A 1 1)
    (by
      have hdet := det_nat_eq A
      zify [h0, h1]
      have hz : (toNatMatrix A 0 0 : ℤ) * toNatMatrix A 1 1 =
          toNatMatrix A 0 1 * toNatMatrix A 1 0 + 1 := by exact_mod_cast hdet
      linarith)

private lemma genS_mul_divGenS (A : SpecialLinearNat)
    (h0 : toNatMatrix A 0 0 ≤ toNatMatrix A 1 0)
    (h1 : toNatMatrix A 0 1 ≤ toNatMatrix A 1 1) : genS * divGenS A h0 h1 = A := by
  apply ext_nat; intro i j
  fin_cases i <;> fin_cases j <;> simp [divGenS, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

private lemma genT_mul_divGenT (A : SpecialLinearNat)
    (h0 : toNatMatrix A 1 0 ≤ toNatMatrix A 0 0)
    (h1 : toNatMatrix A 1 1 ≤ toNatMatrix A 0 1) : genT * divGenT A h0 h1 = A := by
  apply ext_nat; intro i j
  fin_cases i <;> fin_cases j <;> simp [divGenT, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]

/-- `A` has `genS` as a left factor in `Matrix.SpecialLinearNat` if and only if its first row is
entrywise bounded by its second row. -/
theorem exists_genS_mul_iff (A : SpecialLinearNat) :
    (∃ B, A = genS * B) ↔
      toNatMatrix A 0 0 ≤ toNatMatrix A 1 0 ∧ toNatMatrix A 0 1 ≤ toNatMatrix A 1 1 := by
  constructor
  · rintro ⟨B, rfl⟩; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro ⟨h0, h1⟩; exact ⟨divGenS A h0 h1, (genS_mul_divGenS A h0 h1).symm⟩

/-- `A` has `genT` as a left factor in `Matrix.SpecialLinearNat` if and only if its second row is
entrywise bounded by its first row. -/
theorem exists_genT_mul_iff (A : SpecialLinearNat) :
    (∃ B, A = genT * B) ↔
      toNatMatrix A 1 0 ≤ toNatMatrix A 0 0 ∧ toNatMatrix A 1 1 ≤ toNatMatrix A 0 1 := by
  constructor
  · rintro ⟨B, rfl⟩; simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro ⟨h0, h1⟩; exact ⟨divGenT A h0 h1, (genT_mul_divGenT A h0 h1).symm⟩

/-- `comp A` has `genS` as a left factor if and only if `A` has `genT` as a left factor. -/
theorem exists_comp_genS_mul_iff (A : SpecialLinearNat) :
    (∃ B, comp A = genS * B) ↔ ∃ B, A = genT * B := by
  constructor
  · rintro ⟨B, hB⟩; exact ⟨comp B, by rw [genT_mul_eq_comp_genS_comp, comp_comp, ← hB, comp_comp]⟩
  · rintro ⟨B, rfl⟩; exact ⟨comp B, by simp [map_mul]⟩

/-- No element of `Matrix.SpecialLinearNat` can simultaneously have both `genS` and `genT` as
left factors. -/
theorem not_exists_genS_mul_and_genT_mul (A : SpecialLinearNat) :
    ¬ ((∃ B, A = genS * B) ∧ (∃ B, A = genT * B)) := by
  rw [exists_genS_mul_iff, exists_genT_mul_iff]
  rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
  have h00 : toNatMatrix A 0 0 = toNatMatrix A 1 0 := le_antisymm h0 h2
  have h01 : toNatMatrix A 0 1 = toNatMatrix A 1 1 := le_antisymm h1 h3
  have hdet := det_nat_eq A
  rw [h00, h01, mul_comm (toNatMatrix A 1 0) (toNatMatrix A 1 1)] at hdet
  omega

private lemma nat_mul_eq_one {a b : ℕ} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  cases a <;> cases b <;> constructor <;> nlinarith

/-- Left-factorization dichotomy (Nathanson): every non-identity matrix in
`Matrix.SpecialLinearNat` factors uniquely on the left through either `genS` or `genT`, and never
both. -/
theorem left_factor_uniqueness {A : SpecialLinearNat} (hA : A ≠ 1) :
    Xor (∃ B, A = genS * B) (∃ B, A = genT * B) := by
  have hdet := det_nat_eq A
  have hnot := not_exists_genS_mul_and_genT_mul A
  by_cases h0 : toNatMatrix A 0 0 ≤ toNatMatrix A 1 0
  · by_cases h1 : toNatMatrix A 0 1 ≤ toNatMatrix A 1 1
    · have hS : ∃ B, A = genS * B := (exists_genS_mul_iff A).mpr ⟨h0, h1⟩
      exact Or.inl ⟨hS, fun hT ↦ hnot ⟨hS, hT⟩⟩
    · exfalso
      have h1' : toNatMatrix A 1 1 + 1 ≤ toNatMatrix A 0 1 := by omega
      have hle := Nat.mul_le_mul_right (toNatMatrix A 1 1) h0
      have hge : toNatMatrix A 1 0 * (toNatMatrix A 1 1 + 1) ≤
          toNatMatrix A 0 1 * toNatMatrix A 1 0 := by
        rw [mul_comm (toNatMatrix A 0 1) (toNatMatrix A 1 0)]
        exact Nat.mul_le_mul_left _ h1'
      nlinarith
  · have h2 : toNatMatrix A 1 0 ≤ toNatMatrix A 0 0 := by omega
    by_cases h3 : toNatMatrix A 1 1 ≤ toNatMatrix A 0 1
    · have hT : ∃ B, A = genT * B := (exists_genT_mul_iff A).mpr ⟨h2, h3⟩
      exact Or.inr ⟨hT, fun hS ↦ hnot ⟨hS, hT⟩⟩
    · exfalso
      have h0' : toNatMatrix A 1 0 + 1 ≤ toNatMatrix A 0 0 := by omega
      have h3' : toNatMatrix A 0 1 + 1 ≤ toNatMatrix A 1 1 := by omega
      have hprod := Nat.mul_le_mul h0' h3'
      have hb0 : toNatMatrix A 0 1 = 0 := by nlinarith
      have hc0 : toNatMatrix A 1 0 = 0 := by nlinarith
      have had : toNatMatrix A 0 0 * toNatMatrix A 1 1 = 1 := by
        rw [hb0, hc0] at hdet; simpa using hdet
      obtain ⟨ha1, hd1⟩ := nat_mul_eq_one had
      apply hA; apply ext_nat; intro i j
      fin_cases i <;> fin_cases j <;> simp [ha1, hb0, hc0, hd1]

/-- Complementary form of `left_factor_uniqueness`: for `A ≠ 1`, exactly one of `A` and `comp A`
has `genS` as a left factor. -/
theorem left_factor_uniqueness_comp {A : SpecialLinearNat} (hA : A ≠ 1) :
    Xor (∃ B, A = genS * B) (∃ B, comp A = genS * B) := by
  simpa only [exists_comp_genS_mul_iff] using left_factor_uniqueness hA

/-- Left multiplication by `genS` never produces `1`. -/
theorem genS_mul_ne_one (B : SpecialLinearNat) : genS * B ≠ 1 := by
  intro h
  have h10 := congrArg (fun M : SpecialLinearNat ↦ toNatMatrix M 1 0) h
  have hcol := col_nonzero B 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h10; omega

/-- Left multiplication by `genT` never produces `1`. -/
theorem genT_mul_ne_one (B : SpecialLinearNat) : genT * B ≠ 1 := by
  intro h
  have h01 := congrArg (fun M : SpecialLinearNat ↦ toNatMatrix M 0 1) h
  have hcol := col_nonzero B 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01; omega

private lemma entrySum_divGenS_lt (A : SpecialLinearNat)
    (h0 : toNatMatrix A 0 0 ≤ toNatMatrix A 1 0)
    (h1 : toNatMatrix A 0 1 ≤ toNatMatrix A 1 1) :
    toNatMatrix (divGenS A h0 h1) 0 0 + toNatMatrix (divGenS A h0 h1) 0 1 +
        toNatMatrix (divGenS A h0 h1) 1 0 + toNatMatrix (divGenS A h0 h1) 1 1 <
      toNatMatrix A 0 0 + toNatMatrix A 0 1 + toNatMatrix A 1 0 + toNatMatrix A 1 1 := by
  have hrow := row_nonzero A 0
  simp only [divGenS, toNatMatrix_ofEntries, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  omega

private lemma entrySum_divGenT_lt (A : SpecialLinearNat)
    (h0 : toNatMatrix A 1 0 ≤ toNatMatrix A 0 0)
    (h1 : toNatMatrix A 1 1 ≤ toNatMatrix A 0 1) :
    toNatMatrix (divGenT A h0 h1) 0 0 + toNatMatrix (divGenT A h0 h1) 0 1 +
        toNatMatrix (divGenT A h0 h1) 1 0 + toNatMatrix (divGenT A h0 h1) 1 1 <
      toNatMatrix A 0 0 + toNatMatrix A 0 1 + toNatMatrix A 1 0 + toNatMatrix A 1 1 := by
  have hrow := row_nonzero A 1
  simp only [divGenT, toNatMatrix_ofEntries, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]
  omega

/-- Canonical factorization of an element of `Matrix.SpecialLinearNat` into a word in
`FreeMonoid Bool` over `false ↦ genS` and `true ↦ genT`. -/
private def toFreeMonoid (A : SpecialLinearNat) : FreeMonoid Bool :=
  if h1 : A = 1 then 1
  else if hS : toNatMatrix A 0 0 ≤ toNatMatrix A 1 0 ∧
      toNatMatrix A 0 1 ≤ toNatMatrix A 1 1 then
    FreeMonoid.of false * toFreeMonoid (divGenS A hS.1 hS.2)
  else
    have hT : toNatMatrix A 1 0 ≤ toNatMatrix A 0 0 ∧
        toNatMatrix A 1 1 ≤ toNatMatrix A 0 1 := by
      rcases left_factor_uniqueness h1 with ⟨hS', _⟩ | ⟨hT', _⟩
      · exact False.elim (hS ((exists_genS_mul_iff A).mp hS'))
      · exact (exists_genT_mul_iff A).mp hT'
    FreeMonoid.of true * toFreeMonoid (divGenT A hT.1 hT.2)
termination_by
  toNatMatrix A 0 0 + toNatMatrix A 0 1 + toNatMatrix A 1 0 + toNatMatrix A 1 1
decreasing_by
  · exact entrySum_divGenS_lt A hS.1 hS.2
  · exact entrySum_divGenT_lt A hT.1 hT.2

private lemma freeMonoidLift_toFreeMonoid_aux (n : ℕ) :
    ∀ A : SpecialLinearNat,
      toNatMatrix A 0 0 + toNatMatrix A 0 1 + toNatMatrix A 1 0 + toNatMatrix A 1 1 = n →
      FreeMonoid.lift (fun b : Bool ↦ if b then genT else genS) (toFreeMonoid A) = A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hn
    by_cases h1 : A = 1
    · simp [toFreeMonoid, h1]
    · by_cases hS : toNatMatrix A 0 0 ≤ toNatMatrix A 1 0 ∧
          toNatMatrix A 0 1 ≤ toNatMatrix A 1 1
      · rw [toFreeMonoid, dite_eq_right h1, dite_eq_left hS, map_mul]
        rw [ih _ (hn ▸ entrySum_divGenS_lt A hS.1 hS.2) _ rfl, FreeMonoid.lift_eval_of]
        simpa using genS_mul_divGenS A hS.1 hS.2
      · rw [toFreeMonoid, dite_eq_right h1, dite_eq_right hS, map_mul]
        have hT : toNatMatrix A 1 0 ≤ toNatMatrix A 0 0 ∧
            toNatMatrix A 1 1 ≤ toNatMatrix A 0 1 := by
          rcases left_factor_uniqueness h1 with ⟨hS', _⟩ | ⟨hT', _⟩
          · exact False.elim (hS ((exists_genS_mul_iff A).mp hS'))
          · exact (exists_genT_mul_iff A).mp hT'
        rw [ih _ (hn ▸ entrySum_divGenT_lt A hT.1 hT.2) _ rfl, FreeMonoid.lift_eval_of]
        simpa using genT_mul_divGenT A hT.1 hT.2

/-- Left inverse of `toFreeMonoid` under word evaluation. -/
private theorem freeMonoidLift_toFreeMonoid (A : SpecialLinearNat) :
    FreeMonoid.lift (fun b : Bool ↦ if b then genT else genS) (toFreeMonoid A) = A :=
  freeMonoidLift_toFreeMonoid_aux _ A rfl

/-- Right inverse of `toFreeMonoid` on `FreeMonoid Bool`. -/
private theorem toFreeMonoid_freeMonoidLift (w : FreeMonoid Bool) :
    toFreeMonoid (FreeMonoid.lift (fun b : Bool ↦ if b then genT else genS) w) = w := by
  induction w using FreeMonoid.inductionOn' with
  | one => rw [map_one, toFreeMonoid, dite_eq_left rfl]
  | of_mul b w ih =>
    let lift := FreeMonoid.lift (fun c : Bool ↦ if c then genT else genS)
    cases b
    · have hA : lift (FreeMonoid.of false * w) = genS * lift w := by simp [lift]
      change toFreeMonoid (lift (FreeMonoid.of false * w)) = FreeMonoid.of false * w
      have hne : genS * lift w ≠ 1 := genS_mul_ne_one _
      have hS := (exists_genS_mul_iff _).mp ⟨lift w, rfl⟩
      rw [hA, toFreeMonoid, dite_eq_right hne, dite_eq_left hS]
      have hdiv : ∀ h0 h1, divGenS (genS * lift w) h0 h1 = lift w :=
        fun h0 h1 ↦ mul_left_cancel (genS_mul_divGenS (genS * lift w) h0 h1)
      simp only [hdiv]
      exact congrArg (FreeMonoid.of false * ·) ih
    · have hA : lift (FreeMonoid.of true * w) = genT * lift w := by simp [lift]
      change toFreeMonoid (lift (FreeMonoid.of true * w)) = FreeMonoid.of true * w
      have hne : genT * lift w ≠ 1 := genT_mul_ne_one _
      have hnotS : ¬ (toNatMatrix (genT * lift w) 0 0 ≤ toNatMatrix (genT * lift w) 1 0 ∧
          toNatMatrix (genT * lift w) 0 1 ≤ toNatMatrix (genT * lift w) 1 1) := by
        intro hS
        exact not_exists_genS_mul_and_genT_mul (genT * lift w)
          ⟨(exists_genS_mul_iff _).mpr hS, ⟨lift w, rfl⟩⟩
      rw [hA, toFreeMonoid, dite_eq_right hne, dite_eq_right hnotS]
      have hdiv : ∀ h0 h1, divGenT (genT * lift w) h0 h1 = lift w :=
        fun h0 h1 ↦ mul_left_cancel (genT_mul_divGenT (genT * lift w) h0 h1)
      simp only [hdiv]
      exact congrArg (FreeMonoid.of true * ·) ih

/-- Nathanson's Free Monoid Theorem (Nathanson): `Matrix.SpecialLinearNat`
is canonically isomorphic to the free monoid on two generators `FreeMonoid Bool`, sending
`FreeMonoid.of false` to `genS` and `FreeMonoid.of true` to `genT`. -/
def freeMonoidEquiv : FreeMonoid Bool ≃* SpecialLinearNat where
  toFun := FreeMonoid.lift (fun b : Bool ↦ if b then genT else genS)
  invFun := toFreeMonoid
  left_inv := toFreeMonoid_freeMonoidLift
  right_inv := freeMonoidLift_toFreeMonoid
  map_mul' := (FreeMonoid.lift (fun b : Bool ↦ if b then genT else genS)).map_mul

@[simp, grind =]
theorem freeMonoidEquiv_of_false : freeMonoidEquiv (FreeMonoid.of false) = genS := by
  simp [freeMonoidEquiv]

@[simp, grind =]
theorem freeMonoidEquiv_of_true : freeMonoidEquiv (FreeMonoid.of true) = genT := by
  simp [freeMonoidEquiv]

@[simp, grind =]
theorem freeMonoidEquiv_symm_genS : freeMonoidEquiv.symm genS = FreeMonoid.of false := by
  rw [MulEquiv.symm_apply_eq, freeMonoidEquiv_of_false]

@[simp, grind =]
theorem freeMonoidEquiv_symm_genT : freeMonoidEquiv.symm genT = FreeMonoid.of true := by
  rw [MulEquiv.symm_apply_eq, freeMonoidEquiv_of_true]

@[simp, grind =]
theorem freeMonoidEquiv_symm_one : freeMonoidEquiv.symm 1 = 1 := map_one freeMonoidEquiv.symm

@[simp, grind =]
theorem freeMonoidEquiv_symm_genS_mul (A : SpecialLinearNat) :
    freeMonoidEquiv.symm (genS * A) = FreeMonoid.of false * freeMonoidEquiv.symm A := by simp

@[simp, grind =]
theorem freeMonoidEquiv_symm_genT_mul (A : SpecialLinearNat) :
    freeMonoidEquiv.symm (genT * A) = FreeMonoid.of true * freeMonoidEquiv.symm A := by simp

/-- The outer involution `comp` corresponds on `FreeMonoid Bool` to flipping every boolean
letter via `Bool.not`. -/
@[simp, grind =]
theorem comp_freeMonoidEquiv (w : FreeMonoid Bool) :
    comp (freeMonoidEquiv w) = freeMonoidEquiv (FreeMonoid.map Bool.not w) := by
  let f : FreeMonoid Bool →* SpecialLinearNat := comp.comp freeMonoidEquiv.toMonoidHom
  let g : FreeMonoid Bool →* SpecialLinearNat :=
    freeMonoidEquiv.toMonoidHom.comp (FreeMonoid.map Bool.not)
  suffices h : f = g from congrArg (fun φ ↦ φ w) h
  ext b; cases b <;> simp [f, g]

end FreeMonoidTheorem

section Interior

/-- A matrix in `Matrix.SpecialLinearNat` lies in the interior semigroup $SL_2(\mathbb{N})$ if
all four of its entries are strictly positive. -/
@[expose]
def IsInterior (A : SpecialLinearNat) : Prop :=
  ∀ i j, 0 < ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j

/-- Definitional equality for `IsInterior`. -/
theorem isInterior_def (A : SpecialLinearNat) :
    IsInterior A =
      (∀ i j, 0 < ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j) :=
  rfl

/-- Characterization of `IsInterior` by strict positivity of all entries. -/
@[grind =]
theorem isInterior_iff (A : SpecialLinearNat) :
    IsInterior A ↔
      ∀ i j, 0 < ((A : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j :=
  Iff.rfl

/-- Characterization of `IsInterior` in terms of `toNatMatrix`. -/
theorem isInterior_iff_toNatMatrix (A : SpecialLinearNat) :
    IsInterior A ↔ ∀ i j, 0 < toNatMatrix A i j := by
  rw [isInterior_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [← intCast_toNatMatrix_apply A i j]
  exact Nat.cast_pos

/-- A matrix in `Matrix.SpecialLinearNat` is interior if and only if it is neither a power of
`genS` nor a power of `genT`. -/
theorem isInterior_iff_ne_pow (A : SpecialLinearNat) :
    IsInterior A ↔ (∀ k : ℕ, A ≠ genS ^ k) ∧ (∀ k : ℕ, A ≠ genT ^ k) := by
  rw [isInterior_iff_toNatMatrix]
  constructor
  · intro hpos
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have h01 := congrArg (fun M : SpecialLinearNat ↦ toNatMatrix M 0 1) hk
      rw [toNatMatrix_genS_pow] at h01
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h01
      have := hpos 0 1; omega
    · have h10 := congrArg (fun M : SpecialLinearNat ↦ toNatMatrix M 1 0) hk
      rw [toNatMatrix_genT_pow] at h10
      simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Fin.isValue] at h10
      have := hpos 1 0; omega
  · rintro ⟨hS, hT⟩ i j
    have hdet := det_nat_eq A
    by_contra hle
    have hzero : toNatMatrix A i j = 0 := by omega
    fin_cases i <;> fin_cases j <;> dsimp at hzero
    · rw [hzero, zero_mul] at hdet; omega
    · rw [hzero, zero_mul, zero_add] at hdet
      obtain ⟨ha1, hd1⟩ := nat_mul_eq_one hdet
      apply hS (toNatMatrix A 1 0); apply ext_nat; intro r s
      rw [toNatMatrix_genS_pow]; fin_cases r <;> fin_cases s <;> simp [ha1, hzero, hd1]
    · rw [hzero, mul_zero, zero_add] at hdet
      obtain ⟨ha1, hd1⟩ := nat_mul_eq_one hdet
      apply hT (toNatMatrix A 0 1); apply ext_nat; intro r s
      rw [toNatMatrix_genT_pow]; fin_cases r <;> fin_cases s <;> simp [ha1, hzero, hd1]
    · rw [hzero, mul_zero] at hdet; omega

/-- The product `genS * genT` lies in the interior semigroup. -/
theorem isInterior_genS_mul_genT : IsInterior (genS * genT) := by
  rw [isInterior_iff_toNatMatrix]
  intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The product `genT * genS` lies in the interior semigroup. -/
theorem isInterior_genT_mul_genS : IsInterior (genT * genS) := by
  rw [isInterior_iff_toNatMatrix]
  intro i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Left multiplication by any `B : SpecialLinearNat` preserves `IsInterior`. -/
theorem IsInterior.mul_left {A : SpecialLinearNat} (hA : IsInterior A) (B : SpecialLinearNat) :
    IsInterior (B * A) := by
  rw [isInterior_iff_toNatMatrix] at hA ⊢
  intro i j
  have hrow := row_nonzero B i
  rw [toNatMatrix_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rcases hrow with h0 | h1
  · exact Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero h0) (hA 0 j)) _
  · exact Nat.add_pos_right _ (Nat.mul_pos (Nat.pos_of_ne_zero h1) (hA 1 j))

/-- Right multiplication by any `B : SpecialLinearNat` preserves `IsInterior`. -/
theorem IsInterior.mul_right {A : SpecialLinearNat} (hA : IsInterior A) (B : SpecialLinearNat) :
    IsInterior (A * B) := by
  rw [isInterior_iff_toNatMatrix] at hA ⊢
  intro i j
  have hcol := col_nonzero B j
  rw [toNatMatrix_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rcases hcol with h0 | h1
  · exact Nat.add_pos_left (Nat.mul_pos (hA i 0) (Nat.pos_of_ne_zero h0)) _
  · exact Nat.add_pos_right _ (Nat.mul_pos (hA i 1) (Nat.pos_of_ne_zero h1))

/-- The involution `comp` preserves `IsInterior`. -/
@[grind =]
theorem isInterior_comp_iff (A : SpecialLinearNat) : IsInterior (comp A) ↔ IsInterior A := by
  simp only [isInterior_iff_toNatMatrix, toNatMatrix_comp]
  constructor <;> intro h i j <;> fin_cases i <;> fin_cases j <;>
    first | exact h 1 1 | exact h 1 0 | exact h 0 1 | exact h 0 0

end Interior

section TreeEnumeration

/-- Decode a positive natural number `1 ≤ k` into the `FreeMonoid Bool` path from the root `1`
of the breadth-first binary tree (`2 * m ↦ false`, `2 * m + 1 ↦ true`). -/
private def posNatToFreeMonoid : {k : ℕ // 1 ≤ k} → FreeMonoid Bool
  | ⟨k, hk⟩ =>
    if hk1 : k = 1 then 1
    else if k % 2 = 0 then FreeMonoid.of false * posNatToFreeMonoid ⟨k / 2, by omega⟩
    else FreeMonoid.of true * posNatToFreeMonoid ⟨k / 2, by omega⟩
termination_by k => k.val
decreasing_by all_goals omega

/-- Encode a `List Bool` path into its breadth-first positive natural index (`[] ↦ 1`,
`false :: ws ↦ 2 * idx(ws)`, `true :: ws ↦ 2 * idx(ws) + 1`). -/
private def listBoolToPosNat : List Bool → {k : ℕ // 1 ≤ k}
  | [] => ⟨1, le_rfl⟩
  | false :: ws =>
    let m := listBoolToPosNat ws
    ⟨2 * m.val, by have := m.property; omega⟩
  | true :: ws =>
    let m := listBoolToPosNat ws
    ⟨2 * m.val + 1, by have := m.property; omega⟩

/-- Left inverse of `posNatToFreeMonoid` via `listBoolToPosNat`. -/
private theorem listBoolToPosNat_posNatToFreeMonoid_aux (n : ℕ) :
    ∀ k : {k : ℕ // 1 ≤ k}, k.val = n →
      listBoolToPosNat (posNatToFreeMonoid k).toList = k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro ⟨k, hk⟩ hk_eq; dsimp at hk_eq; subst hk_eq
    by_cases hk1 : k = 1
    · subst hk1; rw [posNatToFreeMonoid, dite_eq_left rfl]; rfl
    · by_cases hmod : k % 2 = 0
      · rw [posNatToFreeMonoid, dite_eq_right hk1, ite_eq_left hmod]
        have hrec := ih (k / 2) (by omega) ⟨k / 2, by omega⟩ rfl
        ext; simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
          listBoolToPosNat]; rw [hrec]; dsimp; omega
      · rw [posNatToFreeMonoid, dite_eq_right hk1, ite_eq_right hmod]
        have hrec := ih (k / 2) (by omega) ⟨k / 2, by omega⟩ rfl
        ext; simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
          listBoolToPosNat]; rw [hrec]; dsimp; omega

/-- Right inverse of `posNatToFreeMonoid` on `List Bool`. -/
private theorem posNatToFreeMonoid_listBoolToPosNat (l : List Bool) :
    posNatToFreeMonoid (listBoolToPosNat l) = FreeMonoid.ofList l := by
  induction l with
  | nil => rw [listBoolToPosNat, posNatToFreeMonoid, dite_eq_left rfl, FreeMonoid.ofList_nil]
  | cons b l ih =>
    set m := listBoolToPosNat l
    have hm : 1 ≤ m.val := m.property
    cases b
    · have hne : 2 * m.val ≠ 1 := by omega
      have hmod : (2 * m.val) % 2 = 0 := by omega
      change posNatToFreeMonoid ⟨2 * m.val, _⟩ = FreeMonoid.of false * FreeMonoid.ofList l
      rw [posNatToFreeMonoid, dite_eq_right hne, ite_eq_left hmod]
      have hsub : (⟨(2 * m.val) / 2, by omega⟩ : {k : ℕ // 1 ≤ k}) = m :=
        Subtype.ext (by dsimp; omega)
      rw [hsub, ih]
    · have hne : 2 * m.val + 1 ≠ 1 := by omega
      have hmod : (2 * m.val + 1) % 2 ≠ 0 := by omega
      change posNatToFreeMonoid ⟨2 * m.val + 1, _⟩ = FreeMonoid.of true * FreeMonoid.ofList l
      rw [posNatToFreeMonoid, dite_eq_right hne, ite_eq_right hmod]
      have hsub : (⟨(2 * m.val + 1) / 2, by omega⟩ : {k : ℕ // 1 ≤ k}) = m :=
        Subtype.ext (by dsimp; omega)
      rw [hsub, ih]

/-- Breadth-first binary tree enumeration of `Matrix.SpecialLinearNat` indexed by positive natural
numbers `1 ≤ k`, satisfying `treeEnum 1 = 1`, `treeEnum (2 * k) = genS * treeEnum k`, and
`treeEnum (2 * k + 1) = genT * treeEnum k`. -/
def treeEnum : {k : ℕ // 1 ≤ k} ≃ SpecialLinearNat where
  toFun k := freeMonoidEquiv (posNatToFreeMonoid k)
  invFun A := listBoolToPosNat (freeMonoidEquiv.symm A).toList
  left_inv k := by
    dsimp only; rw [MulEquiv.symm_apply_apply]
    exact listBoolToPosNat_posNatToFreeMonoid_aux k.val k rfl
  right_inv A := by
    dsimp only
    rw [posNatToFreeMonoid_listBoolToPosNat, FreeMonoid.ofList_toList, MulEquiv.apply_symm_apply]

/-- Value of `treeEnum` at the root `1`. -/
@[simp, grind =]
theorem treeEnum_one : treeEnum (1 : ℕ+) = 1 := by
  change freeMonoidEquiv (posNatToFreeMonoid ⟨1, le_rfl⟩) = 1
  rw [posNatToFreeMonoid, dite_eq_left rfl, map_one]

/-- Left-child recursion of `treeEnum`: `treeEnum (2 * k) = genS * treeEnum k`. -/
@[simp, grind =]
theorem treeEnum_two_mul {k : ℕ} (h : 1 ≤ 2 * k) :
    treeEnum ⟨2 * k, h⟩ = genS * treeEnum ⟨k, by omega⟩ := by
  have hne : 2 * k ≠ 1 := by omega
  have hmod : (2 * k) % 2 = 0 := by omega
  change freeMonoidEquiv (posNatToFreeMonoid ⟨2 * k, h⟩) =
    genS * freeMonoidEquiv (posNatToFreeMonoid ⟨k, by omega⟩)
  rw [posNatToFreeMonoid, dite_eq_right hne, ite_eq_left hmod]
  have hsub : (⟨(2 * k) / 2, by omega⟩ : {m : ℕ // 1 ≤ m}) = ⟨k, by omega⟩ :=
    Subtype.ext (by dsimp; omega)
  rw [hsub, map_mul, freeMonoidEquiv_of_false]

/-- Right-child recursion of `treeEnum`: `treeEnum (2 * k + 1) = genT * treeEnum k`. -/
@[simp, grind =]
theorem treeEnum_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) (h : 1 ≤ 2 * k + 1 := by omega) :
    treeEnum ⟨2 * k + 1, h⟩ = genT * treeEnum ⟨k, hk⟩ := by
  have hne : 2 * k + 1 ≠ 1 := by omega
  have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
  change freeMonoidEquiv (posNatToFreeMonoid ⟨2 * k + 1, h⟩) =
    genT * freeMonoidEquiv (posNatToFreeMonoid ⟨k, hk⟩)
  rw [posNatToFreeMonoid, dite_eq_right hne, ite_eq_right hmod]
  have hsub : (⟨(2 * k + 1) / 2, by omega⟩ : {m : ℕ // 1 ≤ m}) = ⟨k, hk⟩ :=
    Subtype.ext (by dsimp; omega)
  rw [hsub, map_mul, freeMonoidEquiv_of_true]

/-- `treeEnum` at index `2` evaluates to `genS`. -/
@[simp, grind =]
theorem treeEnum_two : treeEnum (2 : ℕ+) = genS := by
  have hsub : ((2 : ℕ+) : {k : ℕ // 1 ≤ k}) = ⟨2 * 1, by omega⟩ := Subtype.ext rfl
  rw [hsub, treeEnum_two_mul]
  change genS * treeEnum (1 : ℕ+) = genS
  rw [treeEnum_one, mul_one]

/-- `treeEnum` at index `3` evaluates to `genT`. -/
@[simp, grind =]
theorem treeEnum_three : treeEnum (3 : ℕ+) = genT := by
  have hsub : ((3 : ℕ+) : {k : ℕ // 1 ≤ k}) = ⟨2 * 1 + 1, by omega⟩ := Subtype.ext rfl
  rw [hsub, treeEnum_two_mul_add_one le_rfl]
  change genT * treeEnum (1 : ℕ+) = genT
  rw [treeEnum_one, mul_one]

/-- Value of `treeEnum` at `⟨1, h⟩`. -/
theorem treeEnum_mk_one (h : 1 ≤ 1 := le_rfl) : treeEnum ⟨1, h⟩ = 1 := treeEnum_one

/-- Left spine of the binary tree: `treeEnum (2 ^ n) = genS ^ n`. -/
theorem treeEnum_two_pow (n : ℕ) (h : 1 ≤ 2 ^ n := Nat.one_le_two_pow) :
    treeEnum ⟨2 ^ n, h⟩ = genS ^ n := by
  induction n with
  | zero =>
    have hsub : (⟨2 ^ 0, h⟩ : {k : ℕ // 1 ≤ k}) = ⟨1, le_rfl⟩ := Subtype.ext rfl
    rw [hsub, treeEnum_mk_one, pow_zero]
  | succ n ih =>
    have hsub : (⟨2 ^ (n + 1), h⟩ : {k : ℕ // 1 ≤ k}) = ⟨2 * 2 ^ n, by omega⟩ :=
      Subtype.ext (by dsimp; rw [pow_succ'])
    rw [hsub, treeEnum_two_mul, ih Nat.one_le_two_pow, ← pow_succ']

/-- Right spine of the binary tree: `treeEnum (2 ^ (n + 1) - 1) = genT ^ n`. -/
theorem treeEnum_two_pow_succ_sub_one (n : ℕ)
    (h : 1 ≤ 2 ^ (n + 1) - 1 := by have := @Nat.one_le_two_pow n; rw [pow_succ']; omega) :
    treeEnum ⟨2 ^ (n + 1) - 1, h⟩ = genT ^ n := by
  induction n with
  | zero =>
    have hsub : (⟨2 ^ (0 + 1) - 1, h⟩ : {k : ℕ // 1 ≤ k}) = ⟨1, le_rfl⟩ := Subtype.ext rfl
    rw [hsub, treeEnum_mk_one, pow_zero]
  | succ n ih =>
    have hprev : 1 ≤ 2 ^ (n + 1) - 1 := by have := @Nat.one_le_two_pow n; rw [pow_succ']; omega
    have hsub : (⟨2 ^ (n + 2) - 1, h⟩ : {k : ℕ // 1 ≤ k}) =
        ⟨2 * (2 ^ (n + 1) - 1) + 1, by omega⟩ :=
      Subtype.ext (by dsimp; rw [pow_succ']; omega)
    rw [hsub, treeEnum_two_mul_add_one hprev, ih hprev, ← pow_succ']

/-- Inverse of `treeEnum` at `1`. -/
@[simp, grind =]
theorem treeEnum_symm_one : treeEnum.symm 1 = ⟨1, le_rfl⟩ := by
  rw [Equiv.symm_apply_eq, treeEnum_mk_one]

/-- Inverse of `treeEnum` on left multiplication by `genS`. -/
@[simp, grind =]
theorem treeEnum_symm_genS_mul (A : SpecialLinearNat) :
    treeEnum.symm (genS * A) =
      ⟨2 * (treeEnum.symm A).val, by have := (treeEnum.symm A).property; omega⟩ := by
  rw [Equiv.symm_apply_eq, treeEnum_two_mul]; simp

/-- Inverse of `treeEnum` on left multiplication by `genT`. -/
@[simp, grind =]
theorem treeEnum_symm_genT_mul (A : SpecialLinearNat) :
    treeEnum.symm (genT * A) =
      ⟨2 * (treeEnum.symm A).val + 1, by have := (treeEnum.symm A).property; omega⟩ := by
  rw [Equiv.symm_apply_eq, treeEnum_two_mul_add_one (treeEnum.symm A).property
    (by have := (treeEnum.symm A).property; omega)]; simp

end TreeEnumeration

end SpecialLinearNat

end PaperLib.Matrix
