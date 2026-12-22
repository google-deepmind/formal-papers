module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Matrix Pencils, Biorthogonal Pole-Residue Expansions, and Pencil Stability

This module develops the algebraic, analytic, and stability theory of descriptor matrix pencils
`(E, A)` and affine matrix pencils `(A₁, A₂)`, their rational transfer functions, biorthogonal
diagonalizations, pole-residue expansions, complex derivatives, and Hurwitz/Schur/Co-Schur
stability classes:

1. **Descriptor and affine pencil transfer functions**: `Matrix.pencilTransfer E A B C s`
   (`C * (s • E - A)⁻¹ * B`) and `Matrix.affinePencilTransfer A₁ A₂ B C p`
   (`C * (A₁ + p • A₂)⁻¹ * B`) over arbitrary commutative rings, with `_def`, `@[simp, grind =]`,
   zero-input/output, `conjTranspose`, `transpose`, and real-to-complex lifting
   (`map Complex.ofReal`) lemmas.
2. **Biorthogonal diagonalization and pole-residue expansion**: unified over `[CommRing 𝕜]` and
   `[StarRing 𝕜]` (so `Sᴴ = Sᵀ` over `ℝ` and conjugate transpose over `ℂ`):
   * `Matrix.IsBiorthogonalPencil E A S T Λ` (`Sᴴ * E * T = 1 ∧ Sᴴ * A * T = diagonal Λ`) and
     `Matrix.IsBiorthogonalAffinePencil A₁ A₂ S T Λ`
     (`Sᴴ * A₂ * T = 1 ∧ Sᴴ * A₁ * T = diagonal (fun k ↦ -Λ k)`).
   * Invertibility of `E, S, T`, congruence factorization
     `Sᴴ * (s • E - A) * T = diagonal (fun k ↦ s - Λ k)`, and the unit criterion
     `Matrix.isUnit_pencil_iff_forall_ne`: `IsUnit (s • E - A) ↔ ∀ k, s ≠ Λ k`.
   * Exact rank-one pole-residue expansion `Matrix.pencilTransfer_eq_sum_vecMulVec`
     (and its `star ∘ (Bᴴ * S).col k` form, plus the affine pencil variant).
   * Complex differentiability `Matrix.hasDerivAt_pencilTransfer` and the pole-residue derivative
     formula `Matrix.deriv_pencilTransfer_eq_sum_vecMulVec`.
   * Existence of a biorthogonal diagonalization `Matrix.exists_isBiorthogonalPencil_of_injective`
     whenever `IsUnit E` and `T` has nonzero columns satisfying
     `A *ᵥ T.col k = Λ k • (E *ᵥ T.col k)` for pairwise distinct `Λ k`.
3. **Stability predicates, openness, and uniform Frobenius norm bounds**:
   * `Matrix.IsHurwitzPencil E A` (`IsUnit E ∧ ∀ s : ℂ, 0 ≤ s.re → IsUnit (s • E - A)`),
     `Matrix.IsSchurPencil E A` (`IsUnit E ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → IsUnit (z • E - A)`), and
     `Matrix.IsCoSchurPencil E A` (`IsUnit E ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (z • E - A)`), plus
     real-matrix lifted criteria via `Matrix.map Complex.ofReal`.
   * Spectral characterizations under `IsBiorthogonalPencil E A S T Λ`:
     `isHurwitzPencil_iff_re_neg`, `isSchurPencil_iff_norm_lt_one`, and
     `isCoSchurPencil_iff_one_lt_norm`.
   * Openness in `Matrix n n ℂ × Matrix n n ℂ`: `Matrix.isOpen_isHurwitzPencil`,
     `Matrix.isOpen_isSchurPencil`, and `Matrix.isOpen_isCoSchurPencil`.
   * Uniform Frobenius norm bounds (`open scoped Matrix.Norms.Frobenius`):
     `IsHurwitzPencil.exists_norm_inv_le`, `IsHurwitzPencil.exists_norm_smul_inv_le`,
     `IsSchurPencil.exists_norm_inv_le`, and `IsCoSchurPencil.exists_norm_inv_le`.
4. **Non-vacuity witnesses**: explicit `Fin 2` positive and negative witnesses for
   biorthogonal pole-residue expansion and all three stability classes.

## Main declarations

* `Matrix.pencilTransfer`, `Matrix.affinePencilTransfer`: transfer functions of descriptor and
  affine matrix pencils.
* `Matrix.IsBiorthogonalPencil`, `Matrix.IsBiorthogonalAffinePencil`: biorthogonal diagonalization
  predicates for `(E, A)` and `(A₁, A₂)`.
* `Matrix.isUnit_pencil_iff_forall_ne`, `Matrix.isUnit_affinePencil_iff_forall_ne`: invertibility
  criteria in terms of the generalized eigenvalues `Λ`.
* `Matrix.pencilTransfer_eq_sum_vecMulVec`, `Matrix.pencilTransfer_eq_sum_vecMulVec_conjTranspose`,
  `Matrix.affinePencilTransfer_eq_sum_vecMulVec`: rank-one pole-residue expansions.
* `Matrix.hasDerivAt_pencilTransfer`, `Matrix.deriv_pencilTransfer_eq_sum_vecMulVec`: complex
  transfer derivative and its pole-residue formula.
* `Matrix.exists_isBiorthogonalPencil_of_injective`: existence of a biorthogonal left factor `S`
  from distinct generalized eigenvalues and nonzero generalized eigenvectors.
* `Matrix.IsHurwitzPencil`, `Matrix.IsSchurPencil`, `Matrix.IsCoSchurPencil`: stability
  predicates for complex matrix pencils.
* `Matrix.isHurwitzPencil_iff_re_neg`, `Matrix.isSchurPencil_iff_norm_lt_one`,
  `Matrix.isCoSchurPencil_iff_one_lt_norm`: spectral stability criteria.
* `Matrix.isOpen_isHurwitzPencil`, `Matrix.isOpen_isSchurPencil`,
  `Matrix.isOpen_isCoSchurPencil`: openness of stable pencil pairs.
* `Matrix.IsHurwitzPencil.exists_norm_inv_le`, `Matrix.IsHurwitzPencil.exists_norm_smul_inv_le`,
  `Matrix.IsSchurPencil.exists_norm_inv_le`, `Matrix.IsCoSchurPencil.exists_norm_inv_le`:
  uniform Frobenius-norm resolvent bounds.
* `Matrix.exists_pencil_fin2_witnesses`: concrete `Fin 2` positive and negative witnesses.

## References

* Xiaodong Cheng, Tudor C. Ionescu, *Time-Domain Moment Matching for Second-Order Systems
  [Extended Version]*, arXiv:2305.01254 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Descriptor and Affine Matrix Pencil Transfer Functions -/

section TransferDefs

variable {n nIn nOut 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜]

/-- Transfer function `H(s) = C * (s • E - A)⁻¹ * B` of a descriptor matrix pencil `(E, A)` with
input matrix `B` and output matrix `C`. -/
noncomputable def pencilTransfer (E A : Matrix n n 𝕜) (B : Matrix n nIn 𝕜)
    (C : Matrix nOut n 𝕜) (s : 𝕜) : Matrix nOut nIn 𝕜 :=
  C * (s • E - A)⁻¹ * B

/-- Definitional equation for `Matrix.pencilTransfer`. -/
theorem pencilTransfer_def (E A : Matrix n n 𝕜) (B : Matrix n nIn 𝕜)
    (C : Matrix nOut n 𝕜) (s : 𝕜) :
    pencilTransfer E A B C s = C * (s • E - A)⁻¹ * B :=
  rfl

/-- Entrywise formula for `Matrix.pencilTransfer`. -/
@[simp, grind =]
theorem pencilTransfer_apply (E A : Matrix n n 𝕜) (B : Matrix n nIn 𝕜)
    (C : Matrix nOut n 𝕜) (s : 𝕜) (i : nOut) (j : nIn) :
    pencilTransfer E A B C s i j = (C * (s • E - A)⁻¹ * B) i j :=
  rfl

@[simp, grind =]
theorem pencilTransfer_zero_B (E A : Matrix n n 𝕜) (C : Matrix nOut n 𝕜) (s : 𝕜) :
    pencilTransfer E A (0 : Matrix n nIn 𝕜) C s = 0 := by
  simp [pencilTransfer]

@[simp, grind =]
theorem pencilTransfer_zero_C (E A : Matrix n n 𝕜) (B : Matrix n nIn 𝕜) (s : 𝕜) :
    pencilTransfer E A B (0 : Matrix nOut n 𝕜) s = 0 := by
  simp [pencilTransfer]

/-- Conjugate transpose of `pencilTransfer E A B C s`. -/
theorem conjTranspose_pencilTransfer [StarRing 𝕜]
    (E A : Matrix n n 𝕜) (B : Matrix n nIn 𝕜) (C : Matrix nOut n 𝕜) (s : 𝕜) :
    (pencilTransfer E A B C s)ᴴ = pencilTransfer Eᴴ Aᴴ Cᴴ Bᴴ (star s) := by
  simp only [pencilTransfer, conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_sub,
    conjTranspose_smul, Matrix.mul_assoc]

/-- Transpose of `pencilTransfer E A B C s`. -/
theorem transpose_pencilTransfer
    (E A : Matrix n n 𝕜) (B : Matrix n nIn 𝕜) (C : Matrix nOut n 𝕜) (s : 𝕜) :
    (pencilTransfer E A B C s)ᵀ = pencilTransfer Eᵀ Aᵀ Cᵀ Bᵀ s := by
  simp only [pencilTransfer, transpose_mul, transpose_nonsing_inv, transpose_sub, transpose_smul,
    Matrix.mul_assoc]

/-- Transfer function `Y(p) = C * (A₁ + p • A₂)⁻¹ * B` of an affine matrix pencil `(A₁, A₂)`
with input matrix `B` and output matrix `C`. -/
noncomputable def affinePencilTransfer (A₁ A₂ : Matrix n n 𝕜) (B : Matrix n nIn 𝕜)
    (C : Matrix nOut n 𝕜) (p : 𝕜) : Matrix nOut nIn 𝕜 :=
  C * (A₁ + p • A₂)⁻¹ * B

/-- Definitional equation for `Matrix.affinePencilTransfer`. -/
theorem affinePencilTransfer_def (A₁ A₂ : Matrix n n 𝕜) (B : Matrix n nIn 𝕜)
    (C : Matrix nOut n 𝕜) (p : 𝕜) :
    affinePencilTransfer A₁ A₂ B C p = C * (A₁ + p • A₂)⁻¹ * B :=
  rfl

/-- Entrywise formula for `Matrix.affinePencilTransfer`. -/
@[simp, grind =]
theorem affinePencilTransfer_apply (A₁ A₂ : Matrix n n 𝕜) (B : Matrix n nIn 𝕜)
    (C : Matrix nOut n 𝕜) (p : 𝕜) (i : nOut) (j : nIn) :
    affinePencilTransfer A₁ A₂ B C p i j = (C * (A₁ + p • A₂)⁻¹ * B) i j :=
  rfl

@[simp, grind =]
theorem affinePencilTransfer_zero_B (A₁ A₂ : Matrix n n 𝕜) (C : Matrix nOut n 𝕜) (p : 𝕜) :
    affinePencilTransfer A₁ A₂ (0 : Matrix n nIn 𝕜) C p = 0 := by
  simp [affinePencilTransfer]

@[simp, grind =]
theorem affinePencilTransfer_zero_C (A₁ A₂ : Matrix n n 𝕜) (B : Matrix n nIn 𝕜) (p : 𝕜) :
    affinePencilTransfer A₁ A₂ B (0 : Matrix nOut n 𝕜) p = 0 := by
  simp [affinePencilTransfer]

/-- Relation between `affinePencilTransfer` and `pencilTransfer`:
`C * (A₁ + p • A₂)⁻¹ * B = C * (p • A₂ - (-A₁))⁻¹ * B`. -/
theorem affinePencilTransfer_eq_pencilTransfer (A₁ A₂ : Matrix n n 𝕜) (B : Matrix n nIn 𝕜)
    (C : Matrix nOut n 𝕜) (p : 𝕜) :
    affinePencilTransfer A₁ A₂ B C p = pencilTransfer A₂ (-A₁) B C p := by
  simp [affinePencilTransfer, pencilTransfer, sub_neg_eq_add, add_comm]

end TransferDefs

section TransferLifting

variable {n nIn nOut : Type*} [Fintype n] [DecidableEq n]

private lemma map_mul_hom {p q r : Type*} [Fintype q] {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (A : Matrix p q K) (B : Matrix q r K) :
    (A * B).map f = A.map f * B.map f := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma map_nonsing_inv_of_fieldHom {p : Type*} [Fintype p] [DecidableEq p]
    {K L : Type*} [Field K] [Field L] (f : K →+* L) (M : Matrix p p K) :
    M⁻¹.map f = (M.map f)⁻¹ := by
  by_cases hM : IsUnit M.det
  · refine (Matrix.inv_eq_right_inv ?_).symm
    calc
      M.map f * M⁻¹.map f = (M * M⁻¹).map f := (map_mul_hom f M M⁻¹).symm
      _ = (1 : Matrix p p K).map f := by rw [Matrix.mul_nonsing_inv M hM]
      _ = 1 := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · have hM' : ¬ IsUnit (M.map f).det := by
      have hdet : (M.map f).det = f M.det := (RingHom.map_det f M).symm
      rw [hdet]
      intro hu
      exact hM (isUnit_iff_ne_zero.2 fun hz ↦ (isUnit_iff_ne_zero.1 hu) (by rw [hz, map_zero]))
    rw [nonsing_inv_apply_not_isUnit _ hM, nonsing_inv_apply_not_isUnit _ hM']
    ext i j
    simp

/-- Real-to-complex lifting of `Matrix.pencilTransfer`. -/
theorem map_ofReal_pencilTransfer (E A : Matrix n n ℝ) (B : Matrix n nIn ℝ)
    (C : Matrix nOut n ℝ) (s : ℝ) :
    (pencilTransfer E A B C s).map Complex.ofReal =
      pencilTransfer (E.map Complex.ofReal) (A.map Complex.ofReal)
        (B.map Complex.ofReal) (C.map Complex.ofReal) (s : ℂ) := by
  have h1 : (C * (s • E - A)⁻¹ * B).map Complex.ofRealHom =
      C.map Complex.ofRealHom * ((s • E - A).map Complex.ofRealHom)⁻¹ *
        B.map Complex.ofRealHom := by
    rw [map_mul_hom Complex.ofRealHom, map_mul_hom Complex.ofRealHom,
      map_nonsing_inv_of_fieldHom Complex.ofRealHom]
  have h2 : (s • E - A).map Complex.ofRealHom =
      (s : ℂ) • E.map Complex.ofReal - A.map Complex.ofReal := by
    ext i j; simp [smul_eq_mul]
  exact h1.trans (by rw [h2]; rfl)

/-- Real-to-complex lifting of `Matrix.affinePencilTransfer`. -/
theorem map_ofReal_affinePencilTransfer (A₁ A₂ : Matrix n n ℝ) (B : Matrix n nIn ℝ)
    (C : Matrix nOut n ℝ) (p : ℝ) :
    (affinePencilTransfer A₁ A₂ B C p).map Complex.ofReal =
      affinePencilTransfer (A₁.map Complex.ofReal) (A₂.map Complex.ofReal)
        (B.map Complex.ofReal) (C.map Complex.ofReal) (p : ℂ) := by
  have h1 : (C * (A₁ + p • A₂)⁻¹ * B).map Complex.ofRealHom =
      C.map Complex.ofRealHom * ((A₁ + p • A₂).map Complex.ofRealHom)⁻¹ *
        B.map Complex.ofRealHom := by
    rw [map_mul_hom Complex.ofRealHom, map_mul_hom Complex.ofRealHom,
      map_nonsing_inv_of_fieldHom Complex.ofRealHom]
  have h2 : (A₁ + p • A₂).map Complex.ofRealHom =
      A₁.map Complex.ofReal + (p : ℂ) • A₂.map Complex.ofReal := by
    ext i j; simp [smul_eq_mul]
  exact h1.trans (by rw [h2]; rfl)

end TransferLifting

/-! ### 2. Biorthogonal Diagonalization and Pole-Residue Expansion -/

section BiorthogonalDefs

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]

/-- Biorthogonal diagonalization of a descriptor matrix pencil `(E, A)` with generalized
eigenvalues `Λ`: `Sᴴ * E * T = 1` and `Sᴴ * A * T = diagonal Λ`. Over `ℝ`, `Sᴴ = Sᵀ`. -/
def IsBiorthogonalPencil (E A S T : Matrix n n 𝕜) (Λ : n → 𝕜) : Prop :=
  Sᴴ * E * T = 1 ∧ Sᴴ * A * T = diagonal Λ

/-- Definitional equivalence for `Matrix.IsBiorthogonalPencil`. -/
@[simp, grind =]
theorem isBiorthogonalPencil_iff (E A S T : Matrix n n 𝕜) (Λ : n → 𝕜) :
    IsBiorthogonalPencil E A S T Λ ↔ Sᴴ * E * T = 1 ∧ Sᴴ * A * T = diagonal Λ :=
  Iff.rfl

/-- Biorthogonal diagonalization of an affine matrix pencil `(A₁, A₂)` with poles `Λ`:
`Sᴴ * A₂ * T = 1` and `Sᴴ * A₁ * T = diagonal (fun k ↦ -Λ k)`. -/
def IsBiorthogonalAffinePencil (A₁ A₂ S T : Matrix n n 𝕜) (Λ : n → 𝕜) : Prop :=
  Sᴴ * A₂ * T = 1 ∧ Sᴴ * A₁ * T = diagonal (fun k ↦ -Λ k)

/-- Definitional equivalence for `Matrix.IsBiorthogonalAffinePencil`. -/
@[simp, grind =]
theorem isBiorthogonalAffinePencil_iff (A₁ A₂ S T : Matrix n n 𝕜) (Λ : n → 𝕜) :
    IsBiorthogonalAffinePencil A₁ A₂ S T Λ ↔
      Sᴴ * A₂ * T = 1 ∧ Sᴴ * A₁ * T = diagonal (fun k ↦ -Λ k) :=
  Iff.rfl

/-- Relation between `IsBiorthogonalAffinePencil` and `IsBiorthogonalPencil`:
`(A₁, A₂)` is biorthogonally diagonalized with poles `Λ` iff `(A₂, -A₁)` is biorthogonally
diagonalized with eigenvalues `Λ`. -/
theorem isBiorthogonalAffinePencil_iff_isBiorthogonalPencil (A₁ A₂ S T : Matrix n n 𝕜)
    (Λ : n → 𝕜) :
    IsBiorthogonalAffinePencil A₁ A₂ S T Λ ↔ IsBiorthogonalPencil A₂ (-A₁) S T Λ := by
  simp only [IsBiorthogonalAffinePencil, IsBiorthogonalPencil, Matrix.mul_neg, Matrix.neg_mul]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h2' := congrArg Neg.neg h2
    rw [neg_neg] at h2'
    rw [h2']
    ext i j
    by_cases hij : i = j <;> simp [hij]

end BiorthogonalDefs

section BiorthogonalAlgebra

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕜] [StarRing 𝕜]

/-- From `Sᴴ * E * T = 1`, the right factor `T` is invertible. -/
theorem IsBiorthogonalPencil.isUnit_right {E A S T : Matrix n n 𝕜} {Λ : n → 𝕜}
    (h : IsBiorthogonalPencil E A S T Λ) : IsUnit T := by
  have hdet : ((Sᴴ * E) * T).det = 1 := by rw [h.1, det_one]
  rw [det_mul] at hdet
  exact (isUnit_iff_isUnit_det T).2
    (isUnit_iff_exists_inv.2 ⟨(Sᴴ * E).det, (mul_comm T.det (Sᴴ * E).det).trans hdet⟩)

/-- From `Sᴴ * E * T = 1`, the conjugate-transpose `Sᴴ` is invertible. -/
theorem IsBiorthogonalPencil.isUnit_conjTranspose_left {E A S T : Matrix n n 𝕜} {Λ : n → 𝕜}
    (h : IsBiorthogonalPencil E A S T Λ) : IsUnit Sᴴ := by
  have hdet : (Sᴴ * (E * T)).det = 1 := by rw [← Matrix.mul_assoc, h.1, det_one]
  rw [det_mul] at hdet
  exact (isUnit_iff_isUnit_det Sᴴ).2 (isUnit_iff_exists_inv.2 ⟨(E * T).det, hdet⟩)

/-- From `Sᴴ * E * T = 1`, the left factor `S` is invertible. -/
theorem IsBiorthogonalPencil.isUnit_left {E A S T : Matrix n n 𝕜} {Λ : n → 𝕜}
    (h : IsBiorthogonalPencil E A S T Λ) : IsUnit S := by
  have hS : IsUnit Sᴴ := h.isUnit_conjTranspose_left
  rw [isUnit_iff_isUnit_det] at hS ⊢
  rw [det_conjTranspose] at hS
  have hS' : IsUnit (starRingEnd 𝕜 (star S.det)) := hS.map (starRingEnd 𝕜)
  rwa [starRingEnd_apply, star_star] at hS'

/-- From `Sᴴ * E * T = 1`, the descriptor matrix `E` is invertible. -/
theorem IsBiorthogonalPencil.isUnit_E {E A S T : Matrix n n 𝕜} {Λ : n → 𝕜}
    (h : IsBiorthogonalPencil E A S T Λ) : IsUnit E := by
  have hdet : (Sᴴ * E * T).det = 1 := by rw [h.1, det_one]
  rw [det_mul, det_mul] at hdet
  have hE : E.det * (Sᴴ.det * T.det) = 1 := by rw [← hdet]; ring
  exact (isUnit_iff_isUnit_det E).2 (isUnit_iff_exists_inv.2 ⟨Sᴴ.det * T.det, hE⟩)

/-- Biorthogonal congruence of the pencil `s • E - A`:
`Sᴴ * (s • E - A) * T = diagonal (fun k ↦ s - Λ k)`. -/
theorem IsBiorthogonalPencil.conjTranspose_mul_sub_mul {E A S T : Matrix n n 𝕜} {Λ : n → 𝕜}
    (h : IsBiorthogonalPencil E A S T Λ) (s : 𝕜) :
    Sᴴ * (s • E - A) * T = diagonal (fun k ↦ s - Λ k) := by
  calc
    Sᴴ * (s • E - A) * T = s • (Sᴴ * E * T) - Sᴴ * A * T := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = s • (1 : Matrix n n 𝕜) - diagonal Λ := by rw [h.1, h.2]
    _ = diagonal (fun k ↦ s - Λ k) := by
      ext i j; by_cases hij : i = j <;> simp [hij]

/-- Factorization of `s • E - A` via `Sᴴ` and `T`:
`s • E - A = (Sᴴ)⁻¹ * diagonal (fun k ↦ s - Λ k) * T⁻¹`. -/
theorem IsBiorthogonalPencil.pencil_eq_inv_mul_diagonal_mul_inv {E A S T : Matrix n n 𝕜}
    {Λ : n → 𝕜} (h : IsBiorthogonalPencil E A S T Λ) (s : 𝕜) :
    s • E - A = (Sᴴ)⁻¹ * diagonal (fun k ↦ s - Λ k) * T⁻¹ := by
  have hS : IsUnit Sᴴ.det := (isUnit_iff_isUnit_det _).1 h.isUnit_conjTranspose_left
  have hT : IsUnit T.det := (isUnit_iff_isUnit_det _).1 h.isUnit_right
  calc
    s • E - A = ((Sᴴ)⁻¹ * Sᴴ) * (s • E - A) * (T * T⁻¹) := by
      rw [Matrix.nonsing_inv_mul _ hS, Matrix.mul_nonsing_inv _ hT, Matrix.one_mul, Matrix.mul_one]
    _ = (Sᴴ)⁻¹ * (Sᴴ * (s • E - A) * T) * T⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (Sᴴ)⁻¹ * diagonal (fun k ↦ s - Λ k) * T⁻¹ := by rw [h.conjTranspose_mul_sub_mul s]

/-- Determinant of a biorthogonally diagonalized pencil `s • E - A`. -/
theorem IsBiorthogonalPencil.det_pencil {E A S T : Matrix n n 𝕜} {Λ : n → 𝕜}
    (h : IsBiorthogonalPencil E A S T Λ) (s : 𝕜) :
    (s • E - A).det = ((Sᴴ)⁻¹).det * (T⁻¹).det * ∏ k : n, (s - Λ k) := by
  rw [h.pencil_eq_inv_mul_diagonal_mul_inv s, det_mul, det_mul, det_diagonal]
  ring

end BiorthogonalAlgebra

section BiorthogonalField

variable {n nIn nOut K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K]

/-- Over a field, a biorthogonally diagonalized pencil `s • E - A` is invertible if and only if
`s` avoids all generalized eigenvalues `Λ k`. -/
theorem isUnit_pencil_iff_forall_ne {E A S T : Matrix n n K} {Λ : n → K}
    (h : IsBiorthogonalPencil E A S T Λ) (s : K) :
    IsUnit (s • E - A) ↔ ∀ k : n, s ≠ Λ k := by
  have hS : IsUnit Sᴴ.det := (isUnit_iff_isUnit_det _).1 h.isUnit_conjTranspose_left
  have hT : IsUnit T.det := (isUnit_iff_isUnit_det _).1 h.isUnit_right
  have h1 : IsUnit (Sᴴ * (s • E - A) * T) ↔ IsUnit (s • E - A) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_mul, det_mul, IsUnit.mul_iff,
      IsUnit.mul_iff, and_iff_left hT, and_iff_right hS]
  rw [← h1, h.conjTranspose_mul_sub_mul s, isUnit_iff_isUnit_det, det_diagonal,
    isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, sub_ne_zero]

/-- Invertibility criterion for a biorthogonally diagonalized affine pencil `A₁ + p • A₂`. -/
theorem isUnit_affinePencil_iff_forall_ne {A₁ A₂ S T : Matrix n n K} {Λ : n → K}
    (h : IsBiorthogonalAffinePencil A₁ A₂ S T Λ) (p : K) :
    IsUnit (A₁ + p • A₂) ↔ ∀ k : n, p ≠ Λ k := by
  have h' := (isBiorthogonalAffinePencil_iff_isBiorthogonalPencil A₁ A₂ S T Λ).1 h
  have hmat : A₁ + p • A₂ = p • A₂ - (-A₁) := by rw [sub_neg_eq_add, add_comm]
  rw [hmat]
  exact isUnit_pencil_iff_forall_ne h' p

/-- Inverse of a biorthogonally diagonalized pencil away from its poles:
`(s • E - A)⁻¹ = T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ`. -/
theorem IsBiorthogonalPencil.inv_pencil {E A S T : Matrix n n K} {Λ : n → K}
    (h : IsBiorthogonalPencil E A S T Λ) {s : K} (hs : ∀ k : n, s ≠ Λ k) :
    (s • E - A)⁻¹ = T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ := by
  refine Matrix.inv_eq_right_inv ?_
  have hS : IsUnit Sᴴ.det := (isUnit_iff_isUnit_det _).1 h.isUnit_conjTranspose_left
  have hT : IsUnit T.det := (isUnit_iff_isUnit_det _).1 h.isUnit_right
  have hdiag : diagonal (fun k ↦ s - Λ k) * diagonal (fun k ↦ (s - Λ k)⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (sub_ne_zero.2 (hs i))]
    · simp [hij]
  calc
    (s • E - A) * (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ)
        = (Sᴴ)⁻¹ * (diagonal (fun k ↦ s - Λ k) * ((T⁻¹ * T) *
            diagonal (fun k ↦ (s - Λ k)⁻¹))) * Sᴴ := by
          rw [h.pencil_eq_inv_mul_diagonal_mul_inv s]
          simp only [Matrix.mul_assoc]
    _ = (Sᴴ)⁻¹ * (diagonal (fun k ↦ s - Λ k) * diagonal (fun k ↦ (s - Λ k)⁻¹)) * Sᴴ := by
          rw [Matrix.nonsing_inv_mul T hT, Matrix.one_mul]
    _ = (Sᴴ)⁻¹ * Sᴴ := by rw [hdiag, Matrix.mul_one]
    _ = 1 := Matrix.nonsing_inv_mul Sᴴ hS

/-- **Pole-residue expansion** of `pencilTransfer E A B C s` under a biorthogonal
diagonalization `IsBiorthogonalPencil E A S T Λ`:
`C * (s • E - A)⁻¹ * B = ∑ k, (s - Λ k)⁻¹ • vecMulVec ((C * T).col k) (fun j ↦ (Sᴴ * B) k j)`.
This formulation avoids any spurious transpose on `Sᴴ * B`. -/
theorem pencilTransfer_eq_sum_vecMulVec {E A S T : Matrix n n K} {Λ : n → K}
    (h : IsBiorthogonalPencil E A S T Λ) (B : Matrix n nIn K) (C : Matrix nOut n K)
    {s : K} (hs : ∀ k : n, s ≠ Λ k) :
    pencilTransfer E A B C s =
      ∑ k : n, (s - Λ k)⁻¹ • vecMulVec ((C * T).col k) (fun j ↦ (Sᴴ * B) k j) := by
  rw [pencilTransfer_def, h.inv_pencil hs]
  ext r c
  have hmul : C * (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ) * B =
      (C * T) * diagonal (fun k ↦ (s - Λ k)⁻¹) * (Sᴴ * B) := by
    simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, col_apply]
  ring

/-- Conjugate-column form of the pole-residue expansion: writing `c_k = (C * T).col k` and
`b_k = (Bᴴ * S).col k`, one has `(Sᴴ * B) k j = star (b_k j)`. Over `ℝ`, `star` is the identity
and `b_k = (Bᵀ * S).col k`. -/
theorem pencilTransfer_eq_sum_vecMulVec_conjTranspose {E A S T : Matrix n n K} {Λ : n → K}
    (h : IsBiorthogonalPencil E A S T Λ) (B : Matrix n nIn K) (C : Matrix nOut n K)
    {s : K} (hs : ∀ k : n, s ≠ Λ k) :
    pencilTransfer E A B C s =
      ∑ k : n, (s - Λ k)⁻¹ •
        vecMulVec ((C * T).col k) (fun j ↦ star ((Bᴴ * S).col k j)) := by
  rw [pencilTransfer_eq_sum_vecMulVec h B C hs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  ext j
  have hsb : (Bᴴ * S)ᴴ = Sᴴ * B := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have he : (Sᴴ * B) k j = ((Bᴴ * S)ᴴ) k j := by rw [hsb]
  rw [he, conjTranspose_apply, col_apply]

/-- Pole-residue expansion of `affinePencilTransfer A₁ A₂ B C p` under
`IsBiorthogonalAffinePencil A₁ A₂ S T Λ`. -/
theorem affinePencilTransfer_eq_sum_vecMulVec {A₁ A₂ S T : Matrix n n K} {Λ : n → K}
    (h : IsBiorthogonalAffinePencil A₁ A₂ S T Λ) (B : Matrix n nIn K) (C : Matrix nOut n K)
    {p : K} (hp : ∀ k : n, p ≠ Λ k) :
    affinePencilTransfer A₁ A₂ B C p =
      ∑ k : n, (p - Λ k)⁻¹ • vecMulVec ((C * T).col k) (fun j ↦ (Sᴴ * B) k j) := by
  rw [affinePencilTransfer_eq_pencilTransfer]
  exact pencilTransfer_eq_sum_vecMulVec
    ((isBiorthogonalAffinePencil_iff_isBiorthogonalPencil A₁ A₂ S T Λ).1 h) B C hp

end BiorthogonalField

/-! ### 3. Complex Derivative and Existence from Distinct Eigenvalues -/

section ComplexDerivative

variable {n nIn nOut : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

/-- Complex Fréchet derivative of `pencilTransfer E A B C` at any regular point `s`
(`IsUnit (s • E - A)`):
`HasDerivAt (pencilTransfer E A B C) (-(C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B)) s`.
Stated with the Frobenius normed space on `Matrix nOut nIn ℂ`. -/
theorem hasDerivAt_pencilTransfer [Finite nIn] [Finite nOut]
    (E A : Matrix n n ℂ) (B : Matrix n nIn ℂ) (C : Matrix nOut n ℂ)
    {s : ℂ} (hs : IsUnit (s • E - A)) :
    HasDerivAt (pencilTransfer E A B C)
      (-(C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B)) s := by
  have _ : Fintype nIn := Fintype.ofFinite nIn
  have _ : Fintype nOut := Fintype.ofFinite nOut
  obtain ⟨u, hu⟩ := hs
  have hlin : HasDerivAt (fun z : ℂ ↦ z • E - A) E s := by
    simpa only [one_smul] using! ((hasDerivAt_id s).smul_const E).sub_const A
  have hinv : HasDerivAt (fun z : ℂ ↦ (z • E - A)⁻¹)
      (-((s • E - A)⁻¹ * E * (s • E - A)⁻¹)) s := by
    have hcomp := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq s hlin hu
    simpa [Matrix.nonsing_inv_eq_ringInverse, hu,
      ContinuousLinearMap.mulLeftRight_apply] using! hcomp
  let fL : Matrix n n ℂ →L[ℂ] Matrix nOut n ℂ :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ C * X
        map_add' := fun X Y ↦ Matrix.mul_add C X Y
        map_smul' := fun c X ↦ Matrix.mul_smul C c X }
      ‖C‖ (fun X ↦ Matrix.frobenius_norm_mul C X)
  let fR : Matrix nOut n ℂ →L[ℂ] Matrix nOut nIn ℂ :=
    LinearMap.mkContinuous
      { toFun := fun X ↦ X * B
        map_add' := fun X Y ↦ Matrix.add_mul X Y B
        map_smul' := fun c X ↦ Matrix.smul_mul c X B }
      ‖B‖ (fun X ↦ (Matrix.frobenius_norm_mul X B).trans (mul_comm _ _).le)
  have hcomp := (fR.comp fL).hasFDerivAt.comp_hasDerivAt s hinv
  have hfun : ((fR.comp fL) ∘ fun z : ℂ ↦ (z • E - A)⁻¹) = pencilTransfer E A B C := by
    ext z i j
    change (C * (z • E - A)⁻¹ * B) i j = pencilTransfer E A B C z i j
    rw [pencilTransfer_def]
  have hder : (fR.comp fL) (-((s • E - A)⁻¹ * E * (s • E - A)⁻¹)) =
      -(C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) := by
    change C * (-((s • E - A)⁻¹ * E * (s • E - A)⁻¹)) * B =
      -(C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B)
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  rw [hfun] at hcomp
  exact hder ▸ hcomp

/-- Pole-residue formula for the complex derivative of `pencilTransfer E A B C` under a
biorthogonal diagonalization `IsBiorthogonalPencil E A S T Λ`:
`deriv (pencilTransfer E A B C) s = - ∑ k, ((s - Λ k) ^ 2)⁻¹ • vecMulVec ((C * T).col k) ...`. -/
theorem deriv_pencilTransfer_eq_sum_vecMulVec [Finite nIn] [Finite nOut]
    {E A S T : Matrix n n ℂ} {Λ : n → ℂ} (h : IsBiorthogonalPencil E A S T Λ)
    (B : Matrix n nIn ℂ) (C : Matrix nOut n ℂ) {s : ℂ} (hs : ∀ k : n, s ≠ Λ k) :
    deriv (pencilTransfer E A B C) s =
      - ∑ k : n, ((s - Λ k) ^ 2)⁻¹ •
          vecMulVec ((C * T).col k) (fun j ↦ (Sᴴ * B) k j) := by
  have _ : Fintype nIn := Fintype.ofFinite nIn
  have _ : Fintype nOut := Fintype.ofFinite nOut
  have hunit : IsUnit (s • E - A) := (isUnit_pencil_iff_forall_ne h s).2 hs
  have hderiv : deriv (pencilTransfer E A B C) s =
      -(C * (s • E - A)⁻¹ * E * (s • E - A)⁻¹ * B) :=
    (hasDerivAt_pencilTransfer E A B C hunit).deriv
  rw [hderiv]
  congr 1
  rw [h.inv_pencil hs]
  ext r c
  have hE : T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ * E *
      (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ) =
      T * diagonal (fun k ↦ ((s - Λ k) ^ 2)⁻¹) * Sᴴ := by
    calc
      T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ * E *
          (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ)
          = T * diagonal (fun k ↦ (s - Λ k)⁻¹) * (Sᴴ * E * T) *
              diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = T * (diagonal (fun k ↦ (s - Λ k)⁻¹) * diagonal (fun k ↦ (s - Λ k)⁻¹)) * Sᴴ := by
            rw [h.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = T * diagonal (fun k ↦ ((s - Λ k) ^ 2)⁻¹) * Sᴴ := by
            rw [diagonal_mul_diagonal]
            have hdiag : (fun k ↦ (s - Λ k)⁻¹ * (s - Λ k)⁻¹) = (fun k ↦ ((s - Λ k) ^ 2)⁻¹) := by
              ext k; rw [← sq, inv_pow]
            rw [hdiag]
  have hmul : C * (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ) * E *
      (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ) * B =
      (C * T) * diagonal (fun k ↦ ((s - Λ k) ^ 2)⁻¹) * (Sᴴ * B) := by
    calc
      C * (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ) * E *
          (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ) * B
          = C * (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ * E *
              (T * diagonal (fun k ↦ (s - Λ k)⁻¹) * Sᴴ)) * B := by
                simp only [Matrix.mul_assoc]
      _ = C * (T * diagonal (fun k ↦ ((s - Λ k) ^ 2)⁻¹) * Sᴴ) * B := by rw [hE]
      _ = (C * T) * diagonal (fun k ↦ ((s - Λ k) ^ 2)⁻¹) * (Sᴴ * B) := by
            simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, col_apply]
  ring

end ComplexDerivative

section Existence

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [StarRing K]

/-- Existence of a biorthogonal left factor `S` from distinct generalized eigenvalues: if `E` is
invertible, `Λ : n → K` is injective, and the columns `T.col k` are nonzero generalized
eigenvectors satisfying `A *ᵥ T.col k = Λ k • (E *ᵥ T.col k)`, then `T` is invertible and
`S := ((E * T)⁻¹)ᴴ` satisfies `IsBiorthogonalPencil E A S T Λ`. -/
theorem exists_isBiorthogonalPencil_of_injective
    {E A T : Matrix n n K} {Λ : n → K}
    (hE : IsUnit E) (hΛ : Function.Injective Λ)
    (hcol : ∀ k : n, T.col k ≠ 0)
    (heig : ∀ k : n, A *ᵥ T.col k = Λ k • (E *ᵥ T.col k)) :
    IsUnit T ∧ IsBiorthogonalPencil E A ((E * T)⁻¹)ᴴ T Λ := by
  have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).1 hE
  have hlin : LinearIndependent K (fun k : n ↦ E *ᵥ T.col k) := by
    have hEinv_eig : ∀ k : n, (A * E⁻¹).mulVecLin (E *ᵥ T.col k) = Λ k • (E *ᵥ T.col k) := by
      intro k
      rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul E hEdet, Matrix.mul_one]
      exact heig k
    have hne : ∀ k : n, E *ᵥ T.col k ≠ 0 := by
      intro k hz
      apply hcol k
      have := congrArg (E⁻¹ *ᵥ ·) hz
      simpa [mulVec_mulVec, nonsing_inv_mul E hEdet] using this
    exact Module.End.eigenvectors_linearIndependent' (A * E⁻¹).mulVecLin Λ hΛ
      (fun k ↦ E *ᵥ T.col k)
      fun k ↦ ⟨by rw [Module.End.mem_eigenspace_iff, hEinv_eig k], hne k⟩
  have hcols : ∀ k : n, (E * T).col k = E *ᵥ T.col k := by
    intro k
    ext i
    simp [col_apply, Matrix.mul_apply, mulVec, dotProduct]
  have hET_col : LinearIndependent K (E * T).col := by
    simpa only [← hcols] using hlin
  have hET : IsUnit (E * T) :=
    mulVec_injective_iff_isUnit.1 (mulVec_injective_iff.2 hET_col)
  have hT : IsUnit T := by
    have hETdet : IsUnit (E * T).det := (isUnit_iff_isUnit_det _).1 hET
    rw [det_mul, IsUnit.mul_iff] at hETdet
    exact (isUnit_iff_isUnit_det T).2 hETdet.2
  refine ⟨hT, ?_⟩
  rw [isBiorthogonalPencil_iff, conjTranspose_conjTranspose]
  have hETdet : IsUnit (E * T).det := (isUnit_iff_isUnit_det _).1 hET
  have h1 : (E * T)⁻¹ * E * T = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (E * T) hETdet]
  have hAT : A * T = E * T * diagonal Λ := by
    ext i k
    have hk := congrFun (heig k) i
    have hL : (A * T) i k = (A *ᵥ T.col k) i := by
      simp [Matrix.mul_apply, mulVec, dotProduct, col_apply]
    have hR : (E * T * diagonal Λ) i k = (Λ k • (E *ᵥ T.col k)) i := by
      rw [Matrix.mul_assoc]
      have hmul : (E * (T * diagonal Λ)) i k =
          ∑ x : n, E i x * (T x k * Λ k) := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_diagonal]
      rw [hmul]
      simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, col_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [hL, hR, hk]
  have h2 : (E * T)⁻¹ * A * T = diagonal Λ := by
    rw [Matrix.mul_assoc, hAT, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul (E * T) hETdet,
      Matrix.one_mul]
  exact ⟨h1, h2⟩

end Existence

/-! ### 4. Stability Predicates, Openness, and Uniform Frobenius Norm Bounds -/

section StabilityPredicates

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A complex matrix pencil `(E, A)` is **Hurwitz** (continuous-time asymptotically stable) if
`E` is invertible and `s • E - A` is invertible on the closed right half-plane `0 ≤ s.re`. -/
def IsHurwitzPencil (E A : Matrix n n ℂ) : Prop :=
  IsUnit E ∧ ∀ s : ℂ, 0 ≤ s.re → IsUnit (s • E - A)

/-- Definitional equivalence for `Matrix.IsHurwitzPencil`. -/
@[simp, grind =]
theorem isHurwitzPencil_iff (E A : Matrix n n ℂ) :
    IsHurwitzPencil E A ↔ IsUnit E ∧ ∀ s : ℂ, 0 ≤ s.re → IsUnit (s • E - A) :=
  Iff.rfl

/-- A complex matrix pencil `(E, A)` is **Schur** (discrete-time asymptotically stable) if `E` is
invertible and `z • E - A` is invertible on the exterior of the open unit disk `1 ≤ ‖z‖`. -/
def IsSchurPencil (E A : Matrix n n ℂ) : Prop :=
  IsUnit E ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → IsUnit (z • E - A)

/-- Definitional equivalence for `Matrix.IsSchurPencil`. -/
@[simp, grind =]
theorem isSchurPencil_iff (E A : Matrix n n ℂ) :
    IsSchurPencil E A ↔ IsUnit E ∧ ∀ z : ℂ, 1 ≤ ‖z‖ → IsUnit (z • E - A) :=
  Iff.rfl

/-- A complex matrix pencil `(E, A)` is **co-Schur** (all generalized eigenvalues lie strictly
outside the closed unit disk) if `E` is invertible and `z • E - A` is invertible on the closed
unit disk `‖z‖ ≤ 1`. -/
def IsCoSchurPencil (E A : Matrix n n ℂ) : Prop :=
  IsUnit E ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (z • E - A)

/-- Definitional equivalence for `Matrix.IsCoSchurPencil`. -/
@[simp, grind =]
theorem isCoSchurPencil_iff (E A : Matrix n n ℂ) :
    IsCoSchurPencil E A ↔ IsUnit E ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → IsUnit (z • E - A) :=
  Iff.rfl

/-- Under a biorthogonal diagonalization `IsBiorthogonalPencil E A S T Λ`, `(E, A)` is Hurwitz
if and only if every generalized eigenvalue has strictly negative real part `(Λ k).re < 0`. -/
theorem isHurwitzPencil_iff_re_neg {E A S T : Matrix n n ℂ} {Λ : n → ℂ}
    (h : IsBiorthogonalPencil E A S T Λ) :
    IsHurwitzPencil E A ↔ ∀ k : n, (Λ k).re < 0 := by
  rw [isHurwitzPencil_iff, and_iff_right h.isUnit_E]
  simp only [isUnit_pencil_iff_forall_ne h]
  constructor
  · intro hs k
    by_contra hge
    rw [not_lt] at hge
    exact hs (Λ k) hge k rfl
  · intro hk s hs k hEq
    have : 0 ≤ (Λ k).re := hEq ▸ hs
    exact (hk k).not_ge this

/-- Under a biorthogonal diagonalization `IsBiorthogonalPencil E A S T Λ`, `(E, A)` is Schur
if and only if every generalized eigenvalue lies in the open unit disk `‖Λ k‖ < 1`. -/
theorem isSchurPencil_iff_norm_lt_one {E A S T : Matrix n n ℂ} {Λ : n → ℂ}
    (h : IsBiorthogonalPencil E A S T Λ) :
    IsSchurPencil E A ↔ ∀ k : n, ‖Λ k‖ < 1 := by
  rw [isSchurPencil_iff, and_iff_right h.isUnit_E]
  simp only [isUnit_pencil_iff_forall_ne h]
  constructor
  · intro hz k
    by_contra hge
    rw [not_lt] at hge
    exact hz (Λ k) hge k rfl
  · intro hk z hz k hEq
    have : 1 ≤ ‖Λ k‖ := hEq ▸ hz
    exact (hk k).not_ge this

/-- Under a biorthogonal diagonalization `IsBiorthogonalPencil E A S T Λ`, `(E, A)` is co-Schur
if and only if every generalized eigenvalue satisfies `1 < ‖Λ k‖`. -/
theorem isCoSchurPencil_iff_one_lt_norm {E A S T : Matrix n n ℂ} {Λ : n → ℂ}
    (h : IsBiorthogonalPencil E A S T Λ) :
    IsCoSchurPencil E A ↔ ∀ k : n, 1 < ‖Λ k‖ := by
  rw [isCoSchurPencil_iff, and_iff_right h.isUnit_E]
  simp only [isUnit_pencil_iff_forall_ne h]
  constructor
  · intro hz k
    by_contra hle
    rw [not_lt] at hle
    exact hz (Λ k) hle k rfl
  · intro hk z hz k hEq
    have : ‖Λ k‖ ≤ 1 := hEq ▸ hz
    exact (hk k).not_ge this

/-- Real-pencil Hurwitz criterion via complexification. -/
theorem isHurwitzPencil_map_ofReal_iff (E A : Matrix n n ℝ) :
    IsHurwitzPencil (E.map Complex.ofReal) (A.map Complex.ofReal) ↔
      IsUnit E ∧ ∀ s : ℂ, 0 ≤ s.re →
        IsUnit (s • E.map Complex.ofReal - A.map Complex.ofReal) := by
  rw [isHurwitzPencil_iff]
  refine and_congr ?_ Iff.rfl
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]
  have hdet : (E.map Complex.ofReal).det = Complex.ofReal E.det :=
    (RingHom.map_det Complex.ofRealHom E).symm
  rw [hdet]
  simp [isUnit_iff_ne_zero]

/-- Real-pencil Schur criterion via complexification. -/
theorem isSchurPencil_map_ofReal_iff (E A : Matrix n n ℝ) :
    IsSchurPencil (E.map Complex.ofReal) (A.map Complex.ofReal) ↔
      IsUnit E ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
        IsUnit (z • E.map Complex.ofReal - A.map Complex.ofReal) := by
  rw [isSchurPencil_iff]
  refine and_congr ?_ Iff.rfl
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det]
  have hdet : (E.map Complex.ofReal).det = Complex.ofReal E.det :=
    (RingHom.map_det Complex.ofRealHom E).symm
  rw [hdet]
  simp [isUnit_iff_ne_zero]

end StabilityPredicates

section StabilityTopologyAndBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

private lemma continuous_ringInverse_of_isUnit {M₀ : Matrix n n ℂ} (hM₀ : IsUnit M₀) :
    ContinuousAt (fun M : Matrix n n ℂ ↦ M⁻¹) M₀ := by
  obtain ⟨u, hu⟩ := hM₀
  have h : ContinuousAt (fun M : Matrix n n ℂ ↦ Ring.inverse M) M₀ := by
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  refine h.congr ?_
  filter_upwards with M
  exact (Matrix.nonsing_inv_eq_ringInverse M).symm

private lemma isUnit_pencil_of_norm_large (E A : Matrix n n ℂ) (hE : IsUnit E)
    {s : ℂ} (hs : ‖E⁻¹ * A‖ < ‖s‖) : IsUnit (s • E - A) := by
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hs
    exact (norm_nonneg _).not_gt hs
  have hsub : ‖s⁻¹ • (E⁻¹ * A)‖ < 1 := by
    simpa [norm_smul, norm_inv] using
      (mul_lt_mul_of_pos_left hs (inv_pos.2 (norm_pos_iff.2 hs0))).trans_eq
        (inv_mul_cancel₀ (norm_ne_zero_iff.2 hs0))
  have h1 : IsUnit (1 - s⁻¹ • (E⁻¹ * A)) := (Units.oneSub _ hsub).isUnit
  have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).1 hE
  have hfac : s • E - A = (s • E) * (1 - s⁻¹ • (E⁻¹ * A)) := by
    calc
      s • E - A = s • E - (s * s⁻¹) • (E * E⁻¹ * A) := by
            rw [mul_inv_cancel₀ hs0, one_smul, Matrix.mul_nonsing_inv E hEdet, Matrix.one_mul]
      _ = (s • E) * (1 - s⁻¹ • (E⁻¹ * A)) := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              Matrix.mul_assoc]
  have hsE : IsUnit (s • E) := by
    have hE' : IsUnit E.det := hEdet
    rw [isUnit_iff_isUnit_det, det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff]
    exact ⟨pow_ne_zero _ hs0, isUnit_iff_ne_zero.1 hE'⟩
  rw [hfac]
  exact hsE.mul h1

private lemma norm_inv_pencil_le_of_norm_large (E A : Matrix n n ℂ) (hE : IsUnit E)
    {s : ℂ} (hs : 2 * ‖E⁻¹ * A‖ ≤ ‖s‖) (hspos : 0 < ‖s‖) :
    ‖(s • E - A)⁻¹‖ ≤ (2 * max 1 ‖(1 : Matrix n n ℂ)‖ * ‖E⁻¹‖) / ‖s‖ := by
  have hs0 : s ≠ 0 := norm_pos_iff.1 hspos
  have hle_half : ‖s⁻¹ • (E⁻¹ * A)‖ ≤ (1 / 2 : ℝ) := by
    rw [norm_smul, norm_inv]
    by_cases hEA : ‖E⁻¹ * A‖ = 0
    · simp [hEA]
    · have hEA_pos : 0 < ‖E⁻¹ * A‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hEA)
      calc
        ‖s‖⁻¹ * ‖E⁻¹ * A‖ ≤ (2 * ‖E⁻¹ * A‖)⁻¹ * ‖E⁻¹ * A‖ := by gcongr
        _ = 1 / 2 := by field_simp [hEA_pos.ne']
  have hlt1 : ‖s⁻¹ • (E⁻¹ * A)‖ < 1 := lt_of_le_of_lt hle_half (by norm_num)
  let u := Units.oneSub (s⁻¹ • (E⁻¹ * A)) hlt1
  have hu_val : (u : Matrix n n ℂ) = 1 - s⁻¹ • (E⁻¹ * A) := Units.val_oneSub _ hlt1
  have hmul_inv : (u : Matrix n n ℂ) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = 1 :=
    u.mul_inv
  have hnorm_u : ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
      2 * max 1 ‖(1 : Matrix n n ℂ)‖ := by
    have hid : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
        1 + (s⁻¹ • (E⁻¹ * A)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
      have hu_eq : (1 - s⁻¹ • (E⁻¹ * A)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = 1 := by
        rw [← hu_val]
        exact hmul_inv
      rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add] at hu_eq
    have hmul : ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        ‖(1 : Matrix n n ℂ)‖ + (1 / 2 : ℝ) * ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ := by
      calc
        ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖
            = ‖1 + (s⁻¹ • (E⁻¹ * A)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ :=
              congrArg norm hid
        _ ≤ ‖(1 : Matrix n n ℂ)‖ +
              ‖(s⁻¹ • (E⁻¹ * A)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ := norm_add_le _ _
        _ ≤ ‖(1 : Matrix n n ℂ)‖ +
              ‖s⁻¹ • (E⁻¹ * A)‖ * ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ := by
              gcongr; exact norm_mul_le _ _
        _ ≤ ‖(1 : Matrix n n ℂ)‖ +
              (1 / 2 : ℝ) * ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ := by gcongr
    linarith [le_max_right (1 : ℝ) ‖(1 : Matrix n n ℂ)‖]
  have hEdet : IsUnit E.det := (isUnit_iff_isUnit_det E).1 hE
  have hfac_inv : (s • E - A)⁻¹ = ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (s⁻¹ • E⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    have hfac : s • E - A = (s • E) * (1 - s⁻¹ • (E⁻¹ * A)) := by
      calc
        s • E - A = s • E - (s * s⁻¹) • (E * E⁻¹ * A) := by
              rw [mul_inv_cancel₀ hs0, one_smul, Matrix.mul_nonsing_inv E hEdet, Matrix.one_mul]
        _ = (s • E) * (1 - s⁻¹ • (E⁻¹ * A)) := by
              rw [Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                Matrix.mul_assoc]
    calc
      (s • E - A) * (((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (s⁻¹ • E⁻¹))
          = (s • E) * ((u : Matrix n n ℂ) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) *
              (s⁻¹ • E⁻¹) := by
            rw [hfac, hu_val]; simp only [Matrix.mul_assoc]
      _ = (s • E) * (s⁻¹ • E⁻¹) := by rw [hmul_inv, Matrix.mul_one]
      _ = (s * s⁻¹) • (E * E⁻¹) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = 1 := by rw [mul_inv_cancel₀ hs0, one_smul, Matrix.mul_nonsing_inv E hEdet]
  rw [hfac_inv]
  calc
    ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (s⁻¹ • E⁻¹)‖
        ≤ ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ * ‖s⁻¹ • E⁻¹‖ := norm_mul_le _ _
    _ = ‖((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ * (‖s‖⁻¹ * ‖E⁻¹‖) := by
          rw [norm_smul, norm_inv]
    _ ≤ (2 * max 1 ‖(1 : Matrix n n ℂ)‖) * (‖s‖⁻¹ * ‖E⁻¹‖) := by gcongr
    _ = (2 * max 1 ‖(1 : Matrix n n ℂ)‖ * ‖E⁻¹‖) / ‖s‖ := by ring

omit [Fintype n] [DecidableEq n] in
private lemma continuous_pencil_eval :
    Continuous (fun x : (Matrix n n ℂ × Matrix n n ℂ) × ℂ ↦ x.2 • x.1.1 - x.1.2) :=
  (continuous_snd.smul (continuous_fst.comp continuous_fst)).sub
    (continuous_snd.comp continuous_fst)

private lemma isOpen_forall_compact_isUnit {K : Set ℂ} (hK : IsCompact K) :
    IsOpen {p : Matrix n n ℂ × Matrix n n ℂ | ∀ s ∈ K, IsUnit (s • p.1 - p.2)} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hU : IsOpen {x : (Matrix n n ℂ × Matrix n n ℂ) × ℂ | IsUnit (x.2 • x.1.1 - x.1.2)} := by
    change IsOpen ((fun x : (Matrix n n ℂ × Matrix n n ℂ) × ℂ ↦ x.2 • x.1.1 - x.1.2) ⁻¹'
      {M : Matrix n n ℂ | IsUnit M})
    exact Units.isOpen.preimage continuous_pencil_eval
  have hsub : {p} ×ˢ K ⊆
      {x : (Matrix n n ℂ × Matrix n n ℂ) × ℂ | IsUnit (x.2 • x.1.1 - x.1.2)} := by
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact hp s hs
  obtain ⟨U, V, hUopen, _, hpU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hU hsub
  refine Filter.mem_of_superset (hUopen.mem_nhds (Set.singleton_subset_iff.mp hpU)) ?_
  intro q hq s hs
  exact hUV (Set.mk_mem_prod hq (hKV hs))

private lemma exists_nhds_bound_inv_mul (E₀ A₀ : Matrix n n ℂ) (hE₀ : IsUnit E₀) :
    ∃ U ∈ nhds (E₀, A₀), ∃ R : ℝ, 0 < R ∧
      ∀ p ∈ U, IsUnit p.1 ∧ ‖p.1⁻¹ * p.2‖ < R := by
  have hU1 : IsOpen {p : Matrix n n ℂ × Matrix n n ℂ | IsUnit p.1} :=
    Units.isOpen.preimage continuous_fst
  let f : Matrix n n ℂ × Matrix n n ℂ → ℝ := fun p ↦ ‖p.1⁻¹ * p.2‖
  have hf : ContinuousAt f (E₀, A₀) := by
    have hinv : ContinuousAt (fun p : Matrix n n ℂ × Matrix n n ℂ ↦ p.1⁻¹) (E₀, A₀) :=
      (continuous_ringInverse_of_isUnit hE₀).comp continuous_fst.continuousAt
    exact (hinv.mul continuous_snd.continuousAt).norm
  have hlt : f (E₀, A₀) < f (E₀, A₀) + 1 := lt_add_one _
  have hU2 : {p : Matrix n n ℂ × Matrix n n ℂ | f p < f (E₀, A₀) + 1} ∈ nhds (E₀, A₀) :=
    hf.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt)
  refine ⟨{p | IsUnit p.1} ∩ {p | f p < f (E₀, A₀) + 1},
    Filter.inter_mem (hU1.mem_nhds hE₀) hU2, f (E₀, A₀) + 1, by positivity, ?_⟩
  rintro p ⟨hp1, hp2⟩
  exact ⟨hp1, hp2⟩

/-- **Openness of Hurwitz pencils**: the set of `(E, A)` with `IsHurwitzPencil E A` is open in
`Matrix n n ℂ × Matrix n n ℂ`. -/
theorem isOpen_isHurwitzPencil :
    IsOpen {p : Matrix n n ℂ × Matrix n n ℂ | IsHurwitzPencil p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨E₀, A₀⟩ ⟨hE₀, hs₀⟩
  obtain ⟨U₁, hU₁, R, _, hR⟩ := exists_nhds_bound_inv_mul E₀ A₀ hE₀
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {s : ℂ | 0 ≤ s.re}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  have hU₂ :
      {p : Matrix n n ℂ × Matrix n n ℂ | ∀ s ∈ K, IsUnit (s • p.1 - p.2)} ∈ nhds (E₀, A₀) :=
    (isOpen_forall_compact_isUnit hK).mem_nhds fun s hs ↦ hs₀ s hs.2
  refine Filter.mem_of_superset (Filter.inter_mem hU₁ hU₂) ?_
  rintro ⟨E, A⟩ ⟨h1, h2⟩
  obtain ⟨hE, hEA⟩ := hR (E, A) h1
  refine ⟨hE, fun s hsre ↦ ?_⟩
  by_cases hnorm : ‖s‖ ≤ R
  · exact h2 s ⟨mem_closedBall_zero_iff.2 hnorm, hsre⟩
  · exact isUnit_pencil_of_norm_large E A hE (lt_trans hEA (lt_of_not_ge hnorm))

/-- **Openness of Schur pencils**: the set of `(E, A)` with `IsSchurPencil E A` is open in
`Matrix n n ℂ × Matrix n n ℂ`. -/
theorem isOpen_isSchurPencil :
    IsOpen {p : Matrix n n ℂ × Matrix n n ℂ | IsSchurPencil p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨E₀, A₀⟩ ⟨hE₀, hz₀⟩
  obtain ⟨U₁, hU₁, R, _, hR⟩ := exists_nhds_bound_inv_mul E₀ A₀ hE₀
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 1 ≤ ‖z‖}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le continuous_const continuous_norm)
  have hU₂ :
      {p : Matrix n n ℂ × Matrix n n ℂ | ∀ z ∈ K, IsUnit (z • p.1 - p.2)} ∈ nhds (E₀, A₀) :=
    (isOpen_forall_compact_isUnit hK).mem_nhds fun z hz ↦ hz₀ z hz.2
  refine Filter.mem_of_superset (Filter.inter_mem hU₁ hU₂) ?_
  rintro ⟨E, A⟩ ⟨h1, h2⟩
  obtain ⟨hE, hEA⟩ := hR (E, A) h1
  refine ⟨hE, fun z hznorm ↦ ?_⟩
  by_cases hnorm : ‖z‖ ≤ R
  · exact h2 z ⟨mem_closedBall_zero_iff.2 hnorm, hznorm⟩
  · exact isUnit_pencil_of_norm_large E A hE (lt_trans hEA (lt_of_not_ge hnorm))

/-- **Openness of co-Schur pencils**: the set of `(E, A)` with `IsCoSchurPencil E A` is open in
`Matrix n n ℂ × Matrix n n ℂ`. -/
theorem isOpen_isCoSchurPencil :
    IsOpen {p : Matrix n n ℂ × Matrix n n ℂ | IsCoSchurPencil p.1 p.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨E₀, A₀⟩ ⟨hE₀, hz₀⟩
  have hU1 : IsOpen {p : Matrix n n ℂ × Matrix n n ℂ | IsUnit p.1} :=
    Units.isOpen.preimage continuous_fst
  have hU2 : IsOpen {p : Matrix n n ℂ × Matrix n n ℂ |
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, IsUnit (z • p.1 - p.2)} :=
    isOpen_forall_compact_isUnit (isCompact_closedBall (0 : ℂ) 1)
  refine Filter.mem_of_superset
    (Filter.inter_mem (hU1.mem_nhds hE₀)
      (hU2.mem_nhds fun z hz ↦ hz₀ z (mem_closedBall_zero_iff.1 hz))) ?_
  rintro ⟨E, A⟩ ⟨hE, hz⟩
  exact ⟨hE, fun z hzn ↦ hz z (mem_closedBall_zero_iff.2 hzn)⟩

private lemma continuousOn_inv_pencil (E A : Matrix n n ℂ) {S : Set ℂ}
    (hS : ∀ s ∈ S, IsUnit (s • E - A)) :
    ContinuousOn (fun s : ℂ ↦ (s • E - A)⁻¹) S := by
  intro s hs
  have hlin : ContinuousAt (fun z : ℂ ↦ z • E - A) s :=
    ((continuous_id.smul continuous_const).sub continuous_const).continuousAt
  have hcomp : ContinuousAt (fun z : ℂ ↦ (z • E - A)⁻¹) s :=
    (continuous_ringInverse_of_isUnit (hS s hs)).comp (f := fun z : ℂ ↦ z • E - A) hlin
  exact hcomp.continuousWithinAt

/-- **Uniform Frobenius norm bound for Hurwitz pencils**: if `IsHurwitzPencil E A`, then there
exists `C > 0` such that `‖(s • E - A)⁻¹‖ ≤ C / (1 + ‖s‖)` for all `s` with `0 ≤ s.re`. -/
theorem IsHurwitzPencil.exists_norm_inv_le {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) :
    ∃ C > 0, ∀ s : ℂ, 0 ≤ s.re → ‖(s • E - A)⁻¹‖ ≤ C / (1 + ‖s‖) := by
  let R : ℝ := max 1 (2 * ‖E⁻¹ * A‖)
  have hR0 : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {s : ℂ | 0 ≤ s.re}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  have hKne : K.Nonempty := ⟨0, mem_closedBall_zero_iff.2 (by simpa using hR0), by simp⟩
  have hcont : ContinuousOn (fun s : ℂ ↦ (1 + ‖s‖) * ‖(s • E - A)⁻¹‖) K :=
    ((continuous_const.add continuous_norm).continuousOn).mul
      ((continuousOn_inv_pencil E A fun s (hs : s ∈ K) ↦ h.2 s hs.2).norm)
  obtain ⟨s₀, _, hs₀⟩ := hK.exists_isMaxOn hKne hcont
  let M₁ : ℝ := (1 + ‖s₀‖) * ‖(s₀ • E - A)⁻¹‖
  let M₂ : ℝ := 2 * max 1 ‖(1 : Matrix n n ℂ)‖ * ‖E⁻¹‖
  let C : ℝ := max 1 (max M₁ (2 * M₂))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun s hsre ↦ ?_⟩
  have h1s : 0 < 1 + ‖s‖ := by positivity
  rw [le_div_iff₀' h1s]
  by_cases hnorm : ‖s‖ ≤ R
  · have hsK : s ∈ K := ⟨mem_closedBall_zero_iff.2 hnorm, hsre⟩
    exact (hs₀ hsK).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hgt : R < ‖s‖ := lt_of_not_ge hnorm
    have hs1 : 1 ≤ ‖s‖ := le_trans (le_max_left _ _) hgt.le
    have hs2 : 2 * ‖E⁻¹ * A‖ ≤ ‖s‖ := le_trans (le_max_right _ _) hgt.le
    have hspos : 0 < ‖s‖ := lt_of_lt_of_le zero_lt_one hs1
    have hinv_le := norm_inv_pencil_le_of_norm_large E A h.1 hs2 hspos
    have h1s_le : 1 + ‖s‖ ≤ 2 * ‖s‖ := by linarith
    calc
      (1 + ‖s‖) * ‖(s • E - A)⁻¹‖ ≤ (2 * ‖s‖) * (M₂ / ‖s‖) := by gcongr
      _ = 2 * M₂ := by field_simp [hspos.ne']
      _ ≤ C := (le_max_right _ _).trans (le_max_right _ _)

/-- **Uniform scaled Frobenius norm bound for Hurwitz pencils**: if `IsHurwitzPencil E A`, then
there exists `C > 0` such that `‖s • (s • E - A)⁻¹‖ ≤ C` for all `s` with `0 ≤ s.re`. -/
theorem IsHurwitzPencil.exists_norm_smul_inv_le {E A : Matrix n n ℂ} (h : IsHurwitzPencil E A) :
    ∃ C > 0, ∀ s : ℂ, 0 ≤ s.re → ‖s • (s • E - A)⁻¹‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := h.exists_norm_inv_le
  refine ⟨C, hC, fun s hsre ↦ ?_⟩
  rw [norm_smul]
  have h1s : 0 < 1 + ‖s‖ := by positivity
  calc
    ‖s‖ * ‖(s • E - A)⁻¹‖ ≤ ‖s‖ * (C / (1 + ‖s‖)) := by gcongr; exact hbound s hsre
    _ = C * (‖s‖ / (1 + ‖s‖)) := by ring
    _ ≤ C * 1 := by
          gcongr
          rw [div_le_one h1s]
          linarith
    _ = C := mul_one C

/-- **Uniform Frobenius norm bound for Schur pencils**: if `IsSchurPencil E A`, then there exists
`C > 0` such that `‖(z • E - A)⁻¹‖ ≤ C / ‖z‖` for all `z` with `1 ≤ ‖z‖`. -/
theorem IsSchurPencil.exists_norm_inv_le {E A : Matrix n n ℂ} (h : IsSchurPencil E A) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖(z • E - A)⁻¹‖ ≤ C / ‖z‖ := by
  let R : ℝ := max 1 (2 * ‖E⁻¹ * A‖)
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | 1 ≤ ‖z‖}
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le continuous_const continuous_norm)
  have hKne : K.Nonempty := ⟨1, mem_closedBall_zero_iff.2 (by simp [R]), by simp⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖z‖ * ‖(z • E - A)⁻¹‖) K :=
    continuous_norm.continuousOn.mul
      ((continuousOn_inv_pencil E A fun z (hz : z ∈ K) ↦ h.2 z hz.2).norm)
  obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hKne hcont
  let M₁ : ℝ := ‖z₀‖ * ‖(z₀ • E - A)⁻¹‖
  let M₂ : ℝ := 2 * max 1 ‖(1 : Matrix n n ℂ)‖ * ‖E⁻¹‖
  let C : ℝ := max 1 (max M₁ M₂)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
  rw [le_div_iff₀' hzpos]
  by_cases hnorm : ‖z‖ ≤ R
  · have hzK : z ∈ K := ⟨mem_closedBall_zero_iff.2 hnorm, hz⟩
    exact (hz₀ hzK).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hgt : R < ‖z‖ := lt_of_not_ge hnorm
    have hz2 : 2 * ‖E⁻¹ * A‖ ≤ ‖z‖ := le_trans (le_max_right _ _) hgt.le
    have hinv_le := norm_inv_pencil_le_of_norm_large E A h.1 hz2 hzpos
    calc
      ‖z‖ * ‖(z • E - A)⁻¹‖ ≤ ‖z‖ * (M₂ / ‖z‖) := by gcongr
      _ = M₂ := by field_simp [hzpos.ne']
      _ ≤ C := (le_max_right _ _).trans (le_max_right _ _)

/-- **Uniform Frobenius norm bound for co-Schur pencils**: if `IsCoSchurPencil E A`, then there
exists `C > 0` such that `‖(z • E - A)⁻¹‖ ≤ C` for all `z` with `‖z‖ ≤ 1`. -/
theorem IsCoSchurPencil.exists_norm_inv_le {E A : Matrix n n ℂ} (h : IsCoSchurPencil E A) :
    ∃ C > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(z • E - A)⁻¹‖ ≤ C := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have hK : IsCompact K := isCompact_closedBall (0 : ℂ) 1
  have hKne : K.Nonempty := ⟨0, mem_closedBall_zero_iff.2 (by norm_num)⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖(z • E - A)⁻¹‖) K :=
    (continuousOn_inv_pencil E A fun z hz ↦ h.2 z (mem_closedBall_zero_iff.1 hz)).norm
  obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hKne hcont
  let C : ℝ := max 1 ‖(z₀ • E - A)⁻¹‖
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
  exact (hz₀ (mem_closedBall_zero_iff.2 hz)).trans (le_max_right _ _)

end StabilityTopologyAndBounds

/-! ### 5. Concrete `Fin 2` Positive and Negative Witnesses -/

section Witnesses

/-- Active `Fin 2` positive and negative witnesses for biorthogonal pole-residue expansion and
Hurwitz/Schur/co-Schur stability:
* `E = 1`, `A₁ = diagonal ![-1/2, -1/3]` is biorthogonally diagonalized with eigenvalues
  `Λ₁ = ![-1/2, -1/3]`, is both Hurwitz and Schur, is NOT co-Schur, and satisfies the exact
  pole-residue expansion at `s = 0`;
* `A₂ = diagonal ![2, 3]` is co-Schur, and fails to be Hurwitz or Schur;
* `E₀ = 0` fails `IsHurwitzPencil`, `IsSchurPencil`, and `IsCoSchurPencil`. -/
theorem exists_pencil_fin2_witnesses :
    ∃ (E A₁ A₂ E₀ : Matrix (Fin 2) (Fin 2) ℂ) (Λ₁ : Fin 2 → ℂ),
      IsBiorthogonalPencil E A₁ 1 1 Λ₁ ∧
      pencilTransfer E A₁ 1 1 0 =
        ∑ k : Fin 2, (0 - Λ₁ k)⁻¹ •
          vecMulVec (((1 : Matrix (Fin 2) (Fin 2) ℂ) * 1).col k)
            (fun j ↦ ((1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
              (1 : Matrix (Fin 2) (Fin 2) ℂ)) k j) ∧
      IsHurwitzPencil E A₁ ∧
      IsSchurPencil E A₁ ∧
      ¬ IsCoSchurPencil E A₁ ∧
      IsCoSchurPencil E A₂ ∧
      ¬ IsHurwitzPencil E A₂ ∧
      ¬ IsSchurPencil E A₂ ∧
      ¬ IsHurwitzPencil E₀ A₁ ∧
      ¬ IsSchurPencil E₀ A₁ ∧
      ¬ IsCoSchurPencil E₀ A₁ := by
  let E : Matrix (Fin 2) (Fin 2) ℂ := 1
  let Λ₁ : Fin 2 → ℂ := ![(-(1 / 2 : ℂ)), (-(1 / 3 : ℂ))]
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := diagonal Λ₁
  let Λ₂ : Fin 2 → ℂ := ![2, 3]
  let A₂ : Matrix (Fin 2) (Fin 2) ℂ := diagonal Λ₂
  let E₀ : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hbio₁ : IsBiorthogonalPencil E A₁ 1 1 Λ₁ := by
    simp [IsBiorthogonalPencil, E, A₁]
  have hbio₂ : IsBiorthogonalPencil E A₂ 1 1 Λ₂ := by
    simp [IsBiorthogonalPencil, E, A₂]
  have h0ne : ∀ k : Fin 2, (0 : ℂ) ≠ Λ₁ k := by
    intro k; fin_cases k <;> norm_num [Λ₁]
  have hpr := pencilTransfer_eq_sum_vecMulVec hbio₁
    (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) h0ne
  have hH₁ : IsHurwitzPencil E A₁ := by
    rw [isHurwitzPencil_iff_re_neg hbio₁]
    intro k; fin_cases k <;> norm_num [Λ₁]
  have hS₁ : IsSchurPencil E A₁ := by
    rw [isSchurPencil_iff_norm_lt_one hbio₁]
    intro k; fin_cases k <;> norm_num [Λ₁]
  have hCS₁ : ¬ IsCoSchurPencil E A₁ := by
    rw [isCoSchurPencil_iff_one_lt_norm hbio₁]
    push Not
    refine ⟨0, ?_⟩
    norm_num [Λ₁]
  have hCS₂ : IsCoSchurPencil E A₂ := by
    rw [isCoSchurPencil_iff_one_lt_norm hbio₂]
    intro k; fin_cases k <;> norm_num [Λ₂]
  have hH₂ : ¬ IsHurwitzPencil E A₂ := by
    rw [isHurwitzPencil_iff_re_neg hbio₂]
    push Not
    refine ⟨0, ?_⟩
    norm_num [Λ₂]
  have hS₂ : ¬ IsSchurPencil E A₂ := by
    rw [isSchurPencil_iff_norm_lt_one hbio₂]
    push Not
    refine ⟨0, ?_⟩
    norm_num [Λ₂]
  have hE₀ : ¬ IsUnit E₀ := by
    intro hu
    have h0 := (isUnit_iff_isUnit_det E₀).1 hu
    simp [E₀] at h0
  exact ⟨E, A₁, A₂, E₀, Λ₁, hbio₁, hpr, hH₁, hS₁, hCS₁, hCS₂, hH₂, hS₂,
    fun h ↦ hE₀ h.1, fun h ↦ hE₀ h.1, fun h ↦ hE₀ h.1⟩

end Witnesses

end Matrix
