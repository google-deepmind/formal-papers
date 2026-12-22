/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.RegularSpectral
public import PaperLib.LinearAlgebra.Determinant.CauchyVandermondeInverse
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.LinearAlgebra.Matrix.BlockSucc

import PaperLib.LinearAlgebra.Matrix.BlockBorder
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral Theory and One-Step Inversion of Bordered Symmetric Matrices

This module develops the algebra, telescopic trace/power/determinant identities, eigenbasis
secular theory, closed-form nodal weights, and constructive one-step inverse spectral
reconstruction for bordered matrices `Matrix.symBorderMatrix A a h` on `Fin (n + 1)`:

1. **Bordered matrix algebra (`Matrix.arrowVec`, `Matrix.symBorderMatrix`)**: zero-padded embedding
   of `a : Fin n → R` into `Fin (n + 1) → R`, the bordered matrix extending `A : Matrix (Fin n)`
   `(Fin n) R` by off-diagonal border `a` and corner `h`, entrywise/submatrix/symmetry/Hermitian
   APIs, vector action, and rank-two decomposition relative to `Matrix.blockSucc`.
2. **Telescopic trace, power-trace, and Schur-determinant identities**: exact identities for
   `trace M`, `trace (M * N)`, `trace (M ^ 2)`, `trace (M ^ 3)`, and `det M` (`det A *`
   `(h - a ⬝ᵥ (A⁻¹ *ᵥ a))`), together with eigenbasis Parseval and quadratic-form expansions for
   real Hermitian `A`.
3. **Hermitian eigenbasis projections and nodal weights**: canonical ascending orthonormal
   eigenbasis `Matrix.IsHermitian.eigenvectorBasisInc`, eigenpair projection equations, secular
   equations under spectral disjointness, polynomial factorization identity, Gow nodal formula for
   `(a ⬝ᵥ u_r) ^ 2` and normalized eigenvector last-coordinate weight `w_last ^ 2`.
4. **Constructive one-step inverse spectral reconstruction**: positivity of nodal weights under
   strict interlacing, Cauchy consistency at the largest eigenvalue, constructive realization
   (`Matrix.borderedOffDiag`, `Matrix.borderedDiag`, `Matrix.borderedEigenvector`) matching any
   strictly interlacing target spectrum `μ` and orthant signs `s ∈ {±1}ⁿ`, uniqueness given
   orthant signs, canonical positive-last-coordinate eigenvector normalization, and a `Fin 2`
   witness.

## Main declarations

* `Matrix.arrowVec`, `Matrix.symBorderMatrix`, `Matrix.eq_symBorderMatrix_of_isSymm`,
  `Matrix.eq_symBorderMatrix_of_isHermitian`, `Matrix.symBorderMatrix_mulVec`,
  `Matrix.symBorderMatrix_eq_blockSucc_add`
* `Matrix.trace_symBorderMatrix`, `Matrix.trace_symBorderMatrix_mul`,
  `Matrix.trace_symBorderMatrix_sq`, `Matrix.trace_symBorderMatrix_cube`,
  `Matrix.det_symBorderMatrix`, `Matrix.dotProduct_inv_mulVec_eq_det_symBorderMatrix`
* `Matrix.IsHermitian.eigenvectorBasisInc`, `Matrix.IsHermitian.mulVec_eigenvectorBasisInc`,
  `Matrix.symBorderMatrix_eigenvector_proj_last`, `Matrix.symBorderMatrix_eigenvector_proj_init`,
  `Matrix.symBorderMatrix_secular_eq`, `Matrix.secular_nodalPoly_eq`,
  `Matrix.secular_sq_coeff_eq_neg_nodalProd`, `Matrix.one_add_sum_secular_sq_eq`,
  `Matrix.symBorderMatrix_eigenvector_last_sq_eq`
* `Matrix.borderedDiag`, `Matrix.borderedOffDiag`, `Matrix.borderedEigenvector`,
  `Matrix.nodalProd_div_nodalEraseProd_neg_pos`, `Matrix.nodalProd_div_nodalEraseProd_last_pos`,
  `Matrix.secular_consistency_of_interlacing`, `Matrix.symBorderMatrix_mulVec_borderedEigenvector`,
  `Matrix.dotProduct_borderedEigenvector`, `Matrix.eigenvaluesInc_symBorderMatrix_borderedOffDiag`,
  `Matrix.eq_symBorderMatrix_of_eigenvaluesInc_eq`,
  `Matrix.existsUnique_eigenvector_last_pos_of_disjoint`,
  `Matrix.existsUnique_orthonormalBasis_last_pos_of_disjoint`
* `Matrix.exists_symBorderMatrix_inverse_witness_fin_three`

## Formalization notes

None.

## References

* Tomasz Maciążek, Uzy Smilansky, *Can one hear a matrix? Recovering a real symmetric matrix
  from its spectral data*, arXiv:2106.01819 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Topology
open Finset Polynomial

namespace Matrix

/-! ### 1. Bordered Matrix Algebra on `Fin (n + 1)` -/

section ArrowVec

variable {n : ℕ} {R : Type*}

/-- Zero-padded embedding of `a : Fin n → R` into `Fin (n + 1) → R` with final coordinate `0`. -/
def arrowVec [Zero R] (a : Fin n → R) : Fin (n + 1) → R := Fin.snoc a 0

theorem arrowVec_def [Zero R] (a : Fin n → R) : arrowVec a = Fin.snoc a 0 := rfl

@[simp, grind =] theorem arrowVec_castSucc [Zero R] (a : Fin n → R) (i : Fin n) :
    arrowVec a i.castSucc = a i := by simp [arrowVec_def]

@[simp, grind =] theorem arrowVec_last [Zero R] (a : Fin n → R) :
    arrowVec a (Fin.last n) = 0 := by simp [arrowVec_def]

@[simp, grind =] theorem arrowVec_zero [Zero R] : arrowVec (0 : Fin n → R) = 0 := by
  ext i; induction i using Fin.lastCases <;> simp

@[simp] theorem arrowVec_add [AddZeroClass R] (a b : Fin n → R) :
    arrowVec (a + b) = arrowVec a + arrowVec b := by
  ext i; induction i using Fin.lastCases <;> simp

@[simp] theorem arrowVec_smul {α : Type*} [Zero R] [SMulZeroClass α R] (c : α)
    (a : Fin n → R) : arrowVec (c • a) = c • arrowVec a := by
  ext i; induction i using Fin.lastCases <;> simp

@[simp] theorem arrowVec_inj [Zero R] {a b : Fin n → R} :
    arrowVec a = arrowVec b ↔ a = b :=
  ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h i.castSucc, fun h ↦ h ▸ rfl⟩

@[simp, grind =] theorem dotProduct_snoc_snoc [CommSemiring R] (x y : Fin n → R) (c d : R) :
    Fin.snoc x c ⬝ᵥ Fin.snoc y d = x ⬝ᵥ y + c * d := by simp [dotProduct, Fin.sum_univ_castSucc]

@[simp, grind =] theorem dotProduct_arrowVec_snoc [CommSemiring R] (a b : Fin n → R) (c : R) :
    arrowVec a ⬝ᵥ Fin.snoc b c = a ⬝ᵥ b := by simp [arrowVec_def]

@[simp, grind =] theorem dotProduct_snoc_arrowVec [CommSemiring R] (a : Fin n → R) (c : R)
    (b : Fin n → R) : Fin.snoc a c ⬝ᵥ arrowVec b = a ⬝ᵥ b := by simp [arrowVec_def]

end ArrowVec

section SymBorderMatrixBasic

variable {n : ℕ} {R : Type*}

/-- The `(n + 1) × (n + 1)` symmetric-pattern bordered matrix with leading `n × n` block `A`,
off-diagonal border `a`, and `(n, n)` corner `h`. -/
def symBorderMatrix (A : Matrix (Fin n) (Fin n) R) (a : Fin n → R) (h : R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  .of (Fin.snoc (fun i ↦ Fin.snoc (A i) (a i)) (Fin.snoc a h))

theorem symBorderMatrix_def (A : Matrix (Fin n) (Fin n) R) (a : Fin n → R) (h : R) :
    symBorderMatrix A a h = .of (Fin.snoc (fun i ↦ Fin.snoc (A i) (a i)) (Fin.snoc a h)) := rfl

@[simp, grind =] theorem symBorderMatrix_apply_castSucc_castSucc (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) (i j : Fin n) :
    symBorderMatrix A a h i.castSucc j.castSucc = A i j := by simp [symBorderMatrix]

@[simp, grind =] theorem symBorderMatrix_apply_castSucc_last (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) (i : Fin n) :
    symBorderMatrix A a h i.castSucc (Fin.last n) = a i := by simp [symBorderMatrix]

@[simp, grind =] theorem symBorderMatrix_apply_last_castSucc (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) (j : Fin n) :
    symBorderMatrix A a h (Fin.last n) j.castSucc = a j := by simp [symBorderMatrix]

@[simp, grind =] theorem symBorderMatrix_apply_last_last (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) :
    symBorderMatrix A a h (Fin.last n) (Fin.last n) = h := by simp [symBorderMatrix]

@[simp] theorem submatrix_symBorderMatrix_castSucc (A : Matrix (Fin n) (Fin n) R) (a : Fin n → R)
    (h : R) : (symBorderMatrix A a h).submatrix Fin.castSucc Fin.castSucc = A := by ext i j; simp

@[simp] theorem leadingPrincipalSubmatrix_symBorderMatrix (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) :
    (symBorderMatrix A a h).leadingPrincipalSubmatrix (Nat.le_succ n) = A := by
  ext i j; simp only [leadingPrincipalSubmatrix_apply]
  exact symBorderMatrix_apply_castSucc_castSucc A a h i j

@[simp] theorem symBorderMatrix_inj {A B : Matrix (Fin n) (Fin n) R}
    {a b : Fin n → R} {h k : R} :
    symBorderMatrix A a h = symBorderMatrix B b k ↔ A = B ∧ a = b ∧ h = k := by
  refine ⟨fun hEq ↦ ⟨?_, ?_, ?_⟩, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  · ext i j; simpa using congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦
      M i.castSucc j.castSucc) hEq
  · funext i; simpa using congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦
      M i.castSucc (Fin.last n)) hEq
  · simpa using congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) R ↦
      M (Fin.last n) (Fin.last n)) hEq

@[simp] theorem symBorderMatrix_zero [Zero R] :
    symBorderMatrix (0 : Matrix (Fin n) (Fin n) R) (0 : Fin n → R) (0 : R) = 0 := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

@[simp] theorem symBorderMatrix_add [Add R] (A B : Matrix (Fin n) (Fin n) R)
    (a b : Fin n → R) (h k : R) :
    symBorderMatrix A a h + symBorderMatrix B b k =
      symBorderMatrix (A + B) (a + b) (h + k) := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

@[simp] theorem symBorderMatrix_smul {α : Type*} [SMul α R] (c : α)
    (A : Matrix (Fin n) (Fin n) R) (a : Fin n → R) (h : R) :
    c • symBorderMatrix A a h = symBorderMatrix (c • A) (c • a) (c • h) := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

@[simp] theorem transpose_symBorderMatrix (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) : (symBorderMatrix A a h)ᵀ = symBorderMatrix Aᵀ a h := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

@[simp] theorem conjTranspose_symBorderMatrix [Star R] (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) : (symBorderMatrix A a h)ᴴ = symBorderMatrix Aᴴ (star a) (star h) := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

@[simp, grind =] theorem isSymm_symBorderMatrix_iff (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) : (symBorderMatrix A a h).IsSymm ↔ A.IsSymm := by simp [IsSymm]

@[grind =] theorem isHermitian_symBorderMatrix_iff_of_trivialStar [Star R] [TrivialStar R]
    (A : Matrix (Fin n) (Fin n) R) (a : Fin n → R) (h : R) :
    (symBorderMatrix A a h).IsHermitian ↔ A.IsHermitian := by simp [IsHermitian]

/-- Any symmetric `(n + 1) × (n + 1)` matrix is `symBorderMatrix` of its leading `n × n` block,
upper last column, and `(n, n)` corner entry. -/
theorem eq_symBorderMatrix_of_isSymm {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsSymm) :
    M = symBorderMatrix (M.leadingPrincipalSubmatrix (Nat.le_succ n))
      (fun i ↦ M i.castSucc (Fin.last n)) (M (Fin.last n) (Fin.last n)) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp
  · simpa [symBorderMatrix_apply_last_castSucc] using (hM.apply (Fin.last n) _).symm
  · simp
  · simp only [symBorderMatrix_apply_castSucc_castSucc]; rfl

/-- Any Hermitian `(n + 1) × (n + 1)` matrix over a trivial-star ring equals `symBorderMatrix`
of its leading `n × n` block, upper last column, and corner entry. -/
theorem eq_symBorderMatrix_of_isHermitian [Star R] [TrivialStar R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hM : M.IsHermitian) :
    M = symBorderMatrix (M.leadingPrincipalSubmatrix (Nat.le_succ n))
      (fun i ↦ M i.castSucc (Fin.last n)) (M (Fin.last n) (Fin.last n)) :=
  eq_symBorderMatrix_of_isSymm (isHermitian_iff_isSymm.mp hM)

private lemma symBorderMatrix_eq_submatrix_blockBorder (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) :
    symBorderMatrix A a h = (blockBorder A a h).submatrix
      (TauCeti.finSumUnitEquiv n).symm (TauCeti.finSumUnitEquiv n).symm := by
  ext i j; induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

end SymBorderMatrixBasic

section SymBorderMatrixMulVec

variable {n : ℕ} {R : Type*} [CommRing R]

@[simp] theorem symBorderMatrix_mulVec (A : Matrix (Fin n) (Fin n) R) (a : Fin n → R) (h : R)
    (x : Fin n → R) (c : R) :
    symBorderMatrix A a h *ᵥ Fin.snoc x c = Fin.snoc (A *ᵥ x + c • a) (a ⬝ᵥ x + h * c) := by
  ext i
  rw [mulVec, dotProduct, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last => simp [Fin.snoc_castSucc, Fin.snoc_last, dotProduct]
  | cast i' => simp [Fin.snoc_castSucc, Fin.snoc_last, mulVec, dotProduct, mul_comm]

theorem symBorderMatrix_mulVec_init_last (A : Matrix (Fin n) (Fin n) R) (a : Fin n → R) (h : R)
    (w : Fin (n + 1) → R) :
    symBorderMatrix A a h *ᵥ w =
      Fin.snoc (A *ᵥ Fin.init w + w (Fin.last n) • a) (a ⬝ᵥ Fin.init w + h * w (Fin.last n)) := by
  have hw : w = Fin.snoc (Fin.init w) (w (Fin.last n)) := (Fin.snoc_init_self w).symm
  conv_lhs => rw [hw, symBorderMatrix_mulVec]

/-- Rank-two decomposition of `symBorderMatrix A a h` relative to `symBorderMatrix A 0 h`. -/
theorem symBorderMatrix_eq_symBorderMatrix_zero_add (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R)
    (h : R) :
    symBorderMatrix A a h =
      symBorderMatrix A 0 h +
        vecMulVec (Pi.single (Fin.last n) (1 : R)) (arrowVec a) +
        vecMulVec (arrowVec a) (Pi.single (Fin.last n) (1 : R)) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [vecMulVec_apply, (Fin.castSucc_lt_last _).ne]

/-- Rank-two decomposition of `symBorderMatrix A a h` relative to `Matrix.blockSucc A`. -/
theorem symBorderMatrix_eq_blockSucc_add (A : Matrix (Fin n) (Fin n) R) (a : Fin n → R) (h : R) :
    symBorderMatrix A a h =
      blockSucc A +
        (h - 1) • vecMulVec (Pi.single (Fin.last n) (1 : R)) (Pi.single (Fin.last n) (1 : R)) +
        vecMulVec (Pi.single (Fin.last n) (1 : R)) (arrowVec a) +
        vecMulVec (arrowVec a) (Pi.single (Fin.last n) (1 : R)) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [vecMulVec_apply, (Fin.castSucc_lt_last _).ne]

end SymBorderMatrixMulVec

/-! ### 2. Telescopic Trace, Power-Trace, and Determinant Identities -/

section TelescopicIdentities

variable {n : ℕ}

@[simp] theorem trace_symBorderMatrix {R : Type*} [AddCommMonoid R]
  (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) : (symBorderMatrix A a h).trace = A.trace + h := by
  simp [trace, diag, Fin.sum_univ_castSucc]

theorem trace_symBorderMatrix_mul {R : Type*} [CommRing R] (A B : Matrix (Fin n) (Fin n) R)
    (a b : Fin n → R) (h k : R) :
    (symBorderMatrix A a h * symBorderMatrix B b k).trace =
      (A * B).trace + 2 * (a ⬝ᵥ b) + h * k := by
  simp only [trace, diag, Matrix.mul_apply, Fin.sum_univ_castSucc,
    symBorderMatrix_apply_castSucc_castSucc, symBorderMatrix_apply_castSucc_last,
    symBorderMatrix_apply_last_castSucc, symBorderMatrix_apply_last_last]
  have hcross : ∑ x : Fin n, a x * b x = a ⬝ᵥ b := rfl
  have hsum := Finset.sum_add_distrib (f := fun x : Fin n ↦ ∑ y : Fin n, A x y * B y x)
    (g := fun x : Fin n ↦ a x * b x) (s := Finset.univ)
  change (∑ x : Fin n, ((∑ y : Fin n, A x y * B y x) + a x * b x)) +
      ((∑ x : Fin n, a x * b x) + h * k) = _
  rw [hsum, hcross]
  ring

theorem trace_symBorderMatrix_sq {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) :
    (symBorderMatrix A a h ^ 2).trace = (A ^ 2).trace + 2 * (a ⬝ᵥ a) + h ^ 2 := by
  simpa [sq] using trace_symBorderMatrix_mul A A a a h h

theorem trace_symBorderMatrix_cube {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (a : Fin n → R) (h : R) :
    (symBorderMatrix A a h ^ 3).trace =
      (A ^ 3).trace + 3 * h * (a ⬝ᵥ a) + 3 * (a ⬝ᵥ (A *ᵥ a)) + h ^ 3 := by
  let M := symBorderMatrix A a h
  have h11 : ∀ i j : Fin n,
      (M ^ 2) i.castSucc j.castSucc = (A ^ 2 + vecMulVec a a) i j := fun i j ↦ by
    simp [M, sq, Matrix.mul_apply, Fin.sum_univ_castSucc, vecMulVec_apply]
  have h12 : ∀ i : Fin n, (M ^ 2) i.castSucc (Fin.last n) = (A *ᵥ a + h • a) i := fun i ↦ by
    simp [M, sq, Matrix.mul_apply, Fin.sum_univ_castSucc, mulVec, dotProduct, mul_comm]
  have h21 : ∀ j : Fin n, (M ^ 2) (Fin.last n) j.castSucc = (a ᵥ* A + h • a) j := fun j ↦ by
    simp [M, sq, Matrix.mul_apply, Fin.sum_univ_castSucc, vecMul, dotProduct, mul_comm]
  have h22 : (M ^ 2) (Fin.last n) (Fin.last n) = a ⬝ᵥ a + h ^ 2 := by
    simp [M, sq, Matrix.mul_apply, Fin.sum_univ_castSucc, dotProduct]
  have htr : ((M ^ 2) * M).trace =
      ((A ^ 2 + vecMulVec a a) * A).trace +
        (A *ᵥ a + h • a) ⬝ᵥ a + a ⬝ᵥ (a ᵥ* A + h • a) + (a ⬝ᵥ a + h ^ 2) * h := by
    simp only [trace, diag, Matrix.mul_apply, Fin.sum_univ_castSucc, h11, h12, h21, h22,
      dotProduct, M, symBorderMatrix_apply_castSucc_castSucc,
        symBorderMatrix_apply_castSucc_last,
      symBorderMatrix_apply_last_castSucc, symBorderMatrix_apply_last_last]
    have hcm : ∑ x : Fin n, (a ᵥ* A + h • a) x * a x = ∑ i : Fin n, a i * (a ᵥ* A + h • a) i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [Finset.sum_add_distrib]
    rw [hcm]
    ring
  have hvec : (vecMulVec a a * A).trace = a ⬝ᵥ (A *ᵥ a) := by
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have hdot1 : (A *ᵥ a + h • a) ⬝ᵥ a = a ⬝ᵥ (A *ᵥ a) + h * (a ⬝ᵥ a) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hdot2 : a ⬝ᵥ (a ᵥ* A + h • a) = a ⬝ᵥ (A *ᵥ a) + h * (a ⬝ᵥ a) := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_comm a (a ᵥ* A),
      ← dotProduct_mulVec]
  rw [pow_succ M 2, htr, add_mul, trace_add, hvec, hdot1, hdot2, ← pow_succ A 2]
  ring

theorem det_symBorderMatrix {R : Type*} [CommRing R] [DecidableEq (Fin n)]
    {A : Matrix (Fin n) (Fin n) R} (hdet : IsUnit A.det) (a : Fin n → R) (h : R) :
    (symBorderMatrix A a h).det = A.det * (h - a ⬝ᵥ (A⁻¹ *ᵥ a)) := by
  rw [symBorderMatrix_eq_submatrix_blockBorder, det_submatrix_equiv_self, det_blockBorder hdet,
    schurComplementScalar_def]

theorem dotProduct_inv_mulVec_eq_det_symBorderMatrix {K : Type*} [Field K] [DecidableEq (Fin n)]
    {A : Matrix (Fin n) (Fin n) K} (hdet : A.det ≠ 0) (a : Fin n → K) (h : K) :
    a ⬝ᵥ (A⁻¹ *ᵥ a) = h - (symBorderMatrix A a h).det / A.det := by
  rw [det_symBorderMatrix hdet.isUnit, mul_div_cancel_left₀ _ hdet]
  ring

private lemma orthonormalBasis_dotProduct
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    (⇑(b i) : Fin n → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
  rw [← star_trivial ⇑(b j), ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
  exact orthonormal_iff_ite.mp b.orthonormal i j

private lemma sum_dotProduct_smul_orthonormalBasis
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ) :
    ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) • (⇑(b r) : Fin n → ℝ) = a := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  have hsum : ∑ r : Fin n, inner ℝ (b r) x • b r = x := b.sum_repr' x
  have hrepr : ∀ r : Fin n, inner ℝ (b r) x = a ⬝ᵥ ⇑(b r) := fun r ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hlp := congrArg WithLp.ofLp hsum
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hlp
  refine (Finset.sum_congr rfl fun r _ ↦ by rw [hrepr r]).symm.trans hlp

/-- Parseval identity for dot products against an orthonormal basis of
`EuclideanSpace ℝ (Fin n)`. -/
theorem dotProduct_self_eq_sum_orthonormalBasis
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ) :
    a ⬝ᵥ a = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 := by
  conv_lhs => arg 1; rw [← sum_dotProduct_smul_orthonormalBasis b a]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_comm ⇑(b r) a, sq]

/-- Quadratic-form expansion in an orthonormal eigenbasis. -/
theorem dotProduct_mulVec_eq_sum_eigenbasis {M : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, M *ᵥ ⇑(b r) = lam r • ⇑(b r)) (a : Fin n → ℝ) :
    a ⬝ᵥ (M *ᵥ a) = ∑ r : Fin n, lam r * (a ⬝ᵥ ⇑(b r)) ^ 2 := by
  have hM : M *ᵥ a = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) • (lam r • (⇑(b r) : Fin n → ℝ)) := by
    conv_lhs => rw [← sum_dotProduct_smul_orthonormalBasis b a]
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mulVec_smul, hb r]
  rw [hM, dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Spectral expansion of `a ⬝ᵥ (A⁻¹ *ᵥ a)` in an orthonormal eigenbasis when all eigenvalues are
nonzero. -/
theorem dotProduct_inv_mulVec_eq_sum_eigenbasis {A : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : ∀ r, lam r ≠ 0) (a : Fin n → ℝ) :
    IsUnit A.det ∧ a ⬝ᵥ (A⁻¹ *ᵥ a) = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / lam r := by
  have hdet_ne : A.det ≠ 0 := by
    rw [ne_eq, ← exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv, hAv⟩
    apply hv
    rw [← sum_dotProduct_smul_orthonormalBasis b v]
    have hcoeff : ∀ r : Fin n, v ⬝ᵥ ⇑(b r) = 0 := fun r ↦ by
      have hdot := congrArg (fun u : Fin n → ℝ ↦ ⇑(b r) ⬝ᵥ u) hAv
      have hA : A *ᵥ v = ∑ j : Fin n, (v ⬝ᵥ ⇑(b j)) • (lam j • (⇑(b j) : Fin n → ℝ)) := by
        conv_lhs => rw [← sum_dotProduct_smul_orthonormalBasis b v]
        rw [mulVec_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [mulVec_smul, hb j]
      rw [hA, dotProduct_sum, dotProduct_zero] at hdot
      simp only [dotProduct_smul, smul_eq_mul, orthonormalBasis_dotProduct, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right (hlam r)
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hcoeff r, zero_smul]
  have hdet : IsUnit A.det := hdet_ne.isUnit
  have hinv_b : ∀ r, A⁻¹ *ᵥ ⇑(b r) = (lam r)⁻¹ • ⇑(b r) := fun r ↦ by
    have hmul : A *ᵥ (A⁻¹ *ᵥ ⇑(b r)) = A *ᵥ ((lam r)⁻¹ • ⇑(b r)) := by
      rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec, mulVec_smul, hb r, smul_smul,
        inv_mul_cancel₀ (hlam r), one_smul]
    calc A⁻¹ *ᵥ ⇑(b r) = (A⁻¹ * A) *ᵥ (A⁻¹ *ᵥ ⇑(b r)) := by
            rw [nonsing_inv_mul A hdet, one_mulVec]
      _ = A⁻¹ *ᵥ (A *ᵥ ((lam r)⁻¹ • ⇑(b r))) := by rw [← mulVec_mulVec, hmul]
      _ = (lam r)⁻¹ • ⇑(b r) := by rw [mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec]
  refine ⟨hdet, ?_⟩
  rw [dotProduct_mulVec_eq_sum_eigenbasis hinv_b]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [div_eq_mul_inv, mul_comm]

end TelescopicIdentities

/-! ### 3. Hermitian Eigenbasis Projections and Nodal Secular Weights -/

section HermitianEigenbasis

/-- Canonical ascending orthonormal eigenbasis of a Hermitian `Fin n × Fin n` matrix, paired
with `Matrix.IsHermitian.eigenvaluesInc`. -/
noncomputable def IsHermitian.eigenvectorBasisInc {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace).reindex
    ((finCongr (Fintype.card_fin n)).trans Fin.revPerm)

theorem IsHermitian.mulVec_eigenvectorBasisInc {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) :
    A *ᵥ ⇑(hA.eigenvectorBasisInc i) =
      hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) • ⇑(hA.eigenvectorBasisInc i) := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := (finCongr (Fintype.card_fin n)).trans Fin.revPerm
  have hev := congrArg WithLp.ofLp
    ((isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace
      (e.symm i))
  have heig : (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues finrank_euclideanSpace
      (e.symm i) = hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) := by
    change hA.eigenvalues₀ (e.symm i) = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i).rev
    congr 1
    ext
    simp [e]
  simpa only [IsHermitian.eigenvectorBasisInc, OrthonormalBasis.reindex_apply, toLpLin_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), WithLp.ofLp_smul, heig, e] using hev

end HermitianEigenbasis

section SecularIdentities

variable {n : ℕ}

/-- Last-coordinate eigenbasis projection of a bordered eigenpair (`symBorderMatrix A a h *ᵥ w =`
`μ • w`): `(μ - h) * w_last = ∑ r, (a ⬝ᵥ u r) * (Fin.init w ⬝ᵥ u r)`. -/
theorem symBorderMatrix_eigenvector_proj_last {A : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (a : Fin n → ℝ) (h μ : ℝ)
    {w : Fin (n + 1) → ℝ} (hw : symBorderMatrix A a h *ᵥ w = μ • w) :
    (μ - h) * w (Fin.last n) = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) * (Fin.init w ⬝ᵥ ⇑(b r)) := by
  have hlast := congrFun hw (Fin.last n)
  rw [symBorderMatrix_mulVec_init_last, Fin.snoc_last, Pi.smul_apply, smul_eq_mul] at hlast
  have hpar : a ⬝ᵥ Fin.init w = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) * (Fin.init w ⬝ᵥ ⇑(b r)) := by
    conv_lhs => rw [← sum_dotProduct_smul_orthonormalBasis b a]
    rw [sum_dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, dotProduct_comm ⇑(b r) (Fin.init w)]
  linarith

/-- Eigenbasis coordinate relation for a bordered eigenpair when `A.IsHermitian`:
`(μ - lam r) * (Fin.init w ⬝ᵥ u r) = w_last * (a ⬝ᵥ u r)`. -/
theorem symBorderMatrix_eigenvector_proj_init {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (a : Fin n → ℝ) (h μ : ℝ)
    {w : Fin (n + 1) → ℝ} (hw : symBorderMatrix A a h *ᵥ w = μ • w) (r : Fin n) :
    (μ - lam r) * (Fin.init w ⬝ᵥ ⇑(b r)) = w (Fin.last n) * (a ⬝ᵥ ⇑(b r)) := by
  have hinit : A *ᵥ Fin.init w + w (Fin.last n) • a = μ • Fin.init w := by
    funext i
    have hi := congrFun hw i.castSucc
    rw [symBorderMatrix_mulVec_init_last, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul] at hi
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.init] using hi
  have hdot := congrArg (fun u : Fin n → ℝ ↦ ⇑(b r) ⬝ᵥ u) hinit
  have hsymm : Aᵀ = A := (isHermitian_iff_isSymm.mp hA).eq
  have hAu : ⇑(b r) ⬝ᵥ (A *ᵥ Fin.init w) = lam r * (Fin.init w ⬝ᵥ ⇑(b r)) := by
    calc ⇑(b r) ⬝ᵥ (A *ᵥ Fin.init w)
        = (⇑(b r) ᵥ* A) ⬝ᵥ Fin.init w := dotProduct_mulVec _ _ _
      _ = (Aᵀ *ᵥ ⇑(b r)) ⬝ᵥ Fin.init w := by rw [← mulVec_transpose]
      _ = (lam r • ⇑(b r)) ⬝ᵥ Fin.init w := by rw [hsymm, hb r]
      _ = lam r * (Fin.init w ⬝ᵥ ⇑(b r)) := by rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hAu, dotProduct_smul, smul_eq_mul,
    dotProduct_comm ⇑(b r) (Fin.init w), dotProduct_comm ⇑(b r) a] at hdot
  linarith

/-- Any nonzero eigenvector of `symBorderMatrix A a h` whose eigenvalue avoids all eigenvalues of
`A` has nonzero last coordinate. -/
theorem symBorderMatrix_eigenvector_last_ne_zero {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (a : Fin n → ℝ) (h μ : ℝ)
    {w : Fin (n + 1) → ℝ} (hw_ne : w ≠ 0) (hw : symBorderMatrix A a h *ᵥ w = μ • w)
    (hdisj : ∀ r, μ ≠ lam r) : w (Fin.last n) ≠ 0 := by
  intro hzero
  have hinit_coeff : ∀ r : Fin n, Fin.init w ⬝ᵥ ⇑(b r) = 0 := fun r ↦ by
    have hproj := symBorderMatrix_eigenvector_proj_init hA hb a h μ hw r
    rw [hzero, zero_mul, mul_eq_zero] at hproj
    exact hproj.resolve_left (sub_ne_zero.mpr (hdisj r))
  have hinit : Fin.init w = 0 := by
    rw [← sum_dotProduct_smul_orthonormalBasis b (Fin.init w)]
    exact Finset.sum_eq_zero fun r _ ↦ by rw [hinit_coeff r, zero_smul]
  apply hw_ne; rw [← Fin.snoc_init_self w, hinit, hzero]
  ext i; induction i using Fin.lastCases <;> simp

/-- Under spectral disjointness, every bordered eigenpair satisfies the secular equation
`μ - h = ∑ r, (a ⬝ᵥ u r) ^ 2 / (μ - lam r)` and the norm-square formula. -/
theorem symBorderMatrix_secular_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (a : Fin n → ℝ) (h μ : ℝ)
    {w : Fin (n + 1) → ℝ} (hw_ne : w ≠ 0) (hw : symBorderMatrix A a h *ᵥ w = μ • w)
    (hdisj : ∀ r, μ ≠ lam r) :
    (∀ r : Fin n, Fin.init w ⬝ᵥ ⇑(b r) = ((a ⬝ᵥ ⇑(b r)) / (μ - lam r)) * w (Fin.last n)) ∧
      μ - h = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / (μ - lam r) ∧
      w ⬝ᵥ w = w (Fin.last n) ^ 2 * (1 + ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / (μ - lam r) ^ 2) := by
  have hlast_ne := symBorderMatrix_eigenvector_last_ne_zero hA hb a h μ hw_ne hw hdisj
  have hcoord : ∀ r : Fin n,
      Fin.init w ⬝ᵥ ⇑(b r) = ((a ⬝ᵥ ⇑(b r)) / (μ - lam r)) * w (Fin.last n) := fun r ↦ by
    have hproj := symBorderMatrix_eigenvector_proj_init hA hb a h μ hw r
    have hne : μ - lam r ≠ 0 := sub_ne_zero.mpr (hdisj r)
    have hdiv : Fin.init w ⬝ᵥ ⇑(b r) = (w (Fin.last n) * (a ⬝ᵥ ⇑(b r))) / (μ - lam r) :=
      (eq_div_iff hne).mpr (by linarith)
    rw [hdiv]; ring
  refine ⟨hcoord, ?_, ?_⟩
  · have hlast := symBorderMatrix_eigenvector_proj_last (b := b) a h μ hw
    simp_rw [hcoord, show ∀ r : Fin n,
        (a ⬝ᵥ ⇑(b r)) * (((a ⬝ᵥ ⇑(b r)) / (μ - lam r)) * w (Fin.last n)) =
          ((a ⬝ᵥ ⇑(b r)) ^ 2 / (μ - lam r)) * w (Fin.last n) from fun r ↦ by ring,
      ← Finset.sum_mul] at hlast
    exact mul_right_cancel₀ hlast_ne hlast
  · have hwsplit : w ⬝ᵥ w = Fin.init w ⬝ᵥ Fin.init w + w (Fin.last n) ^ 2 := by
      conv_lhs => rw [← Fin.snoc_init_self w]
      rw [dotProduct_snoc_snoc, sq]
    rw [hwsplit, dotProduct_self_eq_sum_orthonormalBasis b (Fin.init w)]
    simp_rw [hcoord, mul_pow, div_pow, ← Finset.sum_mul]
    ring

private lemma sum_mul_nodalErase_eq {lam xiSq : Fin n → ℝ} {z : ℝ} (hz : ∀ r, z ≠ lam r) :
    (∑ r : Fin n, xiSq r * ∏ j ∈ Finset.univ.erase r, (z - lam j)) =
      nodalProd lam z * ∑ r : Fin n, xiSq r / (z - lam r) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← nodalEraseProd_mul_sub lam r z, nodalEraseProd_def]
  have hne : z - lam r ≠ 0 := sub_ne_zero.mpr (hz r)
  field_simp

/-- Polynomial factorization identity associated with the bordered secular equation:
`(X - C h) * nodalPoly lam - ∑ r, C (xiSq r) * nodalErasePoly lam r = nodalPoly mu`. -/
theorem secular_nodalPoly_eq {mu : Fin (n + 1) → ℝ} {lam xiSq : Fin n → ℝ} {h : ℝ}
    (hmu : Function.Injective mu) (hdisj : ∀ k r, mu k ≠ lam r)
    (hsec : ∀ k, mu k - h = ∑ r : Fin n, xiSq r / (mu k - lam r)) :
    (X - C h) * nodalPoly lam -
        ∑ r : Fin n, C (xiSq r) * ∏ j ∈ Finset.univ.erase r, (X - C (lam j)) =
      nodalPoly mu := by
  let P : Polynomial ℝ := (X - C h) * nodalPoly lam -
    ∑ r : Fin n, C (xiSq r) * ∏ j ∈ Finset.univ.erase r, (X - C (lam j))
  have hdeg_tail :
      (∑ r : Fin n, C (xiSq r) * ∏ j ∈ Finset.univ.erase r, (X - C (lam j))).natDegree <
        n + 1 := by
    refine (natDegree_sum_le Finset.univ
      (fun r : Fin n ↦ C (xiSq r) * ∏ j ∈ Finset.univ.erase r, (X - C (lam j)))).trans_lt ?_
    refine (Finset.sup_lt_iff (Nat.zero_lt_succ n)).mpr fun r _ ↦ ?_
    refine (natDegree_C_mul_le (xiSq r) _).trans_lt ?_
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (lam j)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ r)]
  have hlead : ((X - C h) * nodalPoly lam).Monic := (monic_X_sub_C h).mul (nodalPoly_monic lam)
  have hdeg_main : ((X - C h) * nodalPoly lam).natDegree = n + 1 := by
    rw [natDegree_mul (X_sub_C_ne_zero h) (nodalPoly_ne_zero lam), natDegree_X_sub_C,
      natDegree_nodalPoly]
    ring
  have hP_monic : P.Monic := hlead.sub_of_left <| by
    rw [degree_eq_natDegree hlead.ne_zero, hdeg_main]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hdeg_tail)
  have hP_deg : P.natDegree = n + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (hdeg_main ▸ hdeg_tail), hdeg_main]
  have hroots : ∀ k : Fin (n + 1), P.IsRoot (mu k) := fun k ↦ by
    rw [IsRoot.def]
    simp only [P, eval_sub, eval_mul, eval_X, eval_C, eval_finsetSum, eval_prod, nodalPoly_eval]
    rw [sum_mul_nodalErase_eq (hdisj k), ← hsec k]
    ring
  have hdiv : nodalPoly mu ∣ P := by
    rw [nodalPoly_def]
    exact Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hab ↦ pairwise_coprime_X_sub_C hmu hab)
      fun k _ ↦ dvd_iff_isRoot.mpr (hroots k)
  rcases hdiv with ⟨Q, hQ⟩
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP_monic.ne_zero (by simpa [h0] using hQ)
  have hQ_deg : Q.natDegree = 0 := by
    have := congrArg natDegree hQ
    rw [hP_deg, natDegree_mul (nodalPoly_ne_zero mu) hQ_ne, natDegree_nodalPoly] at this
    omega
  have hQ_monic : Q.Monic := (nodalPoly_monic mu).of_mul_monic_left (hQ ▸ hP_monic)
  have hQ_one : Q = 1 := by
    have hc : Q.coeff 0 = 1 := by simpa [hQ_deg] using hQ_monic.coeff_natDegree
    rw [eq_C_of_natDegree_eq_zero hQ_deg, hc, map_one]
  simpa [hQ_one] using hQ

/-- Trace consistency identity from the secular equation: `h = ∑ k, mu k - ∑ r, lam r`. -/
theorem sum_secular_eq {mu : Fin (n + 1) → ℝ} {lam xiSq : Fin n → ℝ} {h : ℝ}
    (hmu : Function.Injective mu) (hdisj : ∀ k r, mu k ≠ lam r)
    (hsec : ∀ k, mu k - h = ∑ r : Fin n, xiSq r / (mu k - lam r)) :
    h = ∑ k : Fin (n + 1), mu k - ∑ r : Fin n, lam r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := hsec 0
    simp only [Fin.sum_univ_zero] at h0
    rw [Fin.sum_univ_one]; simp only [Fin.sum_univ_zero]; linarith
  have hpoly := secular_nodalPoly_eq hmu hdisj hsec
  have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff n) hpoly
  have htail_coeff :
      (∑ r : Fin n, C (xiSq r) * ∏ j ∈ Finset.univ.erase r, (X - C (lam j))).coeff n = 0 := by
    refine coeff_eq_zero_of_natDegree_lt ?_
    refine (natDegree_sum_le Finset.univ
      (fun r : Fin n ↦ C (xiSq r) * ∏ j ∈ Finset.univ.erase r, (X - C (lam j)))).trans_lt ?_
    refine (Finset.sup_lt_iff hn).mpr fun r _ ↦ (natDegree_C_mul_le (xiSq r) _).trans_lt ?_
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (lam j)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ r), Nat.sub_lt hn Nat.one_pos]
  have hcoeff_prod : ∀ {m : ℕ} (t : Fin m → ℝ) (hm : 0 < m),
      (nodalPoly t).coeff (m - 1) = -∑ i : Fin m, t i := by
    intro m t hm
    induction m with
    | zero => omega
    | succ p ih =>
      rw [nodalPoly_def, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      change ((nodalPoly (Fin.init t)) * (X - C (t (Fin.last p)))).coeff p =
        -(∑ i : Fin p, t i.castSucc + t (Fin.last p))
      cases p with
      | zero => simp [nodalPoly_zero]
      | succ q =>
        rw [coeff_mul_X_sub_C]
        have hmon := (nodalPoly_monic (Fin.init t)).coeff_natDegree
        rw [natDegree_nodalPoly] at hmon
        have hih := ih (Fin.init t) (Nat.succ_pos q)
        simp only [Nat.add_sub_cancel] at hih ⊢
        rw [hih, hmon]
        dsimp only [Fin.init]
        ring
  have hmu_coeff := hcoeff_prod mu (Nat.succ_pos n)
  simp only [Nat.add_sub_cancel] at hmu_coeff
  rw [coeff_sub, htail_coeff, sub_zero, hmu_coeff] at hcoeff
  have hmul_coeff : ((X - C h) * nodalPoly lam).coeff n =
      (nodalPoly lam).coeff (n - 1) - h * (nodalPoly lam).coeff n := by
    have hm : (nodalPoly lam * (X - C h)).coeff (n - 1 + 1) =
        (nodalPoly lam).coeff (n - 1) - (nodalPoly lam).coeff (n - 1 + 1) * h :=
      coeff_mul_X_sub_C
    rw [Nat.sub_add_cancel hn] at hm
    rw [mul_comm, hm]; ring
  have hmon := (nodalPoly_monic lam).coeff_natDegree
  rw [natDegree_nodalPoly] at hmon
  rw [hmul_coeff, hcoeff_prod lam hn, hmon] at hcoeff
  linarith

private lemma nodalProd_init_mul_sub_last {mu : Fin (n + 1) → ℝ} (r : ℝ) :
    (r - mu (Fin.last n)) * nodalProd (Fin.init mu) r = nodalProd mu r := by
  simp only [nodalProd_def, Fin.prod_univ_castSucc]
  have hinit : (fun i : Fin n ↦ r - Fin.init mu i) = fun i : Fin n ↦ r - mu i.castSucc := rfl
  rw [hinit, mul_comm]

/-- Gow nodal formula for the squared weights in a bordered secular equation:
`xiSq r = -(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))`. -/
theorem secular_sq_coeff_eq_neg_nodalProd {mu : Fin (n + 1) → ℝ} {lam xiSq : Fin n → ℝ} {h : ℝ}
    (hlam : Function.Injective lam) (hmu : Function.Injective mu) (hdisj : ∀ k r, mu k ≠ lam r)
    (hsec : ∀ k, mu k - h = ∑ r : Fin n, xiSq r / (mu k - lam r)) (r : Fin n) :
    xiSq r = -(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)) := by
  let x : Fin n → ℝ := Fin.init mu
  have hx : Function.Injective x := fun i j hij ↦ Fin.castSucc_injective n (hmu hij)
  have hxy : ∀ i j, x i - lam j ≠ 0 := fun i j ↦ sub_ne_zero.mpr (hdisj i.castSucc j)
  have hh : h = (∑ k : Fin n, x k + mu (Fin.last n)) - ∑ k : Fin n, lam k := by
    rw [sum_secular_eq hmu hdisj hsec, Fin.sum_univ_castSucc]; rfl
  let C : Matrix (Fin n) (Fin n) ℝ := cauchySubMatrix x lam
  have hmul : C *ᵥ xiSq = fun i ↦ x i - h := by
    ext i
    simp only [C, mulVec, dotProduct, cauchySubMatrix_apply, inv_eq_one_div]
    calc ∑ j : Fin n, 1 / (x i - lam j) * xiSq j
        = ∑ j : Fin n, xiSq j / (x i - lam j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [one_div_mul_eq_div]
      _ = x i - h := (hsec i.castSucc).symm
  have hinv : xiSq = C⁻¹ *ᵥ (fun i ↦ x i - h) := by
    rw [← hmul, mulVec_mulVec, inv_cauchySubMatrix hx hlam hxy,
      invCauchySubMatrix_mul_cauchySubMatrix hx hlam hxy, one_mulVec]
  have hr := congrFun hinv r
  simp only [mulVec, dotProduct] at hr
  have hsum := sum_inv_cauchySubMatrix_row_mul_sub_succ hx hlam hxy r (mu (Fin.last n))
  simp only [← hh] at hsum
  rw [hr, hsum, nodalProd_init_mul_sub_last (lam r)]

/-- Exact nodal product identity for the squared eigenvector normalization sum:
`1 + ∑ r, xiSq r / (mu k - lam r) ^ 2 = nodalEraseProd mu k (mu k) / nodalProd lam (mu k)`. -/
theorem one_add_sum_secular_sq_eq {mu : Fin (n + 1) → ℝ} {lam xiSq : Fin n → ℝ} {h : ℝ}
    (hmu : Function.Injective mu) (hdisj : ∀ k r, mu k ≠ lam r)
    (hsec : ∀ k, mu k - h = ∑ r : Fin n, xiSq r / (mu k - lam r)) (k : Fin (n + 1)) :
    1 + ∑ r : Fin n, xiSq r / (mu k - lam r) ^ 2 =
      nodalEraseProd mu k (mu k) / nodalProd lam (mu k) := by
  have hpoly := secular_nodalPoly_eq hmu hdisj hsec
  let g : ℝ → ℝ := fun z ↦ 1 + ∑ r : Fin n, xiSq r / ((z - lam r) * (mu k - lam r))
  let f : ℝ → ℝ := fun z ↦ nodalEraseProd mu k z / nodalProd lam z
  have hg_cont : ContinuousAt g (mu k) :=
    continuousAt_const.add (tendsto_finsetSum Finset.univ fun r _ ↦ continuousAt_const.div
      ((continuousAt_id.sub continuousAt_const).mul continuousAt_const)
      (mul_ne_zero (sub_ne_zero.mpr (hdisj k r)) (sub_ne_zero.mpr (hdisj k r))))
  have hf_cont : ContinuousAt f (mu k) := ContinuousAt.div
    (tendsto_finsetProd (Finset.univ.erase k) fun _ _ ↦ continuousAt_id.sub continuousAt_const)
    (tendsto_finsetProd Finset.univ fun _ _ ↦ continuousAt_id.sub continuousAt_const)
    (nodalProd_ne_zero fun r ↦ sub_ne_zero.mpr (hdisj k r))
  have hev : ∀ᶠ z in 𝓝[≠] (mu k), g z = f z := by
    have havoid : ∀ r : Fin n, ∀ᶠ z in 𝓝 (mu k), z ≠ lam r := fun r ↦
      isOpen_ne.eventually_mem (hdisj k r)
    have hself : ∀ᶠ z in 𝓝[≠] (mu k), z ≠ mu k :=
      eventually_nhdsWithin_of_forall fun _ hz ↦ hz
    have hall : ∀ᶠ z in 𝓝[≠] (mu k), z ≠ mu k ∧ ∀ r : Fin n, z ≠ lam r :=
      hself.and ((Filter.eventually_all.mpr havoid).filter_mono nhdsWithin_le_nhds)
    refine hall.mono fun z ⟨hz_mu, hz_lam⟩ ↦ ?_
    have hev_z := congrArg (eval z) hpoly
    simp only [eval_sub, eval_mul, eval_X, eval_C, eval_finsetSum, eval_prod,
      nodalPoly_eval] at hev_z
    have hlam_ne : nodalProd lam z ≠ 0 := nodalProd_ne_zero fun r ↦ sub_ne_zero.mpr (hz_lam r)
    have hzmu_ne : z - mu k ≠ 0 := sub_ne_zero.mpr hz_mu
    have hmul_eq : (z - mu k) * (g z * nodalProd lam z) = nodalProd mu z := by
      have hg_expand : (z - mu k) * g z =
          (z - h) - ∑ r : Fin n, xiSq r / (z - lam r) := by
        have hdiff : ∑ r : Fin n, xiSq r / (z - lam r) -
            ∑ r : Fin n, xiSq r / (mu k - lam r) =
            -(z - mu k) * ∑ r : Fin n, xiSq r / ((z - lam r) * (mu k - lam r)) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have h1 : z - lam r ≠ 0 := sub_ne_zero.mpr (hz_lam r)
          have h2 : mu k - lam r ≠ 0 := sub_ne_zero.mpr (hdisj k r)
          field_simp; ring
        have hsub_mu := hsec k
        simp only [g]
        linarith
      calc (z - mu k) * (g z * nodalProd lam z)
          = ((z - mu k) * g z) * nodalProd lam z := by ring
        _ = ((z - h) - ∑ r : Fin n, xiSq r / (z - lam r)) * nodalProd lam z := by rw [hg_expand]
        _ = (z - h) * nodalProd lam z - nodalProd lam z * ∑ r : Fin n, xiSq r / (z - lam r) := by
            ring
        _ = nodalProd mu z := by rw [← sum_mul_nodalErase_eq hz_lam]; exact hev_z
    have hcancel := mul_left_cancel₀ hzmu_ne (hmul_eq.trans (nodalEraseProd_mul_sub mu k z).symm)
    exact (eq_div_iff hlam_ne).mpr hcancel
  have heq := tendsto_nhds_unique ((hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    hf_cont.continuousWithinAt
  simpa only [g, f, sq] using heq

/-- Closed-form squared final coordinate of a normalized bordered eigenvector (repaired Eq (310)
with denominator product over `Finset.univ.erase k` on `Fin (n + 1)`):
`w (Fin.last n) ^ 2 = nodalProd lam (mu k) / nodalEraseProd mu k (mu k)`. -/
theorem symBorderMatrix_eigenvector_last_sq_eq {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (hmu : Function.Injective mu) (hdisj : ∀ j r, mu j ≠ lam r)
    (heig : ∀ j, ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ symBorderMatrix A a h *ᵥ v = mu j • v)
    {k : Fin (n + 1)} {w : Fin (n + 1) → ℝ} (hw_norm : w ⬝ᵥ w = 1)
    (hw : symBorderMatrix A a h *ᵥ w = mu k • w) :
    w (Fin.last n) ^ 2 = nodalProd lam (mu k) / nodalEraseProd mu k (mu k) := by
  have hsec : ∀ j, mu j - h = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / (mu j - lam r) := fun j ↦ by
    obtain ⟨v, hv_ne, hv_eq⟩ := heig j
    exact (symBorderMatrix_secular_eq hA hb a h (mu j) hv_ne hv_eq (hdisj j)).2.1
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
  have hwn := (symBorderMatrix_secular_eq hA hb a h (mu k) hw_ne hw (hdisj k)).2.2
  have hsum := one_add_sum_secular_sq_eq hmu hdisj hsec k
  rw [hw_norm, hsum] at hwn
  have hne : nodalEraseProd mu k (mu k) ≠ 0 := nodalEraseProd_self_ne_zero hmu k
  have hlam : nodalProd lam (mu k) ≠ 0 := nodalProd_ne_zero fun r ↦ sub_ne_zero.mpr (hdisj k r)
  rw [eq_div_iff hne]
  have hwn' := congrArg (· * nodalProd lam (mu k)) hwn
  field_simp [hlam, hne] at hwn' ⊢
  linarith

end SecularIdentities

/-! ### 4. Constructive One-Step Inverse Spectral Reconstruction -/

section InverseStep

variable {n : ℕ}

/-- Diagonal corner entry `h = ∑ k, μ k - ∑ r, λ r` determined by submatrix spectrum `λ` and
target spectrum `μ`. -/
def borderedDiag (lam : Fin n → ℝ) (mu : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k : Fin (n + 1), mu k - ∑ r : Fin n, lam r

theorem borderedDiag_def (lam : Fin n → ℝ) (mu : Fin (n + 1) → ℝ) :
    borderedDiag lam mu = ∑ k : Fin (n + 1), mu k - ∑ r : Fin n, lam r := rfl

/-- Off-diagonal border vector constructed from an orthonormal eigenbasis `b`, submatrix spectrum
`lam`, target spectrum `mu`, and orthant signs `s`. -/
noncomputable def borderedOffDiag
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (mu : Fin (n + 1) → ℝ) (s : Fin n → ℝ) : Fin n → ℝ :=
  ∑ r : Fin n,
    (s r * Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)))) • ⇑(b r)

theorem borderedOffDiag_def
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (mu : Fin (n + 1) → ℝ) (s : Fin n → ℝ) :
    borderedOffDiag b lam mu s =
      ∑ r : Fin n,
        (s r * Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)))) • ⇑(b r) := rfl

@[simp] theorem borderedOffDiag_dotProduct
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (mu : Fin (n + 1) → ℝ) (s : Fin n → ℝ) (r : Fin n) :
    borderedOffDiag b lam mu s ⬝ᵥ ⇑(b r) =
      s r * Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))) := by
  rw [borderedOffDiag_def, sum_dotProduct]
  simp only [smul_dotProduct, smul_eq_mul, orthonormalBasis_dotProduct, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Canonical unit eigenvector with nonnegative final coordinate for the reconstructed bordered
matrix at target eigenvalue `mu k`. -/
noncomputable def borderedEigenvector
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (mu : Fin (n + 1) → ℝ) (s : Fin n → ℝ) (k : Fin (n + 1)) :
    Fin (n + 1) → ℝ :=
  let wLast := Real.sqrt (nodalProd lam (mu k) / nodalEraseProd mu k (mu k))
  let a := borderedOffDiag b lam mu s
  Fin.snoc (∑ r : Fin n, ((a ⬝ᵥ ⇑(b r)) / (mu k - lam r) * wLast) • ⇑(b r)) wLast

theorem borderedEigenvector_def
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (mu : Fin (n + 1) → ℝ) (s : Fin n → ℝ) (k : Fin (n + 1)) :
    borderedEigenvector b lam mu s k =
      let wLast := Real.sqrt (nodalProd lam (mu k) / nodalEraseProd mu k (mu k))
      let a := borderedOffDiag b lam mu s
      Fin.snoc (∑ r : Fin n, ((a ⬝ᵥ ⇑(b r)) / (mu k - lam r) * wLast) • ⇑(b r)) wLast := rfl

@[simp] theorem borderedEigenvector_last
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (mu : Fin (n + 1) → ℝ) (s : Fin n → ℝ) (k : Fin (n + 1)) :
    borderedEigenvector b lam mu s k (Fin.last n) =
      Real.sqrt (nodalProd lam (mu k) / nodalEraseProd mu k (mu k)) := by
  simp [borderedEigenvector_def]

@[simp] theorem borderedEigenvector_init
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (lam : Fin n → ℝ) (mu : Fin (n + 1) → ℝ) (s : Fin n → ℝ) (k : Fin (n + 1)) :
    Fin.init (borderedEigenvector b lam mu s k) =
      ∑ r : Fin n,
        ((borderedOffDiag b lam mu s ⬝ᵥ ⇑(b r)) / (mu k - lam r) *
          Real.sqrt (nodalProd lam (mu k) / nodalEraseProd mu k (mu k))) • ⇑(b r) := by
  simp [borderedEigenvector_def]

private lemma ne_of_interlacing {lam : Fin n → ℝ} {mu : Fin (n + 1) → ℝ}
    (hmu : StrictMono mu) (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    (k : Fin (n + 1)) (r : Fin n) : mu k ≠ lam r := by
  rcases le_or_gt k.val r.val with hle | hgt
  · exact ((hmu.monotone (show k ≤ r.castSucc from hle)).trans_lt (hinter r).1).ne
  · exact ((hinter r).2.trans_le (hmu.monotone (show r.succ ≤ k from hgt))).ne'

private lemma prod_filter_sign_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hne : ∀ x ∈ s, f x ≠ 0) :
    ∃ p > 0, ∏ x ∈ s, f x = (-1 : ℝ) ^ (s.filter fun x ↦ f x < 0).card * p := by
  classical
  let t := s.filter fun x ↦ f x < 0
  let u := s.filter fun x ↦ ¬ f x < 0
  have htu : ∏ x ∈ s, f x = (∏ x ∈ t, f x) * (∏ x ∈ u, f x) :=
    (Finset.prod_filter_mul_prod_filter_not s (fun x ↦ f x < 0) f).symm
  have ht : ∏ x ∈ t, f x = (-1 : ℝ) ^ t.card * ∏ x ∈ t, (-f x) := by
    calc ∏ x ∈ t, f x = ∏ x ∈ t, ((-1 : ℝ) * (-f x)) :=
          Finset.prod_congr rfl fun x _ ↦ by ring
      _ = (-1 : ℝ) ^ t.card * ∏ x ∈ t, (-f x) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hp1 : 0 < ∏ x ∈ t, (-f x) :=
    Finset.prod_pos fun x hx ↦ neg_pos.mpr (Finset.mem_filter.mp hx).2
  have hp2 : 0 < ∏ x ∈ u, f x := Finset.prod_pos fun x hx ↦ by
    have hmem := Finset.mem_filter.mp hx
    exact lt_of_le_of_ne (not_lt.mp hmem.2) (hne x hmem.1).symm
  refine ⟨(∏ x ∈ t, (-f x)) * (∏ x ∈ u, f x), mul_pos hp1 hp2, ?_⟩
  rw [htu, ht, mul_assoc]

/-- Under strict interlacing, the nodal squared projection weight
`-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))` is strictly positive for every `r`. -/
theorem nodalProd_div_nodalEraseProd_neg_pos {lam : Fin n → ℝ} {mu : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ) (r : Fin n) :
    0 < -(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)) := by
  have hne_mu : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), lam r - mu k ≠ 0 :=
    fun k _ ↦ sub_ne_zero.mpr (ne_of_interlacing hmu hinter k r).symm
  have hne_lam : ∀ j ∈ Finset.univ.erase r, lam r - lam j ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr fun hEq ↦ (Finset.mem_erase.mp hj).1 (hlam.injective hEq).symm
  obtain ⟨p1, hp1, hP1⟩ := prod_filter_sign_eq Finset.univ (fun k ↦ lam r - mu k) hne_mu
  obtain ⟨p2, hp2, hP2⟩ := prod_filter_sign_eq (Finset.univ.erase r) (fun j ↦ lam r - lam j) hne_lam
  have hfilt1 : (Finset.univ.filter fun k : Fin (n + 1) ↦ lam r - mu k < 0) =
      Finset.Ioi r.castSucc := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_neg, Finset.mem_Ioi,
      Fin.lt_def, Fin.val_castSucc]
    constructor
    · intro hlt
      by_contra hle
      have : mu k ≤ mu r.castSucc := hmu.monotone (not_lt.mp hle)
      linarith [(hinter r).1]
    · intro hlt
      exact (hinter r).2.trans_le (hmu.monotone (show r.succ ≤ k from hlt))
  have hfilt2 : ((Finset.univ.erase r).filter fun j : Fin n ↦ lam r - lam j < 0) =
      Finset.Ioi r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, sub_neg,
      Finset.mem_Ioi, hlam.lt_iff_lt]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
  have hcard1 : (Finset.Ioi r.castSucc).card = (Finset.Ioi r).card + 1 := by
    rw [Fin.card_Ioi, Fin.card_Ioi]
    simp only [Fin.val_castSucc]
    have hr : r.val < n := r.isLt
    omega
  rw [nodalProd_def, nodalEraseProd_def, hP1, hP2, hfilt1, hfilt2, hcard1, pow_succ']
  have hpow : (-1 : ℝ) ^ (Finset.Ioi r).card ≠ 0 := pow_ne_zero _ (by norm_num)
  calc -(((-1 : ℝ) * (-1 : ℝ) ^ (Finset.Ioi r).card * p1) /
        ((-1 : ℝ) ^ (Finset.Ioi r).card * p2))
      = p1 / p2 := by field_simp [hpow]
    _ > 0 := div_pos hp1 hp2

/-- Under strict interlacing, the nodal final-coordinate squared weight
`nodalProd lam (mu k) / nodalEraseProd mu k (mu k)` is strictly positive for every `k`. -/
theorem nodalProd_div_nodalEraseProd_last_pos {lam : Fin n → ℝ} {mu : Fin (n + 1) → ℝ}
    (hmu : StrictMono mu) (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    (k : Fin (n + 1)) :
    0 < nodalProd lam (mu k) / nodalEraseProd mu k (mu k) := by
  have hne_lam : ∀ r ∈ (Finset.univ : Finset (Fin n)), mu k - lam r ≠ 0 :=
    fun r _ ↦ sub_ne_zero.mpr (ne_of_interlacing hmu hinter k r)
  have hne_mu : ∀ j ∈ Finset.univ.erase k, mu k - mu j ≠ 0 := fun j hj ↦
    sub_ne_zero.mpr fun hEq ↦ (Finset.mem_erase.mp hj).1 (hmu.injective hEq).symm
  obtain ⟨p1, hp1, hP1⟩ := prod_filter_sign_eq Finset.univ (fun r ↦ mu k - lam r) hne_lam
  obtain ⟨p2, hp2, hP2⟩ := prod_filter_sign_eq (Finset.univ.erase k) (fun j ↦ mu k - mu j) hne_mu
  let t1 : Finset (Fin n) := Finset.univ.filter fun r ↦ mu k - lam r < 0
  let t2 : Finset (Fin (n + 1)) := Finset.Ioi k
  have ht1 : ∀ r : Fin n, r ∈ t1 ↔ k.val ≤ r.val := fun r ↦ by
    simp only [t1, Finset.mem_filter, Finset.mem_univ, true_and, sub_neg]
    constructor
    · intro hlt
      by_contra hgt
      have : lam r < mu r.succ := (hinter r).2
      have : mu r.succ ≤ mu k := hmu.monotone (show r.succ ≤ k from not_le.mp hgt)
      linarith
    · intro hle
      exact (hmu.monotone (show k ≤ r.castSucc from hle)).trans_lt (hinter r).1
  have hfilt2 : ((Finset.univ.erase k).filter fun j : Fin (n + 1) ↦ mu k - mu j < 0) = t2 := by
    ext j
    simp only [t2, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, sub_neg,
      Finset.mem_Ioi, hmu.lt_iff_lt]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩
  have hcard : t1.card = t2.card := by
    refine Finset.card_bij (fun (r : Fin n) _ ↦ r.succ)
      (fun r hr ↦ Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by
        rw [Fin.val_succ]; exact Nat.lt_succ_of_le ((ht1 r).mp hr))))
      (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
      (fun j hj ↦ ?_)
    have hj_lt : k.val < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    exact ⟨⟨j.val - 1, by omega⟩, (ht1 _).mpr (by dsimp; omega), Fin.ext (by dsimp; omega)⟩
  have ht1_eq : (Finset.univ.filter fun r : Fin n ↦ mu k - lam r < 0) = t1 := rfl
  rw [nodalProd_def, nodalEraseProd_def, hP1, hP2, ht1_eq, hfilt2, hcard]
  have hpow : (-1 : ℝ) ^ t2.card ≠ 0 := pow_ne_zero _ (by norm_num)
  calc ((-1 : ℝ) ^ t2.card * p1) / ((-1 : ℝ) ^ t2.card * p2)
      = p1 / p2 := by field_simp [hpow]
    _ > 0 := div_pos hp1 hp2

/-- Cauchy consistency for the nodal weights: under injectivity and spectral disjointness, the
nodal secular equation holds at all `k : Fin (n + 1)`, including `k = last n`. -/
theorem secular_consistency_of_interlacing {lam : Fin n → ℝ} {mu : Fin (n + 1) → ℝ}
    (hlam : Function.Injective lam) (hmu : Function.Injective mu)
    (hdisj : ∀ k r, mu k ≠ lam r) (k : Fin (n + 1)) :
    mu k - borderedDiag lam mu =
      ∑ r : Fin n, -(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)) / (mu k - lam r) := by
  let x : Fin n → ℝ := Fin.init mu
  have hx : Function.Injective x := fun i j hij ↦ Fin.castSucc_injective n (hmu hij)
  have hxy : ∀ i j, x i - lam j ≠ 0 := fun i j ↦ sub_ne_zero.mpr (hdisj i.castSucc j)
  let h : ℝ := borderedDiag lam mu
  let C : Matrix (Fin n) (Fin n) ℝ := cauchySubMatrix x lam
  let xiSq : Fin n → ℝ := fun r ↦ -(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))
  have hh : h = (∑ i : Fin n, x i + mu (Fin.last n)) - ∑ r : Fin n, lam r := by
    simp only [h, borderedDiag_def, Fin.sum_univ_castSucc]; rfl
  have hxi : xiSq = C⁻¹ *ᵥ (fun j ↦ x j - h) := by
    ext r
    have hsum := sum_inv_cauchySubMatrix_row_mul_sub_succ hx hlam hxy r (mu (Fin.last n))
    simp only [← hh] at hsum
    rw [mulVec, dotProduct, hsum, nodalProd_init_mul_sub_last (lam r)]
  induction k using Fin.lastCases with
  | last =>
    have hcons := sum_sum_inv_cauchySubMatrix_consistency hx hlam hxy
      (fun r ↦ sub_ne_zero.mpr (hdisj (Fin.last n) r))
    simp only [← hh] at hcons
    rw [← hcons]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr : ∑ j : Fin n, (cauchySubMatrix x lam)⁻¹ r j * (x j - h) = xiSq r := by
      simpa only [C, mulVec, dotProduct] using (congrFun hxi r).symm
    change ∑ j : Fin n, (mu (Fin.last n) - lam r)⁻¹ * (cauchySubMatrix x lam)⁻¹ r j * (x j - h) =
      xiSq r / (mu (Fin.last n) - lam r)
    rw [div_eq_inv_mul, ← hr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  | cast k' =>
    have hmul : C *ᵥ xiSq = fun j ↦ x j - h := by
      rw [hxi, mulVec_mulVec, inv_cauchySubMatrix hx hlam hxy,
        cauchySubMatrix_mul_invCauchySubMatrix hx hlam hxy, one_mulVec]
    have hk := congrFun hmul k'
    simp only [C, mulVec, dotProduct, cauchySubMatrix_apply] at hk
    change x k' - h = ∑ r : Fin n, xiSq r / (x k' - lam r)
    rw [← hk]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [div_eq_mul_inv, mul_comm]

private lemma borderedOffDiag_dotProduct_sq
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → ℝ} {mu : Fin (n + 1) → ℝ} {s : Fin n → ℝ}
    (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    (hs : ∀ r, s r ^ 2 = 1) (r : Fin n) :
    (borderedOffDiag b lam mu s ⬝ᵥ ⇑(b r)) ^ 2 =
      -(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)) := by
  have hpos := nodalProd_div_nodalEraseProd_neg_pos hlam hmu hinter r
  rw [borderedOffDiag_dotProduct, mul_pow, hs r, one_mul, Real.sq_sqrt hpos.le]

/-- Each canonical `Matrix.borderedEigenvector` is a `mu k`-eigenvector of
`symBorderMatrix A (borderedOffDiag b lam mu s) (borderedDiag lam mu)`. -/
theorem symBorderMatrix_mulVec_borderedEigenvector {A : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) {mu : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) (k : Fin (n + 1)) :
    symBorderMatrix A (borderedOffDiag b lam mu s) (borderedDiag lam mu) *ᵥ
        borderedEigenvector b lam mu s k =
      mu k • borderedEigenvector b lam mu s k := by
  let a := borderedOffDiag b lam mu s
  let h := borderedDiag lam mu
  let wLast := Real.sqrt (nodalProd lam (mu k) / nodalEraseProd mu k (mu k))
  let v : Fin n → ℝ := ∑ r : Fin n, ((a ⬝ᵥ ⇑(b r)) / (mu k - lam r) * wLast) • ⇑(b r)
  change symBorderMatrix A a h *ᵥ Fin.snoc v wLast = mu k • Fin.snoc v wLast
  have hsmul : mu k • Fin.snoc v wLast = Fin.snoc (mu k • v) (mu k * wLast) := by
    ext i; induction i using Fin.lastCases <;> simp
  rw [symBorderMatrix_mulVec, hsmul]
  congr 1
  · have ha_sum : a = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) • (⇑(b r) : Fin n → ℝ) :=
      (sum_dotProduct_smul_orthonormalBasis b a).symm
    have hAv : A *ᵥ v =
        ∑ r : Fin n, (lam r * ((a ⬝ᵥ ⇑(b r)) / (mu k - lam r) * wLast)) • ⇑(b r) := by
      simp only [v, mulVec_sum, mulVec_smul, hb, smul_smul]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm (lam r)]
    rw [hAv]
    conv_lhs => arg 2; rw [ha_sum, Finset.smul_sum]
    rw [← Finset.sum_add_distrib, show mu k • v =
      ∑ r : Fin n, (mu k * ((a ⬝ᵥ ⇑(b r)) / (mu k - lam r) * wLast)) • ⇑(b r) by
      simp only [v, Finset.smul_sum, smul_smul]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, ← add_smul]
    congr 1
    have hne : mu k - lam r ≠ 0 := sub_ne_zero.mpr (ne_of_interlacing hmu hinter k r)
    field_simp
    ring
  · have hav : a ⬝ᵥ v = (∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / (mu k - lam r)) * wLast := by
      simp only [v, dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hsec := secular_consistency_of_interlacing hlam.injective hmu.injective
      (ne_of_interlacing hmu hinter) k
    have hsq : ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / (mu k - lam r) = mu k - h := by
      dsimp only [a]
      simp_rw [borderedOffDiag_dotProduct_sq hlam hmu hinter hs]
      exact hsec.symm
    rw [hav, hsq]
    ring

/-- The canonical vectors `Matrix.borderedEigenvector b lam mu s k` (`k : Fin (n + 1)`) form an
orthonormal family under strict interlacing. -/
theorem dotProduct_borderedEigenvector
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    {mu : Fin (n + 1) → ℝ} (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) (j k : Fin (n + 1)) :
    borderedEigenvector b lam mu s j ⬝ᵥ borderedEigenvector b lam mu s k =
      if j = k then 1 else 0 := by
  let a := borderedOffDiag b lam mu s
  let wj := Real.sqrt (nodalProd lam (mu j) / nodalEraseProd mu j (mu j))
  let wk := Real.sqrt (nodalProd lam (mu k) / nodalEraseProd mu k (mu k))
  have hsplit : borderedEigenvector b lam mu s j ⬝ᵥ borderedEigenvector b lam mu s k =
      wj * wk * (1 + ∑ r : Fin n,
        (a ⬝ᵥ ⇑(b r)) ^ 2 / ((mu j - lam r) * (mu k - lam r))) := by
    simp only [borderedEigenvector_def, dotProduct_snoc_snoc]
    have hdot_v :
        (∑ r : Fin n, ((a ⬝ᵥ ⇑(b r)) / (mu j - lam r) * wj) • ⇑(b r)) ⬝ᵥ
          (∑ t : Fin n, ((a ⬝ᵥ ⇑(b t)) / (mu k - lam t) * wk) • ⇑(b t)) =
          wj * wk * ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / ((mu j - lam r) * (mu k - lam r)) := by
      rw [sum_dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        orthonormalBasis_dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, div_eq_mul_inv, mul_inv]
      ring
    rw [hdot_v]
    ring
  have hsec : ∀ i, mu i - borderedDiag lam mu =
      ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / (mu i - lam r) := fun i ↦ by
    dsimp only [a]
    simp_rw [borderedOffDiag_dotProduct_sq hlam hmu hinter hs]
    exact secular_consistency_of_interlacing hlam.injective hmu.injective
      (ne_of_interlacing hmu hinter) i
  rw [hsplit]
  by_cases hjk : j = k
  · subst hjk
    conv_rhs => simp
    have hsum := one_add_sum_secular_sq_eq hmu.injective (ne_of_interlacing hmu hinter) hsec j
    have hpos := nodalProd_div_nodalEraseProd_last_pos hmu hinter j
    have hw_sq : wj * wj = nodalProd lam (mu j) / nodalEraseProd mu j (mu j) := by
      simpa only [sq] using Real.sq_sqrt hpos.le
    have hne1 : nodalEraseProd mu j (mu j) ≠ 0 := nodalEraseProd_self_ne_zero hmu.injective j
    have hne2 : nodalProd lam (mu j) ≠ 0 :=
      nodalProd_ne_zero fun r ↦ sub_ne_zero.mpr (ne_of_interlacing hmu hinter j r)
    simp_rw [← sq]
    rw [hsum, hw_sq]
    field_simp [hne1, hne2]
  · simp only [hjk, ↓reduceIte]
    have hdiff_ne : mu j - mu k ≠ 0 := sub_ne_zero.mpr (hmu.injective.ne hjk)
    have hpf : (mu j - mu k) *
        ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / ((mu j - lam r) * (mu k - lam r)) =
          -(mu j - mu k) := by
      rw [Finset.mul_sum]
      have hterm : ∀ r : Fin n,
          (mu j - mu k) * ((a ⬝ᵥ ⇑(b r)) ^ 2 / ((mu j - lam r) * (mu k - lam r))) =
            (a ⬝ᵥ ⇑(b r)) ^ 2 / (mu k - lam r) - (a ⬝ᵥ ⇑(b r)) ^ 2 / (mu j - lam r) :=
        fun r ↦ by
          have hjr : mu j - lam r ≠ 0 := sub_ne_zero.mpr (ne_of_interlacing hmu hinter j r)
          have hkr : mu k - lam r ≠ 0 := sub_ne_zero.mpr (ne_of_interlacing hmu hinter k r)
          field_simp; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← hsec k, ← hsec j]
      ring
    have hsum_neg : ∑ r : Fin n,
        (a ⬝ᵥ ⇑(b r)) ^ 2 / ((mu j - lam r) * (mu k - lam r)) = -1 :=
      mul_left_cancel₀ hdiff_ne (by rw [hpf]; ring)
    rw [hsum_neg, add_neg_cancel, mul_zero]

/-- **Constructive one-step inverse spectral theorem**: extending a real symmetric matrix `A` with
orthonormal eigenbasis `b` and simple spectrum `lam` by `borderedOffDiag b lam mu s` and
`borderedDiag lam mu` recovers ascending eigenvalues `mu` and positive-last orthonormal
eigenvectors `borderedEigenvector b lam mu s`. -/
theorem eigenvaluesInc_symBorderMatrix_borderedOffDiag {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → ℝ} (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) {mu : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) :
    let a := borderedOffDiag b lam mu s
    let h := borderedDiag lam mu
    let M := symBorderMatrix A a h
    let hM : M.IsHermitian := (isHermitian_symBorderMatrix_iff_of_trivialStar A a h).mpr hA
    (∀ k : Fin (Fintype.card (Fin (n + 1))),
      hM.eigenvaluesInc k = mu (Fin.cast (Fintype.card_fin (n + 1)) k)) ∧
    ∃ w : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      ∀ k : Fin (n + 1),
        ⇑(w k) = borderedEigenvector b lam mu s k ∧ M *ᵥ ⇑(w k) = mu k • ⇑(w k) ∧
          0 < ⇑(w k) (Fin.last n) := by
  let a := borderedOffDiag b lam mu s
  let h := borderedDiag lam mu
  let M := symBorderMatrix A a h
  have hM : M.IsHermitian := (isHermitian_symBorderMatrix_iff_of_trivialStar A a h).mpr hA
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦
    WithLp.toLp 2 (borderedEigenvector b lam mu s k)
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun j k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact dotProduct_borderedEigenvector b hlam hmu hinter hs j k
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  let wb : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    OrthonormalBasis.mk hv_orth hspan
  have hwb_coe : ∀ k : Fin (n + 1), ⇑(wb k) = borderedEigenvector b lam mu s k := fun k ↦ by
    rw [OrthonormalBasis.coe_mk]
  let e : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin (n + 1)).symm)
  let wbRev := wb.reindex e
  let muRev : Fin (Fintype.card (Fin (n + 1))) → ℝ := fun k ↦
    mu (Fin.cast (Fintype.card_fin (n + 1)) k).rev
  have hmuRev_ant : Antitone muRev := fun _ _ hij ↦
    hmu.monotone (Fin.rev_le_rev.mpr (by simpa only [Fin.le_def, Fin.val_cast] using hij))
  have hwbRev : ∀ k, M.toEuclideanLin (wbRev k) = (muRev k : ℝ) • wbRev k := fun k ↦ by
    apply WithLp.ofLp_injective 2
    have he_symm : e.symm k = (Fin.cast (Fintype.card_fin (n + 1)) k).rev := rfl
    simp only [wbRev, OrthonormalBasis.reindex_apply, he_symm, toLpLin_apply, WithLp.ofLp_smul,
      hwb_coe, muRev]
    exact symBorderMatrix_mulVec_borderedEigenvector hb hlam hmu hinter hs _
  have heig_rev := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace wbRev.toBasis hmuRev_ant hwbRev
  refine ⟨fun k ↦ ?_, wb, fun k ↦ ?_⟩
  · have hk := congrFun heig_rev k.rev
    rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀]
    have hklt : k.val < n + 1 := by simpa using k.isLt
    simpa only [muRev, Fin.rev_rev] using hk.trans (congrArg mu (Fin.ext (by simp; omega)))
  · refine ⟨hwb_coe k, ?_, ?_⟩
    · rw [hwb_coe]
      exact symBorderMatrix_mulVec_borderedEigenvector hb hlam hmu hinter hs k
    · rw [hwb_coe, borderedEigenvector_last]
      exact Real.sqrt_pos.mpr (nodalProd_div_nodalEraseProd_last_pos hmu hinter k)

private lemma isHermitian_eigenpair_of_eigenvaluesInc {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) {mu : Fin m → ℝ}
    (heig : ∀ j : Fin (Fintype.card (Fin m)),
      hM.eigenvaluesInc j = mu (Fin.cast (Fintype.card_fin m) j)) (j : Fin m) :
    (⇑(hM.eigenvectorBasisInc j) : Fin m → ℝ) ≠ 0 ∧
      M *ᵥ ⇑(hM.eigenvectorBasisInc j) = mu j • ⇑(hM.eigenvectorBasisInc j) := by
  refine ⟨fun h0 ↦ (hM.eigenvectorBasisInc.orthonormal.ne_zero j) (WithLp.ofLp_injective 2 h0),
    ?_⟩
  have hm := hM.mulVec_eigenvectorBasisInc j
  have hj := heig (Fin.cast (Fintype.card_fin m).symm j)
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at hj
  rwa [hj] at hm

/-- Uniqueness of the bordered extension given ascending eigenvalues `mu` and orthant signs `s`. -/
theorem eq_symBorderMatrix_of_eigenvaluesInc_eq {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : Function.Injective lam)
    {mu : Fin (n + 1) → ℝ} (hmu : Function.Injective mu) (hdisj : ∀ k r, mu k ≠ lam r)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) {a' : Fin n → ℝ} {h' : ℝ}
    (hM' : (symBorderMatrix A a' h').IsHermitian)
    (heig : ∀ k : Fin (Fintype.card (Fin (n + 1))),
      hM'.eigenvaluesInc k = mu (Fin.cast (Fintype.card_fin (n + 1)) k))
    (hsgn : ∀ r, 0 ≤ s r * (a' ⬝ᵥ ⇑(b r))) :
    h' = borderedDiag lam mu ∧ a' = borderedOffDiag b lam mu s ∧
      symBorderMatrix A a' h' =
        symBorderMatrix A (borderedOffDiag b lam mu s) (borderedDiag lam mu) := by
  have hvec := fun k ↦ isHermitian_eigenpair_of_eigenvaluesInc hM' heig k
  have hsec : ∀ k, mu k - h' = ∑ r : Fin n, (a' ⬝ᵥ ⇑(b r)) ^ 2 / (mu k - lam r) := fun k ↦
    (symBorderMatrix_secular_eq hA hb a' h' (mu k) (hvec k).1 (hvec k).2 (hdisj k)).2.1
  have hh' : h' = borderedDiag lam mu := sum_secular_eq hmu hdisj hsec
  have ha'_coord : ∀ r : Fin n,
      a' ⬝ᵥ ⇑(b r) = s r * Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))) :=
    fun r ↦ by
      have hsq := secular_sq_coeff_eq_neg_nodalProd hlam hmu hdisj hsec r
      have hsr : (s r * (a' ⬝ᵥ ⇑(b r))) ^ 2 =
          -(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)) := by
        rw [mul_pow, hs r, one_mul, hsq]
      have habs : s r * (a' ⬝ᵥ ⇑(b r)) =
          Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))) := by
        rw [← hsr, Real.sqrt_sq (hsgn r)]
      calc a' ⬝ᵥ ⇑(b r) = (s r ^ 2) * (a' ⬝ᵥ ⇑(b r)) := by rw [hs r, one_mul]
        _ = s r * (s r * (a' ⬝ᵥ ⇑(b r))) := by ring
        _ = s r * Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))) := by rw [habs]
  have ha' : a' = borderedOffDiag b lam mu s := by
    rw [← sum_dotProduct_smul_orthonormalBasis b a', borderedOffDiag_def]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [ha'_coord r]
  exact ⟨hh', ha', by rw [hh', ha']⟩

/-- Canonical positive-last-coordinate uniqueness for every unit eigenvector of a Hermitian
bordered matrix whose spectrum avoids `lam`. -/
theorem existsUnique_eigenvector_last_pos_of_disjoint {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → ℝ} (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (hmu : Function.Injective mu) (hdisj : ∀ j r, mu j ≠ lam r)
    (hM : (symBorderMatrix A a h).IsHermitian)
    (heig : ∀ j : Fin (Fintype.card (Fin (n + 1))),
      hM.eigenvaluesInc j = mu (Fin.cast (Fintype.card_fin (n + 1)) j)) (k : Fin (n + 1)) :
    ∃! w : Fin (n + 1) → ℝ,
      w ⬝ᵥ w = 1 ∧ symBorderMatrix A a h *ᵥ w = mu k • w ∧ 0 < w (Fin.last n) := by
  let M := symBorderMatrix A a h
  have hex_vec := fun j ↦ isHermitian_eigenpair_of_eigenvaluesInc hM heig j
  let v₀ : Fin (n + 1) → ℝ := ⇑(hM.eigenvectorBasisInc k)
  have hv₀_eq : M *ᵥ v₀ = mu k • v₀ := (hex_vec k).2
  have hv₀_norm : v₀ ⬝ᵥ v₀ = 1 := by
    simpa [v₀] using orthonormalBasis_dotProduct hM.eigenvectorBasisInc k k
  have hv₀_ne : v₀ ≠ 0 := (hex_vec k).1
  have hlast_ne :=
    symBorderMatrix_eigenvector_last_ne_zero hA hb a h (mu k) hv₀_ne hv₀_eq (hdisj k)
  let σ : ℝ := if 0 < v₀ (Fin.last n) then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  refine ⟨σ • v₀, ⟨?_, ?_, ?_⟩, fun w ⟨hw_norm, hw_eq, hw_pos⟩ ↦ ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv₀_norm]
    linarith [hσ_sq]
  · rw [mulVec_smul, hv₀_eq, smul_comm]
  · dsimp [σ]; split_ifs with hlt
    · simp [hlt]
    · simp [lt_of_le_of_ne (not_lt.mp hlt) hlast_ne]
  · have hσ_norm : (σ • v₀) ⬝ᵥ (σ • v₀) = 1 := by
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hv₀_norm]
      linarith [hσ_sq]
    have hσ_eq : M *ᵥ (σ • v₀) = mu k • (σ • v₀) := by rw [mulVec_smul, hv₀_eq, smul_comm]
    have hσ_pos : 0 < (σ • v₀) (Fin.last n) := by
      dsimp [σ]; split_ifs with hlt
      · simp [hlt]
      · simp [lt_of_le_of_ne (not_lt.mp hlt) hlast_ne]
    have hex_ex : ∀ j, ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ M *ᵥ v = mu j • v := fun j ↦
      ⟨_, hex_vec j⟩
    have hw_sq := symBorderMatrix_eigenvector_last_sq_eq hA hb hmu hdisj hex_ex hw_norm hw_eq
    have hσ_last_sq :=
      symBorderMatrix_eigenvector_last_sq_eq hA hb hmu hdisj hex_ex hσ_norm hσ_eq
    have hlast_eq : w (Fin.last n) = (σ • v₀) (Fin.last n) := by
      rw [← Real.sqrt_sq hw_pos.le, ← Real.sqrt_sq hσ_pos.le, hw_sq, hσ_last_sq]
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw_norm
    have hσ_ne : σ • v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hσ_norm
    have hc1 := (symBorderMatrix_secular_eq hA hb a h (mu k) hw_ne hw_eq (hdisj k)).1
    have hc2 := (symBorderMatrix_secular_eq hA hb a h (mu k) hσ_ne hσ_eq (hdisj k)).1
    have hinit_eq : Fin.init w = Fin.init (σ • v₀) := by
      rw [← sum_dotProduct_smul_orthonormalBasis b (Fin.init w),
        ← sum_dotProduct_smul_orthonormalBasis b (Fin.init (σ • v₀))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hc1 r, hc2 r, hlast_eq]
    rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self (σ • v₀), hinit_eq, hlast_eq]

/-- Canonical positive-last-coordinate orthonormal eigenbasis of a Hermitian bordered matrix whose
ascending spectrum avoids `lam`. -/
theorem existsUnique_orthonormalBasis_last_pos_of_disjoint {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {lam : Fin n → ℝ} (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r))
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (hmu : Function.Injective mu) (hdisj : ∀ j r, mu j ≠ lam r)
    (hM : (symBorderMatrix A a h).IsHermitian)
    (heig : ∀ j : Fin (Fintype.card (Fin (n + 1))),
      hM.eigenvaluesInc j = mu (Fin.cast (Fintype.card_fin (n + 1)) j)) :
    ∃! wb : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      ∀ k : Fin (n + 1),
        symBorderMatrix A a h *ᵥ ⇑(wb k) = mu k • ⇑(wb k) ∧ 0 < ⇑(wb k) (Fin.last n) := by
  have hunique := fun k ↦
    existsUnique_eigenvector_last_pos_of_disjoint hA hb hmu hdisj hM heig k
  choose w hw hw_uniq using hunique
  let v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ WithLp.toLp 2 (w k)
  have hv_orth : Orthonormal ℝ v := orthonormal_iff_ite.mpr fun j k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change w j ⬝ᵥ w k = if j = k then 1 else 0
    by_cases hjk : j = k
    · subst hjk; simp [(hw j).1]
    · simp only [hjk, ↓reduceIte]
      have hsymm : (symBorderMatrix A a h)ᵀ = symBorderMatrix A a h :=
        (isHermitian_iff_isSymm.mp hM).eq
      have hmul : mu j * (w j ⬝ᵥ w k) = mu k * (w j ⬝ᵥ w k) := by
        calc mu j * (w j ⬝ᵥ w k)
            = (mu j • w j) ⬝ᵥ w k := by rw [smul_dotProduct, smul_eq_mul]
          _ = (symBorderMatrix A a h *ᵥ w j) ⬝ᵥ w k := by rw [(hw j).2.1]
          _ = w j ⬝ᵥ (symBorderMatrix A a h *ᵥ w k) := by
              calc (symBorderMatrix A a h *ᵥ w j) ⬝ᵥ w k
                  = ((symBorderMatrix A a h)ᵀ *ᵥ w j) ⬝ᵥ w k := by rw [hsymm]
                _ = (w j ᵥ* symBorderMatrix A a h) ⬝ᵥ w k := by rw [mulVec_transpose]
                _ = w j ⬝ᵥ (symBorderMatrix A a h *ᵥ w k) := (dotProduct_mulVec _ _ _).symm
          _ = mu k * (w j ⬝ᵥ w k) := by rw [(hw k).2.1, dotProduct_smul, smul_eq_mul]
      have hdiff : (mu j - mu k) * (w j ⬝ᵥ w k) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (hmu.ne hjk))
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) :=
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  refine ⟨OrthonormalBasis.mk hv_orth hspan, fun k ↦ ?_, fun wb' hwb' ↦ ?_⟩
  · have hk : ⇑(OrthonormalBasis.mk hv_orth hspan k) = w k := by rw [OrthonormalBasis.coe_mk]
    rw [hk]; exact (hw k).2
  · apply DFunLike.coe_injective; funext k; apply WithLp.ofLp_injective 2
    have hnorm' : (⇑(wb' k) : Fin (n + 1) → ℝ) ⬝ᵥ ⇑(wb' k) = 1 := by
      simpa using orthonormalBasis_dotProduct wb' k k
    have h1 := hw_uniq k ⇑(wb' k) ⟨hnorm', (hwb' k).1, (hwb' k).2⟩
    exact h1.trans (show ⇑(OrthonormalBasis.mk hv_orth hspan k) = w k by
      rw [OrthonormalBasis.coe_mk]).symm

end InverseStep

/-! ### 5. Non-Vacuity Witness -/

section Witnesses

/-- Concrete `Fin 2 → Fin 3` non-degenerate witness jointly inhabiting `A = diagonal ![-1, 1]`
(`A ≠ 0` on non-subsingleton `Fin 2`), strict interlacing, `borderedDiag`, `borderedOffDiag`,
`eigenvaluesInc_symBorderMatrix_borderedOffDiag`, `eq_symBorderMatrix_of_eigenvaluesInc_eq`,
and `symBorderMatrix_eigenvector_last_sq_eq` (`w_last ^ 2 = 1 / 4` at `μ₁ = 0`). -/
theorem exists_symBorderMatrix_inverse_witness_fin_three :
    let lam : Fin 2 → ℝ := ![-1, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal lam
    let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℝ
    let mu : Fin 3 → ℝ := ![-2, 0, 2]
    let s : Fin 2 → ℝ := ![1, 1]
    let a := borderedOffDiag b lam mu s
    let h := borderedDiag lam mu
    let M := symBorderMatrix A a h
    let hM : M.IsHermitian := (isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr
      (isHermitian_diagonal_of_self_adjoint lam (by ext i; simp))
    A ≠ 0 ∧ (∃ x y : Fin 2, x ≠ y) ∧ A.IsHermitian ∧
      (∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) ∧
      StrictMono lam ∧ StrictMono mu ∧
      (∀ i : Fin 2, mu i.castSucc < lam i ∧ lam i < mu i.succ) ∧ (∀ r, s r ^ 2 = 1) ∧
      h = 0 ∧ a = (fun _ ↦ Real.sqrt (3 / 2)) ∧
      (∀ k : Fin (Fintype.card (Fin 3)),
        hM.eigenvaluesInc k = mu (Fin.cast (Fintype.card_fin 3) k)) ∧
      (borderedEigenvector b lam mu s 1 (Fin.last 2)) ^ 2 = 1 / 4 ∧
      symBorderMatrix A a h = M := by
  dsimp only
  let lam : Fin 2 → ℝ := ![-1, 1]
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal lam
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let mu : Fin 3 → ℝ := ![-2, 0, 2]
  let s : Fin 2 → ℝ := ![1, 1]
  have hAne : A ≠ 0 := fun heq ↦ by
    have h0 := congrFun (congrFun heq 0) 0; simp [A, lam] at h0
  have hA : A.IsHermitian := isHermitian_diagonal_of_self_adjoint lam (by ext i; simp)
  have hb : ∀ r : Fin 2, A *ᵥ ⇑(b r) = lam r • ⇑(b r) := fun r ↦ by
    ext i; fin_cases r <;> fin_cases i <;>
      simp [A, b, lam, EuclideanSpace.basisFun_apply, mulVec_diagonal]
  have hlam : StrictMono lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [lam]
  have hmu : StrictMono mu := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num [mu]
  have hinter : ∀ i : Fin 2, mu i.castSucc < lam i ∧ lam i < mu i.succ := fun i ↦ by
    fin_cases i <;> norm_num [lam, mu]
  have hs : ∀ r : Fin 2, s r ^ 2 = 1 := fun r ↦ by fin_cases r <;> norm_num [s]
  have hdiag : borderedDiag lam mu = 0 := by
    simp [borderedDiag_def, Fin.sum_univ_three, Fin.sum_univ_two, lam, mu]
  have ha_eq : borderedOffDiag b lam mu s = fun _ ↦ Real.sqrt (3 / 2) := by
    have h0 : -(nodalProd mu (lam 0) / nodalEraseProd lam 0 (lam 0)) = 3 / 2 := by
      rw [nodalProd_def, nodalEraseProd_def, Fin.prod_univ_three,
        show (Finset.univ.erase (0 : Fin 2)) = {1} by decide, Finset.prod_singleton]
      norm_num [lam, mu]
    have h1 : -(nodalProd mu (lam 1) / nodalEraseProd lam 1 (lam 1)) = 3 / 2 := by
      rw [nodalProd_def, nodalEraseProd_def, Fin.prod_univ_three,
        show (Finset.univ.erase (1 : Fin 2)) = {0} by decide, Finset.prod_singleton]
      norm_num [lam, mu]
    ext i; fin_cases i
    · simp [borderedOffDiag_def, Fin.sum_univ_two, b, EuclideanSpace.basisFun_apply, s, h0]
    · simp [borderedOffDiag_def, Fin.sum_univ_two, b, EuclideanSpace.basisFun_apply, s, h1]
  have hrec := eigenvaluesInc_symBorderMatrix_borderedOffDiag hA hb hlam hmu hinter hs
  obtain ⟨wb, hwb⟩ := hrec.2
  have heig_ex : ∀ j : Fin 3, ∃ v ≠ 0,
      symBorderMatrix A (borderedOffDiag b lam mu s) (borderedDiag lam mu) *ᵥ v = mu j • v :=
    fun j ↦ ⟨borderedEigenvector b lam mu s j, fun h0 ↦ by
      have hl := congrFun h0 (Fin.last 2)
      rw [borderedEigenvector_last] at hl
      have hpos := nodalProd_div_nodalEraseProd_last_pos hmu hinter j
      exact (Real.sqrt_pos.mpr hpos).ne' hl, by
        have hv := (hwb j).2.1; rwa [(hwb j).1] at hv⟩
  have heig1 : symBorderMatrix A (borderedOffDiag b lam mu s) (borderedDiag lam mu) *ᵥ
      borderedEigenvector b lam mu s 1 = mu 1 • borderedEigenvector b lam mu s 1 := by
    have hv := (hwb 1).2.1; rwa [(hwb 1).1] at hv
  have hlast_sq := symBorderMatrix_eigenvector_last_sq_eq hA hb hmu.injective
    (ne_of_interlacing hmu hinter) heig_ex
    (by simpa [dotProduct] using dotProduct_borderedEigenvector b hlam hmu hinter hs 1 1) heig1
  have hnod : nodalProd lam (mu 1) / nodalEraseProd mu 1 (mu 1) = 1 / 4 := by
    rw [nodalProd_def, nodalEraseProd_def, Fin.prod_univ_two,
      show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
    norm_num [lam, mu]
  have huniq := eq_symBorderMatrix_of_eigenvaluesInc_eq hA hb hlam.injective hmu.injective
    (ne_of_interlacing hmu hinter) hs
    ((isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr hA) hrec.1 fun r ↦ by
      have hpos : 0 ≤ Real.sqrt (3 / 2) := Real.sqrt_nonneg _
      have hdot : borderedOffDiag b lam mu s ⬝ᵥ ⇑(b r) = Real.sqrt (3 / 2) := by
        rw [ha_eq]
        fin_cases r <;> simp [b, EuclideanSpace.basisFun_apply, dotProduct]
      rw [hdot]; fin_cases r <;> simpa [s] using hpos
  exact ⟨hAne, ⟨0, 1, by decide⟩, hA, hb, hlam, hmu, hinter, hs, hdiag, ha_eq, hrec.1,
    hlast_sq.trans hnod, huniq.2.2⟩

end Witnesses

end Matrix
