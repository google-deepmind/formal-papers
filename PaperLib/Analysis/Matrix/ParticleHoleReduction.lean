/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.ParticleHolePencil

/-!
# Real Particle-Hole Pencils and the Casida Reduction

This module develops the real reduction and $2 \times 2$ block-diagonalization (Casida) theory
for real symmetric particle-hole matrix pencils $H - \lambda \Sigma$, where
$$H = \begin{pmatrix} A & B \\ B & A \end{pmatrix}, \qquad
  \Sigma = \begin{pmatrix} I & 0 \\ 0 & -I \end{pmatrix},$$
with $A, B \in \mathrm{Matrix}\; n\; n\; \mathbb{R}$ symmetric ($A^{\mathsf{T}} = A$,
$B^{\mathsf{T}} = B$). All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Matrix.realParticleHoleMatrix`: the real symmetric block matrix
  `Matrix.fromBlocks A B B A`.
* `PaperLib.Matrix.realParticleHoleEigenvectorMatrix`: the paired real Bogoliubov eigenvector
  matrix `Matrix.fromBlocks X Y Y X`.
* `PaperLib.Matrix.casidaMatrix`: the unsymmetric Casida matrix
  `Matrix.fromBlocks A B (-B) (-A) = signatureMatrix n ℝ * realParticleHoleMatrix A B`.
* `PaperLib.Matrix.casidaTransform`: the orthogonal symmetric involution
  $\mathcal{T} = \frac{1}{\sqrt{2}} \begin{pmatrix} I & I \\ I & -I \end{pmatrix}$.

## Main results

* `PaperLib.Matrix.casidaTransform_mul_realParticleHoleMatrix_mul_casidaTransform` and
  `PaperLib.Matrix.casidaTransform_mul_casidaMatrix_mul_casidaTransform`: orthogonal
  diagonalization $\mathcal{T} H \mathcal{T} = \mathrm{diag}(A + B, A - B)$ and anti-diagonalization
  $\mathcal{T} (\Sigma H) \mathcal{T}
  = \bigl(\begin{smallmatrix} 0 & A - B \\ A + B & 0 \end{smallmatrix}\bigr)$.
* `PaperLib.Matrix.dotProduct_realParticleHoleMatrix_mulVec` and
  `PaperLib.Matrix.realParticleHole_posDef_iff`: quadratic-form decomposition and characterization
  `(realParticleHoleMatrix A B).PosDef ↔ (A + B).PosDef ∧ (A - B).PosDef`.
* `PaperLib.Matrix.PosDef.exists_real_particleHole_eigendecomp`: real $J$-orthogonal spectral
  decomposition producing $X, Y$ and strictly positive $\omega_i > 0$ such that
  $H \mathcal{U} = \Sigma \mathcal{U} \mathrm{diag}(\omega, -\omega)$ and
  $\mathcal{U}^{\mathsf{T}} \Sigma \mathcal{U} = \Sigma$.
* `PaperLib.Matrix.PosDef.exists_real_casida_reduction`: bundled reduction yielding all reduced
  symplectic, biorthogonality, coupled Casida, squared-eigenvalue, factorization, similarity, and
  congruence identities simultaneously.

## References

* C. Paige and C. Van Loan, *A Schur decomposition for Hamiltonian matrices*, Linear Algebra Appl.
  **41** (1981), 11–32, `doi:10.1016/0024-3795(81)90086-0`.
* C. R. Johnson and S. Furtado, *A generalization of Sylvester's law of inertia*, Linear Algebra
  Appl. **338** (2001), 287–290, `doi:10.1016/s0024-3795(01)00408-6`.
* B. N. Parlett, *The Symmetric Eigenvalue Problem*, Classics in Applied Mathematics, vol. 20,
  SIAM, 1998, `doi:10.1137/1.9781611971163`.
* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics, vol. 169, Springer, 1997,
  `doi:10.1007/978-1-4612-0653-8`.
* Dong Min Roh, Chao Yang, Jonathan Engel, Matthew L. Dai, *Lanczos Method for QRPA Strength
  Functions in Atomic Nuclei*, arXiv:2607.01114 (2026) (source licensed under CC BY 4.0).

## Tags

particle-hole pencil, Casida reduction, Bogoliubov transformation, symplectic matrix
-/

public section

noncomputable section

open _root_.Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### 1. Real Block Matrices and the Orthogonal Casida Involution -/

section Definitions

/-- Real symmetric particle-hole block matrix
`Matrix.fromBlocks A B B A : Matrix (n ⊕ n) (n ⊕ n) ℝ`. -/
@[expose]
def realParticleHoleMatrix {n : Type*} (A B : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks A B B A

/-- Definitional expansion of `PaperLib.Matrix.realParticleHoleMatrix`. -/
theorem realParticleHoleMatrix_def {n : Type*} (A B : Matrix n n ℝ) :
    realParticleHoleMatrix A B = Matrix.fromBlocks A B B A :=
  rfl

/-- Top-left block entry of `realParticleHoleMatrix`. -/
@[simp, grind =]
theorem realParticleHoleMatrix_apply_inl_inl {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    realParticleHoleMatrix A B (Sum.inl i) (Sum.inl j) = A i j :=
  rfl

/-- Top-right block entry of `realParticleHoleMatrix`. -/
@[simp, grind =]
theorem realParticleHoleMatrix_apply_inl_inr {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    realParticleHoleMatrix A B (Sum.inl i) (Sum.inr j) = B i j :=
  rfl

/-- Bottom-left block entry of `realParticleHoleMatrix`. -/
@[simp, grind =]
theorem realParticleHoleMatrix_apply_inr_inl {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    realParticleHoleMatrix A B (Sum.inr i) (Sum.inl j) = B i j :=
  rfl

/-- Bottom-right block entry of `realParticleHoleMatrix`. -/
@[simp, grind =]
theorem realParticleHoleMatrix_apply_inr_inr {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    realParticleHoleMatrix A B (Sum.inr i) (Sum.inr j) = A i j :=
  rfl

/-- Top-left block of `realParticleHoleMatrix`. -/
@[simp, grind =]
theorem toBlocks₁₁_realParticleHoleMatrix {n : Type*} (A B : Matrix n n ℝ) :
    (realParticleHoleMatrix A B).toBlocks₁₁ = A :=
  rfl

/-- Top-right block of `realParticleHoleMatrix`. -/
@[simp, grind =]
theorem toBlocks₁₂_realParticleHoleMatrix {n : Type*} (A B : Matrix n n ℝ) :
    (realParticleHoleMatrix A B).toBlocks₁₂ = B :=
  rfl

/-- Bottom-left block of `realParticleHoleMatrix`. -/
@[simp, grind =]
theorem toBlocks₂₁_realParticleHoleMatrix {n : Type*} (A B : Matrix n n ℝ) :
    (realParticleHoleMatrix A B).toBlocks₂₁ = B :=
  rfl

/-- Bottom-right block of `realParticleHoleMatrix`. -/
@[simp, grind =]
theorem toBlocks₂₂_realParticleHoleMatrix {n : Type*} (A B : Matrix n n ℝ) :
    (realParticleHoleMatrix A B).toBlocks₂₂ = A :=
  rfl

/-- If `A` and `B` are real symmetric matrices, then `realParticleHoleMatrix A B` is symmetric. -/
theorem isSymm_realParticleHoleMatrix {n : Type*} {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (realParticleHoleMatrix A B).IsSymm := by
  rw [realParticleHoleMatrix_def, isSymm_fromBlocks_iff]
  exact ⟨hA, hB, hB, hA⟩

/-- Paired real particle-hole eigenvector matrix
`Matrix.fromBlocks X Y Y X : Matrix (n ⊕ n) (n ⊕ n) ℝ`. -/
@[expose]
def realParticleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks X Y Y X

/-- Definitional expansion of `PaperLib.Matrix.realParticleHoleEigenvectorMatrix`. -/
theorem realParticleHoleEigenvectorMatrix_def {n : Type*} (X Y : Matrix n n ℝ) :
    realParticleHoleEigenvectorMatrix X Y = Matrix.fromBlocks X Y Y X :=
  rfl

/-- Top-left block entry of `realParticleHoleEigenvectorMatrix`. -/
@[simp, grind =]
theorem realParticleHoleEigenvectorMatrix_apply_inl_inl {n : Type*}
    (X Y : Matrix n n ℝ) (i j : n) :
    realParticleHoleEigenvectorMatrix X Y (Sum.inl i) (Sum.inl j) = X i j :=
  rfl

/-- Top-right block entry of `realParticleHoleEigenvectorMatrix`. -/
@[simp, grind =]
theorem realParticleHoleEigenvectorMatrix_apply_inl_inr {n : Type*}
    (X Y : Matrix n n ℝ) (i j : n) :
    realParticleHoleEigenvectorMatrix X Y (Sum.inl i) (Sum.inr j) = Y i j :=
  rfl

/-- Bottom-left block entry of `realParticleHoleEigenvectorMatrix`. -/
@[simp, grind =]
theorem realParticleHoleEigenvectorMatrix_apply_inr_inl {n : Type*}
    (X Y : Matrix n n ℝ) (i j : n) :
    realParticleHoleEigenvectorMatrix X Y (Sum.inr i) (Sum.inl j) = Y i j :=
  rfl

/-- Bottom-right block entry of `realParticleHoleEigenvectorMatrix`. -/
@[simp, grind =]
theorem realParticleHoleEigenvectorMatrix_apply_inr_inr {n : Type*}
    (X Y : Matrix n n ℝ) (i j : n) :
    realParticleHoleEigenvectorMatrix X Y (Sum.inr i) (Sum.inr j) = X i j :=
  rfl

/-- Top-left block of `realParticleHoleEigenvectorMatrix`. -/
@[simp, grind =]
theorem toBlocks₁₁_realParticleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℝ) :
    (realParticleHoleEigenvectorMatrix X Y).toBlocks₁₁ = X :=
  rfl

/-- Top-right block of `realParticleHoleEigenvectorMatrix`. -/
@[simp, grind =]
theorem toBlocks₁₂_realParticleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℝ) :
    (realParticleHoleEigenvectorMatrix X Y).toBlocks₁₂ = Y :=
  rfl

/-- Bottom-left block of `realParticleHoleEigenvectorMatrix`. -/
@[simp, grind =]
theorem toBlocks₂₁_realParticleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℝ) :
    (realParticleHoleEigenvectorMatrix X Y).toBlocks₂₁ = Y :=
  rfl

/-- Bottom-right block of `realParticleHoleEigenvectorMatrix`. -/
@[simp, grind =]
theorem toBlocks₂₂_realParticleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℝ) :
    (realParticleHoleEigenvectorMatrix X Y).toBlocks₂₂ = X :=
  rfl

/-- Unsymmetric real Casida matrix
`Matrix.fromBlocks A B (-B) (-A) : Matrix (n ⊕ n) (n ⊕ n) ℝ`. -/
@[expose]
def casidaMatrix {n : Type*} (A B : Matrix n n ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks A B (-B) (-A)

/-- Definitional expansion of `PaperLib.Matrix.casidaMatrix`. -/
theorem casidaMatrix_def {n : Type*} (A B : Matrix n n ℝ) :
    casidaMatrix A B = Matrix.fromBlocks A B (-B) (-A) :=
  rfl

/-- Top-left block entry of `casidaMatrix`. -/
@[simp, grind =]
theorem casidaMatrix_apply_inl_inl {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    casidaMatrix A B (Sum.inl i) (Sum.inl j) = A i j :=
  rfl

/-- Top-right block entry of `casidaMatrix`. -/
@[simp, grind =]
theorem casidaMatrix_apply_inl_inr {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    casidaMatrix A B (Sum.inl i) (Sum.inr j) = B i j :=
  rfl

/-- Bottom-left block entry of `casidaMatrix`. -/
@[simp, grind =]
theorem casidaMatrix_apply_inr_inl {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    casidaMatrix A B (Sum.inr i) (Sum.inl j) = -B i j :=
  rfl

/-- Bottom-right block entry of `casidaMatrix`. -/
@[simp, grind =]
theorem casidaMatrix_apply_inr_inr {n : Type*} (A B : Matrix n n ℝ) (i j : n) :
    casidaMatrix A B (Sum.inr i) (Sum.inr j) = -A i j :=
  rfl

/-- Top-left block of `casidaMatrix`. -/
@[simp, grind =]
theorem toBlocks₁₁_casidaMatrix {n : Type*} (A B : Matrix n n ℝ) :
    (casidaMatrix A B).toBlocks₁₁ = A :=
  rfl

/-- Top-right block of `casidaMatrix`. -/
@[simp, grind =]
theorem toBlocks₁₂_casidaMatrix {n : Type*} (A B : Matrix n n ℝ) :
    (casidaMatrix A B).toBlocks₁₂ = B :=
  rfl

/-- Bottom-left block of `casidaMatrix`. -/
@[simp, grind =]
theorem toBlocks₂₁_casidaMatrix {n : Type*} (A B : Matrix n n ℝ) :
    (casidaMatrix A B).toBlocks₂₁ = -B :=
  rfl

/-- Bottom-right block of `casidaMatrix`. -/
@[simp, grind =]
theorem toBlocks₂₂_casidaMatrix {n : Type*} (A B : Matrix n n ℝ) :
    (casidaMatrix A B).toBlocks₂₂ = -A :=
  rfl

/-- Multiplying `realParticleHoleMatrix A B` on the left by `signatureMatrix n ℝ` yields
`casidaMatrix A B`. -/
@[simp]
theorem signatureMatrix_mul_realParticleHoleMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    signatureMatrix n ℝ * realParticleHoleMatrix A B = casidaMatrix A B := by
  rw [signatureMatrix_def, realParticleHoleMatrix_def, casidaMatrix_def, fromBlocks_multiply]
  simp

/-- Multiplying `casidaMatrix A B` on the left by `signatureMatrix n ℝ` recovers
`realParticleHoleMatrix A B`. -/
@[simp]
theorem signatureMatrix_mul_casidaMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    signatureMatrix n ℝ * casidaMatrix A B = realParticleHoleMatrix A B := by
  rw [signatureMatrix_def, casidaMatrix_def, realParticleHoleMatrix_def, fromBlocks_multiply]
  simp

/-- Orthogonal symmetric Casida transformation matrix
`(Real.sqrt 2)⁻¹ • Matrix.fromBlocks 1 1 1 (-1) : Matrix (n ⊕ n) (n ⊕ n) ℝ`. -/
@[expose]
def casidaTransform (n : Type*) [DecidableEq n] :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  (Real.sqrt 2)⁻¹ • Matrix.fromBlocks 1 1 1 (-1)

/-- Definitional expansion of `PaperLib.Matrix.casidaTransform`. -/
theorem casidaTransform_def (n : Type*) [DecidableEq n] :
    casidaTransform n = (Real.sqrt 2)⁻¹ • Matrix.fromBlocks 1 1 1 (-1) :=
  rfl

/-- Top-left block entry of `casidaTransform`. -/
@[simp, grind =]
theorem casidaTransform_apply_inl_inl (n : Type*) [DecidableEq n] (i j : n) :
    casidaTransform n (Sum.inl i) (Sum.inl j) =
      (Real.sqrt 2)⁻¹ * (1 : Matrix n n ℝ) i j := by
  simp [casidaTransform_def]

/-- Top-right block entry of `casidaTransform`. -/
@[simp, grind =]
theorem casidaTransform_apply_inl_inr (n : Type*) [DecidableEq n] (i j : n) :
    casidaTransform n (Sum.inl i) (Sum.inr j) =
      (Real.sqrt 2)⁻¹ * (1 : Matrix n n ℝ) i j := by
  simp [casidaTransform_def]

/-- Bottom-left block entry of `casidaTransform`. -/
@[simp, grind =]
theorem casidaTransform_apply_inr_inl (n : Type*) [DecidableEq n] (i j : n) :
    casidaTransform n (Sum.inr i) (Sum.inl j) =
      (Real.sqrt 2)⁻¹ * (1 : Matrix n n ℝ) i j := by
  simp [casidaTransform_def]

/-- Bottom-right block entry of `casidaTransform`. -/
@[simp, grind =]
theorem casidaTransform_apply_inr_inr (n : Type*) [DecidableEq n] (i j : n) :
    casidaTransform n (Sum.inr i) (Sum.inr j) =
      -(Real.sqrt 2)⁻¹ * (1 : Matrix n n ℝ) i j := by
  simp [casidaTransform_def]

/-- `casidaTransform n` is symmetric: `(casidaTransform n)ᵀ = casidaTransform n`. -/
@[simp]
theorem transpose_casidaTransform (n : Type*) [DecidableEq n] :
    (casidaTransform n)ᵀ = casidaTransform n := by
  rw [casidaTransform_def, transpose_smul, fromBlocks_transpose]
  simp

/-- `casidaTransform n` satisfies `(casidaTransform n).IsSymm`. -/
theorem isSymm_casidaTransform (n : Type*) [DecidableEq n] :
    (casidaTransform n).IsSymm :=
  transpose_casidaTransform n

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

/-- `casidaTransform n` is an orthogonal involution: `casidaTransform n * casidaTransform n = 1`. -/
@[simp]
theorem casidaTransform_mul_self (n : Type*) [Fintype n] [DecidableEq n] :
    casidaTransform n * casidaTransform n = 1 := by
  rw [casidaTransform_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, fromBlocks_multiply]
  have hblocks : Matrix.fromBlocks ((1 : Matrix n n ℝ) * 1 + 1 * 1)
      ((1 : Matrix n n ℝ) * 1 + 1 * (-1))
      ((1 : Matrix n n ℝ) * 1 + (-1) * 1)
      ((1 : Matrix n n ℝ) * 1 + (-1) * (-1)) =
      (2 : ℝ) • (1 : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
    rw [← fromBlocks_one, fromBlocks_smul]
    congr 1 <;> simp [two_smul]
  rw [hblocks, smul_smul, inv_sqrt_two_mul_self, inv_mul_cancel₀ (by norm_num), one_smul]

/-- `casidaTransform n ^ 2 = 1`. -/
@[simp]
theorem casidaTransform_sq (n : Type*) [Fintype n] [DecidableEq n] :
    casidaTransform n ^ 2 = 1 := by
  rw [sq, casidaTransform_mul_self]

/-- `casidaTransform n` is invertible (`IsUnit`). -/
theorem isUnit_casidaTransform (n : Type*) [Fintype n] [DecidableEq n] :
    IsUnit (casidaTransform n) :=
  ⟨⟨casidaTransform n, casidaTransform n, casidaTransform_mul_self n, casidaTransform_mul_self n⟩,
    rfl⟩

/-- `(casidaTransform n)⁻¹ = casidaTransform n`. -/
@[simp]
theorem inv_casidaTransform (n : Type*) [Fintype n] [DecidableEq n] :
    (casidaTransform n)⁻¹ = casidaTransform n :=
  Matrix.inv_eq_right_inv (casidaTransform_mul_self n)

private lemma casidaTransform_conj_fromBlocks {n : Type*} [Fintype n] [DecidableEq n]
    (P Q R S : Matrix n n ℝ) :
    casidaTransform n * Matrix.fromBlocks P Q R S * casidaTransform n =
      (2 : ℝ)⁻¹ • Matrix.fromBlocks ((P + R) + (Q + S)) ((P + R) - (Q + S))
        ((P - R) + (Q - S)) ((P - R) - (Q - S)) := by
  rw [casidaTransform_def, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_sqrt_two_mul_self, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg]

/-- Orthogonal similarity of `realParticleHoleMatrix A B` by `casidaTransform n` produces the
block-diagonal matrix `Matrix.fromBlocks (A + B) 0 0 (A - B)`. -/
theorem casidaTransform_mul_realParticleHoleMatrix_mul_casidaTransform {n : Type*}
    [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    casidaTransform n * realParticleHoleMatrix A B * casidaTransform n =
      Matrix.fromBlocks (A + B) 0 0 (A - B) := by
  rw [realParticleHoleMatrix_def, casidaTransform_conj_fromBlocks]
  have h11 : (A + B) + (B + A) = (2 : ℝ) • (A + B) := by rw [two_smul]; abel
  have h12 : (A + B) - (B + A) = 0 := by abel
  have h21 : (A - B) + (B - A) = 0 := by abel
  have h22 : (A - B) - (B - A) = (2 : ℝ) • (A - B) := by rw [two_smul]; abel
  rw [h11, h12, h21, h22, show Matrix.fromBlocks ((2 : ℝ) • (A + B)) 0 0 ((2 : ℝ) • (A - B)) =
    (2 : ℝ) • Matrix.fromBlocks (A + B) 0 0 (A - B) by rw [fromBlocks_smul]; simp,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

/-- Orthogonal similarity of `casidaMatrix A B` by `casidaTransform n` produces the anti-diagonal
block matrix `Matrix.fromBlocks 0 (A - B) (A + B) 0`. -/
theorem casidaTransform_mul_casidaMatrix_mul_casidaTransform {n : Type*}
    [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    casidaTransform n * casidaMatrix A B * casidaTransform n =
      Matrix.fromBlocks 0 (A - B) (A + B) 0 := by
  rw [casidaMatrix_def, casidaTransform_conj_fromBlocks]
  have h11 : (A + (-B)) + (B + (-A)) = 0 := by abel
  have h12 : (A + (-B)) - (B + (-A)) = (2 : ℝ) • (A - B) := by rw [two_smul]; abel
  have h21 : (A - (-B)) + (B - (-A)) = (2 : ℝ) • (A + B) := by rw [two_smul]; abel
  have h22 : (A - (-B)) - (B - (-A)) = 0 := by abel
  rw [h11, h12, h21, h22, show Matrix.fromBlocks 0 ((2 : ℝ) • (A - B)) ((2 : ℝ) • (A + B)) 0 =
    (2 : ℝ) • Matrix.fromBlocks 0 (A - B) (A + B) 0 by rw [fromBlocks_smul]; simp,
    smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

end Definitions

/-! ### 2. Positive Definiteness Characterization of Real Particle-Hole Matrices -/

section PosDefCharacterization

/-- Quadratic-form decomposition of `realParticleHoleMatrix A B`:
`2 * (Sum.elim x y ⬝ᵥ realParticleHoleMatrix A B *ᵥ Sum.elim x y)` equals
`(x + y) ⬝ᵥ (A + B) *ᵥ (x + y) + (x - y) ⬝ᵥ (A - B) *ᵥ (x - y)`. -/
theorem dotProduct_realParticleHoleMatrix_mulVec {n : Type*} [Fintype n]
    (A B : Matrix n n ℝ) (x y : n → ℝ) :
    2 * (Sum.elim x y ⬝ᵥ realParticleHoleMatrix A B *ᵥ Sum.elim x y) =
      (x + y) ⬝ᵥ (A + B) *ᵥ (x + y) + (x - y) ⬝ᵥ (A - B) *ᵥ (x - y) := by
  rw [realParticleHoleMatrix_def, fromBlocks_mulVec, dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, add_mulVec, sub_mulVec, mulVec_add,
    mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct]
  ring

private lemma isSymm_blocks_of_realParticleHole_posDef {n : Type*}
    {A B : Matrix n n ℝ} (h : (realParticleHoleMatrix A B).PosDef) :
    A.IsSymm ∧ B.IsSymm := by
  have hsymm : (realParticleHoleMatrix A B).IsSymm := h.isHermitian.isSymm
  rw [realParticleHoleMatrix_def, isSymm_fromBlocks_iff] at hsymm
  exact ⟨hsymm.1, hsymm.2.1⟩

/-- If `realParticleHoleMatrix A B` is positive definite, then `A + B` is positive definite. -/
theorem posDef_add_of_realParticleHole_posDef {n : Type*} [Finite n]
    {A B : Matrix n n ℝ} (h : (realParticleHoleMatrix A B).PosDef) :
    (A + B).PosDef := by
  have := Fintype.ofFinite n
  obtain ⟨hA, hB⟩ := isSymm_blocks_of_realParticleHole_posDef h
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hA.add hB)) fun x hx ↦ ?_
  let v : n ⊕ n → ℝ := Sum.elim x x
  have hv : v ≠ 0 := fun hv0 ↦ hx (funext fun i ↦ congr_fun hv0 (Sum.inl i))
  have hpos := h.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos ⊢
  have hid := dotProduct_realParticleHoleMatrix_mulVec A B x x
  have hxx : x + x = (2 : ℝ) • x := (two_smul ℝ x).symm
  rw [hxx, sub_self, mulVec_zero, dotProduct_zero, add_zero, mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul] at hid
  linarith

/-- If `realParticleHoleMatrix A B` is positive definite, then `A - B` is positive definite. -/
theorem posDef_sub_of_realParticleHole_posDef {n : Type*} [Finite n]
    {A B : Matrix n n ℝ} (h : (realParticleHoleMatrix A B).PosDef) :
    (A - B).PosDef := by
  have := Fintype.ofFinite n
  obtain ⟨hA, hB⟩ := isSymm_blocks_of_realParticleHole_posDef h
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (hA.sub hB)) fun x hx ↦ ?_
  let v : n ⊕ n → ℝ := Sum.elim x (-x)
  have hv : v ≠ 0 := fun hv0 ↦ hx (funext fun i ↦ congr_fun hv0 (Sum.inl i))
  have hpos := h.dotProduct_mulVec_pos hv
  simp only [star_trivial] at hpos ⊢
  have hid := dotProduct_realParticleHoleMatrix_mulVec A B x (-x)
  have hsub2 : x - (-x) = (2 : ℝ) • x := by rw [sub_neg_eq_add, two_smul]
  rw [add_neg_cancel, hsub2, mulVec_zero, dotProduct_zero, zero_add, mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hid
  linarith

/-- A real particle-hole matrix `realParticleHoleMatrix A B` is positive definite if and only if
both `A + B` and `A - B` are positive definite. -/
theorem realParticleHole_posDef_iff {n : Type*} [Finite n]
    {A B : Matrix n n ℝ} :
    (realParticleHoleMatrix A B).PosDef ↔ (A + B).PosDef ∧ (A - B).PosDef := by
  have := Fintype.ofFinite n
  refine ⟨fun h ↦ ⟨posDef_add_of_realParticleHole_posDef h,
    posDef_sub_of_realParticleHole_posDef h⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  have hs1 : (A + B)ᵀ = A + B := h1.isHermitian.isSymm
  have hs2 : (A - B)ᵀ = A - B := h2.isHermitian.isSymm
  have hA : A.IsSymm := by
    ext i j
    have e1 : A j i + B j i = A i j + B i j := congr_fun (congr_fun hs1 i) j
    have e2 : A j i - B j i = A i j - B i j := congr_fun (congr_fun hs2 i) j
    change A j i = A i j
    linarith
  have hB : B.IsSymm := by
    ext i j
    have e1 : A j i + B j i = A i j + B i j := congr_fun (congr_fun hs1 i) j
    have e2 : A j i - B j i = A i j - B i j := congr_fun (congr_fun hs2 i) j
    change B j i = B i j
    linarith
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_realParticleHoleMatrix hA hB)) fun v hv ↦ ?_
  simp only [star_trivial]
  let x : n → ℝ := fun i ↦ v (Sum.inl i)
  let y : n → ℝ := fun i ↦ v (Sum.inr i)
  have hv_eq : v = Sum.elim x y := by ext (i | i) <;> rfl
  rw [hv_eq]
  have hid := dotProduct_realParticleHoleMatrix_mulVec A B x y
  have hnn1 : 0 ≤ (x + y) ⬝ᵥ (A + B) *ᵥ (x + y) := by
    simpa only [star_trivial] using h1.posSemidef.dotProduct_mulVec_nonneg (x + y)
  have hnn2 : 0 ≤ (x - y) ⬝ᵥ (A - B) *ᵥ (x - y) := by
    simpa only [star_trivial] using h2.posSemidef.dotProduct_mulVec_nonneg (x - y)
  have hor : x + y ≠ 0 ∨ x - y ≠ 0 := by
    by_contra hboth
    rw [not_or, not_ne_iff, not_ne_iff] at hboth
    apply hv
    ext (i | i)
    · have hxi : x i + y i = 0 := congr_fun hboth.1 i
      have hxi' : x i - y i = 0 := congr_fun hboth.2 i
      change x i = 0
      linarith
    · have hxi : x i + y i = 0 := congr_fun hboth.1 i
      have hxi' : x i - y i = 0 := congr_fun hboth.2 i
      change y i = 0
      linarith
  rcases hor with hne1 | hne2
  · have hpos1 := h1.dotProduct_mulVec_pos hne1
    simp only [star_trivial] at hpos1
    linarith
  · have hpos2 := h2.dotProduct_mulVec_pos hne2
    simp only [star_trivial] at hpos2
    linarith

end PosDefCharacterization

/-! ### 3. Real J-Orthogonal Spectral Decomposition and Casida Reduction -/

section RealEigendecomposition

/-- Real $J$-orthogonal eigendecomposition of a positive-definite real particle-hole matrix:
for `A` and `B` real symmetric with `(realParticleHoleMatrix A B).PosDef`, there exist real
matrices `X, Y` and strictly positive frequencies `ω : n → ℝ` such that
`U = realParticleHoleEigenvectorMatrix X Y` satisfies
`realParticleHoleMatrix A B * U = signatureMatrix n ℝ * U * diagonal (Sum.elim ω (-ω))`,
`Uᵀ * signatureMatrix n ℝ * U = signatureMatrix n ℝ`,
`U * signatureMatrix n ℝ * Uᵀ = signatureMatrix n ℝ`, and
`U⁻¹ = signatureMatrix n ℝ * Uᵀ * signatureMatrix n ℝ`. -/
theorem PosDef.exists_real_particleHole_eigendecomp {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ}
    (hH : (realParticleHoleMatrix A B).PosDef) :
    ∃ (X Y : Matrix n n ℝ) (ω : n → ℝ),
      (∀ i, 0 < ω i) ∧
      realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
        signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
          Matrix.diagonal (Sum.elim ω (-ω)) ∧
      (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
          realParticleHoleEigenvectorMatrix X Y =
        signatureMatrix n ℝ ∧
      realParticleHoleEigenvectorMatrix X Y * signatureMatrix n ℝ *
          (realParticleHoleEigenvectorMatrix X Y)ᵀ =
        signatureMatrix n ℝ ∧
      (realParticleHoleEigenvectorMatrix X Y)⁻¹ =
        signatureMatrix n ℝ * (realParticleHoleEigenvectorMatrix X Y)ᵀ *
          signatureMatrix n ℝ := by
  have hBstar : B.map star = B := by ext i j; simp
  have hAstar : A.map star = A := by ext i j; simp
  rw [realParticleHoleMatrix_def] at hH
  have hH' : (Matrix.fromBlocks A B (B.map star) (A.map star)).PosDef := by
    rw [hBstar, hAstar]
    exact hH
  obtain ⟨X, Y, ω, hω, h1, h2, h3, h4⟩ :=
    _root_.Matrix.PosDef.exists_rclike_particleHole_eigendecomp hH'
  have hXstar : X.map star = X := by ext i j; simp
  have hYstar : Y.map star = Y := by ext i j; simp
  simp only [hAstar, hBstar, hXstar, hYstar, RCLike.ofReal_real_eq_id, id_eq,
    conjTranspose_eq_transpose_of_trivial] at h1 h2 h3 h4
  rw [← Pi.neg_def] at h1
  refine ⟨X, Y, ω, hω, ?_, ?_, ?_, ?_⟩
  · simpa [realParticleHoleMatrix_def, realParticleHoleEigenvectorMatrix_def] using h1
  · simpa [realParticleHoleEigenvectorMatrix_def] using h2
  · simpa [realParticleHoleEigenvectorMatrix_def] using h3
  · simpa [realParticleHoleEigenvectorMatrix_def] using h4

end RealEigendecomposition

/-! ### 4. Reduced Algebraic Identities for Bogoliubov and Casida Blocks -/

section ReducedIdentities

private theorem left_inv_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (signatureMatrix n ℝ * (realParticleHoleEigenvectorMatrix X Y)ᵀ *
      signatureMatrix n ℝ) * realParticleHoleEigenvectorMatrix X Y = 1 := by
  calc (signatureMatrix n ℝ * (realParticleHoleEigenvectorMatrix X Y)ᵀ *
        signatureMatrix n ℝ) * realParticleHoleEigenvectorMatrix X Y
      = signatureMatrix n ℝ * ((realParticleHoleEigenvectorMatrix X Y)ᵀ *
          signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y) := by
          simp only [Matrix.mul_assoc]
    _ = signatureMatrix n ℝ * signatureMatrix n ℝ := by rw [hU]
    _ = 1 := signatureMatrix_mul_self n ℝ

/-- From `(realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ`, deduce the dual identity
`U * signatureMatrix n ℝ * Uᵀ = signatureMatrix n ℝ`. -/
theorem realParticleHoleEigenvectorMatrix_mul_signature_mul_transpose {n : Type*}
    [Fintype n] [DecidableEq n] {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    realParticleHoleEigenvectorMatrix X Y * signatureMatrix n ℝ *
      (realParticleHoleEigenvectorMatrix X Y)ᵀ = signatureMatrix n ℝ := by
  let U := realParticleHoleEigenvectorMatrix X Y
  let SMat := signatureMatrix n ℝ
  have hright : U * (SMat * Uᵀ * SMat) = 1 := mul_eq_one_comm.mp (left_inv_of_symplectic hU)
  calc U * SMat * Uᵀ
      = U * SMat * Uᵀ * (SMat * SMat) := by rw [signatureMatrix_mul_self, Matrix.mul_one]
    _ = (U * (SMat * Uᵀ * SMat)) * SMat := by simp only [Matrix.mul_assoc]
    _ = 1 * SMat := by rw [hright]
    _ = SMat := Matrix.one_mul SMat

/-- From `(realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ`, deduce `IsUnit U`. -/
theorem isUnit_realParticleHoleEigenvectorMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    IsUnit (realParticleHoleEigenvectorMatrix X Y) :=
  ⟨⟨realParticleHoleEigenvectorMatrix X Y,
    signatureMatrix n ℝ * (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ,
    mul_eq_one_comm.mp (left_inv_of_symplectic hU), left_inv_of_symplectic hU⟩, rfl⟩

/-- From `(realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ`, deduce
`U⁻¹ = signatureMatrix n ℝ * Uᵀ * signatureMatrix n ℝ`. -/
theorem inv_realParticleHoleEigenvectorMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (realParticleHoleEigenvectorMatrix X Y)⁻¹ =
      signatureMatrix n ℝ * (realParticleHoleEigenvectorMatrix X Y)ᵀ *
        signatureMatrix n ℝ :=
  Matrix.inv_eq_left_inv (left_inv_of_symplectic hU)

/-- Block expansion of `Uᵀ * signatureMatrix n ℝ * U = signatureMatrix n ℝ` gives
`Xᵀ * X - Yᵀ * Y = 1`. -/
theorem transpose_mul_sub_transpose_mul_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    Xᵀ * X - Yᵀ * Y = 1 := by
  rw [realParticleHoleEigenvectorMatrix_def, signatureMatrix_def, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at hU
  simpa [sub_eq_add_neg] using congrArg toBlocks₁₁ hU

/-- Block expansion of `Uᵀ * signatureMatrix n ℝ * U = signatureMatrix n ℝ` gives
`Xᵀ * Y - Yᵀ * X = 0`. -/
theorem transpose_mul_sub_transpose_mul_eq_zero_of_symplectic {n : Type*}
    [Fintype n] [DecidableEq n] {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    Xᵀ * Y - Yᵀ * X = 0 := by
  rw [realParticleHoleEigenvectorMatrix_def, signatureMatrix_def, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at hU
  simpa [sub_eq_add_neg] using congrArg toBlocks₁₂ hU

/-- Dual block expansion `U * signatureMatrix n ℝ * Uᵀ = signatureMatrix n ℝ` gives
`X * Xᵀ - Y * Yᵀ = 1`. -/
theorem mul_transpose_sub_mul_transpose_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    X * Xᵀ - Y * Yᵀ = 1 := by
  have hdual := realParticleHoleEigenvectorMatrix_mul_signature_mul_transpose hU
  rw [realParticleHoleEigenvectorMatrix_def, signatureMatrix_def, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at hdual
  simpa [sub_eq_add_neg] using congrArg toBlocks₁₁ hdual

/-- Dual block expansion `U * signatureMatrix n ℝ * Uᵀ = signatureMatrix n ℝ` gives
`X * Yᵀ - Y * Xᵀ = 0`. -/
theorem mul_transpose_sub_mul_transpose_eq_zero_of_symplectic {n : Type*}
    [Fintype n] [DecidableEq n] {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    X * Yᵀ - Y * Xᵀ = 0 := by
  have hdual := realParticleHoleEigenvectorMatrix_mul_signature_mul_transpose hU
  rw [realParticleHoleEigenvectorMatrix_def, signatureMatrix_def, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at hdual
  simpa [sub_eq_add_neg] using congrArg toBlocks₁₂ hdual

/-- Biorthogonality identity `(X + Y) * (X - Y)ᵀ = 1` from $J$-orthogonality. -/
theorem add_mul_sub_transpose_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (X + Y) * (X - Y)ᵀ = 1 := by
  have h1 : X * Xᵀ - Y * Yᵀ = 1 := mul_transpose_sub_mul_transpose_of_symplectic hU
  have h2 : X * Yᵀ - Y * Xᵀ = 0 := mul_transpose_sub_mul_transpose_eq_zero_of_symplectic hU
  rw [transpose_sub, add_mul, mul_sub, mul_sub]
  calc (X * Xᵀ - X * Yᵀ) + (Y * Xᵀ - Y * Yᵀ)
      = (X * Xᵀ - Y * Yᵀ) - (X * Yᵀ - Y * Xᵀ) := by abel
    _ = 1 - 0 := by rw [h1, h2]
    _ = 1 := sub_zero 1

/-- Biorthogonality identity `(X - Y)ᵀ * (X + Y) = 1` from $J$-orthogonality. -/
theorem sub_transpose_mul_add_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (X - Y)ᵀ * (X + Y) = 1 :=
  mul_eq_one_comm.mp (add_mul_sub_transpose_of_symplectic hU)

/-- Biorthogonality identity `(X - Y) * (X + Y)ᵀ = 1` from $J$-orthogonality. -/
theorem sub_mul_add_transpose_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (X - Y) * (X + Y)ᵀ = 1 := by
  have h := congrArg Matrix.transpose (sub_transpose_mul_add_of_symplectic hU)
  rw [transpose_mul, transpose_transpose, transpose_one] at h
  exact mul_eq_one_comm.mp h

/-- Biorthogonality identity `(X + Y)ᵀ * (X - Y) = 1` from $J$-orthogonality. -/
theorem add_transpose_mul_sub_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (X + Y)ᵀ * (X - Y) = 1 :=
  mul_eq_one_comm.mp (sub_mul_add_transpose_of_symplectic hU)

/-- Invertibility of `X + Y` from $J$-orthogonality. -/
theorem isUnit_add_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    IsUnit (X + Y) :=
  ⟨⟨X + Y, (X - Y)ᵀ, add_mul_sub_transpose_of_symplectic hU,
    sub_transpose_mul_add_of_symplectic hU⟩, rfl⟩

/-- Invertibility of `X - Y` from $J$-orthogonality. -/
theorem isUnit_sub_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    IsUnit (X - Y) :=
  ⟨⟨X - Y, (X + Y)ᵀ, sub_mul_add_transpose_of_symplectic hU,
    add_transpose_mul_sub_of_symplectic hU⟩, rfl⟩

/-- Explicit inverse formula `(X + Y)⁻¹ = (X - Y)ᵀ`. -/
theorem inv_add_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (X + Y)⁻¹ = (X - Y)ᵀ :=
  Matrix.inv_eq_right_inv (add_mul_sub_transpose_of_symplectic hU)

/-- Explicit inverse formula `(X - Y)⁻¹ = (X + Y)ᵀ`. -/
theorem inv_sub_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ}
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (X - Y)⁻¹ = (X + Y)ᵀ :=
  Matrix.inv_eq_right_inv (sub_mul_add_transpose_of_symplectic hU)

/-- Equivalence between the generalized eigenvalue equation
`realParticleHoleMatrix A B * U = signatureMatrix n ℝ * U * diagonal (Sum.elim ω (-ω))`
and the standard eigenvalue equation
`casidaMatrix A B * U = U * diagonal (Sum.elim ω (-ω))`. -/
theorem casidaMatrix_mul_realParticleHoleEigenvectorMatrix {n : Type*}
    [Fintype n] [DecidableEq n] {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω))) :
    casidaMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      realParticleHoleEigenvectorMatrix X Y * Matrix.diagonal (Sum.elim ω (-ω)) := by
  calc casidaMatrix A B * realParticleHoleEigenvectorMatrix X Y
      = (signatureMatrix n ℝ * realParticleHoleMatrix A B) *
          realParticleHoleEigenvectorMatrix X Y := by
          rw [signatureMatrix_mul_realParticleHoleMatrix]
    _ = signatureMatrix n ℝ *
          (realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y) := by
          rw [Matrix.mul_assoc]
    _ = signatureMatrix n ℝ *
          (signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
            Matrix.diagonal (Sum.elim ω (-ω))) := by rw [hEig]
    _ = (signatureMatrix n ℝ * signatureMatrix n ℝ) *
          realParticleHoleEigenvectorMatrix X Y * Matrix.diagonal (Sum.elim ω (-ω)) := by
          simp only [Matrix.mul_assoc]
    _ = realParticleHoleEigenvectorMatrix X Y * Matrix.diagonal (Sum.elim ω (-ω)) := by
          rw [signatureMatrix_mul_self, Matrix.one_mul]

private lemma casida_block_eqs {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω))) :
    A * X + B * Y = X * Matrix.diagonal ω ∧
      -B * X + -A * Y = Y * Matrix.diagonal ω := by
  have hCas := casidaMatrix_mul_realParticleHoleEigenvectorMatrix hEig
  have hD : Matrix.diagonal (Sum.elim ω (-ω)) =
      Matrix.fromBlocks (Matrix.diagonal ω) 0 0 (Matrix.diagonal (-ω)) :=
    (fromBlocks_diagonal _ _).symm
  rw [casidaMatrix_def, realParticleHoleEigenvectorMatrix_def, hD, fromBlocks_multiply,
    fromBlocks_multiply] at hCas
  exact ⟨by simpa using congrArg toBlocks₁₁ hCas, by simpa using congrArg toBlocks₂₁ hCas⟩

/-- First coupled Casida relation: `(A - B) * (X - Y) = (X + Y) * Matrix.diagonal ω`. -/
theorem sub_mul_sub_eq_add_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω))) :
    (A - B) * (X - Y) = (X + Y) * Matrix.diagonal ω := by
  obtain ⟨h11, h21⟩ := casida_block_eqs hEig
  calc (A - B) * (X - Y)
      = (A * X + B * Y) + (-B * X + -A * Y) := by
          simp only [sub_mul, mul_sub, neg_mul]
          abel
    _ = X * Matrix.diagonal ω + Y * Matrix.diagonal ω := by rw [h11, h21]
    _ = (X + Y) * Matrix.diagonal ω := (add_mul X Y (Matrix.diagonal ω)).symm

/-- Second coupled Casida relation: `(A + B) * (X + Y) = (X - Y) * Matrix.diagonal ω`. -/
theorem add_mul_add_eq_sub_mul_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω))) :
    (A + B) * (X + Y) = (X - Y) * Matrix.diagonal ω := by
  obtain ⟨h11, h21⟩ := casida_block_eqs hEig
  calc (A + B) * (X + Y)
      = (A * X + B * Y) - (-B * X + -A * Y) := by
          simp only [add_mul, mul_add, neg_mul]
          abel
    _ = X * Matrix.diagonal ω - Y * Matrix.diagonal ω := by rw [h11, h21]
    _ = (X - Y) * Matrix.diagonal ω := (sub_mul X Y (Matrix.diagonal ω)).symm

private theorem diagonal_mul_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n] (ω : n → ℝ) :
    Matrix.diagonal ω * Matrix.diagonal ω = Matrix.diagonal (fun i ↦ ω i ^ 2) := by
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  exact (sq (ω i)).symm

/-- Reduced Casida eigenvalue equation on `X - Y`:
`((A + B) * (A - B)) * (X - Y) = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2)`. -/
theorem add_mul_sub_mul_sub_eq_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω))) :
    ((A + B) * (A - B)) * (X - Y) = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) := by
  calc ((A + B) * (A - B)) * (X - Y)
      = (A + B) * ((A - B) * (X - Y)) := Matrix.mul_assoc (A + B) (A - B) (X - Y)
    _ = (A + B) * ((X + Y) * Matrix.diagonal ω) := by
          rw [sub_mul_sub_eq_add_mul_diagonal hEig]
    _ = ((A + B) * (X + Y)) * Matrix.diagonal ω :=
          (Matrix.mul_assoc (A + B) (X + Y) (Matrix.diagonal ω)).symm
    _ = ((X - Y) * Matrix.diagonal ω) * Matrix.diagonal ω := by
          rw [add_mul_add_eq_sub_mul_diagonal hEig]
    _ = (X - Y) * (Matrix.diagonal ω * Matrix.diagonal ω) :=
          Matrix.mul_assoc (X - Y) (Matrix.diagonal ω) (Matrix.diagonal ω)
    _ = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) := by
          rw [diagonal_mul_diagonal_sq]

/-- Reduced Casida eigenvalue equation on `X + Y`:
`((A - B) * (A + B)) * (X + Y) = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2)`. -/
theorem sub_mul_add_mul_add_eq_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω))) :
    ((A - B) * (A + B)) * (X + Y) = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) := by
  calc ((A - B) * (A + B)) * (X + Y)
      = (A - B) * ((A + B) * (X + Y)) := Matrix.mul_assoc (A - B) (A + B) (X + Y)
    _ = (A - B) * ((X - Y) * Matrix.diagonal ω) := by
          rw [add_mul_add_eq_sub_mul_diagonal hEig]
    _ = ((A - B) * (X - Y)) * Matrix.diagonal ω :=
          (Matrix.mul_assoc (A - B) (X - Y) (Matrix.diagonal ω)).symm
    _ = ((X + Y) * Matrix.diagonal ω) * Matrix.diagonal ω := by
          rw [sub_mul_sub_eq_add_mul_diagonal hEig]
    _ = (X + Y) * (Matrix.diagonal ω * Matrix.diagonal ω) :=
          Matrix.mul_assoc (X + Y) (Matrix.diagonal ω) (Matrix.diagonal ω)
    _ = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) := by
          rw [diagonal_mul_diagonal_sq]

/-- Factorization of the stiffness matrix `A + B`:
`A + B = (X - Y) * Matrix.diagonal ω * (X - Y)ᵀ`. -/
theorem add_eq_sub_mul_diagonal_mul_sub_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)))
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    A + B = (X - Y) * Matrix.diagonal ω * (X - Y)ᵀ := by
  calc A + B
      = (A + B) * 1 := (Matrix.mul_one (A + B)).symm
    _ = (A + B) * ((X + Y) * (X - Y)ᵀ) := by
          rw [add_mul_sub_transpose_of_symplectic hU]
    _ = ((A + B) * (X + Y)) * (X - Y)ᵀ :=
          (Matrix.mul_assoc (A + B) (X + Y) (X - Y)ᵀ).symm
    _ = (X - Y) * Matrix.diagonal ω * (X - Y)ᵀ := by
          rw [add_mul_add_eq_sub_mul_diagonal hEig]

/-- Factorization of the inverse mass matrix `A - B`:
`A - B = (X + Y) * Matrix.diagonal ω * (X + Y)ᵀ`. -/
theorem sub_eq_add_mul_diagonal_mul_add_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)))
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    A - B = (X + Y) * Matrix.diagonal ω * (X + Y)ᵀ := by
  calc A - B
      = (A - B) * 1 := (Matrix.mul_one (A - B)).symm
    _ = (A - B) * ((X - Y) * (X + Y)ᵀ) := by
          rw [sub_mul_add_transpose_of_symplectic hU]
    _ = ((A - B) * (X - Y)) * (X + Y)ᵀ :=
          (Matrix.mul_assoc (A - B) (X - Y) (X + Y)ᵀ).symm
    _ = (X + Y) * Matrix.diagonal ω * (X + Y)ᵀ := by
          rw [sub_mul_sub_eq_add_mul_diagonal hEig]

/-- Similarity diagonalization of `(A + B) * (A - B)` by `X - Y`:
`(A + B) * (A - B) = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X - Y)⁻¹`. -/
theorem add_mul_sub_eq_conj_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)))
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (A + B) * (A - B) = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X - Y)⁻¹ := by
  have hmul : (X - Y) * (X - Y)⁻¹ = 1 := by
    rw [inv_sub_of_symplectic hU, sub_mul_add_transpose_of_symplectic hU]
  calc (A + B) * (A - B)
      = ((A + B) * (A - B)) * 1 := (Matrix.mul_one _).symm
    _ = ((A + B) * (A - B)) * ((X - Y) * (X - Y)⁻¹) := by rw [hmul]
    _ = (((A + B) * (A - B)) * (X - Y)) * (X - Y)⁻¹ :=
          (Matrix.mul_assoc ((A + B) * (A - B)) (X - Y) (X - Y)⁻¹).symm
    _ = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X - Y)⁻¹ := by
          rw [add_mul_sub_mul_sub_eq_diagonal_sq hEig]

/-- Similarity diagonalization of `(A - B) * (A + B)` by `X + Y`:
`(A - B) * (A + B) = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X + Y)⁻¹`. -/
theorem sub_mul_add_eq_conj_diagonal_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)))
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (A - B) * (A + B) = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X + Y)⁻¹ := by
  have hmul : (X + Y) * (X + Y)⁻¹ = 1 := by
    rw [inv_add_of_symplectic hU, add_mul_sub_transpose_of_symplectic hU]
  calc (A - B) * (A + B)
      = ((A - B) * (A + B)) * 1 := (Matrix.mul_one _).symm
    _ = ((A - B) * (A + B)) * ((X + Y) * (X + Y)⁻¹) := by rw [hmul]
    _ = (((A - B) * (A + B)) * (X + Y)) * (X + Y)⁻¹ :=
          (Matrix.mul_assoc ((A - B) * (A + B)) (X + Y) (X + Y)⁻¹).symm
    _ = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X + Y)⁻¹ := by
          rw [sub_mul_add_mul_add_eq_diagonal_sq hEig]

/-- Congruence diagonalization of `A - B`:
`(X - Y)ᵀ * (A - B) * (X - Y) = Matrix.diagonal ω`. -/
theorem sub_transpose_mul_sub_mul_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)))
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (X - Y)ᵀ * (A - B) * (X - Y) = Matrix.diagonal ω := by
  calc (X - Y)ᵀ * (A - B) * (X - Y)
      = (X - Y)ᵀ * ((A - B) * (X - Y)) := Matrix.mul_assoc (X - Y)ᵀ (A - B) (X - Y)
    _ = (X - Y)ᵀ * ((X + Y) * Matrix.diagonal ω) := by
          rw [sub_mul_sub_eq_add_mul_diagonal hEig]
    _ = ((X - Y)ᵀ * (X + Y)) * Matrix.diagonal ω :=
          (Matrix.mul_assoc (X - Y)ᵀ (X + Y) (Matrix.diagonal ω)).symm
    _ = 1 * Matrix.diagonal ω := by rw [sub_transpose_mul_add_of_symplectic hU]
    _ = Matrix.diagonal ω := Matrix.one_mul (Matrix.diagonal ω)

/-- Congruence diagonalization of `A + B`:
`(X + Y)ᵀ * (A + B) * (X + Y) = Matrix.diagonal ω`. -/
theorem add_transpose_mul_add_mul_add {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℝ} {ω : n → ℝ}
    (hEig : realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℝ * realParticleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim ω (-ω)))
    (hU : (realParticleHoleEigenvectorMatrix X Y)ᵀ * signatureMatrix n ℝ *
      realParticleHoleEigenvectorMatrix X Y = signatureMatrix n ℝ) :
    (X + Y)ᵀ * (A + B) * (X + Y) = Matrix.diagonal ω := by
  calc (X + Y)ᵀ * (A + B) * (X + Y)
      = (X + Y)ᵀ * ((A + B) * (X + Y)) := Matrix.mul_assoc (X + Y)ᵀ (A + B) (X + Y)
    _ = (X + Y)ᵀ * ((X - Y) * Matrix.diagonal ω) := by
          rw [add_mul_add_eq_sub_mul_diagonal hEig]
    _ = ((X + Y)ᵀ * (X - Y)) * Matrix.diagonal ω :=
          (Matrix.mul_assoc (X + Y)ᵀ (X - Y) (Matrix.diagonal ω)).symm
    _ = 1 * Matrix.diagonal ω := by rw [add_transpose_mul_sub_of_symplectic hU]
    _ = Matrix.diagonal ω := Matrix.one_mul (Matrix.diagonal ω)

/-- Bundled Casida reduction theorem for positive-definite real particle-hole pencils:
given symmetric `A, B : Matrix n n ℝ` with `(realParticleHoleMatrix A B).PosDef`, produces `X, Y`
and strictly positive `ω : n → ℝ` satisfying all symplectic, coupled Casida, squared eigenvalue,
factorization, similarity, and congruence identities simultaneously. -/
theorem PosDef.exists_real_casida_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ}
    (hH : (realParticleHoleMatrix A B).PosDef) :
    ∃ (X Y : Matrix n n ℝ) (ω : n → ℝ),
      (∀ i, 0 < ω i) ∧
      Xᵀ * X - Yᵀ * Y = 1 ∧
      Xᵀ * Y - Yᵀ * X = 0 ∧
      X * Xᵀ - Y * Yᵀ = 1 ∧
      X * Yᵀ - Y * Xᵀ = 0 ∧
      (X + Y) * (X - Y)ᵀ = 1 ∧
      (X - Y) * (X + Y)ᵀ = 1 ∧
      (A - B) * (X - Y) = (X + Y) * Matrix.diagonal ω ∧
      (A + B) * (X + Y) = (X - Y) * Matrix.diagonal ω ∧
      ((A + B) * (A - B)) * (X - Y) = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) ∧
      ((A - B) * (A + B)) * (X + Y) = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) ∧
      A + B = (X - Y) * Matrix.diagonal ω * (X - Y)ᵀ ∧
      A - B = (X + Y) * Matrix.diagonal ω * (X + Y)ᵀ ∧
      (A + B) * (A - B) = (X - Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X - Y)⁻¹ ∧
      (A - B) * (A + B) = (X + Y) * Matrix.diagonal (fun i ↦ ω i ^ 2) * (X + Y)⁻¹ ∧
      (X - Y)ᵀ * (A - B) * (X - Y) = Matrix.diagonal ω ∧
      (X + Y)ᵀ * (A + B) * (X + Y) = Matrix.diagonal ω := by
  obtain ⟨X, Y, ω, hω, hEig, hU, _, _⟩ :=
    PosDef.exists_real_particleHole_eigendecomp hH
  exact ⟨X, Y, ω, hω,
    transpose_mul_sub_transpose_mul_of_symplectic hU,
    transpose_mul_sub_transpose_mul_eq_zero_of_symplectic hU,
    mul_transpose_sub_mul_transpose_of_symplectic hU,
    mul_transpose_sub_mul_transpose_eq_zero_of_symplectic hU,
    add_mul_sub_transpose_of_symplectic hU,
    sub_mul_add_transpose_of_symplectic hU,
    sub_mul_sub_eq_add_mul_diagonal hEig,
    add_mul_add_eq_sub_mul_diagonal hEig,
    add_mul_sub_mul_sub_eq_diagonal_sq hEig,
    sub_mul_add_mul_add_eq_diagonal_sq hEig,
    add_eq_sub_mul_diagonal_mul_sub_transpose hEig hU,
    sub_eq_add_mul_diagonal_mul_add_transpose hEig hU,
    add_mul_sub_eq_conj_diagonal_sq hEig hU,
    sub_mul_add_eq_conj_diagonal_sq hEig hU,
    sub_transpose_mul_sub_mul_sub hEig hU,
    add_transpose_mul_add_mul_add hEig hU⟩

end ReducedIdentities

/-! ### 5. Concrete `Fin 2` Non-Commuting and Indefinite Witnesses -/

section ConcreteWitnesses

private theorem fin_two_posDef_of_quad {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsSymm) (a b d : ℝ) (ha : 0 < a) (hdet : 0 < a * d - b ^ 2)
    (hquad : ∀ x : Fin 2 → ℝ,
      a * (x ⬝ᵥ M *ᵥ x) = (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2) :
    M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM) fun x hx ↦ ?_
  simp only [star_trivial]
  have hq := hquad x
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx1, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hq
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)]
  · nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_pos hdet (sq_pos_of_ne_zero hx1)]

/-- Non-vacuity witness on `Fin 2`: exhibits dense real symmetric `A, B` with `B ≠ 0` such that
`realParticleHoleMatrix A B` is positive definite and `(A + B) * (A - B) ≠ (A - B) * (A + B)`. -/
private theorem realParticleHole_fin_two_noncommuting_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧
      B.IsSymm ∧
      A 0 1 ≠ 0 ∧
      B 0 1 ≠ 0 ∧
      B ≠ 0 ∧
      (realParticleHoleMatrix A B).PosDef ∧
      (A + B) * (A - B) ≠ (A - B) * (A + B) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 1], ![1, 6]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 0]]
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA01 : A 0 1 ≠ 0 := by norm_num [A]
  have hB01 : B 0 1 ≠ 0 := by norm_num [B]
  have hB_ne : B ≠ 0 := fun h ↦ hB01 (by simp [h])
  have hAB_add : (A + B).PosDef := by
    refine fin_two_posDef_of_quad (hA.add hB) 6 3 6 (by norm_num) (by norm_num) fun x ↦ ?_
    simp only [A, B, dotProduct, mulVec, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hAB_sub : (A - B).PosDef := by
    refine fin_two_posDef_of_quad (hA.sub hB) 4 (-1) 6 (by norm_num) (by norm_num) fun x ↦ ?_
    simp only [A, B, dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hH : (realParticleHoleMatrix A B).PosDef :=
    realParticleHole_posDef_iff.mpr ⟨hAB_add, hAB_sub⟩
  have hnc : (A + B) * (A - B) ≠ (A - B) * (A + B) := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  exact ⟨A, B, hA, hB, hA01, hB01, hB_ne, hH, hnc⟩

/-- Hypothesis-sharpness witness on `Fin 2`: exhibits symmetric `A, B` with `A.PosDef` and
`B 0 1 ≠ 0` such that `realParticleHoleMatrix A B` is indefinite, `A - B` fails positive
definiteness, and no real invertible `U = realParticleHoleEigenvectorMatrix X Y` solves
`realParticleHoleMatrix A B * U = signatureMatrix (Fin 2) ℝ * U * diagonal (Sum.elim ω (-ω))`. -/
private theorem realParticleHole_fin_two_indefinite_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧
      B.IsSymm ∧
      A.PosDef ∧
      B 0 1 ≠ 0 ∧
      ¬ (realParticleHoleMatrix A B).PosDef ∧
      (∃ u : Fin 2 ⊕ Fin 2 → ℝ, 0 < u ⬝ᵥ realParticleHoleMatrix A B *ᵥ u) ∧
      (∃ v : Fin 2 ⊕ Fin 2 → ℝ, v ⬝ᵥ realParticleHoleMatrix A B *ᵥ v < 0) ∧
      ¬ (A - B).PosDef ∧
      ¬ ∃ (X Y : Matrix (Fin 2) (Fin 2) ℝ) (ω : Fin 2 → ℝ),
        IsUnit (realParticleHoleEigenvectorMatrix X Y) ∧
        realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
          signatureMatrix (Fin 2) ℝ * realParticleHoleEigenvectorMatrix X Y *
            Matrix.diagonal (Sum.elim ω (-ω)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 1], ![1, 3]]
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hB : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hA_pos : A.PosDef := by
    refine fin_two_posDef_of_quad hA 2 1 2 (by norm_num) (by norm_num) fun x ↦ ?_
    simp only [A, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hB01 : B 0 1 ≠ 0 := by norm_num [B]
  have hu_pos : ∃ u : Fin 2 ⊕ Fin 2 → ℝ, 0 < u ⬝ᵥ realParticleHoleMatrix A B *ᵥ u := by
    refine ⟨Sum.elim ![1, 0] ![0, 0], ?_⟩
    simp [A, B, realParticleHoleMatrix_def, dotProduct, mulVec, Fin.sum_univ_two]
  have hv_neg : ∃ v : Fin 2 ⊕ Fin 2 → ℝ, v ⬝ᵥ realParticleHoleMatrix A B *ᵥ v < 0 := by
    refine ⟨Sum.elim ![1, 0] ![-1, 0], ?_⟩
    norm_num [A, B, realParticleHoleMatrix_def, dotProduct, mulVec, Fin.sum_univ_two]
  have hAB_not_pos : ¬ (A - B).PosDef := by
    intro h
    have h1 := h.dotProduct_mulVec_pos (x := ![1, 0]) (by intro h0; simpa using congr_fun h0 0)
    norm_num [A, B, dotProduct, mulVec, Fin.sum_univ_two] at h1
  have hH_not_pos : ¬ (realParticleHoleMatrix A B).PosDef :=
    fun h ↦ hAB_not_pos (posDef_sub_of_realParticleHole_posDef h)
  have hno_eig : ¬ ∃ (X Y : Matrix (Fin 2) (Fin 2) ℝ) (ω : Fin 2 → ℝ),
      IsUnit (realParticleHoleEigenvectorMatrix X Y) ∧
      realParticleHoleMatrix A B * realParticleHoleEigenvectorMatrix X Y =
        signatureMatrix (Fin 2) ℝ * realParticleHoleEigenvectorMatrix X Y *
          Matrix.diagonal (Sum.elim ω (-ω)) := by
    rintro ⟨X, Y, ω, hU, hEig⟩
    let U := realParticleHoleEigenvectorMatrix X Y
    let C := casidaMatrix A B
    have hCas : C * U = U * Matrix.diagonal (Sum.elim ω (-ω)) :=
      casidaMatrix_mul_realParticleHoleEigenvectorMatrix hEig
    let e₀ : Fin 2 ⊕ Fin 2 → ℝ := Pi.single (Sum.inl 0) 1
    let w : Fin 2 ⊕ Fin 2 → ℝ := U *ᵥ e₀
    have hw_ne : w ≠ 0 := by
      intro hw0
      have he0 : e₀ = 0 :=
        Matrix.mulVec_injective_of_isUnit hU (hw0.trans (mulVec_zero U).symm)
      have h1 : (1 : ℝ) = 0 := by simpa [e₀] using congr_fun he0 (Sum.inl 0)
      norm_num at h1
    have hCCw : (C * C) *ᵥ w = (ω 0 ^ 2) • w := by
      have hD2 : Matrix.diagonal (Sum.elim ω (-ω)) *ᵥ e₀ = ω 0 • e₀ := by
        ext (i | i)
        · fin_cases i <;> simp [e₀]
        · fin_cases i <;> simp [e₀]
      calc (C * C) *ᵥ w
          = (C * C) *ᵥ (U *ᵥ e₀) := rfl
        _ = ((C * C) * U) *ᵥ e₀ := by rw [mulVec_mulVec]
        _ = (C * (C * U)) *ᵥ e₀ := by rw [Matrix.mul_assoc]
        _ = (C * (U * Matrix.diagonal (Sum.elim ω (-ω)))) *ᵥ e₀ := by rw [hCas]
        _ = ((C * U) * Matrix.diagonal (Sum.elim ω (-ω))) *ᵥ e₀ := by rw [Matrix.mul_assoc]
        _ = (C * U) *ᵥ (Matrix.diagonal (Sum.elim ω (-ω)) *ᵥ e₀) := by rw [← mulVec_mulVec]
        _ = (C * U) *ᵥ (ω 0 • e₀) := by rw [hD2]
        _ = ω 0 • ((C * U) *ᵥ e₀) := by rw [mulVec_smul]
        _ = ω 0 • ((U * Matrix.diagonal (Sum.elim ω (-ω))) *ᵥ e₀) := by rw [hCas]
        _ = ω 0 • (U *ᵥ (Matrix.diagonal (Sum.elim ω (-ω)) *ᵥ e₀)) := by rw [← mulVec_mulVec]
        _ = ω 0 • (U *ᵥ (ω 0 • e₀)) := by rw [hD2]
        _ = (ω 0 ^ 2) • w := by rw [mulVec_smul, smul_smul, ← sq]
    have hw_nonneg : 0 ≤ w ⬝ᵥ (C * C) *ᵥ w := by
      rw [hCCw, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (sq_nonneg (ω 0))
        (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (w p))
    have hw_neg : w ⬝ᵥ (C * C) *ᵥ w < 0 := by
      let x₀ := w (Sum.inl 0)
      let x₁ := w (Sum.inl 1)
      let y₀ := w (Sum.inr 0)
      let y₁ := w (Sum.inr 1)
      have hid : w ⬝ᵥ (C * C) *ᵥ w =
          -((2 * x₀ + x₁) ^ 2 + x₀ ^ 2 + 4 * x₁ ^ 2 +
            ((2 * y₀ + y₁) ^ 2 + y₀ ^ 2 + 4 * y₁ ^ 2)) := by
        simp only [C, casidaMatrix_def, dotProduct, mulVec, Fintype.sum_sum_type,
          Fin.sum_univ_two, Matrix.mul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.neg_apply, A, B, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          x₀, x₁, y₀, y₁]
        ring
      have hne_comp : x₀ ≠ 0 ∨ x₁ ≠ 0 ∨ y₀ ≠ 0 ∨ y₁ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hw_ne
        ext (i | i) <;> fin_cases i <;> tauto
      rcases hne_comp with h | h | h | h <;> nlinarith [sq_pos_of_ne_zero h,
        sq_nonneg (2 * x₀ + x₁), sq_nonneg x₀, sq_nonneg x₁,
        sq_nonneg (2 * y₀ + y₁), sq_nonneg y₀, sq_nonneg y₁]
    linarith
  exact ⟨A, B, hA, hB, hA_pos, hB01, hH_not_pos, hu_pos, hv_neg, hAB_not_pos, hno_eig⟩

end ConcreteWitnesses

end PaperLib.Matrix
