module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Complex Particle-Hole Matrix Pencils

Reusable matrix analysis for complex particle-hole (Bogoliubov–de Gennes / random-phase
approximation) pencils on `n ⊕ n`:

1. **Block definitions & algebraic properties**:
   - `Matrix.particleHoleMatrix A B := Matrix.fromBlocks A B (B.map star) (A.map star)`,
   - `Matrix.signatureMatrix n R := Matrix.fromBlocks 1 0 0 (-1)`,
   - `Matrix.particleHoleEigenvectorMatrix X Y := Matrix.fromBlocks X (Y.map star) Y (X.map star)`,
   together with `_def` and `@[simp, grind =]` block/entry lemmas and involution/unit/inverse
   identities for `Matrix.signatureMatrix`.
2. **Hermiticity criterion**: `Matrix.isHermitian_particleHoleMatrix` and
   `Matrix.isHermitian_particleHoleMatrix_iff`, showing `(particleHoleMatrix A B).IsHermitian` iff
   `A.IsHermitian` and `B.IsSymm`.
3. **Pseudo-unitary spectral decomposition**: `Matrix.PosDef.exists_particleHole_eigendecomp` (and
   its general `[RCLike 𝕜]` version `Matrix.PosDef.exists_rclike_particleHole_eigendecomp`).
   Given a positive-definite particle-hole matrix $H$, its principal matrix square root
   $S = H^{1/2}$ commutes with the anti-unitary block-swap involution $v \mapsto P \overline{v}$,
   so $W = S^{-1} \Sigma S^{-1}$ is Hermitian, invertible, and anti-commutes with
   $v \mapsto P \overline{v}$.
   Pairing positive and negative eigenspaces of $W$ produces positive frequencies $\omega_i > 0$
   and a paired eigenvector matrix $\mathcal{U} = \mathrm{particleHoleEigenvectorMatrix}\; X\; Y$
   satisfying $H \mathcal{U} = \Sigma \mathcal{U} \mathrm{diag}(\omega, -\omega)$,
   $\mathcal{U}^* \Sigma \mathcal{U} = \Sigma$, $\mathcal{U} \Sigma \mathcal{U}^* = \Sigma$, and
   $\mathcal{U}^{-1} = \Sigma \mathcal{U}^* \Sigma$.
4. **Resolvent factorization**: `Matrix.particleHole_sub_smul_signature_inv` (and specializations
   for `z = ω₀ + Complex.I * γ` with `γ ≠ 0`), proving invertibility of $H - z \Sigma$ off the
   eigenvalue locus $\{\pm \omega_i\}$ and factoring $(H - z \Sigma)^{-1}$ through $\mathcal{U}$.

## Main declarations

* `Matrix.particleHoleMatrix`, `Matrix.particleHoleMatrix_def`,
  `Matrix.particleHoleMatrix_apply_inl_inl`, `Matrix.particleHoleMatrix_apply_inl_inr`,
  `Matrix.particleHoleMatrix_apply_inr_inl`, `Matrix.particleHoleMatrix_apply_inr_inr`,
  `Matrix.toBlocks₁₁_particleHoleMatrix`, `Matrix.toBlocks₁₂_particleHoleMatrix`,
  `Matrix.toBlocks₂₁_particleHoleMatrix`, `Matrix.toBlocks₂₂_particleHoleMatrix`.
* `Matrix.signatureMatrix`, `Matrix.signatureMatrix_def`, `Matrix.signatureMatrix_mul_self`,
  `Matrix.signatureMatrix_sq`, `Matrix.inv_signatureMatrix`, `Matrix.conjTranspose_signatureMatrix`,
  `Matrix.isHermitian_signatureMatrix`, `Matrix.transpose_signatureMatrix`,
  `Matrix.isSymm_signatureMatrix`, `Matrix.isUnit_signatureMatrix`.
* `Matrix.particleHoleEigenvectorMatrix`, `Matrix.particleHoleEigenvectorMatrix_def`,
  `Matrix.particleHoleEigenvectorMatrix_apply_inl_inl`,
  `Matrix.particleHoleEigenvectorMatrix_apply_inl_inr`,
  `Matrix.particleHoleEigenvectorMatrix_apply_inr_inl`,
  `Matrix.particleHoleEigenvectorMatrix_apply_inr_inr`,
  `Matrix.toBlocks₁₁_particleHoleEigenvectorMatrix`,
  `Matrix.toBlocks₁₂_particleHoleEigenvectorMatrix`,
  `Matrix.toBlocks₂₁_particleHoleEigenvectorMatrix`,
  `Matrix.toBlocks₂₂_particleHoleEigenvectorMatrix`.
* `Matrix.isHermitian_particleHoleMatrix`, `Matrix.isHermitian_particleHoleMatrix_iff`.
* `Matrix.PosDef.exists_rclike_particleHole_eigendecomp`,
  `Matrix.PosDef.exists_particleHole_eigendecomp`.
* `Matrix.particleHole_sub_smul_signature_inv`,
  `Matrix.particleHole_sub_smul_signature_inv_of_symplectic`,
  `Matrix.particleHole_sub_smul_signature_inv_of_add_I_mul`.

## References

* Dong Min Roh, Chao Yang, Jonathan Engel, Matthew L. Dai, *Lanczos Method for QRPA Strength
  Functions in Atomic Nuclei*, arXiv:2607.01114 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder MatrixOrder InnerProductSpace

namespace Matrix

/-! ### 1. Particle-Hole Block Matrices and Signature Involution -/

section Definitions

/-- The complex particle-hole block matrix
`fromBlocks A B (B.map star) (A.map star)` on `n ⊕ n`. -/
def particleHoleMatrix {n : Type*} (A B : Matrix n n ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks A B (B.map star) (A.map star)

/-- Definitional expansion of `Matrix.particleHoleMatrix`. -/
theorem particleHoleMatrix_def {n : Type*} (A B : Matrix n n ℂ) :
    particleHoleMatrix A B = Matrix.fromBlocks A B (B.map star) (A.map star) :=
  rfl

@[simp, grind =]
theorem particleHoleMatrix_apply_inl_inl {n : Type*} (A B : Matrix n n ℂ) (i j : n) :
    particleHoleMatrix A B (Sum.inl i) (Sum.inl j) = A i j :=
  rfl

@[simp, grind =]
theorem particleHoleMatrix_apply_inl_inr {n : Type*} (A B : Matrix n n ℂ) (i j : n) :
    particleHoleMatrix A B (Sum.inl i) (Sum.inr j) = B i j :=
  rfl

@[simp, grind =]
theorem particleHoleMatrix_apply_inr_inl {n : Type*} (A B : Matrix n n ℂ) (i j : n) :
    particleHoleMatrix A B (Sum.inr i) (Sum.inl j) = star (B i j) :=
  rfl

@[simp, grind =]
theorem particleHoleMatrix_apply_inr_inr {n : Type*} (A B : Matrix n n ℂ) (i j : n) :
    particleHoleMatrix A B (Sum.inr i) (Sum.inr j) = star (A i j) :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_particleHoleMatrix {n : Type*} (A B : Matrix n n ℂ) :
    (particleHoleMatrix A B).toBlocks₁₁ = A :=
  rfl

@[simp, grind =]
theorem toBlocks₁₂_particleHoleMatrix {n : Type*} (A B : Matrix n n ℂ) :
    (particleHoleMatrix A B).toBlocks₁₂ = B :=
  rfl

@[simp, grind =]
theorem toBlocks₂₁_particleHoleMatrix {n : Type*} (A B : Matrix n n ℂ) :
    (particleHoleMatrix A B).toBlocks₂₁ = B.map star :=
  rfl

@[simp, grind =]
theorem toBlocks₂₂_particleHoleMatrix {n : Type*} (A B : Matrix n n ℂ) :
    (particleHoleMatrix A B).toBlocks₂₂ = A.map star :=
  rfl

/-- The block-diagonal signature matrix `fromBlocks 1 0 0 (-1)` on `n ⊕ n`. -/
def signatureMatrix (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Definitional expansion of `Matrix.signatureMatrix`. -/
theorem signatureMatrix_def (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :
    signatureMatrix n R = Matrix.fromBlocks 1 0 0 (-1) :=
  rfl

@[simp, grind =]
theorem signatureMatrix_apply_inl_inl (n : Type*) [DecidableEq n] (R : Type*) [Ring R]
    (i j : n) :
    signatureMatrix n R (Sum.inl i) (Sum.inl j) = (1 : Matrix n n R) i j :=
  rfl

@[simp, grind =]
theorem signatureMatrix_apply_inl_inr (n : Type*) [DecidableEq n] (R : Type*) [Ring R]
    (i j : n) :
    signatureMatrix n R (Sum.inl i) (Sum.inr j) = 0 :=
  rfl

@[simp, grind =]
theorem signatureMatrix_apply_inr_inl (n : Type*) [DecidableEq n] (R : Type*) [Ring R]
    (i j : n) :
    signatureMatrix n R (Sum.inr i) (Sum.inl j) = 0 :=
  rfl

@[simp, grind =]
theorem signatureMatrix_apply_inr_inr (n : Type*) [DecidableEq n] (R : Type*) [Ring R]
    (i j : n) :
    signatureMatrix n R (Sum.inr i) (Sum.inr j) = -(1 : Matrix n n R) i j :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_signatureMatrix (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :
    (signatureMatrix n R).toBlocks₁₁ = 1 :=
  rfl

@[simp, grind =]
theorem toBlocks₁₂_signatureMatrix (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :
    (signatureMatrix n R).toBlocks₁₂ = 0 :=
  rfl

@[simp, grind =]
theorem toBlocks₂₁_signatureMatrix (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :
    (signatureMatrix n R).toBlocks₂₁ = 0 :=
  rfl

@[simp, grind =]
theorem toBlocks₂₂_signatureMatrix (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :
    (signatureMatrix n R).toBlocks₂₂ = -1 :=
  rfl

@[simp]
theorem signatureMatrix_mul_self (n : Type*) [Fintype n] [DecidableEq n]
    (R : Type*) [Ring R] :
    signatureMatrix n R * signatureMatrix n R = 1 := by
  rw [signatureMatrix_def, fromBlocks_multiply]
  simp

@[simp]
theorem signatureMatrix_sq (n : Type*) [Fintype n] [DecidableEq n]
    (R : Type*) [Ring R] :
    signatureMatrix n R ^ 2 = 1 := by
  rw [sq, signatureMatrix_mul_self]

@[simp]
theorem transpose_signatureMatrix (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :
    (signatureMatrix n R)ᵀ = signatureMatrix n R := by
  rw [signatureMatrix_def, fromBlocks_transpose, transpose_one, transpose_zero,
    transpose_neg, transpose_one]

@[simp]
theorem isSymm_signatureMatrix (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :
    (signatureMatrix n R).IsSymm :=
  transpose_signatureMatrix n R

@[simp]
theorem conjTranspose_signatureMatrix (n : Type*) [DecidableEq n]
    (R : Type*) [Ring R] [StarRing R] :
    (signatureMatrix n R)ᴴ = signatureMatrix n R := by
  rw [signatureMatrix_def, fromBlocks_conjTranspose, conjTranspose_one,
    conjTranspose_zero, conjTranspose_neg, conjTranspose_one]

@[simp]
theorem isHermitian_signatureMatrix (n : Type*) [DecidableEq n]
    (R : Type*) [Ring R] [StarRing R] :
    (signatureMatrix n R).IsHermitian :=
  conjTranspose_signatureMatrix n R

@[simp]
theorem isUnit_signatureMatrix (n : Type*) [Fintype n] [DecidableEq n]
    (R : Type*) [Ring R] :
    IsUnit (signatureMatrix n R) :=
  ⟨⟨signatureMatrix n R, signatureMatrix n R,
    signatureMatrix_mul_self n R, signatureMatrix_mul_self n R⟩, rfl⟩

@[simp]
theorem inv_signatureMatrix (n : Type*) [Fintype n] [DecidableEq n]
    (R : Type*) [CommRing R] :
    (signatureMatrix n R)⁻¹ = signatureMatrix n R :=
  Matrix.inv_eq_right_inv (signatureMatrix_mul_self n R)

/-- The paired complex particle-hole eigenvector matrix
`fromBlocks X (Y.map star) Y (X.map star)` on `n ⊕ n`. -/
def particleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℂ) :
    Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  Matrix.fromBlocks X (Y.map star) Y (X.map star)

/-- Definitional expansion of `Matrix.particleHoleEigenvectorMatrix`. -/
theorem particleHoleEigenvectorMatrix_def {n : Type*} (X Y : Matrix n n ℂ) :
    particleHoleEigenvectorMatrix X Y = Matrix.fromBlocks X (Y.map star) Y (X.map star) :=
  rfl

@[simp, grind =]
theorem particleHoleEigenvectorMatrix_apply_inl_inl {n : Type*} (X Y : Matrix n n ℂ) (i j : n) :
    particleHoleEigenvectorMatrix X Y (Sum.inl i) (Sum.inl j) = X i j :=
  rfl

@[simp, grind =]
theorem particleHoleEigenvectorMatrix_apply_inl_inr {n : Type*} (X Y : Matrix n n ℂ) (i j : n) :
    particleHoleEigenvectorMatrix X Y (Sum.inl i) (Sum.inr j) = star (Y i j) :=
  rfl

@[simp, grind =]
theorem particleHoleEigenvectorMatrix_apply_inr_inl {n : Type*} (X Y : Matrix n n ℂ) (i j : n) :
    particleHoleEigenvectorMatrix X Y (Sum.inr i) (Sum.inl j) = Y i j :=
  rfl

@[simp, grind =]
theorem particleHoleEigenvectorMatrix_apply_inr_inr {n : Type*} (X Y : Matrix n n ℂ) (i j : n) :
    particleHoleEigenvectorMatrix X Y (Sum.inr i) (Sum.inr j) = star (X i j) :=
  rfl

@[simp, grind =]
theorem toBlocks₁₁_particleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℂ) :
    (particleHoleEigenvectorMatrix X Y).toBlocks₁₁ = X :=
  rfl

@[simp, grind =]
theorem toBlocks₁₂_particleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℂ) :
    (particleHoleEigenvectorMatrix X Y).toBlocks₁₂ = Y.map star :=
  rfl

@[simp, grind =]
theorem toBlocks₂₁_particleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℂ) :
    (particleHoleEigenvectorMatrix X Y).toBlocks₂₁ = Y :=
  rfl

@[simp, grind =]
theorem toBlocks₂₂_particleHoleEigenvectorMatrix {n : Type*} (X Y : Matrix n n ℂ) :
    (particleHoleEigenvectorMatrix X Y).toBlocks₂₂ = X.map star :=
  rfl

end Definitions

/-! ### 2. Hermiticity of Particle-Hole Matrices -/

section Hermiticity

/-- If `A` is Hermitian and `B` is symmetric, then `particleHoleMatrix A B` is Hermitian. -/
theorem isHermitian_particleHoleMatrix {n : Type*} {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsSymm) :
    (particleHoleMatrix A B).IsHermitian := by
  rw [particleHoleMatrix_def]
  refine IsHermitian.fromBlocks hA ?_ (hA.map star fun _ => rfl)
  ext i j
  simp [conjTranspose_apply, hB.apply i j]

/-- A particle-hole matrix `particleHoleMatrix A B` is Hermitian if and only if `A` is Hermitian
and `B` is symmetric. -/
theorem isHermitian_particleHoleMatrix_iff {n : Type*} {A B : Matrix n n ℂ} :
    (particleHoleMatrix A B).IsHermitian ↔ A.IsHermitian ∧ B.IsSymm := by
  rw [particleHoleMatrix_def, isHermitian_fromBlocks_iff]
  refine ⟨fun ⟨hA, hBC, _, _⟩ => ⟨hA, ?_⟩, fun ⟨hA, hB⟩ =>
    ⟨hA, ?_, ?_, hA.map star fun _ => rfl⟩⟩
  · ext i j
    have h := congr_fun (congr_fun hBC j) i
    simpa [conjTranspose_apply] using (star_injective h).symm
  · ext i j
    simp [conjTranspose_apply, hB.apply i j]
  · ext i j
    simp [conjTranspose_apply, hB.apply i j]

end Hermiticity

/-! ### 3. Block-Swap Involution and Spectral Pairing -/

section SpectralDecomposition

private def swapMatrix (n : Type*) [DecidableEq n] (R : Type*) [Ring R] :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 0 1 1 0

private theorem swapMatrix_mul_self (n : Type*) [Fintype n] [DecidableEq n]
    (R : Type*) [Ring R] :
    swapMatrix n R * swapMatrix n R = 1 := by
  rw [swapMatrix, fromBlocks_multiply]
  simp

private theorem conjTranspose_swapMatrix (n : Type*) [DecidableEq n]
    (R : Type*) [Ring R] [StarRing R] :
    (swapMatrix n R)ᴴ = swapMatrix n R := by
  rw [swapMatrix, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one]

private theorem map_star_swapMatrix {𝕜 : Type*} [RCLike 𝕜] (n : Type*) [DecidableEq n] :
    (swapMatrix n 𝕜).map star = swapMatrix n 𝕜 := by
  rw [swapMatrix, fromBlocks_map]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private theorem map_star_signatureMatrix {𝕜 : Type*} [RCLike 𝕜] (n : Type*) [DecidableEq n] :
    (signatureMatrix n 𝕜).map star = signatureMatrix n 𝕜 := by
  rw [signatureMatrix_def, fromBlocks_map]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private theorem swapMatrix_mul_signatureMatrix_mul_swapMatrix
    (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [Ring R] :
    swapMatrix n R * signatureMatrix n R * swapMatrix n R = -signatureMatrix n R := by
  rw [swapMatrix, signatureMatrix_def, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_neg]
  simp

private theorem map_star_mul {𝕜 l m p : Type*} [RCLike 𝕜] [Fintype m]
    (A : Matrix l m 𝕜) (B : Matrix m p 𝕜) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

private theorem map_star_map_star {𝕜 l m : Type*} [RCLike 𝕜] (A : Matrix l m 𝕜) :
    (A.map star).map star = A := by
  ext i j
  simp

private theorem swapMatrix_mul_map_star_mul_swapMatrix_eq_iff {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (M : Matrix (n ⊕ n) (n ⊕ n) 𝕜) :
    swapMatrix n 𝕜 * M.map star * swapMatrix n 𝕜 = M ↔
      M = Matrix.fromBlocks M.toBlocks₁₁ (M.toBlocks₂₁.map star) M.toBlocks₂₁
        (M.toBlocks₁₁.map star) := by
  have hL : swapMatrix n 𝕜 * M.map star * swapMatrix n 𝕜 =
      Matrix.fromBlocks (M.toBlocks₂₂.map star) (M.toBlocks₂₁.map star)
        (M.toBlocks₁₂.map star) (M.toBlocks₁₁.map star) := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [swapMatrix, fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply]
    simp
  rw [hL]
  constructor
  · intro h
    conv_lhs => rw [← fromBlocks_toBlocks M]
    have h11 : M.toBlocks₂₂.map star = M.toBlocks₁₁ := congrArg toBlocks₁₁ h
    have h12 : M.toBlocks₂₁.map star = M.toBlocks₁₂ := congrArg toBlocks₁₂ h
    have h22 : M.toBlocks₂₂ = M.toBlocks₁₁.map star := by
      rw [← h11, map_star_map_star]
    rw [h12, h22]
  · intro h
    have h12 : M.toBlocks₁₂ = M.toBlocks₂₁.map star := congrArg toBlocks₁₂ h
    have h22 : M.toBlocks₂₂ = M.toBlocks₁₁.map star := congrArg toBlocks₂₂ h
    rw [h12, h22, map_star_map_star, map_star_map_star]
    conv_rhs => rw [← fromBlocks_toBlocks M]
    rw [h12, h22]

private theorem swapMatrix_mul_particleHole_mul_swapMatrix {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] (A B : Matrix n n 𝕜) :
    swapMatrix n 𝕜 * (Matrix.fromBlocks A B (B.map star) (A.map star)).map star *
      swapMatrix n 𝕜 = Matrix.fromBlocks A B (B.map star) (A.map star) := by
  rw [swapMatrix, fromBlocks_map, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_zero,
    Matrix.mul_one, map_star_map_star]

private theorem star_mulVec_eq_map_star {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (M : Matrix m m 𝕜) (v : m → 𝕜) :
    star (M *ᵥ v) = M.map star *ᵥ star v := by
  ext i
  simp [mulVec, dotProduct, star_sum]

private theorem star_dotProduct_comm {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    (u v : m → 𝕜) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp [dotProduct, star_sum, mul_comm]

private theorem conj_swap_mul {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {P A B A' B' : Matrix m m 𝕜} (hPP : P * P = 1)
    (hA : P * A.map star * P = A') (hB : P * B.map star * P = B') :
    P * (A * B).map star * P = A' * B' := by
  rw [map_star_mul, ← hA, ← hB]
  calc P * (A.map star * B.map star) * P
      = P * A.map star * (P * P) * B.map star * P := by
          rw [hPP, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = (P * A.map star * P) * (P * B.map star * P) := by
          simp only [Matrix.mul_assoc]

private theorem inner_swap_star_mulVec {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (u v : n ⊕ n → 𝕜) :
    star (swapMatrix n 𝕜 *ᵥ star u) ⬝ᵥ (swapMatrix n 𝕜 *ᵥ star v) = star v ⬝ᵥ u := by
  let P := swapMatrix n 𝕜
  have h1 : star (P *ᵥ star u) = P *ᵥ u := by
    rw [star_mulVec_eq_map_star, map_star_swapMatrix, star_star]
  have hPT : Pᵀ = P := by
    ext (i | i) (j | j) <;> simp [P, swapMatrix, Matrix.one_apply, eq_comm]
  change star (P *ᵥ star u) ⬝ᵥ (P *ᵥ star v) = star v ⬝ᵥ u
  rw [h1, dotProduct_comm (P *ᵥ u), dotProduct_mulVec]
  conv_lhs => lhs; rhs; rw [← hPT]
  rw [vecMul_transpose, mulVec_mulVec, swapMatrix_mul_self, one_mulVec]

private theorem card_pos_eigenvalues₀_eq {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    (N : ℕ) (hcard : Fintype.card m = 2 * N)
    {W : Matrix m m 𝕜} (hW : W.IsHermitian) (hW_unit : IsUnit W)
    (P : Matrix m m 𝕜) (hPP : P * P = 1) (hP_star : P.map star = P)
    (hPW : P * W.map star * P = -W) :
    let E := EuclideanSpace 𝕜 m
    let T : E →ₗ[𝕜] E := W.toEuclideanLin
    let hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hW
    let hn : Module.finrank 𝕜 E = 2 * N := by simp [E, hcard]
    ∀ i : Fin (2 * N), 0 < hT.eigenvalues hn i ↔ i.val < N := by
  intro E T hT hn
  set ev := hT.eigenvalues hn
  set basis := hT.eigenvectorBasis hn
  have hev_ne : ∀ i : Fin (2 * N), ev i ≠ 0 := by
    intro i hi
    have hv := hT.hasEigenvector_eigenvectorBasis hn i
    have hTapp : T (basis i) = (ev i : 𝕜) • basis i := hT.apply_eigenvectorBasis hn i
    rw [hi, RCLike.ofReal_zero, zero_smul] at hTapp
    have hmul : W *ᵥ (WithLp.ofLp (basis i)) = 0 := congrArg WithLp.ofLp hTapp
    have hzero : WithLp.ofLp (basis i) = 0 :=
      Matrix.mulVec_injective_of_isUnit hW_unit (hmul.trans (mulVec_zero W).symm)
    exact hv.2 (WithLp.ofLp_injective 2 hzero)
  let J : E → E := fun x => WithLp.toLp 2 (P *ᵥ star (WithLp.ofLp x))
  have hJ_inv : ∀ x, J (J x) = x := by
    intro x
    apply WithLp.ofLp_injective 2
    simp only [J, star_mulVec_eq_map_star, hP_star, star_star, mulVec_mulVec, hPP, one_mulVec]
  have hJ_add : ∀ x y, J (x + y) = J x + J y := by
    intro x y
    apply WithLp.ofLp_injective 2
    dsimp only [J]
    rw [WithLp.ofLp_add, star_add, mulVec_add]
    rfl
  have hJ_smul : ∀ (r : ℝ) (x : E), J (r • x) = r • J x := by
    intro r x
    apply WithLp.ofLp_injective 2
    dsimp only [J]
    rw [WithLp.ofLp_smul, star_smul, star_trivial, mulVec_smul]
    rfl
  have hWP : W * P = -(P * W.map star) := by
    calc W * P = -(P * W.map star * P) * P := by rw [hPW, neg_neg]
      _ = -(P * W.map star * (P * P)) := by simp [Matrix.mul_assoc]
      _ = -(P * W.map star) := by rw [hPP, Matrix.mul_one]
  have hTJ : ∀ {μ : ℝ} {x : E}, T x = (μ : 𝕜) • x → T (J x) = ((-μ : ℝ) : 𝕜) • J x := by
    intro μ x hx
    apply WithLp.ofLp_injective 2
    have hx0 : W *ᵥ WithLp.ofLp x = (μ : 𝕜) • WithLp.ofLp x := congrArg WithLp.ofLp hx
    have hsr : star (μ : 𝕜) = (μ : 𝕜) := RCLike.conj_ofReal μ
    calc WithLp.ofLp (T (J x))
        = W *ᵥ (P *ᵥ star (WithLp.ofLp x)) := rfl
      _ = (W * P) *ᵥ star (WithLp.ofLp x) := by rw [mulVec_mulVec]
      _ = -(P * W.map star) *ᵥ star (WithLp.ofLp x) := by rw [hWP]
      _ = -(P *ᵥ (W.map star *ᵥ star (WithLp.ofLp x))) := by simp [neg_mulVec, mulVec_mulVec]
      _ = -(P *ᵥ star (W *ᵥ WithLp.ofLp x)) := by rw [star_mulVec_eq_map_star]
      _ = -(P *ᵥ star ((μ : 𝕜) • WithLp.ofLp x)) := by rw [hx0]
      _ = -(P *ᵥ ((μ : 𝕜) • star (WithLp.ofLp x))) := by rw [star_smul, hsr]
      _ = ((-μ : ℝ) : 𝕜) • (P *ᵥ star (WithLp.ofLp x)) := by
            simp [mulVec_smul, neg_smul]
      _ = WithLp.ofLp (((-μ : ℝ) : 𝕜) • J x) := rfl
  have hcard_eq : ∀ μ : ℝ,
      Finset.card {i | ev i = μ} = Finset.card {i | ev i = -μ} := by
    intro μ
    have hset1 : (Finset.univ.filter fun i : Fin (2 * N) => ev i = μ) =
        Finset.univ.filter fun i : Fin (2 * N) => (hT.eigenvalues hn i : 𝕜) = (μ : 𝕜) := by
      refine Finset.ext fun i => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ev, RCLike.ofReal_inj]
    have hset2 : (Finset.univ.filter fun i : Fin (2 * N) => ev i = -μ) =
        Finset.univ.filter fun i : Fin (2 * N) =>
          (hT.eigenvalues hn i : 𝕜) = ((-μ : ℝ) : 𝕜) := by
      refine Finset.ext fun i => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ev, RCLike.ofReal_inj]
    change (Finset.univ.filter fun i : Fin (2 * N) => ev i = μ).card =
      (Finset.univ.filter fun i : Fin (2 * N) => ev i = -μ).card
    rw [hset1, hset2, hT.card_filter_eigenvalues_eq hn (μ : 𝕜),
      hT.card_filter_eigenvalues_eq hn ((-μ : ℝ) : 𝕜)]
    let eμ : Module.End.eigenspace T (μ : 𝕜) ≃ₗ[ℝ]
        Module.End.eigenspace T ((-μ : ℝ) : 𝕜) :=
      { toFun := fun x => ⟨J x.val, Module.End.mem_eigenspace_iff.mpr
          (hTJ (Module.End.mem_eigenspace_iff.mp x.property))⟩
        invFun := fun y => ⟨J y.val, Module.End.mem_eigenspace_iff.mpr (by
          simpa using hTJ (μ := -μ) (Module.End.mem_eigenspace_iff.mp y.property))⟩
        left_inv := fun x => Subtype.ext (hJ_inv x.val)
        right_inv := fun y => Subtype.ext (hJ_inv y.val)
        map_add' := fun x y => Subtype.ext (hJ_add x.val y.val)
        map_smul' := fun r x => Subtype.ext (hJ_smul r x.val) }
    have hfr := LinearEquiv.finrank_eq eμ
    have h1 := Module.finrank_mul_finrank ℝ 𝕜 (Module.End.eigenspace T (μ : 𝕜))
    have h2 := Module.finrank_mul_finrank ℝ 𝕜 (Module.End.eigenspace T ((-μ : ℝ) : 𝕜))
    have hk_pos : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_left hk_pos (h1.trans (hfr.trans h2.symm))
  let A := Finset.univ.filter (fun i : Fin (2 * N) => 0 < ev i)
  let C := Finset.univ.filter (fun i : Fin (2 * N) => ev i < 0)
  let s := (Finset.univ.image ev).filter (0 < ·)
  have hA_sum : A.card = ∑ μ ∈ s, Finset.card {i | ev i = μ} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := ev) (t := s) (fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem ev (Finset.mem_univ i),
        (Finset.mem_filter.mp hi).2⟩)]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμ_pos : 0 < μ := (Finset.mem_filter.mp hμ).2
    have hsub : A.filter (fun i => ev i = μ) = Finset.univ.filter (fun i => ev i = μ) := by
      refine Finset.ext fun i => ?_
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact hμ_pos
    rw [hsub]
  have hC_sum : C.card = ∑ μ ∈ s, Finset.card {i | ev i = -μ} := by
    have hmap : ∀ j ∈ C, -ev j ∈ s := by
      intro j hj
      have hj_neg : ev j < 0 := (Finset.mem_filter.mp hj).2
      have hne : (Finset.univ.filter (fun i => ev i = -ev j)).Nonempty := by
        rw [← Finset.card_pos, hcard_eq (-ev j), neg_neg]
        exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      obtain ⟨i, hi⟩ := hne
      have hi_eq : ev i = -ev j := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi_eq⟩,
        neg_pos.mpr hj_neg⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := fun j => -ev j) (t := s) hmap]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμ_pos : 0 < μ := (Finset.mem_filter.mp hμ).2
    have hsub : C.filter (fun j => -ev j = μ) = Finset.univ.filter (fun j => ev j = -μ) := by
      refine Finset.ext fun j => ?_
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, neg_eq_iff_eq_neg]
      exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩
    rw [hsub]
  have hAC_eq : A.card = C.card := by
    rw [hA_sum, hC_sum]
    exact Finset.sum_congr rfl fun μ _ => hcard_eq μ
  have hAC_disj : Disjoint A C := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact lt_asymm h1 h2
  have hAC_union : A ∪ C = Finset.univ := by
    ext i
    simp only [A, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact lt_or_gt_of_ne (hev_ne i).symm
  have hA_card : A.card = N := by
    have hsum := Finset.card_union_of_disjoint hAC_disj
    rw [hAC_union, Finset.card_fin, ← hAC_eq] at hsum
    omega
  let B := Finset.univ.filter (fun i : Fin (2 * N) => i.val < N)
  have hB_card : B.card = N := by
    have himg : B = Finset.univ.image (Fin.castLE (by omega : N ≤ 2 * N)) := by
      ext i
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩
        exact k.isLt
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  have hAB_sub : A ⊆ B := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ i, ?_⟩
    by_contra hnot
    have hNi : N ≤ i.val := not_lt.mp hnot
    have hNpos : 0 < N := by omega
    let iN : Fin (2 * N) := ⟨N, by omega⟩
    have hiN_pos : 0 < ev iN := hi.2.trans_le (hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr hNi))
    have hsub : insert iN B ⊆ A := by
      intro k hk
      rw [Finset.mem_insert] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ k, ?_⟩
      rcases hk with rfl | hk
      · exact hiN_pos
      · rw [Finset.mem_filter] at hk
        exact hiN_pos.trans_le (hT.eigenvalues_antitone hn (Fin.mk_le_mk.mpr hk.2.le))
    have hiN_not_B : iN ∉ B := by simp [B, iN]
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hiN_not_B, hB_card, hA_card] at hcard_le
    omega
  have hAB : A = B := Finset.eq_of_subset_of_card_le hAB_sub (by omega)
  intro i
  have hmem := Finset.ext_iff.mp hAB i
  simpa [A, B] using hmem

private theorem exists_paired_unitary_of_anti_comm {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {W : Matrix (n ⊕ n) (n ⊕ n) 𝕜}
    (hW : W.IsHermitian) (hW_unit : IsUnit W)
    (hPW : swapMatrix n 𝕜 * W.map star * swapMatrix n 𝕜 = -W) :
    ∃ (Z : Matrix (n ⊕ n) (n ⊕ n) 𝕜) (μ : n → ℝ),
      (∀ i, 0 < μ i) ∧
      Zᴴ * Z = 1 ∧
      swapMatrix n 𝕜 * Z.map star * swapMatrix n 𝕜 = Z ∧
      W * Z = Z * Matrix.diagonal (Sum.elim (fun i => (μ i : 𝕜)) (fun i => -(μ i : 𝕜))) := by
  let P : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := swapMatrix n 𝕜
  let N := Fintype.card n
  have hcard : Fintype.card (n ⊕ n) = 2 * N := by simp [N, two_mul]
  let E := EuclideanSpace 𝕜 (n ⊕ n)
  let T : E →ₗ[𝕜] E := W.toEuclideanLin
  let hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hW
  let hn : Module.finrank 𝕜 E = 2 * N := by simp [E, hcard]
  have hpos_iff := card_pos_eigenvalues₀_eq N hcard hW hW_unit P
    (swapMatrix_mul_self n 𝕜) (map_star_swapMatrix n) hPW
  let e : n ≃ Fin N := Fintype.equivFin n
  let idx : n → Fin (2 * N) := fun i => ⟨(e i).val, by omega⟩
  let μ : n → ℝ := fun i => hT.eigenvalues hn (idx i)
  have hμ_pos : ∀ i, 0 < μ i := fun i => (hpos_iff (idx i)).mpr (e i).isLt
  let z : n → (n ⊕ n → 𝕜) := fun i => WithLp.ofLp (hT.eigenvectorBasis hn (idx i))
  have hWz : ∀ i, W *ᵥ z i = (μ i : 𝕜) • z i :=
    fun i => congrArg WithLp.ofLp (hT.apply_eigenvectorBasis hn (idx i))
  have hWP : W * P = -(P * W.map star) := by
    calc W * P = -(P * W.map star * P) * P := by rw [hPW, neg_neg]
      _ = -(P * W.map star * (P * P)) := by simp [Matrix.mul_assoc]
      _ = -(P * W.map star) := by rw [swapMatrix_mul_self, Matrix.mul_one]
  have hWPz : ∀ i, W *ᵥ (P *ᵥ star (z i)) = -(μ i : 𝕜) • (P *ᵥ star (z i)) := by
    intro i
    have hsr : star (μ i : 𝕜) = (μ i : 𝕜) := RCLike.conj_ofReal (μ i)
    calc W *ᵥ (P *ᵥ star (z i))
        = (W * P) *ᵥ star (z i) := by rw [mulVec_mulVec]
      _ = -(P * W.map star) *ᵥ star (z i) := by rw [hWP]
      _ = -(P *ᵥ (W.map star *ᵥ star (z i))) := by simp [neg_mulVec, mulVec_mulVec]
      _ = -(P *ᵥ star (W *ᵥ z i)) := by rw [star_mulVec_eq_map_star]
      _ = -(P *ᵥ star ((μ i : 𝕜) • z i)) := by rw [hWz i]
      _ = -(P *ᵥ ((μ i : 𝕜) • star (z i))) := by rw [star_smul, hsr]
      _ = -(μ i : 𝕜) • (P *ᵥ star (z i)) := by simp [mulVec_smul]
  have hzz : ∀ i j, star (z i) ⬝ᵥ z j = if i = j then 1 else 0 := by
    intro i j
    have horth := (hT.eigenvectorBasis hn).orthonormal
    have h1 := orthonormal_iff_ite.mp horth (idx i) (idx j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    have hidx : idx i = idx j ↔ i = j := by
      simp only [idx, Fin.mk.injEq, Fin.val_inj, e.injective.eq_iff]
    simpa [z, hidx] using h1
  have hzPz : ∀ i j, star (z i) ⬝ᵥ (P *ᵥ star (z j)) = 0 := by
    intro i j
    let v₁ : E := hT.eigenvectorBasis hn (idx i)
    let v₂ : E := WithLp.toLp 2 (P *ᵥ star (z j))
    have hv₁ : T v₁ = (μ i : 𝕜) • v₁ := hT.apply_eigenvectorBasis hn (idx i)
    have hv₂ : T v₂ = -(μ j : 𝕜) • v₂ := WithLp.ofLp_injective 2 (hWPz j)
    have hsym := hT v₁ v₂
    rw [hv₁, hv₂, inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at hsym
    have hmul0 : ((μ i : 𝕜) + (μ j : 𝕜)) * ⟪v₁, v₂⟫_𝕜 = 0 := by
      linear_combination hsym
    have hne : ((μ i : 𝕜) + (μ j : 𝕜)) ≠ 0 := by
      exact_mod_cast (add_pos (hμ_pos i) (hμ_pos j)).ne'
    have hinner0 : ⟪v₁, v₂⟫_𝕜 = 0 := (mul_eq_zero.mp hmul0).resolve_left hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hinner0
    exact hinner0
  let Z : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.of fun p q =>
    Sum.elim (fun j => z j p) (fun j => (P *ᵥ star (z j)) p) q
  refine ⟨Z, μ, hμ_pos, ?_, ?_, ?_⟩
  · ext q₁ q₂
    rw [Matrix.one_apply]
    rcases q₁ with i | i <;> rcases q₂ with j | j
    · change star (z i) ⬝ᵥ z j = if (Sum.inl i : n ⊕ n) = Sum.inl j then 1 else 0
      simpa using hzz i j
    · change star (z i) ⬝ᵥ (P *ᵥ star (z j)) =
        if (Sum.inl i : n ⊕ n) = Sum.inr j then 1 else 0
      simpa using hzPz i j
    · change star (P *ᵥ star (z i)) ⬝ᵥ z j =
        if (Sum.inr i : n ⊕ n) = Sum.inl j then 1 else 0
      have h := congrArg star (hzPz j i)
      rw [star_dotProduct_comm, star_zero] at h
      simpa using h
    · change star (P *ᵥ star (z i)) ⬝ᵥ (P *ᵥ star (z j)) =
        if (Sum.inr i : n ⊕ n) = Sum.inr j then 1 else 0
      have h := inner_swap_star_mulVec (z i) (z j)
      rw [hzz j i] at h
      simpa [eq_comm] using h
  · ext p q
    rcases q with j | j
    · calc (P * Z.map star * P) p (Sum.inl j)
          = (P * Z.map star) p (Sum.inr j) := by
              simp [Matrix.mul_apply, P, swapMatrix, Matrix.one_apply]
        _ = (P *ᵥ star (P *ᵥ star (z j))) p := rfl
        _ = (P *ᵥ (P *ᵥ z j)) p := by
              rw [star_mulVec_eq_map_star, map_star_swapMatrix, star_star]
        _ = z j p := by rw [mulVec_mulVec, swapMatrix_mul_self, one_mulVec]
        _ = Z p (Sum.inl j) := rfl
    · calc (P * Z.map star * P) p (Sum.inr j)
          = (P * Z.map star) p (Sum.inl j) := by
              simp [Matrix.mul_apply, P, swapMatrix, Matrix.one_apply]
        _ = (P *ᵥ star (z j)) p := rfl
        _ = Z p (Sum.inr j) := rfl
  · ext p q
    rcases q with j | j
    · calc (W * Z) p (Sum.inl j)
          = (W *ᵥ z j) p := rfl
        _ = ((μ j : 𝕜) • z j) p := by rw [hWz j]
        _ = Z p (Sum.inl j) * (μ j : 𝕜) := by simp [Z, mul_comm]
        _ = (Z * Matrix.diagonal (Sum.elim (fun i => (μ i : 𝕜))
              (fun i => -(μ i : 𝕜)))) p (Sum.inl j) := by
            simp [Matrix.mul_diagonal]
    · calc (W * Z) p (Sum.inr j)
          = (W *ᵥ (P *ᵥ star (z j))) p := rfl
        _ = (-(μ j : 𝕜) • (P *ᵥ star (z j))) p := by rw [hWPz j]
        _ = Z p (Sum.inr j) * -(μ j : 𝕜) := by simp [Z, mul_comm]
        _ = (Z * Matrix.diagonal (Sum.elim (fun i => (μ i : 𝕜))
              (fun i => -(μ i : 𝕜)))) p (Sum.inr j) := by
            simp [Matrix.mul_diagonal]

end SpectralDecomposition

/-! ### 4. Pseudo-Unitary Eigendecomposition of Positive-Definite Particle-Hole Pencils -/

section Eigendecomposition

private theorem unit_and_inv_of_conjTranspose_mul_signature_mul {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {U : Matrix (n ⊕ n) (n ⊕ n) 𝕜}
    (hU : Uᴴ * signatureMatrix n 𝕜 * U = signatureMatrix n 𝕜) :
    IsUnit U ∧
      U * signatureMatrix n 𝕜 * Uᴴ = signatureMatrix n 𝕜 ∧
      U⁻¹ = signatureMatrix n 𝕜 * Uᴴ * signatureMatrix n 𝕜 := by
  let SMat := signatureMatrix n 𝕜
  have hleft : (SMat * Uᴴ * SMat) * U = 1 := by
    calc (SMat * Uᴴ * SMat) * U
        = SMat * (Uᴴ * SMat * U) := by simp only [Matrix.mul_assoc]
      _ = SMat * SMat := by rw [hU]
      _ = 1 := signatureMatrix_mul_self n 𝕜
  have hright : U * (SMat * Uᴴ * SMat) = 1 := mul_eq_one_comm.mp hleft
  have hunit : IsUnit U := ⟨⟨U, SMat * Uᴴ * SMat, hright, hleft⟩, rfl⟩
  have hinv : U⁻¹ = SMat * Uᴴ * SMat := Matrix.inv_eq_left_inv hleft
  have hdual : U * SMat * Uᴴ = SMat := by
    calc U * SMat * Uᴴ
        = U * SMat * Uᴴ * (SMat * SMat) := by rw [signatureMatrix_mul_self, Matrix.mul_one]
      _ = (U * (SMat * Uᴴ * SMat)) * SMat := by simp only [Matrix.mul_assoc]
      _ = 1 * SMat := by rw [hright]
      _ = SMat := Matrix.one_mul SMat
  exact ⟨hunit, hdual, hinv⟩

private theorem exists_sqrt_inv_signature_conj {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {H : Matrix (n ⊕ n) (n ⊕ n) 𝕜}
    (hH : H.PosDef) (hPH : swapMatrix n 𝕜 * H.map star * swapMatrix n 𝕜 = H) :
    ∃ S : Matrix (n ⊕ n) (n ⊕ n) 𝕜,
      S * S = H ∧
      IsUnit S ∧
      (S⁻¹)ᴴ = S⁻¹ ∧
      swapMatrix n 𝕜 * (S⁻¹).map star * swapMatrix n 𝕜 = S⁻¹ ∧
      (S⁻¹ * signatureMatrix n 𝕜 * S⁻¹).IsHermitian ∧
      IsUnit (S⁻¹ * signatureMatrix n 𝕜 * S⁻¹) ∧
      swapMatrix n 𝕜 * (S⁻¹ * signatureMatrix n 𝕜 * S⁻¹).map star * swapMatrix n 𝕜 =
        -(S⁻¹ * signatureMatrix n 𝕜 * S⁻¹) ∧
      signatureMatrix n 𝕜 = S * (S⁻¹ * signatureMatrix n 𝕜 * S⁻¹) * S := by
  let P := swapMatrix n 𝕜
  let SMat := signatureMatrix n 𝕜
  have hPP := swapMatrix_mul_self n 𝕜
  have hH_nn : (0 : Matrix (n ⊕ n) (n ⊕ n) 𝕜) ≤ H := hH.posSemidef.nonneg
  obtain ⟨S, hS_eq⟩ : ∃ S, S = CFC.sqrt H := ⟨_, rfl⟩
  have hS_nn : 0 ≤ S := hS_eq ▸ CFC.sqrt_nonneg H
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef hS_nn
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hS_sq : S * S = H := hS_eq ▸ CFC.sqrt_mul_sqrt_self H hH_nn
  have hPS : P * S.map star * P = S := by
    let S' : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := P * S.map star * P
    have hS'_sq : S' * S' = H := by
      rw [← conj_swap_mul hPP rfl rfl, hS_sq, hPH]
    have hS_star_psd : (S.map star).PosSemidef := by
      have hst : S.map star = Sᵀ := by
        rw [← conjTranspose_transpose S, hS_herm.eq]
      rw [hst]
      exact hS_psd.transpose
    have hS'_psd : S'.PosSemidef := by
      have hS'_eq : S' = Pᴴ * S.map star * P := by rw [conjTranspose_swapMatrix]
      rw [hS'_eq]
      exact hS_star_psd.conjTranspose_mul_mul_same P
    exact (hS_eq ▸ CFC.sqrt_unique hS'_sq hS'_psd.nonneg).symm
  have hS_unit : IsUnit S := by
    have hdet : S.det * S.det = H.det := by rw [← Matrix.det_mul, hS_sq]
    have hdet_u : IsUnit S.det :=
      isUnit_of_mul_isUnit_left (hdet.symm ▸ (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
    exact (Matrix.isUnit_iff_isUnit_det S).mpr hdet_u
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  have hS_inv_herm : (S⁻¹)ᴴ = S⁻¹ := by
    rw [conjTranspose_nonsing_inv, hS_herm.eq]
  have hPS_inv : P * (S⁻¹).map star * P = S⁻¹ := by
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← conj_swap_mul hPP rfl hPS, Matrix.nonsing_inv_mul S hS_det]
    simp [hPP]
  let W := S⁻¹ * SMat * S⁻¹
  have hW_herm : W.IsHermitian := by
    dsimp only [W, SMat]
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hS_inv_herm,
      conjTranspose_signatureMatrix, Matrix.mul_assoc]
  have hW_unit : IsUnit W :=
    ((Matrix.isUnit_nonsing_inv_iff.mpr hS_unit).mul (isUnit_signatureMatrix n 𝕜)).mul
      (Matrix.isUnit_nonsing_inv_iff.mpr hS_unit)
  have hPW : P * W.map star * P = -W := by
    have h1 : P * (S⁻¹ * SMat).map star * P = S⁻¹ * (-SMat) :=
      conj_swap_mul hPP hPS_inv
        (by rw [map_star_signatureMatrix, swapMatrix_mul_signatureMatrix_mul_swapMatrix])
    rw [conj_swap_mul hPP h1 hPS_inv]
    simp [W]
  have hSMat_eq : SMat = S * W * S := by
    calc SMat
        = 1 * SMat * 1 := by simp
      _ = (S * S⁻¹) * SMat * (S⁻¹ * S) := by
            rw [Matrix.mul_nonsing_inv S hS_det, Matrix.nonsing_inv_mul S hS_det]
      _ = S * W * S := by simp only [W, Matrix.mul_assoc]
  exact ⟨S, hS_sq, hS_unit, hS_inv_herm, hPS_inv, hW_herm, hW_unit, hPW, hSMat_eq⟩

/-- General `[RCLike 𝕜]` pseudo-unitary spectral decomposition for positive-definite
particle-hole matrices. -/
theorem PosDef.exists_rclike_particleHole_eigendecomp {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A B : Matrix n n 𝕜}
    (hH : (Matrix.fromBlocks A B (B.map star) (A.map star)).PosDef) :
    ∃ (X Y : Matrix n n 𝕜) (ω : n → ℝ),
      (∀ i, 0 < ω i) ∧
      Matrix.fromBlocks A B (B.map star) (A.map star) *
          Matrix.fromBlocks X (Y.map star) Y (X.map star) =
        signatureMatrix n 𝕜 * Matrix.fromBlocks X (Y.map star) Y (X.map star) *
          Matrix.diagonal (Sum.elim (fun i ↦ (ω i : 𝕜)) (fun i ↦ -(ω i : 𝕜))) ∧
      (Matrix.fromBlocks X (Y.map star) Y (X.map star))ᴴ * signatureMatrix n 𝕜 *
          Matrix.fromBlocks X (Y.map star) Y (X.map star) =
        signatureMatrix n 𝕜 ∧
      Matrix.fromBlocks X (Y.map star) Y (X.map star) * signatureMatrix n 𝕜 *
          (Matrix.fromBlocks X (Y.map star) Y (X.map star))ᴴ =
        signatureMatrix n 𝕜 ∧
      (Matrix.fromBlocks X (Y.map star) Y (X.map star))⁻¹ =
        signatureMatrix n 𝕜 * (Matrix.fromBlocks X (Y.map star) Y (X.map star))ᴴ *
          signatureMatrix n 𝕜 := by
  let H : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks A B (B.map star) (A.map star)
  let P : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := swapMatrix n 𝕜
  let SMat : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := signatureMatrix n 𝕜
  have hPP := swapMatrix_mul_self n 𝕜
  have hPH : P * H.map star * P = H := swapMatrix_mul_particleHole_mul_swapMatrix A B
  obtain ⟨S, hS_sq, hS_unit, hS_inv_herm, hPS_inv, hW_herm, hW_unit, hPW, hSMat_eq⟩ :=
    exists_sqrt_inv_signature_conj hH hPH
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS_unit
  let W := S⁻¹ * SMat * S⁻¹
  obtain ⟨Z, μ, hμ_pos, hZ_herm, hPZ, hWZ_mat⟩ :=
    exists_paired_unitary_of_anti_comm hW_herm hW_unit hPW
  let Dμ : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
    Matrix.diagonal (Sum.elim (fun i => (μ i : 𝕜)) (fun i => -(μ i : 𝕜)))
  have hZWZ : Zᴴ * W * Z = Dμ := by
    rw [Matrix.mul_assoc, hWZ_mat, ← Matrix.mul_assoc, hZ_herm, Matrix.one_mul]
  let ω : n → ℝ := fun i => (μ i)⁻¹
  have hω_pos : ∀ i, 0 < ω i := fun i => inv_pos.mpr (hμ_pos i)
  let Ds : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
    Matrix.diagonal (Sum.elim (fun i => (Real.sqrt (ω i) : 𝕜))
      (fun i => (Real.sqrt (ω i) : 𝕜)))
  have hDs_herm : Dsᴴ = Ds := by
    rw [diagonal_conjTranspose]
    congr 1
    ext (i | i) <;> simp
  have hDs_star : Ds.map star = Ds := by
    rw [diagonal_map (star_zero 𝕜)]
    congr 1
    ext (i | i) <;> simp
  have hPDs : P * Ds.map star * P = Ds := by
    rw [hDs_star]
    have hDs_blocks : Ds = Matrix.fromBlocks (Matrix.diagonal fun i => (Real.sqrt (ω i) : 𝕜))
        0 0 (Matrix.diagonal fun i => (Real.sqrt (ω i) : 𝕜)) :=
      (fromBlocks_diagonal _ _).symm
    dsimp only [P]
    rw [hDs_blocks, swapMatrix, fromBlocks_multiply, fromBlocks_multiply]
    simp
  let U : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := S⁻¹ * Z * Ds
  have hPU : P * U.map star * P = U :=
    conj_swap_mul hPP (conj_swap_mul hPP hPS_inv hPZ) hPDs
  obtain ⟨X, Y, hU_blocks⟩ : ∃ X Y : Matrix n n 𝕜,
      U = Matrix.fromBlocks X (Y.map star) Y (X.map star) :=
    ⟨U.toBlocks₁₁, U.toBlocks₂₁, (swapMatrix_mul_map_star_mul_swapMatrix_eq_iff U).mp hPU⟩
  refine ⟨X, Y, ω, hω_pos, ?_, ?_⟩
  · rw [← hU_blocks]
    have hdiag_eq : Dμ * Ds *
        Matrix.diagonal (Sum.elim (fun i ↦ (ω i : 𝕜)) (fun i ↦ -(ω i : 𝕜))) = Ds := by
      simp only [Dμ, Ds, diagonal_mul_diagonal]
      congr 1
      ext (i | i)
      · simp only [Sum.elim_inl]
        have hmul : (μ i : 𝕜) * (ω i : 𝕜) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (hμ_pos i).ne'
        calc (μ i : 𝕜) * (Real.sqrt (ω i) : 𝕜) * (ω i : 𝕜)
            = ((μ i : 𝕜) * (ω i : 𝕜)) * (Real.sqrt (ω i) : 𝕜) := by ring
          _ = (Real.sqrt (ω i) : 𝕜) := by rw [hmul, one_mul]
      · simp only [Sum.elim_inr]
        have hmul : (μ i : 𝕜) * (ω i : 𝕜) = 1 := by
          exact_mod_cast mul_inv_cancel₀ (hμ_pos i).ne'
        calc -(μ i : 𝕜) * (Real.sqrt (ω i) : 𝕜) * -(ω i : 𝕜)
            = ((μ i : 𝕜) * (ω i : 𝕜)) * (Real.sqrt (ω i) : 𝕜) := by ring
          _ = (Real.sqrt (ω i) : 𝕜) := by rw [hmul, one_mul]
    calc H * U
        = (S * S) * (S⁻¹ * Z * Ds) := by rw [hS_sq]
      _ = S * (S * S⁻¹) * Z * Ds := by simp only [Matrix.mul_assoc]
      _ = S * Z * Ds := by rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
      _ = S * Z * (Dμ * Ds *
            Matrix.diagonal (Sum.elim (fun i ↦ (ω i : 𝕜)) (fun i ↦ -(ω i : 𝕜)))) := by
          rw [hdiag_eq]
      _ = S * (Z * Dμ) * Ds *
            Matrix.diagonal (Sum.elim (fun i ↦ (ω i : 𝕜)) (fun i ↦ -(ω i : 𝕜))) := by
          dsimp only [Dμ]
          simp only [Matrix.mul_assoc]
      _ = S * (W * Z) * Ds *
            Matrix.diagonal (Sum.elim (fun i ↦ (ω i : 𝕜)) (fun i ↦ -(ω i : 𝕜))) := by
          rw [hWZ_mat]
      _ = (S * W * S) * (S⁻¹ * Z * Ds) *
            Matrix.diagonal (Sum.elim (fun i ↦ (ω i : 𝕜)) (fun i ↦ -(ω i : 𝕜))) := by
          have h1 : S * (W * Z) * Ds = S * W * (S * S⁻¹) * Z * Ds := by
            rw [Matrix.mul_nonsing_inv S hS_det, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
          rw [h1]
          simp only [Matrix.mul_assoc]
      _ = SMat * U *
            Matrix.diagonal (Sum.elim (fun i ↦ (ω i : 𝕜)) (fun i ↦ -(ω i : 𝕜))) := by
          dsimp only [SMat, U]
          rw [← hSMat_eq]
  · have hU_symp : Uᴴ * SMat * U = SMat := by
      have hU_herm : Uᴴ = Ds * Zᴴ * S⁻¹ := by
        simp only [U, conjTranspose_mul, hDs_herm, hS_inv_herm, Matrix.mul_assoc]
      have hdiag_SMat : Ds * Dμ * Ds = SMat := by
        have hDs_blocks : Ds = Matrix.fromBlocks
            (Matrix.diagonal fun i => (Real.sqrt (ω i) : 𝕜)) 0 0
            (Matrix.diagonal fun i => (Real.sqrt (ω i) : 𝕜)) :=
          (fromBlocks_diagonal _ _).symm
        have hDμ_blocks : Dμ = Matrix.fromBlocks
            (Matrix.diagonal fun i => (μ i : 𝕜)) 0 0
            (Matrix.diagonal fun i => -(μ i : 𝕜)) :=
          (fromBlocks_diagonal _ _).symm
        rw [hDs_blocks, hDμ_blocks, fromBlocks_multiply, fromBlocks_multiply]
        simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.zero_mul,
          diagonal_mul_diagonal]
        dsimp only [SMat]
        rw [signatureMatrix_def]
        congr 1
        · rw [← diagonal_one]
          congr 1
          ext i
          have hsq : (Real.sqrt (ω i) : 𝕜) * (Real.sqrt (ω i) : 𝕜) = (ω i : 𝕜) := by
            exact_mod_cast Real.mul_self_sqrt (hω_pos i).le
          have hmul : (ω i : 𝕜) * (μ i : 𝕜) = 1 := by
            exact_mod_cast inv_mul_cancel₀ (hμ_pos i).ne'
          calc (Real.sqrt (ω i) : 𝕜) * (μ i : 𝕜) * (Real.sqrt (ω i) : 𝕜)
              = (Real.sqrt (ω i) : 𝕜) * (Real.sqrt (ω i) : 𝕜) * (μ i : 𝕜) := by ring
            _ = (ω i : 𝕜) * (μ i : 𝕜) := by rw [hsq]
            _ = 1 := hmul
        · have hneg1 : (-1 : Matrix n n 𝕜) = Matrix.diagonal (fun _ => (-1 : 𝕜)) := by
            rw [← diagonal_one, ← diagonal_neg]
          rw [hneg1]
          congr 1
          ext i
          have hsq : (Real.sqrt (ω i) : 𝕜) * (Real.sqrt (ω i) : 𝕜) = (ω i : 𝕜) := by
            exact_mod_cast Real.mul_self_sqrt (hω_pos i).le
          have hmul : (ω i : 𝕜) * (μ i : 𝕜) = 1 := by
            exact_mod_cast inv_mul_cancel₀ (hμ_pos i).ne'
          calc (Real.sqrt (ω i) : 𝕜) * -(μ i : 𝕜) * (Real.sqrt (ω i) : 𝕜)
              = -((Real.sqrt (ω i) : 𝕜) * (Real.sqrt (ω i) : 𝕜) * (μ i : 𝕜)) := by ring
            _ = -((ω i : 𝕜) * (μ i : 𝕜)) := by rw [hsq]
            _ = -1 := by rw [hmul]
      calc Uᴴ * SMat * U
          = (Ds * Zᴴ * S⁻¹) * SMat * (S⁻¹ * Z * Ds) := by rw [hU_herm]
        _ = Ds * (Zᴴ * (S⁻¹ * SMat * S⁻¹) * Z) * Ds := by simp only [Matrix.mul_assoc]
        _ = Ds * (Zᴴ * W * Z) * Ds := rfl
        _ = Ds * Dμ * Ds := by rw [hZWZ]
        _ = SMat := hdiag_SMat
    rw [← hU_blocks]
    obtain ⟨_, hdual, hinv⟩ := unit_and_inv_of_conjTranspose_mul_signature_mul hU_symp
    exact ⟨hU_symp, hdual, hinv⟩

/-- Pseudo-unitary spectral decomposition of a positive-definite complex particle-hole matrix:
for `A` Hermitian, `B` symmetric, and `(particleHoleMatrix A B).PosDef`, there exist `X, Y` and
strictly positive `ω : n → ℝ` such that `U = particleHoleEigenvectorMatrix X Y` satisfies
`particleHoleMatrix A B * U = signatureMatrix n ℂ * U * diagonal (Sum.elim ω (-ω))`,
`Uᴴ * signatureMatrix n ℂ * U = signatureMatrix n ℂ`,
`U * signatureMatrix n ℂ * Uᴴ = signatureMatrix n ℂ`, and
`U⁻¹ = signatureMatrix n ℂ * Uᴴ * signatureMatrix n ℂ`. -/
theorem PosDef.exists_particleHole_eigendecomp {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ}
    (hH : (particleHoleMatrix A B).PosDef) :
    ∃ (X Y : Matrix n n ℂ) (ω : n → ℝ),
      (∀ i, 0 < ω i) ∧
      particleHoleMatrix A B * particleHoleEigenvectorMatrix X Y =
        signatureMatrix n ℂ * particleHoleEigenvectorMatrix X Y *
          Matrix.diagonal (Sum.elim (fun i ↦ (ω i : ℂ)) (fun i ↦ -(ω i : ℂ))) ∧
      (particleHoleEigenvectorMatrix X Y)ᴴ * signatureMatrix n ℂ *
          particleHoleEigenvectorMatrix X Y =
        signatureMatrix n ℂ ∧
      particleHoleEigenvectorMatrix X Y * signatureMatrix n ℂ *
          (particleHoleEigenvectorMatrix X Y)ᴴ =
        signatureMatrix n ℂ ∧
      (particleHoleEigenvectorMatrix X Y)⁻¹ =
        signatureMatrix n ℂ * (particleHoleEigenvectorMatrix X Y)ᴴ *
          signatureMatrix n ℂ := by
  rw [particleHoleMatrix_def] at hH ⊢
  simp_rw [particleHoleEigenvectorMatrix_def]
  exact PosDef.exists_rclike_particleHole_eigendecomp hH

end Eigendecomposition

/-! ### 5. Resolvent Factorization -/

section Resolvent

/-- Resolvent factorization of `particleHoleMatrix A B - z • signatureMatrix n ℂ` away from the
eigenvalues `{± ω i}`: establishes invertibility and factors the inverse through
`U = particleHoleEigenvectorMatrix X Y`. -/
theorem particleHole_sub_smul_signature_inv {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {ω : n → ℝ}
    (hEig : particleHoleMatrix A B * particleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℂ * particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i ↦ (ω i : ℂ)) (fun i ↦ -(ω i : ℂ))))
    (hU : IsUnit (particleHoleEigenvectorMatrix X Y))
    {z : ℂ} (hz : ∀ i, (ω i : ℂ) - z ≠ 0 ∧ -(ω i : ℂ) - z ≠ 0) :
    IsUnit (particleHoleMatrix A B - z • signatureMatrix n ℂ) ∧
      (particleHoleMatrix A B - z • signatureMatrix n ℂ)⁻¹ =
        particleHoleEigenvectorMatrix X Y *
          Matrix.diagonal (Sum.elim (fun i ↦ ((ω i : ℂ) - z)⁻¹)
            (fun i ↦ (-(ω i : ℂ) - z)⁻¹)) *
          (particleHoleEigenvectorMatrix X Y)⁻¹ * signatureMatrix n ℂ := by
  let H := particleHoleMatrix A B
  let U := particleHoleEigenvectorMatrix X Y
  let SMat := signatureMatrix n ℂ
  let d : n ⊕ n → ℂ := Sum.elim (fun i => (ω i : ℂ) - z) (fun i => -(ω i : ℂ) - z)
  let dinv : n ⊕ n → ℂ :=
    Sum.elim (fun i => ((ω i : ℂ) - z)⁻¹) (fun i => (-(ω i : ℂ) - z)⁻¹)
  have hd_mul : Matrix.diagonal d * Matrix.diagonal dinv = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext (i | i) <;> simp [d, dinv, (hz i).1, (hz i).2]
  have hHU_sub : (H - z • SMat) * U = SMat * U * Matrix.diagonal d := by
    have hD_sub : Matrix.diagonal (Sum.elim (fun i => (ω i : ℂ)) (fun i => -(ω i : ℂ))) -
        z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) = Matrix.diagonal d := by
      ext (p | p) (q | q) <;> simp [d, Matrix.diagonal_apply, Matrix.one_apply] <;>
        split_ifs <;> ring
    calc (H - z • SMat) * U
        = H * U - z • (SMat * U) := by rw [sub_mul, smul_mul]
      _ = SMat * U * Matrix.diagonal (Sum.elim (fun i => (ω i : ℂ)) (fun i => -(ω i : ℂ))) -
            SMat * U * (z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by
          rw [hEig, Matrix.mul_smul, Matrix.mul_one]
      _ = SMat * U * (Matrix.diagonal (Sum.elim (fun i => (ω i : ℂ)) (fun i => -(ω i : ℂ))) -
            z • (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ)) := by rw [← Matrix.mul_sub]
      _ = SMat * U * Matrix.diagonal d := by rw [hD_sub]
  have hU_det : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  let R : Matrix (n ⊕ n) (n ⊕ n) ℂ := U * Matrix.diagonal dinv * U⁻¹ * SMat
  have hHR : (H - z • SMat) * R = 1 := by
    calc (H - z • SMat) * R
        = ((H - z • SMat) * U) * Matrix.diagonal dinv * U⁻¹ * SMat := by
          simp only [R, Matrix.mul_assoc]
      _ = SMat * U * (Matrix.diagonal d * Matrix.diagonal dinv) * U⁻¹ * SMat := by
          rw [hHU_sub]
          simp only [Matrix.mul_assoc]
      _ = SMat * (U * U⁻¹) * SMat := by
          rw [hd_mul, Matrix.mul_one, Matrix.mul_assoc SMat U U⁻¹]
      _ = SMat * SMat := by rw [Matrix.mul_nonsing_inv U hU_det, Matrix.mul_one]
      _ = 1 := signatureMatrix_mul_self n ℂ
  have hRH : R * (H - z • SMat) = 1 := mul_eq_one_comm.mp hHR
  refine ⟨⟨⟨H - z • SMat, R, hHR, hRH⟩, rfl⟩, ?_⟩
  exact Matrix.inv_eq_right_inv hHR

/-- Resolvent factorization of a particle-hole pencil using the pseudo-unitary relation
`Uᴴ * signatureMatrix n ℂ * U = signatureMatrix n ℂ`, which automatically supplies invertibility of
`U`. -/
theorem particleHole_sub_smul_signature_inv_of_symplectic {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {ω : n → ℝ}
    (hEig : particleHoleMatrix A B * particleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℂ * particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i ↦ (ω i : ℂ)) (fun i ↦ -(ω i : ℂ))))
    (hSymp : (particleHoleEigenvectorMatrix X Y)ᴴ * signatureMatrix n ℂ *
      particleHoleEigenvectorMatrix X Y = signatureMatrix n ℂ)
    {z : ℂ} (hz : ∀ i, (ω i : ℂ) - z ≠ 0 ∧ -(ω i : ℂ) - z ≠ 0) :
    IsUnit (particleHoleMatrix A B - z • signatureMatrix n ℂ) ∧
      (particleHoleMatrix A B - z • signatureMatrix n ℂ)⁻¹ =
        particleHoleEigenvectorMatrix X Y *
          Matrix.diagonal (Sum.elim (fun i ↦ ((ω i : ℂ) - z)⁻¹)
            (fun i ↦ (-(ω i : ℂ) - z)⁻¹)) *
          (particleHoleEigenvectorMatrix X Y)⁻¹ * signatureMatrix n ℂ :=
  particleHole_sub_smul_signature_inv hEig
    (unit_and_inv_of_conjTranspose_mul_signature_mul hSymp).1 hz

private lemma ofReal_sub_add_I_mul_ne_zero (x ω₀ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    (x : ℂ) - ((ω₀ : ℂ) + Complex.I * (γ : ℂ)) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  rw [Complex.sub_im, Complex.ofReal_im, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_im] at him
  exact hγ (by linarith)

/-- Resolvent factorization of a particle-hole pencil at any off-real complex frequency
`z = (ω₀ : ℂ) + Complex.I * (γ : ℂ)` with `γ ≠ 0`. -/
theorem particleHole_sub_smul_signature_inv_of_add_I_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B X Y : Matrix n n ℂ} {ω : n → ℝ}
    (hEig : particleHoleMatrix A B * particleHoleEigenvectorMatrix X Y =
      signatureMatrix n ℂ * particleHoleEigenvectorMatrix X Y *
        Matrix.diagonal (Sum.elim (fun i ↦ (ω i : ℂ)) (fun i ↦ -(ω i : ℂ))))
    (hU : IsUnit (particleHoleEigenvectorMatrix X Y))
    (ω₀ : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    let z : ℂ := (ω₀ : ℂ) + Complex.I * (γ : ℂ)
    IsUnit (particleHoleMatrix A B - z • signatureMatrix n ℂ) ∧
      (particleHoleMatrix A B - z • signatureMatrix n ℂ)⁻¹ =
        particleHoleEigenvectorMatrix X Y *
          Matrix.diagonal (Sum.elim (fun i ↦ ((ω i : ℂ) - z)⁻¹)
            (fun i ↦ (-(ω i : ℂ) - z)⁻¹)) *
          (particleHoleEigenvectorMatrix X Y)⁻¹ * signatureMatrix n ℂ :=
  particleHole_sub_smul_signature_inv hEig hU fun i =>
    ⟨ofReal_sub_add_I_mul_ne_zero (ω i) ω₀ hγ,
     by simpa using ofReal_sub_add_I_mul_ne_zero (-ω i) ω₀ hγ⟩

end Resolvent

end Matrix
