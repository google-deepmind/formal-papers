/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Eigenvalue–Eigenvector Identity and Cauchy-Interlacing Bounds

This module develops the Denton–Parke–Tao–Zhang eigenvector–eigenvalue identity and its
Cauchy-interlacing spectral-gap component bounds for finite-dimensional Hermitian matrices over an
arbitrary `RCLike` scalar field `𝕜` (in particular `ℝ` and `ℂ`):

1. **Adjugate conjugation and spectral factorizations**: conjugation invariance of `Matrix.adjugate`
   under mutually inverse matrices over any commutative ring, together with the unitary spectral
   factorizations of `(z • 1 - A).det` and `(z • 1 - A).adjugate` for a Hermitian matrix `A`.
2. **Denton–Parke–Tao–Zhang polynomial and product identities**: reading off the `(j, j)` cofactor
   entry yields the polynomial characteristic-minor identity
   `χ_{M_j}(X) = ∑ i, ‖v_i(j)‖² ∏_{k ≠ i} (X - λ_k)` and the universal eigenvector–eigenvalue
   product identity `‖v_i(j)‖² ∏_{k ≠ i} (λ_i - λ_k) = ∏_k (λ_i - μ_{j,k})` for any orthonormal
   eigenbasis `(v, lam)`, its `Fin (n + 1)` order-preserving principal-minor specialization, and
   its canonical specialization to `hA.eigenvectorBasis` and `hA.eigenvalues`.
3. **Simple-eigenvalue ratio formulas and Cauchy-interlacing bounds**: when an eigenvalue (in
   particular the top sorted eigenvalue `hA.eigenvalues₀ 0` on `Fin (m + 2)` under
   `hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0`) is simple, every unit eigenvector `u` shares the same
   coordinate moduli and satisfies the exact ratio identity together with two-sided
   Cauchy-interlacing spectral-gap bounds.
4. **Repeated-eigenvalue sharpness**: the `2 × 2` identity matrix counterexample demonstrating
   sharpness of the spectral-gap hypothesis.

All proofs rely solely on standard Lean axioms.

## Main declarations

* `Matrix.adjugate_conj_of_mul_eq_one`
* `Matrix.IsHermitian.det_smul_one_sub`, `Matrix.IsHermitian.adjugate_smul_one_sub`
* `Matrix.IsHermitian.charmatrix_adjugate_diag_eq_sum`
* `Matrix.IsHermitian.eigenvector_eigenvalue_identity`,
  `Matrix.IsHermitian.eigenvector_eigenvalue_identity_fin`,
  `Matrix.IsHermitian.eigenvectorBasis_eigenvalue_identity_fin`,
  `Matrix.IsHermitian.norm_sq_eigenvectorBasis_mul_prod_sub_eigenvalues`
* `Matrix.IsHermitian.norm_sq_eigenvector_of_simple_eigenvalue`,
  `Matrix.IsHermitian.norm_sq_eigenvector_of_simple_top_eigenvalue`
* `Matrix.IsHermitian.norm_sq_eigenvector_le_of_simple_top_eigenvalue`,
  `Matrix.IsHermitian.le_norm_sq_eigenvector_of_simple_top_eigenvalue`
* `Matrix.repeated_eigenvalue_one_fin_two_sharpness`

## References

* P. B. Denton, S. J. Parke, T. Tao, and X. Zhang, *Eigenvectors from eigenvalues: a survey of a
  basic identity in linear algebra*, Bull. Amer. Math. Soc. (N.S.) **59** (2022), no. 1, 31–58.
  DOI: 10.1090/bull/1722.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013.
  DOI: 10.1017/cbo9781139020411.
* Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process*, arXiv:2409.12102 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open Unitary
open scoped BigOperators InnerProductSpace Matrix Polynomial

namespace Matrix

/-! ### 1. Adjugate Conjugation and Principal Minor Helpers -/

section AdjugateHelpers

/-- Conjugation of any matrix `D` by mutually inverse matrices `U, V` (`U * V = 1`, `V * U = 1`)
commutes with `Matrix.adjugate` over any commutative ring. -/
theorem adjugate_conj_of_mul_eq_one {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V D : Matrix ι ι R) (hUV : U * V = 1) (hVU : V * U = 1) :
    adjugate (U * D * V) = U * adjugate D * V := by
  have hAdjU : adjugate U = U.det • V := by
    calc
      adjugate U = adjugate U * 1 := (mul_one _).symm
      _ = adjugate U * (U * V) := by rw [hUV]
      _ = (adjugate U * U) * V := (Matrix.mul_assoc _ _ _).symm
      _ = (U.det • (1 : Matrix ι ι R)) * V := by rw [adjugate_mul]
      _ = U.det • V := by simp
  have hAdjV : adjugate V = V.det • U := by
    calc
      adjugate V = adjugate V * 1 := (mul_one _).symm
      _ = adjugate V * (V * U) := by rw [hVU]
      _ = (adjugate V * V) * U := (Matrix.mul_assoc _ _ _).symm
      _ = (V.det • (1 : Matrix ι ι R)) * U := by rw [adjugate_mul]
      _ = V.det • U := by simp
  have hDet : V.det * U.det = 1 := by
    rw [← det_mul, hVU, det_one]
  calc
    adjugate (U * D * V) = adjugate V * adjugate (U * D) := adjugate_mul_distrib (U * D) V
    _ = adjugate V * (adjugate D * adjugate U) := by rw [adjugate_mul_distrib U D]
    _ = (V.det • U) * adjugate D * (U.det • V) := by rw [hAdjV, hAdjU, Matrix.mul_assoc]
    _ = (V.det * U.det) • (U * adjugate D * V) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
    _ = U * adjugate D * V := by rw [hDet, one_smul]

private lemma adjugate_apply_self_eq_det_submatrix {R n : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] (M : Matrix n n R) (j : n) :
    M.adjugate j j =
      (M.submatrix (Subtype.val : {x : n // x ≠ j} → n) Subtype.val).det := by
  let e : {x : n // x = j} ⊕ {x : n // x ≠ j} ≃ n := Equiv.sumCompl (· = j)
  have hblk : (M.updateRow j (Pi.single j 1)).submatrix e e =
      fromBlocks 1 0
        (M.submatrix (Subtype.val : {x : n // x ≠ j} → n) (Subtype.val : {x : n // x = j} → n))
        (M.submatrix (Subtype.val : {x : n // x ≠ j} → n) Subtype.val) := by
    ext (⟨x, rfl⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩)
    · simp [e, updateRow_apply, hy.symm]
    · simp [e, updateRow_apply, hy]
    · simp [e, updateRow_apply, hx]
    · simp [e, updateRow_apply, hx]
  rw [adjugate_apply, ← det_submatrix_equiv_self e, hblk, det_fromBlocks_zero₁₂, det_one, one_mul]

private lemma charpoly_submatrix_succAbove {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (j : Fin (n + 1)) :
    (A.submatrix j.succAbove j.succAbove).charpoly =
      (A.submatrix (Subtype.val : {x : Fin (n + 1) // x ≠ j} → Fin (n + 1))
        Subtype.val).charpoly := by
  let e : Fin n ≃ {x : Fin (n + 1) // x ≠ j} :=
    { toFun := fun k ↦ ⟨j.succAbove k, Fin.succAbove_ne j k⟩
      invFun := fun x ↦ (Fin.exists_succAbove_eq x.property).choose
      left_inv := fun k ↦ Fin.succAbove_right_injective
        (Fin.exists_succAbove_eq (Fin.succAbove_ne j k)).choose_spec
      right_inv := fun x ↦ Subtype.ext (Fin.exists_succAbove_eq x.property).choose_spec }
  have hsub_eq : A.submatrix j.succAbove j.succAbove =
      (A.submatrix (Subtype.val : {x : Fin (n + 1) // x ≠ j} → Fin (n + 1))
        Subtype.val).reindex e.symm e.symm := rfl
  rw [hsub_eq, charpoly_reindex]

private lemma smul_one_sub_conj_diagonal {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A U V : Matrix n n 𝕜} {d : n → 𝕜}
    (hUV : U * V = 1) (hA : A = U * diagonal d * V) (z : 𝕜) :
    z • (1 : Matrix n n 𝕜) - A = U * diagonal (fun k ↦ z - d k) * V := by
  have hdiag : z • (1 : Matrix n n 𝕜) - diagonal d = diagonal (fun k ↦ z - d k) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, one_apply_ne hij]
  calc
    z • (1 : Matrix n n 𝕜) - A
      = U * (z • (1 : Matrix n n 𝕜) - diagonal d) * V := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hUV, hA]
    _ = U * diagonal (fun k ↦ z - d k) * V := by rw [hdiag]

end AdjugateHelpers

/-! ### 2. Denton–Parke–Tao–Zhang Eigenvalue–Eigenvector Identity -/

section EigenvectorIdentity

section SpectralFactorization

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

private lemma smul_one_sub_eq_eigenvectorUnitary_conj (hA : A.IsHermitian) (z : 𝕜) :
    z • (1 : Matrix n n 𝕜) - A =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun k ↦ z - (hA.eigenvalues k : 𝕜)) *
        star (hA.eigenvectorUnitary : Matrix n n 𝕜) :=
  smul_one_sub_conj_diagonal (Unitary.coe_mul_star_self hA.eigenvectorUnitary)
    (by simpa [conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem) z

/-- Spectral product formula for the characteristic determinant `(z • 1 - A).det` of a Hermitian
matrix `A` at any scalar `z : 𝕜`. -/
theorem IsHermitian.det_smul_one_sub (hA : A.IsHermitian) (z : 𝕜) :
    (z • (1 : Matrix n n 𝕜) - A).det = ∏ k : n, (z - (hA.eigenvalues k : 𝕜)) := by
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [smul_one_sub_eq_eigenvectorUnitary_conj hA z, det_mul, det_mul, mul_right_comm, ← det_mul,
    hU, det_one, one_mul, det_diagonal]

/-- Unitary spectral factorization of the shifted adjugate `(z • 1 - A).adjugate` of a Hermitian
matrix `A` at any scalar `z : 𝕜`. -/
theorem IsHermitian.adjugate_smul_one_sub (hA : A.IsHermitian) (z : 𝕜) :
    (z • (1 : Matrix n n 𝕜) - A).adjugate =
      (hA.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun i ↦ ∏ k ∈ Finset.univ.erase i, (z - (hA.eigenvalues k : 𝕜))) *
        star (hA.eigenvectorUnitary : Matrix n n 𝕜) := by
  let U : Matrix n n 𝕜 := hA.eigenvectorUnitary
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [smul_one_sub_eq_eigenvectorUnitary_conj hA z,
    adjugate_conj_of_mul_eq_one U (star U) _ hU1 hU2, adjugate_diagonal]

end SpectralFactorization

section GeneralEigenbasis

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eq_unitary_mul_diagonal_of_basis {A : Matrix ι ι 𝕜}
    (v : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (lam : ι → ℝ)
    (hv : ∀ i : ι, A *ᵥ ⇑(v i) = (lam i : 𝕜) • ⇑(v i)) :
    let U : Matrix ι ι 𝕜 := (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix v.toBasis
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      A = U * diagonal (fun k ↦ (lam k : 𝕜)) * Uᴴ := by
  classical
  let U : Matrix ι ι 𝕜 := (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix v.toBasis
  have hUmem : U ∈ Matrix.unitaryGroup ι 𝕜 :=
    (EuclideanSpace.basisFun ι 𝕜).toMatrix_orthonormalBasis_mem_unitary v
  have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hUmem
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hUmem
  have hUentry : ∀ r k : ι, U r k = ⇑(v k) r := by
    intro r k
    simp only [U, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    rfl
  have hUcol : ∀ k : ι, U *ᵥ Pi.single k 1 = ⇑(v k) := by
    intro k
    ext r
    simp [hUentry r k]
  have hAU_col : ∀ k : ι,
      (A * U) *ᵥ Pi.single k 1 =
        (U * diagonal (fun r ↦ (lam r : 𝕜))) *ᵥ Pi.single k 1 := by
    intro k
    calc
      (A * U) *ᵥ Pi.single k 1 = A *ᵥ (U *ᵥ Pi.single k 1) := by rw [mulVec_mulVec]
      _ = A *ᵥ ⇑(v k) := by rw [hUcol k]
      _ = (lam k : 𝕜) • ⇑(v k) := hv k
      _ = (lam k : 𝕜) • (U *ᵥ Pi.single k 1) := by rw [hUcol k]
      _ = U *ᵥ ((lam k : 𝕜) • Pi.single k 1) := (mulVec_smul _ _ _).symm
      _ = U *ᵥ (diagonal (fun r ↦ (lam r : 𝕜)) *ᵥ Pi.single k 1) := by
          rw [diagonal_mulVec_single]
          congr 1
          ext r
          by_cases hr : r = k <;> simp [hr]
      _ = (U * diagonal (fun r ↦ (lam r : 𝕜))) *ᵥ Pi.single k 1 := by rw [mulVec_mulVec]
  have hAU : A * U = U * diagonal (fun k ↦ (lam k : 𝕜)) := by
    ext r k
    have h := congrFun (hAU_col k) r
    simpa [mulVec_single_one] using h
  refine ⟨hU1, hU2, ?_⟩
  calc
    A = A * (U * Uᴴ) := by rw [hU1, mul_one]
    _ = (A * U) * Uᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = U * diagonal (fun k ↦ (lam k : 𝕜)) * Uᴴ := by rw [hAU]

private lemma adjugate_smul_one_sub_diag_eq_sum {A : Matrix ι ι 𝕜}
    (v : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (lam : ι → ℝ)
    (hv : ∀ i : ι, A *ᵥ ⇑(v i) = (lam i : 𝕜) • ⇑(v i)) (z : 𝕜) (j : ι) :
    (z • (1 : Matrix ι ι 𝕜) - A).adjugate j j =
      ∑ i : ι, ((‖⇑(v i) j‖ ^ 2 : ℝ) : 𝕜) *
        ∏ k ∈ Finset.univ.erase i, (z - (lam k : 𝕜)) := by
  let U : Matrix ι ι 𝕜 := (EuclideanSpace.basisFun ι 𝕜).toBasis.toMatrix v.toBasis
  obtain ⟨hU1, hU2, hAeq⟩ := eq_unitary_mul_diagonal_of_basis v lam hv
  have hshift := smul_one_sub_conj_diagonal hU1 hAeq z
  rw [hshift, adjugate_conj_of_mul_eq_one U Uᴴ _ hU1 hU2, adjugate_diagonal, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_diagonal, conjTranspose_apply]
  have hUji : U j i = ⇑(v i) j := by
    simp only [U, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    rfl
  have hnorm : (⇑(v i) j : 𝕜) * star (⇑(v i) j : 𝕜) = ((‖⇑(v i) j‖ ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
  rw [hUji]
  calc
    ⇑(v i) j * (∏ k ∈ Finset.univ.erase i, (z - (lam k : 𝕜))) * star (⇑(v i) j)
      = (⇑(v i) j * star (⇑(v i) j)) * ∏ k ∈ Finset.univ.erase i, (z - (lam k : 𝕜)) := by ring
    _ = ((‖⇑(v i) j‖ ^ 2 : ℝ) : 𝕜) * ∏ k ∈ Finset.univ.erase i, (z - (lam k : 𝕜)) := by rw [hnorm]

private lemma adjugate_smul_one_sub_diag_eq_prod_submatrix {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (z : 𝕜) (j : ι) :
    (z • (1 : Matrix ι ι 𝕜) - A).adjugate j j =
      ∏ k : {k : ι // k ≠ j}, (z - ((hA.submatrix Subtype.val).eigenvalues k : 𝕜)) := by
  have hsub : ((z • (1 : Matrix ι ι 𝕜) - A).submatrix
        (Subtype.val : {k : ι // k ≠ j} → ι) Subtype.val) =
      z • (1 : Matrix {k : ι // k ≠ j} {k : ι // k ≠ j} 𝕜) -
        A.submatrix (Subtype.val : {k : ι // k ≠ j} → ι) Subtype.val := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [one_apply_ne hab, one_apply_ne (Subtype.val_injective.ne hab)]
  rw [adjugate_apply_self_eq_det_submatrix, hsub, (hA.submatrix Subtype.val).det_smul_one_sub z]

/-- **Polynomial adjugate form of the eigenvector-eigenvalue identity**: for any Hermitian matrix
`A`, orthonormal eigenbasis `(v, lam)`, and index `j`, the characteristic polynomial of the
`j`-deleted principal submatrix `A[{k // k ≠ j}, {k // k ≠ j}]` equals the weighted sum
`∑ i, ‖v i j‖² * ∏ k ≠ i, (X - lam k)`. -/
theorem IsHermitian.charmatrix_adjugate_diag_eq_sum {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (v : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (lam : ι → ℝ)
    (hv : ∀ i : ι, A *ᵥ ⇑(v i) = (lam i : 𝕜) • ⇑(v i)) (j : ι) :
    (A.submatrix (Subtype.val : {k : ι // k ≠ j} → ι) Subtype.val).charpoly =
      ∑ i : ι, Polynomial.C ((‖⇑(v i) j‖ ^ 2 : ℝ) : 𝕜) *
        ∏ k ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (lam k : 𝕜)) := by
  apply Polynomial.funext
  intro z
  change Polynomial.evalRingHom z _ = Polynomial.evalRingHom z _
  rw [(hA.submatrix Subtype.val).charpoly_eq]
  simp only [Polynomial.coe_evalRingHom, map_sum, map_prod, map_mul, map_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  exact (adjugate_smul_one_sub_diag_eq_prod_submatrix hA z j).symm.trans
    (adjugate_smul_one_sub_diag_eq_sum v lam hv z j)

/-- **Eigenvector-eigenvalue identity** (Denton–Parke–Tao–Zhang): for a Hermitian matrix `A`
with orthonormal eigenbasis `(v, lam)`, and any indices `i, j`,
`‖v_i(j)‖² ∏_{k ≠ i} (λ_i(A) - λ_k(A)) = ∏_k (λ_i(A) - λ_k(M_j))`,
where `M_j` is the principal minor obtained by deleting row and column `j`. -/
theorem IsHermitian.eigenvector_eigenvalue_identity {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (v : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (lam : ι → ℝ)
    (hv : ∀ i : ι, A *ᵥ ⇑(v i) = (lam i : 𝕜) • ⇑(v i)) (i j : ι) :
    ‖⇑(v i) j‖ ^ 2 * ∏ k ∈ Finset.univ.erase i, (lam i - lam k) =
      ∏ k : {k : ι // k ≠ j}, (lam i - (hA.submatrix Subtype.val).eigenvalues k) := by
  have hEq := (adjugate_smul_one_sub_diag_eq_sum v lam hv (lam i : 𝕜) j).symm.trans
    (adjugate_smul_one_sub_diag_eq_prod_submatrix hA (lam i : 𝕜) j)
  rw [Finset.sum_eq_single i] at hEq
  · apply RCLike.ofReal_injective (K := 𝕜)
    push_cast
    simpa only [RCLike.ofReal_pow] using hEq
  · intro r _ hri
    have hiMem : i ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩
    rw [Finset.prod_eq_zero hiMem (sub_self _), mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `Fin (n + 1)` form of the **eigenvector-eigenvalue identity**, using `j.succAbove` for the
`n × n` principal minor `M_j` obtained by deleting row and column `j`. -/
theorem IsHermitian.eigenvector_eigenvalue_identity_fin {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hA : A.IsHermitian)
    (v : OrthonormalBasis (Fin (n + 1)) 𝕜 (EuclideanSpace 𝕜 (Fin (n + 1))))
    (lam : Fin (n + 1) → ℝ)
    (hv : ∀ i : Fin (n + 1), A *ᵥ ⇑(v i) = (lam i : 𝕜) • ⇑(v i))
    (i j : Fin (n + 1)) :
    ‖⇑(v i) j‖ ^ 2 * ∏ k ∈ Finset.univ.erase i, (lam i - lam k) =
      ∏ k : Fin n, (lam i - (hA.submatrix j.succAbove).eigenvalues k) := by
  have hM₁ := hA.submatrix j.succAbove
  have hM₂ := hA.submatrix (Subtype.val : {k : Fin (n + 1) // k ≠ j} → Fin (n + 1))
  have hEv :
      ∏ k : Fin n, ((lam i : 𝕜) - (hM₁.eigenvalues k : 𝕜)) =
        ∏ k : {k : Fin (n + 1) // k ≠ j}, ((lam i : 𝕜) - (hM₂.eigenvalues k : 𝕜)) := by
    have h := congrArg (Polynomial.eval (lam i : 𝕜)) (charpoly_submatrix_succAbove A j)
    simpa only [hM₁.charpoly_eq, hM₂.charpoly_eq, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] using h
  have hEvReal :
      ∏ k : Fin n, (lam i - hM₁.eigenvalues k) =
        ∏ k : {k : Fin (n + 1) // k ≠ j}, (lam i - hM₂.eigenvalues k) := by
    apply RCLike.ofReal_injective (K := 𝕜)
    push_cast
    exact hEv
  exact (hA.eigenvector_eigenvalue_identity v lam hv i j).trans hEvReal.symm

/-- Canonical specialization of `eigenvector_eigenvalue_identity_fin` to `hA.eigenvectorBasis`
and `hA.eigenvalues`. -/
theorem IsHermitian.eigenvectorBasis_eigenvalue_identity_fin {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hA : A.IsHermitian) (i j : Fin (n + 1)) :
    ‖⇑(hA.eigenvectorBasis i) j‖ ^ 2 *
        ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
      ∏ k : Fin n, (hA.eigenvalues i - (hA.submatrix j.succAbove).eigenvalues k) :=
  hA.eigenvector_eigenvalue_identity_fin hA.eigenvectorBasis hA.eigenvalues
    (fun k ↦ by simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis k) i j

end GeneralEigenbasis

section ArbitraryIndex

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- **Denton–Parke–Tao–Zhang polynomial eigenvalue–eigenvector identity.** For any Hermitian matrix
`A : Matrix n n 𝕜` over `[RCLike 𝕜]` and indices `i j : n`, the squared coordinate modulus of the
orthonormal basis eigenvector `hA.eigenvectorBasis i` at `j` times the product of eigenvalue
differences `λ_i - λ_k` (`k ≠ i`) equals the product of `λ_i - μ_{j,k}` over the eigenvalues of the
codimension-one principal submatrix deleting row and column `j`. -/
theorem IsHermitian.norm_sq_eigenvectorBasis_mul_prod_sub_eigenvalues
    (hA : A.IsHermitian) (i j : n) :
    ‖hA.eigenvectorBasis i j‖ ^ 2 *
        ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) =
      ∏ k : {x : n // x ≠ j},
        (hA.eigenvalues i -
          (hA.submatrix (Subtype.val : {x : n // x ≠ j} → n)).eigenvalues k) :=
  hA.eigenvector_eigenvalue_identity hA.eigenvectorBasis hA.eigenvalues
    (fun k ↦ by simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis k) i j

private lemma norm_apply_eq_norm_eigenvectorBasis_of_simple (hA : A.IsHermitian) {i : n}
    (hsimple : ∀ k, k ≠ i → hA.eigenvalues k ≠ hA.eigenvalues i)
    {u : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1)
    (heig : A *ᵥ u.ofLp = (hA.eigenvalues i : 𝕜) • u.ofLp) (j : n) :
    ‖u j‖ = ‖hA.eigenvectorBasis i j‖ := by
  have hu_lin : A.toEuclideanLin u = (hA.eigenvalues i : 𝕜) • u :=
    PiLp.ext fun r ↦ congr_fun heig r
  have hsymm : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have horth : ∀ k, k ≠ i → ⟪hA.eigenvectorBasis k, u⟫_𝕜 = 0 := by
    intro k hki
    have hbk : A.toEuclideanLin (hA.eigenvectorBasis k) =
        (hA.eigenvalues k : 𝕜) • hA.eigenvectorBasis k := by
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact PiLp.ext fun r ↦ congr_fun (hA.mulVec_eigenvectorBasis k) r
    have h1 : ⟪hA.eigenvectorBasis k, A.toEuclideanLin u⟫_𝕜 =
        (hA.eigenvalues i : 𝕜) * ⟪hA.eigenvectorBasis k, u⟫_𝕜 := by
      rw [hu_lin, inner_smul_right]
    have h2 : ⟪hA.eigenvectorBasis k, A.toEuclideanLin u⟫_𝕜 =
        (hA.eigenvalues k : 𝕜) * ⟪hA.eigenvectorBasis k, u⟫_𝕜 := by
      rw [← hsymm (hA.eigenvectorBasis k) u, hbk, inner_smul_left, RCLike.conj_ofReal]
    have hdiff : (((hA.eigenvalues i - hA.eigenvalues k : ℝ) : 𝕜)) *
        ⟪hA.eigenvectorBasis k, u⟫_𝕜 = 0 := by
      push_cast
      linear_combination h1.symm.trans h2
    rcases mul_eq_zero.mp hdiff with hscalar | hinner
    · exact absurd (sub_eq_zero.mp (RCLike.ofReal_eq_zero.mp hscalar)).symm (hsimple k hki)
    · exact hinner
  have hu_eq : u = ⟪hA.eigenvectorBasis i, u⟫_𝕜 • hA.eigenvectorBasis i := by
    conv_lhs => rw [← hA.eigenvectorBasis.sum_repr u]
    rw [Finset.sum_eq_single i]
    · simp [OrthonormalBasis.repr_apply_apply]
    · intro k _ hki
      simp [OrthonormalBasis.repr_apply_apply, horth k hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hnorm_c : ‖⟪hA.eigenvectorBasis i, u⟫_𝕜‖ = 1 := by
    have h := congrArg norm hu_eq
    rw [hu, norm_smul, hA.eigenvectorBasis.orthonormal.1 i, mul_one] at h
    exact h.symm
  calc
    ‖u j‖ = ‖⟪hA.eigenvectorBasis i, u⟫_𝕜 * hA.eigenvectorBasis i j‖ := by
      rw [congrArg (fun v : EuclideanSpace 𝕜 n ↦ v j) hu_eq, PiLp.smul_apply, smul_eq_mul]
    _ = ‖hA.eigenvectorBasis i j‖ := by rw [norm_mul, hnorm_c, one_mul]

/-- **Arbitrary unit eigenvector identity at a simple eigenvalue.** If `hA.eigenvalues i` is a
simple eigenvalue of `A : Matrix n n 𝕜` (`hA : A.IsHermitian`) and `u : EuclideanSpace 𝕜 n` is any
unit eigenvector for `hA.eigenvalues i`, then `‖u j‖ ^ 2` equals the ratio of the principal
submatrix eigenvalue-difference product to the complementary eigenvalue-difference product. -/
theorem IsHermitian.norm_sq_eigenvector_of_simple_eigenvalue (hA : A.IsHermitian) {i : n}
    (hsimple : ∀ k, k ≠ i → hA.eigenvalues k ≠ hA.eigenvalues i)
    {u : EuclideanSpace 𝕜 n} (hu : ‖u‖ = 1)
    (heig : A *ᵥ u.ofLp = (hA.eigenvalues i : 𝕜) • u.ofLp) (j : n) :
    ‖u j‖ ^ 2 =
      (∏ k : {x : n // x ≠ j},
        (hA.eigenvalues i - (hA.submatrix (Subtype.val : {x : n // x ≠ j} → n)).eigenvalues k)) /
      (∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k)) := by
  have hdenom : ∏ k ∈ Finset.univ.erase i, (hA.eigenvalues i - hA.eigenvalues k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr (hsimple k (Finset.mem_erase.mp hk).1).symm
  rw [norm_apply_eq_norm_eigenvectorBasis_of_simple hA hsimple hu heig j, eq_div_iff hdenom]
  exact hA.norm_sq_eigenvectorBasis_mul_prod_sub_eigenvalues i j

end ArbitraryIndex

section SimpleTopEigenvalue

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜}

private lemma multiset_map_eigenvalues_eq_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    Multiset.map hB.eigenvalues Finset.univ.val =
      Multiset.map hB.eigenvalues₀ Finset.univ.val := by
  have h := congrArg (Multiset.map (RCLike.re : 𝕜 → ℝ))
    (hB.roots_charpoly_eq_eigenvalues.symm.trans hB.roots_charpoly_eq_eigenvalues₀)
  simpa only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] using h

private lemma fin_cast_card_zero (k : ℕ) :
    Fin.cast (Fintype.card_fin (k + 1)).symm (0 : Fin (k + 1)) =
      (0 : Fin (Fintype.card (Fin (k + 1)))) := by
  ext; simp

private lemma fin_cast_card_one (k : ℕ) :
    Fin.cast (Fintype.card_fin (k + 2)).symm (1 : Fin (k + 2)) =
      (1 : Fin (Fintype.card (Fin (k + 2)))) := by
  ext
  change 1 = 1 % Fintype.card (Fin (k + 2))
  rw [Fintype.card_fin, Nat.mod_eq_of_lt (by omega)]

private lemma eigenvalues₀_lt_zero_of_ne_zero (hA : A.IsHermitian)
    (hgap : hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0)
    {r : Fin (Fintype.card (Fin (m + 2)))} (hr : r ≠ 0) :
    hA.eigenvalues₀ r < hA.eigenvalues₀ 0 := by
  have hr_pos : 0 < r.val := by
    by_contra h0
    exact hr (Fin.ext (by simpa using Nat.eq_zero_of_le_zero (not_lt.mp h0)))
  have h1val : (1 : Fin (Fintype.card (Fin (m + 2)))).val = 1 := by
    change 1 % Fintype.card (Fin (m + 2)) = 1
    rw [Fintype.card_fin, Nat.mod_eq_of_lt (by omega)]
  exact (hA.eigenvalues₀_antitone (by rw [Fin.le_def, h1val]; omega)).trans_lt hgap

private lemma eigenvalues₀_sub_pos_of_ne_zero (hA : A.IsHermitian)
    (hgap : hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0) {r : Fin (m + 2)} (hr : r ≠ 0) :
    0 < hA.eigenvalues₀ 0 - hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 2)).symm r) := by
  refine sub_pos.mpr (eigenvalues₀_lt_zero_of_ne_zero hA hgap fun h0 ↦ hr ?_)
  ext
  simpa using congrArg Fin.val h0

private lemma eigenvalues₀_submatrix_zero_le (hA : A.IsHermitian) (j : Fin (m + 2)) :
    (hA.submatrix j.succAbove).eigenvalues₀ 0 ≤ hA.eigenvalues₀ 0 := by
  have h := hA.eigenvalues₀_submatrix_le j.succAboveEmb 0
  rwa [show Fin.castLE (Fintype.card_le_of_embedding j.succAboveEmb) 0 = 0 by ext; simp] at h

/-- **Arbitrary unit eigenvector identity for a simple top eigenvalue on `Fin (m + 2)`.** If
`A : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜` is Hermitian with simple top eigenvalue
`hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0`, and `u : EuclideanSpace 𝕜 (Fin (m + 2))` satisfies
`‖u‖ = 1` and `A *ᵥ u.ofLp = (hA.eigenvalues₀ 0 : 𝕜) • u.ofLp`, then for every `j : Fin (m + 2)`,
`‖u j‖ ^ 2` is the ratio of `∏ k, (λ₀(A) - λ_k(A^{(j)}))` to `∏ k, (λ₀(A) - λ_{k+1}(A))`. -/
theorem IsHermitian.norm_sq_eigenvector_of_simple_top_eigenvalue (hA : A.IsHermitian)
    (hgap : hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0)
    {u : EuclideanSpace 𝕜 (Fin (m + 2))} (hu : ‖u‖ = 1)
    (heig : A *ᵥ u.ofLp = (hA.eigenvalues₀ 0 : 𝕜) • u.ofLp) (j : Fin (m + 2)) :
    ‖u j‖ ^ 2 =
      (∏ k : Fin (m + 1),
        (hA.eigenvalues₀ 0 -
          (hA.submatrix j.succAbove).eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 1)).symm k))) /
      (∏ k : Fin (m + 1),
        (hA.eigenvalues₀ 0 -
          hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 2)).symm k.succ))) := by
  have hms := multiset_map_eigenvalues_eq_eigenvalues₀ hA
  have hcount₀ : Multiset.count (hA.eigenvalues₀ 0)
      (Multiset.map hA.eigenvalues₀ Finset.univ.val) = 1 := by
    rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val]
    have hfilt : Finset.univ.filter (fun r ↦ hA.eigenvalues₀ 0 = hA.eigenvalues₀ r) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun heq ↦ by_contra fun hr ↦ (eigenvalues₀_lt_zero_of_ne_zero hA hgap hr).ne' heq,
        fun hr ↦ hr ▸ rfl⟩
    rw [hfilt, Finset.card_singleton]
  have hcard : (Finset.univ.filter (fun r ↦ hA.eigenvalues₀ 0 = hA.eigenvalues r)).card = 1 := by
    rw [← Finset.card_val, Finset.filter_val, ← Multiset.count_map, hms, hcount₀]
  obtain ⟨i₀, hi₀_set⟩ := Finset.card_eq_one.mp hcard
  have hi₀_mem : i₀ ∈ Finset.univ.filter (fun r ↦ hA.eigenvalues₀ 0 = hA.eigenvalues r) :=
    hi₀_set ▸ Finset.mem_singleton_self i₀
  have hi₀_eq : hA.eigenvalues i₀ = hA.eigenvalues₀ 0 := (Finset.mem_filter.mp hi₀_mem).2.symm
  have hi₀_simple : ∀ k, k ≠ i₀ → hA.eigenvalues k ≠ hA.eigenvalues i₀ := by
    intro k hki heq
    have hk_mem : k ∈ Finset.univ.filter (fun r ↦ hA.eigenvalues₀ 0 = hA.eigenvalues r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi₀_eq.symm.trans heq.symm⟩
    rw [hi₀_set, Finset.mem_singleton] at hk_mem
    exact hki hk_mem
  have heig' : A *ᵥ u.ofLp = (hA.eigenvalues i₀ : 𝕜) • u.ofLp := hi₀_eq.symm ▸ heig
  rw [hA.norm_sq_eigenvector_of_simple_eigenvalue hi₀_simple hu heig' j, hi₀_eq]
  congr 1
  · have hchar := charpoly_submatrix_succAbove A j
    have hroots := congrArg (Multiset.map (RCLike.re : 𝕜 → ℝ))
      (((hA.submatrix (Subtype.val : {x : Fin (m + 2) // x ≠ j} → Fin (m + 2))
        ).roots_charpoly_eq_eigenvalues.symm.trans (congrArg Polynomial.roots hchar.symm)).trans
        (hA.submatrix j.succAbove).roots_charpoly_eq_eigenvalues₀)
    simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re] at hroots
    have hprod := congrArg (fun M : Multiset ℝ ↦ (M.map (fun x ↦ hA.eigenvalues₀ 0 - x)).prod)
      hroots
    simp only [Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod] at hprod
    rw [hprod]
    exact Fintype.prod_equiv (finCongr (Fintype.card_fin (m + 1))) _ _ fun _ ↦ by congr 2
  · have herase_lhs : Multiset.map hA.eigenvalues Finset.univ.val =
        hA.eigenvalues₀ 0 ::ₘ Multiset.map hA.eigenvalues (Finset.univ.erase i₀).val := by
      rw [← hi₀_eq, ← Multiset.map_cons, Finset.erase_val,
        Multiset.cons_erase (Finset.mem_univ i₀)]
    have herase_rhs : Multiset.map hA.eigenvalues₀ Finset.univ.val =
        hA.eigenvalues₀ 0 ::ₘ Multiset.map hA.eigenvalues₀ (Finset.univ.erase 0).val := by
      rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (Finset.mem_univ 0)]
    have herase_ms : Multiset.map hA.eigenvalues (Finset.univ.erase i₀).val =
        Multiset.map hA.eigenvalues₀ (Finset.univ.erase 0).val :=
      Multiset.cons_inj_right _ |>.mp (herase_lhs.symm.trans (hms.trans herase_rhs))
    have hprod := congrArg (fun M : Multiset ℝ ↦ (M.map (fun x ↦ hA.eigenvalues₀ 0 - x)).prod)
      herase_ms
    simp only [Multiset.map_map, Function.comp_def] at hprod
    change (Multiset.map (fun k ↦ hA.eigenvalues₀ 0 - hA.eigenvalues k)
      (Finset.univ.erase i₀).val).prod = _
    rw [hprod]
    change ∏ idx ∈ Finset.univ.erase (0 : Fin (Fintype.card (Fin (m + 2)))),
        (hA.eigenvalues₀ 0 - hA.eigenvalues₀ idx) = _
    have hcast_prod : (∏ r : Fin (m + 2),
          (if r = 0 then 1
            else hA.eigenvalues₀ 0 -
              hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 2)).symm r))) =
        ∏ idx ∈ Finset.univ.erase (0 : Fin (Fintype.card (Fin (m + 2)))),
          (hA.eigenvalues₀ 0 - hA.eigenvalues₀ idx) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : Fin (m + 2)))]
      simp only [↓reduceIte, mul_one]
      refine Finset.prod_bij (fun r _ ↦ Fin.cast (Fintype.card_fin (m + 2)).symm r) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_erase] at hr ⊢
        exact ⟨fun h0 ↦ hr.1 (Fin.ext (by simpa using congrArg Fin.val h0)), Finset.mem_univ _⟩
      · intro a _ b _ hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro idx hidx
        refine ⟨Fin.cast (Fintype.card_fin (m + 2)) idx, ?_, by ext; simp⟩
        rw [Finset.mem_erase] at hidx ⊢
        exact ⟨fun h0 ↦ hidx.1 (Fin.ext (by simpa using congrArg Fin.val h0)), Finset.mem_univ _⟩
      · intro r hr
        simp [(Finset.mem_erase.mp hr).1]
    rw [← hcast_prod, Fin.prod_univ_succ]
    simp only [↓reduceIte, one_mul]
    exact Finset.prod_congr rfl fun k _ ↦ by simp [Fin.succ_ne_zero k]

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs1 := ih fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Cauchy-interlacing spectral-gap component upper bound.** For a Hermitian matrix
`A : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜` with `hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0`, every unit
top eigenvector `u` satisfies
`‖u j‖ ^ 2 ≤ (hA.eigenvalues₀ 0 - (hA.submatrix j.succAbove).eigenvalues₀ 0) /
  (hA.eigenvalues₀ 0 - hA.eigenvalues₀ 1)`. -/
theorem IsHermitian.norm_sq_eigenvector_le_of_simple_top_eigenvalue (hA : A.IsHermitian)
    (hgap : hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0)
    {u : EuclideanSpace 𝕜 (Fin (m + 2))} (hu : ‖u‖ = 1)
    (heig : A *ᵥ u.ofLp = (hA.eigenvalues₀ 0 : 𝕜) • u.ofLp) (j : Fin (m + 2)) :
    ‖u j‖ ^ 2 ≤
      (hA.eigenvalues₀ 0 - (hA.submatrix j.succAbove).eigenvalues₀ 0) /
        (hA.eigenvalues₀ 0 - hA.eigenvalues₀ 1) := by
  rw [hA.norm_sq_eigenvector_of_simple_top_eigenvalue hgap hu heig j,
    ← Finset.prod_div_distrib, Fin.prod_univ_succ, fin_cast_card_zero, Fin.succ_zero_eq_one,
    fin_cast_card_one]
  have hhead_nonneg : 0 ≤ (hA.eigenvalues₀ 0 - (hA.submatrix j.succAbove).eigenvalues₀ 0) /
      (hA.eigenvalues₀ 0 - hA.eigenvalues₀ 1) :=
    div_nonneg (sub_nonneg.mpr (eigenvalues₀_submatrix_zero_le hA j)) (sub_nonneg.mpr hgap.le)
  have htail_le_one : (∏ r : Fin m,
        (hA.eigenvalues₀ 0 -
          (hA.submatrix j.succAbove).eigenvalues₀
            (Fin.cast (Fintype.card_fin (m + 1)).symm r.succ)) /
        (hA.eigenvalues₀ 0 -
          hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 2)).symm r.succ.succ))) ≤ 1 := by
    refine prod_le_one_real Finset.univ _ (fun r _ ↦ ?_) (fun r _ ↦ ?_)
    · set idx : Fin (Fintype.card (Fin (m + 1))) :=
        Fin.cast (Fintype.card_fin (m + 1)).symm r.succ
      have hμ_le : (hA.submatrix j.succAbove).eigenvalues₀ idx ≤ hA.eigenvalues₀ 0 :=
        (hA.eigenvalues₀_submatrix_le j.succAboveEmb idx).trans
          (hA.eigenvalues₀_antitone (Fin.zero_le _))
      exact div_nonneg (sub_nonneg.mpr hμ_le)
        (eigenvalues₀_sub_pos_of_ne_zero hA hgap (Fin.succ_ne_zero _)).le
    · set idx : Fin (Fintype.card (Fin (m + 1))) :=
        Fin.cast (Fintype.card_fin (m + 1)).symm r.succ
      have hden_pos := eigenvalues₀_sub_pos_of_ne_zero hA hgap (Fin.succ_ne_zero r.succ)
      have hinter := hA.eigenvalues₀_le_eigenvalues₀_submatrix j.succAboveEmb idx
      have hidx_eq : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding j.succAboveEmb))
          (idx.addNat (Fintype.card (Fin (m + 2)) - Fintype.card (Fin (m + 1)))) =
          Fin.cast (Fintype.card_fin (m + 2)).symm r.succ.succ := by
        ext; simp [idx, Fintype.card_fin]
      rw [hidx_eq] at hinter
      exact (div_le_one hden_pos).mpr (sub_le_sub_left hinter _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left htail_le_one hhead_nonneg

/-- **Cauchy-interlacing spectral-spread component lower bound.** Under the hypotheses of
`norm_sq_eigenvector_le_of_simple_top_eigenvalue`, every unit top eigenvector `u` also satisfies the
companion lower bound controlled by the spectral spread `λ₀(A) - λ_{m+1}(A)`. -/
theorem IsHermitian.le_norm_sq_eigenvector_of_simple_top_eigenvalue (hA : A.IsHermitian)
    (hgap : hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0)
    {u : EuclideanSpace 𝕜 (Fin (m + 2))} (hu : ‖u‖ = 1)
    (heig : A *ᵥ u.ofLp = (hA.eigenvalues₀ 0 : 𝕜) • u.ofLp) (j : Fin (m + 2)) :
    (hA.eigenvalues₀ 0 - (hA.submatrix j.succAbove).eigenvalues₀ 0) /
        (hA.eigenvalues₀ 0 -
          hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 2)).symm (Fin.last (m + 1)))) ≤
      ‖u j‖ ^ 2 := by
  rw [hA.norm_sq_eigenvector_of_simple_top_eigenvalue hgap hu heig j,
    Fin.prod_univ_succ, Fin.prod_univ_castSucc, fin_cast_card_zero, Fin.succ_last,
    mul_comm (∏ r : Fin m, _), ← div_mul_div_comm, ← Finset.prod_div_distrib]
  have hlast_pos := eigenvalues₀_sub_pos_of_ne_zero hA hgap (Fin.last_pos.ne')
  have hpref_nonneg : 0 ≤ (hA.eigenvalues₀ 0 - (hA.submatrix j.succAbove).eigenvalues₀ 0) /
      (hA.eigenvalues₀ 0 -
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 2)).symm (Fin.last (m + 1)))) :=
    div_nonneg (sub_nonneg.mpr (eigenvalues₀_submatrix_zero_le hA j)) hlast_pos.le
  have hone_le_tail : 1 ≤ ∏ r : Fin m,
      (hA.eigenvalues₀ 0 -
        (hA.submatrix j.succAbove).eigenvalues₀
          (Fin.cast (Fintype.card_fin (m + 1)).symm r.succ)) /
      (hA.eigenvalues₀ 0 -
        hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 2)).symm r.castSucc.succ)) := by
    refine one_le_prod_real Finset.univ _ fun r _ ↦ ?_
    set idx : Fin (Fintype.card (Fin (m + 1))) :=
      Fin.cast (Fintype.card_fin (m + 1)).symm r.succ
    have hden_pos := eigenvalues₀_sub_pos_of_ne_zero hA hgap (Fin.succ_ne_zero r.castSucc)
    have hinter := hA.eigenvalues₀_submatrix_le j.succAboveEmb idx
    have hidx_eq : Fin.castLE (Fintype.card_le_of_embedding j.succAboveEmb) idx =
        Fin.cast (Fintype.card_fin (m + 2)).symm r.castSucc.succ := by
      ext; simp [idx]
    rw [hidx_eq] at hinter
    exact (one_le_div hden_pos).mpr (sub_le_sub_left hinter _)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hone_le_tail hpref_nonneg

end SimpleTopEigenvalue

end EigenvectorIdentity

/-! ### 3. Concrete Witnesses and Repeated-Eigenvalue Sharpness -/

section Witnesses

private lemma det_eigenvalues₀_smul_one_sub_eq_zero {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) (k : Fin (Fintype.card (Fin N))) :
    (((hM.eigenvalues₀ k : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det = 0 := by
  have hmem : hM.eigenvalues₀ k ∈ Multiset.map hM.eigenvalues Finset.univ.val := by
    rw [multiset_map_eigenvalues_eq_eigenvalues₀ hM]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
  rw [hM.det_smul_one_sub]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma eigenvalues₀_of_eq_scalar {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) {c : ℝ} (hEq : M = ((c : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
    (k : Fin (Fintype.card (Fin N))) :
    hM.eigenvalues₀ k = c := by
  have hdet := det_eigenvalues₀_smul_one_sub_eq_zero hM k
  have hsub : (((hM.eigenvalues₀ k : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - M) =
      ((hM.eigenvalues₀ k - c : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    ext i j
    have hij_eq := congr_fun (congr_fun hEq i) j
    by_cases hij : i = j
    · subst hij; simp [hij_eq]
    · simp [hij_eq, hij]
  have hN : N ≠ 0 := by
    have hk : (k : ℕ) < N := k.isLt.trans_eq (Fintype.card_fin N)
    omega
  rw [hsub, det_smul, det_one, mul_one, Fintype.card_fin, pow_eq_zero_iff hN] at hdet
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hdet)

private lemma sum_eigenvalues₀_eq_re_trace {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) :
    (∑ k : Fin N, hM.eigenvalues₀ (Fin.cast (Fintype.card_fin N).symm k)) = M.trace.re := by
  have hms := congrArg Multiset.sum (multiset_map_eigenvalues_eq_eigenvalues₀ hM)
  simp only [← Finset.sum_eq_multiset_sum] at hms
  have htr : (∑ i : Fin N, hM.eigenvalues i) = M.trace.re := by
    simpa using congrArg Complex.re hM.trace_eq_sum_eigenvalues.symm
  rw [← htr, hms]
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin N).symm) _ _ fun _ ↦ rfl

-- Concrete `2 × 2` non-real complex Hermitian witness `A = [[2, i], [-i, 2]]` verifying the
-- simple-top-eigenvalue identity (`λ₀ = 3 > 1 = λ₁`, `‖u j‖ ^ 2 = 1 / 2`).
example :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (u : EuclideanSpace ℂ (Fin 2)),
      A 0 1 = Complex.I ∧
      hA.eigenvalues₀ 0 = 3 ∧
      hA.eigenvalues₀ 1 = 1 ∧
      ‖u‖ = 1 ∧
      A *ᵥ u.ofLp = (hA.eigenvalues₀ 0 : ℂ) • u.ofLp ∧
      (∀ j : Fin 2, ‖u j‖ ^ 2 = 1 / 2 ∧
        (hA.eigenvalues₀ 0 - (hA.submatrix j.succAbove).eigenvalues₀ 0) /
          (hA.eigenvalues₀ 0 - hA.eigenvalues₀ 1) = 1 / 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := of ![![2, Complex.I], ![-Complex.I, 2]]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hroot : ∀ k : Fin (Fintype.card (Fin 2)),
      hA.eigenvalues₀ k = 3 ∨ hA.eigenvalues₀ k = 1 := by
    intro k
    set x : ℝ := hA.eigenvalues₀ k
    have hdet := det_eigenvalues₀_smul_one_sub_eq_zero hA k
    rw [det_fin_two] at hdet
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
      of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, zero_sub, sub_neg_eq_add] at hdet
    have hfac : (((x - 3) * (x - 1) : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hdet - Complex.I_sq
    rcases mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hfac) with h3 | h1
    · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum : hA.eigenvalues₀ 0 + hA.eigenvalues₀ 1 = 4 := by
    have h := sum_eigenvalues₀_eq_re_trace hA
    rw [Fin.sum_univ_two, fin_cast_card_zero, fin_cast_card_one, trace_fin_two] at h
    simp [A] at h
    linarith
  have hant : hA.eigenvalues₀ 1 ≤ hA.eigenvalues₀ 0 :=
    hA.eigenvalues₀_antitone (Fin.zero_le 1)
  have heig01 : hA.eigenvalues₀ 0 = 3 ∧ hA.eigenvalues₀ 1 = 1 := by
    rcases hroot 0 with h0 | h0 <;> rcases hroot 1 with h1 | h1 <;> constructor <;> linarith
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![s, -Complex.I * s]
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp [u, s]; norm_num
  have hu_eig : A *ᵥ u.ofLp = (hA.eigenvalues₀ 0 : ℂ) • u.ofLp := by
    rw [heig01.1]
    push_cast
    ext i
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp only [A, u, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      linear_combination -Complex.I_sq * s
    · simp only [A, u, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
      ring
  refine ⟨A, hA, u, by simp [A], heig01.1, heig01.2, hu_norm, hu_eig, fun j ↦ ?_⟩
  have hμ0 : (hA.submatrix j.succAbove).eigenvalues₀ 0 = 2 :=
    eigenvalues₀_of_eq_scalar (hA.submatrix j.succAbove)
      (by ext a b; fin_cases a; fin_cases b; fin_cases j <;> simp [A]) 0
  have hgap : hA.eigenvalues₀ 1 < hA.eigenvalues₀ 0 := by linarith [heig01.1, heig01.2]
  have hratio : (hA.eigenvalues₀ 0 - (hA.submatrix j.succAbove).eigenvalues₀ 0) /
      (hA.eigenvalues₀ 0 - hA.eigenvalues₀ 1) = 1 / 2 := by
    rw [heig01.1, heig01.2, hμ0]; norm_num
  refine ⟨?_, hratio⟩
  have hle := hA.norm_sq_eigenvector_le_of_simple_top_eigenvalue hgap hu_norm hu_eig j
  have hge := hA.le_norm_sq_eigenvector_of_simple_top_eigenvalue hgap hu_norm hu_eig j
  have hlast : Fin.cast (Fintype.card_fin 2).symm (Fin.last 1) = 1 := fin_cast_card_one 0
  rw [hlast, hratio] at hge
  rw [hratio] at hle
  linarith

-- Concrete `3 × 3` Hermitian witness `C = [[2, 0, 1], [0, 2, 0], [1, 0, 2]]` with simple
-- eigenvalues `3 > 2 > 1` where the exact Denton–Parke–Tao–Zhang identity gives `‖u 0‖ ^ 2 = 1 / 2`
-- while the Cauchy-interlacing upper bound gives `1` (`‖u 0‖ ^ 2 < 1`).
example :
    ∃ (C : Matrix (Fin 3) (Fin 3) ℂ) (hC : C.IsHermitian) (u : EuclideanSpace ℂ (Fin 3)),
      hC.eigenvalues₀ 0 = 3 ∧
      hC.eigenvalues₀ 1 = 2 ∧
      ‖u‖ = 1 ∧
      C *ᵥ u.ofLp = (hC.eigenvalues₀ 0 : ℂ) • u.ofLp ∧
      ‖u 0‖ ^ 2 = 1 / 2 ∧
      ‖u 0‖ ^ 2 <
        (hC.eigenvalues₀ 0 - (hC.submatrix (0 : Fin 3).succAbove).eigenvalues₀ 0) /
          (hC.eigenvalues₀ 0 - hC.eigenvalues₀ 1) := by
  let C : Matrix (Fin 3) (Fin 3) ℂ := of ![![2, 0, 1], ![0, 2, 0], ![1, 0, 2]]
  have hC : C.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hroot : ∀ k : Fin (Fintype.card (Fin 3)),
      hC.eigenvalues₀ k = 3 ∨ hC.eigenvalues₀ k = 2 ∨ hC.eigenvalues₀ k = 1 := by
    intro k
    set x : ℝ := hC.eigenvalues₀ k
    have hdet := det_eigenvalues₀_smul_one_sub_eq_zero hC k
    have hm : ((x : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - C) =
        of ![![(x : ℂ) - 2, 0, -1], ![0, (x : ℂ) - 2, 0], ![-1, 0, (x : ℂ) - 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [C]
    rw [hm, det_fin_three] at hdet
    simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hdet
    have hfac : (((x - 3) * (x - 2) * (x - 1) : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hdet
    rcases mul_eq_zero.mp (Complex.ofReal_eq_zero.mp hfac) with h32 | h1
    · rcases mul_eq_zero.mp h32 with h3 | h2
      · exact Or.inl (sub_eq_zero.mp h3)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h1))
  let idx2 : Fin (Fintype.card (Fin 3)) := Fin.cast (Fintype.card_fin 3).symm (2 : Fin 3)
  have hsum : hC.eigenvalues₀ 0 + hC.eigenvalues₀ 1 + hC.eigenvalues₀ idx2 = 6 := by
    have h := sum_eigenvalues₀_eq_re_trace hC
    rw [Fin.sum_univ_three, fin_cast_card_zero, fin_cast_card_one, trace_fin_three] at h
    simp [C] at h
    linarith
  have hprod : hC.eigenvalues₀ 0 * hC.eigenvalues₀ 1 * hC.eigenvalues₀ idx2 = 6 := by
    have hms := congrArg Multiset.prod (multiset_map_eigenvalues_eq_eigenvalues₀ hC)
    simp only [← Finset.prod_eq_multiset_prod] at hms
    have hdt6 : C.det = 6 := by rw [det_fin_three]; simp [C]; norm_num
    have hdt_re : (∏ i : Fin 3, hC.eigenvalues i) = 6 := by
      have h : (((∏ i : Fin 3, hC.eigenvalues i : ℝ) : ℂ)) = 6 := by
        simpa using hC.det_eq_prod_eigenvalues.symm.trans hdt6
      exact_mod_cast h
    rw [hms] at hdt_re
    have heq := Fintype.prod_equiv (finCongr (Fintype.card_fin 3).symm)
      (fun k : Fin 3 ↦ hC.eigenvalues₀ (Fin.cast (Fintype.card_fin 3).symm k))
      hC.eigenvalues₀ fun _ ↦ rfl
    rw [Fin.prod_univ_three, fin_cast_card_zero, fin_cast_card_one] at heq
    linarith
  have hant01 : hC.eigenvalues₀ 1 ≤ hC.eigenvalues₀ 0 :=
    hC.eigenvalues₀_antitone (Fin.zero_le 1)
  have hant12 : hC.eigenvalues₀ idx2 ≤ hC.eigenvalues₀ 1 := by
    refine hC.eigenvalues₀_antitone ?_
    rw [Fin.le_def]
    change 1 % Fintype.card (Fin 3) ≤ 2
    rw [Fintype.card_fin]; norm_num
  have heig01 : hC.eigenvalues₀ 0 = 3 ∧ hC.eigenvalues₀ 1 = 2 := by
    rcases hroot 0 with h0 | h0 | h0 <;> rcases hroot 1 with h1 | h1 | h1 <;>
      rcases hroot idx2 with h2 | h2 | h2 <;>
      first
      | exact ⟨h0, h1⟩
      | (exfalso; linarith [h0, h1, h2, hsum, hant01, hant12])
      | (exfalso; rw [h0, h1, h2] at hprod; norm_num at hprod)
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let u : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![s, 0, s]
  have hu_norm : ‖u‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp [u, s]; norm_num
  have hu_eig : C *ᵥ u.ofLp = (hC.eigenvalues₀ 0 : ℂ) • u.ofLp := by
    rw [heig01.1]
    ext i
    fin_cases i <;> simp [C, u, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have hu0 : ‖u 0‖ ^ 2 = 1 / 2 := by simp [u, s]
  have hμ0 : (hC.submatrix (0 : Fin 3).succAbove).eigenvalues₀ 0 = 2 :=
    eigenvalues₀_of_eq_scalar (hC.submatrix (0 : Fin 3).succAbove)
      (by ext a b; fin_cases a <;> fin_cases b <;> simp [C]) 0
  refine ⟨C, hC, u, heig01.1, heig01.2, hu_norm, hu_eig, hu0, ?_⟩
  rw [hu0, heig01.1, heig01.2, hμ0]
  norm_num

/-- **Repeated-eigenvalue sharpness counterexample.** For `1 : Matrix (Fin 2) (Fin 2) ℂ`, the top
eigenvalue `1` has multiplicity `2` (`eigenvalues₀ 1 = eigenvalues₀ 0`), and two unit eigenvectors
`u₁, u₂` for `eigenvalues₀ 0` have `‖u₁ 0‖ ^ 2 = 1 ≠ 0 = ‖u₂ 0‖ ^ 2`, showing that the
spectral-gap hypothesis `eigenvalues₀ 1 < eigenvalues₀ 0` in
`norm_sq_eigenvector_of_simple_top_eigenvalue` is essential. -/
theorem repeated_eigenvalue_one_fin_two_sharpness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let hA : A.IsHermitian := isHermitian_one
    hA.eigenvalues₀ 1 = hA.eigenvalues₀ 0 ∧
      ∃ u₁ u₂ : EuclideanSpace ℂ (Fin 2),
        ‖u₁‖ = 1 ∧ ‖u₂‖ = 1 ∧
        A *ᵥ u₁.ofLp = (hA.eigenvalues₀ 0 : ℂ) • u₁.ofLp ∧
        A *ᵥ u₂.ofLp = (hA.eigenvalues₀ 0 : ℂ) • u₂.ofLp ∧
        ‖u₁ 0‖ ^ 2 = 1 ∧ ‖u₂ 0‖ ^ 2 = 0 := by
  intro A hA
  have h0 : hA.eigenvalues₀ 0 = 1 := eigenvalues₀_of_eq_scalar hA (by simp [A]) 0
  have h1 : hA.eigenvalues₀ 1 = 1 := eigenvalues₀_of_eq_scalar hA (by simp [A]) 1
  refine ⟨by rw [h0, h1], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]; simp
  · rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]; simp
  · rw [h0]; simp [A]
  · rw [h0]; simp [A]
  · simp
  · simp

end Witnesses

end Matrix
