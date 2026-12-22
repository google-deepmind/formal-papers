/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Variable-Preconditioned GCR / GMRESR and Economical Upper-Triangular Implementation

Algebraic and Euclidean optimality theory for variable-preconditioned Generalized Conjugate
Residual (GCR) / GMRESR (Eisenstat–Elman–Schultz 1983, van der Vorst–Vuik 1994) and its
economical upper-triangular implementation (Jiránek–Rozložník–Gutknecht 2008, Notay 2010). All
results are proved unconditionally under standard Lean axioms:

1. **Upper-triangular GCR factorizations (`Matrix.IsGCRFactorization`)**: relation
   $A Z = C \Gamma$ with orthonormal columns $C^{\top} C = I_m$ (`Matrix.IsUnitaryCols`) and upper
   triangular $\Gamma \in M_{m \times m}(\mathbb{R})$ (`Matrix.IsUpperTriangular`) having strictly
   positive diagonal entries, determinant positivity $\det(\Gamma) = \prod_j \Gamma_{j, j} > 0$,
   invertibility and upper triangularity of $\Gamma^{-1}$, compression $C^{\top} (A Z) = \Gamma$,
   columnwise constructor, and leading-prefix closure.
2. **Modified Gram–Schmidt orthogonalization and stepwise residual recursion
   (`Matrix.gcrOrthogStep`, `Matrix.gcrOrthogCoeff`, `Matrix.gcrResStep`)**: exact expansion and
   orthogonality of the sequential Modified Gram–Schmidt loop, identity with classical
   Gram–Schmidt coefficients $C^{\top} w$, one-step extension of a GCR factorization by a new
   search direction, equivalence of stepwise residuals with the projected residual
   $\mathbf{r}_0 - C (C^{\top} \mathbf{r}_0)$, Pythagorean stepwise and cumulative norm-drop
   identities $\|\mathbf{r}_{t+1}\|_2^2 = \|\mathbf{r}_t\|_2^2 - \alpha_t^2$, and monotonic
   residual decrease.
3. **Economical GCR update, Euclidean minimal-residual optimality, and exactness
   (`Matrix.gcrCoeff`, `Matrix.gcrResidual`, `Matrix.gcrEconUpdate`)**: exact residual identity
   $\mathbf{b} - A \mathbf{u}_m = \mathbf{r}_0 - C \mathbf{a}$ (specializing at $\mathbf{u}_0 = 0$
   to $\mathbf{u}_m = Z (\Gamma^{-1} \mathbf{a})$), Galerkin orthogonality
   $C^{\top} \mathbf{r}_m = 0$ and $(A Z)^{\top} \mathbf{r}_m = 0$, Pythagorean residual expansion
   over $\mathbf{u}_0 + \mathrm{range}(Z)$, unique global minimal-residual optimality (`IsLeast`),
   necessary and sufficient exactness $\mathbf{r}_m = 0 \iff \mathbf{r}_0 \in \mathrm{range}(A Z)$,
   and full-dimension termination at $m = |I|$.
4. **Equivalence with standard recursive GCR / GMRESR (`Matrix.gcrStandardDir`,
   `Matrix.gcrStandardDirMatrix`, `Matrix.gcrStandardUpdate`)**: recursive search directions
   $\mathbf{p}_j = \Gamma_{j, j}^{-1}(\mathbf{z}_j - \sum_{i < j} \Gamma_{i, j} \mathbf{p}_i)$
   satisfying $P \Gamma = Z$, $P = Z \Gamma^{-1}$, $A P = C$, stepwise residual tracking, and
   exact equality of final iterates and residuals between the economical and standard GCR updates.
5. **Concrete `Fin 3` witnesses**: 2-step variable-preconditioned GCR on a non-symmetric matrix
   $A$ with $\Gamma_{0, 1} \ne 0$, both $\mathbf{u}_0 = 0$ and $\mathbf{u}_0 \ne 0$, strict
   residual drop, exact residual match, and a negative witness failing `Matrix.IsGCRFactorization`.

## Main definitions

* `Matrix.IsGCRFactorization`: predicate for an $m$-step GCR factorization $A Z = C \Gamma$ with
  orthonormal columns `C.IsUnitaryCols` and upper-triangular `Γ` having positive diagonal.
* `Matrix.gcrCoeff`, `Matrix.gcrResidual`, `Matrix.gcrEconUpdate`: GCR projection coefficients
  $C^{\top} \mathbf{r}_0$, projected residual $\mathbf{r}_0 - C (C^{\top} \mathbf{r}_0)$, and
  economical update $\mathbf{u}_0 + Z (\Gamma^{-1} C^{\top} \mathbf{r}_0)$.
* `Matrix.gcrOrthogStep`, `Matrix.gcrOrthogCoeff`, `Matrix.gcrResStep`: sequential Modified
  Gram–Schmidt orthogonalization loop, MGS coefficients, and stepwise residual recursion.
* `Matrix.gcrStandardDir`, `Matrix.gcrStandardDirMatrix`, `Matrix.gcrStandardUpdate`: standard
  recursive GCR / GMRESR search directions and iterates.

## Main results

* `Matrix.IsGCRFactorization.det_gamma_pos`, `Matrix.IsGCRFactorization.isUnit_gamma`,
  `Matrix.IsGCRFactorization.isUpperTriangular_inv`, `Matrix.IsGCRFactorization.transpose_mul_mul`,
  `Matrix.IsGCRFactorization.of_cols`, `Matrix.IsGCRFactorization.prefix`: algebraic structure,
  triangular invertibility, compression, and leading-prefix closure.
* `Matrix.gcrOrthogStep_expansion`, `Matrix.IsUnitaryCols.gcrOrthogCoeff_eq_transpose_mulVec`,
  `Matrix.IsUnitaryCols.transpose_mulVec_gcrOrthogStep`, `Matrix.IsGCRFactorization.extend_mgs`,
  `Matrix.IsUnitaryCols.norm_sq_gcrResStep_succ`, `Matrix.IsUnitaryCols.norm_sq_gcrResidual_eq`,
  `Matrix.IsUnitaryCols.antitone_norm_gcrResStep`, `Matrix.IsGCRFactorization.gcrStep_recursive_eq`:
  Modified Gram–Schmidt extension, Pythagorean residual norm drop, and monotone residual descent.
* `Matrix.IsGCRFactorization.residual_gcrEconUpdate_eq`,
  `Matrix.IsGCRFactorization.transpose_mulVec_residual_gcrEconUpdate`,
  `Matrix.IsGCRFactorization.transpose_mul_mulVec_residual_gcrEconUpdate`,
  `Matrix.IsGCRFactorization.norm_sq_residual_add_mulVec`,
  `Matrix.IsGCRFactorization.isLeast_norm_residual_gcrEconUpdate`,
  `Matrix.IsGCRFactorization.isLeast_norm_linearResidual_gcrEconUpdate`,
  `Matrix.IsGCRFactorization.eq_gcrEconUpdate_of_norm_residual_eq`,
  `Matrix.IsGCRFactorization.residual_gcrEconUpdate_eq_zero_iff`,
  `Matrix.IsGCRFactorization.residual_gcrEconUpdate_eq_zero_of_card_eq`: exact residual identity,
  Galerkin orthogonality, global minimal-residual optimality, uniqueness, and exact termination.
* `Matrix.IsGCRFactorization.gcrStandardDirMatrix_mul_gamma`,
  `Matrix.IsGCRFactorization.gcrStandardDirMatrix_eq_mul_inv`,
  `Matrix.IsGCRFactorization.mul_gcrStandardDirMatrix`,
  `Matrix.IsGCRFactorization.residual_gcrStandardUpdate_eq`,
  `Matrix.IsGCRFactorization.gcrEconUpdate_eq_standardGCR`: equivalence with standard recursive GCR.
* `Matrix.exists_isGCRFactorization_and_not_fin_three`: concrete 3-dimensional positive and
  negative witnesses.

## References

* S. C. Eisenstat, H. C. Elman, and M. H. Schultz, "Variational iterative methods for nonsymmetric
  systems of linear equations", *SIAM J. Numer. Anal.* **20** (1983), no. 2, 345–357.
* H. A. van der Vorst and C. Vuik, "GMRESR: a family of nested GMRES methods", *Numer. Linear
  Algebra Appl.* **1** (1994), no. 4, 369–386.
* P. Jiránek, M. Rozložník, and M. H. Gutknecht, "How to make simpler GMRES and GCR more stable",
  *SIAM J. Matrix Anal. Appl.* **30** (2008), no. 4, 1483–1499.
* Y. Notay, "An aggregation-based algebraic multigrid method", *SIAM J. Sci. Comput.* **32**
  (2010), no. 4, 2288–2320.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, Philadelphia, PA, 2003,
  Chapter 6, §§6.9–6.10, ISBN 978-0-89871-534-7.
* Changjian Xie, *Efficient Multigrid Methods for Semi-implicit Landau-Lifshitz Schemes in
  Micromagnetic Simulations*, arXiv:2608.09102 (2026) (source licensed under CC BY 4.0).

## Tags

Krylov subspace, preconditioned GCR, GMRESR, Modified Gram–Schmidt, minimal residual
-/

public section

namespace Matrix

open scoped Matrix

/-! ### Private Euclidean 2-norm helpers on `I → ℝ` -/

section PrivateHelpers

private lemma norm_toLp_sq {I : Type*} [Fintype I] (v : I → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ I)‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, abs_mul_abs_self, sq]

private lemma real_isUnitaryCols_iff_transpose {I : Type*} [Fintype I] {m : ℕ}
    {C : Matrix I (Fin m) ℝ} : C.IsUnitaryCols ↔ Cᵀ * C = 1 := by
  rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]

private lemma real_isUnitaryCols_col_dotProduct {I : Type*} [Fintype I] {m : ℕ}
    {C : Matrix I (Fin m) ℝ} (hC : C.IsUnitaryCols) (i j : Fin m) :
    (fun r ↦ C r i) ⬝ᵥ (fun r ↦ C r j) = if i = j then 1 else 0 := by
  have hij := congr_fun (congr_fun (real_isUnitaryCols_iff_transpose.mp hC) i) j
  simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hij

private lemma mulVec_eq_sum_smul {I : Type*} {m : ℕ} (M : Matrix I (Fin m) ℝ) (y : Fin m → ℝ) :
    M *ᵥ y = ∑ j : Fin m, y j • (fun r ↦ M r j) := by
  ext i
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma fin_filter_lt_succ {m t : ℕ} (ht : t < m) :
    (Finset.univ.filter fun i : Fin m ↦ i.val < t + 1) =
      insert ⟨t, ht⟩ (Finset.univ.filter fun i : Fin m ↦ i.val < t) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private lemma fin_filter_lt_univ {m : ℕ} :
    (Finset.univ.filter fun i : Fin m ↦ i.val < m) = Finset.univ := by
  ext i; simp

private lemma real_isUnitaryCols_submatrix {I : Type*} [Fintype I] {k m : ℕ} (hkm : k ≤ m)
    {C : Matrix I (Fin m) ℝ} (hC : Cᵀ * C = 1) :
    (C.submatrix id (Fin.castLE hkm))ᵀ * C.submatrix id (Fin.castLE hkm) = 1 := by
  ext r s
  have hCC := congr_fun (congr_fun hC (Fin.castLE hkm r)) (Fin.castLE hkm s)
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hCC

end PrivateHelpers

/-! ### 1. Upper-triangular GCR factorization (`Matrix.IsGCRFactorization`) -/

section GCRFactorization
variable {I : Type*} [Fintype I]

/-- An $m$-step *GCR / GMRESR factorization* $A Z = C \Gamma$ of $A \in M_{I \times I}(\mathbb{R})$
with orthonormal columns $C^{\top} C = I_m$ (`Matrix.IsUnitaryCols`) and an upper-triangular factor
$\Gamma \in M_{m \times m}(\mathbb{R})$ (`Matrix.IsUpperTriangular`) having strictly positive
diagonal entries. -/
@[expose] def IsGCRFactorization (A : Matrix I I ℝ) {m : ℕ} (Z C : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  C.IsUnitaryCols ∧ Γ.IsUpperTriangular ∧ (∀ j : Fin m, 0 < Γ j j) ∧ A * Z = C * Γ

/-- Definitional expansion of `Matrix.IsGCRFactorization`. -/
theorem isGCRFactorization_def (A : Matrix I I ℝ) {m : ℕ} (Z C : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) :
    A.IsGCRFactorization Z C Γ ↔
      C.IsUnitaryCols ∧ Γ.IsUpperTriangular ∧ (∀ j : Fin m, 0 < Γ j j) ∧ A * Z = C * Γ :=
  Iff.rfl

/-- Characterization of `Matrix.IsGCRFactorization`. -/
theorem isGCRFactorization_iff {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} :
    A.IsGCRFactorization Z C Γ ↔
      C.IsUnitaryCols ∧ Γ.IsUpperTriangular ∧ (∀ j : Fin m, 0 < Γ j j) ∧ A * Z = C * Γ :=
  Iff.rfl

/-- Explicit real-transpose and entrywise upper-triangular characterization of
`Matrix.IsGCRFactorization`. -/
theorem isGCRFactorization_iff_transpose {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ} :
    A.IsGCRFactorization Z C Γ ↔
      Cᵀ * C = 1 ∧ (∀ i j : Fin m, j < i → Γ i j = 0) ∧
        (∀ j : Fin m, 0 < Γ j j) ∧ A * Z = C * Γ := by
  rw [isGCRFactorization_iff, real_isUnitaryCols_iff_transpose]
  rfl

/-- In a GCR factorization, the basis matrix `C` has orthonormal columns (`Cᵀ * C = 1`). -/
theorem IsGCRFactorization.transpose_mul_self {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) : Cᵀ * C = 1 :=
  real_isUnitaryCols_iff_transpose.mp h.1

/-- In a GCR factorization, the determinant of `Γ` equals the product of its diagonal entries. -/
theorem IsGCRFactorization.det_gamma_eq {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) : Γ.det = ∏ j : Fin m, Γ j j :=
  Matrix.det_of_isUpperTriangular h.2.1

/-- In a GCR factorization, `det Γ > 0`. -/
theorem IsGCRFactorization.det_gamma_pos {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) : 0 < Γ.det :=
  h.det_gamma_eq ▸ Finset.prod_pos fun j _ ↦ h.2.2.1 j

/-- In a GCR factorization, the upper-triangular factor `Γ` is invertible (`IsUnit Γ`). -/
theorem IsGCRFactorization.isUnit_gamma {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) : IsUnit Γ :=
  (Matrix.isUnit_iff_isUnit_det Γ).mpr (isUnit_iff_ne_zero.mpr h.det_gamma_pos.ne')

/-- In a GCR factorization, `Γ * Γ⁻¹ = 1`. -/
theorem IsGCRFactorization.gamma_mul_inv {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) : Γ * Γ⁻¹ = 1 :=
  Matrix.mul_nonsing_inv Γ (isUnit_iff_ne_zero.mpr h.det_gamma_pos.ne')

/-- In a GCR factorization, `Γ⁻¹ * Γ = 1`. -/
theorem IsGCRFactorization.inv_mul_gamma {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) : Γ⁻¹ * Γ = 1 :=
  Matrix.nonsing_inv_mul Γ (isUnit_iff_ne_zero.mpr h.det_gamma_pos.ne')

/-- In a GCR factorization, the inverse `Γ⁻¹` is also upper triangular. -/
theorem IsGCRFactorization.isUpperTriangular_inv {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) : Γ⁻¹.IsUpperTriangular := by
  let _ : Invertible Γ :=
    Matrix.invertibleOfIsUnitDet Γ (isUnit_iff_ne_zero.mpr h.det_gamma_pos.ne')
  exact Matrix.blockTriangular_inv_of_blockTriangular h.2.1

/-- Compression identity: in any GCR factorization `A * Z = C * Γ`, `Cᵀ * (A * Z) = Γ`. -/
theorem IsGCRFactorization.transpose_mul_mul {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) : Cᵀ * (A * Z) = Γ := by
  rw [h.2.2.2, ← Matrix.mul_assoc, h.transpose_mul_self, Matrix.one_mul]

/-- Columnwise constructor for `Matrix.IsGCRFactorization`. -/
theorem IsGCRFactorization.of_cols {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (hC : Cᵀ * C = 1) (hΓ : Γ.IsUpperTriangular) (hpos : ∀ j : Fin m, 0 < Γ j j)
    (hcol : ∀ j : Fin m, A *ᵥ (fun r ↦ Z r j) = C *ᵥ (fun r ↦ Γ r j)) :
    A.IsGCRFactorization Z C Γ := by
  refine ⟨real_isUnitaryCols_iff_transpose.mpr hC, hΓ, hpos, ?_⟩
  ext i j; simpa [Matrix.mul_apply, mulVec, dotProduct] using congr_fun (hcol j) i

/-- Leading-prefix closure: restricting `(Z, C, Γ)` to the first `k ≤ m` steps preserves
`Matrix.IsGCRFactorization`. -/
theorem IsGCRFactorization.prefix {A : Matrix I I ℝ} {k m : ℕ} (hkm : k ≤ m)
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) :
    A.IsGCRFactorization (Z.submatrix id (Fin.castLE hkm))
      (C.submatrix id (Fin.castLE hkm))
      (Γ.submatrix (Fin.castLE hkm) (Fin.castLE hkm)) := by
  rcases isGCRFactorization_iff_transpose.mp h with ⟨hC, hΓ, hpos, hAZ⟩
  rw [isGCRFactorization_iff_transpose]
  refine ⟨real_isUnitaryCols_submatrix hkm hC,
    fun i j hij ↦ hΓ (Fin.castLE hkm i) (Fin.castLE hkm j) (by simpa using hij),
    fun j ↦ hpos (Fin.castLE hkm j), ?_⟩
  ext i j
  have hij := congr_fun (congr_fun hAZ i) (Fin.castLE hkm j)
  rw [Matrix.mul_apply, Matrix.mul_apply] at hij ⊢
  change ∑ r : I, A i r * Z r (Fin.castLE hkm j) =
    ∑ l : Fin k, C i (Fin.castLE hkm l) * Γ (Fin.castLE hkm l) (Fin.castLE hkm j)
  rw [hij]; symm
  refine Finset.sum_of_injOn (Fin.castLE hkm)
    (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
    (fun _ _ ↦ Finset.mem_univ _) (fun l _ hl ↦ ?_) (fun _ _ ↦ rfl)
  have hlt : k ≤ (l : ℕ) := by
    by_contra hnot; push Not at hnot; exact hl ⟨⟨l.val, hnot⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [hΓ l (Fin.castLE hkm j) (by change (j : ℕ) < (l : ℕ); omega), mul_zero]

end GCRFactorization

/-! ### 2. Economical GCR update, coefficients, and exact residual identity -/

section GCREconUpdate
variable {I : Type*} [Fintype I]

/-- The GCR projection coefficient vector $\mathbf{a} = C^{\top} \mathbf{r}_0 \in \mathbb{R}^m$
whose $j$-th entry is $\alpha_j = \mathbf{c}_j^{\top} \mathbf{r}_0$. -/
@[expose] def gcrCoeff {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) : Fin m → ℝ :=
  Cᵀ *ᵥ r₀

/-- Definitional expansion of `Matrix.gcrCoeff`. -/
theorem gcrCoeff_def {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) :
    gcrCoeff C r₀ = Cᵀ *ᵥ r₀ := by rfl

/-- Entrywise dot-product formula for `Matrix.gcrCoeff`. -/
@[simp, grind =] theorem gcrCoeff_apply {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ)
    (j : Fin m) : gcrCoeff C r₀ j = (fun r ↦ C r j) ⬝ᵥ r₀ := by rfl

/-- The GCR projection coefficients of a zero residual vanish. -/
@[simp, grind =] theorem gcrCoeff_zero_right {m : ℕ} (C : Matrix I (Fin m) ℝ) :
    gcrCoeff C 0 = 0 := by simp [gcrCoeff_def]

/-- The GCR projection coefficients onto the zero matrix vanish. -/
@[simp, grind =] theorem gcrCoeff_zero_left {m : ℕ} (r₀ : I → ℝ) :
    gcrCoeff (0 : Matrix I (Fin m) ℝ) r₀ = 0 := by simp [gcrCoeff_def]

/-- The projected GCR residual $\mathbf{r}_m = \mathbf{r}_0 - C (C^{\top} \mathbf{r}_0)$. -/
@[expose] def gcrResidual {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) : I → ℝ :=
  r₀ - C *ᵥ gcrCoeff C r₀

/-- Definitional expansion of `Matrix.gcrResidual`. -/
theorem gcrResidual_def {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) :
    gcrResidual C r₀ = r₀ - C *ᵥ gcrCoeff C r₀ := by rfl

/-- The projected GCR residual of a zero vector vanishes. -/
@[simp, grind =] theorem gcrResidual_zero_right {m : ℕ} (C : Matrix I (Fin m) ℝ) :
    gcrResidual C 0 = 0 := by simp [gcrResidual_def]

/-- The projected GCR residual onto the zero matrix is `r₀`. -/
@[simp, grind =] theorem gcrResidual_zero_left {m : ℕ} (r₀ : I → ℝ) :
    gcrResidual (0 : Matrix I (Fin m) ℝ) r₀ = r₀ := by simp [gcrResidual_def]

/-- Sum-of-columns expansion of `Matrix.gcrResidual`. -/
theorem gcrResidual_eq_sub_sum {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) :
    gcrResidual C r₀ = r₀ - ∑ j : Fin m, gcrCoeff C r₀ j • (fun r ↦ C r j) := by
  rw [gcrResidual_def, mulVec_eq_sum_smul]

/-- The economical preconditioned GCR iterate
$\mathbf{u}_m = \mathbf{u}_0 + Z (\Gamma^{-1} (C^{\top} \mathbf{r}_0))$, solving the
upper-triangular system $\Gamma \mathbf{y} = \mathbf{a}$ once upon termination of the main loop. -/
@[expose] noncomputable def gcrEconUpdate {m : ℕ} (u₀ : I → ℝ) (Z C : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (r₀ : I → ℝ) : I → ℝ :=
  u₀ + Z *ᵥ (Γ⁻¹ *ᵥ gcrCoeff C r₀)

/-- Definitional expansion of `Matrix.gcrEconUpdate`. -/
theorem gcrEconUpdate_def {m : ℕ} (u₀ : I → ℝ) (Z C : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (r₀ : I → ℝ) :
    gcrEconUpdate u₀ Z C Γ r₀ = u₀ + Z *ᵥ (Γ⁻¹ *ᵥ gcrCoeff C r₀) := by rfl

/-- When the initial residual vanishes, the economical GCR update leaves `u₀` unchanged. -/
@[simp, grind =] theorem gcrEconUpdate_zero_res {m : ℕ} (u₀ : I → ℝ)
    (Z C : Matrix I (Fin m) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) :
    gcrEconUpdate u₀ Z C Γ 0 = u₀ := by simp [gcrEconUpdate_def]

/-- With zero search directions `Z = 0`, the economical GCR update leaves `u₀` unchanged. -/
@[simp, grind =] theorem gcrEconUpdate_zero_basis {m : ℕ} (u₀ : I → ℝ)
    (C : Matrix I (Fin m) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ) (r₀ : I → ℝ) :
    gcrEconUpdate u₀ 0 C Γ r₀ = u₀ := by simp [gcrEconUpdate_def]

/-- When the initial guess vanishes (`u₀ = 0`), the economical GCR iterate reduces to
$\mathbf{u}_m = Z (\Gamma^{-1} \mathbf{a})$. -/
@[simp, grind =] theorem gcrEconUpdate_zero_init {m : ℕ} (Z C : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (r₀ : I → ℝ) :
    gcrEconUpdate 0 Z C Γ r₀ = Z *ᵥ (Γ⁻¹ *ᵥ gcrCoeff C r₀) := by
  simp [gcrEconUpdate_def]

/-- **Exact economical GCR residual identity**: under `A.IsGCRFactorization Z C Γ`, the true linear
residual $\mathbf{b} - A \mathbf{u}_m$ of `gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)` equals the
projected residual `gcrResidual C (b - A *ᵥ u₀)`. -/
theorem IsGCRFactorization.residual_gcrEconUpdate_eq {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀) = gcrResidual C (b - A *ᵥ u₀) := by
  rw [gcrEconUpdate_def, mulVec_add, sub_add_eq_sub_sub, mulVec_mulVec, h.2.2.2,
    mulVec_mulVec, Matrix.mul_assoc, h.gamma_mul_inv, Matrix.mul_one, gcrResidual_def]

/-- Specialization of `IsGCRFactorization.residual_gcrEconUpdate_eq` to zero initial guess
$\mathbf{u}_0 = 0$: $\mathbf{b} - A (Z (\Gamma^{-1} \mathbf{a})) = \mathbf{b} - C \mathbf{a}$. -/
theorem IsGCRFactorization.residual_gcrEconUpdate_zero_init {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b : I → ℝ) :
    b - A *ᵥ (Z *ᵥ (Γ⁻¹ *ᵥ gcrCoeff C b)) = gcrResidual C b := by
  simpa using h.residual_gcrEconUpdate_eq b 0

/-- `EuclideanSpace ℝ I` / `Matrix.linearResidual` form of the exact economical GCR residual
identity. -/
theorem IsGCRFactorization.linearResidual_gcrEconUpdate_eq [DecidableEq I] {A : Matrix I I ℝ}
    {m : ℕ} {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    A.linearResidual (WithLp.toLp 2 b)
      (WithLp.toLp 2 (gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀))) =
      WithLp.toLp 2 (gcrResidual C (b - A *ᵥ u₀)) := by
  rw [linearResidual_toLp, h.residual_gcrEconUpdate_eq]

end GCREconUpdate

/-! ### 3. Modified Gram--Schmidt step and stepwise residual recursion -/

section MGSStepAndResidualRecursion
variable {I : Type*} [Fintype I]

/-- The sequential Modified Gram--Schmidt orthogonalization loop against the columns of
`C : Matrix I (Fin k) ℝ`: starting from `w` at step `0`, step `t < k` subtracts
`(c_t ⬝ᵥ w^(t)) • c_t`, leaving the vector unchanged for `t ≥ k`. -/
@[expose] def gcrOrthogStep {k : ℕ} (C : Matrix I (Fin k) ℝ) (w : I → ℝ) : ℕ → I → ℝ
  | 0 => w
  | t + 1 =>
    if ht : t < k then
      let prev := gcrOrthogStep C w t
      let ct : I → ℝ := fun r ↦ C r ⟨t, ht⟩
      prev - (ct ⬝ᵥ prev) • ct
    else
      gcrOrthogStep C w t

/-- The initial vector of `Matrix.gcrOrthogStep` at step `0` is `w`. -/
@[simp, grind =] theorem gcrOrthogStep_zero {k : ℕ} (C : Matrix I (Fin k) ℝ) (w : I → ℝ) :
    gcrOrthogStep C w 0 = w := by rfl

/-- One-step expansion of `Matrix.gcrOrthogStep` for `t < k`. -/
theorem gcrOrthogStep_succ_of_lt {k : ℕ} (C : Matrix I (Fin k) ℝ) (w : I → ℝ) {t : ℕ}
    (ht : t < k) :
    gcrOrthogStep C w (t + 1) =
      gcrOrthogStep C w t -
        ((fun r ↦ C r ⟨t, ht⟩) ⬝ᵥ gcrOrthogStep C w t) • (fun r ↦ C r ⟨t, ht⟩) := by
  simp [gcrOrthogStep, ht]

/-- `Matrix.gcrOrthogStep` stabilizes for `t ≥ k`. -/
theorem gcrOrthogStep_succ_of_le {k : ℕ} (C : Matrix I (Fin k) ℝ) (w : I → ℝ) {t : ℕ}
    (ht : k ≤ t) : gcrOrthogStep C w (t + 1) = gcrOrthogStep C w t := by
  simp [gcrOrthogStep, Nat.not_lt.mpr ht]

/-- The Modified Gram--Schmidt coefficient $\gamma_i = \mathbf{c}_i^{\top} \mathbf{w}^{(i)}$
computed at inner step `i : Fin k`. -/
@[expose] def gcrOrthogCoeff {k : ℕ} (C : Matrix I (Fin k) ℝ) (w : I → ℝ) (i : Fin k) : ℝ :=
  (fun r ↦ C r i) ⬝ᵥ gcrOrthogStep C w i.val

/-- Definitional expansion of `Matrix.gcrOrthogCoeff`. -/
theorem gcrOrthogCoeff_def {k : ℕ} (C : Matrix I (Fin k) ℝ) (w : I → ℝ) (i : Fin k) :
    gcrOrthogCoeff C w i = (fun r ↦ C r i) ⬝ᵥ gcrOrthogStep C w i.val := by rfl

/-- Exact algebraic expansion of `Matrix.gcrOrthogStep` (requiring no orthogonality): for every
`t ≤ k`, `w = ∑_{i < t} γ_i c_i + w^(t)`. -/
theorem gcrOrthogStep_expansion_prefix {k : ℕ} (C : Matrix I (Fin k) ℝ) (w : I → ℝ) :
    ∀ t : ℕ, t ≤ k →
      w = (∑ i : Fin k with i.val < t, gcrOrthogCoeff C w i • (fun r ↦ C r i)) +
        gcrOrthogStep C w t
  | 0, _ => by simp
  | t + 1, ht => by
    have ht_lt : t < k := ht
    have hih := gcrOrthogStep_expansion_prefix C w t (Nat.le_of_succ_le ht)
    have hnotmem : (⟨t, ht_lt⟩ : Fin k) ∉ Finset.univ.filter fun i : Fin k ↦ i.val < t := by simp
    rw [fin_filter_lt_succ ht_lt, Finset.sum_insert hnotmem, gcrOrthogStep_succ_of_lt C w ht_lt]
    have hcoeff : gcrOrthogCoeff C w ⟨t, ht_lt⟩ =
        (fun r ↦ C r ⟨t, ht_lt⟩) ⬝ᵥ gcrOrthogStep C w t := rfl
    rw [hcoeff]
    calc w = (∑ i : Fin k with i.val < t, gcrOrthogCoeff C w i • (fun r ↦ C r i)) +
            gcrOrthogStep C w t := hih
      _ = _ := by abel

/-- Completed Modified Gram--Schmidt expansion:
`w = C *ᵥ (gcrOrthogCoeff C w) + gcrOrthogStep C w k`. -/
theorem gcrOrthogStep_expansion {k : ℕ} (C : Matrix I (Fin k) ℝ) (w : I → ℝ) :
    w = C *ᵥ gcrOrthogCoeff C w + gcrOrthogStep C w k := by
  have h := gcrOrthogStep_expansion_prefix C w k le_rfl
  rw [fin_filter_lt_univ, ← mulVec_eq_sum_smul] at h
  exact h

private lemma isUnitaryCols_gcrOrthogStep_dotProduct {k : ℕ} {C : Matrix I (Fin k) ℝ}
    (hC : C.IsUnitaryCols) (w : I → ℝ) :
    ∀ t : ℕ, t ≤ k →
      (∀ j : Fin k, j.val < t → (fun r ↦ C r j) ⬝ᵥ gcrOrthogStep C w t = 0) ∧
        (∀ j : Fin k, t ≤ j.val → (fun r ↦ C r j) ⬝ᵥ gcrOrthogStep C w t = (fun r ↦ C r j) ⬝ᵥ w)
  | 0, _ => ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | t + 1, ht => by
    have ht_lt : t < k := ht
    obtain ⟨h0, h1⟩ := isUnitaryCols_gcrOrthogStep_dotProduct hC w t (Nat.le_of_succ_le ht)
    have hstep (j : Fin k) :
        (fun r ↦ C r j) ⬝ᵥ gcrOrthogStep C w (t + 1) =
          (fun r ↦ C r j) ⬝ᵥ gcrOrthogStep C w t -
            ((fun r ↦ C r ⟨t, ht_lt⟩) ⬝ᵥ gcrOrthogStep C w t) *
              (if j = ⟨t, ht_lt⟩ then 1 else 0) := by
      rw [gcrOrthogStep_succ_of_lt C w ht_lt, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        real_isUnitaryCols_col_dotProduct hC j ⟨t, ht_lt⟩]
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · rw [hstep j]
      by_cases hjt : j.val < t
      · have hne : j ≠ ⟨t, ht_lt⟩ := fun heq ↦ (Nat.ne_of_lt hjt) (congr_arg Fin.val heq)
        simp [hne, h0 j hjt]
      · simp [show j = ⟨t, ht_lt⟩ from Fin.ext (by dsimp; omega)]
    · rw [hstep j]
      have hne : j ≠ ⟨t, ht_lt⟩ := fun heq ↦ by have hv : j.val = t := congr_arg Fin.val heq; omega
      simp [hne, h1 j (Nat.le_of_succ_le hj)]

/-- Under orthonormal columns `C.IsUnitaryCols`, Modified Gram--Schmidt produces the exact same
coefficients as classical Gram--Schmidt: `gcrOrthogCoeff C w = Cᵀ *ᵥ w`. -/
theorem IsUnitaryCols.gcrOrthogCoeff_eq_transpose_mulVec {k : ℕ} {C : Matrix I (Fin k) ℝ}
    (hC : C.IsUnitaryCols) (w : I → ℝ) :
    gcrOrthogCoeff C w = Cᵀ *ᵥ w := by
  ext j
  exact (isUnitaryCols_gcrOrthogStep_dotProduct hC w j.val (Nat.le_of_lt j.isLt)).2 j le_rfl

/-- Under orthonormal columns `C.IsUnitaryCols`, the completed Modified Gram--Schmidt residual
`gcrOrthogStep C w k` is orthogonal to every column of `C`. -/
theorem IsUnitaryCols.transpose_mulVec_gcrOrthogStep {k : ℕ} {C : Matrix I (Fin k) ℝ}
    (hC : C.IsUnitaryCols) (w : I → ℝ) :
    Cᵀ *ᵥ gcrOrthogStep C w k = 0 := by
  ext j
  exact (isUnitaryCols_gcrOrthogStep_dotProduct hC w k le_rfl).1 j j.isLt

/-- Under orthonormal columns `C.IsUnitaryCols`, `gcrOrthogStep C w k = w - C *ᵥ (Cᵀ *ᵥ w)`. -/
theorem IsUnitaryCols.gcrOrthogStep_eq_sub_proj {k : ℕ} {C : Matrix I (Fin k) ℝ}
    (hC : C.IsUnitaryCols) (w : I → ℝ) :
    gcrOrthogStep C w k = w - C *ᵥ (Cᵀ *ᵥ w) := by
  have hexp := gcrOrthogStep_expansion C w
  rw [hC.gcrOrthogCoeff_eq_transpose_mulVec w] at hexp
  exact eq_sub_of_add_eq' hexp.symm

/-- **One-step Modified Gram--Schmidt extension of a GCR factorization**: given an $m$-step
factorization `A.IsGCRFactorization Z C Γ` and a new search direction `z : I → ℝ` whose
orthogonalized image `c_rem = gcrOrthogStep C (A *ᵥ z) m` is nonzero, normalizing
`c_new = ‖c_rem‖₂⁻¹ • c_rem` and adjoining `(z, c_new, γ_col, ‖c_rem‖₂)` yields an $(m + 1)$-step
`Matrix.IsGCRFactorization`. -/
theorem IsGCRFactorization.extend_mgs {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (z : I → ℝ)
    (hrem : gcrOrthogStep C (A *ᵥ z) m ≠ 0) :
    let w := A *ᵥ z
    let c_rem := gcrOrthogStep C w m
    let γ_col := gcrOrthogCoeff C w
    let γ_diag := ‖(WithLp.toLp 2 c_rem : EuclideanSpace ℝ I)‖
    let c_new := γ_diag⁻¹ • c_rem
    let Z' : Matrix I (Fin (m + 1)) ℝ :=
      Matrix.of fun r j ↦ Fin.lastCases (z r) (fun j' ↦ Z r j') j
    let C' : Matrix I (Fin (m + 1)) ℝ :=
      Matrix.of fun r j ↦ Fin.lastCases (c_new r) (fun j' ↦ C r j') j
    let Γ' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases γ_diag (fun _ ↦ (0 : ℝ)) j)
          (fun i' ↦ Fin.lastCases (γ_col i') (fun j' ↦ Γ i' j') j) i
    A.IsGCRFactorization Z' C' Γ' := by
  intro w c_rem γ_col γ_diag c_new Z' C' Γ'
  have hrem_pos : 0 < γ_diag := norm_pos_iff.mpr fun h0 ↦
    hrem (by simpa using congr_arg WithLp.ofLp h0)
  have hrem_dot : c_rem ⬝ᵥ c_rem = γ_diag ^ 2 := (norm_toLp_sq c_rem).symm
  have horth : ∀ i : Fin m, (fun r ↦ C r i) ⬝ᵥ c_rem = 0 := fun i ↦
    congr_fun (h.1.transpose_mulVec_gcrOrthogStep w) i
  refine IsGCRFactorization.of_cols ?_ ?_ ?_ ?_
  · -- Step 1: Orthonormality of bordered columns `(C')ᵀ * C' = 1`
    ext i j
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases with
      | last =>
        have hdot : c_new ⬝ᵥ c_new = 1 := by
          simp only [c_new, smul_dotProduct, dotProduct_smul, smul_eq_mul, hrem_dot]
          field_simp [hrem_pos.ne']
        simpa [Matrix.mul_apply, Matrix.one_apply, C', Function.swap, dotProduct] using hdot
      | cast j' =>
        have hdot : c_new ⬝ᵥ (fun r ↦ C r j') = 0 := by
          rw [dotProduct_comm]; simp [c_new, dotProduct_smul, horth j']
        simpa [Matrix.mul_apply, Matrix.one_apply, C', Function.swap, dotProduct,
          (Fin.castSucc_lt_last j').ne'] using hdot
    | cast i' => cases j using Fin.lastCases with
      | last =>
        have hdot : (fun r ↦ C r i') ⬝ᵥ c_new = 0 := by
          simp [c_new, dotProduct_smul, horth i']
        simpa [Matrix.mul_apply, Matrix.one_apply, C', Function.swap, dotProduct,
          (Fin.castSucc_lt_last i').ne] using hdot
      | cast j' =>
        have hdot := real_isUnitaryCols_col_dotProduct h.1 i' j'
        simpa [Matrix.mul_apply, Matrix.one_apply, C', Function.swap, dotProduct,
          Fin.castSucc_inj] using hdot
  · -- Step 2: Upper triangularity of `Γ'`
    intro i j hij
    cases i using Fin.lastCases with
    | last => cases j using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast j' => simp [Γ']
    | cast i' => cases j using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last i'.castSucc) hij).elim
      | cast j' => simpa [Γ'] using h.2.1 (Fin.castSucc_lt_castSucc_iff.mp hij)
  · -- Step 3: Strict positivity of diagonal entries of `Γ'`
    intro j
    cases j using Fin.lastCases with
    | last => simpa [Γ'] using hrem_pos
    | cast j' => simpa [Γ'] using h.2.2.1 j'
  · -- Step 4: Columnwise factorization `A *ᵥ Z'_{\bullet, j} = C' *ᵥ Γ'_{\bullet, j}`
    intro j
    cases j using Fin.lastCases with
    | last =>
      have hexp : w = C *ᵥ γ_col + γ_diag • c_new := by
        rw [show γ_diag • c_new = c_rem by simp [c_new, smul_smul, mul_inv_cancel₀ hrem_pos.ne']]
        exact gcrOrthogStep_expansion C w
      ext r; have hr := congr_fun hexp r
      simp only [w, Z', C', Γ', mulVec, dotProduct, Matrix.of_apply, Fin.lastCases_last,
        Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hr ⊢
      linarith
    | cast j' =>
      ext r; have hr := congr_fun (congr_fun h.2.2.2 r) j'
      simp only [Z', C', Γ', Matrix.mul_apply, mulVec, dotProduct, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.sum_univ_castSucc, Fin.lastCases_last, mul_zero,
        add_zero] at hr ⊢
      exact hr

/-- The stepwise residual recursion of preconditioned GCR: starting from `r₀` at `t = 0`,
step `t < m` sets $\alpha_t = \mathbf{c}_t^{\top} \mathbf{r}_t$ and
$\mathbf{r}_{t+1} = \mathbf{r}_t - \alpha_t \mathbf{c}_t$. -/
@[expose] def gcrResStep {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) : ℕ → I → ℝ
  | 0 => r₀
  | t + 1 =>
    if ht : t < m then
      let prev := gcrResStep C r₀ t
      let ct : I → ℝ := fun r ↦ C r ⟨t, ht⟩
      prev - (ct ⬝ᵥ prev) • ct
    else
      gcrResStep C r₀ t

/-- The initial residual of `Matrix.gcrResStep` at step `0` is `r₀`. -/
@[simp, grind =] theorem gcrResStep_zero {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) :
    gcrResStep C r₀ 0 = r₀ := by rfl

/-- One-step expansion of `Matrix.gcrResStep` for `t < m`. -/
theorem gcrResStep_succ_of_lt {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) {t : ℕ}
    (ht : t < m) :
    gcrResStep C r₀ (t + 1) =
      gcrResStep C r₀ t -
        ((fun r ↦ C r ⟨t, ht⟩) ⬝ᵥ gcrResStep C r₀ t) • (fun r ↦ C r ⟨t, ht⟩) := by
  simp [gcrResStep, ht]

/-- `Matrix.gcrResStep` stabilizes for `t ≥ m`. -/
theorem gcrResStep_succ_of_le {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) {t : ℕ}
    (ht : m ≤ t) : gcrResStep C r₀ (t + 1) = gcrResStep C r₀ t := by
  simp [gcrResStep, Nat.not_lt.mpr ht]

/-- `Matrix.gcrResStep` coincides step-by-step with `Matrix.gcrOrthogStep`. -/
theorem gcrResStep_eq_gcrOrthogStep {m : ℕ} (C : Matrix I (Fin m) ℝ) (r₀ : I → ℝ) (t : ℕ) :
    gcrResStep C r₀ t = gcrOrthogStep C r₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t < m
    · rw [gcrResStep_succ_of_lt C r₀ ht, gcrOrthogStep_succ_of_lt C r₀ ht, ih]
    · rw [gcrResStep_succ_of_le C r₀ (Nat.le_of_not_lt ht),
        gcrOrthogStep_succ_of_le C r₀ (Nat.le_of_not_lt ht), ih]

/-- Under orthonormal columns `C.IsUnitaryCols`, the stepwise GCR coefficient
$\alpha_j = \mathbf{c}_j^{\top} \mathbf{r}_j$ equals the initial projection
`gcrCoeff C r₀ j = c_jᵀ r_0`. -/
theorem IsUnitaryCols.gcrResStep_dotProduct_eq_gcrCoeff {m : ℕ} {C : Matrix I (Fin m) ℝ}
    (hC : C.IsUnitaryCols) (r₀ : I → ℝ) (j : Fin m) :
    (fun r ↦ C r j) ⬝ᵥ gcrResStep C r₀ j.val = gcrCoeff C r₀ j := by
  rw [gcrResStep_eq_gcrOrthogStep]
  exact congr_fun (hC.gcrOrthogCoeff_eq_transpose_mulVec r₀) j

/-- Under orthonormal columns `C.IsUnitaryCols`, the `m`-th stepwise residual equals
`gcrResidual C r₀ = r₀ - C *ᵥ a`. -/
theorem IsUnitaryCols.gcrResStep_eq_gcrResidual {m : ℕ} {C : Matrix I (Fin m) ℝ}
    (hC : C.IsUnitaryCols) (r₀ : I → ℝ) :
    gcrResStep C r₀ m = gcrResidual C r₀ := by
  rw [gcrResStep_eq_gcrOrthogStep, hC.gcrOrthogStep_eq_sub_proj, gcrResidual_def, gcrCoeff_def]

/-- Under orthonormal columns `C.IsUnitaryCols`, the `k`-th stepwise residual (`k ≤ m`) equals the
`k`-step prefix residual `gcrResidual (C.submatrix id (Fin.castLE hkm)) r₀`. -/
theorem IsUnitaryCols.gcrResStep_eq_gcrResidual_prefix {k m : ℕ} (hkm : k ≤ m)
    {C : Matrix I (Fin m) ℝ} (hC : C.IsUnitaryCols) (r₀ : I → ℝ) :
    gcrResStep C r₀ k = gcrResidual (C.submatrix id (Fin.castLE hkm)) r₀ := by
  have hstep : ∀ t : ℕ, t ≤ k →
      gcrResStep C r₀ t = gcrResStep (C.submatrix id (Fin.castLE hkm)) r₀ t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [gcrResStep_succ_of_lt C r₀ (lt_of_lt_of_le ht hkm),
        gcrResStep_succ_of_lt (C.submatrix id (Fin.castLE hkm)) r₀ ht, ih (Nat.le_of_succ_le ht)]
      rfl
  have hCsub : (C.submatrix id (Fin.castLE hkm)).IsUnitaryCols :=
    real_isUnitaryCols_iff_transpose.mpr
      (real_isUnitaryCols_submatrix hkm (real_isUnitaryCols_iff_transpose.mp hC))
  rw [hstep k le_rfl, hCsub.gcrResStep_eq_gcrResidual]

/-- **Pythagorean stepwise norm-drop identity**: under `C.IsUnitaryCols`, for every `t < m`,
$\|\mathbf{r}_{t+1}\|_2^2 = \|\mathbf{r}_t\|_2^2 - \alpha_t^2$. -/
theorem IsUnitaryCols.norm_sq_gcrResStep_succ {m : ℕ} {C : Matrix I (Fin m) ℝ}
    (hC : C.IsUnitaryCols) (r₀ : I → ℝ) {t : ℕ} (ht : t < m) :
    ‖(WithLp.toLp 2 (gcrResStep C r₀ (t + 1)) : EuclideanSpace ℝ I)‖ ^ 2 =
      ‖(WithLp.toLp 2 (gcrResStep C r₀ t) : EuclideanSpace ℝ I)‖ ^ 2 -
        (gcrCoeff C r₀ ⟨t, ht⟩) ^ 2 := by
  rw [norm_toLp_sq, norm_toLp_sq, gcrResStep_succ_of_lt C r₀ ht]
  set r := gcrResStep C r₀ t
  set c : I → ℝ := fun i ↦ C i ⟨t, ht⟩
  have hα : c ⬝ᵥ r = gcrCoeff C r₀ ⟨t, ht⟩ := hC.gcrResStep_dotProduct_eq_gcrCoeff r₀ ⟨t, ht⟩
  have hcc : c ⬝ᵥ c = 1 := by simpa [c] using real_isUnitaryCols_col_dotProduct hC ⟨t, ht⟩ ⟨t, ht⟩
  rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm r c, hcc, hα]
  ring

/-- **Cumulative Pythagorean identity for `Matrix.gcrResidual`**:
$\|\mathbf{r}_m\|_2^2 = \|\mathbf{r}_0\|_2^2 - \|\mathbf{a}\|_2^2$. -/
theorem IsUnitaryCols.norm_sq_gcrResidual_eq {m : ℕ} {C : Matrix I (Fin m) ℝ}
    (hC : C.IsUnitaryCols) (r₀ : I → ℝ) :
    ‖(WithLp.toLp 2 (gcrResidual C r₀) : EuclideanSpace ℝ I)‖ ^ 2 =
      ‖(WithLp.toLp 2 r₀ : EuclideanSpace ℝ I)‖ ^ 2 -
        ‖(WithLp.toLp 2 (gcrCoeff C r₀) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  have hstep : ∀ k : ℕ, k ≤ m →
      ‖(WithLp.toLp 2 (gcrResStep C r₀ k) : EuclideanSpace ℝ I)‖ ^ 2 =
        ‖(WithLp.toLp 2 r₀ : EuclideanSpace ℝ I)‖ ^ 2 -
          ∑ j : Fin m with j.val < k, (gcrCoeff C r₀ j) ^ 2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hnotmem : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter fun j : Fin m ↦ j.val < k := by simp
      rw [hC.norm_sq_gcrResStep_succ r₀ hk, ih (Nat.le_of_succ_le hk), fin_filter_lt_succ hk,
        Finset.sum_insert hnotmem]
      ring
  have hm := hstep m le_rfl
  rw [hC.gcrResStep_eq_gcrResidual, fin_filter_lt_univ] at hm
  rw [hm, norm_toLp_sq (gcrCoeff C r₀)]
  simp only [dotProduct, sq]

/-- **Monotonic residual decrease**: the Euclidean norms of the stepwise GCR residuals
`gcrResStep C r₀ t` are antitone in `t`. -/
theorem IsUnitaryCols.antitone_norm_gcrResStep {m : ℕ} {C : Matrix I (Fin m) ℝ}
    (hC : C.IsUnitaryCols) (r₀ : I → ℝ) :
    Antitone fun t ↦ ‖(WithLp.toLp 2 (gcrResStep C r₀ t) : EuclideanSpace ℝ I)‖ := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  by_cases ht : t < m
  · rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hC.norm_sq_gcrResStep_succ r₀ ht]
    linarith [sq_nonneg (gcrCoeff C r₀ ⟨t, ht⟩)]
  · rw [gcrResStep_succ_of_le C r₀ (Nat.le_of_not_lt ht)]

/-- **Stepwise recursion theorem for economical preconditioned GCR**: under
`A.IsGCRFactorization Z C Γ`, the stepwise residual recursion satisfies
$\mathbf{c}_j^{\top} \mathbf{r}_j = \alpha_j$, $\mathbf{r}_m = \mathbf{b} - A \mathbf{u}_m$,
the Pythagorean drop $\|\mathbf{r}_{t+1}\|_2^2 = \|\mathbf{r}_t\|_2^2 - \alpha_t^2$, and
monotonic Euclidean residual decrease. -/
theorem IsGCRFactorization.gcrStep_recursive_eq {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    let r₀ := b - A *ᵥ u₀
    (∀ j : Fin m, (fun r ↦ C r j) ⬝ᵥ gcrResStep C r₀ j.val = gcrCoeff C r₀ j) ∧
      gcrResStep C r₀ m = b - A *ᵥ gcrEconUpdate u₀ Z C Γ r₀ ∧
      (∀ (t : ℕ) (ht : t < m),
        ‖(WithLp.toLp 2 (gcrResStep C r₀ (t + 1)) : EuclideanSpace ℝ I)‖ ^ 2 =
          ‖(WithLp.toLp 2 (gcrResStep C r₀ t) : EuclideanSpace ℝ I)‖ ^ 2 -
            (gcrCoeff C r₀ ⟨t, ht⟩) ^ 2) ∧
      Antitone fun t ↦ ‖(WithLp.toLp 2 (gcrResStep C r₀ t) : EuclideanSpace ℝ I)‖ :=
  ⟨fun j ↦ h.1.gcrResStep_dotProduct_eq_gcrCoeff (b - A *ᵥ u₀) j,
    (h.1.gcrResStep_eq_gcrResidual (b - A *ᵥ u₀)).trans (h.residual_gcrEconUpdate_eq b u₀).symm,
    fun _ ht ↦ h.1.norm_sq_gcrResStep_succ (b - A *ᵥ u₀) ht,
    h.1.antitone_norm_gcrResStep (b - A *ᵥ u₀)⟩

end MGSStepAndResidualRecursion

/-! ### 4. Minimal-residual optimality, Galerkin orthogonality, and exactness -/

section OptimalityAndExactness
variable {I : Type*} [Fintype I]

/-- Orthogonality of the projected residual `gcrResidual C r₀` to all columns of `C`. -/
theorem IsUnitaryCols.transpose_mulVec_gcrResidual {m : ℕ} {C : Matrix I (Fin m) ℝ}
    (hC : C.IsUnitaryCols) (r₀ : I → ℝ) : Cᵀ *ᵥ gcrResidual C r₀ = 0 := by
  rw [gcrResidual_def, mulVec_sub, mulVec_mulVec, real_isUnitaryCols_iff_transpose.mp hC,
    one_mulVec, gcrCoeff_def, sub_self]

/-- **Residual orthogonality against `C`**: under `A.IsGCRFactorization Z C Γ`,
$C^{\top} (\mathbf{b} - A \mathbf{u}_m) = 0$. -/
theorem IsGCRFactorization.transpose_mulVec_residual_gcrEconUpdate {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    Cᵀ *ᵥ (b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)) = 0 := by
  rw [h.residual_gcrEconUpdate_eq, h.1.transpose_mulVec_gcrResidual]

/-- **Galerkin residual orthogonality against `A * Z`**: under `A.IsGCRFactorization Z C Γ`,
$(A Z)^{\top} (\mathbf{b} - A \mathbf{u}_m) = 0$. -/
theorem IsGCRFactorization.transpose_mul_mulVec_residual_gcrEconUpdate {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    (A * Z)ᵀ *ᵥ (b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)) = 0 := by
  rw [h.2.2.2, transpose_mul, ← mulVec_mulVec,
    h.transpose_mulVec_residual_gcrEconUpdate, mulVec_zero]

/-- **Pythagorean residual expansion over `u₀ + range(Z)`**: for every `y : Fin m → ℝ`,
$\|\mathbf{b} - A(\mathbf{u}_0 + Z \mathbf{y})\|_2^2 =
\|\mathbf{b} - A \mathbf{u}_m\|_2^2 + \|\mathbf{a} - \Gamma \mathbf{y}\|_2^2$. -/
theorem IsGCRFactorization.norm_sq_residual_add_mulVec {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) (y : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (b - A *ᵥ (u₀ + Z *ᵥ y)) : EuclideanSpace ℝ I)‖ ^ 2 =
      ‖(WithLp.toLp 2 (b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)) : EuclideanSpace ℝ I)‖ ^ 2 +
        ‖(WithLp.toLp 2 (gcrCoeff C (b - A *ᵥ u₀) - Γ *ᵥ y) : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  set r₀ := b - A *ᵥ u₀
  set r_m := gcrResidual C r₀
  set d := gcrCoeff C r₀ - Γ *ᵥ y
  have hdecomp : b - A *ᵥ (u₀ + Z *ᵥ y) = r_m + C *ᵥ d := by
    rw [mulVec_add, sub_add_eq_sub_sub, mulVec_mulVec, h.2.2.2, ← mulVec_mulVec]
    simp only [r₀, r_m, d, gcrResidual_def, mulVec_sub]
    abel
  have horth : r_m ⬝ᵥ (C *ᵥ d) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, h.1.transpose_mulVec_gcrResidual, zero_dotProduct]
  have hnorm_Cd : (C *ᵥ d) ⬝ᵥ (C *ᵥ d) = d ⬝ᵥ d := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h.transpose_mul_self, one_mulVec]
  rw [h.residual_gcrEconUpdate_eq, hdecomp, norm_toLp_sq, norm_toLp_sq, norm_toLp_sq,
    add_dotProduct, dotProduct_add, dotProduct_add, horth, dotProduct_comm (C *ᵥ d) r_m, horth,
    hnorm_Cd]
  ring

/-- **Global minimal-residual inequality**: `gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)` minimizes the
Euclidean residual norm over all `y : Fin m → ℝ`. -/
theorem IsGCRFactorization.norm_residual_gcrEconUpdate_le {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) (y : Fin m → ℝ) :
    ‖(WithLp.toLp 2 (b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)) : EuclideanSpace ℝ I)‖ ≤
      ‖(WithLp.toLp 2 (b - A *ᵥ (u₀ + Z *ᵥ y)) : EuclideanSpace ℝ I)‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h.norm_sq_residual_add_mulVec b u₀ y]
  linarith [sq_nonneg
    ‖(WithLp.toLp 2 (gcrCoeff C (b - A *ᵥ u₀) - Γ *ᵥ y) : EuclideanSpace ℝ (Fin m))‖]

/-- **`IsLeast` Euclidean minimal-residual optimality** of `Matrix.gcrEconUpdate` over
$\mathbf{u}_0 + \mathrm{range}(Z)$. -/
theorem IsGCRFactorization.isLeast_norm_residual_gcrEconUpdate {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    IsLeast
      (Set.range fun y : Fin m → ℝ ↦
        ‖(WithLp.toLp 2 (b - A *ᵥ (u₀ + Z *ᵥ y)) : EuclideanSpace ℝ I)‖)
      ‖(WithLp.toLp 2 (b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)) : EuclideanSpace ℝ I)‖ :=
  ⟨⟨Γ⁻¹ *ᵥ gcrCoeff C (b - A *ᵥ u₀), rfl⟩,
    by rintro _ ⟨y, rfl⟩; exact h.norm_residual_gcrEconUpdate_le b u₀ y⟩

/-- **`IsLeast` minimal-residual optimality in `Matrix.linearResidual` form** over
`EuclideanSpace ℝ I`. -/
theorem IsGCRFactorization.isLeast_norm_linearResidual_gcrEconUpdate [DecidableEq I]
    {A : Matrix I I ℝ} {m : ℕ} {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : EuclideanSpace ℝ I) :
    IsLeast
      (Set.range fun y : EuclideanSpace ℝ (Fin m) ↦
        ‖A.linearResidual b (u₀ + Z.toEuclideanLin y)‖)
      ‖A.linearResidual b
        (WithLp.toLp 2 (gcrEconUpdate u₀.ofLp Z C Γ (b.ofLp - A *ᵥ u₀.ofLp)))‖ := by
  have hrew (y : EuclideanSpace ℝ (Fin m)) :
      A.linearResidual b (u₀ + Z.toEuclideanLin y) =
        WithLp.toLp 2 (b.ofLp - A *ᵥ (u₀.ofLp + Z *ᵥ y.ofLp)) := by
    apply WithLp.ofLp_injective 2
    simp [linearResidual_def, toLpLin_apply, mulVec_add]
  have hlhs :
      A.linearResidual b
        (WithLp.toLp 2 (gcrEconUpdate u₀.ofLp Z C Γ (b.ofLp - A *ᵥ u₀.ofLp))) =
        WithLp.toLp 2 (b.ofLp - A *ᵥ gcrEconUpdate u₀.ofLp Z C Γ (b.ofLp - A *ᵥ u₀.ofLp)) := by
    apply WithLp.ofLp_injective 2
    simp [linearResidual_def]
  refine ⟨⟨WithLp.toLp 2 (Γ⁻¹ *ᵥ gcrCoeff C (b.ofLp - A *ᵥ u₀.ofLp)), ?_⟩, ?_⟩
  · dsimp only
    rw [hrew, hlhs, gcrEconUpdate_def]
  · rintro _ ⟨y, rfl⟩
    dsimp only
    rw [hrew, hlhs]
    exact h.norm_residual_gcrEconUpdate_le b.ofLp u₀.ofLp y.ofLp

/-- **Uniqueness of the minimal-residual iterate**: any coefficient vector `y : Fin m → ℝ`
achieving the minimal Euclidean residual norm satisfies `y = Γ⁻¹ *ᵥ gcrCoeff C (b - A *ᵥ u₀)` and
`u₀ + Z *ᵥ y = gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)`. -/
theorem IsGCRFactorization.eq_gcrEconUpdate_of_norm_residual_eq {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) {y : Fin m → ℝ}
    (hy : ‖(WithLp.toLp 2 (b - A *ᵥ (u₀ + Z *ᵥ y)) : EuclideanSpace ℝ I)‖ =
      ‖(WithLp.toLp 2 (b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)) : EuclideanSpace ℝ I)‖) :
    y = Γ⁻¹ *ᵥ gcrCoeff C (b - A *ᵥ u₀) ∧
      u₀ + Z *ᵥ y = gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀) := by
  have hsq := h.norm_sq_residual_add_mulVec b u₀ y
  rw [hy] at hsq
  have hzero : gcrCoeff C (b - A *ᵥ u₀) - Γ *ᵥ y = 0 := by
    have hnorm0 :
        ‖(WithLp.toLp 2 (gcrCoeff C (b - A *ᵥ u₀) - Γ *ᵥ y) : EuclideanSpace ℝ (Fin m))‖ = 0 :=
      sq_eq_zero_iff.mp (by linarith)
    simpa using congr_arg WithLp.ofLp (norm_eq_zero.mp hnorm0)
  have hΓy : Γ *ᵥ y = gcrCoeff C (b - A *ᵥ u₀) := (sub_eq_zero.mp hzero).symm
  have hy_eq : y = Γ⁻¹ *ᵥ gcrCoeff C (b - A *ᵥ u₀) := by
    rw [← hΓy, mulVec_mulVec, h.inv_mul_gamma, one_mulVec]
  exact ⟨hy_eq, by rw [hy_eq, gcrEconUpdate_def]⟩

/-- **Necessary and sufficient exactness criterion**: the economical GCR residual vanishes if and
only if the initial residual $\mathbf{r}_0 = \mathbf{b} - A \mathbf{u}_0$ lies in
$\mathrm{range}(A Z)$. -/
theorem IsGCRFactorization.residual_gcrEconUpdate_eq_zero_iff {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀) = 0 ↔
      ∃ y : Fin m → ℝ, (A * Z) *ᵥ y = b - A *ᵥ u₀ := by
  constructor
  · intro h0
    refine ⟨Γ⁻¹ *ᵥ gcrCoeff C (b - A *ᵥ u₀), ?_⟩
    rw [gcrEconUpdate_def, mulVec_add, sub_add_eq_sub_sub, mulVec_mulVec, sub_eq_zero] at h0
    exact h0.symm
  · rintro ⟨y, hy⟩
    have hle := h.norm_residual_gcrEconUpdate_le b u₀ y
    have hsub : b - A *ᵥ (u₀ + Z *ᵥ y) = 0 := by
      rw [mulVec_add, sub_add_eq_sub_sub, mulVec_mulVec, hy, sub_self]
    rw [hsub] at hle
    have hnorm0 :
        ‖(WithLp.toLp 2 (b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)) : EuclideanSpace ℝ I)‖ =
          0 :=
      le_antisymm (by simpa using hle) (norm_nonneg _)
    simpa using congr_arg WithLp.ofLp (norm_eq_zero.mp hnorm0)

/-- **Exactness when `r₀ ∈ range(A * Z)`**. -/
theorem IsGCRFactorization.residual_gcrEconUpdate_eq_zero_of_exists {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ)
    (hex : ∃ y : Fin m → ℝ, (A * Z) *ᵥ y = b - A *ᵥ u₀) :
    b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀) = 0 :=
  (h.residual_gcrEconUpdate_eq_zero_iff b u₀).mpr hex

/-- **Full-dimension exact termination**: when `m = Fintype.card I`, any GCR factorization produces
an exact solution `b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀) = 0`. -/
theorem IsGCRFactorization.residual_gcrEconUpdate_eq_zero_of_card_eq {A : Matrix I I ℝ} {m : ℕ}
    (hm : m = Fintype.card I) {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀) = 0 := by
  classical
  have hCCt : C * Cᵀ = 1 :=
    (@Matrix.mul_eq_one_comm_of_card_eq I (Fin m) ℝ _ _ _ _ _ _ _ C Cᵀ
      (by simp [hm])).mpr h.transpose_mul_self
  rw [h.residual_gcrEconUpdate_eq, gcrResidual_def, gcrCoeff_def, mulVec_mulVec, hCCt, one_mulVec,
    sub_self]

end OptimalityAndExactness

/-! ### 5. Equivalence with standard recursive GCR / GMRESR -/

section StandardGCRDefs
variable {I : Type*}

/-- Auxiliary recursion over `ℕ` defining the standard GCR search directions. -/
@[expose] noncomputable def gcrStandardDirAux {m : ℕ} (Z : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) : ℕ → I → ℝ
  | j =>
    if hj : j < m then
      (Γ ⟨j, hj⟩ ⟨j, hj⟩)⁻¹ • ((fun r ↦ Z r ⟨j, hj⟩) -
        ∑ i : Fin j, Γ ⟨i.val, lt_trans i.isLt hj⟩ ⟨j, hj⟩ • gcrStandardDirAux Z Γ i.val)
    else 0
termination_by j => j
decreasing_by exact i.isLt

/-- The $j$-th standard (recursive) GCR/GMRESR search direction $\mathbf{p}_j$, defined by
$\mathbf{p}_j = \Gamma_{j, j}^{-1} \bigl(\mathbf{z}_j - \sum_{i < j} \Gamma_{i, j}
\mathbf{p}_i\bigr)$. -/
@[expose] noncomputable def gcrStandardDir {m : ℕ} (Z : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) : I → ℝ :=
  gcrStandardDirAux Z Γ j.val

/-- Recursive defining identity of `Matrix.gcrStandardDir`:
$\mathbf{p}_j = \Gamma_{j, j}^{-1} \bigl(\mathbf{z}_j - \sum_{i < j} \Gamma_{i, j}
\mathbf{p}_i\bigr)$. -/
theorem gcrStandardDir_eq {m : ℕ} (Z : Matrix I (Fin m) ℝ) (Γ : Matrix (Fin m) (Fin m) ℝ)
    (j : Fin m) :
    gcrStandardDir Z Γ j =
      (Γ j j)⁻¹ • ((fun r ↦ Z r j) -
        ∑ i : Fin m with i < j, Γ i j • gcrStandardDir Z Γ i) := by
  unfold gcrStandardDir
  conv_lhs => rw [gcrStandardDirAux.eq_1]
  rw [dite_eq_iff.mpr (Or.inl ⟨j.isLt, rfl⟩)]
  congr 2
  refine Finset.sum_bij (fun (i : Fin j.val) _ ↦ ⟨i.val, lt_trans i.isLt j.isLt⟩)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun a _ b _ hab ↦ Fin.ext (by simpa [Fin.ext_iff] using hab))
    (fun i hi ↦ ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Matrix $P \in M_{I \times m}(\mathbb{R})$ whose columns are the standard recursive GCR/GMRESR
search directions $\mathbf{p}_0, \dots, \mathbf{p}_{m-1}$. -/
@[expose] noncomputable def gcrStandardDirMatrix {m : ℕ} (Z : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) : Matrix I (Fin m) ℝ :=
  Matrix.of fun r j ↦ gcrStandardDir Z Γ j r

/-- Definitional expansion of `Matrix.gcrStandardDirMatrix`. -/
theorem gcrStandardDirMatrix_def {m : ℕ} (Z : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) :
    gcrStandardDirMatrix Z Γ = Matrix.of fun r j ↦ gcrStandardDir Z Γ j r := by rfl

/-- Entrywise evaluation of `Matrix.gcrStandardDirMatrix`. -/
@[simp, grind =] theorem gcrStandardDirMatrix_apply {m : ℕ} (Z : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (r : I) (j : Fin m) :
    gcrStandardDirMatrix Z Γ r j = gcrStandardDir Z Γ j r := by rfl

end StandardGCRDefs

section StandardGCREquivalence
variable {I : Type*} [Fintype I]

/-- The standard GCR search-direction matrix $P$ satisfies $P \Gamma = Z$. -/
theorem IsGCRFactorization.gcrStandardDirMatrix_mul_gamma {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) :
    gcrStandardDirMatrix Z Γ * Γ = Z := by
  ext r j
  have hdiag_ne : Γ j j ≠ 0 := (h.2.2.1 j).ne'
  have hpj := congr_fun (gcrStandardDir_eq Z Γ j) r
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] at hpj
  have hmul : Γ j j * gcrStandardDir Z Γ j r =
      Z r j - ∑ i : Fin m with i < j, Γ i j * gcrStandardDir Z Γ i r := by
    rw [hpj, ← mul_assoc, mul_inv_cancel₀ hdiag_ne, one_mul]
  have hsum : (gcrStandardDirMatrix Z Γ * Γ) r j =
      ∑ i : Fin m with i ≤ j, gcrStandardDir Z Γ i r * Γ i j := by
    rw [Matrix.mul_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hji : j < i := not_le.mp (by simpa using hi)
    rw [h.2.1 hji, mul_zero]
  have hsplit : (Finset.univ.filter fun i : Fin m ↦ i ≤ j) =
      insert j (Finset.univ.filter fun i : Fin m ↦ i < j) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  have hnotmem : j ∉ Finset.univ.filter fun i : Fin m ↦ i < j := by simp
  rw [hsum, hsplit, Finset.sum_insert hnotmem]
  have hcomm : ∑ i : Fin m with i < j, gcrStandardDir Z Γ i r * Γ i j =
      ∑ i : Fin m with i < j, Γ i j * gcrStandardDir Z Γ i r :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, mul_comm (gcrStandardDir Z Γ j r) (Γ j j), hmul, sub_add_cancel]

/-- The standard GCR search-direction matrix satisfies $P = Z \Gamma^{-1}$. -/
theorem IsGCRFactorization.gcrStandardDirMatrix_eq_mul_inv {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) :
    gcrStandardDirMatrix Z Γ = Z * Γ⁻¹ := by
  calc
    gcrStandardDirMatrix Z Γ = gcrStandardDirMatrix Z Γ * (Γ * Γ⁻¹) := by
      rw [h.gamma_mul_inv, Matrix.mul_one]
    _ = (gcrStandardDirMatrix Z Γ * Γ) * Γ⁻¹ := by rw [Matrix.mul_assoc]
    _ = Z * Γ⁻¹ := by rw [h.gcrStandardDirMatrix_mul_gamma]

/-- The standard GCR search-direction matrix satisfies $A P = C$. -/
theorem IsGCRFactorization.mul_gcrStandardDirMatrix {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) :
    A * gcrStandardDirMatrix Z Γ = C := by
  rw [h.gcrStandardDirMatrix_eq_mul_inv, ← Matrix.mul_assoc, h.2.2.2, Matrix.mul_assoc,
    h.gamma_mul_inv, Matrix.mul_one]

/-- Columnwise form of $A P = C$: $A \mathbf{p}_j = \mathbf{c}_j$ for every $j < m$. -/
theorem IsGCRFactorization.mulVec_gcrStandardDir {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (j : Fin m) :
    A *ᵥ gcrStandardDir Z Γ j = fun r ↦ C r j := by
  ext r
  simpa [Matrix.mul_apply, mulVec, dotProduct] using
    congr_fun (congr_fun h.mul_gcrStandardDirMatrix r) j

/-- The stepwise standard GCR/GMRESR iterate sequence starting from `u₀`:
$\mathbf{u}_{t+1} = \mathbf{u}_t + (\mathbf{c}_t^{\top} \mathbf{r}_t)\,\mathbf{p}_t$ for $t < m$. -/
@[expose] noncomputable def gcrStandardUpdate {m : ℕ} (u₀ : I → ℝ) (Z C : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (r₀ : I → ℝ) : ℕ → I → ℝ
  | 0 => u₀
  | t + 1 =>
    if ht : t < m then
      let αt := (fun r ↦ C r ⟨t, ht⟩) ⬝ᵥ gcrResStep C r₀ t
      gcrStandardUpdate u₀ Z C Γ r₀ t + αt • gcrStandardDir Z Γ ⟨t, ht⟩
    else
      gcrStandardUpdate u₀ Z C Γ r₀ t

/-- The initial iterate of `Matrix.gcrStandardUpdate` at step `0` is `u₀`. -/
@[simp, grind =] theorem gcrStandardUpdate_zero {m : ℕ} (u₀ : I → ℝ) (Z C : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (r₀ : I → ℝ) :
    gcrStandardUpdate u₀ Z C Γ r₀ 0 = u₀ := by rfl

/-- One-step advance of `Matrix.gcrStandardUpdate` for `t < m`. -/
theorem gcrStandardUpdate_succ_of_lt {m : ℕ} (u₀ : I → ℝ) (Z C : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (r₀ : I → ℝ) {t : ℕ} (ht : t < m) :
    gcrStandardUpdate u₀ Z C Γ r₀ (t + 1) =
      gcrStandardUpdate u₀ Z C Γ r₀ t +
        ((fun r ↦ C r ⟨t, ht⟩) ⬝ᵥ gcrResStep C r₀ t) • gcrStandardDir Z Γ ⟨t, ht⟩ := by
  simp [gcrStandardUpdate, ht]

/-- `Matrix.gcrStandardUpdate` stabilizes for `t ≥ m`. -/
theorem gcrStandardUpdate_succ_of_le {m : ℕ} (u₀ : I → ℝ) (Z C : Matrix I (Fin m) ℝ)
    (Γ : Matrix (Fin m) (Fin m) ℝ) (r₀ : I → ℝ) {t : ℕ} (ht : m ≤ t) :
    gcrStandardUpdate u₀ Z C Γ r₀ (t + 1) = gcrStandardUpdate u₀ Z C Γ r₀ t := by
  simp [gcrStandardUpdate, Nat.not_lt.mpr ht]

/-- Stepwise residual consistency of standard GCR/GMRESR: for every `t ≤ m`,
$\mathbf{b} - A \mathbf{u}_t^{\mathrm{std}} = \mathbf{r}_t$. -/
theorem IsGCRFactorization.residual_gcrStandardUpdate_eq {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    ∀ t : ℕ, t ≤ m →
      b - A *ᵥ gcrStandardUpdate u₀ Z C Γ (b - A *ᵥ u₀) t = gcrResStep C (b - A *ᵥ u₀) t
  | 0, _ => rfl
  | t + 1, ht => by
    have ht_lt : t < m := ht
    rw [gcrStandardUpdate_succ_of_lt u₀ Z C Γ (b - A *ᵥ u₀) ht_lt,
      gcrResStep_succ_of_lt C (b - A *ᵥ u₀) ht_lt, mulVec_add, mulVec_smul,
      h.mulVec_gcrStandardDir ⟨t, ht_lt⟩, sub_add_eq_sub_sub,
      h.residual_gcrStandardUpdate_eq b u₀ t (Nat.le_of_succ_le ht)]

/-- **Exact equivalence of economical GCR and standard GCR/GMRESR**: under
`A.IsGCRFactorization Z C Γ`, the economical update $\mathbf{u}_0 + Z (\Gamma^{-1} \mathbf{a})$
produces the exact same iterate and residual as the $m$-step recursive standard GCR/GMRESR
update. -/
theorem IsGCRFactorization.gcrEconUpdate_eq_standardGCR {A : Matrix I I ℝ} {m : ℕ}
    {Z C : Matrix I (Fin m) ℝ} {Γ : Matrix (Fin m) (Fin m) ℝ}
    (h : A.IsGCRFactorization Z C Γ) (b u₀ : I → ℝ) :
    let r₀ := b - A *ᵥ u₀
    gcrEconUpdate u₀ Z C Γ r₀ = gcrStandardUpdate u₀ Z C Γ r₀ m ∧
      b - A *ᵥ gcrEconUpdate u₀ Z C Γ r₀ = b - A *ᵥ gcrStandardUpdate u₀ Z C Γ r₀ m := by
  intro r₀
  have hsum : ∀ t : ℕ, t ≤ m →
      gcrStandardUpdate u₀ Z C Γ r₀ t =
        u₀ + ∑ j : Fin m with j.val < t, gcrCoeff C r₀ j • gcrStandardDir Z Γ j := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hnotmem : (⟨t, ht⟩ : Fin m) ∉ Finset.univ.filter fun j : Fin m ↦ j.val < t := by simp
      rw [gcrStandardUpdate_succ_of_lt u₀ Z C Γ r₀ ht,
        h.1.gcrResStep_dotProduct_eq_gcrCoeff r₀ ⟨t, ht⟩, ih (Nat.le_of_succ_le ht),
        fin_filter_lt_succ ht, Finset.sum_insert hnotmem]
      abel
  have hstd_m : gcrStandardUpdate u₀ Z C Γ r₀ m =
      u₀ + gcrStandardDirMatrix Z Γ *ᵥ gcrCoeff C r₀ := by
    have hm := hsum m le_rfl
    rw [fin_filter_lt_univ] at hm
    rw [hm, mulVec_eq_sum_smul]
    rfl
  have heq : gcrEconUpdate u₀ Z C Γ r₀ = gcrStandardUpdate u₀ Z C Γ r₀ m := by
    rw [hstd_m, h.gcrStandardDirMatrix_eq_mul_inv, ← mulVec_mulVec, gcrEconUpdate_def]
  exact ⟨heq, by rw [heq]⟩

end StandardGCREquivalence

/-! ### 6. Concrete `[Nontrivial]` witnesses on `Fin 3` -/

section Witnesses

/-- Concrete 2-step variable-preconditioned GCR witnesses on `Fin 3`:
1. A non-symmetric matrix `A` (`Aᵀ ≠ A`), distinct invertible variable preconditioners `B₀ ≠ B₁`,
   and a 2-step GCR factorization `A.IsGCRFactorization Z C Γ` with nonzero off-diagonal entry
   `Γ 0 1 ≠ 0`, exact residual match and strict residual drop for both `u₀ = 0` and nonzero
   `u₀ ≠ 0`, with `z_0 = B₀ *ᵥ r₀` and `z_1 = B₁ *ᵥ r₁`.
2. A negative witness `(A, Z, C, Γ_bad)` with positive diagonal entries failing
   `Matrix.IsGCRFactorization`. -/
theorem exists_isGCRFactorization_and_not_fin_three :
    (∃ (A B₀ B₁ : Matrix (Fin 3) (Fin 3) ℝ) (Z C : Matrix (Fin 3) (Fin 2) ℝ)
      (Γ : Matrix (Fin 2) (Fin 2) ℝ) (b u₀ : Fin 3 → ℝ),
      Aᵀ ≠ A ∧ B₀ ≠ B₁ ∧ u₀ ≠ 0 ∧ Γ 0 1 ≠ 0 ∧
      A.IsGCRFactorization Z C Γ ∧
      (fun r ↦ Z r 0) = B₀ *ᵥ (b - A *ᵥ u₀) ∧
      (fun r ↦ Z r 1) = B₁ *ᵥ gcrResStep C (b - A *ᵥ u₀) 1 ∧
      b - A *ᵥ gcrEconUpdate 0 Z C Γ b = gcrResidual C b ∧
      ‖(WithLp.toLp 2 (b - A *ᵥ gcrEconUpdate 0 Z C Γ b) : EuclideanSpace ℝ (Fin 3))‖ <
        ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 3))‖ ∧
      b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀) = gcrResidual C (b - A *ᵥ u₀) ∧
      ‖(WithLp.toLp 2 (b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)) :
          EuclideanSpace ℝ (Fin 3))‖ <
        ‖(WithLp.toLp 2 (b - A *ᵥ u₀) : EuclideanSpace ℝ (Fin 3))‖) ∧
      ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (Z C : Matrix (Fin 3) (Fin 2) ℝ)
        (Γ : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ j : Fin 2, 0 < Γ j j) ∧ ¬ A.IsGCRFactorization Z C Γ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 2 then 2 else 1) else if i = 0 ∧ j = 1 then 1 else 0
  let B₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if j = 0 then -1 else 0
  let B₁ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2
      else if i = 2 ∧ j = 1 then -1 else if i = 2 ∧ j = 2 then 1 else 0
  let Z : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  let C : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  let Γ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 1 then 2 else 0
  let b : Fin 3 → ℝ := fun i ↦ if i = 2 then 3 else 1
  let u₀ : Fin 3 → ℝ := fun i ↦ if i = 2 then 1 else 0
  have hAns : Aᵀ ≠ A := fun heq ↦ by
    have h01 := congr_fun (congr_fun heq 0) 1
    simp [A] at h01
  have hBne : B₀ ≠ B₁ := fun heq ↦ by
    have h11 := congr_fun (congr_fun heq 1) 1
    norm_num [B₀, B₁] at h11
  have hu₀ne : u₀ ≠ 0 := fun h0 ↦ by
    have h2 := congr_fun h0 2
    simp [u₀] at h2
  have hΓ01 : Γ 0 1 ≠ 0 := by norm_num [Γ]
  have hfact : A.IsGCRFactorization Z C Γ := by
    refine IsGCRFactorization.of_cols ?_ ?_ ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_three]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Γ]
    · intro j
      fin_cases j <;> norm_num [Γ]
    · intro j; ext i
      fin_cases j <;> fin_cases i <;>
        norm_num [A, Z, C, Γ, mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  have hz0 : (fun r ↦ Z r 0) = B₀ *ᵥ (b - A *ᵥ u₀) := by
    ext i; fin_cases i <;>
      norm_num [A, B₀, Z, b, u₀, mulVec, dotProduct, Fin.sum_univ_three]
  have hz1 : (fun r ↦ Z r 1) = B₁ *ᵥ gcrResStep C (b - A *ᵥ u₀) 1 := by
    ext i
    rw [gcrResStep_succ_of_lt C (b - A *ᵥ u₀) (by decide : 0 < 2), gcrResStep_zero]
    fin_cases i <;>
      norm_num [A, B₁, Z, C, b, u₀, mulVec, dotProduct, Fin.sum_univ_three]
  have hres0 : b - A *ᵥ gcrEconUpdate 0 Z C Γ b = gcrResidual C b := by
    simpa using hfact.residual_gcrEconUpdate_eq b 0
  have hdrop0 :
      ‖(WithLp.toLp 2 (b - A *ᵥ gcrEconUpdate 0 Z C Γ b) : EuclideanSpace ℝ (Fin 3))‖ <
        ‖(WithLp.toLp 2 b : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hres0, hfact.1.norm_sq_gcrResidual_eq b,
      norm_toLp_sq (gcrCoeff C b)]
    have hpos : 0 < gcrCoeff C b ⬝ᵥ gcrCoeff C b := by
      norm_num [gcrCoeff_apply, C, b, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    linarith
  have hdrop1 :
      ‖(WithLp.toLp 2 (b - A *ᵥ gcrEconUpdate u₀ Z C Γ (b - A *ᵥ u₀)) :
          EuclideanSpace ℝ (Fin 3))‖ <
        ‖(WithLp.toLp 2 (b - A *ᵥ u₀) : EuclideanSpace ℝ (Fin 3))‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hfact.residual_gcrEconUpdate_eq b u₀,
      hfact.1.norm_sq_gcrResidual_eq (b - A *ᵥ u₀), norm_toLp_sq (gcrCoeff C (b - A *ᵥ u₀))]
    have hpos : 0 < gcrCoeff C (b - A *ᵥ u₀) ⬝ᵥ gcrCoeff C (b - A *ᵥ u₀) := by
      norm_num [gcrCoeff_apply, A, C, b, u₀, mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_two]
    linarith
  let Γ_bad : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else 0
  refine ⟨⟨A, B₀, B₁, Z, C, Γ, b, u₀, hAns, hBne, hu₀ne, hΓ01, hfact, hz0, hz1,
    hres0, hdrop0, hfact.residual_gcrEconUpdate_eq b u₀, hdrop1⟩,
    ⟨A, Z, C, Γ_bad, fun j ↦ by fin_cases j <;> norm_num [Γ_bad], fun hbad ↦ ?_⟩⟩
  have h10 := hbad.2.1 (by decide : (0 : Fin 2) < (1 : Fin 2))
  norm_num [Γ_bad] at h10

end Witnesses

end Matrix
