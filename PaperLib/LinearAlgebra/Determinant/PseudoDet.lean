/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.CoreEP.Basic
public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.Topology.Algebra.Polynomial

/-!
# Matrix Pseudo-Determinants, Fitting Block Splittings, and Regularized Limits

This module develops the theory of the matrix pseudo-determinant (`PaperLib.Matrix.pseudoDet`),
defined for any square matrix `A : Matrix n n K` over a field `K` as the product of its nonzero
eigenvalues counted with algebraic multiplicity:
$$\det^+(A) = (-1)^{\lvert n \rvert - m_0(A)} [X^{m_0(A)}] \chi_A(X),$$
where $\chi_A(X) = \det(X I - A)$ is the characteristic polynomial of `A` and
$m_0(A) = \mathrm{rootMultiplicity}\, 0\, \chi_A$ is the algebraic multiplicity of `0` as an
eigenvalue of `A`.

1. **Definition and basic algebraic symmetries**: nonvanishing
   (`PaperLib.Matrix.pseudoDet_ne_zero`), coincidence with `Matrix.det` for units and matrices with
   nonzero determinant (`PaperLib.Matrix.pseudoDet_of_isUnit`,
   `PaperLib.Matrix.pseudoDet_of_det_ne_zero`), normalization `1` on nilpotent matrices
   (`PaperLib.Matrix.pseudoDet_of_isNilpotent`), invariance under transposition, conjugate
   transposition, simultaneous reindexing, and similarity (`PaperLib.Matrix.pseudoDet_transpose`,
   `PaperLib.Matrix.pseudoDet_conjTranspose`, `PaperLib.Matrix.pseudoDet_reindex`,
   `PaperLib.Matrix.IsSimilar.pseudoDet_eq`, `PaperLib.Matrix.pseudoDet_conj_of_mul_eq_one`), and
   explicit product evaluation on diagonal matrices (`PaperLib.Matrix.pseudoDet_diagonal`).
2. **Block matrices and Fitting splittings for index-at-most-one matrices**: closed-form Drazin
   inverse, Drazin index bound, zero-eigenvalue algebraic multiplicity, and pseudo-determinant
   for block-diagonal matrices `fromBlocks J 0 0 0`
   (`PaperLib.Matrix.drazinInverse_fromBlocks_zero`,
   `PaperLib.Matrix.drazinIndex_fromBlocks_zero_le_one`,
   `PaperLib.Matrix.pseudoDet_fromBlocks_zero`,
   `PaperLib.Matrix.pseudoDet_fromBlocks_zero_of_isUnit`,
   `PaperLib.Matrix.rootMultiplicity_zero_charpoly_fromBlocks_zero`), transport across similarity
   conjugations (`PaperLib.Matrix.drazinIndex_le_one_of_conj_fromBlocks_zero`,
   `PaperLib.Matrix.drazinInverse_eq_of_conj_fromBlocks_zero`,
   `PaperLib.Matrix.one_sub_mul_drazinInverse_eq_of_conj_fromBlocks_zero`,
   `PaperLib.Matrix.pseudoDet_eq_det_of_conj_fromBlocks_zero`,
   `PaperLib.Matrix.rootMultiplicity_zero_charpoly_eq_of_conj_fromBlocks_zero`), and universal
   existence of Fitting block diagonalizations when `drazinIndex H ≤ 1`
   (`PaperLib.Matrix.exists_conj_fromBlocks_zero_of_drazinIndex_le_one`,
   `PaperLib.Matrix.rootMultiplicity_zero_charpoly_eq_card_sub_rank`).
3. **Algebraic closure, Hermitian spectra, and positive-definite quadratic forms**:
   identification of `PaperLib.Matrix.pseudoDet` with the product of nonzero roots over any
   algebraically closed field (`PaperLib.Matrix.map_pseudoDet_eq_prod_filter_roots`,
   `PaperLib.Matrix.pseudoDet_eq_prod_filter_roots`), Hermitian nonzero-eigenvalue product formula
   (`PaperLib.Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues`), positivity of
   `PaperLib.Matrix.pseudoDet` on real positive-semidefinite matrices
   (`PaperLib.Matrix.PosSemidef.pseudoDet_pos`), and spectral expansion of `x ⬝ᵥ (P⁻¹ *ᵥ x)` for
   real positive-definite matrices
   (`PaperLib.Matrix.PosDef.dotProduct_inv_mulVec_eq_sum_eigenvalues`).
4. **Regularized determinant limits**: convergence of
   `ε ^ (-(A.charpoly.rootMultiplicity 0 : ℤ)) * (A + ε • 1).det` to `pseudoDet A` as `ε → 0`
   (`ε ≠ 0`) for arbitrary matrices over `RCLike 𝕜`
   (`PaperLib.Matrix.tendsto_zpow_neg_mul_det_add_smul_one`) and specialization to
   `ε ^ (-((Fintype.card n - A.rank : ℕ) : ℤ)) * (A + ε • 1).det` for Hermitian matrices
   (`PaperLib.Matrix.IsHermitian.tendsto_zpow_neg_card_sub_rank_mul_det_add_smul_one`).
5. **Concrete `Fin 2` and `Fin 3` witnesses**: explicit evaluations on a singular orthogonal
   projection over `ℚ` (`PaperLib.Matrix.pseudoDet_fin_two_proj`), an index-`2` nilpotent Jordan
   block over `ℚ` (`PaperLib.Matrix.pseudoDet_fin_two_nilpotent`,
   `PaperLib.Matrix.drazinIndex_fin_two_nilpotent`), and a singular diagonal matrix over `ℝ`
   (`PaperLib.Matrix.pseudoDet_fin_three_diag_singular`).

## Main declarations

* `PaperLib.Matrix.pseudoDet`, `PaperLib.Matrix.pseudoDet_def`,
  `PaperLib.Matrix.pseudoDet_ne_zero`, `PaperLib.Matrix.isUnit_pseudoDet`,
  `PaperLib.Matrix.pseudoDet_zero`, `PaperLib.Matrix.pseudoDet_one`,
  `PaperLib.Matrix.pseudoDet_of_isUnit`, `PaperLib.Matrix.pseudoDet_of_det_ne_zero`,
  `PaperLib.Matrix.pseudoDet_of_isNilpotent`, `PaperLib.Matrix.pseudoDet_transpose`,
  `PaperLib.Matrix.pseudoDet_conjTranspose`, `PaperLib.Matrix.pseudoDet_submatrix_equiv`,
  `PaperLib.Matrix.pseudoDet_reindex`, `PaperLib.Matrix.IsSimilar.pseudoDet_eq`,
  `PaperLib.Matrix.pseudoDet_conj_of_mul_eq_one`, `PaperLib.Matrix.pseudoDet_diagonal`.
* `PaperLib.Matrix.drazinInverse_fromBlocks_zero`,
  `PaperLib.Matrix.drazinIndex_fromBlocks_zero_le_one`,
  `PaperLib.Matrix.pseudoDet_fromBlocks_zero`,
  `PaperLib.Matrix.pseudoDet_fromBlocks_zero_of_isUnit`,
  `PaperLib.Matrix.rootMultiplicity_zero_charpoly_fromBlocks_zero`,
  `PaperLib.Matrix.drazinIndex_le_one_of_conj_fromBlocks_zero`,
  `PaperLib.Matrix.drazinInverse_eq_of_conj_fromBlocks_zero`,
  `PaperLib.Matrix.one_sub_mul_drazinInverse_eq_of_conj_fromBlocks_zero`,
  `PaperLib.Matrix.pseudoDet_eq_det_of_conj_fromBlocks_zero`,
  `PaperLib.Matrix.rootMultiplicity_zero_charpoly_eq_of_conj_fromBlocks_zero`,
  `PaperLib.Matrix.exists_conj_fromBlocks_zero_of_drazinIndex_le_one`,
  `PaperLib.Matrix.rootMultiplicity_zero_charpoly_eq_card_sub_rank`.
* `PaperLib.Matrix.map_pseudoDet_eq_prod_filter_roots`,
  `PaperLib.Matrix.pseudoDet_eq_prod_filter_roots`,
  `PaperLib.Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues`,
  `PaperLib.Matrix.PosSemidef.pseudoDet_pos`,
  `PaperLib.Matrix.PosDef.dotProduct_inv_mulVec_eq_sum_eigenvalues`.
* `PaperLib.Matrix.tendsto_zpow_neg_mul_det_add_smul_one`,
  `PaperLib.Matrix.IsHermitian.tendsto_zpow_neg_card_sub_rank_mul_det_add_smul_one`.
* `PaperLib.Matrix.pseudoDet_fin_two_proj`, `PaperLib.Matrix.pseudoDet_fin_two_nilpotent`,
  `PaperLib.Matrix.drazinIndex_fin_two_nilpotent`,
  `PaperLib.Matrix.pseudoDet_fin_three_diag_singular`.

## References

* M. P. Drazin, *Pseudo-Inverses in Associative Rings and Semigroups*, Amer. Math. Monthly 65
  (1958), 506–514, doi:10.1080/00029890.1958.11991949.
* A. Ben-Israel and T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  Springer, 2003, doi:10.1007/b97366.
* S. L. Campbell and C. D. Meyer, *Generalized Inverses of Linear Transformations*, SIAM, 2009,
  doi:10.1137/1.9780898719048.
* O. Knill, *Cauchy–Binet for pseudo-determinants*, Linear Algebra Appl. 459 (2014), 522–547,
  doi:10.1016/j.laa.2014.07.013.
* Robert Vrabel, *Determinant Dynamics under Low-Rank Perturbations: A Unified Framework for
  Singular Systems*, arXiv:2604.04650 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open PaperLib.Matrix (isDrazinInverseOf_drazinInverse mul_drazinInverse_comm
  drazinIndex_eq_zero_iff_isUnit range_pow_eq_of_drazinIndex_le ker_pow_eq_of_drazinIndex_le
  isCompl_range_pow_drazinIndex_ker_pow_drazinIndex isGroupInvertible_iff_drazinIndex_le_one)

/-! ### 1. Definition and basic algebraic symmetries -/

section BasicAlgebra

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The **pseudo-determinant** of a square matrix `A : Matrix n n K` over a field `K`, defined as
`(-1) ^ (Fintype.card n - A.charpoly.rootMultiplicity 0) *
A.charpoly.coeff (A.charpoly.rootMultiplicity 0)`, which equals the product of the nonzero
eigenvalues of `A` counted with algebraic multiplicity. -/
@[expose] noncomputable def pseudoDet (A : Matrix n n K) : K :=
  (-1) ^ (Fintype.card n - A.charpoly.rootMultiplicity 0) *
    A.charpoly.coeff (A.charpoly.rootMultiplicity 0)

/-- Definitional unfolding of `PaperLib.Matrix.pseudoDet`. -/
theorem pseudoDet_def (A : Matrix n n K) :
    pseudoDet A =
      (-1) ^ (Fintype.card n - A.charpoly.rootMultiplicity 0) *
        A.charpoly.coeff (A.charpoly.rootMultiplicity 0) :=
  rfl

private lemma rootMultiplicity_zero_and_coeff_of_eq_X_pow_mul {F : Type*} [Field F]
    {p q : Polynomial F} (hp : p ≠ 0) (k : ℕ) (hpq : p = Polynomial.X ^ k * q)
    (hq0 : q.coeff 0 ≠ 0) :
    p.rootMultiplicity 0 = k ∧ p.coeff k = q.coeff 0 := by
  have hq : q ≠ 0 := fun h ↦ hp (by rw [hpq, h, mul_zero])
  have hqt : q.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hq0
  have hmult : p.rootMultiplicity 0 = k := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree', hpq,
      Polynomial.natTrailingDegree_mul (pow_ne_zero k Polynomial.X_ne_zero) hq,
      Polynomial.natTrailingDegree_X_pow, hqt, add_zero]
  refine ⟨hmult, ?_⟩
  rw [hpq, Polynomial.coeff_X_pow_mul']
  simp

private lemma pseudoDet_of_charpoly_eq_prod_X_sub_C {F ι : Type*} [Field F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι F} (f : ι → F)
    (hcp : A.charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (f i))) :
    pseudoDet A = ∏ i ∈ Finset.univ.filter (fun i ↦ f i ≠ 0), f i := by
  let s₀ : Finset ι := Finset.univ.filter (fun i ↦ f i = 0)
  let s₁ : Finset ι := Finset.univ.filter (fun i ↦ f i ≠ 0)
  have hsplit :
      (∏ i : ι, (Polynomial.X - Polynomial.C (f i))) =
        (∏ i ∈ s₀, (Polynomial.X - Polynomial.C (f i))) *
          (∏ i ∈ s₁, (Polynomial.X - Polynomial.C (f i))) :=
    (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ f i = 0)
      (fun i ↦ Polynomial.X - Polynomial.C (f i))).symm
  have hs₀ : (∏ i ∈ s₀, (Polynomial.X - Polynomial.C (f i))) = Polynomial.X ^ s₀.card := by
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, map_zero, sub_zero]]
    simp
  let q : Polynomial F := ∏ i ∈ s₁, (Polynomial.X - Polynomial.C (f i))
  have hfac : A.charpoly = Polynomial.X ^ s₀.card * q := by rw [hcp, hsplit, hs₀]
  have hq0 : q.coeff 0 = (-1) ^ s₁.card * ∏ i ∈ s₁, f i := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    have hneg : (∏ i ∈ s₁, -f i) = ∏ i ∈ s₁, (-1 : F) * f i :=
      Finset.prod_congr rfl fun i _ ↦ by ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const]
  have hq0_ne : q.coeff 0 ≠ 0 := by
    rw [hq0]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
  obtain ⟨hmult, hcoeff⟩ :=
    rootMultiplicity_zero_and_coeff_of_eq_X_pow_mul A.charpoly_monic.ne_zero s₀.card hfac hq0_ne
  have hcard : s₀.card + s₁.card = Fintype.card ι :=
    Finset.card_filter_add_card_filter_not (fun i ↦ f i = 0)
  have hsub : Fintype.card ι - s₀.card = s₁.card :=
    Nat.sub_eq_of_eq_add (hcard.symm.trans (add_comm _ _))
  rw [pseudoDet_def, hmult, hcoeff, hsub, hq0, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_mul]

/-- The pseudo-determinant of any square matrix over a field `K` is nonzero. -/
@[simp]
theorem pseudoDet_ne_zero (A : Matrix n n K) : pseudoDet A ≠ 0 := by
  rw [pseudoDet_def, Polynomial.rootMultiplicity_eq_natTrailingDegree']
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Polynomial.trailingCoeff_ne_zero.mpr A.charpoly_monic.ne_zero)

/-- The pseudo-determinant of any square matrix over a field `K` is a unit. -/
theorem isUnit_pseudoDet (A : Matrix n n K) : IsUnit (pseudoDet A) :=
  (pseudoDet_ne_zero A).isUnit

/-- When `A.det ≠ 0`, `pseudoDet A` coincides with `A.det`. -/
theorem pseudoDet_of_det_ne_zero {A : Matrix n n K} (hA : A.det ≠ 0) :
    pseudoDet A = A.det := by
  have hcoeff0 : A.charpoly.coeff 0 ≠ 0 := by
    intro h0
    apply hA
    rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hmult : A.charpoly.rootMultiplicity 0 = 0 := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
    exact Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero hcoeff0
  rw [pseudoDet_def, hmult, Nat.sub_zero, ← Matrix.det_eq_sign_charpoly_coeff]

/-- When `A` is a unit, `pseudoDet A` coincides with `A.det`. -/
theorem pseudoDet_of_isUnit {A : Matrix n n K} (hA : IsUnit A) :
    pseudoDet A = A.det :=
  pseudoDet_of_det_ne_zero ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero

/-- The pseudo-determinant of the identity matrix is `1`. -/
@[simp, grind =]
theorem pseudoDet_one : pseudoDet (1 : Matrix n n K) = 1 := by
  rw [pseudoDet_of_isUnit isUnit_one, det_one]

/-- Every nilpotent matrix over a field `K` has pseudo-determinant `1`. -/
theorem pseudoDet_of_isNilpotent {A : Matrix n n K} (hA : IsNilpotent A) :
    pseudoDet A = 1 := by
  have hlin : IsNilpotent (A.mulVecLin : Module.End K (n → K)) :=
    hA.map (Matrix.toLinAlgEquiv' : Matrix n n K ≃ₐ[K] Module.End K (n → K))
  have hcp : A.charpoly = Polynomial.X ^ Fintype.card n := by
    rw [← Matrix.charpoly_mulVecLin, hlin.charpoly_eq_X_pow_finrank, Module.finrank_pi]
  have hmult : A.charpoly.rootMultiplicity 0 = Fintype.card n := by
    rw [hcp, Polynomial.rootMultiplicity_eq_natTrailingDegree', Polynomial.natTrailingDegree_X_pow]
  rw [pseudoDet_def, hmult, Nat.sub_self, pow_zero, one_mul, hcp, Polynomial.coeff_X_pow_self]

/-- The pseudo-determinant of the zero matrix is `1`. -/
@[simp, grind =]
theorem pseudoDet_zero : pseudoDet (0 : Matrix n n K) = 1 :=
  pseudoDet_of_isNilpotent IsNilpotent.zero

/-- Transposition preserves `PaperLib.Matrix.pseudoDet`. -/
@[simp, grind =]
theorem pseudoDet_transpose (A : Matrix n n K) : pseudoDet Aᵀ = pseudoDet A := by
  rw [pseudoDet_def, pseudoDet_def, charpoly_transpose]

/-- Over an `RCLike` scalar field `𝕜`, `pseudoDet Aᴴ = star (pseudoDet A)`. -/
@[simp, grind =]
theorem pseudoDet_conjTranspose {𝕜 : Type*} [RCLike 𝕜] (A : Matrix n n 𝕜) :
    pseudoDet Aᴴ = star (pseudoDet A) := by
  have hcp : Aᴴ.charpoly = A.charpoly.map (starRingEnd 𝕜) := by
    rw [show Aᴴ = (A.map (starRingEnd 𝕜))ᵀ from rfl, Matrix.charpoly_transpose,
      Matrix.charpoly_map]
  have hmult : Aᴴ.charpoly.rootMultiplicity 0 = A.charpoly.rootMultiplicity 0 := by
    rw [hcp]
    have h0 :=
      (Polynomial.eq_rootMultiplicity_map (starRingEnd 𝕜).injective 0 (p := A.charpoly)).symm
    rwa [map_zero] at h0
  rw [pseudoDet_def, pseudoDet_def, hmult, hcp, Polynomial.coeff_map, starRingEnd_apply,
    star_mul', star_pow, star_neg, star_one, mul_comm]

/-- Simultaneous row and column reindexing preserves `PaperLib.Matrix.pseudoDet`. -/
@[grind =]
theorem pseudoDet_reindex {m : Type*} [Fintype m] [DecidableEq m] (e : n ≃ m)
    (A : Matrix n n K) : pseudoDet (A.reindex e e) = pseudoDet A := by
  rw [pseudoDet_def, pseudoDet_def, Fintype.card_congr e.symm, charpoly_reindex]

/-- Simultaneous row and column submatrix reindexing by an equivalence preserves
`PaperLib.Matrix.pseudoDet`. -/
@[simp, grind =]
theorem pseudoDet_submatrix_equiv {m : Type*} [Fintype m] [DecidableEq m] (e : m ≃ n)
    (A : Matrix n n K) : pseudoDet (A.submatrix e e) = pseudoDet A := by
  have he : A.submatrix e e = A.reindex e.symm e.symm := by simp [Matrix.reindex_apply]
  rw [he, pseudoDet_reindex]

/-- Similar matrices over a field `K` have equal pseudo-determinants. -/
theorem IsSimilar.pseudoDet_eq {A B : Matrix n n K} (h : _root_.Matrix.IsSimilar A B) :
    pseudoDet A = pseudoDet B := by
  rw [pseudoDet_def, pseudoDet_def, h.charpoly_eq]

/-- Conjugation by matrices satisfying `S * T = 1` preserves `PaperLib.Matrix.pseudoDet`. -/
theorem pseudoDet_conj_of_mul_eq_one {A S T : Matrix n n K} (hST : S * T = 1) :
    pseudoDet (S * A * T) = pseudoDet A := by
  have hTS : T * S = 1 := mul_eq_one_comm.mp hST
  have hsim : _root_.Matrix.IsSimilar A (S * A * T) := ⟨⟨S, T, hST, hTS⟩, rfl⟩
  exact IsSimilar.pseudoDet_eq hsim |>.symm

/-- The pseudo-determinant of a diagonal matrix equals the product of its nonzero diagonal
entries. -/
@[simp]
theorem pseudoDet_diagonal [DecidableEq K] (d : n → K) :
    pseudoDet (Matrix.diagonal d) =
      ∏ i ∈ Finset.univ.filter (fun i ↦ d i ≠ 0), d i :=
  pseudoDet_of_charpoly_eq_prod_X_sub_C d (Matrix.charpoly_diagonal d)

end BasicAlgebra

/-! ### 2. Block matrices and Fitting splittings for index-at-most-one matrices -/

section BlockMatrices

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma fromBlocks_zero_pow_succ {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n n K) (k : ℕ) :
    (Matrix.fromBlocks J (0 : Matrix n m K) (0 : Matrix m n K) 0) ^ (k + 1) =
      Matrix.fromBlocks (J ^ (k + 1)) 0 0 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ (k + 1), ih, Matrix.fromBlocks_multiply, pow_succ _ (k + 1)]
    simp

private lemma isDrazinInverseOf_fromBlocks_zero {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n n K) :
    IsDrazinInverseOf (Matrix.fromBlocks J (0 : Matrix n m K) (0 : Matrix m n K) 0)
      (Matrix.fromBlocks (drazinInverse J) 0 0 0) (drazinIndex J + 1) := by
  have hJ : IsDrazinInverseOf J (drazinInverse J) (drazinIndex J + 1) :=
    (isDrazinInverseOf_drazinInverse J).mono (Nat.le_succ _)
  rw [isDrazinInverseOf_iff_pow_succ_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [Commute, SemiconjBy]
    simp [Matrix.fromBlocks_multiply, mul_drazinInverse_comm]
  · simp [Matrix.fromBlocks_multiply]
  · rw [fromBlocks_zero_pow_succ, fromBlocks_zero_pow_succ]
    simp [Matrix.fromBlocks_multiply, hJ.pow_succ_mul_eq_pow le_rfl]

/-- The Drazin inverse of `Matrix.fromBlocks J 0 0 0` is
`Matrix.fromBlocks (drazinInverse J) 0 0 0`. -/
theorem drazinInverse_fromBlocks_zero {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n n K) :
    drazinInverse (Matrix.fromBlocks J (0 : Matrix n m K) (0 : Matrix m n K) 0) =
      Matrix.fromBlocks (drazinInverse J) 0 0 0 :=
  (isDrazinInverseOf_fromBlocks_zero J).eq_drazinInverse.symm

/-- If `J` is a unit, then `Matrix.fromBlocks J 0 0 0` has Drazin index at most `1`. -/
theorem drazinIndex_fromBlocks_zero_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {J : Matrix n n K} (hJ : IsUnit J) :
    drazinIndex (Matrix.fromBlocks J (0 : Matrix n m K) (0 : Matrix m n K) 0) ≤ 1 := by
  have h := isDrazinInverseOf_fromBlocks_zero (m := m) J
  rw [drazinIndex_eq_zero_iff_isUnit.mpr hJ, zero_add] at h
  exact h.drazinIndex_le

/-- Bordering a square matrix `J` with zero blocks preserves `PaperLib.Matrix.pseudoDet`. -/
theorem pseudoDet_fromBlocks_zero {m : Type*} [Fintype m] [DecidableEq m]
    (J : Matrix n n K) :
    pseudoDet (Matrix.fromBlocks J (0 : Matrix n m K) (0 : Matrix m n K) 0) = pseudoDet J := by
  let B := Matrix.fromBlocks J (0 : Matrix n m K) (0 : Matrix m n K) 0
  have hcp : B.charpoly = Polynomial.X ^ Fintype.card m * J.charpoly := by
    rw [Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, mul_comm]
  obtain ⟨q, hJq, hq_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd J.charpoly
      J.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at hJq hq_ndvd
  have hq0 : q.coeff 0 ≠ 0 := mt Polynomial.X_dvd_iff.mpr hq_ndvd
  have hB_fac :
      B.charpoly = Polynomial.X ^ (Fintype.card m + J.charpoly.rootMultiplicity 0) * q := by
    rw [hcp]
    nth_rw 1 [hJq]
    rw [← mul_assoc, ← pow_add]
  obtain ⟨hmult_B, hcoeff_B⟩ :=
    rootMultiplicity_zero_and_coeff_of_eq_X_pow_mul B.charpoly_monic.ne_zero
      (Fintype.card m + J.charpoly.rootMultiplicity 0) hB_fac hq0
  obtain ⟨_, hcoeff_J⟩ :=
    rootMultiplicity_zero_and_coeff_of_eq_X_pow_mul J.charpoly_monic.ne_zero
      (J.charpoly.rootMultiplicity 0) hJq hq0
  have hcard :
      Fintype.card (n ⊕ m) - (Fintype.card m + J.charpoly.rootMultiplicity 0) =
        Fintype.card n - J.charpoly.rootMultiplicity 0 := by
    rw [Fintype.card_sum]
    omega
  rw [pseudoDet_def, pseudoDet_def, hmult_B, hcoeff_B, ← hcoeff_J, hcard]

/-- When `J` is a unit, `pseudoDet (Matrix.fromBlocks J 0 0 0) = J.det`. -/
theorem pseudoDet_fromBlocks_zero_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {J : Matrix n n K} (hJ : IsUnit J) :
    pseudoDet (Matrix.fromBlocks J (0 : Matrix n m K) (0 : Matrix m n K) 0) = J.det := by
  rw [pseudoDet_fromBlocks_zero, pseudoDet_of_isUnit hJ]

/-- When `J` is a unit, the algebraic multiplicity of `0` in `(Matrix.fromBlocks J 0 0 0).charpoly`
equals `Fintype.card m`. -/
theorem rootMultiplicity_zero_charpoly_fromBlocks_zero {m : Type*} [Fintype m] [DecidableEq m]
    {J : Matrix n n K} (hJ : IsUnit J) :
    (Matrix.fromBlocks J (0 : Matrix n m K) (0 : Matrix m n K) 0).charpoly.rootMultiplicity 0 =
      Fintype.card m := by
  have hJ0 : J.charpoly.rootMultiplicity 0 = 0 := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
    refine Polynomial.natTrailingDegree_eq_zero_of_constantCoeff_ne_zero ?_
    rw [Polynomial.constantCoeff_apply]
    intro h0
    apply ((Matrix.isUnit_iff_isUnit_det J).mp hJ).ne_zero
    rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero]
  rw [Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero,
    Polynomial.rootMultiplicity_mul (mul_ne_zero J.charpoly_monic.ne_zero
      (pow_ne_zero _ Polynomial.X_ne_zero)),
    hJ0, zero_add, Polynomial.rootMultiplicity_eq_natTrailingDegree',
    Polynomial.natTrailingDegree_X_pow]

private lemma drazinInverse_eq_inv_of_isUnit {q : Type*} [Fintype q] [DecidableEq q]
    {J : Matrix q q K} (hJ : IsUnit J) : drazinInverse J = J⁻¹ := by
  have hdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have h1 : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hdet
  have h2 : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hdet
  have hd : IsDrazinInverseOf J J⁻¹ 0 := by
    rw [isDrazinInverseOf_iff_pow_succ_mul, pow_zero, pow_one]
    refine ⟨h1.trans h2.symm, ?_, h1⟩
    rw [h2, one_mul]
  exact hd.eq_drazinInverse.symm

private noncomputable def conjRingEquivOfIsUnit {S : Matrix n n K} (hS : IsUnit S) :
    Matrix n n K ≃+* Matrix n n K where
  toFun M := S * M * S⁻¹
  invFun M := S⁻¹ * M * S
  left_inv M := by
    have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have h2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
    calc S⁻¹ * (S * M * S⁻¹) * S
        = (S⁻¹ * S) * M * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = 1 * M * 1 := by rw [h2]
      _ = M := by simp
  right_inv M := by
    have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have h1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
    calc S * (S⁻¹ * M * S) * S⁻¹
        = (S * S⁻¹) * M * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * M * 1 := by rw [h1]
      _ = M := by simp
  map_mul' M N := by
    have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have h2 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc S⁻¹ S (N * S⁻¹), h2, one_mul]
  map_add' M N := by simp only [Matrix.mul_add, Matrix.add_mul]

private lemma conjRingEquivOfIsUnit_apply {S M : Matrix n n K} (hS : IsUnit S) :
    conjRingEquivOfIsUnit hS M = S * M * S⁻¹ :=
  rfl

private lemma eq_conjRingEquivOfIsUnit_of_conj_eq {S H B : Matrix n n K} (hS : IsUnit S)
    (hH : S⁻¹ * H * S = B) : H = conjRingEquivOfIsUnit hS B := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have h1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  rw [conjRingEquivOfIsUnit_apply, ← hH]
  calc H = 1 * H * 1 := by simp
    _ = (S * S⁻¹) * H * (S * S⁻¹) := by rw [h1]
    _ = S * (S⁻¹ * H * S) * S⁻¹ := by simp only [Matrix.mul_assoc]

/-- If `S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 0)` with `S` and `J` units, then
`drazinIndex H ≤ 1`. -/
theorem drazinIndex_le_one_of_conj_fromBlocks_zero {q ν : Type*} [Fintype q] [DecidableEq q]
    {e : q ⊕ ν ≃ n} {H S : Matrix n n K} {J : Matrix q q K}
    (hS : IsUnit S) (hJ : IsUnit J)
    (hH : S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 (0 : Matrix ν ν K))) :
    drazinIndex H ≤ 1 := by
  classical
  have instFinSum : Finite (q ⊕ ν) := Finite.of_equiv n e.symm
  have instFinNu : Finite ν := Finite.of_injective (Sum.inr : ν → q ⊕ ν) Sum.inr_injective
  let instFintypeNu : Fintype ν := Fintype.ofFinite ν
  rw [eq_conjRingEquivOfIsUnit_of_conj_eq hS hH, (conjRingEquivOfIsUnit hS).drazinIndex_apply,
    drazinIndex_reindex]
  exact drazinIndex_fromBlocks_zero_le_one hJ

/-- If `S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 0)` with `S` and `J` units, then
`drazinInverse H = S * Matrix.reindex e e (Matrix.fromBlocks J⁻¹ 0 0 0) * S⁻¹`. -/
theorem drazinInverse_eq_of_conj_fromBlocks_zero {q ν : Type*} [Fintype q] [DecidableEq q]
    {e : q ⊕ ν ≃ n} {H S : Matrix n n K} {J : Matrix q q K}
    (hS : IsUnit S) (hJ : IsUnit J)
    (hH : S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 (0 : Matrix ν ν K))) :
    drazinInverse H = S * Matrix.reindex e e (Matrix.fromBlocks J⁻¹ 0 0 0) * S⁻¹ := by
  classical
  have instFinSum : Finite (q ⊕ ν) := Finite.of_equiv n e.symm
  have instFinNu : Finite ν := Finite.of_injective (Sum.inr : ν → q ⊕ ν) Sum.inr_injective
  let instFintypeNu : Fintype ν := Fintype.ofFinite ν
  rw [eq_conjRingEquivOfIsUnit_of_conj_eq hS hH,
    ← (conjRingEquivOfIsUnit hS).map_drazinInverse, conjRingEquivOfIsUnit_apply,
    drazinInverse_reindex, drazinInverse_fromBlocks_zero, drazinInverse_eq_inv_of_isUnit hJ]

/-- If `S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 0)` with `S` and `J` units, then
`1 - H * drazinInverse H = S * Matrix.reindex e e (Matrix.fromBlocks 0 0 0 1) * S⁻¹`. -/
theorem one_sub_mul_drazinInverse_eq_of_conj_fromBlocks_zero {q ν : Type*} [Fintype q]
    [DecidableEq q] [DecidableEq ν] {e : q ⊕ ν ≃ n} {H S : Matrix n n K}
    {J : Matrix q q K} (hS : IsUnit S) (hJ : IsUnit J)
    (hH : S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 (0 : Matrix ν ν K))) :
    1 - H * drazinInverse H =
      S * Matrix.reindex e e (Matrix.fromBlocks (0 : Matrix q q K) 0 0 (1 : Matrix ν ν K)) *
        S⁻¹ := by
  have instFinSum : Finite (q ⊕ ν) := Finite.of_equiv n e.symm
  have instFinNu : Finite ν := Finite.of_injective (Sum.inr : ν → q ⊕ ν) Sum.inr_injective
  let instFintypeNu : Fintype ν := Fintype.ofFinite ν
  let φ := conjRingEquivOfIsUnit hS
  let ψ := Matrix.reindexAlgEquiv K K e
  have h1 : (1 : Matrix n n K) = φ (ψ (Matrix.fromBlocks 1 0 0 1)) := by
    rw [Matrix.fromBlocks_one, map_one, map_one]
  have hH' : H = φ (ψ (Matrix.fromBlocks J 0 0 0)) := eq_conjRingEquivOfIsUnit_of_conj_eq hS hH
  have hD' : drazinInverse H = φ (ψ (Matrix.fromBlocks J⁻¹ 0 0 0)) :=
    drazinInverse_eq_of_conj_fromBlocks_zero hS hJ hH
  have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hJ)
  rw [h1, hD', hH']
  change φ (ψ (Matrix.fromBlocks 1 0 0 1)) -
      φ (ψ (Matrix.fromBlocks J 0 0 0)) * φ (ψ (Matrix.fromBlocks J⁻¹ 0 0 0)) =
    φ (ψ (Matrix.fromBlocks (0 : Matrix q q K) 0 0 (1 : Matrix ν ν K)))
  rw [← map_mul, ← map_sub, ← map_mul, ← map_sub]
  congr 2
  rw [Matrix.fromBlocks_multiply, hJJ]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- If `S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 0)` with `S` and `J` units, then
`pseudoDet H = J.det`. -/
theorem pseudoDet_eq_det_of_conj_fromBlocks_zero {q ν : Type*} [Fintype q] [DecidableEq q]
    {e : q ⊕ ν ≃ n} {H S : Matrix n n K} {J : Matrix q q K}
    (hS : IsUnit S) (hJ : IsUnit J)
    (hH : S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 (0 : Matrix ν ν K))) :
    pseudoDet H = J.det := by
  classical
  have instFinSum : Finite (q ⊕ ν) := Finite.of_equiv n e.symm
  have instFinNu : Finite ν := Finite.of_injective (Sum.inr : ν → q ⊕ ν) Sum.inr_injective
  let instFintypeNu : Fintype ν := Fintype.ofFinite ν
  have h1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
  rw [eq_conjRingEquivOfIsUnit_of_conj_eq hS hH, conjRingEquivOfIsUnit_apply,
    pseudoDet_conj_of_mul_eq_one h1, pseudoDet_reindex, pseudoDet_fromBlocks_zero_of_isUnit hJ]

/-- If `S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 0)` with `S` and `J` units, then
`H.charpoly.rootMultiplicity 0 = Fintype.card ν`. -/
theorem rootMultiplicity_zero_charpoly_eq_of_conj_fromBlocks_zero {q ν : Type*} [Fintype q]
    [DecidableEq q] [Fintype ν] {e : q ⊕ ν ≃ n} {H S : Matrix n n K}
    {J : Matrix q q K} (hS : IsUnit S) (hJ : IsUnit J)
    (hH : S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 (0 : Matrix ν ν K))) :
    H.charpoly.rootMultiplicity 0 = Fintype.card ν := by
  classical
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  let uS : (Matrix n n K)ˣ :=
    ⟨S, S⁻¹, Matrix.mul_nonsing_inv S hdet, Matrix.nonsing_inv_mul S hdet⟩
  have hsim :
      _root_.Matrix.IsSimilar
        (Matrix.reindex e e (Matrix.fromBlocks J 0 0 (0 : Matrix ν ν K))) H :=
    ⟨uS, (eq_conjRingEquivOfIsUnit_of_conj_eq hS hH).symm⟩
  rw [← hsim.charpoly_eq, Matrix.charpoly_reindex]
  exact rootMultiplicity_zero_charpoly_fromBlocks_zero hJ

/-- **Fitting block diagonalization for matrices with `drazinIndex H ≤ 1`**: over any field `K`,
if `drazinIndex H ≤ 1`, then for any index equivalence
`e : Fin H.rank ⊕ Fin (Fintype.card n - H.rank) ≃ n`, there exist invertible matrices
`S : Matrix n n K` and `J : Matrix (Fin H.rank) (Fin H.rank) K` such that
`S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 0)`. -/
theorem exists_conj_fromBlocks_zero_of_drazinIndex_le_one {H : Matrix n n K}
    (hH : drazinIndex H ≤ 1)
    (e : Fin H.rank ⊕ Fin (Fintype.card n - H.rank) ≃ n) :
    ∃ (S : Matrix n n K) (J : Matrix (Fin H.rank) (Fin H.rank) K),
      IsUnit S ∧ IsUnit J ∧
        S⁻¹ * H * S = Matrix.reindex e e (Matrix.fromBlocks J 0 0 0) := by
  let U : Submodule K (n → K) := LinearMap.range H.mulVecLin
  let V : Submodule K (n → K) := LinearMap.ker H.mulVecLin
  have hU_eq : LinearMap.range (H ^ drazinIndex H).mulVecLin = U := by
    rw [← range_pow_eq_of_drazinIndex_le hH, pow_one]
  have hV_eq : LinearMap.ker (H ^ drazinIndex H).mulVecLin = V := by
    rw [← ker_pow_eq_of_drazinIndex_le hH, pow_one]
  have hUV : IsCompl U V := by
    rw [← hU_eq, ← hV_eq]
    exact isCompl_range_pow_drazinIndex_ker_pow_drazinIndex H
  have hdimU : Module.finrank K U = H.rank := Matrix.finrank_range_mulVecLin H
  have hdimV : Module.finrank K V = Fintype.card n - H.rank := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hUV
    rw [Module.finrank_pi K, hdimU] at hsum
    omega
  let bU : Module.Basis (Fin H.rank) K U := (Module.finBasis K U).reindex (finCongr hdimU)
  let bV : Module.Basis (Fin (Fintype.card n - H.rank)) K V :=
    (Module.finBasis K V).reindex (finCongr hdimV)
  let eUV := U.prodEquivOfIsCompl V hUV
  let b₀ := (bU.prod bV).map eUV
  let b : Module.Basis n K (n → K) := b₀.reindex e
  let bStd : Module.Basis n K (n → K) := Pi.basisFun K n
  let S : Matrix n n K := bStd.toMatrix b
  let Sinv : Matrix n n K := b.toMatrix bStd
  have hSS : S * Sinv = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hSS' : Sinv * S = 1 := by
    rw [Module.Basis.toMatrix_mul_toMatrix, Module.Basis.toMatrix_self]
  have hS : IsUnit S := ⟨⟨S, Sinv, hSS, hSS'⟩, rfl⟩
  have hSinv_eq : S⁻¹ = Sinv := Matrix.inv_eq_right_inv hSS
  let hU_inv : ∀ x ∈ U, H.mulVecLin x ∈ U := fun x _ ↦ ⟨x, rfl⟩
  let H_U : U →ₗ[K] U := H.mulVecLin.restrict hU_inv
  have hHU_inj : Function.Injective H_U := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply Subtype.ext
    have hu1 : (u : n → K) ∈ U := u.property
    have hu2 : (u : n → K) ∈ V := by
      change H.mulVecLin (u : n → K) = 0
      rw [← LinearMap.coe_restrict_apply hU_inv u, hu, ZeroMemClass.coe_zero]
    have hbot : (u : n → K) ∈ U ⊓ V := ⟨hu1, hu2⟩
    rwa [hUV.inf_eq_bot, Submodule.mem_bot] at hbot
  have hHU_surj : Function.Surjective H_U := LinearMap.surjective_of_injective hHU_inj
  let eHU : U ≃ₗ[K] U := LinearEquiv.ofBijective H_U ⟨hHU_inj, hHU_surj⟩
  let J : Matrix (Fin H.rank) (Fin H.rank) K := LinearMap.toMatrix bU bU H_U
  let Jinv : Matrix (Fin H.rank) (Fin H.rank) K :=
    LinearMap.toMatrix bU bU (eHU.symm : U →ₗ[K] U)
  have hJJ : J * Jinv = 1 := by
    rw [← LinearMap.toMatrix_comp, show H_U.comp (eHU.symm : U →ₗ[K] U) = LinearMap.id from
      LinearMap.ext fun u ↦ eHU.apply_symm_apply u, LinearMap.toMatrix_id]
  have hJJ' : Jinv * J = 1 := by
    rw [← LinearMap.toMatrix_comp, show (eHU.symm : U →ₗ[K] U).comp H_U = LinearMap.id from
      LinearMap.ext fun u ↦ eHU.symm_apply_apply u, LinearMap.toMatrix_id]
  have hJ : IsUnit J := ⟨⟨J, Jinv, hJJ, hJJ'⟩, rfl⟩
  have hH_std : LinearMap.toMatrix bStd bStd H.mulVecLin = H := by
    ext i j
    simp [bStd]
  have hmat_b : LinearMap.toMatrix b b H.mulVecLin =
      Matrix.reindex e e (LinearMap.toMatrix b₀ b₀ H.mulVecLin) := by
    ext i j
    simp [b, LinearMap.toMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hmat_b0 : LinearMap.toMatrix b₀ b₀ H.mulVecLin = Matrix.fromBlocks J 0 0 0 := by
    have hval : ∀ j : Fin H.rank, H.mulVecLin (b₀ (Sum.inl j)) = eUV (H_U (bU j), 0) :=
      fun j ↦ by simp [b₀, eUV, H_U]
    have hker : ∀ j : Fin (Fintype.card n - H.rank), H.mulVecLin (b₀ (Sum.inr j)) = 0 :=
      fun j ↦ by
        have hb : b₀ (Sum.inr j) = (bV j : n → K) := by
          simp [b₀, eUV]
        rw [hb]
        exact (bV j).property
    ext (i | i) (j | j)
    · rw [LinearMap.toMatrix_apply, hval j]
      simp [b₀, LinearEquiv.trans_apply, J, LinearMap.toMatrix_apply]
    · rw [LinearMap.toMatrix_apply, hker j, map_zero, FunLike.coe_zero, Pi.zero_apply]
      simp
    · rw [LinearMap.toMatrix_apply, hval j]
      simp [b₀, LinearEquiv.trans_apply]
    · rw [LinearMap.toMatrix_apply, hker j, map_zero, FunLike.coe_zero, Pi.zero_apply]
      simp
  have hconj : Sinv * H * S = LinearMap.toMatrix b b H.mulVecLin := by
    calc Sinv * H * S
        = b.toMatrix bStd * LinearMap.toMatrix bStd bStd H.mulVecLin * bStd.toMatrix b := by
            rw [hH_std]
      _ = LinearMap.toMatrix b b H.mulVecLin :=
            basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _
  refine ⟨S, J, hS, hJ, ?_⟩
  rw [hSinv_eq, hconj, hmat_b, hmat_b0]

/-- When `drazinIndex H ≤ 1`, the algebraic multiplicity of `0` in `H.charpoly` equals
`Fintype.card n - H.rank`. -/
theorem rootMultiplicity_zero_charpoly_eq_card_sub_rank {H : Matrix n n K}
    (hH : drazinIndex H ≤ 1) :
    H.charpoly.rootMultiplicity 0 = Fintype.card n - H.rank := by
  let e : Fin H.rank ⊕ Fin (Fintype.card n - H.rank) ≃ n :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le (Matrix.rank_le_card_height H)])
  obtain ⟨S, J, hS, hJ, hconj⟩ := exists_conj_fromBlocks_zero_of_drazinIndex_le_one hH e
  simpa using rootMultiplicity_zero_charpoly_eq_of_conj_fromBlocks_zero hS hJ hconj

end BlockMatrices

/-! ### 3. Algebraic closure, Hermitian spectra, and positive-definite quadratic forms -/

section SpectralIdentities

open scoped InnerProductSpace

/-- Over any ring homomorphism `f : K →+* L` into an algebraically closed field `L`,
`f (pseudoDet A)` equals the product of the nonzero roots of `A.charpoly.map f`, counted with
multiplicity. -/
theorem map_pseudoDet_eq_prod_filter_roots {K L n : Type*} [Field K] [Field L]
    [IsAlgClosed L] [DecidableEq L] [Fintype n] [DecidableEq n]
    (f : K →+* L) (A : Matrix n n K) :
    f (pseudoDet A) = ((A.charpoly.map f).roots.filter (· ≠ 0)).prod := by
  let p : Polynomial L := A.charpoly.map f
  have hp_monic : p.Monic := A.charpoly_monic.map f
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_deg : p.natDegree = Fintype.card n :=
    (A.charpoly.natDegree_map_eq_of_injective f.injective).trans
      A.charpoly_natDegree_eq_dim
  have hmult : p.rootMultiplicity 0 = A.charpoly.rootMultiplicity 0 := by
    rw [← map_zero f]
    exact (Polynomial.eq_rootMultiplicity_map f.injective 0).symm
  have hf_pdet :
      f (pseudoDet A) = (-1) ^ (Fintype.card n - p.rootMultiplicity 0) *
        p.coeff (p.rootMultiplicity 0) := by
    rw [pseudoDet_def, map_mul, map_pow, map_neg, map_one, hmult, Polynomial.coeff_map]
  have hp_eq : (p.roots.map fun a : L ↦ Polynomial.X - Polynomial.C a).prod = p :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp_monic
      IsAlgClosed.card_roots_eq_natDegree
  let r₀ : Multiset L := p.roots.filter (· = 0)
  let r₁ : Multiset L := p.roots.filter (· ≠ 0)
  have hr_add : r₀ + r₁ = p.roots := Multiset.filter_add_not (· = 0) p.roots
  have hr_card : r₀.card + r₁.card = Fintype.card n := by
    rw [← Multiset.card_add, hr_add, IsAlgClosed.card_roots_eq_natDegree, hp_deg]
  have hr₀_eq : r₀ = Multiset.replicate r₀.card (0 : L) :=
    Multiset.eq_replicate.mpr ⟨rfl, fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩
  have hr₀_prod :
      (r₀.map fun a : L ↦ Polynomial.X - Polynomial.C a).prod = Polynomial.X ^ r₀.card := by
    rw [hr₀_eq, Multiset.map_replicate, Polynomial.C_0, sub_zero, Multiset.prod_replicate,
      Multiset.card_replicate]
  let q : Polynomial L := (r₁.map fun a : L ↦ Polynomial.X - Polynomial.C a).prod
  have hp_fac : p = Polynomial.X ^ r₀.card * q := by
    rw [← hp_eq, ← hr_add, Multiset.map_add, Multiset.prod_add, hr₀_prod]
  have hq0 : q.coeff 0 = (-1) ^ r₁.card * r₁.prod := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_apply, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    have hneg : (r₁.map fun a : L ↦ -a) = (r₁.map fun a : L ↦ (-1 : L) * a) := by
      congr 1
      ext a
      ring
    rw [hneg, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      Multiset.map_id']
  have hq0_ne : q.coeff 0 ≠ 0 := by
    rw [hq0]
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    exact Multiset.prod_ne_zero fun h0 ↦ (Multiset.mem_filter.mp h0).2 rfl
  obtain ⟨hmult_eq, hcoeff_eq⟩ :=
    rootMultiplicity_zero_and_coeff_of_eq_X_pow_mul hp_ne r₀.card hp_fac hq0_ne
  have hsub : Fintype.card n - r₀.card = r₁.card :=
    Nat.sub_eq_of_eq_add (hr_card.symm.trans (add_comm _ _))
  rw [hf_pdet, hmult_eq, hcoeff_eq, hsub, hq0, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
    one_pow, one_mul]

/-- Over an algebraically closed field `K`, `pseudoDet A` equals the product of the nonzero roots
of `A.charpoly`, counted with multiplicity. -/
theorem pseudoDet_eq_prod_filter_roots {K n : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq K] [Fintype n] [DecidableEq n] (A : Matrix n n K) :
    pseudoDet A = (A.charpoly.roots.filter (· ≠ 0)).prod := by
  simpa using map_pseudoDet_eq_prod_filter_roots (RingHom.id K) A

/-- For a Hermitian matrix `A : Matrix n n 𝕜` over `RCLike 𝕜`, `pseudoDet A` equals the product
of the nonzero eigenvalues `hA.eigenvalues i` coerced to `𝕜`. -/
theorem IsHermitian.pseudoDet_eq_prod_eigenvalues {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    pseudoDet A =
      ∏ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i ≠ 0), (hA.eigenvalues i : 𝕜) := by
  classical
  rw [pseudoDet_of_charpoly_eq_prod_X_sub_C (fun i ↦ (hA.eigenvalues i : 𝕜)) hA.charpoly_eq]
  refine Finset.prod_congr (Finset.filter_congr fun i _ ↦ ?_) fun _ _ ↦ rfl
  exact map_ne_zero (algebraMap ℝ 𝕜)

/-- The pseudo-determinant of any real positive-semidefinite matrix is strictly positive. -/
theorem PosSemidef.pseudoDet_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) : 0 < pseudoDet A := by
  rw [IsHermitian.pseudoDet_eq_prod_eigenvalues hA.isHermitian]
  refine Finset.prod_pos fun i hi ↦ ?_
  exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) (Ne.symm (Finset.mem_filter.mp hi).2)

/-- **Spectral quadratic-form inverse identity**: for a real positive-definite matrix
`P : Matrix n n ℝ` and `x : n → ℝ`,
`x ⬝ᵥ (P⁻¹ *ᵥ x) = ∑ j, ((hP.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 x)) j) ^ 2 /
hP.isHermitian.eigenvalues j`. -/
theorem PosDef.dotProduct_inv_mulVec_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) :
    x ⬝ᵥ (P⁻¹ *ᵥ x) =
      ∑ j : n,
        ((hP.isHermitian.eigenvectorBasis.repr (WithLp.toLp 2 x)) j) ^ 2 /
          hP.isHermitian.eigenvalues j := by
  let b := hP.isHermitian.eigenvectorBasis
  let lam : n → ℝ := hP.isHermitian.eigenvalues
  let c : n → ℝ := fun j ↦ b.repr (WithLp.toLp 2 x) j
  let y : EuclideanSpace ℝ n := ∑ j : n, (c j / lam j) • b j
  have hy_mulVec : P *ᵥ y.ofLp = x := by
    have hy_ofLp : y.ofLp = ∑ j : n, (c j / lam j) • (b j : n → ℝ) := by
      dsimp only [y]
      rw [WithLp.ofLp_sum]
      rfl
    rw [hy_ofLp, Matrix.mulVec_sum]
    have hterm : ∀ j : n, P *ᵥ ((c j / lam j) • (b j : n → ℝ)) = c j • (b j : n → ℝ) := by
      intro j
      rw [Matrix.mulVec_smul]
      dsimp only [b, lam]
      rw [hP.isHermitian.mulVec_eigenvectorBasis, smul_smul,
        div_mul_cancel₀ _ (hP.eigenvalues_pos j).ne']
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
    have hsum : (∑ j : n, c j • b j).ofLp = x := by
      rw [b.sum_repr (WithLp.toLp 2 x)]
    rw [WithLp.ofLp_sum] at hsum
    exact hsum
  have hPinv : P⁻¹ *ᵥ x = y.ofLp := by
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
    rw [← hy_mulVec, mulVec_mulVec, Matrix.nonsing_inv_mul P hdet, one_mulVec]
  rw [hPinv]
  have hinner : x ⬝ᵥ y.ofLp = ⟪WithLp.toLp 2 x, y⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [hinner]
  conv_lhs => rw [← b.sum_repr (WithLp.toLp 2 x)]
  rw [b.orthonormal.inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [conj_trivial]
  dsimp only [c, lam]
  ring

end SpectralIdentities

/-! ### 4. Regularized determinant limits -/

section RegularizedLimits

open scoped Topology

/-- For any square matrix `A : Matrix n n 𝕜` over `RCLike 𝕜`,
`ε ^ (-(A.charpoly.rootMultiplicity 0 : ℤ)) * (A + ε • 1).det` tends to `pseudoDet A` as
`ε → 0` along punctured neighborhoods `𝓝[≠] 0`. -/
theorem tendsto_zpow_neg_mul_det_add_smul_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) :
    Filter.Tendsto
      (fun ε : 𝕜 ↦
        ε ^ (-(A.charpoly.rootMultiplicity 0 : ℤ)) * (A + ε • (1 : Matrix n n 𝕜)).det)
      (𝓝[≠] 0) (nhds (pseudoDet A)) := by
  let k : ℕ := A.charpoly.rootMultiplicity 0
  obtain ⟨q, hAq, hq_ndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly
      A.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at hAq hq_ndvd
  have hq0 : q.coeff 0 ≠ 0 := mt Polynomial.X_dvd_iff.mpr hq_ndvd
  obtain ⟨_, hcoeff⟩ :=
    rootMultiplicity_zero_and_coeff_of_eq_X_pow_mul A.charpoly_monic.ne_zero k hAq hq0
  have hk_le : k ≤ Fintype.card n := by
    rw [← Matrix.charpoly_natDegree_eq_dim A]
    have hdvd : Polynomial.X ^ k ∣ A.charpoly := ⟨q, hAq⟩
    simpa [Polynomial.natDegree_X_pow] using
      Polynomial.natDegree_le_of_dvd hdvd A.charpoly_monic.ne_zero
  have hsign : (-1 : 𝕜) ^ Fintype.card n * (-1 : 𝕜) ^ k = (-1 : 𝕜) ^ (Fintype.card n - k) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk_le, pow_add, mul_assoc, ← mul_pow]
    simp
  have hdet_eq :
      ∀ ε : 𝕜,
        (A + ε • (1 : Matrix n n 𝕜)).det =
          (-1 : 𝕜) ^ (Fintype.card n - k) * ε ^ k * q.eval (-ε) := by
    intro ε
    have hmat : Matrix.scalar n (-ε) - A = -(A + ε • (1 : Matrix n n 𝕜)) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
      ring
    have hneg :
        (A + ε • (1 : Matrix n n 𝕜)).det =
          (-1 : 𝕜) ^ Fintype.card n * (-(A + ε • (1 : Matrix n n 𝕜))).det := by
      rw [Matrix.det_neg, ← mul_assoc, ← mul_pow]
      simp
    rw [hneg, ← hmat, ← Matrix.eval_charpoly A (-ε), hAq, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, neg_pow ε k]
    calc (-1 : 𝕜) ^ Fintype.card n * ((-1 : 𝕜) ^ k * ε ^ k * q.eval (-ε))
        = ((-1 : 𝕜) ^ Fintype.card n * (-1 : 𝕜) ^ k) * ε ^ k * q.eval (-ε) := by ring
      _ = (-1 : 𝕜) ^ (Fintype.card n - k) * ε ^ k * q.eval (-ε) := by rw [hsign]
  have hev :
      (fun ε : 𝕜 ↦ ε ^ (-(k : ℤ)) * (A + ε • (1 : Matrix n n 𝕜)).det) =ᶠ[𝓝[≠] 0]
        (fun ε : 𝕜 ↦ (-1 : 𝕜) ^ (Fintype.card n - k) * q.eval (-ε)) := by
    refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
    dsimp only
    have hε0 : ε ≠ 0 := hε
    rw [hdet_eq ε, _root_.zpow_neg ε (k : ℤ), _root_.zpow_natCast ε k]
    calc (ε ^ k)⁻¹ * ((-1 : 𝕜) ^ (Fintype.card n - k) * ε ^ k * q.eval (-ε))
        = (-1 : 𝕜) ^ (Fintype.card n - k) * ((ε ^ k)⁻¹ * ε ^ k) * q.eval (-ε) := by ring
      _ = (-1 : 𝕜) ^ (Fintype.card n - k) * q.eval (-ε) := by
          rw [inv_mul_cancel₀ (pow_ne_zero k hε0), mul_one]
  refine Filter.Tendsto.congr' hev.symm ?_
  have hcont : Continuous (fun ε : 𝕜 ↦ (-1 : 𝕜) ^ (Fintype.card n - k) * q.eval (-ε)) :=
    continuous_const.mul (q.continuous.comp continuous_neg)
  have htend :
      Filter.Tendsto (fun ε : 𝕜 ↦ (-1 : 𝕜) ^ (Fintype.card n - k) * q.eval (-ε)) (𝓝 0)
        (nhds ((-1 : 𝕜) ^ (Fintype.card n - k) * q.eval (-0))) :=
    hcont.tendsto 0
  have hlim :
      (-1 : 𝕜) ^ (Fintype.card n - k) * q.eval (-0) = pseudoDet A := by
    rw [neg_zero, ← Polynomial.coeff_zero_eq_eval_zero, ← hcoeff, pseudoDet_def]
  rw [hlim] at htend
  exact htend.mono_left nhdsWithin_le_nhds

/-- For any Hermitian matrix `A : Matrix n n 𝕜` over `RCLike 𝕜`,
`ε ^ (-((Fintype.card n - A.rank : ℕ) : ℤ)) * (A + ε • 1).det` tends to `pseudoDet A` as
`ε → 0` along punctured neighborhoods `𝓝[≠] 0`. -/
theorem IsHermitian.tendsto_zpow_neg_card_sub_rank_mul_det_add_smul_one {𝕜 n : Type*}
    [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Filter.Tendsto
      (fun ε : 𝕜 ↦
        ε ^ (-((Fintype.card n - A.rank : ℕ) : ℤ)) * (A + ε • (1 : Matrix n n 𝕜)).det)
      (𝓝[≠] 0) (nhds (pseudoDet A)) := by
  have hle : drazinIndex A ≤ 1 :=
    isGroupInvertible_iff_drazinIndex_le_one.mp hA.isGroupInvertible
  rw [← rootMultiplicity_zero_charpoly_eq_card_sub_rank hle]
  exact tendsto_zpow_neg_mul_det_add_smul_one A

end RegularizedLimits

/-! ### 5. Concrete `Fin 2` and `Fin 3` witnesses -/

section ConcreteWitnesses

/-- The singular `2 × 2` orthogonal projection `diag(1, 0)` over `ℚ` has pseudo-determinant `1`.
-/
theorem pseudoDet_fin_two_proj :
    pseudoDet (Matrix.of ![![(1 : ℚ), 0], ![0, 0]]) = 1 := by
  have heq : Matrix.of ![![(1 : ℚ), 0], ![0, 0]] = Matrix.diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [heq, pseudoDet_diagonal, Finset.prod_filter, Fin.prod_univ_two]
  norm_num

/-- The `2 × 2` nilpotent Jordan block `Matrix.of ![![0, 1], ![0, 0]]` over `ℚ` has
pseudo-determinant `1`. -/
theorem pseudoDet_fin_two_nilpotent :
    pseudoDet (Matrix.of ![![(0 : ℚ), 1], ![0, 0]]) = 1 := by
  refine pseudoDet_of_isNilpotent ⟨2, ?_⟩
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The `2 × 2` nilpotent Jordan block `Matrix.of ![![0, 1], ![0, 0]]` over `ℚ` has exact
Drazin index `2`. -/
theorem drazinIndex_fin_two_nilpotent :
    drazinIndex (Matrix.of ![![(0 : ℚ), 1], ![0, 0]]) = 2 := by
  let N : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![0, 1], ![0, 0]]
  have hsq : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : IsDrazinInverseOf N 0 2 := by
    rw [isDrazinInverseOf_iff_pow_succ_mul]
    refine ⟨Commute.zero_right N, by simp, ?_⟩
    rw [show (2 : ℕ) + 1 = 2 + 1 from rfl, pow_succ, sq, hsq, Matrix.zero_mul,
      Matrix.zero_mul]
  refine le_antisymm hd.drazinIndex_le ?_
  by_contra hlt
  exact not_isGroupInvertible_fin_two_nilpotent.1
    (isGroupInvertible_iff_drazinIndex_le_one.mpr (by omega))

/-- The singular `3 × 3` diagonal matrix `diag(-1, -2, 0)` over `ℝ` has pseudo-determinant `2`. -/
theorem pseudoDet_fin_three_diag_singular :
    pseudoDet (Matrix.diagonal ![-1, -2, (0 : ℝ)]) = 2 := by
  rw [pseudoDet_diagonal, Finset.prod_filter, Fin.prod_univ_three]
  norm_num

end ConcreteWitnesses

end PaperLib.Matrix
