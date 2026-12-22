/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Matrices with All Minors Nonzero and Generic Orthogonal Matrices

This module develops the predicate `PaperLib.Matrix.HasAllMinorsNeZero` characterizing matrices
whose square minors of every order have nonzero determinant, rational polynomial parametrizations of
Givens rotations (`PaperLib.Matrix.givensPoly`) and their normalization in `Matrix.orthogonalGroup`
(`PaperLib.Matrix.givensOrthogonal`), signed permutation matrices (`PaperLib.Matrix.signedSwapMat`,
`PaperLib.Matrix.IsSignedPermutationFor`), and the existence of orthogonal matrices with all minors
nonzero over any infinite field of characteristic distinct from `2` (and in particular over any
`CharZero` field on arbitrary finite index types), proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.Matrix.HasAllMinorsNeZero`: predicate stating that every `k × k` submatrix indexed by
  embeddings `Fin k ↪ m` and `Fin k ↪ n` has nonzero determinant.
* `PaperLib.Matrix.givensPoly`: denominator-cleared rational Givens rotation polynomial matrix.
* `PaperLib.Matrix.givensOrthogonal`: orthogonal Givens rotation in `Matrix.orthogonalGroup` when
  `1 + t ^ 2 ≠ 0`.
* `PaperLib.Matrix.signedSwapMat`, `PaperLib.Matrix.IsSignedPermutationFor`: signed transposition
  matrices and signed permutation matrices realizing a permutation `σ : Equiv.Perm m`.

## Main results

* `PaperLib.Matrix.hasAllMinorsNeZero_iff_orderEmbOfFin`,
  `PaperLib.Matrix.HasAllMinorsNeZero.submatrix_embedding`,
  `PaperLib.Matrix.hasAllMinorsNeZero_submatrix_equiv_iff`,
  `PaperLib.Matrix.hasAllMinorsNeZero_transpose_iff`, `PaperLib.Matrix.HasAllMinorsNeZero.smul`:
  ordered minor characterization and invariance under submatrices, equivalences, transpose, and
  nonzero scalar multiplication.
* `PaperLib.Matrix.givensPoly_mul_transpose_of_ne`,
  `PaperLib.Matrix.givensPoly_eq_smul_givensOrthogonal`, `PaperLib.Matrix.givensPoly_one`:
  orthogonality identity, normalized Givens correspondence, and specialization at `t = 1`.
* `PaperLib.Matrix.IsSignedPermutationFor.mul`,
  `PaperLib.Matrix.IsSignedPermutationFor.isUnit_det_submatrix`,
  `PaperLib.Matrix.exists_isSwap_list_prod_eq_length_le`: multiplicative closure of signed
  permutation matrices, unitness of matched minor determinants, and bounded transposition
  factorization.
* `PaperLib.Matrix.exists_orthogonalGroup_hasAllMinorsNeZero_of_two_ne_zero`,
  `PaperLib.Matrix.exists_orthogonalGroup_hasAllMinorsNeZero`,
  `PaperLib.Matrix.exists_orthogonalGroup_hasAllMinorsNeZero_of_fintype`: existence of orthogonal
  matrices with all minors nonzero over infinite fields with `2 ≠ 0` and characteristic-zero
  fields.
* `PaperLib.Matrix.not_hasAllMinorsNeZero_one_finTwo`: counterexample showing that the `2 × 2`
  identity matrix over `ℚ` does not have all minors nonzero.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, doi:10.1017/cbo9781139020411.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, ISBN 978-1-4214-0794-4, doi:10.56021/9781421407944.
* S. M. Fallat and C. R. Johnson, *Totally Nonnegative Matrices*, Princeton University Press, 2011,
  ISBN 978-0-691-12157-4, doi:10.23943/princeton/9780691121574.001.0001.
* Denys Bulavka, Martin Tancer, Mykhaylo Tyomkyn, *Weak Saturation of Multipartite Hypergraphs*,
  arXiv:2109.03703 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Matrices with all minors nonzero -/

section HasAllMinorsNeZero

/-- A matrix `A : Matrix m n R` over a commutative ring `R` has all minors nonzero if every
square submatrix `A.submatrix row col` indexed by embeddings `row : Fin k ↪ m` and
`col : Fin k ↪ n` has nonzero determinant. -/
@[expose] def HasAllMinorsNeZero {m n R : Type*} [CommRing R] (A : Matrix m n R) : Prop :=
  ∀ {k : ℕ} (row : Fin k ↪ m) (col : Fin k ↪ n), (A.submatrix row col).det ≠ 0

/-- Characterization of `PaperLib.Matrix.HasAllMinorsNeZero` in terms of square submatrix
determinants. -/
theorem hasAllMinorsNeZero_iff {m n R : Type*} [CommRing R] {A : Matrix m n R} :
    HasAllMinorsNeZero A ↔
      ∀ {k : ℕ} (row : Fin k ↪ m) (col : Fin k ↪ n), (A.submatrix row col).det ≠ 0 :=
  Iff.rfl

/-- If `A` has all minors nonzero, then `(A.submatrix row col).det ≠ 0` for any embeddings
`row : Fin k ↪ m` and `col : Fin k ↪ n`. -/
theorem HasAllMinorsNeZero.det_submatrix_ne_zero {m n R : Type*} [CommRing R]
    {A : Matrix m n R} (hA : HasAllMinorsNeZero A) {k : ℕ} (row : Fin k ↪ m)
    (col : Fin k ↪ n) : (A.submatrix row col).det ≠ 0 :=
  hA row col

/-- If `A` has all minors nonzero and `m, n` are linearly ordered, then every minor indexed in
increasing order by equal-cardinality finite subsets `S : Finset m` and `T : Finset n` has
nonzero determinant. -/
theorem HasAllMinorsNeZero.det_submatrix_orderEmbOfFin_ne_zero {m n R : Type*} [CommRing R]
    [LinearOrder m] [LinearOrder n] {A : Matrix m n R} (hA : HasAllMinorsNeZero A)
    {S : Finset m} {T : Finset n} (hST : S.card = T.card) :
    (A.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm)).det ≠ 0 :=
  hA (S.orderEmbOfFin rfl).toEmbedding (T.orderEmbOfFin hST.symm).toEmbedding

private lemma isUnit_perm_sign_cast {k R : Type*} [Fintype k] [DecidableEq k] [CommRing R]
    (σ : Equiv.Perm k) : IsUnit ((Equiv.Perm.sign σ : ℤ) : R) := by
  simpa using (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom R)

private lemma det_submatrix_equiv_ne_zero_iff {k l R : Type*} [CommRing R]
    [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    (M : Matrix l l R) (e₁ e₂ : k ≃ l) :
    (M.submatrix e₁ e₂).det ≠ 0 ↔ M.det ≠ 0 := by
  have hee : e₂ = e₁.trans (e₁.symm.trans e₂) := by ext x; simp
  have hdet : (M.submatrix e₁ e₂).det =
      ((Equiv.Perm.sign (e₁.symm.trans e₂) : ℤ) : R) * M.det := by
    conv_lhs => rw [hee]
    change ((M.submatrix id (e₁.symm.trans e₂)).submatrix e₁ e₁).det = _
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  rw [hdet, ne_eq, (isUnit_perm_sign_cast (R := R) (e₁.symm.trans e₂)).mul_right_eq_zero,
    ← ne_eq]

/-- Over linearly ordered index types `m` and `n`, `HasAllMinorsNeZero A` holds if and only if
every minor indexed in increasing order by equal-cardinality finite subsets `S : Finset m` and
`T : Finset n` has nonzero determinant. -/
theorem hasAllMinorsNeZero_iff_orderEmbOfFin {m n R : Type*} [CommRing R]
    [LinearOrder m] [LinearOrder n] {A : Matrix m n R} :
    HasAllMinorsNeZero A ↔
      ∀ (S : Finset m) (T : Finset n) (hST : S.card = T.card),
        (A.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm)).det ≠ 0 := by
  refine ⟨fun hA S T hST ↦ hA.det_submatrix_orderEmbOfFin_ne_zero hST, fun h k row col ↦ ?_⟩
  classical
  let S : Finset m := Finset.univ.map row
  let T : Finset n := Finset.univ.map col
  have hS : S.card = k := by simp [S]
  have hT : T.card = k := by simp [T]
  have hST : S.card = T.card := hS.trans hT.symm
  have fRow : Function.Bijective (fun i : Fin k ↦
      (⟨row i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ : S)) :=
    ⟨fun i j hij ↦ row.injective (congrArg Subtype.val hij), fun ⟨x, hx⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact ⟨i, rfl⟩⟩
  have fCol : Function.Bijective (fun j : Fin k ↦
      (⟨col j, Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩ : T)) :=
    ⟨fun i j hij ↦ col.injective (congrArg Subtype.val hij), fun ⟨y, hy⟩ ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy; exact ⟨j, rfl⟩⟩
  let eRow : Fin k ≃ Fin S.card :=
    (Equiv.ofBijective _ fRow).trans (S.orderIsoOfFin rfl).symm.toEquiv
  let eCol : Fin k ≃ Fin S.card :=
    (Equiv.ofBijective _ fCol).trans (T.orderIsoOfFin hST.symm).symm.toEquiv
  have hsub : A.submatrix row col =
      (A.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm)).submatrix eRow eCol := by
    ext i j
    simp [eRow, eCol, ← Finset.coe_orderIsoOfFin_apply]
  rw [hsub, det_submatrix_equiv_ne_zero_iff]
  exact h S T hST

/-- `PaperLib.Matrix.HasAllMinorsNeZero` is preserved by precomposition with row and column
embeddings. -/
theorem HasAllMinorsNeZero.submatrix_embedding {m n m' n' R : Type*} [CommRing R]
    {A : Matrix m n R} (hA : HasAllMinorsNeZero A) (e₁ : m' ↪ m) (e₂ : n' ↪ n) :
    HasAllMinorsNeZero (A.submatrix e₁ e₂) := by
  intro k row col
  rw [Matrix.submatrix_submatrix]
  exact hA (row.trans e₁) (col.trans e₂)

/-- `PaperLib.Matrix.HasAllMinorsNeZero` is preserved by row and column equivalences. -/
theorem HasAllMinorsNeZero.submatrix_equiv {m n m' n' R : Type*} [CommRing R]
    {A : Matrix m n R} (hA : HasAllMinorsNeZero A) (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    HasAllMinorsNeZero (A.submatrix e₁ e₂) :=
  hA.submatrix_embedding e₁.toEmbedding e₂.toEmbedding

/-- Reindexing rows and columns by equivalences preserves `PaperLib.Matrix.HasAllMinorsNeZero`. -/
@[simp]
theorem hasAllMinorsNeZero_submatrix_equiv_iff {m n m' n' R : Type*} [CommRing R]
    {A : Matrix m n R} (e₁ : m' ≃ m) (e₂ : n' ≃ n) :
    HasAllMinorsNeZero (A.submatrix e₁ e₂) ↔ HasAllMinorsNeZero A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix_equiv e₁ e₂⟩
  intro k row col
  have h' : HasAllMinorsNeZero ((A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm) :=
    h.submatrix_equiv e₁.symm e₂.symm
  simpa [Matrix.submatrix_submatrix] using h'.det_submatrix_ne_zero row col

/-- Transposing a matrix preserves `PaperLib.Matrix.HasAllMinorsNeZero`. -/
theorem HasAllMinorsNeZero.transpose {m n R : Type*} [CommRing R]
    {A : Matrix m n R} (hA : HasAllMinorsNeZero A) : HasAllMinorsNeZero Aᵀ := by
  intro k row col
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
  exact hA.det_submatrix_ne_zero col row

/-- A matrix has all minors nonzero if and only if its transpose does. -/
@[simp]
theorem hasAllMinorsNeZero_transpose_iff {m n R : Type*} [CommRing R] {A : Matrix m n R} :
    HasAllMinorsNeZero Aᵀ ↔ HasAllMinorsNeZero A := by
  refine ⟨fun h ↦ ?_, HasAllMinorsNeZero.transpose⟩
  intro k row col
  have h' : HasAllMinorsNeZero Aᵀᵀ := h.transpose
  simpa using h'.det_submatrix_ne_zero row col

/-- Scaling a matrix by a nonzero scalar in an integral domain preserves
`PaperLib.Matrix.HasAllMinorsNeZero`. -/
theorem HasAllMinorsNeZero.smul {m n R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix m n R} (hA : HasAllMinorsNeZero A) {c : R} (hc : c ≠ 0) :
    HasAllMinorsNeZero (c • A) := by
  intro k row col
  have hsm : (c • A).submatrix row col = c • A.submatrix row col := rfl
  rw [hsm, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero k hc) (hA.det_submatrix_ne_zero row col)

end HasAllMinorsNeZero

/-! ### 2. Rational Givens polynomials, orthogonal Givens rotations, and signed permutations -/

section GivensAndSignedPerms

/-- Rational Givens rotation polynomial matrix on `Fin n` clearing the denominator `1 + t ^ 2`.
When `i = j`, it equals `1`; when `i ≠ j`, it has `1 - t ^ 2` at `(i, i)` and `(j, j)`,
`-2 * t` at `(i, j)`, `2 * t` at `(j, i)`, `1 + t ^ 2` on the remaining diagonal, and `0`
elsewhere. -/
@[expose] def givensPoly {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) (t : R) :
    Matrix (Fin n) (Fin n) R :=
  if i = j then 1
  else Matrix.of fun a b ↦
    if a = i ∧ b = i then 1 - t ^ 2
    else if a = j ∧ b = j then 1 - t ^ 2
    else if a = i ∧ b = j then -(2 * t)
    else if a = j ∧ b = i then 2 * t
    else if a = b then 1 + t ^ 2
    else 0

/-- When `i = j`, `PaperLib.Matrix.givensPoly i i t` is the identity matrix. -/
@[simp]
theorem givensPoly_self {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) (t : R) :
    givensPoly i i t = 1 := by
  simp [givensPoly]

/-- Entrywise evaluation of `PaperLib.Matrix.givensPoly` when `i ≠ j`. -/
theorem givensPoly_apply {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j)
    (t : R) (a b : Fin n) :
    givensPoly i j t a b =
      if a = i ∧ b = i then 1 - t ^ 2
      else if a = j ∧ b = j then 1 - t ^ 2
      else if a = i ∧ b = j then -(2 * t)
      else if a = j ∧ b = i then 2 * t
      else if a = b then 1 + t ^ 2
      else 0 := by
  simp [givensPoly, hij]

/-- Evaluating `PaperLib.Matrix.givensPoly` at `t = 0` gives the identity matrix. -/
@[simp]
theorem givensPoly_zero {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    givensPoly i j (0 : R) = 1 := by
  by_cases hij : i = j
  · subst hij; exact givensPoly_self i 0
  · apply Matrix.ext
    intro a b
    rw [givensPoly_apply hij, Matrix.one_apply]
    split_ifs <;> grind

/-- `PaperLib.Matrix.givensPoly` commutes with entrywise application of any ring
homomorphism. -/
theorem givensPoly_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (i j : Fin n) (t : R) :
    (givensPoly i j t).map f = givensPoly i j (f t) := by
  by_cases hij : i = j
  · subst hij; simp
  · apply Matrix.ext
    intro a b
    simp only [Matrix.map_apply, givensPoly_apply hij]
    split_ifs <;> simp [map_ofNat]

/-- For `i ≠ j`, `givensPoly i j t * (givensPoly i j t)ᵀ = (1 + t ^ 2) ^ 2 • 1`. -/
theorem givensPoly_mul_transpose_of_ne {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n}
    (hij : i ≠ j) (t : R) :
    givensPoly i j t * (givensPoly i j t)ᵀ = (1 + t ^ 2) ^ 2 • (1 : Matrix (Fin n) (Fin n) R) := by
  apply Matrix.ext
  intro a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  simp_rw [Matrix.transpose_apply]
  by_cases hai : a = i
  · subst hai
    rw [Finset.sum_eq_add a j hij (fun c _ ⟨hca, hcj⟩ ↦ by
        simp [givensPoly_apply hij, hca, hca.symm, hcj])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    by_cases hba : b = a
    · subst hba; simp [givensPoly_apply hij, hij, hij.symm]; ring
    · by_cases hbj : b = j
      · subst hbj; simp [givensPoly_apply hij, hij, hij.symm]; ring
      · simp [givensPoly_apply hij, hij, hij.symm, hba, hbj, Ne.symm hba]
  · by_cases haj : a = j
    · subst haj
      rw [Finset.sum_eq_add i a hij (fun c _ ⟨hci, hca⟩ ↦ by
          simp [givensPoly_apply hij, hci, hca, hca.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
      by_cases hbi : b = i
      · subst hbi; simp [givensPoly_apply hij, hij, hij.symm]; ring
      · by_cases hba : b = a
        · subst hba; simp [givensPoly_apply hij, hij, hij.symm]; ring
        · simp [givensPoly_apply hij, hij, hij.symm, hbi, hba, Ne.symm hba]
    · have hsum : (∑ c : Fin n, givensPoly i j t a c * givensPoly i j t b c) =
          givensPoly i j t a a * givensPoly i j t b a := by
        refine Finset.sum_eq_single a (fun c _ hca ↦ ?_) (fun h ↦ absurd (Finset.mem_univ a) h)
        rw [givensPoly_apply hij]
        simp [hai, haj, hca.symm]
      rw [hsum]
      by_cases hab : a = b
      · subst hab; simp [givensPoly_apply hij, hai, haj]; ring
      · simp [givensPoly_apply hij, hai, haj, hab, Ne.symm hab]

/-- The orthogonal Givens rotation matrix associated to `(i, j)` and `t : K` over a field `K`
satisfying `1 + t ^ 2 ≠ 0`: it is `1` when `i = j` and `(1 + t ^ 2)⁻¹ • givensPoly i j t`
otherwise. -/
@[expose] def givensOrthogonal {n : ℕ} {K : Type*} [Field K] (i j : Fin n) (t : K)
    (ht : 1 + t ^ 2 ≠ 0) : Matrix.orthogonalGroup (Fin n) K :=
  if hij : i = j then 1
  else
    ⟨(1 + t ^ 2)⁻¹ • givensPoly i j t, by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_smul, smul_mul_smul_comm,
        givensPoly_mul_transpose_of_ne hij, smul_smul]
      have hsc : (1 + t ^ 2)⁻¹ * (1 + t ^ 2)⁻¹ * (1 + t ^ 2) ^ 2 = 1 := by
        field_simp [ht]
      rw [hsc, one_smul]⟩

/-- Underlying matrix of `PaperLib.Matrix.givensOrthogonal`. -/
theorem givensOrthogonal_coe {n : ℕ} {K : Type*} [Field K] (i j : Fin n) (t : K)
    (ht : 1 + t ^ 2 ≠ 0) :
    (givensOrthogonal i j t ht : Matrix (Fin n) (Fin n) K) =
      if i = j then 1 else (1 + t ^ 2)⁻¹ • givensPoly i j t := by
  by_cases hij : i = j <;> simp [givensOrthogonal, hij]

/-- Recovery of `PaperLib.Matrix.givensPoly i j t` from `PaperLib.Matrix.givensOrthogonal i j t ht`
over a field. -/
theorem givensPoly_eq_smul_givensOrthogonal {n : ℕ} {K : Type*} [Field K] (i j : Fin n) (t : K)
    (ht : 1 + t ^ 2 ≠ 0) :
    givensPoly i j t =
      (if i = j then 1 else 1 + t ^ 2) •
        (givensOrthogonal i j t ht : Matrix (Fin n) (Fin n) K) := by
  by_cases hij : i = j
  · simp [givensPoly_self, givensOrthogonal_coe, hij]
  · simp [givensOrthogonal_coe, hij, smul_smul, mul_inv_cancel₀ ht]

/-- Signed transposition matrix on `Fin n`: equals `1` if `i = j`, and otherwise swaps coordinates
`i` and `j` with entry `-1` at `(i, j)`, `1` at `(j, i)`, and `1` on the remaining diagonal. -/
@[expose] def signedSwapMat {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b ↦
    if a = Equiv.swap i j b then (if i ≠ j ∧ b = j then -1 else 1) else 0

/-- Entrywise evaluation of `PaperLib.Matrix.signedSwapMat`. -/
theorem signedSwapMat_apply {n : ℕ} {R : Type*} [CommRing R] (i j a b : Fin n) :
    signedSwapMat (R := R) i j a b =
      if a = Equiv.swap i j b then (if i ≠ j ∧ b = j then -1 else 1) else 0 := rfl

/-- When `i = j`, `PaperLib.Matrix.signedSwapMat i i` is the identity matrix. -/
@[simp]
theorem signedSwapMat_self {n : ℕ} {R : Type*} [CommRing R] (i : Fin n) :
    signedSwapMat (R := R) i i = 1 := by
  apply Matrix.ext
  intro a b
  simp [signedSwapMat_apply, Matrix.one_apply]

/-- For `i ≠ j`, evaluating `PaperLib.Matrix.givensPoly i j` at `t = 1` gives
`2 • signedSwapMat i j`. -/
theorem givensPoly_one {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) :
    givensPoly i j (1 : R) = (2 : R) • signedSwapMat i j := by
  apply Matrix.ext
  intro a b
  rw [givensPoly_apply hij, Matrix.smul_apply, signedSwapMat_apply, smul_eq_mul,
    Equiv.swap_apply_def]
  split_ifs <;> simp_all; ring

/-- `M : Matrix m m R` is a signed permutation matrix realizing `σ : Equiv.Perm m` if there is a
sign assignment `s : m → R` with `∀ b, s b = 1 ∨ s b = -1` such that
`M a b = if a = σ b then s b else 0` for all `a, b : m`. -/
@[expose] def IsSignedPermutationFor {m R : Type*} [DecidableEq m] [CommRing R] (σ : Equiv.Perm m)
    (M : Matrix m m R) : Prop :=
  ∃ s : m → R, (∀ b, s b = 1 ∨ s b = -1) ∧ ∀ a b, M a b = if a = σ b then s b else 0

/-- Characterization of `PaperLib.Matrix.IsSignedPermutationFor`. -/
theorem isSignedPermutationFor_iff {m R : Type*} [DecidableEq m] [CommRing R] {σ : Equiv.Perm m}
    {M : Matrix m m R} :
    IsSignedPermutationFor σ M ↔
      ∃ s : m → R, (∀ b, s b = 1 ∨ s b = -1) ∧ ∀ a b, M a b = if a = σ b then s b else 0 :=
  Iff.rfl

/-- The identity matrix is a signed permutation matrix for `1 : Equiv.Perm m`. -/
theorem isSignedPermutationFor_one {m R : Type*} [DecidableEq m] [CommRing R] :
    IsSignedPermutationFor (1 : Equiv.Perm m) (1 : Matrix m m R) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun a b ↦ ?_⟩
  by_cases hab : a = b <;> simp [Matrix.one_apply, hab]

/-- `PaperLib.Matrix.signedSwapMat i j` is a signed permutation matrix realizing
`Equiv.swap i j`. -/
theorem isSignedPermutationFor_signedSwapMat {n : ℕ} {R : Type*} [CommRing R] (i j : Fin n) :
    IsSignedPermutationFor (Equiv.swap i j) (signedSwapMat (R := R) i j) :=
  ⟨fun b ↦ if i ≠ j ∧ b = j then -1 else 1,
    fun b ↦ by by_cases h : i ≠ j ∧ b = j <;> simp [h],
    fun a b ↦ signedSwapMat_apply i j a b⟩

/-- Signed permutation matrices are closed under multiplication, multiplying their underlying
permutations. -/
theorem IsSignedPermutationFor.mul {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {σ τ : Equiv.Perm m} {M N : Matrix m m R}
    (hM : IsSignedPermutationFor σ M) (hN : IsSignedPermutationFor τ N) :
    IsSignedPermutationFor (σ * τ) (M * N) := by
  obtain ⟨s, hs, hMs⟩ := hM
  obtain ⟨t, ht, hNt⟩ := hN
  refine ⟨fun b ↦ s (τ b) * t b, fun b ↦ ?_, fun a b ↦ ?_⟩
  · rcases hs (τ b) with hs' | hs' <;> rcases ht b with ht' | ht' <;> simp [hs', ht']
  · rw [Matrix.mul_apply, Fintype.sum_eq_single (τ b)]
    · rw [hMs a (τ b), hNt (τ b) b, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
        Equiv.Perm.mul_apply]
      split_ifs <;> simp
    · intro c hc
      rw [hNt c b, ite_eq_right_iff.mpr (fun h ↦ (hc h).elim), mul_zero]

/-- Any submatrix `M.submatrix row col` of a signed permutation matrix realizing `σ` whose row
indices capture the `σ`-images of its column indices has unit determinant. -/
theorem IsSignedPermutationFor.isUnit_det_submatrix {m R : Type*} [DecidableEq m] [CommRing R]
    {σ : Equiv.Perm m} {M : Matrix m m R} (hM : IsSignedPermutationFor σ M)
    {k : ℕ} (row col : Fin k ↪ m) (hmatch : ∀ c : Fin k, σ (col c) ∈ Set.range row) :
    IsUnit (M.submatrix row col).det := by
  classical
  obtain ⟨s, hs, hMs⟩ := hM
  -- Step 1: Match each column index to its unique target row index via a permutation `τ`.
  let f : Fin k → Fin k := fun c ↦ (hmatch c).choose
  have hf : ∀ c, row (f c) = σ (col c) := fun c ↦ (hmatch c).choose_spec
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦
    col.injective (σ.injective (by rw [← hf c₁, ← hf c₂, h]))
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hτ : ∀ c, row (τ c) = σ (col c) := hf
  -- Step 2: Reindex rows by `τ` to diagonalize the submatrix.
  have hdiag : (M.submatrix row col).submatrix τ id =
      Matrix.diagonal (fun c ↦ s (col c)) := by
    apply Matrix.ext
    intro r c
    by_cases hrc : r = c
    · subst hrc
      simp only [Matrix.submatrix_apply, id_eq, hMs, hτ, ↓reduceIte, Matrix.diagonal_apply]
    · have hne : row (τ r) ≠ σ (col c) := by
        rw [← hτ c]
        exact fun h ↦ hrc (τ.injective (row.injective h))
      simp only [Matrix.submatrix_apply, id_eq, hMs, hne, ↓reduceIte, Matrix.diagonal_apply, hrc]
  have hdet : ((Equiv.Perm.sign τ : ℤ) : R) * (M.submatrix row col).det =
      ∏ c : Fin k, s (col c) := by
    rw [← Matrix.det_permute τ (M.submatrix row col), hdiag, Matrix.det_diagonal]
  -- Step 3: Multiply by `sign τ` (whose square is `1`) and conclude both factors are units.
  have hinv : ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← sq, ← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one,
      Int.cast_one]
  have hdet_eq : (M.submatrix row col).det =
      ((Equiv.Perm.sign τ : ℤ) : R) * ∏ c : Fin k, s (col c) := by
    have hmul := congrArg (((Equiv.Perm.sign τ : ℤ) : R) * ·) hdet
    rwa [← mul_assoc, hinv, one_mul] at hmul
  rw [hdet_eq]
  have hu_prod : IsUnit (∏ c : Fin k, s (col c)) := by
    refine Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one fun c _ ↦ ?_
    rcases hs (col c) with hc | hc
    · rw [hc]; exact isUnit_one
    · rw [hc]; exact isUnit_one.neg
  exact (isUnit_perm_sign_cast τ).mul hu_prod

/-- Every permutation `σ : Equiv.Perm (Fin n)` factors as the product of a list `L` of at most
`n` transpositions. -/
theorem exists_isSwap_list_prod_eq_length_le {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ L : List (Equiv.Perm (Fin n)), (∀ g ∈ L, g.IsSwap) ∧ L.prod = σ ∧ L.length ≤ n := by
  obtain ⟨L, hL, hprod, hlen⟩ :=
    Equiv.Perm.exists_isSwap_list_prod_eq_and_orbitCount_add_length_eq_card σ
  refine ⟨L, hL, hprod, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hlen
  omega

end GivensAndSignedPerms

/-! ### 3. Generic orthogonal matrices with all minors nonzero -/

section PolynomialExistence

private noncomputable def givensStepPoly (K : Type*) [CommRing K] {n : ℕ} (k : Fin n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n × Fin n) K) :=
  ((List.finRange n).map fun i ↦
    ((List.finRange n).map fun j ↦ givensPoly i j (MvPolynomial.X (k, i, j))).prod).prod

private noncomputable def givensProdPoly (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n × Fin n) K) :=
  ((List.finRange n).map (givensStepPoly K)).prod

private lemma mapMatrix_list_prod {m R S : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [CommRing S] (f : R →+* S) (l : List (Matrix m m R)) :
    l.prod.map f = (l.map (·.map f)).prod := by
  change f.mapMatrix l.prod = (l.map f.mapMatrix).prod
  exact map_list_prod f.mapMatrix l

private lemma list_prod_map_givensPoly_eval (K : Type*) [CommRing K] {n : ℕ}
    (x : Fin n × Fin n × Fin n → K) (k : Fin n) :
    (givensStepPoly K k).map (MvPolynomial.eval x) =
      ((List.finRange n).map fun i ↦
        ((List.finRange n).map fun j ↦ givensPoly i j (x (k, i, j))).prod).prod := by
  rw [givensStepPoly, mapMatrix_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  rw [Function.comp_apply, mapMatrix_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  rw [Function.comp_apply, givensPoly_map, MvPolynomial.eval_X]

private lemma list_prod_map_givensProdPoly_eval (K : Type*) [CommRing K] {n : ℕ}
    (x : Fin n × Fin n × Fin n → K) :
    (givensProdPoly K n).map (MvPolynomial.eval x) =
      ((List.finRange n).map fun k ↦ (givensStepPoly K k).map (MvPolynomial.eval x)).prod := by
  rw [givensProdPoly, mapMatrix_list_prod, List.map_map]
  rfl

private lemma list_prod_smul_orthogonal {n : ℕ} {K : Type*} [Field K] {β : Type*}
    (l : List β) (g : β → Matrix (Fin n) (Fin n) K)
    (hg : ∀ b ∈ l, ∃ (c : K) (u : Matrix.orthogonalGroup (Fin n) K),
      c ≠ 0 ∧ g b = c • (u : Matrix (Fin n) (Fin n) K)) :
    ∃ (c : K) (u : Matrix.orthogonalGroup (Fin n) K),
      c ≠ 0 ∧ (l.map g).prod = c • (u : Matrix (Fin n) (Fin n) K) := by
  induction l with
  | nil => exact ⟨1, 1, one_ne_zero, by simp⟩
  | cons b bs ih =>
    obtain ⟨c₁, u₁, hc₁, hb⟩ := hg b (by simp)
    obtain ⟨c₂, u₂, hc₂, hbs⟩ := ih fun y hy ↦ hg y (by simp [hy])
    refine ⟨c₁ * c₂, u₁ * u₂, mul_ne_zero hc₁ hc₂, ?_⟩
    rw [List.map_cons, List.prod_cons, hb, hbs, smul_mul_smul_comm]
    rfl

private lemma exists_orthogonal_eval_givensProdPoly {n : ℕ} {K : Type*} [Field K]
    (x : Fin n × Fin n × Fin n → K) (hx : ∀ a, 1 + x a ^ 2 ≠ 0) :
    ∃ (c : K) (U : Matrix.orthogonalGroup (Fin n) K),
      c ≠ 0 ∧ (givensProdPoly K n).map (MvPolynomial.eval x) =
        c • (U : Matrix (Fin n) (Fin n) K) := by
  rw [list_prod_map_givensProdPoly_eval]
  refine list_prod_smul_orthogonal (List.finRange n) _ fun k _ ↦ ?_
  rw [list_prod_map_givensPoly_eval]
  refine list_prod_smul_orthogonal (List.finRange n) _ fun i _ ↦ ?_
  refine list_prod_smul_orthogonal (List.finRange n) _ fun j _ ↦ ?_
  exact ⟨if i = j then 1 else 1 + x (k, i, j) ^ 2,
    givensOrthogonal i j (x (k, i, j)) (hx (k, i, j)),
    by split_ifs; exacts [one_ne_zero, hx _],
    givensPoly_eq_smul_givensOrthogonal i j (x (k, i, j)) (hx (k, i, j))⟩

private lemma list_prod_map_eq_single {M : Type*} [Monoid M] {β : Type*}
    {l : List β} (hl : l.Nodup) {b₀ : β} (hb₀ : b₀ ∈ l) (f : β → M)
    (hf : ∀ b ∈ l, b ≠ b₀ → f b = 1) : (l.map f).prod = f b₀ := by
  induction l with
  | nil => cases hb₀
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    by_cases hxb : x = b₀
    · subst hxb
      rw [List.prod_eq_one (by
        intro y hy
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        exact hf b (by simp [hb]) (fun h ↦ hl.1 (h ▸ hb))), mul_one]
    · have hb_xs : b₀ ∈ xs := (List.mem_cons.mp hb₀).resolve_left (Ne.symm hxb)
      rw [hf x (by simp) hxb, one_mul, ih hl.2 hb_xs fun y hy ↦ hf y (by simp [hy])]

private lemma list_prod_finRange_prefix {M : Type*} [Monoid M] (n : ℕ) (L : List M)
    (hL : L.length ≤ n) :
    ((List.finRange n).map fun k : Fin n ↦
      if h : (k : ℕ) < L.length then L[k] else 1).prod = L.prod := by
  induction n generalizing L with
  | zero =>
    have hnil : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hL)
    subst hnil; simp
  | succ n ih =>
    cases L with
    | nil =>
      refine List.prod_eq_one fun y hy ↦ ?_
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy
      simp
    | cons g gs =>
      rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
      have h0 : (if h : ((0 : Fin (n + 1)) : ℕ) < (g :: gs).length then
          (g :: gs)[(0 : Fin (n + 1))] else 1) = g := by simp
      have htail : ((fun k : Fin (n + 1) ↦
          if h : (k : ℕ) < (g :: gs).length then (g :: gs)[k] else 1) ∘ Fin.succ) =
          fun k : Fin n ↦ if h : (k : ℕ) < gs.length then gs[k] else 1 := by
        funext k; simp
      rw [h0, htail, ih gs (Nat.succ_le_succ_iff.mp hL), List.prod_cons]

private lemma list_prod_smul_signedPerm {n : ℕ} {K : Type*} [Field K] {β : Type*}
    (l : List β) (g : β → Matrix (Fin n) (Fin n) K) (p : β → Equiv.Perm (Fin n))
    (c : β → K) (M : β → Matrix (Fin n) (Fin n) K)
    (hc : ∀ b ∈ l, c b ≠ 0) (hM : ∀ b ∈ l, IsSignedPermutationFor (p b) (M b))
    (hg : ∀ b ∈ l, g b = c b • M b) :
    ∃ (C : K) (P : Matrix (Fin n) (Fin n) K),
      C ≠ 0 ∧ IsSignedPermutationFor (l.map p).prod P ∧ (l.map g).prod = C • P := by
  induction l with
  | nil => exact ⟨1, 1, one_ne_zero, isSignedPermutationFor_one, by simp⟩
  | cons b bs ih =>
    obtain ⟨C', P', hC', hP', hprod⟩ := ih
      (fun y hy ↦ hc y (by simp [hy])) (fun y hy ↦ hM y (by simp [hy]))
      (fun y hy ↦ hg y (by simp [hy]))
    refine ⟨c b * C', M b * P', mul_ne_zero (hc b (by simp)) hC',
      (hM b (by simp)).mul hP', ?_⟩
    rw [List.map_cons, List.prod_cons, hg b (by simp), hprod, smul_mul_smul_comm]

private lemma exists_perm_image_eq_of_card_eq {n : ℕ}
    {S T : Finset (Fin n)} (hST : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), T.image σ = S := by
  let e₁ : T ≃ S := Finset.equivOfCardEq hST.symm
  let e₂ : (Tᶜ : Finset (Fin n)) ≃ (Sᶜ : Finset (Fin n)) :=
    Finset.equivOfCardEq (by simp [Finset.card_compl, hST])
  let eTc : ↥(Tᶜ : Finset (Fin n)) ≃ {x : Fin n // ¬ x ∈ T} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl
  let eSc : ↥(Sᶜ : Finset (Fin n)) ≃ {x : Fin n // ¬ x ∈ S} :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl
  let eT : ↥T ⊕ ↥(Tᶜ : Finset (Fin n)) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl ↥T) eTc).trans (Equiv.sumCompl (· ∈ T))
  let eS : ↥S ⊕ ↥(Sᶜ : Finset (Fin n)) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl ↥S) eSc).trans (Equiv.sumCompl (· ∈ S))
  let σ : Equiv.Perm (Fin n) := eT.symm.trans ((Equiv.sumCongr e₁ e₂).trans eS)
  have hσ_mem : ∀ x (hx : x ∈ T), σ x = (e₁ ⟨x, hx⟩ : Fin n) := fun x hx ↦ by
    have hinv : eT.symm x = Sum.inl ⟨x, hx⟩ := eT.symm_apply_eq.mpr rfl
    simp [σ, hinv, eS]
  refine ⟨σ, Finset.ext fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hσ_mem x hx]
    exact (e₁ ⟨x, hx⟩).property
  · refine Finset.mem_image.mpr ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, ?_⟩
    rw [hσ_mem _ (e₁.symm ⟨y, hy⟩).property]
    simp

private lemma exists_eval_givensProdPoly_eq_smul_signedPerm {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (σ : Equiv.Perm (Fin n)) :
    ∃ (x : Fin n × Fin n × Fin n → K) (C : K) (M : Matrix (Fin n) (Fin n) K),
      C ≠ 0 ∧ IsSignedPermutationFor σ M ∧
        (givensProdPoly K n).map (MvPolynomial.eval x) = C • M := by
  classical
  -- Step 1: Factor `σ` into at most `n` transpositions and encode each into `x`.
  obtain ⟨L, hL_swap, hL_prod, hL_len⟩ := exists_isSwap_list_prod_eq_length_le σ
  have hswap : ∀ (k : Fin n) (hk : (k : ℕ) < L.length),
      ∃ p : Fin n × Fin n, p.1 ≠ p.2 ∧ L[k] = Equiv.swap p.1 p.2 := fun k hk ↦ by
    obtain ⟨a, b, hab, heq⟩ := hL_swap _ (List.getElem_mem hk)
    exact ⟨(a, b), hab, heq⟩
  let pairAt : Fin n → Option (Fin n × Fin n) := fun k ↦
    if hk : (k : ℕ) < L.length then some (Classical.choose (hswap k hk)) else none
  let x : Fin n × Fin n × Fin n → K := fun v ↦
    if pairAt v.1 = some (v.2.1, v.2.2) then 1 else 0
  let p : Fin n → Equiv.Perm (Fin n) := fun k ↦
    if hk : (k : ℕ) < L.length then L[k] else 1
  let c : Fin n → K := fun k ↦ if (k : ℕ) < L.length then 2 else 1
  let M_step : Fin n → Matrix (Fin n) (Fin n) K := fun k ↦
    if hk : (k : ℕ) < L.length then
      signedSwapMat (Classical.choose (hswap k hk)).1 (Classical.choose (hswap k hk)).2
    else 1
  -- Step 2: Evaluate each step matrix `givensStepPoly K k` at `x` to `c k • M_step k`.
  have hc : ∀ k ∈ List.finRange n, c k ≠ 0 := fun k _ ↦ by
    dsimp [c]; split_ifs; exacts [h2, one_ne_zero]
  have hM : ∀ k ∈ List.finRange n, IsSignedPermutationFor (p k) (M_step k) := fun k _ ↦ by
    dsimp [p, M_step]
    split_ifs with hk
    · have hsw := isSignedPermutationFor_signedSwapMat (R := K)
        (Classical.choose (hswap k hk)).1 (Classical.choose (hswap k hk)).2
      rwa [← (Classical.choose_spec (hswap k hk)).2] at hsw
    · exact isSignedPermutationFor_one
  have hg : ∀ k ∈ List.finRange n,
      (givensStepPoly K k).map (MvPolynomial.eval x) = c k • M_step k := fun k _ ↦ by
    rw [list_prod_map_givensPoly_eval]
    by_cases hk : (k : ℕ) < L.length
    · let q := Classical.choose (hswap k hk)
      have hq_ne : q.1 ≠ q.2 := (Classical.choose_spec (hswap k hk)).1
      have hpair : pairAt k = some q := by simp [pairAt, hk, q]
      have hinner_ne : ∀ i, i ≠ q.1 →
          ((List.finRange n).map fun j ↦ givensPoly i j (x (k, i, j))).prod = 1 :=
        fun i hi ↦ List.prod_eq_one fun y hy ↦ by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
          have hx0 : x (k, i, j) = 0 := by
            simp only [x, hpair, Option.some.injEq, Prod.ext_iff]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hi
          rw [hx0, givensPoly_zero]
      have hinner_eq :
          ((List.finRange n).map fun j ↦ givensPoly q.1 j (x (k, q.1, j))).prod =
            (2 : K) • signedSwapMat q.1 q.2 := by
        rw [list_prod_map_eq_single (List.nodup_finRange n) (List.mem_finRange q.2)]
        · have hx1 : x (k, q.1, q.2) = 1 := by simp [x, hpair]
          rw [hx1, givensPoly_one hq_ne]
        · intro j _ hj
          have hx0 : x (k, q.1, j) = 0 := by
            simp only [x, hpair, Option.some.injEq, Prod.ext_iff]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.symm hj
          rw [hx0, givensPoly_zero]
      rw [list_prod_map_eq_single (List.nodup_finRange n) (List.mem_finRange q.1)
          (fun i ↦ ((List.finRange n).map fun j ↦ givensPoly i j (x (k, i, j))).prod)
          (fun i _ hi ↦ hinner_ne i hi),
        hinner_eq]
      simp [c, M_step, hk, q]
    · have hpair : pairAt k = none := by simp [pairAt, hk]
      have hall : ((List.finRange n).map fun i ↦
          ((List.finRange n).map fun j ↦ givensPoly i j (x (k, i, j))).prod).prod = 1 := by
        refine List.prod_eq_one fun y hy ↦ ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
        refine List.prod_eq_one fun z hz ↦ ?_
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
        have hx0 : x (k, i, j) = 0 := by simp [x, hpair]
        rw [hx0, givensPoly_zero]
      rw [hall]
      simp [c, M_step, hk]
  -- Step 3: Multiply the step evaluations and identify the resulting signed permutation.
  obtain ⟨C, M, hC, hMprod, heval⟩ :=
    list_prod_smul_signedPerm (List.finRange n)
      (fun k ↦ (givensStepPoly K k).map (MvPolynomial.eval x)) p c M_step hc hM hg
  rw [← list_prod_map_givensProdPoly_eval] at heval
  have hp_prod : ((List.finRange n).map p).prod = σ := by
    rw [list_prod_finRange_prefix n L hL_len, hL_prod]
  rw [hp_prod] at hMprod
  exact ⟨x, C, M, hC, hMprod, heval⟩

private noncomputable def minorPoly (K : Type*) [CommRing K] {n : ℕ}
    (S T : Finset (Fin n)) (hST : S.card = T.card) :
    MvPolynomial (Fin n × Fin n × Fin n) K :=
  ((givensProdPoly K n).submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm)).det

private lemma minorPoly_ne_zero {n : ℕ} {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (S T : Finset (Fin n)) (hST : S.card = T.card) :
    minorPoly K S T hST ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_image_eq_of_card_eq hST
  obtain ⟨x, C, M, hC, hM, heval⟩ := exists_eval_givensProdPoly_eq_smul_signedPerm h2 σ
  intro hzero
  have hev0 : MvPolynomial.eval x (minorPoly K S T hST) = 0 := by rw [hzero, map_zero]
  rw [minorPoly, RingHom.map_det_submatrix, heval] at hev0
  have hsm : (C • M).submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm) =
      C • M.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm) := rfl
  rw [hsm, Matrix.det_smul, Fintype.card_fin] at hev0
  have hmatch : ∀ c : Fin S.card,
      σ (T.orderEmbOfFin hST.symm c) ∈ Set.range (S.orderEmbOfFin rfl) := fun c ↦ by
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
    have hmem : σ (T.orderEmbOfFin hST.symm c) ∈ T.image σ :=
      Finset.mem_image_of_mem σ (Finset.orderEmbOfFin_mem T hST.symm c)
    rwa [hσ] at hmem
  have hu : IsUnit (M.submatrix (S.orderEmbOfFin rfl) (T.orderEmbOfFin hST.symm)).det :=
    hM.isUnit_det_submatrix (S.orderEmbOfFin rfl).toEmbedding
      (T.orderEmbOfFin hST.symm).toEmbedding hmatch
  exact mul_ne_zero (pow_ne_zero S.card hC) hu.ne_zero hev0

/-- Over any infinite field `K` of characteristic distinct from `2`, every dimension `n : ℕ` admits
an orthogonal matrix `U ∈ Matrix.orthogonalGroup (Fin n) K` with all minors nonzero. -/
theorem exists_orthogonalGroup_hasAllMinorsNeZero_of_two_ne_zero {K : Type*} [Field K]
    [Infinite K] (h2 : (2 : K) ≠ 0) (n : ℕ) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin n) K, HasAllMinorsNeZero U := by
  classical
  -- Step 1: Assemble the product polynomial `Q` of denominators and all square minor polynomials.
  let Qdenom : MvPolynomial (Fin n × Fin n × Fin n) K :=
    ∏ a : Fin n × Fin n × Fin n, (1 + MvPolynomial.X a ^ 2)
  let Qminors : MvPolynomial (Fin n × Fin n × Fin n) K :=
    ∏ p : Finset (Fin n) × Finset (Fin n),
      if h : p.1.card = p.2.card then minorPoly K p.1 p.2 h else 1
  let Q : MvPolynomial (Fin n × Fin n × Fin n) K := Qdenom * Qminors
  have hQdenom : Qdenom ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun a _ hzero ↦ ?_
    have hev := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hzero
    simp at hev
  have hQminors : Qminors ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p _ ↦ ?_
    split_ifs with h
    · exact minorPoly_ne_zero h2 p.1 p.2 h
    · exact one_ne_zero
  have hQ : Q ≠ 0 := mul_ne_zero hQdenom hQminors
  -- Step 2: Obtain a nonvanishing evaluation `x` over the infinite field `K`.
  obtain ⟨x, hxQ⟩ : ∃ x : Fin n × Fin n × Fin n → K, MvPolynomial.eval x Q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ (MvPolynomial.funext fun x ↦ by rw [hall x, map_zero])
  have hxQdenom : MvPolynomial.eval x Qdenom ≠ 0 := by
    intro hzero
    exact hxQ (by simp [Q, hzero])
  have hxQminors : MvPolynomial.eval x Qminors ≠ 0 := by
    intro hzero
    exact hxQ (by simp [Q, hzero])
  have hx : ∀ a : Fin n × Fin n × Fin n, 1 + x a ^ 2 ≠ 0 := fun a hzero ↦ by
    apply hxQdenom
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [hzero])
  -- Step 3: Normalize the evaluated Givens product into `O_n(K)` and preserve nonzero minors.
  obtain ⟨c, U, hc, heval⟩ := exists_orthogonal_eval_givensProdPoly x hx
  have hP_min : HasAllMinorsNeZero ((givensProdPoly K n).map (MvPolynomial.eval x)) := by
    rw [hasAllMinorsNeZero_iff_orderEmbOfFin]
    intro S T hST hzero
    apply hxQminors
    rw [map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ (S, T)) ?_
    simp only [hST, ↓reduceDIte]
    simpa [minorPoly, RingHom.map_det_submatrix] using hzero
  refine ⟨(U : Matrix (Fin n) (Fin n) K), U.property, ?_⟩
  have hU_eq : (U : Matrix (Fin n) (Fin n) K) =
      c⁻¹ • (givensProdPoly K n).map (MvPolynomial.eval x) := by
    rw [heval, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hsmul : HasAllMinorsNeZero (c⁻¹ • (givensProdPoly K n).map (MvPolynomial.eval x)) :=
    hP_min.smul (inv_ne_zero hc)
  rwa [← hU_eq] at hsmul

/-- Over any characteristic-zero field `K`, every dimension `n : ℕ` admits an orthogonal matrix
`U ∈ Matrix.orthogonalGroup (Fin n) K` with all minors nonzero. -/
theorem exists_orthogonalGroup_hasAllMinorsNeZero {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin n) K, HasAllMinorsNeZero U :=
  exists_orthogonalGroup_hasAllMinorsNeZero_of_two_ne_zero two_ne_zero n

/-- Over any characteristic-zero field `K` and finite index type `ι`, there exists an orthogonal
matrix `U ∈ Matrix.orthogonalGroup ι K` with all minors nonzero. -/
theorem exists_orthogonalGroup_hasAllMinorsNeZero_of_fintype {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [Field K] [CharZero K] :
    ∃ U ∈ Matrix.orthogonalGroup ι K, HasAllMinorsNeZero U := by
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  obtain ⟨U, hU_orth, hU_min⟩ := exists_orthogonalGroup_hasAllMinorsNeZero (K := K) (Fintype.card ι)
  refine ⟨U.submatrix e e, ?_, hU_min.submatrix_equiv e e⟩
  rw [Matrix.mem_orthogonalGroup_iff] at hU_orth ⊢
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hU_orth, Matrix.submatrix_one_equiv]

end PolynomialExistence

/-! ### 4. Concrete `2 × 2` witnesses over `ℚ` -/

section Witnesses

private def finTwoGenericOrthogonal : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3 / 5
    | 0, 1 => -4 / 5
    | 1, 0 => 4 / 5
    | 1, 1 => 3 / 5

private lemma finTwoGenericOrthogonal_apply (i j : Fin 2) :
    finTwoGenericOrthogonal i j =
      match i, j with
      | 0, 0 => (3 / 5 : ℚ)
      | 0, 1 => -4 / 5
      | 1, 0 => 4 / 5
      | 1, 1 => 3 / 5 := rfl

private lemma finTwoGenericOrthogonal_mem_orthogonalGroup :
    finTwoGenericOrthogonal ∈ Matrix.orthogonalGroup (Fin 2) ℚ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, finTwoGenericOrthogonal_apply] <;> norm_num

example : ∃ U ∈ Matrix.orthogonalGroup (Fin 2) ℚ, HasAllMinorsNeZero U := by
  refine ⟨finTwoGenericOrthogonal, finTwoGenericOrthogonal_mem_orthogonalGroup, ?_⟩
  intro k row col
  have hk : k ≤ 2 := by simpa using Fintype.card_le_of_embedding row
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · simp [Matrix.det_isEmpty]
  · rw [Matrix.det_unique]
    simp only [Matrix.submatrix_apply, finTwoGenericOrthogonal_apply]
    generalize row default = a
    generalize col default = b
    fin_cases a <;> fin_cases b <;> norm_num
  · let e₁ : Fin 2 ≃ Fin 2 :=
      Equiv.ofBijective row (Finite.injective_iff_bijective.mp row.injective)
    let e₂ : Fin 2 ≃ Fin 2 :=
      Equiv.ofBijective col (Finite.injective_iff_bijective.mp col.injective)
    change (finTwoGenericOrthogonal.submatrix e₁ e₂).det ≠ 0
    rw [det_submatrix_equiv_ne_zero_iff, Matrix.det_fin_two]
    simp only [finTwoGenericOrthogonal_apply]
    norm_num

/-- Counterexample: the `2 × 2` identity matrix over `ℚ` is orthogonal yet does not have all
minors nonzero, because its off-diagonal `1 × 1` minor vanishes. -/
theorem not_hasAllMinorsNeZero_one_finTwo :
    ¬ HasAllMinorsNeZero (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  let r : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩
  let c : Fin 1 ↪ Fin 2 := ⟨fun _ ↦ 1, fun a b _ ↦ Subsingleton.elim a b⟩
  apply h.det_submatrix_ne_zero r c
  rw [Matrix.det_unique, Matrix.submatrix_apply, Matrix.one_apply]
  exact ite_eq_right_iff.mpr fun heq ↦ False.elim (Fin.zero_ne_one heq)

end Witnesses

end PaperLib.Matrix
