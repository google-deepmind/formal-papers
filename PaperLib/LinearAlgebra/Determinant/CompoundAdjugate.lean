module

public import PaperLib.LinearAlgebra.Determinant.LexicographicCompound
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.LinearAlgebra.Matrix.Compound
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Basic

import PaperLib.LinearAlgebra.ExteriorPower.SylvesterFranke

/-!
# Lexicographic Compound Adjugates, Codimension-One Compounds, and Matrix Group Homomorphisms

This file constructs the complementary lexicographic compound matrix `Matrix.lexComplCompound` and
lexicographic compound adjugate `Matrix.lexCompoundAdjugate` (bridging it to
`Matrix.higherAdjugate` from `TauCeti.LinearAlgebra.Matrix.Compound` to obtain
`lexCompound p A * lexCompoundAdjugate p hp A = A.det • 1`), derives the codimension-one classical
adjugate bridge `Matrix.lexCodimOneCompound` and its double-iteration identity
`lexCodimOneCompound hn (lexCodimOneCompound hn A) = A.det ^ (n - 2) • A`, characterizes the exact
kernel of `Matrix.compound` and `Matrix.lexCompound`, and constructs the induced group homomorphisms
on `GL`, `SL`, and `SO` together with the exact kernel of `GeneralLinearGroup.lexCompoundHom`.

## Main declarations

* `Matrix.lexComplCompound`, `Matrix.lexComplCompound_def`, `Matrix.lexComplCompound_apply`,
  `Matrix.lexComplCompound_apply_eq_lexCompound`, `Matrix.lexComplCompound_transpose`,
  `Matrix.transpose_lexComplCompound_eq_antitranspose`,
  `Matrix.transpose_lexComplCompound_eq_revMatrix`, `Matrix.laplaceSignDiag`,
  `Matrix.laplaceSignDiag_def`, `Matrix.laplaceSignDiag_apply`, `Matrix.laplaceSignDiag_mul_self`,
  `Matrix.transpose_laplaceSignDiag`, `Matrix.lexCompoundAdjugate`,
  `Matrix.lexCompoundAdjugate_def`, `Matrix.lexCompoundAdjugate_apply`,
  `Matrix.lexCompoundAdjugate_eq_higherAdjugate_submatrix`,
  `Matrix.lexCompoundAdjugate_eq_revMatrix`, `Matrix.lexCompoundAdjugate_transpose`,
  `Matrix.lexCompound_mul_lexCompoundAdjugate`, `Matrix.lexCompoundAdjugate_mul_lexCompound`,
  `Matrix.inv_lexCompound_of_isUnit_det`, `Matrix.inv_lexCompound`
* `Matrix.lexCodimOneCompound`, `Matrix.lexCodimOneCompound_def`,
  `Matrix.lexCodimOneCompound_apply`,
  `Matrix.lexCodimOneCompound_one`, `Matrix.lexCodimOneCompound_mul`,
  `Matrix.lexCodimOneCompound_transpose`, `Matrix.det_lexCodimOneCompound`,
  `Matrix.adjugate_eq_lexCodimOneCompound`, `Matrix.lexCodimOneCompound_lexCodimOneCompound`
* `Matrix.compound_eq_one_iff`, `Matrix.lexCompound_eq_one_iff`,
  `Matrix.GeneralLinearGroup.lexCompoundHom`, `Matrix.GeneralLinearGroup.coe_lexCompoundHom`,
  `Matrix.GeneralLinearGroup.mem_ker_lexCompoundHom_iff`,
  `Matrix.SpecialLinearGroup.lexCompoundHom`, `Matrix.SpecialLinearGroup.coe_lexCompoundHom`,
  `Matrix.SpecialOrthogonalGroup.lexCompoundHom`, `Matrix.SpecialOrthogonalGroup.coe_lexCompoundHom`
* `Matrix.lexCompoundAdjugate_four_two_int_witness`,
  `Matrix.GeneralLinearGroup.neg_one_mem_ker_lexCompoundHom_four_two_int`,
  `Matrix.GeneralLinearGroup.exists_mem_ker_lexCompoundHom_two_not_scalar_int`

## References

* Elisabeth Remm, *D\'eterminant d'une matrice carr\'ee*, arXiv:2406.03998 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

section LexComplCompound

variable {R : Type*} [CommRing R]

/-- Complementary compound matrix of `A` (`p ≤ n`), whose `(r, c)` entry is the `(n - p) × (n - p)`
minor on the complements of the `r`-th and `c`-th `p`-subsets in lexicographic order. -/
noncomputable def lexComplCompound (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  have hnp : (n - p) + p = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact Nat.sub_add_cancel hp
  Matrix.of fun r c ↦ (A.submatrix
    (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.compl hnp ((Set.powersetCard.lexFinChooseEquiv n p).symm r)))
    (Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.compl hnp ((Set.powersetCard.lexFinChooseEquiv n p).symm c)))).det

/-- Definitional equation for `Matrix.lexComplCompound`. -/
theorem lexComplCompound_def (p : ℕ) {n : ℕ} (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    lexComplCompound p hp A = Matrix.of fun r c ↦ (A.submatrix
      (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.compl (m := n - p)
        (by rw [Fintype.card_fin]; exact Nat.sub_add_cancel hp)
        ((Set.powersetCard.lexFinChooseEquiv n p).symm r)))
      (Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.compl (m := n - p)
        (by rw [Fintype.card_fin]; exact Nat.sub_add_cancel hp)
        ((Set.powersetCard.lexFinChooseEquiv n p).symm c)))).det := rfl

@[simp, grind =] theorem lexComplCompound_apply (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (r c : Fin (n.choose p)) :
    lexComplCompound p hp A r c =
      (A.submatrix
        ((((Set.powersetCard.lexFinChooseEquiv n p).symm r).valᶜ).orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))
        ((((Set.powersetCard.lexFinChooseEquiv n p).symm c).valᶜ).orderEmbOfFin (k := n - p)
          (by rw [Finset.card_compl, Fintype.card_fin, Set.powersetCard.card_eq]))).det := rfl

/-- Entrywise identification of `lexComplCompound p hp A` with `lexCompound (n - p) A` at
`(r.rev, c.rev)`. -/
theorem lexComplCompound_apply_eq_lexCompound (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (r c : Fin (n.choose p)) :
    lexComplCompound p hp A r c =
      lexCompound (n - p) A (Fin.cast (Nat.choose_symm hp).symm r.rev)
        (Fin.cast (Nat.choose_symm hp).symm c.rev) := by
  rw [lexComplCompound_def, of_apply, Set.powersetCard.compl_lexFinChooseEquiv_symm hp,
    Set.powersetCard.compl_lexFinChooseEquiv_symm hp,
    Set.powersetCard.ofFinEmbEquiv_symm_lexFinChooseEquiv_symm,
    Set.powersetCard.ofFinEmbEquiv_symm_lexFinChooseEquiv_symm, lexCompound_apply]

@[simp] theorem lexComplCompound_transpose (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : lexComplCompound p hp Aᵀ = (lexComplCompound p hp A)ᵀ := by
  ext r c; rw [lexComplCompound_apply, transpose_apply, lexComplCompound_apply,
    ← transpose_submatrix, det_transpose]

/-- **Antitranspose factorization of the complementary compound matrix.** -/
theorem transpose_lexComplCompound_eq_antitranspose (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (lexComplCompound p hp A)ᵀ =
      (lexCompound (n - p) A).antitranspose.submatrix
        (finCongr (Nat.choose_symm hp).symm) (finCongr (Nat.choose_symm hp).symm) := by
  ext r c; rw [transpose_apply, lexComplCompound_apply_eq_lexCompound, submatrix_apply,
    antitranspose_apply, finCongr_apply, finCongr_apply, Fin.cast_rev, Fin.cast_rev]

/-- **Reversal-matrix factorization of the complementary compound matrix.** -/
theorem transpose_lexComplCompound_eq_revMatrix (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (lexComplCompound p hp A)ᵀ = revMatrix (n.choose p) R *
      ((lexCompound (n - p) A).submatrix
        (finCongr (Nat.choose_symm hp).symm) (finCongr (Nat.choose_symm hp).symm))ᵀ *
      revMatrix (n.choose p) R := by
  rw [revMatrix_mul_transpose_mul_revMatrix, transpose_lexComplCompound_eq_antitranspose]
  ext r c; simp [Fin.cast_rev]

end LexComplCompound

section LaplaceSignDiag

/-- Diagonal matrix of unshuffle signs `Set.powersetCard.sign` indexed in lexicographic order. -/
noncomputable def laplaceSignDiag (n p : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  Matrix.diagonal fun r ↦
    ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm r) : ℤ) : R)

/-- Definitional equation for `Matrix.laplaceSignDiag`. -/
theorem laplaceSignDiag_def (n p : ℕ) (R : Type*) [CommRing R] :
    laplaceSignDiag n p R = Matrix.diagonal fun r ↦
      ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm r) : ℤ) : R) := rfl

@[simp, grind =] theorem laplaceSignDiag_apply (n p : ℕ) (R : Type*) [CommRing R]
    (r c : Fin (n.choose p)) :
    laplaceSignDiag n p R r c =
      if r = c then
        ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm r) : ℤ) : R)
      else 0 := by rw [laplaceSignDiag_def, diagonal_apply]

/-- `laplaceSignDiag n p R` is a diagonal sign involution (`laplaceSignDiag^2 = 1`). -/
@[simp] theorem laplaceSignDiag_mul_self (n p : ℕ) (R : Type*) [CommRing R] :
    laplaceSignDiag n p R * laplaceSignDiag n p R = 1 := by
  rw [laplaceSignDiag_def, diagonal_mul_diagonal]
  convert diagonal_one (n := Fin (n.choose p)) (α := R) with r
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

@[simp] theorem transpose_laplaceSignDiag (n p : ℕ) (R : Type*) [CommRing R] :
    (laplaceSignDiag n p R)ᵀ = laplaceSignDiag n p R := by
  rw [laplaceSignDiag_def, diagonal_transpose]

end LaplaceSignDiag

section CompoundAdjugate

variable {R : Type*} [CommRing R]

/-- The order-`p` compound adjugate of `A : Matrix (Fin n) (Fin n) R` (`p ≤ n`). -/
noncomputable def lexCompoundAdjugate (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R :=
  laplaceSignDiag n p R * (lexComplCompound p hp A)ᵀ * laplaceSignDiag n p R

/-- Definitional equation for `Matrix.lexCompoundAdjugate`. -/
theorem lexCompoundAdjugate_def (p : ℕ) {n : ℕ} (hp : p ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    lexCompoundAdjugate p hp A =
      laplaceSignDiag n p R * (lexComplCompound p hp A)ᵀ * laplaceSignDiag n p R := rfl

@[simp, grind =] theorem lexCompoundAdjugate_apply (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (r c : Fin (n.choose p)) :
    lexCompoundAdjugate p hp A r c =
      ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm r) : ℤ) : R) *
        lexComplCompound p hp A c r *
        ((Set.powersetCard.sign ((Set.powersetCard.lexFinChooseEquiv n p).symm c) : ℤ) : R) := by
  rw [lexCompoundAdjugate_def, laplaceSignDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul,
    transpose_apply]

/-- `lexCompoundAdjugate p hp A` equals `A.higherAdjugate p` reindexed in lexicographic order. -/
theorem lexCompoundAdjugate_eq_higherAdjugate_submatrix (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCompoundAdjugate p hp A =
      (A.higherAdjugate p).submatrix
        (Set.powersetCard.lexFinChooseEquiv n p).symm
        (Set.powersetCard.lexFinChooseEquiv n p).symm := by
  have hnp : (n - p) + p = Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact Nat.sub_add_cancel hp
  ext r c
  rw [lexCompoundAdjugate_apply, submatrix_apply, higherAdjugate_apply_of_add_eq A hnp,
    lexComplCompound_def, of_apply, compound_apply, Units.smul_def, zsmul_eq_mul,
    Units.val_mul, Int.cast_mul]
  ring

/-- Explicit factorization of `lexCompoundAdjugate p hp A` via `revMatrix` and
`lexCompound (n - p) A`. -/
theorem lexCompoundAdjugate_eq_revMatrix (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCompoundAdjugate p hp A = laplaceSignDiag n p R *
      (revMatrix (n.choose p) R *
        ((lexCompound (n - p) A).submatrix
          (finCongr (Nat.choose_symm hp).symm) (finCongr (Nat.choose_symm hp).symm))ᵀ *
        revMatrix (n.choose p) R) * laplaceSignDiag n p R := by
  rw [lexCompoundAdjugate_def, transpose_lexComplCompound_eq_revMatrix]

@[simp] theorem lexCompoundAdjugate_transpose (p : ℕ) {n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    (lexCompoundAdjugate p hp A)ᵀ = lexCompoundAdjugate p hp Aᵀ := by
  rw [lexCompoundAdjugate_def, lexCompoundAdjugate_def, transpose_mul, transpose_mul,
    transpose_laplaceSignDiag, transpose_transpose, lexComplCompound_transpose,
    transpose_transpose, Matrix.mul_assoc]

/-- **Right compound adjugate theorem.** `lexCompound p A * lexCompoundAdjugate p hp A = A.det • 1`.
-/
theorem lexCompound_mul_lexCompoundAdjugate {p n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCompound p A * lexCompoundAdjugate p hp A = A.det • 1 := by
  rw [lexCompound_eq_compound_submatrix, lexCompoundAdjugate_eq_higherAdjugate_submatrix,
    submatrix_mul_equiv _ _ _ (Set.powersetCard.lexFinChooseEquiv n p).symm,
    compound_mul_higherAdjugate, submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]

/-- **Left compound adjugate theorem.** `lexCompoundAdjugate p hp A * lexCompound p A = A.det • 1`.
-/
theorem lexCompoundAdjugate_mul_lexCompound {p n : ℕ} (hp : p ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCompoundAdjugate p hp A * lexCompound p A = A.det • 1 := by
  rw [lexCompoundAdjugate_eq_higherAdjugate_submatrix, lexCompound_eq_compound_submatrix,
    submatrix_mul_equiv _ _ _ (Set.powersetCard.lexFinChooseEquiv n p).symm,
    higherAdjugate_mul_compound, submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_one_equiv]

/-- **Compound matrix inverse over a commutative ring.** When `IsUnit A.det` and `p ≤ n`,
`(lexCompound p A)⁻¹ = Ring.inverse A.det • lexCompoundAdjugate p hp A`. -/
theorem inv_lexCompound_of_isUnit_det {p n : ℕ} (hp : p ≤ n)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A.det) :
    (lexCompound p A)⁻¹ = Ring.inverse A.det • lexCompoundAdjugate p hp A := by
  set B := Ring.inverse A.det • lexCompoundAdjugate p hp A
  have hmul : lexCompound p A * B = 1 := by
    rw [mul_smul_comm, lexCompound_mul_lexCompoundAdjugate hp A, smul_smul,
      Ring.inverse_mul_cancel A.det hA, one_smul]
  calc (lexCompound p A)⁻¹ = (lexCompound p A)⁻¹ * (lexCompound p A * B) := by
        rw [hmul, Matrix.mul_one]
    _ = ((lexCompound p A)⁻¹ * lexCompound p A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [nonsing_inv_mul _ (isUnit_det_of_right_inverse hmul), Matrix.one_mul]

/-- **Compound matrix inverse over a field.** When `A.det ≠ 0` and `p ≤ n`,
`(lexCompound p A)⁻¹ = (A.det)⁻¹ • lexCompoundAdjugate p hp A`. -/
theorem inv_lexCompound {K : Type*} [Field K] {p n : ℕ} (hp : p ≤ n)
    {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) :
    (lexCompound p A)⁻¹ = (A.det)⁻¹ • lexCompoundAdjugate p hp A := by
  rw [inv_lexCompound_of_isUnit_det hp hA.isUnit, Ring.inverse_eq_inv']

/-- For `1 ≤ n`, the codimension-one (`p = n - 1`) lexicographic compound matrix of `A`, reindexed
as an `n × n` matrix on `Fin n`. -/
noncomputable def lexCodimOneCompound {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  have h : n = n.choose (n - 1) := by
    rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.choose_one_right]
  (lexCompound (n - 1) A).submatrix (finCongr h) (finCongr h)

/-- Definitional equation for `Matrix.lexCodimOneCompound`. -/
theorem lexCodimOneCompound_def {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    lexCodimOneCompound hn A = (lexCompound (n - 1) A).submatrix
      (finCongr (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn,
        Nat.choose_one_right]))
      (finCongr (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn,
        Nat.choose_one_right])) := rfl

@[simp, grind =] theorem lexCodimOneCompound_apply {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    lexCodimOneCompound hn A i j = lexCompound (n - 1) A
      (Fin.cast (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn,
        Nat.choose_one_right]) i)
      (Fin.cast (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn,
        Nat.choose_one_right]) j) := rfl

/-- `lexCodimOneCompound hn 1 = 1`. -/
@[simp] theorem lexCodimOneCompound_one {n : ℕ} (hn : 1 ≤ n) :
    lexCodimOneCompound hn (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  rw [lexCodimOneCompound_def, lexCompound_one, submatrix_one_equiv]

/-- Multiplicativity of `Matrix.lexCodimOneCompound`. -/
theorem lexCodimOneCompound_mul {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) R) :
    lexCodimOneCompound hn (A * B) = lexCodimOneCompound hn A * lexCodimOneCompound hn B := by
  let e : Fin n ≃ Fin (n.choose (n - 1)) := finCongr
    (by rw [← Nat.choose_symm (Nat.sub_le n 1), Nat.sub_sub_self hn, Nat.choose_one_right])
  change (lexCompound (n - 1) (A * B)).submatrix e e =
    (lexCompound (n - 1) A).submatrix e e * (lexCompound (n - 1) B).submatrix e e
  rw [lexCompound_mul, submatrix_mul_equiv _ _ _ e]

/-- Transpose equivariance of `Matrix.lexCodimOneCompound`. -/
@[simp] theorem lexCodimOneCompound_transpose {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    lexCodimOneCompound hn Aᵀ = (lexCodimOneCompound hn A)ᵀ := by
  ext i j; rw [lexCodimOneCompound_apply, transpose_apply, lexCodimOneCompound_apply,
    lexCompound_transpose, transpose_apply]

/-- For `1 ≤ n`, `(lexCodimOneCompound hn A).det = A.det ^ (n - 1)`. -/
theorem det_lexCodimOneCompound {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    (lexCodimOneCompound hn A).det = A.det ^ (n - 1) := by
  rw [lexCodimOneCompound_def, det_submatrix_equiv_self]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rw [det_lexCompound (by omega : 1 ≤ n - 1), show (n - 1).choose (n - 1 - 1) = n - 1 by
      rw [← Nat.choose_symm (by omega : n - 1 - 1 ≤ n - 1),
        show n - 1 - (n - 1 - 1) = 1 by omega, Nat.choose_one_right]]

/-- **Classical adjugate via the codimension-one compound matrix.** -/
theorem adjugate_eq_lexCodimOneCompound {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) R) :
    A.adjugate = Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) *
      revMatrix n R * (lexCodimOneCompound hn A)ᵀ * revMatrix n R *
      Matrix.diagonal (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
  have hcast : (m + 1).choose m = m + 1 := Nat.choose_succ_self_right m
  ext i j; rw [adjugate_fin_succ_eq_det_submatrix]
  have hmid : Matrix.diagonal (fun k : Fin (m + 1) ↦ (-1 : R) ^ (k : ℕ)) *
      revMatrix (m + 1) R * (lexCodimOneCompound hn A)ᵀ * revMatrix (m + 1) R =
      Matrix.diagonal (fun k : Fin (m + 1) ↦ (-1 : R) ^ (k : ℕ)) *
        (lexCodimOneCompound hn A).antitranspose := by
    rw [← revMatrix_mul_transpose_mul_revMatrix]; simp only [Matrix.mul_assoc]
  rw [hmid, Matrix.mul_diagonal, Matrix.diagonal_mul, antitranspose_apply,
    lexCodimOneCompound_apply]
  have hterm : lexCompound (m + 1 - 1) A (Fin.cast hcast.symm j.rev) (Fin.cast hcast.symm i.rev) =
      (A.submatrix j.succAbove i.succAbove).det := by
    change lexCompound m A (Fin.cast hcast.symm j.rev) (Fin.cast hcast.symm i.rev) = _
    rw [lexCompound_apply]; congr 1; ext a b
    rw [submatrix_apply, submatrix_apply,
      congrFun (Set.powersetCard.coe_lexOrderEmb_succ hcast (Fin.cast hcast.symm j.rev)) a,
      congrFun (Set.powersetCard.coe_lexOrderEmb_succ hcast (Fin.cast hcast.symm i.rev)) b]; simp
  rw [hterm, pow_add]; ring

/-- **Double codimension-one compound theorem.** When `2 ≤ n`, iterating `lexCodimOneCompound hn`
twice recovers `A.det ^ (n - 2) • A`. -/
theorem lexCodimOneCompound_lexCodimOneCompound {n : ℕ} (hn : 1 ≤ n) (hn2 : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCodimOneCompound hn (lexCodimOneCompound hn A) = A.det ^ (n - 2) • A := by
  set D : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)
  set J : Matrix (Fin n) (Fin n) R := revMatrix n R
  set P : Matrix (Fin n) (Fin n) R := J * D; set Q : Matrix (Fin n) (Fin n) R := D * J
  have hD2 : D * D = 1 := by
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := Fin n) (α := R) with i
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hJ2 : J * J = 1 := revMatrix_mul_self n R
  have hPQ : P * Q = 1 := by
    calc J * D * (D * J) = J * (D * D) * J := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD2, Matrix.mul_one, hJ2]
  have hQP : Q * P = 1 := by
    calc D * J * (J * D) = D * (J * J) * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJ2, Matrix.mul_one, hD2]
  have hPT : Pᵀ = Q := by rw [transpose_mul, diagonal_transpose, transpose_revMatrix]
  have hQT : Qᵀ = P := by rw [transpose_mul, transpose_revMatrix, diagonal_transpose]
  have hP2 : P * P = (-1 : R) ^ (n - 1) • 1 := by
    ext i j
    have hP_entry (a b : Fin n) : P a b = (if a.rev = b then 1 else 0) * (-1 : R) ^ (b : ℕ) := by
      change (revMatrix n R * Matrix.diagonal fun k : Fin n ↦ (-1 : R) ^ (k : ℕ)) a b = _
      rw [Matrix.mul_diagonal, revMatrix_apply]
    have hPP_entry : (P * P) i j = P i i.rev * P i.rev j := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single i.rev]; intro k hk
      have hne : i.rev ≠ k := fun heq ↦ hk heq.symm
      rw [hP_entry i k, ite_eq_right_iff.mpr fun hc ↦ False.elim (hne hc), zero_mul, zero_mul]
    rw [hPP_entry, hP_entry, hP_entry, ite_eq_left_iff.mpr fun hc ↦ False.elim (hc rfl),
      one_mul, Fin.rev_rev, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hn
      rw [ite_eq_left_iff.mpr fun hc ↦ False.elim (hc rfl), one_mul, mul_one, ← pow_add,
        Fin.rev_add_cast]; rfl
    · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hij hc), zero_mul, mul_zero, mul_zero]
  have hQ2 : Q * Q = (-1 : R) ^ (n - 1) • 1 := by
    apply transpose_injective; rw [transpose_mul, hQT, hP2, transpose_smul, transpose_one]
  have hC_eq (M : Matrix (Fin n) (Fin n) R) : lexCodimOneCompound hn M = P * M.adjugateᵀ * Q := by
    have hadj : M.adjugate = Q * (lexCodimOneCompound hn M)ᵀ * P := by
      simpa only [D, J, P, Q, Matrix.mul_assoc] using adjugate_eq_lexCodimOneCompound hn M
    have h1 : P * M.adjugate * Q = (lexCodimOneCompound hn M)ᵀ := by
      rw [hadj]; calc P * (Q * (lexCodimOneCompound hn M)ᵀ * P) * Q
          = (P * Q) * (lexCodimOneCompound hn M)ᵀ * (P * Q) := by simp only [Matrix.mul_assoc]
        _ = (lexCodimOneCompound hn M)ᵀ := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
    apply transpose_injective
    rw [transpose_mul (P * M.adjugateᵀ) Q, transpose_mul P M.adjugateᵀ, hQT, hPT,
      transpose_transpose, ← h1, Matrix.mul_assoc]
  have hadj_P : P.adjugate = P.det • Q := by
    calc P.adjugate = Q * (P * P.adjugate) := by rw [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      _ = P.det • Q := by rw [mul_adjugate, mul_smul_comm, Matrix.mul_one]
  have hadj_Q : Q.adjugate = Q.det • P := by
    calc Q.adjugate = P * (Q * Q.adjugate) := by rw [← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      _ = Q.det • P := by rw [mul_adjugate, mul_smul_comm, Matrix.mul_one]
  have hdetQP : Q.det * P.det = 1 := by rw [← det_mul, hQP, det_one]
  have hadj_conj (X : Matrix (Fin n) (Fin n) R) : (P * X * Q).adjugate = P * X.adjugate * Q := by
    rw [adjugate_mul_distrib (P * X) Q, adjugate_mul_distrib P X, hadj_Q, hadj_P]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hdetQP, mul_comm P.det Q.det,
      one_smul, Matrix.mul_assoc]
  rw [hC_eq (lexCodimOneCompound hn A), hC_eq A, hadj_conj, ← adjugate_transpose,
    transpose_mul (P * A.adjugate.adjugateᵀ) Q, transpose_mul P A.adjugate.adjugateᵀ,
    hQT, hPT, transpose_transpose]
  calc P * (P * (A.adjugate.adjugate * Q)) * Q
      = (P * P) * A.adjugate.adjugate * (Q * Q) := by simp only [Matrix.mul_assoc]
    _ = ((-1 : R) ^ (n - 1) * (-1 : R) ^ (n - 1)) • A.adjugate.adjugate := by
      rw [hP2, hQ2, smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul]
    _ = A.adjugate.adjugate := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    _ = A.det ^ (n - 2) • A := by
      rw [adjugate_adjugate A (by rw [Fintype.card_fin]; omega), Fintype.card_fin]

/-- **Exact kernel of `Matrix.compound` on square matrices.** When `1 ≤ p` and
`p + 1 ≤ Fintype.card ι`, `A.compound p = 1` holds if and only if `A = c • 1` for some `c : R`
with `c ^ p = 1`. -/
theorem compound_eq_one_iff {ι : Type*} [LinearOrder ι] [Fintype ι] {p : ℕ}
    (hp : 1 ≤ p) (hpι : p + 1 ≤ Fintype.card ι) (A : Matrix ι ι R) :
    A.compound p = 1 ↔ ∃ c : R, c ^ p = 1 ∧ A = c • 1 := by
  have hext_iff : A.compound p = 1 ↔ exteriorPower.map p A.toLin' = LinearMap.id := by
    rw [← Matrix.toMatrix_exteriorPower_map_toLin' A p,
      ← LinearMap.toMatrix_id (v₁ := (Pi.basisFun R ι).exteriorPower p),
      (LinearMap.toMatrix ((Pi.basisFun R ι).exteriorPower p)
        ((Pi.basisFun R ι).exteriorPower p)).injective.eq_iff]
  have hcard : (p + 1 : ℕ) ≤ ENat.card ι := by
    rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hpι
  rw [hext_iff,
    (Pi.basisFun R ι).exteriorPower_map_linearMap_eq_id_iff_of_lt hp hcard A.toLin']
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  have hsmul : c • (LinearMap.id : Module.End R (ι → R)) =
      (c • (1 : Matrix ι ι R)).toLin' := by
    ext v i
    simp
  rw [hsmul, Matrix.toLin'.injective.eq_iff]

/-- **Exact kernel of `Matrix.lexCompound` on square matrices.** When `1 ≤ p` and `p + 1 ≤ n`,
`lexCompound p A = 1` holds if and only if `A = c • 1` for some `c : R` with `c ^ p = 1`. -/
theorem lexCompound_eq_one_iff {p n : ℕ} (hp : 1 ≤ p) (hpn : p + 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) R) :
    lexCompound p A = 1 ↔ ∃ c : R, c ^ p = 1 ∧ A = c • 1 := by
  have hcomp_iff : lexCompound p A = 1 ↔ A.compound p = 1 := by
    rw [lexCompound_eq_compound_submatrix]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, submatrix_one_equiv]⟩
    have hsub := congrArg (fun M : Matrix _ _ R ↦
      M.submatrix (Set.powersetCard.lexFinChooseEquiv n p)
        (Set.powersetCard.lexFinChooseEquiv n p)) h
    simpa [submatrix_submatrix, submatrix_one_equiv] using hsub
  rw [hcomp_iff, compound_eq_one_iff hp (by simpa using hpn) A]

end CompoundAdjugate

namespace GeneralLinearGroup

variable {R : Type*} [CommRing R]

/-- The order-`p` lexicographic compound group homomorphism
`GL (Fin n) R →* GL (Fin (n.choose p)) R`. -/
noncomputable def lexCompoundHom (p : ℕ) {n : ℕ} :
    GL (Fin n) R →* GL (Fin (n.choose p)) R where
  toFun g :=
    { val := Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R)
      inv := Matrix.lexCompound p (↑g⁻¹ : Matrix (Fin n) (Fin n) R)
      val_inv := by rw [← Matrix.lexCompound_mul, Units.mul_inv, Matrix.lexCompound_one]
      inv_val := by rw [← Matrix.lexCompound_mul, Units.inv_mul, Matrix.lexCompound_one] }
  map_one' := by
    ext r c; change Matrix.lexCompound p (1 : Matrix (Fin n) (Fin n) R) r c = _
    rw [Matrix.lexCompound_one]; rfl
  map_mul' g h := by
    ext r c
    change Matrix.lexCompound p ((g : Matrix (Fin n) (Fin n) R) * (h : Matrix (Fin n) (Fin n) R))
      r c = _
    rw [Matrix.lexCompound_mul]; rfl

@[simp] theorem coe_lexCompoundHom (p : ℕ) {n : ℕ} (g : GL (Fin n) R) :
    (lexCompoundHom p g : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R) =
      Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R) := rfl

/-- **Exact kernel of `GeneralLinearGroup.lexCompoundHom`.** For `1 ≤ p` and `p + 1 ≤ n`,
`g ∈ (lexCompoundHom p).ker` iff `(g : Matrix (Fin n) (Fin n) R) = c • 1` with `c ^ p = 1`. -/
theorem mem_ker_lexCompoundHom_iff {p n : ℕ} (hp : 1 ≤ p) (hpn : p + 1 ≤ n)
    (g : GL (Fin n) R) :
    g ∈ (GeneralLinearGroup.lexCompoundHom (R := R) p).ker ↔
      ∃ c : R, c ^ p = 1 ∧ (g : Matrix (Fin n) (Fin n) R) = c • 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, coe_lexCompoundHom, Units.val_one,
    Matrix.lexCompound_eq_one_iff hp hpn]

end GeneralLinearGroup

namespace SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The order-`p` lexicographic compound group homomorphism on `SpecialLinearGroup`. -/
noncomputable def lexCompoundHom (p : ℕ) {n : ℕ} :
    SpecialLinearGroup (Fin n) R →* SpecialLinearGroup (Fin (n.choose p)) R where
  toFun g := ⟨Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R), by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Matrix.lexCompound_zero, det_one]
    · rw [Matrix.det_lexCompound hp, g.property, one_pow]⟩
  map_one' := Subtype.ext (Matrix.lexCompound_one p n)
  map_mul' g h := Subtype.ext
    (Matrix.lexCompound_mul p (g : Matrix (Fin n) (Fin n) R) (h : Matrix (Fin n) (Fin n) R))

@[simp] theorem coe_lexCompoundHom (p : ℕ) {n : ℕ} (g : SpecialLinearGroup (Fin n) R) :
    (lexCompoundHom p g : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R) =
      Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R) := rfl

end SpecialLinearGroup

namespace SpecialOrthogonalGroup

variable {R : Type*} [CommRing R]

attribute [local instance] starRingOfComm

/-- The order-`p` lexicographic compound group homomorphism on `specialOrthogonalGroup`. -/
noncomputable def lexCompoundHom (p : ℕ) {n : ℕ} :
    specialOrthogonalGroup (Fin n) R →* specialOrthogonalGroup (Fin (n.choose p)) R where
  toFun g := ⟨Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R), by
    have hA := g.property; rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff] at hA ⊢
    refine ⟨?_, ?_⟩
    · rw [← Matrix.lexCompound_transpose, ← Matrix.lexCompound_mul, hA.1, Matrix.lexCompound_one]
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [Matrix.lexCompound_zero, det_one]
      · rw [Matrix.det_lexCompound hp, hA.2, one_pow]⟩
  map_one' := Subtype.ext (Matrix.lexCompound_one p n)
  map_mul' g h := Subtype.ext
    (Matrix.lexCompound_mul p (g : Matrix (Fin n) (Fin n) R) (h : Matrix (Fin n) (Fin n) R))

@[simp] theorem coe_lexCompoundHom (p : ℕ) {n : ℕ} (g : specialOrthogonalGroup (Fin n) R) :
    (lexCompoundHom p g : Matrix (Fin (n.choose p)) (Fin (n.choose p)) R) =
      Matrix.lexCompound p (g : Matrix (Fin n) (Fin n) R) := rfl

end SpecialOrthogonalGroup

section Witnesses

/-- Concrete non-diagonal `4 × 4` integral witness `A` with `A.det = 6`, `(lexCompound 2 A).det =
216`, and `lexCompound 2 A * lexCompoundAdjugate 2 _ A = 6 • 1`. -/
theorem lexCompoundAdjugate_four_two_int_witness :
    let A : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of ![![2, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 3, 1], ![0, 0, 0, 1]]
    ¬ A.IsDiag ∧ A.det = 6 ∧ (lexCompound 2 A).det = 216 ∧
      lexCompound 2 A * lexCompoundAdjugate 2 (by decide) A = (6 : ℤ) • 1 ∧
      lexCompoundAdjugate 2 (by decide) A * lexCompound 2 A = (6 : ℤ) • 1 := by
  intro A
  have hnot_diag : ¬ A.IsDiag := fun hd ↦ by
    have h01 := hd (by decide : (0 : Fin 4) ≠ 1); simp [A] at h01
  have hup : A.IsUpperTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, Fin.lt_def] at hij ⊢
  have hdet : A.det = 6 := by rw [det_of_isUpperTriangular hup, Fin.prod_univ_four]; simp [A]
  have hdetC : (lexCompound 2 A).det = 216 := by
    rw [det_lexCompound (by decide : 1 ≤ 2) A, hdet]; norm_num
  exact ⟨hnot_diag, hdet, hdetC,
    by rw [lexCompound_mul_lexCompoundAdjugate, hdet],
    by rw [lexCompoundAdjugate_mul_lexCompound, hdet]⟩

/-- Nontrivial kernel witness on `GL (Fin 4) ℤ`: `-1 ≠ 1` lies in `(lexCompoundHom 2).ker`. -/
theorem GeneralLinearGroup.neg_one_mem_ker_lexCompoundHom_four_two_int :
    (-1 : GL (Fin 4) ℤ) ≠ 1 ∧
      (-1 : GL (Fin 4) ℤ) ∈ (GeneralLinearGroup.lexCompoundHom (R := ℤ) (n := 4) 2).ker := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h00 := congr($(congrArg Units.val h) 0 0); simp at h00
  · rw [GeneralLinearGroup.mem_ker_lexCompoundHom_iff (by decide) (by decide)]
    exact ⟨-1, by norm_num, by ext i j; simp⟩

/-- **Sharpness of `p + 1 ≤ n` in `GeneralLinearGroup.mem_ker_lexCompoundHom_iff`.** -/
theorem GeneralLinearGroup.exists_mem_ker_lexCompoundHom_two_not_scalar_int :
    ∃ g : GL (Fin 2) ℤ,
      g ∈ (GeneralLinearGroup.lexCompoundHom (R := ℤ) (n := 2) 2).ker ∧
        ¬ ∃ c : ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) = c • 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, -1], ![0, 1]]
  let g : GL (Fin 2) ℤ :=
    { val := A, inv := B
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply] }
  refine ⟨g, ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [MonoidHom.mem_ker, Units.ext_iff, GeneralLinearGroup.coe_lexCompoundHom, Units.val_one]
    change lexCompound 2 A = 1
    have hdet : A.det = 1 := by rw [det_fin_two_of]; norm_num
    rw [lexCompound_self, hdet, one_smul]
  · have h01 := congr($hc 0 1); simp [g, A] at h01

end Witnesses

end Matrix
