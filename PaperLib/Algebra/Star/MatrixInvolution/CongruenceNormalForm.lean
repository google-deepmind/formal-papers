module

public import PaperLib.Algebra.CentralSimple.Involution
public import Mathlib.Analysis.Quaternion

import PaperLib.LinearAlgebra.Quaternion.SVD
import PaperLib.LinearAlgebra.Quaternion.SkewHermitian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

/-!
# Matrix Congruence Normal Forms over ℝ, ℂ, and ℍ

Congruence and multiplicative-congruence normal forms for invertible symmetric, skew-symmetric,
Hermitian, and skew-Hermitian matrices over `ℝ`, `ℂ`, and Hamilton's real quaternions `ℍ[ℝ]`.

## Main declarations

* **Standard signature and alternating block matrices**:
  `Matrix.signatureDiag`, `Matrix.signatureDiag_def`, `Matrix.signatureDiag_apply`,
  `Matrix.transpose_signatureDiag`, `Matrix.conjTranspose_signatureDiag`,
  `Matrix.signatureDiag_mul_self`, `Matrix.signatureUnit`, `Matrix.val_signatureUnit`,
  `Matrix.val_inv_signatureUnit`, `Matrix.signatureDiag_map`,
  `Matrix.altBlockMatrix`, `Matrix.altBlockMatrix_def`, `Matrix.altBlockMatrix_apply`,
  `Matrix.altBlockMatrix_transpose`, `Matrix.altBlockMatrix_mul_self`,
  `Matrix.altBlockMatrixUnit`, `Matrix.val_altBlockMatrixUnit`,
  `Matrix.val_inv_altBlockMatrixUnit`, `Matrix.altBlockMatrix_map`,
  `Matrix.exists_perm_congr_symplecticMatrix_eq_altBlockMatrix`.
* **Complex symmetric congruence**:
  `Matrix.exists_unit_mul_mul_transpose_eq_one_complex`.
* **Skew-symmetric / alternating congruence (`(2 : 𝕜) ≠ 0`)**:
  `Matrix.even_of_unit_transpose_eq_neg`,
  `Matrix.exists_unit_mul_reindex_mul_transpose_eq_altBlockMatrix`,
  `Matrix.exists_even_unit_mul_reindex_mul_transpose_eq_altBlockMatrix`,
  `Matrix.exists_unit_mul_mul_transpose_eq_altBlockMatrix`.
* **Sylvester's law of inertia over `ℝ`, `ℂ`, and `ℍ[ℝ]` (existence and uniqueness)**:
  `Matrix.exists_signatureDiag_congr_rclike`,
  `Matrix.exists_signatureDiag_mul_congr_le_rclike`,
  `Matrix.exists_signatureDiag_congr_real`,
  `Matrix.exists_signatureDiag_mul_congr_le_real`,
  `Matrix.exists_signatureDiag_congr_quaternion`,
  `Matrix.exists_signatureDiag_mul_congr_le_quaternion`,
  `Matrix.eq_of_unit_mul_signatureDiag_mul_conjTranspose_rclike`,
  `Matrix.eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_rclike`,
  `Matrix.eq_of_unit_mul_signatureDiag_mul_transpose_real`,
  `Matrix.eq_of_unit_mul_signatureDiag_mul_transpose_smul_real`,
  `Matrix.eq_of_unit_mul_signatureDiag_mul_conjTranspose_quaternion`,
  `Matrix.eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_quaternion`,
  `Matrix.eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_complex`.
* **Complex and quaternionic skew-Hermitian congruence**:
  `Matrix.exists_signatureDiag_mul_congr_le_skewHermitian_complex`,
  `Matrix.exists_unit_mul_mul_conjTranspose_eq_diagImI_one_quaternion`.
* **Non-vacuity and sharpness witnesses**:
  `Matrix.exists_symm_unit_fin_two_congr_signatureDiag_one_one_real`,
  `Matrix.exists_symm_unit_fin_two_complex_congr_one`,
  `Matrix.exists_skewSymm_unit_fin_two_congr_altBlockMatrix`,
  `Matrix.not_exists_skewSymm_unit_fin_three`,
  `Matrix.exists_skewSymm_unit_fin_one_zmod_two`.

## References

* Chase Bender, Debraj Chakrabarti, *Polarization identities*, arXiv:2204.12014 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Matrix

/-! ### 1. Standard signature and alternating block normal-form matrices -/

section NormalMatrices

/-- Standard `(p, q)` signature diagonal matrix `I_{p,q} = diag(1, ..., 1, -1, ..., -1)` on
`Fin (p + q)` with `+1` at indices `< p` and `-1` at indices `≥ p`. -/
def signatureDiag (R : Type*) [Zero R] [One R] [Neg R] (p q : ℕ) :
    Matrix (Fin (p + q)) (Fin (p + q)) R :=
  Matrix.of fun i j : Fin (p + q) ↦ if i = j then (if (i : ℕ) < p then 1 else -1) else 0

/-- Defining formula for `Matrix.signatureDiag`. -/
theorem signatureDiag_def (R : Type*) [Zero R] [One R] [Neg R] (p q : ℕ) :
    signatureDiag R p q =
      Matrix.of fun i j : Fin (p + q) ↦ if i = j then (if (i : ℕ) < p then 1 else -1) else 0 :=
  (rfl)

/-- Entrywise evaluation of `Matrix.signatureDiag`. -/
@[simp, grind =]
theorem signatureDiag_apply (R : Type*) [Zero R] [One R] [Neg R] (p q : ℕ)
    (i j : Fin (p + q)) :
    signatureDiag R p q i j = if i = j then (if (i : ℕ) < p then 1 else -1) else 0 :=
  (rfl)

/-- Diagonal entry of `Matrix.signatureDiag R p q` at an index `< p`. -/
theorem signatureDiag_apply_lt (R : Type*) [Zero R] [One R] [Neg R] {p q : ℕ}
    {i : Fin (p + q)} (hi : (i : ℕ) < p) : signatureDiag R p q i i = 1 := by simp [hi]

/-- Diagonal entry of `Matrix.signatureDiag R p q` at an index `≥ p`. -/
theorem signatureDiag_apply_ge (R : Type*) [Zero R] [One R] [Neg R] {p q : ℕ}
    {i : Fin (p + q)} (hi : p ≤ (i : ℕ)) : signatureDiag R p q i i = -1 := by simp [not_lt.mpr hi]

/-- Off-diagonal entry of `Matrix.signatureDiag R p q`. -/
theorem signatureDiag_apply_ne (R : Type*) [Zero R] [One R] [Neg R] (p q : ℕ)
    {i j : Fin (p + q)} (hij : i ≠ j) : signatureDiag R p q i j = 0 := by simp [hij]

/-- `Matrix.signatureDiag` is symmetric: `I_{p,q}ᵀ = I_{p,q}`. -/
@[simp, grind =]
theorem transpose_signatureDiag (R : Type*) [Zero R] [One R] [Neg R] (p q : ℕ) :
    (signatureDiag R p q)ᵀ = signatureDiag R p q := by
  ext i j; by_cases hij : i = j <;> [subst hij; simp [transpose_apply, hij, Ne.symm hij]]; simp

/-- `Matrix.signatureDiag` is Hermitian: `I_{p,q}ᴴ = I_{p,q}`. -/
@[simp, grind =]
theorem conjTranspose_signatureDiag (R : Type*) [Ring R] [StarRing R] (p q : ℕ) :
    (signatureDiag R p q)ᴴ = signatureDiag R p q := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp only [conjTranspose_apply, signatureDiag_apply, ↓reduceIte]; split_ifs <;> simp
  · simp [conjTranspose_apply, hij, Ne.symm hij]

/-- `Matrix.signatureDiag` squares to the identity matrix: `I_{p,q} * I_{p,q} = 1`. -/
@[simp, grind =]
theorem signatureDiag_mul_self (R : Type*) [Ring R] (p q : ℕ) :
    signatureDiag R p q * signatureDiag R p q = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i
    (fun k _ hki ↦ by simp [hki.symm]) (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
  by_cases hij : i = j <;> [subst hij; simp [hij]]
  by_cases hi : (i : ℕ) < p <;> simp [hi]

/-- `Matrix.signatureDiag R p q` bundled as a unit in `GL_{p+q}(R)` with inverse itself. -/
def signatureUnit (R : Type*) [Ring R] (p q : ℕ) :
    (Matrix (Fin (p + q)) (Fin (p + q)) R)ˣ :=
  ⟨signatureDiag R p q, signatureDiag R p q,
    signatureDiag_mul_self R p q, signatureDiag_mul_self R p q⟩

/-- Underlying matrix of `Matrix.signatureUnit R p q`. -/
@[simp, grind =]
theorem val_signatureUnit (R : Type*) [Ring R] (p q : ℕ) :
    (signatureUnit R p q).val = signatureDiag R p q := (rfl)

/-- Underlying matrix of `(Matrix.signatureUnit R p q)⁻¹`. -/
@[simp, grind =]
theorem val_inv_signatureUnit (R : Type*) [Ring R] (p q : ℕ) :
    (signatureUnit R p q)⁻¹.val = signatureDiag R p q := (rfl)

/-- Entrywise ring homomorphisms preserve `Matrix.signatureDiag`. -/
@[simp, grind =]
theorem signatureDiag_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (p q : ℕ) :
    (signatureDiag R p q).map f = signatureDiag S p q := by
  ext i j; simp only [Matrix.map_apply, signatureDiag_apply]; split_ifs <;> simp

/-- Standard `2m × 2m` alternating block-diagonal matrix `diag(J_1, ..., J_1)` on `Fin (2 * m)`,
where `J_1 = [[0, -1], [1, 0]]`. -/
def altBlockMatrix (R : Type*) [Ring R] (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun i j : Fin (2 * m) ↦
    if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then -1
    else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then 1
    else 0

/-- Defining formula for `Matrix.altBlockMatrix`. -/
theorem altBlockMatrix_def (R : Type*) [Ring R] (m : ℕ) :
    altBlockMatrix R m = Matrix.of fun i j : Fin (2 * m) ↦
      if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then -1
      else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then 1
      else 0 := (rfl)

/-- Entrywise evaluation of `Matrix.altBlockMatrix`. -/
@[simp, grind =]
theorem altBlockMatrix_apply (R : Type*) [Ring R] (m : ℕ) (i j : Fin (2 * m)) :
    altBlockMatrix R m i j =
      if (i : ℕ) % 2 = 0 ∧ (j : ℕ) = (i : ℕ) + 1 then -1
      else if (j : ℕ) % 2 = 0 ∧ (i : ℕ) = (j : ℕ) + 1 then 1
      else 0 := (rfl)

/-- `Matrix.altBlockMatrix R m` is skew-symmetric: `J_mᵀ = -J_m`. -/
@[simp, grind =]
theorem altBlockMatrix_transpose (R : Type*) [Ring R] (m : ℕ) :
    (altBlockMatrix R m)ᵀ = -altBlockMatrix R m := by
  ext i j; simp only [transpose_apply, Matrix.neg_apply, altBlockMatrix_apply]
  split_ifs <;> first | omega | simp

private def altPartner {m : ℕ} (i : Fin (2 * m)) : Fin (2 * m) :=
  if h : (i : ℕ) % 2 = 0 then ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
  else ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩

private lemma altBlockMatrix_apply_eq_zero_of_ne {R : Type*} [Ring R] {m : ℕ}
    {i k : Fin (2 * m)} (hk : k ≠ altPartner i) : altBlockMatrix R m i k = 0 := by
  simp only [altBlockMatrix_apply, altPartner] at hk ⊢
  by_cases hi : (i : ℕ) % 2 = 0
  · simp only [hi, ↓reduceDIte] at hk
    split_ifs with h1 <;> [exact (hk (Fin.ext h1.2)).elim; omega; rfl]
  · simp only [hi, ↓reduceDIte] at hk
    split_ifs with h1 h2 <;> [omega; exact (hk (Fin.ext (by dsimp; omega))).elim; rfl]

private lemma altBlockMatrix_partner_apply_eq_zero {R : Type*} [Ring R] {m : ℕ}
    {i j : Fin (2 * m)} (hij : i ≠ j) : altBlockMatrix R m (altPartner i) j = 0 := by
  have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  by_cases hi : (i : ℕ) % 2 = 0
  · have hp : (altPartner i : ℕ) = (i : ℕ) + 1 := by simp [altPartner, hi]
    simp only [altBlockMatrix_apply, hp]; split_ifs <;> first | rfl | omega
  · have hp : (altPartner i : ℕ) = (i : ℕ) - 1 := by simp [altPartner, hi]
    simp only [altBlockMatrix_apply, hp]; split_ifs <;> first | rfl | omega

/-- `Matrix.altBlockMatrix R m` squares to `-1`: `J_m * J_m = -I_{2m}`. -/
@[simp, grind =]
theorem altBlockMatrix_mul_self (R : Type*) [Ring R] (m : ℕ) :
    altBlockMatrix R m * altBlockMatrix R m = -1 := by
  ext i j; simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (altPartner i)
    (fun k _ hk ↦ by rw [altBlockMatrix_apply_eq_zero_of_ne hk, zero_mul])
    (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
  by_cases hij : i = j
  · subst hij; by_cases hi : (i : ℕ) % 2 = 0
    · have hmod : ((i : ℕ) + 1) % 2 ≠ 0 := by omega
      simp [altPartner, hi, hmod]
    · have h1 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
      have h2 : ((i : ℕ) - 1) % 2 = 0 := by omega
      simp [altPartner, hi, h1, h2]
  · rw [altBlockMatrix_partner_apply_eq_zero hij, mul_zero]; simp [hij]

/-- `Matrix.altBlockMatrix R m` bundled as a unit in `GL_{2m}(R)` with inverse `-J_m`. -/
def altBlockMatrixUnit (R : Type*) [Ring R] (m : ℕ) :
    (Matrix (Fin (2 * m)) (Fin (2 * m)) R)ˣ :=
  ⟨altBlockMatrix R m, -altBlockMatrix R m,
    by rw [mul_neg, altBlockMatrix_mul_self, neg_neg],
    by rw [neg_mul, altBlockMatrix_mul_self, neg_neg]⟩

/-- Underlying matrix of `Matrix.altBlockMatrixUnit R m`. -/
@[simp, grind =]
theorem val_altBlockMatrixUnit (R : Type*) [Ring R] (m : ℕ) :
    (altBlockMatrixUnit R m).val = altBlockMatrix R m := (rfl)

/-- Underlying matrix of `(Matrix.altBlockMatrixUnit R m)⁻¹`. -/
@[simp, grind =]
theorem val_inv_altBlockMatrixUnit (R : Type*) [Ring R] (m : ℕ) :
    (altBlockMatrixUnit R m)⁻¹.val = -altBlockMatrix R m := (rfl)

/-- Entrywise ring homomorphisms preserve `Matrix.altBlockMatrix`. -/
@[simp, grind =]
theorem altBlockMatrix_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (m : ℕ) :
    (altBlockMatrix R m).map f = altBlockMatrix S m := by
  ext i j; simp only [Matrix.map_apply, altBlockMatrix_apply]; split_ifs <;> simp

end NormalMatrices

section PermHelpers

private def permCongrMatrix {α β : Type*} [DecidableEq β] (R : Type*) [Zero R] [One R]
    (e : α ≃ β) : Matrix β α R :=
  Matrix.of fun i j ↦ if i = e j then 1 else 0

private lemma permCongrMatrix_transpose_eq_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Type*) [Zero R] [One R] (e : α ≃ β) :
    (permCongrMatrix R e)ᵀ = permCongrMatrix R e.symm := by
  ext j i; simp only [transpose_apply, permCongrMatrix, of_apply]
  by_cases h1 : i = e j <;> by_cases h2 : j = e.symm i
  · have ha : (if i = e j then (1 : R) else 0) = 1 := by simp [h1]
    have hb : (if j = e.symm i then (1 : R) else 0) = 1 := by simp [h2]
    rw [ha, hb]
  · exact (h2 (e.symm_apply_eq.mpr h1).symm).elim
  · exact (h1 (e.symm_apply_eq.mp h2.symm)).elim
  · have ha : (if i = e j then (1 : R) else 0) = 0 := by simp [h1]
    have hb : (if j = e.symm i then (1 : R) else 0) = 0 := by simp [h2]
    rw [ha, hb]

private lemma permCongrMatrix_conjTranspose_eq_symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : Type*) [NonAssocSemiring R] [StarRing R] (e : α ≃ β) :
    (permCongrMatrix R e)ᴴ = permCongrMatrix R e.symm := by
  ext j i
  have htr := congr_fun₂ (permCongrMatrix_transpose_eq_symm R e) j i
  simp only [transpose_apply] at htr
  rw [conjTranspose_apply, htr]
  simp only [permCongrMatrix, of_apply]; split_ifs <;> simp

private lemma permCongrMatrix_mul_symm {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (R : Type*) [NonAssocSemiring R] (e : α ≃ β) :
    permCongrMatrix R e * permCongrMatrix R e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (e.symm i)
    (fun k _ hk ↦ by simp [permCongrMatrix, show i ≠ e k from fun h ↦ hk
      (e.symm_apply_eq.mpr h).symm]) (fun hk ↦ (hk (Finset.mem_univ _)).elim)]
  by_cases hij : i = j <;> [subst hij; simp [permCongrMatrix, hij, e.symm.injective.ne hij]]
  simp [permCongrMatrix]

private def permCongrUnit {α : Type*} [Fintype α] [DecidableEq α] (R : Type*) [Ring R]
    (e : α ≃ α) : (Matrix α α R)ˣ :=
  ⟨permCongrMatrix R e, permCongrMatrix R e.symm,
    permCongrMatrix_mul_symm R e, permCongrMatrix_mul_symm R e.symm⟩

private lemma permCongrMatrix_mul_mul_transpose {α β : Type*} [Fintype α]
    [DecidableEq β] (R : Type*) [Ring R] (e : α ≃ β) (M : Matrix α α R) :
    permCongrMatrix R e * M * (permCongrMatrix R e)ᵀ = Matrix.reindex e e M := by
  classical
  ext i j; simp_rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (e.symm j) (fun b _ hb ↦ by
      simp [permCongrMatrix, show j ≠ e b from fun h ↦ hb (e.symm_apply_eq.mpr h).symm])
      (fun hb ↦ (hb (Finset.mem_univ _)).elim),
    Finset.sum_eq_single (e.symm i) (fun a _ ha ↦ by
      simp [permCongrMatrix, show i ≠ e a from fun h ↦ ha (e.symm_apply_eq.mpr h).symm])
      (fun ha ↦ (ha (Finset.mem_univ _)).elim)]
  simp [permCongrMatrix, reindex_apply]

private lemma permCongrUnit_mul_mul_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (R : Type*) [Ring R] [StarRing R] (e : α ≃ α) (M : Matrix α α R) :
    (permCongrUnit R e).val * M * (permCongrUnit R e).valᴴ = Matrix.reindex e e M := by
  have hct : (permCongrUnit R e).valᴴ = (permCongrUnit R e).valᵀ := by
    change (permCongrMatrix R e)ᴴ = (permCongrMatrix R e)ᵀ
    rw [permCongrMatrix_conjTranspose_eq_symm, permCongrMatrix_transpose_eq_symm]
  rw [hct]; exact permCongrMatrix_mul_mul_transpose R e M

private def blockSwapEquiv (p q : ℕ) : Fin (p + q) ≃ Fin (p + q) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumComm (Fin p) (Fin q)).trans (finSumFinEquiv.trans (finCongr (Nat.add_comm q p))))

private lemma blockSwapEquiv_symm_lt {p q : ℕ} (i : Fin (p + q)) :
    ((blockSwapEquiv p q).symm i : ℕ) < p ↔ q ≤ (i : ℕ) := by
  have h1 : (blockSwapEquiv p q).symm = ((finCongr (Nat.add_comm q p)).symm.trans
      finSumFinEquiv.symm).trans ((Equiv.sumComm (Fin p) (Fin q)).symm.trans finSumFinEquiv) := rfl
  rw [h1]; dsimp only [Equiv.trans_apply, Equiv.sumComm_symm]
  cases h : finSumFinEquiv.symm ((finCongr (Nat.add_comm q p)).symm i) with
  | inl a =>
    have ha : (i : ℕ) = (a : ℕ) := by
      have h' := congrArg Fin.val
        (finSumFinEquiv.apply_symm_apply ((finCongr (Nat.add_comm q p)).symm i))
      rw [h] at h'; simpa using h'.symm
    simp only [Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
  | inr b =>
    have hb : (i : ℕ) = q + (b : ℕ) := by
      have h' := congrArg Fin.val
        (finSumFinEquiv.apply_symm_apply ((finCongr (Nat.add_comm q p)).symm i))
      rw [h] at h'; simpa using h'.symm
    simp only [Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left, Fin.val_castAdd]; omega

private lemma neg_signatureDiag_perm_congr {R : Type*} [Ring R] {n p q : ℕ}
    (e : Fin (p + q) ≃ Fin n) :
    ∃ Q : (Matrix (Fin n) (Fin n) R)ˣ,
      (∀ (i j : Fin n), Q.val i j = 0 ∨ Q.val i j = 1) ∧
      Q.val * (-((signatureDiag R p q).reindex e e)) * Q.valᵀ =
        (signatureDiag R q p).reindex ((finCongr (Nat.add_comm q p)).trans e)
          ((finCongr (Nat.add_comm q p)).trans e) := by
  let P := permCongrUnit R (blockSwapEquiv p q)
  let Q : (Matrix (Fin n) (Fin n) R)ˣ :=
    ⟨P.val.reindex e e, P⁻¹.val.reindex e e,
      by rw [reindex_apply, reindex_apply, submatrix_mul_equiv _ _ _ e.symm]; simp,
      by rw [reindex_apply, reindex_apply, submatrix_mul_equiv _ _ _ e.symm]; simp⟩
  have hP : P.val * (-signatureDiag R p q) * P.valᵀ = (signatureDiag R q p).reindex
      (finCongr (Nat.add_comm q p)) (finCongr (Nat.add_comm q p)) := by
    change permCongrMatrix R (blockSwapEquiv p q) * (-signatureDiag R p q) *
        (permCongrMatrix R (blockSwapEquiv p q))ᵀ = _
    rw [permCongrMatrix_mul_mul_transpose]
    ext i j
    simp only [reindex_apply, submatrix_apply, Matrix.neg_apply, signatureDiag_apply, finCongr,
      Equiv.coe_fn_symm_mk, Fin.val_cast]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi : (i : ℕ) < q
      · have hlt : ¬ ((blockSwapEquiv p q).symm i : ℕ) < p := by
          rw [blockSwapEquiv_symm_lt]; omega
        simp [hi, hlt]
      · have hlt : ((blockSwapEquiv p q).symm i : ℕ) < p := by
          rw [blockSwapEquiv_symm_lt]; omega
        simp [hi, hlt]
    · simp [hij]
  refine ⟨Q, fun i j ↦ ?_, ?_⟩
  · simp only [Q, P, reindex_apply, submatrix_apply, permCongrUnit, permCongrMatrix, of_apply]
    split_ifs <;> [right; left] <;> rfl
  · have h1 : Q.val * (-((signatureDiag R p q).reindex e e)) * Q.valᵀ =
        (P.val * (-signatureDiag R p q) * P.valᵀ).reindex e e := by
      change (P.val.reindex e e) * (-((signatureDiag R p q).reindex e e)) * (P.val.reindex e e)ᵀ =
          (P.val * (-signatureDiag R p q) * P.valᵀ).reindex e e
      rw [reindex_apply, reindex_apply, reindex_apply, transpose_submatrix]
      have hneg_sub : -(signatureDiag R p q).submatrix e.symm e.symm =
          (-signatureDiag R p q).submatrix e.symm e.symm := rfl
      rw [hneg_sub, submatrix_mul_equiv _ _ _ e.symm, submatrix_mul_equiv _ _ _ e.symm]
    rw [h1, hP]; ext i j; simp [reindex_apply]

end PermHelpers

section SymplecticAltCongruence

private def altInterleaveEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun := Sum.elim (fun i ↦ ⟨2 * i.val, by omega⟩) (fun i ↦ ⟨2 * i.val + 1, by omega⟩)
  invFun j := if h : j.val % 2 =
      0 then Sum.inl ⟨j.val / 2, by omega⟩ else Sum.inr ⟨j.val / 2, by omega⟩
  left_inv s := by rcases s with i | i <;> [simp; (simp [Fin.ext_iff]; omega)]
  right_inv j := by
    by_cases h : j.val % 2 = 0 <;>
      [simp only [h, ↓reduceDIte, Sum.elim_inl]; simp only [h, ↓reduceDIte, Sum.elim_inr]] <;>
      exact Fin.ext (by dsimp; omega)

private def symplecticAltEquiv (m : ℕ) : Fin (2 * m) ≃ Fin (2 * m) :=
  (PaperLib.Matrix.symplecticBlockEquiv m).symm.trans
    ((Equiv.sumComm (Fin m) (Fin m)).trans (altInterleaveEquiv m))

/-- Explicit permutation congruence between `PaperLib.Matrix.symplecticMatrix R m` and
`Matrix.altBlockMatrix R m`. -/
theorem exists_perm_congr_symplecticMatrix_eq_altBlockMatrix (R : Type*) [Ring R] (m : ℕ) :
    ∃ P : Matrix (Fin (2 * m)) (Fin (2 * m)) R,
      IsUnit P ∧ P * PaperLib.Matrix.symplecticMatrix R m * Pᵀ = altBlockMatrix R m := by
  refine ⟨(permCongrUnit R (symplecticAltEquiv m)).val,
    (permCongrUnit R (symplecticAltEquiv m)).isUnit, ?_⟩
  change permCongrMatrix R (symplecticAltEquiv m) * PaperLib.Matrix.symplecticMatrix R m *
      (permCongrMatrix R (symplecticAltEquiv m))ᵀ = altBlockMatrix R m
  rw [permCongrMatrix_mul_mul_transpose]
  ext i j
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  rw [reindex_apply, submatrix_apply, PaperLib.Matrix.symplecticMatrix_def, reindex_apply,
    submatrix_apply]
  have hcancel (x : Fin (2 * m)) :
      (PaperLib.Matrix.symplecticBlockEquiv m).symm ((symplecticAltEquiv m).symm x) =
        (Equiv.sumComm (Fin m) (Fin m)).symm ((altInterleaveEquiv m).symm x) := by
    simp [symplecticAltEquiv]
  rw [hcancel i, hcancel j]
  by_cases hi : (i : ℕ) % 2 = 0 <;> by_cases hj : (j : ℕ) % 2 = 0 <;>
    simp only [altInterleaveEquiv, Equiv.coe_fn_symm_mk, hi, hj, ↓reduceDIte,
      Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply, altBlockMatrix_apply]
  · have h1 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
    have h2 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    simp [h1, h2]
  · have hfin : (⟨(i : ℕ) / 2, by omega⟩ : Fin m) = ⟨(j : ℕ) / 2, by omega⟩ ↔
        (j : ℕ) = (i : ℕ) + 1 := by simp [Fin.ext_iff]; omega
    by_cases hij : (j : ℕ) = (i : ℕ) + 1
    · have heq := hfin.mpr hij
      rw [heq]; simp [hij]
    · have hne : (⟨(i : ℕ) / 2, by omega⟩ : Fin m) ≠ ⟨(j : ℕ) / 2, by omega⟩ :=
        fun h ↦ hij (hfin.mp h)
      simp [hne, hij]
  · have hfin : (⟨(i : ℕ) / 2, by omega⟩ : Fin m) = ⟨(j : ℕ) / 2, by omega⟩ ↔
        (i : ℕ) = (j : ℕ) + 1 := by simp [Fin.ext_iff]; omega
    by_cases hij : (i : ℕ) = (j : ℕ) + 1
    · have heq := hfin.mpr hij
      rw [heq]; simp [hij]
    · have hne : (⟨(i : ℕ) / 2, by omega⟩ : Fin m) ≠ ⟨(j : ℕ) / 2, by omega⟩ :=
        fun h ↦ hij (hfin.mp h)
      simp [hne, hij]
  · have h1 : (i : ℕ) ≠ (j : ℕ) + 1 := by omega
    have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := by omega
    simp [h1, h2]

end SymplecticAltCongruence

/-! ### 2. Complex symmetric congruence -/

section ComplexSymmetric

private lemma quadraticForm_toMatrix'_toQuadraticForm' {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    [Invertible (2 : 𝕜)] {A : Matrix (Fin n) (Fin n) 𝕜} (hA : Aᵀ = A) :
    A.toQuadraticForm'.toMatrix' = A := by
  rw [QuadraticForm.toMatrix', Matrix.toQuadraticForm']
  have hsym : ∀ x y : Fin n → 𝕜,
      (Matrix.toLinearMap₂' 𝕜 A) x y = (Matrix.toLinearMap₂' 𝕜 A) y x := by
    intro x y
    rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', dotProduct_comm,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]
  rw [QuadraticMap.associated_left_inverse 𝕜 hsym]
  exact LinearMap.BilinForm.toMatrix'_toBilin' A

private lemma separatingLeft_toQuadraticForm'_of_isUnit {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) (hAs : Aᵀ = A) :
    (QuadraticMap.associated A.toQuadraticForm').SeparatingLeft := by
  have hnd : (Matrix.toBilin' A).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hassoc : QuadraticMap.associated A.toQuadraticForm' = Matrix.toBilin' A := by
    rw [← Matrix.toBilin'_toMatrix' (QuadraticMap.associated A.toQuadraticForm')]
    change Matrix.toBilin' A.toQuadraticForm'.toMatrix' = Matrix.toBilin' A
    rw [quadraticForm_toMatrix'_toQuadraticForm' hAs]
  rw [hassoc]; exact hnd.1

/-- **Complex symmetric congruence**: every invertible complex symmetric matrix `U` (`Uᵀ = U`)
is congruent to the identity matrix (`W * U * Wᵀ = 1`). Holds for all `n : ℕ`, including
`n = 0`. -/
theorem exists_unit_mul_mul_transpose_eq_one_complex {n : ℕ}
    {U : (Matrix (Fin n) (Fin n) ℂ)ˣ} (hU : U.valᵀ = U.val) :
    ∃ W : (Matrix (Fin n) (Fin n) ℂ)ˣ, W.val * U.val * W.valᵀ = 1 := by
  let Q₁ := U.val.toQuadraticForm'
  let Q₂ := (1 : Matrix (Fin n) (Fin n) ℂ).toQuadraticForm'
  obtain ⟨e⟩ := QuadraticForm.equivalent_of_isAlgClosed Q₂ Q₁
    (separatingLeft_toQuadraticForm'_of_isUnit isUnit_one Matrix.transpose_one)
    (separatingLeft_toQuadraticForm'_of_isUnit U.isUnit hU)
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := e.toLinearEquiv
  let M := LinearMap.toMatrix' (f : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ)
  let M' := LinearMap.toMatrix' (f.symm : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ)
  have hMM' : M * M' = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, f.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hM'M : M' * M = 1 := by
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, f.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  refine ⟨⟨Mᵀ, M'ᵀ, by rw [← transpose_mul, hM'M, transpose_one],
    by rw [← transpose_mul, hMM', transpose_one]⟩, ?_⟩
  have hcomp : Q₁.comp (f : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) = Q₂ := by ext x; exact e.map_app x
  have hmat := congrArg QuadraticForm.toMatrix' hcomp
  rw [QuadraticForm.toMatrix'_comp, quadraticForm_toMatrix'_toQuadraticForm' hU,
    quadraticForm_toMatrix'_toQuadraticForm' Matrix.transpose_one] at hmat
  simpa [M] using hmat

end ComplexSymmetric

/-! ### 3. Alternating and skew-symmetric congruence -/

section SkewSymmetric

private lemma isAlt_toBilin'_of_transpose_eq_neg {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0)
    {n : ℕ} {U : Matrix (Fin n) (Fin n) 𝕜} (hU : Uᵀ = -U) : (Matrix.toBilin' U).IsAlt := by
  intro x
  have hskew : x ⬝ᵥ U *ᵥ x = -(x ⬝ᵥ U *ᵥ x) := by
    calc x ⬝ᵥ U *ᵥ x = (x ᵥ* U) ⬝ᵥ x := by rw [dotProduct_mulVec]
      _ = (Uᵀ *ᵥ x) ⬝ᵥ x := by rw [← mulVec_transpose]
      _ = -(x ⬝ᵥ U *ᵥ x) := by rw [hU, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hadd : (2 : 𝕜) * (x ⬝ᵥ U *ᵥ x) = 0 := by
    rw [two_mul]; nth_rewrite 1 [hskew]; exact neg_add_cancel _
  rw [Matrix.toBilin'_apply']; exact (mul_eq_zero.mp hadd).resolve_left h2

/-- Any invertible skew-symmetric matrix over a field with `(2 : 𝕜) ≠ 0` has even size. -/
theorem even_of_unit_transpose_eq_neg {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) {n : ℕ}
    {U : (Matrix (Fin n) (Fin n) 𝕜)ˣ} (hU : U.valᵀ = -U.val) : Even n := by
  have hnd : (Matrix.toBilin' U.val).Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' U.val
      ((Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit).ne_zero
  simpa [Module.finrank_fin_fun] using (isAlt_toBilin'_of_transpose_eq_neg h2 hU).even_finrank hnd

/-- **Alternating / skew-symmetric congruence**: given any equivalence `e : Fin n ≃ Fin (2 * m)`,
any invertible skew-symmetric matrix `U : (Matrix (Fin n) (Fin n) 𝕜)ˣ` over a field with
`(2 : 𝕜) ≠ 0` is congruent to `Matrix.altBlockMatrix 𝕜 m`. -/
theorem exists_unit_mul_reindex_mul_transpose_eq_altBlockMatrix {𝕜 : Type*} [Field 𝕜]
    (h2 : (2 : 𝕜) ≠ 0) {n m : ℕ} (e : Fin n ≃ Fin (2 * m))
    {U : (Matrix (Fin n) (Fin n) 𝕜)ˣ} (hU : U.valᵀ = -U.val) :
    ∃ W : (Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜)ˣ,
      W.val * Matrix.reindex e e U.val * W.valᵀ = altBlockMatrix 𝕜 m := by
  let B := Matrix.toBilin' U.val
  have hnd : B.Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' U.val
      ((Matrix.isUnit_iff_isUnit_det U.val).mp U.isUnit).ne_zero
  obtain ⟨m', b, hb⟩ := (isAlt_toBilin'_of_transpose_eq_neg h2 hU).exists_basis_toMatrix_eq_J hnd
  have hm' : m' = m := by
    have hcard : Fintype.card (Fin m' ⊕ Fin m') = Fintype.card (Fin (2 * m)) := by
      rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun, Fintype.card_fin]
      simpa using Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  subst m'
  let τ := (Equiv.sumComm (Fin m) (Fin m)).trans (PaperLib.Matrix.symplecticBlockEquiv m)
  let b₀ := (Pi.basisFun 𝕜 (Fin n)).reindex e
  let b₁ := b.reindex τ
  have hb₀ : B.toMatrix b₀ = Matrix.reindex e e U.val := by
    ext i j; simp [b₀, B, LinearMap.BilinForm.toMatrix_apply, Matrix.reindex_apply]
  have hb₁ : B.toMatrix b₁ = PaperLib.Matrix.symplecticMatrix 𝕜 m := by
    ext i j; have hij := congr_fun₂ hb (τ.symm i) (τ.symm j)
    rw [LinearMap.BilinForm.toMatrix_apply] at hij
    rw [LinearMap.BilinForm.toMatrix_apply, Module.Basis.reindex_apply,
      Module.Basis.reindex_apply, hij]
    simp only [τ, Equiv.symm_trans_apply, Equiv.sumComm_symm, Equiv.sumComm_apply,
      PaperLib.Matrix.symplecticMatrix_def, reindex_apply, submatrix_apply]
    rcases (PaperLib.Matrix.symplecticBlockEquiv m).symm i with a | a <;>
      rcases (PaperLib.Matrix.symplecticBlockEquiv m).symm j with c | c <;> simp [Matrix.J]
  have hbase := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b₀ b₁ B
  rw [hb₀, hb₁] at hbase
  let _ : Invertible (b₀.toMatrix b₁) := Module.Basis.invertibleToMatrix b₀ b₁
  let W₀ : (Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜)ˣ := ⟨(b₀.toMatrix b₁)ᵀ, (⅟(b₀.toMatrix b₁))ᵀ,
    by rw [← transpose_mul, invOf_mul_self, transpose_one],
    by rw [← transpose_mul, mul_invOf_self, transpose_one]⟩
  obtain ⟨P, hP_unit, hP_eq⟩ := exists_perm_congr_symplecticMatrix_eq_altBlockMatrix 𝕜 m
  refine ⟨hP_unit.unit * W₀, ?_⟩
  calc (hP_unit.unit * W₀).val * Matrix.reindex e e U.val * (hP_unit.unit * W₀).valᵀ
    _ = P * (W₀.val * Matrix.reindex e e U.val * W₀.valᵀ) * Pᵀ := by
          simp [transpose_mul, Matrix.mul_assoc]
    _ = P * PaperLib.Matrix.symplecticMatrix 𝕜 m * Pᵀ := by
          rw [show W₀.val * _ * W₀.valᵀ = _ from hbase]
    _ = altBlockMatrix 𝕜 m := hP_eq

/-- Existential form of alternating / skew-symmetric congruence over `(2 : 𝕜) ≠ 0`. -/
theorem exists_even_unit_mul_reindex_mul_transpose_eq_altBlockMatrix {𝕜 : Type*} [Field 𝕜]
    (h2 : (2 : 𝕜) ≠ 0) {n : ℕ} {U : (Matrix (Fin n) (Fin n) 𝕜)ˣ} (hU : U.valᵀ = -U.val) :
    ∃ (m : ℕ) (e : Fin n ≃ Fin (2 * m)) (W : (Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜)ˣ),
      W.val * Matrix.reindex e e U.val * W.valᵀ = altBlockMatrix 𝕜 m := by
  obtain ⟨m, hm⟩ := even_of_unit_transpose_eq_neg h2 hU
  let e : Fin n ≃ Fin (2 * m) := finCongr (by omega)
  obtain ⟨W, hW⟩ := exists_unit_mul_reindex_mul_transpose_eq_altBlockMatrix h2 e hU
  exact ⟨m, e, W, hW⟩

/-- Direct alternating congruence on `Fin (2 * m)` without reindexing. -/
theorem exists_unit_mul_mul_transpose_eq_altBlockMatrix {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0)
    {m : ℕ} {U : (Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜)ˣ} (hU : U.valᵀ = -U.val) :
    ∃ W : (Matrix (Fin (2 * m)) (Fin (2 * m)) 𝕜)ˣ, W.val * U.val * W.valᵀ = altBlockMatrix 𝕜 m := by
  simpa using
    exists_unit_mul_reindex_mul_transpose_eq_altBlockMatrix h2 (Equiv.refl (Fin (2 * m))) hU

end SkewSymmetric

/-! ### 4. Sylvester's law of inertia over ℝ, ℂ, and ℍ (existence and uniqueness) -/

section SylvesterExistence

private lemma diagonal_entry_ne_zero_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [Ring R] [Nontrivial R] {d : n → R} (hd : IsUnit (diagonal d)) (i : n) :
    d i ≠ 0 := by
  intro h0
  obtain ⟨u, hu⟩ := hd
  have hcol : u.val *ᵥ Pi.single i (1 : R) = 0 := by
    ext j; rw [Matrix.mulVec_single_one, col_apply, hu]
    by_cases hji : j = i
    · subst hji; simp [h0]
    · simp [hji]
  have h1 : (u⁻¹.val * u.val) *ᵥ Pi.single i (1 : R) = 0 := by
    rw [← Matrix.mulVec_mulVec, hcol, Matrix.mulVec_zero]
  rw [u.inv_mul, Matrix.one_mulVec] at h1
  simpa using congrFun h1 i

private noncomputable def realDiagUnit {R : Type*} [Ring R] [Algebra ℝ R] {n : ℕ}
    (r : Fin n → ℝ) (hr : ∀ i, r i ≠ 0) : (Matrix (Fin n) (Fin n) R)ˣ :=
  ⟨diagonal (fun i ↦ algebraMap ℝ R (r i)), diagonal (fun i ↦ algebraMap ℝ R (r i)⁻¹),
    by rw [diagonal_mul_diagonal]; apply Matrix.ext; intro i j; by_cases h : i = j
       · subst h; simp [← map_mul, mul_inv_cancel₀ (hr i)]
       · simp [h],
    by rw [diagonal_mul_diagonal]; apply Matrix.ext; intro i j; by_cases h : i = j
       · subst h; simp [← map_mul, inv_mul_cancel₀ (hr i)]
       · simp [h]⟩

private lemma realDiagUnit_conjTranspose {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] {n : ℕ}
    (hcoe_star : ∀ t : ℝ, star (algebraMap ℝ R t) = algebraMap ℝ R t)
    (r : Fin n → ℝ) (hr : ∀ i, r i ≠ 0) :
    (realDiagUnit (R := R) r hr).valᴴ = (realDiagUnit (R := R) r hr).val := by
  apply Matrix.ext; intro i j; by_cases h : i = j
  · subst h; simp [realDiagUnit, hcoe_star]
  · simp [realDiagUnit, h, Ne.symm h]

private lemma signature_from_diagonal_real {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R]
    [Nontrivial R] {n : ℕ} (hcoe_star : ∀ r : ℝ, star (algebraMap ℝ R r) = algebraMap ℝ R r)
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnit A) {V : Matrix (Fin n) (Fin n) R}
    (hVV : Vᴴ * V = 1) (hVV' : V * Vᴴ = 1) {d : Fin n → ℝ}
    (hdiag : Vᴴ * A * V = diagonal (fun i ↦ algebraMap ℝ R (d i))) :
    ∃ (p q : ℕ) (h : p + q = n) (W : (Matrix (Fin n) (Fin n) R)ˣ),
      W.val * A * W.valᴴ = (signatureDiag R p q).reindex (finCongr h) (finCongr h) := by
  let D := diagonal (fun i ↦ algebraMap ℝ R (d i))
  have hDu' : IsUnit (Vᴴ * A * V) := (isUnit_iff_exists.mpr ⟨V, hVV, hVV'⟩).mul hA |>.mul
    (isUnit_iff_exists.mpr ⟨Vᴴ, hVV', hVV⟩)
  have hDu : IsUnit D := by simpa only [D, ← hdiag] using hDu'
  have hd_ne : ∀ i : Fin n, d i ≠ 0 := fun i hi ↦
    diagonal_entry_ne_zero_of_isUnit hDu i (by simp [hi])
  let P_pos : Fin n → Prop := fun i ↦ 0 < d i
  classical
  let p := Fintype.card {i : Fin n // P_pos i}
  let q := Fintype.card {i : Fin n // ¬ P_pos i}
  have hpq : p + q = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl P_pos), Fintype.card_fin]
  let σ : Fin n ≃ Fin (p + q) := (Equiv.sumCompl P_pos).symm.trans
    ((Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _)).trans finSumFinEquiv)
  have hσ_lt (i : Fin n) : (σ i : ℕ) < p ↔ 0 < d i := by
    dsimp only [σ, Equiv.trans_apply]
    rcases hi : (Equiv.sumCompl P_pos).symm i with ⟨a, ha⟩ | ⟨a, ha⟩
    · have h_app := (Equiv.sumCompl P_pos).apply_symm_apply i
      rw [hi] at h_app; have hia : i = a := h_app.symm; subst hia
      simp only [Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left,
        Fin.val_castAdd, P_pos]
      exact ⟨fun _ ↦ ha, fun _ ↦ Fin.isLt _⟩
    · have h_app := (Equiv.sumCompl P_pos).apply_symm_apply i
      rw [hi] at h_app; have hia : i = a := h_app.symm; subst hia
      simp only [Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
        Fin.val_natAdd, P_pos]
      exact ⟨fun h ↦ False.elim (Nat.not_le_of_lt h (Nat.le_add_right _ _)), fun h ↦ (ha h).elim⟩
  let s : Fin n → ℝ := fun i ↦ (Real.sqrt |d i|)⁻¹
  have hs_ne (i : Fin n) : s i ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (abs_pos.mpr (hd_ne i))).ne'
  let Ds_u := realDiagUnit (R := R) s hs_ne
  have hDs_prod : Ds_u.val * D * Ds_u.valᴴ =
      diagonal (fun i ↦ if 0 < d i then (1 : R) else -1) := by
    rw [realDiagUnit_conjTranspose hcoe_star s hs_ne]; change diagonal _ * D * diagonal _ = _
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp only [diagonal_apply_eq, ← map_mul]
      have hsq : s i * d i * s i = if 0 < d i then 1 else -1 := by
        by_cases hp : 0 < d i
        · simp only [hp, ↓reduceIte, s, abs_of_pos hp]
          rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
        · have hneg : d i < 0 := lt_of_le_of_ne (not_lt.mp hp) (hd_ne i)
          simp only [hp, ↓reduceIte, s, abs_of_neg hneg]
          rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (by linarith)]
          calc (-d i)⁻¹ * d i = -((-d i)⁻¹ * (-d i)) := by ring
            _ = -1 := by rw [inv_mul_cancel₀ (by linarith)]
      rw [hsq]; split_ifs <;> simp
    · simp [hij]
  let e : Fin n ≃ Fin n := σ.trans (finCongr hpq)
  let W : (Matrix (Fin n) (Fin n) R)ˣ := permCongrUnit R e * Ds_u * ⟨Vᴴ, V, hVV, hVV'⟩
  refine ⟨p, q, hpq, W, ?_⟩
  have hW_mul : W.val * A * W.valᴴ =
      (permCongrUnit R e).val * (Ds_u.val * (Vᴴ * A * V) * Ds_u.valᴴ) *
          (permCongrUnit R e).valᴴ := by
    simp only [W, Units.val_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hW_mul, hdiag, show diagonal (fun i ↦ algebraMap ℝ R (d i)) = D from rfl, hDs_prod,
    permCongrUnit_mul_mul_conjTranspose]
  ext i j
  simp only [reindex_apply, submatrix_apply, diagonal_apply, signatureDiag_apply,
    Equiv.apply_eq_iff_eq, finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast]
  by_cases hij : i = j
  · subst hij
    have he_lt : 0 < d (e.symm i) ↔ (i : ℕ) < p := by
      rw [← hσ_lt (e.symm i)]; simp [e, finCongr]
    simp [he_lt]
  · simp [hij]

private lemma exists_signatureDiag_mul_congr_le_of_exists {R : Type*} [Ring R] [StarRing R]
    [Algebra ℝ R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hex : ∃ (p q : ℕ) (h : p + q = n) (W : (Matrix (Fin n) (Fin n) R)ˣ),
      W.val * A * W.valᴴ = (signatureDiag R p q).reindex (finCongr h) (finCongr h)) :
    ∃ (p q : ℕ) (h : p + q = n) (c : ℝˣ) (W : (Matrix (Fin n) (Fin n) R)ˣ),
      q ≤ p ∧
        W.val * A * W.valᴴ = (c : ℝ) • (signatureDiag R p q).reindex (finCongr h) (finCongr h) := by
  obtain ⟨p, q, h, W, hW⟩ := hex
  by_cases hle : q ≤ p
  · exact ⟨p, q, h, 1, W, hle, by simpa using hW⟩
  · obtain ⟨Q, hQ_01, hQ⟩ := neg_signatureDiag_perm_congr (R := R) (finCongr h)
    have hQh : Q.valᴴ = Q.valᵀ := by
      ext i j; rcases hQ_01 j i with h0 | h1 <;> [simp [conjTranspose_apply, h0];
        simp [conjTranspose_apply, h1]]
    have h' : q + p = n := (Nat.add_comm q p).trans h
    rw [show (finCongr (Nat.add_comm q p)).trans (finCongr h) = finCongr h' from rfl] at hQ
    refine ⟨q, p, h', -1, Q * W, le_of_not_ge hle, ?_⟩
    have hmul : (Q * W).val * A * (Q * W).valᴴ =
        Q.val * ((signatureDiag R p q).reindex (finCongr h) (finCongr h)) * Q.valᵀ := by
      rw [← hW, ← hQh]; simp only [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
    rw [hmul, ← hQ, Matrix.mul_neg, Matrix.neg_mul, Units.val_neg, Units.val_one, neg_smul,
      one_smul, neg_neg]

/-- **Sylvester's law of inertia over `ℝ` and `ℂ` (`RCLike`)**: every Hermitian unit matrix
`U : (Matrix (Fin n) (Fin n) 𝕜)ˣ` (`Uᴴ = U`) is `*`-congruent to `signatureDiag 𝕜 p q` for
some `p + q = n`. -/
theorem exists_signatureDiag_congr_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {U : (Matrix (Fin n) (Fin n) 𝕜)ˣ} (hU : U.valᴴ = U.val) :
    ∃ (p q : ℕ) (h : p + q = n) (W : (Matrix (Fin n) (Fin n) 𝕜)ˣ),
      W.val * U.val * W.valᴴ = (signatureDiag 𝕜 p q).reindex (finCongr h) (finCongr h) := by
  have hUh : U.val.IsHermitian := hU
  let V : Matrix (Fin n) (Fin n) 𝕜 := (hUh.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)
  have hdiag : Vᴴ * U.val * V = diagonal (fun i ↦ algebraMap ℝ 𝕜 (hUh.eigenvalues i)) := by
    simpa only [V, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
      star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc, Function.comp_def,
      ← RCLike.algebraMap_eq_ofReal] using hUh.conjStarAlgAut_star_eigenvectorUnitary
  exact signature_from_diagonal_real (fun r ↦ RCLike.conj_ofReal r) U.isUnit
    (Unitary.coe_star_mul_self hUh.eigenvectorUnitary)
    (Unitary.coe_mul_star_self hUh.eigenvectorUnitary) hdiag

/-- Multiplicative congruence normal form over `RCLike` with `q ≤ p`. -/
theorem exists_signatureDiag_mul_congr_le_rclike {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {U : (Matrix (Fin n) (Fin n) 𝕜)ˣ} (hU : U.valᴴ = U.val) :
    ∃ (p q : ℕ) (h : p + q = n) (c : ℝˣ) (W : (Matrix (Fin n) (Fin n) 𝕜)ˣ),
      q ≤ p ∧
        W.val * U.val * W.valᴴ =
            (c : ℝ) • (signatureDiag 𝕜 p q).reindex (finCongr h) (finCongr h) :=
  exists_signatureDiag_mul_congr_le_of_exists (exists_signatureDiag_congr_rclike hU)

/-- **Sylvester's law of inertia over `ℝ`** (with transpose): every invertible real symmetric
matrix `U : (Matrix (Fin n) (Fin n) ℝ)ˣ` (`Uᵀ = U`) is congruent to `signatureDiag ℝ p q` for
some `p + q = n`. -/
theorem exists_signatureDiag_congr_real {n : ℕ} {U : (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (hU : U.valᵀ = U.val) :
    ∃ (p q : ℕ) (h : p + q = n) (W : (Matrix (Fin n) (Fin n) ℝ)ˣ),
      W.val * U.val * W.valᵀ = (signatureDiag ℝ p q).reindex (finCongr h) (finCongr h) := by
  have hUh : U.valᴴ = U.val := by simpa [conjTranspose_eq_transpose_of_trivial] using hU
  simpa [conjTranspose_eq_transpose_of_trivial] using exists_signatureDiag_congr_rclike hUh

/-- Multiplicative congruence normal form over `ℝ` with `q ≤ p`. -/
theorem exists_signatureDiag_mul_congr_le_real {n : ℕ} {U : (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (hU : U.valᵀ = U.val) :
    ∃ (p q : ℕ) (h : p + q = n) (c : ℝˣ) (W : (Matrix (Fin n) (Fin n) ℝ)ˣ),
      q ≤ p ∧
        W.val * U.val * W.valᵀ =
            (c : ℝ) • (signatureDiag ℝ p q).reindex (finCongr h) (finCongr h) := by
  have hUh : U.valᴴ = U.val := by simpa [conjTranspose_eq_transpose_of_trivial] using hU
  simpa [conjTranspose_eq_transpose_of_trivial] using exists_signatureDiag_mul_congr_le_rclike hUh

/-- **Sylvester's law of inertia over `ℍ[ℝ]`**: every invertible quaternionic Hermitian matrix
`U : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ` (`Uᴴ = U`) is `*`-congruent to `signatureDiag ℍ[ℝ] p q` for
some `p + q = n`. -/
theorem exists_signatureDiag_congr_quaternion {n : ℕ}
    {U : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ} (hU : U.valᴴ = U.val) :
    ∃ (p q : ℕ) (h : p + q = n) (W : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ),
      W.val * U.val * W.valᴴ = (signatureDiag ℍ[ℝ] p q).reindex (finCongr h) (finCongr h) := by
  obtain ⟨Q, d, hQ, _, hQd⟩ :=
    IsHermitian.exists_unitary_mul_diagonal_mul_conjTranspose_quaternion (hU : U.val.IsHermitian)
  have hQ_mul : Qᴴ * Q = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hQ
  have hQ_mul' : Q * Qᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem hQ
  have hdiag : Qᴴ * U.val * Q = diagonal (fun i ↦ algebraMap ℝ ℍ[ℝ] (d i)) := by
    rw [hQd]; simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ_mul, Matrix.one_mul,
      Matrix.mul_one]; rfl
  exact signature_from_diagonal_real (fun r ↦ by simp) U.isUnit hQ_mul hQ_mul' hdiag

/-- Multiplicative congruence normal form over `ℍ[ℝ]` with `q ≤ p`. -/
theorem exists_signatureDiag_mul_congr_le_quaternion {n : ℕ}
    {U : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ} (hU : U.valᴴ = U.val) :
    ∃ (p q : ℕ) (h : p + q = n) (c : ℝˣ) (W : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ),
      q ≤ p ∧ W.val * U.val * W.valᴴ =
        (c : ℝ) • (signatureDiag ℍ[ℝ] p q).reindex (finCongr h) (finCongr h) :=
  exists_signatureDiag_mul_congr_le_of_exists (exists_signatureDiag_congr_quaternion hU)

end SylvesterExistence

section SylvesterUniqueness

private lemma star_mulVec_conjTranspose {n : Type*} [Fintype n] {R : Type*} [Semiring R]
    [StarRing R] (W : Matrix n n R) (y : n → R) :
    star (Wᴴ *ᵥ y) = star y ᵥ* W := by
  ext j
  simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, conjTranspose_apply,
    star_sum, star_mul, star_star]

private lemma signatureDiag_quadForm_reindex {R : Type*} [Ring R] [StarRing R] {n p q : ℕ}
    (e : Fin (p + q) ≃ Fin n) (y : Fin n → R) :
    star y ⬝ᵥ ((signatureDiag R p q).reindex e e *ᵥ y) =
      star (y ∘ e) ⬝ᵥ (signatureDiag R p q *ᵥ (y ∘ e)) := by
  rw [dotProduct, dotProduct]
  refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
  simp only [Pi.star_apply, Function.comp_apply]; congr 1
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  exact Fintype.sum_equiv e (fun j ↦ signatureDiag R p q i j * y (e j))
    (fun j ↦ (signatureDiag R p q).reindex e e (e i) j * y j)
    fun j ↦ by simp [reindex_apply, submatrix_apply]

private lemma signatureDiag_quadForm_sum {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R]
    {f : R → ℝ} (hf_eq : ∀ x : R, star x * x = algebraMap ℝ R (f x)) {p q : ℕ}
    (z : Fin (p + q) → R) :
    star z ⬝ᵥ (signatureDiag R p q *ᵥ z) =
      algebraMap ℝ R (∑ i : Fin (p + q), if (i : ℕ) < p then f (z i) else -f (z i)) := by
  rw [dotProduct, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i
    (fun k _ hki ↦ by simp [hki.symm]) (fun hi ↦ (hi (Finset.mem_univ _)).elim)]
  by_cases hi : (i : ℕ) < p
  · simp only [hi, ↓reduceIte, signatureDiag_apply_lt R hi, one_mul, Pi.star_apply, hf_eq]
  · simp only [hi, ↓reduceIte, signatureDiag_apply_ge R (not_lt.mp hi), neg_one_mul, mul_neg,
      Pi.star_apply, hf_eq, map_neg]

private lemma signatureDiag_quadForm_pos_of_support {R : Type*} [Ring R] [StarRing R]
    [Algebra ℝ R]
    (hnorm : ∀ x : R, ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ x = 0) ∧ star x * x = algebraMap ℝ R r)
    {p q : ℕ} {z : Fin (p + q) → R} (hz_ne : z ≠ 0)
    (hz : ∀ i : Fin (p + q), p ≤ (i : ℕ) → z i = 0) :
    ∃ r : ℝ, 0 < r ∧ star z ⬝ᵥ (signatureDiag R p q *ᵥ z) = algebraMap ℝ R r := by
  choose f hf_nn hf_zero hf_eq using hnorm
  have hsum : star z ⬝ᵥ (signatureDiag R p q *ᵥ z) =
      algebraMap ℝ R (∑ i : Fin (p + q), if (i : ℕ) < p then f (z i) else 0) := by
    rw [signatureDiag_quadForm_sum hf_eq]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < p
    · simp [hi]
    · have hz0 : z i = 0 := hz i (not_lt.mp hi)
      simp [hi, (hf_zero (z i)).mpr hz0]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz_ne
  simp only [Pi.zero_apply] at hi₀
  have hi₀_lt : (i₀ : ℕ) < p := by by_contra h; exact hi₀ (hz i₀ (not_lt.mp h))
  refine ⟨∑ i : Fin (p + q), if (i : ℕ) < p then f (z i) else 0, ?_, hsum⟩
  refine Finset.sum_pos' (fun i _ ↦ by
    by_cases hi : (i : ℕ) < p <;> simp [hi, hf_nn (z i)]) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  simp only [hi₀_lt, ↓reduceIte]
  exact lt_of_le_of_ne (hf_nn (z i₀)) (Ne.symm (mt (hf_zero (z i₀)).mp hi₀))

private lemma signatureDiag_quadForm_nonpos_of_support {R : Type*} [Ring R] [StarRing R]
    [Algebra ℝ R]
    (hnorm : ∀ x : R, ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ x = 0) ∧ star x * x = algebraMap ℝ R r)
    {p q : ℕ} {z : Fin (p + q) → R} (hz : ∀ i : Fin (p + q), (i : ℕ) < p → z i = 0) :
    ∃ r : ℝ, r ≤ 0 ∧ star z ⬝ᵥ (signatureDiag R p q *ᵥ z) = algebraMap ℝ R r := by
  choose f hf_nn hf_zero hf_eq using hnorm
  have hsum : star z ⬝ᵥ (signatureDiag R p q *ᵥ z) =
      algebraMap ℝ R (-(∑ i : Fin (p + q), if (i : ℕ) < p then 0 else f (z i))) := by
    rw [signatureDiag_quadForm_sum hf_eq, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < p
    · simp [hi, (hf_zero (z i)).mpr (hz i hi)]
    · simp [hi]
  refine ⟨-(∑ i : Fin (p + q), if (i : ℕ) < p then 0 else f (z i)), ?_, hsum⟩
  rw [neg_nonpos]
  exact Finset.sum_nonneg fun i _ ↦ by by_cases hi : (i : ℕ) < p <;> simp [hi, hf_nn (z i)]

private lemma finrank_fin_fun_real {R : Type*} [Ring R] [Algebra ℝ R]
    [Module.Finite ℝ R] (k : ℕ) : Module.finrank ℝ (Fin k → R) = k * Module.finrank ℝ R := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma finrank_comap_equiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (L : E ≃ₗ[ℝ] F) (S : Submodule ℝ F) :
    Module.finrank ℝ ↥(S.comap (L : E →ₗ[ℝ] F)) = Module.finrank ℝ S := by
  have heq : S.comap (L : E →ₗ[ℝ] F) = S.map (L.symm : F →ₗ[ℝ] E) := by
    ext y; constructor
    · intro hy; exact ⟨L y, hy, L.symm_apply_apply y⟩
    · rintro ⟨z, hz, rfl⟩; simpa using hz
  rw [heq, (L.symm.submoduleMap S).symm.finrank_eq]

private lemma signatureDiag_pos_le_of_mul_conjTranspose_eq_smul {R : Type*} [Ring R] [StarRing R]
    [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R]
    (hnorm : ∀ x : R, ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ x = 0) ∧ star x * x = algebraMap ℝ R r)
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (W : (Matrix (Fin n) (Fin n) R)ˣ) {c : ℝ} (hc : 0 < c)
    (hW : W.val * (signatureDiag R p₁ q₁).reindex e₁ e₁ * W.valᴴ =
      c • (signatureDiag R p₂ q₂).reindex e₂ e₂) :
    p₁ ≤ p₂ := by
  let L₁ : (Fin n → R) ≃ₗ[ℝ] (Fin (p₁ + q₁) → R) :=
    { toFun := fun y i ↦ (W.valᴴ *ᵥ y) (e₁ i), map_add' := fun _ _ ↦ by ext i; simp [mulVec_add],
      map_smul' := fun _ _ ↦ by ext i; simp [mulVec_smul],
      invFun := fun z ↦ W⁻¹.valᴴ *ᵥ (z ∘ e₁.symm),
      left_inv := fun y ↦ by
        dsimp only
        rw [show (fun i ↦ (W.valᴴ *ᵥ y) (e₁ i)) ∘ e₁.symm = W.valᴴ *ᵥ y
            from funext fun _ ↦ by simp, Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul,
          W.mul_inv, conjTranspose_one, one_mulVec]
      right_inv := fun z ↦ by
        ext i; dsimp only; rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul, W.inv_mul,
          conjTranspose_one, one_mulVec]; simp }
  let L₂ : (Fin n → R) ≃ₗ[ℝ] (Fin (p₂ + q₂) → R) := LinearEquiv.funCongrLeft ℝ R e₂
  let S₁ : Submodule ℝ (Fin (p₁ + q₁) → R) :=
    { carrier := {z | ∀ i : Fin (p₁ + q₁), p₁ ≤ (i : ℕ) → z i = 0},
      zero_mem' := fun _ _ ↦ rfl, add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi],
      smul_mem' := fun r a ha i hi ↦ by simp [ha i hi] }
  let S₂ : Submodule ℝ (Fin (p₂ + q₂) → R) :=
    { carrier := {z | ∀ i : Fin (p₂ + q₂), (i : ℕ) < p₂ → z i = 0},
      zero_mem' := fun _ _ ↦ rfl, add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi],
      smul_mem' := fun r a ha i hi ↦ by simp [ha i hi] }
  let P₁ := S₁.comap (L₁ : (Fin n → R) →ₗ[ℝ] Fin (p₁ + q₁) → R)
  let N₂ := S₂.comap (L₂ : (Fin n → R) →ₗ[ℝ] Fin (p₂ + q₂) → R)
  have hP₁_dim : Module.finrank ℝ P₁ = p₁ * Module.finrank ℝ R := by
    let eS₁ : S₁ ≃ₗ[ℝ] (Fin p₁ → R) :=
      { toFun := fun z i ↦ z.val ⟨i.val, by omega⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl,
        invFun := fun u ↦ ⟨fun i ↦ if hi : (i : ℕ) < p₁ then u ⟨i.val, hi⟩ else 0,
          fun i hi ↦ by simp [not_lt.mpr hi]⟩,
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| funext fun i ↦ by
          by_cases hi : (i : ℕ) < p₁ <;> [simp [hi]; simp [hi, hz i (not_lt.mp hi)]],
        right_inv := fun u ↦ funext fun i ↦ by simp [i.isLt] }
    rw [finrank_comap_equiv L₁ S₁, eS₁.finrank_eq, finrank_fin_fun_real]
  have hN₂_dim : Module.finrank ℝ N₂ = q₂ * Module.finrank ℝ R := by
    let eS₂ : S₂ ≃ₗ[ℝ] (Fin q₂ → R) :=
      { toFun := fun z i ↦ z.val ⟨p₂ + i.val, by omega⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl,
        invFun := fun u ↦ ⟨fun i ↦ if hi : p₂ ≤ (i : ℕ) then u ⟨i.val - p₂, by omega⟩ else 0,
          fun i hi ↦ by simp [not_le.mpr hi]⟩,
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| funext fun i ↦ by
          by_cases hi : p₂ ≤ (i : ℕ)
          · simp only [hi, ↓reduceDIte]; congr 1; ext; dsimp; omega
          · simp [hi, hz i (not_le.mp hi)],
        right_inv := fun u ↦ funext fun i ↦ by simp }
    rw [finrank_comap_equiv L₂ S₂, eS₂.finrank_eq, finrank_fin_fun_real]
  have hdisj : Disjoint P₁ N₂ := by
    rw [Submodule.disjoint_def]; intro y hy₁ hy₂; by_contra hy_ne
    have hz₁_ne : L₁ y ≠ 0 := fun h0 ↦ hy_ne (L₁.injective (by simpa using h0))
    obtain ⟨r₁, hr₁_pos, hr₁_eq⟩ := signatureDiag_quadForm_pos_of_support hnorm hz₁_ne hy₁
    obtain ⟨r₂, hr₂_le, hr₂_eq⟩ := signatureDiag_quadForm_nonpos_of_support hnorm hy₂
    have hre_l : star y ⬝ᵥ ((W.val * (signatureDiag R p₁ q₁).reindex e₁ e₁ * W.valᴴ) *ᵥ y) =
        algebraMap ℝ R r₁ := by
      rw [← hr₁_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← star_mulVec_conjTranspose]
      exact signatureDiag_quadForm_reindex e₁ (W.valᴴ *ᵥ y)
    have hre_r : star y ⬝ᵥ ((c • (signatureDiag R p₂ q₂).reindex e₂ e₂) *ᵥ y) =
        algebraMap ℝ R (c * r₂) := by
      have hr₂_eq' : star (y ∘ e₂) ⬝ᵥ (signatureDiag R p₂ q₂ *ᵥ (y ∘ e₂)) = algebraMap ℝ R r₂ :=
        hr₂_eq
      rw [Matrix.smul_mulVec, dotProduct_smul, signatureDiag_quadForm_reindex e₂ y, hr₂_eq',
        Algebra.smul_def, map_mul]
    rw [hW] at hre_l
    have heq_r : r₁ = c * r₂ := (algebraMap ℝ R).injective (hre_l.symm.trans hre_r)
    have hcr₂ : c * r₂ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc.le hr₂_le
    linarith
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq P₁ N₂
  rw [hdisj.eq_bot, finrank_bot, add_zero, hP₁_dim, hN₂_dim] at hsup
  have hle_fin : Module.finrank ℝ ↥(P₁ ⊔ N₂) ≤ n * Module.finrank ℝ R :=
    (Submodule.finrank_le (P₁ ⊔ N₂)).trans_eq (finrank_fin_fun_real n)
  have hcard₂ : p₂ + q₂ = n := by simpa using Fintype.card_congr e₂
  have hmul_le : (p₁ + q₂) * Module.finrank ℝ R ≤ n * Module.finrank ℝ R := by rw [add_mul]; omega
  have hpq_le : p₁ + q₂ ≤ n := Nat.le_of_mul_le_mul_right hmul_le Module.finrank_pos
  omega

private lemma signatureDiag_inertia_unique_pos_aux {R : Type*} [Ring R] [StarRing R]
    [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R]
    (hnorm : ∀ x : R, ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ x = 0) ∧ star x * x = algebraMap ℝ R r)
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (W : (Matrix (Fin n) (Fin n) R)ˣ) {c : ℝ} (hc : 0 < c)
    (hW : W.val * (signatureDiag R p₁ q₁).reindex e₁ e₁ * W.valᴴ =
      c • (signatureDiag R p₂ q₂).reindex e₂ e₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  have hp₁_le := signatureDiag_pos_le_of_mul_conjTranspose_eq_smul hnorm e₁ e₂ W hc hW
  have hWinv : W⁻¹.val * (signatureDiag R p₂ q₂).reindex e₂ e₂ * W⁻¹.valᴴ =
      c⁻¹ • (signatureDiag R p₁ q₁).reindex e₁ e₁ := by
    have h1 : W⁻¹.val * (c • (signatureDiag R p₂ q₂).reindex e₂ e₂) * W⁻¹.valᴴ =
        (signatureDiag R p₁ q₁).reindex e₁ e₁ := by
      rw [← hW]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc W⁻¹.val W.val, W.inv_mul, Matrix.one_mul]
      rw [← Matrix.conjTranspose_mul, W.inv_mul, conjTranspose_one, Matrix.mul_one]
    rw [Matrix.mul_smul, Matrix.smul_mul] at h1
    simpa [smul_smul, hc.ne'] using congrArg (c⁻¹ • ·) h1
  have hp₂_le :=
    signatureDiag_pos_le_of_mul_conjTranspose_eq_smul hnorm e₂ e₁ W⁻¹ (inv_pos.mpr hc) hWinv
  have hcard₁ : p₁ + q₁ = n := by simpa using Fintype.card_congr e₁
  have hcard₂ : p₂ + q₂ = n := by simpa using Fintype.card_congr e₂
  have hp : p₁ = p₂ := le_antisymm hp₁_le hp₂_le
  exact ⟨hp, by omega⟩

private lemma signatureDiag_mul_congr_unique_aux {R : Type*} [Ring R] [StarRing R]
    [Algebra ℝ R] [Module.Finite ℝ R] [Nontrivial R]
    (hnorm : ∀ x : R, ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ x = 0) ∧ star x * x = algebraMap ℝ R r)
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (hle₁ : q₁ ≤ p₁) (hle₂ : q₂ ≤ p₂) (W : (Matrix (Fin n) (Fin n) R)ˣ) (c : ℝˣ)
    (hW : W.val * (signatureDiag R p₁ q₁).reindex e₁ e₁ * W.valᴴ =
      (c : ℝ) • (signatureDiag R p₂ q₂).reindex e₂ e₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  rcases lt_or_gt_of_ne c.ne_zero with hc_neg | hc_pos
  · obtain ⟨Q, hQ_01, hQ⟩ := neg_signatureDiag_perm_congr (R := R) e₂
    have hQh : Q.valᴴ = Q.valᵀ := by
      ext i j; rcases hQ_01 j i with h0 | h1 <;> [simp [conjTranspose_apply, h0];
        simp [conjTranspose_apply, h1]]
    let e₂' : Fin (q₂ + p₂) ≃ Fin n := (finCongr (Nat.add_comm q₂ p₂)).trans e₂
    have hW' : (Q * W).val * (signatureDiag R p₁ q₁).reindex e₁ e₁ * (Q * W).valᴴ =
        (-(c : ℝ)) • (signatureDiag R q₂ p₂).reindex e₂' e₂' := by
      calc (Q * W).val * (signatureDiag R p₁ q₁).reindex e₁ e₁ * (Q * W).valᴴ
        _ = Q.val * (W.val * (signatureDiag R p₁ q₁).reindex e₁ e₁ * W.valᴴ) * Q.valᵀ := by
              rw [← hQh]; simp only [Units.val_mul, conjTranspose_mul, Matrix.mul_assoc]
        _ = Q.val * ((c : ℝ) • (signatureDiag R p₂ q₂).reindex e₂ e₂) * Q.valᵀ := by rw [hW]
        _ = (-(c : ℝ)) • (Q.val * (-((signatureDiag R p₂ q₂).reindex e₂ e₂)) * Q.valᵀ) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
                neg_smul, neg_neg]
        _ = (-(c : ℝ)) • (signatureDiag R q₂ p₂).reindex e₂' e₂' := by rw [hQ]
    obtain ⟨hp, hq⟩ :=
      signatureDiag_inertia_unique_pos_aux hnorm e₁ e₂' (Q * W) (neg_pos.mpr hc_neg) hW'
    exact ⟨by omega, by omega⟩
  · exact signatureDiag_inertia_unique_pos_aux hnorm e₁ e₂ W hc_pos hW

private lemma rclike_star_mul_self {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ x = 0) ∧ star x * x = algebraMap ℝ 𝕜 r :=
  ⟨‖x‖ ^ 2, sq_nonneg _, by simp, by
    rw [RCLike.star_def, RCLike.conj_mul, RCLike.algebraMap_eq_ofReal]; push_cast; rfl⟩

private lemma quaternion_star_mul_self (x : ℍ[ℝ]) :
    ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ x = 0) ∧ star x * x = algebraMap ℝ ℍ[ℝ] r :=
  ⟨Quaternion.normSq x, Quaternion.normSq_nonneg, Quaternion.normSq_eq_zero, by
    rw [Quaternion.star_mul_self, Quaternion.algebraMap_def]⟩

private lemma rclike_finite_real {𝕜 : Type*} [RCLike 𝕜] : Module.Finite ℝ 𝕜 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · exact Module.Finite.equiv
      { toFun := algebraMap ℝ 𝕜, map_add' := map_add _,
        map_smul' := fun _ _ ↦ by simp [Algebra.smul_def],
        invFun := RCLike.re, left_inv := fun _ ↦ by simp,
        right_inv := fun z ↦ by apply RCLike.ext <;> simp [RCLike.im_eq_zero hI] }
  · exact Module.Finite.equiv
      { toFun := fun p : ℝ × ℝ ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I,
        map_add' := fun _ _ ↦ by simp; ring,
        map_smul' := fun _ _ ↦ by simp [RCLike.real_smul_eq_coe_mul]; ring,
        invFun := fun z ↦ (RCLike.re z, RCLike.im z),
        left_inv := fun _ ↦ by ext <;> simp [hI], right_inv := fun z ↦ RCLike.re_add_im z }

private lemma quaternion_finite_real : Module.Finite ℝ ℍ[ℝ] :=
  Module.Finite.equiv
    ((QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)).symm : (Fin 4 → ℝ) ≃ₗ[ℝ] ℍ[ℝ])

/-- **Sylvester's law of inertia uniqueness over `ℝ` and `ℂ` (`RCLike`)**: exact `*`-congruence
uniquely determines the signature `(p, q)`. -/
theorem eq_of_unit_mul_signatureDiag_mul_conjTranspose_rclike {𝕜 : Type*} [RCLike 𝕜]
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (W : (Matrix (Fin n) (Fin n) 𝕜)ˣ)
    (hW : W.val * (signatureDiag 𝕜 p₁ q₁).reindex e₁ e₁ * W.valᴴ =
      (signatureDiag 𝕜 p₂ q₂).reindex e₂ e₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  let _ : Module.Finite ℝ 𝕜 := rclike_finite_real
  exact signatureDiag_inertia_unique_pos_aux rclike_star_mul_self e₁ e₂ W one_pos
    (by simpa using hW)

/-- **Sylvester multiplicative-congruence uniqueness over `RCLike`**: when `q₁ ≤ p₁` and
`q₂ ≤ p₂`, multiplicative `*`-congruence (`c : ℝˣ`) uniquely determines `(p, q)`. -/
theorem eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_rclike {𝕜 : Type*} [RCLike 𝕜]
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (hle₁ : q₁ ≤ p₁) (hle₂ : q₂ ≤ p₂)
    (W : (Matrix (Fin n) (Fin n) 𝕜)ˣ) (c : ℝˣ)
    (hW : W.val * (signatureDiag 𝕜 p₁ q₁).reindex e₁ e₁ * W.valᴴ =
      (c : ℝ) • (signatureDiag 𝕜 p₂ q₂).reindex e₂ e₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  let _ : Module.Finite ℝ 𝕜 := rclike_finite_real
  exact signatureDiag_mul_congr_unique_aux rclike_star_mul_self e₁ e₂ hle₁ hle₂ W c hW

/-- **Sylvester's law of inertia uniqueness over `ℝ`** (transpose form). -/
theorem eq_of_unit_mul_signatureDiag_mul_transpose_real
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (W : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hW : W.val * (signatureDiag ℝ p₁ q₁).reindex e₁ e₁ * W.valᵀ =
      (signatureDiag ℝ p₂ q₂).reindex e₂ e₂) : p₁ = p₂ ∧ q₁ = q₂ :=
  eq_of_unit_mul_signatureDiag_mul_conjTranspose_rclike e₁ e₂ W
    (by simpa [conjTranspose_eq_transpose_of_trivial] using hW)

/-- **Sylvester multiplicative-congruence uniqueness over `ℝ`** (transpose form). -/
theorem eq_of_unit_mul_signatureDiag_mul_transpose_smul_real
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (hle₁ : q₁ ≤ p₁) (hle₂ : q₂ ≤ p₂)
    (W : (Matrix (Fin n) (Fin n) ℝ)ˣ) (c : ℝˣ)
    (hW : W.val * (signatureDiag ℝ p₁ q₁).reindex e₁ e₁ * W.valᵀ =
      (c : ℝ) • (signatureDiag ℝ p₂ q₂).reindex e₂ e₂) : p₁ = p₂ ∧ q₁ = q₂ :=
  eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_rclike e₁ e₂ hle₁ hle₂ W c
    (by simpa [conjTranspose_eq_transpose_of_trivial] using hW)

/-- **Sylvester's law of inertia uniqueness over `ℍ[ℝ]`**: exact `*`-congruence uniquely
determines `(p, q)`. -/
theorem eq_of_unit_mul_signatureDiag_mul_conjTranspose_quaternion
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (W : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ)
    (hW : W.val * (signatureDiag ℍ[ℝ] p₁ q₁).reindex e₁ e₁ * W.valᴴ =
      (signatureDiag ℍ[ℝ] p₂ q₂).reindex e₂ e₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  let _ : Module.Finite ℝ ℍ[ℝ] := quaternion_finite_real
  exact signatureDiag_inertia_unique_pos_aux quaternion_star_mul_self e₁ e₂ W one_pos
    (by simpa using hW)

/-- **Sylvester multiplicative-congruence uniqueness over `ℍ[ℝ]`**: when `q₁ ≤ p₁` and
`q₂ ≤ p₂`, multiplicative `*`-congruence (`c : ℝˣ`) uniquely determines `(p, q)`. -/
theorem eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_quaternion
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (hle₁ : q₁ ≤ p₁) (hle₂ : q₂ ≤ p₂)
    (W : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ) (c : ℝˣ)
    (hW : W.val * (signatureDiag ℍ[ℝ] p₁ q₁).reindex e₁ e₁ * W.valᴴ =
      (c : ℝ) • (signatureDiag ℍ[ℝ] p₂ q₂).reindex e₂ e₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  let _ : Module.Finite ℝ ℍ[ℝ] := quaternion_finite_real
  exact signatureDiag_mul_congr_unique_aux quaternion_star_mul_self e₁ e₂ hle₁ hle₂ W c hW

/-- **Sylvester multiplicative-congruence uniqueness over `ℂ`** for arbitrary complex scalars
`lam : ℂˣ`: any complex scalar mediating a congruence between two signature matrices is forced
to be real, so `(p, q)` with `q ≤ p` is uniquely determined. -/
theorem eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_complex
    {n p₁ q₁ p₂ q₂ : ℕ} (e₁ : Fin (p₁ + q₁) ≃ Fin n) (e₂ : Fin (p₂ + q₂) ≃ Fin n)
    (hle₁ : q₁ ≤ p₁) (hle₂ : q₂ ≤ p₂)
    (W : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : ℂˣ)
    (hW : W.val * (signatureDiag ℂ p₁ q₁).reindex e₁ e₁ * W.valᴴ =
      (lam : ℂ) • (signatureDiag ℂ p₂ q₂).reindex e₂ e₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  rcases n with _ | n'
  · have h1 : p₁ + q₁ = 0 := by simpa using Fintype.card_congr e₁
    have h2 : p₂ + q₂ = 0 := by simpa using Fintype.card_congr e₂
    omega
  · have hherm : ((lam : ℂ) • (signatureDiag ℂ p₂ q₂).reindex e₂ e₂)ᴴ =
        (lam : ℂ) • (signatureDiag ℂ p₂ q₂).reindex e₂ e₂ := by
      rw [← hW, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_reindex, conjTranspose_signatureDiag, Matrix.mul_assoc]
    have h00 := congr_fun₂ hherm 0 0
    change star ((lam : ℂ) * ((signatureDiag ℂ p₂ q₂).reindex e₂ e₂) 0 0) =
        (lam : ℂ) * ((signatureDiag ℂ p₂ q₂).reindex e₂ e₂) 0 0 at h00
    rw [star_mul] at h00
    have hsig_ne : ((signatureDiag ℂ p₂ q₂).reindex e₂ e₂) 0 0 ≠ 0 := by
      simp only [reindex_apply, submatrix_apply, signatureDiag_apply, ↓reduceIte]
      split_ifs <;> norm_num
    have hsig_star : star (((signatureDiag ℂ p₂ q₂).reindex e₂ e₂) 0 0) =
        ((signatureDiag ℂ p₂ q₂).reindex e₂ e₂) 0 0 := by
      simp only [reindex_apply, submatrix_apply, signatureDiag_apply, ↓reduceIte]
      split_ifs <;> simp
    rw [hsig_star, mul_comm, mul_left_inj' hsig_ne] at h00
    have him : (lam : ℂ).im = 0 := Complex.conj_eq_iff_im.mp h00
    have hreal : (lam : ℂ) = ((lam : ℂ).re : ℂ) := Complex.ext rfl (by simp [him])
    let c : ℝˣ := Units.mk0 (lam : ℂ).re (fun h0 ↦ lam.ne_zero (Complex.ext h0 him))
    have hW' : W.val * (signatureDiag ℂ p₁ q₁).reindex e₁ e₁ * W.valᴴ =
        (c : ℝ) • (signatureDiag ℂ p₂ q₂).reindex e₂ e₂ := by
      rw [hW, hreal]; ext i j; simp [c, Algebra.smul_def]
    exact eq_of_unit_mul_signatureDiag_mul_conjTranspose_smul_rclike e₁ e₂ hle₁ hle₂ W c hW'

end SylvesterUniqueness

/-! ### 5. Complex and quaternionic skew-Hermitian congruence -/

section SkewHermitianCongruence

/-- **Complex skew-Hermitian multiplicative congruence**: every invertible skew-Hermitian complex
matrix `U` (`Uᴴ = -U`) is multiplicatively congruent (`lam ∈ ℂˣ`) to a canonical signature matrix
`signatureDiag ℂ p q` with `q ≤ p`. -/
theorem exists_signatureDiag_mul_congr_le_skewHermitian_complex {n : ℕ}
    {U : (Matrix (Fin n) (Fin n) ℂ)ˣ} (hU : U.valᴴ = -U.val) :
    ∃ (p q : ℕ) (h : p + q = n) (lam : ℂˣ) (W : (Matrix (Fin n) (Fin n) ℂ)ˣ),
      q ≤ p ∧
        W.val * U.val * W.valᴴ =
            (lam : ℂ) • (signatureDiag ℂ p q).reindex (finCongr h) (finCongr h) := by
  let U' : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨Complex.I • U.val, (-Complex.I) • U⁻¹.val,
    by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, U.mul_inv]; simp,
    by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, U.inv_mul]; simp⟩
  have hU' : U'.valᴴ = U'.val := by
    change (Complex.I • U.val)ᴴ = Complex.I • U.val
    rw [conjTranspose_smul, hU, Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]
  obtain ⟨p, q, h, c, W, hle, hW⟩ := exists_signatureDiag_mul_congr_le_rclike hU'
  let lam := Units.mk0 (-Complex.I * (c : ℂ))
    (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr c.ne_zero))
  refine ⟨p, q, h, lam, W, hle, ?_⟩
  have h1 : W.val * (Complex.I • U.val) * W.valᴴ =
      (c : ℂ) • (signatureDiag ℂ p q).reindex (finCongr h) (finCongr h) := by
    simpa [U', Complex.real_smul] using hW
  have hmove : (W.val * (Complex.I • U.val)) * W.valᴴ = Complex.I • (W.val * U.val * W.valᴴ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  calc W.val * U.val * W.valᴴ
    _ = (-Complex.I) • (Complex.I • (W.val * U.val * W.valᴴ)) := by simp [smul_smul]
    _ = (-Complex.I) • ((W.val * (Complex.I • U.val)) * W.valᴴ) := by rw [hmove]
    _ = (lam : ℂ) • (signatureDiag ℂ p q).reindex (finCongr h) (finCongr h) := by
          rw [h1, smul_smul]; rfl

/-- **Quaternionic skew-Hermitian congruence**: every invertible skew-Hermitian quaternionic
matrix `U` (`Uᴴ = -U`) is `*`-congruent to the scalar pure-imaginary matrix
`Matrix.diagonal (fun _ ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ]))` (i.e., `i • 1`). -/
theorem exists_unit_mul_mul_conjTranspose_eq_diagImI_one_quaternion {n : ℕ}
    {U : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ} (hU : U.valᴴ = -U.val) :
    ∃ W : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ,
      W.val * U.val * W.valᴴ = Matrix.diagonal (fun _ : Fin n ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) := by
  obtain ⟨Q, s, hs_nn, hQ⟩ := exists_quatUnitary_conjTranspose_mul_mul_eq_diagImI hU
  have hQQ : Q.valᴴ * Q.val = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.star_mul_self_of_mem Q.property
  have hQQ' : Q.val * Q.valᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.mul_star_self_of_mem Q.property
  let Qu : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ := ⟨Q.valᴴ, Q.val, hQQ, hQQ'⟩
  have hdiag_u : IsUnit (diagonal (fun i ↦ (⟨0, s i, 0, 0⟩ : ℍ[ℝ]))) := by
    rw [← diagImI_def, ← hQ]
    exact (Qu.isUnit.mul U.isUnit).mul
      (⟨Q.val, Q.valᴴ, hQQ', hQQ⟩ : (Matrix (Fin n) (Fin n) ℍ[ℝ])ˣ).isUnit
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i ↦ lt_of_le_of_ne (hs_nn i)
    (Ne.symm fun h0 ↦ diagonal_entry_ne_zero_of_isUnit hdiag_u i (by ext <;> simp [h0]))
  let r : Fin n → ℝ := fun i ↦ (Real.sqrt (s i))⁻¹
  have hr_ne (i : Fin n) : r i ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hs_pos i)).ne'
  let Du := realDiagUnit (R := ℍ[ℝ]) r hr_ne
  refine ⟨Du * Qu, ?_⟩
  have hmul : (Du * Qu).val * U.val * (Du * Qu).valᴴ = Du.val * diagImI s * Du.valᴴ := by
    have hQuh : Qu.valᴴ = Q.val := conjTranspose_conjTranspose Q.val
    calc (Du * Qu).val * U.val * (Du * Qu).valᴴ
      _ = Du.val * (Q.valᴴ * U.val * Q.val) * Du.valᴴ := by
            simp only [Du, Qu, Units.val_mul, conjTranspose_mul, hQuh, Matrix.mul_assoc]
      _ = Du.val * diagImI s * Du.valᴴ := by rw [hQ]
  rw [hmul, realDiagUnit_conjTranspose (fun t ↦ by simp) r hr_ne]
  change diagonal _ * diagImI s * diagonal _ = _
  rw [diagImI_def, diagonal_mul_diagonal, diagonal_mul_diagonal]
  apply Matrix.ext; intro i j; by_cases hij : i = j
  · subst hij; simp only [diagonal_apply_eq]
    have hsq : r i * s i * r i = 1 := by
      calc r i * s i * r i = ((Real.sqrt (s i))⁻¹ * (Real.sqrt (s i))⁻¹) * s i := by
            simp only [r]; ring
        _ = (s i)⁻¹ * s i := by rw [← mul_inv, Real.mul_self_sqrt (hs_nn i)]
        _ = 1 := inv_mul_cancel₀ (hs_pos i).ne'
    ext <;> simp [hsq]
  · simp [hij]

end SkewHermitianCongruence

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma congr_cancel_transpose {n : ℕ} {R : Type*} [CommRing R]
    {A B C : Matrix (Fin n) (Fin n) R} (V W : (Matrix (Fin n) (Fin n) R)ˣ)
    (hW : W.val * A * W.valᵀ = B) (hV : V.val * A * V.valᵀ = C) :
    (V * W⁻¹).val * B * (V * W⁻¹).valᵀ = C := by
  calc (V * W⁻¹).val * B * (V * W⁻¹).valᵀ
    _ = V.val * (W⁻¹.val * (W.val * A * W.valᵀ) * W⁻¹.valᵀ) * V.valᵀ := by
          rw [← hW]; simp [transpose_mul, Matrix.mul_assoc]
    _ = V.val * A * V.valᵀ := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc W⁻¹.val W.val, W.inv_mul, Matrix.one_mul,
            ← transpose_mul, transpose_one, Matrix.mul_one]
    _ = C := hV

/-- Non-vacuity and separation witness on `Fin 2` over `ℝ`: the non-diagonal symmetric swap
matrix `[[0, 1], [1, 0]]` is invertible, congruent to `signatureDiag ℝ 1 1`, and neither
congruent nor multiplicatively congruent to `signatureDiag ℝ 2 0`. -/
theorem exists_symm_unit_fin_two_congr_signatureDiag_one_one_real :
    ∃ A : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, A.valᵀ = A.val ∧ A.val 0 1 ≠ 0 ∧
      (∃ W : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, W.val * A.val * W.valᵀ = signatureDiag ℝ 1 1) ∧
      (¬ ∃ W : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, W.val * A.val * W.valᵀ = signatureDiag ℝ 2 0) ∧
      (¬ ∃ (c : ℝˣ) (W : (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
        W.val * A.val * W.valᵀ = (c : ℝ) • signatureDiag ℝ 2 0) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hA₀_sq : A₀ * A₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, Matrix.mul_apply, Fin.sum_univ_two]
  let A : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨A₀, A₀, hA₀_sq, hA₀_sq⟩
  have hW_ex : ∃ W : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, W.val * A.val * W.valᵀ = signatureDiag ℝ 1 1 := by
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    have hH_sq : H * H = (2 : ℝ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hHAH : H * A₀ * Hᵀ = Matrix.of fun i j : Fin 2 ↦
        if i = j then (if (i : ℕ) = 0 then (2 : ℝ) else -2) else 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H, A₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    let W₀ : Matrix (Fin 2) (Fin 2) ℝ := (Real.sqrt 2)⁻¹ • H
    have hW₀_sq : W₀ * W₀ = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hH_sq, smul_smul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num), inv_mul_cancel₀ two_ne_zero, one_smul]
    refine ⟨⟨W₀, W₀, hW₀_sq, hW₀_sq⟩, ?_⟩
    have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    calc W₀ * A.val * W₀ᵀ = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) • (H * A₀ * Hᵀ) := by
          simp only [A, W₀, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = (2 : ℝ)⁻¹ • (H * A₀ * Hᵀ) := by rw [hs]
      _ = signatureDiag ℝ 1 1 := by
          rw [hHAH]; ext i j; fin_cases i <;> fin_cases j <;> simp [signatureDiag_apply]
  obtain ⟨W, hW_eq⟩ := hW_ex
  have hnot_smul : ¬ ∃ (c : ℝˣ) (V : (Matrix (Fin 2) (Fin 2) ℝ)ˣ),
      V.val * A.val * V.valᵀ = (c : ℝ) • signatureDiag ℝ 2 0 := by
    rintro ⟨c, V, hV⟩
    have hV' : (V * W⁻¹).val * (signatureDiag ℝ 1 1).reindex (Equiv.refl (Fin 2))
          (Equiv.refl (Fin 2)) * (V * W⁻¹).valᵀ =
        (c : ℝ) • (signatureDiag ℝ 2 0).reindex (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) := by
      change (V * W⁻¹).val * signatureDiag ℝ 1 1 * (V * W⁻¹).valᵀ = (c : ℝ) • signatureDiag ℝ 2 0
      exact congr_cancel_transpose V W hW_eq hV
    have hneq := eq_of_unit_mul_signatureDiag_mul_transpose_smul_real (p₁ := 1) (q₁ := 1)
      (p₂ := 2) (q₂ := 0) (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)) le_rfl (Nat.zero_le 2)
      (V * W⁻¹) c hV'
    omega
  exact ⟨A, by ext i j; fin_cases i <;> fin_cases j <;> simp [A, A₀], by simp [A, A₀],
    ⟨W, hW_eq⟩, fun ⟨V, hV⟩ ↦ hnot_smul ⟨1, V, by simpa using hV⟩, hnot_smul⟩

/-- Contrast witness on `Fin 2` over `ℂ`: the complexification of `[[0, 1], [1, 0]]` is
`ᵀ`-congruent to the identity matrix `1` over `ℂ` (in contrast to `ℝ`). -/
theorem exists_symm_unit_fin_two_complex_congr_one :
    ∃ A : (Matrix (Fin 2) (Fin 2) ℂ)ˣ, A.valᵀ = A.val ∧ A.val 0 1 ≠ 0 ∧
      ∃ W : (Matrix (Fin 2) (Fin 2) ℂ)ˣ, W.val * A.val * W.valᵀ = 1 := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  have hA₀_sq : A₀ * A₀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, Matrix.mul_apply, Fin.sum_univ_two]
  let A : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨A₀, A₀, hA₀_sq, hA₀_sq⟩
  have hA_sym : A.valᵀ = A.val := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, A₀]
  exact ⟨A, hA_sym, by simp [A, A₀], exists_unit_mul_mul_transpose_eq_one_complex hA_sym⟩

/-- Non-vacuity witness on `Fin 2` for alternating congruence: `2 • J_1` is an invertible
skew-symmetric matrix explicitly congruent to `altBlockMatrix ℝ 1`. -/
theorem exists_skewSymm_unit_fin_two_congr_altBlockMatrix :
    ∃ U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, U.valᵀ = -U.val ∧ U.val ≠ 0 ∧
      ∃ W : (Matrix (Fin 2) (Fin 2) ℝ)ˣ, W.val * U.val * W.valᵀ = altBlockMatrix ℝ 1 := by
  let U : (Matrix (Fin 2) (Fin 2) ℝ)ˣ :=
    ⟨(2 : ℝ) • altBlockMatrix ℝ 1, (2⁻¹ : ℝ) • (-altBlockMatrix ℝ 1),
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_neg, altBlockMatrix_mul_self,
        neg_neg, mul_inv_cancel₀ two_ne_zero, one_smul],
      by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul, altBlockMatrix_mul_self,
        neg_neg, inv_mul_cancel₀ two_ne_zero, one_smul]⟩
  have hU : U.valᵀ = -U.val := by
    change ((2 : ℝ) • altBlockMatrix ℝ 1)ᵀ = -((2 : ℝ) • altBlockMatrix ℝ 1)
    rw [transpose_smul, altBlockMatrix_transpose, smul_neg]
  have hne : U.val ≠ 0 := by intro h0; have h01 := congr_fun₂ h0 0 1; simp [U] at h01
  exact ⟨U, hU, hne, exists_unit_mul_mul_transpose_eq_altBlockMatrix (m := 1) two_ne_zero hU⟩

/-- Sharpness witness for even dimension: over any field with `(2 : 𝕜) ≠ 0`, no `3 × 3`
invertible matrix is skew-symmetric (`Uᵀ = -U`). -/
theorem not_exists_skewSymm_unit_fin_three {𝕜 : Type*} [Field 𝕜] (h2 : (2 : 𝕜) ≠ 0) :
    ¬ ∃ U : (Matrix (Fin 3) (Fin 3) 𝕜)ˣ, U.valᵀ = -U.val := by
  rintro ⟨U, hU⟩; obtain ⟨k, hk⟩ := even_of_unit_transpose_eq_neg h2 hU; omega

/-- Characteristic-2 sharpness witness: over `ZMod 2` (where `2 = 0`), the `1 × 1` identity
matrix is an invertible skew-symmetric matrix in odd dimension `1`. -/
theorem exists_skewSymm_unit_fin_one_zmod_two :
    ∃ U : (Matrix (Fin 1) (Fin 1) (ZMod 2))ˣ, U.valᵀ = -U.val := by
  refine ⟨1, ?_⟩; ext i j; fin_cases i; fin_cases j; decide

end Witnesses

end Matrix

end
