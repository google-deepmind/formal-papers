/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.CongruenceDiag
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HermitianRayleigh

/-!
# Simultaneous Congruence Diagonalization of Positive-Semidefinite Matrices

Given two real positive-semidefinite matrices `B, W : Matrix n n ℝ`, their sum `S = B + W` is
positive semidefinite. Diagonalizing `S` orthogonally separates `n` into the strictly positive
support of `S` (where `S` restricts to a positive-definite block and `CongruenceDiag` applies) and
the nullspace of `S` (on which both `B` and `W` vanish identically by positive-semidefiniteness).
Consequently, there exists an invertible matrix `P : Matrix n n ℝ` simultaneously diagonalizing
`B` and `W` via congruence with nonnegative diagonal entries, and a canonical 3-block index
equivalence `Fin k ⊕ Fin s ⊕ Fin r ≃ n` ordering the positive entries of `Pᵀ * B * P` first, the
remaining positive entries of `Pᵀ * W * P` second, and the common zero entries last.

## Main declarations

- `Matrix.PosSemidef.exists_simultaneous_congruence_diag`: simultaneous congruence diagonalization
  of any two positive-semidefinite real symmetric matrices.
- `Matrix.PosSemidef.exists_simultaneous_congruence_block_diag`: canonical 3-block simultaneous
  congruence diagonalization of two positive-semidefinite real symmetric matrices.
- `Matrix.psdSimultaneousCongruence_fin_two_witness`,
  `Matrix.not_psdSimultaneousCongruence_indefinite_witness`: non-vacuity witness on non-commuting
  positive-semidefinite `Fin 2` matrices and sharpness witness for indefinite symmetric matrices.

## References

* Van-Bong Nguyen, Thi Ngan Nguyen, *Solving the Tikhonov Regularization of the Total Least
  Squares Problem by matrix simultaneous diagonalization via congruence*, arXiv:2610.22880
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

section PrivateHelpers

private lemma isUnit_reindex_self {m n R : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {A : Matrix m m R} (hA : IsUnit A) :
    IsUnit (reindex e e A) := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  refine (isUnit_iff_isUnit_det (reindex e e A)).mpr ?_
  rwa [det_reindex_self]

private lemma conj_submatrix_eq_submatrix_conj {m n R : Type*} [CommRing R] [Fintype m]
    [Fintype n] (e : m ≃ n) (Q : Matrix m m R) (A : Matrix n n R) :
    (Q.submatrix e.symm e.symm)ᵀ * A * Q.submatrix e.symm e.symm =
      (Qᵀ * A.submatrix e e * Q).submatrix e.symm e.symm := by
  ext i j
  rw [Matrix.mul_apply, submatrix_apply, Matrix.mul_apply, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp, e.symm_apply_apply]
  congr 1
  exact Finset.sum_congr rfl fun l _ ↦ by
    simp [transpose_apply, submatrix_apply, e.symm_apply_apply]

private lemma isUnit_fromBlocks_diag {p r R : Type*} [CommRing R] [Fintype p] [DecidableEq p]
    [Fintype r] [DecidableEq r] {V : Matrix p p R} (hV : IsUnit V) :
    IsUnit (fromBlocks V (0 : Matrix p r R) (0 : Matrix r p R) (1 : Matrix r r R)) := by
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV
  refine (isUnit_iff_isUnit_det _).mpr ?_
  rw [det_fromBlocks_zero₂₁, det_one, mul_one]
  exact hV_det

private lemma entry_eq_zero_of_posSemidef_diag_zero {m : Type*} [Finite m]
    {M : Matrix m m ℝ} (hM : M.PosSemidef) {j : m} (hj : M j j = 0) :
    (∀ i : m, M i j = 0) ∧ (∀ k : m, M j k = 0) := by
  have := Fintype.ofFinite m
  classical
  have hquad : RCLike.re (star (Pi.single j (1 : ℝ)) ⬝ᵥ (M *ᵥ Pi.single j 1)) = 0 := by
    simp [dotProduct, mulVec, Pi.single_apply, hj]
  have hcol := hM.mulVec_eq_zero_of_re_dotProduct_eq_zero hquad
  have hcol_i : ∀ i : m, M i j = 0 := fun i ↦ by
    have hi := congrFun hcol i
    simpa [mulVec, dotProduct, Pi.single_apply] using hi
  refine ⟨hcol_i, fun k ↦ ?_⟩
  rw [show M j k = M k j from hM.isHermitian.isSymm.apply k j]
  exact hcol_i k

end PrivateHelpers

section SimultaneousCongruencePSD

/-- **Simultaneous congruence diagonalization of two positive-semidefinite matrices.**
Given positive-semidefinite real symmetric matrices `B, W : Matrix n n ℝ`, there exist an invertible
matrix `P : Matrix n n ℝ` and entrywise nonnegative diagonal vectors `dB, dW : n → ℝ` such that
`Pᵀ * B * P = diagonal dB` and `Pᵀ * W * P = diagonal dW`. -/
theorem PosSemidef.exists_simultaneous_congruence_diag {n : Type*} [Fintype n] [DecidableEq n]
    {B W : Matrix n n ℝ} (hB : B.PosSemidef) (hW : W.PosSemidef) :
    ∃ (P : Matrix n n ℝ) (dB dW : n → ℝ),
      IsUnit P ∧ Pᵀ * B * P = diagonal dB ∧ Pᵀ * W * P = diagonal dW ∧
        (∀ i, 0 ≤ dB i) ∧ (∀ i, 0 ≤ dW i) := by
  let S : Matrix n n ℝ := B + W
  have hS : S.PosSemidef := hB.add hW
  let U : Matrix n n ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let σ : n → ℝ := hS.isHermitian.eigenvalues
  have hU_unit : IsUnit U := by
    refine ⟨⟨U, Uᵀ, ?_, ?_⟩, rfl⟩
    · have h := Unitary.coe_mul_star_self hS.isHermitian.eigenvectorUnitary
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
    · have h := Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
      simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using h
  have hUSU : Uᵀ * S * U = diagonal σ := by
    have h := hS.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, σ, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  have hσ_nonneg : ∀ i, 0 ≤ σ i := hS.eigenvalues_nonneg
  let Spos := {i : n // 0 < σ i}
  let Szero := {i : n // σ i = 0}
  let eSum : Spos ⊕ Szero ≃ n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i ↦ if hp : 0 < σ i then Sum.inl ⟨i, hp⟩
        else Sum.inr ⟨i, le_antisymm (le_of_not_gt hp) (hσ_nonneg i)⟩
      left_inv := by
        rintro (⟨i, h⟩ | ⟨i, h⟩)
        · simp [h]
        · simp [h]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  let p := Fintype.card Spos
  let r := Fintype.card Szero
  let e : Fin p ⊕ Fin r ≃ n :=
    ((Fintype.equivFin Spos).symm.sumCongr (Fintype.equivFin Szero).symm).trans eSum
  let Btil : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ := (Uᵀ * B * U).submatrix e e
  let Wtil : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ := (Uᵀ * W * U).submatrix e e
  have hBtil : Btil.PosSemidef :=
    (posSemidef_submatrix_equiv e).mpr (by
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        hB.conjTranspose_mul_mul_same U)
  have hWtil : Wtil.PosSemidef :=
    (posSemidef_submatrix_equiv e).mpr (by
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
        hW.conjTranspose_mul_mul_same U)
  have hSum_til : Btil + Wtil = (Uᵀ * S * U).submatrix e e := by
    ext i j
    simp [Btil, Wtil, S, Matrix.mul_add, Matrix.add_mul]
  let σp : Fin p → ℝ := fun i ↦ σ (e (Sum.inl i))
  have hσp_pos : ∀ i : Fin p, 0 < σp i := fun i ↦ ((Fintype.equivFin Spos).symm i).property
  have hσr_zero : ∀ j : Fin r, σ (e (Sum.inr j)) = 0 :=
      fun j ↦ ((Fintype.equivFin Szero).symm j).property
  have hBW_diag0 : ∀ j : Fin r, Btil (Sum.inr j) (Sum.inr j) = 0 ∧
      Wtil (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    have hsum0 : Btil (Sum.inr j) (Sum.inr j) + Wtil (Sum.inr j) (Sum.inr j) = 0 := by
      have h := congrFun (congrFun hSum_til (Sum.inr j)) (Sum.inr j)
      simpa [hUSU, hσr_zero j] using h
    have hB0 : 0 ≤ Btil (Sum.inr j) (Sum.inr j) := by
      simpa [dotProduct, mulVec, Pi.single_apply] using
        hBtil.dotProduct_mulVec_nonneg (Pi.single (Sum.inr j) 1)
    have hW0 : 0 ≤ Wtil (Sum.inr j) (Sum.inr j) := by
      simpa [dotProduct, mulVec, Pi.single_apply] using
        hWtil.dotProduct_mulVec_nonneg (Pi.single (Sum.inr j) 1)
    exact ⟨by linarith, by linarith⟩
  have hBtil_blocks : Btil = fromBlocks (Btil.submatrix Sum.inl Sum.inl) 0 0 0 := by
    ext (i | j) (k | l)
    · rfl
    · exact (entry_eq_zero_of_posSemidef_diag_zero hBtil (hBW_diag0 l).1).1 (Sum.inl i)
    · exact (entry_eq_zero_of_posSemidef_diag_zero hBtil (hBW_diag0 j).1).2 (Sum.inl k)
    · exact (entry_eq_zero_of_posSemidef_diag_zero hBtil (hBW_diag0 l).1).1 (Sum.inr j)
  have hWtil_blocks : Wtil = fromBlocks (Wtil.submatrix Sum.inl Sum.inl) 0 0 0 := by
    ext (i | j) (k | l)
    · rfl
    · exact (entry_eq_zero_of_posSemidef_diag_zero hWtil (hBW_diag0 l).2).1 (Sum.inl i)
    · exact (entry_eq_zero_of_posSemidef_diag_zero hWtil (hBW_diag0 j).2).2 (Sum.inl k)
    · exact (entry_eq_zero_of_posSemidef_diag_zero hWtil (hBW_diag0 l).2).1 (Sum.inr j)
  let B11 : Matrix (Fin p) (Fin p) ℝ := Btil.submatrix Sum.inl Sum.inl
  let W11 : Matrix (Fin p) (Fin p) ℝ := Wtil.submatrix Sum.inl Sum.inl
  have hB11_symm : B11.IsSymm := by
    ext i k; exact hBtil.isHermitian.isSymm.apply (Sum.inl i) (Sum.inl k)
  have hBW11 : B11 + W11 = diagonal σp := by
    ext i k
    have h := congrFun (congrFun hSum_til (Sum.inl i)) (Sum.inl k)
    by_cases hik : i = k
    · subst hik; simpa [B11, W11, hUSU, σp] using h
    · simpa [B11, W11, hUSU, hik] using h
  have hDiag_pd : (diagonal σp).PosDef := posDef_diagonal_iff.mpr hσp_pos
  obtain ⟨V1, d1, hV1_unit, hV1_sum, hV1_B⟩ :=
    hDiag_pd.exists_simultaneous_congruence_diag hB11_symm
  have hV1_W : V1ᵀ * W11 * V1 = diagonal (fun i ↦ 1 - d1 i) := by
    have hW11_eq : W11 = diagonal σp - B11 := eq_sub_of_add_eq' hBW11
    rw [hW11_eq, Matrix.mul_sub, Matrix.sub_mul, hV1_sum, hV1_B, ← diagonal_one, diagonal_sub]
  let Qblk : Matrix (Fin p ⊕ Fin r) (Fin p ⊕ Fin r) ℝ := fromBlocks V1 0 0 1
  let Q : Matrix n n ℝ := Qblk.submatrix e.symm e.symm
  have hQ_unit : IsUnit Q := isUnit_reindex_self e (isUnit_fromBlocks_diag hV1_unit)
  let P : Matrix n n ℝ := U * Q
  have hP_unit : IsUnit P := hU_unit.mul hQ_unit
  let dB : n → ℝ := Sum.elim d1 (fun _ ↦ 0) ∘ e.symm
  let dW : n → ℝ := Sum.elim (fun i ↦ 1 - d1 i) (fun _ ↦ 0) ∘ e.symm
  have hQblkT : Qblkᵀ = fromBlocks V1ᵀ 0 0 1 := by
    ext (i | j) (k | l) <;> simp [Qblk, Matrix.one_apply, eq_comm]
  have hPBP : Pᵀ * B * P = diagonal dB := by
    have h1 : Pᵀ * B * P = Qᵀ * (Uᵀ * B * U) * Q := by
      simp only [P, transpose_mul, Matrix.mul_assoc]
    rw [h1]
    dsimp only [Q]
    rw [conj_submatrix_eq_submatrix_conj e Qblk (Uᵀ * B * U)]
    change (Qblkᵀ * Btil * Qblk).submatrix e.symm e.symm = diagonal dB
    have hblk : Qblkᵀ * Btil * Qblk = fromBlocks (diagonal d1) 0 0 0 := by
      rw [hQblkT, hBtil_blocks, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, zero_mul, Matrix.zero_mul, Matrix.mul_one]
      change fromBlocks (V1ᵀ * B11 * V1) 0 0 0 = _
      rw [hV1_B]
    rw [hblk]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [submatrix_apply, diagonal_apply_eq, dB, Function.comp_apply]
      rcases e.symm a with i | j <;> simp
    · simp only [submatrix_apply, diagonal_apply_ne _ hab]
      rcases ha : e.symm a with i | j <;> rcases hb : e.symm b with k | l
      · simp only [fromBlocks_apply₁₁]
        exact diagonal_apply_ne _ fun h ↦ hab (e.symm.injective (by rw [ha, hb, h]))
      · simp [fromBlocks]
      · simp [fromBlocks]
      · simp [fromBlocks]
  have hPWP : Pᵀ * W * P = diagonal dW := by
    have h1 : Pᵀ * W * P = Qᵀ * (Uᵀ * W * U) * Q := by
      simp only [P, transpose_mul, Matrix.mul_assoc]
    rw [h1]
    dsimp only [Q]
    rw [conj_submatrix_eq_submatrix_conj e Qblk (Uᵀ * W * U)]
    change (Qblkᵀ * Wtil * Qblk).submatrix e.symm e.symm = diagonal dW
    have hblk : Qblkᵀ * Wtil * Qblk = fromBlocks (diagonal (fun i ↦ 1 - d1 i)) 0 0 0 := by
      rw [hQblkT, hWtil_blocks, fromBlocks_multiply, fromBlocks_multiply]
      simp only [Matrix.mul_zero, add_zero, zero_mul, Matrix.zero_mul, Matrix.mul_one]
      change fromBlocks (V1ᵀ * W11 * V1) 0 0 0 = _
      rw [hV1_W]
    rw [hblk]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [submatrix_apply, diagonal_apply_eq, dW, Function.comp_apply]
      rcases e.symm a with i | j <;> simp
    · simp only [submatrix_apply, diagonal_apply_ne _ hab]
      rcases ha : e.symm a with i | j <;> rcases hb : e.symm b with k | l
      · simp only [fromBlocks_apply₁₁]
        exact diagonal_apply_ne _ fun h ↦ hab (e.symm.injective (by rw [ha, hb, h]))
      · simp [fromBlocks]
      · simp [fromBlocks]
      · simp [fromBlocks]
  exact ⟨P, dB, dW, hP_unit, hPBP, hPWP,
    (posSemidef_iff_forall_nonneg_of_congruence_diag hP_unit hPBP).mp hB,
    (posSemidef_iff_forall_nonneg_of_congruence_diag hP_unit hPWP).mp hW⟩

/-- **Three-block simultaneous congruence diagonalization of positive-semidefinite matrices.**
Given positive-semidefinite real symmetric matrices `B, W : Matrix n n ℝ`, there exist
`k, s, r : ℕ`, a block reindexing `e : Fin k ⊕ Fin s ⊕ Fin r ≃ n`, an invertible matrix
`P : Matrix n n ℝ`, and diagonal entries `α : Fin k → ℝ` (`0 < α i`), `β : Fin k → ℝ` (`0 ≤ β i`),
and `γ : Fin s → ℝ` (`0 < γ j`) such that `(Pᵀ * B * P).submatrix e e` has diagonal
`α ⊕ 0 ⊕ 0` and `(Pᵀ * W * P).submatrix e e` has diagonal `β ⊕ γ ⊕ 0`. -/
theorem PosSemidef.exists_simultaneous_congruence_block_diag {n : Type*} [Fintype n] [DecidableEq n]
    {B W : Matrix n n ℝ} (hB : B.PosSemidef) (hW : W.PosSemidef) :
    ∃ (k s r : ℕ) (e : Fin k ⊕ Fin s ⊕ Fin r ≃ n) (P : Matrix n n ℝ)
      (α : Fin k → ℝ) (β : Fin k → ℝ) (γ : Fin s → ℝ),
      IsUnit P ∧ (∀ i, 0 < α i) ∧ (∀ i, 0 ≤ β i) ∧ (∀ j, 0 < γ j) ∧
        (Pᵀ * B * P).submatrix e e =
          diagonal (Sum.elim α (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))) ∧
        (Pᵀ * W * P).submatrix e e =
          diagonal (Sum.elim β (Sum.elim γ (fun _ ↦ 0))) := by
  obtain ⟨P, dB, dW, hP_unit, hPBP, hPWP, hdB, hdW⟩ :=
    hB.exists_simultaneous_congruence_diag hW
  let SB := {i : n // 0 < dB i}
  let SW := {i : n // dB i = 0 ∧ 0 < dW i}
  let SZ := {i : n // dB i = 0 ∧ dW i = 0}
  let eSum : SB ⊕ SW ⊕ SZ ≃ n :=
    { toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
      invFun := fun i ↦ if hb : 0 < dB i then Sum.inl ⟨i, hb⟩
        else if hw : 0 < dW i then
          Sum.inr (Sum.inl ⟨i, le_antisymm (le_of_not_gt hb) (hdB i), hw⟩)
        else Sum.inr (Sum.inr ⟨i, le_antisymm (le_of_not_gt hb) (hdB i),
          le_antisymm (le_of_not_gt hw) (hdW i)⟩)
      left_inv := by
        rintro (⟨i, h⟩ | ⟨i, hB0, hW0⟩ | ⟨i, hB0, hW0⟩)
        · simp [h]
        · simp [hB0, hW0]
        · simp [hB0, hW0]
      right_inv := fun i ↦ by dsimp only; split_ifs <;> rfl }
  let e : Fin (Fintype.card SB) ⊕ Fin (Fintype.card SW) ⊕ Fin (Fintype.card SZ) ≃ n :=
    ((Fintype.equivFin SB).symm.sumCongr
      ((Fintype.equivFin SW).symm.sumCongr (Fintype.equivFin SZ).symm)).trans eSum
  let α : Fin (Fintype.card SB) → ℝ := fun i ↦ dB (e (Sum.inl i))
  let β : Fin (Fintype.card SB) → ℝ := fun i ↦ dW (e (Sum.inl i))
  let γ : Fin (Fintype.card SW) → ℝ := fun j ↦ dW (e (Sum.inr (Sum.inl j)))
  refine ⟨_, _, _, e, P, α, β, γ, hP_unit,
    fun i ↦ ((Fintype.equivFin SB).symm i).property,
    fun i ↦ hdW _,
    fun j ↦ ((Fintype.equivFin SW).symm j).property.2, ?_, ?_⟩
  · rw [hPBP]; ext u v
    by_cases huv : u = v
    · subst huv; simp only [submatrix_apply, diagonal_apply_eq]
      rcases u with i | j | l
      · rfl
      · exact ((Fintype.equivFin SW).symm j).property.1
      · exact ((Fintype.equivFin SZ).symm l).property.1
    · simp [submatrix_apply, huv, e.injective.ne huv]
  · rw [hPWP]; ext u v
    by_cases huv : u = v
    · subst huv; simp only [submatrix_apply, diagonal_apply_eq]
      rcases u with i | j | l
      · rfl
      · rfl
      · exact ((Fintype.equivFin SZ).symm l).property.2
    · simp [submatrix_apply, huv, e.injective.ne huv]

end SimultaneousCongruencePSD

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- **Non-vacuity witness on `Fin 2`**: two non-commuting singular positive-semidefinite
`2 × 2` real symmetric matrices admit simultaneous congruence diagonalization with nonnegative
diagonal entries. -/
theorem psdSimultaneousCongruence_fin_two_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
    B.PosSemidef ∧ W.PosSemidef ∧ B * W ≠ W * B ∧
      ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (dB dW : Fin 2 → ℝ),
        IsUnit P ∧ Pᵀ * B * P = diagonal dB ∧ Pᵀ * W * P = diagonal dW ∧
          (∀ i, 0 ≤ dB i) ∧ (∀ i, 0 ≤ dW i) := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 1]]
  have hB : B.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [B]))
      fun x ↦ ?_
    have hq : star x ⬝ᵥ B *ᵥ x = (x 0) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, B]; ring
    rw [hq]; exact sq_nonneg (x 0)
  have hW : W.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [W]))
      fun x ↦ ?_
    have hq : star x ⬝ᵥ W *ᵥ x = (x 0 + x 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, W]; ring
    rw [hq]; exact sq_nonneg (x 0 + x 1)
  have hnc : B * W ≠ W * B := fun h ↦ by
    have h10 := congrFun (congrFun h 1) 0
    simp [B, W, Matrix.mul_apply, Fin.sum_univ_two] at h10
  exact ⟨hB, hW, hnc, hB.exists_simultaneous_congruence_diag hW⟩

/-- **Sharpness witness on `Fin 2`**: dropping positive semidefiniteness allows indefinite
symmetric pairs `B = ![![0, 1], ![1, 0]]` and `W = ![![1, 0], ![0, -1]]` that cannot be
simultaneously congruence-diagonalized over `ℝ` (any congruence `Pᵀ * B * P = diagonal dB` forces
`dB = 0` when `W` is congruent to a diagonal matrix with opposite signs, contradicting
`IsUnit B`). -/
theorem not_psdSimultaneousCongruence_indefinite_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
    B.IsSymm ∧ W.IsSymm ∧ ¬ B.PosSemidef ∧ ¬ W.PosSemidef ∧
      ¬ ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (dB dW : Fin 2 → ℝ),
        IsUnit P ∧ Pᵀ * B * P = diagonal dB ∧ Pᵀ * W * P = diagonal dW := by
  dsimp only
  set B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  set W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, -1]]
  have hB_symm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hW_symm : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have hB_not : ¬ B.PosSemidef := fun h ↦ by
    have hq := h.dotProduct_mulVec_nonneg ![1, -1]
    simp [dotProduct, mulVec, Fin.sum_univ_two, B] at hq
    linarith
  have hW_not : ¬ W.PosSemidef := fun h ↦ by
    have hq := h.dotProduct_mulVec_nonneg ![0, 1]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, W, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hq
    norm_num at hq
  refine ⟨hB_symm, hW_symm, hB_not, hW_not, ?_⟩
  rintro ⟨P, dB, dW, hP, hPBP, hPWP⟩
  have h01_B := congrFun (congrFun hPBP 0) 1
  have h01_W := congrFun (congrFun hPWP 0) 1
  simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, B, W, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    at h01_B h01_W
  have hdetP : P.det ≠ 0 := ((isUnit_iff_isUnit_det P).mp hP).ne_zero
  rw [det_fin_two] at hdetP
  have hc1 : (P 0 0 ^ 2 + P 1 0 ^ 2) * P 1 1 = 0 := by
    linear_combination P 0 0 * h01_B - P 1 0 * h01_W
  have hc2 : (P 0 0 ^ 2 + P 1 0 ^ 2) * P 0 1 = 0 := by
    linear_combination P 1 0 * h01_B + P 0 0 * h01_W
  have hcol0 : P 0 0 ^ 2 + P 1 0 ^ 2 ≠ 0 := fun h0 ↦ by
    have h00 : P 0 0 = 0 := by nlinarith [sq_nonneg (P 1 0)]
    have h10 : P 1 0 = 0 := by nlinarith [sq_nonneg (P 0 0)]
    exact hdetP (by simp [h00, h10])
  have h11 : P 1 1 = 0 := (mul_eq_zero.mp hc1).resolve_left hcol0
  have h01 : P 0 1 = 0 := (mul_eq_zero.mp hc2).resolve_left hcol0
  exact hdetP (by simp [h11, h01])

end Witnesses

end Matrix
