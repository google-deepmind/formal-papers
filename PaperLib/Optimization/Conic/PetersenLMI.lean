/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.SProcedure
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Strict Negative-Definite Loewner Calculus, Nested Block Schur, and Petersen's Uncertainty LMI

For real finite-dimensional matrices, this module develops the strict negative-definite Loewner
calculus (`(-M).PosDef`), nested $3$-block Schur-complement equivalences for Petersen's quadratic
uncertainty LMI, Petersen's matrix uncertainty lemma in both non-strict (`≤ 0`) and strict
(`(-·).PosDef`) forms, and concrete two-dimensional non-vacuity and contraction-sharpness
witnesses. All results are proved under standard Lean axioms.

1. **Strict negative-definite Loewner calculus**: `M ≤ 0` from `(-M).PosDef`
   (`Matrix.posSemidef_of_neg_posDef`), quadratic-form characterization
   (`Matrix.neg_posDef_iff_isSymm_and_forall_dotProduct_neg`,
   `Matrix.dotProduct_mulVec_neg_of_neg_posDef`), Loewner downward monotonicity
   (`Matrix.neg_posDef_of_le_neg_posDef`), and congruence invariance under injective and invertible
   matrices (`Matrix.neg_posDef_transpose_mul_mul`, `Matrix.neg_posDef_mul_mul_transpose`,
   `Matrix.neg_posDef_transpose_mul_mul_of_isUnit`,
   `Matrix.neg_posDef_mul_mul_transpose_of_isUnit`).
2. **Nested $3$-block Schur equivalence**: the $(n \oplus p) \oplus q$ block matrix
   `Matrix.petersenBlockLMI Y H E γ`, symmetry characterization (`Matrix.isSymm_petersenBlockLMI`,
   `Matrix.petersenBlockLMI_isSymm_iff`), and exact equivalences
   `petersenBlockLMI Y H E γ ≤ 0 ↔ Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) ≤ 0` and
   `(-petersenBlockLMI Y H E γ).PosDef ↔ (-(Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E))).PosDef` for
   `0 < γ`.
3. **Petersen's matrix uncertainty lemma**: the fundamental quadratic bound
   `H * F * E + (H * F * E)ᵀ ≤ γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E)` whenever `0 < γ` and `Fᵀ * F ≤ 1`
   (together with the dual `F * Fᵀ ≤ 1` bound), and sufficiency criteria from both the expanded
   Riccati-type inequality and `Matrix.petersenBlockLMI`.
4. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` matrices demonstrating strict
   feasibility of `Matrix.petersenBlockLMI` across all contractive perturbations `Fᵀ * F ≤ 1`, and
   sharpness showing that relaxing `Fᵀ * F ≤ 1` can destroy negative semidefiniteness.

## Main definitions

- `Matrix.petersenBlockLMI`: nested $3$-block matrix on `(n ⊕ p) ⊕ q` representing Petersen's
  quadratic uncertainty LMI.

## Main results

- `Matrix.posSemidef_of_neg_posDef`, `Matrix.neg_posDef_iff_isSymm_and_forall_dotProduct_neg`,
  `Matrix.dotProduct_mulVec_neg_of_neg_posDef`, `Matrix.neg_posDef_of_le_neg_posDef`,
  `Matrix.neg_posDef_transpose_mul_mul`, `Matrix.neg_posDef_mul_mul_transpose`,
  `Matrix.neg_posDef_transpose_mul_mul_of_isUnit`,
  `Matrix.neg_posDef_mul_mul_transpose_of_isUnit`: strict negative-definite Loewner calculus and
  congruence invariance.
- `Matrix.petersenBlockLMI_def`, `Matrix.petersenBlockLMI_apply`,
  `Matrix.toBlocks₁₁_petersenBlockLMI`, `Matrix.toBlocks₁₂_petersenBlockLMI`,
  `Matrix.toBlocks₂₁_petersenBlockLMI`, `Matrix.toBlocks₂₂_petersenBlockLMI`,
  `Matrix.isSymm_petersenBlockLMI`, `Matrix.petersenBlockLMI_isSymm_iff`,
  `Matrix.petersenBlockLMI_le_zero_iff`, `Matrix.neg_petersenBlockLMI_posDef_iff`: Petersen's
  $3$-block LMI matrix API, symmetry, and nested Schur-complement equivalences.
- `Matrix.quadratic_uncertainty_bound`,
  `Matrix.quadratic_uncertainty_bound_of_mul_transpose_le_one`,
  `Matrix.le_zero_add_uncertainty_of_le_zero`, `Matrix.neg_posDef_add_uncertainty_of_neg_posDef`,
  `Matrix.le_zero_add_uncertainty_of_petersenBlockLMI_le_zero`,
  `Matrix.neg_posDef_add_uncertainty_of_neg_petersenBlockLMI_posDef`: Petersen's matrix
  uncertainty lemma and block LMI sufficiency corollaries.
- `Matrix.exists_petersenBlockLMI_witness_fin_two`,
  `Matrix.exists_petersen_uncertainty_sharpness_fin_two`: concrete `Fin 2` non-vacuity and
  contraction-sharpness witnesses.

## References

- I. R. Petersen, *A stabilization algorithm for a class of uncertain linear systems*,
  Systems & Control Letters **8** (1987).
- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan,
  *Linear Matrix Inequalities in System and Control Theory*, SIAM, 1994.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`, `ISBN 978-0-521-83378-3`.
* Tianliang Zhang, Feiqi Deng, Peng Shi, *Non-fragile Finite-time Stabilization for Discrete
  Mean-field Stochastic Systems*, arXiv:2208.01414 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix MatrixOrder

namespace Matrix

/-! ### Strict Negative-Definite Loewner Calculus and Congruence Invariance -/

section NegPosDefCalculus

variable {m n : Type*}

/-- If `-M` is positive definite, then `M ≤ 0` in the Loewner order. -/
theorem posSemidef_of_neg_posDef {M : Matrix n n ℝ} (hM : (-M).PosDef) : M ≤ 0 := by
  rw [Matrix.le_iff, zero_sub]
  exact hM.posSemidef

/-- A real square matrix `M` satisfies `(-M).PosDef` if and only if `M` is symmetric and
`x ⬝ᵥ M *ᵥ x < 0` for every nonzero vector `x`. -/
theorem neg_posDef_iff_isSymm_and_forall_dotProduct_neg [Fintype n] {M : Matrix n n ℝ} :
    (-M).PosDef ↔ M.IsSymm ∧ ∀ ⦃x : n → ℝ⦄, x ≠ 0 → x ⬝ᵥ M *ᵥ x < 0 := by
  rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm, IsSymm, transpose_neg, neg_inj]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos]

/-- If `(-M).PosDef`, then `x ⬝ᵥ M *ᵥ x < 0` for every nonzero vector `x`. -/
theorem dotProduct_mulVec_neg_of_neg_posDef [Fintype n] {M : Matrix n n ℝ} (hM : (-M).PosDef)
    {x : n → ℝ} (hx : x ≠ 0) : x ⬝ᵥ M *ᵥ x < 0 :=
  (neg_posDef_iff_isSymm_and_forall_dotProduct_neg.mp hM).2 hx

/-- Downward Loewner monotonicity of strict negative definiteness: if `(-B).PosDef` and `A ≤ B`,
then `(-A).PosDef`. -/
theorem neg_posDef_of_le_neg_posDef {A B : Matrix n n ℝ} (hB : (-B).PosDef) (hle : A ≤ B) :
    (-A).PosDef := by
  have hdecomp : -A = -B + (B - A) := by abel
  rw [hdecomp]
  exact hB.add_posSemidef (Matrix.le_iff.mp hle)

/-- Strict negative definiteness is preserved by congruence with an injective matrix on the right:
if `(-M).PosDef` and `Function.Injective T.mulVec`, then `(-(Tᵀ * M * T)).PosDef`. -/
theorem neg_posDef_transpose_mul_mul [Fintype n] [Fintype m] {M : Matrix n n ℝ}
    (hM : (-M).PosDef) {T : Matrix n m ℝ} (hT : Function.Injective T.mulVec) :
    (-(Tᵀ * M * T)).PosDef := by
  have hneg : -(Tᵀ * M * T) = Tᴴ * (-M) * T := by
    simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg]
  exact hM.conjTranspose_mul_mul_same hT

/-- Strict negative definiteness is preserved by congruence with a row-injective matrix on the
left: if `(-M).PosDef` and `Function.Injective T.vecMul`, then `(-(T * M * Tᵀ)).PosDef`. -/
theorem neg_posDef_mul_mul_transpose [Fintype n] [Fintype m] {M : Matrix n n ℝ}
    (hM : (-M).PosDef) {T : Matrix m n ℝ} (hT : Function.Injective T.vecMul) :
    (-(T * M * Tᵀ)).PosDef := by
  have hneg : -(T * M * Tᵀ) = T * (-M) * Tᴴ := by
    simp only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg]
  exact hM.mul_mul_conjTranspose_same hT

/-- Congruence equivalence for strict negative definiteness under an invertible matrix on the
right: if `IsUnit T`, then `(-(Tᵀ * M * T)).PosDef ↔ (-M).PosDef`. -/
theorem neg_posDef_transpose_mul_mul_of_isUnit [Fintype n] [DecidableEq n]
    {M T : Matrix n n ℝ} (hT : IsUnit T) : (-(Tᵀ * M * T)).PosDef ↔ (-M).PosDef := by
  have hneg : -(Tᵀ * M * T) = star T * (-M) * T := by
    simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg]
  exact Matrix.IsUnit.posDef_star_left_conjugate_iff hT

/-- Congruence equivalence for strict negative definiteness under an invertible matrix on the
left: if `IsUnit T`, then `(-(T * M * Tᵀ)).PosDef ↔ (-M).PosDef`. -/
theorem neg_posDef_mul_mul_transpose_of_isUnit [Fintype n] [DecidableEq n]
    {M T : Matrix n n ℝ} (hT : IsUnit T) : (-(T * M * Tᵀ)).PosDef ↔ (-M).PosDef := by
  have hneg : -(T * M * Tᵀ) = T * (-M) * star T := by
    simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg]
  exact Matrix.IsUnit.posDef_star_right_conjugate_iff hT

end NegPosDefCalculus

/-! ### Nested Three-Block Schur Complements for Petersen's Uncertainty LMI -/

section PetersenBlockLMI

variable {n p q : Type*}

/-- The nested $3 \times 3$ block matrix on `(n ⊕ p) ⊕ q` representing Petersen's quadratic
uncertainty LMI: `[[Y, H, Eᵀ], [Hᵀ, -(γ⁻¹ • 1), 0], [E, 0, -(γ • 1)]]`. -/
def petersenBlockLMI [DecidableEq p] [DecidableEq q] (Y : Matrix n n ℝ) (H : Matrix n p ℝ)
    (E : Matrix q n ℝ) (γ : ℝ) : Matrix ((n ⊕ p) ⊕ q) ((n ⊕ p) ⊕ q) ℝ :=
  fromBlocks (fromBlocks Y H Hᵀ (-(γ⁻¹ • 1))) (fromRows Eᵀ 0) (fromCols E 0) (-(γ • 1))

/-- Definitional expansion of `Matrix.petersenBlockLMI`. -/
lemma petersenBlockLMI_def [DecidableEq p] [DecidableEq q] (Y : Matrix n n ℝ) (H : Matrix n p ℝ)
    (E : Matrix q n ℝ) (γ : ℝ) :
    petersenBlockLMI Y H E γ =
      fromBlocks (fromBlocks Y H Hᵀ (-(γ⁻¹ • 1))) (fromRows Eᵀ 0) (fromCols E 0) (-(γ • 1)) := by
  rfl

/-- Entrywise evaluation of `Matrix.petersenBlockLMI`. -/
@[simp, grind =]
lemma petersenBlockLMI_apply [DecidableEq p] [DecidableEq q] (Y : Matrix n n ℝ) (H : Matrix n p ℝ)
    (E : Matrix q n ℝ) (γ : ℝ) (i j : (n ⊕ p) ⊕ q) :
    petersenBlockLMI Y H E γ i j =
      fromBlocks (fromBlocks Y H Hᵀ (-(γ⁻¹ • 1))) (fromRows Eᵀ 0) (fromCols E 0) (-(γ • 1))
        i j := by
  rfl

/-- Top-left `(n ⊕ p) × (n ⊕ p)` block of `Matrix.petersenBlockLMI`. -/
@[simp, grind =]
lemma toBlocks₁₁_petersenBlockLMI [DecidableEq p] [DecidableEq q] (Y : Matrix n n ℝ)
    (H : Matrix n p ℝ) (E : Matrix q n ℝ) (γ : ℝ) :
    (petersenBlockLMI Y H E γ).toBlocks₁₁ = fromBlocks Y H Hᵀ (-(γ⁻¹ • 1)) := by
  rfl

/-- Top-right `(n ⊕ p) × q` block of `Matrix.petersenBlockLMI`. -/
@[simp, grind =]
lemma toBlocks₁₂_petersenBlockLMI [DecidableEq p] [DecidableEq q] (Y : Matrix n n ℝ)
    (H : Matrix n p ℝ) (E : Matrix q n ℝ) (γ : ℝ) :
    (petersenBlockLMI Y H E γ).toBlocks₁₂ = fromRows Eᵀ 0 := by
  rfl

/-- Bottom-left `q × (n ⊕ p)` block of `Matrix.petersenBlockLMI`. -/
@[simp, grind =]
lemma toBlocks₂₁_petersenBlockLMI [DecidableEq p] [DecidableEq q] (Y : Matrix n n ℝ)
    (H : Matrix n p ℝ) (E : Matrix q n ℝ) (γ : ℝ) :
    (petersenBlockLMI Y H E γ).toBlocks₂₁ = fromCols E 0 := by
  rfl

/-- Bottom-right `q × q` block of `Matrix.petersenBlockLMI`. -/
@[simp, grind =]
lemma toBlocks₂₂_petersenBlockLMI [DecidableEq p] [DecidableEq q] (Y : Matrix n n ℝ)
    (H : Matrix n p ℝ) (E : Matrix q n ℝ) (γ : ℝ) :
    (petersenBlockLMI Y H E γ).toBlocks₂₂ = -(γ • 1) := by
  rfl

/-- Whenever `Y` is symmetric, `Matrix.petersenBlockLMI Y H E γ` is symmetric. -/
theorem isSymm_petersenBlockLMI [DecidableEq p] [DecidableEq q] {Y : Matrix n n ℝ}
    (hY : Y.IsSymm) (H : Matrix n p ℝ) (E : Matrix q n ℝ) (γ : ℝ) :
    (petersenBlockLMI Y H E γ).IsSymm := by
  simp only [IsSymm, petersenBlockLMI_def, fromBlocks_transpose, transpose_transpose,
    transpose_neg, transpose_smul, transpose_one, transpose_fromRows, transpose_fromCols,
    transpose_zero, hY.eq]

/-- `Matrix.petersenBlockLMI Y H E γ` is symmetric if and only if `Y` is symmetric. -/
theorem petersenBlockLMI_isSymm_iff [DecidableEq p] [DecidableEq q] {Y : Matrix n n ℝ}
    {H : Matrix n p ℝ} {E : Matrix q n ℝ} {γ : ℝ} :
    (petersenBlockLMI Y H E γ).IsSymm ↔ Y.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ isSymm_petersenBlockLMI h H E γ⟩
  ext i j
  simpa using h.apply (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl j))

private lemma inv_smul_one {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix m m ℝ))⁻¹ = c⁻¹ • (1 : Matrix m m ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma petersen_outer_schur_add [Fintype q] [DecidableEq p] [DecidableEq q]
    (Y : Matrix n n ℝ) (H : Matrix n p ℝ) (E : Matrix q n ℝ) {γ : ℝ} (hγ : 0 < γ) :
    fromBlocks Y H Hᵀ (-(γ⁻¹ • 1)) +
        fromRows Eᵀ (0 : Matrix p q ℝ) * (γ • (1 : Matrix q q ℝ))⁻¹ *
          (fromRows Eᵀ (0 : Matrix p q ℝ))ᵀ =
      fromBlocks (Y + γ⁻¹ • (Eᵀ * E)) H Hᵀ (-(γ⁻¹ • 1)) := by
  simp only [inv_smul_one hγ.ne', transpose_fromRows, transpose_transpose, transpose_zero,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, fromRows_mul_fromCols, Matrix.mul_zero,
    Matrix.zero_mul, fromBlocks_smul, smul_zero, fromBlocks_add, add_zero]

private lemma petersen_inner_schur_eq [Fintype p] [DecidableEq p] [Fintype q]
    (Y : Matrix n n ℝ) (H : Matrix n p ℝ) (E : Matrix q n ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (Y + γ⁻¹ • (Eᵀ * E)) + H * (γ⁻¹ • (1 : Matrix p p ℝ))⁻¹ * Hᵀ =
      Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) := by
  rw [inv_smul_one (inv_pos.mpr hγ).ne', inv_inv, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]
  abel

/-- **Nested $3$-block Schur complement equivalence (non-strict)**: for `0 < γ`,
`petersenBlockLMI Y H E γ ≤ 0` if and only if `Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) ≤ 0`. -/
theorem petersenBlockLMI_le_zero_iff [Finite n] [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] {Y : Matrix n n ℝ} {H : Matrix n p ℝ} {E : Matrix q n ℝ} {γ : ℝ}
    (hγ : 0 < γ) :
    petersenBlockLMI Y H E γ ≤ 0 ↔ Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) ≤ 0 := by
  have hq : (γ • (1 : Matrix q q ℝ)).PosDef := PosDef.one.smul hγ
  have hp : (γ⁻¹ • (1 : Matrix p p ℝ)).PosDef := PosDef.one.smul (inv_pos.mpr hγ)
  have htrans : (fromRows Eᵀ (0 : Matrix p q ℝ))ᵀ = fromCols E 0 := by
    rw [transpose_fromRows, transpose_transpose, transpose_zero]
  rw [petersenBlockLMI_def, ← htrans]
  rw [fromBlocks_le_zero_iff_of_posDef₂₂ _ (fromRows Eᵀ (0 : Matrix p q ℝ)) hq]
  rw [petersen_outer_schur_add Y H E hγ]
  rw [fromBlocks_le_zero_iff_of_posDef₂₂ _ H hp]
  rw [petersen_inner_schur_eq Y H E hγ]

/-- **Nested $3$-block Schur complement equivalence (strict)**: for `0 < γ`,
`(-petersenBlockLMI Y H E γ).PosDef` if and only if
`(-(Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E))).PosDef`. -/
theorem neg_petersenBlockLMI_posDef_iff [Finite n] [Fintype p] [DecidableEq p] [Fintype q]
    [DecidableEq q] {Y : Matrix n n ℝ} {H : Matrix n p ℝ} {E : Matrix q n ℝ} {γ : ℝ}
    (hγ : 0 < γ) :
    (-petersenBlockLMI Y H E γ).PosDef ↔ (-(Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E))).PosDef := by
  have hq : (γ • (1 : Matrix q q ℝ)).PosDef := PosDef.one.smul hγ
  have hp : (γ⁻¹ • (1 : Matrix p p ℝ)).PosDef := PosDef.one.smul (inv_pos.mpr hγ)
  have htrans : (fromRows Eᵀ (0 : Matrix p q ℝ))ᵀ = fromCols E 0 := by
    rw [transpose_fromRows, transpose_transpose, transpose_zero]
  rw [petersenBlockLMI_def, ← htrans]
  rw [neg_fromBlocks_posDef_iff_of_posDef₂₂ _ (fromRows Eᵀ (0 : Matrix p q ℝ)) hq]
  rw [petersen_outer_schur_add Y H E hγ]
  rw [neg_fromBlocks_posDef_iff_of_posDef₂₂ _ H hp]
  rw [petersen_inner_schur_eq Y H E hγ]

end PetersenBlockLMI

/-! ### Petersen's Matrix Uncertainty Lemma and Block LMI Corollaries -/

section PetersenUncertainty

variable {n p q : Type*}

/-- **Petersen's quadratic uncertainty bound**: for any `H : Matrix n p ℝ`, `F : Matrix p q ℝ`,
`E : Matrix q n ℝ`, and `γ > 0` with `Fᵀ * F ≤ 1`,
`H * F * E + (H * F * E)ᵀ ≤ γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E)`. -/
theorem quadratic_uncertainty_bound [Fintype p] [Fintype q] [DecidableEq q]
    (H : Matrix n p ℝ) (F : Matrix p q ℝ) (E : Matrix q n ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hF : Fᵀ * F ≤ 1) :
    H * F * E + (H * F * E)ᵀ ≤ γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) := by
  let s : ℝ := Real.sqrt γ
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hγ
  have hs_sq : s * s = γ := Real.mul_self_sqrt hγ.le
  have hs_inv_sq : s⁻¹ * s⁻¹ = γ⁻¹ := by rw [← mul_inv, hs_sq]
  have hs_mul_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
  have hs_inv_mul : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_pos.ne'
  let X : Matrix p n ℝ := s • Hᵀ - s⁻¹ • (F * E)
  have hGram : (Xᵀ * X).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hSlack : (γ⁻¹ • (Eᵀ * (1 - Fᵀ * F) * E)).PosSemidef := by
    have hconj : (Eᵀ * (1 - Fᵀ * F) * E).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp hF).conjTranspose_mul_mul_same E
    exact hconj.smul (inv_pos.mpr hγ).le
  have hX_trans : Xᵀ = s • H - s⁻¹ • (Eᵀ * Fᵀ) := by
    simp only [X, transpose_sub, transpose_smul, transpose_transpose, transpose_mul]
  have hX_expand :
      Xᵀ * X =
        γ • (H * Hᵀ) - H * F * E - (H * F * E)ᵀ + γ⁻¹ • (Eᵀ * (Fᵀ * F) * E) := by
    rw [hX_trans]
    have hHFE : H * (F * E) = H * F * E := (Matrix.mul_assoc H F E).symm
    have hHFEt : Eᵀ * Fᵀ * Hᵀ = (H * F * E)ᵀ := by
      rw [transpose_mul, transpose_mul, Matrix.mul_assoc]
    have hGramF : Eᵀ * Fᵀ * (F * E) = Eᵀ * (Fᵀ * F) * E := by
      simp only [Matrix.mul_assoc]
    simp only [X, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub,
      smul_smul, hs_sq, hs_inv_sq, hs_mul_inv, hs_inv_mul, one_smul, hHFE, hHFEt, hGramF]
    abel
  have hSlack_expand :
      γ⁻¹ • (Eᵀ * (1 - Fᵀ * F) * E) = γ⁻¹ • (Eᵀ * E) - γ⁻¹ • (Eᵀ * (Fᵀ * F) * E) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, smul_sub]
  have hId :
      Xᵀ * X + γ⁻¹ • (Eᵀ * (1 - Fᵀ * F) * E) =
        (γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E)) - (H * F * E + (H * F * E)ᵀ) := by
    rw [hX_expand, hSlack_expand]
    abel
  rw [Matrix.le_iff, ← hId]
  exact hGram.add hSlack

/-- Dual form of `Matrix.quadratic_uncertainty_bound` assuming `F * Fᵀ ≤ 1`. -/
theorem quadratic_uncertainty_bound_of_mul_transpose_le_one [Fintype p] [DecidableEq p]
    [Fintype q] (H : Matrix n p ℝ) (F : Matrix p q ℝ) (E : Matrix q n ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hF : F * Fᵀ ≤ 1) :
    H * F * E + (H * F * E)ᵀ ≤ γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) := by
  have hFT : (Fᵀ)ᵀ * Fᵀ ≤ 1 := by simpa only [transpose_transpose] using hF
  have hbound := quadratic_uncertainty_bound Eᵀ Fᵀ Hᵀ (inv_pos.mpr hγ) hFT
  have htrans : (Eᵀ * Fᵀ * Hᵀ + (Eᵀ * Fᵀ * Hᵀ)ᵀ)ᵀ ≤
      (γ⁻¹ • (Eᵀ * Eᵀᵀ) + (γ⁻¹)⁻¹ • (Hᵀᵀ * Hᵀ))ᵀ := by
    rw [Matrix.le_iff, ← transpose_sub, posSemidef_transpose_iff]
    exact Matrix.le_iff.mp hbound
  simpa only [transpose_add, transpose_mul, transpose_transpose, transpose_smul, inv_inv,
    Matrix.mul_assoc, add_comm] using htrans

private lemma add_uncertainty_le [Fintype p] [Fintype q] [DecidableEq q]
    (Y : Matrix n n ℝ) (H : Matrix n p ℝ) (F : Matrix p q ℝ) (E : Matrix q n ℝ) {γ : ℝ}
    (hγ : 0 < γ) (hF : Fᵀ * F ≤ 1) :
    Y + H * F * E + (H * F * E)ᵀ ≤ Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) := by
  rw [add_assoc Y (H * F * E), add_assoc Y (γ • (H * Hᵀ))]
  exact add_le_add le_rfl (quadratic_uncertainty_bound H F E hγ hF)

/-- **Petersen's uncertainty lemma (non-strict)**: if `Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) ≤ 0`
for some `γ > 0`, then `Y + H * F * E + (H * F * E)ᵀ ≤ 0` for every `F` with `Fᵀ * F ≤ 1`. -/
theorem le_zero_add_uncertainty_of_le_zero [Fintype p] [Fintype q] [DecidableEq q]
    {Y : Matrix n n ℝ} {H : Matrix n p ℝ} {F : Matrix p q ℝ} {E : Matrix q n ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hF : Fᵀ * F ≤ 1) (hLMI : Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) ≤ 0) :
    Y + H * F * E + (H * F * E)ᵀ ≤ 0 :=
  (add_uncertainty_le Y H F E hγ hF).trans hLMI

/-- **Petersen's uncertainty lemma (strict)**: if `(-(Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E))).PosDef`
for some `γ > 0`, then `(-(Y + H * F * E + (H * F * E)ᵀ)).PosDef` for every `F` with
`Fᵀ * F ≤ 1`. -/
theorem neg_posDef_add_uncertainty_of_neg_posDef [Fintype p] [Fintype q] [DecidableEq q]
    {Y : Matrix n n ℝ} {H : Matrix n p ℝ} {F : Matrix p q ℝ} {E : Matrix q n ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hF : Fᵀ * F ≤ 1)
    (hLMI : (-(Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E))).PosDef) :
    (-(Y + H * F * E + (H * F * E)ᵀ)).PosDef :=
  neg_posDef_of_le_neg_posDef hLMI (add_uncertainty_le Y H F E hγ hF)

/-- Block LMI sufficiency (non-strict): if `petersenBlockLMI Y H E γ ≤ 0` with `0 < γ`, then
`Y + H * F * E + (H * F * E)ᵀ ≤ 0` for every `F` with `Fᵀ * F ≤ 1`. -/
theorem le_zero_add_uncertainty_of_petersenBlockLMI_le_zero [Finite n] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] {Y : Matrix n n ℝ} {H : Matrix n p ℝ} {F : Matrix p q ℝ}
    {E : Matrix q n ℝ} {γ : ℝ} (hγ : 0 < γ) (hF : Fᵀ * F ≤ 1)
    (hLMI : petersenBlockLMI Y H E γ ≤ 0) :
    Y + H * F * E + (H * F * E)ᵀ ≤ 0 :=
  le_zero_add_uncertainty_of_le_zero hγ hF ((petersenBlockLMI_le_zero_iff hγ).mp hLMI)

/-- Block LMI sufficiency (strict): if `(-petersenBlockLMI Y H E γ).PosDef` with `0 < γ`, then
`(-(Y + H * F * E + (H * F * E)ᵀ)).PosDef` for every `F` with `Fᵀ * F ≤ 1`. -/
theorem neg_posDef_add_uncertainty_of_neg_petersenBlockLMI_posDef [Finite n] [Fintype p]
    [DecidableEq p] [Fintype q] [DecidableEq q] {Y : Matrix n n ℝ} {H : Matrix n p ℝ}
    {F : Matrix p q ℝ} {E : Matrix q n ℝ} {γ : ℝ} (hγ : 0 < γ) (hF : Fᵀ * F ≤ 1)
    (hLMI : (-petersenBlockLMI Y H E γ).PosDef) :
    (-(Y + H * F * E + (H * F * E)ᵀ)).PosDef :=
  neg_posDef_add_uncertainty_of_neg_posDef hγ hF ((neg_petersenBlockLMI_posDef_iff hγ).mp hLMI)

end PetersenUncertainty

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `Fin 2` strict-feasibility witness for `Matrix.petersenBlockLMI`: taking
`Y = diagonal ![-5, -10]`, `H = diagonal ![1, 2]`, `E = diagonal ![2, 1]`, and `γ = 2` satisfies
`(-petersenBlockLMI Y H E γ).PosDef`, certifying `(-(Y + H * F * E + (H * F * E)ᵀ)).PosDef` for
every contractive perturbation `F` (`Fᵀ * F ≤ 1`). -/
theorem exists_petersenBlockLMI_witness_fin_two :
    ∃ (Y H E : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ),
      0 < γ ∧ (-petersenBlockLMI Y H E γ).PosDef ∧
        ∀ F : Matrix (Fin 2) (Fin 2) ℝ, Fᵀ * F ≤ 1 →
          (-(Y + H * F * E + (H * F * E)ᵀ)).PosDef := by
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-5, -10]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let γ : ℝ := 2
  have hγ : 0 < γ := by norm_num [γ]
  have hdiag :
      -(Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E)) = Matrix.diagonal ![1, (3 / 2 : ℝ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, H, E, γ] <;> norm_num
  have hpos : (-(Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E))).PosDef := by
    rw [hdiag]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hLMI : (-petersenBlockLMI Y H E γ).PosDef :=
    (neg_petersenBlockLMI_posDef_iff hγ).mpr hpos
  exact ⟨Y, H, E, γ, hγ, hLMI, fun F hF ↦
    neg_posDef_add_uncertainty_of_neg_petersenBlockLMI_posDef hγ hF hLMI⟩

/-- Concrete `Fin 2` sharpness witness: for `Y = diagonal ![-2, -5]`, `H = diagonal ![1, 2]`,
`E = diagonal ![1, 1]`, and `γ = 1`, `petersenBlockLMI Y H E γ ≤ 0` holds, yet the
non-contractive perturbation `F = 2 • 1` (`¬ Fᵀ * F ≤ 1`) violates
`Y + H * F * E + (H * F * E)ᵀ ≤ 0`. -/
theorem exists_petersen_uncertainty_sharpness_fin_two :
    ∃ (Y H E F : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ),
      0 < γ ∧ petersenBlockLMI Y H E γ ≤ 0 ∧ ¬ Fᵀ * F ≤ 1 ∧
        ¬ Y + H * F * E + (H * F * E)ᵀ ≤ 0 := by
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-2, -5]
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  let F : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
  let γ : ℝ := 1
  have hγ : 0 < γ := one_pos
  have hzero : Y + γ • (H * Hᵀ) + γ⁻¹ • (Eᵀ * E) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, H, E, γ] <;> norm_num
  have hLMI : petersenBlockLMI Y H E γ ≤ 0 :=
    (petersenBlockLMI_le_zero_iff hγ).mpr (by rw [hzero])
  have hnotF : ¬ Fᵀ * F ≤ 1 := by
    intro hle
    have hq := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg ![1, 0]
    simp [F, dotProduct, mulVec, Fin.sum_univ_two] at hq
    norm_num at hq
  have hnotU : ¬ Y + H * F * E + (H * F * E)ᵀ ≤ 0 := by
    intro hle
    have hq := dotProduct_mulVec_nonpos_of_le_zero hle ![1, 0]
    simp [Y, H, E, F, dotProduct, mulVec, Fin.sum_univ_two] at hq
    norm_num at hq
  exact ⟨Y, H, E, F, γ, hγ, hLMI, hnotF, hnotU⟩

end Witnesses

end Matrix
