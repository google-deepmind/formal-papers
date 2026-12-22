module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order

/-!
# Hermitian Slab Quadratic Forms, Schur-Complement Riccati Doubling, and Cayley Midpoint Slabs

This module develops the operator-algebraic and variational foundations of Hermitian two-face slab
quadratic forms, single-slab Dirichlet-to-Neumann (DtN) Schur-complement minimization, iterative
two-slab gluing (Riccati doubling) under neutral modes, and Cayley-transformed midpoint slab
discretizations on canonical `Matrix` carriers over `[RCLike 𝕜]` and `ℂ`.

## Main declarations

- `Matrix.slabQuadForm`, `Matrix.slabBlockMatrix`, `Matrix.slabSchurDtN`,
  `Matrix.slabQuadForm_eq_re_slabBlockMatrix`, `Matrix.isHermitian_slabBlockMatrix`,
  `Matrix.posDef_fst_of_posDef_slabBlockMatrix`, `Matrix.posDef_snd_of_posDef_slabBlockMatrix`,
  `Matrix.posDef_add_of_posDef_slabBlockMatrix`, `Matrix.isHermitian_slabSchurDtN`,
  `Matrix.posSemidef_slabSchurDtN`, `Matrix.posDef_slabSchurDtN_of_posDef_slabBlockMatrix`,
  `Matrix.slabQuadForm_eq_add_schur`, `Matrix.le_slabQuadForm`,
  `Matrix.slabQuadForm_eq_slabSchurDtN_iff`.
- `Matrix.slabGlueP`, `Matrix.slabGlueQ`, `Matrix.slabGlueR`, `Matrix.slabGlueStep`,
  `Matrix.slabGlueIter`, `Matrix.slabQuadForm_add_slabQuadForm_eq`,
  `Matrix.slabQuadForm_slabGlue_le`, `Matrix.slabQuadForm_add_eq_slabGlue_iff`,
  `Matrix.posSemidef_slabBlockMatrix_slabGlue`, `Matrix.posDef_slabGlueP`,
  `Matrix.posDef_slabGlueR`, `Matrix.posSemidef_slabSchurDtN_slabGlue_sub`,
  `Matrix.posSemidef_sub_slabSchurDtN_slabGlue`, `Matrix.posDef_fst_slabGlueIter`,
  `Matrix.posDef_snd_slabGlueIter`, `Matrix.posSemidef_slabBlockMatrix_slabGlueIter`,
  `Matrix.slabDoublingDtN`, `Matrix.posSemidef_slabDoublingDtN`,
  `Matrix.posSemidef_slabDoublingDtN_succ_sub`, `Matrix.posSemidef_sub_slabDoublingDtN`,
  `Matrix.tendsto_re_slabDoublingDtN`, `Matrix.existsUnique_tendsto_slabDoublingDtN`.
- `Matrix.midpointDMinus`, `Matrix.midpointDPlus`, `Matrix.midpointSlabP`, `Matrix.midpointSlabQ`,
  `Matrix.midpointSlabR`, `Matrix.midpointSlabQuadForm_eq`,
  `Matrix.posSemidef_slabBlockMatrix_midpointSlab`, `Matrix.posDef_midpointSlabP`,
  `Matrix.posDef_midpointSlabR`, `Matrix.cayleyDecayFactor`,
  `Matrix.norm_cayleyDecayFactor_lt_one_iff`, `Matrix.norm_cayleyDecayFactor_eq_one_iff`,
  `Matrix.midpointSlab_cayley_equilibrium`, `Matrix.midpointSlab_cayley_flux`.
- `Matrix.midpointSlab_fin_two_witness`, `Matrix.not_le_slabQuadForm_neg_one_fin_two`,
  `Matrix.not_slabQuadForm_slabGlue_le_neg_one_fin_two`.

## References

* Shari Moskow, *A cell problem for the boundary density and approximation of boundary
  correctors in homogenization theory*, arXiv:2610.17026 (2026) (source licensed under CC BY
  4.0).
-/

open Filter
open scoped Topology Matrix ComplexOrder

namespace Matrix

/-! ### Private matrix sesquilinear and positivity helpers -/

section PrivateHelpers

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

private lemma re_star_dotProduct_conjTranspose_mulVec (Q : Matrix n n 𝕜) (u v : n → 𝕜) :
    RCLike.re (star v ⬝ᵥ (Qᴴ *ᵥ u)) = RCLike.re (star u ⬝ᵥ (Q *ᵥ v)) := by
  have hstar : star (star u ⬝ᵥ (Q *ᵥ v)) = star v ⬝ᵥ (Qᴴ *ᵥ u) := by
    rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec]
  rw [← hstar, RCLike.star_def, RCLike.conj_re]

private lemma re_two_mul (z : 𝕜) : RCLike.re (2 * z) = 2 * RCLike.re z := by
  rw [two_mul, map_add, two_mul]

private lemma posSemidef_of_isHermitian_of_forall_re_nonneg {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) (h : ∀ x : n → 𝕜, 0 ≤ RCLike.re (star x ⬝ᵥ (M *ᵥ x))) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ ?_
  rw [RCLike.nonneg_iff]
  exact ⟨h x, hM.im_star_dotProduct_mulVec_self x⟩

private lemma posDef_of_isHermitian_of_forall_re_pos {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) (h : ∀ x : n → 𝕜, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ (M *ᵥ x))) :
    M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hM fun x hx ↦ ?_
  rw [RCLike.pos_iff]
  exact ⟨h x hx, hM.im_star_dotProduct_mulVec_self x⟩

private lemma re_dotProduct_eq_zero_iff_of_posDef {M : Matrix n n 𝕜} (hM : M.PosDef) (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ (M *ᵥ x)) = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hne
  exact (hM.re_dotProduct_pos hne).ne' hx

end PrivateHelpers

end Matrix

@[expose] public section

namespace Matrix

/-! ### Section 1: Hermitian Slab Quadratic Forms and Single-Slab DtN Schur Complements -/

section SlabBlockMatrix

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- The **Hermitian slab block matrix** $\begin{pmatrix} P & Q \\ Q^* & R \end{pmatrix}$ on
`n ⊕ n`. -/
def slabBlockMatrix (P Q R : Matrix n n 𝕜) : Matrix (n ⊕ n) (n ⊕ n) 𝕜 :=
  Matrix.fromBlocks P Q Qᴴ R

/-- Definitional formula for `Matrix.slabBlockMatrix`. -/
theorem slabBlockMatrix_def (P Q R : Matrix n n 𝕜) :
    slabBlockMatrix P Q R = Matrix.fromBlocks P Q Qᴴ R := rfl

@[simp, grind =]
lemma slabBlockMatrix_apply₁₁ (P Q R : Matrix n n 𝕜) (i j : n) :
    slabBlockMatrix P Q R (Sum.inl i) (Sum.inl j) = P i j := rfl

@[simp, grind =]
lemma slabBlockMatrix_apply₁₂ (P Q R : Matrix n n 𝕜) (i j : n) :
    slabBlockMatrix P Q R (Sum.inl i) (Sum.inr j) = Q i j := rfl

@[simp, grind =]
lemma slabBlockMatrix_apply₂₁ (P Q R : Matrix n n 𝕜) (i j : n) :
    slabBlockMatrix P Q R (Sum.inr i) (Sum.inl j) = Qᴴ i j := rfl

@[simp, grind =]
lemma slabBlockMatrix_apply₂₂ (P Q R : Matrix n n 𝕜) (i j : n) :
    slabBlockMatrix P Q R (Sum.inr i) (Sum.inr j) = R i j := rfl

/-- `slabBlockMatrix P Q R` is Hermitian if and only if both `P` and `R` are Hermitian. -/
@[simp, grind =]
lemma isHermitian_slabBlockMatrix_iff {P Q R : Matrix n n 𝕜} :
    (slabBlockMatrix P Q R).IsHermitian ↔ P.IsHermitian ∧ R.IsHermitian := by
  rw [slabBlockMatrix_def, isHermitian_fromBlocks_iff]
  simp [conjTranspose_conjTranspose]

/-- `slabBlockMatrix P Q R` is Hermitian whenever `P` and `R` are Hermitian. -/
theorem isHermitian_slabBlockMatrix {P R : Matrix n n 𝕜} (Q : Matrix n n 𝕜)
    (hP : P.IsHermitian) (hR : R.IsHermitian) :
    (slabBlockMatrix P Q R).IsHermitian :=
  isHermitian_slabBlockMatrix_iff.mpr ⟨hP, hR⟩

/-- Top-left principal positivity: if `(slabBlockMatrix P Q R).PosSemidef`, then `P.PosSemidef`. -/
theorem posSemidef_fst_of_posSemidef_slabBlockMatrix {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) : P.PosSemidef := by
  have hsub : (slabBlockMatrix P Q R).submatrix Sum.inl Sum.inl = P := by ext; rfl
  exact hsub ▸ hB.submatrix Sum.inl

/-- Bottom-right principal positivity: if `(slabBlockMatrix P Q R).PosSemidef`, then
`R.PosSemidef`. -/
theorem posSemidef_snd_of_posSemidef_slabBlockMatrix {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) : R.PosSemidef := by
  have hsub : (slabBlockMatrix P Q R).submatrix Sum.inr Sum.inr = R := by ext; rfl
  exact hsub ▸ hB.submatrix Sum.inr

/-- If `(slabBlockMatrix P Q R).PosDef`, then the top-face block `P` is positive definite. -/
theorem posDef_fst_of_posDef_slabBlockMatrix {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosDef) : P.PosDef := by
  have hsub : (slabBlockMatrix P Q R).submatrix Sum.inl Sum.inl = P := by ext; rfl
  exact hsub ▸ hB.submatrix Sum.inl_injective

/-- If `(slabBlockMatrix P Q R).PosDef`, then the bottom-face block `R` is positive definite. -/
theorem posDef_snd_of_posDef_slabBlockMatrix {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosDef) : R.PosDef := by
  have hsub : (slabBlockMatrix P Q R).submatrix Sum.inr Sum.inr = R := by ext; rfl
  exact hsub ▸ hB.submatrix Sum.inr_injective

/-- If `(slabBlockMatrix P Q R).PosDef`, then `P + R` is positive definite. -/
theorem posDef_add_of_posDef_slabBlockMatrix {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosDef) : (P + R).PosDef :=
  (posDef_fst_of_posDef_slabBlockMatrix hB).add (posDef_snd_of_posDef_slabBlockMatrix hB)

end SlabBlockMatrix

section SlabQuadForm

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The **Hermitian slab quadratic form**
$\mathcal{E}_{P, Q, R}(u, v) = \mathrm{Re}(u^* P u + 2 u^* Q v + v^* R v)$
associated with top-face matrix `P`, cross-face coupling `Q`, and bottom-face matrix `R`. -/
def slabQuadForm (P Q R : Matrix n n 𝕜) (u v : n → 𝕜) : ℝ :=
  RCLike.re (star u ⬝ᵥ (P *ᵥ u) + 2 * (star u ⬝ᵥ (Q *ᵥ v)) + star v ⬝ᵥ (R *ᵥ v))

/-- Definitional formula for `Matrix.slabQuadForm`. -/
theorem slabQuadForm_def (P Q R : Matrix n n 𝕜) (u v : n → 𝕜) :
    slabQuadForm P Q R u v =
      RCLike.re (star u ⬝ᵥ (P *ᵥ u) + 2 * (star u ⬝ᵥ (Q *ᵥ v)) + star v ⬝ᵥ (R *ᵥ v)) := rfl

@[grind =]
lemma slabQuadForm_zero_zero (P Q R : Matrix n n 𝕜) :
    slabQuadForm P Q R 0 0 = 0 := by
  simp [slabQuadForm_def]

@[simp, grind =]
lemma slabQuadForm_zero_right (P Q R : Matrix n n 𝕜) (u : n → 𝕜) :
    slabQuadForm P Q R u 0 = RCLike.re (star u ⬝ᵥ (P *ᵥ u)) := by
  simp [slabQuadForm_def]

@[simp, grind =]
lemma slabQuadForm_zero_left (P Q R : Matrix n n 𝕜) (v : n → 𝕜) :
    slabQuadForm P Q R 0 v = RCLike.re (star v ⬝ᵥ (R *ᵥ v)) := by
  simp [slabQuadForm_def]

/-- Equivalence of `slabQuadForm P Q R u v` with the real part of the quadratic form of
`Matrix.fromBlocks P Q Qᴴ R` evaluated on the stacked boundary vector `u ⊕ᵥ v`. -/
theorem slabQuadForm_eq_re_slabBlockMatrix (P Q R : Matrix n n 𝕜) (u v : n → 𝕜) :
    slabQuadForm P Q R u v =
      RCLike.re (star (u ⊕ᵥ v) ⬝ᵥ (slabBlockMatrix P Q R *ᵥ (u ⊕ᵥ v))) := by
  have hblk : star (u ⊕ᵥ v) ⬝ᵥ (Matrix.fromBlocks P Q Qᴴ R *ᵥ (u ⊕ᵥ v)) =
      star u ⬝ᵥ (P *ᵥ u) + star u ⬝ᵥ (Q *ᵥ v) + star v ⬝ᵥ (Qᴴ *ᵥ u) + star v ⬝ᵥ (R *ᵥ v) := by
    simp only [Function.star_sumElim, fromBlocks_mulVec, dotProduct_block, Sum.elim_comp_inl,
      Sum.elim_comp_inr, dotProduct_add]
    abel
  rw [slabQuadForm_def, slabBlockMatrix_def, hblk]
  simp only [map_add, re_two_mul, re_star_dotProduct_conjTranspose_mulVec]
  ring

/-- Nonnegativity of `slabQuadForm P Q R u v` whenever `(slabBlockMatrix P Q R).PosSemidef`. -/
theorem slabQuadForm_nonneg {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (u v : n → 𝕜) :
    0 ≤ slabQuadForm P Q R u v := by
  rw [slabQuadForm_eq_re_slabBlockMatrix]
  exact hB.re_dotProduct_nonneg (u ⊕ᵥ v)

end SlabQuadForm

section SlabSchurDtN

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The **single-slab Dirichlet-to-Neumann (DtN) Schur complement**
$\Lambda(P, Q, R) = P - Q R^{-1} Q^*$. -/
noncomputable def slabSchurDtN (P Q R : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  P - Q * R⁻¹ * Qᴴ

/-- Definitional formula for `Matrix.slabSchurDtN`. -/
theorem slabSchurDtN_def (P Q R : Matrix n n 𝕜) :
    slabSchurDtN P Q R = P - Q * R⁻¹ * Qᴴ := rfl

@[simp, grind =]
lemma slabSchurDtN_apply (P Q R : Matrix n n 𝕜) (i j : n) :
    slabSchurDtN P Q R i j = (P - Q * R⁻¹ * Qᴴ) i j := rfl

/-- `slabSchurDtN P Q R` is Hermitian whenever `P` and `R` are Hermitian. -/
theorem isHermitian_slabSchurDtN {P R : Matrix n n 𝕜} (Q : Matrix n n 𝕜)
    (hP : P.IsHermitian) (hR : R.IsHermitian) :
    (slabSchurDtN P Q R).IsHermitian := by
  rw [slabSchurDtN_def]
  exact hP.sub (isHermitian_mul_mul_conjTranspose Q hR.inv)

/-- Loewner upper bound `slabSchurDtN P Q R ≤ P` whenever `R.PosSemidef`. -/
theorem posSemidef_sub_slabSchurDtN (P Q : Matrix n n 𝕜) {R : Matrix n n 𝕜}
    (hR : R.PosSemidef) : (P - slabSchurDtN P Q R).PosSemidef := by
  rw [slabSchurDtN_def, sub_sub_cancel]
  exact hR.inv.mul_mul_conjTranspose_same Q

/-- **Single-slab completion of squares**: for `hR : R.PosDef` and arbitrary `P` and `Q`,
`slabQuadForm P Q R u v` splits into the DtN Schur-complement quadratic form plus the `R`-norm
square of `v + (R⁻¹ * Qᴴ) *ᵥ u`. -/
theorem slabQuadForm_eq_add_schur (P Q : Matrix n n 𝕜) {R : Matrix n n 𝕜}
    (hR : R.PosDef) (u v : n → 𝕜) :
    slabQuadForm P Q R u v =
      RCLike.re (star u ⬝ᵥ (slabSchurDtN P Q R *ᵥ u)) +
        RCLike.re (star (v + (R⁻¹ * Qᴴ) *ᵥ u) ⬝ᵥ (R *ᵥ (v + (R⁻¹ * Qᴴ) *ᵥ u))) := by
  have hR_unit : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hRinvR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
  have hRinv_herm : R⁻¹.IsHermitian := hR.isHermitian.inv
  set w : n → 𝕜 := (R⁻¹ * Qᴴ) *ᵥ u
  have hRw : R *ᵥ w = Qᴴ *ᵥ u := by
    dsimp [w]
    rw [mulVec_mulVec, ← Matrix.mul_assoc, hRRinv, Matrix.one_mul]
  have hwR : star w ⬝ᵥ (R *ᵥ v) = star u ⬝ᵥ (Q *ᵥ v) := by
    dsimp [w]
    rw [star_mulVec, conjTranspose_mul, hRinv_herm.eq, conjTranspose_conjTranspose,
      dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc, hRinvR, Matrix.mul_one,
      ← dotProduct_mulVec]
  have hwQ : star w ⬝ᵥ (Qᴴ *ᵥ u) = star u ⬝ᵥ ((Q * R⁻¹ * Qᴴ) *ᵥ u) := by
    dsimp [w]
    rw [star_mulVec, conjTranspose_mul, hRinv_herm.eq, conjTranspose_conjTranspose,
      dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc, ← dotProduct_mulVec]
  have hexp : star (v + w) ⬝ᵥ (R *ᵥ (v + w)) =
      star v ⬝ᵥ (R *ᵥ v) + star v ⬝ᵥ (Qᴴ *ᵥ u) + star u ⬝ᵥ (Q *ᵥ v) +
        star u ⬝ᵥ ((Q * R⁻¹ * Qᴴ) *ᵥ u) := by
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, hRw, hwR, hwQ]
    abel
  rw [slabQuadForm_def, slabSchurDtN_def, sub_mulVec, dotProduct_sub, hexp]
  simp only [map_add, map_sub, re_two_mul, re_star_dotProduct_conjTranspose_mulVec]
  ring

/-- **Single-slab variational lower bound**: when `R.PosDef`, the DtN Schur-complement quadratic
form bounds `slabQuadForm P Q R u v` from below for all `v`. -/
theorem le_slabQuadForm (P Q : Matrix n n 𝕜) {R : Matrix n n 𝕜}
    (hR : R.PosDef) (u v : n → 𝕜) :
    RCLike.re (star u ⬝ᵥ (slabSchurDtN P Q R *ᵥ u)) ≤ slabQuadForm P Q R u v := by
  rw [slabQuadForm_eq_add_schur P Q hR u v]
  linarith [hR.posSemidef.re_dotProduct_nonneg (v + (R⁻¹ * Qᴴ) *ᵥ u)]

/-- **Single-slab minimizer characterization**: when `R.PosDef`, `slabQuadForm P Q R u v` attains
the DtN lower bound if and only if `v = -((R⁻¹ * Qᴴ) *ᵥ u)`. -/
theorem slabQuadForm_eq_slabSchurDtN_iff (P Q : Matrix n n 𝕜) {R : Matrix n n 𝕜}
    (hR : R.PosDef) (u v : n → 𝕜) :
    slabQuadForm P Q R u v = RCLike.re (star u ⬝ᵥ (slabSchurDtN P Q R *ᵥ u)) ↔
      v = -((R⁻¹ * Qᴴ) *ᵥ u) := by
  rw [slabQuadForm_eq_add_schur P Q hR u v]
  have hzero :
      RCLike.re (star u ⬝ᵥ (slabSchurDtN P Q R *ᵥ u)) +
          RCLike.re (star (v + (R⁻¹ * Qᴴ) *ᵥ u) ⬝ᵥ (R *ᵥ (v + (R⁻¹ * Qᴴ) *ᵥ u))) =
        RCLike.re (star u ⬝ᵥ (slabSchurDtN P Q R *ᵥ u)) ↔
      RCLike.re (star (v + (R⁻¹ * Qᴴ) *ᵥ u) ⬝ᵥ (R *ᵥ (v + (R⁻¹ * Qᴴ) *ᵥ u))) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hzero, re_dotProduct_eq_zero_iff_of_posDef hR, add_eq_zero_iff_eq_neg]

/-- When `(slabBlockMatrix P Q R).PosSemidef` and `R.PosDef`, the DtN Schur complement
`slabSchurDtN P Q R` is positive semidefinite. -/
theorem posSemidef_slabSchurDtN {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hR : R.PosDef) :
    (slabSchurDtN P Q R).PosSemidef := by
  have hP_herm : P.IsHermitian := (isHermitian_slabBlockMatrix_iff.mp hB.isHermitian).1
  refine posSemidef_of_isHermitian_of_forall_re_nonneg
    (isHermitian_slabSchurDtN Q hP_herm hR.isHermitian) fun u ↦ ?_
  have heq := (slabQuadForm_eq_slabSchurDtN_iff P Q hR u (-((R⁻¹ * Qᴴ) *ᵥ u))).mpr rfl
  rw [← heq]
  exact slabQuadForm_nonneg hB u (-((R⁻¹ * Qᴴ) *ᵥ u))

/-- When `(slabBlockMatrix P Q R).PosDef`, the DtN Schur complement `slabSchurDtN P Q R` is
strictly positive definite. -/
theorem posDef_slabSchurDtN_of_posDef_slabBlockMatrix {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosDef) :
    (slabSchurDtN P Q R).PosDef := by
  have hP : P.PosDef := posDef_fst_of_posDef_slabBlockMatrix hB
  have hR : R.PosDef := posDef_snd_of_posDef_slabBlockMatrix hB
  refine posDef_of_isHermitian_of_forall_re_pos
    (isHermitian_slabSchurDtN Q hP.isHermitian hR.isHermitian) fun u hu ↦ ?_
  set v : n → 𝕜 := -((R⁻¹ * Qᴴ) *ᵥ u)
  have heq := (slabQuadForm_eq_slabSchurDtN_iff P Q hR u v).mpr rfl
  rw [← heq, slabQuadForm_eq_re_slabBlockMatrix]
  have huv_ne : (u ⊕ᵥ v) ≠ 0 := by
    intro h0
    apply hu
    ext i
    exact congrFun h0 (Sum.inl i)
  exact hB.re_dotProduct_pos huv_ne

end SlabSchurDtN

/-! ### Section 2: Two-Slab Gluing, Riccati Doubling, and Loewner Monotonicity -/

section SlabGluing

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Glued top-face block $\mathcal{G}_P(P, Q, R) = P - Q (P + R)^{-1} Q^*$. -/
noncomputable def slabGlueP (P Q R : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  P - Q * (P + R)⁻¹ * Qᴴ

/-- Definitional formula for `Matrix.slabGlueP`. -/
theorem slabGlueP_def (P Q R : Matrix n n 𝕜) :
    slabGlueP P Q R = P - Q * (P + R)⁻¹ * Qᴴ := rfl

@[simp, grind =]
lemma slabGlueP_apply (P Q R : Matrix n n 𝕜) (i j : n) :
    slabGlueP P Q R i j = (P - Q * (P + R)⁻¹ * Qᴴ) i j := rfl

/-- Glued cross-face coupling block $\mathcal{G}_Q(P, Q, R) = - (Q (P + R)^{-1} Q)$. -/
noncomputable def slabGlueQ (P Q R : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  -(Q * (P + R)⁻¹ * Q)

/-- Definitional formula for `Matrix.slabGlueQ`. -/
theorem slabGlueQ_def (P Q R : Matrix n n 𝕜) :
    slabGlueQ P Q R = -(Q * (P + R)⁻¹ * Q) := rfl

@[simp, grind =]
lemma slabGlueQ_apply (P Q R : Matrix n n 𝕜) (i j : n) :
    slabGlueQ P Q R i j = (-(Q * (P + R)⁻¹ * Q)) i j := rfl

/-- Glued bottom-face block $\mathcal{G}_R(P, Q, R) = R - Q^* (P + R)^{-1} Q$. -/
noncomputable def slabGlueR (P Q R : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  R - Qᴴ * (P + R)⁻¹ * Q

/-- Definitional formula for `Matrix.slabGlueR`. -/
theorem slabGlueR_def (P Q R : Matrix n n 𝕜) :
    slabGlueR P Q R = R - Qᴴ * (P + R)⁻¹ * Q := rfl

@[simp, grind =]
lemma slabGlueR_apply (P Q R : Matrix n n 𝕜) (i j : n) :
    slabGlueR P Q R i j = (R - Qᴴ * (P + R)⁻¹ * Q) i j := rfl

/-- Single Riccati doubling step mapping `(P, Q, R)` to
`(slabGlueP P Q R, slabGlueQ P Q R, slabGlueR P Q R)`. -/
noncomputable def slabGlueStep
    (S : Matrix n n 𝕜 × Matrix n n 𝕜 × Matrix n n 𝕜) :
    Matrix n n 𝕜 × Matrix n n 𝕜 × Matrix n n 𝕜 :=
  (slabGlueP S.1 S.2.1 S.2.2, slabGlueQ S.1 S.2.1 S.2.2, slabGlueR S.1 S.2.1 S.2.2)

/-- Definitional formula for `Matrix.slabGlueStep`. -/
theorem slabGlueStep_def (S : Matrix n n 𝕜 × Matrix n n 𝕜 × Matrix n n 𝕜) :
    slabGlueStep S =
      (slabGlueP S.1 S.2.1 S.2.2, slabGlueQ S.1 S.2.1 S.2.2, slabGlueR S.1 S.2.1 S.2.2) := rfl

@[simp, grind =]
lemma slabGlueStep_fst (S : Matrix n n 𝕜 × Matrix n n 𝕜 × Matrix n n 𝕜) :
    (slabGlueStep S).1 = slabGlueP S.1 S.2.1 S.2.2 := rfl

@[simp, grind =]
lemma slabGlueStep_snd_fst (S : Matrix n n 𝕜 × Matrix n n 𝕜 × Matrix n n 𝕜) :
    (slabGlueStep S).2.1 = slabGlueQ S.1 S.2.1 S.2.2 := rfl

@[simp, grind =]
lemma slabGlueStep_snd_snd (S : Matrix n n 𝕜 × Matrix n n 𝕜 × Matrix n n 𝕜) :
    (slabGlueStep S).2.2 = slabGlueR S.1 S.2.1 S.2.2 := rfl

/-- Iterated Riccati slab doubling `slabGlueStep^[k] (P, Q, R)`, representing a stack of $2^k$
slabs. -/
noncomputable def slabGlueIter (P Q R : Matrix n n 𝕜) (k : ℕ) :
    Matrix n n 𝕜 × Matrix n n 𝕜 × Matrix n n 𝕜 :=
  slabGlueStep^[k] (P, Q, R)

/-- Definitional formula for `Matrix.slabGlueIter`. -/
theorem slabGlueIter_def (P Q R : Matrix n n 𝕜) (k : ℕ) :
    slabGlueIter P Q R k = slabGlueStep^[k] (P, Q, R) := rfl

@[simp, grind =]
lemma slabGlueIter_zero (P Q R : Matrix n n 𝕜) :
    slabGlueIter P Q R 0 = (P, Q, R) := rfl

@[simp, grind =]
lemma slabGlueIter_succ (P Q R : Matrix n n 𝕜) (k : ℕ) :
    slabGlueIter P Q R (k + 1) = slabGlueStep (slabGlueIter P Q R k) :=
  Function.iterate_succ_apply' slabGlueStep k (P, Q, R)

/-- `slabGlueP P Q R` is Hermitian whenever `P` and `R` are Hermitian. -/
theorem isHermitian_slabGlueP {P R : Matrix n n 𝕜} (Q : Matrix n n 𝕜)
    (hP : P.IsHermitian) (hR : R.IsHermitian) :
    (slabGlueP P Q R).IsHermitian := by
  rw [slabGlueP_def]
  exact hP.sub (isHermitian_mul_mul_conjTranspose Q (hP.add hR).inv)

/-- `slabGlueR P Q R` is Hermitian whenever `P` and `R` are Hermitian. -/
theorem isHermitian_slabGlueR {P R : Matrix n n 𝕜} (Q : Matrix n n 𝕜)
    (hP : P.IsHermitian) (hR : R.IsHermitian) :
    (slabGlueR P Q R).IsHermitian := by
  rw [slabGlueR_def]
  exact hR.sub (isHermitian_conjTranspose_mul_mul Q (hP.add hR).inv)

/-- Loewner decrease `slabGlueP P Q R ≤ P` of the top-face block under gluing when
`(P + R).PosSemidef`. -/
theorem posSemidef_sub_slabGlueP {P R : Matrix n n 𝕜} (Q : Matrix n n 𝕜)
    (hPR : (P + R).PosSemidef) : (P - slabGlueP P Q R).PosSemidef := by
  rw [slabGlueP_def, sub_sub_cancel]
  exact hPR.inv.mul_mul_conjTranspose_same Q

/-- **Two-slab stacking completion of squares**: for `hP : P.PosDef` and `hR : R.PosDef`, stacking
two slabs with interface vector `w` splits into the glued slab quadratic form plus the `(P + R)`
quadratic residual at $w + (P + R)^{-1}(Q^* u + Q v)$. -/
theorem slabQuadForm_add_slabQuadForm_eq {P R : Matrix n n 𝕜} (Q : Matrix n n 𝕜)
    (hP : P.PosDef) (hR : R.PosDef) (u w v : n → 𝕜) :
    slabQuadForm P Q R u w + slabQuadForm P Q R w v =
      slabQuadForm (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R) u v +
        RCLike.re (star (w + (P + R)⁻¹ *ᵥ (Qᴴ *ᵥ u + Q *ᵥ v)) ⬝ᵥ
          ((P + R) *ᵥ (w + (P + R)⁻¹ *ᵥ (Qᴴ *ᵥ u + Q *ᵥ v)))) := by
  set S : Matrix n n 𝕜 := P + R
  have hS : S.PosDef := hP.add hR
  have hS_unit : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hSinv_herm : S⁻¹.IsHermitian := hS.isHermitian.inv
  set f : n → 𝕜 := Qᴴ *ᵥ u + Q *ᵥ v
  set y : n → 𝕜 := S⁻¹ *ᵥ f
  have hSy : S *ᵥ y = f := by
    dsimp [y]; rw [mulVec_mulVec, hSSinv, one_mulVec]
  have hyS : star y ⬝ᵥ (S *ᵥ w) = star f ⬝ᵥ w := by
    dsimp [y]
    rw [star_mulVec, hSinv_herm.eq, dotProduct_mulVec, vecMul_vecMul, hSinvS, vecMul_one]
  have hyf : star y ⬝ᵥ f = star f ⬝ᵥ (S⁻¹ *ᵥ f) := by
    dsimp [y]
    rw [star_mulVec, hSinv_herm.eq, ← dotProduct_mulVec]
  have hexp_z : star (w + y) ⬝ᵥ (S *ᵥ (w + y)) =
      star w ⬝ᵥ (S *ᵥ w) + star w ⬝ᵥ f + star f ⬝ᵥ w + star f ⬝ᵥ (S⁻¹ *ᵥ f) := by
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add, hSy, hyS, hyf]; abel
  have hbil (X Y : Matrix n n 𝕜) (x z : n → 𝕜) :
      star (X *ᵥ x) ⬝ᵥ (S⁻¹ *ᵥ (Y *ᵥ z)) = star x ⬝ᵥ ((Xᴴ * S⁻¹ * Y) *ᵥ z) := by
    rw [star_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul,
      ← Matrix.mul_assoc, ← dotProduct_mulVec]
  have hfSinvf : star f ⬝ᵥ (S⁻¹ *ᵥ f) =
      star u ⬝ᵥ ((Q * S⁻¹ * Qᴴ) *ᵥ u) + star u ⬝ᵥ ((Q * S⁻¹ * Q) *ᵥ v) +
        star v ⬝ᵥ ((Qᴴ * S⁻¹ * Qᴴ) *ᵥ u) + star v ⬝ᵥ ((Qᴴ * S⁻¹ * Q) *ᵥ v) := by
    dsimp [f]
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hbil Qᴴ Qᴴ, hbil Qᴴ Q, hbil Q Qᴴ, hbil Q Q, conjTranspose_conjTranspose]
    abel
  have hre_f21 : RCLike.re (star v ⬝ᵥ ((Qᴴ * S⁻¹ * Qᴴ) *ᵥ u)) =
      RCLike.re (star u ⬝ᵥ ((Q * S⁻¹ * Q) *ᵥ v)) := by
    have hct : (Q * S⁻¹ * Q)ᴴ = Qᴴ * S⁻¹ * Qᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, hSinv_herm.eq, Matrix.mul_assoc]
    rw [← hct, re_star_dotProduct_conjTranspose_mulVec]
  have hre_fw : RCLike.re (star f ⬝ᵥ w) = RCLike.re (star w ⬝ᵥ f) := by
    have hst : star (star w ⬝ᵥ f) = star f ⬝ᵥ w := by rw [star_dotProduct, star_star]
    rw [← hst, RCLike.star_def, RCLike.conj_re]
  have hwf : star w ⬝ᵥ f = star w ⬝ᵥ (Qᴴ *ᵥ u) + star w ⬝ᵥ (Q *ᵥ v) := by
    dsimp [f]; rw [dotProduct_add]
  have hwSw : star w ⬝ᵥ (S *ᵥ w) = star w ⬝ᵥ (P *ᵥ w) + star w ⬝ᵥ (R *ᵥ w) := by
    dsimp [S]; rw [add_mulVec, dotProduct_add]
  rw [slabQuadForm_def P Q R u w, slabQuadForm_def P Q R w v,
    slabQuadForm_def (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R) u v,
    slabGlueP_def, slabGlueQ_def, slabGlueR_def,
    sub_mulVec, dotProduct_sub, neg_mulVec, dotProduct_neg, mul_neg, sub_mulVec, dotProduct_sub]
  change _ = _ + RCLike.re (star (w + y) ⬝ᵥ (S *ᵥ (w + y)))
  rw [hexp_z, hwSw, hfSinvf]
  simp only [map_add, map_sub, map_neg, re_two_mul]
  rw [hre_fw, hwf, map_add, re_star_dotProduct_conjTranspose_mulVec Q u w, hre_f21]; ring

/-- **Two-slab gluing variational lower bound**: when `P.PosDef` and `R.PosDef`, the glued slab
quadratic form bounds the sum of two stacked slab quadratic forms from below for all `w`. -/
theorem slabQuadForm_slabGlue_le {P R : Matrix n n 𝕜} (Q : Matrix n n 𝕜)
    (hP : P.PosDef) (hR : R.PosDef) (u w v : n → 𝕜) :
    slabQuadForm (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R) u v ≤
      slabQuadForm P Q R u w + slabQuadForm P Q R w v := by
  rw [slabQuadForm_add_slabQuadForm_eq Q hP hR u w v]
  linarith [(hP.add hR).posSemidef.re_dotProduct_nonneg (w + (P + R)⁻¹ *ᵥ (Qᴴ *ᵥ u + Q *ᵥ v))]

/-- **Two-slab optimal interface characterization**: when `P.PosDef` and `R.PosDef`, equality holds
in two-slab gluing if and only if `w = -((P + R)⁻¹ *ᵥ (Qᴴ *ᵥ u + Q *ᵥ v))`. -/
theorem slabQuadForm_add_eq_slabGlue_iff {P R : Matrix n n 𝕜} (Q : Matrix n n 𝕜)
    (hP : P.PosDef) (hR : R.PosDef) (u w v : n → 𝕜) :
    slabQuadForm P Q R u w + slabQuadForm P Q R w v =
      slabQuadForm (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R) u v ↔
        w = -((P + R)⁻¹ *ᵥ (Qᴴ *ᵥ u + Q *ᵥ v)) := by
  rw [slabQuadForm_add_slabQuadForm_eq Q hP hR u w v]
  set z : n → 𝕜 := w + (P + R)⁻¹ *ᵥ (Qᴴ *ᵥ u + Q *ᵥ v)
  have hzero :
      slabQuadForm (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R) u v +
          RCLike.re (star z ⬝ᵥ ((P + R) *ᵥ z)) =
        slabQuadForm (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R) u v ↔
      RCLike.re (star z ⬝ᵥ ((P + R) *ᵥ z)) = 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hzero, re_dotProduct_eq_zero_iff_of_posDef (hP.add hR), add_eq_zero_iff_eq_neg]

/-- **Block-positivity preservation under slab gluing**: if `(slabBlockMatrix P Q R).PosSemidef`,
`P.PosDef`, and `R.PosDef`, then the glued block matrix remains positive semidefinite. -/
theorem posSemidef_slabBlockMatrix_slabGlue {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) :
    (slabBlockMatrix (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R)).PosSemidef := by
  refine posSemidef_of_isHermitian_of_forall_re_nonneg
    (isHermitian_slabBlockMatrix (slabGlueQ P Q R)
      (isHermitian_slabGlueP Q hP.isHermitian hR.isHermitian)
      (isHermitian_slabGlueR Q hP.isHermitian hR.isHermitian)) fun x ↦ ?_
  rw [← Sum.elim_comp_inl_inr x, ← slabQuadForm_eq_re_slabBlockMatrix]
  set u := x ∘ Sum.inl
  set v := x ∘ Sum.inr
  set w := -((P + R)⁻¹ *ᵥ (Qᴴ *ᵥ u + Q *ᵥ v))
  rw [← (slabQuadForm_add_eq_slabGlue_iff Q hP hR u w v).mpr rfl]
  exact add_nonneg (slabQuadForm_nonneg hB u w) (slabQuadForm_nonneg hB w v)

/-- **Strict positivity preservation for the top-face block under neutral modes**: if
`(slabBlockMatrix P Q R).PosSemidef`, `P.PosDef`, and `R.PosDef`, then `(slabGlueP P Q R).PosDef`.
Even when `slabBlockMatrix P Q R` has neutral modes in its kernel, vanishing of the glued top-face
energy forces the optimal interior state $w^\star = 0$ and hence $u = 0$. -/
theorem posDef_slabGlueP {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) :
    (slabGlueP P Q R).PosDef := by
  refine posDef_of_isHermitian_of_forall_re_pos
    (isHermitian_slabGlueP Q hP.isHermitian hR.isHermitian) fun u hu ↦ ?_
  have hnonneg : 0 ≤ RCLike.re (star u ⬝ᵥ (slabGlueP P Q R *ᵥ u)) :=
    (posSemidef_fst_of_posSemidef_slabBlockMatrix
      (posSemidef_slabBlockMatrix_slabGlue hB hP hR)).re_dotProduct_nonneg u
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hu ?_
  set w : n → 𝕜 := -((P + R)⁻¹ *ᵥ (Qᴴ *ᵥ u + Q *ᵥ 0))
  have hsum : slabQuadForm P Q R u w + slabQuadForm P Q R w 0 = 0 := by
    rw [(slabQuadForm_add_eq_slabGlue_iff Q hP hR u w 0).mpr rfl, slabQuadForm_zero_right]
    exact hzero.symm
  have hw0 : slabQuadForm P Q R w 0 = 0 := by
    linarith [slabQuadForm_nonneg hB u w, slabQuadForm_nonneg hB w 0]
  have hw_eq : w = 0 := (re_dotProduct_eq_zero_iff_of_posDef hP w).mp (by simpa using hw0)
  have hu0 : slabQuadForm P Q R u 0 = 0 := by
    rwa [hw_eq, slabQuadForm_zero_zero, add_zero] at hsum
  exact (re_dotProduct_eq_zero_iff_of_posDef hP u).mp (by simpa using hu0)

/-- **Strict positivity preservation for the bottom-face block under neutral modes**: if
`(slabBlockMatrix P Q R).PosSemidef`, `P.PosDef`, and `R.PosDef`, then
`(slabGlueR P Q R).PosDef`. -/
theorem posDef_slabGlueR {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) :
    (slabGlueR P Q R).PosDef := by
  refine posDef_of_isHermitian_of_forall_re_pos
    (isHermitian_slabGlueR Q hP.isHermitian hR.isHermitian) fun v hv ↦ ?_
  have hnonneg : 0 ≤ RCLike.re (star v ⬝ᵥ (slabGlueR P Q R *ᵥ v)) :=
    (posSemidef_snd_of_posSemidef_slabBlockMatrix
      (posSemidef_slabBlockMatrix_slabGlue hB hP hR)).re_dotProduct_nonneg v
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hv ?_
  set w : n → 𝕜 := -((P + R)⁻¹ *ᵥ (Qᴴ *ᵥ 0 + Q *ᵥ v))
  have hsum : slabQuadForm P Q R 0 w + slabQuadForm P Q R w v = 0 := by
    rw [(slabQuadForm_add_eq_slabGlue_iff Q hP hR 0 w v).mpr rfl, slabQuadForm_zero_left]
    exact hzero.symm
  have hw0 : slabQuadForm P Q R 0 w = 0 := by
    linarith [slabQuadForm_nonneg hB 0 w, slabQuadForm_nonneg hB w v]
  have hw_eq : w = 0 := (re_dotProduct_eq_zero_iff_of_posDef hR w).mp (by simpa using hw0)
  have hv0 : slabQuadForm P Q R 0 v = 0 := by
    rwa [hw_eq, slabQuadForm_zero_zero, zero_add] at hsum
  exact (re_dotProduct_eq_zero_iff_of_posDef hR v).mp (by simpa using hv0)

/-- **Loewner monotonicity of the DtN Schur complement under slab doubling**: the doubled DtN Schur
complement dominates the single-slab DtN Schur complement in the Loewner order. -/
theorem posSemidef_slabSchurDtN_slabGlue_sub {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) :
    (slabSchurDtN (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R) -
      slabSchurDtN P Q R).PosSemidef := by
  set P' := slabGlueP P Q R
  set Q' := slabGlueQ P Q R
  set R' := slabGlueR P Q R
  have hP' : P'.PosDef := posDef_slabGlueP hB hP hR
  have hR' : R'.PosDef := posDef_slabGlueR hB hP hR
  refine posSemidef_of_isHermitian_of_forall_re_nonneg
    ((isHermitian_slabSchurDtN Q' hP'.isHermitian hR'.isHermitian).sub
      (isHermitian_slabSchurDtN Q hP.isHermitian hR.isHermitian)) fun u ↦ ?_
  rw [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg]
  set v : n → 𝕜 := -((R'⁻¹ * Q'ᴴ) *ᵥ u)
  set w : n → 𝕜 := -((P + R)⁻¹ *ᵥ (Qᴴ *ᵥ u + Q *ᵥ v))
  have h1 := ((slabQuadForm_eq_slabSchurDtN_iff P' Q' hR' u v).mpr rfl).symm
  have h2 := ((slabQuadForm_add_eq_slabGlue_iff Q hP hR u w v).mpr rfl).symm
  linarith [slabQuadForm_nonneg hB w v, le_slabQuadForm P Q hR u w]

/-- **Loewner upper bound for the doubled DtN Schur complement**:
`slabSchurDtN (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R) ≤ P`. -/
theorem posSemidef_sub_slabSchurDtN_slabGlue {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) :
    (P - slabSchurDtN (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R)).PosSemidef := by
  have hR' : (slabGlueR P Q R).PosDef := posDef_slabGlueR hB hP hR
  have hsplit : P - slabSchurDtN (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R) =
      (P - slabGlueP P Q R) +
        (slabGlueP P Q R - slabSchurDtN (slabGlueP P Q R) (slabGlueQ P Q R) (slabGlueR P Q R)) := by
    abel
  rw [hsplit]
  exact (posSemidef_sub_slabGlueP Q (hP.add hR).posSemidef).add
    (posSemidef_sub_slabSchurDtN (slabGlueP P Q R) (slabGlueQ P Q R) hR'.posSemidef)

/-- Combined inductive invariants of `slabGlueIter P Q R k`: positive semidefiniteness of the
stacked block matrix, positive definiteness of both diagonal blocks, and Loewner bound `P_k ≤ P`. -/
private lemma slabGlueIter_invariants {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) (k : ℕ) :
    let S := slabGlueIter P Q R k
    (slabBlockMatrix S.1 S.2.1 S.2.2).PosSemidef ∧ S.1.PosDef ∧ S.2.2.PosDef ∧
      (P - S.1).PosSemidef := by
  induction k with
  | zero => simpa [slabGlueIter_zero] using ⟨hB, hP, hR, PosSemidef.zero⟩
  | succ k ih =>
    rcases ih with ⟨hBk, hPk, hRk, hPPk⟩
    simp only [slabGlueIter_succ, slabGlueStep_fst, slabGlueStep_snd_fst, slabGlueStep_snd_snd]
    refine ⟨posSemidef_slabBlockMatrix_slabGlue hBk hPk hRk,
      posDef_slabGlueP hBk hPk hRk, posDef_slabGlueR hBk hPk hRk, ?_⟩
    have hsplit : P - slabGlueP (slabGlueIter P Q R k).1 (slabGlueIter P Q R k).2.1
        (slabGlueIter P Q R k).2.2 =
      (P - (slabGlueIter P Q R k).1) +
        ((slabGlueIter P Q R k).1 - slabGlueP (slabGlueIter P Q R k).1
          (slabGlueIter P Q R k).2.1 (slabGlueIter P Q R k).2.2) := by abel
    rw [hsplit]
    exact hPPk.add (posSemidef_sub_slabGlueP _ (hPk.add hRk).posSemidef)

/-- For every `k : ℕ`, the `k`-th doubled top-face matrix `(slabGlueIter P Q R k).1` is positive
definite. -/
theorem posDef_fst_slabGlueIter {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) (k : ℕ) :
    (slabGlueIter P Q R k).1.PosDef :=
  (slabGlueIter_invariants hB hP hR k).2.1

/-- For every `k : ℕ`, the `k`-th doubled bottom-face matrix `(slabGlueIter P Q R k).2.2` is
positive definite. -/
theorem posDef_snd_slabGlueIter {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) (k : ℕ) :
    (slabGlueIter P Q R k).2.2.PosDef :=
  (slabGlueIter_invariants hB hP hR k).2.2.1

/-- For every `k : ℕ`, the `k`-th doubled slab block matrix is positive semidefinite. -/
theorem posSemidef_slabBlockMatrix_slabGlueIter {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) (k : ℕ) :
    (slabBlockMatrix (slabGlueIter P Q R k).1 (slabGlueIter P Q R k).2.1
      (slabGlueIter P Q R k).2.2).PosSemidef :=
  (slabGlueIter_invariants hB hP hR k).1

/-- The $k$-th **doubled DtN Schur complement** $\Lambda_k = P_k - Q_k R_k^{-1} Q_k^*$ extracted
from `(P_k, Q_k, R_k) = slabGlueIter P Q R k`. -/
noncomputable def slabDoublingDtN (P Q R : Matrix n n 𝕜) (k : ℕ) : Matrix n n 𝕜 :=
  slabSchurDtN (slabGlueIter P Q R k).1 (slabGlueIter P Q R k).2.1 (slabGlueIter P Q R k).2.2

/-- Definitional formula for `Matrix.slabDoublingDtN`. -/
theorem slabDoublingDtN_def (P Q R : Matrix n n 𝕜) (k : ℕ) :
    slabDoublingDtN P Q R k =
      slabSchurDtN (slabGlueIter P Q R k).1 (slabGlueIter P Q R k).2.1
        (slabGlueIter P Q R k).2.2 := rfl

@[simp, grind =]
lemma slabDoublingDtN_zero (P Q R : Matrix n n 𝕜) :
    slabDoublingDtN P Q R 0 = slabSchurDtN P Q R := rfl

@[simp, grind =]
lemma slabDoublingDtN_succ (P Q R : Matrix n n 𝕜) (k : ℕ) :
    slabDoublingDtN P Q R (k + 1) =
      slabSchurDtN (slabGlueP (slabGlueIter P Q R k).1 (slabGlueIter P Q R k).2.1
        (slabGlueIter P Q R k).2.2)
        (slabGlueQ (slabGlueIter P Q R k).1 (slabGlueIter P Q R k).2.1
          (slabGlueIter P Q R k).2.2)
        (slabGlueR (slabGlueIter P Q R k).1 (slabGlueIter P Q R k).2.1
          (slabGlueIter P Q R k).2.2) := by
  rw [slabDoublingDtN_def, slabGlueIter_succ, slabGlueStep_def]

/-- For every `k : ℕ`, `0 ≤ Λ_k` in the Loewner order (`(slabDoublingDtN P Q R k).PosSemidef`). -/
theorem posSemidef_slabDoublingDtN {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) (k : ℕ) :
    (slabDoublingDtN P Q R k).PosSemidef :=
  posSemidef_slabSchurDtN (posSemidef_slabBlockMatrix_slabGlueIter hB hP hR k)
    (posDef_snd_slabGlueIter hB hP hR k)

/-- For every `k : ℕ`, `Λ_k ≤ Λ_{k+1}` in the Loewner order. -/
theorem posSemidef_slabDoublingDtN_succ_sub {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) (k : ℕ) :
    (slabDoublingDtN P Q R (k + 1) - slabDoublingDtN P Q R k).PosSemidef := by
  rw [slabDoublingDtN_succ, slabDoublingDtN_def]
  exact posSemidef_slabSchurDtN_slabGlue_sub
    (posSemidef_slabBlockMatrix_slabGlueIter hB hP hR k)
    (posDef_fst_slabGlueIter hB hP hR k) (posDef_snd_slabGlueIter hB hP hR k)

/-- For every `k : ℕ`, `Λ_k ≤ P` in the Loewner order. -/
theorem posSemidef_sub_slabDoublingDtN {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) (k : ℕ) :
    (P - slabDoublingDtN P Q R k).PosSemidef := by
  rcases slabGlueIter_invariants hB hP hR k with ⟨_, _, hRk, hPPk⟩
  have hsplit : P - slabDoublingDtN P Q R k =
      (P - (slabGlueIter P Q R k).1) +
        ((slabGlueIter P Q R k).1 - slabDoublingDtN P Q R k) := by abel
  rw [hsplit, slabDoublingDtN_def]
  exact hPPk.add (posSemidef_sub_slabSchurDtN _ _ hRk.posSemidef)

/-- **Monotone scalar convergence of doubled DtN quadratic forms**: for every boundary vector `u`,
the sequence `k ↦ RCLike.re (star u ⬝ᵥ (slabDoublingDtN P Q R k *ᵥ u))` is nondecreasing, bounded
above by `RCLike.re (star u ⬝ᵥ (P *ᵥ u))`, and converges to its supremum. -/
theorem tendsto_re_slabDoublingDtN {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) (u : n → 𝕜) :
    Tendsto (fun k ↦ RCLike.re (star u ⬝ᵥ (slabDoublingDtN P Q R k *ᵥ u))) atTop
      (𝓝 (⨆ k : ℕ, RCLike.re (star u ⬝ᵥ (slabDoublingDtN P Q R k *ᵥ u)))) := by
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ ?_)
    ⟨RCLike.re (star u ⬝ᵥ (P *ᵥ u)), ?_⟩
  · have h := (posSemidef_slabDoublingDtN_succ_sub hB hP hR k).re_dotProduct_nonneg u
    rwa [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h
  · rintro _ ⟨k, rfl⟩
    have h := (posSemidef_sub_slabDoublingDtN hB hP hR k).re_dotProduct_nonneg u
    rwa [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h

/-- Polarization helper for Hermitian matrices over `[RCLike 𝕜]`: every entry `M i j` is recovered
from four real quadratic evaluations `RCLike.re (star x ⬝ᵥ (M *ᵥ x))`. -/
private lemma apply_eq_polarization_of_isHermitian {M : Matrix n n 𝕜} (hM : M.IsHermitian)
    (i j : n) :
    M i j =
      (((RCLike.re (star (Pi.single i 1 + Pi.single j 1) ⬝ᵥ
            (M *ᵥ (Pi.single i 1 + Pi.single j 1))) -
          RCLike.re (star (Pi.single i 1) ⬝ᵥ (M *ᵥ Pi.single i 1)) -
          RCLike.re (star (Pi.single j 1) ⬝ᵥ (M *ᵥ Pi.single j 1))) / 2 : ℝ) : 𝕜) -
      (((RCLike.re (star (Pi.single i 1 + Pi.single j (RCLike.I : 𝕜)) ⬝ᵥ
            (M *ᵥ (Pi.single i 1 + Pi.single j (RCLike.I : 𝕜)))) -
          RCLike.re (star (Pi.single i 1) ⬝ᵥ (M *ᵥ Pi.single i 1)) -
          RCLike.re (star (Pi.single j (RCLike.I : 𝕜)) ⬝ᵥ
            (M *ᵥ Pi.single j (RCLike.I : 𝕜)))) / 2 : ℝ) : 𝕜) * RCLike.I := by
  have expand_two (c : 𝕜) :
      star (Pi.single i (1 : 𝕜) + Pi.single j c) ⬝ᵥ
        (M *ᵥ (Pi.single i (1 : 𝕜) + Pi.single j c)) =
      star (Pi.single i (1 : 𝕜)) ⬝ᵥ (M *ᵥ Pi.single i (1 : 𝕜)) +
        star (Pi.single j c) ⬝ᵥ (M *ᵥ Pi.single j c) + (M i j * c + star (M i j * c)) := by
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
    have h12 : star (Pi.single i (1 : 𝕜)) ⬝ᵥ (M *ᵥ Pi.single j c) = M i j * c := by
      simp [mulVec_single, Pi.star_single]; ring
    have h21 : star (Pi.single j c) ⬝ᵥ (M *ᵥ Pi.single i (1 : 𝕜)) = star (M i j * c) := by
      simp [mulVec_single, Pi.star_single, ← hM.apply i j]; ring
    rw [h12, h21]; abel
  have hre1 :
      (RCLike.re (star (Pi.single i 1 + Pi.single j 1) ⬝ᵥ
          (M *ᵥ (Pi.single i 1 + Pi.single j 1))) -
        RCLike.re (star (Pi.single i 1) ⬝ᵥ (M *ᵥ Pi.single i 1)) -
        RCLike.re (star (Pi.single j 1) ⬝ᵥ (M *ᵥ Pi.single j 1))) / 2 = RCLike.re (M i j) := by
    rw [expand_two 1]; simp only [mul_one, map_add, RCLike.star_def, RCLike.conj_re]; ring
  have hreI :
      (RCLike.re (star (Pi.single i 1 + Pi.single j (RCLike.I : 𝕜)) ⬝ᵥ
          (M *ᵥ (Pi.single i 1 + Pi.single j (RCLike.I : 𝕜)))) -
        RCLike.re (star (Pi.single i 1) ⬝ᵥ (M *ᵥ Pi.single i 1)) -
        RCLike.re (star (Pi.single j (RCLike.I : 𝕜)) ⬝ᵥ
          (M *ᵥ Pi.single j (RCLike.I : 𝕜)))) / 2 =
      -RCLike.im (M i j) * RCLike.im (RCLike.I : 𝕜) := by
    rw [expand_two RCLike.I]
    simp only [map_add, RCLike.star_def, RCLike.conj_re, RCLike.mul_re, RCLike.I_re]; ring
  rw [hre1, hreI, neg_mul, RCLike.mul_im_I_ax (M i j), RCLike.ofReal_neg, neg_mul, sub_neg_eq_add,
    RCLike.re_add_im]

/-- **Entrywise matrix convergence and Loewner order bounds of Riccati slab doubling**: the
sequence `slabDoublingDtN P Q R` converges entrywise in `Matrix n n 𝕜` to a unique matrix `Λ_inf`
satisfying `0 ≤ Λ_k ≤ Λ_inf ≤ P` in the Loewner order and matching the scalar supremum for every
`u`. -/
theorem existsUnique_tendsto_slabDoublingDtN {P Q R : Matrix n n 𝕜}
    (hB : (slabBlockMatrix P Q R).PosSemidef) (hP : P.PosDef) (hR : R.PosDef) :
    ∃! Λ_inf : Matrix n n 𝕜,
      Tendsto (slabDoublingDtN P Q R) atTop (𝓝 Λ_inf) ∧ Λ_inf.PosSemidef ∧
      (∀ k : ℕ, (Λ_inf - slabDoublingDtN P Q R k).PosSemidef) ∧ (P - Λ_inf).PosSemidef ∧
      (∀ u : n → 𝕜, RCLike.re (star u ⬝ᵥ (Λ_inf *ᵥ u)) =
        ⨆ k : ℕ, RCLike.re (star u ⬝ᵥ (slabDoublingDtN P Q R k *ᵥ u))) := by
  let qlim (x : n → 𝕜) : ℝ := ⨆ k : ℕ, RCLike.re (star x ⬝ᵥ (slabDoublingDtN P Q R k *ᵥ x))
  let pol (f : (n → 𝕜) → ℝ) (i j : n) : 𝕜 :=
    (((f (Pi.single i 1 + Pi.single j 1) - f (Pi.single i 1) - f (Pi.single j 1)) / 2 : ℝ) : 𝕜) -
    (((f (Pi.single i 1 + Pi.single j (RCLike.I : 𝕜)) -
        f (Pi.single i 1) - f (Pi.single j (RCLike.I : 𝕜))) / 2 : ℝ) : 𝕜) * RCLike.I
  let Λ_inf : Matrix n n 𝕜 := Matrix.of (pol qlim)
  have hconv : Tendsto (slabDoublingDtN P Q R) atTop (𝓝 Λ_inf) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have ht (x : n → 𝕜) := tendsto_re_slabDoublingDtN hB hP hR x
    have hpol : Tendsto (fun k ↦ pol (fun x ↦ RCLike.re (star x ⬝ᵥ
        (slabDoublingDtN P Q R k *ᵥ x))) i j) atTop (𝓝 (pol qlim i j)) :=
      (RCLike.continuous_ofReal.tendsto _ |>.comp
        ((((ht _).sub (ht _)).sub (ht _)).div_const 2)).sub
      ((RCLike.continuous_ofReal.tendsto _ |>.comp
        ((((ht _).sub (ht _)).sub (ht _)).div_const 2)).mul_const RCLike.I)
    exact hpol.congr fun k ↦
      (apply_eq_polarization_of_isHermitian
        (posSemidef_slabDoublingDtN hB hP hR k).isHermitian i j).symm
  have hpsd : Λ_inf.PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hconv
      (Eventually.of_forall (posSemidef_slabDoublingDtN hB hP hR))
  have hlo : ∀ k : ℕ, (Λ_inf - slabDoublingDtN P Q R k).PosSemidef := fun k ↦ by
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto (hconv.sub tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop k] with m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using PosSemidef.zero
    | succ m _ ih =>
      have hsplit : slabDoublingDtN P Q R (m + 1) - slabDoublingDtN P Q R k =
          (slabDoublingDtN P Q R (m + 1) - slabDoublingDtN P Q R m) +
            (slabDoublingDtN P Q R m - slabDoublingDtN P Q R k) := by abel
      rw [hsplit]
      exact (posSemidef_slabDoublingDtN_succ_sub hB hP hR m).add ih
  have hup : (P - Λ_inf).PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto (tendsto_const_nhds.sub hconv)
      (Eventually.of_forall (posSemidef_sub_slabDoublingDtN hB hP hR))
  have hquad : ∀ u : n → 𝕜, RCLike.re (star u ⬝ᵥ (Λ_inf *ᵥ u)) = qlim u := fun u ↦ by
    have hcont : Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re (star u ⬝ᵥ (M *ᵥ u))) :=
      RCLike.continuous_re.comp (continuous_const.dotProduct (continuous_id.matrix_mulVec
        continuous_const))
    exact tendsto_nhds_unique ((hcont.tendsto Λ_inf).comp hconv)
      (tendsto_re_slabDoublingDtN hB hP hR u)
  exact ⟨Λ_inf, ⟨hconv, hpsd, hlo, hup, hquad⟩, fun M hM ↦ tendsto_nhds_unique hM.1 hconv⟩

end SlabGluing

/-! ### Section 3: Midpoint Slab Discretization and Exact Cayley Eigenmode Identities -/

section MidpointOps

variable {n : Type*}

private lemma isHermitian_real_smul_matrix {M : Matrix n n ℂ} (hM : M.IsHermitian) (r : ℝ) :
    ((r : ℂ) • M).IsHermitian := by
  ext i j
  change star ((r : ℂ) * M j i) = (r : ℂ) * M i j
  rw [star_mul', RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def, hM.apply i j]

private lemma posSemidef_real_smul_matrix [Finite n] {M : Matrix n n ℂ} (hM : M.PosSemidef)
    {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • M).PosSemidef := by
  have := Fintype.ofFinite n
  refine posSemidef_of_isHermitian_of_forall_re_nonneg
    (isHermitian_real_smul_matrix hM.isHermitian r) fun x ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  change 0 ≤ Complex.re ((r : ℂ) * (star x ⬝ᵥ (M *ᵥ x)))
  rw [Complex.re_ofReal_mul]
  exact mul_nonneg hr (hM.re_dotProduct_nonneg x)

private lemma posDef_real_smul_matrix [Finite n] {M : Matrix n n ℂ} (hM : M.PosDef)
    {r : ℝ} (hr : 0 < r) : ((r : ℂ) • M).PosDef := by
  have := Fintype.ofFinite n
  refine posDef_of_isHermitian_of_forall_re_pos
    (isHermitian_real_smul_matrix hM.isHermitian r) fun x hx ↦ ?_
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  change 0 < Complex.re ((r : ℂ) * (star x ⬝ᵥ (M *ᵥ x)))
  rw [Complex.re_ofReal_mul]
  exact mul_pos hr (hM.re_dotProduct_pos hx)

variable [DecidableEq n]

/-- Top-face midpoint difference operator
$D_-(\Delta t, W) = -\frac{1}{\Delta t} I - \frac{i}{2} W$. -/
noncomputable def midpointDMinus (dt : ℝ) (W : Matrix n n ℂ) : Matrix n n ℂ :=
  (-(1 / dt : ℝ) : ℂ) • 1 - (Complex.I / 2) • W

/-- Definitional formula for `Matrix.midpointDMinus`. -/
theorem midpointDMinus_def (dt : ℝ) (W : Matrix n n ℂ) :
    midpointDMinus dt W = (-(1 / dt : ℝ) : ℂ) • 1 - (Complex.I / 2) • W := rfl

@[simp, grind =]
lemma midpointDMinus_apply (dt : ℝ) (W : Matrix n n ℂ) (i j : n) :
    midpointDMinus dt W i j = ((-(1 / dt : ℝ) : ℂ) • 1 - (Complex.I / 2) • W) i j := rfl

/-- Bottom-face midpoint difference operator
$D_+(\Delta t, W) = \frac{1}{\Delta t} I - \frac{i}{2} W$. -/
noncomputable def midpointDPlus (dt : ℝ) (W : Matrix n n ℂ) : Matrix n n ℂ :=
  ((1 / dt : ℝ) : ℂ) • 1 - (Complex.I / 2) • W

/-- Definitional formula for `Matrix.midpointDPlus`. -/
theorem midpointDPlus_def (dt : ℝ) (W : Matrix n n ℂ) :
    midpointDPlus dt W = ((1 / dt : ℝ) : ℂ) • 1 - (Complex.I / 2) • W := rfl

@[simp, grind =]
lemma midpointDPlus_apply (dt : ℝ) (W : Matrix n n ℂ) (i j : n) :
    midpointDPlus dt W i j = (((1 / dt : ℝ) : ℂ) • 1 - (Complex.I / 2) • W) i j := rfl

@[simp, grind =]
lemma conjTranspose_midpointDMinus (dt : ℝ) {W : Matrix n n ℂ} (hW : W.IsHermitian) :
    (midpointDMinus dt W)ᴴ = (-(1 / dt : ℝ) : ℂ) • 1 + (Complex.I / 2) • W := by
  ext i j
  simp only [conjTranspose_apply, midpointDMinus_def, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_sub, star_mul', star_neg,
    RCLike.star_def, Complex.conj_ofReal, map_div₀, Complex.conj_I, Complex.conj_ofNat,
    ← hW.apply j i]
  by_cases h : i = j
  · subst h; simp; ring
  · have hji : j ≠ i := Ne.symm h; simp [h, hji]; ring

@[simp, grind =]
lemma conjTranspose_midpointDPlus (dt : ℝ) {W : Matrix n n ℂ} (hW : W.IsHermitian) :
    (midpointDPlus dt W)ᴴ = ((1 / dt : ℝ) : ℂ) • 1 + (Complex.I / 2) • W := by
  ext i j
  simp only [conjTranspose_apply, midpointDPlus_def, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_sub, star_mul', RCLike.star_def,
    Complex.conj_ofReal, map_div₀, Complex.conj_I, Complex.conj_ofNat, ← hW.apply j i]
  by_cases h : i = j
  · subst h; simp; ring
  · have hji : j ≠ i := Ne.symm h; simp [h, hji]; ring

/-- The **Cayley slab decay factor**
$\zeta(\Delta t, \mu) = \frac{1 - \mu \Delta t / 2}{1 + \mu \Delta t / 2}$. -/
noncomputable def cayleyDecayFactor (dt : ℝ) (μ : ℂ) : ℂ :=
  (1 - μ * (dt : ℂ) / 2) / (1 + μ * (dt : ℂ) / 2)

/-- Definitional formula for `Matrix.cayleyDecayFactor`. -/
theorem cayleyDecayFactor_def (dt : ℝ) (μ : ℂ) :
    cayleyDecayFactor dt μ = (1 - μ * (dt : ℂ) / 2) / (1 + μ * (dt : ℂ) / 2) := rfl

@[simp, grind =]
lemma cayleyDecayFactor_zero (dt : ℝ) : cayleyDecayFactor dt 0 = 1 := by
  simp [cayleyDecayFactor_def]

/-- When `0 < dt` and `0 ≤ μ.re`, the Cayley denominator `1 + μ * dt / 2` is nonzero. -/
theorem one_add_mul_dt_div_two_ne_zero_of_re_nonneg {dt : ℝ} (hdt : 0 < dt) {μ : ℂ}
    (hμ : 0 ≤ μ.re) : 1 + μ * (dt : ℂ) / 2 ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.zero_re, Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  nlinarith

/-- Formula for `1 + cayleyDecayFactor dt μ` away from the Cayley pole. -/
theorem one_add_cayleyDecayFactor {dt : ℝ} {μ : ℂ} (hden : 1 + μ * (dt : ℂ) / 2 ≠ 0) :
    1 + cayleyDecayFactor dt μ = 2 / (1 + μ * (dt : ℂ) / 2) := by
  rw [cayleyDecayFactor_def, one_add_div hden]; ring

/-- Formula for `1 - cayleyDecayFactor dt μ` away from the Cayley pole. -/
theorem one_sub_cayleyDecayFactor {dt : ℝ} {μ : ℂ} (hden : 1 + μ * (dt : ℂ) / 2 ≠ 0) :
    1 - cayleyDecayFactor dt μ = μ * (dt : ℂ) / (1 + μ * (dt : ℂ) / 2) := by
  rw [cayleyDecayFactor_def, one_sub_div hden]; ring

private lemma normSq_one_add_sub_normSq_one_sub (dt : ℝ) (μ : ℂ) :
    ‖1 + μ * (dt : ℂ) / 2‖ ^ 2 - ‖1 - μ * (dt : ℂ) / 2‖ ^ 2 = 2 * dt * μ.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    zero_add, zero_sub]
  ring

/-- **Cayley half-plane contraction equivalence**: for `0 < dt` and `1 + μ * dt / 2 ≠ 0`,
`‖cayleyDecayFactor dt μ‖ < 1 ↔ 0 < μ.re`. -/
theorem norm_cayleyDecayFactor_lt_one_iff {dt : ℝ} (hdt : 0 < dt) {μ : ℂ}
    (hden : 1 + μ * (dt : ℂ) / 2 ≠ 0) :
    ‖cayleyDecayFactor dt μ‖ < 1 ↔ 0 < μ.re := by
  rw [cayleyDecayFactor_def, norm_div, div_lt_one (norm_pos_iff.mpr hden),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff := normSq_one_add_sub_normSq_one_sub dt μ
  constructor <;> intro h <;> nlinarith

/-- **Cayley unit-circle neutral-mode equivalence**: for `0 < dt` and `1 + μ * dt / 2 ≠ 0`,
`‖cayleyDecayFactor dt μ‖ = 1 ↔ μ.re = 0`. -/
theorem norm_cayleyDecayFactor_eq_one_iff {dt : ℝ} (hdt : 0 < dt) {μ : ℂ}
    (hden : 1 + μ * (dt : ℂ) / 2 ≠ 0) :
    ‖cayleyDecayFactor dt μ‖ = 1 ↔ μ.re = 0 := by
  rw [cayleyDecayFactor_def, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden),
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hdiff := normSq_one_add_sub_normSq_one_sub dt μ
  refine ⟨fun h ↦ ?_, fun hre ↦ by nlinarith⟩
  rcases mul_eq_zero.mp (by linarith : 2 * dt * μ.re = 0) with h2dt | hre <;> linarith

private lemma midpointDMinus_add_smul_midpointDPlus {dt : ℝ} (hdt : dt ≠ 0) {μ : ℂ}
    (hden : 1 + μ * (dt : ℂ) / 2 ≠ 0) (W : Matrix n n ℂ) :
    midpointDMinus dt W + cayleyDecayFactor dt μ • midpointDPlus dt W =
      -((1 + cayleyDecayFactor dt μ) / 2) • (μ • 1 + Complex.I • W) := by
  set z := cayleyDecayFactor dt μ
  have hz1 := one_add_cayleyDecayFactor hden
  have hz2 := one_sub_cayleyDecayFactor hden
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  ext i j
  simp only [midpointDMinus_def, midpointDPlus_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one]
  split_ifs
  · have h1 : -(1 / (dt : ℂ)) + z * (1 / (dt : ℂ)) = -((1 + z) / 2) * μ := by
      calc -(1 / (dt : ℂ)) + z * (1 / (dt : ℂ)) = -(1 - z) / (dt : ℂ) := by ring
        _ = -(((μ * (dt : ℂ)) / (dt : ℂ)) / (1 + μ * (dt : ℂ) / 2)) := by rw [hz2]; ring
        _ = -((1 + z) / 2) * μ := by rw [mul_div_cancel_right₀ μ hdtC, hz1]; ring
    linear_combination h1
  · simp only [mul_zero]; ring

private lemma conjTranspose_midpointDPlus_add_smul_conjTranspose_midpointDMinus {dt : ℝ}
    (hdt : dt ≠ 0) {μ : ℂ} (hden : 1 + μ * (dt : ℂ) / 2 ≠ 0)
    {W : Matrix n n ℂ} (hW : W.IsHermitian) :
    (midpointDPlus dt W)ᴴ + cayleyDecayFactor dt μ • (midpointDMinus dt W)ᴴ =
      ((1 + cayleyDecayFactor dt μ) / 2) • (μ • 1 + Complex.I • W) := by
  set z := cayleyDecayFactor dt μ
  have hz1 := one_add_cayleyDecayFactor hden
  have hz2 := one_sub_cayleyDecayFactor hden
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  rw [conjTranspose_midpointDPlus dt hW, conjTranspose_midpointDMinus dt hW]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one]
  split_ifs
  · have h1 : 1 / (dt : ℂ) + z * -(1 / (dt : ℂ)) = ((1 + z) / 2) * μ := by
      calc 1 / (dt : ℂ) + z * -(1 / (dt : ℂ)) = (1 - z) / (dt : ℂ) := by ring
        _ = ((μ * (dt : ℂ)) / (dt : ℂ)) / (1 + μ * (dt : ℂ) / 2) := by rw [hz2]; ring
        _ = ((1 + z) / 2) * μ := by rw [mul_div_cancel_right₀ μ hdtC, hz1]; ring
    linear_combination h1
  · simp only [mul_zero]; ring

end MidpointOps

section MidpointCayley

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Midpoint slab top-face block
$P_{\mathrm{mid}}(\Delta t, A, W, Q_\perp) =
\Delta t (D_-^* A D_- + \frac{1}{4} Q_\perp A Q_\perp)$. -/
noncomputable def midpointSlabP (dt : ℝ) (A W Qperp : Matrix n n ℂ) : Matrix n n ℂ :=
  (dt : ℂ) • ((midpointDMinus dt W)ᴴ * A * midpointDMinus dt W +
    (1 / 4 : ℂ) • (Qperp * A * Qperp))

/-- Definitional formula for `Matrix.midpointSlabP`. -/
theorem midpointSlabP_def (dt : ℝ) (A W Qperp : Matrix n n ℂ) :
    midpointSlabP dt A W Qperp =
      (dt : ℂ) • ((midpointDMinus dt W)ᴴ * A * midpointDMinus dt W +
        (1 / 4 : ℂ) • (Qperp * A * Qperp)) := rfl

@[simp, grind =]
lemma midpointSlabP_apply (dt : ℝ) (A W Qperp : Matrix n n ℂ) (i j : n) :
    midpointSlabP dt A W Qperp i j =
      ((dt : ℂ) • ((midpointDMinus dt W)ᴴ * A * midpointDMinus dt W +
        (1 / 4 : ℂ) • (Qperp * A * Qperp))) i j := rfl

/-- Midpoint slab cross-face block
$Q_{\mathrm{mid}}(\Delta t, A, W, Q_\perp) =
\Delta t (D_-^* A D_+ + \frac{1}{4} Q_\perp A Q_\perp)$. -/
noncomputable def midpointSlabQ (dt : ℝ) (A W Qperp : Matrix n n ℂ) : Matrix n n ℂ :=
  (dt : ℂ) • ((midpointDMinus dt W)ᴴ * A * midpointDPlus dt W +
    (1 / 4 : ℂ) • (Qperp * A * Qperp))

/-- Definitional formula for `Matrix.midpointSlabQ`. -/
theorem midpointSlabQ_def (dt : ℝ) (A W Qperp : Matrix n n ℂ) :
    midpointSlabQ dt A W Qperp =
      (dt : ℂ) • ((midpointDMinus dt W)ᴴ * A * midpointDPlus dt W +
        (1 / 4 : ℂ) • (Qperp * A * Qperp)) := rfl

@[simp, grind =]
lemma midpointSlabQ_apply (dt : ℝ) (A W Qperp : Matrix n n ℂ) (i j : n) :
    midpointSlabQ dt A W Qperp i j =
      ((dt : ℂ) • ((midpointDMinus dt W)ᴴ * A * midpointDPlus dt W +
        (1 / 4 : ℂ) • (Qperp * A * Qperp))) i j := rfl

/-- Midpoint slab bottom-face block
$R_{\mathrm{mid}}(\Delta t, A, W, Q_\perp) =
\Delta t (D_+^* A D_+ + \frac{1}{4} Q_\perp A Q_\perp)$. -/
noncomputable def midpointSlabR (dt : ℝ) (A W Qperp : Matrix n n ℂ) : Matrix n n ℂ :=
  (dt : ℂ) • ((midpointDPlus dt W)ᴴ * A * midpointDPlus dt W +
    (1 / 4 : ℂ) • (Qperp * A * Qperp))

/-- Definitional formula for `Matrix.midpointSlabR`. -/
theorem midpointSlabR_def (dt : ℝ) (A W Qperp : Matrix n n ℂ) :
    midpointSlabR dt A W Qperp =
      (dt : ℂ) • ((midpointDPlus dt W)ᴴ * A * midpointDPlus dt W +
        (1 / 4 : ℂ) • (Qperp * A * Qperp)) := rfl

@[simp, grind =]
lemma midpointSlabR_apply (dt : ℝ) (A W Qperp : Matrix n n ℂ) (i j : n) :
    midpointSlabR dt A W Qperp i j =
      ((dt : ℂ) • ((midpointDPlus dt W)ᴴ * A * midpointDPlus dt W +
        (1 / 4 : ℂ) • (Qperp * A * Qperp))) i j := rfl

/-- `midpointSlabP dt A W Qperp` is Hermitian when `A` and `Qperp` are Hermitian. -/
theorem isHermitian_midpointSlabP (dt : ℝ) {A : Matrix n n ℂ} (W : Matrix n n ℂ)
    {Qperp : Matrix n n ℂ} (hA : A.IsHermitian) (hQ : Qperp.IsHermitian) :
    (midpointSlabP dt A W Qperp).IsHermitian := by
  rw [midpointSlabP_def]
  have h1 : ((midpointDMinus dt W)ᴴ * A * midpointDMinus dt W).IsHermitian := by
    simpa [Matrix.mul_assoc] using isHermitian_conjTranspose_mul_mul (midpointDMinus dt W) hA
  have h2 : (Qperp * A * Qperp).IsHermitian := by
    simpa [Matrix.mul_assoc, hQ.eq] using isHermitian_conjTranspose_mul_mul Qperp hA
  have hqeq : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
  exact isHermitian_real_smul_matrix (h1.add (hqeq ▸ isHermitian_real_smul_matrix h2 (1 / 4))) dt

/-- `midpointSlabR dt A W Qperp` is Hermitian when `A` and `Qperp` are Hermitian. -/
theorem isHermitian_midpointSlabR (dt : ℝ) {A : Matrix n n ℂ} (W : Matrix n n ℂ)
    {Qperp : Matrix n n ℂ} (hA : A.IsHermitian) (hQ : Qperp.IsHermitian) :
    (midpointSlabR dt A W Qperp).IsHermitian := by
  rw [midpointSlabR_def]
  have h1 : ((midpointDPlus dt W)ᴴ * A * midpointDPlus dt W).IsHermitian := by
    simpa [Matrix.mul_assoc] using isHermitian_conjTranspose_mul_mul (midpointDPlus dt W) hA
  have h2 : (Qperp * A * Qperp).IsHermitian := by
    simpa [Matrix.mul_assoc, hQ.eq] using isHermitian_conjTranspose_mul_mul Qperp hA
  have hqeq : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
  exact isHermitian_real_smul_matrix (h1.add (hqeq ▸ isHermitian_real_smul_matrix h2 (1 / 4))) dt

/-- **Midpoint discrete energy identity**: for any `dt : ℝ` and Hermitian `A` and `Qperp`, the
slab quadratic form of `(midpointSlabP dt A W Qperp, midpointSlabQ dt A W Qperp,
midpointSlabR dt A W Qperp)` equals `dt` times the real part of the sum of `A`-quadratic forms
evaluated on `p = D_- u + D_+ v` and `q = i Qperp ((u + v) / 2)`. -/
theorem midpointSlabQuadForm_eq (dt : ℝ) {A : Matrix n n ℂ} (W : Matrix n n ℂ)
    {Qperp : Matrix n n ℂ} (hA : A.IsHermitian) (hQ : Qperp.IsHermitian) (u v : n → ℂ) :
    slabQuadForm (midpointSlabP dt A W Qperp) (midpointSlabQ dt A W Qperp)
      (midpointSlabR dt A W Qperp) u v =
      dt * Complex.re
        (star (midpointDMinus dt W *ᵥ u + midpointDPlus dt W *ᵥ v) ⬝ᵥ
          (A *ᵥ (midpointDMinus dt W *ᵥ u + midpointDPlus dt W *ᵥ v)) +
        star (Complex.I • (Qperp *ᵥ (((1 / 2 : ℝ) : ℂ) • (u + v)))) ⬝ᵥ
          (A *ᵥ (Complex.I • (Qperp *ᵥ (((1 / 2 : ℝ) : ℂ) • (u + v)))))) := by
  set Dm := midpointDMinus dt W
  set Dp := midpointDPlus dt W
  have hbilin (X Y : Matrix n n ℂ) (x y : n → ℂ) :
      star (X *ᵥ x) ⬝ᵥ (A *ᵥ (Y *ᵥ y)) = star x ⬝ᵥ ((Xᴴ * A * Y) *ᵥ y) := by
    rw [star_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul,
      ← Matrix.mul_assoc, ← dotProduct_mulVec]
  have hp : star (Dm *ᵥ u + Dp *ᵥ v) ⬝ᵥ (A *ᵥ (Dm *ᵥ u + Dp *ᵥ v)) =
      star u ⬝ᵥ ((Dmᴴ * A * Dm) *ᵥ u) + star u ⬝ᵥ ((Dmᴴ * A * Dp) *ᵥ v) +
        star v ⬝ᵥ ((Dpᴴ * A * Dm) *ᵥ u) + star v ⬝ᵥ ((Dpᴴ * A * Dp) *ᵥ v) := by
    rw [mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hbilin Dm Dm, hbilin Dm Dp, hbilin Dp Dm, hbilin Dp Dp]; abel
  have hq : star (Complex.I • (Qperp *ᵥ (((1 / 2 : ℝ) : ℂ) • (u + v)))) ⬝ᵥ
        (A *ᵥ (Complex.I • (Qperp *ᵥ (((1 / 2 : ℝ) : ℂ) • (u + v))))) =
      (1 / 4 : ℂ) * (star u ⬝ᵥ ((Qperp * A * Qperp) *ᵥ u) +
        star u ⬝ᵥ ((Qperp * A * Qperp) *ᵥ v) + star v ⬝ᵥ ((Qperp * A * Qperp) *ᵥ u) +
        star v ⬝ᵥ ((Qperp * A * Qperp) *ᵥ v)) := by
    have hQbilin (x y : n → ℂ) :
        star (Qperp *ᵥ x) ⬝ᵥ (A *ᵥ (Qperp *ᵥ y)) = star x ⬝ᵥ ((Qperp * A * Qperp) *ᵥ y) := by
      have h := hbilin Qperp Qperp x y; rwa [hQ.eq] at h
    have hcoeff : Complex.I • (Qperp *ᵥ (((1 / 2 : ℝ) : ℂ) • (u + v))) =
        (Complex.I / 2) • (Qperp *ᵥ (u + v)) := by
      rw [mulVec_smul, smul_smul]; congr 1
      simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
    have hc : star (Complex.I / 2 : ℂ) * (Complex.I / 2 : ℂ) = 1 / 4 := by
      rw [RCLike.star_def, map_div₀, Complex.conj_I, Complex.conj_ofNat]
      calc (-Complex.I / 2) * (Complex.I / 2) = -(Complex.I * Complex.I) / 4 := by ring
        _ = 1 / 4 := by rw [Complex.I_mul_I]; ring
    rw [hcoeff, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, hc, mulVec_add, mulVec_add, star_add, add_dotProduct,
      dotProduct_add, dotProduct_add, hQbilin u u, hQbilin u v, hQbilin v u, hQbilin v v]
    ring
  have hre_cross_A : Complex.re (star v ⬝ᵥ ((Dpᴴ * A * Dm) *ᵥ u)) =
      Complex.re (star u ⬝ᵥ ((Dmᴴ * A * Dp) *ᵥ v)) := by
    have hct : (Dmᴴ * A * Dp)ᴴ = Dpᴴ * A * Dm := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
        Matrix.mul_assoc]
    rw [← hct]; exact re_star_dotProduct_conjTranspose_mulVec (Dmᴴ * A * Dp) u v
  have hre_cross_Q : Complex.re (star v ⬝ᵥ ((Qperp * A * Qperp) *ᵥ u)) =
      Complex.re (star u ⬝ᵥ ((Qperp * A * Qperp) *ᵥ v)) := by
    have hct : (Qperp * A * Qperp)ᴴ = Qperp * A * Qperp := by
      rw [conjTranspose_mul, conjTranspose_mul, hQ.eq, hA.eq, Matrix.mul_assoc]
    have h := re_star_dotProduct_conjTranspose_mulVec (Qperp * A * Qperp) u v
    rwa [hct] at h
  have hqeq : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
  have hre14 : ∀ z : ℂ, Complex.re ((1 / 4 : ℂ) * z) = (1 / 4 : ℝ) * Complex.re z := fun z ↦ by
    rw [← hqeq, Complex.re_ofReal_mul]
  rw [Complex.add_re, hp, hq]
  simp only [Complex.add_re, hre14, hre_cross_A, hre_cross_Q]
  rw [slabQuadForm_def, midpointSlabP_def, midpointSlabQ_def, midpointSlabR_def]
  simp only [smul_mulVec, smul_add, dotProduct_smul, dotProduct_add, add_mulVec, smul_eq_mul,
    map_add, re_two_mul]
  change (Complex.re ((dt : ℂ) * _) + Complex.re ((dt : ℂ) * ((1 / 4 : ℂ) * _))) +
      2 * (Complex.re ((dt : ℂ) * _) + Complex.re ((dt : ℂ) * ((1 / 4 : ℂ) * _))) +
      (Complex.re ((dt : ℂ) * _) + Complex.re ((dt : ℂ) * ((1 / 4 : ℂ) * _))) = _
  simp only [Complex.re_ofReal_mul, hre14]; ring

/-- Helper rewriting the midpoint normal derivative `D_- u + D_+ v` in difference-average
coordinates `(v - u) / dt - i W ((u + v) / 2)`. -/
theorem midpointDMinus_mulVec_add_midpointDPlus_mulVec (dt : ℝ)
    (W : Matrix n n ℂ) (u v : n → ℂ) :
    midpointDMinus dt W *ᵥ u + midpointDPlus dt W *ᵥ v =
      ((1 / dt : ℝ) : ℂ) • (v - u) - Complex.I • (W *ᵥ (((1 / 2 : ℝ) : ℂ) • (u + v))) := by
  ext i
  simp only [midpointDMinus_def, midpointDPlus_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- **Positive semidefiniteness of the midpoint slab block matrix** for `0 < dt`, `A.PosDef`,
and Hermitian `Qperp`. -/
theorem posSemidef_slabBlockMatrix_midpointSlab {dt : ℝ} (hdt : 0 < dt)
    {A : Matrix n n ℂ} (W : Matrix n n ℂ) {Qperp : Matrix n n ℂ}
    (hA : A.PosDef) (hQ : Qperp.IsHermitian) :
    (slabBlockMatrix (midpointSlabP dt A W Qperp) (midpointSlabQ dt A W Qperp)
      (midpointSlabR dt A W Qperp)).PosSemidef := by
  refine posSemidef_of_isHermitian_of_forall_re_nonneg
    (isHermitian_slabBlockMatrix (midpointSlabQ dt A W Qperp)
      (isHermitian_midpointSlabP dt W hA.isHermitian hQ)
      (isHermitian_midpointSlabR dt W hA.isHermitian hQ)) fun x ↦ ?_
  rw [← Sum.elim_comp_inl_inr x, ← slabQuadForm_eq_re_slabBlockMatrix,
    midpointSlabQuadForm_eq dt W hA.isHermitian hQ, Complex.add_re]
  exact mul_nonneg hdt.le (add_nonneg (hA.posSemidef.re_dotProduct_nonneg _)
    (hA.posSemidef.re_dotProduct_nonneg _))

private lemma injective_midpointDMinus_and_midpointDPlus {dt : ℝ} (hdt : dt ≠ 0)
    {W : Matrix n n ℂ} (hW : W.IsHermitian) :
    Function.Injective (midpointDMinus dt W).mulVec ∧
      Function.Injective (midpointDPlus dt W).mulVec := by
  have hker (s : ℝ) (hs : s ≠ 0) :
      Function.Injective ((s : ℂ) • (1 : Matrix n n ℂ) - (Complex.I / 2) • W).mulVec := by
    intro x y hxy
    have hx : ((s : ℂ) • (1 : Matrix n n ℂ) - (Complex.I / 2) • W) *ᵥ (x - y) = 0 := by
      rw [mulVec_sub, hxy, sub_self]
    have hdot : star (x - y) ⬝ᵥ
        (((s : ℂ) • (1 : Matrix n n ℂ) - (Complex.I / 2) • W) *ᵥ (x - y)) = 0 := by
      rw [hx, dotProduct_zero]
    rw [sub_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
    have him : Complex.im (star (x - y) ⬝ᵥ (W *ᵥ (x - y))) = 0 :=
      hW.im_star_dotProduct_mulVec_self (x - y)
    have hxx_im : Complex.im (star (x - y) ⬝ᵥ (x - y)) = 0 := by
      simpa using (isHermitian_one (n := n) (α := ℂ)).im_star_dotProduct_mulVec_self (x - y)
    have hre := congrArg Complex.re hdot
    simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      him, hxx_im, mul_zero, sub_zero, zero_div, zero_mul, sub_self] at hre
    have hre0 : Complex.re (star (x - y) ⬝ᵥ (x - y)) = 0 :=
      (mul_eq_zero.mp hre).resolve_left hs
    exact sub_eq_zero.mp ((re_dotProduct_eq_zero_iff_of_posDef (PosDef.one (R := ℂ)) (x - y)).mp
      (by simpa using hre0))
  refine ⟨?_, ?_⟩
  · simpa [midpointDMinus_def] using hker (-(1 / dt)) (neg_ne_zero.mpr (one_div_ne_zero hdt))
  · simpa [midpointDPlus_def] using hker (1 / dt) (one_div_ne_zero hdt)

/-- **Strict positive definiteness of the midpoint top-face block** for `0 < dt`, `A.PosDef`,
and Hermitian `W`, `Qperp`. -/
theorem posDef_midpointSlabP {dt : ℝ} (hdt : 0 < dt)
    {A : Matrix n n ℂ} {W Qperp : Matrix n n ℂ}
    (hA : A.PosDef) (hW : W.IsHermitian) (hQ : Qperp.IsHermitian) :
    (midpointSlabP dt A W Qperp).PosDef := by
  rw [midpointSlabP_def]
  have h1 := hA.conjTranspose_mul_mul_same (injective_midpointDMinus_and_midpointDPlus hdt.ne' hW).1
  have hQAQ : (Qperp * A * Qperp).PosSemidef := by
    simpa [Matrix.mul_assoc, hQ.eq] using hA.posSemidef.conjTranspose_mul_mul_same Qperp
  have hqeq : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
  exact posDef_real_smul_matrix
    (h1.add_posSemidef (hqeq ▸ posSemidef_real_smul_matrix hQAQ (by norm_num))) hdt

/-- **Strict positive definiteness of the midpoint bottom-face block** for `0 < dt`, `A.PosDef`,
and Hermitian `W`, `Qperp`. -/
theorem posDef_midpointSlabR {dt : ℝ} (hdt : 0 < dt)
    {A : Matrix n n ℂ} {W Qperp : Matrix n n ℂ}
    (hA : A.PosDef) (hW : W.IsHermitian) (hQ : Qperp.IsHermitian) :
    (midpointSlabR dt A W Qperp).PosDef := by
  rw [midpointSlabR_def]
  have h1 := hA.conjTranspose_mul_mul_same (injective_midpointDMinus_and_midpointDPlus hdt.ne' hW).2
  have hQAQ : (Qperp * A * Qperp).PosSemidef := by
    simpa [Matrix.mul_assoc, hQ.eq] using hA.posSemidef.conjTranspose_mul_mul_same Qperp
  have hqeq : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
  exact posDef_real_smul_matrix
    (h1.add_posSemidef (hqeq ▸ posSemidef_real_smul_matrix hQAQ (by norm_num))) hdt

/-- **Exact Cayley equilibrium factorization for midpoint slabs**: for `0 < dt`, Hermitian `A`,
`W`, `Qperp`, and `1 + μ * dt / 2 ≠ 0` with `z = cayleyDecayFactor dt μ`, the discrete three-term
recurrence operator factors identically into `-((dt / 4) * (1 + z) ^ 2)` times
`(μ • 1 + i W) * A * (μ • 1 + i W) - Qperp * A * Qperp`. -/
theorem midpointSlab_cayley_equilibrium {dt : ℝ} (hdt : 0 < dt)
    {A W Qperp : Matrix n n ℂ} (hA : A.IsHermitian) (hW : W.IsHermitian)
    (hQ : Qperp.IsHermitian) {μ : ℂ} (hden : 1 + μ * (dt : ℂ) / 2 ≠ 0) :
    let z := cayleyDecayFactor dt μ
    (midpointSlabQ dt A W Qperp)ᴴ +
        z • (midpointSlabP dt A W Qperp + midpointSlabR dt A W Qperp) +
        z ^ 2 • midpointSlabQ dt A W Qperp =
      (-((dt : ℂ) / 4) * (1 + z) ^ 2) •
        ((μ • 1 + Complex.I • W) * A * (μ • 1 + Complex.I • W) - Qperp * A * Qperp) := by
  intro z
  set Dm := midpointDMinus dt W
  set Dp := midpointDPlus dt W
  set L : Matrix n n ℂ := μ • 1 + Complex.I • W
  have hQct : (midpointSlabQ dt A W Qperp)ᴴ =
      (dt : ℂ) • (Dpᴴ * A * Dm + (1 / 4 : ℂ) • (Qperp * A * Qperp)) := by
    rw [midpointSlabQ_def, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
      conjTranspose_mul, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hA.eq, hQ.eq, Matrix.mul_assoc, Matrix.mul_assoc]
    have hdt_star : star (dt : ℂ) = (dt : ℂ) := by rw [RCLike.star_def, Complex.conj_ofReal]
    have h4_star : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
      rw [RCLike.star_def, map_div₀, map_one, Complex.conj_ofNat]
    rw [hdt_star, h4_star]
  have hkin : Dpᴴ * A * Dm + z • (Dmᴴ * A * Dm + Dpᴴ * A * Dp) + z ^ 2 • (Dmᴴ * A * Dp) =
      (-((1 + z) ^ 2 / 4)) • (L * A * L) := by
    have hfac : Dpᴴ * A * Dm + z • (Dmᴴ * A * Dm + Dpᴴ * A * Dp) + z ^ 2 • (Dmᴴ * A * Dp) =
        (Dpᴴ + z • Dmᴴ) * A * (Dm + z • Dp) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        smul_smul, sq]; abel
    rw [hfac, conjTranspose_midpointDPlus_add_smul_conjTranspose_midpointDMinus hdt.ne' hden hW,
      midpointDMinus_add_smul_midpointDPlus hdt.ne' hden W, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    congr 1; ring
  rw [hQct, midpointSlabP_def, midpointSlabQ_def, midpointSlabR_def]
  ext i j
  have hkin_ij := congrFun (congrFun hkin i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hkin_ij ⊢
  linear_combination (dt : ℂ) * hkin_ij

/-- **Step-size independence of the discrete Cayley mode flux**: for `0 < dt`, Hermitian `W`, and
`1 + μ * dt / 2 ≠ 0`, any continuous eigenmode `φ` annihilated by
`(μ • 1 + i W) * A * (μ • 1 + i W) - Qperp * A * Qperp` satisfies
`(P_mid + cayleyDecayFactor dt μ • Q_mid) *ᵥ φ = (A * (μ • 1 + i W)) *ᵥ φ`. -/
theorem midpointSlab_cayley_flux {dt : ℝ} (hdt : 0 < dt)
    (A : Matrix n n ℂ) {W : Matrix n n ℂ} (hW : W.IsHermitian) (Qperp : Matrix n n ℂ)
    {μ : ℂ} (hden : 1 + μ * (dt : ℂ) / 2 ≠ 0) {φ : n → ℂ}
    (heig : ((μ • 1 + Complex.I • W) * A * (μ • 1 + Complex.I • W) -
      Qperp * A * Qperp) *ᵥ φ = 0) :
    (midpointSlabP dt A W Qperp + cayleyDecayFactor dt μ • midpointSlabQ dt A W Qperp) *ᵥ φ =
      (A * (μ • 1 + Complex.I • W)) *ᵥ φ := by
  set z := cayleyDecayFactor dt μ
  set L : Matrix n n ℂ := μ • 1 + Complex.I • W
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt.ne'
  have hz_cancel : ((1 + z) / 2) * (1 + μ * (dt : ℂ) / 2) = 1 := by
    rw [one_add_cayleyDecayFactor hden]
    have h2 : 2 / (1 + μ * (dt : ℂ) / 2) / 2 = 1 / (1 + μ * (dt : ℂ) / 2) := by ring
    rw [h2, one_div_mul_cancel hden]
  have hQφ : (Qperp * A * Qperp) *ᵥ φ = (L * A * L) *ᵥ φ :=
    (sub_eq_zero.mp (sub_mulVec (L * A * L) (Qperp * A * Qperp) φ ▸ heig)).symm
  have hop : midpointSlabP dt A W Qperp + z • midpointSlabQ dt A W Qperp =
      (dt : ℂ) • ((midpointDMinus dt W)ᴴ * A * (midpointDMinus dt W + z • midpointDPlus dt W)) +
        (((dt : ℂ) / 4) * (1 + z)) • (Qperp * A * Qperp) := by
    rw [midpointSlabP_def, midpointSlabQ_def]
    simp only [Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hop, add_mulVec, smul_mulVec, midpointDMinus_add_smul_midpointDPlus hdt.ne' hden W,
    Matrix.mul_smul, smul_mulVec, smul_smul, conjTranspose_midpointDMinus dt hW, smul_mulVec,
    hQφ, ← smul_mulVec, ← smul_mulVec, ← add_mulVec]
  have hcomb :
      ((dt : ℂ) * -((1 + z) / 2)) •
          (((-(1 / dt : ℝ) : ℂ) • 1 + (Complex.I / 2) • W) * A * L) +
        (((dt : ℂ) / 4) * (1 + z)) • (L * A * L) = A * L := by
    dsimp [L]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_div, Complex.ofReal_one]
    have hc1 : (dt : ℂ) * -((1 + z) / 2) * -(1 / (dt : ℂ)) +
        (dt : ℂ) / 4 * (1 + z) * μ = 1 := by
      calc _ = ((1 + z) / 2) * ((dt : ℂ) / (dt : ℂ) + μ * (dt : ℂ) / 2) := by ring
        _ = 1 := by rw [div_self hdtC]; exact hz_cancel
    linear_combination hc1 * (A * (μ • 1 + Complex.I • W)) i j
  rw [hcomb]

end MidpointCayley

/-! ### Section 4: Concrete `Fin 2` Witnesses and Sharpness Counterexamples -/

section FinTwoWitnesses

/-- **Concrete `Fin 2` decoupled midpoint slab and Riccati doubling witness**: with `dt = 1`,
`A = 1`, `W = 0`, and `Qperp = diagonal ![0, 2]`:
1. `P_mid` and `R_mid` are positive definite even though `slabBlockMatrix P_mid Q_mid R_mid` has
   a nontrivial kernel.
2. One doubling step yields `P_1 = diagonal ![1/2, 2]`, `Q_1 = diagonal ![-1/2, 0]`, and exact
   DtN preservation `slabDoublingDtN P_mid Q_mid R_mid 1 = diagonal ![0, 2]`.
3. On the decaying eigenmode `![0, 1]` with `μ = 2`, the Cayley factor is `0` and the discrete
   mode flux equals `![0, 2]`. -/
theorem midpointSlab_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let W : Matrix (Fin 2) (Fin 2) ℂ := 0
    let Qperp : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0, 2]
    let P := midpointSlabP 1 A W Qperp
    let Q := midpointSlabQ 1 A W Qperp
    let R := midpointSlabR 1 A W Qperp
    P.PosDef ∧ R.PosDef ∧
      (∃ x : (Fin 2 ⊕ Fin 2) → ℂ, x ≠ 0 ∧ slabBlockMatrix P Q R *ᵥ x = 0) ∧
      slabGlueP P Q R = diagonal ![(1 / 2 : ℂ), 2] ∧
      slabGlueQ P Q R = diagonal ![(-1 / 2 : ℂ), 0] ∧
      slabDoublingDtN P Q R 1 = diagonal ![0, (2 : ℂ)] ∧
      cayleyDecayFactor 1 2 = 0 ∧
      (P + cayleyDecayFactor 1 2 • Q) *ᵥ ![0, 1] = ![0, (2 : ℂ)] := by
  intro A W Qperp P Q R
  have hA : A.PosDef := PosDef.one
  have hW : W.IsHermitian := isHermitian_zero
  have hQ : Qperp.IsHermitian := isHermitian_diagonal_iff.mpr (by simp [Fin.forall_fin_two])
  have hP_eq : P = diagonal ![(1 : ℂ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, midpointSlabP, midpointDMinus, A, W, Qperp]
    norm_num
  have hQ_eq : Q = diagonal ![(-1 : ℂ), 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, midpointSlabQ, midpointDMinus, midpointDPlus, A, W, Qperp]
    norm_num
  have hR_eq : R = diagonal ![(1 : ℂ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, midpointSlabR, midpointDPlus, A, W, Qperp]
    norm_num
  have hPR_inv : (P + R)⁻¹ = diagonal ![(1 / 2 : ℂ), 1 / 4] := by
    refine inv_eq_left_inv ?_; rw [hP_eq, hR_eq]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hQct : Qᴴ = diagonal ![(-1 : ℂ), 0] := by
    rw [hQ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hP1 : slabGlueP P Q R = diagonal ![(1 / 2 : ℂ), 2] := by
    rw [slabGlueP_def, hPR_inv, hQct, hP_eq, hQ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hQ1 : slabGlueQ P Q R = diagonal ![(-1 / 2 : ℂ), 0] := by
    rw [slabGlueQ_def, hPR_inv, hQ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hR1 : slabGlueR P Q R = diagonal ![(1 / 2 : ℂ), 2] := by
    rw [slabGlueR_def, hPR_inv, hQct, hR_eq, hQ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hR1_inv : (slabGlueR P Q R)⁻¹ = diagonal ![(2 : ℂ), 1 / 2] := by
    refine inv_eq_left_inv ?_; rw [hR1]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨posDef_midpointSlabP zero_lt_one hA hW hQ, posDef_midpointSlabR zero_lt_one hA hW hQ,
    ⟨Sum.elim ![1, 0] ![1, 0], ?_, ?_⟩, hP1, hQ1, ?_, ?_, ?_⟩
  · intro h0; have h00 := congrFun h0 (Sum.inl 0); simp at h00
  · rw [slabBlockMatrix_def, hQct, hP_eq, hQ_eq, hR_eq]
    ext x; rcases x with i | i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  · rw [slabDoublingDtN_succ, slabSchurDtN_def]
    simp only [slabGlueIter_zero]; rw [hR1_inv, hP1, hQ1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofNat]; norm_num
  · norm_num [cayleyDecayFactor_def]
  · have hcz : cayleyDecayFactor 1 2 = 0 := by norm_num [cayleyDecayFactor_def]
    rw [hcz, zero_smul, add_zero, hP_eq]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- **Hypothesis sharpness for `le_slabQuadForm`**: when `R` is negative definite (`R = -1` on
`Fin 2`), `slabQuadForm P Q R` fails to dominate `slabSchurDtN P Q R` at `(![1, 0], 0)`. -/
theorem not_le_slabQuadForm_neg_one_fin_two :
    ¬ (RCLike.re (star (![1, 0] : Fin 2 → ℝ) ⬝ᵥ
          (slabSchurDtN (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) *ᵥ ![1, 0])) ≤
        slabQuadForm (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) ![1, 0] 0) := by
  have hneg1_inv : (-1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = -1 := inv_eq_left_inv (by simp)
  have hschur : slabSchurDtN (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [slabSchurDtN_def, hneg1_inv]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  rw [hschur, slabQuadForm_zero_right]; simp [Matrix.mulVec, dotProduct]

/-- **Hypothesis sharpness for `slabQuadForm_slabGlue_le`**: when `P + R` is negative definite
(`P = -1`, `Q = 0`, `R = -1` on `Fin 2`), the glued form exceeds the sum of stacked forms at
`w = ![1, 0]`. -/
theorem not_slabQuadForm_slabGlue_le_neg_one_fin_two :
    ¬ (slabQuadForm (slabGlueP (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-1))
          (slabGlueQ (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-1))
          (slabGlueR (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-1)) 0 0 ≤
        slabQuadForm (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-1) 0 ![1, 0] +
          slabQuadForm (-1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (-1) ![1, 0] 0) := by
  simp [slabQuadForm_def, slabGlueP_def, slabGlueQ_def, slabGlueR_def, Matrix.mulVec, dotProduct]

end FinTwoWitnesses

end Matrix
