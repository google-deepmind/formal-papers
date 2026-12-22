module

public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Cross-Term Continuous Algebraic Riccati Equations, Block Positivity, and LMI Duality

This module develops two-way block Schur-complement positivity criteria, continuous-time algebraic
Riccati equations with state–control cross weighting (cross-term CARE), shifted-system reductions
to standard CARE, and the Ait Rami–Zhou linear matrix inequality (LMI) and semidefinite programming
(SDP) duality theory over `ℝ`:

1. **Principal block positivity and two-way Schur-complement characterizations**:
   - Principal block inheritance for `Matrix.PosSemidef` (`Matrix.PosSemidef.fromBlocks₁₁`,
     `Matrix.PosSemidef.fromBlocks₂₂`) and `Matrix.PosDef` (`Matrix.PosDef.of_fromBlocks₁₁`,
     `Matrix.PosDef.of_fromBlocks₂₂`).
   - Semidefinite and strict positive-definite Schur-complement equivalences around either
     diagonal block (`Matrix.posSemidef_fromBlocks₂₂_iff_of_posDef`,
     `Matrix.posSemidef_fromBlocks₁₁_iff_of_posDef`, `Matrix.posDef_fromBlocks₁₁_iff`, together
     with upstream `Matrix.posDef_fromBlocks₂₂_iff`).
2. **Cross-term CARE, shifted-system reduction, uniqueness, and existence**:
   - `Matrix.crossCAREResidual`, `Matrix.crossCAREGain`, `Matrix.crossCAREClosedLoop`,
     `Matrix.IsCrossCARE`, and `Matrix.IsStabilizingCrossCARE` with complete `_def` and
     `@[simp, grind =]` `_apply`/`_iff` APIs.
   - Exact reduction to standard CARE at shifted drift `A - B * R⁻¹ * S` and Schur-complement state
     weight `Q - Sᵀ * R⁻¹ * S`, uniqueness of stabilizing solutions, and existence/uniqueness under
     continuous stabilizability and detectability (`Matrix.eq_of_isStabilizingCrossCARE`,
     `Matrix.existsUnique_posSemidef_isStabilizingCrossCARE_factorized`,
     `Matrix.existsUnique_posSemidef_isStabilizingCrossCARE`).
3. **Ait Rami–Zhou Schur-complement LMI and trace SDP optimality**:
   - Block LMI pencil `Matrix.crossCARELMI`, semidefinite/strict LMI equivalences, Loewner
     maximality `P - X ≥ 0` and trace maximization `X.trace ≤ P.trace` (with equality iff `X = P`)
     over all symmetric LMI-feasible matrices `X`, and equivalence between existence of a
     stabilizing cross-term CARE solution and strict LMI feasibility under stabilizability
     (`Matrix.exists_isStabilizingCrossCARE_iff_exists_posDef_crossCARELMI`).
4. **Concrete `Fin 2` witnesses**:
   - Coupled `Fin 2` cross-term witness (`S ≠ 0`) verifying `Matrix.IsStabilizingCrossCARE`, LMI
     semidefiniteness, and a strict trace gap `X.trace < P.trace` for a strictly LMI-feasible `X`.
   - `Fin 2` sharpness counterexample showing `Matrix.IsContinuousStabilizable` cannot be omitted in
     `Matrix.exists_isStabilizingCrossCARE_iff_exists_posDef_crossCARELMI`.

## Main declarations

- `Matrix.PosSemidef.fromBlocks₁₁`, `Matrix.PosSemidef.fromBlocks₂₂`,
  `Matrix.PosDef.of_fromBlocks₁₁`, `Matrix.PosDef.of_fromBlocks₂₂`,
  `Matrix.posSemidef_fromBlocks₂₂_iff_of_posDef`, `Matrix.posSemidef_fromBlocks₁₁_iff_of_posDef`,
  `Matrix.posDef_fromBlocks₁₁_iff`.
- `Matrix.crossCAREResidual`, `Matrix.isSymm_crossCAREResidual`,
  `Matrix.crossCAREResidual_zero_cross`, `Matrix.crossCAREGain`, `Matrix.crossCAREGain_zero_cross`,
  `Matrix.crossCAREClosedLoop`, `Matrix.IsCrossCARE`, `Matrix.IsStabilizingCrossCARE`,
  `Matrix.crossCAREResidual_eq_careResidual`, `Matrix.crossCAREClosedLoop_eq_careClosedLoop`,
  `Matrix.isCrossCARE_iff_isContinuousARE`, `Matrix.isStabilizingCrossCARE_iff_isStabilizingCARE`,
  `Matrix.eq_of_isStabilizingCrossCARE`,
  `Matrix.existsUnique_posSemidef_isStabilizingCrossCARE_factorized`,
  `Matrix.existsUnique_posSemidef_isStabilizingCrossCARE`.
- `Matrix.crossCARELMI`, `Matrix.isSymm_crossCARELMI`, `Matrix.posSemidef_crossCARELMI_iff`,
  `Matrix.posDef_crossCARELMI_iff`, `Matrix.posSemidef_crossCARELMI_of_isCrossCARE`,
  `Matrix.posSemidef_sub_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI`,
  `Matrix.trace_le_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI`,
  `Matrix.trace_eq_iff_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI`,
  `Matrix.exists_isStabilizingCrossCARE_iff_exists_posDef_crossCARELMI`.
- `Matrix.crossCARE_fin_two_witness`,
  `Matrix.crossCARELMI_stabilizable_sharpness_fin_two_witness`.

## References

* Lucky Qiaofeng Li, Xizhi Su, *Numerical Method for a Class of Algebraic Riccati Equations*,
  arXiv:2011.00047 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Block-Matrix Principal Positivity and Two-Way Schur Complement Criteria -/

section PrincipalBlocks

variable {n m R : Type*} [Ring R] [PartialOrder R] [StarRing R]

/-- The top-left block `A` of a positive-semidefinite block matrix `fromBlocks A B C D` is positive
semidefinite. -/
theorem PosSemidef.fromBlocks₁₁ {A : Matrix n n R} {B : Matrix n m R} {C : Matrix m n R}
    {D : Matrix m m R} (h : (fromBlocks A B C D).PosSemidef) : A.PosSemidef :=
  h.submatrix Sum.inl

/-- The bottom-right block `D` of a positive-semidefinite block matrix `fromBlocks A B C D` is
positive semidefinite. -/
theorem PosSemidef.fromBlocks₂₂ {A : Matrix n n R} {B : Matrix n m R} {C : Matrix m n R}
    {D : Matrix m m R} (h : (fromBlocks A B C D).PosSemidef) : D.PosSemidef :=
  h.submatrix Sum.inr

/-- The top-left block `A` of a positive-definite block matrix `fromBlocks A B C D` is positive
definite. -/
theorem PosDef.of_fromBlocks₁₁ {A : Matrix n n R} {B : Matrix n m R} {C : Matrix m n R}
    {D : Matrix m m R} (h : (fromBlocks A B C D).PosDef) : A.PosDef :=
  h.submatrix Sum.inl_injective

/-- The bottom-right block `D` of a positive-definite block matrix `fromBlocks A B C D` is positive
definite. -/
theorem PosDef.of_fromBlocks₂₂ {A : Matrix n n R} {B : Matrix n m R} {C : Matrix m n R}
    {D : Matrix m m R} (h : (fromBlocks A B C D).PosDef) : D.PosDef :=
  h.submatrix Sum.inr_injective

end PrincipalBlocks

section SchurComplementReal

variable {n m : Type*}

/-- **Two-way semidefinite Schur-complement criterion around the `(2, 2)` block**: when `D.PosDef`,
`(fromBlocks A B Bᵀ D).PosSemidef` holds if and only if `(A - B * D⁻¹ * Bᵀ).PosSemidef`. -/
theorem posSemidef_fromBlocks₂₂_iff_of_posDef [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {D : Matrix m m ℝ} (hD : D.PosDef) :
    (fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  let _ : Invertible D := hD.isUnit.invertible
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.fromBlocks₂₂ A B hD

/-- **Two-way semidefinite Schur-complement criterion around the `(1, 1)` block**: when `A.PosDef`,
`(fromBlocks A B Bᵀ D).PosSemidef` holds if and only if `(D - Bᵀ * A⁻¹ * B).PosSemidef`. -/
theorem posSemidef_fromBlocks₁₁_iff_of_posDef [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (B : Matrix n m ℝ) {D : Matrix m m ℝ} (hA : A.PosDef) :
    (fromBlocks A B Bᵀ D).PosSemidef ↔ (D - Bᵀ * A⁻¹ * B).PosSemidef := by
  let _ : Invertible A := hA.isUnit.invertible
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.fromBlocks₁₁ B D hA

/-- **Two-way positive-definite Schur-complement criterion around the `(1, 1)` block**:
`(fromBlocks A B Bᵀ D).PosDef` holds if and only if `A.PosDef` and `(D - Bᵀ * A⁻¹ * B).PosDef`. -/
theorem posDef_fromBlocks₁₁_iff [Fintype n] [DecidableEq n] [Finite m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix m m ℝ) :
    (fromBlocks A B Bᵀ D).PosDef ↔ A.PosDef ∧ (D - Bᵀ * A⁻¹ * B).PosDef := by
  have hswap : fromBlocks A B Bᵀ D =
      (fromBlocks D Bᵀ (Bᵀ)ᴴ A).submatrix (Equiv.sumComm n m) (Equiv.sumComm n m) := by
    ext (i | i) (j | j) <;> rfl
  refine ⟨fun h ↦ ?_, fun ⟨hA, hS⟩ ↦ ?_⟩
  · have hA : A.PosDef := h.of_fromBlocks₁₁
    let _ : Invertible A := hA.isUnit.invertible
    have h' : (fromBlocks D Bᵀ (Bᵀ)ᴴ A).PosDef := by
      rwa [hswap, posDef_submatrix_equiv] at h
    exact ⟨hA, by
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
        (posDef_fromBlocks₂₂_iff D Bᵀ hA).mp h'⟩
  · let _ : Invertible A := hA.isUnit.invertible
    rw [hswap, posDef_submatrix_equiv, posDef_fromBlocks₂₂_iff D Bᵀ hA]
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using hS

end SchurComplementReal

/-! ### 2. Cross-Term Continuous-Time Algebraic Riccati Equation and Shifted Reduction -/

section CrossCAREDefs

variable {n m p : Type*} [Fintype n] [Fintype m]

/-- The **cross-term continuous-time algebraic Riccati residual**
`P * A + Aᵀ * P + Q - (P * B + Sᵀ) * R_inv * (Bᵀ * P + S)`. -/
def crossCAREResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R_inv : Matrix m m ℝ)
    (S : Matrix m n ℝ) (Q P : Matrix n n ℝ) : Matrix n n ℝ :=
  P * A + Aᵀ * P + Q - (P * B + Sᵀ) * R_inv * (Bᵀ * P + S)

/-- Definitional formula for `Matrix.crossCAREResidual`. -/
theorem crossCAREResidual_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R_inv : Matrix m m ℝ)
    (S : Matrix m n ℝ) (Q P : Matrix n n ℝ) :
    crossCAREResidual A B R_inv S Q P =
      P * A + Aᵀ * P + Q - (P * B + Sᵀ) * R_inv * (Bᵀ * P + S) := rfl

/-- Entrywise evaluation of `Matrix.crossCAREResidual`. -/
@[simp, grind =]
lemma crossCAREResidual_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R_inv : Matrix m m ℝ)
    (S : Matrix m n ℝ) (Q P : Matrix n n ℝ) (i j : n) :
    crossCAREResidual A B R_inv S Q P i j =
      (P * A + Aᵀ * P + Q - (P * B + Sᵀ) * R_inv * (Bᵀ * P + S)) i j := rfl

/-- Symmetry preservation of `Matrix.crossCAREResidual` when `R_inv`, `Q`, and `P` are symmetric. -/
theorem isSymm_crossCAREResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R_inv : Matrix m m ℝ}
    (S : Matrix m n ℝ) {Q P : Matrix n n ℝ} (hR : R_inv.IsSymm) (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (crossCAREResidual A B R_inv S Q P).IsSymm := by
  rw [crossCAREResidual_def, IsSymm, transpose_sub, transpose_add, transpose_add, transpose_mul,
    transpose_mul, transpose_mul, transpose_mul, transpose_add, transpose_add, transpose_mul,
    transpose_mul, transpose_transpose, transpose_transpose, transpose_transpose, hP.eq, hQ.eq,
    hR.eq]
  simp only [Matrix.mul_assoc]
  abel

/-- At zero cross-term `S = 0`, `Matrix.crossCAREResidual` coincides with `Matrix.careResidual`. -/
theorem crossCAREResidual_zero_cross (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R_inv : Matrix m m ℝ)
    (Q P : Matrix n n ℝ) :
    crossCAREResidual A B R_inv 0 Q P = careResidual A B R_inv Q P := by
  rw [crossCAREResidual_def, careResidual_def, transpose_zero, add_zero, add_zero]
  simp only [Matrix.mul_assoc]
  abel

/-- **Shifted-system residual identity**: when `R_inv.IsSymm`, `crossCAREResidual` equals
`careResidual` at shifted drift `A - B * R_inv * S` and Schur-complement state weight
`Q - Sᵀ * R_inv * S`. -/
theorem crossCAREResidual_eq_careResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R_inv : Matrix m m ℝ} (S : Matrix m n ℝ) (Q P : Matrix n n ℝ) (hR : R_inv.IsSymm) :
    crossCAREResidual A B R_inv S Q P =
      careResidual (A - B * R_inv * S) B R_inv (Q - Sᵀ * R_inv * S) P := by
  rw [crossCAREResidual_def, careResidual_def, transpose_sub, transpose_mul, transpose_mul, hR.eq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

section WithDecidableEqM

variable [DecidableEq m]

/-- The **cross-term continuous-time LQR feedback gain** `R⁻¹ * (Bᵀ * P + S)`. -/
noncomputable def crossCAREGain (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix m n ℝ)
    (P : Matrix n n ℝ) : Matrix m n ℝ :=
  R⁻¹ * (Bᵀ * P + S)

/-- Definitional formula for `Matrix.crossCAREGain`. -/
theorem crossCAREGain_def (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix m n ℝ)
    (P : Matrix n n ℝ) :
    crossCAREGain B R S P = R⁻¹ * (Bᵀ * P + S) := rfl

/-- Entrywise evaluation of `Matrix.crossCAREGain`. -/
@[simp, grind =]
lemma crossCAREGain_apply (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix m n ℝ)
    (P : Matrix n n ℝ) (i : m) (j : n) :
    crossCAREGain B R S P i j = (R⁻¹ * (Bᵀ * P + S)) i j := rfl

/-- At zero cross-term `S = 0`, `Matrix.crossCAREGain` coincides with `Matrix.careGain`. -/
theorem crossCAREGain_zero_cross (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    crossCAREGain B R 0 P = careGain B R P := by
  rw [crossCAREGain_def, careGain_def, add_zero, Matrix.mul_assoc]

/-- The **cross-term closed-loop drift matrix** `A - B * crossCAREGain B R S P`. -/
noncomputable def crossCAREClosedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (S : Matrix m n ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A - B * crossCAREGain B R S P

/-- Definitional formula for `Matrix.crossCAREClosedLoop`. -/
theorem crossCAREClosedLoop_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (S : Matrix m n ℝ) (P : Matrix n n ℝ) :
    crossCAREClosedLoop A B R S P = A - B * crossCAREGain B R S P := rfl

/-- Entrywise evaluation of `Matrix.crossCAREClosedLoop`. -/
@[simp, grind =]
lemma crossCAREClosedLoop_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (S : Matrix m n ℝ) (P : Matrix n n ℝ) (i j : n) :
    crossCAREClosedLoop A B R S P i j = (A - B * crossCAREGain B R S P) i j := rfl

/-- **Shifted closed-loop identity**: `crossCAREClosedLoop A B R S P` coincides with
`careClosedLoop (A - B * R⁻¹ * S) B R P`. -/
theorem crossCAREClosedLoop_eq_careClosedLoop (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (S : Matrix m n ℝ) (P : Matrix n n ℝ) :
    crossCAREClosedLoop A B R S P = careClosedLoop (A - B * R⁻¹ * S) B R P := by
  rw [crossCAREClosedLoop_def, crossCAREGain_def, careClosedLoop_def, careGain_def]
  simp only [Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- `P` solves the **cross-term continuous-time algebraic Riccati equation (cross-term CARE)** if
`P.IsSymm` and `crossCAREResidual A B R⁻¹ S Q P = 0`. -/
def IsCrossCARE (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix m n ℝ)
    (Q P : Matrix n n ℝ) : Prop :=
  P.IsSymm ∧ crossCAREResidual A B R⁻¹ S Q P = 0

/-- Definitional unfolding of `Matrix.IsCrossCARE`. -/
theorem isCrossCARE_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (S : Matrix m n ℝ) (Q P : Matrix n n ℝ) :
    IsCrossCARE A B R S Q P = (P.IsSymm ∧ crossCAREResidual A B R⁻¹ S Q P = 0) := rfl

/-- Characterization of `Matrix.IsCrossCARE`. -/
@[simp, grind =]
lemma isCrossCARE_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {S : Matrix m n ℝ} {Q P : Matrix n n ℝ} :
    IsCrossCARE A B R S Q P ↔ P.IsSymm ∧ crossCAREResidual A B R⁻¹ S Q P = 0 := Iff.rfl

/-- **Equivalence between `IsCrossCARE` and shifted `IsContinuousARE`** when `R.IsSymm`. -/
theorem isCrossCARE_iff_isContinuousARE {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {S : Matrix m n ℝ} {Q P : Matrix n n ℝ} (hR : R.IsSymm) :
    IsCrossCARE A B R S Q P ↔ IsContinuousARE (A - B * R⁻¹ * S) B R (Q - Sᵀ * R⁻¹ * S) P := by
  rw [isCrossCARE_iff, isContinuousARE_iff, crossCAREResidual_eq_careResidual A B S Q P hR.inv]

section WithDecidableEqN

variable [DecidableEq n]

/-- `P` is a **stabilizing cross-term CARE solution** if `IsCrossCARE A B R S Q P` and
`(crossCAREClosedLoop A B R S P).IsHurwitzStable`. -/
def IsStabilizingCrossCARE (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (S : Matrix m n ℝ) (Q P : Matrix n n ℝ) : Prop :=
  IsCrossCARE A B R S Q P ∧ (crossCAREClosedLoop A B R S P).IsHurwitzStable

/-- Definitional unfolding of `Matrix.IsStabilizingCrossCARE`. -/
theorem isStabilizingCrossCARE_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (S : Matrix m n ℝ) (Q P : Matrix n n ℝ) :
    IsStabilizingCrossCARE A B R S Q P =
      (IsCrossCARE A B R S Q P ∧ (crossCAREClosedLoop A B R S P).IsHurwitzStable) := rfl

/-- Characterization of `Matrix.IsStabilizingCrossCARE`. -/
@[simp, grind =]
lemma isStabilizingCrossCARE_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {S : Matrix m n ℝ} {Q P : Matrix n n ℝ} :
    IsStabilizingCrossCARE A B R S Q P ↔
      IsCrossCARE A B R S Q P ∧ (crossCAREClosedLoop A B R S P).IsHurwitzStable := Iff.rfl

/-- **Equivalence between `IsStabilizingCrossCARE` and shifted `IsStabilizingCARE`** when
`R.IsSymm`. -/
theorem isStabilizingCrossCARE_iff_isStabilizingCARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {S : Matrix m n ℝ} {Q P : Matrix n n ℝ} (hR : R.IsSymm) :
    IsStabilizingCrossCARE A B R S Q P ↔
      IsStabilizingCARE (A - B * R⁻¹ * S) B R (Q - Sᵀ * R⁻¹ * S) P := by
  rw [isStabilizingCrossCARE_iff, isStabilizingCARE_iff, isCrossCARE_iff_isContinuousARE hR,
    crossCAREClosedLoop_eq_careClosedLoop]

/-- **Uniqueness of stabilizing cross-term CARE solutions** when `R.IsSymm`. -/
theorem eq_of_isStabilizingCrossCARE {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {S : Matrix m n ℝ} {Q P₁ P₂ : Matrix n n ℝ} (hR : R.IsSymm)
    (h₁ : IsStabilizingCrossCARE A B R S Q P₁) (h₂ : IsStabilizingCrossCARE A B R S Q P₂) :
    P₁ = P₂ :=
  eq_of_isStabilizingCARE hR ((isStabilizingCrossCARE_iff_isStabilizingCARE hR).mp h₁)
    ((isStabilizingCrossCARE_iff_isStabilizingCARE hR).mp h₂)

/-- **Existence and uniqueness of the positive-semidefinite stabilizing cross-term CARE solution
(factorized Schur-complement form)**: when `R.PosDef`, `Q - Sᵀ * R⁻¹ * S = Cᵀ * C`,
`IsContinuousStabilizable (A - B * R⁻¹ * S) B`, and `IsContinuousDetectable (A - B * R⁻¹ * S) C`. -/
theorem existsUnique_posSemidef_isStabilizingCrossCARE_factorized [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    {S : Matrix m n ℝ} {Q : Matrix n n ℝ} (hR : R.PosDef) (hQ : Q - Sᵀ * R⁻¹ * S = Cᵀ * C)
    (hstab : IsContinuousStabilizable (A - B * R⁻¹ * S) B)
    (hdet : IsContinuousDetectable (A - B * R⁻¹ * S) C) :
    ∃! P : Matrix n n ℝ, P.PosSemidef ∧ IsStabilizingCrossCARE A B R S Q P := by
  have hex := existsUnique_isStabilizingCARE_of_isContinuousStabilizable hR hstab hdet
  simpa only [← hQ, ← isStabilizingCrossCARE_iff_isStabilizingCARE hR.isHermitian.isSymm] using hex

/-- **Existence and uniqueness of the positive-semidefinite stabilizing cross-term CARE solution**:
when `R.PosDef`, `(Q - Sᵀ * R⁻¹ * S).PosSemidef`, `IsContinuousStabilizable (A - B * R⁻¹ * S) B`,
and `IsContinuousDetectable (A - B * R⁻¹ * S) (Q - Sᵀ * R⁻¹ * S)`. -/
theorem existsUnique_posSemidef_isStabilizingCrossCARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {S : Matrix m n ℝ} {Q : Matrix n n ℝ} (hR : R.PosDef)
    (hQ : (Q - Sᵀ * R⁻¹ * S).PosSemidef)
    (hstab : IsContinuousStabilizable (A - B * R⁻¹ * S) B)
    (hdet : IsContinuousDetectable (A - B * R⁻¹ * S) (Q - Sᵀ * R⁻¹ * S)) :
    ∃! P : Matrix n n ℝ, P.PosSemidef ∧ IsStabilizingCrossCARE A B R S Q P := by
  open scoped MatrixOrder in
  let QS : Matrix n n ℝ := Q - Sᵀ * R⁻¹ * S
  let C : Matrix n n ℝ := CFC.sqrt QS
  have hCsymm : C.IsSymm :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg QS)).isHermitian.isSymm
  have hCC : C * C = QS := by
    have h := hQ.sqrt_mul_transpose_sqrt
    dsimp only [C, QS] at hCsymm ⊢
    rwa [hCsymm.eq] at h
  have hCTC : Q - Sᵀ * R⁻¹ * S = Cᵀ * C := by
    rw [hCsymm.eq]
    exact hCC.symm
  obtain ⟨L₀, hL₀⟩ := isContinuousDetectable_iff.mp hdet
  have hdetC : IsContinuousDetectable (A - B * R⁻¹ * S) C := by
    rw [isContinuousDetectable_iff]
    refine ⟨L₀ * C, ?_⟩
    rw [Matrix.mul_assoc L₀ C C, hCC]
    exact hL₀
  exact existsUnique_posSemidef_isStabilizingCrossCARE_factorized hR hCTC hstab hdetC

end WithDecidableEqN

end WithDecidableEqM

end CrossCAREDefs

/-! ### 3. Ait Rami–Zhou Schur-Complement LMI and Semidefinite Programming Duality -/

section CrossCARELMI

variable {n m : Type*} [Fintype n]

/-- The **cross-term Riccati linear matrix inequality (LMI) block matrix**
`fromBlocks (P * A + Aᵀ * P + Q) (P * B + Sᵀ) (Bᵀ * P + S) R`. -/
def crossCARELMI (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ) (S : Matrix m n ℝ)
    (Q P : Matrix n n ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks (P * A + Aᵀ * P + Q) (P * B + Sᵀ) (Bᵀ * P + S) R

/-- Definitional formula for `Matrix.crossCARELMI`. -/
theorem crossCARELMI_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (S : Matrix m n ℝ) (Q P : Matrix n n ℝ) :
    crossCARELMI A B R S Q P = fromBlocks (P * A + Aᵀ * P + Q) (P * B + Sᵀ) (Bᵀ * P + S) R := rfl

/-- Entrywise evaluation of `Matrix.crossCARELMI`. -/
@[simp, grind =]
lemma crossCARELMI_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (S : Matrix m n ℝ) (Q P : Matrix n n ℝ) (i j : n ⊕ m) :
    crossCARELMI A B R S Q P i j =
      fromBlocks (P * A + Aᵀ * P + Q) (P * B + Sᵀ) (Bᵀ * P + S) R i j := rfl

/-- Symmetry of `Matrix.crossCARELMI` when `R`, `Q`, and `P` are symmetric. -/
theorem isSymm_crossCARELMI (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    (S : Matrix m n ℝ) {Q P : Matrix n n ℝ} (hR : R.IsSymm) (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (crossCARELMI A B R S Q P).IsSymm := by
  rw [crossCARELMI_def, IsSymm, fromBlocks_transpose, transpose_add, transpose_add, transpose_mul,
    transpose_mul, transpose_transpose, transpose_add, transpose_mul, transpose_transpose,
    transpose_add, transpose_mul, transpose_transpose, hP.eq, hQ.eq, hR.eq,
    add_comm (Aᵀ * P) (P * A)]

section WithDecidableEqM

variable [Fintype m] [DecidableEq m]

/-- **Semidefinite Schur-complement LMI equivalence for cross-term CARE**: when `P.IsSymm` and
`R.PosDef`, `(crossCARELMI A B R S Q P).PosSemidef` holds if and only if
`(crossCAREResidual A B R⁻¹ S Q P).PosSemidef`. -/
theorem posSemidef_crossCARELMI_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {S : Matrix m n ℝ} {Q P : Matrix n n ℝ} (hP : P.IsSymm) (hR : R.PosDef) :
    (crossCARELMI A B R S Q P).PosSemidef ↔ (crossCAREResidual A B R⁻¹ S Q P).PosSemidef := by
  have hoff : Bᵀ * P + S = (P * B + Sᵀ)ᵀ := by
    rw [transpose_add, transpose_mul, transpose_transpose, hP.eq]
  rw [crossCARELMI_def, hoff, posSemidef_fromBlocks₂₂_iff_of_posDef (P * B + Sᵀ) hR, ← hoff,
    ← crossCAREResidual_def]

/-- **Strict positive-definite Schur-complement LMI equivalence for cross-term CARE**: when
`P.IsSymm` and `R.PosDef`, `(crossCARELMI A B R S Q P).PosDef` holds if and only if
`(crossCAREResidual A B R⁻¹ S Q P).PosDef`. -/
theorem posDef_crossCARELMI_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    {S : Matrix m n ℝ} {Q P : Matrix n n ℝ} (hP : P.IsSymm) (hR : R.PosDef) :
    (crossCARELMI A B R S Q P).PosDef ↔ (crossCAREResidual A B R⁻¹ S Q P).PosDef := by
  let _ : Invertible R := hR.isUnit.invertible
  have hoff : Bᵀ * P + S = (P * B + Sᵀ)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_transpose, hP.eq]
  rw [crossCARELMI_def, hoff, posDef_fromBlocks₂₂_iff _ (P * B + Sᵀ) hR, ← hoff,
    ← crossCAREResidual_def]

/-- Every cross-term CARE solution `P` is feasible for the semidefinite LMI
`(crossCARELMI A B R S Q P).PosSemidef` when `R.PosDef`. -/
theorem posSemidef_crossCARELMI_of_isCrossCARE {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} {S : Matrix m n ℝ} {Q P : Matrix n n ℝ} (hR : R.PosDef)
    (hP : IsCrossCARE A B R S Q P) :
    (crossCARELMI A B R S Q P).PosSemidef := by
  obtain ⟨hPsymm, hres0⟩ := isCrossCARE_iff.mp hP
  rw [posSemidef_crossCARELMI_iff hPsymm hR, hres0]
  exact PosSemidef.zero

private lemma careResidual_add_eq (AS : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    (QS : Matrix n n ℝ) {X : Matrix n n ℝ} (Δ : Matrix n n ℝ) (hR : R.IsSymm) (hX : X.IsSymm) :
    careResidual AS B R⁻¹ QS (X + Δ) =
      careResidual (careClosedLoop AS B R X) B R⁻¹ (careResidual AS B R⁻¹ QS X) Δ := by
  have hRinv : R⁻¹.IsSymm := hR.inv
  rw [careResidual_def, careResidual_def, careResidual_def, careClosedLoop_def, careGain_def,
    transpose_sub, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, hX.eq,
    hRinv.eq]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  abel

section WithDecidableEqN

variable [DecidableEq n]

private lemma posSemidef_transpose_mul_mul_real {k l : Type*} [Fintype k]
    (M : Matrix k l ℝ) {U : Matrix k k ℝ} (hU : U.PosSemidef) : (Mᵀ * U * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hU.conjTranspose_mul_mul_same M

private lemma exists_pos_posDef_one_sub_smul {k : Type*} [Finite k] [DecidableEq k]
    {H : Matrix k k ℝ} (hH : H.IsSymm) :
    ∃ ε : ℝ, 0 < ε ∧ ((1 : Matrix k k ℝ) - ε • H).PosDef := by
  let _ := Fintype.ofFinite k
  let U₀ : Set (Matrix k k ℝ) :=
    {M : Matrix k k ℝ | ∀ x : k → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ M *ᵥ x)}
  have hopen : IsOpen ((fun ε : ℝ ↦ (1 : Matrix k k ℝ) - ε • H) ⁻¹' U₀) :=
    TauCeti.isOpen_setOfPred_re_dotProduct_pos.preimage (by fun_prop)
  have hmem0 : (0 : ℝ) ∈ (fun ε : ℝ ↦ (1 : Matrix k k ℝ) - ε • H) ⁻¹' U₀ := by
    intro x hx
    simpa [zero_smul, sub_zero] using (PosDef.one : (1 : Matrix k k ℝ).PosDef).re_dotProduct_pos hx
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
  have hhalf_mem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hpos_quad := hball hhalf_mem
  exact PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_one.sub (hH.smul (δ / 2))))
    fun x hx ↦ by simpa using hpos_quad x hx

/-- **Loewner maximality of the stabilizing cross-term CARE solution over the LMI cone**: if
`R.PosDef`, `P` is a stabilizing cross-term CARE solution, `X.IsSymm`, and
`(crossCARELMI A B R S Q X).PosSemidef`, then `(P - X).PosSemidef`. -/
theorem posSemidef_sub_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {S : Matrix m n ℝ}
    {Q P X : Matrix n n ℝ} (hR : R.PosDef) (hP : IsStabilizingCrossCARE A B R S Q P)
    (hX : X.IsSymm) (hlmi : (crossCARELMI A B R S Q X).PosSemidef) :
    (P - X).PosSemidef := by
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hRinv_symm : R⁻¹.IsSymm := hRsymm.inv
  set AS : Matrix n n ℝ := A - B * R⁻¹ * S
  set QS : Matrix n n ℝ := Q - Sᵀ * R⁻¹ * S
  obtain ⟨hP_care, hP_hurw⟩ :=
    isStabilizingCARE_iff.mp ((isStabilizingCrossCARE_iff_isStabilizingCARE hRsymm).mp hP)
  obtain ⟨hP_symm, hP_res⟩ := isContinuousARE_iff.mp hP_care
  have hX_res : (careResidual AS B R⁻¹ QS X).PosSemidef := by
    rw [← crossCAREResidual_eq_careResidual A B S Q X hRinv_symm]
    exact (posSemidef_crossCARELMI_iff hX hR).mp hlmi
  set Acl : Matrix n n ℝ := careClosedLoop AS B R P
  have hlyap_eq : -(Aclᵀ * (P - X) + (P - X) * Acl) =
      careResidual AS B R⁻¹ QS X + (Bᵀ * (P - X))ᵀ * R⁻¹ * (Bᵀ * (P - X)) := by
    have hAcl_tr : Aclᵀ = ASᵀ - P * (B * R⁻¹ * Bᵀ) := by
      dsimp only [Acl]
      rw [careClosedLoop_def, careGain_def, transpose_sub, transpose_mul, transpose_mul,
        transpose_mul, transpose_transpose, hP_symm.eq, hRinv_symm.eq]
      simp only [Matrix.mul_assoc]
    have hdiff_tr : (Bᵀ * (P - X))ᵀ = (P - X) * B := by
      rw [transpose_mul, transpose_transpose, (hP_symm.sub hX).eq]
    have h0 : careResidual AS B R⁻¹ QS P = 0 := hP_res
    rw [careResidual_def] at h0 ⊢
    rw [hAcl_tr, hdiff_tr]
    dsimp only [Acl]
    rw [careClosedLoop_def, careGain_def]
    calc -((ASᵀ - P * (B * R⁻¹ * Bᵀ)) * (P - X) + (P - X) * (AS - B * (R⁻¹ * Bᵀ * P)))
        = (ASᵀ * X + X * AS - X * B * R⁻¹ * Bᵀ * X + QS) -
            (ASᵀ * P + P * AS - P * B * R⁻¹ * Bᵀ * P + QS) +
            (P - X) * B * R⁻¹ * (Bᵀ * (P - X)) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, neg_add_rev, neg_sub, Matrix.mul_assoc]
          abel
      _ = (ASᵀ * X + X * AS - X * B * R⁻¹ * Bᵀ * X + QS) +
            (P - X) * B * R⁻¹ * (Bᵀ * (P - X)) := by rw [h0, sub_zero]
  refine hP_hurw.posSemidef_of_lyapunov_nonpos (hP_symm.sub hX) ?_
  rw [hlyap_eq]
  exact hX_res.add (posSemidef_transpose_mul_mul_real (Bᵀ * (P - X)) hR.inv.posSemidef)

/-- **Trace SDP maximization**: the stabilizing cross-term CARE solution `P` maximizes
`Matrix.trace` over all symmetric matrices `X` satisfying `(crossCARELMI A B R S Q X).PosSemidef`.
-/
theorem trace_le_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {S : Matrix m n ℝ}
    {Q P X : Matrix n n ℝ} (hR : R.PosDef) (hP : IsStabilizingCrossCARE A B R S Q P)
    (hX : X.IsSymm) (hlmi : (crossCARELMI A B R S Q X).PosSemidef) :
    X.trace ≤ P.trace := by
  have hpsd := posSemidef_sub_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI hR hP hX hlmi
  have htr := hpsd.trace_nonneg
  rwa [trace_sub, sub_nonneg] at htr

/-- **Strict uniqueness of the trace SDP maximizer**: for symmetric LMI-feasible `X`,
`X.trace = P.trace` holds if and only if `X = P`. -/
theorem trace_eq_iff_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {S : Matrix m n ℝ}
    {Q P X : Matrix n n ℝ} (hR : R.PosDef) (hP : IsStabilizingCrossCARE A B R S Q P)
    (hX : X.IsSymm) (hlmi : (crossCARELMI A B R S Q X).PosSemidef) :
    X.trace = P.trace ↔ X = P := by
  have hpsd := posSemidef_sub_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI hR hP hX hlmi
  refine ⟨fun htr ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hzero : (P - X).trace = 0 := by rw [trace_sub, htr, sub_self]
  exact (sub_eq_zero.mp (hpsd.trace_eq_zero_iff.mp hzero)).symm

/-- **Ait Rami–Zhou strict LMI solvability equivalence**: when `R.PosDef` and
`(A - B * R⁻¹ * S, B)` is continuously stabilizable, a stabilizing cross-term CARE solution `P`
exists if and only if there exists a symmetric matrix `X` such that
`(crossCARELMI A B R S Q X).PosDef`. -/
theorem exists_isStabilizingCrossCARE_iff_exists_posDef_crossCARELMI
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ} {S : Matrix m n ℝ}
    {Q : Matrix n n ℝ} (hR : R.PosDef)
    (hstab : IsContinuousStabilizable (A - B * R⁻¹ * S) B) :
    (∃ P : Matrix n n ℝ, IsStabilizingCrossCARE A B R S Q P) ↔
      ∃ X : Matrix n n ℝ, X.IsSymm ∧ (crossCARELMI A B R S Q X).PosDef := by
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hRinv_symm : R⁻¹.IsSymm := hRsymm.inv
  set AS : Matrix n n ℝ := A - B * R⁻¹ * S
  set QS : Matrix n n ℝ := Q - Sᵀ * R⁻¹ * S
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨hP_care, hP_hurw⟩ :=
      isStabilizingCARE_iff.mp ((isStabilizingCrossCARE_iff_isStabilizingCARE hRsymm).mp hP)
    obtain ⟨hP_symm, hP_res⟩ := isContinuousARE_iff.mp hP_care
    set Acl : Matrix n n ℝ := careClosedLoop AS B R P
    set G : Matrix n n ℝ := infiniteControllabilityGramian Aclᵀ (1 : Matrix n n ℝ)
    have hG_symm : G.IsSymm := isSymm_infiniteControllabilityGramian Aclᵀ 1
    have hG_lyap : Aclᵀ * G + G * Acl = -(1 : Matrix n n ℝ) := by
      simpa [G, transpose_transpose, transpose_one, Matrix.mul_one] using
        hP_hurw.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix n n ℝ)
    set W : Matrix n n ℝ := B * R⁻¹ * Bᵀ
    have hW_symm : W.IsSymm := by
      dsimp only [W]
      rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hRinv_symm.eq,
        Matrix.mul_assoc]
    have hGWG_symm : (G * W * G).IsSymm := by
      calc (G * W * G)ᵀ = Gᵀ * (G * W)ᵀ := transpose_mul (G * W) G
        _ = Gᵀ * (Wᵀ * Gᵀ) := by rw [transpose_mul G W]
        _ = G * W * G := by
          rw [hG_symm.eq, hW_symm.eq]
          dsimp only [W]
          simp only [Matrix.mul_assoc]
    obtain ⟨ε, hε_pos, hpos_sub⟩ := exists_pos_posDef_one_sub_smul hGWG_symm
    let X : Matrix n n ℝ := P - ε • G
    have hX_symm : X.IsSymm := hP_symm.sub (hG_symm.smul ε)
    refine ⟨X, hX_symm, (posDef_crossCARELMI_iff hX_symm hR).mpr ?_⟩
    rw [crossCAREResidual_eq_careResidual A B S Q X hRinv_symm]
    have hX_eq : X = P + (-(ε • G)) := sub_eq_add_neg P (ε • G)
    have hres_shift : careResidual AS B R⁻¹ QS X = ε • ((1 : Matrix n n ℝ) - ε • (G * W * G)) := by
      rw [hX_eq, careResidual_add_eq AS B QS (-(ε • G)) hRsymm hP_symm, hP_res, careResidual_def]
      have hlin : Aclᵀ * -(ε • G) + -(ε • G) * Acl = ε • (1 : Matrix n n ℝ) := by
        rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, ← neg_add,
          ← smul_add, hG_lyap, smul_neg, neg_neg]
      have hquad : -(ε • G) * B * R⁻¹ * Bᵀ * -(ε • G) = (ε * ε) • (G * W * G) := by
        rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        dsimp only [W]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      rw [hlin, hquad, add_zero, smul_sub, smul_smul]
    rw [hres_shift]
    exact hpos_sub.smul hε_pos
  · rintro ⟨X, hX_symm, hlmi⟩
    set QX : Matrix n n ℝ := careResidual AS B R⁻¹ QS X
    set AX : Matrix n n ℝ := careClosedLoop AS B R X
    have hQX_pos : QX.PosDef := by
      dsimp only [QX]
      rw [← crossCAREResidual_eq_careResidual A B S Q X hRinv_symm]
      exact (posDef_crossCARELMI_iff hX_symm hR).mp hlmi
    open scoped MatrixOrder in
    let CX : Matrix n n ℝ := CFC.sqrt QX
    have hCX_symm : CX.IsSymm :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg QX)).isHermitian.isSymm
    have hCX_sq : CXᵀ * CX = QX := by
      rw [hCX_symm.eq]
      have h : CX * CXᵀ = QX := hQX_pos.posSemidef.sqrt_mul_transpose_sqrt
      rwa [hCX_symm.eq] at h
    have hstab_AX : IsContinuousStabilizable AX B := by
      obtain ⟨K₀, hK₀⟩ := isContinuousStabilizable_iff.mp hstab
      rw [isContinuousStabilizable_iff]
      refine ⟨K₀ + careGain B R X, ?_⟩
      have heq : AX + B * (K₀ + careGain B R X) = AS + B * K₀ := by
        dsimp only [AX]
        rw [careClosedLoop_def, Matrix.mul_add]
        abel
      rwa [heq]
    have hobs_AX : IsObservable AX CX := by
      rw [isObservable_iff_forall_eq_zero]
      intro v hv
      have hv0 : CX *ᵥ v = 0 := by simpa [pow_zero, Matrix.mul_one] using hv 0
      have hQXv : QX *ᵥ v = 0 := by
        rw [← hCX_sq, ← mulVec_mulVec, hv0, mulVec_zero]
      exact hQX_pos.mulVec_injective (by simpa only [mulVec_zero] using hQXv)
    obtain ⟨Δ, ⟨hΔ_psd, hΔ_stab⟩, -⟩ :=
      existsUnique_isStabilizingCARE_of_isContinuousStabilizable hR hstab_AX
        hobs_AX.isContinuousDetectable
    obtain ⟨hΔ_care, hΔ_hurw⟩ := isStabilizingCARE_iff.mp hΔ_stab
    obtain ⟨hΔ_symm, hΔ_res⟩ := isContinuousARE_iff.mp hΔ_care
    refine ⟨X + Δ, (isStabilizingCrossCARE_iff_isStabilizingCARE hRsymm).mpr ?_⟩
    rw [isStabilizingCARE_iff, isContinuousARE_iff]
    refine ⟨⟨hX_symm.add hΔ_symm, ?_⟩, ?_⟩
    · rw [careResidual_add_eq AS B QS Δ hRsymm hX_symm]
      change careResidual AX B R⁻¹ QX Δ = 0
      rwa [← hCX_sq]
    · have hcl_eq : careClosedLoop AS B R (X + Δ) = careClosedLoop AX B R Δ := by
        dsimp only [AX]
        rw [careClosedLoop_def, careClosedLoop_def, careClosedLoop_def, careGain_def, careGain_def,
          careGain_def]
        simp only [Matrix.mul_add, Matrix.mul_assoc]
        abel
      rwa [hcl_eq]

end WithDecidableEqN

end WithDecidableEqM

end CrossCARELMI

/-! ### 4. Concrete `Fin 2` Positive and Sharpness Witnesses -/

section FinTwoWitnesses

/-- **Coupled `Fin 2` cross-term CARE and strict SDP trace-gap witness**: for
`A = [[1, 2], [-1, 1]]`, `B = R = I₂`, `S = [[1, 1], [0, 1]] ≠ 0`, and `Q = [[2, 1], [1, 3]]`,
`P = I₂` is the unique stabilizing cross-term CARE solution with
`(crossCARELMI A B R S Q P).PosSemidef`, while `X = (1 / 2) • I₂ ≠ P` satisfies
`(crossCARELMI A B R S Q X).PosDef`, `(P - X).PosSemidef`, and `X.trace < P.trace`. -/
theorem crossCARE_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![-1, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 3]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    S ≠ 0 ∧
      IsStabilizingCrossCARE A B R S Q P ∧
      (∃! P' : Matrix (Fin 2) (Fin 2) ℝ, IsStabilizingCrossCARE A B R S Q P') ∧
      (crossCARELMI A B R S Q P).PosSemidef ∧
      X ≠ P ∧
      (crossCARELMI A B R S Q X).PosDef ∧
      (P - X).PosSemidef ∧
      X.trace < P.trace := by
  intro A B R S Q P X
  have hS_ne : S ≠ 0 := by
    intro h0
    have h01 : S 0 1 = 0 := by simp [h0]
    norm_num [S] at h01
  have hR_pos : R.PosDef := PosDef.one
  have hP_res : crossCAREResidual A B R⁻¹ S Q P = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, R, S, Q, P, Matrix.mul_apply, Function.swap, vecHead, vecTail,
        Fin.sum_univ_two] <;> norm_num
  have hP_cross : IsCrossCARE A B R S Q P := ⟨isSymm_one, hP_res⟩
  have hAcl_lyap : -((crossCAREClosedLoop A B R S P)ᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : Matrix (Fin 2) (Fin 2) ℝ) * crossCAREClosedLoop A B R S P) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, R, S, P, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAcl_hurw : (crossCAREClosedLoop A B R S P).IsHurwitzStable :=
    isHurwitzStable_of_posDef_lyapunov PosDef.one
      (hAcl_lyap ▸ (PosDef.one.smul (by norm_num : (0 : ℝ) < 2)))
  have hP_stab : IsStabilizingCrossCARE A B R S Q P := ⟨hP_cross, hAcl_hurw⟩
  have huniq : ∃! P' : Matrix (Fin 2) (Fin 2) ℝ, IsStabilizingCrossCARE A B R S Q P' :=
    ⟨P, hP_stab, fun P' hP' ↦ eq_of_isStabilizingCrossCARE isSymm_one hP' hP_stab⟩
  have hP_lmi : (crossCARELMI A B R S Q P).PosSemidef :=
    posSemidef_crossCARELMI_of_isCrossCARE hR_pos hP_cross
  have hX_ne : X ≠ P := by
    intro hXP
    have h00 : X 0 0 = P 0 0 := congrFun (congrFun hXP 0) 0
    norm_num [X, P] at h00
  have hX_symm : X.IsSymm := isSymm_one.smul (1 / 2 : ℝ)
  have hX_res : crossCAREResidual A B R⁻¹ S Q X =
      (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, R, S, Q, X, Matrix.mul_apply, Function.swap, vecHead, vecTail,
        Fin.sum_univ_two] <;> norm_num
  have hX_lmi : (crossCARELMI A B R S Q X).PosDef :=
    (posDef_crossCARELMI_iff hX_symm hR_pos).mpr
      (hX_res ▸ (PosDef.one.smul (by norm_num : (0 : ℝ) < 3 / 4)))
  have hsub_psd : (P - X).PosSemidef :=
    posSemidef_sub_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI hR_pos hP_stab hX_symm
      hX_lmi.posSemidef
  have htr_lt : X.trace < P.trace :=
    lt_of_le_of_ne
      (trace_le_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI hR_pos hP_stab hX_symm
        hX_lmi.posSemidef)
      (fun htr ↦ hX_ne ((trace_eq_iff_of_isStabilizingCrossCARE_of_posSemidef_crossCARELMI hR_pos
        hP_stab hX_symm hX_lmi.posSemidef).mp htr))
  exact ⟨hS_ne, hP_stab, huniq, hP_lmi, hX_ne, hX_lmi, hsub_psd, htr_lt⟩

/-- **Sharpness witness on `Fin 2` for `IsContinuousStabilizable` in strict LMI solvability**: for
`A = 0`, `B = 0`, `R = 1`, `S = 0`, and `Q = 1`, `X = 0` satisfies
`(crossCARELMI 0 0 1 0 1 0).PosDef`, yet `¬ IsContinuousStabilizable (0 - 0 * 1⁻¹ * 0) 0` and no
matrix `P : Matrix (Fin 2) (Fin 2) ℝ` satisfies `IsCrossCARE 0 0 1 0 1 P`. -/
theorem crossCARELMI_stabilizable_sharpness_fin_two_witness :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    ¬ IsContinuousStabilizable (Z - Z * I2⁻¹ * Z) Z ∧
      (crossCARELMI Z Z I2 Z I2 Z).PosDef ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsCrossCARE Z Z I2 Z I2 P := by
  intro Z I2
  have hnstab : ¬ IsContinuousStabilizable (Z - Z * I2⁻¹ * Z) Z := by
    rw [isContinuousStabilizable_iff]
    rintro ⟨K, hK⟩
    have hz : Z - Z * I2⁻¹ * Z + Z * K = 0 := by simp [Z]
    rw [hz] at hK
    let e₀ : Fin 2 → ℂ := Pi.single 0 1
    have he₀_ne : e₀ ≠ 0 :=
      fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa [e₀] using congrFun h0 (0 : Fin 2))
    have heig : ((0 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) *ᵥ e₀ = (0 : ℂ) • e₀ := by
      ext i; simp
    have hre := (isHurwitzStable_iff_forall_eigenvector _).mp hK 0 e₀ he₀_ne heig
    norm_num at hre
  have hlmi_pos : (crossCARELMI Z Z I2 Z I2 Z).PosDef := by
    rw [posDef_crossCARELMI_iff isSymm_zero PosDef.one]
    have hres : crossCAREResidual Z Z I2⁻¹ Z I2 Z = I2 := by simp [Z, I2, crossCAREResidual_def]
    rw [hres]
    exact PosDef.one
  have hno_care : ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsCrossCARE Z Z I2 Z I2 P := by
    rintro ⟨P, hP⟩
    have hres0 := (isCrossCARE_iff.mp hP).2
    have h00 : crossCAREResidual Z Z I2⁻¹ Z I2 P 0 0 = 0 := by rw [hres0]; rfl
    simp [Z, I2] at h00
  exact ⟨hnstab, hlmi_pos, hno_care⟩

end FinTwoWitnesses

end Matrix
