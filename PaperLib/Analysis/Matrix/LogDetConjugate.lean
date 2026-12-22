/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.LogDet
public import PaperLib.Optimization.Conic.SymmFrobenius
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Optimization.Conic.SymmetricBarrier
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Legendre–Fenchel Conjugate of the Log-Determinant Barrier

This module defines the extended-real Legendre–Fenchel conjugate `Matrix.negLogDetConjugateEReal`
of the negative log-determinant barrier `Matrix.negLogDetEReal` on real matrices, establishes its
extended-real API and sublevel-set characterization, proves the sharp Fenchel–Young inequalities and
exact inverse equality condition, evaluates the Legendre–Fenchel conjugate on the symmetric
Frobenius space `Matrix.SymmFrobenius n`, and records concrete two-dimensional witnesses.

## Main declarations

- **Extended-real conjugate barrier**: `Matrix.negLogDetConjugateEReal`,
  `Matrix.negLogDetConjugateEReal_def`, `Matrix.negLogDetConjugateEReal_of_neg_posDef`,
  `Matrix.negLogDetConjugateEReal_of_not_neg_posDef`, `Matrix.negLogDetConjugateEReal_ne_bot`,
  `Matrix.negLogDetConjugateEReal_lt_top_iff`, `Matrix.negLogDetConjugateEReal_eq_top_iff`,
  `Matrix.negLogDetConjugateEReal_neg_one`, `Matrix.negLogDetConjugateEReal_le_coe_iff`.
- **Fenchel–Young duality & Legendre–Fenchel transform**:
  `Matrix.trace_mul_le_neg_log_det_add_conjugate`,
  `Matrix.trace_mul_eq_neg_log_det_add_conjugate_iff`,
  `Matrix.coe_trace_mul_le_negLogDetEReal_add_conjugate`,
  `Matrix.fenchelConjugate_negLogDetEReal_eq`.
- **Concrete two-dimensional witnesses**: `Matrix.negLogDetConjugateEReal_neg_one_finTwo`,
  `Matrix.negLogDetConjugateEReal_zero_finTwo`,
  `Matrix.not_trace_mul_le_neg_log_det_add_conjugate_finTwo`.

## References

* Naoki Marumo, Takeru Matsuda, Yuto Miyatake, *Modelling the discretization error of initial
  value problems using the Wishart distribution*, arXiv:2306.04084 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Matrix

section LogDetConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Extended-real Legendre–Fenchel conjugate of `negLogDetEReal`:
`(-Real.log (-X).det - Fintype.card n : ℝ)` when `(-X).PosDef`, and `⊤` (`+∞`) otherwise. -/
noncomputable def negLogDetConjugateEReal (X : Matrix n n ℝ) : EReal := by
  classical
  exact if (-X).PosDef then ((-Real.log (-X).det - (Fintype.card n : ℝ) : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `negLogDetConjugateEReal` using any `Decidable` instance on
`(-X).PosDef`. -/
lemma negLogDetConjugateEReal_def (X : Matrix n n ℝ) [Decidable (-X).PosDef] :
    negLogDetConjugateEReal X =
      if (-X).PosDef then ((-Real.log (-X).det - (Fintype.card n : ℝ) : ℝ) : EReal) else ⊤ := by
  dsimp [negLogDetConjugateEReal]; congr!

@[simp, grind =]
lemma negLogDetConjugateEReal_of_neg_posDef {X : Matrix n n ℝ} (hX : (-X).PosDef) :
    negLogDetConjugateEReal X =
      ((-Real.log (-X).det - (Fintype.card n : ℝ) : ℝ) : EReal) := by
  classical simp [negLogDetConjugateEReal, hX]

@[simp, grind =]
lemma negLogDetConjugateEReal_of_not_neg_posDef {X : Matrix n n ℝ} (hX : ¬ (-X).PosDef) :
    negLogDetConjugateEReal X = ⊤ := by
  classical simp [negLogDetConjugateEReal, hX]

@[simp]
lemma negLogDetConjugateEReal_ne_bot (X : Matrix n n ℝ) :
    negLogDetConjugateEReal X ≠ ⊥ := by
  by_cases hX : (-X).PosDef
  · rw [negLogDetConjugateEReal_of_neg_posDef hX]; exact EReal.coe_ne_bot _
  · rw [negLogDetConjugateEReal_of_not_neg_posDef hX]; exact top_ne_bot

lemma negLogDetConjugateEReal_lt_top_iff (X : Matrix n n ℝ) :
    negLogDetConjugateEReal X < ⊤ ↔ (-X).PosDef := by
  by_cases hX : (-X).PosDef
  · rw [negLogDetConjugateEReal_of_neg_posDef hX]
    exact ⟨fun _ ↦ hX, fun _ ↦ EReal.coe_lt_top _⟩
  · simp [hX]

lemma negLogDetConjugateEReal_eq_top_iff (X : Matrix n n ℝ) :
    negLogDetConjugateEReal X = ⊤ ↔ ¬ (-X).PosDef := by
  by_cases hX : (-X).PosDef
  · rw [negLogDetConjugateEReal_of_neg_posDef hX]
    exact ⟨fun h ↦ absurd h (EReal.coe_ne_top _), fun h ↦ absurd hX h⟩
  · simp [hX]

@[simp]
lemma negLogDetConjugateEReal_neg_one :
    negLogDetConjugateEReal (-1 : Matrix n n ℝ) = ((-(Fintype.card n : ℝ) : ℝ) : EReal) := by
  have h1 : (-(-1 : Matrix n n ℝ)).PosDef := by
    simpa using (PosDef.one : (1 : Matrix n n ℝ).PosDef)
  rw [negLogDetConjugateEReal_of_neg_posDef h1]
  simp

/-- Characterization of real sublevel sets of `negLogDetConjugateEReal`:
`negLogDetConjugateEReal X ≤ r ↔ (-X).PosSemidef ∧ Real.exp (-(r + Fintype.card n)) ≤ (-X).det`. -/
theorem negLogDetConjugateEReal_le_coe_iff (X : Matrix n n ℝ) (r : ℝ) :
    negLogDetConjugateEReal X ≤ (r : EReal) ↔
      (-X).PosSemidef ∧ Real.exp (-(r + Fintype.card n)) ≤ (-X).det := by
  constructor
  · intro h
    have hX : (-X).PosDef :=
      (negLogDetConjugateEReal_lt_top_iff X).mp (lt_of_le_of_lt h (EReal.coe_lt_top r))
    rw [negLogDetConjugateEReal_of_neg_posDef hX, EReal.coe_le_coe_iff] at h
    refine ⟨hX.posSemidef, ?_⟩
    simpa only [Real.exp_log hX.det_pos] using
      Real.exp_le_exp.mpr (by linarith : -(r + Fintype.card n) ≤ Real.log (-X).det)
  · rintro ⟨hpsd, hexp⟩
    have hX : (-X).PosDef :=
      hpsd.posDef_iff_det_ne_zero.mpr (lt_of_lt_of_le (Real.exp_pos _) hexp).ne'
    rw [negLogDetConjugateEReal_of_neg_posDef hX, EReal.coe_le_coe_iff]
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    linarith

/-- **Fenchel–Young inequality** for the log-determinant barrier on positive-definite matrices:
for `Z.PosDef` and `(-X).PosDef`,
`(Z * X).trace ≤ -Real.log Z.det + (-Real.log (-X).det - Fintype.card n)`. -/
theorem trace_mul_le_neg_log_det_add_conjugate {Z X : Matrix n n ℝ}
    (hZ : Z.PosDef) (hX : (-X).PosDef) :
    (Z * X).trace ≤ -Real.log Z.det + (-Real.log (-X).det - Fintype.card n) := by
  have h := sdpDualLogBarrier_le_trace_add_sdpLogBarrier (ν := 1) hZ hX zero_lt_one
  have hsym : (-X)ᵀ = -X := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hX.isHermitian.eq
  have htr : ((-X)ᵀ * Z).trace = -(Z * X).trace := by
    rw [hsym, neg_mul, trace_neg, trace_mul_comm]
  rw [sdpDualLogBarrier_def, sdpLogBarrier_def, htr] at h
  simp only [mul_one, Real.log_one, neg_mul, one_mul] at h
  linarith

/-- **Fenchel–Young equality characterization** for the log-determinant barrier: for `Z.PosDef`
and `(-X).PosDef`,
`(Z * X).trace = -Real.log Z.det + (-Real.log (-X).det - Fintype.card n) ↔ Z = (-X)⁻¹`. -/
theorem trace_mul_eq_neg_log_det_add_conjugate_iff {Z X : Matrix n n ℝ}
    (hZ : Z.PosDef) (hX : (-X).PosDef) :
    (Z * X).trace = -Real.log Z.det + (-Real.log (-X).det - Fintype.card n) ↔ Z = (-X)⁻¹ := by
  have hiff := log_det_eq_add_trace_mul_sub_iff hX.inv hZ
  have hdet : Real.log (-X)⁻¹.det = -Real.log (-X).det := by
    rw [det_nonsing_inv, Ring.inverse_eq_inv', Real.log_inv]
  have hinv : ((-X)⁻¹)⁻¹ = -X := by
    have hinvX : Invertible (-X) := hX.isUnit.invertible
    exact inv_inv_of_invertible (-X)
  have htr : (((-X)⁻¹)⁻¹ * (Z - (-X)⁻¹)).trace = -(Z * X).trace - Fintype.card n := by
    rw [hinv, mul_sub, mul_nonsing_inv (-X) (isUnit_iff_ne_zero.mpr hX.det_pos.ne'),
      neg_mul, trace_sub, trace_neg, trace_one, trace_mul_comm X Z]
  rw [hdet, htr] at hiff
  constructor <;> intro h
  · exact (hiff.mp (by linarith)).symm
  · have heq := hiff.mpr h.symm
    linarith

/-- **Global extended-real Fenchel–Young inequality** for `negLogDetEReal` and
`negLogDetConjugateEReal`: for all `Z X : Matrix n n ℝ`,
`((Z * X).trace : EReal) ≤ negLogDetEReal Z + negLogDetConjugateEReal X`. -/
theorem coe_trace_mul_le_negLogDetEReal_add_conjugate (Z X : Matrix n n ℝ) :
    ((Z * X).trace : EReal) ≤ negLogDetEReal Z + negLogDetConjugateEReal X := by
  by_cases hZ : Z.PosDef
  · by_cases hX : (-X).PosDef
    · rw [negLogDetEReal_of_posDef hZ, negLogDetConjugateEReal_of_neg_posDef hX,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact trace_mul_le_neg_log_det_add_conjugate hZ hX
    · rw [negLogDetConjugateEReal_of_not_neg_posDef hX,
        EReal.add_top_of_ne_bot (negLogDetEReal_ne_bot Z)]
      exact le_top
  · rw [negLogDetEReal_of_not_posDef hZ,
      EReal.top_add_of_ne_bot (negLogDetConjugateEReal_ne_bot X)]
    exact le_top

private lemma det_one_add_smul_vecMulVec (u v : n → ℝ) (t : ℝ) :
    (1 + t • vecMulVec u v).det = 1 + t * (v ⬝ᵥ u) := by
  let U : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
    fromBlocks (1 : Matrix n n ℝ) (-(t • replicateCol Unit u)) 0 (1 : Matrix Unit Unit ℝ)
  let B : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
    fromBlocks (1 : Matrix n n ℝ) (t • replicateCol Unit u) (-replicateRow Unit v)
      (1 : Matrix Unit Unit ℝ)
  have hU_det : U.det = 1 := by
    simp [U]
  have hUB : U * B =
      fromBlocks (1 + t • vecMulVec u v) 0 (-replicateRow Unit v) (1 : Matrix Unit Unit ℝ) := by
    rw [fromBlocks_multiply]
    congr 1
    · rw [Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.smul_mul,
        vecMulVec_eq Unit]
    · simp
    · simp
    · simp
  have hBU : B * U =
      fromBlocks (1 : Matrix n n ℝ) 0 (-replicateRow Unit v)
        (1 + t • (replicateRow Unit v * replicateCol Unit u)) := by
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · simp
    · simp
    · rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_smul, Matrix.one_mul, add_comm]
  have h1 : B.det = (1 + t • vecMulVec u v).det := by
    calc B.det = U.det * B.det := by rw [hU_det, one_mul]
      _ = (U * B).det := (det_mul U B).symm
      _ = (1 + t • vecMulVec u v).det := by rw [hUB, det_fromBlocks_zero₁₂, det_one, mul_one]
  have h2 : B.det = 1 + t * (v ⬝ᵥ u) := by
    calc B.det = B.det * U.det := by rw [hU_det, mul_one]
      _ = (B * U).det := (det_mul B U).symm
      _ = (1 + t • (replicateRow Unit v * replicateCol Unit u)).det := by
          rw [hBU, det_fromBlocks_zero₁₂, det_one, one_mul]
      _ = 1 + t * (v ⬝ᵥ u) := by
          rw [det_unique]
          simp [Matrix.mul_apply, dotProduct]
  exact h1.symm.trans h2

omit [DecidableEq n] in
private lemma exists_neg_dotProduct_mulVec_nonneg_of_not_posDef {A : Matrix n n ℝ}
    (hAsym : A.IsSymm) (hnpd : ¬ (-A).PosDef) :
    ∃ v : n → ℝ, v ⬝ᵥ v = 1 ∧ 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  have hAherm : (-A).IsHermitian := isHermitian_iff_isSymm.mpr hAsym.neg
  rw [posDef_iff_dotProduct_mulVec] at hnpd
  push Not at hnpd
  obtain ⟨w, hw0, hwle⟩ := hnpd hAherm
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using dotProduct_star_self_pos_iff.mpr hw0
  have hwAw : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
    have hwle' : w ⬝ᵥ ((-A) *ᵥ w) ≤ 0 := by simpa only [star_trivial] using hwle
    rw [neg_mulVec, dotProduct_neg, neg_nonpos] at hwle'
    exact hwle'
  let r : ℝ := Real.sqrt (w ⬝ᵥ w)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
  have hr_sq : r ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hw_pos.le
  refine ⟨r⁻¹ • w, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr_sq]
    field_simp
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    positivity

/-- **Exact Legendre–Fenchel conjugate** of `negLogDetEReal` on `Matrix.SymmFrobenius n`:
for every symmetric matrix `X : Matrix.SymmFrobenius n`, the Fenchel conjugate of
`Z ↦ negLogDetEReal Z.toMatrix` with respect to `innerₗ (Matrix.SymmFrobenius n)` equals
`negLogDetConjugateEReal X.toMatrix`. -/
theorem fenchelConjugate_negLogDetEReal_eq (X : SymmFrobenius n) :
    TauCeti.fenchelConjugate (innerₗ (SymmFrobenius n))
        (fun Z ↦ negLogDetEReal Z.toMatrix) X =
      negLogDetConjugateEReal X.toMatrix := by
  refine le_antisymm (TauCeti.fenchelConjugate_le _ fun Z ↦ ?_) ?_
  · rw [innerₗ_apply_apply, SymmFrobenius.inner_eq_trace_mul]
    exact EReal.sub_le_of_le_add'
      (coe_trace_mul_le_negLogDetEReal_add_conjugate Z.toMatrix X.toMatrix)
  · by_cases hX : (-X.toMatrix).PosDef
    · have hZ₀_sym : (-X.toMatrix)⁻¹.IsSymm := isHermitian_iff_isSymm.mp hX.inv.isHermitian
      let Z₀ : SymmFrobenius n := SymmFrobenius.ofIsSymm (-X.toMatrix)⁻¹ hZ₀_sym
      have hZ₀_pd : Z₀.toMatrix.PosDef :=
        SymmFrobenius.toMatrix_ofIsSymm (-X.toMatrix)⁻¹ hZ₀_sym ▸ hX.inv
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (SymmFrobenius n))
        (fun Z ↦ negLogDetEReal Z.toMatrix) Z₀ X
      have htr : (Z₀.toMatrix * X.toMatrix).trace =
          -Real.log Z₀.toMatrix.det + (-Real.log (-X.toMatrix).det - Fintype.card n) :=
        (trace_mul_eq_neg_log_det_add_conjugate_iff hZ₀_pd hX).mpr
          (SymmFrobenius.toMatrix_ofIsSymm _ _)
      rw [innerₗ_apply_apply, SymmFrobenius.inner_eq_trace_mul, negLogDetEReal_of_posDef hZ₀_pd,
        ← EReal.coe_sub] at hle
      rw [negLogDetConjugateEReal_of_neg_posDef hX]
      refine le_trans (le_of_eq ?_) hle
      congr 1
      linarith
    · rw [negLogDetConjugateEReal_of_not_neg_posDef hX, ← EReal.ge_of_forall_gt_iff_ge]
      intro M _
      obtain ⟨v, hvv, hvXv⟩ :=
        exists_neg_dotProduct_mulVec_nonneg_of_not_posDef X.isSymm_toMatrix hX
      let t : ℝ := Real.exp (max 0 (M - X.toMatrix.trace))
      have ht : 0 < t := Real.exp_pos _
      have hZ_sym : (1 + t • vecMulVec v v).IsSymm := by
        refine isSymm_one.add (IsSymm.smul ?_ t)
        ext i j; simp [vecMulVec_apply, mul_comm]
      let Z : SymmFrobenius n := SymmFrobenius.ofIsSymm (1 + t • vecMulVec v v) hZ_sym
      have hZ_pd : Z.toMatrix.PosDef := by
        rw [SymmFrobenius.toMatrix_ofIsSymm]
        have hvv_psd : (vecMulVec v v).PosSemidef := by
          simpa only [star_trivial] using posSemidef_vecMulVec_self_star v
        exact PosDef.one.add_posSemidef (hvv_psd.smul ht.le)
      have hZ_det : Z.toMatrix.det = 1 + t := by
        rw [SymmFrobenius.toMatrix_ofIsSymm, det_one_add_smul_vecMulVec, hvv, mul_one]
      have hZ_tr : (Z.toMatrix * X.toMatrix).trace =
          X.toMatrix.trace + t * (v ⬝ᵥ (X.toMatrix *ᵥ v)) := by
        rw [SymmFrobenius.toMatrix_ofIsSymm, add_mul, one_mul, smul_mul_assoc, trace_add,
          trace_smul, smul_eq_mul, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ (SymmFrobenius n))
        (fun W ↦ negLogDetEReal W.toMatrix) Z X
      rw [innerₗ_apply_apply, SymmFrobenius.inner_eq_trace_mul, negLogDetEReal_of_posDef hZ_pd,
        hZ_det, hZ_tr, ← EReal.coe_sub] at hle
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hle
      have hlog : max 0 (M - X.toMatrix.trace) ≤ Real.log (1 + t) := by
        calc max 0 (M - X.toMatrix.trace)
            = Real.log t := (Real.log_exp _).symm
          _ ≤ Real.log (1 + t) := Real.log_le_log ht (by linarith)
      have hmax : M - X.toMatrix.trace ≤ max 0 (M - X.toMatrix.trace) := le_max_right _ _
      have htv : 0 ≤ t * (v ⬝ᵥ (X.toMatrix *ᵥ v)) := mul_nonneg ht.le hvXv
      linarith

end LogDetConjugate

/-! ### Concrete Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section LogDetConjugateWitnesses

/-- Negative-definite `Fin 2` witness: `-(-1) = 1` is positive definite with
`negLogDetConjugateEReal (-1) = -2`. -/
theorem negLogDetConjugateEReal_neg_one_finTwo :
    (-(-1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      negLogDetConjugateEReal (-1 : Matrix (Fin 2) (Fin 2) ℝ) = (-2 : EReal) := by
  refine ⟨by simpa using (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef), ?_⟩
  rw [negLogDetConjugateEReal_neg_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, EReal.coe_neg]
  rfl

/-- Boundary `Fin 2` witness: `0` is positive semidefinite, not positive definite, with
conjugate value `negLogDetConjugateEReal 0 = ⊤`. -/
theorem negLogDetConjugateEReal_zero_finTwo :
    (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      ¬ (0 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      negLogDetConjugateEReal (0 : Matrix (Fin 2) (Fin 2) ℝ) = ⊤ := by
  have hnpd : ¬ (-(0 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := fun h ↦ by
    have hpos := h.dotProduct_mulVec_pos (x := (1 : Fin 2 → ℝ)) (by simp)
    simp at hpos
  exact ⟨PosSemidef.zero, by simpa using hnpd, negLogDetConjugateEReal_of_not_neg_posDef hnpd⟩

/-- Sharpness witness for `(-X).PosDef` in `trace_mul_le_neg_log_det_add_conjugate`: at `Z = 1`
(`PosDef`) and `X = 0` (`(-X).PosSemidef`), `(1 * 0).trace = 0` exceeds totalized
`-Real.log 1.det + (-Real.log (-0).det - Fintype.card (Fin 2)) = -2`. -/
theorem not_trace_mul_le_neg_log_det_add_conjugate_finTwo :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      (-(0 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
      ¬ (((1 : Matrix (Fin 2) (Fin 2) ℝ) * 0).trace ≤
          -Real.log (1 : Matrix (Fin 2) (Fin 2) ℝ).det +
            (-Real.log (-(0 : Matrix (Fin 2) (Fin 2) ℝ)).det - Fintype.card (Fin 2))) :=
  ⟨PosDef.one, by simpa using (PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef),
    by norm_num [trace_one]⟩

end LogDetConjugateWitnesses

end Matrix
