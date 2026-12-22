module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Switched Linear-Quadratic Regulation, Bellman LMIs, and Rescaling

This module develops the matrix-analytic and linear-matrix-inequality (LMI) foundations for
discrete-time switched linear-quadratic regulation (LQR):

1. **Switched LQR feedback steps and Bellman residuals**: `Matrix.lqrFeedbackStep`,
   `Matrix.lqrBellmanResidual`, exact symmetry and pointwise quadratic-form equivalence
   `Matrix.posSemidef_lqrBellmanResidual_iff_forall`, and automatic strict positive definiteness
   `Matrix.posDef_of_posSemidef_lqrBellmanResidual`.
2. **Block Schur-complement LMI characterizations and algorithm monotonicity**:
   - Complete $4 \times 4$ LMI `Matrix.completeLqrLMI` with equivalences
     `Matrix.posSemidef_completeLqrLMI_iff` and `Matrix.posSemidef_completeLqrLMI_iff_primal`.
   - Trace-minimization $2 \times 2$ LMI `Matrix.traceSchurLMI` with
     `Matrix.posSemidef_traceSchurLMI_iff`, `Matrix.isSymm_of_posSemidef_traceSchurLMI`,
     and trace lower bounds `Matrix.trace_inv_le_trace_of_posSemidef_traceSchurLMI` and
     `Matrix.sum_trace_inv_le_sum_trace_of_posSemidef_traceSchurLMI`.
   - $K$-step $3 \times 3$ LMI `Matrix.kStepSchurLMI` with `Matrix.posSemidef_kStepSchurLMI_iff`,
     `Matrix.posSemidef_kStepSchurLMI_one_iff`, strict positivity `Matrix.kStep_gamma_pos`,
     scaling monotonicity `Matrix.posSemidef_lqrBellmanResidual_smul_mono` and
     `Matrix.posSemidef_kStepSchurLMI_mono`, and trace-sum monotonicity.
   - Stabilization $2 \times 2$ LMI `Matrix.stabilizationSchurLMI` with
     `Matrix.posSemidef_stabilizationSchurLMI_iff` and the finite-family stabilization rescaling
     theorem `Matrix.exists_pos_smul_lqrBellmanResidual_posSemidef`.
3. **Pointwise min-max quadratic value functions**: `Matrix.quadMinMax`, nonnegativity
   `Matrix.quadMinMax_nonneg`, and degree-2 homogeneity `Matrix.quadMinMax_smul`.
4. **Concrete `Fin 2` witnesses**: `Matrix.switchedLqr_fin_two_witness` and the $\gamma = 0$
   sharpness counterexample `Matrix.not_posSemidef_lqrBellmanResidual_zero_smul_fin_two`.

## Main declarations

- `Matrix.lqrFeedbackStep`, `Matrix.lqrFeedbackStep_def`, `Matrix.lqrFeedbackStep_apply`,
  `Matrix.isSymm_lqrFeedbackStep`, `Matrix.posSemidef_lqrFeedbackStep`,
  `Matrix.posDef_lqrFeedbackStep`, `Matrix.dotProduct_lqrFeedbackStep_mulVec`,
  `Matrix.lqrBellmanResidual`, `Matrix.lqrBellmanResidual_def`,
  `Matrix.lqrBellmanResidual_eq_sub_lqrFeedbackStep`, `Matrix.lqrBellmanResidual_apply`,
  `Matrix.isSymm_lqrBellmanResidual`, `Matrix.dotProduct_lqrBellmanResidual_mulVec`,
  `Matrix.posSemidef_lqrBellmanResidual_iff_forall`,
  `Matrix.posDef_of_posSemidef_lqrBellmanResidual`.
- `Matrix.completeLqrLMI`, `Matrix.completeLqrLMI_def`, `Matrix.completeLqrLMI_apply`,
  `Matrix.posSemidef_completeLqrLMI_iff`, `Matrix.posSemidef_completeLqrLMI_iff_primal`,
  `Matrix.traceSchurLMI`, `Matrix.traceSchurLMI_def`, `Matrix.traceSchurLMI_apply`,
  `Matrix.posSemidef_traceSchurLMI_iff`, `Matrix.isSymm_of_posSemidef_traceSchurLMI`,
  `Matrix.posSemidef_traceSchurLMI_inv_self`,
  `Matrix.trace_inv_le_trace_of_posSemidef_traceSchurLMI`,
  `Matrix.sum_trace_inv_le_sum_trace_of_posSemidef_traceSchurLMI`.
- `Matrix.kStepSchurLMI`, `Matrix.kStepSchurLMI_def`, `Matrix.kStepSchurLMI_apply`,
  `Matrix.posSemidef_kStepSchurLMI_iff`, `Matrix.posSemidef_kStepSchurLMI_one_iff`,
  `Matrix.kStep_gamma_pos`, `Matrix.posSemidef_lqrBellmanResidual_smul_mono`,
  `Matrix.posSemidef_kStepSchurLMI_mono`, `Matrix.sum_trace_smul_le_of_le_one`,
  `Matrix.sum_trace_smul_lt_of_lt_one`, `Matrix.stabilizationSchurLMI`,
  `Matrix.stabilizationSchurLMI_def`, `Matrix.stabilizationSchurLMI_apply`,
  `Matrix.posSemidef_stabilizationSchurLMI_iff`,
  `Matrix.exists_pos_smul_lqrBellmanResidual_posSemidef`.
- `Matrix.quadMinMax`, `Matrix.quadMinMax_def`, `Matrix.quadMinMax_zero`,
  `Matrix.quadMinMax_nonneg`, `Matrix.quadMinMax_smul`,
  `Matrix.switchedLqr_fin_two_witness`,
  `Matrix.not_posSemidef_lqrBellmanResidual_zero_smul_fin_two`.

## References

* Léa Ninite, Adrien Banse, Guillaume O. Berger, Raphaël M. Jungers, *Robust Optimal Control of
  Arbitrarily Switched Systems: A Path-Complete Framework*, arXiv:2607.15055 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Private matrix algebra and Schur helpers -/

section PrivateHelpers

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma posDef_fromBlocks_diag {p q : Type*} [Finite p] [Finite q]
    {A : Matrix p p ℝ} {D : Matrix q q ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  have := Fintype.ofFinite p; have := Fintype.ofFinite q
  refine PosDef.of_dotProduct_mulVec_pos (IsHermitian.fromBlocks hA.1 (by simp) hD.1)
    fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ (fromBlocks A 0 0 D *ᵥ x) =
      (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) + (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simp [fromBlocks_mulVec, dotProduct_block]
  have hnl : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have hnr : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) := by
    simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  rw [hquad]
  by_cases hl : x ∘ Sum.inl = 0
  · have hr : x ∘ Sum.inr ≠ 0 := fun h0 ↦ hx <| by
      ext (i | i); exacts [congrFun hl i, congrFun h0 i]
    linarith [show 0 < (x ∘ Sum.inr) ⬝ᵥ (D *ᵥ (x ∘ Sum.inr)) by
      simpa only [star_trivial] using hD.dotProduct_mulVec_pos hr]
  · linarith [show 0 < (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hl]

private lemma inv_fromBlocks_diag {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {A : Matrix p p ℝ} {D : Matrix q q ℝ}
    (hA : IsUnit A) (hD : IsUnit D) : (fromBlocks A 0 0 D)⁻¹ = fromBlocks A⁻¹ 0 0 D⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [fromBlocks_multiply]
  simp [nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA),
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det D).mp hD)]

private lemma nonsing_inv_inv_of_isUnit {p : Type*} [Fintype p] [DecidableEq p]
    {M : Matrix p p ℝ} (hM : IsUnit M) : M⁻¹⁻¹ = M := by
  let _ := hM.invertible; exact Matrix.inv_inv_of_invertible M

private lemma inv_smul_of_pos_of_posDef {p : Type*} [Fintype p] [DecidableEq p]
    {c : ℝ} (hc : 0 < c) {M : Matrix p p ℝ} (hM : M.PosDef) : (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  refine inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det M).mp hM.isUnit)]

private lemma posDef_fin_two_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : M.IsSymm)
    (h00 : 0 < M 0 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 ^ 2) : M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hSymm) fun x hx ↦ ?_
  have h10 : M 1 0 = M 0 1 := hSymm.apply 0 1
  have hquad : M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) =
      (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * (x 1) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, h10]; ring
  have hmul : M 0 0 * 0 < M 0 0 * (star x ⬝ᵥ (M *ᵥ x)) := by
    rw [mul_zero, hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx <| by ext i; fin_cases i; exacts [h0, hx1]
      have hsq : 0 < (M 0 0 * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero h00.ne' hx0)
      rw [hx1, mul_zero, add_zero]
      linarith [hsq, show (0 : ℝ) ≤ (M 0 0 * M 1 1 - M 0 1 ^ 2) * 0 ^ 2 by norm_num]
    · linarith [sq_nonneg (M 0 0 * x 0 + M 0 1 * x 1), mul_pos hdet (sq_pos_of_ne_zero hx1)]
  exact lt_of_mul_lt_mul_left hmul h00.le

end PrivateHelpers

/-! ### Section 1: Discrete-Time Switched LQR Bellman Matrix Inequalities -/

section BellmanInequalities

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The **one-step closed-loop LQR feedback operator**
`Q + Kᵀ * R * K + (A + B * K)ᵀ * P_dst * (A + B * K)`. -/
def lqrFeedbackStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_dst : Matrix n n ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  Q + Kᵀ * R * K + (A + B * K)ᵀ * P_dst * (A + B * K)

/-- Definitional formula for `Matrix.lqrFeedbackStep`. -/
theorem lqrFeedbackStep_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_dst : Matrix n n ℝ) (K : Matrix m n ℝ) :
    lqrFeedbackStep A B Q R P_dst K = Q + Kᵀ * R * K + (A + B * K)ᵀ * P_dst * (A + B * K) := rfl

/-- Entrywise evaluation of `Matrix.lqrFeedbackStep`. -/
@[simp, grind =]
lemma lqrFeedbackStep_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_dst : Matrix n n ℝ) (K : Matrix m n ℝ) (i j : n) :
    lqrFeedbackStep A B Q R P_dst K i j =
      (Q + Kᵀ * R * K + (A + B * K)ᵀ * P_dst * (A + B * K)) i j := rfl

/-- Symmetry of `Matrix.lqrFeedbackStep` when `P_dst`, `Q`, and `R` are symmetric. -/
theorem isSymm_lqrFeedbackStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P_dst : Matrix n n ℝ} (K : Matrix m n ℝ)
    (hP_dst : P_dst.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (lqrFeedbackStep A B Q R P_dst K).IsSymm :=
  (hQ.add (isSymm_transpose_mul_mul K hR)).add (isSymm_transpose_mul_mul (A + B * K) hP_dst)

/-- Positive semidefiniteness of `Matrix.lqrFeedbackStep` when `Q`, `R`, and `P_dst` are
positive semidefinite. -/
theorem posSemidef_lqrFeedbackStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P_dst : Matrix n n ℝ} (K : Matrix m n ℝ)
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP_dst : P_dst.PosSemidef) :
    (lqrFeedbackStep A B Q R P_dst K).PosSemidef :=
  (hQ.add (posSemidef_transpose_mul_mul K hR)).add (posSemidef_transpose_mul_mul (A + B * K) hP_dst)

/-- Strict positive definiteness of `Matrix.lqrFeedbackStep` when `Q` is positive definite and
`R`, `P_dst` are positive semidefinite. -/
theorem posDef_lqrFeedbackStep (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P_dst : Matrix n n ℝ} (K : Matrix m n ℝ)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP_dst : P_dst.PosSemidef) :
    (lqrFeedbackStep A B Q R P_dst K).PosDef := by
  rw [lqrFeedbackStep_def, add_assoc]
  exact hQ.add_posSemidef
    ((posSemidef_transpose_mul_mul K hR).add (posSemidef_transpose_mul_mul (A + B * K) hP_dst))

/-- Quadratic form expansion of `Matrix.lqrFeedbackStep` along `x`. -/
theorem dotProduct_lqrFeedbackStep_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P_dst : Matrix n n ℝ) (K : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (lqrFeedbackStep A B Q R P_dst K *ᵥ x) =
      x ⬝ᵥ (Q *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) +
        (A *ᵥ x + B *ᵥ (K *ᵥ x)) ⬝ᵥ (P_dst *ᵥ (A *ᵥ x + B *ᵥ (K *ᵥ x))) := by
  rw [lqrFeedbackStep_def, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec, add_mulVec,
    ← mulVec_mulVec]

/-- The **discrete-time switched LQR Bellman residual**
`P_src - (Q + Kᵀ * R * K + (A + B * K)ᵀ * P_dst * (A + B * K))`. -/
def lqrBellmanResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_src P_dst : Matrix n n ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  P_src - (Q + Kᵀ * R * K + (A + B * K)ᵀ * P_dst * (A + B * K))

/-- Definitional formula for `Matrix.lqrBellmanResidual`. -/
theorem lqrBellmanResidual_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_src P_dst : Matrix n n ℝ) (K : Matrix m n ℝ) :
    lqrBellmanResidual A B Q R P_src P_dst K =
      P_src - (Q + Kᵀ * R * K + (A + B * K)ᵀ * P_dst * (A + B * K)) := rfl

/-- Expression of `Matrix.lqrBellmanResidual` as `P_src - lqrFeedbackStep A B Q R P_dst K`. -/
theorem lqrBellmanResidual_eq_sub_lqrFeedbackStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P_src P_dst : Matrix n n ℝ) (K : Matrix m n ℝ) :
    lqrBellmanResidual A B Q R P_src P_dst K = P_src - lqrFeedbackStep A B Q R P_dst K := rfl

/-- Entrywise evaluation of `Matrix.lqrBellmanResidual`. -/
@[simp, grind =]
lemma lqrBellmanResidual_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_src P_dst : Matrix n n ℝ) (K : Matrix m n ℝ) (i j : n) :
    lqrBellmanResidual A B Q R P_src P_dst K i j =
      (P_src - (Q + Kᵀ * R * K + (A + B * K)ᵀ * P_dst * (A + B * K))) i j := rfl

/-- Symmetry of `Matrix.lqrBellmanResidual` when `P_src`, `P_dst`, `Q`, and `R` are symmetric. -/
theorem isSymm_lqrBellmanResidual (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P_src P_dst : Matrix n n ℝ} (K : Matrix m n ℝ)
    (hP_src : P_src.IsSymm) (hP_dst : P_dst.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (lqrBellmanResidual A B Q R P_src P_dst K).IsSymm :=
  hP_src.sub (isSymm_lqrFeedbackStep A B K hP_dst hQ hR)

/-- Quadratic form expansion of `Matrix.lqrBellmanResidual` along `x`. -/
theorem dotProduct_lqrBellmanResidual_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P_src P_dst : Matrix n n ℝ) (K : Matrix m n ℝ)
    (x : n → ℝ) :
    x ⬝ᵥ (lqrBellmanResidual A B Q R P_src P_dst K *ᵥ x) =
      x ⬝ᵥ (P_src *ᵥ x) -
        (x ⬝ᵥ (Q *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) +
          (A *ᵥ x + B *ᵥ (K *ᵥ x)) ⬝ᵥ (P_dst *ᵥ (A *ᵥ x + B *ᵥ (K *ᵥ x)))) := by
  rw [lqrBellmanResidual_eq_sub_lqrFeedbackStep, sub_mulVec, dotProduct_sub,
    dotProduct_lqrFeedbackStep_mulVec]

/-- **Unconservative Bellman quadratic-form equivalence**: for symmetric `P_src`, `P_dst`, `Q`,
and `R`, positive semidefiniteness of `lqrBellmanResidual A B Q R P_src P_dst K` is equivalent
to the pointwise quadratic Bellman inequality at every `x : n → ℝ`. -/
theorem posSemidef_lqrBellmanResidual_iff_forall
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P_src P_dst : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hP_src : P_src.IsSymm) (hP_dst : P_dst.IsSymm) (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (lqrBellmanResidual A B Q R P_src P_dst K).PosSemidef ↔
      ∀ x : n → ℝ,
        x ⬝ᵥ (Q *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) +
          (A *ᵥ x + B *ᵥ (K *ᵥ x)) ⬝ᵥ (P_dst *ᵥ (A *ᵥ x + B *ᵥ (K *ᵥ x))) ≤
          x ⬝ᵥ (P_src *ᵥ x) := by
  refine ⟨fun hRes x ↦ ?_, fun hAll ↦ PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (isSymm_lqrBellmanResidual A B K hP_src hP_dst hQ hR))
      fun x ↦ ?_⟩
  · have hx := hRes.dotProduct_mulVec_nonneg x
    rwa [star_trivial, dotProduct_lqrBellmanResidual_mulVec, sub_nonneg] at hx
  · rw [star_trivial, dotProduct_lqrBellmanResidual_mulVec, sub_nonneg]; exact hAll x

/-- **Automatic strict positive definiteness**: if `lqrBellmanResidual A B Q R P_src P_dst K`
is positive semidefinite with `Q.PosDef`, `R.PosSemidef`, and `P_dst.PosSemidef`, then
`P_src` is automatically strictly positive definite. -/
theorem posDef_of_posSemidef_lqrBellmanResidual
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P_src P_dst : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hRes : (lqrBellmanResidual A B Q R P_src P_dst K).PosSemidef)
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP_dst : P_dst.PosSemidef) : P_src.PosDef := by
  have hStep := posDef_lqrFeedbackStep A B K hQ hR hP_dst
  have hEq : P_src =
      lqrBellmanResidual A B Q R P_src P_dst K + lqrFeedbackStep A B Q R P_dst K := by
    rw [lqrBellmanResidual_eq_sub_lqrFeedbackStep, sub_add_cancel]
  rw [hEq]; exact PosDef.posSemidef_add hRes hStep

end BellmanInequalities

/-! ### Section 2: Block Schur-Complement LMIs and Algorithm Monotonicity -/

section CompleteLMI

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The **complete $4 \times 4$ switched LQR LMI** on `n ⊕ (n ⊕ (n ⊕ m))` in inverse-Lyapunov
variables `S_src`, `S_dst`, and `Y = K * S_src`. -/
noncomputable def completeLqrLMI (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (S_src S_dst : Matrix n n ℝ) (Y : Matrix m n ℝ) :
    Matrix (n ⊕ (n ⊕ (n ⊕ m))) (n ⊕ (n ⊕ (n ⊕ m))) ℝ :=
  fromBlocks S_src (fromCols (S_src * Aᵀ + Yᵀ * Bᵀ) (fromCols S_src Yᵀ))
    (fromRows (A * S_src + B * Y) (fromRows S_src Y))
    (fromBlocks S_dst 0 0 (fromBlocks Q⁻¹ 0 0 R⁻¹))

/-- Definitional formula for `Matrix.completeLqrLMI`. -/
theorem completeLqrLMI_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (S_src S_dst : Matrix n n ℝ) (Y : Matrix m n ℝ) :
    completeLqrLMI A B Q R S_src S_dst Y =
      fromBlocks S_src (fromCols (S_src * Aᵀ + Yᵀ * Bᵀ) (fromCols S_src Yᵀ))
        (fromRows (A * S_src + B * Y) (fromRows S_src Y))
        (fromBlocks S_dst 0 0 (fromBlocks Q⁻¹ 0 0 R⁻¹)) := rfl

/-- Entrywise evaluation of `Matrix.completeLqrLMI`. -/
@[simp, grind =]
lemma completeLqrLMI_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (S_src S_dst : Matrix n n ℝ) (Y : Matrix m n ℝ)
    (i j : n ⊕ (n ⊕ (n ⊕ m))) :
    completeLqrLMI A B Q R S_src S_dst Y i j =
      fromBlocks S_src (fromCols (S_src * Aᵀ + Yᵀ * Bᵀ) (fromCols S_src Yᵀ))
        (fromRows (A * S_src + B * Y) (fromRows S_src Y))
        (fromBlocks S_dst 0 0 (fromBlocks Q⁻¹ 0 0 R⁻¹)) i j := rfl

/-- **Complete $4 \times 4$ LMI equivalence (dual variables)**: when `Q`, `R`, `S_src`, and
`S_dst` are positive definite, `completeLqrLMI A B Q R S_src S_dst Y` is positive semidefinite
if and only if `lqrBellmanResidual A B Q R S_src⁻¹ S_dst⁻¹ (Y * S_src⁻¹)` is positive
semidefinite. -/
theorem posSemidef_completeLqrLMI_iff
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {S_src S_dst : Matrix n n ℝ} {Y : Matrix m n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hS_src : S_src.PosDef) (hS_dst : S_dst.PosDef) :
    (completeLqrLMI A B Q R S_src S_dst Y).PosSemidef ↔
      (lqrBellmanResidual A B Q R S_src⁻¹ S_dst⁻¹ (Y * S_src⁻¹)).PosSemidef := by
  let B12 : Matrix n (n ⊕ (n ⊕ m)) ℝ := fromCols (S_src * Aᵀ + Yᵀ * Bᵀ) (fromCols S_src Yᵀ)
  let D22 : Matrix (n ⊕ (n ⊕ m)) (n ⊕ (n ⊕ m)) ℝ :=
    fromBlocks S_dst 0 0 (fromBlocks Q⁻¹ 0 0 R⁻¹)
  have hS_symm : S_srcᵀ = S_src := hS_src.1.isSymm.eq
  have hB12_ct : B12ᴴ = fromRows (A * S_src + B * Y) (fromRows S_src Y) := by
    rw [conjTranspose_eq_transpose_of_trivial]; simp [B12, transpose_fromCols, hS_symm]
  have hQR_pos : (fromBlocks Q⁻¹ 0 0 R⁻¹).PosDef := posDef_fromBlocks_diag hQ.inv hR.inv
  have hD22_pos : D22.PosDef := posDef_fromBlocks_diag hS_dst hQR_pos
  have hD22_inv : D22⁻¹ = fromBlocks S_dst⁻¹ 0 0 (fromBlocks Q 0 0 R) := by
    dsimp [D22]
    rw [inv_fromBlocks_diag hS_dst.isUnit hQR_pos.isUnit,
      inv_fromBlocks_diag hQ.inv.isUnit hR.inv.isUnit,
      nonsing_inv_inv_of_isUnit hQ.isUnit, nonsing_inv_inv_of_isUnit hR.isUnit]
  let _ := hD22_pos.isUnit.invertible
  have hSchur :
      (completeLqrLMI A B Q R S_src S_dst Y).PosSemidef ↔
        (S_src - B12 * D22⁻¹ * B12ᴴ).PosSemidef := by
    rw [completeLqrLMI_def, ← hB12_ct]; exact PosDef.fromBlocks₂₂ S_src B12 hD22_pos
  rw [hSchur, (Matrix.IsUnit.posSemidef_star_left_conjugate_iff hS_src.inv.isUnit).symm]
  have hS_inv_star : star S_src⁻¹ = S_src⁻¹ := hS_src.inv.isHermitian.star_eq
  have hS_inv_symm : (S_src⁻¹)ᵀ = S_src⁻¹ := hS_src.inv.isHermitian.isSymm.eq
  have hSSinv : S_src * S_src⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S_src ((isUnit_iff_isUnit_det S_src).mp hS_src.isUnit)
  have hSinvS : S_src⁻¹ * S_src = 1 :=
    Matrix.nonsing_inv_mul S_src ((isUnit_iff_isUnit_det S_src).mp hS_src.isUnit)
  have hProd :
      B12 * D22⁻¹ * B12ᴴ =
        (S_src * Aᵀ + Yᵀ * Bᵀ) * S_dst⁻¹ * (A * S_src + B * Y) +
          (S_src * Q * S_src + Yᵀ * R * Y) := by
    dsimp [B12]; rw [hD22_inv, hB12_ct]
    simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add,
      fromCols_mul_fromRows, Matrix.mul_assoc]
  have h1 :
      S_src⁻¹ * ((S_src * Aᵀ + Yᵀ * Bᵀ) * S_dst⁻¹ * (A * S_src + B * Y)) * S_src⁻¹ =
        (A + B * (Y * S_src⁻¹))ᵀ * S_dst⁻¹ * (A + B * (Y * S_src⁻¹)) := by
    have hL : S_src⁻¹ * (S_src * Aᵀ + Yᵀ * Bᵀ) = (A + B * (Y * S_src⁻¹))ᵀ := by
      rw [Matrix.mul_add, ← Matrix.mul_assoc, hSinvS, Matrix.one_mul, transpose_add,
        transpose_mul, transpose_mul, hS_inv_symm, Matrix.mul_assoc]
    have hR' : (A * S_src + B * Y) * S_src⁻¹ = A + B * (Y * S_src⁻¹) := by
      rw [Matrix.add_mul, Matrix.mul_assoc, hSSinv, Matrix.mul_one, Matrix.mul_assoc]
    calc S_src⁻¹ * ((S_src * Aᵀ + Yᵀ * Bᵀ) * S_dst⁻¹ * (A * S_src + B * Y)) * S_src⁻¹
        = (S_src⁻¹ * (S_src * Aᵀ + Yᵀ * Bᵀ)) * S_dst⁻¹ * ((A * S_src + B * Y) * S_src⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (A + B * (Y * S_src⁻¹))ᵀ * S_dst⁻¹ * (A + B * (Y * S_src⁻¹)) := by rw [hL, hR']
  have h2 : S_src⁻¹ * (S_src * Q * S_src) * S_src⁻¹ = Q := by
    calc S_src⁻¹ * (S_src * Q * S_src) * S_src⁻¹
        = (S_src⁻¹ * S_src) * Q * (S_src * S_src⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Q := by rw [hSinvS, hSSinv, Matrix.one_mul, Matrix.mul_one]
  have h3 : S_src⁻¹ * (Yᵀ * R * Y) * S_src⁻¹ = (Y * S_src⁻¹)ᵀ * R * (Y * S_src⁻¹) := by
    rw [transpose_mul, hS_inv_symm]; simp only [Matrix.mul_assoc]
  have hEq :
      star S_src⁻¹ * (S_src - B12 * D22⁻¹ * B12ᴴ) * S_src⁻¹ =
        lqrBellmanResidual A B Q R S_src⁻¹ S_dst⁻¹ (Y * S_src⁻¹) := by
    rw [hS_inv_star, hProd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hSSinv,
      Matrix.mul_one, Matrix.mul_add S_src⁻¹, Matrix.add_mul _ _ S_src⁻¹, Matrix.mul_add S_src⁻¹,
      Matrix.add_mul _ _ S_src⁻¹, h1, h2, h3, lqrBellmanResidual_def]
    abel
  rw [hEq]

/-- **Complete $4 \times 4$ LMI equivalence (primal variables)**: when `Q`, `R`, `P_src`, and
`P_dst` are positive definite, `completeLqrLMI A B Q R P_src⁻¹ P_dst⁻¹ (K * P_src⁻¹)` is
positive semidefinite if and only if `lqrBellmanResidual A B Q R P_src P_dst K` is positive
semidefinite. -/
theorem posSemidef_completeLqrLMI_iff_primal
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P_src P_dst : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hP_src : P_src.PosDef) (hP_dst : P_dst.PosDef) :
    (completeLqrLMI A B Q R P_src⁻¹ P_dst⁻¹ (K * P_src⁻¹)).PosSemidef ↔
      (lqrBellmanResidual A B Q R P_src P_dst K).PosSemidef := by
  rw [posSemidef_completeLqrLMI_iff hQ hR hP_src.inv hP_dst.inv,
    nonsing_inv_inv_of_isUnit hP_src.isUnit, nonsing_inv_inv_of_isUnit hP_dst.isUnit,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul P_src ((isUnit_iff_isUnit_det P_src).mp hP_src.isUnit),
    Matrix.mul_one]

end CompleteLMI

section TraceSchurLMI

variable {n : Type*} [DecidableEq n]

/-- The **trace-minimization $2 \times 2$ Schur-complement LMI** `fromBlocks P 1 1 S` on `n ⊕ n`. -/
def traceSchurLMI (P S : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks P 1 1 S

/-- Definitional formula for `Matrix.traceSchurLMI`. -/
theorem traceSchurLMI_def (P S : Matrix n n ℝ) : traceSchurLMI P S = fromBlocks P 1 1 S := rfl

/-- Entrywise evaluation of `Matrix.traceSchurLMI`. -/
@[simp, grind =]
lemma traceSchurLMI_apply (P S : Matrix n n ℝ) (i j : n ⊕ n) :
    traceSchurLMI P S i j = fromBlocks P 1 1 S i j := rfl

/-- Symmetry of the upper-left block `P` whenever `(traceSchurLMI P S).PosSemidef`. -/
theorem isSymm_of_posSemidef_traceSchurLMI {P S : Matrix n n ℝ}
    (h : (traceSchurLMI P S).PosSemidef) : P.IsSymm :=
  (isHermitian_fromBlocks_iff.mp h.1).1.isSymm

variable [Fintype n]

/-- **Trace-minimization $2 \times 2$ Schur-complement equivalence**: when `S.PosDef`,
`traceSchurLMI P S` is positive semidefinite if and only if `(P - S⁻¹).PosSemidef`. -/
theorem posSemidef_traceSchurLMI_iff {P S : Matrix n n ℝ} (hS : S.PosDef) :
    (traceSchurLMI P S).PosSemidef ↔ (P - S⁻¹).PosSemidef := by
  let _ := hS.isUnit.invertible
  rw [traceSchurLMI_def, ← conjTranspose_one (α := ℝ) (n := n)]
  simpa only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using PosDef.fromBlocks₂₂ P 1 hS

/-- Feasibility of `(S⁻¹, S)` in `Matrix.traceSchurLMI` when `S.PosDef`. -/
theorem posSemidef_traceSchurLMI_inv_self {S : Matrix n n ℝ} (hS : S.PosDef) :
    (traceSchurLMI S⁻¹ S).PosSemidef := by
  rw [posSemidef_traceSchurLMI_iff hS, sub_self]; exact PosSemidef.zero

/-- Trace lower bound: if `S.PosDef` and `(traceSchurLMI P S).PosSemidef`, then
`S⁻¹.trace ≤ P.trace`. -/
theorem trace_inv_le_trace_of_posSemidef_traceSchurLMI {P S : Matrix n n ℝ} (hS : S.PosDef)
    (h : (traceSchurLMI P S).PosSemidef) : S⁻¹.trace ≤ P.trace := by
  have htr : 0 ≤ (P - S⁻¹).trace := ((posSemidef_traceSchurLMI_iff hS).mp h).trace_nonneg
  rwa [trace_sub, sub_nonneg] at htr

/-- Finite-family trace-sum lower bound for `Matrix.traceSchurLMI`. -/
theorem sum_trace_inv_le_sum_trace_of_posSemidef_traceSchurLMI {ι : Type*} [Fintype ι]
    {P S : ι → Matrix n n ℝ} (hS : ∀ α, (S α).PosDef)
    (h : ∀ α, (traceSchurLMI (P α) (S α)).PosSemidef) :
    ∑ α, (S α)⁻¹.trace ≤ ∑ α, (P α).trace :=
  Finset.sum_le_sum fun α _ ↦ trace_inv_le_trace_of_posSemidef_traceSchurLMI (hS α) (h α)

end TraceSchurLMI

section GammaPositivityAndMono

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Strict positivity of `γ` in the $K$-step Bellman inequality**: if `n` is nonempty,
`Q.PosDef`, `R.PosSemidef`, `0 ≤ γ`, and the scaled Bellman residual at `γ` is positive
semidefinite, then `0 < γ`. -/
theorem kStep_gamma_pos [Nonempty n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P_src P_dst : Matrix n n ℝ} {γ : ℝ} {K : Matrix m n ℝ}
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hγ : 0 ≤ γ)
    (hRes : (lqrBellmanResidual A B Q R (γ • P_src) (γ • P_dst) K).PosSemidef) : 0 < γ := by
  rcases hγ.eq_or_lt with rfl | hpos
  · classical
    let x : n → ℝ := Pi.single (Classical.arbitrary n) 1
    have hx : x ≠ 0 := fun h0 ↦ by have hi := congrFun h0 (Classical.arbitrary n); simp [x] at hi
    have hq_pos : 0 < x ⬝ᵥ (Q *ᵥ x) := by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hx
    have hr_nonneg : 0 ≤ (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
      simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (K *ᵥ x)
    have hres_nonneg :
        0 ≤ x ⬝ᵥ (lqrBellmanResidual A B Q R ((0 : ℝ) • P_src) ((0 : ℝ) • P_dst) K *ᵥ x) := by
      simpa only [star_trivial] using hRes.dotProduct_mulVec_nonneg x
    simp only [dotProduct_lqrBellmanResidual_mulVec, zero_smul, zero_mulVec, dotProduct_zero,
      add_zero, zero_sub, neg_nonneg] at hres_nonneg
    linarith
  · exact hpos

/-- **Upward `γ`-monotonicity of `Matrix.lqrBellmanResidual`**: for `0 < γ₁ ≤ γ₂`,
`Q.PosSemidef`, and `R.PosSemidef`, feasibility at `γ₁` implies feasibility at `γ₂`. -/
theorem posSemidef_lqrBellmanResidual_smul_mono
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P_src P_dst : Matrix n n ℝ} {γ₁ γ₂ : ℝ} {K : Matrix m n ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (h1 : (lqrBellmanResidual A B Q R (γ₁ • P_src) (γ₁ • P_dst) K).PosSemidef) :
    (lqrBellmanResidual A B Q R (γ₂ • P_src) (γ₂ • P_dst) K).PosSemidef := by
  have hγ₂ : 0 < γ₂ := lt_of_lt_of_le hγ₁ hγ
  let t : ℝ := γ₂ / γ₁
  have ht0 : 0 ≤ t := div_nonneg hγ₂.le hγ₁.le
  have ht1 : 0 ≤ t - 1 := sub_nonneg.mpr ((one_le_div hγ₁).mpr hγ)
  have hKR : (Q + Kᵀ * R * K).PosSemidef := hQ.add (posSemidef_transpose_mul_mul K hR)
  have hEq :
      lqrBellmanResidual A B Q R (γ₂ • P_src) (γ₂ • P_dst) K =
        t • lqrBellmanResidual A B Q R (γ₁ • P_src) (γ₁ • P_dst) K +
          (t - 1) • (Q + Kᵀ * R * K) := by
    have htγ : t * γ₁ = γ₂ := div_mul_cancel₀ γ₂ hγ₁.ne'
    simp only [lqrBellmanResidual_def, smul_sub, smul_add, smul_smul, htγ,
      Matrix.mul_smul, Matrix.smul_mul]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hEq]; exact (h1.smul ht0).add (hKR.smul ht1)

/-- Monotonicity of the trace sum under `γ`-rescaling when `γ ≤ 1` and each `P α` is
positive semidefinite. -/
theorem sum_trace_smul_le_of_le_one {ι : Type*} [Fintype ι] {P : ι → Matrix n n ℝ}
    {γ : ℝ} (hγ1 : γ ≤ 1) (hP : ∀ α, (P α).PosSemidef) :
    ∑ α, (γ • P α).trace ≤ ∑ α, (P α).trace := by
  simp_rw [trace_smul, smul_eq_mul, ← Finset.mul_sum]
  nlinarith [Finset.sum_nonneg fun α (_ : α ∈ Finset.univ) ↦ (hP α).trace_nonneg]

/-- Strict decrease of the trace sum under `γ`-rescaling when `γ < 1`, `ι` and `n` are
nonempty, and each `P α` is positive definite. -/
theorem sum_trace_smul_lt_of_lt_one {ι : Type*} [Fintype ι] [Nonempty ι] [Nonempty n]
    {P : ι → Matrix n n ℝ} {γ : ℝ} (hγ : γ < 1) (hP : ∀ α, (P α).PosDef) :
    ∑ α, (γ • P α).trace < ∑ α, (P α).trace := by
  simp_rw [trace_smul, smul_eq_mul, ← Finset.mul_sum]
  nlinarith [Finset.sum_pos (fun α _ ↦ (hP α).trace_pos) Finset.univ_nonempty]

end GammaPositivityAndMono

section KStepLMI

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The **$K$-step $3 \times 3$ Schur-complement LMI** on `n ⊕ (m ⊕ n)` at scaling `γ`. -/
noncomputable def kStepSchurLMI (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_src P_dst : Matrix n n ℝ) (γ : ℝ) (K : Matrix m n ℝ) :
    Matrix (n ⊕ (m ⊕ n)) (n ⊕ (m ⊕ n)) ℝ :=
  fromBlocks (γ • P_src - Q) (fromCols Kᵀ (A + B * K)ᵀ) (fromRows K (A + B * K))
    (fromBlocks R⁻¹ 0 0 ((1 / γ) • P_dst⁻¹))

/-- Definitional formula for `Matrix.kStepSchurLMI`. -/
theorem kStepSchurLMI_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_src P_dst : Matrix n n ℝ) (γ : ℝ) (K : Matrix m n ℝ) :
    kStepSchurLMI A B Q R P_src P_dst γ K =
      fromBlocks (γ • P_src - Q) (fromCols Kᵀ (A + B * K)ᵀ) (fromRows K (A + B * K))
        (fromBlocks R⁻¹ 0 0 ((1 / γ) • P_dst⁻¹)) := rfl

/-- Entrywise evaluation of `Matrix.kStepSchurLMI`. -/
@[simp, grind =]
lemma kStepSchurLMI_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (P_src P_dst : Matrix n n ℝ) (γ : ℝ) (K : Matrix m n ℝ)
    (i j : n ⊕ (m ⊕ n)) :
    kStepSchurLMI A B Q R P_src P_dst γ K i j =
      fromBlocks (γ • P_src - Q) (fromCols Kᵀ (A + B * K)ᵀ) (fromRows K (A + B * K))
        (fromBlocks R⁻¹ 0 0 ((1 / γ) • P_dst⁻¹)) i j := rfl

/-- **$K$-step $3 \times 3$ Schur-complement equivalence**: for `0 < γ`, `R.PosDef`, and
`P_dst.PosDef`, `kStepSchurLMI A B Q R P_src P_dst γ K` is positive semidefinite if and only if
`lqrBellmanResidual A B Q R (γ • P_src) (γ • P_dst) K` is positive semidefinite. -/
theorem posSemidef_kStepSchurLMI_iff
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P_src P_dst : Matrix n n ℝ} {γ : ℝ} {K : Matrix m n ℝ}
    (hγ : 0 < γ) (hR : R.PosDef) (hP_dst : P_dst.PosDef) :
    (kStepSchurLMI A B Q R P_src P_dst γ K).PosSemidef ↔
      (lqrBellmanResidual A B Q R (γ • P_src) (γ • P_dst) K).PosSemidef := by
  let B12 : Matrix n (m ⊕ n) ℝ := fromCols Kᵀ (A + B * K)ᵀ
  let D22 : Matrix (m ⊕ n) (m ⊕ n) ℝ := fromBlocks R⁻¹ 0 0 ((1 / γ) • P_dst⁻¹)
  have hB12_ct : B12ᴴ = fromRows K (A + B * K) := by
    rw [conjTranspose_eq_transpose_of_trivial]; simp [B12, transpose_fromCols]
  have hD_pos : ((1 / γ) • P_dst⁻¹).PosDef := hP_dst.inv.smul (one_div_pos.mpr hγ)
  have hD22_pos : D22.PosDef := posDef_fromBlocks_diag hR.inv hD_pos
  have hD22_inv : D22⁻¹ = fromBlocks R 0 0 (γ • P_dst) := by
    dsimp [D22]
    rw [inv_fromBlocks_diag hR.inv.isUnit hD_pos.isUnit, nonsing_inv_inv_of_isUnit hR.isUnit,
      inv_smul_of_pos_of_posDef (one_div_pos.mpr hγ) hP_dst.inv, one_div, inv_inv,
      nonsing_inv_inv_of_isUnit hP_dst.isUnit]
  let _ := hD22_pos.isUnit.invertible
  have hSchur :
      (kStepSchurLMI A B Q R P_src P_dst γ K).PosSemidef ↔
        ((γ • P_src - Q) - B12 * D22⁻¹ * B12ᴴ).PosSemidef := by
    rw [kStepSchurLMI_def, ← hB12_ct]; exact PosDef.fromBlocks₂₂ (γ • P_src - Q) B12 hD22_pos
  have hProd :
      B12 * D22⁻¹ * B12ᴴ = Kᵀ * R * K + (A + B * K)ᵀ * (γ • P_dst) * (A + B * K) := by
    dsimp [B12]; rw [hD22_inv, hB12_ct]
    simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add,
      fromCols_mul_fromRows, Matrix.mul_assoc]
  rw [hSchur, hProd, lqrBellmanResidual_def]
  simp only [sub_sub, add_assoc]

/-- Single-step $K$-step LMI feasibility at `γ = 1`. -/
theorem posSemidef_kStepSchurLMI_one_iff
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P_src P_dst : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hP_dst : P_dst.PosDef) :
    (kStepSchurLMI A B Q R P_src P_dst 1 K).PosSemidef ↔
      (lqrBellmanResidual A B Q R P_src P_dst K).PosSemidef := by
  simpa only [one_smul] using posSemidef_kStepSchurLMI_iff zero_lt_one hR hP_dst

/-- **Upward $\gamma$-monotonicity for `Matrix.kStepSchurLMI`**: when `0 < γ₁ ≤ γ₂`, `Q.PosSemidef`,
`R.PosDef`, and `P_dst.PosDef`, feasibility at `γ₁` implies feasibility at `γ₂`. -/
theorem posSemidef_kStepSchurLMI_mono
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P_src P_dst : Matrix n n ℝ} {γ₁ γ₂ : ℝ} {K : Matrix m n ℝ}
    (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (hQ : Q.PosSemidef) (hR : R.PosDef) (hP_dst : P_dst.PosDef)
    (h1 : (kStepSchurLMI A B Q R P_src P_dst γ₁ K).PosSemidef) :
    (kStepSchurLMI A B Q R P_src P_dst γ₂ K).PosSemidef := by
  rw [posSemidef_kStepSchurLMI_iff (lt_of_lt_of_le hγ₁ hγ) hR hP_dst]
  exact posSemidef_lqrBellmanResidual_smul_mono hγ₁ hγ hQ hR.posSemidef
    ((posSemidef_kStepSchurLMI_iff hγ₁ hR hP_dst).mp h1)

end KStepLMI

section StabilizationLMI

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- The **stabilization $2 \times 2$ Schur-complement LMI** on `n ⊕ n` at contraction rate `γ`. -/
noncomputable def stabilizationSchurLMI (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P_src P_dst : Matrix n n ℝ) (γ : ℝ) (K : Matrix m n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (γ • P_src) (A + B * K)ᵀ (A + B * K) P_dst⁻¹

/-- Definitional formula for `Matrix.stabilizationSchurLMI`. -/
theorem stabilizationSchurLMI_def (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P_src P_dst : Matrix n n ℝ) (γ : ℝ) (K : Matrix m n ℝ) :
    stabilizationSchurLMI A B P_src P_dst γ K =
      fromBlocks (γ • P_src) (A + B * K)ᵀ (A + B * K) P_dst⁻¹ := rfl

/-- Entrywise evaluation of `Matrix.stabilizationSchurLMI`. -/
@[simp, grind =]
lemma stabilizationSchurLMI_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (P_src P_dst : Matrix n n ℝ) (γ : ℝ) (K : Matrix m n ℝ) (i j : n ⊕ n) :
    stabilizationSchurLMI A B P_src P_dst γ K i j =
      fromBlocks (γ • P_src) (A + B * K)ᵀ (A + B * K) P_dst⁻¹ i j := rfl

/-- **Stabilization $2 \times 2$ Schur-complement equivalence**: when `P_dst.PosDef`,
`stabilizationSchurLMI A B P_src P_dst γ K` is positive semidefinite if and only if
`(γ • P_src - (A + B * K)ᵀ * P_dst * (A + B * K)).PosSemidef`. -/
theorem posSemidef_stabilizationSchurLMI_iff
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {P_src P_dst : Matrix n n ℝ} {γ : ℝ}
    {K : Matrix m n ℝ} (hP_dst : P_dst.PosDef) :
    (stabilizationSchurLMI A B P_src P_dst γ K).PosSemidef ↔
      (γ • P_src - (A + B * K)ᵀ * P_dst * (A + B * K)).PosSemidef := by
  let _ := hP_dst.inv.isUnit.invertible
  have hct : ((A + B * K)ᵀ)ᴴ = A + B * K := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  rw [stabilizationSchurLMI_def, ← hct]
  simpa only [hct, nonsing_inv_inv_of_isUnit hP_dst.isUnit] using
    PosDef.fromBlocks₂₂ (γ • P_src) (A + B * K)ᵀ hP_dst.inv

end StabilizationLMI

section RescalingTheorem

/-- **Finite-family stabilization rescaling theorem**: given a finite family of positive-definite
Lyapunov matrices `P : S → Matrix n n ℝ`, positive-semidefinite weights `Q` and `R`, finite
feedback gains `K : SH → Matrix m n ℝ`, modes `(A_sys, B_sys)`, and `γ < 1` (in particular
`0 ≤ γ < 1`), there exists `c > 0` such that every transition `(a, α, β, i)` satisfying the
stabilization inequality `(γ • P α - (A_i + B_i K_a)ᵀ P β (A_i + B_i K_a)).PosSemidef` satisfies
`(lqrBellmanResidual (A_sys i) (B_sys i) Q R (c • P α) (c • P β) (K a)).PosSemidef`. -/
theorem exists_pos_smul_lqrBellmanResidual_posSemidef
    {n m S SH Mode : Type*} [Fintype n] [Fintype m] [Finite S] [Finite SH]
    {P : S → Matrix n n ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {K : SH → Matrix m n ℝ} {A_sys : Mode → Matrix n n ℝ} {B_sys : Mode → Matrix n m ℝ}
    {γ : ℝ} (hP : ∀ α, (P α).PosDef) (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hγ : γ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : SH) (α β : S) (i : Mode),
      (γ • P α - (A_sys i + B_sys i * K a)ᵀ * P β * (A_sys i + B_sys i * K a)).PosSemidef →
        (lqrBellmanResidual (A_sys i) (B_sys i) Q R (c • P α) (c • P β) (K a)).PosSemidef := by
  classical
  let _ : TopologicalSpace S := ⊥; have _ : DiscreteTopology S := ⟨rfl⟩
  have _ : CompactSpace S := Finite.compactSpace
  let _ : TopologicalSpace SH := ⊥; have _ : DiscreteTopology SH := ⟨rfl⟩
  have _ : CompactSpace SH := Finite.compactSpace
  obtain ⟨a_lo, _, ha_pos, _, ha_bound⟩ :=
    TauCeti.exists_uniform_quadratic_bounds P continuous_of_discreteTopology hP
  let M : SH → Matrix n n ℝ := fun a ↦ 1 + Q + (K a)ᵀ * R * K a
  have hM_pos : ∀ a : SH, (M a).PosDef := fun a ↦
    (PosDef.one.add_posSemidef hQ).add_posSemidef (posSemidef_transpose_mul_mul (K a) hR)
  obtain ⟨_, b_hi, _, hb_pos, hb_bound⟩ :=
    TauCeti.exists_uniform_quadratic_bounds M continuous_of_discreteTopology hM_pos
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  let c : ℝ := b_hi / (a_lo * (1 - γ))
  have hc_pos : 0 < c := div_pos hb_pos (mul_pos ha_pos h1γ)
  refine ⟨c, hc_pos, fun a α β i hStab ↦ ?_⟩
  have hc_diff : ((c * (1 - γ)) • P α - (Q + (K a)ᵀ * R * K a)).PosSemidef := by
    have hSymm : ((c * (1 - γ)) • P α - (Q + (K a)ᵀ * R * K a)).IsSymm :=
      ((hP α).1.isSymm.smul _).sub (hQ.1.isSymm.add (isSymm_transpose_mul_mul (K a) hR.1.isSymm))
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hSymm) fun x ↦ ?_
    let ξ : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hlo : a_lo * ‖ξ‖ ^ 2 ≤ x ⬝ᵥ (P α *ᵥ x) := by
      simpa [ξ, Matrix.toQuadraticForm'_apply] using (ha_bound α ξ).1
    have hhi : x ⬝ᵥ (M a *ᵥ x) ≤ b_hi * ‖ξ‖ ^ 2 := by
      simpa [ξ, Matrix.toQuadraticForm'_apply] using (hb_bound a ξ).2
    have h1x : 0 ≤ x ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ x) := by
      simpa only [star_trivial] using (PosDef.one.posSemidef.dotProduct_mulVec_nonneg x)
    have hMx : x ⬝ᵥ (M a *ᵥ x) =
        x ⬝ᵥ ((1 : Matrix n n ℝ) *ᵥ x) + x ⬝ᵥ ((Q + (K a)ᵀ * R * K a) *ᵥ x) := by
      dsimp [M]; rw [add_assoc, add_mulVec, dotProduct_add]
    have hca : c * (1 - γ) * a_lo = b_hi := by dsimp [c]; field_simp [ha_pos.ne', h1γ.ne']
    have hPx : x ⬝ᵥ ((Q + (K a)ᵀ * R * K a) *ᵥ x) ≤ c * (1 - γ) * (x ⬝ᵥ (P α *ᵥ x)) := by
      calc x ⬝ᵥ ((Q + (K a)ᵀ * R * K a) *ᵥ x) ≤ b_hi * ‖ξ‖ ^ 2 := by linarith
        _ = c * (1 - γ) * (a_lo * ‖ξ‖ ^ 2) := by rw [← hca]; ring
        _ ≤ c * (1 - γ) * (x ⬝ᵥ (P α *ᵥ x)) :=
          mul_le_mul_of_nonneg_left hlo (mul_nonneg hc_pos.le h1γ.le)
    rwa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg]
  have hEq : lqrBellmanResidual (A_sys i) (B_sys i) Q R (c • P α) (c • P β) (K a) =
      c • (γ • P α - (A_sys i + B_sys i * K a)ᵀ * P β * (A_sys i + B_sys i * K a)) +
        ((c * (1 - γ)) • P α - (Q + (K a)ᵀ * R * K a)) := by
    simp only [lqrBellmanResidual_def, smul_sub, smul_smul, Matrix.mul_smul, Matrix.smul_mul]
    ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hEq]; exact (hStab.smul hc_pos.le).add hc_diff

end RescalingTheorem

/-! ### Section 3: Pointwise Min-Max Quadratic Value Functions -/

section QuadMinMax

variable {n : Type*} [Fintype n]

/-- The **pointwise min-max quadratic value function**
`min_{a ∈ S_H} max_{α ∈ nodes a} xᵀ P α x`. -/
def quadMinMax {S SH : Type*} (S_H : Finset SH) (hne : S_H.Nonempty)
    (nodes : SH → Finset S) (hnodes : ∀ A ∈ S_H, (nodes A).Nonempty)
    (P : S → Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  S_H.attach.inf' hne.attach fun a ↦
    (nodes a.val).sup' (hnodes a.val a.property) fun α ↦ x ⬝ᵥ (P α *ᵥ x)

/-- Definitional formula for `Matrix.quadMinMax`. -/
theorem quadMinMax_def {S SH : Type*} (S_H : Finset SH) (hne : S_H.Nonempty)
    (nodes : SH → Finset S) (hnodes : ∀ A ∈ S_H, (nodes A).Nonempty)
    (P : S → Matrix n n ℝ) (x : n → ℝ) :
    quadMinMax S_H hne nodes hnodes P x =
      S_H.attach.inf' hne.attach fun a ↦
        (nodes a.val).sup' (hnodes a.val a.property) fun α ↦ x ⬝ᵥ (P α *ᵥ x) := rfl

/-- Evaluation of `Matrix.quadMinMax` at the zero vector. -/
@[simp, grind =]
lemma quadMinMax_zero {S SH : Type*} {S_H : Finset SH} {hne : S_H.Nonempty}
    {nodes : SH → Finset S} {hnodes : ∀ A ∈ S_H, (nodes A).Nonempty} {P : S → Matrix n n ℝ} :
    quadMinMax S_H hne nodes hnodes P 0 = 0 := by
  rw [quadMinMax_def]
  simp only [mulVec_zero, dotProduct_zero]
  have hsup : ∀ a : { x // x ∈ S_H },
      (nodes a.val).sup' (hnodes a.val a.property) (fun _ ↦ (0 : ℝ)) = 0 := fun a ↦
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ ↦ (0 : ℝ)) (hnodes a.val a.property).choose_spec)
  simp_rw [hsup]
  exact le_antisymm (Finset.inf'_le (fun _ ↦ (0 : ℝ)) hne.attach.choose_spec)
    (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)

/-- Nonnegativity of `Matrix.quadMinMax` when every `P α` is positive semidefinite. -/
theorem quadMinMax_nonneg {S SH : Type*} (S_H : Finset SH) (hne : S_H.Nonempty)
    (nodes : SH → Finset S) (hnodes : ∀ A ∈ S_H, (nodes A).Nonempty)
    {P : S → Matrix n n ℝ} (hP : ∀ α, (P α).PosSemidef) (x : n → ℝ) :
    0 ≤ quadMinMax S_H hne nodes hnodes P x := by
  rw [quadMinMax_def]
  refine Finset.le_inf' _ _ fun a _ ↦ ?_
  obtain ⟨α, hα⟩ := hnodes a.val a.property
  refine le_trans ?_ (Finset.le_sup' (fun β ↦ x ⬝ᵥ (P β *ᵥ x)) hα)
  simpa only [star_trivial] using (hP α).dotProduct_mulVec_nonneg x

/-- Degree-2 positive homogeneity of `Matrix.quadMinMax` for every scalar `t : ℝ`. -/
@[simp, grind =]
lemma quadMinMax_smul {S SH : Type*} {S_H : Finset SH} {hne : S_H.Nonempty}
    {nodes : SH → Finset S} {hnodes : ∀ A ∈ S_H, (nodes A).Nonempty}
    {P : S → Matrix n n ℝ} (t : ℝ) (x : n → ℝ) :
    quadMinMax S_H hne nodes hnodes P (t • x) = t ^ 2 * quadMinMax S_H hne nodes hnodes P x := by
  have hm : Monotone (fun r : ℝ ↦ t ^ 2 * r) :=
    fun _ _ h ↦ mul_le_mul_of_nonneg_left h (sq_nonneg t)
  have hquad : ∀ α : S, (t • x) ⬝ᵥ (P α *ᵥ (t • x)) = t ^ 2 * (x ⬝ᵥ (P α *ᵥ x)) := fun α ↦ by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [quadMinMax_def, quadMinMax_def,
    Finset.apply_inf'_eq_inf'_comp hne.attach (fun r : ℝ ↦ t ^ 2 * r) hm.map_inf]
  congr 1; ext a; simp_rw [Function.comp_apply, hquad]
  exact (Finset.apply_sup'_eq_sup'_comp (hnodes a.val a.property) (fun r : ℝ ↦ t ^ 2 * r)
    hm.map_sup).symm

end QuadMinMax

/-! ### Section 4: Concrete `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section FinTwoWitnesses

/-- **Concrete `Fin 2` switched LQR witness**: with `A = [[1, 1/2], [0, 1]]`, `B = [[1], [1]]`,
`Q = 1`, `R = 1`, `P = [[50, -15], [-15, 40]]`, and `K = [[-2/5, -3/10]]`, both `P` and
`lqrBellmanResidual A B Q R P P K` are strictly positive definite, and `completeLqrLMI` is
positive semidefinite. -/
theorem switchedLqr_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 1 / 2) else (if j = 0 then 0 else 1)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = j then (if i = 0 then 50 else 40) else -15
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -2 / 5 else -3 / 10
    P.PosDef ∧ (lqrBellmanResidual A B 1 1 P P K).PosDef ∧
      (completeLqrLMI A B 1 1 P⁻¹ P⁻¹ (K * P⁻¹)).PosSemidef := by
  intro A B P K
  have hP_symm : P.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hP_pos : P.PosDef :=
    posDef_fin_two_of_det_pos hP_symm (by simp [P]) (by simp [P]; norm_num)
  have hRes_symm : (lqrBellmanResidual A B 1 1 P P K).IsSymm :=
    isSymm_lqrBellmanResidual A B K hP_symm hP_symm isSymm_one isSymm_one
  have hRes_eval :
      lqrBellmanResidual A B 1 1 P P K 0 0 = 431 / 25 ∧
      lqrBellmanResidual A B 1 1 P P K 0 1 = -241 / 50 ∧
      lqrBellmanResidual A B 1 1 P P K 1 1 = 2151 / 100 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · simp [A, B, P, K, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hRes_pos : (lqrBellmanResidual A B 1 1 P P K).PosDef :=
    posDef_fin_two_of_det_pos hRes_symm (by rw [hRes_eval.1]; norm_num)
      (by rw [hRes_eval.1, hRes_eval.2.1, hRes_eval.2.2]; norm_num)
  exact ⟨hP_pos, hRes_pos,
    (posSemidef_completeLqrLMI_iff_primal PosDef.one PosDef.one hP_pos hP_pos).mpr
      hRes_pos.posSemidef⟩

/-- **Sharpness of `kStep_gamma_pos` at `γ = 0`**: when `Q = 1` and `R = 1` on `Fin 2`,
`lqrBellmanResidual A B Q R ((0 : ℝ) • P) ((0 : ℝ) • P) K` fails to be positive semidefinite. -/
theorem not_posSemidef_lqrBellmanResidual_zero_smul_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 1 / 2) else (if j = 0 then 0 else 1)
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = j then (if i = 0 then 50 else 40) else -15
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -2 / 5 else -3 / 10
    ¬ (lqrBellmanResidual A B 1 1 ((0 : ℝ) • P) ((0 : ℝ) • P) K).PosSemidef := by
  intro A B P K h
  exact lt_irrefl 0 <| kStep_gamma_pos (A := A) (B := B) (P_src := P) (P_dst := P) (K := K)
    PosDef.one (PosDef.one (R := ℝ) (n := Fin 1)).posSemidef le_rfl h

end FinTwoWitnesses

end Matrix
