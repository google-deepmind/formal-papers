/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import PaperLib.Analysis.Matrix.HermitianLogDet
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Hermitian Log-Determinant Tangent Inequalities and Relative Log-Determinant Convexity

For Hermitian and positive-definite matrices over an `RCLike` field `𝕜` ($\mathbb{R}$ or
$\mathbb{C}$), this module builds on `PaperLib.Analysis.Matrix.LogDetDivergence.Basic` and
`PaperLib.Analysis.Matrix.HermitianLogDet` to establish:
1. First-order tangent inequalities and equality characterizations for
   `A ↦ Real.log (RCLike.re A.det)` at `1` and arbitrary `A.PosDef`, together with strict
   convexity of `A ↦ -Real.log (RCLike.re A.det)`.
2. Nonnegativity, strict positivity, tangent upper bounds, convexity (`A.PosSemidef`), and strict
   convexity (`A.PosDef`) of
   `relativeLogReDet A Q = Real.log (RCLike.re (A + Q).det) - Real.log (RCLike.re Q.det)` on
   `{Q : Matrix ι ι 𝕜 | Q.PosDef}` via segment second derivatives and `PosDef.inv_le_inv`.
3. Concrete `2 × 2` complex non-vacuity and sharpness witnesses.

## Main declarations

- **Tangent inequalities and negative log-determinant convexity**:
  `Matrix.re_trace_inv_mul_sub_self`, `Matrix.hermitian_log_re_det_le_trace_sub_card`,
  `Matrix.hermitian_log_re_det_lt_trace_sub_card`,
  `Matrix.hermitian_log_re_det_eq_trace_sub_card_iff`,
  `Matrix.log_re_det_le_add_re_trace_mul_sub`,
  `Matrix.log_re_det_le_add_re_trace_inv_mul_sub_card`,
  `Matrix.log_re_det_lt_add_re_trace_mul_sub`,
  `Matrix.log_re_det_lt_add_re_trace_inv_mul_sub_card`,
  `Matrix.log_re_det_eq_add_re_trace_mul_sub_iff`,
  `Matrix.log_re_det_eq_add_re_trace_inv_mul_sub_card_iff`,
  `Matrix.strictConvexOn_neg_log_re_det_posDef`, `Matrix.convexOn_neg_log_re_det_posDef`,
  `Matrix.neg_log_re_det_convex_combination_le`,
  `Matrix.neg_log_re_det_convex_combination_lt`.
- **Relative log-determinant and convexity**:
  `Matrix.relativeLogReDet`, `Matrix.relativeLogReDet_def`,
  `Matrix.relativeLogReDet_zero_left`, `Matrix.relativeLogReDet_one_right`,
  `Matrix.relativeLogReDet_nonneg_of_posSemidef`, `Matrix.relativeLogReDet_pos_of_posDef`,
  `Matrix.relativeLogReDet_le_re_trace_inv_mul`, `Matrix.relativeLogReDet_lt_re_trace_inv_mul`,
  `Matrix.convexOn_relativeLogReDet`, `Matrix.strictConvexOn_relativeLogReDet`,
  `Matrix.relativeLogReDet_convex_combination_le`,
  `Matrix.relativeLogReDet_convex_combination_lt`.
- **Complex `2 × 2` witnesses**:
  `Matrix.log_re_det_tangent_witness_finTwo`,
  `Matrix.not_log_re_det_le_add_re_trace_mul_sub_of_singular_finTwo`,
  `Matrix.not_strictConvexOn_relativeLogReDet_zero_finTwo`,
  `Matrix.relativeLogReDet_witness_finTwo`.

## References

* Yuanming Shi, Shuhao Xia, Yong Zhou, Yijie Mao, Chunxiao Jiang, et al., *Vertical Federated
  Learning over Cloud-RAN: Convergence Analysis and System Optimization*, arXiv:2305.06279
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder MatrixOrder

namespace Matrix

open PaperLib.Matrix

/-! ### First-Order Tangent Inequalities and Negative Log-Det Convexity -/

section HermitianLogDetTangent

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- For an invertible matrix `A` over an `RCLike` field,
`RCLike.re (A⁻¹ * (B - A)).trace = RCLike.re (A⁻¹ * B).trace - Fintype.card ι`. -/
theorem re_trace_inv_mul_sub_self {A : Matrix ι ι 𝕜} (hA : A.det ≠ 0) (B : Matrix ι ι 𝕜) :
    RCLike.re (A⁻¹ * (B - A)).trace = RCLike.re (A⁻¹ * B).trace - Fintype.card ι := by
  rw [mul_sub, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), trace_sub, trace_one, map_sub]
  simp

/-- First-order tangent inequality at the identity:
`Real.log (RCLike.re M.det) ≤ RCLike.re M.trace - Fintype.card ι` for positive-definite `M`. -/
theorem hermitian_log_re_det_le_trace_sub_card {M : Matrix ι ι 𝕜} (hM : M.PosDef) :
    Real.log (RCLike.re M.det) ≤ RCLike.re M.trace - Fintype.card ι := by
  have h := PaperLib.Matrix.PosDef.logDetDiv_nonneg hM PosDef.one
  rw [logDetDiv_def, inv_one, Matrix.mul_one] at h
  linarith

/-- Strict tangent inequality at the identity: if `M.PosDef` and `M ≠ 1`, then
`Real.log (RCLike.re M.det) < RCLike.re M.trace - Fintype.card ι`. -/
theorem hermitian_log_re_det_lt_trace_sub_card {M : Matrix ι ι 𝕜} (hM : M.PosDef)
    (hne : M ≠ 1) : Real.log (RCLike.re M.det) < RCLike.re M.trace - Fintype.card ι := by
  have h := PaperLib.Matrix.PosDef.logDetDiv_pos_of_ne hM PosDef.one hne
  rw [logDetDiv_def, inv_one, Matrix.mul_one] at h
  linarith

/-- Equality in `Real.log (RCLike.re M.det) ≤ RCLike.re M.trace - Fintype.card ι` holds if and
only if `M = 1`. -/
theorem hermitian_log_re_det_eq_trace_sub_card_iff {M : Matrix ι ι 𝕜} (hM : M.PosDef) :
    Real.log (RCLike.re M.det) = RCLike.re M.trace - Fintype.card ι ↔ M = 1 := by
  have h := PaperLib.Matrix.PosDef.logDetDiv_eq_zero_iff hM PosDef.one
  rw [logDetDiv_def, inv_one, Matrix.mul_one] at h
  constructor <;> intro heq
  · exact h.mp (by linarith)
  · subst heq; simp [trace_one]

/-- **First-order tangent inequality for `log re det` (inverse-product form)**: for all
positive-definite matrices `A` and `B` over an `RCLike` field,
`Real.log (RCLike.re B.det) ≤ Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * B).trace - card ι`.
-/
theorem log_re_det_le_add_re_trace_inv_mul_sub_card {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    Real.log (RCLike.re B.det) ≤
      Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * B).trace - Fintype.card ι := by
  have h := PaperLib.Matrix.PosDef.logDetDiv_nonneg hB hA
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hB hA, Matrix.trace_mul_comm B A⁻¹] at h
  linarith

/-- **First-order tangent inequality for `log re det`**: for all positive-definite matrices
`A` and `B` over an `RCLike` field,
`Real.log (RCLike.re B.det) ≤ Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * (B - A)).trace`. -/
theorem log_re_det_le_add_re_trace_mul_sub {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    Real.log (RCLike.re B.det) ≤
      Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * (B - A)).trace := by
  have hA_det : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero
  rw [re_trace_inv_mul_sub_self hA_det]
  have h := log_re_det_le_add_re_trace_inv_mul_sub_card hA hB
  linarith

/-- **Strict first-order tangent inequality for `log re det` (inverse-product form)**: for
distinct positive-definite matrices `A ≠ B`,
`Real.log (RCLike.re B.det) < Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * B).trace - card ι`.
-/
theorem log_re_det_lt_add_re_trace_inv_mul_sub_card {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hne : A ≠ B) :
    Real.log (RCLike.re B.det) <
      Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * B).trace - Fintype.card ι := by
  have h := PaperLib.Matrix.PosDef.logDetDiv_pos_of_ne hB hA hne.symm
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hB hA, Matrix.trace_mul_comm B A⁻¹] at h
  linarith

/-- **Strict first-order tangent inequality for `log re det`**: for distinct positive-definite
matrices `A ≠ B`,
`Real.log (RCLike.re B.det) < Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * (B - A)).trace`. -/
theorem log_re_det_lt_add_re_trace_mul_sub {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) (hne : A ≠ B) :
    Real.log (RCLike.re B.det) <
      Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * (B - A)).trace := by
  have hA_det : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero
  rw [re_trace_inv_mul_sub_self hA_det]
  have h := log_re_det_lt_add_re_trace_inv_mul_sub_card hA hB hne
  linarith

/-- Equality in `Real.log (RCLike.re B.det) ≤ Real.log (RCLike.re A.det) +
RCLike.re (A⁻¹ * (B - A)).trace` holds if and only if `A = B`. -/
theorem log_re_det_eq_add_re_trace_mul_sub_iff {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    Real.log (RCLike.re B.det) =
      Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * (B - A)).trace ↔ A = B :=
  ⟨fun heq ↦ by by_contra hne; exact (log_re_det_lt_add_re_trace_mul_sub hA hB hne).ne heq,
   by rintro rfl; simp⟩

/-- Equality in the inverse-product form
`Real.log (RCLike.re B.det) = Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * B).trace - card ι`
holds if and only if `A = B`. -/
theorem log_re_det_eq_add_re_trace_inv_mul_sub_card_iff {A B : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hB : B.PosDef) :
    Real.log (RCLike.re B.det) =
      Real.log (RCLike.re A.det) + RCLike.re (A⁻¹ * B).trace - Fintype.card ι ↔ A = B := by
  have hA_det : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero
  rw [← log_re_det_eq_add_re_trace_mul_sub_iff hA hB, re_trace_inv_mul_sub_self hA_det]
  constructor <;> intro h <;> linarith

/-- `A ↦ -Real.log (RCLike.re A.det)` is strictly convex on `{A : Matrix ι ι 𝕜 | A.PosDef}`. -/
theorem strictConvexOn_neg_log_re_det_posDef :
    StrictConvexOn ℝ {A : Matrix ι ι 𝕜 | A.PosDef} (fun A ↦ -Real.log (RCLike.re A.det)) :=
  strictConcaveOn_log_re_det_posDef.neg

/-- `A ↦ -Real.log (RCLike.re A.det)` is convex on `{A : Matrix ι ι 𝕜 | A.PosDef}`. -/
theorem convexOn_neg_log_re_det_posDef :
    ConvexOn ℝ {A : Matrix ι ι 𝕜 | A.PosDef} (fun A ↦ -Real.log (RCLike.re A.det)) :=
  strictConvexOn_neg_log_re_det_posDef.convexOn

/-- Explicit convex-combination convexity inequality for `-Real.log (RCLike.re A.det)` on
positive-definite Hermitian matrices. -/
theorem neg_log_re_det_convex_combination_le {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    -Real.log (RCLike.re (a • A + b • B).det) ≤
      a * (-Real.log (RCLike.re A.det)) + b * (-Real.log (RCLike.re B.det)) :=
  convexOn_neg_log_re_det_posDef.2 hA hB ha hb hab

/-- Strict convex-combination convexity inequality for `-Real.log (RCLike.re A.det)` on distinct
positive-definite Hermitian matrices. -/
theorem neg_log_re_det_convex_combination_lt {A B : Matrix ι ι 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    (hne : A ≠ B) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    -Real.log (RCLike.re (a • A + b • B).det) <
      a * (-Real.log (RCLike.re A.det)) + b * (-Real.log (RCLike.re B.det)) :=
  strictConvexOn_neg_log_re_det_posDef.2 hA hB hne ha hb hab

end HermitianLogDetTangent

/-! ### Relative Log-Determinant and Convexity on the Positive-Definite Cone -/

section RelativeLogReDet

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Relative log-determinant functional
`Q ↦ Real.log (RCLike.re (A + Q).det) - Real.log (RCLike.re Q.det)`. -/
def relativeLogReDet (A Q : Matrix ι ι 𝕜) : ℝ :=
  Real.log (RCLike.re (A + Q).det) - Real.log (RCLike.re Q.det)

/-- Definitional unfolding of `Matrix.relativeLogReDet`. -/
lemma relativeLogReDet_def (A Q : Matrix ι ι 𝕜) :
    relativeLogReDet A Q = Real.log (RCLike.re (A + Q).det) - Real.log (RCLike.re Q.det) := by
  rfl

/-- `Matrix.relativeLogReDet 0 Q` vanishes identically. -/
@[simp, grind =]
lemma relativeLogReDet_zero_left (Q : Matrix ι ι 𝕜) :
    relativeLogReDet (0 : Matrix ι ι 𝕜) Q = 0 := by
  simp [relativeLogReDet_def]

/-- `Matrix.relativeLogReDet A 1` reduces to `Real.log (RCLike.re (A + 1).det)`. -/
@[simp, grind =]
lemma relativeLogReDet_one_right (A : Matrix ι ι 𝕜) :
    relativeLogReDet A (1 : Matrix ι ι 𝕜) = Real.log (RCLike.re (A + 1).det) := by
  simp [relativeLogReDet_def]

/-- For `A.PosSemidef` and `Q.PosDef`, `0 ≤ relativeLogReDet A Q`. -/
theorem relativeLogReDet_nonneg_of_posSemidef {A Q : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (hQ : Q.PosDef) : 0 ≤ relativeLogReDet A Q := by
  have hdet : Q.det ≤ (A + Q).det := by rw [add_comm]; exact hQ.posSemidef.det_le_det_add hA
  have hre : RCLike.re Q.det ≤ RCLike.re (A + Q).det := (RCLike.le_iff_re_im.mp hdet).1
  rw [relativeLogReDet_def, sub_nonneg]
  exact Real.log_le_log (PaperLib.Matrix.PosDef.re_det_pos hQ) hre

/-- For `A.PosSemidef` and `Q.PosDef`,
`relativeLogReDet A Q ≤ RCLike.re (Q⁻¹ * A).trace`. -/
theorem relativeLogReDet_le_re_trace_inv_mul {A Q : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (hQ : Q.PosDef) : relativeLogReDet A Q ≤ RCLike.re (Q⁻¹ * A).trace := by
  have hAQ : (A + Q).PosDef := hQ.posSemidef_add hA
  have h := log_re_det_le_add_re_trace_mul_sub hQ hAQ
  rw [add_sub_cancel_right] at h; rw [relativeLogReDet_def]; linarith

/-- For `A.PosSemidef`, `A ≠ 0`, and `Q.PosDef`, the tangent bound is strict:
`relativeLogReDet A Q < RCLike.re (Q⁻¹ * A).trace`. -/
theorem relativeLogReDet_lt_re_trace_inv_mul {A Q : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (hA0 : A ≠ 0) (hQ : Q.PosDef) : relativeLogReDet A Q < RCLike.re (Q⁻¹ * A).trace := by
  have hAQ : (A + Q).PosDef := hQ.posSemidef_add hA
  have hne : Q ≠ A + Q := fun h ↦ hA0 (by simpa using h.symm)
  have h := log_re_det_lt_add_re_trace_mul_sub hQ hAQ hne
  rw [add_sub_cancel_right] at h; rw [relativeLogReDet_def]; linarith

omit [DecidableEq ι] in
private lemma re_trace_mul_nonneg_of_posSemidef {P S : Matrix ι ι 𝕜} (hP : P.PosSemidef)
    (hS : S.PosSemidef) : 0 ≤ RCLike.re (P * S).trace := by
  classical
  set C : Matrix ι ι 𝕜 := CFC.sqrt P
  have hCherm : C.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hCC : C * C = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have hCS : (Cᴴ * S * C).PosSemidef := hS.conjTranspose_mul_mul_same C
  have htr : (P * S).trace = (Cᴴ * S * C).trace := by
    calc (P * S).trace = (C * (C * S)).trace := by rw [← hCC, Matrix.mul_assoc]
      _ = (C * S * C).trace := Matrix.trace_mul_comm C (C * S)
      _ = (Cᴴ * S * C).trace := by rw [hCherm.eq]
  rw [htr, trace, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ (RCLike.nonneg_iff.mp (hCS.diag_nonneg (i := i))).1

omit [DecidableEq ι] in
private lemma re_trace_mul_pos_of_posDef {P Y Δ : Matrix ι ι 𝕜} (hP : P.PosDef)
    (hY : Y.PosDef) (hΔ : Δ.IsHermitian) (hΔ0 : Δ ≠ 0) :
    0 < RCLike.re (P * (Δ * Y * Δ)).trace := by
  classical
  set C : Matrix ι ι 𝕜 := CFC.sqrt P
  set D : Matrix ι ι 𝕜 := CFC.sqrt Y
  have hCherm : C.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hDherm : D.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hCC : C * C = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hDD : D * D = Y := CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
  let _ : Invertible C := (hP.isStrictlyPositive.isUnit_cfcSqrt P).invertible
  let _ : Invertible D := (hY.isStrictlyPositive.isUnit_cfcSqrt Y).invertible
  set W : Matrix ι ι 𝕜 := D * Δ * C
  have hW_ne : W ≠ 0 := fun hW0 ↦ hΔ0 <| by
    have hΔeq : D⁻¹ * W * C⁻¹ = Δ := by
      simp only [W, Matrix.mul_assoc, ← Matrix.mul_assoc D⁻¹ D _, Matrix.inv_mul_of_invertible,
        Matrix.one_mul, Matrix.mul_inv_of_invertible, Matrix.mul_one]
    rw [hW0, Matrix.mul_zero, Matrix.zero_mul] at hΔeq; exact hΔeq.symm
  have htr : (P * (Δ * Y * Δ)).trace = (Wᴴ * W).trace := by
    have hWconj : Wᴴ = C * Δ * D := by
      simp only [W, conjTranspose_mul, hCherm.eq, hDherm.eq, hΔ.eq, Matrix.mul_assoc]
    calc (P * (Δ * Y * Δ)).trace
        = (C * (C * (Δ * Y * Δ))).trace := by rw [← hCC, Matrix.mul_assoc]
      _ = (C * (Δ * Y * Δ) * C).trace := Matrix.trace_mul_comm C (C * (Δ * Y * Δ))
      _ = ((C * Δ * D) * (D * Δ * C)).trace := by simp only [← hDD, Matrix.mul_assoc]
      _ = (Wᴴ * W).trace := by rw [← hWconj]
  have hsum : RCLike.re (Wᴴ * W).trace = ∑ i : ι, ∑ k : ι, RCLike.normSq (W k i) := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re,
      RCLike.normSq_eq_def']
  rw [htr, hsum]
  obtain ⟨k₀, i₀, hk₀i₀⟩ : ∃ k i : ι, W k i ≠ 0 := by
    by_contra hall; push Not at hall; exact hW_ne (Matrix.ext fun k i ↦ hall k i)
  have hle_inner : RCLike.normSq (W k₀ i₀) ≤ ∑ k : ι, RCLike.normSq (W k i₀) :=
    Finset.single_le_sum (f := fun k ↦ RCLike.normSq (W k i₀))
      (fun k _ ↦ RCLike.normSq_nonneg _) (Finset.mem_univ k₀)
  have hle_outer :
      ∑ k : ι, RCLike.normSq (W k i₀) ≤ ∑ i : ι, ∑ k : ι, RCLike.normSq (W k i) :=
    Finset.single_le_sum (f := fun i ↦ ∑ k : ι, RCLike.normSq (W k i))
      (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ RCLike.normSq_nonneg _) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (lt_of_lt_of_le (RCLike.normSq_pos.mpr hk₀i₀) hle_inner) hle_outer

private lemma posDef_cfcSqrt_inv_spec {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    CFC.sqrt A * CFC.sqrt A = A ∧ CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 ∧
      (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 ∧ IsUnit (CFC.sqrt A)⁻¹ ∧
      (CFC.sqrt A)⁻¹.IsHermitian ∧ A⁻¹ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ := by
  set C : Matrix ι ι 𝕜 := CFC.sqrt A
  have hC_herm : C.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hCC : C * C = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hC_unit : IsUnit C := hA.isStrictlyPositive.isUnit_cfcSqrt A
  let _ : Invertible C := hC_unit.invertible
  have hCD : C * C⁻¹ = 1 := Matrix.mul_inv_of_invertible C
  have hAinv : A⁻¹ = C⁻¹ * C⁻¹ := inv_eq_right_inv <| by
    calc A * (C⁻¹ * C⁻¹) = C * ((C * C⁻¹) * C⁻¹) := by simp only [← hCC, Matrix.mul_assoc]
      _ = 1 := by rw [hCD, Matrix.one_mul, hCD]
  exact ⟨hCC, hCD, Matrix.inv_mul_of_invertible C, isUnit_nonsing_inv_iff.mpr hC_unit,
    hC_herm.inv, hAinv⟩

private lemma posDef_inv_sub_add_inv {A Q : Matrix ι ι 𝕜} (hA : A.PosDef) (hQ : Q.PosDef) :
    (Q⁻¹ - (A + Q)⁻¹).PosDef := by
  set S : Matrix ι ι 𝕜 := CFC.sqrt Q
  obtain ⟨hSS, hSD, hDS, hSinv_unit, hSinv_herm, hQinv'⟩ := posDef_cfcSqrt_inv_spec hQ
  have hSinv_star : star S⁻¹ = S⁻¹ := by
    rw [Matrix.star_eq_conjTranspose]; exact hSinv_herm.eq
  set B : Matrix ι ι 𝕜 := S⁻¹ * A * S⁻¹
  have hB : B.PosDef := by
    rw [show B = star S⁻¹ * A * S⁻¹ by simp only [B, hSinv_star]]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hSinv_unit).mpr hA
  let _ : Invertible B := hB.isUnit.invertible
  let _ : Invertible (1 + B) := (PosDef.one.add hB).isUnit.invertible
  have hAQ_eq : A + Q = S * (1 + B) * S := by
    calc A + Q = (S * S⁻¹) * A * (S⁻¹ * S) + S * S := by
          rw [hSD, hDS, Matrix.one_mul, Matrix.mul_one, hSS]
      _ = S * (1 + B) * S := by
          simp only [B, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc,
            add_comm]
  have hQinv : Q⁻¹ = S⁻¹ * 1 * S⁻¹ := by rw [Matrix.mul_one]; exact hQinv'
  have hAQinv : (A + Q)⁻¹ = S⁻¹ * (1 + B)⁻¹ * S⁻¹ := by
    refine inv_eq_right_inv ?_
    calc (A + Q) * (S⁻¹ * (1 + B)⁻¹ * S⁻¹)
        = S * ((1 + B) * ((S * S⁻¹) * (1 + B)⁻¹)) * S⁻¹ := by simp only [hAQ_eq, Matrix.mul_assoc]
      _ = 1 := by rw [hSD, Matrix.one_mul, Matrix.mul_inv_of_invertible, Matrix.mul_one, hSD]
  have hid : (1 : Matrix ι ι 𝕜) - (1 + B)⁻¹ = (1 + B⁻¹)⁻¹ := by
    symm; refine inv_eq_right_inv ?_
    have hsub : (1 : Matrix ι ι 𝕜) - (1 + B)⁻¹ = B * (1 + B)⁻¹ := by
      calc (1 : Matrix ι ι 𝕜) - (1 + B)⁻¹
          = (1 + B) * (1 + B)⁻¹ - 1 * (1 + B)⁻¹ := by
            rw [Matrix.mul_inv_of_invertible, Matrix.one_mul]
        _ = (1 + B - 1) * (1 + B)⁻¹ := (Matrix.sub_mul (1 + B) 1 (1 + B)⁻¹).symm
        _ = B * (1 + B)⁻¹ := by rw [add_sub_cancel_left]
    have hmul : (1 + B⁻¹) * B = 1 + B := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.inv_mul_of_invertible, add_comm]
    calc (1 + B⁻¹) * ((1 : Matrix ι ι 𝕜) - (1 + B)⁻¹)
        = (1 + B⁻¹) * (B * (1 + B)⁻¹) := by rw [hsub]
      _ = ((1 + B⁻¹) * B) * (1 + B)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (1 + B) * (1 + B)⁻¹ := by rw [hmul]
      _ = 1 := Matrix.mul_inv_of_invertible (1 + B)
  have hmid : ((1 : Matrix ι ι 𝕜) - (1 + B)⁻¹).PosDef := by
    rw [hid]; exact (PosDef.one.add hB.inv).inv
  rw [hQinv, hAQinv, ← Matrix.sub_mul, ← Matrix.mul_sub]
  rw [show S⁻¹ * ((1 : Matrix ι ι 𝕜) - (1 + B)⁻¹) * S⁻¹ =
      star S⁻¹ * ((1 : Matrix ι ι 𝕜) - (1 + B)⁻¹) * S⁻¹ by rw [hSinv_star]]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hSinv_unit).mpr hmid

/-- For `A.PosDef` and `Q.PosDef`, `relativeLogReDet A Q` is strictly positive whenever `ι` is
nonempty. -/
theorem relativeLogReDet_pos_of_posDef [Nonempty ι] {A Q : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hQ : Q.PosDef) : 0 < relativeLogReDet A Q := by
  have hAQ : (A + Q).PosDef := hQ.posSemidef_add hA.posSemidef
  have h := log_re_det_lt_add_re_trace_mul_sub hAQ hQ (fun h ↦ by
    have hA0 : A = 0 := by simpa using h.symm
    have hpos : (0 : 𝕜) < A (Classical.arbitrary ι) (Classical.arbitrary ι) := hA.diag_pos
    rw [hA0] at hpos; exact lt_irrefl 0 hpos)
  have htr : 0 < RCLike.re ((A + Q)⁻¹ * A).trace := by
    simpa only [Matrix.one_mul, Matrix.mul_one] using
      re_trace_mul_pos_of_posDef hAQ.inv hA isHermitian_one one_ne_zero
  rw [show Q - (A + Q) = -A by abel, mul_neg, trace_neg, map_neg] at h
  rw [relativeLogReDet_def]; linarith

omit [Fintype ι] [DecidableEq ι] in
private lemma isHermitian_add_real_smul {M₀ Δ : Matrix ι ι 𝕜} (hM₀ : M₀.IsHermitian)
    (hΔ : Δ.IsHermitian) (s : ℝ) : (M₀ + s • Δ).IsHermitian := by
  refine hM₀.add ?_
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) s Δ]
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hΔ

private lemma hasDerivAt_log_re_det_add_smul {M₀ Δ : Matrix ι ι 𝕜}
    {t : ℝ} (hM : (M₀ + t • Δ).PosDef) :
    HasDerivAt (fun s : ℝ ↦ Real.log (RCLike.re (M₀ + s • Δ).det))
      (RCLike.re ((M₀ + t • Δ)⁻¹ * Δ).trace) t := by
  set M := M₀ + t • Δ
  let _ : Invertible M := hM.isUnit.invertible
  have hfac : ∀ s : ℝ, (M₀ + s • Δ).det =
      M.det * (1 + ((s - t : ℝ) : 𝕜) • (M⁻¹ * Δ)).det := fun s ↦ by
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_inv_of_invertible, Matrix.one_mul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
      sub_smul]
    congr 1; module
  have h2 : HasDerivAt (fun s : ℝ ↦ ((s - t : ℝ) : 𝕜)) 1 t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
    have h1 := ((RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).hasDerivAt (x := t - t)).scomp_of_eq t hsub rfl
    simpa only [Function.comp_def, RCLike.ofRealCLM_apply, RCLike.ofReal_one, one_smul] using h1
  have hdet : HasDerivAt (fun s : ℝ ↦ (M₀ + s • Δ).det) (M.det * (M⁻¹ * Δ).trace) t := by
    simpa only [Function.comp_def, ← hfac, smul_eq_mul, one_mul] using
      ((hasDerivAt_det_one_add_smul (M⁻¹ * Δ)).scomp_of_eq t h2 (by simp)).const_mul M.det
  have hdet_re : HasDerivAt (fun s : ℝ ↦ RCLike.re (M₀ + s • Δ).det)
      (RCLike.re M.det * RCLike.re (M⁻¹ * Δ).trace) t := by
    have hre := RCLike.reCLM.hasFDerivAt.comp_hasDerivAt t hdet
    have hmul_re :
        RCLike.re (M.det * (M⁻¹ * Δ).trace) = RCLike.re M.det * RCLike.re (M⁻¹ * Δ).trace := by
      conv_lhs => rw [← hM.isHermitian.ofReal_re_det]
      exact RCLike.re_ofReal_mul (RCLike.re M.det) (M⁻¹ * Δ).trace
    simpa only [Function.comp_def, RCLike.reCLM_apply, hmul_re] using hre
  refine (hdet_re.log (PaperLib.Matrix.PosDef.re_det_pos hM).ne').congr_deriv ?_
  change (RCLike.re M.det * RCLike.re (M⁻¹ * Δ).trace) / RCLike.re M.det =
    RCLike.re (M⁻¹ * Δ).trace
  exact mul_div_cancel_left₀ _ (PaperLib.Matrix.PosDef.re_det_pos hM).ne'

private lemma hasDerivAt_re_trace_inv_add_smul_mul {M₀ Δ : Matrix ι ι 𝕜} (hM₀ : M₀.IsHermitian)
    (hΔ : Δ.IsHermitian) {t : ℝ} (hM : (M₀ + t • Δ).PosDef) :
    HasDerivAt (fun s : ℝ ↦ RCLike.re ((M₀ + s • Δ)⁻¹ * Δ).trace)
      (-RCLike.re ((M₀ + t • Δ)⁻¹ * Δ * (M₀ + t • Δ)⁻¹ * Δ).trace) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  set M_fn : ℝ → Matrix ι ι 𝕜 := fun s ↦ M₀ + s • Δ
  set M : Matrix ι ι 𝕜 := M_fn t
  have hM_det : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero
  have hcont_sa : Continuous (fun s : ℝ ↦ (⟨M_fn s,
      isHermitian_iff_isSelfAdjoint.mp (isHermitian_add_real_smul hM₀ hΔ s)⟩ :
      selfAdjoint (Matrix ι ι 𝕜))) :=
    Continuous.subtype_mk (by fun_prop) _
  have hev_pd : ∀ᶠ s in 𝓝 t, (M_fn s).PosDef :=
    (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hcont_sa).mem_nhds hM
  have hev_eq :
      slope (fun s : ℝ ↦ RCLike.re ((M_fn s)⁻¹ * Δ).trace) t =ᶠ[𝓝[≠] t]
        fun s : ℝ ↦ -RCLike.re ((M_fn s)⁻¹ * Δ * M⁻¹ * Δ).trace := by
    filter_upwards [nhdsWithin_le_nhds hev_pd, self_mem_nhdsWithin] with s hs_pd hne
    have hs_det : (M_fn s).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (M_fn s)).mp hs_pd.isUnit).ne_zero
    have hinv_diff : (M_fn s)⁻¹ - M⁻¹ = -((s - t) • ((M_fn s)⁻¹ * Δ * M⁻¹)) := by
      have hsub : M - M_fn s = -(s - t) • Δ := by dsimp only [M, M_fn]; module
      have hid : (M_fn s)⁻¹ - M⁻¹ = (M_fn s)⁻¹ * (M - M_fn s) * M⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det), Matrix.mul_one,
          Matrix.nonsing_inv_mul (M_fn s) (isUnit_iff_ne_zero.mpr hs_det), Matrix.one_mul]
      rw [hid, hsub, neg_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
    have htr_diff :
        RCLike.re ((M_fn s)⁻¹ * Δ).trace - RCLike.re (M⁻¹ * Δ).trace =
          -((s - t) * RCLike.re ((M_fn s)⁻¹ * Δ * M⁻¹ * Δ).trace) := by
      rw [← map_sub, ← trace_sub, ← Matrix.sub_mul, hinv_diff, Matrix.neg_mul,
        Matrix.smul_mul, trace_neg, trace_smul, map_neg, RCLike.smul_re]
    rw [slope, vsub_eq_sub, smul_eq_mul, htr_diff]
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hne; field_simp [hst]
  have hcont_inv : ContinuousAt (fun s : ℝ ↦ (M_fn s)⁻¹) t :=
    ContinuousAt.matrix_inv (by fun_prop) hM_det
  have hcont_rhs :
      ContinuousAt (fun s : ℝ ↦ -RCLike.re ((M_fn s)⁻¹ * Δ * M⁻¹ * Δ).trace) t := by
    have hprod : ContinuousAt (fun s : ℝ ↦ (M_fn s)⁻¹ * Δ * M⁻¹ * Δ) t :=
      ((hcont_inv.mul continuousAt_const).mul continuousAt_const).mul continuousAt_const
    exact (RCLike.continuous_re.continuousAt.comp
      (continuous_id.matrix_trace.continuousAt.comp hprod)).neg
  exact (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_eq.symm

omit [DecidableEq ι] in
private lemma re_trace_mul_sub_mul_eq (X Y Δ : Matrix ι ι 𝕜) :
    RCLike.re (Y * Δ * Y * Δ).trace - RCLike.re (X * Δ * X * Δ).trace =
      RCLike.re ((Y - X) * (Δ * Y * Δ)).trace +
        RCLike.re ((Y - X) * (Δ * X * Δ)).trace := by
  have hid : Y * Δ * Y * Δ - X * Δ * X * Δ =
      (Y - X) * (Δ * Y * Δ) + X * Δ * (Y - X) * Δ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hcyc : (X * Δ * (Y - X) * Δ).trace = ((Y - X) * (Δ * X * Δ)).trace := by
    rw [Matrix.mul_assoc (X * Δ) (Y - X) Δ, Matrix.trace_mul_comm (X * Δ),
      Matrix.mul_assoc (Y - X) Δ (X * Δ), Matrix.mul_assoc Δ X Δ]
  rw [← map_sub, ← trace_sub, hid, trace_add, hcyc, map_add]

private lemma relativeLogReDet_segment_calculus {A Q₁ Q₂ : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) :
    let Q : ℝ → Matrix ι ι 𝕜 := fun t ↦ (1 - t) • Q₁ + t • Q₂
    let Δ := Q₂ - Q₁
    let g : ℝ → ℝ := fun t ↦ relativeLogReDet A (Q t)
    let g' : ℝ → ℝ := fun t ↦
      RCLike.re ((A + Q t)⁻¹ * Δ).trace - RCLike.re ((Q t)⁻¹ * Δ).trace
    let g'' : ℝ → ℝ := fun t ↦
      RCLike.re ((Q t)⁻¹ * Δ * (Q t)⁻¹ * Δ).trace -
        RCLike.re ((A + Q t)⁻¹ * Δ * (A + Q t)⁻¹ * Δ).trace
    ContinuousOn g (Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t ∧ HasDerivAt g' (g'' t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (Q t).PosDef ∧ (A + Q t).PosDef) := by
  intro Q Δ g g' g''
  have hΔ : Δ.IsHermitian := hQ₂.isHermitian.sub hQ₁.isHermitian
  have hQ_eq : ∀ s : ℝ, Q s = Q₁ + s • Δ := fun s ↦ by dsimp only [Q, Δ]; module
  have hAQ_eq : ∀ s : ℝ, A + Q s = (A + Q₁) + s • Δ := fun s ↦ by rw [hQ_eq s, add_assoc]
  have hpd : ∀ t ∈ Icc (0 : ℝ) 1, (Q t).PosDef ∧ (A + Q t).PosDef := fun t ht ↦
    have hQt := hQ₁.one_sub_smul_add_smul hQ₂ ht
    ⟨hQt, hQt.posSemidef_add hA⟩
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    have hcont1 : ContinuousOn (fun t ↦ Real.log (RCLike.re (A + Q t).det)) (Icc (0 : ℝ) 1) :=
      (RCLike.continuous_re.comp (Continuous.matrix_det (by fun_prop))).continuousOn.log
        fun t ht ↦ (PaperLib.Matrix.PosDef.re_det_pos (hpd t ht).2).ne'
    have hcont2 : ContinuousOn (fun t ↦ Real.log (RCLike.re (Q t).det)) (Icc (0 : ℝ) 1) :=
      (RCLike.continuous_re.comp (Continuous.matrix_det (by fun_prop))).continuousOn.log
        fun t ht ↦ (PaperLib.Matrix.PosDef.re_det_pos (hpd t ht).1).ne'
    exact hcont1.sub hcont2
  refine ⟨hg_cont, fun t ht ↦ ?_, hpd⟩
  have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have h1 := hasDerivAt_log_re_det_add_smul (t := t) (M₀ := A + Q₁) (Δ := Δ)
    (by rw [← hAQ_eq t]; exact (hpd t htIcc).2)
  have h2 := hasDerivAt_log_re_det_add_smul (t := t) (M₀ := Q₁) (Δ := Δ)
    (by rw [← hQ_eq t]; exact (hpd t htIcc).1)
  have h3 := hasDerivAt_re_trace_inv_add_smul_mul (hA.isHermitian.add hQ₁.isHermitian) hΔ
    (t := t) (by rw [← hAQ_eq t]; exact (hpd t htIcc).2)
  have h4 := hasDerivAt_re_trace_inv_add_smul_mul hQ₁.isHermitian hΔ
    (t := t) (by rw [← hQ_eq t]; exact (hpd t htIcc).1)
  simp only [← hAQ_eq, ← hQ_eq] at h1 h2 h3 h4
  refine ⟨by simpa only [g, relativeLogReDet_def] using h1.fun_sub h2,
    by simpa only [g', sub_neg_eq_add, neg_add_eq_sub] using h3.fun_sub h4⟩

/-- **Convexity of the relative log-determinant**: for every positive-semidefinite matrix `A`,
`Q ↦ Real.log (RCLike.re (A + Q).det) - Real.log (RCLike.re Q.det)` is convex on
`{Q : Matrix ι ι 𝕜 | Q.PosDef}`. -/
theorem convexOn_relativeLogReDet {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    ConvexOn ℝ {Q : Matrix ι ι 𝕜 | Q.PosDef} (relativeLogReDet A) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  let Δ := Q₂ - Q₁
  have hΔ : Δ.IsHermitian := hQ₂.isHermitian.sub hQ₁.isHermitian
  obtain ⟨hg_cont, hg_deriv, hpd⟩ := relativeLogReDet_segment_calculus hA hQ₁ hQ₂
  let g' : ℝ → ℝ := fun t ↦ RCLike.re ((A + ((1 - t) • Q₁ + t • Q₂))⁻¹ * Δ).trace -
    RCLike.re (((1 - t) • Q₁ + t • Q₂)⁻¹ * Δ).trace
  let g'' : ℝ → ℝ := fun t ↦
    RCLike.re (((1 - t) • Q₁ + t • Q₂)⁻¹ * Δ * ((1 - t) • Q₁ + t • Q₂)⁻¹ * Δ).trace -
      RCLike.re ((A + ((1 - t) • Q₁ + t • Q₂))⁻¹ * Δ *
        (A + ((1 - t) • Q₁ + t • Q₂))⁻¹ * Δ).trace
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ relativeLogReDet A ((1 - t) • Q₁ + t • Q₂)) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1) hg_cont
      (f' := g') (f'' := g'') (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht; exact (hg_deriv t ht).1.hasDerivWithinAt
    · rw [interior_Icc] at ht; exact (hg_deriv t ht).2.hasDerivWithinAt
    · rw [interior_Icc] at ht
      obtain ⟨hQt, hAQt⟩ := hpd t (Ioo_subset_Icc_self ht)
      have hle : (1 - t) • Q₁ + t • Q₂ ≤ A + ((1 - t) • Q₁ + t • Q₂) :=
        Matrix.le_iff.mpr (by simpa only [add_sub_cancel_right] using hA)
      have hXY := hQt.inv_le_inv hle
      dsimp only [g'']; rw [re_trace_mul_sub_mul_eq]
      exact add_nonneg
        (re_trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp hXY)
          (by simpa only [hΔ.eq] using hQt.inv.posSemidef.conjTranspose_mul_mul_same Δ))
        (re_trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp hXY)
          (by simpa only [hΔ.eq] using hAQt.inv.posSemidef.conjTranspose_mul_mul_same Δ))
  have hseg := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero, one_smul, zero_smul,
    add_zero, sub_self] using hseg

/-- **Strict convexity of the relative log-determinant**: for every positive-definite matrix `A`,
`Q ↦ Real.log (RCLike.re (A + Q).det) - Real.log (RCLike.re Q.det)` is strictly convex on
`{Q : Matrix ι ι 𝕜 | Q.PosDef}`. -/
theorem strictConvexOn_relativeLogReDet {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    StrictConvexOn ℝ {Q : Matrix ι ι 𝕜 | Q.PosDef} (relativeLogReDet A) := by
  refine ⟨TauCeti.convex_setOfPred_posDef, fun Q₁ hQ₁ Q₂ hQ₂ hne a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  let Δ := Q₂ - Q₁
  have hΔ : Δ.IsHermitian := hQ₂.isHermitian.sub hQ₁.isHermitian
  have hΔ0 : Δ ≠ 0 := sub_ne_zero.mpr hne.symm
  obtain ⟨hg_cont, hg_deriv, hpd⟩ := relativeLogReDet_segment_calculus hA.posSemidef hQ₁ hQ₂
  have hsc : StrictConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun t ↦ relativeLogReDet A ((1 - t) • Q₁ + t • Q₂)) := by
    refine strictConvexOn_of_deriv2_pos (convex_Icc (0 : ℝ) 1) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hev : deriv (fun s ↦ relativeLogReDet A ((1 - s) • Q₁ + s • Q₂)) =ᶠ[𝓝 t]
        fun s ↦ RCLike.re ((A + ((1 - s) • Q₁ + s • Q₂))⁻¹ * Δ).trace -
          RCLike.re (((1 - s) • Q₁ + s • Q₂)⁻¹ * Δ).trace := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact (hg_deriv s hs).1.deriv
    have hderiv2 : deriv^[2] (fun s ↦ relativeLogReDet A ((1 - s) • Q₁ + s • Q₂)) t =
        RCLike.re (((1 - t) • Q₁ + t • Q₂)⁻¹ * Δ * ((1 - t) • Q₁ + t • Q₂)⁻¹ * Δ).trace -
          RCLike.re ((A + ((1 - t) • Q₁ + t • Q₂))⁻¹ * Δ *
            (A + ((1 - t) • Q₁ + t • Q₂))⁻¹ * Δ).trace := by
      rw [Function.iterate_succ_apply', Function.iterate_one]
      exact ((hg_deriv t ht).2.congr_of_eventuallyEq hev).deriv
    rw [hderiv2, re_trace_mul_sub_mul_eq]
    obtain ⟨hQt, hAQt⟩ := hpd t (Ioo_subset_Icc_self ht)
    have hP_pd : (((1 - t) • Q₁ + t • Q₂)⁻¹ - (A + ((1 - t) • Q₁ + t • Q₂))⁻¹).PosDef :=
      posDef_inv_sub_add_inv hA hQt
    exact add_pos_of_pos_of_nonneg
      (re_trace_mul_pos_of_posDef hP_pd hQt.inv hΔ hΔ0)
      (re_trace_mul_nonneg_of_posSemidef hP_pd.posSemidef
        (by simpa only [hΔ.eq] using hAQt.inv.posSemidef.conjTranspose_mul_mul_same Δ))
  have hseg := hsc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_ne_one
    ha hb hab
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero, one_smul, zero_smul,
    add_zero, sub_self] using hseg

/-- Explicit convex-combination inequality for `Matrix.relativeLogReDet` when `A.PosSemidef`. -/
theorem relativeLogReDet_convex_combination_le {A Q₁ Q₂ : Matrix ι ι 𝕜} (hA : A.PosSemidef)
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    relativeLogReDet A (a • Q₁ + b • Q₂) ≤
      a * relativeLogReDet A Q₁ + b * relativeLogReDet A Q₂ :=
  (convexOn_relativeLogReDet hA).2 hQ₁ hQ₂ ha hb hab

/-- Strict convex-combination inequality for `Matrix.relativeLogReDet` when `A.PosDef` and
`Q₁ ≠ Q₂`. -/
theorem relativeLogReDet_convex_combination_lt {A Q₁ Q₂ : Matrix ι ι 𝕜} (hA : A.PosDef)
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) (hne : Q₁ ≠ Q₂) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    relativeLogReDet A (a • Q₁ + b • Q₂) <
      a * relativeLogReDet A Q₁ + b * relativeLogReDet A Q₂ :=
  (strictConvexOn_relativeLogReDet hA).2 hQ₁ hQ₂ hne ha hb hab

end RelativeLogReDet

/-! ### Concrete Complex `2 × 2` Non-Vacuity and Sharpness Witnesses -/

section HermitianLogDetTangentWitnesses

private lemma complex_one_add_vecMulVec_ne_of_im (u v : Matrix (Fin 2) (Fin 2) ℂ)
    (h01 : u = 1 + vecMulVec ![1, -Complex.I] (star ![1, -Complex.I]))
    (h02 : v = 1 + vecMulVec ![1, Complex.I] (star ![1, Complex.I])) : u ≠ v := fun h ↦ by
  have he : u 0 1 = v 0 1 := congrFun (congrFun h 0) 1
  simp only [h01, h02, Matrix.add_apply, one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    vecMulVec_apply, zero_add, Matrix.cons_val_zero, Pi.star_apply, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Complex.star_def, Complex.conj_I, map_neg, one_mul,
    neg_neg] at he
  exact absurd (congrArg Complex.im he) (by norm_num)

/-- Non-diagonal complex `2 × 2` Hermitian positive-definite non-vacuity, equality, strict
tangent, and negative log-det strict convexity witness. -/
theorem log_re_det_tangent_witness_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      1 + vecMulVec ![1, -Complex.I] (star ![1, -Complex.I])
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      1 + vecMulVec ![1, Complex.I] (star ![1, Complex.I])
    A.PosDef ∧ B.PosDef ∧ A ≠ B ∧ A 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧
      Real.log (Complex.re A.det) =
        Real.log (Complex.re A.det) + Complex.re (A⁻¹ * A).trace - 2 ∧
      Real.log (Complex.re B.det) <
        Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace ∧
      -Real.log (Complex.re ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B).det) <
        (1 / 2 : ℝ) * (-Real.log (Complex.re A.det)) +
          (1 / 2 : ℝ) * (-Real.log (Complex.re B.det)) := by
  intro A B
  have hA : A.PosDef := PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star _)
  have hB : B.PosDef := PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star _)
  have hA01 : A 0 1 ≠ 0 := by
    simp only [A, Matrix.add_apply, one_apply_ne (by decide : (0 : Fin 2) ≠ 1), vecMulVec_apply]
    simp
  have hB01 : B 0 1 ≠ 0 := by
    simp only [B, Matrix.add_apply, one_apply_ne (by decide : (0 : Fin 2) ≠ 1), vecMulVec_apply]
    simp
  have hne : A ≠ B := complex_one_add_vecMulVec_ne_of_im A B rfl rfl
  have heq : Real.log (Complex.re A.det) =
      Real.log (Complex.re A.det) + Complex.re (A⁻¹ * A).trace - 2 := by
    simpa using (log_re_det_eq_add_re_trace_inv_mul_sub_card_iff hA hA).mpr rfl
  exact ⟨hA, hB, hne, hA01, hB01, heq, log_re_det_lt_add_re_trace_mul_sub hA hB hne,
    neg_log_re_det_convex_combination_lt hA hB hne (by norm_num) (by norm_num) (by norm_num)⟩

/-- Sharpness witness for `B.PosDef` in `log_re_det_le_add_re_trace_mul_sub`: at `A = 1` and the
nonzero rank-one singular PSD matrix `B = diag(1, 0)`, totalized `Real.log 0 = 0` exceeds
`Real.log 1 + Re tr (B - 1) = -1`. -/
theorem not_log_re_det_le_add_re_trace_mul_sub_of_singular_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, 0]
    A.PosDef ∧ B.PosSemidef ∧ ¬ B.PosDef ∧ B ≠ 0 ∧
      ¬ (Real.log (Complex.re B.det) ≤
          Real.log (Complex.re A.det) + Complex.re (A⁻¹ * (B - A)).trace) := by
  intro A B
  have hBpsd : B.PosSemidef := by rw [posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hBnpd : ¬ B.PosDef := by rw [posDef_diagonal_iff]; push Not; exact ⟨1, by norm_num⟩
  have hB0 : B ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [B] at h00
  refine ⟨PosDef.one, hBpsd, hBnpd, hB0, ?_⟩; simp [A, B, trace_diagonal]

/-- Boundary sharpness witness: `relativeLogReDet 0` is identically zero and therefore not
strictly convex on `{Q : Matrix (Fin 2) (Fin 2) ℂ | Q.PosDef}`. -/
theorem not_strictConvexOn_relativeLogReDet_zero_finTwo :
    ¬ StrictConvexOn ℝ {Q : Matrix (Fin 2) (Fin 2) ℂ | Q.PosDef} (relativeLogReDet 0) := by
  intro hsc
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosDef := PosDef.one
  have h2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef := PosDef.one.smul (by norm_num)
  have hne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro h; have h00 := congrFun (congrFun h 0) 0; norm_num [Complex.real_smul] at h00
  have hlt := hsc.2 h1 h2 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp at hlt

/-- Non-diagonal complex `2 × 2` witness for `relativeLogReDet`: convexity for singular
rank-one PSD `A` and strict convexity for PD `A' = 1 + A`. -/
theorem relativeLogReDet_witness_finTwo :
    let A : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec ![1, Complex.I] (star ![1, Complex.I])
    let A' : Matrix (Fin 2) (Fin 2) ℂ := 1 + A
    let Q₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      1 + vecMulVec ![1, -Complex.I] (star ![1, -Complex.I])
    let Q₂ : Matrix (Fin 2) (Fin 2) ℂ := 1 + A
    A.PosSemidef ∧ ¬ A.PosDef ∧ A 0 1 ≠ 0 ∧ A'.PosDef ∧ Q₁.PosDef ∧ Q₂.PosDef ∧ Q₁ ≠ Q₂ ∧
      0 ≤ relativeLogReDet A Q₁ ∧
      relativeLogReDet A Q₁ ≤ Complex.re (Q₁⁻¹ * A).trace ∧
      relativeLogReDet A ((1 / 2 : ℝ) • Q₁ + (1 / 2 : ℝ) • Q₂) ≤
        (1 / 2 : ℝ) * relativeLogReDet A Q₁ + (1 / 2 : ℝ) * relativeLogReDet A Q₂ ∧
      0 < relativeLogReDet A' Q₁ ∧
      relativeLogReDet A' ((1 / 2 : ℝ) • Q₁ + (1 / 2 : ℝ) • Q₂) <
        (1 / 2 : ℝ) * relativeLogReDet A' Q₁ + (1 / 2 : ℝ) * relativeLogReDet A' Q₂ := by
  intro A A' Q₁ Q₂
  have hA : A.PosSemidef := posSemidef_vecMulVec_self_star _
  have hA_det : A.det = 0 := by rw [det_fin_two]; simp only [A, vecMulVec_apply]; simp
  have hAnpd : ¬ A.PosDef := fun h ↦ by
    have hpos := PaperLib.Matrix.PosDef.re_det_pos h
    rw [hA_det, map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hA01 : A 0 1 ≠ 0 := by simp only [A, vecMulVec_apply]; simp
  have hA' : A'.PosDef := PosDef.one.add_posSemidef hA
  have hQ₁ : Q₁.PosDef := PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star _)
  have hQ₂ : Q₂.PosDef := hA'
  have hne : Q₁ ≠ Q₂ := complex_one_add_vecMulVec_ne_of_im Q₁ Q₂ rfl rfl
  exact ⟨hA, hAnpd, hA01, hA', hQ₁, hQ₂, hne,
    relativeLogReDet_nonneg_of_posSemidef hA hQ₁,
    relativeLogReDet_le_re_trace_inv_mul hA hQ₁,
    relativeLogReDet_convex_combination_le hA hQ₁ hQ₂ (by norm_num) (by norm_num) (by norm_num),
    relativeLogReDet_pos_of_posDef hA' hQ₁,
    relativeLogReDet_convex_combination_lt hA' hQ₁ hQ₂ hne (by norm_num) (by norm_num)
      (by norm_num)⟩

end HermitianLogDetTangentWitnesses

end Matrix
