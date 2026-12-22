module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Matrix.LogDet

/-!
# Log-Determinant Strict Concavity and Block Positive-Semidefinite Norm Bounds

This module packages dot-notation APIs for the first-order tangent inequality, equality locus, and
strict concavity of `A ↦ Real.log A.det` on real positive-definite matrices, together with block
Frobenius and `L²`-operator norm bounds for positive-semidefinite block matrices.

## Main declarations

* `Matrix.PosDef.logDet_sub_le_trace_inv_mul`: the first-order log-determinant tangent bound
  `Real.log C.det - Real.log C₀.det ≤ (C₀⁻¹ * (C - C₀)).trace` for positive-definite `C₀, C`.
* `Matrix.PosDef.logDet_sub_eq_trace_inv_mul_iff`: equality in the first-order tangent bound holds
  if and only if `C = C₀`.
* `Matrix.PosDef.strictConcave_logDet`: strict concavity of `M ↦ Real.log M.det` along nontrivial
  convex combinations `(1 - t) • M₀ + t • M₁` (`0 < t < 1`, `M₀ ≠ M₁`) of positive-definite
  matrices.
* `Matrix.PosSemidef.frobeniusNorm_submatrix_le`: off-diagonal block Frobenius norm bound
  `Real.sqrt (∑ a, ∑ b, (C.submatrix (Prod.mk i) (Prod.mk j) a b) ^ 2) ≤
    Real.sqrt (‖C.submatrix (Prod.mk i) (Prod.mk i)‖ *
      (C.submatrix (Prod.mk j) (Prod.mk j)).trace)`.
* `Matrix.PosSemidef.opNorm_submatrix_le`: off-diagonal block `L²`-operator norm bound
  `‖C.submatrix (Prod.mk i) (Prod.mk j)‖ ≤
    Real.sqrt (‖C.submatrix (Prod.mk i) (Prod.mk i)‖ *
      ‖C.submatrix (Prod.mk j) (Prod.mk j)‖)`.
* `Matrix.PosSemidef.opNorm_block_le_card_mul_max`: total `L²`-operator norm bound
  `‖C‖ ≤ (Fintype.card ι : ℝ) * M` for a positive-semidefinite block matrix whose diagonal
  blocks have operator norm at most `M`.

## References

* Ulysse Naepels, Paul Freulon, Victor M. Panaretos, *Graphical Modeling from Marginal
  Information via Optimal Transport*, arXiv:2610.40070 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

/-! ### Log-Determinant Tangent Inequality and Strict Concavity -/

section LogDetConcavity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- First-order tangent upper bound for `log det` on real positive-definite matrices:
`Real.log C.det - Real.log C₀.det ≤ (C₀⁻¹ * (C - C₀)).trace`. -/
theorem PosDef.logDet_sub_le_trace_inv_mul {C₀ C : Matrix ι ι ℝ}
    (hC₀ : C₀.PosDef) (hC : C.PosDef) :
    Real.log C.det - Real.log C₀.det ≤ (C₀⁻¹ * (C - C₀)).trace :=
  sub_le_iff_le_add'.mpr (log_det_le_add_trace_mul_sub hC₀ hC)

/-- Equality in the first-order log-determinant tangent inequality holds if and only if
`C = C₀`. -/
theorem PosDef.logDet_sub_eq_trace_inv_mul_iff {C₀ C : Matrix ι ι ℝ}
    (hC₀ : C₀.PosDef) (hC : C.PosDef) :
    Real.log C.det - Real.log C₀.det = (C₀⁻¹ * (C - C₀)).trace ↔ C = C₀ := by
  rw [sub_eq_iff_eq_add', log_det_eq_add_trace_mul_sub_iff hC₀ hC, eq_comm]

/-- Strict concavity of `M ↦ Real.log M.det` for distinct real positive-definite matrices
`M₀ ≠ M₁` and `0 < t < 1`. -/
theorem PosDef.strictConcave_logDet {M₀ M₁ : Matrix ι ι ℝ}
    (hM₀ : M₀.PosDef) (hM₁ : M₁.PosDef) (hne : M₀ ≠ M₁) {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    (1 - t) * Real.log M₀.det + t * Real.log M₁.det <
      Real.log ((1 - t) • M₀ + t • M₁).det :=
  log_det_convex_combination_gt hM₀ hM₁ hne (sub_pos.mpr ht₁) ht₀ (sub_add_cancel 1 t)

end LogDetConcavity

/-! ### Block Positive-Semidefinite Norm Inequalities -/

section BlockPosSemidef

private lemma dotProduct_mulVec_comm_of_isHermitian {n : Type*} [Fintype n]
    {C : Matrix n n ℝ} (hC : C.IsHermitian) (u v : n → ℝ) :
    v ⬝ᵥ (C *ᵥ u) = u ⬝ᵥ (C *ᵥ v) := by
  have hsymm : Cᵀ = C := hC.eq
  calc v ⬝ᵥ (C *ᵥ u) = (v ᵥ* C) ⬝ᵥ u := dotProduct_mulVec v C u
    _ = (Cᵀ *ᵥ v) ⬝ᵥ u := by rw [mulVec_transpose]
    _ = (C *ᵥ v) ⬝ᵥ u := by rw [hsymm]
    _ = u ⬝ᵥ (C *ᵥ v) := dotProduct_comm _ _

private lemma dotProduct_mulVec_sq_le_of_posSemidef {n : Type*} [Fintype n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) (u v : n → ℝ) :
    (u ⬝ᵥ (C *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ (C *ᵥ u)) * (v ⬝ᵥ (C *ᵥ v)) := by
  set a : ℝ := v ⬝ᵥ (C *ᵥ v)
  set b : ℝ := u ⬝ᵥ (C *ᵥ v)
  set c : ℝ := u ⬝ᵥ (C *ᵥ u)
  have ha : 0 ≤ a := hC.dotProduct_mulVec_nonneg v
  have hc : 0 ≤ c := hC.dotProduct_mulVec_nonneg u
  have hquad (t : ℝ) : 0 ≤ a * t ^ 2 + (2 * b) * t + c := by
    have h0 : 0 ≤ (u + t • v) ⬝ᵥ (C *ᵥ (u + t • v)) := hC.dotProduct_mulVec_nonneg (u + t • v)
    have hexp : (u + t • v) ⬝ᵥ (C *ᵥ (u + t • v)) = a * t ^ 2 + (2 * b) * t + c := by
      rw [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        dotProduct_mulVec_comm_of_isHermitian hC.isHermitian u v]
      dsimp only [a, b, c, smul_eq_mul]
      ring
    linarith
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hb0 : b = 0 := by
      by_contra hbne
      have hneg := hquad (-(c + 1) / (2 * b))
      rw [← ha0, zero_mul, zero_add] at hneg
      have hcancel : (2 * b) * (-(c + 1) / (2 * b)) = -(c + 1) :=
        mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hbne)
      linarith
    rw [hb0, ← ha0]
    norm_num
  · have hmin := hquad (-b / a)
    have h1 : a * (-b / a) ^ 2 + (2 * b) * (-b / a) + c = c - b ^ 2 / a := by
      field_simp [hapos.ne']
      ring
    rw [h1, sub_nonneg, div_le_iff₀ hapos] at hmin
    linarith

private lemma dotProduct_mulVec_le_opNorm_mul_sum_sq {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (x : m → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ ‖A‖ * ∑ a, (x a) ^ 2 := by
  let xe : EuclideanSpace ℝ m := WithLp.toLp 2 x
  let ye : EuclideanSpace ℝ m := WithLp.toLp 2 (A *ᵥ x)
  have hinner : x ⬝ᵥ (A *ᵥ x) = @inner ℝ (EuclideanSpace ℝ m) _ xe ye := by
    rw [PiLp.inner_apply]
    simp only [xe, ye, RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hnorm_xe : ‖xe‖ ^ 2 = ∑ a, (x a) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [xe, Real.norm_eq_abs, sq_abs]
  have hmul : ‖ye‖ ≤ ‖A‖ * ‖xe‖ := Matrix.l2_opNorm_mulVec A xe
  calc x ⬝ᵥ (A *ᵥ x) = @inner ℝ (EuclideanSpace ℝ m) _ xe ye := hinner
    _ ≤ ‖xe‖ * ‖ye‖ := real_inner_le_norm xe ye
    _ ≤ ‖xe‖ * (‖A‖ * ‖xe‖) := mul_le_mul_of_nonneg_left hmul (norm_nonneg xe)
    _ = ‖A‖ * ‖xe‖ ^ 2 := by ring
    _ = ‖A‖ * ∑ a, (x a) ^ 2 := by rw [hnorm_xe]

private noncomputable def blockEmbed {ι κ : Type*} (i : ι) (x : κ → ℝ) : ι × κ → ℝ := by
  classical
  exact fun p ↦ if p.1 = i then x p.2 else 0

private lemma dotProduct_mulVec_blockEmbed {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : Matrix (ι × κ) (ι × κ) ℝ) (i j : ι) (x y : κ → ℝ) :
    blockEmbed i x ⬝ᵥ (C *ᵥ blockEmbed j y) =
      x ⬝ᵥ ((C.submatrix (Prod.mk i) (Prod.mk j)) *ᵥ y) := by
  classical
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, blockEmbed, submatrix_apply]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  · intro i' _ hi'; simp [hi']
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma opNorm_le_of_dotProduct_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) {R : ℝ} (hR : 0 ≤ R)
    (hquad : ∀ x : n → ℝ, x ⬝ᵥ (C *ᵥ x) ≤ R * ∑ p, (x p) ^ 2) :
    ‖C‖ ≤ R := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun y ↦ ?_
  set x : n → ℝ := C *ᵥ y.ofLp
  let z : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hnorm_y : ‖y‖ ^ 2 = ∑ p, (y.ofLp p) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_z : ‖z‖ ^ 2 = ∑ p, (x p) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [z, Real.norm_eq_abs, sq_abs]
  change ‖z‖ ≤ R * ‖y‖
  rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
  · rw [← hz0]; exact mul_nonneg hR (norm_nonneg y)
  · have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzpos
    have hzx : ‖z‖ ^ 2 = x ⬝ᵥ (C *ᵥ y.ofLp) := by
      rw [hnorm_z]
      simp only [dotProduct, x, sq]
    have hcs := dotProduct_mulVec_sq_le_of_posSemidef hC x y.ofLp
    have hqx := (hquad x).trans_eq (by rw [← hnorm_z])
    have hqy := (hquad y.ofLp).trans_eq (by rw [← hnorm_y])
    have h4 : (‖z‖ ^ 2) ^ 2 ≤ (R * ‖z‖ ^ 2) * (R * ‖y‖ ^ 2) := by
      calc (‖z‖ ^ 2) ^ 2 = (x ⬝ᵥ (C *ᵥ y.ofLp)) ^ 2 := by rw [hzx]
        _ ≤ (x ⬝ᵥ (C *ᵥ x)) * (y.ofLp ⬝ᵥ (C *ᵥ y.ofLp)) := hcs
        _ ≤ (R * ‖z‖ ^ 2) * (R * ‖y‖ ^ 2) :=
          mul_le_mul hqx hqy (hC.dotProduct_mulVec_nonneg y.ofLp)
            (mul_nonneg hR (sq_nonneg ‖z‖))
    have hR_alg : (R * ‖z‖ ^ 2) * (R * ‖y‖ ^ 2) = (R * ‖y‖) ^ 2 * ‖z‖ ^ 2 := by ring
    have h2 : ‖z‖ ^ 2 ≤ (R * ‖y‖) ^ 2 := by
      have h4' : ‖z‖ ^ 2 * ‖z‖ ^ 2 ≤ (R * ‖y‖) ^ 2 * ‖z‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_right h4' hz_sq_pos
    nlinarith [norm_nonneg z, mul_nonneg hR (norm_nonneg y)]

/-- Off-diagonal block Frobenius norm bound for a positive-semidefinite block matrix `C`:
`Real.sqrt (∑ a, ∑ b, (C.submatrix (Prod.mk i) (Prod.mk j) a b) ^ 2) ≤
  Real.sqrt (‖C.submatrix (Prod.mk i) (Prod.mk i)‖ *
    (C.submatrix (Prod.mk j) (Prod.mk j)).trace)`. -/
theorem PosSemidef.frobeniusNorm_submatrix_le {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix (ι × κ) (ι × κ) ℝ} (hC : C.PosSemidef) (i j : ι) :
    Real.sqrt (∑ a, ∑ b, (C.submatrix (Prod.mk i) (Prod.mk j) a b) ^ 2) ≤
      Real.sqrt (‖C.submatrix (Prod.mk i) (Prod.mk i)‖ *
        (C.submatrix (Prod.mk j) (Prod.mk j)).trace) := by
  refine Real.sqrt_le_sqrt ?_
  let idx : Fin 2 × κ → ι × κ := fun p ↦ (if p.1 = 0 then i else j, p.2)
  let C2 : Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ := C.submatrix idx idx
  have hC2 : C2.PosSemidef := hC.submatrix idx
  set Cij : Matrix κ κ ℝ := C.submatrix (Prod.mk i) (Prod.mk j)
  set Cii : Matrix κ κ ℝ := C.submatrix (Prod.mk i) (Prod.mk i)
  set Cjj : Matrix κ κ ℝ := C.submatrix (Prod.mk j) (Prod.mk j)
  have hCjj_psd : Cjj.PosSemidef := hC.submatrix (Prod.mk j)
  have hcol (b : κ) : ∑ a, (Cij a b) ^ 2 ≤ ‖Cii‖ * Cjj b b := by
    let xb : κ → ℝ := fun a ↦ Cij a b
    let eb : κ → ℝ := Pi.single b 1
    set sb : ℝ := ∑ a, (xb a) ^ 2
    have heb_dot : eb ⬝ᵥ (Cjj *ᵥ eb) = Cjj b b := by
      simp [eb, dotProduct, mulVec, Pi.single_apply]
    have hCjj_bb : 0 ≤ Cjj b b := by
      rw [← heb_dot]
      exact hCjj_psd.dotProduct_mulVec_nonneg eb
    have hsb_nonneg : 0 ≤ sb := Finset.sum_nonneg fun a _ ↦ sq_nonneg (xb a)
    rcases eq_or_lt_of_le hsb_nonneg with hsb0 | hsbpos
    · rw [← hsb0]; exact mul_nonneg (norm_nonneg Cii) hCjj_bb
    · have hmul_eb : Cij *ᵥ eb = xb := by
        ext a
        simp [eb, xb, mulVec]
      have hxb_dot : xb ⬝ᵥ (Cij *ᵥ eb) = sb := by
        rw [hmul_eb]
        simp only [dotProduct, xb, sb, sq]
      have hcs := dotProduct_mulVec_sq_le_of_posSemidef hC2 (blockEmbed 0 xb) (blockEmbed 1 eb)
      rw [dotProduct_mulVec_blockEmbed, dotProduct_mulVec_blockEmbed,
        dotProduct_mulVec_blockEmbed] at hcs
      have h01 : C2.submatrix (Prod.mk (0 : Fin 2)) (Prod.mk (1 : Fin 2)) = Cij := by
        ext a b'; simp [C2, Cij, idx]
      have h00 : C2.submatrix (Prod.mk (0 : Fin 2)) (Prod.mk (0 : Fin 2)) = Cii := by
        ext a b'; simp [C2, Cii, idx]
      have h11 : C2.submatrix (Prod.mk (1 : Fin 2)) (Prod.mk (1 : Fin 2)) = Cjj := by
        ext a b'; simp [C2, Cjj, idx]
      rw [h01, h00, h11, hxb_dot, heb_dot] at hcs
      have hii := dotProduct_mulVec_le_opNorm_mul_sum_sq Cii xb
      have hsq : sb * sb ≤ (‖Cii‖ * Cjj b b) * sb := by
        calc sb * sb = sb ^ 2 := by ring
          _ ≤ (xb ⬝ᵥ (Cii *ᵥ xb)) * Cjj b b := hcs
          _ ≤ (‖Cii‖ * sb) * Cjj b b :=
            mul_le_mul_of_nonneg_right hii hCjj_bb
          _ = (‖Cii‖ * Cjj b b) * sb := by ring
      exact le_of_mul_le_mul_right hsq hsbpos
  calc ∑ a, ∑ b, (Cij a b) ^ 2 = ∑ b, ∑ a, (Cij a b) ^ 2 := Finset.sum_comm
    _ ≤ ∑ b, ‖Cii‖ * Cjj b b := Finset.sum_le_sum fun b _ ↦ hcol b
    _ = ‖Cii‖ * Cjj.trace := by rw [← Finset.mul_sum, Matrix.trace]; rfl

/-- Off-diagonal block `L²`-operator norm bound for a positive-semidefinite block matrix `C`:
`‖C.submatrix (Prod.mk i) (Prod.mk j)‖ ≤
  Real.sqrt (‖C.submatrix (Prod.mk i) (Prod.mk i)‖ *
    ‖C.submatrix (Prod.mk j) (Prod.mk j)‖)`. -/
theorem PosSemidef.opNorm_submatrix_le {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    {C : Matrix (ι × κ) (ι × κ) ℝ} (hC : C.PosSemidef) (i j : ι) :
    ‖C.submatrix (Prod.mk i) (Prod.mk j)‖ ≤
      Real.sqrt (‖C.submatrix (Prod.mk i) (Prod.mk i)‖ *
        ‖C.submatrix (Prod.mk j) (Prod.mk j)‖) := by
  let idx : Fin 2 × κ → ι × κ := fun p ↦ (if p.1 = 0 then i else j, p.2)
  let C2 : Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ := C.submatrix idx idx
  have hC2 : C2.PosSemidef := hC.submatrix idx
  set Cij : Matrix κ κ ℝ := C.submatrix (Prod.mk i) (Prod.mk j)
  set Cii : Matrix κ κ ℝ := C.submatrix (Prod.mk i) (Prod.mk i)
  set Cjj : Matrix κ κ ℝ := C.submatrix (Prod.mk j) (Prod.mk j)
  set R : ℝ := Real.sqrt (‖Cii‖ * ‖Cjj‖)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun y ↦ ?_
  set x : κ → ℝ := Cij *ᵥ y.ofLp
  let z : EuclideanSpace ℝ κ := WithLp.toLp 2 x
  have hnorm_y : ‖y‖ ^ 2 = ∑ b, (y.ofLp b) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm_z : ‖z‖ ^ 2 = ∑ a, (x a) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [z, Real.norm_eq_abs, sq_abs]
  change ‖z‖ ≤ R * ‖y‖
  rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
  · rw [← hz0]; exact mul_nonneg hR (norm_nonneg y)
  · have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hzpos
    have hzx : ‖z‖ ^ 2 = x ⬝ᵥ (Cij *ᵥ y.ofLp) := by
      rw [hnorm_z]
      simp only [dotProduct, x, sq]
    have hcs := dotProduct_mulVec_sq_le_of_posSemidef hC2 (blockEmbed 0 x) (blockEmbed 1 y.ofLp)
    rw [dotProduct_mulVec_blockEmbed, dotProduct_mulVec_blockEmbed,
      dotProduct_mulVec_blockEmbed] at hcs
    have h01 : C2.submatrix (Prod.mk (0 : Fin 2)) (Prod.mk (1 : Fin 2)) = Cij := by
      ext a b'; simp [C2, Cij, idx]
    have h00 : C2.submatrix (Prod.mk (0 : Fin 2)) (Prod.mk (0 : Fin 2)) = Cii := by
      ext a b'; simp [C2, Cii, idx]
    have h11 : C2.submatrix (Prod.mk (1 : Fin 2)) (Prod.mk (1 : Fin 2)) = Cjj := by
      ext a b'; simp [C2, Cjj, idx]
    rw [h01, h00, h11] at hcs
    have hCjj_psd : Cjj.PosSemidef := hC.submatrix (Prod.mk j)
    have hii := (dotProduct_mulVec_le_opNorm_mul_sum_sq Cii x).trans_eq (by rw [← hnorm_z])
    have hjj := (dotProduct_mulVec_le_opNorm_mul_sum_sq Cjj y.ofLp).trans_eq (by rw [← hnorm_y])
    have h4 : (‖z‖ ^ 2) ^ 2 ≤ (‖Cii‖ * ‖z‖ ^ 2) * (‖Cjj‖ * ‖y‖ ^ 2) := by
      calc (‖z‖ ^ 2) ^ 2 = (x ⬝ᵥ (Cij *ᵥ y.ofLp)) ^ 2 := by rw [hzx]
        _ ≤ (x ⬝ᵥ (Cii *ᵥ x)) * (y.ofLp ⬝ᵥ (Cjj *ᵥ y.ofLp)) := hcs
        _ ≤ (‖Cii‖ * ‖z‖ ^ 2) * (‖Cjj‖ * ‖y‖ ^ 2) :=
          mul_le_mul hii hjj (hCjj_psd.dotProduct_mulVec_nonneg y.ofLp)
            (mul_nonneg (norm_nonneg Cii) (sq_nonneg ‖z‖))
    have hR_sq : R ^ 2 = ‖Cii‖ * ‖Cjj‖ :=
      Real.sq_sqrt (mul_nonneg (norm_nonneg Cii) (norm_nonneg Cjj))
    have h2 : ‖z‖ ^ 2 ≤ (R * ‖y‖) ^ 2 := by
      have h4' : ‖z‖ ^ 2 * ‖z‖ ^ 2 ≤ (R * ‖y‖) ^ 2 * ‖z‖ ^ 2 := by
        calc ‖z‖ ^ 2 * ‖z‖ ^ 2 = (‖z‖ ^ 2) ^ 2 := by ring
          _ ≤ (‖Cii‖ * ‖z‖ ^ 2) * (‖Cjj‖ * ‖y‖ ^ 2) := h4
          _ = (R ^ 2 * ‖y‖ ^ 2) * ‖z‖ ^ 2 := by rw [hR_sq]; ring
          _ = (R * ‖y‖) ^ 2 * ‖z‖ ^ 2 := by ring
      exact le_of_mul_le_mul_right h4' hz_sq_pos
    nlinarith [norm_nonneg z, mul_nonneg hR (norm_nonneg y)]

/-- Total `L²`-operator norm bound for a positive-semidefinite block matrix in terms of a
uniform upper bound `M` on the diagonal-block operator norms:
`‖C‖ ≤ (Fintype.card ι : ℝ) * M`. -/
theorem PosSemidef.opNorm_block_le_card_mul_max {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {C : Matrix (ι × κ) (ι × κ) ℝ}
    (hC : C.PosSemidef) {M : ℝ} (hM : 0 ≤ M)
    (hdiag : ∀ i : ι, ‖C.submatrix (Prod.mk i) (Prod.mk i)‖ ≤ M) :
    ‖C‖ ≤ (Fintype.card ι : ℝ) * M := by
  refine opNorm_le_of_dotProduct_mulVec_le hC (mul_nonneg (Nat.cast_nonneg _) hM) fun w ↦ ?_
  let wi : ι → κ → ℝ := fun i a ↦ w (i, a)
  have hw_decomp : w = ∑ i : ι, blockEmbed i (wi i) := by
    ext ⟨i, a⟩
    simp only [Finset.sum_apply, blockEmbed, wi]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hblock_pair (i j : ι) :
      wi i ⬝ᵥ ((C.submatrix (Prod.mk i) (Prod.mk j)) *ᵥ wi j) ≤
        (M / 2) * ((∑ a, (wi i a) ^ 2) + (∑ b, (wi j b) ^ 2)) := by
    set Cij : Matrix κ κ ℝ := C.submatrix (Prod.mk i) (Prod.mk j)
    let xi : EuclideanSpace ℝ κ := WithLp.toLp 2 (wi i)
    let yj : EuclideanSpace ℝ κ := WithLp.toLp 2 (wi j)
    let zij : EuclideanSpace ℝ κ := WithLp.toLp 2 (Cij *ᵥ wi j)
    have hinner : wi i ⬝ᵥ (Cij *ᵥ wi j) = @inner ℝ (EuclideanSpace ℝ κ) _ xi zij := by
      rw [PiLp.inner_apply]
      simp only [xi, zij, RCLike.inner_apply, conj_trivial, dotProduct]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    have hnorm_xi : ‖xi‖ ^ 2 = ∑ a, (wi i a) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [xi, Real.norm_eq_abs, sq_abs]
    have hnorm_yj : ‖yj‖ ^ 2 = ∑ b, (wi j b) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [yj, Real.norm_eq_abs, sq_abs]
    have hCij_le : ‖Cij‖ ≤ M := by
      refine (hC.opNorm_submatrix_le i j).trans ?_
      rw [← Real.sqrt_mul_self hM]
      exact Real.sqrt_le_sqrt
        (mul_le_mul (hdiag i) (hdiag j) (norm_nonneg _) hM)
    have hmul : ‖zij‖ ≤ M * ‖yj‖ :=
      (Matrix.l2_opNorm_mulVec Cij yj).trans
        (mul_le_mul_of_nonneg_right hCij_le (norm_nonneg yj))
    have h2 : 2 * (‖xi‖ * ‖yj‖) ≤ ‖xi‖ ^ 2 + ‖yj‖ ^ 2 := by
      linarith [two_mul_le_add_sq ‖xi‖ ‖yj‖]
    calc wi i ⬝ᵥ (Cij *ᵥ wi j) = @inner ℝ (EuclideanSpace ℝ κ) _ xi zij := hinner
      _ ≤ ‖xi‖ * ‖zij‖ := real_inner_le_norm xi zij
      _ ≤ ‖xi‖ * (M * ‖yj‖) := mul_le_mul_of_nonneg_left hmul (norm_nonneg xi)
      _ = (M / 2) * (2 * (‖xi‖ * ‖yj‖)) := by ring
      _ ≤ (M / 2) * (‖xi‖ ^ 2 + ‖yj‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hM zero_le_two)
      _ = (M / 2) * ((∑ a, (wi i a) ^ 2) + (∑ b, (wi j b) ^ 2)) := by
        rw [hnorm_xi, hnorm_yj]
  calc w ⬝ᵥ (C *ᵥ w)
      = (∑ i : ι, blockEmbed i (wi i)) ⬝ᵥ (C *ᵥ ∑ j : ι, blockEmbed j (wi j)) := by
        conv_lhs => rw [hw_decomp]
    _ = ∑ i : ι, ∑ j : ι, blockEmbed i (wi i) ⬝ᵥ (C *ᵥ blockEmbed j (wi j)) := by
        simp only [mulVec_sum, sum_dotProduct, dotProduct_sum]
        exact Finset.sum_comm
    _ = ∑ i : ι, ∑ j : ι, wi i ⬝ᵥ ((C.submatrix (Prod.mk i) (Prod.mk j)) *ᵥ wi j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        exact dotProduct_mulVec_blockEmbed C i j (wi i) (wi j)
    _ ≤ ∑ i : ι, ∑ j : ι, (M / 2) * ((∑ a, (wi i a) ^ 2) + (∑ b, (wi j b) ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hblock_pair i j
    _ = ((Fintype.card ι : ℝ) * M) * ∑ i : ι, ∑ a : κ, (wi i a) ^ 2 := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
    _ = ((Fintype.card ι : ℝ) * M) * ∑ p : ι × κ, (w p) ^ 2 := by
        rw [Fintype.sum_prod_type]

end BlockPosSemidef

end Matrix
