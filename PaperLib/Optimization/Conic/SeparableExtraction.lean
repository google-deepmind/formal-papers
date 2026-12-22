/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.SeparableMatrix

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank-One Extraction and Kronecker Factorization for Symmetric Separable Matrices

This module proves rank-one positive semidefinite outer-product factorization in
`Matrix.SymmFrobenius`, establishes the Kronecker rank-one characterization
(`Matrix.exists_kronOuterVec_of_biquadGramLM_rank_eq_one` and
`Matrix.exists_unit_kronOuterVec_of_biquadGramLM_rank_eq_one`) for moment matrices `G[y]` with
`rank G[y] = 1`, and gives the constructive block-column extraction formula
(`Matrix.extractRankOneLeft`, `Matrix.extractRankOneRight`) recovering unit factors `(a*, b*)`
from any nonzero diagonal block `(B_{i* i*})_{j* j*} ≠ 0`.

## Main declarations

- `Matrix.posSemidef_sq_le_diag_mul_diag`, `Matrix.posSemidef_row_eq_zero_of_diag_eq_zero`.
- `Matrix.SymmFrobenius.outerSelf_eq_outerSelf_iff`,
  `Matrix.SymmFrobenius.exists_outerSelf_of_posSemidef_rank_eq_one`.
- `Matrix.kronecker_toMatrix_outerSelf`, `Matrix.exists_kronOuterVec_of_biquadGramLM_rank_eq_one`,
  `Matrix.exists_unit_kronOuterVec_of_biquadGramLM_rank_eq_one`.
- `Matrix.extractRankOneLeft`, `Matrix.extractRankOneRight`, `Matrix.extractRankOne_spec`,
  `Matrix.exists_nonzero_diag_block_of_biquadGramLM_trace_eq_one`.
- Non-separable `Fin 2 × Fin 2` rank-1 trace-1 sharpness counterexample
  (`Matrix.exists_posSemidef_rank_one_trace_one_not_kronecker`).

## References

* Jiawang Nie, Xindong Tang, Jinling Zhou, *Robust Completion for Rank-1 Tensors with Noises*,
  arXiv:2504.00398 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Kronecker

namespace Matrix

/-! ### 1. Positive Semidefinite Minor Bounds and Rank-One Symmetric Factorization -/

section PsdRankOne

private lemma single_dotProduct_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (i j : ι) :
    Pi.single i (1 : ℝ) ⬝ᵥ (X *ᵥ Pi.single j 1) = X i j := by
  rw [Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]

/-- Minor `2 × 2` determinant inequality `X i j ^ 2 ≤ X i i * X j j` for every real positive
semidefinite matrix. -/
theorem posSemidef_sq_le_diag_mul_diag {ι : Type*} [Finite ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (i j : ι) : X i j ^ 2 ≤ X i i * X j j := by
  classical
  let _ := Fintype.ofFinite ι
  have hsym : X j i = X i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hX.isHermitian i) j
  have hii : 0 ≤ X i i := by
    simpa only [star_trivial, single_dotProduct_single] using
      hX.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  have hjj : 0 ≤ X j j := by
    simpa only [star_trivial, single_dotProduct_single] using
      hX.dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))
  have hquad (t : ℝ) : 0 ≤ X i i + 2 * t * X i j + t ^ 2 * X j j := by
    have h := hX.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + t • Pi.single j 1)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul, single_dotProduct_single,
      hsym] at h
    linarith
  rcases hjj.eq_or_lt with hj0 | hjpos
  · have hij0 : X i j = 0 := by
      by_contra hne
      have hneg := hquad (-(X i i + 1) / (2 * X i j))
      have hmul : 2 * (-(X i i + 1) / (2 * X i j)) * X i j = -(X i i + 1) := by field_simp
      rw [← hj0, mul_zero, add_zero, hmul] at hneg
      linarith
    rw [hij0, ← hj0]; norm_num
  · have hspec := hquad (-X i j / X j j)
    have hmul : X j j * (X i i + 2 * (-X i j / X j j) * X i j + (-X i j / X j j) ^ 2 * X j j) =
        X i i * X j j - X i j ^ 2 := by
      field_simp; ring
    have hprod : 0 ≤ X i i * X j j - X i j ^ 2 := hmul ▸ mul_nonneg hjpos.le hspec
    linarith

/-- If a diagonal entry of a real positive semidefinite matrix vanishes, then its entire row and
column vanish. -/
theorem posSemidef_row_eq_zero_of_diag_eq_zero {ι : Type*} [Finite ι] {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) {i : ι} (hi : X i i = 0) (j : ι) : X i j = 0 ∧ X j i = 0 := by
  have hle := posSemidef_sq_le_diag_mul_diag hX i j
  rw [hi, zero_mul] at hle
  have hij : X i j = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hsym : X j i = X i j := by
    simpa only [Matrix.conjTranspose_apply, star_trivial] using
      congrFun (congrFun hX.isHermitian i) j
  exact ⟨hij, hsym.trans hij⟩

namespace SymmFrobenius

/-- Trace of a symmetric rank-one outer product `outerSelf v` equals `‖v‖ ^ 2`. -/
@[simp] theorem trace_toMatrix_outerSelf {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    (outerSelf v).toMatrix.trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.diag_apply, toMatrix_outerSelf_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

/-- Two symmetric rank-one outer products agree if and only if their defining vectors agree up to
sign. -/
theorem outerSelf_eq_outerSelf_iff {ι : Type*} {v w : EuclideanSpace ℝ ι} :
    outerSelf v = outerSelf w ↔ v = w ∨ v = -w := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  by_cases hv : v = 0
  · refine Or.inl (hv.trans (symm (PiLp.ext fun i ↦ ?_)))
    have hi : w.ofLp i * w.ofLp i = (outerSelf w).toMatrix i i := rfl
    rw [← h, hv, outerSelf_zero, map_zero, Matrix.zero_apply, mul_self_eq_zero] at hi
    exact hi
  · have hne : ∃ i₀ : ι, v.ofLp i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (PiLp.ext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    have hdiag : w.ofLp i₀ * w.ofLp i₀ = v.ofLp i₀ * v.ofLp i₀ := by
      have h' := congrArg (fun M : SymmFrobenius ι ↦ M.toMatrix i₀ i₀) h.symm
      simpa only [toMatrix_outerSelf_apply] using h'
    have hsq : w.ofLp i₀ = v.ofLp i₀ ∨ w.ofLp i₀ = -v.ofLp i₀ := by
      have : (w.ofLp i₀ - v.ofLp i₀) * (w.ofLp i₀ + v.ofLp i₀) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    rcases hsq with hpos | hneg
    · left; refine PiLp.ext fun j ↦ ?_
      have hj := congrArg (fun M : SymmFrobenius ι ↦ M.toMatrix i₀ j) h
      simp only [toMatrix_outerSelf_apply, hpos] at hj
      exact mul_left_cancel₀ hi₀ hj
    · right; refine PiLp.ext fun j ↦ ?_
      have hj := congrArg (fun M : SymmFrobenius ι ↦ M.toMatrix i₀ j) h
      simp only [toMatrix_outerSelf_apply, hneg] at hj
      have hj' : v.ofLp i₀ * v.ofLp j = v.ofLp i₀ * (-w.ofLp j) := by linarith
      exact mul_left_cancel₀ hi₀ hj'

/-- Every real positive semidefinite matrix of rank `1` in `SymmFrobenius ι` factors as
`outerSelf v`. -/
theorem exists_outerSelf_of_posSemidef_rank_eq_one {ι : Type*} [Finite ι] {X : SymmFrobenius ι}
    (hpsd : X.toMatrix.PosSemidef) (hrank : X.toMatrix.rank = 1) :
    ∃ v : EuclideanSpace ℝ ι, X = outerSelf v := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨L, R, hLR⟩ := X.toMatrix.exists_eq_mul_fin_rank
  let e : Fin X.toMatrix.rank ≃ Fin 1 := finCongr hrank
  let k₀ : Fin X.toMatrix.rank := e.symm 0
  have hmat (r c : ι) : X.toMatrix r c = L r k₀ * R k₀ c := by
    rw [hLR, Matrix.mul_apply, Fintype.sum_equiv e _ (fun j ↦ L r (e.symm j) * R (e.symm j) c)
      (fun _ ↦ by simp), Fin.sum_univ_one]
  have hdiag_ne : ∃ i₀ : ι, X.toMatrix i₀ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hX0 : X.toMatrix = 0 := by
      ext r c
      exact (posSemidef_row_eq_zero_of_diag_eq_zero hpsd (hall r) c).1
    rw [hX0, Matrix.rank_zero] at hrank
    exact zero_ne_one hrank
  obtain ⟨i₀, hi₀⟩ := hdiag_ne
  have hi₀_nonneg : 0 ≤ X.toMatrix i₀ i₀ := by
    simpa only [star_trivial, single_dotProduct_single] using
      hpsd.dotProduct_mulVec_nonneg (Pi.single i₀ (1 : ℝ))
  have hi₀_pos : 0 < X.toMatrix i₀ i₀ := lt_of_le_of_ne hi₀_nonneg (Ne.symm hi₀)
  have hLRi₀ : L i₀ k₀ * R k₀ i₀ = X.toMatrix i₀ i₀ := (hmat i₀ i₀).symm
  have hLi₀ : L i₀ k₀ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hLRi₀; exact hi₀ hLRi₀.symm
  let s : ℝ := R k₀ i₀ / L i₀ k₀
  have hs_pos : 0 < s := by
    have hs_eq : X.toMatrix i₀ i₀ = s * (L i₀ k₀) ^ 2 := by
      dsimp [s]; rw [← hLRi₀]; field_simp
    have hL2 : 0 < (L i₀ k₀) ^ 2 := sq_pos_of_ne_zero hLi₀
    nlinarith
  have hR_eq (c : ι) : R k₀ c = s * L c k₀ := by
    have hsym : L c k₀ * R k₀ i₀ = L i₀ k₀ * R k₀ c := by
      rw [← hmat c i₀, ← hmat i₀ c, X.toMatrix_apply_comm]
    dsimp [s]
    have hmul : L i₀ k₀ * R k₀ c = L i₀ k₀ * ((R k₀ i₀ / L i₀ k₀) * L c k₀) := by
      rw [← hsym]; field_simp
    exact mul_left_cancel₀ hLi₀ hmul
  refine ⟨WithLp.toLp 2 (fun j ↦ √s * L j k₀), ext fun r c ↦ ?_⟩
  rw [toMatrix_outerSelf_apply, WithLp.ofLp_toLp, hmat r c, hR_eq c]
  have hsq : √s * √s = s := Real.mul_self_sqrt hs_pos.le
  calc L r k₀ * (s * L c k₀) = (√s * √s) * L r k₀ * L c k₀ := by rw [hsq]; ring
    _ = (√s * L r k₀) * (√s * L c k₀) := by ring

end SymmFrobenius

end PsdRankOne

/-! ### 2. Kronecker Product Factorization for `G[y]` and Rank-1 Extraction -/

section BiquadRankOne

/-- Kronecker product of symmetric rank-one outer products equals `outerSelf (kronOuterVec a b)`. -/
theorem kronecker_toMatrix_outerSelf {ι₁ ι₂ : Type*}
    (a : EuclideanSpace ℝ ι₁) (b : EuclideanSpace ℝ ι₂) :
    (SymmFrobenius.outerSelf a).toMatrix ⊗ₖ (SymmFrobenius.outerSelf b).toMatrix =
      (SymmFrobenius.outerSelf (kronOuterVec a b)).toMatrix := by
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [Matrix.kronecker_apply, SymmFrobenius.toMatrix_outerSelf_apply, kronOuterVec_apply]
  ring

/-- Rank-1 symmetric biquadratic moment matrix `G[y] ⪰ 0` (`rank G[y] = 1`) factors as a Kronecker
product `G[y] = outerSelf (kronOuterVec a b)`. -/
theorem exists_kronOuterVec_of_biquadGramLM_rank_eq_one {n₁ n₂ : ℕ}
    {y : BiquadTriIdx n₁ n₂ → ℝ} (hpsd : (biquadGramLM n₁ n₂ y).toMatrix.PosSemidef)
    (hrank : (biquadGramLM n₁ n₂ y).toMatrix.rank = 1) :
    ∃ (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)),
      biquadGramLM n₁ n₂ y = SymmFrobenius.outerSelf (kronOuterVec a b) := by
  obtain ⟨w, hw⟩ := SymmFrobenius.exists_outerSelf_of_posSemidef_rank_eq_one hpsd hrank
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, SymmFrobenius.outerSelf_zero] at hw
    have h0rank : (biquadGramLM n₁ n₂ y).toMatrix.rank = 0 := by
      rw [hw, map_zero, Matrix.rank_zero]
    omega
  have hne : ∃ p : Fin n₁ × Fin n₂, w.ofLp p ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw0 (PiLp.ext hall)
  obtain ⟨⟨iStar, jStar⟩, hwij⟩ := hne
  let a : EuclideanSpace ℝ (Fin n₁) :=
    WithLp.toLp 2 fun i ↦ w.ofLp (i, jStar) / w.ofLp (iStar, jStar)
  let b : EuclideanSpace ℝ (Fin n₂) := WithLp.toLp 2 fun j ↦ w.ofLp (iStar, j)
  refine ⟨a, b, ?_⟩
  rw [hw]
  refine congrArg SymmFrobenius.outerSelf (PiLp.ext fun ⟨i, j⟩ ↦ ?_)
  have hsym : (biquadGramLM n₁ n₂ y).toMatrix (i, j) (iStar, jStar) =
      (biquadGramLM n₁ n₂ y).toMatrix (i, jStar) (iStar, j) := by
    simp only [toMatrix_biquadGramLM_apply, biquadSymmIdx_comm j jStar]
  rw [hw, SymmFrobenius.toMatrix_outerSelf_apply, SymmFrobenius.toMatrix_outerSelf_apply] at hsym
  rw [kronOuterVec_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, div_mul_eq_mul_div, ← hsym]
  exact (mul_div_cancel_right₀ _ hwij).symm

/-- **Proposition 4.1 (`\ref{prop:rank1}`)**: If `y : BiquadTriIdx n₁ n₂ → ℝ` satisfies
`G[y] ⪰ 0`, `rank G[y] = 1`, and `trace G[y] = 1`, then there exist unit vectors `a` and `b`
with `G[y] = outerSelf (kronOuterVec a b)` (equivalently
`G[y].toMatrix = (a aᵀ) ⊗ₖ (b bᵀ)`). -/
theorem exists_unit_kronOuterVec_of_biquadGramLM_rank_eq_one {n₁ n₂ : ℕ}
    {y : BiquadTriIdx n₁ n₂ → ℝ} (hpsd : (biquadGramLM n₁ n₂ y).toMatrix.PosSemidef)
    (hrank : (biquadGramLM n₁ n₂ y).toMatrix.rank = 1)
    (htr : (biquadGramLM n₁ n₂ y).toMatrix.trace = 1) :
    ∃ (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)),
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ biquadGramLM n₁ n₂ y = SymmFrobenius.outerSelf (kronOuterVec a b) ∧
        (biquadGramLM n₁ n₂ y).toMatrix =
          (SymmFrobenius.outerSelf a).toMatrix ⊗ₖ (SymmFrobenius.outerSelf b).toMatrix := by
  obtain ⟨a₀, b₀, hG⟩ := exists_kronOuterVec_of_biquadGramLM_rank_eq_one hpsd hrank
  have hnorm : ‖a₀‖ * ‖b₀‖ = 1 := by
    have htr' := htr
    rw [hG, SymmFrobenius.trace_toMatrix_outerSelf, norm_kronOuterVec, sq_eq_one_iff] at htr'
    exact htr'.resolve_right (by linarith [mul_nonneg (norm_nonneg a₀) (norm_nonneg b₀)])
  have ha0 : ‖a₀‖ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hnorm; exact zero_ne_one hnorm
  have hb0 : ‖b₀‖ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hnorm; exact zero_ne_one hnorm
  let a := ‖a₀‖⁻¹ • a₀
  let b := ‖b₀‖⁻¹ • b₀
  have ha : ‖a‖ = 1 := by
    dsimp [a]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg a₀)),
      inv_mul_cancel₀ ha0]
  have hb : ‖b‖ = 1 := by
    dsimp [b]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg b₀)),
      inv_mul_cancel₀ hb0]
  have hvec : kronOuterVec a b = kronOuterVec a₀ b₀ := by
    ext ⟨i, j⟩
    simp only [a, b, kronOuterVec_apply, PiLp.smul_apply, smul_eq_mul]
    calc (‖a₀‖⁻¹ * a₀.ofLp i) * (‖b₀‖⁻¹ * b₀.ofLp j)
      _ = (‖a₀‖ * ‖b₀‖)⁻¹ * (a₀.ofLp i * b₀.ofLp j) := by rw [mul_inv]; ring
      _ = a₀.ofLp i * b₀.ofLp j := by rw [hnorm, inv_one, one_mul]
  have hG' : biquadGramLM n₁ n₂ y = SymmFrobenius.outerSelf (kronOuterVec a b) := by
    rw [hG, hvec]
  refine ⟨a, b, ha, hb, hG', ?_⟩
  rw [hG', kronecker_toMatrix_outerSelf]

/-- Constructive left rank-1 factor `a*` extracted from block column `i*` at row `j*`
(corrected `\eqref{eq:astarbstar}`). -/
noncomputable def extractRankOneLeft {n₁ n₂ : ℕ} (X : SymmFrobenius (Fin n₁ × Fin n₂))
    (iStar : Fin n₁) (jStar : Fin n₂) : EuclideanSpace ℝ (Fin n₁) :=
  let aTilde : EuclideanSpace ℝ (Fin n₁) :=
    WithLp.toLp 2 fun i ↦ X.toMatrix (i, jStar) (iStar, jStar)
  ‖aTilde‖⁻¹ • aTilde

/-- Constructive right rank-1 factor `b*` extracted from diagonal block `(i*, i*)` at column
`j*` (`\eqref{eq:astarbstar}`). -/
noncomputable def extractRankOneRight {n₁ n₂ : ℕ} (X : SymmFrobenius (Fin n₁ × Fin n₂))
    (iStar : Fin n₁) (jStar : Fin n₂) : EuclideanSpace ℝ (Fin n₂) :=
  let bTilde : EuclideanSpace ℝ (Fin n₂) :=
    WithLp.toLp 2 fun k ↦ X.toMatrix (iStar, k) (iStar, jStar)
  ‖bTilde‖⁻¹ • bTilde

/-- Definitional formula for `Matrix.extractRankOneLeft`. -/
lemma extractRankOneLeft_def {n₁ n₂ : ℕ} (X : SymmFrobenius (Fin n₁ × Fin n₂))
    (iStar : Fin n₁) (jStar : Fin n₂) :
    extractRankOneLeft X iStar jStar =
      let aTilde : EuclideanSpace ℝ (Fin n₁) :=
        WithLp.toLp 2 fun i ↦ X.toMatrix (i, jStar) (iStar, jStar)
      ‖aTilde‖⁻¹ • aTilde := rfl

/-- Definitional formula for `Matrix.extractRankOneRight`. -/
lemma extractRankOneRight_def {n₁ n₂ : ℕ} (X : SymmFrobenius (Fin n₁ × Fin n₂))
    (iStar : Fin n₁) (jStar : Fin n₂) :
    extractRankOneRight X iStar jStar =
      let bTilde : EuclideanSpace ℝ (Fin n₂) :=
        WithLp.toLp 2 fun k ↦ X.toMatrix (iStar, k) (iStar, jStar)
      ‖bTilde‖⁻¹ • bTilde := rfl

/-- Existence of a nonzero diagonal block entry `(i*, j*)` whenever `X ⪰ 0` has `trace X = 1`. -/
theorem exists_nonzero_diag_block_of_biquadGramLM_trace_eq_one {n₁ n₂ : ℕ}
    {y : BiquadTriIdx n₁ n₂ → ℝ} (htr : (biquadGramLM n₁ n₂ y).toMatrix.trace = 1) :
    ∃ (iStar : Fin n₁) (jStar : Fin n₂),
      (biquadGramLM n₁ n₂ y).toMatrix (iStar, jStar) (iStar, jStar) ≠ 0 := by
  by_contra hall
  push Not at hall
  have htr0 : (biquadGramLM n₁ n₂ y).toMatrix.trace = 0 :=
    Finset.sum_eq_zero fun ⟨i, j⟩ _ ↦ hall i j
  exact zero_ne_one (htr0.symm.trans htr)

/-- Correctness of the constructive extraction `(extractRankOneLeft, extractRankOneRight)` for any
rank-1 PSD trace-1 moment matrix `G[y]` and any nonzero diagonal pivot `(i*, j*)`. -/
theorem extractRankOne_spec {n₁ n₂ : ℕ} {y : BiquadTriIdx n₁ n₂ → ℝ}
    (hpsd : (biquadGramLM n₁ n₂ y).toMatrix.PosSemidef)
    (hrank : (biquadGramLM n₁ n₂ y).toMatrix.rank = 1)
    (htr : (biquadGramLM n₁ n₂ y).toMatrix.trace = 1)
    {iStar : Fin n₁} {jStar : Fin n₂}
    (hpivot : (biquadGramLM n₁ n₂ y).toMatrix (iStar, jStar) (iStar, jStar) ≠ 0) :
    let aStar := extractRankOneLeft (biquadGramLM n₁ n₂ y) iStar jStar
    let bStar := extractRankOneRight (biquadGramLM n₁ n₂ y) iStar jStar
    ‖aStar‖ = 1 ∧ ‖bStar‖ = 1 ∧
      biquadGramLM n₁ n₂ y = SymmFrobenius.outerSelf (kronOuterVec aStar bStar) ∧
      (biquadGramLM n₁ n₂ y).toMatrix =
        (SymmFrobenius.outerSelf aStar).toMatrix ⊗ₖ (SymmFrobenius.outerSelf bStar).toMatrix := by
  obtain ⟨a, b, ha, hb, hG, _⟩ :=
    exists_unit_kronOuterVec_of_biquadGramLM_rank_eq_one hpsd hrank htr
  have hMat (r₁ c₁ : Fin n₁) (r₂ c₂ : Fin n₂) :
      (biquadGramLM n₁ n₂ y).toMatrix (r₁, r₂) (c₁, c₂) =
        a.ofLp r₁ * b.ofLp r₂ * (a.ofLp c₁ * b.ofLp c₂) := by
    rw [hG, SymmFrobenius.toMatrix_outerSelf_apply, kronOuterVec_apply, kronOuterVec_apply]
  have hpiv : a.ofLp iStar * b.ofLp jStar ≠ 0 := by
    intro h0
    apply hpivot
    rw [hMat, h0, mul_zero]
  have haStar_ne : a.ofLp iStar ≠ 0 := fun h ↦ hpiv (by simp [h])
  have hbStar_ne : b.ofLp jStar ≠ 0 := fun h ↦ hpiv (by simp [h])
  let c₁ : ℝ := a.ofLp iStar * b.ofLp jStar ^ 2
  let c₂ : ℝ := a.ofLp iStar ^ 2 * b.ofLp jStar
  have hc₁ : c₁ ≠ 0 := mul_ne_zero haStar_ne (pow_ne_zero 2 hbStar_ne)
  have hc₂ : c₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 haStar_ne) hbStar_ne
  let aTilde : EuclideanSpace ℝ (Fin n₁) :=
    WithLp.toLp 2 fun i ↦ (biquadGramLM n₁ n₂ y).toMatrix (i, jStar) (iStar, jStar)
  let bTilde : EuclideanSpace ℝ (Fin n₂) :=
    WithLp.toLp 2 fun k ↦ (biquadGramLM n₁ n₂ y).toMatrix (iStar, k) (iStar, jStar)
  have haTilde_eq : aTilde = c₁ • a := by
    ext i; dsimp [aTilde, c₁]; rw [hMat]; ring
  have hbTilde_eq : bTilde = c₂ • b := by
    ext k; dsimp [bTilde, c₂]; rw [hMat]; ring
  have hnorm_aTilde : ‖aTilde‖ = |c₁| := by
    rw [haTilde_eq, norm_smul, ha, mul_one, Real.norm_eq_abs]
  have hnorm_bTilde : ‖bTilde‖ = |c₂| := by
    rw [hbTilde_eq, norm_smul, hb, mul_one, Real.norm_eq_abs]
  have haStar_smul : extractRankOneLeft (biquadGramLM n₁ n₂ y) iStar jStar = (c₁ / |c₁|) • a := by
    rw [extractRankOneLeft_def]
    change ‖aTilde‖⁻¹ • aTilde = (c₁ / |c₁|) • a
    rw [hnorm_aTilde, haTilde_eq, smul_smul, inv_mul_eq_div]
  have hbStar_smul : extractRankOneRight (biquadGramLM n₁ n₂ y) iStar jStar = (c₂ / |c₂|) • b := by
    rw [extractRankOneRight_def]
    change ‖bTilde‖⁻¹ • bTilde = (c₂ / |c₂|) • b
    rw [hnorm_bTilde, hbTilde_eq, smul_smul, inv_mul_eq_div]
  have hsig₁ : (c₁ / |c₁|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hc₁)]
  have hsig₂ : (c₂ / |c₂|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 hc₂)]
  have haStar_norm : ‖extractRankOneLeft (biquadGramLM n₁ n₂ y) iStar jStar‖ = 1 := by
    rw [haStar_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_abs,
      div_self (abs_ne_zero.mpr hc₁), ha, mul_one]
  have hbStar_norm : ‖extractRankOneRight (biquadGramLM n₁ n₂ y) iStar jStar‖ = 1 := by
    rw [hbStar_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_abs,
      div_self (abs_ne_zero.mpr hc₂), hb, mul_one]
  have hG_ext : biquadGramLM n₁ n₂ y = SymmFrobenius.outerSelf (kronOuterVec
      (extractRankOneLeft (biquadGramLM n₁ n₂ y) iStar jStar)
      (extractRankOneRight (biquadGramLM n₁ n₂ y) iStar jStar)) := by
    rw [haStar_smul, hbStar_smul, hG]
    ext ⟨r₁, r₂⟩ ⟨c₁', c₂'⟩
    simp only [SymmFrobenius.toMatrix_outerSelf_apply, kronOuterVec_apply, PiLp.smul_apply,
      smul_eq_mul]
    calc a.ofLp r₁ * b.ofLp r₂ * (a.ofLp c₁' * b.ofLp c₂')
      _ = ((c₁ / |c₁|) ^ 2 * (c₂ / |c₂|) ^ 2) *
            (a.ofLp r₁ * b.ofLp r₂ * (a.ofLp c₁' * b.ofLp c₂')) := by
          rw [hsig₁, hsig₂, one_mul, one_mul]
      _ = (c₁ / |c₁| * a.ofLp r₁ * (c₂ / |c₂| * b.ofLp r₂)) *
            (c₁ / |c₁| * a.ofLp c₁' * (c₂ / |c₂| * b.ofLp c₂')) := by ring
  exact ⟨haStar_norm, hbStar_norm, hG_ext,
    (congrArg SymmFrobenius.toMatrix hG_ext).trans (kronecker_toMatrix_outerSelf _ _).symm⟩

end BiquadRankOne

/-! ### 3. Benchmark Witness and Proposition `4.1` Sharpness Counterexample -/

section Witnesses

private lemma rank_outerSelf_eq_one {ι : Type*} [Finite ι] {v : EuclideanSpace ℝ ι}
    (hv : v ≠ 0) : (SymmFrobenius.outerSelf v).toMatrix.rank = 1 := by
  classical
  let _ := Fintype.ofFinite ι
  have hmul : (SymmFrobenius.outerSelf v).toMatrix =
      Matrix.of (fun r (_ : Fin 1) ↦ v.ofLp r) * Matrix.of (fun (_ : Fin 1) c ↦ v.ofLp c) := by
    ext p q
    simp [Matrix.mul_apply]
  have hle : (SymmFrobenius.outerSelf v).toMatrix.rank ≤ 1 := by
    rw [hmul]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq
      (Fintype.card_fin 1))
  have hne : (SymmFrobenius.outerSelf v).toMatrix ≠ 0 := by
    intro h0
    apply hv
    rw [SymmFrobenius.toMatrix_eq_zero_iff, SymmFrobenius.outerSelf_eq_zero_iff] at h0
    exact h0
  have hpos : 0 < (SymmFrobenius.outerSelf v).toMatrix.rank := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hne ?_
    obtain ⟨L, R, hLR⟩ := (SymmFrobenius.outerSelf v).toMatrix.exists_eq_mul_fin_rank
    ext r c
    rw [hLR, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ absurd (Nat.lt_of_lt_of_eq k.isLt h0) (Nat.not_lt_zero _)
  omega

/-- Positive `Fin 2 × Fin 2` benchmark witness verifying `extractRankOne_spec` and
`exists_unit_kronOuterVec_of_biquadGramLM_rank_eq_one` on `(3/5, 4/5)` and `(5/13, 12/13)`. -/
theorem extractRankOne_benchmark_two_by_two :
    let a₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![5 / 13, 12 / 13]
    let y : BiquadTriIdx 2 2 → ℝ := biquadMomentVec a₀ b₀
    (biquadGramLM 2 2 y).toMatrix.PosSemidef ∧
      (biquadGramLM 2 2 y).toMatrix.rank = 1 ∧
      (biquadGramLM 2 2 y).toMatrix.trace = 1 ∧
      extractRankOneLeft (biquadGramLM 2 2 y) 0 0 = a₀ ∧
      extractRankOneRight (biquadGramLM 2 2 y) 0 0 = b₀ := by
  intro a₀ b₀ y
  have ha₀ : ‖a₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    norm_num [a₀]
  have hb₀ : ‖b₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    norm_num [b₀]
  have hG : biquadGramLM 2 2 y = SymmFrobenius.outerSelf (kronOuterVec a₀ b₀) :=
    biquadGramLM_biquadMomentVec a₀ b₀
  have hpsd : (biquadGramLM 2 2 y).toMatrix.PosSemidef := by
    rw [hG]; exact SymmFrobenius.posSemidef_toMatrix_outerSelf _
  have htr : (biquadGramLM 2 2 y).toMatrix.trace = 1 := by
    rw [hG, SymmFrobenius.trace_toMatrix_outerSelf, norm_kronOuterVec, ha₀, hb₀, one_mul, one_pow]
  have hv0 : kronOuterVec a₀ b₀ ≠ 0 := fun h ↦ by
    have hnorm : ‖kronOuterVec a₀ b₀‖ = 1 := by rw [norm_kronOuterVec, ha₀, hb₀, mul_one]
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hrank : (biquadGramLM 2 2 y).toMatrix.rank = 1 := by
    rw [hG]; exact rank_outerSelf_eq_one hv0
  have hleft : extractRankOneLeft (biquadGramLM 2 2 y) 0 0 = a₀ := by
    rw [extractRankOneLeft_def]
    let aTilde : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i ↦ (biquadGramLM 2 2 y).toMatrix (i, 0) (0, 0)
    have haTilde : aTilde = ((3 / 5 : ℝ) * (5 / 13 : ℝ) ^ 2) • a₀ := by
      ext i
      dsimp [aTilde]
      rw [hG, SymmFrobenius.toMatrix_outerSelf_apply, kronOuterVec_apply, kronOuterVec_apply]
      fin_cases i <;> norm_num [a₀, b₀]
    change ‖aTilde‖⁻¹ • aTilde = a₀
    rw [haTilde, norm_smul, ha₀, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num), smul_smul]
    norm_num
  have hright : extractRankOneRight (biquadGramLM 2 2 y) 0 0 = b₀ := by
    rw [extractRankOneRight_def]
    let bTilde : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun k ↦ (biquadGramLM 2 2 y).toMatrix (0, k) (0, 0)
    have hbTilde : bTilde = (((3 / 5 : ℝ) ^ 2 * (5 / 13 : ℝ))) • b₀ := by
      ext k
      dsimp [bTilde]
      rw [hG, SymmFrobenius.toMatrix_outerSelf_apply, kronOuterVec_apply, kronOuterVec_apply]
      fin_cases k <;> norm_num [a₀, b₀]
    change ‖bTilde‖⁻¹ • bTilde = b₀
    rw [hbTilde, norm_smul, hb₀, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num), smul_smul]
    norm_num
  exact ⟨hpsd, hrank, htr, hleft, hright⟩

/-- Sharpness of Proposition `4.1` (`\ref{prop:rank1}`): a general `Fin 2 × Fin 2` rank-1 trace-1
positive semidefinite matrix need not factor as a Kronecker product `(a aᵀ) ⊗ (b bᵀ)` (or lie in
the range of `biquadGramLM 2 2`) without the biquadratic moment symmetry `X = G[y]`. -/
theorem exists_posSemidef_rank_one_trace_one_not_kronecker :
    ∃ X : SymmFrobenius (Fin 2 × Fin 2),
      X.toMatrix.PosSemidef ∧ X.toMatrix.rank = 1 ∧ X.toMatrix.trace = 1 ∧
        (∀ a b, X ≠ SymmFrobenius.outerSelf (kronOuterVec a b)) ∧
        X ∉ Set.range (biquadGramLM 2 2) := by
  let w : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
    (√2)⁻¹ • (EuclideanSpace.single (0, 0) (1 : ℝ) + EuclideanSpace.single (1, 1) 1)
  let X : SymmFrobenius (Fin 2 × Fin 2) := SymmFrobenius.outerSelf w
  have hw00 : w.ofLp (0, 0) = (√2)⁻¹ := by simp [w, EuclideanSpace.single]
  have hw01 : w.ofLp (0, 1) = 0 := by simp [w, EuclideanSpace.single]
  have hw10 : w.ofLp (1, 0) = 0 := by simp [w, EuclideanSpace.single]
  have hw11 : w.ofLp (1, 1) = (√2)⁻¹ := by simp [w, EuclideanSpace.single]
  have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_two]
    rw [hw00, hw01, hw10, hw11]
    have h2 : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hw_ne : w ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_pow two_ne_zero] at hw_norm_sq
    exact zero_ne_one hw_norm_sq
  have hpsd : X.toMatrix.PosSemidef := SymmFrobenius.posSemidef_toMatrix_outerSelf w
  have htr : X.toMatrix.trace = 1 := by
    rw [SymmFrobenius.trace_toMatrix_outerSelf, hw_norm_sq]
  have hrank : X.toMatrix.rank = 1 := rank_outerSelf_eq_one hw_ne
  have hnot_kron : ∀ a b, X ≠ SymmFrobenius.outerSelf (kronOuterVec a b) := by
    intro a b hX
    have h0011 := congrArg (fun M : SymmFrobenius (Fin 2 × Fin 2) ↦ M.toMatrix (0, 0) (1, 1)) hX
    have h0110 := congrArg (fun M : SymmFrobenius (Fin 2 × Fin 2) ↦ M.toMatrix (0, 1) (1, 0)) hX
    simp only [X, SymmFrobenius.toMatrix_outerSelf_apply, kronOuterVec_apply] at h0011 h0110
    rw [hw00, hw11] at h0011
    rw [hw01, hw10, mul_zero] at h0110
    have hmul : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    have hcross : a.ofLp 0 * b.ofLp 0 * (a.ofLp 1 * b.ofLp 1) =
        a.ofLp 0 * b.ofLp 1 * (a.ofLp 1 * b.ofLp 0) := by ring
    linarith [h0011, h0110, hmul, hcross]
  refine ⟨X, hpsd, hrank, htr, hnot_kron, ?_⟩
  rintro ⟨y, hy⟩
  rw [← hy] at hpsd hrank
  obtain ⟨a, b, hab⟩ := exists_kronOuterVec_of_biquadGramLM_rank_eq_one hpsd hrank
  exact hnot_kron a b (hy.symm.trans hab)

end Witnesses

end Matrix
