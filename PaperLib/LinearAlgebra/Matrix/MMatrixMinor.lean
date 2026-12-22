/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.PrincipalMinorPower

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
import PaperLib.LinearAlgebra.Matrix.SmallGain

/-!
# Leading Principal Minor and Positive-Vector Criteria for Nonsingular M-Matrices

This module establishes the positive-vector characterization (Fiedler–Pták / Berman–Plemmons),
Kotelyanskii's leading principal minor criterion (Sylvester-type criterion for Z-matrices), and
the leading principal minor criterion for the Perron root of entrywise nonnegative matrices:

1. **Positive-vector criterion**: a Z-matrix `B : Matrix ι ι ℝ` is a nonsingular M-matrix if and
   only if there exists an entrywise positive vector `w > 0` such that `B *ᵥ w > 0`
   (`Matrix.IsZMatrix.isNonsingularMMatrix_iff_exists_pos_mulVec_pos`).
2. **Kotelyanskii's leading principal minor criterion**: a Z-matrix `B : Matrix (Fin m) (Fin m) ℝ`
   is a nonsingular M-matrix if and only if all of its leading principal minors are strictly
   positive (`Matrix.IsZMatrix.isNonsingularMMatrix_iff_forall_leadingPrincipalMinor_pos`, together
   with `Matrix.IsNonsingularMMatrix.leadingPrincipalMinor_pos`).
3. **Perron-root leading principal minor criteria**: for any entrywise nonnegative matrix
   `A : Matrix (Fin m) (Fin m) ℝ` and `γ > 0`, `perronRoot A < γ` holds if and only if all leading
   principal minors of `γ • 1 - A` are strictly positive
   (`Matrix.perronRoot_lt_iff_forall_leadingPrincipalMinor_pos` and
   `Matrix.perronRoot_lt_one_iff_forall_leadingPrincipalMinor_pos`).
4. **Concrete non-vacuity and sharpness witnesses**: a `3 × 3` nonnegative matrix whose shift
   `1 - A` fails strict row diagonal dominance yet satisfies `perronRoot A < 1` via positive
   leading principal minors, together with `2 × 2` sharpness witnesses showing neither the Z-matrix
   hypothesis nor the lower-order leading minor positivity condition can be omitted.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `Matrix.IsZMatrix.isNonsingularMMatrix_iff_exists_pos_mulVec_pos`
* `Matrix.IsNonsingularMMatrix.leadingPrincipalMinor_pos`
* `Matrix.IsZMatrix.isNonsingularMMatrix_iff_forall_leadingPrincipalMinor_pos`
* `Matrix.perronRoot_lt_iff_forall_leadingPrincipalMinor_pos`
* `Matrix.perronRoot_lt_one_iff_forall_leadingPrincipalMinor_pos`
* `Matrix.exists_perronRoot_lt_one_via_leadingPrincipalMinor_threeByThree`
* `Matrix.exists_not_isZMatrix_forall_leadingPrincipalMinor_pos_twoByTwo`
* `Matrix.exists_isZMatrix_det_pos_not_isNonsingularMMatrix_twoByTwo`

## References

* M. Fiedler and V. Pták, *On matrices with non-positive off-diagonal elements and positive
  principal minors*, Czechoslovak Math. J. **12** (1962), 382–400, doi:10.21136/cmj.1962.100526.
* D. M. Koteljanskiĭ, *On some properties of matrices with positive elements*, Amer. Math. Soc.
  Transl. Ser. 2 **27** (1963), 9–18, doi:10.1090/trans2/027/02.
* A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, SIAM, 1994,
  doi:10.1137/1.9781611971262, ISBN 978-0-89871-321-3.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  doi:10.1017/cbo9780511840371, ISBN 978-0-521-30587-7.
* Leonid Berezansky, Elena Braverman, *Exponential stability for a system of second and first
  order delay differential equations*, arXiv:2206.05792 (2022) (source licensed under CC BY
  4.0).

## Tags

M-matrix, Z-matrix, Kotelyanskii criterion, leading principal minor, Perron root
-/

public section

open scoped Matrix

namespace Matrix

private lemma inv_mulVec_ones_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsNonsingularMMatrix) (i : ι) :
    0 < (B⁻¹ *ᵥ (fun _ ↦ 1)) i := by
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact Finset.sum_pos' (fun j _ ↦ hB.inv_nonneg i j)
    ⟨i, Finset.mem_univ i, hB.diag_inv_pos i⟩

private lemma mulVec_inv_mulVec_ones {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.IsNonsingularMMatrix) :
    B *ᵥ (B⁻¹ *ᵥ (fun _ ↦ 1)) = fun _ ↦ 1 := by
  have hmul : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit)
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

/-! ### 1. Positive-vector characterization for Z-matrices -/

section PositiveVector

/-- A real Z-matrix `B` is a nonsingular M-matrix if and only if there exists a strictly positive
vector `w : ι → ℝ` such that `B *ᵥ w` is strictly positive in every coordinate. -/
theorem IsZMatrix.isNonsingularMMatrix_iff_exists_pos_mulVec_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} (hZ : B.IsZMatrix) :
    B.IsNonsingularMMatrix ↔
      ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ ∀ i, 0 < (B *ᵥ w) i := by
  constructor
  · intro hB
    refine ⟨B⁻¹ *ᵥ (fun _ ↦ 1), inv_mulVec_ones_pos hB, fun i ↦ ?_⟩
    rw [mulVec_inv_mulVec_ones hB]
    exact zero_lt_one
  · rintro ⟨w, hw, hBw⟩
    let M : Matrix ι ι ℝ := B * diagonal w
    have hM_apply : ∀ i j, M i j = B i j * w j := fun i j ↦ by
      simp [M, Matrix.mul_diagonal]
    have hoff_nonpos : ∀ i j, j ≠ i → B i j * w j ≤ 0 := fun i j hji ↦
      mul_nonpos_of_nonpos_of_nonneg (hZ.offDiag_nonpos hji.symm) (hw j).le
    have hsum : ∀ i, (B *ᵥ w) i = B i i * w i + ∑ j ∈ Finset.univ.erase i, B i j * w j :=
      fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact (Finset.add_sum_erase Finset.univ (fun j ↦ B i j * w j) (Finset.mem_univ i)).symm
    have hMdiag : ∀ i, 0 < M i i := fun i ↦ by
      have hoff_sum : ∑ j ∈ Finset.univ.erase i, B i j * w j ≤ 0 :=
        Finset.sum_nonpos fun j hj ↦ hoff_nonpos i j (Finset.mem_erase.mp hj).1
      have hpos := hBw i
      rw [hM_apply]
      linarith [hsum i]
    have hMdom : M.IsStrictlyRowDiagDominant := fun i ↦ by
      rw [offDiagRowSum_def, Real.norm_eq_abs, abs_of_pos (hMdiag i), hM_apply]
      have hterm : ∀ j ∈ Finset.univ.erase i, ‖M i j‖ = -(B i j * w j) := fun j hj ↦ by
        rw [Real.norm_eq_abs, hM_apply,
          abs_of_nonpos (hoff_nonpos i j (Finset.mem_erase.mp hj).1)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      linarith [hBw i, hsum i]
    have hMP : M.IsPMatrix := isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hMdom hMdiag
    have hBP : B.IsPMatrix := (isPMatrix_mul_diagonal_iff hw).mp hMP
    exact isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ, hBP⟩

end PositiveVector

/-! ### 2. Kotelyanskii's leading principal minor criterion -/

section LeadingPrincipalMinor

/-- Every leading principal minor of a nonsingular M-matrix is strictly positive. -/
theorem IsNonsingularMMatrix.leadingPrincipalMinor_pos {m p : ℕ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.IsNonsingularMMatrix) (hp : p ≤ m) :
    0 < B.leadingPrincipalMinor hp := by
  rw [leadingPrincipalMinor_def]
  exact (hB.isPMatrix.submatrix_injective (Fin.castLE_injective hp)).det_pos

private lemma isNonsingularMMatrix_of_isZMatrix_of_forall_leadingPrincipalMinor_pos :
    ∀ {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ},
      B.IsZMatrix → (∀ (p : ℕ) (hp : p ≤ m), 0 < B.leadingPrincipalMinor hp) →
      B.IsNonsingularMMatrix
  | 0, _, hZ, _ =>
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr
      ⟨hZ, fun _ ⟨x, _⟩ ↦ Fin.elim0 x⟩
  | n + 1, B, hZ, hpos => by
    -- Step 1: Apply the induction hypothesis to the `n × n` leading principal submatrix `B₁₁`.
    let B₁₁ : Matrix (Fin n) (Fin n) ℝ := B.leadingPrincipalSubmatrix (Nat.le_succ n)
    have hB₁₁Z : B₁₁.IsZMatrix :=
      hZ.submatrix_of_injective (Fin.castLE_injective (Nat.le_succ n))
    have hB₁₁pos : ∀ (p : ℕ) (hp : p ≤ n), 0 < B₁₁.leadingPrincipalMinor hp := fun p hp ↦ by
      have hsub : B₁₁.leadingPrincipalSubmatrix hp =
          B.leadingPrincipalSubmatrix (hp.trans (Nat.le_succ n)) := by
        ext i j
        rfl
      rw [leadingPrincipalMinor_def, hsub, ← leadingPrincipalMinor_def]
      exact hpos p (hp.trans (Nat.le_succ n))
    have hB₁₁ : B₁₁.IsNonsingularMMatrix :=
      isNonsingularMMatrix_of_isZMatrix_of_forall_leadingPrincipalMinor_pos hB₁₁Z hB₁₁pos
    -- Step 2: Partition `B` into blocks and deduce positivity of the scalar Schur complement `s`.
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let B' : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ := B.submatrix e e
    let b₁₂ : Matrix (Fin n) (Fin 1) ℝ := B'.toBlocks₁₂
    let b₂₁ : Matrix (Fin 1) (Fin n) ℝ := B'.toBlocks₂₁
    let d : Matrix (Fin 1) (Fin 1) ℝ := B'.toBlocks₂₂
    have hB'₁₁ : B'.toBlocks₁₁ = B₁₁ := by
      ext i j
      rfl
    have hB'_eq : B' = fromBlocks B₁₁ b₁₂ b₂₁ d := by
      rw [← hB'₁₁]
      exact (fromBlocks_toBlocks B').symm
    have hunit₁₁ : IsUnit B₁₁.det := (Matrix.isUnit_iff_isUnit_det B₁₁).mp hB₁₁.isUnit
    let _ : Invertible B₁₁ := Matrix.invertibleOfIsUnitDet B₁₁ hunit₁₁
    have hdet_eq : B.det = B₁₁.det * (d - b₂₁ * B₁₁⁻¹ * b₁₂).det := by
      rw [← det_submatrix_equiv_self e B]
      change B'.det = B₁₁.det * (d - b₂₁ * B₁₁⁻¹ * b₁₂).det
      rw [hB'_eq, det_fromBlocks₁₁]
      simp [invOf_eq_nonsing_inv]
    have hdet_pos : 0 < B.det := by
      simpa [leadingPrincipalMinor_self] using hpos (n + 1) le_rfl
    have hschur_det_pos : 0 < (d - b₂₁ * B₁₁⁻¹ * b₁₂).det := by
      rw [hdet_eq] at hdet_pos
      exact pos_of_mul_pos_right hdet_pos hB₁₁.det_pos.le
    let u : Fin n → ℝ := fun i ↦ b₁₂ i 0
    let r : Fin n → ℝ := fun j ↦ b₂₁ 0 j
    let s : ℝ := d 0 0 - r ⬝ᵥ (B₁₁⁻¹ *ᵥ u)
    have hs_eq : (d - b₂₁ * B₁₁⁻¹ * b₁₂).det = s := by
      rw [Matrix.det_fin_one, Matrix.sub_apply, Matrix.mul_assoc]
      have hmul00 : (b₂₁ * (B₁₁⁻¹ * b₁₂)) 0 0 = r ⬝ᵥ (B₁₁⁻¹ *ᵥ u) := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, r, u]
      rw [hmul00]
    have hs : 0 < s := hs_eq ▸ hschur_det_pos
    -- Step 3: Build `w = Fin.snoc (v₀ + ε • v₁) 1 > 0` satisfying `B *ᵥ w > 0`.
    have hu_nonpos : ∀ i, u i ≤ 0 := fun i ↦ by
      have hne : e (Sum.inl i) ≠ e (Sum.inr 0) := e.injective.ne (by simp)
      exact hZ.offDiag_nonpos hne
    let v₀ : Fin n → ℝ := -(B₁₁⁻¹ *ᵥ u)
    let v₁ : Fin n → ℝ := B₁₁⁻¹ *ᵥ (fun _ ↦ 1)
    have hv₀_nonneg : ∀ i, 0 ≤ v₀ i := fun i ↦ by
      simp only [v₀, Pi.neg_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun j _ ↦ by
        rw [← mul_neg]
        exact mul_nonneg (hB₁₁.inv_nonneg i j) (neg_nonneg.mpr (hu_nonpos j))
    have hv₁_pos : ∀ i, 0 < v₁ i := inv_mulVec_ones_pos hB₁₁
    have hmul_inv : B₁₁ * B₁₁⁻¹ = 1 := Matrix.mul_nonsing_inv B₁₁ hunit₁₁
    have hB₁₁_v₀ : B₁₁ *ᵥ v₀ = -u := by
      rw [show v₀ = -(B₁₁⁻¹ *ᵥ u) from rfl, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul_inv,
        Matrix.one_mulVec]
    have hB₁₁_v₁ : B₁₁ *ᵥ v₁ = fun _ ↦ 1 := mulVec_inv_mulVec_ones hB₁₁
    let t : ℝ := r ⬝ᵥ v₁
    let ε : ℝ := s / (1 + |t|)
    have hdenom_pos : 0 < 1 + |t| := by positivity
    have hε_pos : 0 < ε := div_pos hs hdenom_pos
    let v : Fin n → ℝ := v₀ + ε • v₁
    let w : Fin (n + 1) → ℝ := Fin.snoc v 1
    have hw_pos : ∀ k : Fin (n + 1), 0 < w k := by
      refine Fin.lastCases ?_ fun i ↦ ?_
      · simp [w]
      · simp only [w, Fin.snoc_castSucc, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_pos_of_nonneg_of_pos (hv₀_nonneg i) (mul_pos hε_pos (hv₁_pos i))
    have hBw_pos : ∀ k : Fin (n + 1), 0 < (B *ᵥ w) k := by
      refine Fin.lastCases ?_ fun i ↦ ?_
      · have hdot : (B *ᵥ w) (Fin.last n) = r ⬝ᵥ v + d 0 0 := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, w, Fin.snoc_castSucc,
            Fin.snoc_last, mul_one]
          rfl
        have hr_v : r ⬝ᵥ v = -(r ⬝ᵥ (B₁₁⁻¹ *ᵥ u)) + ε * t := by
          simp only [v, v₀, t, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
        have hval : (B *ᵥ w) (Fin.last n) = s + ε * t := by
          rw [hdot, hr_v]
          simp only [s]
          ring
        have hlt : ε * |t| < s := by
          rw [show ε * |t| = s * |t| / (1 + |t|) by simp only [ε]; ring]
          rw [div_lt_iff₀ hdenom_pos]
          nlinarith
        have hneg : -(ε * |t|) ≤ ε * t := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le t) hε_pos.le
          linarith
        rw [hval]
        linarith
      · have hrow : (B *ᵥ w) (Fin.castSucc i) = (B₁₁ *ᵥ v) i + u i := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, w, Fin.snoc_castSucc,
            Fin.snoc_last, mul_one]
          rfl
        have hB₁₁v : (B₁₁ *ᵥ v) i = -u i + ε := by
          simp only [v, mulVec_add, mulVec_smul, hB₁₁_v₀, hB₁₁_v₁, Pi.add_apply, Pi.neg_apply,
            Pi.smul_apply, smul_eq_mul, mul_one]
        rw [hrow, hB₁₁v]
        linarith
    exact (hZ.isNonsingularMMatrix_iff_exists_pos_mulVec_pos).mpr ⟨w, hw_pos, hBw_pos⟩

/-- **Kotelyanskii's criterion**: a real Z-matrix `B : Matrix (Fin m) (Fin m) ℝ` is a nonsingular
M-matrix if and only if every leading principal minor `B.leadingPrincipalMinor hp` (`p ≤ m`) is
strictly positive. -/
theorem IsZMatrix.isNonsingularMMatrix_iff_forall_leadingPrincipalMinor_pos
    {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hZ : B.IsZMatrix) :
    B.IsNonsingularMMatrix ↔ ∀ (p : ℕ) (hp : p ≤ m), 0 < B.leadingPrincipalMinor hp :=
  ⟨fun hB _ hp ↦ hB.leadingPrincipalMinor_pos hp,
    isNonsingularMMatrix_of_isZMatrix_of_forall_leadingPrincipalMinor_pos hZ⟩

end LeadingPrincipalMinor

/-! ### 3. Perron-root leading principal minor criteria -/

section PerronRoot

/-- For any entrywise nonnegative matrix `A : Matrix (Fin m) (Fin m) ℝ` and any `γ > 0`,
`perronRoot A < γ` if and only if all leading principal minors of `γ • 1 - A` are strictly
positive. -/
theorem perronRoot_lt_iff_forall_leadingPrincipalMinor_pos
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsEntrywiseNonneg) {γ : ℝ} (hγ : 0 < γ) :
    perronRoot A < γ ↔
      ∀ (p : ℕ) (hp : p ≤ m),
        0 < (γ • (1 : Matrix (Fin m) (Fin m) ℝ) - A).leadingPrincipalMinor hp := by
  have hZ : (γ • (1 : Matrix (Fin m) (Fin m) ℝ) - A).IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij,
      mul_zero, zero_sub, neg_nonpos]
    exact hA i j
  exact ((tfae_perronRoot_lt hA hγ).out 1 2).trans
    hZ.isNonsingularMMatrix_iff_forall_leadingPrincipalMinor_pos

/-- For any entrywise nonnegative matrix `A : Matrix (Fin m) (Fin m) ℝ`, `perronRoot A < 1` if and
only if all leading principal minors of `1 - A` are strictly positive. -/
theorem perronRoot_lt_one_iff_forall_leadingPrincipalMinor_pos
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsEntrywiseNonneg) :
    perronRoot A < 1 ↔
      ∀ (p : ℕ) (hp : p ≤ m),
        0 < ((1 : Matrix (Fin m) (Fin m) ℝ) - A).leadingPrincipalMinor hp := by
  simpa only [one_smul] using
    perronRoot_lt_iff_forall_leadingPrincipalMinor_pos hA zero_lt_one

end PerronRoot

/-! ### 4. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `3 × 3` witness: for `A = ![![0, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 0]]`,
`1 - A` fails strict row diagonal dominance in row `1` yet has strictly positive leading principal
minors (`1, 1, 3 / 4, 1 / 2`), whence `perronRoot A < 1` and `(1 - A).IsNonsingularMMatrix`. -/
theorem exists_perronRoot_lt_one_via_leadingPrincipalMinor_threeByThree :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsEntrywiseNonneg ∧
        (∀ (p : ℕ) (hp : p ≤ 3),
          0 < ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).leadingPrincipalMinor hp) ∧
        ¬ ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).IsStrictlyRowDiagDominant ∧
        perronRoot A < 1 ∧ ((1 : Matrix (Fin 3) (Fin 3) ℝ) - A).IsNonsingularMMatrix := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(0 : ℝ), 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 0]]
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1 - A
  have hA_nn : A.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hB_lpm : ∀ (p : ℕ) (hp : p ≤ 3), 0 < B.leadingPrincipalMinor hp := by
    intro p hp
    interval_cases p
    · rw [leadingPrincipalMinor_zero]
      exact zero_lt_one
    · rw [leadingPrincipalMinor_def, Matrix.det_fin_one]
      norm_num [B, A, leadingPrincipalSubmatrix_apply]
    · rw [leadingPrincipalMinor_def, Matrix.det_fin_two]
      norm_num [B, A, leadingPrincipalSubmatrix_apply]
    · rw [leadingPrincipalMinor_self, Matrix.det_fin_three]
      norm_num [B, A]
  have hnot_dom : ¬ B.IsStrictlyRowDiagDominant := fun hdom ↦ by
    have h1 := hdom 1
    rw [offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ 1), Fin.sum_univ_three] at h1
    norm_num [B, A] at h1
  have hρ : perronRoot A < 1 :=
    (perronRoot_lt_one_iff_forall_leadingPrincipalMinor_pos hA_nn).mpr hB_lpm
  have hM : B.IsNonsingularMMatrix := ⟨1, A, zero_le_one, hA_nn, hρ, by simp [B]⟩
  exact ⟨A, hA_nn, hB_lpm, hnot_dom, hρ, hM⟩

/-- Sharpness witness 1 on `Matrix (Fin 2) (Fin 2) ℝ`: `![![1, 2], ![-1, 1]]` has strictly
positive leading principal minors for all `p ≤ 2` yet fails `IsZMatrix`, hence is not a
nonsingular M-matrix. -/
theorem exists_not_isZMatrix_forall_leadingPrincipalMinor_pos_twoByTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ B.IsZMatrix ∧ (∀ (p : ℕ) (hp : p ≤ 2), 0 < B.leadingPrincipalMinor hp) ∧
        ¬ B.IsNonsingularMMatrix := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![-1, 1]]
  have hnotZ : ¬ B.IsZMatrix := fun hZ ↦ by
    have h01 := hZ.offDiag_nonpos (by decide : (0 : Fin 2) ≠ 1)
    norm_num [B] at h01
  have hlpm : ∀ (p : ℕ) (hp : p ≤ 2), 0 < B.leadingPrincipalMinor hp := by
    intro p hp
    interval_cases p
    · rw [leadingPrincipalMinor_zero]
      exact zero_lt_one
    · rw [leadingPrincipalMinor_def, Matrix.det_fin_one]
      norm_num [B, leadingPrincipalSubmatrix_apply]
    · rw [leadingPrincipalMinor_self, Matrix.det_fin_two]
      norm_num [B]
  exact ⟨B, hnotZ, hlpm, fun hM ↦ hnotZ hM.isZMatrix⟩

/-- Sharpness witness 2 on `Matrix (Fin 2) (Fin 2) ℝ`: `![![-1, 0], ![0, -1]]` is a Z-matrix
with strictly positive determinant (`1`), yet fails `IsNonsingularMMatrix` because its `1 × 1`
leading principal minor is `-1 < 0`. -/
theorem exists_isZMatrix_det_pos_not_isNonsingularMMatrix_twoByTwo :
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsZMatrix ∧ 0 < B.det ∧
        B.leadingPrincipalMinor (by decide : 1 ≤ 2) < 0 ∧
        ¬ B.IsNonsingularMMatrix := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 0], ![0, -1]]
  have hZ : B.IsZMatrix := by
    rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [B]
  have hdet : 0 < B.det := by
    rw [Matrix.det_fin_two]
    norm_num [B]
  have h1 : B.leadingPrincipalMinor (by decide : 1 ≤ 2) < 0 := by
    rw [leadingPrincipalMinor_def, Matrix.det_fin_one]
    norm_num [B, leadingPrincipalSubmatrix_apply]
  have hnotM : ¬ B.IsNonsingularMMatrix := fun hM ↦ by
    have hpos := hM.leadingPrincipalMinor_pos (by decide : 1 ≤ 2)
    linarith
  exact ⟨B, hZ, hdet, h1, hnotM⟩

end Witnesses

end Matrix
