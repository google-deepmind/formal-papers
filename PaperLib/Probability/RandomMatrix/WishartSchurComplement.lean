module

public import PaperLib.NumericalAnalysis.LinearAlgebra.HouseholderComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Schur-Complement Rank-One Updates and Householder Residual Reductions

Deterministic matrix algebra underlying sequential orthonormal query updates on real Wishart and
symmetric positive-definite matrices (`namespace Matrix`):

1. **Column appending (`Matrix.snocCol`)**: appending a unit vector orthogonal to existing columns
   preserves `IsUnitaryCols`.
2. **Schur-complement positivity and rank-one update**: for symmetric positive-definite `A` and
   orthonormal `snocCol Q q`, `Qᵀ * A * Q` is positive definite, the scalar Schur complement
   `q ⬝ᵥ ((A - R * M⁻¹ * Rᵀ) *ᵥ q)` is strictly positive, and `R' * (Q'ᵀ * R')⁻¹ * R'ᵀ` updates by
   adding `(q ⬝ᵥ s)⁻¹ • vecMulVec s s`.
3. **Householder rank-one residual identity (`Matrix.orthComplement_rankOne_sub_eq`)**: rotating a
   square matrix `G` into the frame `[u | V'u]` and projecting away the rank-one direction
   `(G * Gᵀ) *ᵥ u` produces `V'u * (G' * G'ᵀ) * V'uᵀ` via the Householder complement `V'h` of
   row `0` of `U'ᵀ * G`.

## Main declarations

* `Matrix.snocCol`, `Matrix.snocCol_def`, `Matrix.snocCol_apply_castSucc`,
  `Matrix.snocCol_apply_last`, `Matrix.mul_snocCol`, `Matrix.isUnitaryCols_snocCol`.
* `Matrix.posDef_transpose_mul_mul_of_isUnitaryCols`,
  `Matrix.schurComplement_snocCol_pos_of_posDef`, `Matrix.mul_inv_transpose_mul_snocCol`.
* `Matrix.vecMulVec_mulVec_both`, `Matrix.dotProduct_mul_transpose_mulVec_orth_eq`,
  `Matrix.orthComplement_rankOne_sub_eq`.

## References

* Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, et al., *Query
  Efficient Structured Matrix Learning*, arXiv:2507.19290 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Matrix

section ColumnSnocAndSchur

/-- Append a column vector `v : Fin m → R` as the last column of `A : Matrix (Fin m) (Fin k) R`.
-/
def snocCol {m k : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin k) R) (v : Fin m → R) :
    Matrix (Fin m) (Fin (k + 1)) R :=
  of fun i j ↦ @Fin.snoc k (fun _ ↦ Fin m → R) (fun t l ↦ A l t) v j i

/-- Definitional unfolding of `Matrix.snocCol`. -/
theorem snocCol_def {m k : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin k) R) (v : Fin m → R) :
    snocCol A v = of fun i j ↦ @Fin.snoc k (fun _ ↦ Fin m → R) (fun t l ↦ A l t) v j i := by
  rfl

@[simp, grind =]
theorem snocCol_apply_castSucc {m k : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin k) R)
    (v : Fin m → R) (i : Fin m) (j : Fin k) :
    snocCol A v i j.castSucc = A i j := by
  simp [snocCol]

@[simp, grind =]
theorem snocCol_apply_last {m k : ℕ} {R : Type*} (A : Matrix (Fin m) (Fin k) R)
    (v : Fin m → R) (i : Fin m) :
    snocCol A v i (Fin.last k) = v i := by
  simp [snocCol]

/-- Left multiplication distributes over appending a column: `M * snocCol A v = snocCol (M * A)
(M *ᵥ v)`. -/
theorem mul_snocCol {p m k : ℕ} {R : Type*} [Semiring R] (M : Matrix (Fin p) (Fin m) R)
    (A : Matrix (Fin m) (Fin k) R) (v : Fin m → R) :
    M * snocCol A v = snocCol (M * A) (M *ᵥ v) := by
  ext i j
  cases j using Fin.lastCases with
  | last => simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  | cast j' => simp [Matrix.mul_apply]

private lemma snocCol_submatrix_finSumFinEquiv {m k : ℕ} {R : Type*}
    (A : Matrix (Fin m) (Fin k) R) (v : Fin m → R) :
    (snocCol A v).submatrix id finSumFinEquiv = fromCols A (replicateCol (Fin 1) v) := by
  ext i (j | j)
  · change snocCol A v i (Fin.castAdd 1 j) = A i j
    have hj : Fin.castAdd 1 j = j.castSucc := rfl
    rw [hj, snocCol_apply_castSucc]
  · fin_cases j
    change snocCol A v i (Fin.natAdd k 0) = v i
    have hk : Fin.natAdd k (0 : Fin 1) = Fin.last k := by ext; simp
    rw [hk, snocCol_apply_last]

/-- Appending a unit column `q` orthogonal to all columns of `Q` preserves `IsUnitaryCols` over
`ℝ`. -/
theorem isUnitaryCols_snocCol {n k : ℕ} {Q : Matrix (Fin n) (Fin k) ℝ} {q : Fin n → ℝ}
    (hQ : Q.IsUnitaryCols) (hq1 : q ⬝ᵥ q = 1) (hq_orth : ∀ j : Fin k, (fun i ↦ Q i j) ⬝ᵥ q = 0) :
    (snocCol Q q).IsUnitaryCols := by
  rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simpa [Matrix.mul_apply, dotProduct] using hq1
  · rename_i j'
    have h0 : (fun l ↦ Q l j') ⬝ᵥ q = 0 := hq_orth j'
    rw [dotProduct_comm] at h0
    have hne : Fin.last k ≠ j'.castSucc := (Fin.castSucc_lt_last j').ne'
    simpa [Matrix.mul_apply, dotProduct, hne] using h0
  · rename_i i'
    have hne : i'.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last i').ne
    simpa [Matrix.mul_apply, dotProduct, hne] using hq_orth i'
  · rename_i i' j'
    have hQQ := congrFun (congrFun (isUnitaryCols_iff.mp hQ) i') j'
    rw [conjTranspose_eq_transpose_of_trivial] at hQQ
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hQQ

/-- For a positive-definite real matrix `A` and a matrix `Q` with unitary columns, `Qᵀ * A * Q` is
positive definite. -/
theorem posDef_transpose_mul_mul_of_isUnitaryCols {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Q.IsUnitaryCols) :
    (Qᵀ * A * Q).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hA.conjTranspose_mul_mul_same hQ.mulVec_injective

private lemma transpose_snocCol_mul_snocCol_submatrix {n k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (Q : Matrix (Fin n) (Fin k) ℝ)
    (q : Fin n → ℝ) :
    let R := A * Q
    let M := Qᵀ * R
    let b := Rᵀ *ᵥ q
    let Q' := snocCol Q q
    let R' := A * Q'
    ((Q'ᵀ * R').submatrix finSumFinEquiv finSumFinEquiv) =
      fromBlocks M (replicateCol (Fin 1) b) (replicateRow (Fin 1) b)
        (of fun _ _ : Fin 1 ↦ q ⬝ᵥ (A *ᵥ q)) := by
  intro R M b Q' R'
  have hb_eq : Qᵀ *ᵥ (A *ᵥ q) = b := by
    simp only [b, R, transpose_mul, hA.eq, mulVec_mulVec]
  ext (i | i) (j | j)
  · simp [M, R, Q', R', Matrix.mul_apply, show Fin.castAdd 1 i = i.castSucc from rfl,
      show Fin.castAdd 1 j = j.castSucc from rfl]
  · fin_cases j
    have hcol : (Q'ᵀ * R') i.castSucc (Fin.last k) = (Qᵀ *ᵥ (A *ᵥ q)) i := by
      simp [Q', R', Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hj : Fin.natAdd k (0 : Fin 1) = Fin.last k := by ext; simp
    change (Q'ᵀ * R') (Fin.castAdd 1 i) (Fin.natAdd k 0) = b i
    rw [show Fin.castAdd 1 i = i.castSucc from rfl, hj, hcol, hb_eq]
  · fin_cases i
    have hrow : (Q'ᵀ * R') (Fin.last k) j.castSucc = b j := by
      simp [Q', R', b, R, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    have hi : Fin.natAdd k (0 : Fin 1) = Fin.last k := by ext; simp
    change (Q'ᵀ * R') (Fin.natAdd k 0) (Fin.castAdd 1 j) = b j
    rw [show Fin.castAdd 1 j = j.castSucc from rfl, hi, hrow]
  · fin_cases i; fin_cases j
    have hi : Fin.natAdd k (0 : Fin 1) = Fin.last k := by ext; simp
    change (Q'ᵀ * R') (Fin.natAdd k 0) (Fin.natAdd k 0) = q ⬝ᵥ (A *ᵥ q)
    rw [hi]
    simp [Q', R', Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma dotProduct_inv_mulVec_eq {n k : ℕ}
    (R : Matrix (Fin n) (Fin k) ℝ) (M : Matrix (Fin k) (Fin k) ℝ) (q : Fin n → ℝ) :
    let b := Rᵀ *ᵥ q
    b ⬝ᵥ (M⁻¹ *ᵥ b) = q ⬝ᵥ ((R * M⁻¹ * Rᵀ) *ᵥ q) := by
  intro b
  calc b ⬝ᵥ (M⁻¹ *ᵥ b)
      = (q ᵥ* R) ⬝ᵥ (M⁻¹ *ᵥ (Rᵀ *ᵥ q)) := by
        have hqR : Rᵀ *ᵥ q = q ᵥ* R := mulVec_transpose R q
        rw [show b = Rᵀ *ᵥ q from rfl]; nth_rw 1 [hqR]
    _ = q ⬝ᵥ (R *ᵥ (M⁻¹ *ᵥ (Rᵀ *ᵥ q))) := by rw [← dotProduct_mulVec]
    _ = q ⬝ᵥ ((R * M⁻¹ * Rᵀ) *ᵥ q) := by rw [mulVec_mulVec, mulVec_mulVec]

/-- **Positivity of the rank-one Schur complement**: for positive-definite `A` and orthonormal
`snocCol Q q`, `0 < q ⬝ᵥ ((A - (A * Q) * (Qᵀ * A * Q)⁻¹ * (A * Q)ᵀ) *ᵥ q)`. -/
theorem schurComplement_snocCol_pos_of_posDef {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {Q : Matrix (Fin n) (Fin k) ℝ} {q : Fin n → ℝ}
    (hQ' : (snocCol Q q).IsUnitaryCols) :
    let R := A * Q
    let M := Qᵀ * R
    0 < q ⬝ᵥ ((A - R * M⁻¹ * Rᵀ) *ᵥ q) := by
  intro R M
  have hQ : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] at hQ'
    ext i j
    have h := congrFun (congrFun hQ' i.castSucc) j.castSucc
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using h
  have hAsymm : A.IsSymm := isHermitian_iff_isSymm.mp hA.1
  have hM_pd : M.PosDef := by
    simpa only [M, R, Matrix.mul_assoc] using posDef_transpose_mul_mul_of_isUnitaryCols hA hQ
  have hM'_pd : ((snocCol Q q)ᵀ * (A * snocCol Q q)).PosDef := by
    simpa only [Matrix.mul_assoc] using posDef_transpose_mul_mul_of_isUnitaryCols hA hQ'
  have hblk_pd : (fromBlocks M (replicateCol (Fin 1) (Rᵀ *ᵥ q))
      (replicateRow (Fin 1) (Rᵀ *ᵥ q)) (of fun _ _ : Fin 1 ↦ q ⬝ᵥ (A *ᵥ q))).PosDef := by
    rw [← transpose_snocCol_mul_snocCol_submatrix hAsymm Q q]
    exact hM'_pd.submatrix finSumFinEquiv.injective
  let _ : Invertible M := hM_pd.isUnit.invertible
  let b := Rᵀ *ᵥ q
  let x : Fin k ⊕ Fin 1 → ℝ := Sum.elim (-(M⁻¹ *ᵥ b)) (fun _ ↦ 1)
  have hx0 : x ≠ 0 := fun h ↦ by have h1 := congrFun h (Sum.inr 0); simp [x] at h1
  have hpos := hblk_pd.dotProduct_mulVec_pos hx0
  rw [star_trivial] at hpos
  have hB_t : (replicateCol (Fin 1) b)ᴴ = replicateRow (Fin 1) b := by ext i j; simp
  have h_eq := schur_complement_eq₁₁ (replicateCol (Fin 1) b)
    (of fun _ _ : Fin 1 ↦ q ⬝ᵥ (A *ᵥ q)) (-(M⁻¹ *ᵥ b)) (fun _ : Fin 1 ↦ 1) hM_pd.1
  have hmul_b : replicateCol (Fin 1) b *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = b := by
    ext i; simp [Matrix.mulVec, dotProduct]
  have harg0 : -(M⁻¹ *ᵥ b) + (M⁻¹ * replicateCol (Fin 1) b) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 := by
    rw [← mulVec_mulVec, hmul_b, neg_add_cancel]
  have hsub_eq : (of (fun _ _ : Fin 1 ↦ q ⬝ᵥ (A *ᵥ q)) -
      (replicateCol (Fin 1) b)ᴴ * M⁻¹ * replicateCol (Fin 1) b) =
      of fun _ _ : Fin 1 ↦ q ⬝ᵥ ((A - R * M⁻¹ * Rᵀ) *ᵥ q) := by
    ext i j; fin_cases i; fin_cases j
    have hdot : (replicateCol (Fin 1) b)ᴴ * M⁻¹ * replicateCol (Fin 1) b =
        of fun _ _ : Fin 1 ↦ b ⬝ᵥ (M⁻¹ *ᵥ b) := by
      ext a c; fin_cases a; fin_cases c; rw [hB_t]
      change (b ᵥ* M⁻¹) ⬝ᵥ b = b ⬝ᵥ (M⁻¹ *ᵥ b); rw [← dotProduct_mulVec]
    rw [hdot]; simp only [Matrix.sub_apply, of_apply, sub_mulVec, dotProduct_sub]
    rw [dotProduct_inv_mulVec_eq R M q]
  have hpos' : 0 < star (-(M⁻¹ *ᵥ b) ⊕ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) ᵥ*
      fromBlocks M (replicateCol (Fin 1) b) (replicateCol (Fin 1) b)ᴴ
        (of fun _ _ : Fin 1 ↦ q ⬝ᵥ (A *ᵥ q)) ⬝ᵥ
      (-(M⁻¹ *ᵥ b) ⊕ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) := by
    simpa only [x, b, star_trivial, hB_t, dotProduct_mulVec] using hpos
  rw [h_eq, harg0, star_zero, zero_vecMul, zero_dotProduct, zero_add, hsub_eq] at hpos'
  simpa [dotProduct, Matrix.mulVec, vecMul] using hpos'

/-- **Schur-complement rank-one update for `R * (Qᵀ * R)⁻¹ * Rᵀ`**: for symmetric `A`, when
`M = Qᵀ * (A * Q)` is invertible and the scalar Schur complement `α = q ⬝ᵥ s`
(`s = (A - R * M⁻¹ * Rᵀ) *ᵥ q`) is nonzero, appending query column `q` adds the rank-one update
`α⁻¹ • vecMulVec s s`. -/
theorem mul_inv_transpose_mul_snocCol {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (Q : Matrix (Fin n) (Fin k) ℝ) (q : Fin n → ℝ)
    (hM : IsUnit (Qᵀ * (A * Q)))
    (hα : q ⬝ᵥ ((A - (A * Q) * (Qᵀ * (A * Q))⁻¹ * (A * Q)ᵀ) *ᵥ q) ≠ 0) :
    let R := A * Q
    let M := Qᵀ * R
    let Q' := snocCol Q q
    let R' := A * Q'
    let Δ := R * M⁻¹ * Rᵀ
    let s := (A - Δ) *ᵥ q
    R' * (Q'ᵀ * R')⁻¹ * R'ᵀ = Δ + (q ⬝ᵥ s)⁻¹ • vecMulVec s s := by
  intro R M Q' R' Δ s
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  let b : Fin k → ℝ := Rᵀ *ᵥ q
  let B : Matrix (Fin k) (Fin 1) ℝ := replicateCol (Fin 1) b
  let D : Matrix (Fin 1) (Fin 1) ℝ := of fun _ _ ↦ q ⬝ᵥ (A *ᵥ q)
  let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Q'ᵀ * R'
  let α : ℝ := q ⬝ᵥ s
  have hM'_blk : M'.submatrix e e = fromBlocks M B Bᵀ D := by
    have hBt : Bᵀ = replicateRow (Fin 1) b := by ext i j; simp [B]
    rw [hBt]; exact transpose_snocCol_mul_snocCol_submatrix hA Q q
  let _ : Invertible M := hM.invertible
  have hS_eq : D - Bᵀ * ⅟M * B = of fun _ _ : Fin 1 ↦ α := by
    ext i j; fin_cases i; fin_cases j
    have hBM : (Bᵀ * ⅟M * B) 0 0 = b ⬝ᵥ (M⁻¹ *ᵥ b) := by
      simp only [B, Matrix.mul_apply, transpose_apply, replicateCol_apply, invOf_eq_nonsing_inv,
        Fin.isValue]
      change (b ᵥ* M⁻¹) ⬝ᵥ b = b ⬝ᵥ (M⁻¹ *ᵥ b); rw [← dotProduct_mulVec]
    simp only [Fin.zero_eta, Fin.isValue]; rw [Matrix.sub_apply, hBM]
    change q ⬝ᵥ (A *ᵥ q) - b ⬝ᵥ (M⁻¹ *ᵥ b) = α
    rw [dotProduct_inv_mulVec_eq R M q]; simp [α, s, Δ, sub_mulVec, dotProduct_sub]
  have hS_unit : IsUnit (D - Bᵀ * ⅟M * B) := by
    rw [hS_eq, isUnit_iff_isUnit_det, det_unique]
    simpa [α, s, Δ, M, R] using isUnit_iff_ne_zero.mpr hα
  let _ : Invertible (D - Bᵀ * ⅟M * B) := hS_unit.invertible
  let _ : Invertible (fromBlocks M B Bᵀ D) := fromBlocks₁₁Invertible M B Bᵀ D
  have hS_inv : ⅟(D - Bᵀ * ⅟M * B) = α⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [invOf_eq_nonsing_inv, hS_eq]; ext i j; fin_cases i; fin_cases j
    rw [inv_subsingleton]; simp [Ring.inverse_eq_inv']
  let W : Matrix (Fin k ⊕ Fin 1) (Fin 1) ℝ :=
    fromRows (-(M⁻¹ * B)) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hMinv_blk : (M'.submatrix e e)⁻¹ =
      fromBlocks M⁻¹ 0 0 0 + W * (α⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * Wᵀ := by
    rw [hM'_blk, ← invOf_eq_nonsing_inv, invOf_fromBlocks₁₁_eq, hS_inv]
    simp only [W, invOf_eq_nonsing_inv, transpose_fromRows, transpose_neg, transpose_mul,
      transpose_one]
    have hM_symm : M.IsSymm := by simp [M, R, Matrix.mul_assoc, IsSymm, transpose_mul, hA.eq]
    have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, hM_symm.eq]
    rw [hMinv_symm, fromRows_mul, fromRows_mul_fromCols]
    ext (i | i) (j | j) <;> simp [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
  have hR'_blk : R'.submatrix id e = fromCols R (replicateCol (Fin 1) (A *ᵥ q)) := by
    rw [show R' = snocCol R (A *ᵥ q) from mul_snocCol A Q q]
    exact snocCol_submatrix_finSumFinEquiv R (A *ᵥ q)
  have hRW : fromCols R (replicateCol (Fin 1) (A *ᵥ q)) * W = replicateCol (Fin 1) s := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_neg, neg_add_eq_sub]
    ext i j; fin_cases j
    simp only [Matrix.sub_apply, replicateCol_apply, s, Δ, sub_mulVec, Pi.sub_apply]
    congr 1
    change (R *ᵥ (M⁻¹ *ᵥ b)) i = ((R * M⁻¹ * Rᵀ) *ᵥ q) i
    simp only [b, mulVec_mulVec, Matrix.mul_assoc]
  let Rc := fromCols R (replicateCol (Fin 1) (A *ᵥ q))
  have hterm1 : Rc * fromBlocks M⁻¹ 0 0 0 * Rcᵀ = Δ := by
    rw [fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]; simp [Δ]
  have hterm2 : (Rc * W) * (α⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (Rc * W)ᵀ =
      α⁻¹ • vecMulVec s s := by
    rw [hRW]; ext i j; simp [Matrix.mul_apply, Matrix.mul_smul, vecMulVec_apply, mul_assoc]
  have hsub_eq : R' * M'⁻¹ * R'ᵀ =
      (R'.submatrix id e) * (M'.submatrix e e)⁻¹ * (R'.submatrix id e)ᵀ := by
    rw [inv_submatrix_equiv, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]; rfl
  calc R' * M'⁻¹ * R'ᵀ
      = (R'.submatrix id e) * (M'.submatrix e e)⁻¹ * (R'.submatrix id e)ᵀ := hsub_eq
    _ = Rc * (fromBlocks M⁻¹ 0 0 0 + W * (α⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * Wᵀ) * Rcᵀ := by
        rw [hR'_blk, hMinv_blk]
    _ = Rc * fromBlocks M⁻¹ 0 0 0 * Rcᵀ +
        (Rc * W) * (α⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * (Rc * W)ᵀ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_mul]
    _ = Δ + α⁻¹ • vecMulVec s s := by rw [hterm1, hterm2]

/-- Outer product identity `vecMulVec (A *ᵥ v) (A *ᵥ w) = A * vecMulVec v w * Aᵀ`. -/
theorem vecMulVec_mulVec_both {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (v w : Fin k → ℝ) :
    vecMulVec (A *ᵥ v) (A *ᵥ w) = A * vecMulVec v w * Aᵀ := by
  ext i j
  simp only [vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Frame-projection identities for an orthogonal matrix `U'` whose column `0` is `u`: recovers
`(G * Gᵀ) *ᵥ u = U' *ᵥ (H *ᵥ h1)` and `u ⬝ᵥ ((G * Gᵀ) *ᵥ u) = h1 ⬝ᵥ h1` for `H = U'ᵀ * G` and
`h1 = H ⟨0, hr1⟩`. -/
theorem dotProduct_mul_transpose_mulVec_orth_eq {r : ℕ} (hr1 : 1 ≤ r)
    (u : Fin r → ℝ) (U' : Matrix (Fin r) (Fin r) ℝ) (hU' : U' ∈ unitaryGroup (Fin r) ℝ)
    (hU'col0 : ∀ i : Fin r, U' i ⟨0, hr1⟩ = u i) (G : Matrix (Fin r) (Fin r) ℝ) :
    let H := U'ᵀ * G
    let h1 : Fin r → ℝ := H ⟨0, hr1⟩
    let e0 : Fin r → ℝ := Pi.single ⟨0, hr1⟩ 1
    U' *ᵥ e0 = u ∧ G = U' * H ∧ (H * Hᵀ) *ᵥ e0 = H *ᵥ h1 ∧
      (G * Gᵀ) *ᵥ u = U' *ᵥ (H *ᵥ h1) ∧ u ⬝ᵥ ((G * Gᵀ) *ᵥ u) = h1 ⬝ᵥ h1 := by
  intro H h1 e0
  have hU'_mul_t : U' * U'ᵀ = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hU'
  have ht_U'_mul : U'ᵀ * U' = 1 := by
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hU'
  have hUe0 : U' *ᵥ e0 = u := by
    ext i; simp only [Matrix.mulVec, dotProduct, e0]
    rw [Finset.sum_eq_single ⟨0, hr1⟩]
    · simp [hU'col0 i]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hG_eq : G = U' * H := by
    rw [show H = U'ᵀ * G from rfl, ← Matrix.mul_assoc, hU'_mul_t, Matrix.one_mul]
  have hHH_e0 : (H * Hᵀ) *ᵥ e0 = H *ᵥ h1 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, transpose_apply, e0]
    rw [Finset.sum_eq_single ⟨0, hr1⟩]
    · simp [h1]
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hSu : (G * Gᵀ) *ᵥ u = U' *ᵥ (H *ᵥ h1) := by
    rw [← hUe0, hG_eq, transpose_mul]
    have hassoc : ((U' * H) * (Hᵀ * U'ᵀ)) *ᵥ (U' *ᵥ e0) =
        U' *ᵥ ((H * Hᵀ) *ᵥ (U'ᵀ *ᵥ (U' *ᵥ e0))) := by
      simp only [Matrix.mul_assoc, mulVec_mulVec]
    have hUUe0 : U'ᵀ *ᵥ (U' *ᵥ e0) = e0 := by rw [mulVec_mulVec, ht_U'_mul, one_mulVec]
    rw [hassoc, hUUe0, hHH_e0]
  have huSu : u ⬝ᵥ ((G * Gᵀ) *ᵥ u) = h1 ⬝ᵥ h1 := by
    rw [hSu, ← hUe0, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ht_U'_mul, one_mulVec,
      ← hHH_e0]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, transpose_apply, e0]
    rw [Finset.sum_eq_single ⟨0, hr1⟩]
    · simp only [Pi.single_eq_same, one_mul]
      rw [Finset.sum_eq_single ⟨0, hr1⟩]
      · simp [h1]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨hUe0, hG_eq, hHH_e0, hSu, huSu⟩

private lemma extractTrailingCols_one_mul_transpose {r : ℕ} (hr1 : 1 ≤ r)
    (M : Matrix (Fin (r - 1)) (Fin (r - 1)) ℝ) (i j : Fin r) :
    let E := extractTrailingCols hr1 (1 : Matrix (Fin r) (Fin r) ℝ)
    (E * M * Eᵀ) i j = if hi : i.val < 1 then 0 else if hj : j.val < 1 then 0 else
      M ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ := by
  intro E
  simp only [Matrix.mul_apply, E, extractTrailingCols_apply, Matrix.one_apply, transpose_apply]
  split_ifs with hi hj
  · exact Finset.sum_eq_zero fun _ _ ↦ mul_eq_zero_of_left
      (Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_left (by
        have hne : i ≠ ⟨1 + k.val, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [hne]) _) _
  · exact Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_right _ (by
      have hne : j ≠ ⟨1 + l.val, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [hne])
  · have hj1 : (⟨1 + (j.val - 1), by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
    have hi1 : (⟨1 + (i.val - 1), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
    rw [Finset.sum_eq_single ⟨j.val - 1, by omega⟩]
    · simp only [hj1, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
      · simp only [hi1, ↓reduceIte, one_mul]
      · intro k _ hk; simp [show i ≠ ⟨1 + k.val, by omega⟩ from fun h ↦
          hk (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l _ hl; simp [show j ≠ ⟨1 + l.val, by omega⟩ from fun h ↦
        hl (Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega))]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Rank-one residual identity for the Householder step: if `H = U'ᵀ * G` where `U' = [u | V'u]`
is orthogonal (`U'ᵀ * U' = 1`), `h₁` is row `0` of `H`, `H₂` is rows `1..r-1` of `H`, and
`G' = H₂ * V'h` where `V'h` is the Householder complement of `h₁ / ‖h₁‖`, then whenever `h₁ ≠ 0`,
subtracting the rank-one projection along `(G * Gᵀ) *ᵥ u` from `G * Gᵀ` yields `V'u * (G' * G'ᵀ)
* V'uᵀ`. -/
theorem orthComplement_rankOne_sub_eq {r : ℕ} (hr1 : 1 ≤ r)
    {u : Fin r → ℝ} (hu : u ⬝ᵥ u = 1)
    {V'u : Matrix (Fin r) (Fin (r - 1)) ℝ} (hV'u : V'u.IsUnitaryCols)
    (horth_u : (replicateCol (Fin 1) u)ᵀ * V'u = 0)
    (G : Matrix (Fin r) (Fin r) ℝ)
    (h1_ne : (let U' := concatOrthonormalCols hr1 (replicateCol (Fin 1) u) V'u
        (U'ᵀ * G) ⟨0, hr1⟩) ≠ 0) :
    let U' := concatOrthonormalCols hr1 (replicateCol (Fin 1) u) V'u
    let H := U'ᵀ * G
    let h1 : Fin r → ℝ := H ⟨0, hr1⟩
    let H2 : Matrix (Fin (r - 1)) (Fin r) ℝ := of fun i j ↦ H ⟨1 + i.val, by omega⟩ j
    let wh : Fin r → ℝ := (Real.sqrt (h1 ⬝ᵥ h1))⁻¹ • h1
    let V'h := householderComplement hr1 (replicateCol (Fin 1) wh)
    let G' := H2 * V'h
    let S := G * Gᵀ
    S - (u ⬝ᵥ (S *ᵥ u))⁻¹ • vecMulVec (S *ᵥ u) (S *ᵥ u) = V'u * (G' * G'ᵀ) * V'uᵀ := by
  intro U' H h1 H2 wh V'h G' S
  have hU_cols : (replicateCol (Fin 1) u).IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i; fin_cases j; simpa [Matrix.mul_apply, dotProduct] using hu
  have hU'_mem : U' ∈ unitaryGroup (Fin r) ℝ :=
    concatOrthonormalCols_mem_unitaryGroup hr1 hU_cols hV'u
      (by simpa [conjTranspose_eq_transpose_of_trivial] using horth_u)
  have hU'col0 : ∀ i : Fin r, U' i ⟨0, hr1⟩ = u i := fun i ↦ by
    simp [U', concatOrthonormalCols_apply]
  obtain ⟨_, hG_eq, _, hSu, huSu⟩ :=
    dotProduct_mul_transpose_mulVec_orth_eq hr1 u U' hU'_mem hU'col0 G
  have hS_eq : S = U' * (H * Hᵀ) * U'ᵀ := by
    calc S = (U' * H) * (U' * H)ᵀ := by rw [show S = G * Gᵀ from rfl, hG_eq]
      _ = U' * (H * Hᵀ) * U'ᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have h11 : 0 < h1 ⬝ᵥ h1 := by
    have hne : ∃ i : Fin r, h1 i ≠ 0 := by
      by_contra h; push Not at h; exact h1_ne (funext h)
    obtain ⟨i₀, hi₀⟩ := hne
    simpa [dotProduct, sq] using Finset.sum_pos' (fun i _ ↦ sq_nonneg (h1 i))
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hwh_norm : wh ⬝ᵥ wh = 1 := by
    simp only [wh, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h11.le, inv_mul_cancel₀ h11.ne']
  have hWh_cols : (replicateCol (Fin 1) wh).IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i; fin_cases j; simpa [Matrix.mul_apply, dotProduct] using hwh_norm
  have hV'h_proj : V'h * V'hᵀ = 1 - replicateCol (Fin 1) wh * (replicateCol (Fin 1) wh)ᵀ := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      householderComplement_mul_conjTranspose_eq_one_sub hr1 hWh_cols
  let E : Matrix (Fin r) (Fin (r - 1)) ℝ := extractTrailingCols hr1 (1 : Matrix (Fin r) (Fin r) ℝ)
  have hUE : U' * E = V'u := by
    ext i j; simp only [Matrix.mul_apply, E, extractTrailingCols_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ⟨1 + j.val, by omega⟩]
    · simp [U', concatOrthonormalCols_apply]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hHh1_0 : (H *ᵥ h1) ⟨0, hr1⟩ = h1 ⬝ᵥ h1 := by simp [Matrix.mulVec, dotProduct, h1]
  have hcore : H * Hᵀ - (h1 ⬝ᵥ h1)⁻¹ • vecMulVec (H *ᵥ h1) (H *ᵥ h1) = E * (G' * G'ᵀ) * Eᵀ := by
    ext i j
    rw [extractTrailingCols_one_mul_transpose hr1 (G' * G'ᵀ) i j]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    have hne : h1 ⬝ᵥ h1 ≠ 0 := h11.ne'
    by_cases hi : i.val < 1 <;> by_cases hj : j.val < 1
    · have hi0 : i = ⟨0, hr1⟩ := Fin.ext (by dsimp; omega)
      have hj0 : j = ⟨0, hr1⟩ := Fin.ext (by dsimp; omega)
      subst hi0; subst hj0
      have hHH00 : (H * Hᵀ) ⟨0, hr1⟩ ⟨0, hr1⟩ = h1 ⬝ᵥ h1 := by
        simp [Matrix.mul_apply, dotProduct, h1]
      simp only [hi, ↓reduceDIte, hHh1_0, hHH00]; field_simp; ring
    · have hi0 : i = ⟨0, hr1⟩ := Fin.ext (by dsimp; omega)
      subst hi0
      have hHH0j : (H * Hᵀ) ⟨0, hr1⟩ j = (H *ᵥ h1) j := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, h1, mul_comm]
      simp only [hi, ↓reduceDIte, hHh1_0, hHH0j]; field_simp; ring
    · have hj0 : j = ⟨0, hr1⟩ := Fin.ext (by dsimp; omega)
      subst hj0
      have hHHi0 : (H * Hᵀ) i ⟨0, hr1⟩ = (H *ᵥ h1) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, h1]
      simp only [hi, hj, ↓reduceDIte, hHh1_0, hHHi0]; field_simp; ring
    · simp only [hi, hj, ↓reduceDIte]
      have hG'G' : G' * G'ᵀ = H2 * H2ᵀ - (h1 ⬝ᵥ h1)⁻¹ • vecMulVec (H2 *ᵥ h1) (H2 *ᵥ h1) := by
        calc G' * G'ᵀ
            = H2 * (1 - replicateCol (Fin 1) wh * (replicateCol (Fin 1) wh)ᵀ) * H2ᵀ := by
                simp only [G', transpose_mul, ← Matrix.mul_assoc]
                rw [Matrix.mul_assoc H2 V'h V'hᵀ, hV'h_proj]
          _ = H2 * H2ᵀ - (H2 * replicateCol (Fin 1) wh) * (H2 * replicateCol (Fin 1) wh)ᵀ := by
                simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, transpose_mul,
                  Matrix.mul_assoc]
          _ = H2 * H2ᵀ - (h1 ⬝ᵥ h1)⁻¹ • vecMulVec (H2 *ᵥ h1) (H2 *ᵥ h1) := by
                congr 1; ext a b
                have hrow (c : Fin (r - 1)) :
                    (∑ j : Fin r, H2 c j * replicateCol (Fin 1) wh j 0) =
                    (Real.sqrt (h1 ⬝ᵥ h1))⁻¹ * (H2 *ᵥ h1) c := by
                  simp only [replicateCol_apply, wh, Pi.smul_apply, smul_eq_mul,
                    Matrix.mulVec, dotProduct, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
                simp only [Matrix.mul_apply, transpose_apply, Finset.univ_unique,
                  Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Matrix.smul_apply,
                  smul_eq_mul, vecMulVec_apply]
                rw [hrow a, hrow b]
                calc ((Real.sqrt (h1 ⬝ᵥ h1))⁻¹ * (H2 *ᵥ h1) a) *
                      ((Real.sqrt (h1 ⬝ᵥ h1))⁻¹ * (H2 *ᵥ h1) b)
                    = ((Real.sqrt (h1 ⬝ᵥ h1))⁻¹ * (Real.sqrt (h1 ⬝ᵥ h1))⁻¹) *
                        ((H2 *ᵥ h1) a * (H2 *ᵥ h1) b) := by ring
                  _ = (h1 ⬝ᵥ h1)⁻¹ * ((H2 *ᵥ h1) a * (H2 *ᵥ h1) b) := by
                        rw [← mul_inv, Real.mul_self_sqrt h11.le]
      rw [hG'G']
      simp only [Matrix.sub_apply, Matrix.mul_apply, transpose_apply, Matrix.smul_apply,
        smul_eq_mul, vecMulVec_apply, Matrix.mulVec, dotProduct]
      have hi' : (⟨1 + (i.val - 1), by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
      have hj' : (⟨1 + (j.val - 1), by omega⟩ : Fin r) = j := Fin.ext (by dsimp; omega)
      simp [H2, hi', hj']
  calc S - (u ⬝ᵥ (S *ᵥ u))⁻¹ • vecMulVec (S *ᵥ u) (S *ᵥ u)
      = U' * (H * Hᵀ) * U'ᵀ -
          (h1 ⬝ᵥ h1)⁻¹ • vecMulVec (U' *ᵥ (H *ᵥ h1)) (U' *ᵥ (H *ᵥ h1)) := by
        rw [huSu, hSu, hS_eq]
    _ = U' * (H * Hᵀ - (h1 ⬝ᵥ h1)⁻¹ • vecMulVec (H *ᵥ h1) (H *ᵥ h1)) * U'ᵀ := by
        rw [vecMulVec_mulVec_both]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = U' * (E * (G' * G'ᵀ) * Eᵀ) * U'ᵀ := by rw [hcore]
    _ = (U' * E) * (G' * G'ᵀ) * (U' * E)ᵀ := by
        rw [show (U' * E)ᵀ = Eᵀ * U'ᵀ from transpose_mul U' E]; simp only [Matrix.mul_assoc]
    _ = V'u * (G' * G'ᵀ) * V'uᵀ := by rw [hUE]

end ColumnSnocAndSchur

end Matrix
