module

public import PaperLib.Optimization.NonlinearProgramming.OrthantQuadraticProgram.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Equicorrelated and Bivariate Orthant Quadratic Programs

This module develops closed-form linear algebra, reverse Cholesky factorizations, orthant
quadratic-programming solutions, bivariate correlation regime classifications, and sharpness
witnesses for equicorrelated matrices `R_k(ρ) = (1 - ρ) I_k + ρ 1 1ᵀ`:

1. **Equicorrelated matrices**: `PaperLib.OrthantQuadraticProgram.equicorrMatrix`, symmetry,
   standardization, exact determinant `(1 - ρ) ^ (k - 1) * (1 + (k - 1) * ρ)`,
   positive-definiteness iff `-1 / (k - 1) < ρ ∧ ρ < 1` (for `k ≥ 2`; unconditional for `k = 1`),
   explicit inverse `(1 - ρ)⁻¹ • 1 - (ρ / ((1 - ρ) * (1 + (k - 1) * ρ))) • ones`, action on
   all-ones vectors, and exact orthant QP solution at constant positive thresholds.
2. **Lower-triangular reverse Cholesky factor**:
   `PaperLib.OrthantQuadraticProgram.equicorrInvLowerChol`, lower triangularity, positive diagonal
   entries, row constancy below the diagonal, exact Gram reconstruction
   `Cᵀ * C = (equicorrMatrix k ρ)⁻¹`, and closed-form strictly positive row sums
   `(C *ᵥ 1) i = √((1 - ρ) / (p_ρ(i - 1) * p_ρ(i))) > 0`.
3. **Bivariate correlation specialization (`k = 2`)**:
   `PaperLib.OrthantQuadraticProgram.corrMatrix2`, `PaperLib.OrthantQuadraticProgram.corrFactor2`,
   `PaperLib.OrthantQuadraticProgram.corrInvFactor2`, Cholesky and inverse-transpose identities, and
   the complete regime classification of the orthant QP at `![1, s]` (`s ≤ 1`) across the interior
   regime (`ρ < s`, `activeSet = univ`, `aBar = ![1, s]`) and the boundary/face regime (`s ≤ ρ`,
   `activeSet = {0}`, `aBar = ![1, ρ]`, `(C *ᵥ aBar) 1 = 0`).
4. **Non-vacuity and sharpness witnesses**: explicit `Fin 2` witnesses for interior and boundary
   regimes, non-minimizer separation, and the counterexample `S = corrMatrix2 (-1/2)`,
   `a = ![1, -1/4]` where `1 ∈ activeSet S a` yet `orthantQPMinimizer S a 1 = -1/4 < 0`.

## Main declarations

* `PaperLib.OrthantQuadraticProgram.equicorrMatrix`: `k × k` equicorrelated matrix with `1` on
  the diagonal and `ρ` off the diagonal.
* `PaperLib.OrthantQuadraticProgram.det_equicorrMatrix`,
  `PaperLib.OrthantQuadraticProgram.posDef_equicorrMatrix_iff`,
  `PaperLib.OrthantQuadraticProgram.inv_equicorrMatrix`,
  `PaperLib.OrthantQuadraticProgram.inv_equicorrMatrix_mulVec_const`: determinant,
  positive-definiteness criterion, explicit inverse, and action on constant vectors.
* `PaperLib.OrthantQuadraticProgram.activeSet_equicorrMatrix_const`,
  `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer_equicorrMatrix_const`,
  `PaperLib.OrthantQuadraticProgram.quadForm_inv_equicorrMatrix_const`: constant-threshold orthant
  QP solution for `equicorrMatrix`.
* `PaperLib.OrthantQuadraticProgram.equicorrInvLowerChol`,
  `PaperLib.OrthantQuadraticProgram.transpose_mul_self_equicorrInvLowerChol`,
  `PaperLib.OrthantQuadraticProgram.equicorrInvLowerChol_mulVec_ones`,
  `PaperLib.OrthantQuadraticProgram.equicorrInvLowerChol_mulVec_ones_pos`: lower-triangular reverse
  Cholesky factor of `(equicorrMatrix k ρ)⁻¹` and strict positivity of its row sums.
* `PaperLib.OrthantQuadraticProgram.corrMatrix2`, `PaperLib.OrthantQuadraticProgram.corrFactor2`,
  `PaperLib.OrthantQuadraticProgram.corrInvFactor2`: bivariate correlation matrix,
  upper-triangular Cholesky factor `A`, and lower-triangular inverse-transpose `C = (Aᵀ)⁻¹`.
* `PaperLib.OrthantQuadraticProgram.activeSet_corrMatrix2_of_lt`,
  `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer_corrMatrix2_of_lt`,
  `PaperLib.OrthantQuadraticProgram.quadForm_inv_corrMatrix2_of_lt`,
  `PaperLib.OrthantQuadraticProgram.activeSet_corrMatrix2_of_le`,
  `PaperLib.OrthantQuadraticProgram.orthantQPMinimizer_corrMatrix2_of_le`,
  `PaperLib.OrthantQuadraticProgram.quadForm_inv_corrMatrix2_of_le`: complete bivariate orthant QP
  solution for `a = ![1, s]`.
* `PaperLib.OrthantQuadraticProgram.exists_active_neg_coord_fin_two`: sharpness witness on
  `Fin 2`.
-/

public section

open Matrix

namespace PaperLib.OrthantQuadraticProgram

/-! ### 1. Equicorrelated matrices, determinants, inverses, and orthant solutions -/

section Equicorrelated

/-- The `k × k` equicorrelated matrix with `1` on the diagonal and `ρ` off the diagonal. -/
def equicorrMatrix (k : ℕ) (ρ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else ρ

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.equicorrMatrix`. -/
theorem equicorrMatrix_def (k : ℕ) (ρ : ℝ) :
    equicorrMatrix k ρ = Matrix.of fun i j ↦ if i = j then 1 else ρ := by
  rfl

/-- Coordinate entry formula for `PaperLib.OrthantQuadraticProgram.equicorrMatrix`. -/
@[grind =]
theorem equicorrMatrix_apply (k : ℕ) (ρ : ℝ) (i j : Fin k) :
    equicorrMatrix k ρ i j = if i = j then 1 else ρ := by
  rfl

/-- `equicorrMatrix k ρ` decomposes as `(1 - ρ) • 1 + ρ • ones`. -/
theorem equicorrMatrix_eq_smul_one_add (k : ℕ) (ρ : ℝ) :
    equicorrMatrix k ρ =
      (1 - ρ) • (1 : Matrix (Fin k) (Fin k) ℝ) + ρ • Matrix.of fun _ _ ↦ 1 := by
  ext i j
  by_cases h : i = j <;> simp [equicorrMatrix_apply, h]

/-- Every equicorrelated matrix is symmetric. -/
theorem isSymm_equicorrMatrix (k : ℕ) (ρ : ℝ) : (equicorrMatrix k ρ).IsSymm := by
  ext i j
  by_cases h : i = j
  · subst h; simp [equicorrMatrix_apply]
  · simp [equicorrMatrix_apply, h, Ne.symm h]

/-- Every equicorrelated matrix is standardized (unit diagonal). -/
theorem isStandardized_equicorrMatrix (k : ℕ) (ρ : ℝ) : (equicorrMatrix k ρ).IsStandardized :=
  isStandardized_iff.mpr fun i ↦ by simp [equicorrMatrix_apply]

/-- Closed-form quadratic form of `equicorrMatrix k ρ`:
`quadForm (equicorrMatrix k ρ) x = (1 - ρ) * ∑ i, (x i)^2 + ρ * (∑ i, x i)^2`. -/
theorem quadForm_equicorrMatrix (k : ℕ) (ρ : ℝ) (x : Fin k → ℝ) :
    quadForm (equicorrMatrix k ρ) x = (1 - ρ) * ∑ i, (x i) ^ 2 + ρ * (∑ i, x i) ^ 2 := by
  rw [quadForm_apply, equicorrMatrix_eq_smul_one_add, add_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : x ⬝ᵥ x = ∑ i, (x i) ^ 2 := by simp [dotProduct, sq]
  have h2 : x ⬝ᵥ ((Matrix.of fun _ _ : Fin k ↦ (1 : ℝ)) *ᵥ x) = (∑ i, x i) ^ 2 := by
    simp only [dotProduct, mulVec, of_apply, one_mul, sq]
    rw [← Finset.sum_mul]
  rw [h1, h2]

/-- The `1 × 1` equicorrelated matrix equals `1` and is positive definite for every `ρ : ℝ`. -/
theorem posDef_equicorrMatrix_one (ρ : ℝ) : (equicorrMatrix 1 ρ).PosDef := by
  have heq : equicorrMatrix 1 ρ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [equicorrMatrix_apply]
  rw [heq]
  exact PosDef.one

private lemma sum_sq_fin_cauchy_schwarz {k : ℕ} (x : Fin k → ℝ) :
    (∑ i : Fin k, x i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (x i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) x (fun _ ↦ 1)
  simpa [mul_comm] using h

private lemma sum_fin_two_support {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℝ)
    (hf : ∀ i : Fin k, i.val ≠ 0 → i.val ≠ 1 → f i = 0) :
    ∑ i : Fin k, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  have h1mem : (⟨1, by omega⟩ : Fin k) ∈ Finset.univ.erase ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩),
    ← Finset.add_sum_erase _ _ h1mem]
  have hrest : ∑ i ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      hf i (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h))
        (fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h))
  rw [hrest, add_zero]

/-- For `k ≥ 2`, `equicorrMatrix k ρ` is positive definite if and only if `-1 / (k - 1) < ρ < 1`. -/
theorem posDef_equicorrMatrix_iff {k : ℕ} (hk : 2 ≤ k) (ρ : ℝ) :
    (equicorrMatrix k ρ).PosDef ↔ -1 / ((k : ℝ) - 1) < ρ ∧ ρ < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  constructor
  · intro hpos
    let e01 : Fin k → ℝ := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0
    have he01_ne : e01 ≠ 0 := fun h0 ↦ by simpa [e01] using congrFun h0 ⟨0, by omega⟩
    have hq1 : 0 < quadForm (equicorrMatrix k ρ) e01 := quadForm_pos_of_posDef hpos he01_ne
    rw [quadForm_equicorrMatrix] at hq1
    have hsum1 : ∑ i : Fin k, e01 i = 0 := by
      rw [sum_fin_two_support hk e01 fun i h0 h1 ↦ by simp [e01, h0, h1]]; simp [e01]
    have hsq1 : ∑ i : Fin k, (e01 i) ^ 2 = 2 := by
      rw [sum_fin_two_support hk (fun i ↦ (e01 i) ^ 2) fun i h0 h1 ↦ by simp [e01, h0, h1]]
      norm_num [e01]
    rw [hsum1, hsq1] at hq1
    have hones_ne : (fun _ : Fin k ↦ (1 : ℝ)) ≠ 0 := fun h0 ↦ by
      simpa using congrFun h0 ⟨0, by omega⟩
    have hq2 : 0 < quadForm (equicorrMatrix k ρ) (fun _ ↦ 1) :=
      quadForm_pos_of_posDef hpos hones_ne
    rw [quadForm_equicorrMatrix] at hq2
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hq2
    have hpos_lin : 0 < 1 + ((k : ℝ) - 1) * ρ := by nlinarith
    exact ⟨(div_lt_iff₀ hk_pos).mpr (by linarith), by linarith⟩
  · rintro ⟨hgt, hlt1⟩
    have hpos_lin : 0 < 1 + ((k : ℝ) - 1) * ρ := by
      have := (div_lt_iff₀ hk_pos).mp hgt; linarith
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (isSymm_equicorrMatrix k ρ)) fun x hx ↦ ?_
    change 0 < x ⬝ᵥ (equicorrMatrix k ρ *ᵥ x)
    rw [← quadForm_apply]
    rw [quadForm_equicorrMatrix]
    have hsq_pos : 0 < ∑ i : Fin k, (x i) ^ 2 := by
      have ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (x i))
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    have hcs := sum_sq_fin_cauchy_schwarz x
    by_cases hρ : 0 ≤ ρ
    · have h1 : 0 ≤ ρ * (∑ i : Fin k, x i) ^ 2 := mul_nonneg hρ (sq_nonneg _)
      have h2 : 0 < (1 - ρ) * ∑ i : Fin k, (x i) ^ 2 := mul_pos (by linarith) hsq_pos
      linarith
    · push Not at hρ
      have h1 : ρ * ((k : ℝ) * ∑ i : Fin k, (x i) ^ 2) ≤ ρ * (∑ i : Fin k, x i) ^ 2 :=
        mul_le_mul_of_nonpos_left hcs hρ.le
      have h2 : 0 < (1 + ((k : ℝ) - 1) * ρ) * ∑ i : Fin k, (x i) ^ 2 :=
        mul_pos hpos_lin hsq_pos
      nlinarith

/-- Explicit determinant of `equicorrMatrix k ρ`:
`(equicorrMatrix k ρ).det = (1 - ρ) ^ (k - 1) * (1 + (k - 1) * ρ)` for `k ≥ 1`. -/
theorem det_equicorrMatrix {k : ℕ} (hk : 1 ≤ k) (ρ : ℝ) :
    (equicorrMatrix k ρ).det = (1 - ρ) ^ (k - 1) * (1 + ((k : ℝ) - 1) * ρ) := by
  by_cases hρ : ρ = 1
  · subst hρ
    by_cases hk1 : k = 1
    · subst hk1
      have heq : equicorrMatrix 1 1 = 1 := by
        ext i j; fin_cases i; fin_cases j; simp [equicorrMatrix_apply]
      rw [heq, det_one]; norm_num
    · have hzero : (equicorrMatrix k 1).det = 0 :=
        det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])
          (by ext c; simp [equicorrMatrix_apply])
      rw [hzero, sub_self, zero_pow (by omega), zero_mul]
  · have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ)
    have hfactor : equicorrMatrix k ρ =
        (1 - ρ) • ((1 : Matrix (Fin k) (Fin k) ℝ) +
          Matrix.replicateCol Unit (fun _ : Fin k ↦ ρ / (1 - ρ)) *
          Matrix.replicateRow Unit (fun _ : Fin k ↦ (1 : ℝ))) := by
      ext i j
      rw [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique]
      simp only [equicorrMatrix_apply, replicateCol_apply, replicateRow_apply, mul_one, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Matrix.one_apply_eq]; field_simp; ring
      · simp only [hij, ↓reduceIte, Matrix.one_apply_ne hij, zero_add]; field_simp
    rw [hfactor, det_smul, Fintype.card_fin, det_one_add_replicateCol_mul_replicateRow]
    simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : (1 - ρ) ^ k = (1 - ρ) ^ (k - 1) * (1 - ρ) := by
      cases k with
      | zero => omega
      | succ n => simp [pow_succ]
    rw [hpow, mul_assoc]; congr 1; field_simp; ring

/-- Explicit Sherman–Morrison inverse of `equicorrMatrix k ρ` whenever `1 - ρ ≠ 0` and
`1 + (k - 1) * ρ ≠ 0`. -/
theorem inv_equicorrMatrix (k : ℕ) {ρ : ℝ} (h1 : 1 - ρ ≠ 0) (h2 : 1 + ((k : ℝ) - 1) * ρ ≠ 0) :
    (equicorrMatrix k ρ)⁻¹ =
      (1 - ρ)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) -
        (ρ / ((1 - ρ) * (1 + ((k : ℝ) - 1) * ρ))) • Matrix.of fun _ _ ↦ 1 := by
  let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun _ _ ↦ 1
  have hJJ : J * J = (k : ℝ) • J := by ext i j; simp [J, Matrix.mul_apply]
  refine inv_eq_left_inv ?_
  rw [equicorrMatrix_eq_smul_one_add]
  change ((1 - ρ)⁻¹ • (1 : Matrix (Fin k) (Fin k) ℝ) -
      (ρ / ((1 - ρ) * (1 + ((k : ℝ) - 1) * ρ))) • J) * ((1 - ρ) • 1 + ρ • J) = 1
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hJJ, smul_smul]
  set d : ℝ := 1 + ((k : ℝ) - 1) * ρ with hd
  have h1d : (1 - ρ) * d ≠ 0 := mul_ne_zero h1 h2
  have hcoeff : ρ * (1 - ρ)⁻¹ -
      ((1 - ρ) * (ρ / ((1 - ρ) * d)) + ρ * (ρ / ((1 - ρ) * d) * (k : ℝ))) = 0 := by
    apply mul_right_cancel₀ h1d
    rw [zero_mul, sub_mul, add_mul]
    have ha : ρ * (1 - ρ)⁻¹ * ((1 - ρ) * d) = ρ * d := by
      calc ρ * (1 - ρ)⁻¹ * ((1 - ρ) * d) = ρ * ((1 - ρ)⁻¹ * (1 - ρ)) * d := by ring
        _ = ρ * d := by rw [inv_mul_cancel₀ h1, mul_one]
    have hb : (1 - ρ) * (ρ / ((1 - ρ) * d)) * ((1 - ρ) * d) = (1 - ρ) * ρ := by
      rw [mul_assoc, div_mul_cancel₀ _ h1d]
    have hc : ρ * (ρ / ((1 - ρ) * d) * (k : ℝ)) * ((1 - ρ) * d) = ρ * ρ * (k : ℝ) := by
      calc ρ * (ρ / ((1 - ρ) * d) * (k : ℝ)) * ((1 - ρ) * d)
          = ρ * (ρ / ((1 - ρ) * d) * ((1 - ρ) * d)) * (k : ℝ) := by ring
        _ = ρ * ρ * (k : ℝ) := by rw [div_mul_cancel₀ _ h1d]
    rw [ha, hb, hc, hd]; ring
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, J, of_apply,
    mul_one, mul_inv_cancel₀ h1, one_mul]
  linarith

/-- Action of `(equicorrMatrix k ρ)⁻¹` on any constant vector `fun _ ↦ c`. -/
theorem inv_equicorrMatrix_mulVec_const (k : ℕ) {ρ : ℝ} (h1 : 1 - ρ ≠ 0)
    (h2 : 1 + ((k : ℝ) - 1) * ρ ≠ 0) (c : ℝ) :
    (equicorrMatrix k ρ)⁻¹ *ᵥ (fun _ ↦ c) = fun _ ↦ c / (1 + ((k : ℝ) - 1) * ρ) := by
  rw [inv_equicorrMatrix k h1 h2, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, of_apply, one_mul,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set d : ℝ := 1 + ((k : ℝ) - 1) * ρ with hd
  have h1d : (1 - ρ) * d ≠ 0 := mul_ne_zero h1 h2
  apply mul_right_cancel₀ h1d
  rw [sub_mul]
  have ha : (1 - ρ)⁻¹ * c * ((1 - ρ) * d) = c * d := by
    calc (1 - ρ)⁻¹ * c * ((1 - ρ) * d) = ((1 - ρ)⁻¹ * (1 - ρ)) * c * d := by ring
      _ = c * d := by rw [inv_mul_cancel₀ h1, one_mul]
  have hb : ρ / ((1 - ρ) * d) * ((k : ℝ) * c) * ((1 - ρ) * d) = ρ * (k : ℝ) * c := by
    calc ρ / ((1 - ρ) * d) * ((k : ℝ) * c) * ((1 - ρ) * d)
        = (ρ / ((1 - ρ) * d) * ((1 - ρ) * d)) * ((k : ℝ) * c) := by ring
      _ = ρ * (k : ℝ) * c := by rw [div_mul_cancel₀ _ h1d]; ring
  have hc : c / d * ((1 - ρ) * d) = c * (1 - ρ) := by
    calc c / d * ((1 - ρ) * d) = (c / d * d) * (1 - ρ) := by ring
      _ = c * (1 - ρ) := by rw [div_mul_cancel₀ _ h2]
  rw [ha, hb, hc, hd]; ring

private lemma activeSet_and_minimizer_equicorrMatrix_const {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ}
    (h1 : ρ < 1) (h2 : 0 < 1 + ((k : ℝ) - 1) * ρ) {c : ℝ} (hc : 0 < c) :
    activeSet (equicorrMatrix k ρ) (fun _ ↦ c) = Finset.univ ∧
      orthantQPMinimizer (equicorrMatrix k ρ) (fun _ ↦ c) = fun _ ↦ c := by
  have hpd : (equicorrMatrix k ρ).PosDef := by
    by_cases hk1 : k = 1
    · subst hk1; exact posDef_equicorrMatrix_one ρ
    · have hk2 : 2 ≤ k := by omega
      have hkpos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        linarith
      exact (posDef_equicorrMatrix_iff hk2 ρ).mpr ⟨(div_lt_iff₀ hkpos).mpr (by linarith), h1⟩
  refine (forall_pos_inv_mulVec_iff hpd (fun _ ↦ c)).mp ?_
  rw [inv_equicorrMatrix_mulVec_const k (by linarith) h2.ne' c]
  exact fun _ ↦ div_pos hc h2

/-- For a positive-definite equicorrelated matrix (`1 - ρ > 0`, `1 + (k - 1) ρ > 0`) and constant
positive threshold `c > 0`, the minimal active set is all of `Finset.univ`. -/
theorem activeSet_equicorrMatrix_const {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (h1 : ρ < 1)
    (h2 : 0 < 1 + ((k : ℝ) - 1) * ρ) {c : ℝ} (hc : 0 < c) :
    activeSet (equicorrMatrix k ρ) (fun _ ↦ c) = Finset.univ :=
  (activeSet_and_minimizer_equicorrMatrix_const hk h1 h2 hc).1

/-- For a positive-definite equicorrelated matrix and constant positive threshold `c > 0`, the
unique orthant minimizer is `fun _ ↦ c` itself. -/
theorem orthantQPMinimizer_equicorrMatrix_const {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (h1 : ρ < 1)
    (h2 : 0 < 1 + ((k : ℝ) - 1) * ρ) {c : ℝ} (hc : 0 < c) :
    orthantQPMinimizer (equicorrMatrix k ρ) (fun _ ↦ c) = fun _ ↦ c :=
  (activeSet_and_minimizer_equicorrMatrix_const hk h1 h2 hc).2

/-- Closed-form minimum quadratic value for `equicorrMatrix k ρ` at `fun _ ↦ c`:
`quadForm (equicorrMatrix k ρ)⁻¹ (fun _ ↦ c) = k * c ^ 2 / (1 + (k - 1) * ρ)`. -/
theorem quadForm_inv_equicorrMatrix_const (k : ℕ) {ρ : ℝ} (h1 : 1 - ρ ≠ 0)
    (h2 : 1 + ((k : ℝ) - 1) * ρ ≠ 0) (c : ℝ) :
    quadForm (equicorrMatrix k ρ)⁻¹ (fun _ ↦ c) =
      (k : ℝ) * c ^ 2 / (1 + ((k : ℝ) - 1) * ρ) := by
  rw [quadForm_apply, inv_equicorrMatrix_mulVec_const k h1 h2 c, dotProduct]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Equicorrelated

/-! ### 2. Lower-triangular reverse Cholesky factor of `(equicorrMatrix k ρ)⁻¹` -/

section ReverseCholesky

/-- Auxiliary affine sequence `p_ρ(m) = 1 + m * ρ` governing the reverse Cholesky entries of
`(equicorrMatrix k ρ)⁻¹`. -/
def equicorrSeq (ρ : ℝ) (m : ℤ) : ℝ :=
  1 + (m : ℝ) * ρ

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.equicorrSeq`. -/
theorem equicorrSeq_def (ρ : ℝ) (m : ℤ) : equicorrSeq ρ m = 1 + (m : ℝ) * ρ := by
  rfl

/-- Evaluation formula for `PaperLib.OrthantQuadraticProgram.equicorrSeq`. -/
@[grind =]
theorem equicorrSeq_apply (ρ : ℝ) (m : ℤ) : equicorrSeq ρ m = 1 + (m : ℝ) * ρ := by
  rfl

/-- Positivity of `equicorrSeq ρ m = 1 + m * ρ` for all `-1 ≤ m ≤ k - 1` when `ρ < 1` and
`0 < 1 + (k - 1) * ρ`. -/
theorem equicorrSeq_pos {k : ℕ} {ρ : ℝ} (h1 : ρ < 1) (h2 : 0 < 1 + ((k : ℝ) - 1) * ρ)
    {m : ℤ} (hm_lo : -1 ≤ m) (hm_hi : m ≤ (k : ℤ) - 1) : 0 < equicorrSeq ρ m := by
  have hm_lo' : (-1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
  have hm_hi' : (m : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hm_hi
  rw [equicorrSeq]
  by_cases hρ : 0 ≤ ρ <;> nlinarith

/-- Explicit lower-triangular reverse Cholesky factor `C` of `(equicorrMatrix k ρ)⁻¹`, satisfying
`Cᵀ * C = (equicorrMatrix k ρ)⁻¹` with strictly positive diagonal and constant below-diagonal
entries in every row. -/
noncomputable def equicorrInvLowerChol (k : ℕ) (ρ : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if j.val = i.val then
      Real.sqrt (equicorrSeq ρ ((i.val : ℤ) - 1) / ((1 - ρ) * equicorrSeq ρ (i.val : ℤ)))
    else if j.val < i.val then
      -ρ / Real.sqrt ((1 - ρ) * equicorrSeq ρ ((i.val : ℤ) - 1) * equicorrSeq ρ (i.val : ℤ))
    else
      0

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.equicorrInvLowerChol`. -/
theorem equicorrInvLowerChol_def (k : ℕ) (ρ : ℝ) :
    equicorrInvLowerChol k ρ = Matrix.of fun i j ↦
      if j.val = i.val then
        Real.sqrt (equicorrSeq ρ ((i.val : ℤ) - 1) / ((1 - ρ) * equicorrSeq ρ (i.val : ℤ)))
      else if j.val < i.val then
        -ρ / Real.sqrt ((1 - ρ) * equicorrSeq ρ ((i.val : ℤ) - 1) * equicorrSeq ρ (i.val : ℤ))
      else
        0 := by
  rfl

/-- `equicorrInvLowerChol k ρ` is lower triangular: entries above the diagonal vanish. -/
theorem equicorrInvLowerChol_apply_of_lt (k : ℕ) (ρ : ℝ) {i j : Fin k} (hij : i < j) :
    equicorrInvLowerChol k ρ i j = 0 := by
  have hne : j.val ≠ i.val := Nat.ne_of_gt hij
  have hnotlt : ¬ j.val < i.val := Nat.not_lt_of_gt hij
  simp only [equicorrInvLowerChol, of_apply, hne, hnotlt, ↓reduceIte]

/-- Diagonal entry formula for `equicorrInvLowerChol k ρ`. -/
theorem equicorrInvLowerChol_apply_diag (k : ℕ) (ρ : ℝ) (i : Fin k) :
    equicorrInvLowerChol k ρ i i =
      Real.sqrt (equicorrSeq ρ ((i.val : ℤ) - 1) / ((1 - ρ) * equicorrSeq ρ (i.val : ℤ))) := by
  simp only [equicorrInvLowerChol, of_apply, ↓reduceIte]

/-- Strictly below-diagonal entry formula for `equicorrInvLowerChol k ρ`. -/
theorem equicorrInvLowerChol_apply_of_gt (k : ℕ) (ρ : ℝ) {i j : Fin k} (hji : j < i) :
    equicorrInvLowerChol k ρ i j =
      -ρ / Real.sqrt ((1 - ρ) * equicorrSeq ρ ((i.val : ℤ) - 1) * equicorrSeq ρ (i.val : ℤ)) := by
  have hne : j.val ≠ i.val := Nat.ne_of_lt hji
  have hlt : j.val < i.val := hji
  simp only [equicorrInvLowerChol, of_apply, hne, hlt, ↓reduceIte]

/-- Every diagonal entry of `equicorrInvLowerChol k ρ` is strictly positive in the
positive-definite range. -/
theorem equicorrInvLowerChol_diag_pos {k : ℕ} {ρ : ℝ} (h1 : ρ < 1)
    (h2 : 0 < 1 + ((k : ℝ) - 1) * ρ) (i : Fin k) :
    0 < equicorrInvLowerChol k ρ i i := by
  rw [equicorrInvLowerChol_apply_diag]
  have hp1 : 0 < equicorrSeq ρ ((i.val : ℤ) - 1) := equicorrSeq_pos h1 h2 (by omega) (by omega)
  have hp2 : 0 < equicorrSeq ρ (i.val : ℤ) := equicorrSeq_pos h1 h2 (by omega) (by omega)
  exact Real.sqrt_pos.mpr (div_pos hp1 (mul_pos (by linarith) hp2))

/-- All entries strictly below the diagonal in row `i` of `equicorrInvLowerChol k ρ` are equal. -/
theorem equicorrInvLowerChol_below_diag_const (k : ℕ) (ρ : ℝ) {i j₁ j₂ : Fin k}
    (h₁ : j₁ < i) (h₂ : j₂ < i) :
    equicorrInvLowerChol k ρ i j₁ = equicorrInvLowerChol k ρ i j₂ := by
  rw [equicorrInvLowerChol_apply_of_gt k ρ h₁, equicorrInvLowerChol_apply_of_gt k ρ h₂]

private lemma equicorr_telescope_sum {k : ℕ} {ρ : ℝ} (h1 : ρ < 1)
    (h2 : 0 < 1 + ((k : ℝ) - 1) * ρ) (v : Fin k) :
    ∑ m ∈ Finset.Ico (v.val + 1) k,
        ρ ^ 2 / ((1 - ρ) * equicorrSeq ρ ((m : ℤ) - 1) * equicorrSeq ρ (m : ℤ)) =
      (ρ / (1 - ρ)) * (1 / equicorrSeq ρ (v.val : ℤ) - 1 / equicorrSeq ρ ((k : ℤ) - 1)) := by
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  have hterm : ∀ m ∈ Finset.Ico (v.val + 1) k,
      ρ ^ 2 / ((1 - ρ) * equicorrSeq ρ ((m : ℤ) - 1) * equicorrSeq ρ (m : ℤ)) =
        (ρ / (1 - ρ)) * (1 / equicorrSeq ρ ((m : ℤ) - 1) - 1 / equicorrSeq ρ (m : ℤ)) := by
    intro m hm
    have : v.val + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hm2 : m < k := (Finset.mem_Ico.mp hm).2
    have hp1 : 0 < equicorrSeq ρ ((m : ℤ) - 1) := equicorrSeq_pos h1 h2 (by omega) (by omega)
    have hp2 : 0 < equicorrSeq ρ (m : ℤ) := equicorrSeq_pos h1 h2 (by omega) (by omega)
    have hp1_ne : equicorrSeq ρ ((m : ℤ) - 1) ≠ 0 := hp1.ne'
    have hp2_ne : equicorrSeq ρ (m : ℤ) ≠ 0 := hp2.ne'
    have hdiff : equicorrSeq ρ (m : ℤ) - equicorrSeq ρ ((m : ℤ) - 1) = ρ := by
      simp only [equicorrSeq, Int.cast_sub, Int.cast_natCast, Int.cast_one]; ring
    field_simp
    linear_combination -ρ * hdiff
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hle : v.val + 1 ≤ k := Nat.succ_le_of_lt v.isLt
  have htele : ∀ n : ℕ, v.val + 1 ≤ n →
      ∑ m ∈ Finset.Ico (v.val + 1) n,
        (1 / equicorrSeq ρ ((m : ℤ) - 1) - 1 / equicorrSeq ρ (m : ℤ)) =
      1 / equicorrSeq ρ (v.val : ℤ) - 1 / equicorrSeq ρ ((n : ℤ) - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [Finset.Ico_self, Finset.sum_empty, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right, sub_self]
    | succ d hd ih =>
      rw [Finset.sum_Ico_succ_top hd, ih]
      have hcast : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by omega
      rw [hcast]
      ring
  exact htele k hle

/-- Reverse Cholesky factorization: `Cᵀ * C = (equicorrMatrix k ρ)⁻¹` for
`C = equicorrInvLowerChol k ρ` whenever `ρ < 1` and `0 < 1 + (k - 1) * ρ`. -/
theorem transpose_mul_self_equicorrInvLowerChol {k : ℕ} {ρ : ℝ} (h1 : ρ < 1)
    (h2 : 0 < 1 + ((k : ℝ) - 1) * ρ) :
    (equicorrInvLowerChol k ρ)ᵀ * equicorrInvLowerChol k ρ = (equicorrMatrix k ρ)⁻¹ := by
  have h1ρ : 1 - ρ ≠ 0 := by linarith
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have hkey : ∀ u v : Fin k, u ≤ v →
      ((equicorrInvLowerChol k ρ)ᵀ * equicorrInvLowerChol k ρ) u v =
        (equicorrMatrix k ρ)⁻¹ u v := by
    intro u v huv
    rw [Matrix.mul_apply, inv_equicorrMatrix k h1ρ h2.ne']
    have hsplit :
        ∑ m : Fin k, (equicorrInvLowerChol k ρ)ᵀ u m * equicorrInvLowerChol k ρ m v =
          equicorrInvLowerChol k ρ v u * equicorrInvLowerChol k ρ v v +
          ∑ m ∈ Finset.Ico (v.val + 1) k,
            ρ ^ 2 / ((1 - ρ) * equicorrSeq ρ ((m : ℤ) - 1) * equicorrSeq ρ (m : ℤ)) := by
      have hsub : ∑ m : Fin k, equicorrInvLowerChol k ρ m u * equicorrInvLowerChol k ρ m v =
          ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ v ≤ m),
            equicorrInvLowerChol k ρ m u * equicorrInvLowerChol k ρ m v := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun m _ hm ↦ ?_).symm
        have hlt : m < v := not_le.mp (by simpa using hm)
        rw [equicorrInvLowerChol_apply_of_lt k ρ hlt, mul_zero]
      simp only [transpose_apply]
      rw [hsub]
      have hv_mem : v ∈ Finset.univ.filter (fun m : Fin k ↦ v ≤ m) := by simp
      rw [← Finset.add_sum_erase _ _ hv_mem]
      congr 1
      refine Finset.sum_bij (fun (m : Fin k) _ ↦ m.val) ?_ ?_ ?_ ?_
      · intro m hm
        have hmne : m ≠ v := (Finset.mem_erase.mp hm).1
        have hmle : v ≤ m := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
        have hlt : v.val < m.val := lt_of_le_of_ne hmle (fun h ↦ hmne (Fin.ext h.symm))
        exact Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt hlt, m.isLt⟩
      · intro m₁ _ m₂ _ h; exact Fin.ext h
      · intro n hn
        have hn1 : v.val + 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn2 : n < k := (Finset.mem_Ico.mp hn).2
        refine ⟨⟨n, hn2⟩, ?_, rfl⟩
        rw [Finset.mem_erase, Finset.mem_filter]
        refine ⟨fun h ↦ ?_, Finset.mem_univ _, Nat.le_of_succ_le hn1⟩
        have hv : n = v.val := congrArg Fin.val h
        omega
      · intro m hm
        have hmne : m ≠ v := (Finset.mem_erase.mp hm).1
        have hmle : v ≤ m := (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2
        have hvlt : v < m := lt_of_le_of_ne hmle hmne.symm
        have hult : u < m := lt_of_le_of_lt huv hvlt
        rw [equicorrInvLowerChol_apply_of_gt k ρ hult, equicorrInvLowerChol_apply_of_gt k ρ hvlt]
        have hp1 : 0 < equicorrSeq ρ ((m.val : ℤ) - 1) :=
          equicorrSeq_pos h1 h2 (by omega) (by omega)
        have hp2 : 0 < equicorrSeq ρ (m.val : ℤ) := equicorrSeq_pos h1 h2 (by omega) (by omega)
        have hprod : 0 ≤ (1 - ρ) * equicorrSeq ρ ((m.val : ℤ) - 1) * equicorrSeq ρ (m.val : ℤ) :=
          mul_nonneg (mul_nonneg h1ρ_pos.le hp1.le) hp2.le
        rw [div_mul_div_comm, Real.mul_self_sqrt hprod]
        ring
    rw [hsplit, equicorr_telescope_sum h1 h2 v]
    have hp_vm1 : 0 < equicorrSeq ρ ((v.val : ℤ) - 1) :=
      equicorrSeq_pos h1 h2 (by omega) (by omega)
    have hp_v : 0 < equicorrSeq ρ (v.val : ℤ) := equicorrSeq_pos h1 h2 (by omega) (by omega)
    have hp_k : equicorrSeq ρ ((k : ℤ) - 1) = 1 + ((k : ℝ) - 1) * ρ := by simp [equicorrSeq]
    rw [hp_k]
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rw [equicorrInvLowerChol_apply_diag,
        Real.mul_self_sqrt (div_nonneg hp_vm1.le (mul_nonneg h1ρ_pos.le hp_v.le)),
        Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq]
      simp only [of_apply, smul_eq_mul, mul_one]
      have hp_v_ne : equicorrSeq ρ (u.val : ℤ) ≠ 0 := hp_v.ne'
      have : 1 + ((k : ℝ) - 1) * ρ ≠ 0 := h2.ne'
      have hrel : equicorrSeq ρ ((u.val : ℤ) - 1) = equicorrSeq ρ (u.val : ℤ) - ρ := by
        simp only [equicorrSeq, Int.cast_sub, Int.cast_natCast, Int.cast_one]; ring
      rw [hrel]
      field_simp
      ring
    · rw [equicorrInvLowerChol_apply_of_gt k ρ hlt, equicorrInvLowerChol_apply_diag]
      have hne : u ≠ v := ne_of_lt hlt
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_ne hne]
      simp only [of_apply, smul_eq_mul, mul_zero, mul_one, zero_sub]
      have hterm_prod :
          -ρ / Real.sqrt ((1 - ρ) * equicorrSeq ρ ((v.val : ℤ) - 1) * equicorrSeq ρ (v.val : ℤ)) *
            Real.sqrt (equicorrSeq ρ ((v.val : ℤ) - 1) / ((1 - ρ) * equicorrSeq ρ (v.val : ℤ))) =
          -ρ / ((1 - ρ) * equicorrSeq ρ (v.val : ℤ)) := by
        rw [Real.sqrt_mul (mul_nonneg h1ρ_pos.le hp_vm1.le),
          Real.sqrt_mul h1ρ_pos.le, Real.sqrt_div hp_vm1.le, Real.sqrt_mul h1ρ_pos.le]
        have hs1 : Real.sqrt (1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr h1ρ_pos).ne'
        have hs2 : Real.sqrt (equicorrSeq ρ ((v.val : ℤ) - 1)) ≠ 0 := (Real.sqrt_pos.mpr hp_vm1).ne'
        have hs3 : Real.sqrt (equicorrSeq ρ (v.val : ℤ)) ≠ 0 := (Real.sqrt_pos.mpr hp_v).ne'
        have hsq1 : Real.sqrt (1 - ρ) ^ 2 = 1 - ρ := Real.sq_sqrt h1ρ_pos.le
        have hsq3 : Real.sqrt (equicorrSeq ρ (v.val : ℤ)) ^ 2 = equicorrSeq ρ (v.val : ℤ) :=
          Real.sq_sqrt hp_v.le
        field_simp
        rw [hsq1, hsq3]
      rw [hterm_prod]
      have hp_v_ne : equicorrSeq ρ (v.val : ℤ) ≠ 0 := hp_v.ne'
      have : 1 + ((k : ℝ) - 1) * ρ ≠ 0 := h2.ne'
      field_simp
      ring
  ext u v
  rcases le_total u v with huv | hvu
  · exact hkey u v huv
  · have hsymm_lhs : ((equicorrInvLowerChol k ρ)ᵀ * equicorrInvLowerChol k ρ).IsSymm := by
      ext a b; simp [Matrix.mul_apply, mul_comm]
    have hsymm_rhs : (equicorrMatrix k ρ)⁻¹.IsSymm := by
      rw [inv_equicorrMatrix k h1ρ h2.ne']
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    rw [← hsymm_lhs.apply u v, ← hsymm_rhs.apply u v]
    exact hkey v u hvu

private lemma card_filter_lt_fin {k : ℕ} (i : Fin k) :
    (Finset.univ.filter (fun j : Fin k ↦ j < i)).card = i.val := by
  have hbij : (Finset.univ.filter (fun j : Fin k ↦ j < i)).card = (Finset.range i.val).card := by
    refine Finset.card_bij (fun (j : Fin k) _ ↦ j.val)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun n hn ↦ ?_)
    have hn' : n < i.val := Finset.mem_range.mp hn
    exact ⟨⟨n, lt_trans hn' i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma equicorrInvLowerChol_row_sum (k : ℕ) (ρ : ℝ) (i : Fin k) :
    (equicorrInvLowerChol k ρ *ᵥ (fun _ ↦ 1)) i =
      equicorrInvLowerChol k ρ i i +
        (i.val : ℝ) *
          (-ρ / Real.sqrt ((1 - ρ) * equicorrSeq ρ ((i.val : ℤ) -
              1) * equicorrSeq ρ (i.val : ℤ))) := by
  simp only [mulVec, dotProduct, mul_one]
  have hsub : ∑ j : Fin k, equicorrInvLowerChol k ρ i j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j ≤ i), equicorrInvLowerChol k ρ i j :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦
      equicorrInvLowerChol_apply_of_lt k ρ (not_le.mp (by simpa using hj))).symm
  rw [hsub, ← Finset.add_sum_erase _ _ (by simp : i ∈ Finset.univ.filter (fun j : Fin k ↦ j ≤ i))]
  have herase : (Finset.univ.filter (fun j : Fin k ↦ j ≤ i)).erase i =
      Finset.univ.filter (fun j : Fin k ↦ j < i) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, lt_iff_le_and_ne]
    exact and_comm
  rw [herase]
  congr 1
  rw [Finset.sum_congr rfl fun j hj ↦
      equicorrInvLowerChol_apply_of_gt k ρ (Finset.mem_filter.mp hj).2,
    Finset.sum_const, card_filter_lt_fin, nsmul_eq_mul]

/-- Closed-form row sums of `equicorrInvLowerChol k ρ`:
`(C *ᵥ 1) i = √((1 - ρ) / (equicorrSeq ρ (i - 1) * equicorrSeq ρ i))`. -/
theorem equicorrInvLowerChol_mulVec_ones {k : ℕ} {ρ : ℝ} (h1 : ρ < 1)
    (h2 : 0 < 1 + ((k : ℝ) - 1) * ρ) (i : Fin k) :
    (equicorrInvLowerChol k ρ *ᵥ (fun _ ↦ 1)) i =
      Real.sqrt ((1 - ρ) / (equicorrSeq ρ ((i.val : ℤ) - 1) * equicorrSeq ρ (i.val : ℤ))) := by
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have hp1 : 0 < equicorrSeq ρ ((i.val : ℤ) - 1) := equicorrSeq_pos h1 h2 (by omega) (by omega)
  have hp2 : 0 < equicorrSeq ρ (i.val : ℤ) := equicorrSeq_pos h1 h2 (by omega) (by omega)
  rw [equicorrInvLowerChol_row_sum, equicorrInvLowerChol_apply_diag,
    Real.sqrt_div hp1.le, Real.sqrt_mul h1ρ_pos.le,
    Real.sqrt_mul (mul_nonneg h1ρ_pos.le hp1.le), Real.sqrt_mul h1ρ_pos.le,
    Real.sqrt_div h1ρ_pos.le, Real.sqrt_mul hp1.le]
  have hs1 : Real.sqrt (1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr h1ρ_pos).ne'
  have hs2 : Real.sqrt (equicorrSeq ρ ((i.val : ℤ) - 1)) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  have hs3 : Real.sqrt (equicorrSeq ρ (i.val : ℤ)) ≠ 0 := (Real.sqrt_pos.mpr hp2).ne'
  field_simp
  rw [Real.sq_sqrt h1ρ_pos.le, Real.sq_sqrt hp1.le]
  simp only [equicorrSeq, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  ring

/-- Explicit linear combination formula for row sums of `equicorrInvLowerChol k ρ` in terms of its
diagonal and below-diagonal entries: `(C *ᵥ 1) i = C i i + i * C i 0` (for `i > 0`). -/
theorem equicorrInvLowerChol_mulVec_ones_eq_add (k : ℕ) (ρ : ℝ) (i : Fin k) :
    (equicorrInvLowerChol k ρ *ᵥ (fun _ ↦ 1)) i =
      equicorrInvLowerChol k ρ i i +
        if h : 0 < i.val then
            (i.val : ℝ) * equicorrInvLowerChol k ρ i ⟨0, lt_trans h i.isLt⟩ else 0 := by
  rw [equicorrInvLowerChol_row_sum]
  split_ifs with hi0
  · rw [equicorrInvLowerChol_apply_of_gt k ρ (j := ⟨0, lt_trans hi0 i.isLt⟩) hi0]
  · have hi : i.val = 0 := by omega
    simp [hi]

/-- Every row sum `(equicorrInvLowerChol k ρ *ᵥ 1) i` is strictly positive in the positive-definite
range. -/
theorem equicorrInvLowerChol_mulVec_ones_pos {k : ℕ} {ρ : ℝ} (h1 : ρ < 1)
    (h2 : 0 < 1 + ((k : ℝ) - 1) * ρ) (i : Fin k) :
    0 < (equicorrInvLowerChol k ρ *ᵥ (fun _ ↦ 1)) i := by
  rw [equicorrInvLowerChol_mulVec_ones h1 h2 i]
  exact Real.sqrt_pos.mpr (div_pos (by linarith)
    (mul_pos (equicorrSeq_pos h1 h2 (by omega) (by omega))
      (equicorrSeq_pos h1 h2 (by omega) (by omega))))

end ReverseCholesky

/-! ### 3. Bivariate correlation matrix (`k = 2`) and regime classification -/

section Bivariate

/-- The `2 × 2` correlation matrix with off-diagonal entry `ρ`. -/
def corrMatrix2 (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  equicorrMatrix 2 ρ

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.corrMatrix2`. -/
theorem corrMatrix2_def (ρ : ℝ) : corrMatrix2 ρ = equicorrMatrix 2 ρ := by
  rfl

/-- Coordinate entry formula for `PaperLib.OrthantQuadraticProgram.corrMatrix2`. -/
@[grind =]
theorem corrMatrix2_apply (ρ : ℝ) (i j : Fin 2) :
    corrMatrix2 ρ i j = if i = j then 1 else ρ := by
  rfl

/-- Upper-triangular Cholesky factor `A` of `corrMatrix2 ρ` satisfying `Aᵀ * A = corrMatrix2 ρ`:
`A 0 0 = 1`, `A 0 1 = ρ`, `A 1 0 = 0`, `A 1 1 = √(1 - ρ²)`. -/
noncomputable def corrFactor2 (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else ρ)
    else (if j = 0 then 0 else Real.sqrt (1 - ρ ^ 2))

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.corrFactor2`. -/
theorem corrFactor2_def (ρ : ℝ) :
    corrFactor2 ρ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else ρ)
      else (if j = 0 then 0 else Real.sqrt (1 - ρ ^ 2)) := by
  rfl

@[simp, grind =] theorem corrFactor2_apply_00 (ρ : ℝ) : corrFactor2 ρ 0 0 = 1 := by rfl

@[simp, grind =] theorem corrFactor2_apply_01 (ρ : ℝ) : corrFactor2 ρ 0 1 = ρ := by rfl

@[simp, grind =] theorem corrFactor2_apply_10 (ρ : ℝ) : corrFactor2 ρ 1 0 = 0 := by rfl

@[simp, grind =] theorem corrFactor2_apply_11 (ρ : ℝ) :
    corrFactor2 ρ 1 1 = Real.sqrt (1 - ρ ^ 2) := by
  rfl

/-- Lower-triangular inverse-transpose `C = (Aᵀ)⁻¹` of `corrFactor2 ρ`:
`C 0 0 = 1`, `C 0 1 = 0`, `C 1 0 = -ρ / √(1 - ρ²)`, `C 1 1 = 1 / √(1 - ρ²)`. -/
noncomputable def corrInvFactor2 (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else (if j = 0 then -ρ / Real.sqrt (1 - ρ ^ 2) else 1 / Real.sqrt (1 - ρ ^ 2))

/-- Definitional equation for `PaperLib.OrthantQuadraticProgram.corrInvFactor2`. -/
theorem corrInvFactor2_def (ρ : ℝ) :
    corrInvFactor2 ρ = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else (if j = 0 then -ρ / Real.sqrt (1 - ρ ^ 2) else 1 / Real.sqrt (1 - ρ ^ 2)) := by
  rfl

@[simp, grind =] theorem corrInvFactor2_apply_00 (ρ : ℝ) : corrInvFactor2 ρ 0 0 = 1 := by rfl

@[simp, grind =] theorem corrInvFactor2_apply_01 (ρ : ℝ) : corrInvFactor2 ρ 0 1 = 0 := by rfl

@[simp, grind =] theorem corrInvFactor2_apply_10 (ρ : ℝ) :
    corrInvFactor2 ρ 1 0 = -ρ / Real.sqrt (1 - ρ ^ 2) := by
  rfl

@[simp, grind =] theorem corrInvFactor2_apply_11 (ρ : ℝ) :
    corrInvFactor2 ρ 1 1 = 1 / Real.sqrt (1 - ρ ^ 2) := by
  rfl

/-- Determinant of `corrMatrix2 ρ`: `(corrMatrix2 ρ).det = 1 - ρ ^ 2`. -/
theorem det_corrMatrix2 (ρ : ℝ) : (corrMatrix2 ρ).det = 1 - ρ ^ 2 := by
  rw [corrMatrix2, det_equicorrMatrix (by omega)]; ring

/-- `corrMatrix2 ρ` is positive definite for `ρ ∈ (-1, 1)`. -/
theorem posDef_corrMatrix2 {ρ : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1) : (corrMatrix2 ρ).PosDef := by
  rw [corrMatrix2, posDef_equicorrMatrix_iff (by omega)]
  exact ⟨by norm_num; linarith, hhi⟩

/-- Gram reconstruction `(corrFactor2 ρ)ᵀ * corrFactor2 ρ = corrMatrix2 ρ` for `|ρ| ≤ 1`. -/
theorem transpose_corrFactor2_mul_self {ρ : ℝ} (hlo : -1 ≤ ρ) (hhi : ρ ≤ 1) :
    (corrFactor2 ρ)ᵀ * corrFactor2 ρ = corrMatrix2 ρ := by
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, corrFactor2, corrMatrix2_apply, Function.swap]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, corrFactor2, corrMatrix2_apply, Function.swap]
  · simp [Matrix.mul_apply, corrFactor2, corrMatrix2_apply, Function.swap]
  · simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      corrFactor2_apply_01, corrFactor2_apply_11, corrMatrix2_apply, ↓reduceIte]
    rw [Real.mul_self_sqrt h1]; ring

/-- Inverse-transpose identity `corrInvFactor2 ρ * (corrFactor2 ρ)ᵀ = 1` for `ρ ∈ (-1, 1)`. -/
theorem corrInvFactor2_mul_transpose_corrFactor2 {ρ : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1) :
    corrInvFactor2 ρ * (corrFactor2 ρ)ᵀ = 1 := by
  have hsne : Real.sqrt (1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, corrInvFactor2, corrFactor2]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, corrInvFactor2, corrFactor2]
  · simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, corrInvFactor2_apply_10, corrInvFactor2_apply_11, corrFactor2_apply_00,
      corrFactor2_apply_01]
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by simp
    change -ρ / Real.sqrt (1 - ρ ^ 2) * 1 + 1 / Real.sqrt (1 - ρ ^ 2) * ρ =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
    rw [h10]; ring
  · simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      corrInvFactor2_apply_10, corrInvFactor2_apply_11, corrFactor2_apply_10, corrFactor2_apply_11,
      Matrix.one_apply_eq]
    field_simp; ring

/-- Reverse Cholesky identity `(corrInvFactor2 ρ)ᵀ * corrInvFactor2 ρ = (corrMatrix2 ρ)⁻¹` for
`ρ ∈ (-1, 1)`. -/
theorem transpose_corrInvFactor2_mul_self {ρ : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1) :
    (corrInvFactor2 ρ)ᵀ * corrInvFactor2 ρ = (corrMatrix2 ρ)⁻¹ := by
  refine (inv_eq_right_inv ?_).symm
  rw [← transpose_corrFactor2_mul_self hlo.le hhi.le]
  have h1 := corrInvFactor2_mul_transpose_corrFactor2 hlo hhi
  have h2 : corrFactor2 ρ * (corrInvFactor2 ρ)ᵀ = 1 := by
    simpa [transpose_mul] using congrArg transpose h1
  calc (corrFactor2 ρ)ᵀ * corrFactor2 ρ * ((corrInvFactor2 ρ)ᵀ * corrInvFactor2 ρ)
      = (corrFactor2 ρ)ᵀ * (corrFactor2 ρ * (corrInvFactor2 ρ)ᵀ) * corrInvFactor2 ρ := by
        simp only [Matrix.mul_assoc]
    _ = (corrFactor2 ρ)ᵀ * corrInvFactor2 ρ := by rw [h2, Matrix.mul_one]
    _ = 1 := mul_eq_one_comm.mp h1

/-- Explicit action of `(corrMatrix2 ρ)⁻¹` on `![1, s]` for `ρ ∈ (-1, 1)`. -/
theorem inv_corrMatrix2_mulVec {ρ : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1) (s : ℝ) :
    (corrMatrix2 ρ)⁻¹ *ᵥ ![1, s] =
      ![(1 - ρ * s) / (1 - ρ ^ 2), (s - ρ) / (1 - ρ ^ 2)] := by
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 1 + ((2 : ℕ) - 1 : ℝ) * ρ ≠ 0 := by norm_num; linarith
  have h1p : 1 + ρ ≠ 0 := by linarith
  have hpos : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have h2eq : 1 + ((2 : ℕ) - 1 : ℝ) * ρ = 1 + ρ := by norm_num
  rw [corrMatrix2, inv_equicorrMatrix 2 h1 h2, h2eq, sub_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec]
  ext i
  fin_cases i <;>
    (simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, of_apply,
      Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul]
     field_simp [h1, h1p, hpos]; ring)

private lemma activeSet_and_minimizer_corrMatrix2_of_lt {ρ s : ℝ} (hlo : -1 < ρ) (hρs : ρ < s)
    (hs : s ≤ 1) :
    activeSet (corrMatrix2 ρ) ![1, s] = Finset.univ ∧
      orthantQPMinimizer (corrMatrix2 ρ) ![1, s] = ![1, s] := by
  have hhi : ρ < 1 := lt_of_lt_of_le hρs hs
  have hden : 0 < 1 - ρ ^ 2 := by nlinarith
  have hpos0 : 0 < 1 - ρ * s := by nlinarith
  refine (forall_pos_inv_mulVec_iff (posDef_corrMatrix2 hlo hhi) ![1, s]).mp ?_
  rw [inv_corrMatrix2_mulVec hlo hhi s]
  intro i
  fin_cases i
  · simpa using div_pos hpos0 hden
  · simpa using div_pos (sub_pos.mpr hρs) hden

/-- Interior bivariate regime (`-1 < ρ < s ≤ 1`): the minimal active set is `Finset.univ`. -/
theorem activeSet_corrMatrix2_of_lt {ρ s : ℝ} (hlo : -1 < ρ) (hρs : ρ < s) (hs : s ≤ 1) :
    activeSet (corrMatrix2 ρ) ![1, s] = Finset.univ :=
  (activeSet_and_minimizer_corrMatrix2_of_lt hlo hρs hs).1

/-- Interior bivariate regime (`-1 < ρ < s ≤ 1`): the unique minimizer is `![1, s]`. -/
theorem orthantQPMinimizer_corrMatrix2_of_lt {ρ s : ℝ} (hlo : -1 < ρ) (hρs : ρ < s) (hs : s ≤ 1) :
    orthantQPMinimizer (corrMatrix2 ρ) ![1, s] = ![1, s] :=
  (activeSet_and_minimizer_corrMatrix2_of_lt hlo hρs hs).2

/-- Interior bivariate regime (`-1 < ρ < s ≤ 1`): closed-form optimal quadratic value
`(1 - 2 * ρ * s + s ^ 2) / (1 - ρ ^ 2)`. -/
theorem quadForm_inv_corrMatrix2_of_lt {ρ s : ℝ} (hlo : -1 < ρ) (hρs : ρ < s) (hs : s ≤ 1) :
    quadForm (corrMatrix2 ρ)⁻¹ (orthantQPMinimizer (corrMatrix2 ρ) ![1, s]) =
      (1 - 2 * ρ * s + s ^ 2) / (1 - ρ ^ 2) := by
  have hhi : ρ < 1 := lt_of_lt_of_le hρs hs
  rw [orthantQPMinimizer_corrMatrix2_of_lt hlo hρs hs, quadForm_apply,
    inv_corrMatrix2_mulVec hlo hhi s, dotProduct, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Action of `corrInvFactor2 ρ` on `![1, s]` in the interior bivariate regime (`ρ < s`). -/
theorem corrInvFactor2_mulVec_of_lt {ρ s : ℝ} (hlo : -1 < ρ) (hρs : ρ < s) (hs : s ≤ 1) :
    corrInvFactor2 ρ *ᵥ orthantQPMinimizer (corrMatrix2 ρ) ![1, s] =
      ![1, (s - ρ) / Real.sqrt (1 - ρ ^ 2)] := by
  rw [orthantQPMinimizer_corrMatrix2_of_lt hlo hρs hs]
  ext i; fin_cases i
  · simp [mulVec, dotProduct, corrInvFactor2]
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      corrInvFactor2_apply_10, corrInvFactor2_apply_11, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- Boundary/face bivariate regime (`-1 < ρ < 1`, `s ≤ ρ`): `orthantQPMinimizer = ![1, ρ]` and
`activeSet = {0}`. -/
theorem orthantQPMinimizer_and_activeSet_corrMatrix2_of_le {ρ s : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1)
    (hsρ : s ≤ ρ) :
    orthantQPMinimizer (corrMatrix2 ρ) ![1, s] = ![1, ρ] ∧
      activeSet (corrMatrix2 ρ) ![1, s] = {0} := by
  have hsub1 : (corrMatrix2 ρ).submatrix (↑· : ({0} : Finset (Fin 2)) → Fin 2)
      (↑· : ({0} : Finset (Fin 2)) → Fin 2) = 1 := by
    ext x y
    have hxy : x = y := Subtype.ext ((Finset.mem_singleton.mp x.property).trans
      (Finset.mem_singleton.mp y.property).symm)
    subst hxy; simp [corrMatrix2_apply]
  have hj_eq_one : ∀ j : ↥({0} : Finset (Fin 2))ᶜ, j.val = 1 := by
    rintro ⟨v, hv⟩
    have hjne : v ≠ 0 := by simpa using Finset.mem_compl.mp hv
    fin_cases v
    · exact absurd rfl hjne
    · rfl
  have hcert := eq_orthantQPMinimizer_and_activeSet_of_block (posDef_corrMatrix2 hlo hhi)
    (a := ![1, s]) (x := ![1, ρ]) {0}
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; rfl)
    (fun i ↦ by rw [hsub1, inv_one, one_mulVec]; simp [Finset.mem_singleton.mp i.property])
    (fun j ↦ by
      rw [hsub1, inv_one, one_mulVec]
      change (![1, ρ] : Fin 2 → ℝ) j.val =
        ∑ i : ({0} : Finset (Fin 2)), corrMatrix2 ρ j.val i.val * (![1, s] : Fin 2 → ℝ) i.val
      rw [Finset.univ_unique (α := ({0} : Finset (Fin 2))), Finset.sum_singleton]
      simp [hj_eq_one j, corrMatrix2_apply])
    (fun j ↦ by simpa [hj_eq_one j] using hsρ)
  exact ⟨hcert.1.symm, hcert.2.symm⟩

/-- Boundary/face bivariate regime (`s ≤ ρ`): `activeSet (corrMatrix2 ρ) ![1, s] = {0}`. -/
theorem activeSet_corrMatrix2_of_le {ρ s : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1) (hsρ : s ≤ ρ) :
    activeSet (corrMatrix2 ρ) ![1, s] = {0} :=
  (orthantQPMinimizer_and_activeSet_corrMatrix2_of_le hlo hhi hsρ).2

/-- Boundary/face bivariate regime (`s ≤ ρ`):
`orthantQPMinimizer (corrMatrix2 ρ) ![1, s] = ![1, ρ]`. -/
theorem orthantQPMinimizer_corrMatrix2_of_le {ρ s : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1)
    (hsρ : s ≤ ρ) :
    orthantQPMinimizer (corrMatrix2 ρ) ![1, s] = ![1, ρ] :=
  (orthantQPMinimizer_and_activeSet_corrMatrix2_of_le hlo hhi hsρ).1

/-- Boundary/face bivariate regime (`s ≤ ρ`): optimal quadratic value equals `1`. -/
theorem quadForm_inv_corrMatrix2_of_le {ρ s : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1) (hsρ : s ≤ ρ) :
    quadForm (corrMatrix2 ρ)⁻¹ (orthantQPMinimizer (corrMatrix2 ρ) ![1, s]) = 1 := by
  rw [orthantQPMinimizer_corrMatrix2_of_le hlo hhi hsρ, quadForm_apply,
    inv_corrMatrix2_mulVec hlo hhi ρ, dotProduct, Fin.sum_univ_two]
  have hpos : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp; ring

/-- Action of `corrInvFactor2 ρ` on `aBar = ![1, ρ]` in the boundary/face bivariate regime
(`s ≤ ρ`): `(C *ᵥ aBar) 0 = 1` and `(C *ᵥ aBar) 1 = 0`. -/
theorem corrInvFactor2_mulVec_of_le {ρ s : ℝ} (hlo : -1 < ρ) (hhi : ρ < 1) (hsρ : s ≤ ρ) :
    corrInvFactor2 ρ *ᵥ orthantQPMinimizer (corrMatrix2 ρ) ![1, s] = ![1, 0] := by
  rw [orthantQPMinimizer_corrMatrix2_of_le hlo hhi hsρ]
  ext i; fin_cases i
  · simp [mulVec, dotProduct, corrInvFactor2]
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
      corrInvFactor2_apply_10, corrInvFactor2_apply_11, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

end Bivariate

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Sharpness witness refuting the overstatement `\bar{a}_I > 0_I`: for the positive-definite
correlation matrix `S = corrMatrix2 (-1 / 2)` and threshold `a = ![1, -1 / 4]`, coordinate `1`
belongs to `activeSet S a` yet `orthantQPMinimizer S a 1 = -1 / 4 < 0`. -/
theorem exists_active_neg_coord_fin_two :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) (i : Fin 2),
      S.PosDef ∧ S.IsStandardized ∧ (∃ j, 0 < a j) ∧
        i ∈ activeSet S a ∧ orthantQPMinimizer S a i < 0 := by
  refine ⟨corrMatrix2 (-1 / 2), ![1, -1 / 4], 1,
    posDef_corrMatrix2 (by norm_num) (by norm_num),
    isStandardized_equicorrMatrix 2 (-1 / 2),
    ⟨0, by norm_num⟩, ?_, ?_⟩
  · rw [activeSet_corrMatrix2_of_lt (by norm_num) (by norm_num) (by norm_num)]
    exact Finset.mem_univ 1
  · rw [orthantQPMinimizer_corrMatrix2_of_lt (by norm_num) (by norm_num) (by norm_num)]
    norm_num

/-- Active non-vacuity and separation witnesses on `Fin 2`: exhibits both an interior minimizer
(`activeSet = univ`, `aBar = a`), a strict boundary minimizer (`activeSet = {0}`, `aBar ≠ a`),
and a feasible non-minimizer separating `IsOrthantQPMinimizer`. -/
private theorem exists_interior_and_boundary_witnesses_fin_two :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (a₁ a₂ y : Fin 2 → ℝ),
      S.PosDef ∧
        IsOrthantQPMinimizer S a₁ a₁ ∧ activeSet S a₁ = Finset.univ ∧
        IsOrthantQPMinimizer S a₂ ![1, 1 / 2] ∧ activeSet S a₂ = {0} ∧
        y ∈ upperOrthant a₂ ∧ ¬ IsOrthantQPMinimizer S a₂ y := by
  have hpd : (corrMatrix2 (1 / 2)).PosDef := posDef_corrMatrix2 (by norm_num) (by norm_num)
  refine ⟨corrMatrix2 (1 / 2), ![1, 3 / 4], ![1, 0], ![1, 0], hpd, ?_, ?_, ?_, ?_,
    self_mem_upperOrthant _, ?_⟩
  · rw [eq_orthantQPMinimizer_iff hpd]
    exact (orthantQPMinimizer_corrMatrix2_of_lt (by norm_num) (by norm_num) (by norm_num)).symm
  · exact activeSet_corrMatrix2_of_lt (by norm_num) (by norm_num) (by norm_num)
  · rw [eq_orthantQPMinimizer_iff hpd]
    exact (orthantQPMinimizer_corrMatrix2_of_le (by norm_num) (by norm_num) (by norm_num)).symm
  · exact activeSet_corrMatrix2_of_le (by norm_num) (by norm_num) (by norm_num)
  · intro hmin
    have heq := (eq_orthantQPMinimizer_iff hpd).mp hmin
    rw [orthantQPMinimizer_corrMatrix2_of_le (by norm_num) (by norm_num) (by norm_num)] at heq
    have h1 := congrFun heq 1
    norm_num at h1

end Witnesses

end PaperLib.OrthantQuadraticProgram
