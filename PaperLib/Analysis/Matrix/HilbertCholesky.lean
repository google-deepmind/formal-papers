module

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.LinearAlgebra.Determinant.Cauchy

import Mathlib.Algebra.Order.Star.Real

/-!
# Closed-Form Cholesky Factorization of Hilbert Matrices

For every order `n : ℕ`, this module constructs the explicit closed-form lower-triangular Cholesky
factor `Matrix.hilbertCholeskyFactor n : Matrix (Fin n) (Fin n) ℝ` of the real Hilbert matrix
`Matrix.hilbertMatrix ℝ n` (defined in 0-based coordinates by `((i : ℝ) + (j : ℝ) + 1)⁻¹`), proves
the Cholesky reconstruction identity `C_n * C_nᵀ = hilbertMatrix ℝ n` via an elementary
telescoping factorial sum, deduces positive definiteness of `hilbertMatrix ℝ n` and exact
identification with `Matrix.PosSemidef.minimalCholesky` and `TauCeti.cholesky`, and provides the
Hilbert diagonal ratio formula alongside explicit `Fin 2` and `Fin 3` evaluations and a sign-flip
uniqueness witness.

## Main declarations

- `Matrix.hilbertCholeskyFactor`, `Matrix.hilbertCholeskyFactor_def`,
  `Matrix.hilbertCholeskyFactor_apply`, `Matrix.hilbertCholeskyFactor_apply_of_le`,
  `Matrix.hilbertCholeskyFactor_apply_of_lt`, `Matrix.hilbertCholeskyFactor_diag_apply`,
  `Matrix.hilbertCholeskyFactor_diag_pos`, `Matrix.hilbertCholeskyFactor_isLowerTriangular`,
  `Matrix.hilbertCholeskyFactor_isPosDiagLowerTriangular`,
  `Matrix.hilbertCholeskyFactor_isMinimalLowerTriangular`,
  `Matrix.hilbertCholeskyFactor_det`, `Matrix.hilbertCholeskyFactor_det_pos`,
  `Matrix.hilbertCholeskyFactor_isUnit`,
  `Matrix.hilbertCholeskyFactor_chronologicalInv_eq_inv`.
- `Matrix.hilbertCholeskyFactor_mul_transpose`, `Matrix.hilbertCholeskyFactor_det_sq`.
- `Matrix.isSymm_hilbertMatrix`, `Matrix.posDef_hilbertMatrix`, `Matrix.posSemidef_hilbertMatrix`,
  `Matrix.hilbertMatrix_det_pos`, `Matrix.hilbertCholeskyFactor_eq_minimalCholesky`,
  `Matrix.hilbertCholeskyFactor_eq_tauCeti_cholesky`.
- `Matrix.hilbertMatrix_diag_ratio`, `Matrix.hilbertCholeskyFactor_fin_two`,
  `Matrix.hilbertCholeskyFactor_fin_three`, `Matrix.hilbertCholeskyFactor_det_fin_two`,
  `Matrix.hilbertCholeskyFactor_det_fin_three`, `Matrix.hilbertMatrix_fin_two`,
  `Matrix.hilbertMatrix_fin_three`, `Matrix.hilbertMatrix_fin_two_witness`,
  `Matrix.hilbertMatrix_fin_three_witness`, `Matrix.neg_hilbertCholeskyFactor_fin_two_witness`.

## References

* Nian Shao, Yuji Nakatsukasa, *Accelerating preconditioned Jacobi methods via
  perturbation-inspired pivoting*, arXiv:2607.23187 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Closed-Form Cholesky Factor of the Hilbert Matrix -/

section Factor

/-- The closed-form lower-triangular Cholesky factor `C_n` of the `n × n` real Hilbert matrix,
with `(i, j)`-entry `√(2j + 1) * (i!)^2 / ((i + j + 1)! * (i - j)!)` for `j ≤ i` and `0` for
`i < j` (in 0-based `Fin n` coordinates). -/
noncomputable def hilbertCholeskyFactor (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j.val ≤ i.val then
      Real.sqrt (2 * (j.val : ℝ) + 1) * (i.val.factorial : ℝ) ^ 2 /
        (((i.val + j.val + 1).factorial : ℝ) * ((i.val - j.val).factorial : ℝ))
    else 0

/-- Definitional unfolding of `Matrix.hilbertCholeskyFactor`. -/
theorem hilbertCholeskyFactor_def (n : ℕ) :
    hilbertCholeskyFactor n = Matrix.of fun i j ↦
      if j.val ≤ i.val then
        Real.sqrt (2 * (j.val : ℝ) + 1) * (i.val.factorial : ℝ) ^ 2 /
          (((i.val + j.val + 1).factorial : ℝ) * ((i.val - j.val).factorial : ℝ))
      else 0 := rfl

/-- Entrywise formula for `Matrix.hilbertCholeskyFactor`. -/
@[simp, grind =]
theorem hilbertCholeskyFactor_apply (n : ℕ) (i j : Fin n) :
    hilbertCholeskyFactor n i j =
      if j.val ≤ i.val then
        Real.sqrt (2 * (j.val : ℝ) + 1) * (i.val.factorial : ℝ) ^ 2 /
          (((i.val + j.val + 1).factorial : ℝ) * ((i.val - j.val).factorial : ℝ))
      else 0 := rfl

/-- Lower-triangular entry formula for `Matrix.hilbertCholeskyFactor` when `j ≤ i`. -/
theorem hilbertCholeskyFactor_apply_of_le {n : ℕ} {i j : Fin n} (hji : j ≤ i) :
    hilbertCholeskyFactor n i j =
      Real.sqrt (2 * (j.val : ℝ) + 1) * (i.val.factorial : ℝ) ^ 2 /
        (((i.val + j.val + 1).factorial : ℝ) * ((i.val - j.val).factorial : ℝ)) := by
  simp [Fin.le_def.mp hji]

/-- Strict upper-triangular vanishing for `Matrix.hilbertCholeskyFactor` when `i < j`. -/
theorem hilbertCholeskyFactor_apply_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    hilbertCholeskyFactor n i j = 0 := by
  simp [not_le_of_gt (Fin.lt_def.mp hij)]

/-- Diagonal entry formula for `Matrix.hilbertCholeskyFactor`. -/
theorem hilbertCholeskyFactor_diag_apply (n : ℕ) (i : Fin n) :
    hilbertCholeskyFactor n i i =
      Real.sqrt (2 * (i.val : ℝ) + 1) * (i.val.factorial : ℝ) ^ 2 /
        ((2 * i.val + 1).factorial : ℝ) := by
  rw [hilbertCholeskyFactor_apply_of_le le_rfl, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    mul_one, show i.val + i.val + 1 = 2 * i.val + 1 by omega]

/-- Every diagonal entry of `Matrix.hilbertCholeskyFactor n` is strictly positive. -/
theorem hilbertCholeskyFactor_diag_pos (n : ℕ) (i : Fin n) :
    0 < hilbertCholeskyFactor n i i := by
  rw [hilbertCholeskyFactor_diag_apply]
  positivity

/-- `Matrix.hilbertCholeskyFactor n` is lower triangular. -/
theorem hilbertCholeskyFactor_isLowerTriangular (n : ℕ) :
    (hilbertCholeskyFactor n).IsLowerTriangular :=
  fun _ _ hij ↦ hilbertCholeskyFactor_apply_of_lt hij

/-- `Matrix.hilbertCholeskyFactor n` is positive-diagonal lower triangular. -/
theorem hilbertCholeskyFactor_isPosDiagLowerTriangular (n : ℕ) :
    (hilbertCholeskyFactor n).IsPosDiagLowerTriangular :=
  ⟨hilbertCholeskyFactor_isLowerTriangular n, hilbertCholeskyFactor_diag_pos n⟩

/-- `Matrix.hilbertCholeskyFactor n` is minimal lower triangular. -/
theorem hilbertCholeskyFactor_isMinimalLowerTriangular (n : ℕ) :
    (hilbertCholeskyFactor n).IsMinimalLowerTriangular :=
  (hilbertCholeskyFactor_isPosDiagLowerTriangular n).isMinimalLowerTriangular

/-- Closed-form product formula for the determinant of `Matrix.hilbertCholeskyFactor n`. -/
theorem hilbertCholeskyFactor_det (n : ℕ) :
    (hilbertCholeskyFactor n).det =
      ∏ i : Fin n,
        Real.sqrt (2 * (i.val : ℝ) + 1) * (i.val.factorial : ℝ) ^ 2 /
          ((2 * i.val + 1).factorial : ℝ) := by
  rw [det_of_isLowerTriangular _ (hilbertCholeskyFactor_isLowerTriangular n)]
  exact Finset.prod_congr rfl fun i _ ↦ hilbertCholeskyFactor_diag_apply n i

/-- `Matrix.hilbertCholeskyFactor n` has strictly positive determinant. -/
theorem hilbertCholeskyFactor_det_pos (n : ℕ) : 0 < (hilbertCholeskyFactor n).det :=
  (hilbertCholeskyFactor_isPosDiagLowerTriangular n).det_pos

/-- `Matrix.hilbertCholeskyFactor n` is invertible in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem hilbertCholeskyFactor_isUnit (n : ℕ) : IsUnit (hilbertCholeskyFactor n) :=
  (hilbertCholeskyFactor_isPosDiagLowerTriangular n).isUnit

/-- The chronological inverse of `Matrix.hilbertCholeskyFactor n` equals its matrix inverse. -/
theorem hilbertCholeskyFactor_chronologicalInv_eq_inv (n : ℕ) :
    (hilbertCholeskyFactor n).chronologicalInv = (hilbertCholeskyFactor n)⁻¹ :=
  (hilbertCholeskyFactor_isPosDiagLowerTriangular n).chronologicalInv_eq_inv

end Factor

/-! ### Telescoping Proof of `C_n * C_nᵀ = hilbertMatrix ℝ n` -/

section CholeskyIdentity

private lemma hilbert_telescoping_term (i k j : ℕ) (hj : j ≤ min i k) :
    let m := min i k
    let U : ℕ → ℝ := fun t ↦
      if t ≤ m then
        1 / (((i + t).factorial : ℝ) * ((i - t).factorial : ℝ) *
          ((k + t).factorial : ℝ) * ((k - t).factorial : ℝ))
      else 0
    ((i : ℝ) + (k : ℝ) + 1) *
        ((2 * (j : ℝ) + 1) /
          (((i + j + 1).factorial : ℝ) * ((i - j).factorial : ℝ) *
            ((k + j + 1).factorial : ℝ) * ((k - j).factorial : ℝ))) =
      U j - U (j + 1) := by
  intro m U
  have hji : j ≤ i := le_trans hj (min_le_left i k)
  have hjk : j ≤ k := le_trans hj (min_le_right i k)
  have hD_ne :
      (((i + j + 1).factorial : ℝ) * ((i - j).factorial : ℝ) *
        ((k + j + 1).factorial : ℝ) * ((k - j).factorial : ℝ)) ≠ 0 := by
    positivity
  have hUj :
      U j = ((i : ℝ) + (j : ℝ) + 1) * ((k : ℝ) + (j : ℝ) + 1) /
        (((i + j + 1).factorial : ℝ) * ((i - j).factorial : ℝ) *
          ((k + j + 1).factorial : ℝ) * ((k - j).factorial : ℝ)) := by
    dsimp only [U, m]
    simp only [hj, ↓reduceIte]
    have hE_ne :
        (((i + j).factorial : ℝ) * ((i - j).factorial : ℝ) *
          ((k + j).factorial : ℝ) * ((k - j).factorial : ℝ)) ≠ 0 := by
      positivity
    rw [div_eq_div_iff hE_ne hD_ne, one_mul]
    have hi_fac :
        ((i + j + 1).factorial : ℝ) = ((i : ℝ) + (j : ℝ) + 1) * ((i + j).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hk_fac :
        ((k + j + 1).factorial : ℝ) = ((k : ℝ) + (j : ℝ) + 1) * ((k + j).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hi_fac, hk_fac]
    ring
  have hUj1 :
      U (j + 1) = ((i : ℝ) - (j : ℝ)) * ((k : ℝ) - (j : ℝ)) /
        (((i + j + 1).factorial : ℝ) * ((i - j).factorial : ℝ) *
          ((k + j + 1).factorial : ℝ) * ((k - j).factorial : ℝ)) := by
    by_cases hj1 : j + 1 ≤ m
    · simp only [U, hj1, ↓reduceIte]
      have hE1_ne :
          (((i + (j + 1)).factorial : ℝ) * ((i - (j + 1)).factorial : ℝ) *
            ((k + (j + 1)).factorial : ℝ) * ((k - (j + 1)).factorial : ℝ)) ≠ 0 := by
        positivity
      rw [div_eq_div_iff hE1_ne hD_ne, one_mul]
      have hi_sub : i - j = (i - (j + 1)) + 1 := by omega
      have hk_sub : k - j = (k - (j + 1)) + 1 := by omega
      have hi_fac :
          ((i - j).factorial : ℝ) = ((i : ℝ) - (j : ℝ)) * ((i - (j + 1)).factorial : ℝ) := by
        conv_lhs => rw [hi_sub, Nat.factorial_succ]
        rw [Nat.cast_mul, ← hi_sub, Nat.cast_sub hji]
      have hk_fac :
          ((k - j).factorial : ℝ) = ((k : ℝ) - (j : ℝ)) * ((k - (j + 1)).factorial : ℝ) := by
        conv_lhs => rw [hk_sub, Nat.factorial_succ]
        rw [Nat.cast_mul, ← hk_sub, Nat.cast_sub hjk]
      have hi_add : i + (j + 1) = i + j + 1 := by omega
      have hk_add : k + (j + 1) = k + j + 1 := by omega
      rw [hi_add, hk_add, hi_fac, hk_fac]
      ring
    · simp only [U, hj1, ↓reduceIte]
      have hjm : j = m := by omega
      have hor : ((i : ℝ) - (j : ℝ)) * ((k : ℝ) - (j : ℝ)) = 0 := by
        rcases min_cases i k with ⟨hm, _⟩ | ⟨hm, _⟩
        · have hij : i = j := by omega
          simp [hij]
        · have hkj : k = j := by omega
          simp [hkj]
      rw [hor, zero_div]
  rw [hUj, hUj1, ← sub_div, mul_div_assoc', eq_div_iff hD_ne]
  rw [div_mul_cancel₀ _ hD_ne]
  ring

private lemma hilbert_telescoping_sum (i k : ℕ) :
    ∑ j ∈ Finset.range (min i k + 1),
        (2 * (j : ℝ) + 1) /
          (((i + j + 1).factorial : ℝ) * ((i - j).factorial : ℝ) *
            ((k + j + 1).factorial : ℝ) * ((k - j).factorial : ℝ)) =
      1 / (((i : ℝ) + (k : ℝ) + 1) * ((i.factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2)) := by
  let m := min i k
  let U : ℕ → ℝ := fun t ↦
    if t ≤ m then
      1 / (((i + t).factorial : ℝ) * ((i - t).factorial : ℝ) *
        ((k + t).factorial : ℝ) * ((k - t).factorial : ℝ))
    else 0
  have hsum :
      ((i : ℝ) + (k : ℝ) + 1) *
          ∑ j ∈ Finset.range (m + 1),
            (2 * (j : ℝ) + 1) /
              (((i + j + 1).factorial : ℝ) * ((i - j).factorial : ℝ) *
                ((k + j + 1).factorial : ℝ) * ((k - j).factorial : ℝ)) =
        U 0 - U (m + 1) := by
    rw [Finset.mul_sum]
    have hcongr :
        ∑ j ∈ Finset.range (m + 1),
            ((i : ℝ) + (k : ℝ) + 1) *
              ((2 * (j : ℝ) + 1) /
                (((i + j + 1).factorial : ℝ) * ((i - j).factorial : ℝ) *
                  ((k + j + 1).factorial : ℝ) * ((k - j).factorial : ℝ))) =
          ∑ j ∈ Finset.range (m + 1), (U j - U (j + 1)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact hilbert_telescoping_term i k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [hcongr, Finset.sum_range_sub' U (m + 1)]
  have hU0 : U 0 = 1 / ((i.factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2) := by
    simp only [U, Nat.zero_le, ↓reduceIte, add_zero, tsub_zero]
    ring
  have hUm1 : U (m + 1) = 0 := by
    simp [U]
  rw [hU0, hUm1, sub_zero] at hsum
  rw [eq_div_iff (by positivity)]
  calc
    (∑ j ∈ Finset.range (min i k + 1),
        (2 * (j : ℝ) + 1) /
          (((i + j + 1).factorial : ℝ) * ((i - j).factorial : ℝ) *
            ((k + j + 1).factorial : ℝ) * ((k - j).factorial : ℝ))) *
        (((i : ℝ) + (k : ℝ) + 1) * ((i.factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2))
      = (((i : ℝ) + (k : ℝ) + 1) *
          ∑ j ∈ Finset.range (m + 1),
            (2 * (j : ℝ) + 1) /
              (((i + j + 1).factorial : ℝ) * ((i - j).factorial : ℝ) *
                ((k + j + 1).factorial : ℝ) * ((k - j).factorial : ℝ))) *
          ((i.factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2) := by ring
    _ = 1 / ((i.factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2) *
          ((i.factorial : ℝ) ^ 2 * (k.factorial : ℝ) ^ 2) := by rw [hsum]
    _ = 1 := div_mul_cancel₀ _ (by positivity)

/-- **Exact Cholesky reconstruction of the Hilbert matrix**: for every `n : ℕ`,
`hilbertCholeskyFactor n * (hilbertCholeskyFactor n)ᵀ = hilbertMatrix ℝ n`. -/
@[simp, grind =]
theorem hilbertCholeskyFactor_mul_transpose (n : ℕ) :
    hilbertCholeskyFactor n * (hilbertCholeskyFactor n)ᵀ = hilbertMatrix ℝ n := by
  ext i k
  rw [Matrix.mul_apply, hilbertMatrix_apply]
  let m := min i.val k.val
  let f : ℕ → ℝ := fun j ↦
    if j ≤ m then
      (2 * (j : ℝ) + 1) /
        (((i.val + j + 1).factorial : ℝ) * ((i.val - j).factorial : ℝ) *
          ((k.val + j + 1).factorial : ℝ) * ((k.val - j).factorial : ℝ))
    else 0
  have hterm : ∀ j : Fin n,
      hilbertCholeskyFactor n i j * (hilbertCholeskyFactor n)ᵀ j k =
        (i.val.factorial : ℝ) ^ 2 * (k.val.factorial : ℝ) ^ 2 * f j.val := by
    intro j
    rw [transpose_apply]
    by_cases hjm : j.val ≤ m
    · have hji : j ≤ i := Fin.le_def.mpr (le_trans hjm (min_le_left i.val k.val))
      have hjk : j ≤ k := Fin.le_def.mpr (le_trans hjm (min_le_right i.val k.val))
      rw [hilbertCholeskyFactor_apply_of_le hji, hilbertCholeskyFactor_apply_of_le hjk]
      simp only [f, hjm, ↓reduceIte]
      have hsqrt : Real.sqrt (2 * (j.val : ℝ) + 1) * Real.sqrt (2 * (j.val : ℝ) + 1) =
          2 * (j.val : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
      calc
        (Real.sqrt (2 * (j.val : ℝ) + 1) * (i.val.factorial : ℝ) ^ 2 /
            (((i.val + j.val + 1).factorial : ℝ) * ((i.val - j.val).factorial : ℝ))) *
          (Real.sqrt (2 * (j.val : ℝ) + 1) * (k.val.factorial : ℝ) ^ 2 /
            (((k.val + j.val + 1).factorial : ℝ) * ((k.val - j.val).factorial : ℝ)))
          = (Real.sqrt (2 * (j.val : ℝ) + 1) * Real.sqrt (2 * (j.val : ℝ) + 1)) *
              ((i.val.factorial : ℝ) ^ 2 * (k.val.factorial : ℝ) ^ 2) /
              ((((i.val + j.val + 1).factorial : ℝ) * ((i.val - j.val).factorial : ℝ) *
                ((k.val + j.val + 1).factorial : ℝ) * ((k.val - j.val).factorial : ℝ))) := by ring
        _ = (i.val.factorial : ℝ) ^ 2 * (k.val.factorial : ℝ) ^ 2 *
              ((2 * (j.val : ℝ) + 1) /
                (((i.val + j.val + 1).factorial : ℝ) * ((i.val - j.val).factorial : ℝ) *
                  ((k.val + j.val + 1).factorial : ℝ) * ((k.val - j.val).factorial : ℝ))) := by
            rw [hsqrt]; ring
    · simp only [f, hjm, ↓reduceIte, mul_zero]
      have hnot : ¬ j.val ≤ i.val ∨ ¬ j.val ≤ k.val := by omega
      rcases hnot with hni | hnk
      · rw [hilbertCholeskyFactor_apply_of_lt (Fin.lt_def.mpr (lt_of_not_ge hni)), zero_mul]
      · rw [hilbertCholeskyFactor_apply_of_lt (Fin.lt_def.mpr (lt_of_not_ge hnk)), mul_zero]
  have hsum_eq :
      ∑ j : Fin n, hilbertCholeskyFactor n i j * (hilbertCholeskyFactor n)ᵀ j k =
        (i.val.factorial : ℝ) ^ 2 * (k.val.factorial : ℝ) ^ 2 * ∑ j ∈ Finset.range n, f j := by
    simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range f n]
  have hm_lt : m + 1 ≤ n := by omega
  have hrange :
      ∑ j ∈ Finset.range n, f j =
        ∑ j ∈ Finset.range (m + 1),
          (2 * (j : ℝ) + 1) /
            (((i.val + j + 1).factorial : ℝ) * ((i.val - j).factorial : ℝ) *
              ((k.val + j + 1).factorial : ℝ) * ((k.val - j).factorial : ℝ)) := by
    rw [← Finset.sum_subset (Finset.range_mono hm_lt) fun j _ hj ↦ by
      have hnot : ¬ j ≤ m := fun h ↦ hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [f, hnot]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [f, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  rw [hsum_eq, hrange, hilbert_telescoping_sum i.val k.val, ← one_div]
  rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Determinant squaring relation `(hilbertCholeskyFactor n).det ^ 2 = (hilbertMatrix ℝ n).det`. -/
theorem hilbertCholeskyFactor_det_sq (n : ℕ) :
    (hilbertCholeskyFactor n).det ^ 2 = (hilbertMatrix ℝ n).det := by
  have h := congrArg Matrix.det (hilbertCholeskyFactor_mul_transpose n)
  simpa only [det_mul, det_transpose, sq] using h

end CholeskyIdentity

/-! ### Positive Definiteness and Minimal Cholesky Identification -/

section PosDefAndMinimal

/-- Every Hilbert matrix `hilbertMatrix K n` over a field `K` is symmetric. -/
theorem isSymm_hilbertMatrix {K : Type*} [Field K] (n : ℕ) : (hilbertMatrix K n).IsSymm :=
  hilbertMatrix_transpose n

/-- Every real Hilbert matrix `hilbertMatrix ℝ n` is positive definite. -/
theorem posDef_hilbertMatrix (n : ℕ) : (hilbertMatrix ℝ n).PosDef := by
  have hinj : Function.Injective (hilbertCholeskyFactor n).vecMul :=
    vecMul_injective_of_isUnit (hilbertCholeskyFactor_isUnit n)
  have hpd : (hilbertCholeskyFactor n * (hilbertCholeskyFactor n)ᵀ).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.mul_conjTranspose_self (hilbertCholeskyFactor n) hinj
  rwa [hilbertCholeskyFactor_mul_transpose] at hpd

/-- Every real Hilbert matrix `hilbertMatrix ℝ n` is positive semidefinite. -/
theorem posSemidef_hilbertMatrix (n : ℕ) : (hilbertMatrix ℝ n).PosSemidef :=
  (posDef_hilbertMatrix n).posSemidef

/-- Every real Hilbert matrix `hilbertMatrix ℝ n` has strictly positive determinant. -/
theorem hilbertMatrix_det_pos (n : ℕ) : 0 < (hilbertMatrix ℝ n).det :=
  (posDef_hilbertMatrix n).det_pos

/-- `Matrix.hilbertCholeskyFactor n` coincides with the canonical minimal Cholesky factor
`(posDef_hilbertMatrix n).posSemidef.minimalCholesky`. -/
theorem hilbertCholeskyFactor_eq_minimalCholesky (n : ℕ) :
    hilbertCholeskyFactor n = (posDef_hilbertMatrix n).posSemidef.minimalCholesky :=
  ((posDef_hilbertMatrix n).posSemidef.minimalCholesky_eq_of_isMinimal
    (hilbertCholeskyFactor_isMinimalLowerTriangular n)
    (hilbertCholeskyFactor_mul_transpose n)).symm

/-- `Matrix.hilbertCholeskyFactor n` coincides with `TauCeti.cholesky` applied to
`hilbertMatrix ℝ n`. -/
theorem hilbertCholeskyFactor_eq_tauCeti_cholesky (n : ℕ) :
    hilbertCholeskyFactor n =
      (TauCeti.cholesky
        ⟨⟨hilbertMatrix ℝ n, isHermitian_iff_isSymm.mpr (isSymm_hilbertMatrix n)⟩,
          posDef_hilbertMatrix n⟩).val := by
  rw [hilbertCholeskyFactor_eq_minimalCholesky]
  exact PosSemidef.minimalCholesky_eq_tauCeti_cholesky
    ⟨⟨hilbertMatrix ℝ n, isHermitian_iff_isSymm.mpr (isSymm_hilbertMatrix n)⟩,
      posDef_hilbertMatrix n⟩

end PosDefAndMinimal

/-! ### Diagonal Ratio and Low-Order Witnesses -/

section RatioAndWitnesses

/-- Ratio between the top-left and bottom-right diagonal entries of `hilbertMatrix ℝ n` for
`n ≥ 1`: `(H_n)_{0,0} / (H_n)_{n-1,n-1} = 2n - 1`. -/
theorem hilbertMatrix_diag_ratio {n : ℕ} (hn : 1 ≤ n) :
    hilbertMatrix ℝ n ⟨0, hn⟩ ⟨0, hn⟩ /
        hilbertMatrix ℝ n ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      2 * (n : ℝ) - 1 := by
  simp only [hilbertMatrix_apply, Nat.cast_zero, zero_add, inv_one, one_div]
  rw [Nat.cast_sub hn, Nat.cast_one, inv_inv]
  ring

/-- Explicit entrywise matrix for `Matrix.hilbertCholeskyFactor 2`. -/
theorem hilbertCholeskyFactor_fin_two :
    hilbertCholeskyFactor 2 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 1 / 2 else Real.sqrt 3 / 6) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hilbertCholeskyFactor_apply, Nat.factorial]

/-- Explicit entrywise matrix for `Matrix.hilbertCholeskyFactor 3`. -/
theorem hilbertCholeskyFactor_fin_three :
    hilbertCholeskyFactor 3 =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 then (if j = 0 then 1 else 0)
        else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then Real.sqrt 3 / 6 else 0)
        else (if j = 0 then 1 / 3 else if j = 1 then Real.sqrt 3 / 6 else Real.sqrt 5 / 30) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hilbertCholeskyFactor_apply, Nat.factorial] <;> ring

/-- Explicit determinant `√3 / 6` of `Matrix.hilbertCholeskyFactor 2`. -/
theorem hilbertCholeskyFactor_det_fin_two :
    (hilbertCholeskyFactor 2).det = Real.sqrt 3 / 6 := by
  rw [hilbertCholeskyFactor_det, Fin.prod_univ_two]
  norm_num [Nat.factorial]

/-- Explicit determinant `√15 / 180` of `Matrix.hilbertCholeskyFactor 3`. -/
theorem hilbertCholeskyFactor_det_fin_three :
    (hilbertCholeskyFactor 3).det = Real.sqrt 15 / 180 := by
  have hsqrt : Real.sqrt 3 * Real.sqrt 5 = Real.sqrt 15 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hilbertCholeskyFactor_det, Fin.prod_univ_three]
  norm_num [Nat.factorial]
  calc
    Real.sqrt 3 / 6 * (Real.sqrt 5 * 4 / 120) = (Real.sqrt 3 * Real.sqrt 5) / 180 := by ring
    _ = Real.sqrt 15 / 180 := by rw [hsqrt]

/-- Explicit entrywise matrix for `Matrix.hilbertMatrix ℝ 2`. -/
theorem hilbertMatrix_fin_two :
    hilbertMatrix ℝ 2 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 1 / 2)
        else (if j = 0 then 1 / 2 else 1 / 3) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hilbertMatrix_apply]

/-- Explicit entrywise matrix for `Matrix.hilbertMatrix ℝ 3`. -/
theorem hilbertMatrix_fin_three :
    hilbertMatrix ℝ 3 =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 then (if j = 0 then 1 else if j = 1 then 1 / 2 else 1 / 3)
        else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then 1 / 3 else 1 / 4)
        else (if j = 0 then 1 / 3 else if j = 1 then 1 / 4 else 1 / 5) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [hilbertMatrix_apply]

/-- Concrete `Fin 2` Cholesky product, determinant, and diagonal-ratio witness
(`1 / (1 / 3) = 3 > 2`). -/
theorem hilbertMatrix_fin_two_witness :
    hilbertCholeskyFactor 2 * (hilbertCholeskyFactor 2)ᵀ =
        (Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then 1 else 1 / 2)
          else (if j = 0 then 1 / 2 else 1 / 3)) ∧
      (hilbertCholeskyFactor 2).det ^ 2 = 1 / 12 ∧
      (hilbertMatrix ℝ 2).det = 1 / 12 ∧
      hilbertMatrix ℝ 2 0 0 / hilbertMatrix ℝ 2 1 1 = 3 ∧
      (2 : ℝ) < hilbertMatrix ℝ 2 0 0 / hilbertMatrix ℝ 2 1 1 := by
  have hprod : hilbertCholeskyFactor 2 * (hilbertCholeskyFactor 2)ᵀ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 1 / 2)
        else (if j = 0 then 1 / 2 else 1 / 3) := by
    rw [hilbertCholeskyFactor_mul_transpose, hilbertMatrix_fin_two]
  have hcdet : (hilbertCholeskyFactor 2).det ^ 2 = 1 / 12 := by
    rw [hilbertCholeskyFactor_det_fin_two, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hhdet : (hilbertMatrix ℝ 2).det = 1 / 12 := by
    rw [← hilbertCholeskyFactor_det_sq, hcdet]
  have hratio : hilbertMatrix ℝ 2 0 0 / hilbertMatrix ℝ 2 1 1 = 3 := by
    simpa using (hilbertMatrix_diag_ratio (n := 2) (by decide)).trans (by norm_num)
  exact ⟨hprod, hcdet, hhdet, hratio, by linarith⟩

/-- Concrete `Fin 3` Cholesky product, determinant, and diagonal-ratio witness (`1 / (1/5) = 5`). -/
theorem hilbertMatrix_fin_three_witness :
    hilbertCholeskyFactor 3 * (hilbertCholeskyFactor 3)ᵀ =
        (Matrix.of fun i j : Fin 3 ↦
          if i = 0 then (if j = 0 then 1 else if j = 1 then 1 / 2 else 1 / 3)
          else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then 1 / 3 else 1 / 4)
          else (if j = 0 then 1 / 3 else if j = 1 then 1 / 4 else 1 / 5)) ∧
      (hilbertCholeskyFactor 3).det ^ 2 = 1 / 2160 ∧
      (hilbertMatrix ℝ 3).det = 1 / 2160 ∧
      hilbertMatrix ℝ 3 0 0 / hilbertMatrix ℝ 3 2 2 = 5 := by
  have hprod : hilbertCholeskyFactor 3 * (hilbertCholeskyFactor 3)ᵀ =
      Matrix.of fun i j : Fin 3 ↦
        if i = 0 then (if j = 0 then 1 else if j = 1 then 1 / 2 else 1 / 3)
        else if i = 1 then (if j = 0 then 1 / 2 else if j = 1 then 1 / 3 else 1 / 4)
        else (if j = 0 then 1 / 3 else if j = 1 then 1 / 4 else 1 / 5) := by
    rw [hilbertCholeskyFactor_mul_transpose, hilbertMatrix_fin_three]
  have hcdet : (hilbertCholeskyFactor 3).det ^ 2 = 1 / 2160 := by
    rw [hilbertCholeskyFactor_det_fin_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hhdet : (hilbertMatrix ℝ 3).det = 1 / 2160 := by
    rw [← hilbertCholeskyFactor_det_sq, hcdet]
  have hratio : hilbertMatrix ℝ 3 0 0 / hilbertMatrix ℝ 3 2 2 = 5 := by
    simpa using (hilbertMatrix_diag_ratio (n := 3) (by decide)).trans (by norm_num)
  exact ⟨hprod, hcdet, hhdet, hratio⟩

/-- Sharpness of diagonal positivity for Cholesky uniqueness: on `Fin 2`, `-hilbertCholeskyFactor 2`
is lower triangular and satisfies `(-C_2) * (-C_2)ᵀ = hilbertMatrix ℝ 2`, yet differs from
`hilbertCholeskyFactor 2` because its diagonal entries are negative. -/
theorem neg_hilbertCholeskyFactor_fin_two_witness :
    (-hilbertCholeskyFactor 2).IsLowerTriangular ∧
      (-hilbertCholeskyFactor 2) * (-hilbertCholeskyFactor 2)ᵀ = hilbertMatrix ℝ 2 ∧
      -hilbertCholeskyFactor 2 ≠ hilbertCholeskyFactor 2 ∧
      ¬ (-hilbertCholeskyFactor 2).IsMinimalLowerTriangular := by
  refine ⟨(hilbertCholeskyFactor_isLowerTriangular 2).neg, ?_, ?_, ?_⟩
  · simp [hilbertCholeskyFactor_mul_transpose]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    rw [Matrix.neg_apply, hilbertCholeskyFactor_fin_two] at h00
    norm_num at h00
  · intro hmin
    have h00 : 0 ≤ (-hilbertCholeskyFactor 2) 0 0 := hmin.diag_nonneg 0
    rw [Matrix.neg_apply, hilbertCholeskyFactor_fin_two] at h00
    norm_num at h00

end RatioAndWitnesses

end Matrix
