module

public import PaperLib.Analysis.Matrix.GoldenThompson

/-!
# The Golden–Thompson Trace Inequality (Compatibility Module and Witnesses)

Compatibility module re-exporting the canonical Golden–Thompson trace inequality development in
`PaperLib.Analysis.Matrix.GoldenThompson` (including `Matrix.IsHermitian.re_trace_exp_sub_le`
and `Matrix.IsHermitian.re_trace_exp_add_eq_of_commute`), together with the compatibility real
symmetric alias `Matrix.IsSymm.trace_exp_add_le_trace_exp_mul_exp'` and concrete non-commuting
`2 × 2` real symmetric witnesses under standard Lean axioms.

## Main declarations

- `Matrix.IsSymm.trace_exp_add_le_trace_exp_mul_exp'`: compatibility alias for
  `Matrix.IsSymm.trace_exp_add_le_trace_exp_mul_exp`.
- `Matrix.goldenThompson_witness_fin_two`, `Matrix.goldenThompson_strict_witness_fin_two`:
  concrete `2 × 2` witnesses on non-commuting real symmetric matrices.

## References

- S. Golden, *Lower bounds for the Helmholtz function*, Phys. Rev. 137 (1965), B1127–B1128,
  doi:10.1103/PhysRev.137.B1127.
- C. J. Thompson, *Inequality with applications in statistical mechanics*, J. Math. Phys. 6
  (1965), 1812–1813, doi:10.1063/1.1704727.
- R. Bhatia, *Matrix Analysis*, Springer, 1997, doi:10.1007/978-1-4612-0653-8.
- R. Bhatia, *Positive Definite Matrices*, Princeton University Press, 2009,
  doi:10.1515/9781400827787.
* Ilya Archakov, Peter Reinhard Hansen, *Fast inversion of the generalized Fisher transformation
  of correlation matrices*, arXiv:2609.19028 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open NormedSpace

namespace Matrix

section Main

/-- **Golden–Thompson trace inequality** for real symmetric matrices `A, B : Matrix n n ℝ`. -/
theorem IsSymm.trace_exp_add_le_trace_exp_mul_exp' {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace :=
  hA.trace_exp_add_le_trace_exp_mul_exp hB

end Main

/-! ### Concrete `2 × 2` Witnesses -/

section Witnesses

private def mat2 (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_isSymm {a b d : ℝ} : (mat2 a b b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Concrete non-commuting `2 × 2` real symmetric witness for the Golden–Thompson inequality. -/
theorem goldenThompson_witness_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ B.IsSymm ∧ A * B ≠ B * A ∧
        (NormedSpace.exp (A + B)).trace ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  let A := mat2 1 0 0 0; let B := mat2 0 1 1 0
  refine ⟨A, B, mat2_isSymm, mat2_isSymm, fun h ↦ by
      have := congr_fun₂ h 0 1; simp [A, B, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this,
    IsSymm.trace_exp_add_le_trace_exp_mul_exp mat2_isSymm mat2_isSymm⟩

/-- Strict Golden–Thompson witness on non-commuting `2 × 2` real symmetric matrices
`A = [[2, 0], [0, -2]]` and `B = [[0, 2], [2, 0]]`. -/
theorem goldenThompson_strict_witness_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ B.IsSymm ∧ A * B ≠ B * A ∧
        (NormedSpace.exp (A + B)).trace < (NormedSpace.exp A * NormedSpace.exp B).trace := by
  let A := mat2 2 0 0 (-2); let B := mat2 0 2 2 0
  refine ⟨A, B, mat2_isSymm, mat2_isSymm, fun h ↦ by
      have := congr_fun₂ h 0 1
      simp [A, B, mat2, Matrix.mul_apply, Fin.sum_univ_two] at this
      linarith, ?_⟩
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c * c = 1 / 2 := by
    simp only [c]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hc_sq : c ^ 2 = 1 / 2 := by rw [sq]; exact hc2
  let U : Matrix (Fin 2) (Fin 2) ℝ := mat2 c c c (-c)
  have hUU : U * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, mat2, Matrix.mul_apply, Fin.sum_univ_two, hc2] <;> ring
  let u : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨U, U, hUU, hUU⟩
  have hexpA : exp A = diagonal ![Real.exp 2, Real.exp (-2)] := by
    rw [show A = diagonal ![2, -2] by ext i j; fin_cases i <;> fin_cases j <;> simp [A, mat2],
      Matrix.exp_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
  have hexpB : exp B = U * diagonal ![Real.exp 2, Real.exp (-2)] * U := by
    rw [show B = u.val * diagonal ![2, -2] * (u⁻¹).val by
        change B = U * diagonal ![2, -2] * U; ext i j; fin_cases i <;> fin_cases j <;>
          simp [B, U, mat2, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hc2],
      Matrix.exp_units_conj u (diagonal ![2, -2]), Matrix.exp_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [u, U, mat2, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_eq_exp_ℝ]
  have hrhs : (exp A * exp B).trace = (Real.exp 2 + Real.exp (-2)) ^ 2 / 2 := by
    rw [hexpA, hexpB]
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, U, mat2]
    ring_nf; rw [hc_sq]; ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let r : ℝ := 2 * Real.sqrt 2
  have hr_ne : r ≠ 0 := by positivity
  have hr2 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let a : ℝ := (2 + r) / 4; let b : ℝ := (2 - r) / 4
  let V : Matrix (Fin 2) (Fin 2) ℝ := mat2 (2 * a) (2 * b) 1 1
  let Vinv : Matrix (Fin 2) (Fin 2) ℝ := mat2 r⁻¹ (-(2 * b) * r⁻¹) (-r⁻¹) (2 * a * r⁻¹)
  have hV1 : V * Vinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Vinv, mat2, Matrix.mul_apply, Fin.sum_univ_two, a, b, r] <;>
      field_simp [hr_ne] <;> ring_nf
  have hV2 : Vinv * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V, Vinv, mat2, Matrix.mul_apply, Fin.sum_univ_two, a, b, r] <;>
      field_simp [hr_ne] <;> ring_nf
  let v : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨V, Vinv, hV1, hV2⟩
  have hAB_conj : A + B = v.val * diagonal ![r, -r] * (v⁻¹).val := by
    change A + B = V * diagonal ![r, -r] * Vinv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, B, V, Vinv, mat2, Matrix.mul_apply, Fin.sum_univ_two, a, b, r] <;>
      field_simp [hr_ne] <;> ring_nf
    rw [hsq2]; ring
  have hlhs : (exp (A + B)).trace = Real.exp r + Real.exp (-r) := by
    rw [hAB_conj, Matrix.exp_units_conj v (diagonal ![r, -r]), Matrix.exp_diagonal]
    have htr := Matrix.trace_mul_comm (v.val * diagonal (NormedSpace.exp ![r, -r])) (v⁻¹).val
    rw [htr, ← Matrix.mul_assoc, v.inv_mul, Matrix.one_mul]
    simp [Matrix.trace, Fin.sum_univ_two, Real.exp_eq_exp_ℝ]
  rw [hlhs, hrhs]
  have hr_lt : r < 3 := by
    have : r ^ 2 < 3 ^ 2 := by dsimp only [r]; nlinarith [hr2]
    nlinarith [Real.sqrt_nonneg 2]
  have hr_pos : 0 < r := by positivity
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hexp_r : Real.exp r < Real.exp 3 := Real.exp_lt_exp.mpr hr_lt
  have hexp_nr : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hexp4 : Real.exp 4 = Real.exp 1 * Real.exp 3 := by rw [← Real.exp_add]; norm_num
  have hexp2_sq : Real.exp 2 ^ 2 = Real.exp 4 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hexp_prod : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  have hpos_e3 : 0 < Real.exp 3 := Real.exp_pos 3
  have hpos_e2 : 0 < Real.exp 2 := Real.exp_pos 2
  have hpos_en2 : 0 < Real.exp (-2) := Real.exp_pos (-2)
  nlinarith [sq_nonneg (Real.exp (-2))]

end Witnesses

end Matrix
