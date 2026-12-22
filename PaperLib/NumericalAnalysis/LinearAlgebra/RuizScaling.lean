module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Symmetric Ruiz Equilibration, Diagonal Equilibration, and Van der Sluis Conditioning

This module develops symmetric Ruiz equilibration in the $\ell_\infty$ row norm, symmetric diagonal
equilibration, van der Sluis's optimal diagonal conditioning theorem, and diagonal / $2 \times 2$
Ruiz convergence:

1. **Symmetric Ruiz equilibration (`Matrix.rowInfNorm`, `Matrix.ruizScaleVec`,
   `Matrix.symmRuizStep`, `Matrix.symmRuizSeq`, `Matrix.symmRuizDiag`)**: accumulated diagonal
   congruence, symmetry / SPD / invertibility preservation, exact preconditioned system equivalence,
   fixed points, and one-step entrywise bound `|A.symmRuizStep i j| ≤ 1` (`maxEigenvalue ≤ card ι`).
2. **Diagonal equilibration & van der Sluis (`Matrix.diagEquilibrate`,
   `Matrix.PosDef.congruenceDiagonal`, `Matrix.PosDef.spectralCond_diagEquilibrate_le`)**: unit
   diagonal, Cauchy–Schwarz bound `≤ 1`, spectral/`l2CondNumber` identification, and
   `κ₂(A.diagEquilibrate) ≤ card ι * κ₂(D A D)`.
3. **Asymptotic & finite-step convergence**: one-step convergence on positive diagonal matrices,
   superlinear contraction and asymptotic limit `1` for $2 \times 2$ PSD matrices, and finite-step
   stabilization for $2 \times 2$ SPD matrices.
4. **Non-vacuity & sharpness witnesses**: `Fin 2` strict conditioning reduction and two-step vs
   one-step equilibration, non-identity fixed point, `Fin 1` equality, `Fin 3` suboptimality
   (`54` vs `45`), and `e i = 0` degeneracy.

## Main declarations

- **Symmetric Ruiz scaling**: `Matrix.rowInfNorm`, `Matrix.ruizScaleVec`, `Matrix.symmRuizStep`,
  `Matrix.symmRuizSeq`, `Matrix.symmRuizDiag`, `Matrix.abs_symmRuizStep_le_one`,
  `Matrix.maxEigenvalue_symmRuizStep_le_card`, `Matrix.symmRuizSeq_mulVec_eq_iff`.
- **Diagonal equilibration & van der Sluis**: `Matrix.PosDef.congruenceDiagonal`,
  `Matrix.diagEquilibrate`, `Matrix.PosDef.spectralCond_eq_l2CondNumber`,
  `Matrix.PosDef.spectralCond_diagEquilibrate_le`, `Matrix.PosDef.l2CondNumber_diagEquilibrate_le`.
- **Convergence & witnesses**: `Matrix.symmRuizSeq_diagonal_of_pos`,
  `Matrix.rowInfNorm_symmRuizSeq_finTwo_contract`, `Matrix.tendsto_rowInfNorm_symmRuizSeq_finTwo`,
  `Matrix.PosDef.exists_rowInfNorm_symmRuizSeq_eq_one_finTwo`,
  `Matrix.exists_diagEquilibrate_suboptimal_fin_three`.

## References

* Xi Gao, Jinxin Xiong, Akang Wang, Qihong Duan, Jiang Xue, et al., *IPM-LSTM: A Learning-Based
  Interior Point Method for Solving Nonlinear Programs*, arXiv:2410.15731 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

private lemma inv_sqrt_mul_self_mul_inv_sqrt {r : ℝ} (hr : 0 < r) :
    (Real.sqrt r)⁻¹ * r * (Real.sqrt r)⁻¹ = 1 := by
  rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hr.le, inv_mul_cancel₀ hr.ne']

/-! ### 1. Row ∞-Norm and Symmetric Ruiz Equilibration -/

section SymmRuiz

section RowInfNorm

variable {ι : Type*} [Fintype ι]

/-- The row `ℓ_∞` norm `max_j |A i j|` of row `i` of a real square matrix `A`, guarded to `0` on
empty index types. -/
def rowInfNorm (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  if h : 0 < (Finset.univ : Finset ι).card then
    Finset.univ.sup' (Finset.card_pos.mp h) (fun j ↦ |A i j|)
  else 0

/-- Definitional unfolding of `Matrix.rowInfNorm`. -/
theorem rowInfNorm_def (A : Matrix ι ι ℝ) (i : ι) :
    A.rowInfNorm i =
      if h : 0 < (Finset.univ : Finset ι).card then
        Finset.univ.sup' (Finset.card_pos.mp h) (fun j ↦ |A i j|)
      else 0 := rfl

/-- On a nonempty finite index type, `Matrix.rowInfNorm` equals `Finset.univ.sup'`. -/
theorem rowInfNorm_eq_sup' [Nonempty ι] (A : Matrix ι ι ℝ) (i : ι) :
    A.rowInfNorm i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |A i j|) := by
  simp [rowInfNorm_def, Finset.card_univ, Fintype.card_pos]

/-- Every entry absolute value `|A i j|` is at most `A.rowInfNorm i`. -/
theorem abs_apply_le_rowInfNorm (A : Matrix ι ι ℝ) (i j : ι) : |A i j| ≤ A.rowInfNorm i := by
  have hne : Nonempty ι := ⟨j⟩; rw [rowInfNorm_eq_sup']
  exact Finset.le_sup' (fun k ↦ |A i k|) (Finset.mem_univ j)

/-- `Matrix.rowInfNorm` is always nonnegative. -/
theorem rowInfNorm_nonneg (A : Matrix ι ι ℝ) (i : ι) : 0 ≤ A.rowInfNorm i :=
  (abs_nonneg (A i i)).trans (abs_apply_le_rowInfNorm A i i)

/-- Upper-bound characterization of `Matrix.rowInfNorm` on a nonempty finite index type. -/
@[grind =]
theorem rowInfNorm_le_iff [Nonempty ι] {A : Matrix ι ι ℝ} {i : ι} {c : ℝ} :
    A.rowInfNorm i ≤ c ↔ ∀ j, |A i j| ≤ c := by
  rw [rowInfNorm_eq_sup', Finset.sup'_le_iff]; simp

/-- Some column index attains `A.rowInfNorm i`. -/
theorem exists_abs_apply_eq_rowInfNorm (A : Matrix ι ι ℝ) (i : ι) :
    ∃ j : ι, |A i j| = A.rowInfNorm i := by
  have hne : Nonempty ι := ⟨i⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ |A i k|)
  exact ⟨j, by rw [rowInfNorm_eq_sup', hj]⟩

/-- The row `ℓ_∞` norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem rowInfNorm_zero (i : ι) : (0 : Matrix ι ι ℝ).rowInfNorm i = 0 := by
  have hne : Nonempty ι := ⟨i⟩
  exact le_antisymm (rowInfNorm_le_iff.mpr fun j ↦ by simp) (rowInfNorm_nonneg _ i)

/-- The row `ℓ_∞` norm of a diagonal matrix `diagonal d` at row `i` is `|d i|`. -/
@[simp, grind =]
theorem rowInfNorm_diagonal [DecidableEq ι] (d : ι → ℝ) (i : ι) :
    (diagonal d).rowInfNorm i = |d i| := by
  have hne : Nonempty ι := ⟨i⟩
  refine le_antisymm (rowInfNorm_le_iff.mpr fun j ↦ ?_) ?_
  · by_cases hij : i = j <;> simp [hij]
  · simpa using abs_apply_le_rowInfNorm (diagonal d) i i

/-- The row `ℓ_∞` norm of the identity matrix is `1`. -/
@[simp, grind =]
theorem rowInfNorm_one [DecidableEq ι] (i : ι) : (1 : Matrix ι ι ℝ).rowInfNorm i = 1 := by
  rw [← diagonal_one, rowInfNorm_diagonal]; simp

/-- Every row `ℓ_∞` norm of a positive-definite matrix is strictly positive. -/
theorem rowInfNorm_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) (i : ι) :
    0 < A.rowInfNorm i :=
  lt_of_lt_of_le (lt_of_lt_of_le hA.diag_pos (le_abs_self (A i i)))
    (abs_apply_le_rowInfNorm A i i)

/-- Simultaneous permutation equivariance of `Matrix.rowInfNorm`. -/
theorem rowInfNorm_submatrix_perm (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (i : ι) :
    (A.submatrix σ σ).rowInfNorm i = A.rowInfNorm (σ i) := by
  have hne : Nonempty ι := ⟨i⟩
  refine le_antisymm (rowInfNorm_le_iff.mpr fun j ↦ abs_apply_le_rowInfNorm A (σ i) (σ j))
    (rowInfNorm_le_iff.mpr fun j ↦ ?_)
  simpa using abs_apply_le_rowInfNorm (A.submatrix σ σ) i (σ.symm j)

/-- The symmetric Ruiz diagonal scaling weight `(Real.sqrt (A.rowInfNorm i))⁻¹`, guarded to `1`
when `A.rowInfNorm i ≤ 0`. -/
noncomputable def ruizScaleVec (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  if 0 < A.rowInfNorm i then (Real.sqrt (A.rowInfNorm i))⁻¹ else 1

/-- Definitional unfolding of `Matrix.ruizScaleVec`. -/
theorem ruizScaleVec_def (A : Matrix ι ι ℝ) (i : ι) :
    A.ruizScaleVec i = if 0 < A.rowInfNorm i then (Real.sqrt (A.rowInfNorm i))⁻¹ else 1 := rfl

/-- Every symmetric Ruiz scaling weight is strictly positive. -/
theorem ruizScaleVec_pos (A : Matrix ι ι ℝ) (i : ι) : 0 < A.ruizScaleVec i := by
  rw [ruizScaleVec_def]; split_ifs with h
  · exact inv_pos.mpr (Real.sqrt_pos.mpr h)
  · exact one_pos

/-- Every symmetric Ruiz scaling weight is nonzero. -/
theorem ruizScaleVec_ne_zero (A : Matrix ι ι ℝ) (i : ι) : A.ruizScaleVec i ≠ 0 :=
  (A.ruizScaleVec_pos i).ne'

/-- When `0 < A.rowInfNorm i`, `(A.ruizScaleVec i) ^ 2 * A.rowInfNorm i = 1`. -/
theorem ruizScaleVec_sq_mul_rowInfNorm {A : Matrix ι ι ℝ} {i : ι} (h : 0 < A.rowInfNorm i) :
    A.ruizScaleVec i ^ 2 * A.rowInfNorm i = 1 := by
  rw [ruizScaleVec_def]; simp [h, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- When `A.rowInfNorm i = 1`, `A.ruizScaleVec i = 1`. -/
theorem ruizScaleVec_eq_one_of_rowInfNorm_eq_one {A : Matrix ι ι ℝ} {i : ι}
    (h : A.rowInfNorm i = 1) : A.ruizScaleVec i = 1 := by simp [ruizScaleVec_def, h]

/-- When `A.rowInfNorm i = 0`, `A.ruizScaleVec i = 1`. -/
theorem ruizScaleVec_eq_one_of_rowInfNorm_eq_zero {A : Matrix ι ι ℝ} {i : ι}
    (h : A.rowInfNorm i = 0) : A.ruizScaleVec i = 1 := by simp [ruizScaleVec_def, h]

/-- The Ruiz scaling weights of the zero matrix equal `1`. -/
@[simp, grind =] theorem ruizScaleVec_zero (i : ι) : (0 : Matrix ι ι ℝ).ruizScaleVec i = 1 :=
  ruizScaleVec_eq_one_of_rowInfNorm_eq_zero (rowInfNorm_zero i)

/-- The Ruiz scaling weights of the identity matrix equal `1`. -/
@[simp, grind =] theorem ruizScaleVec_one [DecidableEq ι] (i : ι) :
    (1 : Matrix ι ι ℝ).ruizScaleVec i = 1 :=
  ruizScaleVec_eq_one_of_rowInfNorm_eq_one (rowInfNorm_one i)

/-- Simultaneous permutation equivariance of `Matrix.ruizScaleVec`. -/
theorem ruizScaleVec_submatrix_perm (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (i : ι) :
    (A.submatrix σ σ).ruizScaleVec i = A.ruizScaleVec (σ i) := by
  simp only [ruizScaleVec_def, rowInfNorm_submatrix_perm]

end RowInfNorm

section RuizStepAndSeq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_diagonal_of_ne_zero (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    IsUnit (diagonal d) := by
  refine isUnit_iff_exists_inv.mpr ⟨diagonal (fun i ↦ (d i)⁻¹), ?_⟩
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; exact mul_inv_cancel₀ (hd i)

private lemma diagonal_inv_inv_of_ne_zero (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    (diagonal (fun i ↦ (d i)⁻¹))⁻¹ = diagonal d := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; exact inv_mul_cancel₀ (hd i)

/-- One step of symmetric Ruiz equilibration:
`symmRuizStep A = diagonal (ruizScaleVec A) * A * diagonal (ruizScaleVec A)`. -/
noncomputable def symmRuizStep (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal A.ruizScaleVec * A * diagonal A.ruizScaleVec

/-- Definitional unfolding of `Matrix.symmRuizStep`. -/
theorem symmRuizStep_def (A : Matrix ι ι ℝ) :
    A.symmRuizStep = diagonal A.ruizScaleVec * A * diagonal A.ruizScaleVec := rfl

/-- Entrywise formula for `Matrix.symmRuizStep`. -/
@[simp, grind =] theorem symmRuizStep_apply (A : Matrix ι ι ℝ) (i j : ι) :
    A.symmRuizStep i j = A.ruizScaleVec i * A i j * A.ruizScaleVec j := by
  simp [symmRuizStep_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- One step of symmetric Ruiz equilibration fixes the zero matrix. -/
@[simp, grind =] theorem symmRuizStep_zero : (0 : Matrix ι ι ℝ).symmRuizStep = 0 := by
  ext i j; simp

/-- One step of symmetric Ruiz equilibration fixes the identity matrix. -/
@[simp, grind =] theorem symmRuizStep_one : (1 : Matrix ι ι ℝ).symmRuizStep = 1 := by
  ext i j; simp [Matrix.one_apply]

/-- Symmetric Ruiz equilibration preserves matrix symmetry. -/
theorem isSymm_symmRuizStep {A : Matrix ι ι ℝ} (hA : A.IsSymm) : A.symmRuizStep.IsSymm := by
  have hL := diagonal_inv_inv_of_ne_zero A.ruizScaleVec A.ruizScaleVec_ne_zero
  have hsym := isSymm_symmPrecond hA (diagonal (fun i ↦ (A.ruizScaleVec i)⁻¹))
  rwa [hL, diagonal_transpose] at hsym

/-- Symmetric Ruiz equilibration preserves positive definiteness. -/
theorem posDef_symmRuizStep {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.symmRuizStep.PosDef := by
  let L : Matrix ι ι ℝ := diagonal (fun i ↦ (A.ruizScaleVec i)⁻¹)
  have hL_unit : IsUnit L :=
    isUnit_diagonal_of_ne_zero _ (fun i ↦ inv_ne_zero (A.ruizScaleVec_ne_zero i))
  have hL_inv : L⁻¹ = diagonal A.ruizScaleVec :=
    diagonal_inv_inv_of_ne_zero A.ruizScaleVec A.ruizScaleVec_ne_zero
  simpa only [symmRuizStep_def, hL_inv, conjTranspose_eq_transpose_of_trivial,
    diagonal_transpose] using posDef_symmPrecond hA hL_unit

/-- Symmetric Ruiz equilibration preserves nonsingularity (`IsUnit`). -/
theorem isUnit_symmRuizStep {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit A.symmRuizStep :=
  (isUnit_diagonal_of_ne_zero _ A.ruizScaleVec_ne_zero).mul hA |>.mul
    (isUnit_diagonal_of_ne_zero _ A.ruizScaleVec_ne_zero)

/-- A matrix whose every row `ℓ_∞` norm equals `1` is a fixed point of `Matrix.symmRuizStep`. -/
theorem symmRuizStep_eq_self_of_rowInfNorm_eq_one {A : Matrix ι ι ℝ}
    (h : ∀ i, A.rowInfNorm i = 1) : A.symmRuizStep = A := by
  ext i j; simp [symmRuizStep_apply, ruizScaleVec_eq_one_of_rowInfNorm_eq_one (h i),
    ruizScaleVec_eq_one_of_rowInfNorm_eq_one (h j)]

/-- Simultaneous permutation equivariance of `Matrix.symmRuizStep`. -/
theorem symmRuizStep_submatrix_perm (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    (A.submatrix σ σ).symmRuizStep = A.symmRuizStep.submatrix σ σ := by
  ext i j; simp [symmRuizStep_apply, ruizScaleVec_submatrix_perm]

/-- **One-step symmetric entrywise equilibration**: if `A` is symmetric, then every entry of
`A.symmRuizStep` has absolute value at most `1`. -/
theorem abs_symmRuizStep_le_one {A : Matrix ι ι ℝ} (hA : A.IsSymm) (i j : ι) :
    |A.symmRuizStep i j| ≤ 1 := by
  rw [symmRuizStep_apply, abs_mul, abs_mul, abs_of_pos (A.ruizScaleVec_pos i),
    abs_of_pos (A.ruizScaleVec_pos j)]
  by_cases h0 : A i j = 0
  · simp [h0]
  · have hpos : 0 < |A i j| := abs_pos.mpr h0
    have hri : 0 < A.rowInfNorm i := hpos.trans_le (abs_apply_le_rowInfNorm A i j)
    have hji : |A i j| = |A j i| := congrArg abs (hA.apply i j).symm
    have hrj : 0 < A.rowInfNorm j := hpos.trans_le (hji ▸ abs_apply_le_rowInfNorm A j i)
    refine le_of_sq_le_sq ?_ zero_le_one
    have hsq1 : A.ruizScaleVec i ^ 2 * |A i j| ≤ 1 :=
      (mul_le_mul_of_nonneg_left (abs_apply_le_rowInfNorm A i j) (sq_nonneg _)).trans_eq
        (ruizScaleVec_sq_mul_rowInfNorm hri)
    have hsq2 : A.ruizScaleVec j ^ 2 * |A j i| ≤ 1 :=
      (mul_le_mul_of_nonneg_left (abs_apply_le_rowInfNorm A j i) (sq_nonneg _)).trans_eq
        (ruizScaleVec_sq_mul_rowInfNorm hrj)
    calc (A.ruizScaleVec i * |A i j| * A.ruizScaleVec j) ^ 2
        = (A.ruizScaleVec i ^ 2 * |A i j|) * (A.ruizScaleVec j ^ 2 * |A j i|) := by
          rw [← hji]; ring
      _ ≤ 1 * 1 := mul_le_mul hsq1 hsq2
          (mul_nonneg (sq_nonneg _) (abs_nonneg _)) zero_le_one
      _ = 1 ^ 2 := by norm_num

/-- Every row `ℓ_∞` norm of `A.symmRuizStep` is at most `1` whenever `A` is symmetric. -/
theorem rowInfNorm_symmRuizStep_le_one {A : Matrix ι ι ℝ} (hA : A.IsSymm) (i : ι) :
    A.symmRuizStep.rowInfNorm i ≤ 1 := by
  have hne : Nonempty ι := ⟨i⟩; exact rowInfNorm_le_iff.mpr fun j ↦ abs_symmRuizStep_le_one hA i j

/-- For any symmetric matrix `A`, `A.symmRuizStep.trace ≤ Fintype.card ι`. -/
theorem trace_symmRuizStep_le_card {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.symmRuizStep.trace ≤ (Fintype.card ι : ℝ) := by
  calc A.symmRuizStep.trace = ∑ i : ι, A.symmRuizStep i i := rfl
    _ ≤ ∑ _i : ι, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (abs_symmRuizStep_le_one hA i i)
    _ = (Fintype.card ι : ℝ) := by simp

private lemma isSymm_inner_toLp (A : Matrix ι ι ℝ) (c : ι → ℝ) :
    inner ℝ (WithLp.toLp 2 c) (A.toEuclideanLin (WithLp.toLp 2 c)) = dotProduct c (A *ᵥ c) := by
  change inner ℝ (WithLp.toLp 2 c) (WithLp.toLp 2 (A *ᵥ c)) = _
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

omit [DecidableEq ι] in
private lemma isSymm_norm_sq_toLp (c : ι → ℝ) :
    ‖WithLp.toLp 2 c‖ ^ 2 = dotProduct c c := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]

private lemma IsSymm.eigenvalues₀_mem_Icc {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (k : Fin (Fintype.card ι)) :
    (isHermitian_iff_isSymm.mpr hA).eigenvalues₀ k ∈ Set.Icc hA.minEigenvalue hA.maxEigenvalue := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let i := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) k
  have hv : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have hn := hH.eigenvectorBasis.norm_eq_one i
    rw [show hH.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 (by simpa using h0),
      norm_zero] at hn
    exact zero_ne_one hn
  have heig : A *ᵥ (hH.eigenvectorBasis i).ofLp =
      hH.eigenvalues₀ k • (hH.eigenvectorBasis i).ofLp := by
    simpa [IsHermitian.eigenvalues, i] using hH.mulVec_eigenvectorBasis i
  exact hA.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig

private lemma IsSymm.maxEigenvalue_eq_eigenvalues₀_zero [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    hA.maxEigenvalue = (isHermitian_iff_isSymm.mpr hA).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let hH := isHermitian_iff_isSymm.mpr hA
  refine le_antisymm (hA.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_)
    (hA.eigenvalues₀_mem_Icc _).2
  have h := hH.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (WithLp.toLp 2 c)
  rwa [isSymm_inner_toLp, isSymm_norm_sq_toLp] at h

/-- For any positive-definite matrix `A`, `λ_max(A.symmRuizStep) ≤ Fintype.card ι`. -/
theorem maxEigenvalue_symmRuizStep_le_card {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (posDef_symmRuizStep hA).isHermitian.isSymm.maxEigenvalue ≤ (Fintype.card ι : ℝ) := by
  have hS := posDef_symmRuizStep hA
  by_cases hne : Nonempty ι
  · rw [hS.isHermitian.isSymm.maxEigenvalue_eq_eigenvalues₀_zero]
    exact hS.posSemidef.eigenvalues₀_zero_le_trace.trans
      (trace_symmRuizStep_le_card hA.isHermitian.isSymm)
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; exact Nat.cast_nonneg _

/-- The symmetric Ruiz iteration sequence starting from `A`. -/
noncomputable def symmRuizSeq (A : Matrix ι ι ℝ) : ℕ → Matrix ι ι ℝ
  | 0 => A
  | k + 1 => (symmRuizSeq A k).symmRuizStep

/-- The accumulated positive diagonal scaling vector for `k` symmetric Ruiz steps. -/
noncomputable def symmRuizDiag (A : Matrix ι ι ℝ) : ℕ → ι → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => fun i ↦ (symmRuizSeq A k).ruizScaleVec i * symmRuizDiag A k i

/-- Step-zero unfolding of `Matrix.symmRuizSeq`. -/
@[simp, grind =] theorem symmRuizSeq_zero (A : Matrix ι ι ℝ) : A.symmRuizSeq 0 = A := rfl

/-- Step-successor unfolding of `Matrix.symmRuizSeq`. -/
@[simp, grind =] theorem symmRuizSeq_succ (A : Matrix ι ι ℝ) (k : ℕ) :
    A.symmRuizSeq (k + 1) = (A.symmRuizSeq k).symmRuizStep := rfl

/-- Step-zero unfolding of `Matrix.symmRuizDiag`. -/
@[simp, grind =] theorem symmRuizDiag_zero (A : Matrix ι ι ℝ) : A.symmRuizDiag 0 = fun _ ↦ 1 := rfl

/-- Step-successor unfolding of `Matrix.symmRuizDiag`. -/
@[simp, grind =] theorem symmRuizDiag_succ (A : Matrix ι ι ℝ) (k : ℕ) :
    A.symmRuizDiag (k + 1) = fun i ↦ (A.symmRuizSeq k).ruizScaleVec i * A.symmRuizDiag k i := rfl

/-- Every entry of `A.symmRuizDiag k` is strictly positive. -/
theorem symmRuizDiag_pos (A : Matrix ι ι ℝ) (k : ℕ) (i : ι) : 0 < A.symmRuizDiag k i := by
  induction k with
  | zero => simp
  | succ k ih => exact mul_pos ((A.symmRuizSeq k).ruizScaleVec_pos i) ih

/-- Every entry of `A.symmRuizDiag k` is nonzero. -/
theorem symmRuizDiag_ne_zero (A : Matrix ι ι ℝ) (k : ℕ) (i : ι) : A.symmRuizDiag k i ≠ 0 :=
  (A.symmRuizDiag_pos k i).ne'

/-- Exact accumulated congruence representation:
`A.symmRuizSeq k = diagonal (A.symmRuizDiag k) * A * diagonal (A.symmRuizDiag k)`. -/
theorem symmRuizSeq_eq_diagonal_mul (A : Matrix ι ι ℝ) (k : ℕ) :
    A.symmRuizSeq k = diagonal (A.symmRuizDiag k) * A * diagonal (A.symmRuizDiag k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let s := (A.symmRuizSeq k).ruizScaleVec
    let d := A.symmRuizDiag k
    have hL : diagonal s * diagonal d = diagonal (A.symmRuizDiag (k + 1)) := by
      rw [diagonal_mul_diagonal]; rfl
    have hR : diagonal d * diagonal s = diagonal (A.symmRuizDiag (k + 1)) := by
      rw [diagonal_mul_diagonal, symmRuizDiag_succ]; congr 1; ext i; exact mul_comm _ _
    calc A.symmRuizSeq (k + 1) = diagonal s * A.symmRuizSeq k * diagonal s := rfl
      _ = diagonal s * (diagonal d * A * diagonal d) * diagonal s := by conv_lhs => rw [ih]
      _ = (diagonal s * diagonal d) * (A * (diagonal d * diagonal s)) := by
          simp only [Matrix.mul_assoc]
      _ = diagonal (A.symmRuizDiag (k + 1)) * (A * diagonal (A.symmRuizDiag (k + 1))) := by
          rw [hL, hR]
      _ = diagonal (A.symmRuizDiag (k + 1)) * A * diagonal (A.symmRuizDiag (k + 1)) := by
          rw [Matrix.mul_assoc]

/-- Semigroup property: `A.symmRuizSeq (k + m) = (A.symmRuizSeq k).symmRuizSeq m`. -/
theorem symmRuizSeq_add (A : Matrix ι ι ℝ) (k m : ℕ) :
    A.symmRuizSeq (k + m) = (A.symmRuizSeq k).symmRuizSeq m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, symmRuizSeq_succ, symmRuizSeq_succ, ih]

/-- Symmetric Ruiz iteration preserves matrix symmetry at every step. -/
theorem isSymm_symmRuizSeq {A : Matrix ι ι ℝ} (hA : A.IsSymm) (k : ℕ) :
    (A.symmRuizSeq k).IsSymm := by
  induction k with | zero => exact hA | succ k ih => exact isSymm_symmRuizStep ih

/-- Symmetric Ruiz iteration preserves positive definiteness at every step. -/
theorem posDef_symmRuizSeq {A : Matrix ι ι ℝ} (hA : A.PosDef) (k : ℕ) :
    (A.symmRuizSeq k).PosDef := by
  induction k with | zero => exact hA | succ k ih => exact posDef_symmRuizStep ih

/-- Symmetric Ruiz iteration preserves invertibility (`IsUnit`) at every step. -/
theorem isUnit_symmRuizSeq {A : Matrix ι ι ℝ} (hA : IsUnit A) (k : ℕ) :
    IsUnit (A.symmRuizSeq k) := by
  induction k with | zero => exact hA | succ k ih => exact isUnit_symmRuizStep ih

/-- **Exact preconditioned linear system equivalence** for symmetric Ruiz scaling (rescaled
unknown `y` satisfying `x = diagonal (A.symmRuizDiag k) *ᵥ y`). -/
theorem symmRuizSeq_mulVec_eq_iff (A : Matrix ι ι ℝ) (k : ℕ) (b y : ι → ℝ) :
    A.symmRuizSeq k *ᵥ y = diagonal (A.symmRuizDiag k) *ᵥ b ↔
      A *ᵥ (diagonal (A.symmRuizDiag k) *ᵥ y) = b := by
  rw [symmRuizSeq_eq_diagonal_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.mpr
    (isUnit_diagonal_of_ne_zero _ (A.symmRuizDiag_ne_zero k))).eq_iff

/-- **Exact preconditioned linear system equivalence** in original coordinates `x` via
`Preconditioning.symmPrecond_transpose_mulVec_eq_iff`. -/
theorem symmRuizSeq_mulVec_inv_eq_iff (A : Matrix ι ι ℝ) (k : ℕ) (b x : ι → ℝ) :
    A.symmRuizSeq k *ᵥ (diagonal (fun i ↦ (A.symmRuizDiag k i)⁻¹) *ᵥ x) =
        diagonal (A.symmRuizDiag k) *ᵥ b ↔ A *ᵥ x = b := by
  let L : Matrix ι ι ℝ := diagonal (fun i ↦ (A.symmRuizDiag k i)⁻¹)
  have hL_unit : IsUnit L :=
    isUnit_diagonal_of_ne_zero _ (fun i ↦ inv_ne_zero (A.symmRuizDiag_ne_zero k i))
  have hL_inv : L⁻¹ = diagonal (A.symmRuizDiag k) :=
    diagonal_inv_inv_of_ne_zero (A.symmRuizDiag k) (A.symmRuizDiag_ne_zero k)
  have h := symmPrecond_transpose_mulVec_eq_iff (A := A) hL_unit b x
  rwa [hL_inv, diagonal_transpose, diagonal_transpose, ← symmRuizSeq_eq_diagonal_mul] at h

/-- If every row `ℓ_∞` norm of `A` equals `1`, then `A.symmRuizSeq k = A` for every `k`. -/
theorem symmRuizSeq_eq_self_of_rowInfNorm_eq_one {A : Matrix ι ι ℝ}
    (h : ∀ i, A.rowInfNorm i = 1) (k : ℕ) : A.symmRuizSeq k = A := by
  induction k with
  | zero => rfl
  | succ k ih => rw [symmRuizSeq_succ, ih, symmRuizStep_eq_self_of_rowInfNorm_eq_one h]

/-- For symmetric `A` and any `k : ℕ`, `|A.symmRuizSeq (k + 1) i j| ≤ 1`. -/
theorem abs_symmRuizSeq_le_one {A : Matrix ι ι ℝ} (hA : A.IsSymm) (k : ℕ) (i j : ι) :
    |A.symmRuizSeq (k + 1) i j| ≤ 1 := abs_symmRuizStep_le_one (isSymm_symmRuizSeq hA k) i j

/-- For symmetric `A` and any `k : ℕ`, `(A.symmRuizSeq (k + 1)).rowInfNorm i ≤ 1`. -/
theorem rowInfNorm_symmRuizSeq_le_one {A : Matrix ι ι ℝ} (hA : A.IsSymm) (k : ℕ) (i : ι) :
    (A.symmRuizSeq (k + 1)).rowInfNorm i ≤ 1 :=
  rowInfNorm_symmRuizStep_le_one (isSymm_symmRuizSeq hA k) i

/-- Simultaneous permutation equivariance of `Matrix.symmRuizSeq`. -/
theorem symmRuizSeq_submatrix_perm (A : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (k : ℕ) :
    (A.submatrix σ σ).symmRuizSeq k = (A.symmRuizSeq k).submatrix σ σ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [symmRuizSeq_succ, ih, symmRuizStep_submatrix_perm, symmRuizSeq_succ]

end RuizStepAndSeq

end SymmRuiz

/-! ### 2. Diagonal Equilibration and Van der Sluis's Optimal Conditioning Theorem -/

section DiagonalEquilibration

section DiagEquilibrateVec

/-- The diagonal equilibration scaling weight `(Real.sqrt (A i i))⁻¹`, guarded to `1` when
`A i i ≤ 0`. -/
noncomputable def diagEquilibrateVec {ι : Type*} (A : Matrix ι ι ℝ) (i : ι) : ℝ :=
  if 0 < A i i then (Real.sqrt (A i i))⁻¹ else 1

/-- Definitional unfolding of `Matrix.diagEquilibrateVec`. -/
theorem diagEquilibrateVec_def {ι : Type*} (A : Matrix ι ι ℝ) (i : ι) :
    A.diagEquilibrateVec i = if 0 < A i i then (Real.sqrt (A i i))⁻¹ else 1 := rfl

/-- Every diagonal equilibration weight is strictly positive. -/
theorem diagEquilibrateVec_pos {ι : Type*} (A : Matrix ι ι ℝ) (i : ι) :
    0 < A.diagEquilibrateVec i := by
  rw [diagEquilibrateVec_def]; split_ifs with h
  · exact inv_pos.mpr (Real.sqrt_pos.mpr h)
  · exact one_pos

/-- Every diagonal equilibration weight is nonzero. -/
theorem diagEquilibrateVec_ne_zero {ι : Type*} (A : Matrix ι ι ℝ) (i : ι) :
    A.diagEquilibrateVec i ≠ 0 := (A.diagEquilibrateVec_pos i).ne'

end DiagEquilibrateVec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma posDef_spectralCond_congr {M N : Matrix ι ι ℝ} (h : M = N)
    (hM : M.PosDef) (hN : N.PosDef) : hM.spectralCond = hN.spectralCond := by subst h; rfl

private lemma posSemidef_eigenvalues₀_congr {M N : Matrix ι ι ℝ} (h : M = N)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (k : Fin (Fintype.card ι)) :
    hM.isHermitian.eigenvalues₀ k = hN.isHermitian.eigenvalues₀ k := by subst h; rfl

/-- Arbitrary invertible diagonal congruence preserves positive definiteness. -/
theorem PosDef.congruenceDiagonal {A : Matrix ι ι ℝ} (hA : A.PosDef) (e : ι → ℝ)
    (he : ∀ i, e i ≠ 0) : (diagonal e * A * diagonal e).PosDef := by
  have hinj : Function.Injective (diagonal e).mulVec :=
    mulVec_injective_iff_isUnit.mpr (isUnit_diagonal_of_ne_zero e he)
  simpa only [conjTranspose_eq_transpose_of_trivial, diagonal_transpose] using
    hA.conjTranspose_mul_mul_same hinj

private lemma mulVec_eq_inv_smul_of_mul_eq_one {M N : Matrix ι ι ℝ} (hMN : N * M = 1)
    {μ : ℝ} (hμ : μ ≠ 0) {v : ι → ℝ} (hv : M *ᵥ v = μ • v) : N *ᵥ v = μ⁻¹ • v := by
  have h1 := congrArg (N *ᵥ ·) hv
  rw [mulVec_mulVec, hMN, one_mulVec, mulVec_smul] at h1
  simpa [smul_smul, inv_mul_cancel₀ hμ] using congrArg (μ⁻¹ • ·) h1.symm

private lemma posDef_maxEigenvalue_inv [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.inv.isHermitian.isSymm.maxEigenvalue = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hmax_inv_pos : 0 < hA.inv.isHermitian.isSymm.maxEigenvalue := hA.inv.maxEigenvalue_pos
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw1, heig⟩ := hA.inv.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    have hge := (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (fun h0 ↦ by simp [h0] at hw1) (mulVec_eq_inv_smul_of_mul_eq_one
        (mul_nonsing_inv A hdet) hmax_inv_pos.ne' heig)).1
    exact (le_inv_comm₀ hmin_pos hmax_inv_pos).mp hge
  · obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    exact (hA.inv.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (fun h0 ↦ by simp [h0] at hv1) (mulVec_eq_inv_smul_of_mul_eq_one
        (nonsing_inv_mul A hdet) hmin_pos.ne' heig)).2

/-- Equivalence between `PosDef.spectralCond` and `Matrix.l2CondNumber` for any real
positive-definite matrix. -/
theorem PosDef.spectralCond_eq_l2CondNumber {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.spectralCond = A.l2CondNumber := by
  by_cases hne : Nonempty ι
  · have hmax : hA.isHermitian.isSymm.maxEigenvalue = ‖A‖ := by
      rw [hA.isHermitian.isSymm.maxEigenvalue_eq_eigenvalues₀_zero,
        hA.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
    have hmax_inv : hA.inv.isHermitian.isSymm.maxEigenvalue = ‖A⁻¹‖ := by
      rw [hA.inv.isHermitian.isSymm.maxEigenvalue_eq_eigenvalues₀_zero,
        hA.inv.posSemidef.l2_opNorm_eq_eigenvalues₀_zero]
    rw [PosDef.spectralCond_def, div_eq_mul_inv, hmax, ← posDef_maxEigenvalue_inv hA,
      hmax_inv, l2CondNumber_def]
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    have hA0 : A = 0 := Subsingleton.elim A 0; subst hA0
    rw [PosDef.spectralCond_def, IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty,
      div_zero, l2CondNumber_zero]

/-- Symmetric diagonal equilibration (Jacobi two-sided diagonal scaling) of `A`. -/
noncomputable def diagEquilibrate (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal A.diagEquilibrateVec * A * diagonal A.diagEquilibrateVec

/-- Definitional unfolding of `Matrix.diagEquilibrate`. -/
theorem diagEquilibrate_def (A : Matrix ι ι ℝ) :
    A.diagEquilibrate = diagonal A.diagEquilibrateVec * A * diagonal A.diagEquilibrateVec := rfl

/-- Entrywise formula for `Matrix.diagEquilibrate`. -/
@[simp, grind =] theorem diagEquilibrate_apply (A : Matrix ι ι ℝ) (i j : ι) :
    A.diagEquilibrate i j = A.diagEquilibrateVec i * A i j * A.diagEquilibrateVec j := by
  simp [diagEquilibrate_def, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Diagonal equilibration preserves matrix symmetry. -/
theorem isSymm_diagEquilibrate {A : Matrix ι ι ℝ} (hA : A.IsSymm) : A.diagEquilibrate.IsSymm := by
  rw [IsSymm, diagEquilibrate_def, transpose_mul, transpose_mul, diagonal_transpose, hA.eq,
    Matrix.mul_assoc]

/-- Diagonal equilibration preserves positive definiteness. -/
theorem PosDef.diagEquilibrate {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.diagEquilibrate.PosDef :=
  hA.congruenceDiagonal A.diagEquilibrateVec A.diagEquilibrateVec_ne_zero

/-- Diagonal equilibration preserves nonsingularity (`IsUnit`). -/
theorem isUnit_diagEquilibrate {A : Matrix ι ι ℝ} (hA : IsUnit A) : IsUnit A.diagEquilibrate :=
  (isUnit_diagonal_of_ne_zero _ A.diagEquilibrateVec_ne_zero).mul hA |>.mul
    (isUnit_diagonal_of_ne_zero _ A.diagEquilibrateVec_ne_zero)

/-- A matrix whose diagonal entries all equal `1` is fixed by `Matrix.diagEquilibrate`. -/
theorem diagEquilibrate_eq_self {A : Matrix ι ι ℝ} (h : ∀ i, A i i = 1) :
    A.diagEquilibrate = A := by
  ext i j; simp [diagEquilibrate_apply, diagEquilibrateVec_def, h i, h j]

/-- Diagonal equilibration of a positive-definite matrix has unit diagonal entries. -/
theorem diagEquilibrate_diag {A : Matrix ι ι ℝ} (hA : A.PosDef) (i : ι) :
    A.diagEquilibrate i i = 1 := by
  have hii : 0 < A i i := hA.diag_pos
  rw [diagEquilibrate_apply, diagEquilibrateVec_def]
  simp only [hii, ↓reduceIte]
  exact inv_sqrt_mul_self_mul_inv_sqrt hii

/-- By Cauchy–Schwarz for positive-definite matrices, `|A.diagEquilibrate i j| ≤ 1`. -/
theorem abs_diagEquilibrate_le_one {A : Matrix ι ι ℝ} (hA : A.PosDef) (i j : ι) :
    |A.diagEquilibrate i j| ≤ 1 := by
  have hcs := hA.diagEquilibrate.star_dotProduct_mulVec_mul_le (Pi.single i (1 : ℝ))
    (Pi.single j (1 : ℝ))
  simp only [star_trivial, dotProduct, mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    diagEquilibrate_diag hA] at hcs
  refine le_of_sq_le_sq ?_ zero_le_one; rwa [sq_abs, pow_two, one_pow]

/-- Every row `ℓ_∞` norm of `A.diagEquilibrate` equals `1` whenever `A.PosDef`. -/
theorem rowInfNorm_diagEquilibrate_eq_one {A : Matrix ι ι ℝ} (hA : A.PosDef) (i : ι) :
    A.diagEquilibrate.rowInfNorm i = 1 := by
  have hne : Nonempty ι := ⟨i⟩
  refine le_antisymm (rowInfNorm_le_iff.mpr fun j ↦ abs_diagEquilibrate_le_one hA i j) ?_
  have h := abs_apply_le_rowInfNorm A.diagEquilibrate i i
  rwa [diagEquilibrate_diag hA i, abs_one] at h

/-- For positive-definite `A`, `A.diagEquilibrate` is a fixed point of symmetric Ruiz scaling. -/
theorem symmRuizStep_diagEquilibrate {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.diagEquilibrate.symmRuizStep = A.diagEquilibrate :=
  symmRuizStep_eq_self_of_rowInfNorm_eq_one (rowInfNorm_diagEquilibrate_eq_one hA)

/-- For positive-definite `A`, `A.diagEquilibrate.symmRuizSeq k = A.diagEquilibrate` for all `k`. -/
theorem symmRuizSeq_diagEquilibrate {A : Matrix ι ι ℝ} (hA : A.PosDef) (k : ℕ) :
    A.diagEquilibrate.symmRuizSeq k = A.diagEquilibrate :=
  symmRuizSeq_eq_self_of_rowInfNorm_eq_one (rowInfNorm_diagEquilibrate_eq_one hA) k

/-- The trace of `A.diagEquilibrate` equals `Fintype.card ι` whenever `A.PosDef`. -/
theorem trace_diagEquilibrate {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.diagEquilibrate.trace = (Fintype.card ι : ℝ) := by
  calc A.diagEquilibrate.trace = ∑ i : ι, A.diagEquilibrate i i := rfl
    _ = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ diagEquilibrate_diag hA i
    _ = (Fintype.card ι : ℝ) := by simp

/-- For positive-definite `A`, `λ_max(A.diagEquilibrate) ≤ Fintype.card ι`. -/
theorem maxEigenvalue_diagEquilibrate_le_card {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.diagEquilibrate.isHermitian.isSymm.maxEigenvalue ≤ (Fintype.card ι : ℝ) := by
  have hB := hA.diagEquilibrate
  by_cases hne : Nonempty ι
  · rw [hB.isHermitian.isSymm.maxEigenvalue_eq_eigenvalues₀_zero, ← trace_diagEquilibrate hA]
    exact hB.posSemidef.eigenvalues₀_zero_le_trace
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; exact Nat.cast_nonneg _

/-- Exact preconditioned linear-system equivalence for `Matrix.diagEquilibrate`. -/
theorem diagEquilibrate_mulVec_eq_iff (A : Matrix ι ι ℝ) (b y : ι → ℝ) :
    A.diagEquilibrate *ᵥ y = diagonal A.diagEquilibrateVec *ᵥ b ↔
      A *ᵥ (diagonal A.diagEquilibrateVec *ᵥ y) = b := by
  rw [diagEquilibrate_def, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.mpr
    (isUnit_diagonal_of_ne_zero _ A.diagEquilibrateVec_ne_zero)).eq_iff

private lemma IsSymm.minEigenvalue_eq_eigenvalues₀_last [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    hA.minEigenvalue =
      (isHermitian_iff_isSymm.mpr hA).eigenvalues₀
        ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  let hH := isHermitian_iff_isSymm.mpr hA
  refine le_antisymm (hA.eigenvalues₀_mem_Icc _).1
    (hA.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
  have h := hH.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (WithLp.toLp 2 c)
  rwa [isSymm_inner_toLp, isSymm_norm_sq_toLp] at h

/-- **Van der Sluis's optimal diagonal conditioning theorem**: for any positive-definite real
matrix `A` and any nonvanishing diagonal congruence `C = diagonal e * A * diagonal e`
(`∀ i, e i ≠ 0`), symmetric diagonal equilibration satisfies
`κ₂(A.diagEquilibrate) ≤ Fintype.card ι * κ₂(C)`. -/
theorem PosDef.spectralCond_diagEquilibrate_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (e : ι → ℝ) (he : ∀ i, e i ≠ 0) :
    hA.diagEquilibrate.spectralCond ≤
      (Fintype.card ι : ℝ) * (hA.congruenceDiagonal e he).spectralCond := by
  by_cases hne : Nonempty ι
  · let B := A.diagEquilibrate; let hB : B.PosDef := hA.diagEquilibrate
    let C := diagonal e * A * diagonal e; let hC : C.PosDef := hA.congruenceDiagonal e he
    let g : ι → ℝ := fun i ↦ A.diagEquilibrateVec i / e i
    have hB_eq : diagonal g * C * diagonal g = B := by
      have hge : diagonal g * diagonal e = diagonal A.diagEquilibrateVec := by
        rw [diagonal_mul_diagonal]; congr 1; ext i; exact div_mul_cancel₀ _ (he i)
      have heg : diagonal e * diagonal g = diagonal A.diagEquilibrateVec := by
        rw [diagonal_mul_diagonal]; congr 1; ext i; rw [mul_comm]; exact div_mul_cancel₀ _ (he i)
      calc diagonal g * C * diagonal g
          = (diagonal g * diagonal e) * (A * (diagonal e * diagonal g)) := by
            simp only [C, Matrix.mul_assoc]
        _ = diagonal A.diagEquilibrateVec * (A * diagonal A.diagEquilibrateVec) := by rw [hge, heg]
        _ = B := by rw [← Matrix.mul_assoc]; rfl
    have hC_diag_le_max : ∀ i : ι, C i i ≤ hC.isHermitian.isSymm.maxEigenvalue := fun i ↦ by
      have hray :=
        hC.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul (Pi.single i (1 : ℝ))
      simpa [dotProduct, mulVec, Pi.single_apply] using hray
    have hmaxC_pos := hC.maxEigenvalue_pos; have hminC_pos := hC.isSymm_minEigenvalue_pos
    let c : ℝ := (Real.sqrt hC.isHermitian.isSymm.maxEigenvalue)⁻¹
    have hc_nonneg : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hc_sq : c ^ 2 = (hC.isHermitian.isSymm.maxEigenvalue)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hmaxC_pos.le]
    have hg_sq : ∀ i : ι, (g i) ^ 2 = (C i i)⁻¹ := fun i ↦ by
      have hii : 0 < A i i := hA.diag_pos
      have hd_sq : A.diagEquilibrateVec i ^ 2 = (A i i)⁻¹ := by
        rw [diagEquilibrateVec_def]; simp [hii, inv_pow, Real.sq_sqrt hii.le]
      have hCii : C i i = e i * A i i * e i := by simp [C, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hCii, div_pow, hd_sq]; field_simp [he i, hii.ne']
    have hc_le_abs_g : ∀ i : ι, c ≤ |g i| := fun i ↦ by
      have hsq_le : c ^ 2 ≤ |g i| ^ 2 := by
        rw [hc_sq, sq_abs, hg_sq i]; exact inv_anti₀ hC.diag_pos (hC_diag_le_max i)
      nlinarith [abs_nonneg (g i), hc_nonneg]
    have hcong := hC.posSemidef.sq_mul_eigenvalues₀_last_le_diagonal_mul_mul_diagonal
      hc_nonneg hc_le_abs_g (hB_eq.symm ▸ hB.posSemidef)
    have hminB_ge : hC.isHermitian.isSymm.minEigenvalue / hC.isHermitian.isSymm.maxEigenvalue ≤
        hB.isHermitian.isSymm.minEigenvalue := by
      rw [hc_sq, ← div_eq_inv_mul] at hcong
      calc hC.isHermitian.isSymm.minEigenvalue / hC.isHermitian.isSymm.maxEigenvalue
          = hC.isHermitian.eigenvalues₀
              ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
              hC.isHermitian.isSymm.maxEigenvalue := by
            rw [hC.isHermitian.isSymm.minEigenvalue_eq_eigenvalues₀_last]
        _ ≤ (hB_eq.symm ▸ hB.posSemidef).isHermitian.eigenvalues₀
              ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := hcong
        _ = hB.isHermitian.eigenvalues₀
              ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
            posSemidef_eigenvalues₀_congr hB_eq (hB_eq.symm ▸ hB.posSemidef) hB.posSemidef _
        _ = hB.isHermitian.isSymm.minEigenvalue :=
            hB.isHermitian.isSymm.minEigenvalue_eq_eigenvalues₀_last.symm
    calc hB.spectralCond
        = hB.isHermitian.isSymm.maxEigenvalue / hB.isHermitian.isSymm.minEigenvalue :=
          PosDef.spectralCond_def hB
      _ ≤ (Fintype.card ι : ℝ) /
            (hC.isHermitian.isSymm.minEigenvalue / hC.isHermitian.isSymm.maxEigenvalue) :=
          div_le_div₀ (Nat.cast_nonneg _) (maxEigenvalue_diagEquilibrate_le_card hA)
            (div_pos hminC_pos hmaxC_pos) hminB_ge
      _ = (Fintype.card ι : ℝ) * hC.spectralCond := by
          rw [PosDef.spectralCond_def]; field_simp [hminC_pos.ne', hmaxC_pos.ne']
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    have hA0 : A = 0 := Subsingleton.elim A 0; subst hA0
    simp [PosDef.spectralCond_def, IsSymm.minEigenvalue_def, Set.range_eq_empty]

/-- Specialization of van der Sluis's theorem to the original matrix `A` (`e = 1`):
`κ₂(A.diagEquilibrate) ≤ Fintype.card ι * κ₂(A)`. -/
theorem PosDef.spectralCond_diagEquilibrate_le_self {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    hA.diagEquilibrate.spectralCond ≤ (Fintype.card ι : ℝ) * hA.spectralCond := by
  have h1 : diagonal (fun _ : ι ↦ (1 : ℝ)) * A * diagonal (fun _ : ι ↦ (1 : ℝ)) = A := by
    simp [diagonal_one]
  exact (hA.spectralCond_diagEquilibrate_le (fun _ ↦ 1) (fun _ ↦ one_ne_zero)).trans_eq <| by
    rw [posDef_spectralCond_congr h1 _ hA]

/-- Van der Sluis's optimal diagonal conditioning theorem in terms of `Matrix.l2CondNumber`. -/
theorem PosDef.l2CondNumber_diagEquilibrate_le {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (e : ι → ℝ) (he : ∀ i, e i ≠ 0) :
    A.diagEquilibrate.l2CondNumber ≤
      (Fintype.card ι : ℝ) * (diagonal e * A * diagonal e).l2CondNumber := by
  rw [← hA.diagEquilibrate.spectralCond_eq_l2CondNumber,
    ← (hA.congruenceDiagonal e he).spectralCond_eq_l2CondNumber]
  exact hA.spectralCond_diagEquilibrate_le e he

/-- Specialization of van der Sluis's theorem in `Matrix.l2CondNumber` form:
`A.diagEquilibrate.l2CondNumber ≤ Fintype.card ι * A.l2CondNumber`. -/
theorem PosDef.l2CondNumber_diagEquilibrate_le_self {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A.diagEquilibrate.l2CondNumber ≤ (Fintype.card ι : ℝ) * A.l2CondNumber := by
  rw [← hA.diagEquilibrate.spectralCond_eq_l2CondNumber, ← hA.spectralCond_eq_l2CondNumber]
  exact hA.spectralCond_diagEquilibrate_le_self

/-- Van der Sluis bound comparing `A.diagEquilibrate` against any iterate `A.symmRuizSeq k`. -/
theorem PosDef.spectralCond_diagEquilibrate_le_symmRuizSeq {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (k : ℕ) :
    hA.diagEquilibrate.spectralCond ≤
      (Fintype.card ι : ℝ) * (posDef_symmRuizSeq hA k).spectralCond := by
  have hle := hA.spectralCond_diagEquilibrate_le (A.symmRuizDiag k) (A.symmRuizDiag_ne_zero k)
  rwa [posDef_spectralCond_congr (symmRuizSeq_eq_diagonal_mul A k).symm _
    (posDef_symmRuizSeq hA k)] at hle

end DiagonalEquilibration

/-! ### 3. Diagonal and 2×2 Asymptotic and Finite-Step Ruiz Convergence -/

section RuizConvergence

section DiagonalConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric Ruiz scaling equilibrates every strictly positive diagonal matrix to the identity in
one step. -/
theorem symmRuizStep_diagonal_of_pos {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d).symmRuizStep = 1 := by
  ext i j; rw [symmRuizStep_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ruizScaleVec_def, rowInfNorm_diagonal, abs_of_pos (hd i), hd i, ↓reduceIte,
      diagonal_apply_eq, one_apply_eq]
    exact inv_sqrt_mul_self_mul_inv_sqrt (hd i)
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

/-- At step `1`, `symmRuizSeq (diagonal d) 1 = 1` for every strictly positive diagonal `d`. -/
theorem symmRuizSeq_diagonal_one_of_pos {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d).symmRuizSeq 1 = 1 := symmRuizStep_diagonal_of_pos hd

/-- For every `k ≥ 1`, `symmRuizSeq (diagonal d) k = 1` whenever `∀ i, 0 < d i`. -/
theorem symmRuizSeq_diagonal_of_pos {d : ι → ℝ} (hd : ∀ i, 0 < d i) {k : ℕ} (hk : 1 ≤ k) :
    (diagonal d).symmRuizSeq k = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using symmRuizSeq_diagonal_one_of_pos hd
  | succ m ih => rw [symmRuizSeq_succ, ih (by omega), symmRuizStep_one]

end DiagonalConvergence

section FinTwoConvergence

private lemma rowInfNorm_finTwo (M : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    M.rowInfNorm i = max |M i 0| |M i 1| := by
  rw [rowInfNorm_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
    (max_le (Finset.le_sup' (fun j ↦ |M i j|) (Finset.mem_univ 0))
      (Finset.le_sup' (fun j ↦ |M i j|) (Finset.mem_univ 1)))
  fin_cases j <;> [exact le_max_left _ _; exact le_max_right _ _]

private lemma rowInfNorm_finTwo_zero (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.rowInfNorm 0 = max |M 0 0| |M 0 1| := rowInfNorm_finTwo M 0

private lemma rowInfNorm_finTwo_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.rowInfNorm 1 = max |M 1 0| |M 1 1| := rowInfNorm_finTwo M 1

private lemma finTwo_step_invariant {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsSymm)
    (ha : 0 < M 0 0) (hc : 0 < M 1 1) (hdet : M 0 1 ^ 2 ≤ M 0 0 * M 1 1)
    (hr1 : M.rowInfNorm 1 = M 1 1) :
    0 < M.symmRuizStep 0 0 ∧ M.symmRuizStep 0 0 ≤ 1 ∧ M.symmRuizStep 1 1 = 1 ∧
      M.symmRuizStep 0 1 ^ 2 ≤ M.symmRuizStep 0 0 ∧
      M.symmRuizStep.rowInfNorm 1 = 1 ∧ 0 < M.symmRuizStep.rowInfNorm 0 ∧
      M.symmRuizStep.rowInfNorm 0 ≤ 1 := by
  have hr0 : 0 < M.rowInfNorm 0 := by
    rw [rowInfNorm_finTwo_zero, abs_of_pos ha]; exact lt_of_lt_of_le ha (le_max_left _ _)
  have hs0 : M.ruizScaleVec 0 = (Real.sqrt (M.rowInfNorm 0))⁻¹ := by simp [ruizScaleVec_def, hr0]
  have hs1 : M.ruizScaleVec 1 = (Real.sqrt (M 1 1))⁻¹ := by simp [ruizScaleVec_def, hr1, hc]
  have ha1_pos : 0 < M.symmRuizStep 0 0 := by
    rw [symmRuizStep_apply]
    exact mul_pos (mul_pos (M.ruizScaleVec_pos 0) ha) (M.ruizScaleVec_pos 0)
  have ha1_le : M.symmRuizStep 0 0 ≤ 1 := by
    rw [symmRuizStep_apply, hs0]
    have hle_r0 : M 0 0 ≤ M.rowInfNorm 0 := (le_abs_self _).trans (abs_apply_le_rowInfNorm M 0 0)
    calc (Real.sqrt (M.rowInfNorm 0))⁻¹ * M 0 0 * (Real.sqrt (M.rowInfNorm 0))⁻¹
        = (M.rowInfNorm 0)⁻¹ * M 0 0 := by
          rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hr0.le]
      _ ≤ (M.rowInfNorm 0)⁻¹ * M.rowInfNorm 0 :=
          mul_le_mul_of_nonneg_left hle_r0 (inv_nonneg.mpr hr0.le)
      _ = 1 := inv_mul_cancel₀ hr0.ne'
  have hc1_eq : M.symmRuizStep 1 1 = 1 := by
    rw [symmRuizStep_apply, hs1]; exact inv_sqrt_mul_self_mul_inv_sqrt hc
  have hdet1 : M.symmRuizStep 0 1 ^ 2 ≤ M.symmRuizStep 0 0 := by
    rw [symmRuizStep_apply, symmRuizStep_apply, hs1]
    have hsq_s1 : (Real.sqrt (M 1 1))⁻¹ ^ 2 = (M 1 1)⁻¹ := by rw [inv_pow, Real.sq_sqrt hc.le]
    calc (M.ruizScaleVec 0 * M 0 1 * (Real.sqrt (M 1 1))⁻¹) ^ 2
        = M.ruizScaleVec 0 ^ 2 * (Real.sqrt (M 1 1))⁻¹ ^ 2 * M 0 1 ^ 2 := by ring
      _ ≤ M.ruizScaleVec 0 ^ 2 * (Real.sqrt (M 1 1))⁻¹ ^ 2 * (M 0 0 * M 1 1) :=
          mul_le_mul_of_nonneg_left hdet (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = M.ruizScaleVec 0 ^ 2 * ((M 1 1)⁻¹ * M 1 1) * M 0 0 := by rw [hsq_s1]; ring
      _ = M.ruizScaleVec 0 * M 0 0 * M.ruizScaleVec 0 := by
          rw [inv_mul_cancel₀ hc.ne', mul_one]; ring
  have hr1_step : M.symmRuizStep.rowInfNorm 1 = 1 := by
    have h10_1 : M.symmRuizStep 1 0 = M.symmRuizStep 0 1 := (isSymm_symmRuizStep hM).apply 0 1
    have hb1_le_1 : |M.symmRuizStep 0 1| ≤ 1 := by
      have hsq : |M.symmRuizStep 0 1| ^ 2 ≤ 1 ^ 2 := by
        rw [sq_abs, one_pow]; exact hdet1.trans ha1_le
      nlinarith [abs_nonneg (M.symmRuizStep 0 1)]
    rw [rowInfNorm_finTwo_one, h10_1, hc1_eq, abs_one, max_eq_right hb1_le_1]
  have hr0_pos : 0 < M.symmRuizStep.rowInfNorm 0 := by
    rw [rowInfNorm_finTwo_zero, abs_of_pos ha1_pos]; exact lt_of_lt_of_le ha1_pos (le_max_left _ _)
  exact ⟨ha1_pos, ha1_le, hc1_eq, hdet1, hr1_step, hr0_pos, rowInfNorm_symmRuizStep_le_one hM 0⟩

private lemma finTwo_inv_invariant_of_le {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (ha : 0 < A 0 0) (hc : 0 < A 1 1) (hdet : A 0 1 ^ 2 ≤ A 0 0 * A 1 1)
    (hle : A 0 0 ≤ A 1 1) (k : ℕ) :
    0 < A.symmRuizSeq (k + 1) 0 0 ∧ A.symmRuizSeq (k + 1) 0 0 ≤ 1 ∧
      A.symmRuizSeq (k + 1) 1 1 = 1 ∧
      A.symmRuizSeq (k + 1) 0 1 ^ 2 ≤ A.symmRuizSeq (k + 1) 0 0 ∧
      (A.symmRuizSeq (k + 1)).rowInfNorm 1 = 1 ∧ 0 < (A.symmRuizSeq (k + 1)).rowInfNorm 0 ∧
      (A.symmRuizSeq (k + 1)).rowInfNorm 0 ≤ 1 := by
  induction k with
  | zero =>
    have hb_le_c : |A 0 1| ≤ A 1 1 := by
      have hsq : |A 0 1| ^ 2 ≤ A 1 1 ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (A 0 1)]
    have hr1 : A.rowInfNorm 1 = A 1 1 := by
      rw [rowInfNorm_finTwo_one, hA.apply 0 1, abs_of_pos hc, max_eq_right hb_le_c]
    exact finTwo_step_invariant hA ha hc hdet hr1
  | succ k ih =>
    rcases ih with ⟨hak_pos, _, hck_eq, hdetk, hr1k, _, _⟩
    exact finTwo_step_invariant (isSymm_symmRuizSeq hA (k + 1)) hak_pos (by simp [hck_eq])
      (by simpa [hck_eq] using hdetk) (by rw [hr1k, hck_eq])

private lemma finTwo_sqrt_contract_of_le {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (ha : 0 < A 0 0) (hc : 0 < A 1 1) (hdet : A 0 1 ^ 2 ≤ A 0 0 * A 1 1)
    (hle : A 0 0 ≤ A 1 1) (k : ℕ) :
    Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm 0) ≤
      (A.symmRuizSeq (k + 2)).rowInfNorm 0 := by
  obtain ⟨hak_pos, _, _, _, hr1k, hr0k_pos, hr0k_le⟩ :=
    finTwo_inv_invariant_of_le hA ha hc hdet hle k
  set M := A.symmRuizSeq (k + 1)
  have hs1 : M.ruizScaleVec 1 = 1 := ruizScaleVec_eq_one_of_rowInfNorm_eq_one hr1k
  have hs0 : M.ruizScaleVec 0 = (Real.sqrt (M.rowInfNorm 0))⁻¹ := by
    simp [ruizScaleVec_def, hr0k_pos]
  conv_rhs => rw [symmRuizSeq_succ, rowInfNorm_finTwo_zero]
  by_cases hcmp : |M 0 1| ≤ M 0 0
  · have hr0_eq : M.rowInfNorm 0 = M 0 0 := by
      rw [rowInfNorm_finTwo_zero, abs_of_pos hak_pos, max_eq_left hcmp]
    have ha_next : M.symmRuizStep 0 0 = 1 := by
      rw [symmRuizStep_apply, hs0, hr0_eq]; exact inv_sqrt_mul_self_mul_inv_sqrt hak_pos
    calc Real.sqrt (M.rowInfNorm 0) ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr0k_le
      _ = |M.symmRuizStep 0 0| := by rw [ha_next, abs_one]
      _ ≤ max |M.symmRuizStep 0 0| |M.symmRuizStep 0 1| := le_max_left _ _
  · push Not at hcmp
    have hr0_eq : M.rowInfNorm 0 = |M 0 1| := by
      rw [rowInfNorm_finTwo_zero, abs_of_pos hak_pos, max_eq_right hcmp.le]
    have hb_next : |M.symmRuizStep 0 1| = Real.sqrt (M.rowInfNorm 0) := by
      rw [symmRuizStep_apply, hs0, hs1, mul_one, abs_mul,
        abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hr0k_pos)), ← hr0_eq]
      calc (Real.sqrt (M.rowInfNorm 0))⁻¹ * M.rowInfNorm 0
          = (Real.sqrt (M.rowInfNorm 0))⁻¹ * (Real.sqrt (M.rowInfNorm 0) *
              Real.sqrt (M.rowInfNorm 0)) := by rw [Real.mul_self_sqrt hr0k_pos.le]
        _ = Real.sqrt (M.rowInfNorm 0) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hr0k_pos).ne', one_mul]
    rw [← hb_next]; exact le_max_right _ _

/-- **Superlinear step contraction for `2 × 2` positive-semidefinite matrices**: if `A` is
`2 × 2` symmetric with `0 < A 0 0`, `0 < A 1 1`, and `A 0 1 ^ 2 ≤ A 0 0 * A 1 1`, then for
every `k : ℕ` and `i : Fin 2`, `0 < r_i(k + 1) ≤ 1` and `√(r_i(k + 1)) ≤ r_i(k + 2)`, yielding
geometric convergence `1 - r_i(k + 1) ≤ (1 + √(r_i 1))⁻¹ ^ k * (1 - r_i 1)`. -/
theorem rowInfNorm_symmRuizSeq_finTwo_contract {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (ha : 0 < A 0 0) (hc : 0 < A 1 1) (hdet : A 0 1 ^ 2 ≤ A 0 0 * A 1 1) (i : Fin 2) :
    (∀ k : ℕ,
      0 < (A.symmRuizSeq (k + 1)).rowInfNorm i ∧
      (A.symmRuizSeq (k + 1)).rowInfNorm i ≤ 1 ∧
      Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm i) ≤
        (A.symmRuizSeq (k + 2)).rowInfNorm i) ∧
    (∀ k : ℕ,
      1 - (A.symmRuizSeq (k + 1)).rowInfNorm i ≤
        (1 + Real.sqrt ((A.symmRuizSeq 1).rowInfNorm i))⁻¹ ^ k *
          (1 - (A.symmRuizSeq 1).rowInfNorm i)) := by
  have hstep : ∀ k : ℕ,
      0 < (A.symmRuizSeq (k + 1)).rowInfNorm i ∧
      (A.symmRuizSeq (k + 1)).rowInfNorm i ≤ 1 ∧
      Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm i) ≤
        (A.symmRuizSeq (k + 2)).rowInfNorm i := by
    intro k
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases le_total (A 0 0) (A 1 1) with hle | hge
    · rcases hi with rfl | rfl
      · obtain ⟨_, _, _, _, _, hr0_pos, hr0_le⟩ :=
          finTwo_inv_invariant_of_le hA ha hc hdet hle k
        exact ⟨hr0_pos, hr0_le, finTwo_sqrt_contract_of_le hA ha hc hdet hle k⟩
      · have h0 := (finTwo_inv_invariant_of_le hA ha hc hdet hle k).2.2.2.2.1
        have h1 := (finTwo_inv_invariant_of_le hA ha hc hdet hle (k + 1)).2.2.2.2.1
        rw [h0, h1]; exact ⟨zero_lt_one, le_rfl, by norm_num⟩
    · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      let A' := A.submatrix σ σ
      have hA' : A'.IsSymm := hA.submatrix σ
      have ha' : 0 < A' 0 0 := by simpa [A', σ] using hc
      have hc' : 0 < A' 1 1 := by simpa [A', σ] using ha
      have hdet' : A' 0 1 ^ 2 ≤ A' 0 0 * A' 1 1 := by
        simpa [A', σ, hA.apply 0 1, mul_comm] using hdet
      have hle' : A' 0 0 ≤ A' 1 1 := by simpa [A', σ] using hge
      have hperm : ∀ m j, (A'.symmRuizSeq m).rowInfNorm j = (A.symmRuizSeq m).rowInfNorm (σ j) :=
        fun m j ↦ by rw [symmRuizSeq_submatrix_perm, rowInfNorm_submatrix_perm]
      rcases hi with rfl | rfl
      · have h0 := (finTwo_inv_invariant_of_le hA' ha' hc' hdet' hle' k).2.2.2.2.1
        have h1 := (finTwo_inv_invariant_of_le hA' ha' hc' hdet' hle' (k + 1)).2.2.2.2.1
        rw [hperm (k + 1) 1, show σ 1 = 0 by decide] at h0
        rw [hperm (k + 2) 1, show σ 1 = 0 by decide] at h1
        rw [h0, h1]; exact ⟨zero_lt_one, le_rfl, by norm_num⟩
      · obtain ⟨_, _, _, _, _, hr0_pos, hr0_le⟩ :=
          finTwo_inv_invariant_of_le hA' ha' hc' hdet' hle' k
        have hct := finTwo_sqrt_contract_of_le hA' ha' hc' hdet' hle' k
        rw [hperm (k + 1) 0, show σ 0 = 1 by decide] at hr0_pos hr0_le hct
        rw [hperm (k + 2) 0, show σ 0 = 1 by decide] at hct
        exact ⟨hr0_pos, hr0_le, hct⟩
  refine ⟨hstep, fun k ↦ ?_⟩
  let q : ℝ := (1 + Real.sqrt ((A.symmRuizSeq 1).rowInfNorm i))⁻¹
  have h1_pos : 0 < (A.symmRuizSeq 1).rowInfNorm i := (hstep 0).1
  have hq_pos : 0 < q := inv_pos.mpr (by linarith [Real.sqrt_pos.mpr h1_pos])
  have hmono : ∀ m : ℕ, (A.symmRuizSeq 1).rowInfNorm i ≤ (A.symmRuizSeq (m + 1)).rowInfNorm i := by
    intro m; induction m with
    | zero => exact le_rfl
    | succ m ih =>
      obtain ⟨hm_pos, hm_le, hct_m⟩ := hstep m
      have hle_sqrt : (A.symmRuizSeq (m + 1)).rowInfNorm i ≤
          Real.sqrt ((A.symmRuizSeq (m + 1)).rowInfNorm i) :=
        calc (A.symmRuizSeq (m + 1)).rowInfNorm i
            = Real.sqrt ((A.symmRuizSeq (m + 1)).rowInfNorm i ^ 2) := (Real.sqrt_sq hm_pos.le).symm
          _ ≤ Real.sqrt ((A.symmRuizSeq (m + 1)).rowInfNorm i) :=
            Real.sqrt_le_sqrt (by nlinarith)
      exact ih.trans (hle_sqrt.trans hct_m)
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hk_pos, hk_le, hct_k⟩ := hstep k
    have hden_pos : 0 < 1 + Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm i) := by
      linarith [Real.sqrt_nonneg ((A.symmRuizSeq (k + 1)).rowInfNorm i)]
    have hdiff_sqrt : 1 - Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm i) =
        (1 - (A.symmRuizSeq (k + 1)).rowInfNorm i) /
          (1 + Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm i)) := by
      have hsq : Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm i) ^ 2 =
          (A.symmRuizSeq (k + 1)).rowInfNorm i := Real.sq_sqrt hk_pos.le
      field_simp [hden_pos.ne']; nlinarith [hsq]
    have hinv_le : (1 + Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm i))⁻¹ ≤ q :=
      inv_anti₀ (by linarith [Real.sqrt_pos.mpr h1_pos])
        (add_le_add_right (Real.sqrt_le_sqrt (hmono k)) 1)
    calc 1 - (A.symmRuizSeq (k + 2)).rowInfNorm i
        ≤ 1 - Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm i) := sub_le_sub_left hct_k 1
      _ = (1 + Real.sqrt ((A.symmRuizSeq (k + 1)).rowInfNorm i))⁻¹ *
            (1 - (A.symmRuizSeq (k + 1)).rowInfNorm i) := by rw [hdiff_sqrt, div_eq_inv_mul]
      _ ≤ q * (1 - (A.symmRuizSeq (k + 1)).rowInfNorm i) :=
          mul_le_mul_of_nonneg_right hinv_le (sub_nonneg.mpr hk_le)
      _ ≤ q * (q ^ k * (1 - (A.symmRuizSeq 1).rowInfNorm i)) :=
          mul_le_mul_of_nonneg_left ih hq_pos.le
      _ = q ^ (k + 1) * (1 - (A.symmRuizSeq 1).rowInfNorm i) := by rw [pow_succ']; ring

/-- **Asymptotic Ruiz equilibration for `2 × 2` positive-semidefinite matrices**: for every
`2 × 2` symmetric matrix with `0 < A 0 0`, `0 < A 1 1`, and `A 0 1 ^ 2 ≤ A 0 0 * A 1 1`, every
row `ℓ_∞` norm `(A.symmRuizSeq k).rowInfNorm i` converges to `1` as `k → ∞`. -/
theorem tendsto_rowInfNorm_symmRuizSeq_finTwo {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    (ha : 0 < A 0 0) (hc : 0 < A 1 1) (hdet : A 0 1 ^ 2 ≤ A 0 0 * A 1 1) (i : Fin 2) :
    Tendsto (fun k ↦ (A.symmRuizSeq k).rowInfNorm i) atTop (nhds 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  obtain ⟨hstep, hgeo⟩ := rowInfNorm_symmRuizSeq_finTwo_contract hA ha hc hdet i
  let q : ℝ := (1 + Real.sqrt ((A.symmRuizSeq 1).rowInfNorm i))⁻¹
  have h1_pos : 0 < (A.symmRuizSeq 1).rowInfNorm i := (hstep 0).1
  have hq_nonneg : 0 ≤ q := inv_nonneg.mpr (by linarith [Real.sqrt_pos.mpr h1_pos])
  have hq_lt_one : q < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.sqrt_pos.mpr h1_pos])
  have hgeo_tendsto :
      Tendsto (fun k ↦ q ^ k * (1 - (A.symmRuizSeq 1).rowInfNorm i)) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one).mul_const _
  have hdiff_tendsto : Tendsto (fun k ↦ 1 - (A.symmRuizSeq (k + 1)).rowInfNorm i) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo_tendsto
      (fun k ↦ sub_nonneg.mpr (hstep k).2.1) hgeo
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiff_tendsto

/-- **Asymptotic Ruiz equilibration for `2 × 2` positive-definite matrices**: for `hA : A.PosDef`
on `Fin 2`, every row `ℓ_∞` norm `(A.symmRuizSeq k).rowInfNorm i` converges to `1`. -/
theorem PosDef.tendsto_rowInfNorm_symmRuizSeq_finTwo {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    (i : Fin 2) : Tendsto (fun k ↦ (A.symmRuizSeq k).rowInfNorm i) atTop (nhds 1) := by
  have hdet : A 0 1 ^ 2 ≤ A 0 0 * A 1 1 := by
    have h := hA.det_pos; rw [det_fin_two, hA.isHermitian.isSymm.apply 0 1] at h; nlinarith
  exact _root_.Matrix.tendsto_rowInfNorm_symmRuizSeq_finTwo hA.isHermitian.isSymm hA.diag_pos
    hA.diag_pos hdet i

private lemma finTwo_det_ratio_invariant {A : Matrix (Fin 2) (Fin 2) ℝ}
    (ha : 0 < A 0 0) (hc : 0 < A 1 1) (k : ℕ) :
    A.symmRuizSeq k 0 1 ^ 2 =
      (A 0 1 ^ 2 / (A 0 0 * A 1 1)) * (A.symmRuizSeq k 0 0 * A.symmRuizSeq k 1 1) := by
  rw [symmRuizSeq_eq_diagonal_mul]; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  field_simp [ha.ne', hc.ne']

private lemma finTwo_finite_eq_one_of_le {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    (hle : A 0 0 ≤ A 1 1) :
    ∃ K : ℕ, ∀ k ≥ K,
      (∀ i : Fin 2, (A.symmRuizSeq k).rowInfNorm i = 1) ∧ A.symmRuizSeq k = A.symmRuizSeq K := by
  have hsym := hA.isHermitian.isSymm
  have ha : 0 < A 0 0 := hA.diag_pos; have hc : 0 < A 1 1 := hA.diag_pos
  have hdet_pos : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    have h := hA.det_pos; rw [det_fin_two, hsym.apply 0 1] at h; nlinarith
  have hdet_le : A 0 1 ^ 2 ≤ A 0 0 * A 1 1 := by linarith
  set ρSq : ℝ := A 0 1 ^ 2 / (A 0 0 * A 1 1)
  have hρSq_lt : ρSq < 1 := (div_lt_one (mul_pos ha hc)).mpr (by linarith)
  by_cases hex : ∃ m : ℕ, |A.symmRuizSeq (m + 1) 0 1| ≤ A.symmRuizSeq (m + 1) 0 0
  · obtain ⟨m, hm⟩ := hex
    obtain ⟨hm_pos, _, hm_c, hm_det, hr1m, _, _⟩ :=
      finTwo_inv_invariant_of_le hsym ha hc hdet_le hle m
    set M := A.symmRuizSeq (m + 1)
    have hr0m : M.rowInfNorm 0 = M 0 0 := by
      rw [rowInfNorm_finTwo_zero, abs_of_pos hm_pos, max_eq_left hm]
    have hs0 : M.ruizScaleVec 0 = (Real.sqrt (M 0 0))⁻¹ := by simp [ruizScaleVec_def, hr0m, hm_pos]
    have hs1 : M.ruizScaleVec 1 = 1 := ruizScaleVec_eq_one_of_rowInfNorm_eq_one hr1m
    have ha_next : M.symmRuizStep 0 0 = 1 := by
      rw [symmRuizStep_apply, hs0]; exact inv_sqrt_mul_self_mul_inv_sqrt hm_pos
    have hc_next : M.symmRuizStep 1 1 = 1 := by
      rw [symmRuizStep_apply, hs1, hm_c, one_mul, mul_one]
    have hb_next : |M.symmRuizStep 0 1| ≤ 1 := by
      have hsq : M.symmRuizStep 0 1 ^ 2 ≤ 1 := by
        rw [symmRuizStep_apply, hs0, hs1, mul_one, mul_pow, inv_pow, Real.sq_sqrt hm_pos.le]
        exact (mul_le_mul_of_nonneg_left hm_det (inv_nonneg.mpr hm_pos.le)).trans_eq
          (inv_mul_cancel₀ hm_pos.ne')
      have hsq' : |M.symmRuizStep 0 1| ^ 2 ≤ 1 ^ 2 := by simpa [sq_abs] using hsq
      nlinarith [abs_nonneg (M.symmRuizStep 0 1)]
    have h10_next : M.symmRuizStep 1 0 = M.symmRuizStep 0 1 :=
      (isSymm_symmRuizStep (isSymm_symmRuizSeq hsym (m + 1))).apply 0 1
    have hr_next : ∀ i : Fin 2, (A.symmRuizSeq (m + 2)).rowInfNorm i = 1 := fun i ↦ by
      fin_cases i <;> dsimp
      · change M.symmRuizStep.rowInfNorm 0 = 1
        rw [rowInfNorm_finTwo_zero, ha_next, abs_one, max_eq_left hb_next]
      · change M.symmRuizStep.rowInfNorm 1 = 1
        rw [rowInfNorm_finTwo_one, h10_next, hc_next, abs_one, max_eq_right hb_next]
    refine ⟨m + 2, fun k hk ↦ ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [add_comm n (m + 2), symmRuizSeq_add, symmRuizSeq_eq_self_of_rowInfNorm_eq_one hr_next n]
    exact ⟨hr_next, rfl⟩
  · exfalso; push Not at hex
    have hlt_ρ : ∀ m : ℕ, (A.symmRuizSeq (m + 1)).rowInfNorm 0 < ρSq := fun m ↦ by
      obtain ⟨hm_pos, _, hm_c, _, _, _, _⟩ := finTwo_inv_invariant_of_le hsym ha hc hdet_le hle m
      have hcmp := hex m
      have hr0_eq : (A.symmRuizSeq (m + 1)).rowInfNorm 0 = |A.symmRuizSeq (m + 1) 0 1| := by
        rw [rowInfNorm_finTwo_zero, abs_of_pos hm_pos, max_eq_right hcmp.le]
      have hb_pos : 0 < |A.symmRuizSeq (m + 1) 0 1| := lt_trans hm_pos hcmp
      have hrat := finTwo_det_ratio_invariant ha hc (m + 1); rw [hm_c, mul_one, ← sq_abs] at hrat
      have hρ_pos : 0 < ρSq := by
        have hpos_sq : 0 < |A.symmRuizSeq (m + 1) 0 1| ^ 2 := sq_pos_of_ne_zero hb_pos.ne'
        rw [hrat] at hpos_sq; exact (mul_pos_iff_of_pos_right hm_pos).mp hpos_sq
      have hmul_lt : |A.symmRuizSeq (m + 1) 0 1| ^ 2 < ρSq * |A.symmRuizSeq (m + 1) 0 1| := by
        rw [hrat]; exact mul_lt_mul_of_pos_left hcmp hρ_pos
      rw [hr0_eq]; nlinarith
    have hlim := (hA.tendsto_rowInfNorm_symmRuizSeq_finTwo 0).comp (tendsto_add_atTop_nat 1)
    exact absurd (le_of_tendsto hlim (Eventually.of_forall fun m ↦ (hlt_ρ m).le))
      (not_le.mpr hρSq_lt)

/-- **Finite-step exact Ruiz equilibration for `2 × 2` positive-definite matrices**: for every
`hA : A.PosDef` on `Fin 2`, `A.symmRuizSeq` reaches unit row `ℓ_∞` norms and stabilizes in finitely
many steps. -/
theorem PosDef.exists_rowInfNorm_symmRuizSeq_eq_one_finTwo {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.PosDef) :
    ∃ K : ℕ, ∀ k ≥ K,
      (∀ i : Fin 2, (A.symmRuizSeq k).rowInfNorm i = 1) ∧ A.symmRuizSeq k = A.symmRuizSeq K := by
  rcases le_total (A 0 0) (A 1 1) with hle | hge
  · exact finTwo_finite_eq_one_of_le hA hle
  · let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let A' := A.submatrix σ σ
    obtain ⟨K, hK⟩ := finTwo_finite_eq_one_of_le (hA.submatrix σ.injective) (by simpa [A', σ])
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨hrow, hseq⟩ := hK k hk
    refine ⟨fun i ↦ ?_, ?_⟩
    · have := hrow (σ.symm i)
      rwa [symmRuizSeq_submatrix_perm, rowInfNorm_submatrix_perm, Equiv.apply_symm_apply] at this
    · rw [symmRuizSeq_submatrix_perm, symmRuizSeq_submatrix_perm] at hseq
      ext i j; simpa using congrFun (congrFun hseq (σ.symm i)) (σ.symm j)

end FinTwoConvergence

end RuizConvergence

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma sqrt_sq_num {a b : ℝ} (hb : 0 ≤ b) (h : a = b ^ 2) : Real.sqrt a = b :=
  h ▸ Real.sqrt_sq hb

private lemma finTwo_posDef_of_sq_add {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsSymm)
    {p q r : ℝ} (hp : p ≠ 0) (hr : 0 < r)
    (hq : ∀ x : Fin 2 → ℝ, dotProduct x (A *ᵥ x) = (p * x 0 + q * x 1) ^ 2 + r * x 1 ^ 2) :
    A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA) fun x hx ↦ ?_
  rw [star_trivial, hq x]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hx1]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero hp hx0)]
  · positivity

private lemma finTwo_diagOne_spectralCond {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ hB : (Matrix.of ![![1, r], ![r, 1]] : Matrix (Fin 2) (Fin 2) ℝ).PosDef,
      hB.spectralCond = (1 + r) / (1 - r) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, r], ![r, 1]]
  have hB_sym : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hquad : ∀ c : Fin 2 → ℝ, dotProduct c (B *ᵥ c) = c 0 ^ 2 + 2 * r * (c 0 * c 1) + c 1 ^ 2 :=
    fun c ↦ by simp [B, dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hB_pd : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hB_sym) fun x hx ↦ ?_
    rw [star_trivial, hquad x]
    have hx_pos : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra h0
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
      exact hx (funext fun i ↦ by fin_cases i <;> [exact hx0; exact hx1])
    nlinarith [mul_pos (sub_pos.mpr hr1) hx_pos, mul_nonneg hr0 (sq_nonneg (x 0 + x 1))]
  have heig1 : B *ᵥ ![1, 1] = (1 + r) • ![1, 1] := by
    ext i; fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_two]; ring
  have heig2 : B *ᵥ ![1, -1] = (1 - r) • ![1, -1] := by
    ext i; fin_cases i <;> simp [B, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hmax_le : hB_pd.isHermitian.isSymm.maxEigenvalue ≤ 1 + r :=
    hB_pd.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [mul_nonneg hr0 (sq_nonneg (c 0 - c 1))]
  have hmin_ge : 1 - r ≤ hB_pd.isHermitian.isSymm.minEigenvalue :=
    hB_pd.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [mul_nonneg hr0 (sq_nonneg (c 0 + c 1))]
  refine ⟨hB_pd, ?_⟩
  rw [PosDef.spectralCond_def,
    le_antisymm hmax_le (hB_pd.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (by simp) heig1).2,
    le_antisymm (hB_pd.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (by simp) heig2).1 hmin_ge]

private lemma finTwo_spectralCond_ge_of_diag {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) :
    A 1 1 / A 0 0 ≤ hA.spectralCond := by
  have hmin_le : hA.isHermitian.isSymm.minEigenvalue ≤ A 0 0 := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using
      hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le ![1, 0]
  have hmax_ge : A 1 1 ≤ hA.isHermitian.isSymm.maxEigenvalue := by
    simpa [dotProduct, mulVec, Fin.sum_univ_two] using
      hA.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul ![0, 1]
  rw [PosDef.spectralCond_def]
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  exact (div_le_div_of_nonneg_left hA.diag_pos.le hmin_pos hmin_le).trans
    (div_le_div_of_nonneg_right hmax_ge hmin_pos.le)

/-- **Non-diagonal `2 × 2` SPD strict conditioning-reduction witness**: for
`A = !![4, 2; 2, 100]`, `A.PosDef`, `A.diagEquilibrate = !![1, 1/10; 1/10, 1]` has
`spectralCond = 11 / 9 < 25 ≤ hA.spectralCond` (and likewise for `l2CondNumber`), while
`A.symmRuizSeq 1 = A.diagEquilibrate` equilibrates all row `∞`-norms to `1` in one step and
stabilizes at step `2`. -/
theorem exists_diagEquilibrate_strict_cond_reduction_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef),
      A = Matrix.of ![![4, 2], ![2, 100]] ∧
      A.diagEquilibrate = Matrix.of ![![1, 1 / 10], ![1 / 10, 1]] ∧
      hA.diagEquilibrate.spectralCond = 11 / 9 ∧ 25 ≤ hA.spectralCond ∧
      hA.diagEquilibrate.spectralCond < hA.spectralCond ∧
      A.diagEquilibrate.l2CondNumber < A.l2CondNumber ∧
      A.symmRuizSeq 1 = Matrix.of ![![1, 1 / 10], ![1 / 10, 1]] ∧
      (∀ i : Fin 2, (A.symmRuizSeq 1).rowInfNorm i = 1) ∧ A.symmRuizSeq 2 = A.symmRuizSeq 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 2], ![2, 100]]
  have hA : A.PosDef := finTwo_posDef_of_sq_add
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [A]) (p := 2) (q := 1) (r := 99)
    two_ne_zero (by norm_num) (fun x ↦ by simp [A, dotProduct, mulVec, Fin.sum_univ_two]; ring)
  have hsqrt4 : Real.sqrt 4 = 2 := sqrt_sq_num (by norm_num) (by norm_num)
  have hsqrt100 : Real.sqrt 100 = 10 := sqrt_sq_num (by norm_num) (by norm_num)
  have hdeq : A.diagEquilibrate = Matrix.of ![![1, 1 / 10], ![1 / 10, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, diagEquilibrate_apply, diagEquilibrateVec_def, hsqrt4, hsqrt100] <;> norm_num
  obtain ⟨hB_pd, hB_cond⟩ := finTwo_diagOne_spectralCond (r := 1 / 10) (by norm_num) (by norm_num)
  have hdeq_cond : hA.diagEquilibrate.spectralCond = 11 / 9 := by
    rw [posDef_spectralCond_congr hdeq hA.diagEquilibrate hB_pd, hB_cond]; norm_num
  have hA_cond_ge : 25 ≤ hA.spectralCond :=
    (show (25 : ℝ) = A 1 1 / A 0 0 by norm_num [A]).trans_le (finTwo_spectralCond_ge_of_diag hA)
  have hstrict : hA.diagEquilibrate.spectralCond < hA.spectralCond := by linarith
  have hstrict_l2 : A.diagEquilibrate.l2CondNumber < A.l2CondNumber := by
    rwa [← hA.diagEquilibrate.spectralCond_eq_l2CondNumber, ← hA.spectralCond_eq_l2CondNumber]
  have hr0 : A.rowInfNorm 0 = 4 := by rw [rowInfNorm_finTwo_zero]; norm_num [A]
  have hr1 : A.rowInfNorm 1 = 100 := by rw [rowInfNorm_finTwo_one]; norm_num [A]
  have hruiz1 : A.symmRuizSeq 1 = Matrix.of ![![1, 1 / 10], ![1 / 10, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, symmRuizSeq_succ, symmRuizStep_apply, ruizScaleVec_def, hr0, hr1,
        hsqrt4, hsqrt100] <;> norm_num
  have hrow1 : ∀ i : Fin 2, (A.symmRuizSeq 1).rowInfNorm i = 1 := fun i ↦ by
    rw [hruiz1, ← hdeq]; exact rowInfNorm_diagEquilibrate_eq_one hA i
  have hruiz2 : A.symmRuizSeq 2 = A.symmRuizSeq 1 := by
    rw [symmRuizSeq_succ, symmRuizStep_eq_self_of_rowInfNorm_eq_one hrow1]
  exact ⟨A, hA, rfl, hdeq, hdeq_cond, hA_cond_ge, hstrict, hstrict_l2, hruiz1, hrow1, hruiz2⟩

/-- **Two-step vs one-step Ruiz equilibration witness**: for `B = !![1, 4; 4, 64]`, `B.PosDef`
with `B.rowInfNorm 0 = 4`, `B.rowInfNorm 1 = 64`; step `1` yields `!![1/4, 1/4; 1/4, 1]`
with `(B.symmRuizSeq 1).rowInfNorm 0 = 1/4 ≠ 1`, while step `2` reaches `B.diagEquilibrate =
!![1, 1/2; 1/2, 1]` with unit row `∞`-norms and `spectralCond = 3 < 64 ≤ hB.spectralCond`. -/
theorem exists_symmRuizSeq_two_step_equilibration_fin_two :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.PosDef),
      B = Matrix.of ![![1, 4], ![4, 64]] ∧ B.rowInfNorm 0 = 4 ∧ B.rowInfNorm 1 = 64 ∧
      B.symmRuizSeq 1 = Matrix.of ![![1 / 4, 1 / 4], ![1 / 4, 1]] ∧
      (B.symmRuizSeq 1).rowInfNorm 0 = 1 / 4 ∧ (B.symmRuizSeq 1).rowInfNorm 1 = 1 ∧
      B.symmRuizSeq 2 = Matrix.of ![![1, 1 / 2], ![1 / 2, 1]] ∧
      B.symmRuizSeq 2 = B.diagEquilibrate ∧ (∀ i : Fin 2, (B.symmRuizSeq 2).rowInfNorm i = 1) ∧
      hB.diagEquilibrate.spectralCond = 3 ∧ 64 ≤ hB.spectralCond := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 4], ![4, 64]]
  have hB : B.PosDef := finTwo_posDef_of_sq_add
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [B]) (p := 1) (q := 4) (r := 48)
    one_ne_zero (by norm_num) (fun x ↦ by simp [B, dotProduct, mulVec, Fin.sum_univ_two]; ring)
  have hr0 : B.rowInfNorm 0 = 4 := by rw [rowInfNorm_finTwo_zero]; norm_num [B]
  have hr1 : B.rowInfNorm 1 = 64 := by rw [rowInfNorm_finTwo_one]; norm_num [B]
  have hsqrt4 : Real.sqrt 4 = 2 := sqrt_sq_num (by norm_num) (by norm_num)
  have hsqrt64 : Real.sqrt 64 = 8 := sqrt_sq_num (by norm_num) (by norm_num)
  let B1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, 1 / 4], ![1 / 4, 1]]
  have hruiz1 : B.symmRuizSeq 1 = B1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, B1, symmRuizSeq_succ, symmRuizStep_apply, ruizScaleVec_def, hr0, hr1,
        hsqrt4, hsqrt64] <;> norm_num
  have hr0_1 : (B.symmRuizSeq 1).rowInfNorm 0 = 1 / 4 := by
    rw [hruiz1, rowInfNorm_finTwo_zero]; norm_num [B1]
  have hr1_1 : (B.symmRuizSeq 1).rowInfNorm 1 = 1 := by
    rw [hruiz1, rowInfNorm_finTwo_one]; norm_num [B1]
  have hsqrt_q : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := sqrt_sq_num (by norm_num) (by norm_num)
  have hruiz2 : B.symmRuizSeq 2 = Matrix.of ![![1, 1 / 2], ![1 / 2, 1]] := by
    have hs0 : (B.symmRuizSeq 1).ruizScaleVec 0 = 2 := by
      rw [ruizScaleVec_def, hr0_1]; norm_num [hsqrt_q]
    have hs1 : (B.symmRuizSeq 1).ruizScaleVec 1 = 1 :=
      ruizScaleVec_eq_one_of_rowInfNorm_eq_one hr1_1
    have hs_vec : (B.symmRuizSeq 1).ruizScaleVec = ![2, 1] :=
      funext fun i ↦ by fin_cases i <;> [exact hs0; exact hs1]
    rw [symmRuizSeq_succ, symmRuizStep_def, hs_vec, hruiz1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B1] <;> norm_num
  have hdeq : B.diagEquilibrate = Matrix.of ![![1, 1 / 2], ![1 / 2, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, diagEquilibrate_apply, diagEquilibrateVec_def, hsqrt64] <;> norm_num
  have hrow2 : ∀ i : Fin 2, (B.symmRuizSeq 2).rowInfNorm i = 1 := fun i ↦ by
    rw [hruiz2, ← hdeq]; exact rowInfNorm_diagEquilibrate_eq_one hB i
  obtain ⟨hE_pd, hE_cond⟩ := finTwo_diagOne_spectralCond (r := 1 / 2) (by norm_num) (by norm_num)
  have hdeq_cond : hB.diagEquilibrate.spectralCond = 3 := by
    rw [posDef_spectralCond_congr hdeq hB.diagEquilibrate hE_pd, hE_cond]; norm_num
  have hB_cond_ge : 64 ≤ hB.spectralCond :=
    (show (64 : ℝ) = B 1 1 / B 0 0 by norm_num [B]).trans_le (finTwo_spectralCond_ge_of_diag hB)
  exact ⟨B, hB, rfl, hr0, hr1, hruiz1, hr0_1, hr1_1, hruiz2, hruiz2.trans hdeq.symm,
    hrow2, hdeq_cond, hB_cond_ge⟩

/-- **Non-identity symmetric Ruiz fixed-point witness**: `M = !![1, 1/10; 1/10, 1]` is positive
definite and `M ≠ 1`, yet `M.rowInfNorm i = 1` for all `i`, so `M.symmRuizStep = M` and
`M.symmRuizSeq k = M` for all `k`. -/
theorem exists_symmRuizSeq_fixed_point_ne_one_fin_two :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.PosDef ∧ M ≠ 1 ∧ (∀ i : Fin 2, M.rowInfNorm i = 1) ∧
        M.symmRuizStep = M ∧ ∀ k : ℕ, M.symmRuizSeq k = M := by
  obtain ⟨hM, -⟩ := finTwo_diagOne_spectralCond (r := 1 / 10) (by norm_num) (by norm_num)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1 / 10], ![1 / 10, 1]]
  have hne : M ≠ 1 := fun h ↦ by have h01 := congrFun (congrFun h 0) 1; simp [M] at h01
  have hrow : ∀ i : Fin 2, M.rowInfNorm i = 1 := fun i ↦ by
    rw [rowInfNorm_finTwo]; fin_cases i <;> simp [M] <;> norm_num
  exact ⟨M, hM, hne, hrow, symmRuizStep_eq_self_of_rowInfNorm_eq_one hrow,
    symmRuizSeq_eq_self_of_rowInfNorm_eq_one hrow⟩

private lemma posDef_one_spectralCond (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    (PosDef.one (n := n) (R := ℝ)).spectralCond = 1 := by
  refine le_antisymm ?_ PosDef.one.one_le_spectralCond
  simpa using (PosDef.one (n := n) (R := ℝ)).spectralCond_le_of_rayleigh_bounds
    (lo := 1) (hi := 1) one_pos (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- **Ill-conditioned scaling separation and `Fin 1` equality witness**:
1. For every `M > 1`, scaling `1 : Matrix (Fin 2) (Fin 2) ℝ` by `e = ![1, M]` produces
   `spectralCond = M ^ 2`, whereas `diagEquilibrate` keeps `spectralCond = 1 < 2 * M ^ 2`.
2. On `Fin 1`, `h1.diagEquilibrate.spectralCond = (Fintype.card (Fin 1) : ℝ) * h1.spectralCond`
   holds with exact equality `1 = 1 * 1`. -/
theorem exists_congruenceDiagonal_ill_conditioned_and_diagEquilibrate_lt_fin_two
    {M : ℝ} (hM : 1 < M) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let e : Fin 2 → ℝ := ![1, M]
    ∃ (hA : A.PosDef) (he : ∀ i, e i ≠ 0),
      hA.diagEquilibrate.spectralCond = 1 ∧
      (hA.congruenceDiagonal e he).spectralCond = M ^ 2 ∧
      hA.diagEquilibrate.spectralCond <
        (Fintype.card (Fin 2) : ℝ) * (hA.congruenceDiagonal e he).spectralCond ∧
      (PosDef.one (n := Fin 1) (R := ℝ)).diagEquilibrate.spectralCond =
        (Fintype.card (Fin 1) : ℝ) * (PosDef.one (n := Fin 1) (R := ℝ)).spectralCond := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let e : Fin 2 → ℝ := ![1, M]
  have hA : A.PosDef := PosDef.one
  have he : ∀ i : Fin 2, e i ≠ 0 := fun i ↦ by fin_cases i <;> simp [e]; linarith
  have hdeq1 : A.diagEquilibrate = 1 := diagEquilibrate_eq_self fun _ ↦ by simp [A]
  have hdeq_cond : hA.diagEquilibrate.spectralCond = 1 := by
    rw [posDef_spectralCond_congr hdeq1 hA.diagEquilibrate PosDef.one, posDef_one_spectralCond]
  let C := diagonal e * A * diagonal e; let hC := hA.congruenceDiagonal e he
  have hC_eq : C = diagonal ![1, M ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, A, e, pow_two]
  have hquad : ∀ c : Fin 2 → ℝ, dotProduct c (C *ᵥ c) = c 0 ^ 2 + M ^ 2 * c 1 ^ 2 := fun c ↦ by
    rw [hC_eq]; simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hmin_ge : 1 ≤ hC.isHermitian.isSymm.minEigenvalue :=
    hC.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 1), show (1 : ℝ) ≤ M ^ 2 by nlinarith]
  have heig0 : C *ᵥ ![1, 0] = (1 : ℝ) • ![1, 0] := by
    rw [hC_eq]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have heig1 : C *ᵥ ![0, 1] = M ^ 2 • ![0, 1] := by
    rw [hC_eq]; ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hmin_le : hC.isHermitian.isSymm.minEigenvalue ≤ 1 :=
    (hC.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul (v := ![1, 0]) (by simp) heig0).1
  have hmax_le : hC.isHermitian.isSymm.maxEigenvalue ≤ M ^ 2 :=
    hC.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ by
      rw [hquad c]; simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (c 0), show (1 : ℝ) ≤ M ^ 2 by nlinarith]
  have hmax_ge : M ^ 2 ≤ hC.isHermitian.isSymm.maxEigenvalue :=
    (hC.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul (v := ![0, 1]) (by simp) heig1).2
  have hC_cond : hC.spectralCond = M ^ 2 := by
    rw [PosDef.spectralCond_def, le_antisymm hmax_le hmax_ge, le_antisymm hmin_le hmin_ge, div_one]
  have hlt : hA.diagEquilibrate.spectralCond < (Fintype.card (Fin 2) : ℝ) * hC.spectralCond := by
    rw [hdeq_cond, hC_cond]; norm_num; nlinarith
  have h1_deq : (PosDef.one (n := Fin 1) (R := ℝ)).diagEquilibrate.spectralCond = 1 := by
    rw [posDef_spectralCond_congr (diagEquilibrate_eq_self fun _ ↦ by simp) _ PosDef.one,
      posDef_one_spectralCond]
  exact ⟨hA, he, hdeq_cond, hC_cond, hlt, by rw [h1_deq, posDef_one_spectralCond]; norm_num⟩

/-- **`3 × 3` suboptimality witness for diagonal equilibration**: for the correlation matrix
`B = !![1, 4/5, 4/5; 4/5, 1, 19/20; 4/5, 19/20, 1]`, `B.PosDef` and `B.diagEquilibrate = B` with
`54 ≤ hB.diagEquilibrate.spectralCond`, whereas `e = ![1/2, 1, 1]` yields
`(hB.congruenceDiagonal e he).spectralCond ≤ 45 < 54 ≤ hB.diagEquilibrate.spectralCond`. Thus the
dimension factor `Fintype.card ι` in van der Sluis's theorem cannot be replaced by `1`. -/
theorem exists_diagEquilibrate_suboptimal_fin_three :
    ∃ (B : Matrix (Fin 3) (Fin 3) ℝ) (hB : B.PosDef) (e : Fin 3 → ℝ) (he : ∀ i, e i ≠ 0),
      B.diagEquilibrate = B ∧ 54 ≤ hB.diagEquilibrate.spectralCond ∧
      (hB.congruenceDiagonal e he).spectralCond ≤ 45 ∧
      (hB.congruenceDiagonal e he).spectralCond < hB.diagEquilibrate.spectralCond := by
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![1, 4 / 5, 4 / 5], ![4 / 5, 1, 19 / 20], ![4 / 5, 19 / 20, 1]]
  have hB_sym : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hquadB : ∀ x : Fin 3 → ℝ,
      dotProduct x (B *ᵥ x) = x 0 ^ 2 + (8 / 5) * x 0 * (x 1 + x 2) +
        x 1 ^ 2 + x 2 ^ 2 + (19 / 10) * x 1 * x 2 :=
    fun x ↦ by simp [B, dotProduct, mulVec, Fin.sum_univ_three]; ring
  have hB : B.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hB_sym) fun x hx ↦ ?_
    rw [star_trivial, hquadB x]
    have hid : x 0 ^ 2 + (8 / 5) * x 0 * (x 1 + x 2) + x 1 ^ 2 + x 2 ^ 2 +
        (19 / 10) * x 1 * x 2 = (x 0 + (4 / 5) * (x 1 + x 2)) ^ 2 +
          (67 / 200) * (x 1 + x 2) ^ 2 + (1 / 40) * (x 1 - x 2) ^ 2 := by ring
    rw [hid]
    refine lt_of_le_of_ne (by positivity) (Ne.symm fun h0 ↦ hx (funext fun i ↦ ?_))
    have h1 : x 0 + 4 / 5 * (x 1 + x 2) = 0 := by
      nlinarith [sq_nonneg (x 1 + x 2), sq_nonneg (x 1 - x 2)]
    have h2 : x 1 + x 2 = 0 := by
      nlinarith [sq_nonneg (x 1 - x 2), sq_nonneg (x 0 + 4 / 5 * (x 1 + x 2))]
    have h3 : x 1 - x 2 = 0 := by
      nlinarith [sq_nonneg (x 1 + x 2), sq_nonneg (x 0 + 4 / 5 * (x 1 + x 2))]
    fin_cases i <;> dsimp <;> linarith
  have hdeq : B.diagEquilibrate = B :=
    diagEquilibrate_eq_self fun i ↦ by fin_cases i <;> simp [B]
  let e : Fin 3 → ℝ := ![1 / 2, 1, 1]
  have he : ∀ i : Fin 3, e i ≠ 0 := fun i ↦ by fin_cases i <;> norm_num [e]
  have hmaxB_val : 27 / 10 ≤ hB.isHermitian.isSymm.maxEigenvalue := by
    have hray := hB.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul ![1, 1, 1]
    rw [hquadB] at hray; simp only [dotProduct, Fin.sum_univ_three] at hray
    norm_num at hray; linarith
  have hminB_val : hB.isHermitian.isSymm.minEigenvalue ≤ 1 / 20 := by
    have hray := hB.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le ![0, 1, -1]
    rw [hquadB] at hray; simp only [dotProduct, Fin.sum_univ_three] at hray
    norm_num at hray; linarith
  have hcondB_ge : 54 ≤ hB.diagEquilibrate.spectralCond := by
    rw [posDef_spectralCond_congr hdeq hB.diagEquilibrate hB, PosDef.spectralCond_def]
    have hmin_pos := hB.isSymm_minEigenvalue_pos
    calc (54 : ℝ) = (27 / 10) / (1 / 20) := by norm_num
      _ ≤ (27 / 10) / hB.isHermitian.isSymm.minEigenvalue :=
        div_le_div_of_nonneg_left (by norm_num) hmin_pos hminB_val
      _ ≤ hB.isHermitian.isSymm.maxEigenvalue / hB.isHermitian.isSymm.minEigenvalue :=
        div_le_div_of_nonneg_right hmaxB_val hmin_pos.le
  let C := diagonal e * B * diagonal e; let hC := hB.congruenceDiagonal e he
  have hquadC : ∀ x : Fin 3 → ℝ, dotProduct x (C *ᵥ x) = (1 / 4) * x 0 ^ 2 +
      (4 / 5) * x 0 * (x 1 + x 2) + x 1 ^ 2 + x 2 ^ 2 + (19 / 10) * x 1 * x 2 := fun x ↦ by
    simp [C, B, e, dotProduct, mulVec, Fin.sum_univ_three, Matrix.diagonal_mul,
      Matrix.mul_diagonal]; ring
  have hC_lo : ∀ x : Fin 3 → ℝ, (1 / 20) * dotProduct x x ≤ dotProduct x (C *ᵥ x) := fun x ↦ by
    rw [hquadC x]; simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 + 2 * (x 1 + x 2)), sq_nonneg (x 1 + x 2)]
  have hC_hi : ∀ x : Fin 3 → ℝ, dotProduct x (C *ᵥ x) ≤ (9 / 4) * dotProduct x x := fun x ↦ by
    rw [hquadC x]; simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 - (1 / 5) * (x 1 + x 2)), sq_nonneg (x 1), sq_nonneg (x 2),
      sq_nonneg (x 1 - x 2)]
  have hcondC_le : hC.spectralCond ≤ 45 :=
    (hC.spectralCond_le_of_rayleigh_bounds (by norm_num) hC_lo hC_hi).trans_eq (by norm_num)
  exact ⟨B, hB, e, he, hdeq, hcondB_ge, hcondC_le, by linarith⟩

/-- **Degeneracy sharpness counterexample**: if `e 0 = 0`, `diagonal e * 1 * diagonal e` fails to be
positive definite (or invertible), confirming the nonvanishing hypothesis `∀ i, e i ≠ 0` in
`PosDef.congruenceDiagonal` and `PosDef.spectralCond_diagEquilibrate_le`. -/
theorem exists_congruenceDiagonal_zero_not_posDef_fin_two :
    ∃ e : Fin 2 → ℝ, e 0 = 0 ∧
      ¬ (diagonal e * (1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal e).PosDef ∧
      ¬ IsUnit (diagonal e * (1 : Matrix (Fin 2) (Fin 2) ℝ) * diagonal e) := by
  refine ⟨![0, 1], rfl, fun hpd ↦ by have h0 := hpd.diag_pos (i := (0 : Fin 2)); simp at h0,
    fun hunit ↦ ?_⟩
  have hdet := (isUnit_iff_isUnit_det _).mp hunit
  simp [det_diagonal, Fin.prod_univ_two] at hdet

end Witnesses

end Matrix
