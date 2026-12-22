module

public import PaperLib.NumericalAnalysis.LinearAlgebra.SymmetricGaussSeidel.NormBridge
public import PaperLib.NumericalAnalysis.LinearAlgebra.SymmetricGaussSeidel.Sweeps

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Diagonal Dominance, Transpose Duality, and Hermitian Convergence for Symmetric Gauss–Seidel

This module establishes operator-norm and spectral-radius convergence theorems for forward,
backward, and symmetric Gauss–Seidel iterations:

1. **Strict row diagonal dominance contraction**:
   `Matrix.IsStrictlyRowDiagDominant.linfty_opNorm_backwardGaussSeidelMatrix_le`,
   `Matrix.IsStrictlyRowDiagDominant.linfty_opNorm_symmetricGaussSeidelMatrix_le`, and global
   complex/real convergence of GS, BGS, and SGS sweeps.
2. **Transpose `charpoly` duality and strict column diagonal dominance**:
   `Matrix.charpoly_backwardGaussSeidelMatrix_transpose`,
   `Matrix.charpoly_gaussSeidelMatrix_transpose`,
   `Matrix.charpoly_symmetricGaussSeidelMatrix_transpose`, transferring `ρ < 1` and global sweep
   convergence to strictly column diagonally dominant matrices.
3. **Dimension-2 coincidence, Hermitian `P`-regularity, and `Fin 3` witnesses**:
   `Matrix.charpoly_symmetricGaussSeidelMatrix_fin_two`,
   `Matrix.IsHermitian.isPRegularSplitting_symmetricGaussSeidel`,
   `Matrix.IsHermitian.spectralRadius_symmetricGaussSeidelMatrix_lt_one_of_posDef`, positive `Fin 3`
   tridiagonal witness, and `Fin 3` sharpness counterexample refuting
   `ρ(G_SGS) ≤ ρ(G_GS)`.

## Main declarations

- `Matrix.IsStrictlyRowDiagDominant.linfty_opNorm_backwardGaussSeidelMatrix_le`,
  `Matrix.IsStrictlyRowDiagDominant.linfty_opNorm_backwardGaussSeidelMatrix_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.linfty_opNorm_symmetricGaussSeidelMatrix_le`,
  `Matrix.IsStrictlyRowDiagDominant.linfty_opNorm_symmetricGaussSeidelMatrix_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.spectralRadius_gaussSeidelMatrix_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.spectralRadius_backwardGaussSeidelMatrix_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.spectralRadius_symmetricGaussSeidelMatrix_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.spectralRadius_ofReal_gaussSeidel_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.spectralRadius_ofReal_backwardGaussSeidel_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.spectralRadius_ofReal_sgs_lt_one`,
  `Matrix.IsStrictlyRowDiagDominant.tendsto_forwardGaussSeidelStep`,
  `Matrix.IsStrictlyRowDiagDominant.tendsto_forwardGaussSeidelStep_real`,
  `Matrix.IsStrictlyRowDiagDominant.tendsto_backwardGaussSeidelStep`,
  `Matrix.IsStrictlyRowDiagDominant.tendsto_backwardGaussSeidelStep_real`,
  `Matrix.IsStrictlyRowDiagDominant.tendsto_symmetricGaussSeidelStep`,
  `Matrix.IsStrictlyRowDiagDominant.tendsto_symmetricGaussSeidelStep_real`.
- `Matrix.charpoly_backwardGaussSeidelMatrix_transpose`,
  `Matrix.charpoly_gaussSeidelMatrix_transpose`,
  `Matrix.charpoly_symmetricGaussSeidelMatrix_transpose`,
  `Matrix.IsStrictlyColDiagDominant.spectralRadius_gaussSeidelMatrix_lt_one`,
  `Matrix.IsStrictlyColDiagDominant.spectralRadius_backwardGaussSeidelMatrix_lt_one`,
  `Matrix.IsStrictlyColDiagDominant.spectralRadius_symmetricGaussSeidelMatrix_lt_one`,
  `Matrix.IsStrictlyColDiagDominant.spectralRadius_ofReal_gaussSeidel_lt_one`,
  `Matrix.IsStrictlyColDiagDominant.spectralRadius_ofReal_backwardGaussSeidel_lt_one`,
  `Matrix.IsStrictlyColDiagDominant.spectralRadius_ofReal_sgs_lt_one`,
  `Matrix.IsStrictlyColDiagDominant.tendsto_forwardGaussSeidelStep`,
  `Matrix.IsStrictlyColDiagDominant.tendsto_forwardGaussSeidelStep_real`,
  `Matrix.IsStrictlyColDiagDominant.tendsto_backwardGaussSeidelStep`,
  `Matrix.IsStrictlyColDiagDominant.tendsto_backwardGaussSeidelStep_real`,
  `Matrix.IsStrictlyColDiagDominant.tendsto_symmetricGaussSeidelStep`,
  `Matrix.IsStrictlyColDiagDominant.tendsto_symmetricGaussSeidelStep_real`.
- `Matrix.charpoly_symmetricGaussSeidelMatrix_fin_two`,
  `Matrix.spectralRadius_symmetricGaussSeidelMatrix_fin_two`,
  `Matrix.spectralRadius_ofReal_symmetricGaussSeidelMatrix_fin_two`,
  `Matrix.IsHermitian.isPRegularSplitting_symmetricGaussSeidel`,
  `Matrix.IsHermitian.spectralRadius_symmetricGaussSeidelMatrix_lt_one_of_posDef`.
- `Matrix.isStrictlyDiagDominant_and_posDef_sgs_threeByThree`,
  `Matrix.isStrictlyDiagDominant_gaussSeidel_lt_sgs_threeByThree`.

## References

* Yingxi Miao, Changjian Xie, *Improved Energy Stable Symmetric Gauss-Seidel Projection Method
  for Micromagnetics Simulations*, arXiv:2606.28113 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Polynomial
open scoped NNReal ENNReal Topology ComplexOrder

namespace Matrix

/-! ### 1. Strict row diagonal dominance for GS, BGS, and SGS -/

section DiagDominantBounds

variable {I K : Type*} [Fintype I] [LinearOrder I] [NormedField K]

section OperatorNorm

open scoped Matrix.Norms.Operator

private lemma linfty_opNorm_submatrix_equiv {m n R : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup R] (M : Matrix n n R) (e : m ≃ n) :
    ‖M.submatrix e e‖ = ‖M‖ := by
  rw [linfty_opNorm_def, linfty_opNorm_def]
  refine congr_arg NNReal.toReal (le_antisymm ?_ ?_) <;> refine Finset.sup_le fun i _ ↦ ?_
  · have hsum : (∑ j : m, ‖(M.submatrix e e) i j‖₊) = ∑ j : n, ‖M (e i) j‖₊ := by
      simpa [submatrix_apply] using Equiv.sum_comp e (fun j ↦ ‖M (e i) j‖₊)
    rw [hsum]; exact Finset.le_sup (f := fun k : n ↦ ∑ j : n, ‖M k j‖₊) (Finset.mem_univ (e i))
  · have hsum : (∑ j : n, ‖M i j‖₊) = ∑ j : m, ‖(M.submatrix e e) (e.symm i) j‖₊ := by
      simpa [submatrix_apply] using (Equiv.sum_comp e (fun j ↦ ‖M i j‖₊)).symm
    rw [hsum]
    exact Finset.le_sup (f := fun k : m ↦ ∑ j : m, ‖(M.submatrix e e) k j‖₊)
      (Finset.mem_univ (e.symm i))

/-- **Backward Gauss–Seidel `ℓ_∞` domination**: under strict row diagonal dominance on a finite
linearly ordered index set, `‖A.backwardGaussSeidelMatrix‖ ≤ ‖A.jacobiMatrix‖`. -/
theorem IsStrictlyRowDiagDominant.linfty_opNorm_backwardGaussSeidelMatrix_le {A : Matrix I I K}
    (hA : A.IsStrictlyRowDiagDominant) : ‖A.backwardGaussSeidelMatrix‖ ≤ ‖A.jacobiMatrix‖ := by
  let e : Iᵒᵈ ≃ I := OrderDual.ofDual
  let A' : Matrix Iᵒᵈ Iᵒᵈ K := A.submatrix e e
  have hD : A'.diagPart = A.diagPart.submatrix e e := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [A', e]
    · simp [hij, e.injective.ne hij]
  have hL : A'.strictLowerNegPart = A.strictUpperNegPart.submatrix e e := by
    ext i j; by_cases hji : j < i <;> simp [A', e, hji]
  have hU : A'.strictUpperNegPart = A.strictLowerNegPart.submatrix e e := by
    ext i j; by_cases hij : i < j <;> simp [A', e, hij]
  have hsubDU : A.diagPart.submatrix e e - A.strictUpperNegPart.submatrix e e =
      (A.diagPart - A.strictUpperNegPart).submatrix e e := rfl
  have hsubDA : A.diagPart.submatrix e e - A' = (A.diagPart - A).submatrix e e := rfl
  have hgs : A'.gaussSeidelMatrix = A.backwardGaussSeidelMatrix.submatrix e e := by
    rw [gaussSeidelMatrix_def, backwardGaussSeidelMatrix_def, hD, hL, hU, hsubDU,
      inv_submatrix_equiv, ← submatrix_mul_equiv _ _ e e e]
  have hj : A'.jacobiMatrix = A.jacobiMatrix.submatrix e e := by
    rw [jacobiMatrix_def, jacobiMatrix_def, hD, hsubDA, inv_submatrix_equiv,
      ← submatrix_mul_equiv _ _ e e e]
  have hA' : @IsStrictlyRowDiagDominant Iᵒᵈ K _ (OrderDual.instLinearOrder I).toDecidableEq _ A' :=
    by convert (isStrictlyRowDiagDominant_submatrix_equiv A e).mpr hA
  have hle := @IsStrictlyRowDiagDominant.linfty_opNorm_gaussSeidelMatrix_le Iᵒᵈ K _ _ _ A' hA'
  simpa only [hgs, hj, linfty_opNorm_submatrix_equiv] using hle

/-- **Backward Gauss–Seidel `ℓ_∞` strict contraction**: on `[Nonempty I]` with a linear order,
strict row diagonal dominance implies `‖A.backwardGaussSeidelMatrix‖ < 1`. -/
theorem IsStrictlyRowDiagDominant.linfty_opNorm_backwardGaussSeidelMatrix_lt_one [Nonempty I]
    {A : Matrix I I K} (hA : A.IsStrictlyRowDiagDominant) :
    ‖A.backwardGaussSeidelMatrix‖ < 1 :=
  hA.linfty_opNorm_backwardGaussSeidelMatrix_le.trans_lt hA.linfty_opNorm_jacobiMatrix_lt_one

/-- **Symmetric Gauss–Seidel `ℓ_∞` domination**: under strict row diagonal dominance on a finite
linearly ordered index set, `‖A.symmetricGaussSeidelMatrix‖ ≤ ‖A.gaussSeidelMatrix‖`. -/
theorem IsStrictlyRowDiagDominant.linfty_opNorm_symmetricGaussSeidelMatrix_le {A : Matrix I I K}
    (hA : A.IsStrictlyRowDiagDominant) :
    ‖A.symmetricGaussSeidelMatrix‖ ≤ ‖A.gaussSeidelMatrix‖ := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [Subsingleton.elim A.symmetricGaussSeidelMatrix 0,
      Subsingleton.elim A.gaussSeidelMatrix 0]
  · rw [symmetricGaussSeidelMatrix_def]
    exact (linfty_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hA.linfty_opNorm_backwardGaussSeidelMatrix_lt_one.le)

/-- **Symmetric Gauss–Seidel `ℓ_∞` strict contraction**: on `[Nonempty I]` with a linear order,
strict row diagonal dominance implies `‖A.symmetricGaussSeidelMatrix‖ < 1`. -/
theorem IsStrictlyRowDiagDominant.linfty_opNorm_symmetricGaussSeidelMatrix_lt_one [Nonempty I]
    {A : Matrix I I K} (hA : A.IsStrictlyRowDiagDominant) :
    ‖A.symmetricGaussSeidelMatrix‖ < 1 :=
  hA.linfty_opNorm_symmetricGaussSeidelMatrix_le.trans_lt hA.linfty_opNorm_gaussSeidelMatrix_lt_one

end OperatorNorm

private lemma tendsto_forwardGaussSeidelStep_of_spectralRadius {A : Matrix I I ℂ}
    (hdiag : ∀ i : I, A i i ≠ 0) (hA : IsUnit A)
    (hrho : spectralRadius ℂ A.gaussSeidelMatrix < 1) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (A.forwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  rw [show A.forwardGaussSeidelStep b =
    splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b from
    funext fun x ↦ forwardGaussSeidelStep_eq_splittingStep hdiag b x]
  refine (forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    (isMatrixSplitting_gaussSeidel hdiag) hA).mpr ?_ b x₀
  rwa [← gaussSeidelMatrix_eq_splittingIterMatrix]

private lemma tendsto_forwardGaussSeidelStep_of_spectralRadius_real {A : Matrix I I ℝ}
    (hdiag : ∀ i : I, A i i ≠ 0) (hA : IsUnit A)
    (hrho : spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal) < 1) (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.forwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  rw [show A.forwardGaussSeidelStep b =
    splittingStep (A.diagPart - A.strictLowerNegPart) A.strictUpperNegPart b from
    funext fun x ↦ forwardGaussSeidelStep_eq_splittingStep hdiag b x]
  refine (forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one_real
    (isMatrixSplitting_gaussSeidel hdiag) hA).mpr ?_ b x₀
  rwa [← gaussSeidelMatrix_eq_splittingIterMatrix]

private lemma tendsto_backwardGaussSeidelStep_of_spectralRadius {A : Matrix I I ℂ}
    (hdiag : ∀ i : I, A i i ≠ 0) (hA : IsUnit A)
    (hrho : spectralRadius ℂ A.backwardGaussSeidelMatrix < 1) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (A.backwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  rw [show A.backwardGaussSeidelStep b =
    splittingStep (A.diagPart - A.strictUpperNegPart) A.strictLowerNegPart b from
    funext fun x ↦ backwardGaussSeidelStep_eq_splittingStep hdiag b x]
  refine (forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    (isMatrixSplitting_backwardGaussSeidel hdiag) hA).mpr ?_ b x₀
  rwa [← backwardGaussSeidelMatrix_eq_splittingIterMatrix]

private lemma tendsto_backwardGaussSeidelStep_of_spectralRadius_real {A : Matrix I I ℝ}
    (hdiag : ∀ i : I, A i i ≠ 0) (hA : IsUnit A)
    (hrho : spectralRadius ℂ (A.backwardGaussSeidelMatrix.map Complex.ofReal) < 1) (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.backwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  rw [show A.backwardGaussSeidelStep b =
    splittingStep (A.diagPart - A.strictUpperNegPart) A.strictLowerNegPart b from
    funext fun x ↦ backwardGaussSeidelStep_eq_splittingStep hdiag b x]
  refine (forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one_real
    (isMatrixSplitting_backwardGaussSeidel hdiag) hA).mpr ?_ b x₀
  rwa [← backwardGaussSeidelMatrix_eq_splittingIterMatrix]

private lemma tendsto_symmetricGaussSeidelStep_of_spectralRadius {A : Matrix I I ℂ}
    (hdiag : ∀ i : I, A i i ≠ 0) (hA : IsUnit A)
    (hrho : spectralRadius ℂ A.symmetricGaussSeidelMatrix < 1) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (A.symmetricGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  rw [show A.symmetricGaussSeidelStep b = splittingStep A.sgsM A.sgsN b from
    funext fun x ↦ symmetricGaussSeidelStep_eq_splittingStep hdiag b x]
  refine (forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    (isMatrixSplitting_symmetricGaussSeidel hdiag) hA).mpr ?_ b x₀
  rwa [splittingIterMatrix_symmetricGaussSeidel hdiag]

private lemma tendsto_symmetricGaussSeidelStep_of_spectralRadius_real {A : Matrix I I ℝ}
    (hdiag : ∀ i : I, A i i ≠ 0) (hA : IsUnit A)
    (hrho : spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) < 1) (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.symmetricGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  rw [show A.symmetricGaussSeidelStep b = splittingStep A.sgsM A.sgsN b from
    funext fun x ↦ symmetricGaussSeidelStep_eq_splittingStep hdiag b x]
  refine (forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one_real
    (isMatrixSplitting_symmetricGaussSeidel hdiag) hA).mpr ?_ b x₀
  rwa [splittingIterMatrix_symmetricGaussSeidel hdiag]

section RowDiagDominantConvergence

/-- Under strict row diagonal dominance over `ℂ`, `spectralRadius ℂ A.gaussSeidelMatrix < 1`. -/
theorem IsStrictlyRowDiagDominant.spectralRadius_gaussSeidelMatrix_lt_one {A : Matrix I I ℂ}
    (hA : A.IsStrictlyRowDiagDominant) : spectralRadius ℂ A.gaussSeidelMatrix < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · open scoped Matrix.Norms.Operator in
    exact spectralRadius_lt_one_of_linfty_opNorm_lt_one hA.linfty_opNorm_gaussSeidelMatrix_lt_one

/-- Under strict row diagonal dominance over `ℂ`,
`spectralRadius ℂ A.backwardGaussSeidelMatrix < 1`. -/
theorem IsStrictlyRowDiagDominant.spectralRadius_backwardGaussSeidelMatrix_lt_one {A : Matrix I I ℂ}
    (hA : A.IsStrictlyRowDiagDominant) : spectralRadius ℂ A.backwardGaussSeidelMatrix < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · open scoped Matrix.Norms.Operator in
    exact spectralRadius_lt_one_of_linfty_opNorm_lt_one
      hA.linfty_opNorm_backwardGaussSeidelMatrix_lt_one

/-- Under strict row diagonal dominance over `ℂ`,
`spectralRadius ℂ A.symmetricGaussSeidelMatrix < 1`. -/
theorem IsStrictlyRowDiagDominant.spectralRadius_symmetricGaussSeidelMatrix_lt_one
    {A : Matrix I I ℂ} (hA : A.IsStrictlyRowDiagDominant) :
    spectralRadius ℂ A.symmetricGaussSeidelMatrix < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · open scoped Matrix.Norms.Operator in
    exact spectralRadius_lt_one_of_linfty_opNorm_lt_one
      hA.linfty_opNorm_symmetricGaussSeidelMatrix_lt_one

/-- Under strict row diagonal dominance over `ℝ`,
`spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal) < 1`. -/
theorem IsStrictlyRowDiagDominant.spectralRadius_ofReal_gaussSeidel_lt_one {A : Matrix I I ℝ}
    (hA : A.IsStrictlyRowDiagDominant) :
    spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · open scoped Matrix.Norms.Operator in
    exact spectralRadius_map_ofReal_lt_one_of_linfty_opNorm_lt_one
      hA.linfty_opNorm_gaussSeidelMatrix_lt_one

/-- Under strict row diagonal dominance over `ℝ`,
`spectralRadius ℂ (A.backwardGaussSeidelMatrix.map Complex.ofReal) < 1`. -/
theorem IsStrictlyRowDiagDominant.spectralRadius_ofReal_backwardGaussSeidel_lt_one
    {A : Matrix I I ℝ} (hA : A.IsStrictlyRowDiagDominant) :
    spectralRadius ℂ (A.backwardGaussSeidelMatrix.map Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · open scoped Matrix.Norms.Operator in
    exact spectralRadius_map_ofReal_lt_one_of_linfty_opNorm_lt_one
      hA.linfty_opNorm_backwardGaussSeidelMatrix_lt_one

/-- Under strict row diagonal dominance over `ℝ`,
`spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) < 1`. -/
theorem IsStrictlyRowDiagDominant.spectralRadius_ofReal_sgs_lt_one {A : Matrix I I ℝ}
    (hA : A.IsStrictlyRowDiagDominant) :
    spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) < 1 := by
  rcases isEmpty_or_nonempty I with hEmpty | hNonempty
  · simp [spectralRadius_of_subsingleton]
  · open scoped Matrix.Norms.Operator in
    exact spectralRadius_map_ofReal_lt_one_of_linfty_opNorm_lt_one
      hA.linfty_opNorm_symmetricGaussSeidelMatrix_lt_one

/-- Global forward Gauss–Seidel iterate convergence for strictly row diagonally dominant complex
matrices. -/
theorem IsStrictlyRowDiagDominant.tendsto_forwardGaussSeidelStep {A : Matrix I I ℂ}
    (hA : A.IsStrictlyRowDiagDominant) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (A.forwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_forwardGaussSeidelStep_of_spectralRadius hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_gaussSeidelMatrix_lt_one b x₀

/-- Global forward Gauss–Seidel iterate convergence for strictly row diagonally dominant real
matrices. -/
theorem IsStrictlyRowDiagDominant.tendsto_forwardGaussSeidelStep_real {A : Matrix I I ℝ}
    (hA : A.IsStrictlyRowDiagDominant) (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.forwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_forwardGaussSeidelStep_of_spectralRadius_real hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_ofReal_gaussSeidel_lt_one b x₀

/-- Global backward Gauss–Seidel iterate convergence for strictly row diagonally dominant complex
matrices. -/
theorem IsStrictlyRowDiagDominant.tendsto_backwardGaussSeidelStep {A : Matrix I I ℂ}
    (hA : A.IsStrictlyRowDiagDominant) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (A.backwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_backwardGaussSeidelStep_of_spectralRadius hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_backwardGaussSeidelMatrix_lt_one b x₀

/-- Global backward Gauss–Seidel iterate convergence for strictly row diagonally dominant real
matrices. -/
theorem IsStrictlyRowDiagDominant.tendsto_backwardGaussSeidelStep_real {A : Matrix I I ℝ}
    (hA : A.IsStrictlyRowDiagDominant) (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.backwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_backwardGaussSeidelStep_of_spectralRadius_real hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_ofReal_backwardGaussSeidel_lt_one b x₀

/-- Global symmetric Gauss–Seidel iterate convergence for strictly row diagonally dominant complex
matrices. -/
theorem IsStrictlyRowDiagDominant.tendsto_symmetricGaussSeidelStep {A : Matrix I I ℂ}
    (hA : A.IsStrictlyRowDiagDominant) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (A.symmetricGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_symmetricGaussSeidelStep_of_spectralRadius hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_symmetricGaussSeidelMatrix_lt_one b x₀

/-- Global symmetric Gauss–Seidel iterate convergence for strictly row diagonally dominant real
matrices. -/
theorem IsStrictlyRowDiagDominant.tendsto_symmetricGaussSeidelStep_real {A : Matrix I I ℝ}
    (hA : A.IsStrictlyRowDiagDominant) (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.symmetricGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_symmetricGaussSeidelStep_of_spectralRadius_real hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_ofReal_sgs_lt_one b x₀

end RowDiagDominantConvergence

end DiagDominantBounds

/-! ### 2. Transpose `charpoly` duality and strict column diagonal dominance -/

section TransposeAndColDiagDominance

private lemma diagPart_transpose_eq {I R : Type*} [DecidableEq I] [Zero R] (A : Matrix I I R) :
    Aᵀ.diagPart = A.diagPart := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma diagPart_transpose_self {I R : Type*} [DecidableEq I] [Zero R] (A : Matrix I I R) :
    A.diagPartᵀ = A.diagPart := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma strictLowerNegPart_transpose {I R : Type*} [LinearOrder I] [Neg R] [Zero R]
    (A : Matrix I I R) : Aᵀ.strictLowerNegPart = (A.strictUpperNegPart)ᵀ := by
  ext i j; by_cases h : j < i <;> simp [strictLowerNegPart_apply, strictUpperNegPart_apply, h]

private lemma strictUpperNegPart_transpose {I R : Type*} [LinearOrder I] [Neg R] [Zero R]
    (A : Matrix I I R) : Aᵀ.strictUpperNegPart = (A.strictLowerNegPart)ᵀ := by
  ext i j; by_cases h : i < j <;> simp [strictLowerNegPart_apply, strictUpperNegPart_apply, h]

private lemma sgsM_transpose {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (A : Matrix I I R) : Aᵀ.sgsM = A.sgsMᵀ := by
  rw [sgsM_def, sgsM_def, diagPart_transpose_eq, strictLowerNegPart_transpose,
    strictUpperNegPart_transpose]
  nth_rw 1 [← diagPart_transpose_self A]; nth_rw 2 [← diagPart_transpose_self A]
  nth_rw 3 [← diagPart_transpose_self A]
  rw [← transpose_sub, ← transpose_sub, ← transpose_nonsing_inv, ← transpose_mul,
    ← transpose_mul, Matrix.mul_assoc]

private lemma sgsN_transpose {I R : Type*} [Fintype I] [LinearOrder I] [CommRing R]
    (A : Matrix I I R) : Aᵀ.sgsN = A.sgsNᵀ := by
  rw [sgsN_def, sgsN_def, diagPart_transpose_eq, strictLowerNegPart_transpose,
    strictUpperNegPart_transpose]
  nth_rw 1 [← diagPart_transpose_self A]
  rw [← transpose_nonsing_inv, ← transpose_mul, ← transpose_mul, Matrix.mul_assoc]

/-- **Transpose duality for Gauss–Seidel**: `(Aᵀ.backwardGaussSeidelMatrix).charpoly =
A.gaussSeidelMatrix.charpoly`. -/
theorem charpoly_backwardGaussSeidelMatrix_transpose {I R : Type*} [Fintype I] [LinearOrder I]
    [CommRing R] (A : Matrix I I R) :
    Aᵀ.backwardGaussSeidelMatrix.charpoly = A.gaussSeidelMatrix.charpoly := by
  have heq : Aᵀ.backwardGaussSeidelMatrix =
      (A.strictUpperNegPart * (A.diagPart - A.strictLowerNegPart)⁻¹)ᵀ := by
    rw [backwardGaussSeidelMatrix_def, diagPart_transpose_eq, strictUpperNegPart_transpose,
      strictLowerNegPart_transpose]
    nth_rw 1 [← diagPart_transpose_self A]
    rw [← transpose_sub, ← transpose_nonsing_inv, ← transpose_mul]
  rw [heq, charpoly_transpose, charpoly_mul_comm, gaussSeidelMatrix_def]

/-- **Transpose duality (forward/backward)**: `(Aᵀ.gaussSeidelMatrix).charpoly =
A.backwardGaussSeidelMatrix.charpoly`. -/
theorem charpoly_gaussSeidelMatrix_transpose {I R : Type*} [Fintype I] [LinearOrder I]
    [CommRing R] (A : Matrix I I R) :
    Aᵀ.gaussSeidelMatrix.charpoly = A.backwardGaussSeidelMatrix.charpoly := by
  simpa using (charpoly_backwardGaussSeidelMatrix_transpose Aᵀ).symm

/-- **Transpose duality for symmetric Gauss–Seidel**:
`(Aᵀ.symmetricGaussSeidelMatrix).charpoly = A.symmetricGaussSeidelMatrix.charpoly`. -/
theorem charpoly_symmetricGaussSeidelMatrix_transpose {I R : Type*} [Fintype I] [LinearOrder I]
    [CommRing R] (A : Matrix I I R) :
    Aᵀ.symmetricGaussSeidelMatrix.charpoly = A.symmetricGaussSeidelMatrix.charpoly := by
  by_cases h : IsUnit (∏ i : I, A i i)
  · have hAt : IsUnit (∏ i : I, Aᵀ i i) := by simpa using h
    rw [← sgsM_inv_mul_sgsN hAt, ← sgsM_inv_mul_sgsN h, sgsM_transpose, sgsN_transpose,
      ← transpose_nonsing_inv, ← transpose_mul, charpoly_transpose, charpoly_mul_comm]
  · have hnotL : ¬ IsUnit (A.diagPart - A.strictLowerNegPart).det := by
      rwa [det_diagPart_sub_strictLowerNegPart]
    have hnotU : ¬ IsUnit (Aᵀ.diagPart - Aᵀ.strictUpperNegPart).det := by
      rw [det_diagPart_sub_strictUpperNegPart]; simpa using h
    rw [symmetricGaussSeidelMatrix_eq_mul_inv, symmetricGaussSeidelMatrix_eq_mul_inv,
      nonsing_inv_apply_not_isUnit _ hnotL, nonsing_inv_apply_not_isUnit _ hnotU]
    simp

private lemma spectralRadius_eq_of_charpoly_eq {I : Type*} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℂ} (h : X.charpoly = Y.charpoly) :
    spectralRadius ℂ X = spectralRadius ℂ Y := by
  have hspec : spectrum ℂ X = spectrum ℂ Y := by
    ext μ; simp only [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, h]
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

private lemma spectralRadius_ofReal_eq_of_charpoly_eq {I : Type*} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℝ} (h : X.charpoly = Y.charpoly) :
    spectralRadius ℂ (X.map Complex.ofReal) = spectralRadius ℂ (Y.map Complex.ofReal) := by
  refine spectralRadius_eq_of_charpoly_eq ?_
  change (X.map (Complex.ofRealHom : ℝ →+* ℂ)).charpoly =
    (Y.map (Complex.ofRealHom : ℝ →+* ℂ)).charpoly
  rw [charpoly_map, charpoly_map, h]

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Under strict column diagonal dominance over `ℂ`, `spectralRadius ℂ A.gaussSeidelMatrix < 1`. -/
theorem IsStrictlyColDiagDominant.spectralRadius_gaussSeidelMatrix_lt_one {A : Matrix I I ℂ}
    (hA : A.IsStrictlyColDiagDominant) : spectralRadius ℂ A.gaussSeidelMatrix < 1 := by
  rw [← spectralRadius_eq_of_charpoly_eq (charpoly_backwardGaussSeidelMatrix_transpose A)]
  exact
    (isStrictlyColDiagDominant_iff_transpose.mp hA).spectralRadius_backwardGaussSeidelMatrix_lt_one

/-- Under strict column diagonal dominance over `ℂ`,
`spectralRadius ℂ A.backwardGaussSeidelMatrix < 1`. -/
theorem IsStrictlyColDiagDominant.spectralRadius_backwardGaussSeidelMatrix_lt_one {A : Matrix I I ℂ}
    (hA : A.IsStrictlyColDiagDominant) : spectralRadius ℂ A.backwardGaussSeidelMatrix < 1 := by
  rw [← spectralRadius_eq_of_charpoly_eq (charpoly_gaussSeidelMatrix_transpose A)]
  exact (isStrictlyColDiagDominant_iff_transpose.mp hA).spectralRadius_gaussSeidelMatrix_lt_one

/-- Under strict column diagonal dominance over `ℂ`,
`spectralRadius ℂ A.symmetricGaussSeidelMatrix < 1`. -/
theorem IsStrictlyColDiagDominant.spectralRadius_symmetricGaussSeidelMatrix_lt_one
    {A : Matrix I I ℂ} (hA : A.IsStrictlyColDiagDominant) :
    spectralRadius ℂ A.symmetricGaussSeidelMatrix < 1 := by
  rw [← spectralRadius_eq_of_charpoly_eq (charpoly_symmetricGaussSeidelMatrix_transpose A)]
  exact
    (isStrictlyColDiagDominant_iff_transpose.mp hA).spectralRadius_symmetricGaussSeidelMatrix_lt_one

/-- Under strict column diagonal dominance over `ℝ`,
`spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal) < 1`. -/
theorem IsStrictlyColDiagDominant.spectralRadius_ofReal_gaussSeidel_lt_one {A : Matrix I I ℝ}
    (hA : A.IsStrictlyColDiagDominant) :
    spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal) < 1 := by
  rw [← spectralRadius_ofReal_eq_of_charpoly_eq (charpoly_backwardGaussSeidelMatrix_transpose A)]
  exact
    (isStrictlyColDiagDominant_iff_transpose.mp hA).spectralRadius_ofReal_backwardGaussSeidel_lt_one

/-- Under strict column diagonal dominance over `ℝ`,
`spectralRadius ℂ (A.backwardGaussSeidelMatrix.map Complex.ofReal) < 1`. -/
theorem IsStrictlyColDiagDominant.spectralRadius_ofReal_backwardGaussSeidel_lt_one
    {A : Matrix I I ℝ} (hA : A.IsStrictlyColDiagDominant) :
    spectralRadius ℂ (A.backwardGaussSeidelMatrix.map Complex.ofReal) < 1 := by
  rw [← spectralRadius_ofReal_eq_of_charpoly_eq (charpoly_gaussSeidelMatrix_transpose A)]
  exact (isStrictlyColDiagDominant_iff_transpose.mp hA).spectralRadius_ofReal_gaussSeidel_lt_one

/-- Under strict column diagonal dominance over `ℝ`,
`spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) < 1`. -/
theorem IsStrictlyColDiagDominant.spectralRadius_ofReal_sgs_lt_one {A : Matrix I I ℝ}
    (hA : A.IsStrictlyColDiagDominant) :
    spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) < 1 := by
  rw [← spectralRadius_ofReal_eq_of_charpoly_eq (charpoly_symmetricGaussSeidelMatrix_transpose A)]
  exact (isStrictlyColDiagDominant_iff_transpose.mp hA).spectralRadius_ofReal_sgs_lt_one

/-- Global forward Gauss–Seidel iterate convergence for strictly column diagonally dominant complex
matrices. -/
theorem IsStrictlyColDiagDominant.tendsto_forwardGaussSeidelStep {A : Matrix I I ℂ}
    (hA : A.IsStrictlyColDiagDominant) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (A.forwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_forwardGaussSeidelStep_of_spectralRadius hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_gaussSeidelMatrix_lt_one b x₀

/-- Global forward Gauss–Seidel iterate convergence for strictly column diagonally dominant real
matrices. -/
theorem IsStrictlyColDiagDominant.tendsto_forwardGaussSeidelStep_real {A : Matrix I I ℝ}
    (hA : A.IsStrictlyColDiagDominant) (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.forwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_forwardGaussSeidelStep_of_spectralRadius_real hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_ofReal_gaussSeidel_lt_one b x₀

/-- Global backward Gauss–Seidel iterate convergence for strictly column diagonally dominant complex
matrices. -/
theorem IsStrictlyColDiagDominant.tendsto_backwardGaussSeidelStep {A : Matrix I I ℂ}
    (hA : A.IsStrictlyColDiagDominant) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (A.backwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_backwardGaussSeidelStep_of_spectralRadius hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_backwardGaussSeidelMatrix_lt_one b x₀

/-- Global backward Gauss–Seidel iterate convergence for strictly column diagonally dominant real
matrices. -/
theorem IsStrictlyColDiagDominant.tendsto_backwardGaussSeidelStep_real {A : Matrix I I ℝ}
    (hA : A.IsStrictlyColDiagDominant) (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.backwardGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_backwardGaussSeidelStep_of_spectralRadius_real hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_ofReal_backwardGaussSeidel_lt_one b x₀

/-- Global symmetric Gauss–Seidel iterate convergence for strictly column diagonally dominant
complex matrices. -/
theorem IsStrictlyColDiagDominant.tendsto_symmetricGaussSeidelStep {A : Matrix I I ℂ}
    (hA : A.IsStrictlyColDiagDominant) (b x₀ : I → ℂ) :
    Tendsto (fun k : ℕ ↦ (A.symmetricGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_symmetricGaussSeidelStep_of_spectralRadius hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_symmetricGaussSeidelMatrix_lt_one b x₀

/-- Global symmetric Gauss–Seidel iterate convergence for strictly column diagonally dominant real
matrices. -/
theorem IsStrictlyColDiagDominant.tendsto_symmetricGaussSeidelStep_real {A : Matrix I I ℝ}
    (hA : A.IsStrictlyColDiagDominant) (b x₀ : I → ℝ) :
    Tendsto (fun k : ℕ ↦ (A.symmetricGaussSeidelStep b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) :=
  tendsto_symmetricGaussSeidelStep_of_spectralRadius_real hA.diag_ne_zero hA.isUnit
    hA.spectralRadius_ofReal_sgs_lt_one b x₀

end TransposeAndColDiagDominance

/-! ### 3. Dimension-2 identity, Hermitian `P`-regularity, and `Fin 3` witnesses -/

section FinTwoAndHermitian

/-- In dimension `2`, for any `A : Matrix (Fin 2) (Fin 2) K` with `A 0 0 ≠ 0` and `A 1 1 ≠ 0`,
`A.symmetricGaussSeidelMatrix.charpoly = A.gaussSeidelMatrix.charpoly`. -/
theorem charpoly_symmetricGaussSeidelMatrix_fin_two {K : Type*} [Field K]
    {A : Matrix (Fin 2) (Fin 2) K} (h0 : A 0 0 ≠ 0) (h1 : A 1 1 ≠ 0) :
    A.symmetricGaussSeidelMatrix.charpoly = A.gaussSeidelMatrix.charpoly := by
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  let invDL : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a⁻¹, 0], ![-c * a⁻¹ * d⁻¹, d⁻¹]]
  let invDU : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a⁻¹, -b * a⁻¹ * d⁻¹], ![0, d⁻¹]]
  have hDL : (A.diagPart - A.strictLowerNegPart)⁻¹ = invDL := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invDL, a, c, d, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    field_simp [h0, h1]; ring
  have hDU : (A.diagPart - A.strictUpperNegPart)⁻¹ = invDU := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [invDU, a, b, d, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    field_simp [h0, h1]; ring
  have hGS_cols : A.gaussSeidelMatrix 0 0 = 0 ∧ A.gaussSeidelMatrix 1 0 = 0 ∧
      A.gaussSeidelMatrix 1 1 = b * c * a⁻¹ * d⁻¹ := by
    rw [gaussSeidelMatrix_def, hDL]
    refine ⟨?_, ?_, ?_⟩ <;> simp [invDL, a, b, c, d, Matrix.mul_apply]
    ring
  have hSGS_cols : A.symmetricGaussSeidelMatrix 0 0 = 0 ∧
      A.symmetricGaussSeidelMatrix 1 0 = 0 ∧
      A.symmetricGaussSeidelMatrix 1 1 = b * c * a⁻¹ * d⁻¹ := by
    rw [symmetricGaussSeidelMatrix_def, backwardGaussSeidelMatrix_def, gaussSeidelMatrix_def,
      hDU, hDL]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [invDU, invDL, a, b, c, d, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two]
    ring
  rw [charpoly, charpoly, charmatrix, charmatrix, det_fin_two, det_fin_two]
  simp [hGS_cols.1, hGS_cols.2.1, hGS_cols.2.2, hSGS_cols.1, hSGS_cols.2.1, hSGS_cols.2.2]

/-- In dimension `2`, for `A : Matrix (Fin 2) (Fin 2) ℂ` with `A 0 0 ≠ 0` and `A 1 1 ≠ 0`,
`spectralRadius ℂ A.symmetricGaussSeidelMatrix = spectralRadius ℂ A.gaussSeidelMatrix`. -/
theorem spectralRadius_symmetricGaussSeidelMatrix_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h0 : A 0 0 ≠ 0) (h1 : A 1 1 ≠ 0) :
    spectralRadius ℂ A.symmetricGaussSeidelMatrix = spectralRadius ℂ A.gaussSeidelMatrix :=
  spectralRadius_eq_of_charpoly_eq (charpoly_symmetricGaussSeidelMatrix_fin_two h0 h1)

/-- Real `Fin 2` spectral-radius coincidence of symmetric and forward Gauss–Seidel. -/
theorem spectralRadius_ofReal_symmetricGaussSeidelMatrix_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h0 : A 0 0 ≠ 0) (h1 : A 1 1 ≠ 0) :
    spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) =
      spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal) :=
  spectralRadius_ofReal_eq_of_charpoly_eq (charpoly_symmetricGaussSeidelMatrix_fin_two h0 h1)

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- **`P`-regularity of Hermitian positive-definite SGS splittings**: if `A : Matrix I I ℂ` is
Hermitian and positive definite, then `(A.sgsM, A.sgsN)` is a `P`-regular splitting of `A`. -/
theorem IsHermitian.isPRegularSplitting_symmetricGaussSeidel {A : Matrix I I ℂ}
    (hA : A.IsHermitian) (hpos : A.PosDef) : A.IsPRegularSplitting A.sgsM A.sgsN := by
  have hdiag : ∀ i : I, A i i ≠ 0 := fun i ↦ (hpos.diag_pos (i := i)).ne'
  have hsplit := isMatrixSplitting_symmetricGaussSeidel hdiag
  refine isPRegularSplitting_iff.mpr ⟨hsplit, ?_⟩
  have hD_inv_pos : A.diagPart⁻¹.PosDef := by
    have hD_inv_eq : A.diagPart⁻¹ = diagonal (fun i : I ↦ (A i i)⁻¹) := Matrix.inv_eq_right_inv
      (by rw [diagPart_def, diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hdiag i)]
          · simp [hij])
    rw [hD_inv_eq]
    exact PosDef.diagonal fun i ↦ by
      have hi := hpos.diag_pos (i := i)
      rw [RCLike.pos_iff] at hi ⊢
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.inv_re, Complex.inv_im]
      exact ⟨div_pos hi.1 (Complex.normSq_pos.mpr (hdiag i)),
        by simp [Or.inl (by simpa using hi.2)]⟩
  have hM_herm : A.sgsMᴴ = A.sgsM := by
    rw [sgsM_def, conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_sub,
      ← diagPart_conjTranspose, ← strictUpperNegPart_conjTranspose,
      ← strictLowerNegPart_conjTranspose, conjTranspose_nonsing_inv, ← diagPart_conjTranspose,
      hA.eq, Matrix.mul_assoc]
  have hN_psd : A.sgsN.PosSemidef := by
    rw [show A.sgsN = A.strictLowerNegPart * A.diagPart⁻¹ * A.strictLowerNegPartᴴ by
      rw [sgsN_def, ← strictUpperNegPart_conjTranspose, hA.eq]]
    exact hD_inv_pos.posSemidef.mul_mul_conjTranspose_same A.strictLowerNegPart
  have hM_eq : A.sgsM = A + A.sgsN := eq_add_of_sub_eq hsplit.eq_sub.symm
  rw [hM_herm, hM_eq, add_assoc]
  exact hpos.add_posSemidef (hN_psd.add hN_psd)

/-- **Hermitian positive-definite SGS convergence**: for Hermitian `A : Matrix I I ℂ` with
`A.PosDef`, `spectralRadius ℂ A.symmetricGaussSeidelMatrix < 1`. -/
theorem IsHermitian.spectralRadius_symmetricGaussSeidelMatrix_lt_one_of_posDef {A : Matrix I I ℂ}
    (hA : A.IsHermitian) (hpos : A.PosDef) :
    spectralRadius ℂ A.symmetricGaussSeidelMatrix < 1 := by
  have hdiag : ∀ i : I, A i i ≠ 0 := fun i ↦ (hpos.diag_pos (i := i)).ne'
  rw [← splittingIterMatrix_symmetricGaussSeidel hdiag]
  exact (hA.posDef_iff_spectralRadius_splittingIterMatrix_lt_one
    (hA.isPRegularSplitting_symmetricGaussSeidel hpos)).mp hpos

end FinTwoAndHermitian

section Witnesses

/-- Positive `Fin 3` witness: `Matrix.of ![![3, -1, 0], ![-1, 3, -1], ![0, -1, 3]]` is SPD and
strictly row and column diagonally dominant, with `ρ(G_GS) < 1` and `ρ(G_SGS) < 1`. -/
theorem isStrictlyDiagDominant_and_posDef_sgs_threeByThree :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(3 : ℝ), -1, 0], ![-1, 3, -1], ![0, -1, 3]]
    A.IsStrictlyRowDiagDominant ∧ A.IsStrictlyColDiagDominant ∧ A.PosDef ∧
      spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal) < 1 ∧
      spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) < 1 := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(3 : ℝ), -1, 0], ![-1, 3, -1], ![0, -1, 3]]
  have hH : A.IsHermitian := IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [A]
  have hrow : A.IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i
    · simp [A, offDiagRowSum_def, Fin.sum_univ_three]
    · simp [A, offDiagRowSum_def, Fin.sum_univ_three]; norm_num
    · simp [A, offDiagRowSum_def, Fin.sum_univ_three]
  have hcol : A.IsStrictlyColDiagDominant := hH.isStrictlyColDiagDominant_iff.mpr hrow
  have hdiag : ∀ i : Fin 3, 0 ≤ RCLike.re (A i i) := fun i ↦ by fin_cases i <;> norm_num [A]
  exact ⟨hrow, hcol, hH.posDef_of_isStrictlyRowDiagDominant hdiag hrow,
    hrow.spectralRadius_ofReal_gaussSeidel_lt_one, hrow.spectralRadius_ofReal_sgs_lt_one⟩

/-- Sharpness counterexample on `Fin 3`: `Matrix.of ![![4, 2, 0], ![1, 4, 2], ![0, -1, 4]]` is
both strictly row and strictly column diagonally dominant, yet `G_GS ^ 3 = 0` (`ρ(G_GS) = 0`)
while `trace G_SGS = -1 / 64 ≠ 0` (`0 < ρ(G_SGS)`), strictly refuting `ρ(G_SGS) ≤ ρ(G_GS)`. -/
theorem isStrictlyDiagDominant_gaussSeidel_lt_sgs_threeByThree :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(4 : ℝ), 2, 0], ![1, 4, 2], ![0, -1, 4]]
    A.IsStrictlyRowDiagDominant ∧ A.IsStrictlyColDiagDominant ∧
      A.gaussSeidelMatrix ^ 3 = 0 ∧
      spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal) = 0 ∧
      A.symmetricGaussSeidelMatrix.trace = -1 / 64 ∧
      0 < spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) ∧
      ¬ (spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) ≤
        spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal)) := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(4 : ℝ), 2, 0], ![1, 4, 2], ![0, -1, 4]]
  have hrow : A.IsStrictlyRowDiagDominant := fun i ↦ by
    fin_cases i <;> simp [A, offDiagRowSum_def, Fin.sum_univ_three] <;> norm_num
  have hcol : A.IsStrictlyColDiagDominant := fun j ↦ by
    fin_cases j <;> simp [A, offDiagColSum_def, Fin.sum_univ_three] <;> norm_num
  let invDL : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 / 4 : ℝ), 0, 0], ![-1 / 16, 1 / 4, 0], ![-1 / 64, 1 / 16, 1 / 4]]
  let invDU : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 / 4 : ℝ), -1 / 8, 1 / 16], ![0, 1 / 4, -1 / 8], ![0, 0, 1 / 4]]
  have hDL : (A.diagPart - A.strictLowerNegPart)⁻¹ = invDL := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, invDL, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hDU : (A.diagPart - A.strictUpperNegPart)⁻¹ = invDU := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, invDU, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  let gsMat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(0 : ℝ), -1 / 2, 0], ![0, 1 / 8, -1 / 2], ![0, 1 / 32, -1 / 8]]
  let bgsMat : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![(1 / 8 : ℝ), 1 / 16, 0], ![-1 / 4, -1 / 8, 0], ![0, 1 / 4, 0]]
  have hGS : A.gaussSeidelMatrix = gsMat := by
    rw [gaussSeidelMatrix_def, hDL]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, invDL, gsMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hBGS : A.backwardGaussSeidelMatrix = bgsMat := by
    rw [backwardGaussSeidelMatrix_def, hDU]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, invDU, bgsMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hGS_pow : A.gaussSeidelMatrix ^ 3 = 0 := by
    rw [hGS]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_succ, gsMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hGS_rad : spectralRadius ℂ (A.gaussSeidelMatrix.map Complex.ofReal) = 0 := by
    refine spectralRadius_eq_zero_of_pow_eq_zero (k := 3) (by norm_num) ?_
    change Complex.ofRealHom.mapMatrix A.gaussSeidelMatrix ^ 3 = 0
    rw [← map_pow, hGS_pow, map_zero]
  have hSGS_tr : A.symmetricGaussSeidelMatrix.trace = -1 / 64 := by
    rw [symmetricGaussSeidelMatrix_def, hBGS, hGS]
    simp [Matrix.trace, bgsMat, gsMat, Fin.sum_univ_three]
    norm_num
  have hSGS_pos : 0 < spectralRadius ℂ (A.symmetricGaussSeidelMatrix.map Complex.ofReal) := by
    refine pos_spectralRadius_of_trace_ne_zero ?_
    have htrC : (A.symmetricGaussSeidelMatrix.map Complex.ofReal).trace =
        (A.symmetricGaussSeidelMatrix.trace : ℂ) := by simp [Matrix.trace]
    rw [htrC, hSGS_tr]; norm_num
  refine ⟨hrow, hcol, hGS_pow, hGS_rad, hSGS_tr, hSGS_pos, ?_⟩
  rw [hGS_rad]
  exact hSGS_pos.not_ge

end Witnesses

end Matrix
