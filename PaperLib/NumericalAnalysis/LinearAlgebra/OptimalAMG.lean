module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Falgout–Vassilevski–Zikatanov Two-Grid Identity and Optimal AMG Interpolation

For Hermitian positive-definite matrices $A, \widetilde{M} \in M_{I \times I}(\mathbb{K})$ over
`[RCLike 𝕜]`, this module defines the $A$-energy operator norm $\|E\|_A$, the two-metric algebraic
multigrid (AMG) approximation measure $\kappa(A, \widetilde{M}, P, v)$ and its supremum $K(P)$,
and the normalized pencil matrix $H_{\mathrm{pen}}(A, \widetilde{M}) =
\widetilde{M}^{-1/2} A \widetilde{M}^{-1/2}$. It establishes the $C^*$-adjoint symmetrized smoother
identities, the exact Falgout–Vassilevski–Zikatanov identity
$\|E_c(P^*, A, P)(I - \widetilde{M}^{-1} A)E_c(P^*, A, P)\|_A = 1 - K(P)^{-1}$, the
Brannick–Courant–Fischer lower bound $K(P) \ge \lambda_{n_c + 1}^{-1}$ with sharp attainment on
minimal generalized eigenspaces, and a concrete $2 \times 1$ optimal-versus-suboptimal witness.

## Main declarations

- `Matrix.energyOpNorm`, `Matrix.amgApproxMeasure`, `Matrix.amgApproxSup`, `Matrix.amgPencilMatrix`,
  `Matrix.isHermitian_amgPencilMatrix`, `Matrix.posDef_amgPencilMatrix`,
  `Matrix.amgOptimalProlongation`.
- `Matrix.energyNorm_toEuclideanLin_le_energyOpNorm_mul`, `Matrix.energyOpNorm_mul_le`,
  `Matrix.bddAbove_energyNorm_div`, `Matrix.energyOpNorm_eq_sSup`,
  `Matrix.energyOpNorm_twoGrid_eq_sq`, `Matrix.energyOpNorm_twoGrid_eq_consolidated`,
  `Matrix.energyOpNorm_twoGrid_sq_eq_consolidated`, `Matrix.bddAbove_amgApproxMeasure`,
  `Matrix.nonempty_amgApproxMeasure`, `Matrix.one_le_amgApproxSup`,
  `Matrix.energyOpNorm_amgErrorPropagation_mul_one_sub_mul_eq`.
- `Matrix.eigenvaluesInc_amgPencilMatrix_pos`, `Matrix.eigenvaluesInc_amgPencilMatrix_le_one`,
  `Matrix.exists_generalized_eigenbasis_of_isHermitian_posDef`,
  `Matrix.eq_eigenvaluesInc_amgPencilMatrix_of_conjTranspose_mul`,
  `Matrix.eq_eigenvaluesInc_amgPencilMatrix_of_mul_eq`,
  `Matrix.inv_eigenvaluesInc_amgPencilMatrix_le_amgApproxSup`,
  `Matrix.mulVec_amgOptimalProlongation_injective`, `Matrix.range_mulVecLin_amgOptimalProlongation`,
  `Matrix.amgApproxSup_eq_inv_of_range_eq`, `Matrix.isLeast_amgApproxSup`,
  `Matrix.sInf_amgApproxSup_eq`, `Matrix.energyOpNorm_optimal_amg_le`,
  `Matrix.energyOpNorm_optimal_amg_eq`, `Matrix.energyOpNorm_optimal_amg_mul_one_sub_eq`,
  `Matrix.exists_optimal_vs_suboptimal_amg_fin_two`.

## References

* Ahsan Ali, James Brannick, Karsten Kahl, Oliver A. Krzysik, Jacob B. Schroder, et al.,
  *Generalized Optimal AMG Convergence Theory for Nonsymmetric and Indefinite Problems*,
  arXiv:2401.11146 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### 1. Induced `$A$-Energy Operator Norm, AMG Approximation Measure, and Pencil Matrix -/

section SqrtHelpers
variable {I 𝕜 : Type*} [Fintype I] [RCLike 𝕜]
private lemma isHermitian_cfcSqrt
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix I I 𝕜) IsSelfAdjoint]
    (M : Matrix I I 𝕜) : (CFC.sqrt M).IsHermitian :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
private lemma isHermitian_inv_cfcSqrt [DecidableEq I] (M : Matrix I I 𝕜) :
    ((CFC.sqrt M)⁻¹).IsHermitian := (isHermitian_cfcSqrt M).inv
private lemma isUnit_cfcSqrt_of_posDef [DecidableEq I] {M : Matrix I I 𝕜} (hM : M.PosDef) :
    IsUnit (CFC.sqrt M) ∧ IsUnit (CFC.sqrt M).det := by
  have hu : IsUnit (CFC.sqrt M) := hM.isStrictlyPositive.isUnit_cfcSqrt M
  exact ⟨hu, (CFC.sqrt M).isUnit_iff_isUnit_det.mp hu⟩
private lemma conj_mul_of_isUnit_det [DecidableEq I] {S X Y : Matrix I I 𝕜} (hS : IsUnit S.det) :
    (S * X * S⁻¹) * (S * Y * S⁻¹) = S * (X * Y) * S⁻¹ := by
  calc (S * X * S⁻¹) * (S * Y * S⁻¹) = S * X * ((S⁻¹ * S) * Y) * S⁻¹ := by simp [Matrix.mul_assoc]
    _ = S * (X * Y) * S⁻¹ := by rw [nonsing_inv_mul _ hS, Matrix.one_mul]; simp [Matrix.mul_assoc]
private lemma inv_cfcSqrt_mul_self_mul_inv_cfcSqrt [DecidableEq I] {M : Matrix I I 𝕜}
    (hM : M.PosDef) : (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹ = 1 := by
  have hdet := (isUnit_cfcSqrt_of_posDef hM).2
  calc (CFC.sqrt M)⁻¹ * M * (CFC.sqrt M)⁻¹
      = ((CFC.sqrt M)⁻¹ * CFC.sqrt M) * (CFC.sqrt M * (CFC.sqrt M)⁻¹) := by
        nth_rw 2 [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hdet, mul_nonsing_inv _ hdet, Matrix.mul_one]
private lemma cfcSqrt_amgErrorPropagation_eq [DecidableEq I] {J : Type*} [Fintype J]
    [DecidableEq J] {M : Matrix I I 𝕜} (hM : M.PosDef) (P : Matrix I J 𝕜) :
    CFC.sqrt M * amgErrorPropagation Pᴴ M P * (CFC.sqrt M)⁻¹ =
      1 - (CFC.sqrt M * P * (amgCoarseMatrix Pᴴ M P)⁻¹) * (Pᴴ * CFC.sqrt M) := by
  set S := CFC.sqrt M; have hS_det : IsUnit S.det := (isUnit_cfcSqrt_of_posDef hM).2
  have hMSinv : M * S⁻¹ = S := by
    rw [← CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg, Matrix.mul_assoc,
      mul_nonsing_inv _ hS_det, mul_one]
  rw [amgErrorPropagation_def, amgCoarseCorrection_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, mul_nonsing_inv _ hS_det]
  refine congrArg₂ (· - ·) rfl ?_
  calc S * (P * (amgCoarseMatrix Pᴴ M P)⁻¹ * Pᴴ * M) * S⁻¹
      = (S * P * (amgCoarseMatrix Pᴴ M P)⁻¹) * (Pᴴ * (M * S⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = (S * P * (amgCoarseMatrix Pᴴ M P)⁻¹) * (Pᴴ * S) := by rw [hMSinv]
private lemma energyNorm_eq_norm_cfcSqrt [DecidableEq I] {A : Matrix I I 𝕜} (hA : A.PosSemidef)
    (v : EuclideanSpace 𝕜 I) : A.energyNorm v = ‖(CFC.sqrt A).toEuclideanLin v‖ := by
  have hinner : ⟪(CFC.sqrt A).toEuclideanLin v, (CFC.sqrt A).toEuclideanLin v⟫_𝕜 =
      ⟪v, A.toEuclideanLin v⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      (isHermitian_cfcSqrt A).eq]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      CFC.sqrt_mul_sqrt_self A hA.nonneg]
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hre : ‖(CFC.sqrt A).toEuclideanLin v‖ ^ 2 = RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
    simpa using congrArg RCLike.re hinner
  rw [energyNorm_def, ← hre, Real.sqrt_sq (norm_nonneg _)]
end SqrtHelpers

section Definitions
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]
/-- The $A$-energy operator norm $\|E\|_A = \|A^{1/2} E A^{-1/2}\|_{2 \to 2}$ induced on
`Matrix I I 𝕜` by conjugating `E` with `CFC.sqrt A` in the Euclidean operator norm. -/
noncomputable def energyOpNorm (A E : Matrix I I 𝕜) : ℝ :=
  ‖(CFC.sqrt A * E * (CFC.sqrt A)⁻¹).toEuclideanLin.toContinuousLinearMap‖
/-- Definitional expansion of `Matrix.energyOpNorm`. -/
theorem energyOpNorm_def (A E : Matrix I I 𝕜) :
    energyOpNorm A E =
      ‖(CFC.sqrt A * E * (CFC.sqrt A)⁻¹).toEuclideanLin.toContinuousLinearMap‖ := rfl
section L2Bridge
open scoped Matrix.Norms.L2Operator
/-- Bridge from `Matrix.energyOpNorm` to the `Matrix.Norms.L2Operator` norm. -/
theorem energyOpNorm_eq_l2_opNorm (A E : Matrix I I 𝕜) :
    energyOpNorm A E = ‖CFC.sqrt A * E * (CFC.sqrt A)⁻¹‖ := rfl
end L2Bridge
@[simp, grind =] theorem energyOpNorm_zero_right (A : Matrix I I 𝕜) : energyOpNorm A 0 = 0 := by
  simp [energyOpNorm_def]
@[simp, grind =] theorem energyOpNorm_neg (A E : Matrix I I 𝕜) :
    energyOpNorm A (-E) = energyOpNorm A E := by simp [energyOpNorm_def]
/-- The $A$-energy operator norm is always nonnegative. -/
theorem energyOpNorm_nonneg (A E : Matrix I I 𝕜) : 0 ≤ energyOpNorm A E := norm_nonneg _
/-- Scalar homogeneity $\|c \cdot E\|_A = \|c\| \|E\|_A$ of `Matrix.energyOpNorm`. -/
theorem energyOpNorm_smul (A : Matrix I I 𝕜) (c : 𝕜) (E : Matrix I I 𝕜) :
    energyOpNorm A (c • E) = ‖c‖ * energyOpNorm A E := by
  open scoped Matrix.Norms.L2Operator in
  rw [energyOpNorm_eq_l2_opNorm, energyOpNorm_eq_l2_opNorm, Matrix.mul_smul, Matrix.smul_mul,
    norm_smul]
/-- Triangle inequality $\|E_1 + E_2\|_A \le \|E_1\|_A + \|E_2\|_A$ for `Matrix.energyOpNorm`. -/
theorem energyOpNorm_add_le (A E₁ E₂ : Matrix I I 𝕜) :
    energyOpNorm A (E₁ + E₂) ≤ energyOpNorm A E₁ + energyOpNorm A E₂ := by
  open scoped Matrix.Norms.L2Operator in
  rw [energyOpNorm_eq_l2_opNorm, energyOpNorm_eq_l2_opNorm, energyOpNorm_eq_l2_opNorm,
    Matrix.mul_add, Matrix.add_mul]; exact norm_add_le _ _
/-- For positive-definite `A` on a nonempty index type `I`, the identity matrix has unit
$A$-energy operator norm. -/
theorem energyOpNorm_one [Nonempty I] {A : Matrix I I 𝕜} (hA : A.PosDef) :
    energyOpNorm A 1 = 1 := by
  open scoped Matrix.Norms.L2Operator in
  rw [energyOpNorm_eq_l2_opNorm, Matrix.mul_one,
    mul_nonsing_inv _ (isUnit_cfcSqrt_of_posDef hA).2, norm_one]
/-- The two-metric AMG approximation measure
$\kappa(A, \widetilde{M}, P, v) = \|E_c(P^*, \widetilde{M}, P) v\|_{\widetilde{M}}^2 / \|v\|_A^2$.
By totalized real division, `amgApproxMeasure A M_tilde P 0 = 0`. -/
noncomputable def amgApproxMeasure (A M_tilde : Matrix I I 𝕜) (P : Matrix I J 𝕜)
    (v : EuclideanSpace 𝕜 I) : ℝ :=
  (M_tilde.energyNorm ((amgErrorPropagation Pᴴ M_tilde P).toEuclideanLin v)) ^ 2 /
    (A.energyNorm v) ^ 2
/-- Definitional expansion of `Matrix.amgApproxMeasure`. -/
theorem amgApproxMeasure_def (A M_tilde : Matrix I I 𝕜) (P : Matrix I J 𝕜)
    (v : EuclideanSpace 𝕜 I) :
    amgApproxMeasure A M_tilde P v =
      (M_tilde.energyNorm ((amgErrorPropagation Pᴴ M_tilde P).toEuclideanLin v)) ^ 2 /
        (A.energyNorm v) ^ 2 := rfl
@[simp, grind =] theorem amgApproxMeasure_zero_vec (A M_tilde : Matrix I I 𝕜) (P : Matrix I J 𝕜) :
    amgApproxMeasure A M_tilde P 0 = 0 := by simp [amgApproxMeasure_def]
/-- The two-metric AMG approximation measure is always nonnegative. -/
theorem amgApproxMeasure_nonneg (A M_tilde : Matrix I I 𝕜) (P : Matrix I J 𝕜)
    (v : EuclideanSpace 𝕜 I) : 0 ≤ amgApproxMeasure A M_tilde P v :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)
/-- Scale invariance of `Matrix.amgApproxMeasure` under nonzero scalar multiplication when both
`A` and `M_tilde` are positive definite. -/
theorem amgApproxMeasure_smul {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef) (hM : M_tilde.PosDef)
    (P : Matrix I J 𝕜) {c : 𝕜} (hc : c ≠ 0) (v : EuclideanSpace 𝕜 I) :
    amgApproxMeasure A M_tilde P (c • v) = amgApproxMeasure A M_tilde P v := by
  rw [amgApproxMeasure_def, amgApproxMeasure_def, map_smul, M_tilde.energyNorm_smul hM,
    A.energyNorm_smul hA, mul_pow, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
/-- Supremum $K(P) = \sup_{v \ne 0} \kappa(A, \widetilde{M}, P, v)$ of the two-metric AMG
approximation measure over nonzero vectors in `EuclideanSpace 𝕜 I`. -/
noncomputable def amgApproxSup (A M_tilde : Matrix I I 𝕜) (P : Matrix I J 𝕜) : ℝ :=
  sSup {amgApproxMeasure A M_tilde P v | (v : EuclideanSpace 𝕜 I) (_ : v ≠ 0)}
/-- Definitional expansion of `Matrix.amgApproxSup`. -/
theorem amgApproxSup_def (A M_tilde : Matrix I I 𝕜) (P : Matrix I J 𝕜) :
    amgApproxSup A M_tilde P =
      sSup {amgApproxMeasure A M_tilde P v | (v : EuclideanSpace 𝕜 I) (_ : v ≠ 0)} := rfl
/-- The normalized Hermitian pencil matrix
$H_{\mathrm{pen}}(A, \widetilde{M}) = \widetilde{M}^{-1/2} A \widetilde{M}^{-1/2}$. -/
noncomputable def amgPencilMatrix (A M_tilde : Matrix I I 𝕜) : Matrix I I 𝕜 :=
  (CFC.sqrt M_tilde)⁻¹ * A * (CFC.sqrt M_tilde)⁻¹
/-- Definitional expansion of `Matrix.amgPencilMatrix`. -/
theorem amgPencilMatrix_def (A M_tilde : Matrix I I 𝕜) :
    amgPencilMatrix A M_tilde = (CFC.sqrt M_tilde)⁻¹ * A * (CFC.sqrt M_tilde)⁻¹ := rfl
/-- Whenever `A` is Hermitian, the normalized pencil matrix `amgPencilMatrix A M_tilde` is
Hermitian for any `M_tilde`. -/
theorem isHermitian_amgPencilMatrix {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (M_tilde : Matrix I I 𝕜) : (amgPencilMatrix A M_tilde).IsHermitian := by
  rw [amgPencilMatrix_def]
  simpa only [(isHermitian_inv_cfcSqrt M_tilde).eq] using
    isHermitian_conjTranspose_mul_mul (CFC.sqrt M_tilde)⁻¹ hA
/-- Whenever both `A` and `M_tilde` are positive definite, `amgPencilMatrix A M_tilde` is positive
definite. -/
theorem posDef_amgPencilMatrix {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef) (hM : M_tilde.PosDef) :
    (amgPencilMatrix A M_tilde).PosDef := by
  have hinv := isUnit_nonsing_inv_iff.mpr (isUnit_cfcSqrt_of_posDef hM).1
  rw [amgPencilMatrix_def]
  simpa only [(isHermitian_inv_cfcSqrt M_tilde).eq] using
    hA.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hinv)
end Definitions

/-! ### 2. $A$-Energy Operator Norm and $C^*$-Adjoint Two-Grid Identities -/

section EnergyOpNormAndAdjoint
open scoped Matrix.Norms.L2Operator
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]
/-- Submultiplicative action bound $\|E v\|_A \le \|E\|_A \|v\|_A$ for positive-definite `A`. -/
theorem energyNorm_toEuclideanLin_le_energyOpNorm_mul {A : Matrix I I 𝕜} (hA : A.PosDef)
    (E : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    A.energyNorm (E.toEuclideanLin v) ≤ energyOpNorm A E * A.energyNorm v := by
  have hS_det := (isUnit_cfcSqrt_of_posDef hA).2
  rw [energyNorm_eq_norm_cfcSqrt hA.posSemidef, energyNorm_eq_norm_cfcSqrt hA.posSemidef,
    energyOpNorm_eq_l2_opNorm]
  have hmul : (CFC.sqrt A * E * (CFC.sqrt A)⁻¹) * CFC.sqrt A = CFC.sqrt A * E := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hS_det, Matrix.mul_one]
  have hconj : (CFC.sqrt A).toEuclideanLin (E.toEuclideanLin v) =
      (CFC.sqrt A * E * (CFC.sqrt A)⁻¹).toEuclideanLin ((CFC.sqrt A).toEuclideanLin v) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hmul]
  rw [hconj]
  exact (CFC.sqrt A * E * (CFC.sqrt A)⁻¹).l2_opNorm_mulVec ((CFC.sqrt A).toEuclideanLin v)
/-- Submultiplicativity $\|E_1 E_2\|_A \le \|E_1\|_A \|E_2\|_A$ for positive-definite `A`. -/
theorem energyOpNorm_mul_le {A : Matrix I I 𝕜} (hA : A.PosDef) (E₁ E₂ : Matrix I I 𝕜) :
    energyOpNorm A (E₁ * E₂) ≤ energyOpNorm A E₁ * energyOpNorm A E₂ := by
  rw [energyOpNorm_eq_l2_opNorm, energyOpNorm_eq_l2_opNorm, energyOpNorm_eq_l2_opNorm,
    ← conj_mul_of_isUnit_det (isUnit_cfcSqrt_of_posDef hA).2]
  exact norm_mul_le _ _
/-- For positive-definite `A`, the set of energy quotients `‖E v‖_A / ‖v‖_A` over `v ≠ 0` is
bounded above. -/
theorem bddAbove_energyNorm_div {A : Matrix I I 𝕜} (hA : A.PosDef) (E : Matrix I I 𝕜) :
    BddAbove {A.energyNorm (E.toEuclideanLin v) / A.energyNorm v |
      (v : EuclideanSpace 𝕜 I) (_ : v ≠ 0)} := by
  refine ⟨energyOpNorm A E, fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_⟩
  have hv_pos := lt_of_le_of_ne (A.energyNorm_nonneg v)
    (Ne.symm ((A.energyNorm_eq_zero_iff hA).not.mpr hv))
  exact (div_le_iff₀ hv_pos).mpr (energyNorm_toEuclideanLin_le_energyOpNorm_mul hA E v)
/-- Variational characterization $\|E\|_A = \sup_{v \ne 0} \|E v\|_A / \|v\|_A$ of the $A$-energy
operator norm for positive-definite `A`. -/
theorem energyOpNorm_eq_sSup {A : Matrix I I 𝕜} (hA : A.PosDef) (E : Matrix I I 𝕜) :
    energyOpNorm A E =
      sSup {A.energyNorm (E.toEuclideanLin v) / A.energyNorm v |
        (v : EuclideanSpace 𝕜 I) (_ : v ≠ 0)} := by
  set S_set : Set ℝ := {A.energyNorm (E.toEuclideanLin v) / A.energyNorm v |
    (v : EuclideanSpace 𝕜 I) (_ : v ≠ 0)}
  apply le_antisymm
  · rw [energyOpNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _
      (Real.sSup_nonneg fun _ ⟨v, _, hr⟩ ↦ hr ▸ div_nonneg (A.energyNorm_nonneg _)
        (A.energyNorm_nonneg _)) fun u ↦ ?_
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hS_det := (isUnit_cfcSqrt_of_posDef hA).2
      let v : EuclideanSpace 𝕜 I := ((CFC.sqrt A)⁻¹).toEuclideanLin u
      have hSv : (CFC.sqrt A).toEuclideanLin v = u := by
        simp only [v, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
          mul_nonsing_inv _ hS_det, toLpLin_one, LinearMap.id_apply]
      have hv_ne : v ≠ 0 := fun hv0 ↦ hu (by rw [← hSv, hv0, map_zero])
      have hnorm_v : A.energyNorm v = ‖u‖ := by
        rw [energyNorm_eq_norm_cfcSqrt hA.posSemidef, hSv]
      have hnorm_Ev : A.energyNorm (E.toEuclideanLin v) =
          ‖(CFC.sqrt A * E * (CFC.sqrt A)⁻¹).toEuclideanLin u‖ := by
        rw [energyNorm_eq_norm_cfcSqrt hA.posSemidef]
        simp only [v, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
      have hle := le_csSup (bddAbove_energyNorm_div hA E) ⟨v, hv_ne, rfl⟩
      rwa [hnorm_v, hnorm_Ev, div_le_iff₀ (norm_pos_iff.mpr hu)] at hle
  · refine Real.sSup_le (fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_) (energyOpNorm_nonneg A E)
    exact (div_le_iff₀ (lt_of_le_of_ne (A.energyNorm_nonneg v)
      (Ne.symm ((A.energyNorm_eq_zero_iff hA).not.mpr hv)))).mpr
      (energyNorm_toEuclideanLin_le_energyOpNorm_mul hA E v)
private lemma isHermitian_and_idem_sqrt_amgErrorPropagation {A : Matrix I I 𝕜} (hA : A.PosDef)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) :
    let Q := CFC.sqrt A * amgErrorPropagation Pᴴ A P * (CFC.sqrt A)⁻¹
    Q.IsHermitian ∧ Q * Q = Q := by
  intro Q; have hAc_pd := posDef_amgCoarseMatrix hA hP
  refine ⟨?_, ?_⟩
  · have hQ_eq : Q = 1 - (CFC.sqrt A * P) * (amgCoarseMatrix Pᴴ A P)⁻¹ * (CFC.sqrt A * P)ᴴ := by
      change CFC.sqrt A * amgErrorPropagation Pᴴ A P * (CFC.sqrt A)⁻¹ = _
      rw [cfcSqrt_amgErrorPropagation_eq hA P, conjTranspose_mul, (isHermitian_cfcSqrt A).eq,
        Matrix.mul_assoc]
    rw [hQ_eq]
    exact isHermitian_one.sub (isHermitian_mul_mul_conjTranspose _ hAc_pd.isHermitian.inv)
  · change (CFC.sqrt A * amgErrorPropagation Pᴴ A P * (CFC.sqrt A)⁻¹) *
        (CFC.sqrt A * amgErrorPropagation Pᴴ A P * (CFC.sqrt A)⁻¹) = _
    rw [conj_mul_of_isUnit_det (isUnit_cfcSqrt_of_posDef hA).2,
      amgErrorPropagation_mul_self hAc_pd.isUnit]
private lemma conj_sqrt_one_sub_inv_mul {A : Matrix I I 𝕜} (hA : A.PosDef) (M : Matrix I I 𝕜) :
    (CFC.sqrt A * (1 - M⁻¹ * A) * (CFC.sqrt A)⁻¹)ᴴ =
      CFC.sqrt A * (1 - (Mᴴ)⁻¹ * A) * (CFC.sqrt A)⁻¹ := by
  set S := CFC.sqrt A; have hS_det := (isUnit_cfcSqrt_of_posDef hA).2
  have hASinv : A * S⁻¹ = S := by
    rw [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.mul_assoc,
      mul_nonsing_inv _ hS_det, mul_one]
  have hrew (N : Matrix I I 𝕜) : S * (1 - N * A) * S⁻¹ = 1 - S * N * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv _ hS_det,
      show S * (N * A) * S⁻¹ = S * N * (A * S⁻¹) by simp only [Matrix.mul_assoc], hASinv]
  rw [hrew (M⁻¹), hrew ((Mᴴ)⁻¹), conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
    conjTranspose_mul, (isHermitian_cfcSqrt A).eq, conjTranspose_nonsing_inv, Matrix.mul_assoc]
/-- **$C^*$-adjoint symmetrized two-grid norm identity**: for positive-definite `A` and injective
prolongation `P`, the pre- and post-smoothed error propagator
`(1 - (Mᴴ)⁻¹ * A) * E_c * (1 - M⁻¹ * A)` has $A$-energy operator norm equal to the square of
`energyOpNorm A (E_c * (1 - M⁻¹ * A))`. -/
theorem energyOpNorm_twoGrid_eq_sq {A : Matrix I I 𝕜} (hA : A.PosDef) {P : Matrix I J 𝕜}
    (hP : Function.Injective P.mulVec) (M : Matrix I I 𝕜) :
    energyOpNorm A ((1 - (Mᴴ)⁻¹ * A) * amgErrorPropagation Pᴴ A P * (1 - M⁻¹ * A)) =
      (energyOpNorm A (amgErrorPropagation Pᴴ A P * (1 - M⁻¹ * A))) ^ 2 := by
  set S := CFC.sqrt A; have hS_det : IsUnit S.det := (isUnit_cfcSqrt_of_posDef hA).2
  obtain ⟨hQ_herm, hQ_idem⟩ := isHermitian_and_idem_sqrt_amgErrorPropagation hA hP
  set Ec := amgErrorPropagation Pᴴ A P; set Q := S * Ec * S⁻¹
  set W := S * (1 - M⁻¹ * A) * S⁻¹; set Z := Q * W
  have hZ : Z = S * (Ec * (1 - M⁻¹ * A)) * S⁻¹ := conj_mul_of_isUnit_det hS_det
  have hZHZ : Zᴴ * Z = S * ((1 - (Mᴴ)⁻¹ * A) * Ec * (1 - M⁻¹ * A)) * S⁻¹ := by
    calc Zᴴ * Z = Wᴴ * (Q * Q) * W := by
          simp only [Z, conjTranspose_mul, hQ_herm.eq, Matrix.mul_assoc]
      _ = (S * (1 - (Mᴴ)⁻¹ * A) * S⁻¹) * Z := by
          rw [hQ_idem, conj_sqrt_one_sub_inv_mul hA M, Matrix.mul_assoc]
      _ = S * ((1 - (Mᴴ)⁻¹ * A) * Ec * (1 - M⁻¹ * A)) * S⁻¹ := by
          rw [hZ, conj_mul_of_isUnit_det hS_det]; simp only [Matrix.mul_assoc]
  rw [energyOpNorm_eq_l2_opNorm, energyOpNorm_eq_l2_opNorm, ← hZHZ, ← hZ, sq,
    l2_opNorm_conjTranspose_mul_self]
/-- **Consolidated symmetrized smoother two-grid norm identity**: whenever
`1 - M_tilde⁻¹ * A = (1 - M⁻¹ * A) * (1 - (Mᴴ)⁻¹ * A)`, the pre- and post-smoothed two-grid
operator and the `E_c`-projected consolidated operator `E_c * (1 - M_tilde⁻¹ * A) * E_c` have
identical $A$-energy operator norm. -/
theorem energyOpNorm_twoGrid_eq_consolidated {A : Matrix I I 𝕜} (hA : A.PosDef) {P : Matrix I J 𝕜}
    (hP : Function.Injective P.mulVec) {M M_tilde : Matrix I I 𝕜}
    (hM_tilde : 1 - M_tilde⁻¹ * A = (1 - M⁻¹ * A) * (1 - (Mᴴ)⁻¹ * A)) :
    energyOpNorm A ((1 - (Mᴴ)⁻¹ * A) * amgErrorPropagation Pᴴ A P * (1 - M⁻¹ * A)) =
      energyOpNorm A
        (amgErrorPropagation Pᴴ A P * (1 - M_tilde⁻¹ * A) * amgErrorPropagation Pᴴ A P) := by
  set S := CFC.sqrt A; have hS_det : IsUnit S.det := (isUnit_cfcSqrt_of_posDef hA).2
  obtain ⟨hQ_herm, _⟩ := isHermitian_and_idem_sqrt_amgErrorPropagation hA hP
  set Ec := amgErrorPropagation Pᴴ A P; set Q := S * Ec * S⁻¹
  set W := S * (1 - M⁻¹ * A) * S⁻¹; set Z := Q * W
  have hZ : Z = S * (Ec * (1 - M⁻¹ * A)) * S⁻¹ := conj_mul_of_isUnit_det hS_det
  have hZZH : Z * Zᴴ = S * (Ec * (1 - M_tilde⁻¹ * A) * Ec) * S⁻¹ := by
    calc Z * Zᴴ = Q * (W * Wᴴ) * Q := by
          simp only [Z, conjTranspose_mul, hQ_herm.eq, Matrix.mul_assoc]
      _ = Q * (S * (1 - M_tilde⁻¹ * A) * S⁻¹) * Q := by
          rw [conj_sqrt_one_sub_inv_mul hA M, conj_mul_of_isUnit_det hS_det, ← hM_tilde]
      _ = S * (Ec * (1 - M_tilde⁻¹ * A) * Ec) * S⁻¹ := by
          rw [conj_mul_of_isUnit_det hS_det, conj_mul_of_isUnit_det hS_det]
  have hnorm_ZZH : ‖Z‖ * ‖Z‖ = ‖Z * Zᴴ‖ := by
    have h1 := (l2_opNorm_conjTranspose_mul_self Zᴴ).symm
    rwa [conjTranspose_conjTranspose, l2_opNorm_conjTranspose Z] at h1
  rw [energyOpNorm_twoGrid_eq_sq hA hP M, energyOpNorm_eq_l2_opNorm, energyOpNorm_eq_l2_opNorm,
    ← hZ, ← hZZH, sq, hnorm_ZZH]
/-- Squared post-smoothed error-propagator form of `energyOpNorm_twoGrid_eq_consolidated`. -/
theorem energyOpNorm_twoGrid_sq_eq_consolidated {A : Matrix I I 𝕜} (hA : A.PosDef)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) {M M_tilde : Matrix I I 𝕜}
    (hM_tilde : 1 - M_tilde⁻¹ * A = (1 - M⁻¹ * A) * (1 - (Mᴴ)⁻¹ * A)) :
    (energyOpNorm A (amgErrorPropagation Pᴴ A P * (1 - M⁻¹ * A))) ^ 2 =
      energyOpNorm A
        (amgErrorPropagation Pᴴ A P * (1 - M_tilde⁻¹ * A) * amgErrorPropagation Pᴴ A P) := by
  rw [← energyOpNorm_twoGrid_eq_sq hA hP M, energyOpNorm_twoGrid_eq_consolidated hA hP hM_tilde]
end EnergyOpNormAndAdjoint

/-! ### 3. Exact Falgout–Vassilevski–Zikatanov Two-Grid Identity -/

section FVZIdentity
open scoped Matrix.Norms.L2Operator
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]
private lemma re_inner_nonneg_of_posSemidef {M : Matrix I I 𝕜} (hM : M.PosSemidef)
    (u : EuclideanSpace 𝕜 I) : 0 ≤ RCLike.re ⟪u, M.toEuclideanLin u⟫_𝕜 := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm,
    RCLike.zero_re] using (RCLike.le_iff_re_im.mp (hM.dotProduct_mulVec_nonneg u.ofLp)).1
private lemma posDef_inv_of_posDef {M : Matrix I I 𝕜} (hM : M.PosDef) : M⁻¹.PosDef := by
  have hinv_unit : IsUnit M⁻¹ := isUnit_nonsing_inv_iff.mpr hM.isUnit
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM.isUnit
  have hcongr : (M⁻¹)ᴴ * M * M⁻¹ = M⁻¹ := by
    rw [hM.isHermitian.inv.eq, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
  exact hcongr ▸ hM.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hinv_unit)
private lemma posSemidef_one_sub_sqrt_mul_inv_mul_sqrt {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef)
    (hM : M_tilde.PosDef) (hMA : (M_tilde - A).PosSemidef) :
    (1 - CFC.sqrt A * M_tilde⁻¹ * CFC.sqrt A).PosSemidef := by
  set R := CFC.sqrt A * (CFC.sqrt M_tilde)⁻¹
  have hRHR : Rᴴ * R = amgPencilMatrix A M_tilde := by
    rw [amgPencilMatrix_def, conjTranspose_mul, (isHermitian_cfcSqrt A).eq,
      (isHermitian_inv_cfcSqrt M_tilde).eq]
    calc (CFC.sqrt M_tilde)⁻¹ * CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt M_tilde)⁻¹)
        = (CFC.sqrt M_tilde)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt M_tilde)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  have h1RHR : (1 - Rᴴ * R).PosSemidef := by
    have heq : 1 - Rᴴ * R = ((CFC.sqrt M_tilde)⁻¹)ᴴ * (M_tilde - A) * (CFC.sqrt M_tilde)⁻¹ := by
      rw [hRHR, (isHermitian_inv_cfcSqrt M_tilde).eq, amgPencilMatrix_def, Matrix.mul_sub,
        Matrix.sub_mul, inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hM]
    exact heq ▸ hMA.conjTranspose_mul_mul_same (CFC.sqrt M_tilde)⁻¹
  have hsq_re (M : Matrix I I 𝕜) (u : EuclideanSpace 𝕜 I) :
      RCLike.re ⟪u, (Mᴴ * M).toEuclideanLin u⟫_𝕜 = ‖M.toEuclideanLin u‖ ^ 2 := by
    have h := congrArg RCLike.re (inner_toEuclideanLin_toEuclideanLin M 1 u).symm
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using h
  have hnorm_R : ‖R‖ ≤ 1 := by
    rw [l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    have hre := re_inner_nonneg_of_posSemidef h1RHR u
    rw [map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right, map_sub,
      hsq_re R u, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] at hre
    rw [one_mul]; change ‖R.toEuclideanLin u‖ ≤ ‖u‖
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hRRH : R * Rᴴ = CFC.sqrt A * M_tilde⁻¹ * CFC.sqrt A := by
    have hMinv : (CFC.sqrt M_tilde)⁻¹ * (CFC.sqrt M_tilde)⁻¹ = M_tilde⁻¹ := by
      have hdet := (isUnit_cfcSqrt_of_posDef hM).2
      refine (Matrix.inv_eq_right_inv ?_).symm
      calc M_tilde * ((CFC.sqrt M_tilde)⁻¹ * (CFC.sqrt M_tilde)⁻¹)
          = CFC.sqrt M_tilde * (CFC.sqrt M_tilde * (CFC.sqrt M_tilde)⁻¹) *
              (CFC.sqrt M_tilde)⁻¹ := by
            nth_rw 1 [← CFC.sqrt_mul_sqrt_self M_tilde hM.posSemidef.nonneg]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one, mul_nonsing_inv _ hdet]
    rw [conjTranspose_mul, (isHermitian_cfcSqrt A).eq, (isHermitian_inv_cfcSqrt M_tilde).eq]
    calc CFC.sqrt A * (CFC.sqrt M_tilde)⁻¹ * ((CFC.sqrt M_tilde)⁻¹ * CFC.sqrt A)
        = CFC.sqrt A * ((CFC.sqrt M_tilde)⁻¹ * (CFC.sqrt M_tilde)⁻¹) * CFC.sqrt A := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMinv]
  have h1B_herm : (1 - R * Rᴴ).IsHermitian :=
    isHermitian_one.sub (by simpa using isHermitian_mul_mul_conjTranspose R isHermitian_one)
  rw [← hRRH]; refine PosSemidef.of_dotProduct_mulVec_nonneg h1B_herm fun x ↦ ?_
  have him := RCLike.conj_eq_iff_im.mp (h1B_herm.star_dotProduct_mulVec_comm x x)
  refine RCLike.le_iff_re_im.mpr ⟨?_, by simp [him]⟩
  let ux : EuclideanSpace 𝕜 I := WithLp.toLp 2 x
  have hRH_norm : ‖Rᴴ.toEuclideanLin ux‖ ≤ ‖ux‖ := by
    have h1 := Rᴴ.l2_opNorm_mulVec ux; rw [l2_opNorm_conjTranspose] at h1
    exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hnorm_R)
  have hRHu : RCLike.re ⟪ux, (R * Rᴴ).toEuclideanLin ux⟫_𝕜 = ‖Rᴴ.toEuclideanLin ux‖ ^ 2 := by
    simpa only [conjTranspose_conjTranspose] using hsq_re Rᴴ ux
  have h3 : RCLike.re (star x ⬝ᵥ ((1 - R * Rᴴ) *ᵥ x)) =
      RCLike.re ⟪ux, (1 - R * Rᴴ).toEuclideanLin ux⟫_𝕜 := by
    simp only [ux, EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm]
  rw [RCLike.zero_re, h3, map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply,
    inner_sub_right, map_sub, hRHu, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hRH_norm 2]
/-- For positive-definite `A`, the two-metric AMG approximation quotients over nonzero vectors are
bounded above. -/
theorem bddAbove_amgApproxMeasure {A : Matrix I I 𝕜} (hA : A.PosDef) (M_tilde : Matrix I I 𝕜)
    (P : Matrix I J 𝕜) :
    BddAbove {amgApproxMeasure A M_tilde P v | (v : EuclideanSpace 𝕜 I) (_ : v ≠ 0)} := by
  set S := CFC.sqrt A; have hS_det : IsUnit S.det := (isUnit_cfcSqrt_of_posDef hA).2
  set E_M := amgErrorPropagation Pᴴ M_tilde P
  refine ⟨‖M_tilde‖ * ‖E_M * S⁻¹‖ ^ 2, fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_⟩
  have hv_pos := lt_of_le_of_ne (A.energyNorm_nonneg v)
    (Ne.symm ((A.energyNorm_eq_zero_iff hA).not.mpr hv))
  rw [amgApproxMeasure_def, div_le_iff₀ (sq_pos_of_pos hv_pos)]
  set u := S.toEuclideanLin v
  have hEv : E_M.toEuclideanLin v = (E_M * S⁻¹).toEuclideanLin u := by
    simp only [u, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc,
      nonsing_inv_mul _ hS_det, Matrix.mul_one]
  set w := E_M.toEuclideanLin v
  have hw_le : M_tilde.energyNorm w ^ 2 ≤ ‖M_tilde‖ * ‖w‖ ^ 2 := by
    rw [energyNorm_def]
    rcases le_or_gt 0 (RCLike.re ⟪w, M_tilde.toEuclideanLin w⟫_𝕜) with hre | hre
    · rw [Real.sq_sqrt hre]
      exact (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (M_tilde.l2_opNorm_mulVec w) (norm_nonneg w)).trans_eq
          (by ring)))
    · rw [Real.sqrt_eq_zero_of_nonpos hre.le, zero_pow two_ne_zero]
      exact mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hw_norm : ‖w‖ ^ 2 ≤ ‖E_M * S⁻¹‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [show w = (E_M * S⁻¹).toEuclideanLin u from hEv, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((E_M * S⁻¹).l2_opNorm_mulVec u) 2
  rw [energyNorm_eq_norm_cfcSqrt hA.posSemidef v]
  exact hw_le.trans ((mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)).trans_eq (by ring))
/-- On a nonempty fine-grid index set `I`, the set of nonzero-vector AMG approximation quotients is
nonempty. -/
theorem nonempty_amgApproxMeasure [Nonempty I] (A M_tilde : Matrix I I 𝕜) (P : Matrix I J 𝕜) :
    {amgApproxMeasure A M_tilde P v | (v : EuclideanSpace 𝕜 I) (_ : v ≠ 0)}.Nonempty := by
  let i₀ : I := Classical.arbitrary I
  refine ⟨amgApproxMeasure A M_tilde P (EuclideanSpace.single i₀ 1),
    EuclideanSpace.single i₀ 1, fun h0 ↦ ?_, rfl⟩
  have h1 : (EuclideanSpace.single i₀ (1 : 𝕜)).ofLp i₀ = 0 := congrFun (congrArg WithLp.ofLp h0) i₀
  simp [EuclideanSpace.single] at h1
private lemma spectral_inv_norm_of_proj_pair {Q B Y : Matrix I I 𝕜} (hQ_herm : Q.IsHermitian)
    (hQ_idem : Q * Q = Q) (hQ_ne : ∃ u₀ : EuclideanSpace 𝕜 I, u₀ ≠ 0 ∧ Q.toEuclideanLin u₀ = u₀)
    (hB_pd : B.PosDef) (h1B_psd : (1 - B).PosSemidef) (hYQ : Y * Q = Y)
    (hYX : Y * (Q * B * Q) = Q) :
    ∃ r : ℝ, 1 ≤ r ∧
      (∀ u : EuclideanSpace 𝕜 I, RCLike.re ⟪Y.toEuclideanLin u, u⟫_𝕜 ≤ r * ‖u‖ ^ 2) ∧
      (∃ u₁ : EuclideanSpace 𝕜 I, ‖u₁‖ = 1 ∧ RCLike.re ⟪Y.toEuclideanLin u₁, u₁⟫_𝕜 = r) ∧
      ‖Q - Q * B * Q‖ = 1 - 1 / r := by
  set X := Q * B * Q
  have hX_psd : X.PosSemidef := by
    simpa only [hQ_herm.eq] using hB_pd.posSemidef.conjTranspose_mul_mul_same Q
  have hQX : Q * X = X := by
    calc Q * X = (Q * Q) * B * Q := by simp only [X, Matrix.mul_assoc]
      _ = X := by rw [hQ_idem]
  set hX_sym := isSymmetric_toEuclideanLin_iff.mpr hX_psd.isHermitian
  set w := hX_sym.eigenvectorBasis finrank_euclideanSpace
  set lam := hX_sym.eigenvalues finrank_euclideanSpace
  have hX_eig (k : Fin (Fintype.card I)) : X.toEuclideanLin (w k) = (lam k : 𝕜) • w k :=
    hX_sym.apply_eigenvectorBasis finrank_euclideanSpace k
  have hlam_nonneg (k : Fin (Fintype.card I)) : 0 ≤ lam k := by
    have hq := re_inner_nonneg_of_posSemidef hX_psd (w k)
    rw [hX_eig k, inner_smul_right, inner_self_eq_norm_sq_to_K, w.norm_eq_one k] at hq
    simpa using hq
  have hQw_of_ne (k : Fin (Fintype.card I)) (hk : lam k ≠ 0) : Q.toEuclideanLin (w k) = w k := by
    calc Q.toEuclideanLin (w k) = Q.toEuclideanLin ((lam k : 𝕜)⁻¹ • X.toEuclideanLin (w k)) := by
          rw [hX_eig k, inv_smul_smul₀ (RCLike.ofReal_ne_zero.mpr hk)]
      _ = (lam k : 𝕜)⁻¹ • (Q * X).toEuclideanLin (w k) := by
          rw [map_smul]; simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      _ = w k := by rw [hQX, hX_eig k, inv_smul_smul₀ (RCLike.ofReal_ne_zero.mpr hk)]
  have hQw_of_eq (k : Fin (Fintype.card I)) (hk : lam k = 0) : Q.toEuclideanLin (w k) = 0 := by
    have hXw0 : X.toEuclideanLin (w k) = 0 := by rw [hX_eig k, hk, RCLike.ofReal_zero, zero_smul]
    rw [← hYX]; simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hXw0] using
      map_zero Y.toEuclideanLin
  have hlam_le_one (k : Fin (Fintype.card I)) (hk : lam k ≠ 0) : lam k ≤ 1 := by
    have hXw_inner : RCLike.re ⟪w k, B.toEuclideanLin (w k)⟫_𝕜 = lam k := by
      have h1 : ⟪w k, X.toEuclideanLin (w k)⟫_𝕜 = ⟪w k, B.toEuclideanLin (w k)⟫_𝕜 := by
        rw [show X = Qᴴ * B * Q by rw [hQ_herm.eq], ← inner_toEuclideanLin_toEuclideanLin,
          hQw_of_ne k hk]
      rw [← h1, hX_eig k, inner_smul_right, inner_self_eq_norm_sq_to_K, w.norm_eq_one k]; simp
    have h1B_re := re_inner_nonneg_of_posSemidef h1B_psd (w k)
    rw [map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right, map_sub,
      inner_self_eq_norm_sq_to_K, w.norm_eq_one k, hXw_inner] at h1B_re
    have h1_re : RCLike.re (((1 : ℝ) : 𝕜) ^ 2) = 1 := by norm_num
    linarith
  let μ : Fin (Fintype.card I) → ℝ := fun k ↦ if lam k = 0 then 0 else (lam k)⁻¹
  let ν : Fin (Fintype.card I) → ℝ := fun k ↦ if lam k = 0 then 0 else 1 - lam k
  have hw_Y (k : Fin (Fintype.card I)) : Y.toEuclideanLin (w k) = (μ k : 𝕜) • w k := by
    dsimp only [μ]; split_ifs with hk
    · rw [RCLike.ofReal_zero, zero_smul, ← hYQ]
      simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, hQw_of_eq k hk] using
        map_zero Y.toEuclideanLin
    · calc Y.toEuclideanLin (w k) = Y.toEuclideanLin ((lam k : 𝕜)⁻¹ • X.toEuclideanLin (w k)) := by
            rw [hX_eig k, inv_smul_smul₀ (RCLike.ofReal_ne_zero.mpr hk)]
        _ = (lam k : 𝕜)⁻¹ • (Y * X).toEuclideanLin (w k) := by
            rw [map_smul]; simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
        _ = (((lam k)⁻¹ : ℝ) : 𝕜) • w k := by rw [hYX, hQw_of_ne k hk, RCLike.ofReal_inv]
  have hw_QX (k : Fin (Fintype.card I)) : (Q - X).toEuclideanLin (w k) = (ν k : 𝕜) • w k := by
    dsimp only [ν]; rw [map_sub, LinearMap.sub_apply]; split_ifs with hk
    · have hXw0 : X.toEuclideanLin (w k) = 0 := by rw [hX_eig k, hk, RCLike.ofReal_zero, zero_smul]
      rw [hQw_of_eq k hk, hXw0, sub_self, RCLike.ofReal_zero, zero_smul]
    · rw [hQw_of_ne k hk, hX_eig k, RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul]
  classical
  let Λ_pos : Finset (Fin (Fintype.card I)) := Finset.univ.filter fun k ↦ lam k ≠ 0
  have hΛ_ne : Λ_pos.Nonempty := by
    obtain ⟨u₀, hu₀_ne, hQu₀⟩ := hQ_ne
    by_contra h_empty; rw [Finset.not_nonempty_iff_eq_empty] at h_empty
    have hQw_all : ∀ k, Q.toEuclideanLin (w k) = (0 : 𝕜) • w k := fun k ↦ by
      rw [zero_smul, hQw_of_eq k (by
        by_contra hk
        exact Finset.notMem_empty k (h_empty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))]
    have hsq0 := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis Q.toEuclideanLin w hQw_all u₀
    simp only [norm_zero, zero_pow two_ne_zero, zero_mul, Finset.sum_const_zero, hQu₀] at hsq0
    exact hu₀_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  obtain ⟨k_min, hk_min_mem, hk_min_le⟩ := Finset.exists_min_image Λ_pos lam hΛ_ne
  have hk_min_ne : lam k_min ≠ 0 := (Finset.mem_filter.mp hk_min_mem).2
  have hk_min_pos : 0 < lam k_min := lt_of_le_of_ne (hlam_nonneg k_min) (Ne.symm hk_min_ne)
  have hk_min_le1 : lam k_min ≤ 1 := hlam_le_one k_min hk_min_ne
  have hparseval (x : EuclideanSpace 𝕜 I) : ∑ k, ‖w.repr x k‖ ^ 2 = ‖x‖ ^ 2 := by
    simp_rw [w.repr_apply_apply]; exact w.sum_sq_norm_inner_right x
  refine ⟨(lam k_min)⁻¹, (one_le_inv₀ hk_min_pos).mpr hk_min_le1, fun u ↦ ?_, ?_, ?_⟩
  · rw [LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis Y.toEuclideanLin w hw_Y u,
      ← hparseval u, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    dsimp only [μ]; split_ifs with hk
    · exact inv_nonneg.mpr hk_min_pos.le
    · exact inv_anti₀ hk_min_pos (hk_min_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩))
  · refine ⟨w k_min, w.norm_eq_one k_min, ?_⟩
    have hμ_min : μ k_min = (lam k_min)⁻¹ := by simp [μ, hk_min_ne]
    rw [hw_Y k_min, hμ_min, inner_smul_left, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
      w.norm_eq_one k_min]; norm_cast; simp
  · rw [one_div, inv_inv]; apply le_antisymm
    · rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
      have hsq := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis (Q - X).toEuclideanLin w hw_QX x
      have hle_sq : ‖(Q - X).toEuclideanLin x‖ ^ 2 ≤ ((1 - lam k_min) * ‖x‖) ^ 2 := by
        rw [hsq, mul_pow, ← hparseval x, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have hν0 : 0 ≤ ν k := by
          dsimp only [ν]; split_ifs with hk; exacts [le_rfl, by linarith [hlam_le_one k hk]]
        have hν1 : ν k ≤ 1 - lam k_min := by
          dsimp only [ν]; split_ifs with hk
          · linarith
          · linarith [hk_min_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)]
        rw [RCLike.norm_ofReal, abs_of_nonneg hν0]; exact pow_le_pow_left₀ hν0 hν1 2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp hle_sq
    · rw [l2_opNorm_def]
      have hmul := ((Q - X).toEuclideanLin.toContinuousLinearMap).le_opNorm (w k_min)
      rw [LinearMap.coe_toContinuousLinearMap', w.norm_eq_one k_min, mul_one, hw_QX k_min,
        norm_smul, RCLike.norm_ofReal, w.norm_eq_one k_min, mul_one] at hmul
      rwa [show ν k_min = 1 - lam k_min by simp [ν, hk_min_ne], abs_of_nonneg (by linarith)] at hmul

private lemma fvz_matrix_identities {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef) (hM : M_tilde.PosDef)
    {P : Matrix I J 𝕜} (hP : Function.Injective P.mulVec) {S : Matrix I I 𝕜}
    (hSH : S.IsHermitian) (hS_det : IsUnit S.det) (hS_sq : S * S = A) (hQ_herm :
      (S * amgErrorPropagation Pᴴ A P * S⁻¹).IsHermitian) :
    let E_A := amgErrorPropagation Pᴴ A P; let E_M := amgErrorPropagation Pᴴ M_tilde P
    let Q := S * E_A * S⁻¹; let B := S * M_tilde⁻¹ * S; let Y := S⁻¹ * (M_tilde * E_M) * S⁻¹
    (M_tilde * E_M).IsHermitian ∧ Y.IsHermitian ∧ Y * Q = Y ∧ Y * (Q * B * Q) = Q ∧
      S * (E_A * (1 - M_tilde⁻¹ * A) * E_A) * S⁻¹ = Q - Q * B * Q := by
  intro E_A E_M Q B Y
  have hSinvH : (S⁻¹)ᴴ = S⁻¹ := hSH.inv.eq
  have hASinv : A * S⁻¹ = S := by rw [← hS_sq, Matrix.mul_assoc, mul_nonsing_inv _ hS_det, mul_one]
  have hM_det : IsUnit M_tilde.det := M_tilde.isUnit_iff_isUnit_det.mp hM.isUnit
  have hAc_pd := posDef_amgCoarseMatrix hA hP; have hMc_pd := posDef_amgCoarseMatrix hM hP
  have hME_herm : (M_tilde * E_M).IsHermitian := by
    change (M_tilde * amgErrorPropagation Pᴴ M_tilde P).IsHermitian
    rw [amgErrorPropagation_def, amgCoarseCorrection_def, Matrix.mul_sub, Matrix.mul_one]
    have h1 : M_tilde * (P * (amgCoarseMatrix Pᴴ M_tilde P)⁻¹ * Pᴴ * M_tilde) =
        (Pᴴ * M_tilde)ᴴ * (amgCoarseMatrix Pᴴ M_tilde P)⁻¹ * (Pᴴ * M_tilde) := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, hM.isHermitian.eq]
      simp only [Matrix.mul_assoc]
    exact h1 ▸ hM.isHermitian.sub
      (isHermitian_conjTranspose_mul_mul (Pᴴ * M_tilde) hMc_pd.isHermitian.inv)
  have hY_herm : Y.IsHermitian := by
    simpa only [Y, hSinvH] using isHermitian_conjTranspose_mul_mul S⁻¹ hME_herm
  have hQY : Q * Y = Y := by
    have hQ_alt : Q = S⁻¹ * (1 - A * P * (amgCoarseMatrix Pᴴ A P)⁻¹ * Pᴴ) * S := by
      refine hQ_herm.eq.symm.trans ?_
      rw [amgErrorPropagation_def, amgCoarseCorrection_def, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_sub, conjTranspose_one, hSH.eq, hSinvH]
      simp only [conjTranspose_mul, hA.isHermitian.eq, hAc_pd.isHermitian.inv.eq,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc Q * Y = S⁻¹ * (1 - A * P * (amgCoarseMatrix Pᴴ A P)⁻¹ * Pᴴ) * (S * S⁻¹) *
            (M_tilde * E_M) * S⁻¹ := by rw [hQ_alt]; simp only [Y, Matrix.mul_assoc]
      _ = S⁻¹ * ((1 - A * P * (amgCoarseMatrix Pᴴ A P)⁻¹ * Pᴴ) * (M_tilde * E_M)) * S⁻¹ := by
          rw [mul_nonsing_inv _ hS_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Y := by
          rw [Matrix.sub_mul, Matrix.one_mul,
            show A * P * (amgCoarseMatrix Pᴴ A P)⁻¹ * Pᴴ * (M_tilde * E_M) =
              A * P * (amgCoarseMatrix Pᴴ A P)⁻¹ * (Pᴴ * M_tilde * E_M) by simp [Matrix.mul_assoc],
            restriction_mul_mul_amgErrorPropagation hMc_pd.isUnit, Matrix.mul_zero, sub_zero]
  have hXY : (Q * B * Q) * Y = Q := by
    have hEA_EM : E_A * E_M = E_A := by
      change E_A * amgErrorPropagation Pᴴ M_tilde P = E_A
      rw [amgErrorPropagation_def, amgCoarseCorrection_def, Matrix.mul_sub, Matrix.mul_one,
        show E_A * (P * (amgCoarseMatrix Pᴴ M_tilde P)⁻¹ * Pᴴ * M_tilde) =
          (E_A * P) * ((amgCoarseMatrix Pᴴ M_tilde P)⁻¹ * Pᴴ * M_tilde) by simp [Matrix.mul_assoc],
        amgErrorPropagation_mul_prolongation hAc_pd.isUnit, Matrix.zero_mul, sub_zero]
    calc (Q * B * Q) * Y = Q * B * (Q * Y) := by simp only [Matrix.mul_assoc]
      _ = S * E_A * (S⁻¹ * S) * M_tilde⁻¹ * (S * S⁻¹) * (M_tilde * E_M) * S⁻¹ := by
          rw [hQY]; simp only [Q, B, Y, Matrix.mul_assoc]
      _ = S * E_A * (M_tilde⁻¹ * M_tilde) * E_M * S⁻¹ := by
          rw [nonsing_inv_mul _ hS_det, mul_nonsing_inv _ hS_det]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = S * (E_A * E_M) * S⁻¹ := by
          rw [nonsing_inv_mul _ hM_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q := by rw [hEA_EM]
  have hB_herm : B.IsHermitian := by
    simpa only [B, hSH.eq] using
      isHermitian_conjTranspose_mul_mul S (posDef_inv_of_posDef hM).isHermitian
  have hQ_eq : Qᴴ = Q := hQ_herm.eq
  have hX_herm : (Q * B * Q).IsHermitian := by
    simpa only [hQ_eq] using isHermitian_conjTranspose_mul_mul Q hB_herm
  have hYX : Y * (Q * B * Q) = Q := by
    have h := congrArg conjTranspose hXY
    rwa [conjTranspose_mul, hX_herm.eq, hY_herm.eq, hQ_eq] at h
  have hYQ : Y * Q = Y := by
    have h := congrArg conjTranspose hQY; rwa [conjTranspose_mul, hQ_eq, hY_herm.eq] at h
  have hconj_err : S * (E_A * (1 - M_tilde⁻¹ * A) * E_A) * S⁻¹ = Q - Q * B * Q := by
    have hB_conj : S * (M_tilde⁻¹ * A) * S⁻¹ = B := by
      rw [show S * (M_tilde⁻¹ * A) * S⁻¹ = S * M_tilde⁻¹ * (A * S⁻¹) by simp [Matrix.mul_assoc],
        hASinv]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, amgErrorPropagation_mul_self hAc_pd.isUnit,
      Matrix.mul_sub, Matrix.sub_mul, ← conj_mul_of_isUnit_det hS_det,
      ← conj_mul_of_isUnit_det hS_det, hB_conj]
  exact ⟨hME_herm, hY_herm, hYQ, hYX, hconj_err⟩

private lemma fvz_spectral_core {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef) (hM : M_tilde.PosDef)
    (hMA : (M_tilde - A).PosSemidef) {P : Matrix I J 𝕜} (hc : Fintype.card J < Fintype.card I)
    (hP : Function.Injective P.mulVec) :
    1 ≤ amgApproxSup A M_tilde P ∧
      energyOpNorm A (amgErrorPropagation Pᴴ A P * (1 - M_tilde⁻¹ * A) *
        amgErrorPropagation Pᴴ A P) = 1 - 1 / amgApproxSup A M_tilde P := by
  set S := CFC.sqrt A; have hSH : S.IsHermitian := isHermitian_cfcSqrt A
  have hS_det : IsUnit S.det := (isUnit_cfcSqrt_of_posDef hA).2
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hMc_pd := posDef_amgCoarseMatrix hM hP
  obtain ⟨hQ_herm, hQ_idem⟩ := isHermitian_and_idem_sqrt_amgErrorPropagation hA hP
  obtain ⟨hME_herm, hY_herm, hYQ, hYX, hconj_err⟩ :=
    fvz_matrix_identities hA hM hP hSH hS_det hS_sq hQ_herm
  set E_A := amgErrorPropagation Pᴴ A P; set E_M := amgErrorPropagation Pᴴ M_tilde P
  set Q := S * E_A * S⁻¹; set B := S * M_tilde⁻¹ * S; set Y := S⁻¹ * (M_tilde * E_M) * S⁻¹
  have hB_pd : B.PosDef := by
    change (S * M_tilde⁻¹ * S).PosDef; nth_rw 1 [← hSH.eq]
    exact (posDef_inv_of_posDef hM).conjTranspose_mul_mul_same
      (mulVec_injective_of_isUnit (isUnit_cfcSqrt_of_posDef hA).1)
  have h1B_psd : (1 - B).PosSemidef := posSemidef_one_sub_sqrt_mul_inv_mul_sqrt hA hM hMA
  have hQ_ne : ∃ u₀ : EuclideanSpace 𝕜 I, u₀ ≠ 0 ∧ Q.toEuclideanLin u₀ = u₀ := by
    let T_PS : EuclideanSpace 𝕜 I →ₗ[𝕜] EuclideanSpace 𝕜 J := (Pᴴ * S).toEuclideanLin
    have hker_ne : LinearMap.ker T_PS ≠ ⊥ := fun hbot ↦ by
      have hrank := LinearMap.finrank_range_add_finrank_ker T_PS
      have hle := Submodule.finrank_le (LinearMap.range T_PS)
      rw [hbot, finrank_bot, add_zero, finrank_euclideanSpace] at hrank
      rw [finrank_euclideanSpace, hrank] at hle; omega
    obtain ⟨u₀, hu₀_ker, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    refine ⟨u₀, hu₀_ne, ?_⟩
    rw [show Q = 1 - (S * P * (amgCoarseMatrix Pᴴ A P)⁻¹) * (Pᴴ * S) from
      cfcSqrt_amgErrorPropagation_eq hA P, map_sub, toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply]
    have hcomp : ((S * P * (amgCoarseMatrix Pᴴ A P)⁻¹) * (Pᴴ * S)).toEuclideanLin u₀ =
        (S * P * (amgCoarseMatrix Pᴴ A P)⁻¹).toEuclideanLin (T_PS u₀) := by
      simp only [T_PS, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, LinearMap.mem_ker.mp hu₀_ker, map_zero, sub_zero]
  have hquad_Y (u : EuclideanSpace 𝕜 I) :
      RCLike.re ⟪Y.toEuclideanLin u, u⟫_𝕜 =
        M_tilde.energyNorm (E_M.toEuclideanLin ((S⁻¹).toEuclideanLin u)) ^ 2 := by
    set v := (S⁻¹).toEuclideanLin u
    have hEM_self : E_Mᴴ * M_tilde * E_M = M_tilde * E_M := by
      calc E_Mᴴ * M_tilde * E_M = E_Mᴴ * (M_tilde * E_M)ᴴ := by rw [hME_herm.eq, Matrix.mul_assoc]
        _ = (M_tilde * (E_M * E_M))ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = M_tilde * E_M := by rw [amgErrorPropagation_mul_self hMc_pd.isUnit, hME_herm.eq]
    have hY_congr : Y = (E_M * S⁻¹)ᴴ * M_tilde * (E_M * S⁻¹) := by
      rw [conjTranspose_mul, hSH.inv.eq,
        show Y = S⁻¹ * (E_Mᴴ * M_tilde * E_M) * S⁻¹ by rw [hEM_self]]
      simp only [Matrix.mul_assoc]
    have hinner : ⟪Y.toEuclideanLin u, u⟫_𝕜 =
        ⟪E_M.toEuclideanLin v, M_tilde.toEuclideanLin (E_M.toEuclideanLin v)⟫_𝕜 := by
      rw [(isSymmetric_toEuclideanLin_iff.mpr hY_herm) u u, hY_congr,
        ← inner_toEuclideanLin_toEuclideanLin]
      simp only [v, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hinner, energyNorm_def,
      Real.sq_sqrt (re_inner_nonneg_of_posSemidef hM.posSemidef (E_M.toEuclideanLin v))]
  obtain ⟨r, hr1, hr_ub, ⟨u₁, hu₁_norm, hu₁_eq⟩, hnorm_err⟩ :=
    spectral_inv_norm_of_proj_pair hQ_herm hQ_idem hQ_ne hB_pd h1B_psd hYQ hYX
  have hK_eq : amgApproxSup A M_tilde P = r := by
    rw [amgApproxSup_def]; apply le_antisymm
    · have : Nonempty I := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hc)
      refine csSup_le (nonempty_amgApproxMeasure A M_tilde P) fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_
      set u := S.toEuclideanLin v
      have hv_eq : v = (S⁻¹).toEuclideanLin u := by
        simp only [u, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
          nonsing_inv_mul _ hS_det, toLpLin_one, LinearMap.id_apply]
      have hu_norm : A.energyNorm v = ‖u‖ := energyNorm_eq_norm_cfcSqrt hA.posSemidef v
      have hu_pos : 0 < ‖u‖ := hu_norm ▸ lt_of_le_of_ne (A.energyNorm_nonneg v)
        (Ne.symm ((A.energyNorm_eq_zero_iff hA).not.mpr hv))
      rw [amgApproxMeasure_def, hu_norm, div_le_iff₀ (sq_pos_of_pos hu_pos),
        show M_tilde.energyNorm (E_M.toEuclideanLin v) ^ 2 =
          RCLike.re ⟪Y.toEuclideanLin u, u⟫_𝕜 by rw [hquad_Y u, ← hv_eq]]
      exact hr_ub u
    · let v₁ := (S⁻¹).toEuclideanLin u₁
      have hSv₁ : S.toEuclideanLin v₁ = u₁ := by
        simp only [v₁, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
          mul_nonsing_inv _ hS_det, toLpLin_one, LinearMap.id_apply]
      have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
        have : ‖u₁‖ = 0 := by rw [← hSv₁, h0, map_zero, norm_zero]
        linarith
      have hval : amgApproxMeasure A M_tilde P v₁ = r := by
        rw [amgApproxMeasure_def, energyNorm_eq_norm_cfcSqrt hA.posSemidef v₁, hSv₁, hu₁_norm,
          one_pow, div_one, ← hquad_Y u₁, hu₁_eq]
      exact hval ▸ le_csSup (bddAbove_amgApproxMeasure hA M_tilde P) ⟨v₁, hv₁_ne, rfl⟩
  rw [hK_eq, energyOpNorm_eq_l2_opNorm, hconj_err]; exact ⟨hr1, hnorm_err⟩

/-- When `A` and `M_tilde` are positive definite with `(M_tilde - A).PosSemidef` and `P` is an
injective prolongation from a strictly smaller coarse index set, `1 ≤ amgApproxSup A M_tilde P`. -/
theorem one_le_amgApproxSup {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef) (hM : M_tilde.PosDef)
    (hMA : (M_tilde - A).PosSemidef) {P : Matrix I J 𝕜} (hc : Fintype.card J < Fintype.card I)
    (hP : Function.Injective P.mulVec) : 1 ≤ amgApproxSup A M_tilde P :=
  (fvz_spectral_core hA hM hMA hc hP).1

/-- **Exact Falgout–Vassilevski–Zikatanov two-grid identity**: for positive-definite `A` and
`M_tilde` with `(M_tilde - A).PosSemidef` and injective prolongation `P` on `|J| < |I|`,
`energyOpNorm A (E_c * (1 - M_tilde⁻¹ * A) * E_c) = 1 - 1 / amgApproxSup A M_tilde P`. -/
theorem energyOpNorm_amgErrorPropagation_mul_one_sub_mul_eq {A M_tilde : Matrix I I 𝕜}
    (hA : A.PosDef) (hM : M_tilde.PosDef) (hMA : (M_tilde - A).PosSemidef) {P : Matrix I J 𝕜}
    (hc : Fintype.card J < Fintype.card I) (hP : Function.Injective P.mulVec) :
    energyOpNorm A (amgErrorPropagation Pᴴ A P * (1 - M_tilde⁻¹ * A) *
      amgErrorPropagation Pᴴ A P) = 1 - 1 / amgApproxSup A M_tilde P :=
  (fvz_spectral_core hA hM hMA hc hP).2

end FVZIdentity

/-! ### 4. Brannick–Courant–Fischer Optimal AMG Interpolation -/

section OptimalAMGInterpolation
open scoped Matrix.Norms.L2Operator
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]
/-- Every ascending eigenvalue of `amgPencilMatrix A M_tilde` is strictly positive when both `A`
and `M_tilde` are positive definite. -/
theorem eigenvaluesInc_amgPencilMatrix_pos {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef)
    (hM : M_tilde.PosDef) (k : Fin (Fintype.card I)) :
    0 < (isHermitian_amgPencilMatrix hA.isHermitian M_tilde).eigenvaluesInc k := by
  have hH_pd := posDef_amgPencilMatrix hA hM
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
  have he : hH_pd.isHermitian.eigenvalues (e k.rev) = hH_pd.isHermitian.eigenvalues₀ k.rev := by
    simp only [IsHermitian.eigenvalues, e, Equiv.symm_apply_apply]
  rw [IsHermitian.eigenvaluesInc_congr rfl _ hH_pd.isHermitian, IsHermitian.eigenvaluesInc_def,
    ← he]; exact hH_pd.eigenvalues_pos _
/-- For any Hermitian matrix `A` and positive-definite `M_tilde` with `(M_tilde - A).PosSemidef`,
every ascending eigenvalue of `amgPencilMatrix A M_tilde` is at most `1`. -/
theorem eigenvaluesInc_amgPencilMatrix_le_one {A M_tilde : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hM : M_tilde.PosDef) (hMA : (M_tilde - A).PosSemidef) (k : Fin (Fintype.card I)) :
    (isHermitian_amgPencilMatrix hA M_tilde).eigenvaluesInc k ≤ 1 := by
  have h1H_psd : (1 - amgPencilMatrix A M_tilde).PosSemidef := by
    have heq : 1 - amgPencilMatrix A M_tilde =
        ((CFC.sqrt M_tilde)⁻¹)ᴴ * (M_tilde - A) * (CFC.sqrt M_tilde)⁻¹ := by
      rw [(isHermitian_inv_cfcSqrt M_tilde).eq, amgPencilMatrix_def, Matrix.mul_sub, Matrix.sub_mul,
        inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hM]
    exact heq ▸ hMA.conjTranspose_mul_mul_same (CFC.sqrt M_tilde)⁻¹
  set hH := isHermitian_amgPencilMatrix hA M_tilde
  set hH_sym := isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hH_sym.eigenvectorBasis finrank_euclideanSpace
  have hre := re_inner_nonneg_of_posSemidef h1H_psd (b k.rev)
  rw [map_sub, toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, inner_sub_right, map_sub,
    hH_sym.apply_eigenvectorBasis finrank_euclideanSpace k.rev, inner_smul_right,
    inner_self_eq_norm_sq_to_K, b.norm_eq_one k.rev] at hre
  have hcast : 0 ≤ (1 : ℝ) - hH.eigenvaluesInc k := by
    simpa [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues₀] using hre
  linarith
/-- **Generalized eigenbasis existence**: for any Hermitian matrix `A` and positive-definite
`M_tilde`, there exist `V : Matrix I I 𝕜` and an index equivalence `e : I ≃ Fin (Fintype.card I)`
simultaneously diagonalizing `(A, M_tilde)` in ascending pencil eigenvalue order. -/
theorem exists_generalized_eigenbasis_of_isHermitian_posDef {A M_tilde : Matrix I I 𝕜}
    (hA : A.IsHermitian) (hM : M_tilde.PosDef) :
    ∃ (V : Matrix I I 𝕜) (e : I ≃ Fin (Fintype.card I)),
      Vᴴ * M_tilde * V = 1 ∧
      Vᴴ * A * V =
        diagonal (RCLike.ofReal ∘ ((isHermitian_amgPencilMatrix hA M_tilde).eigenvaluesInc ∘ e)) ∧
      A * V = M_tilde * V *
        diagonal
          (RCLike.ofReal ∘ ((isHermitian_amgPencilMatrix hA M_tilde).eigenvaluesInc ∘ e)) := by
  have hSM_invH := (isHermitian_inv_cfcSqrt M_tilde).eq
  have hSM_det := (isUnit_cfcSqrt_of_posDef hM).2
  have hSM_sq := CFC.sqrt_mul_sqrt_self M_tilde hM.posSemidef.nonneg
  set hH := isHermitian_amgPencilMatrix hA M_tilde
  set U : Matrix I I 𝕜 := (hH.eigenvectorUnitary : Matrix I I 𝕜)
  have hUHU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  let e : I ≃ Fin (Fintype.card I) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))).symm.trans Fin.revPerm
  have heig_eq : hH.eigenvaluesInc ∘ e = hH.eigenvalues := by
    funext i; simp [e, IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvalues]
  set D : Matrix I I 𝕜 := diagonal (RCLike.ofReal ∘ (hH.eigenvaluesInc ∘ e))
  have hH_spec : amgPencilMatrix A M_tilde = U * D * Uᴴ := by
    simpa [D, U, heig_eq, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.spectral_theorem
  have hHU : amgPencilMatrix A M_tilde * U = U * D := by
    rw [hH_spec, Matrix.mul_assoc, hUHU, Matrix.mul_one]
  refine ⟨(CFC.sqrt M_tilde)⁻¹ * U, e, ?_, ?_, ?_⟩
  · calc ((CFC.sqrt M_tilde)⁻¹ * U)ᴴ * M_tilde * ((CFC.sqrt M_tilde)⁻¹ * U)
        = Uᴴ * ((CFC.sqrt M_tilde)⁻¹ * M_tilde * (CFC.sqrt M_tilde)⁻¹) * U := by
          simp only [conjTranspose_mul, hSM_invH, Matrix.mul_assoc]
      _ = 1 := by rw [inv_cfcSqrt_mul_self_mul_inv_cfcSqrt hM, Matrix.mul_one, hUHU]
  · calc ((CFC.sqrt M_tilde)⁻¹ * U)ᴴ * A * ((CFC.sqrt M_tilde)⁻¹ * U)
        = Uᴴ * (amgPencilMatrix A M_tilde * U) := by
          simp only [amgPencilMatrix_def, conjTranspose_mul, hSM_invH, Matrix.mul_assoc]
      _ = D := by rw [hHU, ← Matrix.mul_assoc, hUHU, Matrix.one_mul]
  · have hMV : M_tilde * ((CFC.sqrt M_tilde)⁻¹ * U) = CFC.sqrt M_tilde * U := by
      calc M_tilde * ((CFC.sqrt M_tilde)⁻¹ * U)
          = CFC.sqrt M_tilde * (CFC.sqrt M_tilde * (CFC.sqrt M_tilde)⁻¹) * U := by
            nth_rw 1 [← hSM_sq]; simp only [Matrix.mul_assoc]
        _ = CFC.sqrt M_tilde * U := by rw [mul_nonsing_inv _ hSM_det, Matrix.mul_one]
    have hAV : A * ((CFC.sqrt M_tilde)⁻¹ * U) =
        CFC.sqrt M_tilde * (amgPencilMatrix A M_tilde * U) := by
      calc A * ((CFC.sqrt M_tilde)⁻¹ * U)
          = (CFC.sqrt M_tilde * (CFC.sqrt M_tilde)⁻¹) * A * (CFC.sqrt M_tilde)⁻¹ * U := by
            rw [mul_nonsing_inv _ hSM_det, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [amgPencilMatrix_def, Matrix.mul_assoc]
    rw [hAV, hHU, ← Matrix.mul_assoc, hMV]

private lemma unitary_and_conj_pencil_of_conjTranspose_mul {A M_tilde V : Matrix I I 𝕜}
    (hM : M_tilde.PosDef) {d : Fin (Fintype.card I) → ℝ} {e : I ≃ Fin (Fintype.card I)}
    (hVM : Vᴴ * M_tilde * V = 1) (hVA : Vᴴ * A * V = diagonal (RCLike.ofReal ∘ (d ∘ e))) :
    (CFC.sqrt M_tilde * V)ᴴ * (CFC.sqrt M_tilde * V) = 1 ∧
      (CFC.sqrt M_tilde * V)ᴴ * amgPencilMatrix A M_tilde * (CFC.sqrt M_tilde * V) =
        diagonal (RCLike.ofReal ∘ (d ∘ e)) := by
  have hSM_H := (isHermitian_cfcSqrt M_tilde).eq
  have hSM_det := (isUnit_cfcSqrt_of_posDef hM).2
  refine ⟨?_, ?_⟩
  · calc (CFC.sqrt M_tilde * V)ᴴ * (CFC.sqrt M_tilde * V)
        = Vᴴ * (CFC.sqrt M_tilde * CFC.sqrt M_tilde) * V := by
          rw [conjTranspose_mul, hSM_H]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [CFC.sqrt_mul_sqrt_self M_tilde hM.posSemidef.nonneg, hVM]
  · calc (CFC.sqrt M_tilde * V)ᴴ * amgPencilMatrix A M_tilde * (CFC.sqrt M_tilde * V)
        = Vᴴ * ((CFC.sqrt M_tilde * (CFC.sqrt M_tilde)⁻¹) * A *
            ((CFC.sqrt M_tilde)⁻¹ * CFC.sqrt M_tilde)) * V := by
          rw [amgPencilMatrix_def, conjTranspose_mul, hSM_H]; simp only [Matrix.mul_assoc]
      _ = diagonal (RCLike.ofReal ∘ (d ∘ e)) := by
          rw [mul_nonsing_inv _ hSM_det, nonsing_inv_mul _ hSM_det, Matrix.one_mul, Matrix.mul_one,
            hVA]

/-- **Sorted generalized eigenvalue identification (`*`-congruence form)**: if
`Vᴴ * M_tilde * V = 1` and `Vᴴ * A * V = diagonal (RCLike.ofReal ∘ (d ∘ e))` with `Monotone d`,
then `d` equals the ascending eigenvalue list of `amgPencilMatrix A M_tilde`. -/
theorem eq_eigenvaluesInc_amgPencilMatrix_of_conjTranspose_mul {A M_tilde V : Matrix I I 𝕜}
    (hA : A.IsHermitian) (hM : M_tilde.PosDef) {d : Fin (Fintype.card I) → ℝ} (hd : Monotone d)
    {e : I ≃ Fin (Fintype.card I)} (hVM : Vᴴ * M_tilde * V = 1)
    (hVA : Vᴴ * A * V = diagonal (RCLike.ofReal ∘ (d ∘ e))) :
    d = (isHermitian_amgPencilMatrix hA M_tilde).eigenvaluesInc := by
  obtain ⟨hUHU, hUHU_H⟩ := unitary_and_conj_pencil_of_conjTranspose_mul hM hVM hVA
  set hH := isHermitian_amgPencilMatrix hA M_tilde
  have hD_herm := hUHU_H ▸ isHermitian_conjTranspose_mul_mul (CFC.sqrt M_tilde * V) hH
  have hreidx_eq : Matrix.reindex e e (diagonal (RCLike.ofReal ∘ (d ∘ e))) =
      diagonal (fun r : Fin (Fintype.card I) ↦ (d r : 𝕜)) := by
    ext r s; simp only [reindex_apply, submatrix_apply, diagonal_apply, Function.comp_apply,
      Equiv.apply_symm_apply, e.symm.injective.eq_iff]
  have hD_fin_herm := hreidx_eq ▸ hD_herm.reindex e
  funext k
  have h1 := hH.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hUHU k
  rw [IsHermitian.eigenvaluesInc_congr hUHU_H _ hD_herm] at h1
  have h2 := hD_herm.eigenvaluesInc_reindex e (Fin.cast (Fintype.card_fin _).symm k)
  rw [IsHermitian.eigenvaluesInc_congr hreidx_eq _ hD_fin_herm,
    hD_fin_herm.eigenvaluesInc_diagonal hd] at h2
  simpa only [Fin.cast_cast, Fin.cast_eq_self] using h2.trans h1

/-- **Sorted generalized eigenvalue identification (pencil equation form)**: if
`Vᴴ * M_tilde * V = 1` and `A * V = M_tilde * V * diagonal (RCLike.ofReal ∘ (d ∘ e))` with
`Monotone d`, then `d` equals the ascending eigenvalue list of `amgPencilMatrix A M_tilde`. -/
theorem eq_eigenvaluesInc_amgPencilMatrix_of_mul_eq {A M_tilde V : Matrix I I 𝕜}
    (hA : A.IsHermitian) (hM : M_tilde.PosDef) {d : Fin (Fintype.card I) → ℝ} (hd : Monotone d)
    {e : I ≃ Fin (Fintype.card I)} (hVM : Vᴴ * M_tilde * V = 1)
    (hAV : A * V = M_tilde * V * diagonal (RCLike.ofReal ∘ (d ∘ e))) :
    d = (isHermitian_amgPencilMatrix hA M_tilde).eigenvaluesInc := by
  refine eq_eigenvaluesInc_amgPencilMatrix_of_conjTranspose_mul (e := e) hA hM hd hVM ?_
  calc Vᴴ * A * V = (Vᴴ * M_tilde * V) * diagonal (RCLike.ofReal ∘ (d ∘ e)) := by
        rw [Matrix.mul_assoc, hAV]; simp only [Matrix.mul_assoc]
    _ = diagonal (RCLike.ofReal ∘ (d ∘ e)) := by rw [hVM, Matrix.one_mul]

private lemma energyNorm_sq_inv_cfcSqrt {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef)
    (w : EuclideanSpace 𝕜 I) :
    A.energyNorm (((CFC.sqrt M_tilde)⁻¹).toEuclideanLin w) ^ 2 =
      RCLike.re ⟪(amgPencilMatrix A M_tilde).toEuclideanLin w, w⟫_𝕜 := by
  have hH_sym := isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_amgPencilMatrix hA.isHermitian M_tilde)
  have h1 := inner_toEuclideanLin_toEuclideanLin (CFC.sqrt M_tilde)⁻¹ A w
  rw [(isHermitian_inv_cfcSqrt M_tilde).eq, ← amgPencilMatrix_def, ← hH_sym w w] at h1
  rw [energyNorm_def, Real.sq_sqrt (re_inner_nonneg_of_posSemidef hA.posSemidef _), h1]
private lemma amgApproxMeasure_inv_sqrt {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef)
    (hM : M_tilde.PosDef) (P : Matrix I J 𝕜) (w : EuclideanSpace 𝕜 I) :
    amgApproxMeasure A M_tilde P (((CFC.sqrt M_tilde)⁻¹).toEuclideanLin w) =
      ‖(CFC.sqrt M_tilde * amgErrorPropagation Pᴴ M_tilde P *
          (CFC.sqrt M_tilde)⁻¹).toEuclideanLin w‖ ^ 2 /
        RCLike.re ⟪(amgPencilMatrix A M_tilde).toEuclideanLin w, w⟫_𝕜 := by
  have hnum : M_tilde.energyNorm ((amgErrorPropagation Pᴴ M_tilde P).toEuclideanLin
      (((CFC.sqrt M_tilde)⁻¹).toEuclideanLin w)) =
      ‖(CFC.sqrt M_tilde * amgErrorPropagation Pᴴ M_tilde P *
          (CFC.sqrt M_tilde)⁻¹).toEuclideanLin w‖ := by
    rw [energyNorm_eq_norm_cfcSqrt hM.posSemidef]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
  rw [amgApproxMeasure_def, hnum, energyNorm_sq_inv_cfcSqrt hA w]

/-- **Brannick–Courant–Fischer universal AMG lower bound**: for positive-definite `A` and `M_tilde`,
`Fintype.card J < Fintype.card I`, and any prolongation matrix `P : Matrix I J 𝕜`,
`1 / (isHermitian_amgPencilMatrix hA.isHermitian M_tilde).eigenvaluesInc ⟨Fintype.card J, hc⟩ ≤
amgApproxSup A M_tilde P`. -/
theorem inv_eigenvaluesInc_amgPencilMatrix_le_amgApproxSup {A M_tilde : Matrix I I 𝕜}
    (hA : A.PosDef) (hM : M_tilde.PosDef) (P : Matrix I J 𝕜)
    (hc : Fintype.card J < Fintype.card I) :
    1 / (isHermitian_amgPencilMatrix hA.isHermitian M_tilde).eigenvaluesInc ⟨Fintype.card J, hc⟩ ≤
      amgApproxSup A M_tilde P := by
  set S_M := CFC.sqrt M_tilde
  have hSM_det : IsUnit S_M.det := (isUnit_cfcSqrt_of_posDef hM).2
  set Q_M := S_M * amgErrorPropagation Pᴴ M_tilde P * S_M⁻¹
  let T_PS : EuclideanSpace 𝕜 I →ₗ[𝕜] EuclideanSpace 𝕜 J := (Pᴴ * S_M).toEuclideanLin
  have hU_dim : Fintype.card I - Fintype.card J ≤ Module.finrank 𝕜 (LinearMap.ker T_PS) := by
    have hrank := LinearMap.finrank_range_add_finrank_ker T_PS
    have hle := Submodule.finrank_le (LinearMap.range T_PS)
    rw [finrank_euclideanSpace] at hrank hle; omega
  set hH := isHermitian_amgPencilMatrix hA.isHermitian M_tilde
  set hH_sym := isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hH_sym.eigenvectorBasis finrank_euclideanSpace
  let k_idx : Fin (Fintype.card I) := ⟨Fintype.card J, hc⟩
  set W_low := b.spanIndices ↑(Finset.Ici k_idx.rev)
  have hW_dim : Module.finrank 𝕜 W_low = Fintype.card J + 1 := by
    rw [b.finrank_spanIndices, Fin.card_Ici, Fin.val_rev]; dsimp [k_idx]; omega
  have hinf : LinearMap.ker T_PS ⊓ W_low ≠ ⊥ := Submodule.inf_ne_bot_of_finrank_lt (by
    rw [finrank_euclideanSpace, hW_dim]; omega)
  obtain ⟨z, hz, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzU, hzW⟩ := Submodule.mem_inf.mp hz
  set w : EuclideanSpace 𝕜 I := ((‖z‖⁻¹ : ℝ) : 𝕜) • z
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
  have hQM_w : Q_M.toEuclideanLin w = w := by
    rw [show Q_M = 1 - (S_M * P * (amgCoarseMatrix Pᴴ M_tilde P)⁻¹) * (Pᴴ * S_M) from
      cfcSqrt_amgErrorPropagation_eq hM P, map_sub, toLpLin_one, LinearMap.sub_apply,
      LinearMap.id_apply]
    have hcomp : ((S_M * P * (amgCoarseMatrix Pᴴ M_tilde P)⁻¹) * (Pᴴ * S_M)).toEuclideanLin w =
        (S_M * P * (amgCoarseMatrix Pᴴ M_tilde P)⁻¹).toEuclideanLin (T_PS w) := by
      simp only [T_PS, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, LinearMap.mem_ker.mp ((LinearMap.ker T_PS).smul_mem _ hzU), map_zero, sub_zero]
  have hray_le : RCLike.re ⟪(amgPencilMatrix A M_tilde).toEuclideanLin w, w⟫_𝕜 ≤
      hH.eigenvaluesInc k_idx := by
    have hwW : w ∈ W_low := W_low.smul_mem _ hzW
    have h1 := hH_sym.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
      (fun _ hr ↦ hH_sym.eigenvalues_antitone finrank_euclideanSpace (by simpa using hr)) hwW
    rw [hw_norm, one_pow, mul_one] at h1; exact h1
  set v := (S_M⁻¹).toEuclideanLin w
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hSM_v : S_M.toEuclideanLin v = w := by
      simp only [v, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        mul_nonsing_inv _ hSM_det, toLpLin_one, LinearMap.id_apply]
    have : ‖w‖ = 0 := by rw [← hSM_v, h0, map_zero, norm_zero]
    linarith
  have hray_pos : 0 < RCLike.re ⟪(amgPencilMatrix A M_tilde).toEuclideanLin w, w⟫_𝕜 := by
    rw [← energyNorm_sq_inv_cfcSqrt hA w]
    exact sq_pos_of_pos (lt_of_le_of_ne (A.energyNorm_nonneg v)
      (Ne.symm ((A.energyNorm_eq_zero_iff hA).not.mpr hv_ne)))
  have hle_meas : 1 / hH.eigenvaluesInc k_idx ≤ amgApproxMeasure A M_tilde P v := by
    rw [amgApproxMeasure_inv_sqrt hA hM P w, hQM_w, hw_norm, one_pow]
    exact one_div_le_one_div_of_le hray_pos hray_le
  exact hle_meas.trans (le_csSup (bddAbove_amgApproxMeasure hA M_tilde P) ⟨v, hv_ne, rfl⟩)
end OptimalAMGInterpolation

section OptimalProlongationBase
variable {I J R : Type*} [Fintype I] [Fintype J]
/-- Canonical prolongation matrix `V.submatrix id (fun j ↦ e.symm (Fin.castLE hc (eJ j)))`
extracting the first `|J|` columns of a generalized eigenbasis matrix `V`. -/
def amgOptimalProlongation (V : Matrix I I R) (e : I ≃ Fin (Fintype.card I))
    (eJ : J ≃ Fin (Fintype.card J)) (hc : Fintype.card J ≤ Fintype.card I) : Matrix I J R :=
  V.submatrix id (fun j ↦ e.symm (Fin.castLE hc (eJ j)))
/-- Definitional formula for `Matrix.amgOptimalProlongation`. -/
theorem amgOptimalProlongation_def (V : Matrix I I R) (e : I ≃ Fin (Fintype.card I))
    (eJ : J ≃ Fin (Fintype.card J)) (hc : Fintype.card J ≤ Fintype.card I) :
    amgOptimalProlongation V e eJ hc =
      V.submatrix id (fun j ↦ e.symm (Fin.castLE hc (eJ j))) := rfl
@[simp, grind =] theorem amgOptimalProlongation_apply (V : Matrix I I R)
    (e : I ≃ Fin (Fintype.card I)) (eJ : J ≃ Fin (Fintype.card J))
    (hc : Fintype.card J ≤ Fintype.card I) (i : I) (j : J) :
    amgOptimalProlongation V e eJ hc i j = V i (e.symm (Fin.castLE hc (eJ j))) := rfl
end OptimalProlongationBase
section OptimalProlongationConstructor
variable {I J 𝕜 : Type*} [Fintype I] [Fintype J] [RCLike 𝕜]
/-- When `V` is invertible (`IsUnit V`), `amgOptimalProlongation V e eJ hc` has injective
`mulVec` map. -/
theorem mulVec_amgOptimalProlongation_injective [DecidableEq I] {V : Matrix I I 𝕜} (hV : IsUnit V)
    (e : I ≃ Fin (Fintype.card I)) (eJ : J ≃ Fin (Fintype.card J))
    (hc : Fintype.card J ≤ Fintype.card I) :
    Function.Injective (amgOptimalProlongation V e eJ hc).mulVec := by
  let emb : J → I := fun j ↦ e.symm (Fin.castLE hc (eJ j))
  have hemb_inj : Function.Injective emb := fun j₁ j₂ h ↦
    eJ.injective (Fin.castLE_injective hc (e.symm.injective h))
  let extVec (z : J → 𝕜) : I → 𝕜 := ∑ j : J, z j • Pi.single (emb j) 1
  have hmul_ext (z : J → 𝕜) : (amgOptimalProlongation V e eJ hc) *ᵥ z = V *ᵥ extVec z := by
    symm; change V.mulVecLin (extVec z) = _
    rw [show extVec z = ∑ j : J, z j • Pi.single (emb j) 1 from rfl, map_sum]; ext i
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, mulVecLin_apply,
      mulVec_single_one, col_apply, smul_eq_mul, mulVec, dotProduct, amgOptimalProlongation_apply,
      emb, mul_comm (z _)]
  have hext_eval (z : J → 𝕜) (j₀ : J) : extVec z (emb j₀) = z j₀ := by
    classical
    simp only [extVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_boole,
      hemb_inj.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  intro x y hxy; rw [hmul_ext x, hmul_ext y] at hxy
  have heq := mulVec_injective_of_isUnit hV hxy
  ext j₀; rw [← hext_eval x j₀, ← hext_eval y j₀, heq]
/-- The column space of `amgOptimalProlongation V e eJ hc.le` coincides with the span of the first
`|J|` columns of `V` ordered along `e`. -/
theorem range_mulVecLin_amgOptimalProlongation (V : Matrix I I 𝕜) (e : I ≃ Fin (Fintype.card I))
    (eJ : J ≃ Fin (Fintype.card J)) (hc : Fintype.card J < Fintype.card I) :
    LinearMap.range (amgOptimalProlongation V e eJ hc.le).mulVecLin =
      Submodule.span 𝕜
        {fun i ↦ V i (e.symm ⟨k, Nat.lt_trans hk hc⟩) | (k : ℕ) (hk : k < Fintype.card J)} := by
  classical
  let P_opt := amgOptimalProlongation V e eJ hc.le
  have hset : Set.range (fun j : J ↦ fun i : I ↦ P_opt i j) =
      {fun i ↦ V i (e.symm ⟨k, Nat.lt_trans hk hc⟩) | (k : ℕ) (hk : k < Fintype.card J)} := by
    ext colVec; constructor
    · rintro ⟨j, rfl⟩; exact ⟨(eJ j).val, (eJ j).isLt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨eJ.symm ⟨k, hk⟩, funext fun i ↦ by simp [P_opt, amgOptimalProlongation_apply]⟩
  rw [← hset]; apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    rw [show P_opt.mulVecLin y = ∑ j : J, y j • (fun i : I ↦ P_opt i j) by
      ext i; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, funext fun i ↦ by simp [P_opt, mulVec_single]⟩
end OptimalProlongationConstructor
section OptimalAMGAttainment
open scoped Matrix.Norms.L2Operator
variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]
private lemma isUnit_of_conjTranspose_mul_eq_one (M_tilde V : Matrix I I 𝕜)
    (hVM : Vᴴ * M_tilde * V = 1) : IsUnit V ∧ IsUnit V.det := by
  have h1 : (Vᴴ * M_tilde * V).det = 1 := by rw [hVM, det_one]
  rw [det_mul, det_mul] at h1
  have hdet : IsUnit V.det := Ne.isUnit fun h0 ↦ by simp [h0] at h1
  exact ⟨V.isUnit_iff_isUnit_det.mpr hdet, hdet⟩
private lemma norm_sq_projection_le {Q : Matrix I I 𝕜} (hQH : Q.IsHermitian) (hQ2 : Q * Q = Q)
    (z : EuclideanSpace 𝕜 I) : ‖Q.toEuclideanLin z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have horth : ⟪Q.toEuclideanLin z, (1 - Q).toEuclideanLin z⟫_𝕜 = 0 := by
    have hmul : Qᴴ * (1 - Q) = 0 := by rw [hQH.eq, Matrix.mul_sub, Matrix.mul_one, hQ2, sub_self]
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint]
    have hcomp : Qᴴ.toEuclideanLin ((1 - Q).toEuclideanLin z) =
        (Qᴴ * (1 - Q)).toEuclideanLin z := by
      simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, hmul, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hsum : z = Q.toEuclideanLin z + (1 - Q).toEuclideanLin z := by simp [map_sub, toLpLin_one]
  have hpyth : ‖z‖ ^ 2 = ‖Q.toEuclideanLin z‖ ^ 2 + ‖(1 - Q).toEuclideanLin z‖ ^ 2 := by
    conv_lhs => rw [hsum]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  linarith [sq_nonneg ‖(1 - Q).toEuclideanLin z‖]
/-- **Sharp AMG approximation attainment**: if `V` simultaneously diagonalizes `(A, M_tilde)` with
monotone generalized eigenvalues `d` along `e`, then every injective prolongation `P_sharp` whose
column space equals the span of the first `|J|` columns of `V` attains
`amgApproxSup A M_tilde P_sharp = 1 / d ⟨Fintype.card J, hc⟩`. -/
theorem amgApproxSup_eq_inv_of_range_eq {A M_tilde V : Matrix I I 𝕜} (hA : A.PosDef)
    (hM : M_tilde.PosDef) {d : Fin (Fintype.card I) → ℝ} (hd : Monotone d)
    {e : I ≃ Fin (Fintype.card I)} (hVM : Vᴴ * M_tilde * V = 1)
    (hVA : Vᴴ * A * V = diagonal (RCLike.ofReal ∘ (d ∘ e)))
    {P_sharp : Matrix I J 𝕜} (hc : Fintype.card J < Fintype.card I)
    (hP : Function.Injective P_sharp.mulVec)
    (hrange : LinearMap.range P_sharp.mulVecLin =
      Submodule.span 𝕜
        {fun i ↦ V i (e.symm ⟨k, Nat.lt_trans hk hc⟩) | (k : ℕ) (hk : k < Fintype.card J)}) :
    amgApproxSup A M_tilde P_sharp = 1 / d ⟨Fintype.card J, hc⟩ := by
  have hd_eq := eq_eigenvaluesInc_amgPencilMatrix_of_conjTranspose_mul hA.isHermitian hM hd hVM hVA
  have hd_pos : ∀ k, 0 < d k := fun k ↦ hd_eq ▸ eigenvaluesInc_amgPencilMatrix_pos hA hM k
  apply le_antisymm
  · have : Nonempty I := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hc)
    rw [amgApproxSup_def]
    refine csSup_le (nonempty_amgApproxMeasure A M_tilde P_sharp) fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_
    set S_M := CFC.sqrt M_tilde
    have hSM_det : IsUnit S_M.det := (isUnit_cfcSqrt_of_posDef hM).2
    set w := S_M.toEuclideanLin v
    have hv_eq : v = (S_M⁻¹).toEuclideanLin w := by
      simp only [w, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
        nonsing_inv_mul _ hSM_det, toLpLin_one, LinearMap.id_apply]
    obtain ⟨hUHU, hUHU_H⟩ := unitary_and_conj_pencil_of_conjTranspose_mul hM hVM hVA
    set U := S_M * V; have hUUH : U * Uᴴ = 1 := mul_eq_one_comm.mp hUHU
    set y : EuclideanSpace 𝕜 I := Uᴴ.toEuclideanLin w
    have hw_Uy : U.toEuclideanLin y = w := by
      simp only [y, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hUUH, toLpLin_one,
        LinearMap.id_apply]
    have hray_w : RCLike.re ⟪(amgPencilMatrix A M_tilde).toEuclideanLin w, w⟫_𝕜 =
        ∑ i : I, ‖y i‖ ^ 2 * d (e i) := by
      have hH_sym := isSymmetric_toEuclideanLin_iff.mpr
        (isHermitian_amgPencilMatrix hA.isHermitian M_tilde)
      have hD_sym := isSymmetric_toEuclideanLin_iff.mpr
        (hUHU_H ▸ isHermitian_conjTranspose_mul_mul U
          (isHermitian_amgPencilMatrix hA.isHermitian M_tilde))
      rw [← hw_Uy, hH_sym (U.toEuclideanLin y) (U.toEuclideanLin y),
        inner_toEuclideanLin_toEuclideanLin, hUHU_H, ← hD_sym y y]
      exact re_inner_toEuclideanLin_diagonal_apply_self (d ∘ e) y
    have hray_pos : 0 < RCLike.re ⟪(amgPencilMatrix A M_tilde).toEuclideanLin w, w⟫_𝕜 := by
      rw [← energyNorm_sq_inv_cfcSqrt hA w, ← hv_eq]
      exact sq_pos_of_pos (lt_of_le_of_ne (A.energyNorm_nonneg v)
        (Ne.symm ((A.energyNorm_eq_zero_iff hA).not.mpr hv)))
    set Q_M := S_M * amgErrorPropagation P_sharpᴴ M_tilde P_sharp * S_M⁻¹
    obtain ⟨hQM_herm, hQM_idem⟩ := isHermitian_and_idem_sqrt_amgErrorPropagation hM hP
    let y_head : EuclideanSpace 𝕜 I :=
      WithLp.toLp 2 fun i ↦ if (e i).val < Fintype.card J then y.ofLp i else 0
    let y_tail : EuclideanSpace 𝕜 I :=
      WithLp.toLp 2 fun i ↦ if (e i).val < Fintype.card J then 0 else y.ofLp i
    have hy_split : y = y_head + y_tail := by
      ext i; by_cases hi : (e i).val < Fintype.card J <;> simp [y_head, y_tail, hi]
    have hQM_head : Q_M.toEuclideanLin (U.toEuclideanLin y_head) = 0 := by
      have hVy_mem : V.mulVecLin y_head.ofLp ∈ LinearMap.range P_sharp.mulVecLin := by
        rw [hrange, show V.mulVecLin y_head.ofLp = ∑ i : I, y_head.ofLp i • (fun r : I ↦ V r i) by
          ext r; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        by_cases hi : (e i).val < Fintype.card J
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(e i).val, hi, by ext r; simp⟩)
        · simp [y_head, hi]
      obtain ⟨z_c, hzc⟩ := hVy_mem
      have hEM_V : amgErrorPropagation P_sharpᴴ M_tilde P_sharp *ᵥ (V *ᵥ y_head.ofLp) = 0 := by
        change amgErrorPropagation P_sharpᴴ M_tilde P_sharp *ᵥ (V.mulVecLin y_head.ofLp) = 0
        rw [← hzc, mulVecLin_apply, mulVec_mulVec,
          amgErrorPropagation_mul_prolongation (posDef_amgCoarseMatrix hM hP).isUnit, zero_mulVec]
      have hQMU : Q_M * U = S_M * amgErrorPropagation P_sharpᴴ M_tilde P_sharp * V := by
        calc Q_M * U = S_M * amgErrorPropagation P_sharpᴴ M_tilde P_sharp * (S_M⁻¹ * S_M) * V := by
              simp only [Q_M, U, Matrix.mul_assoc]
          _ = _ := by rw [nonsing_inv_mul _ hSM_det, Matrix.mul_one]
      have hcomp : Q_M.toEuclideanLin (U.toEuclideanLin y_head) =
          (Q_M * U).toEuclideanLin y_head := by
        simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
      rw [hcomp, hQMU]; ext r
      simp only [toLpLin_apply, WithLp.ofLp_zero, Pi.zero_apply, Matrix.mul_assoc, ← mulVec_mulVec,
        hEM_V, mulVec_zero]
    have hU_norm_tail : ‖U.toEuclideanLin y_tail‖ ^ 2 = ‖y_tail‖ ^ 2 := by
      have hinner : ⟪U.toEuclideanLin y_tail, U.toEuclideanLin y_tail⟫_𝕜 = ⟪y_tail, y_tail⟫_𝕜 := by
        simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hUHU] using
          inner_toEuclideanLin_toEuclideanLin U 1 y_tail
      simpa [inner_self_eq_norm_sq_to_K] using congrArg RCLike.re hinner
    have hQM_le : ‖Q_M.toEuclideanLin w‖ ^ 2 ≤ ‖y_tail‖ ^ 2 := by
      rw [show Q_M.toEuclideanLin w = Q_M.toEuclideanLin (U.toEuclideanLin y_tail) by
        rw [← hw_Uy, hy_split, map_add, map_add, hQM_head, zero_add], ← hU_norm_tail]
      exact norm_sq_projection_le hQM_herm hQM_idem _
    let d_opt := d ⟨Fintype.card J, hc⟩
    have hd_opt_pos : 0 < d_opt := hd_pos ⟨Fintype.card J, hc⟩
    have htail_le_ray : d_opt * ‖y_tail‖ ^ 2 ≤
        RCLike.re ⟪(amgPencilMatrix A M_tilde).toEuclideanLin w, w⟫_𝕜 := by
      rw [hray_w, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : (e i).val < Fintype.card J
      · simp only [y_tail, hi, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg (sq_nonneg _) (hd_pos (e i)).le
      · have hle_idx : (⟨Fintype.card J, hc⟩ : Fin (Fintype.card I)) ≤ e i := by
          rw [Fin.le_def]; dsimp; omega
        rw [show ‖y_tail i‖ = ‖y i‖ by simp [y_tail, hi], mul_comm d_opt]
        exact mul_le_mul_of_nonneg_left (hd hle_idx) (sq_nonneg _)
    rw [hv_eq, amgApproxMeasure_inv_sqrt hA hM P_sharp w, div_le_iff₀ hray_pos, one_div,
      le_inv_mul_iff₀ hd_opt_pos]
    exact (mul_le_mul_of_nonneg_left hQM_le hd_opt_pos.le).trans htail_le_ray
  · rw [hd_eq]; exact inv_eigenvaluesInc_amgPencilMatrix_le_amgApproxSup hA hM P_sharp hc

/-- **Variational `IsLeast` optimality of `amgApproxSup`**: over all injective prolongations
`P : Matrix I J 𝕜` (`|J| < |I|`), the minimum value of `amgApproxSup A M_tilde P` is
`1 / (isHermitian_amgPencilMatrix hA.isHermitian M_tilde).eigenvaluesInc ⟨Fintype.card J, hc⟩`. -/
theorem isLeast_amgApproxSup {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef) (hM : M_tilde.PosDef)
    (hc : Fintype.card J < Fintype.card I) :
    IsLeast {amgApproxSup A M_tilde P | (P : Matrix I J 𝕜) (_ : Function.Injective P.mulVec)}
      (1 / (isHermitian_amgPencilMatrix hA.isHermitian M_tilde).eigenvaluesInc
        ⟨Fintype.card J, hc⟩) := by
  obtain ⟨V, e, hVM, hVA, -⟩ :=
    exists_generalized_eigenbasis_of_isHermitian_posDef hA.isHermitian hM
  let eJ : J ≃ Fin (Fintype.card J) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card J))).symm
  let P_opt := amgOptimalProlongation V e eJ hc.le
  have hP_inj := mulVec_amgOptimalProlongation_injective
    (isUnit_of_conjTranspose_mul_eq_one M_tilde V hVM).1 e eJ hc.le
  set hH := isHermitian_amgPencilMatrix hA.isHermitian M_tilde
  refine ⟨⟨P_opt, hP_inj, amgApproxSup_eq_inv_of_range_eq hA hM hH.eigenvaluesInc_mono hVM hVA hc
    hP_inj (range_mulVecLin_amgOptimalProlongation V e eJ hc)⟩, fun _ ⟨P, _, hr⟩ ↦
    hr ▸ inv_eigenvaluesInc_amgPencilMatrix_le_amgApproxSup hA hM P hc⟩

/-- **`sInf` characterization of optimal AMG approximation**: the infimum of
`amgApproxSup A M_tilde P` over injective prolongations equals
`1 / (isHermitian_amgPencilMatrix hA.isHermitian M_tilde).eigenvaluesInc ⟨Fintype.card J, hc⟩`. -/
theorem sInf_amgApproxSup_eq {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef) (hM : M_tilde.PosDef)
    (hc : Fintype.card J < Fintype.card I) :
    sInf {amgApproxSup A M_tilde P | (P : Matrix I J 𝕜) (_ : Function.Injective P.mulVec)} =
      1 / (isHermitian_amgPencilMatrix hA.isHermitian M_tilde).eigenvaluesInc
        ⟨Fintype.card J, hc⟩ :=
  (isLeast_amgApproxSup hA hM hc).csInf_eq
/-- **Universal Brannick–Courant–Fischer two-grid contraction lower bound**: when `A` and `M_tilde`
are positive definite with `(M_tilde - A).PosSemidef` and `P` is injective (`|J| < |I|`),
`1 - λ_{n_c + 1} ≤ energyOpNorm A (E_c * (1 - M_tilde⁻¹ * A) * E_c)`. -/
theorem energyOpNorm_optimal_amg_le {A M_tilde : Matrix I I 𝕜} (hA : A.PosDef)
    (hM : M_tilde.PosDef) (hMA : (M_tilde - A).PosSemidef) {P : Matrix I J 𝕜}
    (hc : Fintype.card J < Fintype.card I) (hP : Function.Injective P.mulVec) :
    1 - (isHermitian_amgPencilMatrix hA.isHermitian M_tilde).eigenvaluesInc ⟨Fintype.card J, hc⟩ ≤
      energyOpNorm A
        (amgErrorPropagation Pᴴ A P * (1 - M_tilde⁻¹ * A) * amgErrorPropagation Pᴴ A P) := by
  rw [energyOpNorm_amgErrorPropagation_mul_one_sub_mul_eq hA hM hMA hc hP]
  have h1 := one_div_le_one_div_of_le
    (one_div_pos.mpr (eigenvaluesInc_amgPencilMatrix_pos hA hM ⟨Fintype.card J, hc⟩))
    (inv_eigenvaluesInc_amgPencilMatrix_le_amgApproxSup hA hM P hc)
  rw [one_div_one_div] at h1; linarith
private lemma amgErrorPropagation_mul_one_sub_mul_eq_left_of_range_eq {A M_tilde V : Matrix I I 𝕜}
    (hA : A.PosDef) (hM : M_tilde.PosDef) {d : Fin (Fintype.card I) → ℝ}
    {e : I ≃ Fin (Fintype.card I)} (hVM : Vᴴ * M_tilde * V = 1)
    (hVA : Vᴴ * A * V = diagonal (RCLike.ofReal ∘ (d ∘ e)))
    {P_sharp : Matrix I J 𝕜} (hc : Fintype.card J < Fintype.card I)
    (hP : Function.Injective P_sharp.mulVec)
    (hrange : LinearMap.range P_sharp.mulVecLin =
      Submodule.span 𝕜
        {fun i ↦ V i (e.symm ⟨k, Nat.lt_trans hk hc⟩) | (k : ℕ) (hk : k < Fintype.card J)}) :
    amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A) *
        amgErrorPropagation P_sharpᴴ A P_sharp =
      amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A) := by
  have hVH_det : IsUnit Vᴴ.det := by
    rw [det_conjTranspose]; exact (isUnit_of_conjTranspose_mul_eq_one M_tilde V hVM).2.star
  have hM_det : IsUnit M_tilde.det := M_tilde.isUnit_iff_isUnit_det.mp hM.isUnit
  set D : Matrix I I 𝕜 := diagonal (RCLike.ofReal ∘ (d ∘ e))
  have hAV : A * V = M_tilde * V * D := by
    have hVHM_inv : (Vᴴ)⁻¹ = M_tilde * V :=
      Matrix.inv_eq_right_inv (by simpa only [Matrix.mul_assoc] using hVM)
    calc A * V = ((Vᴴ)⁻¹ * Vᴴ) * (A * V) := by rw [nonsing_inv_mul _ hVH_det, Matrix.one_mul]
      _ = M_tilde * V * D := by simp only [Matrix.mul_assoc, ← hVA, hVHM_inv]
  have hMinvAV : (M_tilde⁻¹ * A) * V = V * D := by
    calc (M_tilde⁻¹ * A) * V = (M_tilde⁻¹ * M_tilde) * V * D := by
          rw [Matrix.mul_assoc, hAV]; simp only [Matrix.mul_assoc]
      _ = V * D := by rw [nonsing_inv_mul _ hM_det, Matrix.one_mul]
  have hinv_span : ∀ x ∈ LinearMap.range P_sharp.mulVecLin,
      (1 - M_tilde⁻¹ * A).mulVecLin x ∈ LinearMap.range P_sharp.mulVecLin := by
    rw [hrange]; intro x hx
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨k, hk, rfl⟩
    let i₀ : I := e.symm ⟨k, Nat.lt_trans hk hc⟩
    have h1 : (M_tilde⁻¹ * A) *ᵥ (fun i ↦ V i i₀) = (d (e i₀) : 𝕜) • (fun i ↦ V i i₀) := by
      ext i; have hentry := congrFun (congrFun hMinvAV i) i₀
      dsimp only [D] at hentry; rw [mul_diagonal] at hentry
      simpa only [mulVec, dotProduct, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, mul_comm,
        Function.comp_apply] using hentry
    rw [show (1 - M_tilde⁻¹ * A).mulVecLin (fun i ↦ V i i₀) =
        ((1 - d (e i₀) : ℝ) : 𝕜) • (fun i ↦ V i i₀) by
      ext i; have hi := congrFun h1 i
      simp only [mulVecLin_apply, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
        RCLike.ofReal_sub, RCLike.ofReal_one] at hi ⊢
      rw [hi, sub_smul, one_smul]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
  set Ec := amgErrorPropagation P_sharpᴴ A P_sharp
  have hAc := (posDef_amgCoarseMatrix hA hP).isUnit
  have hEc_zero : Ec * (1 - M_tilde⁻¹ * A) * P_sharp = 0 := by
    apply Matrix.ext_of_mulVec_single; intro j
    obtain ⟨y, hy⟩ := hinv_span _ ⟨Pi.single j 1, rfl⟩
    rw [zero_mulVec]
    change (Ec * (1 - M_tilde⁻¹ * A) * P_sharp) *ᵥ Pi.single j 1 = 0
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVecLin_apply (1 - M_tilde⁻¹ * A),
      ← mulVecLin_apply P_sharp, ← hy, mulVecLin_apply, mulVec_mulVec,
      amgErrorPropagation_mul_prolongation hAc, zero_mulVec]
  nth_rw 2 [show Ec = 1 - amgCoarseCorrection P_sharpᴴ A P_sharp * A from
    amgErrorPropagation_def P_sharpᴴ A P_sharp]
  rw [amgCoarseCorrection_def, Matrix.mul_sub, Matrix.mul_one,
    show Ec * (1 - M_tilde⁻¹ * A) * (P_sharp * (amgCoarseMatrix P_sharpᴴ A P_sharp)⁻¹ *
        P_sharpᴴ * A) = (Ec * (1 - M_tilde⁻¹ * A) * P_sharp) *
        ((amgCoarseMatrix P_sharpᴴ A P_sharp)⁻¹ * P_sharpᴴ * A) by simp only [Matrix.mul_assoc],
    hEc_zero, Matrix.zero_mul, sub_zero]
/-- **Brannick–Courant–Fischer optimal AMG contraction rate**: when `(M_tilde - A).PosSemidef` and
`P_sharp` spans the first `|J|` generalized eigenvectors of `(A, M_tilde)`, the projected two-grid
error propagator achieves optimal $A$-energy norm `1 - d ⟨Fintype.card J, hc⟩`, minimizing over all
injective prolongations `P`. -/
theorem energyOpNorm_optimal_amg_eq {A M_tilde V : Matrix I I 𝕜} (hA : A.PosDef)
    (hM : M_tilde.PosDef) (hMA : (M_tilde - A).PosSemidef) {d : Fin (Fintype.card I) → ℝ}
    (hd : Monotone d) {e : I ≃ Fin (Fintype.card I)} (hVM : Vᴴ * M_tilde * V = 1)
    (hVA : Vᴴ * A * V = diagonal (RCLike.ofReal ∘ (d ∘ e)))
    {P_sharp : Matrix I J 𝕜} (hc : Fintype.card J < Fintype.card I)
    (hP_sharp : Function.Injective P_sharp.mulVec)
    (hrange : LinearMap.range P_sharp.mulVecLin =
      Submodule.span 𝕜
        {fun i ↦ V i (e.symm ⟨k, Nat.lt_trans hk hc⟩) | (k : ℕ) (hk : k < Fintype.card J)}) :
    energyOpNorm A (amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A) *
        amgErrorPropagation P_sharpᴴ A P_sharp) = 1 - d ⟨Fintype.card J, hc⟩ ∧
      ∀ P : Matrix I J 𝕜, Function.Injective P.mulVec →
        energyOpNorm A (amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A) *
            amgErrorPropagation P_sharpᴴ A P_sharp) ≤
          energyOpNorm A
            (amgErrorPropagation Pᴴ A P * (1 - M_tilde⁻¹ * A) * amgErrorPropagation Pᴴ A P) := by
  have hd_eq := eq_eigenvaluesInc_amgPencilMatrix_of_conjTranspose_mul hA.isHermitian hM hd hVM hVA
  have hopt : energyOpNorm A (amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A) *
      amgErrorPropagation P_sharpᴴ A P_sharp) = 1 - d ⟨Fintype.card J, hc⟩ := by
    rw [energyOpNorm_amgErrorPropagation_mul_one_sub_mul_eq hA hM hMA hc hP_sharp,
      amgApproxSup_eq_inv_of_range_eq hA hM hd hVM hVA hc hP_sharp hrange, one_div_one_div]
  refine ⟨hopt, fun P hP ↦ ?_⟩; rw [hopt, hd_eq]
  exact energyOpNorm_optimal_amg_le hA hM hMA hc hP
/-- **Single-sided optimal AMG contraction rate**: under the hypotheses of
`energyOpNorm_optimal_amg_eq`, `energyOpNorm A (E_c(P_sharpᴴ, A, P_sharp) * (1 - M_tilde⁻¹ * A))`
also equals `1 - d ⟨Fintype.card J, hc⟩`. -/
theorem energyOpNorm_optimal_amg_mul_one_sub_eq {A M_tilde V : Matrix I I 𝕜} (hA : A.PosDef)
    (hM : M_tilde.PosDef) (hMA : (M_tilde - A).PosSemidef) {d : Fin (Fintype.card I) → ℝ}
    (hd : Monotone d) {e : I ≃ Fin (Fintype.card I)} (hVM : Vᴴ * M_tilde * V = 1)
    (hVA : Vᴴ * A * V = diagonal (RCLike.ofReal ∘ (d ∘ e)))
    {P_sharp : Matrix I J 𝕜} (hc : Fintype.card J < Fintype.card I)
    (hP_sharp : Function.Injective P_sharp.mulVec)
    (hrange : LinearMap.range P_sharp.mulVecLin =
      Submodule.span 𝕜
        {fun i ↦ V i (e.symm ⟨k, Nat.lt_trans hk hc⟩) | (k : ℕ) (hk : k < Fintype.card J)}) :
    energyOpNorm A (amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A)) =
      1 - d ⟨Fintype.card J, hc⟩ := by
  rw [← amgErrorPropagation_mul_one_sub_mul_eq_left_of_range_eq hA hM hVM hVA hc hP_sharp hrange]
  exact (energyOpNorm_optimal_amg_eq hA hM hMA hd hVM hVA hc hP_sharp hrange).1
end OptimalAMGAttainment
/-! ### 5. Concrete $2 \times 1$ Optimal vs. Suboptimal AMG Witness -/
section FinTwoWitness
/-- **Concrete $2 \times 1$ optimal vs. suboptimal AMG witness**: over `ℝ`, with
`A = diagonal ![1, 2]`, `M_tilde = (4 : ℝ) • 1`, `P_sharp = of ![![1], ![0]]`, and
`P_bad = of ![![0], ![1]]`, `P_sharp` achieves `amgApproxSup A M_tilde P_sharp = 2` and optimal
contraction rate `1 / 2`, whereas `P_bad` yields strictly worse contraction rate `3 / 4`. -/
theorem exists_optimal_vs_suboptimal_amg_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let M_tilde : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    let P_sharp : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let P_bad : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
    A.PosDef ∧ M_tilde.PosDef ∧ (M_tilde - A).PosSemidef ∧
      Function.Injective P_sharp.mulVec ∧ Function.Injective P_bad.mulVec ∧
      amgApproxSup A M_tilde P_sharp = 2 ∧
      energyOpNorm A (amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A) *
        amgErrorPropagation P_sharpᴴ A P_sharp) = 1 / 2 ∧
      energyOpNorm A (amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A)) = 1 / 2 ∧
      amgApproxSup A M_tilde P_bad = 4 ∧
      energyOpNorm A (amgErrorPropagation P_badᴴ A P_bad * (1 - M_tilde⁻¹ * A) *
        amgErrorPropagation P_badᴴ A P_bad) = 3 / 4 ∧
      (1 / 2 : ℝ) < 3 / 4 := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  set M_tilde : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  set P_sharp : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  set P_bad : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hM : M_tilde.PosDef := by
    rw [show M_tilde = diagonal ![4, 4] by ext i j; fin_cases i <;> fin_cases j <;> simp [M_tilde]]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hMA : (M_tilde - A).PosSemidef := by
    rw [show M_tilde - A = diagonal ![3, 2] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M_tilde, A] <;> norm_num]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hP_sharp : Function.Injective P_sharp.mulVec := fun u v huv ↦ by
    ext j; fin_cases j; simpa [P_sharp, mulVec, dotProduct] using congrFun huv 0
  have hP_bad : Function.Injective P_bad.mulVec := fun u v huv ↦ by
    ext j; fin_cases j; simpa [P_bad, mulVec, dotProduct] using congrFun huv 1
  let V : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • 1
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := (finCongr (Fintype.card_fin 2)).symm
  let d : Fin (Fintype.card (Fin 2)) → ℝ := fun k ↦ ![1 / 4, 1 / 2] (e.symm k)
  have hd : Monotone d := fun a b hab ↦ by
    obtain ⟨ia, rfl⟩ := e.surjective a; obtain ⟨ib, rfl⟩ := e.surjective b
    have hle : ia ≤ ib := hab
    simp only [d, Equiv.symm_apply_apply]; fin_cases ia <;> fin_cases ib <;> simp_all; norm_num
  have hVM : Vᴴ * M_tilde * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, M_tilde, Matrix.mul_apply] <;> norm_num
  have hVA : Vᴴ * A * V = diagonal (RCLike.ofReal ∘ (d ∘ e)) := by
    have hde : RCLike.ofReal ∘ (d ∘ e) = (![1 / 4, 1 / 2] : Fin 2 → ℝ) := by
      funext i; simp only [Function.comp_apply, d, Equiv.symm_apply_apply, RCLike.ofReal_real_eq_id,
        id_eq]
    rw [hde]; ext i j; fin_cases i <;> fin_cases j <;> simp [V, A, Matrix.mul_apply]; norm_num
  have hc : Fintype.card (Fin 1) < Fintype.card (Fin 2) := by decide
  have hrange : LinearMap.range P_sharp.mulVecLin =
      Submodule.span ℝ {fun i ↦ V i (e.symm ⟨k, Nat.lt_trans hk hc⟩) |
        (k : ℕ) (hk : k < Fintype.card (Fin 1))} := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [show P_sharp.mulVecLin y = (2 * y 0) • (fun i : Fin 2 ↦ V i 0) by
        ext i; fin_cases i <;> simp [P_sharp, V, mulVec, dotProduct]; ring]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by decide, by ext i; simp [e]⟩)
    · rw [Submodule.span_le]; rintro _ ⟨k, hk, rfl⟩
      have hk0 : k = 0 := by simp only [Fintype.card_fin] at hk; omega
      subst hk0; exact ⟨![2⁻¹], by ext i; fin_cases i <;> simp [P_sharp, V, e, mulVec, dotProduct]⟩
  have hd1 : d ⟨Fintype.card (Fin 1), hc⟩ = 1 / 2 := by simp [d, e]
  have hK_sharp : amgApproxSup A M_tilde P_sharp = 2 := by
    rw [amgApproxSup_eq_inv_of_range_eq hA hM hd hVM hVA hc hP_sharp hrange, hd1]; norm_num
  have hrate_sharp : energyOpNorm A (amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A) *
      amgErrorPropagation P_sharpᴴ A P_sharp) = 1 / 2 := by
    rw [(energyOpNorm_optimal_amg_eq hA hM hMA hd hVM hVA hc hP_sharp hrange).1, hd1]; norm_num
  have hrate_sharp_post :
      energyOpNorm A (amgErrorPropagation P_sharpᴴ A P_sharp * (1 - M_tilde⁻¹ * A)) = 1 / 2 := by
    rw [energyOpNorm_optimal_amg_mul_one_sub_eq hA hM hMA hd hVM hVA hc hP_sharp hrange, hd1]
    norm_num
  have hK_bad : amgApproxSup A M_tilde P_bad = 4 := by
    have hMc : amgCoarseMatrix P_badᴴ M_tilde P_bad = Matrix.of ![![(4 : ℝ)]] := by
      ext i j; fin_cases i; fin_cases j
      simp [amgCoarseMatrix_def, P_bad, M_tilde, Matrix.mul_apply, Fin.sum_univ_two]
    have hMc_inv : (amgCoarseMatrix P_badᴴ M_tilde P_bad)⁻¹ = Matrix.of ![![(4⁻¹ : ℝ)]] :=
      Matrix.inv_eq_right_inv (by
        rw [hMc]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
    have hEM_bad : amgErrorPropagation P_badᴴ M_tilde P_bad = diagonal ![1, 0] := by
      rw [amgErrorPropagation_def, amgCoarseCorrection_def, hMc_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [M_tilde, Matrix.mul_apply]; norm_num [P_bad])
    rw [amgApproxSup_def]; apply le_antisymm
    · refine csSup_le (nonempty_amgApproxMeasure A M_tilde P_bad) fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_
      have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h; exact hv (by ext i; fin_cases i <;> simp [h.1, h.2])
      have hden_eq : A.energyNorm v ^ 2 = v 0 ^ 2 + 2 * v 1 ^ 2 := by
        rw [energyNorm_def, RCLike.re_to_real, show ⟪v, A.toEuclideanLin v⟫_ℝ =
          v 0 ^ 2 + 2 * v 1 ^ 2 by
          simp [A, PiLp.inner_apply, toLpLin_apply, mulVec_diagonal, Fin.sum_univ_two]; ring,
          Real.sq_sqrt (by positivity)]
      have hnum_eq : M_tilde.energyNorm ((amgErrorPropagation P_badᴴ M_tilde P_bad).toEuclideanLin
          v) ^ 2 = 4 * v 0 ^ 2 := by
        rw [hEM_bad]; set u := (diagonal (![1, 0] : Fin 2 → ℝ)).toEuclideanLin v
        rw [energyNorm_def, RCLike.re_to_real, show ⟪u, M_tilde.toEuclideanLin u⟫_ℝ = 4 * v 0 ^ 2 by
          simp [u, M_tilde, PiLp.inner_apply, toLpLin_apply, mulVec_diagonal, Fin.sum_univ_two]
          ring, Real.sq_sqrt (by positivity)]
      have hden_pos : 0 < v 0 ^ 2 + 2 * v 1 ^ 2 := by
        rcases hv_ne with h0 | h1
        · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
      rw [amgApproxMeasure_def, hnum_eq, hden_eq, div_le_iff₀ hden_pos]; nlinarith [sq_nonneg (v 1)]
    · let v₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
        have := congrFun (congrArg WithLp.ofLp h0) 0; simp [v₀, EuclideanSpace.single] at this
      have hval : amgApproxMeasure A M_tilde P_bad v₀ = 4 := by
        rw [amgApproxMeasure_def, hEM_bad, energyNorm_def, energyNorm_def]
        simp [v₀, A, M_tilde, EuclideanSpace.single, PiLp.inner_apply, toLpLin_apply]
      exact hval ▸ le_csSup (bddAbove_amgApproxMeasure hA M_tilde P_bad) ⟨v₀, hv₀_ne, rfl⟩
  have hrate_bad : energyOpNorm A (amgErrorPropagation P_badᴴ A P_bad * (1 - M_tilde⁻¹ * A) *
      amgErrorPropagation P_badᴴ A P_bad) = 3 / 4 := by
    rw [energyOpNorm_amgErrorPropagation_mul_one_sub_mul_eq hA hM hMA hc hP_bad, hK_bad]; norm_num
  exact ⟨hA, hM, hMA, hP_sharp, hP_bad, hK_sharp, hrate_sharp, hrate_sharp_post, hK_bad,
    hrate_bad, by norm_num⟩
end FinTwoWitness
end Matrix
