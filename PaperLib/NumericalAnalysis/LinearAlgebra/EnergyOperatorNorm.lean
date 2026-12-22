/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Energy-Induced Operator Norms and Energy-Symmetric Spectral Radius Theory

For Hermitian positive definite weight matrices $B > 0$ on $I$ and $A > 0$ on $J$, this module
develops the $(B \to A)$-energy operator norm $\|M\|_{B \to A} = \|A^{1/2} M B^{-1/2}\|_{2 \to 2}$
on rectangular and square matrices $M \in M_{J \times I}(\mathbb{K})$ ($\mathbb{K} \in
\{\mathbb{R}, \mathbb{C}\}$), together with its variational characterization, Rayleigh quotient
attainment, submultiplicativity, isometry and Galerkin prolongation properties, Euclidean norm
comparison bounds, and exact spectral-radius equality for $A$-self-adjoint operators. All results
are proved under standard Lean axioms.

## Main definitions

- `Matrix.twoMetricEnergyOpNorm`: the $(B \to A)$-energy operator norm
  $\|A^{1/2} M (B^{1/2})^{-1}\|_{2 \to 2}$.
- `Matrix.IsEnergySelfAdjoint`: $A$-self-adjointness $A E = E^* A$ of a square matrix $E$.

## Main results

- `Matrix.PosDef.energyNorm_mulVec_le_twoMetricEnergyOpNorm`,
  `Matrix.PosDef.twoMetricEnergyOpNorm_le_iff`,
  `Matrix.PosDef.exists_energyNorm_mulVec_eq_twoMetricEnergyOpNorm`,
  `Matrix.PosDef.isGreatest_energyNorm_div_energyNorm`: action bound, variational
  characterization, unit-energy-sphere attainment, and Rayleigh quotient maximum.
- `Matrix.PosDef.twoMetricEnergyOpNorm_mul_le`, `Matrix.PosDef.twoMetricEnergyOpNorm_pow_le`,
  `Matrix.PosDef.twoMetricEnergyOpNorm_le_of_isometry`,
  `Matrix.PosDef.twoMetricEnergyOpNorm_eq_of_isometry`,
  `Matrix.PosDef.twoMetricEnergyOpNorm_conjTranspose_mul_mul_le`,
  `Matrix.PosDef.twoMetricEnergyOpNorm_conjTranspose_mul_mul`: submultiplicativity, powers, energy
  isometries, and Galerkin prolongation contraction.
- `Matrix.PosDef.norm_toEuclideanLin_le_sqrt_l2_opNorm_mul_energyNorm`,
  `Matrix.PosDef.energyNorm_le_sqrt_l2_opNorm_inv_mul_norm`,
  `Matrix.PosDef.inv_sqrt_l2_opNorm_inv_mul_energyNorm_le_norm`: two-sided comparison bounds
  between `A.energyNorm v` and `‖A.toEuclideanLin v‖`.
- `Matrix.IsEnergySelfAdjoint.pow`, `Matrix.IsEnergySelfAdjoint.isHermitian_conj_cfcSqrt`,
  `Matrix.IsEnergySelfAdjoint.twoMetricEnergyOpNorm_eq_norm_eigenvalues`,
  `Matrix.IsEnergySelfAdjoint.isGreatest_norm_spectrum_twoMetricEnergyOpNorm`,
  `Matrix.PosDef.isGreatest_norm_spectrum_map_twoMetricEnergyOpNorm`,
  `Matrix.IsEnergySelfAdjoint.isGreatest_norm_spectrum_real`: Hermitian similarity reduction and
  exact spectral-radius equality over `ℂ` and `ℝ`.
- `Matrix.exists_twoMetricEnergyOpNorm_lt_l2OpNorm_fin_two`: concrete non-diagonal `Fin 2`
  separation witness.

## References

- O. Axelsson, *Iterative Solution Methods*, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511624100.
- A. Greenbaum, *Iterative Methods for Solving Linear Systems*, SIAM, 1997,
  doi:10.1137/1.9781611970937.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
- R. S. Varga, *Matrix Iterative Analysis*, 2nd ed., Springer, 2000,
  doi:10.1007/978-3-642-05156-2.
* Petr Vacek, Erin Carson, Kirk M. Soodhalter, *The Effect of Approximate Coarsest-Level Solves
  on the Convergence of Multigrid V-Cycle Methods*, arXiv:2306.06182 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Private Helpers -/

section Helpers

private lemma isUnit_cfcSqrt_of_posDef {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} (hA : A.PosDef) : IsUnit (CFC.sqrt A) :=
  hA.isStrictlyPositive.isUnit_cfcSqrt A

private lemma cfcSqrt_mul_inv_self {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} (hA : A.PosDef) : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  mul_nonsing_inv (CFC.sqrt A)
    ((CFC.sqrt A).isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hA))

private lemma cfcSqrt_inv_mul_self {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  nonsing_inv_mul (CFC.sqrt A)
    ((CFC.sqrt A).isUnit_iff_isUnit_det.mp (isUnit_cfcSqrt_of_posDef hA))

private lemma toEuclideanLin_mul_apply' {I J K 𝕜 : Type*} [Finite K] [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I] [RCLike 𝕜]
    (X : Matrix K J 𝕜) (Y : Matrix J I 𝕜) (v : EuclideanSpace 𝕜 I) :
    (X * Y).toEuclideanLin v = X.toEuclideanLin (Y.toEuclideanLin v) := by
  have := Fintype.ofFinite K
  exact WithLp.ofLp_injective 2
    (by change (X * Y) *ᵥ v.ofLp = X *ᵥ (Y *ᵥ v.ofLp); rw [mulVec_mulVec])

private lemma cfcSqrt_toEuclideanLin_inv_apply {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} (hA : A.PosDef) (v : EuclideanSpace 𝕜 I) :
    (CFC.sqrt A).toEuclideanLin ((CFC.sqrt A)⁻¹.toEuclideanLin v) = v ∧
      (CFC.sqrt A)⁻¹.toEuclideanLin ((CFC.sqrt A).toEuclideanLin v) = v := by
  refine ⟨?_, ?_⟩
  · rw [← toEuclideanLin_mul_apply', cfcSqrt_mul_inv_self hA]
    exact WithLp.ofLp_injective 2 (one_mulVec v.ofLp)
  · rw [← toEuclideanLin_mul_apply', cfcSqrt_inv_mul_self hA]
    exact WithLp.ofLp_injective 2 (one_mulVec v.ofLp)

private lemma inner_cfcSqrt_cfcSqrt_eq {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} (hA : A.PosSemidef) (u v : EuclideanSpace 𝕜 I) :
    ⟪(CFC.sqrt A).toEuclideanLin u, (CFC.sqrt A).toEuclideanLin v⟫_𝕜 =
      ⟪u, A.toEuclideanLin v⟫_𝕜 := by
  have hS_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  have hS_sq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hS_herm.eq,
    ← toEuclideanLin_mul_apply', hS_sq]

private lemma energyNorm_eq_norm_cfcSqrt {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]
    {A : Matrix I I 𝕜} (hA : A.PosSemidef) (v : EuclideanSpace 𝕜 I) :
    A.energyNorm v = ‖(CFC.sqrt A).toEuclideanLin v‖ := by
  have hinner := inner_cfcSqrt_cfcSqrt_eq hA v v
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hre : ‖(CFC.sqrt A).toEuclideanLin v‖ ^ 2 = RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
    simpa using congr_arg RCLike.re hinner
  rw [energyNorm_def, ← hre, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_toEuclideanLin_eq_energyNorm_cfcSqrt_inv {I J 𝕜 : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜] (B : Matrix I I 𝕜)
    {A : Matrix J J 𝕜} (hA : A.PosDef) (M : Matrix J I 𝕜) (u : EuclideanSpace 𝕜 I) :
    ‖(CFC.sqrt A * M * (CFC.sqrt B)⁻¹).toEuclideanLin u‖ =
      A.energyNorm (M.toEuclideanLin ((CFC.sqrt B)⁻¹.toEuclideanLin u)) := by
  rw [toEuclideanLin_mul_apply', toEuclideanLin_mul_apply',
    energyNorm_eq_norm_cfcSqrt hA.posSemidef]

end Helpers

/-! ### 2. Energy Operator Norm Definition and Basic API -/

section EnergyOpNormBasic

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

/-- The $(B \to A)$-energy operator norm $\|M\|_{B \to A} = \|A^{1/2} M B^{-1/2}\|_{2 \to 2}$
measured in the Euclidean spectral operator norm. -/
@[expose] noncomputable def twoMetricEnergyOpNorm (B : Matrix I I 𝕜) (A : Matrix J J 𝕜)
    (M : Matrix J I 𝕜) : ℝ :=
  ‖CFC.sqrt A * M * (CFC.sqrt B)⁻¹‖

/-- Definitional expansion of `Matrix.twoMetricEnergyOpNorm`. -/
theorem twoMetricEnergyOpNorm_def (B : Matrix I I 𝕜) (A : Matrix J J 𝕜) (M : Matrix J I 𝕜) :
    twoMetricEnergyOpNorm B A M = ‖CFC.sqrt A * M * (CFC.sqrt B)⁻¹‖ := rfl

/-- The energy operator norm is always nonnegative. -/
theorem twoMetricEnergyOpNorm_nonneg (B : Matrix I I 𝕜) (A : Matrix J J 𝕜) (M : Matrix J I 𝕜) :
    0 ≤ twoMetricEnergyOpNorm B A M :=
  norm_nonneg _

/-- When the domain weight matrix is `0`, `twoMetricEnergyOpNorm 0 A M = 0`. -/
@[simp, grind =] theorem twoMetricEnergyOpNorm_zero_left (A : Matrix J J 𝕜) (M : Matrix J I 𝕜) :
    twoMetricEnergyOpNorm (0 : Matrix I I 𝕜) A M = 0 := by
  simp [twoMetricEnergyOpNorm_def]

/-- When the codomain weight matrix is `0`, `twoMetricEnergyOpNorm B 0 M = 0`. -/
@[simp, grind =] theorem twoMetricEnergyOpNorm_zero_mid (B : Matrix I I 𝕜) (M : Matrix J I 𝕜) :
    twoMetricEnergyOpNorm B (0 : Matrix J J 𝕜) M = 0 := by
  simp [twoMetricEnergyOpNorm_def]

/-- The energy operator norm of the zero matrix vanishes. -/
@[simp, grind =] theorem twoMetricEnergyOpNorm_zero_right (B : Matrix I I 𝕜) (A : Matrix J J 𝕜) :
    twoMetricEnergyOpNorm B A (0 : Matrix J I 𝕜) = 0 := by
  simp [twoMetricEnergyOpNorm_def]

/-- Negating a matrix preserves its energy operator norm. -/
@[simp, grind =] theorem twoMetricEnergyOpNorm_neg (B : Matrix I I 𝕜) (A : Matrix J J 𝕜)
    (M : Matrix J I 𝕜) :
    twoMetricEnergyOpNorm B A (-M) = twoMetricEnergyOpNorm B A M := by
  simp [twoMetricEnergyOpNorm_def]

/-- Scalar homogeneity of the energy operator norm:
`twoMetricEnergyOpNorm B A (c • M) = ‖c‖ * twoMetricEnergyOpNorm B A M`. -/
theorem twoMetricEnergyOpNorm_smul (B : Matrix I I 𝕜) (A : Matrix J J 𝕜) (c : 𝕜)
    (M : Matrix J I 𝕜) :
    twoMetricEnergyOpNorm B A (c • M) = ‖c‖ * twoMetricEnergyOpNorm B A M := by
  simp [twoMetricEnergyOpNorm_def, Matrix.mul_smul, Matrix.smul_mul, norm_smul]

/-- Triangle inequality for the energy operator norm:
`twoMetricEnergyOpNorm B A (M₁ + M₂) ≤ twoMetricEnergyOpNorm B A M₁ + twoMetricEnergyOpNorm B A M₂`.
-/
theorem twoMetricEnergyOpNorm_add_le (B : Matrix I I 𝕜) (A : Matrix J J 𝕜) (M₁ M₂ : Matrix J I 𝕜) :
    twoMetricEnergyOpNorm B A (M₁ + M₂) ≤
      twoMetricEnergyOpNorm B A M₁ + twoMetricEnergyOpNorm B A M₂ := by
  simp only [twoMetricEnergyOpNorm_def, Matrix.mul_add, Matrix.add_mul]
  exact norm_add_le _ _

/-- With identity domain and codomain weights, `twoMetricEnergyOpNorm 1 1 M` agrees with the
Euclidean $\ell^2$ operator norm `‖M‖`. -/
@[simp, grind =] theorem twoMetricEnergyOpNorm_one_one (M : Matrix J I 𝕜) :
    twoMetricEnergyOpNorm (1 : Matrix I I 𝕜) (1 : Matrix J J 𝕜) M = ‖M‖ := by
  simp [twoMetricEnergyOpNorm_def]

end EnergyOpNormBasic

section EnergyOpNormSquareBasic

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- For a positive definite matrix `A`, the energy operator norm of the identity matrix `1` is at
most `1` (including on empty index types). -/
theorem twoMetricEnergyOpNorm_one_self_le {A : Matrix I I 𝕜} (hA : A.PosDef) :
    twoMetricEnergyOpNorm A A 1 ≤ 1 := by
  rw [twoMetricEnergyOpNorm_def, Matrix.mul_one, cfcSqrt_mul_inv_self hA, ← diagonal_one,
    l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

/-- For a positive definite matrix `A` on a nonempty index type,
`twoMetricEnergyOpNorm A A 1 = 1`. -/
theorem twoMetricEnergyOpNorm_one_self [Nonempty I] {A : Matrix I I 𝕜} (hA : A.PosDef) :
    twoMetricEnergyOpNorm A A 1 = 1 := by
  rw [twoMetricEnergyOpNorm_def, Matrix.mul_one, cfcSqrt_mul_inv_self hA, ← diagonal_one,
    l2_opNorm_diagonal]
  simp

end EnergyOpNormSquareBasic

/-! ### 3. Action Inequality, Variational Characterization, Submultiplicativity, and Isometries -/

section EnergyOpNormVariational

variable {I J 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [RCLike 𝕜]

/-- Action inequality for the energy operator norm:
`A.energyNorm (M.toEuclideanLin v) ≤ twoMetricEnergyOpNorm B A M * B.energyNorm v`. -/
theorem PosDef.energyNorm_mulVec_le_twoMetricEnergyOpNorm {B : Matrix I I 𝕜} (hB : B.PosDef)
    {A : Matrix J J 𝕜} (hA : A.PosDef) (M : Matrix J I 𝕜) (v : EuclideanSpace 𝕜 I) :
    A.energyNorm (M.toEuclideanLin v) ≤ twoMetricEnergyOpNorm B A M * B.energyNorm v := by
  let u : EuclideanSpace 𝕜 I := (CFC.sqrt B).toEuclideanLin v
  have hu_norm : ‖u‖ = B.energyNorm v := (energyNorm_eq_norm_cfcSqrt hB.posSemidef v).symm
  have hv_eq : (CFC.sqrt B)⁻¹.toEuclideanLin u = v := (cfcSqrt_toEuclideanLin_inv_apply hB v).2
  calc A.energyNorm (M.toEuclideanLin v)
      = A.energyNorm (M.toEuclideanLin ((CFC.sqrt B)⁻¹.toEuclideanLin u)) := by rw [hv_eq]
    _ = ‖(CFC.sqrt A * M * (CFC.sqrt B)⁻¹).toEuclideanLin u‖ :=
          (norm_toEuclideanLin_eq_energyNorm_cfcSqrt_inv B hA M u).symm
    _ ≤ ‖CFC.sqrt A * M * (CFC.sqrt B)⁻¹‖ * ‖u‖ :=
          (CFC.sqrt A * M * (CFC.sqrt B)⁻¹).l2_opNorm_mulVec u
    _ = twoMetricEnergyOpNorm B A M * B.energyNorm v := by rw [twoMetricEnergyOpNorm_def, hu_norm]

/-- Variational characterization of the energy operator norm: for `0 ≤ c`,
`twoMetricEnergyOpNorm B A M ≤ c` if and only if
`A.energyNorm (M.toEuclideanLin v) ≤ c * B.energyNorm v` for every `v`. -/
theorem PosDef.twoMetricEnergyOpNorm_le_iff {B : Matrix I I 𝕜} (hB : B.PosDef) {A : Matrix J J 𝕜}
    (hA : A.PosDef) (M : Matrix J I 𝕜) {c : ℝ} (hc : 0 ≤ c) :
    twoMetricEnergyOpNorm B A M ≤ c ↔
      ∀ v : EuclideanSpace 𝕜 I, A.energyNorm (M.toEuclideanLin v) ≤ c * B.energyNorm v := by
  refine ⟨fun hle v ↦ (hB.energyNorm_mulVec_le_twoMetricEnergyOpNorm hA M v).trans
    (mul_le_mul_of_nonneg_right hle (B.energyNorm_nonneg v)), fun hv ↦ ?_⟩
  rw [twoMetricEnergyOpNorm_def, l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u ↦ ?_
  let v : EuclideanSpace 𝕜 I := (CFC.sqrt B)⁻¹.toEuclideanLin u
  have hBv : B.energyNorm v = ‖u‖ := by
    rw [energyNorm_eq_norm_cfcSqrt hB.posSemidef v, (cfcSqrt_toEuclideanLin_inv_apply hB u).1]
  change ‖(CFC.sqrt A * M * (CFC.sqrt B)⁻¹).toEuclideanLin u‖ ≤ c * ‖u‖
  rw [norm_toEuclideanLin_eq_energyNorm_cfcSqrt_inv B hA M u, ← hBv]
  exact hv v

/-- Unit-energy-sphere attainment: on a nonempty domain index type `I`, there exists `v` with
`B.energyNorm v = 1` attaining `A.energyNorm (M.toEuclideanLin v) = twoMetricEnergyOpNorm B A M`. -/
theorem PosDef.exists_energyNorm_mulVec_eq_twoMetricEnergyOpNorm [Nonempty I] {B : Matrix I I 𝕜}
    (hB : B.PosDef) {A : Matrix J J 𝕜} (hA : A.PosDef) (M : Matrix J I 𝕜) :
    ∃ v : EuclideanSpace 𝕜 I, B.energyNorm v = 1 ∧
      A.energyNorm (M.toEuclideanLin v) = twoMetricEnergyOpNorm B A M := by
  obtain ⟨u, hu1, -, hu_eq⟩ :=
    (CFC.sqrt A * M * (CFC.sqrt B)⁻¹).exists_unit_eigenvector_conjTranspose_mul_self
  let v : EuclideanSpace 𝕜 I := (CFC.sqrt B)⁻¹.toEuclideanLin u
  refine ⟨v, ?_, ?_⟩
  · rw [energyNorm_eq_norm_cfcSqrt hB.posSemidef v, (cfcSqrt_toEuclideanLin_inv_apply hB u).1, hu1]
  · rw [← norm_toEuclideanLin_eq_energyNorm_cfcSqrt_inv B hA M u, hu_eq, twoMetricEnergyOpNorm_def]

/-- Rayleigh-quotient maximum characterization: on a nonempty domain index type `I`,
`twoMetricEnergyOpNorm B A M` is the greatest value of
`A.energyNorm (M.toEuclideanLin v) / B.energyNorm v` over nonzero vectors `v`. -/
theorem PosDef.isGreatest_energyNorm_div_energyNorm [Nonempty I] {B : Matrix I I 𝕜}
    (hB : B.PosDef) {A : Matrix J J 𝕜} (hA : A.PosDef) (M : Matrix J I 𝕜) :
    IsGreatest {r : ℝ | ∃ v : EuclideanSpace 𝕜 I, v ≠ 0 ∧
      r = A.energyNorm (M.toEuclideanLin v) / B.energyNorm v} (twoMetricEnergyOpNorm B A M) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv1, hv_eq⟩ := hB.exists_energyNorm_mulVec_eq_twoMetricEnergyOpNorm hA M
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv1
    exact ⟨v, hv0, by rw [hv_eq, hv1, div_one]⟩
  · rintro r ⟨v, hv0, rfl⟩
    have hv_pos : 0 < B.energyNorm v :=
      lt_of_le_of_ne (B.energyNorm_nonneg v)
        (Ne.symm (mt (energyNorm_eq_zero_iff hB).mp hv0))
    exact (div_le_iff₀ hv_pos).mpr (hB.energyNorm_mulVec_le_twoMetricEnergyOpNorm hA M v)

/-- Energy isometry contraction bound: if `A.energyNorm (P.toEuclideanLin v) = B.energyNorm v`
for all `v`, then `twoMetricEnergyOpNorm B A P ≤ 1`. -/
theorem PosDef.twoMetricEnergyOpNorm_le_of_isometry {B : Matrix I I 𝕜} (hB : B.PosDef)
    {A : Matrix J J 𝕜} (hA : A.PosDef) {P : Matrix J I 𝕜}
    (hP : ∀ v : EuclideanSpace 𝕜 I, A.energyNorm (P.toEuclideanLin v) = B.energyNorm v) :
    twoMetricEnergyOpNorm B A P ≤ 1 :=
  (hB.twoMetricEnergyOpNorm_le_iff hA P zero_le_one).mpr fun v ↦ by rw [one_mul, hP v]

/-- Energy isometry norm equality: on a nonempty domain index type `I`, if
`A.energyNorm (P.toEuclideanLin v) = B.energyNorm v` for all `v`, then
`twoMetricEnergyOpNorm B A P = 1`. -/
theorem PosDef.twoMetricEnergyOpNorm_eq_of_isometry [Nonempty I] {B : Matrix I I 𝕜} (hB : B.PosDef)
    {A : Matrix J J 𝕜} (hA : A.PosDef) {P : Matrix J I 𝕜}
    (hP : ∀ v : EuclideanSpace 𝕜 I, A.energyNorm (P.toEuclideanLin v) = B.energyNorm v) :
    twoMetricEnergyOpNorm B A P = 1 := by
  obtain ⟨v, hv1, hv_eq⟩ := hB.exists_energyNorm_mulVec_eq_twoMetricEnergyOpNorm hA P
  rw [← hv_eq, hP v, hv1]

/-- Galerkin prolongation contraction bound: for `A.PosDef` and injective `P.mulVec`, the
prolongation operator satisfies `twoMetricEnergyOpNorm (Pᴴ * A * P) A P ≤ 1`. -/
theorem PosDef.twoMetricEnergyOpNorm_conjTranspose_mul_mul_le {A : Matrix J J 𝕜} (hA : A.PosDef)
    {P : Matrix J I 𝕜} (hP : Function.Injective P.mulVec) :
    twoMetricEnergyOpNorm (Pᴴ * A * P) A P ≤ 1 := by
  refine PosDef.twoMetricEnergyOpNorm_le_of_isometry (hA.conjTranspose_mul_mul_same hP) hA
    fun v ↦ ?_
  rw [energyNorm_def, energyNorm_def, P.inner_toEuclideanLin_toEuclideanLin A v]

/-- Galerkin prolongation energy norm equality: on a nonempty coarse index type `I`, for `A.PosDef`
and injective `P.mulVec`, `twoMetricEnergyOpNorm (Pᴴ * A * P) A P = 1`. -/
theorem PosDef.twoMetricEnergyOpNorm_conjTranspose_mul_mul [Nonempty I] {A : Matrix J J 𝕜}
    (hA : A.PosDef) {P : Matrix J I 𝕜} (hP : Function.Injective P.mulVec) :
    twoMetricEnergyOpNorm (Pᴴ * A * P) A P = 1 := by
  refine PosDef.twoMetricEnergyOpNorm_eq_of_isometry (hA.conjTranspose_mul_mul_same hP) hA
    fun v ↦ ?_
  rw [energyNorm_def, energyNorm_def, P.inner_toEuclideanLin_toEuclideanLin A v]

end EnergyOpNormVariational

section EnergyOpNormMul

variable {I J K 𝕜 : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [RCLike 𝕜]

/-- Submultiplicativity of the energy operator norm across compatible intermediate positive-definite
metrics: `twoMetricEnergyOpNorm A C (M₁ * M₂) ≤ twoMetricEnergyOpNorm B C M₁ *
twoMetricEnergyOpNorm A B M₂`. -/
theorem PosDef.twoMetricEnergyOpNorm_mul_le (A : Matrix I I 𝕜) {B : Matrix J J 𝕜} (hB : B.PosDef)
    (C : Matrix K K 𝕜) (M₁ : Matrix K J 𝕜) (M₂ : Matrix J I 𝕜) :
    twoMetricEnergyOpNorm A C (M₁ * M₂) ≤
      twoMetricEnergyOpNorm B C M₁ * twoMetricEnergyOpNorm A B M₂ := by
  have hfac : CFC.sqrt C * (M₁ * M₂) * (CFC.sqrt A)⁻¹ =
      (CFC.sqrt C * M₁ * (CFC.sqrt B)⁻¹) * (CFC.sqrt B * M₂ * (CFC.sqrt A)⁻¹) := by
    calc CFC.sqrt C * (M₁ * M₂) * (CFC.sqrt A)⁻¹
        = (CFC.sqrt C * M₁) * (1 : Matrix J J 𝕜) * (M₂ * (CFC.sqrt A)⁻¹) := by
            simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (CFC.sqrt C * M₁) * ((CFC.sqrt B)⁻¹ * CFC.sqrt B) * (M₂ * (CFC.sqrt A)⁻¹) := by
            rw [cfcSqrt_inv_mul_self hB]
      _ = (CFC.sqrt C * M₁ * (CFC.sqrt B)⁻¹) * (CFC.sqrt B * M₂ * (CFC.sqrt A)⁻¹) := by
            simp only [Matrix.mul_assoc]
  rw [twoMetricEnergyOpNorm_def, twoMetricEnergyOpNorm_def, twoMetricEnergyOpNorm_def, hfac]
  exact l2_opNorm_mul _ _

end EnergyOpNormMul

section EnergyOpNormPow

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Power submultiplicativity of the energy operator norm:
`twoMetricEnergyOpNorm A A (M ^ k) ≤ twoMetricEnergyOpNorm A A M ^ k`. -/
theorem PosDef.twoMetricEnergyOpNorm_pow_le {A : Matrix I I 𝕜} (hA : A.PosDef)
    (M : Matrix I I 𝕜) (k : ℕ) :
    twoMetricEnergyOpNorm A A (M ^ k) ≤ twoMetricEnergyOpNorm A A M ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact twoMetricEnergyOpNorm_one_self_le hA
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (hA.twoMetricEnergyOpNorm_mul_le A A (M ^ m) M).trans
      (mul_le_mul_of_nonneg_right ih (twoMetricEnergyOpNorm_nonneg A A M))

end EnergyOpNormPow

/-! ### 4. Energy vs. Euclidean Norm Comparison Bounds -/

section EnergyEuclideanBounds

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- For a positive definite matrix `A`, `‖CFC.sqrt A‖ ^ 2 = ‖A‖` in `Matrix.Norms.L2Operator`. -/
theorem PosDef.l2_opNorm_cfcSqrt_sq {A : Matrix I I 𝕜} (hA : A.PosDef) :
    ‖CFC.sqrt A‖ ^ 2 = ‖A‖ := by
  have hS : (CFC.sqrt A).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, hS.eq,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

/-- For a positive definite matrix `A`, `‖CFC.sqrt A‖ = Real.sqrt ‖A‖`. -/
theorem PosDef.l2_opNorm_cfcSqrt_eq_sqrt {A : Matrix I I 𝕜} (hA : A.PosDef) :
    ‖CFC.sqrt A‖ = Real.sqrt ‖A‖ := by
  rw [← hA.l2_opNorm_cfcSqrt_sq, Real.sqrt_sq (norm_nonneg _)]

/-- For a positive definite matrix `A`, `‖(CFC.sqrt A)⁻¹‖ ^ 2 = ‖A⁻¹‖`. -/
theorem PosDef.l2_opNorm_inv_cfcSqrt_sq {A : Matrix I I 𝕜} (hA : A.PosDef) :
    ‖(CFC.sqrt A)⁻¹‖ ^ 2 = ‖A⁻¹‖ := by
  rw [hA.posSemidef.inv_sqrt]
  exact hA.inv.l2_opNorm_cfcSqrt_sq

/-- For a positive definite matrix `A`, `‖(CFC.sqrt A)⁻¹‖ = Real.sqrt ‖A⁻¹‖`. -/
theorem PosDef.l2_opNorm_inv_cfcSqrt_eq_sqrt {A : Matrix I I 𝕜} (hA : A.PosDef) :
    ‖(CFC.sqrt A)⁻¹‖ = Real.sqrt ‖A⁻¹‖ := by
  rw [← hA.l2_opNorm_inv_cfcSqrt_sq, Real.sqrt_sq (norm_nonneg _)]

/-- On a nonempty index type `I`, a positive definite matrix `A` has `0 < ‖A‖`. -/
theorem PosDef.l2_opNorm_pos [Nonempty I] {A : Matrix I I 𝕜} (hA : A.PosDef) : 0 < ‖A‖ := by
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  obtain ⟨i⟩ := ‹Nonempty I›
  have hne : (Pi.single i (1 : 𝕜) : I → 𝕜) ≠ 0 := fun h ↦ by
    have h1 := congr_fun h i
    simp at h1
  have hpos := hA.re_dotProduct_pos hne
  simp [h0] at hpos

/-- On a nonempty index type `I`, a positive definite matrix `A` has `0 < ‖A⁻¹‖`. -/
theorem PosDef.l2_opNorm_inv_pos [Nonempty I] {A : Matrix I I 𝕜} (hA : A.PosDef) : 0 < ‖A⁻¹‖ :=
  hA.inv.l2_opNorm_pos

/-- Upper bound on the Euclidean norm of `A v` by the `A`-energy norm:
`‖A.toEuclideanLin v‖ ≤ Real.sqrt ‖A‖ * A.energyNorm v`. -/
theorem PosDef.norm_toEuclideanLin_le_sqrt_l2_opNorm_mul_energyNorm {A : Matrix I I 𝕜}
    (hA : A.PosDef) (v : EuclideanSpace 𝕜 I) :
    ‖A.toEuclideanLin v‖ ≤ Real.sqrt ‖A‖ * A.energyNorm v := by
  have hmul : A.toEuclideanLin v = (CFC.sqrt A).toEuclideanLin ((CFC.sqrt A).toEuclideanLin v) := by
    rw [← toEuclideanLin_mul_apply', CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  rw [hmul, ← hA.l2_opNorm_cfcSqrt_eq_sqrt, energyNorm_eq_norm_cfcSqrt hA.posSemidef v]
  exact (CFC.sqrt A).l2_opNorm_mulVec ((CFC.sqrt A).toEuclideanLin v)

/-- Upper bound on the `A`-energy norm by the Euclidean norm of `A v`:
`A.energyNorm v ≤ Real.sqrt ‖A⁻¹‖ * ‖A.toEuclideanLin v‖`. -/
theorem PosDef.energyNorm_le_sqrt_l2_opNorm_inv_mul_norm {A : Matrix I I 𝕜} (hA : A.PosDef)
    (v : EuclideanSpace 𝕜 I) :
    A.energyNorm v ≤ Real.sqrt ‖A⁻¹‖ * ‖A.toEuclideanLin v‖ := by
  have hmat : (CFC.sqrt A)⁻¹ * A = CFC.sqrt A := by
    nth_rw 2 [← CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    rw [← Matrix.mul_assoc, cfcSqrt_inv_mul_self hA, Matrix.one_mul]
  have hmul : (CFC.sqrt A).toEuclideanLin v =
      (CFC.sqrt A)⁻¹.toEuclideanLin (A.toEuclideanLin v) := by
    rw [← toEuclideanLin_mul_apply', hmat]
  rw [energyNorm_eq_norm_cfcSqrt hA.posSemidef v, hmul, ← hA.l2_opNorm_inv_cfcSqrt_eq_sqrt]
  exact (CFC.sqrt A)⁻¹.l2_opNorm_mulVec (A.toEuclideanLin v)

/-- Lower bound on `‖A v‖` by `(Real.sqrt ‖A⁻¹‖)⁻¹ * A.energyNorm v` on a nonempty index type. -/
theorem PosDef.inv_sqrt_l2_opNorm_inv_mul_energyNorm_le_norm [Nonempty I] {A : Matrix I I 𝕜}
    (hA : A.PosDef) (v : EuclideanSpace 𝕜 I) :
    (Real.sqrt ‖A⁻¹‖)⁻¹ * A.energyNorm v ≤ ‖A.toEuclideanLin v‖ :=
  (inv_mul_le_iff₀ (Real.sqrt_pos.mpr hA.l2_opNorm_inv_pos)).mpr
    (hA.energyNorm_le_sqrt_l2_opNorm_inv_mul_norm v)

end EnergyEuclideanBounds

/-! ### 5. `A`-Self-Adjointness and Spectral-Radius Equality -/

section EnergySelfAdjointBasic

variable {I 𝕜 : Type*} [Fintype I] [RCLike 𝕜]

/-- A square matrix `E` is `A`-self-adjoint (symmetric with respect to the `A`-energy inner
product) when `A * E = Eᴴ * A`. -/
@[expose] def IsEnergySelfAdjoint (A E : Matrix I I 𝕜) : Prop := A * E = Eᴴ * A

/-- Definitional expansion of `Matrix.IsEnergySelfAdjoint`. -/
theorem isEnergySelfAdjoint_def (A E : Matrix I I 𝕜) :
    IsEnergySelfAdjoint A E = (A * E = Eᴴ * A) := rfl

/-- Equivalence characterization of `Matrix.IsEnergySelfAdjoint`. -/
@[simp, grind =] theorem isEnergySelfAdjoint_iff (A E : Matrix I I 𝕜) :
    IsEnergySelfAdjoint A E ↔ A * E = Eᴴ * A := Iff.rfl

/-- Over `ℝ`, `A`-self-adjointness `IsEnergySelfAdjoint A E` is equivalent to `A * E = Eᵀ * A`. -/
theorem isEnergySelfAdjoint_real_iff (A E : Matrix I I ℝ) :
    IsEnergySelfAdjoint A E ↔ A * E = Eᵀ * A := by
  rw [isEnergySelfAdjoint_iff, conjTranspose_eq_transpose_of_trivial]

/-- Every matrix is `0`-self-adjoint. -/
theorem isEnergySelfAdjoint_zero_left (E : Matrix I I 𝕜) :
    IsEnergySelfAdjoint (0 : Matrix I I 𝕜) E := by
  simp [isEnergySelfAdjoint_iff]

/-- The zero matrix is always `A`-self-adjoint. -/
theorem isEnergySelfAdjoint_zero_right (A : Matrix I I 𝕜) :
    IsEnergySelfAdjoint A (0 : Matrix I I 𝕜) := by
  simp [isEnergySelfAdjoint_iff]

end EnergySelfAdjointBasic

section EnergySelfAdjointSpectral

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- `1`-self-adjointness reduces to ordinary Hermitian symmetry. -/
theorem isEnergySelfAdjoint_one_left (E : Matrix I I 𝕜) :
    IsEnergySelfAdjoint (1 : Matrix I I 𝕜) E ↔ E.IsHermitian := by
  rw [isEnergySelfAdjoint_iff, Matrix.one_mul, Matrix.mul_one, IsHermitian, eq_comm]

/-- The identity matrix `1` is always `A`-self-adjoint. -/
theorem isEnergySelfAdjoint_one_right (A : Matrix I I 𝕜) :
    IsEnergySelfAdjoint A (1 : Matrix I I 𝕜) := by
  simp [isEnergySelfAdjoint_iff]

/-- Natural powers of an `A`-self-adjoint matrix remain `A`-self-adjoint. -/
theorem IsEnergySelfAdjoint.pow {A E : Matrix I I 𝕜} (hE : IsEnergySelfAdjoint A E) (k : ℕ) :
    IsEnergySelfAdjoint A (E ^ k) := by
  rw [isEnergySelfAdjoint_iff] at hE ⊢
  induction k with
  | zero => simp
  | succ m ih =>
    calc A * E ^ (m + 1)
        = (A * E) * E ^ m := by rw [pow_succ', Matrix.mul_assoc]
      _ = Eᴴ * (A * E ^ m) := by rw [hE, Matrix.mul_assoc]
      _ = Eᴴ * ((E ^ m)ᴴ * A) := by rw [ih]
      _ = (E ^ (m + 1))ᴴ * A := by rw [pow_succ, conjTranspose_mul, Matrix.mul_assoc]

/-- Similarity conjugation by `CFC.sqrt A` sends an `A`-self-adjoint matrix `E` to a Hermitian
matrix `CFC.sqrt A * E * (CFC.sqrt A)⁻¹` whenever `A.PosDef`. -/
theorem IsEnergySelfAdjoint.isHermitian_conj_cfcSqrt {A E : Matrix I I 𝕜}
    (hE : IsEnergySelfAdjoint A E) (hA : A.PosDef) :
    (CFC.sqrt A * E * (CFC.sqrt A)⁻¹).IsHermitian := by
  rw [isEnergySelfAdjoint_iff] at hE
  have hS : (CFC.sqrt A).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).isHermitian
  have hSinv : (CFC.sqrt A)⁻¹.IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, hS.eq]
  have hSq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have h1 : CFC.sqrt A = A * (CFC.sqrt A)⁻¹ := by
    nth_rw 2 [← hSq]
    rw [Matrix.mul_assoc, cfcSqrt_mul_inv_self hA, Matrix.mul_one]
  have h2 : (CFC.sqrt A)⁻¹ * A = CFC.sqrt A := by
    nth_rw 2 [← hSq]
    rw [← Matrix.mul_assoc, cfcSqrt_inv_mul_self hA, Matrix.one_mul]
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hS.eq, hSinv.eq, Matrix.mul_assoc]
  calc (CFC.sqrt A)⁻¹ * (Eᴴ * CFC.sqrt A)
      = (CFC.sqrt A)⁻¹ * (Eᴴ * (A * (CFC.sqrt A)⁻¹)) := by rw [← h1]
    _ = ((CFC.sqrt A)⁻¹ * (Eᴴ * A)) * (CFC.sqrt A)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt A)⁻¹ * (A * E)) * (CFC.sqrt A)⁻¹ := by rw [hE]
    _ = (((CFC.sqrt A)⁻¹ * A) * E) * (CFC.sqrt A)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt A * E) * (CFC.sqrt A)⁻¹ := by rw [h2]
    _ = CFC.sqrt A * (E * (CFC.sqrt A)⁻¹) := Matrix.mul_assoc _ _ _

/-- The `A`-energy operator norm of an `A`-self-adjoint matrix `E` equals the sup norm of the
real eigenvalues of the Hermitian conjugate `CFC.sqrt A * E * (CFC.sqrt A)⁻¹`. -/
theorem IsEnergySelfAdjoint.twoMetricEnergyOpNorm_eq_norm_eigenvalues {A E : Matrix I I 𝕜}
    (hE : IsEnergySelfAdjoint A E) (hA : A.PosDef) :
    twoMetricEnergyOpNorm A A E = ‖(hE.isHermitian_conj_cfcSqrt hA).eigenvalues‖ := by
  rw [twoMetricEnergyOpNorm_def, (hE.isHermitian_conj_cfcSqrt hA).l2_opNorm_eq_norm_eigenvalues]

/-- Similarity by `CFC.sqrt A` preserves the characteristic polynomial when `A.PosDef`. -/
theorem PosDef.charpoly_cfcSqrt_mul_mul_inv {A : Matrix I I 𝕜} (hA : A.PosDef)
    (E : Matrix I I 𝕜) :
    (CFC.sqrt A * E * (CFC.sqrt A)⁻¹).charpoly = E.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, cfcSqrt_inv_mul_self hA, Matrix.one_mul]

/-- Similarity by `CFC.sqrt A` preserves the `𝕜`-spectrum when `A.PosDef`. -/
theorem PosDef.spectrum_cfcSqrt_mul_mul_inv {A : Matrix I I 𝕜} (hA : A.PosDef)
    (E : Matrix I I 𝕜) :
    spectrum 𝕜 (CFC.sqrt A * E * (CFC.sqrt A)⁻¹) = spectrum 𝕜 E := by
  let S := CFC.sqrt A
  let e : Matrix I I 𝕜 ≃ₐ[𝕜] Matrix I I 𝕜 :=
    { toFun := fun X ↦ S * X * S⁻¹
      invFun := fun X ↦ S⁻¹ * X * S
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc, S]
        rw [cfcSqrt_inv_mul_self hA, Matrix.mul_one, ← Matrix.mul_assoc, cfcSqrt_inv_mul_self hA,
          Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc, S]
        rw [cfcSqrt_mul_inv_self hA, Matrix.mul_one, ← Matrix.mul_assoc, cfcSqrt_mul_inv_self hA,
          Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        calc S * (X * Y) * S⁻¹
            = S * X * (1 : Matrix I I 𝕜) * Y * S⁻¹ := by simp [Matrix.mul_assoc]
          _ = S * X * (S⁻¹ * S) * Y * S⁻¹ := by dsimp only [S]; rw [cfcSqrt_inv_mul_self hA]
          _ = (S * X * S⁻¹) * (S * Y * S⁻¹) := by simp only [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul] }
  exact AlgEquiv.spectrum_eq e E

private lemma isGreatest_norm_ofReal_eigenvalues [Nonempty I] {B : Matrix I I 𝕜}
    (hB : B.IsHermitian) :
    IsGreatest ((fun μ : ℂ ↦ ‖μ‖) '' (Complex.ofReal '' Set.range hB.eigenvalues))
      ‖hB.eigenvalues‖ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ ‖hB.eigenvalues i‖₊)
  have hi₀' : ‖hB.eigenvalues i₀‖ = ‖hB.eigenvalues‖ := by
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi₀, coe_nnNorm]
  refine ⟨⟨(hB.eigenvalues i₀ : ℂ), ⟨hB.eigenvalues i₀, ⟨i₀, rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · simpa [Complex.norm_real] using hi₀'
  · rintro _ ⟨μ, ⟨x, ⟨i, rfl⟩, rfl⟩, rfl⟩
    simpa [Complex.norm_real] using norm_le_pi_norm hB.eigenvalues i

/-- Over `ℂ`, for a nonempty index type `I`, positive definite `A`, and `A`-self-adjoint `E`,
`twoMetricEnergyOpNorm A A E` equals the spectral radius of `E`, attained as the greatest modulus in
`spectrum ℂ E`. -/
theorem IsEnergySelfAdjoint.isGreatest_norm_spectrum_twoMetricEnergyOpNorm [Nonempty I]
    {A E : Matrix I I ℂ} (hE : IsEnergySelfAdjoint A E) (hA : A.PosDef) :
    IsGreatest ((fun μ : ℂ ↦ ‖μ‖) '' spectrum ℂ E) (twoMetricEnergyOpNorm A A E) := by
  have hB : (CFC.sqrt A * E * (CFC.sqrt A)⁻¹).IsHermitian := hE.isHermitian_conj_cfcSqrt hA
  have hspec : spectrum ℂ E = Complex.ofReal '' Set.range hB.eigenvalues := by
    rw [← hA.spectrum_cfcSqrt_mul_mul_inv E, hB.spectrum_eq_image_range]
    rfl
  rw [hspec, hE.twoMetricEnergyOpNorm_eq_norm_eigenvalues hA]
  exact isGreatest_norm_ofReal_eigenvalues hB

/-- Over `ℝ`, for a nonempty index type `I`, positive definite `A`, and `A * E = Eᵀ * A`,
`twoMetricEnergyOpNorm A A E` equals the spectral radius of the complexified matrix
`E.map (algebraMap ℝ ℂ)`, attained as the greatest modulus in
`spectrum ℂ (E.map (algebraMap ℝ ℂ))`. -/
theorem PosDef.isGreatest_norm_spectrum_map_twoMetricEnergyOpNorm [Nonempty I] {A E : Matrix I I ℝ}
    (hA : A.PosDef) (hE : A * E = Eᵀ * A) :
    IsGreatest ((fun μ : ℂ ↦ ‖μ‖) '' spectrum ℂ (E.map (algebraMap ℝ ℂ)))
      (twoMetricEnergyOpNorm A A E) := by
  have hE' : IsEnergySelfAdjoint A E := (isEnergySelfAdjoint_real_iff A E).mpr hE
  have hB : (CFC.sqrt A * E * (CFC.sqrt A)⁻¹).IsHermitian := hE'.isHermitian_conj_cfcSqrt hA
  have hcp : (E.map (algebraMap ℝ ℂ)).charpoly =
      ∏ i : I, (Polynomial.X - Polynomial.C ((hB.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_map, ← hA.charpoly_cfcSqrt_mul_mul_inv E, hB.charpoly_eq,
      Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hspec : spectrum ℂ (E.map (algebraMap ℝ ℂ)) =
      Complex.ofReal '' Set.range hB.eigenvalues := by
    ext μ
    rw [mem_spectrum_iff_isRoot_charpoly, hcp, Polynomial.IsRoot, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero, Set.mem_image,
      Set.mem_range, exists_exists_eq_and]
    exact exists_congr fun i ↦ eq_comm
  rw [hspec, hE'.twoMetricEnergyOpNorm_eq_norm_eigenvalues hA]
  exact isGreatest_norm_ofReal_eigenvalues hB

/-- Over `ℝ`, `IsEnergySelfAdjoint`-dot-notation form of
`PosDef.isGreatest_norm_spectrum_map_twoMetricEnergyOpNorm`. -/
theorem IsEnergySelfAdjoint.isGreatest_norm_spectrum_real [Nonempty I] {A E : Matrix I I ℝ}
    (hE : IsEnergySelfAdjoint A E) (hA : A.PosDef) :
    IsGreatest ((fun μ : ℂ ↦ ‖μ‖) '' spectrum ℂ (E.map (algebraMap ℝ ℂ)))
      (twoMetricEnergyOpNorm A A E) :=
  hA.isGreatest_norm_spectrum_map_twoMetricEnergyOpNorm ((isEnergySelfAdjoint_real_iff A E).mp hE)

end EnergySelfAdjointSpectral

/-! ### 6. Concrete Non-Diagonal `Fin 2` Witnesses -/

section FinTwoWitnesses

private def witnessS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 2

private def witnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 5
    | 0, 1 => 4
    | 1, 0 => 4
    | 1, 1 => 5

private def witnessE : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4
    | 0, 1 => 2
    | 1, 0 => -2
    | 1, 1 => -1

private lemma witnessS_posDef : witnessS.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp only [dotProduct, mulVec, star_trivial, Fin.sum_univ_two, witnessS, Matrix.of_apply]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1), mul_self_nonneg (x 0 + x 1)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (x 0), mul_self_nonneg (x 0 + x 1)]

private lemma witnessA_posDef : witnessA.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · simp only [dotProduct, mulVec, star_trivial, Fin.sum_univ_two, witnessA, Matrix.of_apply]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hne with h0 | h1
    · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (x 1), mul_self_nonneg (2 * x 0 + x 1),
        mul_self_nonneg (x 0 + 2 * x 1)]
    · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (x 0), mul_self_nonneg (2 * x 0 + x 1),
        mul_self_nonneg (x 0 + 2 * x 1)]

private lemma witness_cfcSqrt_eq : CFC.sqrt witnessA = witnessS := by
  rw [CFC.sqrt_eq_iff witnessA witnessS witnessA_posDef.posSemidef.nonneg
    witnessS_posDef.posSemidef.nonneg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessA, witnessS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma witnessS_inv :
    witnessS⁻¹ = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 2 / 3
      | 0, 1 => -1 / 3
      | 1, 0 => -1 / 3
      | 1, 1 => 2 / 3 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessS, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Concrete non-diagonal `Fin 2` witness over `ℝ`: for `A = [[5, 4], [4, 5]]` and
`E = [[4, 2], [-2, -1]]`, `A` is positive definite and non-diagonal, `E` is non-diagonal and
non-symmetric (`E ≠ Eᵀ`), `E` is `A`-self-adjoint (`A * E = Eᵀ * A`) while `Eᵀ` is not
`A`-self-adjoint, `twoMetricEnergyOpNorm A A E = 3` whereas `‖E‖ = 5` (strictly separating
`twoMetricEnergyOpNorm A A E < ‖E‖`), and `twoMetricEnergyOpNorm_le_iff` holds at `c = 3` and fails
at `c = 2`. -/
theorem exists_twoMetricEnergyOpNorm_lt_l2OpNorm_fin_two :
    ∃ (A E : Matrix (Fin 2) (Fin 2) ℝ),
      A.PosDef ∧ A ≠ Matrix.diagonal A.diag ∧
      E ≠ Matrix.diagonal E.diag ∧ E ≠ Eᵀ ∧
      IsEnergySelfAdjoint A E ∧ A * E = Eᵀ * A ∧ ¬ IsEnergySelfAdjoint A Eᵀ ∧
      twoMetricEnergyOpNorm A A E = 3 ∧ ‖E‖ = 5 ∧ twoMetricEnergyOpNorm A A E < ‖E‖ ∧
      (twoMetricEnergyOpNorm A A E ≤ 3 ∧
        ∀ v : EuclideanSpace ℝ (Fin 2), A.energyNorm (E.toEuclideanLin v) ≤ 3 * A.energyNorm v) ∧
      (¬ twoMetricEnergyOpNorm A A E ≤ 2 ∧
        ¬ ∀ v : EuclideanSpace ℝ (Fin 2),
          A.energyNorm (E.toEuclideanLin v) ≤ 2 * A.energyNorm v) := by
  have hA : witnessA.PosDef := witnessA_posDef
  have hA_nondiag : witnessA ≠ Matrix.diagonal witnessA.diag := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [witnessA] at h01
  have hE_nondiag : witnessE ≠ Matrix.diagonal witnessE.diag := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [witnessE] at h01
  have hE_nsym : witnessE ≠ witnessEᵀ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [witnessE] at h01
    norm_num at h01
  have hAE : witnessA * witnessE = witnessEᵀ * witnessA := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessA, witnessE, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num
  have hIsESA : IsEnergySelfAdjoint witnessA witnessE :=
    (isEnergySelfAdjoint_real_iff witnessA witnessE).mpr hAE
  have hNotESA : ¬ IsEnergySelfAdjoint witnessA witnessEᵀ := fun h ↦ by
    rw [isEnergySelfAdjoint_real_iff, transpose_transpose] at h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [witnessA, witnessE, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hconj : CFC.sqrt witnessA * witnessE * (CFC.sqrt witnessA)⁻¹ = diagonal ![3, 0] := by
    rw [witness_cfcSqrt_eq, witnessS_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [witnessS, witnessE, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hE_enorm : twoMetricEnergyOpNorm witnessA witnessA witnessE = 3 := by
    rw [twoMetricEnergyOpNorm_def, hconj, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> norm_num
    · simpa using norm_le_pi_norm (![(3 : ℝ), 0]) 0
  have hE_l2norm : ‖witnessE‖ = 5 := by
    refine le_antisymm ?_ ?_
    · rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      change ‖witnessE.toEuclideanLin v‖ ≤ 5 * ‖v‖
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
      have hv_sq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hEv_sq : ‖witnessE.toEuclideanLin v‖ ^ 2 =
          (4 * v 0 + 2 * v 1) ^ 2 + (-2 * v 0 - v 1) ^ 2 := by
        change ‖WithLp.toLp 2 (witnessE *ᵥ v.ofLp)‖ ^ 2 = _
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [mulVec, dotProduct, Fin.sum_univ_two, witnessE, Matrix.of_apply,
          Real.norm_eq_abs, sq_abs]
        ring
      rw [hEv_sq, mul_pow, hv_sq]
      nlinarith [sq_nonneg (v 0 - 2 * v 1)]
    · let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
      have hx_norm : ‖x‖ = Real.sqrt 5 := by
        rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [x]
        norm_num
      have hEx_norm : ‖witnessE.toEuclideanLin x‖ = 5 * Real.sqrt 5 := by
        have hsq : ‖witnessE.toEuclideanLin x‖ ^ 2 = 125 := by
          change ‖WithLp.toLp 2 (witnessE *ᵥ x.ofLp)‖ ^ 2 = 125
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [x, mulVec, dotProduct, Fin.sum_univ_two, witnessE]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq,
          show (125 : ℝ) = 5 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      have hle := witnessE.l2_opNorm_mulVec x
      change ‖witnessE.toEuclideanLin x‖ ≤ ‖witnessE‖ * ‖x‖ at hle
      rw [hEx_norm, hx_norm] at hle
      exact le_of_mul_le_mul_right hle (Real.sqrt_pos.mpr (by norm_num))
  have hpos_le : twoMetricEnergyOpNorm witnessA witnessA witnessE ≤ 3 ∧
      ∀ v : EuclideanSpace ℝ (Fin 2),
        witnessA.energyNorm (witnessE.toEuclideanLin v) ≤ 3 * witnessA.energyNorm v := by
    have h1 : twoMetricEnergyOpNorm witnessA witnessA witnessE ≤ 3 := hE_enorm.le
    exact ⟨h1, (hA.twoMetricEnergyOpNorm_le_iff hA witnessE (by norm_num)).mp h1⟩
  have hneg_le : ¬ twoMetricEnergyOpNorm witnessA witnessA witnessE ≤ 2 ∧
      ¬ ∀ v : EuclideanSpace ℝ (Fin 2),
          witnessA.energyNorm (witnessE.toEuclideanLin v) ≤ 2 * witnessA.energyNorm v := by
    have h1 : ¬ twoMetricEnergyOpNorm witnessA witnessA witnessE ≤ 2 := by rw [hE_enorm]; norm_num
    exact ⟨h1, fun hv ↦ h1 ((hA.twoMetricEnergyOpNorm_le_iff hA witnessE (by norm_num)).mpr hv)⟩
  refine ⟨witnessA, witnessE, hA, hA_nondiag, hE_nondiag, hE_nsym, hIsESA, hAE, hNotESA,
    hE_enorm, hE_l2norm, ?_, hpos_le, hneg_le⟩
  rw [hE_enorm, hE_l2norm]
  norm_num

end FinTwoWitnesses

end Matrix
