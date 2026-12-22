/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.ODE.HyperbolicLinear

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Gershgorin Real-Part Bounds, Lyapunov Quadratic Forms, and Local Exponential Stability

This module develops three reusable pillars for local stability analysis of finite-dimensional
continuous-time ODEs:

1. **Gershgorin real-part eigenvalue bounds and weighted Hurwitz criteria (`Matrix`)**:
   real-part spectral upper bounds from unweighted and positive-diagonally weighted row
   Gershgorin sums, strict negative-sum Hurwitz stability criteria, and the characteristic
   polynomial bridge for `LinearMap.toContinuousLinearMap M.mulVecLin`.
2. **Continuous-time Lyapunov quadratic form and Lyapunov equation (`ContinuousLinearMap`)**:
   for a Hurwitz-stable operator `B` on a finite-dimensional real inner product space `H`, the
   improper integral bilinear form
   `B.lyapunovBilinForm u v = ∫ s in Set.Ioi 0, ⟪exp (s • B) u, exp (s • B) v⟫_ℝ`
   and quadratic form `B.lyapunovQuadratic u = B.lyapunovBilinForm u u`, with integrability,
   bilinearity, explicit coercivity and upper bounds, Fréchet differentiability, and the exact
   continuous-time Lyapunov equation `2 * B.lyapunovBilinForm u (B u) = -‖u‖ ^ 2`.
3. **Poincaré–Lyapunov nonlinear local exponential stability (`ODE`)**:
   transfer along `E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` and barrier comparison
   (`ODE.le_of_hasDerivWithinAt_le_neg_below_barrier`) yielding local invariance and uniform
   exponential decay near any equilibrium `x₀` whose linearization `A` is Hurwitz stable, together
   with `ι → ℝ` matrix-Jacobian specializations and `[Nontrivial]` positive and negative witnesses.

## Main declarations

* `Matrix.exists_re_le_add_offDiagRowSum_of_mulVec_eq_smul`,
  `Matrix.re_le_of_mulVec_eq_smul_of_add_offDiagRowSum_le`,
  `Matrix.re_le_of_aeval_charpoly_of_add_offDiagRowSum_le`,
  `Matrix.re_le_of_mulVec_eq_smul_of_weighted_add_offDiagRowSum_le`,
  `Matrix.re_le_of_aeval_charpoly_of_weighted_add_offDiagRowSum_le`,
  `Matrix.re_le_of_mulVec_eq_smul_of_add_div_weighted_le`,
  `Matrix.re_le_of_aeval_charpoly_of_add_div_weighted_le`,
  `Matrix.isHurwitzStable_of_add_offDiagRowSum_neg`,
  `Matrix.isHurwitzStable_of_weighted_add_offDiagRowSum_neg`,
  `Matrix.isHurwitzStable_of_add_div_weighted_neg`,
  `Matrix.charpoly_toContinuousLinearMap_mulVecLin`,
  `Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff`.
* `ContinuousLinearMap.charpoly_conj`, `ContinuousLinearMap.isHurwitzStable_conj_iff`,
  `ContinuousLinearMap.lyapunovBilinForm`, `ContinuousLinearMap.lyapunovQuadratic`,
  `ContinuousLinearMap.IsHurwitzStable.integrableOn_inner_exp_smul`,
  `ContinuousLinearMap.IsHurwitzStable.le_lyapunovQuadratic`,
  `ContinuousLinearMap.IsHurwitzStable.exists_abs_lyapunovBilinForm_le`,
  `ContinuousLinearMap.IsHurwitzStable.exists_lyapunovQuadratic_bounds`,
  `ContinuousLinearMap.IsHurwitzStable.exists_hasFDerivAt_lyapunovQuadratic`,
  `ContinuousLinearMap.IsHurwitzStable.hasDerivWithinAt_lyapunovQuadratic_comp`,
  `ContinuousLinearMap.IsHurwitzStable.two_mul_lyapunovBilinForm_apply`.
* `ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable`,
  `ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable`,
  `ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable`.
* `Matrix.isHurwitzStable_weightedGershgorin_twoByTwo_witness`,
  `Matrix.not_isHurwitzStable_posEigenvalue_twoByTwo_witness`,
  `ODE.exists_ball_localExpDecay_quadratic_real_witness`,
  `ODE.not_localExpDecay_posLinear_real_witness`,
  `ODE.not_localExpDecay_negCube_real_witness`.

## References

* Dawit Denu, Sedar Ngoma, Rachidi B. Salako, *Analysis of a time-delayed HIV/AIDS epidemic
  model with education campaigns*, arXiv:2101.05925 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology
open scoped InnerProductSpace

/-! ### 1. Gershgorin Real-Part Eigenvalue Bounds and Weighted Hurwitz Criteria -/

namespace Matrix

section GershgorinRealPart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma offDiagRowSum_map_algebraMap_real_complex (M : Matrix ι ι ℝ) (i : ι) :
    (M.map (algebraMap ℝ ℂ)).offDiagRowSum i = M.offDiagRowSum i := by
  simp [offDiagRowSum_def, Matrix.map_apply]

private lemma aeval_charpoly_eq_zero_iff_exists_mulVec_eq_smul (M : Matrix ι ι ℝ) (z : ℂ) :
    aeval z M.charpoly = 0 ↔
      ∃ v : ι → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
  have haeval : aeval z M.charpoly = (M.map (algebraMap ℝ ℂ)).charpoly.eval z := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

private lemma det_diagonal_ne_zero_of_pos {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).det ≠ 0 := by
  rw [Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'

private lemma diagonal_inv_mul_mul_apply (M : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (i j : ι) :
    ((Matrix.diagonal d)⁻¹ * M * Matrix.diagonal d) i j = (d i)⁻¹ * M i j * d j := by
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun k ↦ (d k)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun k ↦ (d k)⁻¹ * d k) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ inv_mul_cancel₀ (hd k).ne'
    rw [hfun, Matrix.diagonal_one]
  rw [hinv, Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma diagonal_inv_mul_mul_diag (M : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (i : ι) :
    ((Matrix.diagonal d)⁻¹ * M * Matrix.diagonal d) i i = M i i := by
  rw [diagonal_inv_mul_mul_apply M hd i i, mul_right_comm, inv_mul_cancel₀ (hd i).ne', one_mul]

private lemma offDiagRowSum_diagonal_inv_mul_mul (M : Matrix ι ι ℝ) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (i : ι) :
    ((Matrix.diagonal d)⁻¹ * M * Matrix.diagonal d).offDiagRowSum i =
      (∑ j ∈ Finset.univ.erase i, |M i j| * d j) / d i := by
  rw [offDiagRowSum_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagonal_inv_mul_mul_apply M hd i j, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (hd i)), abs_of_pos (hd j)]
  ring

private lemma charpoly_diagonal_inv_mul_mul (M : Matrix ι ι ℝ) {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    ((Matrix.diagonal d)⁻¹ * M * Matrix.diagonal d).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm ((Matrix.diagonal d)⁻¹ * M) (Matrix.diagonal d), ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (Matrix.diagonal d)
      (isUnit_iff_ne_zero.mpr (det_diagonal_ne_zero_of_pos hd)),
    Matrix.one_mul]

/-- **Gershgorin real-part localization (`mulVec` form)**: every complex eigenvalue `z` of a real
square matrix `M` satisfies `z.re ≤ M i i + M.offDiagRowSum i` for some row index `i`. -/
theorem exists_re_le_add_offDiagRowSum_of_mulVec_eq_smul {M : Matrix ι ι ℝ} {z : ℂ} {v : ι → ℂ}
    (hv : v ≠ 0) (hmv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    ∃ i : ι, z.re ≤ M i i + M.offDiagRowSum i := by
  obtain ⟨i, hi⟩ := exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hmv hv
  rw [mem_gershgorinRowDisk_iff, offDiagRowSum_map_algebraMap_real_complex] at hi
  refine ⟨i, ?_⟩
  have hre : z.re - M i i ≤ ‖z - (M.map (algebraMap ℝ ℂ)) i i‖ := by
    have hsub : z.re - M i i = (z - (M.map (algebraMap ℝ ℂ)) i i).re := by
      simp [Matrix.map_apply]
    rw [hsub]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  linarith

/-- **Gershgorin real-part upper bound (`mulVec` form)**: if `M i i + M.offDiagRowSum i ≤ c` for
every row `i`, then every complex eigenvalue `z` of `M` satisfies `z.re ≤ c`. -/
theorem re_le_of_mulVec_eq_smul_of_add_offDiagRowSum_le {M : Matrix ι ι ℝ} {z : ℂ} {v : ι → ℂ}
    {c : ℝ} (hv : v ≠ 0) (hmv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v)
    (hrow : ∀ i, M i i + M.offDiagRowSum i ≤ c) : z.re ≤ c := by
  obtain ⟨i, hi⟩ := exists_re_le_add_offDiagRowSum_of_mulVec_eq_smul hv hmv
  exact hi.trans (hrow i)

/-- **Gershgorin real-part upper bound (`charpoly` form)**: if `M i i + M.offDiagRowSum i ≤ c` for
every row `i`, then every complex root `z` of `M.charpoly` satisfies `z.re ≤ c`. -/
theorem re_le_of_aeval_charpoly_of_add_offDiagRowSum_le {M : Matrix ι ι ℝ} {z : ℂ} {c : ℝ}
    (hz : aeval z M.charpoly = 0) (hrow : ∀ i, M i i + M.offDiagRowSum i ≤ c) : z.re ≤ c := by
  obtain ⟨v, hv, hmv⟩ := (aeval_charpoly_eq_zero_iff_exists_mulVec_eq_smul M z).mp hz
  exact re_le_of_mulVec_eq_smul_of_add_offDiagRowSum_le hv hmv hrow

/-- **Weighted Gershgorin real-part upper bound (`charpoly` form, division form)**: if `d i > 0`
and `M i i + (∑ j ∈ Finset.univ.erase i, |M i j| * d j) / d i ≤ c` for all `i`, then every complex
root `z` of `M.charpoly` satisfies `z.re ≤ c`. -/
theorem re_le_of_aeval_charpoly_of_add_div_weighted_le {M : Matrix ι ι ℝ} {d : ι → ℝ} {z : ℂ}
    {c : ℝ} (hd : ∀ i, 0 < d i) (hz : aeval z M.charpoly = 0)
    (hrow : ∀ i, M i i + (∑ j ∈ Finset.univ.erase i, |M i j| * d j) / d i ≤ c) : z.re ≤ c := by
  have hz' : aeval z ((Matrix.diagonal d)⁻¹ * M * Matrix.diagonal d).charpoly = 0 := by
    rwa [charpoly_diagonal_inv_mul_mul M hd]
  refine re_le_of_aeval_charpoly_of_add_offDiagRowSum_le hz' fun i ↦ ?_
  rw [diagonal_inv_mul_mul_diag M hd i, offDiagRowSum_diagonal_inv_mul_mul M hd i]
  exact hrow i

/-- **Weighted Gershgorin real-part upper bound (`mulVec` form, division form)**: if `d i > 0` and
`M i i + (∑ j ∈ Finset.univ.erase i, |M i j| * d j) / d i ≤ c` for all `i`, then every complex
eigenvalue `z` of `M` satisfies `z.re ≤ c`. -/
theorem re_le_of_mulVec_eq_smul_of_add_div_weighted_le {M : Matrix ι ι ℝ} {d : ι → ℝ} {z : ℂ}
    {v : ι → ℂ} {c : ℝ} (hd : ∀ i, 0 < d i) (hv : v ≠ 0)
    (hmv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v)
    (hrow : ∀ i, M i i + (∑ j ∈ Finset.univ.erase i, |M i j| * d j) / d i ≤ c) : z.re ≤ c :=
  re_le_of_aeval_charpoly_of_add_div_weighted_le hd
    ((aeval_charpoly_eq_zero_iff_exists_mulVec_eq_smul M z).mpr ⟨v, hv, hmv⟩) hrow

/-- **Weighted Gershgorin real-part upper bound (`charpoly` form, cleared denominator)**: if
`d i > 0` and `M i i * d i + ∑ j ∈ Finset.univ.erase i, |M i j| * d j ≤ c * d i` for all `i`,
then every complex root `z` of `M.charpoly` satisfies `z.re ≤ c`. -/
theorem re_le_of_aeval_charpoly_of_weighted_add_offDiagRowSum_le {M : Matrix ι ι ℝ} {d : ι → ℝ}
    {z : ℂ} {c : ℝ} (hd : ∀ i, 0 < d i) (hz : aeval z M.charpoly = 0)
    (hrow : ∀ i, M i i * d i + ∑ j ∈ Finset.univ.erase i, |M i j| * d j ≤ c * d i) :
    z.re ≤ c := by
  refine re_le_of_aeval_charpoly_of_add_div_weighted_le hd hz fun i ↦ ?_
  have hdi := hd i
  rw [add_div_eq_mul_add_div _ _ hdi.ne', div_le_iff₀ hdi]
  exact hrow i

/-- **Weighted Gershgorin real-part upper bound (`mulVec` form, cleared denominator)**: if `d i > 0`
and `M i i * d i + ∑ j ∈ Finset.univ.erase i, |M i j| * d j ≤ c * d i` for all `i`, then every
complex eigenvalue `z` of `M` satisfies `z.re ≤ c`. -/
theorem re_le_of_mulVec_eq_smul_of_weighted_add_offDiagRowSum_le {M : Matrix ι ι ℝ} {d : ι → ℝ}
    {z : ℂ} {v : ι → ℂ} {c : ℝ} (hd : ∀ i, 0 < d i) (hv : v ≠ 0)
    (hmv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v)
    (hrow : ∀ i, M i i * d i + ∑ j ∈ Finset.univ.erase i, |M i j| * d j ≤ c * d i) :
    z.re ≤ c :=
  re_le_of_aeval_charpoly_of_weighted_add_offDiagRowSum_le hd
    ((aeval_charpoly_eq_zero_iff_exists_mulVec_eq_smul M z).mpr ⟨v, hv, hmv⟩) hrow

/-- **Unweighted Gershgorin Hurwitz criterion**: if `M i i + M.offDiagRowSum i < 0` for every row
`i`, then `M` is Hurwitz stable. -/
theorem isHurwitzStable_of_add_offDiagRowSum_neg {M : Matrix ι ι ℝ}
    (hrow : ∀ i, M i i + M.offDiagRowSum i < 0) : M.IsHurwitzStable := by
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmv
  obtain ⟨i, hi⟩ := exists_re_le_add_offDiagRowSum_of_mulVec_eq_smul hv hmv
  exact hi.trans_lt (hrow i)

/-- **Weighted Gershgorin Hurwitz criterion (division form)**: if `d i > 0` and
`M i i + (∑ j ∈ Finset.univ.erase i, |M i j| * d j) / d i < 0` for every row `i`, then `M` is
Hurwitz stable. -/
theorem isHurwitzStable_of_add_div_weighted_neg {M : Matrix ι ι ℝ} {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hrow : ∀ i, M i i + (∑ j ∈ Finset.univ.erase i, |M i j| * d j) / d i < 0) :
    M.IsHurwitzStable := by
  rw [← isHurwitzStable_conj_iff (det_diagonal_ne_zero_of_pos hd)]
  refine isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ ?_
  rw [diagonal_inv_mul_mul_diag M hd i, offDiagRowSum_diagonal_inv_mul_mul M hd i]
  exact hrow i

/-- **Weighted Gershgorin Hurwitz criterion (cleared denominator)**: if `d i > 0` and
`M i i * d i + ∑ j ∈ Finset.univ.erase i, |M i j| * d j < 0` for every row `i`, then `M` is
Hurwitz stable. -/
theorem isHurwitzStable_of_weighted_add_offDiagRowSum_neg {M : Matrix ι ι ℝ} {d : ι → ℝ}
    (hd : ∀ i, 0 < d i)
    (hrow : ∀ i, M i i * d i + ∑ j ∈ Finset.univ.erase i, |M i j| * d j < 0) :
    M.IsHurwitzStable := by
  refine isHurwitzStable_of_add_div_weighted_neg hd fun i ↦ ?_
  have hdi := hd i
  rw [add_div_eq_mul_add_div _ _ hdi.ne', div_lt_iff₀ hdi, zero_mul]
  exact hrow i

/-- The continuous linear map `LinearMap.toContinuousLinearMap M.mulVecLin` on `ι → ℝ` has
characteristic polynomial `M.charpoly`. -/
theorem charpoly_toContinuousLinearMap_mulVecLin (M : Matrix ι ι ℝ) :
    ((LinearMap.toContinuousLinearMap M.mulVecLin : (ι → ℝ) →L[ℝ] (ι → ℝ)) :
      (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).charpoly = M.charpoly := by
  let b := Pi.basisFun ℝ ι
  rw [← LinearMap.charpoly_toMatrix _ b,
    show LinearMap.toMatrix b b
      ((LinearMap.toContinuousLinearMap M.mulVecLin : (ι → ℝ) →L[ℝ] (ι → ℝ)) :
        (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = M by
      ext i j; simp [b, Matrix.mulVec_single]]

/-- A real square matrix `M` is Hurwitz stable if and only if
`LinearMap.toContinuousLinearMap M.mulVecLin` is Hurwitz stable on `ι → ℝ`. -/
@[simp]
theorem isHurwitzStable_toContinuousLinearMap_mulVecLin_iff (M : Matrix ι ι ℝ) :
    (LinearMap.toContinuousLinearMap M.mulVecLin : (ι → ℝ) →L[ℝ] (ι → ℝ)).IsHurwitzStable ↔
      M.IsHurwitzStable := by
  simp only [ContinuousLinearMap.isHurwitzStable_iff, isHurwitzStable_iff,
    charpoly_toContinuousLinearMap_mulVecLin]

end GershgorinRealPart

end Matrix

/-! ### 2. Continuous-Time Lyapunov Quadratic Form and Lyapunov Equation -/

namespace ContinuousLinearMap

section Similarity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Conjugation by a continuous linear equivalence `e : E ≃L[ℝ] F` preserves the characteristic
polynomial of a continuous linear endomorphism. -/
theorem charpoly_conj (e : E ≃L[ℝ] F) (A : E →L[ℝ] E) :
    (((e : E →L[ℝ] F).comp (A.comp (e.symm : F →L[ℝ] E)) : F →L[ℝ] F) : F →ₗ[ℝ] F).charpoly =
      (A : E →ₗ[ℝ] E).charpoly := by
  let b := Module.finBasis ℝ E
  let b' := b.map e.toLinearEquiv
  rw [← LinearMap.charpoly_toMatrix _ b', ← LinearMap.charpoly_toMatrix _ b]
  congr 1
  ext i j
  simp [b', LinearMap.toMatrix_apply]

/-- Hurwitz stability of a continuous linear endomorphism is invariant under conjugation by a
continuous linear equivalence `e : E ≃L[ℝ] F`. -/
@[simp]
theorem isHurwitzStable_conj_iff (e : E ≃L[ℝ] F) (A : E →L[ℝ] E) :
    ((e : E →L[ℝ] F).comp (A.comp (e.symm : F →L[ℝ] E))).IsHurwitzStable ↔ A.IsHurwitzStable := by
  simp only [isHurwitzStable_iff, charpoly_conj]

end Similarity

section LyapunovFormDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **continuous-time Lyapunov bilinear form** associated to a bounded operator `B : H →L[ℝ] H`,
defined by `∫ s in Set.Ioi 0, ⟪exp (s • B) u, exp (s • B) v⟫_ℝ`. -/
noncomputable def lyapunovBilinForm (B : H →L[ℝ] H) (u v : H) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), ⟪exp (s • B) u, exp (s • B) v⟫_ℝ

/-- Definitional expansion of `ContinuousLinearMap.lyapunovBilinForm`. -/
theorem lyapunovBilinForm_def (B : H →L[ℝ] H) (u v : H) :
    B.lyapunovBilinForm u v = ∫ s in Set.Ioi (0 : ℝ), ⟪exp (s • B) u, exp (s • B) v⟫_ℝ := rfl

/-- The **continuous-time Lyapunov quadratic form** `u ↦ B.lyapunovBilinForm u u`. -/
noncomputable def lyapunovQuadratic (B : H →L[ℝ] H) (u : H) : ℝ :=
  B.lyapunovBilinForm u u

/-- Definitional expansion of `ContinuousLinearMap.lyapunovQuadratic`. -/
theorem lyapunovQuadratic_def (B : H →L[ℝ] H) (u : H) :
    B.lyapunovQuadratic u = B.lyapunovBilinForm u u := rfl

/-- Integral-of-squared-norm formula for `ContinuousLinearMap.lyapunovQuadratic`. -/
theorem lyapunovQuadratic_eq_integral_norm_sq (B : H →L[ℝ] H) (u : H) :
    B.lyapunovQuadratic u = ∫ s in Set.Ioi (0 : ℝ), ‖exp (s • B) u‖ ^ 2 := by
  simp only [lyapunovQuadratic_def, lyapunovBilinForm_def, real_inner_self_eq_norm_sq]

/-- Symmetry of `ContinuousLinearMap.lyapunovBilinForm`. -/
theorem lyapunovBilinForm_symm (B : H →L[ℝ] H) (u v : H) :
    B.lyapunovBilinForm u v = B.lyapunovBilinForm v u := by
  simp only [lyapunovBilinForm_def, real_inner_comm]

@[simp, grind =]
theorem lyapunovBilinForm_zero_left (B : H →L[ℝ] H) (v : H) :
    B.lyapunovBilinForm 0 v = 0 := by
  simp [lyapunovBilinForm_def]

@[simp, grind =]
theorem lyapunovBilinForm_zero_right (B : H →L[ℝ] H) (u : H) :
    B.lyapunovBilinForm u 0 = 0 := by
  simp [lyapunovBilinForm_def]

/-- Left homogeneity of `ContinuousLinearMap.lyapunovBilinForm`. -/
@[simp, grind =]
theorem lyapunovBilinForm_smul_left (B : H →L[ℝ] H) (a : ℝ) (u v : H) :
    B.lyapunovBilinForm (a • u) v = a * B.lyapunovBilinForm u v := by
  simp only [lyapunovBilinForm_def, map_smul, real_inner_smul_left, integral_const_mul]

/-- Right homogeneity of `ContinuousLinearMap.lyapunovBilinForm`. -/
@[simp, grind =]
theorem lyapunovBilinForm_smul_right (B : H →L[ℝ] H) (a : ℝ) (u v : H) :
    B.lyapunovBilinForm u (a • v) = a * B.lyapunovBilinForm u v := by
  rw [lyapunovBilinForm_symm, lyapunovBilinForm_smul_left, lyapunovBilinForm_symm]

@[simp, grind =]
theorem lyapunovQuadratic_zero (B : H →L[ℝ] H) : B.lyapunovQuadratic 0 = 0 := by
  simp [lyapunovQuadratic_def]

/-- Nonnegativity of `ContinuousLinearMap.lyapunovQuadratic`. -/
theorem lyapunovQuadratic_nonneg (B : H →L[ℝ] H) (u : H) : 0 ≤ B.lyapunovQuadratic u := by
  rw [lyapunovQuadratic_eq_integral_norm_sq]
  exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _

private lemma norm_inner_exp_smul_le {B : H →L[ℝ] H} {K α s : ℝ} (hK : 0 < K)
    (hdecay : ‖exp (s • B)‖ ≤ K * Real.exp (-α * s)) (u v : H) :
    ‖⟪exp (s • B) u, exp (s • B) v⟫_ℝ‖ ≤ (K ^ 2 * ‖u‖ * ‖v‖) * Real.exp (-(2 * α) * s) := by
  have h1 : ‖exp (s • B) u‖ ≤ K * Real.exp (-α * s) * ‖u‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hdecay (norm_nonneg u))
  have h2 : ‖exp (s • B) v‖ ≤ K * Real.exp (-α * s) * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hdecay (norm_nonneg v))
  have hexp : Real.exp (-α * s) * Real.exp (-α * s) = Real.exp (-(2 * α) * s) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖⟪exp (s • B) u, exp (s • B) v⟫_ℝ‖
      ≤ ‖exp (s • B) u‖ * ‖exp (s • B) v‖ := norm_inner_le_norm _ _
    _ ≤ (K * Real.exp (-α * s) * ‖u‖) * (K * Real.exp (-α * s) * ‖v‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (K ^ 2 * ‖u‖ * ‖v‖) * Real.exp (-(2 * α) * s) := by rw [← hexp]; ring

end LyapunovFormDefs

section LyapunovFormHurwitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma continuous_exp_smul_apply (B : H →L[ℝ] H) (u : H) :
    Continuous fun s : ℝ ↦ exp (s • B) u :=
  (differentiable_exp_smul_const ℝ B).continuous.clm_apply continuous_const

/-- For a Hurwitz-stable operator `B`, the Lyapunov integrand `s ↦ ⟪exp (s • B) u, exp (s • B) v⟫`
is integrable on `(0, ∞)`. -/
theorem IsHurwitzStable.integrableOn_inner_exp_smul {B : H →L[ℝ] H} (hB : B.IsHurwitzStable)
    (u v : H) :
    IntegrableOn (fun s : ℝ ↦ ⟪exp (s • B) u, exp (s • B) v⟫_ℝ) (Set.Ioi 0) := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hB.exists_exp_decay
  have hcont : Continuous fun s : ℝ ↦ ⟪exp (s • B) u, exp (s • B) v⟫_ℝ :=
    (continuous_exp_smul_apply B u).inner (continuous_exp_smul_apply B v)
  have hdom := (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul
    (K ^ 2 * ‖u‖ * ‖v‖)
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact norm_inner_exp_smul_le hK (hdecay s (le_of_lt hs)) u v

/-- Left additivity of `ContinuousLinearMap.lyapunovBilinForm` for Hurwitz-stable `B`. -/
theorem IsHurwitzStable.lyapunovBilinForm_add_left {B : H →L[ℝ] H} (hB : B.IsHurwitzStable)
    (u₁ u₂ v : H) :
    B.lyapunovBilinForm (u₁ + u₂) v = B.lyapunovBilinForm u₁ v + B.lyapunovBilinForm u₂ v := by
  simp only [lyapunovBilinForm_def, map_add, inner_add_left]
  exact integral_add (hB.integrableOn_inner_exp_smul u₁ v) (hB.integrableOn_inner_exp_smul u₂ v)

/-- Right additivity of `ContinuousLinearMap.lyapunovBilinForm` for Hurwitz-stable `B`. -/
theorem IsHurwitzStable.lyapunovBilinForm_add_right {B : H →L[ℝ] H} (hB : B.IsHurwitzStable)
    (u v₁ v₂ : H) :
    B.lyapunovBilinForm u (v₁ + v₂) = B.lyapunovBilinForm u v₁ + B.lyapunovBilinForm u v₂ := by
  rw [lyapunovBilinForm_symm, hB.lyapunovBilinForm_add_left, lyapunovBilinForm_symm,
    lyapunovBilinForm_symm B v₂ u]

/-- Quadratic expansion of `ContinuousLinearMap.lyapunovQuadratic` for Hurwitz-stable `B`. -/
theorem IsHurwitzStable.lyapunovQuadratic_add {B : H →L[ℝ] H} (hB : B.IsHurwitzStable) (u h : H) :
    B.lyapunovQuadratic (u + h) =
      B.lyapunovQuadratic u + 2 * B.lyapunovBilinForm u h + B.lyapunovQuadratic h := by
  simp only [lyapunovQuadratic_def, hB.lyapunovBilinForm_add_left, hB.lyapunovBilinForm_add_right,
    lyapunovBilinForm_symm B h u]; ring

/-- **Explicit coercivity lower bound for the Lyapunov quadratic form**: for every Hurwitz-stable
operator `B` on a finite-dimensional real inner product space `H`,
`(1 / (2 * (‖B‖ + 1))) * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u`. -/
theorem IsHurwitzStable.le_lyapunovQuadratic {B : H →L[ℝ] H} (hB : B.IsHurwitzStable) (u : H) :
    (1 / (2 * (‖B‖ + 1))) * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := by
  let M : ℝ := ‖B‖ + 1
  have hM : 0 < M := by positivity
  have hlow_int := (integrableOn_exp_mul_Ioi (a := -(2 * M)) (by linarith) 0).mul_const (‖u‖ ^ 2)
  have hup_int : IntegrableOn (fun s : ℝ ↦ ‖exp (s • B) u‖ ^ 2) (Set.Ioi 0) := by
    simpa only [real_inner_self_eq_norm_sq] using hB.integrableOn_inner_exp_smul u u
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ), Real.exp (-(2 * M) * s) * ‖u‖ ^ 2 ≤ ‖exp (s • B) u‖ ^ 2 := by
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hback : u = exp ((-s) • B) (exp (s • B) u) := by
      rw [← ContinuousLinearMap.exp_add_smul_apply, neg_add_cancel, zero_smul, exp_zero,
        one_apply_eq_self]
    have hnorm_back : ‖exp ((-s) • B)‖ ≤ Real.exp (M * s) := by
      have h1 := TauCeti.norm_exp_smul_le (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H)) B (-s)
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hs0] at h1
      exact h1.trans (Real.exp_le_exp.mpr (by dsimp [M]; nlinarith))
    have hle : ‖u‖ ≤ Real.exp (M * s) * ‖exp (s • B) u‖ :=
      calc ‖u‖ = ‖exp ((-s) • B) (exp (s • B) u)‖ := congrArg norm hback
        _ ≤ ‖exp ((-s) • B)‖ * ‖exp (s • B) u‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Real.exp (M * s) * ‖exp (s • B) u‖ :=
            mul_le_mul_of_nonneg_right hnorm_back (norm_nonneg _)
    have hle' : Real.exp (-(M * s)) * ‖u‖ ≤ ‖exp (s • B) u‖ := by
      have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(M * s))).le
      rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    have hsq := pow_le_pow_left₀ (by positivity) hle' 2
    rw [mul_pow, ← Real.exp_natCast_mul] at hsq
    simpa only [show (2 : ℕ) * -(M * s) = -(2 * M) * s by push_cast; ring] using hsq
  have hint := setIntegral_mono_on hlow_int hup_int measurableSet_Ioi hpt
  rw [integral_mul_const, integral_exp_mul_Ioi (a := -(2 * M)) (by linarith) 0, mul_zero,
    Real.exp_zero, neg_div_neg_eq, ← lyapunovQuadratic_eq_integral_norm_sq] at hint
  exact hint

/-- **Bilinear boundedness of the Lyapunov form**: for a Hurwitz-stable operator `B`, there exists
`c₂ > 0` such that `|B.lyapunovBilinForm u v| ≤ c₂ * ‖u‖ * ‖v‖` for all `u, v : H`. -/
theorem IsHurwitzStable.exists_abs_lyapunovBilinForm_le {B : H →L[ℝ] H} (hB : B.IsHurwitzStable) :
    ∃ c₂ > (0 : ℝ), ∀ u v : H, |B.lyapunovBilinForm u v| ≤ c₂ * ‖u‖ * ‖v‖ := by
  obtain ⟨K, α, hK, hα, hdecay⟩ := hB.exists_exp_decay
  refine ⟨K ^ 2 / (2 * α), by positivity, fun u v ↦ ?_⟩
  have hdom := (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul
    (K ^ 2 * ‖u‖ * ‖v‖)
  calc |B.lyapunovBilinForm u v|
      = ‖∫ s in Set.Ioi (0 : ℝ), ⟪exp (s • B) u, exp (s • B) v⟫_ℝ‖ := rfl
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), ‖⟪exp (s • B) u, exp (s • B) v⟫_ℝ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ s in Set.Ioi (0 : ℝ), (K ^ 2 * ‖u‖ * ‖v‖) * Real.exp (-(2 * α) * s) :=
        setIntegral_mono_on (hB.integrableOn_inner_exp_smul u v).norm hdom measurableSet_Ioi
          fun s hs ↦ norm_inner_exp_smul_le hK (hdecay s (le_of_lt hs)) u v
    _ = (K ^ 2 * ‖u‖ * ‖v‖) * (-(Real.exp (-(2 * α) * 0)) / -(2 * α)) := by
        rw [integral_const_mul, integral_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0]
    _ = (K ^ 2 / (2 * α)) * ‖u‖ * ‖v‖ := by rw [mul_zero, Real.exp_zero, neg_div_neg_eq]; ring

/-- **Quadratic coercivity and upper bound for `lyapunovQuadratic`**: for a Hurwitz-stable
operator `B`, there exist `c₁ > 0` and `c₂ > 0` with `c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u ≤ c₂ *
‖u‖ ^ 2` for all `u : H`. -/
theorem IsHurwitzStable.exists_lyapunovQuadratic_bounds {B : H →L[ℝ] H} (hB : B.IsHurwitzStable) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u ∧ B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := by
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  refine ⟨1 / (2 * (‖B‖ + 1)), c₂, by positivity, hc₂, fun u ↦ ⟨hB.le_lyapunovQuadratic u, ?_⟩⟩
  calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
    _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
    _ = c₂ * ‖u‖ ^ 2 := by ring

/-- **Fréchet differentiability of `ContinuousLinearMap.lyapunovQuadratic`**: for Hurwitz-stable
`B`, at each `u : H` there is a continuous linear functional `L : H →L[ℝ] ℝ` with
`HasFDerivAt B.lyapunovQuadratic L u` and `L h = 2 * B.lyapunovBilinForm u h` for every `h : H`. -/
theorem IsHurwitzStable.exists_hasFDerivAt_lyapunovQuadratic {B : H →L[ℝ] H}
    (hB : B.IsHurwitzStable) (u : H) :
    ∃ L : H →L[ℝ] ℝ, HasFDerivAt B.lyapunovQuadratic L u ∧
      ∀ h : H, L h = 2 * B.lyapunovBilinForm u h := by
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  let Llin : H →ₗ[ℝ] ℝ :=
    { toFun := fun h ↦ 2 * B.lyapunovBilinForm u h
      map_add' := fun h₁ h₂ ↦ by rw [hB.lyapunovBilinForm_add_right]; ring
      map_smul' := fun a h ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, lyapunovBilinForm_smul_right]; ring }
  let L : H →L[ℝ] ℝ := Llin.mkContinuous (2 * c₂ * ‖u‖) fun h ↦ by
    change |2 * B.lyapunovBilinForm u h| ≤ (2 * c₂ * ‖u‖) * ‖h‖
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hub u h]
  refine ⟨L, ?_, fun _ ↦ rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : H) (div_pos hε hc₂)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hdiff : B.lyapunovQuadratic (u + h) - B.lyapunovQuadratic u - L h =
      B.lyapunovQuadratic h := by
    change B.lyapunovQuadratic (u + h) - B.lyapunovQuadratic u - 2 * B.lyapunovBilinForm u h = _
    linarith [hB.lyapunovQuadratic_add u h]
  rw [hdiff, Real.norm_eq_abs]
  calc |B.lyapunovQuadratic h| ≤ c₂ * ‖h‖ * ‖h‖ := hub h h
    _ ≤ ε * ‖h‖ := by gcongr; exact (lt_div_iff₀' hc₂).mp hh |>.le

/-- Continuity of `ContinuousLinearMap.lyapunovQuadratic` for Hurwitz-stable `B`. -/
theorem IsHurwitzStable.continuous_lyapunovQuadratic {B : H →L[ℝ] H} (hB : B.IsHurwitzStable) :
    Continuous B.lyapunovQuadratic :=
  continuous_iff_continuousAt.mpr fun u ↦
    let ⟨_, hL, _⟩ := hB.exists_hasFDerivAt_lyapunovQuadratic u
    hL.continuousAt

/-- Chain rule for `ContinuousLinearMap.lyapunovQuadratic` along a curve `y : ℝ → H` with
derivative `y'` within `s` at `t`. -/
theorem IsHurwitzStable.hasDerivWithinAt_lyapunovQuadratic_comp {B : H →L[ℝ] H}
    (hB : B.IsHurwitzStable) {y : ℝ → H} {y' : H} {s : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun τ ↦ B.lyapunovQuadratic (y τ))
      (2 * B.lyapunovBilinForm (y t) y') s t := by
  obtain ⟨L, hL, hL_eq⟩ := hB.exists_hasFDerivAt_lyapunovQuadratic (y t)
  simpa only [Function.comp_def, hL_eq] using hL.comp_hasDerivWithinAt t hy

/-- **Continuous-time Lyapunov equation**: for every Hurwitz-stable operator `B` on a
finite-dimensional real inner product space `H` and every `u : H`,
`2 * B.lyapunovBilinForm u (B u) = -‖u‖ ^ 2`. -/
theorem IsHurwitzStable.two_mul_lyapunovBilinForm_apply {B : H →L[ℝ] H} (hB : B.IsHurwitzStable)
    (u : H) :
    2 * B.lyapunovBilinForm u (B u) = -(‖u‖ ^ 2) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hB.exists_exp_decay
  let g : ℝ → ℝ := fun s ↦ ‖exp (s • B) u‖ ^ 2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (2 * ⟪exp (s • B) u, exp (s • B) (B u)⟫_ℝ) s := fun s ↦ by
    have horb : HasDerivAt (fun τ : ℝ ↦ exp (τ • B) u) (exp (s • B) (B u)) s := by
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
        (hasDerivAt_exp_smul_const B s).clm_apply (hasDerivAt_const s u)
    have hsq : HasDerivAt g
        (⟪exp (s • B) u, exp (s • B) (B u)⟫_ℝ + ⟪exp (s • B) (B u), exp (s • B) u⟫_ℝ) s := by
      simpa only [g, real_inner_self_eq_norm_sq] using horb.inner ℝ horb
    exact hsq.congr_deriv (by rw [real_inner_comm (exp (s • B) (B u)), two_mul])
  have hg'_int : IntegrableOn (fun s : ℝ ↦ 2 * ⟪exp (s • B) u, exp (s • B) (B u)⟫_ℝ)
      (Set.Ioi 0) := (hB.integrableOn_inner_exp_smul u (B u)).const_mul 2
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun s : ℝ ↦ (K * Real.exp (-α * s) * ‖u‖) ^ 2)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hdecay s hs) (norm_nonneg u))) 2
    · have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-α * s)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      have hlin : Tendsto (fun s : ℝ ↦ K * Real.exp (-α * s) * ‖u‖) atTop (𝓝 0) := by
        simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖u‖
      simpa [zero_pow two_ne_zero] using hlin.pow 2
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hg_deriv s) hg'_int hg_tendsto
  rw [integral_const_mul, ← lyapunovBilinForm_def, zero_sub] at hftc
  simpa [g] using hftc

end LyapunovFormHurwitz

end ContinuousLinearMap

/-! ### 3. Poincaré–Lyapunov Nonlinear Local Exponential Stability -/

namespace ODE

section PoincareLyapunov

private lemma exists_ball_localExpDecay_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    {r : ℝ} (hr : 0 < r) (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → H, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧
          ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦ by
    calc B.lyapunovQuadratic u ≤ |B.lyapunovBilinForm u u| := le_abs_self _
      _ ≤ c₂ * ‖u‖ * ‖u‖ := hub u u
      _ = c₂ * ‖u‖ ^ 2 := by ring
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  let ρ : ℝ := min r ρ₁; have hρ : 0 < ρ := lt_min hr hρ₁
  let Bbar : ℝ := c₁ * (ρ / 2) ^ 2; have hBbar : 0 < Bbar := by positivity
  let μ : ℝ := 1 / (2 * c₂); have hμ : 0 < μ := by positivity
  let α : ℝ := μ / 2; have hα : 0 < α := by positivity
  let K : ℝ := max 1 (Real.sqrt (c₂ / c₁))
  let δ : ℝ := min (r / 2) (Real.sqrt (Bbar / c₂))
  refine ⟨δ, ⟨lt_min (half_pos hr) (Real.sqrt_pos.mpr (div_pos hBbar hc₂)),
    (min_le_left _ _).trans_lt (half_lt_self hr)⟩, K, le_max_left _ _, α, hα,
    fun x hx_cont hx_deriv hx0 ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hx_cont.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt V (V' s) (Set.Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp
      (((hx_deriv s hs).mono (Set.Ici_subset_Ici.mpr hs)).sub_const x₀)
  have hV0_le : V 0 ≤ Bbar := by
    have hsq : ‖x 0 - x₀‖ ^ 2 ≤ Bbar / c₂ := by
      have := pow_le_pow_left₀ (norm_nonneg _) (hx0.le.trans (min_le_right _ _)) 2
      rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at this
    calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
      _ ≤ c₂ * (Bbar / c₂) := mul_le_mul_of_nonneg_left hsq hc₂.le
      _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
  have hbelow_norm : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
    le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
  have hV_dec : ∀ s ∈ Set.Ici (0 : ℝ), V s ≤ Bbar → V' s ≤ -μ * V s := fun s _ hVs ↦ by
    set u : H := x s - x₀
    have hu_lt : dist (x s) x₀ < ρ₁ := by
      rw [dist_eq_norm]
      exact (hbelow_norm u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right r ρ₁))
    have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
      simpa only [hf0, sub_zero, u] using hrem hu_lt
    set w : H := f (x s) - B u
    have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
      dsimp only [V']
      rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
        hB.two_mul_lyapunovBilinForm_apply]
    have hpert : 2 * B.lyapunovBilinForm u w ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith
    have hdiv : V s / c₂ ≤ ‖u‖ ^ 2 := (div_le_iff₀ hc₂).mpr (by rw [mul_comm]; exact hup u)
    calc V' s ≤ -(1 / 2 : ℝ) * ‖u‖ ^ 2 := by linarith
      _ ≤ -(1 / 2 : ℝ) * (V s / c₂) := mul_le_mul_of_nonpos_left hdiv (by norm_num)
      _ = -μ * V s := by dsimp [μ]; ring
  intro t ht
  obtain ⟨hVt_bar, hVt_exp⟩ :=
    le_of_hasDerivWithinAt_le_neg_below_barrier hμ hBbar hV_cont hV_deriv hV0_le hV_dec ht
  rw [sub_zero] at hVt_exp
  refine ⟨(hbelow_norm (x t - x₀) hVt_bar).trans_lt ((half_lt_self hρ).trans_le (min_le_left r ρ₁)),
    le_of_sq_le_sq ?_ (by positivity)⟩
  have h1 : c₁ * ‖x t - x₀‖ ^ 2 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) :=
    (hlow _).trans (hVt_exp.trans (mul_le_mul_of_nonneg_right (hup _) (Real.exp_pos _).le))
  have h2 : ‖x t - x₀‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  have hsq_exp : (Real.exp (-α * t)) ^ 2 = Real.exp (-μ * t) := by
    rw [← Real.exp_natCast_mul]; congr 1; dsimp [α]; ring
  have hKsq : c₂ / c₁ ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right (1 : ℝ) (Real.sqrt (c₂ / c₁))) 2
    rwa [Real.sq_sqrt (div_pos hc₂ hc₁).le] at this
  calc ‖x t - x₀‖ ^ 2 ≤ (c₂ / c₁) * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) := h2
    _ ≤ K ^ 2 * ‖x 0 - x₀‖ ^ 2 * Real.exp (-μ * t) := by gcongr
    _ = (K * Real.exp (-α * t) * ‖x 0 - x₀‖) ^ 2 := by rw [mul_pow, mul_pow, hsq_exp]; ring

/-- **Poincaré–Lyapunov local exponential stability theorem (with prescribed ball radius)**:
let `f : E → E` on a finite-dimensional real normed space vanish at `x₀` (`f x₀ = 0`) and have
Hurwitz-stable Fréchet derivative `A` at `x₀`. Then for every prescribed radius `r > 0`, there
exist `δ ∈ (0, r)`, `K ≥ 1`, and `α > 0` such that every trajectory `x : ℝ → E` continuous on
`[0, ∞)` satisfying `HasDerivWithinAt x (f (x t)) (Set.Ici 0) t` for all `t ≥ 0` with
`‖x 0 - x₀‖ < δ` remains in the open `r`-ball around `x₀` and decays exponentially:
`‖x t - x₀‖ < r` and `‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖` for all `t ≥ 0`. -/
theorem exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E} {r : ℝ} (hr : 0 < r)
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧
          ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨r / 2, ⟨half_pos hr, half_lt_self hr⟩, 1, le_rfl, 1, one_pos, fun x _ _ _ t _ ↦ ?_⟩
    simp [Subsingleton.elim (x t - x₀) 0, Subsingleton.elim (x 0 - x₀) 0, hr]
  · let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
    let B : H →L[ℝ] H := (e : E →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] E))
    have hB : B.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA
    let g : H → H := fun y ↦ e (f (e.symm y))
    let y₀ : H := e x₀
    have hg0 : g y₀ = 0 := by simp [g, y₀, hf0]
    have hgderiv : HasFDerivAt g B y₀ := by
      have hf' : HasFDerivAt f A (e.symm y₀) := by simpa [y₀] using hfderiv
      exact (e : E →L[ℝ] H).hasFDerivAt.comp y₀ (hf'.comp y₀ (e.symm : H →L[ℝ] E).hasFDerivAt)
    have hC₁ : 0 < ‖(e : E →L[ℝ] H)‖ := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      have hev : e v = 0 := by simpa using DFunLike.congr_fun h v
      exact hv (e.injective (hev.trans (map_zero e).symm))
    have hC₂ : 0 < ‖(e.symm : H →L[ℝ] E)‖ := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact hv (by simpa using DFunLike.congr_fun h (e v))
    let C₁ : ℝ := ‖(e : E →L[ℝ] H)‖; let C₂ : ℝ := ‖(e.symm : H →L[ℝ] E)‖
    obtain ⟨δH, ⟨hδH_pos, _⟩, KH, hKH, α, hα, hdecayH⟩ :=
      exists_ball_localExpDecay_innerProductSpace (r := r / C₂) (div_pos hr hC₂) hg0 hgderiv hB
    let δ : ℝ := min (r / 2) (δH / C₁); let K : ℝ := max 1 (C₂ * KH * C₁)
    refine ⟨δ, ⟨lt_min (half_pos hr) (div_pos hδH_pos hC₁),
      (min_le_left _ _).trans_lt (half_lt_self hr)⟩, K, le_max_left _ _, α, hα,
      fun x hx_cont hx_deriv hx0 t ht ↦ ?_⟩
    let y : ℝ → H := fun s ↦ e (x s)
    have hy_cont : ContinuousOn y (Set.Ici 0) := e.continuous.comp_continuousOn hx_cont
    have hy_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (g (y s)) (Set.Ici 0) s :=
      fun s hs ↦ by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, y, g,
          ContinuousLinearEquiv.symm_apply_apply] using
          (e : E →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt s (hx_deriv s hs)
    have h0le : ‖y 0 - y₀‖ ≤ C₁ * ‖x 0 - x₀‖ := by
      rw [show y 0 - y₀ = (e : E →L[ℝ] H) (x 0 - x₀) by simp [y, y₀]]
      exact ContinuousLinearMap.le_opNorm (e : E →L[ℝ] H) (x 0 - x₀)
    have hy0 : ‖y 0 - y₀‖ < δH :=
      h0le.trans_lt ((mul_lt_mul_of_pos_left (hx0.trans_le (min_le_right _ _)) hC₁).trans_eq
        (mul_div_cancel₀ δH hC₁.ne'))
    obtain ⟨hballH, hdecH⟩ := hdecayH y hy_cont hy_deriv hy0 t ht
    have hback : ‖x t - x₀‖ ≤ C₂ * ‖y t - y₀‖ := by
      rw [show x t - x₀ = (e.symm : H →L[ℝ] E) (y t - y₀) by simp [y, y₀]]
      exact ContinuousLinearMap.le_opNorm (e.symm : H →L[ℝ] E) (y t - y₀)
    refine ⟨hback.trans_lt ((mul_lt_mul_of_pos_left hballH hC₂).trans_eq
      (mul_div_cancel₀ r hC₂.ne')), ?_⟩
    calc ‖x t - x₀‖ ≤ C₂ * ‖y t - y₀‖ := hback
      _ ≤ C₂ * (KH * Real.exp (-α * t) * ‖y 0 - y₀‖) := mul_le_mul_of_nonneg_left hdecH hC₂.le
      _ ≤ C₂ * (KH * Real.exp (-α * t) * (C₁ * ‖x 0 - x₀‖)) := by gcongr
      _ = (C₂ * KH * C₁) * Real.exp (-α * t) * ‖x 0 - x₀‖ := by ring
      _ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by gcongr; exact le_max_right _ _

/-- **Poincaré–Lyapunov local exponential stability theorem**: if `f : E → E` on a
finite-dimensional real normed space satisfies `f x₀ = 0` and `HasFDerivAt f A x₀` with
`A.IsHurwitzStable`, then every solution on `[0, ∞)` starting sufficiently close to `x₀` decays
exponentially to `x₀`. -/
theorem exists_localExpDecay_of_hasFDerivAt_isHurwitzStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {x₀ : E} {A : E →L[ℝ] E}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀) (hA : A.IsHurwitzStable) :
    ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable one_pos hf0 hfderiv hA
  exact ⟨δ, hδ.1, K, hK, α, hα, fun x hx_cont hx_deriv hx0 t ht ↦
    (hdec x hx_cont hx_deriv hx0 t ht).2⟩

/-- **Matrix-Jacobian Poincaré–Lyapunov local exponential stability theorem on `ι → ℝ`**: if
`f : (ι → ℝ) → (ι → ℝ)` satisfies `f x₀ = 0` and has Jacobian matrix `J : Matrix ι ι ℝ` at `x₀`
with `J.IsHurwitzStable`, then for every prescribed radius `r > 0`, solutions starting sufficiently
close to `x₀` stay in the `r`-ball and decay exponentially to `x₀`. -/
theorem exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x₀ : ι → ℝ} {J : Matrix ι ι ℝ} {r : ℝ} (hr : 0 < r)
    (hf0 : f x₀ = 0)
    (hfderiv : HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) x₀)
    (hJ : J.IsHurwitzStable) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → ι → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧
          ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ :=
  exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr hf0 hfderiv
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff J).mpr hJ)

end PoincareLyapunov

end ODE

/-! ### 4. Nontrivial Positive and Negative Witnesses -/

namespace Matrix

/-- **Positive weighted Gershgorin witness (`Fin 2 × Fin 2`)**: the real matrix
`Matrix.of ![![-2, 3], ![1 / 2, -2]]` violates the unweighted row Gershgorin negative-sum test
(`M 0 0 + M.offDiagRowSum 0 = 1 > 0`), yet satisfies the weighted Hurwitz criterion with weights
`d = ![2, 1]` and is therefore Hurwitz stable. -/
theorem isHurwitzStable_weightedGershgorin_twoByTwo_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 3], ![1 / 2, -2]]
    0 < M 0 0 + M.offDiagRowSum 0 ∧ M.IsHurwitzStable := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-2 : ℝ), 3], ![1 / 2, -2]]
  refine ⟨by simp [M, offDiagRowSum_def, Fin.sum_univ_two]; norm_num,
    isHurwitzStable_of_weighted_add_offDiagRowSum_neg
      (d := ![2, 1]) (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ ?_)⟩
  fin_cases i
  · simp [M, Fin.sum_univ_two]; norm_num
  · simp [M, Fin.sum_univ_two]

/-- **Negative Hurwitz witness (`Fin 2 × Fin 2`)**: the real matrix
`Matrix.of ![![-1, 2], ![2, -1]]` has strictly negative diagonal entries yet possesses the real
eigenvalue `1 > 0` with eigenvector `![1, 1]`, so it is not Hurwitz stable. -/
theorem not_isHurwitzStable_posEigenvalue_twoByTwo_witness :
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 2], ![2, -1]]
    ¬ N.IsHurwitzStable := by
  dsimp only
  set N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 2], ![2, -1]]
  rw [isHurwitzStable_iff_forall_eigenvector]
  intro h
  have hv : (![(1 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hmv : (N.map (algebraMap ℝ ℂ)) *ᵥ ![(1 : ℂ), 1] = (1 : ℂ) • ![(1 : ℂ), 1] := by
    ext i; fin_cases i <;> simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hlt := h 1 ![(1 : ℂ), 1] hv hmv
  norm_num at hlt

end Matrix

namespace ODE

/-- **Positive Poincaré–Lyapunov witness on `ℝ`**: the nonlinear ODE `x' = -x + x ^ 2` has a
Hurwitz-stable equilibrium at `x₀ = 0` and admits uniform local exponential decay inside `(-1/2,
1/2)`. -/
theorem exists_ball_localExpDecay_quadratic_real_witness :
    ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (-(x t) + (x t) ^ 2) (Set.Ici 0) t) →
        ‖x 0 - 0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - 0‖ < 1 / 2 ∧
          ‖x t - 0‖ ≤ K * Real.exp (-α * t) * ‖x 0 - 0‖ := by
  have hfderiv : HasFDerivAt (fun x : ℝ ↦ -x + x ^ 2) (-(ContinuousLinearMap.id ℝ ℝ)) 0 := by
    have hd : HasDerivAt (fun x : ℝ ↦ -x + x ^ 2) (-1 : ℝ) 0 := by
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ) 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      simpa using (hasDerivAt_id (0 : ℝ)).neg.fun_add h2
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) =
        -(ContinuousLinearMap.id ℝ ℝ) := by ext; simp
    simpa [hlin] using hd.hasFDerivAt
  exact exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable (r := 1 / 2) (by norm_num)
    (by norm_num) hfderiv ContinuousLinearMap.isHurwitzStable_neg_id

/-- **Negative unstable-equilibrium witness on `ℝ`**: the linear ODE `x' = x` has non-Hurwitz
linearization `id` and fails local exponential decay at `0` for every `δ > 0`, `K ≥ 1`, and
`α > 0`. -/
theorem not_localExpDecay_posLinear_real_witness :
    ∀ δ > (0 : ℝ), ∀ K ≥ (1 : ℝ), ∀ α > (0 : ℝ),
      ¬ (∀ x : ℝ → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (x t) (Set.Ici 0) t) →
          ‖x 0 - 0‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - 0‖ ≤ K * Real.exp (-α * t) * ‖x 0 - 0‖) := by
  intro δ hδ K hK α hα hdec
  let x : ℝ → ℝ := fun t ↦ (δ / 2) * Real.exp t
  have hx_cont : ContinuousOn x (Set.Ici 0) :=
    (continuous_const.mul Real.continuous_exp).continuousOn
  have hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (x t) (Set.Ici 0) t := fun t _ ↦
    ((Real.hasDerivAt_exp t).const_mul (δ / 2)).hasDerivWithinAt
  have hx0 : ‖x 0 - 0‖ < δ := by
    simp only [x, Real.exp_zero, mul_one, sub_zero, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith
  let t : ℝ := Real.log (K + 1) + 1
  have ht : 0 ≤ t := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ K + 1)]
  have hbound := hdec x hx_cont hx_deriv hx0 t ht
  simp only [x, Real.exp_zero, mul_one, sub_zero, Real.norm_eq_abs,
    abs_of_pos (mul_pos (half_pos hδ) (Real.exp_pos t)), abs_of_pos (half_pos hδ)] at hbound
  have hexp_le : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_gt : K < Real.exp t :=
    (lt_add_one K).trans_eq (Real.exp_log (by linarith)).symm |>.trans
      (Real.exp_lt_exp.mpr (lt_add_one _))
  have hstep : Real.exp t ≤ K * Real.exp (-α * t) :=
    le_of_mul_le_mul_left (by linarith : (δ / 2) * Real.exp t ≤ (δ / 2) * (K * Real.exp (-α * t)))
      (half_pos hδ)
  nlinarith

/-- **Negative non-Hurwitz slow-decay witness on `ℝ`**: the nonlinear ODE `x' = -x ^ 3` has
asymptotically stable equilibrium `0` with zero (non-Hurwitz) linearization, yet fails local
exponential decay at `0` for every `δ > 0`, `K ≥ 1`, and `α > 0`. -/
theorem not_localExpDecay_negCube_real_witness :
    ¬ (0 : ℝ →L[ℝ] ℝ).IsHurwitzStable ∧
      ∀ δ > (0 : ℝ), ∀ K ≥ (1 : ℝ), ∀ α > (0 : ℝ),
        ¬ (∀ x : ℝ → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (-(x t ^ 3)) (Set.Ici 0) t) →
            ‖x 0 - 0‖ < δ →
            ∀ t ≥ (0 : ℝ), ‖x t - 0‖ ≤ K * Real.exp (-α * t) * ‖x 0 - 0‖) := by
  refine ⟨fun h ↦ ContinuousLinearMap.not_isSpectrallyHyperbolic_zero h.isSpectrallyHyperbolic,
    fun δ hδ K hK α hα hdec ↦ ?_⟩
  let c : ℝ := δ / 2; have hc : 0 < c := half_pos hδ
  let q : ℝ → ℝ := fun t ↦ 1 + 2 * c ^ 2 * t
  let x : ℝ → ℝ := fun t ↦ c / Real.sqrt (q t)
  have hq_pos : ∀ t ≥ (0 : ℝ), 0 < q t := fun t ht ↦ by dsimp [q]; positivity
  have hx_cont : ContinuousOn x (Set.Ici 0) :=
    continuousOn_const.div
      (continuous_const.add (continuous_const.mul continuous_id)).sqrt.continuousOn
      (fun t ht ↦ (Real.sqrt_pos.mpr (hq_pos t ht)).ne')
  have hx_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (-(x t ^ 3)) (Set.Ici 0) t := by
    intro t ht
    have hqt : 0 < q t := hq_pos t ht
    have hq_d : HasDerivAt q (2 * c ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add
        ((hasDerivAt_id t).const_mul (2 * c ^ 2))).congr_deriv (by ring)
    have hsq_d := hq_d.sqrt hqt.ne'
    have hdiv_d := ((hasDerivAt_const t c).fun_div hsq_d (Real.sqrt_pos.mpr hqt).ne').congr_deriv
      (by ring : (0 * Real.sqrt (q t) - c * (2 * c ^ 2 / (2 * Real.sqrt (q t)))) /
        Real.sqrt (q t) ^ 2 = -(c * (2 * c ^ 2 / (2 * Real.sqrt (q t)))) / Real.sqrt (q t) ^ 2)
    refine hdiv_d.hasDerivWithinAt.congr_deriv ?_
    have hsq_ne : Real.sqrt (q t) ≠ 0 := (Real.sqrt_pos.mpr hqt).ne'
    dsimp only [x]; field_simp [hsq_ne]
  have hx0 : ‖x 0 - 0‖ < δ := by
    simp only [x, q, mul_zero, add_zero, Real.sqrt_one, div_one, sub_zero, Real.norm_eq_abs,
      abs_of_pos hc]; dsimp [c]; linarith
  let t : ℝ := max 1 ((K ^ 2 * (1 + 2 * c ^ 2)) / α ^ 2)
  have ht1 : 1 ≤ t := le_max_left _ _; have ht0 : 0 ≤ t := by linarith
  have hbound := hdec x hx_cont hx_deriv hx0 t ht0
  have hxt_pos : 0 < x t := div_pos hc (Real.sqrt_pos.mpr (hq_pos t ht0))
  simp only [x, q, mul_zero, add_zero, Real.sqrt_one, div_one, sub_zero, Real.norm_eq_abs,
    abs_of_pos hxt_pos, abs_of_pos hc] at hbound
  have hle_div : 1 / Real.sqrt (1 + 2 * c ^ 2 * t) ≤ K * Real.exp (-α * t) :=
    le_of_mul_le_mul_left
      (by simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hbound) hc
  have hsq_le : 1 / (1 + 2 * c ^ 2 * t) ≤ K ^ 2 * Real.exp (-(2 * α * t)) := by
    have hsq := pow_le_pow_left₀ (by positivity) hle_div 2
    rw [div_pow, one_pow, Real.sq_sqrt (hq_pos t ht0).le, mul_pow, ← Real.exp_natCast_mul] at hsq
    simpa only [show (2 : ℕ) * (-α * t) = -(2 * α * t) by push_cast; ring] using hsq
  have hexp_le : Real.exp (2 * α * t) ≤ K ^ 2 * (1 + 2 * c ^ 2 * t) := by
    have h1 := mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos (2 * α * t)).le
    rw [mul_assoc (K ^ 2), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (hq_pos t ht0).le
    rwa [mul_comm (1 / (1 + 2 * c ^ 2 * t)), mul_assoc, one_div,
      inv_mul_cancel₀ (hq_pos t ht0).ne', mul_one] at h2
  have hquad : 1 + (2 * α * t) + (2 * α * t) ^ 2 / 2 ≤ Real.exp (2 * α * t) := by
    have h := Real.sum_le_exp_of_nonneg (x := 2 * α * t) (by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hK2 : K ^ 2 * (1 + 2 * c ^ 2) ≤ α ^ 2 * t := by
    have ht_ge : (K ^ 2 * (1 + 2 * c ^ 2)) / α ^ 2 ≤ t := le_max_right _ _
    rw [div_le_iff₀ (sq_pos_of_pos hα)] at ht_ge; linarith
  have hrhs_le : K ^ 2 * (1 + 2 * c ^ 2 * t) ≤ α ^ 2 * t ^ 2 := by
    calc K ^ 2 * (1 + 2 * c ^ 2 * t)
        ≤ K ^ 2 * ((1 + 2 * c ^ 2) * t) := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg K)
      _ = (K ^ 2 * (1 + 2 * c ^ 2)) * t := by ring
      _ ≤ (α ^ 2 * t) * t := mul_le_mul_of_nonneg_right hK2 ht0
      _ = α ^ 2 * t ^ 2 := by ring
  nlinarith [sq_pos_of_pos (mul_pos hα (lt_of_lt_of_le zero_lt_one ht1))]

end ODE
