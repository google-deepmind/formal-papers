/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.RuizScaling
public import TauCeti.Analysis.InnerProductSpace.Frame.Basic
public import TauCeti.Analysis.InnerProductSpace.Frame.Examples
public import TauCeti.Analysis.InnerProductSpace.Frame.Function
public import TauCeti.Analysis.InnerProductSpace.Frame.Map
public import TauCeti.Analysis.InnerProductSpace.Frame.Multiplicity
public import TauCeti.Analysis.InnerProductSpace.Frame.RankBound
public import TauCeti.Analysis.InnerProductSpace.Frame.Restriction

import PaperLib.Analysis.Matrix.UnitarySVD
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Quasimatrix Conditioning, Non-Symmetric Galerkin Systems, and Perturbed-Identity Bounds

This module develops finite-dimensional quasimatrix synthesis on `EuclideanSpace ℝ I` via
`TauCeti.synthesisMap`, operator-norm inheritance for rectangular Petrov–Galerkin matrices, the
spectral-to-Euclidean condition number bridge for symmetric positive definite matrices, the
quasimatrix QR conditioning equivalence `κ₂(G_q) = κ₂(R)²`, conditioning bounds for non-symmetric
Galerkin systems on real inner product spaces, perturbed-identity (`I + K`) conditioning
corollaries, and concrete `EuclideanSpace ℝ (Fin 2)` witnesses, all proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `LinearMap.innerBilin`: inner-product bilinearization `(u, v) ↦ ⟪L u, v⟫_ℝ` of an
  endomorphism `L : X →ₗ[ℝ] X`.
* `Matrix.petrovGalerkinMatrix`: rectangular Petrov–Galerkin discretization matrix
  `(B_{L, ψ, φ})_{jk} = ⟪ψ j, L (φ k)⟫_ℝ`.

## Main results

* `Matrix.norm_synthesisMap_sq_eq_dotProduct_gramMass`: quadratic-form Gram identity for
  `TauCeti.synthesisMap`.
* `Matrix.dotProduct_mulVec_petrovGalerkinMatrix`,
  `Matrix.petrovGalerkinMatrix_eq_galerkinStiffness`, `Matrix.l2_opNorm_petrovGalerkinMatrix_le`:
  Petrov–Galerkin pairing, Galerkin bridge, and operator-norm inheritance.
* `Matrix.PosDef.l2_opNorm_eq_maxEigenvalue`,
  `Matrix.PosDef.l2_opNorm_inv_eq_inv_isSymm_minEigenvalue`,
  `Matrix.PosDef.l2CondNumber_gramMass_eq_spectralCond` (with
  `Matrix.PosDef.spectralCond_eq_l2CondNumber` re-exported from `RuizScaling`): spectral/Euclidean
  condition equivalence.
* `Matrix.gramMass_quasimatrixSynthesis_qr_isUnit`,
  `Matrix.l2CondNumber_gramMass_of_eq_transpose_mul_self`,
  `Matrix.spectralCond_gramMass_of_eq_transpose_mul_self`: QR conditioning law `κ₂(Rᵀ R) = κ₂(R)²`.
* `Matrix.isUnit_galerkinStiffness_of_abs_le`, `Matrix.l2_opNorm_galerkinStiffness_le`,
  `Matrix.l2_opNorm_inv_galerkinStiffness_le`, `Matrix.l2CondNumber_galerkinStiffness_le`,
  `Matrix.l2CondNumber_galerkinStiffness_le_mul_sq`: non-symmetric Galerkin conditioning bounds.
* `Matrix.isUnit_galerkinStiffness_id_add`, `Matrix.l2CondNumber_galerkinStiffness_id_add_le`,
  `Matrix.l2CondNumber_galerkinStiffness_id_add_le_mul_sq`,
  `Matrix.isUnit_petrovGalerkinMatrix_id_add`, `Matrix.l2CondNumber_petrovGalerkinMatrix_id_add_le`,
  `Matrix.l2CondNumber_petrovGalerkinMatrix_id_add_le_mul_sq`: perturbed-identity (`I + K`) bounds.
* `Matrix.exists_quasimatrix_nonSymm_conditioning_witness`,
  `Matrix.exists_quasimatrix_perturbedId_sharpness_witness`,
  `Matrix.exists_quasimatrix_gram_sharpness_witness`,
  `Matrix.exists_quasimatrix_perturbedId_singular_witness`: concrete `Fin 2` witnesses.

## References

* L. N. Trefethen and D. Bau III (1997), *Numerical Linear Algebra*, SIAM,
  doi:10.1137/1.9780898719574, ISBN 978-0-89871-361-9.
* G. H. Golub and C. F. Van Loan (2013), *Matrix Computations*, 4th ed.,
  Johns Hopkins University Press, doi:10.56021/9781421407944, ISBN 978-1-4214-0794-4.
* Stephan Mohr, Yuji Nakatsukasa, Carolina Urzúa-Torres, *Full operator preconditioning and the
  accuracy of solving linear systems*, arXiv:2105.07963 (2021) (source licensed under CC BY
  4.0).
-/

public section

open scoped RealInnerProductSpace

/-! ### Inner-Product Bilinearization -/

namespace LinearMap

section QuasimatrixGram

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The real bilinear form `(u, v) ↦ ⟪L u, v⟫_ℝ` associated with a linear endomorphism
`L : X →ₗ[ℝ] X` on a real inner product space `X`. -/
@[expose] noncomputable def innerBilin (L : X →ₗ[ℝ] X) : X →ₗ[ℝ] X →ₗ[ℝ] ℝ :=
  (innerₗ X).comp L

/-- Definitional expansion of `LinearMap.innerBilin`. -/
theorem innerBilin_def (L : X →ₗ[ℝ] X) : L.innerBilin = (innerₗ X).comp L :=
  rfl

/-- Evaluation formula `L.innerBilin u v = ⟪L u, v⟫_ℝ` for `LinearMap.innerBilin`. -/
@[simp, grind =]
theorem innerBilin_apply (L : X →ₗ[ℝ] X) (u v : X) : L.innerBilin u v = ⟪L u, v⟫ :=
  rfl

end QuasimatrixGram

end LinearMap

/-! ### Rectangular Petrov–Galerkin Matrix and Operator-Norm Inheritance -/

namespace Matrix

section QuasimatrixSynthesisBridge

private lemma real_norm_sq_eq_dotProduct {I : Type*} [Fintype I] (x : EuclideanSpace ℝ I) :
    ‖x‖ ^ 2 = dotProduct x.ofLp x.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private lemma synthesisMap_mem_span {I X : Type*} [Fintype I] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (Φ : I → X) (v : EuclideanSpace ℝ I) :
    TauCeti.synthesisMap ℝ Φ v ∈ Submodule.span ℝ (Set.range Φ) := by
  rw [← TauCeti.range_synthesisMap Φ]
  exact LinearMap.mem_range_self _ v

/-- Quadratic-form Gram identity for `TauCeti.synthesisMap`:
`‖TauCeti.synthesisMap ℝ Φ v‖ ^ 2 = v.ofLp ⬝ᵥ (Matrix.gramMass LinearMap.id Φ *ᵥ v.ofLp)`. -/
theorem norm_synthesisMap_sq_eq_dotProduct_gramMass {I X : Type*} [Fintype I]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (Φ : I → X) (v : EuclideanSpace ℝ I) :
    ‖TauCeti.synthesisMap ℝ Φ v‖ ^ 2 =
      dotProduct v.ofLp (Matrix.mulVec (Matrix.gramMass LinearMap.id Φ) v.ofLp) := by
  rw [TauCeti.synthesisMap_apply, Matrix.dotProduct_mulVec_gramMass_self, LinearMap.id_apply]

end QuasimatrixSynthesisBridge

section PetrovGalerkin

variable {J K V W : Type*} [AddCommMonoid V] [Module ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The **rectangular Petrov–Galerkin matrix** associated with a linear operator `L : V →ₗ[ℝ] W`,
test family `ψ : J → W`, and trial family `φ : K → V`, with entries
`B_{jk} = ⟪ψ j, L (φ k)⟫_ℝ`. -/
@[expose] noncomputable def petrovGalerkinMatrix (L : V →ₗ[ℝ] W) (ψ : J → W) (φ : K → V) :
    Matrix J K ℝ :=
  Matrix.of fun j k ↦ ⟪ψ j, L (φ k)⟫

/-- Definitional expansion of `Matrix.petrovGalerkinMatrix`. -/
theorem petrovGalerkinMatrix_def (L : V →ₗ[ℝ] W) (ψ : J → W) (φ : K → V) :
    petrovGalerkinMatrix L ψ φ = Matrix.of fun j k ↦ ⟪ψ j, L (φ k)⟫ :=
  rfl

/-- Entry formula `(B_{L, ψ, φ})_{jk} = ⟪ψ j, L (φ k)⟫_ℝ` for `Matrix.petrovGalerkinMatrix`. -/
@[simp, grind =]
theorem petrovGalerkinMatrix_apply (L : V →ₗ[ℝ] W) (ψ : J → W) (φ : K → V) (j : J) (k : K) :
    petrovGalerkinMatrix L ψ φ j k = ⟪ψ j, L (φ k)⟫ :=
  rfl

/-- Row action of `Matrix.petrovGalerkinMatrix`: row `j` of `petrovGalerkinMatrix L ψ φ *ᵥ v`
evaluates `⟪ψ j, L (∑ k, v k • φ k)⟫_ℝ`. -/
theorem mulVec_petrovGalerkinMatrix_apply [Fintype K] (L : V →ₗ[ℝ] W) (ψ : J → W) (φ : K → V)
    (v : K → ℝ) (j : J) :
    (petrovGalerkinMatrix L ψ φ *ᵥ v) j = ⟪ψ j, L (∑ k, v k • φ k)⟫ := by
  simp only [mulVec, dotProduct, petrovGalerkinMatrix_apply, map_sum, map_smul, inner_sum,
    real_inner_smul_right, mul_comm]

/-- Bilinear pairing identity for `Matrix.petrovGalerkinMatrix`:
`w ⬝ᵥ (petrovGalerkinMatrix L ψ φ *ᵥ v) = ⟪∑ j, w j • ψ j, L (∑ k, v k • φ k)⟫_ℝ`. -/
theorem dotProduct_mulVec_petrovGalerkinMatrix [Fintype J] [Fintype K] (L : V →ₗ[ℝ] W)
    (ψ : J → W) (φ : K → V) (w : J → ℝ) (v : K → ℝ) :
    dotProduct w (petrovGalerkinMatrix L ψ φ *ᵥ v) =
      ⟪∑ j, w j • ψ j, L (∑ k, v k • φ k)⟫ := by
  simp only [dotProduct, mulVec_petrovGalerkinMatrix_apply, sum_inner, real_inner_smul_left]

end PetrovGalerkin

section PetrovGalerkinBridges

variable {I W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Bridge between `Matrix.petrovGalerkinMatrix` and `Matrix.galerkinStiffness`: when `V = W`,
`ψ = φ = Φ`, and `a u v = ⟪v, L u⟫_ℝ`, the two matrices coincide entrywise. -/
theorem petrovGalerkinMatrix_eq_galerkinStiffness (L : W →ₗ[ℝ] W) {a : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (ha : ∀ u v, a u v = ⟪v, L u⟫) (Φ : I → W) :
    petrovGalerkinMatrix L Φ Φ = galerkinStiffness a Φ := by
  ext i j
  simp [petrovGalerkinMatrix_apply, galerkinStiffness_apply, ha]

/-- When `V = W` and `ψ = φ = Φ`, `Matrix.petrovGalerkinMatrix L Φ Φ` coincides with
`Matrix.galerkinStiffness L.innerBilin Φ`. -/
theorem petrovGalerkinMatrix_eq_galerkinStiffness_innerBilin (L : W →ₗ[ℝ] W) (Φ : I → W) :
    petrovGalerkinMatrix L Φ Φ = galerkinStiffness L.innerBilin Φ :=
  petrovGalerkinMatrix_eq_galerkinStiffness L (fun u v ↦ real_inner_comm v (L u)) Φ

/-- When `ψ = φ = Φ` and `L = LinearMap.id`, `Matrix.petrovGalerkinMatrix LinearMap.id Φ Φ`
coincides with `Matrix.gramMass LinearMap.id Φ`. -/
theorem petrovGalerkinMatrix_id_eq_gramMass_id (Φ : I → W) :
    petrovGalerkinMatrix LinearMap.id Φ Φ = gramMass LinearMap.id Φ := by
  ext i j
  simp [petrovGalerkinMatrix_apply, gramMass_apply, real_inner_comm]

end PetrovGalerkinBridges

section PetrovGalerkinNorm

open scoped Matrix.Norms.L2Operator

/-- **Operator-norm inheritance for rectangular Petrov–Galerkin matrices**: if `‖L v‖ ≤ C_L * ‖v‖`
on `Submodule.span ℝ (Set.range φ)` and the test/trial synthesis maps satisfy
`‖TauCeti.synthesisMap ℝ ψ w‖ ≤ Γ_ψ * ‖w‖` and `‖TauCeti.synthesisMap ℝ φ v‖ ≤ Γ_φ * ‖v‖` with
`0 ≤ C_L, Γ_ψ, Γ_φ`, then `‖petrovGalerkinMatrix L ψ φ‖ ≤ C_L * Γ_ψ * Γ_φ`. -/
theorem l2_opNorm_petrovGalerkinMatrix_le {J K V W : Type*} [Fintype J] [Fintype K]
    [DecidableEq K] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (L : V →ₗ[ℝ] W) (ψ : J → W) (φ : K → V) {C_L Γ_ψ Γ_φ : ℝ}
    (hCL_nonneg : 0 ≤ C_L) (hψ_nonneg : 0 ≤ Γ_ψ) (hφ_nonneg : 0 ≤ Γ_φ)
    (hL : ∀ v ∈ Submodule.span ℝ (Set.range φ), ‖L v‖ ≤ C_L * ‖v‖)
    (hψ : ∀ w : EuclideanSpace ℝ J, ‖TauCeti.synthesisMap ℝ ψ w‖ ≤ Γ_ψ * ‖w‖)
    (hφ : ∀ v : EuclideanSpace ℝ K, ‖TauCeti.synthesisMap ℝ φ v‖ ≤ Γ_φ * ‖v‖) :
    ‖petrovGalerkinMatrix L ψ φ‖ ≤ C_L * Γ_ψ * Γ_φ := by
  let B := petrovGalerkinMatrix L ψ φ
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let y : EuclideanSpace ℝ J := Matrix.toEuclideanLin B v
  change ‖y‖ ≤ C_L * Γ_ψ * Γ_φ * ‖v‖
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · rw [← hy0]
    positivity
  have hy_sq : ‖y‖ * ‖y‖ ≤ (C_L * Γ_ψ * Γ_φ * ‖v‖) * ‖y‖ := by
    calc ‖y‖ * ‖y‖
        = ‖y‖ ^ 2 := (sq ‖y‖).symm
      _ = dotProduct y.ofLp y.ofLp := real_norm_sq_eq_dotProduct y
      _ = dotProduct y.ofLp (B *ᵥ v.ofLp) := rfl
      _ = ⟪TauCeti.synthesisMap ℝ ψ y, L (TauCeti.synthesisMap ℝ φ v)⟫ := by
          rw [dotProduct_mulVec_petrovGalerkinMatrix, TauCeti.synthesisMap_apply,
            TauCeti.synthesisMap_apply]
      _ ≤ ‖TauCeti.synthesisMap ℝ ψ y‖ * ‖L (TauCeti.synthesisMap ℝ φ v)‖ := real_inner_le_norm _ _
      _ ≤ (Γ_ψ * ‖y‖) * (C_L * ‖TauCeti.synthesisMap ℝ φ v‖) :=
          mul_le_mul (hψ y) (hL _ (synthesisMap_mem_span φ v))
            (norm_nonneg _) (by positivity)
      _ ≤ (Γ_ψ * ‖y‖) * (C_L * (Γ_φ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφ v) hCL_nonneg) (by positivity)
      _ = (C_L * Γ_ψ * Γ_φ * ‖v‖) * ‖y‖ := by ring
  exact le_of_mul_le_mul_right hy_sq hy_pos

end PetrovGalerkinNorm

/-! ### Spectral vs `l2CondNumber` Bridge and Quasimatrix QR Equivalence -/

section SpectralL2Bridge

open scoped Matrix.Norms.L2Operator

private lemma inv_toEuclideanLin_eq_self {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ I) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A⁻¹ *ᵥ (A *ᵥ v.ofLp) = v.ofLp
  rw [mulVec_mulVec, nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

private lemma toEuclideanLin_inv_eq_self {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : IsUnit A) (v : EuclideanSpace ℝ I) :
    A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
  apply WithLp.ofLp_injective 2
  change A *ᵥ (A⁻¹ *ᵥ v.ofLp) = v.ofLp
  rw [mulVec_mulVec, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

/-- For a real symmetric positive definite matrix `A` on a nonempty finite index type, the Euclidean
operator norm `‖A‖` equals `λ_max(A)`. -/
theorem PosDef.l2_opNorm_eq_maxEigenvalue {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) :
    ‖A‖ = hA.isHermitian.isSymm.maxEigenvalue := by
  rw [hA.isHermitian.l2_opNorm_eq_norm_eigenvalues, IsSymm.maxEigenvalue_def]
  have hnonneg : 0 ≤ sSup (Set.range hA.isHermitian.eigenvalues) := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact le_trans (hA.eigenvalues_pos i₀).le (le_csSup (Set.finite_range _).bddAbove ⟨i₀, rfl⟩)
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦ ?_
    rw [Real.norm_of_nonneg (hA.eigenvalues_pos i).le]
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  · obtain ⟨i, hi⟩ :=
      (Set.range_nonempty hA.isHermitian.eigenvalues).csSup_mem (Set.finite_range _)
    calc sSup (Set.range hA.isHermitian.eigenvalues)
        = hA.isHermitian.eigenvalues i := hi.symm
      _ ≤ ‖hA.isHermitian.eigenvalues i‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self _
      _ ≤ ‖hA.isHermitian.eigenvalues‖ := norm_le_pi_norm _ i

/-- For a real symmetric positive definite matrix `A` on a nonempty finite index type, the Euclidean
operator norm `‖A⁻¹‖` equals `(IsSymm.minEigenvalue)⁻¹`. -/
theorem PosDef.l2_opNorm_inv_eq_inv_isSymm_minEigenvalue {I : Type*} [Fintype I] [Nonempty I]
    [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    ‖A⁻¹‖ = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ := by
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hunit : IsUnit A := hA.isUnit
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hmin_pos.le) fun y ↦ ?_
    let x : EuclideanSpace ℝ I := A⁻¹.toEuclideanLin y
    change ‖x‖ ≤ (hA.isHermitian.isSymm.minEigenvalue)⁻¹ * ‖y‖
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
    · rw [← hx0]
      positivity
    have hAx : A.toEuclideanLin x = y := toEuclideanLin_inv_eq_self hunit y
    have hmul : (hA.isHermitian.isSymm.minEigenvalue * ‖x‖) * ‖x‖ ≤ ‖y‖ * ‖x‖ := by
      calc (hA.isHermitian.isSymm.minEigenvalue * ‖x‖) * ‖x‖
          = hA.isHermitian.isSymm.minEigenvalue * ‖x‖ ^ 2 := by ring
        _ = hA.isHermitian.isSymm.minEigenvalue * dotProduct x.ofLp x.ofLp := by
            rw [real_norm_sq_eq_dotProduct]
        _ ≤ dotProduct x.ofLp (A *ᵥ x.ofLp) :=
            hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x.ofLp
        _ = ⟪x, A.toEuclideanLin x⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
            rfl
        _ = ⟪x, y⟫ := by rw [hAx]
        _ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        _ = ‖y‖ * ‖x‖ := mul_comm _ _
    have hle := le_of_mul_le_mul_right hmul hx_pos
    exact (le_inv_mul_iff₀ hmin_pos).mpr (by linarith)
  · obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    let x : EuclideanSpace ℝ I := WithLp.toLp 2 v
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simpa [dotProduct, sq, x] using hv1
      nlinarith [norm_nonneg x]
    have hAx : A.toEuclideanLin x = hA.isHermitian.isSymm.minEigenvalue • x := by
      apply WithLp.ofLp_injective 2
      simpa [toLpLin_apply, x] using heig
    have hAinv_x : A⁻¹.toEuclideanLin x = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ • x := by
      have h1 : A⁻¹.toEuclideanLin (hA.isHermitian.isSymm.minEigenvalue • x) = x := by
        rw [← hAx]
        exact inv_toEuclideanLin_eq_self hunit x
      rw [map_smul] at h1
      calc A⁻¹.toEuclideanLin x
          = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ •
              (hA.isHermitian.isSymm.minEigenvalue • A⁻¹.toEuclideanLin x) := by
            rw [smul_smul, inv_mul_cancel₀ hmin_pos.ne', one_smul]
        _ = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ • x := by rw [h1]
    have hbound := A⁻¹.l2_opNorm_mulVec x
    have hact : WithLp.toLp 2 (A⁻¹ *ᵥ x.ofLp) = A⁻¹.toEuclideanLin x := rfl
    rw [hact, hAinv_x, WithLp.toLp_ofLp, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hmin_pos.le), hx_norm, mul_one, mul_one] at hbound
    exact hbound

/-- For a linearly independent family `Φ` and a map `ι` injective on `span(Φ)`, the Euclidean
condition number `(gramMass ι Φ).l2CondNumber` coincides with `spectralCond`. -/
theorem PosDef.l2CondNumber_gramMass_eq_spectralCond {I V H : Type*} [Fintype I]
    [DecidableEq I] [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ι : V →ₗ[ℝ] H} {Φ : I → V} (hli : LinearIndependent ℝ Φ)
    (hinj : Function.Injective (ι.domRestrict (Submodule.span ℝ (Set.range Φ)))) :
    (gramMass ι Φ).l2CondNumber = (posDef_gramMass hli hinj).spectralCond :=
  (posDef_gramMass hli hinj).spectralCond_eq_l2CondNumber.symm

end SpectralL2Bridge

/-! ### Gram Mass Positivity and QR Factor Equivalence -/

section GramQR

open scoped Matrix.Norms.L2Operator

variable {I X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Positive definiteness of `Matrix.gramMass LinearMap.id q` for any linearly independent family
`q : I → X` on a finite index type `I`. -/
theorem posDef_gramMass_id [Finite I] {q : I → X} (hli : LinearIndependent ℝ q) :
    (gramMass LinearMap.id q).PosDef :=
  posDef_gramMass hli fun x y hxy ↦ Subtype.ext (by simpa using hxy)

/-- Equivalence between positive definiteness of `Matrix.gramMass LinearMap.id q` and linear
independence of `q`. -/
theorem posDef_gramMass_id_iff_linearIndependent [Finite I] (q : I → X) :
    (gramMass LinearMap.id q).PosDef ↔ LinearIndependent ℝ q := by
  refine ⟨fun hG ↦ ?_, posDef_gramMass_id⟩
  have := Fintype.ofFinite I
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hc_ne
  push Not at hc_ne
  obtain ⟨i₀, hi₀⟩ := hc_ne
  have hc_fun : c ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 i₀)
  have hpos := hG.dotProduct_mulVec_pos hc_fun
  rw [star_trivial, dotProduct_mulVec_gramMass_self, LinearMap.id_apply, hc, norm_zero] at hpos
  norm_num at hpos

/-- If `q̃ : I → X` is an orthonormal family and `q j = ∑ i, R i j • q̃ i` for all `j`, then the
Gram mass matrix satisfies `gramMass LinearMap.id q = Rᵀ * R`. -/
theorem gramMass_eq_transpose_mul_self_of_orthonormal [Fintype I] {q q_tilde : I → X}
    (hq_ortho : Orthonormal ℝ q_tilde) (R : Matrix I I ℝ)
    (hq_eq : ∀ j, q j = ∑ i, R i j • q_tilde i) :
    gramMass LinearMap.id q = Rᵀ * R := by
  classical
  ext i j
  simp only [gramMass_apply, LinearMap.id_apply, hq_eq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp hq_ortho, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, transpose_apply]

/-- If `q : I → X` is linearly independent and `gramMass LinearMap.id q = Rᵀ * R`, then `R` is
nonsingular (`IsUnit R`). -/
theorem gramMass_quasimatrixSynthesis_qr_isUnit [Fintype I] [DecidableEq I] {q : I → X}
    (hli : LinearIndependent ℝ q) {R : Matrix I I ℝ}
    (hG : gramMass LinearMap.id q = Rᵀ * R) :
    IsUnit R := by
  have hdet_ne : (gramMass LinearMap.id q).det ≠ 0 := (posDef_gramMass_id hli).det_pos.ne'
  rw [hG, det_mul, det_transpose, mul_self_ne_zero] at hdet_ne
  exact R.isUnit_iff_isUnit_det.mpr hdet_ne.isUnit

/-- If `gramMass LinearMap.id q = Rᵀ * R`, then
`(gramMass LinearMap.id q).l2CondNumber = R.l2CondNumber ^ 2`. -/
theorem l2CondNumber_gramMass_of_eq_transpose_mul_self [Fintype I] [DecidableEq I] {q : I → X}
    {R : Matrix I I ℝ} (hG : gramMass LinearMap.id q = Rᵀ * R) :
    (gramMass LinearMap.id q).l2CondNumber = R.l2CondNumber ^ 2 := by
  rw [hG, l2CondNumber_transpose_mul_self]

/-- **Quasimatrix QR conditioning equivalence**: if `q : I → X` is linearly independent on a finite
index type and `gramMass LinearMap.id q = Rᵀ * R`, then
`(posDef_gramMass_id hli).spectralCond = R.l2CondNumber ^ 2`. -/
theorem spectralCond_gramMass_of_eq_transpose_mul_self [Fintype I] [DecidableEq I]
    {q : I → X} (hli : LinearIndependent ℝ q) {R : Matrix I I ℝ}
    (hG : gramMass LinearMap.id q = Rᵀ * R) :
    (posDef_gramMass_id hli).spectralCond = R.l2CondNumber ^ 2 := by
  rw [(posDef_gramMass_id hli).spectralCond_eq_l2CondNumber,
    l2CondNumber_gramMass_of_eq_transpose_mul_self hG]

end GramQR

/-! ### Non-Symmetric Galerkin / Quasimatrix Conditioning Theorem -/

section NonSymmetricConditioning

open scoped Matrix.Norms.L2Operator

/-- **Nonsingularity under numerical-range coercivity**: if `q : I → X` is linearly independent on
a finite index type and `b` satisfies `β * ‖u‖ ^ 2 ≤ |b u u|` on `Submodule.span ℝ (Set.range q)`
with `0 < β`, then `Matrix.galerkinStiffness b q` is invertible (`IsUnit`). -/
theorem isUnit_galerkinStiffness_of_abs_le {I X : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : I → X} (hli : LinearIndependent ℝ q)
    {b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {β : ℝ} (hβ : 0 < β)
    (hcoer : ∀ u ∈ Submodule.span ℝ (Set.range q), β * ‖u‖ ^ 2 ≤ |b u u|) :
    IsUnit (galerkinStiffness b q) := by
  refine mulVec_injective_iff_isUnit.mp fun c d hcd ↦ ?_
  by_contra hne
  let e : I → ℝ := c - d
  have he_ne : e ≠ 0 := sub_ne_zero.mpr hne
  have he_mul : galerkinStiffness b q *ᵥ e = 0 := by
    simp [e, mulVec_sub, hcd]
  have hsum_ne : ∑ i, e i • q i ≠ 0 := fun h0 ↦
    he_ne (funext fun i ↦ Fintype.linearIndependent_iff.mp hli e h0 i)
  have hpos : 0 < β * ‖∑ i, e i • q i‖ ^ 2 :=
    mul_pos hβ (sq_pos_of_pos (norm_pos_iff.mpr hsum_ne))
  have hmem : ∑ i, e i • q i ∈ Submodule.span ℝ (Set.range q) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hzero : |b (∑ i, e i • q i) (∑ i, e i • q i)| = 0 := by
    rw [← dotProduct_mulVec_galerkinStiffness, he_mul, dotProduct_zero, abs_zero]
  linarith [hcoer _ hmem]

section ConditioningBounds

private lemma norm_synthesisMap_le_sqrt_maxEigenvalue {I X : Type*} [Fintype I]
    [Nonempty I] [NormedAddCommGroup X] [InnerProductSpace ℝ X] {q : I → X}
    (hG : (gramMass LinearMap.id q).PosDef) (z : EuclideanSpace ℝ I) :
    ‖TauCeti.synthesisMap ℝ q z‖ ≤
      Real.sqrt hG.isHermitian.isSymm.maxEigenvalue * ‖z‖ := by
  classical
  have hmax_nonneg : 0 ≤ hG.isHermitian.isSymm.maxEigenvalue := hG.maxEigenvalue_pos.le
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt hmax_nonneg, Matrix.norm_synthesisMap_sq_eq_dotProduct_gramMass]
  calc dotProduct z.ofLp (gramMass LinearMap.id q *ᵥ z.ofLp)
      ≤ hG.isHermitian.isSymm.maxEigenvalue * dotProduct z.ofLp z.ofLp :=
        hG.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul z.ofLp
    _ = hG.isHermitian.isSymm.maxEigenvalue * ‖z‖ ^ 2 := by
        rw [real_norm_sq_eq_dotProduct]

private lemma M_nonneg_of_posDef_gramMass {I X : Type*} [Nonempty I] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {q : I → X} (hG : (gramMass LinearMap.id q).PosDef)
    {b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {M : ℝ}
    (hM : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |b u v| ≤ M * ‖u‖ * ‖v‖) :
    0 ≤ M := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hdiag : 0 < ⟪q i₀, q i₀⟫ := by
    simpa [gramMass_apply] using hG.diag_pos (i := i₀)
  have hq_pos : 0 < ‖q i₀‖ := by
    rw [real_inner_self_eq_norm_sq] at hdiag
    nlinarith [norm_nonneg (q i₀)]
  have hmem : q i₀ ∈ Submodule.span ℝ (Set.range q) := Submodule.subset_span ⟨i₀, rfl⟩
  have h0 := le_trans (abs_nonneg (b (q i₀) (q i₀))) (hM (q i₀) hmem (q i₀) hmem)
  rw [mul_assoc] at h0
  exact nonneg_of_mul_nonneg_left h0 (mul_pos hq_pos hq_pos)

variable {I X : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- **Operator-norm upper bound for Galerkin stiffness matrices**: if `G = gramMass LinearMap.id q`
is positive definite and `|b u v| ≤ M * ‖u‖ * ‖v‖` on `Submodule.span ℝ (Set.range q)`, then
`‖galerkinStiffness b q‖ ≤ M * λ_max(G)`. -/
theorem l2_opNorm_galerkinStiffness_le {q : I → X} (hG : (gramMass LinearMap.id q).PosDef)
    {b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {M : ℝ}
    (hM : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |b u v| ≤ M * ‖u‖ * ‖v‖) :
    ‖galerkinStiffness b q‖ ≤ M * hG.isHermitian.isSymm.maxEigenvalue := by
  let B := galerkinStiffness b q
  have hM_nonneg : 0 ≤ M := M_nonneg_of_posDef_gramMass hG hM
  have hmax_nonneg : 0 ≤ hG.isHermitian.isSymm.maxEigenvalue := hG.maxEigenvalue_pos.le
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nonneg hmax_nonneg) fun v ↦ ?_
  let y : EuclideanSpace ℝ I := Matrix.toEuclideanLin B v
  change ‖y‖ ≤ M * hG.isHermitian.isSymm.maxEigenvalue * ‖v‖
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · rw [← hy0]
    positivity
  have hbv : dotProduct y.ofLp (B *ᵥ v.ofLp) =
      b (TauCeti.synthesisMap ℝ q v) (TauCeti.synthesisMap ℝ q y) := by
    rw [dotProduct_mulVec_galerkinStiffness, TauCeti.synthesisMap_apply, TauCeti.synthesisMap_apply]
  have hy_sq : ‖y‖ * ‖y‖ ≤ (M * hG.isHermitian.isSymm.maxEigenvalue * ‖v‖) * ‖y‖ := by
    calc ‖y‖ * ‖y‖
        = ‖y‖ ^ 2 := (sq ‖y‖).symm
      _ = dotProduct y.ofLp (B *ᵥ v.ofLp) := real_norm_sq_eq_dotProduct y
      _ ≤ |b (TauCeti.synthesisMap ℝ q v) (TauCeti.synthesisMap ℝ q y)| := by
          rw [hbv]
          exact le_abs_self _
      _ ≤ M * ‖TauCeti.synthesisMap ℝ q v‖ * ‖TauCeti.synthesisMap ℝ q y‖ :=
          hM _ (synthesisMap_mem_span q v) _ (synthesisMap_mem_span q y)
      _ ≤ M * (Real.sqrt hG.isHermitian.isSymm.maxEigenvalue * ‖v‖) *
            (Real.sqrt hG.isHermitian.isSymm.maxEigenvalue * ‖y‖) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (norm_synthesisMap_le_sqrt_maxEigenvalue hG v) hM_nonneg)
            (norm_synthesisMap_le_sqrt_maxEigenvalue hG y) (norm_nonneg _) (by positivity)
      _ = (M * (Real.sqrt hG.isHermitian.isSymm.maxEigenvalue) ^ 2 * ‖v‖) * ‖y‖ := by ring
      _ = (M * hG.isHermitian.isSymm.maxEigenvalue * ‖v‖) * ‖y‖ := by
          rw [Real.sq_sqrt hmax_nonneg]
  exact le_of_mul_le_mul_right hy_sq hy_pos

/-- **Inverse operator-norm upper bound for non-symmetric Galerkin stiffness matrices**: if
`G = gramMass LinearMap.id q` is positive definite and `β * ‖u‖ ^ 2 ≤ |b u u|` on
`Submodule.span ℝ (Set.range q)` with `0 < β`, then
`‖(galerkinStiffness b q)⁻¹‖ ≤ (β * λ_min(G))⁻¹`. -/
theorem l2_opNorm_inv_galerkinStiffness_le {q : I → X} (hG : (gramMass LinearMap.id q).PosDef)
    {b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {β : ℝ} (hβ : 0 < β)
    (hcoer : ∀ u ∈ Submodule.span ℝ (Set.range q), β * ‖u‖ ^ 2 ≤ |b u u|) :
    ‖(galerkinStiffness b q)⁻¹‖ ≤ (β * hG.isHermitian.isSymm.minEigenvalue)⁻¹ := by
  let B := galerkinStiffness b q
  have hli : LinearIndependent ℝ q := (posDef_gramMass_id_iff_linearIndependent q).mp hG
  have hunit : IsUnit B := isUnit_galerkinStiffness_of_abs_le hli hβ hcoer
  have hmin_pos : 0 < hG.isHermitian.isSymm.minEigenvalue := hG.isSymm_minEigenvalue_pos
  have hden_pos : 0 < β * hG.isHermitian.isSymm.minEigenvalue := mul_pos hβ hmin_pos
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hden_pos.le) fun y ↦ ?_
  let x : EuclideanSpace ℝ I := B⁻¹.toEuclideanLin y
  change ‖x‖ ≤ (β * hG.isHermitian.isSymm.minEigenvalue)⁻¹ * ‖y‖
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · rw [← hx0]
    positivity
  have hBx : B.toEuclideanLin x = y := toEuclideanLin_inv_eq_self hunit y
  have hmul : (β * hG.isHermitian.isSymm.minEigenvalue * ‖x‖) * ‖x‖ ≤ ‖y‖ * ‖x‖ := by
    calc (β * hG.isHermitian.isSymm.minEigenvalue * ‖x‖) * ‖x‖
        = β * (hG.isHermitian.isSymm.minEigenvalue * ‖x‖ ^ 2) := by ring
      _ = β * (hG.isHermitian.isSymm.minEigenvalue * dotProduct x.ofLp x.ofLp) := by
          rw [real_norm_sq_eq_dotProduct]
      _ ≤ β * dotProduct x.ofLp (gramMass LinearMap.id q *ᵥ x.ofLp) :=
          mul_le_mul_of_nonneg_left
            (hG.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le x.ofLp) hβ.le
      _ = β * ‖TauCeti.synthesisMap ℝ q x‖ ^ 2 := by
          rw [Matrix.norm_synthesisMap_sq_eq_dotProduct_gramMass]
      _ ≤ |b (TauCeti.synthesisMap ℝ q x) (TauCeti.synthesisMap ℝ q x)| :=
          hcoer _ (synthesisMap_mem_span q x)
      _ = |dotProduct x.ofLp (B *ᵥ x.ofLp)| := by
          rw [dotProduct_mulVec_galerkinStiffness, TauCeti.synthesisMap_apply]
      _ = |⟪x, B.toEuclideanLin x⟫| := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
          rfl
      _ = |⟪x, y⟫| := by rw [hBx]
      _ ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      _ = ‖y‖ * ‖x‖ := mul_comm _ _
  exact (le_inv_mul_iff₀ hden_pos).mpr (by linarith [le_of_mul_le_mul_right hmul hx_pos])

/-- **Non-symmetric Galerkin / quasimatrix conditioning theorem**: if `G = gramMass LinearMap.id q`
is positive definite, `|b u v| ≤ M * ‖u‖ * ‖v‖`, and `β * ‖u‖ ^ 2 ≤ |b u u|` on
`Submodule.span ℝ (Set.range q)` with `0 < β`, then
`(galerkinStiffness b q).l2CondNumber ≤ (M / β) * hG.spectralCond`. -/
theorem l2CondNumber_galerkinStiffness_le {q : I → X} (hG : (gramMass LinearMap.id q).PosDef)
    {b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {M β : ℝ} (hβ : 0 < β)
    (hM : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |b u v| ≤ M * ‖u‖ * ‖v‖)
    (hcoer : ∀ u ∈ Submodule.span ℝ (Set.range q), β * ‖u‖ ^ 2 ≤ |b u u|) :
    (galerkinStiffness b q).l2CondNumber ≤ (M / β) * hG.spectralCond := by
  have h1 := l2_opNorm_galerkinStiffness_le hG hM
  have h2 := l2_opNorm_inv_galerkinStiffness_le hG hβ hcoer
  have hprod := mul_le_mul h1 h2 (norm_nonneg _)
    (mul_nonneg (M_nonneg_of_posDef_gramMass hG hM) hG.maxEigenvalue_pos.le)
  rw [l2CondNumber_def, PosDef.spectralCond_def]
  calc ‖galerkinStiffness b q‖ * ‖(galerkinStiffness b q)⁻¹‖
      ≤ (M * hG.isHermitian.isSymm.maxEigenvalue) *
          (β * hG.isHermitian.isSymm.minEigenvalue)⁻¹ := hprod
    _ = (M / β) * (hG.isHermitian.isSymm.maxEigenvalue / hG.isHermitian.isSymm.minEigenvalue) := by
          rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]
          ring

/-- **QR variant of the non-symmetric Galerkin conditioning theorem**: when
`gramMass LinearMap.id q = Rᵀ * R` for linearly independent `q`,
`(galerkinStiffness b q).l2CondNumber ≤ (M / β) * R.l2CondNumber ^ 2`. -/
theorem l2CondNumber_galerkinStiffness_le_mul_sq {q : I → X} (hli : LinearIndependent ℝ q)
    {R : Matrix I I ℝ} (hG : gramMass LinearMap.id q = Rᵀ * R)
    {b : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {M β : ℝ} (hβ : 0 < β)
    (hM : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |b u v| ≤ M * ‖u‖ * ‖v‖)
    (hcoer : ∀ u ∈ Submodule.span ℝ (Set.range q), β * ‖u‖ ^ 2 ≤ |b u u|) :
    (galerkinStiffness b q).l2CondNumber ≤ (M / β) * R.l2CondNumber ^ 2 := by
  have hcond := l2CondNumber_galerkinStiffness_le (posDef_gramMass_id hli) hβ hM hcoer
  rwa [spectralCond_gramMass_of_eq_transpose_mul_self hli hG] at hcond

end ConditioningBounds

end NonSymmetricConditioning

/-! ### Perturbed-Identity Quasimatrix Conditioning Corollaries -/

section PerturbedIdentity

open scoped Matrix.Norms.L2Operator

private lemma innerBilin_id_add_bounded {I X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {q : I → X} {K : X →ₗ[ℝ] X} {M_K : ℝ}
    (hMK : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |⟪u, K v⟫| ≤ M_K * ‖u‖ * ‖v‖) :
    ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |(LinearMap.id + K).innerBilin u v| ≤ (1 + M_K) * ‖u‖ * ‖v‖ := by
  intro u hu v hv
  rw [LinearMap.innerBilin_apply, LinearMap.add_apply, LinearMap.id_apply, inner_add_left]
  calc |⟪u, v⟫ + ⟪K u, v⟫|
      ≤ |⟪u, v⟫| + |⟪K u, v⟫| := abs_add_le _ _
    _ = |⟪u, v⟫| + |⟪v, K u⟫| := by rw [real_inner_comm (K u) v]
    _ ≤ ‖u‖ * ‖v‖ + M_K * ‖v‖ * ‖u‖ := add_le_add (abs_real_inner_le_norm u v) (hMK v hv u hu)
    _ = (1 + M_K) * ‖u‖ * ‖v‖ := by ring

private lemma innerBilin_id_add_coercive {I X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {q : I → X} {K : X →ₗ[ℝ] X} {β_K : ℝ}
    (hcoerK : ∀ u ∈ Submodule.span ℝ (Set.range q), β_K * ‖u‖ ^ 2 ≤ ⟪u, K u⟫) :
    ∀ u ∈ Submodule.span ℝ (Set.range q),
      (1 + β_K) * ‖u‖ ^ 2 ≤ |(LinearMap.id + K).innerBilin u u| := by
  intro u hu
  rw [LinearMap.innerBilin_apply, LinearMap.add_apply, LinearMap.id_apply, inner_add_left,
    real_inner_self_eq_norm_sq, real_inner_comm]
  have hle : (1 + β_K) * ‖u‖ ^ 2 ≤ ‖u‖ ^ 2 + ⟪u, K u⟫ := by
    linarith [hcoerK u hu]
  exact hle.trans (le_abs_self _)

variable {I X : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Nonsingularity of the perturbed-identity matrix
`galerkinStiffness (LinearMap.id + K).innerBilin q` when `q` is linearly independent and
`β_K * ‖u‖ ^ 2 ≤ ⟪u, K u⟫` with `-1 < β_K` on `Submodule.span ℝ (Set.range q)`. -/
theorem isUnit_galerkinStiffness_id_add {q : I → X} (hli : LinearIndependent ℝ q)
    (K : X →ₗ[ℝ] X) {β_K : ℝ} (hβK : -1 < β_K)
    (hcoerK : ∀ u ∈ Submodule.span ℝ (Set.range q), β_K * ‖u‖ ^ 2 ≤ ⟪u, K u⟫) :
    IsUnit (galerkinStiffness (LinearMap.id + K).innerBilin q) :=
  isUnit_galerkinStiffness_of_abs_le hli (by linarith) (innerBilin_id_add_coercive hcoerK)

/-- Nonsingularity of `petrovGalerkinMatrix (LinearMap.id + K) q q` under the same
perturbed-identity hypotheses. -/
theorem isUnit_petrovGalerkinMatrix_id_add {q : I → X} (hli : LinearIndependent ℝ q)
    (K : X →ₗ[ℝ] X) {β_K : ℝ} (hβK : -1 < β_K)
    (hcoerK : ∀ u ∈ Submodule.span ℝ (Set.range q), β_K * ‖u‖ ^ 2 ≤ ⟪u, K u⟫) :
    IsUnit (petrovGalerkinMatrix (LinearMap.id + K) q q) := by
  rw [petrovGalerkinMatrix_eq_galerkinStiffness_innerBilin]
  exact isUnit_galerkinStiffness_id_add hli K hβK hcoerK

variable [Nonempty I]

/-- **Perturbed-identity quasimatrix conditioning corollary**: for `K : X →ₗ[ℝ] X` satisfying
`|⟪u, K v⟫| ≤ M_K * ‖u‖ * ‖v‖` and `β_K * ‖u‖ ^ 2 ≤ ⟪u, K u⟫` with `-1 < β_K` on
`Submodule.span ℝ (Set.range q)`, the condition number of
`galerkinStiffness (LinearMap.id + K).innerBilin q` is at most
`((1 + M_K) / (1 + β_K)) * hG.spectralCond`. -/
theorem l2CondNumber_galerkinStiffness_id_add_le {q : I → X}
    (hG : (gramMass LinearMap.id q).PosDef) (K : X →ₗ[ℝ] X) {M_K β_K : ℝ} (hβK : -1 < β_K)
    (hMK : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |⟪u, K v⟫| ≤ M_K * ‖u‖ * ‖v‖)
    (hcoerK : ∀ u ∈ Submodule.span ℝ (Set.range q), β_K * ‖u‖ ^ 2 ≤ ⟪u, K u⟫) :
    (galerkinStiffness (LinearMap.id + K).innerBilin q).l2CondNumber ≤
      ((1 + M_K) / (1 + β_K)) * hG.spectralCond :=
  l2CondNumber_galerkinStiffness_le hG (by linarith) (innerBilin_id_add_bounded hMK)
    (innerBilin_id_add_coercive hcoerK)

/-- **QR variant of the perturbed-identity conditioning corollary**: when
`gramMass LinearMap.id q = Rᵀ * R` for linearly independent `q`, the condition number of
`galerkinStiffness (LinearMap.id + K).innerBilin q` is at most
`((1 + M_K) / (1 + β_K)) * R.l2CondNumber ^ 2`. -/
theorem l2CondNumber_galerkinStiffness_id_add_le_mul_sq {q : I → X} (hli : LinearIndependent ℝ q)
    {R : Matrix I I ℝ} (hG : gramMass LinearMap.id q = Rᵀ * R) (K : X →ₗ[ℝ] X) {M_K β_K : ℝ}
    (hβK : -1 < β_K)
    (hMK : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |⟪u, K v⟫| ≤ M_K * ‖u‖ * ‖v‖)
    (hcoerK : ∀ u ∈ Submodule.span ℝ (Set.range q), β_K * ‖u‖ ^ 2 ≤ ⟪u, K u⟫) :
    (galerkinStiffness (LinearMap.id + K).innerBilin q).l2CondNumber ≤
      ((1 + M_K) / (1 + β_K)) * R.l2CondNumber ^ 2 :=
  l2CondNumber_galerkinStiffness_le_mul_sq hli hG (by linarith) (innerBilin_id_add_bounded hMK)
    (innerBilin_id_add_coercive hcoerK)

/-- Petrov–Galerkin matrix form of `Matrix.l2CondNumber_galerkinStiffness_id_add_le`. -/
theorem l2CondNumber_petrovGalerkinMatrix_id_add_le {q : I → X}
    (hG : (gramMass LinearMap.id q).PosDef) (K : X →ₗ[ℝ] X) {M_K β_K : ℝ} (hβK : -1 < β_K)
    (hMK : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |⟪u, K v⟫| ≤ M_K * ‖u‖ * ‖v‖)
    (hcoerK : ∀ u ∈ Submodule.span ℝ (Set.range q), β_K * ‖u‖ ^ 2 ≤ ⟪u, K u⟫) :
    (petrovGalerkinMatrix (LinearMap.id + K) q q).l2CondNumber ≤
      ((1 + M_K) / (1 + β_K)) * hG.spectralCond := by
  rw [petrovGalerkinMatrix_eq_galerkinStiffness_innerBilin]
  exact l2CondNumber_galerkinStiffness_id_add_le hG K hβK hMK hcoerK

/-- QR Petrov–Galerkin matrix form of `Matrix.l2CondNumber_galerkinStiffness_id_add_le_mul_sq`. -/
theorem l2CondNumber_petrovGalerkinMatrix_id_add_le_mul_sq {q : I → X}
    (hli : LinearIndependent ℝ q) {R : Matrix I I ℝ} (hG : gramMass LinearMap.id q = Rᵀ * R)
    (K : X →ₗ[ℝ] X) {M_K β_K : ℝ} (hβK : -1 < β_K)
    (hMK : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |⟪u, K v⟫| ≤ M_K * ‖u‖ * ‖v‖)
    (hcoerK : ∀ u ∈ Submodule.span ℝ (Set.range q), β_K * ‖u‖ ^ 2 ≤ ⟪u, K u⟫) :
    (petrovGalerkinMatrix (LinearMap.id + K) q q).l2CondNumber ≤
      ((1 + M_K) / (1 + β_K)) * R.l2CondNumber ^ 2 := by
  rw [petrovGalerkinMatrix_eq_galerkinStiffness_innerBilin]
  exact l2CondNumber_galerkinStiffness_id_add_le_mul_sq hli hG K hβK hMK hcoerK

end PerturbedIdentity

/-! ### Domain-Authentic Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

open scoped Matrix.Norms.L2Operator

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma linearIndependent_fin2_basis {v₀ v₁ : EuclideanSpace ℝ (Fin 2)}
    (hdet : v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1 ≠ 0) :
    LinearIndependent ℝ ![v₀, v₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun (congrArg WithLp.ofLp hc) 0
  have h1 := congrFun (congrArg WithLp.ofLp hc) 1
  simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have hc0 : c 0 * (v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1) = 0 := by linear_combination v₁ 1 * h0 - v₁ 0 * h1
  have hc1 : c 1 * (v₀ 0 * v₁ 1 - v₁ 0 * v₀ 1) = 0 := by linear_combination -v₀ 1 * h0 + v₀ 0 * h1
  fin_cases i
  · exact (mul_eq_zero.mp hc0).resolve_right hdet
  · exact (mul_eq_zero.mp hc1).resolve_right hdet

private lemma l2CondNumber_diagonal_two {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (diagonal ![a, b]).l2CondNumber = b / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hinv : (diagonal ![a, b])⁻¹ = diagonal ![a⁻¹, b⁻¹] := Matrix.inv_eq_right_inv <| by
    rw [diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne']
  have hn1 : ‖diagonal ![a, b]‖ = b := by
    rw [l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hb.le).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, hab]
    · simpa [Real.norm_of_nonneg hb.le] using norm_le_pi_norm ![a, b] 1
  have hn2 : ‖(diagonal ![a, b])⁻¹‖ = a⁻¹ := by
    rw [hinv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (inv_nonneg.mpr ha.le)).mpr fun i ↦ ?_) ?_
    · fin_cases i
      · simp [Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      · simpa [Real.norm_of_nonneg (inv_nonneg.mpr hb.le)] using inv_anti₀ ha hab
    · simpa [Real.norm_of_nonneg (inv_nonneg.mpr ha.le)] using norm_le_pi_norm ![a⁻¹, b⁻¹] 0
  rw [l2CondNumber_def, hn1, hn2, div_eq_mul_inv]

private noncomputable def skewBasis2 : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]

private noncomputable def upperUnit2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0

private lemma linearIndependent_skewBasis2 : LinearIndependent ℝ skewBasis2 :=
  linearIndependent_fin2_basis (by norm_num)

private lemma gramMass_skewBasis2_eq_qr :
    gramMass LinearMap.id skewBasis2 = upperUnit2ᵀ * upperUnit2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [gramMass_apply, LinearMap.id_apply, inner_fin2, skewBasis2, upperUnit2,
      Matrix.mul_apply, transpose_apply, Matrix.of_apply, Fin.sum_univ_two] <;>
    norm_num

private lemma one_lt_spectralCond_skewBasis2 :
    1 < (posDef_gramMass_id linearIndependent_skewBasis2).spectralCond := by
  let hG := posDef_gramMass_id linearIndependent_skewBasis2
  have hG_eq : gramMass LinearMap.id skewBasis2 = Matrix.of ![![(1 : ℝ), 1], ![1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [gramMass_apply, LinearMap.id_apply, inner_fin2, skewBasis2, Matrix.of_apply] <;>
      norm_num
  have hmin_le : hG.isHermitian.isSymm.minEigenvalue ≤ 1 := by
    have h := hG.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le ![1, 0]
    have hq : dotProduct ![1, 0] (gramMass LinearMap.id skewBasis2 *ᵥ ![1, 0]) = 1 := by
      rw [hG_eq]; simp [dotProduct, mulVec, Fin.sum_univ_two]
    have hd : dotProduct ![(1 : ℝ), 0] ![1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_two]
    rw [hq, hd, mul_one] at h; exact h
  have hmax_ge : 2 ≤ hG.isHermitian.isSymm.maxEigenvalue := by
    have h := hG.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul ![0, 1]
    have hq : dotProduct ![0, 1] (gramMass LinearMap.id skewBasis2 *ᵥ ![0, 1]) = 2 := by
      rw [hG_eq]; simp [dotProduct, mulVec, Fin.sum_univ_two]
    have hd : dotProduct ![(0 : ℝ), 1] ![0, 1] = 1 := by simp [dotProduct, Fin.sum_univ_two]
    rw [hq, hd, mul_one] at h; exact h
  rw [PosDef.spectralCond_def, lt_div_iff₀ hG.isSymm_minEigenvalue_pos, one_mul]
  linarith

/-- **Non-symmetric, non-orthogonal witness on `EuclideanSpace ℝ (Fin 2)`**: with the oblique basis
`q 0 = (1, 0)`, `q 1 = (1, 1)` (`1 < κ₂(G)`) and the skew-symmetric perturbation
`K(x₀, x₁) = (-x₁ / 2, x₀ / 2)` (`M_K = 1 / 2`, `β_K = 0`), the resulting Galerkin matrix
`B = galerkinStiffness (id + K).innerBilin q` is non-symmetric (`¬ B.IsSymm`), nonsingular
(`IsUnit B`), and satisfies `B.l2CondNumber ≤ (3 / 2) * hG.spectralCond = (3 / 2) * κ₂(R)²`. -/
theorem exists_quasimatrix_nonSymm_conditioning_witness :
    ∃ (q : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (R : Matrix (Fin 2) (Fin 2) ℝ) (hG : (gramMass LinearMap.id q).PosDef),
      gramMass LinearMap.id q = Rᵀ * R ∧ 1 < hG.spectralCond ∧
      ¬ (galerkinStiffness (LinearMap.id + K).innerBilin q).IsSymm ∧
      IsUnit (galerkinStiffness (LinearMap.id + K).innerBilin q) ∧
      (galerkinStiffness (LinearMap.id + K).innerBilin q).l2CondNumber ≤
        ((1 + (1 / 2 : ℝ)) / (1 + 0)) * hG.spectralCond ∧
      (galerkinStiffness (LinearMap.id + K).innerBilin q).l2CondNumber ≤
        ((1 + (1 / 2 : ℝ)) / (1 + 0)) * R.l2CondNumber ^ 2 := by
  let K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin (Matrix.of ![![(0 : ℝ), -1 / 2], ![1 / 2, 0]])
  let hG := posDef_gramMass_id linearIndependent_skewBasis2
  have hMK : ∀ u ∈ Submodule.span ℝ (Set.range skewBasis2),
      ∀ v ∈ Submodule.span ℝ (Set.range skewBasis2),
        |⟪u, K v⟫| ≤ (1 / 2 : ℝ) * ‖u‖ * ‖v‖ := fun u _ v _ ↦ by
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(v 1), v 0]
    have hw_norm : ‖w‖ = ‖v‖ := by
      refine (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp ?_
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, w]; ring
    have hinner : ⟪u, K v⟫ = (1 / 2 : ℝ) * ⟪u, w⟫ := by
      simp only [inner_fin2, K, w, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hinner, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |⟪u, w⟫|
        ≤ (1 / 2 : ℝ) * (‖u‖ * ‖w‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u w)
          (by norm_num)
      _ = (1 / 2 : ℝ) * ‖u‖ * ‖v‖ := by rw [hw_norm]; ring
  have hcoerK : ∀ u ∈ Submodule.span ℝ (Set.range skewBasis2), (0 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, K u⟫ :=
    fun u _ ↦ by
      have h0 : ⟪u, K u⟫ = 0 := by
        simp only [inner_fin2, K, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [h0, zero_mul]
  have hnsym : ¬ (galerkinStiffness (LinearMap.id + K).innerBilin skewBasis2).IsSymm := by
    intro hsym
    have h01 := congr_fun (congr_fun hsym.eq 0) 1
    simp only [transpose_apply, galerkinStiffness_apply, LinearMap.innerBilin_apply,
      LinearMap.add_apply, LinearMap.id_apply, inner_fin2, skewBasis2, K, toLpLin_apply, mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.add_apply] at h01
    norm_num at h01
  exact ⟨skewBasis2, K, upperUnit2, hG, gramMass_skewBasis2_eq_qr,
    one_lt_spectralCond_skewBasis2, hnsym,
    isUnit_galerkinStiffness_id_add linearIndependent_skewBasis2 K (by norm_num) hcoerK,
    l2CondNumber_galerkinStiffness_id_add_le hG K (by norm_num) hMK hcoerK,
    l2CondNumber_galerkinStiffness_id_add_le_mul_sq linearIndependent_skewBasis2
      gramMass_skewBasis2_eq_qr K (by norm_num) hMK hcoerK⟩

/-- **Exact nontrivial sharpness witness for the perturbed-identity bound**: for the orthogonal
non-orthonormal basis `q 0 = (1, 0)`, `q 1 = (0, 2)` (`κ₂(G) = 4 > 1`) and
`K(x₀, x₁) = (0, 2 x₁)` (`M_K = 2`, `β_K = 0`), the Galerkin matrix is `diagonal ![1, 12]`
and attains exact equality `B.l2CondNumber = ((1 + 2) / (1 + 0)) * hG.spectralCond = 12`. -/
theorem exists_quasimatrix_perturbedId_sharpness_witness :
    ∃ (q : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (hG : (gramMass LinearMap.id q).PosDef),
      hG.spectralCond = 4 ∧
      (galerkinStiffness (LinearMap.id + K).innerBilin q).l2CondNumber = 12 ∧
      (∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
        |⟪u, K v⟫| ≤ 2 * ‖u‖ * ‖v‖) ∧
      (∀ u ∈ Submodule.span ℝ (Set.range q), (0 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, K u⟫) ∧
      (galerkinStiffness (LinearMap.id + K).innerBilin q).l2CondNumber =
        ((1 + (2 : ℝ)) / (1 + 0)) * hG.spectralCond := by
  let q : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 2]]
  let K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin (diagonal ![(0 : ℝ), 2])
  have hli : LinearIndependent ℝ q := linearIndependent_fin2_basis (by norm_num)
  let hG := posDef_gramMass_id hli
  have hG_eq : gramMass LinearMap.id q = diagonal ![1, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [gramMass_apply, LinearMap.id_apply, inner_fin2, q, diagonal_apply] <;> norm_num
  have hB_eq : galerkinStiffness (LinearMap.id + K).innerBilin q = diagonal ![1, 12] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [galerkinStiffness_apply, LinearMap.innerBilin_apply, LinearMap.add_apply,
        LinearMap.id_apply, inner_fin2, q, K, toLpLin_apply, mulVec_diagonal, PiLp.add_apply,
        diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hG_cond : hG.spectralCond = 4 := by
    rw [hG.spectralCond_eq_l2CondNumber, hG_eq, l2CondNumber_diagonal_two one_pos (by norm_num)]
    norm_num
  have hB_cond : (galerkinStiffness (LinearMap.id + K).innerBilin q).l2CondNumber = 12 := by
    rw [hB_eq, l2CondNumber_diagonal_two one_pos (by norm_num)]; norm_num
  have hMK : ∀ u ∈ Submodule.span ℝ (Set.range q), ∀ v ∈ Submodule.span ℝ (Set.range q),
      |⟪u, K v⟫| ≤ 2 * ‖u‖ * ‖v‖ := fun u _ v _ ↦ by
    have hinner : ⟪u, K v⟫ = 2 * (u 1 * v 1) := by
      simp only [inner_fin2, K, toLpLin_apply, mulVec_diagonal,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hcomp : ∀ z : EuclideanSpace ℝ (Fin 2), |z 1| ≤ ‖z‖ := fun z ↦ by
      have hsq : z 1 ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith [sq_nonneg (z 0)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq)
    rw [hinner, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * (|u 1| * |v 1|)
        ≤ 2 * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hcomp u) (hcomp v) (abs_nonneg _) (norm_nonneg _))
            (by norm_num)
      _ = 2 * ‖u‖ * ‖v‖ := by ring
  have hcoerK : ∀ u ∈ Submodule.span ℝ (Set.range q), (0 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, K u⟫ :=
    fun u _ ↦ by
      have hinner : ⟪u, K u⟫ = 2 * (u 1) ^ 2 := by
        simp only [inner_fin2, K, toLpLin_apply, mulVec_diagonal,
          Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [zero_mul, hinner]; positivity
  refine ⟨q, K, hG, hG_cond, hB_cond, hMK, hcoerK, ?_⟩
  rw [hB_cond, hG_cond]; norm_num

/-- **Exact Gram sharpness witness (`K = 0`)**: for `q 0 = (1, 0)`, `q 1 = (1, 1)` and `K = 0`,
`galerkinStiffness (LinearMap.id + 0).innerBilin q` coincides with `gramMass LinearMap.id q` and
attains `B.l2CondNumber = hG.spectralCond = R.l2CondNumber ^ 2 > 1`. -/
theorem exists_quasimatrix_gram_sharpness_witness :
    ∃ (q : Fin 2 → EuclideanSpace ℝ (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
      (hG : (gramMass LinearMap.id q).PosDef),
      gramMass LinearMap.id q = Rᵀ * R ∧ 1 < hG.spectralCond ∧
      galerkinStiffness (LinearMap.id + (0 : _ →ₗ[ℝ] _)).innerBilin q =
        gramMass LinearMap.id q ∧
      (galerkinStiffness (LinearMap.id + (0 : _ →ₗ[ℝ] _)).innerBilin q).l2CondNumber =
        hG.spectralCond ∧
      (galerkinStiffness (LinearMap.id + (0 : _ →ₗ[ℝ] _)).innerBilin q).l2CondNumber =
        R.l2CondNumber ^ 2 := by
  let hG := posDef_gramMass_id linearIndependent_skewBasis2
  have hB : galerkinStiffness (LinearMap.id + (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))).innerBilin skewBasis2 = gramMass LinearMap.id skewBasis2 := by
    rw [add_zero, ← petrovGalerkinMatrix_eq_galerkinStiffness_innerBilin,
      petrovGalerkinMatrix_id_eq_gramMass_id]
  refine ⟨skewBasis2, upperUnit2, hG, gramMass_skewBasis2_eq_qr,
    one_lt_spectralCond_skewBasis2, hB, ?_, ?_⟩
  · rw [hB, hG.spectralCond_eq_l2CondNumber]
  · rw [hB, l2CondNumber_gramMass_of_eq_transpose_mul_self gramMass_skewBasis2_eq_qr]

/-- **Failure witness at the boundary `β_K = -1`**: for `q 0 = (1, 0)`, `q 1 = (1, 1)` and
`K = -LinearMap.id` (`β_K = -1`), the Galerkin matrix vanishes identically and is singular. -/
theorem exists_quasimatrix_perturbedId_singular_witness :
    ∃ (q : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      LinearIndependent ℝ q ∧
      (∀ u ∈ Submodule.span ℝ (Set.range q), (-1 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, K u⟫) ∧
      galerkinStiffness (LinearMap.id + K).innerBilin q = 0 ∧
      ¬ IsUnit (galerkinStiffness (LinearMap.id + K).innerBilin q) := by
  let K : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := -LinearMap.id
  have hB : galerkinStiffness (LinearMap.id + K).innerBilin skewBasis2 = 0 := by
    ext i j; simp [K, galerkinStiffness_apply, LinearMap.innerBilin_apply]
  have hcoer : ∀ u ∈ Submodule.span ℝ (Set.range skewBasis2), (-1 : ℝ) * ‖u‖ ^ 2 ≤ ⟪u, K u⟫ :=
    fun u _ ↦ by simp [K]
  refine ⟨skewBasis2, K, linearIndependent_skewBasis2, hcoer, hB, ?_⟩
  rw [hB]; exact not_isUnit_zero

end Witnesses

end Matrix
