module

public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Defs

import PaperLib.Dynamics.Flow.AutonomousIntegrability.Straightening
import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.Sard.EqualDimension

/-!
# Adjugate Pullback Integrability and Non-Degenerate Jacobians

This module establishes the coordinate adjugate pullback identities, nullity preservation under
local `C^1` diffeomorphisms, the relation between nonvanishing Jacobian determinants on
full-measure open sets and `PreservesDimensionOn`, and the adjugate pullback integrability theorems
for autonomous ODEs `x' = R(x) * adj(DΦ(x)) * G(Φ(x))` on `Fin n → ℝ`.

## Main results

- **Adjugate and Jacobian identities**: `PaperLib.Dynamics.fderiv_pi_apply_eq_mulVec`,
  `PaperLib.Dynamics.coordJacobianMatrix_mulVecLin`,
  `PaperLib.Dynamics.isInvertible_fderiv_iff_det_coordJacobianMatrix_ne_zero`,
  `PaperLib.Dynamics.surjective_fderiv_iff_det_coordJacobianMatrix_ne_zero`,
  `PaperLib.Dynamics.grad_comp_eq_vecMul_coordJacobianMatrix`,
  `PaperLib.Dynamics.dotProduct_grad_comp_adjugate_mulVec`,
  `PaperLib.Dynamics.dotProduct_grad_comp_smul_adjugate_mulVec`,
  `PaperLib.Dynamics.linearIndependent_grad_comp_iff`.
- **Nullity, dimension preservation, and analyticity**:
  `PaperLib.Dynamics.measure_preimage_eq_zero_of_isOpen_det_ne_zero`,
  `PaperLib.Dynamics.preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero`,
  `PaperLib.Dynamics.analyticOnNhd_det_coordJacobianMatrix`,
  `PaperLib.Dynamics.isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_analyticOnNhd`,
  `PaperLib.Dynamics.isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_omega`.
- **Pullback integrability theorems**:
  `PaperLib.Dynamics.isFirstIntegralOn_comp_adjugate`,
  `PaperLib.Dynamics.isDenselyIndependentOn_comp_of_preservesDimensionOn`,
  `PaperLib.Dynamics.isFunctionallyIndependentOn_comp_of_det_ne_zero`,
  `PaperLib.Dynamics.isFunctionallyIndependentOn_comp_of_analyticOnNhd`,
  `PaperLib.Dynamics.isFirstIntegralOn_family_and_denselyIndependentOn_comp_adjugate`,
  `PaperLib.Dynamics.isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate`,
  `PaperLib.Dynamics.isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate_analytic`,
  `PaperLib.Dynamics.isCompletelyIntegrableOn_adjugate_of_det_ne_zero`,
  `PaperLib.Dynamics.isCompletelyIntegrableOn_adjugate_of_analytic`,
  `PaperLib.Dynamics.isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero`,
  `PaperLib.Dynamics.isLocallyCompletelyIntegrableAt_adjugate_of_analytic`,
  `PaperLib.Dynamics.adjugate_coordJacobianMatrix_two_mulVec`,
  `PaperLib.Dynamics.adjugate_coordJacobianMatrix_three_mulVec`,
  `PaperLib.Dynamics.isLocallyCompletelyIntegrableAt_adjugate_two`,
  `PaperLib.Dynamics.isLocallyCompletelyIntegrableAt_adjugate_three`.
- **Witnesses**:
  `PaperLib.Dynamics.isCompletelyIntegrableOn_pullback_fold2D`,
  `PaperLib.Dynamics.isLocallyCompletelyIntegrableAt_pullback_kolmogorov2D`.

## References

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, Springer, 1989,
  DOI `10.1007/978-1-4757-2063-1`.
- L. Perko, *Differential Equations and Dynamical Systems*, Springer, 2001,
  DOI `10.1007/978-1-4613-0003-8`.
- M. J. Prelle and M. F. Singer, *Elementary first integrals of differential equations*,
  Trans. Amer. Math. Soc., 1983, DOI `10.1090/s0002-9947-1983-0704611-x`.
* J. D. García-Saldaña, A. Gasull, S. Rebollo-Perdomo, *A new family of integrable differential
  systems in arbitrary dimension*, arXiv:2501.17946 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology

/-! ### Adjugate and coordinate Jacobian calculus -/

section AdjugateIdentities

variable {n : ℕ}

/-- When `Φ : (Fin n → ℝ) → Fin n → ℝ` is differentiable at `x`, its Fréchet derivative acts on
`v` by left-multiplication with `coordJacobianMatrix Φ x`. -/
theorem fderiv_pi_apply_eq_mulVec {Φ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (v : Fin n → ℝ) :
    fderiv ℝ Φ x v = (coordJacobianMatrix Φ x) *ᵥ v := by
  ext i
  have hcomp :
      fderiv ℝ (fun y ↦ Φ y i) x =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
          (fderiv ℝ Φ x) :=
    ((hasFDerivAt_apply (𝕜 := ℝ) i (Φ x)).comp x hΦ.hasFDerivAt).fderiv
  have hval := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L v) hcomp
  rw [fderiv_apply_eq_dotProduct_grad] at hval
  rw [Matrix.mulVec_apply]
  simpa [ContinuousLinearMap.comp_apply, dotProduct, grad_apply] using hval.symm

/-- For `Φ` differentiable at `x`, `(coordJacobianMatrix Φ x).mulVecLin` coincides with the
underlying linear map of `fderiv ℝ Φ x`. -/
theorem coordJacobianMatrix_mulVecLin {Φ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) :
    (coordJacobianMatrix Φ x).mulVecLin = (fderiv ℝ Φ x : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) := by
  ext v
  simp [fderiv_pi_apply_eq_mulVec hΦ]

/-- For `Φ` differentiable at `x`, `fderiv ℝ Φ x` is invertible iff
`(coordJacobianMatrix Φ x).det ≠ 0`. -/
theorem isInvertible_fderiv_iff_det_coordJacobianMatrix_ne_zero
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} (hΦ : DifferentiableAt ℝ Φ x) :
    (fderiv ℝ Φ x).IsInvertible ↔ (coordJacobianMatrix Φ x).det ≠ 0 := by
  constructor
  · rintro ⟨e, he⟩
    have hsurj : Function.Surjective (coordJacobianMatrix Φ x).mulVec := by
      intro w
      refine ⟨e.symm w, ?_⟩
      rw [← fderiv_pi_apply_eq_mulVec hΦ, ← he]
      simp
    have hu : IsUnit (coordJacobianMatrix Φ x) :=
      (Matrix.mulVec_surjective_iff_isUnit (A := coordJacobianMatrix Φ x)).mp hsurj
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  · intro hdet
    have hu : IsUnit (coordJacobianMatrix Φ x).det := hdet.isUnit
    let A := coordJacobianMatrix Φ x
    have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hu
    have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
    let eLin : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
      { toLinearMap := A.mulVecLin
        invFun := A⁻¹.mulVecLin
        left_inv := fun v ↦ by
          change A⁻¹ *ᵥ (A *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
        right_inv := fun v ↦ by
          change A *ᵥ (A⁻¹ *ᵥ v) = v
          rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec] }
    let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
      { eLin with
        continuous_toFun := A.mulVecLin.continuous_of_finiteDimensional
        continuous_invFun := A⁻¹.mulVecLin.continuous_of_finiteDimensional }
    refine ⟨e, ?_⟩
    ext v i
    have hv : (A *ᵥ v) i = fderiv ℝ Φ x v i := congrFun (fderiv_pi_apply_eq_mulVec hΦ v).symm i
    simpa [e, eLin, A] using hv

/-- For `Φ` differentiable at `x`, `fderiv ℝ Φ x` is surjective iff
`(coordJacobianMatrix Φ x).det ≠ 0`. -/
theorem surjective_fderiv_iff_det_coordJacobianMatrix_ne_zero
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ} (hΦ : DifferentiableAt ℝ Φ x) :
    Function.Surjective (fderiv ℝ Φ x) ↔ (coordJacobianMatrix Φ x).det ≠ 0 := by
  have hfun : (fderiv ℝ Φ x : (Fin n → ℝ) → Fin n → ℝ) = (coordJacobianMatrix Φ x).mulVec :=
    funext (fderiv_pi_apply_eq_mulVec hΦ)
  rw [hfun, Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Coordinate chain rule in row-vector form: `grad (I ∘ Φ) x = grad I (Φ x) ᵥ* DΦ(x)`. -/
theorem grad_comp_eq_vecMul_coordJacobianMatrix
    {I : (Fin n → ℝ) → ℝ} {Φ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hI : DifferentiableAt ℝ I (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) :
    grad (I ∘ Φ) x = Matrix.vecMul (grad I (Φ x)) (coordJacobianMatrix Φ x) := by
  rw [grad_comp_vec hI hΦ]
  ext j
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    coordJacobianMatrix_apply]

/-- Adjugate pullback dot-product identity:
`∇(I ∘ Φ)(x) · (adj(DΦ(x)) *ᵥ v) = det(DΦ(x)) * (∇I(Φ x) · v)`. -/
theorem dotProduct_grad_comp_adjugate_mulVec
    {I : (Fin n → ℝ) → ℝ} {Φ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hI : DifferentiableAt ℝ I (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (v : Fin n → ℝ) :
    dotProduct (grad (I ∘ Φ) x) ((coordJacobianMatrix Φ x).adjugate *ᵥ v) =
      (coordJacobianMatrix Φ x).det * dotProduct (grad I (Φ x)) v := by
  rw [grad_comp_eq_vecMul_coordJacobianMatrix hI hΦ, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Scaled adjugate pullback dot-product identity with time-reparameterization factor `R`:
`∇(I ∘ Φ)(x) · (R • (adj(DΦ(x)) *ᵥ v)) = R * det(DΦ(x)) * (∇I(Φ x) · v)`. -/
theorem dotProduct_grad_comp_smul_adjugate_mulVec
    {I : (Fin n → ℝ) → ℝ} {Φ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hI : DifferentiableAt ℝ I (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (R : ℝ) (v : Fin n → ℝ) :
    dotProduct (grad (I ∘ Φ) x) (R • ((coordJacobianMatrix Φ x).adjugate *ᵥ v)) =
      R * (coordJacobianMatrix Φ x).det * dotProduct (grad I (Φ x)) v := by
  rw [dotProduct_smul, smul_eq_mul, dotProduct_grad_comp_adjugate_mulVec hI hΦ, mul_assoc]

/-- At any point `x` where `det(DΦ(x)) ≠ 0`, linear independence of pullback gradients
`∇(I j ∘ Φ)(x)` is equivalent to linear independence of `∇(I j)(Φ x)`. -/
theorem linearIndependent_grad_comp_iff
    {m : ℕ} {I : Fin m → (Fin n → ℝ) → ℝ} {Φ : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hI : ∀ j, DifferentiableAt ℝ (I j) (Φ x)) (hΦ : DifferentiableAt ℝ Φ x)
    (hdet : (coordJacobianMatrix Φ x).det ≠ 0) :
    LinearIndependent ℝ (fun j : Fin m ↦ grad (I j ∘ Φ) x) ↔
      LinearIndependent ℝ (fun j : Fin m ↦ grad (I j) (Φ x)) := by
  have hcomp :
      (fun j : Fin m ↦ grad (I j ∘ Φ) x) =
        (coordJacobianMatrix Φ x)ᵀ.mulVecLin ∘ (fun j : Fin m ↦ grad (I j) (Φ x)) := by
    ext j i
    rw [Function.comp_apply, grad_comp_eq_vecMul_coordJacobianMatrix (hI j) hΦ,
      Matrix.mulVecLin_transpose, Matrix.vecMulLinear_apply]
  have huT : IsUnit (coordJacobianMatrix Φ x)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact hdet.isUnit
  have hker : LinearMap.ker (coordJacobianMatrix Φ x)ᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact (Matrix.mulVec_injective_iff_isUnit (A := (coordJacobianMatrix Φ x)ᵀ)).mpr huT
  rw [hcomp, (coordJacobianMatrix Φ x)ᵀ.mulVecLin.linearIndependent_iff hker]

end AdjugateIdentities

/-! ### Nullity preservation, dimension preservation, and analytic non-degeneracy -/

section NullityAndDimension

variable {n : ℕ}

/-- Preimage nullity under local `C^1` diffeomorphisms: if `Φ` is `C^1` on an open set `W` with
`det(DΦ(x)) ≠ 0` everywhere on `W`, and `volume N = 0`, then `volume (W ∩ Φ ⁻¹' N) = 0`. -/
theorem measure_preimage_eq_zero_of_isOpen_det_ne_zero
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {W N : Set (Fin n → ℝ)}
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ 1 Φ W)
    (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0) (hN : volume N = 0) :
    volume (W ∩ Φ ⁻¹' N) = 0 := by
  have hex : ∀ x : W, ∃ Θ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      (Θ : (Fin n → ℝ) → Fin n → ℝ) = Φ ∧ x.val ∈ Θ.source ∧ Θ.source ⊆ W ∧
        ContDiffOn ℝ 1 Θ.symm Θ.target := by
    intro ⟨x, hx⟩
    have hΦx : DifferentiableAt ℝ Φ x :=
      (hΦ.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hx)
    obtain ⟨e, he⟩ := (isInvertible_fderiv_iff_det_coordJacobianMatrix_ne_zero hΦx).mpr (hdet x hx)
    exact TauCeti.ContDiffOn.exists_openPartialHomeomorph hΦ hW hx le_rfl (e := e) he
  choose Θ hΘ_coe hΘ_mem hΘ_sub hΘ_symm using hex
  obtain ⟨T, hTc, hTcov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : W ↦ (Θ x).source) fun x ↦ (Θ x).open_source
  have hW_eq : (⋃ x : W, (Θ x).source) = W := by
    refine subset_antisymm (iUnion_subset fun x ↦ hΘ_sub x) fun x hx ↦ ?_
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hΘ_mem ⟨x, hx⟩⟩
  rw [hW_eq] at hTcov
  have hcov : W ∩ Φ ⁻¹' N ⊆ ⋃ x ∈ T, (Θ x).symm '' ((Θ x).target ∩ N) := by
    rintro y ⟨hyW, hyN⟩
    have hyT : y ∈ ⋃ x ∈ T, (Θ x).source := by
      rw [hTcov]
      exact hyW
    obtain ⟨x, hxT, hy_src⟩ := mem_iUnion₂.mp hyT
    refine mem_iUnion₂.mpr ⟨x, hxT, ?_⟩
    refine ⟨Φ y, ⟨?_, hyN⟩, ?_⟩
    · rw [← hΘ_coe x]
      exact (Θ x).map_source hy_src
    · rw [← hΘ_coe x]
      exact (Θ x).left_inv hy_src
  refine measure_mono_null hcov ?_
  rw [measure_biUnion_null_iff hTc]
  intro x _
  have hdiff_symm : DifferentiableOn ℝ (Θ x).symm ((Θ x).target ∩ N) :=
    ((hΘ_symm x).mono inter_subset_left).differentiableOn one_ne_zero
  have hnull_dom : volume ((Θ x).target ∩ N) = 0 :=
    measure_mono_null inter_subset_right hN
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hdiff_symm hnull_dom

/-- **Nonvanishing Jacobian implies dimension preservation**: if `Φ` is `C^k` (`1 ≤ k`) on `Ω`
and `det(DΦ(x)) ≠ 0` on a full-measure open subset `W ⊆ Ω`, then `Φ` preserves dimension on `Ω`. -/
theorem preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero
    {k : ℕ∞ω} (hk : 1 ≤ k) {Φ : (Fin n → ℝ) → Fin n → ℝ} {Ω W : Set (Fin n → ℝ)}
    (hΦ : ContDiffOn ℝ k Φ Ω) (hW : IsFullMeasureOpenOn W Ω)
    (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0) :
    PreservesDimensionOn Φ Ω := by
  rw [preservesDimensionOn_iff]
  intro U hU hUo hUne
  have hUW_ne : (U ∩ W).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hsub : U ⊆ Ω \ W := fun x hx ↦ ⟨hU hx, fun hxW ↦ by
      have hmem : x ∈ (∅ : Set (Fin n → ℝ)) := hemp ▸ ⟨hx, hxW⟩
      exact hmem⟩
    have hzero : volume U = 0 := measure_mono_null hsub hW.measure_diff_eq_zero
    exact (hUo.measure_pos volume hUne).ne' hzero
  let V : Set (Fin n → ℝ) := U ∩ W
  have hVo : IsOpen V := hUo.inter hW.isOpen
  have hVW : V ⊆ W := inter_subset_right
  have hVΩ : V ⊆ Ω := inter_subset_left.trans hU
  have hinv : ∀ x ∈ interior V, (fderiv ℝ Φ x).IsInvertible := by
    intro x hx
    have hxV : x ∈ V := interior_subset hx
    have hΦx : DifferentiableAt ℝ Φ x :=
      ((hΦ.mono hVΩ).of_le hk).differentiableOn one_ne_zero |>.differentiableAt (hVo.mem_nhds hxV)
    exact (isInvertible_fderiv_iff_det_coordJacobianMatrix_ne_zero hΦx).mpr (hdet x (hVW hxV))
  have hmaps :=
    Set.MapsTo.interior_of_contDiffOn (mapsTo_image Φ V) ((hΦ.mono hVΩ).of_le hk) le_rfl hinv
  obtain ⟨x₀, hx₀V⟩ := hUW_ne
  have hx₀_int : x₀ ∈ interior V := hVo.interior_eq.symm ▸ hx₀V
  exact ⟨Φ x₀, interior_mono (image_mono inter_subset_left) (hmaps hx₀_int)⟩

/-- Real-analyticity of `x ↦ (coordJacobianMatrix Φ x).det` whenever `Φ` is
`AnalyticOnNhd ℝ Φ Ω`. -/
theorem analyticOnNhd_det_coordJacobianMatrix
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)} (hΦ : AnalyticOnNhd ℝ Φ Ω) :
    AnalyticOnNhd ℝ (fun x ↦ (coordJacobianMatrix Φ x).det) Ω := by
  have hentry : ∀ i j : Fin n,
      AnalyticOnNhd ℝ (fun x ↦ coordJacobianMatrix Φ x i j) Ω := by
    intro i j x hx
    have hcomp : AnalyticAt ℝ (fun y ↦ Φ y i) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt (Φ x)).comp
        (hΦ x hx)
    have hclm : AnalyticAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ Φ z i) y (Pi.single j 1)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ)) :
        ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ).analyticAt _).comp hcomp.fderiv
    simpa [coordJacobianMatrix_apply, partialDeriv_apply] using hclm
  intro x hx
  have hdet_eq : (fun y ↦ (coordJacobianMatrix Φ y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, coordJacobianMatrix Φ y (σ j) j := by
    ext y
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
  refine analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod Finset.univ fun j _ ↦ hentry (σ j) j x hx

/-- On any open set `Ω ⊆ Fin n → ℝ`, if `Φ` is real-analytic and preserves dimension on `Ω`, then
`{x ∈ Ω | (coordJacobianMatrix Φ x).det ≠ 0}` is a full-measure open subset of `Ω`. -/
theorem isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_analyticOnNhd
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΦ : AnalyticOnNhd ℝ Φ Ω) (hpres : PreservesDimensionOn Φ Ω) :
    IsFullMeasureOpenOn {x ∈ Ω | (coordJacobianMatrix Φ x).det ≠ 0} Ω := by
  have hdet_an : AnalyticOnNhd ℝ (fun x ↦ (coordJacobianMatrix Φ x).det) Ω :=
    analyticOnNhd_det_coordJacobianMatrix hΦ
  have hopen : IsOpen {x ∈ Ω | (coordJacobianMatrix Φ x).det ≠ 0} := by
    have hpre :=
      hdet_an.continuousOn.isOpen_inter_preimage hΩ (isOpen_compl_singleton (x := (0 : ℝ)))
    simpa [Set.inter_def, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] using hpre
  refine ⟨hopen, fun _ hx ↦ hx.1, ?_⟩
  have hdiff_eq :
      Ω \ {x ∈ Ω | (coordJacobianMatrix Φ x).det ≠ 0} =
        {x ∈ Ω | (coordJacobianMatrix Φ x).det = 0} := by
    ext x
    constructor
    · rintro ⟨hxΩ, hn⟩
      exact ⟨hxΩ, by_contra fun hd ↦ hn ⟨hxΩ, hd⟩⟩
    · rintro ⟨hxΩ, hd⟩
      exact ⟨hxΩ, fun ⟨_, hne⟩ ↦ hne hd⟩
  rw [hdiff_eq]
  let toReal : (Fin n → ℚ) → (Fin n → ℝ) := fun q i ↦ (q i : ℝ)
  have hex_rat : ∀ {U : Set (Fin n → ℝ)}, IsOpen U → U.Nonempty →
      ∃ q : Fin n → ℚ, toReal q ∈ U := by
    intro U hUo ⟨z, hz⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hz
    have hq_i : ∀ i : Fin n, ∃ q : ℚ, z i - r < (q : ℝ) ∧ (q : ℝ) < z i + r := fun i ↦
      exists_rat_btwn (lt_trans (sub_lt_self (z i) hr) (lt_add_of_pos_right (z i) hr))
    choose q hq1 hq2 using hq_i
    refine ⟨q, hball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq1 i], by linarith [hq2 i]⟩
  let I := {q : Fin n → ℚ // toReal q ∈ Ω}
  have hcov : {x ∈ Ω | (coordJacobianMatrix Φ x).det = 0} ⊆
      ⋃ q : I,
        {x ∈ connectedComponentIn Ω (toReal q.val) | (coordJacobianMatrix Φ x).det = 0} := by
    rintro x ⟨hxΩ, hdet⟩
    have hCopen : IsOpen (connectedComponentIn Ω x) := hΩ.connectedComponentIn
    have hCne : (connectedComponentIn Ω x).Nonempty := ⟨x, mem_connectedComponentIn hxΩ⟩
    obtain ⟨q, hqC⟩ := hex_rat hCopen hCne
    have hqΩ : toReal q ∈ Ω := connectedComponentIn_subset Ω x hqC
    have hCeq : connectedComponentIn Ω (toReal q) = connectedComponentIn Ω x :=
      (connectedComponentIn_eq hqC).symm
    refine mem_iUnion.mpr ⟨⟨q, hqΩ⟩, ?_, hdet⟩
    rw [hCeq]
    exact mem_connectedComponentIn hxΩ
  refine measure_mono_null hcov (measure_iUnion_null fun q ↦ ?_)
  let C : Set (Fin n → ℝ) := connectedComponentIn Ω (toReal q.val)
  have hCopen : IsOpen C := hΩ.connectedComponentIn
  have hCsub : C ⊆ Ω := connectedComponentIn_subset Ω (toReal q.val)
  have hCconn : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCne : C.Nonempty := ⟨toReal q.val, mem_connectedComponentIn q.property⟩
  have hne : ∃ y ∈ C, (coordJacobianMatrix Φ y).det ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsurj : ∀ y ∈ C, ¬ Function.Surjective (fderiv ℝ Φ y) := by
      intro y hy
      have hΦy : DifferentiableAt ℝ Φ y := (hΦ y (hCsub hy)).differentiableAt
      rw [surjective_fderiv_iff_det_coordJacobianMatrix_ne_zero hΦy]
      exact not_not.mpr (hall y hy)
    have hderiv : ∀ y ∈ C, HasFDerivWithinAt Φ (fderiv ℝ Φ y) C y := fun y hy ↦
      (hΦ y (hCsub hy)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
    have hnull : volume (Φ '' C) = 0 :=
      TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin volume rfl hderiv hsurj
    obtain ⟨w, hw⟩ := hpres C hCsub hCopen hCne
    have hpos : 0 < volume (Φ '' C) :=
      lt_of_lt_of_le (isOpen_interior.measure_pos volume ⟨w, hw⟩) (measure_mono interior_subset)
    exact hpos.ne' hnull
  exact (hdet_an.mono hCsub).volume_setOf_eq_zero_pi hCconn hne

/-- `ContDiffOn ℝ ω Φ Ω` version of
`isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_analyticOnNhd`. -/
theorem isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_omega
    {Φ : (Fin n → ℝ) → Fin n → ℝ} {Ω : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΦ : ContDiffOn ℝ ω Φ Ω) (hpres : PreservesDimensionOn Φ Ω) :
    IsFullMeasureOpenOn {x ∈ Ω | (coordJacobianMatrix Φ x).det ≠ 0} Ω := by
  have hΦan : AnalyticOnNhd ℝ Φ Ω := fun x hx ↦ (hΦ.contDiffAt (hΩ.mem_nhds hx)).analyticAt
  exact isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_analyticOnNhd hΩ hΦan hpres

end NullityAndDimension

/-! ### Adjugate pullback integrability theorems -/

section PullbackTheorems

variable {n : ℕ}

/-- **Adjugate pullback of a single first integral**: if `I` is a `C^k` first integral of `G` on
an open set `Ω'`, `Φ` is `C^k` and preserves dimension on an open set `Ω` with `MapsTo Φ Ω Ω'`,
and `F x = R x • (adj(DΦ(x)) *ᵥ G(Φ x))` on `Ω`, then `I ∘ Φ` is a `C^k` first integral of `F`
on `Ω`. -/
theorem isFirstIntegralOn_comp_adjugate
    {k : ℕ∞ω} {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {I : (Fin n → ℝ) → ℝ} {Ω Ω' : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hI : IsFirstIntegralOn k G I Ω') (hΦ : ContDiffOn ℝ k Φ Ω)
    (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsFirstIntegralOn k F (I ∘ Φ) Ω := by
  rw [isFirstIntegralOn_pi_iff]
  have hk0 : k ≠ 0 := (lt_of_lt_of_le (by norm_num) hI.one_le).ne'
  refine ⟨hI.one_le, hI.contDiffOn.comp hΦ hmap,
    hI.isLocallyNonconstantOn.comp_preservesDimensionOn hpres hmap, fun x hx ↦ ?_⟩
  have hΦdiff : DifferentiableAt ℝ Φ x :=
    (hΦ.differentiableOn hk0).differentiableAt (hΩ.mem_nhds hx)
  have hIdiff : DifferentiableAt ℝ I (Φ x) :=
    hI.differentiableOn.differentiableAt (hΩ'.mem_nhds (hmap hx))
  have hIG : dotProduct (grad I (Φ x)) (G (Φ x)) = 0 :=
    (isFirstIntegralOn_pi_iff.mp hI).2.2.2 (Φ x) (hmap hx)
  rw [hF x hx, dotProduct_grad_comp_smul_adjugate_mulVec hIdiff hΦdiff, hIG, mul_zero]

/-- **Dense independence under dimension preservation**: if `I : Fin m → (Fin n → ℝ) → ℝ` are
differentiable and functionally independent on an open set `Ω'`, `Φ` is `C^1` and preserves
dimension on an open set `Ω` with `MapsTo Φ Ω Ω'`, then `I j ∘ Φ` are densely independent on `Ω`. -/
theorem isDenselyIndependentOn_comp_of_preservesDimensionOn
    {m : ℕ} {Φ : (Fin n → ℝ) → Fin n → ℝ} {I : Fin m → (Fin n → ℝ) → ℝ}
    {Ω Ω' : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hI_diff : ∀ j, DifferentiableOn ℝ (I j) Ω') (hI_ind : IsFunctionallyIndependentOn I Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω') :
    IsDenselyIndependentOn (fun j ↦ I j ∘ Φ) Ω := by
  rw [isDenselyIndependentOn_pi_iff]
  rcases eq_or_ne m 0 with rfl | _
  · exact ⟨Ω, hΩ, Subset.rfl, subset_closure, fun _ _ ↦ linearIndependent_empty_type⟩
  · obtain ⟨V, hV, hVli⟩ := isFunctionallyIndependentOn_pi_iff.mp hI_ind
    have hΦdiff : DifferentiableOn ℝ Φ Ω := hΦ.differentiableOn one_ne_zero
    have hdet_cont : ContinuousOn (fun x ↦ (coordJacobianMatrix Φ x).det) Ω := by
      have hfderiv_cont : ContinuousOn (fderiv ℝ Φ) Ω :=
        hΦ.continuousOn_fderiv_of_isOpen hΩ le_rfl
      have hentry : ∀ i j : Fin n, ContinuousOn (fun x ↦ coordJacobianMatrix Φ x i j) Ω := by
        intro i j
        have hproj : Continuous (fun L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ ↦ L (Pi.single j 1) i) :=
          (continuous_apply i).comp
            (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (Pi.single j (1 : ℝ)) :
              ((Fin n → ℝ) →L[ℝ] Fin n → ℝ) →L[ℝ] Fin n → ℝ).continuous
        have heq : ∀ x ∈ Ω, coordJacobianMatrix Φ x i j = fderiv ℝ Φ x (Pi.single j 1) i := by
          intro x hx
          have hΦx : DifferentiableAt ℝ Φ x := hΦdiff.differentiableAt (hΩ.mem_nhds hx)
          have hv := congrFun (fderiv_pi_apply_eq_mulVec hΦx (Pi.single j (1 : ℝ))) i
          have hrow : (coordJacobianMatrix Φ x *ᵥ Pi.single j (1 : ℝ)) i =
              coordJacobianMatrix Φ x i j := by
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          exact hrow.symm.trans hv.symm
        exact (hproj.comp_continuousOn hfderiv_cont).congr heq
      have hdet_eq : (fun x ↦ (coordJacobianMatrix Φ x).det) =
          fun x ↦ ∑ σ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin n, coordJacobianMatrix Φ x (σ j) j := by
        ext x
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet_eq]
      refine continuousOn_finsetSum Finset.univ fun σ _ ↦ continuousOn_const.mul ?_
      exact continuousOn_finsetProd Finset.univ fun j _ ↦ hentry (σ j) j
    let W : Set (Fin n → ℝ) := {x ∈ Ω | (coordJacobianMatrix Φ x).det ≠ 0 ∧ Φ x ∈ V}
    have hW_open : IsOpen W := by
      have h1 : IsOpen {x ∈ Ω | (coordJacobianMatrix Φ x).det ≠ 0} := by
        simpa [Set.inter_def, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] using
          hdet_cont.isOpen_inter_preimage hΩ (isOpen_compl_singleton (x := (0 : ℝ)))
      have h2 : IsOpen {x ∈ Ω | Φ x ∈ V} := by
        simpa [Set.inter_def, Set.mem_preimage] using
          hΦ.continuousOn.isOpen_inter_preimage hΩ hV.isOpen
      have hWeq : W = {x ∈ Ω | (coordJacobianMatrix Φ x).det ≠ 0} ∩ {x ∈ Ω | Φ x ∈ V} := by
        ext x
        simp only [W, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hΩx, hd, hV⟩ ↦ ⟨⟨hΩx, hd⟩, ⟨hΩx, hV⟩⟩,
          fun ⟨⟨hΩx, hd⟩, ⟨_, hV⟩⟩ ↦ ⟨hΩx, hd, hV⟩⟩
      rw [hWeq]
      exact h1.inter h2
    refine ⟨W, hW_open, fun _ hx ↦ hx.1, fun x hxΩ ↦ ?_, fun x hxW ↦ ?_⟩
    · rw [mem_closure_iff]
      intro U hUo hxU
      let U' : Set (Fin n → ℝ) := U ∩ Ω
      have hU'o : IsOpen U' := hUo.inter hΩ
      have hU'sub : U' ⊆ Ω := inter_subset_right
      have hU'ne : U'.Nonempty := ⟨x, hxU, hxΩ⟩
      obtain ⟨y₀, hy₀⟩ := hpres U' hU'sub hU'o hU'ne
      let B : Set (Fin n → ℝ) := interior (Φ '' U') ∩ V
      have hBo : IsOpen B := isOpen_interior.inter hV.isOpen
      have hBpos : 0 < volume B := by
        have hBne : B.Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hint_sub : interior (Φ '' U') ⊆ Ω' \ V := fun y hy ↦ by
            obtain ⟨z, hz, rfl⟩ := interior_subset hy
            refine ⟨hmap (hU'sub hz), fun hyV ↦ ?_⟩
            have hmem : Φ z ∈ (∅ : Set (Fin n → ℝ)) := hemp ▸ ⟨hy, hyV⟩
            exact hmem
          have hzero := measure_mono_null hint_sub hV.measure_diff_eq_zero
          exact (isOpen_interior.measure_pos volume ⟨y₀, hy₀⟩).ne' hzero
        exact hBo.measure_pos volume hBne
      let S : Set (Fin n → ℝ) := {z ∈ U' | (coordJacobianMatrix Φ z).det = 0}
      have hSnull : volume (Φ '' S) = 0 := by
        have hder : ∀ z ∈ S, HasFDerivWithinAt Φ (fderiv ℝ Φ z) S z := fun z hz ↦
          (hΦdiff.differentiableAt (hΩ.mem_nhds (hU'sub hz.1))).hasFDerivAt.hasFDerivWithinAt
        have hnsurj : ∀ z ∈ S, ¬ Function.Surjective (fderiv ℝ Φ z) := by
          intro z hz
          have hΦz := hΦdiff.differentiableAt (hΩ.mem_nhds (hU'sub hz.1))
          rw [surjective_fderiv_iff_det_coordJacobianMatrix_ne_zero hΦz]
          exact not_not.mpr hz.2
        exact TauCeti.addHaar_image_eq_zero_of_not_surjective_fderivWithin volume rfl hder hnsurj
      have hBdiff : (B \ Φ '' S).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hsub : B ⊆ Φ '' S := Set.sdiff_eq_empty.mp hemp
        exact hBpos.ne' (measure_mono_null hsub hSnull)
      obtain ⟨y, hyB, hyS⟩ := hBdiff
      obtain ⟨z, hzU', rfl⟩ := interior_subset hyB.1
      have hz_det : (coordJacobianMatrix Φ z).det ≠ 0 := fun hdet ↦ hyS ⟨z, ⟨hzU', hdet⟩, rfl⟩
      exact ⟨z, hzU'.1, hzU'.2, hz_det, hyB.2⟩
    · have hΦx : DifferentiableAt ℝ Φ x := hΦdiff.differentiableAt (hΩ.mem_nhds hxW.1)
      have hIx : ∀ j, DifferentiableAt ℝ (I j) (Φ x) := fun j ↦
        (hI_diff j).differentiableAt (hΩ'.mem_nhds (hV.subset hxW.2.2))
      exact (linearIndependent_grad_comp_iff hIx hΦx hxW.2.1).mpr (hVli (Φ x) hxW.2.2)

/-- **Pullback of functional independence under a nonvanishing Jacobian**: if `I` is
differentiable and functionally independent on an open set `Ω'`, `Φ` is `C^1` on an open set `Ω`
with `MapsTo Φ Ω Ω'` and `det(DΦ) ≠ 0` on a full-measure open subset `W ⊆ Ω`, then `I j ∘ Φ` are
functionally independent on `Ω`. -/
theorem isFunctionallyIndependentOn_comp_of_det_ne_zero
    {m : ℕ} {Φ : (Fin n → ℝ) → Fin n → ℝ} {I : Fin m → (Fin n → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hI_diff : ∀ j, DifferentiableOn ℝ (I j) Ω') (hI_ind : IsFunctionallyIndependentOn I Ω')
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hW : IsFullMeasureOpenOn W Ω)
    (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0) (hmap : MapsTo Φ Ω Ω') :
    IsFunctionallyIndependentOn (fun j ↦ I j ∘ Φ) Ω := by
  rw [isFunctionallyIndependentOn_pi_iff]
  obtain ⟨V, hV, hVli⟩ := isFunctionallyIndependentOn_pi_iff.mp hI_ind
  let W' : Set (Fin n → ℝ) := W ∩ Φ ⁻¹' V
  have hW'open : IsOpen W' := by
    have hpre := (hΦ.continuousOn.mono hW.subset).isOpen_inter_preimage hW.isOpen hV.isOpen
    simpa [W', Set.inter_def] using hpre
  have hW'sub : W' ⊆ Ω := inter_subset_left.trans hW.subset
  have hW'null : volume (Ω \ W') = 0 := by
    have hcov : Ω \ W' ⊆ (Ω \ W) ∪ (W ∩ Φ ⁻¹' (Ω' \ V)) := by
      rintro x ⟨hxΩ, hnx⟩
      by_cases hxW : x ∈ W
      · refine Or.inr ⟨hxW, hmap hxΩ, fun hxV ↦ hnx ⟨hxW, hxV⟩⟩
      · exact Or.inl ⟨hxΩ, hxW⟩
    refine measure_mono_null hcov (measure_union_null hW.measure_diff_eq_zero ?_)
    exact measure_preimage_eq_zero_of_isOpen_det_ne_zero hW.isOpen (hΦ.mono hW.subset) hdet
      hV.measure_diff_eq_zero
  refine ⟨W', ⟨hW'open, hW'sub, hW'null⟩, fun x hxW' ↦ ?_⟩
  have hΦx : DifferentiableAt ℝ Φ x :=
    (hΦ.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds (hW'sub hxW'))
  have hIx : ∀ j, DifferentiableAt ℝ (I j) (Φ x) := fun j ↦
    (hI_diff j).differentiableAt (hΩ'.mem_nhds (hV.subset hxW'.2))
  exact (linearIndependent_grad_comp_iff hIx hΦx (hdet x hxW'.1)).mpr (hVli (Φ x) hxW'.2)

/-- **Analytic pullback of functional independence under dimension preservation**: when `Φ` is
real-analytic on an open set `Ω` and preserves dimension on `Ω`, functional independence pulls
back unconditionally along `Φ`. -/
theorem isFunctionallyIndependentOn_comp_of_analyticOnNhd
    {m : ℕ} {Φ : (Fin n → ℝ) → Fin n → ℝ} {I : Fin m → (Fin n → ℝ) → ℝ}
    {Ω Ω' : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hI_diff : ∀ j, DifferentiableOn ℝ (I j) Ω') (hI_ind : IsFunctionallyIndependentOn I Ω')
    (hΦ : AnalyticOnNhd ℝ Φ Ω) (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω') :
    IsFunctionallyIndependentOn (fun j ↦ I j ∘ Φ) Ω := by
  have hW := isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_analyticOnNhd hΩ hΦ hpres
  exact isFunctionallyIndependentOn_comp_of_det_ne_zero hΩ hΩ' hI_diff hI_ind
    ((hΦ.contDiffOn hΩ.uniqueDiffOn).of_le le_top) hW (fun _ hx ↦ hx.2) hmap

/-- **Pullback of independent first integrals with dense independence** under
`PreservesDimensionOn` alone for any regularity `k ≥ 1`. -/
theorem isFirstIntegralOn_family_and_denselyIndependentOn_comp_adjugate
    {k : ℕ∞ω} {m : ℕ} {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {I : Fin m → (Fin n → ℝ) → ℝ} {Ω Ω' : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hI_fi : ∀ j, IsFirstIntegralOn k G (I j) Ω')
    (hI_ind : IsFunctionallyIndependentOn I Ω')
    (hΦ : ContDiffOn ℝ k Φ Ω) (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    (∀ j, IsFirstIntegralOn k F (I j ∘ Φ) Ω) ∧ IsDenselyIndependentOn (fun j ↦ I j ∘ Φ) Ω := by
  refine ⟨fun j ↦ isFirstIntegralOn_comp_adjugate hΩ hΩ' (hI_fi j) hΦ hpres hmap hF, ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [isDenselyIndependentOn_pi_iff]
    exact ⟨Ω, hΩ, Subset.rfl, subset_closure, fun _ _ ↦ linearIndependent_empty_type⟩
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hk : 1 ≤ k := (hI_fi ⟨0, hm⟩).one_le
    exact isDenselyIndependentOn_comp_of_preservesDimensionOn hΩ hΩ'
      (fun j ↦ (hI_fi j).differentiableOn) hI_ind (hΦ.of_le hk) hpres hmap

/-- **Adjugate pullback of functionally independent first integrals** under a nonvanishing
Jacobian determinant on a full-measure open subset `W ⊆ Ω` (valid for all `1 ≤ k : ℕ∞ω`). -/
theorem isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate
    {k : ℕ∞ω} {m : ℕ} {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {I : Fin m → (Fin n → ℝ) → ℝ} {Ω Ω' W : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hk : 1 ≤ k)
    (hI_fi : ∀ j, IsFirstIntegralOn k G (I j) Ω')
    (hI_ind : IsFunctionallyIndependentOn I Ω')
    (hΦ : ContDiffOn ℝ k Φ Ω) (hW : IsFullMeasureOpenOn W Ω)
    (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0) (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    (∀ j, IsFirstIntegralOn k F (I j ∘ Φ) Ω) ∧
      IsFunctionallyIndependentOn (fun j ↦ I j ∘ Φ) Ω := by
  have hpres : PreservesDimensionOn Φ Ω :=
    preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero hk hΦ hW hdet
  refine ⟨fun j ↦ isFirstIntegralOn_comp_adjugate hΩ hΩ' (hI_fi j) hΦ hpres hmap hF, ?_⟩
  exact isFunctionallyIndependentOn_comp_of_det_ne_zero hΩ hΩ'
    (fun j ↦ (hI_fi j).differentiableOn) hI_ind (hΦ.of_le hk) hW hdet hmap

/-- **Real-analytic pullback of functionally independent first integrals** under
`PreservesDimensionOn` alone. -/
theorem isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate_analytic
    {k : ℕ∞ω} {m : ℕ} {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {I : Fin m → (Fin n → ℝ) → ℝ} {Ω Ω' : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hI_fi : ∀ j, IsFirstIntegralOn k G (I j) Ω')
    (hI_ind : IsFunctionallyIndependentOn I Ω')
    (hΦ : AnalyticOnNhd ℝ Φ Ω) (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    (∀ j, IsFirstIntegralOn k F (I j ∘ Φ) Ω) ∧
      IsFunctionallyIndependentOn (fun j ↦ I j ∘ Φ) Ω := by
  have hW := isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_analyticOnNhd hΩ hΦ hpres
  have hΦ_cont : ContDiffOn ℝ k Φ Ω := (hΦ.contDiffOn hΩ.uniqueDiffOn).of_le le_top
  refine ⟨fun j ↦ isFirstIntegralOn_comp_adjugate hΩ hΩ' (hI_fi j) hΦ_cont hpres hmap hF, ?_⟩
  exact isFunctionallyIndependentOn_comp_of_det_ne_zero hΩ hΩ'
    (fun j ↦ (hI_fi j).differentiableOn) hI_ind ((hΦ.contDiffOn hΩ.uniqueDiffOn).of_le le_top) hW
    (fun _ hx ↦ hx.2) hmap

/-- **Global adjugate pullback of complete integrability** across distinct regularities
`α, β ≥ 1`: if `G` is `C^β` completely integrable on `Ω'` and `Φ` is `C^α` on `Ω` with
`det(DΦ) ≠ 0` on a full-measure open subset `W ⊆ Ω`, then `F` is `C^(min α β)` completely
integrable on `Ω`. -/
theorem isCompletelyIntegrableOn_adjugate_of_det_ne_zero
    {α β : ℕ∞ω} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hG : IsCompletelyIntegrableOn β G Ω') (hΦ : ContDiffOn ℝ α Φ Ω)
    (hW : IsFullMeasureOpenOn W Ω) (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0)
    (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsCompletelyIntegrableOn (min α β) F Ω := by
  have hk : 1 ≤ min α β := le_min hα hβ
  obtain ⟨I, hIfi, hIind⟩ := isCompletelyIntegrableOn_pi_iff.mp (hG.of_le hk (min_le_right α β))
  have hres := isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate
    hΩ hΩ' hk hIfi hIind (hΦ.of_le (min_le_left α β)) hW hdet hmap hF
  exact isCompletelyIntegrableOn_pi_iff.mpr ⟨fun j ↦ I j ∘ Φ, hres⟩

/-- **Global real-analytic adjugate pullback of complete integrability** when `Φ` is `C^ω` and
preserves dimension on `Ω` and `G` is `C^β` completely integrable on `Ω'`. -/
theorem isCompletelyIntegrableOn_adjugate_of_analytic
    {β : ℕ∞ω} (hβ : 1 ≤ β)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hG : IsCompletelyIntegrableOn β G Ω') (hΦ : AnalyticOnNhd ℝ Φ Ω)
    (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsCompletelyIntegrableOn β F Ω := by
  have hW := isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_analyticOnNhd hΩ hΦ hpres
  have hmin : min (ω : ℕ∞ω) β = β := min_eq_right le_top
  exact hmin ▸ isCompletelyIntegrableOn_adjugate_of_det_ne_zero le_top hβ hΩ hΩ' hG
    (hΦ.contDiffOn hΩ.uniqueDiffOn) hW (fun _ hx ↦ hx.2) hmap hF

/-- **Local adjugate pullback complete integrability at arbitrary base points**: if `Φ(p) = q`,
`G` is `C^k` (`1 ≤ k`) near `q` with `G q ≠ 0`, `Φ` is `C^k` on an open neighborhood `Ω` of `p`
with `det(DΦ) ≠ 0` on a full-measure open subset `W ⊆ Ω`, and
`F x = R x • (adj(DΦ(x)) *ᵥ G(Φ x))` on `Ω`, then `F` is locally `C^k` completely integrable at
`p`. -/
theorem isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero
    {k : ℕ∞ω} (hk : 1 ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin n → ℝ)} {p q : Fin n → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hp : p ∈ Ω) (hq : q ∈ Ω')
    (hΦq : Φ p = q) (hGq : G q ≠ 0)
    (hG : ContDiffOn ℝ k G Ω') (hΦ : ContDiffOn ℝ k Φ Ω)
    (hW : IsFullMeasureOpenOn W Ω) (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0)
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsLocallyCompletelyIntegrableAt k F p := by
  obtain ⟨V, hVo, hqV, _, I, hIcont, hIorth, hIli⟩ :=
    exists_flowBox_firstIntegrals_of_ne_zero hk hG (hΩ'.mem_nhds hq) hGq
  have hGint : IsCompletelyIntegrableOn k G V := by
    rw [isCompletelyIntegrableOn_iff]
    refine ⟨I, fun j ↦ ?_, V, isFullMeasureOpenOn_self hVo, hIli⟩
    rw [isFirstIntegralOn_iff]
    refine ⟨hk, hIcont j, ?_, hIorth j⟩
    exact isLocallyNonconstantOn_of_fderiv_ne_zero_dense subset_closure
      fun y hy ↦ (hIli y hy).ne_zero j
  let U : Set (Fin n → ℝ) := Ω ∩ Φ ⁻¹' V
  have hUo : IsOpen U := by
    have hpre := hΦ.continuousOn.isOpen_inter_preimage hΩ hVo
    simpa [U, Set.inter_def] using hpre
  have hpU : p ∈ U := ⟨hp, by simpa [hΦq] using hqV⟩
  have hUΩ : U ⊆ Ω := inter_subset_left
  have hWU : IsFullMeasureOpenOn (W ∩ U) U := hW.inter_open hUo hUΩ
  have hmin : min k k = k := min_self k
  have hci : IsCompletelyIntegrableOn k F U :=
    hmin ▸ isCompletelyIntegrableOn_adjugate_of_det_ne_zero hk hk hUo hVo hGint (hΦ.mono hUΩ)
      hWU (fun x hx ↦ hdet x hx.1) inter_subset_right (fun x hx ↦ hF x (hUΩ hx))
  exact hci.isLocallyCompletelyIntegrableAt hUo hpU

/-- **Local real-analytic adjugate pullback complete integrability** when `Φ` is `C^ω` and
preserves dimension near `p`: if `Φ(p) = q`, `G` is `C^k` (`1 ≤ k`) near `q` with `G q ≠ 0`,
`Φ` is real-analytic and preserves dimension on an open neighborhood `Ω` of `p`, and
`F x = R x • (adj(DΦ(x)) *ᵥ G(Φ x))` on `Ω`, then `F` is locally `C^k` completely integrable at
`p`. -/
theorem isLocallyCompletelyIntegrableAt_adjugate_of_analytic
    {k : ℕ∞ω} (hk : 1 ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' : Set (Fin n → ℝ)} {p q : Fin n → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hp : p ∈ Ω) (hq : q ∈ Ω')
    (hΦq : Φ p = q) (hGq : G q ≠ 0)
    (hG : ContDiffOn ℝ k G Ω') (hΦ : AnalyticOnNhd ℝ Φ Ω) (hpres : PreservesDimensionOn Φ Ω)
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsLocallyCompletelyIntegrableAt k F p := by
  have hW := isFullMeasureOpenOn_det_coordJacobianMatrix_ne_zero_of_analyticOnNhd hΩ hΦ hpres
  exact isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero hk hΩ hΩ' hp hq hΦq hGq hG
    (hΦ.contDiffOn hΩ.uniqueDiffOn) hW (fun _ hx ↦ hx.2) hF

/-! ### Planar (`n = 2`) and space (`n = 3`) adjugate expansions -/

/-- Explicit `2 × 2` coordinate adjugate vector multiplication formula. -/
theorem adjugate_coordJacobianMatrix_two_mulVec
    (Φ G : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x) =
      ![partialDeriv 1 (fun y ↦ Φ y 1) x * G (Φ x) 0 -
          partialDeriv 1 (fun y ↦ Φ y 0) x * G (Φ x) 1,
        -(partialDeriv 0 (fun y ↦ Φ y 1) x * G (Φ x) 0) +
          partialDeriv 0 (fun y ↦ Φ y 0) x * G (Φ x) 1] := by
  ext i
  revert i
  rw [Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Matrix.adjugate_fin_two, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, coordJacobianMatrix_apply]
  constructor <;> ring

/-- Explicit `3 × 3` coordinate adjugate vector multiplication formula. -/
theorem adjugate_coordJacobianMatrix_three_mulVec
    (Φ G : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x) =
      ![(partialDeriv 1 (fun y ↦ Φ y 1) x * partialDeriv 2 (fun y ↦ Φ y 2) x -
            partialDeriv 2 (fun y ↦ Φ y 1) x * partialDeriv 1 (fun y ↦ Φ y 2) x) * G (Φ x) 0 +
          (partialDeriv 2 (fun y ↦ Φ y 0) x * partialDeriv 1 (fun y ↦ Φ y 2) x -
            partialDeriv 1 (fun y ↦ Φ y 0) x * partialDeriv 2 (fun y ↦ Φ y 2) x) * G (Φ x) 1 +
          (partialDeriv 1 (fun y ↦ Φ y 0) x * partialDeriv 2 (fun y ↦ Φ y 1) x -
            partialDeriv 2 (fun y ↦ Φ y 0) x * partialDeriv 1 (fun y ↦ Φ y 1) x) * G (Φ x) 2,
        (partialDeriv 2 (fun y ↦ Φ y 1) x * partialDeriv 0 (fun y ↦ Φ y 2) x -
            partialDeriv 0 (fun y ↦ Φ y 1) x * partialDeriv 2 (fun y ↦ Φ y 2) x) * G (Φ x) 0 +
          (partialDeriv 0 (fun y ↦ Φ y 0) x * partialDeriv 2 (fun y ↦ Φ y 2) x -
            partialDeriv 2 (fun y ↦ Φ y 0) x * partialDeriv 0 (fun y ↦ Φ y 2) x) * G (Φ x) 1 +
          (partialDeriv 2 (fun y ↦ Φ y 0) x * partialDeriv 0 (fun y ↦ Φ y 1) x -
            partialDeriv 0 (fun y ↦ Φ y 0) x * partialDeriv 2 (fun y ↦ Φ y 1) x) * G (Φ x) 2,
        (partialDeriv 0 (fun y ↦ Φ y 1) x * partialDeriv 1 (fun y ↦ Φ y 2) x -
            partialDeriv 1 (fun y ↦ Φ y 1) x * partialDeriv 0 (fun y ↦ Φ y 2) x) * G (Φ x) 0 +
          (partialDeriv 1 (fun y ↦ Φ y 0) x * partialDeriv 0 (fun y ↦ Φ y 2) x -
            partialDeriv 0 (fun y ↦ Φ y 0) x * partialDeriv 1 (fun y ↦ Φ y 2) x) * G (Φ x) 1 +
          (partialDeriv 0 (fun y ↦ Φ y 0) x * partialDeriv 1 (fun y ↦ Φ y 1) x -
            partialDeriv 1 (fun y ↦ Φ y 0) x * partialDeriv 0 (fun y ↦ Φ y 1) x) * G (Φ x) 2] := by
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.adjugate_fin_three, Fin.sum_univ_three,
      Matrix.of_apply, coordJacobianMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

/-- **Planar adjugate local complete integrability** at `0` for `C^k` pullbacks with
`det(DΦ) ≠ 0` on a full-measure open subset and regularity downgrade to `1 ≤ r ≤ k`. -/
theorem isLocallyCompletelyIntegrableAt_adjugate_two
    {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin 2 → ℝ) → Fin 2 → ℝ} {R : (Fin 2 → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (h0 : (0 : Fin 2 → ℝ) ∈ Ω) (h0' : (0 : Fin 2 → ℝ) ∈ Ω')
    (hΦ0 : Φ 0 = 0) (hG0 : G 0 ≠ 0)
    (hG : ContDiffOn ℝ k G Ω') (hΦ : ContDiffOn ℝ k Φ Ω)
    (hW : IsFullMeasureOpenOn W Ω) (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0)
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsLocallyCompletelyIntegrableAt r F 0 :=
  (isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero (le_trans hr hrk) hΩ hΩ' h0 h0' hΦ0
    hG0 hG hΦ hW hdet hF).of_le hr hrk

/-- **Three-dimensional adjugate local complete integrability** at `0` for `C^k` pullbacks with
`det(DΦ) ≠ 0` on a full-measure open subset and regularity downgrade to `1 ≤ r ≤ k`. -/
theorem isLocallyCompletelyIntegrableAt_adjugate_three
    {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin 3 → ℝ) → Fin 3 → ℝ} {R : (Fin 3 → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (h0 : (0 : Fin 3 → ℝ) ∈ Ω) (h0' : (0 : Fin 3 → ℝ) ∈ Ω')
    (hΦ0 : Φ 0 = 0) (hG0 : G 0 ≠ 0)
    (hG : ContDiffOn ℝ k G Ω') (hΦ : ContDiffOn ℝ k Φ Ω)
    (hW : IsFullMeasureOpenOn W Ω) (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0)
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsLocallyCompletelyIntegrableAt r F 0 :=
  (isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero (le_trans hr hrk) hΩ hΩ' h0 h0' hΦ0
    hG0 hG hΦ hW hdet hF).of_le hr hrk

end PullbackTheorems

/-! ### Non-vacuity and concrete witnesses -/

section Witnesses

private lemma analyticAt_coord (i : Fin 2) (x : Fin 2 → ℝ) :
    AnalyticAt ℝ (fun y : Fin 2 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).analyticAt x

/-- Non-vacuity witness: pulling back `G(u, v) = (1, 0)` along the 2-fold map `Φ(x, y) = (x^2, y)`
produces `F(x, y) = (1, 0)`, which is globally `C^ω` completely integrable on `Set.univ`. -/
theorem isCompletelyIntegrableOn_pullback_fold2D :
    IsCompletelyIntegrableOn ⊤
      (fun x : Fin 2 → ℝ ↦
        (coordJacobianMatrix (fun y : Fin 2 → ℝ ↦ ![y 0 ^ 2, y 1]) x).adjugate *ᵥ ![1, 0])
      Set.univ := by
  let Φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![y 0 ^ 2, y 1]
  let G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  have hG : IsCompletelyIntegrableOn ⊤ G Set.univ := by
    rw [isCompletelyIntegrableOn_fin_two_iff]
    refine ⟨fun u ↦ u 1, ?_, Set.univ, isFullMeasureOpenOn_self isOpen_univ, fun u _ hgrad ↦ ?_⟩
    · rw [isFirstIntegralOn_pi_iff]
      refine ⟨le_top, (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn, ?_, fun u _ ↦ ?_⟩
      · refine isLocallyNonconstantOn_of_grad_ne_zero_dense subset_closure fun u _ hgrad ↦ ?_
        have h1 := congrFun hgrad 1
        rw [grad_coord] at h1
        simp at h1
      · rw [grad_coord]
        simp [G, dotProduct, Fin.sum_univ_two]
    · have h1 := congrFun hgrad 1
      rw [grad_coord] at h1
      simp at h1
  have hΦ : ContDiffOn ℝ ⊤ Φ Set.univ := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).contDiffOn
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiffOn
  let W : Set (Fin 2 → ℝ) := {x | x 0 ≠ 0}
  have hW : IsFullMeasureOpenOn W Set.univ := by
    refine ⟨isOpen_ne.preimage (continuous_apply 0), subset_univ _, ?_⟩
    have hdiff : Set.univ \ W = {x : Fin 2 → ℝ | x 0 = 0} := by
      ext x
      simp [W]
    rw [hdiff]
    let H : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0
    have hAn : AnalyticOnNhd ℝ H Set.univ := fun y _ ↦ analyticAt_coord 0 y
    have hne : ∃ y ∈ (Set.univ : Set (Fin 2 → ℝ)), H y ≠ 0 :=
      ⟨![1, 0], mem_univ _, by simp [H]⟩
    simpa [H] using hAn.volume_setOf_eq_zero_pi isPreconnected_univ hne
  have hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0 := by
    intro x hx
    have hmat : coordJacobianMatrix Φ x = Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then 2 * x 0 else if i = 1 ∧ j = 1 then 1 else 0 := by
      ext i j
      revert i j
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;>
        rw [coordJacobianMatrix_apply]
      · have h0 : (fun y : Fin 2 → ℝ ↦ Φ y 0) = fun y ↦ y 0 * y 0 := funext fun y ↦ sq _
        rw [h0, partialDeriv_mul 0 (by fun_prop) (by fun_prop), partialDeriv_coord_self]
        simp; ring
      · have h0 : (fun y : Fin 2 → ℝ ↦ Φ y 0) = fun y ↦ y 0 * y 0 := funext fun y ↦ sq _
        rw [h0, partialDeriv_mul 1 (by fun_prop) (by fun_prop),
          partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        simp
      · have h1 : (fun y : Fin 2 → ℝ ↦ Φ y 1) = fun y ↦ y 1 := rfl
        rw [h1, partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        simp
      · have h1 : (fun y : Fin 2 → ℝ ↦ Φ y 1) = fun y ↦ y 1 := rfl
        rw [h1, partialDeriv_coord_self]
        simp
    rw [hmat, Matrix.det_fin_two]
    simpa [W] using hx
  have hmin : min (ω : ℕ∞ω) ω = ω := min_self ω
  exact hmin ▸ isCompletelyIntegrableOn_adjugate_of_det_ne_zero (R := fun _ ↦ (1 : ℝ)) le_top
    le_top isOpen_univ isOpen_univ hG hΦ hW hdet (mapsTo_univ _ _)
    (fun x _ ↦ by simp [Φ, G])

/-- Non-vacuity witness: pulling back `G(u, v) = (u, 1 - u)` along
`Φ(x, y) = (x y, x + y^2 / 2)` yields local `C^ω` complete integrability at `0` of the planar
Kolmogorov system `(-x + x^2 y + x y^2, y - x y - x y^2)`. -/
theorem isLocallyCompletelyIntegrableAt_pullback_kolmogorov2D :
    IsLocallyCompletelyIntegrableAt ⊤
      (fun x : Fin 2 → ℝ ↦ ![x 0 * (-1 + x 0 * x 1 + x 1 ^ 2), x 1 * (1 - x 0 - x 0 * x 1)])
      (0 : Fin 2 → ℝ) := by
  let Φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![y 0 * y 1, y 0 + y 1 ^ 2 / 2]
  let G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u ↦ ![u 0, 1 - u 0]
  have hΦ : AnalyticOnNhd ℝ Φ Set.univ := by
    intro y _
    refine AnalyticAt.pi fun i ↦ ?_
    fin_cases i
    · exact (analyticAt_coord 0 y).mul (analyticAt_coord 1 y)
    · exact (analyticAt_coord 0 y).add
        (((analyticAt_coord 1 y).pow 2).div analyticAt_const (by norm_num))
  have hG : ContDiffOn ℝ ⊤ G Set.univ := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiffOn
    · exact (contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).contDiffOn
  have hΦ0 : Φ 0 = 0 := by
    ext i
    fin_cases i <;> simp [Φ]
  have hG0 : G 0 ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [G] at h1
  have hpres : PreservesDimensionOn Φ Set.univ := by
    let W : Set (Fin 2 → ℝ) := {x | x 1 ^ 2 - x 0 ≠ 0}
    have hdet_eq : ∀ x : Fin 2 → ℝ, (coordJacobianMatrix Φ x).det = x 1 ^ 2 - x 0 := by
      intro x
      have hmat : coordJacobianMatrix Φ x = Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 0 then x 1 else if i = 0 ∧ j = 1 then x 0
          else if i = 1 ∧ j = 0 then 1 else x 1 := by
        ext i j
        revert i j
        rw [Fin.forall_fin_two]
        refine ⟨?_, ?_⟩
        · rw [Fin.forall_fin_two]
          refine ⟨?_, ?_⟩
          · rw [coordJacobianMatrix_apply]
            have h0 : (fun y : Fin 2 → ℝ ↦ Φ y 0) = fun y ↦ y 0 * y 1 := rfl
            rw [h0, partialDeriv_mul 0 (by fun_prop) (by fun_prop), partialDeriv_coord_self,
              partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            simp
          · rw [coordJacobianMatrix_apply]
            have h0 : (fun y : Fin 2 → ℝ ↦ Φ y 0) = fun y ↦ y 0 * y 1 := rfl
            rw [h0, partialDeriv_mul 1 (by fun_prop) (by fun_prop), partialDeriv_coord_self,
              partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            simp
        · rw [Fin.forall_fin_two]
          refine ⟨?_, ?_⟩
          · rw [coordJacobianMatrix_apply]
            have h1 : (fun y : Fin 2 → ℝ ↦ Φ y 1) = fun y ↦ y 0 + (1 / 2 : ℝ) * (y 1 * y 1) :=
              funext fun y ↦ by simp [Φ]; ring
            rw [h1, partialDeriv_add 0 (by fun_prop) (by fun_prop), partialDeriv_coord_self,
              partialDeriv_const_mul, partialDeriv_mul 0 (by fun_prop) (by fun_prop),
              partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            simp
          · rw [coordJacobianMatrix_apply]
            have h1 : (fun y : Fin 2 → ℝ ↦ Φ y 1) = fun y ↦ y 0 + (1 / 2 : ℝ) * (y 1 * y 1) :=
              funext fun y ↦ by simp [Φ]; ring
            rw [h1, partialDeriv_add 1 (by fun_prop) (by fun_prop),
              partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0),
              partialDeriv_const_mul, partialDeriv_mul 1 (by fun_prop) (by fun_prop),
              partialDeriv_coord_self]
            simp; ring
      rw [hmat, Matrix.det_fin_two]
      simp; ring
    have hW : IsFullMeasureOpenOn W Set.univ := by
      refine ⟨?_, subset_univ _, ?_⟩
      · exact isOpen_ne.preimage ((continuous_apply 1).pow 2 |>.sub (continuous_apply 0))
      · have hdiff : Set.univ \ W = {x : Fin 2 → ℝ | x 1 ^ 2 - x 0 = 0} := by
          ext x; simp [W]
        rw [hdiff]
        have hAn : AnalyticOnNhd ℝ (fun x : Fin 2 → ℝ ↦ x 1 ^ 2 - x 0) Set.univ := fun x _ ↦
          ((analyticAt_coord 1 x).pow 2).sub (analyticAt_coord 0 x)
        simpa using hAn.volume_setOf_eq_zero_pi isPreconnected_univ
          ⟨![1, 0], mem_univ _, by norm_num⟩
    exact preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero le_top
      (hΦ.contDiffOn isOpen_univ.uniqueDiffOn) hW fun x hx ↦ by rw [hdet_eq]; exact hx
  refine isLocallyCompletelyIntegrableAt_adjugate_of_analytic (R := fun _ ↦ (1 : ℝ)) le_top
    isOpen_univ isOpen_univ (mem_univ 0) (mem_univ 0) hΦ0 hG0 hG hΦ hpres fun x _ ↦ ?_
  rw [one_smul, adjugate_coordJacobianMatrix_two_mulVec]
  ext i
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · have h1 : (fun y : Fin 2 → ℝ ↦ Φ y 1) = fun y ↦ y 0 + (1 / 2 : ℝ) * (y 1 * y 1) :=
      funext fun y ↦ by simp [Φ]; ring
    have h0 : (fun y : Fin 2 → ℝ ↦ Φ y 0) = fun y ↦ y 0 * y 1 := rfl
    rw [h1, h0, partialDeriv_add 1 (by fun_prop) (by fun_prop),
      partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0),
      partialDeriv_const_mul, partialDeriv_mul 1 (by fun_prop) (by fun_prop),
      partialDeriv_coord_self, partialDeriv_mul 1 (by fun_prop) (by fun_prop),
      partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp [Φ, G]; ring
  · have h1 : (fun y : Fin 2 → ℝ ↦ Φ y 1) = fun y ↦ y 0 + (1 / 2 : ℝ) * (y 1 * y 1) :=
      funext fun y ↦ by simp [Φ]; ring
    have h0 : (fun y : Fin 2 → ℝ ↦ Φ y 0) = fun y ↦ y 0 * y 1 := rfl
    rw [h1, h0, partialDeriv_add 0 (by fun_prop) (by fun_prop), partialDeriv_coord_self,
      partialDeriv_const_mul, partialDeriv_mul 0 (by fun_prop) (by fun_prop),
      partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1),
      partialDeriv_mul 0 (by fun_prop) (by fun_prop), partialDeriv_coord_self,
      partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp [Φ, G]; ring

end Witnesses

end PaperLib.Dynamics
