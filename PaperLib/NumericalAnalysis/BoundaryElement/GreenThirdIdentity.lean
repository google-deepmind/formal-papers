module

public import PaperLib.NumericalAnalysis.BoundaryElement.PlanarKernel
public import TauCeti.Analysis.Green.Jordan

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam

/-!
# Planar Green's Third Identity and Complex Layer-Potential Recurrences

Layer 3 infrastructure establishing Planar Green's Third Identity on bounded Jordan domains
enclosed by simple closed absolutely continuous curves, its isometric Euclidean bridge to
`BoundaryElement.singleLayerKernel` and `BoundaryElement.doubleLayerKernel`, and the
Helsing–Ojala complex layer-potential identities and $O(1)$-per-degree contour recurrences for
monomial Cauchy and logarithmic layer potentials.

## Main declarations

* **Euclidean–complex linear isometry and Green boundary flux**:
  `BoundaryElement.toComplexLinearIsometryEquiv`,
  `BoundaryElement.curveSpeed_smul_outerUnitNormalParam`,
  `BoundaryElement.greenBoundaryFlux`,
  `BoundaryElement.greenBoundaryFlux_eq_fderiv_neg_I_mul`,
  `BoundaryElement.greenBoundaryFlux_toComplex_eq`.
* **Planar Green's Third Identity on simple closed AC Jordan domains**:
  `BoundaryElement.integrableOn_planarNewtonianKernel_mul_laplacian`,
  `BoundaryElement.intervalIntegrable_greenBoundaryFlux`,
  `BoundaryElement.green_third_identity_jordan`.
* **Helsing–Ojala complex layer-potential kernel identities**:
  `BoundaryElement.doubleLayerKernel_clockwiseRot2D_eq_re_div`,
  `BoundaryElement.doubleLayerKernel_mul_speed_eq_re_div`,
  `BoundaryElement.intervalIntegral_doubleLayerKernel_eq_neg_re`,
  `BoundaryElement.singleLayerKernel_eq_neg_re_log`,
  `BoundaryElement.intervalIntegral_neg_singleLayerKernel_eq_re`.
* **Monomial Cauchy and logarithmic contour recurrences**:
  `BoundaryElement.monomialCauchyContour`,
  `BoundaryElement.monomialCauchyContour_zero_eq_log_sub`,
  `BoundaryElement.monomialCauchyContour_zero_eq_log_sub_of_contDiffOn`,
  `BoundaryElement.monomialCauchyContour_succ`,
  `BoundaryElement.monomialCauchyContour_succ_of_contDiffOn`,
  `BoundaryElement.monomialCauchyContour_eq_binomial_sum`,
  `BoundaryElement.monomialLogContour`,
  `BoundaryElement.monomialLogContour_eq`,
  `BoundaryElement.monomialLogContour_complexLog_eq`,
  `BoundaryElement.monomialLogContour_complexLog_eq_of_contDiffOn`.
* **Non-vacuity witnesses**:
  `BoundaryElement.green_third_identity_unitCircle_zero`,
  `BoundaryElement.green_third_identity_unitCircle_two`,
  `BoundaryElement.integral_greenBoundaryFlux_const_one_unitCircle_zero`,
  `BoundaryElement.integral_greenBoundaryFlux_const_one_unitCircle_two`,
  `BoundaryElement.monomialCauchyContour_unitSegment_neg_one_zero`,
  `BoundaryElement.monomialCauchyContour_unitSegment_neg_one_one`,
  `BoundaryElement.monomialLogContour_unitSegment_neg_one_zero`.

## References

* Zewen Shen, Kirill Serkh, *Rapid evaluation of Newtonian potentials on planar domains*,
  arXiv:2208.10443 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace BoundaryElement

/-! ### Section 1: Bundled Euclidean–Complex Isometry and Normal-Speed Factorization -/

section IsometricBridge

/-- Bundled `ℝ`-linear isometric equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` whose forward
map is `BoundaryElement.toComplex`. -/
noncomputable def toComplexLinearIsometryEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun := toComplex
  invFun z := !₂[z.re, z.im]
  map_add' := toComplex_add
  map_smul' := toComplex_smul
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' := norm_toComplex

/-- Definitional forward evaluation of `BoundaryElement.toComplexLinearIsometryEquiv`. -/
theorem toComplexLinearIsometryEquiv_def (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexLinearIsometryEquiv x = toComplex x := rfl

@[simp, grind =]
theorem toComplexLinearIsometryEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexLinearIsometryEquiv x = toComplex x := rfl

@[simp, grind =]
theorem toComplexLinearIsometryEquiv_symm_apply_zero (z : ℂ) :
    toComplexLinearIsometryEquiv.symm z 0 = z.re := rfl

@[simp, grind =]
theorem toComplexLinearIsometryEquiv_symm_apply_one (z : ℂ) :
    toComplexLinearIsometryEquiv.symm z 1 = z.im := rfl

@[simp, grind =]
theorem toComplex_symm_apply (z : ℂ) :
    toComplex (toComplexLinearIsometryEquiv.symm z) = z :=
  toComplexLinearIsometryEquiv.apply_symm_apply z

@[simp, grind =]
theorem symm_toComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexLinearIsometryEquiv.symm (toComplex x) = x :=
  toComplexLinearIsometryEquiv.symm_apply_apply x

/-- Unconditional derivative commutation for `BoundaryElement.toComplex`:
`(toComplex ∘ γ)'(t) = toComplex (γ'(t))` for every curve `γ` and parameter `t`, including
non-differentiable points where both sides evaluate to `0`. -/
theorem deriv_toComplex_comp (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (toComplex ∘ γ) t = toComplex (deriv γ t) := by
  let e := toComplexLinearIsometryEquiv.toContinuousLinearEquiv
  by_cases hd : DifferentiableAt ℝ γ t
  · exact (((e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt).deriv)
  · have hd' : ¬ DifferentiableAt ℝ (toComplex ∘ γ) t := fun h ↦ by
      have hback := (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).differentiableAt.comp t h
      have heq : (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ (toComplex ∘ γ) = γ :=
        funext fun s ↦ symm_toComplex_apply (γ s)
      exact hd (heq ▸ hback)
    rw [deriv_zero_of_not_differentiableAt hd', deriv_zero_of_not_differentiableAt hd,
      toComplex_zero]

/-- Unconditional Fréchet-derivative bridge for scalar functions pulled back along
`toComplexLinearIsometryEquiv.symm`, valid even where `φ` is not differentiable. -/
theorem fderiv_comp_toComplex_symm
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (y v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (φ ∘ toComplexLinearIsometryEquiv.symm) (toComplex y) (toComplex v) =
      fderiv ℝ φ y v := by
  let e := toComplexLinearIsometryEquiv.toContinuousLinearEquiv
  by_cases hd : DifferentiableAt ℝ φ y
  · have hd_ey : HasFDerivAt φ (fderiv ℝ φ y) (e.symm (e y)) := by
      rw [e.symm_apply_apply]
      exact hd.hasFDerivAt
    have h1 : HasFDerivAt (φ ∘ e.symm)
        ((fderiv ℝ φ y).comp (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (e y) :=
      hd_ey.comp (e y) (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt
    have heq : fderiv ℝ (φ ∘ toComplexLinearIsometryEquiv.symm) (toComplex y) =
        (fderiv ℝ φ y).comp (e.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)) := h1.fderiv
    rw [heq, ContinuousLinearMap.comp_apply]
    exact congrArg (fderiv ℝ φ y) (symm_toComplex_apply v)
  · have hd' : ¬ DifferentiableAt ℝ (φ ∘ toComplexLinearIsometryEquiv.symm) (toComplex y) :=
      fun h ↦ by
        have hback := h.comp y (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).differentiableAt
        have heq : (φ ∘ toComplexLinearIsometryEquiv.symm) ∘
            (e : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) = φ :=
          funext fun w ↦ congrArg φ (symm_toComplex_apply w)
        exact hd (heq ▸ hback)
    rw [fderiv_zero_of_not_differentiableAt hd', fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- Clockwise $90^\circ$ rotation on `EuclideanSpace ℝ (Fin 2)` corresponds to multiplication by
`-Complex.I` under `BoundaryElement.toComplex`. -/
theorem toComplex_clockwiseRot2D (v : EuclideanSpace ℝ (Fin 2)) :
    toComplex (clockwiseRot2D v) = -Complex.I * toComplex v := by
  apply Complex.ext <;> simp

/-- Scaling the outer unit normal by the curve speed recovers `clockwiseRot2D` unconditionally,
including at stationary points `γDeriv t = 0` where `0 • 0 = 0 = clockwiseRot2D 0`. -/
theorem curveSpeed_smul_outerUnitNormalParam
    (γDeriv : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    curveSpeed γDeriv t • outerUnitNormalParam γDeriv t = clockwiseRot2D (γDeriv t) := by
  rw [curveSpeed_def, outerUnitNormalParam_def, smul_smul]
  rcases eq_or_ne (γDeriv t) 0 with h0 | hne
  · rw [h0, norm_zero, zero_mul, zero_smul]
    ext i
    fin_cases i <;> simp
  · rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne), one_smul]

end IsometricBridge

/-! ### Section 2: Planar Green's Third Identity on Simple Closed AC Jordan Domains -/

section GreenThirdIdentity

/-- The unnormalized boundary Green flux integrand
`(G(x - γ t) * ∇φ(γ t) - φ(γ t) * ∇_w[G(x - w)](γ t)) · ((deriv γ t).im, -(deriv γ t).re)`
for `φ : ℂ → ℝ`, a curve `γ : ℝ → ℂ`, evaluation point `x : ℂ`, and parameter `t : ℝ`, where
`G = TauCeti.planarNewtonianKernel`. -/
noncomputable def greenBoundaryFlux (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) : ℝ :=
  (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) 1 -
      φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) 1) *
    (deriv γ t).im -
  (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) Complex.I -
      φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) Complex.I) *
    (deriv γ t).re

/-- Definitional expansion of `BoundaryElement.greenBoundaryFlux`. -/
theorem greenBoundaryFlux_def (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    greenBoundaryFlux φ γ x t =
      (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) 1 -
          φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) 1) *
        (deriv γ t).im -
      (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) Complex.I -
          φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) Complex.I) *
        (deriv γ t).re := rfl

@[simp, grind =]
theorem greenBoundaryFlux_apply (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    greenBoundaryFlux φ γ x t =
      (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) 1 -
          φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) 1) *
        (deriv γ t).im -
      (TauCeti.planarNewtonianKernel (x - γ t) * fderiv ℝ φ (γ t) Complex.I -
          φ (γ t) * fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t) Complex.I) *
        (deriv γ t).re := rfl

private lemma clm_apply_neg_I_mul (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    L (-Complex.I * w) = L 1 * w.im - L Complex.I * w.re := by
  have hw : -Complex.I * w = w.im • (1 : ℂ) - w.re • Complex.I := by apply Complex.ext <;> simp
  rw [hw, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Directional Fréchet-derivative form of `BoundaryElement.greenBoundaryFlux` along the
clockwise-rotated tangent `-Complex.I * deriv γ t`. -/
theorem greenBoundaryFlux_eq_fderiv_neg_I_mul
    (φ : ℂ → ℝ) (γ : ℝ → ℂ) (x : ℂ) (t : ℝ) :
    greenBoundaryFlux φ γ x t =
      TauCeti.planarNewtonianKernel (x - γ t) *
          fderiv ℝ φ (γ t) (-Complex.I * deriv γ t) -
        φ (γ t) *
          fderiv ℝ (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) (γ t)
            (-Complex.I * deriv γ t) := by
  rw [greenBoundaryFlux_def, clm_apply_neg_I_mul, clm_apply_neg_I_mul]
  ring

/-- Euclidean bridge expressing `BoundaryElement.greenBoundaryFlux` under
`BoundaryElement.toComplex` in terms of `singleLayerKernel`, `doubleLayerKernel`,
`outerUnitNormalParam`, and `curveSpeed` (valid unconditionally, including at stationary points
`deriv γ_E t = 0` and on the diagonal `x = γ_E t`). -/
theorem greenBoundaryFlux_toComplex_eq
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (γ_E : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    greenBoundaryFlux (φ ∘ toComplexLinearIsometryEquiv.symm) (toComplex ∘ γ_E) (toComplex x) t =
      (singleLayerKernel x (γ_E t) *
          fderiv ℝ φ (γ_E t) (outerUnitNormalParam (deriv γ_E) t) -
        φ (γ_E t) *
          doubleLayerKernel x (γ_E t) (outerUnitNormalParam (deriv γ_E) t)) *
        curveSpeed (deriv γ_E) t := by
  rw [greenBoundaryFlux_eq_fderiv_neg_I_mul]
  have hrot : -Complex.I * deriv (toComplex ∘ γ_E) t =
      curveSpeed (deriv γ_E) t • toComplex (outerUnitNormalParam (deriv γ_E) t) := by
    rw [deriv_toComplex_comp, ← toComplex_clockwiseRot2D, ← curveSpeed_smul_outerUnitNormalParam,
      toComplex_smul]
  rw [hrot, Function.comp_apply, Function.comp_apply, symm_toComplex_apply,
    ← singleLayerKernel_eq_planarNewtonianKernel, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    fderiv_comp_toComplex_symm, ← doubleLayerKernel_eq_fderiv_planarNewtonianKernel]
  ring

private noncomputable abbrev greenFluxX (φ ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ψ z * fderiv ℝ φ z 1 - φ z * fderiv ℝ ψ z 1

private noncomputable abbrev greenFluxY (φ ψ : ℂ → ℝ) (z : ℂ) : ℝ :=
  ψ z * fderiv ℝ φ z Complex.I - φ z * fderiv ℝ ψ z Complex.I

private lemma contDiffAt_greenFlux_coord {φ ψ : ℂ → ℝ} {z : ℂ} (v : ℂ)
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    ContDiffAt ℝ 1 (fun w ↦ ψ w * fderiv ℝ φ w v - φ w * fderiv ℝ ψ w v) z := by
  have hφ' : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ φ w v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hφ.fderiv_right (m := 1) (by norm_num))
  have hψ' : ContDiffAt ℝ 1 (fun w ↦ fderiv ℝ ψ w v) z :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp z
      (hψ.fderiv_right (m := 1) (by norm_num))
  exact ((hψ.of_le (by norm_num)).mul hφ').sub ((hφ.of_le (by norm_num)).mul hψ')

private lemma fderiv_greenFlux_coord {φ ψ : ℂ → ℝ} {z : ℂ} (v : ℂ)
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    fderiv ℝ (fun w ↦ ψ w * fderiv ℝ φ w v - φ w * fderiv ℝ ψ w v) z v =
      ψ z * fderiv ℝ (fun w ↦ fderiv ℝ φ w v) z v -
        φ z * fderiv ℝ (fun w ↦ fderiv ℝ ψ w v) z v := by
  have hdφ : DifferentiableAt ℝ φ z := hφ.differentiableAt (by norm_num)
  have hdψ : DifferentiableAt ℝ ψ z := hψ.differentiableAt (by norm_num)
  have hdφ' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w v) z :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have hdψ' : DifferentiableAt ℝ (fun w ↦ fderiv ℝ ψ w v) z :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const v)
  have h1 := ((hdψ.hasFDerivAt.mul hdφ'.hasFDerivAt).sub
    (hdφ.hasFDerivAt.mul hdψ'.hasFDerivAt)).fderiv
  change fderiv ℝ ((ψ * fun w ↦ fderiv ℝ φ w v) - φ * fun w ↦ fderiv ℝ ψ w v) z v = _
  rw [h1]
  simp only [FunLike.coe_sub, Pi.sub_apply, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma div_greenFlux_eq {φ ψ : ℂ → ℝ} {z : ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (hψ : ContDiffAt ℝ 2 ψ z) :
    fderiv ℝ (greenFluxX φ ψ) z 1 + fderiv ℝ (greenFluxY φ ψ) z Complex.I =
      ψ z * Laplacian.laplacian φ z - φ z * Laplacian.laplacian ψ z := by
  have hdφ1 : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdψ1 : DifferentiableAt ℝ (fderiv ℝ ψ) z :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_greenFlux_coord 1 hφ hψ, fderiv_greenFlux_coord Complex.I hφ hψ,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdφ1,
    TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdψ1]
  ring

private lemma contDiffAt_planarNewtonianKernel_x_sub {x z : ℂ} (hz : z ≠ x) :
    ContDiffAt ℝ 2 (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) z := by
  have hfun : (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) =
      fun w ↦ TauCeti.planarNewtonianKernel (w - x) :=
    funext fun w ↦ TauCeti.planarNewtonianKernel_sub_comm x w
  rw [hfun]
  exact TauCeti.contDiffAt_planarNewtonianKernel_sub hz

private lemma laplacian_planarNewtonianKernel_x_sub {x z : ℂ} (_hz : z ≠ x) :
    Laplacian.laplacian (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) z = 0 := by
  have hfun : (fun w ↦ TauCeti.planarNewtonianKernel (x - w)) =
      fun w ↦ TauCeti.planarNewtonianKernel (w - x) :=
    funext fun w ↦ TauCeti.planarNewtonianKernel_sub_comm x w
  rw [hfun]
  exact TauCeti.laplacian_planarNewtonianKernel_sub

/-- Smooth radial cutoff localization of `φ` near an interior point `x ∈ D ⊆ U`, evaluating its
fundamental-solution integral against `G(x - ·)` to `-φ x`. -/
private lemma cutoff_fundamental_solution_on_domain
    {U D : Set ℂ} {φ : ℂ → ℝ} {x : ℂ} {R : ℝ}
    (hU : IsOpen U) (hDU : D ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hxD : x ∈ D) (hR : 0 < R) (hclosedBallD : Metric.closedBall x R ⊆ D) :
    let c : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
    let φ₁ : ℂ → ℝ := U.indicator fun z ↦ c z * φ z
    ContDiff ℝ 2 φ₁ ∧
      IntegrableOn
        (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ₁ z) D ∧
      (∫ z in D, TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ₁ z) = -φ x := by
  intro c φ₁
  have hclosedBallU : Metric.closedBall x R ⊆ U := hclosedBallD.trans hDU
  have hφ₁_contDiff : ContDiff ℝ 2 φ₁ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzU : z ∈ U
    · have hev : φ₁ =ᶠ[𝓝 z] fun w ↦ c w * φ w := by
        filter_upwards [hU.mem_nhds hzU] with w hw
        exact Set.indicator_of_mem hw _
      exact (c.contDiffAt.mul (hφ.contDiffAt (hU.mem_nhds hzU))).congr_of_eventuallyEq hev
    · have hz_not_cb : z ∉ Metric.closedBall x R := fun hcb ↦ hzU (hclosedBallU hcb)
      have hev : φ₁ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_not_cb] with w hw
        have hcz : c w = 0 := c.zero_of_le_dist (le_of_lt (by
          simpa [Metric.mem_closedBall, not_le] using hw))
        simp [φ₁, hcz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hφ₁_supp_sub : Function.support φ₁ ⊆ Metric.closedBall x R := by
    intro z hz
    by_contra hnot
    have hcz : c z = 0 := c.zero_of_le_dist (le_of_lt (by
      simpa [Metric.mem_closedBall, not_le] using hnot))
    exact hz (by simp [φ₁, hcz])
  have hφ₁_compact : HasCompactSupport φ₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x R) hφ₁_supp_sub
  have hφ₁_int_all : Integrable fun z ↦
      TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ₁ z := by
    refine (TauCeti.integrable_laplacian_mul_planarNewtonianKernel_sub
      hφ₁_contDiff hφ₁_compact x).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [mul_comm, TauCeti.planarNewtonianKernel_sub_comm]
  refine ⟨hφ₁_contDiff, hφ₁_int_all.integrableOn, ?_⟩
  have htsupp_lap : tsupport (Laplacian.laplacian φ₁) ⊆ D :=
    (TauCeti.tsupport_laplacian_subset φ₁).trans
      ((Metric.isClosed_closedBall.closure_subset_iff.mpr hφ₁_supp_sub).trans hclosedBallD)
  have hset_eq :
      (∫ z in D, TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ₁ z) =
        ∫ z, Laplacian.laplacian φ₁ z * TauCeti.planarNewtonianKernel (z - x) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hzD ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hzD (htsupp_lap hmem), mul_zero]]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      dsimp only
      rw [mul_comm, TauCeti.planarNewtonianKernel_sub_comm])
  have hcx : c x = 1 := c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le)
  rw [hset_eq,
    TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub hφ₁_contDiff hφ₁_compact x]
  simp [φ₁, Set.indicator_of_mem (hDU hxD), hcx]

/-- Interior case (`x ∈ filledHull C \ C`) of Planar Green's Third Identity via cutoff
decomposition `φ = φ₁ + φ₂`. -/
private lemma green_third_identity_jordan_interior
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U)
    (hxD : x ∈ TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :
    IntervalIntegrable (greenBoundaryFlux φ γ x) volume a b ∧
      IntegrableOn (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z)
        (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
          TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z) =
        -φ x + (TauCeti.Contour.jordanSign γ a b : ℝ) *
          ∫ t in a..b, greenBoundaryFlux φ γ x t := by
  set C := γ '' uIcc a b
  set D := TauCeti.filledHull C \ C
  set σ : ℝ := (TauCeti.Contour.jordanSign γ a b : ℝ)
  set ψ : ℂ → ℝ := fun w ↦ TauCeti.planarNewtonianKernel (x - w)
  have hD_open : IsOpen D :=
    (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  have hDU : D ⊆ U := sdiff_subset.trans hregion
  have hσsq : σ * σ = 1 := by
    rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
  obtain ⟨ε, hε, hballD⟩ := Metric.isOpen_iff.mp hD_open x hxD
  set R := ε / 2
  have hR : 0 < R := half_pos hε
  have hclosedBallD : Metric.closedBall x R ⊆ D :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hballD
  let c : ContDiffBump x := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  let φ₁ : ℂ → ℝ := U.indicator fun z ↦ c z * φ z
  let φ₂ : ℂ → ℝ := fun z ↦ (1 - c z) * φ z
  obtain ⟨hφ₁_contDiff, hφ₁_intD, hφ₁_val⟩ :=
    cutoff_fundamental_solution_on_domain hU hDU hφ hxD hR hclosedBallD
  have hφ₂_zero_ball : ∀ w ∈ Metric.ball x (R / 2), φ₂ w = 0 := fun w hw ↦ by
    simp [φ₂, c.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
  have hX₂Y₂_zero_ball : ∀ z ∈ Metric.ball x (R / 2),
      greenFluxX φ₂ ψ z = 0 ∧ greenFluxY φ₂ ψ z = 0 := fun z hz ↦ by
    have hev0 : φ₂ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) hφ₂_zero_ball
    have hfd0 : fderiv ℝ φ₂ z = 0 := by rw [hev0.fderiv_eq]; simp
    simp [greenFluxX, greenFluxY, hfd0, hφ₂_zero_ball z hz]
  have hφ₂_contDiffAt : ∀ {z : ℂ}, z ∈ U → ContDiffAt ℝ 2 φ₂ z := fun {z} hzU ↦
    (contDiffAt_const.sub c.contDiffAt).mul (hφ.contDiffAt (hU.mem_nhds hzU))
  have hX₂_contDiffOn : ContDiffOn ℝ 1 (greenFluxX φ₂ ψ) U := fun z hzU ↦ by
    by_cases hzx : z = x
    · subst hzx
      exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.rIn_pos))
          fun w hw ↦ (hX₂Y₂_zero_ball w hw).1)).contDiffWithinAt
    · exact (contDiffAt_greenFlux_coord 1 (hφ₂_contDiffAt hzU)
        (contDiffAt_planarNewtonianKernel_x_sub hzx)).contDiffWithinAt
  have hY₂_contDiffOn : ContDiffOn ℝ 1 (greenFluxY φ₂ ψ) U := fun z hzU ↦ by
    by_cases hzx : z = x
    · subst hzx
      exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.rIn_pos))
          fun w hw ↦ (hX₂Y₂_zero_ball w hw).2)).contDiffWithinAt
    · exact (contDiffAt_greenFlux_coord Complex.I (hφ₂_contDiffAt hzU)
        (contDiffAt_planarNewtonianKernel_x_sub hzx)).contDiffWithinAt
  have hdiv₂ : ∀ z ∈ D,
      fderiv ℝ (greenFluxX φ₂ ψ) z 1 + fderiv ℝ (greenFluxY φ₂ ψ) z Complex.I =
        ψ z * Laplacian.laplacian φ₂ z := fun z hzD ↦ by
    by_cases hzx : z = x
    · subst hzx
      have hnhds : Metric.ball z (R / 2) ∈ 𝓝 z :=
        Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self c.rIn_pos)
      have hevX : greenFluxX φ₂ ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset hnhds fun w hw ↦ (hX₂Y₂_zero_ball w hw).1
      have hevY : greenFluxY φ₂ ψ =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset hnhds fun w hw ↦ (hX₂Y₂_zero_ball w hw).2
      have hlap0 : Laplacian.laplacian φ₂ z = 0 := by
        simpa using (InnerProductSpace.laplacian_congr_nhds
          (Filter.mem_of_superset hnhds hφ₂_zero_ball)).self_of_nhds
      rw [hevX.fderiv_eq, hevY.fderiv_eq, hlap0]
      simp
    · rw [div_greenFlux_eq (hφ₂_contDiffAt (hDU hzD))
        (contDiffAt_planarNewtonianKernel_x_sub hzx),
        laplacian_planarNewtonianKernel_x_sub hzx, mul_zero, sub_zero]
  have hgreen₂ := TauCeti.Green.green_ac_flux_jordan
    hab hγ hclosed hinj hU hregion hX₂_contDiffOn hY₂_contDiffOn
  have hbdy_eq : EqOn (greenBoundaryFlux φ₂ γ x) (greenBoundaryFlux φ γ x) (uIcc a b) :=
    fun t ht ↦ by
      have hγt_not_cb : γ t ∉ Metric.closedBall x R := fun hcb ↦ (hclosedBallD hcb).2 ⟨t, ht, rfl⟩
      have hev_φ₂ : φ₂ =ᶠ[𝓝 (γ t)] φ := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hγt_not_cb] with w hw
        have hcw : c w = 0 := c.zero_of_le_dist (le_of_lt (by
          simpa [Metric.mem_closedBall, not_le] using hw))
        simp [φ₂, hcw]
      simp only [greenBoundaryFlux_def, hev_φ₂.self_of_nhds, hev_φ₂.fderiv_eq]
  have hφ₂_intD : IntegrableOn (fun z ↦ ψ z * Laplacian.laplacian φ₂ z) D :=
    hgreen₂.2.1.congr_fun hdiv₂ hD_meas
  have hφ₂_val : (∫ z in D, ψ z * Laplacian.laplacian φ₂ z) =
      σ * ∫ t in a..b, greenBoundaryFlux φ γ x t := by
    have hflux_eq : (∫ t in a..b, greenBoundaryFlux φ₂ γ x t) =
        σ * ∫ z in D, ψ z * Laplacian.laplacian φ₂ z := by
      have h := hgreen₂.2.2
      rw [setIntegral_congr_fun hD_meas hdiv₂] at h
      exact h
    calc (∫ z in D, ψ z * Laplacian.laplacian φ₂ z)
        = (σ * σ) * ∫ z in D, ψ z * Laplacian.laplacian φ₂ z := by rw [hσsq, one_mul]
      _ = σ * (σ * ∫ z in D, ψ z * Laplacian.laplacian φ₂ z) := mul_assoc _ _ _
      _ = σ * ∫ t in a..b, greenBoundaryFlux φ₂ γ x t := by rw [← hflux_eq]
      _ = σ * ∫ t in a..b, greenBoundaryFlux φ γ x t := by
        rw [intervalIntegral.integral_congr hbdy_eq]
  have hsum_D : ∀ z ∈ D,
      ψ z * Laplacian.laplacian φ₁ z + ψ z * Laplacian.laplacian φ₂ z =
        ψ z * Laplacian.laplacian φ z := fun z hzD ↦ by
    have hev_add : φ₁ + φ₂ =ᶠ[𝓝 z] φ := by
      filter_upwards [hU.mem_nhds (hDU hzD)] with w hw
      simp only [Pi.add_apply, φ₁, φ₂, Set.indicator_of_mem hw]
      ring
    have hlap_add : Laplacian.laplacian φ z =
        Laplacian.laplacian φ₁ z + Laplacian.laplacian φ₂ z := by
      rw [← (InnerProductSpace.laplacian_congr_nhds hev_add).self_of_nhds,
        hφ₁_contDiff.contDiffAt.laplacian_add (hφ₂_contDiffAt (hDU hzD))]
    rw [hlap_add, mul_add]
  refine ⟨hgreen₂.1.congr (hbdy_eq.mono uIoc_subset_uIcc),
    (hφ₁_intD.add hφ₂_intD).congr_fun hsum_D hD_meas, ?_⟩
  rw [← setIntegral_congr_fun hD_meas hsum_D, integral_add hφ₁_intD hφ₂_intD, hφ₁_val, hφ₂_val]

/-- Combined proof of boundary integrability, domain integrability, and Planar Green's Third
Identity on a simple closed absolutely continuous Jordan curve. -/
private theorem green_third_identity_jordan_combined
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    IntervalIntegrable (greenBoundaryFlux φ γ x) volume a b ∧
      IntegrableOn (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z)
        (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) ∧
      (∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
          TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z) =
        -(TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).indicator φ x +
          (TauCeti.Contour.jordanSign γ a b : ℝ) *
            ∫ t in a..b, greenBoundaryFlux φ γ x t := by
  set C := γ '' uIcc a b
  set D := TauCeti.filledHull C \ C
  by_cases hxF : x ∈ TauCeti.filledHull C
  · have hxD : x ∈ D := ⟨hxF, hx⟩
    rw [Set.indicator_of_mem hxD]
    exact green_third_identity_jordan_interior hab hγ hclosed hinj hU hregion hφ hxD
  · have hxD : x ∉ D := fun h ↦ hxF h.1
    set σ : ℝ := (TauCeti.Contour.jordanSign γ a b : ℝ)
    set ψ : ℂ → ℝ := fun w ↦ TauCeti.planarNewtonianKernel (x - w)
    have hD_meas : MeasurableSet D :=
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isClosed.isOpen_filledHull_sdiff
        |>.measurableSet
    have hσsq : σ * σ = 1 := by
      rcases hγ.jordanSign_eq_one_or_neg_one hab hclosed hinj with hσ | hσ <;> simp [σ, hσ]
    have hU' : IsOpen (U \ {x}) := hU.sdiff isClosed_singleton
    have hregion' : TauCeti.filledHull C ⊆ U \ {x} :=
      fun z hz ↦ ⟨hregion hz, fun hzx ↦ hxF (hzx ▸ hz)⟩
    have hX_contDiffOn : ContDiffOn ℝ 1 (greenFluxX φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_greenFlux_coord 1 (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarNewtonianKernel_x_sub hz.2)).contDiffWithinAt
    have hY_contDiffOn : ContDiffOn ℝ 1 (greenFluxY φ ψ) (U \ {x}) := fun z hz ↦
      (contDiffAt_greenFlux_coord Complex.I (hφ.contDiffAt (hU.mem_nhds hz.1))
        (contDiffAt_planarNewtonianKernel_x_sub hz.2)).contDiffWithinAt
    have hgreen := TauCeti.Green.green_ac_flux_jordan
      hab hγ hclosed hinj hU' hregion' hX_contDiffOn hY_contDiffOn
    have hdiv_D : ∀ z ∈ D,
        fderiv ℝ (greenFluxX φ ψ) z 1 + fderiv ℝ (greenFluxY φ ψ) z Complex.I =
          ψ z * Laplacian.laplacian φ z := fun z hzD ↦ by
      have hzU' : z ∈ U \ {x} := hregion' hzD.1
      rw [div_greenFlux_eq (hφ.contDiffAt (hU.mem_nhds hzU'.1))
        (contDiffAt_planarNewtonianKernel_x_sub hzU'.2),
        laplacian_planarNewtonianKernel_x_sub hzU'.2, mul_zero, sub_zero]
    refine ⟨hgreen.1, hgreen.2.1.congr_fun hdiv_D hD_meas, ?_⟩
    have hflux_eq : (∫ t in a..b, greenBoundaryFlux φ γ x t) =
        σ * ∫ z in D, ψ z * Laplacian.laplacian φ z := by
      have h := hgreen.2.2
      rw [setIntegral_congr_fun hD_meas hdiv_D] at h
      exact h
    rw [Set.indicator_of_notMem hxD, neg_zero, zero_add]
    calc (∫ z in D, ψ z * Laplacian.laplacian φ z)
        = (σ * σ) * ∫ z in D, ψ z * Laplacian.laplacian φ z := by rw [hσsq, one_mul]
      _ = σ * (σ * ∫ z in D, ψ z * Laplacian.laplacian φ z) := mul_assoc _ _ _
      _ = σ * ∫ t in a..b, greenBoundaryFlux φ γ x t := by rw [← hflux_eq]

/-- Domain integrability of `z ↦ G(x - z) * Δ φ z` over the bounded Jordan interior
`filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` of a simple closed absolutely continuous curve `γ`,
for any `φ` of class $C^2$ on an open neighborhood `U` of `filledHull (γ '' uIcc a b)` and any
`x ∉ γ '' uIcc a b` (both inside and outside `D`). -/
theorem integrableOn_planarNewtonianKernel_mul_laplacian
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    IntegrableOn
      (fun z ↦ TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z)
      (TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)) :=
  (green_third_identity_jordan_combined hab hγ hclosed hinj hU hregion hφ hx).2.1

/-- Interval integrability of `BoundaryElement.greenBoundaryFlux φ γ x` on `[a, b]` for a simple
closed absolutely continuous curve `γ`, `φ` of class $C^2$ on an open neighborhood `U` of
`filledHull (γ '' uIcc a b)`, and `x ∉ γ '' uIcc a b`. -/
theorem intervalIntegrable_greenBoundaryFlux
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    IntervalIntegrable (greenBoundaryFlux φ γ x) volume a b :=
  (green_third_identity_jordan_combined hab hγ hclosed hinj hU hregion hφ hx).1

/-- **Planar Green's Third Identity** on a bounded Jordan domain enclosed by a simple closed
absolutely continuous curve `γ : ℝ → ℂ` on `[a, b]` (`a < b`, `γ a = γ b`, `InjOn γ (Ico a b)`):
for any `φ : ℂ → ℝ` of class $C^2$ on an open neighborhood `U` of `filledHull (γ '' uIcc a b)` and
any `x ∉ γ '' uIcc a b`, the Newtonian volume potential of `Δ φ` over the bounded interior
`D = filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)` equals `-D.indicator φ x` plus
`jordanSign γ a b` times the boundary integral of `greenBoundaryFlux φ γ x`. -/
theorem green_third_identity_jordan
    {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ} {φ : ℂ → ℝ} {x : ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hclosed : γ a = γ b) (hinj : InjOn γ (Ico a b))
    (hU : IsOpen U) (hregion : TauCeti.filledHull (γ '' uIcc a b) ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) (hx : x ∉ γ '' uIcc a b) :
    (∫ z in TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b),
        TauCeti.planarNewtonianKernel (x - z) * Laplacian.laplacian φ z) =
      -(TauCeti.filledHull (γ '' uIcc a b) \ (γ '' uIcc a b)).indicator φ x +
        (TauCeti.Contour.jordanSign γ a b : ℝ) *
          ∫ t in a..b, greenBoundaryFlux φ γ x t :=
  (green_third_identity_jordan_combined hab hγ hclosed hinj hU hregion hφ hx).2.2

end GreenThirdIdentity

/-! ### Section 3: Helsing–Ojala Complex Layer-Potential Kernel Identities -/

section ComplexLayerKernels

/-- Complex Cauchy representation of the unnormalized 2D Laplace double-layer kernel
`doubleLayerKernel x y (clockwiseRot2D v)`:
`K(x, y, R(v)) = -Re((2π i)⁻¹ * (toComplex y - toComplex x)⁻¹ * toComplex v)`
for all `x, y, v : EuclideanSpace ℝ (Fin 2)` (including `x = y` and `v = 0`, where both sides are
`0`). -/
theorem doubleLayerKernel_clockwiseRot2D_eq_re_div
    (x y v : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerKernel x y (clockwiseRot2D v) =
      -((1 / (2 * Real.pi * Complex.I)) *
          (1 / (toComplex y - toComplex x) * toComplex v)).re := by
  rw [doubleLayerKernel_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, ← norm_toComplex_sub, norm_sub_rev, Complex.sq_norm]
  set z := toComplex y - toComplex x
  have hz_re : z.re = y 0 - x 0 := by simp [z]
  have hz_im : z.im = y 1 - x 1 := by simp [z]
  have hpiI : (1 / (2 * Real.pi * Complex.I) : ℂ) =
      -((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast
    field_simp [hpi, Complex.I_ne_zero]
    simp [Complex.I_sq]
  rw [hpiI, one_div z, Complex.inv_def]
  simp only [PiLp.sub_apply, star_trivial, clockwiseRot2D_apply_zero, clockwiseRot2D_apply_one,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    toComplex_re, toComplex_im, hz_re, hz_im]
  ring

/-- **Helsing–Ojala complex double-layer kernel identity**: for all
`x, y, v : EuclideanSpace ℝ (Fin 2)`, multiplying the outer-normal double-layer kernel by `‖v‖`
equals `-Re((2π i)⁻¹ * (1 / (toComplex y - toComplex x) * toComplex v))` (valid unconditionally,
including on the diagonal `x = y` and for `v = 0`). -/
theorem doubleLayerKernel_mul_speed_eq_re_div
    (x y v : EuclideanSpace ℝ (Fin 2)) :
    doubleLayerKernel x y (outerUnitNormalParam (fun _ ↦ v) 0) * ‖v‖ =
      -((1 / (2 * Real.pi * Complex.I)) *
          (1 / (toComplex y - toComplex x) * toComplex v)).re := by
  have hlhs :
      doubleLayerKernel x y (outerUnitNormalParam (fun _ ↦ v) 0) * ‖v‖ =
        doubleLayerKernel x y (clockwiseRot2D v) := by
    have hsmul := curveSpeed_smul_outerUnitNormalParam (fun _ ↦ v) 0
    rw [curveSpeed_def] at hsmul
    rw [← hsmul, doubleLayerKernel_def, doubleLayerKernel_def, inner_smul_right]
    ring
  rw [hlhs, doubleLayerKernel_clockwiseRot2D_eq_re_div]

/-- Interval-integral corollary of `doubleLayerKernel_mul_speed_eq_re_div` expressing the
parametrized double-layer potential with real density `φ` along `γ` as minus the real part of a
complex Cauchy-type contour integral. -/
theorem intervalIntegral_doubleLayerKernel_eq_neg_re
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hint : IntervalIntegrable
      (fun t ↦ ((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t))
      volume a b) :
    (∫ t in a..b,
        φ t * doubleLayerKernel x (γ t) (outerUnitNormalParam (deriv γ) t) *
          curveSpeed (deriv γ) t) =
      -((1 / (2 * Real.pi * Complex.I)) *
          ∫ t in a..b,
            ((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t)).re := by
  have hre_ofReal_mul (r : ℝ) (w : ℂ) : ((r : ℂ) * w).re = r * w.re := by simp
  have hpt : ∀ t : ℝ,
      φ t * doubleLayerKernel x (γ t) (outerUnitNormalParam (deriv γ) t) *
          curveSpeed (deriv γ) t =
        RCLike.re (-((1 / (2 * Real.pi * Complex.I)) *
          (((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t)))) := by
    intro t
    have hdl : doubleLayerKernel x (γ t) (outerUnitNormalParam (deriv γ) t) *
        curveSpeed (deriv γ) t =
      -((1 / (2 * Real.pi * Complex.I)) *
          (1 / (toComplex (γ t) - toComplex x) * toComplex (deriv γ t))).re := by
      rw [curveSpeed_def]
      exact doubleLayerKernel_mul_speed_eq_re_div x (γ t) (deriv γ t)
    have hmul :
        (1 / (2 * Real.pi * Complex.I)) *
            (((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t)) =
          (φ t : ℂ) * ((1 / (2 * Real.pi * Complex.I)) *
            (1 / (toComplex (γ t) - toComplex x) * toComplex (deriv γ t))) := by
      ring
    simp only [RCLike.re_eq_complex_re]
    rw [mul_assoc, hdl, hmul, Complex.neg_re, hre_ofReal_mul]
    ring
  simp_rw [hpt]
  have hint' : IntervalIntegrable
      (fun t ↦ -((1 / (2 * Real.pi * Complex.I)) *
        (((φ t : ℂ) / (toComplex (γ t) - toComplex x)) * toComplex (deriv γ t))))
      volume a b := (hint.const_mul (1 / (2 * Real.pi * Complex.I))).neg
  rw [intervalIntegral.intervalIntegral_re hint', intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul]
  rfl

/-- **Helsing–Ojala complex single-layer kernel identity**: for all
`x, y : EuclideanSpace ℝ (Fin 2)`, `singleLayerKernel x y` equals
`-(2π)⁻¹ * (Complex.log (toComplex y - toComplex x)).re` (including on the diagonal `x = y`, where
`Real.log 0 = 0` and `Complex.log 0 = 0`). -/
theorem singleLayerKernel_eq_neg_re_log (x y : EuclideanSpace ℝ (Fin 2)) :
    singleLayerKernel x y =
      -(1 / (2 * Real.pi)) * (Complex.log (toComplex y - toComplex x)).re := by
  rw [singleLayerKernel_def, Complex.log_re, norm_sub_rev, norm_toComplex_sub]

/-- Curve-integral corollary of `singleLayerKernel_eq_neg_re_log` rewriting the positive-logarithm
single-layer integral along a regular curve (`deriv γ t ≠ 0` on `uIcc a b`) as `(2π)⁻¹` times the
real part of a complex logarithmic contour integral against `toComplex (deriv γ t)`. -/
theorem intervalIntegral_neg_singleLayerKernel_eq_re
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ψ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hγ' : ∀ t ∈ uIcc a b, deriv γ t ≠ 0)
    (hint : IntervalIntegrable
      (fun t ↦ Complex.log (toComplex (γ t) - toComplex x) * ((ψ t * ‖deriv γ t‖ : ℝ) : ℂ))
      volume a b) :
    (∫ t in a..b, (-singleLayerKernel x (γ t)) * ψ t * ‖deriv γ t‖) =
      (1 / (2 * Real.pi)) *
        (∫ t in a..b,
          Complex.log (toComplex (γ t) - toComplex x) *
            (((ψ t * ‖deriv γ t‖ : ℝ) : ℂ) / toComplex (deriv γ t)) *
            toComplex (deriv γ t)).re := by
  have heq_c : EqOn
      (fun t ↦ Complex.log (toComplex (γ t) - toComplex x) *
        (((ψ t * ‖deriv γ t‖ : ℝ) : ℂ) / toComplex (deriv γ t)) * toComplex (deriv γ t))
      (fun t ↦ Complex.log (toComplex (γ t) - toComplex x) * ((ψ t * ‖deriv γ t‖ : ℝ) : ℂ))
      (uIcc a b) := fun t ht ↦ by
    have hne : toComplex (deriv γ t) ≠ 0 :=
      fun h0 ↦ hγ' t ht (toComplex_injective (h0.trans toComplex_zero.symm))
    dsimp only
    rw [mul_assoc, div_mul_cancel₀ _ hne]
  have hint_re :
      (∫ t in a..b,
        Complex.log (toComplex (γ t) - toComplex x) *
          (((ψ t * ‖deriv γ t‖ : ℝ) : ℂ) / toComplex (deriv γ t)) *
          toComplex (deriv γ t)).re =
      ∫ t in a..b,
        RCLike.re (Complex.log (toComplex (γ t) - toComplex x) *
          ((ψ t * ‖deriv γ t‖ : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_congr heq_c]
    exact (intervalIntegral.intervalIntegral_re hint).symm
  rw [hint_re, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [RCLike.re_eq_complex_re, singleLayerKernel_eq_neg_re_log, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

end ComplexLayerKernels

/-! ### Section 4: Monomial Cauchy and Logarithmic Contour Integral Recurrences -/

section MonomialContourRecurrences

/-- The monomial Cauchy contour integral
$I_k(\gamma, a, b; z) = \int_a^b \frac{\gamma(t)^k}{\gamma(t) - z}\,\gamma'(t)\,dt$
for $\gamma : \mathbb{R} \to \mathbb{C}$, endpoints $a, b \in \mathbb{R}$, target
$z \in \mathbb{C}$, and degree $k \in \mathbb{N}$. -/
noncomputable def monomialCauchyContour
    (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  ∫ t in a..b, (γ t) ^ k / (γ t - z) * deriv γ t

/-- Definitional expansion of `BoundaryElement.monomialCauchyContour`. -/
theorem monomialCauchyContour_def (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) (k : ℕ) :
    monomialCauchyContour γ a b z k =
      ∫ t in a..b, (γ t) ^ k / (γ t - z) * deriv γ t := rfl

@[simp, grind =]
theorem monomialCauchyContour_zero (γ : ℝ → ℂ) (a b : ℝ) (z : ℂ) :
    monomialCauchyContour γ a b z 0 = ∫ t in a..b, 1 / (γ t - z) * deriv γ t := by
  simp [monomialCauchyContour_def]

/-- The monomial logarithmic contour integral
$J_k(\gamma, L, a, b) = \int_a^b \gamma(t)^k L(t)\,\gamma'(t)\,dt$
for $\gamma, L : \mathbb{R} \to \mathbb{C}$, endpoints $a, b \in \mathbb{R}$, and degree
$k \in \mathbb{N}$. -/
noncomputable def monomialLogContour
    (γ L : ℝ → ℂ) (a b : ℝ) (k : ℕ) : ℂ :=
  ∫ t in a..b, (γ t) ^ k * L t * deriv γ t

/-- Definitional expansion of `BoundaryElement.monomialLogContour`. -/
theorem monomialLogContour_def (γ L : ℝ → ℂ) (a b : ℝ) (k : ℕ) :
    monomialLogContour γ L a b k =
      ∫ t in a..b, (γ t) ^ k * L t * deriv γ t := rfl

@[simp, grind =]
theorem monomialLogContour_zero (γ L : ℝ → ℂ) (a b : ℝ) :
    monomialLogContour γ L a b 0 = ∫ t in a..b, L t * deriv γ t := by
  simp [monomialLogContour_def]

private lemma curve_reg_of_contDiffOn {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (uIcc a b)) :
    ContinuousOn γ (uIcc a b) ∧
      (∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t) ∧
      IntervalIntegrable (deriv γ) volume a b := by
  refine ⟨hγ.continuousOn, fun t ht ↦ ?_, ?_⟩
  · exact ((hγ t (Ioo_subset_Icc_self ht)).contDiffAt
      (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
  · rcases eq_or_ne a b with rfl | hab
    · exact IntervalIntegrable.refl
    · have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (min_lt_max.mpr hab)
      have hint_w : IntervalIntegrable (derivWithin γ (uIcc a b)) volume a b :=
        (hγ.continuousOn_derivWithin hu le_rfl).intervalIntegrable
      have hae : derivWithin γ (uIcc a b) =ᶠ[ae (volume.restrict (uIoc a b))] deriv γ := by
        have hne_ae : ∀ᵐ t ∂volume.restrict (uIoc a b), t ≠ max a b :=
          ae_iff.mpr (measure_mono_null (fun t ht ↦ by simpa using ht)
            (measure_singleton (max a b)))
        filter_upwards [ae_restrict_mem measurableSet_uIoc, hne_ae] with t ht_ioc ht_ne
        exact derivWithin_of_mem_nhds (Icc_mem_nhds ht_ioc.1 (lt_of_le_of_ne ht_ioc.2 ht_ne))
      exact hint_w.congr_ae hae

private lemma hasDerivAt_complex_pow_div {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (m : ℕ) :
    HasDerivAt (fun s ↦ (g s) ^ (m + 1) / (m + 1 : ℂ)) ((g t) ^ m * g') t := by
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (g t) ^ m) (g t) := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (m + 1) (g t)
  have hC : HasDerivAt (fun w : ℂ ↦ w ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) ((g t) ^ m) (g t) := by
    have hdiv := hpow.div_const ((m + 1 : ℕ) : ℂ)
    rwa [mul_div_cancel_left₀ _ hm_ne] at hdiv
  have hR := hasDerivAt_iff_isLittleO_nhds_zero.mp
    (hC.complexToReal_fderiv.comp_hasDerivAt t hg)
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine hR.congr' (Filter.Eventually.of_forall fun h ↦ ?_) Filter.EventuallyEq.rfl
  simp [Function.comp_apply]

private lemma intervalIntegral_pow_mul_deriv
    {γ : ℝ → ℂ} {a b : ℝ} (z : ℂ) (m : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b) :
    ∫ t in a..b, (γ t - z) ^ m * deriv γ t =
      ((γ b - z) ^ (m + 1) - (γ a - z) ^ (m + 1)) / (m + 1 : ℂ) := by
  let F : ℝ → ℂ := fun t ↦ (γ t - z) ^ (m + 1) / (m + 1 : ℂ)
  have hF_cont : ContinuousOn F (uIcc a b) :=
    ((hγ.sub continuousOn_const).pow (m + 1)).div_const _
  have hF_deriv : ∀ t ∈ Ioo (min a b) (max a b),
      HasDerivAt F ((γ t - z) ^ m * deriv γ t) t :=
    fun t ht ↦ hasDerivAt_complex_pow_div ((hd t ht).hasDerivAt.sub_const z) m
  have hint_pow : IntervalIntegrable (fun t ↦ (γ t - z) ^ m * deriv γ t) volume a b :=
    hint.continuousOn_mul ((hγ.sub continuousOn_const).pow m)
  have hres := intervalIntegral.integral_eq_sub_of_hasDeriv_right hF_cont
    (fun t ht ↦ (hF_deriv t ht).hasDerivWithinAt) hint_pow
  simpa [F, sub_div] using hres

private lemma intervalIntegrable_monomialCauchy_integrand
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z) :
    IntervalIntegrable (fun t ↦ (γ t) ^ k / (γ t - z) * deriv γ t) volume a b :=
  hint.continuousOn_mul ((hγ.pow k).div (hγ.sub continuousOn_const)
    fun t ht ↦ sub_ne_zero.mpr (hz t ht))

/-- **Base case (`k = 0`) of `monomialCauchyContour`** when `γ t - z ∈ Complex.slitPlane` for all
`t ∈ uIcc a b`:
`monomialCauchyContour γ a b z 0 = Complex.log (γ b - z) - Complex.log (γ a - z)`. -/
theorem monomialCauchyContour_zero_eq_log_sub
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hslit : ∀ t ∈ uIcc a b, γ t - z ∈ Complex.slitPlane) :
    monomialCauchyContour γ a b z 0 = Complex.log (γ b - z) - Complex.log (γ a - z) := by
  let F : ℝ → ℂ := fun t ↦ Complex.log (γ t - z)
  have hsub : ContinuousOn (fun s ↦ γ s - z) (uIcc a b) := hγ.sub continuousOn_const
  have hF_cont : ContinuousOn F (uIcc a b) := fun t ht ↦
    ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun s ↦ γ s - z)
      (Complex.differentiableAt_log (hslit t ht)).continuousAt (hsub t ht)
  have hF_deriv : ∀ t ∈ Ioo (min a b) (max a b),
      HasDerivAt F (1 / (γ t - z) * deriv γ t) t := fun t ht ↦ by
    simpa [F, div_eq_mul_inv, mul_comm] using
      ((hd t ht).hasDerivAt.sub_const z).clog_real (hslit t (Ioo_subset_Icc_self ht))
  have hz : ∀ t ∈ uIcc a b, γ t ≠ z :=
    fun t ht ↦ sub_ne_zero.mp (Complex.slitPlane_ne_zero (hslit t ht))
  have hint0 := intervalIntegrable_monomialCauchy_integrand 0 hγ hint hz
  simp only [pow_zero] at hint0
  rw [monomialCauchyContour_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right hF_cont
    (fun t ht ↦ (hF_deriv t ht).hasDerivWithinAt) hint0

/-- Specialization of `monomialCauchyContour_zero_eq_log_sub` to curves satisfying
`ContDiffOn ℝ 1 γ (Set.uIcc a b)`. -/
theorem monomialCauchyContour_zero_eq_log_sub_of_contDiffOn
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ}
    (hγ : ContDiffOn ℝ 1 γ (uIcc a b))
    (hslit : ∀ t ∈ uIcc a b, γ t - z ∈ Complex.slitPlane) :
    monomialCauchyContour γ a b z 0 = Complex.log (γ b - z) - Complex.log (γ a - z) := by
  obtain ⟨hc, hd, hi⟩ := curve_reg_of_contDiffOn hγ
  exact monomialCauchyContour_zero_eq_log_sub hc hd hi hslit

/-- **One-step $O(1)$ recurrence for `monomialCauchyContour`** (`k ↦ k + 1`), valid for all
`k : ℕ` whenever `γ` avoids `z` on `uIcc a b` (with **no** slit-plane restriction):
`monomialCauchyContour γ a b z (k + 1) = z * monomialCauchyContour γ a b z k +
((γ b) ^ (k + 1) - (γ a) ^ (k + 1)) / (k + 1 : ℂ)`. -/
theorem monomialCauchyContour_succ
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z) :
    monomialCauchyContour γ a b z (k + 1) =
      z * monomialCauchyContour γ a b z k +
        ((γ b) ^ (k + 1) - (γ a) ^ (k + 1)) / (k + 1 : ℂ) := by
  have halg : EqOn
      (fun t ↦ (γ t) ^ (k + 1) / (γ t - z) * deriv γ t)
      (fun t ↦ z * ((γ t) ^ k / (γ t - z) * deriv γ t) + (γ t) ^ k * deriv γ t)
      (uIcc a b) := fun t ht ↦ by
    have hne : γ t - z ≠ 0 := sub_ne_zero.mpr (hz t ht)
    dsimp only
    field_simp [hne]
    ring
  have hint_k := intervalIntegrable_monomialCauchy_integrand k hγ hint hz
  have hint_pow : IntervalIntegrable (fun t ↦ (γ t) ^ k * deriv γ t) volume a b :=
    hint.continuousOn_mul (hγ.pow k)
  have hpow_val : ∫ t in a..b, (γ t) ^ k * deriv γ t =
      ((γ b) ^ (k + 1) - (γ a) ^ (k + 1)) / (k + 1 : ℂ) := by
    simpa only [sub_zero] using intervalIntegral_pow_mul_deriv 0 k hγ hd hint
  rw [monomialCauchyContour_def, intervalIntegral.integral_congr halg,
    intervalIntegral.integral_add (hint_k.const_mul z) hint_pow,
    intervalIntegral.integral_const_mul, ← monomialCauchyContour_def, hpow_val]

/-- Specialization of `monomialCauchyContour_succ` to curves satisfying
`ContDiffOn ℝ 1 γ (Set.uIcc a b)`. -/
theorem monomialCauchyContour_succ_of_contDiffOn
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContDiffOn ℝ 1 γ (uIcc a b))
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z) :
    monomialCauchyContour γ a b z (k + 1) =
      z * monomialCauchyContour γ a b z k +
        ((γ b) ^ (k + 1) - (γ a) ^ (k + 1)) / (k + 1 : ℂ) := by
  obtain ⟨hc, hd, hi⟩ := curve_reg_of_contDiffOn hγ
  exact monomialCauchyContour_succ k hc hd hi hz

private lemma intervalIntegral_sum_range {f : ℕ → ℝ → ℂ} {a b : ℝ} (n : ℕ)
    (hf : ∀ j ∈ Finset.range n, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ j ∈ Finset.range n, f j t) volume a b ∧
      (∫ t in a..b, ∑ j ∈ Finset.range n, f j t) =
        ∑ j ∈ Finset.range n, ∫ t in a..b, f j t := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hint_n, hval_n⟩ := ih fun j hj ↦
      hf j (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    have hn := hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simp_rw [Finset.sum_range_succ]
    exact ⟨hint_n.add hn, by rw [intervalIntegral.integral_add hint_n hn, hval_n]⟩

/-- **Shifted binomial expansion of `monomialCauchyContour`** around the target point `z` in terms
of `monomialCauchyContour γ a b z 0` and the shifted power integrals
`((γ b - z) ^ (j + 1) - (γ a - z) ^ (j + 1)) / (j + 1 : ℂ)`. -/
theorem monomialCauchyContour_eq_binomial_sum
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z) :
    monomialCauchyContour γ a b z k =
      z ^ k * monomialCauchyContour γ a b z 0 +
        ∑ j ∈ Finset.range k,
          (k.choose (j + 1) : ℂ) * z ^ (k - (j + 1)) *
            (((γ b - z) ^ (j + 1) - (γ a - z) ^ (j + 1)) / (j + 1 : ℂ)) := by
  have halg : EqOn
      (fun t ↦ (γ t) ^ k / (γ t - z) * deriv γ t)
      (fun t ↦ z ^ k * (1 / (γ t - z) * deriv γ t) +
        ∑ j ∈ Finset.range k,
          ((k.choose (j + 1) : ℂ) * z ^ (k - (j + 1))) * ((γ t - z) ^ j * deriv γ t))
      (uIcc a b) := fun t ht ↦ by
    have hne : γ t - z ≠ 0 := sub_ne_zero.mpr (hz t ht)
    dsimp only
    have hbinom : (γ t) ^ k =
        z ^ k + ∑ j ∈ Finset.range k,
          (k.choose (j + 1) : ℂ) * (γ t - z) ^ (j + 1) * z ^ (k - (j + 1)) := by
      have h1 : (γ t) ^ k = ((γ t - z) + z) ^ k := by rw [sub_add_cancel]
      rw [h1, add_pow, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, mul_one,
        add_comm]
      exact congrArg (z ^ k + ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hbinom, add_div, add_mul, Finset.sum_div, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ (γ t - z) j]
      field_simp [hne]
  have hint0 := intervalIntegrable_monomialCauchy_integrand 0 hγ hint hz
  simp only [pow_zero] at hint0
  have hint_sum : ∀ j ∈ Finset.range k,
      IntervalIntegrable
        (fun t ↦ ((k.choose (j + 1) : ℂ) * z ^ (k - (j + 1))) * ((γ t - z) ^ j * deriv γ t))
        volume a b := fun j _ ↦
    (hint.continuousOn_mul ((hγ.sub continuousOn_const).pow j)).const_mul _
  obtain ⟨hint_sum_fn, hsum_int_eq⟩ := intervalIntegral_sum_range k hint_sum
  rw [monomialCauchyContour_def, intervalIntegral.integral_congr halg,
    intervalIntegral.integral_add (hint0.const_mul (z ^ k)) hint_sum_fn,
    intervalIntegral.integral_const_mul, ← monomialCauchyContour_zero, hsum_int_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_mul_deriv z j hγ hd hint]

private lemma monomialLogContour_eq_of_interior_deriv
    {γ L : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hL_cont : ContinuousOn L (uIcc a b))
    (hL_deriv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt L (deriv γ t / (γ t - z)) t) :
    monomialLogContour γ L a b k =
      (((γ b) ^ (k + 1) * L b - (γ a) ^ (k + 1) * L a) -
        monomialCauchyContour γ a b z (k + 1)) / (k + 1 : ℂ) := by
  let v : ℝ → ℂ := fun t ↦ (γ t) ^ (k + 1) / (k + 1 : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (γ t) ^ k * deriv γ t
  let u' : ℝ → ℂ := fun t ↦ deriv γ t / (γ t - z)
  have hk_ne : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hv_cont : ContinuousOn v (uIcc a b) := (hγ.pow (k + 1)).div_const _
  have hv_deriv : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt v (v' t) t :=
    fun t ht ↦ hasDerivAt_complex_pow_div (hd t ht).hasDerivAt k
  have hu'_int : IntervalIntegrable u' volume a b := by
    have heq : u' = fun t ↦ (1 / (γ t - z)) * deriv γ t := funext fun _ ↦ by ring
    rw [heq]
    exact hint.continuousOn_mul
      (continuousOn_const.div (hγ.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hz t ht))
  have hv'_int : IntervalIntegrable v' volume a b := hint.continuousOn_mul (hγ.pow k)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hL_cont hv_cont hL_deriv hv_deriv hu'_int hv'_int
  have hlhs : (∫ t in a..b, L t * v' t) = monomialLogContour γ L a b k := by
    rw [monomialLogContour_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [v']; ring
  have hrhs_int : (∫ t in a..b, u' t * v t) =
      monomialCauchyContour γ a b z (k + 1) / (k + 1 : ℂ) := by
    have hpt : (fun t ↦ u' t * v t) =
        fun t ↦ (1 / (k + 1 : ℂ)) * ((γ t) ^ (k + 1) / (γ t - z) * deriv γ t) :=
      funext fun _ ↦ by dsimp only [u', v]; ring
    rw [hpt, intervalIntegral.integral_const_mul, ← monomialCauchyContour_def]
    ring
  rw [hlhs, hrhs_int] at hibp
  rw [hibp]
  dsimp only [v]
  field_simp [hk_ne]

/-- **Integration-by-parts reduction for `monomialLogContour`**: for any continuous logarithmic
branch `L` on `uIcc a b` satisfying `HasDerivWithinAt L (deriv γ t / (γ t - z)) (uIcc a b) t` for
all `t ∈ uIcc a b`, `monomialLogContour γ L a b k` reduces algebraically to endpoint values and
`monomialCauchyContour γ a b z (k + 1)`. -/
theorem monomialLogContour_eq
    {γ L : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hz : ∀ t ∈ uIcc a b, γ t ≠ z)
    (hL : ∀ t ∈ uIcc a b, HasDerivWithinAt L (deriv γ t / (γ t - z)) (uIcc a b) t) :
    monomialLogContour γ L a b k =
      (((γ b) ^ (k + 1) * L b - (γ a) ^ (k + 1) * L a) -
        monomialCauchyContour γ a b z (k + 1)) / (k + 1 : ℂ) :=
  monomialLogContour_eq_of_interior_deriv k hγ hd hint hz
    (fun t ht ↦ (hL t ht).continuousWithinAt)
    (fun t ht ↦ (hL t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))

/-- Specialization of `monomialLogContour_eq` to the principal branch
`L t = Complex.log (γ t - z)` when `γ t - z ∈ Complex.slitPlane` for all `t ∈ uIcc a b`. -/
theorem monomialLogContour_complexLog_eq
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContinuousOn γ (uIcc a b))
    (hd : ∀ t ∈ Ioo (min a b) (max a b), DifferentiableAt ℝ γ t)
    (hint : IntervalIntegrable (deriv γ) volume a b)
    (hslit : ∀ t ∈ uIcc a b, γ t - z ∈ Complex.slitPlane) :
    monomialLogContour γ (fun t ↦ Complex.log (γ t - z)) a b k =
      (((γ b) ^ (k + 1) * Complex.log (γ b - z) - (γ a) ^ (k + 1) * Complex.log (γ a - z)) -
        monomialCauchyContour γ a b z (k + 1)) / (k + 1 : ℂ) := by
  have hz : ∀ t ∈ uIcc a b, γ t ≠ z :=
    fun t ht ↦ sub_ne_zero.mp (Complex.slitPlane_ne_zero (hslit t ht))
  have hsub : ContinuousOn (fun s ↦ γ s - z) (uIcc a b) := hγ.sub continuousOn_const
  have hL_cont : ContinuousOn (fun t ↦ Complex.log (γ t - z)) (uIcc a b) := fun t ht ↦
    ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun s ↦ γ s - z)
      (Complex.differentiableAt_log (hslit t ht)).continuousAt (hsub t ht)
  have hL_deriv : ∀ t ∈ Ioo (min a b) (max a b),
      HasDerivAt (fun s ↦ Complex.log (γ s - z)) (deriv γ t / (γ t - z)) t := fun t ht ↦
    ((hd t ht).hasDerivAt.sub_const z).clog_real (hslit t (Ioo_subset_Icc_self ht))
  exact monomialLogContour_eq_of_interior_deriv k hγ hd hint hz hL_cont hL_deriv

/-- Specialization of `monomialLogContour_complexLog_eq` to curves satisfying
`ContDiffOn ℝ 1 γ (Set.uIcc a b)`. -/
theorem monomialLogContour_complexLog_eq_of_contDiffOn
    {γ : ℝ → ℂ} {a b : ℝ} {z : ℂ} (k : ℕ)
    (hγ : ContDiffOn ℝ 1 γ (uIcc a b))
    (hslit : ∀ t ∈ uIcc a b, γ t - z ∈ Complex.slitPlane) :
    monomialLogContour γ (fun t ↦ Complex.log (γ t - z)) a b k =
      (((γ b) ^ (k + 1) * Complex.log (γ b - z) - (γ a) ^ (k + 1) * Complex.log (γ a - z)) -
        monomialCauchyContour γ a b z (k + 1)) / (k + 1 : ℂ) := by
  obtain ⟨hc, hd, hi⟩ := curve_reg_of_contDiffOn hγ
  exact monomialLogContour_complexLog_eq k hc hd hi hslit

end MonomialContourRecurrences

/-! ### Section 5: Non-Vacuity Witnesses on the Unit Circle and Unit Segment -/

section Witnesses

private lemma toComplex_comp_unitCircleCurve_eq_circleMap_lineMap :
    toComplex ∘ unitCircleCurve = circleMap 0 1 ∘ AffineMap.lineMap (0 : ℝ) (2 * Real.pi) := by
  funext t
  have hlin : AffineMap.lineMap (0 : ℝ) (2 * Real.pi) t = 2 * Real.pi * t := by
    simp [AffineMap.lineMap_apply, mul_comm]
  apply Complex.ext
  · simp only [Function.comp_apply, toComplex_re, unitCircleCurve_apply_zero, hlin,
      circleMap_zero_re, one_mul]
  · simp only [Function.comp_apply, toComplex_im, unitCircleCurve_apply_one, hlin,
      circleMap_zero_im, one_mul]

private lemma ac_unitCircleCurve :
    AbsolutelyContinuousOnInterval (toComplex ∘ unitCircleCurve) 0 1 := by
  rw [toComplex_comp_unitCircleCurve_eq_circleMap_lineMap]
  exact TauCeti.absolutelyContinuousOnInterval_comp_lineMap_iff.mpr
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi))

private lemma image_unitCircleCurve_uIcc :
    (toComplex ∘ unitCircleCurve) '' uIcc 0 1 = Metric.sphere (0 : ℂ) 1 := by
  rw [uIcc_of_le zero_le_one]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, _, rfl⟩
    rw [toComplex_comp_unitCircleCurve_eq_circleMap_lineMap]
    exact circleMap_mem_sphere 0 zero_le_one _
  · intro z hz
    have hnorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
    set θ := toIcoMod Real.two_pi_pos 0 (Complex.arg z)
    have hθ_mem : θ ∈ Ico 0 (2 * Real.pi) := by
      simpa [θ, zero_add] using toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) (Complex.arg z)
    refine ⟨θ / (2 * Real.pi), ⟨div_nonneg hθ_mem.1 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).mpr hθ_mem.2.le⟩, ?_⟩
    rw [toComplex_comp_unitCircleCurve_eq_circleMap_lineMap, Function.comp_apply]
    have hmul : AffineMap.lineMap (0 : ℝ) (2 * Real.pi) (θ / (2 * Real.pi)) = θ := by
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_zero, add_zero, smul_eq_mul]
      exact div_mul_cancel₀ θ Real.two_pi_pos.ne'
    rw [hmul]
    obtain ⟨k, hk⟩ : ∃ k : ℤ, θ = Complex.arg z + k * (2 * Real.pi) :=
      ⟨-(toIcoDiv Real.two_pi_pos 0 (Complex.arg z)), by
        simp [θ, toIcoMod, zsmul_eq_mul, sub_eq_add_neg, neg_mul]⟩
    have hper : circleMap 0 1 θ = circleMap 0 1 (Complex.arg z) := by
      rw [hk]
      simpa [mul_comm (k : ℝ)] using (periodic_circleMap 0 1).int_mul k (Complex.arg z)
    rw [hper, circleMap, zero_add, Complex.ofReal_one, one_mul]
    have hexp := Complex.norm_mul_exp_arg_mul_I z
    rwa [hnorm, Complex.ofReal_one, one_mul] at hexp

private lemma filledHull_sdiff_unitCircleCurve :
    TauCeti.filledHull ((toComplex ∘ unitCircleCurve) '' uIcc 0 1) \
        ((toComplex ∘ unitCircleCurve) '' uIcc 0 1) =
      Metric.ball (0 : ℂ) 1 := by
  rw [image_unitCircleCurve_uIcc, TauCeti.filledHull_sphere (0 : ℂ) zero_le_one,
    Metric.closedBall_sdiff_sphere]

private lemma jordanSign_unitCircleCurve :
    TauCeti.Contour.jordanSign (toComplex ∘ unitCircleCurve) 0 1 = 1 := by
  rw [toComplex_comp_unitCircleCurve_eq_circleMap_lineMap,
    TauCeti.Contour.jordanSign_comp_lineMap (circleMap 0 1) 0 (2 * Real.pi),
    TauCeti.Contour.jordanSign_circleMap 0 one_ne_zero]

/-- **Interior witness (`x = 0`) for Planar Green's Third Identity on the unit disk**:
for every globally $C^2$ function `φ : ℂ → ℝ`, the Newtonian potential of `Δ φ` on `ball 0 1`
at `x = 0` equals `-φ 0` plus the boundary Green flux integral around `unitCircleCurve`. -/
theorem green_third_identity_unitCircle_zero {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∫ z in Metric.ball (0 : ℂ) 1,
        TauCeti.planarNewtonianKernel (-z) * Laplacian.laplacian φ z) =
      -φ 0 + ∫ t in (0 : ℝ)..1, greenBoundaryFlux φ (toComplex ∘ unitCircleCurve) 0 t := by
  have hclosed : (toComplex ∘ unitCircleCurve) 0 = (toComplex ∘ unitCircleCurve) 1 :=
    congrArg toComplex isClosedCurve_unitCircleCurve.endpoints_eq
  have hinj : InjOn (toComplex ∘ unitCircleCurve) (Ico 0 1) :=
    toComplex_injective.comp_injOn isClosedCurve_unitCircleCurve.injOn_Ico
  have hx : (0 : ℂ) ∉ (toComplex ∘ unitCircleCurve) '' uIcc 0 1 := by
    rw [image_unitCircleCurve_uIcc]
    simp
  have h := green_third_identity_jordan zero_lt_one ac_unitCircleCurve hclosed hinj
    isOpen_univ (subset_univ _) hφ.contDiffOn hx
  rw [filledHull_sdiff_unitCircleCurve, jordanSign_unitCircleCurve, Int.cast_one, one_mul,
    Set.indicator_of_mem (Metric.mem_ball_self zero_lt_one)] at h
  simpa only [zero_sub] using h

/-- **Exterior witness (`x = 2`) for Planar Green's Third Identity on the unit disk**:
for every globally $C^2$ function `φ : ℂ → ℝ`, the Newtonian potential of `Δ φ` on `ball 0 1`
at the exterior point `x = 2` equals the boundary Green flux integral around `unitCircleCurve`
(with zero point-evaluation jump). -/
theorem green_third_identity_unitCircle_two {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∫ z in Metric.ball (0 : ℂ) 1,
        TauCeti.planarNewtonianKernel (2 - z) * Laplacian.laplacian φ z) =
      ∫ t in (0 : ℝ)..1, greenBoundaryFlux φ (toComplex ∘ unitCircleCurve) 2 t := by
  have hclosed : (toComplex ∘ unitCircleCurve) 0 = (toComplex ∘ unitCircleCurve) 1 :=
    congrArg toComplex isClosedCurve_unitCircleCurve.endpoints_eq
  have hinj : InjOn (toComplex ∘ unitCircleCurve) (Ico 0 1) :=
    toComplex_injective.comp_injOn isClosedCurve_unitCircleCurve.injOn_Ico
  have hx : (2 : ℂ) ∉ (toComplex ∘ unitCircleCurve) '' uIcc 0 1 := by
    rw [image_unitCircleCurve_uIcc, Metric.mem_sphere, dist_zero_right]
    norm_num
  have hx_not_ball : (2 : ℂ) ∉ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    norm_num
  have h := green_third_identity_jordan zero_lt_one ac_unitCircleCurve hclosed hinj
    isOpen_univ (subset_univ _) hφ.contDiffOn hx
  rw [filledHull_sdiff_unitCircleCurve, jordanSign_unitCircleCurve, Int.cast_one, one_mul,
    Set.indicator_of_notMem hx_not_ball, neg_zero, zero_add] at h
  exact h

/-- Concrete Gauss-law interior evaluation witness: for `φ ≡ 1` at `x = 0` inside the unit circle,
the boundary Green flux integral equals `1`. -/
theorem integral_greenBoundaryFlux_const_one_unitCircle_zero :
    ∫ t in (0 : ℝ)..1,
      greenBoundaryFlux (fun _ ↦ (1 : ℝ)) (toComplex ∘ unitCircleCurve) 0 t = 1 := by
  have h := green_third_identity_unitCircle_zero (contDiff_const (c := (1 : ℝ)))
  simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, integral_zero] at h
  linarith

/-- Concrete Gauss-law exterior evaluation witness: for `φ ≡ 1` at `x = 2` outside the unit circle,
the boundary Green flux integral equals `0`. -/
theorem integral_greenBoundaryFlux_const_one_unitCircle_two :
    ∫ t in (0 : ℝ)..1,
      greenBoundaryFlux (fun _ ↦ (1 : ℝ)) (toComplex ∘ unitCircleCurve) 2 t = 0 := by
  have h := green_third_identity_unitCircle_two (contDiff_const (c := (1 : ℝ)))
  simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, integral_zero]
    using h.symm

private lemma toComplex_comp_unitSegmentCurve :
    toComplex ∘ unitSegmentCurve = fun t : ℝ ↦ (t : ℂ) := by
  funext t
  apply Complex.ext <;> simp

private lemma contDiffOn_unitSegmentCurve :
    ContDiffOn ℝ 1 (toComplex ∘ unitSegmentCurve) (uIcc 0 1) := by
  rw [toComplex_comp_unitSegmentCurve]
  exact Complex.ofRealCLM.contDiff.contDiffOn

private lemma slitPlane_unitSegmentCurve_neg_one :
    ∀ t ∈ uIcc (0 : ℝ) 1, (toComplex ∘ unitSegmentCurve) t - (-1 : ℂ) ∈ Complex.slitPlane := by
  rw [uIcc_of_le zero_le_one, toComplex_comp_unitSegmentCurve]
  intro t ht
  rw [Complex.mem_slitPlane_iff]
  left
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.one_re]
  linarith [ht.1]

/-- Concrete straight-segment witness (`k = 0`) on `[0, 1]` at `z = -1`:
`monomialCauchyContour (toComplex ∘ unitSegmentCurve) 0 1 (-1) 0 = Complex.log 2`. -/
theorem monomialCauchyContour_unitSegment_neg_one_zero :
    monomialCauchyContour (toComplex ∘ unitSegmentCurve) 0 1 (-1) 0 = Complex.log 2 := by
  rw [monomialCauchyContour_zero_eq_log_sub_of_contDiffOn contDiffOn_unitSegmentCurve
    slitPlane_unitSegmentCurve_neg_one, toComplex_comp_unitSegmentCurve]
  norm_num

/-- Concrete straight-segment witness (`k = 1`) on `[0, 1]` at `z = -1` verifying
`monomialCauchyContour_succ`:
`monomialCauchyContour (toComplex ∘ unitSegmentCurve) 0 1 (-1) 1 = 1 - Complex.log 2`. -/
theorem monomialCauchyContour_unitSegment_neg_one_one :
    monomialCauchyContour (toComplex ∘ unitSegmentCurve) 0 1 (-1) 1 = 1 - Complex.log 2 := by
  have hz : ∀ t ∈ uIcc (0 : ℝ) 1, (toComplex ∘ unitSegmentCurve) t ≠ (-1 : ℂ) :=
    fun t ht ↦ sub_ne_zero.mp (Complex.slitPlane_ne_zero (slitPlane_unitSegmentCurve_neg_one t ht))
  rw [monomialCauchyContour_succ_of_contDiffOn 0 contDiffOn_unitSegmentCurve hz,
    monomialCauchyContour_unitSegment_neg_one_zero, toComplex_comp_unitSegmentCurve]
  norm_num
  ring

/-- Concrete straight-segment witness (`k = 0`) on `[0, 1]` at `z = -1` verifying
`monomialLogContour_complexLog_eq`:
$\int_0^1 \log(t + 1)\,dt = 2\log 2 - 1$. -/
theorem monomialLogContour_unitSegment_neg_one_zero :
    monomialLogContour (toComplex ∘ unitSegmentCurve)
        (fun t ↦ Complex.log ((toComplex ∘ unitSegmentCurve) t - (-1))) 0 1 0 =
      2 * Complex.log 2 - 1 := by
  rw [monomialLogContour_complexLog_eq_of_contDiffOn 0 contDiffOn_unitSegmentCurve
    slitPlane_unitSegmentCurve_neg_one, monomialCauchyContour_unitSegment_neg_one_one,
    toComplex_comp_unitSegmentCurve]
  norm_num
  ring

end Witnesses

end BoundaryElement
