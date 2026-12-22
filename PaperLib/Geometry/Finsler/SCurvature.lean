module

public import PaperLib.Geometry.Finsler.Cartan
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Trace

import PaperLib.Geometry.Finsler.Duality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Volume-Parameterized $S$-Curvature, Spray Divergence, and Isotropic Curvature

Volume-form-parameterized distortion and $S$-curvature (`distortionWith`, `sCurvatureWith`),
geodesic interpretation along spray geodesics, the Chern--Shen coordinate divergence identity
`sCurvatureWith σ F x y = sprayDiv F x y - fderiv ℝ (log ∘ σ) x y`, equivalence with the second
vertical derivative of `sCurvatureWith` for `meanBerwaldCurvature`, Riemannian vanishing, and the
unconditional implication from isotropic $S$-curvature to isotropic $E$-curvature on
`EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Volume-parameterized distortion & $S$-curvature**: `distortionWith`, `distortionWith_def`,
  `distortionWith_apply`, `distortion_eq_distortionWith`, `IsMinkowskiNorm.distortionWith_eq_sub`,
  `IsMinkowskiNorm.distortionWith_smul_pos`,
  `IsMinkowskiNorm.fderiv_distortionWith_eq_cartanOneForm`, `sCurvatureWith`, `sCurvatureWith_def`,
  `sCurvatureWith_apply`, `sCurvature_eq_sCurvatureWith`,
  `IsSmoothFinslerMetricOn.sCurvatureWith_smul_pos`.
- **Spray divergence & geodesics**: `sprayDiv`, `sprayDiv_def`, `sprayDiv_apply`,
  `sprayDiv_eq_trace`, `IsSmoothFinslerMetricOn.contDiffOn_sprayDiv`,
  `IsSmoothFinslerMetricOn.isPosHomogeneousOn_sprayDiv`, `IsFinslerGeodesic`,
  `hasDerivAt_distortionWith_comp_geodesic`.
- **Chern--Shen divergence & mean Berwald identity**: `sCurvatureWith_eq_sprayDiv_sub`,
  `fderiv_fderiv_eq_inv_mul_angularTensor`, `meanBerwaldCurvature_eq_half_fderiv2_sprayDiv`,
  `meanBerwaldCurvature_eq_half_fderiv2_sCurvatureWith`.
- **Riemannian vanishing & isotropic curvature**: `fundamentalMatrix_riemannianNorm`,
  `isSmoothFinslerMetricOn_riemannianMetric`, `sCurvatureWith_riemannianMetric_eq_zero`,
  `sprayDiv_riemannianMetric`, `IsIsotropicECurvatureOn`, `IsIsotropicSCurvatureOn`,
  `IsIsotropicSCurvatureOn.isIsotropicECurvatureOn`.
- **Witnesses**: `sCurvatureWith_euclidean`, `sprayDiv_euclidean`,
  `isIsotropicSCurvatureOn_riemannianMetric`, `isIsotropicECurvatureOn_riemannianMetric`,
  `not_isotropicSCurvature_euclidean_exp`, `distortionWith_zero_sigma`.

## References

* Ranadip Gangopadhyay, Anjali Shriwastawa, Bankteshwar Tiwari, *On equivalence of two
  non-Riemannian curvatures in warped product Finsler metrics*, arXiv:2011.12045 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Matrix
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Operator

namespace FinslerGeometry

/-! ### 1. Volume-Parameterized Distortion, $S$-Curvature, and Spray Divergence -/

section DistortionAndSCurvatureWith

variable {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Distortion `τ_σ(x, y) = log (√det(g(x, y)) / σ x)` relative to an arbitrary density `σ`. -/
noncomputable def distortionWith (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (Real.sqrt (fundamentalMatrix (F x) y).det / σ x)

/-- Definitional formula for `FinslerGeometry.distortionWith`. -/
theorem distortionWith_def (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : distortionWith σ F x y =
      Real.log (Real.sqrt (fundamentalMatrix (F x) y).det / σ x) := rfl

/-- Evaluation formula for `FinslerGeometry.distortionWith`. -/
@[simp, grind =]
theorem distortionWith_apply (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : distortionWith σ F x y =
      Real.log (Real.sqrt (fundamentalMatrix (F x) y).det / σ x) := rfl

/-- Shen's Busemann--Hausdorff `distortion` is `distortionWith` with `busemannHausdorffSigma`. -/
theorem distortion_eq_distortionWith
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    distortion F x y = distortionWith (fun z ↦ busemannHausdorffSigma (F z)) F x y := rfl

/-- Logarithmic splitting of `distortionWith σ F x y` for a Minkowski norm `F x` and `σ x > 0`. -/
theorem IsMinkowskiNorm.distortionWith_eq_sub {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x)) (hσ : 0 < σ x) (hy : y ≠ 0) :
    distortionWith σ F x y =
      (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F x) y).det - Real.log (σ x) := by
  have hdet_pos := (hFx.fundamentalMatrix_posDef hy).det_pos
  rw [distortionWith_def, Real.log_div (Real.sqrt_pos.mpr hdet_pos).ne' hσ.ne',
    Real.log_sqrt hdet_pos.le, div_eq_inv_mul, one_div]

/-- Positive `0`-homogeneity of `distortionWith σ F x` in the velocity argument. -/
theorem IsMinkowskiNorm.distortionWith_smul_pos {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x)) (hy : y ≠ 0)
    {t : ℝ} (ht : 0 < t) : distortionWith σ F x (t • y) = distortionWith σ F x y := by
  have hg : fundamentalMatrix (F x) (t • y) = fundamentalMatrix (F x) y := by
    simpa only [Real.rpow_zero, one_smul] using hFx.isPosHomogeneousOn_fundamentalMatrix hy ht
  rw [distortionWith_def, distortionWith_def, hg]

/-- Vertical differential of `distortionWith σ F x` equals `cartanOneForm (F x) y`. -/
theorem IsMinkowskiNorm.fderiv_distortionWith_eq_cartanOneForm {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hFx : IsMinkowskiNorm (F x)) (hσ : 0 < σ x) (hy : y ≠ 0) :
    fderiv ℝ (distortionWith σ F x) y = cartanOneForm (F x) y := by
  have heq : distortionWith σ F x =ᶠ[𝓝 y] fun v ↦
      (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F x) v).det - Real.log (σ x) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with v hv
    exact hFx.distortionWith_eq_sub hσ hv
  rw [heq.fderiv_eq, fderiv_sub_const, cartanOneForm_def]

/-- The $S$-curvature of `F` relative to a volume density `σ`:
`S_σ(x, y) = D(τ_σ)(x, y)(y, -2 • G(x, y))`. -/
noncomputable def sCurvatureWith (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ (Function.uncurry (distortionWith σ F)) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y)

/-- Definitional formula for `FinslerGeometry.sCurvatureWith`. -/
theorem sCurvatureWith_def (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : sCurvatureWith σ F x y =
      fderiv ℝ (Function.uncurry (distortionWith σ F)) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y) :=
  rfl

/-- Evaluation formula for `FinslerGeometry.sCurvatureWith`. -/
@[simp, grind =]
theorem sCurvatureWith_apply (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : sCurvatureWith σ F x y =
      fderiv ℝ (Function.uncurry (distortionWith σ F)) (x, y) (y, -(2 : ℝ) • sprayCoeff F x y) :=
  rfl

/-- Shen's Busemann--Hausdorff `sCurvature` equals `sCurvatureWith` for `busemannHausdorffSigma`. -/
theorem sCurvature_eq_sCurvatureWith
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sCurvature F x y = sCurvatureWith (fun z ↦ busemannHausdorffSigma (F z)) F x y := rfl

/-- Positive `1`-homogeneity of `sCurvatureWith σ F x` in the velocity argument. -/
theorem IsSmoothFinslerMetricOn.sCurvatureWith_smul_pos {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    sCurvatureWith σ F x (t • y) = t * sCurvatureWith σ F x y := by
  let E := EuclideanSpace ℝ (Fin n); let τ : E × E → ℝ := Function.uncurry (distortionWith σ F)
  let S : (E × E) ≃L[ℝ] (E × E) :=
    { toFun := fun p ↦ (p.1, t • p.2), invFun := fun p ↦ (p.1, t⁻¹ • p.2)
      map_add' := fun p q ↦ Prod.ext rfl (smul_add t p.2 q.2)
      map_smul' := fun c p ↦ Prod.ext rfl (smul_comm t c p.2)
      left_inv := fun p ↦ Prod.ext rfl (inv_smul_smul₀ ht.ne' p.2)
      right_inv := fun p ↦ Prod.ext rfl (smul_inv_smul₀ ht.ne' p.2)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.const_smul t)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.const_smul t⁻¹) }
  have hτ_inv : (τ ∘ S) =ᶠ[𝓝 (x, y)] τ := by
    filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
      (show (x, y) ∈ U ×ˢ ({(0 : E)}ᶜ : Set E) from ⟨hx, hy⟩)] with p hp
    exact (hF.2 p.1 hp.1).distortionWith_smul_pos hp.2 ht
  have hG : sprayCoeff F x (t • y) = t ^ 2 • sprayCoeff F x y := by
    simpa only [Real.rpow_two] using hF.isPosHomogeneousOn_sprayCoeff hU hx hy ht
  have hvec : (t • y, -(2 : ℝ) • sprayCoeff F x (t • y)) =
      t • S (y, -(2 : ℝ) • sprayCoeff F x y) :=
    Prod.ext rfl (by
      rw [hG]; simp only [S, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.smul_snd, smul_neg, neg_smul, smul_smul]
      rw [show (-2 * t ^ 2 : ℝ) = -(t * (t * 2)) by ring, neg_smul])
  rw [sCurvatureWith_def, sCurvatureWith_def, hvec]
  by_cases hd : DifferentiableAt ℝ τ (x, y)
  · have hτ_inv' : τ =ᶠ[𝓝 (x, t • y)] τ ∘ S.symm := by
      filter_upwards [(hU.prod isOpen_compl_singleton).mem_nhds
        (show (x, t • y) ∈ U ×ˢ ({(0 : E)}ᶜ : Set E) from ⟨hx, smul_ne_zero ht.ne' hy⟩)] with p hp
      change distortionWith σ F p.1 p.2 = distortionWith σ F p.1 (t⁻¹ • p.2)
      have hp2 : p.2 = t • (t⁻¹ • p.2) := (smul_inv_smul₀ ht.ne' p.2).symm
      conv_lhs => rw [hp2]
      exact (hF.2 p.1 hp.1).distortionWith_smul_pos (smul_ne_zero (inv_ne_zero ht.ne') hp.2) ht
    have hd_ty : DifferentiableAt ℝ τ (x, t • y) := by
      have hsym_pt : S.symm (x, t • y) = (x, y) := Prod.ext rfl (inv_smul_smul₀ ht.ne' y)
      rw [← hsym_pt] at hd
      exact (hd.comp (x, t • y) S.symm.differentiableAt).congr_of_eventuallyEq hτ_inv'
    have hfd : fderiv ℝ τ (x, y) = (fderiv ℝ τ (x, t • y)).comp S.toContinuousLinearMap := by
      rw [← hτ_inv.fderiv_eq]
      exact (hd_ty.hasFDerivAt.comp (x, y) S.toContinuousLinearMap.hasFDerivAt).fderiv
    rw [map_smul, smul_eq_mul, hfd]; rfl
  · have hnd_ty : ¬ DifferentiableAt ℝ τ (x, t • y) := fun hd_ty ↦
      hd ((hd_ty.comp (x, y) S.toContinuousLinearMap.differentiableAt).congr_of_eventuallyEq
        hτ_inv.symm)
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd_ty]; simp

/-- Coordinate divergence `∑ m, ∂G^m / ∂y^m(x, y) = tr(nonlinearConn F x y)` of the spray. -/
noncomputable def sprayDiv (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ m : Fin n, nonlinearConn F x y (EuclideanSpace.single m 1) m

/-- Definitional formula for `FinslerGeometry.sprayDiv`. -/
theorem sprayDiv_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : sprayDiv F x y =
      ∑ m : Fin n, nonlinearConn F x y (EuclideanSpace.single m 1) m := rfl

/-- Evaluation formula for `FinslerGeometry.sprayDiv`. -/
@[simp, grind =]
theorem sprayDiv_apply (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : sprayDiv F x y =
      ∑ m : Fin n, nonlinearConn F x y (EuclideanSpace.single m 1) m := rfl

/-- `sprayDiv F x y` equals the linear trace of the nonlinear connection operator
`nonlinearConn F x y`. -/
theorem sprayDiv_eq_trace (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    sprayDiv F x y = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (nonlinearConn F x y).toLinearMap := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  rw [sprayDiv_apply, LinearMap.trace_eq_matrix_trace ℝ B.toBasis
    (nonlinearConn F x y).toLinearMap]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LinearMap.toMatrix_apply, B.coe_toBasis, B.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rfl

/-- Smoothness of `sprayDiv F x` on `{0}ᶜ` for a smooth Finsler metric on open `U`. -/
theorem IsSmoothFinslerMetricOn.contDiffOn_sprayDiv {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    ContDiffOn ℝ ∞ (sprayDiv F x) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  rw [show sprayDiv F x = fun y ↦ ∑ m : Fin n,
      nonlinearConn F x y (EuclideanSpace.single m 1) m from funext (sprayDiv_apply F x)]
  refine ContDiffOn.sum fun m _ ↦ ?_
  let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj m).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single m 1))
  exact ev.contDiff.comp_contDiffOn (hF.contDiffOn_nonlinearConn hU hx)

/-- Positive `1`-homogeneity of `sprayDiv F x` on `{0}ᶜ`. -/
theorem IsSmoothFinslerMetricOn.isPosHomogeneousOn_sprayDiv
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (sprayDiv F x) := fun y hy t ht ↦ by
  have hN : nonlinearConn F x (t • y) = t • nonlinearConn F x y := by
    simpa only [Real.rpow_one] using hF.isPosHomogeneousOn_nonlinearConn hU hx hy ht
  rw [Real.rpow_one, smul_eq_mul, sprayDiv_apply, sprayDiv_apply, hN, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- A curve `γ : ℝ → ℝⁿ` is a *Finsler geodesic* of `F` on `I : Set ℝ` if `γ` is differentiable
on `I` and `γ''(t) = -2 • sprayCoeff F (γ t) (γ'(t))` for every `t ∈ I`. -/
def IsFinslerGeodesic (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ γ t ∧
    HasDerivAt (deriv γ) (-(2 : ℝ) • sprayCoeff F (γ t) (deriv γ t)) t

/-- Definitional formula for `FinslerGeometry.IsFinslerGeodesic`. -/
theorem isFinslerGeodesic_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (I : Set ℝ) : IsFinslerGeodesic F γ I =
      (∀ t ∈ I, DifferentiableAt ℝ γ t ∧
        HasDerivAt (deriv γ) (-(2 : ℝ) • sprayCoeff F (γ t) (deriv γ t)) t) := rfl

/-- Characterization of `FinslerGeometry.IsFinslerGeodesic`. -/
@[simp, grind =]
theorem isFinslerGeodesic_iff {γ : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} :
    IsFinslerGeodesic F γ I ↔ ∀ t ∈ I, DifferentiableAt ℝ γ t ∧
      HasDerivAt (deriv γ) (-(2 : ℝ) • sprayCoeff F (γ t) (deriv γ t)) t := Iff.rfl

end DistortionAndSCurvatureWith

/-! ### 2. Chern--Shen Divergence Formula, Geodesic Derivative, and Mean Berwald Curvature -/

section ChernShenAndMeanBerwald

variable {n : ℕ}

private noncomputable abbrev basisVec (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

private lemma eq_sum_basisVec (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • basisVec i := by
  ext k; simp [basisVec, EuclideanSpace.single, Pi.single_apply]

private lemma hasFDerivAt_pair_left {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun z ↦ g (z, y))
      ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inl ℝ E E)) x :=
  hg.hasFDerivAt.comp x (((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma hasFDerivAt_pair_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E × E → G} {x y : E}
    (hg : DifferentiableAt ℝ g (x, y)) :
    HasFDerivAt (fun w ↦ g (x, w))
      ((fderiv ℝ g (x, y)).comp (ContinuousLinearMap.inr ℝ E E)) y :=
  hg.hasFDerivAt.comp y (((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl))

private lemma contDiffOn_uncurry_halfSq'
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      halfSq (F p.1) p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) :=
  contDiffOn_const.mul (hF.1.pow 2)

private lemma contDiffOn_uncurry_velDerivHalfSq'
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      velDerivHalfSq F p.1 p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  let L : E × E → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hL : ContDiffOn ℝ ∞ L S := contDiffOn_uncurry_halfSq' hF
  let B : (E × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E)
  refine (B.contDiff.comp_contDiffOn (hL.fderiv_of_isOpen hS (m := ∞) (by simp))).congr
    fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ L p :=
    (hL.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  exact (hasFDerivAt_pair_right hd).fderiv

private lemma contDiffOn_uncurry_posDerivHalfSq'
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      posDerivHalfSq F p.1 p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  let L : E × E → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hL : ContDiffOn ℝ ∞ L S := contDiffOn_uncurry_halfSq' hF
  let B : (E × E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)
  refine (B.contDiff.comp_contDiffOn (hL.fderiv_of_isOpen hS (m := ∞) (by simp))).congr
    fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ L p :=
    (hL.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  exact (hasFDerivAt_pair_left hd).fderiv

private lemma contDiffOn_uncurry_fundamentalTensor
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fundamentalTensor (F p.1) p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  let V : E × E → E →L[ℝ] ℝ := fun p ↦ velDerivHalfSq F p.1 p.2
  have hV : ContDiffOn ℝ ∞ V S := contDiffOn_uncurry_velDerivHalfSq' hU hF
  let B : (E × E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × E) (E →L[ℝ] ℝ)).flip (ContinuousLinearMap.inr ℝ E E)
  refine (B.contDiff.comp_contDiffOn (hV.fderiv_of_isOpen hS (m := ∞) (by simp))).congr
    fun p hp ↦ ?_
  have hd : DifferentiableAt ℝ V p :=
    (hV.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  exact (hasFDerivAt_pair_right hd).fderiv

private lemma contDiffOn_uncurry_fundamentalMatrix
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fundamentalMatrix (F p.1) p.2) (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have heq : (fun p : E × E ↦ fundamentalMatrix (F p.1) p.2) =
      e ∘ fun p i j ↦ fundamentalTensor (F p.1) p.2 (basisVec i) (basisVec j) := by
    ext p i j; rfl
  rw [heq]
  refine e.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_)
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec j)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (basisVec i))
  exact ev.contDiff.comp_contDiffOn (contDiffOn_uncurry_fundamentalTensor hU hF)

private lemma contDiffOn_uncurry_halfLogDet
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F p.1) p.2).det)
      (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) :=
  contDiffOn_const.mul
    (((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn
      (contDiffOn_uncurry_fundamentalMatrix hU hF)).log fun p hp ↦
        ((hF.2 p.1 hp.1).fundamentalMatrix_posDef hp.2).det_pos.ne')

private lemma contDiffOn_uncurry_distortionWith
    {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 1 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z) :
    ContDiffOn ℝ 1 (Function.uncurry (distortionWith σ F))
      (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hfst : ContDiffOn ℝ 1 (fun p : E × E ↦ σ p.1) S :=
    hσ_cd.comp contDiffOn_fst fun (_ : E × E) hp ↦ hp.1
  have hsub : ContDiffOn ℝ 1 (fun p : E × E ↦
      (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F p.1) p.2).det - Real.log (σ p.1)) S :=
    ((contDiffOn_uncurry_halfLogDet hU hF).of_le (by simp)).sub
      (hfst.log fun _ hp ↦ (hσ_pos _ hp.1).ne')
  refine hsub.congr fun p hp ↦ (hF.2 p.1 hp.1).distortionWith_eq_sub (hσ_pos p.1 hp.1) hp.2

/-- **Geodesic Derivative Interpretation of $S$-Curvature.** Along any spray geodesic `γ : I → U`
with nonvanishing velocity `γ'(t) ≠ 0`, `t ↦ distortionWith σ F (γ t) (γ'(t))` is differentiable
at `t ∈ I` with derivative equal to `sCurvatureWith σ F (γ t) (γ'(t))`. -/
theorem hasDerivAt_distortionWith_comp_geodesic {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 1 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {I : Set ℝ} (hγU : ∀ t ∈ I, γ t ∈ U)
    (hγ_ne : ∀ t ∈ I, deriv γ t ≠ 0) (hγ : IsFinslerGeodesic F γ I)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ distortionWith σ F (γ s) (deriv γ s))
      (sCurvatureWith σ F (γ t) (deriv γ t)) t := by
  have hS : IsOpen (U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)) :=
    hU.prod isOpen_compl_singleton
  have hmem : (γ t, deriv γ t) ∈ U ×ˢ ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) :=
    ⟨hγU t ht, hγ_ne t ht⟩
  have hdiff : DifferentiableAt ℝ (Function.uncurry (distortionWith σ F)) (γ t, deriv γ t) :=
    ((contDiffOn_uncurry_distortionWith hU hF hσ_cd hσ_pos).contDiffAt
      (hS.mem_nhds hmem)).differentiableAt one_ne_zero
  exact hdiff.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hγ t ht).1.hasDerivAt (hγ t ht).2)

private lemma fderiv_mixed_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × E → ℝ} {x y : E} (hg : ContDiffAt ℝ 2 g (x, y)) (u v : E) :
    fderiv ℝ (fun y' ↦ fderiv ℝ g (x, y') (u, 0)) y v =
      fderiv ℝ (fun z ↦ fderiv ℝ g (z, y) (0, v)) x u := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) (x, y) :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let ev₁ := ContinuousLinearMap.apply ℝ ℝ (u, (0 : E))
  let ev₂ := ContinuousLinearMap.apply ℝ ℝ ((0 : E), v)
  have h1 := DFunLike.congr_fun
    (hasFDerivAt_pair_right (ev₁.differentiableAt.comp (x, y) hd)).fderiv v
  have h2 := DFunLike.congr_fun
    (hasFDerivAt_pair_left (ev₂.differentiableAt.comp (x, y) hd)).fderiv u
  rw [(ev₁.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h1
  rw [(ev₂.hasFDerivAt.comp (x, y) hd.hasFDerivAt).fderiv] at h2
  exact h1.trans (((hg.isSymmSndFDerivAt (by simp)).eq (0, v) (u, 0)).trans h2.symm)

private lemma fderiv_pos_halfLogDet_eq
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F z) y).det) x v =
      (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
        (fundamentalMatrix (F x) y)⁻¹ a b *
          fderiv ℝ (fun z ↦ fundamentalMatrix (F z) y b a) x v := by
  let S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := U ×ˢ ({(0 : _)}ᶜ : Set _)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  have hmem : (x, y) ∈ S := ⟨hx, hy⟩
  let g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun p ↦ fundamentalMatrix (F p.1) p.2
  let q : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun z ↦ (z, y)
  have hg_cd : ContDiffAt ℝ ∞ (g ∘ q) x :=
    ((contDiffOn_uncurry_fundamentalMatrix hU hF).contDiffAt (hS.mem_nhds hmem) :
      ContDiffAt ℝ ∞ g (q x)).comp x
      (contDiffAt_id.prodMk contDiffAt_const : ContDiffAt ℝ ∞ q x)
  have hg_d : DifferentiableAt ℝ (fun z ↦ fundamentalMatrix (F z) y) x :=
    hg_cd.differentiableAt (by simp)
  have hdet_ne : (fundamentalMatrix (F x) y).det ≠ 0 :=
    ((hF.2 x hx).fundamentalMatrix_posDef hy).det_pos.ne'
  have hdet_fd := (Matrix.hasFDerivAt_det (isUnit_iff_ne_zero.mpr hdet_ne)).comp x hg_d.hasFDerivAt
  have hlog_fd := ((Real.hasDerivAt_log hdet_ne).comp_hasFDerivAt x hdet_fd).const_mul (1 / 2 : ℝ)
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) hlog_fd.fderiv
  change fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F z) y).det) x v =
    (1 / 2 : ℝ) * ((fundamentalMatrix (F x) y).det⁻¹ * ((fundamentalMatrix (F x) y).det *
      Matrix.trace ((fundamentalMatrix (F x) y)⁻¹ *
        fderiv ℝ (fun z ↦ fundamentalMatrix (F z) y) x v))) at hval
  rw [hval]; congr 1
  rw [inv_mul_cancel_left₀ hdet_ne, Matrix.trace]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1
  let e : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    { toFun := fun M ↦ M b a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (DFunLike.congr_fun ((e.hasFDerivAt.comp x hg_d.hasFDerivAt).fderiv) v).symm

private lemma sprayDiv_lhs_sum
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
      fderiv ℝ (fun y' ↦ fundamentalTensor (F x) y' ((2 : ℝ) • sprayCoeff F x y')
        (basisVec b)) y (basisVec a) =
      sprayDiv F x y + 2 * cartanOneForm (F x) y (sprayCoeff F x y) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hFx := hF.2 x hx
  have hG_diff : DifferentiableAt ℝ (sprayCoeff F x) y :=
    ((hF.contDiffOn_sprayCoeff hU hx).contDiffAt (isOpen_compl_singleton.mem_nhds hy))
      |>.differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ (fundamentalTensor (F x)) y :=
    (hFx.contDiffOn_fundamentalTensor.contDiffAt (isOpen_compl_singleton.mem_nhds hy))
      |>.differentiableAt (by simp)
  have hLHS_ab : ∀ a b : Fin n,
      fderiv ℝ (fun y' ↦ fundamentalTensor (F x) y' ((2 : ℝ) • sprayCoeff F x y')
        (basisVec b)) y (basisVec a) =
      2 * fderiv ℝ (fundamentalTensor (F x)) y (basisVec a) (sprayCoeff F x y) (basisVec b) +
        2 * fundamentalTensor (F x) y (nonlinearConn F x y (basisVec a)) (basisVec b) :=
    fun a b ↦ by
      let evb : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec b)
      have hfd := (evb.hasFDerivAt.comp y
        (hg_diff.hasFDerivAt.clm_apply (hG_diff.hasFDerivAt.const_smul (2 : ℝ)))).fderiv
      have hval := DFunLike.congr_fun hfd (basisVec a)
      change fderiv ℝ (fun y' ↦ fundamentalTensor (F x) y' ((2 : ℝ) • sprayCoeff F x y')
        (basisVec b)) y (basisVec a) = _ at hval
      rw [hval]
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, Pi.smul_apply,
        ContinuousLinearMap.flip_apply, evb, ContinuousLinearMap.apply_apply, map_smul,
        smul_eq_mul, ← nonlinearConn_apply]
      ring
  have h1 : ∀ a b : Fin n,
      fderiv ℝ (fundamentalTensor (F x)) y (basisVec a) (sprayCoeff F x y) (basisVec b) =
      fderiv ℝ (fundamentalTensor (F x)) y (sprayCoeff F x y) (basisVec b) (basisVec a) :=
    fun a b ↦ by
      have hc1 := hFx.cartanTensor_symm_12 hy (basisVec a) (sprayCoeff F x y) (basisVec b)
      have hc2 := hFx.cartanTensor_symm_23 hy (sprayCoeff F x y) (basisVec a) (basisVec b)
      simp only [cartanTensor_apply] at hc1 hc2; linarith
  have hcartan : (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
      (2 * fderiv ℝ (fundamentalTensor (F x)) y (basisVec a) (sprayCoeff F x y) (basisVec b)) =
      2 * cartanOneForm (F x) y (sprayCoeff F x y) := by
    rw [hFx.cartanOneForm_apply_eq_trace hy (sprayCoeff F x y), Matrix.trace]
    have hterm : ∀ a b : Fin n,
        (fundamentalMatrix (F x) y)⁻¹ a b *
          (2 * fderiv ℝ (fundamentalTensor (F x)) y (basisVec a) (sprayCoeff F x y) (basisVec b)) =
        2 * ((fundamentalMatrix (F x) y)⁻¹ a b *
          fderiv ℝ (fundamentalMatrix (F x)) y (sprayCoeff F x y) b a) := fun a b ↦ by
      let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (basisVec a)).comp
          (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (basisVec b))
      have heq : fderiv ℝ (fundamentalMatrix (F x)) y (sprayCoeff F x y) b a =
          fderiv ℝ (fundamentalTensor (F x)) y (sprayCoeff F x y) (basisVec b) (basisVec a) := by
        have hfd := DFunLike.congr_fun ((ev.hasFDerivAt.comp y hg_diff.hasFDerivAt).fderiv)
          (sprayCoeff F x y)
        let evM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
          { toFun := fun M ↦ M b a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hgM := (hFx.contDiffOn_fundamentalMatrix.contDiffAt
          (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
        have hfdM := DFunLike.congr_fun ((evM.hasFDerivAt.comp y hgM.hasFDerivAt).fderiv)
          (sprayCoeff F x y)
        exact hfdM.symm.trans hfd
      rw [heq, h1]; ring
    simp_rw [hterm, ← Finset.mul_sum, Matrix.diag_apply, Matrix.mul_apply]; ring
  have hdiv : (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
      (2 * fundamentalTensor (F x) y (nonlinearConn F x y (basisVec a)) (basisVec b)) =
      sprayDiv F x y := by
    have hunit : IsUnit (fundamentalMatrix (F x) y).det :=
      isUnit_iff_ne_zero.mpr (hFx.fundamentalMatrix_posDef hy).det_pos.ne'
    have hterm : ∀ a : Fin n,
        ∑ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
          (2 * fundamentalTensor (F x) y (nonlinearConn F x y (basisVec a)) (basisVec b)) =
        2 * nonlinearConn F x y (basisVec a) a := fun a ↦ by
      have hvec := eq_sum_basisVec (nonlinearConn F x y (basisVec a))
      have hexp : ∀ b : Fin n, fundamentalTensor (F x) y (nonlinearConn F x y (basisVec a))
          (basisVec b) = ∑ k : Fin n, nonlinearConn F x y (basisVec a) k *
            fundamentalMatrix (F x) y k b := fun b ↦ by
        conv_lhs => rw [hvec]
        simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, fundamentalMatrix_apply]
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hin : ∀ k : Fin n,
          ∑ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
            (2 * (nonlinearConn F x y (basisVec a) k * fundamentalMatrix (F x) y k b)) =
          2 * nonlinearConn F x y (basisVec a) k *
            (1 : Matrix (Fin n) (Fin n) ℝ) a k := fun k ↦ by
        have hmul : ∀ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
            (2 * (nonlinearConn F x y (basisVec a) k * fundamentalMatrix (F x) y k b)) =
            2 * nonlinearConn F x y (basisVec a) k *
              ((fundamentalMatrix (F x) y)⁻¹ a b * fundamentalMatrix (F x) y b k) := fun b ↦ by
          rw [(fundamentalMatrix_isSymm ((hFx.contDiffAt_halfSq hy).of_le (by simp))).apply b k]
          ring
        simp_rw [hmul, ← Finset.mul_sum]; congr 1
        simpa only [Matrix.mul_apply] using
          congrFun (congrFun (Matrix.nonsing_inv_mul _ hunit) a) k
      simp only [hin, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    simp_rw [hterm, ← Finset.mul_sum, sprayDiv_apply]; ring
  simp_rw [hLHS_ab, mul_add, Finset.sum_add_distrib, mul_add, hcartan, hdiv, add_comm]

private lemma fderiv_sprayRHS_coord
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) (a b : Fin n) :
    let L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ := fun p ↦ halfSq (F p.1) p.2
    fderiv ℝ (fun y' ↦ sprayRHS F x y' (basisVec b)) y (basisVec a) =
      fderiv ℝ (fun z ↦ fundamentalMatrix (F z) y b a) x y +
        (fderiv ℝ (fderiv ℝ L) (x, y) (basisVec a, 0) (0, basisVec b) -
          fderiv ℝ (fderiv ℝ L) (x, y) (basisVec b, 0) (0, basisVec a)) := by
  intro L
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  have hmem : (x, y) ∈ S := ⟨hx, hy⟩
  have hL_cd : ContDiffAt ℝ ∞ L (x, y) :=
    (contDiffOn_uncurry_halfSq' hF).contDiffAt (hS.mem_nhds hmem)
  let Qb : E × E → ℝ := fun p ↦ velDerivHalfSq F p.1 p.2 (basisVec b)
  have hQb_cd : ContDiffOn ℝ ∞ Qb S :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec b)).contDiff.comp_contDiffOn
      (contDiffOn_uncurry_velDerivHalfSq' hU hF)
  have hQb_2 : ContDiffAt ℝ 2 Qb (x, y) := (hQb_cd.contDiffAt (hS.mem_nhds hmem)).of_le (by simp)
  have hQb_d : DifferentiableAt ℝ (fderiv ℝ Qb) (x, y) :=
    (hQb_2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hM_eq : (fun y' ↦ fderiv ℝ (fun z ↦ velDerivHalfSq F z y') x y' (basisVec b)) =ᶠ[𝓝 y]
      fun y' ↦ fderiv ℝ Qb (x, y') (ContinuousLinearMap.inl ℝ E E y') := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
    have hmem' : (x, y') ∈ S := ⟨hx, hy'⟩
    have hdL := (contDiffOn_uncurry_velDerivHalfSq' hU hF).contDiffAt (hS.mem_nhds hmem')
      |>.differentiableAt (by simp)
    have h1 := DFunLike.congr_fun (hasFDerivAt_pair_left hdL).fderiv y'
    have h3 : fderiv ℝ Qb (x, y') =
        (ContinuousLinearMap.apply ℝ ℝ (basisVec b)).comp
          (fderiv ℝ (fun p : E × E ↦ velDerivHalfSq F p.1 p.2) (x, y')) :=
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec b)).hasFDerivAt.comp (x, y')
        hdL.hasFDerivAt).fderiv
    change fderiv ℝ (fun z ↦ velDerivHalfSq F z y') x y' (basisVec b) =
      fderiv ℝ Qb (x, y') (ContinuousLinearMap.inl ℝ E E y')
    rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ← ContinuousLinearMap.comp_apply (fderiv ℝ (fun p : E × E ↦ velDerivHalfSq F p.1 p.2)
        (x, y')) (ContinuousLinearMap.inl ℝ E E), ← h1]
  have hM_fd := (hasFDerivAt_pair_right hQb_d).clm_apply
    ((ContinuousLinearMap.inl ℝ E E).hasFDerivAt (x := y))
  have hM_val1 : fderiv ℝ (fderiv ℝ Qb) (x, y) (0, basisVec a) (y, 0) =
      fderiv ℝ (fun z ↦ fundamentalMatrix (F z) y b a) x y := by
    have h1 := DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ (y, (0 : E))).hasFDerivAt.comp
      y (hasFDerivAt_pair_right hQb_d)).fderiv (basisVec a)
    have hC : (fun z ↦ fderiv ℝ Qb (z, y) (0, basisVec a)) =ᶠ[𝓝 x]
        fun z ↦ fundamentalMatrix (F z) y b a := by
      filter_upwards [hU.mem_nhds hx] with z hz
      have hFz := hF.2 z hz
      have hmemz : (z, y) ∈ S := ⟨hz, hy⟩
      have hdQ := (hQb_cd.contDiffAt (hS.mem_nhds hmemz)).differentiableAt (by simp)
      have hdg := (hFz.contDiffOn_halfSq.fderiv_of_isOpen isOpen_compl_singleton (m := ∞)
        (by simp)).contDiffAt (isOpen_compl_singleton.mem_nhds hy) |>.differentiableAt (by simp)
      have hfd1 := (hasFDerivAt_pair_right hdQ).fderiv
      have hfd2 := ((ContinuousLinearMap.apply ℝ ℝ (basisVec b)).hasFDerivAt.comp y
        hdg.hasFDerivAt).fderiv
      exact (DFunLike.congr_fun (hfd1.symm.trans hfd2) (basisVec a)).trans
        (hFz.fundamentalTensor_symm hy (basisVec a) (basisVec b))
    change fderiv ℝ (fun y' ↦ fderiv ℝ Qb (x, y') (y, 0)) y (basisVec a) =
      fderiv ℝ (fderiv ℝ Qb) (x, y) (0, basisVec a) (y, 0) at h1
    rw [← h1]
    exact (fderiv_mixed_pair hQb_2 y (basisVec a)).trans (DFunLike.congr_fun hC.fderiv_eq y)
  have hM_val2 : fderiv ℝ Qb (x, y) (basisVec a, 0) =
      fderiv ℝ (fderiv ℝ L) (x, y) (basisVec a, 0) (0, basisVec b) := by
    have hE : (fun z ↦ Qb (z, y)) =ᶠ[𝓝 x] fun z ↦ fderiv ℝ L (z, y) (0, basisVec b) := by
      filter_upwards [hU.mem_nhds hx] with z hz
      have hmemz : (z, y) ∈ S := ⟨hz, hy⟩
      have hdL := ((contDiffOn_uncurry_halfSq' hF).contDiffAt
        (hS.mem_nhds hmemz)).differentiableAt (by simp)
      exact DFunLike.congr_fun (hasFDerivAt_pair_right hdL).fderiv (basisVec b)
    have hdQ := (hQb_cd.contDiffAt (hS.mem_nhds hmem)).differentiableAt (by simp)
    have h1 := DFunLike.congr_fun (hasFDerivAt_pair_left hdQ).fderiv (basisVec a)
    have hdL2 := ((hL_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    have h2 := DFunLike.congr_fun (hasFDerivAt_pair_left
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : E), basisVec b)).differentiableAt.comp
        (x, y) hdL2)).fderiv (basisVec a)
    rw [(ContinuousLinearMap.apply ℝ ℝ ((0 : E), basisVec b)).hasFDerivAt.comp
      (x, y) hdL2.hasFDerivAt |>.fderiv] at h2
    change fderiv ℝ (fun z ↦ fderiv ℝ L (z, y) (0, basisVec b)) x (basisVec a) = _ at h2
    exact h1.symm.trans ((DFunLike.congr_fun hE.fderiv_eq (basisVec a)).trans h2)
  have hpos_val : fderiv ℝ (fun y' ↦ posDerivHalfSq F x y' (basisVec b)) y (basisVec a) =
      fderiv ℝ (fderiv ℝ L) (x, y) (basisVec b, 0) (0, basisVec a) := by
    have hE : (fun y' ↦ posDerivHalfSq F x y' (basisVec b)) =ᶠ[𝓝 y]
        fun y' ↦ fderiv ℝ L (x, y') (basisVec b, 0) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
      have hmem' : (x, y') ∈ S := ⟨hx, hy'⟩
      have hdL := ((contDiffOn_uncurry_halfSq' hF).contDiffAt
        (hS.mem_nhds hmem')).differentiableAt (by simp)
      exact DFunLike.congr_fun (hasFDerivAt_pair_left hdL).fderiv (basisVec b)
    have hdL2 := ((hL_cd.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    have h2 := DFunLike.congr_fun (hasFDerivAt_pair_right
      ((ContinuousLinearMap.apply ℝ ℝ (basisVec b, (0 : E))).differentiableAt.comp
        (x, y) hdL2)).fderiv (basisVec a)
    rw [(ContinuousLinearMap.apply ℝ ℝ (basisVec b, (0 : E))).hasFDerivAt.comp
      (x, y) hdL2.hasFDerivAt |>.fderiv] at h2
    change fderiv ℝ (fun y' ↦ fderiv ℝ L (x, y') (basisVec b, 0)) y (basisVec a) = _ at h2
    rw [hE.fderiv_eq, h2]
    exact ((hL_cd.of_le (by simp) : ContDiffAt ℝ 2 L (x, y)).isSymmSndFDerivAt (by simp)).eq
      (0, basisVec a) (basisVec b, 0)
  have hd_pos : DifferentiableAt ℝ (fun y' ↦ posDerivHalfSq F x y' (basisVec b)) y :=
    (ContinuousLinearMap.apply ℝ ℝ (basisVec b)).differentiableAt.comp y
      (hasFDerivAt_pair_right (((contDiffOn_uncurry_posDerivHalfSq' hU hF).contDiffAt
        (hS.mem_nhds hmem)).differentiableAt (by simp))).differentiableAt
  have hsub := DFunLike.congr_fun
    (fderiv_fun_sub (hM_fd.congr_of_eventuallyEq hM_eq).differentiableAt hd_pos) (basisVec a)
  change fderiv ℝ (fun y' ↦ sprayRHS F x y' (basisVec b)) y (basisVec a) = _ at hsub
  rw [hsub, sub_apply, hM_eq.fderiv_eq, hM_fd.fderiv, hpos_val, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inl_apply, hM_val1, hM_val2]
  ring

private lemma sprayDiv_add_two_cartanOneForm_sprayCoeff
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    sprayDiv F x y + 2 * cartanOneForm (F x) y (sprayCoeff F x y) =
      fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F z) y).det) x y := by
  let E := EuclideanSpace ℝ (Fin n)
  let L : E × E → ℝ := fun p ↦ halfSq (F p.1) p.2
  have hFx := hF.2 x hx
  have heq_w : ∀ a b : Fin n,
      fderiv ℝ (fun y' ↦ fundamentalTensor (F x) y' ((2 : ℝ) • sprayCoeff F x y')
        (basisVec b)) y (basisVec a) =
      fderiv ℝ (fun y' ↦ sprayRHS F x y' (basisVec b)) y (basisVec a) := fun a b ↦ by
    have heq : (fun y' ↦ fundamentalTensor (F x) y' ((2 : ℝ) • sprayCoeff F x y')
        (basisVec b)) =ᶠ[𝓝 y] fun y' ↦ sprayRHS F x y' (basisVec b) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with y' hy'
      exact fundamentalTensor_two_smul_sprayCoeff hFx hy' (basisVec b)
    exact DFunLike.congr_fun heq.fderiv_eq (basisVec a)
  have hginv_sym : ∀ a b : Fin n,
      (fundamentalMatrix (F x) y)⁻¹ a b = (fundamentalMatrix (F x) y)⁻¹ b a := by
    have hT : (fundamentalMatrix (F x) y)⁻¹ᵀ = (fundamentalMatrix (F x) y)⁻¹ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posDef_inv_iff.mpr (hFx.fundamentalMatrix_posDef hy)).isHermitian.eq
    exact fun a b ↦ congrFun (congrFun hT b) a
  have hRHS_sum :
      (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
        fderiv ℝ (fun y' ↦ sprayRHS F x y' (basisVec b)) y (basisVec a) =
      fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F z) y).det) x y := by
    rw [fderiv_pos_halfLogDet_eq hU hF hx hy y]
    simp_rw [fderiv_sprayRHS_coord hU hF hx hy, mul_add, Finset.sum_add_distrib]
    have hzero : ∑ a : Fin n, ∑ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
        (fderiv ℝ (fderiv ℝ L) (x, y) (basisVec a, 0) (0, basisVec b) -
          fderiv ℝ (fderiv ℝ L) (x, y) (basisVec b, 0) (0, basisVec a)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hginv_sym a b]
    rw [mul_add, hzero, mul_zero, add_zero]
  have hsame : (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
      fderiv ℝ (fun y' ↦ fundamentalTensor (F x) y' ((2 : ℝ) • sprayCoeff F x y')
        (basisVec b)) y (basisVec a) =
      (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, (fundamentalMatrix (F x) y)⁻¹ a b *
        fderiv ℝ (fun y' ↦ sprayRHS F x y' (basisVec b)) y (basisVec a) := by
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [heq_w a b]
  rw [← sprayDiv_lhs_sum hU hF hx hy, hsame, hRHS_sum]

/-- **Chern--Shen Coordinate Divergence Identity.** For a smooth Finsler metric `F` on open `U` and
any positive `C^1` volume density `σ : U → (0, ∞)`,
`sCurvatureWith σ F x y = sprayDiv F x y - fderiv ℝ (fun z ↦ Real.log (σ z)) x y`
for all `x ∈ U` and `y ≠ 0`. -/
theorem sCurvatureWith_eq_sprayDiv_sub {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 1 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    sCurvatureWith σ F x y = sprayDiv F x y - fderiv ℝ (fun z ↦ Real.log (σ z)) x y := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  have hmem : (x, y) ∈ S := ⟨hx, hy⟩
  let g₁ : E × E → ℝ := fun p ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F p.1) p.2).det
  let g₂ : E × E → ℝ := fun p ↦ Real.log (σ p.1)
  have hg₁ : DifferentiableAt ℝ g₁ (x, y) :=
    ((contDiffOn_uncurry_halfLogDet hU hF).contDiffAt (hS.mem_nhds hmem)).differentiableAt (by simp)
  have hσ_fst : ContDiffOn ℝ 1 (fun p : E × E ↦ σ p.1) S :=
    hσ_cd.comp contDiffOn_fst fun (_ : E × E) hp ↦ hp.1
  have hg₂ : DifferentiableAt ℝ g₂ (x, y) :=
    ((hσ_fst.log fun _ hp ↦ (hσ_pos _ hp.1).ne').contDiffAt
      (hS.mem_nhds hmem)).differentiableAt one_ne_zero
  have heq : Function.uncurry (distortionWith σ F) =ᶠ[𝓝 (x, y)] fun p ↦ g₁ p - g₂ p := by
    filter_upwards [hS.mem_nhds hmem] with p hp
    exact (hF.2 p.1 hp.1).distortionWith_eq_sub (hσ_pos p.1 hp.1) hp.2
  rw [sCurvatureWith_def, heq.fderiv_eq, fderiv_fun_sub hg₁ hg₂, sub_apply]
  have hsplit : (y, -(2 : ℝ) • sprayCoeff F x y) =
      ContinuousLinearMap.inl ℝ E E y +
        ContinuousLinearMap.inr ℝ E E (-(2 : ℝ) • sprayCoeff F x y) := Prod.ext (by simp) (by simp)
  have hg₁_inl : fderiv ℝ g₁ (x, y) (ContinuousLinearMap.inl ℝ E E y) =
      fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * Real.log (fundamentalMatrix (F z) y).det) x y :=
    (DFunLike.congr_fun (hasFDerivAt_pair_left hg₁).fderiv y).symm
  have hg₁_inr : fderiv ℝ g₁ (x, y) (ContinuousLinearMap.inr ℝ E E (-(2 : ℝ) • sprayCoeff F x y)) =
      -(2 : ℝ) * cartanOneForm (F x) y (sprayCoeff F x y) := by
    have h2 := DFunLike.congr_fun (hasFDerivAt_pair_right hg₁).fderiv (-(2 : ℝ) • sprayCoeff F x y)
    rw [ContinuousLinearMap.comp_apply] at h2
    rw [← h2, map_smul, smul_eq_mul]; rfl
  have hg₂_eq : fderiv ℝ g₂ (x, y) (y, -(2 : ℝ) • sprayCoeff F x y) =
      fderiv ℝ (fun z ↦ Real.log (σ z)) x y := by
    have hlog_d : DifferentiableAt ℝ (fun z ↦ Real.log (σ z)) x :=
      ((hσ_cd.log fun _ hz ↦ (hσ_pos _ hz).ne').contDiffAt
        (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hfd := (hlog_d.hasFDerivAt.comp (x, y)
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt).fderiv
    change fderiv ℝ g₂ (x, y) = (fderiv ℝ (fun z ↦ Real.log (σ z)) x).comp
      (ContinuousLinearMap.fst ℝ E E) at hfd
    rw [hfd]; rfl
  rw [hg₂_eq, hsplit, map_add, hg₁_inl, hg₁_inr,
    ← sprayDiv_add_two_cartanOneForm_sprayCoeff hU hF hx hy]
  ring

/-- Relation between the vertical Hessian of `F₀` and `angularTensor F₀`:
for a Minkowski norm `F₀` and `y ≠ 0`,
`fderiv ℝ (fderiv ℝ F₀) y v w = (F₀ y)⁻¹ * angularTensor F₀ y v w`. -/
theorem fderiv_fderiv_eq_inv_mul_angularTensor {F₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF₀ : IsMinkowskiNorm F₀) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0)
    (v w : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ F₀) y v w = (F₀ y)⁻¹ * angularTensor F₀ y v w := by
  have hFd : ContDiffAt ℝ ∞ F₀ y := hF₀.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
  have hdf : DifferentiableAt ℝ F₀ y := hFd.differentiableAt (by simp)
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ F₀) y :=
    ((hF₀.contDiffOn.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have heq_d : fderiv ℝ (halfSq F₀) =ᶠ[𝓝 y] fun z ↦ F₀ z • fderiv ℝ F₀ z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    have hdz := (hF₀.contDiffOn.contDiffAt
      (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)
    have h1 := ((hdz.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)).fderiv
    change fderiv ℝ (halfSq F₀) z = _ at h1
    ext u; rw [h1]; simp only [smul_apply, smul_eq_mul]; ring
  have hg_val : fundamentalTensor F₀ y v w =
      fderiv ℝ F₀ y v * fderiv ℝ F₀ y w + F₀ y * fderiv ℝ (fderiv ℝ F₀) y v w := by
    have hfd := (hdf.hasFDerivAt.smul hd_fderiv.hasFDerivAt).fderiv
    change fderiv ℝ (fun z ↦ F₀ z • fderiv ℝ F₀ z) y = _ at hfd
    have hv := DFunLike.congr_fun hfd v
    rw [fundamentalTensor_apply, heq_d.fderiv_eq, hv]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
    ring
  have hradial : ∀ u, fundamentalTensor F₀ y y u = F₀ y * fderiv ℝ F₀ y u := fun u ↦ by
    rw [hF₀.fundamentalTensor_apply_self_left hy]
    exact DFunLike.congr_fun (heq_d.self_of_nhds) u |>.trans (by simp [smul_eq_mul])
  have hF_pos : 0 < F₀ y := hF₀.pos_of_ne_zero hy
  rw [angularTensor_apply, hradial v, hradial w, hg_val]
  field_simp [hF_pos.ne']; ring

/-- **Second-Derivative Characterization of Mean Berwald Curvature via `sprayDiv`.**
For a smooth Finsler metric `F` on open `U`, `x ∈ U`, and `y ≠ 0`,
`meanBerwaldCurvature F x y v w = (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (sprayDiv F x)) y v w`. -/
theorem meanBerwaldCurvature_eq_half_fderiv2_sprayDiv
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (v w : EuclideanSpace ℝ (Fin n)) :
    meanBerwaldCurvature F x y v w =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (sprayDiv F x)) y v w := by
  let E := EuclideanSpace ℝ (Fin n)
  have hN_cd : ContDiffOn ℝ ∞ (nonlinearConn F x) ({(0 : E)}ᶜ : Set E) :=
    hF.contDiffOn_nonlinearConn hU hx
  have hG_cd : ContDiffOn ℝ ∞ (berwaldConn F x) ({(0 : E)}ᶜ : Set E) :=
    hF.contDiffOn_berwaldConn hU hx
  let T₁ (i : Fin n) : (E →L[ℝ] E) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ E (basisVec i))
  let T₂ (i : Fin n) : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ E E ℝ) (EuclideanSpace.proj i)).comp
      ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) E) (ContinuousLinearMap.apply ℝ E (basisVec i)))
  have hN_fd : ∀ z ∈ ({(0 : E)}ᶜ : Set E),
      fderiv ℝ (sprayDiv F x) z = ∑ i : Fin n, T₂ i (berwaldConn F x z) := fun z hz ↦ by
    have hz_d : DifferentiableAt ℝ (nonlinearConn F x) z :=
      (hN_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)
    have hterm : ∀ i : Fin n,
        HasFDerivAt (fun y' ↦ nonlinearConn F x y' (basisVec i) i)
          (T₂ i (berwaldConn F x z)) z := fun i ↦ (T₁ i).hasFDerivAt.comp z hz_d.hasFDerivAt
    have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hfd := hsum.fderiv
    change fderiv ℝ (fun y' ↦ ∑ i : Fin n, nonlinearConn F x y' (basisVec i) i) z = _ at hfd
    rw [show sprayDiv F x = fun y' ↦ ∑ i : Fin n, nonlinearConn F x y' (basisVec i) i from
      funext (sprayDiv_apply F x), hfd]
  have heq : fderiv ℝ (sprayDiv F x) =ᶠ[𝓝 y] fun z ↦ ∑ i : Fin n, T₂ i (berwaldConn F x z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz; exact hN_fd z hz
  have hz_d : DifferentiableAt ℝ (berwaldConn F x) y :=
    (hG_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  have hsum2 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
    (T₂ i).hasFDerivAt.comp y hz_d.hasFDerivAt
  have hfd2 := hsum2.fderiv
  change fderiv ℝ (fun z ↦ ∑ i : Fin n, T₂ i (berwaldConn F x z)) y = _ at hfd2
  rw [heq.fderiv_eq, hfd2]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ← berwaldCurvature_def, T₂, ContinuousLinearMap.compL_apply]
  rw [meanBerwaldCurvature_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change berwaldCurvature F x y (basisVec i) v w i =
    berwaldCurvature F x y v w (basisVec i) i
  rw [hF.berwaldCurvature_symm_13 hU hx hy (basisVec i) v w,
    hF.berwaldCurvature_symm_12 hU hx hy w v (basisVec i)]

/-- **Second-Derivative Characterization of Mean Berwald Curvature via `sCurvatureWith`.**
Under the hypotheses of `sCurvatureWith_eq_sprayDiv_sub`,
`meanBerwaldCurvature F x y v w` equals
`(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (sCurvatureWith σ F x)) y v w`. -/
theorem meanBerwaldCurvature_eq_half_fderiv2_sCurvatureWith
    {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 1 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0)
    (v w : EuclideanSpace ℝ (Fin n)) :
    meanBerwaldCurvature F x y v w =
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (sCurvatureWith σ F x)) y v w := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fderiv ℝ (fun z ↦ Real.log (σ z)) x
  have heq1 : fderiv ℝ (sCurvatureWith σ F x) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ (sprayDiv F x) z - L := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    have hsdz : DifferentiableAt ℝ (sprayDiv F x) z :=
      ((hF.contDiffOn_sprayDiv hU hx).contDiffAt
        (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)
    have heqz : sCurvatureWith σ F x =ᶠ[𝓝 z] fun u ↦ sprayDiv F x u - L u := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with u hu
      exact sCurvatureWith_eq_sprayDiv_sub hU hF hσ_cd hσ_pos hx hu
    rw [heqz.fderiv_eq, fderiv_fun_sub hsdz L.differentiableAt, L.hasFDerivAt.fderiv]
  rw [meanBerwaldCurvature_eq_half_fderiv2_sprayDiv hU hF hx hy v w, heq1.fderiv_eq,
    fderiv_sub_const]

end ChernShenAndMeanBerwald

/-! ### 3. Riemannian Vanishing and Isotropic $E$/$S$-Curvature -/

section RiemannianAndIsotropic

variable {n : ℕ}

/-- For a positive-definite matrix `M`, the fundamental matrix of `riemannianNorm M` is `M`
everywhere on `ℝⁿ`. -/
theorem fundamentalMatrix_riemannianNorm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (y : EuclideanSpace ℝ (Fin n)) : fundamentalMatrix (riemannianNorm M) y = M := by
  have hhalf : halfSq (riemannianNorm M) = fun z ↦ (1 / 2 : ℝ) * (z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) :=
    funext fun z ↦ by rw [halfSq_apply, sq_riemannianNorm hM.posSemidef z]; ring
  let ev (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hev : ∀ i (z : EuclideanSpace ℝ (Fin n)), ev i z = z i := fun _ _ ↦ rfl
  have heq_f : halfSq (riemannianNorm M) = fun z ↦
      (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, M i j * (ev i z * ev j z) := by
    ext z; rw [hhalf]; refine congrArg ((1 / 2 : ℝ) * ·) ?_
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hev, hev]; ring
  have hf1 : ∀ z, fderiv ℝ (halfSq (riemannianNorm M)) z =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, M i j • (ev j z • ev i + ev i z • ev j) := fun z ↦ by
    rw [heq_f]
    have h1 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        ((((ev i).hasFDerivAt (x := z)).mul ((ev j).hasFDerivAt (x := z))).const_mul (M i j))
    have h2 := (h1.const_mul (1 / 2 : ℝ)).fderiv
    change fderiv ℝ (fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      M i j * (ev i z * ev j z)) z = _ at h2
    rw [h2]; ext u; simp only [smul_apply, sum_apply, smul_eq_mul, add_apply]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hf2 : ∀ z, fderiv ℝ (fderiv ℝ (halfSq (riemannianNorm M))) z =
      (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n, M i j •
        ((ev j).smulRight (ev i) + (ev i).smulRight (ev j)) := fun z ↦ by
    rw [funext hf1]
    have h1 := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
        (((((ev j).hasFDerivAt (x := z)).smul_const (ev i)).add
          (((ev i).hasFDerivAt (x := z)).smul_const (ev j))).const_smul (M i j))
    have h2 := (h1.const_smul (1 / 2 : ℝ)).fderiv
    change fderiv ℝ (fun x ↦ (1 / 2 : ℝ) • ∑ i : Fin n, ∑ j : Fin n,
      M i j • (ev j x • ev i + ev i x • ev j)) z = _ at h2
    exact h2
  have hsymm : Mᵀ = M := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hevb : ∀ i k : Fin n, ev i (basisVec k) = if i = k then (1 : ℝ) else 0 := fun i k ↦ by
    rw [hev]; simp [basisVec, EuclideanSpace.single]
  ext a b
  rw [fundamentalMatrix_apply, fundamentalTensor_apply, hf2 y]
  simp only [smul_apply, sum_apply, add_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  simp_rw [hevb]
  have hs1 : ∑ i : Fin n, ∑ j : Fin n, M i j *
      ((if j = a then (1 : ℝ) else 0) * (if i = b then 1 else 0) +
        (if i = a then 1 else 0) * (if j = b then 1 else 0)) = M b a + M a b := by
    simp only [mul_add, Finset.sum_add_distrib]
    have hA : ∑ i : Fin n, ∑ j : Fin n,
        M i j * ((if j = a then (1 : ℝ) else 0) * (if i = b then 1 else 0)) = M b a := by
      rw [Finset.sum_eq_single b (fun i _ hib ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hib])
        (by simp)]
      rw [Finset.sum_eq_single a (fun j _ hja ↦ by simp [hja]) (by simp)]; simp
    have hB : ∑ i : Fin n, ∑ j : Fin n,
        M i j * ((if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0)) = M a b := by
      rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hia])
        (by simp)]
      rw [Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb]) (by simp)]; simp
    rw [hA, hB]
  rw [hs1, show M b a = M a b from congrFun (congrFun hsymm a) b]; ring

/-- Every smooth family of positive-definite matrices `A : U → PosDef(n)` induces a smooth Finsler
metric `(x, y) ↦ riemannianNorm (A x) y` on `U`. -/
theorem isSmoothFinslerMetricOn_riemannianMetric
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) :
    IsSmoothFinslerMetricOn (fun x y ↦ riemannianNorm (A x) y) U := by
  refine ⟨?_, fun x hx ↦ isMinkowskiNorm_riemannianNorm (hA_pd x hx)⟩
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  let q : E × E → ℝ := fun p ↦ ∑ i : Fin n, ∑ j : Fin n, p.2 i * (A p.1 i j * p.2 j)
  have hq_cd : ContDiffOn ℝ ∞ q S := by
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
    have hi : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.2 i) S :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn contDiffOn_snd
    have hj : ContDiffOn ℝ ∞ (fun p : E × E ↦ p.2 j) S :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn contDiffOn_snd
    let evM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hij : ContDiffOn ℝ ∞ (fun p : E × E ↦ A p.1 i j) S :=
      evM.contDiff.comp_contDiffOn
        (hA_cd.comp (contDiffOn_fst (s := S)) fun p (hp : p ∈ S) ↦ hp.1)
    exact hi.mul (hij.mul hj)
  have hq_eq : ∀ p : E × E, p ∈ S → riemannianNorm (A p.1) p.2 = Real.sqrt (q p) := fun p _ ↦ by
    rw [riemannianNorm_apply]; congr 1
    simp only [q, dotProduct, mulVec, Finset.mul_sum]
  refine (hq_cd.sqrt fun p hp ↦ ?_).congr hq_eq
  have hpos : 0 < p.2.ofLp ⬝ᵥ (A p.1 *ᵥ p.2.ofLp) := by
    simpa only [star_trivial] using
      (hA_pd p.1 hp.1).dotProduct_mulVec_pos (hp.2 <| WithLp.ofLp_injective 2 ·)
  rw [show q p = p.2.ofLp ⬝ᵥ (A p.1 *ᵥ p.2.ofLp) from by
    simp only [q, dotProduct, mulVec, Finset.mul_sum]]
  exact hpos.ne'

/-- **Riemannian Vanishing of $S$-Curvature.** For a smooth Riemannian metric
`F(x, y) = riemannianNorm (A x) y` with Riemannian volume density `σ(x) = √det(A x)`,
both distortion and $S$-curvature vanish identically. -/
theorem sCurvatureWith_riemannianMetric_eq_zero
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    sCurvatureWith (fun z ↦ Real.sqrt (A z).det) (fun z w ↦ riemannianNorm (A z) w) x y = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set (E × E) := U ×ˢ ({(0 : E)}ᶜ : Set E)
  have hS : IsOpen S := hU.prod isOpen_compl_singleton
  have heq : Function.uncurry (distortionWith (fun z ↦ Real.sqrt (A z).det)
      (fun z w ↦ riemannianNorm (A z) w)) =ᶠ[𝓝 (x, y)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hS.mem_nhds (show (x, y) ∈ S from ⟨hx, hy⟩)] with p hp
    rw [Function.uncurry_apply_pair, distortionWith_def,
      fundamentalMatrix_riemannianNorm (hA_pd p.1 hp.1),
      div_self (Real.sqrt_pos.mpr (hA_pd p.1 hp.1).det_pos).ne', Real.log_one]
  rw [sCurvatureWith_def, heq.fderiv_eq, fderiv_const_apply]; rfl

/-- **Riemannian Spray Divergence Identity (`\eqref{eqn23.0}`).** For a smooth Riemannian metric
`F(x, y) = riemannianNorm (A x) y`,
`sprayDiv F x y = fderiv ℝ (fun z ↦ Real.log (Real.sqrt (A z).det)) x y`
for all `x ∈ U` and `y ≠ 0`. -/
theorem sprayDiv_riemannianMetric
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hy : y ≠ 0) :
    sprayDiv (fun z w ↦ riemannianNorm (A z) w) x y =
      fderiv ℝ (fun z ↦ Real.log (Real.sqrt (A z).det)) x y := by
  have hF := isSmoothFinslerMetricOn_riemannianMetric hA_cd hA_pd
  have hσ_cd : ContDiffOn ℝ 1 (fun z ↦ Real.sqrt (A z).det) U :=
    (((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn hA_cd).of_le
      (by simp)).sqrt fun z hz ↦ (hA_pd z hz).det_pos.ne'
  have h0 := sCurvatureWith_riemannianMetric_eq_zero hU hA_pd hx hy
  rw [sCurvatureWith_eq_sprayDiv_sub hU hF hσ_cd
    (fun z hz ↦ Real.sqrt_pos.mpr (hA_pd z hz).det_pos) hx hy] at h0
  linarith

/-- A Finsler metric `F : ℝⁿ → ℝⁿ → ℝ` has *isotropic $E$-curvature* on `U` with scalar factor
`c : ℝⁿ → ℝ` if `meanBerwaldCurvature F x y = ((n + 1) / 2 * c x) • fderiv ℝ (fderiv ℝ (F x)) y`
for every `x ∈ U` and `y ≠ 0`. -/
def IsIsotropicECurvatureOn (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ≠ 0,
    meanBerwaldCurvature F x y = ((n + 1 : ℝ) / 2 * c x) • fderiv ℝ (fderiv ℝ (F x)) y

/-- Definitional formula for `FinslerGeometry.IsIsotropicECurvatureOn`. -/
theorem isIsotropicECurvatureOn_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsIsotropicECurvatureOn F U c =
      (∀ x ∈ U, ∀ y ≠ 0,
        meanBerwaldCurvature F x y = ((n + 1 : ℝ) / 2 * c x) • fderiv ℝ (fderiv ℝ (F x)) y) := rfl

/-- Characterization of `FinslerGeometry.IsIsotropicECurvatureOn`. -/
@[simp, grind =]
theorem isIsotropicECurvatureOn_iff {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsIsotropicECurvatureOn F U c ↔
      ∀ x ∈ U, ∀ y ≠ 0,
        meanBerwaldCurvature F x y = ((n + 1 : ℝ) / 2 * c x) • fderiv ℝ (fderiv ℝ (F x)) y :=
  Iff.rfl

/-- A Finsler metric `F : ℝⁿ → ℝⁿ → ℝ` has *isotropic $S$-curvature* on `U` relative to a density
`σ` with scalar factor `c : ℝⁿ → ℝ` if `sCurvatureWith σ F x y = (n + 1) * c x * F x y`
for every `x ∈ U` and `y ≠ 0`. -/
def IsIsotropicSCurvatureOn (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ≠ 0, sCurvatureWith σ F x y = (n + 1 : ℝ) * c x * F x y

/-- Definitional formula for `FinslerGeometry.IsIsotropicSCurvatureOn`. -/
theorem isIsotropicSCurvatureOn_def (σ : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsIsotropicSCurvatureOn σ F U c =
      (∀ x ∈ U, ∀ y ≠ 0, sCurvatureWith σ F x y = (n + 1 : ℝ) * c x * F x y) := rfl

/-- Characterization of `FinslerGeometry.IsIsotropicSCurvatureOn`. -/
@[simp, grind =]
theorem isIsotropicSCurvatureOn_iff {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsIsotropicSCurvatureOn σ F U c ↔
      ∀ x ∈ U, ∀ y ≠ 0, sCurvatureWith σ F x y = (n + 1 : ℝ) * c x * F x y :=
  Iff.rfl

/-- **Isotropic $S$-Curvature Implies Isotropic $E$-Curvature.** For any smooth Finsler metric
`F` on open `U` and any positive `C^1` volume density `σ : U → (0, ∞)`, if `F` has isotropic
$S$-curvature relative to `σ` with factor `c`, then `F` has isotropic $E$-curvature with the same
factor `c`. -/
theorem IsIsotropicSCurvatureOn.isIsotropicECurvatureOn
    {σ : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {c : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : IsOpen U) (hF : IsSmoothFinslerMetricOn F U)
    (hσ_cd : ContDiffOn ℝ 1 σ U) (hσ_pos : ∀ z ∈ U, 0 < σ z)
    (hiso : IsIsotropicSCurvatureOn σ F U c) :
    IsIsotropicECurvatureOn F U c := fun x hx y hy ↦ by
  have hFx := hF.2 x hx
  have hF_cd : ContDiffOn ℝ ∞ (F x) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := hFx.contDiffOn
  have heq1 : fderiv ℝ (sCurvatureWith σ F x) =ᶠ[𝓝 y]
      fun z ↦ ((n + 1 : ℝ) * c x) • fderiv ℝ (F x) z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    have hdz : DifferentiableAt ℝ (F x) z :=
      (hF_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)
    have heqz : sCurvatureWith σ F x =ᶠ[𝓝 z] fun u ↦ ((n + 1 : ℝ) * c x) * F x u := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with u hu; exact hiso x hx u hu
    rw [heqz.fderiv_eq, fderiv_const_mul hdz]
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (F x)) y :=
    ((hF_cd.fderiv_of_isOpen isOpen_compl_singleton (m := ∞) (by simp)).contDiffAt
      (isOpen_compl_singleton.mem_nhds hy)).differentiableAt (by simp)
  ext v w
  rw [meanBerwaldCurvature_eq_half_fderiv2_sCurvatureWith hU hF hσ_cd hσ_pos hx hy v w,
    heq1.fderiv_eq, fderiv_fun_const_smul hd_fderiv]
  simp only [smul_apply, smul_eq_mul]; ring

end RiemannianAndIsotropic

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On `EuclideanSpace ℝ (Fin n)`, `sCurvatureWith (fun _ ↦ 1)` of the Euclidean metric
vanishes identically. -/
theorem sCurvatureWith_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sCurvatureWith (fun _ ↦ (1 : ℝ)) (fun (_ w : EuclideanSpace ℝ (Fin n)) ↦ ‖w‖) x y = 0 := by
  have h0 : Function.uncurry (distortionWith (fun _ ↦ (1 : ℝ))
      (fun (_ w : EuclideanSpace ℝ (Fin n)) ↦ ‖w‖)) = fun _ ↦ (0 : ℝ) := by
    ext p
    rw [Function.uncurry_apply_pair, distortionWith_def, fundamentalMatrix_norm, Matrix.det_one,
      Real.sqrt_one, div_one, Real.log_one]
  rw [sCurvatureWith_def, h0, fderiv_const_apply]; rfl

/-- On `EuclideanSpace ℝ (Fin n)`, `sprayDiv` of the Euclidean metric vanishes identically. -/
theorem sprayDiv_euclidean {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sprayDiv (fun (_ w : EuclideanSpace ℝ (Fin n)) ↦ ‖w‖) x y = 0 := by
  simp [nonlinearConn_euclidean]

/-- Every smooth Riemannian metric has isotropic $S$-curvature (`c = 0`) relative to its
Riemannian volume density `x ↦ √det(A x)`. -/
theorem isIsotropicSCurvatureOn_riemannianMetric {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) :
    IsIsotropicSCurvatureOn (fun z ↦ Real.sqrt (A z).det) (fun z w ↦ riemannianNorm (A z) w)
      U (fun _ ↦ 0) := fun x hx y hy ↦ by
  rw [sCurvatureWith_riemannianMetric_eq_zero hU hA_pd hx hy, mul_zero, zero_mul]

/-- Every smooth Riemannian metric has isotropic $E$-curvature with `c = 0`. -/
theorem isIsotropicECurvatureOn_riemannianMetric {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hA_cd : ContDiffOn ℝ ∞ A U)
    (hA_pd : ∀ x ∈ U, (A x).PosDef) :
    IsIsotropicECurvatureOn (fun z w ↦ riemannianNorm (A z) w) U (fun _ ↦ 0) :=
  (isIsotropicSCurvatureOn_riemannianMetric hU hA_pd).isIsotropicECurvatureOn hU
    (isSmoothFinslerMetricOn_riemannianMetric hA_cd hA_pd)
    ((((Matrix.contDiff_det (𝕜 := ℝ) (n := Fin n) (r := ∞)).comp_contDiffOn hA_cd).of_le
      (by simp)).sqrt fun z hz ↦ (hA_pd z hz).det_pos.ne')
    (fun z hz ↦ Real.sqrt_pos.mpr (hA_pd z hz).det_pos)

/-- Separating sharpness witness: on `ℝ²`, the Euclidean metric has isotropic $E$-curvature
(`c = 0`), yet relative to the non-constant smooth positive density `σ(x) = exp (x 0)` it
satisfies `sCurvatureWith σ F x y = -y 0` and fails isotropic $S$-curvature for every scalar
function `c`. -/
theorem not_isotropicSCurvature_euclidean_exp :
    ¬ ∃ c : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsIsotropicSCurvatureOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (z 0))
        (fun (_ w : EuclideanSpace ℝ (Fin 2)) ↦ ‖w‖) Set.univ c := by
  rintro ⟨c, hc⟩
  let σ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.exp (z 0)
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ w ↦ ‖w‖
  let pr : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hσ_cd : ContDiffOn ℝ 1 σ Set.univ := (pr.contDiff.exp).contDiffOn
  have hF : IsSmoothFinslerMetricOn F Set.univ := isSmoothFinslerMetric_euclidean
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 0; simp [e₀, EuclideanSpace.single] at h
  have hS : ∀ y ≠ (0 : EuclideanSpace ℝ (Fin 2)), sCurvatureWith σ F 0 y = -y 0 := fun y hy ↦ by
    rw [sCurvatureWith_eq_sprayDiv_sub isOpen_univ hF hσ_cd (fun z _ ↦ Real.exp_pos _)
        (mem_univ 0) hy, sprayDiv_euclidean, zero_sub]
    have hlog : (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.log (σ z)) = pr :=
      funext fun z ↦ Real.log_exp (z 0)
    rw [hlog]; exact congrArg Neg.neg (DFunLike.congr_fun (pr.hasFDerivAt (x := 0)).fderiv y)
  have hpos := hc 0 (mem_univ 0) e₀ he₀
  have hneg := hc 0 (mem_univ 0) (-e₀) (neg_ne_zero.mpr he₀)
  rw [hS e₀ he₀] at hpos; rw [hS (-e₀) (neg_ne_zero.mpr he₀)] at hneg
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he0_coord : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
  simp only [norm_neg, he0_norm, mul_one, PiLp.neg_apply] at hpos hneg
  change -e₀ 0 = (↑2 + 1) * c 0 at hpos
  change - -(e₀ 0) = (↑2 + 1) * c 0 at hneg
  rw [he0_coord] at hpos hneg; linarith

/-- Totalized-value guard witness: for `σ = 0`, division by `0` and `Real.log 0 = 0` cause
`distortionWith (fun _ ↦ 0) F x y = 0` everywhere, illustrating why `0 < σ z` must be guarded. -/
theorem distortionWith_zero_sigma {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : distortionWith (fun _ ↦ (0 : ℝ)) F x y = 0 := by
  simp

end Witnesses

end FinslerGeometry
