/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.DarbouxPolynomial.Continuous
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Inverse-Density Measure Preservation, Liouville–Jacobi Flow Theory, and Divergence-Free Flows

Measure-theoretic consequences of discrete and continuous Darboux relations on `ι → ℝ`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
Jacobian determinant bridges, discrete inverse-density and `IsVolumePreservingMap` measure
preservation, the variational Jacobian ODE and Liouville–Jacobi determinant formula, continuous
flow measure preservation and Liouville's theorem for `IsDivergenceFree` vector fields, and
non-vacuity witnesses on `{x : Fin 1 → ℝ | x 0 ≠ 0}`.

## Main definitions

* `ODE.exampleScalingFlow`: one-dimensional exponential scaling flow
  `(t, x) ↦ (fun _ ↦ exp t * x 0)` on `Fin 1 → ℝ`.

## Main results

* **Jacobian determinant and measurability bridges**:
  `ODE.det_toLinearMap_fderiv_eq_det_jacobianMatrix`, `ODE.det_fderiv_eq_det_jacobianMatrix`,
  `ODE.measurableSet_image_of_differentiableAt`, `ODE.invDensityMeasure_one`.
* **Discrete inverse-density and volume-preserving maps**:
  `ODE.invDensityMeasure_image_eq`, `ODE.IsDiscreteDarbouxOn.invDensityMeasure_image_eq`,
  `ODE.measurePreserving_restrict_invDensityMeasure`, `ODE.map_restrict_invDensityMeasure_eq`,
  `ODE.measurePreserving_invDensityMeasure_restrict`,
  `ODE.measurePreserving_restrict_volume_of_isVolumePreservingMap`.
* **Variational ODE and Liouville–Jacobi formula**:
  `ODE.hasDerivAt_jacobianMatrix_flow`, `ODE.det_jacobianMatrix_flow_eq_exp_integral`,
  `ODE.det_jacobianMatrix_flow_ne_zero`.
* **Continuous flow Darboux preservation and Liouville's theorem**:
  `ODE.darboux_flow_eq_det_jacobianMatrix_mul`, `ODE.invDensityMeasure_image_flow_eq`,
  `ODE.measurePreserving_restrict_flow_invDensityMeasure`,
  `ODE.isContinuousDarbouxOn_one_of_isDivergenceFree`,
  `ODE.measurePreserving_restrict_flow_volume_of_isDivergenceFree`.
* **Non-vacuity witnesses**:
  `ODE.measurePreserving_exampleLinearMap_witness`,
  `ODE.measurePreserving_exampleScalingFlow_witness`.

## References

* C. Christopher, J. Llibre, C. Pantazi, and X. Zhang, *Darboux integrability and invariant
  algebraic curves for planar polynomial systems*, J. Phys. A **35** (2002), no. 10, 2457–2476,
  `doi:10.1088/0305-4470/35/10/310`.
* J. Chavarriga, H. Giacomini, J. Giné, and J. Llibre, *Darboux integrability and the inverse
  integrating factor*, J. Differential Equations **194** (2003), no. 1, 116–139,
  `doi:10.1016/s0022-0396(03)00190-6`.
* J. Llibre and X. Zhang, *Darboux theory of integrability in $\mathbb{C}^n$ taking into account
  the multiplicity*, J. Differential Equations **246** (2008), no. 2, 541–551,
  `doi:10.1016/j.jde.2008.07.020`.
* M. Han and P. Yu, *Normal Forms, Melnikov Functions and Bifurcations of Limit Cycles*, Springer,
  2012, `doi:10.1007/978-1-4471-2918-9`, ISBN `978-1-4471-2917-2`.
* V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*, 2nd ed.,
  Springer, 1988, `doi:10.1007/978-1-4612-1037-5`, ISBN `978-1-4612-6994-6`.
* G. R. W. Quispel, D. I. McLaren, C. Evripidou, *Deducing properties of ODEs from their
  discretization*, arXiv:2104.05951 (2021) (source licensed under CC BY 4.0).

## Tags

Darboux polynomial, inverse-density measure, Liouville's theorem, divergence-free vector field,
measure-preserving flow
-/

public section

namespace ODE

open MeasureTheory Filter Set
open NumericalAnalysis (jacobianMatrix IsVolumePreservingMap IsDivergenceFree)
open scoped BigOperators Matrix Matrix.Norms.Operator Topology ContDiff

/-! ## 1. Jacobian Determinants and Discrete Inverse-Density Measure Preservation -/

/-- If `ϕ` is differentiable and injective on a measurable set `s`, then `ϕ '' s` is measurable. -/
theorem measurableSet_image_of_differentiableAt {ι : Type*} [Finite ι]
    {ϕ : (ι → ℝ) → (ι → ℝ)} {s : Set (ι → ℝ)} (hs : MeasurableSet s)
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ ϕ x) (hinj : Set.InjOn ϕ s) :
    MeasurableSet (ϕ '' s) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact measurable_image_of_fderivWithin hs
    (fun x hx ↦ (hdiff x hx).hasFDerivAt.hasFDerivWithinAt) hinj

/-- The inverse-density measure for constant density `1` equals Lebesgue `volume`. -/
@[simp, grind =] theorem invDensityMeasure_one {ι : Type*} [Fintype ι] :
    invDensityMeasure (fun _ : ι → ℝ ↦ (1 : ℝ)) = volume := by
  rw [invDensityMeasure_def]
  simp only [abs_one, inv_one, ENNReal.ofReal_one]
  exact withDensity_one

section DiscreteAndFlow
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear-map determinant of `fderiv ℝ ϕ x` coincides with `(jacobianMatrix ϕ x).det`. -/
theorem det_toLinearMap_fderiv_eq_det_jacobianMatrix (ϕ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    LinearMap.det (fderiv ℝ ϕ x).toLinearMap = (jacobianMatrix ϕ x).det := by
  rw [NumericalAnalysis.jacobianMatrix_def, LinearMap.det_toMatrix']

/-- The continuous-linear-map determinant `(fderiv ℝ ϕ x).det` equals `(jacobianMatrix ϕ x).det`. -/
@[simp, grind =] theorem det_fderiv_eq_det_jacobianMatrix (ϕ : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    (fderiv ℝ ϕ x).det = (jacobianMatrix ϕ x).det := by
  rw [ContinuousLinearMap.det, ← det_toLinearMap_fderiv_eq_det_jacobianMatrix]

/-- **Setwise inverse-density measure preservation** for a discrete Darboux function with
Jacobian-determinant cofactor on a measurable set `s`. -/
theorem invDensityMeasure_image_eq {ϕ : (ι → ℝ) → (ι → ℝ)} {p : (ι → ℝ) → ℝ} {s : Set (ι → ℝ)}
    (hs : MeasurableSet s) (hdiff : ∀ x ∈ s, DifferentiableAt ℝ ϕ x) (hinj : Set.InjOn ϕ s)
    (hdarb : IsDiscreteDarbouxFunOn ϕ s p (fun x ↦ (jacobianMatrix ϕ x).det))
    (hp : ∀ x ∈ s, p x ≠ 0) (hJ : ∀ x ∈ s, (jacobianMatrix ϕ x).det ≠ 0) :
    MeasurableSet (ϕ '' s) ∧ invDensityMeasure p (ϕ '' s) = invDensityMeasure p s := by
  have hf' : ∀ x ∈ s, HasFDerivWithinAt ϕ (fderiv ℝ ϕ x) s x :=
    fun x hx ↦ (hdiff x hx).hasFDerivAt.hasFDerivWithinAt
  have himg : MeasurableSet (ϕ '' s) := measurable_image_of_fderivWithin hs hf' hinj
  refine ⟨himg, ?_⟩
  rw [invDensityMeasure_apply p himg, invDensityMeasure_apply p hs,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hf' hinj]
  refine setLIntegral_congr_fun hs fun x hx ↦ ?_
  rw [det_fderiv_eq_det_jacobianMatrix]
  set J := (jacobianMatrix ϕ x).det
  have hdarb_x : p (ϕ x) = J * p x := (isDiscreteDarbouxFunOn_iff.mp hdarb) x hx
  have hpϕ : p (ϕ x) ≠ 0 := by rw [hdarb_x]; exact mul_ne_zero (hJ x hx) (hp x hx)
  rw [← ENNReal.ofReal_mul (abs_nonneg J)]
  congr 1
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
    div_eq_div_iff (abs_ne_zero.mpr hpϕ) (abs_ne_zero.mpr (hp x hx)),
    one_mul, hdarb_x, abs_mul]

/-- Polynomial specialization of `ODE.invDensityMeasure_image_eq`. -/
theorem IsDiscreteDarbouxOn.invDensityMeasure_image_eq {ϕ : (ι → ℝ) → (ι → ℝ)}
    {P : MvPolynomial ι ℝ} {s : Set (ι → ℝ)}
    (hP : IsDiscreteDarbouxOn ϕ s P (fun x ↦ (jacobianMatrix ϕ x).det))
    (hs : MeasurableSet s) (hdiff : ∀ x ∈ s, DifferentiableAt ℝ ϕ x) (hinj : Set.InjOn ϕ s)
    (hP₀ : ∀ x ∈ s, MvPolynomial.eval x P ≠ 0) (hJ : ∀ x ∈ s, (jacobianMatrix ϕ x).det ≠ 0) :
    MeasurableSet (ϕ '' s) ∧
      invDensityMeasure (fun x ↦ MvPolynomial.eval x P) (ϕ '' s) =
        invDensityMeasure (fun x ↦ MvPolynomial.eval x P) s :=
  ODE.invDensityMeasure_image_eq hs hdiff hinj
    (isDiscreteDarbouxFunOn_iff.mpr (isDiscreteDarbouxOn_iff.mp hP)) hP₀ hJ

/-- **Subtype `MeasurePreserving` on an invariant domain** for `(invDensityMeasure p).comap val`. -/
theorem measurePreserving_restrict_invDensityMeasure {ϕ : (ι → ℝ) → (ι → ℝ)} {p : (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : MeasurableSet U) (hmaps : Set.MapsTo ϕ U U) (hinj : Set.InjOn ϕ U)
    (hsurj : Set.SurjOn ϕ U U) (hdiff : ∀ x ∈ U, DifferentiableAt ℝ ϕ x)
    (hdarb : IsDiscreteDarbouxFunOn ϕ U p (fun x ↦ (jacobianMatrix ϕ x).det))
    (hp : ∀ x ∈ U, p x ≠ 0) (hJ : ∀ x ∈ U, (jacobianMatrix ϕ x).det ≠ 0) :
    MeasurePreserving (hmaps.restrict ϕ U U)
      ((invDensityMeasure p).comap Subtype.val) ((invDensityMeasure p).comap Subtype.val) := by
  let f : U → U := hmaps.restrict ϕ U U
  have hd_on : DifferentiableOn ℝ ϕ U := fun x hx ↦ (hdiff x hx).differentiableWithinAt
  have hf_meas : Measurable f := (hd_on.continuousOn.mapsToRestrict hmaps).measurable
  refine ⟨hf_meas, Measure.ext fun A hA ↦ ?_⟩
  have hsub_emb : MeasurableEmbedding (Subtype.val : U → ι → ℝ) :=
    MeasurableEmbedding.subtypeVal hU
  rw [Measure.map_apply hf_meas hA, hsub_emb.comap_apply, hsub_emb.comap_apply]
  set s : Set (ι → ℝ) := Subtype.val '' (f ⁻¹' A)
  have hs_meas : MeasurableSet s := hsub_emb.measurableSet_image.mpr (hf_meas hA)
  have hs_sub : s ⊆ U := by rintro _ ⟨x, -, rfl⟩; exact x.property
  have himg_eq : ϕ '' s = Subtype.val '' A := by
    ext y; constructor
    · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩; exact ⟨f x, hxA, rfl⟩
    · rintro ⟨z, hzA, rfl⟩
      obtain ⟨x₀, hx₀U, hx₀⟩ := hsurj z.property
      refine ⟨x₀, ⟨⟨x₀, hx₀U⟩, ?_, rfl⟩, hx₀⟩
      have hfx : f ⟨x₀, hx₀U⟩ = z := Subtype.ext hx₀
      simpa only [Set.mem_preimage, hfx] using hzA
  have hdarb_s : IsDiscreteDarbouxFunOn ϕ s p (fun x ↦ (jacobianMatrix ϕ x).det) :=
    isDiscreteDarbouxFunOn_iff.mpr fun x hx ↦ (isDiscreteDarbouxFunOn_iff.mp hdarb) x (hs_sub hx)
  have hpres := (invDensityMeasure_image_eq hs_meas (fun x hx ↦ hdiff x (hs_sub hx))
    (hinj.mono hs_sub) hdarb_s (fun x hx ↦ hp x (hs_sub hx)) (fun x hx ↦ hJ x (hs_sub hx))).2
  rw [← himg_eq, hpres]

/-- **Pushforward invariance** of `(invDensityMeasure p).restrict U` along `ϕ`. -/
theorem map_restrict_invDensityMeasure_eq {ϕ : (ι → ℝ) → (ι → ℝ)} {p : (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hU : MeasurableSet U) (hmaps : Set.MapsTo ϕ U U) (hinj : Set.InjOn ϕ U)
    (hsurj : Set.SurjOn ϕ U U) (hdiff : ∀ x ∈ U, DifferentiableAt ℝ ϕ x)
    (hdarb : IsDiscreteDarbouxFunOn ϕ U p (fun x ↦ (jacobianMatrix ϕ x).det))
    (hp : ∀ x ∈ U, p x ≠ 0) (hJ : ∀ x ∈ U, (jacobianMatrix ϕ x).det ≠ 0) :
    Measure.map ϕ ((invDensityMeasure p).restrict U) = (invDensityMeasure p).restrict U := by
  have hmp_sub := measurePreserving_restrict_invDensityMeasure hU hmaps hinj hsurj hdiff hdarb hp hJ
  have hmp_coe : MeasurePreserving (Subtype.val : U → ι → ℝ)
      ((invDensityMeasure p).comap Subtype.val) ((invDensityMeasure p).restrict U) :=
    measurePreserving_subtypeVal hU
  have hd_on : DifferentiableOn ℝ ϕ U := fun x hx ↦ (hdiff x hx).differentiableWithinAt
  have haem_map : AEMeasurable ϕ
      (Measure.map (Subtype.val : U → ι → ℝ) ((invDensityMeasure p).comap Subtype.val)) := by
    rw [hmp_coe.map_eq]; exact hd_on.continuousOn.aemeasurable hU
  calc
    Measure.map ϕ ((invDensityMeasure p).restrict U)
      = Measure.map ϕ (Measure.map (Subtype.val : U → ι → ℝ)
          ((invDensityMeasure p).comap Subtype.val)) := by rw [hmp_coe.map_eq]
    _ = Measure.map (ϕ ∘ (Subtype.val : U → ι → ℝ))
          ((invDensityMeasure p).comap Subtype.val) :=
        AEMeasurable.map_map_of_aemeasurable haem_map measurable_subtypeVal.aemeasurable
    _ = Measure.map ((Subtype.val : U → ι → ℝ) ∘ hmaps.restrict ϕ U U)
          ((invDensityMeasure p).comap Subtype.val) := rfl
    _ = Measure.map (Subtype.val : U → ι → ℝ)
          (Measure.map (hmaps.restrict ϕ U U) ((invDensityMeasure p).comap Subtype.val)) := by
        rw [← Measure.map_map measurable_subtypeVal hmp_sub.measurable]
    _ = (invDensityMeasure p).restrict U := by rw [hmp_sub.map_eq, hmp_coe.map_eq]

/-- **Ambient `MeasurePreserving`** on `(invDensityMeasure p).restrict U` for measurable `ϕ`. -/
theorem measurePreserving_invDensityMeasure_restrict {ϕ : (ι → ℝ) → (ι → ℝ)} {p : (ι → ℝ) → ℝ}
    {U : Set (ι → ℝ)} (hmeas : Measurable ϕ) (hU : MeasurableSet U) (hmaps : Set.MapsTo ϕ U U)
    (hinj : Set.InjOn ϕ U) (hsurj : Set.SurjOn ϕ U U) (hdiff : ∀ x ∈ U, DifferentiableAt ℝ ϕ x)
    (hdarb : IsDiscreteDarbouxFunOn ϕ U p (fun x ↦ (jacobianMatrix ϕ x).det))
    (hp : ∀ x ∈ U, p x ≠ 0) (hJ : ∀ x ∈ U, (jacobianMatrix ϕ x).det ≠ 0) :
    MeasurePreserving ϕ ((invDensityMeasure p).restrict U) ((invDensityMeasure p).restrict U) :=
  ⟨hmeas, map_restrict_invDensityMeasure_eq hU hmaps hinj hsurj hdiff hdarb hp hJ⟩

/-- **Volume preservation for `IsVolumePreservingMap`** on a measurable invariant domain `U`. -/
theorem measurePreserving_restrict_volume_of_isVolumePreservingMap {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} (hϕ : IsVolumePreservingMap ϕ) (hU : MeasurableSet U)
    (hmaps : Set.MapsTo ϕ U U) (hinj : Set.InjOn ϕ U) (hsurj : Set.SurjOn ϕ U U) :
    MeasurePreserving (hmaps.restrict ϕ U U)
        (volume.comap Subtype.val) (volume.comap Subtype.val) ∧
      MeasurePreserving ϕ (volume.restrict U) (volume.restrict U) := by
  have hdarb : IsDiscreteDarbouxFunOn ϕ U (fun _ ↦ (1 : ℝ)) (fun x ↦ (jacobianMatrix ϕ x).det) :=
    isDiscreteDarbouxFunOn_iff.mpr fun x _ ↦ by rw [hϕ.2 x, one_mul]
  have hJ : ∀ x ∈ U, (jacobianMatrix ϕ x).det ≠ 0 := fun x _ ↦ by rw [hϕ.2 x]; exact one_ne_zero
  refine ⟨?_, ?_⟩
  · simpa only [invDensityMeasure_one] using measurePreserving_restrict_invDensityMeasure
      hU hmaps hinj hsurj (fun x _ ↦ hϕ.1 x) hdarb (fun _ _ ↦ one_ne_zero) hJ
  · simpa only [invDensityMeasure_one] using measurePreserving_invDensityMeasure_restrict
      hϕ.1.continuous.measurable hU hmaps hinj hsurj (fun x _ ↦ hϕ.1 x) hdarb
      (fun _ _ ↦ one_ne_zero) hJ

/-! ## 2. Liouville–Jacobi Flow Theory and Continuous Measure Preservation -/

private noncomputable def clmToMatrixCLM :
    ((ι → ℝ) →L[ℝ] (ι → ℝ)) →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ LinearMap.toMatrix' L.toLinearMap
      map_add' := fun _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun _ _ ↦ by
        simp only [ContinuousLinearMap.toLinearMap_smul, map_smul, RingHom.id_apply] }
    1 (fun L ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, Matrix.linfty_opNorm_toMatrix, le_refl])

private theorem continuousOn_jacobianMatrix_of_contDiffOn {U : Set (ι → ℝ)} (hU : IsOpen U)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (jacobianMatrix f) U :=
  (clmToMatrixCLM (ι := ι)).continuous.comp_continuousOn fun y hy ↦
    (((hf y hy).contDiffAt (hU.mem_nhds hy)).fderiv_right (m := (0 : ℕ∞ω))
      (by norm_num)).continuousAt.continuousWithinAt

omit [DecidableEq ι] in
private theorem differentiableAt_flow_time {U : Set (ι → ℝ)} (hU : IsOpen U) {J : Set ℝ}
    (hJ : IsOpen J) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hΦ : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : ι → ℝ} (hx : x ∈ U) : DifferentiableAt ℝ (Φ t) x :=
  (((hΦ (t, x) ⟨ht, hx⟩).contDiffAt
    ((hJ.prod hU).mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp) |>.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).differentiableAt

/-- **Variational equation for the flow Jacobian:**
$\frac{d}{dt} J_{\Phi_t}(x) = J_f(\Phi_t(x)) J_{\Phi_t}(x)$. -/
theorem hasDerivAt_jacobianMatrix_flow {U : Set (ι → ℝ)} (hU : IsOpen U) {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ContDiffOn ℝ 1 f U) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)} {J : Set ℝ} (hJ_open : IsOpen J)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    (hΦ_maps : ∀ t ∈ J, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) J)
    {t : ℝ} (ht : t ∈ J) {x : ι → ℝ} (hx : x ∈ U) :
    HasDerivAt (fun s ↦ jacobianMatrix (Φ s) x)
      (jacobianMatrix f (Φ t x) * jacobianMatrix (Φ t) x) t := by
  -- Step 1: Compute time and space partial Fréchet derivatives of `Ψ(s, y) = Φ s y`.
  let Ψ : ℝ × (ι → ℝ) → (ι → ℝ) := fun q ↦ Φ q.1 q.2
  have hJU : IsOpen (J ×ˢ U) := hJ_open.prod hU
  have hΨ_at : ContDiffAt ℝ 2 Ψ (t, x) :=
    (hΦ_smooth (t, x) ⟨ht, hx⟩).contDiffAt (hJU.mem_nhds ⟨ht, hx⟩)
  have hΨ_diff : ∀ s ∈ J, ∀ y ∈ U, DifferentiableAt ℝ Ψ (s, y) := fun s hs y hy ↦
    ((hΦ_smooth (s, y) ⟨hs, hy⟩).contDiffAt (hJU.mem_nhds ⟨hs, hy⟩)).differentiableAt (by simp)
  have hΨ_fst : ∀ s ∈ J, ∀ y ∈ U, fderiv ℝ Ψ (s, y) (1, 0) = f (Φ s y) := fun s hs y hy ↦ by
    have hg : HasDerivAt (fun τ : ℝ ↦ (τ, y)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have hcomp : HasDerivAt (Ψ ∘ fun τ : ℝ ↦ (τ, y)) (fderiv ℝ Ψ (s, y) (1, 0)) s :=
      (hΨ_diff s hs y hy).hasFDerivAt.comp_hasDerivAt s hg
    exact hcomp.unique ((hΦ_ode y hy s hs).hasDerivAt (hJ_open.mem_nhds hs))
  have hΨ_snd : ∀ s ∈ J, ∀ y ∈ U,
      fderiv ℝ (Φ s) y = (fderiv ℝ Ψ (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) :=
    fun s hs y hy ↦ ((hΨ_diff s hs y hy).hasFDerivAt.comp y
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y))).fderiv
  -- Step 2: Differentiate `s ↦ fderiv ℝ (Φ s) x` via mixed second derivatives and Schwarz symmetry.
  have hdΨ : DifferentiableAt ℝ (fderiv ℝ Ψ) (t, x) :=
    (hΨ_at.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ Ψ (t, x) := hΨ_at.isSymmSndFDerivAt (by simp)
  let compInr := (ContinuousLinearMap.compL ℝ (ι → ℝ) (ℝ × (ι → ℝ)) (ι → ℝ)).flip
    (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ))
  have hpath_s : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hderiv_s : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (Φ s) x)
      (compInr (fderiv ℝ (fderiv ℝ Ψ) (t, x) (1, 0))) t :=
    (compInr.hasFDerivAt.comp_hasDerivAt t (hdΨ.hasFDerivAt.comp_hasDerivAt t
      hpath_s)).congr_of_eventuallyEq
      (Filter.Eventually.mono (hJ_open.mem_nhds ht) fun s hs ↦ hΨ_snd s hs x hx)
  let eval10 := ContinuousLinearMap.apply ℝ (ι → ℝ) ((1 : ℝ), (0 : ι → ℝ))
  have hfderiv_y1 := eval10.hasFDerivAt.comp x (hdΨ.hasFDerivAt.comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)))
  have hf_diff : DifferentiableAt ℝ f (Φ t x) :=
    ((hf (Φ t x) (hΦ_maps t ht x hx)).contDiffAt
      (hU.mem_nhds (hΦ_maps t ht x hx))).differentiableAt one_ne_zero
  have hfderiv_y2 := hf_diff.hasFDerivAt.comp x
    (differentiableAt_flow_time hU hJ_open hΦ_smooth ht hx).hasFDerivAt
  have hclm_eq := (hfderiv_y1.congr_of_eventuallyEq
    (Filter.Eventually.mono (hU.mem_nhds hx) fun y hy ↦ (hΨ_fst t ht y hy).symm)).unique hfderiv_y2
  -- Step 3: Identify the mixed derivative with `D(f)(Φ t x) ∘ D(Φ t)(x)` and pass to matrices.
  have htarget_eq : compInr (fderiv ℝ (fderiv ℝ Ψ) (t, x) (1, 0)) =
      (fderiv ℝ f (Φ t x)).comp (fderiv ℝ (Φ t) x) := by
    rw [← hclm_eq]; ext v i; exact congrFun (hsymm.eq (1, 0) (0, v)) i
  rw [htarget_eq] at hderiv_s
  refine ((clmToMatrixCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt t hderiv_s).congr_deriv ?_
  exact LinearMap.toMatrix'_comp (fderiv ℝ f (Φ t x)).toLinearMap (fderiv ℝ (Φ t) x).toLinearMap

/-- **Liouville–Jacobi exponential determinant formula:**
$\det J_{\Phi_t}(x) = \exp\!\left(\int_0^t \mathrm{div}\, f(\Phi_s(x))\,ds\right)$. -/
theorem det_jacobianMatrix_flow_eq_exp_integral {U : Set (ι → ℝ)} (hU : IsOpen U)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContDiffOn ℝ 1 f U) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t ∈ J, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) J)
    {t : ℝ} (ht : t ∈ J) {x : ι → ℝ} (hx : x ∈ U) :
    (jacobianMatrix (Φ t) x).det = Real.exp (∫ s in (0 : ℝ)..t, vectorFieldDiv f (Φ s x)) := by
  have hγ_cont : ContinuousOn (fun s ↦ Φ s x) J :=
    fun s hs ↦ ((hΦ_ode x hx s hs).hasDerivAt (hJ_open.mem_nhds hs)).continuousAt.continuousWithinAt
  have hA_cont : ContinuousOn (fun s ↦ jacobianMatrix f (Φ s x)) J :=
    (continuousOn_jacobianMatrix_of_contDiffOn hU hf).comp hγ_cont fun s hs ↦ hΦ_maps s hs x hx
  have hX_deriv : ∀ s ∈ J, HasDerivWithinAt (fun τ ↦ jacobianMatrix (Φ τ) x)
      (jacobianMatrix f (Φ s x) * jacobianMatrix (Φ s) x) J s := fun s hs ↦
    (hasDerivAt_jacobianMatrix_flow hU hf hJ_open hΦ_smooth hΦ_maps hΦ_ode hs hx).hasDerivWithinAt
  have hΦ0_eq : Φ 0 =ᶠ[𝓝 x] id := Filter.Eventually.mono (hU.mem_nhds hx) hΦ_zero
  have hJ0 : jacobianMatrix (Φ 0) x = 1 := by
    rw [NumericalAnalysis.jacobianMatrix_def, hΦ0_eq.fderiv_eq,
      ← NumericalAnalysis.jacobianMatrix_def, NumericalAnalysis.jacobianMatrix_id]
  simpa only [hJ0, Matrix.det_one, mul_one, vectorFieldDiv_apply] using
    Matrix.det_eq_exp_integral_trace_mul hJ_ord hA_cont hX_deriv h0 ht

/-- Nonvanishing of the flow Jacobian determinant on `J × U`. -/
theorem det_jacobianMatrix_flow_ne_zero {U : Set (ι → ℝ)} (hU : IsOpen U) {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ContDiffOn ℝ 1 f U) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)} {J : Set ℝ} (hJ_open : IsOpen J)
    (hJ_ord : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t ∈ J, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) J)
    {t : ℝ} (ht : t ∈ J) {x : ι → ℝ} (hx : x ∈ U) :
    (jacobianMatrix (Φ t) x).det ≠ 0 := by
  rw [det_jacobianMatrix_flow_eq_exp_integral hU hf hJ_open hJ_ord h0
    hΦ_smooth hΦ_zero hΦ_maps hΦ_ode ht hx]
  exact Real.exp_ne_zero _

/-- **Continuous-to-discrete Darboux bridge along a flow with divergence cofactor.** -/
theorem darboux_flow_eq_det_jacobianMatrix_mul {U : Set (ι → ℝ)} (hU : IsOpen U)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContDiffOn ℝ 1 f U) {p : (ι → ℝ) → ℝ}
    (hp : IsContinuousDarbouxOn f U p (vectorFieldDiv f)) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t ∈ J, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) J)
    {t : ℝ} (ht : t ∈ J) {x : ι → ℝ} (hx : x ∈ U) :
    p (Φ t x) = (jacobianMatrix (Φ t) x).det * p x := by
  have hdiv_cont : ContinuousOn (vectorFieldDiv f) U :=
    (continuous_id.matrix_trace.comp_continuousOn
      (continuousOn_jacobianMatrix_of_contDiffOn hU hf)).congr
        fun y _ ↦ vectorFieldDiv_apply f y
  have hγ_cont : ContinuousOn (fun s ↦ Φ s x) J :=
    fun s hs ↦ ((hΦ_ode x hx s hs).hasDerivAt (hJ_open.mem_nhds hs)).continuousAt.continuousWithinAt
  have hsol := hp.eq_exp_integral_mul hJ_ord
    (hdiv_cont.comp hγ_cont fun s hs ↦ hΦ_maps s hs x hx) (hΦ_ode x hx)
    (fun s hs ↦ hΦ_maps s hs x hx) h0 ht
  rwa [hΦ_zero x hx, ← det_jacobianMatrix_flow_eq_exp_integral hU hf hJ_open hJ_ord h0
    hΦ_smooth hΦ_zero hΦ_maps hΦ_ode ht hx] at hsol

/-- **Setwise inverse-density measure preservation along a continuous flow.** -/
theorem invDensityMeasure_image_flow_eq {U : Set (ι → ℝ)} (hU : IsOpen U) {f : (ι → ℝ) → (ι → ℝ)}
    (hf : ContDiffOn ℝ 1 f U) {p : (ι → ℝ) → ℝ}
    (hp : IsContinuousDarbouxOn f U p (vectorFieldDiv f)) {Φ : ℝ → (ι → ℝ) → (ι → ℝ)} {J : Set ℝ}
    (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (J ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t ∈ J, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) J)
    {t : ℝ} (ht : t ∈ J) {s : Set (ι → ℝ)} (hs : MeasurableSet s)
    (hs_sub : s ⊆ { x ∈ U | p x ≠ 0 }) (hinj : Set.InjOn (Φ t) s) :
    MeasurableSet (Φ t '' s) ∧ invDensityMeasure p (Φ t '' s) = invDensityMeasure p s :=
  invDensityMeasure_image_eq hs
    (fun _ hx ↦ differentiableAt_flow_time hU hJ_open hΦ_smooth ht (hs_sub hx).1) hinj
    (isDiscreteDarbouxFunOn_iff.mpr fun _ hx ↦ darboux_flow_eq_det_jacobianMatrix_mul hU hf hp
      hJ_open hJ_ord h0 hΦ_smooth hΦ_zero hΦ_maps hΦ_ode ht (hs_sub hx).1)
    (fun _ hx ↦ (hs_sub hx).2)
    (fun _ hx ↦ det_jacobianMatrix_flow_ne_zero hU hf hJ_open hJ_ord h0
      hΦ_smooth hΦ_zero hΦ_maps hΦ_ode ht (hs_sub hx).1)

/-- **Global flow `MeasurePreserving` theorem** for divergence-cofactor Darboux densities. -/
theorem measurePreserving_restrict_flow_invDensityMeasure {U : Set (ι → ℝ)} (hU : IsOpen U)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContDiffOn ℝ 1 f U) {p : (ι → ℝ) → ℝ}
    (hp : IsContinuousDarbouxOn f U p (vectorFieldDiv f)) (hp₀ : ∀ x ∈ U, p x ≠ 0)
    {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (Set.univ ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t : ℝ, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_inv : ∀ t : ℝ, ∀ x ∈ U, Φ (-t) (Φ t x) = x)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurve (fun s ↦ Φ s x) (fun _ ↦ f)) (t : ℝ) :
    MeasurePreserving (Set.MapsTo.restrict (Φ t) U U (fun x hx ↦ hΦ_maps t x hx))
        ((invDensityMeasure p).comap Subtype.val) ((invDensityMeasure p).comap Subtype.val) ∧
      Measure.map (Φ t) ((invDensityMeasure p).restrict U) = (invDensityMeasure p).restrict U := by
  have hmaps : Set.MapsTo (Φ t) U U := fun x hx ↦ hΦ_maps t x hx
  have hinj : Set.InjOn (Φ t) U := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h := congrArg (Φ (-t)) heq; rwa [hΦ_inv t x₁ hx₁, hΦ_inv t x₂ hx₂] at h
  have hsurj : Set.SurjOn (Φ t) U U := fun y hy ↦
    ⟨Φ (-t) y, hΦ_maps (-t) y hy, by simpa only [neg_neg] using hΦ_inv (-t) y hy⟩
  have hΦt_diff : ∀ x ∈ U, DifferentiableAt ℝ (Φ t) x :=
    fun _ hx ↦ differentiableAt_flow_time hU isOpen_univ hΦ_smooth (Set.mem_univ t) hx
  have hΦ_ode_on : ∀ x ∈ U, IsIntegralCurveOn (fun s ↦ Φ s x) (fun _ ↦ f) Set.univ :=
    fun x hx s _ ↦ (hΦ_ode x hx s).hasDerivWithinAt
  have hdarb : IsDiscreteDarbouxFunOn (Φ t) U p (fun x ↦ (jacobianMatrix (Φ t) x).det) :=
    isDiscreteDarbouxFunOn_iff.mpr fun _ hx ↦ darboux_flow_eq_det_jacobianMatrix_mul hU hf hp
      isOpen_univ Set.ordConnected_univ (Set.mem_univ 0) hΦ_smooth hΦ_zero
      (fun s _ y hy ↦ hΦ_maps s y hy) hΦ_ode_on (Set.mem_univ t) hx
  have hJ : ∀ x ∈ U, (jacobianMatrix (Φ t) x).det ≠ 0 :=
    fun _ hx ↦ det_jacobianMatrix_flow_ne_zero hU hf isOpen_univ Set.ordConnected_univ
      (Set.mem_univ 0) hΦ_smooth hΦ_zero (fun s _ y hy ↦ hΦ_maps s y hy)
      hΦ_ode_on (Set.mem_univ t) hx
  exact ⟨measurePreserving_restrict_invDensityMeasure hU.measurableSet hmaps hinj hsurj
      hΦt_diff hdarb hp₀ hJ,
    map_restrict_invDensityMeasure_eq hU.measurableSet hmaps hinj hsurj hΦt_diff hdarb hp₀ hJ⟩

/-- For any divergence-free vector field `f`, `1` is a continuous Darboux function along `f` on
every subset `U` with cofactor `ODE.vectorFieldDiv f`. -/
theorem isContinuousDarbouxOn_one_of_isDivergenceFree {f : (ι → ℝ) → (ι → ℝ)}
    (hf : IsDivergenceFree f) (U : Set (ι → ℝ)) :
    IsContinuousDarbouxOn f U (fun _ ↦ (1 : ℝ)) (vectorFieldDiv f) := by
  rw [isContinuousDarbouxOn_iff]
  intro x _
  refine ⟨differentiableAt_const (1 : ℝ), ?_⟩
  rw [ODE.lieDeriv_apply, vectorFieldDiv_apply, hf.2 x, zero_mul, fderiv_const_apply]
  rfl

/-- **Liouville's volume-preservation theorem** for global $C^2$ flows of divergence-free fields. -/
theorem measurePreserving_restrict_flow_volume_of_isDivergenceFree {U : Set (ι → ℝ)} (hU : IsOpen U)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : ContDiffOn ℝ 1 f U) (hdiv : IsDivergenceFree f)
    {Φ : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hΦ_smooth : ContDiffOn ℝ 2 (fun q : ℝ × (ι → ℝ) ↦ Φ q.1 q.2) (Set.univ ×ˢ U))
    (hΦ_zero : ∀ x ∈ U, Φ 0 x = x) (hΦ_maps : ∀ t : ℝ, ∀ x ∈ U, Φ t x ∈ U)
    (hΦ_inv : ∀ t : ℝ, ∀ x ∈ U, Φ (-t) (Φ t x) = x)
    (hΦ_ode : ∀ x ∈ U, IsIntegralCurve (fun s ↦ Φ s x) (fun _ ↦ f)) (t : ℝ) :
    MeasurePreserving (Set.MapsTo.restrict (Φ t) U U (fun x hx ↦ hΦ_maps t x hx))
        (volume.comap Subtype.val) (volume.comap Subtype.val) ∧
      Measure.map (Φ t) (volume.restrict U) = volume.restrict U := by
  simpa only [invDensityMeasure_one] using
    measurePreserving_restrict_flow_invDensityMeasure hU hf
      (isContinuousDarbouxOn_one_of_isDivergenceFree hdiv U)
      (fun _ _ ↦ one_ne_zero) hΦ_smooth hΦ_zero hΦ_maps hΦ_inv hΦ_ode t

end DiscreteAndFlow

/-! ## 3. Non-Vacuity Witnesses -/

/-- One-dimensional exponential scaling flow `(t, x) ↦ (fun _ ↦ exp t * x 0)` on `Fin 1 → ℝ`. -/
@[expose] noncomputable def exampleScalingFlow (t : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ Real.exp t * x 0

/-- Definitional unfolding of `ODE.exampleScalingFlow`. -/
theorem exampleScalingFlow_def :
    exampleScalingFlow = fun t (x : Fin 1 → ℝ) _ ↦ Real.exp t * x 0 := rfl

/-- Coordinate evaluation of `ODE.exampleScalingFlow`. -/
@[simp, grind =] theorem exampleScalingFlow_apply (t : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    exampleScalingFlow t x i = Real.exp t * x 0 := rfl

/-- Discrete `MeasurePreserving` witness: `x ↦ 2 • x` preserves `|x 0|⁻¹ dx` on `{x | x 0 ≠ 0}`. -/
theorem measurePreserving_exampleLinearMap_witness :
    MeasurePreserving (fun x : Fin 1 → ℝ ↦ (2 : ℝ) • x)
      ((invDensityMeasure (fun x : Fin 1 → ℝ ↦ x 0)).restrict {x : Fin 1 → ℝ | x 0 ≠ 0})
      ((invDensityMeasure (fun x : Fin 1 → ℝ ↦ x 0)).restrict {x : Fin 1 → ℝ | x 0 ≠ 0}) := by
  let ϕ : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x ↦ (2 : ℝ) • x
  have hdiff : Differentiable ℝ ϕ := differentiable_id.const_smul (2 : ℝ)
  have hJ_val : ∀ x : Fin 1 → ℝ, (jacobianMatrix ϕ x).det = 2 := fun x ↦ by
    have hmat : jacobianMatrix ϕ x = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      change jacobianMatrix (fun z : Fin 1 → ℝ ↦ (2 : ℝ) • id z) x = _
      simpa only [NumericalAnalysis.jacobianMatrix_id] using
        NumericalAnalysis.jacobianMatrix_smul (f := id) (y := x) (2 : ℝ) differentiableAt_id
    rw [hmat, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
  exact measurePreserving_invDensityMeasure_restrict hdiff.continuous.measurable
    (isOpen_ne.preimage (continuous_apply 0)).measurableSet
    (fun _ hx ↦ mul_ne_zero two_ne_zero hx)
    (fun _ _ _ _ h ↦ smul_right_injective (Fin 1 → ℝ) two_ne_zero h)
    (fun y hy ↦ ⟨(2⁻¹ : ℝ) • y, mul_ne_zero (inv_ne_zero two_ne_zero) hy, by
      ext i; simp only [Pi.smul_apply, smul_eq_mul]; ring⟩)
    (fun x _ ↦ hdiff x) (isDiscreteDarbouxFunOn_iff.mpr fun x _ ↦ by rw [hJ_val x]; rfl)
    (fun _ hx ↦ hx) (fun x _ ↦ by rw [hJ_val x]; exact two_ne_zero)

/-- Continuous `MeasurePreserving` witness: `ODE.exampleScalingFlow t` preserves `|x 0|⁻¹ dx` on
`{x | x 0 ≠ 0}` for every `t : ℝ`. -/
theorem measurePreserving_exampleScalingFlow_witness (t : ℝ) :
    MeasurePreserving (exampleScalingFlow t)
      ((invDensityMeasure (fun x : Fin 1 → ℝ ↦ x 0)).restrict {x : Fin 1 → ℝ | x 0 ≠ 0})
      ((invDensityMeasure (fun x : Fin 1 → ℝ ↦ x 0)).restrict {x : Fin 1 → ℝ | x 0 ≠ 0}) := by
  let U : Set (Fin 1 → ℝ) := {x : Fin 1 → ℝ | x 0 ≠ 0}
  have hp_darb : IsContinuousDarbouxOn (id : (Fin 1 → ℝ) → (Fin 1 → ℝ)) U
      (fun x ↦ x 0) (vectorFieldDiv id) := isContinuousDarbouxOn_iff.mpr fun x _ ↦ by
    have hproj : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0)
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) x := hasFDerivAt_apply 0 x
    refine ⟨hproj.differentiableAt, ?_⟩
    rw [ODE.lieDeriv_apply, hproj.fderiv, vectorFieldDiv_apply, NumericalAnalysis.jacobianMatrix_id,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_one, one_mul]; rfl
  have hΦ_smooth : ContDiffOn ℝ 2
      (fun q : ℝ × (Fin 1 → ℝ) ↦ exampleScalingFlow q.1 q.2) (Set.univ ×ˢ U) :=
    (contDiff_pi.mpr fun _ ↦ (Real.contDiff_exp.comp contDiff_fst).mul
      ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_snd)).contDiffOn
  have hΦ_ode : ∀ x ∈ U, IsIntegralCurve (fun s ↦ exampleScalingFlow s x) (fun _ ↦ id) :=
    fun x _ s ↦ (Real.hasDerivAt_exp s).smul_const (fun _ : Fin 1 ↦ x 0)
  exact ⟨(continuous_pi fun _ ↦ continuous_const.mul (continuous_apply 0)).measurable,
    (measurePreserving_restrict_flow_invDensityMeasure (isOpen_ne.preimage (continuous_apply 0))
      contDiff_id.contDiffOn hp_darb (fun _ hx ↦ hx) hΦ_smooth
      (fun _ _ ↦ by
        ext i; fin_cases i; simp only [exampleScalingFlow_apply, Real.exp_zero, one_mul]; rfl)
      (fun s _ hx ↦ mul_ne_zero (Real.exp_ne_zero s) hx)
      (fun s _ _ ↦ by
        ext i; fin_cases i
        simp only [exampleScalingFlow_apply, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, one_mul]; rfl)
      hΦ_ode t).2⟩

end ODE
end
