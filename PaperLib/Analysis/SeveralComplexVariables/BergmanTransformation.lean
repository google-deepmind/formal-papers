module

public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Transformation Laws for the Multivariate Bergman Kernel

Transformation formulas for the multivariate reproducing Bergman kernel `Complex.bergmanKernel`
under measure rescaling, measure-preserving complex linear equivalences, general biholomorphic
maps between open domains, and finite-sheeted holomorphic covering / quotient maps (Bell's
transformation formula, both for global covering sheets and local holomorphic branches), together
with non-vacuity and sharpness witnesses under standard Lean axioms.

## Main declarations

* `Complex.bergmanKernel_of_not_isOpen`: vanishing of `bergmanKernel` on non-open sets.
* `Complex.bergmanKernel_smul_measure`: scaling law under positive finite measure rescaling.
* `Complex.bergmanKernel_comp_continuousLinearEquiv`: invariance under measure-preserving
  continuous `ℂ`-linear equivalences.
* `Complex.IsBiholomorphicOn.det_fderiv_ne_zero`, `Complex.bergmanKernel_of_isBiholomorphicOn`:
  nonvanishing of the complex Jacobian determinant and the biholomorphic transformation law
  between distinct open domains.
* `Complex.bergmanKernel_of_localBranches`, `Complex.bergmanKernel_of_coveringQuotient`: Bell's
  transformation formula for finite-sheeted holomorphic covering quotients and local branches.
* `Complex.exists_bergmanKernel_smul_ne_witness`,
  `Complex.exists_bergmanKernel_biholomorphic_witness`,
  `Complex.exists_bergmanKernel_coveringQuotient_witness`: sharpness and joint non-vacuity
  witnesses.

## References

* Rasha Almughrabi, *Bergman Kernels of Two Dimensional Monomial Polyhedra*, arXiv:2303.14268
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal Topology

namespace Complex

/-! ### Measure rescaling and continuous linear invariance -/

section MeasureAndLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `U` is not open, `bergmanKernel μ U z w = 0`. -/
theorem bergmanKernel_of_not_isOpen (μ : Measure E) {U : Set E} (hU : ¬ IsOpen U) (z w : E) :
    bergmanKernel μ U z w = 0 := by
  have hc : ¬(IsOpen U ∧ μ.IsAddHaarMeasure ∧ z ∈ U ∧ w ∈ U) := fun h ↦ hU h.1
  rw [bergmanKernel_def]; split_ifs; rfl

/-- **Measure scaling law for the Bergman kernel**: scaling an additive Haar measure `μ` by
`0 < c < ⊤` scales `bergmanKernel` by `(c.toReal : ℂ)⁻¹`. -/
theorem bergmanKernel_smul_measure (μ : Measure E) [μ.IsAddHaarMeasure]
    {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c ≠ ⊤) (U : Set E) (z w : E) :
    bergmanKernel (c • μ) U z w = ((c.toReal : ℂ)⁻¹) * bergmanKernel μ U z w := by
  by_cases hU : IsOpen U
  · by_cases hz : z ∈ U
    · by_cases hw : w ∈ U
      · have hcm : (c • μ).IsAddHaarMeasure :=
          Measure.IsAddHaarMeasure.smul μ hc0.ne' hctop
        let g : E → ℂ := fun x ↦ ((c.toReal : ℂ)⁻¹) * bergmanKernel μ U x w
        have hgd : DifferentiableOn ℂ g U :=
          (differentiableOn_bergmanKernel_left hU hw).const_mul _
        have hgm : MemLp g 2 ((c • μ).restrict U) := by
          rw [Measure.restrict_smul]
          exact ((memLp_bergmanKernel_left hU hw).const_mul _).smul_measure hctop
        refine eq_bergmanKernel_of_reproducing hU hw hgd hgm (fun f hf hfm ↦ ?_) z hz
        have hfm_orig : MemLp f 2 (μ.restrict U) := by
          refine hfm.of_measure_le_smul (ENNReal.inv_ne_top.mpr hc0.ne') ?_
          rw [Measure.restrict_smul, smul_smul, ENNReal.inv_mul_cancel hc0.ne' hctop, one_smul]
        have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc0.ne' hctop
        have hc_ne : (c.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
        rw [Measure.restrict_smul, integral_smul_measure, real_smul]
        have hconj : ∫ x in U, conj (g x) * f x ∂μ =
            (c.toReal : ℂ)⁻¹ * ∫ x in U, bergmanKernel μ U w x * f x ∂μ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_
          dsimp only [g]
          rw [map_mul, map_inv₀, conj_ofReal, mul_assoc, ← bergmanKernel_conj_symm]
        rw [hconj, integral_bergmanKernel_mul_eq hU hw hf hfm_orig,
          mul_inv_cancel_left₀ hc_ne]
      · rw [bergmanKernel_of_notMem_right _ _ hw, bergmanKernel_of_notMem_right _ _ hw, mul_zero]
    · rw [bergmanKernel_of_notMem_left _ hz, bergmanKernel_of_notMem_left _ hz, mul_zero]
  · rw [bergmanKernel_of_not_isOpen _ hU, bergmanKernel_of_not_isOpen _ hU, mul_zero]

end MeasureAndLinear

private lemma measurePreserving_restrict_of_equiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {e : α ≃ᵐ β}
    (hmp : MeasurePreserving e μ ν) {s : Set α} {t : Set β} (ht : MeasurableSet t)
    (hst : e ⁻¹' t = s) : MeasurePreserving e (μ.restrict s) (ν.restrict t) :=
  ⟨e.measurable, Measure.ext fun u hu ↦ by
    rw [e.map_apply, Measure.restrict_apply (e.measurable hu), Measure.restrict_apply hu, ← hst,
      ← preimage_inter, hmp.measure_preimage (hu.inter ht).nullMeasurableSet]⟩

/-- **Invariance of the Bergman kernel under measure-preserving continuous `ℂ`-linear
equivalences**: if `L : E₁ ≃L[ℂ] E₂` preserves `μ₁` into `μ₂` and sends `U₁` onto `U₂`, then
`bergmanKernel μ₁ U₁ z w = bergmanKernel μ₂ U₂ (L z) (L w)`. -/
theorem bergmanKernel_comp_continuousLinearEquiv
    {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [FiniteDimensional ℂ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂} [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure]
    (L : E₁ ≃L[ℂ] E₂) (hmp : MeasurePreserving L μ₁ μ₂)
    {U₁ : Set E₁} {U₂ : Set E₂} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hmem : ∀ x, x ∈ U₁ ↔ L x ∈ U₂) (z w : E₁) :
    bergmanKernel μ₁ U₁ z w = bergmanKernel μ₂ U₂ (L z) (L w) := by
  by_cases hz : z ∈ U₁
  · by_cases hw : w ∈ U₁
    · let e : E₁ ≃ᵐ E₂ := L.toHomeomorph.toMeasurableEquiv
      have hmp_U : MeasurePreserving e (μ₁.restrict U₁) (μ₂.restrict U₂) :=
        measurePreserving_restrict_of_equiv (e := e) hmp hU₂.measurableSet
          (Set.ext fun x ↦ (hmem x).symm)
      have hLw : L w ∈ U₂ := (hmem w).mp hw
      let g : E₁ → ℂ := fun x ↦ bergmanKernel μ₂ U₂ (L x) (L w)
      have hgd : DifferentiableOn ℂ g U₁ :=
        (differentiableOn_bergmanKernel_left (μ := μ₂) hU₂ hLw).comp
          L.differentiable.differentiableOn fun x hx ↦ (hmem x).mp hx
      have hgm : MemLp g 2 (μ₁.restrict U₁) :=
        (memLp_bergmanKernel_left (μ := μ₂) hU₂ hLw).comp_measurePreserving hmp_U
      refine eq_bergmanKernel_of_reproducing hU₁ hw hgd hgm (fun f hfd hfm ↦ ?_) z hz
      let f₂ : E₂ → ℂ := fun y ↦ f (L.symm y)
      have hf₂d : DifferentiableOn ℂ f₂ U₂ :=
        hfd.comp L.symm.differentiable.differentiableOn fun y hy ↦
          (hmem (L.symm y)).mpr (by simpa using hy)
      have hint : ∫ x in U₁, conj (g x) * f x ∂μ₁ =
          ∫ y in U₂, bergmanKernel μ₂ U₂ (L w) y * f₂ y ∂μ₂ :=
        (integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only [g, f₂, e]
          rw [← bergmanKernel_conj_symm μ₂ U₂ (L x) (L w), Homeomorph.toMeasurableEquiv_coe,
            ContinuousLinearEquiv.coe_toHomeomorph, L.symm_apply_apply])).trans
          (hmp_U.integral_comp e.measurableEmbedding
            (fun y ↦ bergmanKernel μ₂ U₂ (L w) y * f₂ y))
      rw [hint,
        integral_bergmanKernel_mul_eq hU₂ hLw hf₂d (hfm.comp_measurePreserving hmp_U.symm)]
      simp [f₂]
    · have hLw : L w ∉ U₂ := fun h ↦ hw ((hmem w).mpr h)
      rw [bergmanKernel_of_notMem_right _ _ hw, bergmanKernel_of_notMem_right _ _ hLw]
  · have hLz : L z ∉ U₂ := fun h ↦ hz ((hmem z).mpr h)
    rw [bergmanKernel_of_notMem_left _ hz, bergmanKernel_of_notMem_left _ hLz]

/-! ### Biholomorphic transformation law -/

private lemma differentiableOn_det_fderiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {φ : E → E} {U : Set E} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) :
    DifferentiableOn ℂ (fun x ↦ LinearMap.det (fderiv ℂ φ x).toLinearMap) U := fun x hx ↦ by
  have hc2 : ContDiffAt ℂ 2 φ x :=
    (hφ.contDiffOn_of_finiteDimensional hU).contDiffAt (hU.mem_nhds hx)
  exact (((ContinuousLinearMap.contDiff_det (𝕜 := ℂ) (E := E) (r := 1)).differentiable
    one_ne_zero (fderiv ℂ φ x)).comp x
    ((hc2.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero)).differentiableWithinAt

private lemma abs_det_fderiv_real_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E → E} {x : E} (hd : DifferentiableAt ℂ φ x) :
    |(fderiv ℝ φ x).det| = ‖LinearMap.det (fderiv ℂ φ x).toLinearMap‖ ^ 2 := by
  rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.det,
    ContinuousLinearMap.coe_restrictScalars, LinearMap.det_restrictScalars_eq_normSq,
    normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

private lemma det_fderiv_symm_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {φ ψ : E → E} (hφd : DifferentiableOn ℂ φ U) (hψd : DifferentiableOn ℂ ψ V)
    (hφU : MapsTo φ U V) (hψV : MapsTo ψ V U)
    (hleft : LeftInvOn ψ φ U) (hright : RightInvOn ψ φ V) {x : E} (hx : x ∈ U) :
    LinearMap.det (fderiv ℂ ψ (φ x)).toLinearMap *
      LinearMap.det (fderiv ℂ φ x).toLinearMap = 1 := by
  let L := fderivEquivOfOpen hU hV hφU hψV hleft hright hφd hψd hx
  have hcomp :
      (fderiv ℂ ψ (φ x)).toLinearMap.comp (fderiv ℂ φ x).toLinearMap = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      change fderiv ℂ ψ (φ x) (fderiv ℂ φ x v) = v
      rw [← fderivEquivOfOpen_apply hU hV hφU hψV hleft hright hφd hψd hx,
        ← fderivEquivOfOpen_symm_apply hU hV hφU hψV hleft hright hφd hψd hx]
      exact L.symm_apply_apply v
  simpa [LinearMap.det_comp] using congrArg LinearMap.det hcomp

/-- At every point `z ∈ U` of a biholomorphic map `φ` between open sets `U` and `V`, the
complex Jacobian determinant `LinearMap.det (fderiv ℂ φ z).toLinearMap` is nonzero. -/
theorem IsBiholomorphicOn.det_fderiv_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {φ : E → E} {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hφ : IsBiholomorphicOn φ U V) {z : E} (hz : z ∈ U) :
    LinearMap.det (fderiv ℂ φ z).toLinearMap ≠ 0 := by
  obtain ⟨ψ, hψ_bihol, hleft, hright⟩ := hφ.exists_symm
  obtain ⟨hφd, hbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hφ
  obtain ⟨hψd, hψbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hψ_bihol
  have hmul := det_fderiv_symm_mul hU hV hφd hψd hbij.mapsTo hψbij.mapsTo hleft hright hz
  intro h0
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

section Biholomorphic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_pullback_of_biholomorphicOn {μ : Measure E} [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) {φ : E → E} (hφ : IsBiholomorphicOn φ U V)
    {h : E → ℂ} (hh : DifferentiableOn ℂ h V) (hm : MemLp h 2 (μ.restrict V)) :
    MemLp (fun x ↦ h (φ x) * LinearMap.det (fderiv ℂ φ x).toLinearMap) 2 (μ.restrict U) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨hφd, hbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hφ
  let P : E → ℂ := fun x ↦ h (φ x) * LinearMap.det (fderiv ℂ φ x).toLinearMap
  have hPm : AEStronglyMeasurable P (μ.restrict U) :=
    ((hh.comp hφd hbij.mapsTo).mul (differentiableOn_det_fderiv hU hφd)).continuousOn
      |>.aestronglyMeasurable hU.measurableSet
  rw [memLp_two_iff_integrable_sq_norm hPm]
  have hsq_h : IntegrableOn (fun y ↦ ‖h y‖ ^ 2) (φ '' U) μ := by
    rw [hbij.image_eq]; exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hjac := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ hU.measurableSet
    (fun x hx ↦ ((hφd.differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt
      |>.hasFDerivWithinAt) hbij.injOn (fun y ↦ ‖h y‖ ^ 2)).mp hsq_h
  refine hjac.congr_fun (fun x hx ↦ ?_) hU.measurableSet
  dsimp only
  rw [abs_det_fderiv_real_eq_norm_sq (hφd.differentiableAt (hU.mem_nhds hx)), smul_eq_mul]
  simp only [P, norm_mul, mul_pow, mul_comm]

/-- **Biholomorphic transformation law for the Bergman kernel**: if `φ` is biholomorphic from
open `U` onto open `V`, then for all `z, w ∈ U`,
`K_U(z, w) = K_V(φ z, φ w) * (det(Dφ_z) * conj(det(Dφ_w)))`. -/
theorem bergmanKernel_of_isBiholomorphicOn {μ : Measure E} [μ.IsAddHaarMeasure]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    {φ : E → E} (hφ : IsBiholomorphicOn φ U V) {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    bergmanKernel μ U z w =
      bergmanKernel μ V (φ z) (φ w) *
        (LinearMap.det (fderiv ℂ φ z).toLinearMap *
          conj (LinearMap.det (fderiv ℂ φ w).toLinearMap)) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨ψ, hψ_bihol, hleft, hright⟩ := hφ.exists_symm
  obtain ⟨hφd, hbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hφ
  obtain ⟨hψd, hψbij, -, -, -, -⟩ := isBiholomorphicOn_iff.mp hψ_bihol
  let J : E → ℂ := fun x ↦ LinearMap.det (fderiv ℂ φ x).toLinearMap
  let Jψ : E → ℂ := fun y ↦ LinearMap.det (fderiv ℂ ψ y).toLinearMap
  have hJ_mul : ∀ x ∈ U, Jψ (φ x) * J x = 1 :=
    fun x hx ↦ det_fderiv_symm_mul hU hV hφd hψd hbij.mapsTo hψbij.mapsTo hleft hright hx
  have hJ_ne : ∀ x ∈ U, J x ≠ 0 :=
    fun x hx ↦ hφ.det_fderiv_ne_zero hU hV hx
  have hφw : φ w ∈ V := hbij.mapsTo hw
  let kφw : E → ℂ := fun y ↦ bergmanKernel μ V y (φ w)
  let g : E → ℂ := fun x ↦ kφw (φ x) * (J x * conj (J w))
  have hg_eq : g = fun x ↦ (kφw (φ x) * J x) * conj (J w) := by ext x; ring
  have hgd : DifferentiableOn ℂ g U := hg_eq ▸
    (((differentiableOn_bergmanKernel_left (μ := μ) hV hφw).comp hφd hbij.mapsTo
      |>.mul (differentiableOn_det_fderiv hU hφd)).mul_const _)
  have hgm : MemLp g 2 (μ.restrict U) := hg_eq ▸
    (memLp_pullback_of_biholomorphicOn hU hφ
      (differentiableOn_bergmanKernel_left (μ := μ) hV hφw)
      (memLp_bergmanKernel_left (μ := μ) hV hφw)).mul_const _
  refine eq_bergmanKernel_of_reproducing hU hw hgd hgm (fun f hfd hfm ↦ ?_) z hz
  let F : E → ℂ := fun y ↦ f (ψ y) * Jψ y
  have hFd : DifferentiableOn ℂ F V :=
    (hfd.comp hψd hψbij.mapsTo).mul (differentiableOn_det_fderiv hV hψd)
  have hrep_F : ∫ y in V, bergmanKernel μ V (φ w) y * F y ∂μ = f w * (J w)⁻¹ := by
    rw [integral_bergmanKernel_mul_eq hV hφw hFd
      (memLp_pullback_of_biholomorphicOn hV hψ_bihol hfd hfm)]
    dsimp only [F]
    rw [hleft hw, eq_inv_of_mul_eq_one_left (hJ_mul w hw)]
  have hchg : ∫ y in V, bergmanKernel μ V (φ w) y * F y ∂μ =
      ∫ x in U, conj (kφw (φ x) * J x) * f x ∂μ := by
    have himg := integral_image_eq_integral_abs_det_fderiv_smul μ hU.measurableSet
      (fun x hx ↦ ((hφd.differentiableAt (hU.mem_nhds hx)).restrictScalars ℝ).hasFDerivAt
        |>.hasFDerivWithinAt) hbij.injOn (fun y ↦ bergmanKernel μ V (φ w) y * F y)
    rw [hbij.image_eq] at himg
    rw [himg]
    refine setIntegral_congr_fun hU.measurableSet fun x hx ↦ ?_
    have hnormJ : ((‖J x‖ ^ 2 : ℝ) : ℂ) = conj (J x) * J x := by
      dsimp only [J]; rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    rw [abs_det_fderiv_real_eq_norm_sq (hφd.differentiableAt (hU.mem_nhds hx)), real_smul,
      hnormJ, bergmanKernel_conj_symm μ V (φ x) (φ w)]
    dsimp only [F, kφw]
    rw [hleft hx, eq_inv_of_mul_eq_one_left (hJ_mul x hx), map_mul]
    calc (conj (J x) * J x) * (conj (bergmanKernel μ V (φ x) (φ w)) * (f x * (J x)⁻¹))
        = (conj (bergmanKernel μ V (φ x) (φ w)) * conj (J x)) * f x * (J x * (J x)⁻¹) := by ring
      _ = (conj (bergmanKernel μ V (φ x) (φ w)) * conj (J x)) * f x := by
            rw [mul_inv_cancel₀ (hJ_ne x hx), mul_one]
  have hgoal : ∀ x ∈ U, conj (g x) * f x = J w * (conj (kφw (φ x) * J x) * f x) :=
    fun x _ ↦ by simp only [g, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
  rw [setIntegral_congr_fun hU.measurableSet hgoal, integral_const_mul, ← hchg, hrep_F,
    mul_comm (f w), ← mul_assoc, mul_inv_cancel₀ (hJ_ne w hw), one_mul]

end Biholomorphic

/-! ### Bell's transformation formula for finite-sheeted covering maps and local branches -/

private lemma ae_eq_set_of_subset_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hst : s ⊆ t) (hnull : μ (t \ s) = 0) : s =ᵐ[μ] t := by
  have hmem : ∀ᵐ x ∂μ, x ∈ (t \ s)ᶜ := compl_mem_ae_iff.mpr hnull
  filter_upwards [hmem] with x hx
  exact ⟨fun hs ↦ hst hs, fun ht ↦ by_contra fun hns ↦ hx ⟨ht, hns⟩⟩

private lemma isBiholomorphicOn_sheet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V' Uj : Set E} {φ Φj : E → E}
    (hφd : DifferentiableOn ℂ φ U)
    (hΦj : IsBiholomorphicOn Φj V' Uj) (hΦ_inv : ∀ q ∈ V', φ (Φj q) = q)
    (hUjU : Uj ⊆ U) (hUjφ : Uj ⊆ φ ⁻¹' V') :
    IsBiholomorphicOn φ Uj V' := by
  refine IsBiholomorphicOn.of_inv (hφd.mono hUjU) (isBiholomorphicOn_iff.mp hΦj).1
    (fun x hx ↦ hUjφ hx) (isBiholomorphicOn_iff.mp hΦj).2.1.mapsTo ?_ hΦ_inv
  intro x hx
  obtain ⟨q, hq, rfl⟩ := (isBiholomorphicOn_iff.mp hΦj).2.1.surjOn hx
  rw [hΦ_inv q hq]

private lemma fderiv_localBranch_eq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Finite ι] {U V' W : Set E} (hU : IsOpen U) (hV' : IsOpen V') (hW : IsOpen W)
    {φ : E → E} (hφd : DifferentiableOn ℂ φ U)
    {Φ : ι → E → E} {U_j : ι → Set E}
    (hU_j : ∀ j, IsOpen (U_j j)) (hΦ : ∀ j, IsBiholomorphicOn (Φ j) V' (U_j j))
    (hΦ_inv : ∀ j, ∀ q ∈ V', φ (Φ j q) = q)
    (hdisj : Pairwise fun i j ↦ Disjoint (U_j i) (U_j j))
    (hcover : (⋃ j, U_j j) = U ∩ φ ⁻¹' V')
    {ψ : ι → E → E} (hψd : ∀ j, DifferentiableOn ℂ (ψ j) W)
    (hψm : ∀ j, MapsTo (ψ j) W U) (hψ_inv : ∀ j, ∀ q ∈ W, φ (ψ j q) = q)
    (hψ_range : ∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q))
    {q : E} (hqW : q ∈ W) (hqV' : q ∈ V') :
    ∃ σ : Equiv.Perm ι, ∀ j,
      ψ j q = Φ (σ j) q ∧ fderiv ℂ (ψ j) q = fderiv ℂ (Φ (σ j)) q := by
  have hΦ_inj : Injective (fun j ↦ Φ j q) := by
    intro i j hij
    by_contra hne
    have hi : Φ i q ∈ U_j i := (isBiholomorphicOn_iff.mp (hΦ i)).2.1.mapsTo hqV'
    have hj : Φ j q ∈ U_j j := (isBiholomorphicOn_iff.mp (hΦ j)).2.1.mapsTo hqV'
    dsimp only at hij
    rw [← hij] at hj
    exact (hdisj hne).notMem_of_mem_left hi hj
  have hrange := hψ_range q ⟨hqW, hqV'⟩
  have hex : ∀ j : ι, ∃ k : ι, Φ k q = ψ j q := fun j ↦
    Set.mem_range.mp (hrange ▸ Set.mem_range_self j)
  let fσ : ι → ι := fun j ↦ (hex j).choose
  have hfσ_eq : ∀ j, Φ (fσ j) q = ψ j q := fun j ↦ (hex j).choose_spec
  have hfσ_surj : Surjective fσ := fun k ↦ by
    have hk : Φ k q ∈ Set.range (fun j ↦ ψ j q) := hrange.symm ▸ Set.mem_range_self k
    obtain ⟨j, hj⟩ := hk
    exact ⟨j, hΦ_inj ((hfσ_eq j).trans hj)⟩
  let σ : Equiv.Perm ι := Equiv.ofBijective fσ
    ⟨(Finite.injective_iff_surjective).mpr hfσ_surj, hfσ_surj⟩
  refine ⟨σ, fun j ↦ ?_⟩
  have hval : ψ j q = Φ (σ j) q := (hfσ_eq j).symm
  refine ⟨hval, ?_⟩
  have hψ_comp : (fderiv ℂ φ (ψ j q)).comp (fderiv ℂ (ψ j) q) = ContinuousLinearMap.id ℂ E := by
    have hev : (φ ∘ ψ j) =ᶠ[𝓝 q] id :=
      Filter.eventually_of_mem (hW.mem_nhds hqW) fun y hy ↦ hψ_inv j y hy
    have hcomp : HasFDerivAt (φ ∘ ψ j)
        ((fderiv ℂ φ (ψ j q)).comp (fderiv ℂ (ψ j) q)) q :=
      (hφd.differentiableAt (hU.mem_nhds (hψm j hqW))).hasFDerivAt.comp q
        ((hψd j).differentiableAt (hW.mem_nhds hqW)).hasFDerivAt
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id q)
  let k := σ j
  have hk_sub : U_j k ⊆ U ∩ φ ⁻¹' V' := hcover ▸ subset_iUnion U_j k
  have hΦd_k : DifferentiableOn ℂ (Φ k) V' := (isBiholomorphicOn_iff.mp (hΦ k)).1
  have hΦ_maps_k : MapsTo (Φ k) V' (U_j k) := (isBiholomorphicOn_iff.mp (hΦ k)).2.1.mapsTo
  have hφ_maps_k : MapsTo φ (U_j k) V' := fun x hx ↦ (hk_sub hx).2
  have hΦ_left_k : LeftInvOn φ (Φ k) V' := fun y hy ↦ hΦ_inv k y hy
  have hΦ_right_k : RightInvOn φ (Φ k) (U_j k) := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := (isBiholomorphicOn_iff.mp (hΦ k)).2.1.surjOn hx
    exact congrArg (Φ k) (hΦ_inv k y hy)
  let L := fderivEquivOfOpen hV' (hU_j k) hΦ_maps_k hφ_maps_k
    hΦ_left_k hΦ_right_k hΦd_k (hφd.mono (hk_sub.trans inter_subset_left)) hqV'
  have hinv_comp :
      (fderiv ℂ (Φ k) q).comp (fderiv ℂ φ (Φ k q)) = ContinuousLinearMap.id ℂ E := by
    ext v
    change fderiv ℂ (Φ k) q (fderiv ℂ φ (Φ k q) v) = v
    rw [← fderivEquivOfOpen_apply hV' (hU_j k) hΦ_maps_k hφ_maps_k
        hΦ_left_k hΦ_right_k hΦd_k (hφd.mono (hk_sub.trans inter_subset_left)) hqV',
      ← fderivEquivOfOpen_symm_apply hV' (hU_j k) hΦ_maps_k hφ_maps_k
        hΦ_left_k hΦ_right_k hΦd_k (hφd.mono (hk_sub.trans inter_subset_left)) hqV']
    exact L.apply_symm_apply v
  calc fderiv ℂ (ψ j) q
      = (ContinuousLinearMap.id ℂ E).comp (fderiv ℂ (ψ j) q) :=
          (ContinuousLinearMap.id_comp _).symm
    _ = ((fderiv ℂ (Φ k) q).comp (fderiv ℂ φ (Φ k q))).comp (fderiv ℂ (ψ j) q) := by
          rw [hinv_comp]
    _ = (fderiv ℂ (Φ k) q).comp ((fderiv ℂ φ (ψ j q)).comp (fderiv ℂ (ψ j) q)) := by
          rw [← hval, ContinuousLinearMap.comp_assoc]
    _ = (fderiv ℂ (Φ k) q).comp (ContinuousLinearMap.id ℂ E) := by rw [hψ_comp]
    _ = fderiv ℂ (Φ k) q := ContinuousLinearMap.comp_id _

section BellTransformation

variable {E ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_extension_localSum {μ : Measure E} [μ.IsAddHaarMeasure]
    [Fintype ι] {U V V' : Set E} (hU : IsOpen U) (hV' : IsOpen V') (hV'V : V' ⊆ V)
    (hV'_null : μ (V \ V') = 0)
    {φ : E → E} (hφd : DifferentiableOn ℂ φ U)
    {Φ : ι → E → E} {U_j : ι → Set E}
    (hU_j : ∀ j, IsOpen (U_j j)) (hΦ : ∀ j, IsBiholomorphicOn (Φ j) V' (U_j j))
    (hΦ_inv : ∀ j, ∀ q ∈ V', φ (Φ j q) = q)
    (hdisj : Pairwise fun i j ↦ Disjoint (U_j i) (U_j j))
    (hcover : (⋃ j, U_j j) = U ∩ φ ⁻¹' V')
    (hlocal : ∀ q₀ ∈ V, ∃ W : Set E, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V ∧ ∃ ψ : ι → E → E,
      (∀ j, DifferentiableOn ℂ (ψ j) W) ∧ (∀ j, MapsTo (ψ j) W U) ∧
      (∀ j, ∀ q ∈ W, φ (ψ j q) = q) ∧
      (∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q)))
    {f : E → ℂ} (hfd : DifferentiableOn ℂ f U) (hfm : MemLp f 2 (μ.restrict U)) :
    ∃ F : E → ℂ, DifferentiableOn ℂ F V ∧ MemLp F 2 (μ.restrict V) ∧
      (∀ y ∈ V', F y = ∑ j : ι, f (Φ j y) * LinearMap.det (fderiv ℂ (Φ j) y).toLinearMap) ∧
      (∀ {W : Set E} {ψ : ι → E → E}, IsOpen W → W ⊆ V →
        (∀ j, DifferentiableOn ℂ (ψ j) W) → (∀ j, MapsTo (ψ j) W U) →
        (∀ j, ∀ q ∈ W, φ (ψ j q) = q) →
        (∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q)) →
        ∀ q ∈ W, F q = ∑ j : ι, f (ψ j q) * LinearMap.det (fderiv ℂ (ψ j) q).toLinearMap) := by
  classical
  let F₀ : E → ℂ :=
    fun y ↦ ∑ j : ι, f (Φ j y) * LinearMap.det (fderiv ℂ (Φ j) y).toLinearMap
  let localSum : (ι → E → E) → E → ℂ :=
    fun ψ y ↦ ∑ j : ι, f (ψ j y) * LinearMap.det (fderiv ℂ (ψ j) y).toLinearMap
  have hlocalSum_diff : ∀ {W : Set E} {ψ : ι → E → E}, IsOpen W →
      (∀ j, DifferentiableOn ℂ (ψ j) W) → (∀ j, MapsTo (ψ j) W U) →
      DifferentiableOn ℂ (localSum ψ) W := by
    intro W ψ hW hψd hψm
    refine DifferentiableOn.fun_sum fun j _ ↦ ?_
    exact (hfd.comp (hψd j) (hψm j)).mul (differentiableOn_det_fderiv hW (hψd j))
  have hlocalSum_eq : ∀ {W : Set E} {ψ : ι → E → E}, IsOpen W →
      (∀ j, DifferentiableOn ℂ (ψ j) W) → (∀ j, MapsTo (ψ j) W U) →
      (∀ j, ∀ y ∈ W, φ (ψ j y) = y) →
      (∀ y ∈ W ∩ V', Set.range (fun j ↦ ψ j y) = Set.range (fun j ↦ Φ j y)) →
      ∀ y ∈ W ∩ V', localSum ψ y = F₀ y := by
    intro W ψ hW hψd hψm hψ_inv hψ_range y hy
    obtain ⟨σ, hσ⟩ := fderiv_localBranch_eq hU hV' hW hφd hU_j hΦ hΦ_inv hdisj hcover
      hψd hψm hψ_inv hψ_range hy.1 hy.2
    dsimp only [localSum, F₀]
    calc ∑ j : ι, f (ψ j y) * LinearMap.det (fderiv ℂ (ψ j) y).toLinearMap
        = ∑ j : ι, f (Φ (σ j) y) * LinearMap.det (fderiv ℂ (Φ (σ j)) y).toLinearMap := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [(hσ j).1, (hσ j).2]
      _ = ∑ k : ι, f (Φ k y) * LinearMap.det (fderiv ℂ (Φ k) y).toLinearMap :=
            Equiv.sum_comp σ fun k ↦ f (Φ k y) * LinearMap.det (fderiv ℂ (Φ k) y).toLinearMap
  let F : E → ℂ := fun q ↦
    if hq : q ∈ V then localSum (hlocal q hq).choose_spec.2.2.2.choose q else 0
  have hF_eq : ∀ {W : Set E} {ψ : ι → E → E}, IsOpen W → W ⊆ V →
      (∀ j, DifferentiableOn ℂ (ψ j) W) → (∀ j, MapsTo (ψ j) W U) →
      (∀ j, ∀ y ∈ W, φ (ψ j y) = y) →
      (∀ y ∈ W ∩ V', Set.range (fun j ↦ ψ j y) = Set.range (fun j ↦ Φ j y)) →
      ∀ y ∈ W, F y = localSum ψ y := by
    intro W ψ hW hWV hψd hψm hψ_inv hψ_range y hyW
    have hyV : y ∈ V := hWV hyW
    let W_y := (hlocal y hyV).choose
    have hW_y_spec := (hlocal y hyV).choose_spec
    have hW_y : IsOpen W_y := hW_y_spec.1
    have hyW_y : y ∈ W_y := hW_y_spec.2.1
    let ψ_y := hW_y_spec.2.2.2.choose
    have hψ_y_spec := hW_y_spec.2.2.2.choose_spec
    have hae : localSum ψ_y =ᵐ[μ.restrict (W ∩ W_y)] localSum ψ := by
      have hnull : μ ((W ∩ W_y) \ V') = 0 :=
        measure_mono_null (sdiff_subset_sdiff_left (inter_subset_left.trans hWV)) hV'_null
      have hnot : ∀ᵐ z ∂μ, z ∉ (W ∩ W_y) \ V' := compl_mem_ae_iff.mpr hnull
      have hmem_ae : ∀ᵐ z ∂(μ.restrict (W ∩ W_y)), z ∈ W ∩ W_y ∧ z ∈ V' := by
        filter_upwards [ae_restrict_mem (hW.inter hW_y).measurableSet,
          ae_mono Measure.restrict_le_self hnot] with z hz1 hz2
        exact ⟨hz1, by_contra fun hnz ↦ hz2 ⟨hz1, hnz⟩⟩
      filter_upwards [hmem_ae] with z hz
      rw [hlocalSum_eq hW_y hψ_y_spec.1 hψ_y_spec.2.1 hψ_y_spec.2.2.1 hψ_y_spec.2.2.2 z
          ⟨hz.1.2, hz.2⟩,
        hlocalSum_eq hW hψd hψm hψ_inv hψ_range z ⟨hz.1.1, hz.2⟩]
    have heqOn := Measure.eqOn_open_of_ae_eq hae (hW.inter hW_y)
      (hlocalSum_diff hW_y hψ_y_spec.1 hψ_y_spec.2.1 |>.continuousOn.mono inter_subset_right)
      (hlocalSum_diff hW hψd hψm |>.continuousOn.mono inter_subset_left)
    change (if hy : y ∈ V then localSum ψ_y y else 0) = localSum ψ y
    rw [dite_eq_left hyV]
    exact heqOn ⟨hyW, hyW_y⟩
  have hFd : DifferentiableOn ℂ F V := fun q hqV ↦ by
    let W_q := (hlocal q hqV).choose
    have hW_q_spec := (hlocal q hqV).choose_spec
    let ψ_q := hW_q_spec.2.2.2.choose
    have hψ_q_spec := hW_q_spec.2.2.2.choose_spec
    have hdiff_W : DifferentiableAt ℂ (localSum ψ_q) q :=
      (hlocalSum_diff hW_q_spec.1 hψ_q_spec.1 hψ_q_spec.2.1).differentiableAt
        (hW_q_spec.1.mem_nhds hW_q_spec.2.1)
    have hev : F =ᶠ[𝓝 q] localSum ψ_q := Filter.eventually_of_mem
      (hW_q_spec.1.mem_nhds hW_q_spec.2.1)
      (hF_eq hW_q_spec.1 hW_q_spec.2.2.1 hψ_q_spec.1 hψ_q_spec.2.1 hψ_q_spec.2.2.1
        hψ_q_spec.2.2.2)
    exact (hdiff_W.congr_of_eventuallyEq hev).differentiableWithinAt
  have hF_V' : ∀ y ∈ V', F y = F₀ y := fun y hyV' ↦ by
    have hyV : y ∈ V := hV'V hyV'
    let W_y := (hlocal y hyV).choose
    have hW_y_spec := (hlocal y hyV).choose_spec
    let ψ_y := hW_y_spec.2.2.2.choose
    have hψ_y_spec := hW_y_spec.2.2.2.choose_spec
    rw [hF_eq hW_y_spec.1 hW_y_spec.2.2.1 hψ_y_spec.1 hψ_y_spec.2.1 hψ_y_spec.2.2.1
        hψ_y_spec.2.2.2 y hW_y_spec.2.1]
    exact hlocalSum_eq hW_y_spec.1 hψ_y_spec.1 hψ_y_spec.2.1 hψ_y_spec.2.2.1 hψ_y_spec.2.2.2
      y ⟨hW_y_spec.2.1, hyV'⟩
  have hF₀_mem : MemLp F₀ 2 (μ.restrict V') := by
    refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
    have hj_sub : U_j j ⊆ U := (subset_iUnion U_j j).trans (hcover.subset.trans inter_subset_left)
    exact memLp_pullback_of_biholomorphicOn hV' (hΦ j) (hfd.mono hj_sub)
      (hfm.mono_measure (Measure.restrict_mono_set μ hj_sub))
  have hFm : MemLp F 2 (μ.restrict V) := by
    have hV_ae : V' =ᵐ[μ] V := ae_eq_set_of_subset_null hV'V hV'_null
    rw [← Measure.restrict_congr_set hV_ae]
    refine hF₀_mem.ae_eq ?_
    filter_upwards [ae_restrict_mem hV'.measurableSet] with y hy using (hF_V' y hy).symm
  exact ⟨F, hFd, hFm, hF_V', fun hW hWV hψd hψm hψ_inv hψ_range q hq ↦
    hF_eq hW hWV hψd hψm hψ_inv hψ_range q hq⟩

/-- **Bell's transformation formula for local holomorphic branches**: under the covering quotient
hypotheses on `(U, V, V', φ, Φ, U_j)` with local holomorphic branches `hlocal` on `V`, for any
open `W ⊆ V`, local holomorphic branches `ψ : ι → E → E` on `W` matching `Set.range (Φ · q)` on
`W ∩ V'`, and any `p ∈ U`, `q ∈ W`,
`det(Dφ_p) * K_V(φ p, q) = ∑ j, K_U(p, ψ j q) * conj(det(D(ψ j)_q))`. -/
theorem bergmanKernel_of_localBranches
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {U V V' : Set E} (hU : IsOpen U) (hV : IsOpen V) (hV' : IsOpen V') (hV'V : V' ⊆ V)
    (hV'_null : μ (V \ V') = 0)
    [Fintype ι] {φ : E → E} (hφd : DifferentiableOn ℂ φ U) (hφm : MapsTo φ U V)
    (hU'_null : μ (U \ (U ∩ φ ⁻¹' V')) = 0)
    {Φ : ι → E → E} {U_j : ι → Set E}
    (hU_j : ∀ j, IsOpen (U_j j)) (hΦ : ∀ j, IsBiholomorphicOn (Φ j) V' (U_j j))
    (hΦ_inv : ∀ j, ∀ q ∈ V', φ (Φ j q) = q)
    (hdisj : Pairwise fun i j ↦ Disjoint (U_j i) (U_j j))
    (hcover : (⋃ j, U_j j) = U ∩ φ ⁻¹' V')
    (hlocal : ∀ q₀ ∈ V, ∃ W : Set E, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V ∧ ∃ ψ : ι → E → E,
      (∀ j, DifferentiableOn ℂ (ψ j) W) ∧ (∀ j, MapsTo (ψ j) W U) ∧
      (∀ j, ∀ q ∈ W, φ (ψ j q) = q) ∧
      (∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q)))
    {W : Set E} (hW : IsOpen W) (hWV : W ⊆ V) {ψ : ι → E → E}
    (hψd : ∀ j, DifferentiableOn ℂ (ψ j) W) (hψm : ∀ j, MapsTo (ψ j) W U)
    (hψ_inv : ∀ j, ∀ q ∈ W, φ (ψ j q) = q)
    (hψ_range : ∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q))
    {p q : E} (hp : p ∈ U) (hq : q ∈ W) :
    LinearMap.det (fderiv ℂ φ p).toLinearMap * bergmanKernel μ V (φ p) q =
      ∑ j : ι, bergmanKernel μ U p (ψ j q) *
        conj (LinearMap.det (fderiv ℂ (ψ j) q).toLinearMap) := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have hqV : q ∈ V := hWV hq
  have hU_ae : (⋃ j, U_j j) =ᵐ[μ] U := by
    rw [hcover]
    exact ae_eq_set_of_subset_null inter_subset_left hU'_null
  have hV_ae : V' =ᵐ[μ] V := ae_eq_set_of_subset_null hV'V hV'_null
  let g : E → ℂ := fun x ↦
    LinearMap.det (fderiv ℂ φ x).toLinearMap * bergmanKernel μ V (φ x) q
  let h : E → ℂ := fun x ↦
    ∑ j : ι, bergmanKernel μ U x (ψ j q) *
      conj (LinearMap.det (fderiv ℂ (ψ j) q).toLinearMap)
  have hg_diff : DifferentiableOn ℂ g U :=
    (differentiableOn_det_fderiv hU hφd).mul
      ((differentiableOn_bergmanKernel_left hV hqV).comp hφd hφm)
  have hh_diff : DifferentiableOn ℂ h U := DifferentiableOn.fun_sum fun j _ ↦
    (differentiableOn_bergmanKernel_left hU (hψm j hq)).mul_const _
  have hφ_sheet : ∀ j, IsBiholomorphicOn φ (U_j j) V' := fun j ↦
    have hj_sub : U_j j ⊆ U ∩ φ ⁻¹' V' := hcover ▸ subset_iUnion U_j j
    isBiholomorphicOn_sheet hφd (hΦ j) (hΦ_inv j)
      (hj_sub.trans inter_subset_left) (hj_sub.trans inter_subset_right)
  have hU_biUnion : (⋃ j ∈ (Finset.univ : Finset ι), U_j j) = ⋃ j, U_j j := by
    simp only [Finset.mem_univ, iUnion_true]
  have hg_mem : MemLp g 2 (μ.restrict U) := by
    have hgm_ae : AEStronglyMeasurable g (μ.restrict U) :=
      hg_diff.continuousOn.aestronglyMeasurable hU.measurableSet
    rw [memLp_two_iff_integrable_sq_norm hgm_ae]
    change IntegrableOn (fun x ↦ ‖g x‖ ^ 2) U μ
    rw [integrableOn_congr_set_ae hU_ae.symm, ← hU_biUnion]
    refine integrableOn_finset_iUnion.mpr fun j _ ↦ ?_
    have hpb := memLp_pullback_of_biholomorphicOn (hU_j j) (hφ_sheet j)
      ((differentiableOn_bergmanKernel_left hV hqV).mono hV'V)
      ((memLp_bergmanKernel_left hV hqV).mono_measure (Measure.restrict_mono_set μ hV'V))
    have hpb' : MemLp g 2 (μ.restrict (U_j j)) := by
      refine hpb.ae_eq (Eventually.of_forall fun x ↦ ?_)
      dsimp only [g]; rw [mul_comm]
    exact (memLp_two_iff_integrable_sq_norm hpb'.aestronglyMeasurable).mp hpb'
  have hh_mem : MemLp h 2 (μ.restrict U) :=
    memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_bergmanKernel_left hU (hψm j hq)).mul_const _
  have hinner : ∀ f : E → ℂ, DifferentiableOn ℂ f U → MemLp f 2 (μ.restrict U) →
      ∫ x in U, conj (g x) * f x ∂μ = ∫ x in U, conj (h x) * f x ∂μ := by
    intro f hfd hfm
    obtain ⟨F, hFd, hFm, hF_V', hF_W⟩ := exists_extension_localSum hU hV' hV'V hV'_null
      hφd hU_j hΦ hΦ_inv hdisj hcover hlocal hfd hfm
    have hg_int : IntegrableOn (fun x ↦ conj (g x) * f x) U μ :=
      (L2.integrable_inner (hg_mem.toLp g) (hfm.toLp f)).congr (by
        filter_upwards [hg_mem.coeFn_toLp, hfm.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, mul_comm])
    have hlhs : ∫ x in U, conj (g x) * f x ∂μ =
        ∑ j : ι, f (ψ j q) * LinearMap.det (fderiv ℂ (ψ j) q).toLinearMap := by
      rw [← Measure.restrict_congr_set hU_ae, ← hU_biUnion,
        integral_biUnion_finset Finset.univ (fun j _ ↦ (hU_j j).measurableSet)
          (fun i _ j _ hij ↦ hdisj hij) (fun j _ ↦ ?_)]
      swap
      · exact hg_int.mono_set
          ((subset_iUnion U_j j).trans (hcover.subset.trans inter_subset_left))
      have hterm : ∀ j : ι, ∫ x in U_j j, conj (g x) * f x ∂μ =
          ∫ y in V', conj (bergmanKernel μ V y q) *
            (f (Φ j y) * LinearMap.det (fderiv ℂ (Φ j) y).toLinearMap) ∂μ := by
        intro j
        have hΦd_j : DifferentiableOn ℂ (Φ j) V' := (isBiholomorphicOn_iff.mp (hΦ j)).1
        have hΦbij_j := (isBiholomorphicOn_iff.mp (hΦ j)).2.1
        have himg := integral_image_eq_integral_abs_det_fderiv_smul μ hV'.measurableSet
          (fun y hy ↦ ((hΦd_j.differentiableAt (hV'.mem_nhds hy)).restrictScalars ℝ).hasFDerivAt
            |>.hasFDerivWithinAt) hΦbij_j.injOn (fun x ↦ conj (g x) * f x)
        rw [hΦbij_j.image_eq] at himg
        rw [himg]
        refine setIntegral_congr_fun hV'.measurableSet fun y hy ↦ ?_
        let JΦ : ℂ := LinearMap.det (fderiv ℂ (Φ j) y).toLinearMap
        let Jφ : ℂ := LinearMap.det (fderiv ℂ φ (Φ j y)).toLinearMap
        have hj_sub : U_j j ⊆ U ∩ φ ⁻¹' V' := hcover ▸ subset_iUnion U_j j
        have hJ_mul : Jφ * JΦ = 1 :=
          det_fderiv_symm_mul hV' (hU_j j) hΦd_j (hφd.mono (hj_sub.trans inter_subset_left))
            hΦbij_j.mapsTo (hj_sub.trans inter_subset_right)
            (fun y hy ↦ hΦ_inv j y hy) (fun x hx ↦ by
              obtain ⟨y', hy', rfl⟩ := hΦbij_j.surjOn hx
              exact congrArg (Φ j) (hΦ_inv j y' hy')) hy
        have hnormJ : ((‖JΦ‖ ^ 2 : ℝ) : ℂ) = conj JΦ * JΦ := by
          rw [mul_comm, mul_conj, normSq_eq_norm_sq]
        rw [abs_det_fderiv_real_eq_norm_sq (hΦd_j.differentiableAt (hV'.mem_nhds hy)),
          real_smul, hnormJ]
        dsimp only [g]
        rw [hΦ_inv j y hy, map_mul]
        calc (conj JΦ * JΦ) * (conj Jφ * conj (bergmanKernel μ V y q) * f (Φ j y))
            = conj (Jφ * JΦ) * (conj (bergmanKernel μ V y q) * (f (Φ j y) * JΦ)) := by
                rw [map_mul]; ring
          _ = conj (bergmanKernel μ V y q) * (f (Φ j y) * JΦ) := by
                rw [hJ_mul, map_one, one_mul]
      simp_rw [hterm]
      rw [← MeasureTheory.integral_finsetSum]
      · have heqV' : ∫ y in V', ∑ j : ι, conj (bergmanKernel μ V y q) *
            (f (Φ j y) * LinearMap.det (fderiv ℂ (Φ j) y).toLinearMap) ∂μ =
            ∫ y in V, bergmanKernel μ V q y * F y ∂μ := by
          rw [← Measure.restrict_congr_set hV_ae]
          refine setIntegral_congr_fun hV'.measurableSet fun y hy ↦ ?_
          rw [← Finset.mul_sum, ← hF_V' y hy, ← bergmanKernel_conj_symm]
        rw [heqV', integral_bergmanKernel_mul_eq hV hqV hFd hFm,
          hF_W hW hWV hψd hψm hψ_inv hψ_range q hq]
      · intro j _
        have hj_sub : U_j j ⊆ U :=
          (subset_iUnion U_j j).trans (hcover.subset.trans inter_subset_left)
        have hpb := memLp_pullback_of_biholomorphicOn hV' (hΦ j) (hfd.mono hj_sub)
          (hfm.mono_measure (Measure.restrict_mono_set μ hj_sub))
        have hker_mem : MemLp (fun y ↦ bergmanKernel μ V y q) 2 (μ.restrict V') :=
          (memLp_bergmanKernel_left hV hqV).mono_measure (Measure.restrict_mono_set μ hV'V)
        exact (L2.integrable_inner (hker_mem.toLp _) (hpb.toLp _)).congr (by
          filter_upwards [hker_mem.coeFn_toLp, hpb.coeFn_toLp] with y h1 h2
          rw [h1, h2, RCLike.inner_apply, mul_comm])
    have hrhs : ∫ x in U, conj (h x) * f x ∂μ =
        ∑ j : ι, f (ψ j q) * LinearMap.det (fderiv ℂ (ψ j) q).toLinearMap := by
      have hcongr : ∀ x ∈ U, conj (h x) * f x = ∑ j : ι,
          LinearMap.det (fderiv ℂ (ψ j) q).toLinearMap *
            (bergmanKernel μ U (ψ j q) x * f x) := fun x _ ↦ by
        dsimp only [h]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, conj_conj, ← bergmanKernel_conj_symm]
        ring
      rw [setIntegral_congr_fun hU.measurableSet hcongr, MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [integral_const_mul, integral_bergmanKernel_mul_eq hU (hψm j hq) hfd hfm, mul_comm]
      · intro j _
        have hint_j : IntegrableOn (fun x ↦ bergmanKernel μ U (ψ j q) x * f x) U μ :=
          (L2.integrable_inner ((memLp_bergmanKernel_left hU (hψm j hq)).toLp _)
            (hfm.toLp f)).congr (by
              filter_upwards [(memLp_bergmanKernel_left hU (hψm j hq)).coeFn_toLp,
                hfm.coeFn_toLp] with x h1 h2
              rw [h1, h2, RCLike.inner_apply, ← bergmanKernel_conj_symm, mul_comm])
        exact hint_j.const_mul _
    exact hlhs.trans hrhs.symm
  have hdiff_zero : ∫ x in U, conj (g x - h x) * (g x - h x) ∂μ = 0 := by
    have hsub_int : ∫ x in U, (conj (g x) * (g x - h x) - conj (h x) * (g x - h x)) ∂μ = 0 := by
      have h1 : IntegrableOn (fun x ↦ conj (g x) * (g x - h x)) U μ :=
        (L2.integrable_inner (hg_mem.toLp g) ((hg_mem.sub hh_mem).toLp _)).congr (by
          filter_upwards [hg_mem.coeFn_toLp, (hg_mem.sub hh_mem).coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, Pi.sub_apply, RCLike.inner_apply, mul_comm])
      have h2 : IntegrableOn (fun x ↦ conj (h x) * (g x - h x)) U μ :=
        (L2.integrable_inner (hh_mem.toLp h) ((hg_mem.sub hh_mem).toLp _)).congr (by
          filter_upwards [hh_mem.coeFn_toLp, (hg_mem.sub hh_mem).coeFn_toLp] with x hx1 hx2
          rw [hx1, hx2, Pi.sub_apply, RCLike.inner_apply, mul_comm])
      have hin := hinner (g - h) (hg_diff.sub hh_diff) (hg_mem.sub hh_mem)
      dsimp only [Pi.sub_apply] at hin
      rw [integral_sub h1 h2, hin, sub_self]
    refine (setIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_).trans hsub_int
    rw [map_sub, sub_mul]
  have hnorm_zero : ∫ x in U, ‖g x - h x‖ ^ 2 ∂μ = 0 := by
    have hnorm_c : ∫ x in U, ((‖g x - h x‖ ^ 2 : ℝ) : ℂ) ∂μ = 0 := by
      refine (setIntegral_congr_fun hU.measurableSet fun x _ ↦ ?_).trans hdiff_zero
      rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    have hint_r : Integrable (fun x ↦ ((‖g x - h x‖ ^ 2 : ℝ) : ℂ)) (μ.restrict U) :=
      ((memLp_two_iff_integrable_sq_norm (hg_mem.sub hh_mem).aestronglyMeasurable).mp
        (hg_mem.sub hh_mem)).ofReal
    have hre := (Complex.reCLM.integral_comp_comm hint_r).trans
      ((congrArg Complex.reCLM hnorm_c).trans (map_zero Complex.reCLM))
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre
  have hae_norm : (fun x ↦ ‖g x - h x‖ ^ 2) =ᵐ[μ.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm (hg_mem.sub hh_mem).aestronglyMeasurable).mp
        (hg_mem.sub hh_mem))).mp hnorm_zero
  have hae_gh : g =ᵐ[μ.restrict U] h := by
    filter_upwards [hae_norm] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  exact Measure.eqOn_open_of_ae_eq hae_gh hU hg_diff.continuousOn hh_diff.continuousOn hp

/-- **Bell's transformation formula for finite-sheeted holomorphic covering quotients**:
under the covering quotient hypotheses on `(U, V, V', φ, Φ, U_j)` with local holomorphic
branches `hlocal` on `V`, for every `p ∈ U` and `q ∈ V'`,
`det(Dφ_p) * K_V(φ p, q) = ∑ j, K_U(p, Φ j q) * conj(det(D(Φ j)_q))`. -/
theorem bergmanKernel_of_coveringQuotient
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {U V V' : Set E} (hU : IsOpen U) (hV : IsOpen V) (hV' : IsOpen V') (hV'V : V' ⊆ V)
    (hV'_null : μ (V \ V') = 0)
    [Fintype ι] {φ : E → E} (hφd : DifferentiableOn ℂ φ U) (hφm : MapsTo φ U V)
    (hU'_null : μ (U \ (U ∩ φ ⁻¹' V')) = 0)
    {Φ : ι → E → E} {U_j : ι → Set E}
    (hU_j : ∀ j, IsOpen (U_j j)) (hΦ : ∀ j, IsBiholomorphicOn (Φ j) V' (U_j j))
    (hΦ_inv : ∀ j, ∀ q ∈ V', φ (Φ j q) = q)
    (hdisj : Pairwise fun i j ↦ Disjoint (U_j i) (U_j j))
    (hcover : (⋃ j, U_j j) = U ∩ φ ⁻¹' V')
    (hlocal : ∀ q₀ ∈ V, ∃ W : Set E, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V ∧ ∃ ψ : ι → E → E,
      (∀ j, DifferentiableOn ℂ (ψ j) W) ∧ (∀ j, MapsTo (ψ j) W U) ∧
      (∀ j, ∀ q ∈ W, φ (ψ j q) = q) ∧
      (∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q)))
    {p q : E} (hp : p ∈ U) (hq : q ∈ V') :
    LinearMap.det (fderiv ℂ φ p).toLinearMap * bergmanKernel μ V (φ p) q =
      ∑ j : ι, bergmanKernel μ U p (Φ j q) *
        conj (LinearMap.det (fderiv ℂ (Φ j) q).toLinearMap) := by
  have hΦ_d : ∀ j, DifferentiableOn ℂ (Φ j) V' := fun j ↦ (isBiholomorphicOn_iff.mp (hΦ j)).1
  have hΦ_m : ∀ j, MapsTo (Φ j) V' U := fun j q hq' ↦
    ((subset_iUnion U_j j).trans (hcover.subset.trans inter_subset_left))
      ((isBiholomorphicOn_iff.mp (hΦ j)).2.1.mapsTo hq')
  exact bergmanKernel_of_localBranches hU hV hV' hV'V hV'_null hφd hφm hU'_null hU_j hΦ
    hΦ_inv hdisj hcover hlocal hV' hV'V hΦ_d hΦ_m hΦ_inv (fun _ _ ↦ rfl) hp hq

end BellTransformation

/-! ### Sharpness and joint non-vacuity witnesses -/

section Witnesses

/-- **Measure-scaling sharpness witness**: for every additive Haar measure `μ` on `ℂ`, scaling
`μ` by `c = 2` strictly changes `bergmanKernel` on `ball (0 : ℂ) 1` at `(0, 0)`. -/
theorem exists_bergmanKernel_smul_ne_witness (μ : Measure ℂ) [μ.IsAddHaarMeasure] :
    ∃ (c : ℝ≥0∞) (U : Set ℂ) (z w : ℂ), 0 < c ∧ c ≠ ⊤ ∧
      bergmanKernel (c • μ) U z w ≠ bergmanKernel μ U z w := by
  refine ⟨2, ball (0 : ℂ) 1, 0, 0, by norm_num, by norm_num, ?_⟩
  have hbal : ∀ z ∈ ball (0 : ℂ) 1, ∀ c : ℂ, ‖c‖ ≤ 1 → c • z ∈ ball (0 : ℂ) 1 :=
    fun z hz c hc ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      exact (norm_smul c z).trans_le (mul_le_mul_of_nonneg_right hc (norm_nonneg z))
        |>.trans_lt (by linarith)
  have hk_val : bergmanKernel μ (ball (0 : ℂ) 1) 0 0 =
      ((μ.real (ball (0 : ℂ) 1))⁻¹ : ℂ) :=
    bergmanKernel_zero_zero isOpen_ball isBounded_ball (mem_ball_self zero_lt_one) hbal
  have hvol_pos : 0 < μ.real (ball (0 : ℂ) 1) := Metric.measureReal_ball_pos μ 0 one_pos
  have hk_ne : bergmanKernel μ (ball (0 : ℂ) 1) 0 0 ≠ 0 := by
    rw [hk_val]
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hvol_pos.ne')
  rw [bergmanKernel_smul_measure μ (by norm_num) (by norm_num)]
  intro heq
  have h2 : ((2 : ℝ≥0∞).toReal : ℂ)⁻¹ = 1 :=
    mul_right_cancel₀ hk_ne (heq.trans (one_mul _).symm)
  norm_num at h2

/-- **Biholomorphic Jacobian sharpness witness**: scaling `z ↦ 2 * z` is biholomorphic from
`ball (0 : ℂ) 1` onto `ball (0 : ℂ) 2` and multiplies `bergmanKernel` at `(0, 0)` by `4 ≠ 1`. -/
theorem exists_bergmanKernel_biholomorphic_witness (μ : Measure ℂ) [μ.IsAddHaarMeasure] :
    ∃ (φ : ℂ → ℂ) (U V : Set ℂ) (z w : ℂ),
      IsOpen U ∧ IsOpen V ∧ IsBiholomorphicOn φ U V ∧ z ∈ U ∧ w ∈ U ∧
      bergmanKernel μ U z w =
        bergmanKernel μ V (φ z) (φ w) *
          (LinearMap.det (fderiv ℂ φ z).toLinearMap *
            conj (LinearMap.det (fderiv ℂ φ w).toLinearMap)) ∧
      bergmanKernel μ U z w ≠ bergmanKernel μ V (φ z) (φ w) := by
  let L : ℂ ≃L[ℂ] ℂ :=
    { toFun := fun z ↦ (2 : ℂ) * z
      invFun := fun w ↦ (2 : ℂ)⁻¹ * w
      left_inv := fun z ↦ by ring
      right_inv := fun w ↦ by ring
      map_add' := fun x y ↦ by ring
      map_smul' := fun c x ↦ by simp; ring
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hIm : (L '' ball (0 : ℂ) 1) = ball (0 : ℂ) 2 := by
    ext w
    simp only [mem_image, mem_ball_zero_iff]
    refine ⟨?_, fun hw ↦ ⟨(2 : ℂ)⁻¹ * w, ?_, ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      change ‖(2 : ℂ) * z‖ < 2
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · rw [norm_mul, norm_inv, Complex.norm_ofNat]
      linarith
    · change (2 : ℂ) * ((2 : ℂ)⁻¹ * w) = w
      ring
  have hbihol : IsBiholomorphicOn L (ball (0 : ℂ) 1) (ball (0 : ℂ) 2) :=
    hIm ▸ L.isBiholomorphicOn (ball (0 : ℂ) 1)
  refine ⟨L, ball (0 : ℂ) 1, ball (0 : ℂ) 2, 0, 0, isOpen_ball, isOpen_ball, hbihol,
    mem_ball_self zero_lt_one, mem_ball_self zero_lt_one, ?_, ?_⟩
  · simpa [L] using bergmanKernel_of_isBiholomorphicOn isOpen_ball isOpen_ball hbihol
      (mem_ball_self zero_lt_one) (mem_ball_self zero_lt_one)
  · have hfd : fderiv ℂ (L : ℂ → ℂ) 0 = (L : ℂ →L[ℂ] ℂ) := L.toContinuousLinearMap.fderiv
    have hdet : LinearMap.det (fderiv ℂ (L : ℂ → ℂ) 0).toLinearMap = 2 := by
      rw [hfd]
      have hL_eq : ((L : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) = (2 : ℂ) • LinearMap.id :=
        LinearMap.ext fun x ↦ by simp [L]
      change LinearMap.det ((L : ℂ →L[ℂ] ℂ) : ℂ →ₗ[ℂ] ℂ) = 2
      rw [hL_eq, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self]
      simp
    have hbal2 : ∀ z ∈ ball (0 : ℂ) 2, ∀ c : ℂ, ‖c‖ ≤ 1 → c • z ∈ ball (0 : ℂ) 2 :=
      fun z hz c hc ↦ by
        rw [mem_ball_zero_iff] at hz ⊢
        exact (norm_smul c z).trans_le (mul_le_mul_of_nonneg_right hc (norm_nonneg z))
          |>.trans_lt (by linarith)
    have hkv_pos : bergmanKernel μ (ball (0 : ℂ) 2) 0 0 ≠ 0 := by
      rw [bergmanKernel_zero_zero isOpen_ball isBounded_ball
        (mem_ball_self (by norm_num)) hbal2]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Metric.measureReal_ball_pos μ 0 (by norm_num)).ne')
    have h0 : (L : ℂ → ℂ) 0 = 0 := map_zero L
    have hlaw0 := bergmanKernel_of_isBiholomorphicOn (μ := μ) isOpen_ball isOpen_ball hbihol
      (mem_ball_self zero_lt_one) (mem_ball_self zero_lt_one)
    rw [h0, hdet] at hlaw0
    rw [hlaw0]
    intro heq
    rw [h0] at heq
    have h4 : (2 : ℂ) * conj (2 : ℂ) = 1 :=
      mul_left_cancel₀ hkv_pos (heq.trans (mul_one _).symm)
    rw [map_ofNat] at h4
    norm_num at h4

private lemma sq_mem_slitPlane_iff {z : ℂ} :
    z ^ 2 ∈ Complex.slitPlane ↔ z.re ≠ 0 := by
  simp only [Complex.mem_slitPlane_iff, sq, Complex.mul_re, Complex.mul_im]
  constructor
  · rintro (h | h) hre
    · rw [hre] at h
      have hsq : 0 ≤ z.im * z.im := mul_self_nonneg z.im
      linarith
    · rw [hre] at h; simp at h
  · intro hre
    by_cases him : z.im = 0
    · left
      rw [him]
      nlinarith [mul_self_pos.mpr hre]
    · right
      have h2 : z.re * z.im + z.im * z.re = 2 * z.re * z.im := by ring
      rw [h2]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hre) him

private lemma exp_half_log_re_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    0 < (Complex.exp ((1 / 2 : ℂ) * Complex.log w)).re := by
  have hlog : (1 / 2 : ℂ) * Complex.log w =
      ((1 / 2 * Real.log ‖w‖ : ℝ) : ℂ) + (((1 / 2 * Complex.arg w : ℝ) : ℂ) * I) := by
    have hdecomp : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * I := by
      rw [← Complex.log_re w, ← Complex.log_im w, Complex.re_add_im]
    rw [hdecomp]
    push_cast
    ring
  rw [hlog, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]
  have harg_ne : Complex.arg w ≠ Real.pi := Complex.arg_eq_pi_iff.not.mpr fun h ↦ by
    rcases hw with hwre | hwim
    · linarith [h.1]
    · exact hwim h.2
  have harg_lt : Complex.arg w < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi w) harg_ne
  have harg_gt : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
  have hcos : 0 < Real.cos (1 / 2 * Complex.arg w) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  exact mul_pos (Real.exp_pos _) hcos

private lemma exp_half_log_sq {w : ℂ} (hw : w ≠ 0) :
    (Complex.exp ((1 / 2 : ℂ) * Complex.log w)) ^ 2 = w := by
  rw [sq, ← Complex.exp_add]
  have h : (1 / 2 : ℂ) * Complex.log w + (1 / 2 : ℂ) * Complex.log w = Complex.log w := by ring
  rw [h, Complex.exp_log hw]

private lemma norm_exp_half_log {w : ℂ} (hw : w ≠ 0) :
    ‖Complex.exp ((1 / 2 : ℂ) * Complex.log w)‖ = Real.sqrt ‖w‖ := by
  have hsq : ‖Complex.exp ((1 / 2 : ℂ) * Complex.log w)‖ ^ 2 = ‖w‖ := by
    rw [← norm_pow, exp_half_log_sq hw]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Joint non-vacuity witness for Bell's covering transformation formula**: the squaring map
`z ↦ z ^ 2` from the annulus `1 < ‖z‖ < 2` onto `1 < ‖w‖ < 4` satisfies every hypothesis of
`Complex.bergmanKernel_of_coveringQuotient` and `Complex.bergmanKernel_of_localBranches` with
`ι = Bool`, slit complement `V' = V ∩ Complex.slitPlane`, and non-trivial branch switching across
the branch cut. -/
theorem exists_bergmanKernel_coveringQuotient_witness (μ : Measure ℂ) [μ.IsAddHaarMeasure] :
    ∃ (U V V' : Set ℂ) (φ : ℂ → ℂ) (Φ : Bool → ℂ → ℂ) (U_j : Bool → Set ℂ),
      IsOpen U ∧ IsOpen V ∧ IsOpen V' ∧ V' ⊆ V ∧ μ (V \ V') = 0 ∧
      DifferentiableOn ℂ φ U ∧ MapsTo φ U V ∧ μ (U \ (U ∩ φ ⁻¹' V')) = 0 ∧
      (∀ j, IsOpen (U_j j)) ∧ (∀ j, IsBiholomorphicOn (Φ j) V' (U_j j)) ∧
      (∀ j, ∀ q ∈ V', φ (Φ j q) = q) ∧
      (Pairwise fun i j ↦ Disjoint (U_j i) (U_j j)) ∧
      (⋃ j, U_j j) = U ∩ φ ⁻¹' V' ∧
      (∀ q₀ ∈ V, ∃ W : Set ℂ, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V ∧ ∃ ψ : Bool → ℂ → ℂ,
        (∀ j, DifferentiableOn ℂ (ψ j) W) ∧ (∀ j, MapsTo (ψ j) W U) ∧
        (∀ j, ∀ q ∈ W, φ (ψ j q) = q) ∧
        (∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q))) ∧
      (∀ p ∈ U, ∀ q ∈ V',
        LinearMap.det (fderiv ℂ φ p).toLinearMap * bergmanKernel μ V (φ p) q =
          ∑ j : Bool, bergmanKernel μ U p (Φ j q) *
            conj (LinearMap.det (fderiv ℂ (Φ j) q).toLinearMap)) := by
  have : FiniteDimensional ℝ ℂ := Module.Finite.trans ℂ ℂ
  let U : Set ℂ := {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}
  let V : Set ℂ := {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < 4}
  let V' : Set ℂ := V ∩ Complex.slitPlane
  let φ : ℂ → ℂ := fun z ↦ z ^ 2
  let Φ : Bool → ℂ → ℂ := fun j w ↦
    if j then -Complex.exp ((1 / 2 : ℂ) * Complex.log w)
    else Complex.exp ((1 / 2 : ℂ) * Complex.log w)
  let U_j : Bool → Set ℂ := fun j ↦ if j then {z ∈ U | z.re < 0} else {z ∈ U | 0 < z.re}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hV' : IsOpen V' := hV.inter Complex.isOpen_slitPlane
  have hV'_ne0 : ∀ w ∈ V, w ≠ 0 := fun w hw h0 ↦ by
    have : (1 : ℝ) < ‖w‖ := hw.1
    rw [h0, norm_zero] at this
    linarith
  have hV'_null : μ (V \ V') = 0 := by
    have hsub : V \ V' ⊆ LinearMap.ker Complex.imCLM.toLinearMap := fun w hw ↦ by
      have hns : w ∉ Complex.slitPlane := fun hs ↦ hw.2 ⟨hw.1, hs⟩
      rw [Complex.mem_slitPlane_iff, not_or, not_not] at hns
      exact hns.2
    have hker_ne : LinearMap.ker Complex.imCLM.toLinearMap ≠ ⊤ := fun h ↦ by
      have hmem : (I : ℂ) ∈ LinearMap.ker Complex.imCLM.toLinearMap := h ▸ Submodule.mem_top
      simp at hmem
    exact measure_mono_null hsub (Measure.addHaar_submodule μ _ hker_ne)
  have hφd : DifferentiableOn ℂ φ U := (differentiable_pow 2).differentiableOn
  have hφm : MapsTo φ U V := fun z hz ↦ by
    refine ⟨?_, ?_⟩
    · change 1 < ‖z ^ 2‖; rw [norm_pow]; nlinarith [hz.1]
    · change ‖z ^ 2‖ < 4; rw [norm_pow]; nlinarith [hz.1, hz.2]
  have hcover : (⋃ j, U_j j) = U ∩ φ ⁻¹' V' := by
    ext z
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, U_j, V', Bool.exists_bool]
    constructor
    · rintro (⟨hzU, hzre⟩ | ⟨hzU, hzre⟩)
      · exact ⟨hzU, hφm hzU, sq_mem_slitPlane_iff.mpr hzre.ne'⟩
      · exact ⟨hzU, hφm hzU, sq_mem_slitPlane_iff.mpr hzre.ne⟩
    · rintro ⟨hzU, -, hzs⟩
      have hne : z.re ≠ 0 := sq_mem_slitPlane_iff.mp hzs
      rcases hne.lt_or_gt with hlt | hgt
      · right; exact ⟨hzU, hlt⟩
      · left; exact ⟨hzU, hgt⟩
  have hU'_null : μ (U \ (U ∩ φ ⁻¹' V')) = 0 := by
    have hsub : U \ (U ∩ φ ⁻¹' V') ⊆ LinearMap.ker Complex.reCLM.toLinearMap := fun z hz ↦ by
      have hns : z ^ 2 ∉ Complex.slitPlane := fun hs ↦ hz.2 ⟨hz.1, hφm hz.1, hs⟩
      exact by_contra fun hre ↦ hns (sq_mem_slitPlane_iff.mpr hre)
    have hker_ne : LinearMap.ker Complex.reCLM.toLinearMap ≠ ⊤ := fun h ↦ by
      have hmem : (1 : ℂ) ∈ LinearMap.ker Complex.reCLM.toLinearMap := h ▸ Submodule.mem_top
      simp at hmem
    exact measure_mono_null hsub (Measure.addHaar_submodule μ _ hker_ne)
  have hU_j : ∀ j, IsOpen (U_j j) := fun j ↦ by
    cases j
    · exact hU.inter (isOpen_lt continuous_const Complex.continuous_re)
    · exact hU.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hΦ_inv : ∀ j, ∀ q ∈ V', φ (Φ j q) = q := fun j q hq ↦ by
    cases j <;> simp only [φ, Φ, Bool.false_eq_true, ↓reduceIte, neg_sq]
    · exact exp_half_log_sq (hV'_ne0 q hq.1)
    · exact exp_half_log_sq (hV'_ne0 q hq.1)
  have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq zero_le_two]
  have hΦ_norm : ∀ j, ∀ q ∈ V', 1 < ‖Φ j q‖ ∧ ‖Φ j q‖ < 2 := fun j q hq ↦ by
    have hn : ‖Φ j q‖ = Real.sqrt ‖q‖ := by
      cases j <;> simp only [Φ, Bool.false_eq_true, ↓reduceIte, norm_neg]
      · exact norm_exp_half_log (hV'_ne0 q hq.1)
      · exact norm_exp_half_log (hV'_ne0 q hq.1)
    rw [hn]
    exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hq.1.1,
      by rw [hsqrt4]; exact Real.sqrt_lt_sqrt (norm_nonneg _) hq.1.2⟩
  have hΦ : ∀ j, IsBiholomorphicOn (Φ j) V' (U_j j) := fun j ↦ by
    have hd_exp : DifferentiableOn ℂ (fun w ↦ Complex.exp ((1 / 2 : ℂ) * Complex.log w)) V' :=
      fun w hw ↦ ((Complex.differentiableAt_log hw.2).const_mul _).cexp.differentiableWithinAt
    have hd_j : DifferentiableOn ℂ (Φ j) V' := by
      cases j
      · exact hd_exp
      · exact hd_exp.neg
    have hmaps : MapsTo (Φ j) V' (U_j j) := fun q hq ↦ by
      have hpos := exp_half_log_re_pos hq.2
      cases j
      · exact ⟨hΦ_norm false q hq, hpos⟩
      · refine ⟨hΦ_norm true q hq, ?_⟩
        simp only [Φ, ↓reduceIte, Complex.neg_re, neg_lt_zero]
        exact hpos
    refine IsBiholomorphicOn.of_inv hd_j (hφd.mono fun z hz ↦ by cases j <;> exact hz.1)
      hmaps (fun z hz ↦ ?_) (fun q hq ↦ hΦ_inv j q hq) (fun z hz ↦ ?_)
    · have hzU : z ∈ U := by cases j <;> exact hz.1
      have hzre : z.re ≠ 0 := by cases j <;> [exact hz.2.ne'; exact hz.2.ne]
      exact ⟨hφm hzU, sq_mem_slitPlane_iff.mpr hzre⟩
    · have hq : z ^ 2 ∈ V' := by
        have hzU : z ∈ U := by cases j <;> exact hz.1
        have hzre : z.re ≠ 0 := by cases j <;> [exact hz.2.ne'; exact hz.2.ne]
        exact ⟨hφm hzU, sq_mem_slitPlane_iff.mpr hzre⟩
      have hsq : (Φ j (z ^ 2)) ^ 2 = z ^ 2 := hΦ_inv j (z ^ 2) hq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · exact h1
      · exfalso
        have hpos := exp_half_log_re_pos hq.2
        cases j
        · have hz_pos : 0 < z.re := hz.2
          have h1 : (Φ false (z ^ 2)).re = -z.re := by rw [h2, Complex.neg_re]
          have h0 : 0 < (Φ false (z ^ 2)).re := hpos
          linarith
        · have hz_neg : z.re < 0 := hz.2
          have h1 : (Φ true (z ^ 2)).re = -z.re := by rw [h2, Complex.neg_re]
          have h3 : (Φ true (z ^ 2)).re < 0 := by
            simp only [Φ, ↓reduceIte, Complex.neg_re, neg_lt_zero]
            exact hpos
          linarith
  have hdisj : Pairwise fun i j ↦ Disjoint (U_j i) (U_j j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    cases i <;> cases j
    · exact hij rfl
    · linarith [hzi.2, hzj.2]
    · linarith [hzi.2, hzj.2]
    · exact hij rfl
  have hlocal : ∀ q₀ ∈ V, ∃ W : Set ℂ, IsOpen W ∧ q₀ ∈ W ∧ W ⊆ V ∧ ∃ ψ : Bool → ℂ → ℂ,
      (∀ j, DifferentiableOn ℂ (ψ j) W) ∧ (∀ j, MapsTo (ψ j) W U) ∧
      (∀ j, ∀ q ∈ W, φ (ψ j q) = q) ∧
      (∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q)) := by
    intro q₀ hq₀
    by_cases hqs : q₀ ∈ Complex.slitPlane
    · refine ⟨V', hV', ⟨hq₀, hqs⟩, inter_subset_left, Φ,
        fun j ↦ (isBiholomorphicOn_iff.mp (hΦ j)).1,
        fun j q hq ↦ hΦ_norm j q hq, hΦ_inv, fun _ _ ↦ rfl⟩
    · let W : Set ℂ := V ∩ ((- ·) ⁻¹' Complex.slitPlane)
      have hW : IsOpen W := hV.inter (Complex.isOpen_slitPlane.preimage continuous_neg)
      have hq₀W : q₀ ∈ W := by
        refine ⟨hq₀, ?_⟩
        rw [Complex.mem_slitPlane_iff, not_or, not_not, not_lt] at hqs
        rw [mem_preimage, Complex.mem_slitPlane_iff]
        left
        have hne := hV'_ne0 q₀ hq₀
        have hlt : q₀.re < 0 := lt_of_le_of_ne hqs.1 fun hre ↦
          hne (Complex.ext hre hqs.2)
        simpa using hlt
      let ψ : Bool → ℂ → ℂ := fun j w ↦
        if j then -(Complex.I * Complex.exp ((1 / 2 : ℂ) * Complex.log (-w)))
        else Complex.I * Complex.exp ((1 / 2 : ℂ) * Complex.log (-w))
      have hψd : ∀ j, DifferentiableOn ℂ (ψ j) W := fun j w hw ↦ by
        have h1 : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.I *
            Complex.exp ((1 / 2 : ℂ) * Complex.log (-x))) w :=
          (((Complex.differentiableAt_log hw.2).comp w
            differentiableAt_id.neg).const_mul _).cexp.const_mul _
        cases j
        · exact h1.differentiableWithinAt
        · exact h1.neg.differentiableWithinAt
      have hψm : ∀ j, MapsTo (ψ j) W U := fun j q hq ↦ by
        have hne : -q ≠ 0 := neg_ne_zero.mpr (hV'_ne0 q hq.1)
        have hn : ‖ψ j q‖ = Real.sqrt ‖q‖ := by
          cases j <;> simp only [ψ, Bool.false_eq_true, ↓reduceIte, norm_neg, norm_mul,
            Complex.norm_I, one_mul]
          · simpa using norm_exp_half_log hne
          · simpa using norm_exp_half_log hne
        rw [mem_ofPred_eq, hn]
        exact ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hq.1.1,
          by rw [hsqrt4]; exact Real.sqrt_lt_sqrt (norm_nonneg _) hq.1.2⟩
      have hψ_inv : ∀ j, ∀ q ∈ W, φ (ψ j q) = q := fun j q hq ↦ by
        have hne : -q ≠ 0 := neg_ne_zero.mpr (hV'_ne0 q hq.1)
        have hbase : (Complex.I * Complex.exp ((1 / 2 : ℂ) * Complex.log (-q))) ^ 2 = q := by
          rw [mul_pow, Complex.I_sq, exp_half_log_sq hne]; ring
        cases j
        · exact hbase
        · simp only [φ, ψ, ↓reduceIte, neg_sq]; exact hbase
      have hψ_range : ∀ q ∈ W ∩ V', Set.range (fun j ↦ ψ j q) = Set.range (fun j ↦ Φ j q) := by
        intro q hq
        have hqV' := hq.2
        have hqW := hq.1
        ext z
        simp only [mem_range, Bool.exists_bool]
        have hmem_ψ : ψ false q = z ∨ ψ true q = z ↔ z ^ 2 = q := by
          constructor
          · rintro (rfl | rfl)
            · exact hψ_inv false q hqW
            · exact hψ_inv true q hqW
          · intro hsq
            have h0 : z ^ 2 = (ψ false q) ^ 2 := hsq.trans (hψ_inv false q hqW).symm
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with h1 | h2
            · left; exact h1.symm
            · right; exact h2.symm
        have hmem_Φ : Φ false q = z ∨ Φ true q = z ↔ z ^ 2 = q := by
          constructor
          · rintro (rfl | rfl)
            · exact hΦ_inv false q hqV'
            · exact hΦ_inv true q hqV'
          · intro hsq
            have h0 : z ^ 2 = (Φ false q) ^ 2 := hsq.trans (hΦ_inv false q hqV').symm
            rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with h1 | h2
            · left; exact h1.symm
            · right; exact h2.symm
        rw [hmem_ψ, hmem_Φ]
      exact ⟨W, hW, hq₀W, inter_subset_left, ψ, hψd, hψm, hψ_inv, hψ_range⟩
  exact ⟨U, V, V', φ, Φ, U_j, hU, hV, hV', inter_subset_left, hV'_null, hφd, hφm,
    hU'_null, hU_j, hΦ, hΦ_inv, hdisj, hcover, hlocal,
    fun p hp q hq ↦ bergmanKernel_of_coveringQuotient hU hV hV' inter_subset_left hV'_null
      hφd hφm hU'_null hU_j hΦ hΦ_inv hdisj hcover hlocal hp hq⟩

end Witnesses

end Complex
