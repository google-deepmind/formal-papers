module

public import PaperLib.Analysis.Fourier.PaleyWienerConvex
public import TauCeti.Analysis.Distribution.ComplexPairing
public import TauCeti.Analysis.Distribution.TestFunction.Lp
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace

import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Bounded-Symbol Hankel Operators on Multi-Dimensional Paley–Wiener Spaces

On a finite-dimensional real inner product space `E` with Lebesgue measure and a frequency domain
`Ω ⊆ E`, this module defines spatial reflection `reflectLp`, conjugated `L^∞` reflection
`conjReflectInfty`, bounded-symbol Hankel operators `paleyWienerHankel Ω ψ` on `PW(Ω)`,
their `L^∞ → ℬ(PW(Ω))` continuity, adjoints, Fourier-side kernel representation, test-function
Paley–Wiener embeddings `pwOfTestFunc`, test-function convolution `testConv`, and the
distributional Hankel predicate `IsPaleyWienerHankel`.

## Main declarations

* `MeasureTheory.Integrable.ae_eq_fourierInv_fourier`
* `MeasureTheory.Lp.reflectLp`, `MeasureTheory.Lp.conjReflectInfty`,
  `MeasureTheory.Lp.coeFn_fourier_reflectLp`
* `MeasureTheory.Lp.paleyWienerHankel`, `MeasureTheory.Lp.paleyWienerHankelCLM`,
  `MeasureTheory.Lp.inner_paleyWienerHankel`, `MeasureTheory.Lp.adjoint_paleyWienerHankel`,
  `MeasureTheory.Lp.inner_paleyWienerHankel_eq_fourier`,
  `MeasureTheory.Lp.inner_paleyWienerHankel_eq_fourier_of_convex`,
  `MeasureTheory.Lp.inner_paleyWienerHankel_schwartz`
* `MeasureTheory.Lp.intOpen`, `MeasureTheory.Lp.starTest`, `MeasureTheory.Lp.translateTest`,
  `MeasureTheory.Lp.pwOfTestFunc`, `MeasureTheory.Lp.denseRange_pwOfTestFunc`,
  `MeasureTheory.Lp.testConv`, `MeasureTheory.Lp.IsPaleyWienerHankel`,
  `MeasureTheory.Lp.isPaleyWienerHankel_iff_two_smul`,
  `MeasureTheory.Lp.inner_paleyWienerHankel_pwOfTestFunc`,
  `MeasureTheory.Lp.isPaleyWienerHankel_paleyWienerHankel`

## References

* Konstantinos Bampouras, *Nehari's Theorem and Hardy's inequality for Paley--Wiener spaces*,
  arXiv:2504.05986 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter Set ContinuousLinearMap TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal FourierTransform InnerProductSpace
  NNReal Pointwise RealInnerProductSpace SchwartzMap Topology

/-! ### 0. Reflection, Conjugation, and Fourier Inversion Helpers -/

namespace MeasureTheory

section FourierInversionHelper
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An `L¹` function whose Fourier integral is also `L¹` agrees almost everywhere with the inverse
Fourier integral of its Fourier transform. -/
theorem Integrable.ae_eq_fourierInv_fourier {f : E → ℂ} (hf : Integrable f volume)
    (hFf : Integrable (𝓕 f) volume) : f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  let u : Lp ℂ 1 (volume : Measure E) := hf.toL1 f
  let v : Lp ℂ 1 (volume : Measure E) := hFf.toL1 (𝓕 f)
  have huv : 𝓕 (u : 𝓢'(E, ℂ)) = (v : 𝓢'(E, ℂ)) := by
    ext φ; rw [Lp.fourier_toTemperedDistribution_apply u hf hf.coeFn_toL1 φ,
      Lp.toTemperedDistribution_apply]
    exact integral_congr_ae (hFf.coeFn_toL1.mono fun _ hξ ↦ by dsimp only [v]; rw [hξ])
  have hinv : 𝓕⁻ (v : E → ℂ) = 𝓕⁻ (𝓕 f) := by
    ext t; simp only [Real.fourierInv_eq]
    exact integral_congr_ae (hFf.coeFn_toL1.mono fun _ hξ ↦ by dsimp only [v]; rw [hξ])
  filter_upwards [hf.coeFn_toL1, Lp.ae_eq_fourierInv_of_fourier_eq huv] with t ht1 ht2
  rw [← ht1, ht2, hinv]

end FourierInversionHelper

namespace Lp

section Reflection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Spatial reflection `(reflectLp f)(t) = f(-t)` as a unitary operator on `L²(E, ℂ)`. -/
@[expose] def reflectLp : Lp ℂ 2 (volume : Measure E) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure E) where
  toLinearEquiv :=
    { toFun := Lp.compMeasurePreservingₗ ℂ Neg.neg (Measure.measurePreserving_neg volume)
      invFun := Lp.compMeasurePreservingₗ ℂ Neg.neg (Measure.measurePreserving_neg volume)
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun f ↦ by
        refine Lp.ext ?_; have hmp := Measure.measurePreserving_neg (volume : Measure E)
        filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving Neg.neg hmp f)
            hmp, hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hmp)]
          with t h1 h2
        exact h1.trans (h2.trans (congrArg (⇑f) (neg_neg t)))
      right_inv := fun f ↦ by
        refine Lp.ext ?_; have hmp := Measure.measurePreserving_neg (volume : Measure E)
        filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving Neg.neg hmp f)
            hmp, hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving f hmp)]
          with t h1 h2
        exact h1.trans (h2.trans (congrArg (⇑f) (neg_neg t))) }
  norm_map' f := Lp.norm_compMeasurePreserving f (Measure.measurePreserving_neg volume)

theorem reflectLp_def (f : Lp ℂ 2 (volume : Measure E)) :
    reflectLp f =
      Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) f := rfl

theorem coeFn_reflectLp (f : Lp ℂ 2 (volume : Measure E)) :
    ⇑(reflectLp f) =ᵐ[volume] fun t ↦ f (-t) :=
  Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg volume)

@[simp] theorem reflectLp_reflectLp (f : Lp ℂ 2 (volume : Measure E)) :
    reflectLp (reflectLp f) = f := reflectLp.left_inv f

@[simp] theorem reflectLp_symm : (reflectLp (E := E)).symm = reflectLp :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- **Conjugated reflection `(conjReflectInfty ψ)(t) = star (ψ (-t))` on `L^∞(E, ℂ)`.** -/
@[expose] def conjReflectInfty :
    Lp ℂ ∞ (volume : Measure E) ≃ₗᵢ⋆[ℂ] Lp ℂ ∞ (volume : Measure E) where
  toLinearEquiv :=
    { toFun := fun ψ ↦
        star (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) ψ)
      invFun := fun ψ ↦
        star (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [map_add]; refine Lp.ext ?_
        set f₁ := Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) ψ₁
        set f₂ := Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) ψ₂
        filter_upwards [Lp.coeFn_star (f₁ + f₂), Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add (star f₁) (star f₂), Lp.coeFn_star f₁, Lp.coeFn_star f₂]
          with x h1 h2 h3 h4 h5
        simp only [Pi.star_apply, Pi.add_apply] at h1 h2 h3 h4 h5 ⊢
        rw [h1, h2, h3, h4, h5, star_add]
      map_smul' := fun c ψ ↦ by
        have hmp := Measure.measurePreserving_neg (volume : Measure E)
        set f := Lp.compMeasurePreserving Neg.neg hmp ψ
        have hsm : Lp.compMeasurePreserving Neg.neg hmp (c • ψ) = c • f :=
          (Lp.compMeasurePreservingₗ ℂ Neg.neg hmp).map_smul c ψ
        rw [hsm]; refine Lp.ext ?_
        filter_upwards [Lp.coeFn_star (c • f), Lp.coeFn_smul c f,
          Lp.coeFn_smul (starRingEnd ℂ c) (star f), Lp.coeFn_star f] with x h1 h2 h3 h4
        simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4, RCLike.star_def, map_mul]
      left_inv := fun ψ ↦ by
        refine Lp.ext ?_; have hmp := Measure.measurePreserving_neg (volume : Measure E)
        filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg hmp
            (star (Lp.compMeasurePreserving Neg.neg hmp ψ))),
          Lp.coeFn_compMeasurePreserving (star (Lp.compMeasurePreserving Neg.neg hmp ψ)) hmp,
          hmp.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg hmp ψ)),
          hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving ψ hmp)]
          with t h1 h2 h3 h4
        simp only [Pi.star_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4, neg_neg, star_star]
      right_inv := fun ψ ↦ by
        refine Lp.ext ?_; have hmp := Measure.measurePreserving_neg (volume : Measure E)
        filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg hmp
            (star (Lp.compMeasurePreserving Neg.neg hmp ψ))),
          Lp.coeFn_compMeasurePreserving (star (Lp.compMeasurePreserving Neg.neg hmp ψ)) hmp,
          hmp.quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg hmp ψ)),
          hmp.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving ψ hmp)]
          with t h1 h2 h3 h4
        simp only [Pi.star_apply, Function.comp_apply] at h1 h2 h3 h4 ⊢
        rw [h1, h2, h3, h4, neg_neg, star_star] }
  norm_map' ψ := by
    have hmp := Measure.measurePreserving_neg (volume : Measure E)
    change ‖star (Lp.compMeasurePreserving Neg.neg hmp ψ)‖ = ‖ψ‖
    simp only [Lp.norm_def]
    rw [congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_star _)),
      congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _).star
        (Lp.aestronglyMeasurable _) (.of_forall fun _ ↦ norm_star _))]
    exact Lp.norm_compMeasurePreserving ψ hmp

theorem conjReflectInfty_def (ψ : Lp ℂ ∞ (volume : Measure E)) :
    conjReflectInfty ψ =
      star (Lp.compMeasurePreserving Neg.neg (Measure.measurePreserving_neg volume) ψ) := rfl

theorem coeFn_conjReflectInfty (ψ : Lp ℂ ∞ (volume : Measure E)) :
    ⇑(conjReflectInfty ψ) =ᵐ[volume] fun t ↦ star (ψ (-t)) := by
  have hmp := Measure.measurePreserving_neg (volume : Measure E)
  filter_upwards [Lp.coeFn_star (Lp.compMeasurePreserving Neg.neg hmp ψ),
    Lp.coeFn_compMeasurePreserving ψ hmp] with t h1 h2
  rw [conjReflectInfty_def, h1, Pi.star_apply, h2, Function.comp_apply]

@[simp] theorem conjReflectInfty_conjReflectInfty (ψ : Lp ℂ ∞ (volume : Measure E)) :
    conjReflectInfty (conjReflectInfty ψ) = ψ := conjReflectInfty.left_inv ψ

@[simp] theorem conjReflectInfty_symm : (conjReflectInfty (E := E)).symm = conjReflectInfty :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

end Reflection

/-! ### 1. Bounded-Symbol Hankel Operators `H_ψ` on `PW(Ω)` -/

section BoundedSymbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Bounded-symbol Hankel operator `H_ψ` on `PW(Ω)`**, acting on `f ∈ PW(Ω)` by
`P_Ω (ψ · reflect f)`, where `(reflect f)(t) = f(-t)`. -/
@[expose] def paleyWienerHankel (Ω : Set E) (ψ : Lp ℂ ∞ (volume : Measure E)) :
    paleyWienerSubmodule Ω →L[ℂ] paleyWienerSubmodule Ω :=
  (paleyWienerSubmodule Ω).orthogonalProjectionOnto ∘L Lp.multiplicationOperator ψ ∘L
    (reflectLp (E := E)).toLinearIsometry.toContinuousLinearMap ∘L
      (paleyWienerSubmodule Ω).subtypeL

theorem paleyWienerHankel_def (Ω : Set E) (ψ : Lp ℂ ∞ (volume : Measure E)) :
    paleyWienerHankel Ω ψ =
      (paleyWienerSubmodule Ω).orthogonalProjectionOnto ∘L Lp.multiplicationOperator ψ ∘L
        (reflectLp (E := E)).toLinearIsometry.toContinuousLinearMap ∘L
          (paleyWienerSubmodule Ω).subtypeL := rfl

theorem coe_paleyWienerHankel_apply (Ω : Set E) (ψ : Lp ℂ ∞ (volume : Measure E))
    (f : paleyWienerSubmodule Ω) :
    ((paleyWienerHankel Ω ψ f : paleyWienerSubmodule Ω) : Lp ℂ 2 (volume : Measure E)) =
      paleyWienerProj Ω (ψ • reflectLp (f : Lp ℂ 2 (volume : Measure E))) := by
  simp only [paleyWienerHankel_def, comp_apply, Submodule.coe_orthogonalProjectionOnto_apply,
    paleyWienerProj_def, Lp.multiplicationOperator_apply]; rfl

@[simp] theorem paleyWienerHankel_zero (Ω : Set E) : paleyWienerHankel (E := E) Ω 0 = 0 := by
  ext1 f; simp [paleyWienerHankel_def]

@[simp] theorem paleyWienerHankel_add (Ω : Set E) (ψ₁ ψ₂ : Lp ℂ ∞ (volume : Measure E)) :
    paleyWienerHankel Ω (ψ₁ + ψ₂) = paleyWienerHankel Ω ψ₁ + paleyWienerHankel Ω ψ₂ := by
  ext1 f; simp [paleyWienerHankel_def, Lp.multiplicationOperator_add]

@[simp] theorem paleyWienerHankel_smul (Ω : Set E) (c : ℂ) (ψ : Lp ℂ ∞ (volume : Measure E)) :
    paleyWienerHankel Ω (c • ψ) = c • paleyWienerHankel Ω ψ := by
  ext1 f; simp [paleyWienerHankel_def, Lp.multiplicationOperator_smul]

/-- Operator norm bound `‖H_ψ‖ ≤ ‖ψ‖_∞`. -/
theorem norm_paleyWienerHankel_le (Ω : Set E) (ψ : Lp ℂ ∞ (volume : Measure E)) :
    ‖paleyWienerHankel Ω ψ‖ ≤ ‖ψ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun f ↦ ?_
  rw [← Submodule.norm_coe (paleyWienerHankel Ω ψ f), coe_paleyWienerHankel_apply]
  refine (norm_paleyWienerProj_le Ω _).trans ((Lp.norm_smul_le ψ _).trans ?_)
  rw [reflectLp.norm_map, Submodule.norm_coe]

/-- The bounded linear assignment `ψ ↦ H_ψ` from `L^∞(E, ℂ)` to `ℬ(PW(Ω))`. -/
@[expose] def paleyWienerHankelCLM (Ω : Set E) :
    Lp ℂ ∞ (volume : Measure E) →L[ℂ] (paleyWienerSubmodule Ω →L[ℂ] paleyWienerSubmodule Ω) :=
  LinearMap.mkContinuous
    { toFun := paleyWienerHankel Ω
      map_add' := paleyWienerHankel_add Ω
      map_smul' := paleyWienerHankel_smul Ω }
    1 fun ψ ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
      norm_paleyWienerHankel_le Ω ψ

@[simp] theorem paleyWienerHankelCLM_apply (Ω : Set E) (ψ : Lp ℂ ∞ (volume : Measure E)) :
    paleyWienerHankelCLM Ω ψ = paleyWienerHankel Ω ψ := rfl

/-- **Spatial inner product formula for `H_ψ`:**
`⟪g, H_ψ f⟫ = ∫ t, star (g t) * f (-t) * ψ t`. -/
theorem inner_paleyWienerHankel (Ω : Set E) (ψ : Lp ℂ ∞ (volume : Measure E))
    (f g : paleyWienerSubmodule Ω) :
    ⟪g, paleyWienerHankel Ω ψ f⟫_ℂ =
      ∫ t, star ((g : Lp ℂ 2 (volume : Measure E)) t) *
        (f : Lp ℂ 2 (volume : Measure E)) (-t) * ψ t := by
  change ⟪(g : Lp ℂ 2 (volume : Measure E)),
    ((paleyWienerHankel Ω ψ f : paleyWienerSubmodule Ω) : Lp ℂ 2 (volume : Measure E))⟫_ℂ = _
  rw [coe_paleyWienerHankel_apply, paleyWienerProj_def, ← Lp.multiplicationOperator_apply,
    ← Submodule.inner_starProjection_left_eq_right (K := paleyWienerSubmodule Ω),
    Submodule.starProjection_eq_self_iff.mpr g.property, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.multiplicationOperator_ae ψ (reflectLp (f : Lp ℂ 2 volume)),
    coeFn_reflectLp (f : Lp ℂ 2 volume)] with t hmul href
  simp only [RCLike.inner_apply, ← RCLike.star_def, hmul, href, smul_eq_mul]; ring

/-- **Adjoint of a bounded-symbol Hankel operator:**
`(paleyWienerHankel Ω ψ).adjoint = paleyWienerHankel Ω (conjReflectInfty ψ)`. -/
theorem adjoint_paleyWienerHankel (Ω : Set E) (ψ : Lp ℂ ∞ (volume : Measure E)) :
    (paleyWienerHankel Ω ψ).adjoint = paleyWienerHankel Ω (conjReflectInfty ψ) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff
    (paleyWienerHankel Ω (conjReflectInfty ψ)) (paleyWienerHankel Ω ψ)).mpr fun g f ↦ ?_).symm
  rw [← inner_conj_symm (paleyWienerHankel Ω (conjReflectInfty ψ) g) f,
    inner_paleyWienerHankel, inner_paleyWienerHankel, RCLike.star_def, ← integral_conj]
  simp_rw [← RCLike.star_def]
  rw [← integral_neg_eq_self (μ := (volume : Measure E))
    (fun t ↦ star (star ((f : Lp ℂ 2 volume) t) *
      (g : Lp ℂ 2 volume) (-t) * (conjReflectInfty ψ) t))]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae
      (coeFn_conjReflectInfty ψ)] with t hcr
  simp only [neg_neg, star_mul, star_star, hcr]; ring

private lemma measurePreserving_sub_left (z : E) :
    MeasurePreserving (fun x : E ↦ z - x) (volume : Measure E) (volume : Measure E) := by
  rw [show (fun x : E ↦ z - x) = (fun y : E ↦ z + y) ∘ Neg.neg from
    funext fun _ ↦ sub_eq_add_neg _ _]
  exact (MeasureTheory.measurePreserving_add_left volume z).comp
    (Measure.measurePreserving_neg volume)

private lemma memLp_fourierChar_inner (z : E) :
    MemLp (fun t : E ↦ (𝐞 ⟪t, z⟫ : ℂ)) ∞ (volume : Measure E) :=
  memLp_top_of_bound (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
    (Continuous.inner (E := E) continuous_id continuous_const))).aestronglyMeasurable
    1 (.of_forall fun _ ↦ le_of_eq (Circle.norm_coe _))

private lemma fourier_fourierChar_mul_reflect (z : E) (f : Lp ℂ 2 (volume : Measure E)) :
    ∀ᵐ x ∂volume,
      (𝓕 (Lp.multiplicationOperator ((memLp_fourierChar_inner z).toLp _)
        (reflectLp f) : Lp ℂ 2 volume)) x = (𝓕 f : Lp ℂ 2 volume) (z - x) := by
  set Φz : Lp ℂ ∞ (volume : Measure E) := (memLp_fourierChar_inner z).toLp _
  set hmp := measurePreserving_sub_left z
  let T : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    (Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap ∘L
      Lp.multiplicationOperator Φz ∘L (reflectLp (E := E)).toLinearIsometry.toContinuousLinearMap
  let S : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    (⟨Lp.compMeasurePreservingₗ ℂ (fun x : E ↦ z - x) hmp,
      fun u ↦ by simp [Lp.norm_compMeasurePreserving u hmp]⟩ :
        Lp ℂ 2 volume →ₗᵢ[ℂ] Lp ℂ 2 volume).toContinuousLinearMap ∘L
      (Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry.toContinuousLinearMap
  have heq : (T : Lp ℂ 2 volume → Lp ℂ 2 volume) ∘ SchwartzMap.toLpCLM ℂ ℂ 2 volume =
      (S : Lp ℂ 2 volume → Lp ℂ 2 volume) ∘ SchwartzMap.toLpCLM ℂ ℂ 2 volume := by
    ext1 φ; simp only [Function.comp_apply, T, S, comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      SchwartzMap.toLpCLM_apply]
    let h : E → ℂ := fun t ↦ (𝐞 ⟪t, z⟫ : ℂ) * φ (-t)
    have hh_int : Integrable h volume :=
      ((Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_of_integrable
        (φ.integrable (μ := volume))).bdd_mul (memLp_fourierChar_inner z).aestronglyMeasurable
          (.of_forall fun _ ↦ le_of_eq (Circle.norm_coe _))
    have hh_mem : MemLp h 2 volume := (memLp_fourierChar_inner z).mul
      ((φ.memLp 2 two_ne_zero (μ := volume)).comp_measurePreserving
        (Measure.measurePreserving_neg volume))
    have hmul_eq : Lp.multiplicationOperator Φz (reflectLp (φ.toLp 2 volume)) = hh_mem.toLp h := by
      refine Lp.ext ?_
      filter_upwards [Lp.multiplicationOperator_ae Φz (reflectLp (φ.toLp 2 volume)),
        (memLp_fourierChar_inner z).coeFn_toLp, coeFn_reflectLp (φ.toLp 2 volume),
        (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp (p := 2) two_ne_zero volume), hh_mem.coeFn_toLp] with t h1 h2 h3 h4 h5
      dsimp only [Function.comp_apply] at h4; rw [h1, smul_eq_mul, h2, h3, h4, h5]
    have hFh (x : E) : 𝓕 h x = 𝓕 (φ : E → ℂ) (z - x) := by
      rw [Real.fourier_eq, Real.fourier_eq, ← integral_neg_eq_self (μ := (volume : Measure E))
        (fun u : E ↦ 𝐞 (-inner ℝ u (z - x)) • (φ : E → ℂ) u)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp_rw [h, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, ← mul_assoc,
        ← Complex.exp_add]
      exact congrArg (· * φ (-t)) (congrArg Complex.exp
        (by simp only [inner_neg_left, inner_sub_right]; push_cast; ring))
    refine Lp.ext ?_; rw [hmul_eq]
    change ((𝓕 (hh_mem.toLp h) : Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
      (Lp.compMeasurePreserving (fun x ↦ z - x) hmp (𝓕 (φ.toLp 2 volume)) : E → ℂ)
    rw [SchwartzMap.toLp_fourier_eq φ]
    filter_upwards [hh_int.coeFn_fourier_toLp hh_mem,
      Lp.coeFn_compMeasurePreserving ((𝓕 φ).toLp 2 volume) hmp,
      hmp.quasiMeasurePreserving.ae_eq_comp ((𝓕 φ).coeFn_toLp (p := 2) two_ne_zero volume)]
      with x h1 h2 h3
    rw [h1, hFh x, h2]; exact (h3.trans (congrFun (SchwartzMap.fourier_coe φ) (z - x))).symm
  have hTS : T = S := DFunLike.coe_injective
    ((SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top).equalizer
      T.continuous S.continuous heq)
  filter_upwards [Lp.coeFn_compMeasurePreserving (𝓕 f : Lp ℂ 2 volume) hmp] with x hx
  exact (congrFun (congrArg (fun (A : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume) ↦ (⇑(A f) : E → ℂ))
    hTS) x).trans hx

/-- Pointwise a.e. Fourier transform of the spatial reflection `reflectLp f`. -/
theorem coeFn_fourier_reflectLp (f : Lp ℂ 2 (volume : Measure E)) :
    (𝓕 (reflectLp f) : Lp ℂ 2 (volume : Measure E)) =ᵐ[volume]
      fun x ↦ (𝓕 f : Lp ℂ 2 (volume : Measure E)) (-x) := by
  have hm1 : Lp.multiplicationOperator ((memLp_fourierChar_inner (0 : E)).toLp _) (reflectLp f) =
      reflectLp f := by
    refine Lp.ext ?_
    filter_upwards [Lp.multiplicationOperator_ae ((memLp_fourierChar_inner (0 : E)).toLp _)
      (reflectLp f), (memLp_fourierChar_inner (0 : E)).coeFn_toLp] with t h1 h2
    rw [h1, smul_eq_mul, h2]; simp
  filter_upwards [fourier_fourierChar_mul_reflect (0 : E) f] with x hx
  rw [hm1] at hx; simpa using hx

/-- **Fourier-side kernel formula for `H_ψ`** when `ψ` has an integrable representative `ψ₀` with
integrable Fourier transform `𝓕 ψ₀`. -/
theorem inner_paleyWienerHankel_eq_fourier {Ω : Set E} (hΩ : NullMeasurableSet Ω volume)
    (ψ : Lp ℂ ∞ (volume : Measure E)) {ψ₀ : E → ℂ} (hψ : (ψ : E → ℂ) =ᵐ[volume] ψ₀)
    (hψ₀ : Integrable ψ₀ volume) (hFψ₀ : Integrable (𝓕 ψ₀) volume)
    (f g : paleyWienerSubmodule Ω) :
    ⟪g, paleyWienerHankel Ω ψ f⟫_ℂ =
      ∫ x in Ω, ∫ y in Ω,
        star ((𝓕 (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) x) *
          𝓕 ψ₀ (x + y) *
          (𝓕 (f : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) y := by
  let gLp : Lp ℂ 2 (volume : Measure E) := g; let fLp : Lp ℂ 2 (volume : Measure E) := f
  let G : Lp ℂ 2 (volume : Measure E) := 𝓕 gLp; let F : Lp ℂ 2 (volume : Measure E) := 𝓕 fLp
  let F₀ : E → ℂ := (Lp.aestronglyMeasurable F).mk F
  have hF₀ : StronglyMeasurable F₀ := (Lp.aestronglyMeasurable F).stronglyMeasurable_mk
  have hF_ae : (F : E → ℂ) =ᵐ[volume] F₀ := (Lp.aestronglyMeasurable F).ae_eq_mk
  have hfg_mem : Integrable (fun t : E ↦ star (gLp t) * fLp (-t)) volume :=
    (Lp.memLp gLp).star.integrable_mul
      ((Lp.memLp fLp).comp_measurePreserving (Measure.measurePreserving_neg volume))
  have h1 : ⟪g, paleyWienerHankel Ω ψ f⟫_ℂ =
      ∫ t : E, (star (gLp t) * fLp (-t)) * 𝓕⁻ (𝓕 ψ₀) t := by
    rw [inner_paleyWienerHankel]; refine integral_congr_ae ?_
    filter_upwards [hψ, hψ₀.ae_eq_fourierInv_fourier hFψ₀] with t ht1 ht2; rw [ht1, ht2]
  have hprod₁ : Integrable (fun p : E × E ↦ (star (gLp p.1) * fLp (-p.1)) *
      ((𝐞 ⟪p.1, p.2⟫ : ℂ) * 𝓕 ψ₀ p.2)) (volume.prod volume) :=
    (hfg_mem.norm.mul_prod hFψ₀.norm).mono'
      (hfg_mem.aestronglyMeasurable.comp_fst.mul
        ((continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
          (Continuous.inner (E := E) continuous_fst continuous_snd))).aestronglyMeasurable.mul
            hFψ₀.aestronglyMeasurable.comp_snd))
      (.of_forall fun p ↦ by simp only [norm_mul, Circle.norm_coe, one_mul, le_rfl])
  have h2 : (∫ t : E, (star (gLp t) * fLp (-t)) * 𝓕⁻ (𝓕 ψ₀) t) =
      ∫ z : E, 𝓕 ψ₀ z * ∫ x : E, star (G x) * F₀ (z - x) := by
    calc ∫ t : E, (star (gLp t) * fLp (-t)) * 𝓕⁻ (𝓕 ψ₀) t
        = ∫ t : E, ∫ z : E, (star (gLp t) * fLp (-t)) * ((𝐞 ⟪t, z⟫ : ℂ) * 𝓕 ψ₀ z) :=
          integral_congr_ae (.of_forall fun t ↦ by
            simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul, real_inner_comm _ t,
              integral_const_mul])
      _ = ∫ z : E, ∫ t : E, (star (gLp t) * fLp (-t)) * ((𝐞 ⟪t, z⟫ : ℂ) * 𝓕 ψ₀ z) :=
          integral_integral_swap hprod₁
      _ = ∫ z : E, 𝓕 ψ₀ z * ∫ x : E, star (G x) * F₀ (z - x) := by
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          simp_rw [show (fun t : E ↦ (star (gLp t) * fLp (-t)) * ((𝐞 ⟪t, z⟫ : ℂ) * 𝓕 ψ₀ z)) =
            fun t ↦ 𝓕 ψ₀ z * (star (gLp t) * ((𝐞 ⟪t, z⟫ : ℂ) * fLp (-t))) from
            funext fun t ↦ by ring, integral_const_mul]
          refine congrArg (𝓕 ψ₀ z * ·) ?_
          set Φz : Lp ℂ ∞ (volume : Measure E) := (memLp_fourierChar_inner z).toLp _
          have hL2 : (∫ t : E, star (gLp t) * ((𝐞 ⟪t, z⟫ : ℂ) * fLp (-t))) =
              ⟪gLp, Lp.multiplicationOperator Φz (reflectLp fLp)⟫_ℂ := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [Lp.multiplicationOperator_ae Φz (reflectLp fLp),
              (memLp_fourierChar_inner z).coeFn_toLp, coeFn_reflectLp fLp] with t hm hφ hr
            rw [RCLike.inner_apply, ← RCLike.star_def, hm, hφ, hr, smul_eq_mul]; ring
          rw [hL2, ← Lp.inner_fourier_eq, L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [fourier_fourierChar_mul_reflect z fLp,
            (measurePreserving_sub_left z).quasiMeasurePreserving.ae_eq_comp hF_ae]
            with x hx hFx
          dsimp only [Function.comp_apply] at hFx
          rw [RCLike.inner_apply, ← RCLike.star_def, hx, hFx]; ring
  have hprod₂ : Integrable (fun p : E × E ↦ 𝓕 ψ₀ p.1 * (star (G p.2) * F₀ (p.1 - p.2)))
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable
        (fun p : E × E ↦ 𝓕 ψ₀ p.1 * (star (G p.2) * F₀ (p.1 - p.2))) (volume.prod volume) :=
      hFψ₀.aestronglyMeasurable.comp_fst.mul ((Lp.aestronglyMeasurable G).star.comp_snd.mul
        (hF₀.comp_measurable (measurable_fst.sub measurable_snd)).aestronglyMeasurable)
    have hFz (z : E) : MemLp (fun x : E ↦ F₀ (z - x)) 2 volume :=
      ((Lp.memLp F).ae_eq hF_ae).comp_measurePreserving (measurePreserving_sub_left z)
    rw [integrable_prod_iff hmeas]
    refine ⟨.of_forall fun z ↦ ((Lp.memLp G).star.integrable_mul (hFz z)).const_mul (𝓕 ψ₀ z), ?_⟩
    set C : ℝ := (∫ x : E, ‖G x‖ ^ 2) + (∫ x : E, ‖F₀ x‖ ^ 2)
    refine (hFψ₀.norm.mul_const C).mono' hmeas.norm.integral_prod_right' (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [norm_mul, integral_const_mul, norm_star]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hG2 : Integrable (fun x : E ↦ ‖G x‖ ^ 2) volume := (Lp.memLp G).norm.integrable_sq
    have hF2 : Integrable (fun x : E ↦ ‖F₀ (z - x)‖ ^ 2) volume := (hFz z).norm.integrable_sq
    refine (integral_mono ((Lp.memLp G).norm.integrable_mul (hFz z).norm) (hG2.add hF2)
      fun x ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]
                 nlinarith [sq_nonneg (‖G x‖ - ‖F₀ (z - x)‖)]).trans_eq ?_
    change (∫ x : E, ‖G x‖ ^ 2 + ‖F₀ (z - x)‖ ^ 2) = C
    rw [integral_add hG2 hF2, integral_sub_left_eq_self (fun y : E ↦ ‖F₀ y‖ ^ 2) volume z]
  have h3 : (∫ z : E, 𝓕 ψ₀ z * ∫ x : E, star (G x) * F₀ (z - x)) =
      ∫ x : E, ∫ y : E, star (G x) * 𝓕 ψ₀ (x + y) * F y := by
    calc (∫ z : E, 𝓕 ψ₀ z * ∫ x : E, star (G x) * F₀ (z - x))
        = ∫ z : E, ∫ x : E, 𝓕 ψ₀ z * (star (G x) * F₀ (z - x)) :=
          integral_congr_ae (.of_forall fun z ↦ (integral_const_mul _ _).symm)
      _ = ∫ x : E, ∫ z : E, 𝓕 ψ₀ z * (star (G x) * F₀ (z - x)) := integral_integral_swap hprod₂
      _ = ∫ x : E, ∫ y : E, star (G x) * 𝓕 ψ₀ (x + y) * F y :=
          integral_congr_ae (.of_forall fun x ↦ by
            have hcov := integral_add_left_eq_self
              (fun z ↦ 𝓕 ψ₀ z * (star (G x) * F₀ (z - x))) (μ := volume) x
            dsimp only; rw [← hcov]
            exact integral_congr_ae (hF_ae.mono fun y hy ↦ by
              dsimp only; rw [add_sub_cancel_left, ← hy]; ring))
  have h4 : (∫ x : E, ∫ y : E, star (G x) * 𝓕 ψ₀ (x + y) * F y) =
      ∫ x in Ω, ∫ y in Ω, star (G x) * 𝓕 ψ₀ (x + y) * F y := by
    rw [← integral_indicator₀ hΩ]; refine integral_congr_ae ?_
    filter_upwards [isPaleyWienerOn_iff.mp (mem_paleyWienerSubmodule.mp g.property)] with x hxg
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, ← integral_indicator₀ hΩ]; refine integral_congr_ae ?_
      filter_upwards [isPaleyWienerOn_iff.mp (mem_paleyWienerSubmodule.mp f.property)] with y hyf
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, hyf hy, mul_zero]
    · rw [indicator_of_notMem hx]
      simp_rw [show G x = 0 from hxg hx, star_zero, zero_mul, integral_zero]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Convex-domain specialization of `inner_paleyWienerHankel_eq_fourier`. -/
theorem inner_paleyWienerHankel_eq_fourier_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    (ψ : Lp ℂ ∞ (volume : Measure E)) {ψ₀ : E → ℂ} (hψ : (ψ : E → ℂ) =ᵐ[volume] ψ₀)
    (hψ₀ : Integrable ψ₀ volume) (hFψ₀ : Integrable (𝓕 ψ₀) volume)
    (f g : paleyWienerSubmodule Ω) :
    ⟪g, paleyWienerHankel Ω ψ f⟫_ℂ =
      ∫ x in Ω, ∫ y in Ω,
        star ((𝓕 (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) x) *
          𝓕 ψ₀ (x + y) *
          (𝓕 (f : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) y :=
  inner_paleyWienerHankel_eq_fourier (hΩ.nullMeasurableSet volume) ψ hψ hψ₀ hFψ₀ f g

/-- Schwartz-symbol specialization of `inner_paleyWienerHankel_eq_fourier`. -/
theorem inner_paleyWienerHankel_schwartz {Ω : Set E} (hΩ : NullMeasurableSet Ω volume)
    (φ : 𝓢(E, ℂ)) (f g : paleyWienerSubmodule Ω) :
    ⟪g, paleyWienerHankel Ω (φ.toLp ∞ volume) f⟫_ℂ =
      ∫ x in Ω, ∫ y in Ω,
        star ((𝓕 (g : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) x) *
          𝓕 (φ : E → ℂ) (x + y) *
          (𝓕 (f : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E)) y :=
  inner_paleyWienerHankel_eq_fourier hΩ (φ.toLp ∞ volume)
    (φ.coeFn_toLp (p := ∞) ENNReal.top_ne_zero volume)
    (φ.integrable (μ := volume)) ((𝓕 φ).integrable (μ := volume) |>.congr
      (.of_forall fun ξ ↦ congrFun (SchwartzMap.fourier_coe φ) ξ)) f g

end BoundedSymbol

/-! ### 2. Distributional Hankel Predicate & Bounded-Symbol Embedding -/

section DistributionalBasic

/-- Open interior of a set `Ω ⊆ E` packaged as `TopologicalSpace.Opens E`. -/
@[expose, reducible] def intOpen {E : Type*} [TopologicalSpace E] (Ω : Set E) : Opens E :=
  ⟨interior Ω, isOpen_interior⟩

theorem coe_intOpen {E : Type*} [TopologicalSpace E] (Ω : Set E) :
    (intOpen Ω : Set E) = interior Ω := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Complex conjugation on complex-valued test functions `𝓓(U, ℂ)`. -/
@[expose] def starTest {U : Opens E} : 𝓓(U, ℂ) →L[ℝ] 𝓓(U, ℂ) :=
  TestFunction.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap

@[simp] theorem starTest_apply {U : Opens E} (v : 𝓓(U, ℂ)) (x : E) :
    starTest v x = star (v x) := by simp [starTest]

theorem tsupport_starTest {U : Opens E} (v : 𝓓(U, ℂ)) : tsupport (starTest v) ⊆ tsupport v :=
  tsupport_comp_subset Complex.conjCLE.toContinuousLinearMap.map_zero v

/-- Translate a test function `φ ∈ 𝓓(U, ℂ)` by `h` (`x ↦ φ (x - h)`). -/
@[expose] def translateTest {U : Opens E} (φ : 𝓓(U, ℂ)) (h : E)
    (hφ : MapsTo (· + h) (tsupport φ) U) : 𝓓(U, ℂ) where
  toFun x := φ (x - h)
  contDiff' := φ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' := by
    simpa [sub_eq_add_neg, Function.comp_def, Homeomorph.addRight] using
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-h))
  tsupport_subset' y hy := by
    rw [TauCeti.tsupport_comp_sub_right] at hy; simpa using hφ hy

@[simp] theorem translateTest_apply {U : Opens E} (φ : 𝓓(U, ℂ)) (h : E)
    (hφ : MapsTo (· + h) (tsupport φ) U) (x : E) :
    translateTest φ h hφ x = φ (x - h) := rfl

theorem tsupport_translateTest {U : Opens E} (φ : 𝓓(U, ℂ)) (h : E)
    (hφ : MapsTo (· + h) (tsupport φ) U) :
    tsupport (translateTest φ h hφ) ⊆ (· + h) '' tsupport φ := by
  intro y hy
  rw [show ⇑(translateTest φ h hφ) = fun z ↦ φ (z - h) from funext (translateTest_apply φ h hφ),
    TauCeti.tsupport_comp_sub_right] at hy
  exact ⟨y - h, hy, sub_add_cancel y h⟩

private lemma interior_add_interior_eq_two_smul {Ω : Set E} (hΩ : Convex ℝ Ω) :
    interior Ω + interior Ω = (2 : ℝ) • interior Ω := by
  ext z; constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨(2⁻¹ : ℝ) • (x + y), ?_, by dsimp only; simp only [smul_smul]; norm_num⟩
    simpa [smul_add] using hΩ.interior hx hy (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, w, hw, (two_smul ℝ w).symm⟩

end DistributionalBasic

section Distributional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem mem_paleyWienerSubmodule_fourierInv_ambientToLp {Ω : Set E} {U : Opens E}
    (hU : (U : Set E) ⊆ Ω) (u : 𝓓(U, ℂ)) :
    𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) u) ∈ paleyWienerSubmodule Ω := by
  rw [mem_paleyWienerSubmodule, isPaleyWienerOn_iff, FourierTransform.fourier_fourierInv_eq]
  filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E)) u]
    with ξ hξ hnot
  rw [hξ]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ hnot (hU (u.tsupport_subset hm))

/-- The Paley–Wiener element `f ∈ PW(Ω)` whose Fourier transform is `u ∈ 𝓓(U, ℂ)`. -/
@[expose] def pwOfTestFunc {Ω : Set E} {U : Opens E} (hU : (U : Set E) ⊆ Ω) :
    𝓓(U, ℂ) →L[ℝ] paleyWienerSubmodule Ω where
  toLinearMap :=
    { toFun := fun u ↦ ⟨𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) u),
        mem_paleyWienerSubmodule_fourierInv_ambientToLp hU u⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [FourierTransform.fourierInv_add])
      map_smul' := fun c u ↦ Subtype.ext (by
        change 𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) (c • u)) =
          (c : ℂ) • 𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) u)
        rw [(TestFunction.ambientToLp ℝ 2 (volume : Measure E)).map_smul c u]
        exact (Lp.fourierTransformₗᵢ E ℂ).symm.map_smul (c : ℂ) _) }
  cont := Continuous.subtype_mk ((Lp.fourierTransformₗᵢ E ℂ).symm.continuous.comp
    (TestFunction.ambientToLp ℝ 2 (volume : Measure E)).continuous) _

@[simp] theorem coe_pwOfTestFunc {Ω : Set E} {U : Opens E} (hU : (U : Set E) ⊆ Ω) (u : 𝓓(U, ℂ)) :
    (pwOfTestFunc hU u : Lp ℂ 2 (volume : Measure E)) =
      𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) u) := rfl

theorem fourier_pwOfTestFunc {Ω : Set E} {U : Opens E} (hU : (U : Set E) ⊆ Ω) (u : 𝓓(U, ℂ)) :
    ⇑(𝓕 (pwOfTestFunc hU u : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E))
      =ᵐ[volume] u := by
  rw [coe_pwOfTestFunc, FourierTransform.fourier_fourierInv_eq]
  exact TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E)) u

theorem pwOfTestFunc_smul {Ω : Set E} {U : Opens E} (hU : (U : Set E) ⊆ Ω)
    (c : ℂ) (u : 𝓓(U, ℂ)) : pwOfTestFunc hU (c • u) = c • pwOfTestFunc hU u := by
  refine Subtype.ext ((Lp.fourierTransformₗᵢ E ℂ).injective ?_)
  rw [coe_pwOfTestFunc, SetLike.val_smul, coe_pwOfTestFunc]
  change 𝓕 (𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) (c • u))) =
    𝓕 (c • 𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) u))
  rw [FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq,
    FourierTransform.fourier_fourierInv_eq]
  refine Lp.ext ?_
  filter_upwards [
    TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E)) (c • u),
    Lp.coeFn_smul c (TestFunction.ambientToLp ℝ 2 (volume : Measure E) u),
    TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E)) u] with x h1 h2 h3
  rw [h1, h2, Pi.smul_apply, h3]; rfl

theorem norm_pwOfTestFunc {Ω : Set E} {U : Opens E} (hU : (U : Set E) ⊆ Ω) (u : 𝓓(U, ℂ)) :
    ‖pwOfTestFunc hU u‖ = ‖TestFunction.ambientToLp ℝ 2 (volume : Measure E) u‖ := by
  rw [← Submodule.norm_coe, coe_pwOfTestFunc]; exact (Lp.fourierTransformₗᵢ E ℂ).symm.norm_map _

/-- On any convex set `Ω`, the image of `pwOfTestFunc` on `intOpen Ω` is dense in `PW(Ω)`. -/
theorem denseRange_pwOfTestFunc {Ω : Set E} (hΩ : Convex ℝ Ω) :
    DenseRange (pwOfTestFunc (Ω := Ω) (U := intOpen Ω) interior_subset) := by
  let U : Opens E := intOpen Ω
  let μU : Measure U := (volume : Measure E).comap Subtype.val
  have := U.isOpen.locallyCompactSpace
  have hm : MeasurableEmbedding (Subtype.val : U → E) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hmap_eq : μU.map Subtype.val = (volume : Measure E).restrict (U : Set E) := by
    rw [hm.map_comap, Subtype.range_coe]
  have hqmp : QuasiMeasurePreserving (Subtype.val : U → E) μU volume :=
    ⟨hm.measurable.aemeasurable, hmap_eq.symm ▸ Measure.restrict_le_self.absolutelyContinuous⟩
  have : IsFiniteMeasureOnCompacts μU := ⟨fun K hK ↦ by
    change (Measure.comap Subtype.val (volume : Measure E)) K < ⊤
    rw [hm.comap_apply]
    exact (hK.image continuous_subtypeVal).measure_lt_top⟩
  refine Metric.denseRange_iff.mpr fun f r hr ↦ ?_
  let F : Lp ℂ 2 (volume : Measure E) := 𝓕 (f : Lp ℂ 2 (volume : Measure E))
  have hF_int : ∀ᵐ ξ ∂volume, ξ ∉ (U : Set E) → F ξ = 0 :=
    isPaleyWienerOn_iff.mp ((isPaleyWienerOn_interior_iff_of_convex hΩ).mpr
      (mem_paleyWienerSubmodule.mp f.property))
  let fU_fn : U → ℂ := fun x ↦ F x.val
  have hfU_mem : MemLp fU_fn 2 μU := by
    have heq : eLpNorm fU_fn 2 μU = eLpNorm ((U : Set E).indicator ⇑F) 2 volume := by
      change eLpNorm (⇑F ∘ Subtype.val) 2 μU = _
      rw [← hm.eLpNorm_map_measure,
        hmap_eq, ← eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet]
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, heq]
    exact ((Lp.memLp F).indicator U.isOpen.measurableSet.nullMeasurableSet).eLpNorm_lt_top
  let fU : Lp ℂ 2 μU := hfU_mem.toLp fU_fn
  let ε : ℝ≥0∞ := ENNReal.ofReal (r / 2)
  have hε0 : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (half_pos hr)).ne'
  obtain ⟨g, hgc, hfg, hg, _⟩ := (Lp.memLp fU).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ENNReal.half_pos hε0).ne'
  obtain ⟨u, hu⟩ := hgc.exists_testFunction_eLpNorm_sub_le (n := (⊤ : ℕ∞)) (p := 2) (μ := μU) hg
    ENNReal.ofNat_ne_top (ENNReal.half_pos hε0).ne'
  refine ⟨u, ?_⟩
  have hdist (a b : paleyWienerSubmodule Ω) :
      dist a b = ‖(b : Lp ℂ 2 (volume : Measure E)) - (a : Lp ℂ 2 (volume : Measure E))‖ := by
    rw [Subtype.dist_eq, dist_eq_norm, neg_add_eq_sub]
  have hsub :
      ‖(pwOfTestFunc (U := intOpen Ω) interior_subset u : Lp ℂ 2 (volume : Measure E)) -
          (f : Lp ℂ 2 (volume : Measure E))‖ =
        ‖𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) u) -
          (f : Lp ℂ 2 (volume : Measure E))‖ :=
    congrArg (‖· - (f : Lp ℂ 2 (volume : Measure E))‖) (coe_pwOfTestFunc interior_subset u)
  rw [hdist f _, hsub, ← (Lp.fourierTransformₗᵢ E ℂ).norm_map, map_sub]
  change ‖𝓕 (𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) u)) - F‖ < r
  rw [FourierTransform.fourier_fourierInv_eq]
  have heLp : eLpNorm (⇑(TestFunction.ambientToLp ℝ 2 (volume : Measure E) u) - ⇑F) 2 volume ≤
      ε := by
    have hae : (⇑(TestFunction.ambientToLp ℝ 2 (volume : Measure E) u) - ⇑F) =ᵐ[volume]
        (U : Set E).indicator (Function.extend Subtype.val (fun x : U ↦ u x - fU_fn x) 0) := by
      filter_upwards [
        TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E)) u,
        hF_int] with ξ h1 h2
      rw [Pi.sub_apply, h1]
      by_cases hξ : ξ ∈ (U : Set E)
      · rw [indicator_of_mem hξ, Subtype.val_injective.extend_apply _ _ (⟨ξ, hξ⟩ : U)]
      · rw [indicator_of_notMem hξ, h2 hξ, sub_zero]
        exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hξ (u.tsupport_subset hmem)
    have heq2 : (Function.extend Subtype.val (fun x : U ↦ u x - fU_fn x) 0) ∘ Subtype.val =
        fun x : U ↦ u x - fU_fn x := funext fun x ↦ Subtype.val_injective.extend_apply _ _ x
    have hae2 : (fun x : U ↦ u x - fU_fn x) =ᵐ[μU] (fun x : U ↦ u x - g x) + (g - ⇑fU) := by
      filter_upwards [hfU_mem.coeFn_toLp] with x hx; simp [fU, hx]
    rw [eLpNorm_congr_ae hae,
      eLpNorm_indicator_eq_eLpNorm_restrict U.isOpen.measurableSet.nullMeasurableSet,
      ← hmap_eq, hm.eLpNorm_map_measure, heq2, eLpNorm_congr_ae hae2]
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [← ENNReal.add_halves ε]
    exact add_le_add
      (by rw [← eLpNorm_neg, show -(fun x : U ↦ u x - g x) = g - fun x : U ↦ u x from
        funext fun _ ↦ neg_sub _ _]; exact hu)
      (by rw [← eLpNorm_neg, neg_sub]; exact hfg)
  rw [Lp.norm_def]
  have hlt : eLpNorm (⇑(TestFunction.ambientToLp ℝ 2 (volume : Measure E) u - F)) 2 volume <
      ENNReal.ofReal r :=
    (eLpNorm_congr_ae (Lp.coeFn_sub _ _)).trans_le heLp |>.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr))
  exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt).trans_eq
    (ENNReal.toReal_ofReal hr.le)

/-- Convolution `u ⋆ v ∈ 𝓓(U + V, ℂ)` of test functions `u ∈ 𝓓(U, ℂ)` and `v ∈ 𝓓(V, ℂ)`. -/
@[expose] def testConv {U V : Opens E} (u : 𝓓(U, ℂ)) (v : 𝓓(V, ℂ)) :
    𝓓(⟨(U : Set E) + (V : Set E), V.isOpen.add_left⟩, ℂ) :=
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ a * b
          map_add' := mul_add a
          map_smul' := fun _ _ ↦ by simp [Complex.real_smul, mul_left_comm] }
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp [Complex.real_smul, mul_assoc] }
    1 fun _ _ ↦ by simp
  { toFun := u ⋆[L, (volume : Measure E)] v
    contDiff' := HasCompactSupport.contDiff_convolution_right (L := L) (𝕜 := ℝ)
      v.hasCompactSupport u.continuous.locallyIntegrable v.contDiff
    hasCompactSupport' := u.hasCompactSupport.convolution L v.hasCompactSupport
    tsupport_subset' := fun _ hz ↦ add_subset_add u.tsupport_subset v.tsupport_subset
      (closure_minimal ((support_convolution_subset L).trans
        (add_subset_add subset_closure subset_closure))
        (u.hasCompactSupport.isCompact.add v.hasCompactSupport.isCompact).isClosed hz) }

@[simp] theorem testConv_apply {U V : Opens E} (u : 𝓓(U, ℂ)) (v : 𝓓(V, ℂ)) (z : E) :
    testConv u v z = ∫ x : E, u x * v (z - x) := rfl

private lemma testConv_integrable {U V : Opens E} (u : 𝓓(U, ℂ)) (v : 𝓓(V, ℂ)) (z : E) :
    Integrable (fun x : E ↦ u x * v (z - x)) volume :=
  (u.continuous.mul (v.continuous.comp (continuous_const.sub continuous_id)))
    |>.integrable_of_hasCompactSupport u.hasCompactSupport.mul_right

theorem testConv_add_left {U V : Opens E} (u₁ u₂ : 𝓓(U, ℂ)) (v : 𝓓(V, ℂ)) :
    testConv (u₁ + u₂) v = testConv u₁ v + testConv u₂ v := by
  ext z; simpa [testConv_apply, add_mul] using
    integral_add (testConv_integrable u₁ v z) (testConv_integrable u₂ v z)

theorem testConv_add_right {U V : Opens E} (u : 𝓓(U, ℂ)) (v₁ v₂ : 𝓓(V, ℂ)) :
    testConv u (v₁ + v₂) = testConv u v₁ + testConv u v₂ := by
  ext z; simpa [testConv_apply, mul_add] using
    integral_add (testConv_integrable u v₁ z) (testConv_integrable u v₂ z)

theorem testConv_smul_left {U V : Opens E} (c : ℂ) (u : 𝓓(U, ℂ)) (v : 𝓓(V, ℂ)) :
    testConv (c • u) v = c • testConv u v := by
  ext z; simp [testConv_apply, mul_assoc, integral_const_mul]

theorem testConv_smul_right {U V : Opens E} (c : ℂ) (u : 𝓓(U, ℂ)) (v : 𝓓(V, ℂ)) :
    testConv u (c • v) = c • testConv u v := by
  ext z; simp only [testConv_apply, smul_apply, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- A bounded linear operator `H : PW(Ω) →L[ℂ] PW(Ω)` is a **Hankel operator** if there exists
a complex distribution `Λ` on `interior Ω + interior Ω` such that
`⟪pwOfTestFunc v, H (pwOfTestFunc u)⟫ = Λ (starTest v ⋆ u)` for all `u, v ∈ 𝓓(interior Ω, ℂ)`. -/
@[expose] def IsPaleyWienerHankel (Ω : Set E)
    (H : paleyWienerSubmodule Ω →L[ℂ] paleyWienerSubmodule Ω) : Prop :=
  ∃ Λ : 𝓓'(⟨interior Ω + interior Ω, isOpen_interior.add_left⟩, ℂ),
    ∀ u v : 𝓓(intOpen Ω, ℂ),
      ⟪pwOfTestFunc interior_subset v, H (pwOfTestFunc interior_subset u)⟫_ℂ =
        Λ.complexPairing (testConv (starTest v) u)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_complexPairing_congr {Ω : Set E} {U₁ U₂ : Opens E} (h : U₁ = U₂)
    (w₁ : 𝓓(intOpen Ω, ℂ) → 𝓓(intOpen Ω, ℂ) → 𝓓(U₁, ℂ))
    (w₂ : 𝓓(intOpen Ω, ℂ) → 𝓓(intOpen Ω, ℂ) → 𝓓(U₂, ℂ))
    (hw : ∀ u v x, w₁ u v x = w₂ u v x)
    (P : 𝓓(intOpen Ω, ℂ) → 𝓓(intOpen Ω, ℂ) → ℂ) :
    (∃ Λ : 𝓓'(U₁, ℂ), ∀ u v, P u v = Λ.complexPairing (w₁ u v)) ↔
      (∃ Λ : 𝓓'(U₂, ℂ), ∀ u v, P u v = Λ.complexPairing (w₂ u v)) := by
  subst h
  have hweq : w₁ = w₂ := funext fun u ↦ funext fun v ↦ TestFunction.ext (hw u v)
  subst hweq; rfl

/-- On a convex set `Ω`, `IsPaleyWienerHankel Ω H` is equivalently expressed via a distribution on
`(2 : ℝ) • interior Ω`. -/
theorem isPaleyWienerHankel_iff_two_smul {Ω : Set E} (hΩ : Convex ℝ Ω)
    (H : paleyWienerSubmodule Ω →L[ℂ] paleyWienerSubmodule Ω) :
    IsPaleyWienerHankel Ω H ↔
      ∃ Λ : 𝓓'(⟨(2 : ℝ) • interior Ω,
          (isOpen_interior.smul₀ (by norm_num : (2 : ℝ) ≠ 0))⟩, ℂ),
        ∀ u v : 𝓓(intOpen Ω, ℂ),
          ⟪pwOfTestFunc interior_subset v, H (pwOfTestFunc interior_subset u)⟫_ℂ =
            Λ.complexPairing ⟨(testConv (starTest v) u : E → ℂ),
              (testConv (starTest v) u).contDiff, (testConv (starTest v) u).hasCompactSupport,
              (testConv (starTest v) u).tsupport_subset.trans (by
                change (intOpen Ω : Set E) + (intOpen Ω : Set E) ⊆ (2 : ℝ) • interior Ω
                rw [coe_intOpen, interior_add_interior_eq_two_smul hΩ])⟩ := by
  dsimp only [IsPaleyWienerHankel]
  refine exists_complexPairing_congr
    (U₁ := ⟨interior Ω + interior Ω, isOpen_interior.add_left⟩)
    (U₂ := ⟨(2 : ℝ) • interior Ω, isOpen_interior.smul₀ (by norm_num : (2 : ℝ) ≠ 0)⟩)
    (Opens.ext (interior_add_interior_eq_two_smul hΩ)) _ _ (fun _ _ _ ↦ rfl) _

private lemma pwOfTestFunc_eq_fourierInv_toLp {Ω : Set E} {U : Opens E} (hU : (U : Set E) ⊆ Ω)
    (w : 𝓓(U, ℂ)) :
    (pwOfTestFunc hU w : Lp ℂ 2 (volume : Measure E)) =
      (𝓕⁻ (w.hasCompactSupport.toSchwartzMap w.contDiff)).toLp 2 volume := by
  refine (Lp.fourierTransformₗᵢ E ℂ).injective ?_
  rw [coe_pwOfTestFunc]; set wS := w.hasCompactSupport.toSchwartzMap w.contDiff
  change 𝓕 (𝓕⁻ (TestFunction.ambientToLp ℝ 2 (volume : Measure E) w)) = 𝓕 ((𝓕⁻ wS).toLp 2 volume)
  rw [FourierTransform.fourier_fourierInv_eq, SchwartzMap.toLp_fourier_eq,
    FourierTransform.fourier_fourierInv_eq]
  refine Lp.ext ?_
  filter_upwards [TestFunction.coeFn_ambientToLp (𝕜 := ℝ) (p := 2) (ν := (volume : Measure E)) w,
    wS.coeFn_toLp (p := 2) two_ne_zero volume] with ξ h1 h2
  rw [h1, h2, HasCompactSupport.toSchwartzMap_toFun]

private lemma complexPairing_fourier_lp_infty {U : Opens E}
    (ψ : Lp ℂ ∞ (volume : Measure E)) (w : 𝓓(U, ℂ)) :
    let Φℂ : 𝓢(E, ℂ) →L[ℂ] ℂ :=
      (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) ∞ ψ).comp
        (FourierTransform.fourierCLM ℂ 𝓢(E, ℂ))
    let Λ : 𝓓'(U, ℂ) := ContinuousLinearMap.toUniformConvergenceCLM _ ℂ _
      ((Φℂ.restrictScalars ℝ).comp
        ((TestFunction.toSchwartzMapCLM ℝ (Ω := U) (F := ℂ)).comp
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)))
    Λ.complexPairing w = ∫ t : E, 𝓕 (w : E → ℂ) t * ψ t := by
  intro Φℂ Λ
  let w_re := TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM w
  let w_im := TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM w
  have hsplit : TestFunction.toSchwartzMapCLM ℝ w =
      TestFunction.toSchwartzMapCLM ℝ (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM w_re) +
        Complex.I •
          TestFunction.toSchwartzMapCLM ℝ
            (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM w_im) := by
    ext x
    simp [TestFunction.toSchwartzMapCLM_apply, w_re, w_im, mul_comm Complex.I, Complex.re_add_im]
  have hlin : Λ w_re + Complex.I * Λ w_im = Φℂ (TestFunction.toSchwartzMapCLM ℝ w) := by
    change Φℂ (TestFunction.toSchwartzMapCLM ℝ
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM w_re)) +
      Complex.I * Φℂ (TestFunction.toSchwartzMapCLM ℝ
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM w_im)) = _
    rw [hsplit, map_add, map_smul, smul_eq_mul]
  rw [Distribution.complexPairing_apply, hlin]
  change (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) ∞ ψ)
    (𝓕 (TestFunction.toSchwartzMapCLM ℝ w)) = _
  rw [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  change 𝓕 (TestFunction.toSchwartzMapCLM ℝ w) t • (ψ : E → ℂ) t = _
  rw [SchwartzMap.fourier_coe, TestFunction.coe_toSchwartzMapCLM, smul_eq_mul]

/-- Test-function pairing formula for `paleyWienerHankel`:
`⟪pwOfTestFunc v, H_ψ (pwOfTestFunc u)⟫ = ∫ t, 𝓕 (starTest v ⋆ u) t * ψ t`. -/
theorem inner_paleyWienerHankel_pwOfTestFunc {Ω : Set E} (ψ : Lp ℂ ∞ (volume : Measure E))
    (u v : 𝓓(intOpen Ω, ℂ)) :
    ⟪pwOfTestFunc interior_subset v,
        paleyWienerHankel Ω ψ (pwOfTestFunc interior_subset u)⟫_ℂ =
      ∫ t : E, 𝓕 (testConv (starTest v) u : E → ℂ) t * ψ t := by
  rw [inner_paleyWienerHankel]
  let vS := v.hasCompactSupport.toSchwartzMap v.contDiff
  let uS := u.hasCompactSupport.toSchwartzMap u.contDiff
  have hFw (t : E) : 𝓕 (testConv (starTest v) u : E → ℂ) t =
      star ((𝓕⁻ vS : 𝓢(E, ℂ)) t) * (𝓕⁻ uS : 𝓢(E, ℂ)) (-t) := by
    have hmul : (testConv (starTest v) u : E → ℂ) =
        (starTest v : E → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (u : E → ℂ) := by
      ext z; rw [testConv_apply, convolution_def]; simp
    rw [hmul, Real.fourier_mul_convolution_eq
      ((starTest v).continuous.integrable_of_hasCompactSupport (starTest v).hasCompactSupport)
      (u.continuous.integrable_of_hasCompactSupport u.hasCompactSupport)]
    congr 1
    · rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourier_eq, RCLike.star_def,
        ← integral_conj]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [starTest_apply, Circle.smul_def, smul_eq_mul, map_mul, ← RCLike.star_def,
        HasCompactSupport.toSchwartzMap_toFun, vS]
      congr 1; rw [RCLike.star_def, Real.fourierChar_apply, Real.fourierChar_apply,
        ← Complex.exp_conj]
      congr 1; simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    · rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, Real.fourier_eq]
      exact integral_congr_ae (.of_forall fun x ↦ by
        simp [Circle.smul_def, smul_eq_mul, HasCompactSupport.toSchwartzMap_toFun, uS,
          inner_neg_right])
  refine integral_congr_ae ?_
  filter_upwards [pwOfTestFunc_eq_fourierInv_toLp interior_subset v ▸
      (𝓕⁻ vS).coeFn_toLp (p := 2) two_ne_zero volume,
    (Measure.measurePreserving_neg (volume : Measure E)).quasiMeasurePreserving.ae_eq_comp
      (pwOfTestFunc_eq_fourierInv_toLp interior_subset u ▸
        (𝓕⁻ uS).coeFn_toLp (p := 2) two_ne_zero volume)] with t htv htu
  dsimp only [Function.comp_apply] at htu; rw [htv, htu, hFw t]

/-- Every bounded-symbol Hankel operator `paleyWienerHankel Ω ψ` satisfies `IsPaleyWienerHankel`. -/
theorem isPaleyWienerHankel_paleyWienerHankel (Ω : Set E) (ψ : Lp ℂ ∞ (volume : Measure E)) :
    IsPaleyWienerHankel Ω (paleyWienerHankel Ω ψ) := by
  let U : Opens E := ⟨interior Ω + interior Ω, isOpen_interior.add_left⟩
  let Φℂ : 𝓢(E, ℂ) →L[ℂ] ℂ :=
    (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) ∞ ψ).comp
      (FourierTransform.fourierCLM ℂ 𝓢(E, ℂ))
  let Λ : 𝓓'(U, ℂ) := ContinuousLinearMap.toUniformConvergenceCLM _ ℂ _
    ((Φℂ.restrictScalars ℝ).comp
      ((TestFunction.toSchwartzMapCLM ℝ (Ω := U) (F := ℂ)).comp
        (TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)))
  refine ⟨Λ, fun u v ↦ ?_⟩
  rw [inner_paleyWienerHankel_pwOfTestFunc]
  let w : 𝓓(U, ℂ) := ⟨(testConv (starTest v) u : E → ℂ), (testConv (starTest v) u).contDiff,
    (testConv (starTest v) u).hasCompactSupport,
    (testConv (starTest v) u).tsupport_subset.trans (by simp [U])⟩
  exact (congrArg (fun f : E → ℂ ↦ ∫ t : E, 𝓕 f t * ψ t) (rfl : (w : E → ℂ) = _)).symm.trans
    (complexPairing_fourier_lp_infty ψ w).symm

end Distributional
end Lp
end MeasureTheory
