/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.PoissonHalfSpace
public import TauCeti.MeasureTheory.Function.Lp.Product

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Fourier.HessianMultiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.L2.Product

/-!
# Tangential 2D Fourier Transform on `Half3`

This module constructs the tangential 2D Fourier unitary equivalence `tangentialFourierL2`
on $L^2(\mathrm{Half3}; \mathbb{C})$, establishes its action on `tensorLp2`, `hessianMult2DL2`,
`extZeroH`, `extOddH`, and `poissonDerivOpL`, and proves the 3D-to-2D Fourier factorization
bridge `fourier_eq_sliceNormalFourier_tangentialFourierL2`.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution ENNReal FourierTransform InnerProductSpace Laplacian LineDeriv NNReal
  Real SchwartzMap Topology

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior
open PaperLib.Analysis
  (coeFn_hessianSymbol2DLp coeFn_tensorLp2 fourier_tensorLp2 hessianMult2DL2
    hessianMult2DL2_tensorLp2 hessianSymbol2D_apply hessianSymbol2DLp tensorLp2)

section TangentialFourierCore

private lemma volume_preserving_half3_ofLp :
    MeasurePreserving (@WithLp.ofLp 2 (ℝ × Euclid2)) volume (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_ofLp ℝ Euclid2

private lemma volume_preserving_half3_toLp :
    MeasurePreserving (@WithLp.toLp 2 (ℝ × Euclid2)) (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact WithLp.volume_preserving_toLp ℝ Euclid2

private lemma measurableEmbedding_half3_ofLp :
    MeasurableEmbedding (@WithLp.ofLp 2 (ℝ × Euclid2)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).toHomeomorph.measurableEmbedding

private lemma measurableEmbedding_half3_toLp :
    MeasurableEmbedding (@WithLp.toLp 2 (ℝ × Euclid2)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).symm.toHomeomorph.measurableEmbedding

private lemma restrictH_extZeroH {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp ℂ p (volume.restrict halfSpaceSet)) :
    restrictH p (extZeroH p u) = u := by
  apply Lp.ext
  filter_upwards [coeFn_restrictH (extZeroH p u),
    ae_restrict_of_ae (coeFn_extZeroH u),
    ae_restrict_mem measurableSet_halfSpaceSet] with y h1 h2 hy
  rw [h1, h2, indicator_of_mem hy]

private lemma fourierTransformₗᵢ_tensorLp2 (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure Euclid2)) :
    Lp.fourierTransformₗᵢ Half3 ℂ (tensorLp2 f₁ f₂) =
      tensorLp2 (Lp.fourierTransformₗᵢ ℝ ℂ f₁) (Lp.fourierTransformₗᵢ Euclid2 ℂ f₂) :=
  fourier_tensorLp2 f₁ f₂

/-- Isometric identification of $L^2(\mathrm{Half3}; \mathbb{C})$ with
$L^2(\mathbb{R} \times \mathbb{R}^2; \mathbb{C})$. -/
def half3ProdL2 :
    Lp ℂ 2 (volume : Measure Half3) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure Euclid2)) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      (Lp.compMeasurePreservingₗᵢ ℂ _ volume_preserving_half3_toLp).toLinearMap
      (Lp.compMeasurePreservingₗᵢ ℂ _ volume_preserving_half3_ofLp).toLinearMap
      (by
        ext1 f
        apply Lp.ext
        have h1 := Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (@WithLp.ofLp 2 (ℝ × Euclid2)) volume_preserving_half3_ofLp f)
          volume_preserving_half3_toLp
        have h2 := volume_preserving_half3_toLp.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f volume_preserving_half3_ofLp)
        exact h1.trans h2)
      (by
        ext1 f
        apply Lp.ext
        have h1 := Lp.coeFn_compMeasurePreserving
          (Lp.compMeasurePreserving (@WithLp.toLp 2 (ℝ × Euclid2)) volume_preserving_half3_toLp f)
          volume_preserving_half3_ofLp
        have h2 := volume_preserving_half3_ofLp.quasiMeasurePreserving.ae_eq_comp
          (Lp.coeFn_compMeasurePreserving f volume_preserving_half3_toLp)
        exact h1.trans h2)
    norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ _ volume_preserving_half3_toLp).norm_map }

theorem coeFn_half3ProdL2 (f : Lp ℂ 2 (volume : Measure Half3)) :
    (half3ProdL2 f : ℝ × Euclid2 → ℂ) =ᵐ[volume.prod volume]
      fun z ↦ (f : Half3 → ℂ) (WithLp.toLp 2 z) :=
  Lp.coeFn_compMeasurePreserving f volume_preserving_half3_toLp

theorem coeFn_half3ProdL2_symm
    (f : Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure Euclid2))) :
    (half3ProdL2.symm f : Half3 → ℂ) =ᵐ[volume] fun y ↦ (f : ℝ × Euclid2 → ℂ) (WithLp.ofLp y) :=
  Lp.coeFn_compMeasurePreserving f volume_preserving_half3_ofLp

@[simp]
theorem half3ProdL2_tensorLp2 (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure Euclid2)) :
    half3ProdL2 (tensorLp2 f₁ f₂) = Lp.prodMul f₁ f₂ := by
  apply Lp.ext
  filter_upwards [coeFn_half3ProdL2 (tensorLp2 f₁ f₂),
    volume_preserving_half3_toLp.quasiMeasurePreserving.ae_eq_comp (coeFn_tensorLp2 f₁ f₂),
    Lp.coeFn_prodMul f₁ f₂] with z h1 h2 h3
  rw [h1, h3]
  simpa only [Function.comp_apply, WithLp.fst, WithLp.snd, WithLp.ofLp_toLp] using h2

private noncomputable def basisR :
    HilbertBasis (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose ℂ
      (Lp ℂ 2 (volume : Measure ℝ)) :=
  (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure ℝ))).choose_spec.choose

private noncomputable def basisE2 :
    HilbertBasis (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure Euclid2))).choose ℂ
      (Lp ℂ 2 (volume : Measure Euclid2)) :=
  (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure Euclid2))).choose_spec.choose

private noncomputable def basisE2Fourier :
    HilbertBasis (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure Euclid2))).choose ℂ
      (Lp ℂ 2 (volume : Measure Euclid2)) :=
  HilbertBasis.ofRepr ((Lp.fourierTransformₗᵢ Euclid2 ℂ).symm.trans basisE2.repr)

private lemma basisE2Fourier_apply
    (j : (exists_hilbertBasis ℂ (Lp ℂ 2 (volume : Measure Euclid2))).choose) :
    basisE2Fourier j = Lp.fourierTransformₗᵢ Euclid2 ℂ (basisE2 j) := by
  refine ext_inner_right ℂ fun u ↦ ?_
  rw [← basisE2Fourier.repr_apply_apply]
  change basisE2.repr ((Lp.fourierTransformₗᵢ Euclid2 ℂ).symm u) j = _
  rw [basisE2.repr_apply_apply, ← (Lp.fourierTransformₗᵢ Euclid2 ℂ).inner_map_map,
    (Lp.fourierTransformₗᵢ Euclid2 ℂ).apply_symm_apply]

private lemma trans_repr_symm_prodMul {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (b₂ b₂' : HilbertBasis ι₂ ℂ (Lp ℂ 2 (volume : Measure Euclid2)))
    (f₁ : Lp ℂ 2 (volume : Measure ℝ)) (f₂ g₂ : Lp ℂ 2 (volume : Measure Euclid2))
    (h : ∀ j, ⟪b₂' j, g₂⟫_ℂ = ⟪b₂ j, f₂⟫_ℂ) :
    ((b₁.prod b₂).repr.trans (b₁.prod b₂').repr.symm) (Lp.prodMul f₁ f₂) =
      Lp.prodMul f₁ g₂ := by
  apply (b₁.prod b₂').repr.injective
  ext p
  rcases p with ⟨i, j⟩
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
    HilbertBasis.repr_apply_apply, HilbertBasis.prod_apply, Lp.inner_prodMul, h j]

private noncomputable def prodTangentialFourierL2 :
    Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure Euclid2)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure ℝ).prod (volume : Measure Euclid2)) :=
  (HilbertBasis.prod basisR basisE2).repr.trans
    (HilbertBasis.prod basisR basisE2Fourier).repr.symm

private lemma prodTangentialFourierL2_prodMul (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure Euclid2)) :
    prodTangentialFourierL2 (Lp.prodMul f₁ f₂) =
      Lp.prodMul f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ f₂) :=
  trans_repr_symm_prodMul basisR basisE2 basisE2Fourier f₁ f₂
    (Lp.fourierTransformₗᵢ Euclid2 ℂ f₂) fun j ↦ by
      rw [basisE2Fourier_apply, (Lp.fourierTransformₗᵢ Euclid2 ℂ).inner_map_map]

/-- The unitary tangential 2D Fourier transform on $L^2(\mathrm{Half3}; \mathbb{C})$ acting in the
tangential $\mathbb{R}^2$ variable and preserving the normal $\mathbb{R}$ variable. -/
def tangentialFourierL2 :
    Lp ℂ 2 (volume : Measure Half3) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure Half3) :=
  half3ProdL2.trans (prodTangentialFourierL2.trans half3ProdL2.symm)

/-- On an elementary tensor $f_1 \otimes f_2$, `tangentialFourierL2` applies the 2D Fourier
transform to the tangential factor $f_2$. -/
@[simp]
theorem tangentialFourierL2_tensorLp2 (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure Euclid2)) :
    tangentialFourierL2 (tensorLp2 f₁ f₂) =
      tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ f₂) := by
  apply half3ProdL2.injective
  simp only [tangentialFourierL2, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, half3ProdL2_tensorLp2, prodTangentialFourierL2_prodMul]

theorem tangentialFourierL2_symm_tensorLp2 (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure Euclid2)) :
    tangentialFourierL2.symm (tensorLp2 f₁ f₂) =
      tensorLp2 f₁ ((Lp.fourierTransformₗᵢ Euclid2 ℂ).symm f₂) := by
  apply tangentialFourierL2.injective
  rw [LinearIsometryEquiv.apply_symm_apply, tangentialFourierL2_tensorLp2,
    LinearIsometryEquiv.apply_symm_apply]

/-- An $L^2(\mathrm{Half3}; \mathbb{C})$ function orthogonal to every elementary tensor
`tensorLp2 f₁ f₂` vanishes. -/
theorem eq_zero_of_forall_inner_tensorLp2 {h : Lp ℂ 2 (volume : Measure Half3)}
    (hz : ∀ (f₁ : Lp ℂ 2 (volume : Measure ℝ)) (f₂ : Lp ℂ 2 (volume : Measure Euclid2)),
      ⟪tensorLp2 f₁ f₂, h⟫_ℂ = 0) : h = 0 := by
  apply half3ProdL2.injective
  rw [map_zero]
  have hz' : ∀ (f₁ : Lp ℂ 2 (volume : Measure ℝ)) (f₂ : Lp ℂ 2 (volume : Measure Euclid2)),
      ⟪Lp.prodMul f₁ f₂, half3ProdL2 h⟫_ℂ = 0 := fun f₁ f₂ ↦ by
    rw [← half3ProdL2_tensorLp2, half3ProdL2.inner_map_map, hz f₁ f₂]
  have hae := Lp.ae_eq_zero_of_forall_setIntegral_eq_zero (half3ProdL2 h)
    (by norm_num)
    (fun s _ hs' ↦ integrableOn_Lp_of_measure_ne_top (half3ProdL2 h) one_le_two hs'.ne)
    (fun s hs hs' ↦ setIntegral_eq_zero_of_forall_inner hz' s hs hs')
  exact Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 _).symm)

theorem inner_tensorLp2 (f₁ : Lp ℂ 2 (volume : Measure ℝ))
    (f₂ : Lp ℂ 2 (volume : Measure Euclid2)) (h : Lp ℂ 2 (volume : Measure Half3)) :
    ⟪tensorLp2 f₁ f₂, h⟫_ℂ =
      ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd) * (h : Half3 → ℂ) y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_tensorLp2 f₁ f₂] with y hy
  simp only [RCLike.inner_apply', RCLike.star_def, hy]

private lemma eq_of_forall_inner_tangentialFourier_tensorLp2
    {u v : Lp ℂ 2 (volume : Measure Half3)}
    (h : ∀ (f₁ : Lp ℂ 2 (volume : Measure ℝ)) (g₂ : Lp ℂ 2 (volume : Measure Euclid2)),
      ⟪tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ g₂), u⟫_ℂ =
        ⟪tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ g₂), v⟫_ℂ) :
    u = v := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_inner_tensorLp2 fun f₁ f₂ ↦ ?_
  rw [inner_sub_right, sub_eq_zero]
  have hf₂ : f₂ = Lp.fourierTransformₗᵢ Euclid2 ℂ ((Lp.fourierTransformₗᵢ Euclid2 ℂ).symm f₂) := by
    simp
  rw [hf₂]
  exact h f₁ ((Lp.fourierTransformₗᵢ Euclid2 ℂ).symm f₂)

/-- For an $L^1 \cap L^2$ function on `Half3`, `tangentialFourierL2` is given a.e. by the
slicewise 2D Fourier transform in the tangential variable. -/
theorem tangentialFourierL2_ae_eq_sliceFourier {f : Half3 → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    (tangentialFourierL2 (hf2.toLp f) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ 𝓕 (fun y' : Euclid2 ↦ f (WithLp.toLp 2 (y.fst, y'))) y.snd := by
  let g : Half3 → ℂ := fun y ↦ 𝓕 (fun y' : Euclid2 ↦ f (WithLp.toLp 2 (y.fst, y'))) y.snd
  have hf_prod : Integrable (fun z : ℝ × Euclid2 ↦ f (WithLp.toLp 2 z)) (volume.prod volume) :=
    volume_preserving_half3_toLp.integrable_comp_emb measurableEmbedding_half3_toLp |>.2 hf1
  have hf2_prod : MemLp (fun z : ℝ × Euclid2 ↦ f (WithLp.toLp 2 z)) 2 (volume.prod volume) :=
    hf2.comp_measurePreserving volume_preserving_half3_toLp
  have hslice_int : ∀ᵐ t ∂(volume : Measure ℝ),
      Integrable (fun y' : Euclid2 ↦ f (WithLp.toLp 2 (t, y'))) volume :=
    hf_prod.prod_right_ae
  have hslice_L2 : ∀ᵐ t ∂(volume : Measure ℝ),
      MemLp (fun y' : Euclid2 ↦ f (WithLp.toLp 2 (t, y'))) 2 volume := by
    have hsq : Integrable (fun z : ℝ × Euclid2 ↦ ‖f (WithLp.toLp 2 z)‖ ^ 2)
        (volume.prod volume) :=
      (memLp_two_iff_integrable_sq_norm hf2_prod.aestronglyMeasurable).1 hf2_prod
    filter_upwards [hsq.prod_right_ae, hslice_int] with t htsq htint
    exact (memLp_two_iff_integrable_sq_norm htint.aestronglyMeasurable).2 htsq
  have hg_meas_prod : AEStronglyMeasurable
      (fun z : ℝ × Euclid2 ↦ 𝓕 (fun y' : Euclid2 ↦ f (WithLp.toLp 2 (z.1, y'))) z.2)
      (volume.prod volume) := by
    let F_int : (ℝ × Euclid2) × Euclid2 → ℂ := fun p ↦
      Real.fourierChar (-(⟪p.2, p.1.2⟫_ℝ : ℝ)) • f (WithLp.toLp 2 (p.1.1, p.2))
    have hF_meas : AEStronglyMeasurable F_int ((volume.prod volume).prod volume) := by
      have hc : Continuous (fun p : (ℝ × Euclid2) × Euclid2 ↦
          (Real.fourierChar (-(⟪p.2, p.1.2⟫_ℝ : ℝ)) : ℂ)) :=
        (continuous_subtypeVal.comp Real.continuous_fourierChar).comp
          (continuous_inner.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).neg
      have hmap : MeasurePreserving
          (fun p : (ℝ × Euclid2) × Euclid2 ↦ ((p.1.1, p.2), p.1.2))
          ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) := by
        have h1 : MeasurePreserving (fun p : (ℝ × Euclid2) × Euclid2 ↦ (p.1.1, (p.1.2, p.2)))
            ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) :=
          measurePreserving_prodAssoc volume volume volume
        have h2 : MeasurePreserving (fun q : ℝ × (Euclid2 × Euclid2) ↦ (q.1, (q.2.2, q.2.1)))
            (volume.prod (volume.prod volume)) (volume.prod (volume.prod volume)) :=
          (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
        have h3 : MeasurePreserving (fun q : ℝ × (Euclid2 × Euclid2) ↦ ((q.1, q.2.1), q.2.2))
            (volume.prod (volume.prod volume)) ((volume.prod volume).prod volume) :=
          (measurePreserving_prodAssoc volume volume volume).symm
        exact h3.comp (h2.comp h1)
      have hf_pull : AEStronglyMeasurable
          (fun p : (ℝ × Euclid2) × Euclid2 ↦ f (WithLp.toLp 2 (p.1.1, p.2)))
          ((volume.prod volume).prod volume) :=
        (hf_prod.aestronglyMeasurable.comp_fst).comp_measurePreserving hmap
      have heq : F_int = fun p ↦
          (Real.fourierChar (-(⟪p.2, p.1.2⟫_ℝ : ℝ)) : ℂ) * f (WithLp.toLp 2 (p.1.1, p.2)) := by
        ext p; simp [F_int, Circle.smul_def]
      rw [heq]
      exact hc.aestronglyMeasurable.mul hf_pull
    simpa only [Real.fourier_eq] using hF_meas.integral_prod_right'
  have hg_meas : AEStronglyMeasurable g volume :=
    hg_meas_prod.comp_measurePreserving volume_preserving_half3_ofLp
  have hg_toLp : ∀ (t : ℝ) (ξ' : Euclid2),
      g (WithLp.toLp 2 (t, ξ')) = 𝓕 (fun y' : Euclid2 ↦ f (WithLp.toLp 2 (t, y'))) ξ' :=
    fun t ξ' ↦ by simp only [g, WithLp.fst, WithLp.snd]
  have hslice_norm : ∀ᵐ t ∂(volume : Measure ℝ),
      ∫⁻ ξ' : Euclid2, ‖g (WithLp.toLp 2 (t, ξ'))‖ₑ ^ (2 : ℝ) =
        ∫⁻ y' : Euclid2, ‖f (WithLp.toLp 2 (t, y'))‖ₑ ^ (2 : ℝ) := by
    filter_upwards [hslice_int, hslice_L2] with t ht1 ht2
    have hft := ht1.coeFn_fourier_toLp ht2
    have heq : eLpNorm (𝓕 (fun y' : Euclid2 ↦ f (WithLp.toLp 2 (t, y')))) 2 volume =
        eLpNorm (fun y' ↦ f (WithLp.toLp 2 (t, y'))) 2 volume :=
      ht1.eLpNorm_fourier_two_eq ht2
    have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _ |>.congr hft)
    have h2 := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      ENNReal.ofNat_ne_top ht2.aestronglyMeasurable
    rw [h1, h2] at heq
    have hpow := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) heq
    simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
    simpa only [hg_toLp] using hpow
  have hg2 : MemLp g 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hg_meas]
    have hlint : ∫⁻ y : Half3, ‖g y‖ₑ ^ (2 : ℝ) = ∫⁻ y : Half3, ‖f y‖ₑ ^ (2 : ℝ) := by
      have hL := volume_preserving_half3_ofLp.lintegral_comp_emb measurableEmbedding_half3_ofLp
        (fun z : ℝ × Euclid2 ↦ ‖g (WithLp.toLp 2 z)‖ₑ ^ (2 : ℝ))
      have hR := volume_preserving_half3_ofLp.lintegral_comp_emb measurableEmbedding_half3_ofLp
        (fun z : ℝ × Euclid2 ↦ ‖f (WithLp.toLp 2 z)‖ₑ ^ (2 : ℝ))
      change ∫⁻ y : Half3, (fun z : ℝ × Euclid2 ↦ ‖g (WithLp.toLp 2 z)‖ₑ ^ (2 : ℝ))
        (WithLp.ofLp y) = ∫⁻ y : Half3, (fun z : ℝ × Euclid2 ↦ ‖f (WithLp.toLp 2 z)‖ₑ ^ (2 : ℝ))
        (WithLp.ofLp y)
      rw [hL, hR]
      have hg_m : AEMeasurable (fun z : ℝ × Euclid2 ↦ ‖g (WithLp.toLp 2 z)‖ₑ ^ (2 : ℝ))
          (volume.prod volume) :=
        ((hg_meas_prod.congr (Filter.Eventually.of_forall fun z ↦
          (hg_toLp z.1 z.2).symm)).eNorm.pow_const _)
      rw [lintegral_prod _ hg_m,
        lintegral_prod _ (hf2_prod.aestronglyMeasurable.eNorm.pow_const _)]
      exact lintegral_congr_ae hslice_norm
    rw [ENNReal.toReal_ofNat, hlint]
    have hf_lt := hf2.eLpNorm_lt_top
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
      hf2.aestronglyMeasurable, ENNReal.toReal_ofNat] at hf_lt
  have hEq : tangentialFourierL2 (hf2.toLp f) = hg2.toLp g := by
    refine eq_of_forall_inner_tangentialFourier_tensorLp2 fun f₁ g₂ ↦ ?_
    rw [← tangentialFourierL2_tensorLp2, tangentialFourierL2.inner_map_map,
      tangentialFourierL2_tensorLp2, inner_tensorLp2, inner_tensorLp2]
    have hL : ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst * (g₂ : Euclid2 → ℂ) y.snd) *
        (hf2.toLp f : Half3 → ℂ) y =
        ∫ t : ℝ, star ((f₁ : ℝ → ℂ) t) *
          ∫ y' : Euclid2, star ((g₂ : Euclid2 → ℂ) y') * f (WithLp.toLp 2 (t, y')) := by
      have hcongr : ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst * (g₂ : Euclid2 → ℂ) y.snd) *
          (hf2.toLp f : Half3 → ℂ) y =
          ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst * (g₂ : Euclid2 → ℂ) y.snd) * f y := by
        refine integral_congr_ae ?_
        filter_upwards [hf2.coeFn_toLp] with y hy; rw [hy]
      rw [hcongr]
      have hint_h : Integrable (fun y : Half3 ↦
          star ((f₁ : ℝ → ℂ) y.fst * (g₂ : Euclid2 → ℂ) y.snd) * f y) volume := by
        have h1 : MemLp (fun y : Half3 ↦ star ((f₁ : ℝ → ℂ) y.fst * (g₂ : Euclid2 → ℂ) y.snd))
            2 volume := by
          have h := (Lp.memLp (tensorLp2 f₁ g₂)).ae_eq (coeFn_tensorLp2 f₁ g₂)
          exact Complex.conjCLE.toContinuousLinearMap.comp_memLp' h
        exact h1.integrable_mul hf2
      have hint_p : Integrable (fun z : ℝ × Euclid2 ↦
          star ((f₁ : ℝ → ℂ) z.1 * (g₂ : Euclid2 → ℂ) z.2) * f (WithLp.toLp 2 z))
          (volume.prod volume) :=
        volume_preserving_half3_toLp.integrable_comp_emb measurableEmbedding_half3_toLp |>.2 hint_h
      have hcomp := volume_preserving_half3_ofLp.integral_comp measurableEmbedding_half3_ofLp
        (fun z : ℝ × Euclid2 ↦
          star ((f₁ : ℝ → ℂ) z.1 * (g₂ : Euclid2 → ℂ) z.2) * f (WithLp.toLp 2 z))
      change ∫ y : Half3, (fun z : ℝ × Euclid2 ↦
        star ((f₁ : ℝ → ℂ) z.1 * (g₂ : Euclid2 → ℂ) z.2) * f (WithLp.toLp 2 z))
        (WithLp.ofLp y) = _
      rw [hcomp, integral_prod _ hint_p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp_rw [star_mul', mul_assoc, integral_const_mul]
    have hR : ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst *
          ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Lp ℂ 2 volume) : Euclid2 → ℂ) y.snd) *
        (hg2.toLp g : Half3 → ℂ) y =
        ∫ t : ℝ, star ((f₁ : ℝ → ℂ) t) *
          ∫ ξ' : Euclid2, star ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Euclid2 → ℂ) ξ') *
            g (WithLp.toLp 2 (t, ξ')) := by
      have hcongr : ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst *
            ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Lp ℂ 2 volume) : Euclid2 → ℂ) y.snd) *
          (hg2.toLp g : Half3 → ℂ) y =
          ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst *
            ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Lp ℂ 2 volume) : Euclid2 → ℂ) y.snd) * g y := by
        refine integral_congr_ae ?_
        filter_upwards [hg2.coeFn_toLp] with y hy; rw [hy]
      rw [hcongr]
      have hint_h : Integrable (fun y : Half3 ↦
          star ((f₁ : ℝ → ℂ) y.fst *
            ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Lp ℂ 2 volume) : Euclid2 → ℂ) y.snd) *
          g y) volume := by
        have h1 : MemLp (fun y : Half3 ↦ star ((f₁ : ℝ → ℂ) y.fst *
            ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Lp ℂ 2 volume) : Euclid2 → ℂ) y.snd))
            2 volume := by
          have h := (Lp.memLp (tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ g₂))).ae_eq
            (coeFn_tensorLp2 f₁ _)
          exact Complex.conjCLE.toContinuousLinearMap.comp_memLp' h
        exact h1.integrable_mul hg2
      have hint_p : Integrable (fun z : ℝ × Euclid2 ↦
          star ((f₁ : ℝ → ℂ) z.1 *
            ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Lp ℂ 2 volume) : Euclid2 → ℂ) z.2) *
          g (WithLp.toLp 2 z)) (volume.prod volume) :=
        volume_preserving_half3_toLp.integrable_comp_emb measurableEmbedding_half3_toLp |>.2 hint_h
      have hcomp := volume_preserving_half3_ofLp.integral_comp measurableEmbedding_half3_ofLp
        (fun z : ℝ × Euclid2 ↦
          star ((f₁ : ℝ → ℂ) z.1 *
            ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Lp ℂ 2 volume) : Euclid2 → ℂ) z.2) *
          g (WithLp.toLp 2 z))
      change ∫ y : Half3, (fun z : ℝ × Euclid2 ↦
        star ((f₁ : ℝ → ℂ) z.1 *
          ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Lp ℂ 2 volume) : Euclid2 → ℂ) z.2) *
        g (WithLp.toLp 2 z)) (WithLp.ofLp y) = _
      rw [hcomp, integral_prod _ hint_p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp_rw [star_mul', mul_assoc, integral_const_mul]
    rw [hL, hR]
    refine integral_congr_ae ?_
    filter_upwards [hslice_int, hslice_L2] with t ht1 ht2
    congr 1
    have hft := ht1.coeFn_fourier_toLp ht2
    have hplan := (Lp.fourierTransformₗᵢ Euclid2 ℂ).inner_map_map g₂ (ht2.toLp _)
    rw [L2.inner_def, L2.inner_def] at hplan
    have hplan_L : ∫ ξ' : Euclid2,
        inner ℂ ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Euclid2 → ℂ) ξ')
          ((Lp.fourierTransformₗᵢ Euclid2 ℂ (ht2.toLp _) : Euclid2 → ℂ) ξ') =
        ∫ ξ' : Euclid2, star ((Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ : Euclid2 → ℂ) ξ') *
          g (WithLp.toLp 2 (t, ξ')) := by
      refine integral_congr_ae ?_
      filter_upwards [hft] with ξ' hξ'
      simp only [RCLike.inner_apply', RCLike.star_def, hg_toLp]
      rw [show (Lp.fourierTransformₗᵢ Euclid2 ℂ (ht2.toLp _) : Euclid2 → ℂ) ξ' =
        (𝓕 (ht2.toLp _) : Lp ℂ 2 (volume : Measure Euclid2)) ξ' from rfl, hξ']
    have hplan_R : ∫ y' : Euclid2,
        inner ℂ ((g₂ : Euclid2 → ℂ) y') ((ht2.toLp _ : Euclid2 → ℂ) y') =
        ∫ y' : Euclid2, star ((g₂ : Euclid2 → ℂ) y') * f (WithLp.toLp 2 (t, y')) := by
      refine integral_congr_ae ?_
      filter_upwards [ht2.coeFn_toLp] with y' hy'
      simp only [RCLike.inner_apply', RCLike.star_def, hy']
    rw [← hplan_L, ← hplan_R, hplan]
  rw [hEq]
  exact hg2.coeFn_toLp

/-- Multiplication by an indicator in the normal coordinate $y_0$ commutes with
`tangentialFourierL2`. -/
theorem tangentialFourierL2_indicator_fst {S : Set ℝ} (hS : MeasurableSet S)
    (f : Lp ℂ 2 (volume : Measure Half3)) :
    (tangentialFourierL2 ((Lp.memLp f).indicator (s := {y : Half3 | y.fst ∈ S})
        (show MeasurableSet {y : Half3 | y.fst ∈ S} from
          hS.preimage (measurable_fst.comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).continuous.measurable)
          ).nullMeasurableSet
        |>.toLp _) : Half3 → ℂ) =ᵐ[volume]
      Set.indicator {y : Half3 | y.fst ∈ S} (tangentialFourierL2 f : Half3 → ℂ) := by
  let S3 : Set Half3 := {y : Half3 | y.fst ∈ S}
  have hS3 : MeasurableSet S3 :=
    hS.preimage (measurable_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).continuous.measurable)
  have h1 : MemLp (S3.indicator (f : Half3 → ℂ)) 2 volume :=
    (Lp.memLp f).indicator hS3.nullMeasurableSet
  have h2 : MemLp (S3.indicator (tangentialFourierL2 f : Half3 → ℂ)) 2 volume :=
    (Lp.memLp (tangentialFourierL2 f)).indicator hS3.nullMeasurableSet
  have heq : tangentialFourierL2 (h1.toLp (S3.indicator (f : Half3 → ℂ))) =
      h2.toLp (S3.indicator (tangentialFourierL2 f : Half3 → ℂ)) := by
    refine eq_of_forall_inner_tangentialFourier_tensorLp2 fun f₁ g₂ ↦ ?_
    let f₁S : Lp ℂ 2 (volume : Measure ℝ) :=
      ((Lp.memLp f₁).indicator hS.nullMeasurableSet).toLp (S.indicator (f₁ : ℝ → ℂ))
    have hL : ⟪tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ g₂),
        tangentialFourierL2 (h1.toLp (S3.indicator (f : Half3 → ℂ)))⟫_ℂ =
        ⟪tensorLp2 f₁S g₂, f⟫_ℂ := by
      rw [← tangentialFourierL2_tensorLp2, tangentialFourierL2.inner_map_map,
        inner_tensorLp2, inner_tensorLp2]
      refine integral_congr_ae ?_
      have hqmp : QuasiMeasurePreserving (fun y : Half3 ↦ y.fst) volume volume :=
        Measure.quasiMeasurePreserving_fst.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
      filter_upwards [h1.coeFn_toLp,
        hqmp.ae_eq_comp (((Lp.memLp f₁).indicator hS.nullMeasurableSet).coeFn_toLp)] with y hy1 hy2
      rw [hy1]
      simp only [Function.comp_apply] at hy2
      rw [hy2]
      by_cases hy : y.fst ∈ S
      · simp [S3, hy]
      · simp [S3, hy]
    have hR : ⟪tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ g₂),
        h2.toLp (S3.indicator (tangentialFourierL2 f : Half3 → ℂ))⟫_ℂ =
        ⟪tensorLp2 f₁S g₂, f⟫_ℂ := by
      rw [← tangentialFourierL2.inner_map_map (tensorLp2 f₁S g₂) f,
        tangentialFourierL2_tensorLp2, inner_tensorLp2, inner_tensorLp2]
      refine integral_congr_ae ?_
      have hqmp : QuasiMeasurePreserving (fun y : Half3 ↦ y.fst) volume volume :=
        Measure.quasiMeasurePreserving_fst.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
      filter_upwards [h2.coeFn_toLp,
        hqmp.ae_eq_comp (((Lp.memLp f₁).indicator hS.nullMeasurableSet).coeFn_toLp)] with y hy1 hy2
      rw [hy1]
      simp only [Function.comp_apply] at hy2
      rw [hy2]
      by_cases hy : y.fst ∈ S
      · simp [S3, hy]
      · simp [S3, hy]
    rw [hL, hR]
  filter_upwards [Lp.ext_iff.1 heq, h2.coeFn_toLp] with y hy1 hy2
  rw [hy1, hy2]

/-- Reflection in the normal coordinate $y_0 \mapsto -y_0$ commutes with `tangentialFourierL2`. -/
theorem tangentialFourierL2_reflect_fst (f : Lp ℂ 2 (volume : Measure Half3)) :
    (tangentialFourierL2
      (Lp.compMeasurePreserving (normalReflection Euclid2 0)
        (measurePreserving_normalReflection (E := Euclid2) 0) f) : Half3 → ℂ)
      =ᵐ[volume] fun y ↦ (tangentialFourierL2 f : Half3 → ℂ) (normalReflection Euclid2 0 y) := by
  let ρ := normalReflection Euclid2 0
  have hρ : MeasurePreserving ρ volume volume :=
    measurePreserving_normalReflection (E := Euclid2) 0
  have heq : tangentialFourierL2 (Lp.compMeasurePreserving ρ hρ f) =
      Lp.compMeasurePreserving ρ hρ (tangentialFourierL2 f) := by
    refine eq_of_forall_inner_tangentialFourier_tensorLp2 fun f₁ g₂ ↦ ?_
    let f₁R : Lp ℂ 2 (volume : Measure ℝ) :=
      Lp.compMeasurePreserving (fun t : ℝ ↦ -t) (Measure.measurePreserving_neg volume) f₁
    have hten : ∀ u₂ : Lp ℂ 2 (volume : Measure Euclid2),
        Lp.compMeasurePreserving ρ hρ (tensorLp2 f₁ u₂) = tensorLp2 f₁R u₂ := fun u₂ ↦ by
      apply Lp.ext
      have hqmp : QuasiMeasurePreserving (fun y : Half3 ↦ y.fst) volume volume :=
        Measure.quasiMeasurePreserving_fst.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
      filter_upwards [Lp.coeFn_compMeasurePreserving (tensorLp2 f₁ u₂) hρ,
        hρ.quasiMeasurePreserving.ae_eq_comp (coeFn_tensorLp2 f₁ u₂),
        coeFn_tensorLp2 f₁R u₂,
        hqmp.ae_eq_comp (Lp.coeFn_compMeasurePreserving f₁
          (Measure.measurePreserving_neg volume))] with y h1 h2 h3 h4
      rw [h1, h3]
      simp only [Function.comp_apply] at h2 h4 ⊢
      rw [h2, h4]
      have hρy : ρ y = WithLp.toLp 2 (-y.fst, y.snd) := by simp [ρ]
      rw [hρy]
      simp only [WithLp.fst, WithLp.snd]
    have hinv : ∀ u : Lp ℂ 2 (volume : Measure Half3),
        Lp.compMeasurePreserving ρ hρ (Lp.compMeasurePreserving ρ hρ u) = u := by
      intro u
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving ρ hρ u) hρ,
        hρ.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u hρ)] with y h1 h2
      rw [h1]
      simp only [Function.comp_apply] at h2 ⊢
      rw [h2]
      simp only [ρ, normalReflection_normalReflection]
    have hL : ⟪tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ g₂),
        tangentialFourierL2 (Lp.compMeasurePreserving ρ hρ f)⟫_ℂ =
        ⟪tensorLp2 f₁R g₂, f⟫_ℂ := by
      rw [← tangentialFourierL2_tensorLp2, tangentialFourierL2.inner_map_map]
      rw [← (Lp.compMeasurePreservingₗᵢ ℂ _ hρ).inner_map_map]
      change ⟪Lp.compMeasurePreserving ρ hρ (tensorLp2 f₁ g₂),
        Lp.compMeasurePreserving ρ hρ (Lp.compMeasurePreserving ρ hρ f)⟫_ℂ = _
      rw [hten g₂, hinv]
    have hR : ⟪tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ g₂),
        Lp.compMeasurePreserving ρ hρ (tangentialFourierL2 f)⟫_ℂ =
        ⟪tensorLp2 f₁R g₂, f⟫_ℂ := by
      rw [← (Lp.compMeasurePreservingₗᵢ ℂ _ hρ).inner_map_map]
      change ⟪Lp.compMeasurePreserving ρ hρ (tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ g₂)),
        Lp.compMeasurePreserving ρ hρ (Lp.compMeasurePreserving ρ hρ (tangentialFourierL2 f))⟫_ℂ = _
      rw [hten _, hinv, ← tangentialFourierL2_tensorLp2, tangentialFourierL2.inner_map_map]
    rw [hL, hR]
  rw [heq]
  exact Lp.coeFn_compMeasurePreserving (tangentialFourierL2 f) hρ

/-- Restricting to $H$ and extending by zero multiplies `tangentialFourierL2` by
$\mathbf{1}_{y_0 > 0}$. -/
theorem tangentialFourierL2_extZeroH_restrictH (f : Lp ℂ 2 (volume : Measure Half3)) :
    (tangentialFourierL2 (extZeroH 2 (restrictH 2 f)) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then (tangentialFourierL2 f : Half3 → ℂ) y else 0 := by
  have hS : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have hS3 : MeasurableSet {y : Half3 | y.fst ∈ Ioi (0 : ℝ)} :=
    hS.preimage (measurable_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).continuous.measurable)
  have hind : extZeroH 2 (restrictH 2 f) =
      ((Lp.memLp f).indicator hS3.nullMeasurableSet).toLp
        ({y : Half3 | y.fst ∈ Ioi (0 : ℝ)}.indicator (f : Half3 → ℂ)) := by
    apply Lp.ext
    filter_upwards [coeFn_extZeroH (restrictH 2 f),
      (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1 (coeFn_restrictH f),
      ((Lp.memLp f).indicator hS3.nullMeasurableSet).coeFn_toLp] with y h1 h2 h3
    rw [h1, h2, h3]
    by_cases hy : 0 < y.fst <;> simp [mem_halfSpaceSet, hy]
  rw [hind]
  filter_upwards [tangentialFourierL2_indicator_fst hS f] with y hy
  rw [hy]
  by_cases h0 : 0 < y.fst <;> simp [h0]

/-- The tangential Fourier transform of `extZeroH 2 u` vanishes a.e. on $\{y_0 \le 0\}$. -/
theorem tangentialFourierL2_extZeroH_of_nonpos (u : Lp ℂ 2 (volume.restrict halfSpaceSet)) :
    ∀ᵐ y ∂(volume : Measure Half3), ¬0 < y.fst →
      (tangentialFourierL2 (extZeroH 2 u) : Half3 → ℂ) y = 0 := by
  have heq : extZeroH 2 (restrictH 2 (extZeroH 2 u)) = extZeroH 2 u := by
    rw [restrictH_extZeroH]
  filter_upwards [tangentialFourierL2_extZeroH_restrictH (extZeroH 2 u),
    Lp.ext_iff.1 (congrArg tangentialFourierL2 heq)] with y h1 h2 hy
  rw [← h2, h1, ite_eq_right_iff.2 fun h ↦ absurd h hy]

/-- The tangential Fourier transform of the odd reflection `extOddH 2 u` is the odd reflection of
`tangentialFourierL2 (extZeroH 2 u)`. -/
theorem tangentialFourierL2_extOddH (u : Lp ℂ 2 (volume.restrict halfSpaceSet)) :
    (tangentialFourierL2 (extOddH 2 u) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ (tangentialFourierL2 (extZeroH 2 u) : Half3 → ℂ) y -
        (tangentialFourierL2 (extZeroH 2 u) : Half3 → ℂ) (normalReflection Euclid2 0 y) := by
  let ρ := normalReflection Euclid2 0
  have hρ : MeasurePreserving ρ volume volume :=
    measurePreserving_normalReflection (E := Euclid2) 0
  have heq : extOddH 2 u =
      extZeroH 2 u - Lp.compMeasurePreserving ρ hρ (extZeroH 2 u) := by
    apply Lp.ext
    filter_upwards [coeFn_extOddH u, Lp.coeFn_sub (extZeroH 2 u) _, coeFn_extZeroH u,
      Lp.coeFn_compMeasurePreserving (extZeroH 2 u) hρ,
      hρ.quasiMeasurePreserving.ae_eq_comp (coeFn_extZeroH u)]
      with y h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, h3, h4]
    simp only [Function.comp_apply] at h5 ⊢
    rw [h5]
  rw [heq, map_sub]
  filter_upwards [Lp.coeFn_sub (tangentialFourierL2 (extZeroH 2 u)) _,
    tangentialFourierL2_reflect_fst (extZeroH 2 u)] with y h1 h2
  rw [h1, Pi.sub_apply, h2]

end TangentialFourierCore

section OperatorActions

private lemma clm_eq_of_tensorLp2
    (T₁ T₂ : Lp ℂ 2 (volume : Measure Half3) →L[ℂ] Lp ℂ 2 (volume : Measure Half3))
    (h : ∀ f₁ f₂, T₁ (tensorLp2 f₁ f₂) = T₂ (tensorLp2 f₁ f₂)) : T₁ = T₂ := by
  let S : Submodule ℂ (Lp ℂ 2 (volume : Measure Half3)) :=
    Submodule.span ℂ {u | ∃ f₁ f₂, u = tensorLp2 f₁ f₂}
  have hdense : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro u hu
    refine eq_zero_of_forall_inner_tensorLp2 fun f₁ f₂ ↦ ?_
    exact hu (tensorLp2 f₁ f₂) (Submodule.le_topologicalClosure S
      (Submodule.subset_span ⟨f₁, f₂, rfl⟩))
  ext1 u
  have hker : S ≤ LinearMap.ker (T₁ - T₂).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨f₁, f₂, rfl⟩
    simp [LinearMap.mem_ker, h f₁ f₂]
  have hclosed : IsClosed (LinearMap.ker (T₁ - T₂).toLinearMap :
      Set (Lp ℂ 2 (volume : Measure Half3))) := by
    have heq : (LinearMap.ker (T₁ - T₂).toLinearMap : Set (Lp ℂ 2 (volume : Measure Half3))) =
        (T₁ - T₂) ⁻¹' {0} := by
      ext x; simp [LinearMap.mem_ker]
    rw [heq]
    exact isClosed_singleton.preimage (T₁ - T₂).continuous
  have hcl : S.topologicalClosure ≤ LinearMap.ker (T₁ - T₂).toLinearMap :=
    S.topologicalClosure_minimal hker hclosed
  have hu : u ∈ LinearMap.ker (T₁ - T₂).toLinearMap := hcl (hdense ▸ Submodule.mem_top)
  exact sub_eq_zero.1 hu

private def hessianSymbol2DMulCLM (v w : Euclid2) :
    Lp ℂ 2 (volume : Measure Half3) →L[ℂ] Lp ℂ 2 (volume : Measure Half3) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ hessianSymbol2DLp v w • u
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (hessianSymbol2DLp v w) (u₁ + u₂),
          Lp.coeFn_add (hessianSymbol2DLp v w • u₁) (hessianSymbol2DLp v w • u₂),
          Lp.coeFn_lpSMul (r := 2) (hessianSymbol2DLp v w) u₁,
          Lp.coeFn_lpSMul (r := 2) (hessianSymbol2DLp v w) u₂,
          Lp.coeFn_add u₁ u₂] with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [Pi.smul_apply', smul_eq_mul, Pi.add_apply, h5, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (hessianSymbol2DLp v w) (c • u),
          Lp.coeFn_smul c (hessianSymbol2DLp v w • u),
          Lp.coeFn_lpSMul (r := 2) (hessianSymbol2DLp v w) u,
          Lp.coeFn_smul c u] with y h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3]
        simp only [Pi.smul_apply', smul_eq_mul, Pi.smul_apply, h4]
        ring }
    (‖v‖ * ‖w‖)
    (fun u ↦ by
      change ‖hessianSymbol2DLp v w • u‖ ≤ ‖v‖ * ‖w‖ * ‖u‖
      rw [Lp.norm_def, Lp.norm_def]
      have hle : eLpNorm ((hessianSymbol2DLp v w • u : Lp ℂ 2 volume) : Half3 → ℂ) 2 volume ≤
          ENNReal.ofReal (‖v‖ * ‖w‖) * eLpNorm (u : Half3 → ℂ) 2 volume := by
        calc eLpNorm ((hessianSymbol2DLp v w • u : Lp ℂ 2 volume) : Half3 → ℂ) 2 volume
            ≤ eLpNorm (((‖v‖ * ‖w‖) • (u : Half3 → ℂ)) : Half3 → ℂ) 2 volume := by
              refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
              filter_upwards [Lp.coeFn_lpSMul (r := 2) (hessianSymbol2DLp v w) u,
                coeFn_hessianSymbol2DLp v w] with y h1 h2
              rw [h1, Pi.smul_apply', h2, hessianSymbol2D_apply, smul_eq_mul, Pi.smul_apply,
                norm_mul, norm_smul,
                Real.norm_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w))]
              exact mul_le_mul_of_nonneg_right (norm_hessianSymbol_le v w y.snd) (norm_nonneg _)
          _ = ENNReal.ofReal (‖v‖ * ‖w‖) * eLpNorm (u : Half3 → ℂ) 2 volume := by
              rw [eLpNorm_const_smul, ← ofReal_norm,
                Real.norm_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg w))]
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.memLp u).eLpNorm_lt_top.ne) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr)

/-- On the tangential Fourier side, `hessianMult2DL2 v w` acts as pointwise multiplication by
`hessianSymbol v w ξ'`. -/
theorem tangentialFourierL2_hessianMult2DL2 (v w : Euclid2)
    (f : Lp ℂ 2 (volume : Measure Half3)) :
    (tangentialFourierL2 (hessianMult2DL2 v w f) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ hessianSymbol v w y.snd * (tangentialFourierL2 f : Half3 → ℂ) y := by
  let lhs : Lp ℂ 2 (volume : Measure Half3) →L[ℂ] Lp ℂ 2 (volume : Measure Half3) :=
    tangentialFourierL2.toLinearIsometry.toContinuousLinearMap.comp (hessianMult2DL2 v w)
  let rhs : Lp ℂ 2 (volume : Measure Half3) →L[ℂ] Lp ℂ 2 (volume : Measure Half3) :=
    (hessianSymbol2DMulCLM v w).comp tangentialFourierL2.toLinearIsometry.toContinuousLinearMap
  have hEq : lhs = rhs := by
    refine clm_eq_of_tensorLp2 lhs rhs fun f₁ f₂ ↦ ?_
    change tangentialFourierL2 (hessianMult2DL2 v w (tensorLp2 f₁ f₂)) =
      hessianSymbol2DLp v w • tangentialFourierL2 (tensorLp2 f₁ f₂)
    rw [hessianMult2DL2_tensorLp2, tangentialFourierL2_tensorLp2, tangentialFourierL2_tensorLp2]
    have hft : Lp.fourierTransformₗᵢ Euclid2 ℂ (hessianMultL2 v w f₂) =
        hessianSymbolLp v w • Lp.fourierTransformₗᵢ Euclid2 ℂ f₂ := by
      change 𝓕 (hessianMultL2 v w f₂) = _
      rw [hessianMultL2_eq, Lp.fourier_fourierMultiplierCLM]
      rfl
    rw [hft]
    apply Lp.ext
    have hqmp : QuasiMeasurePreserving (fun y : Half3 ↦ y.snd) volume volume :=
      Measure.quasiMeasurePreserving_snd.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
    filter_upwards [coeFn_tensorLp2 f₁ (hessianSymbolLp v w • Lp.fourierTransformₗᵢ Euclid2 ℂ f₂),
      Lp.coeFn_lpSMul (r := 2) (hessianSymbol2DLp v w)
        (tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ f₂)),
      coeFn_hessianSymbol2DLp v w,
      coeFn_tensorLp2 f₁ (Lp.fourierTransformₗᵢ Euclid2 ℂ f₂),
      hqmp.ae_eq_comp (Lp.coeFn_lpSMul (r := 2) (hessianSymbolLp v w)
        (Lp.fourierTransformₗᵢ Euclid2 ℂ f₂)),
      hqmp.ae_eq_comp (coeFn_hessianSymbolLp v w)] with y h1 h2 h3 h4 h5 h6
    rw [h1, h2, Pi.smul_apply', h3, hessianSymbol2D_apply, h4]
    simp only [Function.comp_apply, Pi.mul_apply, smul_eq_mul] at h5 h6 ⊢
    rw [h5, h6]
    ring
  have happly : tangentialFourierL2 (hessianMult2DL2 v w f) =
      hessianSymbol2DLp v w • tangentialFourierL2 f :=
    congrArg (fun T : Lp ℂ 2 (volume : Measure Half3) →L[ℂ] Lp ℂ 2 (volume : Measure Half3) ↦
      T f) hEq
  rw [happly]
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (hessianSymbol2DLp v w) (tangentialFourierL2 f),
    coeFn_hessianSymbol2DLp v w] with y h1 h2
  rw [h1, Pi.smul_apply', h2, hessianSymbol2D_apply, smul_eq_mul]

/-- Fourier symbol of `poissonDerivScaled a s` at frequency `ξ'`. -/
def poissonDerivSymbol (a : Fin 3) (s : ℝ) (ξ' : Euclid2) : ℂ :=
  (s : ℂ) * match a with
    | 0 => (-(2 * π * ‖ξ'‖) : ℂ) * (Real.exp (-(2 * π * s * ‖ξ'‖)) : ℂ)
    | 1 => (Complex.I * (2 * π * (ξ' 0 : ℂ))) * (Real.exp (-(2 * π * s * ‖ξ'‖)) : ℂ)
    | 2 => (Complex.I * (2 * π * (ξ' 1 : ℂ))) * (Real.exp (-(2 * π * s * ‖ξ'‖)) : ℂ)

theorem poissonDerivSymbol_zero (s : ℝ) (ξ' : Euclid2) :
    poissonDerivSymbol 0 s ξ' =
      (s : ℂ) * ((-(2 * π * ‖ξ'‖) : ℂ) * (Real.exp (-(2 * π * s * ‖ξ'‖)) : ℂ)) := by
  unfold poissonDerivSymbol; rfl

theorem poissonDerivSymbol_one (s : ℝ) (ξ' : Euclid2) :
    poissonDerivSymbol 1 s ξ' =
      (s : ℂ) * ((Complex.I * (2 * π * (ξ' 0 : ℂ))) * (Real.exp (-(2 * π * s * ‖ξ'‖)) : ℂ)) := by
  unfold poissonDerivSymbol; rfl

theorem poissonDerivSymbol_two (s : ℝ) (ξ' : Euclid2) :
    poissonDerivSymbol 2 s ξ' =
      (s : ℂ) * ((Complex.I * (2 * π * (ξ' 1 : ℂ))) * (Real.exp (-(2 * π * s * ‖ξ'‖)) : ℂ)) := by
  unfold poissonDerivSymbol; rfl

theorem fourier_poissonDerivScaled (a : Fin 3) {s : ℝ} (hs : 0 < s) (ξ' : Euclid2) :
    𝓕 (fun z' : Euclid2 ↦ (poissonDerivScaled a s z' : ℂ)) ξ' =
      poissonDerivSymbol a s ξ' := by
  have h1 : 𝓕 (fun z' : Euclid2 ↦ (poissonDerivScaled a s z' : ℂ)) ξ' =
      (s : ℂ) * 𝓕 (fun z' : Euclid2 ↦ (poissonDerivKernel a s z' : ℂ)) ξ' := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' ↦ ?_)
    simp only [poissonDerivScaled_apply, Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]
    ring
  rw [h1, fourier_poissonDerivKernel a hs ξ']
  rfl

theorem norm_poissonDerivSymbol_le_one (a : Fin 3) {s : ℝ} (hs : 0 < s) (ξ' : Euclid2) :
    ‖poissonDerivSymbol a s ξ'‖ ≤ 1 := by
  have hbound : 2 * π * s * ‖ξ'‖ * Real.exp (-(2 * π * s * ‖ξ'‖)) ≤ 1 := by
    have hx : 0 ≤ 2 * π * s * ‖ξ'‖ := by positivity
    have h1 := Real.add_one_le_exp (2 * π * s * ‖ξ'‖)
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have hcoord : ∀ m : Fin 2, |ξ' m| ≤ ‖ξ'‖ := fun m ↦ PiLp.norm_apply_le ξ' m
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  match a with
  | 0 =>
    have hnorm : ‖poissonDerivSymbol 0 s ξ'‖ =
        2 * π * s * ‖ξ'‖ * Real.exp (-(2 * π * s * ‖ξ'‖)) := by
      simp only [poissonDerivSymbol, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs, abs_of_pos (Real.exp_pos _), hn2,
        abs_of_nonneg (norm_nonneg ξ'), abs_of_pos Real.pi_pos]
      ring
    rw [hnorm]
    exact hbound
  | 1 =>
    have hnorm : ‖poissonDerivSymbol 1 s ξ'‖ =
        s * (2 * π * |ξ' 0| * Real.exp (-(2 * π * s * ‖ξ'‖))) := by
      simp only [poissonDerivSymbol, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs, abs_of_pos (Real.exp_pos _), hn2,
        abs_of_pos Real.pi_pos]
    rw [hnorm]
    calc s * (2 * π * |ξ' 0| * Real.exp (-(2 * π * s * ‖ξ'‖)))
        ≤ s * (2 * π * ‖ξ'‖ * Real.exp (-(2 * π * s * ‖ξ'‖))) := by
          gcongr; exact hcoord 0
      _ = 2 * π * s * ‖ξ'‖ * Real.exp (-(2 * π * s * ‖ξ'‖)) := by ring
      _ ≤ 1 := hbound
  | 2 =>
    have hnorm : ‖poissonDerivSymbol 2 s ξ'‖ =
        s * (2 * π * |ξ' 1| * Real.exp (-(2 * π * s * ‖ξ'‖))) := by
      simp only [poissonDerivSymbol, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs, abs_of_pos (Real.exp_pos _), hn2,
        abs_of_pos Real.pi_pos]
    rw [hnorm]
    calc s * (2 * π * |ξ' 1| * Real.exp (-(2 * π * s * ‖ξ'‖)))
        ≤ s * (2 * π * ‖ξ'‖ * Real.exp (-(2 * π * s * ‖ξ'‖))) := by
          gcongr; exact hcoord 1
      _ = 2 * π * s * ‖ξ'‖ * Real.exp (-(2 * π * s * ‖ξ'‖)) := by ring
      _ ≤ 1 := hbound

private def halfDilMap (y : Half3) : Half3 :=
  WithLp.toLp 2 (y.fst / 2, y.snd)

private lemma measurableEmbedding_halfDilMap : MeasurableEmbedding halfDilMap := by
  let halfR : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofContinuousLinearMap
    ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (by ext; simp) (by ext; simp)
  let e : Half3 ≃L[ℝ] Half3 :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).trans
      ((halfR.prodCongr (ContinuousLinearEquiv.refl ℝ Euclid2)).trans
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).symm)
  have he : (e : Half3 → Half3) = halfDilMap := by
    ext y
    apply WithLp.ofLp_injective
    apply Prod.ext
    · change (2⁻¹ : ℝ) * y.fst = y.fst / 2; ring
    · rfl
  rw [← he]
  exact e.toHomeomorph.measurableEmbedding

private lemma quasiMeasurePreserving_halfDilMap :
    QuasiMeasurePreserving halfDilMap volume volume := by
  refine ⟨measurableEmbedding_halfDilMap.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply measurableEmbedding_halfDilMap.measurable hs]
  have hpre : halfDilMap ⁻¹' s =
      (@WithLp.ofLp 2 (ℝ × Euclid2)) ⁻¹'
        (Prod.map (fun t : ℝ ↦ t / 2) id ⁻¹'
          ((@WithLp.toLp 2 (ℝ × Euclid2)) ⁻¹' s)) := by
    ext y; rfl
  have hm : Measurable (fun t : ℝ ↦ t / 2) := measurable_id.div_const 2
  have hm_prod : Measurable (Prod.map (fun t : ℝ ↦ t / 2) (id : Euclid2 → Euclid2)) :=
    hm.prodMap measurable_id
  rw [hpre, volume_preserving_half3_ofLp.measure_preimage
    (hm_prod (measurableEmbedding_half3_toLp.measurable hs)).nullMeasurableSet]
  have hmap2 : Measure.map (Prod.map (fun t : ℝ ↦ t / 2) (id : Euclid2 → Euclid2))
      ((volume : Measure ℝ).prod (volume : Measure Euclid2)) =
      (2 : ℝ≥0∞) • ((volume : Measure ℝ).prod (volume : Measure Euclid2)) := by
    have h1' : Measure.map (fun t : ℝ ↦ t / 2) (volume : Measure ℝ) =
        (2 : ℝ≥0∞) • (volume : Measure ℝ) := by
      have heq : (fun t : ℝ ↦ t / 2) = fun t ↦ (2⁻¹ : ℝ) * t := by ext t; ring
      rw [heq, Real.map_volume_mul_left (by norm_num)]
      norm_num
    rw [← Measure.map_prod_map _ _ hm measurable_id,
      h1', Measure.map_id, Measure.prod_smul_left]
  have hmeas_s' : MeasurableSet ((@WithLp.toLp 2 (ℝ × Euclid2)) ⁻¹' s) :=
    measurableEmbedding_half3_toLp.measurable hs
  have hval := congrArg (fun μ : Measure (ℝ × Euclid2) ↦
    μ ((@WithLp.toLp 2 (ℝ × Euclid2)) ⁻¹' s)) hmap2
  rw [Measure.map_apply hm_prod hmeas_s', smul_apply, smul_eq_mul] at hval
  rw [hval, volume_preserving_half3_toLp.measure_preimage hs.nullMeasurableSet, hs0, mul_zero]

private def poissonSymbolMulFun (a : Fin 3) (v : Lp ℂ 2 (volume : Measure Half3))
    (y : Half3) : ℂ :=
  if 0 < y.fst then
    poissonDerivSymbol a (y.fst / 2) y.snd * (v : Half3 → ℂ) (halfDilMap y)
  else 0

private lemma memLp_and_eLpNorm_poissonSymbolMulFun (a : Fin 3)
    (v : Lp ℂ 2 (volume : Measure Half3)) :
    MemLp (poissonSymbolMulFun a v) 2 volume ∧
      eLpNorm (poissonSymbolMulFun a v) 2 volume ≤
        ENNReal.ofReal (Real.sqrt 2) * eLpNorm (v : Half3 → ℂ) 2 volume := by
  have hsym_meas : Measurable (fun y : Half3 ↦ poissonDerivSymbol a (y.fst / 2) y.snd) := by
    have hm_t : Measurable (fun y : Half3 ↦ y.fst / 2) :=
      (measurable_fst.comp measurableEmbedding_half3_ofLp.measurable).div_const 2
    have hm_x : Measurable (fun y : Half3 ↦ y.snd) :=
      measurable_snd.comp measurableEmbedding_half3_ofLp.measurable
    match a with
    | 0 | 1 | 2 =>
      dsimp only [poissonDerivSymbol]
      fun_prop
  have hv_dil : AEStronglyMeasurable (fun y : Half3 ↦ (v : Half3 → ℂ) (halfDilMap y)) volume :=
    (Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving quasiMeasurePreserving_halfDilMap
  have hmeas : AEStronglyMeasurable (poissonSymbolMulFun a v) volume := by
    have hpred : MeasurableSet {y : Half3 | 0 < y.fst} :=
      measurableSet_Ioi.preimage (measurable_fst.comp measurableEmbedding_half3_ofLp.measurable)
    exact (hsym_meas.aestronglyMeasurable.mul hv_dil).indicator hpred |>.congr
      (Filter.Eventually.of_forall fun y ↦ by
        by_cases hy : 0 < y.fst <;> simp [poissonSymbolMulFun, hy])
  have hlint : ∫⁻ y : Half3, ‖poissonSymbolMulFun a v y‖ₑ ^ (2 : ℝ) ≤
      2 * ∫⁻ y : Half3, ‖(v : Half3 → ℂ) y‖ₑ ^ (2 : ℝ) := by
    calc ∫⁻ y : Half3, ‖poissonSymbolMulFun a v y‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ y : Half3, ‖(v : Half3 → ℂ) (halfDilMap y)‖ₑ ^ (2 : ℝ) := by
          refine lintegral_mono fun y ↦ ?_
          dsimp only [poissonSymbolMulFun]
          by_cases hy : 0 < y.fst
          · simp only [hy, ite_true, eNorm_mul]
            have h1 : ‖poissonDerivSymbol a (y.fst / 2) y.snd‖ₑ ≤ 1 := by
              rw [← ofReal_norm, ← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (norm_poissonDerivSymbol_le_one a (half_pos hy) _)
            have h2 : ‖poissonDerivSymbol a (y.fst / 2) y.snd‖ₑ *
                ‖(v : Half3 → ℂ) (halfDilMap y)‖ₑ ≤ ‖(v : Half3 → ℂ) (halfDilMap y)‖ₑ := by
              calc ‖poissonDerivSymbol a (y.fst / 2) y.snd‖ₑ *
                    ‖(v : Half3 → ℂ) (halfDilMap y)‖ₑ
                  ≤ 1 * ‖(v : Half3 → ℂ) (halfDilMap y)‖ₑ := by gcongr
                _ = ‖(v : Half3 → ℂ) (halfDilMap y)‖ₑ := one_mul _
            gcongr
          · simp [hy]
      _ = 2 * ∫⁻ y : Half3, ‖(v : Half3 → ℂ) y‖ₑ ^ (2 : ℝ) := by
          have hcompL := volume_preserving_half3_ofLp.lintegral_comp_emb
            measurableEmbedding_half3_ofLp
            (fun z : ℝ × Euclid2 ↦ ‖(v : Half3 → ℂ) (WithLp.toLp 2 (z.1 / 2, z.2))‖ₑ ^ (2 : ℝ))
          have hcompR := volume_preserving_half3_ofLp.lintegral_comp_emb
            measurableEmbedding_half3_ofLp
            (fun z : ℝ × Euclid2 ↦ ‖(v : Half3 → ℂ) (WithLp.toLp 2 z)‖ₑ ^ (2 : ℝ))
          change ∫⁻ y : Half3,
            (fun z : ℝ × Euclid2 ↦ ‖(v : Half3 → ℂ) (WithLp.toLp 2 (z.1 / 2, z.2))‖ₑ ^ (2 : ℝ))
              (WithLp.ofLp y) =
            2 * ∫⁻ y : Half3,
              (fun z : ℝ × Euclid2 ↦ ‖(v : Half3 → ℂ) (WithLp.toLp 2 z)‖ₑ ^ (2 : ℝ))
                (WithLp.ofLp y)
          rw [hcompL, hcompR]
          have hmeas_v : AEMeasurable
              (fun z : ℝ × Euclid2 ↦ ‖(v : Half3 → ℂ) (WithLp.toLp 2 z)‖ₑ ^ (2 : ℝ))
              (volume.prod volume) :=
            ((Lp.aestronglyMeasurable v).comp_measurePreserving
              volume_preserving_half3_toLp).eNorm.pow_const _
          have hmeas_vd : AEMeasurable
              (fun z : ℝ × Euclid2 ↦
                ‖(v : Half3 → ℂ) (WithLp.toLp 2 (z.1 / 2, z.2))‖ₑ ^ (2 : ℝ))
              (volume.prod volume) :=
            (hv_dil.comp_measurePreserving volume_preserving_half3_toLp).eNorm.pow_const _
          rw [lintegral_prod _ hmeas_vd, lintegral_prod _ hmeas_v]
          let e := MeasurableEquiv.mulLeft₀ (2⁻¹ : ℝ) (by norm_num)
          let F : ℝ → ℝ≥0∞ := fun t ↦
            ∫⁻ y' : Euclid2, ‖(v : Half3 → ℂ) (WithLp.toLp 2 (t, y'))‖ₑ ^ (2 : ℝ)
          have he : (fun t : ℝ ↦ F (t / 2)) = fun t ↦ F (e t) := by
            ext t; simp [F, e, div_eq_inv_mul]
          change ∫⁻ t : ℝ, F (t / 2) = 2 * ∫⁻ s : ℝ, F s
          rw [he, ← lintegral_map_equiv F e]
          have hmap : Measure.map e (volume : Measure ℝ) = (2 : ℝ≥0∞) • volume := by
            change Measure.map (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) (volume : Measure ℝ) = _
            rw [Real.map_volume_mul_left (by norm_num)]
            norm_num
          rw [hmap, lintegral_smul_measure]
          rfl
  have heLp : eLpNorm (poissonSymbolMulFun a v) 2 volume ≤
      ENNReal.ofReal (Real.sqrt 2) * eLpNorm (v : Half3 → ℂ) 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hmeas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable v), ENNReal.toReal_ofNat]
    calc (∫⁻ y : Half3, ‖poissonSymbolMulFun a v y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
        ≤ (2 * ∫⁻ y : Half3, ‖(v : Half3 → ℂ) y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by gcongr
      _ = (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) *
            (∫⁻ y : Half3, ‖(v : Half3 → ℂ) y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (Real.sqrt 2) *
            (∫⁻ y : Half3, ‖(v : Half3 → ℂ) y‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
          rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            one_div, ENNReal.ofReal_ofNat]
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    (lt_of_le_of_lt heLp (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.memLp v).eLpNorm_lt_top)),
    heLp⟩

private def poissonSymbolMulCLM (a : Fin 3) :
    Lp ℂ 2 (volume.restrict halfSpaceSet) →L[ℂ] Lp ℂ 2 (volume : Measure Half3) :=
  LinearMap.mkContinuous
    { toFun := fun w ↦ (memLp_and_eLpNorm_poissonSymbolMulFun a
        (tangentialFourierL2 (extZeroH 2 w))).1.toLp _
      map_add' := fun w₁ w₂ ↦ by
        let u₁ := tangentialFourierL2 (extZeroH 2 w₁)
        let u₂ := tangentialFourierL2 (extZeroH 2 w₂)
        let u₁₂ := tangentialFourierL2 (extZeroH 2 (w₁ + w₂))
        have hu : u₁₂ = u₁ + u₂ := by simp only [u₁₂, u₁, u₂, map_add]
        apply Lp.ext
        filter_upwards [(memLp_and_eLpNorm_poissonSymbolMulFun a u₁₂).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_and_eLpNorm_poissonSymbolMulFun a u₁).1.toLp _)
            ((memLp_and_eLpNorm_poissonSymbolMulFun a u₂).1.toLp _),
          (memLp_and_eLpNorm_poissonSymbolMulFun a u₁).1.coeFn_toLp,
          (memLp_and_eLpNorm_poissonSymbolMulFun a u₂).1.coeFn_toLp,
          quasiMeasurePreserving_halfDilMap.ae_eq_comp (Lp.ext_iff.1 hu),
          quasiMeasurePreserving_halfDilMap.ae_eq_comp (Lp.coeFn_add u₁ u₂)]
          with y h1 h2 h3 h4 h5 h6
        rw [h1, h2, Pi.add_apply, h3, h4]
        simp only [Function.comp_apply, Pi.add_apply] at h5 h6
        dsimp only [poissonSymbolMulFun]
        by_cases hy : 0 < y.fst
        · simp only [hy, ite_true, h5, h6, mul_add]
        · simp [hy]
      map_smul' := fun c w ↦ by
        let u := tangentialFourierL2 (extZeroH 2 w)
        let uc := tangentialFourierL2 (extZeroH 2 (c • w))
        have hu : uc = c • u := by simp only [uc, u, map_smul]
        apply Lp.ext
        simp only [RingHom.id_apply]
        filter_upwards [(memLp_and_eLpNorm_poissonSymbolMulFun a uc).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_and_eLpNorm_poissonSymbolMulFun a u).1.toLp _),
          (memLp_and_eLpNorm_poissonSymbolMulFun a u).1.coeFn_toLp,
          quasiMeasurePreserving_halfDilMap.ae_eq_comp (Lp.ext_iff.1 hu),
          quasiMeasurePreserving_halfDilMap.ae_eq_comp (Lp.coeFn_smul c u)]
          with y h1 h2 h3 h4 h5
        rw [h1, h2, Pi.smul_apply, h3]
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h4 h5 ⊢
        dsimp only [poissonSymbolMulFun]
        by_cases hy : 0 < y.fst
        · simp only [hy, ite_true, h4, h5]; ring
        · simp [hy] }
    (Real.sqrt 2)
    (fun w ↦ by
      let u := tangentialFourierL2 (extZeroH 2 w)
      change ‖(memLp_and_eLpNorm_poissonSymbolMulFun a u).1.toLp _‖ ≤ Real.sqrt 2 * ‖w‖
      rw [Lp.norm_def, eLpNorm_congr_ae (memLp_and_eLpNorm_poissonSymbolMulFun a u).1.coeFn_toLp]
      have hle := (memLp_and_eLpNorm_poissonSymbolMulFun a u).2
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (Lp.memLp u).eLpNorm_lt_top.ne) hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← Lp.norm_def] at htr
      have hnu : ‖u‖ ≤ ‖w‖ := by
        simpa only [u, tangentialFourierL2.norm_map] using
          (extZeroH 2).le_opNorm w |>.trans
            (mul_le_of_le_one_left (norm_nonneg w) (norm_extZeroH_le 2))
      exact htr.trans (mul_le_mul_of_nonneg_left hnu (Real.sqrt_nonneg 2)))

private lemma poissonDerivOpL_eq_symbolMul_of_compactSupport (a : Fin 3)
    (g : Half3 → ℂ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    tangentialFourierL2 (extZeroH 2 (poissonDerivOpL a 2 ENNReal.ofNat_ne_top
        (restrictH 2 ((hg.memLp_of_hasCompactSupport hgc).toLp g)))) =
      poissonSymbolMulCLM a (restrictH 2 ((hg.memLp_of_hasCompactSupport hgc).toLp g)) := by
  let hg2 : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
  let w : Lp ℂ 2 (volume.restrict halfSpaceSet) := restrictH 2 (hg2.toLp g)
  let gH : Half3 → ℂ := halfSpaceSet.indicator g
  have hgH1 : Integrable gH volume :=
    (hg.integrable_of_hasCompactSupport hgc).indicator measurableSet_halfSpaceSet
  have hgH2 : MemLp gH 2 volume := hg2.indicator measurableSet_halfSpaceSet.nullMeasurableSet
  have hw_ext : extZeroH 2 w = hgH2.toLp gH := by
    apply Lp.ext
    filter_upwards [coeFn_extZeroH w,
      (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1
        ((coeFn_restrictH (hg2.toLp g)).trans (ae_restrict_of_ae hg2.coeFn_toLp)),
      hgH2.coeFn_toLp] with y h1 h2 h3
    rw [h1, h2, h3]
  have hK_raw_ae : (extZeroH 2 (poissonDerivOpL a 2 ENNReal.ofNat_ne_top w) : Half3 → ℂ)
      =ᵐ[volume] halfSpaceSet.indicator (poissonDerivOpRaw a gH) := by
    have hw_ae : (w : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] gH := by
      filter_upwards [coeFn_restrictH (hg2.toLp g), ae_restrict_of_ae hg2.coeFn_toLp,
        ae_restrict_mem measurableSet_halfSpaceSet] with y h1 h2 hy
      dsimp only [gH]
      rw [h1, h2, indicator_of_mem hy]
    have hKw := (coeFn_poissonDerivOpL a (p := 2) ENNReal.ofNat_ne_top w).trans
      (poissonDerivOpRaw_congr_ae a hw_ae)
    filter_upwards [coeFn_extZeroH (poissonDerivOpL a 2 ENNReal.ofNat_ne_top w),
      (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1 hKw] with y h1 h2
    rw [h1, h2]
  have hK_mem2 : MemLp (halfSpaceSet.indicator (poissonDerivOpRaw a gH)) 2 volume :=
    (Lp.memLp (extZeroH 2 (poissonDerivOpL a 2 ENNReal.ofNat_ne_top w))).ae_eq hK_raw_ae
  have hK_int : Integrable (halfSpaceSet.indicator (poissonDerivOpRaw a gH)) volume := by
    rw [← memLp_one_iff_integrable,
      memLp_indicator_iff_restrict measurableSet_halfSpaceSet.nullMeasurableSet,
      memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
    have hgH_r1 : MemLp gH 1 (volume.restrict halfSpaceSet) :=
      (memLp_one_iff_integrable.2 hgH1).restrict halfSpaceSet
    have h1 := eLpNorm_poissonDerivOpRaw_le a (p := 1) le_rfl ENNReal.one_ne_top
      hgH_r1.aestronglyMeasurable
    exact lt_of_le_of_lt h1 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgH_r1.eLpNorm_lt_top)
  have hK_ext : extZeroH 2 (poissonDerivOpL a 2 ENNReal.ofNat_ne_top w) = hK_mem2.toLp _ := by
    apply Lp.ext
    exact hK_raw_ae.trans hK_mem2.coeFn_toLp.symm
  have hL_ae := (Lp.ext_iff.1 (congrArg tangentialFourierL2 hK_ext)).trans
    (tangentialFourierL2_ae_eq_sliceFourier hK_int hK_mem2)
  have hR_base := (Lp.ext_iff.1 (congrArg tangentialFourierL2 hw_ext)).trans
    (tangentialFourierL2_ae_eq_sliceFourier hgH1 hgH2)
  have hslice_int : ∀ t : ℝ, 0 < t →
      Integrable (fun z' : Euclid2 ↦ gH (WithLp.toLp 2 (t, z'))) volume := fun t ht ↦ by
    have hcomp : Continuous (fun z' : Euclid2 ↦ g (WithLp.toLp 2 (t, z'))) :=
      hg.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euclid2).symm.continuous.comp
        (continuous_const.prodMk continuous_id))
    have hcs : HasCompactSupport (fun z' : Euclid2 ↦ g (WithLp.toLp 2 (t, z'))) := by
      obtain ⟨R, hR⟩ := hgc.isBounded.subset_closedBall (0 : Half3)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid2) R)
        fun z' hz' ↦ ?_
      have hmem : WithLp.toLp 2 (t, z') ∈ closedBall (0 : Half3) R :=
        hR (subset_tsupport _ hz')
      rw [mem_closedBall_zero_iff] at hmem ⊢
      calc ‖z'‖ ≤ ‖WithLp.toLp 2 (t, z')‖ := by
            rw [WithLp.prod_norm_eq_of_L2]
            exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
        _ ≤ R := hmem
    refine (hcomp.integrable_of_hasCompactSupport hcs).congr
      (Filter.Eventually.of_forall fun z' ↦ ?_)
    simp [gH, mem_halfSpaceSet, ht]
  apply Lp.ext
  filter_upwards [hL_ae,
    (memLp_and_eLpNorm_poissonSymbolMulFun a (tangentialFourierL2 (extZeroH 2 w))).1.coeFn_toLp,
    quasiMeasurePreserving_halfDilMap.ae_eq_comp hR_base] with y h1 h2 h3
  change (tangentialFourierL2 (extZeroH 2 (poissonDerivOpL a 2 ENNReal.ofNat_ne_top w)) :
      Half3 → ℂ) y =
    ((memLp_and_eLpNorm_poissonSymbolMulFun a (tangentialFourierL2 (extZeroH 2 w))).1.toLp _ :
      Half3 → ℂ) y
  rw [h1, h2]
  simp only [Function.comp_apply, poissonSymbolMulFun, halfDilMap] at h3 ⊢
  by_cases hy : 0 < y.fst
  · simp only [hy, ite_true, h3]
    have hfun : (fun y' : Euclid2 ↦
        halfSpaceSet.indicator (poissonDerivOpRaw a gH) (WithLp.toLp 2 (y.fst, y'))) =
        ((fun z' : Euclid2 ↦ (poissonDerivScaled a (y.fst / 2) z' : ℂ))
          ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
          (fun z' : Euclid2 ↦ gH (WithLp.toLp 2 (y.fst / 2, z')))) := by
      ext y'
      rw [indicator_of_mem (by simpa [mem_halfSpaceSet] using hy),
        poissonDerivOpRaw_eq_convolution a gH hy y']
    rw [hfun]
    have hk_int : Integrable (fun z' : Euclid2 ↦ (poissonDerivScaled a (y.fst / 2) z' : ℂ))
        volume := by
      have h1 := integrable_poissonDerivKernel a (half_pos hy)
      have h2 := (Complex.ofRealCLM.integrable_comp (h1.const_mul (y.fst / 2)))
      refine h2.congr (Filter.Eventually.of_forall fun z' ↦ ?_)
      simp [poissonDerivScaled_apply]
    rw [Real.fourier_mul_convolution_eq hk_int (hslice_int (y.fst / 2) (half_pos hy)) y.snd,
      fourier_poissonDerivScaled a (half_pos hy) y.snd]
    simp only [WithLp.fst, WithLp.snd]
  · simp only [hy, ite_false]
    have hzero : (fun y' : Euclid2 ↦
        halfSpaceSet.indicator (poissonDerivOpRaw a gH) (WithLp.toLp 2 (y.fst, y'))) = 0 := by
      ext y'
      exact indicator_of_notMem (by simpa [mem_halfSpaceSet] using hy) _
    rw [hzero, Real.fourier_eq]
    simp

/-- On the tangential Fourier side, the Poisson derivative operator `poissonDerivOpL a 2`
acts by half-dilation in $y_0$ multiplied by `poissonDerivSymbol a (y_0 / 2) ξ'`. -/
theorem tangentialFourierL2_poissonDerivOpL (a : Fin 3)
    (u : Lp ℂ 2 (volume.restrict halfSpaceSet)) :
    (tangentialFourierL2 (extZeroH 2 (poissonDerivOpL a 2 ENNReal.ofNat_ne_top u)) :
        Half3 → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then
        poissonDerivSymbol a (y.fst / 2) y.snd *
          (tangentialFourierL2 (extZeroH 2 u) : Half3 → ℂ) (WithLp.toLp 2 (y.fst / 2, y.snd))
      else 0 := by
  let lhsOp : Lp ℂ 2 (volume.restrict halfSpaceSet) →L[ℂ] Lp ℂ 2 (volume : Measure Half3) :=
    tangentialFourierL2.toLinearIsometry.toContinuousLinearMap.comp
      ((extZeroH 2).comp (poissonDerivOpL a 2 ENNReal.ofNat_ne_top))
  let rhsOp := poissonSymbolMulCLM a
  have hEq : lhsOp u = rhsOp u := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    let M : ℝ := ‖lhsOp - rhsOp‖ + 1
    have hM : 0 < M := by positivity
    have hδ : ENNReal.ofReal (ε / M) ≠ 0 := (ENNReal.ofReal_pos.2 (div_pos hε hM)).ne'
    obtain ⟨g, hgc, hdist, hg, -⟩ :=
      (Lp.memLp (extZeroH 2 u)).exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top hδ
    let hg2 : MemLp g 2 volume := hg.memLp_of_hasCompactSupport hgc
    let v : Lp ℂ 2 (volume.restrict halfSpaceSet) := restrictH 2 (hg2.toLp g)
    have hdiff : (lhsOp - rhsOp) v = 0 := by
      simp only [sub_apply, sub_eq_zero]
      exact poissonDerivOpL_eq_symbolMul_of_compactSupport a g hg hgc
    have hnorm_uv : ‖u - v‖ ≤ ε / M := by
      have hr : u - v = restrictH 2 (extZeroH 2 u - hg2.toLp g) := by
        rw [map_sub, restrictH_extZeroH]
      rw [hr]
      calc ‖restrictH 2 (extZeroH 2 u - hg2.toLp g)‖
          ≤ ‖restrictH 2‖ * ‖extZeroH 2 u - hg2.toLp g‖ := (restrictH 2).le_opNorm _
        _ ≤ 1 * ‖extZeroH 2 u - hg2.toLp g‖ :=
            mul_le_mul_of_nonneg_right (norm_restrictH_le 2) (norm_nonneg _)
        _ = (eLpNorm ((extZeroH 2 u : Half3 → ℂ) - g) 2 volume).toReal := by
            rw [one_mul, Lp.norm_def]
            congr 1
            refine eLpNorm_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (extZeroH 2 u) (hg2.toLp g),
              hg2.coeFn_toLp] with y h1 h2
            rw [h1, Pi.sub_apply, Pi.sub_apply, h2]
        _ ≤ (ENNReal.ofReal (ε / M)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
        _ = ε / M := ENNReal.toReal_ofReal (div_pos hε hM).le
    calc ‖lhsOp u - rhsOp u‖ = ‖(lhsOp - rhsOp) (u - v)‖ := by
          rw [map_sub, hdiff, sub_zero, sub_apply]
      _ ≤ ‖lhsOp - rhsOp‖ * ‖u - v‖ := (lhsOp - rhsOp).le_opNorm _
      _ ≤ M * (ε / M) := by
          gcongr
          linarith
      _ = ε := mul_div_cancel₀ ε hM.ne'
      _ = 0 + ε := (zero_add ε).symm
  have hEq' : tangentialFourierL2 (extZeroH 2 (poissonDerivOpL a 2 ENNReal.ofNat_ne_top u)) =
      (memLp_and_eLpNorm_poissonSymbolMulFun a (tangentialFourierL2 (extZeroH 2 u))).1.toLp _ :=
    hEq
  rw [hEq']
  exact (memLp_and_eLpNorm_poissonSymbolMulFun a (tangentialFourierL2 (extZeroH 2 u))).1.coeFn_toLp

/-- **3D-to-2D Fourier bridge**: if the tangential 2D Fourier transform of
$h \in L^2(\mathrm{Half3})$ is represented by $U$ with integrable normal slices
$t \mapsto U(t, \xi')$ for a.e. $\xi'$, and the resulting slicewise 1D normal Fourier transform
$H(\xi_0, \xi') = \mathcal{F}_t(U(\cdot, \xi'))(\xi_0)$ lies in $L^2(\mathrm{Half3})$, then
$\mathcal{F}_{\mathrm{Half3}}(h) = H$ almost everywhere. -/
theorem fourier_eq_sliceNormalFourier_tangentialFourierL2
    (h : Lp ℂ 2 (volume : Measure Half3)) {U : Half3 → ℂ}
    (hU : (tangentialFourierL2 h : Half3 → ℂ) =ᵐ[volume] U)
    (hU_int : ∀ᵐ ξ' ∂(volume : Measure Euclid2),
      Integrable (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ'))) volume)
    (hH2 : MemLp (fun ξ : Half3 ↦
      𝓕 (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ.snd))) ξ.fst) 2 volume) :
    (Lp.fourierTransformₗᵢ Half3 ℂ h : Half3 → ℂ) =ᵐ[volume]
      fun ξ ↦ 𝓕 (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ.snd))) ξ.fst := by
  let H : Half3 → ℂ := fun ξ ↦ 𝓕 (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ.snd))) ξ.fst
  have hU2 : MemLp U 2 volume := (Lp.memLp (tangentialFourierL2 h)).ae_eq hU
  have hU_prod : MemLp (fun z : ℝ × Euclid2 ↦ U (WithLp.toLp 2 z)) 2 (volume.prod volume) :=
    hU2.comp_measurePreserving volume_preserving_half3_toLp
  have hU_slice2 : ∀ᵐ ξ' ∂(volume : Measure Euclid2),
      MemLp (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ'))) 2 volume := by
    have hsq : Integrable (fun z : ℝ × Euclid2 ↦ ‖U (WithLp.toLp 2 z)‖ ^ 2)
        (volume.prod volume) :=
      (memLp_two_iff_integrable_sq_norm hU_prod.aestronglyMeasurable).1 hU_prod
    filter_upwards [hsq.prod_left_ae, hU_int] with ξ' hsq' hint'
    exact (memLp_two_iff_integrable_sq_norm hint'.aestronglyMeasurable).2 hsq'
  have hEq : Lp.fourierTransformₗᵢ Half3 ℂ h = hH2.toLp H := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_inner_tensorLp2 fun f₁ f₂ ↦ ?_
    rw [inner_sub_right, sub_eq_zero]
    let g₁ := (Lp.fourierTransformₗᵢ ℝ ℂ).symm f₁
    let g₂ := (Lp.fourierTransformₗᵢ Euclid2 ℂ).symm f₂
    have hf₁_eq : f₁ = Lp.fourierTransformₗᵢ ℝ ℂ g₁ := by simp [g₁]
    have hf₂_eq : f₂ = Lp.fourierTransformₗᵢ Euclid2 ℂ g₂ := by simp [g₂]
    have hL : ⟪tensorLp2 f₁ f₂, Lp.fourierTransformₗᵢ Half3 ℂ h⟫_ℂ =
        ⟪tensorLp2 g₁ f₂, tangentialFourierL2 h⟫_ℂ := by
      rw [hf₁_eq, hf₂_eq, ← fourierTransformₗᵢ_tensorLp2,
        (Lp.fourierTransformₗᵢ Half3 ℂ).inner_map_map,
        ← tangentialFourierL2.inner_map_map, tangentialFourierL2_tensorLp2]
    rw [hL, inner_tensorLp2, inner_tensorLp2]
    have hL2 : ∫ y : Half3, star ((g₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd) *
          (tangentialFourierL2 h : Half3 → ℂ) y =
        ∫ ξ' : Euclid2, star ((f₂ : Euclid2 → ℂ) ξ') *
          ∫ t : ℝ, star ((g₁ : ℝ → ℂ) t) * U (WithLp.toLp 2 (t, ξ')) := by
      have hcongr : ∫ y : Half3, star ((g₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd) *
            (tangentialFourierL2 h : Half3 → ℂ) y =
          ∫ y : Half3, star ((g₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd) * U y := by
        refine integral_congr_ae ?_
        filter_upwards [hU] with y hy; rw [hy]
      rw [hcongr]
      have hint_h : Integrable (fun y : Half3 ↦
          star ((g₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd) * U y) volume := by
        have h1 : MemLp (fun y : Half3 ↦ star ((g₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd))
            2 volume :=
          Complex.conjCLE.toContinuousLinearMap.comp_memLp'
            ((Lp.memLp (tensorLp2 g₁ f₂)).ae_eq (coeFn_tensorLp2 g₁ f₂))
        exact h1.integrable_mul hU2
      have hint_p : Integrable (fun z : ℝ × Euclid2 ↦
          star ((g₁ : ℝ → ℂ) z.1 * (f₂ : Euclid2 → ℂ) z.2) * U (WithLp.toLp 2 z))
          (volume.prod volume) :=
        volume_preserving_half3_toLp.integrable_comp_emb measurableEmbedding_half3_toLp |>.2 hint_h
      have hcomp := volume_preserving_half3_ofLp.integral_comp measurableEmbedding_half3_ofLp
        (fun z : ℝ × Euclid2 ↦
          star ((g₁ : ℝ → ℂ) z.1 * (f₂ : Euclid2 → ℂ) z.2) * U (WithLp.toLp 2 z))
      change ∫ y : Half3, (fun z : ℝ × Euclid2 ↦
        star ((g₁ : ℝ → ℂ) z.1 * (f₂ : Euclid2 → ℂ) z.2) * U (WithLp.toLp 2 z))
        (WithLp.ofLp y) = _
      rw [hcomp, integral_prod_symm _ hint_p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
      dsimp only
      have hrew : (fun t : ℝ ↦
          star ((g₁ : ℝ → ℂ) t * (f₂ : Euclid2 → ℂ) ξ') * U (WithLp.toLp 2 (t, ξ'))) =
          fun t ↦ star ((f₂ : Euclid2 → ℂ) ξ') *
            (star ((g₁ : ℝ → ℂ) t) * U (WithLp.toLp 2 (t, ξ'))) := by
        ext t; rw [star_mul']; ring
      rw [hrew, integral_const_mul]
    have hR2 : ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd) *
          (hH2.toLp H : Half3 → ℂ) y =
        ∫ ξ' : Euclid2, star ((f₂ : Euclid2 → ℂ) ξ') *
          ∫ ξ₀ : ℝ, star ((f₁ : ℝ → ℂ) ξ₀) * H (WithLp.toLp 2 (ξ₀, ξ')) := by
      have hcongr : ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd) *
            (hH2.toLp H : Half3 → ℂ) y =
          ∫ y : Half3, star ((f₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd) * H y := by
        refine integral_congr_ae ?_
        filter_upwards [hH2.coeFn_toLp] with y hy; rw [hy]
      rw [hcongr]
      have hint_h : Integrable (fun y : Half3 ↦
          star ((f₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd) * H y) volume := by
        have h1 : MemLp (fun y : Half3 ↦ star ((f₁ : ℝ → ℂ) y.fst * (f₂ : Euclid2 → ℂ) y.snd))
            2 volume :=
          Complex.conjCLE.toContinuousLinearMap.comp_memLp'
            ((Lp.memLp (tensorLp2 f₁ f₂)).ae_eq (coeFn_tensorLp2 f₁ f₂))
        exact h1.integrable_mul hH2
      have hint_p : Integrable (fun z : ℝ × Euclid2 ↦
          star ((f₁ : ℝ → ℂ) z.1 * (f₂ : Euclid2 → ℂ) z.2) * H (WithLp.toLp 2 z))
          (volume.prod volume) :=
        volume_preserving_half3_toLp.integrable_comp_emb measurableEmbedding_half3_toLp |>.2 hint_h
      have hcomp := volume_preserving_half3_ofLp.integral_comp measurableEmbedding_half3_ofLp
        (fun z : ℝ × Euclid2 ↦
          star ((f₁ : ℝ → ℂ) z.1 * (f₂ : Euclid2 → ℂ) z.2) * H (WithLp.toLp 2 z))
      change ∫ y : Half3, (fun z : ℝ × Euclid2 ↦
        star ((f₁ : ℝ → ℂ) z.1 * (f₂ : Euclid2 → ℂ) z.2) * H (WithLp.toLp 2 z))
        (WithLp.ofLp y) = _
      rw [hcomp, integral_prod_symm _ hint_p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ' ↦ ?_)
      dsimp only
      have hrew : (fun ξ₀ : ℝ ↦
          star ((f₁ : ℝ → ℂ) ξ₀ * (f₂ : Euclid2 → ℂ) ξ') * H (WithLp.toLp 2 (ξ₀, ξ'))) =
          fun ξ₀ ↦ star ((f₂ : Euclid2 → ℂ) ξ') *
            (star ((f₁ : ℝ → ℂ) ξ₀) * H (WithLp.toLp 2 (ξ₀, ξ'))) := by
        ext ξ₀; rw [star_mul']; ring
      rw [hrew, integral_const_mul]
    rw [hL2, hR2]
    refine integral_congr_ae ?_
    filter_upwards [hU_int, hU_slice2] with ξ' h1 h2
    congr 1
    have hft := h1.coeFn_fourier_toLp h2
    have hplan := (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map g₁ (h2.toLp _)
    rw [← hf₁_eq, L2.inner_def, L2.inner_def] at hplan
    have hplan_L : ∫ ξ₀ : ℝ,
        inner ℂ ((f₁ : ℝ → ℂ) ξ₀)
          ((Lp.fourierTransformₗᵢ ℝ ℂ (h2.toLp _) : ℝ → ℂ) ξ₀) =
        ∫ ξ₀ : ℝ, star ((f₁ : ℝ → ℂ) ξ₀) * H (WithLp.toLp 2 (ξ₀, ξ')) := by
      refine integral_congr_ae ?_
      filter_upwards [hft] with ξ₀ hξ₀
      simp only [RCLike.inner_apply', RCLike.star_def, H, WithLp.fst, WithLp.snd]
      rw [show (Lp.fourierTransformₗᵢ ℝ ℂ (h2.toLp _) : ℝ → ℂ) ξ₀ =
        (𝓕 (h2.toLp _) : Lp ℂ 2 (volume : Measure ℝ)) ξ₀ from rfl, hξ₀]
    have hplan_R : ∫ t : ℝ, inner ℂ ((g₁ : ℝ → ℂ) t) ((h2.toLp _ : ℝ → ℂ) t) =
        ∫ t : ℝ, star ((g₁ : ℝ → ℂ) t) * U (WithLp.toLp 2 (t, ξ')) := by
      refine integral_congr_ae ?_
      filter_upwards [h2.coeFn_toLp] with t ht
      simp only [RCLike.inner_apply', RCLike.star_def, ht]
    rw [← hplan_L, ← hplan_R, hplan]
  rw [hEq]
  exact hH2.coeFn_toLp

end OperatorActions

end TauCeti.PDE

