/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.PoissonKernel

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Convolution.Young

/-!
# Half-Space Slicewise Convolution, Poisson Derivative Operators, and Stokes Solution Operators

This module develops $L^p$ estimates for slicewise tangential convolution operators with normal
dilation on upper half-spaces, specializes them to the half-height Poisson derivative operators,
and assembles the explicit $L^p(H)$-bounded half-space Stokes solution operators
for $1 < p < \infty$:

1. **General slicewise half-space convolution with normal dilation** (`halfSpaceSliceConvRaw`,
   `halfSpaceSliceConvL`): on $H_E = \{(y_0, y') \in \mathbb{R} \times E : y_0 > 0\}$ for any
   finite-dimensional real inner product space $E$ and any normal dilation $\alpha > 0$, a
   kernel $K(t, z')$ with uniform $L^1(E)$ slice norm $\le C$ induces a bounded linear operator
   $(T_{\alpha, K} u)(y_0, y') = \int_E K(\alpha y_0, z')\,u(\alpha y_0, y' - z')\,dz'$ on
   $L^p(H_E)$ ($1 \le p < \infty$) with norm $\le \alpha^{-1/p} C$, via slicewise Young
   convolution, Tonelli/Fubini, and one-dimensional normal change of variables.
2. **Half-height Poisson derivative operators** (`poissonDerivOpRaw`, `poissonDerivOpL`):
   instantiation of `halfSpaceSliceConvRaw`/`halfSpaceSliceConvL` to $E = \mathbb{R}^2$,
   $\alpha = 1/2$, and `poissonDerivScaled a`. The half-height evaluation at $y_0 / 2$ matches the
   Poisson semigroup identity $e^{-2\pi \|\xi'\| y_0/2} \cdot e^{-2\pi \|\xi'\| y_0/2} =
   e^{-2\pi \|\xi'\| y_0}$ on the tangential Fourier side, reconstructing the exact
   $y_0 e^{-2\pi \|\xi'\| y_0}$ boundary-correction factor in the half-space Stokes representation.
3. **Assembled half-space Stokes operators** (`stokesQ0`, `stokesF0`, `stokesOddHess`,
   `stokesGradP1`, `stokesHalfSpaceGradP`, `stokesHMat`, `stokesHalfSpaceHess`) on
   $L^p(H)$ ($1 < p < \infty$), with linearity, $L^p$ norm bounds, and cross-exponent
   consistency (`stokesHalfSpace_consistent`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter _root_.MeasureTheory Metric Module Real Set TopologicalSpace
open scoped Convolution ENNReal FourierTransform InnerProductSpace NNReal Real Topology

namespace PaperLib.Analysis.StokesOseenExterior

open TauCeti TauCeti.PDE

/-! ### Section 1: General Slicewise Half-Space Convolution with Normal Dilation -/

section SlicewiseHalfSpaceYoung

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma volume_preserving_normalHalfSpace :
    MeasurePreserving (WithLp.ofLp : WithLp 2 (ℝ × E) → ℝ × E)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hvol :
      MeasurePreserving (WithLp.ofLp : WithLp 2 (ℝ × E) → ℝ × E)
        volume (volume.prod volume) := by
    simpa only [← Measure.volume_eq_prod] using WithLp.volume_preserving_ofLp ℝ E
  have hpre : (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) =
      (WithLp.ofLp : WithLp 2 (ℝ × E) → ℝ × E) ⁻¹' (Ioi (0 : ℝ) ×ˢ Set.univ) := by
    ext y; simp [mem_normalHalfSpace]
  rw [hpre]
  have hres := hvol.restrict_preimage
    ((measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))).prod MeasurableSet.univ)
  simpa only [← Measure.prod_restrict, Measure.restrict_univ] using hres

private lemma measurableEmbedding_normalHalfSpace :
    MeasurableEmbedding (WithLp.ofLp : WithLp 2 (ℝ × E) → ℝ × E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toHomeomorph.measurableEmbedding

/-- One-dimensional change-of-variables formula on $(0, \infty)$ under dilation $t \mapsto \alpha t$
($\alpha > 0$): $\int_0^\infty F(\alpha t)\,dt = \alpha^{-1} \int_0^\infty F(s)\,ds$. -/
theorem lintegral_Ioi_comp_mul {α : ℝ} (hα : 0 < α) (F : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), F (α * t) = ENNReal.ofReal α⁻¹ * ∫⁻ s in Ioi (0 : ℝ), F s := by
  let f : ℝ → ℝ := fun s ↦ α⁻¹ * s
  have himg : f '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi, f]
    constructor
    · rintro ⟨s, hs, rfl⟩; positivity
    · intro ht; exact ⟨α * t, mul_pos hα ht, by field_simp [hα.ne']⟩
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt f α⁻¹ (Ioi 0) s := fun s _ ↦
    (by simpa using (hasDerivAt_id s).const_mul α⁻¹ : HasDerivAt f α⁻¹ s).hasDerivWithinAt
  have hinj : InjOn f (Ioi 0) := fun u _ v _ huv ↦ by
    dsimp [f] at huv
    exact mul_left_cancel₀ (inv_ne_zero hα.ne') huv
  have hchg := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj
    (fun t : ℝ ↦ F (α * t))
  rw [himg] at hchg
  rw [hchg]
  have hsimp : (fun s : ℝ ↦ ENNReal.ofReal |α⁻¹| * F (α * f s)) =
      fun s ↦ ENNReal.ofReal α⁻¹ * F s := by
    ext s
    rw [abs_of_pos (inv_pos.2 hα)]
    congr 2
    dsimp [f]
    field_simp [hα.ne']
  rw [hsimp, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Pointwise integral formula for the slicewise tangential convolution operator with normal
dilation $\alpha > 0$ on $H_E = \{(y_0, y') \in \mathbb{R} \times E : y_0 > 0\}$:
$(T_{\alpha, K} u)(y_0, y') = \int_E K(\alpha y_0, z')\, u(\alpha y_0, y' - z')\,dz'$ for
$y_0 > 0$, and $0$ otherwise. -/
def halfSpaceSliceConvRaw (α : ℝ) (K : ℝ → E → ℂ)
    (u : WithLp 2 (ℝ × E) → ℂ) (y : WithLp 2 (ℝ × E)) : ℂ :=
  if 0 < y.fst then
    ∫ z' : E, K (α * y.fst) z' * u (WithLp.toLp 2 (α * y.fst, y.snd - z'))
  else 0

@[simp]
theorem halfSpaceSliceConvRaw_of_nonpos (α : ℝ) (K : ℝ → E → ℂ)
    (u : WithLp 2 (ℝ × E) → ℂ) {y : WithLp 2 (ℝ × E)} (hy : ¬0 < y.fst) :
    halfSpaceSliceConvRaw α K u y = 0 := by
  simp [halfSpaceSliceConvRaw, hy]

theorem halfSpaceSliceConvRaw_eq_convolution (α : ℝ) (K : ℝ → E → ℂ)
    (u : WithLp 2 (ℝ × E) → ℂ) {t : ℝ} (ht : 0 < t) (y' : E) :
    halfSpaceSliceConvRaw α K u (WithLp.toLp 2 (t, y')) =
      (K (α * t) ⋆[mul ℂ ℂ, volume]
        (fun z' : E ↦ u (WithLp.toLp 2 (α * t, z')))) y' := by
  simp [halfSpaceSliceConvRaw, ht, convolution_def]

private lemma stronglyMeasurable_halfSpaceSliceConv_kernel {α : ℝ} (hα : 0 < α)
    {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0)) :
    StronglyMeasurable (fun p : WithLp 2 (ℝ × E) × E ↦
      if 0 < p.1.fst then K (α * p.1.fst) p.2 else 0) := by
  have hmap : Continuous (fun p : WithLp 2 (ℝ × E) × E ↦ (α * p.1.fst, p.2)) :=
    (continuous_const.mul
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst.comp continuous_fst)).prodMk
      continuous_snd
  have heq : (fun p : WithLp 2 (ℝ × E) × E ↦
      if 0 < p.1.fst then K (α * p.1.fst) p.2 else 0) =
      fun p ↦ (fun q : ℝ × E ↦ if 0 < q.1 then K q.1 q.2 else 0) (α * p.1.fst, p.2) := by
    ext p
    by_cases hp : 0 < p.1.fst
    · have hαp : 0 < α * p.1.fst := mul_pos hα hp
      simp [hp, hαp]
    · have hαp : ¬0 < α * p.1.fst := by
        intro h; exact hp (pos_of_mul_pos_right h hα.le)
      simp [hp, hαp]
  rw [heq]
  exact hK_sm.comp_measurable hmap.measurable

private lemma stronglyMeasurable_halfSpaceSliceConvRaw {α : ℝ} (hα : 0 < α)
    {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {u : WithLp 2 (ℝ × E) → ℂ} (hu : StronglyMeasurable u) :
    StronglyMeasurable (halfSpaceSliceConvRaw α K u) := by
  have hu_comp : StronglyMeasurable (fun p : WithLp 2 (ℝ × E) × E ↦
      u (WithLp.toLp 2 (α * p.1.fst, p.1.snd - p.2))) := by
    have hmap : Continuous (fun p : WithLp 2 (ℝ × E) × E ↦
        WithLp.toLp 2 (α * p.1.fst, p.1.snd - p.2)) := by
      have h1 : Continuous (fun p : WithLp 2 (ℝ × E) × E ↦ α * p.1.fst) :=
        continuous_const.mul
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst.comp continuous_fst)
      have h2 : Continuous (fun p : WithLp 2 (ℝ × E) × E ↦ p.1.snd - p.2) :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd.comp
          continuous_fst).sub continuous_snd
      exact (WithLp.prod_continuous_toLp 2 ℝ E).comp (h1.prodMk h2)
    exact StronglyMeasurable.comp_measurable hu hmap.measurable
  have hint_sm : StronglyMeasurable (fun p : WithLp 2 (ℝ × E) × E ↦
      (if 0 < p.1.fst then K (α * p.1.fst) p.2 else 0) *
        u (WithLp.toLp 2 (α * p.1.fst, p.1.snd - p.2))) :=
    (stronglyMeasurable_halfSpaceSliceConv_kernel hα hK_sm).mul hu_comp
  have hres := hint_sm.integral_prod_right' (ν := (volume : Measure E))
  have heq : halfSpaceSliceConvRaw α K u = fun x : WithLp 2 (ℝ × E) ↦
      ∫ y : E,
        (if 0 < x.fst then K (α * x.fst) y else 0) *
          u (WithLp.toLp 2 (α * x.fst, x.snd - y)) := by
    ext x
    by_cases hx : 0 < x.fst <;> simp [halfSpaceSliceConvRaw, hx]
  rw [heq]
  exact hres

private lemma ae_mul_of_ae_Ioi {α : ℝ} (hα : 0 < α) {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), P s) :
    ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), P (α * t) := by
  rw [ae_iff] at hP ⊢
  let N : Set ℝ := toMeasurable (volume.restrict (Ioi (0 : ℝ))) {s : ℝ | ¬P s}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_sub : {s : ℝ | ¬P s} ⊆ N := subset_toMeasurable _ _
  have hN_zero : (volume.restrict (Ioi (0 : ℝ))) N = 0 := by
    rw [measure_toMeasurable]; exact hP
  have hpre_meas : MeasurableSet ((fun t : ℝ ↦ α * t) ⁻¹' N) :=
    hN_meas.preimage (measurable_const.mul measurable_id)
  have hpre_zero : (volume.restrict (Ioi (0 : ℝ))) ((fun t : ℝ ↦ α * t) ⁻¹' N) = 0 := by
    have h1 : (volume.restrict (Ioi (0 : ℝ))) ((fun t : ℝ ↦ α * t) ⁻¹' N) =
        ∫⁻ t in Ioi (0 : ℝ), N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (α * t) := by
      have hind : (fun t : ℝ ↦ N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (α * t)) =
          ((fun t : ℝ ↦ α * t) ⁻¹' N).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext t; by_cases ht : α * t ∈ N <;> simp [ht]
      rw [hind, lintegral_indicator_const hpre_meas 1, one_mul]
    rw [h1, lintegral_Ioi_comp_mul hα, lintegral_indicator_const hN_meas 1, one_mul,
      hN_zero, mul_zero]
  exact measure_mono_null (fun t (ht : ¬P (α * t)) ↦ show α * t ∈ N from hN_sub ht) hpre_zero

/-- `halfSpaceSliceConvRaw α K` respects a.e. equality on the open half-space $H_E$. -/
theorem halfSpaceSliceConvRaw_congr_ae {α : ℝ} (hα : 0 < α) (K : ℝ → E → ℂ)
    {u₁ u₂ : WithLp 2 (ℝ × E) → ℂ}
    (h : u₁ =ᵐ[volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))] u₂) :
    halfSpaceSliceConvRaw α K u₁ =ᵐ[
        volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      halfSpaceSliceConvRaw α K u₂ := by
  have hmp := volume_preserving_normalHalfSpace (E := E)
  have hprod :
      (fun z : ℝ × E ↦ u₁ (WithLp.toLp 2 z)) =ᵐ[
        (volume.restrict (Ioi (0 : ℝ))).prod volume]
      (fun z : ℝ × E ↦ u₂ (WithLp.toLp 2 z)) := by
    have hinv : MeasurePreserving (WithLp.toLp 2 : ℝ × E → WithLp 2 (ℝ × E))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume)
        (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
      hmp.symm (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toHomeomorph.toMeasurableEquiv
    exact hinv.quasiMeasurePreserving.ae_eq_comp h
  have hae_s : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ᵐ z' ∂(volume : Measure E),
        u₁ (WithLp.toLp 2 (s, z')) = u₂ (WithLp.toLp 2 (s, z')) :=
    Measure.ae_ae_of_ae_prod hprod
  have hae_t : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ᵐ z' ∂(volume : Measure E),
        u₁ (WithLp.toLp 2 (α * t, z')) = u₂ (WithLp.toLp 2 (α * t, z')) :=
    ae_mul_of_ae_Ioi hα hae_s
  have hae_fst : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ y' : E,
        halfSpaceSliceConvRaw α K u₁ (WithLp.toLp 2 (t, y')) =
          halfSpaceSliceConvRaw α K u₂ (WithLp.toLp 2 (t, y')) := by
    filter_upwards [hae_t, ae_restrict_mem measurableSet_Ioi] with t ht ht0
    intro y'
    have htpos : 0 < (WithLp.toLp 2 (t, y')).fst := ht0
    simp only [halfSpaceSliceConvRaw, htpos, ite_true]
    have hmp_sub : MeasurePreserving (fun z' : E ↦ y' - z')
        (volume : Measure E) (volume : Measure E) := by
      have hcomp := (measurePreserving_add_left (volume : Measure E) y').comp
        (Measure.measurePreserving_neg (volume : Measure E))
      have heq : ((fun x : E ↦ y' + x) ∘ fun z' : E ↦ -z') = fun z' ↦ y' - z' := by
        ext z'; simp [sub_eq_add_neg]
      rwa [heq] at hcomp
    have hsub : ∀ᵐ z' ∂(volume : Measure E),
        u₁ (WithLp.toLp 2 (α * t, y' - z')) = u₂ (WithLp.toLp 2 (α * t, y' - z')) :=
      hmp_sub.quasiMeasurePreserving.ae_eq_comp ht
    refine integral_congr_ae ?_
    filter_upwards [hsub] with z' hz'
    change K (α * t) z' * u₁ (WithLp.toLp 2 (α * t, y' - z')) =
      K (α * t) z' * u₂ (WithLp.toLp 2 (α * t, y' - z'))
    rw [hz']
  have hae_prod : ∀ᵐ z : ℝ × E ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
      halfSpaceSliceConvRaw α K u₁ (WithLp.toLp 2 z) =
        halfSpaceSliceConvRaw α K u₂ (WithLp.toLp 2 z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_fst] with z hz
    exact hz z.2
  exact hmp.quasiMeasurePreserving.ae_eq_comp hae_prod

theorem aestronglyMeasurable_halfSpaceSliceConvRaw {α : ℝ} (hα : 0 < α)
    {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {u : WithLp 2 (ℝ × E) → ℂ}
    (hu : AEStronglyMeasurable u
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    AEStronglyMeasurable (halfSpaceSliceConvRaw α K u)
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
  (stronglyMeasurable_halfSpaceSliceConvRaw hα hK_sm
    hu.stronglyMeasurable_mk).aestronglyMeasurable.congr
    (halfSpaceSliceConvRaw_congr_ae hα K hu.ae_eq_mk.symm)

private lemma stronglyMeasurable_slice_kernel {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {t : ℝ} (ht : 0 < t) : StronglyMeasurable (K t) := by
  have hsub : StronglyMeasurable (fun z' : E ↦
      (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0) (t, z')) :=
    hK_sm.comp_measurable (continuous_const.prodMk continuous_id).measurable
  have heq : (fun z' : E ↦
      (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0) (t, z')) = K t := by
    ext z'; simp [ht]
  rwa [heq] at hsub

private lemma lintegral_normalHalfSpace_eq {f : WithLp 2 (ℝ × E) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y : WithLp 2 (ℝ × E), f y
        ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y' : E, f (WithLp.toLp 2 (t, y')) := by
  have hc := (volume_preserving_normalHalfSpace (E := E)).lintegral_comp_emb
    measurableEmbedding_normalHalfSpace (fun z : ℝ × E ↦ f (WithLp.toLp 2 z))
  change ∫⁻ y : WithLp 2 (ℝ × E), (fun z : ℝ × E ↦ f (WithLp.toLp 2 z)) (WithLp.ofLp y)
      ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) = _
  rw [hc]
  exact lintegral_prod _ (hf.comp (WithLp.prod_continuous_toLp 2 ℝ E).measurable).aemeasurable

/-- General slicewise Young + Fubini $L^p(H_E)$ bound for `halfSpaceSliceConvRaw α K`
($\alpha > 0$, $1 \le p < \infty$) on $\mathbb{R}_+ \times E$. -/
theorem eLpNorm_halfSpaceSliceConvRaw_le {α : ℝ} (hα : 0 < α) {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {C : ℝ} (_hC : 0 ≤ C)
    (hK_L1 : ∀ t : ℝ, 0 < t → eLpNorm (K t) 1 volume ≤ ENNReal.ofReal C)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {u : WithLp 2 (ℝ × E) → ℂ}
    (hu : AEStronglyMeasurable u
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    eLpNorm (halfSpaceSliceConvRaw α K u) p
        (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) ≤
      ENNReal.ofReal (α⁻¹ ^ (1 / p.toReal) * C) *
        eLpNorm u p (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) := by
  let H : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  let um : WithLp 2 (ℝ × E) → ℂ := hu.mk u
  have hum_sm : StronglyMeasurable um := hu.stronglyMeasurable_mk
  have hum_ae : u =ᵐ[volume.restrict H] um := hu.ae_eq_mk
  rw [eLpNorm_congr_ae (halfSpaceSliceConvRaw_congr_ae hα K hum_ae), eLpNorm_congr_ae hum_ae]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hr_pos : 0 < p.toReal := zero_lt_one.trans_le hr1
  have hK_out_sm : StronglyMeasurable (halfSpaceSliceConvRaw α K um) :=
    stronglyMeasurable_halfSpaceSliceConvRaw hα hK_sm hum_sm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hK_out_sm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hum_sm.aestronglyMeasurable]
  have hcomp_K := lintegral_normalHalfSpace_eq (E := E)
    (f := fun y ↦ ‖halfSpaceSliceConvRaw α K um y‖ₑ ^ p.toReal)
    (hK_out_sm.measurable.eNorm.pow_const _)
  have hcomp_u := lintegral_normalHalfSpace_eq (E := E)
    (f := fun y ↦ ‖um y‖ₑ ^ p.toReal) (hum_sm.measurable.eNorm.pow_const _)
  have hslice : ∀ t : ℝ, 0 < t →
      ∫⁻ y' : E, ‖halfSpaceSliceConvRaw α K um (WithLp.toLp 2 (t, y'))‖ₑ ^ p.toReal ≤
        ENNReal.ofReal C ^ p.toReal *
          ∫⁻ z' : E, ‖um (WithLp.toLp 2 (α * t, z'))‖ₑ ^ p.toReal := by
    intro t ht
    have hαt : 0 < α * t := mul_pos hα ht
    let f_t : E → ℂ := K (α * t)
    let g_t : E → ℂ := fun z' ↦ um (WithLp.toLp 2 (α * t, z'))
    have hf_m : AEStronglyMeasurable f_t volume :=
      (stronglyMeasurable_slice_kernel hK_sm hαt).aestronglyMeasurable
    have hg_m : AEStronglyMeasurable g_t volume :=
      (StronglyMeasurable.comp_measurable hum_sm
        ((WithLp.prod_continuous_toLp 2 ℝ E).comp
          (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
    have hyoung := MeasureTheory.eLpNorm_convolution_le (L := mul ℂ ℂ) hf_m hg_m hp
    have hL : ‖(mul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (opNorm_mul_le (𝕜 := ℂ) (R := ℂ))
    have hconv_eq : (fun y' : E ↦ halfSpaceSliceConvRaw α K um (WithLp.toLp 2 (t, y'))) =
        (f_t ⋆[mul ℂ ℂ, volume] g_t) := by
      ext y'; exact halfSpaceSliceConvRaw_eq_convolution α K um ht y'
    have h1 : eLpNorm (f_t ⋆[mul ℂ ℂ, volume] g_t) p volume ≤
        ENNReal.ofReal C * eLpNorm g_t p volume := by
      calc eLpNorm (f_t ⋆[mul ℂ ℂ, volume] g_t) p volume
          ≤ ‖(mul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ)‖ₑ *
              eLpNorm f_t 1 volume * eLpNorm g_t p volume := hyoung
        _ ≤ 1 * ENNReal.ofReal C * eLpNorm g_t p volume := by
            gcongr; exact hK_L1 (α * t) hαt
        _ = ENNReal.ofReal C * eLpNorm g_t p volume := by rw [one_mul]
    have hpow := ENNReal.rpow_le_rpow h1 hr_pos.le
    rw [← hconv_eq, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (by rw [hconv_eq]; exact hf_m.convolution (mul ℂ ℂ) hg_m),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg_m,
      ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    exact hpow
  have hlint_le : ∫⁻ y : WithLp 2 (ℝ × E), ‖halfSpaceSliceConvRaw α K um y‖ₑ ^ p.toReal
        ∂(volume.restrict H) ≤
      (ENNReal.ofReal α⁻¹ * ENNReal.ofReal C ^ p.toReal) *
        ∫⁻ y : WithLp 2 (ℝ × E), ‖um y‖ₑ ^ p.toReal ∂(volume.restrict H) := by
    rw [hcomp_K, hcomp_u]
    calc ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y' : E,
            ‖halfSpaceSliceConvRaw α K um (WithLp.toLp 2 (t, y'))‖ₑ ^ p.toReal
        ≤ ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal C ^ p.toReal *
              ∫⁻ z' : E, ‖um (WithLp.toLp 2 (α * t, z'))‖ₑ ^ p.toReal := by
          refine setLIntegral_mono_ae' measurableSet_Ioi ?_
          filter_upwards with t ht; exact hslice t ht
      _ = ENNReal.ofReal C ^ p.toReal *
            ∫⁻ t in Ioi (0 : ℝ),
              ∫⁻ z' : E, ‖um (WithLp.toLp 2 (α * t, z'))‖ₑ ^ p.toReal := by
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top)]
      _ = ENNReal.ofReal C ^ p.toReal *
            (ENNReal.ofReal α⁻¹ * ∫⁻ s in Ioi (0 : ℝ),
              ∫⁻ z' : E, ‖um (WithLp.toLp 2 (s, z'))‖ₑ ^ p.toReal) := by
          rw [lintegral_Ioi_comp_mul hα
            (fun s : ℝ ↦ ∫⁻ z' : E, ‖um (WithLp.toLp 2 (s, z'))‖ₑ ^ p.toReal)]
      _ = (ENNReal.ofReal α⁻¹ * ENNReal.ofReal C ^ p.toReal) *
            ∫⁻ s in Ioi (0 : ℝ),
              ∫⁻ z' : E, ‖um (WithLp.toLp 2 (s, z'))‖ₑ ^ p.toReal := by ring
  calc (∫⁻ y : WithLp 2 (ℝ × E), ‖halfSpaceSliceConvRaw α K um y‖ₑ ^ p.toReal
          ∂(volume.restrict H)) ^ (1 / p.toReal)
      ≤ ((ENNReal.ofReal α⁻¹ * ENNReal.ofReal C ^ p.toReal) *
          ∫⁻ y : WithLp 2 (ℝ × E), ‖um y‖ₑ ^ p.toReal ∂(volume.restrict H)) ^
            (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hlint_le (by positivity)
    _ = (ENNReal.ofReal α⁻¹) ^ (1 / p.toReal) * ENNReal.ofReal C *
          (∫⁻ y : WithLp 2 (ℝ × E), ‖um y‖ₑ ^ p.toReal ∂(volume.restrict H)) ^
            (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
    _ = ENNReal.ofReal (α⁻¹ ^ (1 / p.toReal) * C) *
          (∫⁻ y : WithLp 2 (ℝ × E), ‖um y‖ₑ ^ p.toReal ∂(volume.restrict H)) ^
            (1 / p.toReal) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hα.le) (by positivity),
          ENNReal.ofReal_mul (by positivity)]

private lemma ae_integrable_halfSpaceSliceConvRaw_strong {α : ℝ} (hα : 0 < α) {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {C : ℝ} (_hC : 0 ≤ C)
    (hK_L1 : ∀ t : ℝ, 0 < t → eLpNorm (K t) 1 volume ≤ ENNReal.ofReal C)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {um : WithLp 2 (ℝ × E) → ℂ}
    (hum_sm : StronglyMeasurable um)
    (hum_mem : MemLp um p
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    ∀ᵐ y ∂(volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))),
      Integrable (fun z' : E ↦
        K (α * y.fst) z' * um (WithLp.toLp 2 (α * y.fst, y.snd - z'))) volume := by
  let H : Set (WithLp 2 (ℝ × E)) := (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hr_pos : 0 < p.toReal := zero_lt_one.trans_le hr1
  let G : WithLp 2 (ℝ × E) → ℝ≥0∞ := fun y ↦
    ∫⁻ z' : E,
      ‖(if 0 < y.fst then K (α * y.fst) z' else 0) *
        um (WithLp.toLp 2 (α * y.fst, y.snd - z'))‖ₑ
  have hG_meas : Measurable G := by
    have hmap : Continuous (fun p : WithLp 2 (ℝ × E) × E ↦
        WithLp.toLp 2 (α * p.1.fst, p.1.snd - p.2)) := by
      have h1 : Continuous (fun p : WithLp 2 (ℝ × E) × E ↦ α * p.1.fst) :=
        continuous_const.mul
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.fst.comp continuous_fst)
      have h2 : Continuous (fun p : WithLp 2 (ℝ × E) × E ↦ p.1.snd - p.2) :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).continuous.snd.comp
          continuous_fst).sub continuous_snd
      exact (WithLp.prod_continuous_toLp 2 ℝ E).comp (h1.prodMk h2)
    have hpair : Measurable (fun p : WithLp 2 (ℝ × E) × E ↦
        ‖(if 0 < p.1.fst then K (α * p.1.fst) p.2 else 0) *
          um (WithLp.toLp 2 (α * p.1.fst, p.1.snd - p.2))‖ₑ) :=
      ((stronglyMeasurable_halfSpaceSliceConv_kernel hα hK_sm).measurable.mul
        (StronglyMeasurable.comp_measurable hum_sm hmap.measurable).measurable).eNorm
    exact hpair.lintegral_prod_right'
  have hslice_G : ∀ t : ℝ, 0 < t →
      ∫⁻ y' : E, (G (WithLp.toLp 2 (t, y'))) ^ p.toReal ≤
        ENNReal.ofReal C ^ p.toReal *
          ∫⁻ z' : E, ‖um (WithLp.toLp 2 (α * t, z'))‖ₑ ^ p.toReal := by
    intro t ht
    have hαt : 0 < α * t := mul_pos hα ht
    let kf : E → ℝ≥0∞ := fun z' ↦ ‖K (α * t) z'‖ₑ
    let gf : E → ℝ≥0∞ := fun z' ↦ ‖um (WithLp.toLp 2 (α * t, z'))‖ₑ
    have hk_sm := stronglyMeasurable_slice_kernel hK_sm hαt
    have hkf_m : AEMeasurable kf volume := hk_sm.measurable.eNorm.aemeasurable
    have hgf_m : AEMeasurable gf volume :=
      ((StronglyMeasurable.comp_measurable hum_sm
        ((WithLp.prod_continuous_toLp 2 ℝ E).comp
          (continuous_const.prodMk continuous_id)).measurable).measurable.eNorm).aemeasurable
    have hlconv := MeasureTheory.eLpNorm_lconvolution_le (μ := (volume : Measure E))
      (p := 1) (q := p) (r := p) le_rfl hp (by simp) hkf_m hgf_m
    have hG_eq : (fun y' : E ↦ G (WithLp.toLp 2 (t, y'))) = (kf ⋆ₗ[volume] gf) := by
      ext y'
      dsimp only [G, kf, gf]
      rw [lconvolution_def]
      refine lintegral_congr fun z' ↦ ?_
      change ‖(if 0 < t then K (α * t) z' else 0) *
        um (WithLp.toLp 2 (α * t, y' - z'))‖ₑ = _
      simp [ht, eNorm_mul, sub_eq_neg_add]
    have hkf_norm : eLpNorm kf 1 volume ≤ ENNReal.ofReal C := by
      have h1 : eLpNorm kf 1 volume = eLpNorm (K (α * t)) 1 volume := by
        rw [eLpNorm_one_eq_lintegral_eNorm hkf_m.aestronglyMeasurable,
          eLpNorm_one_eq_lintegral_eNorm hk_sm.aestronglyMeasurable]
        simp [kf]
      rw [h1]
      exact hK_L1 (α * t) hαt
    have hG_sm : AEStronglyMeasurable (fun y' : E ↦ G (WithLp.toLp 2 (t, y'))) volume :=
      (hG_meas.comp ((WithLp.prod_continuous_toLp 2 ℝ E).comp
        (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
    have hlconv' : eLpNorm (fun y' : E ↦ G (WithLp.toLp 2 (t, y'))) p volume ≤
        ENNReal.ofReal C * eLpNorm gf p volume := by
      rw [hG_eq]
      exact hlconv.trans (mul_le_mul_of_nonneg_right hkf_norm bot_le)
    have hpow := ENNReal.rpow_le_rpow hlconv' hr_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hG_sm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hgf_m.aestronglyMeasurable,
      ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at hpow
    simpa [gf] using hpow
  have hG_fin : ∫⁻ y : WithLp 2 (ℝ × E), (G y) ^ p.toReal ∂(volume.restrict H) < ∞ := by
    have hcomp_G := lintegral_normalHalfSpace_eq (E := E)
      (f := fun y ↦ (G y) ^ p.toReal) (hG_meas.pow_const _)
    have hcomp_u := lintegral_normalHalfSpace_eq (E := E)
      (f := fun y ↦ ‖um y‖ₑ ^ p.toReal) (hum_sm.measurable.eNorm.pow_const _)
    have hu_fin :
        ∫⁻ y : WithLp 2 (ℝ × E), ‖um y‖ₑ ^ p.toReal ∂(volume.restrict H) < ∞ := by
      have hlt := hum_mem.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hum_sm.aestronglyMeasurable] at hlt
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt
      exact lt_irrefl ∞ hlt
    rw [hcomp_G]
    calc ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y' : E, (G (WithLp.toLp 2 (t, y'))) ^ p.toReal
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal C ^ p.toReal *
            ∫⁻ z' : E, ‖um (WithLp.toLp 2 (α * t, z'))‖ₑ ^ p.toReal := by
          refine setLIntegral_mono_ae' measurableSet_Ioi ?_
          filter_upwards with t ht; exact hslice_G t ht
      _ = ENNReal.ofReal C ^ p.toReal *
            (ENNReal.ofReal α⁻¹ * ∫⁻ s in Ioi (0 : ℝ),
              ∫⁻ z' : E, ‖um (WithLp.toLp 2 (s, z'))‖ₑ ^ p.toReal) := by
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top),
            lintegral_Ioi_comp_mul hα
              (fun s : ℝ ↦ ∫⁻ z' : E, ‖um (WithLp.toLp 2 (s, z'))‖ₑ ^ p.toReal)]
      _ = ENNReal.ofReal C ^ p.toReal *
            (ENNReal.ofReal α⁻¹ *
              ∫⁻ y : WithLp 2 (ℝ × E), ‖um y‖ₑ ^ p.toReal ∂(volume.restrict H)) := by
          rw [hcomp_u]
      _ < ∞ :=
          ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr_pos.le ENNReal.ofReal_ne_top)
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_fin)
  filter_upwards [ae_lt_top (hG_meas.pow_const p.toReal) hG_fin.ne,
    ae_restrict_mem (normalHalfSpace (E := E) 0).isOpen.measurableSet] with y hy_fin hy_pos
  have hy0 : 0 < y.fst := (mem_normalHalfSpace (E := E) 0 y).1 hy_pos
  have hGy : G y < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hy_fin
    exact lt_irrefl ∞ hy_fin
  refine ⟨?_, ?_⟩
  · exact (stronglyMeasurable_slice_kernel hK_sm (mul_pos hα hy0)).aestronglyMeasurable.mul
      (StronglyMeasurable.comp_measurable hum_sm
        ((WithLp.prod_continuous_toLp 2 ℝ E).comp
          (continuous_const.prodMk (continuous_const.sub continuous_id))).measurable
        ).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_eNorm]
    simpa [G, hy0] using hGy

private lemma memLp_halfSpaceSliceConvRaw {α : ℝ} (hα : 0 < α) {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hK_L1 : ∀ t : ℝ, 0 < t → eLpNorm (K t) 1 volume ≤ ENNReal.ofReal C)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (u : Lp ℂ p (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    MemLp (halfSpaceSliceConvRaw α K u) p
      (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2 <|
    (eLpNorm_halfSpaceSliceConvRaw_le hα hK_sm hC hK_L1 Fact.out hpt (Lp.aestronglyMeasurable u)
      ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u))

/-- Bounded linear slicewise tangential convolution operator with normal dilation $\alpha > 0$
on $L^p(H_E)$ ($1 \le p < \infty$). -/
def halfSpaceSliceConvL {α : ℝ} (hα : 0 < α) {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hK_L1 : ∀ t : ℝ, 0 < t → eLpNorm (K t) 1 volume ≤ ENNReal.ofReal C)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    Lp ℂ p (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) →L[ℂ]
      Lp ℂ p (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt u).toLp
        (halfSpaceSliceConvRaw α K u)
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        let m₁ := (Lp.aestronglyMeasurable u₁).mk u₁
        let m₂ := (Lp.aestronglyMeasurable u₂).mk u₂
        have hm₁_sm : StronglyMeasurable m₁ := (Lp.aestronglyMeasurable u₁).stronglyMeasurable_mk
        have hm₂_sm : StronglyMeasurable m₂ := (Lp.aestronglyMeasurable u₂).stronglyMeasurable_mk
        have hm₁_ae := (Lp.aestronglyMeasurable u₁).ae_eq_mk
        have hm₂_ae := (Lp.aestronglyMeasurable u₂).ae_eq_mk
        have hint₁ := ae_integrable_halfSpaceSliceConvRaw_strong hα hK_sm hC hK_L1 Fact.out hpt
          hm₁_sm ((Lp.memLp u₁).ae_eq hm₁_ae)
        have hint₂ := ae_integrable_halfSpaceSliceConvRaw_strong hα hK_sm hC hK_L1 Fact.out hpt
          hm₂_sm ((Lp.memLp u₂).ae_eq hm₂_ae)
        have hsum_ae :
            (⇑(u₁ + u₂) : WithLp 2 (ℝ × E) → ℂ) =ᵐ[
              volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
              m₁ + m₂ := by
          filter_upwards [Lp.coeFn_add u₁ u₂, hm₁_ae, hm₂_ae] with y h1 h2 h3
          rw [h1, Pi.add_apply, Pi.add_apply, h2, h3]
        filter_upwards [(memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt (u₁ + u₂)).coeFn_toLp,
          (memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt u₁).coeFn_toLp,
          (memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt u₂).coeFn_toLp,
          Lp.coeFn_add ((memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt u₁).toLp _)
            ((memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt u₂).toLp _),
          halfSpaceSliceConvRaw_congr_ae hα K hsum_ae,
          halfSpaceSliceConvRaw_congr_ae hα K hm₁_ae, halfSpaceSliceConvRaw_congr_ae hα K hm₂_ae,
          hint₁, hint₂, ae_restrict_mem (normalHalfSpace (E := E) 0).isOpen.measurableSet]
          with y hy1 hy2 hy3 hy_add hcs hc1 hc2 hi1 hi2 hy_pos
        have hy0 : 0 < y.fst := (mem_normalHalfSpace (E := E) 0 y).1 hy_pos
        rw [hy1, hy_add, Pi.add_apply, hy2, hy3, hcs, hc1, hc2]
        simp only [halfSpaceSliceConvRaw, hy0, ite_true, Pi.add_apply, mul_add]
        exact integral_add hi1 hi2
      map_smul' := fun c u ↦ by
        apply Lp.ext
        have hsm_ae :
            (⇑(c • u) : WithLp 2 (ℝ × E) → ℂ) =ᵐ[
              volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
              (fun y ↦ c * u y) := by
          filter_upwards [Lp.coeFn_smul c u] with y hy; simp [hy]
        filter_upwards [(memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt (c • u)).coeFn_toLp,
          (memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt u).toLp _),
          halfSpaceSliceConvRaw_congr_ae hα K hsm_ae,
          ae_restrict_mem (normalHalfSpace (E := E) 0).isOpen.measurableSet]
          with y hy1 hy2 hy_sm hcs hy_pos
        have hy0 : 0 < y.fst := (mem_normalHalfSpace (E := E) 0 y).1 hy_pos
        simp only [RingHom.id_apply] at hy_sm ⊢
        rw [hy1, hy_sm, Pi.smul_apply, smul_eq_mul, hy2, hcs]
        simp only [halfSpaceSliceConvRaw, hy0, ite_true]
        have heq : (fun z' : E ↦
            K (α * y.fst) z' * (c * u (WithLp.toLp 2 (α * y.fst, y.snd - z')))) =
            fun z' ↦ c * (K (α * y.fst) z' * u (WithLp.toLp 2 (α * y.fst, y.snd - z'))) := by
          ext z'; ring
        rw [heq, integral_const_mul] }
    (α⁻¹ ^ (1 / p.toReal) * C)
    (fun u ↦ by
      have hmem := memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt u
      change ‖hmem.toLp (halfSpaceSliceConvRaw α K u)‖ ≤ (α⁻¹ ^ (1 / p.toReal) * C) * ‖u‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
      have hle := eLpNorm_halfSpaceSliceConvRaw_le hα hK_sm hC hK_L1 Fact.out hpt
        (Lp.aestronglyMeasurable u)
      have hmul_ne : ENNReal.ofReal (α⁻¹ ^ (1 / p.toReal) * C) *
          eLpNorm (u : WithLp 2 (ℝ × E) → ℂ) p
            (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
      exact (ENNReal.toReal_mono hmul_ne hle).trans_eq (by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]))

theorem coeFn_halfSpaceSliceConvL {α : ℝ} (hα : 0 < α) {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hK_L1 : ∀ t : ℝ, 0 < t → eLpNorm (K t) 1 volume ≤ ENNReal.ofReal C)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (u : Lp ℂ p (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    (halfSpaceSliceConvL hα hK_sm hC hK_L1 p hpt u : WithLp 2 (ℝ × E) → ℂ) =ᵐ[
        volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      halfSpaceSliceConvRaw α K u :=
  (memLp_halfSpaceSliceConvRaw hα hK_sm hC hK_L1 hpt u).coeFn_toLp

theorem norm_halfSpaceSliceConvL_le {α : ℝ} (hα : 0 < α) {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hK_L1 : ∀ t : ℝ, 0 < t → eLpNorm (K t) 1 volume ≤ ENNReal.ofReal C)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    ‖halfSpaceSliceConvL hα hK_sm hC hK_L1 p hpt‖ ≤ α⁻¹ ^ (1 / p.toReal) * C :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Cross-exponent consistency of `halfSpaceSliceConvL` across $1 \le p_1, p_2 < \infty$. -/
theorem halfSpaceSliceConvL_consistent {α : ℝ} (hα : 0 < α) {K : ℝ → E → ℂ}
    (hK_sm : StronglyMeasurable (fun p : ℝ × E ↦ if 0 < p.1 then K p.1 p.2 else 0))
    {C : ℝ} (hC : 0 ≤ C)
    (hK_L1 : ∀ t : ℝ, 0 < t → eLpNorm (K t) 1 volume ≤ ENNReal.ofReal C)
    {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] (hp₁t : p₁ ≠ ∞) (hp₂t : p₂ ≠ ∞)
    {u : WithLp 2 (ℝ × E) → ℂ}
    (hu₁ : MemLp u p₁ (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))))
    (hu₂ : MemLp u p₂ (volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))))) :
    (halfSpaceSliceConvL hα hK_sm hC hK_L1 p₁ hp₁t (hu₁.toLp u) : WithLp 2 (ℝ × E) → ℂ) =ᵐ[
        volume.restrict (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E)))]
      (halfSpaceSliceConvL hα hK_sm hC hK_L1 p₂ hp₂t (hu₂.toLp u) : WithLp 2 (ℝ × E) → ℂ) := by
  filter_upwards [coeFn_halfSpaceSliceConvL hα hK_sm hC hK_L1 hp₁t (hu₁.toLp u),
    coeFn_halfSpaceSliceConvL hα hK_sm hC hK_L1 hp₂t (hu₂.toLp u),
    halfSpaceSliceConvRaw_congr_ae hα K hu₁.coeFn_toLp,
    halfSpaceSliceConvRaw_congr_ae hα K hu₂.coeFn_toLp] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4]

end SlicewiseHalfSpaceYoung

/-! ### Section 2: Half-Height Poisson Derivative Operators on $L^p(H)$ -/

section PoissonDerivOp

private lemma stronglyMeasurable_poissonDerivScaled_pair (a : Fin 3) :
    StronglyMeasurable (fun p : ℝ × Euclid2 ↦
      if 0 < p.1 then ((poissonDerivScaled a p.1 p.2 : ℝ) : ℂ) else 0) := by
  have hpred : MeasurableSet {p : ℝ × Euclid2 | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  refine Measurable.stronglyMeasurable ?_
  refine Measurable.ite hpred ?_ measurable_const
  refine Complex.continuous_ofReal.measurable.comp ?_
  simp_rw [poissonDerivScaled_apply]
  match a with
  | 0 => simp_rw [poissonDerivKernel_zero]; fun_prop
  | 1 => simp_rw [poissonDerivKernel_one]; fun_prop
  | 2 => simp_rw [poissonDerivKernel_two]; fun_prop

/-- Pointwise integral formula for the half-height half-space Poisson derivative operator:
$(K_a u)(y_0, y') = \int_{\mathbb{R}^2} k_a(y_0/2, z') u(y_0/2, y' - z')\,dz'$ for $y_0 > 0$,
and $0$ otherwise. Evaluating both the scaled Poisson kernel $k_a$ and the input $u$ at the
half-height $y_0/2$ reflects the Poisson semigroup law $P_{y_0/2} * P_{y_0/2} = P_{y_0}$ in the
half-space Stokes representation. -/
def poissonDerivOpRaw (a : Fin 3) (u : Half3 → ℂ) (y : Half3) : ℂ :=
  halfSpaceSliceConvRaw (1 / 2 : ℝ) (fun t z' ↦ (poissonDerivScaled a t z' : ℂ)) u y

@[simp]
theorem poissonDerivOpRaw_of_nonpos (a : Fin 3) (u : Half3 → ℂ) {y : Half3}
    (hy : ¬0 < y.fst) :
    poissonDerivOpRaw a u y = 0 :=
  halfSpaceSliceConvRaw_of_nonpos (1 / 2 : ℝ) _ u hy

theorem poissonDerivOpRaw_eq_convolution (a : Fin 3) (u : Half3 → ℂ) {t : ℝ} (ht : 0 < t)
    (y' : Euclid2) :
    poissonDerivOpRaw a u (WithLp.toLp 2 (t, y')) =
      ((fun z' : Euclid2 ↦ (poissonDerivScaled a (t / 2) z' : ℂ)) ⋆[mul ℂ ℂ, volume]
        (fun z' : Euclid2 ↦ u (WithLp.toLp 2 (t / 2, z')))) y' := by
  have h := halfSpaceSliceConvRaw_eq_convolution (1 / 2 : ℝ)
    (fun s z' ↦ (poissonDerivScaled a s z' : ℂ)) u ht y'
  simpa only [poissonDerivOpRaw, one_div, inv_mul_eq_div] using h

private lemma halfSpaceSet_eq :
    halfSpaceSet = (normalHalfSpace (E := Euclid2) 0 : Set Half3) := by
  ext y; simp [mem_halfSpaceSet, mem_normalHalfSpace]

/-- `poissonDerivOpRaw a` respects a.e. equality on the open half-space $H$. -/
theorem poissonDerivOpRaw_congr_ae (a : Fin 3) {u₁ u₂ : Half3 → ℂ}
    (h : u₁ =ᵐ[volume.restrict halfSpaceSet] u₂) :
    poissonDerivOpRaw a u₁ =ᵐ[volume.restrict halfSpaceSet] poissonDerivOpRaw a u₂ := by
  rw [halfSpaceSet_eq] at h ⊢
  exact halfSpaceSliceConvRaw_congr_ae one_half_pos _ h

theorem aestronglyMeasurable_poissonDerivOpRaw (a : Fin 3) {u : Half3 → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict halfSpaceSet)) :
    AEStronglyMeasurable (poissonDerivOpRaw a u) (volume.restrict halfSpaceSet) := by
  rw [halfSpaceSet_eq] at hu ⊢
  exact aestronglyMeasurable_halfSpaceSliceConvRaw one_half_pos
    (stronglyMeasurable_poissonDerivScaled_pair a) hu

/-- Slicewise Young + Fubini $L^p(H)$ bound for `poissonDerivOpRaw a` ($1 \le p < \infty$). -/
theorem eLpNorm_poissonDerivOpRaw_le (a : Fin 3) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {u : Half3 → ℂ} (hu : AEStronglyMeasurable u (volume.restrict halfSpaceSet)) :
    eLpNorm (poissonDerivOpRaw a u) p (volume.restrict halfSpaceSet) ≤
      ENNReal.ofReal (2 * poissonDerivL1Norm a) *
        eLpNorm u p (volume.restrict halfSpaceSet) := by
  rw [halfSpaceSet_eq] at hu ⊢
  have hgen := eLpNorm_halfSpaceSliceConvRaw_le one_half_pos
    (stronglyMeasurable_poissonDerivScaled_pair a) (poissonDerivL1Norm_nonneg a)
    (fun _ ht ↦ (eLpNorm_poissonDerivScaled_one a ht).le) hp hpt hu
  have hr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hr_pos : 0 < p.toReal := zero_lt_one.trans_le hr1
  have hpow_le : (1 / 2 : ℝ)⁻¹ ^ (1 / p.toReal) ≤ 2 := by
    rw [one_div, inv_inv]
    calc (2 : ℝ) ^ (1 / p.toReal) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ hr1 hr_pos.le)
      _ = 2 := Real.rpow_one 2
  exact hgen.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow_le (poissonDerivL1Norm_nonneg a)))
    (by positivity))

private lemma memLp_poissonDerivOpRaw (a : Fin 3) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ∞) (u : Lp ℂ p (volume.restrict halfSpaceSet)) :
    MemLp (poissonDerivOpRaw a u) p (volume.restrict halfSpaceSet) :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2 <|
    (eLpNorm_poissonDerivOpRaw_le a Fact.out hpt (Lp.aestronglyMeasurable u)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top u))

/-- Bounded linear half-height half-space Poisson derivative operator $K_a$ on $L^p(H)$
($1 \le p < \infty$). -/
def poissonDerivOpL (a : Fin 3) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    Lp ℂ p (volume.restrict halfSpaceSet) →L[ℂ] Lp ℂ p (volume.restrict halfSpaceSet) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_poissonDerivOpRaw a hpt u).toLp (poissonDerivOpRaw a u)
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        let m₁ := (Lp.aestronglyMeasurable u₁).mk u₁
        let m₂ := (Lp.aestronglyMeasurable u₂).mk u₂
        have hm₁_sm : StronglyMeasurable m₁ := (Lp.aestronglyMeasurable u₁).stronglyMeasurable_mk
        have hm₂_sm : StronglyMeasurable m₂ := (Lp.aestronglyMeasurable u₂).stronglyMeasurable_mk
        have hm₁_ae : (u₁ : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] m₁ :=
          (Lp.aestronglyMeasurable u₁).ae_eq_mk
        have hm₂_ae : (u₂ : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] m₂ :=
          (Lp.aestronglyMeasurable u₂).ae_eq_mk
        have hint (m : Half3 → ℂ) (hm_sm : StronglyMeasurable m)
            (hm_mem : MemLp m p (volume.restrict halfSpaceSet)) :
            ∀ᵐ y ∂(volume.restrict halfSpaceSet), Integrable (fun z' : Euclid2 ↦
              ((poissonDerivScaled a ((1 / 2 : ℝ) * y.fst) z' : ℝ) : ℂ) *
                m (WithLp.toLp 2 ((1 / 2 : ℝ) * y.fst, y.snd - z'))) volume := by
          rw [halfSpaceSet_eq] at hm_mem ⊢
          exact ae_integrable_halfSpaceSliceConvRaw_strong one_half_pos
            (stronglyMeasurable_poissonDerivScaled_pair a) (poissonDerivL1Norm_nonneg a)
            (fun _ ht ↦ (eLpNorm_poissonDerivScaled_one a ht).le) Fact.out hpt hm_sm hm_mem
        have hint₁ := hint m₁ hm₁_sm ((Lp.memLp u₁).ae_eq hm₁_ae)
        have hint₂ := hint m₂ hm₂_sm ((Lp.memLp u₂).ae_eq hm₂_ae)
        have hsum_ae : (⇑(u₁ + u₂) : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet] m₁ + m₂ := by
          filter_upwards [Lp.coeFn_add u₁ u₂, hm₁_ae, hm₂_ae] with y h1 h2 h3
          rw [h1, Pi.add_apply, Pi.add_apply, h2, h3]
        filter_upwards [(memLp_poissonDerivOpRaw a hpt (u₁ + u₂)).coeFn_toLp,
          (memLp_poissonDerivOpRaw a hpt u₁).coeFn_toLp,
          (memLp_poissonDerivOpRaw a hpt u₂).coeFn_toLp,
          Lp.coeFn_add ((memLp_poissonDerivOpRaw a hpt u₁).toLp _)
            ((memLp_poissonDerivOpRaw a hpt u₂).toLp _),
          poissonDerivOpRaw_congr_ae a hsum_ae,
          poissonDerivOpRaw_congr_ae a hm₁_ae, poissonDerivOpRaw_congr_ae a hm₂_ae,
          hint₁, hint₂, ae_restrict_mem measurableSet_halfSpaceSet]
          with y hy1 hy2 hy3 hy_add hcs hc1 hc2 hi1 hi2 hy_pos
        have hy0 : 0 < y.fst := (mem_halfSpaceSet y).1 hy_pos
        rw [hy1, hy_add, Pi.add_apply, hy2, hy3, hcs, hc1, hc2]
        simp only [poissonDerivOpRaw, halfSpaceSliceConvRaw, hy0, ite_true, Pi.add_apply, mul_add]
        exact integral_add hi1 hi2
      map_smul' := fun c u ↦ by
        apply Lp.ext
        have hsm_ae : (⇑(c • u) : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
            (fun y ↦ c * u y) := by
          filter_upwards [Lp.coeFn_smul c u] with y hy; simp [hy]
        filter_upwards [(memLp_poissonDerivOpRaw a hpt (c • u)).coeFn_toLp,
          (memLp_poissonDerivOpRaw a hpt u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_poissonDerivOpRaw a hpt u).toLp _),
          poissonDerivOpRaw_congr_ae a hsm_ae,
          ae_restrict_mem measurableSet_halfSpaceSet] with y hy1 hy2 hy_sm hcs hy_pos
        have hy0 : 0 < y.fst := (mem_halfSpaceSet y).1 hy_pos
        simp only [RingHom.id_apply] at hy_sm ⊢
        rw [hy1, hy_sm, Pi.smul_apply, smul_eq_mul, hy2, hcs]
        simp only [poissonDerivOpRaw, halfSpaceSliceConvRaw, hy0, ite_true]
        have heq : (fun z' : Euclid2 ↦
            ((poissonDerivScaled a ((1 / 2 : ℝ) * y.fst) z' : ℝ) : ℂ) *
              (c * u (WithLp.toLp 2 ((1 / 2 : ℝ) * y.fst, y.snd - z')))) =
            fun z' ↦ c * (((poissonDerivScaled a ((1 / 2 : ℝ) * y.fst) z' : ℝ) : ℂ) *
              u (WithLp.toLp 2 ((1 / 2 : ℝ) * y.fst, y.snd - z'))) := by ext z'; ring
        rw [heq, integral_const_mul] }
    (2 * poissonDerivL1Norm a)
    (fun u ↦ by
      have hmem := memLp_poissonDerivOpRaw a hpt u
      change ‖hmem.toLp (poissonDerivOpRaw a u)‖ ≤ (2 * poissonDerivL1Norm a) * ‖u‖
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hmem.coeFn_toLp]
      have hle := eLpNorm_poissonDerivOpRaw_le a Fact.out hpt (Lp.aestronglyMeasurable u)
      have hmul_ne : ENNReal.ofReal (2 * poissonDerivL1Norm a) *
          eLpNorm (u : Half3 → ℂ) p (volume.restrict halfSpaceSet) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top u)
      exact (ENNReal.toReal_mono hmul_ne hle).trans_eq (by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [poissonDerivL1Norm_nonneg a])]))

theorem coeFn_poissonDerivOpL (a : Fin 3) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    (u : Lp ℂ p (volume.restrict halfSpaceSet)) :
    (poissonDerivOpL a p hpt u : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      poissonDerivOpRaw a u :=
  (memLp_poissonDerivOpRaw a hpt u).coeFn_toLp

theorem norm_poissonDerivOpL_le (a : Fin 3) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hpt : p ≠ ∞) :
    ‖poissonDerivOpL a p hpt‖ ≤ 2 * poissonDerivL1Norm a :=
  LinearMap.mkContinuous_norm_le _ (by linarith [poissonDerivL1Norm_nonneg a]) _

/-- Cross-exponent consistency of `poissonDerivOpL` across $1 \le p_1, p_2 < \infty$. -/
theorem poissonDerivOpL_consistent (a : Fin 3) {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)]
    [Fact (1 ≤ p₂)] (hp₁t : p₁ ≠ ∞) (hp₂t : p₂ ≠ ∞) {u : Half3 → ℂ}
    (hu₁ : MemLp u p₁ (volume.restrict halfSpaceSet))
    (hu₂ : MemLp u p₂ (volume.restrict halfSpaceSet)) :
    (poissonDerivOpL a p₁ hp₁t (hu₁.toLp u) : Half3 → ℂ) =ᵐ[
        volume.restrict halfSpaceSet]
      (poissonDerivOpL a p₂ hp₂t (hu₂.toLp u) : Half3 → ℂ) := by
  filter_upwards [coeFn_poissonDerivOpL a hp₁t (hu₁.toLp u),
    coeFn_poissonDerivOpL a hp₂t (hu₂.toLp u),
    poissonDerivOpRaw_congr_ae a hu₁.coeFn_toLp,
    poissonDerivOpRaw_congr_ae a hu₂.coeFn_toLp] with y h1 h2 h3 h4
  rw [h1, h2, h3, h4]

end PoissonDerivOp

/-! ### Section 3: Assembled Half-Space Stokes Solution Operators on $L^p(H)$ -/

section StokesHalfSpaceOps

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Auxiliary pressure gradient
$Q_{0,a} = \sum_j \partial_a \partial_j \Delta^{-1} (E_0(f_j + G_j))|_H$. -/
def stokesQ0 (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (a : Fin 3) :
    Lp ℂ p (volume.restrict halfSpaceSet) :=
  ∑ j : Fin 3,
    restrictH p (hessianMultLp hp hpt (half3Basis a) (half3Basis j) (extZeroH p (f j + G j)))

/-- Residual right-hand side $F_{0,i} = Q_{0,i} - f_i$. -/
def stokesF0 (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i : Fin 3) :
    Lp ℂ p (volume.restrict halfSpaceSet) :=
  stokesQ0 hp hpt f G i - f i

/-- Odd-reflection Hessian
$H^{\mathrm{odd}}_{i,a,b} = \partial_a \partial_b \Delta^{-1}(E_{\mathrm{odd}} F_{0,i})|_H$. -/
def stokesOddHess (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i a b : Fin 3) :
    Lp ℂ p (volume.restrict halfSpaceSet) :=
  restrictH p (hessianMultLp hp hpt (half3Basis a) (half3Basis b)
    (extOddH p (stokesF0 hp hpt f G i)))

/-- Harmonic pressure gradient correction
$D\pi_{1,a} = 2 (G_a - \sum_i H^{\mathrm{odd}}_{i,a,i})$. -/
def stokesGradP1 (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (a : Fin 3) :
    Lp ℂ p (volume.restrict halfSpaceSet) :=
  (2 : ℂ) • (G a - ∑ i : Fin 3, stokesOddHess hp hpt f G i a i)

/-- Explicit half-space Stokes pressure gradient operator $D\pi_a = Q_{0,a} + D\pi_{1,a}$. -/
def stokesHalfSpaceGradP (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (a : Fin 3) :
    Lp ℂ p (volume.restrict halfSpaceSet) :=
  stokesQ0 hp hpt f G a + stokesGradP1 hp hpt f G a

/-- Auxiliary tangential-Riesz matrix $h_{b, i}$ built from $D\pi_1$. -/
def stokesHMat (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (b i : Fin 3) :
    Lp ℂ p (volume.restrict halfSpaceSet) :=
  match b, i with
  | 0, i => stokesGradP1 hp hpt f G i
  | 1, 0 => stokesGradP1 hp hpt f G 1
  | 2, 0 => stokesGradP1 hp hpt f G 2
  | 1, 1 => -restrictH p (hessianMult2DLp hp hpt (euclid2Basis 0) (euclid2Basis 0)
      (extZeroH p (stokesGradP1 hp hpt f G 0)))
  | 1, 2 => -restrictH p (hessianMult2DLp hp hpt (euclid2Basis 0) (euclid2Basis 1)
      (extZeroH p (stokesGradP1 hp hpt f G 0)))
  | 2, 1 => -restrictH p (hessianMult2DLp hp hpt (euclid2Basis 1) (euclid2Basis 0)
      (extZeroH p (stokesGradP1 hp hpt f G 0)))
  | 2, 2 => -restrictH p (hessianMult2DLp hp hpt (euclid2Basis 1) (euclid2Basis 1)
      (extZeroH p (stokesGradP1 hp hpt f G 0)))

/-- Explicit half-space Stokes velocity Hessian operator
$H_{i,a,b} = H^{\mathrm{odd}}_{i,a,b} + \frac{1}{2}\delta_{a0} h_{b,i}
+ \frac{1}{2}\delta_{b0} h_{a,i} + K_a(h_{b,i})$. -/
def stokesHalfSpaceHess (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i a b : Fin 3) :
    Lp ℂ p (volume.restrict halfSpaceSet) :=
  stokesOddHess hp hpt f G i a b +
    (if a = 0 then (2 : ℂ)⁻¹ • stokesHMat hp hpt f G b i else 0) +
    (if b = 0 then (2 : ℂ)⁻¹ • stokesHMat hp hpt f G a i else 0) +
    poissonDerivOpL a p hpt (stokesHMat hp hpt f G b i)

theorem stokesQ0_eq (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (a : Fin 3) :
    stokesQ0 hp hpt f G a =
      ∑ j : Fin 3,
        restrictH p (hessianMultLp hp hpt (half3Basis a) (half3Basis j)
          (extZeroH p (f j + G j))) := by
  unfold stokesQ0; rfl

theorem stokesF0_eq (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i : Fin 3) :
    stokesF0 hp hpt f G i = stokesQ0 hp hpt f G i - f i := by
  unfold stokesF0; rfl

theorem stokesOddHess_eq (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i a b : Fin 3) :
    stokesOddHess hp hpt f G i a b =
      restrictH p (hessianMultLp hp hpt (half3Basis a) (half3Basis b)
        (extOddH p (stokesF0 hp hpt f G i))) := by
  unfold stokesOddHess; rfl

theorem stokesGradP1_eq (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (a : Fin 3) :
    stokesGradP1 hp hpt f G a =
      (2 : ℂ) • (G a - ∑ i : Fin 3, stokesOddHess hp hpt f G i a i) := by
  unfold stokesGradP1; rfl

theorem stokesHalfSpaceGradP_eq (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (a : Fin 3) :
    stokesHalfSpaceGradP hp hpt f G a =
      stokesQ0 hp hpt f G a + stokesGradP1 hp hpt f G a := by
  unfold stokesHalfSpaceGradP; rfl

theorem stokesHMat_eq (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (b i : Fin 3) :
    stokesHMat hp hpt f G b i =
      match b, i with
      | 0, i => stokesGradP1 hp hpt f G i
      | 1, 0 => stokesGradP1 hp hpt f G 1
      | 2, 0 => stokesGradP1 hp hpt f G 2
      | 1, 1 => -restrictH p (hessianMult2DLp hp hpt (euclid2Basis 0) (euclid2Basis 0)
          (extZeroH p (stokesGradP1 hp hpt f G 0)))
      | 1, 2 => -restrictH p (hessianMult2DLp hp hpt (euclid2Basis 0) (euclid2Basis 1)
          (extZeroH p (stokesGradP1 hp hpt f G 0)))
      | 2, 1 => -restrictH p (hessianMult2DLp hp hpt (euclid2Basis 1) (euclid2Basis 0)
          (extZeroH p (stokesGradP1 hp hpt f G 0)))
      | 2, 2 => -restrictH p (hessianMult2DLp hp hpt (euclid2Basis 1) (euclid2Basis 1)
          (extZeroH p (stokesGradP1 hp hpt f G 0))) := by
  unfold stokesHMat; rfl

theorem stokesHalfSpaceHess_eq (hp : 1 < p) (hpt : p ≠ ∞)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i a b : Fin 3) :
    stokesHalfSpaceHess hp hpt f G i a b =
      stokesOddHess hp hpt f G i a b +
        (if a = 0 then (2 : ℂ)⁻¹ • stokesHMat hp hpt f G b i else 0) +
        (if b = 0 then (2 : ℂ)⁻¹ • stokesHMat hp hpt f G a i else 0) +
        poissonDerivOpL a p hpt (stokesHMat hp hpt f G b i) := by
  unfold stokesHalfSpaceHess; rfl

private lemma stokesOdd_p1_add (hp : 1 < p) (hpt : p ≠ ∞)
    (f₁ f₂ G₁ G₂ : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) :
    (∀ c : Fin 3, stokesQ0 hp hpt (f₁ + f₂) (G₁ + G₂) c =
      stokesQ0 hp hpt f₁ G₁ c + stokesQ0 hp hpt f₂ G₂ c) ∧
    (∀ i c d : Fin 3, stokesOddHess hp hpt (f₁ + f₂) (G₁ + G₂) i c d =
      stokesOddHess hp hpt f₁ G₁ i c d + stokesOddHess hp hpt f₂ G₂ i c d) ∧
    (∀ c : Fin 3, stokesGradP1 hp hpt (f₁ + f₂) (G₁ + G₂) c =
      stokesGradP1 hp hpt f₁ G₁ c + stokesGradP1 hp hpt f₂ G₂ c) := by
  have hQ : ∀ c : Fin 3, stokesQ0 hp hpt (f₁ + f₂) (G₁ + G₂) c =
      stokesQ0 hp hpt f₁ G₁ c + stokesQ0 hp hpt f₂ G₂ c := fun c ↦ by
    simp only [stokesQ0, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show f₁ j + f₂ j + (G₁ j + G₂ j) = (f₁ j + G₁ j) + (f₂ j + G₂ j) by abel,
      map_add, map_add, map_add]
  have hF : ∀ i : Fin 3, stokesF0 hp hpt (f₁ + f₂) (G₁ + G₂) i =
      stokesF0 hp hpt f₁ G₁ i + stokesF0 hp hpt f₂ G₂ i := fun i ↦ by
    simp only [stokesF0, hQ, Pi.add_apply]; abel
  have hOdd : ∀ i c d : Fin 3, stokesOddHess hp hpt (f₁ + f₂) (G₁ + G₂) i c d =
      stokesOddHess hp hpt f₁ G₁ i c d + stokesOddHess hp hpt f₂ G₂ i c d := fun i c d ↦ by
    simp only [stokesOddHess, hF, map_add]
  refine ⟨hQ, hOdd, fun c ↦ ?_⟩
  simp only [stokesGradP1, hOdd, Pi.add_apply, Finset.sum_add_distrib, ← smul_add]
  congr 1; abel

private lemma stokesOdd_p1_smul (hp : 1 < p) (hpt : p ≠ ∞) (c : ℂ)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) :
    (∀ d : Fin 3, stokesQ0 hp hpt (c • f) (c • G) d = c • stokesQ0 hp hpt f G d) ∧
    (∀ i d e : Fin 3, stokesOddHess hp hpt (c • f) (c • G) i d e =
      c • stokesOddHess hp hpt f G i d e) ∧
    (∀ d : Fin 3, stokesGradP1 hp hpt (c • f) (c • G) d = c • stokesGradP1 hp hpt f G d) := by
  have hQ : ∀ d : Fin 3, stokesQ0 hp hpt (c • f) (c • G) d =
      c • stokesQ0 hp hpt f G d := fun d ↦ by
    simp only [stokesQ0, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add, map_smul, map_smul, map_smul]
  have hF : ∀ i : Fin 3, stokesF0 hp hpt (c • f) (c • G) i =
      c • stokesF0 hp hpt f G i := fun i ↦ by
    simp only [stokesF0, hQ, Pi.smul_apply, smul_sub]
  have hOdd : ∀ i d e : Fin 3, stokesOddHess hp hpt (c • f) (c • G) i d e =
      c • stokesOddHess hp hpt f G i d e := fun i d e ↦ by
    simp only [stokesOddHess, hF, map_smul]
  refine ⟨hQ, hOdd, fun d ↦ ?_⟩
  simp only [stokesGradP1, hOdd, Pi.smul_apply, ← Finset.smul_sum, ← smul_sub, smul_comm c]

theorem stokesHalfSpaceGradP_add (hp : 1 < p) (hpt : p ≠ ∞)
    (f₁ f₂ G₁ G₂ : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (a : Fin 3) :
    stokesHalfSpaceGradP hp hpt (f₁ + f₂) (G₁ + G₂) a =
      stokesHalfSpaceGradP hp hpt f₁ G₁ a + stokesHalfSpaceGradP hp hpt f₂ G₂ a := by
  obtain ⟨hQ, _, hP1⟩ := stokesOdd_p1_add hp hpt f₁ f₂ G₁ G₂
  simp only [stokesHalfSpaceGradP, hQ, hP1]; abel

theorem stokesHalfSpaceGradP_smul (hp : 1 < p) (hpt : p ≠ ∞) (c : ℂ)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (a : Fin 3) :
    stokesHalfSpaceGradP hp hpt (c • f) (c • G) a =
      c • stokesHalfSpaceGradP hp hpt f G a := by
  obtain ⟨hQ, _, hP1⟩ := stokesOdd_p1_smul hp hpt c f G
  simp only [stokesHalfSpaceGradP, hQ, hP1, smul_add]

theorem stokesHalfSpaceHess_add (hp : 1 < p) (hpt : p ≠ ∞)
    (f₁ f₂ G₁ G₂ : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i a b : Fin 3) :
    stokesHalfSpaceHess hp hpt (f₁ + f₂) (G₁ + G₂) i a b =
      stokesHalfSpaceHess hp hpt f₁ G₁ i a b + stokesHalfSpaceHess hp hpt f₂ G₂ i a b := by
  obtain ⟨_, hOdd, hP1⟩ := stokesOdd_p1_add hp hpt f₁ f₂ G₁ G₂
  have hH : ∀ c j : Fin 3, stokesHMat hp hpt (f₁ + f₂) (G₁ + G₂) c j =
      stokesHMat hp hpt f₁ G₁ c j + stokesHMat hp hpt f₂ G₂ c j := fun c j ↦ by
    fin_cases c <;> fin_cases j <;> simp only [stokesHMat, hP1, map_add, neg_add]
  simp only [stokesHalfSpaceHess, hOdd, hH, map_add]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, smul_add] <;> abel

theorem stokesHalfSpaceHess_smul (hp : 1 < p) (hpt : p ≠ ∞) (c : ℂ)
    (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)) (i a b : Fin 3) :
    stokesHalfSpaceHess hp hpt (c • f) (c • G) i a b =
      c • stokesHalfSpaceHess hp hpt f G i a b := by
  obtain ⟨_, hOdd, hP1⟩ := stokesOdd_p1_smul hp hpt c f G
  have hH : ∀ d j : Fin 3, stokesHMat hp hpt (c • f) (c • G) d j =
      c • stokesHMat hp hpt f G d j := fun d j ↦ by
    fin_cases d <;> fin_cases j <;> simp only [stokesHMat, hP1, map_smul, smul_neg]
  simp only [stokesHalfSpaceHess, hOdd, hH, map_smul]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, smul_add, smul_comm c]

/-- Uniform $L^p(H)$ norm bound for the assembled half-space Stokes operators ($1 < p < \infty$). -/
theorem exists_norm_stokesHalfSpace_le (hp : 1 < p) (hpt : p ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f G : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)),
        (∑ a : Fin 3, ‖stokesHalfSpaceGradP hp hpt f G a‖) +
          (∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            ‖stokesHalfSpaceHess hp hpt f G i a b‖) ≤
          C * ((∑ i : Fin 3, ‖f i‖) + (∑ a : Fin 3, ‖G a‖)) := by
  let M3 : ℝ := 1 + ∑ a : Fin 3, ∑ b : Fin 3,
    ‖hessianMultLp (E := Half3) hp hpt (half3Basis a) (half3Basis b)‖
  let M2 : ℝ := 1 + ∑ m : Fin 2, ∑ n : Fin 2,
    ‖hessianMult2DLp hp hpt (euclid2Basis m) (euclid2Basis n)‖
  let MK : ℝ := 1 + ∑ a : Fin 3, ‖poissonDerivOpL a p hpt‖
  have hM3 : 1 ≤ M3 := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hM2 : 1 ≤ M2 := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hMK : 1 ≤ MK := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hM3_ge (a b : Fin 3) :
      ‖hessianMultLp (E := Half3) hp hpt (half3Basis a) (half3Basis b)‖ ≤ M3 := by
    refine (Finset.single_le_sum (f := fun b' : Fin 3 ↦
      ‖hessianMultLp (E := Half3) hp hpt (half3Basis a) (half3Basis b')‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)).trans ?_
    refine (Finset.single_le_sum (f := fun a' : Fin 3 ↦ ∑ b' : Fin 3,
      ‖hessianMultLp (E := Half3) hp hpt (half3Basis a') (half3Basis b')‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  have hM2_ge (m n : Fin 2) :
      ‖hessianMult2DLp hp hpt (euclid2Basis m) (euclid2Basis n)‖ ≤ M2 := by
    refine (Finset.single_le_sum (f := fun n' : Fin 2 ↦
      ‖hessianMult2DLp hp hpt (euclid2Basis m) (euclid2Basis n')‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ n)).trans ?_
    refine (Finset.single_le_sum (f := fun m' : Fin 2 ↦ ∑ n' : Fin 2,
      ‖hessianMult2DLp hp hpt (euclid2Basis m') (euclid2Basis n')‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ m)).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  have hMK_ge (a : Fin 3) : ‖poissonDerivOpL a p hpt‖ ≤ MK :=
    (Finset.single_le_sum (f := fun a' : Fin 3 ↦ ‖poissonDerivOpL a' p hpt‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one)
  let C_Q : ℝ := M3
  let C_F : ℝ := C_Q + 1
  let C_Odd : ℝ := 2 * M3 * C_F
  let C_P1 : ℝ := 2 * (1 + 3 * C_Odd)
  let C_H : ℝ := M2 * C_P1
  let C_Hess : ℝ := C_Odd + (1 + MK) * C_H
  have hCP1_nn : 0 ≤ C_P1 := by positivity
  refine ⟨3 * (C_Q + C_P1) + 27 * C_Hess, by positivity, fun f G ↦ ?_⟩
  let S : ℝ := (∑ i : Fin 3, ‖f i‖) + (∑ a : Fin 3, ‖G a‖)
  have hS_nn : 0 ≤ S := add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hf_le : ∀ i : Fin 3, ‖f i‖ ≤ S := fun i ↦
    (Finset.single_le_sum (f := fun i' : Fin 3 ↦ ‖f i'‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hG_le : ∀ a : Fin 3, ‖G a‖ ≤ S := fun a ↦
    (Finset.single_le_sum (f := fun a' : Fin 3 ↦ ‖G a'‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hQ_le (a : Fin 3) : ‖stokesQ0 hp hpt f G a‖ ≤ C_Q * S := by
    calc ‖stokesQ0 hp hpt f G a‖
        ≤ ∑ j : Fin 3, ‖restrictH p (hessianMultLp hp hpt (half3Basis a) (half3Basis j)
            (extZeroH p (f j + G j)))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, M3 * (‖f j‖ + ‖G j‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : ‖extZeroH p (f j + G j)‖ ≤ ‖f j‖ + ‖G j‖ :=
            (le_opNorm _ _).trans ((mul_le_mul (norm_extZeroH_le p)
              (norm_add_le (f j) (G j)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
          have h2 : ‖hessianMultLp hp hpt (half3Basis a) (half3Basis j)
              (extZeroH p (f j + G j))‖ ≤ M3 * (‖f j‖ + ‖G j‖) :=
            (le_opNorm _ _).trans (mul_le_mul (hM3_ge a j) h1 (norm_nonneg _) (by positivity))
          exact (le_opNorm _ _).trans ((mul_le_mul (norm_restrictH_le p) h2
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      _ = C_Q * S := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hF_le (i : Fin 3) : ‖stokesF0 hp hpt f G i‖ ≤ C_F * S :=
    (norm_sub_le _ _).trans (add_le_add (hQ_le i) (hf_le i) |>.trans_eq (by dsimp [C_F]; ring))
  have hOdd_le (i a b : Fin 3) : ‖stokesOddHess hp hpt f G i a b‖ ≤ C_Odd * S := by
    have h1 : ‖extOddH p (stokesF0 hp hpt f G i)‖ ≤ 2 * (C_F * S) :=
      (le_opNorm _ _).trans (mul_le_mul (norm_extOddH_le p) (hF_le i) (norm_nonneg _) (by norm_num))
    have h2 : ‖hessianMultLp hp hpt (half3Basis a) (half3Basis b)
        (extOddH p (stokesF0 hp hpt f G i))‖ ≤ M3 * (2 * (C_F * S)) :=
      (le_opNorm _ _).trans (mul_le_mul (hM3_ge a b) h1 (norm_nonneg _) (by positivity))
    exact (le_opNorm _ _).trans ((mul_le_mul (norm_restrictH_le p) h2 (norm_nonneg _)
      zero_le_one).trans_eq (by dsimp [C_Odd]; ring))
  have hP1_le (a : Fin 3) : ‖stokesGradP1 hp hpt f G a‖ ≤ C_P1 * S := by
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    calc ‖stokesGradP1 hp hpt f G a‖
        = 2 * ‖G a - ∑ i : Fin 3, stokesOddHess hp hpt f G i a i‖ := by
          rw [stokesGradP1, norm_smul, h2]
      _ ≤ 2 * (‖G a‖ + ∑ i : Fin 3, ‖stokesOddHess hp hpt f G i a i‖) := by
          gcongr; exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ 2 * (S + ∑ _i : Fin 3, C_Odd * S) := by gcongr; exacts [hG_le a, hOdd_le _ a _]
      _ = C_P1 * S := by simp [C_P1]; ring
  have hH_le (b i : Fin 3) : ‖stokesHMat hp hpt f G b i‖ ≤ C_H * S := by
    have hP1_CH (a : Fin 3) : ‖stokesGradP1 hp hpt f G a‖ ≤ C_H * S :=
      (hP1_le a).trans (mul_le_mul_of_nonneg_right (by dsimp [C_H]; nlinarith [hM2, hCP1_nn]) hS_nn)
    have htang (m n : Fin 2) :
        ‖-restrictH p (hessianMult2DLp hp hpt (euclid2Basis m) (euclid2Basis n)
          (extZeroH p (stokesGradP1 hp hpt f G 0)))‖ ≤ C_H * S := by
      rw [norm_neg]
      have h1 : ‖extZeroH p (stokesGradP1 hp hpt f G 0)‖ ≤ C_P1 * S :=
        (le_opNorm _ _).trans ((mul_le_mul (norm_extZeroH_le p) (hP1_le 0)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have h2 : ‖hessianMult2DLp hp hpt (euclid2Basis m) (euclid2Basis n)
          (extZeroH p (stokesGradP1 hp hpt f G 0))‖ ≤ M2 * (C_P1 * S) :=
        (le_opNorm _ _).trans (mul_le_mul (hM2_ge m n) h1 (norm_nonneg _) (by positivity))
      exact (le_opNorm _ _).trans ((mul_le_mul (norm_restrictH_le p) h2 (norm_nonneg _)
        zero_le_one).trans_eq (by dsimp [C_H]; ring))
    match b, i with
    | 0, 0 => exact hP1_CH 0 | 0, 1 => exact hP1_CH 1 | 0, 2 => exact hP1_CH 2
    | 1, 0 => exact hP1_CH 1 | 1, 1 => exact htang 0 0 | 1, 2 => exact htang 0 1
    | 2, 0 => exact hP1_CH 2 | 2, 1 => exact htang 1 0 | 2, 2 => exact htang 1 1
  have hGrad_le (a : Fin 3) : ‖stokesHalfSpaceGradP hp hpt f G a‖ ≤ (C_Q + C_P1) * S :=
    (norm_add_le _ _).trans (by linear_combination hQ_le a + hP1_le a)
  have hhalf_le (i c d : Fin 3) :
      ‖if c = 0 then (2 : ℂ)⁻¹ • stokesHMat hp hpt f G d i else 0‖ ≤ (1 / 2 : ℝ) * (C_H * S) := by
    by_cases hc : c = 0
    · simp only [hc, ite_true, norm_smul, norm_inv]
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num, one_div]; gcongr; exact hH_le d i
    · simp only [hc, ite_false, norm_zero]; positivity
  have hHess_le (i a b : Fin 3) : ‖stokesHalfSpaceHess hp hpt f G i a b‖ ≤ C_Hess * S := by
    have hK_le : ‖poissonDerivOpL a p hpt (stokesHMat hp hpt f G b i)‖ ≤ MK * (C_H * S) :=
      (le_opNorm _ _).trans (mul_le_mul (hMK_ge a) (hH_le b i) (norm_nonneg _) (by positivity))
    rw [stokesHalfSpaceHess_eq]
    let o := stokesOddHess hp hpt f G i a b
    let da := if a = 0 then (2 : ℂ)⁻¹ • stokesHMat hp hpt f G b i else 0
    let db := if b = 0 then (2 : ℂ)⁻¹ • stokesHMat hp hpt f G a i else 0
    let k := poissonDerivOpL a p hpt (stokesHMat hp hpt f G b i)
    calc ‖o + da + db + k‖
        ≤ ‖o + da + db‖ + ‖k‖ := norm_add_le _ _
      _ ≤ ‖o + da‖ + ‖db‖ + ‖k‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ‖o‖ + ‖da‖ + ‖db‖ + ‖k‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ C_Odd * S + (1 / 2 : ℝ) * (C_H * S) + (1 / 2 : ℝ) * (C_H * S) + MK * (C_H * S) :=
          add_le_add (add_le_add (add_le_add (hOdd_le i a b) (hhalf_le i a b)) (hhalf_le i b a))
            hK_le
      _ = C_Hess * S := by dsimp [C_Hess]; ring
  have hsum1 : ∑ a : Fin 3, ‖stokesHalfSpaceGradP hp hpt f G a‖ ≤ 3 * (C_Q + C_P1) * S :=
    (Finset.sum_le_sum fun a _ ↦ hGrad_le a).trans_eq (by simp; ring)
  have hsum2 :
      ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ‖stokesHalfSpaceHess hp hpt f G i a b‖ ≤
        27 * C_Hess * S :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun a _ ↦
      Finset.sum_le_sum fun b _ ↦ hHess_le i a b).trans_eq (by simp; ring)
  linarith

private lemma stokesQ0_consistent {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    {f G : Fin 3 → Half3 → ℂ}
    (hf₁ : ∀ i, MemLp (f i) p₁ (volume.restrict halfSpaceSet))
    (hf₂ : ∀ i, MemLp (f i) p₂ (volume.restrict halfSpaceSet))
    (hG₁ : ∀ a, MemLp (G a) p₁ (volume.restrict halfSpaceSet))
    (hG₂ : ∀ a, MemLp (G a) p₂ (volume.restrict halfSpaceSet)) (a : Fin 3) :
    (stokesQ0 hp₁ hp₁t (fun i ↦ (hf₁ i).toLp (f i)) (fun a ↦ (hG₁ a).toLp (G a)) a :
        Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      (stokesQ0 hp₂ hp₂t (fun i ↦ (hf₂ i).toLp (f i)) (fun a ↦ (hG₂ a).toLp (G a)) a :
        Half3 → ℂ) := by
  let fLp₁ := fun i ↦ (hf₁ i).toLp (f i)
  let fLp₂ := fun i ↦ (hf₂ i).toLp (f i)
  let GLp₁ := fun a ↦ (hG₁ a).toLp (G a)
  let GLp₂ := fun a ↦ (hG₂ a).toLp (G a)
  have hterm : ∀ j : Fin 3,
      (restrictH p₁ (hessianMultLp hp₁ hp₁t (half3Basis a) (half3Basis j)
          (extZeroH p₁ (fLp₁ j + GLp₁ j))) : Half3 → ℂ) =ᵐ[
        volume.restrict halfSpaceSet]
        (restrictH p₂ (hessianMultLp hp₂ hp₂t (half3Basis a) (half3Basis j)
          (extZeroH p₂ (fLp₂ j + GLp₂ j))) : Half3 → ℂ) := by
    intro j
    let g : Half3 → ℂ := halfSpaceSet.indicator (fun y ↦ f j y + G j y)
    have hg₁ : MemLp g p₁ volume :=
      (memLp_indicator_iff_restrict measurableSet_halfSpaceSet.nullMeasurableSet).2
        ((hf₁ j).add (hG₁ j))
    have hg₂ : MemLp g p₂ volume :=
      (memLp_indicator_iff_restrict measurableSet_halfSpaceSet.nullMeasurableSet).2
        ((hf₂ j).add (hG₂ j))
    have heq {q : ℝ≥0∞} [Fact (1 ≤ q)] (hfq : MemLp (f j) q (volume.restrict halfSpaceSet))
        (hGq : MemLp (G j) q (volume.restrict halfSpaceSet)) (hgq : MemLp g q volume) :
        extZeroH q (hfq.toLp (f j) + hGq.toLp (G j)) = hgq.toLp g := by
      apply Lp.ext
      filter_upwards [coeFn_extZeroH (hfq.toLp (f j) + hGq.toLp (G j)), hgq.coeFn_toLp,
        (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1
          ((Lp.coeFn_add (hfq.toLp (f j)) (hGq.toLp (G j))).trans
            (hfq.coeFn_toLp.add hGq.coeFn_toLp))] with y h1 h2 h3
      rw [h1, h2, h3]; rfl
    rw [heq (hf₁ j) (hG₁ j) hg₁, heq (hf₂ j) (hG₂ j) hg₂]
    filter_upwards [
      coeFn_restrictH (hessianMultLp hp₁ hp₁t (half3Basis a) (half3Basis j) (hg₁.toLp g)),
      coeFn_restrictH (hessianMultLp hp₂ hp₂t (half3Basis a) (half3Basis j) (hg₂.toLp g)),
      ae_restrict_of_ae (hessianMultLp_consistent hp₁ hp₁t hp₂ hp₂t
        (half3Basis a) (half3Basis j) hg₁ hg₂)] with y h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [
    Lp.coeFn_finsetSum Finset.univ (fun j : Fin 3 ↦
      restrictH p₁ (hessianMultLp hp₁ hp₁t (half3Basis a) (half3Basis j)
        (extZeroH p₁ (fLp₁ j + GLp₁ j)))),
    Lp.coeFn_finsetSum Finset.univ (fun j : Fin 3 ↦
      restrictH p₂ (hessianMultLp hp₂ hp₂t (half3Basis a) (half3Basis j)
        (extZeroH p₂ (fLp₂ j + GLp₂ j)))),
    ae_all_iff.2 hterm] with y h1 h2 h3
  dsimp only [stokesQ0]
  rw [h1, h2, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ h3 j

private lemma stokesF0_consistent {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    {f G : Fin 3 → Half3 → ℂ}
    (hf₁ : ∀ i, MemLp (f i) p₁ (volume.restrict halfSpaceSet))
    (hf₂ : ∀ i, MemLp (f i) p₂ (volume.restrict halfSpaceSet))
    (hG₁ : ∀ a, MemLp (G a) p₁ (volume.restrict halfSpaceSet))
    (hG₂ : ∀ a, MemLp (G a) p₂ (volume.restrict halfSpaceSet)) (i : Fin 3) :
    (stokesF0 hp₁ hp₁t (fun i ↦ (hf₁ i).toLp (f i)) (fun a ↦ (hG₁ a).toLp (G a)) i :
        Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      (stokesF0 hp₂ hp₂t (fun i ↦ (hf₂ i).toLp (f i)) (fun a ↦ (hG₂ a).toLp (G a)) i :
        Half3 → ℂ) := by
  let fLp₁ := fun i ↦ (hf₁ i).toLp (f i)
  let fLp₂ := fun i ↦ (hf₂ i).toLp (f i)
  let GLp₁ := fun a ↦ (hG₁ a).toLp (G a)
  let GLp₂ := fun a ↦ (hG₂ a).toLp (G a)
  filter_upwards [
    Lp.coeFn_sub (stokesQ0 hp₁ hp₁t fLp₁ GLp₁ i) (fLp₁ i),
    Lp.coeFn_sub (stokesQ0 hp₂ hp₂t fLp₂ GLp₂ i) (fLp₂ i),
    stokesQ0_consistent hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ hG₁ hG₂ i,
    (hf₁ i).coeFn_toLp, (hf₂ i).coeFn_toLp] with y h1 h2 h3 h4 h5
  dsimp only [stokesF0]
  rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5]

private lemma stokesOddHess_consistent {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    {f G : Fin 3 → Half3 → ℂ}
    (hf₁ : ∀ i, MemLp (f i) p₁ (volume.restrict halfSpaceSet))
    (hf₂ : ∀ i, MemLp (f i) p₂ (volume.restrict halfSpaceSet))
    (hG₁ : ∀ a, MemLp (G a) p₁ (volume.restrict halfSpaceSet))
    (hG₂ : ∀ a, MemLp (G a) p₂ (volume.restrict halfSpaceSet)) (i a b : Fin 3) :
    (stokesOddHess hp₁ hp₁t (fun i ↦ (hf₁ i).toLp (f i))
        (fun a ↦ (hG₁ a).toLp (G a)) i a b : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      (stokesOddHess hp₂ hp₂t (fun i ↦ (hf₂ i).toLp (f i))
        (fun a ↦ (hG₂ a).toLp (G a)) i a b : Half3 → ℂ) := by
  let fLp₁ := fun i ↦ (hf₁ i).toLp (f i)
  let fLp₂ := fun i ↦ (hf₂ i).toLp (f i)
  let GLp₁ := fun a ↦ (hG₁ a).toLp (G a)
  let GLp₂ := fun a ↦ (hG₂ a).toLp (G a)
  let gOdd : Half3 → ℂ := (extOddH p₁ (stokesF0 hp₁ hp₁t fLp₁ GLp₁ i) : Half3 → ℂ)
  have hOdd_ae :
      (extOddH p₁ (stokesF0 hp₁ hp₁t fLp₁ GLp₁ i) : Half3 → ℂ) =ᵐ[volume]
        (extOddH p₂ (stokesF0 hp₂ hp₂t fLp₂ GLp₂ i) : Half3 → ℂ) := by
    have hmp_ref := measurePreserving_normalReflection (E := Euclid2) 0
    have hind_ae :
        halfSpaceSet.indicator
          (stokesF0 hp₁ hp₁t fLp₁ GLp₁ i : Half3 → ℂ) =ᵐ[volume]
          halfSpaceSet.indicator
            (stokesF0 hp₂ hp₂t fLp₂ GLp₂ i : Half3 → ℂ) :=
      (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1
        (stokesF0_consistent hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ hG₁ hG₂ i)
    filter_upwards [coeFn_extOddH (stokesF0 hp₁ hp₁t fLp₁ GLp₁ i),
      coeFn_extOddH (stokesF0 hp₂ hp₂t fLp₂ GLp₂ i),
      hind_ae, hmp_ref.quasiMeasurePreserving.ae_eq_comp hind_ae] with y h1 h2 h3 h4
    rw [h1, h2, h3]
    simp only [Function.comp_apply] at h4
    rw [h4]
  have hg₁ : MemLp gOdd p₁ volume := Lp.memLp _
  have hg₂ : MemLp gOdd p₂ volume := (Lp.memLp _).ae_eq hOdd_ae.symm
  have heq₁ : extOddH p₁ (stokesF0 hp₁ hp₁t fLp₁ GLp₁ i) = hg₁.toLp gOdd := by
    apply Lp.ext; exact hg₁.coeFn_toLp.symm
  have heq₂ : extOddH p₂ (stokesF0 hp₂ hp₂t fLp₂ GLp₂ i) = hg₂.toLp gOdd := by
    apply Lp.ext; exact hOdd_ae.symm.trans hg₂.coeFn_toLp.symm
  dsimp only [stokesOddHess]
  rw [heq₁, heq₂]
  filter_upwards [
    coeFn_restrictH (hessianMultLp hp₁ hp₁t (half3Basis a) (half3Basis b) (hg₁.toLp gOdd)),
    coeFn_restrictH (hessianMultLp hp₂ hp₂t (half3Basis a) (half3Basis b) (hg₂.toLp gOdd)),
    ae_restrict_of_ae (hessianMultLp_consistent hp₁ hp₁t hp₂ hp₂t
      (half3Basis a) (half3Basis b) hg₁ hg₂)] with y h1 h2 h3
  rw [h1, h2, h3]

private lemma stokesGradP1_consistent {p₁ p₂ : ℝ≥0∞}
    [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    {f G : Fin 3 → Half3 → ℂ}
    (hf₁ : ∀ i, MemLp (f i) p₁ (volume.restrict halfSpaceSet))
    (hf₂ : ∀ i, MemLp (f i) p₂ (volume.restrict halfSpaceSet))
    (hG₁ : ∀ a, MemLp (G a) p₁ (volume.restrict halfSpaceSet))
    (hG₂ : ∀ a, MemLp (G a) p₂ (volume.restrict halfSpaceSet)) (a : Fin 3) :
    (stokesGradP1 hp₁ hp₁t (fun i ↦ (hf₁ i).toLp (f i)) (fun a ↦ (hG₁ a).toLp (G a)) a :
        Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      (stokesGradP1 hp₂ hp₂t (fun i ↦ (hf₂ i).toLp (f i))
        (fun a ↦ (hG₂ a).toLp (G a)) a : Half3 → ℂ) := by
  let fLp₁ := fun i ↦ (hf₁ i).toLp (f i)
  let fLp₂ := fun i ↦ (hf₂ i).toLp (f i)
  let GLp₁ := fun a ↦ (hG₁ a).toLp (G a)
  let GLp₂ := fun a ↦ (hG₂ a).toLp (G a)
  let t₁ := fun i : Fin 3 ↦ stokesOddHess hp₁ hp₁t fLp₁ GLp₁ i a i
  let t₂ := fun i : Fin 3 ↦ stokesOddHess hp₂ hp₂t fLp₂ GLp₂ i a i
  let sum₁ := ∑ i : Fin 3, t₁ i
  let sum₂ := ∑ i : Fin 3, t₂ i
  have hOdd := ae_all_iff.2
    (fun i ↦ stokesOddHess_consistent hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ hG₁ hG₂ i a i)
  filter_upwards [
    Lp.coeFn_smul (2 : ℂ) (GLp₁ a - sum₁),
    Lp.coeFn_smul (2 : ℂ) (GLp₂ a - sum₂),
    Lp.coeFn_sub (GLp₁ a) sum₁,
    Lp.coeFn_sub (GLp₂ a) sum₂,
    Lp.coeFn_finsetSum Finset.univ t₁,
    Lp.coeFn_finsetSum Finset.univ t₂,
    (hG₁ a).coeFn_toLp, (hG₂ a).coeFn_toLp, hOdd]
    with y hs1 hs2 hsub1 hsub2 hsum1 hsum2 hg1 hg2 ho
  dsimp only [stokesGradP1]
  rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, hsub1, hsub2, Pi.sub_apply, Pi.sub_apply,
    hsum1, hsum2, Finset.sum_apply, Finset.sum_apply, hg1, hg2]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ ho i

private lemma stokesHMat_consistent {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    {f G : Fin 3 → Half3 → ℂ}
    (hf₁ : ∀ i, MemLp (f i) p₁ (volume.restrict halfSpaceSet))
    (hf₂ : ∀ i, MemLp (f i) p₂ (volume.restrict halfSpaceSet))
    (hG₁ : ∀ a, MemLp (G a) p₁ (volume.restrict halfSpaceSet))
    (hG₂ : ∀ a, MemLp (G a) p₂ (volume.restrict halfSpaceSet)) (b i : Fin 3) :
    (stokesHMat hp₁ hp₁t (fun i ↦ (hf₁ i).toLp (f i)) (fun a ↦ (hG₁ a).toLp (G a)) b i :
        Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      (stokesHMat hp₂ hp₂t (fun i ↦ (hf₂ i).toLp (f i))
        (fun a ↦ (hG₂ a).toLp (G a)) b i : Half3 → ℂ) := by
  let fLp₁ := fun i ↦ (hf₁ i).toLp (f i)
  let fLp₂ := fun i ↦ (hf₂ i).toLp (f i)
  let GLp₁ := fun a ↦ (hG₁ a).toLp (G a)
  let GLp₂ := fun a ↦ (hG₂ a).toLp (G a)
  have hP1 := stokesGradP1_consistent hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ hG₁ hG₂
  have htang : ∀ m n : Fin 2,
      ((-restrictH p₁ (hessianMult2DLp hp₁ hp₁t (euclid2Basis m) (euclid2Basis n)
          (extZeroH p₁ (stokesGradP1 hp₁ hp₁t fLp₁ GLp₁ 0))) :
          Lp ℂ p₁ (volume.restrict halfSpaceSet)) : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
        ((-restrictH p₂ (hessianMult2DLp hp₂ hp₂t (euclid2Basis m) (euclid2Basis n)
          (extZeroH p₂ (stokesGradP1 hp₂ hp₂t fLp₂ GLp₂ 0))) :
          Lp ℂ p₂ (volume.restrict halfSpaceSet)) : Half3 → ℂ) := by
    intro m n
    let g0 : Half3 → ℂ :=
      (extZeroH p₁ (stokesGradP1 hp₁ hp₁t fLp₁ GLp₁ 0) : Half3 → ℂ)
    have hg0_ae :
        (extZeroH p₁ (stokesGradP1 hp₁ hp₁t fLp₁ GLp₁ 0) : Half3 → ℂ) =ᵐ[volume]
          (extZeroH p₂ (stokesGradP1 hp₂ hp₂t fLp₂ GLp₂ 0) : Half3 → ℂ) := by
      filter_upwards [
        coeFn_extZeroH (stokesGradP1 hp₁ hp₁t fLp₁ GLp₁ 0),
        coeFn_extZeroH (stokesGradP1 hp₂ hp₂t fLp₂ GLp₂ 0),
        (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1 (hP1 0)]
        with y h1 h2 h3
      rw [h1, h2, h3]
    have hg₁ : MemLp g0 p₁ volume := Lp.memLp _
    have hg₂ : MemLp g0 p₂ volume := (Lp.memLp _).ae_eq hg0_ae.symm
    have heq₁ : extZeroH p₁ (stokesGradP1 hp₁ hp₁t fLp₁ GLp₁ 0) = hg₁.toLp g0 := by
      apply Lp.ext; exact hg₁.coeFn_toLp.symm
    have heq₂ : extZeroH p₂ (stokesGradP1 hp₂ hp₂t fLp₂ GLp₂ 0) = hg₂.toLp g0 := by
      apply Lp.ext; exact hg0_ae.symm.trans hg₂.coeFn_toLp.symm
    rw [heq₁, heq₂]
    let m₁ := hessianMult2DLp hp₁ hp₁t (euclid2Basis m) (euclid2Basis n) (hg₁.toLp g0)
    let m₂ := hessianMult2DLp hp₂ hp₂t (euclid2Basis m) (euclid2Basis n) (hg₂.toLp g0)
    filter_upwards [Lp.coeFn_neg (restrictH p₁ m₁), Lp.coeFn_neg (restrictH p₂ m₂),
      coeFn_restrictH m₁, coeFn_restrictH m₂,
      ae_restrict_of_ae (hessianMult2DLp_consistent hp₁ hp₁t hp₂ hp₂t
        (euclid2Basis m) (euclid2Basis n) hg₁ hg₂)] with y hn1 hn2 hr1 hr2 hm
    rw [hn1, hn2, Pi.neg_apply, Pi.neg_apply, hr1, hr2, hm]
  match b, i with
  | 0, 0 => exact hP1 0 | 0, 1 => exact hP1 1 | 0, 2 => exact hP1 2
  | 1, 0 => exact hP1 1 | 1, 1 => exact htang 0 0 | 1, 2 => exact htang 0 1
  | 2, 0 => exact hP1 2 | 2, 1 => exact htang 1 0 | 2, 2 => exact htang 1 1

/-- Cross-exponent consistency of the half-space Stokes operators across $1 < p_1, p_2 < \infty$. -/
theorem stokesHalfSpace_consistent {p₁ p₂ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)]
    (hp₁ : 1 < p₁) (hp₁t : p₁ ≠ ∞) (hp₂ : 1 < p₂) (hp₂t : p₂ ≠ ∞)
    {f G : Fin 3 → Half3 → ℂ}
    (hf₁ : ∀ i, MemLp (f i) p₁ (volume.restrict halfSpaceSet))
    (hf₂ : ∀ i, MemLp (f i) p₂ (volume.restrict halfSpaceSet))
    (hG₁ : ∀ a, MemLp (G a) p₁ (volume.restrict halfSpaceSet))
    (hG₂ : ∀ a, MemLp (G a) p₂ (volume.restrict halfSpaceSet)) :
    (∀ a : Fin 3,
      (stokesHalfSpaceGradP hp₁ hp₁t (fun i ↦ (hf₁ i).toLp (f i))
          (fun a ↦ (hG₁ a).toLp (G a)) a : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
        (stokesHalfSpaceGradP hp₂ hp₂t (fun i ↦ (hf₂ i).toLp (f i))
          (fun a ↦ (hG₂ a).toLp (G a)) a : Half3 → ℂ)) ∧
    (∀ i a b : Fin 3,
      (stokesHalfSpaceHess hp₁ hp₁t (fun i ↦ (hf₁ i).toLp (f i))
          (fun a ↦ (hG₁ a).toLp (G a)) i a b : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
        (stokesHalfSpaceHess hp₂ hp₂t (fun i ↦ (hf₂ i).toLp (f i))
          (fun a ↦ (hG₂ a).toLp (G a)) i a b : Half3 → ℂ)) := by
  let fLp₁ := fun i ↦ (hf₁ i).toLp (f i)
  let fLp₂ := fun i ↦ (hf₂ i).toLp (f i)
  let GLp₁ := fun a ↦ (hG₁ a).toLp (G a)
  let GLp₂ := fun a ↦ (hG₂ a).toLp (G a)
  constructor
  · intro a
    filter_upwards [
      Lp.coeFn_add (stokesQ0 hp₁ hp₁t fLp₁ GLp₁ a) (stokesGradP1 hp₁ hp₁t fLp₁ GLp₁ a),
      Lp.coeFn_add (stokesQ0 hp₂ hp₂t fLp₂ GLp₂ a) (stokesGradP1 hp₂ hp₂t fLp₂ GLp₂ a),
      stokesQ0_consistent hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ hG₁ hG₂ a,
      stokesGradP1_consistent hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ hG₁ hG₂ a] with y h1 h2 h3 h4
    dsimp only [stokesHalfSpaceGradP]
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
  · intro i a b
    have hH := stokesHMat_consistent hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ hG₁ hG₂
    have hK_cons :
        (poissonDerivOpL a p₁ hp₁t (stokesHMat hp₁ hp₁t fLp₁ GLp₁ b i) :
          Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
        (poissonDerivOpL a p₂ hp₂t (stokesHMat hp₂ hp₂t fLp₂ GLp₂ b i) : Half3 → ℂ) := by
      filter_upwards [coeFn_poissonDerivOpL a hp₁t (stokesHMat hp₁ hp₁t fLp₁ GLp₁ b i),
        coeFn_poissonDerivOpL a hp₂t (stokesHMat hp₂ hp₂t fLp₂ GLp₂ b i),
        poissonDerivOpRaw_congr_ae a (hH b i)] with y h1 h2 h3
      rw [h1, h2, h3]
    have hhalf_cons (c d : Fin 3) :
        ((if c = 0 then (2 : ℂ)⁻¹ • stokesHMat hp₁ hp₁t fLp₁ GLp₁ d i else 0 :
            Lp ℂ p₁ (volume.restrict halfSpaceSet)) : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
          ((if c = 0 then (2 : ℂ)⁻¹ • stokesHMat hp₂ hp₂t fLp₂ GLp₂ d i else 0 :
            Lp ℂ p₂ (volume.restrict halfSpaceSet)) : Half3 → ℂ) := by
      by_cases hc : c = 0
      · simp only [hc, ite_true]
        filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (stokesHMat hp₁ hp₁t fLp₁ GLp₁ d i),
          Lp.coeFn_smul (2 : ℂ)⁻¹ (stokesHMat hp₂ hp₂t fLp₂ GLp₂ d i), hH d i] with y h1 h2 h3
        rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3]
      · simp only [hc, ite_false]
        filter_upwards [Lp.coeFn_zero ℂ p₁ (volume.restrict halfSpaceSet),
          Lp.coeFn_zero ℂ p₂ (volume.restrict halfSpaceSet)] with y h1 h2
        rw [h1, h2]
    let da₁ := if a = 0 then (2 : ℂ)⁻¹ • stokesHMat hp₁ hp₁t fLp₁ GLp₁ b i else 0
    let da₂ := if a = 0 then (2 : ℂ)⁻¹ • stokesHMat hp₂ hp₂t fLp₂ GLp₂ b i else 0
    let db₁ := if b = 0 then (2 : ℂ)⁻¹ • stokesHMat hp₁ hp₁t fLp₁ GLp₁ a i else 0
    let db₂ := if b = 0 then (2 : ℂ)⁻¹ • stokesHMat hp₂ hp₂t fLp₂ GLp₂ a i else 0
    let o₁ := stokesOddHess hp₁ hp₁t fLp₁ GLp₁ i a b
    let o₂ := stokesOddHess hp₂ hp₂t fLp₂ GLp₂ i a b
    let k₁ := poissonDerivOpL a p₁ hp₁t (stokesHMat hp₁ hp₁t fLp₁ GLp₁ b i)
    let k₂ := poissonDerivOpL a p₂ hp₂t (stokesHMat hp₂ hp₂t fLp₂ GLp₂ b i)
    filter_upwards [Lp.coeFn_add (o₁ + da₁ + db₁) k₁, Lp.coeFn_add (o₂ + da₂ + db₂) k₂,
      Lp.coeFn_add (o₁ + da₁) db₁, Lp.coeFn_add (o₂ + da₂) db₂,
      Lp.coeFn_add o₁ da₁, Lp.coeFn_add o₂ da₂,
      stokesOddHess_consistent hp₁ hp₁t hp₂ hp₂t hf₁ hf₂ hG₁ hG₂ i a b,
      hhalf_cons a b, hhalf_cons b a, hK_cons] with y h1 h2 h3 h4 h5 h6 ho ha hb hk
    dsimp only [stokesHalfSpaceHess]
    rw [h1, h2, Pi.add_apply, Pi.add_apply, h3, h4, Pi.add_apply, Pi.add_apply,
      h5, h6, Pi.add_apply, Pi.add_apply, ho, ha, hb, hk]

end StokesHalfSpaceOps

end PaperLib.Analysis.StokesOseenExterior
