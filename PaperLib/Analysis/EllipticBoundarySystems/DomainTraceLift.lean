/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainTraceBound
public import PaperLib.Analysis.EllipticBoundarySystems.HalfSpaceLift

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.Localization
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Basic
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bounded $H^{1/2}(\partial\Omega) \to W^{1,2}(\Omega)$ Trace Right-Inverse on Lipschitz Domains

This file lifts the flat half-space fractional trace right-inverse
(`TauCeti.PDE.exists_halfSpace_trace_rightInverse`) to any bounded Lipschitz domain
`Ω ⊆ WithLp 2 (ℝ × E)` (with `1 ≤ finrank ℝ E`) via a finite smooth partition of unity
adapted to Lipschitz boundary charts.

## Main results

* `TauCeti.PDE.exists_frontierTrace_rightInverse`: there exist `C > 0` and a lifting map
  `lift : Lp ℝ 2 σ → W1p volume Ω 2` such that for every `g ∈ L^2(∂Ω, σ)` with finite
  $H^{1/2}$ Gagliardo seminorm, `W1p.frontierTrace ... (lift g) = g` and
  `‖lift g‖ ≤ C * (‖g‖ + [g]_{H^{1/2}(∂Ω)})`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal

section DomainTraceLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- On a Lipschitz boundary chart, the boundary parametrization `y ↦ e.symm (φ y, y)` pushes
tangential Lebesgue measure restricted to the chart domain forward to at most surface measure on
`frontier Ω`. -/
private theorem map_boundaryParametrization_volume_restrict_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b) :
    ((volume : Measure E).restrict
        (normalGraphEmbedding φ ⁻¹' normalCylinder a b)).map
        (fun y ↦ e.symm (normalGraphEmbedding φ y)) ≤
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))) := by
  let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  let Ψ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
  have hΨm : Measurable Ψ := h.lipschitzWith_boundaryParametrization.continuous.measurable
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [Measure.map_apply hΨm hS, Measure.restrict_apply (hΨm hS), Measure.restrict_apply hS]
  calc
    (volume : Measure E) (Ψ ⁻¹' S ∩ V)
        ≤ (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
            (normalGraphEmbedding φ '' (Ψ ⁻¹' S ∩ V)) :=
          TauCeti.volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image φ _
    _ = (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
          (e.symm '' (normalGraphEmbedding φ '' (Ψ ⁻¹' S ∩ V))) :=
          (e.symm.isometry.euclideanHausdorffMeasure_image _).symm
    _ = (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))) (Ψ '' (Ψ ⁻¹' S ∩ V)) := by
          rw [image_image]
    _ ≤ (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E)))
          (S ∩ frontier (Ω : Set (WithLp 2 (ℝ × E)))) := by
          refine measure_mono ?_
          rintro x ⟨y, ⟨hyS, hyV⟩, rfl⟩
          have hyImg : Ψ y ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩
              e ⁻¹' normalCylinder a b := by
            rw [← h.image_boundaryParametrization]
            exact ⟨y, hyV, rfl⟩
          exact ⟨hyS, hyImg.1⟩

/-- Product pushforward domination for the boundary parametrization of a Lipschitz chart. -/
private theorem prod_map_boundaryParametrization_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L₀ L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L₀)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b) :
    let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
    let Ψ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
    let σ : Measure (WithLp 2 (ℝ × E)) :=
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))
    (((volume : Measure E).restrict V).prod ((volume : Measure E).restrict V)).map
        (Prod.map Ψ Ψ) ≤ σ.prod σ := by
  intro V Ψ σ
  have hΨm : Measurable Ψ := h.lipschitzWith_boundaryParametrization.continuous.measurable
  have hV_sub : V ⊆ ball (0 : E) b := fun y hy ↦ by
    rw [mem_preimage, mem_normalCylinder, normalGraphEmbedding_snd] at hy
    exact mem_ball_zero_iff.mpr hy.2.2
  have _ : IsFiniteMeasure ((volume : Measure E).restrict V) :=
    isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono hV_sub) measure_ball_lt_top).ne
  have _ : IsFiniteMeasure σ :=
    isFiniteMeasure_restrict.mpr (frontier_surfaceMeasure_lt_top hΩ hb).ne
  have hle : ((volume : Measure E).restrict V).map Ψ ≤ σ :=
    map_boundaryParametrization_volume_restrict_le h
  rw [← Measure.map_prod_map _ _ hΨm hΨm]
  exact Measure.prod_mono hle hle

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On a Lipschitz boundary chart, every point `x` of the frontier inside the chart cylinder is
recovered by applying the boundary parametrization to its tangential coordinate `(e x).snd`. -/
private theorem boundaryParametrization_snd_eq_self
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {x : WithLp 2 (ℝ × E)}
    (hx : x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b) :
    e.symm (normalGraphEmbedding φ (e x).snd) = x ∧
      (e x).snd ∈ normalGraphEmbedding φ ⁻¹' normalCylinder a b := by
  rw [← h.image_boundaryParametrization] at hx
  obtain ⟨y, hyV, rfl⟩ := hx
  have hsnd : (e (e.symm (normalGraphEmbedding φ y))).snd = y := by
    rw [e.apply_symm_apply, normalGraphEmbedding_snd]
  exact ⟨by rw [hsnd], by rwa [hsnd]⟩

/-- The graph trace on a Lipschitz epigraph commutes with multiplication by a smooth function with
globally bounded value and gradient. -/
private theorem normalEpigraphTrace_contDiffSMul_ae
    {φ : C(E, ℝ)} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {f : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hf : ContDiff ℝ ∞ f) (hM : 0 ≤ M)
    (hfM : ∀ x, |f x| ≤ M) (hfgM : ∀ x, ‖∇ f x‖ ≤ M)
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) 2) :
    W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ
        (W1p.contDiffSMul f hf hM (fun x _ ↦ hfM x) (fun x _ ↦ hfgM x) w) =ᵐ[volume]
      fun y ↦ f (normalGraphEmbedding φ y) *
        W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ w y := by
  let b : E → ℝ := fun y ↦ f (normalGraphEmbedding φ y)
  have hb_cont : Continuous b := hf.continuous.comp hφ.normalGraphEmbedding.continuous
  have hb : MemLp b ∞ (volume : Measure E) :=
    memLp_top_of_bound hb_cont.aestronglyMeasurable M
      (ae_of_all _ fun y ↦ (Real.norm_eq_abs _).trans_le (hfM _))
  let T : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL (volume : Measure E) ∞ 2 2 (hb.toLp b)
  have hT (g : Lp ℝ 2 (volume : Measure E)) : T g =ᵐ[volume] fun y ↦ b y * g y := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) (hb.toLp b) g,
      hb.coeFn_toLp] with y hy hby
    simpa only [T, ContinuousLinearMap.holderL_apply_apply, hby,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hy
  let Q : W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2 →L[ℝ]
      W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalEpigraph φ) 2 :=
    (W1p.normalEpigraphEquivL hφ).symm.toContinuousLinearMap.comp (W1p.restrictL le_top)
  have hQ_surj : Function.Surjective Q := fun u ↦ by
    refine ⟨W1p.extendByReflectionL 0 (W1p.normalEpigraphEquivL hφ u), ?_⟩
    simp only [Q, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      W1p.restrictL_extendByReflectionL, ContinuousLinearEquiv.symm_apply_apply]
  have hdense :
      DenseRange (fun χ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) ↦
        Q (W1p.ofTestFunctionₗ volume ⊤ 2 χ)) :=
    hQ_surj.denseRange.comp
      (W1p.denseRange_ofTestFunctionₗ_top (mu := volume) (p := 2) ENNReal.ofNat_ne_top)
      Q.continuous
  let Φ := graphFlattening φ φ.continuous
  have heq :
      W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ
        (W1p.contDiffSMul f hf hM (fun x _ ↦ hfM x) (fun x _ ↦ hfgM x) w) =
      T (W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ w) := by
    refine hdense.induction_on w (isClosed_eq ?_ ?_) fun χ ↦ ?_
    · exact ((W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top hφ).continuous.comp
        (W1p.contDiffSMulL (p := 2) f hf hM (fun x _ ↦ hfM x)
          (fun x _ ↦ hfgM x)).continuous).congr
        fun v ↦ congrArg _ (W1p.contDiffSMulL_apply hf hM _ _ v)
    · exact T.continuous.comp
        (W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top hφ).continuous
    let u₀ := Q (W1p.ofTestFunctionₗ volume ⊤ 2 χ)
    have hval_res :
        W1p.value (W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
          (W1p.ofTestFunctionₗ volume ⊤ 2 χ))
          =ᵐ[volume.restrict (normalHalfSpace (E := E) 0)]
        (χ : WithLp 2 (ℝ × E) → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae le_top χ
    have hmp := (measurePreserving_graphFlattening φ φ.continuous).quasiMeasurePreserving.ae
      ((ae_restrict_iff' (normalHalfSpace (E := E) 0).isOpen.measurableSet).1 hval_res)
    have hu₀ :
        W1p.value u₀ =ᵐ[volume.restrict (normalEpigraph φ)]
          fun x ↦ (χ : WithLp 2 (ℝ × E) → ℝ) (Φ x) := by
      filter_upwards [W1p.value_normalEpigraphEquivL_symm_ae hφ
          (W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
            (W1p.ofTestFunctionₗ volume ⊤ 2 χ)),
        ae_restrict_of_ae hmp,
        ae_restrict_mem (normalEpigraph φ).isOpen.measurableSet] with x hx1 hx2 hxE
      have hΦx : Φ x ∈ (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
        simpa [Φ] using hxE
      exact hx1.trans (hx2 hΦx)
    have hu₁ :
        W1p.value (W1p.contDiffSMul f hf hM (fun x _ ↦ hfM x) (fun x _ ↦ hfgM x) u₀)
          =ᵐ[volume.restrict (normalEpigraph φ)]
        fun x ↦ f x * (χ : WithLp 2 (ℝ × E) → ℝ) (Φ x) := by
      filter_upwards [W1p.value_contDiffSMul_ae hf hM (fun x _ ↦ hfM x) (fun x _ ↦ hfgM x) u₀,
        hu₀] with x hx1 hx2
      rw [hx1, hx2, smul_eq_mul]
    have htr₀ := W1p.normalEpigraphTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top hφ
      (χ.continuous.comp Φ.continuous).continuousOn hu₀
    have htr₁ := W1p.normalEpigraphTrace_apply_ae_of_continuousOn ENNReal.ofNat_ne_top hφ
      (hf.continuous.mul (χ.continuous.comp Φ.continuous)).continuousOn hu₁
    refine Lp.ext ?_
    filter_upwards [htr₁, hT (W1p.normalEpigraphTrace ENNReal.ofNat_ne_top hφ u₀), htr₀]
      with y hy1 hyT hy0
    rw [hy1, hyT, hy0]
    rfl
  exact (Filter.EventuallyEq.of_eq
    (congrArg (fun g : Lp ℝ 2 (volume : Measure E) ↦ (g : E → ℝ)) heq)).trans (hT _)

/-- Pullback of `g ∈ L²(∂Ω, σ)` multiplied by a chart cutoff `ψ` to an `L²(E)` function
supported inside `normalGraphEmbedding φ ⁻¹' normalCylinder a b`. -/
private theorem pullback_chart_memLp
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψM : ∀ x, |ψ x| ≤ M)
    (g : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
    let Ψ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
    let g_fun : WithLp 2 (ℝ × E) → ℝ := (Lp.aestronglyMeasurable g).mk g
    let h_fun : E → ℝ := V.indicator (fun y ↦ ψ (Ψ y) * g_fun (Ψ y))
    MemLp h_fun 2 (volume : Measure E) ∧
      ∫⁻ y, ENNReal.ofReal (h_fun y ^ 2) ∂(volume : Measure E) ≤
        ENNReal.ofReal ((M * ‖g‖) ^ 2) := by
  intro V Ψ g_fun h_fun
  let σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have hΨ_cont : Continuous Ψ := h.lipschitzWith_boundaryParametrization.continuous
  have hΨ_meas : Measurable Ψ := hΨ_cont.measurable
  have hV_meas : MeasurableSet V := h.measurableSet_normalGraphEmbedding_preimage_normalCylinder
  have hg_smeas : StronglyMeasurable g_fun := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
  have hg_ae : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] g_fun :=
    (Lp.aestronglyMeasurable g).ae_eq_mk
  have hh_smeas : StronglyMeasurable h_fun :=
    ((hψ.continuous.comp hΨ_cont).stronglyMeasurable.mul
      (hg_smeas.comp_measurable hΨ_meas)).indicator hV_meas
  have hint_le :
      ∫⁻ y, ENNReal.ofReal (h_fun y ^ 2) ∂(volume : Measure E) ≤
        ENNReal.ofReal ((M * ‖g‖) ^ 2) := by
    have hpt :
        ∀ y : E,
          ENNReal.ofReal (h_fun y ^ 2) ≤
            V.indicator
              (fun y ↦ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (g_fun (Ψ y) ^ 2)) y := by
      intro y
      by_cases hy : y ∈ V
      · simp only [h_fun, indicator_of_mem hy, mul_pow]
        rw [← ENNReal.ofReal_mul (sq_nonneg M)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        have h1 : |ψ (Ψ y)| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hψM (Ψ y)) 2
        simpa [sq_abs] using h1
      · simp [h_fun, indicator_of_notMem hy]
    have hg_sq_meas : Measurable (fun x : WithLp 2 (ℝ × E) ↦ ENNReal.ofReal (g_fun x ^ 2)) :=
      (hg_smeas.measurable.pow_const 2).ennreal_ofReal
    calc
      ∫⁻ y, ENNReal.ofReal (h_fun y ^ 2) ∂(volume : Measure E)
          ≤ ∫⁻ y, V.indicator
              (fun y ↦ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (g_fun (Ψ y) ^ 2)) y
              ∂(volume : Measure E) := lintegral_mono hpt
      _ = ∫⁻ y in V, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (g_fun (Ψ y) ^ 2)
            ∂(volume : Measure E) := lintegral_indicator hV_meas _
      _ = ENNReal.ofReal (M ^ 2) *
            ∫⁻ y in V, ENNReal.ofReal (g_fun (Ψ y) ^ 2) ∂(volume : Measure E) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (M ^ 2) *
            ∫⁻ x, ENNReal.ofReal (g_fun x ^ 2)
              ∂(((volume : Measure E).restrict V).map Ψ) := by
            rw [lintegral_map hg_sq_meas hΨ_meas]
      _ ≤ ENNReal.ofReal (M ^ 2) * ∫⁻ x, ENNReal.ofReal (g_fun x ^ 2) ∂σ :=
            mul_le_mul_right (lintegral_mono'
              (map_boundaryParametrization_volume_restrict_le h) le_rfl) _
      _ = ENNReal.ofReal (M ^ 2) * ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂σ := by
            congr 1
            refine lintegral_congr_ae (hg_ae.symm.mono fun x hx ↦ ?_)
            simp only [hx, Real.norm_eq_abs, sq_abs]
      _ = ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖g‖ ^ 2) := by
            rw [ofReal_norm_sq_eq_lintegral g]
      _ = ENNReal.ofReal ((M * ‖g‖) ^ 2) := by
            rw [← ENNReal.ofReal_mul (sq_nonneg M), mul_pow]
  have hmem : MemLp h_fun 2 (volume : Measure E) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_eLpNorm' (by norm_num) ENNReal.ofNat_ne_top hh_smeas.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have hsq_eq :
        (∫⁻ y, ‖h_fun y‖ₑ ^ (2 : ℝ) ∂(volume : Measure E)) =
          ∫⁻ y, ENNReal.ofReal (h_fun y ^ 2) ∂(volume : Measure E) := by
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs]
    rw [ENNReal.toReal_ofNat, hsq_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt hint_le ENNReal.ofReal_lt_top).ne
  exact ⟨hmem, hint_le⟩

/-- Diagonal first subterm (factor `ψ(Ψ y₁) (g(Ψ y₁) - g(Ψ y₂))`) in the chart pullback
Gagliardo estimate. -/
private theorem pullback_chart_diag_first_le
    {Ω : Opens (WithLp 2 (ℝ × E))} {L₀ L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L₀)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {M : ℝ}
    (g : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    let n : ℕ := finrank ℝ E
    let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
    let Ψ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
    let σ : Measure (WithLp 2 (ℝ × E)) :=
      (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))
    let g_fun : WithLp 2 (ℝ × E) → ℝ := (Lp.aestronglyMeasurable g).mk g
    ∫⁻ w in V ×ˢ V,
        ENNReal.ofReal (2 * M ^ 2 * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 /
          ‖w.1 - w.2‖ ^ (n + 1))
        ∂((volume : Measure E).prod volume) ≤
      ENNReal.ofReal (2 * M ^ 2 * ((L : ℝ) + 1) ^ (n + 1)) *
        gagliardoSeminorm n (1 / 2) 2 univ σ g ^ (2 : ℝ) := by
  intro n V Ψ σ g_fun
  have hΨ_meas : Measurable Ψ := h.lipschitzWith_boundaryParametrization.continuous.measurable
  have hg_meas : Measurable g_fun := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hg_ae : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] g_fun :=
    (Lp.aestronglyMeasurable g).ae_eq_mk
  have _ : IsFiniteMeasure σ :=
    isFiniteMeasure_restrict.mpr (frontier_surfaceMeasure_lt_top hΩ hb).ne
  have hpt (w : E × E) :
      ENNReal.ofReal (2 * M ^ 2 * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 /
          ‖w.1 - w.2‖ ^ (n + 1)) ≤
        ENNReal.ofReal (2 * M ^ 2 * ((L : ℝ) + 1) ^ (n + 1)) *
          ENNReal.ofReal ((g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 /
            ‖Ψ w.1 - Ψ w.2‖ ^ (n + 1)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases heq : w.1 = w.2
    · simp [heq]
    · have hw_pos : 0 < ‖w.1 - w.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hΨ_inj : Ψ w.1 ≠ Ψ w.2 := fun he ↦ heq <| by
        have := congrArg (fun x ↦ (e x).snd) he
        simpa [Ψ, normalGraphEmbedding_snd] using this
      have hΨ_pos : 0 < ‖Ψ w.1 - Ψ w.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hΨ_inj)
      have hlip : ‖Ψ w.1 - Ψ w.2‖ ≤ ((L : ℝ) + 1) * ‖w.1 - w.2‖ := by
        simpa [dist_eq_norm, NNReal.coe_add, NNReal.coe_one] using
          h.lipschitzWith_boundaryParametrization.dist_le_mul w.1 w.2
      have hpow :
          ‖Ψ w.1 - Ψ w.2‖ ^ (n + 1) ≤
            ((L : ℝ) + 1) ^ (n + 1) * ‖w.1 - w.2‖ ^ (n + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hlip (n + 1)
      have hdiv :
          (1 : ℝ) / ‖w.1 - w.2‖ ^ (n + 1) ≤
            ((L : ℝ) + 1) ^ (n + 1) / ‖Ψ w.1 - Ψ w.2‖ ^ (n + 1) := by
        rw [div_le_div_iff₀ (pow_pos hw_pos _) (pow_pos hΨ_pos _), one_mul]
        exact hpow
      have hmul := mul_le_mul_of_nonneg_left hdiv
        (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M ^ 2)
          (sq_nonneg (g_fun (Ψ w.1) - g_fun (Ψ w.2))))
      linarith [show 2 * M ^ 2 * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 *
            (1 / ‖w.1 - w.2‖ ^ (n + 1)) =
          2 * M ^ 2 * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1) by ring,
        show 2 * M ^ 2 * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 *
            (((L : ℝ) + 1) ^ (n + 1) / ‖Ψ w.1 - Ψ w.2‖ ^ (n + 1)) =
          2 * M ^ 2 * ((L : ℝ) + 1) ^ (n + 1) *
            ((g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 / ‖Ψ w.1 - Ψ w.2‖ ^ (n + 1)) by ring]
  let F : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal ((g_fun z.1 - g_fun z.2) ^ 2 / ‖z.1 - z.2‖ ^ (n + 1))
  have hF_meas : Measurable F := by
    have h1 : Measurable (fun z : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ g_fun z.1) :=
      hg_meas.comp measurable_fst
    have h2 : Measurable (fun z : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ g_fun z.2) :=
      hg_meas.comp measurable_snd
    have hd : Measurable
        (fun z : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E) ↦ ‖z.1 - z.2‖ ^ (n + 1)) :=
      (((continuous_fst.sub continuous_snd).norm).pow (n + 1)).measurable
    exact (((h1.sub h2).pow_const 2).div hd).ennreal_ofReal
  calc
    ∫⁻ w in V ×ˢ V,
        ENNReal.ofReal (2 * M ^ 2 * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 /
          ‖w.1 - w.2‖ ^ (n + 1))
        ∂((volume : Measure E).prod volume)
        ≤ ∫⁻ w in V ×ˢ V,
            ENNReal.ofReal (2 * M ^ 2 * ((L : ℝ) + 1) ^ (n + 1)) * F (Prod.map Ψ Ψ w)
            ∂((volume : Measure E).prod volume) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 * M ^ 2 * ((L : ℝ) + 1) ^ (n + 1)) *
          ∫⁻ w, F (Prod.map Ψ Ψ w)
            ∂(((volume : Measure E).restrict V).prod ((volume : Measure E).restrict V)) := by
          rw [← Measure.prod_restrict, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 * M ^ 2 * ((L : ℝ) + 1) ^ (n + 1)) *
          ∫⁻ z, F z
            ∂((((volume : Measure E).restrict V).prod ((volume : Measure E).restrict V)).map
              (Prod.map Ψ Ψ)) := by
          rw [lintegral_map hF_meas (hΨ_meas.prodMap hΨ_meas)]
    _ ≤ ENNReal.ofReal (2 * M ^ 2 * ((L : ℝ) + 1) ^ (n + 1)) * ∫⁻ z, F z ∂(σ.prod σ) :=
          mul_le_mul_right
            (lintegral_mono' (prod_map_boundaryParametrization_le hΩ hb h) le_rfl) _
    _ = ENNReal.ofReal (2 * M ^ 2 * ((L : ℝ) + 1) ^ (n + 1)) *
          gagliardoSeminorm n (1 / 2) 2 univ σ g ^ (2 : ℝ) := by
          rw [gagliardoSeminorm_half_sq_eq]
          congr 1
          refine lintegral_congr_ae ?_
          filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := σ) (ν := σ)).ae hg_ae,
            (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := σ)).ae hg_ae] with z hz1 hz2
          simp only [F, hz1, hz2]

/-- Diagonal second subterm (factor `(ψ(Ψ y₁) - ψ(Ψ y₂)) g(Ψ y₂)`) in the chart pullback
Gagliardo estimate. -/
private theorem pullback_chart_diag_second_le
    (hE : 1 ≤ finrank ℝ E)
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (g : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))))) :
    let n : ℕ := finrank ℝ E
    let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
    let Ψ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
    let g_fun : WithLp 2 (ℝ × E) → ℝ := (Lp.aestronglyMeasurable g).mk g
    let R : ℝ := max (2 * b) 1
    ∫⁻ w in V ×ˢ V,
        ENNReal.ofReal (2 * (ψ (Ψ w.1) - ψ (Ψ w.2)) ^ 2 * g_fun (Ψ w.2) ^ 2 /
          ‖w.1 - w.2‖ ^ (n + 1))
        ∂((volume : Measure E).prod volume) ≤
      ENNReal.ofReal (2 * (M * ((L : ℝ) + 1)) ^ 2 * ((2 : ℝ) ^ n * R)) *
        (volume : Measure E) (ball 0 1) * ENNReal.ofReal (‖g‖ ^ 2) := by
  intro n V Ψ g_fun R
  let σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΨ_meas : Measurable Ψ := h.lipschitzWith_boundaryParametrization.continuous.measurable
  have hg_meas : Measurable g_fun := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hg_ae : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] g_fun :=
    (Lp.aestronglyMeasurable g).ae_eq_mk
  have hψ_lip (x₁ x₂ : WithLp 2 (ℝ × E)) :
      |ψ x₁ - ψ x₂| ≤ M * ‖x₁ - x₂‖ := by
    have hdiff : ∀ x ∈ (univ : Set (WithLp 2 (ℝ × E))),
        DifferentiableAt ℝ ψ x := fun x _ ↦
      (hψ.differentiable (by simp)).differentiableAt
    have hbd : ∀ x ∈ (univ : Set (WithLp 2 (ℝ × E))),
        ‖fderiv ℝ ψ x‖ ≤ M := fun x _ ↦ by
      have heq : ‖∇ ψ x‖ = ‖fderiv ℝ ψ x‖ := by
        rw [_root_.gradient, LinearIsometryEquiv.norm_map]
      rw [← heq]
      exact hgM x
    simpa [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (mem_univ x₂) (mem_univ x₁)
  let K0 : ℝ := 2 * (M * ((L : ℝ) + 1)) ^ 2
  let ker : E × E → ℝ≥0∞ := fun w ↦
    if 0 < ‖w.1 - w.2‖ ∧ ‖w.1 - w.2‖ ≤ R then
      ENNReal.ofReal (‖w.1 - w.2‖ ^ (1 - (n : ℝ)))
    else 0
  have hker_meas : Measurable ker := by
    have hs : MeasurableSet {w : E × E | 0 < ‖w.1 - w.2‖ ∧ ‖w.1 - w.2‖ ≤ R} :=
      (isOpen_lt continuous_const (continuous_fst.sub continuous_snd).norm).measurableSet.inter
        (isClosed_le (continuous_fst.sub continuous_snd).norm continuous_const).measurableSet
    have hf : Measurable (fun w : E × E ↦ ENNReal.ofReal (‖w.1 - w.2‖ ^ (1 - (n : ℝ)))) :=
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const _).ennreal_ofReal
    exact hf.ite hs measurable_const
  have hV_ball (y : E) (hy : y ∈ V) : ‖y‖ < b := by
    rw [mem_preimage, mem_normalCylinder, normalGraphEmbedding_snd] at hy
    exact hy.2.2
  have hpt (w : E × E) (hw : w ∈ V ×ˢ V) :
      ENNReal.ofReal (2 * (ψ (Ψ w.1) - ψ (Ψ w.2)) ^ 2 * g_fun (Ψ w.2) ^ 2 /
          ‖w.1 - w.2‖ ^ (n + 1)) ≤
        ENNReal.ofReal K0 * ENNReal.ofReal (g_fun (Ψ w.2) ^ 2) * ker w := by
    by_cases heq : w.1 = w.2
    · simp [heq]
    · have hw_pos : 0 < ‖w.1 - w.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hw_le_R : ‖w.1 - w.2‖ ≤ R := by
        have h1 : ‖w.1 - w.2‖ ≤ ‖w.1‖ + ‖w.2‖ := norm_sub_le _ _
        have h2 : ‖w.1‖ < b := hV_ball w.1 hw.1
        have h3 : ‖w.2‖ < b := hV_ball w.2 hw.2
        exact (h1.trans (by linarith)).trans (le_max_left _ _)
      have hker_val : ker w = ENNReal.ofReal (‖w.1 - w.2‖ ^ (1 - (n : ℝ))) := by
        simp [ker, hw_pos, hw_le_R]
      rw [hker_val, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hlip_ψ : |ψ (Ψ w.1) - ψ (Ψ w.2)| ≤ M * ((L : ℝ) + 1) * ‖w.1 - w.2‖ := by
        have h1 := hψ_lip (Ψ w.1) (Ψ w.2)
        have h2 : ‖Ψ w.1 - Ψ w.2‖ ≤ ((L : ℝ) + 1) * ‖w.1 - w.2‖ := by
          simpa [dist_eq_norm, NNReal.coe_add, NNReal.coe_one] using
            h.lipschitzWith_boundaryParametrization.dist_le_mul w.1 w.2
        calc
          |ψ (Ψ w.1) - ψ (Ψ w.2)| ≤ M * ‖Ψ w.1 - Ψ w.2‖ := h1
          _ ≤ M * (((L : ℝ) + 1) * ‖w.1 - w.2‖) := mul_le_mul_of_nonneg_left h2 hM
          _ = M * ((L : ℝ) + 1) * ‖w.1 - w.2‖ := (mul_assoc _ _ _).symm
      have hsq : (ψ (Ψ w.1) - ψ (Ψ w.2)) ^ 2 ≤
          (M * ((L : ℝ) + 1)) ^ 2 * ‖w.1 - w.2‖ ^ 2 := by
        rw [← mul_pow, ← sq_abs (ψ (Ψ w.1) - ψ (Ψ w.2))]
        exact pow_le_pow_left₀ (abs_nonneg _) hlip_ψ 2
      have hrpow :
          ‖w.1 - w.2‖ ^ 2 / ‖w.1 - w.2‖ ^ (n + 1) = ‖w.1 - w.2‖ ^ (1 - (n : ℝ)) := by
        rw [← Real.rpow_natCast ‖w.1 - w.2‖ 2, ← Real.rpow_natCast ‖w.1 - w.2‖ (n + 1),
          ← Real.rpow_sub hw_pos]
        congr 1; push_cast; ring
      calc
        2 * (ψ (Ψ w.1) - ψ (Ψ w.2)) ^ 2 * g_fun (Ψ w.2) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1)
            ≤ 2 * ((M * ((L : ℝ) + 1)) ^ 2 * ‖w.1 - w.2‖ ^ 2) * g_fun (Ψ w.2) ^ 2 /
                ‖w.1 - w.2‖ ^ (n + 1) := by
              gcongr
        _ = K0 * g_fun (Ψ w.2) ^ 2 * (‖w.1 - w.2‖ ^ 2 / ‖w.1 - w.2‖ ^ (n + 1)) := by
              dsimp only [K0]; ring
        _ = K0 * g_fun (Ψ w.2) ^ 2 * ‖w.1 - w.2‖ ^ (1 - (n : ℝ)) := by rw [hrpow]
  have hinner (y₂ : E) :
      ∫⁻ y₁ in V, ker (y₁, y₂) ∂(volume : Measure E) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n * R) * (volume : Measure E) (ball 0 1) := by
    let S : Set E := {h : E | 0 < ‖h‖ ∧ ‖h‖ ≤ R}
    have hS_meas : MeasurableSet S :=
      (isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet
    calc
      ∫⁻ y₁ in V, ker (y₁, y₂) ∂(volume : Measure E)
          ≤ ∫⁻ y₁, ker (y₁, y₂) ∂(volume : Measure E) :=
            setLIntegral_le_lintegral V _
      _ = ∫⁻ y₁,
            S.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (1 - (n : ℝ)))) (y₁ + (-y₂))
            ∂(volume : Measure E) := by
            refine lintegral_congr fun y₁ ↦ ?_
            simp only [ker, S, ← sub_eq_add_neg, Set.indicator, Set.mem_ofPred_eq]
      _ = ∫⁻ z, S.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (1 - (n : ℝ)))) z
            ∂(volume : Measure E) :=
            lintegral_add_right_eq_self
              (fun z : E ↦
                S.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (1 - (n : ℝ)))) z) (-y₂)
      _ = ∫⁻ z in S, ENNReal.ofReal (‖z‖ ^ (1 - (n : ℝ))) ∂(volume : Measure E) :=
            lintegral_indicator hS_meas _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * R) * (volume : Measure E) (ball 0 1) :=
            lintegral_norm_rpow_one_sub_dim_le hE hR_pos
  have hprod_meas :
      Measurable (fun w : E × E ↦
        ENNReal.ofReal K0 * ENNReal.ofReal (g_fun (Ψ w.2) ^ 2) * ker w) :=
    (measurable_const.mul
      (((hg_meas.comp hΨ_meas).comp measurable_snd).pow_const 2).ennreal_ofReal).mul hker_meas
  have houter :
      ∫⁻ y₂ in V, ENNReal.ofReal (g_fun (Ψ y₂) ^ 2) ∂(volume : Measure E) ≤
        ENNReal.ofReal (‖g‖ ^ 2) := by
    have hg_sq_meas : Measurable (fun x : WithLp 2 (ℝ × E) ↦ ENNReal.ofReal (g_fun x ^ 2)) :=
      (hg_meas.pow_const 2).ennreal_ofReal
    calc
      ∫⁻ y₂ in V, ENNReal.ofReal (g_fun (Ψ y₂) ^ 2) ∂(volume : Measure E)
          = ∫⁻ x, ENNReal.ofReal (g_fun x ^ 2)
              ∂(((volume : Measure E).restrict V).map Ψ) := by
            rw [lintegral_map hg_sq_meas hΨ_meas]
      _ ≤ ∫⁻ x, ENNReal.ofReal (g_fun x ^ 2) ∂σ :=
            lintegral_mono' (map_boundaryParametrization_volume_restrict_le h) le_rfl
      _ = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂σ := by
            refine lintegral_congr_ae (hg_ae.symm.mono fun x hx ↦ ?_)
            simp only [hx, Real.norm_eq_abs, sq_abs]
      _ = ENNReal.ofReal (‖g‖ ^ 2) := (ofReal_norm_sq_eq_lintegral g).symm
  have hVV_meas : MeasurableSet (V ×ˢ V) :=
    h.measurableSet_normalGraphEmbedding_preimage_normalCylinder.prod
      h.measurableSet_normalGraphEmbedding_preimage_normalCylinder
  have hconst_ne_top :
      ENNReal.ofReal K0 *
        (ENNReal.ofReal ((2 : ℝ) ^ n * R) * (volume : Measure E) (ball 0 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
  calc
    ∫⁻ w in V ×ˢ V,
        ENNReal.ofReal (2 * (ψ (Ψ w.1) - ψ (Ψ w.2)) ^ 2 * g_fun (Ψ w.2) ^ 2 /
          ‖w.1 - w.2‖ ^ (n + 1))
        ∂((volume : Measure E).prod volume)
        ≤ ∫⁻ w in V ×ˢ V,
            ENNReal.ofReal K0 * ENNReal.ofReal (g_fun (Ψ w.2) ^ 2) * ker w
            ∂((volume : Measure E).prod volume) := setLIntegral_mono' hVV_meas hpt
    _ = ∫⁻ y₂ in V, ∫⁻ y₁ in V,
          ENNReal.ofReal K0 * ENNReal.ofReal (g_fun (Ψ y₂) ^ 2) * ker (y₁, y₂)
          ∂(volume : Measure E) ∂(volume : Measure E) := by
          rw [← Measure.prod_restrict]
          exact lintegral_prod_symm _ hprod_meas.aemeasurable
    _ = ∫⁻ y₂ in V,
          ENNReal.ofReal K0 * ENNReal.ofReal (g_fun (Ψ y₂) ^ 2) *
            ∫⁻ y₁ in V, ker (y₁, y₂) ∂(volume : Measure E) ∂(volume : Measure E) := by
          refine lintegral_congr fun y₂ ↦ ?_
          exact lintegral_const_mul _ (hker_meas.comp (measurable_id.prodMk measurable_const))
    _ ≤ ∫⁻ y₂ in V,
          ENNReal.ofReal K0 * ENNReal.ofReal (g_fun (Ψ y₂) ^ 2) *
            (ENNReal.ofReal ((2 : ℝ) ^ n * R) * (volume : Measure E) (ball 0 1))
          ∂(volume : Measure E) :=
          lintegral_mono fun y₂ ↦ mul_le_mul_right (hinner y₂) _
    _ = ENNReal.ofReal K0 *
          (ENNReal.ofReal ((2 : ℝ) ^ n * R) * (volume : Measure E) (ball 0 1)) *
          ∫⁻ y₂ in V, ENNReal.ofReal (g_fun (Ψ y₂) ^ 2) ∂(volume : Measure E) := by
          rw [← lintegral_const_mul' _ _ hconst_ne_top]
          refine lintegral_congr fun y₂ ↦ by ring
    _ ≤ ENNReal.ofReal K0 *
          (ENNReal.ofReal ((2 : ℝ) ^ n * R) * (volume : Measure E) (ball 0 1)) *
          ENNReal.ofReal (‖g‖ ^ 2) := mul_le_mul_right houter _
    _ = ENNReal.ofReal (2 * (M * ((L : ℝ) + 1)) ^ 2 * ((2 : ℝ) ^ n * R)) *
          (volume : Measure E) (ball 0 1) * ENNReal.ofReal (‖g‖ ^ 2) := by
          dsimp only [K0]
          rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity)]

/-- Cross-term tail bound on `K_E ×ˢ Vᶜ` for a function vanishing outside `V`, where `K_E ⊆ V`
is separated from `Vᶜ` by `δ > 0`. -/
private theorem pullback_chart_cross_le
    {K_E V : Set E} (hK_meas : MeasurableSet K_E) (hV_meas : MeasurableSet V)
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_sep : ∀ y₁ ∈ K_E, ∀ y₂ ∈ Vᶜ, δ ≤ dist y₁ y₂)
    {h_fun : E → ℝ} (hh_meas : Measurable h_fun) (hh_zero : ∀ y ∈ Vᶜ, h_fun y = 0) :
    let n : ℕ := finrank ℝ E
    ∫⁻ w in K_E ×ˢ Vᶜ,
        ENNReal.ofReal ((h_fun w.1 - h_fun w.2) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1))
        ∂((volume : Measure E).prod volume) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-1 : ℝ)) * δ ^ (-1 : ℝ)) *
        (volume : Measure E) (ball 0 1) *
        ∫⁻ y, ENNReal.ofReal (h_fun y ^ 2) ∂(volume : Measure E) := by
  intro n
  let S : Set E := {z : E | δ ≤ ‖z‖}
  have hS_meas : MeasurableSet S := (isClosed_le continuous_const continuous_norm).measurableSet
  let ker : E × E → ℝ≥0∞ := fun w ↦
    if δ ≤ ‖w.2 - w.1‖ then ENNReal.ofReal (‖w.2 - w.1‖ ^ (-((n : ℝ) + 1))) else 0
  have hker_meas : Measurable ker := by
    have hs : MeasurableSet {w : E × E | δ ≤ ‖w.2 - w.1‖} :=
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet
    have hf :
        Measurable (fun w : E × E ↦ ENNReal.ofReal (‖w.2 - w.1‖ ^ (-((n : ℝ) + 1)))) :=
      (((continuous_snd.sub continuous_fst).norm.measurable).pow_const _).ennreal_ofReal
    exact hf.ite hs measurable_const
  have hpt (w : E × E) (hw : w ∈ K_E ×ˢ Vᶜ) :
      ENNReal.ofReal ((h_fun w.1 - h_fun w.2) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1)) ≤
        ENNReal.ofReal (h_fun w.1 ^ 2) * ker w := by
    have hsep : δ ≤ ‖w.2 - w.1‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using hδ_sep w.1 hw.1 w.2 hw.2
    have hpos : 0 < ‖w.2 - w.1‖ := lt_of_lt_of_le hδ_pos hsep
    have hker_val : ker w = ENNReal.ofReal (‖w.2 - w.1‖ ^ (-((n : ℝ) + 1))) := by
      simp [ker, hsep]
    rw [hker_val, ← ENNReal.ofReal_mul (sq_nonneg _), hh_zero w.2 hw.2, sub_zero,
      norm_sub_rev w.1 w.2]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, ← Real.rpow_natCast ‖w.2 - w.1‖ (n + 1),
      Nat.cast_add, Nat.cast_one]
  have hinner (y₁ : E) :
      ∫⁻ y₂ in Vᶜ, ker (y₁, y₂) ∂(volume : Measure E) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-1 : ℝ)) * δ ^ (-1 : ℝ)) *
          (volume : Measure E) (ball 0 1) := by
    calc
      ∫⁻ y₂ in Vᶜ, ker (y₁, y₂) ∂(volume : Measure E)
          ≤ ∫⁻ y₂, ker (y₁, y₂) ∂(volume : Measure E) :=
            setLIntegral_le_lintegral Vᶜ _
      _ = ∫⁻ y₂,
            S.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + 1)))) (y₂ + (-y₁))
            ∂(volume : Measure E) := by
            refine lintegral_congr fun y₂ ↦ ?_
            simp only [ker, S, ← sub_eq_add_neg, Set.indicator, Set.mem_ofPred_eq]
      _ = ∫⁻ z, S.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + 1)))) z
            ∂(volume : Measure E) :=
            lintegral_add_right_eq_self
              (fun z : E ↦
                S.indicator (fun z ↦ ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + 1)))) z) (-y₁)
      _ = ∫⁻ z in S, ENNReal.ofReal (‖z‖ ^ (-((n : ℝ) + 1))) ∂(volume : Measure E) :=
            lintegral_indicator hS_meas _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-1 : ℝ)) * δ ^ (-1 : ℝ)) *
            (volume : Measure E) (ball 0 1) :=
            lintegral_norm_rpow_neg_ge_le (α := 1) zero_lt_one hδ_pos
  have hprod_meas :
      Measurable (fun w : E × E ↦ ENNReal.ofReal (h_fun w.1 ^ 2) * ker w) :=
    (((hh_meas.comp measurable_fst).pow_const 2).ennreal_ofReal).mul hker_meas
  calc
    ∫⁻ w in K_E ×ˢ Vᶜ,
        ENNReal.ofReal ((h_fun w.1 - h_fun w.2) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1))
        ∂((volume : Measure E).prod volume)
        ≤ ∫⁻ w in K_E ×ˢ Vᶜ, ENNReal.ofReal (h_fun w.1 ^ 2) * ker w
            ∂((volume : Measure E).prod volume) :=
          setLIntegral_mono' (hK_meas.prod hV_meas.compl) hpt
    _ = ∫⁻ y₁ in K_E, ∫⁻ y₂ in Vᶜ, ENNReal.ofReal (h_fun y₁ ^ 2) * ker (y₁, y₂)
          ∂(volume : Measure E) ∂(volume : Measure E) := by
          rw [← Measure.prod_restrict]
          exact lintegral_prod _ hprod_meas.aemeasurable
    _ = ∫⁻ y₁ in K_E, ENNReal.ofReal (h_fun y₁ ^ 2) *
          ∫⁻ y₂ in Vᶜ, ker (y₁, y₂) ∂(volume : Measure E)
          ∂(volume : Measure E) := by
          refine lintegral_congr fun y₁ ↦ ?_
          exact lintegral_const_mul _ (hker_meas.comp (measurable_const.prodMk measurable_id))
    _ ≤ ∫⁻ y₁ in K_E, ENNReal.ofReal (h_fun y₁ ^ 2) *
          (ENNReal.ofReal ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-1 : ℝ)) * δ ^ (-1 : ℝ)) *
            (volume : Measure E) (ball 0 1)) ∂(volume : Measure E) :=
          lintegral_mono fun y₁ ↦ mul_le_mul_right (hinner y₁) _
    _ = ENNReal.ofReal ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-1 : ℝ)) * δ ^ (-1 : ℝ)) *
          (volume : Measure E) (ball 0 1) *
          ∫⁻ y₁ in K_E, ENNReal.ofReal (h_fun y₁ ^ 2) ∂(volume : Measure E) := by
          rw [← lintegral_const_mul _ ((hh_meas.pow_const 2).ennreal_ofReal)]
          refine lintegral_congr fun y₁ ↦ by ring
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-1 : ℝ)) * δ ^ (-1 : ℝ)) *
          (volume : Measure E) (ball 0 1) *
          ∫⁻ y₁, ENNReal.ofReal (h_fun y₁ ^ 2) ∂(volume : Measure E) :=
          mul_le_mul_right (setLIntegral_le_lintegral K_E _) _

/-- Full $H^{1/2}$ Gagliardo pullback estimate for a single Lipschitz boundary chart and smooth
cutoff `ψ` supported in its chart cylinder. -/
private theorem pullback_chart_gagliardo_le
    (hE : 1 ≤ finrank ℝ E)
    {Ω : Opens (WithLp 2 (ℝ × E))} {L₀ L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L₀)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    let n : ℕ := finrank ℝ E
    let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
    let Ψ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
    let σ : Measure (WithLp 2 (ℝ × E)) :=
      (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))
    ∃ C_pull : ℝ, 0 < C_pull ∧
      ∀ g : Lp ℝ 2 σ,
        let g_fun : WithLp 2 (ℝ × E) → ℝ := (Lp.aestronglyMeasurable g).mk g
        let h_fun : E → ℝ := V.indicator (fun y ↦ ψ (Ψ y) * g_fun (Ψ y))
        let h_lp : Lp ℝ 2 (volume : Measure E) :=
          (pullback_chart_memLp h hψ hψM g).1.toLp h_fun
        ‖h_lp‖ ≤ M * ‖g‖ ∧
        (gagliardoSeminorm n (1 / 2) 2 univ σ g < ⊤ →
          gagliardoSeminorm n (1 / 2) 2 univ (volume : Measure E) h_lp ≤
            ENNReal.ofReal (C_pull *
              (‖g‖ + (gagliardoSeminorm n (1 / 2) 2 univ σ g).toReal))) := by
  intro n V Ψ σ
  have hV_open : IsOpen V :=
    (isOpen_normalCylinder a b).preimage h.lipschitzWith.normalGraphEmbedding.continuous
  have hV_meas : MeasurableSet V := hV_open.measurableSet
  let K_E : Set E :=
    (fun x : WithLp 2 (ℝ × E) ↦ (e x).snd) ''
      (tsupport ψ ∩ frontier (Ω : Set (WithLp 2 (ℝ × E))))
  have hK_cpt : IsCompact K_E :=
    ((isCompact_tsupport_of_subset_preimage_normalCylinder hs).inter_right isClosed_frontier).image
      ((WithLp.continuous_snd _ _ _).comp e.continuous)
  have hK_sub_V : K_E ⊆ V := by
    rintro y ⟨x, ⟨hxψ, hxF⟩, rfl⟩
    exact (boundaryParametrization_snd_eq_self h ⟨hxF, hs hxψ⟩).2
  obtain ⟨δ, hδ_pos, hδ_sep⟩ :=
    exists_pos_sep_of_isCompact_subset_isOpen hK_cpt hV_open hK_sub_V
  let R : ℝ := max (2 * b) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let volB : ℝ := ((volume : Measure E) (ball 0 1)).toReal
  have hvolB_nn : 0 ≤ volB := ENNReal.toReal_nonneg
  have hvolB_eq : (volume : Measure E) (ball 0 1) = ENNReal.ofReal volB :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let A_semi : ℝ := 2 * M ^ 2 * ((L : ℝ) + 1) ^ (n + 1)
  have h1sub : 0 < 1 - (2 : ℝ) ^ (-1 : ℝ) := by norm_num
  let A_tail : ℝ := (2 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-1 : ℝ)) * δ ^ (-1 : ℝ)
  let A_norm : ℝ :=
    2 * (M * ((L : ℝ) + 1)) ^ 2 * ((2 : ℝ) ^ n * R) * volB + 2 * A_tail * volB * M ^ 2
  let C_pull : ℝ := Real.sqrt (max A_semi A_norm) + 1
  have hC_pull_pos : 0 < C_pull := by linarith [Real.sqrt_nonneg (max A_semi A_norm)]
  refine ⟨C_pull, hC_pull_pos, fun g ↦ ?_⟩
  intro g_fun h_fun h_lp
  have hmem_bd := pullback_chart_memLp h hψ hψM g
  have hlp_norm : ‖h_lp‖ ≤ M * ‖g‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hM (norm_nonneg g))
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ofReal_norm_sq_eq_lintegral h_lp]
    have hae : (h_lp : E → ℝ) =ᵐ[volume] h_fun := hmem_bd.1.coeFn_toLp
    calc
      ∫⁻ y, ENNReal.ofReal (‖h_lp y‖ ^ 2) ∂(volume : Measure E)
          = ∫⁻ y, ENNReal.ofReal (h_fun y ^ 2) ∂(volume : Measure E) := by
            refine lintegral_congr_ae (hae.mono fun y hy ↦ ?_)
            simp only [hy, Real.norm_eq_abs, sq_abs]
      _ ≤ ENNReal.ofReal ((M * ‖g‖) ^ 2) := hmem_bd.2
  refine ⟨hlp_norm, fun hg_lt ↦ ?_⟩
  let S : ℝ := (gagliardoSeminorm n (1 / 2) 2 univ σ g).toReal
  have hS_nn : 0 ≤ S := ENNReal.toReal_nonneg
  rw [gagliardoSeminorm_half_le_ofReal_iff _ _ _
    (mul_nonneg hC_pull_pos.le (add_nonneg (norm_nonneg g) hS_nn))]
  let G : E × E → ℝ≥0∞ :=
    fun w ↦ ENNReal.ofReal ((h_fun w.1 - h_fun w.2) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1))
  have hh_ae : (h_lp : E → ℝ) =ᵐ[volume] h_fun := hmem_bd.1.coeFn_toLp
  have hG_eq :
      ∫⁻ w, ENNReal.ofReal ((h_lp w.1 - h_lp w.2) ^ 2 / ‖w.1 - w.2‖ ^ (n + 1))
          ∂((volume : Measure E).prod volume) =
        ∫⁻ w, G w ∂((volume : Measure E).prod volume) := by
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hh_ae,
      (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hh_ae] with w hw1 hw2
    simp only [G, hw1, hw2]
  have hh_meas : Measurable h_fun :=
    ((hψ.continuous.comp h.lipschitzWith_boundaryParametrization.continuous).measurable.mul
      ((Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable.comp
        h.lipschitzWith_boundaryParametrization.continuous.measurable)).indicator hV_meas
  have hG_meas : Measurable G := by
    have h1 : Measurable (fun w : E × E ↦ h_fun w.1) := hh_meas.comp measurable_fst
    have h2 : Measurable (fun w : E × E ↦ h_fun w.2) := hh_meas.comp measurable_snd
    have hd : Measurable (fun w : E × E ↦ ‖w.1 - w.2‖ ^ (n + 1)) :=
      (((continuous_fst.sub continuous_snd).norm).pow (n + 1)).measurable
    exact (((h1.sub h2).pow_const 2).div hd).ennreal_ofReal
  have hh_zero_K (y : E) (hy : y ∉ K_E) : h_fun y = 0 := by
    by_cases hyV : y ∈ V
    · have hyF : Ψ y ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) := by
        have hmem :
            Ψ y ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b := by
          rw [← h.image_boundaryParametrization]; exact ⟨y, hyV, rfl⟩
        exact hmem.1
      have hy_not : Ψ y ∉ tsupport ψ := fun hyψ ↦ hy <| by
        refine ⟨Ψ y, ⟨hyψ, hyF⟩, ?_⟩
        simp only [Ψ, e.apply_symm_apply, normalGraphEmbedding_snd]
      simp [h_fun, indicator_of_mem hyV, image_eq_zero_of_notMem_tsupport hy_not]
    · simp [h_fun, indicator_of_notMem hyV]
  have hsplit (w : E × E) :
      G w ≤ (V ×ˢ V).indicator G w + (K_E ×ˢ Vᶜ).indicator G w +
        (Vᶜ ×ˢ K_E).indicator G w := by
    by_cases h1V : w.1 ∈ V
    · by_cases h2V : w.2 ∈ V
      · rw [indicator_of_mem (show w ∈ V ×ˢ V from ⟨h1V, h2V⟩)]
        exact le_add_of_nonneg_right bot_le |>.trans (le_add_of_nonneg_right bot_le)
      · by_cases h1K : w.1 ∈ K_E
        · rw [indicator_of_mem (show w ∈ K_E ×ˢ Vᶜ from ⟨h1K, h2V⟩)]
          exact le_add_of_nonneg_left bot_le |>.trans (le_add_of_nonneg_right bot_le)
        · simp [G, hh_zero_K w.1 h1K, hh_zero_K w.2 (fun h2K ↦ h2V (hK_sub_V h2K))]
    · by_cases h2K : w.2 ∈ K_E
      · rw [indicator_of_mem (show w ∈ Vᶜ ×ˢ K_E from ⟨h1V, h2K⟩)]
        exact le_add_of_nonneg_left bot_le
      · simp [G, hh_zero_K w.1 (fun h1K ↦ h1V (hK_sub_V h1K)), hh_zero_K w.2 h2K]
  have hdiag_le :
      ∫⁻ w in V ×ˢ V, G w ∂((volume : Measure E).prod volume) ≤
        ENNReal.ofReal (A_semi * S ^ 2) +
          ENNReal.ofReal
            (2 * (M * ((L : ℝ) + 1)) ^ 2 * ((2 : ℝ) ^ n * R) * volB * ‖g‖ ^ 2) := by
    have hpt (w : E × E) (hw : w ∈ V ×ˢ V) :
        G w ≤
          ENNReal.ofReal (2 * M ^ 2 * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 /
            ‖w.1 - w.2‖ ^ (n + 1)) +
          ENNReal.ofReal (2 * (ψ (Ψ w.1) - ψ (Ψ w.2)) ^ 2 * g_fun (Ψ w.2) ^ 2 /
            ‖w.1 - w.2‖ ^ (n + 1)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
      simp only [h_fun, indicator_of_mem hw.1, indicator_of_mem hw.2]
      have hψ1_sq : ψ (Ψ w.1) ^ 2 ≤ M ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hψM (Ψ w.1)) 2
      have hsplit_alg :
          ψ (Ψ w.1) * g_fun (Ψ w.1) - ψ (Ψ w.2) * g_fun (Ψ w.2) =
            ψ (Ψ w.1) * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) +
              (ψ (Ψ w.1) - ψ (Ψ w.2)) * g_fun (Ψ w.2) := by ring
      rw [hsplit_alg]
      nlinarith [sq_nonneg (ψ (Ψ w.1) * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) -
          (ψ (Ψ w.1) - ψ (Ψ w.2)) * g_fun (Ψ w.2)),
        sq_nonneg (g_fun (Ψ w.1) - g_fun (Ψ w.2))]
    have h1 := pullback_chart_diag_first_le hΩ hb h (M := M) g
    have h2 := pullback_chart_diag_second_le hE h hψ hM hgM g
    dsimp only at h1 h2
    have hS_sq : gagliardoSeminorm n (1 / 2) 2 univ σ g ^ (2 : ℝ) = ENNReal.ofReal (S ^ 2) := by
      rw [ENNReal.rpow_two, ENNReal.ofReal_pow hS_nn, ENNReal.ofReal_toReal hg_lt.ne]
    rw [hS_sq, ← ENNReal.ofReal_mul (by positivity)] at h1
    rw [hvolB_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)] at h2
    have hmeas2 :
        Measurable (fun w : E × E ↦
          ENNReal.ofReal (2 * (ψ (Ψ w.1) - ψ (Ψ w.2)) ^ 2 * g_fun (Ψ w.2) ^ 2 /
            ‖w.1 - w.2‖ ^ (n + 1))) := by
      have hψΨ_m : Measurable (fun y : E ↦ ψ (Ψ y)) :=
        (hψ.continuous.comp h.lipschitzWith_boundaryParametrization.continuous).measurable
      have hψ1 : Measurable (fun w : E × E ↦ ψ (Ψ w.1)) := hψΨ_m.comp measurable_fst
      have hψ2 : Measurable (fun w : E × E ↦ ψ (Ψ w.2)) := hψΨ_m.comp measurable_snd
      have hg2 : Measurable (fun w : E × E ↦ g_fun (Ψ w.2)) :=
        ((Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable.comp
          h.lipschitzWith_boundaryParametrization.continuous.measurable).comp measurable_snd
      have hd : Measurable (fun w : E × E ↦ ‖w.1 - w.2‖ ^ (n + 1)) :=
        (((continuous_fst.sub continuous_snd).norm).pow (n + 1)).measurable
      exact (((measurable_const.mul ((hψ1.sub hψ2).pow_const 2)).mul (hg2.pow_const 2)).div
        hd).ennreal_ofReal
    calc
      ∫⁻ w in V ×ˢ V, G w ∂((volume : Measure E).prod volume)
          ≤ ∫⁻ w in V ×ˢ V,
              (ENNReal.ofReal (2 * M ^ 2 * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 /
                  ‖w.1 - w.2‖ ^ (n + 1)) +
               ENNReal.ofReal (2 * (ψ (Ψ w.1) - ψ (Ψ w.2)) ^ 2 * g_fun (Ψ w.2) ^ 2 /
                  ‖w.1 - w.2‖ ^ (n + 1)))
              ∂((volume : Measure E).prod volume) :=
            setLIntegral_mono' (hV_meas.prod hV_meas) hpt
      _ = (∫⁻ w in V ×ˢ V,
              ENNReal.ofReal (2 * M ^ 2 * (g_fun (Ψ w.1) - g_fun (Ψ w.2)) ^ 2 /
                ‖w.1 - w.2‖ ^ (n + 1))
              ∂((volume : Measure E).prod volume)) +
          (∫⁻ w in V ×ˢ V,
              ENNReal.ofReal (2 * (ψ (Ψ w.1) - ψ (Ψ w.2)) ^ 2 * g_fun (Ψ w.2) ^ 2 /
                ‖w.1 - w.2‖ ^ (n + 1))
              ∂((volume : Measure E).prod volume)) :=
            lintegral_add_right _ hmeas2
      _ ≤ ENNReal.ofReal (A_semi * S ^ 2) +
            ENNReal.ofReal
              (2 * (M * ((L : ℝ) + 1)) ^ 2 * ((2 : ℝ) ^ n * R) * volB * ‖g‖ ^ 2) :=
            add_le_add h1 h2
  have hcross1 :
      ∫⁻ w in K_E ×ˢ Vᶜ, G w ∂((volume : Measure E).prod volume) ≤
        ENNReal.ofReal (A_tail * volB * M ^ 2 * ‖g‖ ^ 2) := by
    have h1 := pullback_chart_cross_le hK_cpt.isClosed.measurableSet hV_meas hδ_pos hδ_sep hh_meas
      (fun y hy ↦ by simp [h_fun, indicator_of_notMem hy])
    refine h1.trans ?_
    rw [hvolB_eq, ← ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul_right hmem_bd.2 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hcross2 :
      ∫⁻ w in Vᶜ ×ˢ K_E, G w ∂((volume : Measure E).prod volume) ≤
        ENNReal.ofReal (A_tail * volB * M ^ 2 * ‖g‖ ^ 2) := by
    have hswap_eq :
        ∫⁻ w in Vᶜ ×ˢ K_E, G w ∂((volume : Measure E).prod volume) =
          ∫⁻ w in K_E ×ˢ Vᶜ, G w ∂((volume : Measure E).prod volume) := by
      have hG_symm : ∀ w : E × E, G w.swap = G w := fun w ↦ by
        simp only [G, Prod.fst_swap, Prod.snd_swap, norm_sub_rev w.2 w.1]
        congr 2; ring
      have hmp := Measure.measurePreserving_swap (μ := (volume : Measure E))
        (ν := (volume : Measure E))
      have hpre : Prod.swap ⁻¹' (Vᶜ ×ˢ K_E) = K_E ×ˢ Vᶜ := by
        ext ⟨x, y⟩; simp [and_comm]
      rw [← hmp.setLIntegral_comp_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
        G (Vᶜ ×ˢ K_E), hpre]
      exact lintegral_congr hG_symm
    rw [hswap_eq]
    exact hcross1
  rw [hG_eq]
  have hK_meas : MeasurableSet K_E := hK_cpt.isClosed.measurableSet
  calc
    ∫⁻ w, G w ∂((volume : Measure E).prod volume)
        ≤ ∫⁻ w, ((V ×ˢ V).indicator G w + (K_E ×ˢ Vᶜ).indicator G w +
            (Vᶜ ×ˢ K_E).indicator G w) ∂((volume : Measure E).prod volume) :=
          lintegral_mono hsplit
    _ = (∫⁻ w in V ×ˢ V, G w ∂((volume : Measure E).prod volume)) +
        (∫⁻ w in K_E ×ˢ Vᶜ, G w ∂((volume : Measure E).prod volume)) +
        (∫⁻ w in Vᶜ ×ˢ K_E, G w ∂((volume : Measure E).prod volume)) := by
          rw [lintegral_add_right _ (hG_meas.indicator (hV_meas.compl.prod hK_meas)),
            lintegral_add_right _ (hG_meas.indicator (hK_meas.prod hV_meas.compl)),
            lintegral_indicator (hV_meas.prod hV_meas),
            lintegral_indicator (hK_meas.prod hV_meas.compl),
            lintegral_indicator (hV_meas.compl.prod hK_meas)]
    _ ≤ (ENNReal.ofReal (A_semi * S ^ 2) +
          ENNReal.ofReal
            (2 * (M * ((L : ℝ) + 1)) ^ 2 * ((2 : ℝ) ^ n * R) * volB * ‖g‖ ^ 2)) +
        ENNReal.ofReal (A_tail * volB * M ^ 2 * ‖g‖ ^ 2) +
        ENNReal.ofReal (A_tail * volB * M ^ 2 * ‖g‖ ^ 2) :=
          add_le_add (add_le_add hdiag_le hcross1) hcross2
    _ = ENNReal.ofReal (A_semi * S ^ 2 + A_norm * ‖g‖ ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp only [A_norm]; ring
    _ ≤ ENNReal.ofReal ((C_pull * (‖g‖ + S)) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hA_nn : 0 ≤ max A_semi A_norm := le_trans (by positivity) (le_max_left _ _)
          have hC_sq : max A_semi A_norm ≤ C_pull ^ 2 := by
            have h1 : Real.sqrt (max A_semi A_norm) ≤ C_pull := by dsimp only [C_pull]; linarith
            calc
              max A_semi A_norm = Real.sqrt (max A_semi A_norm) ^ 2 := (Real.sq_sqrt hA_nn).symm
              _ ≤ C_pull ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          have hsum_sq : S ^ 2 + ‖g‖ ^ 2 ≤ (‖g‖ + S) ^ 2 := by
            nlinarith [norm_nonneg g, hS_nn]
          calc
            A_semi * S ^ 2 + A_norm * ‖g‖ ^ 2
                ≤ max A_semi A_norm * S ^ 2 + max A_semi A_norm * ‖g‖ ^ 2 :=
                  add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
                    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
            _ = max A_semi A_norm * (S ^ 2 + ‖g‖ ^ 2) := by ring
            _ ≤ C_pull ^ 2 * (‖g‖ + S) ^ 2 :=
                  mul_le_mul hC_sq hsum_sq (by positivity) (sq_nonneg _)
            _ = (C_pull * (‖g‖ + S)) ^ 2 := (mul_pow _ _ 2).symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- An affine isometry equivalence is smooth. -/
private theorem contDiff_affineIsometryEquiv
    (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) :
    ContDiff ℝ ∞ (fun w ↦ e w) := by
  have heq : (fun w ↦ e w) = fun w ↦ e.linearIsometryEquiv.toContinuousLinearMap w + e 0 :=
    funext fun w ↦ by simpa [vadd_eq_add] using e.map_vadd (0 : WithLp 2 (ℝ × E)) w
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearMap.contDiff.add contDiff_const

omit [MeasurableSpace E] [BorelSpace E] in
/-- Gradient norm bound for precomposition with an affine isometry equivalence. -/
private theorem norm_gradient_comp_affineIsometryEquiv_le
    {f : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hf : ContDiff ℝ ∞ f)
    (hfgM : ∀ x, ‖∇ f x‖ ≤ M) (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E))
    (z : WithLp 2 (ℝ × E)) :
    ‖∇ (fun w ↦ f (e w)) z‖ ≤ M := by
  have heq : (fun w ↦ e w) = fun w ↦ e.linearIsometryEquiv.toContinuousLinearMap w + e 0 :=
    funext fun w ↦ by simpa [vadd_eq_add] using e.map_vadd (0 : WithLp 2 (ℝ × E)) w
  have he_hfd : HasFDerivAt (fun w ↦ e w) e.linearIsometryEquiv.toContinuousLinearMap z := by
    rw [heq]
    exact e.linearIsometryEquiv.toContinuousLinearMap.hasFDerivAt.add_const (e 0)
  have hf_diff : DifferentiableAt ℝ f (e z) :=
    (hf.differentiable (by simp)).differentiableAt
  have he_fderiv : ‖fderiv ℝ (fun w ↦ e w) z‖ ≤ 1 := by
    rw [he_hfd.fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [e.linearIsometryEquiv.norm_map]
  have hf_fderiv : ‖fderiv ℝ f (e z)‖ ≤ M := by
    have heq' : ‖∇ f (e z)‖ = ‖fderiv ℝ f (e z)‖ := by
      rw [_root_.gradient, LinearIsometryEquiv.norm_map]
    rw [← heq']
    exact hfgM (e z)
  have hcomp : fderiv ℝ (f ∘ fun w ↦ e w) z =
      (fderiv ℝ f (e z)).comp (fderiv ℝ (fun w ↦ e w) z) :=
    fderiv_comp z hf_diff he_hfd.differentiableAt
  calc
    ‖∇ (fun w ↦ f (e w)) z‖ = ‖fderiv ℝ (f ∘ fun w ↦ e w) z‖ := by
      rw [_root_.gradient, LinearIsometryEquiv.norm_map]; rfl
    _ ≤ ‖fderiv ℝ f (e z)‖ * ‖fderiv ℝ (fun w ↦ e w) z‖ := by
      rw [hcomp]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ M * 1 :=
      mul_le_mul hf_fderiv he_fderiv (norm_nonneg _) (le_trans (norm_nonneg _) hf_fderiv)
    _ = M := mul_one M

/-- Algebraic localization identities for a `W^{1,2}` function transplanted from a chart's normal
epigraph to `Ω` via cutoff `η`, against an outer cutoff `ζ ≡ 1` on `tsupport η`. -/
private theorem chart_localize_identities
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {η ζ : WithLp 2 (ℝ × E) → ℝ} {Mη Mζ : ℝ}
    (hη : ContDiff ℝ ∞ η) (hMη : 0 ≤ Mη)
    (hηM : ∀ x, |η x| ≤ Mη) (hηgM : ∀ x, ‖∇ η x‖ ≤ Mη)
    (hη_supp : tsupport η ⊆ e ⁻¹' normalCylinder a b)
    (hζ : ContDiff ℝ ∞ ζ) (hMζ : 0 ≤ Mζ)
    (hζM : ∀ x, |ζ x| ≤ Mζ) (hζgM : ∀ x, ‖∇ ζ x‖ ≤ Mζ)
    (hζ_one : tsupport η ⊆ interior {x | ζ x = 1})
    (hζ_supp : tsupport ζ ⊆ e ⁻¹' normalCylinder a b)
    (hcoord : (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))) =
      e ⁻¹' (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))))
    (hη_sub : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport η ⊆
      (Ω ⊓ chartEpigraph e h.lipschitzWith.continuous : Opens _))
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E)))
      (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) 2) :
    let V_epi : Opens (WithLp 2 (ℝ × E)) := chartEpigraph e h.lipschitzWith.continuous
    let u : W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2 :=
      W1p.localizeL (inf_le_left : Ω ⊓ V_epi ≤ Ω) η hη hMη
        (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x) hη_sub
        (W1p.restrictL (inf_le_right : Ω ⊓ V_epi ≤ V_epi)
          (W1p.compAffineIsometryEquivL e hcoord w))
    let η' : WithLp 2 (ℝ × E) → ℝ := fun z ↦ η (e.symm z)
    W1p.contDiffSMul ζ hζ hMζ (fun x _ ↦ hζM x) (fun x _ ↦ hζgM x) u = u ∧
    W1p.lipschitzChartLocalizeL h ζ hζ hMζ (fun x _ ↦ hζM x)
        (fun x _ ↦ hζgM x) hζ_supp u =
      W1p.contDiffSMul η' (hη.comp (contDiff_affineIsometryEquiv e.symm)) hMη
        (fun z _ ↦ hηM (e.symm z))
        (fun z _ ↦ norm_gradient_comp_affineIsometryEquiv_le hη hηgM e.symm z) w := by
  intro V_epi u η'
  have hη'_cd : ContDiff ℝ ∞ η' := hη.comp (contDiff_affineIsometryEquiv e.symm)
  have hη'_M : ∀ z, |η' z| ≤ Mη := fun z ↦ hηM (e.symm z)
  have hη'_gM : ∀ z, ‖∇ η' z‖ ≤ Mη :=
    fun z ↦ norm_gradient_comp_affineIsometryEquiv_le hη hηgM e.symm z
  have hval_loc := W1p.value_localizeL_ae (inf_le_left : Ω ⊓ V_epi ≤ Ω) hη hMη
    (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x) hη_sub
    (W1p.restrictL (inf_le_right : Ω ⊓ V_epi ≤ V_epi)
      (W1p.compAffineIsometryEquivL e hcoord w))
  constructor
  · apply W1p.ext_value
    apply Lp.ext
    filter_upwards [W1p.value_contDiffSMul_ae hζ hMζ (fun x _ ↦ hζM x)
        (fun x _ ↦ hζgM x) u, hval_loc] with x hxζ hxloc
    rw [hxζ]
    by_cases hxη : x ∈ tsupport η
    · have hζ1 : ζ x = 1 := interior_subset (hζ_one hxη)
      rw [hζ1, one_smul]
    · have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxη
      have hu0 : W1p.value u x = 0 := by
        rw [hxloc]
        by_cases hxI : x ∈ (Ω ⊓ V_epi : Set (WithLp 2 (ℝ × E)))
        · simp [indicator_of_mem hxI, hη0]
        · simp [indicator_of_notMem hxI]
      rw [hu0, smul_zero]
  · apply W1p.ext_value
    apply Lp.ext
    have hval_u := (ae_restrict_iff' Ω.isOpen.measurableSet).1 hval_loc
    have hval_res := (ae_restrict_iff' (Ω ⊓ V_epi).isOpen.measurableSet).1
      (W1p.value_restrictL_ae (inf_le_right : Ω ⊓ V_epi ≤ V_epi)
        (W1p.compAffineIsometryEquivL e hcoord w))
    have hval_comp := (ae_restrict_iff' V_epi.isOpen.measurableSet).1
      (W1p.value_compAffineIsometryEquivL_ae e hcoord w)
    filter_upwards [W1p.value_lipschitzChartLocalizeL_ae h hζ hMζ (fun x _ ↦ hζM x)
        (fun x _ ↦ hζgM x) hζ_supp u,
      W1p.value_contDiffSMul_ae hη'_cd hMη (fun _ _ ↦ hη'_M _) (fun _ _ ↦ hη'_gM _) w,
      ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae hval_u),
      ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae hval_res),
      ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae hval_comp),
      ae_restrict_mem (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩).isOpen.measurableSet]
      with z hz1 hz2 hzu hzres hzcomp hzG
    rw [hz1, hz2]
    have hzV : e.symm z ∈ (V_epi : Set (WithLp 2 (ℝ × E))) := by
      rw [hcoord, mem_preimage, e.apply_symm_apply]
      exact hzG
    by_cases hzΩ : e.symm z ∈ (Ω : Set (WithLp 2 (ℝ × E)))
    · have hzI : e.symm z ∈ ((Ω ⊓ V_epi : Opens _) : Set (WithLp 2 (ℝ × E))) := ⟨hzΩ, hzV⟩
      rw [indicator_of_mem hzΩ, hzu hzΩ, indicator_of_mem hzI, hzres hzI, hzcomp hzV,
        e.apply_symm_apply]
      by_cases hzη : e.symm z ∈ tsupport η
      · have hζ1 : ζ (e.symm z) = 1 := interior_subset (hζ_one hzη)
        rw [hζ1, one_smul]
      · have hη0 : η (e.symm z) = 0 := image_eq_zero_of_notMem_tsupport hzη
        simp [η', hη0]
    · have hzη : e.symm z ∉ tsupport η := fun hmem ↦
        hzΩ (chartEpigraph_inter_tsupport_subset h hη_supp ⟨hzV, hmem⟩)
      rw [indicator_of_notMem hzΩ]
      simp [η', image_eq_zero_of_notMem_tsupport hzη]

/-- Frontier trace of a localized epigraph lift equals `ψ · g` almost everywhere on `∂Ω`. -/
private theorem chart_localized_frontierTrace_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} {L₀ L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L₀)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ η ζ : WithLp 2 (ℝ × E) → ℝ} {Mη Mζ : ℝ}
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b)
    (hη : ContDiff ℝ ∞ η) (hMη : 0 ≤ Mη)
    (hηM : ∀ x, |η x| ≤ Mη) (hηgM : ∀ x, ‖∇ η x‖ ≤ Mη)
    (hη_one : tsupport ψ ⊆ interior {x | η x = 1})
    (hη_supp : tsupport η ⊆ e ⁻¹' normalCylinder a b)
    (hζ : ContDiff ℝ ∞ ζ) (hMζ : 0 ≤ Mζ)
    (hζM : ∀ x, |ζ x| ≤ Mζ) (hζgM : ∀ x, ‖∇ ζ x‖ ≤ Mζ)
    (hζ_one : tsupport η ⊆ interior {x | ζ x = 1})
    (hζ_supp : tsupport ζ ⊆ e ⁻¹' normalCylinder a b)
    (hcoord : (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))) =
      e ⁻¹' (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))))
    (hη_sub : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport η ⊆
      (Ω ⊓ chartEpigraph e h.lipschitzWith.continuous : Opens _))
    (g : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E))))))
    (w : W1p (volume : Measure (WithLp 2 (ℝ × E)))
      (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) 2)
    (htr_w : W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top h.lipschitzWith w =ᵐ[volume]
      (normalGraphEmbedding φ ⁻¹' normalCylinder a b).indicator
        (fun y ↦ ψ (e.symm (normalGraphEmbedding φ y)) *
          (Lp.aestronglyMeasurable g).mk g (e.symm (normalGraphEmbedding φ y)))) :
    let V_epi : Opens (WithLp 2 (ℝ × E)) := chartEpigraph e h.lipschitzWith.continuous
    let u : W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2 :=
      W1p.localizeL (inf_le_left : Ω ⊓ V_epi ≤ Ω) η hη hMη
        (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x) hη_sub
        (W1p.restrictL (inf_le_right : Ω ⊓ V_epi ≤ V_epi)
          (W1p.compAffineIsometryEquivL e hcoord w))
    W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u =ᵐ[
      (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))]
      fun x ↦ ψ x * g x := by
  intro V_epi u
  let n : ℕ := finrank ℝ E
  let U : Set (WithLp 2 (ℝ × E)) := e ⁻¹' normalCylinder a b
  let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  let Ψ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
  let σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  let g_fun : WithLp 2 (ℝ × E) → ℝ := (Lp.aestronglyMeasurable g).mk g
  let h_fun : E → ℝ := V.indicator (fun y ↦ ψ (Ψ y) * g_fun (Ψ y))
  let η' : WithLp 2 (ℝ × E) → ℝ := fun z ↦ η (e.symm z)
  have hη'_cd : ContDiff ℝ ∞ η' := hη.comp (contDiff_affineIsometryEquiv e.symm)
  have hη'_M : ∀ z, |η' z| ≤ Mη := fun z ↦ hηM (e.symm z)
  have hη'_gM : ∀ z, ‖∇ η' z‖ ≤ Mη :=
    fun z ↦ norm_gradient_comp_affineIsometryEquiv_le hη hηgM e.symm z
  obtain ⟨hζ_eq, hloc_eq⟩ :=
    chart_localize_identities h hη hMη hηM hηgM hη_supp hζ hMζ hζM hζgM
      hζ_one hζ_supp hcoord hη_sub w
  have htr_chart_ae :
      W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ζ hζ hMζ (fun x _ ↦ hζM x)
        (fun x _ ↦ hζgM x) hζ_supp u =ᵐ[volume]
      fun y ↦ η (Ψ y) * h_fun y := by
    have htr_smul :=
      normalEpigraphTrace_contDiffSMul_ae h.lipschitzWith hη'_cd hMη hη'_M hη'_gM w
    have htr_eq_lhs :
        W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ζ hζ hMζ (fun x _ ↦ hζM x)
          (fun x _ ↦ hζgM x) hζ_supp u =
        W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top h.lipschitzWith
          (W1p.contDiffSMul η' hη'_cd hMη (fun _ _ ↦ hη'_M _) (fun _ _ ↦ hη'_gM _) w) := by
      rw [W1p.lipschitzChartTrace_apply, hloc_eq]
    filter_upwards [Filter.EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 (volume : Measure E) ↦ (f : E → ℝ)) htr_eq_lhs),
      htr_smul, htr_w] with y hy1 hy2 hy3
    rw [hy1, hy2, hy3]
    rfl
  have htr_patch :
      ∀ᵐ x ∂(μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ U),
        W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ζ hζ hMζ (fun x _ ↦ hζM x)
          (fun x _ ↦ hζgM x) hζ_supp u (e x).snd =
        η (Ψ (e x).snd) * h_fun (e x).snd :=
    h.ae_restrict_frontier_inter_iff.mpr (ae_restrict_of_ae htr_chart_ae)
  have hfront_eq :
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u =
        W1p.lipschitzChartFrontierTrace (p := 2) ENNReal.ofNat_ne_top h ζ hζ hMζ
          (fun x _ ↦ hζM x) (fun x _ ↦ hζgM x) hζ_supp u := by
    have hcomp := W1p.lipschitzChartFrontierTrace_eq_frontierTrace_comp (p := 2)
      ENNReal.ofNat_ne_top hΩ hb h hζ hMζ (fun x _ ↦ hζM x) (fun x _ ↦ hζgM x) hζ_supp
    have hap := congrArg (fun T ↦ T u) hcomp
    simp only [ContinuousLinearMap.comp_apply, W1p.contDiffSMulL_apply] at hap
    dsimp only [u] at hap
    rw [hζ_eq] at hap
    exact hap.symm
  have hpatch_meas := measurableSet_frontier_inter_preimage_normalCylinder (Ω : Set _) e a b
  have hpatch_ae :
      ∀ᵐ x ∂σ, x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ U →
        W1p.lipschitzChartTrace (p := 2) ENNReal.ofNat_ne_top h ζ hζ hMζ (fun x _ ↦ hζM x)
          (fun x _ ↦ hζgM x) hζ_supp u (e x).snd =
        η (Ψ (e x).snd) * h_fun (e x).snd :=
    ae_restrict_of_ae ((ae_restrict_iff' hpatch_meas).1 htr_patch)
  have htr_front_ae := W1p.lipschitzChartFrontierTrace_ae_eq (p := 2) ENNReal.ofNat_ne_top h hζ
    hMζ (fun x _ ↦ hζM x) (fun x _ ↦ hζgM x) hζ_supp u
  have hg_ae : (g : WithLp 2 (ℝ × E) → ℝ) =ᵐ[σ] g_fun :=
    (Lp.aestronglyMeasurable g).ae_eq_mk
  filter_upwards [Filter.EventuallyEq.of_eq (congrArg
      (fun f : Lp ℝ 2 σ ↦ (f : WithLp 2 (ℝ × E) → ℝ)) hfront_eq),
    htr_front_ae, hpatch_ae, hg_ae,
    ae_restrict_mem isClosed_frontier.measurableSet] with x hx1 hx2 hx3 hxg hxF
  rw [hx1, hx2]
  by_cases hxP : x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ U
  · rw [indicator_of_mem hxP, hx3 hxP]
    obtain ⟨hΨx, hxV⟩ := boundaryParametrization_snd_eq_self h hxP
    simp only [h_fun, V, Ψ, indicator_of_mem hxV, hΨx, ← hxg]
    by_cases hxψ : x ∈ tsupport ψ
    · have hη1 : η x = 1 := interior_subset (hη_one hxψ)
      rw [hη1, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  · have hxψ : x ∉ tsupport ψ := fun hmem ↦ hxP ⟨hxF, hs hmem⟩
    rw [indicator_of_notMem hxP, image_eq_zero_of_notMem_tsupport hxψ, zero_mul]

/-- Single-chart trace lifting piece: given a Lipschitz chart and smooth cutoff `ψ` supported in
its chart cylinder, constructs a bounded map `Lp ℝ 2 σ → W1p volume Ω 2` whose trace on
`∂Ω` is `ψ · g` whenever `[g]_{H^{1/2}(∂Ω)} < ⊤`. -/
private theorem exists_chart_trace_lift_piece
    (hE : 1 ≤ finrank ℝ E)
    {Ω : Opens (WithLp 2 (ℝ × E))} {L₀ L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L₀)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x, |ψ x| ≤ M) (hgM : ∀ x, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    let n : ℕ := finrank ℝ E
    let σ : Measure (WithLp 2 (ℝ × E)) :=
      (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))
    ∃ (C : ℝ) (lift_piece : Lp ℝ 2 σ → W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2),
      0 < C ∧
      ∀ g : Lp ℝ 2 σ,
        gagliardoSeminorm n (1 / 2) 2 univ σ g < ⊤ →
        W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb (lift_piece g) =ᵐ[σ]
          (fun x ↦ ψ x * g x) ∧
        ‖lift_piece g‖ ≤
          C * (‖g‖ + (gagliardoSeminorm n (1 / 2) 2 univ σ g).toReal) := by
  intro n σ
  let U : Set (WithLp 2 (ℝ × E)) := e ⁻¹' normalCylinder a b
  have hU_open : IsOpen U := (isOpen_normalCylinder a b).preimage e.continuous
  have hK_ψ : IsCompact (tsupport ψ) := isCompact_tsupport_of_subset_preimage_normalCylinder hs
  obtain ⟨η, Mη, hη, _, hη_one, hη_cpt, hη_supp, hMη, hηM, hηgM⟩ :=
    hK_ψ.exists_contDiff_cutoff_with_bounds hU_open hs
  obtain ⟨ζ, Mζ, hζ, _, hζ_one, _, hζ_supp, hMζ, hζM, hζgM⟩ :=
    hη_cpt.exists_contDiff_cutoff_with_bounds hU_open hη_supp
  obtain ⟨C_pull, hC_pull_pos, hpull⟩ :=
    pullback_chart_gagliardo_le hE hΩ hb h hψ hM hψM hgM hs
  obtain ⟨C_hs, lift_hs, hC_hs_pos, hlift_hs⟩ := exists_halfSpace_trace_rightInverse (E := E)
  let V : Set E := normalGraphEmbedding φ ⁻¹' normalCylinder a b
  let Ψ : E → WithLp 2 (ℝ × E) := fun y ↦ e.symm (normalGraphEmbedding φ y)
  let V_epi : Opens (WithLp 2 (ℝ × E)) := chartEpigraph e h.lipschitzWith.continuous
  have hcoord :
      (V_epi : Set (WithLp 2 (ℝ × E))) =
        e ⁻¹' (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ :
          Set (WithLp 2 (ℝ × E))) := by
    ext x
    simp only [V_epi, SetLike.mem_coe, mem_chartEpigraph, mem_preimage, mem_normalEpigraph,
      ContinuousMap.coe_mk]
  have hη_sub : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport η ⊆ (Ω ⊓ V_epi : Opens _) :=
    fun _ hx ↦ ⟨hx.1, inter_tsupport_subset_chartEpigraph h hη_supp hx⟩
  let h_lp_of : Lp ℝ 2 σ → Lp ℝ 2 (volume : Measure E) := fun g ↦
    (pullback_chart_memLp h hψ hψM g).1.toLp
      (V.indicator (fun y ↦ ψ (Ψ y) * (Lp.aestronglyMeasurable g).mk g (Ψ y)))
  let w_of : Lp ℝ 2 σ →
      W1p (volume : Measure (WithLp 2 (ℝ × E)))
        (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) 2 :=
    fun g ↦ (W1p.normalEpigraphEquivL (p := 2) h.lipschitzWith).symm (lift_hs (h_lp_of g))
  let lift_piece : Lp ℝ 2 σ → W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2 := fun g ↦
    W1p.localizeL (inf_le_left : Ω ⊓ V_epi ≤ Ω) η hη hMη
      (fun x _ ↦ hηM x) (fun x _ ↦ hηgM x) hη_sub
      (W1p.restrictL (inf_le_right : Ω ⊓ V_epi ≤ V_epi)
        (W1p.compAffineIsometryEquivL e hcoord (w_of g)))
  let C : ℝ := 2 * Mη * (1 + (L : ℝ)) * C_hs * (M + C_pull) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ 2 * Mη * (1 + (L : ℝ)) * C_hs * (M + C_pull) := by positivity
    linarith
  refine ⟨C, lift_piece, hC_pos, fun g hg_lt ↦ ?_⟩
  have hpull_g := hpull g
  have hh_norm : ‖h_lp_of g‖ ≤ M * ‖g‖ := hpull_g.1
  have hh_gag_le := hpull_g.2 hg_lt
  have hh_gag_lt : gagliardoSeminorm n (1 / 2) 2 univ (volume : Measure E) (h_lp_of g) < ⊤ :=
    lt_of_le_of_lt hh_gag_le ENNReal.ofReal_lt_top
  have hh_gag_toReal :
      (gagliardoSeminorm n (1 / 2) 2 univ (volume : Measure E) (h_lp_of g)).toReal ≤
        C_pull * (‖g‖ + (gagliardoSeminorm n (1 / 2) 2 univ σ g).toReal) := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh_gag_le).trans_eq ?_
    exact ENNReal.toReal_ofReal (by positivity)
  have hhs_g := hlift_hs (h_lp_of g) hh_gag_lt
  have hnorm :
      ‖lift_piece g‖ ≤ C * (‖g‖ + (gagliardoSeminorm n (1 / 2) 2 univ σ g).toReal) := by
    let S : ℝ := (gagliardoSeminorm n (1 / 2) 2 univ σ g).toReal
    have hS_nn : 0 ≤ S := ENNReal.toReal_nonneg
    have h1 : ‖lift_piece g‖ ≤
        2 * Mη * ‖W1p.restrictL (inf_le_right : Ω ⊓ V_epi ≤ V_epi)
          (W1p.compAffineIsometryEquivL e hcoord (w_of g))‖ :=
      W1p.norm_localizeL_le _ _ _ _ _ _ _
    have h2 : ‖W1p.restrictL (inf_le_right : Ω ⊓ V_epi ≤ V_epi)
        (W1p.compAffineIsometryEquivL e hcoord (w_of g))‖ ≤
        ‖W1p.compAffineIsometryEquivL e hcoord (w_of g)‖ :=
      W1p.norm_restrictL_le _ _
    have h3 : ‖W1p.compAffineIsometryEquivL e hcoord (w_of g)‖ ≤ ‖w_of g‖ :=
      W1p.norm_compAffineIsometryEquivL_le _ _ _
    have h4 : ‖w_of g‖ ≤ (1 + (L : ℝ)) * ‖lift_hs (h_lp_of g)‖ :=
      W1p.norm_normalEpigraphEquivL_symm_le h.lipschitzWith (lift_hs (h_lp_of g))
    have h5 : ‖h_lp_of g‖ + (gagliardoSeminorm n (1 / 2) 2 univ (volume : Measure E)
        (h_lp_of g)).toReal ≤ (M + C_pull) * (‖g‖ + S) := by
      have hM_le : M * ‖g‖ ≤ M * (‖g‖ + S) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hS_nn) hM
      linarith [hh_norm, hh_gag_toReal, hM_le]
    have h6 : ‖lift_hs (h_lp_of g)‖ ≤ C_hs * ((M + C_pull) * (‖g‖ + S)) :=
      hhs_g.2.trans (mul_le_mul_of_nonneg_left h5 hC_hs_pos.le)
    calc
      ‖lift_piece g‖ ≤
          2 * Mη * ((1 + (L : ℝ)) * (C_hs * ((M + C_pull) * (‖g‖ + S)))) := by
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine (h2.trans h3).trans (h4.trans ?_)
        exact mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = 2 * Mη * (1 + (L : ℝ)) * C_hs * (M + C_pull) * (‖g‖ + S) := by ring
      _ ≤ C * (‖g‖ + S) := by
        exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
          (add_nonneg (norm_nonneg g) hS_nn)
  have htr_w_eq :
      W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top h.lipschitzWith (w_of g) =
        h_lp_of g := by
    rw [W1p.normalEpigraphTrace_apply]
    simp only [w_of, ContinuousLinearEquiv.apply_symm_apply]
    exact hhs_g.1
  have htr_w_ae :
      W1p.normalEpigraphTrace (p := 2) ENNReal.ofNat_ne_top h.lipschitzWith (w_of g) =ᵐ[volume]
        V.indicator (fun y ↦ ψ (Ψ y) * (Lp.aestronglyMeasurable g).mk g (Ψ y)) :=
    (Filter.EventuallyEq.of_eq (congrArg
      (fun f : Lp ℝ 2 (volume : Measure E) ↦ (f : E → ℝ)) htr_w_eq)).trans
      (pullback_chart_memLp h hψ hψM g).1.coeFn_toLp
  exact ⟨chart_localized_frontierTrace_ae hΩ hb h hs hη hMη hηM hηgM hη_one hη_supp
    hζ hMζ hζM hζgM hζ_one hζ_supp hcoord hη_sub g (w_of g) htr_w_ae, hnorm⟩

/-- **Bounded $H^{1/2}(\partial\Omega) \to W^{1,2}(\Omega)$ trace right-inverse** on any bounded
Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E)` with `1 ≤ finrank ℝ E`. -/
theorem exists_frontierTrace_rightInverse
    (hE : 1 ≤ finrank ℝ E)
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : Bornology.IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ (C : ℝ)
      (lift : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))) →
        W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2),
      0 < C ∧
      ∀ g : Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E))))),
        gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ
          ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))) g < ⊤ →
        W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb (lift g) = g ∧
        ‖lift g‖ ≤ C * (‖g‖ + (gagliardoSeminorm (finrank ℝ E) (1 / 2) 2 univ
          ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
            (frontier (Ω : Set (WithLp 2 (ℝ × E))))) g).toReal) := by
  let n : ℕ := finrank ℝ E
  let σ : Measure (WithLp 2 (ℝ × E)) :=
    (μHE[n] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  obtain ⟨t, e, φ, a, b, ψ₀, ψ, M, hchart, ⟨_, _, hψ₀Ω⟩, hψ_all, hsum⟩ :=
    hΩ.exists_lipschitzChart_cutoffs hb
  choose hψ hM hψM hgM hs using hψ_all
  have hsumF : ∀ x ∈ frontier (Ω : Set (WithLp 2 (ℝ × E))), ∑ i : t, ψ i x = 1 := by
    intro x hx
    have hx₀ : ψ₀ x = 0 := image_eq_zero_of_notMem_tsupport fun hxs ↦
      (Ω.isOpen.frontier_eq ▸ hx).2 (hψ₀Ω hxs)
    rw [← hsum x (frontier_subset_closure hx), hx₀, zero_add]
  choose Ci lift_i hCi_pos hlift_i using fun i : t ↦
    exists_chart_trace_lift_piece hE hΩ hb (hchart i) (hψ i) (hM i) (hψM i) (hgM i) (hs i)
  let C : ℝ := (∑ i : t, Ci i) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ i : t, Ci i := Finset.sum_nonneg fun i _ ↦ (hCi_pos i).le
    linarith
  let lift : Lp ℝ 2 σ → W1p (volume : Measure (WithLp 2 (ℝ × E))) Ω 2 :=
    fun g ↦ ∑ i : t, lift_i i g
  refine ⟨C, lift, hC_pos, fun g hg_lt ↦ ⟨?_, ?_⟩⟩
  · refine Lp.ext ?_
    have hmap : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (lift g) =
        ∑ i : t, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (lift_i i g) :=
      map_sum (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) _ Finset.univ
    filter_upwards [Filter.EventuallyEq.of_eq (congrArg
        (fun f : Lp ℝ 2 σ ↦ (f : WithLp 2 (ℝ × E) → ℝ)) hmap),
      Lp.coeFn_finsetSum (μ := σ) Finset.univ
        (fun i : t ↦ W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (lift_i i g)),
      ae_all_iff.mpr fun i : t ↦ (hlift_i i g hg_lt).1,
      ae_restrict_mem isClosed_frontier.measurableSet] with x hx1 hx2 hxi hxF
    rw [hx1, hx2, Finset.sum_apply]
    simp only [hxi, ← Finset.sum_mul, hsumF x hxF, one_mul]
  · let S : ℝ := (gagliardoSeminorm n (1 / 2) 2 univ σ g).toReal
    have hS_nn : 0 ≤ S := ENNReal.toReal_nonneg
    calc
      ‖lift g‖ ≤ ∑ i : t, ‖lift_i i g‖ :=
        norm_sum_le Finset.univ (fun i : t ↦ lift_i i g)
      _ ≤ ∑ i : t, Ci i * (‖g‖ + S) := Finset.sum_le_sum fun i _ ↦ (hlift_i i g hg_lt).2
      _ = (∑ i : t, Ci i) * (‖g‖ + S) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * (‖g‖ + S) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (add_nonneg (norm_nonneg g) hS_nn)

end DomainTraceLift

end TauCeti.PDE
