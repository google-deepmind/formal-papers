module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothHeatResolvent
public import TauCeti.MeasureTheory.Function.Lp.Norm

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint

/-!
# Sharp `Lᵖ` Bounds and Exact PDE for the Smooth Whole-Space Heat Resolvent

Establishes the sharp `λ`-dependent a priori `Lᵖ(ℝ^N × ℝ)` bounds (`1 < p < ∞`) and exact
pointwise PDE for `smoothHeatResolvent lam g = G_λ ⋆ g` (`g ∈ C²_c(ℝ^N × ℝ)`):
1. Zero-order bound `‖G_λ ⋆ g‖_p ≤ λ⁻¹ ‖g‖_p`.
2. First-order spatial bound `‖∂_v (G_λ ⋆ g)‖_p ≤ C(N) ‖v‖ λ^{-1/2} ‖g‖_p`.
3. Uniform-in-`λ` second-order spatial bound `‖∂_v ∂_w (G_λ ⋆ g)‖_p ≤ C(N, p) ‖v‖ ‖w‖ ‖g‖_p`.
4. Exact pointwise PDE `∂_t u + λ u - Δ_x u = g` and uniform-in-`λ` time-derivative bound
   `‖∂_t (G_λ ⋆ g)‖_p ≤ C(N, p) ‖g‖_p`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TauCeti Real TopologicalSpace
open scoped Convolution ContDiff ENNReal Laplacian NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev ST (N : ℕ) := WithLp 2 (Euc N × ℝ)

/-! ### Section 1: Zero-order and first-order spatial `Lᵖ` bounds -/

section ZeroAndFirstOrder

/-- On compactly supported continuous functions, `smoothHeatResolvent lam g` agrees a.e. with
`convolutionLp` applied to `heatResolventKernel lam`. -/
theorem smoothHeatResolvent_ae_eq_convolutionLp {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    smoothHeatResolvent lam g =ᵐ[volume]
      convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam) volume
        ((hg.memLp_of_hasCompactSupport hgc).toLp g) := by
  filter_upwards [(convolutionLp_ae_eq_convolution hpt (integrable_heatResolventKernel hlam)
    (hg.memLp_of_hasCompactSupport hgc)).symm] with z hz
  rw [smoothHeatResolvent_apply, ← hz, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]

/-- Sharp zero-order `Lᵖ` bound `‖G_λ ⋆ g‖_p ≤ λ⁻¹ ‖g‖_p`. -/
theorem lpNorm_smoothHeatResolvent_le {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    lpNorm (smoothHeatResolvent lam g) p volume ≤ lam⁻¹ * lpNorm g p volume := by
  have hgLp : MemLp g p (volume : Measure (Euc N × ℝ)) := hg.memLp_of_hasCompactSupport hgc
  have hae := smoothHeatResolvent_ae_eq_convolutionLp hlam hpt hg hgc
  rw [← Lp.norm_eq_lpNorm_of_ae_eq hae.symm, ← Lp.norm_eq_lpNorm_of_ae_eq hgLp.coeFn_toLp]
  calc ‖convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam) volume (hgLp.toLp g)‖
      ≤ ‖convolutionLp (F := ℝ) (p := p) hpt (heatResolventKernel lam) volume‖ * ‖hgLp.toLp g‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (∫ q : Euc N × ℝ, ‖heatResolventKernel lam q‖) * ‖hgLp.toLp g‖ :=
        mul_le_mul_of_nonneg_right (norm_convolutionLp_le hpt _) (norm_nonneg _)
    _ = lam⁻¹ * ‖hgLp.toLp g‖ := by rw [integral_norm_heatResolventKernel hlam]

private lemma fderiv_slice_spatial_eq {N : ℕ} {g : Euc N × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (x v : Euc N) (s : ℝ) :
    fderiv ℝ (fun x' : Euc N => g (x', s)) x v = fderiv ℝ g (x, s) (v, 0) := by
  have hd : HasFDerivAt (fun x' : Euc N => (x', s))
      ((ContinuousLinearMap.id ℝ (Euc N)).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
  have hcomp := (hg.differentiable one_ne_zero (x, s)).hasFDerivAt.comp x hd
  change fderiv ℝ (g ∘ fun x' : Euc N => (x', s)) x v = fderiv ℝ g (x, s) (v, 0)
  rw [hcomp.fderiv]
  simp

private lemma hasCompactSupport_slice {N : ℕ} {g : Euc N × ℝ → ℝ}
    (hgc : HasCompactSupport g) (s : ℝ) :
    HasCompactSupport (fun x : Euc N => g (x, s)) :=
  HasCompactSupport.of_support_subset_isCompact (hgc.image continuous_fst)
    fun x hx => ⟨(x, s), subset_tsupport _ hx, rfl⟩

/-- First-order spatial directional derivative of `smoothHeatResolvent lam g` equals convolution
with `heatResolventGradKernel lam v`. -/
theorem fderiv_smoothHeatResolvent_spatial_eq {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (v : EuclideanSpace ℝ (Fin N)) (z : EuclideanSpace ℝ (Fin N) × ℝ) :
    fderiv ℝ (smoothHeatResolvent lam g) z (v, 0) =
      (heatResolventGradKernel lam v ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z := by
  let gv : Euc N × ℝ → ℝ := fun q => fderiv ℝ g q (v, 0)
  have hgv_cont : Continuous gv := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgv_supp : HasCompactSupport gv :=
    HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (v, 0))
  obtain ⟨B, hB⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨B₁, hB₁⟩ := hgv_cont.bounded_above_of_compact_support hgv_supp
  obtain ⟨_, _, hgrad⟩ := exists_integral_norm_heatResolventGradKernel_le (E := Euc N)
  have hgrad_int : Integrable (heatResolventGradKernel lam v) (volume : Measure (Euc N × ℝ)) :=
    (hgrad hlam v).1
  have hint_lhs : Integrable (fun q : Euc N × ℝ => heatResolventKernel lam q * gv (z - q))
      (volume : Measure (Euc N × ℝ)) :=
    integrable_kernel_mul_shift (integrable_heatResolventKernel hlam) hgv_cont hgv_supp z
  have hint_rhs : Integrable (fun q : Euc N × ℝ => heatResolventGradKernel lam v q * g (z - q))
      (volume : Measure (Euc N × ℝ)) := by
    refine (hgrad_int.norm.mul_const B).mono'
      ((measurable_heatResolventGradKernel lam v).aestronglyMeasurable.mul
        (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun q => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  rw [fderiv_smoothHeatResolvent_apply hlam hg hgc z (v, 0), smoothHeatResolvent_apply,
    convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]),
    integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  by_cases hτ : 0 < τ
  · simp only [heatResolventKernel_apply, heatResolventGradKernel_apply, hτ, ↓reduceIte,
      mul_assoc, integral_const_mul]
    congr 1
    let gτ : Euc N → ℝ := fun x' => g (x', z.2 - τ)
    have hgτ : ContDiff ℝ 1 gτ := hg.comp (contDiff_id.prodMk contDiff_const)
    have hgcτ : HasCompactSupport gτ := hasCompactSupport_slice hgc (z.2 - τ)
    have h1 := hgcτ.fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_heatKernel hτ).locallyIntegrable hgτ z.1 v
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h1
    have h2 : fderiv ℝ (heatKernel τ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gτ) z.1 v =
        ∫ y : Euc N, fderiv ℝ (heatKernel τ) y v * gτ (z.1 - y) := by
      have hconv := iteratedFDeriv_heatKernel_convolution (E := Euc N) hτ
        hgτ.continuous.aestronglyMeasurable (ae_of_all _ fun x' => hB (x', z.2 - τ)) 1 z.1
      have hev := congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Euc N) ℝ =>
        M ![v]) hconv
      rw [iteratedFDeriv_one_apply] at hev
      simp only [Matrix.cons_val_zero] at hev
      rw [hev]
      let evL : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Euc N) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Euc N) ℝ ![v]
      have hint_m : Integrable (fun y : Euc N =>
          (iteratedFDeriv ℝ 1 (heatKernel τ) y).smulRight (gτ (z.1 - y))) := by
        refine ((integrable_iteratedFDeriv_heatKernel (E := Euc N) hτ 1).norm.mul_const B).mono'
          ?_ (ae_of_all _ fun y => by
            rw [ContinuousMultilinearMap.norm_smulRight]
            exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
        exact (((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 => Euc N) ℝ).continuous.comp
          ((contDiff_heatKernel (E := Euc N) (k := ⊤) τ).continuous_iteratedFDeriv
            le_top)).clm_apply
          (hgτ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      change evL (∫ y : Euc N, (iteratedFDeriv ℝ 1 (heatKernel τ) y).smulRight (gτ (z.1 - y))) = _
      rw [← evL.integral_comp_comm hint_m]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [evL, ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_one_apply]
    calc ∫ y : Euc N, heatKernel τ y * gv (z.1 - y, z.2 - τ)
        = ∫ y : Euc N, heatKernel τ y * fderiv ℝ gτ (z.1 - y) v := by
            refine integral_congr_ae (ae_of_all _ fun y => ?_)
            dsimp only [gv, gτ]
            rw [fderiv_slice_spatial_eq hg]
      _ = fderiv ℝ (heatKernel τ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gτ) z.1 v := h1.symm
      _ = ∫ y : Euc N, fderiv ℝ (heatKernel τ) y v * gτ (z.1 - y) := h2
  · simp [heatResolventKernel_apply, heatResolventGradKernel_apply, hτ]

/-- Sharp first-order spatial `Lᵖ` bound `‖∂_v (G_λ ⋆ g)‖_p ≤ C(N) ‖v‖ λ^{-1/2} ‖g‖_p`. -/
theorem exists_lpNorm_fderiv_smoothHeatResolvent_spatial_le (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ⊤ →
      ∀ {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}, ContDiff ℝ 1 g → HasCompactSupport g →
      ∀ v : EuclideanSpace ℝ (Fin N),
        lpNorm (fun z => fderiv ℝ (smoothHeatResolvent lam g) z (v, 0)) p volume ≤
          C * ‖v‖ * lam ^ (-1 / 2 : ℝ) * lpNorm g p volume := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_norm_heatResolventGradKernel_le (E := Euc N)
  refine ⟨C, hC0, fun {lam} hlam {p} _ hpt {g} hg hgc v => ?_⟩
  have hgLp : MemLp g p (volume : Measure (Euc N × ℝ)) :=
    hg.continuous.memLp_of_hasCompactSupport hgc
  obtain ⟨hgrad_int, hgrad_bd⟩ := hC hlam v
  have hae : (fun z => fderiv ℝ (smoothHeatResolvent lam g) z (v, 0)) =ᵐ[volume]
      convolutionLp (F := ℝ) (p := p) hpt (heatResolventGradKernel lam v) volume (hgLp.toLp g) := by
    filter_upwards [(convolutionLp_ae_eq_convolution hpt hgrad_int hgLp).symm] with z hz
    rw [fderiv_smoothHeatResolvent_spatial_eq hlam hg hgc v z, hz]
  rw [← Lp.norm_eq_lpNorm_of_ae_eq hae.symm, ← Lp.norm_eq_lpNorm_of_ae_eq hgLp.coeFn_toLp]
  calc ‖convolutionLp (F := ℝ) (p := p) hpt (heatResolventGradKernel lam v) volume (hgLp.toLp g)‖
      ≤ ‖convolutionLp (F := ℝ) (p := p) hpt (heatResolventGradKernel lam v) volume‖ *
          ‖hgLp.toLp g‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (∫ q : Euc N × ℝ, ‖heatResolventGradKernel lam v q‖) * ‖hgLp.toLp g‖ :=
        mul_le_mul_of_nonneg_right (norm_convolutionLp_le hpt _) (norm_nonneg _)
    _ ≤ (C * ‖v‖ * lam ^ (-1 / 2 : ℝ)) * ‖hgLp.toLp g‖ :=
        mul_le_mul_of_nonneg_right hgrad_bd (norm_nonneg _)

end ZeroAndFirstOrder

/-! ### Section 2: Uniform-in-`λ` second-order spatial `Lᵖ` bound -/

section SecondOrder

private lemma fderiv_fderiv_slice_spatial_eq {N : ℕ} {g : Euc N × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x v w : Euc N) (s : ℝ) :
    fderiv ℝ (fun x' : Euc N => fderiv ℝ (fun y' : Euc N => g (y', s)) x' w) x v =
      fderiv ℝ (fun z' : Euc N × ℝ => fderiv ℝ g z' (w, 0)) (x, s) (v, 0) := by
  have h1 : (fun x' : Euc N => fderiv ℝ (fun y' : Euc N => g (y', s)) x' w) =
      fun x' : Euc N => fderiv ℝ g (x', s) (w, 0) :=
    funext fun x' => fderiv_slice_spatial_eq (hg.of_le (by norm_num)) x' w s
  rw [h1]
  have hgw : ContDiff ℝ 1 (fun z' : Euc N × ℝ => fderiv ℝ g z' (w, 0)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  exact fderiv_slice_spatial_eq hgw x v s

/-- Pointwise integration by parts for the time-truncated Hessian convolution: convolving `g`
with `heatResolventHessKernelTrunc lam eps v w` equals the time-truncated `G_λ`-convolution of
`∂_v ∂_w g`. -/
private lemma heatResolventHessKernelTrunc_conv_eq {N : ℕ} {lam eps : ℝ} (hlam : 0 < lam)
    (heps : 0 < eps) {g : Euc N × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (v w : Euc N) (z : Euc N × ℝ) :
    (heatResolventHessKernelTrunc lam eps v w ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) z =
      ∫ q : Euc N × ℝ,
        (if eps < q.2 then heatResolventKernel lam q *
          fderiv ℝ (fun z' => fderiv ℝ g z' (w, 0)) (z - q) (v, 0) else 0) := by
  let gvw : Euc N × ℝ → ℝ := fun z' => fderiv ℝ (fun z'' => fderiv ℝ g z'' (w, 0)) z' (v, 0)
  have hgw : ContDiff ℝ 1 (fun z'' : Euc N × ℝ => fderiv ℝ g z'' (w, 0)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgw_supp : HasCompactSupport (fun z'' : Euc N × ℝ => fderiv ℝ g z'' (w, 0)) :=
    HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (w, 0))
  have hgvw_cont : Continuous gvw := (hgw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgvw_supp : HasCompactSupport gvw :=
    HasCompactSupport.comp_left (hgw_supp.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (v, 0))
  obtain ⟨B, hB⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have htrunc_int := integrable_heatResolventHessKernelTrunc (E := Euc N) hlam heps v w
  have hint_lhs : Integrable (fun q : Euc N × ℝ =>
      heatResolventHessKernelTrunc lam eps v w q * g (z - q)) (volume : Measure (Euc N × ℝ)) := by
    refine (htrunc_int.norm.mul_const B).mono'
      ((measurable_heatResolventHessKernelTrunc lam heps.le v w).aestronglyMeasurable.mul
        (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun q => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
  have hint_full : Integrable (fun q : Euc N × ℝ => heatResolventKernel lam q * gvw (z - q))
      (volume : Measure (Euc N × ℝ)) :=
    integrable_kernel_mul_shift (integrable_heatResolventKernel hlam) hgvw_cont hgvw_supp z
  have hmeas_set : MeasurableSet {q : Euc N × ℝ | eps < q.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hint_rhs : Integrable (fun q : Euc N × ℝ =>
      if eps < q.2 then heatResolventKernel lam q * gvw (z - q) else 0)
      (volume : Measure (Euc N × ℝ)) :=
    (hint_full.indicator hmeas_set).congr (ae_of_all _ fun q => by
      simp [Set.indicator_apply])
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [Measure.volume_eq_prod, integral_prod_symm _ (by rwa [← Measure.volume_eq_prod]),
    integral_prod_symm _ (by rwa [← Measure.volume_eq_prod])]
  refine integral_congr_ae (ae_of_all _ fun τ => ?_)
  by_cases hτ : eps < τ
  · have hτ0 : 0 < τ := heps.trans hτ
    simp only [heatResolventHessKernelTrunc_apply, heatResolventKernel_apply, hτ, hτ0, ↓reduceIte,
      mul_assoc, integral_const_mul]
    congr 1
    let gτ : Euc N → ℝ := fun x' => g (x', z.2 - τ)
    have hgτ : ContDiff ℝ 2 gτ := hg.comp (contDiff_id.prodMk contDiff_const)
    have hgcτ : HasCompactSupport gτ := hasCompactSupport_slice hgc (z.2 - τ)
    have hsmooth : ContDiff ℝ 2 (heatKernel τ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gτ) :=
      (contDiff_heatKernel_convolution (E := Euc N) hτ0
        (ae_of_all _ fun x' => hB (x', z.2 - τ))).of_le (by simp)
    have h1 := hgcτ.fderiv_fderiv_convolution_right_apply (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_heatKernel hτ0).locallyIntegrable hgτ z.1 v w
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] at h1
    have h2 : iteratedFDeriv ℝ 2 (heatKernel τ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gτ) z.1
        ![v, w] =
        ∫ y : Euc N, iteratedFDeriv ℝ 2 (heatKernel τ) y ![v, w] * gτ (z.1 - y) := by
      have hconv := iteratedFDeriv_heatKernel_convolution (E := Euc N) hτ0
        hgτ.continuous.aestronglyMeasurable (ae_of_all _ fun x' => hB (x', z.2 - τ)) 2 z.1
      rw [hconv]
      let evL : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Euc N) ℝ →L[ℝ] ℝ :=
        ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Euc N) ℝ ![v, w]
      have hint_m : Integrable (fun y : Euc N =>
          (iteratedFDeriv ℝ 2 (heatKernel τ) y).smulRight (gτ (z.1 - y))) := by
        refine ((integrable_iteratedFDeriv_heatKernel (E := Euc N) hτ0 2).norm.mul_const B).mono'
          ?_ (ae_of_all _ fun y => by
            rw [ContinuousMultilinearMap.norm_smulRight]
            exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
        exact (((ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 2 => Euc N) ℝ).continuous.comp
          ((contDiff_heatKernel (E := Euc N) (k := ⊤) τ).continuous_iteratedFDeriv
            le_top)).clm_apply
          (hgτ.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      change evL (∫ y : Euc N, (iteratedFDeriv ℝ 2 (heatKernel τ) y).smulRight (gτ (z.1 - y))) = _
      rw [← evL.integral_comp_comm hint_m]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [evL, ContinuousMultilinearMap.smulRight_apply]
    calc ∫ y : Euc N, iteratedFDeriv ℝ 2 (heatKernel τ) y ![v, w] * gτ (z.1 - y)
        = iteratedFDeriv ℝ 2 (heatKernel τ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gτ) z.1
            ![v, w] := h2.symm
      _ = fderiv ℝ (fun y' => fderiv ℝ
            (heatKernel τ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gτ) y' w) z.1 v :=
          lsu_iterFDeriv2_eq_fderiv_fderiv hsmooth z.1 v w
      _ = ∫ y : Euc N, heatKernel τ y *
            fderiv ℝ (fun x' => fderiv ℝ gτ x' w) (z.1 - y) v := h1
      _ = ∫ y : Euc N, heatKernel τ y * gvw (z.1 - y, z.2 - τ) := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only [gvw, gτ]
          rw [fderiv_fderiv_slice_spatial_eq hg]
  · simp [heatResolventHessKernelTrunc_apply, hτ]

/-- Pointwise convergence of the truncated Hessian convolutions to `∂_v ∂_w (G_λ ⋆ g)`. -/
private lemma tendsto_heatResolventHessKernelTrunc_conv {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : Euc N × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (v w : Euc N) (z : Euc N × ℝ) :
    Tendsto (fun n : ℕ =>
        (heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] g) z)
      atTop (𝓝 (fderiv ℝ (fun z' => fderiv ℝ (smoothHeatResolvent lam g) z' (w, 0)) z (v, 0))) := by
  let gvw : Euc N × ℝ → ℝ := fun z' => fderiv ℝ (fun z'' => fderiv ℝ g z'' (w, 0)) z' (v, 0)
  have hgw : ContDiff ℝ 1 (fun z'' : Euc N × ℝ => fderiv ℝ g z'' (w, 0)) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hgw_supp : HasCompactSupport (fun z'' : Euc N × ℝ => fderiv ℝ g z'' (w, 0)) :=
    HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (w, 0))
  have hgvw_cont : Continuous gvw := (hgw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgvw_supp : HasCompactSupport gvw :=
    HasCompactSupport.comp_left (hgw_supp.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (v, 0))
  have hint : Integrable (fun q : Euc N × ℝ => heatResolventKernel lam q * gvw (z - q))
      (volume : Measure (Euc N × ℝ)) :=
    integrable_kernel_mul_shift (integrable_heatResolventKernel hlam) hgvw_cont hgvw_supp z
  rw [fderiv_fderiv_smoothHeatResolvent_apply hlam hg hgc z (v, 0) (w, 0),
    smoothHeatResolvent_apply]
  have hcongr : ∀ n : ℕ,
      (heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
          volume] g) z =
        ∫ q : Euc N × ℝ,
          (if ((n : ℝ) + 1)⁻¹ < q.2 then heatResolventKernel lam q * gvw (z - q) else 0) :=
    fun n => heatResolventHessKernelTrunc_conv_eq hlam (by positivity) hg hgc v w z
  simp_rw [hcongr]
  refine tendsto_integral_of_dominated_convergence
    (fun q => ‖heatResolventKernel lam q * gvw (z - q)‖) ?_ hint.norm ?_ ?_
  · intro n
    have hm : MeasurableSet {q : Euc N × ℝ | ((n : ℝ) + 1)⁻¹ < q.2} :=
      measurableSet_lt measurable_const measurable_snd
    exact (hint.aestronglyMeasurable.indicator hm).congr (ae_of_all _ fun q => by
      simp [Set.indicator_apply])
  · intro n
    refine ae_of_all _ fun q => ?_
    split_ifs
    · exact le_rfl
    · simp
  · refine ae_of_all _ fun q => ?_
    by_cases hq : 0 < q.2
    · have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ < q.2 :=
        h0.eventually (Iio_mem_nhds hq)
      refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
      simp [hn, gvw]
    · have hev : ∀ n : ℕ, ¬ (((n : ℝ) + 1)⁻¹ < q.2) := fun n => by
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
      have hzero : heatResolventKernel lam q * gvw (z - q) = 0 := by
        simp [heatResolventKernel_apply, hq]
      rw [hzero]
      simp [hev]

/-- **Uniform-in-`λ` second-order spatial `Lᵖ` bound** (`1 < p < ∞`):
`‖∂_v ∂_w (G_λ ⋆ g)‖_p ≤ C(N, p) ‖v‖ ‖w‖ ‖g‖_p` for all `λ > 0` and `g ∈ C²_c(ℝ^N × ℝ)`. -/
theorem exists_lpNorm_fderiv_fderiv_smoothHeatResolvent_spatial_le (N : ℕ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}, ContDiff ℝ 2 g → HasCompactSupport g →
      ∀ v w : EuclideanSpace ℝ (Fin N),
        lpNorm (fun z => fderiv ℝ (fun z' => fderiv ℝ (smoothHeatResolvent lam g) z' (w, 0)) z
            (v, 0)) p volume ≤
          C * ‖v‖ * ‖w‖ * lpNorm g p volume := by
  obtain ⟨C, hC0, hC⟩ := exists_heatResolventHessOp_lp N hp1 hpt
  refine ⟨C, hC0, fun {lam} hlam {g} hg hgc v w => ?_⟩
  obtain ⟨S, hS_norm, hS_eq⟩ := hC hlam v w
  have hmp := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
  have hgLp : MemLp g p (volume : Measure (Euc N × ℝ)) :=
    hg.continuous.memLp_of_hasCompactSupport hgc
  let gC : ST N → ℂ := fun z => (g (WithLp.ofLp z) : ℂ)
  have hgC_cont : Continuous gC :=
    Complex.continuous_ofReal.comp
      (hg.continuous.comp (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ).continuous)
  have hgC_supp : HasCompactSupport gC := by
    have hcomp : HasCompactSupport (g ∘ (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ)) :=
      hgc.comp_homeomorph (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ).toHomeomorph
    exact HasCompactSupport.comp_left hcomp Complex.ofReal_zero
  have hgC2 : MemLp gC 2 (volume : Measure (ST N)) := hgC_cont.memLp_of_hasCompactSupport hgC_supp
  let hvw : Euc N × ℝ → ℝ :=
    fun z => fderiv ℝ (fun z' => fderiv ℝ (smoothHeatResolvent lam g) z' (w, 0)) z (v, 0)
  let Fn : ℕ → Lp ℂ 2 (volume : Measure (ST N)) := fun n =>
    convolutionLp (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
      (fun z : ST N => heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
      (volume : Measure (ST N)) (hgC2.toLp gC)
  have hL2_tendsto : Tendsto Fn atTop (𝓝 (heatResolventHessOpL2 hlam v w (hgC2.toLp gC))) :=
    tendsto_convolutionLp_heatResolventHessKernelTrunc hlam v w (hgC2.toLp gC)
  have hmeas_tendsto : TendstoInMeasure (volume : Measure (ST N)) (fun n z => Fn n z) atTop
      (fun z => heatResolventHessOpL2 hlam v w (hgC2.toLp gC) z) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      ((tendsto_iff_edist_tendsto_0.1 hL2_tendsto).congr fun n => Lp.edist_def (Fn n) _)
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas_tendsto.exists_seq_tendsto_ae
  have hFn_ae : ∀ n : ℕ, (Fn n : ST N → ℂ) =ᵐ[volume]
      fun z : ST N =>
        (((heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
            volume] g) (WithLp.ofLp z) : ℝ) : ℂ) := by
    intro n
    have hk : Integrable (fun z : ST N =>
        heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp z))
        (volume : Measure (ST N)) :=
      hmp.integrable_comp_of_integrable
        (integrable_heatResolventHessKernelTrunc hlam (by positivity) v w)
    obtain ⟨B, hB⟩ := hg.continuous.bounded_above_of_compact_support hgc
    filter_upwards [convolutionLp_ae_eq_convolution (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
      hk hgC2] with z hz
    rw [hz, convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, gC, Complex.real_smul]
    have hofReal : (∫ q : ST N,
        ((heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q) : ℝ) : ℂ) *
          (g (WithLp.ofLp (z - q)) : ℂ)) =
        (((∫ q : ST N,
          heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q) *
            g (WithLp.ofLp z - WithLp.ofLp q)) : ℝ) : ℂ) := by
      have hint_real : Integrable (fun q : ST N =>
          heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q) *
            g (WithLp.ofLp z - WithLp.ofLp q)) (volume : Measure (ST N)) :=
        (hk.norm.mul_const B).mono'
          (hk.aestronglyMeasurable.mul
            (hg.continuous.comp (continuous_const.sub
              (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ).continuous)).aestronglyMeasurable)
          (ae_of_all _ fun q => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
      have h1 : (∫ q : ST N,
          ((heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q) : ℝ) : ℂ) *
            (g (WithLp.ofLp (z - q)) : ℂ)) =
          ∫ q : ST N, Complex.ofRealCLM
            (heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w (WithLp.ofLp q) *
              g (WithLp.ofLp z - WithLp.ofLp q)) :=
        integral_congr_ae (ae_of_all _ fun q => (Complex.ofReal_mul _ _).symm)
      rw [h1, Complex.ofRealCLM.integral_comp_comm hint_real]
      rfl
    rw [hofReal]
    congr 1
    exact hmp.integral_comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc N) ℝ).toHomeomorph.measurableEmbedding
      (fun q : Euc N × ℝ =>
        heatResolventHessKernelTrunc lam ((n : ℝ) + 1)⁻¹ v w q * g (WithLp.ofLp z - q))
  have hFn_all : ∀ᵐ z ∂(volume : Measure (ST N)), ∀ k : ℕ,
      Fn (ns k) z =
        (((heatResolventHessKernelTrunc lam ((ns k : ℝ) + 1)⁻¹ v w
            ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (WithLp.ofLp z) : ℝ) : ℂ) :=
    ae_all_iff.mpr fun k => hFn_ae (ns k)
  have hvw_C : (fun z : ST N => (hvw (WithLp.ofLp z) : ℂ)) =ᵐ[volume]
      heatResolventHessOpL2 hlam v w (hgC2.toLp gC) := by
    filter_upwards [hns_ae, hFn_all] with z hlim hval
    have hpt_lim : Tendsto (fun k : ℕ => Fn (ns k) z) atTop (𝓝 (hvw (WithLp.ofLp z) : ℂ)) := by
      have hbase := (Complex.continuous_ofReal.tendsto (hvw (WithLp.ofLp z))).comp
        ((tendsto_heatResolventHessKernelTrunc_conv hlam hg hgc v w (WithLp.ofLp z)).comp
          hns_mono.tendsto_atTop)
      exact hbase.congr fun k => (hval k).symm
    exact tendsto_nhds_unique hpt_lim hlim
  have hvw_S_ST : (fun z : ST N => hvw (WithLp.ofLp z)) =ᵐ[volume]
      fun z : ST N => S (hgLp.toLp g) (WithLp.ofLp z) := by
    filter_upwards [hvw_C, hS_eq hgC2 hgLp] with z h1 h2
    exact Complex.ofReal_injective (h1.trans h2.symm)
  have hvw_S : hvw =ᵐ[volume] S (hgLp.toLp g) := by
    have hmp_symm := (WithLp.volume_preserving_toLp (U := Euc N) (V := ℝ))
    filter_upwards [hmp_symm.quasiMeasurePreserving.ae_eq_comp hvw_S_ST] with z hz
    exact hz
  rw [← Lp.norm_eq_lpNorm_of_ae_eq hvw_S.symm, ← Lp.norm_eq_lpNorm_of_ae_eq hgLp.coeFn_toLp]
  calc ‖S (hgLp.toLp g)‖ ≤ ‖S‖ * ‖hgLp.toLp g‖ := S.le_opNorm _
    _ ≤ (C * ‖v‖ * ‖w‖) * ‖hgLp.toLp g‖ := mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _)

end SecondOrder

/-! ### Section 3: Exact pointwise PDE and uniform-in-`λ` time-derivative bound -/

section PointwisePDE

private lemma exists_abs_laplacian_heatKernel_le {N : ℕ} {t : ℝ} (ht : 0 < t) :
    ∃ B, 0 ≤ B ∧ ∀ s, t / 2 < s → s ≤ 2 * t → ∀ y : Euc N,
      |Δ (heatKernel s : Euc N → ℝ) y| ≤ B * heatKernel (2 * (2 * t)) y := by
  have h2t : 0 < 2 * t := by positivity
  obtain ⟨C, hC₀, hC⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := Euc N) h2t 2
  set d : ℝ := (finrank ℝ (Euc N) : ℝ)
  refine ⟨(1 / t ^ 2 + d / t) * 4 ^ (d / 2) * C, by positivity, fun s hs hs' y => ?_⟩
  have hs₀ : 0 < s := by linarith
  have hKs := heatKernel_pos hs₀ y
  have hcoef : |‖y‖ ^ 2 / (4 * s ^ 2) - d / (2 * s)| ≤ (1 / t ^ 2 + d / t) * (1 + ‖y‖) ^ 2 := by
    have h₁ : ‖y‖ ^ 2 / (4 * s ^ 2) ≤ ‖y‖ ^ 2 / t ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have h₂ : d / (2 * s) ≤ d / t := div_le_div_of_nonneg_left (by positivity) ht (by linarith)
    have h₃ : ‖y‖ ^ 2 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
    have h₄ : 1 ≤ (1 + ‖y‖) ^ 2 := by nlinarith [norm_nonneg y]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    calc ‖y‖ ^ 2 / (4 * s ^ 2) + d / (2 * s) ≤ ‖y‖ ^ 2 / t ^ 2 + d / t := add_le_add h₁ h₂
      _ ≤ (1 + ‖y‖) ^ 2 / t ^ 2 + d / t * (1 + ‖y‖) ^ 2 :=
          add_le_add (div_le_div_of_nonneg_right h₃ (by positivity))
            (le_mul_of_one_le_right (by positivity) h₄)
      _ = (1 / t ^ 2 + d / t) * (1 + ‖y‖) ^ 2 := by ring
  have hKcomp : heatKernel s y ≤ 4 ^ (d / 2) * heatKernel (2 * t) y :=
    (heatKernel_le_mul_heatKernel hs₀ hs' y).trans <| mul_le_mul_of_nonneg_right
      (rpow_le_rpow (by positivity) ((div_le_iff₀ hs₀).2 (by linarith)) (by positivity))
      (heatKernel_pos h2t y).le
  rw [laplacian_heatKernel, abs_mul, abs_of_pos hKs]
  calc |‖y‖ ^ 2 / (4 * s ^ 2) - d / (2 * s)| * heatKernel s y
      ≤ (1 / t ^ 2 + d / t) * (1 + ‖y‖) ^ 2 * (4 ^ (d / 2) * heatKernel (2 * t) y) :=
        mul_le_mul hcoef hKcomp hKs.le (by positivity)
    _ = (1 / t ^ 2 + d / t) * 4 ^ (d / 2) * ((1 + ‖y‖) ^ 2 * heatKernel (2 * t) y) := by ring
    _ ≤ (1 / t ^ 2 + d / t) * 4 ^ (d / 2) * (C * heatKernel (2 * (2 * t)) y) :=
        mul_le_mul_of_nonneg_left (hC y) (by positivity)
    _ = (1 / t ^ 2 + d / t) * 4 ^ (d / 2) * C * heatKernel (2 * (2 * t)) y := by ring

/-- Derivative in `τ > 0` of `τ ↦ ∫ y, heatKernel τ y * g (x - y, t - τ)`. -/
private lemma hasDerivAt_heatKernel_shift_conv {N : ℕ} {g : Euc N × ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (x : Euc N) (t : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (fun s : ℝ => ∫ y : Euc N, heatKernel s y * g (x - y, t - s))
      ((∫ y : Euc N, heatKernel τ y * Δ (fun x' => g (x', t - τ)) (x - y)) -
        ∫ y : Euc N, heatKernel τ y * fderiv ℝ g (x - y, t - τ) (0, 1)) τ := by
  let gt : Euc N × ℝ → ℝ := fun z => fderiv ℝ g z (0, 1)
  have hgt_cont : Continuous gt :=
    ((hg.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgt_supp : HasCompactSupport gt :=
    HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1))
  obtain ⟨M₀, hM₀⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨M₁, hM₁⟩ := hgt_cont.bounded_above_of_compact_support hgt_supp
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (0, 0))
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ (0, 0))
  obtain ⟨B, hB₀, hB⟩ := exists_abs_laplacian_heatKernel_le (N := N) hτ
  have hball : ∀ s ∈ ball τ (τ / 2), τ / 2 < s ∧ s ≤ 2 * τ := fun s hs => by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hΔ_cont : Continuous (Δ (heatKernel τ : Euc N → ℝ)) := by
    rw [show Δ (heatKernel τ : Euc N → ℝ) = fun y => (‖y‖ ^ 2 / (4 * τ ^ 2) -
      finrank ℝ (Euc N) / (2 * τ)) * heatKernel τ y from funext (laplacian_heatKernel τ)]
    exact (((continuous_norm.pow 2).div_const _).sub continuous_const).mul
      (contDiff_heatKernel τ (k := 0)).continuous
  set d : ℝ := (finrank ℝ (Euc N) : ℝ)
  have hK_bd : ∀ s, τ / 2 < s → s ≤ 2 * τ → ∀ y : Euc N,
      heatKernel s y ≤ 4 ^ (d / 2) * heatKernel (2 * τ) y := fun s hs hs' y =>
    (heatKernel_le_mul_heatKernel (by linarith) hs' y).trans <| mul_le_mul_of_nonneg_right
      (rpow_le_rpow (div_nonneg (by positivity) (by linarith))
        ((div_le_iff₀ (by linarith)).2 (by linarith))
        (div_nonneg (Nat.cast_nonneg _) zero_le_two))
      (heatKernel_pos (by positivity) y).le
  have hbound_int : Integrable (fun y : Euc N =>
      B * heatKernel (2 * (2 * τ)) y * M₀ + 4 ^ (d / 2) * heatKernel (2 * τ) y * M₁) :=
    (((integrable_heatKernel (t := 2 * (2 * τ)) (by positivity)).const_mul B).mul_const M₀).add
      (((integrable_heatKernel (t := 2 * τ) (by positivity)).const_mul (4 ^ (d / 2))).mul_const M₁)
  have hint1 : Integrable (fun y : Euc N => Δ (heatKernel τ : Euc N → ℝ) y * g (x - y, t - τ)) := by
    refine (((integrable_heatKernel (t := 2 * (2 * τ)) (by positivity)).const_mul B).mul_const
      M₀).mono'
      (hΔ_cont.mul (hg.continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hB τ (by linarith) (by linarith) y) (hM₀ _) (norm_nonneg _)
          (mul_nonneg hB₀ (heatKernel_pos (by positivity) y).le))
  have hint2 : Integrable (fun y : Euc N => heatKernel τ y * gt (x - y, t - τ)) := by
    refine ((integrable_heatKernel hτ).mul_const M₁).mono'
      (((contDiff_heatKernel τ (k := 0)).continuous).mul (hgt_cont.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hτ y).le]
        exact mul_le_mul_of_nonneg_left (hM₁ _) (heatKernel_pos hτ y).le)
  have hderiv_raw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds τ (half_pos hτ))
    (F := fun s (y : Euc N) => heatKernel s y * g (x - y, t - s))
    (F' := fun s (y : Euc N) =>
      Δ (heatKernel s : Euc N → ℝ) y * g (x - y, t - s) -
        heatKernel s y * gt (x - y, t - s))
    (bound := fun y : Euc N =>
      B * heatKernel (2 * (2 * τ)) y * M₀ + 4 ^ (d / 2) * heatKernel (2 * τ) y * M₁)
    (Eventually.of_forall fun s =>
      (((contDiff_heatKernel s (k := 0)).continuous).mul (hg.continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable)
    (((integrable_heatKernel hτ).mul_const M₀).mono'
      (((contDiff_heatKernel τ (k := 0)).continuous).mul
        (hg.continuous.comp
          ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hτ y).le]
        exact mul_le_mul_of_nonneg_left (hM₀ _) (heatKernel_pos hτ y).le))
    (hint1.sub hint2).aestronglyMeasurable
    (ae_of_all _ fun y s hs => by
      have hs1 := (hball s hs).1
      have hs2 := (hball s hs).2
      have hs0 : 0 < s := by linarith
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hB s hs1 hs2 y) (hM₀ _) (norm_nonneg _)
          (mul_nonneg hB₀ (heatKernel_pos (by positivity) y).le)
      · rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hs0 y).le]
        exact mul_le_mul (hK_bd s hs1 hs2 y) (hM₁ _) (norm_nonneg _)
          (mul_nonneg (by positivity) (heatKernel_pos (by positivity) y).le))
    hbound_int
    (ae_of_all _ fun y s hs => by
      have hs0 : 0 < s := by linarith [(hball s hs).1]
      have hd1 : HasDerivAt (fun r => heatKernel r y) (Δ (heatKernel s : Euc N → ℝ) y) s :=
        hasDerivAt_heatKernel hs0 y
      have hd2 : HasDerivAt (fun r => g (x - y, t - r)) (-gt (x - y, t - s)) s := by
        have hd_sub : HasDerivAt (fun r : ℝ => t - r) (-1) s := (hasDerivAt_id s).const_sub t
        have hpath : HasDerivAt (fun r : ℝ => (x - y, t - r)) (0, -1) s :=
          (hasDerivAt_const s (x - y)).prodMk hd_sub
        have hcomp := ((hg.of_le (by norm_num)).differentiable one_ne_zero
          (x - y, t - s)).hasFDerivAt.comp_hasDerivAt s hpath
        have hneg : fderiv ℝ g (x - y, t - s) (0, -1) = -gt (x - y, t - s) := by
          have : ((0 : Euc N), (-1 : ℝ)) = -(0, 1) := by ext <;> simp
          rw [this, map_neg]
        rw [hneg] at hcomp
        exact hcomp
      convert hd1.mul hd2 using 1
      ring)).2
  rw [integral_sub hint1 hint2] at hderiv_raw
  have hlap_eq : ∫ y : Euc N, Δ (heatKernel τ : Euc N → ℝ) y * g (x - y, t - τ) =
      ∫ y : Euc N, heatKernel τ y * Δ (fun x' => g (x', t - τ)) (x - y) := by
    let gτ : Euc N → ℝ := fun x' => g (x', t - τ)
    have hgτ : ContDiff ℝ 2 gτ := hg.comp (contDiff_id.prodMk contDiff_const)
    have hgcτ : HasCompactSupport gτ := hasCompactSupport_slice hgc (t - τ)
    have hA := laplacian_heatKernel_convolution (E := Euc N) hτ
      hgτ.continuous.aestronglyMeasurable (ae_of_all _ fun x' => hM₀ (x', t - τ)) x
    have hB := hgcτ.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_heatKernel hτ).locallyIntegrable hgτ
    have hC : (Δ (heatKernel τ : Euc N → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gτ) x =
        (heatKernel τ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Δ gτ) x := by
      rw [← hA, hB]
    simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hC
  rwa [hlap_eq] at hderiv_raw

/-- **Exact pointwise PDE for `smoothHeatResolvent`**: for every `λ > 0` and `g ∈ C²_c(ℝ^N × ℝ)`,
`∂_t u(x, t) + λ u(x, t) - Δ_x u(x, t) = g(x, t)` everywhere on `ℝ^N × ℝ`. -/
theorem pde_smoothHeatResolvent {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    fderiv ℝ (smoothHeatResolvent lam g) (x, t) (0, 1) +
      lam * smoothHeatResolvent lam g (x, t) -
      Δ (fun y => smoothHeatResolvent lam g (y, t)) x = g (x, t) := by
  let gt : Euc N × ℝ → ℝ := fun z => fderiv ℝ g z (0, 1)
  have hgt_cont : Continuous gt :=
    ((hg.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgt_supp : HasCompactSupport gt :=
    HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1))
  let glap : Euc N × ℝ → ℝ := fun z => Δ (fun x' => g (x', z.2)) z.1
  have hglap_eq : ∀ z : Euc N × ℝ, glap z =
      ∑ i : Fin N, fderiv ℝ (fun z' => fderiv ℝ g z' (EuclideanSpace.single i 1, 0)) z
        (EuclideanSpace.single i 1, 0) := fun z => laplacian_slice_eq_sum hg z.1 z.2
  have hglap_fun : glap = ∑ i : Fin N, fun z : Euc N × ℝ =>
      fderiv ℝ (fun z' => fderiv ℝ g z' (EuclideanSpace.single i 1, 0)) z
        (EuclideanSpace.single i 1, 0) := by
    ext z; simp only [Finset.sum_apply]; exact hglap_eq z
  have hglap_cont : Continuous glap := by
    rw [hglap_fun]
    refine Finset.sum_induction _ Continuous (fun _ _ ha hb => ha.add hb) continuous_const
      fun i _ => ?_
    have hi : ContDiff ℝ 1 (fun z' : Euc N × ℝ => fderiv ℝ g z' (EuclideanSpace.single i 1, 0)) :=
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (hi.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hglap_supp : HasCompactSupport glap := by
    rw [hglap_fun]
    refine HasCompactSupport.finset_sum fun i _ => ?_
    have hsi : HasCompactSupport (fun z' : Euc N × ℝ =>
        fderiv ℝ g z' (EuclideanSpace.single i 1, 0)) :=
      HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
        (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (EuclideanSpace.single i 1, 0))
    exact HasCompactSupport.comp_left (hsi.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (EuclideanSpace.single i 1, 0))
  obtain ⟨M₀, hM₀⟩ := hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨M₁, hM₁⟩ := hgt_cont.bounded_above_of_compact_support hgt_supp
  obtain ⟨M₂, hM₂⟩ := hglap_cont.bounded_above_of_compact_support hglap_supp
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (0, 0))
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ (0, 0))
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ (0, 0))
  -- Choose `R > 0` large enough that `tsupport g` lies strictly above `t - R` in time.
  obtain ⟨B_t, hB_t⟩ := (hgc.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := |t| + |B_t| + 1
  have hR_pos : 0 < R := by positivity
  have hvanish_time : ∀ τ : ℝ, R ≤ τ → ∀ y : Euc N, (y, t - τ) ∉ tsupport g := by
    intro τ hτ y hmem
    have hmem2 : t - τ ∈ closedBall (0 : ℝ) B_t := hB_t ⟨(y, t - τ), hmem, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hmem2
    have h1 : -B_t ≤ t - τ := (abs_le.1 hmem2).1
    have h2 : t ≤ |t| := le_abs_self t
    have h3 : B_t ≤ |B_t| := le_abs_self B_t
    linarith
  -- Define `F(τ) = exp(-λ τ) ∫ y, K_τ(y) g(x - y, t - τ)`.
  let F : ℝ → ℝ := fun τ => Real.exp (-lam * τ) * ∫ y : Euc N, heatKernel τ y * g (x - y, t - τ)
  let F' : ℝ → ℝ := fun τ => Real.exp (-lam * τ) * (
      (∫ y : Euc N, heatKernel τ y * glap (x - y, t - τ)) -
      (∫ y : Euc N, heatKernel τ y * gt (x - y, t - τ)) -
      lam * (∫ y : Euc N, heatKernel τ y * g (x - y, t - τ)))
  have hF_deriv : ∀ τ ∈ Ioo 0 R, HasDerivAt F (F' τ) τ := fun τ hτ => by
    have hd_exp : HasDerivAt (fun s => Real.exp (-lam * s)) (-lam * Real.exp (-lam * τ)) τ := by
      simpa [mul_comm] using ((hasDerivAt_id τ).const_mul (-lam)).exp
    have hd_conv := hasDerivAt_heatKernel_shift_conv hg hgc x t hτ.1
    have hprod := hd_exp.mul hd_conv
    convert hprod using 1
    simp only [F', glap]; ring
  -- Limit at `0⁺`: `F(τ) → g(x, t)`.
  have hF_zero : Tendsto F (𝓝[>] 0) (𝓝 (g (x, t))) := by
    have hexp0 : Tendsto (fun τ : ℝ => Real.exp (-lam * τ)) (𝓝[>] 0) (𝓝 1) := by
      have h : Continuous (fun τ : ℝ => Real.exp (-lam * τ)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hconv0 : Tendsto (fun τ : ℝ => ∫ y : Euc N, heatKernel τ y * g (x - y, t - τ))
        (𝓝[>] 0) (𝓝 (g (x, t))) := by
      have hstat : Tendsto (fun τ : ℝ => (heatKernel τ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          (fun y => g (y, t))) x) (𝓝[>] 0) (𝓝 (g (x, t))) :=
        (tendsto_heatKernel_convolution (E := Euc N)
          (hg.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun y => hM₀ (y, t))
          (hg.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt).comp
          (tendsto_id.prodMk tendsto_const_nhds)
      have hdiff0 : Tendsto (fun τ : ℝ =>
          (∫ y : Euc N, heatKernel τ y * g (x - y, t - τ)) -
            (heatKernel τ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => g (y, t))) x)
          (𝓝[>] 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hpos : 0 < ε / (M₁ + 1) := div_pos hε (by linarith)
        filter_upwards [Ioo_mem_nhdsGT hpos] with τ hτ
        rw [Real.dist_eq, sub_zero]
        have hint_a : Integrable (fun y : Euc N => heatKernel τ y * g (x - y, t - τ)) :=
          ((integrable_heatKernel hτ.1).mul_const M₀).mono'
            (((contDiff_heatKernel τ (k := 0)).continuous).mul (hg.continuous.comp
              ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
            (ae_of_all _ fun y => by
              rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hτ.1 y).le]
              exact mul_le_mul_of_nonneg_left (hM₀ _) (heatKernel_pos hτ.1 y).le)
        have hint_b : Integrable (fun y : Euc N => heatKernel τ y * g (x - y, t)) :=
          ((integrable_heatKernel hτ.1).mul_const M₀).mono'
            (((contDiff_heatKernel τ (k := 0)).continuous).mul (hg.continuous.comp
              ((continuous_const.sub continuous_id).prodMk continuous_const))).aestronglyMeasurable
            (ae_of_all _ fun y => by
              rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hτ.1 y).le]
              exact mul_le_mul_of_nonneg_left (hM₀ _) (heatKernel_pos hτ.1 y).le)
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← integral_sub hint_a hint_b]
        have hsub_le : ∀ y : Euc N,
            ‖heatKernel τ y * g (x - y, t - τ) - heatKernel τ y * g (x - y, t)‖ ≤
              heatKernel τ y * (M₁ * τ) := fun y => by
          rw [← mul_sub, norm_mul, Real.norm_of_nonneg (heatKernel_pos hτ.1 y).le]
          refine mul_le_mul_of_nonneg_left ?_ (heatKernel_pos hτ.1 y).le
          have hderiv_r : ∀ r : ℝ,
              HasDerivAt (fun r' : ℝ => g (x - y, r')) (gt (x - y, r)) r := fun r =>
            ((hg.of_le (by norm_num)).differentiable one_ne_zero
              (x - y, r)).hasFDerivAt.comp_hasDerivAt r
              ((hasDerivAt_const r (x - y)).prodMk (hasDerivAt_id r))
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun r => g (x - y, r)) (f' := fun r => gt (x - y, r))
            (s := Icc (t - τ) t) (C := M₁)
            (fun r _ => (hderiv_r r).hasDerivWithinAt)
            (fun r _ => hM₁ (x - y, r)) (convex_Icc _ _)
            (left_mem_Icc.2 (by linarith [hτ.1])) (right_mem_Icc.2 (by linarith [hτ.1]))
          rw [norm_sub_rev, show t - (t - τ) = τ by ring,
            Real.norm_of_nonneg hτ.1.le] at hmvt
          exact hmvt
        calc |∫ y : Euc N, (heatKernel τ y * g (x - y, t - τ) - heatKernel τ y * g (x - y, t))|
            ≤ ∫ y : Euc N, heatKernel τ y * (M₁ * τ) :=
              norm_integral_le_of_norm_le ((integrable_heatKernel hτ.1).mul_const _)
                (ae_of_all _ hsub_le)
          _ = M₁ * τ := by rw [integral_mul_const, integral_heatKernel hτ.1, one_mul]
          _ ≤ (M₁ + 1) * τ := mul_le_mul_of_nonneg_right (by linarith) hτ.1.le
          _ < (M₁ + 1) * (ε / (M₁ + 1)) := mul_lt_mul_of_pos_left hτ.2 (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
      simpa using hdiff0.add hstat
    simpa [F] using hexp0.mul hconv0
  -- Limit at `R⁻`: `F(R) = 0`.
  have hF_R : Tendsto F (𝓝[<] R) (𝓝 0) := by
    have hcontR : ContinuousAt F R := by
      have hd_exp : HasDerivAt (fun s => Real.exp (-lam * s)) (-lam * Real.exp (-lam * R)) R := by
        simpa [mul_comm] using ((hasDerivAt_id R).const_mul (-lam)).exp
      exact (hd_exp.mul (hasDerivAt_heatKernel_shift_conv hg hgc x t hR_pos)).continuousAt
    have hFR0 : F R = 0 := by
      have h0 : ∀ y : Euc N, g (x - y, t - R) = 0 := fun y =>
        image_eq_zero_of_notMem_tsupport (hvanish_time R le_rfl (x - y))
      simp [F, h0]
    rw [← hFR0]
    exact hcontR.tendsto.mono_left nhdsWithin_le_nhds
  -- Integrability of `F'` on `(0, R)` and identification with the full `(0, ∞)` integral.
  have hint_g := integrable_kernel_mul_shift (integrable_heatResolventKernel hlam) hg.continuous
    hgc (x, t)
  have hint_gt := integrable_kernel_mul_shift (integrable_heatResolventKernel hlam) hgt_cont
    hgt_supp (x, t)
  have hint_glap := integrable_kernel_mul_shift (integrable_heatResolventKernel hlam) hglap_cont
    hglap_supp (x, t)
  have hint_g' : Integrable (fun q : Euc N × ℝ => heatResolventKernel lam q * g ((x, t) - q))
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have hint_gt' : Integrable (fun q : Euc N × ℝ => heatResolventKernel lam q * gt ((x, t) - q))
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have hint_glap' : Integrable (fun q : Euc N × ℝ => heatResolventKernel lam q * glap ((x, t) - q))
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    rwa [← Measure.volume_eq_prod]
  have hF'_int_full : IntegrableOn F' (Ioi 0) volume := by
    have h1 := hint_glap'.integral_prod_right.integrableOn (s := Ioi 0)
    have h2 := hint_gt'.integral_prod_right.integrableOn (s := Ioi 0)
    have h3 := (hint_g'.integral_prod_right.const_mul lam).integrableOn (s := Ioi 0)
    refine ((h1.sub h2).sub h3).congr_fun (fun τ hτ => ?_) measurableSet_Ioi
    simp only [F', Pi.sub_apply, Prod.mk_sub_mk, heatResolventKernel_apply, mem_Ioi.1 hτ,
      ↓reduceIte, mul_assoc, integral_const_mul, mul_sub]
    ring
  have hF'_int : IntervalIntegrable F' volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).2
      (hF'_int_full.mono_set Ioc_subset_Ioi_self)
  have hFTC : ∫ τ in (0 : ℝ)..R, F' τ = 0 - g (x, t) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR_pos hF_deriv hF'_int hF_zero hF_R
  -- `F' τ = 0` for `τ ≥ R` because `g`, `gt`, `glap` vanish outside `tsupport g`.
  have hF'_vanish : ∀ τ : ℝ, R ≤ τ → F' τ = 0 := fun τ hτ => by
    have h1 : ∀ y : Euc N, g (x - y, t - τ) = 0 := fun y =>
      image_eq_zero_of_notMem_tsupport (hvanish_time τ hτ (x - y))
    have h2 : ∀ y : Euc N, gt (x - y, t - τ) = 0 := fun y => by
      have hsub : tsupport gt ⊆ tsupport g :=
        (tsupport_comp_subset (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1))
          (by simp) (fderiv ℝ g)).trans (tsupport_fderiv_subset ℝ)
      exact image_eq_zero_of_notMem_tsupport fun h => hvanish_time τ hτ (x - y) (hsub h)
    have h3 : ∀ y : Euc N, glap (x - y, t - τ) = 0 := fun y => by
      rw [hglap_eq]
      refine Finset.sum_eq_zero fun i _ => ?_
      let gi : Euc N × ℝ → ℝ := fun z' => fderiv ℝ g z' (EuclideanSpace.single i 1, 0)
      have hsub1 : tsupport gi ⊆ tsupport g :=
        (tsupport_comp_subset
          (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (EuclideanSpace.single i 1, 0))
          (by simp) (fderiv ℝ g)).trans (tsupport_fderiv_subset ℝ)
      have hsub2 : tsupport (fun z : Euc N × ℝ =>
          fderiv ℝ gi z (EuclideanSpace.single i 1, 0)) ⊆ tsupport g :=
        ((tsupport_comp_subset
          (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (EuclideanSpace.single i 1, 0))
          (by simp) (fderiv ℝ gi)).trans (tsupport_fderiv_subset ℝ)).trans hsub1
      exact image_eq_zero_of_notMem_tsupport
        (f := fun z => fderiv ℝ gi z (EuclideanSpace.single i 1, 0))
        fun h => hvanish_time τ hτ (x - y) (hsub2 h)
    simp [F', h1, h2, h3]
  have hFTC_full : ∫ τ in Ioi (0 : ℝ), F' τ = -g (x, t) := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 R ∪ Ioi R := (Set.Ioc_union_Ioi_eq_Ioi hR_pos.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) R) (Ioi R) := Set.Ioc_disjoint_Ioi le_rfl
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi
      (hF'_int_full.mono_set Ioc_subset_Ioi_self)
      (hF'_int_full.mono_set (Ioi_subset_Ioi hR_pos.le))]
    have htail : ∫ τ in Ioi R, F' τ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => hF'_vanish τ (mem_Ioi.1 hτ).le
    rw [htail, add_zero, ← intervalIntegral.integral_of_le hR_pos.le, hFTC, zero_sub]
  -- Evaluate `∫_{Ioi 0} F'` via Fubini into `Δ_x u - ∂_t u - λ u`.
  let f_glap : ℝ → ℝ := fun τ =>
    Real.exp (-lam * τ) * ∫ y : Euc N, heatKernel τ y * glap (x - y, t - τ)
  let f_gt : ℝ → ℝ := fun τ =>
    Real.exp (-lam * τ) * ∫ y : Euc N, heatKernel τ y * gt (x - y, t - τ)
  let f_g : ℝ → ℝ := fun τ =>
    Real.exp (-lam * τ) * ∫ y : Euc N, heatKernel τ y * g (x - y, t - τ)
  have h_eval_g : smoothHeatResolvent lam g (x, t) = ∫ τ in Ioi (0 : ℝ), f_g τ := by
    rw [smoothHeatResolvent_apply, Measure.volume_eq_prod,
      integral_prod_symm _ hint_g', ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    by_cases hτ : 0 < τ
    · simp [f_g, heatResolventKernel_apply, hτ, mul_assoc, integral_const_mul]
    · simp [heatResolventKernel_apply, hτ]
  have h_eval_gt : fderiv ℝ (smoothHeatResolvent lam g) (x, t) (0, 1) =
      ∫ τ in Ioi (0 : ℝ), f_gt τ := by
    rw [fderiv_smoothHeatResolvent_apply hlam (hg.of_le (by norm_num)) hgc (x, t) (0, 1),
      smoothHeatResolvent_apply, Measure.volume_eq_prod,
      integral_prod_symm _ hint_gt', ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    by_cases hτ : 0 < τ
    · simp [f_gt, heatResolventKernel_apply, hτ, mul_assoc, integral_const_mul, gt]
    · simp [heatResolventKernel_apply, hτ]
  have h_eval_glap : Δ (fun y => smoothHeatResolvent lam g (y, t)) x =
      ∫ τ in Ioi (0 : ℝ), f_glap τ := by
    have hlap_u : Δ (fun y => smoothHeatResolvent lam g (y, t)) x =
        ∫ q : Euc N × ℝ, heatResolventKernel lam q * glap ((x, t) - q) := by
      rw [laplacian_slice_eq_sum (contDiff_smoothHeatResolvent hlam hg hgc) x t]
      have hterm : ∀ i : Fin N,
          fderiv ℝ (fun z => fderiv ℝ (smoothHeatResolvent lam g) z
            (EuclideanSpace.single i 1, 0)) (x, t) (EuclideanSpace.single i 1, 0) =
          ∫ q : Euc N × ℝ, heatResolventKernel lam q *
            fderiv ℝ (fun z' => fderiv ℝ g z' (EuclideanSpace.single i 1, 0)) ((x, t) - q)
              (EuclideanSpace.single i 1, 0) := fun i => by
        rw [fderiv_fderiv_smoothHeatResolvent_apply hlam hg hgc (x, t) _ _,
          smoothHeatResolvent_apply]
      simp_rw [hterm]
      rw [← integral_finsetSum]
      · refine integral_congr_ae (ae_of_all _ fun q => ?_)
        dsimp only
        rw [hglap_eq, Finset.mul_sum]
      · intro i _
        have hi : ContDiff ℝ 1 (fun z' : Euc N × ℝ =>
            fderiv ℝ g z' (EuclideanSpace.single i 1, 0)) :=
          (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
        have hsi : HasCompactSupport (fun z' : Euc N × ℝ =>
            fderiv ℝ g z' (EuclideanSpace.single i 1, 0)) :=
          HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
            (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (EuclideanSpace.single i 1, 0))
        exact integrable_kernel_mul_shift (integrable_heatResolventKernel hlam)
          ((hi.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (HasCompactSupport.comp_left (hsi.fderiv (𝕜 := ℝ)) (by simp)
            (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (EuclideanSpace.single i 1, 0))) (x, t)
    rw [hlap_u, Measure.volume_eq_prod, integral_prod_symm _ hint_glap',
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun τ => ?_)
    by_cases hτ : 0 < τ
    · simp [f_glap, heatResolventKernel_apply, hτ, mul_assoc, integral_const_mul]
    · simp [heatResolventKernel_apply, hτ]
  have hint_glap_t : IntegrableOn f_glap (Ioi 0) volume :=
    (hint_glap'.integral_prod_right.integrableOn (s := Ioi 0)).congr_fun
      (fun τ hτ => by simp [f_glap, heatResolventKernel_apply, mem_Ioi.1 hτ, mul_assoc,
        integral_const_mul]) measurableSet_Ioi
  have hint_gt_t : IntegrableOn f_gt (Ioi 0) volume :=
    (hint_gt'.integral_prod_right.integrableOn (s := Ioi 0)).congr_fun
      (fun τ hτ => by simp [f_gt, heatResolventKernel_apply, mem_Ioi.1 hτ, mul_assoc,
        integral_const_mul]) measurableSet_Ioi
  have hint_g_t : IntegrableOn f_g (Ioi 0) volume :=
    (hint_g'.integral_prod_right.integrableOn (s := Ioi 0)).congr_fun
      (fun τ hτ => by simp [f_g, heatResolventKernel_apply, mem_Ioi.1 hτ, mul_assoc,
        integral_const_mul]) measurableSet_Ioi
  have hF'_sum : ∫ τ in Ioi (0 : ℝ), F' τ =
      Δ (fun y => smoothHeatResolvent lam g (y, t)) x -
        fderiv ℝ (smoothHeatResolvent lam g) (x, t) (0, 1) -
        lam * smoothHeatResolvent lam g (x, t) := by
    have hrew : ∀ τ : ℝ, F' τ = (f_glap τ - f_gt τ) - lam * f_g τ := fun τ => by
      simp only [F', f_glap, f_gt, f_g]; ring
    simp_rw [hrew]
    rw [integral_sub (f := fun τ => f_glap τ - f_gt τ) (g := fun τ => lam * f_g τ)
        (hint_glap_t.sub hint_gt_t) (hint_g_t.const_mul lam),
      integral_sub (f := f_glap) (g := f_gt) hint_glap_t hint_gt_t, integral_const_mul,
      ← h_eval_glap, ← h_eval_gt, ← h_eval_g]
  linarith [hFTC_full, hF'_sum]

private lemma memLp_smoothHeatResolvent_fderiv_fderiv {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤)
    {g : Euc N × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (v w : Euc N × ℝ) :
    MemLp (fun z => fderiv ℝ (fun z' => fderiv ℝ (smoothHeatResolvent lam g) z' w) z v)
      p (volume : Measure (Euc N × ℝ)) := by
  have hw_cont : ContDiff ℝ 1 (fun z' : Euc N × ℝ => fderiv ℝ g z' w) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hw_supp : HasCompactSupport (fun z' : Euc N × ℝ => fderiv ℝ g z' w) :=
    HasCompactSupport.comp_left (hgc.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L w)
  have hvw_cont : Continuous (fun z : Euc N × ℝ =>
      fderiv ℝ (fun z' => fderiv ℝ g z' w) z v) :=
    (hw_cont.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvw_supp : HasCompactSupport (fun z : Euc N × ℝ =>
      fderiv ℝ (fun z' => fderiv ℝ g z' w) z v) :=
    HasCompactSupport.comp_left (hw_supp.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L v)
  have heq : (fun z => fderiv ℝ (fun z' => fderiv ℝ (smoothHeatResolvent lam g) z' w) z v) =
      smoothHeatResolvent lam (fun z => fderiv ℝ (fun z' => fderiv ℝ g z' w) z v) :=
    funext fun z => fderiv_fderiv_smoothHeatResolvent_apply hlam hg hgc z v w
  rw [heq]
  exact (Lp.memLp _).ae_eq (smoothHeatResolvent_ae_eq_convolutionLp hlam hpt hvw_cont hvw_supp).symm

/-- **Uniform-in-`λ` time-derivative `Lᵖ` bound** (`1 < p < ∞`):
`‖∂_t (G_λ ⋆ g)‖_p ≤ C(N, p) ‖g‖_p` for all `λ > 0` and `g ∈ C²_c(ℝ^N × ℝ)`. -/
theorem exists_lpNorm_deriv_time_smoothHeatResolvent_le (N : ℕ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}, ContDiff ℝ 2 g → HasCompactSupport g →
        lpNorm (fun z => fderiv ℝ (smoothHeatResolvent lam g) z (0, 1)) p volume ≤
          C * lpNorm g p volume := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_lpNorm_fderiv_fderiv_smoothHeatResolvent_spatial_le N hp1 hpt
  refine ⟨2 + (N : ℝ) * C₂, by positivity, fun {lam} hlam {g} hg hgc => ?_⟩
  have hpt_ne : p ≠ ⊤ := hpt.ne
  have hp_le : 1 ≤ p := Fact.out
  let u : Euc N × ℝ → ℝ := smoothHeatResolvent lam g
  let lap_u : Euc N × ℝ → ℝ := fun z => Δ (fun y => u (y, z.2)) z.1
  have hgLp : MemLp g p (volume : Measure (Euc N × ℝ)) :=
    hg.continuous.memLp_of_hasCompactSupport hgc
  have huLp : MemLp u p (volume : Measure (Euc N × ℝ)) :=
    (Lp.memLp _).ae_eq (smoothHeatResolvent_ae_eq_convolutionLp hlam hpt_ne hg.continuous hgc).symm
  have hdt_eq : (fun z : Euc N × ℝ => fderiv ℝ u z (0, 1)) = (g - lam • u) + lap_u := by
    ext ⟨x, t⟩
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lap_u, u]
    linarith [pde_smoothHeatResolvent hlam hg hgc x t]
  have hlap_bd : lpNorm lap_u p volume ≤ (N : ℝ) * C₂ * lpNorm g p volume := by
    have heq : lap_u = ∑ i : Fin N, fun z : Euc N × ℝ =>
        fderiv ℝ (fun z' => fderiv ℝ u z' (EuclideanSpace.single i 1, 0)) z
          (EuclideanSpace.single i 1, 0) := by
      ext ⟨x, t⟩
      simp only [Finset.sum_apply, lap_u, u]
      exact laplacian_slice_eq_sum (contDiff_smoothHeatResolvent hlam hg hgc) x t
    rw [heq]
    calc lpNorm (∑ i : Fin N, fun z : Euc N × ℝ =>
            fderiv ℝ (fun z' => fderiv ℝ u z' (EuclideanSpace.single i 1, 0)) z
              (EuclideanSpace.single i 1, 0)) p volume
        ≤ ∑ i : Fin N, lpNorm (fun z : Euc N × ℝ =>
            fderiv ℝ (fun z' => fderiv ℝ u z' (EuclideanSpace.single i 1, 0)) z
              (EuclideanSpace.single i 1, 0)) p volume :=
          lpNorm_sum_le (fun i _ =>
            memLp_smoothHeatResolvent_fderiv_fderiv hlam hpt_ne hg hgc _ _) hp_le
      _ ≤ ∑ _i : Fin N, C₂ * lpNorm g p volume := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h := hC₂ hlam hg hgc (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
          simpa [PiLp.norm_single, u] using h
      _ = (N : ℝ) * C₂ * lpNorm g p volume := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hsub_mem : MemLp (g - lam • u) p (volume : Measure (Euc N × ℝ)) :=
    hgLp.sub (huLp.const_smul lam)
  change lpNorm (fun z : Euc N × ℝ => fderiv ℝ u z (0, 1)) p volume ≤ _
  rw [hdt_eq]
  calc lpNorm ((g - lam • u) + lap_u) p volume
      ≤ lpNorm (g - lam • u) p volume + lpNorm lap_u p volume :=
        lpNorm_add_le hsub_mem hp_le
    _ ≤ (lpNorm g p volume + lpNorm (lam • u) p volume) + (N : ℝ) * C₂ * lpNorm g p volume :=
        add_le_add (lpNorm_sub_le hgLp hp_le) hlap_bd
    _ = lpNorm g p volume + lam * lpNorm u p volume + (N : ℝ) * C₂ * lpNorm g p volume := by
        rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hlam.le]
    _ ≤ lpNorm g p volume + lam * (lam⁻¹ * lpNorm g p volume) +
          (N : ℝ) * C₂ * lpNorm g p volume := by
        gcongr
        exact lpNorm_smoothHeatResolvent_le hlam hpt_ne hg.continuous hgc
    _ = (2 + (N : ℝ) * C₂) * lpNorm g p volume := by
        rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]; ring

end PointwisePDE

end TauCeti.PDE
