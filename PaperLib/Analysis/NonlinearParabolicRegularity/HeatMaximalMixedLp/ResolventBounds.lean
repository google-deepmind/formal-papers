module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatMaximalMixedLp.UpperRange

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.MeasureTheory.Function.Lp.Convolution.Basic
import TauCeti.MeasureTheory.Function.Lp.Convolution.Complexification
import TauCeti.MeasureTheory.Function.Lp.Convolution.Decay
import TauCeti.MeasureTheory.Function.Lp.Convolution.DilationAverage
import TauCeti.MeasureTheory.Function.Lp.Convolution.SelfAdjoint
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Mixed-Norm Smooth Heat Resolvent Bounds and Whole-Space Maximal Regularity

Combines the full-range mixed-norm `L^m_t(ℝ; L^r_x(ℝ^N))` bound for the causal heat resolvent
spatial Hessian (`UpperRange`) with slicewise Young convolution bounds, the pointwise resolvent
equation, and tensor-product space-time mollification to establish mixed-norm estimates for
`smoothHeatResolvent lam g`, its left-inverse identity `G_λ ⋆ (∂_t v + λ v - Δ_x v) = v` on
`C²_c(ℝ^N × ℝ)`, and whole-space compactly supported `C^{1,2}` mixed-norm maximal regularity.

## Main declarations

* `PDE.eMixedLpNorm_smoothHeatResolvent_le`: zero-order mixed-norm bound
  `‖G_λ ⋆ g‖_{L^m_t L^r_x} ≤ λ⁻¹ ‖g‖_{L^m_t L^r_x}` (`1 ≤ r < ∞`, `1 ≤ m < ∞`).
* `PDE.exists_eMixedLpNorm_fderiv_fderiv_smoothHeatResolvent_le`: uniform-in-`λ` mixed-norm
  spatial Hessian bound (`1 < r < ∞`, `1 < m < ∞`).
* `PDE.exists_eMixedLpNorm_deriv_time_smoothHeatResolvent_le`: uniform-in-`λ` mixed-norm bounds for
  `∂_t (G_λ ⋆ g)` and `Δ_x (G_λ ⋆ g)` (`1 < r < ∞`, `1 < m < ∞`).
* `PDE.smoothHeatResolvent_pde_eq_self`: pointwise left-inverse identity
  `G_λ ⋆ (∂_t v + λ v - Δ_x v) = v` for `v ∈ C²_c(ℝ^N × ℝ)`.
* `PDE.exists_c12_compactSupport_heat_mixedLp_le`: whole-space compactly supported `C^{1,2}`
  mixed-norm maximal regularity (`1 < r < ∞`, `1 < m < ∞`).

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory Metric Real Set
  TauCeti TauCeti.PDE TopologicalSpace
open scoped Convolution ContDiff ENNReal Laplacian NNReal RealInnerProductSpace Topology

namespace PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

private abbrev ST (N : ℕ) := WithLp 2 (Euc N × ℝ)

section SmoothResolventMixedLp

/-- **Zero-order mixed-norm bound for `smoothHeatResolvent`** (`1 ≤ r < ∞`, `1 ≤ m < ∞`):
`‖G_λ ⋆ g‖_{L^m_t L^r_x} ≤ λ⁻¹ ‖g‖_{L^m_t L^r_x}` for continuous compactly supported `g`. -/
theorem eMixedLpNorm_smoothHeatResolvent_le {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {r m : ℝ≥0∞} (hr1 : 1 ≤ r) (hrt : r < ⊤) (hm1 : 1 ≤ m) (hmt : m < ⊤)
    {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    eMixedLpNorm (smoothHeatResolvent lam g) r m volume volume ≤
      ENNReal.ofReal lam⁻¹ * eMixedLpNorm g r m volume volume := by
  have hr_fact : Fact (1 ≤ r) := ⟨hr1⟩
  have hm_fact : Fact (1 ≤ m) := ⟨hm1⟩
  let φ : ℝ → ℝ := fun s => ‖sliceLp (p := r) hg hgc s‖
  have hφ_cont : Continuous φ := (continuous_sliceLp (p := r) hg hgc).norm
  have hφ_supp : HasCompactSupport φ := (hasCompactSupport_sliceLp (p := r) hg hgc).norm
  have hφ_mem : MemLp φ m (volume : Measure ℝ) := hφ_cont.memLp_of_hasCompactSupport hφ_supp
  have hg_slice : (fun s : ℝ => eLpNorm (fun x : Euc N => g (x, s)) r volume) =
      fun s => ‖φ s‖ₑ := funext fun s => by
    rw [← eLpNorm_congr_ae (coeFn_sliceLp (p := r) hg hgc s), ← Lp.eNorm_def]
    exact (eNorm_norm _).symm
  have hg_norm : eMixedLpNorm g r m volume volume = ENNReal.ofReal ‖hφ_mem.toLp φ‖ := by
    rw [eMixedLpNorm_def, hg_slice, eLpNorm_eNorm _ hφ_cont.aestronglyMeasurable,
      ← eLpNorm_congr_ae hφ_mem.coeFn_toLp, ← Lp.eNorm_def, ofReal_norm]
  let ψ : ℝ → ℝ := fun t => ‖sliceConv lam (p := r) hg hgc t‖
  have hψ_cont : Continuous ψ := (continuous_sliceConv hlam hrt.ne hg hgc).norm
  have hu_slice : (fun t : ℝ =>
      eLpNorm (fun x : Euc N => smoothHeatResolvent lam g (x, t)) r volume) =
      fun t => ‖ψ t‖ₑ := funext fun t => by
    rw [← eLpNorm_congr_ae (coeFn_sliceConv hlam hrt.ne hg hgc t), ← Lp.eNorm_def]
    exact (eNorm_norm _).symm
  have hu_norm : eMixedLpNorm (smoothHeatResolvent lam g) r m volume volume =
      eLpNorm ψ m volume := by
    rw [eMixedLpNorm_def, hu_slice, eLpNorm_eNorm _ hψ_cont.aestronglyMeasurable]
  let k₁ : ℝ → ℝ := fun τ => ∫ y : Euc N, ‖heatResolventKernel lam (y, τ)‖
  have hk_prod : Integrable (fun q : Euc N × ℝ => ‖heatResolventKernel lam q‖)
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_heatResolventKernel hlam).norm
  have hk₁_int : Integrable k₁ (volume : Measure ℝ) := hk_prod.integral_prod_right
  have hk₁_norm : ∫ τ : ℝ, ‖k₁ τ‖ = lam⁻¹ := by
    have hk₁_nn : ∀ τ : ℝ, 0 ≤ k₁ τ := fun τ => integral_nonneg fun _ => norm_nonneg _
    calc ∫ τ : ℝ, ‖k₁ τ‖
        = ∫ τ : ℝ, k₁ τ :=
          integral_congr_ae (ae_of_all _ fun τ => Real.norm_of_nonneg (hk₁_nn τ))
      _ = ∫ q : Euc N × ℝ, ‖heatResolventKernel lam q‖ := by
          rw [Measure.volume_eq_prod, integral_prod_symm _ hk_prod]
      _ = lam⁻¹ := integral_norm_heatResolventKernel hlam
  have hsliceConv_eq : ∀ t : ℝ, sliceConv lam (p := r) hg hgc t =
      ∫ q : Euc N × ℝ, heatResolventKernel lam q •
        (volume : Measure (Euc N)).translateLp r (-q.1)
          (sliceLp (p := r) hg hgc (t - q.2)) := fun t => by
    let I : Lp ℝ r (volume : Measure (Euc N)) :=
      ∫ q : Euc N × ℝ, heatResolventKernel lam q •
        (volume : Measure (Euc N)).translateLp r (-q.1)
          (sliceLp (p := r) hg hgc (t - q.2))
    obtain ⟨B, hB⟩ := hg.bounded_above_of_compact_support hgc
    have hprod : ∀ {s : Set (Euc N)}, volume s < ⊤ →
        Integrable (Function.uncurry fun (x : Euc N) (q : Euc N × ℝ) =>
          heatResolventKernel lam q * g (x - q.1, t - q.2))
          ((volume.restrict s).prod (volume : Measure (Euc N × ℝ))) := fun {s} hs => by
      have _ : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.ne
      have hm1 : AEStronglyMeasurable
          (fun z : Euc N × (Euc N × ℝ) => heatResolventKernel lam z.2)
          ((volume.restrict s).prod volume) :=
        ((measurable_heatResolventKernel lam).comp measurable_snd).aestronglyMeasurable
      have hm2 : Continuous (fun z : Euc N × (Euc N × ℝ) => g (z.1 - z.2.1, t - z.2.2)) :=
        hg.comp ((continuous_fst.sub (continuous_fst.comp continuous_snd)).prodMk
          (continuous_const.sub (continuous_snd.comp continuous_snd)))
      have hdom : Integrable (fun z : Euc N × (Euc N × ℝ) => ‖heatResolventKernel lam z.2‖ * B)
          ((volume.restrict s).prod volume) :=
        ((integrable_const (1 : ℝ)).mul_prod
          ((integrable_heatResolventKernel hlam).norm.mul_const B)).congr
          (ae_of_all _ fun _ => one_mul _)
      exact hdom.mono' (hm1.mul hm2.aestronglyMeasurable) (ae_of_all _ fun ⟨x, q⟩ => by
        simp only [Function.uncurry_apply_pair, norm_mul]
        exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _))
    have hI_ae : (I : Euc N → ℝ) =ᵐ[volume] fun x => smoothHeatResolvent lam g (x, t) := by
      refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun s _ hs => ?_) (fun s _ hs => ?_) (fun s _ hs => ?_)
      · have _ : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.2 hs.ne
        exact ((Lp.memLp I).restrict s).integrable Fact.out
      · have h := (hprod hs).integral_prod_left
        simp only [Function.uncurry_apply_pair] at h
        exact h.congr (ae_of_all _ fun x => by dsimp only; rw [smoothHeatResolvent_apply]; rfl)
      · set S := Set.setIntegralLp (𝕜 := ℝ) (F := ℝ) (p := r) (μ := (volume : Measure (Euc N))) s hs
        calc ∫ x in s, (I : Euc N → ℝ) x
            = S I := (Set.setIntegralLp_apply s hs I).symm
          _ = ∫ q : Euc N × ℝ, heatResolventKernel lam q * ∫ x in s, g (x - q.1, t - q.2) := by
              rw [show I = _ from rfl,
                ← S.integral_comp_comm (integrable_sliceConv_integrand hlam hrt.ne hg hgc t)]
              refine integral_congr_ae (ae_of_all _ fun q => ?_)
              dsimp only
              rw [map_smul, smul_eq_mul, Set.setIntegralLp_apply]
              congr 1
              have htr := (volume : Measure (Euc N)).coeFn_translateLp (-q.1)
                (sliceLp (p := r) hg hgc (t - q.2))
              have hsh := (measurePreserving_add_right (volume : Measure (Euc N))
                (-q.1)).quasiMeasurePreserving.ae_eq_comp
                (coeFn_sliceLp (p := r) hg hgc (t - q.2))
              refine integral_congr_ae (ae_restrict_of_ae ?_)
              filter_upwards [htr, hsh] with x hx1 hx2
              rw [hx1]
              exact hx2.trans (by simp [sub_eq_add_neg])
          _ = ∫ q : Euc N × ℝ, ∫ x in s, heatResolventKernel lam q * g (x - q.1, t - q.2) := by
              simp only [integral_const_mul]
          _ = ∫ x in s, smoothHeatResolvent lam g (x, t) := by
              rw [← integral_integral_swap (hprod hs)]
              refine integral_congr_ae (ae_of_all _ fun x => ?_)
              dsimp only
              rw [smoothHeatResolvent_apply]; rfl
    exact Lp.ext ((coeFn_sliceConv hlam hrt.ne hg hgc t).trans hI_ae.symm)
  have hψ_le : ∀ t : ℝ, ‖ψ t‖ ≤ (k₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) t := fun t => by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hint_t : Integrable (fun q : Euc N × ℝ => ‖heatResolventKernel lam q‖ * φ (t - q.2))
        ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      refine (integrable_sliceConv_integrand hlam hrt.ne hg hgc t).norm.congr
        (ae_of_all _ fun q => ?_)
      dsimp only [φ]
      rw [norm_smul, LinearIsometryEquiv.norm_map]
    calc ψ t
        = ‖∫ q : Euc N × ℝ,
            heatResolventKernel lam q •
              (volume : Measure (Euc N)).translateLp r (-q.1)
                (sliceLp (p := r) hg hgc (t - q.2))‖ := by
          dsimp only [ψ]; rw [hsliceConv_eq t]
      _ ≤ ∫ q : Euc N × ℝ,
            ‖heatResolventKernel lam q •
              (volume : Measure (Euc N)).translateLp r (-q.1)
                (sliceLp (p := r) hg hgc (t - q.2))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ q : Euc N × ℝ, ‖heatResolventKernel lam q‖ * φ (t - q.2) := by
          refine integral_congr_ae (ae_of_all _ fun q => ?_)
          dsimp only [φ]
          rw [norm_smul, LinearIsometryEquiv.norm_map]
      _ = ∫ τ : ℝ, k₁ τ * φ (t - τ) := by
          rw [Measure.volume_eq_prod, integral_prod_symm _ hint_t]
          refine integral_congr_ae (ae_of_all _ fun τ => ?_)
          exact integral_mul_const (φ (t - τ)) _
      _ = (k₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) t := by
          simp [convolution_def]
  rw [hu_norm, hg_norm]
  calc eLpNorm ψ m volume
      ≤ eLpNorm (k₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) m volume :=
        eLpNorm_mono_real hψ_cont.aestronglyMeasurable hψ_le
    _ = eLpNorm (convolutionLp hmt.ne k₁ volume (hφ_mem.toLp φ)) m volume :=
        (eLpNorm_congr_ae (convolutionLp_ae_eq_convolution hmt.ne hk₁_int hφ_mem)).symm
    _ = ENNReal.ofReal ‖convolutionLp hmt.ne k₁ volume (hφ_mem.toLp φ)‖ := by
        rw [← Lp.eNorm_def, ofReal_norm]
    _ ≤ ENNReal.ofReal ((∫ τ : ℝ, ‖k₁ τ‖) * ‖hφ_mem.toLp φ‖) := by
        refine ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        exact mul_le_mul_of_nonneg_right (norm_convolutionLp_le hmt.ne k₁) (norm_nonneg _)
    _ = ENNReal.ofReal lam⁻¹ * ENNReal.ofReal ‖hφ_mem.toLp φ‖ := by
        rw [hk₁_norm, ENNReal.ofReal_mul (inv_nonneg.2 hlam.le)]

private lemma hasCompactSupport_slice_x {N : ℕ} {g : Euc N × ℝ → ℝ}
    (hgc : HasCompactSupport g) (s : ℝ) :
    HasCompactSupport (fun x : Euc N => g (x, s)) :=
  HasCompactSupport.of_support_subset_isCompact (hgc.image continuous_fst)
    fun x hx => ⟨(x, s), subset_tsupport _ hx, rfl⟩

private lemma fderiv_slice_spatial_eq' {N : ℕ} {g : Euc N × ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (x v : Euc N) (s : ℝ) :
    fderiv ℝ (fun x' : Euc N => g (x', s)) x v = fderiv ℝ g (x, s) (v, 0) :=
  fderiv_slice_eq (hg.differentiable one_ne_zero) x v s

private lemma fderiv_fderiv_slice_spatial_eq' {N : ℕ} {g : Euc N × ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x v w : Euc N) (s : ℝ) :
    fderiv ℝ (fun x' : Euc N => fderiv ℝ (fun y' : Euc N => g (y', s)) x' w) x v =
      fderiv ℝ (fun z' : Euc N × ℝ => fderiv ℝ g z' (w, 0)) (x, s) (v, 0) :=
  fderiv_fderiv_slice_eq hg x v w s

private lemma heatResolventHessKernelTrunc_conv_eq' {N : ℕ} {lam eps : ℝ} (hlam : 0 < lam)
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
    (hint_full.indicator hmeas_set).congr (ae_of_all _ fun q => by simp [Set.indicator_apply])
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
    have hgcτ : HasCompactSupport gτ := hasCompactSupport_slice_x hgc (z.2 - τ)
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
          rw [fderiv_fderiv_slice_spatial_eq' hg]
  · simp [heatResolventHessKernelTrunc_apply, hτ]

private lemma tendsto_heatResolventHessKernelTrunc_conv' {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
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
    fun n => heatResolventHessKernelTrunc_conv_eq' hlam (by positivity) hg hgc v w z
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

private lemma fderiv_fderiv_clm_eq {N : ℕ} {u : Euc N × ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    (z v w : Euc N × ℝ) :
    fderiv ℝ (fderiv ℝ u) z v w = fderiv ℝ (fun z' => fderiv ℝ u z' w) z v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

/-- **Uniform-in-`λ` mixed-norm second-order spatial bound** (`1 < r < ∞`, `1 < m < ∞`) for
`smoothHeatResolvent`. -/
theorem exists_eMixedLpNorm_fderiv_fderiv_smoothHeatResolvent_le (N : ℕ)
    {r m : ℝ≥0∞} (hr1 : 1 < r) (hrt : r < ⊤) (hm1 : 1 < m) (hmt : m < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}, ContDiff ℝ 2 g → HasCompactSupport g →
      ∀ v w : EuclideanSpace ℝ (Fin N),
        eMixedLpNorm
          (fun z => fderiv ℝ (fderiv ℝ (smoothHeatResolvent lam g)) z (v, 0) (w, 0))
          r m volume volume ≤
          ENNReal.ofReal C * ‖v‖ₑ * ‖w‖ₑ * eMixedLpNorm g r m volume volume := by
  have hr_fact : Fact (1 ≤ r) := ⟨hr1.le⟩
  obtain ⟨C, hC0, hC⟩ := exists_mixedLp_hessOp_le N hr1 hrt hm1 hmt
  refine ⟨C, hC0, fun {lam} hlam {g} hg hgc v w => ?_⟩
  obtain ⟨S, hS_eq, hS_mixed⟩ := hC hlam v w
  have hmp := WithLp.volume_preserving_ofLp (U := Euc N) (V := ℝ)
  have hgLr : MemLp g r (volume : Measure (Euc N × ℝ)) :=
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
        ((tendsto_heatResolventHessKernelTrunc_conv' hlam hg hgc v w (WithLp.ofLp z)).comp
          hns_mono.tendsto_atTop)
      exact hbase.congr fun k => (hval k).symm
    exact tendsto_nhds_unique hpt_lim hlim
  have hvw_S_ST : (fun z : ST N => hvw (WithLp.ofLp z)) =ᵐ[volume]
      fun z : ST N => S (hgLr.toLp g) (WithLp.ofLp z) := by
    filter_upwards [hvw_C, hS_eq hgC2 hgLr] with z h1 h2
    exact Complex.ofReal_injective (h1.trans h2.symm)
  have hvw_S : hvw =ᵐ[(volume : Measure (Euc N)).prod (volume : Measure ℝ)]
      (S (hgLr.toLp g) : Euc N × ℝ → ℝ) := by
    rw [← Measure.volume_eq_prod]
    have hmp_symm := WithLp.volume_preserving_toLp (U := Euc N) (V := ℝ)
    filter_upwards [hmp_symm.quasiMeasurePreserving.ae_eq_comp hvw_S_ST] with z hz
    exact hz
  have hgLr_ae : (hgLr.toLp g : Euc N × ℝ → ℝ) =ᵐ[volume.prod volume] g := by
    rw [← Measure.volume_eq_prod]; exact hgLr.coeFn_toLp
  have hu_c2 : ContDiff ℝ 2 (smoothHeatResolvent lam g) :=
    contDiff_smoothHeatResolvent hlam hg hgc
  have hfun_eq : (fun z => fderiv ℝ (fderiv ℝ (smoothHeatResolvent lam g)) z (v, 0) (w, 0)) =
      hvw := funext fun z => fderiv_fderiv_clm_eq hu_c2 z (v, 0) (w, 0)
  rw [hfun_eq, eMixedLpNorm_congr_ae hvw_S]
  exact (hS_mixed (hgLr.toLp g)).trans_eq (by rw [eMixedLpNorm_congr_ae hgLr_ae])

private lemma eMixedLpNorm_finset_sum_le {N : ℕ} {ι : Type*} (S : Finset ι)
    {f : ι → Euc N × ℝ → ℝ} {r m : ℝ≥0∞} (hr1 : 1 ≤ r) (hm1 : 1 ≤ m)
    (hf : ∀ i ∈ S, Continuous (f i)) :
    eMixedLpNorm (fun z => ∑ i ∈ S, f i z) r m volume volume ≤
      ∑ i ∈ S, eMixedLpNorm (f i) r m volume volume := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcont_s : Continuous (fun z : Euc N × ℝ => ∑ i ∈ s, f i z) := by
      have hsub : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      fun_prop
    have hcont_a : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfun : (fun z : Euc N × ℝ => ∑ i ∈ insert a s, f i z) =
        f a + fun z => ∑ i ∈ s, f i z := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact (eMixedLpNorm_add_le hr1 hm1 (hcont_a.add hcont_s).aestronglyMeasurable).trans
      (add_le_add_right (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) _)

/-- **Uniform-in-`λ` mixed-norm time-derivative and spatial-Laplacian bounds**
(`1 < r < ∞`, `1 < m < ∞`) for `smoothHeatResolvent`. -/
theorem exists_eMixedLpNorm_deriv_time_smoothHeatResolvent_le (N : ℕ)
    {r m : ℝ≥0∞} (hr1 : 1 < r) (hrt : r < ⊤) (hm1 : 1 < m) (hmt : m < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {lam : ℝ}, 0 < lam →
      ∀ {g : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}, ContDiff ℝ 2 g → HasCompactSupport g →
        eMixedLpNorm (fun z => deriv (fun t => smoothHeatResolvent lam g (z.1, t)) z.2)
            r m volume volume ≤
          ENNReal.ofReal C * eMixedLpNorm g r m volume volume ∧
        eMixedLpNorm (fun z => Δ (fun x => smoothHeatResolvent lam g (x, z.2)) z.1)
            r m volume volume ≤
          ENNReal.ofReal C * eMixedLpNorm g r m volume volume := by
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_eMixedLpNorm_fderiv_fderiv_smoothHeatResolvent_le N hr1 hrt hm1 hmt
  refine ⟨2 + (N : ℝ) * C₂, by positivity, fun {lam} hlam {g} hg hgc => ?_⟩
  let u : Euc N × ℝ → ℝ := smoothHeatResolvent lam g
  have hu : ContDiff ℝ 2 u := contDiff_smoothHeatResolvent hlam hg hgc
  let lap_u : Euc N × ℝ → ℝ := fun z => Δ (fun x => u (x, z.2)) z.1
  let dt_u : Euc N × ℝ → ℝ := fun z => deriv (fun t => u (z.1, t)) z.2
  have hlap_eq : lap_u = fun z => ∑ i : Fin N,
      fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0) := by
    ext ⟨x, t⟩
    rw [show lap_u (x, t) = Δ (fun y => u (y, t)) x from rfl, laplacian_slice_eq_sum hu x t]
    exact Finset.sum_congr rfl fun i _ =>
      (fderiv_fderiv_clm_eq hu (x, t) (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0)).symm
  have hcont_ii : ∀ i : Fin N, Continuous (fun z : Euc N × ℝ =>
      fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1, 0)
        (EuclideanSpace.single i 1, 0)) := fun i =>
    (((hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const
  have hlap_cont : Continuous lap_u := by
    rw [hlap_eq]
    fun_prop
  have hlap_bd : eMixedLpNorm lap_u r m volume volume ≤
      ENNReal.ofReal ((N : ℝ) * C₂) * eMixedLpNorm g r m volume volume := by
    rw [hlap_eq]
    calc eMixedLpNorm (fun z => ∑ i : Fin N,
            fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1, 0)
              (EuclideanSpace.single i 1, 0)) r m volume volume
        ≤ ∑ i : Fin N, eMixedLpNorm (fun z =>
            fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1, 0)
              (EuclideanSpace.single i 1, 0)) r m volume volume :=
          eMixedLpNorm_finset_sum_le Finset.univ hr1.le hm1.le fun i _ => hcont_ii i
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal C₂ * eMixedLpNorm g r m volume volume := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := hC₂ hlam hg hgc (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
          have h1 : ‖(EuclideanSpace.single i (1 : ℝ) : Euc N)‖ₑ = 1 := by
            rw [← ofReal_norm, PiLp.norm_single, norm_one, ENNReal.ofReal_one]
          simpa [h1, u] using hi
      _ = ENNReal.ofReal ((N : ℝ) * C₂) * eMixedLpNorm g r m volume volume := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast, mul_assoc]
  have hdt_eq : dt_u = g + (-(lam • u) + lap_u) := by
    ext ⟨x, t⟩
    simp only [dt_u, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [deriv_time_eq (hu.differentiable (by norm_num)) x t]
    linarith [pde_smoothHeatResolvent hlam hg hgc x t]
  have hdt_bd : eMixedLpNorm dt_u r m volume volume ≤
      ENNReal.ofReal (2 + (N : ℝ) * C₂) * eMixedLpNorm g r m volume volume := by
    rw [hdt_eq]
    have h1 : Continuous (-(lam • u) + lap_u) :=
      (hu.continuous.const_smul lam).neg.add hlap_cont
    calc eMixedLpNorm (g + (-(lam • u) + lap_u)) r m volume volume
        ≤ eMixedLpNorm g r m volume volume +
            eMixedLpNorm (-(lam • u) + lap_u) r m volume volume :=
          eMixedLpNorm_add_le hr1.le hm1.le (hg.continuous.add h1).aestronglyMeasurable
      _ ≤ eMixedLpNorm g r m volume volume +
            (eMixedLpNorm (-(lam • u)) r m volume volume +
              eMixedLpNorm lap_u r m volume volume) :=
          add_le_add_right (eMixedLpNorm_add_le hr1.le hm1.le h1.aestronglyMeasurable) _
      _ = eMixedLpNorm g r m volume volume +
            (ENNReal.ofReal lam * eMixedLpNorm u r m volume volume +
              eMixedLpNorm lap_u r m volume volume) := by
          rw [eMixedLpNorm_neg, eMixedLpNorm_const_smul lam hu.continuous.aestronglyMeasurable,
            ← ofReal_norm, Real.norm_of_nonneg hlam.le]
      _ ≤ eMixedLpNorm g r m volume volume +
            (ENNReal.ofReal lam * (ENNReal.ofReal lam⁻¹ * eMixedLpNorm g r m volume volume) +
              ENNReal.ofReal ((N : ℝ) * C₂) * eMixedLpNorm g r m volume volume) := by
          gcongr
          exact eMixedLpNorm_smoothHeatResolvent_le hlam hr1.le hrt hm1.le hmt hg.continuous hgc
      _ = ENNReal.ofReal (2 + (N : ℝ) * C₂) * eMixedLpNorm g r m volume volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hlam.le, mul_inv_cancel₀ hlam.ne',
            ENNReal.ofReal_one, one_mul, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_ofNat]
          ring
  refine ⟨hdt_bd, hlap_bd.trans ?_⟩
  gcongr
  linarith

/-- **Pointwise left-inverse identity for `smoothHeatResolvent`**: for `λ > 0` and
`v ∈ C²_c(ℝ^N × ℝ)`, `G_λ ⋆ (∂_t v + λ v - Δ_x v) = v` everywhere on `ℝ^N × ℝ`. -/
theorem smoothHeatResolvent_pde_eq_self {N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v)
    (z : EuclideanSpace ℝ (Fin N) × ℝ) :
    smoothHeatResolvent lam
      (fun q => deriv (fun t => v (q.1, t)) q.2 + lam * v q - Δ (fun x => v (x, q.2)) q.1) z =
      v z := by
  let vt : Euc N × ℝ → ℝ := fun q => deriv (fun t => v (q.1, t)) q.2
  let vlap : Euc N × ℝ → ℝ := fun q => Δ (fun x => v (x, q.2)) q.1
  have hvt_eq : vt = fun q => fderiv ℝ v q (0, 1) :=
    funext fun q => deriv_time_eq (hv.differentiable (by norm_num)) q.1 q.2
  have hvt_cont : Continuous vt := by
    rw [hvt_eq]
    exact ((hv.of_le (by norm_num)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvt_supp : HasCompactSupport vt := by
    rw [hvt_eq]
    exact HasCompactSupport.comp_left (hvc.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1))
  let vii : Fin N → Euc N × ℝ → ℝ := fun i q =>
    fderiv ℝ (fun q' => fderiv ℝ v q' (EuclideanSpace.single i 1, 0)) q
      (EuclideanSpace.single i 1, 0)
  have hvii_cont : ∀ i : Fin N, Continuous (vii i) := fun i => by
    have hi : ContDiff ℝ 1 (fun q' : Euc N × ℝ =>
        fderiv ℝ v q' (EuclideanSpace.single i 1, 0)) :=
      (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (hi.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvii_supp : ∀ i : Fin N, HasCompactSupport (vii i) := fun i => by
    have hsi : HasCompactSupport (fun q' : Euc N × ℝ =>
        fderiv ℝ v q' (EuclideanSpace.single i 1, 0)) :=
      HasCompactSupport.comp_left (hvc.fderiv (𝕜 := ℝ)) (by simp)
        (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (EuclideanSpace.single i 1, 0))
    exact HasCompactSupport.comp_left (hsi.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (EuclideanSpace.single i 1, 0))
  have hvlap_eq : vlap = fun q => ∑ i : Fin N, vii i q :=
    funext fun q => laplacian_slice_eq_sum hv q.1 q.2
  have hvlap_cont : Continuous vlap := by
    rw [hvlap_eq]; fun_prop
  have hvlap_supp : HasCompactSupport vlap := by
    rw [hvlap_eq]
    have hfn : (fun q => ∑ i : Fin N, vii i q) = ∑ i : Fin N, vii i := by
      ext q; simp
    rw [hfn]
    exact HasCompactSupport.finset_sum fun i _ => hvii_supp i
  have h1 : smoothHeatResolvent lam vt z = fderiv ℝ (smoothHeatResolvent lam v) z (0, 1) := by
    rw [hvt_eq, fderiv_smoothHeatResolvent_apply hlam (hv.of_le (by norm_num)) hvc z (0, 1)]
  have h3 : smoothHeatResolvent lam vlap z =
      Δ (fun x => smoothHeatResolvent lam v (x, z.2)) z.1 := by
    rw [laplacian_slice_eq_sum (contDiff_smoothHeatResolvent hlam hv hvc) z.1 z.2, hvlap_eq,
      smoothHeatResolvent_apply]
    simp_rw [fderiv_fderiv_smoothHeatResolvent_apply hlam hv hvc (z.1, z.2),
      smoothHeatResolvent_apply]
    have hz_eq : (z.1, z.2) = z := Prod.mk.eta
    simp_rw [hz_eq]
    rw [← integral_finsetSum Finset.univ fun i _ =>
      integrable_kernel_mul_shift (integrable_heatResolventKernel hlam) (hvii_cont i)
        (hvii_supp i) z]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    dsimp only [vii]
    rw [Finset.mul_sum]
  have hrhs_eq : (fun q => deriv (fun t => v (q.1, t)) q.2 + lam * v q -
      Δ (fun x => v (x, q.2)) q.1) = (vt + lam • v) + (-1 : ℝ) • vlap := by
    ext q; simp [vt, vlap, sub_eq_add_neg]
  rw [hrhs_eq,
    smoothHeatResolvent_add hlam (hvt_cont.add (hv.continuous.const_smul lam))
      (hvt_supp.add hvc.smul_left) (hvlap_cont.const_smul (-1))
      hvlap_supp.smul_left,
    Pi.add_apply,
    smoothHeatResolvent_add hlam hvt_cont hvt_supp (hv.continuous.const_smul lam)
      hvc.smul_left,
    Pi.add_apply, smoothHeatResolvent_smul, smoothHeatResolvent_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1, h3]
  have hpde := pde_smoothHeatResolvent hlam hv hvc z.1 z.2
  rw [Prod.mk.eta] at hpde
  linarith

end SmoothResolventMixedLp

section CompactSupportMaximalRegularity

private lemma hasCompactSupport_timeDeriv_of_hasDerivAt {N : ℕ}
    {v v_t : Euc N × ℝ → ℝ} (hvc : HasCompactSupport v)
    (hvt : ∀ x t, HasDerivAt (fun s => v (x, s)) (v_t (x, t)) t) :
    HasCompactSupport v_t :=
  HasCompactSupport.of_support_subset_isCompact hvc fun z hz => by
    by_contra hzv
    have hv0 : v =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzv
    have hs0 : (fun s : ℝ => v (z.1, s)) =ᶠ[𝓝 z.2] 0 :=
      hv0.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
    have hd0 : HasDerivAt (fun s : ℝ => v (z.1, s)) 0 z.2 :=
      (hasDerivAt_const z.2 (0 : ℝ)).congr_of_eventuallyEq hs0
    exact hz ((hvt z.1 z.2).unique hd0)

private lemma hasCompactSupport_slice_laplacian {N : ℕ} {v : Euc N × ℝ → ℝ}
    (hvc : HasCompactSupport v) :
    HasCompactSupport (fun z : Euc N × ℝ => Δ (fun x => v (x, z.2)) z.1) :=
  HasCompactSupport.of_support_subset_isCompact hvc fun z hz => by
    by_contra hzv
    have hv0 : v =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzv
    have hx0 : (fun x : Euc N => v (x, z.2)) =ᶠ[𝓝 z.1] 0 :=
      hv0.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
    have hlap0 : Δ (fun x : Euc N => v (x, z.2)) =ᶠ[𝓝 z.1] Δ (fun _ : Euc N => (0 : ℝ)) :=
      laplacian_congr_nhds hx0
    exact hz (by simpa using hlap0.self_of_nhds)

private lemma hasCompactSupport_slice_fst {N : ℕ} {v : Euc N × ℝ → ℝ}
    (hvc : HasCompactSupport v) (s : ℝ) :
    HasCompactSupport (fun x : Euc N => v (x, s)) :=
  HasCompactSupport.of_support_subset_isCompact (hvc.image continuous_fst)
    fun x hx => ⟨(x, s), subset_tsupport _ hx, rfl⟩

private def bumpX (N : ℕ) (n : ℕ) : ContDiffBump (0 : Euc N) :=
  ContDiffBump.shrinking one_pos n

private def bumpT (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ContDiffBump.shrinking one_pos n

private def φX (N : ℕ) (n : ℕ) : Euc N → ℝ :=
  (bumpX N n).normed volume

private def φT (n : ℕ) : ℝ → ℝ :=
  (bumpT n).normed volume

private def mollKernel (N : ℕ) (n : ℕ) (z : Euc N × ℝ) : ℝ :=
  φX N n z.1 * φT n z.2

private lemma mollKernel_nonneg (N : ℕ) (n : ℕ) (z : Euc N × ℝ) :
    0 ≤ mollKernel N n z :=
  mul_nonneg ((bumpX N n).nonneg_normed z.1) ((bumpT n).nonneg_normed z.2)

private lemma contDiff_mollKernel (N : ℕ) (n : ℕ) :
    ContDiff ℝ (2 : ℕ∞) (mollKernel N n) :=
  (((bumpX N n).contDiff_normed (n := 2)).comp contDiff_fst).mul
    (((bumpT n).contDiff_normed (n := 2)).comp contDiff_snd)

private lemma φX_eq_zero_of_le_norm {N : ℕ} (n : ℕ) {x : Euc N}
    (hx : ((n : ℝ) + 1)⁻¹ ≤ ‖x‖) : φX N n x = 0 := by
  by_contra hne
  have hmem : x ∈ support (φX N n) := hne
  rw [φX, (bumpX N n).support_normed_eq, bumpX, ContDiffBump.rOut_shrinking, one_div,
    mem_ball, dist_zero_right] at hmem
  linarith

private lemma φT_eq_zero_of_le_abs (n : ℕ) {s : ℝ}
    (hs : ((n : ℝ) + 1)⁻¹ ≤ |s|) : φT n s = 0 := by
  by_contra hne
  have hmem : s ∈ support (φT n) := hne
  rw [φT, (bumpT n).support_normed_eq, bumpT, ContDiffBump.rOut_shrinking, one_div,
    mem_ball, dist_zero_right, Real.norm_eq_abs] at hmem
  linarith

private lemma mollKernel_eq_zero_of_le {N : ℕ} (n : ℕ) {z : Euc N × ℝ}
    (hz : ((n : ℝ) + 1)⁻¹ ≤ ‖z.1‖ ∨ ((n : ℝ) + 1)⁻¹ ≤ |z.2|) :
    mollKernel N n z = 0 := by
  rcases hz with hx | hs
  · simp [mollKernel, φX_eq_zero_of_le_norm n hx]
  · simp [mollKernel, φT_eq_zero_of_le_abs n hs]

private lemma hasCompactSupport_mollKernel (N : ℕ) (n : ℕ) :
    HasCompactSupport (mollKernel N n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Euc N) 1).prod (isCompact_closedBall (0 : ℝ) 1)) fun z hz => ?_
  have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    by_contra hlt
    exact hz (mollKernel_eq_zero_of_le n (Or.inl (hinv_le.trans (le_of_not_ge hlt))))
  · rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    by_contra hlt
    exact hz (mollKernel_eq_zero_of_le n (Or.inr (hinv_le.trans (le_of_not_ge hlt))))

private lemma integrable_mollKernel (N : ℕ) (n : ℕ) :
    Integrable (mollKernel N n) (volume : Measure (Euc N × ℝ)) :=
  (contDiff_mollKernel N n).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_mollKernel N n)

private lemma integral_mollKernel (N : ℕ) (n : ℕ) :
    ∫ z : Euc N × ℝ, mollKernel N n z = 1 := by
  rw [Measure.volume_eq_prod]
  change ∫ z : Euc N × ℝ, φX N n z.1 * φT n z.2 ∂(volume.prod volume) = 1
  rw [integral_prod_mul, φX, φT, (bumpX N n).integral_normed, (bumpT n).integral_normed, one_mul]

private def mollify (N : ℕ) (n : ℕ) (h : Euc N × ℝ → ℝ) : Euc N × ℝ → ℝ :=
  mollKernel N n ⋆[lsmul ℝ ℝ, volume] h

private lemma mollify_apply {N : ℕ} (n : ℕ) (h : Euc N × ℝ → ℝ) (z : Euc N × ℝ) :
    mollify N n h z = ∫ q : Euc N × ℝ, mollKernel N n q * h (z - q) := by
  simp [mollify, convolution_def]

private lemma contDiff_mollify {N : ℕ} (n : ℕ) {h : Euc N × ℝ → ℝ} (hh : Continuous h) :
    ContDiff ℝ 2 (mollify N n h) :=
  (hasCompactSupport_mollKernel N n).contDiff_convolution_left (lsmul ℝ ℝ)
    (contDiff_mollKernel N n) hh.locallyIntegrable

private lemma hasCompactSupport_mollify {N : ℕ} (n : ℕ) {h : Euc N × ℝ → ℝ}
    (hhc : HasCompactSupport h) :
    HasCompactSupport (mollify N n h) :=
  (hasCompactSupport_mollKernel N n).convolution (lsmul ℝ ℝ) hhc

private lemma exists_radius_support_mollify {N : ℕ} {h : Euc N × ℝ → ℝ}
    (hhc : HasCompactSupport h) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ z : Euc N × ℝ, K < ‖z.1‖ ∨ K < |z.2| → h z = 0) ∧
      (∀ n : ℕ, ∀ z : Euc N × ℝ, K + 1 < ‖z.1‖ ∨ K + 1 < |z.2| → mollify N n h z = 0) := by
  obtain ⟨K₀, hK₀_sub⟩ := hhc.isCompact.isBounded.subset_ball (0 : Euc N × ℝ)
  let K : ℝ := max K₀ 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  have hh_zero : ∀ z : Euc N × ℝ, K < ‖z.1‖ ∨ K < |z.2| → h z = 0 := fun z hz => by
    by_contra hne
    have hmem : z ∈ ball (0 : Euc N × ℝ) K₀ := hK₀_sub (subset_tsupport h hne)
    rw [mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hmem
    have hle : max ‖z.1‖ |z.2| < K := hmem.trans_le (le_max_left _ _)
    rcases hz with hx | hs
    · exact (lt_of_le_of_lt (le_max_left _ _) hle).not_gt hx
    · exact (lt_of_le_of_lt (le_max_right _ _) hle).not_gt hs
  refine ⟨K, hK_nn, hh_zero, fun n z hz => ?_⟩
  rw [mollify_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun q => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hq : ((n : ℝ) + 1)⁻¹ ≤ ‖q.1‖ ∨ ((n : ℝ) + 1)⁻¹ ≤ |q.2|
  · rw [mollKernel_eq_zero_of_le n hq, zero_mul]
  · push Not at hq
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hq1 : ‖q.1‖ ≤ 1 := hq.1.le.trans hinv_le
    have hq2 : |q.2| ≤ 1 := hq.2.le.trans hinv_le
    have hzq : K < ‖(z - q).1‖ ∨ K < |(z - q).2| := by
      rcases hz with hx | hs
      · left
        have htri : ‖z.1‖ - ‖q.1‖ ≤ ‖z.1 - q.1‖ := norm_sub_norm_le z.1 q.1
        change K < ‖z.1 - q.1‖
        linarith
      · right
        have htri : |z.2| - |q.2| ≤ |z.2 - q.2| := abs_sub_abs_le_abs_sub z.2 q.2
        change K < |z.2 - q.2|
        linarith
    rw [hh_zero (z - q) hzq, mul_zero]

private lemma tendsto_eMixedLpNorm_mollify_sub {N : ℕ} {r m : ℝ≥0∞}
    {h : Euc N × ℝ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) :
    Tendsto (fun n : ℕ => eMixedLpNorm (mollify N n h - h) r m volume volume) atTop (𝓝 0) := by
  have hunif_h : UniformContinuous h := hhc.uniformContinuous_of_continuous hh
  obtain ⟨B_h, hB_h⟩ := hh.bounded_above_of_compact_support hhc
  obtain ⟨K, _, hh_zero, hm_zero⟩ := exists_radius_support_mollify hhc
  let Bx : Set (Euc N) := closedBall 0 (K + 1)
  let Bt : Set ℝ := Icc (-(K + 1)) (K + 1)
  let C_B : ℝ≥0∞ := (volume Bx) ^ (r⁻¹).toReal * (volume Bt) ^ (m⁻¹).toReal
  have hCB_lt : C_B < ⊤ := by
    refine ENNReal.mul_lt_top ?_ ?_
    · exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg measure_closedBall_lt_top.ne
    · refine ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ?_
      simp [Bt, Real.volume_Icc]
  have hunif_conv : ∀ η : ℝ, 0 < η →
      ∀ᶠ n : ℕ in atTop, ∀ z : Euc N × ℝ, ‖mollify N n h z - h z‖ ≤ η := by
    intro η hη
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.1 hunif_h (η / 2) (half_pos hη)
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [h0.eventually (Iio_mem_nhds hδ)] with n hn z
    have hint_diff : Integrable (fun q : Euc N × ℝ => mollKernel N n q * (h (z - q) - h z))
        volume := by
      refine ((integrable_mollKernel N n).norm.mul_const (2 * max B_h 0)).mono'
        ((integrable_mollKernel N n).aestronglyMeasurable.mul
          ((hh.comp (continuous_const.sub continuous_id)).sub
            continuous_const).aestronglyMeasurable)
        (ae_of_all _ fun q => ?_)
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc ‖h (z - q) - h z‖
          ≤ ‖h (z - q)‖ + ‖h z‖ := norm_sub_le _ _
        _ ≤ max B_h 0 + max B_h 0 :=
            add_le_add ((hB_h _).trans (le_max_left _ _)) ((hB_h _).trans (le_max_left _ _))
        _ = 2 * max B_h 0 := by ring
    have hrewrite : mollify N n h z - h z =
        ∫ q : Euc N × ℝ, mollKernel N n q * (h (z - q) - h z) := by
      have hint1 : Integrable (fun q : Euc N × ℝ => mollKernel N n q * h (z - q)) volume := by
        refine ((integrable_mollKernel N n).norm.mul_const (max B_h 0)).mono'
          ((integrable_mollKernel N n).aestronglyMeasurable.mul
            (hh.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun q => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hB_h _).trans (le_max_left _ _)) (norm_nonneg _)
      have hint2 : Integrable (fun q : Euc N × ℝ => mollKernel N n q * h z) volume :=
        (integrable_mollKernel N n).mul_const (h z)
      calc mollify N n h z - h z
          = (∫ q : Euc N × ℝ, mollKernel N n q * h (z - q)) -
              (∫ q : Euc N × ℝ, mollKernel N n q) * h z := by
            rw [mollify_apply, integral_mollKernel, one_mul]
        _ = (∫ q : Euc N × ℝ, mollKernel N n q * h (z - q)) -
              ∫ q : Euc N × ℝ, mollKernel N n q * h z := by
            rw [integral_mul_const]
        _ = ∫ q : Euc N × ℝ, (mollKernel N n q * h (z - q) - mollKernel N n q * h z) :=
            (integral_sub hint1 hint2).symm
        _ = ∫ q : Euc N × ℝ, mollKernel N n q * (h (z - q) - h z) :=
            integral_congr_ae (ae_of_all _ fun q => (mul_sub _ _ _).symm)
    rw [hrewrite]
    calc ‖∫ q : Euc N × ℝ, mollKernel N n q * (h (z - q) - h z)‖
        ≤ ∫ q : Euc N × ℝ, ‖mollKernel N n q * (h (z - q) - h z)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q : Euc N × ℝ, mollKernel N n q * (η / 2) := by
          refine integral_mono hint_diff.norm ((integrable_mollKernel N n).mul_const _)
            fun q => ?_
          by_cases hq : ((n : ℝ) + 1)⁻¹ ≤ ‖q.1‖ ∨ ((n : ℝ) + 1)⁻¹ ≤ |q.2|
          · simp [mollKernel_eq_zero_of_le n hq]
          · push Not at hq
            have hdist : dist (z - q) z < δ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, Prod.norm_def, Real.norm_eq_abs]
              exact (max_lt hq.1 hq.2).trans hn
            rw [norm_mul, Real.norm_of_nonneg (mollKernel_nonneg N n q)]
            exact mul_le_mul_of_nonneg_left
              (by simpa [dist_eq_norm] using (hδ_uc hdist).le) (mollKernel_nonneg N n q)
      _ = η / 2 := by rw [integral_mul_const, integral_mollKernel, one_mul]
      _ ≤ η := by linarith
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let η : ℝ := if ε = ⊤ then 1 else ε.toReal / (2 * (C_B.toReal + 1))
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with htop
    · exact one_pos
    · have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      positivity
  filter_upwards [hunif_conv η hη_pos] with n hn
  have hdiff_cont : Continuous (mollify N n h - h) :=
    (contDiff_mollify n hh).continuous.sub hh
  have hdiff_meas : AEStronglyMeasurable (mollify N n h - h)
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]; exact hdiff_cont.aestronglyMeasurable
  have hpt : ∀ z : Euc N × ℝ,
      ‖(mollify N n h - h) z‖ ≤ η • (Bx ×ˢ Bt).indicator (fun _ => (1 : ℝ)) z := fun z => by
    by_cases hz : z ∈ Bx ×ˢ Bt
    · simp only [hz, indicator_of_mem, smul_eq_mul, mul_one, Pi.sub_apply]
      exact hn z
    · rw [Pi.sub_apply, indicator_of_notMem hz, smul_zero]
      have hout : K + 1 < ‖z.1‖ ∨ K + 1 < |z.2| := by
        by_contra hle'
        push Not at hle'
        exact hz ⟨by simpa [Bx, mem_closedBall, dist_zero_right] using hle'.1,
          abs_le.1 hle'.2⟩
      have hout0 : K < ‖z.1‖ ∨ K < |z.2| :=
        hout.imp (fun h1 => by linarith) (fun h2 => by linarith)
      rw [hm_zero n z hout, hh_zero z hout0, sub_self, norm_zero]
  calc eMixedLpNorm (mollify N n h - h) r m volume volume
      ≤ eMixedLpNorm (fun z => η • (Bx ×ˢ Bt).indicator (fun _ => (1 : ℝ)) z)
          r m volume volume :=
        eMixedLpNorm_mono_ae_real hdiff_meas (ae_of_all _ hpt) r m
    _ = ‖η‖ₑ * eMixedLpNorm ((Bx ×ˢ Bt).indicator fun _ => (1 : ℝ)) r m volume volume :=
        eMixedLpNorm_const_smul η
          ((measurable_const.indicator
            (measurableSet_closedBall.prod measurableSet_Icc)).aestronglyMeasurable) r m
    _ ≤ ENNReal.ofReal η * C_B := by
        rw [← ofReal_norm, Real.norm_of_nonneg hη_pos.le]
        exact mul_le_mul_right (eMixedLpNorm_indicator_prod_le measurableSet_closedBall
          measurableSet_Icc r m) _
    _ ≤ ε := by
        by_cases htop : ε = ⊤
        · simp [htop]
        · have hCB_eq : C_B = ENNReal.ofReal C_B.toReal := (ENNReal.ofReal_toReal hCB_lt.ne).symm
          have hε_eq : ε = ENNReal.ofReal ε.toReal := (ENNReal.ofReal_toReal htop).symm
          have hη_def : η = ε.toReal / (2 * (C_B.toReal + 1)) := by simp [η, htop]
          rw [hCB_eq, ← ENNReal.ofReal_mul hη_pos.le, hε_eq]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hη_def]
          have hε_real : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
          have hden_pos : 0 < C_B.toReal + 1 := by positivity
          calc ε.toReal / (2 * (C_B.toReal + 1)) * C_B.toReal
              ≤ ε.toReal / (2 * (C_B.toReal + 1)) * (C_B.toReal + 1) := by
                gcongr; linarith
            _ = ε.toReal / 2 := by field_simp
            _ ≤ ε.toReal := by linarith

private lemma deriv_time_mollify_eq {N : ℕ} (n : ℕ) {v v_t : Euc N × ℝ → ℝ}
    (hv : Continuous v) (hvc : HasCompactSupport v) (hvt_cont : Continuous v_t)
    (hvt : ∀ x t, HasDerivAt (fun s => v (x, s)) (v_t (x, t)) t)
    (x : Euc N) (t : ℝ) :
    deriv (fun t' => mollify N n v (x, t')) t = mollify N n v_t (x, t) := by
  have hvtc : HasCompactSupport v_t := hasCompactSupport_timeDeriv_of_hasDerivAt hvc hvt
  obtain ⟨B_v, hB_v⟩ := hv.bounded_above_of_compact_support hvc
  obtain ⟨B_t, hB_t⟩ := hvt_cont.bounded_above_of_compact_support hvtc
  let F : ℝ → Euc N × ℝ → ℝ := fun t' q => mollKernel N n q * v (x - q.1, t' - q.2)
  let F' : ℝ → Euc N × ℝ → ℝ := fun t' q => mollKernel N n q * v_t (x - q.1, t' - q.2)
  have hhd : HasDerivAt (fun t' => ∫ q : Euc N × ℝ, F t' q) (∫ q : Euc N × ℝ, F' t q) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
      (bound := fun q => ‖mollKernel N n q‖ * max B_t 0) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun t' =>
        (integrable_mollKernel N n).aestronglyMeasurable.mul
          (hv.comp ((continuous_const.sub continuous_fst).prodMk
            (continuous_const.sub continuous_snd))).aestronglyMeasurable
    · refine ((integrable_mollKernel N n).norm.mul_const (max B_v 0)).mono'
        ((integrable_mollKernel N n).aestronglyMeasurable.mul
          (hv.comp ((continuous_const.sub continuous_fst).prodMk
            (continuous_const.sub continuous_snd))).aestronglyMeasurable)
        (ae_of_all _ fun q => ?_)
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hB_v _).trans (le_max_left _ _)) (norm_nonneg _)
    · exact (integrable_mollKernel N n).aestronglyMeasurable.mul
        (hvt_cont.comp ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd))).aestronglyMeasurable
    · refine ae_of_all _ fun q t' _ => ?_
      dsimp only [F']
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hB_t _).trans (le_max_left _ _)) (norm_nonneg _)
    · exact (integrable_mollKernel N n).norm.mul_const (max B_t 0)
    · refine ae_of_all _ fun q t' _ => ?_
      have hd1 : HasDerivAt (fun τ : ℝ => τ - q.2) 1 t' := (hasDerivAt_id t').sub_const q.2
      have hd2 : HasDerivAt ((fun s : ℝ => v (x - q.1, s)) ∘ fun τ : ℝ => τ - q.2)
          (v_t (x - q.1, t' - q.2) * 1) t' := (hvt (x - q.1) (t' - q.2)).comp t' hd1
      rw [mul_one] at hd2
      exact hd2.const_mul (mollKernel N n q)
  have hfn : (fun t' : ℝ => mollify N n v (x, t')) = fun t' => ∫ q : Euc N × ℝ, F t' q :=
    funext fun t' => by rw [mollify_apply]; rfl
  rw [hfn, hhd.deriv, mollify_apply]
  rfl

private lemma laplacian_convolution_left_lsmul {N : ℕ} {f g : Euc N → ℝ}
    (hcf : HasCompactSupport f) (hf : ContDiff ℝ 2 f) (hg : LocallyIntegrable g volume) :
    Δ (f ⋆[lsmul ℝ ℝ, volume] g) = Δ f ⋆[lsmul ℝ ℝ, volume] g := by
  rw [← convolution_flip, hcf.laplacian_convolution_right (lsmul ℝ ℝ).flip hg hf,
    convolution_flip]

private lemma laplacian_slice_mollify_eq {N : ℕ} (n : ℕ) {v : Euc N × ℝ → ℝ}
    (hv : Continuous v) (hvc : HasCompactSupport v)
    (hv_c2 : ∀ t, ContDiff ℝ 2 (fun x => v (x, t)))
    (hvlap_cont : Continuous (fun z : Euc N × ℝ => Δ (fun x => v (x, z.2)) z.1))
    (x : Euc N) (t : ℝ) :
    Δ (fun x' => mollify N n v (x', t)) x =
      mollify N n (fun z => Δ (fun y => v (y, z.2)) z.1) (x, t) := by
  let vlap : Euc N × ℝ → ℝ := fun z => Δ (fun y => v (y, z.2)) z.1
  have hvlap_supp : HasCompactSupport vlap := hasCompactSupport_slice_laplacian hvc
  obtain ⟨B_v, hB_v⟩ := hv.bounded_above_of_compact_support hvc
  obtain ⟨B_l, hB_l⟩ := hvlap_cont.bounded_above_of_compact_support hvlap_supp
  let W : Euc N → ℝ := fun y => ∫ s : ℝ, φT n s * v (y, t - s)
  have hφT_int : Integrable (φT n) volume := (bumpT n).integrable_normed
  have hφX_c2 : ContDiff ℝ 2 (φX N n) := (bumpX N n).contDiff_normed (n := 2)
  have hφX_supp : HasCompactSupport (φX N n) := (bumpX N n).hasCompactSupport_normed
  have hφX_int : Integrable (φX N n) volume := (bumpX N n).integrable_normed
  have hW_cont : Continuous W := by
    refine continuous_of_dominated (bound := fun s => ‖φT n s‖ * max B_v 0)
      (fun y => hφT_int.aestronglyMeasurable.mul
        (hv.comp (continuous_const.prodMk
          (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (fun y => ae_of_all _ fun s => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hB_v _).trans (le_max_left _ _)) (norm_nonneg _))
      (hφT_int.norm.mul_const (max B_v 0))
      (ae_of_all _ fun s => continuous_const.mul
        (hv.comp (continuous_id.prodMk continuous_const)))
  have hslice_eq : (fun x' : Euc N => mollify N n v (x', t)) =
      (φX N n ⋆[lsmul ℝ ℝ, volume] W) := by
    ext x'
    have hint_prod : Integrable (fun q : Euc N × ℝ =>
        (φX N n q.1 * φT n q.2) * v (x' - q.1, t - q.2))
        ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      refine ((integrable_mollKernel N n).norm.mul_const (max B_v 0)).mono'
        ((integrable_mollKernel N n).aestronglyMeasurable.mul
          (hv.comp ((continuous_const.sub continuous_fst).prodMk
            (continuous_const.sub continuous_snd))).aestronglyMeasurable)
        (ae_of_all _ fun q => by
          change ‖mollKernel N n q * v (x' - q.1, t - q.2)‖ ≤ _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hB_v _).trans (le_max_left _ _)) (norm_nonneg _))
    rw [mollify_apply, Measure.volume_eq_prod]
    change ∫ q : Euc N × ℝ, (φX N n q.1 * φT n q.2) * v (x' - q.1, t - q.2)
        ∂(volume.prod volume) = _
    rw [integral_prod _ hint_prod, convolution_def]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [lsmul_apply, smul_eq_mul, W, ← integral_const_mul, mul_assoc]
  have hlap_φX_cont : Continuous (Δ (φX N n)) := hφX_c2.continuous_laplacian
  have hlap_φX_supp : HasCompactSupport (Δ (φX N n)) := hφX_supp.laplacian
  have hlap_φX_int : Integrable (Δ (φX N n)) volume :=
    hlap_φX_cont.integrable_of_hasCompactSupport hlap_φX_supp
  have hprod1 : Integrable (fun q : Euc N × ℝ =>
      Δ (φX N n) q.1 * (φT n q.2 * v (x - q.1, t - q.2)))
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    refine ((hlap_φX_int.norm.mul_prod hφT_int.norm).mul_const (max B_v 0)).mono'
      ((hlap_φX_int.aestronglyMeasurable.comp_fst).mul
        (hφT_int.aestronglyMeasurable.comp_snd.mul
          (hv.comp ((continuous_const.sub continuous_fst).prodMk
            (continuous_const.sub continuous_snd))).aestronglyMeasurable))
      (ae_of_all _ fun q => by
        simp only [norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((hB_v _).trans (le_max_left _ _)) (norm_nonneg _))
          (norm_nonneg _))
  have hprod2 : Integrable (fun q : Euc N × ℝ =>
      (φX N n q.1 * φT n q.2) * vlap (x - q.1, t - q.2))
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    refine ((integrable_mollKernel N n).norm.mul_const (max B_l 0)).mono'
      ((integrable_mollKernel N n).aestronglyMeasurable.mul
        (hvlap_cont.comp ((continuous_const.sub continuous_fst).prodMk
          (continuous_const.sub continuous_snd))).aestronglyMeasurable)
      (ae_of_all _ fun q => by
        change ‖mollKernel N n q * vlap (x - q.1, t - q.2)‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hB_l _).trans (le_max_left _ _)) (norm_nonneg _))
  rw [hslice_eq, laplacian_convolution_left_lsmul hφX_supp hφX_c2 hW_cont.locallyIntegrable]
  calc (Δ (φX N n) ⋆[lsmul ℝ ℝ, volume] W) x
      = ∫ y : Euc N, ∫ s : ℝ, Δ (φX N n) y * (φT n s * v (x - y, t - s)) := by
        rw [convolution_def]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        simp only [lsmul_apply, smul_eq_mul, W, integral_const_mul]
    _ = ∫ s : ℝ, φT n s * ((Δ (φX N n) ⋆[lsmul ℝ ℝ, volume] fun y => v (y, t - s)) x) := by
        rw [← integral_prod _ hprod1, integral_prod_symm _ hprod1]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        simp only [convolution_def, lsmul_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun y => by ring)
    _ = ∫ s : ℝ, φT n s * ((φX N n ⋆[lsmul ℝ ℝ, volume] Δ (fun y => v (y, t - s))) x) := by
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only
        congr 1
        have hgs_supp : HasCompactSupport (fun y : Euc N => v (y, t - s)) :=
          hasCompactSupport_slice_fst hvc (t - s)
        have hgs_c2 : ContDiff ℝ 2 (fun y : Euc N => v (y, t - s)) := hv_c2 (t - s)
        rw [← laplacian_convolution_left_lsmul hφX_supp hφX_c2 hgs_c2.continuous.locallyIntegrable,
          hgs_supp.laplacian_convolution_right (lsmul ℝ ℝ) hφX_int.locallyIntegrable hgs_c2]
    _ = mollify N n vlap (x, t) := by
        rw [mollify_apply, Measure.volume_eq_prod]
        change _ = ∫ q : Euc N × ℝ, (φX N n q.1 * φT n q.2) * vlap (x - q.1, t - q.2)
          ∂(volume.prod volume)
        rw [integral_prod_symm _ hprod2]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        simp only [convolution_def, lsmul_apply, smul_eq_mul, ← integral_const_mul, vlap]
        exact integral_congr_ae (ae_of_all _ fun y => by ring)

/-- **Compactly supported `C^{1,2}` mixed-norm parabolic maximal regularity**
(`1 < r < ∞`, `1 < m < ∞`) on `ℝ^N × ℝ`. -/
theorem exists_c12_compactSupport_heat_mixedLp_le (N : ℕ)
    {r m : ℝ≥0∞} (hr1 : 1 < r) (hrt : r < ⊤) (hm1 : 1 < m) (hmt : m < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ {v v_t : EuclideanSpace ℝ (Fin N) × ℝ → ℝ},
      Continuous v → HasCompactSupport v → Continuous v_t →
      (∀ x t, HasDerivAt (fun s => v (x, s)) (v_t (x, t)) t) →
      (∀ t, ContDiff ℝ 2 (fun x => v (x, t))) →
      Continuous (fun z : EuclideanSpace ℝ (Fin N) × ℝ => Δ (fun x => v (x, z.2)) z.1) →
        eMixedLpNorm v_t r m volume volume +
          eMixedLpNorm (fun z => Δ (fun x => v (x, z.2)) z.1) r m volume volume ≤
          ENNReal.ofReal C *
            (eMixedLpNorm (fun z => v_t z - Δ (fun x => v (x, z.2)) z.1) r m volume volume +
              eMixedLpNorm v r m volume volume) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_eMixedLpNorm_deriv_time_smoothHeatResolvent_le N hr1 hrt hm1 hmt
  refine ⟨2 * C₀, by positivity, fun {v v_t} hv hvc hvt_cont hvt hv_c2 hvlap_cont => ?_⟩
  let vlap : Euc N × ℝ → ℝ := fun z => Δ (fun x => v (x, z.2)) z.1
  let f : Euc N × ℝ → ℝ := fun z => v_t z - vlap z
  have hvtc : HasCompactSupport v_t := hasCompactSupport_timeDeriv_of_hasDerivAt hvc hvt
  have hvlapc : HasCompactSupport vlap := hasCompactSupport_slice_laplacian hvc
  have hf_cont : Continuous f := hvt_cont.sub hvlap_cont
  have hfc : HasCompactSupport f := hvtc.sub hvlapc
  have hn_bound : ∀ n : ℕ,
      eMixedLpNorm v_t r m volume volume + eMixedLpNorm vlap r m volume volume ≤
        ENNReal.ofReal (2 * C₀) *
          ((eMixedLpNorm f r m volume volume +
              eMixedLpNorm (mollify N n f - f) r m volume volume) +
            (eMixedLpNorm v r m volume volume +
              eMixedLpNorm (mollify N n v - v) r m volume volume)) +
        eMixedLpNorm (mollify N n v_t - v_t) r m volume volume +
        eMixedLpNorm (mollify N n vlap - vlap) r m volume volume := fun n => by
    let vn : Euc N × ℝ → ℝ := mollify N n v
    let gn : Euc N × ℝ → ℝ := fun q =>
      deriv (fun t => vn (q.1, t)) q.2 + (1 : ℝ) * vn q - Δ (fun x => vn (x, q.2)) q.1
    have hvn_c2 : ContDiff ℝ 2 vn := contDiff_mollify n hv
    have hvn_supp : HasCompactSupport vn := hasCompactSupport_mollify n hvc
    have hdt_vn : (fun q : Euc N × ℝ => deriv (fun t => vn (q.1, t)) q.2) = mollify N n v_t :=
      funext fun q => deriv_time_mollify_eq n hv hvc hvt_cont hvt q.1 q.2
    have hlap_vn : (fun q : Euc N × ℝ => Δ (fun x => vn (x, q.2)) q.1) = mollify N n vlap :=
      funext fun q => laplacian_slice_mollify_eq n hv hvc hv_c2 hvlap_cont q.1 q.2
    have hgn_eq : gn = mollify N n f + mollify N n v := by
      ext z
      obtain ⟨B_t, hB_t⟩ := hvt_cont.bounded_above_of_compact_support hvtc
      obtain ⟨B_l, hB_l⟩ := hvlap_cont.bounded_above_of_compact_support hvlapc
      have hint1 : Integrable (fun q : Euc N × ℝ => mollKernel N n q * v_t (z - q)) volume :=
        ((integrable_mollKernel N n).norm.mul_const (max B_t 0)).mono'
          ((integrable_mollKernel N n).aestronglyMeasurable.mul
            (hvt_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun q => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((hB_t _).trans (le_max_left _ _)) (norm_nonneg _))
      have hint2 : Integrable (fun q : Euc N × ℝ => mollKernel N n q * vlap (z - q)) volume :=
        ((integrable_mollKernel N n).norm.mul_const (max B_l 0)).mono'
          ((integrable_mollKernel N n).aestronglyMeasurable.mul
            (hvlap_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (ae_of_all _ fun q => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left ((hB_l _).trans (le_max_left _ _)) (norm_nonneg _))
      have hsub_z : mollify N n v_t z - mollify N n vlap z = mollify N n f z := by
        rw [mollify_apply, mollify_apply, mollify_apply, ← integral_sub hint1 hint2]
        exact integral_congr_ae (ae_of_all _ fun q => (mul_sub _ _ _).symm)
      have hdt_z := congrFun hdt_vn z
      have hlap_z := congrFun hlap_vn z
      dsimp only [gn, vn, Pi.add_apply] at hdt_z hlap_z ⊢
      linarith
    have hgn_c2 : ContDiff ℝ 2 gn := by
      rw [hgn_eq]; exact (contDiff_mollify n hf_cont).add (contDiff_mollify n hv)
    have hgn_supp : HasCompactSupport gn := by
      rw [hgn_eq]; exact (hasCompactSupport_mollify n hfc).add (hasCompactSupport_mollify n hvc)
    have hres_eq : smoothHeatResolvent 1 gn = vn :=
      funext fun z => smoothHeatResolvent_pde_eq_self one_pos hvn_c2 hvn_supp z
    obtain ⟨hbd_dt, hbd_lap⟩ := hC₀ one_pos hgn_c2 hgn_supp
    rw [hres_eq, hdt_vn] at hbd_dt
    rw [hres_eq, hlap_vn] at hbd_lap
    have hmoll_vt_cont : Continuous (mollify N n v_t) := (contDiff_mollify n hvt_cont).continuous
    have hmoll_vlap_cont : Continuous (mollify N n vlap) :=
      (contDiff_mollify n hvlap_cont).continuous
    have hmoll_f_cont : Continuous (mollify N n f) := (contDiff_mollify n hf_cont).continuous
    have hmoll_v_cont : Continuous (mollify N n v) := (contDiff_mollify n hv).continuous
    have hmeas_prod : ∀ {u : Euc N × ℝ → ℝ}, Continuous u →
        AEStronglyMeasurable u ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) :=
      fun hu => by rw [← Measure.volume_eq_prod]; exact hu.aestronglyMeasurable
    have htri_vt : eMixedLpNorm v_t r m volume volume ≤
        eMixedLpNorm (mollify N n v_t) r m volume volume +
          eMixedLpNorm (mollify N n v_t - v_t) r m volume volume := by
      have heq : v_t = mollify N n v_t + -(mollify N n v_t - v_t) := by ext z; simp
      conv_lhs => rw [heq]
      exact (eMixedLpNorm_add_le hr1.le hm1.le
        (hmeas_prod (hmoll_vt_cont.add (hmoll_vt_cont.sub hvt_cont).neg))).trans_eq
        (by rw [eMixedLpNorm_neg])
    have htri_vlap : eMixedLpNorm vlap r m volume volume ≤
        eMixedLpNorm (mollify N n vlap) r m volume volume +
          eMixedLpNorm (mollify N n vlap - vlap) r m volume volume := by
      have heq : vlap = mollify N n vlap + -(mollify N n vlap - vlap) := by ext z; simp
      conv_lhs => rw [heq]
      exact (eMixedLpNorm_add_le hr1.le hm1.le
        (hmeas_prod (hmoll_vlap_cont.add (hmoll_vlap_cont.sub hvlap_cont).neg))).trans_eq
        (by rw [eMixedLpNorm_neg])
    have htri_gn : eMixedLpNorm gn r m volume volume ≤
        (eMixedLpNorm f r m volume volume +
          eMixedLpNorm (mollify N n f - f) r m volume volume) +
        (eMixedLpNorm v r m volume volume +
          eMixedLpNorm (mollify N n v - v) r m volume volume) := by
      rw [hgn_eq]
      refine (eMixedLpNorm_add_le hr1.le hm1.le
        (hmeas_prod (hmoll_f_cont.add hmoll_v_cont))).trans (add_le_add ?_ ?_)
      · have heq : mollify N n f = f + (mollify N n f - f) := by ext z; simp
        conv_lhs => rw [heq]
        exact eMixedLpNorm_add_le hr1.le hm1.le
          (hmeas_prod (hf_cont.add (hmoll_f_cont.sub hf_cont)))
      · have heq : mollify N n v = v + (mollify N n v - v) := by ext z; simp
        conv_lhs => rw [heq]
        exact eMixedLpNorm_add_le hr1.le hm1.le
          (hmeas_prod (hv.add (hmoll_v_cont.sub hv)))
    calc eMixedLpNorm v_t r m volume volume + eMixedLpNorm vlap r m volume volume
        ≤ (eMixedLpNorm (mollify N n v_t) r m volume volume +
            eMixedLpNorm (mollify N n v_t - v_t) r m volume volume) +
          (eMixedLpNorm (mollify N n vlap) r m volume volume +
            eMixedLpNorm (mollify N n vlap - vlap) r m volume volume) :=
          add_le_add htri_vt htri_vlap
      _ = (eMixedLpNorm (mollify N n v_t) r m volume volume +
            eMixedLpNorm (mollify N n vlap) r m volume volume) +
          eMixedLpNorm (mollify N n v_t - v_t) r m volume volume +
          eMixedLpNorm (mollify N n vlap - vlap) r m volume volume := by ac_rfl
      _ ≤ (ENNReal.ofReal C₀ * eMixedLpNorm gn r m volume volume +
            ENNReal.ofReal C₀ * eMixedLpNorm gn r m volume volume) +
          eMixedLpNorm (mollify N n v_t - v_t) r m volume volume +
          eMixedLpNorm (mollify N n vlap - vlap) r m volume volume := by
          gcongr
      _ = ENNReal.ofReal (2 * C₀) * eMixedLpNorm gn r m volume volume +
          eMixedLpNorm (mollify N n v_t - v_t) r m volume volume +
          eMixedLpNorm (mollify N n vlap - vlap) r m volume volume := by
          congr 2
          rw [← add_mul, ← ENNReal.ofReal_add hC₀0.le hC₀0.le]
          ring_nf
      _ ≤ _ := by gcongr
  have hlim_f := tendsto_eMixedLpNorm_mollify_sub (r := r) (m := m) hf_cont hfc
  have hlim_v := tendsto_eMixedLpNorm_mollify_sub (r := r) (m := m) hv hvc
  have hlim_vt := tendsto_eMixedLpNorm_mollify_sub (r := r) (m := m) hvt_cont hvtc
  have hlim_vlap := tendsto_eMixedLpNorm_mollify_sub (r := r) (m := m) hvlap_cont hvlapc
  have ht_f : Tendsto (fun n => eMixedLpNorm f r m volume volume +
      eMixedLpNorm (mollify N n f - f) r m volume volume) atTop
      (𝓝 (eMixedLpNorm f r m volume volume)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlim_f
  have ht_v : Tendsto (fun n => eMixedLpNorm v r m volume volume +
      eMixedLpNorm (mollify N n v - v) r m volume volume) atTop
      (𝓝 (eMixedLpNorm v r m volume volume)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hlim_v
  have ht_mul : Tendsto (fun n => ENNReal.ofReal (2 * C₀) *
      ((eMixedLpNorm f r m volume volume + eMixedLpNorm (mollify N n f - f) r m volume volume) +
        (eMixedLpNorm v r m volume volume +
          eMixedLpNorm (mollify N n v - v) r m volume volume))) atTop
      (𝓝 (ENNReal.ofReal (2 * C₀) *
        (eMixedLpNorm f r m volume volume + eMixedLpNorm v r m volume volume))) :=
    ENNReal.Tendsto.const_mul (ht_f.add ht_v) (Or.inr ENNReal.ofReal_ne_top)
  have ht_rhs : Tendsto (fun n =>
      ENNReal.ofReal (2 * C₀) *
        ((eMixedLpNorm f r m volume volume +
            eMixedLpNorm (mollify N n f - f) r m volume volume) +
          (eMixedLpNorm v r m volume volume +
            eMixedLpNorm (mollify N n v - v) r m volume volume)) +
      eMixedLpNorm (mollify N n v_t - v_t) r m volume volume +
      eMixedLpNorm (mollify N n vlap - vlap) r m volume volume) atTop
      (𝓝 (ENNReal.ofReal (2 * C₀) *
        (eMixedLpNorm f r m volume volume + eMixedLpNorm v r m volume volume))) := by
    simpa only [add_zero] using (ht_mul.add hlim_vt).add hlim_vlap
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds ht_rhs hn_bound

end CompactSupportMaximalRegularity

end PDE
