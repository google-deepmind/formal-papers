module

public import PaperLib.Dynamics.Hyperbolic.CenterStableGraphExt
public import PaperLib.Dynamics.TransientCenter.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Dynamics.Hyperbolic.CenterStableManifoldExt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Dynamics.Flow.Variational
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.MeasureTheory.Measure.Haar.Differentiable

/-!
# Haar-Nullity and Spherical Convergent-Basin Nullity at Unstable Equilibria
This module proves Haar-nullity and product-of-spheres uniform-measure nullity of convergent
basins at equilibria whose linearization has at least one eigenvalue with positive real part:

1. **Haar-nullity of continuous graphs**: `Dynamics.addHaar_preimage_stableLipGraph_eq_zero` and
   `Dynamics.volume_preimage_stableLipGraph_eq_zero` show that
   `{x | Φ.symm (x - p) ∈ stableLipGraph τ}` has measure zero for every additive Haar measure
   whenever `Eu` is nontrivial.
2. **Euclidean flow and local trajectory basin nullity**:
   `Dynamics.addHaar_stays_in_closedBall_eq_zero_of_contDiffAt`,
   `Dynamics.addHaar_tendsto_eq_zero_of_isFlowOf`,
   `Dynamics.volume_tendsto_eq_zero_of_isFlowOf`, and
   `Dynamics.volume_tendsto_eq_zero_of_flowOfLipschitz` prove that locally confined trajectories and
   the basin of attraction to an equilibrium `p` with an unstable eigenvalue (`0 < z.re`) have
   Haar/Lebesgue measure zero.
3. **Product-of-spheres flow convergent-basin nullity**: `Dynamics.sphereProdTangentSubspace`,
   `Dynamics.pi_uniformSphereMeasure_tendsto_eq_zero_of_isFlowOf`, and
   `Dynamics.pi_uniformSphereMeasure_tendsto_eq_zero_of_flowOfLipschitz` establish
   `Measure.pi (fun _ ↦ uniformSphereMeasure E)` nullity of the convergent basin at an equilibrium
   `p : Fin m → Metric.sphere (0 : E) 1` whose restricted tangent Jacobian has a root with
   `0 < z.re`, via stereographic coordinate charts and radial cone extensions.
4. **Concrete `[Nontrivial]` active and sharpness witnesses**: planar center-unstable linear flow,
   unit-sphere unstable gradient flow on `Fin 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`,
   and a planar linear sink whose convergent basin is `Set.univ` with nonzero volume.

## Main declarations
- `Dynamics.addHaar_preimage_stableLipGraph_eq_zero`,
  `Dynamics.volume_preimage_stableLipGraph_eq_zero`.
- `Dynamics.addHaar_stays_in_closedBall_eq_zero_of_contDiffAt`,
  `Dynamics.addHaar_tendsto_eq_zero_of_isFlowOf`, `Dynamics.volume_tendsto_eq_zero_of_isFlowOf`,
  `Dynamics.volume_tendsto_eq_zero_of_flowOfLipschitz`.
- `Dynamics.sphereProdTangentSubspace`, `Dynamics.sphereProdTangentSubspace_def`,
  `Dynamics.mem_sphereProdTangentSubspace_iff`,
  `Dynamics.pi_uniformSphereMeasure_tendsto_eq_zero_of_isFlowOf`,
  `Dynamics.pi_uniformSphereMeasure_tendsto_eq_zero_of_flowOfLipschitz`.
- `Dynamics.exists_nontrivial_centerUnstable_flow_volume_zero`,
  `Dynamics.exists_nontrivial_productSphere_flow_measure_zero`,
  `Dynamics.exists_nontrivial_stable_flow_volume_ne_zero`.

Every declaration in this module uses only standard Lean axioms.

## References

* Nikita Karagodin, Yury Polyanskiy, Philippe Rigollet, *Clustering in Causal Attention
  Masking*, arXiv:2411.04990 (2024) (source licensed under CC BY 4.0). -/

public section

namespace Dynamics

open Set Function Filter Topology Metric MeasureTheory Polynomial
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff InnerProductSpace Uniformity

section BasinNullity

section GraphNullity

private lemma basis_prod_addHaar_stableLipGraph_eq_zero
    {E Es Eu : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    [MeasurableSpace Es] [BorelSpace Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu]
    [MeasurableSpace Eu] [BorelSpace Eu] [Nontrivial Eu]
    (Φ : (Es × Eu) ≃L[ℝ] E) (p : E) (τ : Es → Eu) (hτ : Continuous τ) :
    μ {x : E | Φ.symm (x - p) ∈ stableLipGraph τ} = 0 := by
  let bprod := (Module.finBasis ℝ Es).prod (Module.finBasis ℝ Eu)
  have hnull_prod : bprod.addHaar (stableLipGraph τ) = 0 := by
    rw [show stableLipGraph τ = {z : Es × Eu | z.2 = τ z.1} from
      Set.ext fun _ ↦ mem_stableLipGraph_iff]
    exact MeasureTheory.addHaar_graph_eq_zero_of_continuous bprod.addHaar hτ
  have himg_null : μ ((fun z : Es × Eu ↦ p + Φ z) '' stableLipGraph τ) = 0 :=
    DifferentiableOn.addHaar_image_eq_zero bprod.addHaar μ
      (LinearEquiv.finrank_eq Φ.toLinearEquiv).le
      ((Φ : (Es × Eu) →L[ℝ] E).differentiable.const_add p).differentiableOn hnull_prod
  have hset_eq : {x : E | Φ.symm (x - p) ∈ stableLipGraph τ} =
      (fun z : Es × Eu ↦ p + Φ z) '' stableLipGraph τ := by
    ext x
    simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun hx ↦ ⟨Φ.symm (x - p), hx, by rw [Φ.apply_symm_apply]; abel⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    simpa only [add_sub_cancel_left, Φ.symm_apply_apply] using hz
  rwa [hset_eq]

/-- Any continuous graph `stableLipGraph τ` pulled back under `x ↦ Φ.symm (x - p)` has measure
zero for every additive Haar measure on `E` whenever `Eu` is nontrivial. -/
theorem addHaar_preimage_stableLipGraph_eq_zero
    {E Es Eu : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu] [Nontrivial Eu]
    (Φ : (Es × Eu) ≃L[ℝ] E) (p : E) {τ : Es → Eu} (hτ : Continuous τ) :
    μ {x : E | Φ.symm (x - p) ∈ stableLipGraph τ} = 0 :=
  @basis_prod_addHaar_stableLipGraph_eq_zero E Es Eu _ _ _ _ _ μ _ _ _ _
    (borel Es) (@BorelSpace.mk Es _ (borel Es) rfl)
    _ _ _ (borel Eu) (@BorelSpace.mk Eu _ (borel Eu) rfl) _ Φ p τ hτ

/-- `volume`-nullity of `{x : E | Φ.symm (x - p) ∈ stableLipGraph τ}` for continuous `τ` and
nontrivial `Eu`. -/
theorem volume_preimage_stableLipGraph_eq_zero
    {E Es Eu : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] [FiniteDimensional ℝ Es]
    [NormedAddCommGroup Eu] [NormedSpace ℝ Eu] [FiniteDimensional ℝ Eu] [Nontrivial Eu]
    (Φ : (Es × Eu) ≃L[ℝ] E) (p : E) {τ : Es → Eu} (hτ : Continuous τ) :
    (volume : Measure E) {x : E | Φ.symm (x - p) ∈ stableLipGraph τ} = 0 :=
  addHaar_preimage_stableLipGraph_eq_zero volume Φ p hτ

end GraphNullity

section EuclideanFlowBasin

private lemma eq_flow_of_isIntegralCurveOn_Iic' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {φ : Flow ℝ E} {f : E → E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) {y : ℝ → E}
    (hy : IsIntegralCurveOn y (fun _ z ↦ f z) (Iic 0)) {t : ℝ} (ht : t ≤ 0) :
    y t = φ t (y 0) := by
  have hy_cont : ContinuousOn y (Icc t 0) := (hy.mono Icc_subset_Iic_self).continuousOn
  have hφ_cont : ContinuousOn (fun s ↦ φ s (y 0)) (Icc t 0) :=
    (φ.continuous continuous_id continuous_const).continuousOn
  obtain ⟨R₁, hR₁⟩ :=
    (isCompact_Icc.image_of_continuousOn hy_cont).isBounded.subset_closedBall (0 : E)
  obtain ⟨R₂, hR₂⟩ :=
    (isCompact_Icc.image_of_continuousOn hφ_cont).isBounded.subset_closedBall (0 : E)
  let R : ℝ := max (max R₁ R₂) 1
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    (nonempty_closedBall.mpr (le_trans zero_le_one (le_max_right _ _)))
    ((hf.continuous_fderiv one_ne_zero).nnNorm).continuousOn
  have hlip : LipschitzOnWith ‖fderiv ℝ f z₀‖₊ f (closedBall (0 : E) R) :=
    (convex_closedBall (0 : E) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ ↦ hf.differentiable one_ne_zero z) (fun z hz ↦ hz₀ hz)
  exact ODE_solution_unique_of_mem_Icc_left (a := t) (b := 0) (v := fun _ z ↦ f z)
    (s := fun _ ↦ closedBall (0 : E) R) (K := ‖fderiv ℝ f z₀‖₊) (fun _ _ ↦ hlip)
    hy_cont (fun s hs ↦ (hy s hs.2).mono (Iic_subset_Iic.mpr hs.2))
    (fun s hs ↦ closedBall_subset_closedBall ((le_max_left R₁ R₂).trans (le_max_left _ 1))
      (hR₁ ⟨s, Ioc_subset_Icc_self hs, rfl⟩))
    hφ_cont (fun s _ ↦ (hφ (y 0) s).hasDerivWithinAt)
    (fun s hs ↦ closedBall_subset_closedBall ((le_max_right R₁ R₂).trans (le_max_left _ 1))
      (hR₂ ⟨s, Ioc_subset_Icc_self hs, rfl⟩))
    (by simp only [Flow.map_zero_apply]) ⟨le_rfl, ht⟩

private lemma flow_eq_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : Flow ℝ E} {f : E → E} {p : E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hfp : f p = 0) (t : ℝ) :
    φ t p = p := by
  rcases le_total t 0 with ht | ht
  · have hy : IsIntegralCurveOn (fun _ : ℝ ↦ p) (fun _ z ↦ f z) (Iic 0) :=
      fun s _ ↦ by simpa only [hfp] using (hasDerivAt_const s p).hasDerivWithinAt
    exact (eq_flow_of_isIntegralCurveOn_Iic' hφ hf hy ht).symm
  · have hy : IsIntegralCurveOn (fun _ : ℝ ↦ p) (fun _ z ↦ -f z) (Iic 0) :=
      fun s _ ↦ by simpa only [hfp, neg_zero] using (hasDerivAt_const s p).hasDerivWithinAt
    simpa only [Flow.reverse_apply, neg_neg] using
      (eq_flow_of_isIntegralCurveOn_Iic' hφ.reverse hf.neg hy (neg_nonpos.mpr ht)).symm

private lemma local_cutoff_time_one_flow_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → E} {p : E} (hf : ContDiffAt ℝ 1 f p) (hfp : f p = 0) :
    ∃ (r₀ : ℝ) (fCut : E → E) (K : ℝ≥0) (hLip : LipschitzWith K fCut),
      0 < r₀ ∧
      EqOn fCut f (closedBall p r₀) ∧
      (∀ t : ℝ, TauCeti.flowOfLipschitz fCut hLip t p = p) ∧
      ContDiff ℝ 1 (TauCeti.flowOfLipschitz fCut hLip 1) ∧
      HasFDerivAt (TauCeti.flowOfLipschitz fCut hLip 1)
        (NormedSpace.exp ((1 : ℝ) • fderiv ℝ f p)) p := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨R, hR_pos, hR⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by simp))
  let r₀ : ℝ := R / 2
  have hr₀_pos : 0 < r₀ := half_pos hR_pos
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_tsupp⟩ :=
    (isCompact_closedBall p r₀).exists_contDiff_cutoff isOpen_ball
      (closedBall_subset_ball (half_lt_self hR_pos))
  let fCut : E → E := fun x ↦ χ x • f x
  have hfCut_cd : ContDiff ℝ 1 fCut := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball p R
    · exact ((hχ_cd.contDiffAt).of_le (by simp)).smul (hR hx)
    · have hx_supp : x ∉ tsupport χ := fun hs ↦ hx (hχ_tsupp hs)
      have hev : fCut =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx_supp] with y hy
        have hy_supp : y ∉ support χ := fun hs ↦ hy (subset_tsupport χ hs)
        simp only [fCut, Function.notMem_support.mp hy_supp, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall p R).exists_isMaxOn
    (nonempty_closedBall.mpr hR_pos.le)
    ((hfCut_cd.continuous_fderiv one_ne_zero).nnNorm).continuousOn
  have hfCut_lip : LipschitzWith ‖fderiv ℝ fCut z₀‖₊ fCut :=
    lipschitzWith_of_nnNorm_fderiv_le (hfCut_cd.differentiable one_ne_zero) fun x ↦ by
      by_cases hx : dist x p ≤ R
      · exact hz₀ (mem_closedBall.mpr hx)
      · have hopen := (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
          (not_le.mp hx)
        have hev : fCut =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
          filter_upwards [hopen] with y hy
          have hy_not_ball : y ∉ ball p R := by simpa [mem_ball, not_lt] using le_of_lt hy
          have hy_not_supp : y ∉ support χ := fun hsupp ↦
            hy_not_ball (hχ_tsupp (subset_tsupport χ hsupp))
          simp only [fCut, Function.notMem_support.mp hy_not_supp, zero_smul]
        rw [hev.fderiv_eq, fderiv_const_apply, nnNorm_zero]
        exact bot_le
  have hfCut_eq : EqOn fCut f (closedBall p r₀) := fun x hx ↦ by
    have h1 : χ x = 1 := interior_subset (hχ_one hx)
    simp only [fCut, h1, one_smul]
  let ψ : Flow ℝ E := TauCeti.flowOfLipschitz fCut hfCut_lip
  have hfCut_deriv : fderiv ℝ fCut p = fderiv ℝ f p :=
    (eventuallyEq_of_mem (closedBall_mem_nhds p hr₀_pos) hfCut_eq).fderiv_eq
  have hψp : ∀ t : ℝ, ψ t p = p :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hfCut_lip p).mpr
      (by rw [hfCut_eq (mem_closedBall_self hr₀_pos.le), hfp])
  have hvar1 : fderiv ℝ (ψ 1) p = NormedSpace.exp ((1 : ℝ) • fderiv ℝ f p) := by
    ext w
    have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ fderiv ℝ (ψ r) p w)
        (fderiv ℝ f p (fderiv ℝ (ψ u) p w)) (Ici u) u := fun u _ ↦ by
      have h := TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hfCut_lip hfCut_cd p w u
      simp only [ψ, hψp u, hfCut_deriv] at h ⊢
      exact h.hasDerivWithinAt
    have h := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      ((TauCeti.continuous_fderiv_flowOfLipschitz hfCut_lip hfCut_cd p).clm_apply
        continuous_const).continuousOn hderiv zero_le_one
    have h0 : fderiv ℝ (ψ 0) p w = w := by
      rw [show ψ 0 = id from funext fun x ↦ ψ.map_zero_apply x, fderiv_id]
      rfl
    exact h.trans (by rw [h0])
  have hψ1_cd : ContDiff ℝ 1 (ψ 1) := by
    simpa using TauCeti.contDiff_flowOfLipschitz_apply 0 fCut hfCut_lip (by simpa using hfCut_cd) 1
  have hfd : HasFDerivAt (ψ 1) (NormedSpace.exp ((1 : ℝ) • fderiv ℝ f p)) p :=
    hvar1 ▸ (hψ1_cd.differentiable one_ne_zero p).hasFDerivAt
  exact ⟨r₀, fCut, ‖fderiv ℝ fCut z₀‖₊, hfCut_lip, hr₀_pos, hfCut_eq, hψp, hψ1_cd, hfd⟩

private lemma time_one_contDiffAt_hasFDerivAt_exp_at {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {φ : Flow ℝ E} {f : E → E} {p : E}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f) (hfp : f p = 0) :
    ContDiffAt ℝ 1 (fun x ↦ φ 1 x) p ∧
      HasFDerivAt (fun x ↦ φ 1 x) (NormedSpace.exp ((1 : ℝ) • fderiv ℝ f p)) p := by
  obtain ⟨r₀, fCut, _, hfCut_lip, hr₀_pos, hfCut_eq, _, hψ1_cd, hfd⟩ :=
    local_cutoff_time_one_flow_of_contDiffAt hf.contDiffAt hfp
  let ψ : Flow ℝ E := TauCeti.flowOfLipschitz fCut hfCut_lip
  have hopen : IsOpen {q : ℝ × E | dist (φ q.1 q.2) p < r₀} :=
    isOpen_lt ((φ.continuous continuous_fst continuous_snd).dist continuous_const) continuous_const
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({p} : Set E) ⊆ {q : ℝ × E | dist (φ q.1 q.2) p < r₀} := by
    rintro ⟨s, y⟩ ⟨_, rfl⟩
    simp only [mem_ofPred_eq, flow_eq_of_zero hφ hf hfp s, dist_self, hr₀_pos]
  obtain ⟨_, V, -, hVopen, hIccW, hpV, hWV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
  have hev : (fun x ↦ φ 1 x) =ᶠ[𝓝 p] (fun x ↦ ψ 1 x) :=
    Filter.eventuallyEq_of_mem (hVopen.mem_nhds (hpV rfl)) fun x hx ↦ by
      have hcurve : IsIntegralCurveOn (fun s ↦ φ s x) (fun _ z ↦ fCut z) (uIcc 0 1) := by
        intro s hs
        rw [uIcc_of_le zero_le_one] at hs
        dsimp only
        rw [hfCut_eq (mem_closedBall.mpr (le_of_lt (hWV (mk_mem_prod (hIccW hs) hx))))]
        exact (hφ x s).hasDerivWithinAt
      simpa only [Flow.map_zero_apply] using
        TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hfCut_lip hcurve le_rfl
  exact ⟨hψ1_cd.contDiffAt.congr_of_eventuallyEq hev, hfd.congr_of_eventuallyEq hev⟩

/-- **Local center-stable Haar nullity for locally confined trajectories**: if `v` is `C¹` at an
equilibrium `p` (`v p = 0`) whose linearization `fderiv ℝ v p` has a complex characteristic
polynomial root with `0 < z.re`, then there exists `r > 0` such that any set `S` of initial
points admitting forward `v`-trajectories remaining in `closedBall p r` has `μ S = 0`. -/
theorem addHaar_stays_in_closedBall_eq_zero_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : E → E} {p : E} (hv0 : v p = 0) (hv : ContDiffAt ℝ 1 v p)
    (hz : ∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ v p : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
      0 < z.re) :
    ∃ r > 0, ∀ S : Set E,
      (∀ x ∈ S, ∃ γ : ℝ → E, γ 0 = x ∧
        ∀ t ∈ Ici (0 : ℝ), γ t ∈ closedBall p r ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) →
      μ S = 0 := by
  obtain ⟨r₀, vCut, _, hvCut_lip, hr₀_pos, hvCut_eq, hψp, hψ1_cd, hψ1_fd⟩ :=
    local_cutoff_time_one_flow_of_contDiffAt hv hv0
  let ψ : Flow ℝ E := TauCeti.flowOfLipschitz vCut hvCut_lip
  have hFD : HasStrictFDerivAt (fun x ↦ ψ 1 x) (NormedSpace.exp ((1 : ℝ) • fderiv ℝ v p)) p :=
    hψ1_fd.fderiv ▸ hψ1_cd.hasStrictFDerivAt one_ne_zero
  obtain ⟨Es, Eu, instNACGs, instNSs, _, hFDs, instNACGu, instNSu, _, hFDu, hEu_nontriv,
    r₁, Φ, τ, hr₁_pos, _, ⟨_, hτ_lip⟩, horbit⟩ :=
    exists_localCenterStableGraph_of_hasStrictFDerivAt_exp (hψp 1) hFD hz
  let S_loc : Set E := {y : E | Φ.symm (y - p) ∈ stableLipGraph τ}
  have hS_loc : μ S_loc = 0 :=
    @addHaar_preimage_stableLipGraph_eq_zero E Es Eu _ _ _ _ _ μ _
      instNACGs instNSs hFDs instNACGu instNSu hFDu hEu_nontriv Φ p τ hτ_lip.continuous
  refine ⟨min r₀ r₁, lt_min hr₀_pos hr₁_pos, fun S hS ↦ ?_⟩
  refine measure_mono_null (fun x hx ↦ ?_) hS_loc
  obtain ⟨γ, hγ0, hγ⟩ := hS x hx
  let u : ℕ → E := fun n ↦ γ (n : ℝ)
  have hu_ball : ∀ n : ℕ, u n ∈ closedBall p r₁ := fun n ↦
    closedBall_subset_closedBall (min_le_right _ _) (hγ (n : ℝ) (Nat.cast_nonneg n)).1
  have hu_step : ∀ n : ℕ, ψ 1 (u n) = u (n + 1) := fun n ↦ by
    have hcurve : IsIntegralCurveOn (fun s ↦ γ ((n : ℝ) + s)) (fun _ z ↦ vCut z) (uIcc 0 1) := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hns : (0 : ℝ) ≤ (n : ℝ) + s := by linarith [Nat.cast_nonneg (α := ℝ) n, hs.1]
      have hball0 : γ ((n : ℝ) + s) ∈ closedBall p r₀ :=
        closedBall_subset_closedBall (min_le_left _ _) (hγ ((n : ℝ) + s) hns).1
      dsimp only
      rw [hvCut_eq hball0]
      have hmaps : MapsTo (fun t : ℝ ↦ (n : ℝ) + t) (uIcc 0 1) (Ici 0) := fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        exact mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n, ht.1])
      have hd_shift : HasDerivWithinAt (fun t : ℝ ↦ (n : ℝ) + t) 1 (uIcc 0 1) s :=
        ((hasDerivAt_id s).const_add (n : ℝ)).hasDerivWithinAt
      have hd_γ := ((hγ ((n : ℝ) + s) hns).2)
      simpa only [Function.comp_def, one_smul] using HasDerivWithinAt.scomp s hd_γ hd_shift hmaps
    have hflow := TauCeti.eq_flowOfLipschitz_of_isIntegralCurveOn hvCut_lip hcurve le_rfl
    simpa only [u, Nat.cast_add, Nat.cast_one, add_zero] using hflow.symm
  have h0 := horbit u hu_ball hu_step 0
  simpa only [u, Nat.cast_zero, hγ0, S_loc, mem_ofPred_eq] using h0

/-- **Additive-Haar basin nullity at an unstable equilibrium**: if `f : E → E` is `C¹` on a
finite-dimensional real normed space, `φ : Flow ℝ E` is a `C¹` flow of `f`, `f p = 0`, and
`fderiv ℝ f p` has a complex characteristic polynomial root with `0 < z.re`, then the set of
points converging to `p` as `t → +∞` has measure zero for every additive Haar measure `μ` on `E`. -/
theorem addHaar_tendsto_eq_zero_of_isFlowOf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {φ : Flow ℝ E} {f : E → E} {p : E}
    (hφ : IsFlowOf φ f) (hφ_diff : ∀ t : ℝ, Differentiable ℝ (φ t))
    (hf : ContDiff ℝ 1 f) (hfp : f p = 0)
    (hpos : ∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ f p : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
      0 < z.re) :
    μ {x : E | Filter.Tendsto (fun t : ℝ ↦ φ t x) Filter.atTop (𝓝 p)} = 0 := by
  obtain ⟨r, hr_pos, hstays⟩ :=
    addHaar_stays_in_closedBall_eq_zero_of_contDiffAt μ hfp hf.contDiffAt hpos
  let S_loc : Set E := {y : E | ∃ γ : ℝ → E, γ 0 = y ∧
    ∀ t ∈ Ici (0 : ℝ), γ t ∈ closedBall p r ∧ HasDerivWithinAt γ (f (γ t)) (Ici 0) t}
  have hS_loc : μ S_loc = 0 := hstays S_loc fun _ h ↦ h
  have hsub : {x : E | Filter.Tendsto (fun t : ℝ ↦ φ t x) Filter.atTop (𝓝 p)} ⊆
      ⋃ k : ℕ, (φ (-(k : ℝ))) '' S_loc := by
    intro x hx
    obtain ⟨T, hT⟩ :=
      eventually_atTop.mp ((mem_ofPred_eq.mp hx).eventually (closedBall_mem_nhds p hr_pos))
    let k : ℕ := Nat.ceil (max T 0)
    have hkT : T ≤ (k : ℝ) := (le_max_left T 0).trans (Nat.le_ceil _)
    have hy_mem : φ (k : ℝ) x ∈ S_loc := by
      refine ⟨fun s ↦ φ ((k : ℝ) + s) x, by dsimp only; rw [add_zero], fun s hs ↦ ⟨?_, ?_⟩⟩
      · exact hT ((k : ℝ) + s) (by linarith [mem_Ici.mp hs])
      · have hmaps : MapsTo (fun u : ℝ ↦ (k : ℝ) + u) (Ici 0) (Ici 0) :=
          fun u hu ↦ mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k, mem_Ici.mp hu])
        have hd_shift : HasDerivWithinAt (fun u : ℝ ↦ (k : ℝ) + u) 1 (Ici 0) s :=
          ((hasDerivAt_id s).const_add (k : ℝ)).hasDerivWithinAt
        have hd_φ : HasDerivWithinAt (fun u : ℝ ↦ φ u x) (f (φ ((k : ℝ) + s) x)) (Ici 0)
            ((k : ℝ) + s) := (hφ x ((k : ℝ) + s)).hasDerivWithinAt
        simpa only [Function.comp_def, one_smul] using hd_φ.scomp s hd_shift hmaps
    refine mem_iUnion.mpr ⟨k, φ (k : ℝ) x, hy_mem, ?_⟩
    rw [← φ.map_add, neg_add_cancel, Flow.map_zero_apply]
  refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
  exact (hφ_diff (-(k : ℝ))).differentiableOn.addHaar_image_eq_zero μ μ le_rfl hS_loc

/-- **Euclidean flow basin nullity (`volume_tendsto_eq_zero_of_isFlowOf`)**: if `f : E → E` is `C¹`
on a finite-dimensional real normed space, `φ : Flow ℝ E` is a `C¹` flow of `f`, `f p = 0`, and
`fderiv ℝ f p` has a complex characteristic polynomial root with `0 < z.re`, then
`(volume : Measure E) {x : E | Filter.Tendsto (fun t : ℝ ↦ φ t x) Filter.atTop (𝓝 p)} = 0`. -/
theorem volume_tendsto_eq_zero_of_isFlowOf
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {φ : Flow ℝ E} {f : E → E} {p : E}
    (hφ : IsFlowOf φ f) (hφ_diff : ∀ t : ℝ, Differentiable ℝ (φ t))
    (hf : ContDiff ℝ 1 f) (hfp : f p = 0)
    (hpos : ∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ f p : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
      0 < z.re) :
    (volume : Measure E) {x : E | Filter.Tendsto (fun t : ℝ ↦ φ t x) Filter.atTop (𝓝 p)} = 0 :=
  addHaar_tendsto_eq_zero_of_isFlowOf volume hφ hφ_diff hf hfp hpos

/-- Specialization of `Dynamics.volume_tendsto_eq_zero_of_isFlowOf` to
`TauCeti.flowOfLipschitz f hLip`. -/
theorem volume_tendsto_eq_zero_of_flowOfLipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {f : E → E} {K : ℝ≥0} {p : E}
    (hf : ContDiff ℝ 1 f) (hLip : LipschitzWith K f) (hfp : f p = 0)
    (hpos : ∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ f p : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
      0 < z.re) :
    (volume : Measure E)
      {x : E | Filter.Tendsto (fun t : ℝ ↦ TauCeti.flowOfLipschitz f hLip t x)
        Filter.atTop (𝓝 p)} = 0 :=
  volume_tendsto_eq_zero_of_isFlowOf
    (fun x t ↦ TauCeti.hasDerivAt_flowOfLipschitz hLip x t)
    (TauCeti.differentiable_flowOfLipschitz_apply hLip hf) hf hfp hpos

end EuclideanFlowBasin

section ProductSphereFlowBasin

/-- The tangent submodule `{v : Fin m → E | ∀ i, ⟪v i, (p i : E)⟫_ℝ = 0}` to the product of unit
spheres `(Metric.sphere (0 : E) 1)^m` at `p`. -/
@[expose] def sphereProdTangentSubspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (p : Fin m → Metric.sphere (0 : E) 1) : Submodule ℝ (Fin m → E) where
  carrier := {v : Fin m → E | ∀ i : Fin m, ⟪v i, (p i : E)⟫_ℝ = 0}
  zero_mem' _ := inner_zero_left _
  add_mem' {u v} hu hv i := by rw [Pi.add_apply, inner_add_left, hu i, hv i, add_zero]
  smul_mem' c {v} hv i := by rw [Pi.smul_apply, inner_smul_left, hv i, mul_zero]

/-- Definitional expansion of `Dynamics.sphereProdTangentSubspace`. -/
lemma sphereProdTangentSubspace_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (p : Fin m → Metric.sphere (0 : E) 1) :
    sphereProdTangentSubspace p =
      { carrier := {v : Fin m → E | ∀ i : Fin m, ⟪v i, (p i : E)⟫_ℝ = 0}
        zero_mem' := fun _ ↦ inner_zero_left _
        add_mem' := fun {u v} hu hv i ↦ by rw [Pi.add_apply, inner_add_left, hu i, hv i, add_zero]
        smul_mem' := fun c {v} hv i ↦ by
          rw [Pi.smul_apply, inner_smul_left, hv i, mul_zero] } := rfl

@[simp, grind =]
lemma mem_sphereProdTangentSubspace_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {p : Fin m → Metric.sphere (0 : E) 1} {v : Fin m → E} :
    v ∈ sphereProdTangentSubspace p ↔ ∀ i : Fin m, ⟪v i, (p i : E)⟫_ℝ = 0 := Iff.rfl

private def unitConeSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ)
    (M : Set (Fin m → Metric.sphere (0 : E) 1)) : Set (Fin m → E) :=
  {x : Fin m → E | ∃ (hx : ∀ i : Fin m, x i ≠ 0),
    (∀ i : Fin m, ‖x i‖ < 1) ∧
    (fun i : Fin m ↦ (homeomorphUnitSphereProd E ⟨x i, hx i⟩).1) ∈ M}

private lemma sigmaFinite_comap_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : Measure β) [SigmaFinite μ] :
    SigmaFinite (μ.comap f) := by
  let S := μ.toFiniteSpanningSetsIn
  refine ⟨⟨fun n ↦ f ⁻¹' S.set n, fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩
  · have hm : MeasurableSet (f ⁻¹' S.set n) := (S.set_mem n).preimage hf
    exact (Measure.comap_apply_le f μ hm.nullMeasurableSet).trans_lt
      ((measure_mono (image_preimage_subset f (S.set n))).trans_lt (S.finite n))
  · rw [← preimage_iUnion, S.spanning, preimage_univ]

private lemma pi_uniformSphereMeasure_eq_zero_of_unitConeSet_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E) (m : ℕ)
    (M : Set (Fin m → Metric.sphere (0 : E) 1))
    (hcone : (volume : Measure (Fin m → E)) (unitConeSet m M) = 0) :
    Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.uniformSphereMeasure E) M = 0 := by
  let +nondep : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le zero_lt_two hd)
  let +nondep : SigmaFinite ((volume : Measure E).comap (Subtype.val : ({0}ᶜ : Set E) → E)) :=
    sigmaFinite_comap_of_measurable measurable_subtypeVal volume
  let +nondep : SigmaFinite ((volume : Measure E).toSphere) := inferInstance
  let +nondep : SigmaFinite (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := inferInstance
  let +nondep : SigmaFinite ((volume : Measure E).toSphere.prod
      (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := inferInstance
  let e₁ : (Fin m → ({0}ᶜ : Set E)) ≃ᵐ (Fin m → Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) :=
    MeasurableEquiv.piCongrRight (fun _ ↦ (homeomorphUnitSphereProd E).toMeasurableEquiv)
  let e₂ : (Fin m → Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) ≃ᵐ
      ((Fin m → Metric.sphere (0 : E) 1) × (Fin m → Set.Ioi (0 : ℝ))) :=
    MeasurableEquiv.arrowProdEquivProdArrow _ _ _
  have he : MeasurePreserving (e₁.trans e₂)
      (Measure.pi fun _ : Fin m ↦ (volume : Measure E).comap (Subtype.val : ({0}ᶜ : Set E) → E))
      ((Measure.pi fun _ : Fin m ↦ (volume : Measure E).toSphere).prod
        (Measure.pi fun _ : Fin m ↦ Measure.volumeIoiPow (Module.finrank ℝ E - 1))) :=
    (measurePreserving_pi _ _ fun _ ↦
      Measure.measurePreserving_homeomorphUnitSphereProd volume).trans
      (measurePreserving_arrowProdEquivProdArrow _ _ _ _ _)
  let ι_nz : (Fin m → ({0}ᶜ : Set E)) → (Fin m → E) := fun z i ↦ (z i : E)
  have hι_emb : MeasurableEmbedding ι_nz := by
    let U_nz : Set (Fin m → E) := Set.univ.pi (fun _ : Fin m ↦ ({0}ᶜ : Set E))
    have hUnz_open : IsOpen U_nz := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_compl_singleton
    let e_sub : (Fin m → ({0}ᶜ : Set E)) ≃ᵐ U_nz :=
      { toFun := fun z ↦ ⟨ι_nz z, fun i _ ↦ (z i).property⟩
        invFun := fun x i ↦ ⟨x.val i, x.property i trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        measurable_toFun :=
          (measurable_pi_iff.mpr fun i ↦
            measurable_subtypeVal.comp (measurable_pi_apply i)).subtype_mk
        measurable_invFun := measurable_pi_iff.mpr fun i ↦
          ((measurable_pi_apply i).comp measurable_subtypeVal).subtype_mk }
    refine ⟨fun z₁ z₂ h ↦ funext fun i ↦ Subtype.ext (congr_fun h i),
      measurable_pi_iff.mpr fun i ↦ measurable_subtypeVal.comp (measurable_pi_apply i),
      fun s hs ↦ ?_⟩
    have himg : ι_nz '' s = Subtype.val '' (e_sub '' s) := by
      ext x
      simp only [mem_image, e_sub, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Subtype.exists]
      constructor
      · rintro ⟨z, hzs, rfl⟩
        exact ⟨ι_nz z, fun i _ ↦ (z i).property, ⟨z, hzs, rfl⟩, rfl⟩
      · rintro ⟨_, _, ⟨z, hzs, h_eq⟩, rfl⟩
        exact ⟨z, hzs, congr_arg Subtype.val h_eq⟩
    rw [himg]
    exact (MeasurableEmbedding.subtypeVal hUnz_open.measurableSet).measurableSet_image.mpr
      (e_sub.measurableEmbedding.measurableSet_image.mpr hs)
  have hpi_comap :
      Measure.pi (fun _ : Fin m ↦ (volume : Measure E).comap (Subtype.val : ({0}ᶜ : Set E) → E)) =
        (volume : Measure (Fin m → E)).comap ι_nz := by
    let +nondep :
        ∀ _ : Fin m, SigmaFinite ((volume : Measure E).comap (Subtype.val : ({0}ᶜ : Set E) → E)) :=
      fun _ ↦ inferInstance
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [hι_emb.comap_apply]
    have himg : ι_nz '' Set.univ.pi s = Set.univ.pi (fun i ↦ Subtype.val '' s i) := by
      ext x
      simp only [mem_image, Set.mem_pi, mem_univ, forall_true_left, ι_nz]
      constructor
      · rintro ⟨z, hz, rfl⟩ i
        exact ⟨z i, hz i, rfl⟩
      · intro hx
        choose z hz_mem hz_eq using hx
        exact ⟨z, hz_mem, funext hz_eq⟩
    rw [himg, volume_pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comap_apply]
  let J : Set (Set.Ioi (0 : ℝ)) := Set.Iio ⟨1, zero_lt_one⟩
  let J_pi : Set (Fin m → Set.Ioi (0 : ℝ)) := Set.univ.pi (fun _ : Fin m ↦ J)
  have hJ_val : Measure.volumeIoiPow (Module.finrank ℝ E - 1) J =
      ENNReal.ofReal ((1 : ℝ) ^ (Module.finrank ℝ E - 1 + 1) /
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1)) :=
    Measure.volumeIoiPow_apply_Iio (Module.finrank ℝ E - 1) ⟨1, zero_lt_one⟩
  have hJ_pos : 0 < Measure.volumeIoiPow (Module.finrank ℝ E - 1) J := by
    rw [hJ_val]
    exact ENNReal.ofReal_pos.mpr (div_pos (pow_pos zero_lt_one _)
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
  have hJpi_pos :
      0 < (Measure.pi fun _ : Fin m ↦ Measure.volumeIoiPow (Module.finrank ℝ E - 1)) J_pi := by
    dsimp only [J_pi]
    rw [Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hJ_pos.ne')
  have hcone_eq : ι_nz '' ((e₁.trans e₂) ⁻¹' (M ×ˢ J_pi)) = unitConeSet m M := by
    ext x
    simp only [mem_image, mem_preimage, mem_prod, unitConeSet, mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨hzM, hzJ⟩, rfl⟩
      refine ⟨fun i ↦ (z i).property, fun i ↦ ?_, hzM⟩
      have hlt : (((e₁.trans e₂) z).2 i : ℝ) < 1 := by
        simpa only [J, mem_Iio, ← Subtype.coe_lt_coe] using hzJ i trivial
      exact (homeomorphUnitSphereProd_apply_snd_coe E (z i)).symm.trans_lt hlt
    · rintro ⟨hx, hx1, hxM⟩
      refine ⟨fun i ↦ ⟨x i, hx i⟩, ⟨hxM, fun i _ ↦ ?_⟩, rfl⟩
      simp only [J, mem_Iio, ← Subtype.coe_lt_coe]
      exact (homeomorphUnitSphereProd_apply_snd_coe E ⟨x i, hx i⟩).trans_lt (hx1 i)
  have hprod_zero :
      (Measure.pi fun _ : Fin m ↦ (volume : Measure E).toSphere) M *
        (Measure.pi fun _ : Fin m ↦ Measure.volumeIoiPow (Module.finrank ℝ E - 1)) J_pi = 0 := by
    rw [← Measure.prod_prod, ← he.map_eq, MeasurableEquiv.map_apply, hpi_comap, hι_emb.comap_apply,
      hcone_eq, hcone]
  have hraw_zero : (Measure.pi fun _ : Fin m ↦ (volume : Measure E).toSphere) M = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_right hJpi_pos.ne'
  let c_E : ℝ≥0∞ := ((volume : Measure E).toSphere univ)⁻¹
  have hpi_eq : Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.uniformSphereMeasure E) =
      (c_E ^ m) • Measure.pi (fun _ : Fin m ↦ (volume : Measure E).toSphere) := by
    refine Measure.pi_eq fun s _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.pi_pi]
    rw [show c_E ^ m = ∏ _i : Fin m, c_E by simp, ← Finset.prod_mul_distrib]
    exact (Finset.prod_congr rfl fun i _ ↦ by
      rw [TauCeti.Probability.uniformSphereMeasure_def E, smul_apply, smul_eq_mul]).symm
  rw [hpi_eq, smul_apply, smul_eq_mul, hraw_zero, mul_zero]

private lemma exp_restrict_eq_exp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {W : Submodule ℝ V} [CompleteSpace W]
    (A : V →L[ℝ] V) (hW : ∀ v ∈ W, A v ∈ W) (t : ℝ) (u : W) :
    (NormedSpace.exp (t • A.restrict hW) u : V) = NormedSpace.exp (t • A) (u : V) := by
  let A_res : W →L[ℝ] W := A.restrict hW
  let γ : ℝ → V := fun s ↦ (NormedSpace.exp (s • A_res) u : V)
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt γ (A (γ s)) (Ici s) s := fun s _ ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A_res) u)
        (A_res (NormedSpace.exp (s • A_res) u)) s := by
      simpa [mul_apply_eq_comp] using
        (hasDerivAt_exp_smul_const' A_res s).clm_apply (hasDerivAt_const s u)
    exact (W.subtypeL.hasFDerivAt.comp_hasDerivAt s hd).hasDerivWithinAt
  have hcont : ContinuousOn γ (Ici 0) :=
    (W.subtypeL.continuous.comp ((differentiable_exp_smul_const ℝ A_res).continuous.clm_apply
      continuous_const)).continuousOn
  rcases le_total 0 t with ht | ht
  · simpa [γ] using ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hcont hderiv ht
  · let γ' : ℝ → V := fun s ↦ (NormedSpace.exp (s • (-A_res)) u : V)
    have hderiv' : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt γ' ((-A) (γ' s)) (Ici s) s := fun s _ ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • (-A_res)) u)
          ((-A_res) (NormedSpace.exp (s • (-A_res)) u)) s := by
        simpa [mul_apply_eq_comp] using
          (hasDerivAt_exp_smul_const' (-A_res) s).clm_apply (hasDerivAt_const s u)
      exact (W.subtypeL.hasFDerivAt.comp_hasDerivAt s hd).hasDerivWithinAt
    have hcont' : ContinuousOn γ' (Ici 0) :=
      (W.subtypeL.continuous.comp ((differentiable_exp_smul_const ℝ (-A_res)).continuous.clm_apply
        continuous_const)).continuousOn
    have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      hcont' hderiv' (neg_nonneg.mpr ht)
    simpa [γ', neg_smul, smul_neg, neg_neg] using heq

private lemma exp_conj_cle {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : V ≃L[ℝ] W) (B : W →L[ℝ] W) (v : V) :
    NormedSpace.exp ((1 : ℝ) • ((L.symm : W →L[ℝ] V).comp (B.comp (L : V →L[ℝ] W)))) v =
      L.symm (NormedSpace.exp ((1 : ℝ) • B) (L v)) := by
  let C_op : V →L[ℝ] V := (L.symm : W →L[ℝ] V).comp (B.comp (L : V →L[ℝ] W))
  let γ : ℝ → V := fun s ↦ L.symm (NormedSpace.exp (s • B) (L v))
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt γ (C_op (γ s)) (Ici s) s := fun s _ ↦ by
    have hd := (hasDerivAt_exp_smul_const' B s).clm_apply (hasDerivAt_const s (L v))
    have hd' : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • B) (L v))
        (B (NormedSpace.exp (s • B) (L v))) s := by simpa [mul_apply_eq_comp] using hd
    exact (((L.symm : W →L[ℝ] V).hasFDerivAt.comp_hasDerivAt s hd').hasDerivWithinAt).congr_deriv
      (by simp [C_op, γ])
  have hcont : ContinuousOn γ (Ici 0) :=
    (L.symm.continuous.comp ((differentiable_exp_smul_const ℝ B).continuous.clm_apply
      continuous_const)).continuousOn
  simpa [γ, C_op] using
    (ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt hcont hderiv zero_le_one).symm

private lemma volume_pi_isAddHaarMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (Fin m → E)) := {}

private lemma stereographic_amb_extension
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (d' : ℕ) [Fact (Module.finrank ℝ E = d' + 1)] (m : ℕ)
    (p : Fin m → Metric.sphere (0 : E) 1) :
    let W := EuclideanSpace ℝ (Fin d')
    let V := Fin m → W
    let Ψ : V → (Fin m → E) := fun w i ↦ ((stereographic' d' (-p i)).symm (w i) : E)
    ∃ (stereoAmb : (Fin m → E) → V) (Ω_prod : Set (Fin m → E))
      (L_Ψ : V ≃L[ℝ] sphereProdTangentSubspace p),
      IsOpen Ω_prod ∧
      (∀ w : V, Ψ w ∈ Ω_prod) ∧
      (∀ w : V, stereoAmb (Ψ w) = w) ∧
      ContDiffOn ℝ 1 stereoAmb Ω_prod ∧
      ContDiff ℝ 1 Ψ ∧
      (∀ (w : V) (i : Fin m), ‖Ψ w i‖ = 1) ∧
      (∀ x : Fin m → Metric.sphere (0 : E) 1,
        x ∈ Set.univ.pi (fun i ↦ (stereographic' d' (-p i)).source) →
        (fun i ↦ (x i : E)) ∈ Ω_prod ∧
          stereoAmb (fun i ↦ (x i : E)) = fun i ↦ stereographic' d' (-p i) (x i)) ∧
      (∀ v : V, (L_Ψ v : Fin m → E) = fderiv ℝ Ψ 0 v) ∧
      (fderiv ℝ stereoAmb (fun i ↦ (p i : E))).comp (fderiv ℝ Ψ 0) =
        ContinuousLinearMap.id ℝ V := by
  let W : Type _ := EuclideanSpace ℝ (Fin d')
  let V : Type _ := Fin m → W
  let p₀ : Fin m → E := fun i ↦ (p i : E)
  let chart : ∀ i : Fin m,
      OpenPartialHomeomorph (Metric.sphere (0 : E) 1) (EuclideanSpace ℝ (Fin d')) :=
    fun i ↦ stereographic' d' (-p i)
  let ψ : ∀ i : Fin m, EuclideanSpace ℝ (Fin d') → Metric.sphere (0 : E) 1 := fun i ↦ (chart i).symm
  let ι : ∀ i : Fin m, EuclideanSpace ℝ (Fin d') → E :=
    fun i ↦ ((↑) : Metric.sphere (0 : E) 1 → E) ∘ ψ i
  have hp_src : ∀ i : Fin m, p i ∈ (chart i).source := fun i ↦ by
    simp only [chart, stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact ne_neg_of_mem_unit_sphere ℝ (p i)
  have hchart_p : ∀ i : Fin m, chart i (p i) = 0 := fun i ↦ by
    simpa only [chart, neg_neg] using TauCeti.stereographic'_apply_neg (n := d') (-p i)
  have hψ0 : ∀ i : Fin m, ψ i 0 = p i := fun i ↦ by
    dsimp only [ψ]
    rw [← hchart_p i]
    exact (chart i).left_inv (hp_src i)
  have hι0 : ∀ i : Fin m, ι i 0 = p₀ i := fun i ↦ by
    simp only [ι, Function.comp_apply, hψ0 i, p₀]
  have hι_cd : ∀ i : Fin m, ContDiff ℝ 1 (ι i) := fun i ↦
    TauCeti.contDiff_coe_comp_stereographic'_symm (-p i) (k := 1)
  have hι_inj : ∀ i : Fin m, Function.Injective (fderiv ℝ (ι i) 0) := fun i ↦
    TauCeti.injective_fderiv_coe_comp_stereographic'_symm (-p i) 0
  have hι_orth : ∀ (i : Fin m) (w : EuclideanSpace ℝ (Fin d')),
      ⟪fderiv ℝ (ι i) 0 w, (p i : E)⟫_ℝ = 0 := by
    intro i w
    have hdiff_i : DifferentiableAt ℝ (ι i) 0 := (hι_cd i).differentiable one_ne_zero 0
    have hray : HasDerivAt (fun s : ℝ ↦ s • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    have hγ : HasDerivAt (fun s : ℝ ↦ ι i (s • w)) (fderiv ℝ (ι i) 0 w) 0 := by
      have hfd0 : HasFDerivAt (ι i) (fderiv ℝ (ι i) 0) ((0 : ℝ) • w) := by
        rw [zero_smul]; exact hdiff_i.hasFDerivAt
      exact hfd0.comp_hasDerivAt 0 hray
    have hconst : HasDerivAt (fun s : ℝ ↦ ⟪ι i (s • w), ι i (s • w)⟫_ℝ) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
      dsimp only
      rw [real_inner_self_eq_norm_sq]
      simp [ι, norm_eq_of_mem_sphere]
    have heq := hconst.unique (hγ.inner ℝ hγ)
    simp only [zero_smul, hι0 i, p₀, real_inner_comm (fderiv ℝ (ι i) 0 w) (p i : E)] at heq
    linarith
  let Ψ : V → (Fin m → E) := fun w i ↦ ι i (w i)
  have hΨ0 : Ψ 0 = p₀ := funext hι0
  have hΨ_cd : ContDiff ℝ 1 Ψ :=
    contDiff_pi.mpr fun i ↦ (hι_cd i).comp (contDiff_pi.mp contDiff_id i)
  let pr : ∀ i : Fin m, V →L[ℝ] W :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ W) i
  let L_prod : V →L[ℝ] (Fin m → E) :=
    ContinuousLinearMap.pi fun i ↦ (fderiv ℝ (ι i) 0).comp (pr i)
  have hΨ_fderiv : fderiv ℝ Ψ 0 = L_prod := by
    refine (hasFDerivAt_pi.mpr fun i ↦ ?_).fderiv
    have hpr_i : HasFDerivAt (fun w : V ↦ w i) (pr i) (0 : V) := (pr i).hasFDerivAt
    have hι_i : HasFDerivAt (ι i) (fderiv ℝ (ι i) 0) ((fun w : V ↦ w i) 0) :=
      ((hι_cd i).differentiable one_ne_zero 0).hasFDerivAt
    exact hι_i.comp (0 : V) hpr_i
  have hΨ_inj : Function.Injective (fderiv ℝ Ψ 0) := by
    intro v₁ v₂ h
    funext i
    apply hι_inj i
    have hi := congr_fun h i
    rw [hΨ_fderiv] at hi
    exact hi
  let Tp : Submodule ℝ (Fin m → E) := sphereProdTangentSubspace p
  have hrange_le : LinearMap.range (fderiv ℝ Ψ 0 : V →ₗ[ℝ] (Fin m → E)) ≤ Tp := by
    rintro _ ⟨v, rfl⟩ i
    simp only [ContinuousLinearMap.coe_coe, hΨ_fderiv, L_prod, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, pr]
    exact hι_orth i (v i)
  have hfin_Tp : Module.finrank ℝ Tp = Module.finrank ℝ V := by
    let e_tan : Tp ≃ₗ[ℝ] (∀ i : Fin m, (ℝ ∙ (p i : E))ᗮ) :=
      { toFun := fun v i ↦
          ⟨v.val i, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (v.property i)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun u ↦
          ⟨fun i ↦ (u i : E),
            fun i ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp (u i).property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [e_tan.finrank_eq, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [W, finrank_euclideanSpace_fin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have horth : Module.finrank ℝ (ℝ ∙ (p i : E))ᗮ = d' :=
      Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere (p i))
    omega
  have hrange_eq : LinearMap.range (fderiv ℝ Ψ 0 : V →ₗ[ℝ] (Fin m → E)) = Tp := by
    apply Submodule.eq_of_le_of_finrank_eq hrange_le
    rw [LinearMap.finrank_range_of_inj hΨ_inj, hfin_Tp]
  let L_lin : V ≃ₗ[ℝ] Tp :=
    (LinearEquiv.ofInjective (fderiv ℝ Ψ 0 : V →ₗ[ℝ] (Fin m → E)) hΨ_inj).trans
      (LinearEquiv.ofEq _ _ hrange_eq)
  let L_Ψ : V ≃L[ℝ] Tp := L_lin.toContinuousLinearEquiv
  let U_orth :
      ∀ i : Fin m, OrthonormalBasis (Fin d') ℝ (ℝ ∙ ((-p i : Metric.sphere (0 : E) 1) : E))ᗮ :=
    fun i ↦ OrthonormalBasis.fromOrthogonalSpanSingleton d' (ne_zero_of_mem_unit_sphere (-p i))
  let stereoAmb_i : ∀ i : Fin m, E → EuclideanSpace ℝ (Fin d') :=
    fun i x ↦ (U_orth i).repr (stereoToFun ((-p i : Metric.sphere (0 : E) 1) : E) x)
  let Ω_i : ∀ i : Fin m, Set E :=
    fun i ↦ {x : E | innerSL ℝ ((-p i : Metric.sphere (0 : E) 1) : E) x ≠ (1 : ℝ)}
  have hΩ_open : ∀ i : Fin m, IsOpen (Ω_i i) := fun i ↦
    isOpen_ne_fun (innerSL ℝ ((-p i : Metric.sphere (0 : E) 1) : E)).continuous continuous_const
  have hstereo_cd : ∀ i : Fin m, ContDiffOn ℝ 1 (stereoAmb_i i) (Ω_i i) := fun i ↦
    (U_orth i).repr.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (contDiffOn_stereoToFun (n := 1))
  have hstereo_sphere : ∀ (i : Fin m) (y : Metric.sphere (0 : E) 1),
      y ∈ (chart i).source → (y : E) ∈ Ω_i i ∧ stereoAmb_i i (y : E) = chart i y := by
    intro i y hy
    refine ⟨?_, rfl⟩
    intro h1
    rw [innerSL_apply_apply] at h1
    have heq := (inner_eq_one_iff_of_norm_eq_one
      (norm_eq_of_mem_sphere (-p i)) (norm_eq_of_mem_sphere y)).mp h1
    simp only [chart, stereographic'_source, mem_compl_iff, mem_singleton_iff] at hy
    exact hy (Subtype.ext heq.symm)
  let stereoAmb : (Fin m → E) → V := fun x i ↦ stereoAmb_i i (x i)
  let Ω_prod : Set (Fin m → E) := Set.univ.pi (fun i ↦ Ω_i i)
  have hΩprod_open : IsOpen Ω_prod := isOpen_set_pi finite_univ fun i _ ↦ hΩ_open i
  have hstereoAmb_cd : ContDiffOn ℝ 1 stereoAmb Ω_prod :=
    contDiffOn_pi.mpr fun i ↦
      (hstereo_cd i).comp (contDiff_pi.mp contDiff_id i).contDiffOn fun x hx ↦ hx i trivial
  have hΨ_mem_Ω : ∀ w : V, Ψ w ∈ Ω_prod := fun w i _ ↦
    (hstereo_sphere i (ψ i (w i))
      ((chart i).map_target (by simp only [chart, stereographic'_target, mem_univ]))).1
  have hstereo_Ψ : ∀ w : V, stereoAmb (Ψ w) = w := fun w ↦ by
    funext i
    dsimp only [stereoAmb, Ψ, ι, Function.comp_apply]
    rw [(hstereo_sphere i (ψ i (w i))
      ((chart i).map_target (by simp only [chart, stereographic'_target, mem_univ]))).2]
    exact (chart i).right_inv (by simp only [chart, stereographic'_target, mem_univ])
  have hp₀_mem_Ω : p₀ ∈ Ω_prod := by
    rw [← hΨ0]
    exact hΨ_mem_Ω 0
  have hleft_inv_deriv :
      (fderiv ℝ stereoAmb p₀).comp (fderiv ℝ Ψ 0) = ContinuousLinearMap.id ℝ V := by
    have hd_stereo : DifferentiableAt ℝ stereoAmb (Ψ 0) := by
      rw [hΨ0]
      exact (hstereoAmb_cd.differentiableOn one_ne_zero).differentiableAt
        (hΩprod_open.mem_nhds hp₀_mem_Ω)
    have hd_Ψ : DifferentiableAt ℝ Ψ 0 := hΨ_cd.differentiable one_ne_zero 0
    have hcomp : fderiv ℝ (stereoAmb ∘ Ψ) 0 =
        (fderiv ℝ stereoAmb (Ψ 0)).comp (fderiv ℝ Ψ 0) :=
      fderiv_comp 0 hd_stereo hd_Ψ
    rw [show stereoAmb ∘ Ψ = id from funext hstereo_Ψ, fderiv_id, hΨ0] at hcomp
    exact hcomp.symm
  refine ⟨stereoAmb, Ω_prod, L_Ψ, hΩprod_open, hΨ_mem_Ω, hstereo_Ψ, hstereoAmb_cd, hΨ_cd,
    fun w i ↦ norm_eq_of_mem_sphere (ψ i (w i)), fun x hx ↦ ⟨fun i _ ↦ ?_, ?_⟩, fun _ ↦ rfl,
    hleft_inv_deriv⟩
  · exact (hstereo_sphere i (x i) (hx i trivial)).1
  · funext i
    exact (hstereo_sphere i (x i) (hx i trivial)).2

private lemma stereographic_conj_local_trap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (d' : ℕ) [Fact (Module.finrank ℝ E = d' + 1)]
    {m : ℕ} {φ : Flow ℝ (Fin m → E)} {f : (Fin m → E) → (Fin m → E)}
    (hφ : IsFlowOf φ f) (hf : ContDiff ℝ 1 f)
    {p : Fin m → Metric.sphere (0 : E) 1}
    (hfp : f (fun i : Fin m ↦ (p i : E)) = 0)
    (hTp : ∀ v ∈ sphereProdTangentSubspace p,
      fderiv ℝ f (fun i : Fin m ↦ (p i : E)) v ∈ sphereProdTangentSubspace p)
    (hpos : ∃ z : ℂ,
      Polynomial.aeval z
        ((fderiv ℝ f (fun i : Fin m ↦ (p i : E))).toLinearMap.restrict hTp).charpoly = 0 ∧
        0 < z.re) :
    ∃ (Z_V : Set (Fin m → EuclideanSpace ℝ (Fin d'))) (r : ℝ),
      0 < r ∧
      (volume : Measure (Fin m → EuclideanSpace ℝ (Fin d'))) Z_V = 0 ∧
      ∀ (u : ℕ → (Fin m → Metric.sphere (0 : E) 1)),
        (∀ n, u n ∈ Set.univ.pi (fun i ↦ (stereographic' d' (-p i)).source)) →
        (∀ n, (fun i ↦ stereographic' d' (-p i) (u n i)) ∈ closedBall 0 r) →
        (∀ n, φ 1 (fun i ↦ (u n i : E)) = fun i ↦ (u (n + 1) i : E)) →
        (fun i ↦ stereographic' d' (-p i) (u 0 i)) ∈ Z_V := by
  have hCE : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let W : Type _ := EuclideanSpace ℝ (Fin d')
  let V : Type _ := Fin m → W
  let p₀ : Fin m → E := fun i ↦ (p i : E)
  let chart : ∀ i : Fin m,
      OpenPartialHomeomorph (Metric.sphere (0 : E) 1) (EuclideanSpace ℝ (Fin d')) :=
    fun i ↦ stereographic' d' (-p i)
  let Ψ : V → (Fin m → E) := fun w i ↦ ((chart i).symm (w i) : E)
  obtain ⟨stereoAmb, Ω_prod, L_Ψ, hΩprod_open, hΨ_mem_Ω, hstereo_Ψ, hstereoAmb_cd, hΨ_cd,
    hΨ_norm, hstereo_sphere_prod, hL_Ψ, hleft_inv_deriv⟩ :=
    stereographic_amb_extension d' m p
  have hp_src : ∀ i : Fin m, p i ∈ (chart i).source := fun i ↦ by
    simp only [chart, stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact ne_neg_of_mem_unit_sphere ℝ (p i)
  have hchart_p : ∀ i : Fin m, chart i (p i) = 0 := fun i ↦ by
    simpa only [chart, neg_neg] using TauCeti.stereographic'_apply_neg (n := d') (-p i)
  have hΨ0 : Ψ 0 = p₀ := by
    funext i
    dsimp only [Ψ, p₀]
    change ((chart i).symm 0 : E) = (p i : E)
    rw [← hchart_p i, (chart i).left_inv (hp_src i)]
  have hp₀_mem_Ω : p₀ ∈ Ω_prod := by
    rw [← hΨ0]
    exact hΨ_mem_Ω 0
  let G : V → V := fun w ↦ stereoAmb (φ 1 (Ψ w))
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    have hp₀_eq : (fun i : Fin m ↦ (p i : E)) = Ψ 0 := hΨ0.symm
    rw [hΨ0, flow_eq_of_zero hφ hf hfp 1, hp₀_eq, hstereo_Ψ 0]
  obtain ⟨hφ1_cd_p₀, hφ1_fd_p₀⟩ := time_one_contDiffAt_hasFDerivAt_exp_at hφ hf hfp
  let Tp : Submodule ℝ (Fin m → E) := sphereProdTangentSubspace p
  let A_res : Tp →L[ℝ] Tp := (fderiv ℝ f p₀).restrict hTp
  let B_V : V →L[ℝ] V :=
    (L_Ψ.symm : Tp →L[ℝ] V).comp (A_res.comp (L_Ψ : V →L[ℝ] Tp))
  have hG_cd : ContDiffAt ℝ 1 G 0 := by
    have h1 : ContDiffAt ℝ 1 (fun w : V ↦ φ 1 (Ψ w)) 0 := by
      have hφ1_cd_Ψ0 : ContDiffAt ℝ 1 (fun x ↦ φ 1 x) (Ψ 0) := by
        rw [hΨ0]; exact hφ1_cd_p₀
      exact hφ1_cd_Ψ0.comp 0 hΨ_cd.contDiffAt
    have h2 : ContDiffAt ℝ 1 stereoAmb (φ 1 (Ψ 0)) := by
      rw [hΨ0, flow_eq_of_zero hφ hf hfp 1]
      exact hstereoAmb_cd.contDiffAt (hΩprod_open.mem_nhds hp₀_mem_Ω)
    exact h2.comp 0 h1
  have hG_fd : HasFDerivAt G (NormedSpace.exp ((1 : ℝ) • B_V)) 0 := by
    have hd_Ψ : DifferentiableAt ℝ Ψ 0 := hΨ_cd.differentiable one_ne_zero 0
    have hd_φ1 : DifferentiableAt ℝ (φ 1) (Ψ 0) := by
      rw [hΨ0]; exact hφ1_fd_p₀.differentiableAt
    have hd_stereo : DifferentiableAt ℝ stereoAmb (φ 1 (Ψ 0)) := by
      rw [hΨ0, flow_eq_of_zero hφ hf hfp 1]
      exact (hstereoAmb_cd.differentiableOn one_ne_zero).differentiableAt
        (hΩprod_open.mem_nhds hp₀_mem_Ω)
    have hcomp1 : HasFDerivAt (fun w : V ↦ φ 1 (Ψ w))
        ((fderiv ℝ (φ 1) p₀).comp (fderiv ℝ Ψ 0)) 0 := by
      have h := hd_φ1.hasFDerivAt.comp 0 hd_Ψ.hasFDerivAt
      rwa [hΨ0] at h
    have hcomp2 : HasFDerivAt G
        ((fderiv ℝ stereoAmb p₀).comp ((fderiv ℝ (φ 1) p₀).comp (fderiv ℝ Ψ 0))) 0 := by
      have h := hd_stereo.hasFDerivAt.comp 0 hcomp1
      rwa [hΨ0, flow_eq_of_zero hφ hf hfp 1] at h
    have hlin : (fderiv ℝ stereoAmb p₀).comp ((fderiv ℝ (φ 1) p₀).comp (fderiv ℝ Ψ 0)) =
        NormedSpace.exp ((1 : ℝ) • B_V) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h1 : (L_Ψ v : Fin m → E) = fderiv ℝ Ψ 0 v := hL_Ψ v
      have h2 : fderiv ℝ (φ 1) p₀ (fderiv ℝ Ψ 0 v) =
          (NormedSpace.exp ((1 : ℝ) • A_res) (L_Ψ v) : Fin m → E) := by
        rw [hφ1_fd_p₀.fderiv, ← h1]
        exact (@exp_restrict_eq_exp (Fin m → E) _ _ (@Pi.complete _ _ _ fun _ ↦ hCE)
          Tp _ (fderiv ℝ f p₀) hTp 1 (L_Ψ v)).symm
      have h3 : (NormedSpace.exp ((1 : ℝ) • A_res) (L_Ψ v) : Fin m → E) =
          fderiv ℝ Ψ 0 (L_Ψ.symm (NormedSpace.exp ((1 : ℝ) • A_res) (L_Ψ v))) := by
        have hcoe : (L_Ψ (L_Ψ.symm (NormedSpace.exp ((1 : ℝ) • A_res) (L_Ψ v))) : Fin m → E) =
            fderiv ℝ Ψ 0 (L_Ψ.symm (NormedSpace.exp ((1 : ℝ) • A_res) (L_Ψ v))) := hL_Ψ _
        rw [← hcoe, L_Ψ.apply_symm_apply]
      simp only [ContinuousLinearMap.comp_apply, h2, h3]
      have hleft := DFunLike.congr_fun hleft_inv_deriv
        (L_Ψ.symm (NormedSpace.exp ((1 : ℝ) • A_res) (L_Ψ v)))
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hleft
      rw [hleft]
      exact (exp_conj_cle L_Ψ A_res v).symm
    rwa [hlin] at hcomp2
  have hG_strict : HasStrictFDerivAt G (NormedSpace.exp ((1 : ℝ) • B_V)) 0 :=
    hG_cd.hasStrictFDerivAt hG_fd one_ne_zero
  have hBV_pos : ∃ z : ℂ, Polynomial.aeval z (B_V : V →ₗ[ℝ] V).charpoly = 0 ∧ 0 < z.re := by
    obtain ⟨z, hz, hz_re⟩ := hpos
    refine ⟨z, ?_, hz_re⟩
    have hconj_lin : (B_V : V →ₗ[ℝ] V) =
        L_Ψ.symm.toLinearEquiv.conj ((fderiv ℝ f p₀).toLinearMap.restrict hTp) := by
      refine LinearMap.ext fun _ ↦ rfl
    rw [hconj_lin, LinearEquiv.charpoly_conj]
    exact hz
  obtain ⟨Es, Eu, instNACGs, instNSs, _, hFDs, instNACGu, instNSu, _, hFDu, hEu_nontriv,
    r, Φ, τ, hr_pos, _, ⟨Kτ, hτ_lip⟩, horbit_G⟩ :=
    exists_localCenterStableGraph_of_hasStrictFDerivAt_exp hG0 hG_strict hBV_pos
  let Z_V : Set V := {w : V | Φ.symm w ∈ stableLipGraph τ}
  have hZV_null : (volume : Measure V) Z_V = 0 := by
    let +nondep : Measure.IsAddHaarMeasure (volume : Measure V) := volume_pi_isAddHaarMeasure m
    have h0 := @volume_preimage_stableLipGraph_eq_zero V Es Eu _ _ _ _ _ _
      instNACGs instNSs hFDs instNACGu instNSu hFDu hEu_nontriv
      Φ (0 : V) τ hτ_lip.continuous
    simpa only [Z_V, sub_zero] using h0
  refine ⟨Z_V, r, hr_pos, hZV_null, fun u hu_src hu_ball hu_step ↦ ?_⟩
  let w_seq : ℕ → V := fun n i ↦ chart i (u n i)
  have hw_step : ∀ n : ℕ, G (w_seq n) = w_seq (n + 1) := fun n ↦ by
    have hΨ_wn : Ψ (w_seq n) = fun i ↦ (u n i : E) := by
      funext i
      dsimp only [Ψ, w_seq]
      rw [(chart i).left_inv (hu_src n i trivial)]
    dsimp only [G]
    rw [hΨ_wn, hu_step n]
    exact (hstereo_sphere_prod (u (n + 1)) (hu_src (n + 1))).2
  have h0 : Φ.symm (w_seq 0) ∈ stableLipGraph τ := by
    simpa only [sub_zero] using horbit_G w_seq hu_ball hw_step 0
  exact h0

private lemma unitConeSet_preimage_image_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (d' : ℕ) (hd_eq : Module.finrank ℝ E = d' + 1) [Fact (Module.finrank ℝ E = d' + 1)]
    {m : ℕ} {φ : Flow ℝ (Fin m → E)}
    (hφ_diff : ∀ t : ℝ, Differentiable ℝ (φ t))
    (hsphere : ∀ (t : ℝ) (x : Fin m → E), (∀ i : Fin m, ‖x i‖ = 1) →
      ∀ i : Fin m, ‖φ t x i‖ = 1)
    (p : Fin m → Metric.sphere (0 : E) 1)
    (Z_V : Set (Fin m → EuclideanSpace ℝ (Fin d')))
    (hZV_null : (volume : Measure (Fin m → EuclideanSpace ℝ (Fin d'))) Z_V = 0)
    (k : ℕ) :
    let W := EuclideanSpace ℝ (Fin d')
    let V := Fin m → W
    let S_prod := Fin m → Metric.sphere (0 : E) 1
    let ψ_prod : V → S_prod := fun w i ↦ (stereographic' d' (-p i)).symm (w i)
    let φ_S : ℝ → S_prod → S_prod := fun t x i ↦
      ⟨φ t (fun j ↦ (x j : E)) i, mem_sphere_zero_iff_norm.mpr (hsphere t (fun j ↦ (x j : E))
        (fun j ↦ norm_eq_of_mem_sphere (x j)) i)⟩
    (volume : Measure (Fin m → E)) (unitConeSet m ((φ_S (k : ℝ)) ⁻¹' (ψ_prod '' Z_V))) = 0 := by
  let W : Type _ := EuclideanSpace ℝ (Fin d')
  let V : Type _ := Fin m → W
  let S_prod : Type _ := Fin m → Metric.sphere (0 : E) 1
  let ι : ∀ i : Fin m, EuclideanSpace ℝ (Fin d') → E :=
    fun i w ↦ ((stereographic' d' (-p i)).symm w : E)
  have hι_cd : ∀ i : Fin m, ContDiff ℝ 1 (ι i) := fun i ↦
    TauCeti.contDiff_coe_comp_stereographic'_symm (-p i) (k := 1)
  let coneMap : V × (Fin m → ℝ) → (Fin m → E) := fun ⟨w, t⟩ i ↦ t i • ι i (w i)
  have hconeMap_diff : Differentiable ℝ coneMap := by
    refine differentiable_pi.mpr fun i ↦ ?_
    have ht_i : Differentiable ℝ (fun q : V × (Fin m → ℝ) ↦ q.2 i) :=
      (differentiable_pi.mp differentiable_snd) i
    have hw_i : Differentiable ℝ (fun q : V × (Fin m → ℝ) ↦ ι i (q.1 i)) :=
      ((hι_cd i).differentiable one_ne_zero).comp ((differentiable_pi.mp differentiable_fst) i)
    exact ht_i.smul hw_i
  let Ioo_pi : Set (Fin m → ℝ) := Set.univ.pi (fun _ : Fin m ↦ Set.Ioo (0 : ℝ) 1)
  have hprod_ZV_null : (volume : Measure (V × (Fin m → ℝ))) (Z_V ×ˢ Ioo_pi) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hZV_null, zero_mul]
  have hfin_cone : Module.finrank ℝ (V × (Fin m → ℝ)) ≤ Module.finrank ℝ (Fin m → E) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi,
      Module.finrank_pi_fintype]
    simp only [W, finrank_euclideanSpace_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, hd_eq, Nat.mul_add, mul_one, le_refl]
  let +nondep : Measure.IsAddHaarMeasure (volume : Measure (V × (Fin m → ℝ))) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let +nondep : Measure.IsAddHaarMeasure (volume : Measure (Fin m → E)) :=
    volume_pi_isAddHaarMeasure m
  have hcone_img_null :
      (volume : Measure (Fin m → E)) (coneMap '' (Z_V ×ˢ Ioo_pi)) = 0 :=
    DifferentiableOn.addHaar_image_eq_zero volume volume hfin_cone
      hconeMap_diff.differentiableOn hprod_ZV_null
  let U_nz : Set (Fin m → E) := Set.univ.pi (fun _ : Fin m ↦ ({0}ᶜ : Set E))
  let Φ_rad_inv : (Fin m → E) → (Fin m → E) :=
    fun y i ↦ ‖y i‖ • (φ (-(k : ℝ)) (fun j ↦ ‖y j‖⁻¹ • y j) i)
  have hΦ_diff : DifferentiableOn ℝ Φ_rad_inv U_nz := by
    intro y hy
    refine DifferentiableAt.differentiableWithinAt ?_
    refine differentiableAt_pi.mpr fun i ↦ ?_
    have hy_ne : ∀ j : Fin m, y j ≠ 0 := fun j ↦ hy j trivial
    have hnorm_j : ∀ j : Fin m, DifferentiableAt ℝ (fun z : Fin m → E ↦ ‖z j‖) y := fun j ↦
      ((contDiffAt_norm ℝ (hy_ne j)).differentiableAt one_ne_zero).comp y
        ((differentiableAt_pi.mp differentiableAt_id) j)
    have hunit_vec : DifferentiableAt ℝ (fun z : Fin m → E ↦ fun j : Fin m ↦ ‖z j‖⁻¹ • z j) y := by
      refine differentiableAt_pi.mpr fun j ↦ ?_
      exact ((hnorm_j j).inv (norm_ne_zero_iff.mpr (hy_ne j))).smul
        ((differentiableAt_pi.mp differentiableAt_id) j)
    have hflow_comp : DifferentiableAt ℝ
        (fun z : Fin m → E ↦ φ (-(k : ℝ)) (fun j : Fin m ↦ ‖z j‖⁻¹ • z j) i) y :=
      ((differentiableAt_pi.mp (hφ_diff (-(k : ℝ)) _)) i).comp y hunit_vec
    exact (hnorm_j i).smul hflow_comp
  let ψ_prod : V → S_prod := fun w i ↦ (stereographic' d' (-p i)).symm (w i)
  let φ_S : ℝ → S_prod → S_prod := fun t x i ↦
    ⟨φ t (fun j ↦ (x j : E)) i, mem_sphere_zero_iff_norm.mpr (hsphere t (fun j ↦ (x j : E))
      (fun j ↦ norm_eq_of_mem_sphere (x j)) i)⟩
  have hsub_cone : unitConeSet m ((φ_S (k : ℝ)) ⁻¹' (ψ_prod '' Z_V)) ⊆
      Φ_rad_inv '' (U_nz ∩ (coneMap '' (Z_V ×ˢ Ioo_pi))) := by
    rintro x ⟨hx_ne, hx_lt, hxM⟩
    obtain ⟨w₀, hw₀_ZV, hw₀_eq⟩ := hxM
    let r_vec : Fin m → ℝ := fun i ↦ ‖x i‖
    have hr_mem : r_vec ∈ Ioo_pi := fun i _ ↦ ⟨norm_pos_iff.mpr (hx_ne i), hx_lt i⟩
    let y : Fin m → E := coneMap (w₀, r_vec)
    have hy_cone : y ∈ coneMap '' (Z_V ×ˢ Ioo_pi) := ⟨(w₀, r_vec), ⟨hw₀_ZV, hr_mem⟩, rfl⟩
    have hy_norm : ∀ i : Fin m, ‖y i‖ = ‖x i‖ := fun i ↦ by
      dsimp only [y, coneMap, r_vec]
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _),
        show ‖ι i (w₀ i)‖ = 1 from norm_eq_of_mem_sphere ((stereographic' d' (-p i)).symm (w₀ i)),
        mul_one]
    have hy_nz : y ∈ U_nz := fun i _ ↦ by
      rw [mem_compl_iff, mem_singleton_iff, ← norm_eq_zero, hy_norm i, norm_eq_zero]
      exact hx_ne i
    have hφ_ux : φ (k : ℝ) (fun j : Fin m ↦ ‖x j‖⁻¹ • x j) = fun j : Fin m ↦ ι j (w₀ j) := by
      funext j
      have hux_eq : (fun j : Fin m ↦ ((homeomorphUnitSphereProd E ⟨x j, hx_ne j⟩).1 : E)) =
          fun j : Fin m ↦ ‖x j‖⁻¹ • x j :=
        funext fun j ↦ homeomorphUnitSphereProd_apply_fst_coe E ⟨x j, hx_ne j⟩
      have hj := congr_arg (fun s : S_prod ↦ (s j : E)) hw₀_eq
      dsimp only [φ_S, ψ_prod] at hj
      rw [hux_eq] at hj
      exact hj.symm
    have hy_unit : (fun j : Fin m ↦ ‖y j‖⁻¹ • y j) = φ (k : ℝ) (fun j : Fin m ↦ ‖x j‖⁻¹ • x j) := by
      rw [hφ_ux]
      funext j
      dsimp only [y, coneMap]
      rw [hy_norm j]
      dsimp only [r_vec]
      rw [smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hx_ne j)), one_smul]
    refine ⟨y, ⟨hy_nz, hy_cone⟩, ?_⟩
    funext i
    dsimp only [Φ_rad_inv]
    rw [hy_norm i, hy_unit, ← φ.map_add, neg_add_cancel, Flow.map_zero_apply, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hx_ne i)), one_smul]
  have himg_sub :
      (volume : Measure (Fin m → E)) (Φ_rad_inv '' (U_nz ∩ (coneMap '' (Z_V ×ˢ Ioo_pi)))) = 0 :=
    DifferentiableOn.addHaar_image_eq_zero volume volume le_rfl (hΦ_diff.mono inter_subset_left)
      (measure_mono_null inter_subset_right hcone_img_null)
  exact measure_mono_null hsub_cone himg_sub

/-- **Product-of-spheres flow basin nullity
(`pi_uniformSphereMeasure_tendsto_eq_zero_of_isFlowOf`)**:
let `E` be a finite-dimensional real inner product space with `2 ≤ Module.finrank ℝ E`, `m : ℕ`,
`f : (Fin m → E) → (Fin m → E)` satisfy `ContDiff ℝ 1 f`, `φ : Flow ℝ (Fin m → E)` be a `C¹` flow
of `f` preserving the product unit sphere `{x : Fin m → E | ∀ i, ‖x i‖ = 1}`,
`p : Fin m → Metric.sphere (0 : E) 1` satisfy `f (fun i ↦ (p i : E)) = 0`, and
`hTp : ∀ v ∈ sphereProdTangentSubspace p,
  fderiv ℝ f (fun i ↦ (p i : E)) v ∈ sphereProdTangentSubspace p`.
If `(fderiv ℝ f (fun i ↦ (p i : E))).toLinearMap.restrict hTp` has a complex characteristic
polynomial root `z` with `0 < z.re`, then the convergent basin of `p` on the product unit sphere
has `Measure.pi (fun _ : Fin m ↦ uniformSphereMeasure E)` measure zero. -/
theorem pi_uniformSphereMeasure_tendsto_eq_zero_of_isFlowOf
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E)
    {m : ℕ} {φ : Flow ℝ (Fin m → E)} {f : (Fin m → E) → (Fin m → E)}
    (hφ : IsFlowOf φ f) (hφ_diff : ∀ t : ℝ, Differentiable ℝ (φ t))
    (hf : ContDiff ℝ 1 f)
    (hsphere : ∀ (t : ℝ) (x : Fin m → E), (∀ i : Fin m, ‖x i‖ = 1) →
      ∀ i : Fin m, ‖φ t x i‖ = 1)
    {p : Fin m → Metric.sphere (0 : E) 1}
    (hfp : f (fun i : Fin m ↦ (p i : E)) = 0)
    (hTp : ∀ v ∈ sphereProdTangentSubspace p,
      fderiv ℝ f (fun i : Fin m ↦ (p i : E)) v ∈ sphereProdTangentSubspace p)
    (hpos : ∃ z : ℂ,
      Polynomial.aeval z
        ((fderiv ℝ f (fun i : Fin m ↦ (p i : E))).toLinearMap.restrict hTp).charpoly = 0 ∧
        0 < z.re) :
    Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.uniformSphereMeasure E)
      {x : Fin m → Metric.sphere (0 : E) 1 |
        Filter.Tendsto (fun t : ℝ ↦ φ t (fun i : Fin m ↦ (x i : E))) Filter.atTop
          (𝓝 (fun i : Fin m ↦ (p i : E)))} = 0 := by
  let d' : ℕ := Module.finrank ℝ E - 1
  have hd_eq : Module.finrank ℝ E = d' + 1 := by omega
  let +nondep hFact : Fact (Module.finrank ℝ E = d' + 1) := ⟨hd_eq⟩
  obtain ⟨Z_V, r, hr_pos, hZV_null, htrap⟩ :=
    stereographic_conj_local_trap d' hφ hf hfp hTp hpos
  let W : Type _ := EuclideanSpace ℝ (Fin d')
  let V : Type _ := Fin m → W
  let S_prod : Type _ := Fin m → Metric.sphere (0 : E) 1
  let ι_prod : S_prod → (Fin m → E) := fun x i ↦ (x i : E)
  let chart_prod : S_prod → V := fun x i ↦ stereographic' d' (-p i) (x i)
  let ψ_prod : V → S_prod := fun w i ↦ (stereographic' d' (-p i)).symm (w i)
  let U_chart : Set S_prod := Set.univ.pi (fun i ↦ (stereographic' d' (-p i)).source)
  have hUchart_open : IsOpen U_chart :=
    isOpen_set_pi finite_univ fun i _ ↦ (stereographic' d' (-p i)).open_source
  have hchart_cont : ContinuousOn chart_prod U_chart :=
    continuousOn_pi.mpr fun i ↦
      (stereographic' d' (-p i)).continuousOn.comp (continuous_apply i).continuousOn
        fun x hx ↦ hx i trivial
  have hp_src : ∀ i : Fin m, p i ∈ (stereographic' d' (-p i)).source := fun i ↦ by
    simp only [stereographic'_source, mem_compl_iff, mem_singleton_iff]
    exact ne_neg_of_mem_unit_sphere ℝ (p i)
  have hchart_p0 : chart_prod p = 0 := by
    funext i
    change stereographic' d' (-p i) (p i) = 0
    simpa only [neg_neg] using TauCeti.stereographic'_apply_neg (n := d') (-p i)
  let N_p : Set S_prod := U_chart ∩ {x : S_prod | chart_prod x ∈ closedBall (0 : V) r}
  have hNp_nhds : N_p ∈ 𝓝 p := by
    have hpU : p ∈ U_chart := fun i _ ↦ hp_src i
    have hcont_at : ContinuousAt chart_prod p :=
      hchart_cont.continuousAt (hUchart_open.mem_nhds hpU)
    have hball_nhds : {x : S_prod | chart_prod x ∈ closedBall (0 : V) r} ∈ 𝓝 p :=
      hcont_at (by rw [hchart_p0]; exact closedBall_mem_nhds (0 : V) hr_pos)
    exact Filter.inter_mem (hUchart_open.mem_nhds hpU) hball_nhds
  let φ_S : ℝ → S_prod → S_prod := fun t x i ↦
    ⟨φ t (ι_prod x) i, mem_sphere_zero_iff_norm.mpr (hsphere t (ι_prod x)
      (fun j ↦ norm_eq_of_mem_sphere (x j)) i)⟩
  have hBS_sub :
      {x : S_prod | Filter.Tendsto (fun t : ℝ ↦ φ t (ι_prod x)) Filter.atTop (𝓝 (ι_prod p))} ⊆
        ⋃ k : ℕ, (φ_S (k : ℝ)) ⁻¹' (ψ_prod '' Z_V) := by
    intro x hx
    simp only [mem_ofPred_eq] at hx
    have hx_S : Filter.Tendsto (fun t : ℝ ↦ φ_S t x) Filter.atTop (𝓝 p) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_subtype_rng.mpr (tendsto_pi_nhds.mp hx i)
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hx_S.eventually hNp_nhds)
    let k : ℕ := Nat.ceil (max T 0)
    have hkT : T ≤ (k : ℝ) := (le_max_left T 0).trans (Nat.le_ceil _)
    let y : ℕ → S_prod := fun n ↦ φ_S ((k : ℝ) + (n : ℝ)) x
    have hy_Np : ∀ n : ℕ, y n ∈ N_p := fun n ↦ by
      apply hT
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hy_step : ∀ n : ℕ, φ 1 (ι_prod (y n)) = ι_prod (y (n + 1)) := fun n ↦ by
      funext i
      dsimp only [y, φ_S, ι_prod]
      rw [← φ.map_add,
        show (1 : ℝ) + ((k : ℝ) + (n : ℝ)) = (k : ℝ) + ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    have hy0_ZV : chart_prod (y 0) ∈ Z_V :=
      htrap y (fun n ↦ (hy_Np n).1) (fun n ↦ (hy_Np n).2) hy_step
    refine mem_iUnion.mpr ⟨k, chart_prod (y 0), hy0_ZV, ?_⟩
    have hy0_eq : y 0 = φ_S (k : ℝ) x := by
      dsimp only [y]; rw [Nat.cast_zero, add_zero]
    rw [← hy0_eq]
    funext i
    exact (stereographic' d' (-p i)).left_inv ((hy_Np 0).1 i trivial)
  refine measure_mono_null hBS_sub (measure_iUnion_null fun k ↦ ?_)
  apply pi_uniformSphereMeasure_eq_zero_of_unitConeSet_eq_zero hd m
  exact unitConeSet_preimage_image_eq_zero d' hd_eq hφ_diff hsphere p Z_V hZV_null k

/-- Specialization of `Dynamics.pi_uniformSphereMeasure_tendsto_eq_zero_of_isFlowOf` to
`TauCeti.flowOfLipschitz f hLip`. -/
theorem pi_uniformSphereMeasure_tendsto_eq_zero_of_flowOfLipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (hd : 2 ≤ Module.finrank ℝ E)
    {m : ℕ} {f : (Fin m → E) → (Fin m → E)} {K : ℝ≥0}
    (hf : ContDiff ℝ 1 f) (hLip : LipschitzWith K f)
    (hsphere : ∀ (t : ℝ) (x : Fin m → E), (∀ i : Fin m, ‖x i‖ = 1) →
      ∀ i : Fin m, ‖TauCeti.flowOfLipschitz f hLip t x i‖ = 1)
    {p : Fin m → Metric.sphere (0 : E) 1}
    (hfp : f (fun i : Fin m ↦ (p i : E)) = 0)
    (hTp : ∀ v ∈ sphereProdTangentSubspace p,
      fderiv ℝ f (fun i : Fin m ↦ (p i : E)) v ∈ sphereProdTangentSubspace p)
    (hpos : ∃ z : ℂ,
      Polynomial.aeval z
        ((fderiv ℝ f (fun i : Fin m ↦ (p i : E))).toLinearMap.restrict hTp).charpoly = 0 ∧
        0 < z.re) :
    Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.uniformSphereMeasure E)
      {x : Fin m → Metric.sphere (0 : E) 1 |
        Filter.Tendsto (fun t : ℝ ↦ TauCeti.flowOfLipschitz f hLip t (fun i : Fin m ↦ (x i : E)))
          Filter.atTop (𝓝 (fun i : Fin m ↦ (p i : E)))} = 0 :=
  pi_uniformSphereMeasure_tendsto_eq_zero_of_isFlowOf hd
    (fun x t ↦ TauCeti.hasDerivAt_flowOfLipschitz hLip x t)
    (TauCeti.differentiable_flowOfLipschitz_apply hLip hf) hf hsphere hfp hTp hpos

end ProductSphereFlowBasin

end BasinNullity

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma aeval_one_charpoly_of_eigenvector_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] V) {v : V} (hv_ne : v ≠ 0) (hv : T v = v) :
    Polynomial.aeval (1 : ℂ) T.charpoly = 0 := by
  have heig : Module.End.HasEigenvalue T (1 : ℝ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    simpa only [one_smul] using hv
  have hroot : Polynomial.eval (1 : ℝ) T.charpoly = 0 := by
    rw [← Polynomial.IsRoot.def, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact heig
  rw [← map_one (algebraMap ℝ ℂ), Polynomial.aeval_algebraMap_apply]
  simp [Polynomial.aeval_def, hroot]

private lemma hasDerivAt_sub_const_smul' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v w : F) : HasDerivAt (fun s : ℝ ↦ s • v - s ^ 2 • w) v 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 • w) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const w
  convert h1.sub h2 using 1
  exact (sub_zero v).symm

/-- **Positive Euclidean center-unstable flow witness**: on `ℝ × ℝ`, the linear vector field
`f (x, y) = (0, y)` has charpoly root `z = 1` (`0 < z.re`) at `(0, 0)` and its flow
`φ t (x, y) = (x, Real.exp t * y)` has `volume`-null convergent basin at `(0, 0)`. -/
theorem exists_nontrivial_centerUnstable_flow_volume_zero :
    ∃ (φ : Flow ℝ (ℝ × ℝ)) (f : (ℝ × ℝ) → (ℝ × ℝ)),
      IsFlowOf φ f ∧ (∀ t : ℝ, Differentiable ℝ (φ t)) ∧
      ContDiff ℝ 1 f ∧ f (0, 0) = (0, 0) ∧
      (∃ z : ℂ,
        Polynomial.aeval z
          ((fderiv ℝ f (0, 0) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 ∧
          0 < z.re) ∧
      (volume : Measure (ℝ × ℝ))
        {p : ℝ × ℝ | Filter.Tendsto (fun t : ℝ ↦ φ t p) Filter.atTop (𝓝 (0, 0))} = 0 := by
  let +nondep : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (0 : ℝ →L[ℝ] ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  let φ : Flow ℝ (ℝ × ℝ) :=
    { toFun := fun t p ↦ (p.1, Real.exp t * p.2)
      cont' := (continuous_fst.comp continuous_snd).prodMk
        ((Real.continuous_exp.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
      map_add' := fun t s p ↦ by ext <;> simp [Real.exp_add, mul_assoc]
      map_zero' := fun p ↦ by ext <;> simp }
  have hφ : IsFlowOf φ L := fun p t ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ p.1) (0 : ℝ) t := hasDerivAt_const t p.1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp s * p.2) (Real.exp t * p.2) t := by
      simpa using (Real.hasDerivAt_exp t).mul_const p.2
    simpa [φ, L] using h1.prodMk h2
  have hφ_diff : ∀ t : ℝ, Differentiable ℝ (φ t) := fun t ↦
    differentiable_fst.prodMk (differentiable_snd.const_mul (Real.exp t))
  have hfd : fderiv ℝ (⇑L) (0, 0) = L := L.hasFDerivAt.fderiv
  have hpos : ∃ z : ℂ,
      Polynomial.aeval z
        ((fderiv ℝ (⇑L) (0, 0) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 ∧
        0 < z.re := by
    refine ⟨(1 : ℂ), ?_, by simp⟩
    rw [hfd]
    exact aeval_one_charpoly_of_eigenvector_one (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      (v := (0, 1)) (by simp) (by simp [L])
  refine ⟨φ, ⇑L, hφ, hφ_diff, L.contDiff, by simp [L], hpos,
    volume_tendsto_eq_zero_of_isFlowOf hφ hφ_diff L.contDiff (by simp [L]) hpos⟩

/-- **Positive product-of-spheres flow witness**: on
`Fin 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, there exists a `C¹` globally Lipschitz
sphere-preserving vector field with an equilibrium `p` having unstable tangent eigenvalue `1 > 0`
whose convergent basin has product uniform spherical measure zero. -/
theorem exists_nontrivial_productSphere_flow_measure_zero :
    ∃ (K : ℝ≥0) (f : (Fin 1 → EuclideanSpace ℝ (Fin 2)) → (Fin 1 → EuclideanSpace ℝ (Fin 2))),
      ContDiff ℝ 1 f ∧ ∃ (hLip : LipschitzWith K f)
      (p : Fin 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      f (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))) = 0 ∧
      ∃ (hTp : ∀ v ∈ sphereProdTangentSubspace p,
        fderiv ℝ f (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))) v ∈ sphereProdTangentSubspace p),
      (∀ (t : ℝ) (x : Fin 1 → EuclideanSpace ℝ (Fin 2)),
        (∀ i, ‖x i‖ = 1) → ∀ i, ‖TauCeti.flowOfLipschitz f hLip t x i‖ = 1) ∧
      (∃ z : ℂ,
        Polynomial.aeval z
          ((fderiv ℝ f (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2)))).toLinearMap.restrict
            hTp).charpoly = 0 ∧ 0 < z.re) ∧
      Measure.pi
        (fun _ : Fin 1 ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)))
        {x : Fin 1 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          Filter.Tendsto
            (fun t : ℝ ↦
              TauCeti.flowOfLipschitz f hLip t (fun i ↦ (x i : EuclideanSpace ℝ (Fin 2))))
            Filter.atTop (𝓝 (fun i ↦ (p i : EuclideanSpace ℝ (Fin 2))))} = 0 := by
  have hd : 2 ≤ Module.finrank ℝ E2 := by simp
  let p_vec : E2 := EuclideanSpace.single 0 1
  have hp_norm : ‖p_vec‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  let p : Fin 1 → Metric.sphere (0 : E2) 1 := fun _ ↦ ⟨p_vec, mem_sphere_zero_iff_norm.mpr hp_norm⟩
  obtain ⟨χ, hχ_cd, _, hχ_one, _, hχ_tsupp⟩ :=
    (isCompact_singleton (x := (1 : ℝ))).exists_contDiff_cutoff
      (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 2)) (by norm_num)
  let g : E2 → E2 := fun u ↦ χ (‖u‖ ^ 2) • (⟪u, p_vec⟫_ℝ • u - ‖u‖ ^ 2 • p_vec)
  have hnorm_sq_cd : ContDiff ℝ 1 (fun u : E2 ↦ ‖u‖ ^ 2) := by
    have heq : (fun u : E2 ↦ ‖u‖ ^ 2) = fun u : E2 ↦ inner ℝ u u :=
      funext fun u ↦ (real_inner_self_eq_norm_sq u).symm
    rw [heq]; exact contDiff_id.inner ℝ contDiff_id
  have hg_cd : ContDiff ℝ 1 g :=
    ((hχ_cd.of_le (by simp)).comp hnorm_sq_cd).smul
      (((contDiff_id.inner ℝ contDiff_const).smul contDiff_id).sub
        (hnorm_sq_cd.smul contDiff_const))
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall (0 : E2) 2).exists_isMaxOn
    (nonempty_closedBall.mpr (by norm_num))
    ((hg_cd.continuous_fderiv one_ne_zero).nnNorm).continuousOn
  have hg_lip : LipschitzWith ‖fderiv ℝ g z₀‖₊ g :=
    lipschitzWith_of_nnNorm_fderiv_le (hg_cd.differentiable one_ne_zero) fun u ↦ by
      by_cases hu : ‖u‖ ≤ 2
      · exact hz₀ (mem_closedBall_zero_iff.mpr hu)
      · have hopen := (isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hu)
        have hev : g =ᶠ[𝓝 u] fun _ ↦ (0 : E2) := by
          filter_upwards [hopen] with y hy
          have hy2 : 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
          have hy_not_supp : ‖y‖ ^ 2 ∉ support χ := fun hsupp ↦
            not_lt.mpr hy2 (hχ_tsupp (subset_tsupport χ hsupp)).2
          simp only [g, Function.notMem_support.mp hy_not_supp, zero_smul]
        rw [hev.fderiv_eq, fderiv_const_apply, nnNorm_zero]; exact bot_le
  have hg_orth : ∀ u : E2, ⟪g u, u⟫_ℝ = 0 := fun u ↦ by
    dsimp only [g]
    rw [inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm p_vec u]
    simp [mul_comm]
  have hχ_nhds : χ =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [(isOpen_interior.mem_nhds (hχ_one (mem_singleton 1)))] with r hr
    exact interior_subset hr
  have hg_p : g p_vec = 0 := by
    dsimp only [g]
    rw [hp_norm, one_pow, hχ_nhds.eq_of_nhds, real_inner_self_eq_norm_sq, hp_norm, one_pow,
      one_smul, sub_self]
  let e₁ : E2 := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 1
  have he₁_orth : ⟪e₁, p_vec⟫_ℝ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).2 (by decide)
  have hg_deriv_e₁ : fderiv ℝ g p_vec e₁ = e₁ := by
    let γ : ℝ → E2 := fun s ↦ p_vec + s • e₁
    have hγ0 : γ 0 = p_vec := by simp [γ]
    have hγ_deriv : HasDerivAt γ e₁ 0 := by
      dsimp only [γ]; simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add p_vec
    have h_inner_γ : ∀ s : ℝ, ⟪γ s, p_vec⟫_ℝ = 1 := fun s ↦ by
      dsimp only [γ]
      rw [inner_add_left, inner_smul_left, he₁_orth, real_inner_self_eq_norm_sq, hp_norm]; ring
    have h_norm_γ : ∀ s : ℝ, ‖γ s‖ ^ 2 = 1 + s ^ 2 := fun s ↦ by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [γ]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hp_norm,
        real_inner_self_eq_norm_sq, he₁_norm, he₁_orth, real_inner_comm e₁ p_vec, he₁_orth]
      simp only [starRingEnd_apply, star_trivial]; ring
    have h_ev : (fun s : ℝ ↦ g (γ s)) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ ↦ s • e₁ - (s ^ 2) • p_vec := by
      have ht : Filter.Tendsto (fun s : ℝ ↦ 1 + s ^ 2) (𝓝 (0 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((continuous_pow 2).tendsto (0 : ℝ))
      filter_upwards [ht hχ_nhds] with s hs
      dsimp only [g, γ]
      rw [h_norm_γ s, h_inner_γ s, hs, one_smul, one_smul, add_smul, one_smul]; abel
    have hd_lhs : HasDerivAt (fun s : ℝ ↦ g (γ s)) (fderiv ℝ g p_vec e₁) 0 := by
      have hd_g : HasFDerivAt g (fderiv ℝ g p_vec) (γ 0) := by
        rw [hγ0]; exact (hg_cd.differentiable one_ne_zero p_vec).hasFDerivAt
      exact hd_g.comp_hasDerivAt 0 hγ_deriv
    exact (hd_lhs.congr_of_eventuallyEq h_ev.symm).unique (hasDerivAt_sub_const_smul' e₁ p_vec)
  let f : (Fin 1 → E2) → (Fin 1 → E2) := fun x _ ↦ g (x 0)
  have hf : ContDiff ℝ 1 f := contDiff_pi.mpr fun _ ↦ hg_cd.comp (contDiff_pi.mp contDiff_id 0)
  have hLip : LipschitzWith ‖fderiv ℝ g z₀‖₊ f := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    rw [dist_pi_le_iff (by positivity)]
    intro i; fin_cases i
    exact (hg_lip.dist_le_mul (x 0) (y 0)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y 0) (NNReal.coe_nonneg _))
  have hsphere : ∀ (t : ℝ) (x : Fin 1 → E2), (∀ i, ‖x i‖ = 1) →
      ∀ i, ‖TauCeti.flowOfLipschitz f hLip t x i‖ = 1 := by
    intro t x hx i; fin_cases i
    let γ : ℝ → E2 := fun s ↦ TauCeti.flowOfLipschitz f hLip s x 0
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (g (γ s)) s := fun s ↦
      (hasDerivAt_pi.mp (TauCeti.hasDerivAt_flowOfLipschitz hLip x s)) 0
    have hnorm_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ ‖γ r‖ ^ 2) 0 s := fun s ↦ by
      have heq : (fun r : ℝ ↦ ‖γ r‖ ^ 2) = fun r : ℝ ↦ inner ℝ (γ r) (γ r) :=
        funext fun r ↦ (real_inner_self_eq_norm_sq (γ r)).symm
      rw [heq]; convert (hγ_deriv s).inner ℝ (hγ_deriv s) using 1
      rw [real_inner_comm (g (γ s)) (γ s), hg_orth (γ s), zero_add]
    have hconst : ‖γ t‖ ^ 2 = ‖γ 0‖ ^ 2 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hnorm_deriv s).differentiableAt)
        (fun s ↦ (hnorm_deriv s).deriv) t 0
    have hγ0 : ‖γ 0‖ = 1 := by dsimp only [γ]; rw [Flow.map_zero_apply]; exact hx 0
    rw [hγ0, one_pow] at hconst
    dsimp only [γ] at hconst
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hconst.trans (one_pow 2).symm)
  have hfp : f (fun i ↦ (p i : E2)) = 0 := by funext i; fin_cases i; exact hg_p
  have hf_fderiv : ∀ v : Fin 1 → E2,
      fderiv ℝ f (fun i ↦ (p i : E2)) v = fun _ ↦ fderiv ℝ g p_vec (v 0) := by
    intro v
    let p₀ : Fin 1 → E2 := fun i ↦ (p i : E2)
    have hfd_i : HasFDerivAt (fun x : Fin 1 → E2 ↦ g (x 0))
        ((fderiv ℝ g p_vec).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ E2) 0)) p₀ := by
      have hg0 : HasFDerivAt g (fderiv ℝ g p_vec) (p₀ 0) :=
        (hg_cd.differentiable one_ne_zero p_vec).hasFDerivAt
      exact hg0.comp p₀
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ E2) 0).hasFDerivAt
    have hfd : HasFDerivAt f
        (ContinuousLinearMap.pi
          fun _ : Fin 1 ↦ (fderiv ℝ g p_vec).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ E2) 0)) p₀ :=
      hasFDerivAt_pi.mpr fun _ ↦ hfd_i
    rw [hfd.fderiv]; funext i; simp
  have hTp : ∀ v ∈ sphereProdTangentSubspace p,
      fderiv ℝ f (fun i ↦ (p i : E2)) v ∈ sphereProdTangentSubspace p := by
    intro v hv i; fin_cases i
    rw [hf_fderiv v]
    have hv0 : ⟪v 0, p_vec⟫_ℝ = 0 := hv 0
    let c₀ : ℝ := ⟪v 0, e₁⟫_ℝ
    have hv_decomp : v 0 = c₀ • e₁ := by
      refine PiLp.ext fun k ↦ ?_
      fin_cases k
      · have h0 := hv0
        dsimp only [p_vec] at h0
        rw [EuclideanSpace.inner_single_right] at h0
        simp only [one_mul, starRingEnd_apply, star_trivial] at h0
        simp [e₁, PiLp.smul_apply, h0]
      · have h1 : c₀ = v 0 1 := by
          dsimp only [c₀, e₁]; rw [EuclideanSpace.inner_single_right]; simp
        simp [e₁, PiLp.smul_apply, h1]
    change ⟪fderiv ℝ g p_vec (v 0), p_vec⟫_ℝ = 0
    rw [hv_decomp, map_smul, hg_deriv_e₁, inner_smul_left, he₁_orth, mul_zero]
  have hpos : ∃ z : ℂ,
      Polynomial.aeval z
        ((fderiv ℝ f (fun i ↦ (p i : E2))).toLinearMap.restrict hTp).charpoly = 0 ∧ 0 < z.re := by
    refine ⟨(1 : ℂ), ?_, by simp⟩
    let Tp_sub := sphereProdTangentSubspace p
    let v₁ : Tp_sub := ⟨fun _ ↦ e₁, fun i ↦ by fin_cases i; exact he₁_orth⟩
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
      have h := congr_arg (fun w : Tp_sub ↦ w.val 0) h0
      simp only [v₁, ZeroMemClass.coe_zero, Pi.zero_apply] at h
      have hn := congr_arg norm h
      rw [he₁_norm, norm_zero] at hn; exact one_ne_zero hn
    let T_res : Tp_sub →ₗ[ℝ] Tp_sub :=
      (fderiv ℝ f (fun i ↦ (p i : E2))).toLinearMap.restrict hTp
    have hTres_v₁ : T_res v₁ = v₁ := by
      apply Subtype.ext; funext i; fin_cases i
      change fderiv ℝ f (fun j ↦ (p j : E2)) (fun _ ↦ e₁) 0 = e₁
      rw [hf_fderiv]; exact hg_deriv_e₁
    exact aeval_one_charpoly_of_eigenvector_one T_res hv₁_ne hTres_v₁
  exact ⟨‖fderiv ℝ g z₀‖₊, f, hf, hLip, p, hfp, hTp, hsphere, hpos,
    pi_uniformSphereMeasure_tendsto_eq_zero_of_flowOfLipschitz hd hf hLip hsphere hfp hTp hpos⟩

/-- **Negative / sharpness witness**: for the linear sink `f (x, y) = (-x, -y)` on `ℝ × ℝ`, all
complex characteristic polynomial roots have `z.re < 0`, the convergent basin at `(0, 0)` is
`Set.univ`, and `(volume : Measure (ℝ × ℝ)) {p | Tendsto ...} ≠ 0`. -/
theorem exists_nontrivial_stable_flow_volume_ne_zero :
    ∃ (φ : Flow ℝ (ℝ × ℝ)) (f : (ℝ × ℝ) → (ℝ × ℝ)),
      IsFlowOf φ f ∧ ContDiff ℝ 1 f ∧ f (0, 0) = (0, 0) ∧
      (∀ z : ℂ,
        Polynomial.aeval z
          ((fderiv ℝ f (0, 0) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 →
          z.re < 0) ∧
      {p : ℝ × ℝ | Filter.Tendsto (fun t : ℝ ↦ φ t p) Filter.atTop (𝓝 (0, 0))} = Set.univ ∧
      (volume : Measure (ℝ × ℝ))
        {p : ℝ × ℝ | Filter.Tendsto (fun t : ℝ ↦ φ t p) Filter.atTop (𝓝 (0, 0))} ≠ 0 := by
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := -(ContinuousLinearMap.id ℝ (ℝ × ℝ))
  let φ : Flow ℝ (ℝ × ℝ) :=
    { toFun := fun t p ↦ (Real.exp (-t) * p.1, Real.exp (-t) * p.2)
      cont' :=
        (((Real.continuous_exp.comp continuous_neg).comp continuous_fst).mul
          (continuous_fst.comp continuous_snd)).prodMk
        (((Real.continuous_exp.comp continuous_neg).comp continuous_fst).mul
          (continuous_snd.comp continuous_snd))
      map_add' := fun t s p ↦ by ext <;> dsimp <;> rw [neg_add, Real.exp_add, mul_assoc]
      map_zero' := fun p ↦ by ext <;> simp }
  have hφ : IsFlowOf φ L := fun p t ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    simpa [φ, L] using ((hd.mul_const p.1).congr_deriv (by ring)).prodMk
      ((hd.mul_const p.2).congr_deriv (by ring))
  have hfd : fderiv ℝ (⇑L) (0, 0) = L := L.hasFDerivAt.fderiv
  have hneg_roots : ∀ z : ℂ,
      Polynomial.aeval z
        ((fderiv ℝ (⇑L) (0, 0) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 →
        z.re < 0 := by
    intro z hz
    rw [hfd] at hz
    let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := (L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
    have hq_char : (T.baseChange ℂ).charpoly = T.charpoly.map (algebraMap ℝ ℂ) :=
      LinearMap.charpoly_baseChange T ℂ
    have heig : Module.End.HasEigenvalue (T.baseChange ℂ) z := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hq_char, Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      exact hz
    obtain ⟨u, hu⟩ := heig.exists_hasEigenvector
    have hu_eq : T.baseChange ℂ u = z • u := Module.End.mem_eigenspace_iff.mp hu.1
    have hT_eq : T = -LinearMap.id := LinearMap.ext fun ⟨x, y⟩ ↦ by simp [T, L]
    have hu_neg : T.baseChange ℂ u = (-1 : ℂ) • u := by
      rw [hT_eq, LinearMap.baseChange_neg, LinearMap.baseChange_id]; simp
    rw [smul_left_injective ℂ hu.2 (hu_eq.symm.trans hu_neg)]; simp
  have huniv : {p : ℝ × ℝ | Filter.Tendsto (fun t : ℝ ↦ φ t p) Filter.atTop (𝓝 (0, 0))} =
      Set.univ := by
    ext p
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    have ht0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h1 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) * p.1) Filter.atTop (𝓝 0) := by
      simpa only [zero_mul] using ht0.mul_const p.1
    have h2 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t) * p.2) Filter.atTop (𝓝 0) := by
      simpa only [zero_mul] using ht0.mul_const p.2
    exact h1.prodMk_nhds h2
  refine ⟨φ, ⇑L, hφ, L.contDiff, by simp [L], hneg_roots, huniv, ?_⟩
  rw [huniv]
  exact Measure.measure_univ_ne_zero.mpr (NeZero.ne volume)

end Witnesses

end Dynamics
