module

public import PaperLib.Analysis.PDE.NavierSlip.StokesRegularity

import PaperLib.Analysis.PDE.NavierSlip.VerticalModes
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Linear Stokes–Navier-Slip Vorticity Gradient and Full $H^2$ Regularity

Vorticity gradient estimate and full period-cell $H^2$ a priori regularity for the
two-dimensional steady Stokes–Navier-slip system on the horizontally $2\pi L$-periodic channel
slab $\mathbb{R} \times [-1, 1]$: stream-vorticity elliptic testing with smooth boundary lifts,
mollification and boundary-layer cutoffs, and full second-order control of $\partial_2^2 w$
(standard Lean axioms).

## Main declarations

* `PaperLib.NavierSlip.stokes_navierSlip_vorticity_grad_le`: period-cell $L^2$ gradient bound for
  the planar scalar vorticity $\omega = \partial_1 w_2 - \partial_2 w_1$ of a Stokes–Navier-slip
  pair.
* `PaperLib.NavierSlip.stokes_navierSlip_h2_apriori`: full period-cell $H^2$ a priori estimate for
  the 2D steady Stokes–Navier-slip system.

## References

* S. Ding, Q. Li, and Z. Xin, *Stability analysis for the incompressible Navier–Stokes equations
  with Navier boundary conditions*, J. Math. Fluid Mech. **20** (2018), no. 2, 603–629.
* Tien-Tai Nguyen, *A nonlinear instability result to the Navier-Stokes equations with Navier
  slip boundary conditions*, arXiv:2512.23946 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open NavierSlip

namespace PaperLib.NavierSlip

open Filter InnerProductSpace Laplacian MeasureTheory Set TopologicalSpace
open TauCeti TauCeti.PDE TauCeti.PDE.ChannelStokes
open scoped ContDiff Convolution ENNReal InnerProductSpace Gradient Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private def cellInt (L : ℝ) (f : E2 → ℝ) : ℝ :=
  ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, f (pt2 x₁ x₂)

private theorem continuousOn_grad_of_contDiffOn {U : Set E2} (hU : IsOpen U) {g : E2 → ℝ}
    (hg : ContDiffOn ℝ 1 g U) : ContinuousOn (∇ g) U :=
  (InnerProductSpace.toDual ℝ E2).symm.continuous.comp_continuousOn
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl)

private theorem cell_setIntegral_eq {L : ℝ} (hL : 0 ≤ L) {g : E2 → ℝ}
    (hg : ContinuousOn g closedChannelStrip) :
    (∫ x in (periodicCell L : Set E2), g x) = cellInt L g :=
  (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L) (by positivity)
    (integrableOn_periodicCell_of_continuousOn L hg)).1

private theorem cell_mono_channelStrip {L : ℝ} (hL : 0 ≤ L) {f g : E2 → ℝ}
    (hf : ContinuousOn f closedChannelStrip) (hg : ContinuousOn g closedChannelStrip)
    (h : ∀ x ∈ (channelStrip : Set E2), f x ≤ g x) : cellInt L f ≤ cellInt L g := by
  have hi1 := intervalIntegrable_iterated_of_continuousOn hL hf
  have hi2 := intervalIntegrable_iterated_of_continuousOn hL hg
  refine intervalIntegral.integral_mono_on (by positivity) hi1.2 hi2.2 fun x₁ hx₁ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_on
    ((hi1.1 x₁ (Set.Icc_subset_uIcc hx₁)).1.mono_set Set.Ioo_subset_Ioc_self)
    ((hi2.1 x₁ (Set.Icc_subset_uIcc hx₁)).1.mono_set Set.Ioo_subset_Ioc_self)
    measurableSet_Ioo fun x₂ hx₂ ↦ h (pt2 x₁ x₂) (mem_channelStrip_iff.2 (by simpa using hx₂))

private theorem cell_mono_on {L : ℝ} (hL : 0 ≤ L) {f g : E2 → ℝ}
    (hf : ContinuousOn f closedChannelStrip) (hg : ContinuousOn g closedChannelStrip)
    (h : ∀ x ∈ closedChannelStrip, f x ≤ g x) : cellInt L f ≤ cellInt L g :=
  cell_mono_channelStrip hL hf hg fun x hx ↦ h x (channelStrip_subset_closedChannelStrip hx)

private theorem cell_congr_channelStrip {L : ℝ} {f g : E2 → ℝ}
    (h : ∀ x ∈ (channelStrip : Set E2), f x = g x) : cellInt L f = cellInt L g := by
  refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦
    h (pt2 x₁ x₂) (mem_channelStrip_iff.2 (by simpa using hx₂))

private theorem cell_congr {L : ℝ} {f g : E2 → ℝ}
    (h : ∀ x ∈ closedChannelStrip, f x = g x) : cellInt L f = cellInt L g :=
  cell_congr_channelStrip fun x hx ↦ h x (channelStrip_subset_closedChannelStrip hx)

private theorem cell_integral_add {L : ℝ} (hL : 0 ≤ L) {f g : E2 → ℝ}
    (hf : ContinuousOn f closedChannelStrip) (hg : ContinuousOn g closedChannelStrip) :
    cellInt L (fun x ↦ f x + g x) = cellInt L f + cellInt L g :=
  have hi1 := intervalIntegrable_iterated_of_continuousOn hL hf
  have hi2 := intervalIntegrable_iterated_of_continuousOn hL hg
  (intervalIntegral.integral_congr fun x₁ hx₁ ↦
    intervalIntegral.integral_add (hi1.1 x₁ hx₁) (hi2.1 x₁ hx₁)).trans
    (intervalIntegral.integral_add hi1.2 hi2.2)

private theorem cell_integral_sub {L : ℝ} (hL : 0 ≤ L) {f g : E2 → ℝ}
    (hf : ContinuousOn f closedChannelStrip) (hg : ContinuousOn g closedChannelStrip) :
    cellInt L (fun x ↦ f x - g x) = cellInt L f - cellInt L g :=
  have hi1 := intervalIntegrable_iterated_of_continuousOn hL hf
  have hi2 := intervalIntegrable_iterated_of_continuousOn hL hg
  (intervalIntegral.integral_congr fun x₁ hx₁ ↦
    intervalIntegral.integral_sub (hi1.1 x₁ hx₁) (hi2.1 x₁ hx₁)).trans
    (intervalIntegral.integral_sub hi1.2 hi2.2)

private theorem cell_integral_const_mul {L : ℝ} (c : ℝ) (f : E2 → ℝ) :
    cellInt L (fun x ↦ c * f x) = c * cellInt L f := by
  dsimp [cellInt]; simp_rw [intervalIntegral.integral_const_mul]

private theorem cell_l2_sq_nonneg {L : ℝ} (hL : 0 ≤ L) (f : E2 → ℝ) :
    0 ≤ cellInt L (fun x ↦ (f x) ^ 2) :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _

private theorem exists_bound_on_compact_cell {L : ℝ} {g : E2 → ℝ}
    (hg : ContinuousOn g closedChannelStrip) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x₁ ∈ Icc 0 (2 * Real.pi * L), ∀ x₂ ∈ Icc (-1 : ℝ) 1,
      |g (pt2 x₁ x₂)| ≤ M := by
  let S := (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) '' (Icc 0 (2 * Real.pi * L) ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).image contDiff_pt2_uncurry.continuous
  have hK_sub : S ⊆ closedChannelStrip := by
    rintro _ ⟨⟨_, _⟩, ⟨_, hs⟩, rfl⟩; exact mem_closedChannelStrip_iff.2 (by simpa using hs)
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn (hg.mono hK_sub)
  refine ⟨max M₀ 0, le_max_right _ _, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have h1 := hM₀ (pt2 x₁ x₂) ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

/-! ### Section 1: Pointwise Vorticity-Laplacian Identity and Divergence-Free Stream Flux -/

private def vorticity (w : E2 → E2) (x : E2) : ℝ :=
  (fderiv ℝ w x e₀) 1 - (fderiv ℝ w x e₁) 0

private theorem contDiffOn_vorticity {U : Set E2} (hU : IsOpen U) {w : E2 → E2}
    (hw : ContDiffOn ℝ 2 w U) : ContDiffOn ℝ 1 (vorticity w) U :=
  have hw_fd := hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn
    (hw_fd.clm_apply (contDiffOn_const (c := e₀)))).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn
      (hw_fd.clm_apply (contDiffOn_const (c := e₁))))

private theorem inner_eq_coord_sum (a b : E2) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private theorem gradient_apply_coord {f : E2 → ℝ} (x : E2) (j : Fin 2) :
    (∇ f x) j = fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
  have h := inner_gradient_left (f := f) (x := x) (y := EuclideanSpace.single j (1 : ℝ))
  rw [PiLp.inner_apply] at h; simpa [PiLp.single_apply] using h

private theorem inner_gradient_eq_sum (f g : E2 → ℝ) (x : E2) :
    ⟪∇ f x, ∇ g x⟫_ℝ = fderiv ℝ f x e₀ * fderiv ℝ g x e₀ + fderiv ℝ f x e₁ * fderiv ℝ g x e₁ := by
  simp_rw [inner_eq_coord_sum, gradient_apply_coord]

private theorem secondDeriv_div_eq_zero {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w) {x : E2}
    (hx : x ∈ (channelStrip : Set E2)) (v : E2) :
    (fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x v) 0 +
      (fderiv ℝ (fun y ↦ fderiv ℝ w y e₁) x v) 1 = 0 := by
  have hw_fd := hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
  have hdiff (j : Fin 2) := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
    (((hw_fd.clm_apply (contDiffOn_const (c := EuclideanSpace.single j 1))).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds
      (hstrip (channelStrip_subset_closedChannelStrip hx)))).hasFDerivAt
  have hev : (fun y ↦ (fderiv ℝ w y (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ w y (EuclideanSpace.single 1 1)) 1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (channelStrip.isOpen.mem_nhds hx) fun y hy ↦ by
      simpa only [pointwiseDiv_eq_coord_sum] using hdiv.pointwiseDiv_eq_zero hy
  have hzero : HasFDerivAt (fun y ↦ (fderiv ℝ w y (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ w y (EuclideanSpace.single 1 1)) 1) (0 : E2 →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev
  simpa using DFunLike.congr_fun (((hdiff 0).fun_add (hdiff 1)).unique hzero) v

private theorem fderiv_vorticity_apply {U : Set E2} (hU : IsOpen U) {w : E2 → E2}
    (hw : ContDiffOn ℝ 2 w U) {x : E2} (hx : x ∈ U) (v : E2) :
    fderiv ℝ (vorticity w) x v =
      (fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x v) 1 -
        (fderiv ℝ (fun y ↦ fderiv ℝ w y e₁) x v) 0 :=
  have hw_fd := hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
  have hd (j : Fin 2) := ((hw_fd.clm_apply (contDiffOn_const (c :=
    EuclideanSpace.single j 1))).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  DFunLike.congr_fun ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp x
    (hd 0).hasFDerivAt).sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp x
    (hd 1).hasFDerivAt)).fderiv) v

private theorem fderiv_vorticity_channelStrip {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w) {x : E2}
    (hx : x ∈ (channelStrip : Set E2)) :
    fderiv ℝ (vorticity w) x e₀ = (Δ w x) 1 ∧ fderiv ℝ (vorticity w) x e₁ = -(Δ w x) 0 := by
  have hxU := hstrip (channelStrip_subset_closedChannelStrip hx)
  have hdfw := ((hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
    one_ne_zero).differentiableAt (hU.mem_nhds hxU)
  have hlap : Δ w x =
      fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x e₀ + fderiv ℝ (fun y ↦ fderiv ℝ w y e₁) x e₁ := by
    rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdfw,
      Fin.sum_univ_two]; simp [EuclideanSpace.basisFun_apply]
  have hcomm := TauCeti.fderiv_fderiv_apply_comm (hw.contDiffAt (hU.mem_nhds hxU))
    (by simp : minSmoothness ℝ 2 ≤ 2) e₀ e₁
  have hdiv0 := secondDeriv_div_eq_zero hU hstrip hw hdiv hx e₀
  have hdiv1 := secondDeriv_div_eq_zero hU hstrip hw hdiv hx e₁
  have hv0 := fderiv_vorticity_apply hU hw hxU e₀; have hv1 := fderiv_vorticity_apply hU hw hxU e₁
  have hl0 := congrArg (· 0) hlap; have hl1 := congrArg (· 1) hlap
  simp only [PiLp.add_apply] at hl0 hl1
  dsimp only [e₀, e₁] at *
  exact ⟨by linarith [congrArg (· 0) hcomm], by linarith [congrArg (· 1) hcomm]⟩

private theorem inner_neg_smul_laplacian_skewGrad {μ : ℝ} {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w) {ψ : E2 → ℝ} {x : E2}
    (hx : x ∈ (channelStrip : Set E2)) :
    ⟪-μ • Δ w x, pt2 (-(fderiv ℝ ψ x e₁)) (fderiv ℝ ψ x e₀)⟫_ℝ =
      -μ * ⟪∇ (vorticity w) x, ∇ ψ x⟫_ℝ := by
  obtain ⟨h0, h1⟩ := fderiv_vorticity_channelStrip hU hstrip hw hdiv hx
  rw [inner_eq_coord_sum, inner_gradient_eq_sum]
  simp only [PiLp.smul_apply, neg_smul, PiLp.neg_apply, smul_eq_mul,
    pt2_apply_zero, pt2_apply_one, h0, h1]; ring

private def skewGrad (ψ : E2 → ℝ) (x : E2) : E2 :=
  pt2 (-(fderiv ℝ ψ x e₁)) (fderiv ℝ ψ x e₀)

private theorem contDiff_skewGrad {ψ : E2 → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (skewGrad ψ) :=
  have hψ_fd := hψ.fderiv_right (m := 1) (by norm_num)
  (contDiff_pt2_uncurry.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp
    (((hψ_fd.clm_apply contDiff_const).neg).prodMk (hψ_fd.clm_apply contDiff_const))

private theorem div_skewGrad_eq_zero {ψ : E2 → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : E2) :
    (fderiv ℝ (skewGrad ψ) x e₀) 0 + (fderiv ℝ (skewGrad ψ) x e₁) 1 = 0 := by
  have hψ_fd := hψ.fderiv_right (m := 1) (by norm_num)
  have hd0 := ((hψ_fd.clm_apply (contDiff_const (c := e₁))).neg.differentiable one_ne_zero) x
  have hd1 := ((hψ_fd.clm_apply (contDiff_const (c := e₀))).differentiable one_ne_zero) x
  let L0 : ℝ × ℝ →L[ℝ] E2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e₀ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e₁
  have hL0 (p : ℝ × ℝ) : L0 p = pt2 p.1 p.2 := by ext i; fin_cases i <;> simp [L0]
  rw [show skewGrad ψ = L0 ∘ fun y ↦ (-(fderiv ℝ ψ y e₁), fderiv ℝ ψ y e₀) from
      funext fun y ↦ (hL0 (-(fderiv ℝ ψ y e₁), fderiv ℝ ψ y e₀)).symm,
    (L0.hasFDerivAt.comp x (hd0.hasFDerivAt.prodMk hd1.hasFDerivAt)).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hL0, pt2_apply_zero,
    pt2_apply_one]
  have hd_e1 := ((hψ_fd.clm_apply (contDiff_const (c := e₁))).differentiable one_ne_zero) x
  have hcomm := TauCeti.fderiv_fderiv_apply_comm (hψ.contDiffAt : ContDiffAt ℝ 2 ψ x)
    (by simp : minSmoothness ℝ 2 ≤ 2) e₀ e₁
  rw [DFunLike.congr_fun hd_e1.hasFDerivAt.fun_neg.fderiv e₀, neg_apply, ← hcomm, neg_add_cancel]

/-! ### Section 2: Boundary Lift and its $H^1$ Estimate -/

private def bdryLift (μ : ℝ) (Ξ : ℝ × ℝ) (w : E2 → E2) (x : E2) : ℝ :=
  ((1 + x 1) / 2) * (-(Ξ.2 / μ) * w (pt2 (x 0) 1) 0) +
    ((1 - x 1) / 2) * ((Ξ.1 / μ) * w (pt2 (x 0) (-1)) 0)

private def bdrySliceMap (c : ℝ) (x : E2) : E2 := pt2 (x 0) c

private theorem contDiff_bdrySlice_comp {U : Set E2} (hstrip : closedChannelStrip ⊆ U)
    {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U) {c : ℝ} (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ContDiff ℝ 2 (fun x ↦ w (bdrySliceMap c x) 0) :=
  have hc_cd : ContDiff ℝ (⊤ : ℕ∞) (bdrySliceMap c) := contDiff_pt2_uncurry.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.prodMk contDiff_const)
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiffOn_univ.1
    (hw.comp (hc_cd.of_le (by simp : (2 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn
      fun _ _ ↦ hstrip (mem_closedChannelStrip_iff.2 (by simpa [bdrySliceMap] using hc))))

private theorem contDiff_bdryLift (μ : ℝ) (Ξ : ℝ × ℝ) {U : Set E2}
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U) :
    ContDiff ℝ 2 (bdryLift μ Ξ w) :=
  let p1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  (((contDiff_const.add p1).div_const 2).mul ((contDiff_const (c := -(Ξ.2 / μ))).mul
    (contDiff_bdrySlice_comp hstrip hw ⟨by norm_num, le_rfl⟩))).add
    (((contDiff_const.sub p1).div_const 2).mul ((contDiff_const (c := Ξ.1 / μ)).mul
      (contDiff_bdrySlice_comp hstrip hw ⟨le_rfl, by norm_num⟩)))

private theorem vorticity_sub_bdryLift_bdry_zero {L μ : ℝ} (hμ : 0 < μ) (Ξ : ℝ × ℝ)
    {U : Set E2} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2}
    (hw : ContDiffOn ℝ 2 w U) (hbc : IsNavierSlipVelocity L μ Ξ w) (x₁ : ℝ) :
    (vorticity w - bdryLift μ Ξ w) (pt2 x₁ 1) = 0 ∧
      (vorticity w - bdryLift μ Ξ w) (pt2 x₁ (-1)) = 0 := by
  have hbc' := isNavierSlipVelocity_iff.1 hbc
  have hzero (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hz : ∀ t, w (pt2 t y) 1 = 0) :
      (fderiv ℝ w (pt2 x₁ y) e₀) 1 = 0 := by
    have hd := hasDerivAt_coord_pt2_left hU hstrip (hw.of_le one_le_two) 1 x₁ y hy
    rw [show (fun t ↦ w (pt2 t y) 1) = 0 from funext hz] at hd
    exact ((hasDerivAt_const x₁ (0 : ℝ)).unique hd).symm
  have hs := hbc'.2 x₁
  rw [(hasDerivAt_coord_pt2_right hU hstrip (hw.of_le one_le_two) 0 x₁ 1
      ⟨by norm_num, le_rfl⟩).deriv, (hasDerivAt_coord_pt2_right hU hstrip
      (hw.of_le one_le_two) 0 x₁ (-1) ⟨le_rfl, by norm_num⟩).deriv] at hs
  have h1 : (fderiv ℝ w (pt2 x₁ 1) e₁) 0 = (Ξ.2 / μ) * w (pt2 x₁ 1) 0 := by
    field_simp [hμ.ne']; linarith [hs.2.2.2.2.1]
  have hm1 : (fderiv ℝ w (pt2 x₁ (-1)) e₁) 0 = -(Ξ.1 / μ) * w (pt2 x₁ (-1)) 0 := by
    field_simp [hμ.ne']; linarith [hs.2.2.2.2.2]
  constructor <;> simp only [Pi.sub_apply, vorticity, bdryLift, pt2_apply_zero, pt2_apply_one]
  · rw [hzero 1 ⟨by norm_num, le_rfl⟩ fun t ↦ (hbc'.2 t).1, h1]; ring
  · rw [hzero (-1) ⟨le_rfl, by norm_num⟩ fun t ↦ (hbc'.2 t).2.1, hm1]; ring

private theorem fderiv_bdrySlice_comp_apply {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U) {c : ℝ}
    (hc : c ∈ Set.Icc (-1 : ℝ) 1) (x v : E2) :
    fderiv ℝ (fun y ↦ w (bdrySliceMap c y) 0) x v = v 0 * (fderiv ℝ w (pt2 (x 0) c) e₀) 0 := by
  let L0 : E2 →L[ℝ] E2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀
  have hfd_s : fderiv ℝ (bdrySliceMap c) x = L0 := by
    rw [show bdrySliceMap c = fun y ↦ L0 y + c • e₁ from funext fun y ↦ by
      ext i; fin_cases i <;> simp [bdrySliceMap, L0]]
    exact (L0.hasFDerivAt.add_const (c • e₁)).fderiv
  have hdw : DifferentiableAt ℝ w (bdrySliceMap c x) :=
    ((hw.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hstrip
      (mem_closedChannelStrip_iff.2 (by simp only [bdrySliceMap, pt2_apply_one]; exact hc))))
  have hc_cd : ContDiff ℝ (⊤ : ℕ∞) (bdrySliceMap c) := contDiff_pt2_uncurry.comp
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.prodMk contDiff_const)
  have hcomp := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp (bdrySliceMap c x)
    hdw.hasFDerivAt).comp x ((hc_cd.differentiable (by simp)) x).hasFDerivAt
  exact (DFunLike.congr_fun hcomp.fderiv v).trans (by simp [hfd_s, L0, bdrySliceMap])

private theorem fderiv_bdryLift_apply (μ : ℝ) (Ξ : ℝ × ℝ) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U) (x : E2) :
    fderiv ℝ (bdryLift μ Ξ w) x e₀ =
      ((1 + x 1) / 2) * (-(Ξ.2 / μ) * (fderiv ℝ w (pt2 (x 0) 1) e₀) 0) +
        ((1 - x 1) / 2) * ((Ξ.1 / μ) * (fderiv ℝ w (pt2 (x 0) (-1)) e₀) 0) ∧
    fderiv ℝ (bdryLift μ Ξ w) x e₁ =
      (1 / 2 : ℝ) * (-(Ξ.2 / μ) * w (pt2 (x 0) 1) 0) +
        (-1 / 2 : ℝ) * ((Ξ.1 / μ) * w (pt2 (x 0) (-1)) 0) := by
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp : HasFDerivAt (fun y : E2 ↦ (1 + y 1) / 2) ((1 / 2 : ℝ) • p1) x := by
    convert ((hasFDerivAt_const (1 : ℝ) x).add p1.hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
    · ext y; simp only [Pi.add_apply, p1, PiLp.proj_apply]; ring
    · ext v; simp [p1]
  have hm : HasFDerivAt (fun y : E2 ↦ (1 - y 1) / 2) (-(1 / 2 : ℝ) • p1) x := by
    convert ((hasFDerivAt_const (1 : ℝ) x).sub p1.hasFDerivAt).const_mul (1 / 2 : ℝ) using 1
    · ext y; simp only [Pi.sub_apply, p1, PiLp.proj_apply]; ring
    · ext v; simp [p1]
  have h1 := ((contDiff_bdrySlice_comp hstrip hw ⟨by norm_num, le_rfl⟩).differentiable
    (by norm_num) x).hasFDerivAt.const_mul (-(Ξ.2 / μ))
  have h2 := ((contDiff_bdrySlice_comp hstrip hw ⟨le_rfl, by norm_num⟩).differentiable
    (by norm_num) x).hasFDerivAt.const_mul (Ξ.1 / μ)
  have hfd := ((hp.mul h1).add (hm.mul h2)).fderiv
  change fderiv ℝ (bdryLift μ Ξ w) x = _ at hfd
  constructor <;> rw [hfd]
  · simp only [add_apply, smul_apply, smul_eq_mul, p1, PiLp.proj_apply, e₀,
      PiLp.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, add_zero]
    rw [fderiv_bdrySlice_comp_apply hU hstrip hw ⟨by norm_num, le_rfl⟩ x e₀,
      fderiv_bdrySlice_comp_apply hU hstrip hw ⟨le_rfl, by norm_num⟩ x e₀]
    dsimp only [e₀]; simp
  · simp only [add_apply, smul_apply, smul_eq_mul, p1, PiLp.proj_apply, e₁,
      PiLp.single_apply, Fin.isValue, ↓reduceIte]
    rw [fderiv_bdrySlice_comp_apply hU hstrip hw ⟨by norm_num, le_rfl⟩ x e₁,
      fderiv_bdrySlice_comp_apply hU hstrip hw ⟨le_rfl, by norm_num⟩ x e₁]
    simp [bdrySliceMap]; ring

private theorem continuousOn_sum_fderiv_sq_of_continuousOn {U : Set E2}
    (hstrip : closedChannelStrip ⊆ U) {v : E2 → E2} (hv_fd : ContinuousOn (fderiv ℝ v) U) :
    ContinuousOn (fun z ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      ((fderiv ℝ v z (EuclideanSpace.single j 1)) i) ^ 2) closedChannelStrip := by
  have ht (i j : Fin 2) : ContinuousOn (fun z ↦
      ((fderiv ℝ v z (EuclideanSpace.single j 1)) i) ^ 2) closedChannelStrip :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (hv_fd.clm_apply (continuousOn_const (c := EuclideanSpace.single j 1)))).mono
      hstrip).pow 2
  simp only [Fin.sum_univ_two]; exact ((ht 0 0).add (ht 0 1)).add ((ht 1 0).add (ht 1 1))

private theorem bdry_trace_sq_le_sum {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {v : E2 → E2} (hv : ContDiffOn ℝ 1 v U) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (v (pt2 x₁ 1) 0) ^ 2) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (v (pt2 x₁ (-1)) 0) ^ 2) ≤
      cellInt L (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        ((fderiv ℝ v x (EuclideanSpace.single j 1)) i) ^ 2) + 5 * cellL2NormSq L v := by
  have htr := periodicCell_boundary_trace_le hL hU hstrip hv 1 zero_lt_one
  have hv_fd := hv.continuousOn_fderiv_of_isOpen hU le_rfl
  have hc_v : ContinuousOn (fun z ↦ ((fderiv ℝ v z e₁) 0) ^ 2) closedChannelStrip :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      (hv_fd.clm_apply (continuousOn_const (c := e₁)))).mono hstrip).pow 2
  have hmono := cell_mono_on hL.le hc_v
    (continuousOn_sum_fderiv_sq_of_continuousOn hstrip hv_fd) fun z _ ↦ by
      simp only [Fin.sum_univ_two]; dsimp only [e₁]
      linarith [sq_nonneg ((fderiv ℝ v z (EuclideanSpace.single 0 1)) 0),
        sq_nonneg ((fderiv ℝ v z (EuclideanSpace.single 0 1)) 1),
        sq_nonneg ((fderiv ℝ v z (EuclideanSpace.single 1 1)) 1)]
  dsimp [cellInt] at *; dsimp [e₁] at hmono; linarith

private theorem norm_grad_bdryLift_sq_pointwise_le {μ : ℝ} {Ξ : ℝ × ℝ} {U : Set E2}
    (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U)
    {x₁ x₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc (-1 : ℝ) 1) :
    ‖∇ (bdryLift μ Ξ w) (pt2 x₁ x₂)‖ ^ 2 ≤ ((Ξ.1 / μ) ^ 2 + (Ξ.2 / μ) ^ 2) *
      (2 * (((fderiv ℝ w (pt2 x₁ 1) e₀) 0) ^ 2 + ((fderiv ℝ w (pt2 x₁ (-1)) e₀) 0) ^ 2) +
        (1 / 2 : ℝ) * ((w (pt2 x₁ 1) 0) ^ 2 + (w (pt2 x₁ (-1)) 0) ^ 2)) := by
  let K_b : ℝ := (Ξ.1 / μ) ^ 2 + (Ξ.2 / μ) ^ 2
  obtain ⟨hb0, hb1⟩ := fderiv_bdryLift_apply μ Ξ hU hstrip hw (pt2 x₁ x₂)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, gradient_apply_coord, hb0, hb1, pt2_apply_zero,
    pt2_apply_one]
  have h2sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hK2 : (Ξ.2 / μ) ^ 2 ≤ K_b := le_add_of_nonneg_left (sq_nonneg _)
  have hK1 : (Ξ.1 / μ) ^ 2 ≤ K_b := le_add_of_nonneg_right (sq_nonneg _)
  have hterm (a b c : ℝ) (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ K_b) :
      (a * (b * c)) ^ 2 ≤ K_b * c ^ 2 := by
    rw [mul_pow, mul_pow]
    exact (mul_le_of_le_one_left (by positivity) ha).trans
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  have h1 := hterm ((1 + x₂) / 2) (-(Ξ.2 / μ)) ((fderiv ℝ w (pt2 x₁ 1) e₀) 0)
    (by nlinarith [hx₂.1, hx₂.2]) (by simpa [neg_sq] using hK2)
  have h2 := hterm ((1 - x₂) / 2) (Ξ.1 / μ) ((fderiv ℝ w (pt2 x₁ (-1)) e₀) 0)
    (by nlinarith [hx₂.1, hx₂.2]) hK1
  have hsq0 := (h2sq _ _).trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
    (mul_le_mul_of_nonneg_left h2 (by norm_num)))
  have hsq1 := h2sq ((1 / 2 : ℝ) * (-(Ξ.2 / μ) * w (pt2 x₁ 1) 0))
    ((-1 / 2 : ℝ) * ((Ξ.1 / μ) * w (pt2 x₁ (-1)) 0))
  nlinarith [sq_nonneg (w (pt2 x₁ 1) 0), sq_nonneg (w (pt2 x₁ (-1)) 0), hK1, hK2]

private theorem bdryLift_grad_sq_le {L μ : ℝ} (hL : 0 < L) (Ξ : ℝ × ℝ)
    {U : Set E2} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {w : E2 → E2} {r : E2 → ℝ} (hw : ContDiffOn ℝ 2 w U)
    {C₁ C₂ : ℝ} (hC₁ : cellInt L (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        ((fderiv ℝ w x (EuclideanSpace.single j 1)) i) ^ 2) ≤
      C₁ * (cellL2NormSq L (fun x ↦ ∇ r x - μ • Δ w x) + cellL2NormSq L w))
    (hC₂ : cellInt L (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        ((fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x (EuclideanSpace.single j 1)) i) ^ 2) ≤
      C₂ * (cellL2NormSq L (fun x ↦ ∇ r x - μ • Δ w x) + cellL2NormSq L w)) :
    cellInt L (fun x ↦ ‖∇ (bdryLift μ Ξ w) x‖ ^ 2) ≤
      ((Ξ.1 / μ) ^ 2 + (Ξ.2 / μ) ^ 2) * (4 * (C₂ + 5 * C₁) + (C₁ + 5)) *
        (cellL2NormSq L (fun x ↦ ∇ r x - μ • Δ w x) + cellL2NormSq L w) := by
  let f : E2 → E2 := fun x ↦ ∇ r x - μ • Δ w x; let dw₀ : E2 → E2 := fun y ↦ fderiv ℝ w y e₀
  have hdw₀_cd := (hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
    (contDiffOn_const (c := e₀))
  have htr_w := bdry_trace_sq_le_sum hL hU hstrip (hw.of_le one_le_two)
  have htr_dw := bdry_trace_sq_le_sum hL hU hstrip hdw₀_cd
  have hdw_l2 : cellL2NormSq L dw₀ ≤ cellInt L (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      ((fderiv ℝ w x (EuclideanSpace.single j 1)) i) ^ 2) := by
    have hw_fd := (hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn
    have hdw_norm : ContinuousOn (fun z ↦ ‖dw₀ z‖ ^ 2) closedChannelStrip :=
      ((hw_fd.clm_apply (continuousOn_const (c := e₀))).norm.pow 2).mono hstrip
    rw [cellL2NormSq_apply]
    refine cell_mono_on hL.le hdw_norm (continuousOn_sum_fderiv_sq_of_continuousOn hstrip hw_fd)
      fun z _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]; dsimp only [dw₀, e₀]
    linarith [sq_nonneg ((fderiv ℝ w z (EuclideanSpace.single 1 1)) 0),
      sq_nonneg ((fderiv ℝ w z (EuclideanSpace.single 1 1)) 1)]
  have hf_nn := cellL2NormSq_nonneg hL.le f; let K_b : ℝ := (Ξ.1 / μ) ^ 2 + (Ξ.2 / μ) ^ 2
  let R : ℝ → ℝ := fun x₁ ↦ (4 * K_b) *
    ((dw₀ (pt2 x₁ 1) 0) ^ 2 + (dw₀ (pt2 x₁ (-1)) 0) ^ 2) +
      K_b * ((w (pt2 x₁ 1) 0) ^ 2 + (w (pt2 x₁ (-1)) 0) ^ 2)
  have hi_grad := intervalIntegrable_iterated_of_continuousOn hL.le
    ((((contDiff_bdryLift μ Ξ hstrip hw).continuous_gradient
      (by norm_num)).norm.pow 2).continuousOn)
  have hi_tr (g : E2 → E2) (hg : ContDiffOn ℝ 1 g U) (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      IntervalIntegrable (fun x₁ ↦ (g (pt2 x₁ y) 0) ^ 2) volume 0 (2 * Real.pi * L) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      hg.continuousOn).comp_continuous (contDiff_pt2_uncurry.continuous.comp
      (continuous_id.prodMk continuous_const)) fun _ ↦
      hstrip (mem_closedChannelStrip_iff.2 (by simpa using hy))).pow 2).intervalIntegrable
      (μ := volume) 0 (2 * Real.pi * L)
  have idw1 := hi_tr dw₀ hdw₀_cd 1 ⟨by norm_num, le_rfl⟩
  have idwm1 := hi_tr dw₀ hdw₀_cd (-1) ⟨le_rfl, by norm_num⟩
  have iw1 := hi_tr w (hw.of_le one_le_two) 1 ⟨by norm_num, le_rfl⟩
  have iwm1 := hi_tr w (hw.of_le one_le_two) (-1) ⟨le_rfl, by norm_num⟩
  have houter : cellInt L (fun x ↦ ‖∇ (bdryLift μ Ξ w) x‖ ^ 2) ≤
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), R x₁ :=
    intervalIntegral.integral_mono_on (by positivity) hi_grad.2
      (((idw1.add idwm1).const_mul _).add ((iw1.add iwm1).const_mul _)) fun x₁ hx₁ ↦
      (intervalIntegral.integral_mono_on (by norm_num) (hi_grad.1 x₁ (Set.Icc_subset_uIcc hx₁))
        (continuousOn_const.intervalIntegrable_of_Icc (by norm_num))
        fun _ hx₂ ↦ norm_grad_bdryLift_sq_pointwise_le hU hstrip hw hx₂).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [R, K_b, dw₀]; ring)
  rw [intervalIntegral.integral_add ((idw1.add idwm1).const_mul _) ((iw1.add iwm1).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add idw1 idwm1, intervalIntegral.integral_add iw1 iwm1] at houter
  have hK_nn : 0 ≤ K_b := by dsimp [K_b]; positivity
  have hw_bd_le : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ 1) 0) ^ 2) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ (-1)) 0) ^ 2) ≤
      (C₁ + 5) * (cellL2NormSq L f + cellL2NormSq L w) := by dsimp only [f] at *; linarith
  have hdw_bd_le : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (dw₀ (pt2 x₁ 1) 0) ^ 2) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (dw₀ (pt2 x₁ (-1)) 0) ^ 2) ≤
      (C₂ + 5 * C₁) * (cellL2NormSq L f + cellL2NormSq L w) := by
    dsimp only [f, dw₀] at *; linarith
  exact houter.trans (by nlinarith [mul_le_mul_of_nonneg_left hdw_bd_le hK_nn,
    mul_le_mul_of_nonneg_left hw_bd_le hK_nn])

/-! ### Section 3: Stream-Vorticity Testing, Smooth Cutoffs, and Mollification -/

private theorem cell_cauchy_schwarz {L : ℝ} (hL : 0 ≤ L) {a b : E2 → ℝ}
    (ha : ContinuousOn a closedChannelStrip) (hb : ContinuousOn b closedChannelStrip) :
    cellInt L (fun x ↦ |a x * b x|) ≤
      Real.sqrt (cellInt L (fun x ↦ (a x) ^ 2)) * Real.sqrt (cellInt L (fun x ↦ (b x) ^ 2)) := by
  set I := cellInt L (fun x ↦ |a x * b x|)
  set A := cellInt L (fun x ↦ (a x) ^ 2); set B := cellInt L (fun x ↦ (b x) ^ 2)
  have hA := cell_l2_sq_nonneg hL a; have hB := cell_l2_sq_nonneg hL b
  have h_amgm (t : ℝ) (ht : 0 < t) : I ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    have hc1 : ContinuousOn (fun x ↦ (t / 2) * (a x) ^ 2) closedChannelStrip :=
      continuousOn_const.mul (ha.pow 2)
    have hc2 : ContinuousOn (fun x ↦ (1 / (2 * t)) * (b x) ^ 2) closedChannelStrip :=
      continuousOn_const.mul (hb.pow 2)
    have hab_abs : ContinuousOn (fun x ↦ |a x * b x|) closedChannelStrip := (ha.mul hb).abs
    have hc12 : ContinuousOn (fun x ↦ (t / 2) * (a x) ^ 2 + (1 / (2 * t)) * (b x) ^ 2)
        closedChannelStrip := hc1.add hc2
    have hmono := cell_mono_on hL hab_abs hc12 fun x _ ↦
      le_of_mul_le_mul_left (by
        rw [mul_add, ← mul_assoc, ← mul_assoc, show (2 * t) * (t / 2) = t ^ 2 by ring,
          show (2 * t) * (1 / (2 * t)) = 1 by field_simp [ht.ne'], one_mul]
        nlinarith [sq_nonneg (t * |a x| - |b x|), abs_mul (a x) (b x), sq_abs (a x),
          sq_abs (b x)]) (by positivity : 0 < 2 * t)
    rwa [cell_integral_add hL hc1 hc2, cell_integral_const_mul, cell_integral_const_mul] at hmono
  have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  rcases hA.eq_or_lt with hA0 | hA_pos
  · dsimp only [A]; rw [← hA0, Real.sqrt_zero, zero_mul]
    have htA : Tendsto (fun n : ℕ ↦ (B / 2) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht0.const_mul (B / 2)
    exact ge_of_tendsto htA (Filter.Eventually.of_forall fun n ↦
      (h_amgm ((n : ℝ) + 1) (by positivity)).trans_eq
        (by dsimp only [A]; rw [← hA0, mul_zero, zero_add, one_div, mul_inv]; ring))
  · rcases hB.eq_or_lt with hB0 | hB_pos
    · dsimp only [B]; rw [← hB0, Real.sqrt_zero, mul_zero]
      have htB : Tendsto (fun n : ℕ ↦ (A / 2) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [mul_zero] using ht0.const_mul (A / 2)
      exact ge_of_tendsto htB (Filter.Eventually.of_forall fun n ↦
        (h_amgm (1 / ((n : ℝ) + 1)) (by positivity)).trans_eq
          (by dsimp only [B]; rw [← hB0, mul_zero, add_zero, one_div]; ring))
    · refine (h_amgm (Real.sqrt B / Real.sqrt A)
        (div_pos (Real.sqrt_pos.2 hB_pos) (Real.sqrt_pos.2 hA_pos))).trans_eq ?_
      have hsa := (Real.sqrt_pos.2 hA_pos).ne'; have hsb := (Real.sqrt_pos.2 hB_pos).ne'
      have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
      have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
      field_simp [hsa, hsb]
      rw [div_eq_iff (mul_ne_zero hsb hsa),
        show Real.sqrt B * Real.sqrt A * 2 * (Real.sqrt B * Real.sqrt A) =
          2 * Real.sqrt A ^ 2 * Real.sqrt B ^ 2 by ring, hsqA, hsqB]
      ring

private theorem cell_inner_le_sqrt_mul_sqrt {L : ℝ} (hL : 0 ≤ L) {u v : E2 → E2}
    (hu : ContinuousOn u closedChannelStrip) (hv : ContinuousOn v closedChannelStrip) :
    |cellInt L (fun x ↦ ⟪u x, v x⟫_ℝ)| ≤
      Real.sqrt (cellInt L (fun x ↦ ‖u x‖ ^ 2)) * Real.sqrt (cellInt L (fun x ↦ ‖v x‖ ^ 2)) :=
  have h_in : ContinuousOn (fun x ↦ ⟪u x, v x⟫_ℝ) closedChannelStrip := hu.inner hv
  have h_in_abs : ContinuousOn (fun x ↦ |⟪u x, v x⟫_ℝ|) closedChannelStrip := h_in.abs
  have h_nrm_abs : ContinuousOn (fun x ↦ |‖u x‖ * ‖v x‖|) closedChannelStrip :=
    (hu.norm.mul hv.norm).abs
  have habs := (intervalIntegral.abs_integral_le_integral_abs (by positivity)).trans
    (intervalIntegral.integral_mono_on (by positivity)
      (intervalIntegrable_iterated_of_continuousOn hL h_in).2.abs
      (intervalIntegrable_iterated_of_continuousOn hL h_in_abs).2
      fun _ _ ↦ intervalIntegral.abs_integral_le_integral_abs (by norm_num))
  (habs.trans (cell_mono_on hL h_in_abs h_nrm_abs fun x _ ↦ by
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact abs_real_inner_le_norm _ _)).trans (cell_cauchy_schwarz hL hu.norm hv.norm)

private theorem periodic_test_pairing_le {L μ : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} {r : E2 → ℝ}
    (hw : ContDiffOn ℝ 2 w U) (hr : ContDiffOn ℝ 1 r U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w) (hr_per : IsHorizPeriodic L r)
    {ψ : E2 → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ_per : IsHorizPeriodic L ψ)
    {δ : ℝ} (hδ : 0 < δ) (hψ_supp : ∀ x : E2, 1 - δ / 4 ≤ |x 1| → ψ x = 0) :
    μ * cellInt L (fun x ↦ ⟪∇ (vorticity w) x, ∇ ψ x⟫_ℝ) ≤
      cellL2Norm L (fun x ↦ ∇ r x - μ • Δ w x) * Real.sqrt (cellInt L (fun x ↦ ‖∇ ψ x‖ ^ 2)) := by
  let F := skewGrad ψ; have hF_cd := contDiff_skewGrad hψ
  have hF_bdry (y : ℝ) (hy : 1 - δ / 4 < |y|) (x₁ : ℝ) : F (pt2 x₁ y) = 0 := by
    have hev : ψ =ᶠ[𝓝 (pt2 x₁ y)] 0 := Filter.eventually_of_mem ((isOpen_lt continuous_const
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds
      (by simpa using hy)) fun z hz ↦ hψ_supp z (le_of_lt hz)
    ext i; fin_cases i <;> simp [F, skewGrad, show fderiv ℝ ψ (pt2 x₁ y) = 0 by
      rw [hev.fderiv_eq]; simp]
  have hibp := periodicCell_integral_div_eq hL.le hU hstrip
    (hr.smul (hF_cd.contDiffOn.of_le le_rfl)) (isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
      simp [skewGrad, isHorizPeriodic_iff.1 hr_per x₁ x₂,
        isHorizPeriodic_iff.1 hψ_per.fderiv x₁ x₂])
  rw [show (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
      ((r • skewGrad ψ) (pt2 x₁ 1) 1 - (r • skewGrad ψ) (pt2 x₁ (-1)) 1)) = 0 from by
    simp [F, hF_bdry 1 (by rw [abs_one]; linarith),
      hF_bdry (-1) (by rw [abs_neg, abs_one]; linarith)]] at hibp
  have hr_cont : ContinuousOn (fun x ↦ ⟪∇ r x, F x⟫_ℝ) closedChannelStrip :=
    ((continuousOn_grad_of_contDiffOn hU hr).inner hF_cd.continuous.continuousOn).mono hstrip
  have hr_pt : ∀ x ∈ (channelStrip : Set E2), ⟪∇ r x, F x⟫_ℝ =
      (fderiv ℝ (r • skewGrad ψ) x (EuclideanSpace.single 0 1)) 0 +
        (fderiv ℝ (r • skewGrad ψ) x (EuclideanSpace.single 1 1)) 1 := fun x hx ↦ by
    have hfd := ((hr.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hstrip
      (channelStrip_subset_closedChannelStrip hx))) |>.hasFDerivAt.smul
      ((hF_cd.differentiable one_ne_zero) x).hasFDerivAt).fderiv
    rw [hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [inner_eq_coord_sum, gradient_apply_coord x 0, gradient_apply_coord x 1]
    dsimp only [e₀, e₁]; linear_combination -(r x * div_skewGrad_eq_zero hψ x)
  have hr_int_zero : cellInt L (fun x ↦ ⟪∇ r x, F x⟫_ℝ) = 0 :=
    (cell_congr_channelStrip hr_pt).trans hibp
  let f : E2 → E2 := fun x ↦ ∇ r x - μ • Δ w x
  have hf_cont : ContinuousOn f closedChannelStrip := ((continuousOn_grad_of_contDiffOn hU hr).sub
    ((continuousOn_const (c := μ)).smul (continuousOn_laplacian_of_contDiffOn hU
      (hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2))))).mono hstrip
  have hom_cont : ContinuousOn (fun x ↦ μ * ⟪∇ (vorticity w) x, ∇ ψ x⟫_ℝ) closedChannelStrip :=
    (continuousOn_const (c := μ)).mul (((continuousOn_grad_of_contDiffOn hU
      (contDiffOn_vorticity hU hw)).inner
      (hψ.continuous_gradient (by norm_num)).continuousOn).mono hstrip)
  have hsub_inner : cellInt L (fun x ↦ ⟪f x, F x⟫_ℝ) =
      cellInt L (fun x ↦ ⟪∇ r x, F x⟫_ℝ - μ * ⟪∇ (vorticity w) x, ∇ ψ x⟫_ℝ) :=
    cell_congr_channelStrip fun x hx ↦ by
      have hsub := inner_neg_smul_laplacian_skewGrad (μ := μ) hU hstrip hw hdiv (ψ := ψ) hx
      change ⟪∇ r x - μ • Δ w x, skewGrad ψ x⟫_ℝ = _
      rw [sub_eq_add_neg, inner_add_left, ← neg_smul]; dsimp only [F, skewGrad]; rw [hsub]; ring
  rw [cell_integral_sub hL.le hr_cont hom_cont, hr_int_zero, zero_sub,
    cell_integral_const_mul] at hsub_inner
  rw [show μ * cellInt L (fun x ↦ ⟪∇ (vorticity w) x, ∇ ψ x⟫_ℝ) =
      -cellInt L (fun x ↦ ⟪f x, F x⟫_ℝ) by linarith, cellL2Norm_apply, cellL2NormSq_apply]
  have hF_sq : cellInt L (fun x ↦ ‖F x‖ ^ 2) = cellInt L (fun x ↦ ‖∇ ψ x‖ ^ 2) :=
    cell_congr fun x _ ↦ by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [F, skewGrad, pt2_apply_zero, pt2_apply_one, Real.norm_eq_abs, sq_abs, neg_sq,
        gradient_apply_coord]; ring
  refine ((neg_le_abs _).trans (cell_inner_le_sqrt_mul_sqrt hL.le hf_cont
    (hF_cd.continuous.continuousOn.mono hstrip))).trans_eq ?_
  rw [hF_sq]; rfl

private def cutVort (δ : ℝ) (g : E2 → ℝ) (x : E2) : ℝ := by
  classical exact if |x 1| < 1 - δ / 4 then vertCutoff δ (x 1) * g x else 0

private theorem cutVort_eq_zero_of_abs_ge {δ : ℝ} (hδ : 0 < δ) (g : E2 → ℝ) {x : E2}
    (hx : 1 - δ / 2 ≤ |x 1|) : cutVort δ g x = 0 := by
  classical unfold cutVort; split_ifs
  exacts [by rw [vertCutoff_zero_of_abs_ge hδ hx, zero_mul], rfl]

private theorem cutVort_eq_mul_on_closedChannelStrip {δ : ℝ} (hδ : 0 < δ) (g : E2 → ℝ)
    {x : E2} : cutVort δ g x = vertCutoff δ (x 1) * g x := by
  classical unfold cutVort; split_ifs with h
  · rfl
  · rw [vertCutoff_zero_of_abs_ge hδ (by linarith [not_lt.1 h]), zero_mul]

private theorem contDiff_cutVort {δ : ℝ} (hδ : 0 < δ) {U : Set E2}
    (hstrip : closedChannelStrip ⊆ U) {g : E2 → ℝ} (hg : ContDiffOn ℝ 1 g U) :
    ContDiff ℝ 1 (cutVort δ g) := by
  rw [contDiff_iff_contDiffAt]; intro x; by_cases hx : |x 1| < 1 - δ / 4
  · have hV_open : IsOpen {y : E2 | |y 1| < 1 - δ / 4} := isOpen_lt
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous) continuous_const
    have hVU : {y : E2 | |y 1| < 1 - δ / 4} ⊆ U := fun y hy ↦ hstrip
      (mem_closedChannelStrip_iff.2 (by
        have hlt := abs_lt.1 (show |y 1| < 1 - δ / 4 from hy); constructor <;> linarith))
    have hvc := ((vertCutoff_contDiff δ).of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact ((hvc.contDiffOn.mul (hg.mono hVU)).contDiffAt (hV_open.mem_nhds
      hx)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦
      cutVort_eq_mul_on_closedChannelStrip hδ g)
  · exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem ((isOpen_lt
      continuous_const (continuous_abs.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds
      (by change 1 - δ / 2 < |x 1|; linarith [not_lt.1 hx]))
      fun y hy ↦ cutVort_eq_zero_of_abs_ge hδ g (le_of_lt hy))

private theorem exists_bound_of_isHorizPeriodic_continuous_support {L : ℝ} (hL : 0 < L)
    {G : Type*} [NormedAddCommGroup G] {g : E2 → G} (hg : Continuous g)
    (hg_per : IsHorizPeriodic L g) (hg_supp : ∀ x : E2, 1 ≤ |x 1| → g x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E2, ‖g x‖ ≤ M := by
  obtain ⟨M, hM_nn, hM_bd⟩ :=
    exists_bound_on_compact_cell (g := fun z ↦ ‖g z‖) hg.norm.continuousOn
  refine ⟨M, hM_nn, fun x ↦ ?_⟩; by_cases hx : 1 ≤ |x 1|
  · rw [hg_supp x hx, norm_zero]; exact hM_nn
  · set P : ℝ := 2 * Real.pi * L; have hP : 0 < P := by positivity
    let m : ℤ := -⌊x 0 / P⌋; let y : E2 := x + horizShift ((m : ℝ) * P)
    have hy0 : y 0 ∈ Icc 0 P := by
      have h1 := (le_div_iff₀ hP).1 (Int.floor_le (x 0 / P))
      have h2 := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (x 0 / P))
      dsimp [y, m]; simp only [horizShift_apply_zero]; constructor <;> push_cast <;> linarith
    rw [← hg_per.add_horizShift_int m x]
    have hbd := hM_bd (y 0) hy0 (y 1) (by
      have := abs_lt.1 (not_le.1 hx); simpa [y] using ⟨this.1.le, this.2.le⟩)
    rwa [pt2_coords y, abs_of_nonneg (norm_nonneg _)] at hbd

private theorem fderiv_convolution_left_eq {φ : E2 → ℝ} (hφc : HasCompactSupport φ)
    (hφ_cont : Continuous φ) {η : E2 → ℝ} (hη_cd : ContDiff ℝ 1 η) {M : ℝ}
    (hη_bd : ∀ z : E2, ‖fderiv ℝ η z‖ ≤ M) (x₀ : E2) :
    fderiv ℝ (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) x₀ =
      ∫ y : E2, φ y • fderiv ℝ η (x₀ - y) ∂volume := by
  rw [show (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η) = fun x ↦
    ∫ y : E2, φ y • η (x - y) ∂volume from funext fun x ↦ by rw [convolution_def]; rfl]
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ φ y • η (x - y)) (F' := fun x y ↦ φ y • fderiv ℝ η (x - y))
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Filter.Eventually.of_forall fun _ ↦ (hφ_cont.smul (hη_cd.continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable)
    ((hφ_cont.smul (hη_cd.continuous.comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport (hφc.mono fun y hy ↦ mt (fun h0 ↦ by simp [h0]) hy))
    (hφ_cont.smul ((hη_cd.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y x _ ↦ by
      rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hη_bd (x - y)) (norm_nonneg _))
    ((hφ_cont.norm.integrable_of_hasCompactSupport hφc.norm).const_mul M)
    (Filter.Eventually.of_forall fun y x _ ↦ by
      convert ((hη_cd.differentiable one_ne_zero (x - y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)).const_smul (φ y) using 1
      · rfl
      · rw [ContinuousLinearMap.comp_id])).fderiv

private theorem exists_mollified_cutoff_seq {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) {η : E2 → ℝ}
    (hη_cd : ContDiff ℝ 1 η) (hη_per : IsHorizPeriodic L η)
    (hη_supp : ∀ x : E2, 1 - δ / 2 ≤ |x 1| → η x = 0) :
    ∃ (ψseq : ℕ → E2 → ℝ) (M : ℝ), 0 ≤ M ∧
      (∀ k : ℕ, ContDiff ℝ 2 (ψseq k) ∧ IsHorizPeriodic L (ψseq k) ∧
        (∀ x : E2, 1 - δ / 4 ≤ |x 1| → ψseq k x = 0) ∧ ∀ x : E2, ‖∇ (ψseq k) x‖ ≤ M) ∧
      ∀ x : E2, Tendsto (fun k ↦ ∇ (ψseq k) x) atTop (𝓝 (∇ η x)) := by
  have hfd_supp : ∀ x : E2, 1 ≤ |x 1| → fderiv ℝ η x = 0 := fun x hx ↦ by
    have hev : η =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem ((isOpen_lt continuous_const
      (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).mem_nhds
      (by change 1 - δ / 2 < |x 1|; linarith)) fun y hy ↦ hη_supp y (le_of_lt hy)
    rw [hev.fderiv_eq]; simp
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_bound_of_isHorizPeriodic_continuous_support hL
    (hη_cd.continuous_fderiv one_ne_zero) hη_per.fderiv hfd_supp
  let εseq : ℕ → ℝ := fun k ↦ (δ / 8) / ((k : ℝ) + 1)
  have hε_pos (k : ℕ) : 0 < εseq k := by dsimp [εseq]; positivity
  have hε_lt (k : ℕ) : εseq k < δ / 4 := (div_le_self (by positivity)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 1)).trans_lt
    (by change δ / 8 < δ / 4; linarith)
  have hε_tend : Tendsto εseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let ρseq : ℕ → ContDiffBump (0 : E2) := fun k ↦
    ⟨εseq k / 2, εseq k, half_pos (hε_pos k), by linarith [hε_pos k]⟩
  let ν : ℕ → E2 → ℝ := fun k ↦ (ρseq k).normed volume
  have hν_cs (k : ℕ) : HasCompactSupport (ν k) := (ρseq k).hasCompactSupport_normed
  have hν_cont (k : ℕ) : Continuous (ν k) := (ρseq k).continuous_normed
  let ψseq : ℕ → E2 → ℝ := fun k ↦ ν k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] η
  refine ⟨ψseq, M, hM_nn, fun k ↦ ⟨?_, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
  · exact (hν_cs k).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((ρseq k).contDiff_normed (n := (2 : ℕ∞))) hη_cd.continuous.locallyIntegrable
  · refine isHorizPeriodic_iff.2 fun x₁ x₂ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hpt : pt2 (x₁ + 2 * Real.pi * L) x₂ - y =
        (pt2 x₁ x₂ - y) + horizShift (((1 : ℤ) : ℝ) * (2 * Real.pi * L)) := by
      ext i; rcases eq_or_ne i 0 with rfl | hi0
      · simp; ring
      · have hi1 : i = 1 := by omega
        subst hi1; simp
    change ν k y * η (pt2 (x₁ + 2 * Real.pi * L) x₂ - y) = ν k y * η (pt2 x₁ x₂ - y)
    rw [hpt, hη_per.add_horizShift_int 1 (pt2 x₁ x₂ - y)]
  · intro x hx; refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp
    by_cases hy : y ∈ Metric.ball (0 : E2) (εseq k)
    · have hy1 : |y 1| < δ / 4 := (PiLp.norm_apply_le y 1).trans_lt
        ((by simpa [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < εseq k).trans (hε_lt k))
      have hxy1 : 1 - δ / 2 ≤ |(x - y) 1| := by
        have := abs_sub_abs_le_abs_sub (x 1) (y 1); simp only [PiLp.sub_apply]; linarith
      simp [hη_supp (x - y) hxy1]
    · have hy0 : ν k y = 0 := by
        by_contra hne; have hm : y ∈ Function.support (ν k) := hne
        rw [(ρseq k).support_normed_eq] at hm; exact hy hm
      simp [hy0]
  · intro x
    rw [norm_gradient_eq_norm_fderiv,
      fderiv_convolution_left_eq (hν_cs k) (hν_cont k) hη_cd hM_bd]
    refine (norm_integral_le_of_norm_le ((ρseq k).integrable_normed.norm.const_mul M)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM_bd (x - y))
          (norm_nonneg _))).trans_eq ?_
    rw [integral_const_mul, show (∫ y : E2, ‖ν k y‖ ∂volume) = 1 from by
      dsimp only [ν]; simp_rw [Real.norm_of_nonneg ((ρseq k).nonneg_normed _)]
      exact (ρseq k).integral_normed, mul_one]
  · have hψ_fd (k : ℕ) (v : E2) : fderiv ℝ (ψseq k) x v =
        (ν k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun z ↦ fderiv ℝ η z v)) x := by
      have hint : Integrable (fun y : E2 ↦ ν k y • fderiv ℝ η (x - y)) volume :=
        ((hν_cont k).smul ((hη_cd.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          ((hν_cs k).mono fun y hy ↦ mt (fun h0 ↦ by simp [h0]) hy)
      rw [fderiv_convolution_left_eq (hν_cs k) (hν_cont k) hη_cd hM_bd x,
        ContinuousLinearMap.integral_apply hint v, convolution_def]; rfl
    have hcoord (j : Fin 2) : Tendsto (fun k ↦ (∇ (ψseq k) x) j) atTop (𝓝 ((∇ η x) j)) := by
      simp_rw [gradient_apply_coord, hψ_fd]
      exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hε_tend
        ((hη_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const) x
    rw [show (fun k ↦ ∇ (ψseq k) x) = fun k ↦ (∇ (ψseq k) x 0) • e₀ + (∇ (ψseq k) x 1) • e₁ from
        funext fun k ↦ by ext i; fin_cases i <;> simp,
      show ∇ η x = (∇ η x 0) • e₀ + (∇ η x 1) • e₁ from by ext i; fin_cases i <;> simp]
    exact ((hcoord 0).smul_const e₀).add ((hcoord 1).smul_const e₁)

private theorem cellInt_tendsto_of_bound {L : ℝ} (hL : 0 ≤ L) {F : ℕ → E2 → ℝ}
    {Flim : E2 → ℝ} {C : ℝ} (hFc : ∀ k, ContinuousOn (F k) closedChannelStrip)
    (hFlc : ContinuousOn Flim closedChannelStrip)
    (hbd : ∀ k, ∀ x ∈ (periodicCell L : Set E2), ‖F k x‖ ≤ C)
    (hlim : ∀ x : E2, Tendsto (fun k ↦ F k x) atTop (𝓝 (Flim x))) :
    Tendsto (fun k ↦ cellInt L (F k)) atTop (𝓝 (cellInt L Flim)) := by
  have : IsFiniteMeasure (volume.restrict (periodicCell L : Set E2)) :=
    isFiniteMeasure_restrict.2 (isBounded_channelSlice 0 (2 * Real.pi * L)).measure_lt_top.ne
  simpa only [cell_setIntegral_eq hL (hFc _), cell_setIntegral_eq hL hFlc] using
    tendsto_integral_of_dominated_convergence (μ := volume.restrict (periodicCell L : Set E2))
      (fun _ ↦ C)
      (fun k ↦ ((hFc k).mono (periodicCell_subset_closedChannelStrip L)).aestronglyMeasurable
        (periodicCell L).isOpen.measurableSet) (integrable_const _)
      (fun k ↦ (ae_restrict_mem (periodicCell L).isOpen.measurableSet).mono (hbd k))
      (Filter.Eventually.of_forall hlim)

private theorem cutVort_pairing_le {L μ : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} {r : E2 → ℝ}
    (hw : ContDiffOn ℝ 2 w U) (hr : ContDiffOn ℝ 1 r U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w) (hr_per : IsHorizPeriodic L r)
    {g : E2 → ℝ} (hg : ContDiffOn ℝ 1 g U) (hg_per : IsHorizPeriodic L g)
    {δ : ℝ} (hδ : 0 < δ) :
    μ * cellInt L (fun x ↦ ⟪∇ (vorticity w) x, ∇ (cutVort δ g) x⟫_ℝ) ≤
      cellL2Norm L (fun x ↦ ∇ r x - μ • Δ w x) *
        Real.sqrt (cellInt L (fun x ↦ ‖∇ (cutVort δ g) x‖ ^ 2)) := by
  let η : E2 → ℝ := cutVort δ g; have hη_cd : ContDiff ℝ 1 η := contDiff_cutVort hδ hstrip hg
  obtain ⟨ψseq, M, hM_nn, hψ_prop, hψ_grad_tend⟩ := exists_mollified_cutoff_seq hL hδ hη_cd
    (isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
      dsimp only [η]; unfold cutVort
      simp only [pt2_apply_one, isHorizPeriodic_iff.1 hg_per x₁ x₂])
    (fun x hx ↦ cutVort_eq_zero_of_abs_ge hδ g hx)
  have hω_cd := contDiffOn_vorticity hU hw
  obtain ⟨Mω, hMω_nn, hMω⟩ := exists_bound_on_compact_cell
    (((continuousOn_grad_of_contDiffOn hU hω_cd).mono hstrip).norm)
  have hMω_bd (x : E2) (hx : x ∈ (periodicCell L : Set E2)) : ‖∇ (vorticity w) x‖ ≤ Mω := by
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
    have hbd := hMω (x 0) ⟨hx.1.le, hx.2.1.le⟩ (x 1) ⟨hx.2.2.1.le, hx.2.2.2.le⟩
    rwa [pt2_coords x, abs_of_nonneg (norm_nonneg _)] at hbd
  let Fl : ℕ → E2 → ℝ := fun k x ↦ ⟪∇ (vorticity w) x, ∇ (ψseq k) x⟫_ℝ
  let Fl_lim : E2 → ℝ := fun x ↦ ⟪∇ (vorticity w) x, ∇ η x⟫_ℝ
  let Fr : ℕ → E2 → ℝ := fun k x ↦ ‖∇ (ψseq k) x‖ ^ 2
  let Fr_lim : E2 → ℝ := fun x ↦ ‖∇ η x‖ ^ 2
  have h_lhs_tend := cellInt_tendsto_of_bound hL.le (F := Fl) (Flim := Fl_lim)
    (fun k ↦ ((continuousOn_grad_of_contDiffOn hU hω_cd).inner
      ((hψ_prop k).1.continuous_gradient (by norm_num)).continuousOn).mono hstrip)
    (((continuousOn_grad_of_contDiffOn hU hω_cd).inner
      (hη_cd.continuous_gradient (by norm_num)).continuousOn).mono hstrip)
    (fun k x hx ↦ (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hMω_bd x hx) ((hψ_prop k).2.2.2 x) (norm_nonneg _) hMω_nn))
    (fun x ↦ tendsto_const_nhds.inner (hψ_grad_tend x))
  have h_rhs_tend := (cellInt_tendsto_of_bound hL.le (F := Fr) (Flim := Fr_lim)
    (fun k ↦ (((hψ_prop k).1.continuous_gradient (by norm_num)).norm.pow 2).continuousOn)
    ((hη_cd.continuous_gradient (by norm_num)).norm.pow 2).continuousOn
    (fun k x _ ↦ by
      dsimp only [Fr]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (norm_nonneg _) hM_nn).2 ((hψ_prop k).2.2.2 x))
    (fun x ↦ ((hψ_grad_tend x).norm).pow 2)).sqrt
  dsimp only [Fl, Fl_lim, Fr, Fr_lim, η] at h_lhs_tend h_rhs_tend
  exact le_of_tendsto_of_tendsto (h_lhs_tend.const_mul μ) (h_rhs_tend.const_mul _)
    (Filter.Eventually.of_forall fun k ↦
      periodic_test_pairing_le hL hU hstrip hw hr hdiv hr_per (hψ_prop k).1 (hψ_prop k).2.1
        hδ (hψ_prop k).2.2.1)

/-! ### Section 4: Removal of Vertical Cutoff and Vorticity Gradient Estimate -/

private theorem grad_cutVort_eq {δ : ℝ} (hδ : 0 < δ) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {g : E2 → ℝ} (hg : ContDiffOn ℝ 1 g U) {x : E2}
    (hx : x ∈ closedChannelStrip) :
    ∇ (cutVort δ g) x =
      vertCutoff δ (x 1) • ∇ g x + (g x * deriv (vertCutoff δ) (x 1)) • e₁ := by
  have h1 := (((vertCutoff_contDiff δ).differentiable (by simp) (x 1)).hasDerivAt
    ).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hfd : fderiv ℝ (fun y ↦ vertCutoff δ (y 1) * g y) x =
      vertCutoff δ (x 1) • fderiv ℝ g x +
        g x • (deriv (vertCutoff δ) (x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    (h1.mul (((hg.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hstrip hx))).hasFDerivAt)).fderiv
  rw [show cutVort δ g = fun y ↦ vertCutoff δ (y 1) * g y from
    funext fun _ ↦ cutVort_eq_mul_on_closedChannelStrip hδ g]
  ext j; rcases eq_or_ne j 0 with rfl | hj0
  · simp only [gradient_apply_coord, hfd, add_apply, smul_apply, smul_eq_mul, PiLp.add_apply,
      PiLp.smul_apply, PiLp.proj_apply, PiLp.single_apply, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, e₁]; ring
  · have hj1 : j = 1 := by omega
    subst hj1
    simp only [gradient_apply_coord, hfd, add_apply, smul_apply, smul_eq_mul, PiLp.add_apply,
      PiLp.smul_apply, PiLp.proj_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte, e₁]; ring

private theorem oneD_tail_abs_le {a b : ℝ} {φ φ' : ℝ → ℝ}
    (hφ'_cont : ContinuousOn φ' (Icc a b)) (hderiv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    {M_g : ℝ} (hMg : 0 ≤ M_g) (hbd : ∀ t ∈ Icc a b, |φ' t| ≤ M_g)
    (hzero : φ a = 0 ∨ φ b = 0) {s : ℝ} (hs : s ∈ Icc a b) : |φ s| ≤ (b - a) * M_g := by
  have hbound {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
      |∫ t in u..v, φ' t| ≤ (v - u) * M_g := by
    have hm := (intervalIntegral.abs_integral_le_integral_abs huv).trans
      (intervalIntegral.integral_mono_on huv
        (((hφ'_cont.mono (Set.Icc_subset_Icc hau hvb)).abs).intervalIntegrable_of_Icc huv)
        (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) huv)
        fun t ht ↦ hbd t ⟨hau.trans ht.1, ht.2.trans hvb⟩)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  rcases hzero with ha0 | hb0
  · have hid : φ s = ∫ t in a..s, φ' t := by
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t
        ⟨(Set.uIcc_of_le hs.1 ▸ ht).1, (Set.uIcc_of_le hs.1 ▸ ht).2.trans hs.2⟩)
        ((hφ'_cont.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)]
    exact (hid ▸ hbound le_rfl hs.1 hs.2).trans
      (mul_le_mul_of_nonneg_right (by linarith [hs.2]) hMg)
  · have hid : -φ s = ∫ t in s..b, φ' t := by
      linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ hderiv t
        ⟨hs.1.trans (Set.uIcc_of_le hs.2 ▸ ht).1, (Set.uIcc_of_le hs.2 ▸ ht).2⟩)
        ((hφ'_cont.mono (Set.Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc hs.2)]
    rw [← abs_neg, hid]
    exact (hbound hs.1 hs.2 le_rfl).trans (mul_le_mul_of_nonneg_right (by linarith [hs.1]) hMg)

private theorem cutoff_tail_integral_le {L δ C_cut M_g : ℝ} (hL : 0 < L)
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ)) (hMg : 0 ≤ M_g)
    (hC_cut : ∀ y : ℝ, |deriv (vertCutoff δ) y| ≤ C_cut / δ) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {g : E2 → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (hg_bdry : ∀ x₁ : ℝ, g (pt2 x₁ 1) = 0 ∧ g (pt2 x₁ (-1)) = 0)
    (hg_bd : ∀ x₁ ∈ Icc 0 (2 * Real.pi * L), ∀ s ∈ Icc (-1 : ℝ) 1,
      |fderiv ℝ g (pt2 x₁ s) e₁| ≤ M_g) :
    cellInt L (fun z ↦ (g z * deriv (vertCutoff δ) (z 1)) ^ 2) ≤
      (2 * Real.pi * L) * (2 * δ * (C_cut * M_g) ^ 2) := by
  have hδ_pos := hδ.1; have hδ_half := hδ.2
  have hg_fd := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have hC_nn : 0 ≤ C_cut :=
    (div_nonneg_iff.1 ((abs_nonneg _).trans (hC_cut 0))).elim (·.1) (fun h ↦ by linarith)
  have hc_lhs : ContinuousOn (fun z ↦ (g z * deriv (vertCutoff δ) (z 1)) ^ 2)
      closedChannelStrip := ((hg.continuousOn.mono hstrip).mul
    (((vertCutoff_contDiff δ).continuous_deriv (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).continuousOn).pow 2
  have hi_lhs := intervalIntegrable_iterated_of_continuousOn hL.le hc_lhs
  simp only [pt2_apply_one] at hi_lhs
  have h_pt_x1 (x₁ : ℝ) (hx₁ : x₁ ∈ Icc 0 (2 * Real.pi * L)) :
      (∫ x₂ in (-1 : ℝ)..1, (g (pt2 x₁ x₂) * deriv (vertCutoff δ) x₂) ^ 2) ≤
        2 * δ * (C_cut * M_g) ^ 2 := by
    let φ : ℝ → ℝ := fun s ↦ g (pt2 x₁ s); let φ' : ℝ → ℝ := fun s ↦ fderiv ℝ g (pt2 x₁ s) e₁
    have hφ_deriv (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : HasDerivAt φ (φ' s) s :=
      (((hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hstrip
        (mem_closedChannelStrip_iff.2 (by simpa using hs))))).hasFDerivAt).comp_hasDerivAt s
        (hasDerivAt_pt2_right x₁ s)
    have hφ'_cont : ContinuousOn φ' (Icc (-1 : ℝ) 1) :=
      (hg_fd.clm_apply (continuousOn_const (c := e₁))).comp (contDiff_pt2_uncurry.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn fun _ hs ↦
        hstrip (mem_closedChannelStrip_iff.2 (by simpa using hs))
    have hi_sub (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :=
      (hi_lhs.1 x₁ (Set.Icc_subset_uIcc hx₁)).mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨ha, hab.trans hb⟩)) (Set.mem_uIcc.2 (Or.inl ⟨ha.trans hab, hb⟩)))
    have hmid : (∫ s in (-(1 - δ))..(1 - δ), (φ s * deriv (vertCutoff δ) s) ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith : -(1 - δ) ≤ 1 - δ),
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      have hev : vertCutoff δ =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds
          (abs_lt.2 hs)) fun y hy ↦ vertCutoff_one_of_abs_le hδ_pos (le_of_lt hy)
      rw [hev.deriv_eq, deriv_const, mul_zero, sq, mul_zero]
    have h_pt_bd (a b : ℝ) (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hlen : b - a ≤ δ)
        (hz : φ a = 0 ∨ φ b = 0) :
        (∫ s in a..b, (φ s * deriv (vertCutoff δ) s) ^ 2) ≤ δ * (C_cut * M_g) ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hab (hi_sub a b ha hab hb)
        (continuousOn_const.intervalIntegrable_of_Icc hab) fun s hs ↦ by
          have h1 := (oneD_tail_abs_le (hφ'_cont.mono (Set.Icc_subset_Icc ha hb))
            (fun t ht ↦ hφ_deriv t ⟨ha.trans ht.1, ht.2.trans hb⟩) hMg
            (fun t ht ↦ hg_bd x₁ hx₁ t ⟨ha.trans ht.1, ht.2.trans hb⟩) hz hs).trans
            (mul_le_mul_of_nonneg_right hlen hMg)
          have h2 : (δ * M_g) * (C_cut / δ) = C_cut * M_g := by field_simp [hδ_pos.ne']
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 ((abs_mul _ _).trans_le
            ((mul_le_mul h1 (hC_cut s) (abs_nonneg _) (by positivity)).trans_eq h2))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm.trans (mul_le_mul_of_nonneg_right hlen (sq_nonneg (C_cut * M_g)))
    linarith [intervalIntegral.integral_add_adjacent_intervals
        (hi_sub (-1) (1 - δ) le_rfl (by linarith) (by linarith))
        (hi_sub (1 - δ) 1 (by linarith) (by linarith) le_rfl),
      intervalIntegral.integral_add_adjacent_intervals
        (hi_sub (-1) (-(1 - δ)) le_rfl (by linarith) (by linarith))
        (hi_sub (-(1 - δ)) (1 - δ) (by linarith) (by linarith) (by linarith)),
      h_pt_bd (1 - δ) 1 (by linarith) (by linarith) le_rfl (by linarith) (Or.inr (hg_bdry x₁).1),
      h_pt_bd (-1) (-(1 - δ)) le_rfl (by linarith) (by linarith) (by linarith)
        (Or.inl (hg_bdry x₁).2)]
  dsimp [cellInt]; simp_rw [pt2_apply_one]
  have hm_out := intervalIntegral.integral_mono_on (by positivity) hi_lhs.2
    (continuousOn_const.intervalIntegrable_of_Icc (by positivity)) h_pt_x1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm_out
  exact hm_out.trans_eq (by ring)

private theorem tendsto_cutoff_tail_sq_zero {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {g : E2 → ℝ} (hg : ContDiffOn ℝ 1 g U)
    (hg_bdry : ∀ x₁ : ℝ, g (pt2 x₁ 1) = 0 ∧ g (pt2 x₁ (-1)) = 0) :
    Tendsto (fun k : ℕ ↦ cellInt L (fun z ↦
      (g z * deriv (vertCutoff (1 / ((k : ℝ) + 4))) (z 1)) ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C_cut, _, hC_cut⟩ := exists_bound_deriv_vertCutoff
  obtain ⟨M_g, hMg_nn, hMg_bd⟩ := exists_bound_on_compact_cell (L := L)
    (((hg.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := e₁))).mono hstrip)
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
  have hδ_mem (k : ℕ) : δseq k ∈ Ioo (0 : ℝ) (1 / 2 : ℝ) := ⟨by dsimp [δseq]; positivity, by
    dsimp [δseq]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
  have hmul := (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add
    tendsto_const_nhds) : Tendsto δseq atTop (𝓝 0)).const_mul
    ((2 * Real.pi * L) * (2 * (C_cut * M_g) ^ 2))
  simp only [mul_zero] at hmul
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmul.congr fun k ↦ by ring)
    (fun k ↦ cell_l2_sq_nonneg hL.le (fun z ↦ g z * deriv (vertCutoff (δseq k)) (z 1)))
    (fun k ↦ cutoff_tail_integral_le hL (hδ_mem k) hMg_nn (hC_cut (δseq k) (hδ_mem k))
      hU hstrip hg hg_bdry hMg_bd)

private theorem cell_sqrt_add_le {L : ℝ} (hL : 0 ≤ L) {u v : E2 → E2}
    (hu : ContinuousOn u closedChannelStrip) (hv : ContinuousOn v closedChannelStrip) :
    Real.sqrt (cellInt L (fun x ↦ ‖u x + v x‖ ^ 2)) ≤
      Real.sqrt (cellInt L (fun x ↦ ‖u x‖ ^ 2)) + Real.sqrt (cellInt L (fun x ↦ ‖v x‖ ^ 2)) := by
  set A := cellInt L (fun x ↦ ‖u x‖ ^ 2); set B := cellInt L (fun x ↦ ‖v x‖ ^ 2)
  have hcs := cell_cauchy_schwarz hL hu.norm hv.norm
  have hc_u2 : ContinuousOn (fun x ↦ ‖u x‖ ^ 2) closedChannelStrip := hu.norm.pow 2
  have hc_v2 : ContinuousOn (fun x ↦ ‖v x‖ ^ 2) closedChannelStrip := hv.norm.pow 2
  have hc_mid : ContinuousOn (fun x ↦ 2 * |‖u x‖ * ‖v x‖|) closedChannelStrip :=
    continuousOn_const.mul (hu.norm.mul hv.norm).abs
  have hc_um : ContinuousOn (fun x ↦ ‖u x‖ ^ 2 + 2 * |‖u x‖ * ‖v x‖|) closedChannelStrip :=
    hc_u2.add hc_mid
  have hc_rhs : ContinuousOn (fun x ↦ (‖u x‖ ^ 2 + 2 * |‖u x‖ * ‖v x‖|) + ‖v x‖ ^ 2)
      closedChannelStrip := hc_um.add hc_v2
  have hc_uv : ContinuousOn (fun x ↦ ‖u x + v x‖ ^ 2) closedChannelStrip :=
    (hu.add hv).norm.pow 2
  have hmono := cell_mono_on hL hc_uv hc_rhs fun x _ ↦ by
    rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    linarith [(sq_le_sq₀ (norm_nonneg _) (by positivity)).2 (norm_add_le (u x) (v x))]
  rw [cell_integral_add hL hc_um hc_v2, cell_integral_add hL hc_u2 hc_mid,
    cell_integral_const_mul] at hmono
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ ≤ A + 2 * (Real.sqrt A * Real.sqrt B) + B := by linarith
    _ = (Real.sqrt A + Real.sqrt B) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (cell_l2_sq_nonneg hL (‖u ·‖)),
          Real.sq_sqrt (cell_l2_sq_nonneg hL (‖v ·‖))]; ring

private theorem tendsto_vertCutoff_inner_mul {L : ℝ} (hL : 0 < L) {u v : E2 → E2}
    (hu : ContinuousOn u closedChannelStrip) (hv : ContinuousOn v closedChannelStrip) :
    Tendsto (fun k : ℕ ↦ cellInt L (fun x ↦ vertCutoff (1 / ((k : ℝ) + 4)) (x 1) * ⟪u x, v x⟫_ℝ))
      atTop (𝓝 (cellInt L (fun x ↦ ⟪u x, v x⟫_ℝ))) := by
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
  let G0 : E2 → ℝ := fun z ↦ ⟪u z, v z⟫_ℝ
  let Gk : ℕ → E2 → ℝ := fun k z ↦ vertCutoff (δseq k) (z 1) * G0 z
  have hG0_cont : ContinuousOn G0 closedChannelStrip := hu.inner hv
  have hGk_cont (k : ℕ) : ContinuousOn (Gk k) closedChannelStrip :=
    ((vertCutoff_contDiff (δseq k)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).continuousOn.mul hG0_cont
  have ht := tendsto_integral_of_dominated_convergence (fun z ↦ |G0 z|)
    (fun k ↦ ((hGk_cont k).mono (periodicCell_subset_closedChannelStrip L)).aestronglyMeasurable
      (periodicCell L).isOpen.measurableSet) (integrableOn_periodicCell_of_continuousOn L
      hG0_cont.abs) (fun k ↦ Filter.Eventually.of_forall fun z ↦ by
      have hvc := vertCutoff_mem_Icc (δseq k) (z 1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hvc.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hvc.2)
    ((ae_restrict_mem (periodicCell L).isOpen.measurableSet).mono fun z hz ↦ by
      rw [SetLike.mem_coe, mem_channelSlice_iff] at hz
      have hδ_tend : Tendsto δseq atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine (tendsto_const_nhds (x := G0 z)).congr'
        ((hδ_tend.eventually (Iio_mem_nhds (sub_pos.2 (abs_lt.2 hz.2.2)))).mono fun k hk ↦ ?_)
      have hδk : 0 < δseq k := by dsimp [δseq]; positivity
      have hzk : |z 1| ≤ 1 - δseq k := by linarith [hk]
      simp only [Gk, vertCutoff_one_of_abs_le hδk hzk, one_mul])
  simp_rw [cell_setIntegral_eq hL.le (hGk_cont _), cell_setIntegral_eq hL.le hG0_cont] at ht
  dsimp only [δseq, Gk, G0] at ht
  exact ht

private theorem vorticity_sub_bdryLift_pairing_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ)
    {U : Set E2} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} {r : E2 → ℝ}
    (hw : ContDiffOn ℝ 2 w U) (hr : ContDiffOn ℝ 1 r U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (hbc : IsNavierSlipVelocity L μ Ξ w) (hr_per : IsHorizPeriodic L r) :
    μ * cellInt L (fun x ↦ ⟪∇ (vorticity w) x, ∇ (vorticity w - bdryLift μ Ξ w) x⟫_ℝ) ≤
      cellL2Norm L (fun x ↦ ∇ r x - μ • Δ w x) *
        Real.sqrt (cellInt L (fun x ↦ ‖∇ (vorticity w - bdryLift μ Ξ w) x‖ ^ 2)) := by
  let vort := vorticity w; let vortTilde := vort - bdryLift μ Ξ w
  let f : E2 → E2 := fun x ↦ ∇ r x - μ • Δ w x
  have hw_per := (isNavierSlipVelocity_iff.1 hbc).1
  have hv_cd : ContDiffOn ℝ 1 vort U := contDiffOn_vorticity hU hw
  have hvt_cd : ContDiffOn ℝ 1 vortTilde U :=
    hv_cd.sub (((contDiff_bdryLift μ Ξ hstrip hw).contDiffOn (s := U)).of_le one_le_two)
  have hvt_per : IsHorizPeriodic L vortTilde := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
    simp only [vortTilde, vort, vorticity, bdryLift, Pi.sub_apply, pt2_apply_zero, pt2_apply_one,
      isHorizPeriodic_iff.1 hw_per.fderiv x₁ x₂, isHorizPeriodic_iff.1 hw_per x₁ 1,
      isHorizPeriodic_iff.1 hw_per x₁ (-1)]
  let δseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
  have hδ_pos (k : ℕ) : 0 < δseq k := by dsimp [δseq]; positivity
  let Rseq : ℕ → E2 → E2 := fun k x ↦ (vortTilde x * deriv (vertCutoff (δseq k)) (x 1)) • e₁
  have hR_cont (k : ℕ) : ContinuousOn (Rseq k) closedChannelStrip :=
    ((hvt_cd.continuousOn.mono hstrip).mul (((vertCutoff_contDiff (δseq k)).continuous_deriv
      (by simp)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).continuousOn).smul
      continuousOn_const
  have hR_norm_tend :
      Tendsto (fun k : ℕ ↦ Real.sqrt (cellInt L (fun x ↦ ‖Rseq k x‖ ^ 2))) atTop (𝓝 0) := by
    simp_rw [show ∀ k x, ‖Rseq k x‖ ^ 2 = (vortTilde x * deriv (vertCutoff (δseq k)) (x 1)) ^ 2
      from fun k x ↦ by
        simp only [Rseq, norm_smul, Real.norm_eq_abs, PiLp.norm_single, mul_pow, sq_abs, one_pow,
          mul_one]]
    simpa only [δseq, Real.sqrt_zero] using (tendsto_cutoff_tail_sq_zero hL hU hstrip hvt_cd
      (vorticity_sub_bdryLift_bdry_zero hμ Ξ hU hstrip hw hbc)).sqrt
  have hv_g : ContinuousOn (∇ vort) closedChannelStrip :=
    (continuousOn_grad_of_contDiffOn hU hv_cd).mono hstrip
  have hvt_g : ContinuousOn (∇ vortTilde) closedChannelStrip :=
    (continuousOn_grad_of_contDiffOn hU hvt_cd).mono hstrip
  have h_rem_tend :
      Tendsto (fun k ↦ cellInt L (fun x ↦ ⟪∇ vort x, Rseq k x⟫_ℝ)) atTop (𝓝 0) := by
    let B := Real.sqrt (cellInt L (fun x ↦ ‖∇ vort x‖ ^ 2))
    have hbd (k : ℕ) := cell_inner_le_sqrt_mul_sqrt hL.le hv_g (hR_cont k)
    have hneg : Tendsto (fun k ↦ -(B * Real.sqrt (cellInt L (fun x ↦ ‖Rseq k x‖ ^ 2))))
        atTop (𝓝 0) := by simpa only [mul_zero, neg_zero] using (hR_norm_tend.const_mul B).neg
    have hpos : Tendsto (fun k ↦ B * Real.sqrt (cellInt L (fun x ↦ ‖Rseq k x‖ ^ 2)))
        atTop (𝓝 0) := by simpa only [mul_zero] using hR_norm_tend.const_mul B
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hpos
      (fun k ↦ (abs_le.1 (hbd k)).1) (fun k ↦ (abs_le.1 (hbd k)).2)
  have h_lhs_eq (k : ℕ) : cellInt L (fun x ↦ ⟪∇ vort x, ∇ (cutVort (δseq k) vortTilde) x⟫_ℝ) =
      cellInt L (fun x ↦ vertCutoff (δseq k) (x 1) * ⟪∇ vort x, ∇ vortTilde x⟫_ℝ) +
        cellInt L (fun x ↦ ⟪∇ vort x, Rseq k x⟫_ℝ) := by
    have hc1 : ContinuousOn (fun x ↦ vertCutoff (δseq k) (x 1) * ⟪∇ vort x, ∇ vortTilde x⟫_ℝ)
        closedChannelStrip := ((vertCutoff_contDiff (δseq k)).continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).continuousOn.mul (hv_g.inner hvt_g)
    rw [← cell_integral_add hL.le hc1 (hv_g.inner (hR_cont k))]
    exact cell_congr fun x hx ↦ by
      rw [grad_cutVort_eq (hδ_pos k) hU hstrip hvt_cd hx, inner_add_right, inner_smul_right]
  have h_rhs_le (k : ℕ) :
      Real.sqrt (cellInt L (fun x ↦ ‖∇ (cutVort (δseq k) vortTilde) x‖ ^ 2)) ≤
        Real.sqrt (cellInt L (fun x ↦ ‖∇ vortTilde x‖ ^ 2)) +
          Real.sqrt (cellInt L (fun x ↦ ‖Rseq k x‖ ^ 2)) := by
    let Vseq : E2 → E2 := fun z ↦ vertCutoff (δseq k) (z 1) • ∇ vortTilde z
    have hV_cont : ContinuousOn Vseq closedChannelStrip :=
      ((vertCutoff_contDiff (δseq k)).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).continuousOn.smul hvt_g
    have hV_norm : ContinuousOn (fun z ↦ ‖Vseq z‖ ^ 2) closedChannelStrip := hV_cont.norm.pow 2
    have hvt_norm : ContinuousOn (fun z ↦ ‖∇ vortTilde z‖ ^ 2) closedChannelStrip :=
      hvt_g.norm.pow 2
    have hV_le : cellInt L (fun z ↦ ‖Vseq z‖ ^ 2) ≤
        cellInt L (fun z ↦ ‖∇ vortTilde z‖ ^ 2) := by
      refine cell_mono_on hL.le hV_norm hvt_norm fun z _ ↦ ?_
      have hvc := vertCutoff_mem_Icc (δseq k) (z 1)
      simp only [Vseq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _)
        ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith [hvc.1], hvc.2⟩))
    rw [cell_congr fun x hx ↦ by rw [grad_cutVort_eq (hδ_pos k) hU hstrip hvt_cd hx]]
    exact (cell_sqrt_add_le hL.le hV_cont (hR_cont k)).trans
      (add_le_add (Real.sqrt_le_sqrt hV_le) le_rfl)
  have h_lhs_tend : Tendsto (fun k : ℕ ↦ μ * cellInt L (fun x ↦
        ⟪∇ vort x, ∇ (cutVort (δseq k) vortTilde) x⟫_ℝ))
      atTop (𝓝 (μ * cellInt L (fun x ↦ ⟪∇ vort x, ∇ vortTilde x⟫_ℝ))) := by
    simp_rw [h_lhs_eq]; dsimp only [δseq]
    simpa only [add_zero] using
      ((tendsto_vertCutoff_inner_mul hL hv_g hvt_g).add h_rem_tend).const_mul μ
  have h_rhs_tend : Tendsto (fun k : ℕ ↦ cellL2Norm L f *
        (Real.sqrt (cellInt L (fun x ↦ ‖∇ vortTilde x‖ ^ 2)) +
          Real.sqrt (cellInt L (fun x ↦ ‖Rseq k x‖ ^ 2))))
      atTop (𝓝 (cellL2Norm L f * Real.sqrt (cellInt L (fun x ↦ ‖∇ vortTilde x‖ ^ 2)))) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hR_norm_tend).const_mul (cellL2Norm L f)
  exact le_of_tendsto_of_tendsto h_lhs_tend h_rhs_tend (Filter.Eventually.of_forall fun k ↦
    (cutVort_pairing_le hL hU hstrip hw hr hdiv hr_per hvt_cd hvt_per (hδ_pos k)).trans
      (mul_le_mul_of_nonneg_left (h_rhs_le k) (cellL2Norm_nonneg _ _)))

private theorem real_mul_le_weighted_sq {c a b : ℝ} (hc : 0 < c) :
    a * b ≤ (c / 2) * a ^ 2 + (1 / (2 * c)) * b ^ 2 := by
  have hid : (c * a - b) ^ 2 / (2 * c) = (c / 2) * a ^ 2 - a * b + (1 / (2 * c)) * b ^ 2 := by
    field_simp [hc.ne']; ring
  linarith [div_nonneg (sq_nonneg (c * a - b)) (by positivity : 0 ≤ 2 * c)]

/-- **Stokes–Navier-Slip Vorticity Gradient Estimate.** For every $\mu > 0$ and
$\Xi \in \mathbb{R}^2$, there exists $C_3 > 0$ depending only on $\mu$ and $\Xi$ such that for
every $L > 0$, every horizontally $2\pi L$-periodic divergence-free velocity field $w \in C^2(U)$
and
pressure $r \in C^1(U)$ satisfying the Navier-slip boundary conditions obeys the period-cell $L^2$
bound on the gradient of the scalar vorticity $\omega = \partial_1 w_2 - \partial_2 w_1$. -/
theorem stokes_navierSlip_vorticity_grad_le {μ : ℝ} (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ {L : ℝ}, 0 < L →
      ∀ {U : Set (EuclideanSpace ℝ (Fin 2))}
        {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {r : EuclideanSpace ℝ (Fin 2) → ℝ},
        IsOpen U → closedChannelStrip ⊆ U →
        ContDiffOn ℝ 2 w U → ContDiffOn ℝ 1 r U →
        IsClassicalDivergenceFreeOn channelStrip w →
        IsNavierSlipVelocity L μ Ξ w →
        IsHorizPeriodic L r →
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ‖∇ (fun x ↦ (fderiv ℝ w x (EuclideanSpace.single 0 1)) 1 -
            (fderiv ℝ w x (EuclideanSpace.single 1 1)) 0) (pt2 x₁ x₂)‖ ^ 2) ≤
          C₃ * (cellL2NormSq L (fun x ↦ ∇ r x - μ • Δ w x) + cellL2NormSq L w) := by
  obtain ⟨C₁, _, hgrad⟩ := stokes_navierSlip_grad_sq_le hμ Ξ
  obtain ⟨C₂, _, hhor⟩ := stokes_navierSlip_horiz_second_deriv_le hμ Ξ
  let K_b : ℝ := ((Ξ.1 / μ) ^ 2 + (Ξ.2 / μ) ^ 2) * (4 * (C₂ + 5 * C₁) + (C₁ + 5))
  let C₃ : ℝ := (2 / μ) * ((1 / μ + 1 / 2) + (μ + 1 / 2) * K_b) + 1
  refine ⟨C₃, by dsimp [C₃, K_b]; positivity,
    fun {L} hL {U w r} hU hstrip hw hr hdiv hbc hr_per ↦ ?_⟩
  let f : E2 → E2 := fun x ↦ ∇ r x - μ • Δ w x
  let vort := vorticity w; let b := bdryLift μ Ξ w; let vortTilde := vort - b
  have hv_cd := contDiffOn_vorticity hU hw
  have hb_cd := ((contDiff_bdryLift μ Ξ hstrip hw).contDiffOn (s := U)).of_le one_le_two
  have hv_g := (continuousOn_grad_of_contDiffOn hU hv_cd).mono hstrip
  have hb_g := (continuousOn_grad_of_contDiffOn hU hb_cd).mono hstrip
  have hpair := vorticity_sub_bdryLift_pairing_le hL hμ Ξ hU hstrip hw hr hdiv hbc hr_per
  have hb_grad := bdryLift_grad_sq_le hL Ξ hU hstrip hw (hgrad hL hU hstrip hw hr hdiv hbc hr_per)
    (hhor hL hU hstrip hw hr hdiv hbc hr_per)
  set I_ω := cellInt L (fun x ↦ ‖∇ vort x‖ ^ 2); set I_b := cellInt L (fun x ↦ ‖∇ b x‖ ^ 2)
  set I_t := cellInt L (fun x ↦ ‖∇ vortTilde x‖ ^ 2)
  set I_f := cellL2NormSq L f; set I_w := cellL2NormSq L w
  have hIω_nn := cell_l2_sq_nonneg hL.le (‖∇ vort ·‖)
  have hIb_nn := cell_l2_sq_nonneg hL.le (‖∇ b ·‖)
  have hIf_nn := cellL2NormSq_nonneg hL.le f; have hIw_nn := cellL2NormSq_nonneg hL.le w
  have h_grad_sub (x : E2) (hx : x ∈ closedChannelStrip) : ∇ vortTilde x = ∇ vort x - ∇ b x := by
    have hfd := (((hv_cd.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hstrip hx))).hasFDerivAt.sub ((hb_cd.differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds (hstrip hx))).hasFDerivAt).fderiv
    ext j
    rw [PiLp.sub_apply, gradient_apply_coord, gradient_apply_coord, gradient_apply_coord,
      show vortTilde = vort - b from rfl, hfd, sub_apply]
  have h_split_inn : cellInt L (fun x ↦ ⟪∇ vort x, ∇ vortTilde x⟫_ℝ) =
      I_ω - cellInt L (fun x ↦ ⟪∇ vort x, ∇ b x⟫_ℝ) := by
    dsimp only [I_ω, vort, b]
    rw [show (cellInt L fun x ↦ ‖∇ (vorticity w) x‖ ^ 2) =
        cellInt L (fun x ↦ ⟪∇ (vorticity w) x, ∇ (vorticity w) x⟫_ℝ) from
      cell_congr fun x _ ↦ (real_inner_self_eq_norm_sq _).symm,
      ← cell_integral_sub hL.le (hv_g.inner hv_g) (hv_g.inner hb_g)]
    exact cell_congr fun x hx ↦ by
      rw [h_grad_sub x hx, inner_sub_right]
  have h_inn_bd := (le_abs_self _).trans (cell_inner_le_sqrt_mul_sqrt hL.le hv_g hb_g)
  have h_sqrt_t : Real.sqrt I_t ≤ Real.sqrt I_ω + Real.sqrt I_b := by
    rw [show I_t = cellInt L (fun x ↦ ‖∇ vort x + (-∇ b x)‖ ^ 2) from
      cell_congr fun x hx ↦ by rw [h_grad_sub x hx, sub_eq_add_neg]]
    exact (cell_sqrt_add_le hL.le hv_g hb_g.neg).trans_eq (by
      dsimp only [I_ω, I_b, vort, b]; simp only [Pi.neg_apply, norm_neg])
  rw [h_split_inn, cellL2Norm_apply] at hpair
  have h_am1 := mul_le_mul_of_nonneg_left (real_mul_le_weighted_sq (c := (1 / 2 : ℝ))
    (a := Real.sqrt I_ω) (b := Real.sqrt I_b) (by norm_num)) hμ.le
  have h_am2 := real_mul_le_weighted_sq (c := μ / 2) (a := Real.sqrt I_ω) (b := Real.sqrt I_f)
    (by positivity)
  have h_am3 := real_mul_le_weighted_sq (c := (1 : ℝ)) (a := Real.sqrt I_f) (b := Real.sqrt I_b)
    zero_lt_one
  rw [Real.sq_sqrt hIω_nn, Real.sq_sqrt hIb_nn] at h_am1
  rw [Real.sq_sqrt hIω_nn, Real.sq_sqrt hIf_nn] at h_am2
  rw [Real.sq_sqrt hIf_nn, Real.sq_sqrt hIb_nn] at h_am3
  have h_mu_half : (μ / 2) * I_ω ≤ (1 / μ + 1 / 2) * I_f + (μ + 1 / 2) * I_b := by
    have := mul_le_mul_of_nonneg_left h_inn_bd hμ.le
    have := mul_le_mul_of_nonneg_left h_sqrt_t (Real.sqrt_nonneg I_f)
    rw [show 1 / (2 * (μ / 2)) = 1 / μ by field_simp [hμ.ne']] at h_am2; nlinarith
  have h_div_mu : I_ω ≤ (2 / μ) * ((1 / μ + 1 / 2) * I_f + (μ + 1 / 2) * I_b) := by
    have hmul := mul_le_mul_of_nonneg_left h_mu_half (by positivity : 0 ≤ 2 / μ)
    rwa [← mul_assoc, show (2 / μ) * (μ / 2) = 1 by field_simp [hμ.ne'], one_mul] at hmul
  have h_final : I_ω ≤ ((2 / μ) * ((1 / μ + 1 / 2) + (μ + 1 / 2) * K_b)) * (I_f + I_w) :=
    h_div_mu.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hIw_nn) (by positivity))
      (mul_le_mul_of_nonneg_left hb_grad (by positivity))) (by positivity)).trans_eq (by ring))
  exact h_final.trans
    (mul_le_mul_of_nonneg_right (by dsimp [C₃]; linarith) (add_nonneg hIf_nn hIw_nn))

/-! ### Section 5: Full Period-Cell $H^2$ A Priori Regularity -/

private theorem norm_fderiv_real_sq_le (T : E2 →L[ℝ] ℝ) :
    ‖T‖ ^ 2 ≤ (T e₀) ^ 2 + (T e₁) ^ 2 := by
  let S := Real.sqrt ((T e₀) ^ 2 + (T e₁) ^ 2)
  have hle : ‖T‖ ≤ S := ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun v ↦ by
    have hTv : T v = v 0 * T e₀ + v 1 * T e₁ := by
      conv_lhs => rw [show v = v 0 • e₀ + v 1 • e₁ from by ext j; fin_cases j <;> simp]
      simp [smul_eq_mul]
    have hvn : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [Real.norm_eq_abs]; refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 ?_
    simpa only [sq_abs] using show (T v) ^ 2 ≤ (S * ‖v‖) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by positivity), hvn, hTv]
      nlinarith [sq_nonneg (v 0 * T e₁ - v 1 * T e₀)]
  exact ((sq_le_sq₀ (norm_nonneg T) (Real.sqrt_nonneg _)).2 hle).trans_eq
    (Real.sq_sqrt (by positivity))

private theorem norm_iteratedFDeriv_two_real_sq_le {g : E2 → ℝ} (x : E2) :
    ‖iteratedFDeriv ℝ 2 g x‖ ^ 2 ≤ ∑ a : Fin 2, ∑ b : Fin 2,
      (fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) ^ 2 := by
  let M := fderiv ℝ (fderiv ℝ g) x
  let T₀ := (ContinuousLinearMap.apply ℝ ℝ e₀).comp M
  let T₁ := (ContinuousLinearMap.apply ℝ ℝ e₁).comp M
  let Q : ℝ := ∑ a : Fin 2, ∑ b : Fin 2,
    (M (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)) ^ 2
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ_eq : Q = (T₀ e₀) ^ 2 + (T₀ e₁) ^ 2 + ((T₁ e₀) ^ 2 + (T₁ e₁) ^ 2) := by
    simp only [Q, T₀, T₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      Fin.sum_univ_two]; ring
  have hnorm_le : ‖iteratedFDeriv ℝ 2 g x‖ ≤ Real.sqrt Q :=
    ContinuousMultilinearMap.opNorm_le_bound (Real.sqrt_nonneg _) fun m ↦ by
      rw [iteratedFDeriv_two_apply, Fin.prod_univ_two, Real.norm_eq_abs]
      have h3 (v : E2) : (M (m 0) v) ^ 2 ≤ ‖(ContinuousLinearMap.apply ℝ ℝ v).comp M‖ ^ 2 *
          ‖m 0‖ ^ 2 := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
          Real.norm_eq_abs, sq_abs, mul_pow] using (sq_le_sq₀ (abs_nonneg _)
          (by positivity)).2 (((ContinuousLinearMap.apply ℝ ℝ v).comp M).le_opNorm (m 0))
      have h4 : ‖M (m 0)‖ ^ 2 ≤ Q * ‖m 0‖ ^ 2 := by
        have := add_le_add (h3 e₀) (h3 e₁)
        nlinarith [norm_fderiv_real_sq_le (M (m 0)), norm_fderiv_real_sq_le T₀,
          norm_fderiv_real_sq_le T₁, hQ_eq, sq_nonneg ‖m 0‖]
      refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 ?_
      calc |M (m 0) (m 1)| ^ 2 ≤ ‖M (m 0)‖ ^ 2 * ‖m 1‖ ^ 2 := by
            simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
              (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 ((M (m 0)).le_opNorm (m 1))
        _ ≤ (Q * ‖m 0‖ ^ 2) * ‖m 1‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
        _ = (Real.sqrt Q * (‖m 0‖ * ‖m 1‖)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hQ_nn]; ring
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 hnorm_le).trans_eq
    (Real.sq_sqrt hQ_nn)

private theorem secondDeriv_component_eq {U : Set E2} (hU : IsOpen U) {w : E2 → E2}
    (hw : ContDiffOn ℝ 2 w U) (i : Fin 2) {x : E2} (hx : x ∈ U) (a b : Fin 2) :
    fderiv ℝ (fderiv ℝ (fun y ↦ w y i)) x (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) = (fderiv ℝ (fun y ↦
        fderiv ℝ w y (EuclideanSpace.single b 1)) x (EuclideanSpace.single a 1)) i := by
  have hev : (fun y ↦ fderiv ℝ (fun z ↦ w z i) y (EuclideanSpace.single b 1)) =ᶠ[𝓝 x]
      fun y ↦ (fderiv ℝ w y (EuclideanSpace.single b 1)) i :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ DFunLike.congr_fun
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y (((hw.of_le
        one_le_two).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hy)).hasFDerivAt).fderiv _
  have hd_g := (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hw).fderiv_of_isOpen
    hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2) |>.differentiableOn one_ne_zero).differentiableAt
    (hU.mem_nhds hx)
  have hdb := (((hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
    (contDiffOn_const (c := EuclideanSpace.single b 1))).differentiableOn
    one_ne_zero).differentiableAt (hU.mem_nhds hx)
  exact (DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single b 1)).hasFDerivAt.comp x hd_g.hasFDerivAt).fderiv.symm
    (EuclideanSpace.single a 1)).trans ((DFunLike.congr_fun hev.fderiv_eq _).trans
    (DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
      hdb.hasFDerivAt).fderiv _))

private theorem norm_iteratedFDeriv_two_channelStrip_le {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w) (i : Fin 2) {x : E2}
    (hx : x ∈ (channelStrip : Set E2)) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ w y i) x‖ ^ 2 ≤ 4 * (∑ k : Fin 2, ∑ j : Fin 2,
      ((fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x (EuclideanSpace.single j 1)) k) ^ 2) +
        2 * ‖∇ (vorticity w) x‖ ^ 2 := by
  let D (a b : E2) : E2 := fderiv ℝ (fun y ↦ fderiv ℝ w y a) x b
  have hxU := hstrip (channelStrip_subset_closedChannelStrip hx)
  have hcomm_i : D e₁ e₀ i = D e₀ e₁ i := congrArg (· i)
    (TauCeti.fderiv_fderiv_apply_comm (hw.contDiffAt (hU.mem_nhds hxU))
      (by simp : minSmoothness ℝ 2 ≤ 2) e₀ e₁).symm
  have hdiv1 := secondDeriv_div_eq_zero hU hstrip hw hdiv hx e₁
  have hv1 := fderiv_vorticity_apply hU hw hxU e₁
  have hbase := norm_iteratedFDeriv_two_real_sq_le (g := fun y ↦ w y i) x
  have hv_norm : (fderiv ℝ (vorticity w) x e₁) ^ 2 ≤ ‖∇ (vorticity w) x‖ ^ 2 := by
    rw [← gradient_apply_coord x 1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg ((∇ (vorticity w) x) 0)]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    secondDeriv_component_eq hU hw i hxU 0 0, secondDeriv_component_eq hU hw i hxU 0 1,
    secondDeriv_component_eq hU hw i hxU 1 0, secondDeriv_component_eq hU hw i hxU 1 1] at hbase
  change ‖iteratedFDeriv ℝ 2 (fun y ↦ w y i) x‖ ^ 2 ≤
    (D e₀ e₀ i) ^ 2 + (D e₁ e₀ i) ^ 2 + ((D e₀ e₁ i) ^ 2 + (D e₁ e₁ i) ^ 2) at hbase
  simp only [Fin.sum_univ_two]; rcases eq_or_ne i 0 with rfl | hi0
  · have h11_0 : (D e₁ e₁ 0) ^ 2 ≤
        2 * (D e₀ e₁ 1) ^ 2 + 2 * (fderiv ℝ (vorticity w) x e₁) ^ 2 := by
      rw [show D e₁ e₁ 0 = D e₀ e₁ 1 - fderiv ℝ (vorticity w) x e₁ by linarith]
      nlinarith [sq_nonneg (D e₀ e₁ 1 + fderiv ℝ (vorticity w) x e₁)]
    rw [hcomm_i] at hbase; change _ ≤ 4 * ((D e₀ e₀ 0) ^ 2 + (D e₀ e₁ 0) ^ 2 +
      ((D e₀ e₀ 1) ^ 2 + (D e₀ e₁ 1) ^ 2)) + 2 * ‖∇ (vorticity w) x‖ ^ 2
    linarith [sq_nonneg (D e₀ e₀ 0), sq_nonneg (D e₀ e₀ 1),
      sq_nonneg (D e₀ e₁ 0), sq_nonneg (D e₀ e₁ 1)]
  · have hi1 : i = 1 := by omega
    subst hi1
    have h11_1 : (D e₁ e₁ 1) ^ 2 = (D e₀ e₁ 0) ^ 2 := by
      rw [show D e₁ e₁ 1 = -(D e₀ e₁ 0) by linarith, neg_sq]
    rw [hcomm_i, h11_1] at hbase; change _ ≤ 4 * ((D e₀ e₀ 0) ^ 2 + (D e₀ e₁ 0) ^ 2 +
      ((D e₀ e₀ 1) ^ 2 + (D e₀ e₁ 1) ^ 2)) + 2 * ‖∇ (vorticity w) x‖ ^ 2
    linarith [sq_nonneg (D e₀ e₀ 0), sq_nonneg (D e₀ e₀ 1),
      sq_nonneg (D e₀ e₁ 0), sq_nonneg (D e₀ e₁ 1), sq_nonneg ‖∇ (vorticity w) x‖]

private theorem lpNorm_iteratedFDeriv_le_of_pointwise {L : ℝ} (hL : 0 ≤ L) {U : Set E2}
    (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U)
    (i : Fin 2) (u : Wkp volume (periodicCell L) 2 2)
    (hu : (Wkp.value 2 u : E2 → ℝ) =ᵐ[volume.restrict (periodicCell L)] (fun x ↦ w x i))
    {k : ℕ} (hk : k ≤ 2) {B : E2 → ℝ} (hBc : ContinuousOn B closedChannelStrip)
    (hB : ∀ x ∈ (channelStrip : Set E2), ‖iteratedFDeriv ℝ k (fun y ↦ w y i) x‖ ^ 2 ≤ B x) :
    lpNorm (iteratedFDeriv ℝ k (fun x ↦ w x i)) 2 (volume.restrict (periodicCell L)) ≤
      Real.sqrt (cellInt L B) := by
  have hwi : ContDiffOn ℝ 2 (fun x ↦ w x i) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hw
  have hmem := TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 u
    (hwi.mono ((periodicCell_subset_closedChannelStrip L).trans hstrip)) hu k hk
  have hc_it : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ k (fun x ↦ w x i) x‖ ^ 2)
      closedChannelStrip := (((ContinuousOn.continuousOn_iteratedFDeriv hwi hU
    (by exact_mod_cast hk)).mono hstrip).norm.pow 2)
  rw [← MeasureTheory.Lp.norm_eq_lpNorm_of_ae_eq (hmem.coeFn_toLp),
    ← Real.sqrt_sq (norm_nonneg (hmem.toLp (iteratedFDeriv ℝ k (fun x ↦ w x i)))),
    hmem.norm_toLp_sq, cell_setIntegral_eq hL hc_it]
  exact Real.sqrt_le_sqrt (cell_mono_channelStrip hL hc_it hBc hB)

/-- **Stokes–Navier-Slip Full Period-Cell $H^2$ A Priori Regularity.** For every $\mu > 0$ and
$\Xi \in \mathbb{R}^2$, there exists a constant $C_S > 0$ depending only on $\mu$ and $\Xi$ such
that for every $L > 0$, every horizontally $2\pi L$-periodic divergence-free velocity field
$w \in C^2(U)$ and pressure $r \in C^1(U)$ satisfying the Navier-slip boundary conditions obeys the
full period-cell $H^2$ a priori estimate
$\|w\|_{H^2(\Omega_L)} \le C_S (\|\nabla r - \mu \Delta w\|_{L^2(\Omega_L)} +
\|w\|_{L^2(\Omega_L)})$. -/
theorem stokes_navierSlip_h2_apriori {μ : ℝ} (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ {L : ℝ}, 0 < L →
      ∀ {U : Set (EuclideanSpace ℝ (Fin 2))}
        {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {r : EuclideanSpace ℝ (Fin 2) → ℝ},
        IsOpen U → closedChannelStrip ⊆ U →
        ContDiffOn ℝ 2 w U → ContDiffOn ℝ 1 r U →
        IsClassicalDivergenceFreeOn channelStrip w →
        IsNavierSlipVelocity L μ Ξ w →
        IsHorizPeriodic L r →
        cellH2Norm L w ≤
          C_S * (cellL2Norm L (fun x ↦ ∇ r x - μ • Δ w x) + cellL2Norm L w) := by
  obtain ⟨C₁, hC₁, hgrad⟩ := stokes_navierSlip_grad_sq_le hμ Ξ
  obtain ⟨C₂, _, hhor⟩ := stokes_navierSlip_horiz_second_deriv_le hμ Ξ
  obtain ⟨C₃, _, hvort⟩ := stokes_navierSlip_vorticity_grad_le hμ Ξ
  let C_S : ℝ := 1 + Real.sqrt C₁ + Real.sqrt (4 * C₂ + 2 * C₃)
  have hC_S : 0 < C_S := by dsimp [C_S]; positivity
  refine ⟨C_S, hC_S, fun {L} hL {U w r} hU hstrip hw hr hdiv hbc hr_per ↦ ?_⟩
  have hv := isInChannelH2_of_contDiffOn hU hstrip hw; rw [cellH2Norm_of_isInChannelH2 L hv]
  let f : E2 → E2 := fun x ↦ ∇ r x - μ • Δ w x; set E := cellL2NormSq L f + cellL2NormSq L w
  have hE_le : Real.sqrt E ≤ cellL2Norm L f + cellL2Norm L w := by
    rw [cellL2Norm_apply, cellL2Norm_apply]; refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (cellL2NormSq_nonneg hL.le f),
      Real.sq_sqrt (cellL2NormSq_nonneg hL.le w)]
    linarith [mul_nonneg (Real.sqrt_nonneg (cellL2NormSq L f))
      (Real.sqrt_nonneg (cellL2NormSq L w))]
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_S.le
    (add_nonneg (cellL2Norm_nonneg _ _) (cellL2Norm_nonneg _ _)))]
  intro i; let vc := cellH2Vec L hv i
  have hu_ae : (Wkp.value 2 vc : E2 → ℝ) =ᵐ[volume.restrict (periodicCell L)] fun x ↦ w x i := by
    dsimp [vc]; rw [cellH2Vec_apply]
    exact value_sliceWkp_ae (isInChannelH2_iff.1 hv i) 0 (2 * Real.pi * L)
  have hwi_cd : ContDiffOn ℝ 2 (fun x ↦ w x i) U :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hw
  have hsum := TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 vc
    (hwi_cd.mono ((periodicCell_subset_closedChannelStrip L).trans hstrip)) hu_ae
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have h0_le : lpNorm (iteratedFDeriv ℝ 0 (fun x ↦ w x i)) 2
      (volume.restrict (periodicCell L)) ≤ Real.sqrt E := by
    have hc0 : ContinuousOn (fun x ↦ ‖w x‖ ^ 2) closedChannelStrip :=
      (hw.continuousOn.mono hstrip).norm.pow 2
    have hpt := lpNorm_iteratedFDeriv_le_of_pointwise hL.le hU hstrip hw i vc hu_ae (k := 0)
      (by decide) hc0 fun x _ ↦ by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs]
        simpa [Real.norm_eq_abs, sq_abs] using
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (PiLp.norm_apply_le (w x) i)
    rw [show cellInt L (fun x ↦ ‖w x‖ ^ 2) = cellL2NormSq L w from
      (cellL2NormSq_apply L w).symm] at hpt
    exact hpt.trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left (cellL2NormSq_nonneg hL.le f)))
  have h1_le : lpNorm (iteratedFDeriv ℝ 1 (fun x ↦ w x i)) 2
      (volume.restrict (periodicCell L)) ≤ Real.sqrt C₁ * Real.sqrt E := by
    have hw_fd := (hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).continuousOn
    have hpt := lpNorm_iteratedFDeriv_le_of_pointwise hL.le hU hstrip hw i vc hu_ae (k := 1)
      (by decide) (continuousOn_sum_fderiv_sq_of_continuousOn hstrip hw_fd) fun x hx ↦ by
        rw [norm_iteratedFDeriv_one]
        have hn := norm_fderiv_real_sq_le (fderiv ℝ (fun y ↦ w y i) x)
        have hfd_comp := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (((hw.of_le
          one_le_two).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hstrip
          (channelStrip_subset_closedChannelStrip hx)))).hasFDerivAt).fderiv
        rw [show (fun y ↦ w y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ w from rfl,
          hfd_comp] at hn ⊢
        simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at hn ⊢
        refine hn.trans ?_; rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only [e₀, e₁] at hn ⊢
        rcases eq_or_ne i 0 with hi | hi
        · rw [hi]; linarith [sq_nonneg ((fderiv ℝ w x (EuclideanSpace.single 0 1)) 1),
            sq_nonneg ((fderiv ℝ w x (EuclideanSpace.single 1 1)) 1)]
        · have hi1 : i = 1 := by omega
          rw [hi1]; linarith [sq_nonneg ((fderiv ℝ w x (EuclideanSpace.single 0 1)) 0),
            sq_nonneg ((fderiv ℝ w x (EuclideanSpace.single 1 1)) 0)]
    exact hpt.trans ((Real.sqrt_le_sqrt (hgrad hL hU hstrip hw hr hdiv hbc hr_per)).trans_eq
      (Real.sqrt_mul hC₁.le E))
  let B20 : E2 → ℝ := fun x ↦ ∑ k : Fin 2, ∑ j : Fin 2,
    ((fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x (EuclideanSpace.single j 1)) k) ^ 2
  let B2v : E2 → ℝ := fun x ↦ ‖∇ (vorticity w) x‖ ^ 2
  have hB20 : ContinuousOn B20 closedChannelStrip := continuousOn_sum_fderiv_sq_of_continuousOn
    hstrip (((hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
      (contDiffOn_const (c := e₀))).continuousOn_fderiv_of_isOpen hU le_rfl)
  have hB2v : ContinuousOn B2v closedChannelStrip :=
    ((continuousOn_grad_of_contDiffOn hU (contDiffOn_vorticity hU hw)).mono hstrip).norm.pow 2
  have h4B20 : ContinuousOn (fun x ↦ 4 * B20 x) closedChannelStrip := continuousOn_const.mul hB20
  have h2B2v : ContinuousOn (fun x ↦ 2 * B2v x) closedChannelStrip := continuousOn_const.mul hB2v
  have h42 : ContinuousOn (fun x ↦ 4 * B20 x + 2 * B2v x) closedChannelStrip := h4B20.add h2B2v
  have h2_le : lpNorm (iteratedFDeriv ℝ 2 (fun x ↦ w x i)) 2
      (volume.restrict (periodicCell L)) ≤ Real.sqrt (4 * C₂ + 2 * C₃) * Real.sqrt E := by
    have hpt := lpNorm_iteratedFDeriv_le_of_pointwise hL.le hU hstrip hw i vc hu_ae (k := 2)
      le_rfl h42 fun _ hx ↦ norm_iteratedFDeriv_two_channelStrip_le hU hstrip hw hdiv i hx
    rw [cell_integral_add hL.le h4B20 h2B2v, cell_integral_const_mul,
      cell_integral_const_mul] at hpt
    have h23_le : 4 * cellInt L B20 + 2 * cellInt L B2v ≤ (4 * C₂ + 2 * C₃) * E := by
      have hhor_bd : cellInt L B20 ≤ C₂ * E := by
        dsimp only [B20, cellInt, e₀, E, f]; exact hhor hL hU hstrip hw hr hdiv hbc hr_per
      have hvort_bd : cellInt L B2v ≤ C₃ * E := by
        dsimp only [B2v, cellInt, vorticity, e₀, e₁, E, f]
        exact hvort hL hU hstrip hw hr hdiv hbc hr_per
      linarith
    exact hpt.trans ((Real.sqrt_le_sqrt h23_le).trans_eq (Real.sqrt_mul (by positivity) E))
  calc ‖vc‖ ≤ C_S * Real.sqrt E := by dsimp [C_S] at *; linarith
    _ ≤ C_S * (cellL2Norm L f + cellL2Norm L w) := mul_le_mul_of_nonneg_left hE_le hC_S.le

end PaperLib.NavierSlip
