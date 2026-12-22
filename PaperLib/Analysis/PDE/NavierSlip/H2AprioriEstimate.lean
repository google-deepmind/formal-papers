module

public import PaperLib.Analysis.PDE.NavierSlip.ModeProjectionEnergy
public import PaperLib.Analysis.PDE.NavierSlip.StokesH2Estimate

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Small-Data H² A Priori Estimate for Periodic Navier-Slip Flows

Unconditional proof under standard Lean axioms of the uniform small-data period-cell $H^2$ a priori
estimate for global horizontally $2\pi L$-periodic Navier-slip solutions on the channel slab
$\mathbb{R} \times [-1, 1]$: for every $L > 0$, $\mu > 0$, and $\Xi \in \mathbb{R}^2$, there
exist thresholds $\delta_0 > 0$ and $C > 0$ such that any global solution staying within
$\|u(t, \cdot)\|_{H^2(\Omega_L)} \le \delta_0$ on $[0, T]$ satisfies
$\|u(t, \cdot)\|_{H^2(\Omega_L)} \le C\|u_0\|_{H^2(\Omega_L)} +
C \int_0^t \|u(s, \cdot)\|_{L^2(\Omega_L)}\,ds$ for all $t \in [0, T]$.

## Main declarations

* `PaperLib.NavierSlip.navierSlip_h2_apriori_estimate`: uniform small-data period-cell $H^2$
  a priori estimate for 2D periodic Navier-slip Navier–Stokes solutions.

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
open scoped ContDiff ENNReal InnerProductSpace Gradient Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private abbrev e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private abbrev PoincHyp (L μ : ℝ) (Ξ : ℝ × ℝ) {M : ℕ} (φ : Fin M → E2 → E2) (C_proj : ℝ) :
    Prop :=
  ∀ {U : Set E2} {w : E2 → E2}, IsOpen U → closedChannelStrip ⊆ U →
    ContDiffOn ℝ 1 w U → IsHorizPeriodic L w → IsClassicalDivergenceFreeOn channelStrip w →
    (∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0) →
    -μ * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ∑ i : Fin 2, ∑ l : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single l 1)) i) ^ 2) +
      (2 * ((|Ξ.1| + |Ξ.2| + 1) * (1 + 4 / (μ / (4 * (|Ξ.1| + |Ξ.2| + 1)))) + 1)) *
        cellL2NormSq L w ≤
      -cellL2NormSq L w + C_proj * ∑ j : Fin M,
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪w (pt2 x₁ x₂), φ j (pt2 x₁ x₂)⟫_ℝ) ^ 2

private abbrev ModeDerivHyp (L μ : ℝ) (Ξ : ℝ × ℝ) (δ₀ : ℝ) (φ : E2 → E2) (C_m : ℝ) : Prop :=
  ∀ {u₀ : E2 → E2} {u : ℝ × E2 → E2} {q : ℝ × E2 → ℝ} {σ : ℝ},
    IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q → 0 < σ →
    cellH2Norm L (fun x ↦ u (σ, x)) ≤ δ₀ →
    HasDerivAt (fun τ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪u (τ, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ)
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ u (s, pt2 x₁ x₂)) σ, φ (pt2 x₁ x₂)⟫_ℝ) σ ∧
    |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪deriv (fun s ↦ u (s, pt2 x₁ x₂)) σ, φ (pt2 x₁ x₂)⟫_ℝ| ≤
      C_m * cellL2Norm L (fun x ↦ u (σ, x))

/-! ### Channel-strip congruence, difference-quotient calculus, and L² convergence -/

private theorem cellL2Norm_eq_of_eqOn_channelStrip {L : ℝ} {v w : E2 → E2}
    (hvw : EqOn v w (channelStrip : Set E2)) : cellL2Norm L v = cellL2Norm L w := by
  have hsq : cellL2NormSq L v = cellL2NormSq L w := by
    simp only [cellL2NormSq_apply]
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦ by
      rw [hvw (mem_channelStrip_iff.2 (by simpa using hx₂))]
  rw [cellL2Norm_apply, cellL2Norm_apply, hsq]

private theorem cellL2Norm_neg (L : ℝ) (v : E2 → E2) :
    cellL2Norm L (fun x ↦ -v x) = cellL2Norm L v := by
  simp only [cellL2Norm_apply, cellL2NormSq_apply, norm_neg]

private theorem isHorizPeriodic_smul_sub {F : Type*} [SMul ℝ F] [Sub F] {L : ℝ} (c : ℝ)
    {f g : E2 → F} (hf : IsHorizPeriodic L f) (hg : IsHorizPeriodic L g) :
    IsHorizPeriodic L (fun x ↦ c • (f x - g x)) :=
  isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
    simp only [isHorizPeriodic_iff.1 hf x₁ x₂, isHorizPeriodic_iff.1 hg x₁ x₂]

private theorem isNavierSlipVelocity_smul_sub {L μ : ℝ} {Ξ : ℝ × ℝ} (c : ℝ)
    {u₁ u₂ : E2 → E2} (h₁ : IsNavierSlipVelocity L μ Ξ u₁)
    (h₂ : IsNavierSlipVelocity L μ Ξ u₂) :
    IsNavierSlipVelocity L μ Ξ (fun x ↦ c • (u₁ x - u₂ x)) := by
  obtain ⟨_, hbdry⟩ := isNavierSlipVelocity_iff.1 (h₁.sub h₂)
  refine isNavierSlipVelocity_iff.2
    ⟨isHorizPeriodic_smul_sub c (isNavierSlipVelocity_iff.1 h₁).1
      (isNavierSlipVelocity_iff.1 h₂).1, fun x₁ ↦ ?_⟩
  obtain ⟨ha, hb, hda, hdb, hsa, hsb⟩ := hbdry x₁
  have hfn : (fun y ↦ (c • (u₁ (pt2 x₁ y) - u₂ (pt2 x₁ y))) 0) =
      fun y ↦ c * (u₁ - u₂) (pt2 x₁ y) 0 := rfl
  refine ⟨by simp only [PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul]; exact mul_eq_zero_of_right _ ha,
    by simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; exact mul_eq_zero_of_right _ hb,
    ?_, ?_, ?_, ?_⟩
  · simpa only [hfn] using hda.const_mul c
  · simpa only [hfn] using hdb.const_mul c
  · rw [hfn, deriv_const_mul c hda]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hsa' : μ * deriv (fun y ↦ (u₁ - u₂) (pt2 x₁ y) 0) 1 =
        Ξ.2 * (u₁ (pt2 x₁ 1) 0 - u₂ (pt2 x₁ 1) 0) := hsa
    linear_combination c * hsa'
  · rw [hfn, deriv_const_mul c hdb]; simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hsb' : μ * deriv (fun y ↦ (u₁ - u₂) (pt2 x₁ y) 0) (-1) =
        -Ξ.1 * (u₁ (pt2 x₁ (-1)) 0 - u₂ (pt2 x₁ (-1)) 0) := hsb
    linear_combination c * hsb'

private theorem isClassicalDivergenceFreeOn_smul_sub (c : ℝ) {u₁ u₂ : E2 → E2}
    (h₁ : IsClassicalDivergenceFreeOn channelStrip u₁)
    (h₂ : IsClassicalDivergenceFreeOn channelStrip u₂) :
    IsClassicalDivergenceFreeOn channelStrip (fun x ↦ c • (u₁ x - u₂ x)) := by
  refine isClassicalDivergenceFreeOn_iff.2
    ⟨(h₁.differentiableOn.sub h₂.differentiableOn).const_smul c, fun x hx ↦ ?_⟩
  have hd1 := h₁.differentiableOn.differentiableAt (channelStrip.isOpen.mem_nhds hx)
  have hd2 := h₂.differentiableOn.differentiableAt (channelStrip.isOpen.mem_nhds hx)
  have hfd : fderiv ℝ (fun y ↦ c • (u₁ y - u₂ y)) x = c • (fderiv ℝ u₁ x - fderiv ℝ u₂ x) :=
    ((hd1.hasFDerivAt.sub hd2.hasFDerivAt).const_smul c).fderiv
  have h1z := h₁.pointwiseDiv_eq_zero hx; have h2z := h₂.pointwiseDiv_eq_zero hx
  rw [pointwiseDiv_eq_coord_sum] at h1z h2z ⊢; rw [hfd]
  simp only [smul_apply, sub_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  linear_combination c * (h1z - h2z)

private theorem gradient_smul_sub {U : Set E2} (hU : IsOpen U) {c : ℝ} {q₁ q₂ : E2 → ℝ}
    (hq₁ : ContDiffOn ℝ 1 q₁ U) (hq₂ : ContDiffOn ℝ 1 q₂ U) {x : E2} (hx : x ∈ U) :
    ∇ (fun y ↦ c * (q₁ y - q₂ y)) x = c • (∇ q₁ x - ∇ q₂ x) := by
  have hd1 := (hq₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hd2 := (hq₂.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  change ∇ (c • (q₁ - q₂)) x = _
  rw [gradient_const_smul, starRingEnd_apply, star_trivial, gradient_sub hd1 hd2]

private theorem laplacian_smul_sub {U : Set E2} (hU : IsOpen U) {c : ℝ} {u₁ u₂ : E2 → E2}
    (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiffOn ℝ 2 u₂ U) {x : E2} (hx : x ∈ U) :
    Δ (fun y ↦ c • (u₁ y - u₂ y)) x = c • (Δ u₁ x - Δ u₂ x) := by
  have hd1 := ((hu₁.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
    one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hd2 := ((hu₂.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
    one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have heq : fderiv ℝ (fun y ↦ c • (u₁ y - u₂ y)) =ᶠ[𝓝 x] c • (fderiv ℝ u₁ - fderiv ℝ u₂) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hy1 := ((hu₁.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hy)
    have hy2 := ((hu₂.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hy)
    exact ((hy1.hasFDerivAt.sub hy2.hasFDerivAt).const_smul c).fderiv
  rw [laplacian_eq_traceL, laplacian_eq_traceL, laplacian_eq_traceL, heq.fderiv_eq,
    ((hd1.hasFDerivAt.sub hd2.hasFDerivAt).const_smul c).fderiv, map_smul, map_sub]

private theorem directionalConvection_smul_sub_split {U : Set E2} (hU : IsOpen U) {c : ℝ}
    {u₁ u₂ : E2 → E2} (hu₁ : ContDiffOn ℝ 1 u₁ U) (hu₂ : ContDiffOn ℝ 1 u₂ U)
    {x : E2} (hx : x ∈ U) :
    c • (directionalConvection u₁ u₁ x - directionalConvection u₂ u₂ x) =
      directionalConvection u₁ (fun y ↦ c • (u₁ y - u₂ y)) x +
        directionalConvection (fun y ↦ c • (u₁ y - u₂ y)) u₂ x := by
  have hd1 := (hu₁.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hd2 := (hu₂.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hfd : fderiv ℝ (fun y ↦ c • (u₁ y - u₂ y)) x = c • (fderiv ℝ u₁ x - fderiv ℝ u₂ x) :=
    ((hd1.hasFDerivAt.sub hd2.hasFDerivAt).const_smul c).fderiv
  rw [directionalConvection_apply, directionalConvection_apply, directionalConvection_apply,
    directionalConvection_apply, hfd]
  simp only [smul_apply, sub_apply, map_smul, map_sub, smul_sub]
  abel

private theorem hasDerivAt_cellL2NormSq_shiftDiff {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {u : ℝ × E2 → E2}
    (hu : ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U)) {h τ : ℝ} (hh : 0 < h) (hτ : h < τ) :
    let w_h (σ : ℝ) (x : E2) : E2 := h⁻¹ • (u (σ, x) - u (σ - h, x))
    let dt_h (σ : ℝ) (x : E2) : E2 :=
      h⁻¹ • (deriv (fun s ↦ u (s, x)) σ - deriv (fun s ↦ u (s, x)) (σ - h))
    HasDerivAt (fun σ ↦ cellL2NormSq L (w_h σ))
      (2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪dt_h τ (pt2 x₁ x₂), w_h τ (pt2 x₁ x₂)⟫_ℝ) τ := by
  intro w_h dt_h
  let v_h : ℝ × E2 → E2 := fun p ↦ h⁻¹ • (u (p.1 + h, p.2) - u p)
  have hv_cd : ContDiffOn ℝ 2 v_h (Set.Ioi (0 : ℝ) ×ˢ U) := by
    have hshift : ContDiffOn ℝ 2 (fun p : ℝ × E2 ↦ u (p.1 + h, p.2)) (Set.Ioi (0 : ℝ) ×ˢ U) :=
      hu.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
        fun p hp ↦ ⟨add_pos (Set.mem_Ioi.1 hp.1) hh, hp.2⟩
    exact (contDiffOn_const (c := h⁻¹)).smul (hshift.sub hu)
  have hbase := (hasDerivAt_cellL2NormSq hL hU hstrip hv_cd (sub_pos.2 hτ)).comp τ
    ((hasDerivAt_id τ).sub_const h)
  have heq_fn : (fun σ ↦ cellL2NormSq L (fun x ↦ v_h (id σ - h, x))) =
      fun σ ↦ cellL2NormSq L (w_h σ) := funext fun σ ↦ by
    simp only [id_eq, v_h, w_h, sub_add_cancel]
  have hda (s : ℝ) (hs : 0 < s) (x : E2) (hx : x ∈ U) : DifferentiableAt ℝ (fun r ↦ u (r, x)) s :=
    ((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_Ioi.prod hU).mem_nhds ⟨Set.mem_Ioi.2 hs, hx⟩) |>.comp s
      (hasFDerivAt_prodMk_left s x).differentiableAt
  have hdt_eq (x : E2) (hx : x ∈ U) : deriv (fun s ↦ v_h (s, x)) (τ - h) = dt_h τ x := by
    have h1 : HasDerivAt (fun s ↦ u (s + h, x)) (deriv (fun r ↦ u (r, x)) τ) (τ - h) := by
      have hf : HasDerivAt (fun s : ℝ ↦ s + h) 1 (τ - h) :=
        (hasDerivAt_id (τ - h)).add_const h
      simpa only [Function.comp_def, one_smul] using
        (hda τ (hh.trans hτ) x hx).hasDerivAt.scomp_of_eq (τ - h) hf (sub_add_cancel τ h).symm
    have h2 := (hda (τ - h) (sub_pos.2 hτ) x hx).hasDerivAt
    exact ((h1.sub h2).const_smul h⁻¹).deriv
  have heq_int : (2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ v_h (s, pt2 x₁ x₂)) (τ - h), v_h (τ - h, pt2 x₁ x₂)⟫_ℝ) * 1 =
      2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪dt_h τ (pt2 x₁ x₂), w_h τ (pt2 x₁ x₂)⟫_ℝ := by
    rw [mul_one]; congr 1
    refine intervalIntegral.integral_congr fun x₁ _ ↦
      intervalIntegral.integral_congr fun x₂ hx₂ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx₂
    rw [hdt_eq _ (hstrip (mem_closedChannelStrip_iff.2 (by simpa [pt2_apply_one] using hx₂)))]
    simp only [v_h, w_h, sub_add_cancel]
  simpa only [Function.comp_def, heq_fn, heq_int] using hbase

private theorem continuousOn_diffQuot_norm_sq {U : Set E2} (hstrip : closedChannelStrip ⊆ U)
    {u : ℝ × E2 → E2} (hu : ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U))
    {c s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    ContinuousOn (fun x ↦ ‖c • (u (s₁, x) - u (s₂, x))‖ ^ 2) closedChannelStrip := by
  have h1 : ContinuousOn (fun x ↦ u (s₁, x)) closedChannelStrip :=
    hu.continuousOn.comp ((continuousOn_const (c := s₁)).prodMk continuousOn_id)
      fun _ hx ↦ ⟨Set.mem_Ioi.2 hs₁, hstrip hx⟩
  have h2 : ContinuousOn (fun x ↦ u (s₂, x)) closedChannelStrip :=
    hu.continuousOn.comp ((continuousOn_const (c := s₂)).prodMk continuousOn_id)
      fun _ hx ↦ ⟨Set.mem_Ioi.2 hs₂, hstrip hx⟩
  have hsub : ContinuousOn (fun x ↦ c • (u (s₁, x) - u (s₂, x))) closedChannelStrip :=
    (continuousOn_const (c := c)).smul (h1.sub h2)
  exact hsub.norm.pow 2

private theorem diffQuot_norm_sq_bound_on_compact {L : ℝ} {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {u : ℝ × E2 → E2}
    (hu : ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U)) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, ∀ h ∈ Set.Ioo (0 : ℝ) (s / 2), ∀ x ∈ (periodicCell L : Set E2),
      ‖‖h⁻¹ • (u (s, x) - u (s - h, x))‖ ^ 2‖ ≤ C := by
  let K : Set E2 :=
    (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi * L) ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image contDiff_pt2_uncurry.continuous
  have hK_U : K ⊆ U := by
    rintro _ ⟨⟨_, _⟩, ⟨_, hx₂⟩, rfl⟩
    exact hstrip (mem_closedChannelStrip_iff.2 (by simpa [pt2_apply_one] using hx₂))
  have hI_pos : Set.Icc (s / 2) s ⊆ Set.Ioi (0 : ℝ) := fun _ hτ ↦ lt_of_lt_of_le (half_pos hs) hτ.1
  have hu_dt_cont : ContinuousOn (fun p : ℝ × E2 ↦ fderiv ℝ u p (1, 0))
      (Set.Icc (s / 2) s ×ˢ K) :=
    ((hu.fderiv_of_isOpen (isOpen_Ioi.prod hU) (le_refl _ : (1 : ℕ∞ω) + 1 ≤
      2)).continuousOn.clm_apply
      continuousOn_const).mono (Set.prod_mono hI_pos hK_U)
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hu_dt_cont
  refine ⟨(max M₀ 0) ^ 2, fun h hh x hx ↦ ?_⟩
  rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
  have hxK : x ∈ K := ⟨(x 0, x 1), ⟨⟨hx.1.le, hx.2.1.le⟩, ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩,
    pt2_coords x⟩
  have hda (τ : ℝ) (hτ : 0 < τ) : DifferentiableAt ℝ (fun r ↦ u (r, x)) τ := by
    have hdf : DifferentiableAt ℝ u (τ, x) :=
      ((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod hU).mem_nhds ⟨Set.mem_Ioi.2 hτ, hK_U hxK⟩)
    exact hdf.comp τ (hasFDerivAt_prodMk_left τ x).differentiableAt
  have hdt_eq (τ : ℝ) (hτ : 0 < τ) : deriv (fun r ↦ u (r, x)) τ = fderiv ℝ u (τ, x) (1, 0) := by
    have hdf : DifferentiableAt ℝ u (τ, x) :=
      ((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod hU).mem_nhds ⟨Set.mem_Ioi.2 hτ, hK_U hxK⟩)
    exact (hdf.hasFDerivAt.comp τ (hasFDerivAt_prodMk_left τ x)).hasDerivAt.deriv.trans (by simp)
  have hmvt := (convex_Icc (s / 2) s).norm_image_sub_le_of_norm_deriv_le (x := s - h) (y := s)
    (fun τ hτ ↦ hda τ (hI_pos hτ))
    (fun τ hτ ↦ by
      rw [hdt_eq τ (hI_pos hτ)]; exact (hM₀ (τ, x) ⟨hτ, hxK⟩).trans (le_max_left M₀ 0))
    ⟨by linarith [hh.2], by linarith [hh.1]⟩ ⟨by linarith [hs], le_rfl⟩
  have hn_le : ‖h⁻¹ • (u (s, x) - u (s - h, x))‖ ≤ max M₀ 0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh.1)]
    rw [show ‖s - (s - h)‖ = h by rw [sub_sub_cancel, Real.norm_eq_abs, abs_of_pos hh.1]] at hmvt
    exact (mul_le_mul_of_nonneg_left hmvt (inv_pos.2 hh.1).le).trans_eq
      (by rw [mul_left_comm, inv_mul_cancel₀ hh.1.ne', mul_one])
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact (sq_le_sq₀ (norm_nonneg _) (le_max_right _ _)).2 hn_le

private theorem tendsto_cellL2NormSq_diffQuot {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {u : ℝ × E2 → E2}
    (hu : ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun h : ℝ ↦ cellL2NormSq L (fun x ↦ h⁻¹ • (u (s, x) - u (s - h, x))))
      (𝓝[>] 0) (𝓝 (cellL2NormSq L (fun x ↦ deriv (fun τ ↦ u (τ, x)) s))) := by
  let μL := volume.restrict (periodicCell L : Set E2)
  have hfin : IsFiniteMeasure μL :=
    isFiniteMeasure_restrict.2 (isBounded_channelSlice 0 (2 * Real.pi * L)).measure_lt_top.ne
  have hF_meas : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x ↦ ‖h⁻¹ • (u (s, x) - u (s - h, x))‖ ^ 2) μL := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with h hh
    exact ((continuousOn_diffQuot_norm_sq hstrip hu hs (by linarith [hh.2])).mono
      (periodicCell_subset_closedChannelStrip L)).aestronglyMeasurable
      (periodicCell L).isOpen.measurableSet
  obtain ⟨Cbd, hCbd⟩ := diffQuot_norm_sq_bound_on_compact (L := L) hU hstrip hu hs
  have hF_bound : ∃ C : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      ∀ᵐ x ∂μL, ‖‖h⁻¹ • (u (s, x) - u (s - h, x))‖ ^ 2‖ ≤ C := by
    refine ⟨Cbd, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with h hh
    filter_upwards [ae_restrict_mem (measurableSet_channelSlice 0 (2 * Real.pi * L))] with x hx
    exact hCbd h hh x hx
  have hF_lim : ∀ᵐ x ∂μL, Tendsto (fun h ↦ ‖h⁻¹ • (u (s, x) - u (s - h, x))‖ ^ 2)
      (𝓝[>] 0) (𝓝 (‖deriv (fun τ ↦ u (τ, x)) s‖ ^ 2)) := by
    filter_upwards [ae_restrict_mem (measurableSet_channelSlice 0 (2 * Real.pi * L))] with x hx
    have hxU := hstrip (periodicCell_subset_closedChannelStrip L hx)
    have hda : DifferentiableAt ℝ (fun r ↦ u (r, x)) s :=
      ((hu.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod hU).mem_nhds ⟨Set.mem_Ioi.2 hs, hxU⟩) |>.comp s
        (hasFDerivAt_prodMk_left s x).differentiableAt
    have hsub0 : Tendsto (fun h : ℝ ↦ s - h) (𝓝[>] 0) (𝓝 s) := by
      simpa only [id_eq, sub_zero] using
        ((tendsto_const_nhds (x := s)).sub (continuous_id.tendsto (0 : ℝ))).mono_left
          nhdsWithin_le_nhds
    have hsub_t : Tendsto (fun h : ℝ ↦ s - h) (𝓝[>] 0) (𝓝[≠] s) :=
      tendsto_nhdsWithin_iff.2 ⟨hsub0, Filter.eventually_of_mem self_mem_nhdsWithin fun h hh ↦
        fun heq ↦ by linarith [Set.mem_Ioi.1 hh, Set.mem_singleton_iff.1 heq]⟩
    have hdq : Tendsto (fun h : ℝ ↦ h⁻¹ • (u (s, x) - u (s - h, x))) (𝓝[>] 0)
        (𝓝 (deriv (fun τ ↦ u (τ, x)) s)) := by
      refine ((hasDerivAt_iff_tendsto_slope.1 hda.hasDerivAt).comp hsub_t).congr fun h ↦ ?_
      simp only [Function.comp_def, slope, sub_sub_cancel_left, vsub_eq_sub, inv_neg, neg_smul]
      rw [← smul_neg, neg_sub]
    exact hdq.norm.pow 2
  have hlim_int := tendsto_integral_filter_of_norm_le_const hF_meas hF_bound hF_lim
  have hL_eq : (fun h : ℝ ↦ ∫ x, ‖h⁻¹ • (u (s, x) - u (s - h, x))‖ ^ 2 ∂μL) =ᶠ[𝓝[>] (0 : ℝ)]
      fun h ↦ cellL2NormSq L (fun x ↦ h⁻¹ • (u (s, x) - u (s - h, x))) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with h hh
    rw [cellL2NormSq_apply]
    exact (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L) (by positivity)
      (integrableOn_periodicCell_of_continuousOn L
        (continuousOn_diffQuot_norm_sq hstrip hu hs (by linarith [hh.2])))).1
  have hR_eq : (∫ x, ‖deriv (fun τ ↦ u (τ, x)) s‖ ^ 2 ∂μL) =
      cellL2NormSq L (fun x ↦ deriv (fun τ ↦ u (τ, x)) s) := by
    rw [cellL2NormSq_apply]
    exact (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L) (by positivity)
      (integrableOn_periodicCell_of_continuousOn L
        (((contDiffOn_timeDeriv_of_sol hU hu hs).continuousOn.mono hstrip).norm.pow 2))).1
  rw [hR_eq] at hlim_int
  exact hlim_int.congr' hL_eq

/-! ### Difference-quotient energy inequality and time-derivative estimate -/

private theorem cellD01_le_cellDtot {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w U) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ((fderiv ℝ w (pt2 x₁ x₂) e₁) 0) ^ 2) ≤
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2 := by
  have hw_fd := hw.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
  have hcD01 : ContinuousOn (fun z ↦ ((fderiv ℝ w z e₁) 0) ^ 2) closedChannelStrip :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      ((hw.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
        continuousOn_const)).pow 2).mono hstrip
  have hiD01 := integrableOn_periodicCell_of_continuousOn L hcD01
  have hiDtot := integrableOn_periodicCell_of_continuousOn L (continuousOn_sum_fderiv_sq hstrip
    hw_fd 1)
  have hDtot_eq : ∫ z in (periodicCell L : Set E2), 1 * ∑ i : Fin 2, ∑ j : Fin 2,
        ((fderiv ℝ w z (EuclideanSpace.single j 1)) i) ^ 2 =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2 := by
    rw [(setIntegral_channelSlice_eq_iterated (by positivity) hiDtot).1]; simp
  rw [← (setIntegral_channelSlice_eq_iterated (by positivity) hiD01).1, ← hDtot_eq]
  refine setIntegral_mono_ae_restrict hiD01 hiDtot
    ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2
      (Filter.Eventually.of_forall fun z _ ↦ ?_))
  simp only [one_mul, Fin.sum_univ_two]
  linarith [sq_nonneg ((fderiv ℝ w z e₀) 0), sq_nonneg ((fderiv ℝ w z e₀) 1),
    sq_nonneg ((fderiv ℝ w z e₁) 1)]

private theorem deriv_cellL2NormSq_diffQuot_dissip_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (Ξ : ℝ × ℝ) {u₀ : E2 → E2} {u : ℝ × E2 → E2} {q : ℝ × E2 → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q)
    {M : ℕ} {φ : Fin M → E2 → E2} {C_proj : ℝ} (hpoinc : PoincHyp L μ Ξ φ C_proj)
    {h τ : ℝ} (hh : 0 < h) (hτ : h < τ)
    (hprev_h2 : cellH2Norm L (fun x ↦ u (τ - h, x)) ≤ Real.sqrt μ / (periodicSupConst L + 1)) :
    let w_h (σ : ℝ) (x : E2) : E2 := h⁻¹ • (u (σ, x) - u (σ - h, x))
    ∃ Ep : ℝ, HasDerivAt (fun σ ↦ cellL2NormSq L (w_h σ)) Ep τ ∧
      Ep ≤ -cellL2NormSq L (w_h τ) + C_proj * ∑ j : Fin M,
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪w_h τ (pt2 x₁ x₂), φ j (pt2 x₁ x₂)⟫_ℝ) ^ 2 := by
  intro w_h
  obtain ⟨_, hns, hbc, hperq, ⟨U, hU, hstrip, hu_cd, hq_cd⟩, _⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  have hd_main := hasDerivAt_cellL2NormSq_shiftDiff hL hU hstrip hu_cd hh hτ
  refine ⟨_, hd_main, ?_⟩
  have hτ_pos : 0 < τ := hh.trans hτ
  have hτh_pos : 0 < τ - h := sub_pos.2 hτ
  let u₁ (x : E2) : E2 := u (τ, x); let u₂ (x : E2) : E2 := u (τ - h, x)
  let q₁ (x : E2) : ℝ := q (τ, x); let q₂ (x : E2) : ℝ := q (τ - h, x)
  let w (x : E2) : E2 := w_h τ x; let r (x : E2) : ℝ := h⁻¹ * (q₁ x - q₂ x)
  let dt (x : E2) : E2 :=
    h⁻¹ • (deriv (fun s ↦ u (s, x)) τ - deriv (fun s ↦ u (s, x)) (τ - h))
  have hu1_cd : ContDiffOn ℝ 2 u₁ U :=
    hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨hτ_pos, hx⟩)
  have hu2_cd : ContDiffOn ℝ 2 u₂ U :=
    hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨hτh_pos, hx⟩)
  have hq1_cd : ContDiffOn ℝ 1 q₁ U :=
    hq_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨hτ_pos, hx⟩)
  have hq2_cd : ContDiffOn ℝ 1 q₂ U :=
    hq_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨hτh_pos, hx⟩)
  have hw_cd : ContDiffOn ℝ 2 w U := (contDiffOn_const (c := h⁻¹)).smul (hu1_cd.sub hu2_cd)
  have hr_cd : ContDiffOn ℝ 1 r U := contDiffOn_const.mul (hq1_cd.sub hq2_cd)
  have hw_bc : IsNavierSlipVelocity L μ Ξ w :=
    isNavierSlipVelocity_smul_sub h⁻¹ (hbc τ hτ_pos.le) (hbc (τ - h) hτh_pos.le)
  have hw_bc' := isNavierSlipVelocity_iff.1 hw_bc
  have hr_per : IsHorizPeriodic L r :=
    isHorizPeriodic_smul_sub h⁻¹ (hperq τ hτ_pos) (hperq (τ - h) hτh_pos)
  obtain ⟨_, hdiv1, _, hm1⟩ := (isClassicalNavierStokesOn_iff.1 hns) τ hτ_pos
  obtain ⟨_, hdiv2, _, hm2⟩ := (isClassicalNavierStokesOn_iff.1 hns) (τ - h) hτh_pos
  have hdiv_w : IsClassicalDivergenceFreeOn channelStrip w :=
    isClassicalDivergenceFreeOn_smul_sub h⁻¹ hdiv1 hdiv2
  have hu1_bc' := isNavierSlipVelocity_iff.1 (hbc τ hτ_pos.le)
  have hu2_bc' := isNavierSlipVelocity_iff.1 (hbc (τ - h) hτh_pos.le)
  have hmom_pt : ∀ z ∈ (periodicCell L : Set E2),
      ⟪dt z, w z⟫_ℝ = -(⟪∇ r z - μ • Δ w z, w z⟫_ℝ) -
        ⟪directionalConvection u₁ w z, w z⟫_ℝ - ⟪directionalConvection w u₂ z, w z⟫_ℝ := by
    intro z hz
    have hz_cs : z ∈ (channelStrip : Set E2) :=
      channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hz
    have hzU := hstrip (channelStrip_subset_closedChannelStrip hz_cs)
    have hgrad_r := gradient_smul_sub hU (c := h⁻¹) hq1_cd hq2_cd hzU
    have hlap_w := laplacian_smul_sub hU (c := h⁻¹) hu1_cd hu2_cd hzU
    have hconv_sp := directionalConvection_smul_sub_split hU (c := h⁻¹)
      (hu1_cd.of_le one_le_two) (hu2_cd.of_le one_le_two) hzU
    have hm := congrArg (h⁻¹ • ·) (congrArg₂ (· - ·) (hm1 z hz_cs).2 (hm2 z hz_cs).2)
    have hdt_eq : dt z = -(∇ r z - μ • Δ w z) - directionalConvection u₁ w z -
        directionalConvection w u₂ z := by
      rw [← sub_eq_zero]
      have h_rearr : dt z - (-(∇ r z - μ • Δ w z) - directionalConvection u₁ w z -
          directionalConvection w u₂ z) = dt z + (∇ r z - μ • Δ w z) +
          (directionalConvection u₁ w z + directionalConvection w u₂ z) := by abel
      rw [h_rearr, hgrad_r, hlap_w, ← hconv_sp]
      simp only [Pi.zero_apply, sub_zero, smul_zero] at hm
      dsimp only [dt, u₁, u₂, q₁, q₂] at hm ⊢
      rw [← hm]
      simp only [smul_sub, smul_add, smul_smul, mul_comm h⁻¹ μ]
      abel
    rw [hdt_eq, inner_sub_left, inner_sub_left, inner_neg_left]
  have hw_fd := hw_cd.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
  have hc_st : ContinuousOn (fun z ↦ ⟪∇ r z - μ • Δ w z, w z⟫_ℝ) closedChannelStrip :=
    (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hr_cd.continuousOn_fderiv_of_isOpen hU le_rfl)).sub ((continuousOn_const (c := μ)).smul
      (continuousOn_laplacian_of_contDiffOn hU hw_fd))).inner hw_cd.continuousOn |>.mono hstrip
  have hc_c1 : ContinuousOn (fun z ↦ ⟪directionalConvection u₁ w z, w z⟫_ℝ) closedChannelStrip :=
    ((funext fun z ↦ directionalConvection_apply u₁ w z :
      directionalConvection u₁ w = fun z ↦ fderiv ℝ w z (u₁ z)) ▸
      ((hw_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply hu1_cd.continuousOn)).inner
      hw_cd.continuousOn |>.mono hstrip
  have hc_c2 : ContinuousOn (fun z ↦ ⟪directionalConvection w u₂ z, w z⟫_ℝ) closedChannelStrip :=
    ((funext fun z ↦ directionalConvection_apply w u₂ z :
      directionalConvection w u₂ = fun z ↦ fderiv ℝ u₂ z (w z)) ▸
      ((hu2_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply hw_cd.continuousOn)).inner
      hw_cd.continuousOn |>.mono hstrip
  have hi_st := integrableOn_periodicCell_of_continuousOn L hc_st
  have hi_c1 := integrableOn_periodicCell_of_continuousOn L hc_c1
  have hi_c2 := integrableOn_periodicCell_of_continuousOn L hc_c2
  have hi_dt : IntegrableOn (fun z ↦ ⟪dt z, w z⟫_ℝ) (periodicCell L : Set E2) volume :=
    ((hi_st.neg.sub hi_c1).sub hi_c2).congr_fun (fun z hz ↦ (hmom_pt z hz).symm)
      (measurableSet_channelSlice _ _)
  have hadv0 := integral_convective_advect_eq_zero hL hU hstrip (hu1_cd.of_le one_le_two)
    (hw_cd.of_le one_le_two) hdiv1 hu1_bc'.1 hw_bc'.1 (fun x₁ ↦ (hu1_bc'.2 x₁).1)
    (fun x₁ ↦ (hu1_bc'.2 x₁).2.1)
  have hsplit_dt : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪dt (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) =
      -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪∇ r (pt2 x₁ x₂) - μ • Δ w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) -
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪directionalConvection w u₂ (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ := by
    have hP : 0 ≤ 2 * Real.pi * L := by positivity
    rw [← (setIntegral_channelSlice_eq_iterated hP hi_dt).1,
      ← (setIntegral_channelSlice_eq_iterated hP hi_st).1,
      ← (setIntegral_channelSlice_eq_iterated hP hi_c2).1]
    rw [← (setIntegral_channelSlice_eq_iterated hP hi_c1).1] at hadv0
    rw [setIntegral_congr_fun (measurableSet_channelSlice _ _) hmom_pt]
    have hi_st_neg : IntegrableOn (fun z ↦ -⟪∇ r z - μ • Δ w z, w z⟫_ℝ)
        (periodicCell L : Set E2) volume := hi_st.neg
    have hi_st_neg_sub : IntegrableOn
        (fun z ↦ -⟪∇ r z - μ • Δ w z, w z⟫_ℝ - ⟪directionalConvection u₁ w z, w z⟫_ℝ)
        (periodicCell L : Set E2) volume := hi_st_neg.sub hi_c1
    change (∫ z in (periodicCell L : Set E2),
      (-⟪∇ r z - μ • Δ w z, w z⟫_ℝ - ⟪directionalConvection u₁ w z, w z⟫_ℝ) -
        ⟪directionalConvection w u₂ z, w z⟫_ℝ) = _
    rw [integral_sub hi_st_neg_sub hi_c2, integral_sub hi_st_neg hi_c1,
      integral_neg, hadv0, sub_zero]
  let B : ℝ := |Ξ.1| + |Ξ.2| + 1
  let εb : ℝ := μ / (4 * B)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hεb : 0 < εb := by dsimp [εb]; positivity
  have hibp := periodicCell_stokes_ibp hL hU hstrip hw_cd hr_cd hdiv_w hw_bc hr_per
  have htrace := periodicCell_boundary_trace_le hL hU hstrip (hw_cd.of_le one_le_two) εb hεb
  have hconv := abs_integral_convective_diff_le hL (half_pos hμ) hU hstrip hu2_cd hw_cd hdiv_w
    hw_bc'.1 (fun x₁ ↦ (hw_bc'.2 x₁).1) (fun x₁ ↦ (hw_bc'.2 x₁).2.1) hu2_bc'.1
  have hD01_le := cellD01_le_cellDtot hL hU hstrip hw_cd
  set Dtot := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2
  set D01 := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ((fderiv ℝ w (pt2 x₁ x₂) e₁) 0) ^ 2
  set Btop := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ 1) 0) ^ 2
  set Bbot := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ (-1)) 0) ^ 2
  have hBtop_nn : 0 ≤ Btop := intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  have hBbot_nn : 0 ≤ Bbot := intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  have hD01_nn : 0 ≤ D01 := intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hbd_slip : Ξ.2 * Btop + Ξ.1 * Bbot ≤ B * (Btop + Bbot) := by
    have h1 : Ξ.2 ≤ B := (le_abs_self Ξ.2).trans (by dsimp [B]; linarith [abs_nonneg Ξ.1])
    have h2 : Ξ.1 ≤ B := (le_abs_self Ξ.1).trans (by dsimp [B]; linarith [abs_nonneg Ξ.2])
    nlinarith [hBtop_nn, hBbot_nn]
  have hBε : B * εb = μ / 4 := by dsimp [εb, B]; field_simp
  have hB_bd : B * (Btop + Bbot) ≤ (μ / 4) * Dtot + B * (1 + 4 / εb) * cellL2NormSq L w := by
    have hmul := mul_le_mul_of_nonneg_left htrace hB_pos.le
    rw [mul_add, mul_add, ← mul_assoc B εb D01, hBε] at hmul
    nlinarith [hD01_le, hμ.le, hD01_nn]
  have hM_le : ((periodicSupConst L + 1) * cellH2Norm L u₂) ^ 2 / (2 * (μ / 2)) ≤ 1 := by
    have hP_pos : 0 < periodicSupConst L + 1 := by linarith [periodicSupConst_nonneg L]
    have hmul_le : (periodicSupConst L + 1) * cellH2Norm L u₂ ≤ Real.sqrt μ :=
      (mul_le_mul_of_nonneg_left hprev_h2 hP_pos.le).trans_eq (mul_div_cancel₀ _ hP_pos.ne')
    have hsq_le : ((periodicSupConst L + 1) * cellH2Norm L u₂) ^ 2 ≤ μ := by
      have h0 := mul_nonneg hP_pos.le (cellH2Norm_nonneg L u₂)
      simpa only [Real.sq_sqrt hμ.le] using (sq_le_sq₀ h0 (Real.sqrt_nonneg μ)).2 hmul_le
    rw [show 2 * (μ / 2) = μ by ring, div_le_one hμ]; exact hsq_le
  have hconv_le : -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪directionalConvection w u₂ (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) ≤
      (μ / 4) * Dtot + cellL2NormSq L w := by
    have hcw : ((periodicSupConst L + 1) * cellH2Norm L u₂) ^ 2 / (2 * (μ / 2)) *
        cellL2NormSq L w ≤ cellL2NormSq L w := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hM_le (cellL2NormSq_nonneg hL.le w)
    linarith [(neg_le_abs _).trans hconv, hcw]
  have hpoinc_w := hpoinc hU hstrip (hw_cd.of_le one_le_two) hw_bc'.1 hdiv_w
    (fun x₁ ↦ ⟨(hw_bc'.2 x₁).1, (hw_bc'.2 x₁).2.1⟩)
  change -μ * Dtot + (2 * (B * (1 + 4 / εb) + 1)) * cellL2NormSq L w ≤
    -cellL2NormSq L w + C_proj * ∑ j : Fin M,
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪w (pt2 x₁ x₂), φ j (pt2 x₁ x₂)⟫_ℝ) ^ 2 at hpoinc_w
  change 2 * ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
    ⟪dt (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ ≤ _
  rw [hsplit_dt]
  dsimp only [w] at hibp hB_bd hconv_le hpoinc_w ⊢
  linarith [hibp, hbd_slip, hB_bd, hconv_le, hpoinc_w]

private theorem diffQuot_mode_proj_sq_le {L μ : ℝ} (hL : 0 < L) {Ξ : ℝ × ℝ}
    {u₀ : E2 → E2} {u : ℝ × E2 → E2} {q : ℝ × E2 → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q)
    {C_E δ₀ C_m : ℝ} (hCE : 0 < C_E) (hCm_nn : 0 ≤ C_m)
    (hgrowth : ∀ {s : ℝ}, 0 ≤ s → cellL2Norm L (fun x ↦ u (s, x)) ≤
      cellL2Norm L u₀ + C_E * ∫ r in (0 : ℝ)..s, cellL2Norm L (fun x ↦ u (r, x)))
    {φ : E2 → E2} (hφ_cont : ContinuousOn φ closedChannelStrip)
    (hφ_deriv : ModeDerivHyp L μ Ξ δ₀ φ C_m)
    {T t h τ : ℝ} (htT : t ≤ T) (hh : 0 < h) (hτh : 0 < τ - h) (hτt : τ ≤ t)
    (hsmall : ∀ s ∈ Set.Icc (0 : ℝ) T, cellH2Norm L (fun x ↦ u (s, x)) ≤ δ₀) :
    let I_t := cellL2Norm L u₀ + C_E * ∫ r in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (r, x))
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪h⁻¹ • (u (τ, pt2 x₁ x₂) - u (τ - h, pt2 x₁ x₂)), φ (pt2 x₁ x₂)⟫_ℝ) ^ 2 ≤
      C_m ^ 2 * I_t ^ 2 := by
  intro I_t
  obtain ⟨_, _, _, _, ⟨U, _, hstrip, hu_cd, _⟩, _⟩ := isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  have hτ_pos : 0 < τ := lt_of_lt_of_le hτh (by linarith)
  have hcont_g := continuous_cellInner_test_of_sol hL hsol hφ_cont
  let g (σ : ℝ) : ℝ := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
    ⟪u (σ, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ
  let g' (σ : ℝ) : ℝ := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
    ⟪deriv (fun s ↦ u (s, pt2 x₁ x₂)) σ, φ (pt2 x₁ x₂)⟫_ℝ
  have hg_cont : ContinuousOn g (Set.Icc (τ - h) τ) := by
    have heq : Set.EqOn g (fun s : ℝ ↦
        ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪u (max s 0, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ) (Set.Icc (τ - h) τ) := fun s hs ↦ by
      dsimp only [g]; rw [max_eq_left (hτh.le.trans hs.1)]
    refine (Continuous.continuousOn (hcont_g.comp ((continuous_id.max continuous_const).subtype_mk
      fun s ↦ le_max_right s 0))).congr heq
  have hg_deriv : ∀ σ ∈ Set.Ioo (τ - h) τ, HasDerivAt g (g' σ) σ := fun σ hσ ↦
    (hφ_deriv hsol (hτh.trans hσ.1)
      (hsmall σ ⟨(hτh.trans hσ.1).le, hσ.2.le.trans (hτt.trans htT)⟩)).1
  obtain ⟨σ, hσ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (sub_lt_self τ hh) hg_cont hg_deriv
  have hσ_pos : 0 < σ := hτh.trans hσ.1
  have hσ_bd : |g' σ| ≤ C_m * cellL2Norm L (fun x ↦ u (σ, x)) :=
    (hφ_deriv hsol hσ_pos (hsmall σ ⟨hσ_pos.le, hσ.2.le.trans (hτt.trans htT)⟩)).2
  let N (s : ℝ) : ℝ := cellL2Norm L (fun x ↦ u (max s 0, x))
  have hN_cont : Continuous N := (continuous_cellL2Norm_of_sol hL hsol).1.comp
    ((continuous_id.max continuous_const).subtype_mk fun s ↦ le_max_right s 0)
  have hN_eq {s : ℝ} (hs : 0 ≤ s) : N s = cellL2Norm L (fun x ↦ u (s, x)) := by
    simp only [N, max_eq_left hs]
  have hint_mono : ∫ r in (0 : ℝ)..σ, cellL2Norm L (fun x ↦ u (r, x)) ≤
      ∫ r in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (r, x)) := by
    have h0σ : ∫ r in (0 : ℝ)..σ, cellL2Norm L (fun x ↦ u (r, x)) = ∫ r in (0 : ℝ)..σ, N r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le hσ_pos.le] at hr; exact (hN_eq hr.1).symm
    have h0t : ∫ r in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (r, x)) = ∫ r in (0 : ℝ)..t, N r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [Set.uIcc_of_le (hσ_pos.le.trans hσ.2.le |>.trans hτt)] at hr; exact (hN_eq hr.1).symm
    have hσt_nn : 0 ≤ ∫ r in σ..t, N r :=
      intervalIntegral.integral_nonneg (hσ.2.le.trans hτt) fun _ _ ↦ cellL2Norm_nonneg L _
    rw [h0σ, h0t, ← intervalIntegral.integral_add_adjacent_intervals
      (hN_cont.intervalIntegrable 0 σ) (hN_cont.intervalIntegrable σ t)]
    linarith
  have huσ_le : cellL2Norm L (fun x ↦ u (σ, x)) ≤ I_t := by
    have hg := hgrowth hσ_pos.le; dsimp only [I_t]; nlinarith [hg, hint_mono, hCE]
  have hI_nn : 0 ≤ I_t := add_nonneg (cellL2Norm_nonneg L u₀)
    (mul_nonneg hCE.le (intervalIntegral.integral_nonneg (hτ_pos.le.trans hτt) fun _ _ ↦
      cellL2Norm_nonneg L _))
  have hc_eq : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪h⁻¹ • (u (τ, pt2 x₁ x₂) - u (τ - h, pt2 x₁ x₂)), φ (pt2 x₁ x₂)⟫_ℝ) = g' σ := by
    have hi1 := intervalIntegrable_iterated_of_continuousOn hL.le
      (show ContinuousOn (fun x ↦ ⟪u (τ, x), φ x⟫_ℝ) closedChannelStrip from
        (hu_cd.continuousOn.comp ((continuousOn_const (c := τ)).prodMk continuousOn_id)
          fun _ hx ↦ ⟨Set.mem_Ioi.2 hτ_pos, hstrip hx⟩).inner hφ_cont)
    have hi2 := intervalIntegrable_iterated_of_continuousOn hL.le
      (show ContinuousOn (fun x ↦ ⟪u (τ - h, x), φ x⟫_ℝ) closedChannelStrip from
        (hu_cd.continuousOn.comp ((continuousOn_const (c := τ - h)).prodMk continuousOn_id)
          fun _ hx ↦ ⟨Set.mem_Ioi.2 hτh, hstrip hx⟩).inner hφ_cont)
    have hpt (x₁ x₂ : ℝ) :
        ⟪h⁻¹ • (u (τ, pt2 x₁ x₂) - u (τ - h, pt2 x₁ x₂)), φ (pt2 x₁ x₂)⟫_ℝ =
          h⁻¹ * (⟪u (τ, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ -
            ⟪u (τ - h, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ) := by
      rw [real_inner_smul_left, inner_sub_left]
    have hinner_eq (x₁ : ℝ) (hx₁ : x₁ ∈ Set.uIcc 0 (2 * Real.pi * L)) :
        (∫ x₂ in (-1 : ℝ)..1,
          h⁻¹ * (⟪u (τ, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ -
            ⟪u (τ - h, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ)) =
        h⁻¹ * ((∫ x₂ in (-1 : ℝ)..1, ⟪u (τ, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ) -
          (∫ x₂ in (-1 : ℝ)..1, ⟪u (τ - h, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hi1.1 x₁ hx₁) (hi2.1 x₁ hx₁)]
    simp_rw [hpt]
    rw [intervalIntegral.integral_congr hinner_eq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi1.2 hi2.2, hslope, show τ - (τ - h) =
        h by ring, div_eq_inv_mul]
  rw [hc_eq, ← sq_abs (g' σ)]
  have h1 : |g' σ| ≤ C_m * I_t := hσ_bd.trans (mul_le_mul_of_nonneg_left huσ_le hCm_nn)
  simpa only [mul_pow] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hCm_nn hI_nn)).2 h1

private theorem cellL2NormSq_diffQuot_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ)
    {u₀ : E2 → E2} {u : ℝ × E2 → E2} {q : ℝ × E2 → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q)
    {C_E δ₀ C_mode : ℝ} (hCE : 0 < C_E) (hC_mode_nn : 0 ≤ C_mode)
    (hδ_le : δ₀ ≤ Real.sqrt μ / (periodicSupConst L + 1))
    (hgrowth : ∀ {s : ℝ}, 0 ≤ s → cellL2Norm L (fun x ↦ u (s, x)) ≤
      cellL2Norm L u₀ + C_E * ∫ r in (0 : ℝ)..s, cellL2Norm L (fun x ↦ u (r, x)))
    {M : ℕ} {φ : Fin M → E2 → E2} {C_proj : ℝ} (hC_proj_nn : 0 ≤ C_proj)
    (hφ_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hpoinc : PoincHyp L μ Ξ φ C_proj)
    {C_m : Fin M → ℝ} (hCm_nn : ∀ j, 0 ≤ C_m j)
    (hC_mode_eq : C_mode = C_proj * ∑ j : Fin M, C_m j ^ 2)
    (hφ_deriv : ∀ j, ModeDerivHyp L μ Ξ δ₀ (φ j) (C_m j))
    {T t ε h : ℝ} (htT : t ≤ T) (hε : ε ∈ Set.Ioo 0 (t / 2)) (hh : h ∈ Set.Ioo 0 (ε / 2))
    (hsmall : ∀ s ∈ Set.Icc (0 : ℝ) T, cellH2Norm L (fun x ↦ u (s, x)) ≤ δ₀) :
    let I_t := cellL2Norm L u₀ + C_E * ∫ r in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (r, x))
    let w_h (σ : ℝ) (x : E2) : E2 := h⁻¹ • (u (σ, x) - u (σ - h, x))
    cellL2NormSq L (w_h t) ≤ cellL2NormSq L (w_h ε) + C_mode * I_t ^ 2 := by
  intro I_t w_h
  obtain ⟨_, _, _, _, ⟨U, hU, hstrip, hu_cd, _⟩, _⟩ := isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  have hεt : ε < t := by linarith [hε.1, hε.2]
  let F (τ : ℝ) : ℝ := Real.exp τ * (cellL2NormSq L (w_h τ) - C_mode * I_t ^ 2)
  have hF_deriv : ∀ τ ∈ Set.Icc ε t,
      ∃ Ep : ℝ, HasDerivAt (fun σ ↦ cellL2NormSq L (w_h σ)) Ep τ ∧
        HasDerivAt F (Real.exp τ * (Ep + (cellL2NormSq L (w_h τ) - C_mode * I_t ^ 2))) τ := by
    intro τ hτ
    have hd := hasDerivAt_cellL2NormSq_shiftDiff hL hU hstrip hu_cd hh.1 (τ := τ)
      (by linarith [hh.2, hε.1, hτ.1])
    refine ⟨_, hd, ?_⟩
    convert (Real.hasDerivAt_exp τ).mul (hd.sub_const (C_mode * I_t ^ 2)) using 1; ring
  have hF_cont : ContinuousOn F (Set.Icc ε t) := fun τ hτ ↦
    (hF_deriv τ hτ).choose_spec.2.continuousAt.continuousWithinAt
  have hF_diff : DifferentiableOn ℝ F (interior (Set.Icc ε t)) := fun τ hτ ↦ by
    rw [interior_Icc] at hτ
    exact (hF_deriv τ ⟨hτ.1.le, hτ.2.le⟩).choose_spec.2.differentiableAt.differentiableWithinAt
  have hF_nonpos : ∀ τ ∈ interior (Set.Icc ε t), deriv F τ ≤ 0 := fun τ hτ ↦ by
    rw [interior_Icc] at hτ
    have hτ_icc : τ ∈ Set.Icc ε t := ⟨hτ.1.le, hτ.2.le⟩
    have hhτ : h < τ := by linarith [hh.2, hε.1, hτ.1]
    have hτh_pos : 0 < τ - h := sub_pos.2 hhτ
    have hprev := (hsmall (τ - h) ⟨hτh_pos.le, by linarith [hτ.2, htT, hh.1]⟩).trans hδ_le
    obtain ⟨Ep, hEp, hEp_le⟩ :=
      deriv_cellL2NormSq_diffQuot_dissip_le hL hμ Ξ hsol hpoinc hh.1 hhτ hprev
    have hsum_le : ∑ j : Fin M, (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪w_h τ (pt2 x₁ x₂), φ j (pt2 x₁ x₂)⟫_ℝ) ^ 2 ≤ (∑ j : Fin M, C_m j ^ 2) * I_t ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ diffQuot_mode_proj_sq_le hL hsol hCE (hCm_nn j)
        hgrowth (hφ_cd j).continuous.continuousOn (hφ_deriv j) htT hh.1 hτh_pos hτ.2.le hsmall
    have hmode_le : C_proj * ∑ j : Fin M, (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪w_h τ (pt2 x₁ x₂), φ j (pt2 x₁ x₂)⟫_ℝ) ^ 2 ≤ C_mode * I_t ^ 2 :=
      (mul_le_mul_of_nonneg_left hsum_le hC_proj_nn).trans_eq (by rw [hC_mode_eq, mul_assoc])
    obtain ⟨Ep', hEp', hF'⟩ := hF_deriv τ hτ_icc
    rw [hF'.deriv, hEp'.unique hEp]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos τ).le (by linarith [hEp_le, hmode_le])
  have hFt := (antitoneOn_of_deriv_nonpos (convex_Icc ε t) hF_cont hF_diff hF_nonpos)
    ⟨le_rfl, hεt.le⟩ ⟨hεt.le, le_rfl⟩ hεt.le
  dsimp only [F] at hFt
  have h1 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hεt.le)
    (cellL2NormSq_nonneg hL.le (w_h ε))
  have h2 : (Real.exp t - Real.exp ε) * (C_mode * I_t ^ 2) ≤ Real.exp t * (C_mode * I_t ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos ε]) (mul_nonneg hC_mode_nn (sq_nonneg _))
  exact le_of_mul_le_mul_left (by linarith [hFt, h1, h2]) (Real.exp_pos t)

private theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private theorem cellL2Norm_timeDeriv_apriori_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ)
    {u₀ : E2 → E2} {u : ℝ × E2 → E2} {q : ℝ × E2 → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q)
    {C_E C_dt δ₀ C_mode : ℝ} (hCE : 0 < C_E) (hC_dt : 0 < C_dt) (hC_mode_nn : 0 ≤ C_mode)
    (hδ_le_one : δ₀ ≤ 1) (hδ_le : δ₀ ≤ Real.sqrt μ / (periodicSupConst L + 1))
    (hgrowth : ∀ {s : ℝ}, 0 ≤ s → cellL2Norm L (fun x ↦ u (s, x)) ≤
      cellL2Norm L u₀ + C_E * ∫ r in (0 : ℝ)..s, cellL2Norm L (fun x ↦ u (r, x)))
    (hdt_bd : ∀ {s : ℝ}, 0 < s → cellL2Norm L (fun x ↦ deriv (fun τ ↦ u (τ, x)) s) ≤
      C_dt * (cellH2Norm L (fun x ↦ u (s, x)) + cellH2Norm L (fun x ↦ u (s, x)) ^ 2))
    {M : ℕ} {φ : Fin M → E2 → E2} {C_proj : ℝ} (hC_proj_nn : 0 ≤ C_proj)
    (hφ_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) (hpoinc : PoincHyp L μ Ξ φ C_proj)
    {C_m : Fin M → ℝ} (hCm_nn : ∀ j, 0 ≤ C_m j)
    (hC_mode_eq : C_mode = C_proj * ∑ j : Fin M, C_m j ^ 2)
    (hφ_deriv : ∀ j, ModeDerivHyp L μ Ξ δ₀ (φ j) (C_m j))
    {T t : ℝ} (ht_pos : 0 < t) (htT : t ≤ T)
    (hsmall : ∀ s ∈ Set.Icc (0 : ℝ) T, cellH2Norm L (fun x ↦ u (s, x)) ≤ δ₀) :
    let I_t := cellL2Norm L u₀ + C_E * ∫ r in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (r, x))
    cellL2Norm L (fun x ↦ deriv (fun τ ↦ u (τ, x)) t) ≤
      2 * C_dt * cellH2Norm L u₀ + Real.sqrt C_mode * I_t := by
  intro I_t
  obtain ⟨_, _, _, _, ⟨U, hU, hstrip, hu_cd, _⟩, ⟨hH2, hH2_cont⟩⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  have hI_nn : 0 ≤ I_t := add_nonneg (cellL2Norm_nonneg L u₀)
    (mul_nonneg hCE.le (intervalIntegral.integral_nonneg ht_pos.le fun _ _ ↦ cellL2Norm_nonneg L _))
  have hε_bound : ∀ ε ∈ Set.Ioo 0 (t / 2),
      cellL2Norm L (fun x ↦ deriv (fun τ ↦ u (τ, x)) t) ≤
        C_dt * (cellH2Norm L (fun x ↦ u (ε, x)) + cellH2Norm L (fun x ↦ u (ε, x)) ^ 2) +
          Real.sqrt C_mode * I_t := by
    intro ε hε
    have hsq_bound : cellL2NormSq L (fun x ↦ deriv (fun τ ↦ u (τ, x)) t) ≤
        cellL2NormSq L (fun x ↦ deriv (fun τ ↦ u (τ, x)) ε) + C_mode * I_t ^ 2 := by
      refine le_of_tendsto_of_tendsto (tendsto_cellL2NormSq_diffQuot hL hU hstrip hu_cd ht_pos)
        ((tendsto_cellL2NormSq_diffQuot hL hU hstrip hu_cd hε.1).add_const (C_mode * I_t ^ 2)) ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hε.1)] with h hh
      exact cellL2NormSq_diffQuot_le hL hμ Ξ hsol hCE hC_mode_nn hδ_le hgrowth hC_proj_nn
        hφ_cd hpoinc hCm_nn hC_mode_eq hφ_deriv htT hε hh hsmall
    have hsqrt_sum : Real.sqrt (cellL2NormSq L (fun x ↦ deriv (fun τ ↦ u (τ, x)) ε) +
        C_mode * I_t ^ 2) ≤
        cellL2Norm L (fun x ↦ deriv (fun τ ↦ u (τ, x)) ε) + Real.sqrt C_mode * I_t := by
      refine (sqrt_add_le_add_sqrt (cellL2NormSq_nonneg hL.le _)
        (mul_nonneg hC_mode_nn (sq_nonneg I_t))).trans_eq ?_
      rw [← cellL2Norm_apply, Real.sqrt_mul hC_mode_nn, Real.sqrt_sq hI_nn]
    rw [cellL2Norm_apply]
    exact ((Real.sqrt_le_sqrt hsq_bound).trans hsqrt_sum).trans (add_le_add (hdt_bd hε.1) le_rfl)
  let H (r : ℝ) : ℝ := cellH2Norm L (fun x ↦ u (max r 0, x))
  have hH_cont : Continuous H := by
    have heq : H = fun r : ℝ ↦ ‖cellH2Vec L (hH2 ⟨max r 0, le_max_right r 0⟩)‖ := funext fun r ↦
      cellH2Norm_of_isInChannelH2 L (hH2 ⟨max r 0, le_max_right r 0⟩)
    rw [heq]
    exact (hH2_cont.comp ((continuous_id.max continuous_const).subtype_mk fun r ↦
      le_max_right r 0)).norm
  have hH_lim : Tendsto (fun ε : ℝ ↦
      C_dt * (cellH2Norm L (fun x ↦ u (ε, x)) + cellH2Norm L (fun x ↦ u (ε, x)) ^ 2) +
        Real.sqrt C_mode * I_t) (𝓝[>] 0)
      (𝓝 (C_dt * (cellH2Norm L u₀ + cellH2Norm L u₀ ^ 2) + Real.sqrt C_mode * I_t)) := by
    have h0 : H 0 = cellH2Norm L u₀ := by
      simpa only [H, max_self] using (continuous_cellL2Norm_of_sol hL hsol).2.2
    have hlim0 : Tendsto (fun ε : ℝ ↦ C_dt * (H ε + H ε ^ 2) + Real.sqrt C_mode * I_t) (𝓝[>] 0)
        (𝓝 (C_dt * (cellH2Norm L u₀ + cellH2Norm L u₀ ^ 2) + Real.sqrt C_mode * I_t)) := by
      rw [← h0]
      exact ((((hH_cont.add (hH_cont.pow 2)).const_mul C_dt).add_const _).continuousAt.tendsto
        ).mono_left nhdsWithin_le_nhds
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [H, max_eq_left (Set.mem_Ioi.1 hε).le]
  have hlim_le := ge_of_tendsto hH_lim (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos ht_pos))
    hε_bound)
  have hu0_le : cellH2Norm L u₀ ≤ 1 := by
    rw [← (continuous_cellL2Norm_of_sol hL hsol).2.2]
    exact (hsmall 0 ⟨le_rfl, ht_pos.le.trans htT⟩).trans hδ_le_one
  have hu0_sq : cellH2Norm L u₀ ^ 2 ≤ cellH2Norm L u₀ := by
    nlinarith [cellH2Norm_nonneg L u₀, hu0_le]
  nlinarith [hlim_le, hC_dt.le, hu0_sq]

/-! ### Main uniform small-data H² a priori estimate -/

/-- **Uniform Small-Data Period-Cell $H^2$ A Priori Estimate.** For every period parameter
$L > 0$, viscosity $\mu > 0$, and Navier-slip coefficient pair $\Xi \in \mathbb{R}^2$, there
exist uniform positive constants $\delta_0 > 0$ and $C > 0$ such that any global horizontally
$2\pi L$-periodic Navier-slip solution $(u, q)$ satisfying $\|u(t, \cdot)\|_{H^2(\Omega_L)} \le
\delta_0$ for all $t \in [0, T]$ obeys
$\|u(t, \cdot)\|_{H^2(\Omega_L)} \le C\,\|u_0\|_{H^2(\Omega_L)}
  + C \int_0^t \|u(s, \cdot)\|_{L^2(\Omega_L)}\,ds$
for every $t \in [0, T]$ (proved under standard Lean axioms). -/
theorem navierSlip_h2_apriori_estimate
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ},
        0 ≤ T →
        IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q →
        (∀ t ∈ Set.Icc (0 : ℝ) T, cellH2Norm L (fun x ↦ u (t, x)) ≤ δ₀) →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          cellH2Norm L (fun x ↦ u (t, x)) ≤
            C * cellH2Norm L u₀ +
              C * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) := by
  obtain ⟨C_S, hC_S, hstokes⟩ := stokes_navierSlip_h2_apriori hμ Ξ
  obtain ⟨C_conv, hC_conv, hconv_bd⟩ := cellL2Norm_directionalConvection_le hL
  obtain ⟨C_E, hCE, hgrowth⟩ := cellL2Norm_le_add_integral_of_sol hL hμ Ξ
  obtain ⟨C_dt, hC_dt, hdt_bd⟩ := cellL2Norm_timeDeriv_le_of_sol hL hμ
  let δ₀ : ℝ := min 1 (min (1 / (2 * C_S * C_conv)) (Real.sqrt μ / (periodicSupConst L + 1)))
  have hP_pos : 0 < periodicSupConst L + 1 := by linarith [periodicSupConst_nonneg L]
  have hδ₀ : 0 < δ₀ := lt_min one_pos (lt_min (div_pos one_pos (by positivity))
    (div_pos (Real.sqrt_pos.2 hμ) hP_pos))
  let B : ℝ := |Ξ.1| + |Ξ.2| + 1; let εb : ℝ := μ / (4 * B)
  let K_diss : ℝ := 2 * (B * (1 + 4 / εb) + 1)
  obtain ⟨M, φ, δ_supp, C_proj, hδ_supp, _, hC_proj_nn, hφ_cd, hφ_per, hφ_div, hφ_supp, hpoinc⟩ :=
    orthogonal_complement_poincare_dissipation hL hμ K_diss
  have hmode_ex : ∀ j : Fin M, ∃ C_m : ℝ, 0 ≤ C_m ∧ ModeDerivHyp L μ Ξ δ₀ (φ j) C_m := fun j ↦
    let ⟨C_m, hCm_nn, hderiv⟩ := hasDerivAt_cellInner_test_le_of_sol hL hμ hδ₀.le
      ((hφ_cd j).of_le (by simp)) (hφ_per j) (hφ_div j) hδ_supp (hφ_supp j)
    ⟨C_m, hCm_nn, fun hsol hσ hH2 ↦ hderiv hsol hσ hH2⟩
  choose C_m hCm_nn hφ_deriv using hmode_ex
  let C_mode : ℝ := C_proj * ∑ j : Fin M, C_m j ^ 2
  have hC_mode_nn : 0 ≤ C_mode := mul_nonneg hC_proj_nn (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  let C : ℝ := max 1 (2 * C_S * (2 * C_dt + (Real.sqrt C_mode + 1) * max (Real.sqrt 2) C_E))
  refine ⟨δ₀, hδ₀, C, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun {u₀ u q T} hT hsol hsmall t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    rw [(continuous_cellL2Norm_of_sol hL hsol).2.2, intervalIntegral.integral_same, mul_zero,
      add_zero]
    exact le_mul_of_one_le_left (cellH2Norm_nonneg L u₀) (le_max_left _ _)
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  obtain ⟨hu0_eq, hns, hbc, hperq, ⟨U, hU, hstrip, hu_cd, hq_cd⟩, ⟨hH2, _⟩⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  have hut_cd : ContDiffOn ℝ 2 (fun x ↦ u (t, x)) U :=
    hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ht_pos, hx⟩)
  have hqt_cd : ContDiffOn ℝ 1 (fun x ↦ q (t, x)) U :=
    hq_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨ht_pos, hx⟩)
  obtain ⟨_, hdiv_t, _, hmom_t⟩ := (isClassicalNavierStokesOn_iff.1 hns) t ht_pos
  have hbc_t := hbc t ht_pos.le
  have hst := hstokes hL hU hstrip hut_cd hqt_cd hdiv_t hbc_t (hperq t ht_pos)
  have heq_cs : EqOn (fun x ↦ ∇ (fun y ↦ q (t, y)) x - μ • Δ (fun y ↦ u (t, y)) x)
      (fun x ↦ -deriv (fun s ↦ u (s, x)) t -
        directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x)
      (channelStrip : Set E2) := fun x hx ↦ by
    have hm := (hmom_t x hx).2
    rw [Pi.zero_apply] at hm
    calc ∇ (fun y ↦ q (t, y)) x - μ • Δ (fun y ↦ u (t, y)) x
        = (deriv (fun s ↦ u (s, x)) t +
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x -
            μ • Δ (fun y ↦ u (t, y)) x + ∇ (fun y ↦ q (t, y)) x) +
          (-deriv (fun s ↦ u (s, x)) t -
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x) := by abel
      _ = -deriv (fun s ↦ u (s, x)) t -
            directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) x := by rw [hm, zero_add]
  have hst_l2 : cellL2Norm L (fun x ↦ ∇ (fun y ↦ q (t, y)) x - μ • Δ (fun y ↦ u (t, y)) x) ≤
      cellL2Norm L (fun x ↦ deriv (fun s ↦ u (s, x)) t) +
        cellL2Norm L (directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y))) := by
    rw [cellL2Norm_eq_of_eqOn_channelStrip heq_cs]
    have hc1 : ContinuousOn (fun x ↦ -deriv (fun s ↦ u (s, x)) t) closedChannelStrip :=
      ((contDiffOn_timeDeriv_of_sol hU hu_cd ht_pos).continuousOn.neg).mono hstrip
    have hc2 : ContinuousOn (directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)))
        closedChannelStrip := ((funext fun z ↦ directionalConvection_apply _ _ z :
      directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y)) =
        fun z ↦ fderiv ℝ (fun y ↦ u (t, y)) z (u (t, z))) ▸
      ((hut_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
        hut_cd.continuousOn)).mono hstrip
    exact (cellL2Norm_sub_le hL.le hc1 hc2).trans_eq (by rw [cellL2Norm_neg])
  have hconv_t : cellL2Norm L (directionalConvection (fun y ↦ u (t, y)) (fun y ↦ u (t, y))) ≤
      (1 / (2 * C_S)) * cellH2Norm L (fun x ↦ u (t, x)) := by
    have hcb := hconv_bd hU hstrip hut_cd hut_cd (isNavierSlipVelocity_iff.1 hbc_t).1
      (isNavierSlipVelocity_iff.1 hbc_t).1
    have hsm_t : cellH2Norm L (fun x ↦ u (t, x)) ≤ 1 / (2 * C_S * C_conv) :=
      (hsmall t ht).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hprod_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsm_t hC_conv.le)
      (cellH2Norm_nonneg L (fun x ↦ u (t, x)))
    have hsimp : C_conv * (1 / (2 * C_S * C_conv)) = 1 / (2 * C_S) := by
      field_simp [hC_conv.ne', hC_S.ne']
    rw [hsimp] at hprod_le
    exact hcb.trans hprod_le
  have hcs_absorb : C_S * ((1 / (2 * C_S)) * cellH2Norm L (fun x ↦ u (t, x))) =
      (1 / 2 : ℝ) * cellH2Norm L (fun x ↦ u (t, x)) := by field_simp [hC_S.ne']
  have hh2_by_dt : cellH2Norm L (fun x ↦ u (t, x)) ≤
      2 * C_S * (cellL2Norm L (fun x ↦ deriv (fun s ↦ u (s, x)) t) +
        cellL2Norm L (fun x ↦ u (t, x))) := by
    nlinarith [hst, hst_l2, hconv_t, hcs_absorb, hC_S.le]
  have hdt_ap := cellL2Norm_timeDeriv_apriori_le hL hμ Ξ hsol hCE hC_dt hC_mode_nn
    (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _))
    (fun {s} hs ↦ hgrowth hsol hs) (fun {s} hs ↦ hdt_bd hsol hs) hC_proj_nn hφ_cd hpoinc
    hCm_nn rfl hφ_deriv ht_pos ht.2 hsmall
  have hut_l2 := hgrowth hsol ht_pos.le
  set I_t := cellL2Norm L u₀ + C_E * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x))
  have hu0_l2_le : cellL2Norm L u₀ ≤ Real.sqrt 2 * cellH2Norm L u₀ :=
    cellL2Norm_le_sqrt_two_mul_cellH2Norm hL.le
      ((cellH2Norm_eq_of_eqOn (L := L) hu0_eq).1.1 (hH2 ⟨0, le_rfl⟩))
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) :=
    intervalIntegral.integral_nonneg ht_pos.le fun _ _ ↦ cellL2Norm_nonneg L _
  let Kmax : ℝ := max (Real.sqrt 2) C_E
  have hI_le : I_t ≤
      Kmax * cellH2Norm L u₀ + Kmax * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (Real.sqrt 2) C_E) (cellH2Norm_nonneg L u₀)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt 2) C_E) hint_nn
    dsimp only [I_t]; linarith [hu0_l2_le, h1, h2]
  have hsum_bd : cellL2Norm L (fun x ↦ deriv (fun s ↦ u (s, x)) t) +
      cellL2Norm L (fun x ↦ u (t, x)) ≤
      (2 * C_dt + (Real.sqrt C_mode + 1) * Kmax) * cellH2Norm L u₀ +
        ((Real.sqrt C_mode + 1) * Kmax) * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) := by
    have hI_mul := mul_le_mul_of_nonneg_left hI_le (by positivity : 0 ≤ Real.sqrt C_mode + 1)
    nlinarith [hdt_ap, hut_l2, hI_mul]
  have hC1 : 2 * C_S * (2 * C_dt + (Real.sqrt C_mode + 1) * Kmax) ≤ C := le_max_right _ _
  have hC2 : 2 * C_S * ((Real.sqrt C_mode + 1) * Kmax) ≤ C := by
    have hdt_nn : 0 ≤ 2 * C_S * (2 * C_dt) := by positivity
    linarith
  calc cellH2Norm L (fun x ↦ u (t, x))
      ≤ 2 * C_S * (cellL2Norm L (fun x ↦ deriv (fun s ↦ u (s, x)) t) +
          cellL2Norm L (fun x ↦ u (t, x))) := hh2_by_dt
    _ ≤ (2 * C_S * (2 * C_dt + (Real.sqrt C_mode + 1) * Kmax)) * cellH2Norm L u₀ +
          (2 * C_S * ((Real.sqrt C_mode + 1) * Kmax)) *
            ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) := by
        nlinarith [mul_le_mul_of_nonneg_left hsum_bd (by positivity : 0 ≤ 2 * C_S)]
    _ ≤ C * cellH2Norm L u₀ + C * ∫ s in (0 : ℝ)..t, cellL2Norm L (fun x ↦ u (s, x)) :=
        add_le_add (mul_le_mul_of_nonneg_right hC1 (cellH2Norm_nonneg L u₀))
          (mul_le_mul_of_nonneg_right hC2 hint_nn)

end PaperLib.NavierSlip

end
