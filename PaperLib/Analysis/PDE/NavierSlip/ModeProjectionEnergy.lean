module

public import PaperLib.Analysis.PDE.NavierSlip.L2EnergyGrowth
public import PaperLib.Analysis.PDE.NavierSlip.FiniteModePoincare

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mode Projection and Energy Estimates for Periodic Navier-Slip Flows

Period-cell integration-by-parts identities for convective advection, pressure gradients, and the
vector Laplacian against compactly supported test fields, finite-mode orthogonal-complement
Poincaré dissipation bounds, and time continuity and differentiability of mode-projection
functionals along global periodic Navier-slip solutions (standard Lean axioms).

## Main declarations

* `PaperLib.NavierSlip.integral_convective_advect_eq_zero`: convective self-orthogonality
  $\int_{\Omega_L} \langle (u \cdot \nabla)w, w \rangle = 0$ for impermeable divergence-free $u$.
* `PaperLib.NavierSlip.integral_grad_inner_divFree_eq_zero`: period-cell orthogonality
  $\int_{\Omega_L} \langle \nabla q, \varphi \rangle = 0$ for impermeable divergence-free
  $\varphi$.
* `PaperLib.NavierSlip.integral_laplacian_inner_eq_of_bdry_support`: self-adjointness of the
  Laplacian $\int_{\Omega_L} \langle \Delta u, \varphi \rangle = \int_{\Omega_L} \langle u,
  \Delta \varphi \rangle$ when $\varphi$ vanishes in a boundary strip.
* `PaperLib.NavierSlip.integral_convective_test_eq_neg`: polarized convective skew-symmetry
  $\int_{\Omega_L} \langle (u \cdot \nabla)w, \varphi \rangle = -\int_{\Omega_L} \langle w,
  (u \cdot \nabla)\varphi \rangle$.
* `PaperLib.NavierSlip.orthogonal_complement_poincare_dissipation`: finite-mode spectral dissipation
  bound $-\alpha \|\nabla w\|_{L^2}^2 + K \|w\|_{L^2}^2 \le -\|w\|_{L^2}^2 + C_{\mathrm{proj}}
  \sum_j \langle w, \varphi_j \rangle_{L^2}^2$.
* `PaperLib.NavierSlip.continuous_cellInner_test_of_sol`: time continuity of mode projections
  $t \mapsto \langle u(t, \cdot), \varphi \rangle_{L^2(\Omega_L)}$ on $[0, \infty)$.
* `PaperLib.NavierSlip.hasDerivAt_cellInner_test_le_of_sol`: time differentiability and
  $L^2$-controlled derivative bound for projections onto smooth compactly supported divergence-free
  modes.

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

/-! ### Period-cell integration helpers and integration-by-parts identities -/

private theorem cell_eq_iterated {L : ℝ} (hL : 0 ≤ L) {g : E2 → ℝ}
    (hg : ContinuousOn g closedChannelStrip) :
    ∫ z in (periodicCell L : Set E2), g z =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, g (pt2 x₁ x₂) :=
  (setIntegral_channelSlice_eq_iterated (by positivity)
    (integrableOn_periodicCell_of_continuousOn L hg)).1

private theorem continuousOn_norm_sq {v : E2 → E2} {s : Set E2} (hv : ContinuousOn v s) :
    ContinuousOn (fun z ↦ ‖v z‖ ^ 2) s := hv.norm.pow 2

private theorem memLp_periodicCell {F : Type*} [NormedAddCommGroup F] (L : ℝ) {f : E2 → F}
    (hf : ContinuousOn f closedChannelStrip) :
    MemLp f 2 (volume.restrict (periodicCell L : Set E2)) := by
  by_cases hL : 0 < L
  · obtain ⟨M, hM⟩ := ((isCompact_Icc.prod isCompact_Icc).image
      contDiff_pt2_uncurry.continuous).bddAbove_image ((hf.mono (by
        rintro _ ⟨⟨_, _⟩, ⟨_, h⟩, rfl⟩
        exact mem_closedChannelStrip_iff.2 (by simpa [pt2_apply_one] using h))).norm)
    have : IsFiniteMeasure (volume.restrict (periodicCell L : Set E2)) :=
      isFiniteMeasure_restrict.2 (isBounded_channelSlice 0 (2 * Real.pi * L)).measure_lt_top.ne
    exact MemLp.of_bound
      ((hf.mono (periodicCell_subset_closedChannelStrip L)).aestronglyMeasurable
        (periodicCell L).isOpen.measurableSet) M ((ae_restrict_iff'
        (periodicCell L).isOpen.measurableSet).2 (Filter.Eventually.of_forall fun x hx ↦ by
          rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
          exact hM ⟨x, ⟨(x 0, x 1), ⟨⟨hx.1.le, hx.2.1.le⟩, ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩,
            pt2_coords x⟩, rfl⟩))
  · rw [coe_channelSlice_eq_empty (by nlinarith [Real.pi_pos, not_lt.1 hL]),
      Measure.restrict_empty]; simp [MemLp]

private theorem cellL2Norm_eq_norm_toLp {L : ℝ} (hL : 0 ≤ L) {v : E2 → E2}
    (hv : MemLp v 2 (volume.restrict (periodicCell L : Set E2))) :
    cellL2Norm L v = ‖hv.toLp v‖ := by
  have hi : Integrable (fun x ↦ ‖v x‖ ^ 2) (volume.restrict (periodicCell L : Set E2)) := by
    simpa using hv.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hsq : cellL2NormSq L v = ‖hv.toLp v‖ ^ 2 := by
    rw [cellL2NormSq_apply, MemLp.norm_toLp_sq hv]
    exact (setIntegral_channelSlice_eq_iterated (by positivity) hi).1.symm
  rw [cellL2Norm_apply, hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem abs_integral_inner_le_cellL2Norm_mul {L : ℝ} (hL : 0 ≤ L) {f g : E2 → E2}
    (hf : ContinuousOn f closedChannelStrip) (hg : ContinuousOn g closedChannelStrip) :
    |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪f (pt2 x₁ x₂), g (pt2 x₁ x₂)⟫_ℝ| ≤ cellL2Norm L f * cellL2Norm L g := by
  have hmf := memLp_periodicCell L hf
  have hmg := memLp_periodicCell L hg
  have heq : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪f (pt2 x₁ x₂), g (pt2 x₁ x₂)⟫_ℝ) = ⟪hmf.toLp f, hmg.toLp g⟫_ℝ := by
    rw [← cell_eq_iterated hL (hf.inner hg), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmf, MemLp.coeFn_toLp hmg] with x hfx hgx
    rw [hfx, hgx]
  rw [heq, cellL2Norm_eq_norm_toLp hL hmf, cellL2Norm_eq_norm_toLp hL hmg]
  exact abs_real_inner_le_norm _ _

/-- Polarized period-cell convective skew-symmetry:
`∫_0^{2πL} ∫_{-1}^1 ⟪(u · ∇)w, φ⟫ = -∫_0^{2πL} ∫_{-1}^1 ⟪w, (u · ∇)φ⟫` whenever `u` is
horizontally `2πL`-periodic, impermeable, and divergence-free on `channelStrip`, and `u, w, φ`
are $C^1$ on an open neighborhood of `closedChannelStrip`. -/
theorem integral_convective_test_eq_neg {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {u w φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 1 u U) (hw : ContDiffOn ℝ 1 w U) (hφ : ContDiffOn ℝ 1 φ U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip u)
    (hu_per : IsHorizPeriodic L u) (hw_per : IsHorizPeriodic L w)
    (hφ_per : IsHorizPeriodic L φ)
    (hu_top : ∀ x₁ : ℝ, u (pt2 x₁ 1) 1 = 0) (hu_bot : ∀ x₁ : ℝ, u (pt2 x₁ (-1)) 1 = 0) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪directionalConvection u w (pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ) =
      -(∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪w (pt2 x₁ x₂), directionalConvection u φ (pt2 x₁ x₂)⟫_ℝ) := by
  let F (z : E2) : E2 := ⟪w z, φ z⟫_ℝ • u z
  have hF_cd : ContDiffOn ℝ 1 F U := (hw.inner ℝ hφ).smul hu
  have hF_per : IsHorizPeriodic L F := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
    simp only [F, isHorizPeriodic_iff.1 hw_per x₁ x₂, isHorizPeriodic_iff.1 hφ_per x₁ x₂,
      isHorizPeriodic_iff.1 hu_per x₁ x₂]
  have hibp := periodicCell_integral_div_eq hL.le hU hstrip hF_cd hF_per
  have hrhs0 : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (F (pt2 x₁ 1) 1 - F (pt2 x₁ (-1)) 1)) = 0 :=
    (intervalIntegral.integral_congr fun x₁ _ ↦
      by simp [F, hu_top x₁, hu_bot x₁]).trans intervalIntegral.integral_zero
  rw [hrhs0] at hibp
  have hpt : ∀ x ∈ (periodicCell L : Set E2),
      (fderiv ℝ F x e₀) 0 + (fderiv ℝ F x e₁) 1 =
        ⟪directionalConvection u w x, φ x⟫_ℝ + ⟪w x, directionalConvection u φ x⟫_ℝ := by
    intro x hx
    have hx_cs := channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hx
    have hxU := hstrip (channelStrip_subset_closedChannelStrip hx_cs)
    have hdu := (hu.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hdw := (hw.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hdφ := (hφ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hin := hdw.hasFDerivAt.inner ℝ hdφ.hasFDerivAt
    have htot : fderiv ℝ F x =
        ⟪w x, φ x⟫_ℝ • fderiv ℝ u x + (fderiv ℝ (fun z ↦ ⟪w z, φ z⟫_ℝ) x).smulRight (u x) :=
      (hin.smul hdu.hasFDerivAt).fderiv.trans (by rw [hin.fderiv])
    have hdiv0 : (fderiv ℝ u x e₀) 0 + (fderiv ℝ u x e₁) 1 = 0 := by
      simpa only [pointwiseDiv_eq_coord_sum] using hdiv.pointwiseDiv_eq_zero hx_cs
    have hinner_d (v : E2) : fderiv ℝ (fun z ↦ ⟪w z, φ z⟫_ℝ) x v =
        ⟪w x, fderiv ℝ φ x v⟫_ℝ + ⟪fderiv ℝ w x v, φ x⟫_ℝ := by
      rw [hin.fderiv]; simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply]
    have hu_exp : u x = u x 0 • e₀ + u x 1 • e₁ := by ext k; fin_cases k <;> simp
    have hmap (f : E2 → E2) : fderiv ℝ f x (u x) =
        u x 0 • fderiv ℝ f x e₀ + u x 1 • fderiv ℝ f x e₁ := by
      conv_lhs => rw [hu_exp, map_add, map_smul, map_smul]
    have hinn (a b : E2) : ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    rw [htot, directionalConvection_apply, directionalConvection_apply, hmap w, hmap φ]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    rw [hinner_d e₀, hinner_d e₁]
    simp only [hinn, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (w x 0 * φ x 0 + w x 1 * φ x 1) * hdiv0
  have hc_conv (f : E2 → E2) (hf : ContDiffOn ℝ 1 f U) := ((funext fun z ↦
    directionalConvection_apply u f z : directionalConvection u f = fun z ↦ fderiv ℝ f z (u z)) ▸
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hu.continuousOn)).mono hstrip
  have hiA := integrableOn_periodicCell_of_continuousOn L
    ((hc_conv w hw).inner (hφ.continuousOn.mono hstrip))
  have hiB := integrableOn_periodicCell_of_continuousOn L
    ((hw.continuousOn.mono hstrip).inner (hc_conv φ hφ))
  have hcF (j : Fin 2) := ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn
    ((hF_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
      (continuousOn_const (c := EuclideanSpace.single j (1 : ℝ))))).mono hstrip
  have hiF : IntegrableOn (fun z ↦ (fderiv ℝ F z e₀) 0 + (fderiv ℝ F z e₁) 1)
      (periodicCell L : Set E2) volume :=
    integrableOn_periodicCell_of_continuousOn L ((hcF 0).add (hcF 1))
  rw [← (setIntegral_channelSlice_eq_iterated (by positivity) hiA).1,
    ← (setIntegral_channelSlice_eq_iterated (by positivity) hiB).1]
  rw [← (setIntegral_channelSlice_eq_iterated (by positivity) hiF).1] at hibp
  linarith [hibp, (integral_add hiA hiB).symm ▸ setIntegral_congr_fun
    (measurableSet_channelSlice _ _) hpt]

/-- Period-cell convective self-orthogonality:
`∫_0^{2πL} ∫_{-1}^1 ⟪(u · ∇) w, w⟫ = 0` for any horizontally `2πL`-periodic, impermeable,
classically divergence-free $C^1$ field `u` and periodic $C^1$ field `w`. -/
theorem integral_convective_advect_eq_zero {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 1 u U) (hw : ContDiffOn ℝ 1 w U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip u)
    (hu_per : IsHorizPeriodic L u) (hw_per : IsHorizPeriodic L w)
    (hu_top : ∀ x₁ : ℝ, u (pt2 x₁ 1) 1 = 0) (hu_bot : ∀ x₁ : ℝ, u (pt2 x₁ (-1)) 1 = 0) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪directionalConvection u w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) = 0 := by
  have hsk := integral_convective_test_eq_neg hL hU hstrip hu hw hw hdiv hu_per hw_per hw_per
    hu_top hu_bot
  have hcomm : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪w (pt2 x₁ x₂), directionalConvection u w (pt2 x₁ x₂)⟫_ℝ) =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪directionalConvection u w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ :=
    intervalIntegral.integral_congr fun x₁ _ ↦
      intervalIntegral.integral_congr fun x₂ _ ↦ real_inner_comm _ _
  linarith

/-- Period-cell $L^2$ orthogonality between a $2\pi L$-periodic $C^1$ scalar gradient $\nabla q$
and an impermeable, $2\pi L$-periodic, divergence-free $C^1$ vector field $\varphi$. -/
theorem integral_grad_inner_divFree_eq_zero {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hq : ContDiffOn ℝ 1 q U) (hφ : ContDiffOn ℝ 1 φ U)
    (hq_per : IsHorizPeriodic L q) (hφ_per : IsHorizPeriodic L φ)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip φ)
    (hφ_top : ∀ x₁ : ℝ, φ (pt2 x₁ 1) 1 = 0) (hφ_bot : ∀ x₁ : ℝ, φ (pt2 x₁ (-1)) 1 = 0) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪∇ q (pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ) = 0 := by
  let F (x : E2) : E2 := q x • φ x
  have hF_cd : ContDiffOn ℝ 1 F U := hq.smul hφ
  have hF_per : IsHorizPeriodic L F := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
    simp only [F, isHorizPeriodic_iff.1 hq_per x₁ x₂, isHorizPeriodic_iff.1 hφ_per x₁ x₂]
  have hibp := periodicCell_integral_div_eq hL.le hU hstrip hF_cd hF_per
  have hbd0 : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (F (pt2 x₁ 1) 1 - F (pt2 x₁ (-1)) 1)) = 0 :=
    (intervalIntegral.integral_congr fun x₁ _ ↦ by
      simp [F, hφ_top x₁, hφ_bot x₁]).trans intervalIntegral.integral_zero
  rw [hbd0] at hibp
  have hpt : ∀ x ∈ (periodicCell L : Set E2),
      (fderiv ℝ F x e₀) 0 + (fderiv ℝ F x e₁) 1 = ⟪∇ q x, φ x⟫_ℝ := by
    intro x hx
    have hx_cs := channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hx
    have hxU := hstrip (channelStrip_subset_closedChannelStrip hx_cs)
    have hdq := (hq.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hdφ := (hφ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hxU)
    have hfd : fderiv ℝ F x = q x • fderiv ℝ φ x + (fderiv ℝ q x).smulRight (φ x) :=
      (hdq.hasFDerivAt.smul hdφ.hasFDerivAt).fderiv
    have hdiv0 : (fderiv ℝ φ x e₀) 0 + (fderiv ℝ φ x e₁) 1 = 0 := by
      simpa only [pointwiseDiv_eq_coord_sum] using hdiv.pointwiseDiv_eq_zero hx_cs
    have hgrad : ⟪∇ q x, φ x⟫_ℝ = fderiv ℝ q x e₀ * φ x 0 + fderiv ℝ q x e₁ * φ x 1 := by
      rw [inner_gradient_left, show φ x = φ x 0 • e₀ + φ x 1 • e₁ by ext k; fin_cases k <;> simp]
      simp [smul_eq_mul, mul_comm]
    rw [hfd, hgrad]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination q x * hdiv0
  have hcF : ContinuousOn (fun x ↦ (fderiv ℝ F x e₀) 0 + (fderiv ℝ F x e₁) 1)
      closedChannelStrip :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      ((hF_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
      ((hF_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const))).mono hstrip
  have hcG : ContinuousOn (fun x ↦ ⟪∇ q x, φ x⟫_ℝ) closedChannelStrip :=
    (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hq.continuousOn_fderiv_of_isOpen hU le_rfl)).inner hφ.continuousOn).mono hstrip
  rw [← cell_eq_iterated hL.le hcF] at hibp
  rw [← cell_eq_iterated hL.le hcG, ← setIntegral_congr_fun (measurableSet_channelSlice _ _) hpt]
  exact hibp

private theorem contDiffOn_gradient_of_contDiffOn {U : Set E2} (hU : IsOpen U) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 2 f U) : ContDiffOn ℝ 1 (∇ f) U :=
  (InnerProductSpace.toDual ℝ E2).symm.contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2))

private theorem gradient_apply_coord (f : E2 → ℝ) (z : E2) (j : Fin 2) :
    (∇ f z) j = fderiv ℝ f z (EuclideanSpace.single j (1 : ℝ)) := by
  have hinn : ⟪∇ f z, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = (∇ f z) j := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases j <;> simp
  rw [← hinn, inner_gradient_left]

private theorem div_gradient_eq_laplacian {U : Set E2} (hU : IsOpen U) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ 2 f U) {z : E2} (hz : z ∈ U) :
    (fderiv ℝ (∇ f) z e₀) 0 + (fderiv ℝ (∇ f) z e₁) 1 = Δ f z := by
  have hf_fd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hg_da : DifferentiableAt ℝ (∇ f) z :=
    ((contDiffOn_gradient_of_contDiffOn hU hf).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hz)
  have hterm (j : Fin 2) :
      (fderiv ℝ (∇ f) z (EuclideanSpace.single j (1 : ℝ))) j =
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ))) z
          (EuclideanSpace.single j (1 : ℝ)) := by
    have heq : (fun y ↦ (∇ f y) j) = fun y ↦ fderiv ℝ f y (EuclideanSpace.single j (1 : ℝ)) :=
      funext fun y ↦ gradient_apply_coord f y j
    have hc := DFunLike.congr_fun
      (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z hg_da.hasFDerivAt).fderiv)
      (EuclideanSpace.single j (1 : ℝ))
    change fderiv ℝ (fun y ↦ (∇ f y) j) z (EuclideanSpace.single j (1 : ℝ)) =
      (fderiv ℝ (∇ f) z (EuclideanSpace.single j (1 : ℝ))) j at hc
    rw [← hc, heq]
  rw [hterm 0, hterm 1, laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
    hf_fd, Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply]

/-- Self-adjointness of the vector Laplacian on `periodicCell L` when the test field $\varphi$
vanishes in a neighborhood of the top and bottom walls $x_2 = \pm 1$. -/
theorem integral_laplacian_inner_eq_of_bdry_support {L : ℝ} (hL : 0 < L)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {u φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffOn ℝ 2 u U) (hφ : ContDiff ℝ 2 φ)
    (hu_per : IsHorizPeriodic L u) (hφ_per : IsHorizPeriodic L φ)
    {δ_supp : ℝ} (hδ : 0 < δ_supp)
    (hφ_supp : ∀ x₁ y : ℝ, 1 - δ_supp ≤ |y| → φ (pt2 x₁ y) = 0) :
    (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ⟪Δ u (pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ) =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪u (pt2 x₁ x₂), Δ φ (pt2 x₁ x₂)⟫_ℝ := by
  have hφ_cd : ContDiffOn ℝ 2 φ U := hφ.contDiffOn
  have hV_open : IsOpen {z : E2 | 1 - δ_supp < |z 1|} :=
    isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous)
  have hφ_nhds (x₁ y : ℝ) (hy : y = 1 ∨ y = -1) : φ =ᶠ[𝓝 (pt2 x₁ y)] 0 := by
    have hmem : pt2 x₁ y ∈ {z : E2 | 1 - δ_supp < |z 1|} := by
      rcases hy with rfl | rfl <;> simp [hδ]
    filter_upwards [hV_open.mem_nhds hmem] with z hz
    rw [← pt2_coords z]
    exact hφ_supp (z 0) (z 1) hz.le
  have hcomp (i : Fin 2) :
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        (φ (pt2 x₁ x₂) i * (Δ u (pt2 x₁ x₂)) i - u (pt2 x₁ x₂) i * (Δ φ (pt2 x₁ x₂)) i)) = 0 := by
    let ui : E2 → ℝ := fun y ↦ u y i
    let φi : E2 → ℝ := fun y ↦ φ y i
    let G : E2 → E2 := fun y ↦ φi y • ∇ ui y - ui y • ∇ φi y
    have hui_cd : ContDiffOn ℝ 2 ui U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hu
    have hφi_cd : ContDiffOn ℝ 2 φi U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hφ_cd
    have hG_cd : ContDiffOn ℝ 1 G U :=
      ((hφi_cd.of_le one_le_two).smul (contDiffOn_gradient_of_contDiffOn hU hui_cd)).sub
        ((hui_cd.of_le one_le_two).smul (contDiffOn_gradient_of_contDiffOn hU hφi_cd))
    have hui_per : IsHorizPeriodic L ui := isHorizPeriodic_iff.2 fun x₁ x₂ ↦
      congrArg (· i) (isHorizPeriodic_iff.1 hu_per x₁ x₂)
    have hφi_per : IsHorizPeriodic L φi := isHorizPeriodic_iff.2 fun x₁ x₂ ↦
      congrArg (· i) (isHorizPeriodic_iff.1 hφ_per x₁ x₂)
    have hG_per : IsHorizPeriodic L G := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
      simp only [G, isHorizPeriodic_iff.1 hφi_per x₁ x₂, isHorizPeriodic_iff.1 hui_per x₁ x₂,
        gradient, isHorizPeriodic_iff.1 hui_per.fderiv x₁ x₂,
        isHorizPeriodic_iff.1 hφi_per.fderiv x₁ x₂]
    have hibp := periodicCell_integral_div_eq hL.le hU hstrip hG_cd hG_per
    have hbdry0 (x₁ y : ℝ) (hy : y = 1 ∨ y = -1) : G (pt2 x₁ y) = 0 := by
      have hev : φi =ᶠ[𝓝 (pt2 x₁ y)] 0 := (hφ_nhds x₁ y hy).mono fun z hz ↦ by simp [φi, hz]
      simp [G, hev.eq_of_nhds, gradient, hev.fderiv_eq]
    have hrhs0 : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (G (pt2 x₁ 1) 1 - G (pt2 x₁ (-1)) 1)) = 0 :=
      (intervalIntegral.integral_congr fun x₁ _ ↦ by
        rw [hbdry0 x₁ 1 (Or.inl rfl), hbdry0 x₁ (-1) (Or.inr rfl)]; simp).trans
        intervalIntegral.integral_zero
    rw [hrhs0] at hibp
    have hpt : ∀ z ∈ (periodicCell L : Set E2),
        (fderiv ℝ G z e₀) 0 + (fderiv ℝ G z e₁) 1 = φ z i * (Δ u z) i - u z i * (Δ φ z) i := by
      intro z hz
      have hzU := hstrip (periodicCell_subset_closedChannelStrip L hz)
      have hda1 := ((hui_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hzU)
      have hda2 := ((hφi_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds hzU)
      have hdg1 := ((contDiffOn_gradient_of_contDiffOn hU hui_cd).differentiableOn
        one_ne_zero).differentiableAt (hU.mem_nhds hzU)
      have hdg2 := ((contDiffOn_gradient_of_contDiffOn hU hφi_cd).differentiableOn
        one_ne_zero).differentiableAt (hU.mem_nhds hzU)
      have hfd : fderiv ℝ G z =
          (φi z • fderiv ℝ (∇ ui) z + (fderiv ℝ φi z).smulRight (∇ ui z)) -
            (ui z • fderiv ℝ (∇ φi) z + (fderiv ℝ ui z).smulRight (∇ φi z)) :=
        ((hda2.hasFDerivAt.smul hdg1.hasFDerivAt).sub
          (hda1.hasFDerivAt.smul hdg2.hasFDerivAt)).fderiv
      have hdiv1 := div_gradient_eq_laplacian hU hui_cd hzU
      have hdiv2 := div_gradient_eq_laplacian hU hφi_cd hzU
      have hlap_u : Δ ui z = (Δ u z) i :=
        (hu.contDiffAt (hU.mem_nhds hzU)).laplacian_CLM_comp_left
          (l := EuclideanSpace.proj (𝕜 := ℝ) i)
      have hlap_φ : Δ φi z = (Δ φ z) i :=
        (hφ.contDiffAt (x := z)).laplacian_CLM_comp_left
          (l := EuclideanSpace.proj (𝕜 := ℝ) i)
      have hg10 := gradient_apply_coord ui z 0; have hg11 := gradient_apply_coord ui z 1
      have hg20 := gradient_apply_coord φi z 0; have hg21 := gradient_apply_coord φi z 1
      rw [hfd]
      simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      dsimp only [e₀, e₁] at hdiv1 hdiv2 hg10 hg11 hg20 hg21 ⊢
      rw [← hlap_u, ← hlap_φ, ← hdiv1, ← hdiv2, ← hg10, ← hg11, ← hg20, ← hg21]
      dsimp only [ui, φi]; ring
    have hcG : ContinuousOn (fun z ↦ (fderiv ℝ G z e₀) 0 + (fderiv ℝ G z e₁) 1)
        closedChannelStrip :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((hG_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn
        ((hG_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply
          continuousOn_const))).mono hstrip
    have hu_fd := hu.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
    have hcRHS : ContinuousOn (fun z ↦ φ z i * (Δ u z) i - u z i * (Δ φ z) i)
        closedChannelStrip :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hφ_cd.continuousOn).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (continuousOn_laplacian_of_contDiffOn hU hu_fd))).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu.continuousOn).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          hφ.continuous_laplacian.continuousOn))).mono hstrip
    rw [← cell_eq_iterated hL.le hcG] at hibp
    rw [← cell_eq_iterated hL.le hcRHS,
      ← setIntegral_congr_fun (measurableSet_channelSlice _ _) hpt]
    exact hibp
  have hu_fd := hu.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
  have hcL : ContinuousOn (fun z ↦ ⟪Δ u z, φ z⟫_ℝ) closedChannelStrip :=
    ((continuousOn_laplacian_of_contDiffOn hU hu_fd).inner hφ_cd.continuousOn).mono hstrip
  have hcR : ContinuousOn (fun z ↦ ⟪u z, Δ φ z⟫_ℝ) closedChannelStrip :=
    (hu.continuousOn.mono hstrip).inner hφ.continuous_laplacian.continuousOn
  have hc_term (i : Fin 2) : ContinuousOn
      (fun z ↦ φ z i * (Δ u z) i - u z i * (Δ φ z) i) closedChannelStrip :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hφ_cd.continuousOn).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (continuousOn_laplacian_of_contDiffOn hU hu_fd))).sub
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hu.continuousOn).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        hφ.continuous_laplacian.continuousOn))).mono hstrip
  have hiL := integrableOn_periodicCell_of_continuousOn L hcL
  have hiR := integrableOn_periodicCell_of_continuousOn L hcR
  have hi0 := integrableOn_periodicCell_of_continuousOn L (hc_term 0)
  have hi1 := integrableOn_periodicCell_of_continuousOn L (hc_term 1)
  have hdiff_eq : (∫ z in (periodicCell L : Set E2), (⟪Δ u z, φ z⟫_ℝ - ⟪u z, Δ φ z⟫_ℝ)) =
      (∫ z in (periodicCell L : Set E2), (φ z 0 * (Δ u z) 0 - u z 0 * (Δ φ z) 0)) +
        ∫ z in (periodicCell L : Set E2), (φ z 1 * (Δ u z) 1 - u z 1 * (Δ φ z) 1) := by
    rw [← integral_add hi0 hi1]
    refine setIntegral_congr_fun (measurableSet_channelSlice _ _) fun z _ ↦ ?_
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]; ring
  have h0_s := (cell_eq_iterated hL.le (hc_term 0)).trans (hcomp 0)
  have h1_s := (cell_eq_iterated hL.le (hc_term 1)).trans (hcomp 1)
  rw [← cell_eq_iterated hL.le hcL, ← cell_eq_iterated hL.le hcR]
  have hsub0 : ∫ z in (periodicCell L : Set E2), (⟪Δ u z, φ z⟫_ℝ - ⟪u z, Δ φ z⟫_ℝ) = 0 := by
    linarith [hdiff_eq, h0_s, h1_s]
  rw [integral_sub hiL hiR] at hsub0; linarith

/-! ### Orthogonal-complement Poincaré dissipation bound -/

private def cellGradSq (L : ℝ) (v : E2 → E2) : ℝ :=
  ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
    ∑ i : Fin 2, ∑ l : Fin 2, ((fderiv ℝ v (pt2 x₁ x₂) (EuclideanSpace.single l 1)) i) ^ 2

private theorem cellGradSq_nonneg {L : ℝ} (hL : 0 ≤ L) (v : E2 → E2) : 0 ≤ cellGradSq L v :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem continuousOn_cellGradSq_integrand {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {v : E2 → E2} (hv : ContDiffOn ℝ 1 v U) :
    ContinuousOn (fun z ↦ ∑ i : Fin 2, ∑ l : Fin 2,
      ((fderiv ℝ v z (EuclideanSpace.single l 1)) i) ^ 2) closedChannelStrip := by
  have hc (i l : Fin 2) : ContinuousOn (fun z ↦
      ((fderiv ℝ v z (EuclideanSpace.single l (1 : ℝ))) i) ^ 2) closedChannelStrip :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      ((hv.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).pow 2).mono
      hstrip
  simp only [Fin.sum_univ_two]
  exact ((hc 0 0).add (hc 0 1)).add ((hc 1 0).add (hc 1 1))

private theorem poincare_grad_perp_le {L : ℝ} (hL : 0 < L) {M : ℕ} (φ : Fin M → E2 → E2)
    (hφ_cd : ∀ j, ContDiff ℝ 1 (φ j)) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} (hw : ContDiffOn ℝ 1 w U) (c : Fin M → ℝ) :
    let w_proj : E2 → E2 := fun z ↦ ∑ j : Fin M, c j • φ j z
    cellGradSq L (w - w_proj) ≤
      2 * cellGradSq L w + 2 * (∑ j : Fin M, cellGradSq L (φ j)) * ∑ j : Fin M, c j ^ 2 := by
  intro w_proj
  let w_perp := w - w_proj
  have hproj_cd : ContDiff ℝ 1 w_proj := ContDiff.sum fun j _ ↦ (hφ_cd j).const_smul (c j)
  have hw_perp_cd : ContDiffOn ℝ 1 w_perp U := hw.sub hproj_cd.contDiffOn
  have hproj_fd (z : E2) : fderiv ℝ w_proj z = ∑ j : Fin M, c j • fderiv ℝ (φ j) z := by
    have hda (j : Fin M) : DifferentiableAt ℝ (fun y ↦ c j • φ j y) z :=
      ((hφ_cd j).const_smul (c j)).differentiable one_ne_zero z
    rw [show w_proj = fun y ↦ ∑ j : Fin M, c j • φ j y from rfl, fderiv_fun_sum fun j _ ↦ hda j]
    exact Finset.sum_congr rfl fun j _ ↦
      fderiv_const_smul ((hφ_cd j).differentiable one_ne_zero z) (c j)
  let gw (v : E2 → E2) (z : E2) : ℝ :=
    ∑ i : Fin 2, ∑ l : Fin 2, ((fderiv ℝ v z (EuclideanSpace.single l 1)) i) ^ 2
  have hi_gp := integrableOn_periodicCell_of_continuousOn L
    (continuousOn_cellGradSq_integrand hU hstrip hw_perp_cd)
  have hi_gw := integrableOn_periodicCell_of_continuousOn L
    (continuousOn_cellGradSq_integrand hU hstrip hw)
  have hi_gφ (j : Fin M) := integrableOn_periodicCell_of_continuousOn L
    (continuousOn_cellGradSq_integrand isOpen_univ (Set.subset_univ _) (hφ_cd j).contDiffOn)
  have hpt : ∀ z ∈ (periodicCell L : Set E2),
      gw w_perp z ≤ 2 * gw w z + (2 * ∑ j : Fin M, c j ^ 2) * ∑ j : Fin M, gw (φ j) z := by
    intro z hz
    have hdw := (hw.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hstrip (periodicCell_subset_closedChannelStrip L hz)))
    have hfd_p : fderiv ℝ w_perp z = fderiv ℝ w z - ∑ j : Fin M, c j • fderiv ℝ (φ j) z := by
      rw [fderiv_sub hdw (hproj_cd.differentiable one_ne_zero z), hproj_fd z]
    have hterm (i l : Fin 2) :
        ((fderiv ℝ w_perp z (EuclideanSpace.single l (1 : ℝ))) i) ^ 2 ≤
          2 * ((fderiv ℝ w z (EuclideanSpace.single l (1 : ℝ))) i) ^ 2 +
          (2 * ∑ j : Fin M, c j ^ 2) *
            ∑ j : Fin M, ((fderiv ℝ (φ j) z (EuclideanSpace.single l (1 : ℝ))) i) ^ 2 := by
      have hval : (fderiv ℝ w_perp z (EuclideanSpace.single l (1 : ℝ))) i =
          (fderiv ℝ w z (EuclideanSpace.single l (1 : ℝ))) i -
            ∑ j : Fin M, c j * (fderiv ℝ (φ j) z (EuclideanSpace.single l (1 : ℝ))) i := by
        rw [hfd_p]
        simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, PiLp.sub_apply,
          WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul]
      have hsq2 : ((fderiv ℝ w z (EuclideanSpace.single l (1 : ℝ))) i -
            ∑ j : Fin M, c j * (fderiv ℝ (φ j) z (EuclideanSpace.single l (1 : ℝ))) i) ^ 2 ≤
          2 * ((fderiv ℝ w z (EuclideanSpace.single l (1 : ℝ))) i) ^ 2 +
          2 * (∑ j : Fin M, c j * (fderiv ℝ (φ j) z (EuclideanSpace.single l (1 : ℝ))) i) ^ 2 :=
        by linarith [sq_nonneg ((fderiv ℝ w z (EuclideanSpace.single l (1 : ℝ))) i +
          ∑ j : Fin M, c j * (fderiv ℝ (φ j) z (EuclideanSpace.single l (1 : ℝ))) i)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c
        (fun j ↦ (fderiv ℝ (φ j) z (EuclideanSpace.single l (1 : ℝ))) i)
      rw [hval]; nlinarith [hsq2, hcs]
    dsimp only [gw]
    calc ∑ i : Fin 2, ∑ l : Fin 2, ((fderiv ℝ w_perp z (EuclideanSpace.single l 1)) i) ^ 2
        ≤ ∑ i : Fin 2, ∑ l : Fin 2,
            (2 * ((fderiv ℝ w z (EuclideanSpace.single l 1)) i) ^ 2 +
            (2 * ∑ j : Fin M, c j ^ 2) *
              ∑ j : Fin M, ((fderiv ℝ (φ j) z (EuclideanSpace.single l 1)) i) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ hterm i l
      _ = 2 * gw w z + (2 * ∑ j : Fin M, c j ^ 2) * ∑ j : Fin M, gw (φ j) z := by
          dsimp only [gw]; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; congr 2
          calc ∑ i : Fin 2, ∑ l : Fin 2,
                  ∑ j : Fin M, ((fderiv ℝ (φ j) z (EuclideanSpace.single l 1)) i) ^ 2
              = ∑ i : Fin 2, ∑ j : Fin M, ∑ l : Fin 2,
                  ((fderiv ℝ (φ j) z (EuclideanSpace.single l 1)) i) ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_comm
  have hsum_int : IntegrableOn (fun z ↦ ∑ j : Fin M, gw (φ j) z)
      (periodicCell L : Set E2) volume := integrable_finsetSum Finset.univ fun j _ ↦ hi_gφ j
  have hmono := setIntegral_mono_on hi_gp
    ((hi_gw.const_mul 2).add (hsum_int.const_mul (2 * ∑ j : Fin M, c j ^ 2)))
    (measurableSet_channelSlice _ _) hpt
  dsimp only [Pi.add_apply] at hmono
  have hrhs : ∫ z in (periodicCell L : Set E2),
      (2 * gw w z + (2 * ∑ j : Fin M, c j ^ 2) * ∑ j : Fin M, gw (φ j) z) =
      2 * cellGradSq L w + (2 * ∑ j : Fin M, cellGradSq L (φ j)) * ∑ j : Fin M, c j ^ 2 := by
    rw [integral_add (hi_gw.const_mul 2) (hsum_int.const_mul (2 * ∑ j : Fin M, c j ^ 2)),
      integral_const_mul, integral_const_mul,
      cell_eq_iterated hL.le (continuousOn_cellGradSq_integrand hU hstrip hw),
      integral_finsetSum Finset.univ fun j _ ↦ hi_gφ j]
    have hG_eq : ∑ j : Fin M, ∫ z in (periodicCell L : Set E2), gw (φ j) z =
        ∑ j : Fin M, cellGradSq L (φ j) :=
      Finset.sum_congr rfl fun j _ ↦
        cell_eq_iterated hL.le (continuousOn_cellGradSq_integrand isOpen_univ (Set.subset_univ _)
          (hφ_cd j).contDiffOn)
    change 2 * cellGradSq L w + (2 * ∑ j : Fin M, c j ^ 2) *
        ∑ j : Fin M, ∫ z in (periodicCell L : Set E2), gw (φ j) z =
      2 * cellGradSq L w + (2 * ∑ j : Fin M, cellGradSq L (φ j)) * ∑ j : Fin M, c j ^ 2
    rw [hG_eq]; ring
  dsimp only [cellGradSq]
  rw [← cell_eq_iterated hL.le (continuousOn_cellGradSq_integrand hU hstrip hw_perp_cd)]
  exact hmono.trans_eq hrhs

/-- **Finite-Mode Poincaré Dissipation Inequality.** For every `L > 0`, `α > 0`, and `K : ℝ`,
there exist `M` smooth, horizontally `2πL`-periodic, divergence-free, vertically compactly
supported orthonormal modes `φ_0, ..., φ_{M-1}` and a projection constant `C_proj ≥ 0` such that
every impermeable `C^1` divergence-free periodic velocity field `w` satisfies
`-α ‖∇w‖_{L^2}^2 + K ‖w‖_{L^2}^2 ≤ -‖w‖_{L^2}^2 + C_proj ∑_j ⟪w, φ_j⟫_{L^2}^2`. -/
theorem orthogonal_complement_poincare_dissipation {L α : ℝ} (hL : 0 < L) (hα : 0 < α)
    (K : ℝ) :
    ∃ (M : ℕ)
      (φ : Fin M → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (δ_supp C_proj : ℝ),
      0 < δ_supp ∧ δ_supp < 1 ∧ 0 ≤ C_proj ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j)) ∧
      (∀ j, IsHorizPeriodic L (φ j)) ∧
      (∀ j, IsClassicalDivergenceFreeOn Set.univ (φ j)) ∧
      (∀ j x₁ y, 1 - δ_supp ≤ |y| → φ j (pt2 x₁ y) = 0) ∧
      (∀ {U : Set (EuclideanSpace ℝ (Fin 2))}
        {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
        IsOpen U → closedChannelStrip ⊆ U →
        ContDiffOn ℝ 1 w U →
        IsHorizPeriodic L w →
        IsClassicalDivergenceFreeOn channelStrip w →
        (∀ x₁ : ℝ, w (pt2 x₁ 1) 1 = 0 ∧ w (pt2 x₁ (-1)) 1 = 0) →
        -α * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ∑ i : Fin 2, ∑ l : Fin 2,
            ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single l 1)) i) ^ 2) +
          K * cellL2NormSq L w ≤
          -cellL2NormSq L w +
            C_proj * ∑ j : Fin M, (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
              ⟪w (pt2 x₁ x₂), φ j (pt2 x₁ x₂)⟫_ℝ) ^ 2) := by
  let M₁ : ℝ := max K 0 + 1
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith [le_max_right K 0]
  let η : ℝ := (α / 2) / M₁
  have hη : 0 < η := by positivity
  obtain ⟨M, φ, δ_supp, hδ_pos, hδ_lt, hφ_cd, hφ_per, hφ_div, hφ_supp, hφ_orth, hpoinc⟩ :=
    exists_orthonormal_divFree_poincare_modes hL hη
  let G : ℝ := ∑ j : Fin M, cellGradSq L (φ j)
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun j _ ↦ cellGradSq_nonneg hL.le (φ j)
  let C_proj : ℝ := M₁ + α * G
  refine ⟨M, φ, δ_supp, C_proj, hδ_pos, hδ_lt, by positivity, hφ_cd, hφ_per, hφ_div, hφ_supp, ?_⟩
  intro U w hU hstrip hw hw_per hdiv hw_bdry
  let c : Fin M → ℝ := fun j ↦
    ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, ⟪w (pt2 x₁ x₂), φ j (pt2 x₁ x₂)⟫_ℝ
  let w_proj : E2 → E2 := fun z ↦ ∑ j : Fin M, c j • φ j z
  let w_perp : E2 → E2 := w - w_proj
  have hφ_cd1 (j : Fin M) : ContDiff ℝ 1 (φ j) := (hφ_cd j).of_le (by simp)
  have hproj_cd : ContDiff ℝ 1 w_proj := ContDiff.sum fun j _ ↦ (hφ_cd1 j).const_smul (c j)
  have hw_perp_cd : ContDiffOn ℝ 1 w_perp U := hw.sub hproj_cd.contDiffOn
  have hw_perp_per : IsHorizPeriodic L w_perp := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
    simp only [w_perp, w_proj, Pi.sub_apply, isHorizPeriodic_iff.1 hw_per x₁ x₂]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [isHorizPeriodic_iff.1 (hφ_per j) x₁ x₂]
  have hw_perp_div : IsClassicalDivergenceFreeOn channelStrip w_perp := by
    refine isClassicalDivergenceFreeOn_iff.2
      ⟨(hw_perp_cd.differentiableOn one_ne_zero).mono
        (channelStrip_subset_closedChannelStrip.trans hstrip), fun z hz ↦ ?_⟩
    have hdw := (hw.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hstrip (channelStrip_subset_closedChannelStrip hz)))
    have hda (j : Fin M) : DifferentiableAt ℝ (fun y ↦ c j • φ j y) z :=
      ((hφ_cd1 j).const_smul (c j)).differentiable one_ne_zero z
    have hproj_fd : fderiv ℝ w_proj z = ∑ j : Fin M, c j • fderiv ℝ (φ j) z := by
      rw [show w_proj = fun y ↦ ∑ j : Fin M, c j • φ j y from rfl,
        fderiv_fun_sum fun j _ ↦ hda j]
      exact Finset.sum_congr rfl fun j _ ↦
        fderiv_const_smul ((hφ_cd1 j).differentiable one_ne_zero z) (c j)
    rw [pointwiseDiv_eq_coord_sum]
    change (fderiv ℝ (w - w_proj) z e₀) 0 + (fderiv ℝ (w - w_proj) z e₁) 1 = 0
    rw [fderiv_sub hdw (hproj_cd.differentiable one_ne_zero z), hproj_fd]
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, PiLp.sub_apply,
      WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul]
    have hw_d := hdiv.pointwiseDiv_eq_zero hz
    have hφ_d (j : Fin M) := (hφ_div j).pointwiseDiv_eq_zero (Set.mem_univ z)
    simp_rw [pointwiseDiv_eq_coord_sum] at hw_d hφ_d
    have hsum : (∑ j : Fin M, c j * (fderiv ℝ (φ j) z e₀) 0) +
        (∑ j : Fin M, c j * (fderiv ℝ (φ j) z e₁) 1) =
        ∑ j : Fin M, c j * ((fderiv ℝ (φ j) z e₀) 0 + (fderiv ℝ (φ j) z e₁) 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [e₀, e₁] at hw_d hφ_d hsum ⊢
    have h0 : ∑ j : Fin M, c j * ((fderiv ℝ (φ j) z e₀) 0 + (fderiv ℝ (φ j) z e₁) 1) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hφ_d j, mul_zero]
    linarith [hw_d, hsum, h0]
  have hw_perp_bdry : ∀ x₁ : ℝ, w_perp (pt2 x₁ 1) 1 = 0 ∧ w_perp (pt2 x₁ (-1)) 1 = 0 := fun x₁ ↦ by
    have h1 : w_proj (pt2 x₁ 1) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [hφ_supp j x₁ 1 (by rw [abs_one]; linarith), smul_zero]
    have hm1 : w_proj (pt2 x₁ (-1)) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [hφ_supp j x₁ (-1) (by rw [abs_neg, abs_one]; linarith), smul_zero]
    simp [w_perp, (hw_bdry x₁).1, (hw_bdry x₁).2, h1, hm1]
  have hi_wf (j : Fin M) := integrableOn_periodicCell_of_continuousOn L
    ((hw.continuousOn.mono hstrip).inner (hφ_cd1 j).continuous.continuousOn)
  have hi_ff (j k : Fin M) := integrableOn_periodicCell_of_continuousOn L
    ((hφ_cd1 j).continuous.continuousOn.inner (hφ_cd1 k).continuous.continuousOn)
  have hcell_wf (j : Fin M) : ∫ z in (periodicCell L : Set E2), ⟪w z, φ j z⟫_ℝ = c j :=
    cell_eq_iterated hL.le ((hw.continuousOn.mono hstrip).inner (hφ_cd1 j).continuous.continuousOn)
  have hcell_ff (j k : Fin M) :
      ∫ z in (periodicCell L : Set E2), ⟪φ j z, φ k z⟫_ℝ = if j = k then 1 else 0 :=
    (cell_eq_iterated hL.le
      ((hφ_cd1 j).continuous.continuousOn.inner (hφ_cd1 k).continuous.continuousOn)).trans
      (hφ_orth j k)
  have hw_perp_orth : ∀ k : Fin M,
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪w_perp (pt2 x₁ x₂), φ k (pt2 x₁ x₂)⟫_ℝ = 0 := fun k ↦ by
    rw [← cell_eq_iterated hL.le
      ((hw_perp_cd.continuousOn.mono hstrip).inner (hφ_cd1 k).continuous.continuousOn)]
    have hpt : ∀ z ∈ (periodicCell L : Set E2),
        ⟪w_perp z, φ k z⟫_ℝ = ⟪w z, φ k z⟫_ℝ - ∑ j : Fin M, c j * ⟪φ j z, φ k z⟫_ℝ := fun z _ ↦ by
      simp [w_perp, w_proj, inner_sub_left, sum_inner, real_inner_smul_left]
    rw [setIntegral_congr_fun (measurableSet_channelSlice _ _) hpt,
      integral_sub (hi_wf k) (integrable_finsetSum Finset.univ fun j _ ↦ (hi_ff j k).const_mul _),
      integral_finsetSum Finset.univ fun j _ ↦ (hi_ff j k).const_mul _]
    simp_rw [integral_const_mul, hcell_wf k, hcell_ff _ k, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]
  have hpoinc_perp : cellL2NormSq L w_perp ≤ η * cellGradSq L w_perp :=
    hpoinc hU hstrip hw_perp_cd hw_perp_per hw_perp_div hw_perp_bdry hw_perp_orth
  have hL2_exp : cellL2NormSq L w_perp = cellL2NormSq L w - ∑ j : Fin M, c j ^ 2 := by
    have hi_w := integrableOn_periodicCell_of_continuousOn L
      (continuousOn_norm_sq (hw.continuousOn.mono hstrip))
    have hi_mix := integrableOn_periodicCell_of_continuousOn L
      (((hw.continuousOn.mono hstrip).inner hproj_cd.continuous.continuousOn).const_mul 2)
    have hi_p2 := integrableOn_periodicCell_of_continuousOn L
      (continuousOn_norm_sq hproj_cd.continuous.continuousOn)
    have hint_mix : ∫ z in (periodicCell L : Set E2), 2 * ⟪w z, w_proj z⟫_ℝ =
        2 * ∑ j : Fin M, c j ^ 2 := by
      have hpt : ∀ z ∈ (periodicCell L : Set E2),
          2 * ⟪w z, w_proj z⟫_ℝ = 2 * ∑ j : Fin M, c j * ⟪w z, φ j z⟫_ℝ := fun z _ ↦ by
        simp [w_proj, inner_sum, real_inner_smul_right]
      rw [setIntegral_congr_fun (measurableSet_channelSlice _ _) hpt, integral_const_mul,
        integral_finsetSum Finset.univ fun j _ ↦ (hi_wf j).const_mul _]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, hcell_wf j, sq]
    have hint_p2 : ∫ z in (periodicCell L : Set E2), ‖w_proj z‖ ^ 2 = ∑ j : Fin M, c j ^ 2 := by
      have hpt : ∀ z ∈ (periodicCell L : Set E2),
          ‖w_proj z‖ ^ 2 = ∑ j : Fin M, ∑ k : Fin M, (c j * c k) * ⟪φ j z, φ k z⟫_ℝ :=
        fun z _ ↦ by
          rw [← real_inner_self_eq_norm_sq]
          simp only [w_proj, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            rw [real_inner_comm (φ k z) (φ j z)]; ring
      rw [setIntegral_congr_fun (measurableSet_channelSlice _ _) hpt,
        integral_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ (hi_ff j k).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun k _ ↦ (hi_ff j k).const_mul _]
      simp_rw [integral_const_mul, hcell_ff j _, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]
    have hpt_sq : ∀ z ∈ (periodicCell L : Set E2),
        ‖w_perp z‖ ^ 2 = ‖w z‖ ^ 2 - 2 * ⟪w z, w_proj z⟫_ℝ + ‖w_proj z‖ ^ 2 := fun z _ ↦
      norm_sub_sq_real (w z) (w_proj z)
    have hi_sub : IntegrableOn (fun z ↦ ‖w z‖ ^ 2 - 2 * ⟪w z, w_proj z⟫_ℝ)
        (periodicCell L : Set E2) volume := hi_w.sub hi_mix
    rw [cellL2NormSq_apply, ← cell_eq_iterated hL.le
        (continuousOn_norm_sq (hw_perp_cd.continuousOn.mono hstrip)),
      cellL2NormSq_apply, ← cell_eq_iterated hL.le (continuousOn_norm_sq (hw.continuousOn.mono
        hstrip)), setIntegral_congr_fun (measurableSet_channelSlice _ _) hpt_sq,
      integral_add hi_sub hi_p2, integral_sub hi_w hi_mix, hint_mix, hint_p2]
    ring
  have hgrad_bd : cellGradSq L w_perp ≤ 2 * cellGradSq L w + 2 * G * ∑ j : Fin M, c j ^ 2 :=
    poincare_grad_perp_le hL φ hφ_cd1 hU hstrip hw c
  have h1 : cellL2NormSq L w - ∑ j : Fin M, c j ^ 2 ≤
      η * (2 * cellGradSq L w + 2 * G * ∑ j : Fin M, c j ^ 2) :=
    hL2_exp ▸ hpoinc_perp.trans (mul_le_mul_of_nonneg_left hgrad_bd hη.le)
  have hMη : M₁ * η = α / 2 := by dsimp [η]; field_simp [hM₁_pos.ne']
  have h3 : M₁ * cellL2NormSq L w - M₁ * ∑ j : Fin M, c j ^ 2 ≤
      α * cellGradSq L w + α * G * ∑ j : Fin M, c j ^ 2 := by
    calc M₁ * cellL2NormSq L w - M₁ * ∑ j : Fin M, c j ^ 2
        = M₁ * (cellL2NormSq L w - ∑ j : Fin M, c j ^ 2) := by ring
      _ ≤ M₁ * (η * (2 * cellGradSq L w + 2 * G * ∑ j : Fin M, c j ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 hM₁_pos.le
      _ = α * cellGradSq L w + α * G * ∑ j : Fin M, c j ^ 2 := by
          rw [← mul_assoc, hMη]; ring
  have hK_le : K * cellL2NormSq L w + cellL2NormSq L w ≤ M₁ * cellL2NormSq L w := by
    have hKm : K + 1 ≤ M₁ := by dsimp [M₁]; linarith [le_max_left K 0]
    nlinarith [cellL2NormSq_nonneg hL.le w]
  change -α * cellGradSq L w + K * cellL2NormSq L w ≤
    -cellL2NormSq L w + C_proj * ∑ j : Fin M, c j ^ 2
  dsimp only [C_proj]; linarith [h3, hK_le]

/-! ### Time continuity and differentiability of mode projections -/

/-- Time continuity of the period-cell inner product $t \mapsto \int_0^{2\pi L} \int_{-1}^1
\langle u(t, x_1, x_2), \varphi(x_1, x_2) \rangle\,dx_2\,dx_1$ on $[0, \infty)$ for any global
periodic Navier-slip solution `(u, q)` and any `φ` continuous on `closedChannelStrip`. -/
theorem continuous_cellInner_test_of_sol {L μ : ℝ} (hL : 0 < L) {Ξ : ℝ × ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsol : IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q)
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ_cont : ContinuousOn φ closedChannelStrip) :
    Continuous (fun t : Set.Ici (0 : ℝ) ↦
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪u (t.val, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ) := by
  obtain ⟨_, _, _, _, _, ⟨hH2, hcont⟩⟩ := isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  let μL := volume.restrict (periodicCell L : Set E2)
  have hφ_mem (i : Fin 2) : MemLp (fun x ↦ φ x i) 2 μL :=
    memLp_periodicCell L ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hφ_cont)
  let gLp (i : Fin 2) : Lp ℝ 2 μL := (hφ_mem i).toLp (fun x ↦ φ x i)
  have heq : (fun t : Set.Ici (0 : ℝ) ↦
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪u (t.val, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ) =
      fun t ↦ ⟪Wkp.valueL 2 (cellH2Vec L (hH2 t) 0), gLp 0⟫_ℝ +
        ⟪Wkp.valueL 2 (cellH2Vec L (hH2 t) 1), gLp 1⟫_ℝ := by
    ext t
    have hi_ae (i : Fin 2) :
        (Wkp.value 2 (cellH2Vec L (hH2 t) i) : E2 → ℝ) =ᵐ[μL] fun x ↦ u (t.val, x) i := by
      filter_upwards [value_sliceWkp_ae (isInChannelH2_iff.1 (hH2 t) i) 0
        (2 * Real.pi * L)] with x hx
      rw [cellH2Vec_apply, hx]
    have hi_mul (i : Fin 2) : Integrable (fun x ↦ u (t.val, x) i * φ x i) μL :=
      ((Lp.memLp (Wkp.value 2 (cellH2Vec L (hH2 t) i))).ae_eq (hi_ae i)).integrable_mul
        (hφ_mem i)
    have hi_tot : IntegrableOn (fun x ↦ ⟪u (t.val, x), φ x⟫_ℝ)
        (periodicCell L : Set E2) volume := by
      have hfn : (fun x ↦ ⟪u (t.val, x), φ x⟫_ℝ) =
          fun x ↦ u (t.val, x) 0 * φ x 0 + u (t.val, x) 1 * φ x 1 := funext fun x ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
      rw [IntegrableOn, hfn]; exact (hi_mul 0).add (hi_mul 1)
    have hinner_eq (i : Fin 2) :
        ⟪Wkp.valueL 2 (cellH2Vec L (hH2 t) i), gLp i⟫_ℝ =
          ∫ x in (periodicCell L : Set E2), u (t.val, x) i * φ x i := by
      rw [L2.inner_def, Wkp.valueL_apply 2]
      refine integral_congr_ae ?_
      filter_upwards [hi_ae i, MemLp.coeFn_toLp (hφ_mem i)] with x hx1 hx2
      rw [hx1, hx2]; simp [mul_comm]
    rw [← (setIntegral_channelSlice_eq_iterated (c := 0) (d := 2 * Real.pi * L)
      (by positivity) hi_tot).1, hinner_eq 0, hinner_eq 1, ← integral_add (hi_mul 0) (hi_mul 1)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  rw [heq]
  exact ((Wkp.valueL 2).continuous.comp ((continuous_apply 0).comp hcont) |>.inner
    continuous_const).add
    ((Wkp.valueL 2).continuous.comp ((continuous_apply 1).comp hcont) |>.inner continuous_const)

private theorem hasDerivAt_cellInner_test_aux {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {u : ℝ × E2 → E2}
    (hu_cd : ContDiffOn ℝ 2 u (Set.Ioi (0 : ℝ) ×ˢ U)) {φ : E2 → E2} (hφ : ContDiff ℝ 2 φ)
    {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt
      (fun τ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪u (τ, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ)
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪deriv (fun s ↦ u (s, pt2 x₁ x₂)) σ, φ (pt2 x₁ x₂)⟫_ℝ) σ := by
  let K : Set E2 :=
    (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi * L) ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image contDiff_pt2_uncurry.continuous
  have hK_U : K ⊆ U := by
    rintro _ ⟨⟨_, _⟩, ⟨_, h⟩, rfl⟩
    exact hstrip (mem_closedChannelStrip_iff.2 (by simpa [pt2_apply_one] using h))
  have hcell_sub : (periodicCell L : Set E2) ⊆ K := fun z hz ↦ by
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hz
    exact ⟨(z 0, z 1), ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩, pt2_coords z⟩
  let s : Set ℝ := Set.Icc (σ / 2) (σ + 1)
  have hs_nhds : s ∈ 𝓝 σ := Icc_mem_nhds (by linarith) (by linarith)
  have hs_pos : s ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le (half_pos hσ) ht.1
  have hda (t : ℝ) (ht : 0 < t) (z : E2) (hz : z ∈ U) : DifferentiableAt ℝ (fun τ ↦ u (τ, z)) t :=
    ((hu_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_Ioi.prod hU).mem_nhds ⟨Set.mem_Ioi.2 ht, hz⟩) |>.comp t
      (hasFDerivAt_prodMk_left t z).differentiableAt
  have hv_dt_cont : ContinuousOn (fun p : ℝ × E2 ↦ fderiv ℝ u p (1, 0)) (s ×ˢ K) :=
    ((hu_cd.fderiv_of_isOpen (isOpen_Ioi.prod hU) (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)).continuousOn
      |>.clm_apply continuousOn_const).mono (Set.prod_mono hs_pos hK_U)
  obtain ⟨Md, hMd⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hv_dt_cont
  obtain ⟨Mφ, hMφ⟩ := hK.exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hdt_eq (t : ℝ) (ht : 0 < t) (z : E2) (hz : z ∈ U) :
      deriv (fun τ ↦ u (τ, z)) t = fderiv ℝ u (t, z) (1, 0) := by
    have hdf : DifferentiableAt ℝ u (t, z) :=
      ((hu_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_Ioi.prod hU).mem_nhds ⟨Set.mem_Ioi.2 ht, hz⟩)
    exact (hdf.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t z)).hasDerivAt.deriv.trans (by simp)
  have hderiv_pt : ∀ t ∈ s, ∀ z ∈ K,
      HasDerivAt (fun τ ↦ ⟪u (τ, z), φ z⟫_ℝ) ⟪deriv (fun τ ↦ u (τ, z)) t, φ z⟫_ℝ t :=
    fun t ht z hz ↦ by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm (φ z)] using
        (innerSL ℝ (φ z)).hasFDerivAt.comp_hasDerivAt t
          (hda t (hs_pos ht) z (hK_U hz)).hasDerivAt
  have hderiv_bound : ∀ z ∈ (periodicCell L : Set E2), ∀ t ∈ s,
      ‖⟪deriv (fun τ ↦ u (τ, z)) t, φ z⟫_ℝ‖ ≤ max Md 0 * max Mφ 0 := by
    intro z hz t ht; have hzK := hcell_sub hz
    have h1 : ‖deriv (fun τ ↦ u (τ, z)) t‖ ≤ max Md 0 := by
      rw [hdt_eq t (hs_pos ht) z (hK_U hzK)]; exact (hMd (t, z) ⟨ht, hzK⟩).trans (le_max_left _ _)
    have h2 : ‖φ z‖ ≤ max Mφ 0 := (hMφ z hzK).trans (le_max_left _ _)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _))
  let μL := volume.restrict (periodicCell L : Set E2)
  have hfin : MeasureTheory.IsFiniteMeasure μL :=
    isFiniteMeasure_restrict.2 (isBounded_channelSlice 0 (2 * Real.pi * L)).measure_lt_top.ne
  have hF_meas : ∀ᶠ t in 𝓝 σ, AEStronglyMeasurable (fun z ↦ ⟪u (t, z), φ z⟫_ℝ) μL := by
    filter_upwards [isOpen_Ioi.mem_nhds hσ] with t ht
    exact ((hu_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx ↦ ⟨ht, hstrip (periodicCell_subset_closedChannelStrip L hx)⟩)).inner
      hφ.continuous.continuousOn).aestronglyMeasurable (periodicCell L).isOpen.measurableSet
  have hF_int : Integrable (fun z ↦ ⟪u (σ, z), φ z⟫_ℝ) μL :=
    integrableOn_periodicCell_of_continuousOn L ((hu_cd.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ hx ↦ ⟨hσ, hstrip hx⟩)).inner
      hφ.continuous.continuousOn)
  have hc_Fp0 : ContinuousOn (fun z ↦ ⟪deriv (fun τ ↦ u (τ, z)) σ, φ z⟫_ℝ) closedChannelStrip :=
    (ContinuousOn.congr (f := fun z ↦ fderiv ℝ u (σ, z) (1, 0))
      (((hu_cd.fderiv_of_isOpen (isOpen_Ioi.prod hU) (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
        ).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hx ↦ ⟨hσ, hstrip hx⟩)).clm_apply continuousOn_const)
      fun z hz ↦ hdt_eq σ hσ z (hstrip hz)).inner hφ.continuous.continuousOn
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) hs_nhds
    hF_meas hF_int ((hc_Fp0.mono (periodicCell_subset_closedChannelStrip L)).aestronglyMeasurable
      (periodicCell L).isOpen.measurableSet)
    ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2
      (Filter.Eventually.of_forall hderiv_bound))
    (MeasureTheory.integrable_const _)
    ((ae_restrict_iff' (periodicCell L).isOpen.measurableSet).2
      (Filter.Eventually.of_forall fun z hz t ht ↦ hderiv_pt t ht z (hcell_sub hz)))).2
  have hL_eq : (fun t ↦ ∫ z in (periodicCell L : Set E2), ⟪u (t, z), φ z⟫_ℝ) =ᶠ[𝓝 σ]
      fun t ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪u (t, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ := by
    filter_upwards [isOpen_Ioi.mem_nhds hσ] with t ht
    exact cell_eq_iterated hL.le ((hu_cd.continuousOn.comp (continuousOn_const.prodMk
      continuousOn_id) (fun _ hx ↦ ⟨ht, hstrip hx⟩)).inner hφ.continuous.continuousOn)
  rw [cell_eq_iterated hL.le hc_Fp0] at hmain
  exact hmain.congr_of_eventuallyEq hL_eq.symm

/-- Time differentiability and $L^2$-controlled derivative bound for projections of global periodic
Navier-slip solutions onto smooth, horizontally periodic, divergence-free, vertically compactly
supported test modes, uniformly for `cellH2Norm L (u(σ)) ≤ δ₀`. -/
theorem hasDerivAt_cellInner_test_le_of_sol {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀)
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hφ : ContDiff ℝ 2 φ) (hφ_per : IsHorizPeriodic L φ)
    (hφ_div : IsClassicalDivergenceFreeOn Set.univ φ)
    {δ_supp : ℝ} (hδ_supp : 0 < δ_supp)
    (hφ_supp : ∀ x₁ y : ℝ, 1 - δ_supp ≤ |y| → φ (pt2 x₁ y) = 0) :
    ∃ C_mode : ℝ, 0 ≤ C_mode ∧
      ∀ {Ξ : ℝ × ℝ} {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
        {q : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} {σ : ℝ},
        IsGlobalPeriodicNavierSlipSolution L μ Ξ u₀ u q →
        0 < σ →
        cellH2Norm L (fun x ↦ u (σ, x)) ≤ δ₀ →
        HasDerivAt
          (fun τ ↦ ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
            ⟪u (τ, pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ)
          (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
            ⟪deriv (fun s ↦ u (s, pt2 x₁ x₂)) σ, φ (pt2 x₁ x₂)⟫_ℝ) σ ∧
        |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪deriv (fun s ↦ u (s, pt2 x₁ x₂)) σ, φ (pt2 x₁ x₂)⟫_ℝ| ≤
          C_mode * cellL2Norm L (fun x ↦ u (σ, x)) := by
  let K : Set E2 :=
    (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) '' (Set.Icc 0 (2 * Real.pi * L) ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image contDiff_pt2_uncurry.continuous
  obtain ⟨M_grad, hM_grad⟩ := hK.exists_bound_of_continuousOn
    ((hφ.continuous_fderiv (by norm_num)).continuousOn)
  let M₁ : ℝ := max M_grad 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  let C_mode : ℝ := μ * cellL2Norm L (Δ φ) + M₁ * Real.sqrt 2 * δ₀
  have hC_mode_nn : 0 ≤ C_mode :=
    add_nonneg (mul_nonneg hμ.le (cellL2Norm_nonneg L (Δ φ)))
      (mul_nonneg (mul_nonneg hM₁_nn (Real.sqrt_nonneg 2)) hδ₀)
  refine ⟨C_mode, hC_mode_nn, fun {Ξ u₀ u q σ} hsol hσ hH2_bd ↦ ?_⟩
  obtain ⟨_, hns, hbc, hperq, ⟨U, hU, hstrip, hu_cd, hq_cd⟩, ⟨hH2, _⟩⟩ :=
    isGlobalPeriodicNavierSlipSolution_iff.1 hsol
  have hcell_sub : (periodicCell L : Set E2) ⊆ K := fun z hz ↦ by
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hz
    exact ⟨(z 0, z 1), ⟨⟨hz.1.le, hz.2.1.le⟩, ⟨hz.2.2.1.le, hz.2.2.2.le⟩⟩, pt2_coords z⟩
  refine ⟨hasDerivAt_cellInner_test_aux hL hU hstrip hu_cd hφ hσ, ?_⟩
  let uσ (x : E2) : E2 := u (σ, x)
  let qσ (x : E2) : ℝ := q (σ, x)
  let ut (x : E2) : E2 := deriv (fun s ↦ u (s, x)) σ
  have huσ_cd : ContDiffOn ℝ 2 uσ U :=
    hu_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨hσ, hx⟩)
  have hqσ_cd : ContDiffOn ℝ 1 qσ U :=
    hq_cd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx ↦ ⟨hσ, hx⟩)
  have hut_cd : ContDiffOn ℝ 1 ut U := contDiffOn_timeDeriv_of_sol hU hu_cd hσ
  have huσ_bc := isNavierSlipVelocity_iff.1 (hbc σ hσ.le)
  obtain ⟨_, hdiv_u, _, hmom⟩ := (isClassicalNavierStokesOn_iff.1 hns) σ hσ
  have hφ_cd1 : ContDiffOn ℝ 1 φ U := (hφ.of_le one_le_two).contDiffOn
  have hφ_top : ∀ x₁ : ℝ, φ (pt2 x₁ 1) 1 = 0 := fun x₁ ↦ by
    rw [hφ_supp x₁ 1 (by rw [abs_one]; linarith)]; rfl
  have hφ_bot : ∀ x₁ : ℝ, φ (pt2 x₁ (-1)) 1 = 0 := fun x₁ ↦ by
    rw [hφ_supp x₁ (-1) (by rw [abs_neg, abs_one]; linarith)]; rfl
  have hq0 := integral_grad_inner_divFree_eq_zero hL hU hstrip hqσ_cd hφ_cd1 (hperq σ hσ) hφ_per
    (hφ_div.mono (Set.subset_univ _)) hφ_top hφ_bot
  have hlap := integral_laplacian_inner_eq_of_bdry_support hL hU hstrip huσ_cd hφ huσ_bc.1
    hφ_per hδ_supp hφ_supp
  have hconv := integral_convective_test_eq_neg hL hU hstrip (huσ_cd.of_le one_le_two)
    (huσ_cd.of_le one_le_two) hφ_cd1 hdiv_u huσ_bc.1 huσ_bc.1 hφ_per
    (fun x₁ ↦ (huσ_bc.2 x₁).1) (fun x₁ ↦ (huσ_bc.2 x₁).2.1)
  have hmom_pt : ∀ z ∈ (periodicCell L : Set E2),
      ⟪ut z, φ z⟫_ℝ =
        μ * ⟪Δ uσ z, φ z⟫_ℝ - ⟪directionalConvection uσ uσ z, φ z⟫_ℝ - ⟪∇ qσ z, φ z⟫_ℝ :=
    fun z hz ↦ by
      have hm := (hmom z (channelSlice_subset_channelStrip 0 (2 * Real.pi * L) hz)).2
      have hut_eq : ut z = μ • Δ uσ z - directionalConvection uσ uσ z - ∇ qσ z := by
        dsimp [ut, uσ, qσ] at *; rw [← sub_eq_zero]; rw [← hm]; abel
      rw [hut_eq, inner_sub_left, inner_sub_left, real_inner_smul_left]
  have hc_ut : ContinuousOn (fun z ↦ ⟪ut z, φ z⟫_ℝ) closedChannelStrip :=
    (hut_cd.continuousOn.mono hstrip).inner hφ.continuous.continuousOn
  have huσ_fd := huσ_cd.fderiv_of_isOpen hU (le_refl _ : ((1 : ℕ∞ω) + 1) ≤ 2)
  have hc_lap : ContinuousOn (fun z ↦ ⟪Δ uσ z, φ z⟫_ℝ) closedChannelStrip :=
    ((continuousOn_laplacian_of_contDiffOn hU huσ_fd).mono hstrip).inner
      hφ.continuous.continuousOn
  have hc_conv : ContinuousOn (fun z ↦ ⟪directionalConvection uσ uσ z, φ z⟫_ℝ)
      closedChannelStrip :=
    (((funext fun z ↦ directionalConvection_apply uσ uσ z :
      directionalConvection uσ uσ = fun z ↦ fderiv ℝ uσ z (uσ z)) ▸
      ((huσ_cd.continuousOn_fderiv_of_isOpen hU one_le_two).clm_apply
        huσ_cd.continuousOn)).mono hstrip).inner hφ.continuous.continuousOn
  have hc_grad : ContinuousOn (fun z ↦ ⟪∇ qσ z, φ z⟫_ℝ) closedChannelStrip :=
    (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hqσ_cd.continuousOn_fderiv_of_isOpen hU le_rfl)).mono hstrip).inner
      hφ.continuous.continuousOn
  have hi_lap := integrableOn_periodicCell_of_continuousOn L hc_lap
  have hi_conv := integrableOn_periodicCell_of_continuousOn L hc_conv
  have hi_grad := integrableOn_periodicCell_of_continuousOn L hc_grad
  have hsplit : (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪ut (pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ) =
      μ * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪uσ (pt2 x₁ x₂), Δ φ (pt2 x₁ x₂)⟫_ℝ) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪uσ (pt2 x₁ x₂), directionalConvection uσ φ (pt2 x₁ x₂)⟫_ℝ) := by
    have hi1 : IntegrableOn
        (fun z ↦ μ * ⟪Δ uσ z, φ z⟫_ℝ - ⟪directionalConvection uσ uσ z, φ z⟫_ℝ)
        (periodicCell L : Set E2) volume := (hi_lap.const_mul μ).sub hi_conv
    have hsplit_int : ∫ z in (periodicCell L : Set E2),
        (μ * ⟪Δ uσ z, φ z⟫_ℝ - ⟪directionalConvection uσ uσ z, φ z⟫_ℝ - ⟪∇ qσ z, φ z⟫_ℝ) =
        μ * (∫ z in (periodicCell L : Set E2), ⟪Δ uσ z, φ z⟫_ℝ) -
        (∫ z in (periodicCell L : Set E2), ⟪directionalConvection uσ uσ z, φ z⟫_ℝ) -
        (∫ z in (periodicCell L : Set E2), ⟪∇ qσ z, φ z⟫_ℝ) := by
      rw [integral_sub hi1 hi_grad, integral_sub (hi_lap.const_mul μ) hi_conv, integral_const_mul]
    rw [← cell_eq_iterated hL.le hc_ut,
      setIntegral_congr_fun (measurableSet_channelSlice _ _) hmom_pt, hsplit_int,
      cell_eq_iterated hL.le hc_lap, cell_eq_iterated hL.le hc_conv,
      cell_eq_iterated hL.le hc_grad, hlap, hconv, hq0]
    ring
  have hbd1 := abs_integral_inner_le_cellL2Norm_mul hL.le (huσ_cd.continuousOn.mono hstrip)
    hφ.continuous_laplacian.continuousOn
  have hc_uconv : ContinuousOn (fun z ↦ ⟪uσ z, directionalConvection uσ φ z⟫_ℝ)
      closedChannelStrip :=
    (huσ_cd.continuousOn.mono hstrip).inner (((funext fun z ↦ directionalConvection_apply uσ φ z :
      directionalConvection uσ φ = fun z ↦ fderiv ℝ φ z (uσ z)) ▸
      ((hφ.continuous_fderiv (by norm_num)).continuousOn.clm_apply
        huσ_cd.continuousOn)).mono hstrip)
  have hi_u2 := integrableOn_periodicCell_of_continuousOn L
    (continuousOn_norm_sq (huσ_cd.continuousOn.mono hstrip))
  have hbd2 : |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪uσ (pt2 x₁ x₂), directionalConvection uσ φ (pt2 x₁ x₂)⟫_ℝ| ≤ M₁ * cellL2NormSq L uσ := by
    rw [← cell_eq_iterated hL.le hc_uconv, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hi_u2.const_mul M₁) ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem (measurableSet_channelSlice _ _)] with z hz
      have hgrad_z : ‖fderiv ℝ φ z‖ ≤ M₁ := (hM_grad z (hcell_sub hz)).trans (le_max_left _ _)
      rw [Real.norm_eq_abs, directionalConvection_apply]
      calc |⟪uσ z, fderiv ℝ φ z (uσ z)⟫_ℝ|
          ≤ ‖uσ z‖ * ‖fderiv ℝ φ z (uσ z)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖uσ z‖ * (‖fderiv ℝ φ z‖ * ‖uσ z‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖uσ z‖ * (M₁ * ‖uσ z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hgrad_z (norm_nonneg _)) (norm_nonneg _)
        _ = M₁ * ‖uσ z‖ ^ 2 := by ring
    · rw [integral_const_mul, cellL2NormSq_apply,
        ← cell_eq_iterated hL.le (continuousOn_norm_sq (huσ_cd.continuousOn.mono hstrip))]
  have hsq_u : cellL2NormSq L uσ = cellL2Norm L uσ * cellL2Norm L uσ := by
    rw [cellL2Norm_apply]; exact (Real.mul_self_sqrt (cellL2NormSq_nonneg hL.le uσ)).symm
  have hl2_bd : cellL2Norm L uσ ≤ Real.sqrt 2 * δ₀ :=
    (cellL2Norm_le_sqrt_two_mul_cellH2Norm hL.le (hH2 ⟨σ, hσ.le⟩)).trans
      (mul_le_mul_of_nonneg_left hH2_bd (Real.sqrt_nonneg 2))
  have hbd2' : |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪uσ (pt2 x₁ x₂), directionalConvection uσ φ (pt2 x₁ x₂)⟫_ℝ| ≤
      (M₁ * Real.sqrt 2 * δ₀) * cellL2Norm L uσ := by
    refine hbd2.trans ?_
    rw [hsq_u]
    calc M₁ * (cellL2Norm L uσ * cellL2Norm L uσ)
        ≤ M₁ * ((Real.sqrt 2 * δ₀) * cellL2Norm L uσ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl2_bd (cellL2Norm_nonneg L uσ))
            hM₁_nn
      _ = (M₁ * Real.sqrt 2 * δ₀) * cellL2Norm L uσ := by ring
  have h_abs : |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪ut (pt2 x₁ x₂), φ (pt2 x₁ x₂)⟫_ℝ| ≤
      μ * |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪uσ (pt2 x₁ x₂), Δ φ (pt2 x₁ x₂)⟫_ℝ| +
      |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪uσ (pt2 x₁ x₂), directionalConvection uσ φ (pt2 x₁ x₂)⟫_ℝ| := by
    rw [hsplit]; refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_pos hμ]
  dsimp only [C_mode, ut, uσ] at h_abs hbd1 hbd2' ⊢; nlinarith [h_abs, hbd1, hbd2', hμ.le]

end PaperLib.NavierSlip

end
