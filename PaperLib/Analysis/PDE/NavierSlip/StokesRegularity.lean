module

public import PaperLib.Analysis.PDE.NavierSlip.HorizFourier
public import PaperLib.Analysis.PDE.NavierSlip.EnergyEstimates

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Linear Stokes–Navier-Slip Gradient and Horizontal $H^2$ Regularity

Elliptic gradient and horizontal second-derivative a priori estimates for the two-dimensional
steady Stokes–Navier-slip system on the horizontally $2\pi L$-periodic channel slab
$\mathbb{R} \times [-1, 1]$: uniform open-strip periodic extension, period-cell $H^1$ gradient
bound, and horizontal second-derivative estimates ($\partial_1^2 w$ and $\partial_2 \partial_1 w$)
via difference quotients and horizontal Fourier multipliers (standard Lean axioms). For the
vorticity gradient and full period-cell $H^2$ estimates, see `StokesH2Estimate.lean`.

## Main declarations

* `PaperLib.NavierSlip.stokes_navierSlip_grad_sq_le`: period-cell $H^1$ gradient estimate for
  the Stokes–Navier-slip system.
* `PaperLib.NavierSlip.stokes_navierSlip_horiz_second_deriv_le`: $L^2$ estimate for
  $\partial_1^2 w$ and $\partial_2 \partial_1 w$ via horizontal difference quotients.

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

/-! ### Uniform horizontally shift-invariant strip extension and calculus helpers -/

private def horizStrip (ρ : ℝ) : Set E2 := {x : E2 | |x 1| < 1 + ρ}

private theorem mem_horizStrip_iff {ρ : ℝ} {x : E2} : x ∈ horizStrip ρ ↔ |x 1| < 1 + ρ :=
  Iff.rfl

private theorem isOpen_horizStrip (ρ : ℝ) : IsOpen (horizStrip ρ) :=
  isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    continuous_const

private theorem closedChannelStrip_subset_horizStrip {ρ : ℝ} (hρ : 0 < ρ) :
    closedChannelStrip ⊆ horizStrip ρ := fun _ hx ↦ by
  rw [mem_closedChannelStrip_iff] at hx
  rw [mem_horizStrip_iff, abs_lt]
  constructor <;> linarith

private theorem add_horizShift_mem_horizStrip {ρ : ℝ} (h : ℝ) {x : E2}
    (hx : x ∈ horizStrip ρ) : x + horizShift h ∈ horizStrip ρ := by
  rw [mem_horizStrip_iff] at hx ⊢
  simpa [PiLp.add_apply] using hx

private theorem exists_open_horizStrip_contDiffOn {L : ℝ} (hL : 0 < L) {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω} {g : E2 → F},
        ContDiffOn ℝ n g U → IsHorizPeriodic L g →
        ContDiffOn ℝ n g (horizStrip ρ) := by
  set P : ℝ := 2 * Real.pi * L
  have hP : 0 < P := by positivity
  let K : Set E2 :=
    (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) '' (Icc (-P / 2) (3 * P / 2) ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image contDiff_pt2_uncurry.continuous
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨_, _⟩, ⟨_, hy⟩, rfl⟩
    exact hstrip (mem_closedChannelStrip_iff.2 (by simpa using hy))
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨min (δ / 2) (1 / 4), lt_min (half_pos hδ) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun {F _ _ n g} hgU hg_per x hx ↦ ?_⟩
  set ρ : ℝ := min (δ / 2) (1 / 4)
  have hρ_le : ρ ≤ δ / 2 := min_le_left _ _
  let m : ℤ := -⌊x 0 / P⌋
  let shift : E2 → E2 := fun y ↦ y + horizShift ((m : ℝ) * P)
  let W : Set E2 := {y : E2 | -P / 2 < y 0 + (m : ℝ) * P ∧
    y 0 + (m : ℝ) * P < 3 * P / 2 ∧ |y 1| < 1 + ρ}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {y : E2 | -P / 2 < y 0 + (m : ℝ) * P} :=
      isOpen_lt continuous_const
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add continuous_const)
    have h2 : IsOpen {y : E2 | y 0 + (m : ℝ) * P < 3 * P / 2} :=
      isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add continuous_const)
        continuous_const
    exact h1.inter (h2.inter (isOpen_horizStrip ρ))
  have hxW : x ∈ W := by
    have hfl : (⌊x 0 / P⌋ : ℝ) ≤ x 0 / P := Int.floor_le _
    have hlt : x 0 / P < (⌊x 0 / P⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo : 0 ≤ x 0 + (m : ℝ) * P := by
      have := (le_div_iff₀ hP).1 hfl
      dsimp [m]; push_cast; linarith
    have hhi : x 0 + (m : ℝ) * P < P := by
      have := (div_lt_iff₀ hP).1 hlt
      dsimp [m]; push_cast; linarith
    exact ⟨by linarith, by linarith, hx⟩
  have hmaps : MapsTo shift W U := fun y hy ↦ hthick <| by
    have hy' : shift y = pt2 (y 0 + (m : ℝ) * P) (y 1) := by
      ext i; fin_cases i <;> simp [shift]
    let y₂ : ℝ := max (-1 : ℝ) (min 1 (y 1))
    let q : E2 := pt2 (y 0 + (m : ℝ) * P) y₂
    have hqK : q ∈ K := ⟨(y 0 + (m : ℝ) * P, y₂),
      ⟨⟨hy.1.le, hy.2.1.le⟩, ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩, rfl⟩
    have hdiff : shift y - q = pt2 0 (y 1 - y₂) := by
      ext i; fin_cases i <;> simp [hy', q]
    have hdist : dist (shift y) q < δ := by
      rw [dist_eq_norm, hdiff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [pt2_apply_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, pt2_apply_one, Real.norm_eq_abs, sq_abs, zero_add]
      rw [Real.sqrt_sq_eq_abs]
      have hy1 : |y 1| < 1 + ρ := hy.2.2
      rw [abs_lt] at hy1
      have hsub : |y 1 - y₂| < ρ := by
        dsimp [y₂]
        rw [abs_lt]
        by_cases h1 : y 1 < -1
        · rw [min_eq_right (by linarith), max_eq_left h1.le]; constructor <;> linarith
        · by_cases h2 : 1 < y 1
          · rw [min_eq_left h2.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
            constructor <;> linarith
          · rw [min_eq_right (not_lt.1 h2), max_eq_right (not_lt.1 h1), sub_self]
            exact ⟨by linarith [lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)],
              lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)⟩
      exact hsub.trans_le (hρ_le.trans (by linarith))
    exact Metric.mem_thickening_iff.2 ⟨q, hqK, hdist⟩
  have hshift_cd : ContDiff ℝ n shift :=
    (contDiff_id.add contDiff_const).of_le le_top
  have hgW : ContDiffOn ℝ n g W :=
    (hgU.comp hshift_cd.contDiffOn hmaps).congr fun y _ ↦
      (hg_per.add_horizShift_int m y).symm
  exact (hgW.contDiffAt (hW_open.mem_nhds hxW)).contDiffWithinAt

private theorem continuousOn_stokesRHS {μ : ℝ} {U : Set E2} (hU : IsOpen U)
    (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2} {r : E2 → ℝ}
    (hw : ContDiffOn ℝ 2 w U) (hr : ContDiffOn ℝ 1 r U) :
    ContinuousOn (fun x ↦ ∇ r x - μ • Δ w x) closedChannelStrip := by
  have hw_fd : ContDiffOn ℝ 1 (fderiv ℝ w) U :=
    hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
  exact (((InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
    (hr.continuousOn_fderiv_of_isOpen hU le_rfl)).sub
    ((continuousOn_const (c := μ)).smul (continuousOn_laplacian_of_contDiffOn hU hw_fd))).mono
    hstrip

private theorem isHorizPeriodic_stokesRHS {L μ : ℝ} {w : E2 → E2} {r : E2 → ℝ}
    (hw_per : IsHorizPeriodic L w) (hr_per : IsHorizPeriodic L r) :
    IsHorizPeriodic L (fun x ↦ ∇ r x - μ • Δ w x) := by
  have hgrad : IsHorizPeriodic L (∇ r) := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
    change (toDual ℝ E2).symm (fderiv ℝ r (pt2 (x₁ + 2 * Real.pi * L) x₂)) =
      (toDual ℝ E2).symm (fderiv ℝ r (pt2 x₁ x₂))
    rw [isHorizPeriodic_iff.1 hr_per.fderiv x₁ x₂]
  have hlap : IsHorizPeriodic L (Δ w) := isHorizPeriodic_iff.2 fun x₁ x₂ ↦ by
    rw [laplacian_eq_traceL, laplacian_eq_traceL,
      isHorizPeriodic_iff.1 hw_per.fderiv.fderiv x₁ x₂]
  refine isHorizPeriodic_iff.2 fun x₁ x₂ ↦ ?_
  rw [isHorizPeriodic_iff.1 hgrad x₁ x₂, isHorizPeriodic_iff.1 hlap x₁ x₂]

private theorem secondDeriv_div_eq_zero {S : Set E2} (hS : IsOpen S)
    (hstrip : closedChannelStrip ⊆ S) {w : E2 → E2} (hw : ContDiffOn ℝ 2 w S)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w) {x : E2}
    (hx : x ∈ (channelStrip : Set E2)) (v : E2) :
    (fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x v) 0 +
      (fderiv ℝ (fun y ↦ fderiv ℝ w y e₁) x v) 1 = 0 := by
  have hxS : x ∈ S := hstrip (channelStrip_subset_closedChannelStrip hx)
  have hw_fd : ContDiffOn ℝ 1 (fderiv ℝ w) S :=
    hw.fderiv_of_isOpen hS (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
  have hdiff (j : Fin 2) :
      DifferentiableAt ℝ (fun y ↦ (fderiv ℝ w y (EuclideanSpace.single j 1)) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x
      ((hw_fd.clm_apply (contDiffOn_const (c := EuclideanSpace.single j 1))).differentiableOn
        one_ne_zero |>.differentiableAt (hS.mem_nhds hxS))
  have hev : (fun y ↦ (fderiv ℝ w y e₀) 0 + (fderiv ℝ w y e₁) 1) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (channelStrip.isOpen.mem_nhds hx) fun y hy ↦ by
      simpa only [pointwiseDiv_eq_coord_sum] using hdiv.pointwiseDiv_eq_zero hy
  have hfd0 : fderiv ℝ (fun y ↦ (fderiv ℝ w y e₀) 0 + (fderiv ℝ w y e₁) 1) x = 0 := by
    rw [hev.fderiv_eq]; simp
  have hfd_add : fderiv ℝ (fun y ↦ (fderiv ℝ w y e₀) 0 + (fderiv ℝ w y e₁) 1) x =
      fderiv ℝ (fun y ↦ (fderiv ℝ w y e₀) 0) x + fderiv ℝ (fun y ↦ (fderiv ℝ w y e₁) 1) x :=
    ((hdiff 0).hasFDerivAt.fun_add (hdiff 1).hasFDerivAt).fderiv
  have hcomp (j : Fin 2) :
      fderiv ℝ (fun y ↦ (fderiv ℝ w y (EuclideanSpace.single j 1)) j) x v =
        (fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single j 1)) x v) j :=
    DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x
      ((hw_fd.clm_apply (contDiffOn_const (c := EuclideanSpace.single j 1))).differentiableOn
        one_ne_zero |>.differentiableAt (hS.mem_nhds hxS)).hasFDerivAt).fderiv v
  have hzero := DFunLike.congr_fun (hfd_add.symm.trans hfd0) v
  simp only [add_apply, zero_apply] at hzero
  rwa [hcomp 0, hcomp 1] at hzero

private theorem laplacian_sub_at {S : Set E2} (hS : IsOpen S) {g₁ g₂ : E2 → E2}
    (hg₁ : ContDiffOn ℝ 2 g₁ S) (hg₂ : ContDiffOn ℝ 2 g₂ S) {x : E2} (hx : x ∈ S) :
    Δ (g₁ - g₂) x = Δ g₁ x - Δ g₂ x := by
  have hev1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g₁ y :=
    Filter.eventually_of_mem (hS.mem_nhds hx) fun y hy ↦
      ((hg₁.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds hy)
  have hev2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g₂ y :=
    Filter.eventually_of_mem (hS.mem_nhds hx) fun y hy ↦
      ((hg₂.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt (hS.mem_nhds hy)
  have hev_fd : fderiv ℝ (g₁ - g₂) =ᶠ[𝓝 x] fderiv ℝ g₁ - fderiv ℝ g₂ := by
    filter_upwards [hev1, hev2] with y hy1 hy2
    exact (hy1.hasFDerivAt.sub hy2.hasFDerivAt).fderiv
  have hd1 : DifferentiableAt ℝ (fderiv ℝ g₁) x :=
    ((hg₁.fderiv_of_isOpen hS (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hS.mem_nhds hx)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ g₂) x :=
    ((hg₂.fderiv_of_isOpen hS (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hS.mem_nhds hx)
  rw [laplacian_eq_traceL, hev_fd.fderiv_eq, (hd1.hasFDerivAt.sub hd2.hasFDerivAt).fderiv,
    map_sub, ← laplacian_eq_traceL, ← laplacian_eq_traceL]

private theorem laplacian_smul_at (c : ℝ) (g : E2 → E2) (x : E2) :
    Δ (c • g) x = c • Δ g x := by
  rw [laplacian_eq_traceL, TauCeti.fderiv_fderiv_const_smul, map_smul, ← laplacian_eq_traceL]

/-! ### Step 1: Period-cell $H^1$ gradient energy bound -/

private theorem half_mu_grad_sq_le_pairing_add_l2 {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    (Ξ : ℝ × ℝ) {U : Set E2} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U)
    {w : E2 → E2} {r : E2 → ℝ} (hw : ContDiffOn ℝ 2 w U) (hr : ContDiffOn ℝ 1 r U)
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w)
    (hbc : IsNavierSlipVelocity L μ Ξ w) (hr_per : IsHorizPeriodic L r) :
    (μ / 2) * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ∑ i : Fin 2, ∑ j : Fin 2,
        ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2) ≤
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪∇ r (pt2 x₁ x₂) - μ • Δ w (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) +
      (|Ξ.1| + |Ξ.2|) * (1 + 4 / (μ / (2 * (|Ξ.1| + |Ξ.2| + 1)))) * cellL2NormSq L w := by
  have hibp := periodicCell_stokes_ibp hL hU hstrip hw hr hdiv hbc hr_per
  set ε_tr : ℝ := μ / (2 * (|Ξ.1| + |Ξ.2| + 1))
  have hε_tr : 0 < ε_tr := by positivity
  have htr := periodicCell_boundary_trace_le hL hU hstrip (hw.of_le one_le_two) ε_tr hε_tr
  set M_Ξ : ℝ := |Ξ.1| + |Ξ.2|
  have hM_nn : 0 ≤ M_Ξ := by positivity
  have hMε : M_Ξ * ε_tr ≤ μ / 2 := by
    have hden : 0 < M_Ξ + 1 := by positivity
    rw [show M_Ξ * ε_tr = (μ / 2) * (M_Ξ / (M_Ξ + 1)) by
      dsimp [M_Ξ, ε_tr]; field_simp [hden.ne']]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hden).2 (by linarith))
  set T₁ := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ 1) 0) ^ 2
  set T₂ := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), (w (pt2 x₁ (-1)) 0) ^ 2
  have hT₁ : 0 ≤ T₁ := intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  have hT₂ : 0 ≤ T₂ := intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _
  have hbd_le : Ξ.2 * T₁ + Ξ.1 * T₂ ≤ M_Ξ * (T₁ + T₂) := by
    have h1 : Ξ.2 * T₁ ≤ |Ξ.2| * T₁ := mul_le_mul_of_nonneg_right (le_abs_self _) hT₁
    have h2 : Ξ.1 * T₂ ≤ |Ξ.1| * T₂ := mul_le_mul_of_nonneg_right (le_abs_self _) hT₂
    have h3 : |Ξ.2| * T₁ ≤ M_Ξ * T₁ :=
      mul_le_mul_of_nonneg_right (by dsimp [M_Ξ]; linarith [abs_nonneg Ξ.1]) hT₁
    have h4 : |Ξ.1| * T₂ ≤ M_Ξ * T₂ :=
      mul_le_mul_of_nonneg_right (by dsimp [M_Ξ]; linarith [abs_nonneg Ξ.2]) hT₂
    linarith
  have hw_fd := hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
  have hc_vert : ContinuousOn (fun z ↦ ((fderiv ℝ w z e₁) 0) ^ 2) closedChannelStrip :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
      ((hw_fd.continuousOn).clm_apply continuousOn_const)).pow 2).mono hstrip)
  have hi_vert := intervalIntegrable_iterated_of_continuousOn hL.le hc_vert
  have hi_sum :=
    intervalIntegrable_iterated_of_continuousOn hL.le (continuousOn_sum_fderiv_sq hstrip hw_fd 1)
  have hvert_le :
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ((fderiv ℝ w (pt2 x₁ x₂) e₁) 0) ^ 2) ≤
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by positivity) hi_vert.2
      (by simpa only [one_mul] using hi_sum.2) fun x₁ hx₁ ↦ ?_
    refine intervalIntegral.integral_mono_on (by norm_num) (hi_vert.1 x₁ (Set.Icc_subset_uIcc hx₁))
      (by simpa only [one_mul] using hi_sum.1 x₁ (Set.Icc_subset_uIcc hx₁)) fun x₂ _ ↦ ?_
    simp only [Fin.sum_univ_two]
    linarith [sq_nonneg ((fderiv ℝ w (pt2 x₁ x₂) e₀) 0),
      sq_nonneg ((fderiv ℝ w (pt2 x₁ x₂) e₀) 1),
      sq_nonneg ((fderiv ℝ w (pt2 x₁ x₂) e₁) 1)]
  set D := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
    ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2
  have hD_nn : 0 ≤ D := intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM_tr : M_Ξ * (T₁ + T₂) ≤
      (μ / 2) * D + M_Ξ * (1 + 4 / ε_tr) * cellL2NormSq L w := by
    have h1 := mul_le_mul_of_nonneg_left htr hM_nn
    have h2 : M_Ξ * ε_tr * (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ((fderiv ℝ w (pt2 x₁ x₂) e₁) 0) ^ 2) ≤ (μ / 2) * D := by
      calc M_Ξ * ε_tr * _ ≤ M_Ξ * ε_tr * D := mul_le_mul_of_nonneg_left hvert_le (by positivity)
        _ ≤ (μ / 2) * D := mul_le_mul_of_nonneg_right hMε hD_nn
    linarith
  linarith

/-- **Stokes–Navier-Slip Gradient Energy Estimate.** For every $\mu > 0$ and
$\Xi \in \mathbb{R}^2$, there exists $C_1 > 0$ depending only on $\mu$ and $\Xi$ such that for
every $L > 0$, every horizontally $2\pi L$-periodic divergence-free velocity field $w \in C^2(U)$
and
pressure $r \in C^1(U)$ satisfying the Navier-slip boundary conditions obeys the period-cell $H^1$
gradient bound. -/
theorem stokes_navierSlip_grad_sq_le {μ : ℝ} (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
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
          ∑ i : Fin 2, ∑ j : Fin 2,
            ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2) ≤
          C₁ * (cellL2NormSq L (fun x ↦ ∇ r x - μ • Δ w x) + cellL2NormSq L w) := by
  set M_Ξ : ℝ := |Ξ.1| + |Ξ.2|
  set ε_tr : ℝ := μ / (2 * (M_Ξ + 1))
  set C₁ : ℝ := (1 + 2 * M_Ξ * (1 + 4 / ε_tr)) / μ
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨C₁, hC₁, fun {L} hL {U w r} hU hstrip hw hr hdiv hbc hr_per ↦ ?_⟩
  let f : E2 → E2 := fun x ↦ ∇ r x - μ • Δ w x
  have hmain := half_mu_grad_sq_le_pairing_add_l2 hL hμ Ξ hU hstrip hw hr hdiv hbc hr_per
  have hcf := continuousOn_stokesRHS (μ := μ) hU hstrip hw hr
  have hcw : ContinuousOn w closedChannelStrip := hw.continuousOn.mono hstrip
  have hip := intervalIntegrable_iterated_of_continuousOn hL.le (hcf.inner hcw)
  have hcf_sq : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * ‖f x‖ ^ 2) closedChannelStrip :=
    continuousOn_const.mul (hcf.norm.pow 2)
  have hcw_sq : ContinuousOn (fun x ↦ (1 / 2 : ℝ) * ‖w x‖ ^ 2) closedChannelStrip :=
    continuousOn_const.mul (hcw.norm.pow 2)
  have hif := intervalIntegrable_iterated_of_continuousOn hL.le hcf_sq
  have hiw := intervalIntegrable_iterated_of_continuousOn hL.le hcw_sq
  have hsum_ii := intervalIntegrable_iterated_of_continuousOn hL.le (hcf_sq.add hcw_sq)
  have hpair :
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ⟪f (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) ≤
      (1 / 2 : ℝ) * cellL2NormSq L f + (1 / 2 : ℝ) * cellL2NormSq L w := by
    have hmono :
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪f (pt2 x₁ x₂), w (pt2 x₁ x₂)⟫_ℝ) ≤
        ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ((1 / 2 : ℝ) * ‖f (pt2 x₁ x₂)‖ ^ 2 + (1 / 2 : ℝ) * ‖w (pt2 x₁ x₂)‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on (by positivity) hip.2
        hsum_ii.2 fun x₁ hx₁ ↦ ?_
      refine intervalIntegral.integral_mono_on (by norm_num) (hip.1 x₁ (Set.Icc_subset_uIcc hx₁))
        (hsum_ii.1 x₁ (Set.Icc_subset_uIcc hx₁)) fun x₂ _ ↦ ?_
      have hcs := real_inner_le_norm (f (pt2 x₁ x₂)) (w (pt2 x₁ x₂))
      nlinarith [sq_nonneg (‖f (pt2 x₁ x₂)‖ - ‖w (pt2 x₁ x₂)‖)]
    refine hmono.trans_eq ?_
    have hinner (x₁ : ℝ) (hx₁ : x₁ ∈ uIcc (0 : ℝ) (2 * Real.pi * L)) :
        ∫ x₂ in (-1 : ℝ)..1,
          ((1 / 2 : ℝ) * ‖f (pt2 x₁ x₂)‖ ^ 2 + (1 / 2 : ℝ) * ‖w (pt2 x₁ x₂)‖ ^ 2) =
        (1 / 2 : ℝ) * (∫ x₂ in (-1 : ℝ)..1, ‖f (pt2 x₁ x₂)‖ ^ 2) +
          (1 / 2 : ℝ) * (∫ x₂ in (-1 : ℝ)..1, ‖w (pt2 x₁ x₂)‖ ^ 2) := by
      rw [intervalIntegral.integral_add (hif.1 x₁ hx₁) (hiw.1 x₁ hx₁),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hif_sq := intervalIntegrable_iterated_of_continuousOn hL.le
      (show ContinuousOn (fun x ↦ ‖f x‖ ^ 2) closedChannelStrip from hcf.norm.pow 2)
    have hiw_sq := intervalIntegrable_iterated_of_continuousOn hL.le
      (show ContinuousOn (fun x ↦ ‖w x‖ ^ 2) closedChannelStrip from hcw.norm.pow 2)
    rw [intervalIntegral.integral_congr hinner]
    change (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L),
        ((1 / 2 : ℝ) * (∫ x₂ in (-1 : ℝ)..1, ‖f (pt2 x₁ x₂)‖ ^ 2) +
          (1 / 2 : ℝ) * (∫ x₂ in (-1 : ℝ)..1, ‖w (pt2 x₁ x₂)‖ ^ 2))) = _
    rw [intervalIntegral.integral_add (hif_sq.2.const_mul (1 / 2)) (hiw_sq.2.const_mul (1 / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← cellL2NormSq_apply, ← cellL2NormSq_apply]
  have hf_nn : 0 ≤ cellL2NormSq L f := cellL2NormSq_nonneg hL.le f
  have hw_nn : 0 ≤ cellL2NormSq L w := cellL2NormSq_nonneg hL.le w
  set D := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
    ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2
  have hmul : (μ / 2) * D ≤
      (1 / 2 + M_Ξ * (1 + 4 / ε_tr)) * (cellL2NormSq L f + cellL2NormSq L w) := by
    have h0 : (0 : ℝ) ≤ M_Ξ * (1 + 4 / ε_tr) := by positivity
    dsimp only [M_Ξ, ε_tr] at h0 ⊢
    nlinarith
  have hC₁_eq : C₁ * (μ / 2) = 1 / 2 + M_Ξ * (1 + 4 / ε_tr) := by
    dsimp [C₁]; field_simp [hμ.ne']
  rw [← hC₁_eq] at hmul
  exact le_of_mul_le_mul_left (by nlinarith) (half_pos hμ)

/-! ### Step 2: Horizontal second derivatives via difference quotients -/

private def vecHorizDiffQuot (h : ℝ) (w : E2 → E2) (x : E2) : E2 :=
  (1 / h) • (w (x + horizShift h) - w x)

private theorem vecHorizDiffQuot_apply_coord (h : ℝ) (w : E2 → E2) (x : E2) (i : Fin 2) :
    vecHorizDiffQuot h w x i = horizDiffQuot h (fun z ↦ w z i) x := by
  have hpt : x + horizShift h = pt2 (x 0 + h) (x 1) := by ext j; fin_cases j <;> simp
  simp [vecHorizDiffQuot, horizDiffQuot_apply, hpt, div_eq_inv_mul]

private theorem contDiffOn_vecHorizDiffQuot {ρ : ℝ} {n : ℕ∞ω} {w : E2 → E2}
    (hw : ContDiffOn ℝ n w (horizStrip ρ)) (h : ℝ) :
    ContDiffOn ℝ n (vecHorizDiffQuot h w) (horizStrip ρ) := by
  have hshift : ContDiff ℝ n (fun x : E2 ↦ x + horizShift h) :=
    (contDiff_id.add contDiff_const).of_le le_top
  have hw_sh : ContDiffOn ℝ n (fun x ↦ w (x + horizShift h)) (horizStrip ρ) :=
    hw.comp hshift.contDiffOn fun _ hx ↦ add_horizShift_mem_horizStrip h hx
  exact (contDiffOn_const (c := (1 / h : ℝ))).smul (hw_sh.sub hw)

private theorem fderiv_vecHorizDiffQuot {ρ : ℝ} {w : E2 → E2}
    (hw : ContDiffOn ℝ 2 w (horizStrip ρ)) (h : ℝ) {x : E2} (hx : x ∈ horizStrip ρ) :
    fderiv ℝ (vecHorizDiffQuot h w) x =
      (1 / h) • (fderiv ℝ w (x + horizShift h) - fderiv ℝ w x) := by
  have hxh : x + horizShift h ∈ horizStrip ρ := add_horizShift_mem_horizStrip h hx
  have hd1 : DifferentiableAt ℝ (fun y ↦ w (y + horizShift h)) x :=
    (((hw.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_horizStrip ρ).mem_nhds hxh)).comp x
      (differentiableAt_id.add (differentiableAt_const _))
  have hd0 : DifferentiableAt ℝ w x :=
    ((hw.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_horizStrip ρ).mem_nhds hx)
  have heq : vecHorizDiffQuot h w = fun y ↦ (1 / h) • (w (y + horizShift h) - w y) := rfl
  have hfd : HasFDerivAt (fun y ↦ (1 / h) • (w (y + horizShift h) - w y))
      ((1 / h) • (fderiv ℝ (fun y ↦ w (y + horizShift h)) x - fderiv ℝ w x)) x :=
    (hd1.hasFDerivAt.fun_sub hd0.hasFDerivAt).const_smul (1 / h)
  rw [heq, hfd.fderiv, fderiv_comp_add_right]

private theorem isClassicalDivergenceFreeOn_vecHorizDiffQuot {ρ : ℝ} {w : E2 → E2}
    (hρ : 0 < ρ) (hw : ContDiffOn ℝ 2 w (horizStrip ρ))
    (hdiv : IsClassicalDivergenceFreeOn channelStrip w) (h : ℝ) :
    IsClassicalDivergenceFreeOn channelStrip (vecHorizDiffQuot h w) := by
  have hw_h := contDiffOn_vecHorizDiffQuot hw h
  refine ⟨(hw_h.differentiableOn (by norm_num)).mono
    (channelStrip_subset_closedChannelStrip.trans (closedChannelStrip_subset_horizStrip hρ)),
    fun x hx ↦ ?_⟩
  have hxs : x ∈ horizStrip ρ :=
    closedChannelStrip_subset_horizStrip hρ (channelStrip_subset_closedChannelStrip hx)
  have hxh_cs : x + horizShift h ∈ (channelStrip : Set E2) := by
    rw [SetLike.mem_coe, mem_channelStrip_iff] at hx ⊢
    simpa [PiLp.add_apply] using hx
  rw [pointwiseDiv_eq_coord_sum, fderiv_vecHorizDiffQuot hw h hxs]
  simp only [smul_apply, sub_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  have h0 := hdiv.pointwiseDiv_eq_zero hx
  have h1 := hdiv.pointwiseDiv_eq_zero hxh_cs
  rw [pointwiseDiv_eq_coord_sum] at h0 h1
  linear_combination (1 / h) * (h1 - h0)

private theorem isNavierSlipVelocity_vecHorizDiffQuot {L μ : ℝ} {Ξ : ℝ × ℝ} {w : E2 → E2}
    (hbc : IsNavierSlipVelocity L μ Ξ w) (h : ℝ) :
    IsNavierSlipVelocity L μ Ξ (vecHorizDiffQuot h w) := by
  rw [isNavierSlipVelocity_iff] at hbc ⊢
  refine ⟨isHorizPeriodic_iff.2 fun x₁ x₂ ↦ ?_, fun x₁ ↦ ?_⟩
  · ext i
    rw [vecHorizDiffQuot_apply_coord, vecHorizDiffQuot_apply_coord]
    have hi_per : IsHorizPeriodic L (fun z ↦ w z i) := isHorizPeriodic_iff.2 fun a b ↦
      congrArg (· i) (isHorizPeriodic_iff.1 hbc.1 a b)
    exact isHorizPeriodic_iff.1 (isHorizPeriodic_horizDiffQuot h hi_per) x₁ x₂
  · have h1 := hbc.2 x₁
    have h2 := hbc.2 (x₁ + h)
    have hpt (y : ℝ) : vecHorizDiffQuot h w (pt2 x₁ y) =
        (1 / h) • (w (pt2 (x₁ + h) y) - w (pt2 x₁ y)) := by
      ext i; rw [vecHorizDiffQuot_apply_coord, horizDiffQuot_apply]; simp [div_eq_inv_mul]
    have hfun : (fun y ↦ vecHorizDiffQuot h w (pt2 x₁ y) 0) =
        (1 / h) • ((fun y ↦ w (pt2 (x₁ + h) y) 0) - fun y ↦ w (pt2 x₁ y) 0) :=
      funext fun y ↦ by simp [hpt y]
    have hd_at1 : DifferentiableAt ℝ (fun y ↦ vecHorizDiffQuot h w (pt2 x₁ y) 0) 1 := by
      rw [hfun]; exact (h2.2.2.1.sub h1.2.2.1).const_smul (1 / h)
    have hd_atm1 : DifferentiableAt ℝ (fun y ↦ vecHorizDiffQuot h w (pt2 x₁ y) 0) (-1) := by
      rw [hfun]; exact (h2.2.2.2.1.sub h1.2.2.2.1).const_smul (1 / h)
    refine ⟨by simp [hpt, h1.1, h2.1], by simp [hpt, h1.2.1, h2.2.1], hd_at1, hd_atm1, ?_, ?_⟩
    · rw [hfun, deriv_const_smul _ (h2.2.2.1.sub h1.2.2.1),
        deriv_sub h2.2.2.1 h1.2.2.1]
      simp only [hpt, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (1 / h) * (h2.2.2.2.2.1 - h1.2.2.2.2.1)
    · rw [hfun, deriv_const_smul _ (h2.2.2.2.1.sub h1.2.2.2.1),
        deriv_sub h2.2.2.2.1 h1.2.2.2.1]
      simp only [hpt, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination (1 / h) * (h2.2.2.2.2.2 - h1.2.2.2.2.2)

private theorem stokesRHS_diffQuot_eq {μ ρ : ℝ} (hρ : 0 < ρ) {w : E2 → E2} {r : E2 → ℝ}
    (hw : ContDiffOn ℝ 2 w (horizStrip ρ)) (hr : ContDiffOn ℝ 1 r (horizStrip ρ))
    (h : ℝ) {x : E2} (hx : x ∈ closedChannelStrip) :
    ∇ (horizDiffQuot h r) x - μ • Δ (vecHorizDiffQuot h w) x =
      vecHorizDiffQuot h (fun z ↦ ∇ r z - μ • Δ w z) x := by
  have hxS : x ∈ horizStrip ρ := closedChannelStrip_subset_horizStrip hρ hx
  have hxhS : x + horizShift h ∈ horizStrip ρ := add_horizShift_mem_horizStrip h hxS
  have hS_open : IsOpen (horizStrip ρ) := isOpen_horizStrip ρ
  have hr_at0 : DifferentiableAt ℝ r x :=
    (hr.differentiableOn one_ne_zero).differentiableAt (hS_open.mem_nhds hxS)
  have hr_at1 : DifferentiableAt ℝ (fun y ↦ r (y + horizShift h)) x :=
    ((hr.differentiableOn one_ne_zero).differentiableAt (hS_open.mem_nhds hxhS)).comp x
      (differentiableAt_id.add (differentiableAt_const _))
  have hr_eq : horizDiffQuot h r = (1 / h) • ((fun y ↦ r (y + horizShift h)) - r) :=
    funext fun y ↦ by
      have hpt : y + horizShift h = pt2 (y 0 + h) (y 1) := by ext i; fin_cases i <;> simp
      simp [horizDiffQuot_apply, hpt, div_eq_inv_mul]
  have hgrad : ∇ (horizDiffQuot h r) x = (1 / h) • (∇ r (x + horizShift h) - ∇ r x) := by
    rw [hr_eq]
    change (toDual ℝ E2).symm (fderiv ℝ ((1 / h) • ((fun y ↦ r (y + horizShift h)) - r)) x) = _
    rw [((hr_at1.hasFDerivAt.sub hr_at0.hasFDerivAt).const_smul (1 / h)).fderiv,
      fderiv_comp_add_right, map_smul, map_sub]
    rfl
  have hsh : ContDiff ℝ 2 (fun y : E2 ↦ y + horizShift h) :=
    (contDiff_id.add contDiff_const).of_le le_top
  have hw_sh : ContDiffOn ℝ 2 (fun y ↦ w (y + horizShift h)) (horizStrip ρ) :=
    hw.comp hsh.contDiffOn fun _ hy ↦ add_horizShift_mem_horizStrip h hy
  have hlap : Δ (vecHorizDiffQuot h w) x = (1 / h) • (Δ w (x + horizShift h) - Δ w x) := by
    change Δ ((1 / h) • ((fun y ↦ w (y + horizShift h)) - w)) x = _
    rw [laplacian_smul_at, laplacian_sub_at hS_open hw_sh hw hxS,
      TauCeti.laplacian_comp_add_right]
  rw [hgrad, hlap, vecHorizDiffQuot]
  simp only [smul_sub]
  rw [smul_comm μ (1 / h) (Δ w (x + horizShift h)), smul_comm μ (1 / h) (Δ w x)]
  abel

private theorem cellL2NormSq_vecHorizDiffQuot_le {L h : ℝ} (hL : 0 < L) (hh : h ≠ 0)
    {U : Set E2} (hU : IsOpen U) (hstrip : closedChannelStrip ⊆ U) {w : E2 → E2}
    (hw : ContDiffOn ℝ 1 w U) (hw_per : IsHorizPeriodic L w) :
    cellL2NormSq L (vecHorizDiffQuot h w) ≤
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ((fderiv ℝ w (pt2 x₁ x₂) e₀) i) ^ 2 := by
  have hP : (0 : ℝ) < 2 * Real.pi * L := by positivity
  have hI : (-1 : ℝ) ≤ 1 := by norm_num
  have hcoord (i : Fin 2) :
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        (vecHorizDiffQuot h w (pt2 x₁ x₂) i) ^ 2) ≤
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ((fderiv ℝ w (pt2 x₁ x₂) e₀) i) ^ 2 := by
    let wi : E2 → ℝ := fun z ↦ w z i
    let dwi : E2 → ℝ := fun z ↦ fderiv ℝ wi z e₀
    have hwi_cd : ContDiffOn ℝ 1 wi U :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hw
    have hwi_per : IsHorizPeriodic L wi := isHorizPeriodic_iff.2 fun a b ↦
      congrArg (· i) (isHorizPeriodic_iff.1 hw_per a b)
    have hwi_cont : ContinuousOn wi closedChannelStrip := hwi_cd.continuousOn.mono hstrip
    have hdwi_cont : ContinuousOn dwi closedChannelStrip :=
      ((hwi_cd.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const).mono hstrip
    have hdeq : ∀ z ∈ U, dwi z = (fderiv ℝ w z e₀) i := fun z hz ↦ by
      have hdz := (hw.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
      exact DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
        hdz.hasFDerivAt).fderiv e₀
    have hp1 := parseval_periodicCell hL (continuousOn_horizDiffQuot h hwi_cont)
    have hp2 := parseval_periodicCell hL hdwi_cont
    have hterm_le : ∀ n : ℤ,
        (∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L (horizDiffQuot h wi) n y‖ ^ 2) ≤
        ∫ y in (-1 : ℝ)..1, ‖horizFourierCoeff L dwi n y‖ ^ 2 := fun n ↦ by
      refine intervalIntegral.integral_mono_on hI
        ((continuousOn_horizFourierCoeff hL (continuousOn_horizDiffQuot h hwi_cont)
          n).norm.pow 2 |>.intervalIntegrable_of_Icc hI)
        ((continuousOn_horizFourierCoeff hL hdwi_cont n).norm.pow 2 |>.intervalIntegrable_of_Icc hI)
        fun y hy ↦ ?_
      rw [horizFourierCoeff_horizDiffQuot hL hh hwi_per hwi_cont n hy,
        horizFourierCoeff_horizDeriv hL hU hstrip hwi_cd hwi_per n hy,
        norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_sub_one_div_le hL hh n) 2)
        (sq_nonneg _)
    have htsum_le := hp1.1.tsum_le_tsum hterm_le hp2.1
    have h_lhs :
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          (vecHorizDiffQuot h w (pt2 x₁ x₂) i) ^ 2) =
        ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          (horizDiffQuot h wi (pt2 x₁ x₂)) ^ 2 := by
      refine intervalIntegral.integral_congr fun x₁ _ ↦
        intervalIntegral.integral_congr fun x₂ _ ↦ by
          rw [vecHorizDiffQuot_apply_coord]
    have h_rhs :
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1, (dwi (pt2 x₁ x₂)) ^ 2) =
        ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ((fderiv ℝ w (pt2 x₁ x₂) e₀) i) ^ 2 := by
      refine intervalIntegral.integral_congr fun x₁ _ ↦
        intervalIntegral.integral_congr fun x₂ hx₂ ↦ ?_
      rw [uIcc_of_le hI] at hx₂
      rw [hdeq _ (hstrip (mem_closedChannelStrip_iff.2 (by simpa using hx₂)))]
    rw [h_lhs, hp1.2, ← h_rhs, hp2.2]
    exact mul_le_mul_of_nonneg_left htsum_le hP.le
  have heq (z : E2) : ‖vecHorizDiffQuot h w z‖ ^ 2 =
      (vecHorizDiffQuot h w z 0) ^ 2 + (vecHorizDiffQuot h w z 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hc (i : Fin 2) : ContinuousOn (fun z ↦ (vecHorizDiffQuot h w z i) ^ 2)
      closedChannelStrip :=
    ((continuousOn_horizDiffQuot h (show ContinuousOn (fun z ↦ w z i) closedChannelStrip from
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
        (hw.continuousOn.mono hstrip))).congr fun z _ ↦
      vecHorizDiffQuot_apply_coord h w z i).pow 2
  have hi (i : Fin 2) := intervalIntegrable_iterated_of_continuousOn hL.le (hc i)
  have hdw_c (i : Fin 2) : ContinuousOn (fun z ↦ ((fderiv ℝ w z e₀) i) ^ 2)
      closedChannelStrip :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      ((hw.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)).mono
      hstrip).pow 2
  have hdi (i : Fin 2) := intervalIntegrable_iterated_of_continuousOn hL.le (hdw_c i)
  rw [cellL2NormSq_apply]
  simp_rw [heq]
  have hsplit_lhs :
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ((vecHorizDiffQuot h w (pt2 x₁ x₂) 0) ^ 2 +
          (vecHorizDiffQuot h w (pt2 x₁ x₂) 1) ^ 2)) =
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        (vecHorizDiffQuot h w (pt2 x₁ x₂) 0) ^ 2) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        (vecHorizDiffQuot h w (pt2 x₁ x₂) 1) ^ 2) := by
    rw [← intervalIntegral.integral_add (hi 0).2 (hi 1).2]
    exact intervalIntegral.integral_congr fun x₁ hx₁ ↦
      intervalIntegral.integral_add ((hi 0).1 x₁ hx₁) ((hi 1).1 x₁ hx₁)
  have hsplit_rhs :
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        (((fderiv ℝ w (pt2 x₁ x₂) e₀) 0) ^ 2 + ((fderiv ℝ w (pt2 x₁ x₂) e₀) 1) ^ 2)) =
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ((fderiv ℝ w (pt2 x₁ x₂) e₀) 0) ^ 2) +
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ((fderiv ℝ w (pt2 x₁ x₂) e₀) 1) ^ 2) := by
    rw [← intervalIntegral.integral_add (hdi 0).2 (hdi 1).2]
    exact intervalIntegral.integral_congr fun x₁ hx₁ ↦
      intervalIntegral.integral_add ((hdi 0).1 x₁ hx₁) ((hdi 1).1 x₁ hx₁)
  simp_rw [Fin.sum_univ_two]
  rw [hsplit_lhs, hsplit_rhs]
  exact add_le_add (hcoord 0) (hcoord 1)

/-- **Horizontal Second-Derivative Estimate via Difference Quotients.** For every $\mu > 0$ and
$\Xi \in \mathbb{R}^2$, there exists $C_2 > 0$ depending only on $\mu$ and $\Xi$ such that for
every $L > 0$, every $2\pi L$-periodic divergence-free velocity field $w \in C^2(U)$ and pressure
$r \in C^1(U)$ satisfying the Navier-slip boundary conditions obeys the $L^2$ bound for
$\partial_1^2 w$ and $\partial_2 \partial_1 w$. -/
theorem stokes_navierSlip_horiz_second_deriv_le {μ : ℝ} (hμ : 0 < μ) (Ξ : ℝ × ℝ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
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
          ∑ i : Fin 2, ∑ j : Fin 2,
            ((fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.single 0 1))
              (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2) ≤
          C₂ * (cellL2NormSq L (fun x ↦ ∇ r x - μ • Δ w x) + cellL2NormSq L w) := by
  obtain ⟨C₁, _, hgrad⟩ := stokes_navierSlip_grad_sq_le hμ Ξ
  set M_Ξ : ℝ := |Ξ.1| + |Ξ.2|
  set ε_tr : ℝ := μ / (2 * (M_Ξ + 1))
  set C₂ : ℝ := (4 / μ + M_Ξ * (1 + 4 / ε_tr) * C₁) / (μ / 4)
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨C₂, hC₂, fun {L} hL {U w r} hU hstrip hw hr hdiv hbc hr_per ↦ ?_⟩
  obtain ⟨ρ, hρ_pos, _, hS_cd⟩ := exists_open_horizStrip_contDiffOn hL hU hstrip
  have hS_open : IsOpen (horizStrip ρ) := isOpen_horizStrip ρ
  have hS_strip : closedChannelStrip ⊆ horizStrip ρ := closedChannelStrip_subset_horizStrip hρ_pos
  have hw_per : IsHorizPeriodic L w := (isNavierSlipVelocity_iff.1 hbc).1
  have hwS : ContDiffOn ℝ 2 w (horizStrip ρ) := hS_cd hw hw_per
  have hrS : ContDiffOn ℝ 1 r (horizStrip ρ) := hS_cd hr hr_per
  let f : E2 → E2 := fun x ↦ ∇ r x - μ • Δ w x
  have hcf : ContinuousOn f closedChannelStrip := continuousOn_stokesRHS hU hstrip hw hr
  have hf_per : IsHorizPeriodic L f := isHorizPeriodic_stokesRHS hw_per hr_per
  have hgrad_w := hgrad hL hU hstrip hw hr hdiv hbc hr_per
  have hDQ_bound : ∀ {h : ℝ}, h ≠ 0 →
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2,
          ((fderiv ℝ (vecHorizDiffQuot h w) (pt2 x₁ x₂)
            (EuclideanSpace.single j 1)) i) ^ 2) ≤
      C₂ * (cellL2NormSq L f + cellL2NormSq L w) := fun {h} hh ↦ by
    let w_h := vecHorizDiffQuot h w
    let r_h := horizDiffQuot h r
    have hw_h_cd : ContDiffOn ℝ 2 w_h (horizStrip ρ) := contDiffOn_vecHorizDiffQuot hwS h
    have hr_h_cd : ContDiffOn ℝ 1 r_h (horizStrip ρ) := by
      have hsh : ContDiff ℝ 1 (fun x : E2 ↦ x + horizShift h) :=
        (contDiff_id.add contDiff_const).of_le le_top
      have hcomp := hrS.comp hsh.contDiffOn fun _ hx ↦ add_horizShift_mem_horizStrip h hx
      exact ((hcomp.sub hrS).div_const h).congr fun x _ ↦ by
        have hpt : x + horizShift h = pt2 (x 0 + h) (x 1) := by ext i; fin_cases i <;> simp
        simp [r_h, horizDiffQuot_apply, hpt]
    have hdiv_h := isClassicalDivergenceFreeOn_vecHorizDiffQuot hρ_pos hwS hdiv h
    have hbc_h := isNavierSlipVelocity_vecHorizDiffQuot hbc h
    have hr_h_per : IsHorizPeriodic L r_h := isHorizPeriodic_horizDiffQuot h hr_per
    have hhalf := half_mu_grad_sq_le_pairing_add_l2 hL hμ Ξ hS_open hS_strip hw_h_cd hr_h_cd
      hdiv_h hbc_h hr_h_per
    set D_h := ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
      ∑ i : Fin 2, ∑ j : Fin 2, ((fderiv ℝ w_h (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2
    have hD_h_nn : 0 ≤ D_h := intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpair_eq :
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪∇ r_h (pt2 x₁ x₂) - μ • Δ w_h (pt2 x₁ x₂), w_h (pt2 x₁ x₂)⟫_ℝ) =
        ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪vecHorizDiffQuot h f (pt2 x₁ x₂), w_h (pt2 x₁ x₂)⟫_ℝ := by
      refine intervalIntegral.integral_congr fun x₁ _ ↦
        intervalIntegral.integral_congr fun x₂ hx₂ ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx₂
      rw [stokesRHS_diffQuot_eq hρ_pos hwS hrS h
        (mem_closedChannelStrip_iff.2 (by simpa using hx₂))]
    have hcoord_pair (i : Fin 2) :
        |∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          vecHorizDiffQuot h f (pt2 x₁ x₂) i * w_h (pt2 x₁ x₂) i| ≤
        cellL2Norm L f * Real.sqrt D_h := by
      have hfi_c : ContinuousOn (fun z ↦ f z i) closedChannelStrip :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hcf
      have hfi_p : IsHorizPeriodic L (fun z ↦ f z i) := isHorizPeriodic_iff.2 fun a b ↦
        congrArg (· i) (isHorizPeriodic_iff.1 hf_per a b)
      have hwi_cd : ContDiffOn ℝ 1 (fun z ↦ w z i) (horizStrip ρ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn (hwS.of_le one_le_two)
      have hwi_p : IsHorizPeriodic L (fun z ↦ w z i) := isHorizPeriodic_iff.2 fun a b ↦
        congrArg (· i) (isHorizPeriodic_iff.1 hw_per a b)
      have hfour := abs_integral_horizDiffQuot_inner_le hL hh hS_open hS_strip hfi_c hfi_p
        hwi_cd hwi_p
      have heq_int :
          (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
            vecHorizDiffQuot h f (pt2 x₁ x₂) i * w_h (pt2 x₁ x₂) i) =
          ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1,
            horizDiffQuot h (fun z ↦ f z i) (pt2 x₁ y) *
              horizDiffQuot h (fun z ↦ w z i) (pt2 x₁ y) :=
        intervalIntegral.integral_congr fun x₁ _ ↦
          intervalIntegral.integral_congr fun y _ ↦ by
            rw [vecHorizDiffQuot_apply_coord, vecHorizDiffQuot_apply_coord]
      have hf_le :
          (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1, (f (pt2 x₁ y) i) ^ 2) ≤
          cellL2NormSq L f := by
        rw [cellL2NormSq_apply]
        have hi1 := intervalIntegrable_iterated_of_continuousOn hL.le (hfi_c.pow 2)
        have hi2 := intervalIntegrable_iterated_of_continuousOn hL.le (hcf.norm.pow 2)
        refine intervalIntegral.integral_mono_on (by positivity) hi1.2 hi2.2 fun x₁ hx₁ ↦
          intervalIntegral.integral_mono_on (by norm_num) (hi1.1 x₁ (Set.Icc_subset_uIcc hx₁))
            (hi2.1 x₁ (Set.Icc_subset_uIcc hx₁)) fun y _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
          sq_abs, sq_abs]
        fin_cases i
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      have hw_le :
          (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ y in (-1 : ℝ)..1,
            (fderiv ℝ (horizDiffQuot h (fun z ↦ w z i)) (pt2 x₁ y) e₀) ^ 2) ≤ D_h := by
        have hw_h_fd := hw_h_cd.fderiv_of_isOpen hS_open (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
        have heq_d : ∀ y ∈ closedChannelStrip,
            fderiv ℝ (horizDiffQuot h (fun z ↦ w z i)) y e₀ = (fderiv ℝ w_h y e₀) i := by
          intro y hy
          have hfun : horizDiffQuot h (fun z ↦ w z i) =
              (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ w_h :=
            funext fun z ↦ (vecHorizDiffQuot_apply_coord h w z i).symm
          have hdy := ((hw_h_cd.of_le one_le_two).differentiableOn one_ne_zero).differentiableAt
            (hS_open.mem_nhds (hS_strip hy))
          rw [hfun]
          exact DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
            hdy.hasFDerivAt).fderiv e₀
        have hc_d : ContinuousOn (fun y ↦
            (fderiv ℝ (horizDiffQuot h (fun z ↦ w z i)) y e₀) ^ 2) closedChannelStrip := by
          have hc' : ContinuousOn (fun y ↦ ((fderiv ℝ w_h y e₀) i) ^ 2) closedChannelStrip :=
            (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
              (hw_h_fd.continuousOn.clm_apply continuousOn_const)).mono hS_strip).pow 2
          exact hc'.congr fun y hy ↦ by rw [heq_d y hy]
        have hi1 := intervalIntegrable_iterated_of_continuousOn hL.le hc_d
        have hi2 := intervalIntegrable_iterated_of_continuousOn hL.le
          (continuousOn_sum_fderiv_sq hS_strip hw_h_fd 1)
        refine intervalIntegral.integral_mono_on (by positivity) hi1.2
          (by simpa only [one_mul] using hi2.2) fun x₁ hx₁ ↦
          intervalIntegral.integral_mono_on (by norm_num) (hi1.1 x₁ (Set.Icc_subset_uIcc hx₁))
            (by simpa only [one_mul] using hi2.1 x₁ (Set.Icc_subset_uIcc hx₁)) fun y hy ↦ ?_
        rw [heq_d _ (mem_closedChannelStrip_iff.2 (by simpa using hy))]
        have h_row : ((fderiv ℝ w_h (pt2 x₁ y) e₀) i) ^ 2 ≤
            ∑ j : Fin 2, ((fderiv ℝ w_h (pt2 x₁ y) (EuclideanSpace.single j 1)) i) ^ 2 :=
          Finset.single_le_sum
            (f := fun j : Fin 2 ↦ ((fderiv ℝ w_h (pt2 x₁ y) (EuclideanSpace.single j 1)) i) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
        exact h_row.trans (Finset.single_le_sum
          (f := fun i' : Fin 2 ↦
            ∑ j : Fin 2, ((fderiv ℝ w_h (pt2 x₁ y) (EuclideanSpace.single j 1)) i') ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      rw [heq_int, cellL2Norm_apply]
      exact hfour.trans (mul_le_mul (Real.sqrt_le_sqrt hf_le) (Real.sqrt_le_sqrt hw_le)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hfh_c : ContinuousOn (vecHorizDiffQuot h f) closedChannelStrip := by
      have heq : vecHorizDiffQuot h f =
          fun z ↦ (1 / h) • (f (pt2 (z 0 + h) (z 1)) - f z) := funext fun z ↦ by
        have hpt : z + horizShift h = pt2 (z 0 + h) (z 1) := by ext i; fin_cases i <;> simp
        simp [vecHorizDiffQuot, hpt]
      rw [heq]
      have hsh : ContinuousOn (fun z : E2 ↦ f (pt2 (z 0 + h) (z 1))) closedChannelStrip :=
        hcf.comp (contDiff_pt2_uncurry.continuous.comp
          ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add continuous_const).prodMk
            ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))).continuousOn
          fun z hz ↦ mem_closedChannelStrip_iff.2 (by simpa using mem_closedChannelStrip_iff.1 hz)
      exact (continuousOn_const (c := (1 / h : ℝ))).smul (hsh.sub hcf)
    have hwh_c : ContinuousOn w_h closedChannelStrip := hw_h_cd.continuousOn.mono hS_strip
    have hc_prod (i : Fin 2) : ContinuousOn (fun z ↦ vecHorizDiffQuot h f z i * w_h z i)
        closedChannelStrip :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hfh_c).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hwh_c)
    have hi_prod (i : Fin 2) := intervalIntegrable_iterated_of_continuousOn hL.le (hc_prod i)
    have hsplit_inner :
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪vecHorizDiffQuot h f (pt2 x₁ x₂), w_h (pt2 x₁ x₂)⟫_ℝ) =
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          vecHorizDiffQuot h f (pt2 x₁ x₂) 0 * w_h (pt2 x₁ x₂) 0) +
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          vecHorizDiffQuot h f (pt2 x₁ x₂) 1 * w_h (pt2 x₁ x₂) 1) := by
      have heq (x₁ x₂ : ℝ) : ⟪vecHorizDiffQuot h f (pt2 x₁ x₂), w_h (pt2 x₁ x₂)⟫_ℝ =
          vecHorizDiffQuot h f (pt2 x₁ x₂) 0 * w_h (pt2 x₁ x₂) 0 +
            vecHorizDiffQuot h f (pt2 x₁ x₂) 1 * w_h (pt2 x₁ x₂) 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
      simp_rw [heq]
      rw [← intervalIntegral.integral_add (hi_prod 0).2 (hi_prod 1).2]
      refine intervalIntegral.integral_congr fun x₁ hx₁ ↦ ?_
      change ∫ x₂ in (-1 : ℝ)..1,
          (vecHorizDiffQuot h f (pt2 x₁ x₂) 0 * w_h (pt2 x₁ x₂) 0 +
            vecHorizDiffQuot h f (pt2 x₁ x₂) 1 * w_h (pt2 x₁ x₂) 1) = _
      rw [intervalIntegral.integral_add ((hi_prod 0).1 x₁ hx₁) ((hi_prod 1).1 x₁ hx₁)]
    have hpair_le :
        (∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
          ⟪∇ r_h (pt2 x₁ x₂) - μ • Δ w_h (pt2 x₁ x₂), w_h (pt2 x₁ x₂)⟫_ℝ) ≤
        (4 / μ) * cellL2NormSq L f + (μ / 4) * D_h := by
      rw [hpair_eq, hsplit_inner]
      have h1 := (le_abs_self _).trans (hcoord_pair 0)
      have h2 := (le_abs_self _).trans (hcoord_pair 1)
      have hyoung : 2 * (cellL2Norm L f * Real.sqrt D_h) ≤
          (4 / μ) * cellL2NormSq L f + (μ / 4) * D_h := by
        have hsq_D := Real.sq_sqrt hD_h_nn
        have hsq_f := Real.sq_sqrt (cellL2NormSq_nonneg hL.le f)
        rw [← cellL2Norm_apply] at hsq_f
        refine le_of_mul_le_mul_left ?_ hμ
        rw [mul_add, show μ * ((4 / μ) * cellL2NormSq L f) = 4 * cellL2NormSq L f by
          field_simp [hμ.ne']]
        have hsq0 : 0 ≤ (2 * cellL2Norm L f - (μ / 2) * Real.sqrt D_h) ^ 2 := sq_nonneg _
        have hmul_id : (2 * cellL2Norm L f - (μ / 2) * Real.sqrt D_h) ^ 2 =
            4 * cellL2Norm L f ^ 2 + μ * ((μ / 4) * Real.sqrt D_h ^ 2) -
              μ * (2 * (cellL2Norm L f * Real.sqrt D_h)) := by ring
        rw [hsq_D, hsq_f] at hmul_id
        linarith
      linarith
    have hw_h_l2 : cellL2NormSq L w_h ≤
        C₁ * (cellL2NormSq L f + cellL2NormSq L w) := by
      refine (cellL2NormSq_vecHorizDiffQuot_le hL hh hU hstrip (hw.of_le one_le_two) hw_per).trans
        ?_
      refine (?_ : _ ≤ ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2,
          ((fderiv ℝ w (pt2 x₁ x₂) (EuclideanSpace.single j 1)) i) ^ 2).trans hgrad_w
      have hw_fd := hw.fderiv_of_isOpen hU (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
      have hc0 : ContinuousOn (fun z ↦ ∑ i : Fin 2, ((fderiv ℝ w z e₀) i) ^ 2)
          closedChannelStrip := by
        have hci (i : Fin 2) : ContinuousOn (fun z ↦ ((fderiv ℝ w z e₀) i) ^ 2)
            closedChannelStrip :=
          (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
            (hw_fd.continuousOn.clm_apply continuousOn_const)).mono hstrip).pow 2
        simp only [Fin.sum_univ_two]; exact (hci 0).add (hci 1)
      have hi0 := intervalIntegrable_iterated_of_continuousOn hL.le hc0
      have hi_all := intervalIntegrable_iterated_of_continuousOn hL.le
        (continuousOn_sum_fderiv_sq hstrip hw_fd 1)
      refine intervalIntegral.integral_mono_on (by positivity) hi0.2
        (by simpa only [one_mul] using hi_all.2) fun x₁ hx₁ ↦
        intervalIntegral.integral_mono_on (by norm_num) (hi0.1 x₁ (Set.Icc_subset_uIcc hx₁))
          (by simpa only [one_mul] using hi_all.1 x₁ (Set.Icc_subset_uIcc hx₁)) fun x₂ _ ↦ ?_
      simp only [Fin.sum_univ_two]
      linarith [sq_nonneg ((fderiv ℝ w (pt2 x₁ x₂) e₁) 0),
        sq_nonneg ((fderiv ℝ w (pt2 x₁ x₂) e₁) 1)]
    have hD_mul : (μ / 4) * D_h ≤
        (4 / μ + M_Ξ * (1 + 4 / ε_tr) * C₁) * (cellL2NormSq L f + cellL2NormSq L w) := by
      have h0 : 0 ≤ M_Ξ * (1 + 4 / ε_tr) := by positivity
      have hw_nn : 0 ≤ cellL2NormSq L w := cellL2NormSq_nonneg hL.le w
      have hmul_f : (4 / μ) * cellL2NormSq L f ≤
          (4 / μ) * (cellL2NormSq L f + cellL2NormSq L w) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hw_nn) (by positivity)
      have hmul_w := mul_le_mul_of_nonneg_left hw_h_l2 h0
      rw [← mul_assoc] at hmul_w
      dsimp only [M_Ξ, ε_tr] at hmul_w ⊢
      linarith
    have hC₂_eq : C₂ * (μ / 4) = 4 / μ + M_Ξ * (1 + 4 / ε_tr) * C₁ := by
      dsimp [C₂]; field_simp [hμ.ne']
    rw [← hC₂_eq] at hD_mul
    exact le_of_mul_le_mul_left (by nlinarith) (by positivity : 0 < μ / 4)
  -- Pass `h_k = 1 / (k + 1) → 0` via dominated convergence on `periodicCell L`
  set P : ℝ := 2 * Real.pi * L
  have hP : 0 < P := by positivity
  let μL : Measure E2 := volume.restrict (periodicCell L : Set E2)
  have hμL_fin : IsFiniteMeasure μL :=
    isFiniteMeasure_restrict.2 (isBounded_channelSlice 0 P).measure_lt_top.ne
  let K₁ : Set E2 := (fun p : ℝ × ℝ ↦ pt2 p.1 p.2) '' (Icc 0 (P + 1) ×ˢ Icc (-1 : ℝ) 1)
  have hK₁_compact : IsCompact K₁ :=
    (isCompact_Icc.prod isCompact_Icc).image contDiff_pt2_uncurry.continuous
  have hK₁_conv : Convex ℝ K₁ := by
    have heq : K₁ = {y : E2 | 0 ≤ y 0 ∧ y 0 ≤ P + 1 ∧ -1 ≤ y 1 ∧ y 1 ≤ 1} := by
      ext y; constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, rfl⟩
        exact ⟨by simpa using ha1, by simpa using ha2, by simpa using hb1, by simpa using hb2⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨(y 0, y 1), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, pt2_coords y⟩
    rw [heq]
    have hI0 : Convex ℝ (Icc (0 : ℝ) (P + 1)) := convex_Icc _ _
    have hI1 : Convex ℝ (Icc (-1 : ℝ) 1) := convex_Icc _ _
    have hinter : {y : E2 | 0 ≤ y 0 ∧ y 0 ≤ P + 1 ∧ -1 ≤ y 1 ∧ y 1 ≤ 1} =
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap ⁻¹' Icc 0 (P + 1)) ∩
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap ⁻¹' Icc (-1 : ℝ) 1) := by
      ext y; simp [mem_Icc, and_assoc]
    rw [hinter]
    exact (hI0.linear_preimage _).inter (hI1.linear_preimage _)
  have hK₁_sub : K₁ ⊆ horizStrip ρ := by
    rintro _ ⟨⟨_, _⟩, ⟨_, hb⟩, rfl⟩
    exact hS_strip (mem_closedChannelStrip_iff.2 (by simpa using hb))
  have hwS_fd : ContDiffOn ℝ 1 (fderiv ℝ w) (horizStrip ρ) :=
    hwS.fderiv_of_isOpen hS_open (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
  have hM_bound (j : Fin 2) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ K₁, ‖fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single j 1)) y‖ ≤ M := by
    have hc : ContinuousOn (fun y ↦
        ‖fderiv ℝ (fun z ↦ fderiv ℝ w z (EuclideanSpace.single j 1)) y‖) K₁ :=
      (((hwS_fd.clm_apply (contDiffOn_const (c :=
        EuclideanSpace.single j 1))).continuousOn_fderiv_of_isOpen
        hS_open le_rfl).mono hK₁_sub).norm
    obtain ⟨M, hM⟩ := hK₁_compact.exists_bound_of_continuousOn hc
    exact ⟨max M 0, le_max_right _ _, fun y hy ↦ by
      have := hM y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)⟩
  choose M hM_nn hM using hM_bound
  let M_tot : ℝ := 2 * (M 0 ^ 2 + M 1 ^ 2)
  let hseq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hh_pos (k : ℕ) : 0 < hseq k := by dsimp [hseq]; positivity
  have hh_le_one (k : ℕ) : hseq k ≤ 1 := by
    dsimp [hseq]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hh_tend : Tendsto hseq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Fseq : ℕ → E2 → ℝ := fun k x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
    ((fderiv ℝ (vecHorizDiffQuot (hseq k) w) x (EuclideanSpace.single j 1)) i) ^ 2
  let Flim : E2 → ℝ := fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
    ((fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x (EuclideanSpace.single j 1)) i) ^ 2
  have hFseq_meas (k : ℕ) : AEStronglyMeasurable (Fseq k) μL := by
    have hwk := contDiffOn_vecHorizDiffQuot hwS (hseq k)
    have hwk_fd := hwk.fderiv_of_isOpen hS_open (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
    have hc : ContinuousOn (Fseq k) closedChannelStrip := by
      have hterm (i j : Fin 2) : ContinuousOn (fun x ↦
          ((fderiv ℝ (vecHorizDiffQuot (hseq k) w) x (EuclideanSpace.single j 1)) i) ^ 2)
          closedChannelStrip :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (hwk_fd.continuousOn.clm_apply continuousOn_const)).mono hS_strip).pow 2
      simp only [Fseq, Fin.sum_univ_two]
      exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
    exact (hc.mono (periodicCell_subset_closedChannelStrip L)).aestronglyMeasurable
      (periodicCell L).isOpen.measurableSet
  have hFseq_bound (k : ℕ) : ∀ᵐ x ∂μL, ‖Fseq k x‖ ≤ M_tot := by
    refine (ae_restrict_mem (periodicCell L).isOpen.measurableSet).mono fun x hx ↦ ?_
    rw [SetLike.mem_coe, mem_channelSlice_iff] at hx
    have hxK : x ∈ K₁ := ⟨(x 0, x 1), ⟨⟨hx.1.le, by linarith [hx.2.1]⟩,
      ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩, pt2_coords x⟩
    have hxhK : x + horizShift (hseq k) ∈ K₁ := ⟨(x 0 + hseq k, x 1),
      ⟨⟨by linarith [hx.1, hh_pos k], by linarith [hx.2.1, hh_le_one k]⟩,
        ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩, by ext i; fin_cases i <;> simp⟩
    have h_entry (i j : Fin 2) :
        ((fderiv ℝ (vecHorizDiffQuot (hseq k) w) x (EuclideanSpace.single j 1)) i) ^ 2 ≤
          M j ^ 2 := by
      have hxs : x ∈ horizStrip ρ := hK₁_sub hxK
      let gj : E2 → E2 := fun z ↦ fderiv ℝ w z (EuclideanSpace.single j 1)
      have hdiff_gj : ∀ y ∈ K₁, DifferentiableAt ℝ gj y := fun y hy ↦
        ((hwS_fd.clm_apply (contDiffOn_const (c := EuclideanSpace.single j 1))).differentiableOn
          one_ne_zero).differentiableAt (hS_open.mem_nhds (hK₁_sub hy))
      have hmvt := hK₁_conv.norm_image_sub_le_of_norm_fderiv_le hdiff_gj (hM j) hxK hxhK
      have hdist : ‖x + horizShift (hseq k) - x‖ = hseq k := by
        rw [add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [horizShift_apply_zero, horizShift_apply_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq (hh_pos k).le]
      rw [hdist] at hmvt
      have hle_gj : ‖(fderiv ℝ (vecHorizDiffQuot (hseq k) w) x) (EuclideanSpace.single j 1)‖ ≤
          M j := by
        rw [fderiv_vecHorizDiffQuot hwS (hseq k) hxs]
        simp only [smul_apply, sub_apply]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (1 / hseq k) * ‖gj (x + horizShift (hseq k)) - gj x‖
            ≤ (1 / hseq k) * (M j * hseq k) :=
              mul_le_mul_of_nonneg_left hmvt (by positivity)
          _ = M j := by field_simp [(hh_pos k).ne']
      have hcomp : |((fderiv ℝ (vecHorizDiffQuot (hseq k) w) x (EuclideanSpace.single j 1)) i)| ≤
          M j := (PiLp.norm_apply_le _ i).trans hle_gj
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (hM_nn j)).2 hcomp
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [Fin.sum_univ_two, M_tot]
    linarith [h_entry 0 0, h_entry 0 1, h_entry 1 0, h_entry 1 1]
  have hFseq_lim : ∀ᵐ x ∂μL, Tendsto (fun k ↦ Fseq k x) atTop (𝓝 (Flim x)) := by
    refine (ae_restrict_mem (periodicCell L).isOpen.measurableSet).mono fun x hx ↦ ?_
    have hxs : x ∈ horizStrip ρ := hS_strip (periodicCell_subset_closedChannelStrip L hx)
    have hterm_lim (i j : Fin 2) :
        Tendsto (fun k ↦ ((fderiv ℝ (vecHorizDiffQuot (hseq k) w) x
            (EuclideanSpace.single j 1)) i) ^ 2) atTop
          (𝓝 (((fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x
            (EuclideanSpace.single j 1)) i) ^ 2)) := by
      let gj : E2 → E2 := fun z ↦ fderiv ℝ w z (EuclideanSpace.single j 1)
      have hgj_diff : DifferentiableAt ℝ gj x :=
        ((hwS_fd.clm_apply (contDiffOn_const (c := EuclideanSpace.single j 1))).differentiableOn
          one_ne_zero).differentiableAt (hS_open.mem_nhds hxs)
      have hline : HasDerivAt (fun t : ℝ ↦ gj (x + t • e₀)) (fderiv ℝ gj x e₀) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ x + t • e₀) (0 + (1 : ℝ) • e₀) 0 :=
          (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e₀)
        rw [zero_add, one_smul] at hlin
        have hfg : HasFDerivAt gj (fderiv ℝ gj x) (x + (0 : ℝ) • e₀) := by
          simpa using hgj_diff.hasFDerivAt
        exact hfg.comp_hasDerivAt 0 hlin
      have hlim_vec :
          Tendsto (fun k ↦ (hseq k)⁻¹ • (gj (x + hseq k • e₀) - gj x)) atTop
            (𝓝 (fderiv ℝ gj x e₀)) := by
        have hslope := hline.tendsto_slope_zero
        have heq_s : (fun k ↦ (hseq k)⁻¹ • (gj (x + hseq k • e₀) - gj x)) =
            fun k ↦ (hseq k)⁻¹ • (gj (x + (0 + hseq k) • e₀) - gj (x + (0 : ℝ) • e₀)) := by
          ext k; simp
        rw [heq_s]
        simpa only [Function.comp_def] using hslope.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hh_tend
            (Filter.Eventually.of_forall fun k ↦ (hh_pos k).ne'))
      have h_eq_k (k : ℕ) :
          fderiv ℝ (vecHorizDiffQuot (hseq k) w) x (EuclideanSpace.single j 1) =
            (hseq k)⁻¹ • (gj (x + hseq k • e₀) - gj x) := by
        have he : horizShift (hseq k) = hseq k • e₀ := by ext l; fin_cases l <;> simp
        rw [fderiv_vecHorizDiffQuot hwS (hseq k) hxs]
        simp [gj, he, one_div]
      have hcomm : fderiv ℝ gj x e₀ = fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x
          (EuclideanSpace.single j 1) :=
        TauCeti.fderiv_fderiv_apply_comm (hwS.contDiffAt (hS_open.mem_nhds hxs))
          (by simp : minSmoothness ℝ 2 ≤ 2) (EuclideanSpace.single j 1) e₀
      have hlim_coord :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.tendsto.comp
          hlim_vec).pow 2)
      rw [hcomm] at hlim_coord
      simpa only [Function.comp_def, ContinuousLinearMap.coe_proj, PiLp.proj_apply, h_eq_k]
        using hlim_coord
    simp only [Fseq, Flim, Fin.sum_univ_two]
    exact ((hterm_lim 0 0).add (hterm_lim 0 1)).add ((hterm_lim 1 0).add (hterm_lim 1 1))
  have htend_int : Tendsto (fun k ↦ ∫ x, Fseq k x ∂μL) atTop (𝓝 (∫ x, Flim x ∂μL)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M_tot) hFseq_meas
      (integrable_const M_tot) hFseq_bound hFseq_lim
  have hint_eq (k : ℕ) :
      (∫ x, Fseq k x ∂μL) =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2,
          ((fderiv ℝ (vecHorizDiffQuot (hseq k) w) (pt2 x₁ x₂)
            (EuclideanSpace.single j 1)) i) ^ 2 := by
    have hwk := contDiffOn_vecHorizDiffQuot hwS (hseq k)
    have hwk_fd := hwk.fderiv_of_isOpen hS_open (le_refl _ : (1 : ℕ∞ω) + 1 ≤ 2)
    exact (setIntegral_channelSlice_eq_iterated hP.le
      (integrableOn_periodicCell_of_continuousOn L
        (by simpa only [one_mul] using continuousOn_sum_fderiv_sq hS_strip hwk_fd 1))).1
  have hlim_int_eq :
      (∫ x, Flim x ∂μL) =
      ∫ x₁ in (0 : ℝ)..(2 * Real.pi * L), ∫ x₂ in (-1 : ℝ)..1,
        ∑ i : Fin 2, ∑ j : Fin 2,
          ((fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) (pt2 x₁ x₂)
            (EuclideanSpace.single j 1)) i) ^ 2 := by
    have hcont : ContinuousOn Flim closedChannelStrip := by
      have hterm (i j : Fin 2) : ContinuousOn (fun x ↦
          ((fderiv ℝ (fun y ↦ fderiv ℝ w y e₀) x (EuclideanSpace.single j 1)) i) ^ 2)
          closedChannelStrip :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          (((hwS_fd.clm_apply (contDiffOn_const (c := e₀))).continuousOn_fderiv_of_isOpen
            hS_open le_rfl).clm_apply continuousOn_const)).mono hS_strip).pow 2
      simp only [Flim, Fin.sum_univ_two]
      exact ((hterm 0 0).add (hterm 0 1)).add ((hterm 1 0).add (hterm 1 1))
    exact (setIntegral_channelSlice_eq_iterated hP.le
      (integrableOn_periodicCell_of_continuousOn L hcont)).1
  rw [← hlim_int_eq]
  exact le_of_tendsto htend_int (Filter.Eventually.of_forall fun k ↦ by
    rw [hint_eq k]; exact hDQ_bound (hh_pos k).ne')

end PaperLib.NavierSlip
