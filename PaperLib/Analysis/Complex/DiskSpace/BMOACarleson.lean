/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BMOA
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Fourier.Hardy.RadialMean
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Szegő Projection, $(L^1(\mathbb{T}))^*$, and Carleson Measures for $\mathrm{BMOA}(\mathbb{D})$

Under standard Lean axioms, analytic foundations linking `Complex.DiskBMOASpace` to contractive
radial dilations,
the analytic Szegő projection from $L^\infty(\mathbb{T})$, $(L^1(\mathbb{T}))^*$ representation,
the logarithmic Littlewood–Paley pairing identity, and Carleson measures on the open unit disk:

- `Complex.DiskBMOASpace.dilate`, `Complex.DiskBMOASpace.norm_dilate_le`: radial dilation
  contraction on `DiskBMOASpace` via Littlewood subordination.
- `Complex.mobiusCircle`, `Complex.map_mobiusCircle_withDensity_poissonKernel`: boundary
  Möbius pushforward of Poisson harmonic measure to Haar measure.
- `Complex.szegoProj`, `Complex.szegoProjBMOA`, `Complex.norm_szegoProjBMOA_le`:
  analytic Szegő projection $L^\infty(\mathbb{T}) \to \mathrm{BMOA}(\mathbb{D})$
.
- `Complex.exists_memLp_infty_of_Lp_one_dual`: isometric $L^\infty(\mathbb{T})$ representation
  of `(Lp ℂ 1 AddCircle.haarAddCircle) →L[ℂ] ℂ`.
- `Complex.littlewood_paley_pairing_eq`, `Complex.bmoaCarlesonMeasure`,
  `Complex.bmoaCarlesonSector`, `Complex.bmoaCarlesonMeasure_poissonEnergy_le`,
  `Complex.bmoaCarlesonMeasure_sector_le`: Littlewood–Paley pairing identity and Carleson
  Poisson-energy / sector bounds.

The Carleson embedding and universal Fefferman $H^1$–$\mathrm{BMOA}$ pairing inequality live in
`PaperLib.Analysis.Complex.DiskSpace.BMOAFefferman`.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Laplacian NNReal Real

namespace Complex

/-- Monotone sequence of radii `r_n = 1 - 1 / (n + 2)` in `(0, 1)` converging to `1`. -/
def radSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

/-- Positivity of the radius sequence `radSeq n = 1 - 1 / (n + 2)`. -/
theorem radSeq_pos (n : ℕ) : 0 < radSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  dsimp only [radSeq]; linarith

/-- Upper bound `radSeq n < 1`. -/
theorem radSeq_lt_one (n : ℕ) : radSeq n < 1 := by
  have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  dsimp only [radSeq]; linarith

/-- Containment `radSeq n ∈ Set.Ico 0 1`. -/
theorem radSeq_mem_Ico (n : ℕ) : radSeq n ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨(radSeq_pos n).le, radSeq_lt_one n⟩

/-- Convergence `radSeq n → 1` as `n → ∞`. -/
theorem tendsto_radSeq : Tendsto radSeq atTop (𝓝 (1 : ℝ)) := by
  have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) =
      (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) ∘ fun n ↦ n + 1 := by
    ext n; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    (heq ▸ tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
  rwa [sub_zero] at ht

/-- For `r ∈ [0, 1)` and `θ ∈ AddCircle 1`, `r * fourier 1 θ` lies in the open unit disk. -/
theorem mul_fourier_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * AddCircle.fourier (1 : ℤ) θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    AddCircle.fourier_apply, one_zsmul, Circle.norm_coe, mul_one]; exact hr.2

/-- Dilation `z ↦ f (ρ * z)` is differentiable on `ball 0 ρ⁻¹` for `ρ > 0`. -/
theorem differentiableOn_dilate_inv {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) : DifferentiableOn ℂ (fun z ↦ f ((ρ : ℂ) * z)) (ball (0 : ℂ) ρ⁻¹) :=
  fun z hz ↦ by
    have hmem : (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hρ0).trans_eq
        (mul_inv_cancel₀ hρ0.ne')
    exact ((hf.differentiableAt (isOpen_ball.mem_nhds hmem)).comp z
      (differentiableAt_id.const_mul (ρ : ℂ))).differentiableWithinAt

/-- Chain rule for the derivative of the radial dilation `w ↦ f (ρ * w)`. -/
theorem deriv_dilate_apply {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {ρ : ℝ} {z : ℂ} (hmem : (ρ : ℂ) * z ∈ ball (0 : ℂ) 1) :
    deriv (fun w ↦ f ((ρ : ℂ) * w)) z = (ρ : ℂ) * deriv f ((ρ : ℂ) * z) := by
  have hd := (((hf.differentiableAt (isOpen_ball.mem_nhds hmem)).hasDerivAt).comp z
    ((hasDerivAt_id z).const_mul (ρ : ℂ))).deriv
  simpa only [Function.comp_def, id_eq, mul_one, mul_comm (deriv f _)] using hd

/-! ### 1. Littlewood Subordination and Radial Dilation Contraction on `DiskBMOASpace` -/

section Dilation

private lemma harmonicOnNhd_comp_analytic {u : ℂ → ℝ} {φ : ℂ → ℂ} {U V : Set ℂ}
    (hV : IsOpen V) (hu : HarmonicOnNhd u V) (hφ : DifferentiableOn ℂ φ U)
    (hU : IsOpen U) (hmap : MapsTo φ U V) : HarmonicOnNhd (u ∘ φ) U := fun z hz ↦ by
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hV (φ z) (hmap hz)
  obtain ⟨F, hF_an, hF_re⟩ := (hu.mono hbr).exists_analyticOnNhd_ball_re_eq (z := φ z) (R := r)
  have hφ_an : AnalyticAt ℂ φ z := hφ.analyticAt (hU.mem_nhds hz)
  refine (harmonicAt_congr_nhds ?_).mpr ((hF_an (φ z) (mem_ball_self hr)).comp hφ_an).harmonicAt_re
  filter_upwards [hφ_an.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))]
    with w hw
  exact (hF_re hw).symm

private lemma radialL2MeanSq_comp_subordination {h ψ : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
    (hbdd : BddAbove (range fun r : Set.Ico (0 : ℝ) 1 ↦ radialL2MeanSq h r.val))
    (hψ : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1))
    (hψ_map : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hψ0 : ψ 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialL2MeanSq (h ∘ ψ) r ≤ hardyTwoNorm h ^ 2 := by
  have hstep : ∀ s : ℝ, 0 < s → s < 1 →
      radialL2MeanSq (fun z ↦ h ((s : ℂ) * ψ z)) r ≤ hardyTwoNorm h ^ 2 := fun s hs0 hs1 ↦ by
    let hs : ℂ → ℂ := fun w ↦ h ((s : ℂ) * w)
    have hs_inv : 1 < s⁻¹ := (one_lt_inv₀ hs0).mpr hs1
    have hs_diff : DifferentiableOn ℂ hs (ball (0 : ℂ) s⁻¹) := differentiableOn_dilate_inv hh hs0
    let g : ℂ → ℝ := fun w ↦ ‖hs w‖ ^ 2
    have hg_sph : ContinuousOn g (sphere (0 : ℂ) |(1 : ℝ)|) := by
      rw [abs_one]
      exact (hs_diff.continuousOn.mono
        (sphere_subset_closedBall.trans (closedBall_subset_ball hs_inv))).norm.pow 2
    let u : ℂ → ℝ := TauCeti.planarPoissonIntegral g 0 1
    have hu_harm : HarmonicOnNhd u (ball (0 : ℂ) 1) :=
      (TauCeti.harmonicOnNhd_planarPoissonIntegral hg_sph.circleIntegrable').mono
        (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball))
    have hg_le_u : ∀ w ∈ ball (0 : ℂ) 1, g w ≤ u w := fun w hw ↦ by
      have h0 := sqrt_norm_le_planarPoissonIntegral hs_inv (hs_diff.pow 4) hw
      have h4 : (fun ζ : ℂ ↦ √‖(hs ^ 4) ζ‖) = g := by
        ext ζ; change √‖hs ζ ^ 4‖ = ‖hs ζ‖ ^ 2
        rw [norm_pow, show ‖hs ζ‖ ^ 4 = (‖hs ζ‖ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
      exact (congrFun h4 w).symm.trans_le (h0.trans_eq (by rw [h4]))
    have huψ_harm : HarmonicOnNhd (u ∘ ψ) (closedBall (0 : ℂ) |r|) :=
      (harmonicOnNhd_comp_analytic isOpen_ball hu_harm hψ isOpen_ball hψ_map).mono
        (by rw [abs_of_nonneg hr.1]; exact closedBall_subset_ball hr.2)
    have hu0 : u 0 = radialL2MeanSq h s := by
      have hu0_eq : u 0 = Real.circleAverage g 0 1 :=
        (TauCeti.planarPoissonIntegral_def g 0 1 0).trans
          (Real.circleAverage_congr_sphere fun ζ hζ ↦ by
            rw [abs_one, mem_sphere_zero_iff_norm] at hζ; simp [poissonKernel_def, hζ])
      rw [hu0_eq, ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
      exact integral_congr_ae
          (Eventually.of_forall fun θ ↦ by simp [g, hs, AddCircle.fourier_apply])
    have hrad_le : radialL2MeanSq (fun z ↦ h ((s : ℂ) * ψ z)) r ≤
        Real.circleAverage (u ∘ ψ) 0 r := by
      rw [radialL2MeanSq_def, ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((huψ_harm.continuousOn.comp_continuous
          ((continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)).add
            continuous_const) fun θ ↦ by
            change (r : ℂ) * (AddCircle.toCircle θ : ℂ) + 0 ∈ closedBall (0 : ℂ) |r|
            rw [add_zero, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr.1, Circle.norm_coe, mul_one,
              abs_of_nonneg hr.1]).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (Eventually.of_forall fun θ ↦ ?_)
      simpa [g, hs, AddCircle.fourier_apply] using hg_le_u (ψ ((r : ℂ) *
          (AddCircle.toCircle θ : ℂ)))
        (hψ_map (by simpa [AddCircle.fourier_apply] using mul_fourier_mem_ball hr θ))
    have havg_u : Real.circleAverage (u ∘ ψ) 0 r = radialL2MeanSq h s := by
      simpa [hψ0, hu0] using huψ_harm.circleAverage_eq
    exact (hrad_le.trans_eq havg_u).trans
      (by rw [hardyTwoNorm_sq]; exact le_ciSup hbdd ⟨s, ⟨hs0.le, hs1⟩⟩)
  let K : Set ℂ := ψ '' closedBall (0 : ℂ) r
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (hψ.continuousOn.mono (closedBall_subset_ball hr.2))
  have hK_sub : K ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨z, hz, rfl⟩; exact hψ_map (closedBall_subset_ball hr.2 hz)
  obtain ⟨ρ, hρ1, hKρ⟩ : ∃ ρ < (1 : ℝ), K ⊆ closedBall (0 : ℂ) ρ := by
    by_cases hne : K.Nonempty
    · obtain ⟨w₀, hw₀K, hw₀max⟩ := hK_comp.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖w₀‖, mem_ball_zero_iff.mp (hK_sub hw₀K),
        fun w hw ↦ mem_closedBall_zero_iff.mpr (hw₀max hw)⟩
    · exact ⟨0, zero_lt_one, by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hh.continuousOn.mono (closedBall_subset_ball hρ1))
  have hθ_mem : ∀ θ : AddCircle (1 : ℝ), ψ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ) ∈ K := fun θ ↦
    ⟨(r : ℂ) * AddCircle.fourier (1 : ℤ) θ, by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        AddCircle.fourier_apply, one_zsmul, Circle.norm_coe, mul_one], rfl⟩
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (bound := fun _ ↦ M ^ 2)
    (fun n ↦ ?_) (integrable_const _) (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
    (Eventually.of_forall fun θ ↦ ?_))
    (Eventually.of_forall fun n ↦ hstep (radSeq n) (radSeq_pos n) (radSeq_lt_one n))
  · exact ((hh.continuousOn.comp_continuous (continuous_const.mul
      (hψ.continuousOn.comp_continuous (continuous_const.mul (AddCircle.fourier (1 : ℤ)).continuous)
        (mul_fourier_mem_ball hr))) fun θ ↦ by
        change (radSeq n : ℂ) * ψ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ) ∈ ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (radSeq_pos n).le]
        nlinarith [mem_closedBall_zero_iff.mp (hKρ (hθ_mem θ)), radSeq_lt_one n,
          norm_nonneg (ψ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ))]).norm.pow 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM _ (by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (radSeq_pos n).le]
      nlinarith [mem_closedBall_zero_iff.mp (hKρ (hθ_mem θ)), radSeq_lt_one n,
        norm_nonneg (ψ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ))])) 2
  · exact ((hh.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hK_sub (hθ_mem θ)))).tendsto.comp (by
        simpa using ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radSeq).mul_const
          (ψ ((r : ℂ) * AddCircle.fourier (1 : ℤ) θ)))).norm.pow 2

private lemma radialL2MeanSq_dilate_mobius_le (f : DiskBMOASpace) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ico (0 : ℝ) 1) :
    radialL2MeanSq (fun z ↦ f ((r : ℂ) * mobiusInvolution a z) - f ((r : ℂ) * a)) ρ ≤
      f.bmoaSeminorm ^ 2 := by
  have hmap : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  let a' : ℂ := (r : ℂ) * a
  have ha' : a' ∈ ball (0 : ℂ) 1 := hmap ha
  let ψ : ℂ → ℂ := fun z ↦ mobiusInvolution a' ((r : ℂ) * mobiusInvolution a z)
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    (differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha')).comp
      ((differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha)).const_mul (r : ℂ))
      fun _ hz ↦ hmap (mapsTo_mobiusInvolution_ball ha hz)
  have hψ_map : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ hz ↦
    mapsTo_mobiusInvolution_ball ha' (hmap (mapsTo_mobiusInvolution_ball ha hz))
  let h : ℂ → ℂ := fun w ↦ f (mobiusInvolution a' w) - f a'
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) :=
    (f.differentiableOn.comp (differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp ha'))
      (mapsTo_mobiusInvolution_ball ha')).sub (differentiableOn_const _)
  rw [show radialL2MeanSq (fun z ↦ f ((r : ℂ) * mobiusInvolution a z) - f a') ρ =
      radialL2MeanSq (h ∘ ψ) ρ from integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only [Function.comp_def, h, ψ]
        rw [mobiusInvolution_involutive (mem_ball_zero_iff.mp ha')
          (mem_ball_zero_iff.mp (hmap (mapsTo_mobiusInvolution_ball ha
            (mul_fourier_mem_ball hρ θ)))).le])]
  exact (radialL2MeanSq_comp_subordination hh_diff (f.bddAbove_radial_mobius ha')
    hψ_diff hψ_map (by simp [ψ, a']) hρ).trans (pow_le_pow_left₀ (hardyTwoNorm_nonneg _)
      (f.hardyTwoNorm_mobius_sub_le_bmoaSeminorm ha') 2)

/-- Radial dilation `z ↦ f (r * z)` (`0 ≤ r ≤ 1`) as a contraction on `Complex.DiskBMOASpace`. -/
def DiskBMOASpace.dilate (f : DiskBMOASpace) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    DiskBMOASpace :=
  DiskBMOASpace.mkOfDifferentiableOn (fun z ↦ f ((r : ℂ) * z))
    ⟨f.differentiableOn.comp (differentiableOn_id.const_mul (r : ℂ)) fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z],
      f.bmoaSeminorm, f.bmoaSeminorm_nonneg,
      fun _ ha _ hρ ↦ radialL2MeanSq_dilate_mobius_le f hr0 hr1 ha hρ⟩

@[simp, grind =] theorem DiskBMOASpace.dilate_apply_of_mem (f : DiskBMOASpace) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    f.dilate hr0 hr1 z = f ((r : ℂ) * z) :=
  DiskBMOASpace.mkOfDifferentiableOn_apply_of_mem _ hz

/-- Radial dilation does not increase the BMOA seminorm. -/
theorem DiskBMOASpace.bmoaSeminorm_dilate_le (f : DiskBMOASpace) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (f.dilate hr0 hr1).bmoaSeminorm ≤ f.bmoaSeminorm := by
  refine DiskBMOASpace.bmoaSeminorm_le_of_radial_le f.bmoaSeminorm_nonneg fun a ha ρ hρ ↦ ?_
  rw [show radialL2MeanSq (fun z ↦ f.dilate hr0 hr1 (mobiusInvolution a z) -
      f.dilate hr0 hr1 a) ρ =
      radialL2MeanSq (fun z ↦ f ((r : ℂ) * mobiusInvolution a z) - f ((r : ℂ) * a)) ρ from
    integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only
      rw [f.dilate_apply_of_mem hr0 hr1 (mapsTo_mobiusInvolution_ball ha
        (mul_fourier_mem_ball hρ θ)), f.dilate_apply_of_mem hr0 hr1 ha])]
  exact radialL2MeanSq_dilate_mobius_le f hr0 hr1 ha hρ

/-- Radial dilation is a contraction on `DiskBMOASpace`. -/
theorem DiskBMOASpace.norm_dilate_le (f : DiskBMOASpace) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖f.dilate hr0 hr1‖ ≤ ‖f‖ := by
  rw [DiskBMOASpace.norm_eq_norm_zero_add_bmoaSeminorm,
    DiskBMOASpace.norm_eq_norm_zero_add_bmoaSeminorm,
    f.dilate_apply_of_mem hr0 hr1 (mem_ball_self zero_lt_one), mul_zero]
  linarith [f.bmoaSeminorm_dilate_le hr0 hr1]

end Dilation

/-! ### 2. Boundary Möbius Pushforward, Szegő Projection, and $(L^1(\mathbb{T}))^*$ -/

section SzegoAndDual

/-- Boundary Möbius involution on `AddCircle (1 : ℝ)` induced by `mobiusInvolution a`. -/
def mobiusCircle (a : ℂ) (θ : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  ((Complex.arg (mobiusInvolution a (AddCircle.toCircle θ : ℂ)) / (2 * π) : ℝ) : AddCircle (1 : ℝ))

/-- Measurability of the boundary Möbius involution `mobiusCircle a`. -/
theorem measurable_mobiusCircle {a : ℂ} (ha : ‖a‖ < 1) : Measurable (mobiusCircle a) :=
  AddCircle.measurable_mk'.comp ((Complex.measurable_arg.comp
    ((continuousOn_mobiusInvolution_closedBall ha).comp_continuous
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle) fun θ ↦ by
        change (AddCircle.toCircle θ : ℂ) ∈ closedBall (0 : ℂ) 1
        simp [Circle.norm_coe]).measurable).div_const _)

/-- Circle embedding of `mobiusCircle a θ` agrees with `mobiusInvolution a` on the circle. -/
theorem toCircle_mobiusCircle {a : ℂ} (ha : ‖a‖ < 1) (θ : AddCircle (1 : ℝ)) :
    (AddCircle.toCircle (mobiusCircle a θ) : ℂ) =
      mobiusInvolution a (AddCircle.toCircle θ : ℂ) := by
  have hnorm : ‖mobiusInvolution a (AddCircle.toCircle θ : ℂ)‖ = 1 :=
    norm_mobiusInvolution_eq_one ha (Circle.norm_coe _)
  dsimp only [mobiusCircle]
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp,
    show 2 * π * (Complex.arg (mobiusInvolution a (AddCircle.toCircle θ : ℂ)) / (2 * π)) =
      Complex.arg (mobiusInvolution a (AddCircle.toCircle θ : ℂ)) by field_simp [Real.pi_ne_zero]]
  simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I (mobiusInvolution a (AddCircle.toCircle θ : ℂ))

/-- Fundamental Fourier mode composed with `mobiusCircle a`. -/
theorem fourier_one_mobiusCircle {a : ℂ} (ha : ‖a‖ < 1) (θ : AddCircle (1 : ℝ)) :
    AddCircle.fourier (1 : ℤ) (mobiusCircle a θ) =
        mobiusInvolution a (AddCircle.fourier (1 : ℤ) θ) := by
  simpa [AddCircle.fourier_apply, one_zsmul] using toCircle_mobiusCircle ha θ

/-- `mobiusCircle a` is an involution on `AddCircle (1 : ℝ)` when `‖a‖ < 1`. -/
theorem mobiusCircle_involutive {a : ℂ} (ha : ‖a‖ < 1) (θ : AddCircle (1 : ℝ)) :
    mobiusCircle a (mobiusCircle a θ) = θ := by
  apply AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero; apply Subtype.ext
  rw [toCircle_mobiusCircle ha, toCircle_mobiusCircle ha,
    mobiusInvolution_involutive ha (Circle.norm_coe _).le]

private lemma integral_poissonKernel_mul_fourier_mobiusCircle {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (n : ℤ) :
    ∫ θ : AddCircle (1 : ℝ),
        poissonKernel 0 a (AddCircle.toCircle θ : ℂ) • AddCircle.fourier n (mobiusCircle a θ)
        ∂AddCircle.haarAddCircle =
      ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂AddCircle.haarAddCircle := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hRHS : ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂AddCircle.haarAddCircle =
      if n = 0 then 1 else 0 := by
    by_cases hn : n = 0
    · subst hn; simp [AddCircle.fourier_apply]
    · have h0 : AddCircle.fourierCoeff (fun θ : AddCircle (1 : ℝ) ↦ AddCircle.fourier n θ) 0 =
          ∫ θ : AddCircle (1 : ℝ), AddCircle.fourier n θ ∂AddCircle.haarAddCircle := by
        simp [AddCircle.fourierCoeff, AddCircle.fourier_apply]
      rw [← h0, AddCircle.fourierCoeff_fourier]; simp [hn, Ne.symm hn]
  rw [hRHS]
  have hnat : ∀ k : ℕ,
      ∫ θ : AddCircle (1 : ℝ),
          poissonKernel 0 a (AddCircle.toCircle θ : ℂ) • AddCircle.fourier (k : ℤ)
              (mobiusCircle a θ)
          ∂AddCircle.haarAddCircle = if k = 0 then 1 else 0 := fun k ↦ by
    obtain ⟨R₀, hR₀, hden⟩ : ∃ R₀ : ℝ, 1 < R₀ ∧ ∀ z ∈ ball (0 : ℂ) R₀, 1 - star a * z ≠ 0 := by
      by_cases ha0 : a = 0
      · exact ⟨2, one_lt_two, fun _ _ ↦ by simp [ha0]⟩
      · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        have hinv : 1 < ‖a‖⁻¹ := (one_lt_inv₀ hapos).mpr ha1
        refine ⟨(1 + ‖a‖⁻¹) / 2, by linarith, fun z hz h0 ↦ ?_⟩
        have h1 : ‖star a * z‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, norm_star] at h1
        have hlt : ‖a‖ * ‖z‖ < 1 :=
          (mul_lt_mul_of_pos_left (by linarith [mem_ball_zero_iff.mp hz, hinv]) hapos).trans_eq
            (mul_inv_cancel₀ hapos.ne')
        linarith
    have hdiff : DifferentiableOn ℂ (fun z ↦ mobiusInvolution a z ^ k) (ball (0 : ℂ) R₀) :=
      ((differentiableOn_const a |>.sub differentiableOn_id).div
        (differentiableOn_const 1 |>.sub
          ((differentiableOn_const (star a)).mul differentiableOn_id)) hden).pow k
    have hP := holomorphic_eq_circleAverage_poissonKernel_smul hR₀ hdiff ha
    rw [mobiusInvolution_self, ← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)] at hP
    rw [show (∫ θ : AddCircle (1 : ℝ),
          poissonKernel 0 a (AddCircle.toCircle θ : ℂ) • AddCircle.fourier (k : ℤ)
              (mobiusCircle a θ)
          ∂AddCircle.haarAddCircle) =
        ∫ θ : AddCircle (1 : ℝ), poissonKernel 0 a (AddCircle.toCircle θ : ℂ) •
          mobiusInvolution a (AddCircle.toCircle θ : ℂ) ^ k ∂AddCircle.haarAddCircle from
      integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only; congr 1
        rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow,
          toCircle_mobiusCircle ha1]),
      show (∫ θ : AddCircle (1 : ℝ), poissonKernel 0 a (AddCircle.toCircle θ : ℂ) •
          mobiusInvolution a (AddCircle.toCircle θ : ℂ) ^ k ∂AddCircle.haarAddCircle) =
        (0 : ℂ) ^ k by simpa using hP.symm]
    by_cases hk : k = 0 <;> simp [hk]
  cases n with
  | ofNat k => simpa using hnat k
  | negSucc k =>
    simp only [show (Int.negSucc k : ℤ) ≠ 0 by omega, ↓reduceIte]
    rw [show ∫ θ : AddCircle (1 : ℝ), poissonKernel 0 a (AddCircle.toCircle θ : ℂ) •
          AddCircle.fourier (Int.negSucc k) (mobiusCircle a θ) ∂AddCircle.haarAddCircle =
        conj (∫ θ : AddCircle (1 : ℝ), poissonKernel 0 a (AddCircle.toCircle θ : ℂ) •
          AddCircle.fourier ((k + 1 : ℕ) : ℤ) (mobiusCircle a θ) ∂AddCircle.haarAddCircle) by
      rw [← integral_conj]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only
        rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal,
          AddCircle.fourier_apply, AddCircle.fourier_apply,
          show Int.negSucc k = -((k + 1 : ℕ) : ℤ) from rfl, neg_zsmul,
          AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]), hnat (k + 1)]
    simp

/-- **Harmonic-measure pushforward**: `mobiusCircle a` pushes the Poisson-weighted Haar measure
`poissonKernel 0 a (toCircle θ) dθ` forward to normalized Haar measure `AddCircle.haarAddCircle`. -/
theorem map_mobiusCircle_withDensity_poissonKernel {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    (AddCircle.haarAddCircle.withDensity
      (fun θ : AddCircle (1 : ℝ) ↦
        ENNReal.ofReal (poissonKernel 0 a (AddCircle.toCircle θ : ℂ)))).map
      (mobiusCircle a) = AddCircle.haarAddCircle := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let w : AddCircle (1 : ℝ) → ℝ := fun θ ↦ poissonKernel 0 a (AddCircle.toCircle θ : ℂ)
  have hw_nn : ∀ θ, 0 ≤ w θ := fun θ ↦
    TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using ha1.le)
  have hw_cont : Continuous w :=
    (TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
      (by simpa [abs_one] using sphere_disjoint_ball) ha)).comp_continuous
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle) fun θ ↦ by
        rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe _
  let μ : Measure (AddCircle (1 : ℝ)) :=
    (AddCircle.haarAddCircle.withDensity (fun θ ↦ ENNReal.ofReal (w θ))).map (mobiusCircle a)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.map_apply (measurable_mobiusCircle ha1) MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hw_nn)).mp
      (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2⟩
  let mkCLM : ∀ (ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ν],
      C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ := fun ν _ ↦
    LinearMap.mkContinuous
      { toFun := fun F ↦ ∫ θ, F θ ∂ν
        map_add' := fun F G ↦ integral_add
          (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c F ↦ by
          change ∫ θ, c * F θ ∂ν = c * ∫ θ, F θ ∂ν; exact integral_const_mul c F }
      (ν univ).toReal fun F ↦ (norm_integral_le_integral_norm _).trans
        ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const ‖F‖) (Eventually.of_forall fun θ ↦ F.norm_coe_le_norm θ)).trans_eq
          (by simp [Measure.real, mul_comm]))
  have hΦ_eq : mkCLM μ = mkCLM AddCircle.haarAddCircle := by
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (AddCircle.span_fourier_closure_eq_top (T := (1 : ℝ)))) ?_
    rintro _ ⟨n, rfl⟩
    change ∫ θ, AddCircle.fourier n θ ∂μ = ∫ θ, AddCircle.fourier n θ ∂AddCircle.haarAddCircle
    rw [integral_map (measurable_mobiusCircle ha1).aemeasurable
      (AddCircle.fourier n).continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      show (∫ θ : AddCircle (1 : ℝ),
            (ENNReal.ofReal (w θ)).toReal • AddCircle.fourier n
                (mobiusCircle a θ) ∂AddCircle.haarAddCircle) =
          ∫ θ : AddCircle (1 : ℝ),
            poissonKernel 0 a (AddCircle.toCircle θ : ℂ) • AddCircle.fourier n (mobiusCircle a θ)
            ∂AddCircle.haarAddCircle from
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only [w]; rw [ENNReal.toReal_ofReal (hw_nn θ)])]
    exact integral_poissonKernel_mul_fourier_mobiusCircle ha n
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  let F : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun θ ↦ (f θ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hF : (∫ θ, F θ ∂μ).re = (∫ θ, F θ ∂AddCircle.haarAddCircle).re :=
    congrArg Complex.re (DFunLike.congr_fun hΦ_eq F)
  have hre : ∀ (ν : Measure (AddCircle (1 : ℝ))) [IsFiniteMeasure ν],
      (∫ θ, F θ ∂ν).re = ∫ θ, f θ ∂ν := fun ν _ ↦ by
    simpa [F] using (Complex.reCLM.integral_comp_comm
      (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  rwa [hre μ, hre AddCircle.haarAddCircle] at hF

private lemma eLpNorm_infty_comp_mobiusCircle_le {ψ : AddCircle (1 : ℝ) → ℂ}
    (hψ : MemLp ψ ∞ AddCircle.haarAddCircle) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    MemLp (ψ ∘ mobiusCircle a) ∞ AddCircle.haarAddCircle ∧
      eLpNorm (ψ ∘ mobiusCircle a) ∞ AddCircle.haarAddCircle ≤
        eLpNorm ψ ∞ AddCircle.haarAddCircle := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  let w : AddCircle (1 : ℝ) → ℝ≥0∞ :=
    fun θ ↦ ENNReal.ofReal (poissonKernel 0 a (AddCircle.toCircle θ : ℂ))
  have hw_meas : Measurable w :=
    ((TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
      (by simpa [abs_one] using sphere_disjoint_ball) ha)).comp_continuous
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle) fun θ ↦ by
        rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe _).measurable.ennreal_ofReal
  have hqmp : QuasiMeasurePreserving (mobiusCircle a)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    refine QuasiMeasurePreserving.mono_left (μa := AddCircle.haarAddCircle.withDensity w) ?_
      (withDensity_absolutelyContinuous' hw_meas.aemeasurable (Eventually.of_forall fun θ ↦ ?_))
    · nth_rw 2 [← map_mobiusCircle_withDensity_poissonKernel ha]
      exact ⟨(measurable_mobiusCircle ha1).aemeasurable, Measure.AbsolutelyContinuous.rfl⟩
    · refine (ENNReal.ofReal_pos.mpr ?_).ne'
      rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow]
      exact div_pos (by nlinarith [norm_nonneg a]) (pow_pos (norm_pos_iff.mpr fun h0 ↦ by
        have h1 := congrArg norm (sub_eq_zero.mp h0); rw [Circle.norm_coe] at h1; linarith) 2)
  have hmeas : AEStronglyMeasurable (ψ ∘ mobiusCircle a) AddCircle.haarAddCircle :=
    hψ.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  let C : ℝ := (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal
  have h0 : ∀ᵐ θ ∂AddCircle.haarAddCircle, ‖ψ θ‖ ≤ C := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup ψ AddCircle.haarAddCircle] with θ hθ
    rw [← eLpNorm_exponent_top hψ.aestronglyMeasurable] at hθ
    have h1 := ENNReal.toReal_mono hψ.eLpNorm_ne_top hθ
    rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
  have hae : ∀ᵐ θ ∂AddCircle.haarAddCircle, ‖(ψ ∘ mobiusCircle a) θ‖ ≤ C := by
    rw [ae_iff] at h0 ⊢; exact hqmp.preimage_null h0
  exact ⟨memLp_top_of_bound hmeas C hae, by
    rw [eLpNorm_exponent_top hmeas]
    exact (eLpNormEssSup_le_of_ae_bound hae).trans_eq (ENNReal.ofReal_toReal hψ.eLpNorm_ne_top)⟩

/-- The analytic Szegő / Cauchy projection of a circle function `ψ : AddCircle (1 : ℝ) → ℂ`,
normalized to `0` outside `Metric.ball (0 : ℂ) 1`. -/
def szegoProj (ψ : AddCircle (1 : ℝ) → ℂ) (z : ℂ) : ℂ := by
  classical exact
    if z ∈ ball (0 : ℂ) 1 then
      (∫ θ : AddCircle (1 : ℝ),
        ψ θ * (1 - z * star (AddCircle.fourier (1 : ℤ) θ))⁻¹ ∂AddCircle.haarAddCircle)
    else 0

/-- Pointwise evaluation formula for `szegoProj ψ` inside `ball 0 1`. -/
theorem szegoProj_apply_of_mem (ψ : AddCircle (1 : ℝ) → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    szegoProj ψ z =
      ∫ θ : AddCircle (1 : ℝ),
        ψ θ * (1 - z * star (AddCircle.fourier (1 : ℤ) θ))⁻¹ ∂AddCircle.haarAddCircle := by
  classical simp [szegoProj, hz]

@[simp, grind =] theorem szegoProj_apply_of_notMem (ψ : AddCircle (1 : ℝ) → ℂ) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) : szegoProj ψ z = 0 := by
  classical simp [szegoProj, hz]

/-- Value of the Szegő projection at the origin equals the Haar integral of `ψ`. -/
theorem szegoProj_zero (ψ : AddCircle (1 : ℝ) → ℂ) :
    szegoProj ψ 0 = ∫ θ : AddCircle (1 : ℝ), ψ θ ∂AddCircle.haarAddCircle := by
  rw [szegoProj_apply_of_mem ψ (mem_ball_self zero_lt_one)]; simp

/-- For `ψ ∈ L^2(𝕋)`, `szegoProj ψ` coincides on `ball 0 1` with the `TauCeti.HardySpace` disk
function of the orthogonal projection `hardySubmodule.orthogonalProjectionOnto (hψ.toLp ψ)`. -/
theorem szegoProj_eq_diskFunction_orthogonalProjection {ψ : AddCircle (1 : ℝ) → ℂ}
    (hψ : MemLp ψ 2 AddCircle.haarAddCircle) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    szegoProj ψ z =
      TauCeti.HardySpace.diskFunction
        (TauCeti.hardySubmodule.orthogonalProjectionOnto (hψ.toLp ψ)) z := by
  rw [szegoProj_apply_of_mem ψ hz, TauCeti.HardySpace.diskFunction_def]
  have hcoeff : ∀ n : ℕ,
      AddCircle.fourierCoeff ((TauCeti.hardySubmodule.orthogonalProjectionOnto (hψ.toLp ψ) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) n =
      ∫ θ : AddCircle (1 : ℝ), ψ θ * (star (AddCircle.fourier
          (1 : ℤ) θ)) ^ n ∂AddCircle.haarAddCircle :=
    fun n ↦ by
      rw [← TauCeti.hardyBasis_repr, TauCeti.hardyBasis_repr_orthogonalProjectionOnto,
        AddCircle.fourierCoeff]
      exact integral_congr_ae (hψ.coeFn_toLp.mono fun θ hθ ↦ by
        dsimp only
        rw [hθ, smul_eq_mul, AddCircle.fourier_apply, AddCircle.fourier_apply, one_zsmul, neg_zsmul,
          natCast_zsmul, AddCircle.toCircle_neg, AddCircle.toCircle_nsmul, Circle.coe_inv_eq_conj,
          Circle.coe_pow, map_pow, mul_comm]; rfl)
  simp_rw [hcoeff]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hgeom : ∀ θ : AddCircle (1 : ℝ),
      HasSum (fun n : ℕ ↦ (z * star (AddCircle.fourier (1 : ℤ) θ)) ^ n)
        (1 - z * star (AddCircle.fourier (1 : ℤ) θ))⁻¹ := fun θ ↦
    hasSum_geometric_of_norm_lt_one (by
      rw [norm_mul, norm_star, AddCircle.fourier_apply, one_zsmul, Circle.norm_coe, mul_one]
      exact hz1)
  have hF_int : ∀ n : ℕ, Integrable
      (fun θ : AddCircle (1 : ℝ) ↦ ψ θ * (star (AddCircle.fourier (1 : ℤ) θ)) ^ n * z ^ n)
      AddCircle.haarAddCircle := fun n ↦
    ((hψ.integrable one_le_two).norm.mul_const (‖z‖ ^ n)).mono'
      ((hψ.aestronglyMeasurable.mul
        ((continuous_star.comp
          (AddCircle.fourier (1 : ℤ)).continuous).pow n).aestronglyMeasurable).mul
        aestronglyMeasurable_const)
      (Eventually.of_forall fun θ ↦ by
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_star, AddCircle.fourier_apply, one_zsmul,
          Circle.norm_coe, one_pow, mul_one])
  have hsum_int : Summable (fun n : ℕ ↦
      ∫ θ : AddCircle (1 : ℝ), ‖ψ θ * (star (AddCircle.fourier (1 : ℤ) θ)) ^ n * z ^ n‖
        ∂AddCircle.haarAddCircle) := by
    have hnorm : ∀ n : ℕ, ∫ θ : AddCircle (1 : ℝ),
        ‖ψ θ * (star (AddCircle.fourier (1 : ℤ) θ)) ^ n * z ^ n‖ ∂AddCircle.haarAddCircle =
        (∫ θ, ‖ψ θ‖ ∂AddCircle.haarAddCircle) * ‖z‖ ^ n := fun n ↦ by
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_star, AddCircle.fourier_apply, one_zsmul,
          Circle.norm_coe, one_pow, mul_one])
    simp_rw [hnorm]; exact (summable_geometric_of_lt_one (norm_nonneg z) hz1).mul_left _
  calc ∫ θ : AddCircle (1 : ℝ),
          ψ θ * (1 - z * star (AddCircle.fourier (1 : ℤ) θ))⁻¹ ∂AddCircle.haarAddCircle
      = ∫ θ : AddCircle (1 : ℝ),
          ∑' n : ℕ, ψ θ * (star (AddCircle.fourier (1 : ℤ) θ)) ^ n * z ^ n
            ∂AddCircle.haarAddCircle :=
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only; rw [← ((hgeom θ).mul_left (ψ θ)).tsum_eq]
          exact tsum_congr fun n ↦ by rw [mul_pow]; ring)
    _ = ∑' n : ℕ, (∫ θ : AddCircle (1 : ℝ),
          ψ θ * (star (AddCircle.fourier (1 : ℤ) θ)) ^ n ∂AddCircle.haarAddCircle) * z ^ n := by
        rw [← (hasSum_integral_of_summable_integral_norm hF_int hsum_int).tsum_eq]
        exact tsum_congr fun n ↦ integral_mul_const _ _

/-- The Szegő projection is a contraction from `L^2(𝕋)` into `hardyTwoNorm`. -/
theorem hardyTwoNorm_szegoProj_le_eLpNorm_two {ψ : AddCircle (1 : ℝ) → ℂ}
    (hψ : MemLp ψ 2 AddCircle.haarAddCircle) :
    hardyTwoNorm (szegoProj ψ) ≤ (eLpNorm ψ 2 AddCircle.haarAddCircle).toReal := by
  let x : TauCeti.HardySpace := TauCeti.hardySubmodule.orthogonalProjectionOnto (hψ.toLp ψ)
  rw [hardyTwoNorm_congr_ball (fun z hz ↦ szegoProj_eq_diskFunction_orthogonalProjection hψ hz),
    hardyTwoNorm_diskFunction_eq_norm x]
  exact (TauCeti.hardySubmodule.norm_orthogonalProjectionOnto_apply_le (hψ.toLp ψ)).trans_eq
    (Lp.norm_toLp _ _)

private lemma cauchyKernel_mobius_identity {a z ζ : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (hζ : ‖ζ‖ = 1) :
    (1 - mobiusInvolution a z * star ζ)⁻¹ - (1 - a * star ζ)⁻¹ =
      (poissonKernel 0 a ζ : ℂ) * ((1 - z * star (mobiusInvolution a ζ))⁻¹ - 1) := by
  have hζ_mul : ζ * star ζ = 1 := by rw [Complex.star_def, Complex.mul_conj', hζ]; simp
  have h1aζ : 1 - a * star ζ ≠ 0 := fun h0 ↦ by
    have h1 : ‖a * star ζ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, norm_star, hζ, mul_one] at h1; linarith
  have h1az : 1 - star a * z ≠ 0 := one_sub_star_mul_ne_zero ha hz.le
  have h1aζ' : 1 - star a * ζ ≠ 0 := one_sub_star_mul_ne_zero ha hζ.le
  have h1φz : 1 - mobiusInvolution a z * star ζ ≠ 0 := fun h0 ↦ by
    have h1 : ‖mobiusInvolution a z * star ζ‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, norm_star, hζ, mul_one] at h1; linarith [norm_mobiusInvolution_lt_one ha hz]
  have h1zφ : 1 - z * star (mobiusInvolution a ζ) ≠ 0 := fun h0 ↦ by
    have h1 : ‖z * star (mobiusInvolution a ζ)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, norm_star, norm_mobiusInvolution_eq_one ha hζ, mul_one] at h1; linarith
  have hP_eq : (poissonKernel 0 a ζ : ℂ) =
      (1 - a * star a) / ((1 - a * star ζ) * (1 - star a * ζ)) := by
    rw [poissonKernel_def, sub_zero, sub_zero, hζ, one_pow, Complex.ofReal_div,
      show ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) = 1 - a * star a by
        rw [Complex.star_def, Complex.mul_conj']; push_cast; ring,
      show ((‖ζ - a‖ ^ 2 : ℝ) : ℂ) = (1 - a * star ζ) * (1 - star a * ζ) by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, ← Complex.star_def]
        linear_combination (1 - a * star a) * hζ_mul]
  have hstar_φ : star (mobiusInvolution a ζ) = (star a - star ζ) / (1 - a * star ζ) := by
    simp [mobiusInvolution_def]
  have hden_prod : (1 - mobiusInvolution a z * star ζ) * (1 - star a * z) =
      (1 - a * star ζ) * (1 - z * star (mobiusInvolution a ζ)) := by
    rw [mobiusInvolution_def, hstar_φ, sub_mul, one_mul, div_mul_eq_mul_div,
      div_mul_cancel₀ _ h1az]
    field_simp [h1aζ]; ring
  have h1zφ_eq : (1 - z * star (mobiusInvolution a ζ))⁻¹ - 1 =
      z * (star a - star ζ) / ((1 - a * star ζ) * (1 - z * star (mobiusInvolution a ζ))) := by
    rw [show (1 - z * star (mobiusInvolution a ζ))⁻¹ - 1 =
        (z * star (mobiusInvolution a ζ)) / (1 - z * star (mobiusInvolution a ζ)) by
      field_simp [h1zφ]; ring, hstar_φ]
    field_simp [h1aζ, h1zφ]
  have hlhs : (1 - mobiusInvolution a z * star ζ)⁻¹ - (1 - a * star ζ)⁻¹ =
      (-z * (1 - a * star a) * star ζ) /
        ((1 - a * star ζ) ^ 2 * (1 - z * star (mobiusInvolution a ζ))) := by
    rw [inv_sub_inv h1φz h1aζ,
      show 1 - a * star ζ - (1 - mobiusInvolution a z * star ζ) =
        (mobiusInvolution a z - a) * star ζ by ring,
      show mobiusInvolution a z - a = -z * (1 - a * star a) / (1 - star a * z) by
        rw [mobiusInvolution_def, div_sub' h1az]; congr 1; ring,
      div_mul_eq_mul_div, div_div,
      show (1 - star a * z) * ((1 - mobiusInvolution a z * star ζ) * (1 - a * star ζ)) =
        (1 - a * star ζ) ^ 2 * (1 - z * star (mobiusInvolution a ζ)) by
        linear_combination (1 - a * star ζ) * hden_prod]
  rw [hlhs, hP_eq, h1zφ_eq, div_mul_div_comm,
    show ((1 - a * star ζ) * (1 - star a * ζ)) *
      ((1 - a * star ζ) * (1 - z * star (mobiusInvolution a ζ))) =
      ((1 - a * star ζ) ^ 2 * (1 - z * star (mobiusInvolution a ζ))) * (1 - star a * ζ) by ring,
    ← show (-z * (1 - a * star a) * star ζ) * (1 - star a * ζ) =
      (1 - a * star a) * (z * (star a - star ζ)) by
      linear_combination z * (1 - a * star a) * star a * hζ_mul,
    mul_div_mul_right _ _ h1aζ']

/-- Exact Möbius–Szegő commutation identity for `ψ ∈ L^∞(𝕋)` and `a, z ∈ ball 0 1`. -/
theorem szegoProj_mobius_sub_eq {ψ : AddCircle (1 : ℝ) → ℂ}
    (hψ : MemLp ψ ∞ AddCircle.haarAddCircle) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    szegoProj ψ (mobiusInvolution a z) - szegoProj ψ a =
      szegoProj (ψ ∘ mobiusCircle a) z - szegoProj (ψ ∘ mobiusCircle a) 0 := by
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hφz : mobiusInvolution a z ∈ ball (0 : ℂ) 1 := mapsTo_mobiusInvolution_ball ha hz
  have hψc : MemLp (ψ ∘ mobiusCircle a) ∞ AddCircle.haarAddCircle :=
    (eLpNorm_infty_comp_mobiusCircle_le hψ ha).1
  have hker_cont : ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      Continuous (fun θ : AddCircle (1 : ℝ) ↦ (1 - w * star (AddCircle.fourier (1 : ℤ) θ))⁻¹) :=
          fun {w} hw ↦
    (continuous_const.sub (continuous_const.mul
      (continuous_star.comp (AddCircle.fourier (1 : ℤ)).continuous))).inv₀ fun θ h0 ↦ by
        change 1 - w * star (AddCircle.fourier (1 : ℤ) θ) = 0 at h0
        have h1 : ‖w * star (AddCircle.fourier (1 : ℤ) θ)‖ = 1 := by
            rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, norm_star, AddCircle.fourier_apply, one_zsmul, Circle.norm_coe, mul_one] at h1
        linarith [mem_ball_zero_iff.mp hw]
  have hint_ker : ∀ {g : AddCircle (1 : ℝ) → ℂ}, Integrable g AddCircle.haarAddCircle →
      ∀ {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      Integrable (fun θ : AddCircle (1 : ℝ) ↦ g θ * (1 - w * star (AddCircle.fourier (1 : ℤ) θ))⁻¹)
        AddCircle.haarAddCircle := fun {g} hg {w} hw ↦ by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (hker_cont hw).continuousOn
    exact (hg.norm.mul_const B).mono'
      (hg.aestronglyMeasurable.mul (hker_cont hw).aestronglyMeasurable)
      (Eventually.of_forall fun θ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB θ (mem_univ _)) (norm_nonneg _))
  rw [szegoProj_apply_of_mem ψ hφz, szegoProj_apply_of_mem ψ ha,
    szegoProj_apply_of_mem (ψ ∘ mobiusCircle a) hz, szegoProj_zero,
    ← integral_sub (hint_ker (hψ.integrable le_top) hφz) (hint_ker (hψ.integrable le_top) ha),
    ← integral_sub (hint_ker (hψc.integrable le_top) hz) (hψc.integrable le_top)]
  let w : AddCircle (1 : ℝ) → ℝ := fun θ ↦ poissonKernel 0 a (AddCircle.toCircle θ : ℂ)
  have hw_nn : ∀ θ, 0 ≤ w θ := fun θ ↦
    TauCeti.poissonKernel_nonneg (by simpa [Circle.norm_coe] using ha1.le)
  have hw_cont : Continuous w :=
    (TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp
      (by simpa [abs_one] using sphere_disjoint_ball) ha)).comp_continuous
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle) fun θ ↦ by
        rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe _
  let F : AddCircle (1 : ℝ) → ℂ := fun θ ↦
    ψ (mobiusCircle a θ) * ((1 - z * star (AddCircle.fourier (1 : ℤ) θ))⁻¹ - 1)
  have hF_meas : AEStronglyMeasurable F AddCircle.haarAddCircle :=
    hψc.aestronglyMeasurable.mul ((hker_cont hz).sub continuous_const).aestronglyMeasurable
  have hmap := map_mobiusCircle_withDensity_poissonKernel ha
  have hchange : ∫ θ : AddCircle (1 : ℝ), F θ ∂AddCircle.haarAddCircle =
      ∫ θ : AddCircle (1 : ℝ), w θ • F (mobiusCircle a θ) ∂AddCircle.haarAddCircle := by
    have h1 := integral_map (measurable_mobiusCircle ha1).aemeasurable
      (f := F) (μ := AddCircle.haarAddCircle.withDensity fun θ ↦ ENNReal.ofReal (w θ))
      (by rwa [hmap])
    rw [hmap] at h1
    rw [h1, integral_withDensity_eq_integral_toReal_smul hw_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hw_nn θ)])
  calc ∫ θ : AddCircle (1 : ℝ),
        (ψ θ * (1 - mobiusInvolution a z * star (AddCircle.fourier (1 : ℤ) θ))⁻¹ -
          ψ θ * (1 - a * star (AddCircle.fourier (1 : ℤ) θ))⁻¹) ∂AddCircle.haarAddCircle
      = ∫ θ : AddCircle (1 : ℝ), w θ • F (mobiusCircle a θ) ∂AddCircle.haarAddCircle :=
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          have hζ : ‖AddCircle.fourier (1 : ℤ) θ‖ = 1 := by
              rw [AddCircle.fourier_apply, one_zsmul, Circle.norm_coe]
          dsimp only [F, w]
          rw [mobiusCircle_involutive ha1, fourier_one_mobiusCircle ha1, Complex.real_smul,
            ← mul_sub, cauchyKernel_mobius_identity ha1 hz1 hζ]
          simp only [AddCircle.fourier_apply, one_zsmul]; ring)
    _ = ∫ θ : AddCircle (1 : ℝ), F θ ∂AddCircle.haarAddCircle := hchange.symm
    _ = ∫ θ : AddCircle (1 : ℝ),
          ((ψ ∘ mobiusCircle a) θ * (1 - z * star (AddCircle.fourier (1 : ℤ) θ))⁻¹ -
            (ψ ∘ mobiusCircle a) θ) ∂AddCircle.haarAddCircle :=
        integral_congr_ae (Eventually.of_forall fun θ ↦ by simp [F, mul_sub])

private lemma radialL2MeanSq_szegoProj_mobius_sub_le {ψ : AddCircle (1 : ℝ) → ℂ}
    (hψ : MemLp ψ ∞ AddCircle.haarAddCircle) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialL2MeanSq (fun z ↦ szegoProj ψ (mobiusInvolution a z) - szegoProj ψ a) r ≤
      (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal ^ 2 := by
  obtain ⟨hψc_inf, hψc_le⟩ := eLpNorm_infty_comp_mobiusCircle_le hψ ha
  have hψc2 : MemLp (ψ ∘ mobiusCircle a) 2 AddCircle.haarAddCircle := hψc_inf.mono_exponent le_top
  let xc : TauCeti.HardySpace := TauCeti.hardySubmodule.orthogonalProjectionOnto (hψc2.toLp _)
  have hdiff_c : DifferentiableOn ℂ (szegoProj (ψ ∘ mobiusCircle a)) (ball (0 : ℂ) 1) :=
    xc.differentiableOn_diskFunction.congr
      fun z hz ↦ szegoProj_eq_diskFunction_orthogonalProjection hψc2 hz
  have hbdd_c : BddAbove (range fun ρ : Set.Ico (0 : ℝ) 1 ↦
      radialL2MeanSq (szegoProj (ψ ∘ mobiusCircle a)) ρ.val) := by
    obtain ⟨M, hM⟩ := bddAbove_radialL2MeanSq_diskFunction xc
    refine ⟨M, ?_⟩; rintro _ ⟨⟨ρ, hρ⟩, rfl⟩
    change radialL2MeanSq (szegoProj (ψ ∘ mobiusCircle a)) ρ ≤ M
    rw [show radialL2MeanSq (szegoProj (ψ ∘ mobiusCircle a)) ρ =
        radialL2MeanSq xc.diskFunction ρ from integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only
          rw [szegoProj_eq_diskFunction_orthogonalProjection hψc2 (mul_fourier_mem_ball hρ θ)])]
    exact hM ⟨⟨ρ, hρ⟩, rfl⟩
  have hbdd_sub : BddAbove (range fun ρ : Set.Ico (0 : ℝ) 1 ↦
      radialL2MeanSq (fun z ↦ szegoProj (ψ ∘ mobiusCircle a) z -
        szegoProj (ψ ∘ mobiusCircle a) 0) ρ.val) := by
    obtain ⟨M, hM⟩ := hbdd_c
    refine ⟨2 * M + 2 * ‖szegoProj (ψ ∘ mobiusCircle a) 0‖ ^ 2, ?_⟩
    rintro _ ⟨⟨ρ, hρ⟩, rfl⟩
    have htri := radialL2MeanSq_add_le_two_mul
      (h₁ := szegoProj (ψ ∘ mobiusCircle a)) (h₂ := fun _ ↦ -szegoProj (ψ ∘ mobiusCircle a) 0)
      hdiff_c.continuousOn continuousOn_const hρ
    have hconst : radialL2MeanSq (fun _ ↦ -szegoProj (ψ ∘ mobiusCircle a) 0) ρ =
        ‖szegoProj (ψ ∘ mobiusCircle a) 0‖ ^ 2 := by simp [radialL2MeanSq_def]
    change radialL2MeanSq (fun z ↦ szegoProj (ψ ∘ mobiusCircle a) z -
      szegoProj (ψ ∘ mobiusCircle a) 0) ρ ≤ _
    rw [show (fun z ↦ szegoProj (ψ ∘ mobiusCircle a) z - szegoProj (ψ ∘ mobiusCircle a) 0) =
        fun z ↦ szegoProj (ψ ∘ mobiusCircle a) z + -szegoProj (ψ ∘ mobiusCircle a) 0 by
      ext; exact sub_eq_add_neg _ _]
    linarith [hM ⟨⟨ρ, hρ⟩, rfl⟩]
  have hnorm_le : hardyTwoNorm (fun z ↦ szegoProj (ψ ∘ mobiusCircle a) z -
      szegoProj (ψ ∘ mobiusCircle a) 0) ≤ (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal :=
    (hardyTwoNorm_sub_zero_le hdiff_c hbdd_c).trans
      ((hardyTwoNorm_szegoProj_le_eLpNorm_two hψc2).trans
        ((ENNReal.toReal_mono hψc_inf.eLpNorm_ne_top
          (eLpNorm_le_eLpNorm_of_exponent_le le_top)).trans
          (ENNReal.toReal_mono hψ.eLpNorm_ne_top hψc_le)))
  rw [show radialL2MeanSq (fun z ↦ szegoProj ψ (mobiusInvolution a z) - szegoProj ψ a) r =
      radialL2MeanSq (fun z ↦ szegoProj (ψ ∘ mobiusCircle a) z -
        szegoProj (ψ ∘ mobiusCircle a) 0) r from
    integral_congr_ae (Eventually.of_forall fun θ ↦ by
      dsimp only; rw [szegoProj_mobius_sub_eq hψ ha (mul_fourier_mem_ball hr θ)])]
  have hrad_le_sq : radialL2MeanSq (fun z ↦ szegoProj (ψ ∘ mobiusCircle a) z -
      szegoProj (ψ ∘ mobiusCircle a) 0) r ≤
      hardyTwoNorm (fun z ↦ szegoProj (ψ ∘ mobiusCircle a) z -
        szegoProj (ψ ∘ mobiusCircle a) 0) ^ 2 := by
    rw [hardyTwoNorm_sq]; exact le_ciSup hbdd_sub ⟨r, hr⟩
  exact hrad_le_sq.trans (pow_le_pow_left₀ (hardyTwoNorm_nonneg _) hnorm_le 2)

/-- The analytic Szegő projection `szegoProj ψ` as a `Complex.DiskBMOASpace` element for any
`ψ ∈ L^∞(𝕋)`. -/
def szegoProjBMOA (ψ : AddCircle (1 : ℝ) → ℂ) (hψ : MemLp ψ ∞ AddCircle.haarAddCircle) :
    DiskBMOASpace :=
  DiskBMOASpace.mkOfDifferentiableOn (szegoProj ψ) (by
    have hψ2 : MemLp ψ 2 AddCircle.haarAddCircle := hψ.mono_exponent le_top
    let x : TauCeti.HardySpace := TauCeti.hardySubmodule.orthogonalProjectionOnto (hψ2.toLp ψ)
    exact ⟨x.differentiableOn_diskFunction.congr
      (fun z hz ↦ szegoProj_eq_diskFunction_orthogonalProjection hψ2 hz),
      (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal, ENNReal.toReal_nonneg,
      fun _ ha _ hr ↦ radialL2MeanSq_szegoProj_mobius_sub_le hψ ha hr⟩)

@[simp, grind =] theorem szegoProjBMOA_apply_of_mem (ψ : AddCircle (1 : ℝ) → ℂ)
    (hψ : MemLp ψ ∞ AddCircle.haarAddCircle) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    szegoProjBMOA ψ hψ z = szegoProj ψ z :=
  DiskBMOASpace.mkOfDifferentiableOn_apply_of_mem _ hz

/-- Sharp Szegő projection bound `‖szegoProjBMOA ψ hψ‖ ≤ 2 * (eLpNorm ψ ∞ ...).toReal`. -/
theorem norm_szegoProjBMOA_le (ψ : AddCircle (1 : ℝ) → ℂ)
    (hψ : MemLp ψ ∞ AddCircle.haarAddCircle) :
    ‖szegoProjBMOA ψ hψ‖ ≤ 2 * (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal := by
  have h0 : ‖szegoProjBMOA ψ hψ 0‖ ≤ (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal := by
    rw [szegoProjBMOA_apply_of_mem ψ hψ (mem_ball_self zero_lt_one), szegoProj_zero]
    have hae : ∀ᵐ θ ∂AddCircle.haarAddCircle,
        ‖ψ θ‖ ≤ (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup ψ AddCircle.haarAddCircle] with θ hθ
      rw [← eLpNorm_exponent_top hψ.aestronglyMeasurable] at hθ
      have h1 := ENNReal.toReal_mono hψ.eLpNorm_ne_top hθ
      rwa [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h1
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae (hψ.integrable le_top).norm (integrable_const _) hae).trans_eq (by simp))
  have hs : (szegoProjBMOA ψ hψ).bmoaSeminorm ≤ (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal := by
    refine DiskBMOASpace.bmoaSeminorm_le_of_radial_le ENNReal.toReal_nonneg fun a ha r hr ↦ ?_
    rw [show radialL2MeanSq (fun z ↦ szegoProjBMOA ψ hψ (mobiusInvolution a z) -
          szegoProjBMOA ψ hψ a) r =
        radialL2MeanSq (fun z ↦ szegoProj ψ (mobiusInvolution a z) - szegoProj ψ a) r from
      integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only
        rw [szegoProjBMOA_apply_of_mem ψ hψ (mapsTo_mobiusInvolution_ball ha
          (mul_fourier_mem_ball hr θ)), szegoProjBMOA_apply_of_mem ψ hψ ha])]
    exact radialL2MeanSq_szegoProj_mobius_sub_le hψ ha hr
  rw [DiskBMOASpace.norm_eq_norm_zero_add_bmoaSeminorm]; linarith

/-- **Isometric representation of `(Lp ℂ 1 AddCircle.haarAddCircle) →L[ℂ] ℂ`** by an element
`ψ ∈ L^∞(𝕋)` with `‖ψ‖_∞ ≤ ‖Λ‖` and `Λ f = ∫ θ, ψ θ * f θ ∂AddCircle.haarAddCircle`. -/
theorem exists_memLp_infty_of_Lp_one_dual
    (Λ : Lp ℂ 1 (AddCircle.haarAddCircle (T := 1)) →L[ℂ] ℂ) :
    ∃ ψ : AddCircle (1 : ℝ) → ℂ,
      MemLp ψ ∞ AddCircle.haarAddCircle ∧
      (eLpNorm ψ ∞ AddCircle.haarAddCircle).toReal ≤ ‖Λ‖ ∧
      ∀ f : Lp ℂ 1 (AddCircle.haarAddCircle (T := 1)),
        Λ f = ∫ θ : AddCircle (1 : ℝ), ψ θ * f θ ∂AddCircle.haarAddCircle := by
  let g := (MeasureTheory.Lp.dualEquiv ℂ (AddCircle.haarAddCircle (T := 1)) ∞ 1
    ENNReal.one_ne_top).symm Λ
  refine ⟨g, Lp.memLp g, ?_, fun f ↦
    (MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := ∞) (q := 1) ENNReal.one_ne_top Λ f).symm⟩
  rw [← Lp.norm_def, LinearIsometryEquiv.norm_map]

end SzegoAndDual

/-! ### 3. Littlewood–Paley Identity and BMOA Carleson Sector Bounds -/

section LittlewoodPaleyCarleson

/-- **Logarithmic Littlewood–Paley pairing identity** on the unit disk: for `f, g` holomorphic on
`ball 0 R` (`1 < R`), the boundary Haar pairing equals `star (f 0) * g 0` plus `(2 / π)` times
`∫ z in ball 0 1, star (deriv f z) * deriv g z * log (1 / ‖z‖)`. -/
theorem littlewood_paley_pairing_eq {f g : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R)) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    (∫ θ : AddCircle (1 : ℝ),
        star (f (AddCircle.fourier (1 : ℤ) θ)) * g (AddCircle.fourier
            (1 : ℤ) θ) ∂AddCircle.haarAddCircle) =
      star (f 0) * g 0 +
        ((2 / π : ℝ) : ℂ) *
          ∫ z in ball (0 : ℂ) 1, star (deriv f z) * deriv g z * (Real.log (1 / ‖z‖) : ℂ) := by
  let u : ℂ → ℂ := fun z ↦ star (f z) * g z
  have hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) := hf.analyticOnNhd isOpen_ball
  have hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := hg.analyticOnNhd isOpen_ball
  have hu_cd : ContDiffOn ℝ 2 u (ball (0 : ℂ) R) := fun z hz ↦
    ((Complex.conjCLE.contDiff.contDiffAt.comp z
      ((hfa z hz).contDiffAt.restrict_scalars ℝ)).mul
      ((hga z hz).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  have hlap : ∀ z ∈ ball (0 : ℂ) R, Δ u z = 4 * star (deriv f z) * deriv g z := fun z hz ↦ by
    rw [← four_mul_wirtingerDeriv_conjWirtingerDeriv_eq_laplacian
      (hu_cd.contDiffAt (isOpen_ball.mem_nhds hz))]
    have hbar_ev : (fun w ↦ TauCeti.conjWirtingerDeriv u w 1) =ᶠ[𝓝 z]
        fun w ↦ conj (deriv f w) * g w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      have hfw : DifferentiableAt ℂ f w := hf.differentiableAt (isOpen_ball.mem_nhds hw)
      have hgw : DifferentiableAt ℂ g w := hg.differentiableAt (isOpen_ball.mem_nhds hw)
      have hcfR : DifferentiableAt ℝ (fun y ↦ conj (f y)) w :=
        Complex.conjCLE.differentiableAt.comp w (hfw.restrictScalars ℝ)
      rw [show u = fun y ↦ conj (f y) * g y from rfl,
        TauCeti.conjWirtingerDeriv_fun_mul hcfR (hgw.restrictScalars ℝ)]
      simp [hgw.conjWirtingerDeriv_eq_zero, conjWirtingerDeriv_conj_holomorphic hfw, mul_comm]
    rw [hbar_ev.wirtingerDeriv_eq]
    have hgz : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
    have hdfz : DifferentiableAt ℂ (deriv f) z := (hfa z hz).deriv.differentiableAt
    have hmul := TauCeti.wirtingerDeriv_smul_apply (c := fun w ↦ conj (deriv f w)) (g := g)
      (Complex.conjCLE.differentiableAt.comp z (hdfz.restrictScalars ℝ))
      (hgz.restrictScalars ℝ) 1
    simp only [smul_eq_mul] at hmul
    rw [hmul, wirtingerDeriv_conj_holomorphic hdfz, hgz.wirtingerDeriv_eq_fderiv,
      show fderiv ℂ g z 1 = deriv g z from rfl, zero_mul, add_zero, Complex.star_def, mul_assoc]
  have hgreen := integral_laplacian_mul_log_inv_eq hR hu_cd
  have hlhs : (∫ z in ball (0 : ℂ) 1, Real.log (1 / ‖z‖) • Δ u z) =
      (4 : ℂ) * ∫ z in ball (0 : ℂ) 1, star (deriv f z) * deriv g z * (Real.log (1 / ‖z‖) : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    rw [hlap z (ball_subset_ball hR.le hz), Complex.real_smul]; ring
  have havg : Real.circleAverage u 0 1 =
      ∫ θ : AddCircle (1 : ℝ),
        star (f (AddCircle.fourier (1 : ℤ) θ)) * g (AddCircle.fourier
            (1 : ℤ) θ) ∂AddCircle.haarAddCircle := by
    rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)]
    exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp [u, AddCircle.fourier_apply])
  rw [hlhs, havg, Complex.real_smul] at hgreen
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
  refine eq_add_of_sub_eq' ?_
  have h1 := congrArg (fun x : ℂ ↦ ((2 * π : ℝ) : ℂ)⁻¹ * x) hgreen.symm
  rw [show ((2 * π : ℝ) : ℂ)⁻¹ * (((2 * π : ℝ) : ℂ) * _) = _ from inv_mul_cancel_left₀ hpi _,
    ← mul_assoc] at h1
  rw [h1]; congr 1; push_cast; field_simp [Real.pi_ne_zero]; ring

/-- The BMOA Carleson measure `‖f' z‖^2 * (1 - ‖z‖^2) dA(z)` on `ball (0 : ℂ) 1`. -/
def bmoaCarlesonMeasure (f : ℂ → ℂ) : Measure ℂ :=
  (volume.restrict (ball (0 : ℂ) 1)).withDensity
    (fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2)))

/-- Definitional unfolding lemma for `bmoaCarlesonMeasure`. -/
theorem bmoaCarlesonMeasure_def (f : ℂ → ℂ) :
    bmoaCarlesonMeasure f = (volume.restrict (ball (0 : ℂ) 1)).withDensity
      (fun z ↦ ENNReal.ofReal (‖deriv f z‖ ^ 2 * (1 - ‖z‖ ^ 2))) := by rfl

/-- A Carleson sector in `ball (0 : ℂ) 1` centered at boundary angle `θ₀` with scale `h`. -/
def bmoaCarlesonSector (θ₀ h : ℝ) : Set ℂ :=
  {w ∈ ball (0 : ℂ) 1 | 1 - ‖w‖ ≤ h ∧ |Complex.arg w - θ₀| ≤ h}

@[simp, grind =] theorem mem_bmoaCarlesonSector_iff {θ₀ h : ℝ} {w : ℂ} :
    w ∈ bmoaCarlesonSector θ₀ h ↔
      w ∈ ball (0 : ℂ) 1 ∧ 1 - ‖w‖ ≤ h ∧ |Complex.arg w - θ₀| ≤ h := by rfl

private lemma measurableSet_bmoaCarlesonSector (θ₀ h : ℝ) :
    MeasurableSet (bmoaCarlesonSector θ₀ h) :=
  measurableSet_ball.inter
    ((measurableSet_le (measurable_const.sub continuous_norm.measurable) measurable_const).inter
      (measurableSet_le
        (continuous_abs.measurable.comp (Complex.measurable_arg.sub measurable_const))
        measurable_const))

private lemma bmoaCarleson_poissonEnergy_holo {g : ℂ → ℂ} {R C : ℝ} (hR : 1 < R)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R))
    (hmean : ∀ a ∈ ball (0 : ℂ) 1,
      (∫ θ : AddCircle (1 : ℝ),
        ‖g (mobiusInvolution a (AddCircle.fourier (1 : ℤ) θ)) -
            g a‖ ^ 2 ∂AddCircle.haarAddCircle) ≤ C ^ 2)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∫⁻ w in ball (0 : ℂ) 1,
        ENNReal.ofReal (‖deriv g w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
          ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2))) ≤
      ENNReal.ofReal (π * C ^ 2) := by
  have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let τ : ℂ → ℂ := mobiusInvolution z₀
  let U₁ : Set ℂ := {u : ℂ | ‖z₀‖ * ‖u‖ < 1}
  have hU₁ : IsOpen U₁ := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have hden_U₁ : ∀ u ∈ U₁, 1 - star z₀ * u ≠ 0 := fun u hu h0 ↦ by
    have h1 : ‖star z₀ * u‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
    rw [norm_mul, norm_star] at h1; linarith [show ‖z₀‖ * ‖u‖ < 1 from hu]
  have hτ_diff : DifferentiableOn ℂ τ U₁ := fun u hu ↦
    (hasDerivAt_mobiusInvolution (hden_U₁ u hu)).differentiableAt.differentiableWithinAt
  have hcl_U₁ : closedBall (0 : ℂ) 1 ⊆ U₁ := fun u hu ↦ by
    change ‖z₀‖ * ‖u‖ < 1; nlinarith [mem_closedBall_zero_iff.mp hu, norm_nonneg z₀, norm_nonneg u]
  have hτ_cl : MapsTo τ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := fun u hu ↦ by
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hu) with heq | hlt
    · rw [mem_closedBall_zero_iff]; exact (norm_mobiusInvolution_eq_one hz₀1 heq).le
    · exact ball_subset_closedBall (mapsTo_mobiusInvolution_ball hz₀ (mem_ball_zero_iff.mpr hlt))
  obtain ⟨δ, hδ, hδ_sub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hτ_diff.continuousOn.isOpen_inter_preimage hU₁ isOpen_ball)
    fun u hu ↦ ⟨hcl_U₁ hu, closedBall_subset_ball hR (hτ_cl hu)⟩
  rw [thickening_closedBall hδ zero_le_one] at hδ_sub
  let R' : ℝ := δ + 1
  have hR' : 1 < R' := by linarith
  let h : ℂ → ℂ := fun u ↦ g (τ u) - g z₀
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) R') :=
    (hg.comp (hτ_diff.mono fun u hu ↦ (hδ_sub hu).1) fun u hu ↦ (hδ_sub hu).2).sub
      (differentiableOn_const _)
  have hcl' : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R' := closedBall_subset_ball hR'
  have hdh_cl : ContinuousOn (fun u ↦ ‖deriv h u‖ ^ 2) (closedBall (0 : ℂ) 1) :=
    (((hh_diff.analyticOnNhd isOpen_ball).deriv.continuousOn.mono hcl').norm).pow 2
  have hint_lhs : IntegrableOn (fun u ↦ ‖deriv h u‖ ^ 2 * (1 - ‖u‖ ^ 2)) (ball (0 : ℂ) 1) :=
    ((hdh_cl.mul (continuousOn_const.sub (continuous_norm.continuousOn.pow 2))).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) 1)).mono_set ball_subset_closedBall
  have hint_rhs : IntegrableOn (fun u ↦ ‖deriv h u‖ ^ 2 * (2 * Real.log (1 / ‖u‖)))
      (ball (0 : ℂ) 1) := by
    refine (integrableOn_log_inv_norm_smul_of_continuousOn
      (g := fun u ↦ 2 * ‖deriv h u‖ ^ 2)
      ((continuousOn_const (c := (2 : ℝ))).mul hdh_cl)).congr_fun (fun _ _ ↦ ?_) measurableSet_ball
    simp only [smul_eq_mul]; ring
  have hlp := congrArg Complex.re (littlewood_paley_pairing_eq hR' hh_diff hh_diff)
  have hlhs_re : (∫ θ : AddCircle (1 : ℝ),
      star (h (AddCircle.fourier (1 : ℤ) θ)) * h (AddCircle.fourier
          (1 : ℤ) θ) ∂AddCircle.haarAddCircle).re =
      ∫ θ : AddCircle (1 : ℝ), ‖h (AddCircle.fourier (1 : ℤ) θ)‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have h1 : ∫ θ : AddCircle (1 : ℝ),
        star (h (AddCircle.fourier (1 : ℤ) θ)) * h (AddCircle.fourier
            (1 : ℤ) θ) ∂AddCircle.haarAddCircle =
        ∫ θ : AddCircle (1 : ℝ), ((‖h (AddCircle.fourier (1 : ℤ) θ)‖ ^ 2 : ℝ) : ℂ)
          ∂AddCircle.haarAddCircle :=
      integral_congr_ae (Eventually.of_forall fun θ ↦ by
        dsimp only
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq])
    rw [h1, integral_complex_ofReal, Complex.ofReal_re]
  have hrhs_re : (star (h 0) * h 0 + ((2 / π : ℝ) : ℂ) *
      ∫ u in ball (0 : ℂ) 1, star (deriv h u) * deriv h u * (Real.log (1 / ‖u‖) : ℂ)).re =
      (1 / π) * ∫ u in ball (0 : ℂ) 1, ‖deriv h u‖ ^ 2 * (2 * Real.log (1 / ‖u‖)) := by
    have hh0 : h 0 = 0 := by simp [h, τ]
    have heq_int : (∫ u in ball (0 : ℂ) 1,
        star (deriv h u) * deriv h u * (Real.log (1 / ‖u‖) : ℂ)) =
        (((1 / 2 : ℝ) * ∫ u in ball (0 : ℂ) 1, ‖deriv h u‖ ^ 2 * (2 * Real.log (1 / ‖u‖)) : ℝ) :
          ℂ) := by
      rw [← integral_const_mul, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_ball fun u _ ↦ ?_
      rw [Complex.star_def, mul_comm (conj _), Complex.mul_conj']; push_cast; ring
    rw [hh0, mul_zero, zero_add, heq_int, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rw [hlhs_re, hrhs_re] at hlp
  have hh_int : (∫ u in ball (0 : ℂ) 1, ‖deriv h u‖ ^ 2 * (1 - ‖u‖ ^ 2)) ≤ π * C ^ 2 := by
    have hmono : (∫ u in ball (0 : ℂ) 1, ‖deriv h u‖ ^ 2 * (1 - ‖u‖ ^ 2)) ≤
        ∫ u in ball (0 : ℂ) 1, ‖deriv h u‖ ^ 2 * (2 * Real.log (1 / ‖u‖)) := by
      refine setIntegral_mono_ae_restrict hint_lhs hint_rhs ?_
      filter_upwards [ae_restrict_of_ae (by simp [ae_iff, measure_singleton] : ∀ᵐ u : ℂ, u ≠ 0),
        ae_restrict_mem measurableSet_ball] with u hu0 _
      have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hlog : Real.log (‖u‖ ^ 2) ≤ ‖u‖ ^ 2 - 1 := Real.log_le_sub_one_of_pos (sq_pos_of_pos hr)
      have hlog2 : Real.log (‖u‖ ^ 2) = -(2 * Real.log (1 / ‖u‖)) := by
        rw [Real.log_pow, one_div, Real.log_inv]; push_cast; ring
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h2log : (∫ u in ball (0 : ℂ) 1, ‖deriv h u‖ ^ 2 * (2 * Real.log (1 / ‖u‖))) =
        π * ∫ θ : AddCircle (1 : ℝ), ‖h (AddCircle.fourier
            (1 : ℤ) θ)‖ ^ 2 ∂AddCircle.haarAddCircle := by
      have hmul : π * (∫ θ : AddCircle (1 : ℝ),
          ‖h (AddCircle.fourier (1 : ℤ) θ)‖ ^ 2 ∂AddCircle.haarAddCircle) =
          π * ((1 / π) * ∫ u in ball (0 : ℂ) 1, ‖deriv h u‖ ^ 2 * (2 * Real.log (1 / ‖u‖))) :=
        congrArg (π * ·) hlp
      rwa [← mul_assoc, mul_one_div_cancel Real.pi_ne_zero, one_mul, eq_comm] at hmul
    exact (hmono.trans_eq h2log).trans (mul_le_mul_of_nonneg_left (hmean z₀ hz₀) Real.pi_pos.le)
  have hh_lint : (∫⁻ u in ball (0 : ℂ) 1, ENNReal.ofReal (‖deriv h u‖ ^ 2 * (1 - ‖u‖ ^ 2))) ≤
      ENNReal.ofReal (π * C ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
      (ae_restrict_of_forall_mem measurableSet_ball fun u hu ↦
        mul_nonneg (sq_nonneg _) (by nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u]))]
    exact ENNReal.ofReal_le_ofReal hh_int
  have hτ_maps : MapsTo τ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := mapsTo_mobiusInvolution_ball hz₀
  have hτ_inv : LeftInvOn τ τ (ball (0 : ℂ) 1) := fun u hu ↦
    mobiusInvolution_involutive hz₀1 (mem_ball_zero_iff.mp hu).le
  have himg : τ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 :=
    Subset.antisymm (image_subset_iff.mpr hτ_maps) fun w hw ↦ ⟨τ w, hτ_maps hw, hτ_inv hw⟩
  have hτ_pt : ∀ u ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ τ u := fun u hu ↦
    hτ_diff.differentiableAt (hU₁.mem_nhds (hcl_U₁ (ball_subset_closedBall hu)))
  have hcov := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hτ_pt measurableSet_ball
    hτ_inv.injOn (fun w ↦ ENNReal.ofReal (‖deriv g w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
      ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2)))
  rw [himg] at hcov; rw [hcov]
  refine (setLIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_).trans_le hh_lint
  set w := τ u
  have hw : w ∈ ball (0 : ℂ) 1 := hτ_maps hu
  have hden_w : 0 < ‖1 - star z₀ * w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_star_mul_ne_zero hz₀1 (mem_ball_zero_iff.mp hw).le))
  have h1u : 1 - ‖u‖ ^ 2 = (1 - ‖w‖ ^ 2) * ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2) := by
    have hnu : ‖u‖ ^ 2 = ‖z₀ - w‖ ^ 2 / ‖1 - star z₀ * w‖ ^ 2 := by
      have hu_eq : u = mobiusInvolution z₀ w := (hτ_inv hu).symm
      rw [hu_eq, mobiusInvolution_def, norm_div, div_pow]
    rw [hnu, one_sub_div hden_w.ne', norm_sq_one_sub_star_mul_sub_norm_sq_sub z₀ w]; ring
  have hchain : deriv h u = deriv g w * deriv τ u := by
    have hg_at : DifferentiableAt ℂ g w :=
      hg.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hw))
    simpa [h] using ((hg_at.hasDerivAt.comp u (hτ_pt u hu).hasDerivAt).sub_const (g z₀)).deriv
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; rw [hchain, norm_mul, mul_pow, h1u]; ring

/-- Poisson–Carleson energy bound for radial dilations of `f : DiskBMOASpace`. -/
theorem bmoaCarlesonMeasure_poissonEnergy_dilate_le (f : DiskBMOASpace) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∫⁻ w in ball (0 : ℂ) 1,
        ENNReal.ofReal (‖deriv (fun z ↦ f ((ρ : ℂ) * z)) w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
          ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2))) ≤
      ENNReal.ofReal (π * f.bmoaSeminorm ^ 2) := by
  let g : ℂ → ℂ := fun z ↦ f ((ρ : ℂ) * z)
  have hR : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) ρ⁻¹) :=
    differentiableOn_dilate_inv f.differentiableOn hρ0
  refine bmoaCarleson_poissonEnergy_holo hR hg_diff (fun a ha ↦ ?_) hz₀
  have hcont : ContinuousOn (fun z ↦ ‖g (mobiusInvolution a z) - g a‖ ^ 2)
      (closedBall (0 : ℂ) 1) := by
    have hmap : MapsTo (mobiusInvolution a) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) :=
      fun z hz ↦ by
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hz) with heq | hlt
        · rw [mem_closedBall_zero_iff]
          exact (norm_mobiusInvolution_eq_one (mem_ball_zero_iff.mp ha) heq).le
        · exact ball_subset_closedBall
            (mapsTo_mobiusInvolution_ball ha (mem_ball_zero_iff.mpr hlt))
    exact ((hg_diff.continuousOn.comp
      (continuousOn_mobiusInvolution_closedBall (mem_ball_zero_iff.mp ha))
      (hmap.mono_right (closedBall_subset_ball hR))).sub continuousOn_const).norm.pow 2
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (bound := fun _ ↦ M)
    (fun n ↦ ?_) (integrable_const M) (fun n ↦ Eventually.of_forall fun θ ↦ ?_)
    (Eventually.of_forall fun θ ↦ ?_)) (Eventually.of_forall fun n ↦
    radialL2MeanSq_dilate_mobius_le f hρ0.le hρ1.le ha (radSeq_mem_Ico n))
  · exact (hcont.comp_continuous (continuous_const.mul (AddCircle.fourier
      (1 : ℤ)).continuous) fun θ ↦
      ball_subset_closedBall (mul_fourier_mem_ball (radSeq_mem_Ico n) θ)).aestronglyMeasurable
  · exact hM _ (ball_subset_closedBall (mul_fourier_mem_ball (radSeq_mem_Ico n) θ))
  · have hlim_z : Tendsto (fun n ↦ (radSeq n : ℂ) * AddCircle.fourier (1 : ℤ) θ) atTop
        (𝓝 (AddCircle.fourier (1 : ℤ) θ)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radSeq).mul_const
        (AddCircle.fourier (1 : ℤ) θ)
    have hpt : Tendsto (fun n ↦ (radSeq n : ℂ) * AddCircle.fourier (1 : ℤ) θ) atTop
        (nhdsWithin (AddCircle.fourier (1 : ℤ) θ) (closedBall (0 : ℂ) 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_z
        (Eventually.of_forall fun n ↦
          ball_subset_closedBall (mul_fourier_mem_ball (radSeq_mem_Ico n) θ))
    exact (hcont.continuousWithinAt (by
      rw [mem_closedBall_zero_iff, AddCircle.fourier_apply, one_zsmul,
          Circle.norm_coe])).tendsto.comp hpt

/-- **BMOA Möbius-invariant Poisson–Carleson energy bound**: for every `f : DiskBMOASpace` and
`z₀ ∈ ball 0 1`,
`∫⁻ w in ball 0 1, ‖f' w‖^2 (1 - ‖w‖^2) ((1 - ‖z₀‖^2) / ‖1 - star z₀ * w‖^2) dA(w) ≤ π ‖f‖_*^2`. -/
theorem bmoaCarlesonMeasure_poissonEnergy_le (f : DiskBMOASpace) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) :
    (∫⁻ w in ball (0 : ℂ) 1,
        ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
          ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2))) ≤
      ENNReal.ofReal (π * f.bmoaSeminorm ^ 2) := by
  let F : ℕ → ℂ → ℝ≥0∞ := fun n w ↦
    ENNReal.ofReal (‖deriv (fun z ↦ f ((radSeq n : ℂ) * z)) w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
      ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2))
  have hF_meas : ∀ n, AEMeasurable (F n) (volume.restrict (ball (0 : ℂ) 1)) := fun n ↦
    ((((measurable_deriv _).norm.pow_const 2).mul
      (measurable_const.sub (continuous_norm.measurable.pow_const 2))).mul
      (measurable_const.div ((continuous_const.sub
        (continuous_const.mul continuous_id)).norm.pow 2).measurable)).ennreal_ofReal.aemeasurable
  have hpt_tend : ∀ w ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ F n w) atTop
        (𝓝 (ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
          ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2)))) := fun w hw ↦ by
    have hderiv_eq : ∀ n, deriv (fun z ↦ f ((radSeq n : ℂ) * z)) w =
        (radSeq n : ℂ) * deriv f ((radSeq n : ℂ) * w) := fun n ↦
      deriv_dilate_apply f.differentiableOn (by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (radSeq_pos n).le]
        nlinarith [mem_ball_zero_iff.mp hw, radSeq_lt_one n, norm_nonneg w])
    have hlim_w : Tendsto (fun n ↦ (radSeq n : ℂ) * w) atTop (𝓝 w) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radSeq).mul_const w
    have hlim_d : Tendsto (fun n ↦ deriv (fun z ↦ f ((radSeq n : ℂ) * z)) w) atTop
        (𝓝 (deriv f w)) := by
      simp_rw [hderiv_eq]
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp tendsto_radSeq).mul
        ((f.analyticOnNhd.deriv.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto.comp
          hlim_w)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hlim_d.norm.pow 2).mul_const (1 - ‖w‖ ^ 2)).mul_const
        ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2))
  calc (∫⁻ w in ball (0 : ℂ) 1,
          ENNReal.ofReal (‖deriv f w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
            ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2)))
      = ∫⁻ w in ball (0 : ℂ) 1, liminf (fun n ↦ F n w) atTop :=
        setLIntegral_congr_fun measurableSet_ball fun w hw ↦ (hpt_tend w hw).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ w in ball (0 : ℂ) 1, F n w) atTop := lintegral_liminf_le' hF_meas
    _ ≤ ENNReal.ofReal (π * f.bmoaSeminorm ^ 2) :=
        liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (bmoaCarlesonMeasure_poissonEnergy_dilate_le f
            (radSeq_pos n) (radSeq_lt_one n) hz₀)

private lemma norm_one_sub_exp_mul_I_le (t : ℝ) : ‖1 - Complex.exp (t * I)‖ ≤ |t| := by
  have hsq : ‖1 - Complex.exp (t * I)‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
      Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub, mul_neg, neg_mul, neg_neg]
    have hcs : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h; linarith [Real.sin_sq_add_cos_sq (t / 2)]
    nlinarith [hcs, Real.sin_sq_add_cos_sq t]
  have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hle_sq : ‖1 - Complex.exp (t * I)‖ ^ 2 ≤ |t| ^ 2 := by rw [hsq, sq_abs]; nlinarith
  nlinarith [norm_nonneg (1 - Complex.exp (t * I)), abs_nonneg t]

/-- A Möbius-invariant Poisson–Carleson energy bound yields the Carleson sector bound. -/
theorem bmoaCarlesonMeasure_sector_le_of_poissonEnergy {g : ℂ → ℂ} {C : ℝ}
    (hmoeb : ∀ z₀ ∈ ball (0 : ℂ) 1,
      (∫⁻ w in ball (0 : ℂ) 1,
          ENNReal.ofReal (‖deriv g w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
            ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2))) ≤ ENNReal.ofReal (π * C ^ 2))
    (θ₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    bmoaCarlesonMeasure g (bmoaCarlesonSector θ₀ h) ≤ ENNReal.ofReal (9 * π * C ^ 2 * h) := by
  have hmeas_S : MeasurableSet (bmoaCarlesonSector θ₀ h) := measurableSet_bmoaCarlesonSector θ₀ h
  have hsub_ball : bmoaCarlesonSector θ₀ h ⊆ ball (0 : ℂ) 1 := fun _ hw ↦ hw.1
  by_cases hh_half : 1 / 2 ≤ h
  · have htotal := hmoeb 0 (mem_ball_self zero_lt_one)
    simp only [norm_zero, zero_pow two_ne_zero, sub_zero, star_zero, zero_mul, norm_one, one_pow,
      div_one, mul_one] at htotal
    rw [bmoaCarlesonMeasure, withDensity_apply _ hmeas_S, Measure.restrict_restrict hmeas_S,
      inter_eq_left.mpr hsub_ball]
    have hpiC : 0 ≤ π * C ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg C)
    exact ((lintegral_mono_set hsub_ball).trans htotal).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith))
  · push Not at hh_half
    let z₀ : ℂ := ((1 - h : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * I)
    have h1mh : 0 < 1 - h := by linarith
    have hz₀_norm : ‖z₀‖ = 1 - h := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mh.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz₀_norm]; linarith
    have hpt : ∀ w ∈ bmoaCarlesonSector θ₀ h,
        ENNReal.ofReal (1 / (9 * h)) * ENNReal.ofReal (‖deriv g w‖ ^ 2 * (1 - ‖w‖ ^ 2)) ≤
          ENNReal.ofReal (‖deriv g w‖ ^ 2 * (1 - ‖w‖ ^ 2) *
            ((1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2)) := fun w hw ↦ by
      have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw.1
      have hprod : star z₀ * w =
          (((1 - h) * ‖w‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I) := by
        have hcz : star z₀ = ((1 - h : ℝ) : ℂ) * Complex.exp (((-θ₀ : ℝ) : ℂ) * I) := by
          simp only [z₀, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
            Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg]
        calc star z₀ * w
            = (((1 - h : ℝ) : ℂ) * Complex.exp (((-θ₀ : ℝ) : ℂ) * I)) *
                ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I)) := by
              rw [hcz, Complex.norm_mul_exp_arg_mul_I]
          _ = (((1 - h) * ‖w‖ : ℝ) : ℂ) *
                (Complex.exp (((-θ₀ : ℝ) : ℂ) * I) *
                  Complex.exp ((Complex.arg w : ℂ) * I)) := by push_cast; ring
          _ = (((1 - h) * ‖w‖ : ℝ) : ℂ) *
                Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I) := by
              rw [← Complex.exp_add]; congr 2; push_cast; ring
      have hden_le : ‖1 - star z₀ * w‖ ≤ 3 * h := by
        have hsplit : 1 - star z₀ * w = (((1 - (1 - h) * ‖w‖ : ℝ) : ℂ)) +
            (((1 - h) * ‖w‖ : ℝ) : ℂ) *
              (1 - Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I)) := by
          rw [hprod]; push_cast; ring
        have ht1 : ‖(((1 - (1 - h) * ‖w‖ : ℝ) : ℂ))‖ ≤ 2 * h := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith [norm_nonneg w])]
          nlinarith [hw.2.1, norm_nonneg w]
        have ht2 : ‖(((1 - h) * ‖w‖ : ℝ) : ℂ) *
            (1 - Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I))‖ ≤ h := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h1mh.le (norm_nonneg w))]
          have h1 : (1 - h) * ‖w‖ ≤ 1 := by nlinarith [norm_nonneg w]
          have h2 : ‖1 - Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I)‖ ≤ h :=
            (norm_one_sub_exp_mul_I_le _).trans hw.2.2
          nlinarith [norm_nonneg (1 - Complex.exp (((Complex.arg w - θ₀ : ℝ) : ℂ) * I))]
        rw [hsplit]; exact (norm_add_le _ _).trans (by linarith)
      have hden_pos : 0 < ‖1 - star z₀ * w‖ :=
        norm_pos_iff.mpr (one_sub_star_mul_ne_zero (by rw [hz₀_norm]; linarith) hw_lt.le)
      have hquot : 1 / (9 * h) ≤ (1 - ‖z₀‖ ^ 2) / ‖1 - star z₀ * w‖ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hden_pos)]
        have hsq : ‖1 - star z₀ * w‖ ^ 2 ≤ 9 * h ^ 2 := by
          nlinarith [pow_le_pow_left₀ hden_pos.le hden_le 2]
        rw [hz₀_norm]; nlinarith
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_; rw [mul_comm (1 / (9 * h))]
      exact mul_le_mul_of_nonneg_left hquot
        (mul_nonneg (sq_nonneg _) (by nlinarith [norm_nonneg w]))
    have hmul_le : ENNReal.ofReal (1 / (9 * h)) * bmoaCarlesonMeasure g (bmoaCarlesonSector θ₀ h) ≤
        ENNReal.ofReal (π * C ^ 2) := by
      rw [bmoaCarlesonMeasure, withDensity_apply _ hmeas_S, Measure.restrict_restrict hmeas_S,
        inter_eq_left.mpr hsub_ball, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ((setLIntegral_mono' hmeas_S hpt).trans (lintegral_mono_set hsub_ball)).trans
        (hmoeb z₀ hz₀_ball)
    calc bmoaCarlesonMeasure g (bmoaCarlesonSector θ₀ h)
        = ENNReal.ofReal (9 * h) *
            (ENNReal.ofReal (1 / (9 * h)) * bmoaCarlesonMeasure g (bmoaCarlesonSector θ₀ h)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            show (9 * h) * (1 / (9 * h)) = 1 by field_simp [hh.ne'], ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (9 * h) * ENNReal.ofReal (π * C ^ 2) := by gcongr
      _ = ENNReal.ofReal (9 * π * C ^ 2 * h) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **BMOA Carleson sector bound**: for every `f : DiskBMOASpace`, `θ₀ : ℝ`, and `h > 0`,
the Carleson sector `bmoaCarlesonSector θ₀ h` has `bmoaCarlesonMeasure f` at most
`ENNReal.ofReal (9 * π * f.bmoaSeminorm ^ 2 * h)`. -/
theorem bmoaCarlesonMeasure_sector_le (f : DiskBMOASpace) (θ₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    bmoaCarlesonMeasure f (bmoaCarlesonSector θ₀ h) ≤
      ENNReal.ofReal (9 * π * f.bmoaSeminorm ^ 2 * h) :=
  bmoaCarlesonMeasure_sector_le_of_poissonEnergy
    (fun _ hz₀ ↦ bmoaCarlesonMeasure_poissonEnergy_le f hz₀) θ₀ hh

end LittlewoodPaleyCarleson

end Complex
