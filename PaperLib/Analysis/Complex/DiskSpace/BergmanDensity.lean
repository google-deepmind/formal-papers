/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import Mathlib.Analysis.Calculus.DSlope

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Radial Dilations, Polynomial Density, Backward Shift, and Power Functions in $A^p(\mathbb{D})$

Develops the operator theory and approximation properties of the Bergman spaces
`Complex.DiskBergmanSpace p` ($1 \le p < \infty$): monotonicity of circle $L^p$-means for
holomorphic functions, contractive radial dilations `Complex.DiskBergmanSpace.radDil` with strong
continuity as $r \to 1^-$, density of polynomials (`Complex.DiskBergmanSpace.dense_span_monomial`),
boundedness of the backward shift `Complex.DiskBergmanSpace.backwardShift`, and the sharp
membership characterization $\mathrm{Re}(s) < 2/p$ for the power functions $z \mapsto (1 - z)^{-s}$.

## Main declarations

* `Complex.DiskBergmanSpace.circleAverage_norm_rpow_mono`:
  monotonicity of circle $L^p$-means `r ↦ circleAverage (‖f ·‖ ^ p) 0 r` on `[0, 1)`.
* `Complex.DiskBergmanSpace.radDil`, `Complex.DiskBergmanSpace.norm_radDil_le`,
  `Complex.DiskBergmanSpace.tendsto_radDil`:
  contractive radial dilations and their strong continuity as `r → 1⁻`.
* `Complex.DiskBergmanSpace.dense_span_monomial`:
  density of the `ℂ`-linear span of monomials in `DiskBergmanSpace p`.
* `Complex.DiskBergmanSpace.backwardShift`,
  `Complex.DiskBergmanSpace.mul_backwardShift_add_eval_zero`:
  bounded backward shift operator on `DiskBergmanSpace p`.
* `Complex.DiskBergmanSpace.powerSubOneFun`, `Complex.DiskBergmanSpace.powerSubOne`,
  `Complex.DiskBergmanSpace.memLp_powerSubOneFun_of_re_lt`,
  `Complex.DiskBergmanSpace.not_memLp_powerSubOneFun_of_le_re`,
  `Complex.DiskBergmanSpace.memLp_powerSubOneFun_iff`:
  power functions $z \mapsto (1 - z)^{-s}$ and their sharp membership threshold
  $\mathrm{Re}(s) < 2/p$.

## References

* Vincent Béhani, *Linear dynamics of an operator associated to the Collatz map*,
  arXiv:2303.03203 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Complex

namespace DiskBergmanSpace

/-! ### Radial Dilations, Polynomial Density, and Backward Shift -/

section RadialDilationsAndDensity

variable {p : ℝ} [Fact (1 ≤ p)]

private lemma p_pos' : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)

private lemma ofReal_p_ne_zero' : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr p_pos').ne'

/-- Monotonicity of circle $L^p$-means for holomorphic functions on `Metric.ball (0 : ℂ) 1`:
`ρ ↦ circleAverage (‖f ·‖ ^ p) 0 ρ` is nondecreasing on `[0, 1)`. -/
theorem circleAverage_norm_rpow_mono {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ < 1) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₁ ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₂ := by
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁ hlt
  have hsub₂ : closedBall (0 : ℂ) r₂ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr₂
  have hf_diff₂ : DiffContOnCl ℂ f (ball (0 : ℂ) r₂) :=
    ⟨hf.mono (ball_subset_ball hr₂.le),
      hf.continuousOn.mono (closure_ball_subset_closedBall.trans hsub₂)⟩
  have hf_cont₂ : ContinuousOn f (sphere (0 : ℂ) |r₂|) :=
    hf.continuousOn.mono (by rw [abs_of_pos hr₂_pos]; exact sphere_subset_closedBall.trans hsub₂)
  have hfp_ci : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 r₂ :=
    (hf_cont₂.norm.rpow_const fun _ _ ↦ Or.inr p_pos'.le).circleIntegrable'
  let u : ℂ → ℝ := TauCeti.planarPoissonIntegral (fun z ↦ ‖f z‖ ^ p) 0 r₂
  have hpoint : ∀ w ∈ sphere (0 : ℂ) |r₁|, ‖f w‖ ^ p ≤ u w := by
    intro w hw
    have hw_norm : ‖w‖ = r₁ := by simpa [mem_sphere_zero_iff_norm, abs_of_nonneg hr₁] using hw
    have hw_ball : w ∈ ball (0 : ℂ) r₂ := by rw [mem_ball_zero_iff, hw_norm]; exact hlt
    have hw_ball_abs : w ∈ ball (0 : ℂ) |r₂| := by rwa [abs_of_pos hr₂_pos]
    let K : ℝ → ℝ := fun θ ↦ (2 * Real.pi)⁻¹ * poissonKernel 0 w (circleMap 0 r₂ θ)
    have hP_nn : ∀ θ, 0 ≤ poissonKernel 0 w (circleMap 0 r₂ θ) := fun θ ↦
      TauCeti.poissonKernel_nonneg (by simp [hw_norm, abs_of_pos hr₂_pos, hlt.le])
    have hK_nn : ∀ θ, 0 ≤ K θ := fun θ ↦
      mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) (hP_nn θ)
    have hK_cont : Continuous K := by
      have hK_on := TauCeti.continuousOn_poissonKernel (c := (0 : ℂ)) (w := w)
        (s := sphere (0 : ℂ) |r₂|) (Set.disjoint_right.mp sphere_disjoint_ball hw_ball_abs)
      exact continuous_const.mul (hK_on.comp_continuous (continuous_circleMap 0 r₂) fun θ ↦
        circleMap_mem_sphere' 0 r₂ θ)
    let ν : Measure ℝ := (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))).withDensity
      (fun θ ↦ ENNReal.ofReal (K θ))
    have hK_int : ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), K θ = 1 := by
      rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le, intervalIntegral.integral_const_mul,
        ← smul_eq_mul, ← Real.circleAverage_def]
      exact TauCeti.circleAverage_poissonKernel hw_ball_abs
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ .univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal
          (hK_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
          (Eventually.of_forall hK_nn), hK_int, ENNReal.ofReal_one]⟩
    have hf_circ_cont : Continuous (fun θ ↦ f (circleMap 0 r₂ θ)) :=
      hf_cont₂.comp_continuous (continuous_circleMap 0 r₂) fun θ ↦ circleMap_mem_sphere' 0 r₂ θ
    have h1_int : Integrable (fun θ ↦ ‖f (circleMap 0 r₂ θ)‖) ν := by
      rw [integrable_withDensity_iff_integrable_smul' hK_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine ((hK_cont.mul hf_circ_cont.norm).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Ioc_subset_Icc_self).congr_fun (fun θ _ ↦ ?_) measurableSet_Ioc
      simp [ENNReal.toReal_ofReal (hK_nn θ), smul_eq_mul]
    have hp_int : Integrable (fun θ ↦ ‖f (circleMap 0 r₂ θ)‖ ^ p) ν := by
      rw [integrable_withDensity_iff_integrable_smul' hK_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hpow_cont : Continuous (fun θ ↦ ‖f (circleMap 0 r₂ θ)‖ ^ p) :=
        hf_circ_cont.norm.rpow_const fun _ ↦ Or.inr (p_pos' (p := p)).le
      refine ((hK_cont.mul hpow_cont).continuousOn.integrableOn_compact
        isCompact_Icc |>.mono_set Ioc_subset_Icc_self).congr_fun
        (fun θ _ ↦ ?_) measurableSet_Ioc
      simp [ENNReal.toReal_ofReal (hK_nn θ), smul_eq_mul]
    have hfw : ‖f w‖ ≤ ∫ θ, ‖f (circleMap 0 r₂ θ)‖ ∂ν := by
      rw [← hf_diff₂.circleAverage_poissonKernel_smul hw_ball, Real.circleAverage_def,
        intervalIntegral.integral_of_le Real.two_pi_pos.le,
        integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
      calc
        (2 * Real.pi)⁻¹ * ‖∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
            (poissonKernel 0 w • f) (circleMap 0 r₂ θ)‖
            ≤ (2 * Real.pi)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
                ‖(poissonKernel 0 w • f) (circleMap 0 r₂ θ)‖ :=
              mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
                (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = ∫ θ in Ioc (0 : ℝ) (2 * Real.pi),
              (ENNReal.ofReal (K θ)).toReal • ‖f (circleMap 0 r₂ θ)‖ := by
              rw [← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
              change (2 * Real.pi)⁻¹ * ‖poissonKernel 0 w (circleMap 0 r₂ θ) •
                  f (circleMap 0 r₂ θ)‖ =
                (ENNReal.ofReal (K θ)).toReal • ‖f (circleMap 0 r₂ θ)‖
              rw [norm_smul, Real.norm_of_nonneg (hP_nn θ),
                ENNReal.toReal_ofReal (hK_nn θ), smul_eq_mul]
              dsimp only [K]; ring
    have hu_eq : u w = ∫ θ, ‖f (circleMap 0 r₂ θ)‖ ^ p ∂ν := by
      dsimp only [u]
      rw [integral_withDensity_eq_integral_toReal_smul hK_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
        TauCeti.planarPoissonIntegral_def, Real.circleAverage_def,
        intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      change (2 * Real.pi)⁻¹ * (poissonKernel 0 w (circleMap 0 r₂ θ) *
          ‖f (circleMap 0 r₂ θ)‖ ^ p) =
        (ENNReal.ofReal (K θ)).toReal • ‖f (circleMap 0 r₂ θ)‖ ^ p
      rw [ENNReal.toReal_ofReal (hK_nn θ), smul_eq_mul]
      dsimp only [K]; ring
    rw [hu_eq]
    exact (Real.rpow_le_rpow (norm_nonneg _) hfw p_pos'.le).trans
      (rpow_integral_norm_le_integral_norm_rpow (p := p) h1_int hp_int)
  have hu_harm : InnerProductSpace.HarmonicOnNhd u (closedBall (0 : ℂ) |r₁|) := by
    have hsub : closedBall (0 : ℂ) |r₁| ⊆ (sphere (0 : ℂ) |r₂|)ᶜ := fun z hz hzs ↦ by
      rw [mem_closedBall_zero_iff, abs_of_nonneg hr₁] at hz
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr₂_pos] at hzs
      linarith
    exact (TauCeti.harmonicOnNhd_planarPoissonIntegral hfp_ci).mono hsub
  have hu_avg : Real.circleAverage u 0 r₁ = u 0 := hu_harm.circleAverage_eq
  have hu0 : u 0 = Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₂ := by
    dsimp only [u]
    rw [TauCeti.planarPoissonIntegral_def]
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hzn : ‖z‖ = r₂ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr₂_pos] using hz
    simp [poissonKernel_def, hzn, hr₂_pos.ne']
  have hfp_ci₁ : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 r₁ := by
    have hsub₁ : sphere (0 : ℂ) |r₁| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_nonneg hr₁]
      exact sphere_subset_closedBall.trans (closedBall_subset_ball (hlt.trans hr₂))
    exact ((hf.continuousOn.mono hsub₁).norm.rpow_const
      fun _ _ ↦ Or.inr p_pos'.le).circleIntegrable'
  have hu_ci₁ : CircleIntegrable u 0 r₁ :=
    (hu_harm.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  exact (Real.circleAverage_mono hfp_ci₁ hu_ci₁ hpoint).trans_eq (hu_avg.trans hu0)

omit [Fact (1 ≤ p)] in
private lemma circleAverage_radDil_eq (f : ℂ → ℂ) {r ρ : ℝ} :
    Real.circleAverage (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ =
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 (r * ρ) := by
  rw [Real.circleAverage_def, Real.circleAverage_def]
  congr 2; ext θ; simp [circleMap, mul_assoc]

private lemma mapsTo_radDil {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  calc r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg z)
    _ = ‖z‖ := one_mul _
    _ < 1 := hz'

omit [Fact (1 ≤ p)] in
/-- Radial dilation by `r ∈ [0, 1]` preserves holomorphicity on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskBergmanSpace p) :
    DifferentiableOn ℂ (fun z ↦ f ((r : ℂ) * z)) (ball (0 : ℂ) 1) :=
  f.differentiableOn.comp ((differentiableOn_const _).mul differentiableOn_id)
    (mapsTo_radDil hr0 hr1)

/-- Radial dilation by `r ∈ [0, 1]` preserves `L^p(diskAreaMeasure)` membership. -/
theorem memLp_radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskBergmanSpace p) :
    MemLp (fun z ↦ f ((r : ℂ) * z)) (ENNReal.ofReal p) diskAreaMeasure := by
  have hdiff := differentiableOn_radDil r hr0 hr1 f
  have hmeas : AEStronglyMeasurable (fun z ↦ f ((r : ℂ) * z)) diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn hdiff.continuousOn
  rw [← integrable_norm_rpow_iff hmeas ofReal_p_ne_zero' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal p_pos'.le]
  rcases hr1.eq_or_lt with rfl | hr_lt
  · simpa using f.integrable_norm_rpow
  · have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr_lt
    have hcont : ContinuousOn (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) (closedBall (0 : ℂ) 1) := by
      have hmaps_cl : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (closedBall (0 : ℂ) 1)
          (closedBall (0 : ℂ) r) := fun z hz ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0]
        calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hr0
          _ = r := mul_one r
      exact ((f.continuousOn.mono hsub).comp (continuous_const.mul continuous_id).continuousOn
        hmaps_cl).norm.rpow_const fun _ _ ↦ Or.inr p_pos'.le
    rw [integrable_diskAreaMeasure_iff]
    exact (hcont.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma norm_mkOfDifferentiableOn_radDil_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskBergmanSpace p) :
    ‖mkOfDifferentiableOn p (fun z ↦ f ((r : ℂ) * z))
      (differentiableOn_radDil r hr0 hr1 f) (memLp_radDil r hr0 hr1 f)‖ ≤ ‖f‖ := by
  let F : DiskBergmanSpace p := mkOfDifferentiableOn p (fun z ↦ f ((r : ℂ) * z))
    (differentiableOn_radDil r hr0 hr1 f) (memLp_radDil r hr0 hr1 f)
  have hpow : ‖F‖ ^ p ≤ ‖f‖ ^ p := by
    rw [norm_rpow_eq_integral, norm_rpow_eq_integral,
      integral_diskAreaMeasure_eq_integral_circleAverage_real F.integrable_norm_rpow,
      integral_diskAreaMeasure_eq_integral_circleAverage_real f.integrable_norm_rpow]
    refine setIntegral_mono_on (integrableOn_radial_circleAverage F.integrable_norm_rpow)
      (integrableOn_radial_circleAverage f.integrable_norm_rpow) measurableSet_Ioo
      fun ρ ⟨hρ0, hρ1⟩ ↦ ?_
    have hcongr : Real.circleAverage (fun z ↦ ‖F z‖ ^ p) 0 ρ =
        Real.circleAverage (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ :=
      Real.circleAverage_congr_sphere fun w hw ↦ by
        have hwn : ‖w‖ = ρ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ0] using hw
        have hwm : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; exact hρ1
        simp [F, hwm]
    rw [hcongr, circleAverage_radDil_eq]
    exact mul_le_mul_of_nonneg_left
      (circleAverage_norm_rpow_mono f.differentiableOn (mul_nonneg hr0 hρ0.le)
        (mul_le_of_le_one_left hρ0.le hr1) hρ1) (by positivity)
  exact (Real.rpow_le_rpow_iff (norm_nonneg F) (norm_nonneg f) p_pos').mp hpow

end RadialDilationsAndDensity

section RadDilDef

variable (p : ℝ) [Fact (1 ≤ p)]

/-- Contractive radial dilation operator `f ↦ (z ↦ f (r * z))` on `DiskBergmanSpace p`
for `0 ≤ r ≤ 1`. -/
def radDil (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    DiskBergmanSpace p →L[ℂ] DiskBergmanSpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn p (fun z ↦ f ((r : ℂ) * z))
        (differentiableOn_radDil r hr0 hr1 f) (memLp_radDil r hr0 hr1 f)
      map_add' := fun f g ↦ by ext z hz; simp [hz]
      map_smul' := fun c f ↦ by ext z hz; simp [hz] }
    1 (fun f ↦ by simpa using norm_mkOfDifferentiableOn_radDil_le r hr0 hr1 f)

end RadDilDef

section RadialDensity

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskBergmanSpace.radDil`. -/
theorem radDil_def (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskBergmanSpace p) (z : ℂ) :
    radDil p r hr0 hr1 f z = (ball (0 : ℂ) 1).indicator (fun w ↦ f ((r : ℂ) * w)) z :=
  rfl

@[simp, grind =]
theorem radDil_apply_of_mem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskBergmanSpace p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    radDil p r hr0 hr1 f z = f ((r : ℂ) * z) := by
  rw [radDil_def, indicator_of_mem hz]

/-- Outside `ball 0 1`, `radDil p r hr0 hr1 f` vanishes. -/
@[grind =]
theorem radDil_apply_of_notMem (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskBergmanSpace p)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    radDil p r hr0 hr1 f z = 0 := by
  rw [radDil_def, indicator_of_notMem hz]

/-- Radial dilations are contractions on `DiskBergmanSpace p`:
`‖radDil p r hr0 hr1 f‖ ≤ ‖f‖`. -/
theorem norm_radDil_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : DiskBergmanSpace p) :
    ‖radDil p r hr0 hr1 f‖ ≤ ‖f‖ :=
  norm_mkOfDifferentiableOn_radDil_le r hr0 hr1 f

private lemma circleAverage_radDil_sub_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (f : DiskBergmanSpace p) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Real.circleAverage (fun z ↦ ‖(radDil p r hr0 hr1 f - f) z‖ ^ p) 0 ρ ≤
      2 ^ (p + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by
  have hball_sub : sphere (0 : ℂ) |ρ| ⊆ ball (0 : ℂ) 1 := by
    rw [abs_of_pos hρ0]; exact sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)
  have hci_diff : CircleIntegrable (fun z ↦ ‖(radDil p r hr0 hr1 f - f) z‖ ^ p) 0 ρ :=
    (((radDil p r hr0 hr1 f - f).continuousOn.mono hball_sub).norm.rpow_const
      fun _ _ ↦ Or.inr p_pos'.le).circleIntegrable'
  have hci_dil : CircleIntegrable (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ :=
    (((differentiableOn_radDil r hr0 hr1 f).continuousOn.mono hball_sub).norm.rpow_const
      fun _ _ ↦ Or.inr p_pos'.le).circleIntegrable'
  have hci_f : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) 0 ρ :=
    ((f.continuousOn.mono hball_sub).norm.rpow_const fun _ _ ↦ Or.inr p_pos'.le).circleIntegrable'
  have havg_le : Real.circleAverage (fun z ↦ ‖(radDil p r hr0 hr1 f - f) z‖ ^ p) 0 ρ ≤
      2 ^ p * (Real.circleAverage (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ +
        Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) := by
    rw [← Real.circleAverage_add hci_dil hci_f, ← smul_eq_mul, ← Real.circleAverage_smul]
    refine Real.circleAverage_mono hci_diff ((hci_dil.add hci_f).smul _) fun z hz ↦ ?_
    have hzB := hball_sub hz
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, sub_apply,
      radDil_apply_of_mem _ _ _ _ hzB]
    have htri : ‖f ((r : ℂ) * z) - f z‖ ≤ 2 * max ‖f ((r : ℂ) * z)‖ ‖f z‖ := by
      have := norm_sub_le (f ((r : ℂ) * z)) (f z)
      linarith [le_max_left ‖f ((r : ℂ) * z)‖ ‖f z‖, le_max_right ‖f ((r : ℂ) * z)‖ ‖f z‖]
    calc
      ‖f ((r : ℂ) * z) - f z‖ ^ p ≤ (2 * max ‖f ((r : ℂ) * z)‖ ‖f z‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) htri p_pos'.le
      _ = 2 ^ p * (max ‖f ((r : ℂ) * z)‖ ‖f z‖) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_right (norm_nonneg _))
      _ ≤ 2 ^ p * (‖f ((r : ℂ) * z)‖ ^ p + ‖f z‖ ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_total ‖f ((r : ℂ) * z)‖ ‖f z‖ with hle | hle
        · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (norm_nonneg (f ((r : ℂ) * z))) p]
        · rw [max_eq_left hle]; linarith [Real.rpow_nonneg (norm_nonneg (f z)) p]
  have hmono : Real.circleAverage (fun z ↦ ‖f ((r : ℂ) * z)‖ ^ p) 0 ρ ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by
    rw [circleAverage_radDil_eq]
    exact circleAverage_norm_rpow_mono f.differentiableOn (mul_nonneg hr0 hρ0.le)
      (mul_le_of_le_one_left hρ0.le hr1) hρ1
  have h2pow : (2 : ℝ) ^ p * 2 = 2 ^ (p + 1) := by rw [Real.rpow_add two_pos, Real.rpow_one]
  calc
    Real.circleAverage (fun z ↦ ‖(radDil p r hr0 hr1 f - f) z‖ ^ p) 0 ρ
        ≤ 2 ^ p * (2 * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ) :=
          havg_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = 2 ^ (p + 1) * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ := by rw [← h2pow]; ring

private lemma setIntegral_Ioo_split {g : ℝ → ℝ} {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1) volume) :
    ∫ ρ in Ioo (0 : ℝ) 1, g ρ = (∫ ρ in Ioo (0 : ℝ) R, g ρ) + ∫ ρ in Ioo R 1, g ρ := by
  have hunion : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo (0 : ℝ) R ∪ Ioo R 1 := by
    have hdiff : (Ioo (0 : ℝ) 1 \ (Ioo (0 : ℝ) R ∪ Ioo R 1)) ⊆ {R} := fun x hx ↦ by
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hx
      exact mem_singleton_iff.mpr (le_antisymm
        (hx.2.2.resolve_right (not_le.mpr hx.1.2))
        (hx.2.1.resolve_left (not_le.mpr hx.1.1)))
    have hsub : Ioo (0 : ℝ) R ∪ Ioo R 1 ⊆ Ioo (0 : ℝ) 1 :=
      union_subset (Ioo_subset_Ioo_right hR1.le) (Ioo_subset_Ioo_left hR0.le)
    have hdiff_empty : (Ioo (0 : ℝ) R ∪ Ioo R 1) \ Ioo (0 : ℝ) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hx.2 (hsub hx.1)
    exact ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_singleton R),
      by rw [hdiff_empty, measure_empty]⟩
  have hdisj : Disjoint (Ioo (0 : ℝ) R) (Ioo R 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt.mpr hx1.2.le hx2.1
  rw [setIntegral_congr_set hunion, setIntegral_union hdisj measurableSet_Ioo
    (hg.mono_set (Ioo_subset_Ioo_right hR1.le)) (hg.mono_set (Ioo_subset_Ioo_left hR0.le))]

/-- Strong continuity of radial dilations as `r → 1⁻` in `DiskBergmanSpace p`. -/
theorem tendsto_radDil (f : DiskBergmanSpace p) :
    Tendsto (fun r : ℝ ↦ if h : 0 ≤ r ∧ r ≤ 1 then radDil p r h.1 h.2 f else f)
      (𝓝[<] (1 : ℝ)) (𝓝 f) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  let M : ℝ → ℝ := fun ρ ↦ 2 * ρ * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 ρ
  have hM_int : IntegrableOn M (Ioo (0 : ℝ) 1) volume :=
    integrableOn_radial_circleAverage f.integrable_norm_rpow
  have hM_nn : ∀ ρ ∈ Ioo (0 : ℝ) 1, 0 ≤ M ρ := fun ρ hρ ↦ mul_nonneg (by linarith [hρ.1])
    (Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have htail_lim : Tendsto (fun R : ℝ ↦ ∫ ρ in Ioo R 1, M ρ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcongr : ∀ᶠ R : ℝ in 𝓝[<] (1 : ℝ),
        ∫ ρ in Ioo R 1, M ρ = ∫ ρ in Ioo (0 : ℝ) 1, (Ioo R 1).indicator M ρ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R ⟨hR0, _⟩
      rw [setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo hR0.le le_rfl)]
    refine Tendsto.congr' (hcongr.mono fun _ h ↦ h.symm) ?_
    have hdom : Tendsto (fun R : ℝ ↦ ∫ ρ in Ioo (0 : ℝ) 1, (Ioo R 1).indicator M ρ)
        (𝓝[<] (1 : ℝ)) (𝓝 (∫ _ρ in Ioo (0 : ℝ) 1, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun ρ ↦ ‖M ρ‖)
        (Eventually.of_forall fun R ↦ hM_int.aestronglyMeasurable.indicator measurableSet_Ioo)
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun ρ ↦ norm_indicator_le_norm_self _ _)
        hM_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ ⟨_, hρ1⟩
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hρ1] with R ⟨hRρ, _⟩
      have hnot : ρ ∉ Ioo R 1 := fun hmem ↦ not_lt.mpr hRρ.le hmem.1
      exact (indicator_of_notMem hnot M).symm
    simpa using hdom
  let η : ℝ := ε ^ p / (2 * 2 ^ (p + 1))
  have hη_pos : 0 < η := div_pos hεp (by positivity)
  have htail_ev : ∀ᶠ R : ℝ in 𝓝[<] (1 : ℝ), dist (∫ ρ in Ioo R 1, M ρ) 0 < η ∧ R ∈ Ioo (0 : ℝ) 1 :=
    (Metric.tendsto_nhds.mp htail_lim η hη_pos).and (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨R, hR_tail, hR0, hR1⟩ := htail_ev.exists
  have hR_tail_lt : ∫ ρ in Ioo R 1, M ρ < η := by
    have hnn : 0 ≤ ∫ ρ in Ioo R 1, M ρ :=
      setIntegral_nonneg measurableSet_Ioo fun ρ hρ ↦ hM_nn ρ ⟨hR0.trans hρ.1, hρ.2⟩
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hR_tail
  have hunif : UniformContinuousOn (f : ℂ → ℂ) (closedBall (0 : ℂ) R) :=
    (isCompact_closedBall 0 R).uniformContinuousOn_of_continuous
      (f.continuousOn.mono (closedBall_subset_ball hR1))
  let δ₀ : ℝ := (ε ^ p / 2) ^ (1 / p)
  have hδ₀_pos : 0 < δ₀ := Real.rpow_pos_of_pos (half_pos hεp) _
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif δ₀ hδ₀_pos
  filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (sub_lt_self 1 hδ_pos))] with r ⟨hr_lo, hr1⟩
  have hr0 : 0 ≤ r := (le_max_left _ _).trans hr_lo.le
  have hr_close : 1 - r < δ := by linarith [le_max_right (0 : ℝ) (1 - δ)]
  split_ifs with hcond
  · rw [dist_eq_norm]
    have hpow_lt : ‖radDil p r hcond.1 hcond.2 f - f‖ ^ p < ε ^ p := by
      rw [norm_rpow_eq_integral,
        integral_diskAreaMeasure_eq_integral_circleAverage_real
          (radDil p r hcond.1 hcond.2 f - f).integrable_norm_rpow]
      let g : ℝ → ℝ := fun ρ ↦
        2 * ρ * Real.circleAverage (fun z ↦ ‖(radDil p r hcond.1 hcond.2 f - f) z‖ ^ p) 0 ρ
      have hg_int : IntegrableOn g (Ioo (0 : ℝ) 1) volume :=
        integrableOn_radial_circleAverage (radDil p r hcond.1 hcond.2 f - f).integrable_norm_rpow
      have hsplit := setIntegral_Ioo_split hR0 hR1 hg_int
      have h1_le : ∫ ρ in Ioo (0 : ℝ) R, g ρ ≤ ε ^ p / 2 := by
        have hpt : ∀ ρ ∈ Ioo (0 : ℝ) R, g ρ ≤ (2 * ρ) * (ε ^ p / 2) := fun ρ ⟨hρ0, hρR⟩ ↦ by
          have hci : CircleIntegrable (fun z ↦ ‖(radDil p r hcond.1 hcond.2 f - f) z‖ ^ p) 0 ρ :=
            (((radDil p r hcond.1 hcond.2 f - f).continuousOn.mono (by
              rw [abs_of_pos hρ0]
              exact sphere_subset_closedBall.trans
                (closedBall_subset_ball (hρR.trans hR1)))).norm.rpow_const
              fun _ _ ↦ Or.inr p_pos'.le).circleIntegrable'
          have havg_le :
              Real.circleAverage (fun z ↦ ‖(radDil p r hcond.1 hcond.2 f - f) z‖ ^ p) 0 ρ ≤
                ε ^ p / 2 := by
            refine Real.circleAverage_mono_on_of_le_circle hci fun z hz ↦ ?_
            have hzn : ‖z‖ = ρ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hρ0] using hz
            have hzB : z ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, hzn]; exact hρR.trans hR1
            have hzR : z ∈ closedBall (0 : ℂ) R := by
              rw [mem_closedBall_zero_iff, hzn]; exact hρR.le
            have hrzR : (r : ℂ) * z ∈ closedBall (0 : ℂ) R := by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0, hzn]; nlinarith
            have hdist : dist ((r : ℂ) * z) z < δ := by
              rw [dist_eq_norm, show (r : ℂ) * z - z = ((r - 1 : ℝ) : ℂ) * z by push_cast; ring,
                norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith), hzn]
              nlinarith [hρR.trans hR1]
            have hdiff_lt := hδ ((r : ℂ) * z) hrzR z hzR hdist
            rw [sub_apply, radDil_apply_of_mem _ _ _ _ hzB, ← dist_eq_norm]
            calc
              dist (f ((r : ℂ) * z)) (f z) ^ p ≤ δ₀ ^ p :=
                Real.rpow_le_rpow dist_nonneg hdiff_lt.le p_pos'.le
              _ = ε ^ p / 2 := by
                rw [← Real.rpow_mul (half_pos hεp).le, one_div_mul_cancel p_pos'.ne',
                  Real.rpow_one]
          exact mul_le_mul_of_nonneg_left havg_le (by positivity)
        have hint_rhs : IntegrableOn (fun ρ : ℝ ↦ 2 * ρ * (ε ^ p / 2)) (Ioo (0 : ℝ) R) volume :=
          (((continuous_const.mul continuous_id).mul continuous_const).continuousOn
            |>.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        calc
          ∫ ρ in Ioo (0 : ℝ) R, g ρ ≤ ∫ ρ in Ioo (0 : ℝ) R, 2 * ρ * (ε ^ p / 2) :=
            setIntegral_mono_on (hg_int.mono_set (Ioo_subset_Ioo_right hR1.le)) hint_rhs
              measurableSet_Ioo hpt
          _ = R ^ 2 * (ε ^ p / 2) := by
            rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hR0.le, intervalIntegral.integral_mul_const,
              intervalIntegral.integral_const_mul, integral_id]
            ring
          _ ≤ 1 * (ε ^ p / 2) := mul_le_mul_of_nonneg_right (by nlinarith) (half_pos hεp).le
          _ = ε ^ p / 2 := one_mul _
      have h2_lt : ∫ ρ in Ioo R 1, g ρ < ε ^ p / 2 := by
        have hpt : ∀ ρ ∈ Ioo R 1, g ρ ≤ 2 ^ (p + 1) * M ρ := fun ρ ⟨hRρ, hρ1⟩ ↦ by
          have hρ0 : 0 < ρ := hR0.trans hRρ
          have hle := circleAverage_radDil_sub_le r hcond.1 hcond.2 f hρ0 hρ1
          dsimp only [g, M]
          have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * ρ by positivity)
          linarith
        calc
          ∫ ρ in Ioo R 1, g ρ ≤ ∫ ρ in Ioo R 1, 2 ^ (p + 1) * M ρ :=
            setIntegral_mono_on (hg_int.mono_set (Ioo_subset_Ioo_left hR0.le))
              ((hM_int.mono_set (Ioo_subset_Ioo_left hR0.le)).const_mul _) measurableSet_Ioo hpt
          _ = 2 ^ (p + 1) * ∫ ρ in Ioo R 1, M ρ := integral_const_mul _ _
          _ < 2 ^ (p + 1) * η := mul_lt_mul_of_pos_left hR_tail_lt (by positivity)
          _ = ε ^ p / 2 := by dsimp only [η]; field_simp
      linarith [hsplit, h1_le, h2_lt]
    exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le p_pos').mp hpow_lt
  · exact absurd ⟨hr0, hr1.le⟩ hcond

omit [Fact (1 ≤ p)] in
private lemma sum_smul_monomial_apply (s : Finset ℕ) (c : ℕ → ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (∑ n ∈ s, c n • monomial p n) z = ∑ n ∈ s, c n * z ^ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, smul_apply,
      monomial_apply_of_mem p a hz, ih]

/-- Polynomials (the `ℂ`-linear span of `DiskBergmanSpace.monomial p`) are dense in
`DiskBergmanSpace p`. -/
theorem dense_span_monomial :
    Dense (Submodule.span ℂ (Set.range (monomial p)) : Set (DiskBergmanSpace p)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have htend := Metric.tendsto_nhds.mp (tendsto_radDil f) (ε / 2) (half_pos hε)
  have hboth : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      dist (if h : 0 ≤ r ∧ r ≤ 1 then radDil p r h.1 h.2 f else f) f < ε / 2 ∧
        r ∈ Ioo (0 : ℝ) 1 :=
    htend.and (Ioo_mem_nhdsLT zero_lt_one)
  obtain ⟨r, hr_dist, hr0, hr1⟩ := hboth.exists
  have hrad_eq : (if h : 0 ≤ r ∧ r ≤ 1 then radDil p r h.1 h.2 f else f) =
      radDil p r hr0.le hr1.le f := by
    split_ifs with h
    · rfl
    · exact absurd ⟨hr0.le, hr1.le⟩ h
  rw [hrad_eq, dist_eq_norm] at hr_dist
  let R : ℝ := (1 + r) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hr_lt_R : r < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  let C : ℝ := (1 - R ^ 2) ^ (-(2 / p)) * ‖f‖
  have hC_nn : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by nlinarith) _) (norm_nonneg _)
  let a : ℕ → ℂ := fun n ↦ taylorCoeffCLM p n f * (r : ℂ) ^ n
  have hcoeff : ∀ n : ℕ, ‖a n‖ ≤ C * (r / R) ^ n := fun n ↦ by
    have hdiff : DiffContOnCl ℂ (f : ℂ → ℂ) (ball (0 : ℂ) R) :=
      ⟨f.differentiableOn.mono (ball_subset_ball hR_lt.le),
        f.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_lt))⟩
    have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hdiff
      (C := C) fun w hw ↦ by
        have hwn : ‖w‖ = R := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] using hw
        have hev := f.norm_eval_le (by rw [mem_ball_zero_iff, hwn]; exact hR_lt)
        rwa [hwn] at hev
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    dsimp only [a]
    rw [taylorCoeffCLM_apply, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow,
      Complex.norm_of_nonneg hr0.le, div_pow]
    calc
      (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n f 0‖ * r ^ n
          ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * C / R ^ n) * r ^ n := by gcongr
      _ = C * (r ^ n / R ^ n) := by field_simp [hfac.ne', (pow_pos hR_pos n).ne']
  have hgeom : Summable (fun n : ℕ ↦ C * (r / R) ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr0.le hR_pos.le)
      ((div_lt_one hR_pos).mpr hr_lt_R)).mul_left C
  have htail_sum : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, C * (r / R) ^ (n + N)) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n : ℕ ↦ C * (r / R) ^ n)
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp htail_sum (ε / 2) (half_pos hε)).exists
  let q : DiskBergmanSpace p := ∑ n ∈ Finset.range N, a n • monomial p n
  have hq_mem : q ∈ Submodule.span ℂ (Set.range (monomial p)) :=
    Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hq_norm : ‖radDil p r hr0.le hr1.le f - q‖ ≤ ε / 2 := by
    refine norm_le_of_forall_mem_ball_norm_le (half_pos hε).le fun z hz ↦ ?_
    have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := mapsTo_radDil hr0.le hr1.le hz
    have hsum' : HasSum (fun n : ℕ ↦ a n * z ^ n) (f ((r : ℂ) * z)) :=
      (f.hasSum_taylorCoeffCLM_mul_pow hrz).congr_fun fun n ↦ by dsimp only [a]; rw [mul_pow]; ring
    have hq_val : q z = ∑ n ∈ Finset.range N, a n * z ^ n :=
      sum_smul_monomial_apply (Finset.range N) a hz
    rw [sub_apply, radDil_apply_of_mem _ _ _ _ hz, hq_val]
    have hsub_sum : HasSum (fun n : ℕ ↦ a (n + N) * z ^ (n + N))
        (f ((r : ℂ) * z) - ∑ n ∈ Finset.range N, a n * z ^ n) :=
      (hasSum_nat_add_iff' (f := fun n : ℕ ↦ a n * z ^ n) N).mpr hsum'
    have hterm_le : ∀ n : ℕ, ‖a (n + N) * z ^ (n + N)‖ ≤ C * (r / R) ^ (n + N) := fun n ↦ by
      rw [norm_mul, norm_pow]
      calc
        ‖a (n + N)‖ * ‖z‖ ^ (n + N) ≤ (C * (r / R) ^ (n + N)) * 1 :=
          mul_le_mul (hcoeff (n + N))
            (pow_le_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le)
            (pow_nonneg (norm_nonneg _) _) (mul_nonneg hC_nn (pow_nonneg (by positivity) _))
        _ = C * (r / R) ^ (n + N) := mul_one _
    have hsumm_norm : Summable (fun n : ℕ ↦ ‖a (n + N) * z ^ (n + N)‖) :=
      ((summable_nat_add_iff N).mpr hgeom).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    have hle_tail : ‖f ((r : ℂ) * z) - ∑ n ∈ Finset.range N, a n * z ^ n‖ ≤
        ∑' n : ℕ, C * (r / R) ^ (n + N) := by
      rw [← hsub_sum.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsumm_norm).trans
        (Summable.tsum_le_tsum hterm_le hsumm_norm ((summable_nat_add_iff N).mpr hgeom))
    have hnn : 0 ≤ ∑' n : ℕ, C * (r / R) ^ (n + N) :=
      tsum_nonneg fun n ↦ mul_nonneg hC_nn (pow_nonneg (by positivity) _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hN
    exact hle_tail.trans hN.le
  refine ⟨q, ?_, hq_mem⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  calc
    ‖f - q‖ = ‖(f - radDil p r hr0.le hr1.le f) + (radDil p r hr0.le hr1.le f - q)‖ := by
      congr 1; abel
    _ ≤ ‖f - radDil p r hr0.le hr1.le f‖ + ‖radDil p r hr0.le hr1.le f - q‖ := norm_add_le _ _
    _ = ‖radDil p r hr0.le hr1.le f - f‖ + ‖radDil p r hr0.le hr1.le f - q‖ := by
      rw [norm_sub_rev f _]
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hr_dist hq_norm
    _ = ε := add_halves ε

private lemma norm_dslope_le_on_ball (f : DiskBergmanSpace p) {z : ℂ} (_hz : z ∈ ball (0 : ℂ) 1) :
    ‖dslope (f : ℂ → ℂ) 0 z‖ ≤ 2 * ‖f z‖ + 2 * ((3 / 4 : ℝ) ^ (-(2 / p)) + 1) * ‖f‖ := by
  have hd_diff : DifferentiableOn ℂ (dslope (f : ℂ → ℂ) 0) (ball (0 : ℂ) 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
      f.differentiableOn
  set K : ℝ := 2 * ((3 / 4 : ℝ) ^ (-(2 / p)) + 1)
  have hK_ge : 2 ≤ K := by
    have h1 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (-(2 / p)) := Real.rpow_nonneg (by norm_num) _
    dsimp only [K]; linarith
  by_cases hhalf : ‖z‖ ≤ 1 / 2
  · have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := ball (0 : ℂ) (1 / 2)) isBounded_ball
      ⟨hd_diff.mono (ball_subset_ball (by norm_num)),
        hd_diff.continuousOn.mono (closure_ball_subset_closedBall.trans
          (closedBall_subset_ball (by norm_num)))⟩
      (C := K * ‖f‖) (fun w hw ↦ by
        have hws : w ∈ sphere (0 : ℂ) (1 / 2) := frontier_ball_subset_sphere hw
        have hwn : ‖w‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hws
        have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hwn]; norm_num)
        have hwB : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hwn]; norm_num
        rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, norm_div, hwn]
        have hev := f.norm_eval_le hwB
        rw [hwn, show (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 by norm_num] at hev
        calc
          ‖f w - f 0‖ / (1 / 2 : ℝ) = 2 * ‖f w - f 0‖ := by ring
          _ ≤ 2 * (‖f w‖ + ‖f 0‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) zero_le_two
          _ ≤ 2 * ((3 / 4 : ℝ) ^ (-(2 / p)) * ‖f‖ + ‖f‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hev f.norm_apply_zero_le) zero_le_two
          _ = K * ‖f‖ := by dsimp only [K]; ring)
      (by rw [closure_ball (0 : ℂ) (by norm_num), mem_closedBall_zero_iff]; exact hhalf)
    linarith [norm_nonneg (f z)]
  · push Not at hhalf
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, norm_div]
    have hinv : ‖z‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (norm_pos_iff.mpr hz0) zero_lt_two]; linarith
    calc
      ‖f z - f 0‖ / ‖z‖ = ‖z‖⁻¹ * ‖f z - f 0‖ := by rw [div_eq_inv_mul]
      _ ≤ 2 * (‖f z‖ + ‖f 0‖) :=
        mul_le_mul hinv (norm_sub_le _ _) (norm_nonneg _) zero_le_two
      _ ≤ 2 * ‖f z‖ + 2 * ‖f‖ := by linarith [f.norm_apply_zero_le]
      _ ≤ 2 * ‖f z‖ + K * ‖f‖ := by nlinarith [norm_nonneg f]

omit [Fact (1 ≤ p)] in
/-- The divided difference `dslope f 0` of `f : DiskBergmanSpace p` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_dslope_bergman (f : DiskBergmanSpace p) :
    DifferentiableOn ℂ (dslope (f : ℂ → ℂ) 0) (ball (0 : ℂ) 1) :=
  (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).mpr
    f.differentiableOn

/-- The divided difference `dslope f 0` of `f : DiskBergmanSpace p` belongs to
`L^p(diskAreaMeasure)`. -/
theorem memLp_dslope_bergman (f : DiskBergmanSpace p) :
    MemLp (dslope (f : ℂ → ℂ) 0) (ENNReal.ofReal p) diskAreaMeasure := by
  have hsm : AEStronglyMeasurable (dslope (f : ℂ → ℂ) 0) diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_dslope_bergman f).continuousOn
  have hdom : MemLp (fun z ↦ 2 * ‖f z‖ + 2 * ((3 / 4 : ℝ) ^ (-(2 / p)) + 1) * ‖f‖)
      (ENNReal.ofReal p) diskAreaMeasure :=
    (f.memLp.norm.const_mul 2).add (memLp_const _)
  exact hdom.mono' hsm (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ norm_dslope_le_on_ball f hz)

end RadialDensity

section BackwardShiftDef

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The bounded backward shift operator
`backwardShift p : DiskBergmanSpace p →L[ℂ] DiskBergmanSpace p`,
mapping `f` to `z ↦ (f z - f 0) / z` (with value `deriv f 0` at `0`). -/
def backwardShift : DiskBergmanSpace p →L[ℂ] DiskBergmanSpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn p (dslope (f : ℂ → ℂ) 0)
        (differentiableOn_dslope_bergman f) (memLp_dslope_bergman f)
      map_add' := fun f g ↦ by
        ext z hz
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, add_apply]
        by_cases hz0 : z = 0
        · subst hz0
          have hf0 := f.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          have hg0 := g.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          have hfun : ((f + g : DiskBergmanSpace p) : ℂ → ℂ) = (f : ℂ → ℂ) + (g : ℂ → ℂ) := rfl
          rw [dslope_same, dslope_same, dslope_same, hfun]
          exact deriv_add hf0 hg0
        · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, dslope_of_ne _ hz0,
            slope_def_field, slope_def_field, slope_def_field,
            add_apply, add_apply, add_sub_add_comm, add_div]
      map_smul' := fun c f ↦ by
        ext z hz
        simp only [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, smul_apply, RingHom.id_apply]
        by_cases hz0 : z = 0
        · subst hz0
          have hf0 := f.differentiableOn.differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
          have hfun : ((c • f : DiskBergmanSpace p) : ℂ → ℂ) = fun w ↦ c * f w := rfl
          rw [dslope_same, dslope_same, hfun]
          exact deriv_const_mul c hf0
        · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
            sub_zero, smul_apply, smul_apply, ← mul_sub, mul_div_assoc] }
    (4 + 2 * (3 / 4 : ℝ) ^ (-(2 / p)))
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      let F : DiskBergmanSpace p := mkOfDifferentiableOn p (dslope (f : ℂ → ℂ) 0)
        (differentiableOn_dslope_bergman f) (memLp_dslope_bergman f)
      set K : ℝ := 2 * ((3 / 4 : ℝ) ^ (-(2 / p)) + 1)
      have hK_nn : 0 ≤ K := by positivity
      have hle_eLp : eLpNorm (F : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure ≤
          eLpNorm (fun z ↦ 2 * ‖f z‖ + K * ‖f‖) (ENNReal.ofReal p) diskAreaMeasure := by
        refine eLpNorm_mono_ae F.memLp.aestronglyMeasurable
          (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
        rw [mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz, Real.norm_of_nonneg (by positivity)]
        exact norm_dslope_le_on_ball f hz
      have htri : eLpNorm ((fun z ↦ 2 * ‖f z‖) + (fun _ ↦ K * ‖f‖))
          (ENNReal.ofReal p) diskAreaMeasure ≤
          eLpNorm (fun z ↦ 2 * ‖f z‖) (ENNReal.ofReal p) diskAreaMeasure +
            eLpNorm (fun _ : ℂ ↦ K * ‖f‖) (ENNReal.ofReal p) diskAreaMeasure :=
        eLpNorm_add_le (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p)
      have h1 : eLpNorm (fun z ↦ 2 * ‖f z‖) (ENNReal.ofReal p) diskAreaMeasure =
          2 * eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure := by
        have hsm := eLpNorm_const_smul (2 : ℝ) (fun z ↦ ‖f z‖) (ENNReal.ofReal p) diskAreaMeasure
        have hfun : ((2 : ℝ) • fun z ↦ ‖f z‖) = fun z ↦ 2 * ‖f z‖ := rfl
        rw [hfun, eLpNorm_norm (hf := f.memLp.aestronglyMeasurable)] at hsm
        rw [hsm, ← ofReal_norm, Real.norm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
      have h2 : eLpNorm (fun _ : ℂ ↦ K * ‖f‖) (ENNReal.ofReal p) diskAreaMeasure =
          ENNReal.ofReal (K * ‖f‖) := by
        have hne_m : (diskAreaMeasure : Measure ℂ) ≠ 0 := by
          intro h0
          have h1 := measure_univ (μ := diskAreaMeasure)
          rw [h0, FunLike.coe_zero, Pi.zero_apply] at h1
          exact zero_ne_one h1
        rw [eLpNorm_const (K * ‖f‖) ofReal_p_ne_zero' hne_m, measure_univ, ENNReal.one_rpow,
          mul_one, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hK_nn (norm_nonneg _))]
      have htot := hle_eLp.trans htri
      rw [h1, h2] at htot
      have hfin : 2 * eLpNorm (f : ℂ → ℂ) (ENNReal.ofReal p) diskAreaMeasure +
          ENNReal.ofReal (K * ‖f‖) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) f.memLp.eLpNorm_ne_top,
          ENNReal.ofReal_ne_top⟩
      have hreal := ENNReal.toReal_mono hfin htot
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) f.memLp.eLpNorm_ne_top)
        ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (mul_nonneg hK_nn (norm_nonneg _)), ← norm_eq_eLpNorm,
        ← norm_eq_eLpNorm] at hreal
      change ‖F‖ ≤ _
      linarith)

end BackwardShiftDef

section BackwardShiftLemmas

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskBergmanSpace.backwardShift`. -/
theorem backwardShift_def (f : DiskBergmanSpace p) (z : ℂ) :
    backwardShift p f z = (ball (0 : ℂ) 1).indicator (dslope (f : ℂ → ℂ) 0) z :=
  rfl

@[simp, grind =]
theorem backwardShift_apply_zero (f : DiskBergmanSpace p) :
    backwardShift p f 0 = deriv f 0 := by
  rw [backwardShift_def, indicator_of_mem (mem_ball_self zero_lt_one), dslope_same]

@[simp, grind =]
theorem backwardShift_apply_of_mem_of_ne_zero (f : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    backwardShift p f z = (f z - f 0) / z := by
  rw [backwardShift_def, indicator_of_mem hz, dslope_of_ne _ hz0, slope_def_field, sub_zero]

/-- Outside `ball 0 1`, `backwardShift p f` vanishes. -/
@[grind =]
theorem backwardShift_apply_of_notMem (f : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    backwardShift p f z = 0 :=
  (backwardShift p f).apply_of_notMem hz

/-- Fundamental shift identity on `Metric.ball (0 : ℂ) 1`:
`z * backwardShift p f z + f 0 = f z`. -/
theorem mul_backwardShift_add_eval_zero (f : DiskBergmanSpace p) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    z * backwardShift p f z + f 0 = f z := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  · rw [backwardShift_apply_of_mem_of_ne_zero f hz hz0, mul_div_cancel₀ _ hz0, sub_add_cancel]

end BackwardShiftLemmas

/-! ### Power Functions $(1 - z)^{-s}$ and Sharp Membership Threshold -/

section PowerFunctions

variable {p : ℝ} [Fact (1 ≤ p)]

/-- The power function $z \mapsto (1 - z)^{-s}$ on `ℂ`. -/
def powerSubOneFun (s : ℂ) (z : ℂ) : ℂ := (1 - z) ^ (-s)

/-- Definitional expansion of `DiskBergmanSpace.powerSubOneFun`. -/
theorem powerSubOneFun_def (s z : ℂ) : powerSubOneFun s z = (1 - z) ^ (-s) := rfl

private lemma one_sub_mem_slitPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ slitPlane := by
  refine Or.inl ?_
  have := Complex.re_le_norm z
  have := mem_ball_zero_iff.mp hz
  simp only [sub_re, one_re]; linarith

/-- For every `s : ℂ`, `z ↦ (1 - z) ^ (-s)` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_powerSubOneFun (s : ℂ) :
    DifferentiableOn ℂ (powerSubOneFun s) (ball (0 : ℂ) 1) := fun _ hz ↦
  (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).cpow_const
    (one_sub_mem_slitPlane hz)).differentiableWithinAt

private lemma norm_powerSubOneFun_bounds (s : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Real.exp (-|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re) ≤ ‖powerSubOneFun s z‖ ∧
      ‖powerSubOneFun s z‖ ≤ Real.exp (|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re) := by
  have hslit := one_sub_mem_slitPlane hz
  have hne : 1 - z ≠ 0 := slitPlane_ne_zero hslit
  have hre_pos : 0 < (1 - z).re := by
    have := Complex.re_le_norm z; have := mem_ball_zero_iff.mp hz
    simp only [sub_re, one_re]; linarith
  have harg : |Complex.arg (1 - z)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  have hnorm :
      ‖powerSubOneFun s z‖ = ‖1 - z‖ ^ (-s.re) * Real.exp (s.im * Complex.arg (1 - z)) := by
    rw [powerSubOneFun_def, Complex.norm_cpow_of_ne_zero hne]
    simp only [neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  have habs_le : |s.im * Complex.arg (1 - z)| ≤ |s.im| * (Real.pi / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left harg.le (abs_nonneg _)
  rw [hnorm, mul_comm (‖1 - z‖ ^ (-s.re))]
  refine ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs_le).1]))
      (Real.rpow_nonneg (norm_nonneg _) _),
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs_le).2]))
      (Real.rpow_nonneg (norm_nonneg _) _)⟩

private lemma polarCoord_mem_ball_iff' {R : ℝ} {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    Complex.polarCoord.symm q ∈ ball (0 : ℂ) R ↔ q ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
  simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hq
  rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hq.1]
  exact ⟨fun h ↦ ⟨⟨hq.1, h⟩, hq.2⟩, fun h ↦ h.1.2⟩

/-- **Membership of power functions**: for `s.re < 2 / p`, `z ↦ (1 - z) ^ (-s)` belongs to
`MemLp _ (ENNReal.ofReal p) diskAreaMeasure`. -/
theorem memLp_powerSubOneFun_of_re_lt {s : ℂ} (hs : s.re < 2 / p) :
    MemLp (powerSubOneFun s) (ENNReal.ofReal p) diskAreaMeasure := by
  have hsm : AEStronglyMeasurable (powerSubOneFun s) diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_powerSubOneFun s).continuousOn
  rw [← integrable_norm_rpow_iff hsm ofReal_p_ne_zero' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal p_pos'.le, integrable_diskAreaMeasure_iff]
  set C : ℝ := Real.exp (|s.im| * (Real.pi / 2)) ^ p
  have hbase : IntegrableOn (fun z : ℂ ↦ ‖1 - z‖ ^ (-s.re * p)) (ball (0 : ℂ) 1) volume := by
    have hshift : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-s.re * p)) (ball (1 : ℂ) 1) volume →
        IntegrableOn (fun z : ℂ ↦ ‖1 - z‖ ^ (-s.re * p)) (ball (0 : ℂ) 1) volume := by
      intro hw
      have hmp : MeasurePreserving (fun z : ℂ ↦ 1 - z) volume volume :=
        Measure.measurePreserving_sub_left (volume : Measure ℂ) (1 : ℂ)
      have hemb : MeasurableEmbedding (fun z : ℂ ↦ 1 - z) :=
        (Homeomorph.subLeft (1 : ℂ)).measurableEmbedding
      have hpre : (fun z : ℂ ↦ 1 - z) ⁻¹' ball (1 : ℂ) 1 = ball (0 : ℂ) 1 := by
        ext z; simp [mem_ball, dist_eq_norm]
      rw [IntegrableOn, ← hpre]
      exact (hmp.integrableOn_comp_preimage hemb).mpr hw
    apply hshift
    have hsub : ball (1 : ℂ) 1 ⊆ ball (0 : ℂ) 2 := fun w hw ↦ by
      rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hw
      calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
        _ ≤ ‖w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ < 1 + 1 := by simpa using hw
        _ = 2 := by norm_num
    refine IntegrableOn.mono_set ?_ hsub
    have hlt_exp : -1 < -s.re * p + 1 := by
      have hmul : s.re * p < 2 := (lt_div_iff₀ p_pos').mp hs
      linarith
    have hrad : IntegrableOn (fun r : ℝ ↦ r ^ (-s.re * p + 1)) (Ioo (0 : ℝ) 2) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_two).mpr hlt_exp
    have hmeas : AEStronglyMeasurable (fun w : ℂ ↦ ‖w‖ ^ (-s.re * p))
        (volume.restrict (ball (0 : ℂ) 2)) :=
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    refine ⟨hmeas, ?_⟩
    rw [hasFiniteIntegral_def]
    have hle : ∫⁻ w in ball (0 : ℂ) 2, ‖‖w‖ ^ (-s.re * p)‖ₑ =
        ∫⁻ w, (ball (0 : ℂ) 2).indicator (fun u : ℂ ↦ ENNReal.ofReal (‖u‖ ^ (-s.re * p))) w := by
      rw [lintegral_indicator isOpen_ball.measurableSet]
      refine setLIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [hle, ← Complex.lintegral_comp_polarCoord_symm]
    have hset : ∀ q ∈ polarCoord.target,
        ENNReal.ofReal q.1 • (ball (0 : ℂ) 2).indicator
            (fun u : ℂ ↦ ENNReal.ofReal (‖u‖ ^ (-s.re * p))) (Complex.polarCoord.symm q) =
          (Ioo (0 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-s.re * p + 1))) q := fun q hq ↦ by
      by_cases hmem : Complex.polarCoord.symm q ∈ ball (0 : ℂ) 2
      · have hq' := (polarCoord_mem_ball_iff' hq).mp hmem
        rw [indicator_of_mem hmem, indicator_of_mem hq', smul_eq_mul, Complex.norm_polarCoord_symm,
          abs_of_pos hq'.1.1, ← ENNReal.ofReal_mul hq'.1.1.le,
          show q.1 * q.1 ^ (-s.re * p) = q.1 ^ (-s.re * p + 1) by
            rw [Real.rpow_add hq'.1.1, Real.rpow_one, mul_comm]]
      · rw [indicator_of_notMem hmem,
          indicator_of_notMem (mt (polarCoord_mem_ball_iff' hq).mpr hmem), smul_eq_mul, mul_zero]
    have hsub2 : Ioo (0 : ℝ) 2 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
      Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hset,
      setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_left.mpr hsub2,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hm : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-s.re * p + 1))) :=
      ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)
    rw [lintegral_prod _ hm.aemeasurable]
    simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add,
      ← two_mul]
    have hmul_const : ∫⁻ r in Ioo (0 : ℝ) 2,
        ENNReal.ofReal (r ^ (-s.re * p + 1)) * ENNReal.ofReal (2 * Real.pi) =
        (∫⁻ r in Ioo (0 : ℝ) 2, ENNReal.ofReal (r ^ (-s.re * p + 1))) *
          ENNReal.ofReal (2 * Real.pi) :=
      lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
    rw [hmul_const]
    refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
    rw [← ofReal_integral_eq_lintegral_ofReal hrad
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ Real.rpow_nonneg hr.1.le _)]
    exact ENNReal.ofReal_lt_top
  have hdom : IntegrableOn (fun z : ℂ ↦ C * ‖1 - z‖ ^ (-s.re * p)) (ball (0 : ℂ) 1) volume :=
    hbase.const_mul C
  refine hdom.mono' (((differentiableOn_powerSubOneFun s).continuousOn.norm.rpow_const
    fun _ _ ↦ Or.inr p_pos'.le).aestronglyMeasurable isOpen_ball.measurableSet) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  have hbd := (norm_powerSubOneFun_bounds s hz).2
  have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane hz))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    ‖powerSubOneFun s z‖ ^ p
        ≤ (Real.exp (|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hbd p_pos'.le
    _ = C * ‖1 - z‖ ^ (-s.re * p) := by
          rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg h1z_pos.le _),
            ← Real.rpow_mul h1z_pos.le]

end PowerFunctions

section PowerSubOneDef

variable (p : ℝ) [Fact (1 ≤ p)]

/-- The Bergman-space element `z ↦ (1 - z) ^ (-s)` for `s.re < 2 / p`. -/
def powerSubOne (s : ℂ) (hs : s.re < 2 / p) : DiskBergmanSpace p :=
  mkOfDifferentiableOn p (powerSubOneFun s) (differentiableOn_powerSubOneFun s)
    (memLp_powerSubOneFun_of_re_lt hs)

end PowerSubOneDef

section PowerFunctionsSharpness

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional expansion of `DiskBergmanSpace.powerSubOne`. -/
theorem powerSubOne_def (s : ℂ) (hs : s.re < 2 / p) (z : ℂ) :
    powerSubOne p s hs z = (ball (0 : ℂ) 1).indicator (powerSubOneFun s) z :=
  rfl

@[simp, grind =]
theorem powerSubOne_apply_of_mem (s : ℂ) (hs : s.re < 2 / p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    powerSubOne p s hs z = (1 - z) ^ (-s) := by
  rw [powerSubOne_def, indicator_of_mem hz, powerSubOneFun_def]

/-- Outside `ball 0 1`, `powerSubOne p s hs` vanishes. -/
@[grind =]
theorem powerSubOne_apply_of_notMem (s : ℂ) (hs : s.re < 2 / p) {z : ℂ}
    (hz : z ∉ ball (0 : ℂ) 1) :
    powerSubOne p s hs z = 0 := by
  rw [powerSubOne_def, indicator_of_notMem hz]

/-- **Sharpness non-membership of power functions**: for `2 / p ≤ s.re`,
`z ↦ (1 - z) ^ (-s)` does not belong to `MemLp _ (ENNReal.ofReal p) diskAreaMeasure`. -/
theorem not_memLp_powerSubOneFun_of_le_re {s : ℂ} (hs : 2 / p ≤ s.re) :
    ¬ MemLp (powerSubOneFun s) (ENNReal.ofReal p) diskAreaMeasure := by
  intro hmem
  have hp_pos : 0 < p := p_pos' (p := p)
  have hint := hmem.integrable_norm_rpow (ofReal_p_ne_zero' (p := p)) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp_pos.le, integrable_diskAreaMeasure_iff] at hint
  set c : ℝ := Real.exp (-|s.im| * (Real.pi / 2)) ^ p
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (Real.exp_pos _) p
  have hlow_int : IntegrableOn (fun z : ℂ ↦ ‖1 - z‖ ^ (-s.re * p)) (ball (0 : ℂ) 1) volume := by
    refine (hint.const_mul c⁻¹).mono'
      (((continuous_const.sub continuous_id).norm.measurable.pow_const _).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    have hbd := (norm_powerSubOneFun_bounds s hz).1
    have h1z_pos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (slitPlane_ne_zero (one_sub_mem_slitPlane hz))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h1z_pos.le _)]
    have hpow : c * ‖1 - z‖ ^ (-s.re * p) ≤ ‖powerSubOneFun s z‖ ^ p := by
      calc
        c * ‖1 - z‖ ^ (-s.re * p)
            = (Real.exp (-|s.im| * (Real.pi / 2)) * ‖1 - z‖ ^ (-s.re)) ^ p := by
              rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg h1z_pos.le _),
                ← Real.rpow_mul h1z_pos.le]
        _ ≤ ‖powerSubOneFun s z‖ ^ p :=
              Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg h1z_pos.le _))
                hbd hp_pos.le
    calc
      ‖1 - z‖ ^ (-s.re * p) = c⁻¹ * (c * ‖1 - z‖ ^ (-s.re * p)) := by
        rw [inv_mul_cancel_left₀ hc_pos.ne']
      _ ≤ c⁻¹ * ‖powerSubOneFun s z‖ ^ p :=
        mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hc_pos.le)
  have hball1 : IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ (-s.re * p)) (ball (1 : ℂ) 1) volume := by
    have hmp : MeasurePreserving (fun w : ℂ ↦ 1 - w) volume volume :=
      Measure.measurePreserving_sub_left (volume : Measure ℂ) (1 : ℂ)
    have hemb : MeasurableEmbedding (fun w : ℂ ↦ 1 - w) :=
      (Homeomorph.subLeft (1 : ℂ)).measurableEmbedding
    have hpre : (fun w : ℂ ↦ 1 - w) ⁻¹' ball (0 : ℂ) 1 = ball (1 : ℂ) 1 := by
      ext w; simp [mem_ball, dist_eq_norm, norm_sub_rev]
    rw [IntegrableOn, ← hpre]
    have hcomp := (hmp.integrableOn_comp_preimage hemb).mpr hlow_int
    exact hcomp.congr_fun (fun w _ ↦ by simp) (isOpen_ball.measurableSet.preimage hemb.measurable)
  let S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-(Real.pi / 3)) (Real.pi / 3)
  have hS_sub : S ⊆ polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self (Ioo_subset_Ioo (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]))
  have hS_maps : ∀ q ∈ S, Complex.polarCoord.symm q ∈ ball (1 : ℂ) 1 := fun q ⟨⟨hr0, hr1⟩, hθ⟩ ↦ by
    rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      ← Complex.normSq_eq_norm_sq, Complex.polarCoord_symm_apply]
    have hcos : 1 / 2 < Real.cos q.2 := by
      have habs : |q.2| < Real.pi / 3 := abs_lt.mpr hθ
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, (habs.trans (by linarith [Real.pi_pos])).le⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
    have hnormSq : Complex.normSq
        ((q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I) - 1) =
        q.1 ^ 2 - 2 * q.1 * Real.cos q.2 + 1 := by
      rw [Complex.normSq_apply]
      have hre : ((q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I) - 1).re =
          q.1 * Real.cos q.2 - 1 := by
        simp only [sub_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, one_re, mul_im,
          add_im]
        ring
      have him : ((q.1 : ℂ) * ((Real.cos q.2 : ℂ) + (Real.sin q.2 : ℂ) * Complex.I) - 1).im =
          q.1 * Real.sin q.2 := by
        simp only [sub_im, mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, one_im, mul_re,
          add_re]
        ring
      rw [hre, him]
      nlinarith [Real.sin_sq_add_cos_sq q.2]
    rw [hnormSq]
    nlinarith [mul_pos hr0 (sub_pos.mpr hr1)]
  have hfin : ∫⁻ w in ball (1 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-s.re * p)) < ∞ := by
    have hhf := hball1.hasFiniteIntegral
    rw [hasFiniteIntegral_def] at hhf
    refine (setLIntegral_congr_fun isOpen_ball.measurableSet fun w _ ↦ ?_).trans_lt hhf
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hlow_lt : ∫⁻ q in S, ENNReal.ofReal (q.1 ^ (-s.re * p + 1)) < ∞ := by
    have hle : ∫⁻ q in S, ENNReal.ofReal (q.1 ^ (-s.re * p + 1)) ≤
        ∫⁻ w in ball (1 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-s.re * p)) := by
      calc
        ∫⁻ q in S, ENNReal.ofReal (q.1 ^ (-s.re * p + 1))
            = ∫⁻ q in polarCoord.target,
                S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-s.re * p + 1))) q := by
              rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
                inter_eq_left.mpr hS_sub]
        _ ≤ ∫⁻ q in polarCoord.target,
              ENNReal.ofReal q.1 •
                (ball (1 : ℂ) 1).indicator (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ (-s.re * p)))
                  (Complex.polarCoord.symm q) := by
              refine setLIntegral_mono' polarCoord.open_target.measurableSet fun q _ ↦ ?_
              by_cases hqS : q ∈ S
              · rw [indicator_of_mem hqS, indicator_of_mem (hS_maps q hqS), smul_eq_mul,
                  Complex.norm_polarCoord_symm, abs_of_pos hqS.1.1,
                  ← ENNReal.ofReal_mul hqS.1.1.le,
                  show q.1 * q.1 ^ (-s.re * p) = q.1 ^ (-s.re * p + 1) by
                    rw [Real.rpow_add hqS.1.1, Real.rpow_one, mul_comm]]
              · rw [indicator_of_notMem hqS]; exact bot_le
        _ = ∫⁻ w in ball (1 : ℂ) 1, ENNReal.ofReal (‖w‖ ^ (-s.re * p)) := by
              rw [Complex.lintegral_comp_polarCoord_symm,
                lintegral_indicator isOpen_ball.measurableSet]
    exact hle.trans_lt hfin
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hlow_lt
  have hm : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (q.1 ^ (-s.re * p + 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)
  rw [lintegral_prod _ hm.aemeasurable] at hlow_lt
  simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add] at hlow_lt
  have hmul_const : ∫⁻ r in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (r ^ (-s.re * p + 1)) * ENNReal.ofReal (Real.pi / 3 + Real.pi / 3) =
      (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s.re * p + 1))) *
        ENNReal.ofReal (Real.pi / 3 + Real.pi / 3) :=
    lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  rw [hmul_const] at hlow_lt
  have hpi3 : ENNReal.ofReal (Real.pi / 3 + Real.pi / 3) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
  have hrad_lt : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-s.re * p + 1)) < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_mul hpi3] at hlow_lt
    exact lt_irrefl ⊤ hlow_lt
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r ^ (-s.re * p + 1)) (Ioo (0 : ℝ) 1) volume := by
    refine ⟨(measurable_id.pow_const _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    refine (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_).trans_lt hrad_lt
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrad_int
  have hge : 2 ≤ s.re * p := (div_le_iff₀ hp_pos).mp hs
  linarith

/-- Sharp membership criterion for the power function `z ↦ (1 - z) ^ (-s)` in $A^p(\mathbb{D})$:
`MemLp (powerSubOneFun s) (ENNReal.ofReal p) diskAreaMeasure ↔ s.re < 2 / p`. -/
theorem memLp_powerSubOneFun_iff (s : ℂ) :
    MemLp (powerSubOneFun s) (ENNReal.ofReal p) diskAreaMeasure ↔ s.re < 2 / p :=
  ⟨fun h ↦ lt_of_not_ge fun hge ↦ not_memLp_powerSubOneFun_of_le_re hge h,
    memLp_powerSubOneFun_of_re_lt⟩

end PowerFunctionsSharpness

end DiskBergmanSpace

end Complex
