/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import PaperLib.Analysis.Complex.AngularDerivative
import PaperLib.Analysis.Complex.InnerFunction.SchwarzReflection
import PaperLib.Dynamics.Complex.BlaschkeProduct
import PaperLib.Dynamics.Ergodic.ConservativeRecurrence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation

/-!
# Boundary Singularities and Maximal Meromorphic Extension

Theory (under standard Lean axioms) of boundary singularities and Schwarz reflection for inner
functions on the unit
disk $\mathbb{D} = B(0, 1) \subset \mathbb{C}$:

1. **Bounded harmonic arc-vanishing (`Complex.tendsto_ball_zero_of_ae_radial_zero`)**: a bounded
   harmonic function on `ball 0 1` whose radial limit vanishes almost everywhere on an open arc
   around `ξ₀ ∈ sphere 0 1` converges to `0` at `ξ₀` from within `ball 0 1`.
2. **Reflection, singularity set, and maximal extension**:
   `Complex.innerReflection`, `Complex.innerSingularitySet`, `Complex.innerMaxExtension`,
   `Complex.isClosed_innerSingularitySet`, `Complex.innerSingularitySet_subset_sphere`,
   `Complex.IsInnerFunction.mdifferentiableOn_innerMaxExtension`.
3. **Witnesses**: empty singularity set for `id`, `z ↦ z^n`, `z ↦ z^2`, Blaschke factors, and
   standard disk automorphisms, plus `Complex.atomicSingularInner`.

## Main declarations

- `Complex.tendsto_ball_zero_of_ae_radial_zero`
- `Complex.innerReflection`, `Complex.innerSingularitySet`, `Complex.innerMaxExtension`
- `Complex.isClosed_innerSingularitySet`, `Complex.innerSingularitySet_subset_sphere`,
  `Complex.IsInnerFunction.mdifferentiableOn_innerMaxExtension`
- `Complex.atomicSingularInner`, `Complex.isInnerFunction_atomicSingular`,
  `Complex.one_mem_innerSingularitySet_atomicSingular`

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric OnePoint Set Topology
open scoped ComplexConjugate Manifold OnePoint Real

namespace Complex

/-! ### Part 1: Bounded Harmonic Arc-Vanishing via Poisson Integrals -/

section PoissonArcVanishing

private lemma abs_circleAverage_le_circleAverage_abs {f : ℂ → ℝ} {c : ℂ} {R : ℝ} :
    |Real.circleAverage f c R| ≤ Real.circleAverage (fun z ↦ |f z|) c R := by
  rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  have h1 : |∫ θ in (0 : ℝ)..(2 * π), f (circleMap c R θ)| ≤
      ∫ θ in (0 : ℝ)..(2 * π), |f (circleMap c R θ)| := by
    simpa [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le :
        ‖∫ θ in (0 : ℝ)..(2 * π), f (circleMap c R θ)‖ ≤
          ∫ θ in (0 : ℝ)..(2 * π), ‖f (circleMap c R θ)‖)
  exact mul_le_mul_of_nonneg_left h1 (inv_pos.mpr Real.two_pi_pos).le

private lemma poissonKernel_zero_nonneg {w ζ : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ sphere (0 : ℂ) 1) : 0 ≤ poissonKernel 0 w ζ :=
  TauCeti.poissonKernel_nonneg (by
    rw [sub_zero, sub_zero, mem_sphere_zero_iff_norm.mp hζ]
    exact (mem_ball_zero_iff.mp hw).le)

/-- **Bounded harmonic arc-vanishing**: if `u : ℂ → ℝ` is harmonic and bounded (`|u z| ≤ M`) on
`ball 0 1`, and its radial boundary limit vanishes `unitCircleMeasure`-almost everywhere on
`ball ξ₀ δ ∩ unitCircleSet` (`ξ₀ ∈ sphere 0 1`, `δ > 0`), then `u z → 0` as `z → ξ₀` from
within `ball 0 1`. -/
theorem tendsto_ball_zero_of_ae_radial_zero {u : ℂ → ℝ} (hu : HarmonicOnNhd u (ball (0 : ℂ) 1))
    {M : ℝ} (hu_bd : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ M)
    {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ sphere (0 : ℂ) 1) {δ : ℝ} (hδ : 0 < δ)
    (hae_zero : ∀ᵐ ξ ∂unitCircleMeasure,
      ξ ∈ ball ξ₀ δ ∩ unitCircleSet →
        Tendsto (fun r : ℝ ↦ u ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 0)) :
    Tendsto u (𝓝[ball (0 : ℂ) 1] ξ₀) (𝓝 0) := by
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hM0 : 0 ≤ M := (abs_nonneg (u 0)).trans (hu_bd 0 (mem_ball_self zero_lt_one))
  let S : Set ℂ := {ξ₀}
  let T : Set ℂ := (ball ξ₀ δ)ᶜ
  have hS_closed : IsClosed S := isClosed_singleton
  have hT_closed : IsClosed T := isOpen_ball.isClosed_compl
  have hST_disj : Disjoint S T := by
    rw [Set.disjoint_singleton_left]
    exact fun h ↦ h (mem_ball_self hδ)
  obtain ⟨φ₀, hφ₀_S, hφ₀_T, hφ₀_range⟩ :=
    exists_continuous_zero_one_of_isClosed hS_closed hT_closed hST_disj
  let φ : ℂ → ℝ := fun ζ ↦ M * φ₀ ζ
  have hφ_cont : Continuous φ := continuous_const.mul φ₀.continuous
  have hφ_zero : φ ξ₀ = 0 := by
    have h0 := hφ₀_S (rfl : ξ₀ ∈ S)
    simp [φ, h0]
  have hφ_nonneg : ∀ ζ, 0 ≤ φ ζ := fun ζ ↦ mul_nonneg hM0 (hφ₀_range ζ).1
  have hφ_M : ∀ ζ, ζ ∉ ball ξ₀ δ → φ ζ = M := fun ζ hζ ↦ by
    have h1 := hφ₀_T (by simpa [T] using hζ)
    simp [φ, h1]
  have hφ_contOn : ContinuousOn φ (sphere (0 : ℂ) |1|) := by
    simpa [abs_one] using hφ_cont.continuousOn
  have hP_tend : Tendsto (TauCeti.planarPoissonIntegral φ 0 1)
      (𝓝[ball (0 : ℂ) 1] ξ₀) (𝓝 0) := by
    have ht := TauCeti.tendsto_planarPoissonIntegral (c := 0) (R := 1) hφ_contOn
      (by simpa [abs_one] using hξ₀)
    simpa [abs_one, hφ_zero] using ht
  let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hrseq_pos : ∀ n : ℕ, 0 < rseq n := fun n ↦ by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp [rseq]; linarith
  have hrseq_lt : ∀ n : ℕ, rseq n < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  have hrseq_tend : Tendsto rseq atTop (𝓝[<] (1 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
        fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Tendsto rseq atTop (𝓝 1) := by
      change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1
      (Eventually.of_forall hrseq_lt)
  have hbound : ∀ z ∈ ball (0 : ℂ) 1, |u z| ≤ TauCeti.planarPoissonIntegral φ 0 1 z := by
    intro z hz
    have hK_cont : ContinuousOn (poissonKernel 0 z) unitCircleSet :=
      TauCeti.continuousOn_poissonKernel (c := 0) (w := z) (s := unitCircleSet) fun h ↦
        (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp h)
    obtain ⟨MK, hMK⟩ := isCompact_sphere (0 : ℂ) 1 |>.exists_bound_of_continuousOn hK_cont
    have hres : unitCircleMeasure.restrict unitCircleSet = unitCircleMeasure := by
      ext s hs; rw [Measure.restrict_apply hs]
      exact measure_congr (ae_mem_unitCircleSet.mono fun x hx ↦ by simp [hx])
    have hK_meas : Measurable (poissonKernel 0 z) := by
      have : poissonKernel 0 z = fun ζ ↦ (‖ζ - 0‖ ^ 2 - ‖z - 0‖ ^ 2) / ‖ζ - 0 - (z - 0)‖ ^ 2 :=
        funext (poissonKernel_def 0 z)
      rw [this]; fun_prop
    have hlim_L : Tendsto (fun n : ℕ ↦ |u ((rseq n : ℝ) • z)|) atTop (𝓝 |u z|) := by
      have hpath : Tendsto (fun n : ℕ ↦ (rseq n : ℝ) • z) atTop (𝓝 z) := by
        have ht := (hrseq_tend.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := z))
        simpa [one_smul] using ht
      exact ((hu z hz).1.continuousAt.tendsto.comp hpath).abs
    have hlim_B : Tendsto (fun n : ℕ ↦
        ∫ ζ in ball ξ₀ δ, poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)| ∂unitCircleMeasure) atTop
        (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ ζ in ball ξ₀ δ, (0 : ℝ) ∂unitCircleMeasure := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ MK * M) ?_
        (integrable_const _) ?_ ?_
      · intro n
        have hdil_cont : ContinuousOn (fun ζ : ℂ ↦ u ((rseq n : ℝ) • ζ)) (sphere (0 : ℂ) 1) := by
          intro ζ hζ
          have hmζ : (rseq n : ℝ) • ζ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hrseq_pos n).le,
              mem_sphere_zero_iff_norm.mp hζ, mul_one]
            exact hrseq_lt n
          exact ((hu _ hmζ).1.continuousAt.comp
            (continuous_const_smul _).continuousAt).continuousWithinAt
        have hcont : ContinuousOn (fun ζ : ℂ ↦ poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)|)
            unitCircleSet :=
          hK_cont.mul hdil_cont.abs
        exact (hres ▸ hcont.aestronglyMeasurable measurableSet_unitCircleSet).restrict
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae ae_mem_unitCircleSet] with ζ _ hζ
        have hmζ : (rseq n : ℝ) • ζ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hrseq_pos n).le,
            mem_unitCircleSet_iff.mp hζ, mul_one]
          exact hrseq_lt n
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (abs_nonneg _)]
        exact mul_le_mul (hMK ζ hζ) (hu_bd _ hmζ) (abs_nonneg _)
          ((norm_nonneg _).trans (hMK ζ hζ))
      · filter_upwards [ae_restrict_mem measurableSet_ball,
          ae_restrict_of_ae ae_mem_unitCircleSet,
          ae_restrict_of_ae hae_zero] with ζ hζ_ball hζ hzero
        have ht : Tendsto (fun n : ℕ ↦ |u ((rseq n : ℝ) • ζ)|) atTop (𝓝 0) := by
          have h0 := ((hzero ⟨hζ_ball, hζ⟩).comp hrseq_tend).abs
          simpa [abs_zero, Complex.real_smul] using h0
        simpa using tendsto_const_nhds.mul ht
    have hK_M_int : Integrable (fun ζ ↦ poissonKernel 0 z ζ * M) unitCircleMeasure :=
      Integrable.of_bound (hK_meas.mul measurable_const).aestronglyMeasurable (MK * M)
        (ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
          rw [norm_mul, Real.norm_of_nonneg hM0]
          exact mul_le_mul_of_nonneg_right (hMK ζ hζ) hM0)
    have hRHS : ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * M ∂unitCircleMeasure ≤
        TauCeti.planarPoissonIntegral φ 0 1 z := by
      have hφ_int : Integrable (fun ζ ↦ poissonKernel 0 z ζ * φ ζ) unitCircleMeasure :=
        Integrable.of_bound
          ((hK_meas.mul hφ_cont.measurable).aestronglyMeasurable)
          (MK * M) (ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
            rw [norm_mul, Real.norm_of_nonneg (hφ_nonneg ζ)]
            exact mul_le_mul (hMK ζ hζ) (by
              dsimp [φ]
              exact mul_le_of_le_one_right hM0 (hφ₀_range ζ).2) (hφ_nonneg ζ)
              ((norm_nonneg _).trans (hMK ζ hζ)))
      have hP_eq : TauCeti.planarPoissonIntegral φ 0 1 z =
          ∫ ζ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure := by
        rw [TauCeti.planarPoissonIntegral_def, integral_unitCircleMeasure_eq]
        simp_rw [Real.circleAverage_def, unitCircleParam_eq_circleMap]
        rfl
      have heq_sum :
          (∫ ζ in ball ξ₀ δ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure) +
            ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure =
          ∫ ζ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure :=
        integral_add_compl measurableSet_ball hφ_int
      rw [hP_eq, ← heq_sum]
      have h1 : 0 ≤ ∫ ζ in ball ξ₀ δ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure :=
        setIntegral_nonneg_of_ae (ae_mem_unitCircleSet.mono fun ζ hζ ↦
          mul_nonneg (poissonKernel_zero_nonneg hz hζ) (hφ_nonneg ζ))
      have h2 : ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * M ∂unitCircleMeasure =
          ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * φ ζ ∂unitCircleMeasure :=
        setIntegral_congr_fun measurableSet_ball.compl fun ζ hζ ↦
          congrArg (poissonKernel 0 z ζ * ·) (hφ_M ζ hζ).symm
      linarith
    have hstep : ∀ n : ℕ, |u ((rseq n : ℝ) • z)| ≤
        (∫ ζ in ball ξ₀ δ, poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)| ∂unitCircleMeasure) +
          ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * M ∂unitCircleMeasure := fun n ↦ by
      have hharm : HarmonicOnNhd (fun w : ℂ ↦ u ((rseq n : ℝ) • w)) (closedBall (0 : ℂ) 1) := by
        have hpre : closedBall (0 : ℂ) 1 ⊆ (fun w : ℂ ↦ (rseq n : ℝ) • w) ⁻¹' ball (0 : ℂ) 1 := by
          intro w hw
          rw [mem_preimage, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hrseq_pos n).le]
          calc rseq n * ‖w‖ ≤ rseq n * 1 :=
              mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) (hrseq_pos n).le
            _ < 1 := by rw [mul_one]; exact hrseq_lt n
        exact ((TauCeti.harmonicOnNhd_comp_smul_right_iff (rseq n) (hrseq_pos n).ne').mpr hu).mono
          hpre
      have hca := hharm.circleAverage_poissonKernel_smul (by simpa using hz)
      have hle_ca : |u ((rseq n : ℝ) • z)| ≤
          Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)|) 0 1 := by
        rw [← hca]
        calc |Real.circleAverage (poissonKernel 0 z • fun w ↦ u ((rseq n : ℝ) • w)) 0 1|
            ≤ Real.circleAverage (fun ζ ↦ |poissonKernel 0 z ζ * u ((rseq n : ℝ) • ζ)|) 0 1 :=
              abs_circleAverage_le_circleAverage_abs
          _ = Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)|) 0 1 := by
              refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
              rw [abs_mul, abs_of_nonneg (poissonKernel_zero_nonneg hz (by simpa using hζ))]
      have hf_int : Integrable (fun ζ ↦ poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)|)
          unitCircleMeasure := by
        have hdil_cont : ContinuousOn (fun ζ : ℂ ↦ u ((rseq n : ℝ) • ζ)) (sphere (0 : ℂ) 1) := by
          intro ζ hζ
          have hmζ : (rseq n : ℝ) • ζ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hrseq_pos n).le,
              mem_sphere_zero_iff_norm.mp hζ, mul_one]
            exact hrseq_lt n
          exact ((hu _ hmζ).1.continuousAt.comp
            (continuous_const_smul _).continuousAt).continuousWithinAt
        have hcont : ContinuousOn (fun ζ ↦ poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)|)
            unitCircleSet := hK_cont.mul hdil_cont.abs
        exact Integrable.of_bound
          (hres ▸ hcont.aestronglyMeasurable measurableSet_unitCircleSet)
          (MK * M) (ae_mem_unitCircleSet.mono fun ζ hζ ↦ by
            have hmζ : (rseq n : ℝ) • ζ ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hrseq_pos n).le,
                mem_unitCircleSet_iff.mp hζ, mul_one]
              exact hrseq_lt n
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (abs_nonneg _)]
            exact mul_le_mul (hMK ζ hζ) (hu_bd _ hmζ) (abs_nonneg _)
              ((norm_nonneg _).trans (hMK ζ hζ)))
      have heq_ca : Real.circleAverage (fun ζ ↦ poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)|) 0 1 =
          ∫ ζ, poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)| ∂unitCircleMeasure := by
        rw [integral_unitCircleMeasure_eq, Real.circleAverage_def]
        simp_rw [unitCircleParam_eq_circleMap]
      have heq_sum :
          (∫ ζ in ball ξ₀ δ, poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)| ∂unitCircleMeasure) +
            ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)| ∂unitCircleMeasure =
          ∫ ζ, poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)| ∂unitCircleMeasure :=
        integral_add_compl measurableSet_ball hf_int
      rw [heq_ca, ← heq_sum] at hle_ca
      have hc_le :
          ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)| ∂unitCircleMeasure ≤
          ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * M ∂unitCircleMeasure := by
        refine setIntegral_mono_ae_restrict hf_int.integrableOn hK_M_int.integrableOn ?_
        exact (ae_restrict_of_ae ae_mem_unitCircleSet).mono fun ζ hζ ↦ by
          have hmζ : (rseq n : ℝ) • ζ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hrseq_pos n).le,
              mem_unitCircleSet_iff.mp hζ, mul_one]
            exact hrseq_lt n
          exact mul_le_mul_of_nonneg_left (hu_bd _ hmζ) (poissonKernel_zero_nonneg hz hζ)
      linarith
    have hlim_sum : Tendsto (fun n : ℕ ↦
        (∫ ζ in ball ξ₀ δ, poissonKernel 0 z ζ * |u ((rseq n : ℝ) • ζ)| ∂unitCircleMeasure) +
          ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * M ∂unitCircleMeasure)
        atTop (𝓝 (0 + ∫ ζ in (ball ξ₀ δ)ᶜ, poissonKernel 0 z ζ * M ∂unitCircleMeasure)) :=
      hlim_B.add tendsto_const_nhds
    have hle_int := le_of_tendsto_of_tendsto' hlim_L hlim_sum hstep
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hP_tend.neg) hP_tend
    (eventually_nhdsWithin_of_forall fun z hz ↦ neg_le_of_abs_le (hbound z hz))
    (eventually_nhdsWithin_of_forall fun z hz ↦ le_of_abs_le (hbound z hz))

end PoissonArcVanishing

/-! ### Part 2: Circle Reflection, Boundary Singularity Set, and Maximal Extension -/

section ReflectionAndSingularitySet

private lemma mem_onePointDisk_iff {z : ℂ} :
    (z : OnePoint ℂ) ∈ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) ↔ z ∈ ball (0 : ℂ) 1 :=
  OnePoint.coe_injective.mem_set_image

private lemma mem_onePointCircle_iff {z : ℂ} :
    (z : OnePoint ℂ) ∈ (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) ↔ z ∈ sphere (0 : ℂ) 1 :=
  OnePoint.coe_injective.mem_set_image

private lemma mem_onePointClosedDisk_iff {z : ℂ} :
    (z : OnePoint ℂ) ∈ (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) ↔
      z ∈ closedBall (0 : ℂ) 1 :=
  OnePoint.coe_injective.mem_set_image

private lemma infty_notMem_closedDisk :
    (∞ : OnePoint ℂ) ∉ (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) := by
  rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz

private lemma isOpen_onePointDisk : IsOpen (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) :=
  OnePoint.isOpen_image_coe.mpr isOpen_ball

private lemma isClosed_onePointClosedDisk :
    IsClosed (((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1) :=
  (isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe |>.isClosed

private lemma isOpen_onePointExtDisk :
    IsOpen ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) :=
  isClosed_onePointClosedDisk.isOpen_compl

private lemma mem_onePointExtDisk_iff_coe {z : ℂ} :
    (z : OnePoint ℂ) ∈ ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) ↔ 1 < ‖z‖ := by
  simp

/-- **Circle-reflection extension** of `g : ℂ → ℂ` to `OnePoint ℂ`, sending `x` to
`1 / conj (g (1 / conj x))` (with `0 ↔ ∞` via `OnePoint.invChart.symm`). On the exterior disk
`(((↑) '' closedBall 0 1)ᶜ)`, whenever `g` is holomorphic on `ball 0 1`, `innerReflection g` is
holomorphic into `OnePoint ℂ`. -/
def innerReflection (g : ℂ → ℂ) (x : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.invChart.symm (starRingEnd ℂ (g (starRingEnd ℂ (OnePoint.invChart x))))

/-- Definitional formula for `Complex.innerReflection`. -/
theorem innerReflection_def (g : ℂ → ℂ) (x : OnePoint ℂ) :
    innerReflection g x =
      OnePoint.invChart.symm (starRingEnd ℂ (g (starRingEnd ℂ (OnePoint.invChart x)))) := rfl

@[simp, grind =]
theorem innerReflection_infty (g : ℂ → ℂ) :
    innerReflection g ∞ = OnePoint.invChart.symm (starRingEnd ℂ (g 0)) := by
  simp [innerReflection_def]

@[simp, grind =]
theorem innerReflection_coe (g : ℂ → ℂ) (z : ℂ) :
    innerReflection g (z : OnePoint ℂ) =
      OnePoint.invChart.symm (starRingEnd ℂ (g (1 / starRingEnd ℂ z))) := by
  simp [innerReflection_def, map_inv₀, one_div]

private lemma differentiableOn_conj_comp_conj_open {H : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hH : DifferentiableOn ℂ H (starRingEnd ℂ ⁻¹' U)) :
    DifferentiableOn ℂ (fun w ↦ starRingEnd ℂ (H (starRingEnd ℂ w))) U := by
  intro w hw
  have hcw : starRingEnd ℂ w ∈ starRingEnd ℂ ⁻¹' U := by simpa using hw
  have hU' : IsOpen (starRingEnd ℂ ⁻¹' U) := hU.preimage Complex.continuous_conj
  have hd : HasDerivAt H (deriv H (starRingEnd ℂ w)) (starRingEnd ℂ w) :=
    (hH.differentiableAt (hU'.mem_nhds hcw)).hasDerivAt
  have hconj_at : HasDerivAt (fun u : ℂ ↦ starRingEnd ℂ (H (starRingEnd ℂ u)))
      (starRingEnd ℂ (deriv H (starRingEnd ℂ w))) w := by
    rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
    have hcomp : Tendsto (fun u : ℂ ↦ starRingEnd ℂ (slope H (starRingEnd ℂ w) (starRingEnd ℂ u)))
        (𝓝[≠] w) (𝓝 (starRingEnd ℂ (deriv H (starRingEnd ℂ w)))) := by
      refine (Complex.continuous_conj.tendsto _).comp (hd.comp ?_)
      refine tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_conj.tendsto w).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun u hu ↦ ?_⟩
      simpa [ne_eq, (starRingEnd ℂ).injective.eq_iff] using hu
    refine hcomp.congr' (eventually_nhdsWithin_of_forall fun u _ ↦ ?_)
    simp [slope_def_field, map_div₀, map_sub]
  exact hconj_at.differentiableAt.differentiableWithinAt

/-- Whenever `g` is holomorphic on `ball 0 1`, `innerReflection g` is `MDifferentiableOn` on the
exterior disk `(((↑) : ℂ → OnePoint ℂ) '' closedBall 0 1)ᶜ`. -/
theorem mdifferentiableOn_innerReflection {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (innerReflection g)
      ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) := by
  intro x hx
  have hx0 : x ∈ (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source := by
    rw [OnePoint.invChart_source]
    intro h0
    apply hx
    rw [mem_singleton_iff.mp h0]
    exact ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  have hpre : starRingEnd ℂ ⁻¹' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 := by
    ext z; simp
  have hinv_diff : DifferentiableOn ℂ (fun w ↦ starRingEnd ℂ (g (starRingEnd ℂ w)))
      (ball (0 : ℂ) 1) :=
    differentiableOn_conj_comp_conj_open isOpen_ball (hpre.symm ▸ hg)
  have hchart_mem : OnePoint.invChart x ∈ ball (0 : ℂ) 1 := by
    induction x using OnePoint.rec with
    | infty => simp [mem_ball_self zero_lt_one]
    | coe z =>
      have hz1 : 1 < ‖z‖ := by
        simpa [mem_onePointClosedDisk_iff] using hx
      simpa [mem_ball_zero_iff, norm_inv] using inv_lt_one_of_one_lt₀ hz1
  have hmd_chart : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun x ↦ starRingEnd ℂ (g (starRingEnd ℂ (OnePoint.invChart x)))) x := by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w ↦ starRingEnd ℂ (g (starRingEnd ℂ w))) (OnePoint.invChart x) :=
      (hinv_diff.differentiableAt (isOpen_ball.mem_nhds hchart_mem)).mdifferentiableAt
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart : OnePoint ℂ → ℂ) x :=
      mdifferentiableAt_atlas (Or.inr rfl) hx0
    exact h1.comp x h2
  have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.invChart.symm : ℂ → OnePoint ℂ)
      (starRingEnd ℂ (g (starRingEnd ℂ (OnePoint.invChart x)))) :=
    (OnePoint.contMDiff_invChart_symm _).mdifferentiableAt (by simp)
  exact (hsymm.comp x hmd_chart).mdifferentiableWithinAt

/-- The **boundary singularity set** `innerSingularitySet g ⊆ OnePoint ℂ` of a holomorphic
self-map `g : ℂ → ℂ` of `ball 0 1`: points `x ∈ (↑) '' sphere 0 1` to no neighborhood of which
`g` admits a holomorphic extension into `OnePoint ℂ`. -/
def innerSingularitySet (g : ℂ → ℂ) : Set (OnePoint ℂ) :=
  {x : OnePoint ℂ | x ∈ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 ∧
    ¬ ∃ V : Set (OnePoint ℂ), IsOpen V ∧ x ∈ V ∧ ∃ F : OnePoint ℂ → OnePoint ℂ,
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
      EqOn F (fun y ↦ y.elim ((0 : ℂ) : OnePoint ℂ) (fun z ↦ (g z : OnePoint ℂ)))
        (V ∩ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1))}

/-- Explicit set-builder formula for `Complex.innerSingularitySet`. -/
theorem innerSingularitySet_def (g : ℂ → ℂ) :
    innerSingularitySet g =
      {x : OnePoint ℂ | x ∈ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 ∧
        ¬ ∃ V : Set (OnePoint ℂ), IsOpen V ∧ x ∈ V ∧ ∃ F : OnePoint ℂ → OnePoint ℂ,
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
          EqOn F (fun y ↦ y.elim ((0 : ℂ) : OnePoint ℂ) (fun z ↦ (g z : OnePoint ℂ)))
            (V ∩ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1))} := rfl

/-- Membership characterization for `Complex.innerSingularitySet`. -/
@[simp, grind =]
theorem mem_innerSingularitySet_iff {g : ℂ → ℂ} {x : OnePoint ℂ} :
    x ∈ innerSingularitySet g ↔
      x ∈ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 ∧
        ¬ ∃ V : Set (OnePoint ℂ), IsOpen V ∧ x ∈ V ∧ ∃ F : OnePoint ℂ → OnePoint ℂ,
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
          EqOn F (fun y ↦ y.elim ((0 : ℂ) : OnePoint ℂ) (fun z ↦ (g z : OnePoint ℂ)))
            (V ∩ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)) := Iff.rfl

/-- Every singularity of `g` lies on the unit circle `((↑) '' sphere 0 1) ⊂ OnePoint ℂ`. -/
theorem innerSingularitySet_subset_sphere (g : ℂ → ℂ) :
    innerSingularitySet g ⊆ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 :=
  fun _ hx ↦ hx.1

/-- `Complex.innerSingularitySet g` is closed in `OnePoint ℂ`. -/
theorem isClosed_innerSingularitySet (g : ℂ → ℂ) : IsClosed (innerSingularitySet g) := by
  have heq : innerSingularitySet g =
      (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) ∩
        (⋃ (V : Set (OnePoint ℂ)) (_ : IsOpen V) (_ : ∃ F : OnePoint ℂ → OnePoint ℂ,
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
          EqOn F (fun y ↦ y.elim ((0 : ℂ) : OnePoint ℂ) (fun z ↦ (g z : OnePoint ℂ)))
            (V ∩ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1))), V)ᶜ := by
    ext x
    simp only [mem_innerSingularitySet_iff, mem_inter_iff, mem_compl_iff, mem_iUnion]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h ⟨V, hV, ⟨F, hF_d, hF_e⟩, hxV⟩
      exact h ⟨V, hV, hxV, F, hF_d, hF_e⟩
    · rintro h ⟨V, hV, hxV, F, hF_d, hF_e⟩
      exact h ⟨V, hV, ⟨F, hF_d, hF_e⟩, hxV⟩
  rw [heq]
  have hS : IsClosed (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) :=
    (isCompact_sphere (0 : ℂ) 1).image OnePoint.continuous_coe |>.isClosed
  refine hS.inter (IsOpen.isClosed_compl ?_)
  exact isOpen_iUnion fun V ↦ isOpen_iUnion fun hV ↦ isOpen_iUnion fun _ ↦ hV

private lemma notMem_innerSingularitySet_of_differentiableOn_open {g G : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) {ξ : ℂ} (hξU : ξ ∈ U)
    (hG : DifferentiableOn ℂ G U) (hEq : EqOn G g (U ∩ ball (0 : ℂ) 1)) :
    (ξ : OnePoint ℂ) ∉ innerSingularitySet g := by
  intro hx
  apply hx.2
  refine ⟨((↑) : ℂ → OnePoint ℂ) '' U, OnePoint.isOpen_image_coe.mpr hU, ⟨ξ, hξU, rfl⟩,
    fun y ↦ (G (OnePoint.affineChart y) : OnePoint ℂ), ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hmd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (OnePoint.affineChart (z : OnePoint ℂ)) := by
      simpa using (hG.differentiableAt (hU.mem_nhds hz)).mdifferentiableAt
    have ha : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart : OnePoint ℂ → ℂ)
        (z : OnePoint ℂ) :=
      mdifferentiableAt_atlas (Or.inl rfl) (by
        rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z)
    exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr
      (hmd.comp (z : OnePoint ℂ) ha)).mdifferentiableWithinAt
  · rintro _ ⟨⟨z, hz, rfl⟩, ⟨w, hw, hzw⟩⟩
    obtain rfl := OnePoint.coe_injective hzw
    simpa using congrArg ((↑) : ℂ → OnePoint ℂ) (hEq ⟨hz, hw⟩)

/-- For `ξ ∈ sphere 0 1` with a holomorphic extension `G : ℂ → ℂ` of `g` on `ball ξ r` (`r > 0`),
`(ξ : OnePoint ℂ) ∉ innerSingularitySet g`. -/
theorem coe_notMem_innerSingularitySet_of_differentiableOn {g G : ℂ → ℂ} {ξ : ℂ}
    (_hξ : ξ ∈ sphere (0 : ℂ) 1) {r : ℝ} (hr : 0 < r) (hG : DifferentiableOn ℂ G (ball ξ r))
    (hEq : EqOn G g (ball ξ r ∩ ball (0 : ℂ) 1)) :
    (ξ : OnePoint ℂ) ∉ innerSingularitySet g :=
  notMem_innerSingularitySet_of_differentiableOn_open isOpen_ball (mem_ball_self hr) hG hEq

/-- Conversely, if `(ξ : OnePoint ℂ) ∉ innerSingularitySet g` for `ξ ∈ sphere 0 1`, and `g` maps
`ball 0 1` into `ball 0 1`, then `g` extends holomorphically to a complex disk `ball ξ r`
(`r > 0`). -/
theorem exists_differentiableOn_ball_of_notMem_innerSingularitySet {g : ℂ → ℂ}
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1)
    (hx : (ξ : OnePoint ℂ) ∉ innerSingularitySet g) :
    ∃ r > 0, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball ξ r) ∧ EqOn G g (ball ξ r ∩ ball (0 : ℂ) 1) := by
  have hmem : (ξ : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1 :=
    ⟨ξ, hξ, rfl⟩
  have hex : ∃ V : Set (OnePoint ℂ), IsOpen V ∧ (ξ : OnePoint ℂ) ∈ V ∧
      ∃ F : OnePoint ℂ → OnePoint ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
      EqOn F (fun y ↦ y.elim ((0 : ℂ) : OnePoint ℂ) (fun z ↦ (g z : OnePoint ℂ)))
        (V ∩ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)) := by
    by_contra hno
    exact hx ⟨hmem, hno⟩
  obtain ⟨V, hV_open, hξV, F, hF_diff, hF_eq⟩ := hex
  have hF_ξ_ne : F (ξ : OnePoint ℂ) ≠ ∞ := by
    intro hinf
    have hF_cont : ContinuousAt F (ξ : OnePoint ℂ) :=
      ((hF_diff (ξ : OnePoint ℂ) hξV).mdifferentiableAt
        (hV_open.mem_nhds hξV)).continuousAt
    have hnhds_infty : ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) ∈ 𝓝 (∞ : OnePoint ℂ) :=
      isOpen_onePointExtDisk.mem_nhds infty_notMem_closedDisk
    have hev : ∀ᶠ y in 𝓝 (ξ : OnePoint ℂ),
        F y ∈ ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) :=
      hF_cont.tendsto.eventually (by rw [hinf]; exact hnhds_infty)
    have hcoe_ev : ∀ᶠ z : ℂ in 𝓝 ξ, (z : OnePoint ℂ) ∈ V ∧
        F (z : OnePoint ℂ) ∈ ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) :=
      (OnePoint.continuous_coe.continuousAt.tendsto (x := ξ)).eventually
        (Filter.inter_mem (hV_open.mem_nhds hξV) hev)
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp hcoe_ev
    set ε : ℝ := min (1 / 2) (r₁ / 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hr₁)
    have hε_lt : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set z : ℂ := ((1 - ε : ℝ) : ℂ) * ξ
    have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hε_lt.le),
        hξ_norm, mul_one]
      linarith
    have hz_dist : dist z ξ < r₁ := by
      rw [dist_eq_norm, show z - ξ = ((-ε : ℝ) : ℂ) * ξ by push_cast [z]; ring,
        norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg hε_pos.le,
        hξ_norm, mul_one]
      exact (min_le_right _ _).trans_lt (half_lt_self hr₁)
    have ⟨hzV, hz_ext⟩ := hr₁_sub hz_dist
    have hgz : F (z : OnePoint ℂ) = (g z : OnePoint ℂ) :=
      hF_eq ⟨hzV, ⟨z, hz_ball, rfl⟩⟩
    rw [hgz] at hz_ext
    exact hz_ext ⟨g z, ball_subset_closedBall (hmaps hz_ball), rfl⟩
  have hF_cont : ContinuousAt F (ξ : OnePoint ℂ) :=
    ((hF_diff (ξ : OnePoint ℂ) hξV).mdifferentiableAt (hV_open.mem_nhds hξV)).continuousAt
  have hcoe_ev : ∀ᶠ z : ℂ in 𝓝 ξ, (z : OnePoint ℂ) ∈ V ∧ F (z : OnePoint ℂ) ≠ ∞ :=
    (OnePoint.continuous_coe.continuousAt.tendsto (x := ξ)).eventually
      (Filter.inter_mem (hV_open.mem_nhds hξV)
        (hF_cont.tendsto.eventually (OnePoint.isClosed_infty.isOpen_compl.mem_nhds hF_ξ_ne)))
  obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff.mp hcoe_ev
  refine ⟨r, hr, fun z ↦ OnePoint.affineChart (F (z : OnePoint ℂ)), ?_, ?_⟩
  · intro z hz
    have hzd : dist z ξ < r := mem_ball.mp hz
    have ⟨hzV, hz_ne⟩ := hr_sub hzd
    have hF_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (z : OnePoint ℂ) :=
      (hF_diff (z : OnePoint ℂ) hzV).mdifferentiableAt (hV_open.mem_nhds hzV)
    have hcoe_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((↑) : ℂ → OnePoint ℂ) z :=
      (OnePoint.contMDiff_coe z).mdifferentiableAt (by simp)
    have ha_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart : OnePoint ℂ → ℂ)
        (F (z : OnePoint ℂ)) :=
      mdifferentiableAt_atlas (Or.inl rfl) (by rw [OnePoint.affineChart_source]; exact hz_ne)
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun w : ℂ ↦ OnePoint.affineChart (F (w : OnePoint ℂ))) z :=
      ha_at.comp z (hF_at.comp z hcoe_at)
    exact hcomp.differentiableAt.differentiableWithinAt
  · intro z ⟨hzr, hz_ball⟩
    have ⟨hzV, _⟩ := hr_sub (mem_ball.mp hzr)
    have hgz := hF_eq ⟨hzV, ⟨z, hz_ball, rfl⟩⟩
    dsimp only
    rw [hgz]
    simp

/-- **Maximal meromorphic extension** `innerMaxExtension g : OnePoint ℂ → OnePoint ℂ` of a
holomorphic self-map `g : ℂ → ℂ` of `ball 0 1`: equals `(g z : OnePoint ℂ)` on `ball 0 1`,
`innerReflection g x` on `(((↑) '' closedBall 0 1)ᶜ)`, a local holomorphic extension at each
nonsingular circle point `x ∈ ((↑) '' sphere 0 1) \ innerSingularitySet g`, and `(0 : ℂ)` on
`innerSingularitySet g`. -/
def innerMaxExtension (g : ℂ → ℂ) (x : OnePoint ℂ) : OnePoint ℂ :=
  by
    classical
    exact if x ∈ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) then
      (g (OnePoint.affineChart x) : OnePoint ℂ)
    else if x ∈ ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) then innerReflection g x
    else if h : x ∈ (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) \ innerSingularitySet g then
      let hex : ∃ V : Set (OnePoint ℂ), IsOpen V ∧ x ∈ V ∧ ∃ F : OnePoint ℂ → OnePoint ℂ,
          MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
          EqOn F (fun y ↦ y.elim ((0 : ℂ) : OnePoint ℂ) (fun z ↦ (g z : OnePoint ℂ)))
            (V ∩ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)) := by
        by_contra hno
        exact h.2 ⟨h.1, hno⟩
      hex.choose_spec.2.2.choose x
    else ((0 : ℂ) : OnePoint ℂ)

theorem innerMaxExtension_def (g : ℂ → ℂ) (x : OnePoint ℂ) :
    innerMaxExtension g x = by
      classical
      exact if x ∈ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) then
        (g (OnePoint.affineChart x) : OnePoint ℂ)
      else if x ∈ ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) then innerReflection g x
      else if h : x ∈ (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) \ innerSingularitySet g then
        let hex : ∃ V : Set (OnePoint ℂ), IsOpen V ∧ x ∈ V ∧ ∃ F : OnePoint ℂ → OnePoint ℂ,
            MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
            EqOn F (fun y ↦ y.elim ((0 : ℂ) : OnePoint ℂ) (fun z ↦ (g z : OnePoint ℂ)))
              (V ∩ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)) := by
          by_contra hno
          exact h.2 ⟨h.1, hno⟩
        hex.choose_spec.2.2.choose x
      else ((0 : ℂ) : OnePoint ℂ) := rfl

@[simp, grind =]
theorem innerMaxExtension_coe_of_mem_ball (g : ℂ → ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    innerMaxExtension g (z : OnePoint ℂ) = (g z : OnePoint ℂ) := by
  classical
  have hmem : (z : OnePoint ℂ) ∈ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) :=
    mem_onePointDisk_iff.mpr hz
  simp [innerMaxExtension_def, hmem]

@[simp, grind =]
theorem innerMaxExtension_of_notMem_closedBall (g : ℂ → ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    innerMaxExtension g (z : OnePoint ℂ) = innerReflection g (z : OnePoint ℂ) := by
  classical
  have hnot : (z : OnePoint ℂ) ∉ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
    rw [mem_onePointDisk_iff, mem_ball_zero_iff]; linarith
  have hext : (z : OnePoint ℂ) ∈ ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) :=
    mem_onePointExtDisk_iff_coe.mpr hz
  simp [innerMaxExtension_def, hnot, hext]

@[simp, grind =]
theorem innerMaxExtension_infty (g : ℂ → ℂ) :
    innerMaxExtension g ∞ = innerReflection g ∞ := by
  classical
  have hnot : (∞ : OnePoint ℂ) ∉ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  simp [innerMaxExtension_def, hnot]

private lemma norm_eq_one_on_sphere_of_differentiableOn_ball {g G : ℂ → ℂ}
    (hae : ∀ᵐ ξ ∂unitCircleMeasure, ∃ w ∈ unitCircleSet,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w))
    {ξ : ℂ} {r : ℝ}
    (hG : DifferentiableOn ℂ G (ball ξ r))
    (hEq : EqOn G g (ball ξ r ∩ ball (0 : ℂ) 1)) :
    ∀ ζ ∈ ball ξ r ∩ sphere (0 : ℂ) 1, ‖G ζ‖ = 1 := by
  intro ζ ⟨hζr, hζs⟩
  have hdens : ∀ ε > 0, ∃ η ∈ ball ζ ε, ‖G η‖ = 1 := by
    intro ε hε
    let ρ : ℝ := min ε (r - dist ζ ξ)
    have hρ : 0 < ρ := lt_min hε (sub_pos.mpr (mem_ball.mp hζr))
    have hpos : 0 < unitCircleMeasure (ball ζ ρ) :=
      unitCircleMeasure_ball_pos (by simpa [unitCircleSet_def] using hζs) hρ
    have hzero : unitCircleMeasure {η : ℂ | ¬ (∃ w ∈ unitCircleSet,
        Tendsto (fun t : ℝ ↦ g ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w))} = 0 :=
      ae_iff.mp hae
    have hne : (ball ζ ρ ∩ unitCircleSet ∩ {η : ℂ | ∃ w ∈ unitCircleSet,
        Tendsto (fun t : ℝ ↦ g ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w)}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : ball ζ ρ ⊆ unitCircleSetᶜ ∪ {η : ℂ | ¬ (∃ w ∈ unitCircleSet,
          Tendsto (fun t : ℝ ↦ g ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w))} := by
        intro η hη
        by_cases hηs : η ∈ unitCircleSet
        · right; intro hex
          have hmem : η ∈ ball ζ ρ ∩ unitCircleSet ∩ {η : ℂ | ∃ w ∈ unitCircleSet,
              Tendsto (fun t : ℝ ↦ g ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w)} :=
            ⟨⟨hη, hηs⟩, hex⟩
          rw [hempty] at hmem; exact hmem
        · exact Or.inl hηs
      have hnull1 : unitCircleMeasure unitCircleSetᶜ = 0 := ae_iff.mp ae_mem_unitCircleSet
      have hle := (measure_mono (μ := unitCircleMeasure) hsub).trans (measure_union_le _ _)
      rw [hnull1, hzero, zero_add] at hle
      exact hpos.ne' (le_antisymm hle bot_le)
    obtain ⟨η, ⟨hη_ball, hηs⟩, ⟨w, hw_mem, hw⟩⟩ := hne
    have hηr : η ∈ ball ξ r := by
      have h1 : dist η ζ < r - dist ζ ξ := (mem_ball.mp hη_ball).trans_le (min_le_right _ _)
      have h2 := dist_triangle η ζ ξ
      rw [mem_ball]; linarith
    have hη_ε : η ∈ ball ζ ε := (mem_ball.mp hη_ball).trans_le (min_le_left _ _)
    have hG_at : ContinuousAt G η :=
      hG.continuousOn.continuousAt (isOpen_ball.mem_nhds hηr)
    have hpath : Tendsto (fun t : ℝ ↦ (t : ℂ) * η) (𝓝[<] (1 : ℝ)) (𝓝 η) := by
      have hc : Continuous fun t : ℝ ↦ (t : ℂ) * η := by fun_prop
      exact (hc.tendsto' 1 η (by simp)).mono_left nhdsWithin_le_nhds
    have hG_rad : Tendsto (fun t : ℝ ↦ G ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 (G η)) :=
      hG_at.tendsto.comp hpath
    have hg_rad : Tendsto (fun t : ℝ ↦ G ((t : ℂ) * η)) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
      refine hw.congr' ?_
      have hev_r : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), (t : ℂ) * η ∈ ball ξ r :=
        hpath.eventually (isOpen_ball.mem_nhds hηr)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hev_r] with t ht htr
      have ht_ball : (t : ℂ) * η ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1.le,
          mem_unitCircleSet_iff.mp hηs, mul_one]
        exact ht.2
      exact (hEq ⟨htr, ht_ball⟩).symm
    have heq : G η = w := tendsto_nhds_unique hG_rad hg_rad
    exact ⟨η, hη_ε, by rw [heq, mem_unitCircleSet_iff.mp hw_mem]⟩
  have hG_cont : ContinuousAt G ζ := hG.continuousOn.continuousAt (isOpen_ball.mem_nhds hζr)
  have hnorm_cont : ContinuousAt (fun z ↦ ‖G z‖) ζ := hG_cont.norm
  by_contra hne
  have hpos : 0 < |‖G ζ‖ - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.continuousAt_iff.mp hnorm_cont (|‖G ζ‖ - 1| / 2) (half_pos hpos)
  obtain ⟨η, hη_ε, hη_norm⟩ := hdens ε hε
  have h1 := hε_sub hη_ε
  rw [Real.dist_eq, hη_norm, abs_sub_comm] at h1
  linarith

private lemma ext_refl_eqOn_of_differentiableOn {g G : ℂ → ℂ}
    (hae : ∀ᵐ ξ ∂unitCircleMeasure, ∃ w ∈ unitCircleSet,
      Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w))
    {ξ : ℂ} (hξ : ξ ∈ sphere (0 : ℂ) 1) {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (ball ξ r))
    (hEq : EqOn G g (ball ξ r ∩ ball (0 : ℂ) 1)) :
    ∃ r₁ ∈ Ioo (0 : ℝ) r,
      (∀ z ∈ ball ξ r₁, ‖z‖ < 1 → G z = g z) ∧
      (∀ z ∈ ball ξ r₁, 1 < ‖z‖ → (G z : OnePoint ℂ) = innerReflection g (z : OnePoint ℂ)) := by
  let r₀ : ℝ := min (r / 2) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr) (by norm_num)
  have hr₀_lt_r : r₀ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hr₀_lt_1 : r₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hG₀ : DifferentiableOn ℂ G (ball ξ r₀) := hG.mono (ball_subset_ball hr₀_lt_r.le)
  have hEq₀ : EqOn G g (ball ξ r₀ ∩ ball (0 : ℂ) 1) :=
    hEq.mono (inter_subset_inter_left _ (ball_subset_ball hr₀_lt_r.le))
  have hbdy : ∀ ζ ∈ ball ξ r₀ ∩ sphere (0 : ℂ) 1,
      Tendsto (fun z ↦ ‖g z‖) (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 1) := by
    intro ζ hζ
    have hcont : ContinuousAt (fun z ↦ ‖G z‖) ζ :=
      (hG₀.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ.1)).norm
    have h1 := norm_eq_one_on_sphere_of_differentiableOn_ball hae hG₀ hEq₀ ζ hζ
    have hlim : Tendsto (fun z ↦ ‖G z‖) (𝓝[ball (0 : ℂ) 1] ζ) (𝓝 1) := by
      simpa [h1] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    have hev_r : ∀ᶠ z in 𝓝[ball (0 : ℂ) 1] ζ, z ∈ ball ξ r₀ :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hζ.1)
    filter_upwards [hev_r, self_mem_nhdsWithin] with z hzr hzb
    rw [hEq₀ ⟨hzr, hzb⟩]
  obtain ⟨r', hr', F, hF_diff, hF_eq, _, hF_refl⟩ :=
    exists_holomorphic_extension_of_tendsto_norm_eq_one hξ ⟨hr₀_pos, hr₀_lt_1⟩
      (hG₀.mono inter_subset_left |>.congr fun z hz ↦ (hEq₀ hz).symm) hbdy
  have hGF : EqOn G F (ball ξ r') := by
    have hG_an : AnalyticOnNhd ℂ G (ball ξ r') :=
      (hG₀.mono (ball_subset_ball hr'.2.le)).analyticOnNhd isOpen_ball
    have hF_an : AnalyticOnNhd ℂ F (ball ξ r') := hF_diff.analyticOnNhd isOpen_ball
    have hpt : ∃ z₀ ∈ ball ξ r', z₀ ∈ ball (0 : ℂ) 1 := by
      let ε : ℝ := min (1 / 2) (r' / 2)
      have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hr'.1)
      have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have hξ_norm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
      refine ⟨((1 - ε : ℝ) : ℂ) * ξ, ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm,
          show ((1 - ε : ℝ) : ℂ) * ξ - ξ = ((-ε : ℝ) : ℂ) * ξ by push_cast; ring,
          norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg hε0.le,
          hξ_norm, mul_one]
        exact (min_le_right _ _).trans_lt (half_lt_self hr'.1)
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hε1.le),
          hξ_norm, mul_one]
        linarith
    obtain ⟨z₀, hz₀_r', hz₀_ball⟩ := hpt
    refine hG_an.eqOn_of_preconnected_of_eventuallyEq hF_an
      (convex_ball ξ r').isPreconnected hz₀_r' ?_
    have hopen : IsOpen (ball ξ r' ∩ ball (0 : ℂ) 1) := isOpen_ball.inter isOpen_ball
    filter_upwards [hopen.mem_nhds ⟨hz₀_r', hz₀_ball⟩] with z hz
    rw [hEq₀ ⟨ball_subset_ball hr'.2.le hz.1, hz.2⟩, hF_eq hz]
  have hG_ξ_norm : ‖G ξ‖ = 1 := norm_eq_one_on_sphere_of_differentiableOn_ball hae hG₀ hEq₀ ξ
    ⟨mem_ball_self hr₀_pos, hξ⟩
  have hG_cont : ContinuousAt G ξ :=
    hG₀.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos))
  have hG_ne0 : G ξ ≠ 0 := norm_ne_zero_iff.mp (by rw [hG_ξ_norm]; exact one_ne_zero)
  let invc : ℂ → ℂ := fun z ↦ 1 / starRingEnd ℂ z
  have hinv_cont : ContinuousAt invc ξ := by
    have hξ0 : starRingEnd ℂ ξ ≠ 0 := star_ne_zero.mpr (norm_ne_zero_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp hξ]; exact one_ne_zero))
    exact continuousAt_const.div Complex.continuous_conj.continuousAt hξ0
  have hinv_ξ : invc ξ = ξ := by
    dsimp [invc]; rw [one_div]
    have hmul : starRingEnd ℂ ξ * ξ = 1 := by
      rw [Complex.conj_mul', mem_sphere_zero_iff_norm.mp hξ]; norm_num
    exact (eq_inv_of_mul_eq_one_right hmul).symm
  have hG_inv_cont : ContinuousAt (fun z : ℂ ↦ G (invc z)) ξ :=
    (show ContinuousAt G (invc ξ) by rw [hinv_ξ]; exact hG_cont).comp hinv_cont
  have hev_nz : ∀ᶠ z in 𝓝 ξ,
      G (invc z) ≠ 0 ∧ invc z ∈ ball ξ r₀ ∧ z ∈ ball ξ r' :=
    (hG_inv_cont.eventually_ne (by rw [hinv_ξ]; exact hG_ne0)).and
      ((hinv_cont.tendsto.eventually (by
        rw [hinv_ξ]; exact isOpen_ball.mem_nhds (mem_ball_self hr₀_pos))).and
        (isOpen_ball.mem_nhds (mem_ball_self hr'.1)))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp hev_nz
  let r'' : ℝ := min r₁ (r' / 2)
  have hr''_pos : 0 < r'' := lt_min hr₁ (half_pos hr'.1)
  have hr''_lt : r'' < r' := (min_le_right _ _).trans_lt (half_lt_self hr'.1)
  refine ⟨r'', ⟨hr''_pos, hr''_lt.trans (hr'.2.trans hr₀_lt_r)⟩, ?_, ?_⟩
  · intro z hz hz1
    exact hEq ⟨ball_subset_ball (hr''_lt.le.trans (hr'.2.le.trans hr₀_lt_r.le)) hz,
      mem_ball_zero_iff.mpr hz1⟩
  · intro z hz hz1
    have hzd : dist z ξ < r₁ := (mem_ball.mp hz).trans_le (min_le_left _ _)
    obtain ⟨hGnz, hinv_r₀, hzr'⟩ := hr₁_sub hzd
    have hinv_ball : 1 / starRingEnd ℂ z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, one_div, norm_inv, Complex.norm_conj]
      exact inv_lt_one_of_one_lt₀ hz1
    have hnz : g (1 / starRingEnd ℂ z) ≠ 0 := by
      rwa [← hEq₀ ⟨hinv_r₀, hinv_ball⟩]
    have hstar_ne : starRingEnd ℂ (g (1 / starRingEnd ℂ z)) ≠ 0 := star_ne_zero.mpr hnz
    rw [hGF hzr', hF_refl z hzr' hz1, innerReflection_coe,
      OnePoint.invChart_symm_of_ne_zero hstar_ne, inv_eq_one_div]

/-- For any inner function `g`, its maximal meromorphic extension `innerMaxExtension g` is
`MDifferentiableOn` the complement `(innerSingularitySet g)ᶜ ⊆ OnePoint ℂ`. -/
theorem IsInnerFunction.mdifferentiableOn_innerMaxExtension {g : ℂ → ℂ} (hg : IsInnerFunction g) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (innerMaxExtension g) (innerSingularitySet g)ᶜ := by
  intro x hx
  by_cases hdisk : x ∈ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)
  · obtain ⟨z, hz, rfl⟩ := hdisk
    have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart : OnePoint ℂ → ℂ)
        (z : OnePoint ℂ) :=
      mdifferentiableAt_atlas (Or.inl rfl) (by
        rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty z)
    have hloc : innerMaxExtension g =ᶠ[𝓝 (z : OnePoint ℂ)]
        fun y ↦ (g (OnePoint.affineChart y) : OnePoint ℂ) := by
      filter_upwards [isOpen_onePointDisk.mem_nhds (mem_onePointDisk_iff.mpr hz)] with y hy
      classical
      simp [innerMaxExtension_def, hy]
    have hg_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (OnePoint.affineChart (z : OnePoint ℂ)) := by
      simpa using (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
    exact (OnePoint.mdifferentiableAt_coe_comp_iff.mpr (hg_at.comp (z : OnePoint ℂ) haff)
      |>.congr_of_eventuallyEq hloc).mdifferentiableWithinAt
  · by_cases hext : x ∈ ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ)
    · have hloc : innerMaxExtension g =ᶠ[𝓝 x] innerReflection g := by
        filter_upwards [isOpen_onePointExtDisk.mem_nhds hext] with y hy
        classical
        have hyd : y ∉ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
          intro hyd
          obtain ⟨z, hz, rfl⟩ := hyd
          exact hy ⟨z, ball_subset_closedBall hz, rfl⟩
        simp [innerMaxExtension_def, hyd, hy]
      have hrefl : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (innerReflection g) x :=
        (mdifferentiableOn_innerReflection hg.differentiableOn x hext).mdifferentiableAt
          (isOpen_onePointExtDisk.mem_nhds hext)
      exact (hrefl.congr_of_eventuallyEq hloc).mdifferentiableWithinAt
    · have hx_circ : x ∈ (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) := by
        induction x using OnePoint.rec with
        | infty => exact absurd infty_notMem_closedDisk hext
        | coe ξ =>
          have h1 : ¬ ‖ξ‖ < 1 := fun h ↦ hdisk (mem_onePointDisk_iff.mpr (mem_ball_zero_iff.mpr h))
          have h2 : ¬ 1 < ‖ξ‖ := fun h ↦ hext (mem_onePointExtDisk_iff_coe.mpr h)
          exact mem_onePointCircle_iff.mpr (mem_sphere_zero_iff_norm.mpr (le_antisymm (not_lt.mp h2)
            (not_lt.mp h1)))
      obtain ⟨ξ, hξ, rfl⟩ := hx_circ
      obtain ⟨r, hr, G, hG_diff, hG_eq⟩ :=
        exists_differentiableOn_ball_of_notMem_innerSingularitySet hg.mapsTo hξ hx
      obtain ⟨r₁, hr₁, hG_ball, hG_refl⟩ :=
        ext_refl_eqOn_of_differentiableOn hg.ae_radial_limit hξ hr hG_diff hG_eq
      have hloc : innerMaxExtension g =ᶠ[𝓝 (ξ : OnePoint ℂ)]
          fun y ↦ (G (OnePoint.affineChart y) : OnePoint ℂ) := by
        have hopen : IsOpen (((↑) : ℂ → OnePoint ℂ) '' ball ξ r₁) :=
          OnePoint.isOpen_image_coe.mpr isOpen_ball
        filter_upwards [hopen.mem_nhds ⟨ξ, mem_ball_self hr₁.1, rfl⟩] with y hy
        obtain ⟨z, hz, rfl⟩ := hy
        rw [OnePoint.affineChart_coe]
        rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
        · rw [innerMaxExtension_coe_of_mem_ball g (mem_ball_zero_iff.mpr hlt), hG_ball z hz hlt]
        · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq
          have hzr : z ∈ ball ξ r := ball_subset_ball hr₁.2.le hz
          have hz_not : (z : OnePoint ℂ) ∉ innerSingularitySet g :=
            notMem_innerSingularitySet_of_differentiableOn_open isOpen_ball hzr hG_diff hG_eq
          have hzd : (z : OnePoint ℂ) ∉ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1) := by
            rw [mem_onePointDisk_iff, mem_ball_zero_iff, heq]; exact lt_irrefl 1
          have hze : (z : OnePoint ℂ) ∉ ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) := by
            rw [mem_onePointExtDisk_iff_coe, heq]; exact lt_irrefl 1
          have hzc : (z : OnePoint ℂ) ∈
              (((↑) : ℂ → OnePoint ℂ) '' sphere (0 : ℂ) 1) \ innerSingularitySet g :=
            ⟨mem_onePointCircle_iff.mpr hzs, hz_not⟩
          have hex : ∃ V : Set (OnePoint ℂ), IsOpen V ∧ (z : OnePoint ℂ) ∈ V ∧
              ∃ F : OnePoint ℂ → OnePoint ℂ, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V ∧
              EqOn F (fun w ↦ w.elim ((0 : ℂ) : OnePoint ℂ) (fun u ↦ (g u : OnePoint ℂ)))
                (V ∩ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)) := by
            by_contra hno; exact hz_not ⟨mem_onePointCircle_iff.mpr hzs, hno⟩
          classical
          have him_eq : innerMaxExtension g (z : OnePoint ℂ) =
              hex.choose_spec.2.2.choose (z : OnePoint ℂ) := by
            simp only [innerMaxExtension_def, hzd, ↓reduceIte, hze, hzc, ↓reduceDIte]
          rw [him_eq]
          let V := hex.choose
          have hV_open : IsOpen V := hex.choose_spec.1
          have hzV : (z : OnePoint ℂ) ∈ V := hex.choose_spec.2.1
          let F := hex.choose_spec.2.2.choose
          have hF_diff : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F V := hex.choose_spec.2.2.choose_spec.1
          have hF_eq : EqOn F (fun w ↦ w.elim ((0 : ℂ) : OnePoint ℂ) (fun u ↦ (g u : OnePoint ℂ)))
              (V ∩ (((↑) : ℂ → OnePoint ℂ) '' ball (0 : ℂ) 1)) :=
            hex.choose_spec.2.2.choose_spec.2
          have hFz_ne : F (z : OnePoint ℂ) ≠ ∞ := by
            intro hinf
            have hF_cont : ContinuousAt F (z : OnePoint ℂ) :=
              ((hF_diff (z : OnePoint ℂ) hzV).mdifferentiableAt
                (hV_open.mem_nhds hzV)).continuousAt
            have hcoe_ev : ∀ᶠ u : ℂ in 𝓝 z,
                (u : OnePoint ℂ) ∈ V ∧
                  F (u : OnePoint ℂ) ∈ ((((↑) : ℂ → OnePoint ℂ) '' closedBall (0 : ℂ) 1)ᶜ) :=
              (OnePoint.continuous_coe.continuousAt.tendsto (x := z)).eventually
                (Filter.inter_mem (hV_open.mem_nhds hzV)
                  (hF_cont.tendsto.eventually (by
                    rw [hinf]; exact isOpen_onePointExtDisk.mem_nhds infty_notMem_closedDisk)))
            obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hcoe_ev
            set ε : ℝ := min (1 / 2) (δ / 2)
            have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ)
            have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
            set u : ℂ := ((1 - ε : ℝ) : ℂ) * z
            have hu_ball : u ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hε1.le),
                heq, mul_one]; linarith
            have hu_dist : dist u z < δ := by
              rw [dist_eq_norm, show u - z = ((-ε : ℝ) : ℂ) * z by push_cast [u]; ring,
                norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg hε0.le, heq, mul_one]
              exact (min_le_right _ _).trans_lt (half_lt_self hδ)
            have ⟨huV, hu_ext⟩ := hδ_sub hu_dist
            have hgu : F (u : OnePoint ℂ) = (g u : OnePoint ℂ) := hF_eq ⟨huV, ⟨u, hu_ball, rfl⟩⟩
            rw [hgu] at hu_ext
            exact hu_ext ⟨g u, ball_subset_closedBall (hg.mapsTo hu_ball), rfl⟩
          have hF_cont : ContinuousAt F (z : OnePoint ℂ) :=
            ((hF_diff (z : OnePoint ℂ) hzV).mdifferentiableAt (hV_open.mem_nhds hzV)).continuousAt
          have hcoe_ev : ∀ᶠ u : ℂ in 𝓝 z,
              ((u : OnePoint ℂ) ∈ V ∧ F (u : OnePoint ℂ) ≠ ∞) ∧ u ∈ ball ξ r :=
            ((OnePoint.continuous_coe.continuousAt.tendsto (x := z)).eventually
              (Filter.inter_mem (hV_open.mem_nhds hzV)
                (hF_cont.tendsto.eventually
                  (OnePoint.isClosed_infty.isOpen_compl.mem_nhds hFz_ne))))
              |>.and (isOpen_ball.mem_nhds hzr)
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hcoe_ev
          let f₁ : ℂ → ℂ := fun u ↦ OnePoint.affineChart (F (u : OnePoint ℂ))
          have hf₁_an : AnalyticOnNhd ℂ f₁ (ball z δ) := by
            refine DifferentiableOn.analyticOnNhd (fun u hu ↦ ?_) isOpen_ball
            obtain ⟨⟨huV, hu_ne⟩, _⟩ := hδ_sub (mem_ball.mp hu)
            have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (u : OnePoint ℂ) :=
              (hF_diff (u : OnePoint ℂ) huV).mdifferentiableAt (hV_open.mem_nhds huV)
            have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ((↑) : ℂ → OnePoint ℂ) u :=
              (OnePoint.contMDiff_coe u).mdifferentiableAt (by simp)
            have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart : OnePoint ℂ → ℂ)
                (F (u : OnePoint ℂ)) :=
              mdifferentiableAt_atlas (Or.inl rfl) (by
                rw [OnePoint.affineChart_source]; exact hu_ne)
            exact (h3.comp u (h1.comp u h2)).differentiableAt.differentiableWithinAt
          have hG_an_δ : AnalyticOnNhd ℂ G (ball z δ) :=
            (hG_diff.mono fun u hu ↦ (hδ_sub (mem_ball.mp hu)).2).analyticOnNhd isOpen_ball
          set ε : ℝ := min (1 / 2) (δ / 2)
          have hε0 : 0 < ε := lt_min (by norm_num) (half_pos hδ)
          have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
          set u₀ : ℂ := ((1 - ε : ℝ) : ℂ) * z
          have hu₀_ball : u₀ ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hε1.le),
              heq, mul_one]; linarith
          have hu₀_δ : u₀ ∈ ball z δ := by
            rw [mem_ball, dist_eq_norm, show u₀ - z = ((-ε : ℝ) : ℂ) * z by push_cast [u₀]; ring,
              norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg hε0.le, heq, mul_one]
            exact (min_le_right _ _).trans_lt (half_lt_self hδ)
          have hf₁_eq_G : EqOn f₁ G (ball z δ) := by
            refine hf₁_an.eqOn_of_preconnected_of_eventuallyEq hG_an_δ
              (convex_ball z δ).isPreconnected hu₀_δ ?_
            have hopen_int : IsOpen (ball z δ ∩ ball (0 : ℂ) 1) := isOpen_ball.inter isOpen_ball
            filter_upwards [hopen_int.mem_nhds ⟨hu₀_δ, hu₀_ball⟩] with u ⟨hu_δ, hu_ball⟩
            obtain ⟨⟨huV, _⟩, hu_r⟩ := hδ_sub (mem_ball.mp hu_δ)
            have hFu := hF_eq ⟨huV, ⟨u, hu_ball, rfl⟩⟩
            dsimp only [f₁]
            simp [hFu, hG_eq ⟨hu_r, hu_ball⟩]
          have hfz : f₁ z = G z := hf₁_eq_G (mem_ball_self hδ)
          obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hFz_ne
          have hGw : w = G z := by
            have := hfz
            dsimp only [f₁] at this
            rw [← hw, OnePoint.affineChart_coe] at this
            exact this
          change F (z : OnePoint ℂ) = (G z : OnePoint ℂ)
          rw [← hw, hGw]
        · rw [innerMaxExtension_of_notMem_closedBall g hgt, hG_refl z hz hgt]
      have hG_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (OnePoint.affineChart (ξ : OnePoint ℂ)) := by
        simpa using
          (hG_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))).mdifferentiableAt
      have haff : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart : OnePoint ℂ → ℂ)
          (ξ : OnePoint ℂ) :=
        mdifferentiableAt_atlas (Or.inl rfl) (by
          rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty ξ)
      exact ((OnePoint.mdifferentiableAt_coe_comp_iff.mpr (hG_at.comp (ξ : OnePoint ℂ) haff))
        |>.congr_of_eventuallyEq hloc).mdifferentiableWithinAt

end ReflectionAndSingularitySet

/-! ### Part 3: Concrete Singularity-Set Witnesses -/

section SingularityWitnesses

/-- If `g` is holomorphic on an open set containing `sphere 0 1`, then
`innerSingularitySet g = ∅`. -/
theorem innerSingularitySet_eq_empty_of_forall_differentiableOn {g : ℂ → ℂ}
    (hdiff : ∀ ξ ∈ sphere (0 : ℂ) 1, ∃ r > 0, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball ξ r) ∧ EqOn G g (ball ξ r ∩ ball (0 : ℂ) 1)) :
    innerSingularitySet g = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ξ, hξ, rfl⟩ := innerSingularitySet_subset_sphere g hx
  obtain ⟨r, hr, G, hG_diff, hG_eq⟩ := hdiff ξ hξ
  exact coe_notMem_innerSingularitySet_of_differentiableOn hξ hr hG_diff hG_eq hx

/-- If `g` is holomorphic on `ℂ` (or on an open set containing `closedBall 0 1`), then
`innerSingularitySet g = ∅`. -/
theorem innerSingularitySet_eq_empty_of_differentiableOn {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsub : sphere (0 : ℂ) 1 ⊆ U) (hg : DifferentiableOn ℂ g U) :
    innerSingularitySet g = ∅ :=
  innerSingularitySet_eq_empty_of_forall_differentiableOn fun ξ hξ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU ξ (hsub hξ)
    exact ⟨r, hr, g, hg.mono hball, fun _ _ ↦ rfl⟩

/-- The identity inner function has empty singularity set. -/
theorem innerSingularitySet_id : innerSingularitySet id = ∅ :=
  innerSingularitySet_eq_empty_of_differentiableOn isOpen_univ (subset_univ _)
    differentiable_id.differentiableOn

/-- Every power `z ↦ z ^ n` has empty singularity set. -/
theorem innerSingularitySet_pow (n : ℕ) : innerSingularitySet (fun z : ℂ ↦ z ^ n) = ∅ :=
  innerSingularitySet_eq_empty_of_differentiableOn isOpen_univ (subset_univ _)
    (differentiable_id.pow n).differentiableOn

/-- The squaring map `z ↦ z ^ 2` has empty singularity set. -/
theorem innerSingularitySet_sq : innerSingularitySet (fun z : ℂ ↦ z ^ 2) = ∅ :=
  innerSingularitySet_pow 2

/-- Every disk Blaschke factor `blaschkeFactor a` (`‖a‖ < 1`) has empty singularity set. -/
theorem innerSingularitySet_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    innerSingularitySet (blaschkeFactor a) = ∅ := by
  refine innerSingularitySet_eq_empty_of_differentiableOn (isOpen_setOf_conj_mul_ne_one {a})
    (fun ξ hξ ↦ closedBall_subset_setOf_conj_mul_ne_one
      (by simpa [isUnitDiscBlaschkeZeros_singleton] using ha) (sphere_subset_closedBall hξ))
    (fun z hz ↦ ?_)
  have hne : 1 - starRingEnd ℂ a * z ≠ 0 := by
    have h := hz a (Multiset.mem_singleton_self a)
    exact sub_ne_zero.mpr (Ne.symm h)
  exact ((differentiableAt_id.sub_const a).div
    ((differentiableAt_const 1).sub (differentiableAt_id.const_mul (starRingEnd ℂ a)))
    hne).differentiableWithinAt

/-- Every standard disk automorphism `z ↦ u * (z - a) / (1 - conj a * z)` (`u ∈ Circle`,
`a ∈ Complex.UnitDisc`) has empty singularity set. -/
theorem innerSingularitySet_unitDiscStandardAutomorphismFormula (u : Circle)
    (a : Complex.UnitDisc) :
    innerSingularitySet
      (fun z : ℂ ↦ (u : ℂ) * ((z - (a : ℂ)) / (1 - starRingEnd ℂ (a : ℂ) * z))) = ∅ := by
  refine innerSingularitySet_eq_empty_of_differentiableOn
    (isOpen_setOf_conj_mul_ne_one {(a : ℂ)})
    (fun ξ hξ ↦ closedBall_subset_setOf_conj_mul_ne_one
      (by simpa [isUnitDiscBlaschkeZeros_singleton] using a.norm_lt_one)
      (sphere_subset_closedBall hξ))
    (fun z hz ↦ ?_)
  have hne : 1 - starRingEnd ℂ (a : ℂ) * z ≠ 0 := by
    have h := hz (a : ℂ) (Multiset.mem_singleton_self (a : ℂ))
    exact sub_ne_zero.mpr (Ne.symm h)
  exact (((differentiableAt_id.sub_const (a : ℂ)).div
    ((differentiableAt_const 1).sub (differentiableAt_id.const_mul (starRingEnd ℂ (a : ℂ))))
    hne).const_mul (u : ℂ)).differentiableWithinAt

/-- **Atomic singular inner function** `S(z) = exp ((z + 1) / (z - 1))` on the unit disk, with a
canonical essential boundary singularity at `z = 1`. -/
def atomicSingularInner (z : ℂ) : ℂ := Complex.exp ((z + 1) / (z - 1))

/-- Definitional formula for `Complex.atomicSingularInner`. -/
theorem atomicSingularInner_def (z : ℂ) :
    atomicSingularInner z = Complex.exp ((z + 1) / (z - 1)) := rfl

private lemma re_add_one_div_sub_one (z : ℂ) :
    ((z + 1) / (z - 1)).re = (‖z‖ ^ 2 - 1) / ‖z - 1‖ ^ 2 := by
  by_cases hz : z - 1 = 0
  · have hze : z = 1 := sub_eq_zero.mp hz
    subst hze; simp
  · have hdiv : (z + 1) / (z - 1) = ((z + 1) * starRingEnd ℂ (z - 1)) / (‖z - 1‖ ^ 2 : ℝ) := by
      rw [div_eq_div_iff hz (by simp [norm_ne_zero_iff.mpr hz]),
        mul_assoc, Complex.conj_mul']
      push_cast; ring
    rw [hdiv, div_ofReal_re]
    have hexp : ((z + 1) * starRingEnd ℂ (z - 1)).re = ‖z‖ ^ 2 - 1 := by
      have h1 : (z + 1) * starRingEnd ℂ (z - 1) =
          (‖z‖ ^ 2 - 1 : ℂ) + (starRingEnd ℂ z - z) := by
        rw [map_sub, map_one]
        have hzc : z * starRingEnd ℂ z = (‖z‖ ^ 2 : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        linear_combination hzc
      have him : (starRingEnd ℂ z - z).re = 0 := by simp
      rw [h1, add_re, him, add_zero]
      simp [← Complex.ofReal_pow]
    rw [hexp]

private lemma norm_atomicSingularInner_lt_one {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖atomicSingularInner z‖ < 1 := by
  rw [atomicSingularInner_def, Complex.norm_exp, re_add_one_div_sub_one]
  have hnz : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have : ‖z‖ = 1 := by rw [h, norm_one]
    linarith [mem_ball_zero_iff.mp hz]
  have hden : 0 < ‖z - 1‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hnz)
  have hnum : ‖z‖ ^ 2 - 1 < 0 := by
    have h1 := mem_ball_zero_iff.mp hz
    nlinarith [norm_nonneg z]
  exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hnum hden)

/-- `Complex.atomicSingularInner` is an inner function on `ball 0 1`. -/
theorem isInnerFunction_atomicSingular : IsInnerFunction atomicSingularInner := by
  have hdiff : DifferentiableOn ℂ atomicSingularInner (ball (0 : ℂ) 1) := fun z hz ↦ by
    have hnz : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have : ‖z‖ = 1 := by rw [h, norm_one]
      linarith [mem_ball_zero_iff.mp hz]
    exact (((differentiableAt_id (𝕜 := ℂ)).add_const 1).div
      ((differentiableAt_id (𝕜 := ℂ)).sub_const 1) hnz).cexp.differentiableWithinAt
  have hmaps : MapsTo atomicSingularInner (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦
    mem_ball_zero_iff.mpr (norm_atomicSingularInner_lt_one hz)
  have hradial : ∀ ξ ∈ unitCircleSet \ {(1 : ℂ)},
      ∃ w ∈ unitCircleSet, Tendsto (fun r : ℝ ↦ atomicSingularInner ((r : ℂ) * ξ))
        (𝓝[<] (1 : ℝ)) (𝓝 w) := by
    rintro ξ ⟨hξ, hξ1⟩
    have hnz : ξ - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hξ1)
    have hre0 : ((ξ + 1) / (ξ - 1)).re = 0 := by
      rw [re_add_one_div_sub_one, mem_unitCircleSet_iff.mp hξ, one_pow, sub_self, zero_div]
    refine ⟨atomicSingularInner ξ, ?_, ?_⟩
    · rw [mem_unitCircleSet_iff, atomicSingularInner_def, Complex.norm_exp, hre0, Real.exp_zero]
    · have hc : ContinuousAt atomicSingularInner ξ :=
        (((differentiableAt_id (𝕜 := ℂ)).add_const 1).div
          ((differentiableAt_id (𝕜 := ℂ)).sub_const 1) hnz).cexp.continuousAt
      have hpath : Tendsto (fun r : ℝ ↦ (r : ℂ) * ξ) (𝓝[<] (1 : ℝ)) (𝓝 ξ) := by
        have hp : Continuous fun r : ℝ ↦ (r : ℂ) * ξ := by fun_prop
        exact (hp.tendsto' 1 ξ (by simp)).mono_left nhdsWithin_le_nhds
      exact hc.tendsto.comp hpath
  have hae : ∀ᵐ ξ ∂unitCircleMeasure, ∃ w ∈ unitCircleSet,
      Tendsto (fun r : ℝ ↦ atomicSingularInner ((r : ℂ) * ξ)) (𝓝[<] (1 : ℝ)) (𝓝 w) := by
    have hne1 : ∀ᵐ ξ ∂unitCircleMeasure, ξ ≠ (1 : ℂ) := by
      rw [ae_iff, show {ξ : ℂ | ¬ ξ ≠ 1} = ({1} : Set ℂ) by ext; simp]
      rw [unitCircleMeasure_def, smul_apply, smul_eq_mul,
        Measure.map_apply measurable_unitCircleParam (measurableSet_singleton 1)]
      have hsub : unitCircleParam ⁻¹' {(1 : ℂ)} ∩ Ioc (0 : ℝ) (2 * π) ⊆ {2 * π} := by
        intro θ ⟨hθ1, hθ_ioc⟩
        rw [mem_preimage, mem_singleton_iff, unitCircleParam_def, mul_comm,
          Complex.exp_eq_one_iff] at hθ1
        obtain ⟨k, hk⟩ := hθ1
        have hθk : θ = k * (2 * π) := by
          have : (θ : ℂ) = ((k : ℝ) * (2 * π) : ℝ) := by
            have := congrArg (fun z : ℂ ↦ z / I) hk
            field_simp [I_ne_zero] at this
            push_cast; simpa [mul_assoc] using this
          exact_mod_cast this
        have hk0 : (0 : ℝ) < k := by
          have := hθ_ioc.1; rw [hθk] at this; nlinarith [Real.pi_pos]
        have hk1 : (k : ℝ) ≤ 1 := by
          have := hθ_ioc.2; rw [hθk] at this; nlinarith [Real.pi_pos]
        have hki : k = 1 := by
          have hk0i : 0 < k := by exact_mod_cast hk0
          have hk1i : k ≤ 1 := by exact_mod_cast hk1
          omega
        simp [hθk, hki]
      have hvol0 : volume (unitCircleParam ⁻¹' {(1 : ℂ)} ∩ Ioc (0 : ℝ) (2 * π)) = 0 :=
        le_antisymm ((measure_mono hsub).trans_eq Real.volume_singleton) bot_le
      rw [Measure.restrict_apply (measurable_unitCircleParam (measurableSet_singleton 1)),
        hvol0, mul_zero]
    filter_upwards [ae_mem_unitCircleSet, hne1] with ξ hξ hξ1
    exact hradial ξ ⟨hξ, hξ1⟩
  exact ⟨hdiff, hmaps, hae⟩

/-- The point `1` belongs to `innerSingularitySet atomicSingularInner`. -/
theorem one_mem_innerSingularitySet_atomicSingular :
    ((1 : ℂ) : OnePoint ℂ) ∈ innerSingularitySet atomicSingularInner := by
  by_contra hnot
  obtain ⟨r, hr, G, hG_diff, hG_eq⟩ :=
    exists_differentiableOn_ball_of_notMem_innerSingularitySet
      isInnerFunction_atomicSingular.mapsTo (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1) hnot
  have hG1 : ‖G 1‖ = 1 := norm_eq_one_on_sphere_of_differentiableOn_ball
    isInnerFunction_atomicSingular.ae_radial_limit hG_diff hG_eq 1
    ⟨mem_ball_self hr, by simp⟩
  have hG_cont : ContinuousAt G 1 :=
    hG_diff.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hrad_G : Tendsto (fun t : ℝ ↦ ‖G ((t : ℂ) * 1)‖) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hpath : Tendsto (fun t : ℝ ↦ (t : ℂ) * 1) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      have hp : Continuous fun t : ℝ ↦ (t : ℂ) * 1 := by fun_prop
      exact (hp.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ ↦ ‖G ((t : ℂ) * 1)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖G 1‖) :=
      hG_cont.norm.tendsto.comp hpath
    rwa [hG1] at hlim
  have hrad_S : Tendsto (fun t : ℝ ↦ ‖atomicSingularInner ((t : ℂ) * 1)‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hev : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
        ‖atomicSingularInner ((t : ℂ) * 1)‖ = Real.exp ((t + 1) / (t - 1)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t _
      rw [mul_one, atomicSingularInner_def, Complex.norm_exp]
      congr 1
      have : ((t : ℂ) + 1) / ((t : ℂ) - 1) = (((t + 1) / (t - 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    refine Real.tendsto_exp_atBot.comp ?_
    rw [tendsto_atBot]
    intro b
    have hlt : ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (1 - ε) 1, (t + 1) / (t - 1) ≤ b := by
      let ε : ℝ := min (1 / 2) (1 / (|b| + 1))
      have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨ε, ⟨hε0, hε1⟩, fun t ht ↦ ?_⟩
      have ht_neg : t - 1 < 0 := sub_neg.mpr ht.2
      have ht_pos : 0 < t + 1 := by linarith [ht.1]
      have ht_ge : -(t - 1) < ε := by linarith [ht.1]
      have h1 : 1 ≤ t + 1 := by linarith [ht.1]
      have hle_b : -(1 / ε) ≤ b := by
        have hε_le : ε ≤ 1 / (|b| + 1) := min_le_right _ _
        have hdiv : |b| + 1 ≤ 1 / ε := by
          simpa [one_div_div] using div_le_div_of_nonneg_left zero_le_one hε0 hε_le
        linarith [neg_abs_le b]
      have hdiv_ge : 1 / ε ≤ (t + 1) / (-(t - 1)) := by
        rw [div_le_div_iff₀ hε0 (by linarith)]
        nlinarith
      have hneg_eq : (t + 1) / (t - 1) = -((t + 1) / (-(t - 1))) := by
        rw [div_neg, neg_neg]
      linarith
    obtain ⟨ε, ⟨hε0, _⟩, hε_sub⟩ := hlt
    filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1 hε0)] with t ht
    exact hε_sub t ht
  have hrad_eq : Tendsto (fun t : ℝ ↦ ‖G ((t : ℂ) * 1)‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine hrad_S.congr' ?_
    have hev_r : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), (t : ℂ) * 1 ∈ ball (1 : ℂ) r := by
      have hp : Continuous fun t : ℝ ↦ (t : ℂ) * 1 := by fun_prop
      exact ((hp.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds).eventually
        (isOpen_ball.mem_nhds (mem_ball_self hr))
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hev_r] with t ht htr
    have ht_ball : (t : ℂ) * 1 ∈ ball (0 : ℂ) 1 := by
      rw [mul_one, mem_ball_zero_iff, Complex.norm_of_nonneg ht.1.le]; exact ht.2
    rw [hG_eq ⟨htr, ht_ball⟩]
  exact one_ne_zero (tendsto_nhds_unique hrad_G hrad_eq)

end SingularityWitnesses

end Complex

