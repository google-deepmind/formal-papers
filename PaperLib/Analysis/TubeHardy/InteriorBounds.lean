/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.TubeHardy.Space
public import Mathlib.MeasureTheory.Integral.CircleAverage

import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Integral.Circle.Haar
import TauCeti.MeasureTheory.Integral.Disc
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic

/-!
# Subharmonic Area Bounds, Completeness, and Slice Continuity on Tube Hardy Spaces

This module establishes the interior pointwise estimates, completeness, and slice-integral
continuity properties of `Complex.TubeHardy p B` ($0 < p < \infty$):

1. **1D and polydisc subharmonic area bounds**:
   `Complex.norm_rpow_le_circleAverage_of_ball`, `Complex.mul_norm_rpow_le_disc_lintegral`, and
   `Complex.mul_norm_rpow_le_polydisc_lintegral`.
2. **Tube strip and shifted-octant pointwise bounds**:
   - `Complex.TubeHardy.norm_apply_le_of_box_subset` and
     `Complex.TubeHardy.norm_apply_le_of_ball_subset` (interior bound on subsets $B_0 \subseteq B$
     at positive distance $\varepsilon > 0$ from $B^c$);
   - `Complex.TubeHardy.norm_apply_le_firstOctant` and
     `Complex.TubeHardy.norm_shift_le_firstOctant` with the sharp constant $(2/\pi)^{n/p}$;
   - `Complex.TubeHardy.norm_shift_le_octantCone` for general octant cones.
3. **Completeness of `Complex.TubeHardy p B`** (`instCompleteSpace`) for every open base $B$ and
   $0 < p < \infty$, via uniform Cauchyness on compactly contained balls, `TendstoUniformlyOn`
   holomorphy, and Fatou's lemma on horizontal slices.
4. **Continuity of horizontal slice integrals** (`Complex.TubeHardy.continuousOn_tubeSliceIntegral`)
   on any open base $B$ via a subharmonic polydisc area majorant and Fubini's theorem.

## References

* Guantie Deng, Haichou Li, Tao Qian, *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for
  $0<p<1$ with Rational Approximation*, arXiv:1711.04918 (2017) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal Uniformity

namespace Complex

private lemma measurable_indicator_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [Zero Y] [MeasurableSpace Y]
    [BorelSpace Y] {s : Set X} (hs : MeasurableSet s) {g : X → Y} (hg : ContinuousOn g s) :
    Measurable (s.indicator g) := by
  classical
  have hp := hg.measurable_piecewise (continuousOn_const (c := (0 : Y))) hs
  have heq : s.piecewise g (fun _ ↦ (0 : Y)) = s.indicator g := by
    ext x; by_cases hx : x ∈ s <;> simp [hx]
  rwa [heq] at hp

/-! ### 1. Planar and Polydisc Subharmonic Area Mean-Value Inequalities -/

section SubharmonicArea

/-- **1D subharmonic circle mean-value inequality**: if `g : ℂ → ℂ` is holomorphic on
`Metric.ball c R'` (`0 < R < R'`) and `0 < p`, then
`‖g c‖ ^ p ≤ circleAverage (fun z ↦ ‖g z‖ ^ p) c R`. -/
theorem norm_rpow_le_circleAverage_of_ball {g : ℂ → ℂ} {c : ℂ} {R p : ℝ} (hR : 0 < R) (hp : 0 < p)
    {R' : ℝ} (hRR' : R < R') (hg : DifferentiableOn ℂ g (Metric.ball c R')) :
    ‖g c‖ ^ p ≤ circleAverage (fun z ↦ ‖g z‖ ^ p) c R := by
  let G : ℂ → ℂ := fun w ↦ g (c + (R : ℂ) * w)
  have hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) (R' / R)) := by
    refine hg.comp ((differentiable_const c).add
      ((differentiable_const (R : ℂ)).mul differentiable_id)).differentiableOn fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    exact (mul_lt_mul_of_pos_left hw hR).trans_eq (mul_div_cancel₀ R' hR.ne')
  have h1lt : 1 < R' / R := (one_lt_div hR).mpr hRR'
  have hsub := PolydiscHardyCore.norm_rpow_le_poissonIntegral_of_differentiableOn h1lt hG hp
    le_rfl zero_lt_one (0 : AddCircle (1 : ℝ))
  have hG0 : G (((0 : ℝ) : ℂ) * PolydiscHardyCore.circleChar 0) = g c := by simp [G]
  have hP0 : ∀ ψ : AddCircle (1 : ℝ), PolydiscHardyCore.poissonKernel 0 (0 - ψ) = 1 := fun ψ ↦ by
    simp [PolydiscHardyCore.poissonKernel_def]
  rw [hG0] at hsub
  simp only [hP0, one_mul] at hsub
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
    (fun z : ℂ ↦ ‖g z‖ ^ p) c R
  have hcongr : (∫ ψ : AddCircle (1 : ℝ), ‖G (PolydiscHardyCore.circleChar ψ)‖ ^ p
      ∂PolydiscHardyCore.unitCircleMeasure) =
      ∫ t : AddCircle (1 : ℝ), ‖g ((R : ℂ) * (AddCircle.toCircle t : ℂ) + c)‖ ^ p
        ∂AddCircle.haarAddCircle := by
    rw [PolydiscHardyCore.unitCircleMeasure_def]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [G]
    have hch : PolydiscHardyCore.circleChar t = (AddCircle.toCircle t : ℂ) := by
      rw [PolydiscHardyCore.circleChar_def, AddCircle.fourier_one]
    rw [hch, add_comm]
  exact hsub.trans_eq (hcongr.trans hhaar)

/-- **1D subharmonic disc area mean-value inequality**: if `g : ℂ → ℂ` is holomorphic on
`Metric.ball c R` (`0 < R`) and `0 < p`, then
`ENNReal.ofReal (π * R ^ 2) * ‖g c‖ₑ ^ p ≤ ∫⁻ z in Metric.ball c R, ‖g z‖ₑ ^ p`. -/
theorem mul_norm_rpow_le_disc_lintegral {g : ℂ → ℂ} {c : ℂ} {R p : ℝ} (hR : 0 < R) (hp : 0 < p)
    (hg : DifferentiableOn ℂ g (Metric.ball c R)) :
    ENNReal.ofReal (Real.pi * R ^ 2) * (‖g c‖ₑ ^ p) ≤
      ∫⁻ z in Metric.ball c R, ‖g z‖ₑ ^ p := by
  have h_rho : ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ENNReal.ofReal (Real.pi * ρ ^ 2) * (‖g c‖ₑ ^ p) ≤
        ∫⁻ z in Metric.ball c R, ‖g z‖ₑ ^ p := by
    intro ρ hρ0 hρR
    have hcont_cl : ContinuousOn (fun z : ℂ ↦ ‖g z‖ ^ p)
        {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ} := by
      refine (hg.continuousOn.mono fun z hz ↦ ?_).norm.rpow_const fun _ _ ↦ Or.inr hp.le
      rw [Metric.mem_ball, dist_eq_norm]
      exact hz.2.trans_lt hρR
    have hset_eq : {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ} = Metric.closedBall c ρ := by
      ext z; simp [Metric.mem_closedBall, dist_eq_norm]
    have hint_cb : IntegrableOn (fun z : ℂ ↦ ‖g z‖ ^ p) (Metric.closedBall c ρ) volume := by
      have hcb : ContinuousOn (fun z : ℂ ↦ ‖g z‖ ^ p) (Metric.closedBall c ρ) := by
        rwa [← hset_eq]
      exact hcb.integrableOn_compact (isCompact_closedBall c ρ)
    have hint_ann : IntegrableOn (fun z : ℂ ↦ ‖g z‖ ^ p)
        {z : ℂ | 0 ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ ρ} volume := by
      rwa [hset_eq]
    have hpolar := TauCeti.integral_annulus_eq_integral_circleMap le_rfl hρ0.le hint_ann
    rw [hset_eq] at hpolar
    have hrad_ge : Real.pi * ρ ^ 2 * ‖g c‖ ^ p ≤
        ∫ r in (0 : ℝ)..ρ, r • ∫ θ in -Real.pi..Real.pi, ‖g (circleMap c r θ)‖ ^ p := by
      have hconst_int : ∫ r in (0 : ℝ)..ρ, r * (2 * Real.pi * ‖g c‖ ^ p) =
          Real.pi * ρ ^ 2 * ‖g c‖ ^ p := by
        have h1 : (fun r : ℝ ↦ r * (2 * Real.pi * ‖g c‖ ^ p)) =
            fun r ↦ (2 * Real.pi * ‖g c‖ ^ p) * r := funext fun _ ↦ mul_comm _ _
        rw [h1, intervalIntegral.integral_const_mul, integral_id]
        ring
      rw [← hconst_int]
      have hint_lhs : IntervalIntegrable (fun r : ℝ ↦ r * (2 * Real.pi * ‖g c‖ ^ p))
          volume 0 ρ := (continuous_id.mul continuous_const).intervalIntegrable 0 ρ
      have hint_rhs : IntervalIntegrable
          (fun r : ℝ ↦ r • ∫ θ in -Real.pi..Real.pi, ‖g (circleMap c r θ)‖ ^ p) volume 0 ρ := by
        have hA := ContinuousOn.smul_integral_comp_circleMap (a := 0) (b := ρ) (z₀ := c)
          hcont_cl le_rfl
        exact (hA.mono (by rw [uIcc_of_le hρ0.le])).intervalIntegrable
      refine intervalIntegral.integral_mono_on hρ0.le hint_lhs hint_rhs fun r hr ↦ ?_
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · simp
      · have hcirc_eq : ∫ θ in -Real.pi..Real.pi, ‖g (circleMap c r θ)‖ ^ p =
            2 * Real.pi * circleAverage (fun z ↦ ‖g z‖ ^ p) c r := by
          have hper : Function.Periodic (fun θ : ℝ ↦ ‖g (circleMap c r θ)‖ ^ p) (2 * Real.pi) :=
            fun θ ↦ by simp [periodic_circleMap c r θ]
          have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
          rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
          rw [hshift, circleAverage_def, smul_eq_mul,
            ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
        rw [smul_eq_mul, hcirc_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (norm_rpow_le_circleAverage_of_ball hr_pos hp (hr.2.trans_lt hρR) hg)
            Real.two_pi_pos.le) hr_pos.le
    have hsub_cb : Metric.closedBall c ρ ⊆ Metric.ball c R := Metric.closedBall_subset_ball hρR
    calc
      ENNReal.ofReal (Real.pi * ρ ^ 2) * (‖g c‖ₑ ^ p)
          = ENNReal.ofReal (Real.pi * ρ ^ 2 * ‖g c‖ ^ p) := by
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le,
              ← ENNReal.ofReal_mul (mul_nonneg Real.pi_pos.le (sq_nonneg ρ))]
      _ ≤ ENNReal.ofReal (∫ z in Metric.closedBall c ρ, ‖g z‖ ^ p) :=
            ENNReal.ofReal_le_ofReal (hrad_ge.trans_eq hpolar.symm)
      _ = ∫⁻ z in Metric.closedBall c ρ, ‖g z‖ₑ ^ p := by
            rw [ofReal_integral_eq_lintegral_ofReal hint_cb
              (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) p)]
            exact lintegral_congr fun z ↦ by
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le]
      _ ≤ ∫⁻ z in Metric.ball c R, ‖g z‖ₑ ^ p := lintegral_mono_set hsub_cb
  by_cases hg0 : ‖g c‖ₑ ^ p = 0
  · simp [hg0]
  have htop : ‖g c‖ₑ ^ p ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hp.le eNorm_ne_top).ne
  have hlim : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (Real.pi * (R * (1 - 1 / ((n : ℝ) + 2))) ^ 2) * (‖g c‖ₑ ^ p))
      atTop (𝓝 (ENNReal.ofReal (Real.pi * R ^ 2) * (‖g c‖ₑ ^ p))) := by
    refine ENNReal.Tendsto.mul_const ?_ (Or.inr htop)
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring)
    rw [sub_zero] at h1
    have h2 : Tendsto (fun n : ℕ ↦ Real.pi * (R * (1 - 1 / ((n : ℝ) + 2))) ^ 2) atTop
        (𝓝 (Real.pi * (R * 1) ^ 2)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul h1).pow 2)
    simpa using h2
  refine le_of_tendsto hlim (Eventually.of_forall fun n ↦ h_rho _ ?_ ?_)
  · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact mul_pos hR (by linarith)
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith

/-- **Multivariate polydisc subharmonic area inequality** in `ℝ≥0∞`: if `F : (Fin n → ℂ) → ℂ` is
holomorphic on the open polydisc `Set.univ.pi (fun i ↦ Metric.ball (c i) (R i))` with `R i > 0`
and `0 < p`, then
`(∏ i, ENNReal.ofReal (π * R i ^ 2)) * ‖F c‖ₑ ^ p ≤
  ∫⁻ z in Set.univ.pi (fun i ↦ Metric.ball (c i) (R i)), ‖F z‖ₑ ^ p`. -/
theorem mul_norm_rpow_le_polydisc_lintegral {n : ℕ} {F : (Fin n → ℂ) → ℂ} {c : Fin n → ℂ}
    {R : Fin n → ℝ} {p : ℝ} (hR : ∀ i, 0 < R i) (hp : 0 < p)
    (hF : DifferentiableOn ℂ F (Set.univ.pi fun i ↦ Metric.ball (c i) (R i))) :
    (∏ i : Fin n, ENNReal.ofReal (Real.pi * R i ^ 2)) * (‖F c‖ₑ ^ p) ≤
      ∫⁻ z in Set.univ.pi (fun i ↦ Metric.ball (c i) (R i)), ‖F z‖ₑ ^ p := by
  induction n with
  | zero =>
    have hc : c = 0 := Subsingleton.elim c 0
    subst hc
    have huniv : (Set.univ.pi fun i : Fin 0 ↦ Metric.ball ((0 : Fin 0 → ℂ) i) (R i)) = Set.univ :=
      by ext z; simp
    rw [Fin.prod_univ_zero, one_mul, huniv, Measure.restrict_univ]
    have hvol1 : (volume : Measure (Fin 0 → ℂ)) Set.univ = 1 := by
      rw [MeasureTheory.volume_pi, Measure.pi_univ]
      simp
    have hconst : (fun z : Fin 0 → ℂ ↦ ‖F z‖ₑ ^ p) = fun _ ↦ ‖F 0‖ₑ ^ p :=
      funext fun z ↦ by rw [Subsingleton.elim z 0]
    rw [hconst, lintegral_const, hvol1, mul_one]
  | succ n ih =>
    let U₀ : Set ℂ := Metric.ball (c 0) (R 0)
    let U' : Set (Fin n → ℂ) := Set.univ.pi fun j ↦ Metric.ball (c j.succ) (R j.succ)
    let U : Set (Fin (n + 1) → ℂ) := Set.univ.pi fun i ↦ Metric.ball (c i) (R i)
    have hopenU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
    let G : (Fin (n + 1) → ℂ) → ℝ≥0∞ := U.indicator (fun z ↦ ‖F z‖ₑ ^ p)
    have hG_meas : Measurable G :=
      measurable_indicator_of_continuousOn hopenU.measurableSet
        (ENNReal.continuous_rpow_const.comp_continuousOn hF.continuousOn.eNorm)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    have hmp : MeasurePreserving e.symm (volume.prod volume)
        (volume : Measure (Fin (n + 1) → ℂ)) :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm
    have hlin_eq : ∫⁻ z in U, ‖F z‖ₑ ^ p =
        ∫⁻ z₀ : ℂ, ∫⁻ z' : Fin n → ℂ, G (Fin.cons z₀ z') := by
      rw [← lintegral_indicator hopenU.measurableSet,
        ← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
      have hton := MeasureTheory.lintegral_prod (μ := (volume : Measure ℂ))
        (ν := (volume : Measure (Fin n → ℂ))) (fun p : ℂ × (Fin n → ℂ) ↦ G (e.symm p))
        (hG_meas.comp e.symm.measurable).aemeasurable
      rw [hton]
      refine lintegral_congr fun z₀ ↦ lintegral_congr fun z' ↦ ?_
      simp [e, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    have hslice_bound : ∀ z₀ ∈ U₀,
        (∏ j : Fin n, ENNReal.ofReal (Real.pi * R j.succ ^ 2)) *
          (‖F (Fin.cons z₀ (Fin.tail c))‖ₑ ^ p) ≤
          ∫⁻ z' : Fin n → ℂ, G (Fin.cons z₀ z') := by
      intro z₀ hz₀
      have hcons_mem : ∀ z' ∈ U', Fin.cons z₀ z' ∈ U := fun z' hz' ↦ by
        intro i _
        refine Fin.cases hz₀ (fun j ↦ hz' j trivial) i
      have hF_slice : DifferentiableOn ℂ (fun z' : Fin n → ℂ ↦ F (Fin.cons z₀ z')) U' :=
        hF.comp (differentiable_pi.mpr fun i ↦
          Fin.cases (differentiable_const z₀) differentiable_apply i).differentiableOn hcons_mem
      have hih := ih (c := Fin.tail c) (R := fun j ↦ R j.succ) (fun j ↦ hR j.succ) hF_slice
      have hind_eq : ∫⁻ z' in U', ‖F (Fin.cons z₀ z')‖ₑ ^ p =
          ∫⁻ z' : Fin n → ℂ, G (Fin.cons z₀ z') := by
        have hopenU' : IsOpen U' := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
        rw [← lintegral_indicator hopenU'.measurableSet]
        refine lintegral_congr fun z' ↦ ?_
        dsimp only [G]
        by_cases hz' : z' ∈ U'
        · rw [Set.indicator_of_mem hz', Set.indicator_of_mem (hcons_mem z' hz')]
        · have hnot : Fin.cons z₀ z' ∉ U := fun h ↦ hz' fun j _ ↦ by
            simpa using h j.succ trivial
          rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hnot]
      exact hih.trans_eq hind_eq
    have h0_diff : DifferentiableOn ℂ (fun z₀ : ℂ ↦ F (Fin.cons z₀ (Fin.tail c))) U₀ := by
      refine hF.comp (differentiable_pi.mpr fun i ↦
        Fin.cases differentiable_id (fun j ↦ differentiable_const (c j.succ)) i).differentiableOn
        fun z₀ hz₀ i _ ↦ Fin.cases hz₀ (fun j ↦ Metric.mem_ball_self (hR j.succ)) i
    have h1d := mul_norm_rpow_le_disc_lintegral (hR 0) hp h0_diff
    rw [Fin.cons_self_tail] at h1d
    set K' : ℝ≥0∞ := ∏ j : Fin n, ENNReal.ofReal (Real.pi * R j.succ ^ 2)
    have hK'_ne_top : K' ≠ ⊤ := ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    calc
      (∏ i : Fin (n + 1), ENNReal.ofReal (Real.pi * R i ^ 2)) * (‖F c‖ₑ ^ p)
          = K' * (ENNReal.ofReal (Real.pi * R 0 ^ 2) * (‖F c‖ₑ ^ p)) := by
            rw [Fin.prod_univ_succ]; ring
      _ ≤ K' * ∫⁻ z₀ in U₀, ‖F (Fin.cons z₀ (Fin.tail c))‖ₑ ^ p :=
            mul_le_mul_right h1d K'
      _ = ∫⁻ z₀ in U₀, K' * (‖F (Fin.cons z₀ (Fin.tail c))‖ₑ ^ p) :=
            (lintegral_const_mul' K' _ hK'_ne_top).symm
      _ ≤ ∫⁻ z₀ in U₀, ∫⁻ z' : Fin n → ℂ, G (Fin.cons z₀ z') :=
            setLIntegral_mono' Metric.isOpen_ball.measurableSet hslice_bound
      _ ≤ ∫⁻ z₀ : ℂ, ∫⁻ z' : Fin n → ℂ, G (Fin.cons z₀ z') :=
            setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in U, ‖F z‖ₑ ^ p := hlin_eq.symm

end SubharmonicArea

/-! ### 2. Interior Pointwise Bounds -/

namespace TubeHardy

section PointwiseBounds

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

/-- Measure-preserving bridge from `(Fin n → ℝ) × (Fin n → ℝ)` to `Fin n → ℂ` via `tubePoint`. -/
private lemma lintegral_comp_tubePoint (H : (Fin n → ℂ) → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ z : Fin n → ℂ, H z =
      ∫⁻ y : Fin n → ℝ, ∫⁻ x : Fin n → ℝ, H (tubePoint x y) := by
  let e₁ : (Fin n → ℂ) ≃ᵐ (Fin n → ℝ × ℝ) :=
    MeasurableEquiv.arrowCongr' (Equiv.refl (Fin n)) Complex.measurableEquivRealProd
  have hmp₁ : MeasurePreserving e₁ volume volume :=
    MeasureTheory.volume_preserving_arrowCongr' (Equiv.refl (Fin n)) Complex.measurableEquivRealProd
      Complex.volume_preserving_equiv_real_prod
  let e₂ : (Fin n → ℝ × ℝ) ≃ᵐ (Fin n → ℝ) × (Fin n → ℝ) :=
    MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have hmp₂ : MeasurePreserving e₂ volume volume :=
    MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
  let e := e₁.trans e₂
  have hmp : MeasurePreserving e.symm (volume.prod volume) (volume : Measure (Fin n → ℂ)) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp₂.comp hmp₁).symm
  have hsymm : ∀ q : (Fin n → ℝ) × (Fin n → ℝ), e.symm q = tubePoint q.1 q.2 := fun q ↦ by
    ext i
    change (Complex.measurableEquivRealProd.symm (q.1 i, q.2 i)) = tubePoint q.1 q.2 i
    rw [tubePoint_apply]
    apply Complex.ext <;> simp
  rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
  have hton := MeasureTheory.lintegral_prod_symm
    (μ := (volume : Measure (Fin n → ℝ))) (ν := (volume : Measure (Fin n → ℝ)))
    (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ H (e.symm q))
    (hH.comp e.symm.measurable).aemeasurable
  rw [hton]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  rw [hsymm]

/-- General anisotropic polydisc pointwise bound on `TubeHardy p B`: if the open box
`{y : Fin n → ℝ | ∀ i, |y i - (z i).im| < R i}` is contained in `B` (`R i > 0`), then
`‖f z‖ ≤ (∏ i, (π / 2 * R i)) ^ (-1 / p) * ‖f‖`. -/
theorem norm_apply_le_of_box_subset {B : Set (Fin n → ℝ)} (f : TubeHardy p B)
    {z : Fin n → ℂ} {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (hsub : {y : Fin n → ℝ | ∀ i, |y i - (z i).im| < R i} ⊆ B) :
    ‖f z‖ ≤ (∏ i : Fin n, (Real.pi / 2 * R i)) ^ (-(1 / p)) * ‖f‖ := by
  have hp : 0 < p := Fact.out
  let P : Set (Fin n → ℂ) := Set.univ.pi fun i ↦ Metric.ball (z i) (R i)
  have hP_open : IsOpen P := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hP_sub : P ⊆ imagTubeDomain B := fun w hw ↦ by
    rw [mem_imagTubeDomain_iff]
    refine hsub fun i ↦ ?_
    have hwi : ‖w i - z i‖ < R i := by simpa [Metric.mem_ball, dist_eq_norm] using hw i trivial
    exact (Complex.abs_im_le_norm (w i - z i)).trans_lt (by simpa using hwi)
  have harea := mul_norm_rpow_le_polydisc_lintegral hR hp (f.differentiableOn.mono hP_sub)
  let Y : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Set.Ioo ((z i).im - R i) ((z i).im + R i)
  have hY_meas : MeasurableSet Y := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hY_sub_B : Y ⊆ B := fun y hy ↦ hsub fun i ↦ by
    have hyi : y i ∈ Set.Ioo ((z i).im - R i) ((z i).im + R i) := hy i trivial
    rw [abs_sub_lt_iff]
    exact ⟨by linarith [hyi.2], by linarith [hyi.1]⟩
  have hY_vol : volume Y = ∏ i : Fin n, ENNReal.ofReal (2 * R i) := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.volume_Ioo]
    congr 1; ring
  have hP_le : ∫⁻ w in P, ‖f w‖ₑ ^ p ≤
      (∏ i : Fin n, ENNReal.ofReal (2 * R i)) * tubeHardyNormPow p B f := by
    let H : (Fin n → ℂ) → ℝ≥0∞ := P.indicator (fun w ↦ ‖f w‖ₑ ^ p)
    have hH_meas : Measurable H :=
      measurable_indicator_of_continuousOn hP_open.measurableSet
        (ENNReal.continuous_rpow_const.comp_continuousOn (f.continuousOn.mono hP_sub).eNorm)
    rw [← lintegral_indicator hP_open.measurableSet, lintegral_comp_tubePoint H hH_meas]
    have hslice_le : ∀ y : Fin n → ℝ,
        (∫⁻ x : Fin n → ℝ, H (tubePoint x y)) ≤
          Y.indicator (fun _ ↦ tubeHardyNormPow p B f) y := fun y ↦ by
      by_cases hy : y ∈ Y
      · rw [Set.indicator_of_mem hy]
        refine (lintegral_mono fun x ↦ ?_).trans
          (tubeHardyLIntegral_le_tubeHardyNormPow f (hY_sub_B hy))
        dsimp only [H, tubeSlice_apply]
        exact Set.indicator_le_self _ _ _
      · rw [Set.indicator_of_notMem hy]
        have hzero : ∀ x : Fin n → ℝ, H (tubePoint x y) = 0 := fun x ↦ by
          refine Set.indicator_of_notMem (fun hmem ↦ hy fun i _ ↦ ?_) _
          have hi : ‖tubePoint x y i - z i‖ < R i := by
            simpa [Metric.mem_ball, dist_eq_norm] using hmem i trivial
          have him : |y i - (z i).im| < R i := by
            have := (Complex.abs_im_le_norm (tubePoint x y i - z i)).trans_lt hi
            simpa [tubePoint_im] using this
          rw [abs_sub_lt_iff] at him
          exact ⟨by linarith [him.2], by linarith [him.1]⟩
        simp [hzero]
    calc
      (∫⁻ y : Fin n → ℝ, ∫⁻ x : Fin n → ℝ, H (tubePoint x y))
          ≤ ∫⁻ y : Fin n → ℝ, Y.indicator (fun _ ↦ tubeHardyNormPow p B f) y :=
            lintegral_mono hslice_le
      _ = tubeHardyNormPow p B f * volume Y := lintegral_indicator_const hY_meas _
      _ = (∏ i : Fin n, ENNReal.ofReal (2 * R i)) * tubeHardyNormPow p B f := by
            rw [hY_vol, mul_comm]
  have hcomb := harea.trans hP_le
  rw [f.tubeHardyNormPow_eq_ofReal_norm_rpow, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg (f z)) hp.le] at hcomb
  have hpos_L : 0 < ∏ i : Fin n, (Real.pi * R i ^ 2) :=
    Finset.prod_pos fun i _ ↦ mul_pos Real.pi_pos (sq_pos_of_pos (hR i))
  have hpos_R : 0 < ∏ i : Fin n, (2 * R i) :=
    Finset.prod_pos fun i _ ↦ mul_pos zero_lt_two (hR i)
  have hprod_lhs : (∏ i : Fin n, ENNReal.ofReal (Real.pi * R i ^ 2)) =
      ENNReal.ofReal (∏ i : Fin n, (Real.pi * R i ^ 2)) :=
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg Real.pi_pos.le (sq_nonneg _)).symm
  have hprod_rhs : (∏ i : Fin n, ENNReal.ofReal (2 * R i)) =
      ENNReal.ofReal (∏ i : Fin n, (2 * R i)) :=
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ mul_nonneg zero_le_two (hR i).le).symm
  rw [hprod_lhs, hprod_rhs,
    ← ENNReal.ofReal_mul hpos_L.le,
    ← ENNReal.ofReal_mul hpos_R.le,
    ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hpos_R.le (Real.rpow_nonneg (norm_nonneg f) p))] at hcomb
  have hquot_eq : (∏ i : Fin n, (2 * R i)) / (∏ i : Fin n, (Real.pi * R i ^ 2)) =
      (∏ i : Fin n, (Real.pi / 2 * R i))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hRi := (hR i).ne'
    have hpi := Real.pi_ne_zero
    field_simp [hRi, hpi]
  have hrpow_le : ‖f z‖ ^ p ≤ (∏ i : Fin n, (Real.pi / 2 * R i))⁻¹ * ‖f‖ ^ p := by
    rw [← hquot_eq, div_mul_eq_mul_div, le_div_iff₀ hpos_L]
    linarith
  have hpos_half : 0 < ∏ i : Fin n, (Real.pi / 2 * R i) :=
    Finset.prod_pos fun i _ ↦ mul_pos (half_pos Real.pi_pos) (hR i)
  calc
    ‖f z‖ = (‖f z‖ ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul (_root_.norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ ((∏ i : Fin n, (Real.pi / 2 * R i))⁻¹ * ‖f‖ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (_root_.norm_nonneg _) p) hrpow_le (by positivity)
    _ = (∏ i : Fin n, (Real.pi / 2 * R i)) ^ (-(1 / p)) * ‖f‖ := by
      rw [Real.mul_rpow (inv_nonneg.mpr hpos_half.le) (Real.rpow_nonneg (norm_nonneg f) p),
        Real.inv_rpow hpos_half.le, ← Real.rpow_neg hpos_half.le,
        ← Real.rpow_mul (norm_nonneg f), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Interior ball/strip bound on `TubeHardy p B`**: if `ε > 0` and
`Metric.ball ((fun i ↦ (z i).im)) ε ⊆ B`, then
`‖f z‖ ≤ ((2 / (π * ε)) ^ (n / p)) * ‖f‖`. -/
theorem norm_apply_le_of_ball_subset {B : Set (Fin n → ℝ)} (f : TubeHardy p B)
    {z : Fin n → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hsub : Metric.ball (fun i ↦ (z i).im) ε ⊆ B) :
    ‖f z‖ ≤ (2 / (Real.pi * ε)) ^ ((n : ℝ) / p) * ‖f‖ := by
  have hp : 0 < p := Fact.out
  have hbox : {y : Fin n → ℝ | ∀ i, |y i - (z i).im| < ε} ⊆ B := fun y hy ↦
    hsub ((dist_pi_lt_iff hε).mpr fun i ↦ by simpa [Real.dist_eq] using hy i)
  have h1 := norm_apply_le_of_box_subset f (fun _ ↦ hε) hbox
  refine h1.trans_eq ?_
  congr 1
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpos : 0 < Real.pi / 2 * ε := mul_pos (half_pos Real.pi_pos) hε
  have hinv : (Real.pi / 2 * ε)⁻¹ = 2 / (Real.pi * ε) := by
    field_simp [Real.pi_ne_zero, hε.ne']
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    show (n : ℝ) * -(1 / p) = -((n : ℝ) / p) by ring, Real.rpow_neg hpos.le,
    ← Real.inv_rpow hpos.le, hinv]

/-- **Sharp interior pointwise bound on the first octant**: for `f : TubeHardy p (firstOctant n)`
and `z ∈ imagTubeDomain (firstOctant n)`,
`‖f z‖ ≤ (2 / π) ^ (n / p) * ‖f‖ * (∏ i, (z i).im) ^ (-1 / p)`. -/
theorem norm_apply_le_firstOctant (f : TubeHardy p (firstOctant n))
    {z : Fin n → ℂ} (hz : z ∈ imagTubeDomain (firstOctant n)) :
    ‖f z‖ ≤ (2 / Real.pi) ^ ((n : ℝ) / p) * ‖f‖ *
      (∏ i : Fin n, (z i).im) ^ (-(1 / p)) := by
  have hp : 0 < p := Fact.out
  have him_pos : ∀ i : Fin n, 0 < (z i).im := mem_firstOctant_iff.mp hz
  have hbox : {y : Fin n → ℝ | ∀ i, |y i - (z i).im| < (z i).im} ⊆ firstOctant n :=
    fun y hy ↦ mem_firstOctant_iff.mpr fun i ↦ by
      have hi := (abs_sub_lt_iff.mp (hy i)).2
      linarith
  have h1 := norm_apply_le_of_box_subset f him_pos hbox
  refine h1.trans_eq ?_
  have hprod_split : (∏ i : Fin n, (Real.pi / 2 * (z i).im)) =
      (Real.pi / 2) ^ n * ∏ i : Fin n, (z i).im := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi2_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hprod_pos : 0 < ∏ i : Fin n, (z i).im := Finset.prod_pos fun i _ ↦ him_pos i
  have hpi_pow : ((Real.pi / 2) ^ n) ^ (-(1 / p)) = (2 / Real.pi) ^ ((n : ℝ) / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpi2_pos.le,
      show (n : ℝ) * -(1 / p) = -((n : ℝ) / p) by ring,
      Real.rpow_neg hpi2_pos.le, ← Real.inv_rpow hpi2_pos.le, inv_div]
  rw [hprod_split, Real.mul_rpow (pow_nonneg hpi2_pos.le n) hprod_pos.le, hpi_pow]
  ring

/-- **Shifted first-octant supremum bound**: for `f : TubeHardy p (firstOctant n)`,
`δ ∈ firstOctant n`, and `z ∈ imagTubeDomain (firstOctant n)`,
`‖f (z + i δ)‖ ≤ (2 / π) ^ (n / p) * ‖f‖ * (∏ i, δ i) ^ (-1 / p)`. -/
theorem norm_shift_le_firstOctant (f : TubeHardy p (firstOctant n))
    {δ : Fin n → ℝ} (hδ : δ ∈ firstOctant n)
    {z : Fin n → ℂ} (hz : z ∈ imagTubeDomain (firstOctant n)) :
    ‖f (z + fun i ↦ (δ i : ℂ) * Complex.I)‖ ≤
      (2 / Real.pi) ^ ((n : ℝ) / p) * ‖f‖ * (∏ i : Fin n, δ i) ^ (-(1 / p)) := by
  have hp : 0 < p := Fact.out
  have hδ_pos : ∀ i : Fin n, 0 < δ i := mem_firstOctant_iff.mp hδ
  have hz_pos : ∀ i : Fin n, 0 < (z i).im := mem_firstOctant_iff.mp hz
  let w : Fin n → ℂ := z + fun i ↦ (δ i : ℂ) * Complex.I
  have hw_mem : w ∈ imagTubeDomain (firstOctant n) := by
    rw [mem_imagTubeDomain_iff, mem_firstOctant_iff]
    intro i
    have him : (w i).im = (z i).im + δ i := by simp [w]
    rw [him]
    exact add_pos (hz_pos i) (hδ_pos i)
  have h1 := norm_apply_le_firstOctant f hw_mem
  refine h1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg f))
  have hprod_δ : 0 < ∏ i : Fin n, δ i := Finset.prod_pos fun i _ ↦ hδ_pos i
  have hprod_w : 0 < ∏ i : Fin n, (w i).im :=
    Finset.prod_pos fun i _ ↦ mem_firstOctant_iff.mp hw_mem i
  have hprod_le : (∏ i : Fin n, δ i) ≤ ∏ i : Fin n, (w i).im :=
    Finset.prod_le_prod₀ (fun i _ ↦ (hδ_pos i).le) fun i _ ↦ by
      have him : (w i).im = (z i).im + δ i := by simp [w]
      linarith [hz_pos i]
  rw [Real.rpow_neg hprod_w.le, Real.rpow_neg hprod_δ.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hprod_δ _)
    (Real.rpow_le_rpow hprod_δ.le hprod_le (by positivity))

/-- Shifted pointwise bound on any octant cone `octantCone σ`: for `δ ∈ octantCone σ` and
`z ∈ imagTubeDomain (octantCone σ)`,
`‖f (z + i δ)‖ ≤ (2 / π) ^ (n / p) * ‖f‖ * (∏ i, |δ i|) ^ (-1 / p)`. -/
theorem norm_shift_le_octantCone (σ : Fin n → Bool) (f : TubeHardy p (octantCone σ))
    {δ : Fin n → ℝ} (hδ : δ ∈ octantCone σ)
    {z : Fin n → ℂ} (hz : z ∈ imagTubeDomain (octantCone σ)) :
    ‖f (z + fun i ↦ (δ i : ℂ) * Complex.I)‖ ≤
      (2 / Real.pi) ^ ((n : ℝ) / p) * ‖f‖ * (∏ i : Fin n, |δ i|) ^ (-(1 / p)) := by
  let g : TubeHardy p (firstOctant n) := octantEquiv σ f
  let δ' : Fin n → ℝ := fun i ↦ octantSign (σ i) * δ i
  have hδ' : δ' ∈ firstOctant n := mem_firstOctant_iff.mpr hδ
  let w : Fin n → ℂ := octantReflect σ z
  have hw : w ∈ imagTubeDomain (firstOctant n) :=
    (octantReflect_mem_imagTubeDomain_firstOctant_iff σ z).mpr hz
  have hw_shift_mem : w + (fun i ↦ (δ' i : ℂ) * Complex.I) ∈ imagTubeDomain (firstOctant n) := by
    rw [mem_imagTubeDomain_iff, mem_firstOctant_iff]
    intro i
    have him : ((w + fun j ↦ (δ' j : ℂ) * Complex.I) i).im = (w i).im + δ' i := by simp
    rw [him]
    exact add_pos (mem_firstOctant_iff.mp hw i) (hδ i)
  have heq_val : g (w + fun i ↦ (δ' i : ℂ) * Complex.I) =
      f (z + fun i ↦ (δ i : ℂ) * Complex.I) := by
    dsimp only [g]
    rw [octantEquiv_apply_of_mem σ f hw_shift_mem]
    congr 1; ext i
    simp only [octantReflect_apply, Pi.add_apply, w, δ', Complex.ofReal_mul]
    calc
      (octantSign (σ i) : ℂ) * ((octantSign (σ i) : ℂ) * z i +
          (octantSign (σ i) : ℂ) * (δ i : ℂ) * Complex.I)
          = ((octantSign (σ i) ^ 2 : ℝ) : ℂ) * (z i + (δ i : ℂ) * Complex.I) := by
            push_cast; ring
      _ = z i + (δ i : ℂ) * Complex.I := by rw [octantSign_sq, Complex.ofReal_one, one_mul]
  have hprod_eq : (∏ i : Fin n, δ' i) = ∏ i : Fin n, |δ i| :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hpos : 0 < octantSign (σ i) * δ i := hδ i
      have habs : |octantSign (σ i) * δ i| = |δ i| := by
        rw [abs_mul, abs_octantSign, one_mul]
      rw [← habs, abs_of_pos hpos]
  have hbound := norm_shift_le_firstOctant g hδ' hw
  rwa [heq_val, norm_octantEquiv, hprod_eq] at hbound

end PointwiseBounds

/-! ### 3. Completeness of `TubeHardy p B` -/

section Completeness

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

private lemma isCountablyGenerated_uniformity {B : Set (Fin n → ℝ)} :
    (𝓤 (TubeHardy p B)).IsCountablyGenerated := by
  have hcount : (𝓤 (TubeHardy p B)).HasBasis (fun _ : ℕ ↦ True)
      (fun m ↦ {x : TubeHardy p B × TubeHardy p B | ‖x.1 - x.2‖ < ((m : ℝ) + 1)⁻¹}) :=
    uniformity_hasBasis.to_hasBasis
      (fun ε hε ↦ by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        refine ⟨m, trivial, fun x hx ↦ ?_⟩
        change ‖x.1 - x.2‖ < ε
        exact lt_trans hx (by simpa [one_div] using hm))
      (fun m _ ↦ ⟨((m : ℝ) + 1)⁻¹, inv_pos.mpr (by positivity), subset_rfl⟩)
  exact hcount.isCountablyGenerated

/-- **Completeness of `TubeHardy p B`** for any open base `B ⊆ Fin n → ℝ` and `0 < p < ∞`. -/
instance instCompleteSpace (B : Set (Fin n → ℝ)) [Fact (IsOpen B)] :
    CompleteSpace (TubeHardy p B) := by
  have hp : 0 < p := Fact.out
  have hB : IsOpen B := Fact.out
  have : (𝓤 (TubeHardy p B)).IsCountablyGenerated := isCountablyGenerated_uniformity
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ‖u j - u k‖ < ε := by
    intro ε hε
    rcases (Filter.HasBasis.cauchySeq_iff uniformity_hasBasis).mp hu ε hε with ⟨N, hN⟩
    exact ⟨N, fun j hj k hk ↦ hN j hj k hk⟩
  have h_unif_ball : ∀ (y₀ : Fin n → ℝ) (r : ℝ), 0 < r → Metric.ball y₀ r ⊆ B →
      UniformCauchySeqOn (fun k : ℕ ↦ (u k : (Fin n → ℂ) → ℂ)) atTop
        (imagTubeDomain (Metric.ball y₀ (r / 2))) := by
    intro y₀ r hr hsub
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    set C_r : ℝ := (2 / (Real.pi * (r / 2))) ^ ((n : ℝ) / p)
    have hCr_pos : 0 < C_r := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨N, hN⟩ := h_cauchy (ε / (C_r + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun j hj k hk z hz ↦ ?_⟩
    have hball_sub : Metric.ball (fun i ↦ (z i).im) (r / 2) ⊆ B := fun y hy ↦ by
      refine hsub ?_
      rw [mem_imagTubeDomain_iff, Metric.mem_ball] at hz
      rw [Metric.mem_ball] at hy ⊢
      linarith [dist_triangle y (fun i ↦ (z i).im) y₀]
    have hpt := norm_apply_le_of_ball_subset (u j - u k) (half_pos hr) hball_sub
    rw [dist_eq_norm, ← sub_apply]
    calc
      ‖(u j - u k) z‖ ≤ C_r * ‖u j - u k‖ := hpt
      _ ≤ (C_r + 1) * ‖u j - u k‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C_r + 1) * (ε / (C_r + 1)) :=
          mul_lt_mul_of_pos_left (hN j hj k hk) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have h_pt_cauchy : ∀ z : Fin n → ℂ, CauchySeq (fun k : ℕ ↦ u k z) := fun z ↦ by
    by_cases hz : z ∈ imagTubeDomain B
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB (fun i ↦ (z i).im) hz
      have hz_half : z ∈ imagTubeDomain (Metric.ball (fun i ↦ (z i).im) (r / 2)) := by
        rw [mem_imagTubeDomain_iff]; exact Metric.mem_ball_self (half_pos hr)
      exact (h_unif_ball _ r hr hball).cauchySeq hz_half
    · have hzero : (fun k : ℕ ↦ u k z) = 0 := funext fun k ↦ (u k).eq_zero_of_notMem hz
      rw [hzero]; exact cauchySeq_const 0
  choose g hg_lim using fun z : Fin n → ℂ ↦ cauchySeq_tendsto_of_complete (h_pt_cauchy z)
  have hg_zero : ∀ z, z ∉ imagTubeDomain B → g z = 0 := fun z hz ↦
    tendsto_nhds_unique (hg_lim z)
      (tendsto_const_nhds.congr fun k ↦ ((u k).eq_zero_of_notMem hz).symm)
  have hg_diff : DifferentiableOn ℂ g (imagTubeDomain B) := by
    intro z hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB (fun i ↦ (z i).im) hz
    let U : Set (Fin n → ℂ) := imagTubeDomain (Metric.ball (fun i ↦ (z i).im) (r / 2))
    have hU_open : IsOpen U := isOpen_imagTubeDomain Metric.isOpen_ball
    have hzU : z ∈ U := Metric.mem_ball_self (half_pos hr)
    have hU_sub : U ⊆ imagTubeDomain B :=
      imagTubeDomain_mono ((Metric.ball_subset_ball (by linarith)).trans hball)
    have hunif : TendstoUniformlyOn (fun k : ℕ ↦ (u k : (Fin n → ℂ) → ℂ)) g atTop U :=
      (h_unif_ball _ r hr hball).tendstoUniformlyOn_of_tendsto fun w _ ↦ hg_lim w
    have hg_U : DifferentiableOn ℂ g U :=
      hunif.differentiableOn (Eventually.of_forall fun k ↦ (u k).differentiableOn.mono hU_sub)
        hU_open
    exact (hg_U.differentiableAt (hU_open.mem_nhds hzU)).differentiableWithinAt
  have h_fatou : ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N,
      tubeHardyNormPow p B (fun z ↦ u j z - g z) ≤ ENNReal.ofReal (ε ^ p) := by
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy ε hε
    refine ⟨N, fun j hj ↦ iSup₂_le fun y hy ↦ ?_⟩
    have hmeas : ∀ k : ℕ, AEMeasurable
        (fun x : Fin n → ℝ ↦ ‖tubeSlice (u j - u (k + N)) y x‖ₑ ^ p) volume := fun k ↦
      ((u j - u (k + N)).isTubeHardy.aestronglyMeasurable_tubeSlice hy).eNorm.pow_const p
    have hpt_lim : ∀ x : Fin n → ℝ,
        Tendsto (fun k : ℕ ↦ ‖tubeSlice (u j - u (k + N)) y x‖ₑ ^ p) atTop
          (𝓝 (‖u j (tubePoint x y) - g (tubePoint x y)‖ₑ ^ p)) := fun x ↦ by
      have hsub_lim : Tendsto (fun k : ℕ ↦ u j (tubePoint x y) - u (k + N) (tubePoint x y))
          atTop (𝓝 (u j (tubePoint x y) - g (tubePoint x y))) :=
        tendsto_const_nhds.sub ((hg_lim (tubePoint x y)).comp (tendsto_add_atTop_nat N))
      exact (ENNReal.continuous_rpow_const.tendsto _).comp hsub_lim.eNorm
    calc
      tubeHardyLIntegral p (fun z ↦ u j z - g z) y
          = ∫⁻ x : Fin n → ℝ,
              liminf (fun k : ℕ ↦ ‖tubeSlice (u j - u (k + N)) y x‖ₑ ^ p) atTop :=
            lintegral_congr fun x ↦ ((hpt_lim x).liminf_eq).symm
      _ ≤ liminf (fun k : ℕ ↦
            ∫⁻ x : Fin n → ℝ, ‖tubeSlice (u j - u (k + N)) y x‖ₑ ^ p) atTop :=
            lintegral_liminf_le' hmeas
      _ ≤ ENNReal.ofReal (ε ^ p) := by
            refine liminf_le_of_frequently_le' (Eventually.frequently <|
              Eventually.of_forall fun k ↦ ?_)
            calc
              tubeHardyLIntegral p (u j - u (k + N)) y
                  ≤ tubeHardyNormPow p B (u j - u (k + N)) :=
                    tubeHardyLIntegral_le_tubeHardyNormPow _ hy
              _ = ENNReal.ofReal (‖u j - u (k + N)‖ ^ p) :=
                    (u j - u (k + N)).tubeHardyNormPow_eq_ofReal_norm_rpow
              _ ≤ ENNReal.ofReal (ε ^ p) :=
                    ENNReal.ofReal_le_ofReal
                      (Real.rpow_le_rpow (norm_nonneg _)
                        (hN j hj (k + N) (Nat.le_add_left N k)).le hp.le)
  obtain ⟨N₁, hN₁⟩ := h_fatou 1 zero_lt_one
  have hg_hardy : IsTubeHardy p B g := by
    have hdiff_g : IsTubeHardy p B (fun z ↦ u N₁ z - g z) :=
      ⟨(u N₁).differentiableOn.sub hg_diff,
        (hN₁ N₁ le_rfl).trans_lt ENNReal.ofReal_lt_top⟩
    have hg_eq : g = fun z ↦ u N₁ z - (u N₁ z - g z) := funext fun z ↦ by ring
    rw [hg_eq]
    exact (u N₁).isTubeHardy.sub hp hdiff_g
  let f_lim : TubeHardy p B := ⟨g, hg_hardy, hg_zero⟩
  refine ⟨f_lim, (nhds_hasBasis f_lim).tendsto_right_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h_fatou (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
  change ‖f_lim - u j‖ < ε
  rw [norm_sub_rev]
  have hpow : ‖u j - f_lim‖ ^ p ≤ (ε / 2) ^ p := by
    rw [norm_rpow_eq_toReal,
      ← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (half_pos hε).le p),
      ENNReal.ofReal_toReal (u j - f_lim).tubeHardyNormPow_lt_top.ne]
    exact hN j hj
  have hle : ‖u j - f_lim‖ ≤ ε / 2 := by
    calc
      ‖u j - f_lim‖ = (‖u j - f_lim‖ ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ ((ε / 2) ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hpow (by positivity)
      _ = ε / 2 := by
        rw [← Real.rpow_mul (half_pos hε).le, mul_one_div_cancel hp.ne', Real.rpow_one]
  linarith

end Completeness

/-! ### 4. Continuity of Horizontal Slice Integrals on Open Bases -/

section SliceContinuity

variable {n : ℕ} {p : ℝ} [Fact (0 < p)]

/-- On any open base `B ⊆ Fin n → ℝ`, the horizontal slice integral
`y ↦ tubeSliceIntegral p f y = ∫ x, ‖f (x + i y)‖ ^ p dx` is continuous on `B` for every
`f : TubeHardy p B`. -/
theorem continuousOn_tubeSliceIntegral {B : Set (Fin n → ℝ)} (hB : IsOpen B)
    (f : TubeHardy p B) :
    ContinuousOn (tubeSliceIntegral p f) B := by
  have hp : 0 < p := Fact.out
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hB y₀ hy₀
  set ρ : ℝ := r / 4
  have hρ : 0 < ρ := by positivity
  let U : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Set.Ioo (-ρ) ρ
  let V : Set (Fin n → ℝ) := Metric.ball y₀ (2 * ρ)
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hUV_meas : MeasurableSet (U ×ˢ V) := hU_open.measurableSet.prod hV_open.measurableSet
  have hV_sub_B : V ⊆ B := (Metric.ball_subset_ball (by dsimp [ρ]; linarith)).trans hball
  have hU_vol : volume U = ENNReal.ofReal ((2 * ρ) ^ n) := by
    rw [MeasureTheory.volume_pi, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Real.volume_Ioo, sub_neg_eq_add, two_mul,
      ENNReal.ofReal_pow (by positivity)]
  have hV_vol_lt : volume V < ⊤ := by
    have hV_sub_pi : V ⊆ Set.univ.pi fun i ↦ Set.Ioo (y₀ i - 2 * ρ) (y₀ i + 2 * ρ) :=
      fun v hv i _ ↦ by
        have hvi : |v i - y₀ i| < 2 * ρ := by
          simpa [Real.dist_eq] using (dist_pi_lt_iff (by positivity)).mp hv i
        rw [abs_sub_lt_iff] at hvi
        exact ⟨by linarith [hvi.2], by linarith [hvi.1]⟩
    refine (measure_mono hV_sub_pi).trans_lt ?_
    rw [MeasureTheory.volume_pi, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun i _ ↦ by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
  let K : ℝ := ((Real.pi * ρ ^ 2) ^ n)⁻¹
  have hK_pos : 0 < K := inv_pos.mpr (pow_pos (mul_pos Real.pi_pos (sq_pos_of_pos hρ)) n)
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun x uv ↦
    (U ×ˢ V).indicator (fun q ↦ K * ‖f (tubePoint (x + q.1) q.2)‖ ^ p) uv
  have hΦ_nonneg : ∀ x uv, 0 ≤ Φ x uv := fun x uv ↦
    Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hK_pos.le
      (Real.rpow_nonneg (_root_.norm_nonneg _) p)) uv
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hset : MeasurableSet (Set.univ ×ˢ (U ×ˢ V) :
        Set ((Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)))) :=
      MeasurableSet.univ.prod hUV_meas
    have hcont : ContinuousOn (fun p_triple : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) ↦
        K * ‖f (tubePoint (p_triple.1 + p_triple.2.1) p_triple.2.2)‖ ^ p)
        (Set.univ ×ˢ (U ×ˢ V)) := by
      refine continuousOn_const.mul ((ContinuousOn.norm ?_).rpow_const fun _ _ ↦ Or.inr hp.le)
      refine f.continuousOn.comp
        (continuous_tubePoint.comp ((continuous_fst.add
          (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))).continuousOn ?_
      rintro ⟨x, u, v⟩ ⟨_, _, hv⟩
      exact mem_imagTubeDomain_tubePoint_iff.mpr (hV_sub_B hv)
    have hind : Function.uncurry Φ = (Set.univ ×ˢ (U ×ˢ V)).indicator
        (fun p_triple ↦ K * ‖f (tubePoint (p_triple.1 + p_triple.2.1) p_triple.2.2)‖ ^ p) := by
      ext ⟨x, u, v⟩
      by_cases huv : (u, v) ∈ U ×ˢ V
      · have hm : (x, (u, v)) ∈ Set.univ ×ˢ (U ×ˢ V) := ⟨trivial, huv⟩
        rw [Set.indicator_of_mem hm]; dsimp [Function.uncurry, Φ]; rw [Set.indicator_of_mem huv]
      · have hm : (x, (u, v)) ∉ Set.univ ×ˢ (U ×ˢ V) := fun h ↦ huv h.2
        rw [Set.indicator_of_notMem hm]; dsimp [Function.uncurry, Φ]
        rw [Set.indicator_of_notMem huv]
    rw [hind]
    exact measurable_indicator_of_continuousOn hset hcont
  have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod (volume.prod volume)) := by
    refine ⟨hΦ_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hton1 := MeasureTheory.lintegral_prod_symm
      (μ := (volume : Measure (Fin n → ℝ)))
      (ν := (volume : Measure (Fin n → ℝ)).prod (volume : Measure (Fin n → ℝ)))
      (fun q ↦ ‖Function.uncurry Φ q‖ₑ) hΦ_meas.eNorm.aemeasurable
    rw [hton1]
    have hinner_le : ∀ uv : (Fin n → ℝ) × (Fin n → ℝ),
        (∫⁻ x : Fin n → ℝ, ‖Function.uncurry Φ (x, uv)‖ₑ) ≤
          (U ×ˢ V).indicator (fun _ ↦ ENNReal.ofReal K * tubeHardyNormPow p B f) uv := by
      rintro ⟨u, v⟩
      by_cases huv : (u, v) ∈ U ×ˢ V
      · rw [Set.indicator_of_mem huv]
        have htrans : (∫⁻ x : Fin n → ℝ, ‖Function.uncurry Φ (x, (u, v))‖ₑ) =
            ENNReal.ofReal K * ∫⁻ x : Fin n → ℝ, ‖f (tubePoint (x + u) v)‖ₑ ^ p := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x ↦ ?_
          dsimp only [Function.uncurry, Φ]
          rw [Set.indicator_of_mem huv, Real.eNorm_of_nonneg (by positivity),
            ENNReal.ofReal_mul hK_pos.le,
            ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le, ofReal_norm]
        have hshift_x : (∫⁻ x : Fin n → ℝ, ‖f (tubePoint (x + u) v)‖ₑ ^ p) =
            tubeHardyLIntegral p f v :=
          lintegral_add_right_eq_self (fun x ↦ ‖f (tubePoint x v)‖ₑ ^ p) u
        rw [htrans, hshift_x]
        exact mul_le_mul_right (tubeHardyLIntegral_le_tubeHardyNormPow f (hV_sub_B huv.2)) _
      · rw [Set.indicator_of_notMem huv]
        have h0 : ∫⁻ x : Fin n → ℝ, ‖Function.uncurry Φ (x, (u, v))‖ₑ = 0 := by
          have hc : (∫⁻ x : Fin n → ℝ, ‖Function.uncurry Φ (x, (u, v))‖ₑ) =
              ∫⁻ _x : Fin n → ℝ, (0 : ℝ≥0∞) :=
            lintegral_congr fun x ↦ by
              dsimp only [Function.uncurry, Φ]
              rw [Set.indicator_of_notMem huv, eNorm_zero]
          rw [hc, lintegral_zero]
        rw [h0]
    refine (lintegral_mono hinner_le).trans_lt ?_
    rw [lintegral_indicator_const hUV_meas, Measure.prod_prod]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top f.tubeHardyNormPow_lt_top)
      (ENNReal.mul_lt_top (by rw [hU_vol]; exact ENNReal.ofReal_lt_top) hV_vol_lt)
  let bound : (Fin n → ℝ) → ℝ := fun x ↦ ∫ uv, Φ x uv ∂(volume.prod volume)
  have hbound_int : Integrable bound volume := hΦ_int.integral_prod_left
  have h_dom : ∀ y ∈ Metric.ball y₀ ρ, ∀ x : Fin n → ℝ,
      ‖‖tubeSlice f y x‖ ^ p‖ ≤ bound x := by
    intro y hy x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) p)]
    let P : Set (Fin n → ℂ) := Set.univ.pi fun i ↦ Metric.ball (tubePoint x y i) ρ
    have hP_sub : P ⊆ imagTubeDomain B := fun w hw ↦ by
      rw [mem_imagTubeDomain_iff]
      refine hV_sub_B ((dist_pi_lt_iff (by positivity)).mpr fun i ↦ ?_)
      have hwi : ‖w i - tubePoint x y i‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw i trivial
      have him_w : |(w i).im - y i| < ρ := by
        have := (Complex.abs_im_le_norm (w i - tubePoint x y i)).trans_lt hwi
        simpa [tubePoint_im] using this
      have hyi : |y i - y₀ i| < ρ := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff hρ).mp hy i
      rw [Real.dist_eq]
      linarith [abs_sub_le (w i).im (y i) (y₀ i)]
    have harea := mul_norm_rpow_le_polydisc_lintegral (fun _ : Fin n ↦ hρ) hp
      (f.differentiableOn.mono hP_sub)
    have hP_open : IsOpen P := isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
    let H : (Fin n → ℂ) → ℝ≥0∞ := P.indicator (fun w ↦ ‖f w‖ₑ ^ p)
    have hH_meas : Measurable H :=
      measurable_indicator_of_continuousOn hP_open.measurableSet
        (ENNReal.continuous_rpow_const.comp_continuousOn (f.continuousOn.mono hP_sub).eNorm)
    have hΦx_int : Integrable (Φ x) (volume.prod volume) := by
      have hΦx_meas : Measurable (Φ x) :=
        hΦ_meas.comp (measurable_const.prodMk measurable_id)
      set C_V : ℝ := (2 / (Real.pi * (2 * ρ))) ^ ((n : ℝ) / p) * ‖f‖
      have h_unif : ∀ uv : (Fin n → ℝ) × (Fin n → ℝ),
          ‖Φ x uv‖ ≤ (U ×ˢ V).indicator (fun _ ↦ K * C_V ^ p) uv := by
        rintro ⟨u, v⟩
        by_cases huv : (u, v) ∈ U ×ˢ V
        · rw [Set.indicator_of_mem huv]
          dsimp only [Φ]
          rw [Set.indicator_of_mem huv, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (_root_.norm_nonneg _) ?_ hp.le)
            hK_pos.le
          have hball_v : Metric.ball (fun i ↦ (tubePoint (x + u) v i).im) (2 * ρ) ⊆ B := by
            simp only [tubePoint_im]
            intro w hw
            refine hball ?_
            rw [Metric.mem_ball] at hw ⊢
            have hv0 : dist v y₀ < 2 * ρ := huv.2
            have : 4 * ρ = r := by dsimp [ρ]; ring
            linarith [dist_triangle w v y₀]
          exact norm_apply_le_of_ball_subset f (by positivity) hball_v
        · rw [Set.indicator_of_notMem huv]
          dsimp only [Φ]
          rw [Set.indicator_of_notMem huv, _root_.norm_zero]
      have h_ind_int : Integrable ((U ×ˢ V).indicator (fun _ ↦ K * C_V ^ p))
          (volume.prod volume) :=
        (integrableOn_const (hs := by
          rw [Measure.prod_prod]
          exact (ENNReal.mul_lt_top (by rw [hU_vol]; exact ENNReal.ofReal_lt_top) hV_vol_lt).ne)
          (hC := eNorm_ne_top)).integrable_indicator hUV_meas
      exact h_ind_int.mono' hΦx_meas.aestronglyMeasurable (Eventually.of_forall h_unif)
    have hK_prod : (∏ _i : Fin n, ENNReal.ofReal (Real.pi * ρ ^ 2)) = ENNReal.ofReal K⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← ENNReal.ofReal_pow (by positivity), inv_inv]
    have hP_le_bound : ENNReal.ofReal K * ∫⁻ w in P, ‖f w‖ₑ ^ p ≤ ENNReal.ofReal (bound x) := by
      have hΦx_meas : Measurable (fun uv ↦ ENNReal.ofReal (Φ x uv)) :=
        (hΦ_meas.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
      rw [ofReal_integral_eq_lintegral_ofReal hΦx_int (Eventually.of_forall (hΦ_nonneg x)),
        MeasureTheory.lintegral_prod_symm _ hΦx_meas.aemeasurable,
        ← lintegral_indicator hP_open.measurableSet, lintegral_comp_tubePoint H hH_meas,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun v ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left_eq_self (fun u ↦ ENNReal.ofReal K * H (tubePoint u v)) x]
      refine lintegral_mono fun u ↦ ?_
      by_cases hw_mem : tubePoint (x + u) v ∈ P
      · have huU : u ∈ U := fun i _ ↦ by
          have hi : ‖tubePoint (x + u) v i - tubePoint x y i‖ < ρ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hw_mem i trivial
          have hre : |u i| < ρ := by
            have := (Complex.abs_re_le_norm (tubePoint (x + u) v i - tubePoint x y i)).trans_lt hi
            simpa [tubePoint_re] using this
          exact abs_lt.mp hre
        have hvV : v ∈ V := by
          refine (dist_pi_lt_iff (by positivity)).mpr fun i ↦ ?_
          have hi : ‖tubePoint (x + u) v i - tubePoint x y i‖ < ρ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hw_mem i trivial
          have him : |v i - y i| < ρ := by
            have := (Complex.abs_im_le_norm (tubePoint (x + u) v i - tubePoint x y i)).trans_lt hi
            simpa [tubePoint_im] using this
          have hyi : |y i - y₀ i| < ρ := by
            simpa [Real.dist_eq] using (dist_pi_lt_iff hρ).mp hy i
          rw [Real.dist_eq]
          linarith [abs_sub_le (v i) (y i) (y₀ i)]
        have huv : (u, v) ∈ U ×ˢ V := ⟨huU, hvV⟩
        dsimp only [H, Φ]
        rw [Set.indicator_of_mem hw_mem, Set.indicator_of_mem huv,
          ENNReal.ofReal_mul hK_pos.le,
          ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le, ofReal_norm]
      · dsimp only [H]
        rw [Set.indicator_of_notMem hw_mem, mul_zero]
        exact bot_le
    have hcomb : ENNReal.ofReal (‖tubeSlice f y x‖ ^ p) ≤ ENNReal.ofReal (bound x) := by
      have h1 := mul_le_mul_right harea (ENNReal.ofReal K)
      rw [← mul_assoc, hK_prod, ← ENNReal.ofReal_mul hK_pos.le,
        mul_inv_cancel₀ hK_pos.ne', ENNReal.ofReal_one, one_mul,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hp.le] at h1
      exact h1.trans hP_le_bound
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun uv ↦ hΦ_nonneg x uv)).mp hcomb
  refine MeasureTheory.continuousAt_of_dominated
    (F := fun y x ↦ ‖tubeSlice f y x‖ ^ p) (bound := bound) ?_ ?_ hbound_int ?_
  · filter_upwards [Metric.ball_mem_nhds y₀ hρ] with y hy
    have hyB : y ∈ B := hV_sub_B (Metric.ball_subset_ball (by linarith) hy)
    exact ((f.continuousOn.comp_continuous (continuous_tubePoint_left y) fun _ ↦
      mem_imagTubeDomain_tubePoint_iff.mpr hyB).norm.rpow_const
        fun _ ↦ Or.inr hp.le).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds y₀ hρ] with y hy
    exact Eventually.of_forall (h_dom y hy)
  · refine Eventually.of_forall fun x ↦ ?_
    have hf_at : ContinuousAt (fun y ↦ f (tubePoint x y)) y₀ :=
      (f.continuousOn.continuousAt ((isOpen_imagTubeDomain hB).mem_nhds
        (mem_imagTubeDomain_tubePoint_iff.mpr hy₀))).comp
          (continuous_tubePoint_right x).continuousAt
    exact (hf_at.norm).rpow_const (Or.inr hp.le)

end SliceContinuity

end TubeHardy

end Complex
