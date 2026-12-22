/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import Mathlib.Analysis.Convex.Uniform.Function
public import Mathlib.Analysis.Convex.Uniform.Space
public import Mathlib.Analysis.Normed.Module.DoubleDual

import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Convex.Uniform.Rpow
import TauCeti.Analysis.InnerProductSpace.Clarkson

/-!
# Disc Hardy Spaces $H^p(\mathbb{D})$: Uniform Convexity, Reflexivity, and Bounded Multipliers

This module establishes the uniform convexity and Milman–Pettis reflexivity of the disc Hardy
space `Complex.DiskHardySpace p` for $1 < p < \infty$, the Cauchy-integral radial-mean pointwise
estimate for $1 \le p < \infty$, and the theory of bounded analytic multiplication operators
$M_\psi : H^p(\mathbb{D}) \to H^p(\mathbb{D})$ together with their Banach-space adjoint action on
evaluation functionals and exact supremum operator norm.

## Main declarations

* `Complex.DiskHardySpace.norm_add_rpow_add_norm_sub_rpow_le`: Clarkson's inequality
  `‖f + g‖ ^ p + ‖f - g‖ ^ p ≤ 2 ^ (p - 1) * (‖f‖ ^ p + ‖g‖ ^ p)` for `2 ≤ p`.
* `Complex.DiskHardySpace.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le`,
  `Complex.DiskHardySpace.uniformConvexSpace`,
  `Complex.DiskHardySpace.surjective_inclusionInDoubleDual`: Day's quantitative uniform-convexity
  inequality, `UniformConvexSpace (DiskHardySpace p)`, and Milman–Pettis reflexivity for `1 < p`.
* `Complex.DiskHardySpace.sub_div_mul_norm_apply_le_radialMean_one`,
  `Complex.DiskHardySpace.radialMean_one_le_norm`,
  `Complex.DiskHardySpace.sub_div_mul_norm_apply_le_norm`: Cauchy radial-mean pointwise estimate
  `((R - r) / R) * ‖f z‖ ≤ radialMean 1 f R ≤ ‖f‖` for `‖z‖ < r < R < 1`.
* `Complex.DiskHardySpace.satisfiesHardyBound_mul`, `Complex.DiskHardySpace.mulOp`,
  `Complex.DiskHardySpace.mulOp_def`, `Complex.DiskHardySpace.mulOp_apply_of_mem`,
  `Complex.DiskHardySpace.mulOp_apply_of_notMem`, `Complex.DiskHardySpace.mulOp_one`,
  `Complex.DiskHardySpace.mulOp_const`, `Complex.DiskHardySpace.mulOp_mul`: bounded analytic
  multiplication operator $M_\psi$ and its unital, scalar, and multiplicative functoriality.
* `Complex.DiskHardySpace.precomp_mulOp_evalCLM`,
  `Complex.DiskHardySpace.norm_mulOp_apply_le`, `Complex.DiskHardySpace.norm_mulOp_le`,
  `Complex.DiskHardySpace.le_norm_mulOp_of_mem`, `Complex.DiskHardySpace.norm_mulOp_eq`:
  Banach-space adjoint eigenvalue identity $M_\psi^*(\mathrm{ev}_z) = \psi(z)\,\mathrm{ev}_z$ and
  exact operator norm `‖mulOp p ψ hψ_diff hψ_bdd‖ = sSup ((fun z ↦ ‖ψ z‖) '' ball 0 1)`.

## References

* Zhen Rong, *The dynamic behavior of conjugate multipliers on some reflexive Banach spaces of
  analytic functions*, arXiv:2209.12187 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped Real

namespace Complex.DiskHardySpace

/-! ### Section 1: Clarkson's Inequality, Uniform Convexity, and Reflexivity -/

section UniformConvexity

private lemma mul_circleChar_mem_ball {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (θ : AddCircle (1 : ℝ)) :
    (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    norm_circleChar, mul_one]
  exact hr.2

private lemma continuous_radialSlice {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * circleChar θ)) :=
  hg.comp_continuous (continuous_const.mul continuous_circleChar) (mul_circleChar_mem_ball hr)

private lemma integrable_radialSlice_norm_rpow {g : ℂ → ℂ}
    (hg : ContinuousOn g (Metric.ball (0 : ℂ) 1)) {q : ℝ} (hq : 0 ≤ q)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Integrable (fun θ : AddCircle (1 : ℝ) ↦ ‖g ((r : ℂ) * circleChar θ)‖ ^ q)
      unitCircleMeasure :=
  (((continuous_radialSlice hg hr).norm).rpow_const fun _ ↦
    Or.inr hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Clarkson's inequality** on `DiskHardySpace p` for `2 ≤ p`:
`‖f + g‖ ^ p + ‖f - g‖ ^ p ≤ 2 ^ (p - 1) * (‖f‖ ^ p + ‖g‖ ^ p)`. -/
theorem norm_add_rpow_add_norm_sub_rpow_le {p : ℝ} [Fact (1 ≤ p)] (hp : 2 ≤ p)
    (f g : DiskHardySpace p) :
    ‖f + g‖ ^ p + ‖f - g‖ ^ p ≤ 2 ^ (p - 1) * (‖f‖ ^ p + ‖g‖ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  refine le_of_tendsto ((tendsto_radialMean (f + g)).add (tendsto_radialMean (f - g))) ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have hint (h : DiskHardySpace p) :
      Integrable (fun θ ↦ ‖h ((r : ℂ) * circleChar θ)‖ ^ p) unitCircleMeasure :=
    integrable_radialSlice_norm_rpow h.continuousOn hp0 hr
  have hcircle :
      radialMean p (f + g : DiskHardySpace p) r + radialMean p (f - g : DiskHardySpace p) r ≤
        2 ^ (p - 1) * (radialMean p f r + radialMean p g r) := by
    simp only [radialMean_def]
    rw [← integral_add (hint (f + g)) (hint (f - g)),
      ← integral_add (hint f) (hint g), ← integral_const_mul]
    refine integral_mono ((hint (f + g)).add (hint (f - g)))
      (((hint f).add (hint g)).const_mul _) fun θ ↦ ?_
    simpa only [add_apply, sub_apply] using
      TauCeti.norm_add_rpow_add_norm_sub_rpow_le hp
        (f ((r : ℂ) * circleChar θ)) (g ((r : ℂ) * circleChar θ))
  exact hcircle.trans (mul_le_mul_of_nonneg_left
    (add_le_add (radialMean_le_norm_rpow f hr) (radialMean_le_norm_rpow g hr)) (by positivity))

/-- **Quantitative uniform-convexity inequality** on `DiskHardySpace p` for `1 < p`: for every
`η > 0`, there exists `δ > 0` such that
`‖f + g‖ ^ p + δ * ‖f - g‖ ^ p ≤ (2 ^ (p - 1) + δ * η) * (‖f‖ ^ p + ‖g‖ ^ p)`
for all `f g : DiskHardySpace p`. -/
theorem exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le {p : ℝ} [Fact (1 ≤ p)]
    (hp : 1 < p) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g : DiskHardySpace p,
      ‖f + g‖ ^ p + δ * ‖f - g‖ ^ p ≤ (2 ^ (p - 1) + δ * η) * (‖f‖ ^ p + ‖g‖ ^ p) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨δ, hδ, h⟩ :=
    TauCeti.exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le (E := ℂ) hp hη
  refine ⟨δ, hδ, fun f g ↦ ?_⟩
  refine le_of_tendsto
    ((tendsto_radialMean (f + g)).add ((tendsto_radialMean (f - g)).const_mul δ)) ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
  have hint (u : DiskHardySpace p) :
      Integrable (fun θ ↦ ‖u ((r : ℂ) * circleChar θ)‖ ^ p) unitCircleMeasure :=
    integrable_radialSlice_norm_rpow u.continuousOn hp0 hr
  have hcircle :
      radialMean p (f + g : DiskHardySpace p) r + δ * radialMean p (f - g : DiskHardySpace p) r ≤
        (2 ^ (p - 1) + δ * η) * (radialMean p f r + radialMean p g r) := by
    simp only [radialMean_def]
    rw [← integral_const_mul, ← integral_add (hint (f + g)) ((hint (f - g)).const_mul δ),
      ← integral_add (hint f) (hint g), ← integral_const_mul]
    refine integral_mono ((hint (f + g)).add ((hint (f - g)).const_mul δ))
      (((hint f).add (hint g)).const_mul _) fun θ ↦ ?_
    simpa only [add_apply, sub_apply] using
      h (f ((r : ℂ) * circleChar θ)) (g ((r : ℂ) * circleChar θ))
  exact hcircle.trans (mul_le_mul_of_nonneg_left
    (add_le_add (radialMean_le_norm_rpow f hr) (radialMean_le_norm_rpow g hr)) (by positivity))

/-- `DiskHardySpace p` is a uniformly convex Banach space for every `1 < p`. -/
theorem uniformConvexSpace {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    UniformConvexSpace (DiskHardySpace p) := by
  refine ⟨fun ε hε ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε p
  obtain ⟨δ, hδ, h⟩ :=
    exists_forall_norm_add_rpow_add_mul_norm_sub_rpow_le hp (div_pos hεp four_pos)
  set A := max (2 ^ p - δ * ε ^ p / 2) 0
  have hA : A < 2 ^ p := max_lt (by linarith [mul_pos hδ hεp]) (by positivity)
  have hroot : A ^ p⁻¹ < 2 := by
    calc A ^ p⁻¹ < ((2 : ℝ) ^ p) ^ p⁻¹ :=
          Real.rpow_lt_rpow (le_max_right _ _) hA (inv_pos.2 hp0)
      _ = 2 := Real.rpow_rpow_inv zero_le_two hp0.ne'
  refine ⟨2 - A ^ p⁻¹, sub_pos.2 hroot, fun f hf g hg hfg ↦ ?_⟩
  rw [sub_sub_cancel]
  have hfg' := h f g
  rw [hf, hg, Real.one_rpow] at hfg'
  have hsub : ε ^ p ≤ ‖f - g‖ ^ p := Real.rpow_le_rpow hε.le hfg hp0.le
  have h2 : (2 : ℝ) ^ (p - 1) * (1 + 1) = 2 ^ p := by
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  have hadd : ‖f + g‖ ^ p ≤ A := le_max_of_le_left (by nlinarith)
  calc ‖f + g‖ = (‖f + g‖ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hp0.ne').symm
    _ ≤ A ^ p⁻¹ := Real.rpow_le_rpow (by positivity) hadd (inv_nonneg.2 hp0.le)

/-- **Reflexivity of `DiskHardySpace p` for `1 < p`**: by uniform convexity and the Milman–Pettis
theorem, the canonical evaluation map into the continuous `ℂ`-linear bidual is surjective. -/
theorem surjective_inclusionInDoubleDual {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (DiskHardySpace p)) := by
  let _ : UniformConvexSpace (DiskHardySpace p) := uniformConvexSpace hp
  exact TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace

end UniformConvexity

/-! ### Section 2: Cauchy Integral Radial-Mean Pointwise Bound -/

section CauchyRadialBound

/-- **Cauchy radial-mean pointwise estimate**: for `f : DiskHardySpace p` and `‖z‖ < r < R < 1`,
`((R - r) / R) * ‖f z‖ ≤ radialMean 1 f R`. -/
theorem sub_div_mul_norm_apply_le_radialMean_one {p : ℝ}
    (f : DiskHardySpace p) {z : ℂ} {r R : ℝ}
    (hzr : ‖z‖ < r) (hrR : r < R) (hR1 : R < 1) :
    ((R - r) / R) * ‖f z‖ ≤ radialMean 1 f R := by
  have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  have hR0 : 0 < R := hr0.trans hrR
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hzR : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (hzr.trans hrR)
  have hd : DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R) :=
    f.differentiableOn.mono (closedBall_subset_ball hR1)
  have hci := hd.circleIntegral_sub_inv_smul hzR
  have hnorm_lhs : ‖∮ w in C(0, R), (w - z)⁻¹ • f w‖ = 2 * Real.pi * ‖f z‖ := by
    rw [hci, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  have hmap_eq : ∀ θ : ℝ,
      circleMap (0 : ℂ) R θ = (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := fun θ ↦ by
    rw [circleMap_zero, mul_comm Complex.I (θ : ℂ)]
  have hsub_ge : ∀ θ : ℝ, R - r ≤ ‖circleMap (0 : ℂ) R θ - z‖ := fun θ ↦ by
    have hnorm_cm : ‖circleMap (0 : ℂ) R θ‖ = R := by
      rw [norm_circleMap_zero, abs_of_pos hR0]
    linarith [norm_sub_norm_le (circleMap (0 : ℂ) R θ) z]
  have hcont_f : Continuous (fun θ : ℝ ↦
      ‖f ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :=
    (f.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))) fun θ ↦ by
        change (R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le,
          mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hR1).norm
  have hcont_int : Continuous (fun θ : ℝ ↦
      ‖deriv (circleMap (0 : ℂ) R) θ •
        ((circleMap (0 : ℂ) R θ - z)⁻¹ • f (circleMap (0 : ℂ) R θ))‖) := by
    have h1 : Continuous (fun θ : ℝ ↦ deriv (circleMap (0 : ℂ) R) θ) := by
      simp only [deriv_circleMap]
      exact Continuous.mul (f := circleMap (0 : ℂ) R) (g := fun _ ↦ Complex.I)
        (continuous_circleMap (0 : ℂ) R) continuous_const
    have h2 : Continuous (fun θ : ℝ ↦ (circleMap (0 : ℂ) R θ - z)⁻¹) :=
      Continuous.inv₀ (f := fun θ : ℝ ↦ circleMap (0 : ℂ) R θ - z)
        (Continuous.sub (f := circleMap (0 : ℂ) R) (g := fun _ ↦ z)
          (continuous_circleMap (0 : ℂ) R) continuous_const) fun θ h0 ↦ by
        have := hsub_ge θ; rw [h0, norm_zero] at this; linarith
    have h3 : Continuous (fun θ : ℝ ↦ f (circleMap (0 : ℂ) R θ)) :=
      f.continuousOn.comp_continuous (continuous_circleMap (0 : ℂ) R) fun θ ↦ by
        rw [hmap_eq, mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hR0.le, mul_comm Complex.I (θ : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hR1
    exact (h1.smul (h2.smul h3)).norm
  have hint_le : 2 * Real.pi * ‖f z‖ ≤
      (R / (R - r)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
    rw [← hnorm_lhs, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (hcont_int.intervalIntegrable _ _)
      ((hcont_f.const_mul _).intervalIntegrable _ _) fun θ _ ↦ ?_
    dsimp only
    rw [deriv_circleMap, norm_smul, norm_smul, norm_mul, norm_circleMap_zero,
      abs_of_pos hR0, Complex.norm_I, mul_one, norm_inv, hmap_eq θ]
    calc R * (‖(R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - z‖⁻¹ *
            ‖f ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖)
        ≤ R * ((R - r)⁻¹ * ‖f ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) := by
          gcongr
          rw [← hmap_eq θ]
          exact hsub_ge θ
      _ = (R / (R - r)) * ‖f ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
          rw [div_eq_mul_inv, mul_assoc]
  have hmean1 : radialMean 1 f R =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
    simpa only [Real.rpow_one] using radialMean_eq_intervalIntegral 1 f R
  rw [hmean1]
  have hscale : 0 ≤ ((R - r) / R) * (2 * Real.pi)⁻¹ := by positivity
  calc ((R - r) / R) * ‖f z‖
      = (((R - r) / R) * (2 * Real.pi)⁻¹) * (2 * Real.pi * ‖f z‖) := by
        field_simp [Real.two_pi_pos.ne', hR0.ne']
    _ ≤ (((R - r) / R) * (2 * Real.pi)⁻¹) * ((R / (R - r)) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖f ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖) :=
        mul_le_mul_of_nonneg_left hint_le hscale
    _ = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖f ((R : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ := by
        field_simp [Real.two_pi_pos.ne', hR0.ne', hRr.ne']

/-- For any `f : DiskHardySpace p` (`1 ≤ p`) and `0 ≤ R < 1`, the `L¹` radial mean is bounded by
the `H^p` norm: `radialMean 1 f R ≤ ‖f‖`. -/
theorem radialMean_one_le_norm {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) :
    radialMean 1 f R ≤ ‖f‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hR : R ∈ Set.Ico (0 : ℝ) 1 := ⟨hR0, hR1⟩
  rcases (norm_nonneg f).eq_or_lt with hf0 | hf0
  · have hzero : f = 0 := norm_eq_zero.mp hf0.symm
    subst hzero
    simp [radialMean_def]
  · have hw₁ : 0 ≤ p⁻¹ := inv_nonneg.mpr hp0.le
    have hw₂ : 0 ≤ 1 - p⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hp1)
    have hw : p⁻¹ + (1 - p⁻¹) = 1 := add_sub_cancel _ _
    have hint1 : Integrable (fun θ ↦ ‖f ((R : ℂ) * circleChar θ)‖) unitCircleMeasure := by
      simpa only [Real.rpow_one] using
        integrable_radialSlice_norm_rpow f.continuousOn zero_le_one hR
    have hintp : Integrable (fun θ ↦ ‖f ((R : ℂ) * circleChar θ)‖ ^ p) unitCircleMeasure :=
      integrable_radialSlice_norm_rpow f.continuousOn hp0.le hR
    have hpt : ∀ θ : AddCircle (1 : ℝ),
        ‖f ((R : ℂ) * circleChar θ)‖ / ‖f‖ ≤
          p⁻¹ * (‖f ((R : ℂ) * circleChar θ)‖ ^ p / ‖f‖ ^ p) + (1 - p⁻¹) := fun θ ↦ by
      set u := ‖f ((R : ℂ) * circleChar θ)‖ / ‖f‖
      have hu : 0 ≤ u := div_nonneg (norm_nonneg _) hf0.le
      have hgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
        (Real.rpow_nonneg hu p) zero_le_one hw
      rw [Real.rpow_rpow_inv hu hp0.ne', Real.one_rpow, mul_one, mul_one,
        Real.div_rpow (norm_nonneg _) hf0.le] at hgm
      exact hgm
    have hdiv_le : (∫ θ, ‖f ((R : ℂ) * circleChar θ)‖ / ‖f‖ ∂unitCircleMeasure) ≤ 1 := by
      calc ∫ θ, ‖f ((R : ℂ) * circleChar θ)‖ / ‖f‖ ∂unitCircleMeasure
          ≤ ∫ θ, (p⁻¹ * (‖f ((R : ℂ) * circleChar θ)‖ ^ p / ‖f‖ ^ p) + (1 - p⁻¹))
              ∂unitCircleMeasure :=
            integral_mono (hint1.div_const _)
              (((hintp.div_const _).const_mul _).add (integrable_const _)) hpt
        _ = p⁻¹ * (radialMean p f R / ‖f‖ ^ p) + (1 - p⁻¹) := by
            rw [integral_add ((hintp.div_const _).const_mul _) (integrable_const _),
              integral_const_mul, integral_div, ← radialMean_def]
            simp [MeasureTheory.probReal_univ]
        _ ≤ p⁻¹ * 1 + (1 - p⁻¹) := by
            gcongr
            exact (div_le_one (Real.rpow_pos_of_pos hf0 p)).mpr (radialMean_le_norm_rpow f hR)
        _ = 1 := by ring
    rw [integral_div] at hdiv_le
    have hmean1 : radialMean 1 f R = ∫ θ, ‖f ((R : ℂ) * circleChar θ)‖ ∂unitCircleMeasure := by
      simp [radialMean_def]
    rw [hmean1]
    exact (div_le_one hf0).mp hdiv_le

/-- **Interior Cauchy norm estimate**: for `f : DiskHardySpace p` (`1 ≤ p`) and `‖z‖ < r < R < 1`,
`((R - r) / R) * ‖f z‖ ≤ ‖f‖`. -/
theorem sub_div_mul_norm_apply_le_norm {p : ℝ} [Fact (1 ≤ p)] (f : DiskHardySpace p)
    {z : ℂ} {r R : ℝ} (hzr : ‖z‖ < r) (hrR : r < R) (hR1 : R < 1) :
    ((R - r) / R) * ‖f z‖ ≤ ‖f‖ :=
  (sub_div_mul_norm_apply_le_radialMean_one f hzr hrR hR1).trans
    (radialMean_one_le_norm f (((norm_nonneg z).trans_lt (hzr.trans hrR)).le) hR1)

end CauchyRadialBound

/-! ### Section 3: Bounded Analytic Multiplication Operators on `DiskHardySpace p` -/

section Multiplier

private lemma supNorm_nonneg {ψ : ℂ → ℂ}
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)) :
    0 ≤ sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1) :=
  (norm_nonneg (ψ 0)).trans (le_csSup hψ_bdd ⟨0, mem_ball_self zero_lt_one, rfl⟩)

private lemma norm_apply_le_supNorm {ψ : ℂ → ℂ}
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖ψ z‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1) :=
  le_csSup hψ_bdd ⟨z, hz, rfl⟩

private lemma radialMean_mul_le {p : ℝ} [Fact (1 ≤ p)] {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    (f : DiskHardySpace p) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    radialMean p (fun z ↦ ψ z * f z) r ≤
      (sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1) * ‖f‖) ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  set M := sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)
  have hM0 : 0 ≤ M := supNorm_nonneg hψ_bdd
  have hint_mul : Integrable (fun θ ↦ ‖(fun z ↦ ψ z * f z) ((r : ℂ) * circleChar θ)‖ ^ p)
      unitCircleMeasure :=
    integrable_radialSlice_norm_rpow (hψ_diff.continuousOn.mul f.continuousOn) hp0.le hr
  have hint_f : Integrable (fun θ ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ p) unitCircleMeasure :=
    integrable_radialSlice_norm_rpow f.continuousOn hp0.le hr
  rw [radialMean_def, Real.mul_rpow hM0 (norm_nonneg f)]
  calc ∫ θ, ‖ψ ((r : ℂ) * circleChar θ) * f ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure
      ≤ ∫ θ, M ^ p * ‖f ((r : ℂ) * circleChar θ)‖ ^ p ∂unitCircleMeasure := by
        refine integral_mono hint_mul (hint_f.const_mul _) fun θ ↦ ?_
        rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _)
            (norm_apply_le_supNorm hψ_bdd (mul_circleChar_mem_ball hr θ)) hp0.le)
          (Real.rpow_nonneg (norm_nonneg _) p)
    _ = M ^ p * radialMean p f r := by rw [integral_const_mul, ← radialMean_def]
    _ ≤ M ^ p * ‖f‖ ^ p :=
        mul_le_mul_of_nonneg_left (radialMean_le_norm_rpow f hr) (Real.rpow_nonneg hM0 p)

/-- Pointwise multiplication by a bounded holomorphic function on `Metric.ball (0 : ℂ) 1` preserves
`SatisfiesHardyBound p`. -/
theorem satisfiesHardyBound_mul {p : ℝ} [Fact (1 ≤ p)] {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    (f : DiskHardySpace p) :
    SatisfiesHardyBound p (fun z ↦ ψ z * f z) :=
  (satisfiesHardyBound_iff p _).mpr
    ⟨(sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1) * ‖f‖) ^ p,
      fun _ hr ↦ radialMean_mul_le hψ_diff hψ_bdd f hr⟩

/-- Bounded complex-linear multiplication operator `M_ψ f(z) = ψ(z) f(z)` on `DiskHardySpace p`
(`1 ≤ p`) associated with a bounded holomorphic multiplier `ψ` on `Metric.ball (0 : ℂ) 1`. -/
noncomputable def mulOp (p : ℝ) [Fact (1 ≤ p)] (ψ : ℂ → ℂ)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfDifferentiableOn (fun z ↦ ψ z * f z)
        (hψ_diff.mul f.differentiableOn) (satisfiesHardyBound_mul hψ_diff hψ_bdd f)
      map_add' := fun f g ↦ ext fun z hz ↦ by
        rw [add_apply, mkOfDifferentiableOn_apply_of_mem _ _ hz,
          mkOfDifferentiableOn_apply_of_mem _ _ hz, mkOfDifferentiableOn_apply_of_mem _ _ hz,
          add_apply, mul_add]
      map_smul' := fun c f ↦ ext fun z hz ↦ by
        rw [RingHom.id_apply, smul_apply, mkOfDifferentiableOn_apply_of_mem _ _ hz,
          mkOfDifferentiableOn_apply_of_mem _ _ hz, smul_apply, mul_left_comm] }
    (sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine norm_le_of_forall_radialMean_le _
        (mul_nonneg (supNorm_nonneg hψ_bdd) (norm_nonneg f)) fun r hr ↦ ?_
      have hcongr :
          radialMean p (mkOfDifferentiableOn (fun z ↦ ψ z * f z)
            (hψ_diff.mul f.differentiableOn) (satisfiesHardyBound_mul hψ_diff hψ_bdd f)) r =
          radialMean p (fun z ↦ ψ z * f z) r :=
        integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only
          rw [mkOfDifferentiableOn_apply_of_mem _ _ (mul_circleChar_mem_ball hr θ)])
      rw [hcongr]
      exact radialMean_mul_le hψ_diff hψ_bdd f hr)

/-- Definitional expansion of `Complex.DiskHardySpace.mulOp`. -/
lemma mulOp_def (p : ℝ) [Fact (1 ≤ p)] (ψ : ℂ → ℂ)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    (f : DiskHardySpace p) :
    mulOp p ψ hψ_diff hψ_bdd f =
      mkOfDifferentiableOn (fun z ↦ ψ z * f z)
        (hψ_diff.mul f.differentiableOn) (satisfiesHardyBound_mul hψ_diff hψ_bdd f) := rfl

@[simp, grind =]
theorem mulOp_apply_of_mem {p : ℝ} [Fact (1 ≤ p)] {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mulOp p ψ hψ_diff hψ_bdd f z = ψ z * f z := by
  rw [mulOp_def]
  exact mkOfDifferentiableOn_apply_of_mem _ _ hz

@[simp]
theorem mulOp_apply_of_notMem {p : ℝ} [Fact (1 ≤ p)] {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    mulOp p ψ hψ_diff hψ_bdd f z = 0 := by
  rw [mulOp_def]
  exact mkOfDifferentiableOn_apply_of_notMem _ _ hz

/-- Multiplication by the constant function `1` is the identity operator on `DiskHardySpace p`. -/
@[simp]
theorem mulOp_one (p : ℝ) [Fact (1 ≤ p)]
    (h1_diff : DifferentiableOn ℂ (1 : ℂ → ℂ) (Metric.ball (0 : ℂ) 1))
    (h1_bdd : BddAbove ((fun z ↦ ‖(1 : ℂ → ℂ) z‖) '' Metric.ball (0 : ℂ) 1)) :
    mulOp p (1 : ℂ → ℂ) h1_diff h1_bdd = ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  ext f z hz
  rw [mulOp_apply_of_mem h1_diff h1_bdd f hz, Pi.one_apply, one_mul,
    ContinuousLinearMap.id_apply]

/-- Multiplication by a constant function `fun _ ↦ c` equals `c • id` on `DiskHardySpace p`. -/
theorem mulOp_const (p : ℝ) [Fact (1 ≤ p)] (c : ℂ)
    (hc_diff : DifferentiableOn ℂ (fun _ : ℂ ↦ c) (Metric.ball (0 : ℂ) 1))
    (hc_bdd : BddAbove ((fun z ↦ ‖(fun _ : ℂ ↦ c) z‖) '' Metric.ball (0 : ℂ) 1)) :
    mulOp p (fun _ : ℂ ↦ c) hc_diff hc_bdd =
      c • ContinuousLinearMap.id ℂ (DiskHardySpace p) := by
  ext f z hz
  rw [mulOp_apply_of_mem hc_diff hc_bdd f hz, _root_.smul_apply,
    ContinuousLinearMap.id_apply, smul_apply]

/-- Multiplicativity of `mulOp`: `M_{ψ₁ * ψ₂} = M_{ψ₁} ∘ M_{ψ₂}` on `DiskHardySpace p`. -/
theorem mulOp_mul (p : ℝ) [Fact (1 ≤ p)] (ψ₁ ψ₂ : ℂ → ℂ)
    (h₁_diff : DifferentiableOn ℂ ψ₁ (Metric.ball (0 : ℂ) 1))
    (h₁_bdd : BddAbove ((fun z ↦ ‖ψ₁ z‖) '' Metric.ball (0 : ℂ) 1))
    (h₂_diff : DifferentiableOn ℂ ψ₂ (Metric.ball (0 : ℂ) 1))
    (h₂_bdd : BddAbove ((fun z ↦ ‖ψ₂ z‖) '' Metric.ball (0 : ℂ) 1))
    (h_diff : DifferentiableOn ℂ (ψ₁ * ψ₂) (Metric.ball (0 : ℂ) 1))
    (h_bdd : BddAbove ((fun z ↦ ‖(ψ₁ * ψ₂) z‖) '' Metric.ball (0 : ℂ) 1)) :
    mulOp p (ψ₁ * ψ₂) h_diff h_bdd =
      (mulOp p ψ₁ h₁_diff h₁_bdd).comp (mulOp p ψ₂ h₂_diff h₂_bdd) := by
  ext f z hz
  rw [mulOp_apply_of_mem h_diff h_bdd f hz, Pi.mul_apply, ContinuousLinearMap.comp_apply,
    mulOp_apply_of_mem h₁_diff h₁_bdd _ hz, mulOp_apply_of_mem h₂_diff h₂_bdd f hz, mul_assoc]

/-- **Banach-space adjoint eigenvalue identity**: precomposing point evaluation `evalCLM p z hz`
with `mulOp p ψ hψ_diff hψ_bdd` scales `evalCLM p z hz` by `ψ z`. -/
theorem precomp_mulOp_evalCLM (p : ℝ) [Fact (1 ≤ p)] (ψ : ℂ → ℂ)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (ContinuousLinearMap.precomp ℂ (mulOp p ψ hψ_diff hψ_bdd)) (evalCLM p z hz) =
      ψ z • evalCLM p z hz := by
  ext f
  rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, evalCLM_apply,
    mulOp_apply_of_mem hψ_diff hψ_bdd f hz, _root_.smul_apply, evalCLM_apply,
    smul_eq_mul]

/-- Pointwise norm estimate `‖mulOp p ψ hψ_diff hψ_bdd f‖ ≤ sSup (‖ψ ·‖ '' ball 0 1) * ‖f‖`. -/
theorem norm_mulOp_apply_le {p : ℝ} [Fact (1 ≤ p)] {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    (f : DiskHardySpace p) :
    ‖mulOp p ψ hψ_diff hψ_bdd f‖ ≤
      sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1) * ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (supNorm_nonneg hψ_bdd) _ |>.trans_eq rfl |> fun h ↦
    (mulOp p ψ hψ_diff hψ_bdd).le_of_opNorm_le h f

/-- **Upper operator-norm bound** for analytic multiplication operators on `DiskHardySpace p`:
`‖mulOp p ψ hψ_diff hψ_bdd‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)`. -/
theorem norm_mulOp_le (p : ℝ) [Fact (1 ≤ p)] (ψ : ℂ → ℂ)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)) :
    ‖mulOp p ψ hψ_diff hψ_bdd‖ ≤ sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1) :=
  LinearMap.mkContinuous_norm_le _ (supNorm_nonneg hψ_bdd) _

/-- At every interior point `z ∈ Metric.ball (0 : ℂ) 1`, `‖ψ z‖` is bounded above by the operator
norm `‖mulOp p ψ hψ_diff hψ_bdd‖`. -/
theorem le_norm_mulOp_of_mem (p : ℝ) [Fact (1 ≤ p)] (ψ : ℂ → ℂ)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖ψ z‖ ≤ ‖mulOp p ψ hψ_diff hψ_bdd‖ := by
  have hev_ne : evalCLM p z hz ≠ 0 := fun h0 ↦ by
    have h1 : evalCLM p z hz (monomial p 0) = 0 := by rw [h0]; rfl
    rw [evalCLM_apply, monomial_apply_of_mem 0 hz, pow_zero] at h1
    exact one_ne_zero h1
  have hev_pos : 0 < ‖evalCLM p z hz‖ := norm_pos_iff.mpr hev_ne
  have hadj := congrArg norm (precomp_mulOp_evalCLM p ψ hψ_diff hψ_bdd hz)
  rw [ContinuousLinearMap.precomp_apply, norm_smul] at hadj
  have hle : ‖ψ z‖ * ‖evalCLM p z hz‖ ≤
      ‖evalCLM p z hz‖ * ‖mulOp p ψ hψ_diff hψ_bdd‖ :=
    hadj.symm.trans_le ((evalCLM p z hz).opNorm_comp_le (mulOp p ψ hψ_diff hψ_bdd))
  exact le_of_mul_le_mul_right (hle.trans_eq (mul_comm _ _)) hev_pos

/-- **Exact operator norm** of an analytic multiplication operator on `DiskHardySpace p`:
`‖mulOp p ψ hψ_diff hψ_bdd‖ = sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)`. -/
theorem norm_mulOp_eq (p : ℝ) [Fact (1 ≤ p)] (ψ : ℂ → ℂ)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hψ_bdd : BddAbove ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1)) :
    ‖mulOp p ψ hψ_diff hψ_bdd‖ = sSup ((fun z ↦ ‖ψ z‖) '' Metric.ball (0 : ℂ) 1) := by
  refine le_antisymm (norm_mulOp_le p ψ hψ_diff hψ_bdd) ?_
  refine csSup_le ⟨‖ψ 0‖, 0, mem_ball_self zero_lt_one, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact le_norm_mulOp_of_mem p ψ hψ_diff hψ_bdd hz

end Multiplier

end Complex.DiskHardySpace
