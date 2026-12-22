/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FreeBoundary.Rescaling
public import TauCeti.Analysis.PDE.Regularity.HarmonicReplacement
public import TauCeti.MeasureTheory.Function.Campanato

import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Average.Oscillation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Campanato Perturbation Regularity for Perturbed Dirichlet Minimizers

Establishes Campanato's interior oscillation decay and $C^{0,\alpha}$ Hölder regularity theory
for local minimizers of quadratically growing perturbations of the Dirichlet energy
$$\mathcal{F}_\delta(v, B_1(0)) =
  \int_{B_1(0)} \left(\|\nabla v(x)\|^2 + \delta F(x, v(x))\right) dx$$
in arbitrary dimension $d \ge 1$, where $0 \le F(x, z) \le K(1 + z^2)$ for $K \ge 1$ and
small $\delta > 0$, together with an explicit non-constant minimizer benchmark.

## Main declarations

All declarations are in the `PDE` namespace:

* `exists_setAverage_ball_sub_sq_le_of_isPerturbedDirichletMinimizer`: one-step Campanato
  $L^2$-oscillation decay for perturbed Dirichlet minimizers on
  `TauCeti.unitBallOpens (EuclideanSpace ℝ (Fin d))`.
* `exists_holderOnWith_preciseRepresentative_of_isPerturbedDirichletMinimizer`: all-scales
  Campanato oscillation decay, uniform interior $L^\infty$ bound, and interior $C^{0,\alpha}$
  Hölder regularity on `closedBall 0 (1 / 2)`.
* `exists_nonconstant_isPerturbedDirichletMinimizer_unitBall`: explicit non-constant affine
  minimizer witness $u(x) = \frac{1}{2} x_{i_0}$ with zero potential energy in every dimension
  $d \ge 1$.

## References

* Kunyi (Mark) Ma, *A Short Proof of Optimal Regularity for minimizers of the Alt-Phillips
  Problem*, arXiv:2607.08685 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
  TauCeti.MeasureTheory TauCeti.PDE
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace PDE

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma coe_unitBallOpens_subset_ball (d : ℕ) :
    (unitBallOpens (Euc d) : Set (Euc d)) ⊆ Metric.ball 0 1 := by
  rw [coe_unitBallOpens]

private lemma volume_unitBallOpens_ne_top (d : ℕ) :
    volume (unitBallOpens (Euc d) : Set (Euc d)) ≠ ⊤ := by
  rw [coe_unitBallOpens]; exact measure_ball_lt_top.ne

private lemma isBounded_unitBallOpens (d : ℕ) :
    Bornology.IsBounded (unitBallOpens (Euc d) : Set (Euc d)) := by
  rw [coe_unitBallOpens]; exact Metric.isBounded_ball

private lemma memLp_value_ball_one {d : ℕ} (u : W1p volume (unitBallOpens (Euc d)) 2) :
    MemLp (W1p.value u) 2 (volume.restrict (Metric.ball (0 : Euc d) 1)) := by
  simpa only [coe_unitBallOpens] using Lp.memLp (W1p.value u)

private lemma w1p_value_sub {d : ℕ} (a b : W1p volume (unitBallOpens (Euc d)) 2) :
    W1p.value (a - b) = W1p.value a - W1p.value b :=
  map_sub _ a b

private lemma ae_restrict_ball_of_unitBallOpens {d : ℕ} {α : Type*} {f g : Euc d → α}
    (h : f =ᵐ[volume.restrict (unitBallOpens (Euc d))] g) :
    f =ᵐ[volume.restrict (Metric.ball (0 : Euc d) 1)] g := by
  rwa [coe_unitBallOpens] at h

private lemma setIntegral_unitBallOpens_eq_ball {d : ℕ} (g : Euc d → ℝ) :
    ∫ x in (unitBallOpens (Euc d) : Set (Euc d)), g x =
      ∫ x in Metric.ball (0 : Euc d) 1, g x := by
  rw [coe_unitBallOpens]

/-! ### One-step Campanato decay -/

section OneStepDecay

private def campanatoStepRho (d : ℕ) (α : ℝ) : ℝ :=
  (12 * (2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2) + 4) ^ (-(2 - 2 * α)⁻¹)

private lemma campanatoStepRho_pos (d : ℕ) (α : ℝ) : 0 < campanatoStepRho d α :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma campanatoStepRho_lt_half (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    campanatoStepRho d α < 1 / 2 := by
  set A : ℝ := 12 * (2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2) + 4
  have hA : 4 < A := by
    dsimp only [A]; linarith [show 0 < 12 * (2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2) by positivity]
  have hexp : (1 / 2 : ℝ) < (2 - 2 * α)⁻¹ := by
    rw [one_div, inv_lt_inv₀ zero_lt_two (by linarith)]; linarith
  have hpow : (2 : ℝ) < A ^ (2 - 2 * α)⁻¹ :=
    calc (2 : ℝ) = 4 ^ (1 / 2 : ℝ) := by norm_num
      _ < A ^ (1 / 2 : ℝ) := Real.rpow_lt_rpow (by norm_num) hA (by norm_num)
      _ < A ^ (2 - 2 * α)⁻¹ := Real.rpow_lt_rpow_of_exponent_lt (by linarith) hexp
  rw [campanatoStepRho, Real.rpow_neg (by positivity), one_div,
    inv_lt_inv₀ (by positivity) zero_lt_two]; exact hpow

private lemma campanatoStepRho_decay_bound (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    6 * (2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2) * campanatoStepRho d α ^ (2 - 2 * α) ≤ 1 / 2 := by
  set D : ℝ := 2 ^ (3 * d + 8) * ((d : ℝ) + 1) ^ 2
  have hrpow : campanatoStepRho d α ^ (2 - 2 * α) = (12 * D + 4)⁻¹ := by
    rw [campanatoStepRho, ← Real.rpow_mul (by positivity), neg_mul,
      inv_mul_cancel₀ (by linarith), Real.rpow_neg_one]
  rw [hrpow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith

private def campanatoStepBound (d : ℕ) (α : ℝ) : ℝ :=
  2 * campanatoStepRho d α ^ (-(d : ℝ) / 2)

private lemma one_le_campanatoStepBound (d : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 ≤ campanatoStepBound d α := by
  have hρ0 := campanatoStepRho_pos d α
  have hρ1 : campanatoStepRho d α < 1 := (campanatoStepRho_lt_half d hα0 hα1).trans (by norm_num)
  have h1 : 1 ≤ campanatoStepRho d α ^ (-(d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hρ0.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hρ0 _)).2
      (Real.rpow_le_one hρ0.le hρ1.le (by positivity))
  rw [campanatoStepBound]; linarith

private def campanatoStepDelta (d : ℕ) (α K : ℝ) : ℝ :=
  campanatoStepRho d α ^ ((d : ℝ) + 2 * α) / (96 * K)

private lemma campanatoStepDelta_mem_Ioo (d : ℕ) {α K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hK : 1 ≤ K) :
    campanatoStepDelta d α K ∈ Set.Ioo 0 1 := by
  have hρ0 := campanatoStepRho_pos d α
  have hρ1 : campanatoStepRho d α < 1 := (campanatoStepRho_lt_half d hα0 hα1).trans (by norm_num)
  have hpow0 := Real.rpow_pos_of_pos hρ0 ((d : ℝ) + 2 * α)
  have hpow1 := Real.rpow_le_one hρ0.le hρ1.le (by positivity : 0 ≤ (d : ℝ) + 2 * α)
  refine ⟨div_pos hpow0 (by positivity), ?_⟩
  rw [campanatoStepDelta, div_lt_one (by positivity)]; linarith

private lemma inner_gradient_harmonic_sub_eq_zero (n : ℕ)
    {w h : W1p volume (unitBallOpens (Euc (n + 1))) 2}
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (Euc (n + 1))) 2)
    (hh_harm : ∀ φ : W1p0 volume (unitBallOpens (Euc (n + 1))) 2,
      energyFormH1 (fun _ => 1) 0 0 h φ = 0) :
    ⟪W1p.gradient h, W1p.gradient (w - h)⟫_ℝ = 0 := by
  rw [L2.inner_def]
  have h0 := hh_harm ⟨w - h, hwh⟩
  rw [energyFormH1_zero_zero_eq_setIntegral] at h0
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h0
  simp [EuclideanSpace.inner_eq_star_dotProduct]

private lemma norm_gradient_sub_sq_le_of_harmonic_replacement (n : ℕ)
    {F : Euc (n + 1) → ℝ → ℝ} (hF_meas : Measurable (Function.uncurry F))
    {δ K : ℝ} (hδ0 : 0 < δ) (hF_bd : ∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2))
    {w h : W1p volume (unitBallOpens (Euc (n + 1))) 2}
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (Euc (n + 1))) 2)
    (hh_harm : ∀ φ : W1p0 volume (unitBallOpens (Euc (n + 1))) 2,
      energyFormH1 (fun _ => 1) 0 0 h φ = 0)
    (hw_min : IsPerturbedDirichletMinimizer F δ (unitBallOpens (Euc (n + 1))) w) :
    ‖W1p.gradient (w - h)‖ ^ 2 ≤
      δ * ∫ x in unitBallOpens (Euc (n + 1)), F x (W1p.value h x) := by
  have hB1_lt := volume_unitBallOpens_ne_top (n + 1)
  have hinner0 := inner_gradient_harmonic_sub_eq_zero n hwh hh_harm
  have hpyth : ‖W1p.gradient w‖ ^ 2 = ‖W1p.gradient h‖ ^ 2 + ‖W1p.gradient (w - h)‖ ^ 2 := by
    have hw_split : W1p.gradient w = W1p.gradient h + W1p.gradient (w - h) :=
      eq_add_of_sub_eq' (map_sub _ w h).symm
    rw [hw_split, norm_add_sq_real, hinner0]; ring
  have hhw : h - w ∈ w1p0Submodule volume (unitBallOpens (Euc (n + 1))) 2 := by
    rw [← neg_sub]
    exact Submodule.neg_mem (w1p0Submodule volume (unitBallOpens (Euc (n + 1))) 2).toSubmodule hwh
  have henergy := hw_min.le_of_sub_mem hhw
  rw [perturbedDirichletEnergy_eq_norm_gradient_sq_add F δ (unitBallOpens (Euc (n + 1))) w
      (integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq hB1_lt hF_meas hF_bd w),
    perturbedDirichletEnergy_eq_norm_gradient_sq_add F δ (unitBallOpens (Euc (n + 1))) h
      (integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq hB1_lt hF_meas hF_bd h)] at henergy
  have hw_F_nonneg : 0 ≤ δ * ∫ x in unitBallOpens (Euc (n + 1)), F x (W1p.value w x) :=
    mul_nonneg hδ0.le (setIntegral_nonneg
      (unitBallOpens (Euc (n + 1))).isOpen.measurableSet fun x _ => (hF_bd x _).1)
  linarith

private lemma setIntegral_comp_value_le_mul (n : ℕ)
    {F : Euc (n + 1) → ℝ → ℝ} {K : ℝ}
    (hF_bd : ∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2))
    (h : W1p volume (unitBallOpens (Euc (n + 1))) 2) :
    ∫ x in unitBallOpens (Euc (n + 1)), F x (W1p.value h x) ≤
      K * (volume.real (Metric.ball (0 : Euc (n + 1)) 1) + ‖W1p.value h‖ ^ 2) := by
  have hB1_lt := volume_unitBallOpens_ne_top (n + 1)
  have hdom : IntegrableOn (fun x => K * (1 + (W1p.value h x) ^ 2))
      (unitBallOpens (Euc (n + 1))) volume :=
    ((integrableOn_const hB1_lt).add (Lp.memLp (W1p.value h)).integrable_sq).const_mul K
  calc ∫ x in unitBallOpens (Euc (n + 1)), F x (W1p.value h x)
      ≤ ∫ x in unitBallOpens (Euc (n + 1)), K * (1 + (W1p.value h x) ^ 2) :=
        integral_mono_of_nonneg (ae_of_all _ fun x => (hF_bd x _).1) hdom
          (ae_of_all _ fun x => (hF_bd x _).2)
    _ = K * (volume.real (Metric.ball (0 : Euc (n + 1)) 1) + ‖W1p.value h‖ ^ 2) := by
        have hnorm_sq : ∫ x in (unitBallOpens (Euc (n + 1)) : Set (Euc (n + 1))),
            (W1p.value h x) ^ 2 = ‖W1p.value h‖ ^ 2 := by
          rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value h)]
          simp only [Real.norm_eq_abs, sq_abs]
        have hvol_eq : volume.real (unitBallOpens (Euc (n + 1)) : Set (Euc (n + 1))) =
            volume.real (Metric.ball (0 : Euc (n + 1)) 1) := by
          rw [coe_unitBallOpens]
        rw [integral_const_mul, integral_add (integrableOn_const hB1_lt)
          (Lp.memLp (W1p.value h)).integrable_sq, setIntegral_const, smul_eq_mul, mul_one,
          hvol_eq, hnorm_sq]

private lemma harmonic_replacement_real_algebra {δ K V₁ gw vh vwh vw : ℝ}
    (hδ0 : 0 < δ) (hK0 : 0 ≤ K) (h48 : 48 * δ * K ≤ 1) (hV₁ : 0 < V₁)
    (hgw0 : 0 ≤ gw) (hvw : vw ≤ V₁) (hvwh : vwh ≤ 4 * gw)
    (hvh : vh ≤ 2 * vw + 2 * vwh) (hgrad : gw ≤ δ * K * (V₁ + vh)) :
    vwh ≤ 24 * δ * K * V₁ ∧ vh ≤ 3 * V₁ := by
  have hδK0 : 0 ≤ δ * K := mul_nonneg hδ0.le hK0
  have h1 : gw ≤ 3 * δ * K * V₁ + 8 * δ * K * gw :=
    calc gw ≤ δ * K * (V₁ + vh) := hgrad
      _ ≤ δ * K * (V₁ + (2 * V₁ + 2 * (4 * gw))) := by gcongr; linarith
      _ = 3 * δ * K * V₁ + 8 * δ * K * gw := by ring
  have h8 : 8 * δ * K ≤ 1 / 2 := by
    have : (8 : ℝ) * (δ * K) ≤ 1 / 2 := by linarith
    linarith
  have h8gw : 8 * δ * K * gw ≤ (1 / 2) * gw :=
    mul_le_mul_of_nonneg_right h8 hgw0
  have hgw_bd : gw ≤ 6 * δ * K * V₁ := by linarith
  have hvwh_bd : vwh ≤ 24 * δ * K * V₁ := by linarith
  have h24 : 24 * δ * K ≤ 1 / 2 := by
    have : (24 : ℝ) * (δ * K) ≤ 1 / 2 := by linarith
    linarith
  have h24V : 24 * δ * K * V₁ ≤ (1 / 2) * V₁ :=
    mul_le_mul_of_nonneg_right h24 hV₁.le
  exact ⟨hvwh_bd, by linarith⟩

private lemma harmonic_replacement_norm_sq_bounds (n : ℕ)
    {δ K : ℝ} (hδ0 : 0 < δ) (hK0 : 0 ≤ K) (h48δK : 48 * δ * K ≤ 1)
    {w h : W1p volume (unitBallOpens (Euc (n + 1))) 2}
    (hwh : w - h ∈ w1p0Submodule volume (unitBallOpens (Euc (n + 1))) 2)
    (hw_L2 : (⨍ x in Metric.ball (0 : Euc (n + 1)) 1, (W1p.value w x) ^ 2 ∂volume) ≤ 1)
    (hgrad_diff_le : ‖W1p.gradient (w - h)‖ ^ 2 ≤
      δ * K * (volume.real (Metric.ball (0 : Euc (n + 1)) 1) + ‖W1p.value h‖ ^ 2)) :
    ‖W1p.value (w - h)‖ ^ 2 ≤ 24 * δ * K * volume.real (Metric.ball (0 : Euc (n + 1)) 1) ∧
      ‖W1p.value h‖ ^ 2 ≤ 3 * volume.real (Metric.ball (0 : Euc (n + 1)) 1) := by
  set V₁ : ℝ := volume.real (Metric.ball (0 : Euc (n + 1)) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  have hw_val_sq : ‖W1p.value w‖ ^ 2 ≤ V₁ := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value w)]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [setIntegral_unitBallOpens_eq_ball (fun x => (W1p.value w x) ^ 2)]
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hV₁_pos] at hw_L2; linarith
  have hpoincare : ‖W1p.value (w - h)‖ ^ 2 ≤ 4 * ‖W1p.gradient (w - h)‖ ^ 2 := by
    have hp := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (coe_unitBallOpens_subset_ball (n + 1)) hwh
    rw [mul_one] at hp
    nlinarith [norm_nonneg (W1p.value (w - h)), norm_nonneg (W1p.gradient (w - h))]
  have hh_val_sq : ‖W1p.value h‖ ^ 2 ≤ 2 * ‖W1p.value w‖ ^ 2 + 2 * ‖W1p.value (w - h)‖ ^ 2 := by
    have hh_eq : W1p.value h = W1p.value w - W1p.value (w - h) := by
      rw [w1p_value_sub, sub_sub_cancel]
    have htri : ‖W1p.value h‖ ≤ ‖W1p.value w‖ + ‖W1p.value (w - h)‖ := by
      rw [hh_eq]; exact norm_sub_le _ _
    have h1 : ‖W1p.value h‖ ^ 2 ≤ (‖W1p.value w‖ + ‖W1p.value (w - h)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖W1p.value w‖ + ‖W1p.value (w - h)‖) ^ 2 ≤
        2 * ‖W1p.value w‖ ^ 2 + 2 * ‖W1p.value (w - h)‖ ^ 2 := by
      linarith [sq_nonneg (‖W1p.value w‖ - ‖W1p.value (w - h)‖)]
    exact h1.trans h2
  exact harmonic_replacement_real_algebra hδ0 hK0 h48δK hV₁_pos
    (sq_nonneg _) hw_val_sq hpoincare hh_val_sq hgrad_diff_le

private lemma exists_harmonic_replacement_bounds (n : ℕ)
    {F : Euc (n + 1) → ℝ → ℝ} (hF_meas : Measurable (Function.uncurry F))
    {δ K : ℝ} (hδ0 : 0 < δ) (hK0 : 0 ≤ K) (h48δK : 48 * δ * K ≤ 1)
    (hF_bd : ∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2))
    {w : W1p volume (unitBallOpens (Euc (n + 1))) 2}
    (hw_L2 : (⨍ x in Metric.ball (0 : Euc (n + 1)) 1, (W1p.value w x) ^ 2 ∂volume) ≤ 1)
    (hw_min : IsPerturbedDirichletMinimizer F δ (unitBallOpens (Euc (n + 1))) w) :
    ∃ (h : W1p volume (unitBallOpens (Euc (n + 1))) 2) (H : Euc (n + 1) → ℝ),
      HarmonicOnNhd H (Metric.ball 0 1) ∧
      (W1p.value h : Euc (n + 1) → ℝ) =ᵐ[volume.restrict (Metric.ball 0 1)] H ∧
      ‖W1p.value (w - h)‖ ^ 2 ≤ 24 * δ * K * volume.real (Metric.ball (0 : Euc (n + 1)) 1) ∧
      ‖W1p.value h‖ ^ 2 ≤ 3 * volume.real (Metric.ball (0 : Euc (n + 1)) 1) := by
  obtain ⟨h, hwh, hh_harm, ⟨H, hH_harm, hH_ae⟩, _⟩ :=
    exists_sub_mem_w1p0Submodule_harmonicOnNhd_ae_eq_of_subset_ball
      (coe_unitBallOpens_subset_ball (n + 1)) w
  rw [coe_unitBallOpens] at hH_harm
  have hgrad_le :=
    (norm_gradient_sub_sq_le_of_harmonic_replacement n hF_meas hδ0 hF_bd hwh hh_harm hw_min).trans
      ((mul_le_mul_of_nonneg_left (setIntegral_comp_value_le_mul n hF_bd h) hδ0.le).trans_eq
        (mul_assoc δ K _).symm)
  obtain ⟨h1, h2⟩ := harmonic_replacement_norm_sq_bounds n hδ0 hK0 h48δK hwh hw_L2 hgrad_le
  exact ⟨h, H, hH_harm, ae_restrict_ball_of_unitBallOpens hH_ae, h1, h2⟩

private theorem exists_setAverage_ball_sub_sq_le_explicit
    {d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ} (hK : 1 ≤ K) :
    ∀ {F : Euc d → ℝ → ℝ}, Measurable (Function.uncurry F) →
      ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 (campanatoStepDelta d α K) →
      ∀ {w : W1p volume (unitBallOpens (Euc d)) 2},
        (⨍ x in Metric.ball (0 : Euc d) 1, (W1p.value w x) ^ 2 ∂volume) ≤ 1 →
        IsPerturbedDirichletMinimizer F δ (unitBallOpens (Euc d)) w →
        (∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2)) →
        ∃ m : ℝ, |m| ≤ campanatoStepBound d α ∧
          (1 / campanatoStepRho d α ^ (2 * α)) *
            ⨍ x in Metric.ball (0 : Euc d) (campanatoStepRho d α),
              (W1p.value w x - m) ^ 2 ∂volume ≤ 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_eq_add_one] at hn
  subst hn
  set ρ := campanatoStepRho (n + 1) α
  set M := campanatoStepBound (n + 1) α
  set δ₁ := campanatoStepDelta (n + 1) α K
  have hρ0 : 0 < ρ := campanatoStepRho_pos (n + 1) α
  have hρ1 : ρ < 1 := (campanatoStepRho_lt_half (n + 1) hα0 hα1).trans (by norm_num)
  intro F hF_meas δ hδ w hw_L2 hw_min hF_bd
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ ≤ δ₁ := hδ.2
  have hρ_pow_le : ρ ^ ((n + 1 : ℕ) + 2 * α) ≤ 1 :=
    Real.rpow_le_one hρ0.le hρ1.le (by positivity)
  have h48δK : 48 * δ * K ≤ 1 :=
    calc 48 * δ * K ≤ 48 * δ₁ * K := by gcongr
      _ = ρ ^ ((n + 1 : ℕ) + 2 * α) / 2 := by
          simp only [δ₁, campanatoStepDelta]; field_simp [hK]; ring
      _ ≤ 1 / 2 := by gcongr
      _ ≤ 1 := by norm_num
  set V₁ : ℝ := volume.real (Metric.ball (0 : Euc (n + 1)) 1)
  have hV₁_pos : 0 < V₁ := measureReal_ball_pos volume 0 one_pos
  obtain ⟨h, H, hH_harm, hH_ae, hval_diff_bd, hh_val_bd⟩ :=
    exists_harmonic_replacement_bounds n hF_meas hδ0 (zero_le_one.trans hK) h48δK hF_bd hw_L2 hw_min
  set m : ℝ := ⨍ x in Metric.ball (0 : Euc (n + 1)) ρ, H x ∂volume
  have hH_memLp : MemLp H 2 (volume.restrict (Metric.ball 0 1)) :=
    (memLp_value_ball_one h).ae_eq hH_ae
  have hH_sq_int : IntegrableOn (fun x => ‖H x - 0‖ ^ 2) (Metric.ball 0 1) volume := by
    rw [IntegrableOn]; simpa only [sub_zero] using hH_memLp.integrable_norm_pow two_ne_zero
  have hH_sq_eq : ∫ x in Metric.ball (0 : Euc (n + 1)) 1, H x ^ 2 = ‖W1p.value h‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value h),
      setIntegral_unitBallOpens_eq_ball (fun x => ‖W1p.value h x‖ ^ 2)]
    refine integral_congr_ae (hH_ae.symm.mono fun x hx => ?_); simp [hx, Real.norm_eq_abs, sq_abs]
  set Vρ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ)
  have hVρ_eq : Vρ = ρ ^ (n + 1) * V₁ := by
    dsimp only [Vρ, V₁]
    rw [Measure.addHaar_real_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin (n + 1))) hρ0,
      finrank_euclideanSpace_fin]
  have hVρ_pos : 0 < Vρ := measureReal_ball_pos volume 0 hρ0
  have hH_memLp_ρ :
      MemLp H 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ)) := by
    have h := hH_memLp.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ)
    rwa [Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.2 (Metric.ball_subset_ball hρ1.le)] at h
  have hH_sq_int_ρ : IntegrableOn (fun x => ‖H x‖ ^ 2)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ) volume :=
    hH_memLp_ρ.integrable_norm_pow two_ne_zero
  have hm_sq : m ^ 2 ≤ 3 * ρ ^ (-(n + 1 : ℝ)) := by
    have hCS := sq_setAverage_norm_le_setAverage_norm_sq hH_sq_int_ρ
    have hnorm_le : |⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, H x| ≤
        ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, |H x| := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm H)
        (inv_nonneg.2 measureReal_nonneg)
    have hmono := setIntegral_mono_set
      (by simpa only [Real.norm_eq_abs, sq_abs, sub_zero] using hH_sq_int)
      (ae_of_all _ fun _ => sq_nonneg _) (Metric.ball_subset_ball hρ1.le).eventuallySubset
    calc m ^ 2
        = |⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, H x| ^ 2 :=
          (sq_abs m).symm
      _ ≤ (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, ‖H x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using hnorm_le) 2
      _ ≤ ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, ‖H x‖ ^ 2 := hCS
      _ = Vρ⁻¹ * ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, H x ^ 2 := by
          rw [setAverage_eq, smul_eq_mul]; simp only [Real.norm_eq_abs, sq_abs]; rfl
      _ ≤ Vρ⁻¹ * (3 * V₁) := by gcongr; linarith [hmono, hH_sq_eq]
      _ = 3 * (ρ ^ (n + 1))⁻¹ := by
          rw [hVρ_eq]; field_simp [hV₁_pos.ne', (pow_pos hρ0 (n + 1)).ne']
      _ = 3 * ρ ^ (-(n + 1 : ℝ)) := by
          rw [Real.rpow_neg hρ0.le, ← Real.rpow_natCast ρ (n + 1)]; push_cast; rfl
  have hm_bd : |m| ≤ M := by
    have hM2 : (3 : ℝ) * ρ ^ (-(n + 1 : ℝ)) ≤ M ^ 2 := by
      have hrpow_eq : (ρ ^ (-(n + 1 : ℕ) / 2 : ℝ)) ^ 2 = ρ ^ (-(n + 1 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; congr 1; push_cast; ring
      change 3 * ρ ^ (-(n + 1 : ℝ)) ≤ (2 * ρ ^ (-(n + 1 : ℕ) / 2 : ℝ)) ^ 2
      rw [mul_pow, hrpow_eq]; linarith [Real.rpow_pos_of_pos hρ0 (-(n + 1 : ℝ))]
    have h2pos : (0 : ℝ) < 2 * ρ ^ (-(n + 1 : ℕ) / 2 : ℝ) := by positivity
    exact abs_le.2 (abs_le_of_sq_le_sq' (hm_sq.trans hM2) h2pos.le)
  have hharm_decay := hH_harm.setIntegral_ball_norm_sub_setAverage_sq_le hH_sq_int hρ0.le hρ1.le
  simp only [sub_zero, Real.norm_eq_abs, sq_abs, finrank_euclideanSpace_fin, div_one, hH_sq_eq]
    at hharm_decay
  have hharm_bd : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, (H x - m) ^ 2 ≤
      3 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) * ρ ^ (n + 1 + 2) * V₁ := by
    have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, (H x - m) ^ 2 ≤
        2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * ρ ^ (n + 1 + 2) *
          ‖W1p.value h‖ ^ 2 := by
      simpa only [m] using hharm_decay
    calc ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ, (H x - m) ^ 2
        ≤ 2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * ρ ^ (n + 1 + 2) *
            ‖W1p.value h‖ ^ 2 := h1
      _ ≤ 2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2 * ρ ^ (n + 1 + 2) * (3 * V₁) :=
          mul_le_mul_of_nonneg_left hh_val_bd (by positivity)
      _ = _ := by ring
  have hae_wh : (fun x => W1p.value w x - H x) =ᵐ[volume.restrict (Metric.ball 0 ρ)]
      W1p.value (w - h) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ1.le) hH_ae,
      ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ1.le)
        (ae_restrict_ball_of_unitBallOpens (W1p.value_sub_ae w h))]
      with x hHx hsub; rw [← hHx, hsub, Pi.sub_apply]
  have hwh_ball_bd : ∫ x in Metric.ball (0 : Euc (n + 1)) ρ,
      (W1p.value w x - H x) ^ 2 ≤ 24 * δ * K * V₁ := by
    rw [integral_congr_ae (show (fun x => (W1p.value w x - H x) ^ 2) =ᵐ[
        volume.restrict (Metric.ball (0 : Euc (n + 1)) ρ)]
        fun x => (W1p.value (w - h) x) ^ 2 from
      hae_wh.mono fun _ hx => congr_arg (fun t : ℝ => t ^ 2) hx)]
    have hmono := setIntegral_mono_set (memLp_value_ball_one (w - h)).integrable_sq
      (ae_of_all _ fun _ => sq_nonneg _) (Metric.ball_subset_ball hρ1.le).eventuallySubset
    have hnorm_eq : ∫ x in Metric.ball (0 : Euc (n + 1)) 1,
        (W1p.value (w - h) x) ^ 2 = ‖W1p.value (w - h)‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq (W1p.value (w - h)),
        setIntegral_unitBallOpens_eq_ball (fun x => ‖W1p.value (w - h) x‖ ^ 2)]
      simp only [Real.norm_eq_abs, sq_abs]
    exact hmono.trans_eq hnorm_eq |>.trans hval_diff_bd
  have hw_m_int : ∫ x in Metric.ball (0 : Euc (n + 1)) ρ,
      (W1p.value w x - m) ^ 2 ≤
      48 * δ * K * V₁ +
        6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) * ρ ^ (n + 1 + 2) * V₁ := by
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Euc (n + 1)) ρ)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have h1 : IntegrableOn (fun x => (W1p.value w x - H x) ^ 2) (Metric.ball 0 ρ) volume := by
      rw [IntegrableOn]
      exact ((memLp_value_ball_one (w - h)).integrable_sq.mono_measure
        (Measure.restrict_mono (Metric.ball_subset_ball hρ1.le) le_rfl)).congr
        (hae_wh.symm.mono fun x hx => by dsimp only; rw [hx])
    have h2 : IntegrableOn (fun x => (H x - m) ^ 2) (Metric.ball 0 ρ) volume := by
      rw [IntegrableOn]
      have h2' := (hH_memLp_ρ.sub (memLp_const m)).integrable_norm_pow two_ne_zero
      simp only [Real.norm_eq_abs, sq_abs] at h2'
      exact h2'
    calc ∫ x in Metric.ball (0 : Euc (n + 1)) ρ, (W1p.value w x - m) ^ 2
        ≤ ∫ x in Metric.ball (0 : Euc (n + 1)) ρ,
            (2 * (W1p.value w x - H x) ^ 2 + 2 * (H x - m) ^ 2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            ((h1.const_mul 2).add (h2.const_mul 2)) (ae_of_all _ fun x => ?_)
          dsimp only
          have hsub_eq : W1p.value w x - m = (W1p.value w x - H x) + (H x - m) := by ring
          rw [hsub_eq]; nlinarith [sq_nonneg ((W1p.value w x - H x) - (H x - m))]
      _ = 2 * (∫ x in Metric.ball (0 : Euc (n + 1)) ρ, (W1p.value w x - H x) ^ 2) +
          2 * (∫ x in Metric.ball (0 : Euc (n + 1)) ρ, (H x - m) ^ 2) := by
          rw [integral_add (h1.const_mul 2) (h2.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (24 * δ * K * V₁) +
          2 * (3 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
            ρ ^ (n + 1 + 2) * V₁) := by gcongr
      _ = _ := by ring
  refine ⟨m, hm_bd, ?_⟩
  rw [setAverage_eq, smul_eq_mul]
  have hVρ_eq' : volume.real (Metric.ball (0 : Euc (n + 1)) ρ) = ρ ^ (n + 1) * V₁ := hVρ_eq
  rw [hVρ_eq']
  have hterm1 : (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ * (48 * δ * K * V₁)) ≤ 1 / 2 :=
    calc (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ * (48 * δ * K * V₁))
        = 48 * δ * K * (ρ ^ ((n + 1 : ℕ) + 2 * α))⁻¹ := by
          rw [← Real.rpow_natCast ρ (n + 1), Real.rpow_add hρ0]
          field_simp [hV₁_pos.ne', (Real.rpow_pos_of_pos hρ0 _).ne']
      _ ≤ 48 * δ₁ * K * (ρ ^ ((n + 1 : ℕ) + 2 * α))⁻¹ := by gcongr
      _ = 1 / 2 := by
          simp only [δ₁, campanatoStepDelta]
          field_simp [hK, (Real.rpow_pos_of_pos hρ0 _).ne']; ring
  have hterm2 : (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
      (6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
        ρ ^ (n + 1 + 2) * V₁)) ≤ 1 / 2 := by
    have hpow_eq : ρ ^ (n + 1 + 2) / (ρ ^ (2 * α) * ρ ^ (n + 1)) = ρ ^ (2 - 2 * α) := by
      rw [← Real.rpow_natCast ρ (n + 1 + 2), ← Real.rpow_natCast ρ (n + 1),
        ← Real.rpow_add hρ0, ← Real.rpow_sub hρ0]; congr 1; push_cast; ring
    calc (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
          (6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
            ρ ^ (n + 1 + 2) * V₁))
        = 6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
            (ρ ^ (n + 1 + 2) / (ρ ^ (2 * α) * ρ ^ (n + 1))) := by
          field_simp [hV₁_pos.ne', (pow_pos hρ0 _).ne', (Real.rpow_pos_of_pos hρ0 _).ne']
      _ = 6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) * ρ ^ (2 - 2 * α) := by
          rw [hpow_eq]
      _ ≤ 1 / 2 := by
          have hdb := campanatoStepRho_decay_bound (n + 1) hα0 hα1
          push_cast at hdb ⊢; exact hdb
  calc (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
        ∫ x in Metric.ball (0 : Euc (n + 1)) ρ, (W1p.value w x - m) ^ 2)
      ≤ (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
          (48 * δ * K * V₁ +
            6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
              ρ ^ (n + 1 + 2) * V₁)) := by gcongr
    _ = (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ * (48 * δ * K * V₁)) +
        (1 / ρ ^ (2 * α)) * ((ρ ^ (n + 1) * V₁)⁻¹ *
          (6 * (2 ^ (3 * (n + 1) + 8) * ((n + 1 : ℕ) + 1 : ℝ) ^ 2) *
            ρ ^ (n + 1 + 2) * V₁)) := by ring
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hterm1 hterm2
    _ = 1 := by norm_num

/-- **One-step Campanato decay theorem.** For any dimension `d ≥ 1`, exponent `α ∈ (0, 1)`, and
growth bound `K ≥ 1`, there exist `ρ ∈ (0, 1/2)`, `M ≥ 1`, and `δ₁ ∈ (0, 1)` depending only on
`d`, `α`, and `K` such that any minimizer `w ∈ W^{1,2}(B_1)` of `perturbedDirichletEnergy F δ B_1`
with `δ ∈ (0, δ₁]`, `0 ≤ F(x, z) ≤ K(1 + z²)`, and `⨍_{B_1} w² ≤ 1` admits `m ∈ [-M, M]`
satisfying `ρ^(-2α) ⨍_{B_ρ} (w - m)² ≤ 1`. -/
theorem exists_setAverage_ball_sub_sq_le_of_isPerturbedDirichletMinimizer
    {d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ} (hK : 1 ≤ K) :
    ∃ (ρ : ℝ) (M : ℝ) (δ₁ : ℝ),
      ρ ∈ Set.Ioo 0 (1 / 2) ∧ 1 ≤ M ∧ δ₁ ∈ Set.Ioo 0 1 ∧
      ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}, Measurable (Function.uncurry F) →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ₁ →
        ∀ {w : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
          (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            (W1p.value w x) ^ 2 ∂volume) ≤ 1 →
          IsPerturbedDirichletMinimizer F δ (unitBallOpens (EuclideanSpace ℝ (Fin d))) w →
          (∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2)) →
          ∃ m : ℝ, |m| ≤ M ∧
            (1 / ρ ^ (2 * α)) *
              ⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
                (W1p.value w x - m) ^ 2 ∂volume ≤ 1 :=
  ⟨campanatoStepRho d α, campanatoStepBound d α, campanatoStepDelta d α K,
    ⟨campanatoStepRho_pos d α, campanatoStepRho_lt_half d hα0 hα1⟩,
    one_le_campanatoStepBound d hα0 hα1, campanatoStepDelta_mem_Ioo d hα0 hα1 hK,
    exists_setAverage_ball_sub_sq_le_explicit hd hα0 hα1 hK⟩

end OneStepDecay

/-! ### All-scales Campanato oscillation decay and interior `C^{0,α}` theorem -/

section AllScalesHolder

private lemma setAverage_ball_sq_le_mul_setAverage_ball_sq_of_subset {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball y R) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : IntegrableOn (fun z => (g z) ^ 2) (Metric.ball y R) volume) :
    ⨍ z in Metric.ball x r, (g z) ^ 2 ∂volume ≤
      (R / r) ^ d * ⨍ z in Metric.ball y R, (g z) ^ 2 ∂volume := by
  have hR := hr.trans_le hrR
  have hV1 := (measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
  have hmono := setIntegral_mono_set hg (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallySubset
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    Measure.addHaar_real_ball_of_pos volume x hr, Measure.addHaar_real_ball_of_pos volume y hR,
    finrank_euclideanSpace_fin, div_pow]
  calc (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        ∫ z in Metric.ball x r, (g z) ^ 2
      ≤ (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          ∫ z in Metric.ball y R, (g z) ^ 2 := by gcongr
    _ = (R ^ d / r ^ d) * ((R ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          ∫ z in Metric.ball y R, (g z) ^ 2) := by
        field_simp [hV1, (pow_pos hr d).ne', (pow_pos hR d).ne']

private lemma setAverage_closedBall_sq_le_mul_setAverage_ball_sq {d : ℕ} (hd : 0 < d)
    {x y : EuclideanSpace ℝ (Fin d)} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.closedBall x r ⊆ Metric.ball y R) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : IntegrableOn (fun z => (g z) ^ 2) (Metric.ball y R) volume) :
    ⨍ z in Metric.closedBall x r, (g z) ^ 2 ∂volume ≤
      (R / r) ^ d * ⨍ z in Metric.ball y R, (g z) ^ 2 ∂volume := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hR := hr.trans_le hrR
  have hV1 := (measureReal_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
  have hmono := setIntegral_mono_set hg (ae_of_all _ fun _ => sq_nonneg _) hsub.eventuallySubset
  have hclosed_eq : volume.real (Metric.closedBall x r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.addHaar_real_closedBall volume x hr.le]
    simp only [finrank_euclideanSpace_fin]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hclosed_eq,
    Measure.addHaar_real_ball_of_pos volume y hR, finrank_euclideanSpace_fin, div_pow]
  calc (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        ∫ z in Metric.closedBall x r, (g z) ^ 2
      ≤ (r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          ∫ z in Metric.ball y R, (g z) ^ 2 := by gcongr
    _ = (R ^ d / r ^ d) * ((R ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
          ∫ z in Metric.ball y R, (g z) ^ 2) := by
        field_simp [hV1, (pow_pos hr d).ne', (pow_pos hR d).ne']

private lemma half_mul_pow_pos {ρ : ℝ} (hρ0 : 0 < ρ) (k : ℕ) : 0 < (1 / 2 : ℝ) * ρ ^ k :=
  mul_pos (by norm_num) (pow_pos hρ0 k)

private lemma dist_add_half_mul_pow_le_one {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ Metric.closedBall 0 (1 / 2)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) :
    dist x₀ 0 + (1 / 2 : ℝ) * ρ ^ k ≤ 1 := by
  rw [Metric.mem_closedBall] at hx₀
  have hpow : ρ ^ k ≤ 1 := pow_le_one₀ hρ0.le hρ1.le; linarith

private structure CampanatoIterState {d : ℕ} (u : W1p volume (unitBallOpens (Euc d)) 2)
    (x₀ : Euc d) (hx₀ : x₀ ∈ Metric.closedBall 0 (1 / 2))
    (ρ α Pinf : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) where
  p : ℝ
  hp_bd : |p| ≤ Pinf * (1 - ρ ^ ((k : ℝ) * α))
  hw_L2 : ⨍ y in Metric.ball (0 : Euc d) 1,
    (W1p.value (rescaledUnitBallW1p u x₀ ((1 / 2 : ℝ) * ρ ^ k)
      (half_mul_pow_pos hρ0 k) (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 k)
      ((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α)) p) y) ^ 2 ∂volume ≤ 1

private lemma rescaled_step_average_eq {d : ℕ} (u : W1p volume (unitBallOpens (Euc d)) 2)
    (x₀ : Euc d) (hx₀ : x₀ ∈ Metric.closedBall 0 (1 / 2))
    {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℕ) (p m : ℝ) :
    ⨍ z in Metric.ball (0 : Euc d) 1,
      (W1p.value (rescaledUnitBallW1p u x₀ ((1 / 2 : ℝ) * ρ ^ (k + 1))
        (half_mul_pow_pos hρ0 (k + 1)) (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 (k + 1))
        ((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-((k + 1 : ℕ) : ℝ) * α))
        (p + ((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α))⁻¹ * m)) z) ^ 2 ∂volume =
      (1 / ρ ^ (2 * α)) * ⨍ y in Metric.ball (0 : Euc d) ρ,
        (W1p.value (rescaledUnitBallW1p u x₀ ((1 / 2 : ℝ) * ρ ^ k)
          (half_mul_pow_pos hρ0 k) (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 k)
          ((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α)) p) y - m) ^ 2 ∂volume := by
  set rₖ : ℝ := (1 / 2 : ℝ) * ρ ^ k
  set σₖ : ℝ := (2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α)
  set r₁ : ℝ := (1 / 2 : ℝ) * ρ ^ (k + 1)
  set σ₁ : ℝ := (2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-((k + 1 : ℕ) : ℝ) * α)
  set p₁ : ℝ := p + σₖ⁻¹ * m
  set wₖ := rescaledUnitBallW1p u x₀ rₖ (half_mul_pow_pos hρ0 k)
    (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 k) σₖ p
  have hσₖ_ne : σₖ ≠ 0 := (by positivity : 0 < σₖ).ne'
  have hσ₁_eq : σ₁ = ρ ^ (-α) * σₖ := by
    have hexp : -(((k + 1 : ℕ) : ℝ) * α) = -α + -(k : ℝ) * α := by push_cast; ring
    rw [show σ₁ = (2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(((k + 1 : ℕ) : ℝ) * α)) by
        simp only [σ₁]; ring_nf, hexp, Real.rpow_add hρ0]
    simp only [σₖ]; ring
  have hr₁_eq : ∀ z : Euc d, x₀ + r₁ • z = x₀ + rₖ • (0 + ρ • z) := fun z => by
    simp only [r₁, rₖ, zero_add, pow_succ, mul_assoc, smul_smul]
  have hwk_ball : (fun y => W1p.value wₖ y) =ᵐ[
      volume.restrict (Metric.ball ((0 : Euc d) + ρ • 0) (ρ * 1))]
      fun y => σₖ * (W1p.value u (x₀ + rₖ • y) - p) := by
    rw [smul_zero, add_zero, mul_one]
    exact (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hρ1.le)
      (ae_restrict_ball_of_unitBallOpens (value_rescaledUnitBallW1p_ae u x₀
        (half_mul_pow_pos hρ0 k) (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 k) σₖ p))).mono
      fun _ hy => hy
  have hwk_pull : (fun z => W1p.value wₖ (0 + ρ • z)) =ᵐ[volume.restrict (Metric.ball 0 1)]
      fun z => σₖ * (W1p.value u (x₀ + rₖ • (0 + ρ • z)) - p) :=
    ae_restrict_ball_add_smul 0 0 hρ0 1 hwk_ball
  have hae_sq : (fun z => (W1p.value (rescaledUnitBallW1p u x₀ r₁ (half_mul_pow_pos hρ0 (k + 1))
      (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 (k + 1)) σ₁ p₁) z) ^ 2) =ᵐ[
      volume.restrict (Metric.ball 0 1)]
      fun z => (1 / ρ ^ (2 * α)) * (W1p.value wₖ (0 + ρ • z) - m) ^ 2 := by
    filter_upwards [ae_restrict_ball_of_unitBallOpens
      (value_rescaledUnitBallW1p_ae u x₀ (half_mul_pow_pos hρ0 (k + 1))
        (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 (k + 1)) σ₁ p₁), hwk_pull] with z hw₁z hwₖz
    rw [hw₁z, hwₖz, hr₁_eq, hσ₁_eq]
    have hlin : ρ ^ (-α) * σₖ * (W1p.value u (x₀ + rₖ • (0 + ρ • z)) - p₁) =
        ρ ^ (-α) * (σₖ * (W1p.value u (x₀ + rₖ • (0 + ρ • z)) - p) - m) := by
      simp only [p₁]; field_simp [hσₖ_ne]; ring
    rw [hlin, mul_pow, ← Real.rpow_two (ρ ^ (-α)), ← Real.rpow_mul hρ0.le,
      show (-α) * 2 = -(2 * α) by ring, Real.rpow_neg hρ0.le, one_div]
  rw [average_congr hae_sq]
  simp_rw [← smul_eq_mul (a := 1 / ρ ^ (2 * α))]
  rw [average_const_smul,
    setAverage_ball_add_smul 0 0 hρ0 one_pos (fun y => (W1p.value wₖ y - m) ^ 2),
    smul_zero, add_zero, mul_one, smul_eq_mul]

private lemma campanatoStep_potential_bound {d : ℕ} {α K Pinf ρ : ℝ}
    (hα1 : α < 1) (hK : 1 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hPinf_pos : 0 < Pinf)
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_bd : ∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2))
    (x₀ y : EuclideanSpace ℝ (Fin d)) (k : ℕ) {p : ℝ} (hp_bd : |p| ≤ Pinf) (z : ℝ) :
    0 ≤ ((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α)) ^ 2 * ((1 / 2 : ℝ) * ρ ^ k) ^ 2 *
      F (x₀ + ((1 / 2 : ℝ) * ρ ^ k) • y)
        (((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α))⁻¹ * z + p) ∧
    ((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α)) ^ 2 * ((1 / 2 : ℝ) * ρ ^ k) ^ 2 *
      F (x₀ + ((1 / 2 : ℝ) * ρ ^ k) • y)
        (((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α))⁻¹ * z + p) ≤
      K * (1 + 2 * Pinf ^ 2) * (1 + z ^ 2) := by
  set rₖ := (1 / 2 : ℝ) * ρ ^ k
  set σₖ := (2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α)
  have hσₖ_pos : 0 < σₖ := by positivity
  have hK0 : 0 ≤ K := by positivity
  refine ⟨mul_nonneg (by positivity) (hF_bd _ _).1, ?_⟩
  have h1 : F (x₀ + rₖ • y) (σₖ⁻¹ * z + p) ≤ K * (1 + (2 * (σₖ⁻¹ * z) ^ 2 + 2 * p ^ 2)) := by
    refine (hF_bd _ _).2.trans ?_; gcongr; nlinarith [sq_nonneg (σₖ⁻¹ * z - p)]
  have hσr_le : σₖ ^ 2 * rₖ ^ 2 ≤ 1 := by
    have hσ2 : σₖ ^ 2 = (2 : ℝ) ^ (-(d : ℝ)) * ρ ^ (-2 * (k : ℝ) * α) := by
      simp only [σₖ, mul_pow]
      rw [← Real.rpow_two ((2 : ℝ) ^ (-(d : ℝ) / 2)), ← Real.rpow_two (ρ ^ (-(k : ℝ) * α)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hρ0.le]
      congr 2 <;> ring
    have hr2 : rₖ ^ 2 = (1 / 4 : ℝ) * ρ ^ (2 * (k : ℝ)) := by
      simp only [rₖ, mul_pow]
      rw [← Real.rpow_natCast ρ k, ← Real.rpow_two (ρ ^ (k : ℝ)), ← Real.rpow_mul hρ0.le,
        mul_comm (k : ℝ) 2]; ring
    have h2neg : (2 : ℝ) ^ (-(d : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) (by positivity))
    have hρ_exp : ρ ^ (-2 * (k : ℝ) * α) * ρ ^ (2 * (k : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add hρ0]
      exact Real.rpow_le_one hρ0.le hρ1.le (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hα1.le])
    rw [hσ2, hr2]
    calc (2 : ℝ) ^ (-(d : ℝ)) * ρ ^ (-2 * (k : ℝ) * α) * ((1 / 4 : ℝ) * ρ ^ (2 * (k : ℝ)))
        = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(d : ℝ)) *
            (ρ ^ (-2 * (k : ℝ) * α) * ρ ^ (2 * (k : ℝ))) := by ring
      _ ≤ (1 / 4 : ℝ) * 1 * 1 := by gcongr
      _ ≤ 1 := by norm_num
  have h2r_le : 2 * rₖ ^ 2 ≤ 1 := by
    have hsq1 := pow_le_pow_left₀ (pow_nonneg hρ0.le k) (pow_le_one₀ hρ0.le hρ1.le) 2
    simp only [rₖ, mul_pow]; linarith
  have hsp : p ^ 2 ≤ Pinf ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hPinf_pos.le])
  calc σₖ ^ 2 * rₖ ^ 2 * F (x₀ + rₖ • y) (σₖ⁻¹ * z + p)
      ≤ σₖ ^ 2 * rₖ ^ 2 * (K * (1 + (2 * (σₖ⁻¹ * z) ^ 2 + 2 * p ^ 2))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = K * (σₖ ^ 2 * rₖ ^ 2 * (1 + 2 * p ^ 2) + 2 * rₖ ^ 2 * z ^ 2) := by
        field_simp [hσₖ_pos.ne']; ring
    _ ≤ K * (1 * (1 + 2 * Pinf ^ 2) + 1 * z ^ 2) := by gcongr
    _ = K * ((1 + 2 * Pinf ^ 2) + 1 * z ^ 2) := by ring
    _ ≤ K * ((1 + 2 * Pinf ^ 2) + (1 + 2 * Pinf ^ 2) * z ^ 2) := by
        gcongr; linarith [sq_nonneg Pinf]
    _ = K * (1 + 2 * Pinf ^ 2) * (1 + z ^ 2) := by ring

private lemma exists_campanatoIterSeq {d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {K : ℝ} (hK : 1 ≤ K) {F : Euc d → ℝ → ℝ}
    (hF_meas : Measurable (Function.uncurry F))
    (hF_bd : ∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2))
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 (campanatoStepDelta d α
      (K * (1 + 2 * ((2 : ℝ) ^ ((d : ℝ) / 2) * campanatoStepBound d α /
        (1 - campanatoStepRho d α ^ α)) ^ 2))))
    {u : W1p volume (unitBallOpens (Euc d)) 2}
    (hu_L2 : (⨍ x in Metric.ball (0 : Euc d) 1, (W1p.value u x) ^ 2 ∂volume) ≤ 1)
    (hu_min : IsPerturbedDirichletMinimizer F δ (unitBallOpens (Euc d)) u)
    {x₀ : Euc d} (hx₀ : x₀ ∈ Metric.closedBall 0 (1 / 2)) :
    ∃ p : ℕ → ℝ, p 0 = 0 ∧
      (∀ k, |p (k + 1) - p k| ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * campanatoStepBound d α *
          campanatoStepRho d α ^ ((k : ℝ) * α)) ∧
      (∀ k, |p k| ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * campanatoStepBound d α /
        (1 - campanatoStepRho d α ^ α)) ∧
      (∀ k, ⨍ z in Metric.ball x₀ ((1 / 2 : ℝ) * campanatoStepRho d α ^ k),
        (W1p.value u z - p k) ^ 2 ∂volume ≤
          (2 : ℝ) ^ d * campanatoStepRho d α ^ (2 * (k : ℝ) * α)) := by
  set ρ := campanatoStepRho d α
  set M := campanatoStepBound d α
  have hρ0 : 0 < ρ := campanatoStepRho_pos d α
  have hρ1 : ρ < 1 := (campanatoStepRho_lt_half d hα0 hα1).trans (by norm_num)
  have h1ρα_pos : 0 < 1 - ρ ^ α := sub_pos.2 (Real.rpow_lt_one hρ0.le hρ1 hα0)
  set Pinf : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * M / (1 - ρ ^ α)
  have hPinf_pos : 0 < Pinf := by
    have hM1 := one_le_campanatoStepBound d hα0 hα1; positivity
  set K' : ℝ := K * (1 + 2 * Pinf ^ 2)
  have hK' : 1 ≤ K' := calc (1 : ℝ) ≤ K := hK
    _ = K * 1 := (mul_one K).symm
    _ ≤ K * (1 + 2 * Pinf ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg Pinf]) (by positivity)
  have hstep_builder : ∀ k (sk : CampanatoIterState u x₀ hx₀ ρ α Pinf hρ0 hρ1 k),
      Σ' sk1 : CampanatoIterState u x₀ hx₀ ρ α Pinf hρ0 hρ1 (k + 1),
        |sk1.p - sk.p| ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * M * ρ ^ ((k : ℝ) * α) := by
    intro k sk
    set rₖ : ℝ := (1 / 2 : ℝ) * ρ ^ k
    set σₖ : ℝ := (2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α)
    have hrₖ_pos := half_mul_pow_pos hρ0 k
    have hσₖ_pos : 0 < σₖ := by positivity
    have hbₖ := dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 k
    let Fₖ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
      fun y z => σₖ ^ 2 * rₖ ^ 2 * F (x₀ + rₖ • y) (σₖ⁻¹ * z + sk.p)
    have hFₖ_meas : Measurable (Function.uncurry Fₖ) := measurable_const.mul (hF_meas.comp
      (by fun_prop : Continuous fun q : EuclideanSpace ℝ (Fin d) × ℝ =>
        (x₀ + rₖ • q.1, σₖ⁻¹ * q.2 + sk.p)).measurable)
    have hsk_p_bd : |sk.p| ≤ Pinf := sk.hp_bd.trans (mul_le_of_le_one_right hPinf_pos.le
      (by linarith [Real.rpow_pos_of_pos hρ0 ((k : ℝ) * α)]))
    have hFₖ_bd : ∀ y z, 0 ≤ Fₖ y z ∧ Fₖ y z ≤ K' * (1 + z ^ 2) := fun y z =>
      campanatoStep_potential_bound hα1 hK hρ0 hρ1 hPinf_pos hF_bd x₀ y k hsk_p_bd z
    have hwₖ_min := isPerturbedDirichletMinimizer_rescaledUnitBallW1p_of_bound (δ₂ := δ)
      hrₖ_pos hbₖ hσₖ_pos sk.p hF_meas hF_bd hFₖ_meas hFₖ_bd
      (fun y z => by simp only [Fₖ]; ring) hu_min
    have hex := exists_setAverage_ball_sub_sq_le_explicit
      hd hα0 hα1 hK' hFₖ_meas hδ sk.hw_L2 hwₖ_min hFₖ_bd
    set mₖ := Classical.choose hex
    have hmₖ := Classical.choose_spec hex
    have hσₖ_inv : σₖ⁻¹ = (2 : ℝ) ^ ((d : ℝ) / 2) * ρ ^ ((k : ℝ) * α) := by
      simp only [σₖ, mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg hρ0.le]
      congr 2 <;> ring
    refine ⟨⟨sk.p + σₖ⁻¹ * mₖ, ?_, ?_⟩, ?_⟩
    · have hstep_alg : Pinf * (1 - ρ ^ ((k : ℝ) * α)) +
          (2 : ℝ) ^ ((d : ℝ) / 2) * ρ ^ ((k : ℝ) * α) * M =
          Pinf * (1 - ρ ^ (((k + 1 : ℕ) : ℝ) * α)) := by
        have hP : Pinf * (1 - ρ ^ α) = (2 : ℝ) ^ ((d : ℝ) / 2) * M := by
          simp only [Pinf]; field_simp [h1ρα_pos.ne']
        have hrpow : ρ ^ (((k + 1 : ℕ) : ℝ) * α) = ρ ^ ((k : ℝ) * α) * ρ ^ α := by
          have hexp : (((k + 1 : ℕ) : ℝ) * α) = (k : ℝ) * α + α := by push_cast; ring
          rw [hexp, Real.rpow_add hρ0]
        rw [hrpow]; linear_combination -ρ ^ ((k : ℝ) * α) * hP
      calc |sk.p + σₖ⁻¹ * mₖ| ≤ |sk.p| + |σₖ⁻¹ * mₖ| := abs_add_le _ _
        _ = |sk.p| + σₖ⁻¹ * |mₖ| := by rw [abs_mul, abs_of_pos (inv_pos.2 hσₖ_pos)]
        _ ≤ Pinf * (1 - ρ ^ ((k : ℝ) * α)) +
            (2 : ℝ) ^ ((d : ℝ) / 2) * ρ ^ ((k : ℝ) * α) * M := by
            rw [hσₖ_inv]; gcongr; exacts [sk.hp_bd, hmₖ.1]
        _ = Pinf * (1 - ρ ^ (((k + 1 : ℕ) : ℝ) * α)) := hstep_alg
    · exact (rescaled_step_average_eq u x₀ hx₀ hρ0 hρ1 k sk.p mₖ).trans_le hmₖ.2
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.2 hσₖ_pos), hσₖ_inv]
      calc (2 : ℝ) ^ ((d : ℝ) / 2) * ρ ^ ((k : ℝ) * α) * |mₖ|
          ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * ρ ^ ((k : ℝ) * α) * M := by gcongr; exact hmₖ.1
        _ = (2 : ℝ) ^ ((d : ℝ) / 2) * M * ρ ^ ((k : ℝ) * α) := by ring
  have hbase_L2 : ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      (W1p.value (rescaledUnitBallW1p u x₀ ((1 / 2 : ℝ) * ρ ^ 0)
        (half_mul_pow_pos hρ0 0) (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 0)
        ((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-((0 : ℕ) : ℝ) * α)) 0) y) ^ 2 ∂volume ≤ 1 := by
    have hae : (fun y => (W1p.value (rescaledUnitBallW1p u x₀ ((1 / 2 : ℝ) * ρ ^ 0)
        (half_mul_pow_pos hρ0 0) (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 0)
        ((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-((0 : ℕ) : ℝ) * α)) 0) y) ^ 2) =ᵐ[
        volume.restrict (Metric.ball 0 1)]
        fun y => (2 : ℝ) ^ (-(d : ℝ)) * (W1p.value u (x₀ + (1 / 2 : ℝ) • y)) ^ 2 := by
      filter_upwards [ae_restrict_ball_of_unitBallOpens
        (value_rescaledUnitBallW1p_ae u x₀ (half_mul_pow_pos hρ0 0)
          (dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 0)
          ((2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-((0 : ℕ) : ℝ) * α)) 0)] with y hy
      rw [hy, pow_zero, mul_one, Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, mul_one,
        sub_zero, mul_pow, ← Real.rpow_two ((2 : ℝ) ^ (-(d : ℝ) / 2)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 2; ring
    rw [average_congr hae]; simp_rw [← smul_eq_mul (a := (2 : ℝ) ^ (-(d : ℝ)))]
    rw [average_const_smul, smul_eq_mul,
      setAverage_ball_add_smul x₀ 0 (by norm_num) one_pos (fun z => (W1p.value u z) ^ 2),
      smul_zero, add_zero, mul_one]
    have hsub : Metric.ball x₀ (1 / 2) ⊆ Metric.ball (0 : Euc d) 1 := by
      intro z hz; rw [Metric.mem_ball] at hz ⊢; rw [Metric.mem_closedBall] at hx₀
      linarith [dist_triangle z x₀ 0]
    have hball_le := setAverage_ball_sq_le_mul_setAverage_ball_sq_of_subset
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hsub
      (W1p.value u) (memLp_value_ball_one u).integrable_sq
    have h2d : (2 : ℝ) ^ (-(d : ℝ)) * ((1 / (1 / 2 : ℝ)) ^ d *
        ⨍ z in Metric.ball (0 : Euc d) 1, (W1p.value u z) ^ 2 ∂volume) ≤ 1 := by
      rw [show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      calc ((2 : ℝ) ^ d)⁻¹ * ((2 : ℝ) ^ d *
            ⨍ z in Metric.ball (0 : Euc d) 1, (W1p.value u z) ^ 2 ∂volume)
          = ⨍ z in Metric.ball (0 : Euc d) 1, (W1p.value u z) ^ 2 ∂volume := by
            field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) d).ne']
        _ ≤ 1 := hu_L2
    exact (mul_le_mul_of_nonneg_left hball_le (by positivity)).trans h2d
  let seq : ∀ k : ℕ, Σ' sk : CampanatoIterState u x₀ hx₀ ρ α Pinf hρ0 hρ1 k, (k = 0 → sk.p = 0) :=
    Nat.rec ⟨⟨0, by simp, hbase_L2⟩, fun _ => rfl⟩
      (fun k ih => ⟨(hstep_builder k ih.1).1, fun h => absurd h (Nat.succ_ne_zero k)⟩)
  refine ⟨fun k => (seq k).1.p, (seq 0).2 rfl, fun k => (hstep_builder k (seq k).1).2,
    fun k => (seq k).1.hp_bd.trans (mul_le_of_le_one_right hPinf_pos.le
      (by linarith [Real.rpow_pos_of_pos hρ0 ((k : ℝ) * α)])), fun k => ?_⟩
  set rₖ : ℝ := (1 / 2 : ℝ) * ρ ^ k
  set σₖ : ℝ := (2 : ℝ) ^ (-(d : ℝ) / 2) * ρ ^ (-(k : ℝ) * α)
  have hrₖ_pos := half_mul_pow_pos hρ0 k
  have hbₖ := dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 k
  have hcomp := setAverage_ball_add_smul x₀ 0 hrₖ_pos one_pos
    (fun z => (W1p.value u z - (seq k).1.p) ^ 2)
  rw [smul_zero, add_zero, mul_one] at hcomp; rw [← hcomp]
  have hae : (fun y => (W1p.value u (x₀ + rₖ • y) - (seq k).1.p) ^ 2) =ᵐ[
      volume.restrict (Metric.ball 0 1)]
      fun y => (2 : ℝ) ^ d * ρ ^ (2 * (k : ℝ) * α) *
        (W1p.value (rescaledUnitBallW1p u x₀ rₖ hrₖ_pos hbₖ σₖ (seq k).1.p) y) ^ 2 := by
    filter_upwards [ae_restrict_ball_of_unitBallOpens
      (value_rescaledUnitBallW1p_ae u x₀ hrₖ_pos hbₖ σₖ (seq k).1.p)] with y hy
    have h2 : (2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℝ) / 2 * 2) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have hexp : (d : ℝ) + -(d : ℝ) / 2 * 2 = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hρ : ρ ^ (2 * (k : ℝ) * α) * ρ ^ (-(k : ℝ) * α * 2) = 1 := by
      rw [← Real.rpow_add hρ0]
      have hexp : 2 * (k : ℝ) * α + -(k : ℝ) * α * 2 = 0 := by ring
      rw [hexp, Real.rpow_zero]
    have hσ2 : (2 : ℝ) ^ d * ρ ^ (2 * (k : ℝ) * α) * σₖ ^ 2 = 1 := by
      simp only [σₖ, mul_pow, ← Real.rpow_two ((2 : ℝ) ^ (-(d : ℝ) / 2)),
        ← Real.rpow_two (ρ ^ (-(k : ℝ) * α)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hρ0.le]
      calc (2 : ℝ) ^ d * ρ ^ (2 * (k : ℝ) * α) *
            ((2 : ℝ) ^ (-(d : ℝ) / 2 * 2) * ρ ^ (-(k : ℝ) * α * 2))
          = ((2 : ℝ) ^ d * (2 : ℝ) ^ (-(d : ℝ) / 2 * 2)) *
              (ρ ^ (2 * (k : ℝ) * α) * ρ ^ (-(k : ℝ) * α * 2)) := by ring
        _ = 1 * 1 := by rw [h2, hρ]
        _ = 1 := one_mul 1
    rw [hy, mul_pow, ← mul_assoc, hσ2, one_mul]
  rw [average_congr hae]; simp_rw [← smul_eq_mul (a := (2 : ℝ) ^ d * ρ ^ (2 * (k : ℝ) * α))]
  rw [average_const_smul, smul_eq_mul]
  exact mul_le_of_le_one_right (by positivity) (seq k).1.hw_L2

private lemma setAverage_ball_sub_seq_le {d : ℕ} (u : W1p volume (unitBallOpens (Euc d)) 2)
    {x₀ : Euc d} (hx₀ : x₀ ∈ Metric.closedBall 0 (1 / 2))
    {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) {p : ℕ → ℝ}
    (hp_L2 : ∀ k, ⨍ z in Metric.ball x₀ ((1 / 2 : ℝ) * ρ ^ k),
      (W1p.value u z - p k) ^ 2 ∂volume ≤ (2 : ℝ) ^ d * ρ ^ (2 * (k : ℝ) * α))
    {r : ℝ} (hr : 0 < r) (hr_half : r ≤ 1 / 2) :
    ∃ k : ℕ, (1 / 2 : ℝ) * ρ ^ (k + 1) < r ∧ r ≤ (1 / 2 : ℝ) * ρ ^ k ∧
      ⨍ z in Metric.ball x₀ r, (W1p.value u z - p k) ^ 2 ∂volume ≤
        ((2 / ρ) ^ ((d : ℝ) / 2 + α)) ^ 2 * r ^ (2 * α) := by
  have hk_ex : ∃ k : ℕ, (1 / 2 : ℝ) * ρ ^ (k + 1) < r ∧ r ≤ (1 / 2 : ℝ) * ρ ^ k := by
    rcases eq_or_lt_of_le hr_half with rfl | hr_lt
    · exact ⟨0, by simp; linarith, by simp⟩
    · obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one (by positivity : 0 < 2 * r)
        (by linarith : 2 * r ≤ 1) hρ0 hρ1
      exact ⟨k, by linarith, by linarith⟩
  obtain ⟨k, hk_low, hk_high⟩ := hk_ex
  refine ⟨k, hk_low, hk_high, ?_⟩
  set rₖ : ℝ := (1 / 2 : ℝ) * ρ ^ k
  have hsub_rk : Metric.ball x₀ r ⊆ Metric.ball x₀ rₖ := Metric.ball_subset_ball hk_high
  have hsub_1 : Metric.ball x₀ rₖ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro z hz; have h1 := dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 k
    rw [Metric.mem_ball] at hz ⊢; dsimp only [rₖ] at hz; linarith [dist_triangle z x₀ 0]
  have hint_rk : IntegrableOn (fun z => (W1p.value u z - p k) ^ 2) (Metric.ball x₀ rₖ) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
        (memLp_value_ball_one u) hsub_1 measure_ball_lt_top.ne (p k)
  have hle1 := setAverage_ball_sq_le_mul_setAverage_ball_sq_of_subset hr hk_high hsub_rk
    (fun z => W1p.value u z - p k) hint_rk
  have hrk_div : (rₖ / r) ^ d ≤ ρ ^ (-(d : ℝ)) := by
    have hle : rₖ / r ≤ ρ⁻¹ := by
      rw [div_le_iff₀ hr, inv_mul_eq_div, le_div_iff₀ hρ0]
      calc rₖ * ρ = (1 / 2 : ℝ) * ρ ^ (k + 1) := by simp only [rₖ, pow_succ]; ring
        _ ≤ r := hk_low.le
    rw [Real.rpow_neg hρ0.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hle d
  have hρk_le : ρ ^ (2 * (k : ℝ) * α) ≤ (2 / ρ) ^ (2 * α) * r ^ (2 * α) := by
    have hle : ρ ^ (k : ℝ) ≤ (2 / ρ) * r := by
      rw [Real.rpow_natCast]; have hmul : ρ ^ (k + 1) ≤ 2 * r := by linarith
      rw [pow_succ] at hmul
      calc ρ ^ k = ρ ^ k * ρ / ρ := by field_simp [hρ0.ne']
        _ ≤ (2 * r) / ρ := by gcongr
        _ = (2 / ρ) * r := by ring
    calc ρ ^ (2 * (k : ℝ) * α) = (ρ ^ (k : ℝ)) ^ (2 * α) := by
          rw [← Real.rpow_mul hρ0.le]; congr 1; ring
      _ ≤ ((2 / ρ) * r) ^ (2 * α) := Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = (2 / ρ) ^ (2 * α) * r ^ (2 * α) := Real.mul_rpow (by positivity) hr.le
  have hC1_sq : ((2 / ρ) ^ ((d : ℝ) / 2 + α)) ^ 2 =
      ρ ^ (-(d : ℝ)) * (2 : ℝ) ^ d * (2 / ρ) ^ (2 * α) := by
    rw [← Real.rpow_two ((2 / ρ) ^ ((d : ℝ) / 2 + α)), ← Real.rpow_mul (by positivity : 0 ≤ 2 / ρ)]
    have hexp : ((d : ℝ) / 2 + α) * 2 = (d : ℝ) + 2 * α := by ring
    rw [hexp, Real.rpow_add (by positivity), Real.div_rpow (by norm_num) hρ0.le,
      Real.rpow_neg hρ0.le, ← Real.rpow_natCast (2 : ℝ) d]; ring
  calc ⨍ z in Metric.ball x₀ r, (W1p.value u z - p k) ^ 2 ∂volume
      ≤ (rₖ / r) ^ d * ⨍ z in Metric.ball x₀ rₖ, (W1p.value u z - p k) ^ 2 ∂volume := hle1
    _ ≤ (rₖ / r) ^ d * ((2 : ℝ) ^ d * ρ ^ (2 * (k : ℝ) * α)) :=
        mul_le_mul_of_nonneg_left (hp_L2 k) (by positivity)
    _ ≤ ρ ^ (-(d : ℝ)) * ((2 : ℝ) ^ d * ((2 / ρ) ^ (2 * α) * r ^ (2 * α))) := by gcongr
    _ = ((2 / ρ) ^ ((d : ℝ) / 2 + α)) ^ 2 * r ^ (2 * α) := by rw [hC1_sq]; ring

private lemma abs_setAverage_closedBall_sub_iter_le {d : ℕ} (hd : 0 < d)
    (u : W1p volume (unitBallOpens (Euc d)) 2)
    {x₀ : Euc d} (hx₀ : x₀ ∈ Metric.closedBall 0 (1 / 2))
    {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (m : ℕ) (pm : ℝ)
    (hm_L2 : ⨍ z in Metric.ball x₀ ((1 / 2 : ℝ) * ρ ^ m),
      (W1p.value u z - pm) ^ 2 ∂volume ≤ (2 : ℝ) ^ d * ρ ^ (2 * (m : ℝ) * α)) :
    |pm - ⨍ y in Metric.closedBall x₀ ((1 / 4 : ℝ) * ρ ^ m), W1p.value u y ∂volume| ≤
      (2 : ℝ) ^ d * ρ ^ ((m : ℝ) * α) := by
  set s := (1 / 4 : ℝ) * ρ ^ m
  have hs_pos : 0 < s := mul_pos (by norm_num) (pow_pos hρ0 m)
  have hs_le : s ≤ (1 / 2 : ℝ) * ρ ^ m := by simp only [s]; linarith [pow_pos hρ0 m]
  have hsub_m : Metric.closedBall x₀ s ⊆ Metric.ball x₀ ((1 / 2 : ℝ) * ρ ^ m) :=
    Metric.closedBall_subset_ball (by simp only [s]; linarith [pow_pos hρ0 m])
  have hsub_m1 : Metric.ball x₀ ((1 / 2 : ℝ) * ρ ^ m) ⊆ Metric.ball (0 : Euc d) 1 := by
    intro z hz; have h1 := dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 m
    rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z x₀ 0]
  have hint_m : IntegrableOn (fun y => (W1p.value u y - pm) ^ 2)
      (Metric.ball x₀ ((1 / 2 : ℝ) * ρ ^ m)) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
        MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
      (memLp_value_ball_one u) hsub_m1 measure_ball_lt_top.ne pm
  have hint_u_s := MeasureTheory.MemLp.integrableOn_of_subset
    (memLp_value_ball_one u) one_le_two (hsub_m.trans hsub_m1) measure_closedBall_lt_top.ne
  have hint_sub_sq : IntegrableOn (fun y => ‖W1p.value u y - pm‖ ^ 2)
      (Metric.closedBall x₀ s) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hint_m.mono_set hsub_m
  have hcs := sq_setAverage_norm_le_setAverage_norm_sq hint_sub_sq
  have hcs' : (⨍ y in Metric.closedBall x₀ s, |W1p.value u y - pm| ∂volume) ^ 2 ≤
      ⨍ y in Metric.closedBall x₀ s, (W1p.value u y - pm) ^ 2 ∂volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hcs
  have havg_sub : (⨍ y in Metric.closedBall x₀ s, W1p.value u y ∂volume) - pm =
      ⨍ y in Metric.closedBall x₀ s, (W1p.value u y - pm) ∂volume := by
    rw [setAverage_fun_sub hint_u_s (integrableOn_const measure_closedBall_lt_top.ne),
      setAverage_const (measure_closedBall_pos volume x₀ hs_pos).ne' measure_closedBall_lt_top.ne]
  have hnorm_le : |⨍ y in Metric.closedBall x₀ s, (W1p.value u y - pm) ∂volume| ≤
      ⨍ y in Metric.closedBall x₀ s, |W1p.value u y - pm| ∂volume := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
    have hni : |∫ y in Metric.closedBall x₀ s, (W1p.value u y - pm) ∂volume| ≤
        ∫ y in Metric.closedBall x₀ s, |W1p.value u y - pm| ∂volume := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y => W1p.value u y - pm)
    exact mul_le_mul_of_nonneg_left hni (inv_nonneg.2 measureReal_nonneg)
  have hcb_le := setAverage_closedBall_sq_le_mul_setAverage_ball_sq hd hs_pos hs_le hsub_m
    (fun y => W1p.value u y - pm) hint_m
  have hdiv_2 : ((1 / 2 : ℝ) * ρ ^ m / s) ^ d = (2 : ℝ) ^ d := by
    simp only [s]; field_simp [(pow_pos hρ0 m).ne']; norm_num
  have hsq_avg : |pm - ⨍ y in Metric.closedBall x₀ s, W1p.value u y ∂volume| ^ 2 ≤
      ((2 : ℝ) ^ d * ρ ^ ((m : ℝ) * α)) ^ 2 := by
    rw [abs_sub_comm, havg_sub]
    calc |⨍ y in Metric.closedBall x₀ s, (W1p.value u y - pm) ∂volume| ^ 2
        ≤ (⨍ y in Metric.closedBall x₀ s, |W1p.value u y - pm| ∂volume) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
      _ ≤ ⨍ y in Metric.closedBall x₀ s, (W1p.value u y - pm) ^ 2 ∂volume := hcs'
      _ ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ d * ρ ^ (2 * (m : ℝ) * α)) := by
          rw [hdiv_2] at hcb_le
          exact hcb_le.trans (mul_le_mul_of_nonneg_left hm_L2 (by positivity))
      _ = ((2 : ℝ) ^ d * ρ ^ ((m : ℝ) * α)) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_two (ρ ^ ((m : ℝ) * α)),
            ← Real.rpow_mul hρ0.le]; ring_nf
  exact le_of_sq_le_sq hsq_avg (by positivity)

private lemma l1_osc_closedBall_of_iter {d : ℕ} (hd : 0 < d)
    (u : W1p volume (unitBallOpens (Euc d)) 2)
    {x₀ : Euc d} (hx₀ : x₀ ∈ Metric.closedBall 0 (1 / 2))
    {ρ α : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hα0 : 0 < α) {p : ℕ → ℝ}
    (hp_L2 : ∀ k, ⨍ z in Metric.ball x₀ ((1 / 2 : ℝ) * ρ ^ k),
      (W1p.value u z - p k) ^ 2 ∂volume ≤ (2 : ℝ) ^ d * ρ ^ (2 * (k : ℝ) * α))
    {r : ℝ} (hr : 0 < r) (hr14 : r ≤ 1 / 4) :
    ⨍ y in Metric.closedBall x₀ r,
      ‖W1p.value u y - ⨍ z in Metric.closedBall x₀ r, W1p.value u z ∂volume‖ ∂volume ≤
      (2 * (3 / 2 : ℝ) ^ ((d : ℝ) / 2 + α) * (2 / ρ) ^ ((d : ℝ) / 2 + α)) * r ^ α := by
  set C₁ : ℝ := (2 / ρ) ^ ((d : ℝ) / 2 + α)
  set Mcamp : ℝ := 2 * (3 / 2 : ℝ) ^ ((d : ℝ) / 2 + α) * C₁
  set s : ℝ := (3 / 2 : ℝ) * r
  have hs_pos : 0 < s := by positivity
  obtain ⟨k, _, _, hc⟩ :=
    setAverage_ball_sub_seq_le u hx₀ hρ0 hρ1 hα0 hp_L2 hs_pos (by dsimp [s]; linarith)
  set c := p k
  have hsub_s : Metric.closedBall x₀ r ⊆ Metric.ball x₀ s :=
    Metric.closedBall_subset_ball (by dsimp [s]; linarith)
  have hsub_1 : Metric.ball x₀ s ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro z hz; rw [Metric.mem_ball] at hz ⊢; rw [Metric.mem_closedBall] at hx₀
    have htri := dist_triangle z x₀ 0; dsimp [s] at hz; linarith
  have hsub_c1 := hsub_s.trans hsub_1
  have hint_s : IntegrableOn (fun z => (W1p.value u z - c) ^ 2) (Metric.ball x₀ s) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
        MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
      (memLp_value_ball_one u) hsub_1 measure_ball_lt_top.ne c
  have hint_u_cb := MeasureTheory.MemLp.integrableOn_of_subset
    (memLp_value_ball_one u) one_le_two hsub_c1 measure_closedBall_lt_top.ne
  have hcb_sq_le : ⨍ z in Metric.closedBall x₀ r, (W1p.value u z - c) ^ 2 ∂volume ≤
      (3 / 2 : ℝ) ^ d * (C₁ ^ 2 * s ^ (2 * α)) := by
    have h1 := setAverage_closedBall_sq_le_mul_setAverage_ball_sq hd hr (by dsimp [s]; linarith)
      hsub_s (fun z => W1p.value u z - c) hint_s
    have hdiv : s / r = 3 / 2 := by simp only [s]; field_simp [hr.ne']
    rw [hdiv] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  set avg := ⨍ z in Metric.closedBall x₀ r, W1p.value u z ∂volume
  have hint_avg_sq : IntegrableOn (fun z => ‖W1p.value u z - avg‖ ^ 2)
      (Metric.closedBall x₀ r) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
        MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
      (memLp_value_ball_one u) hsub_c1 measure_closedBall_lt_top.ne avg
  have h4_le : ⨍ z in Metric.closedBall x₀ r, ‖W1p.value u z - avg‖ ^ 2 ∂volume ≤
      4 * ((3 / 2 : ℝ) ^ d * (C₁ ^ 2 * s ^ (2 * α))) := by
    have hset := setIntegral_norm_sub_setAverage_sq_le measure_closedBall_lt_top.ne hint_u_cb
      (by simpa only [Real.norm_eq_abs, sq_abs] using hint_s.mono_set hsub_s)
    have hpos_cb := measureReal_closedBall_pos volume x₀ hr
    rw [setAverage_eq, smul_eq_mul] at hcb_sq_le; rw [setAverage_eq, smul_eq_mul]
    have h4' := mul_le_mul_of_nonneg_left hset (inv_nonneg.2 hpos_cb.le)
    have h4'' : (volume.real (Metric.closedBall x₀ r))⁻¹ *
        (4 * ∫ x in Metric.closedBall x₀ r, ‖W1p.value u x - c‖ ^ 2) ≤
        4 * ((3 / 2 : ℝ) ^ d * (C₁ ^ 2 * s ^ (2 * α))) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (by linarith :
        (volume.real (Metric.closedBall x₀ r))⁻¹ *
          (4 * ∫ x in Metric.closedBall x₀ r, (W1p.value u x - c) ^ 2) ≤
        4 * ((3 / 2 : ℝ) ^ d * (C₁ ^ 2 * s ^ (2 * α))))
    exact h4'.trans h4''
  have hjensen := sq_setAverage_norm_le_setAverage_norm_sq hint_avg_sq
  have hMcamp_sq : (Mcamp * r ^ α) ^ 2 = 4 * ((3 / 2 : ℝ) ^ d * (C₁ ^ 2 * s ^ (2 * α))) := by
    simp only [Mcamp, s, mul_pow, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hr.le,
      ← Real.rpow_two ((3 / 2 : ℝ) ^ ((d : ℝ) / 2 + α)), ← Real.rpow_two (r ^ α),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), ← Real.rpow_mul hr.le]
    have h1 : ((d : ℝ) / 2 + α) * 2 = (d : ℝ) + 2 * α := by ring
    have h2 : α * 2 = 2 * α := by ring
    rw [h1, h2, Real.rpow_add (by norm_num), Real.rpow_natCast (3 / 2 : ℝ) d]; ring
  exact le_of_sq_le_sq (hjensen.trans (h4_le.trans_eq hMcamp_sq.symm)) (by positivity)

/-- **All-scales Campanato oscillation decay and interior `C^{0,α}` theorem.** For `d ≥ 1`,
`α ∈ (0, 1)`, and `K ≥ 1`, there exist `δ₀ ∈ (0, 1)` and `C > 0` depending only on `d`, `α`, and
`K` such that for any measurable `F` with `0 ≤ F(x, z) ≤ K(1 + z²)`, any `δ ∈ (0, δ₀]`, and any
minimizer `u ∈ W^{1,2}(B_1)` of `perturbedDirichletEnergy F δ B_1` with `⨍_{B_1} u² ≤ 1`:
1. `|preciseRepresentative volume (W1p.value u) x| ≤ C` on `closedBall 0 (1 / 2)`,
2. `HolderOnWith C.toNNReal ⟨α, hα0.le⟩` holds for `preciseRepresentative volume (W1p.value u)` on
   `closedBall 0 (1 / 2)`,
3. `⨍_{ball x r} (u(y) - preciseRepresentative volume (W1p.value u) x)² dy ≤ C² r^{2α}` for all
   `x ∈ closedBall 0 (1 / 2)` and `0 < r < 1 / 2`,
4. `W1p.value u =ᵐ[volume.restrict (ball 0 1)] preciseRepresentative volume (W1p.value u)`. -/
theorem exists_holderOnWith_preciseRepresentative_of_isPerturbedDirichletMinimizer
    {d : ℕ} (hd : 0 < d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {K : ℝ} (hK : 1 ≤ K) :
    ∃ (δ₀ : ℝ) (C : ℝ), δ₀ ∈ Set.Ioo 0 1 ∧ 0 < C ∧
      ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}, Measurable (Function.uncurry F) →
        (∀ x z, 0 ≤ F x z ∧ F x z ≤ K * (1 + z ^ 2)) →
        ∀ {δ : ℝ}, δ ∈ Set.Ioc 0 δ₀ →
        ∀ {u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2},
          (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            (W1p.value u x) ^ 2 ∂volume) ≤ 1 →
          IsPerturbedDirichletMinimizer F δ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u →
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            |preciseRepresentative volume (W1p.value u) x| ≤ C) ∧
          HolderOnWith C.toNNReal ⟨α, hα0.le⟩
            (preciseRepresentative volume (W1p.value u))
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ∧
          (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
            ∀ r : ℝ, 0 < r → r < 1 / 2 →
              ⨍ y in Metric.ball x r,
                (W1p.value u y - preciseRepresentative volume (W1p.value u) x) ^ 2 ∂volume ≤
                C ^ 2 * r ^ (2 * α)) ∧
          (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)]
            preciseRepresentative volume (W1p.value u) := by
  set ρ := campanatoStepRho d α
  set M := campanatoStepBound d α
  have hρ0 : 0 < ρ := campanatoStepRho_pos d α
  have hρ1 : ρ < 1 := (campanatoStepRho_lt_half d hα0 hα1).trans (by norm_num)
  have hM1 : 1 ≤ M := one_le_campanatoStepBound d hα0 hα1
  have hρα_lt : ρ ^ α < 1 := Real.rpow_lt_one hρ0.le hρ1 hα0
  have h1ρα_pos : 0 < 1 - ρ ^ α := sub_pos.2 hρα_lt
  set Pinf : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * M / (1 - ρ ^ α)
  have hPinf_pos : 0 < Pinf := by positivity
  set K' : ℝ := K * (1 + 2 * Pinf ^ 2)
  have hK' : 1 ≤ K' := calc (1 : ℝ) ≤ K := hK
    _ = K * 1 := (mul_one K).symm
    _ ≤ K * (1 + 2 * Pinf ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith [sq_nonneg Pinf]) (by positivity)
  set δ₀ := campanatoStepDelta d α K'
  set C₁ : ℝ := (2 / ρ) ^ ((d : ℝ) / 2 + α)
  have hC₁_pos : 0 < C₁ := by positivity
  set Mcamp : ℝ := 2 * (3 / 2 : ℝ) ^ ((d : ℝ) / 2 + α) * C₁
  set αNN : ℝ≥0 := ⟨α, hα0.le⟩
  have hαNN : 0 < αNN := NNReal.coe_pos.1 hα0
  set Cholder : ℝ := 2 * (2 : ℝ) ^ α *
    ((2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-α)) * Mcamp + (2 : ℝ) ^ d * (1 / 4 : ℝ) ^ (-α))
  set Clin : ℝ := (2 : ℝ) ^ d + (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-α)) * (Mcamp * (1 / 4 : ℝ) ^ α)
  set Cball : ℝ := 2 * C₁ + 2 * Pinf * (2 / ρ) ^ α
  set C : ℝ := max Cholder (max Clin Cball)
  refine ⟨δ₀, C, campanatoStepDelta_mem_Ioo d hα0 hα1 hK',
    lt_max_of_lt_right (lt_max_of_lt_right (by positivity)), ?_⟩
  intro F hF_meas hF_bd δ hδ u hu_L2 hu_min
  have hL1_osc : ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
      ⨍ y in Metric.closedBall x₀ r,
        ‖W1p.value u y - ⨍ z in Metric.closedBall x₀ r, W1p.value u z ∂volume‖ ∂volume ≤
        Mcamp * r ^ α := by
    intro x₀ hx₀ r hr hr14
    obtain ⟨p, -, -, -, hp_L2⟩ :=
      exists_campanatoIterSeq hd hα0 hα1 hK hF_meas hF_bd hδ hu_L2 hu_min hx₀
    exact l1_osc_closedBall_of_iter hd u hx₀ hρ0 hρ1 hα0 hp_L2 hr hr14
  have hsub_14 : ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      Metric.closedBall x₀ (1 / 4) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    intro x₀ hx₀ z hz; rw [Metric.mem_closedBall] at hx₀ hz; rw [Metric.mem_ball]
    linarith [dist_triangle z x₀ 0]
  have hint_14 : ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      IntegrableOn (W1p.value u) (Metric.closedBall x₀ (1 / 4)) volume := fun x₀ hx₀ =>
    MeasureTheory.MemLp.integrableOn_of_subset
      (memLp_value_ball_one u) one_le_two (hsub_14 x₀ hx₀) measure_closedBall_lt_top.ne
  have havg_14 : ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ‖⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume‖ ≤ (2 : ℝ) ^ d := by
    intro x₀ hx₀
    have hint_sq_14 : IntegrableOn (fun y => ‖W1p.value u y‖ ^ 2)
        (Metric.closedBall x₀ (1 / 4)) volume := by
      simpa only [Real.norm_eq_abs, sq_abs, sub_zero] using
        MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
          (memLp_value_ball_one u) (hsub_14 x₀ hx₀) measure_closedBall_lt_top.ne 0
    have hj : (⨍ y in Metric.closedBall x₀ (1 / 4), |W1p.value u y| ∂volume) ^ 2 ≤
        ⨍ y in Metric.closedBall x₀ (1 / 4), (W1p.value u y) ^ 2 ∂volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        sq_setAverage_norm_le_setAverage_norm_sq hint_sq_14
    have hnorm_le : |⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume| ≤
        ⨍ y in Metric.closedBall x₀ (1 / 4), |W1p.value u y| ∂volume := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
      have hni : |∫ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume| ≤
          ∫ y in Metric.closedBall x₀ (1 / 4), |W1p.value u y| ∂volume := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (W1p.value u)
      exact mul_le_mul_of_nonneg_left hni (inv_nonneg.2 measureReal_nonneg)
    have hcb := setAverage_closedBall_sq_le_mul_setAverage_ball_sq hd
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
      (hsub_14 x₀ hx₀) (W1p.value u) (memLp_value_ball_one u).integrable_sq
    have hdiv : (1 / (1 / 4 : ℝ)) ^ d = ((2 : ℝ) ^ d) ^ 2 := by
      rw [show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have hsq_le : ‖⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume‖ ^ 2 ≤
        ((2 : ℝ) ^ d) ^ 2 :=
      calc ‖⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume‖ ^ 2
          = |⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume| ^ 2 := by
            rw [Real.norm_eq_abs]
        _ ≤ (⨍ y in Metric.closedBall x₀ (1 / 4), |W1p.value u y| ∂volume) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
        _ ≤ ⨍ y in Metric.closedBall x₀ (1 / 4), (W1p.value u y) ^ 2 ∂volume := hj
        _ ≤ (1 / (1 / 4 : ℝ)) ^ d *
              ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
                (W1p.value u y) ^ 2 ∂volume := hcb
        _ ≤ ((2 : ℝ) ^ d) ^ 2 * 1 := by rw [hdiv]; gcongr
        _ = ((2 : ℝ) ^ d) ^ 2 := mul_one _
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hholder_raw := holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le
    (μ := volume) (f := W1p.value u) (M := Mcamp) hαNN (by norm_num : (0 : ℝ) < 1 / 4)
    hint_14 hL1_osc havg_14
  rw [finrank_euclideanSpace_fin] at hholder_raw
  have hholder : HolderOnWith C.toNNReal αNN (preciseRepresentative volume (W1p.value u))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
    hholder_raw.mono_const (Real.toNNReal_le_toNNReal (le_max_left Cholder _))
  have hlinfty : ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      |preciseRepresentative volume (W1p.value u) x₀| ≤ C := by
    intro x₀ hx₀
    have hrate := norm_setAverage_closedBall_sub_preciseRepresentative_le
      (μ := volume) (f := W1p.value u) (M := Mcamp) hα0 (hint_14 x₀ hx₀) (hL1_osc x₀ hx₀)
      (by norm_num : (0 : ℝ) < 1 / 4) le_rfl
    rw [finrank_euclideanSpace_fin, Real.norm_eq_abs] at hrate
    have htri : |preciseRepresentative volume (W1p.value u) x₀| ≤
        |⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume| +
        |(⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume) -
          preciseRepresentative volume (W1p.value u) x₀| :=
      calc |preciseRepresentative volume (W1p.value u) x₀|
          = |(⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume) -
              ((⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume) -
                preciseRepresentative volume (W1p.value u) x₀)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    have havg' : |⨍ y in Metric.closedBall x₀ (1 / 4), W1p.value u y ∂volume| ≤ (2 : ℝ) ^ d := by
      simpa only [Real.norm_eq_abs] using havg_14 x₀ hx₀
    have hclin : Clin ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith [htri, havg', hrate, hclin]
  have hquad_osc : ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2),
      ∀ r : ℝ, 0 < r → r < 1 / 2 →
      ⨍ y in Metric.ball x₀ r,
        (W1p.value u y - preciseRepresentative volume (W1p.value u) x₀) ^ 2 ∂volume ≤
        C ^ 2 * r ^ (2 * α) := by
    intro x₀ hx₀ r hr hr_lt
    obtain ⟨p, -, hp_step, -, hp_L2⟩ :=
      exists_campanatoIterSeq hd hα0 hα1 hK hF_meas hF_bd hδ hu_L2 hu_min hx₀
    obtain ⟨k, _, hk_high, hpk_ball⟩ :=
      setAverage_ball_sub_seq_le u hx₀ hρ0 hρ1 hα0 hp_L2 hr hr_lt.le
    set rₖ : ℝ := (1 / 2 : ℝ) * ρ ^ k
    have hsub_rk : Metric.ball x₀ r ⊆ Metric.ball x₀ rₖ := Metric.ball_subset_ball hk_high
    have hsub_1 : Metric.ball x₀ rₖ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      intro z hz; have h1 := dist_add_half_mul_pow_le_one hx₀ hρ0 hρ1 k
      rw [Metric.mem_ball] at hz ⊢; dsimp only [rₖ] at hz; linarith [dist_triangle z x₀ 0]
    have hint_rk : IntegrableOn (fun z => (W1p.value u z - p k) ^ 2)
        (Metric.ball x₀ rₖ) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
        (memLp_value_ball_one u) hsub_1 measure_ball_lt_top.ne (p k)
    have hp_tail : ∀ j : ℕ,
        |p (k + j) - p k| ≤ Pinf * (ρ ^ ((k : ℝ) * α) - ρ ^ (((k + j : ℕ) : ℝ) * α)) := by
      intro j; induction j with
      | zero => simp
      | succ j ih =>
        have hstep_alg : Pinf * (ρ ^ ((k : ℝ) * α) - ρ ^ (((k + j : ℕ) : ℝ) * α)) +
            (2 : ℝ) ^ ((d : ℝ) / 2) * M * ρ ^ (((k + j : ℕ) : ℝ) * α) =
            Pinf * (ρ ^ ((k : ℝ) * α) - ρ ^ (((k + (j + 1) : ℕ) : ℝ) * α)) := by
          have hP : Pinf * (1 - ρ ^ α) = (2 : ℝ) ^ ((d : ℝ) / 2) * M := by
            simp only [Pinf]; field_simp [h1ρα_pos.ne']
          have hrpow : ρ ^ (((k + (j + 1) : ℕ) : ℝ) * α) =
              ρ ^ (((k + j : ℕ) : ℝ) * α) * ρ ^ α := by
            have hexp : (((k + (j + 1) : ℕ) : ℝ) * α) = ((k + j : ℕ) : ℝ) * α + α := by
              push_cast; ring
            rw [hexp, Real.rpow_add hρ0]
          rw [hrpow]; linear_combination -ρ ^ (((k + j : ℕ) : ℝ) * α) * hP
        calc |p (k + (j + 1)) - p k|
            = |(p (k + j + 1) - p (k + j)) + (p (k + j) - p k)| := by
              rw [← Nat.add_assoc, sub_add_sub_cancel]
          _ ≤ |p (k + j + 1) - p (k + j)| + |p (k + j) - p k| := abs_add_le _ _
          _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * M * ρ ^ (((k + j : ℕ) : ℝ) * α) +
              Pinf * (ρ ^ ((k : ℝ) * α) - ρ ^ (((k + j : ℕ) : ℝ) * α)) :=
              add_le_add (hp_step (k + j)) ih
          _ = Pinf * (ρ ^ ((k : ℝ) * α) - ρ ^ (((k + (j + 1) : ℕ) : ℝ) * α)) := by linarith
    have hpr_diff : |p k - preciseRepresentative volume (W1p.value u) x₀| ≤
        Pinf * ρ ^ ((k : ℝ) * α) := by
      have htend := tendsto_setAverage_closedBall_preciseRepresentative_of_setAverage_norm_sub_le
        (μ := volume) (f := W1p.value u) (M := Mcamp) hα0 (by norm_num : (0 : ℝ) < 1 / 4)
        (hL1_osc x₀ hx₀)
      let sSeq : ℕ → ℝ := fun j => (1 / 4 : ℝ) * ρ ^ (k + j)
      have hsSeq_tend : Tendsto sSeq atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun j => mul_pos (by norm_num) (pow_pos hρ0 (k + j)))
        have hpow : Tendsto (fun j : ℕ => ρ ^ (k + j)) atTop (𝓝 0) := by
          simp_rw [pow_add]
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (ρ ^ k)
        simpa [sSeq] using hpow.const_mul (1 / 4 : ℝ)
      have hbound_j : ∀ j : ℕ,
          |p k - ⨍ y in Metric.closedBall x₀ (sSeq j), W1p.value u y ∂volume| ≤
            Pinf * ρ ^ ((k : ℝ) * α) + (2 : ℝ) ^ d * ρ ^ (((k + j : ℕ) : ℝ) * α) := by
        intro j
        have hpm_avg := abs_setAverage_closedBall_sub_iter_le hd u hx₀ hρ0 hρ1 (k + j)
          (p (k + j)) (hp_L2 (k + j))
        have hpk_pm : |p k - p (k + j)| ≤ Pinf * ρ ^ ((k : ℝ) * α) := by
          rw [abs_sub_comm]
          refine (hp_tail j).trans (mul_le_mul_of_nonneg_left ?_ hPinf_pos.le)
          linarith [Real.rpow_pos_of_pos hρ0 (((k + j : ℕ) : ℝ) * α)]
        calc |p k - ⨍ y in Metric.closedBall x₀ (sSeq j), W1p.value u y ∂volume|
            = |(p k - p (k + j)) +
                (p (k + j) - ⨍ y in Metric.closedBall x₀ (sSeq j), W1p.value u y ∂volume)| := by
                congr 1; ring
          _ ≤ |p k - p (k + j)| +
                |p (k + j) - ⨍ y in Metric.closedBall x₀ (sSeq j), W1p.value u y ∂volume| :=
              abs_add_le _ _
          _ ≤ Pinf * ρ ^ ((k : ℝ) * α) + (2 : ℝ) ^ d * ρ ^ (((k + j : ℕ) : ℝ) * α) :=
              add_le_add hpk_pm hpm_avg
      have hlim_lhs : Tendsto (fun j : ℕ =>
          |p k - ⨍ y in Metric.closedBall x₀ (sSeq j), W1p.value u y ∂volume|) atTop
          (𝓝 |p k - preciseRepresentative volume (W1p.value u) x₀|) :=
        (tendsto_const_nhds.sub (htend.comp hsSeq_tend)).abs
      have hlim_rhs : Tendsto (fun j : ℕ =>
          Pinf * ρ ^ ((k : ℝ) * α) + (2 : ℝ) ^ d * ρ ^ (((k + j : ℕ) : ℝ) * α))
          atTop (𝓝 (Pinf * ρ ^ ((k : ℝ) * α))) := by
        have hrpow_j : ∀ j : ℕ,
            ρ ^ (((k + j : ℕ) : ℝ) * α) = ρ ^ ((k : ℝ) * α) * (ρ ^ α) ^ j := by
          intro j
          have hexp : (((k + j : ℕ) : ℝ) * α) = (k : ℝ) * α + (j : ℝ) * α := by push_cast; ring
          rw [hexp, Real.rpow_add hρ0]; congr 1
          rw [← Real.rpow_natCast (ρ ^ α) j, ← Real.rpow_mul hρ0.le, mul_comm]
        simp_rw [hrpow_j]
        have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos hρ0 α).le hρα_lt
        simpa using
          tendsto_const_nhds.add ((h0.const_mul (ρ ^ ((k : ℝ) * α))).const_mul ((2 : ℝ) ^ d))
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall hbound_j)
    have hpr_r : (p k - preciseRepresentative volume (W1p.value u) x₀) ^ 2 ≤
        (Pinf * (2 / ρ) ^ α) ^ 2 * r ^ (2 * α) := by
      have hρk_le : ρ ^ ((k : ℝ) * α) ≤ (2 / ρ) ^ α * r ^ α := by
        have hle : ρ ^ (k : ℝ) ≤ (2 / ρ) * r := by
          rw [Real.rpow_natCast]; have hmul : ρ ^ (k + 1) ≤ 2 * r := by linarith
          rw [pow_succ] at hmul
          calc ρ ^ k = ρ ^ k * ρ / ρ := by field_simp [hρ0.ne']
            _ ≤ (2 * r) / ρ := by gcongr
            _ = (2 / ρ) * r := by ring
        calc ρ ^ ((k : ℝ) * α) = (ρ ^ (k : ℝ)) ^ α := by
              rw [← Real.rpow_mul hρ0.le]
          _ ≤ ((2 / ρ) * r) ^ α := Real.rpow_le_rpow (by positivity) hle hα0.le
          _ = (2 / ρ) ^ α * r ^ α := Real.mul_rpow (by positivity) hr.le
      have habs : |p k - preciseRepresentative volume (W1p.value u) x₀| ≤
          Pinf * (2 / ρ) ^ α * r ^ α :=
        calc |p k - preciseRepresentative volume (W1p.value u) x₀|
            ≤ Pinf * ρ ^ ((k : ℝ) * α) := hpr_diff
          _ ≤ Pinf * ((2 / ρ) ^ α * r ^ α) := mul_le_mul_of_nonneg_left hρk_le hPinf_pos.le
          _ = Pinf * (2 / ρ) ^ α * r ^ α := by ring
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, ← Real.rpow_two (r ^ α), ← Real.rpow_mul hr.le, mul_comm α 2] at hsq
      exact hsq
    have hint_lhs : IntegrableOn
        (fun y => (W1p.value u y - preciseRepresentative volume (W1p.value u) x₀) ^ 2)
        (Metric.ball x₀ r) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        MeasureTheory.MemLp.integrableOn_norm_sub_sq_of_subset
        (memLp_value_ball_one u) (hsub_rk.trans hsub_1) measure_ball_lt_top.ne
        (preciseRepresentative volume (W1p.value u) x₀)
    have hint_2pk : IntegrableOn (fun y => 2 * (W1p.value u y - p k) ^ 2)
        (Metric.ball x₀ r) volume := (hint_rk.mono_set hsub_rk).const_mul 2
    have hint_2pr : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) =>
        2 * (p k - preciseRepresentative volume (W1p.value u) x₀) ^ 2) (Metric.ball x₀ r) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hpt_le : ⨍ y in Metric.ball x₀ r,
        (W1p.value u y - preciseRepresentative volume (W1p.value u) x₀) ^ 2 ∂volume ≤
        2 * (⨍ y in Metric.ball x₀ r, (W1p.value u y - p k) ^ 2 ∂volume) +
        2 * (p k - preciseRepresentative volume (W1p.value u) x₀) ^ 2 := by
      have hint_mono : ∫ y in Metric.ball x₀ r,
          (W1p.value u y - preciseRepresentative volume (W1p.value u) x₀) ^ 2 ≤
          ∫ y in Metric.ball x₀ r, (2 * (W1p.value u y - p k) ^ 2 +
            2 * (p k - preciseRepresentative volume (W1p.value u) x₀) ^ 2) :=
        integral_mono_ae hint_lhs (hint_2pk.add hint_2pr)
          (Eventually.of_forall fun y => by
            change (W1p.value u y - preciseRepresentative volume (W1p.value u) x₀) ^ 2 ≤
              2 * (W1p.value u y - p k) ^ 2 +
                2 * (p k - preciseRepresentative volume (W1p.value u) x₀) ^ 2
            nlinarith [sq_nonneg ((W1p.value u y - p k) -
              (p k - preciseRepresentative volume (W1p.value u) x₀))])
      rw [integral_add hint_2pk hint_2pr, integral_const_mul, setIntegral_const, smul_eq_mul]
        at hint_mono
      have hpos_r := measureReal_ball_pos volume x₀ hr
      have hmul_inv := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.2 hpos_r.le)
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      calc (volume.real (Metric.ball x₀ r))⁻¹ *
            ∫ y in Metric.ball x₀ r,
              (W1p.value u y - preciseRepresentative volume (W1p.value u) x₀) ^ 2
          ≤ (volume.real (Metric.ball x₀ r))⁻¹ *
              ((2 * ∫ a in Metric.ball x₀ r, (W1p.value u a - p k) ^ 2) +
                volume.real (Metric.ball x₀ r) *
                  (2 * (p k - preciseRepresentative volume (W1p.value u) x₀) ^ 2)) := hmul_inv
        _ = 2 * ((volume.real (Metric.ball x₀ r))⁻¹ *
                ∫ y in Metric.ball x₀ r, (W1p.value u y - p k) ^ 2) +
              2 * (p k - preciseRepresentative volume (W1p.value u) x₀) ^ 2 := by
              field_simp [hpos_r.ne']
    have hCball_sq : 2 * C₁ ^ 2 + 2 * (Pinf * (2 / ρ) ^ α) ^ 2 ≤ C ^ 2 := by
      have hle1 : 2 * C₁ ^ 2 + 2 * (Pinf * (2 / ρ) ^ α) ^ 2 ≤ Cball ^ 2 := by
        have hcross : 0 ≤ C₁ * (Pinf * (2 / ρ) ^ α) :=
          mul_nonneg hC₁_pos.le
            (mul_nonneg hPinf_pos.le (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2 / ρ) α))
        calc 2 * C₁ ^ 2 + 2 * (Pinf * (2 / ρ) ^ α) ^ 2
            ≤ 4 * C₁ ^ 2 + 8 * (C₁ * (Pinf * (2 / ρ) ^ α)) +
                4 * (Pinf * (2 / ρ) ^ α) ^ 2 := by
              linarith [sq_nonneg C₁, sq_nonneg (Pinf * (2 / ρ) ^ α), hcross]
          _ = Cball ^ 2 := by dsimp only [Cball]; ring
      exact hle1.trans (pow_le_pow_left₀ (by positivity)
        (le_trans (le_max_right _ _) (le_max_right _ _)) 2)
    calc ⨍ y in Metric.ball x₀ r,
          (W1p.value u y - preciseRepresentative volume (W1p.value u) x₀) ^ 2 ∂volume
        ≤ 2 * (⨍ y in Metric.ball x₀ r, (W1p.value u y - p k) ^ 2 ∂volume) +
            2 * (p k - preciseRepresentative volume (W1p.value u) x₀) ^ 2 := hpt_le
      _ ≤ 2 * (C₁ ^ 2 * r ^ (2 * α)) + 2 * ((Pinf * (2 / ρ) ^ α) ^ 2 * r ^ (2 * α)) :=
          add_le_add (mul_le_mul_of_nonneg_left hpk_ball (by norm_num))
            (mul_le_mul_of_nonneg_left hpr_r (by norm_num))
      _ = (2 * C₁ ^ 2 + 2 * (Pinf * (2 / ρ) ^ α) ^ 2) * r ^ (2 * α) := by ring
      _ ≤ C ^ 2 * r ^ (2 * α) := by gcongr
  exact ⟨hlinfty, hholder, hquad_osc,
    ae_restrict_ball_of_unitBallOpens (W1p.ae_eq_preciseRepresentative u)⟩

end AllScalesHolder

/-! ### Intended-domain non-constant benchmark witness -/

section Benchmark

/-- Explicit non-constant minimizer witness in dimension `d ≥ 1` for the perturbed Dirichlet
energy with `F(x, z) = (z - (1 / 2) * max (-1) (min 1 (x 0))) ^ 2`, `K = 2`, and arbitrary
`δ ≥ 0`. -/
theorem exists_nonconstant_isPerturbedDirichletMinimizer_unitBall
    {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
        (u : W1p volume (unitBallOpens (EuclideanSpace ℝ (Fin d))) 2),
      Measurable (Function.uncurry F) ∧
      (∀ x z, 0 ≤ F x z ∧ F x z ≤ 2 * (1 + z ^ 2)) ∧
      (⨍ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (W1p.value u x) ^ 2 ∂volume) ≤ 1 ∧
      IsPerturbedDirichletMinimizer F δ (unitBallOpens (EuclideanSpace ℝ (Fin d))) u ∧
      ∀ x ∈ (unitBallOpens (EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d))),
        preciseRepresentative volume (W1p.value u) x = (1 / 2 : ℝ) * x ⟨0, hd⟩ := by
  let i₀ : Fin d := ⟨0, hd⟩
  let η : Euc d → ℝ := fun x => (1 / 2 : ℝ) * max (-1) (min 1 (x i₀))
  let F : Euc d → ℝ → ℝ := fun x z => (z - η x) ^ 2
  have hF_meas : Measurable (Function.uncurry F) :=
    (by fun_prop : Continuous fun q : Euc d × ℝ => (q.2 - η q.1) ^ 2).measurable
  have hF_bd : ∀ x z, 0 ≤ F x z ∧ F x z ≤ 2 * (1 + z ^ 2) := by
    intro x z; refine ⟨sq_nonneg _, ?_⟩
    have hmax1 : -1 ≤ max (-1 : ℝ) (min 1 (x i₀)) := le_max_left _ _
    have hmax2 : max (-1 : ℝ) (min 1 (x i₀)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have hη_sq : (η x) ^ 2 ≤ 1 / 4 := by simp only [η, mul_pow]; nlinarith
    have h2 : (z - η x) ^ 2 ≤ 2 * z ^ 2 + 2 * (η x) ^ 2 := by nlinarith [sq_nonneg (z + η x)]
    linarith
  let ℓ : StrongDual ℝ (Euc d) := (1 / 2 : ℝ) • EuclideanSpace.proj i₀
  obtain ⟨u, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_continuousLinearMap (Omega := unitBallOpens (Euc d)) (p := 2)
      (mu := volume) (isBounded_unitBallOpens d) ℓ
  set w₀ := (InnerProductSpace.toDual ℝ (Euc d)).symm ℓ
  have hℓ_apply : ∀ x, ℓ x = (1 / 2 : ℝ) * x i₀ := fun x => by simp [ℓ]
  have hu_L2 : (⨍ x in Metric.ball (0 : Euc d) 1, (W1p.value u x) ^ 2 ∂volume) ≤ 1 := by
    have hle : (fun x => (W1p.value u x) ^ 2) ≤ᵐ[volume.restrict (Metric.ball 0 1)]
        fun _ => (1 : ℝ) := by
      filter_upwards [ae_restrict_ball_of_unitBallOpens hu_val,
        ae_restrict_mem measurableSet_ball] with x hx hmem
      rw [hx, hℓ_apply]; rw [Metric.mem_ball, dist_zero_right] at hmem
      have hxi : |x i₀| ≤ 1 := (PiLp.norm_apply_le x i₀).trans hmem.le
      rw [abs_le] at hxi; nlinarith
    have hmono := integral_mono_ae (memLp_value_ball_one u).integrable_sq
      (integrableOn_const measure_ball_lt_top.ne) hle
    have hpos := measureReal_ball_pos volume (0 : Euc d) one_pos
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
    simpa [setIntegral_const, smul_eq_mul] using hmono
  have hu_min : IsPerturbedDirichletMinimizer F δ (unitBallOpens (Euc d)) u := by
    rw [isPerturbedDirichletMinimizer_iff]; intro φ hφ
    rw [perturbedDirichletEnergy_eq_norm_gradient_sq_add F δ (unitBallOpens (Euc d)) u
        (integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq
          (volume_unitBallOpens_ne_top d) hF_meas hF_bd u),
      perturbedDirichletEnergy_eq_norm_gradient_sq_add F δ (unitBallOpens (Euc d)) (u + φ)
        (integrableOn_comp_value_of_nonneg_of_le_mul_one_add_sq
          (volume_unitBallOpens_ne_top d) hF_meas hF_bd (u + φ))]
    have hu_F_zero : ∫ x in unitBallOpens (Euc d), F x (W1p.value u x) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hu_val,
        ae_restrict_mem (unitBallOpens (Euc d)).isOpen.measurableSet] with x hx hmem
      rw [coe_unitBallOpens, Metric.mem_ball, dist_zero_right] at hmem
      have hxi : |x i₀| ≤ 1 := (PiLp.norm_apply_le x i₀).trans hmem.le
      rw [abs_le] at hxi
      have hmax : max (-1 : ℝ) (min 1 (x i₀)) = x i₀ := by
        rw [min_eq_right hxi.2, max_eq_right hxi.1]
      simp only [Pi.zero_apply]; dsimp only [F, η]; rw [hx, hℓ_apply, hmax]; ring
    have hup_F_nonneg : 0 ≤ δ * ∫ x in unitBallOpens (Euc d), F x (W1p.value (u + φ) x) :=
      mul_nonneg hδ (setIntegral_nonneg
        (unitBallOpens (Euc d)).isOpen.measurableSet fun x _ => (hF_bd x _).1)
    have hinner : ⟪W1p.gradient u, W1p.gradient φ⟫_ℝ = 0 := by
      rw [L2.inner_def]
      have h0 : ∫ x in unitBallOpens (Euc d), ⟪w₀, W1p.gradient φ x⟫_ℝ = 0 := by
        simpa only [real_inner_comm w₀] using
          W1p0.setIntegral_inner_gradient_eq_zero (mu := volume)
            (Omega := unitBallOpens (Euc d)) (isBounded_unitBallOpens d) ⟨φ, hφ⟩ w₀
      rw [← h0]; refine integral_congr_ae ?_; filter_upwards [hu_grad] with x hx; rw [hx]
    have hgrad_le : ‖W1p.gradient u‖ ^ 2 ≤ ‖W1p.gradient (u + φ)‖ ^ 2 := by
      have hadd : W1p.gradient (u + φ) = W1p.gradient u + W1p.gradient φ := map_add _ u φ
      rw [hadd, norm_add_sq_real, hinner, mul_zero, add_zero]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [hu_F_zero, mul_zero, add_zero]; linarith
  have hpr_eq : ∀ x ∈ (unitBallOpens (Euc d) : Set (Euc d)),
      preciseRepresentative volume (W1p.value u) x = (1 / 2 : ℝ) * x i₀ := fun x hx => by
    rw [← hℓ_apply x]
    exact preciseRepresentative_eq_of_continuousAt ((unitBallOpens (Euc d)).isOpen.mem_nhds hx)
      (W1p.integrableAtFilter_value_of_mem u hx) hu_val ℓ.continuous.continuousAt
  exact ⟨F, u, hF_meas, hF_bd, hu_L2, hu_min, hpr_eq⟩

end Benchmark

end PDE
