module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.HarmonicMapping.Basic
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.Analysis.Complex.Circle.CharacterExtension
import TauCeti.Analysis.Complex.Circle.Conj
import TauCeti.Analysis.Complex.Circle.HalfAngle
import TauCeti.Analysis.Complex.Circle.Path
import TauCeti.Analysis.Complex.Circle.PolarCurve
import TauCeti.Analysis.Complex.Circle.PowerRecurrence
import TauCeti.Analysis.Complex.Circle.Rotation
import TauCeti.Analysis.Complex.Circle.Torsion
import TauCeti.Analysis.Complex.Conformal.Jordan.Approach
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import TauCeti.Topology.Instances.AddCircle.Lift
import TauCeti.Topology.JordanCurve.Basic

/-!
# Radó's Covering Theorem for Univalent Planar Harmonic Mappings

This module proves **Radó's covering theorem** for injective planar harmonic mappings (and
quantitative Heinz-type boundary angle / Fourier estimates): an injective harmonic mapping from an
open disc `Metric.ball c r` (`0 < r`) into `ℂ` cannot be surjective onto `ℂ`.

The proof follows Heinz's self-contained boundary-angle argument via Carathéodory's theorem for
Jordan domains (`TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem`),
Invariance of Domain (`TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain`), circle-lift theory
(`TauCeti.Topology.Instances.AddCircle.Lift`), and elementary Fourier-moment / trigonometric bounds
without requiring radial-limit theorems.

## Main declarations

* `Complex.heinz_boundary_angle_lower_bound`: Heinz's quantitative boundary Fourier-moment
  contradiction for continuous degree-one circle lifts `θ : ℝ → ℝ` satisfying
  `θ (t + 2 * π) = θ t + 2 * π`, `∫_0^{2π} cos(θ t) = 0`, `∫_0^{2π} sin(θ t) = 0`,
  `0 ≤ ∫_0^{2π} sin(θ t) sin t ≤ π / 200`, and `‖∫_0^{2π} cos(θ t) exp(t * I)‖ ≤ π / 200`.
* `Complex.nonempty_compl_image_ball_of_harmonicOnNhd_injOn`: an injective harmonic mapping on
  `Metric.ball (0 : ℂ) 1` omits at least one complex value.
* `Complex.ne_univ_image_ball_of_harmonicOnNhd_injOn`: `f '' Metric.ball 0 1 ≠ Set.univ`.
* `Complex.nonempty_compl_image_ball_of_harmonicOnNhd_injOn_of_pos`,
  `Complex.ne_univ_image_ball_of_harmonicOnNhd_injOn_of_pos`: scaled versions on any open disc
  `Metric.ball c r` with `0 < r`.
* `Complex.not_harmonicOnNhd_injOn_univ`: no map on `Metric.ball (0 : ℂ) 1` (or `Metric.ball c r`
  with `0 < r`) is simultaneously harmonic, injective, and surjective onto `ℂ`.

## References

* Sujoy Majumder, Nabadwip Sarkar, Molla Basir Ahamed, *Differential Operators, Multiple Schwarz
  Functions, and the Bohr Radius of Stable Harmonic Maps*, arXiv:2511.11064 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate

/-! ### Heinz's boundary angle lower bound -/

section HeinzBoundaryAngle

private lemma continuous_exp_mul_I : Continuous fun t : ℝ ↦ Complex.exp ((t : ℂ) * I) := by
  fun_prop

private lemma abs_cos_sub_one_le_abs_sin (u : ℝ) :
    1 - |Real.cos u| ≤ |Real.sin u| := by
  have h1 : 1 - Real.cos u ^ 2 = Real.sin u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
  have hsq : (1 - |Real.cos u|) * (1 + |Real.cos u|) = |Real.sin u| ^ 2 := by
    rw [sq_abs]
    calc
      (1 - |Real.cos u|) * (1 + |Real.cos u|) = 1 - |Real.cos u| ^ 2 := by ring
      _ = 1 - Real.cos u ^ 2 := by rw [sq_abs]
      _ = Real.sin u ^ 2 := h1
  have hnonneg : 0 ≤ 1 - |Real.cos u| := sub_nonneg.mpr (Real.abs_cos_le_one u)
  have hge : 1 - |Real.cos u| ≤ 1 + |Real.cos u| := by linarith [abs_nonneg (Real.cos u)]
  have hmul : (1 - |Real.cos u|) ^ 2 ≤ |Real.sin u| ^ 2 := by
    calc
      (1 - |Real.cos u|) ^ 2 = (1 - |Real.cos u|) * (1 - |Real.cos u|) := sq _
      _ ≤ (1 - |Real.cos u|) * (1 + |Real.cos u|) := mul_le_mul_of_nonneg_left hge hnonneg
      _ = |Real.sin u| ^ 2 := hsq
  exact (sq_le_sq₀ hnonneg (abs_nonneg _)).mp hmul

private lemma sin_abs_ge_one_tenth_of_good {t : ℝ}
    (ht : t ∈ Icc (π / 20) (19 * π / 20) ∪ Icc (21 * π / 20) (39 * π / 20)) :
    (1 / 10 : ℝ) ≤ |Real.sin t| := by
  have hpi : 0 < π := Real.pi_pos
  have hid : 2 / π * (π / 20) = 1 / 10 := by
    field_simp [Real.pi_ne_zero]
    norm_num
  rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
  · rcases le_total t (π / 2) with ht_half | ht_half
    · have hmul := Real.mul_le_sin (by linarith) ht_half
      have hsin_nonneg : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [abs_of_nonneg hsin_nonneg]
      have hge : (1 / 10 : ℝ) ≤ 2 / π * t := by
        nlinarith [mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ 2 / π)]
      exact hge.trans hmul
    · have hu0 : 0 ≤ π - t := by linarith
      have hu1 : π - t ≤ π / 2 := by linarith
      have hmul := Real.mul_le_sin hu0 hu1
      rw [Real.sin_pi_sub] at hmul
      have hsin_nonneg : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [abs_of_nonneg hsin_nonneg]
      have hge : (1 / 10 : ℝ) ≤ 2 / π * (π - t) := by
        nlinarith [mul_le_mul_of_nonneg_left (show π / 20 ≤ π - t by linarith)
          (by positivity : (0 : ℝ) ≤ 2 / π)]
      exact hge.trans hmul
  · rcases le_total t (3 * π / 2) with ht_half | ht_half
    · have hu0 : 0 ≤ t - π := by linarith
      have hu1 : t - π ≤ π / 2 := by linarith
      have hmul := Real.mul_le_sin hu0 hu1
      rw [Real.sin_sub_pi] at hmul
      have hge : (1 / 10 : ℝ) ≤ 2 / π * (t - π) := by
        nlinarith [mul_le_mul_of_nonneg_left (show π / 20 ≤ t - π by linarith)
          (by positivity : (0 : ℝ) ≤ 2 / π)]
      exact (hge.trans hmul).trans (neg_le_abs _)
    · have hu0 : 0 ≤ 2 * π - t := by linarith
      have hu1 : 2 * π - t ≤ π / 2 := by linarith
      have hmul := Real.mul_le_sin hu0 hu1
      rw [Real.sin_two_pi_sub] at hmul
      have hge : (1 / 10 : ℝ) ≤ 2 / π * (2 * π - t) := by
        nlinarith [mul_le_mul_of_nonneg_left (show π / 20 ≤ 2 * π - t by linarith)
          (by positivity : (0 : ℝ) ≤ 2 / π)]
      exact (hge.trans hmul).trans (neg_le_abs _)

private lemma exists_shift_diff_eq_pi {θ : ℝ → ℝ} (hcont : Continuous θ)
    (hper : ∀ t, θ (t + 2 * π) = θ t + 2 * π) :
    ∃ s₀ : ℝ, θ (s₀ + π) - θ s₀ = π := by
  let g : ℝ → ℝ := fun s ↦ θ (s + π) - θ s
  have hg_cont : Continuous g := (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have hsum : g 0 + g π = 2 * π := by
    dsimp [g]
    have h2pi := hper 0
    rw [zero_add] at h2pi
    rw [show π + π = 2 * π by ring, zero_add, h2pi]
    ring
  have hpi_nonneg : 0 ≤ π := Real.pi_nonneg
  rcases le_total (g 0) π with h0 | h0
  · have hpi : π ≤ g π := by linarith
    have hmem : π ∈ Icc (g 0) (g π) := ⟨h0, hpi⟩
    obtain ⟨s₀, -, hs₀⟩ := intermediate_value_Icc hpi_nonneg hg_cont.continuousOn hmem
    exact ⟨s₀, hs₀⟩
  · have hpi : g π ≤ π := by linarith
    have hmem : π ∈ Icc (g π) (g 0) := ⟨hpi, h0⟩
    obtain ⟨s₀, -, hs₀⟩ := intermediate_value_Icc' hpi_nonneg hg_cont.continuousOn hmem
    exact ⟨s₀, hs₀⟩

private lemma integral_shift_two_pi_real {f : ℝ → ℝ} (hf : Function.Periodic f (2 * π)) (s₀ : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, f (t + s₀) = ∫ t in (0 : ℝ)..2 * π, f t := by
  rw [intervalIntegral.integral_comp_add_right f s₀]
  simpa only [zero_add, add_comm s₀] using hf.intervalIntegral_add_eq s₀ 0

private lemma integral_shift_two_pi_complex {f : ℝ → ℂ} (hf : Function.Periodic f (2 * π))
    (s₀ : ℝ) :
    ∫ t in (0 : ℝ)..2 * π, f (t + s₀) = ∫ t in (0 : ℝ)..2 * π, f t := by
  rw [intervalIntegral.integral_comp_add_right f s₀]
  simpa only [zero_add, add_comm s₀] using hf.intervalIntegral_add_eq s₀ 0

private lemma norm_integral_sigma_exp_eq {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb2 : b ≤ 2 * π) :
    ‖∫ t in (0 : ℝ)..2 * π,
        ((if a ≤ t ∧ t ≤ b then (-1 : ℝ) else 1 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)‖ =
      4 * |Real.sin ((b - a) / 2)| := by
  classical
  let σ : ℝ → ℝ := fun t ↦ if a ≤ t ∧ t ≤ b then -1 else 1
  let e : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * I)
  have hint_e : ∀ x y : ℝ, IntervalIntegrable e volume x y := fun x y ↦
    continuous_exp_mul_I.intervalIntegrable x y
  have hI0a : ∫ t in (0 : ℝ)..a, ((σ t : ℝ) : ℂ) * e t = ∫ t in (0 : ℝ)..a, e t := by
    refine intervalIntegral.integral_congr_Ioo_of_le ha0 fun t ht ↦ ?_
    have hnot : ¬ (a ≤ t ∧ t ≤ b) := fun h ↦ not_lt_of_ge h.1 ht.2
    simp [σ, hnot]
  have hIab : ∫ t in a..b, ((σ t : ℝ) : ℂ) * e t = -∫ t in a..b, e t := by
    have hcongr : ∫ t in a..b, ((σ t : ℝ) : ℂ) * e t = ∫ t in a..b, -e t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      simp [σ, ht.1, ht.2]
    rw [hcongr, intervalIntegral.integral_neg]
  have hIb2 : ∫ t in b..2 * π, ((σ t : ℝ) : ℂ) * e t = ∫ t in b..2 * π, e t := by
    refine intervalIntegral.integral_congr_Ioo_of_le hb2 fun t ht ↦ ?_
    have hnot : ¬ (a ≤ t ∧ t ≤ b) := fun h ↦ not_lt_of_ge h.2 ht.1
    simp [σ, hnot]
  have hint_σ_0a : IntervalIntegrable (fun t ↦ ((σ t : ℝ) : ℂ) * e t) volume 0 a := by
    rw [intervalIntegrable_congr_uIoo (g := e)]
    · exact hint_e 0 a
    · intro t ht
      rw [Set.uIoo_of_le ha0] at ht
      have hnot : ¬ (a ≤ t ∧ t ≤ b) := fun h ↦ not_lt_of_ge h.1 ht.2
      simp [σ, hnot]
  have hint_σ_ab : IntervalIntegrable (fun t ↦ ((σ t : ℝ) : ℂ) * e t) volume a b := by
    rw [intervalIntegrable_congr_uIoo (g := fun t ↦ -e t)]
    · exact (hint_e a b).neg
    · intro t ht
      rw [Set.uIoo_of_le hab] at ht
      simp [σ, ht.1.le, ht.2.le]
  have hint_σ_b2 : IntervalIntegrable (fun t ↦ ((σ t : ℝ) : ℂ) * e t) volume b (2 * π) := by
    rw [intervalIntegrable_congr_uIoo (g := e)]
    · exact hint_e b (2 * π)
    · intro t ht
      rw [Set.uIoo_of_le hb2] at ht
      have hnot : ¬ (a ≤ t ∧ t ≤ b) := fun h ↦ not_lt_of_ge h.2 ht.1
      simp [σ, hnot]
  have hsplit :
      (∫ t in (0 : ℝ)..2 * π, ((σ t : ℝ) : ℂ) * e t) =
        (∫ t in (0 : ℝ)..a, e t) - (∫ t in a..b, e t) + ∫ t in b..2 * π, e t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint_σ_0a hint_σ_ab
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_σ_0a.trans hint_σ_ab)
      hint_σ_b2
    rw [← h2, ← h1, hI0a, hIab, hIb2]
    ring
  have hsum_e : (∫ t in (0 : ℝ)..a, e t) + (∫ t in a..b, e t) + ∫ t in b..2 * π, e t = 0 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_e 0 a) (hint_e a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals ((hint_e 0 a).trans (hint_e a b))
      (hint_e b (2 * π))
    rw [h1, h2]
    have hcomp := integral_exp_mul_complex (c := I) (a := 0) (b := 2 * π) I_ne_zero
    have heq : (fun x : ℝ ↦ Complex.exp (I * x)) = e := by
      ext x
      simp [e, mul_comm]
    rw [heq] at hcomp
    rw [hcomp]
    have hexp2 : Complex.exp (I * ((2 * π : ℝ) : ℂ)) = 1 := by
      simpa [mul_comm, ofReal_mul, ofReal_ofNat] using Complex.exp_two_pi_mul_I
    rw [hexp2, ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
  have hneg_two :
      (∫ t in (0 : ℝ)..2 * π, ((σ t : ℝ) : ℂ) * e t) = -2 * ∫ t in a..b, e t := by
    linear_combination hsplit + hsum_e
  have hab_eval :
      ∫ t in a..b, e t = (Complex.exp ((b : ℂ) * I) - Complex.exp ((a : ℂ) * I)) / I := by
    have hcomp := integral_exp_mul_complex (c := I) (a := a) (b := b) I_ne_zero
    have heq : (fun x : ℝ ↦ Complex.exp (I * x)) = e := by
      ext x
      simp [e, mul_comm]
    simpa only [heq, mul_comm I] using hcomp
  have hexp_diff :
      Complex.exp ((b : ℂ) * I) - Complex.exp ((a : ℂ) * I) =
        2 * I * ((Real.sin ((b - a) / 2) : ℝ) : ℂ) *
          Complex.exp ((((b + a) / 2 : ℝ) : ℂ) * I) := by
    set m : ℝ := (b + a) / 2
    set d : ℝ := (b - a) / 2
    have hb_eq : (b : ℂ) * I = (m : ℂ) * I + (d : ℂ) * I := by
      dsimp [m, d]
      push_cast
      ring
    have ha_eq : (a : ℂ) * I = (m : ℂ) * I + ((-d : ℝ) : ℂ) * I := by
      dsimp [m, d]
      push_cast
      ring
    rw [hb_eq, ha_eq, Complex.exp_add, Complex.exp_add]
    simp only [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hneg_two, hab_eval, hexp_diff]
  have hsimp :
      -2 * ((2 * I * ((Real.sin ((b - a) / 2) : ℝ) : ℂ) *
          Complex.exp ((((b + a) / 2 : ℝ) : ℂ) * I)) / I) =
        ((-4 * Real.sin ((b - a) / 2) : ℝ) : ℂ) * Complex.exp ((((b + a) / 2 : ℝ) : ℂ) * I) := by
    field_simp [I_ne_zero]
    push_cast
    ring
  rw [hsimp, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_neg, show |(4 : ℝ)| = 4 by norm_num]

private lemma intervalIntegrable_ite_const_of_Icc {a b : ℝ} (c d : ℝ) (x y : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ if a ≤ t ∧ t ≤ b then c else d) volume x y := by
  have hm : Measurable (fun t : ℝ ↦ if a ≤ t ∧ t ≤ b then c else d) :=
    Measurable.ite (measurableSet_Icc : MeasurableSet (Icc a b)) measurable_const measurable_const
  refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := max |c| |d|))
    hm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  dsimp only
  split_ifs
  · exact le_max_left |c| |d|
  · exact le_max_right |c| |d|

private lemma integral_sigma_real_eq {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb2 : b ≤ 2 * π) :
    ∫ t in (0 : ℝ)..2 * π, (if a ≤ t ∧ t ≤ b then (-1 : ℝ) else 1) =
      2 * π - 2 * (b - a) := by
  classical
  let σ : ℝ → ℝ := fun t ↦ if a ≤ t ∧ t ≤ b then -1 else 1
  have hI0a : ∫ t in (0 : ℝ)..a, σ t = a := by
    have hcongr : ∫ t in (0 : ℝ)..a, σ t = ∫ _ in (0 : ℝ)..a, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le ha0 fun t ht ↦ ?_
      have hnot : ¬ (a ≤ t ∧ t ≤ b) := fun h ↦ not_lt_of_ge h.1 ht.2
      simp [σ, hnot]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have hIab : ∫ t in a..b, σ t = -(b - a) := by
    have hcongr : ∫ t in a..b, σ t = ∫ _ in a..b, (-1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hab] at ht
      simp [σ, ht.1, ht.2]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hIb2 : ∫ t in b..2 * π, σ t = 2 * π - b := by
    have hcongr : ∫ t in b..2 * π, σ t = ∫ _ in b..2 * π, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hb2 fun t ht ↦ ?_
      have hnot : ¬ (a ≤ t ∧ t ≤ b) := fun h ↦ not_lt_of_ge h.2 ht.1
      simp [σ, hnot]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hint_σ : ∀ x y : ℝ, IntervalIntegrable σ volume x y :=
    fun x y ↦ intervalIntegrable_ite_const_of_Icc (-1) 1 x y
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_σ 0 a) (hint_σ a b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals ((hint_σ 0 a).trans (hint_σ a b))
    (hint_σ b (2 * π))
  rw [← h2, ← h1, hI0a, hIab, hIb2]
  ring

private lemma integral_good_bad_bound {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_sin : (∫ t in (0 : ℝ)..2 * π, g t * |Real.sin t|) ≤ π / 200)
    (hg_le : ∀ t ∈ Icc (0 : ℝ) (2 * π), g t ≤ 2) :
    (∫ t in (0 : ℝ)..2 * π, g t) ≤ 9 * π / 20 := by
  have hpi : 0 < π := Real.pi_pos
  have hint_g : ∀ x y : ℝ, IntervalIntegrable g volume x y :=
    fun x y ↦ hg_cont.intervalIntegrable x y
  let p0 := (0 : ℝ)
  let p1 := π / 20
  let p2 := 19 * π / 20
  let p3 := 21 * π / 20
  let p4 := 39 * π / 20
  let p5 := 2 * π
  have h01 : p0 ≤ p1 := by positivity
  have h12 : p1 ≤ p2 := by dsimp [p1, p2]; linarith
  have h23 : p2 ≤ p3 := by dsimp [p2, p3]; linarith
  have h34 : p3 ≤ p4 := by dsimp [p3, p4]; linarith
  have h45 : p4 ≤ p5 := by dsimp [p4, p5]; linarith
  have hI1 : ∫ t in p0..p1, g t ≤ 2 * (π / 20) := by
    have hle := intervalIntegral.integral_mono_on h01 (hint_g p0 p1) intervalIntegrable_const
      fun t ht ↦ hg_le t ⟨ht.1, ht.2.trans (by dsimp [p1]; linarith)⟩
    refine hle.trans_eq ?_
    simp only [p0, p1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI3 : ∫ t in p2..p3, g t ≤ 2 * (π / 10) := by
    have hle := intervalIntegral.integral_mono_on h23 (hint_g p2 p3) intervalIntegrable_const
      fun t ht ↦ hg_le t ⟨by dsimp [p2] at ht; linarith [ht.1],
        by dsimp [p3] at ht; linarith [ht.2]⟩
    refine hle.trans_eq ?_
    simp only [p2, p3, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hI5 : ∫ t in p4..p5, g t ≤ 2 * (π / 20) := by
    have hle := intervalIntegral.integral_mono_on h45 (hint_g p4 p5) intervalIntegrable_const
      fun t ht ↦ hg_le t ⟨by dsimp [p4] at ht; linarith [ht.1], ht.2⟩
    refine hle.trans_eq ?_
    simp only [p4, p5, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hint_gsin : ∀ x y : ℝ, IntervalIntegrable (fun t ↦ g t * |Real.sin t|) volume x y :=
    fun x y ↦ (hg_cont.mul Real.continuous_sin.abs).intervalIntegrable x y
  have hgood1 : ∫ t in p1..p2, g t ≤ 10 * ∫ t in p1..p2, g t * |Real.sin t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h12 (hint_g p1 p2)
      ((hint_gsin p1 p2).const_mul 10) fun t ht ↦ ?_
    have hsin : (1 / 10 : ℝ) ≤ |Real.sin t| := sin_abs_ge_one_tenth_of_good (Or.inl ht)
    have hmul := mul_le_mul_of_nonneg_left hsin (hg_nonneg t)
    linarith
  have hgood2 : ∫ t in p3..p4, g t ≤ 10 * ∫ t in p3..p4, g t * |Real.sin t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on h34 (hint_g p3 p4)
      ((hint_gsin p3 p4).const_mul 10) fun t ht ↦ ?_
    have hsin : (1 / 10 : ℝ) ≤ |Real.sin t| := sin_abs_ge_one_tenth_of_good (Or.inr ht)
    have hmul := mul_le_mul_of_nonneg_left hsin (hg_nonneg t)
    linarith
  have hgood_sum :
      (∫ t in p1..p2, g t * |Real.sin t|) + ∫ t in p3..p4, g t * |Real.sin t| ≤
        ∫ t in (0 : ℝ)..2 * π, g t * |Real.sin t| := by
    have h0_12 : 0 ≤ ∫ t in p0..p1, g t * |Real.sin t| :=
      intervalIntegral.integral_nonneg h01 fun t _ ↦ mul_nonneg (hg_nonneg t) (abs_nonneg _)
    have h0_23 : 0 ≤ ∫ t in p2..p3, g t * |Real.sin t| :=
      intervalIntegral.integral_nonneg h23 fun t _ ↦ mul_nonneg (hg_nonneg t) (abs_nonneg _)
    have h0_45 : 0 ≤ ∫ t in p4..p5, g t * |Real.sin t| :=
      intervalIntegral.integral_nonneg h45 fun t _ ↦ mul_nonneg (hg_nonneg t) (abs_nonneg _)
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (hint_gsin p0 p1) (hint_gsin p1 p2)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      ((hint_gsin p0 p1).trans (hint_gsin p1 p2)) (hint_gsin p2 p3)
    have ha3 := intervalIntegral.integral_add_adjacent_intervals
      (((hint_gsin p0 p1).trans (hint_gsin p1 p2)).trans (hint_gsin p2 p3)) (hint_gsin p3 p4)
    have ha4 := intervalIntegral.integral_add_adjacent_intervals
      ((((hint_gsin p0 p1).trans (hint_gsin p1 p2)).trans (hint_gsin p2 p3)).trans
        (hint_gsin p3 p4))
      (hint_gsin p4 p5)
    dsimp [p0, p5] at ha4
    linarith
  have hsplit_g :
      ∫ t in (0 : ℝ)..2 * π, g t =
        (∫ t in p0..p1, g t) + (∫ t in p1..p2, g t) + (∫ t in p2..p3, g t) +
          (∫ t in p3..p4, g t) + (∫ t in p4..p5, g t) := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals (hint_g p0 p1) (hint_g p1 p2)
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      ((hint_g p0 p1).trans (hint_g p1 p2)) (hint_g p2 p3)
    have ha3 := intervalIntegral.integral_add_adjacent_intervals
      (((hint_g p0 p1).trans (hint_g p1 p2)).trans (hint_g p2 p3)) (hint_g p3 p4)
    have ha4 := intervalIntegral.integral_add_adjacent_intervals
      ((((hint_g p0 p1).trans (hint_g p1 p2)).trans (hint_g p2 p3)).trans (hint_g p3 p4))
      (hint_g p4 p5)
    dsimp [p0, p5] at ha4
    linarith
  linarith

private lemma intervalIntegrable_exp_mul_I (φ : ℝ → ℝ) (hφ : Continuous φ) (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Complex.exp ((φ t : ℂ) * I)) volume a b :=
  (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hφ).mul continuous_const)
    ).intervalIntegrable a b

private lemma sin_abs_mul_sin_eq_of_theta {θ₁ : ℝ → ℝ} (hmono : StrictMono θ₁)
    (h0 : θ₁ 0 = 0) (hpi : θ₁ π = π) (h2pi : θ₁ (2 * π) = 2 * π) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (2 * π)) :
    |Real.sin (θ₁ t)| * |Real.sin t| = Real.sin (θ₁ t) * Real.sin t := by
  rcases le_total t π with htp | htp
  · have hs1 : 0 ≤ Real.sin (θ₁ t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (h0 ▸ hmono.monotone ht.1) (hpi ▸ hmono.monotone htp)
    have hs2 : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 htp
    rw [abs_of_nonneg hs1, abs_of_nonneg hs2]
  · have hθtp : π ≤ θ₁ t := hpi ▸ hmono.monotone htp
    have hθt2 : θ₁ t ≤ 2 * π := h2pi ▸ hmono.monotone ht.2
    have hs1 : Real.sin (θ₁ t) ≤ 0 := by
      have h := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith : θ₁ t - π ≤ π)
      rw [Real.sin_sub_pi] at h
      linarith
    have hs2 : Real.sin t ≤ 0 := by
      have h := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [ht.2] : t - π ≤ π)
      rw [Real.sin_sub_pi] at h
      linarith
    rw [abs_of_nonpos hs1, abs_of_nonpos hs2, neg_mul_neg]

private lemma sigma_mul_cos_eq_abs_cos {θ₁ : ℝ → ℝ} (hmono : StrictMono θ₁)
    (h0 : θ₁ 0 = 0) (h2pi : θ₁ (2 * π) = 2 * π) {a b t : ℝ} (ha : θ₁ a = π / 2)
    (hb : θ₁ b = 3 * π / 2) (ht : t ∈ Icc (0 : ℝ) (2 * π)) :
    (if a ≤ t ∧ t ≤ b then (-1 : ℝ) else 1) * Real.cos (θ₁ t) = |Real.cos (θ₁ t)| := by
  split_ifs with h
  · have hθa : π / 2 ≤ θ₁ t := ha ▸ hmono.monotone h.1
    have hθb : θ₁ t ≤ 3 * π / 2 := hb ▸ hmono.monotone h.2
    have hcos_nonpos : Real.cos (θ₁ t) ≤ 0 := by
      have hc : 0 ≤ Real.cos (θ₁ t - π) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      rw [Real.cos_sub_pi] at hc
      linarith
    rw [neg_one_mul, abs_of_nonpos hcos_nonpos]
  · rw [one_mul]
    refine (abs_of_nonneg ?_).symm
    rw [not_and_or] at h
    rcases h with hlt | hgt
    · have ht_le : t ≤ a := (not_le.mp hlt).le
      have hθ0 : 0 ≤ θ₁ t := h0 ▸ hmono.monotone ht.1
      have hθa : θ₁ t ≤ π / 2 := ha ▸ hmono.monotone ht_le
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθa⟩
    · have hb_le : b ≤ t := (not_le.mp hgt).le
      have hθb : 3 * π / 2 ≤ θ₁ t := hb ▸ hmono.monotone hb_le
      have hθ2 : θ₁ t ≤ 2 * π := h2pi ▸ hmono.monotone ht.2
      have hc : 0 ≤ Real.cos (θ₁ t - 2 * π) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      simpa [Real.cos_sub_two_pi] using hc

private lemma abs_sin_ge_half_of_mem_Icc {u : ℝ} (hu1 : π / 6 ≤ u) (hu2 : u ≤ 5 * π / 6) :
    (1 / 2 : ℝ) ≤ |Real.sin u| := by
  have hpi : 0 < π := Real.pi_pos
  have hnonneg : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [abs_of_nonneg hnonneg]
  rcases le_total u (π / 2) with hhalf | hhalf
  · have hmono := Real.strictMonoOn_sin.monotoneOn
      (⟨by linarith, by linarith⟩ : π / 6 ∈ Icc (-(π / 2)) (π / 2))
      (⟨by linarith, hhalf⟩ : u ∈ Icc (-(π / 2)) (π / 2)) hu1
    simpa [Real.sin_pi_div_six] using hmono
  · have hmono := Real.strictMonoOn_sin.monotoneOn
      (⟨by linarith, by linarith⟩ : π / 6 ∈ Icc (-(π / 2)) (π / 2))
      (⟨by linarith, by linarith⟩ : π - u ∈ Icc (-(π / 2)) (π / 2)) (by linarith)
    simpa [Real.sin_pi_div_six, Real.sin_pi_sub] using hmono

/-- **Heinz's boundary angle lemma:** a continuous degree-one circle lift `θ : ℝ → ℝ` satisfying
`θ (t + 2 * π) = θ t + 2 * π` cannot have zero `e^{iθ}` mean while simultaneously keeping both
`‖∫_0^{2π} exp((θ t - t) * I) dt‖ ≤ π/200` and `‖∫_0^{2π} exp((θ t + t) * I) dt‖ ≤ π/200`. -/
theorem heinz_boundary_angle_lower_bound {θ : ℝ → ℝ} (hcont : Continuous θ)
    (hmono : StrictMono θ) (hper : ∀ t, θ (t + 2 * π) = θ t + 2 * π)
    (hcos0 : ∫ t in (0 : ℝ)..2 * π, Real.cos (θ t) = 0)
    (hsin0 : ∫ t in (0 : ℝ)..2 * π, Real.sin (θ t) = 0)
    (hdiff_exp_le :
      ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ t - t : ℝ) : ℂ) * I)‖ ≤ π / 200)
    (hadd_exp_le :
      ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ t + t : ℝ) : ℂ) * I)‖ ≤ π / 200) :
    False := by
  have hpi : 0 < π := Real.pi_pos
  obtain ⟨s₀, hs₀⟩ := exists_shift_diff_eq_pi hcont hper
  let θ₁ : ℝ → ℝ := fun t ↦ θ (t + s₀) - θ s₀
  have hθ₁_cont : Continuous θ₁ :=
    (hcont.comp (continuous_id.add continuous_const)).sub continuous_const
  have hθ₁_mono : StrictMono θ₁ := fun _ _ hxy ↦
    sub_lt_sub_right (hmono (by linarith)) (θ s₀)
  have hθ₁_per : ∀ t, θ₁ (t + 2 * π) = θ₁ t + 2 * π := fun t ↦ by
    dsimp [θ₁]
    rw [show t + 2 * π + s₀ = t + s₀ + 2 * π by ring, hper]
    ring
  have hθ₁_zero : θ₁ 0 = 0 := by simp [θ₁]
  have hθ₁_pi : θ₁ π = π := by
    dsimp [θ₁]
    rw [add_comm π s₀]
    exact hs₀
  have hθ₁_two_pi : θ₁ (2 * π) = 2 * π := by
    simpa [hθ₁_zero] using hθ₁_per 0
  have hcos_shift : ∫ t in (0 : ℝ)..2 * π, Real.cos (θ (t + s₀)) = 0 := by
    have hper_cos : Function.Periodic (fun t ↦ Real.cos (θ t)) (2 * π) := fun t ↦ by
      dsimp only
      rw [hper, Real.cos_add_two_pi]
    rw [integral_shift_two_pi_real hper_cos s₀, hcos0]
  have hsin_shift : ∫ t in (0 : ℝ)..2 * π, Real.sin (θ (t + s₀)) = 0 := by
    have hper_sin : Function.Periodic (fun t ↦ Real.sin (θ t)) (2 * π) := fun t ↦ by
      dsimp only
      rw [hper, Real.sin_add_two_pi]
    rw [integral_shift_two_pi_real hper_sin s₀, hsin0]
  have hcos1_zero : ∫ t in (0 : ℝ)..2 * π, Real.cos (θ₁ t) = 0 := by
    have hfun : (fun t ↦ Real.cos (θ₁ t)) =
        fun t ↦ Real.cos (θ s₀) * Real.cos (θ (t + s₀)) +
          Real.sin (θ s₀) * Real.sin (θ (t + s₀)) := by
      ext t
      dsimp [θ₁]
      rw [Real.cos_sub]
      ring
    have hint_c : IntervalIntegrable (fun t ↦ Real.cos (θ (t + s₀))) volume 0 (2 * π) :=
      (Real.continuous_cos.comp
        (hcont.comp (continuous_id.add continuous_const))).intervalIntegrable 0 (2 * π)
    have hint_s : IntervalIntegrable (fun t ↦ Real.sin (θ (t + s₀))) volume 0 (2 * π) :=
      (Real.continuous_sin.comp
        (hcont.comp (continuous_id.add continuous_const))).intervalIntegrable 0 (2 * π)
    rw [hfun, intervalIntegral.integral_add (hint_c.const_mul _) (hint_s.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_shift, hsin_shift]
    ring
  let A₁ : ℂ := ∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ₁ t - t : ℝ) : ℂ) * I)
  let B₁ : ℂ := ∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ₁ t + t : ℝ) : ℂ) * I)
  have hA₁_le : ‖A₁‖ ≤ π / 200 := by
    have hper_diff :
        Function.Periodic (fun t ↦ Complex.exp (((θ t - t : ℝ) : ℂ) * I)) (2 * π) :=
      fun t ↦ by
        dsimp only
        rw [hper]
        congr 2
        push_cast
        ring
    have hshift :
        (∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ (t + s₀) - (t + s₀) : ℝ) : ℂ) * I)) =
          ∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ t - t : ℝ) : ℂ) * I) :=
      integral_shift_two_pi_complex hper_diff s₀
    have hfac :
        A₁ = Complex.exp (((s₀ - θ s₀ : ℝ) : ℂ) * I) *
          ∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ (t + s₀) - (t + s₀) : ℝ) : ℂ) * I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      dsimp [θ₁]
      push_cast
      ring
    rw [hfac, hshift, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact hdiff_exp_le
  have hB₁_le : ‖B₁‖ ≤ π / 200 := by
    have hper_add :
        Function.Periodic (fun t ↦ Complex.exp (((θ t + t : ℝ) : ℂ) * I)) (2 * π) :=
      fun t ↦ by
        dsimp only
        rw [hper, show θ t + 2 * π + (t + 2 * π) = (θ t + t) + 2 * (2 * π) by ring,
          ofReal_add, add_mul, Complex.exp_add, ofReal_mul, ofReal_mul, ofReal_ofNat,
          show (2 * (2 * π) : ℂ) * I = ((2 : ℕ) : ℂ) * (2 * ↑π * I) by norm_num; ring,
          exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    have hshift :
        (∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ (t + s₀) + (t + s₀) : ℝ) : ℂ) * I)) =
          ∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ t + t : ℝ) : ℂ) * I) :=
      integral_shift_two_pi_complex hper_add s₀
    have hfac :
        B₁ = Complex.exp (((-(θ s₀ + s₀) : ℝ) : ℂ) * I) *
          ∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ (t + s₀) + (t + s₀) : ℝ) : ℂ) * I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← Complex.exp_add]
      congr 1
      dsimp [θ₁]
      push_cast
      ring
    rw [hfac, hshift, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    exact hadd_exp_le
  have hcos_exp_1_le :
      ‖∫ t in (0 : ℝ)..2 * π, (Real.cos (θ₁ t) : ℂ) * Complex.exp ((t : ℂ) * I)‖ ≤ π / 200 := by
    have heq_fun : (fun t ↦ (Real.cos (θ₁ t) : ℂ) * Complex.exp ((t : ℂ) * I)) =
        fun t ↦ (Complex.exp (((θ₁ t + t : ℝ) : ℂ) * I) +
          starRingEnd ℂ (Complex.exp (((θ₁ t - t : ℝ) : ℂ) * I))) / 2 := by
      ext t
      have hconj : starRingEnd ℂ (Complex.exp (((θ₁ t - t : ℝ) : ℂ) * I)) =
          Complex.exp (((t - θ₁ t : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      set u := θ₁ t
      rw [hconj, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        Real.cos_add, Real.sin_add, Real.cos_sub t u, Real.sin_sub t u]
      push_cast
      ring
    have hint_add : IntervalIntegrable (fun t ↦ Complex.exp (((θ₁ t + t : ℝ) : ℂ) * I))
        volume 0 (2 * π) :=
      intervalIntegrable_exp_mul_I (fun t ↦ θ₁ t + t) (hθ₁_cont.add continuous_id) 0 (2 * π)
    have hint_sub : IntervalIntegrable
        (fun t ↦ starRingEnd ℂ (Complex.exp (((θ₁ t - t : ℝ) : ℂ) * I))) volume 0 (2 * π) :=
      (Complex.conjCLE.continuous.comp
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (hθ₁_cont.sub continuous_id)).mul continuous_const))
        ).intervalIntegrable 0 (2 * π)
    have heq_int :
        (∫ t in (0 : ℝ)..2 * π, (Real.cos (θ₁ t) : ℂ) * Complex.exp ((t : ℂ) * I)) =
          (B₁ + starRingEnd ℂ A₁) / 2 := by
      rw [heq_fun, intervalIntegral.integral_div, intervalIntegral.integral_add hint_add hint_sub,
        intervalIntegral.intervalIntegral_conj]
    rw [heq_int, norm_div, Complex.norm_ofNat]
    have htri : ‖B₁ + starRingEnd ℂ A₁‖ ≤ ‖B₁‖ + ‖A₁‖ := by
      simpa only [Complex.norm_conj] using norm_add_le B₁ (starRingEnd ℂ A₁)
    linarith
  have hsin_sin_1_le :
      (∫ t in (0 : ℝ)..2 * π, Real.sin (θ₁ t) * Real.sin t) ≤ π / 200 := by
    have heq_fun : (fun t ↦ Real.sin (θ₁ t) * Real.sin t) =
        fun t ↦ ((Complex.exp (((θ₁ t - t : ℝ) : ℂ) * I)).re -
          (Complex.exp (((θ₁ t + t : ℝ) : ℂ) * I)).re) / 2 := by
      ext t
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im]
      rw [Real.cos_sub, Real.cos_add]
      ring
    have hint_diff : IntervalIntegrable (fun t ↦ Complex.exp (((θ₁ t - t : ℝ) : ℂ) * I))
        volume 0 (2 * π) :=
      intervalIntegrable_exp_mul_I (fun t ↦ θ₁ t - t) (hθ₁_cont.sub continuous_id) 0 (2 * π)
    have hint_add : IntervalIntegrable (fun t ↦ Complex.exp (((θ₁ t + t : ℝ) : ℂ) * I))
        volume 0 (2 * π) :=
      intervalIntegrable_exp_mul_I (fun t ↦ θ₁ t + t) (hθ₁_cont.add continuous_id) 0 (2 * π)
    have hint_diff_re :
        IntervalIntegrable (fun t ↦ (Complex.exp (((θ₁ t - t : ℝ) : ℂ) * I)).re)
          volume 0 (2 * π) :=
      (Complex.continuous_re.comp (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hθ₁_cont.sub continuous_id)).mul
          continuous_const))).intervalIntegrable 0 (2 * π)
    have hint_add_re :
        IntervalIntegrable (fun t ↦ (Complex.exp (((θ₁ t + t : ℝ) : ℂ) * I)).re)
          volume 0 (2 * π) :=
      (Complex.continuous_re.comp (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hθ₁_cont.add continuous_id)).mul
          continuous_const))).intervalIntegrable 0 (2 * π)
    have heq_int :
        (∫ t in (0 : ℝ)..2 * π, Real.sin (θ₁ t) * Real.sin t) = (A₁.re - B₁.re) / 2 := by
      rw [heq_fun, intervalIntegral.integral_div,
        intervalIntegral.integral_sub hint_diff_re hint_add_re]
      have hA_re : (∫ t in (0 : ℝ)..2 * π, (Complex.exp (((θ₁ t - t : ℝ) : ℂ) * I)).re) =
          A₁.re := Complex.reCLM.intervalIntegral_comp_comm hint_diff
      have hB_re : (∫ t in (0 : ℝ)..2 * π, (Complex.exp (((θ₁ t + t : ℝ) : ℂ) * I)).re) =
          B₁.re := Complex.reCLM.intervalIntegral_comp_comm hint_add
      rw [hA_re, hB_re]
    rw [heq_int]
    have hA_bd : A₁.re ≤ ‖A₁‖ := (Complex.abs_re_le_norm A₁).trans' (le_abs_self _)
    have hB_bd : -B₁.re ≤ ‖B₁‖ := (Complex.abs_re_le_norm B₁).trans' (neg_le_abs _)
    linarith
  have ha_mem : π / 2 ∈ Icc (θ₁ 0) (θ₁ π) := by rw [hθ₁_zero, hθ₁_pi]; constructor <;> linarith
  obtain ⟨a, ha_icc, ha_eq⟩ := intermediate_value_Icc hpi.le hθ₁_cont.continuousOn ha_mem
  have ha_pos : 0 < a := lt_of_le_of_ne ha_icc.1 fun heq ↦ by
    rw [← heq, hθ₁_zero] at ha_eq; linarith
  have ha_lt_pi : a < π := lt_of_le_of_ne ha_icc.2 fun heq ↦ by
    rw [heq, hθ₁_pi] at ha_eq; linarith
  have hb_mem : 3 * π / 2 ∈ Icc (θ₁ π) (θ₁ (2 * π)) := by
    rw [hθ₁_pi, hθ₁_two_pi]; constructor <;> linarith
  obtain ⟨b, hb_icc, hb_eq⟩ :=
    intermediate_value_Icc (by linarith : π ≤ 2 * π) hθ₁_cont.continuousOn hb_mem
  have hpi_lt_b : π < b := lt_of_le_of_ne hb_icc.1 fun heq ↦ by
    rw [← heq, hθ₁_pi] at hb_eq; linarith
  have hb_lt_2pi : b < 2 * π := lt_of_le_of_ne hb_icc.2 fun heq ↦ by
    rw [heq, hθ₁_two_pi] at hb_eq; linarith
  have ha0 : 0 ≤ a := ha_pos.le
  have hab : a ≤ b := (ha_lt_pi.trans hpi_lt_b).le
  have hb2 : b ≤ 2 * π := hb_lt_2pi.le
  let σ : ℝ → ℝ := fun t ↦ if a ≤ t ∧ t ≤ b then -1 else 1
  let g : ℝ → ℝ := fun t ↦ 1 - |Real.cos (θ₁ t)|
  have hg_cont : Continuous g := continuous_const.sub (Real.continuous_cos.comp hθ₁_cont).abs
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t ↦ sub_nonneg.mpr (Real.abs_cos_le_one _)
  have hg_le : ∀ t ∈ Icc (0 : ℝ) (2 * π), g t ≤ 2 := fun t _ ↦ by
    dsimp [g]; linarith [abs_nonneg (Real.cos (θ₁ t))]
  have hg_sin_le : (∫ t in (0 : ℝ)..2 * π, g t * |Real.sin t|) ≤ π / 200 := by
    have hint_l : IntervalIntegrable (fun t ↦ g t * |Real.sin t|) volume 0 (2 * π) :=
      (hg_cont.mul Real.continuous_sin.abs).intervalIntegrable 0 (2 * π)
    have hint_r : IntervalIntegrable (fun t ↦ Real.sin (θ₁ t) * Real.sin t) volume 0 (2 * π) :=
      ((Real.continuous_sin.comp hθ₁_cont).mul Real.continuous_sin).intervalIntegrable 0 (2 * π)
    refine (intervalIntegral.integral_mono_on (by positivity) hint_l hint_r fun t ht ↦ ?_).trans
      hsin_sin_1_le
    calc
      g t * |Real.sin t| ≤ |Real.sin (θ₁ t)| * |Real.sin t| :=
        mul_le_mul_of_nonneg_right (abs_cos_sub_one_le_abs_sin (θ₁ t)) (abs_nonneg _)
      _ = Real.sin (θ₁ t) * Real.sin t :=
        sin_abs_mul_sin_eq_of_theta hθ₁_mono hθ₁_zero hθ₁_pi hθ₁_two_pi ht
  have hg_int_le : (∫ t in (0 : ℝ)..2 * π, g t) ≤ 9 * π / 20 :=
    integral_good_bad_bound hg_cont hg_nonneg hg_sin_le hg_le
  have hdiff_eq_g : ∀ t ∈ Icc (0 : ℝ) (2 * π), |σ t - Real.cos (θ₁ t)| = g t := fun t ht ↦ by
    have hσ_mul := sigma_mul_cos_eq_abs_cos hθ₁_mono hθ₁_zero hθ₁_two_pi ha_eq hb_eq ht
    have hσ_sq : σ t * σ t = 1 := by dsimp [σ]; split_ifs <;> norm_num
    have hfac : σ t - Real.cos (θ₁ t) = σ t * g t := by
      dsimp [g]
      calc
        σ t - Real.cos (θ₁ t) = σ t * 1 - 1 * Real.cos (θ₁ t) := by ring
        _ = σ t * (σ t * σ t) - (σ t * σ t) * Real.cos (θ₁ t) := by rw [hσ_sq]
        _ = σ t * (1 - σ t * Real.cos (θ₁ t)) := by
          rw [show σ t * (σ t * σ t) - σ t * σ t * Real.cos (θ₁ t) =
            σ t * (σ t * σ t - σ t * Real.cos (θ₁ t)) by ring, hσ_sq]
        _ = σ t * (1 - |Real.cos (θ₁ t)|) := by rw [hσ_mul]
    rw [hfac, abs_mul, abs_of_nonneg (hg_nonneg t)]
    have hσ_abs : |σ t| = 1 := by dsimp [σ]; split_ifs <;> norm_num
    rw [hσ_abs, one_mul]
  have hint_σ : IntervalIntegrable σ volume 0 (2 * π) :=
    intervalIntegrable_ite_const_of_Icc (-1) 1 0 (2 * π)
  have hint_cos1 : IntervalIntegrable (fun t ↦ Real.cos (θ₁ t)) volume 0 (2 * π) :=
    (Real.continuous_cos.comp hθ₁_cont).intervalIntegrable 0 (2 * π)
  have habs_sigma : |2 * π - 2 * (b - a)| ≤ 9 * π / 20 := by
    have hsub : 2 * π - 2 * (b - a) = ∫ t in (0 : ℝ)..2 * π, (σ t - Real.cos (θ₁ t)) := by
      rw [intervalIntegral.integral_sub hint_σ hint_cos1, hcos1_zero, sub_zero,
        integral_sigma_real_eq ha0 hab hb2]
    rw [hsub]
    calc
      |∫ t in (0 : ℝ)..2 * π, (σ t - Real.cos (θ₁ t))|
          ≤ ∫ t in (0 : ℝ)..2 * π, |σ t - Real.cos (θ₁ t)| :=
        intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ = ∫ t in (0 : ℝ)..2 * π, g t :=
        intervalIntegral.integral_congr fun t ht ↦
          hdiff_eq_g t (Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π) ▸ ht)
      _ ≤ 9 * π / 20 := hg_int_le
  have hba_bounds : π / 6 ≤ (b - a) / 2 ∧ (b - a) / 2 ≤ 5 * π / 6 := by
    rw [abs_le] at habs_sigma
    constructor <;> linarith
  have hsin_lb : (1 / 2 : ℝ) ≤ |Real.sin ((b - a) / 2)| :=
    abs_sin_ge_half_of_mem_Icc hba_bounds.1 hba_bounds.2
  have hnorm_σ_lb :
      (2 : ℝ) ≤ ‖∫ t in (0 : ℝ)..2 * π, ((σ t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)‖ := by
    rw [norm_integral_sigma_exp_eq ha0 hab hb2]
    linarith
  have hint_cos1_exp :
      IntervalIntegrable (fun t ↦ (Real.cos (θ₁ t) : ℂ) * Complex.exp ((t : ℂ) * I))
        volume 0 (2 * π) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp hθ₁_cont)).mul
      continuous_exp_mul_I).intervalIntegrable 0 (2 * π)
  have hint_σ_c : IntervalIntegrable
      (fun t ↦ ((σ t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) volume 0 (2 * π) := by
    have hm : Measurable (fun t ↦ ((σ t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) :=
      (Complex.continuous_ofReal.measurable.comp
        (Measurable.ite measurableSet_Icc measurable_const measurable_const)).mul
        continuous_exp_mul_I.measurable
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
      hm.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one]
    dsimp [σ]; split_ifs <;> norm_num
  have hint_diff_exp :
      IntervalIntegrable (fun t ↦ ((σ t - Real.cos (θ₁ t) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I))
        volume 0 (2 * π) := by
    have heq : (fun t ↦ ((σ t - Real.cos (θ₁ t) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) =
        fun t ↦ ((σ t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I) -
          (Real.cos (θ₁ t) : ℂ) * Complex.exp ((t : ℂ) * I) := by
      ext t; push_cast; ring
    rw [heq]
    exact hint_σ_c.sub hint_cos1_exp
  have hnorm_diff_le :
      ‖∫ t in (0 : ℝ)..2 * π, ((σ t - Real.cos (θ₁ t) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)‖ ≤
        9 * π / 20 := by
    calc
      ‖∫ t in (0 : ℝ)..2 * π, ((σ t - Real.cos (θ₁ t) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)‖
          ≤ ∫ t in (0 : ℝ)..2 * π,
              ‖((σ t - Real.cos (θ₁ t) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ = ∫ t in (0 : ℝ)..2 * π, g t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one]
        exact hdiff_eq_g t (Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * π) ▸ ht)
      _ ≤ 9 * π / 20 := hg_int_le
  have hsplit_σ :
      (∫ t in (0 : ℝ)..2 * π, ((σ t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) =
        (∫ t in (0 : ℝ)..2 * π, ((σ t - Real.cos (θ₁ t) : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)) +
          ∫ t in (0 : ℝ)..2 * π, (Real.cos (θ₁ t) : ℂ) * Complex.exp ((t : ℂ) * I) := by
    rw [← intervalIntegral.integral_add hint_diff_exp hint_cos1_exp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    push_cast; ring
  have hnorm_σ_ub :
      ‖∫ t in (0 : ℝ)..2 * π, ((σ t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * I)‖ ≤ 91 * π / 200 := by
    rw [hsplit_σ]
    exact (norm_add_le _ _).trans (by linarith)
  linarith [Real.pi_lt_four]

end HeinzBoundaryAngle

/-! ### Radó's covering theorem for injective planar harmonic mappings -/

section RadoCovering

private lemma circleIntegral_zero_eq_zero_of_zero {U : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hU : DiffContOnCl ℂ U (ball 0 ρ)) (hU0 : U 0 = 0) :
    ∫ t in (0 : ℝ)..2 * π, U (circleMap 0 ρ t) = 0 := by
  have hci := hU.circleIntegral_one_div_sub_center_pow_smul hρ 0
  have heq : (∮ z in C(0, ρ), (1 / (z - 0) ^ (0 + 1)) • U z) =
      I * ∫ t in (0 : ℝ)..2 * π, U (circleMap 0 ρ t) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hne : circleMap 0 ρ t ≠ 0 := by simpa using circleMap_ne_center hρ.ne' (c := 0) (θ := t)
    simp only [deriv_circleMap, Nat.zero_add, pow_one, sub_zero, smul_eq_mul]
    field_simp [hne]
  rw [heq, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hU0, smul_zero] at hci
  exact mul_eq_zero.mp hci |>.resolve_left I_ne_zero

private lemma intervalIntegral_exp_neg_mul_I_eq {U : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hU : DiffContOnCl ℂ U (ball 0 ρ)) :
    ∫ t in (0 : ℝ)..2 * π, Complex.exp (-(t : ℂ) * I) * U (circleMap 0 ρ t) =
      2 * π * (ρ : ℂ) * deriv U 0 := by
  have hci := hU.circleIntegral_one_div_sub_center_pow_smul hρ 1
  have heq : (∮ z in C(0, ρ), (1 / (z - 0) ^ (1 + 1)) • U z) =
      I * ∫ t in (0 : ℝ)..2 * π, (circleMap 0 ρ t)⁻¹ * U (circleMap 0 ρ t) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hne : circleMap 0 ρ t ≠ 0 := by simpa using circleMap_ne_center hρ.ne' (c := 0) (θ := t)
    simp only [deriv_circleMap, Nat.reduceAdd, sub_zero, one_div, smul_eq_mul]
    field_simp [hne]
  rw [heq, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one, smul_eq_mul] at hci
  have hinv_int : (∫ t in (0 : ℝ)..2 * π, (circleMap 0 ρ t)⁻¹ * U (circleMap 0 ρ t)) =
      2 * π * deriv U 0 := by
    apply mul_left_cancel₀ I_ne_zero
    rw [hci]
    ring
  have hfun : (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * I) * U (circleMap 0 ρ t)) =
      fun t : ℝ ↦ (ρ : ℂ) * ((circleMap 0 ρ t)⁻¹ * U (circleMap 0 ρ t)) := by
    ext t
    have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
    have hcm : circleMap 0 ρ t = (ρ : ℂ) * Complex.exp ((t : ℂ) * I) := by simp [circleMap]
    rw [hcm, neg_mul, Complex.exp_neg]
    field_simp [hρc]
  rw [hfun, intervalIntegral.integral_const_mul, hinv_int]
  ring

private lemma intervalIntegral_exp_mul_I_eq_zero {U : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hU : DiffContOnCl ℂ U (ball 0 ρ)) :
    ∫ t in (0 : ℝ)..2 * π, Complex.exp ((t : ℂ) * I) * U (circleMap 0 ρ t) = 0 := by
  have hz := hU.intervalIntegral_circleMap_zpow_smul_eq_zero hρ.le (m := 1) one_pos
  have hfun : (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I) * U (circleMap 0 ρ t)) =
      fun t : ℝ ↦ (ρ : ℂ)⁻¹ * (circleMap 0 ρ t ^ (1 : ℤ) • U (circleMap 0 ρ t)) := by
    ext t
    have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
    simp only [circleMap, zero_add, zpow_one, smul_eq_mul]
    field_simp [hρc]
  rw [hfun, intervalIntegral.integral_const_mul, hz, mul_zero]

private lemma diffContOnCl_of_analyticOnNhd_unit {U : ℂ → ℂ} {ρ : ℝ}
    (hU : AnalyticOnNhd ℂ U (ball 0 1)) (hρ1 : ρ < 1) : DiffContOnCl ℂ U (ball 0 ρ) :=
  ⟨hU.differentiableOn.mono (ball_subset_ball hρ1.le),
    (hU.differentiableOn.mono (closedBall_subset_ball hρ1)).continuousOn.mono
      closure_ball_subset_closedBall⟩

private lemma tendsto_integral_circleMap_limit {F : ℂ → ℂ} (hFc : ContinuousOn F (closedBall 0 1))
    (hFb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖F z‖ ≤ 1) (k : ℤ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ t in (0 : ℝ)..2 * π,
          Complex.exp (((k : ℤ) : ℂ) * ((t : ℂ) * I)) *
            F (circleMap 0 (1 - (n + 2 : ℝ)⁻¹) t))
      atTop
      (𝓝 (∫ t in (0 : ℝ)..2 * π,
        Complex.exp (((k : ℤ) : ℂ) * ((t : ℂ) * I)) * F (circleMap 0 1 t))) := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  simp_rw [intervalIntegral.integral_of_le h2pi]
  let ρ : ℕ → ℝ := fun n ↦ 1 - (n + 2 : ℝ)⁻¹
  have hρ_mem : ∀ n : ℕ, 0 ≤ ρ n ∧ ρ n ≤ 1 := fun n ↦ by
    have hinv : (n + 2 : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
    have hinv_pos : 0 < (n + 2 : ℝ)⁻¹ := by positivity
    exact ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  have hρ_lim : Tendsto ρ atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ρ] using tendsto_const_nhds.sub h0
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · intro n
    have hcont : Continuous (fun t : ℝ ↦
        Complex.exp (((k : ℤ) : ℂ) * ((t : ℂ) * I)) * F (circleMap 0 (ρ n) t)) := by
      refine (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.mul continuous_const))).mul ?_
      exact hFc.comp_continuous (continuous_circleMap 0 (ρ n)) fun t ↦
        closedBall_subset_closedBall (hρ_mem n).2 (circleMap_mem_closedBall 0 (hρ_mem n).1 t)
    exact hcont.aestronglyMeasurable
  · exact (continuous_const : Continuous (fun _ : ℝ ↦ (1 : ℝ))).integrableOn_Ioc
  · intro n
    filter_upwards with t
    have hcm : circleMap 0 (ρ n) t ∈ closedBall (0 : ℂ) 1 :=
      closedBall_subset_closedBall (hρ_mem n).2 (circleMap_mem_closedBall 0 (hρ_mem n).1 t)
    have hexp_norm : ‖Complex.exp (((k : ℤ) : ℂ) * ((t : ℂ) * I))‖ = 1 := by
      rw [show ((k : ℤ) : ℂ) * ((t : ℂ) * I) = (((k : ℝ) * t : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, hexp_norm, one_mul]
    exact hFb _ hcm
  · filter_upwards with t
    have hcm_lim : Tendsto (fun n : ℕ ↦ circleMap 0 (ρ n) t) atTop (𝓝 (circleMap 0 1 t)) := by
      simp only [circleMap, zero_add]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hρ_lim).mul tendsto_const_nhds
    have hF_lim :
        Tendsto (fun n : ℕ ↦ F (circleMap 0 (ρ n) t)) atTop (𝓝 (F (circleMap 0 1 t))) := by
      have hcw := hFc (circleMap 0 1 t) (circleMap_mem_closedBall 0 zero_le_one t)
      exact hcw.tendsto.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcm_lim
        (Eventually.of_forall fun n ↦
          closedBall_subset_closedBall (hρ_mem n).2 (circleMap_mem_closedBall 0 (hρ_mem n).1 t))
    exact tendsto_const_nhds.mul hF_lim

private lemma norm_deriv_inv_mul_comp_le {u ψ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hu : AnalyticOnNhd ℂ u (ball 0 1)) (hψ_diff : DifferentiableOn ℂ ψ (ball 0 1))
    (hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) (hψ0 : ψ 0 = 0)
    (hψ_deriv0 : ‖deriv ψ 0‖ ≤ 1) :
    ‖deriv (fun z ↦ (R : ℂ)⁻¹ * u (ψ z)) 0‖ ≤ ‖deriv u 0‖ / R := by
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdu : HasDerivAt (fun z ↦ u (ψ z)) (deriv u (ψ 0) * deriv ψ 0) 0 :=
    (((hu (ψ 0) (hψ_maps h0_ball)).differentiableAt.hasDerivAt).scomp 0
      ((hψ_diff.differentiableAt (isOpen_ball.mem_nhds h0_ball)).hasDerivAt)).congr_deriv
        (by rw [smul_eq_mul, mul_comm])
  have hdU : deriv (fun z ↦ (R : ℂ)⁻¹ * u (ψ z)) 0 = (R : ℂ)⁻¹ * (deriv u 0 * deriv ψ 0) := by
    simpa [hψ0] using (hdu.const_mul (R : ℂ)⁻¹).deriv
  rw [hdU, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le]
  calc
    R⁻¹ * (‖deriv u 0‖ * ‖deriv ψ 0‖) ≤ R⁻¹ * (‖deriv u 0‖ * 1) := by gcongr
    _ = ‖deriv u 0‖ / R := by rw [mul_one, div_eq_inv_mul]

private lemma harmonic_mode_neg1_norm_le {F H G : ℂ → ℂ} {R b : ℝ} (hR : 0 < R)
    (hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1))
    (hF_norm : ∀ z ∈ closedBall (0 : ℂ) 1, ‖F z‖ ≤ 1)
    (hH_an : AnalyticOnNhd ℂ H (ball 0 1)) (hG_an : AnalyticOnNhd ℂ G (ball 0 1))
    (hF_decomp : ∀ z ∈ ball (0 : ℂ) 1, F z = H z + conj (G z))
    (hdH : ‖deriv H 0‖ ≤ b / R) (hb : 400 * b ≤ R) :
    ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (-(t : ℂ) * I) * F (circleMap 0 1 t)‖ ≤ π / 200 := by
  have hlim := tendsto_integral_circleMap_limit hF_cont hF_norm (-1)
  have hbd : ∀ n : ℕ,
      ‖∫ t in (0 : ℝ)..2 * π,
        Complex.exp ((((-1 : ℤ) : ℂ) * ((t : ℂ) * I))) *
          F (circleMap 0 (1 - (n + 2 : ℝ)⁻¹) t)‖ ≤ π / 200 := fun n ↦ by
    let ρ : ℝ := 1 - (n + 2 : ℝ)⁻¹
    have hρ_pos : 0 < ρ := by
      have : (n + 2 : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
      dsimp [ρ]; linarith
    have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith [show (0 : ℝ) < (n + 2 : ℝ)⁻¹ by positivity]
    have hH_cl := diffContOnCl_of_analyticOnNhd_unit hH_an hρ_lt
    have hG_cl := diffContOnCl_of_analyticOnNhd_unit hG_an hρ_lt
    have hsplit :
        (fun t : ℝ ↦ Complex.exp ((((-1 : ℤ) : ℂ) * ((t : ℂ) * I))) * F (circleMap 0 ρ t)) =
          fun t : ℝ ↦ Complex.exp (-(t : ℂ) * I) * H (circleMap 0 ρ t) +
            conj (Complex.exp ((t : ℂ) * I) * G (circleMap 0 ρ t)) := by
      ext t
      have hcm : circleMap 0 ρ t ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ_lt
      have hconj : Complex.exp (-(t : ℂ) * I) = conj (Complex.exp ((t : ℂ) * I)) := by
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul]
      rw [hF_decomp _ hcm, mul_add, map_mul (starRingEnd ℂ) (Complex.exp ((t : ℂ) * I)), ← hconj]
      simp [neg_mul]
    have hintH : IntervalIntegrable
        (fun t ↦ Complex.exp (-(t : ℂ) * I) * H (circleMap 0 ρ t)) volume 0 (2 * π) :=
      ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.neg).mul continuous_const)).mul
        (hH_cl.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun t ↦ by
          rw [closure_ball (0 : ℂ) hρ_pos.ne']; exact circleMap_mem_closedBall 0 hρ_pos.le t)
      ).intervalIntegrable 0 (2 * π)
    have hintG : IntervalIntegrable
        (fun t ↦ conj (Complex.exp ((t : ℂ) * I) * G (circleMap 0 ρ t))) volume 0 (2 * π) :=
      (Complex.conjCLE.continuous.comp (continuous_exp_mul_I.mul
        (hG_cl.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun t ↦ by
          rw [closure_ball (0 : ℂ) hρ_pos.ne']; exact circleMap_mem_closedBall 0 hρ_pos.le t))
      ).intervalIntegrable 0 (2 * π)
    rw [hsplit, intervalIntegral.integral_add hintH hintG, intervalIntegral.intervalIntegral_conj,
      intervalIntegral_exp_neg_mul_I_eq hρ_pos hH_cl,
      intervalIntegral_exp_mul_I_eq_zero hρ_pos hG_cl, map_zero, add_zero, norm_mul, norm_mul,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    have hρ_le1 : ρ ≤ 1 := hρ_lt.le
    calc 2 * π * ρ * ‖deriv H 0‖ ≤ 2 * π * 1 * (b / R) := by gcongr
      _ = 2 * π * (b / R) := by rw [mul_one]
      _ ≤ π / 200 := by
        have hdiv : b / R ≤ 1 / 400 :=
          (div_le_div_iff₀ hR (by norm_num : (0 : ℝ) < 400)).mpr (by linarith)
        nlinarith [Real.pi_pos]
  simpa [neg_mul] using le_of_tendsto hlim.norm (Eventually.of_forall hbd)

private lemma heinz_boundary_angle_of_integral_exp_zero {θ : ℝ → ℝ} (hcont : Continuous θ)
    (hmono : StrictMono θ) (hper : ∀ t, θ (t + 2 * π) = θ t + 2 * π)
    (hexp0 : ∫ t in (0 : ℝ)..2 * π, Complex.exp ((θ t : ℂ) * I) = 0)
    (hdiff_le : ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ t - t : ℝ) : ℂ) * I)‖ ≤ π / 200)
    (hadd_le : ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ t + t : ℝ) : ℂ) * I)‖ ≤ π / 200) :
    False := by
  have hint_θ := intervalIntegrable_exp_mul_I θ hcont 0 (2 * π)
  have hcos0 : ∫ t in (0 : ℝ)..2 * π, Real.cos (θ t) = 0 := by
    have hre := Complex.reCLM.intervalIntegral_comp_comm hint_θ
    rw [hexp0, map_zero] at hre
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans hre
    simp [Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re]
  have hsin0 : ∫ t in (0 : ℝ)..2 * π, Real.sin (θ t) = 0 := by
    have him := Complex.imCLM.intervalIntegral_comp_comm hint_θ
    rw [hexp0, map_zero] at him
    refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans him
    simp [Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im]
  exact heinz_boundary_angle_lower_bound hcont hmono hper hcos0 hsin0 hdiff_le hadd_le

/-- **Radó's covering theorem (unit disc):** an injective planar harmonic mapping on the open
unit disc `Metric.ball (0 : ℂ) 1` omits at least one complex value. -/
theorem nonempty_compl_image_ball_of_harmonicOnNhd_injOn {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hinj : Set.InjOn f (ball (0 : ℂ) 1)) :
    (f '' ball (0 : ℂ) 1)ᶜ.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
  obtain ⟨h₀, g, hh₀, hg, hg0, hfg⟩ := exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  let h : ℂ → ℂ := fun z ↦ h₀ z - h₀ 0
  have hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1) := hh₀.sub analyticOnNhd_const
  have hh0 : h 0 = 0 := sub_self _
  let f₁ : ℂ → ℂ := fun z ↦ h z + conj (g z)
  have hf₁_eq : ∀ z ∈ ball (0 : ℂ) 1, f₁ z = f z - f 0 := fun z hz ↦ by
    have h0 := hfg 0 (mem_ball_self one_pos)
    rw [hg0, map_zero, add_zero] at h0
    have hz_eq := hfg z hz
    simp only [f₁, h]
    rw [hz_eq, h0]
    ring
  have hf₁_cont : ContinuousOn f₁ (ball (0 : ℂ) 1) :=
    hh.continuousOn.add (Complex.conjCLE.continuous.comp_continuousOn hg.continuousOn)
  have hf₁_inj : Set.InjOn f₁ (ball (0 : ℂ) 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    rw [hf₁_eq z₁ hz₁, hf₁_eq z₂ hz₂] at heq
    exact hinj hz₁ hz₂ (sub_left_inj.mp heq)
  have hf₁_univ : f₁ '' ball (0 : ℂ) 1 = univ := by
    ext w
    simp only [mem_univ, iff_true]
    have hw : w + f 0 ∈ f '' ball (0 : ℂ) 1 := hne.symm ▸ mem_univ (w + f 0)
    obtain ⟨z, hz, hfz⟩ := hw
    exact ⟨z, hz, by rw [hf₁_eq z hz, hfz, add_sub_cancel_right]⟩
  let R : ℝ := max 1 (400 * (‖deriv h 0‖ + ‖deriv g 0‖) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hR_bound : 400 * (‖deriv h 0‖ + ‖deriv g 0‖) ≤ R := by
    have : 400 * (‖deriv h 0‖ + ‖deriv g 0‖) + 1 ≤ R := le_max_right _ _
    linarith
  have hball_sub : ball (0 : ℂ) R ⊆ f₁ '' ball (0 : ℂ) 1 := by
    rw [hf₁_univ]; exact subset_univ _
  obtain ⟨hΩ_sub, hΩ_open, hΩ_conn, _, hΩ_img⟩ :=
    exists_open_connected_preimage_ball_of_continuousOn_of_injOn (E := ℂ) isOpen_ball hf₁_cont
      hf₁_inj hR_pos hball_sub
  let Ω : Set ℂ := ball (0 : ℂ) 1 ∩ f₁ ⁻¹' ball (0 : ℂ) R
  change Ω ⊆ ball (0 : ℂ) 1 at hΩ_sub
  have hΩ_bound : Bornology.IsBounded Ω := isBounded_ball.subset hΩ_sub
  have h0_mem_Ω : (0 : ℂ) ∈ Ω := by
    refine ⟨mem_ball_self one_pos, ?_⟩
    have hf₁0 : f₁ 0 = 0 := by simp [f₁, hh0, hg0]
    simpa [hf₁0] using (mem_ball_self hR_pos : (0 : ℂ) ∈ ball (0 : ℂ) R)
  have hOE := isOpen_ball.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
    hf₁_cont hf₁_inj rfl
  let e_dom : ball (0 : ℂ) 1 ≃ₜ range ((ball (0 : ℂ) 1).domRestrict f₁) :=
    hOE.isEmbedding.toHomeomorph
  have hrange_eq : range ((ball (0 : ℂ) 1).domRestrict f₁) = univ := by
    rw [Set.range_domRestrict, hf₁_univ]
  let e_univ : ball (0 : ℂ) 1 ≃ₜ ℂ :=
    e_dom.trans ((Homeomorph.setCongr hrange_eq).trans (Homeomorph.Set.univ ℂ))
  have he_univ_apply : ∀ z : ball (0 : ℂ) 1, e_univ z = f₁ z := fun _ ↦ rfl
  let K : Set ℂ := ((↑) : ball (0 : ℂ) 1 → ℂ) '' (e_univ.symm '' closedBall (0 : ℂ) R)
  have hK_compact : IsCompact K := by
    simpa [K, Set.image_image] using
      (isCompact_closedBall (0 : ℂ) R).image (continuous_subtypeVal.comp e_univ.symm.continuous)
  have hΩ_eq : Ω = ((↑) : ball (0 : ℂ) 1 → ℂ) '' (e_univ.symm '' ball (0 : ℂ) R) := by
    ext z
    constructor
    · rintro ⟨hz1, hzR⟩
      refine ⟨⟨z, hz1⟩, ⟨f₁ z, hzR, ?_⟩, rfl⟩
      rw [← he_univ_apply ⟨z, hz1⟩, e_univ.symm_apply_apply]
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      have hfu : f₁ (e_univ.symm w : ℂ) = w := by
        rw [← he_univ_apply (e_univ.symm w), e_univ.apply_symm_apply]
      exact ⟨(e_univ.symm w).property, by simpa [hfu] using hw⟩
  have hcl_Ω : closure Ω = K := by
    refine subset_antisymm (closure_minimal (fun z hz ↦ ?_) hK_compact.isClosed) ?_
    · rw [hΩ_eq] at hz
      obtain ⟨u, ⟨w, hw, rfl⟩, rfl⟩ := hz
      exact ⟨e_univ.symm w, ⟨w, ball_subset_closedBall hw, rfl⟩, rfl⟩
    · have hcont_g : Continuous (fun w : ℂ ↦ (e_univ.symm w : ℂ)) :=
        continuous_subtypeVal.comp e_univ.symm.continuous
      have hcl_b : closure (ball (0 : ℂ) R) = closedBall (0 : ℂ) R :=
        closure_ball 0 hR_pos.ne'
      have hinc : (fun w : ℂ ↦ (e_univ.symm w : ℂ)) '' closure (ball (0 : ℂ) R) ⊆
          closure ((fun w : ℂ ↦ (e_univ.symm w : ℂ)) '' ball (0 : ℂ) R) :=
        hcont_g.continuousOn.image_closure
      rw [hcl_b] at hinc
      simpa [K, hΩ_eq, Set.image_image] using hinc
  have hcl_sub : closure Ω ⊆ ball (0 : ℂ) 1 := by
    rw [hcl_Ω]
    rintro _ ⟨u, _, rfl⟩
    exact u.property
  have hfr_eq : frontier Ω =
      ((↑) : ball (0 : ℂ) 1 → ℂ) '' (e_univ.symm '' sphere (0 : ℂ) R) := by
    rw [frontier, hΩ_open.interior_eq, hcl_Ω]
    ext z
    constructor
    · rintro ⟨⟨u, ⟨w, hw, rfl⟩, rfl⟩, hzΩ⟩
      have hw_sp : w ∈ sphere (0 : ℂ) R := by
        refine mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp hw) ?_)
        refine not_lt.mp fun hlt ↦ hzΩ ⟨(e_univ.symm w).property, ?_⟩
        have hfu : f₁ (e_univ.symm w : ℂ) = w := by
          rw [← he_univ_apply (e_univ.symm w), e_univ.apply_symm_apply]
        simpa [hfu] using hlt
      exact ⟨e_univ.symm w, ⟨w, hw_sp, rfl⟩, rfl⟩
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨⟨e_univ.symm w, ⟨w, sphere_subset_closedBall hw, rfl⟩, rfl⟩, fun hzΩ ↦ ?_⟩
      change (e_univ.symm w : ℂ) ∈ Ω at hzΩ
      rw [hΩ_eq] at hzΩ
      obtain ⟨u', ⟨w', hw', hu'⟩, hval⟩ := hzΩ
      have heq_u : u' = e_univ.symm w := Subtype.ext hval
      have hww' : w' = w := e_univ.symm.injective (hu'.trans heq_u)
      rw [hww'] at hw'
      exact (ne_of_lt (mem_ball_zero_iff.mp hw')) (mem_sphere_zero_iff_norm.mp hw)
  have hfr_img : f₁ '' frontier Ω = sphere (0 : ℂ) R := by
    rw [hfr_eq]
    ext w
    constructor
    · rintro ⟨_, ⟨u, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      have hfu : f₁ (e_univ.symm v : ℂ) = v := by
        rw [← he_univ_apply (e_univ.symm v), e_univ.apply_symm_apply]
      simpa [hfu] using hv
    · intro hw
      refine ⟨(e_univ.symm w : ℂ), ⟨e_univ.symm w, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
      rw [← he_univ_apply (e_univ.symm w), e_univ.apply_symm_apply]
  have hΩ_jordan : TauCeti.IsJordanCurve (frontier Ω) := by
    have hfr_compact : IsCompact (frontier Ω) :=
      isCompact_of_isClosed_isBounded isClosed_frontier
        (hΩ_bound.closure.subset frontier_subset_closure)
    exact TauCeti.IsJordanCurve.of_image hfr_compact
      (hf₁_cont.mono (frontier_subset_closure.trans hcl_sub))
      (hf₁_inj.mono (frontier_subset_closure.trans hcl_sub))
      (hfr_img ▸ TauCeti.isJordanCurve_sphere 0 hR_pos)
  obtain ⟨ψ, hψ_cont, hψ_diff, hψ_bij, hψ0, e_cl, he_cl⟩ :=
    TauCeti.exists_homeomorph_closedBall_closure_of_isJordanCurve_frontier_of_mem hΩ_open hΩ_conn
      hΩ_bound hΩ_jordan h0_mem_Ω
  have hψ_maps_ball : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    hψ_bij.mapsTo.mono_right hΩ_sub
  have hψ_deriv0 : ‖deriv ψ 0‖ ≤ 1 := by
    refine Complex.norm_deriv_le_one_of_mapsTo_ball hψ_diff (fun z hz ↦ ?_) one_pos
    rw [hψ0]
    exact ball_subset_closedBall (hψ_maps_ball hz)
  let F : ℂ → ℂ := fun z ↦ (R : ℂ)⁻¹ * f₁ (ψ z)
  let H : ℂ → ℂ := fun z ↦ (R : ℂ)⁻¹ * h (ψ z)
  let G : ℂ → ℂ := fun z ↦ (R : ℂ)⁻¹ * g (ψ z)
  have hH_an : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (hh.comp (hψ_diff.analyticOnNhd isOpen_ball) hψ_maps_ball)
  have hG_an : AnalyticOnNhd ℂ G (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (hg.comp (hψ_diff.analyticOnNhd isOpen_ball) hψ_maps_ball)
  have hH0 : H 0 = 0 := by simp [H, hψ0, hh0]
  have hG0 : G 0 = 0 := by simp [G, hψ0, hg0]
  have hF_decomp : ∀ z ∈ ball (0 : ℂ) 1, F z = H z + conj (G z) := fun z _ ↦ by
    simp only [F, H, G, f₁, map_mul, map_inv₀, Complex.conj_ofReal, mul_add]
  have hF_cont : ContinuousOn F (closedBall (0 : ℂ) 1) := by
    have hψ_mem : MapsTo ψ (closedBall (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦
      hcl_sub (by rw [← he_cl ⟨z, hz⟩]; exact (e_cl ⟨z, hz⟩).property)
    exact continuousOn_const.mul (hf₁_cont.comp hψ_cont hψ_mem)
  have hF_norm_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖F z‖ ≤ 1 := by
    intro z hz
    have hψ_cl : ψ z ∈ closure Ω := by rw [← he_cl ⟨z, hz⟩]; exact (e_cl ⟨z, hz⟩).property
    have hf₁_cl : f₁ (ψ z) ∈ closedBall (0 : ℂ) R := by
      rw [hcl_Ω] at hψ_cl
      obtain ⟨u, ⟨w, hw, rfl⟩, hval⟩ := hψ_cl
      have hfu : f₁ (e_univ.symm w : ℂ) = w := by
        rw [← he_univ_apply (e_univ.symm w), e_univ.apply_symm_apply]
      rwa [← hval, hfu]
    rw [mem_closedBall_zero_iff] at hf₁_cl
    rw [show F z = (R : ℂ)⁻¹ * f₁ (ψ z) by rfl, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le, ← div_eq_inv_mul, div_le_one hR_pos]
    exact hf₁_cl
  have hderivH_le : ‖deriv H 0‖ ≤ ‖deriv h 0‖ / R :=
    norm_deriv_inv_mul_comp_le hR_pos hh hψ_diff hψ_maps_ball hψ0 hψ_deriv0
  have hderivG_le : ‖deriv G 0‖ ≤ ‖deriv g 0‖ / R :=
    norm_deriv_inv_mul_comp_le hR_pos hg hψ_diff hψ_maps_ball hψ0 hψ_deriv0
  let e_f_to : closure Ω → closedBall (0 : ℂ) R := fun x ↦
    ⟨f₁ x, by
      have hx : (x : ℂ) ∈ K := hcl_Ω ▸ x.property
      obtain ⟨u, ⟨w, hw, rfl⟩, hval⟩ := hx
      have hfu : f₁ (e_univ.symm w : ℂ) = w := by
        rw [← he_univ_apply (e_univ.symm w), e_univ.apply_symm_apply]
      rwa [← hval, hfu]⟩
  let e_f_inv : closedBall (0 : ℂ) R → closure Ω := fun y ↦
    ⟨(e_univ.symm y : ℂ), by
      rw [hcl_Ω]
      exact ⟨e_univ.symm y, ⟨y, y.property, rfl⟩, rfl⟩⟩
  let e_f : closure Ω ≃ₜ closedBall (0 : ℂ) R :=
    { toFun := e_f_to
      invFun := e_f_inv
      left_inv := fun x ↦ Subtype.ext (by
        have hx := hcl_sub x.property
        have heq : (e_univ ⟨x.val, hx⟩ : ℂ) = f₁ x.val := rfl
        have hsymm := congrArg (fun u : ball (0 : ℂ) 1 ↦ (u : ℂ))
          (e_univ.symm_apply_apply ⟨x.val, hx⟩)
        simpa [e_f_to, e_f_inv, heq] using hsymm)
      right_inv := fun y ↦ Subtype.ext (by
        dsimp only [e_f_to, e_f_inv]
        rw [← he_univ_apply (e_univ.symm y.val), e_univ.apply_symm_apply])
      continuous_toFun := by
        dsimp only [e_f_to]
        refine Continuous.subtype_mk ?_ (fun x ↦ (e_f_to x).property)
        exact hf₁_cont.comp_continuous
          (continuous_subtypeVal (X := ℂ) (p := (· ∈ closure Ω))) fun x ↦ hcl_sub x.property
      continuous_invFun := by
        dsimp only [e_f_inv]
        refine Continuous.subtype_mk ?_ (fun y ↦ (e_f_inv y).property)
        exact (continuous_subtypeVal (X := ℂ) (p := (· ∈ ball (0 : ℂ) 1))).comp
          (e_univ.symm.continuous.comp
            (continuous_subtypeVal (X := ℂ) (p := (· ∈ closedBall (0 : ℂ) R)))) }
  let Φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) R := e_cl.trans e_f
  have hΦ_apply : ∀ z : closedBall (0 : ℂ) 1, (Φ z : ℂ) = f₁ (ψ z) := fun z ↦ by
    dsimp only [Φ, e_f, e_f_to, Homeomorph.trans_apply]
    exact congrArg f₁ (he_cl z)
  have hΦ_sphere : ∀ z : closedBall (0 : ℂ) 1,
      ‖(Φ z : ℂ)‖ = R ↔ ‖(z : ℂ)‖ = 1 := fun z ↦ by
    have hlt : ‖(Φ z : ℂ)‖ < R ↔ ‖(z : ℂ)‖ < 1 := by
      constructor
      · intro hlt
        have hfz : f₁ (ψ z) ∈ ball (0 : ℂ) R := by rwa [← hΦ_apply z, mem_ball_zero_iff]
        rw [← hΩ_img] at hfz
        obtain ⟨w, hwΩ, hfw⟩ := hfz
        have hψ_ball : ψ z ∈ ball (0 : ℂ) 1 := by
          rw [← he_cl z]; exact hcl_sub (e_cl z).property
        have hψ_eq_w : ψ z = w := hf₁_inj hψ_ball (hΩ_sub hwΩ) hfw.symm
        obtain ⟨z', hz', hz'eq⟩ := hψ_bij.surjOn (hψ_eq_w ▸ hwΩ)
        have hecl_eq : e_cl z = e_cl ⟨z', ball_subset_closedBall hz'⟩ :=
          Subtype.ext (by rw [he_cl, he_cl]; exact hz'eq.symm)
        have hz_eq : z = ⟨z', ball_subset_closedBall hz'⟩ := e_cl.injective hecl_eq
        simpa [hz_eq, mem_ball_zero_iff] using hz'
      · intro hlt
        have hψΩ : ψ z ∈ Ω := hψ_bij.mapsTo (mem_ball_zero_iff.mpr hlt)
        simpa [hΦ_apply z, mem_ball_zero_iff] using hψΩ.2
    have hleΦ : ‖(Φ z : ℂ)‖ ≤ R := mem_closedBall_zero_iff.mp (Φ z).property
    have hlez : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    exact ⟨fun heq ↦ le_antisymm hlez (not_lt.mp fun h ↦ by linarith [hlt.mpr h]),
      fun heq ↦ le_antisymm hleΦ (not_lt.mp fun h ↦ by linarith [hlt.mp h])⟩
  let toBall1 : Circle → closedBall (0 : ℂ) 1 := fun u ↦
    ⟨(u : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe u).le⟩
  let toBallR : Circle → closedBall (0 : ℂ) R := fun v ↦
    ⟨(R : ℂ) * (v : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        Circle.norm_coe v, mul_one]⟩
  have htoBall1_cont : Continuous toBall1 := by
    refine Continuous.subtype_mk ?_ (fun u ↦ (toBall1 u).property)
    exact continuous_subtypeVal
  have htoBallR_cont : Continuous toBallR := by
    refine Continuous.subtype_mk ?_ (fun v ↦ (toBallR v).property)
    exact continuous_const.mul continuous_subtypeVal
  let φ_to : Circle → Circle := fun u ↦
    ⟨(R : ℂ)⁻¹ * (Φ (toBall1 u) : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        (hΦ_sphere (toBall1 u)).mpr (Circle.norm_coe u), inv_mul_cancel₀ hR_pos.ne'])⟩
  let φ_inv : Circle → Circle := fun v ↦
    ⟨(Φ.symm (toBallR v) : ℂ), mem_sphere_zero_iff_norm.mpr (by
      refine (hΦ_sphere (Φ.symm (toBallR v))).mp ?_
      rw [Φ.apply_symm_apply]
      simp [toBallR, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, Circle.norm_coe v])⟩
  let φ_circle : Circle ≃ₜ Circle :=
    { toFun := φ_to
      invFun := φ_inv
      left_inv := fun u ↦ Circle.ext (by
        have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR_pos.ne'
        have hw : toBallR (φ_to u) = Φ (toBall1 u) := by
          apply Subtype.ext; dsimp [toBallR, φ_to]; simp [hR_ne]
        change (Φ.symm (toBallR (φ_to u)) : ℂ) = (u : ℂ)
        rw [hw, Φ.symm_apply_apply])
      right_inv := fun v ↦ Circle.ext (by
        have hR_ne : (R : ℂ) ≠ 0 := ofReal_ne_zero.mpr hR_pos.ne'
        have hz : toBall1 (φ_inv v) = Φ.symm (toBallR v) := Subtype.ext rfl
        change (R : ℂ)⁻¹ * (Φ (toBall1 (φ_inv v)) : ℂ) = (v : ℂ)
        rw [hz, Φ.apply_symm_apply]; dsimp [toBallR]; simp [hR_ne])
      continuous_toFun := by
        dsimp only [φ_to]
        refine Continuous.subtype_mk ?_ (fun u ↦ (φ_to u).property)
        exact continuous_const.mul
          (continuous_subtypeVal.comp (Φ.continuous.comp htoBall1_cont))
      continuous_invFun := by
        dsimp only [φ_inv]
        refine Continuous.subtype_mk ?_ (fun v ↦ (φ_inv v).property)
        exact (continuous_subtypeVal (X := ℂ) (p := (· ∈ closedBall (0 : ℂ) 1))).comp
          (Φ.symm.continuous.comp htoBallR_cont) }
  let φ_add : AddCircle (2 * π) ≃ₜ AddCircle (2 * π) :=
    AddCircle.homeomorphCircle'.trans (φ_circle.trans AddCircle.homeomorphCircle'.symm)
  obtain ⟨θ₀, hθ₀_cont, hθ₀_lift⟩ := AddCircle.exists_continuous_lift (φ := φ_add) φ_add.continuous
  have hexp_θ₀ : ∀ t : ℝ, Complex.exp ((θ₀ t : ℂ) * I) = F (circleMap 0 1 t) := fun t ↦ by
    have hcoe : (Circle.exp (θ₀ t) : ℂ) = Complex.exp ((θ₀ t : ℂ) * I) := rfl
    rw [← hcoe, ← AddCircle.homeomorphCircle'_apply_mk (θ₀ t), ← hθ₀_lift t]
    simp only [φ_add, Homeomorph.trans_apply, AddCircle.homeomorphCircle'.apply_symm_apply,
      AddCircle.homeomorphCircle'_apply_mk]
    have hφ_coe : (φ_circle (Circle.exp t) : ℂ) =
        (R : ℂ)⁻¹ * (Φ ⟨(Circle.exp t : ℂ),
          mem_closedBall_zero_iff.mpr (Circle.norm_coe (Circle.exp t)).le⟩ : ℂ) := rfl
    rw [hφ_coe, hΦ_apply]
    have hcm : (Circle.exp t : ℂ) = circleMap 0 1 t := by simp [circleMap, Circle.coe_exp]
    simp [F, hcm]
  have hF_mode0 : ∫ t in (0 : ℝ)..2 * π, F (circleMap 0 1 t) = 0 := by
    have hzero : ∀ n : ℕ,
        ∫ t in (0 : ℝ)..2 * π,
          Complex.exp (((0 : ℤ) : ℂ) * ((t : ℂ) * I)) *
            F (circleMap 0 (1 - (n + 2 : ℝ)⁻¹) t) = 0 := fun n ↦ by
      let ρ : ℝ := 1 - (n + 2 : ℝ)⁻¹
      have hρ_pos : 0 < ρ := by
        have : (n + 2 : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
        dsimp [ρ]; linarith
      have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith [show (0 : ℝ) < (n + 2 : ℝ)⁻¹ by positivity]
      have hH_cl := diffContOnCl_of_analyticOnNhd_unit hH_an hρ_lt
      have hG_cl := diffContOnCl_of_analyticOnNhd_unit hG_an hρ_lt
      have hsplit :
          (fun t : ℝ ↦ Complex.exp (((0 : ℤ) : ℂ) * ((t : ℂ) * I)) * F (circleMap 0 ρ t)) =
            fun t : ℝ ↦ H (circleMap 0 ρ t) + conj (G (circleMap 0 ρ t)) := by
        ext t
        have hcm : circleMap 0 ρ t ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ_pos]; exact hρ_lt
        simp [hF_decomp _ hcm]
      have hintH : IntervalIntegrable (fun t ↦ H (circleMap 0 ρ t)) volume 0 (2 * π) :=
        (hH_cl.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun t ↦ by
          rw [closure_ball (0 : ℂ) hρ_pos.ne']; exact circleMap_mem_closedBall 0 hρ_pos.le t
        ).intervalIntegrable 0 (2 * π)
      have hintG : IntervalIntegrable (fun t ↦ conj (G (circleMap 0 ρ t))) volume 0 (2 * π) :=
        (Complex.conjCLE.continuous.comp
          (hG_cl.continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun t ↦ by
            rw [closure_ball (0 : ℂ) hρ_pos.ne']; exact circleMap_mem_closedBall 0 hρ_pos.le t)
        ).intervalIntegrable 0 (2 * π)
      rw [hsplit, intervalIntegral.integral_add hintH hintG,
        intervalIntegral.intervalIntegral_conj,
        circleIntegral_zero_eq_zero_of_zero hρ_pos hH_cl hH0,
        circleIntegral_zero_eq_zero_of_zero hρ_pos hG_cl hG0, map_zero, add_zero]
    have hlim := tendsto_integral_circleMap_limit hF_cont hF_norm_le 0
    simp_rw [hzero] at hlim
    simpa using tendsto_nhds_unique hlim tendsto_const_nhds
  have hF_mode_neg1 :
      ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (-(t : ℂ) * I) * F (circleMap 0 1 t)‖ ≤ π / 200 := by
    have h1 : 400 * ‖deriv h 0‖ ≤ R :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
        (by norm_num)).trans hR_bound
    exact harmonic_mode_neg1_norm_le hR_pos hF_cont hF_norm_le hH_an hG_an hF_decomp
      hderivH_le h1
  have hF_mode_pos1 :
      ‖∫ t in (0 : ℝ)..2 * π, Complex.exp ((t : ℂ) * I) * F (circleMap 0 1 t)‖ ≤ π / 200 := by
    let Fbar : ℂ → ℂ := fun z ↦ conj (F z)
    have hFbar_cont : ContinuousOn Fbar (closedBall (0 : ℂ) 1) :=
      Complex.conjCLE.continuous.comp_continuousOn hF_cont
    have hFbar_norm : ∀ z ∈ closedBall (0 : ℂ) 1, ‖Fbar z‖ ≤ 1 := fun z hz ↦ by
      simpa [Fbar] using hF_norm_le z hz
    have hFbar_decomp : ∀ z ∈ ball (0 : ℂ) 1, Fbar z = G z + conj (H z) := fun z hz ↦ by
      simp [Fbar, hF_decomp z hz, add_comm]
    have h1 : 400 * ‖deriv g 0‖ ≤ R :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
        (by norm_num)).trans hR_bound
    have hneg := harmonic_mode_neg1_norm_le hR_pos hFbar_cont hFbar_norm hG_an hH_an hFbar_decomp
      hderivG_le h1
    have hfun :
        (fun t : ℝ ↦ Complex.exp (-(t : ℂ) * I) * Fbar (circleMap 0 1 t)) =
          fun t : ℝ ↦ conj (Complex.exp ((t : ℂ) * I) * F (circleMap 0 1 t)) := by
      ext t
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      simp [Fbar, mul_neg, neg_mul]
    rw [hfun, intervalIntegral.intervalIntegral_conj, Complex.norm_conj] at hneg
    exact hneg
  rcases AddCircle.strictMono_or_strictAnti_of_lift hθ₀_cont hθ₀_lift with
      ⟨hθ₀_mono, hθ₀_per⟩ | ⟨hθ₀_anti, hθ₀_per⟩
  · have hexp0 : ∫ t in (0 : ℝ)..2 * π, Complex.exp ((θ₀ t : ℂ) * I) = 0 := by
      simpa [hexp_θ₀] using hF_mode0
    have hdiff_le :
        ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ₀ t - t : ℝ) : ℂ) * I)‖ ≤ π / 200 := by
      have hfun : (fun t : ℝ ↦ Complex.exp (((θ₀ t - t : ℝ) : ℂ) * I)) =
          fun t : ℝ ↦ Complex.exp (-(t : ℂ) * I) * F (circleMap 0 1 t) := by
        ext t; rw [← hexp_θ₀ t, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfun]; exact hF_mode_neg1
    have hadd_le :
        ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ₀ t + t : ℝ) : ℂ) * I)‖ ≤ π / 200 := by
      have hfun : (fun t : ℝ ↦ Complex.exp (((θ₀ t + t : ℝ) : ℂ) * I)) =
          fun t : ℝ ↦ Complex.exp ((t : ℂ) * I) * F (circleMap 0 1 t) := by
        ext t; rw [← hexp_θ₀ t, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfun]; exact hF_mode_pos1
    exact heinz_boundary_angle_of_integral_exp_zero hθ₀_cont hθ₀_mono hθ₀_per hexp0 hdiff_le
      hadd_le
  · let θ : ℝ → ℝ := fun t ↦ -θ₀ t
    have hexp_θ : ∀ t : ℝ, Complex.exp ((θ t : ℂ) * I) = conj (F (circleMap 0 1 t)) := fun t ↦ by
      rw [← hexp_θ₀ t, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; dsimp [θ]; push_cast; ring
    have hexp0 : ∫ t in (0 : ℝ)..2 * π, Complex.exp ((θ t : ℂ) * I) = 0 := by
      have hfun : (fun t : ℝ ↦ Complex.exp ((θ t : ℂ) * I)) =
          fun t : ℝ ↦ conj (F (circleMap 0 1 t)) := funext hexp_θ
      rw [hfun, intervalIntegral.intervalIntegral_conj, hF_mode0, map_zero]
    have hdiff_le :
        ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ t - t : ℝ) : ℂ) * I)‖ ≤ π / 200 := by
      have hfun : (fun t : ℝ ↦ Complex.exp (((θ t - t : ℝ) : ℂ) * I)) =
          fun t : ℝ ↦ conj (Complex.exp ((t : ℂ) * I) * F (circleMap 0 1 t)) := by
        ext t
        rw [map_mul, ← hexp_θ t, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hfun, intervalIntegral.intervalIntegral_conj, Complex.norm_conj]; exact hF_mode_pos1
    have hadd_le :
        ‖∫ t in (0 : ℝ)..2 * π, Complex.exp (((θ t + t : ℝ) : ℂ) * I)‖ ≤ π / 200 := by
      have hfun : (fun t : ℝ ↦ Complex.exp (((θ t + t : ℝ) : ℂ) * I)) =
          fun t : ℝ ↦ conj (Complex.exp (-(t : ℂ) * I) * F (circleMap 0 1 t)) := by
        ext t
        rw [map_mul, ← hexp_θ t, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
          Complex.conj_I, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hfun, intervalIntegral.intervalIntegral_conj, Complex.norm_conj]; exact hF_mode_neg1
    exact heinz_boundary_angle_of_integral_exp_zero hθ₀_cont.neg hθ₀_anti.neg
      (fun t ↦ by dsimp [θ]; rw [hθ₀_per]; ring) hexp0 hdiff_le hadd_le

/-- **Radó's covering theorem (unit disc, non-surjectivity):** an injective planar harmonic
mapping on `Metric.ball (0 : ℂ) 1` does not cover `ℂ`. -/
theorem ne_univ_image_ball_of_harmonicOnNhd_injOn {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hinj : Set.InjOn f (ball (0 : ℂ) 1)) :
    f '' ball (0 : ℂ) 1 ≠ Set.univ := fun heq ↦ by
  have hne := nonempty_compl_image_ball_of_harmonicOnNhd_injOn hf hinj
  rw [heq, Set.compl_univ] at hne
  exact Set.not_nonempty_empty hne

/-- **Radó's covering theorem (arbitrary open disc):** an injective planar harmonic mapping on any
open disc `Metric.ball c r` with `0 < r` omits at least one complex value. -/
theorem nonempty_compl_image_ball_of_harmonicOnNhd_injOn_of_pos {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : HarmonicOnNhd f (ball c r)) (hinj : Set.InjOn f (ball c r)) :
    (f '' ball c r)ᶜ.Nonempty := by
  let g : ℂ → ℂ := fun z ↦ f (c + r • z)
  have hpre : (fun z : ℂ ↦ c + r • z) ⁻¹' ball c r = ball (0 : ℂ) 1 := by
    ext z
    rw [mem_preimage, mem_ball, mem_ball_zero_iff, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hr.le, mul_lt_iff_lt_one_right hr]
  have hg_harm : HarmonicOnNhd g (ball (0 : ℂ) 1) := by
    rw [← hpre]
    exact (TauCeti.harmonicOnNhd_comp_const_add_smul_iff c hr.ne').mpr hf
  have hg_inj : Set.InjOn g (ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hmem₁ : c + r • z₁ ∈ ball c r := by rwa [← hpre] at hz₁
    have hmem₂ : c + r • z₂ ∈ ball c r := by rwa [← hpre] at hz₂
    have heq' := hinj hmem₁ hmem₂ heq
    exact smul_right_injective ℂ hr.ne' (add_left_cancel heq')
  obtain ⟨w, hw⟩ := nonempty_compl_image_ball_of_harmonicOnNhd_injOn hg_harm hg_inj
  refine ⟨w, fun ⟨z, hz, hfz⟩ ↦ hw ⟨r⁻¹ • (z - c), ?_, ?_⟩⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      ← div_eq_inv_mul, div_lt_one hr]
    simpa [dist_eq_norm] using hz
  · dsimp [g]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul,
      add_sub_cancel]
    exact hfz

/-- **Radó's covering theorem (arbitrary open disc, non-surjectivity):** an injective planar
harmonic mapping on `Metric.ball c r` (`0 < r`) does not cover `ℂ`. -/
theorem ne_univ_image_ball_of_harmonicOnNhd_injOn_of_pos {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : HarmonicOnNhd f (ball c r)) (hinj : Set.InjOn f (ball c r)) :
    f '' ball c r ≠ Set.univ := fun heq ↦ by
  have hne := nonempty_compl_image_ball_of_harmonicOnNhd_injOn_of_pos hr hf hinj
  rw [heq, Set.compl_univ] at hne
  exact Set.not_nonempty_empty hne

/-- **Non-existence of surjective univalent harmonic mappings on open discs:** no map
`f : ℂ → ℂ` on `Metric.ball c r` (`0 < r`) is simultaneously harmonic, injective, and surjective
onto `ℂ`. -/
theorem not_harmonicOnNhd_injOn_univ {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r) :
    ¬ (HarmonicOnNhd f (ball c r) ∧ Set.InjOn f (ball c r) ∧ f '' ball c r = Set.univ) :=
  fun ⟨hf, hinj, heq⟩ ↦ ne_univ_image_ball_of_harmonicOnNhd_injOn_of_pos hr hf hinj heq

end RadoCovering

end Complex
