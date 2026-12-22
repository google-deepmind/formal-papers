/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Täcklind Growth Classes and Whole-Space Heat-Equation Uniqueness

This module formalizes Täcklind's sharp integral criterion for uniqueness of the Cauchy problem for
the scaled heat equation $\partial_t u = \kappa \Delta u$ ($\kappa > 0$) on
$[0, T] \times \mathbb{R}^n$ (Täcklind, *Sur les classes quasianalytiques des solutions des
équations aux dérivées partielles du type parabolique*, Nova Acta Regiae Soc. Sci. Upsaliensis (4)
10 (1936), no. 3, 1–57).

Given a nonnegative monotone function $h \colon [0, \infty) \to [0, \infty)$, the Täcklind integral
condition $\int_1^\infty \frac{dr}{\max(h(r), 1)} = \infty$ characterizes the threshold for
spatial growth $|u(t, x)| \le B \exp(\|x\| h(\|x\|))$ ensuring Cauchy uniqueness. The proof uses an
elementary multi-step maximum-principle iteration on shrinking cubes $K_{r_k}$ via hyperbolic-cosine
barriers $\exp(d \lambda^2 t) \prod_{i=1}^d \cosh(\lambda x_i)$ and the parabolic boundary maximum
principle `TauCeti.le_of_deriv_sub_laplacian_le_of_le_parabolicBoundary`.

## Main declarations

* `ParabolicPDE.IsTacklindFunction`, `ParabolicPDE.isTacklindFunction_def`,
  `ParabolicPDE.isTacklindFunction_iff`: Täcklind admissible growth functions and basic criteria
  (`isTacklindFunction_of_tendsto_integral`, `isTacklindFunction_of_le`, `isTacklindFunction_const`,
  `isTacklindFunction_linear`, `isTacklindFunction_log_add`,
  `ParabolicPDE.IsTacklindFunction.div_sum_tendsto_atTop`).
* `ParabolicPDE.HasTacklindGrowthOn`, `ParabolicPDE.hasTacklindGrowthOn_def`,
  `ParabolicPDE.hasTacklindGrowthOn_iff`: Täcklind growth class on `[0, T] × EuclideanSpace ℝ ι`,
  linearity closure (`.add`, `.sub`, `.neg`, `.const_mul`), and embedding
  `ParabolicPDE.HasTychonoffGrowthOn.hasTacklindGrowthOn` of Tychonoff quadratic-exponential growth.
* `ParabolicPDE.eq_zero_of_hasTacklindGrowthOn`, `ParabolicPDE.eq_of_hasTacklindGrowthOn`:
  Täcklind uniqueness theorems for $\partial_t u = \kappa \Delta u$ ($\kappa > 0$) on
  `[0, T] × EuclideanSpace ℝ ι`.
* `ParabolicPDE.HasTacklindGrowthOnReal`, `ParabolicPDE.eq_zero_of_hasTacklindGrowthOnReal`,
  `ParabolicPDE.eq_of_hasTacklindGrowthOnReal`: one-dimensional specializations on `[0, T] × ℝ`.

## References

* Ekaterina A. Ladykova, Olga S. Rozanova, *On non-uniqueness in the option valuation problem*,
  arXiv:2501.18721 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ParabolicPDE

open Filter InnerProductSpace Laplacian Set
open scoped Topology ContDiff

/-! ### Täcklind growth functions -/

section TacklindFunction

/-- A function `h : ℝ → ℝ` is a *Täcklind function* if it is nonnegative and nondecreasing on
`[0, ∞)` and satisfies `∫_{1}^{R} (max (h r) 1)⁻¹ dr → +∞` as `R → +∞`. -/
def IsTacklindFunction (h : ℝ → ℝ) : Prop :=
  (∀ r, 0 ≤ r → 0 ≤ h r) ∧ MonotoneOn h (Ici 0) ∧
    Tendsto (fun R ↦ ∫ r in (1 : ℝ)..R, (max (h r) 1)⁻¹) atTop atTop

/-- Definitional unfolding of `IsTacklindFunction`. -/
theorem isTacklindFunction_def (h : ℝ → ℝ) :
    IsTacklindFunction h =
      ((∀ r, 0 ≤ r → 0 ≤ h r) ∧ MonotoneOn h (Ici 0) ∧
        Tendsto (fun R ↦ ∫ r in (1 : ℝ)..R, (max (h r) 1)⁻¹) atTop atTop) := by
  rw [IsTacklindFunction]

/-- Definitional characterization of `IsTacklindFunction`. -/
@[simp, grind =]
theorem isTacklindFunction_iff {h : ℝ → ℝ} :
    IsTacklindFunction h ↔
      (∀ r, 0 ≤ r → 0 ≤ h r) ∧ MonotoneOn h (Ici 0) ∧
        Tendsto (fun R ↦ ∫ r in (1 : ℝ)..R, (max (h r) 1)⁻¹) atTop atTop := by
  rw [isTacklindFunction_def]

private theorem uIcc_subset_Ici_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    uIcc a b ⊆ Ici 0 := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]; exact fun _ hx ↦ ha.trans hx.1
  · rw [uIcc_of_ge h]; exact fun _ hx ↦ hb.trans hx.1

private theorem antitoneOn_inv_max_one {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 0)) :
    AntitoneOn (fun r ↦ (max (h r) 1)⁻¹) (Ici 0) := fun _ hx _ hy hxy ↦
  inv_anti₀ (by positivity : 0 < max (h _) 1) (max_le_max (hmono hx hy hxy) le_rfl)

private theorem tendsto_integral_inv_max_one_atTop {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : Tendsto (fun R ↦ ∫ r in a..R, (max (h r) 1)⁻¹) atTop atTop) :
    Tendsto (fun R ↦ ∫ r in b..R, (max (h r) 1)⁻¹) atTop atTop := by
  set g : ℝ → ℝ := fun r ↦ (max (h r) 1)⁻¹
  have hg : AntitoneOn g (Ici 0) := antitoneOn_inv_max_one hmono
  have hba : IntervalIntegrable g MeasureTheory.volume b a :=
    (hg.mono (uIcc_subset_Ici_of_nonneg hb ha)).intervalIntegrable
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [tendsto_atTop.mp ht (M - ∫ r in b..a, g r), eventually_ge_atTop (max a b)] with
    R hRM hR
  have hRa : a ≤ R := (le_max_left a b).trans hR
  have haR : IntervalIntegrable g MeasureTheory.volume a R :=
    (hg.mono (uIcc_subset_Ici_of_nonneg ha (ha.trans hRa))).intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hba haR
  change M ≤ ∫ r in b..R, g r
  linarith

/-- A nonnegative monotone function on `[0, ∞)` is a Täcklind function whenever the integral of
`(max (h r) 1)⁻¹` diverges on `[a, ∞)` for some `a ≥ 0`. -/
theorem isTacklindFunction_of_tendsto_integral {h : ℝ → ℝ}
    (hnonneg : ∀ r, 0 ≤ r → 0 ≤ h r) (hmono : MonotoneOn h (Ici 0))
    {a : ℝ} (ha : 0 ≤ a)
    (htend : Tendsto (fun R ↦ ∫ r in a..R, (max (h r) 1)⁻¹) atTop atTop) :
    IsTacklindFunction h :=
  ⟨hnonneg, hmono, tendsto_integral_inv_max_one_atTop hmono ha zero_le_one htend⟩

/-- **Domination criterion for Täcklind functions.** Any nonnegative monotone function `h₁` on
`[0, ∞)` bounded eventually above by a Täcklind function `h₂` is itself a Täcklind function. -/
theorem isTacklindFunction_of_le {h₁ h₂ : ℝ → ℝ} (hh₂ : IsTacklindFunction h₂)
    (hnonneg : ∀ r, 0 ≤ r → 0 ≤ h₁ r) (hmono : MonotoneOn h₁ (Ici 0))
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hle : ∀ r, r₀ ≤ r → h₁ r ≤ h₂ r) :
    IsTacklindFunction h₁ := by
  refine isTacklindFunction_of_tendsto_integral hnonneg hmono hr₀ ?_
  have ht₂ := tendsto_integral_inv_max_one_atTop hh₂.2.1 zero_le_one hr₀ hh₂.2.2
  refine tendsto_atTop_mono' atTop ?_ ht₂
  filter_upwards [eventually_ge_atTop r₀] with R hR
  have h1 : IntervalIntegrable (fun r ↦ (max (h₁ r) 1)⁻¹) MeasureTheory.volume r₀ R :=
    ((antitoneOn_inv_max_one hmono).mono
      (uIcc_subset_Ici_of_nonneg hr₀ (hr₀.trans hR))).intervalIntegrable
  have h2 : IntervalIntegrable (fun r ↦ (max (h₂ r) 1)⁻¹) MeasureTheory.volume r₀ R :=
    ((antitoneOn_inv_max_one hh₂.2.1).mono
      (uIcc_subset_Ici_of_nonneg hr₀ (hr₀.trans hR))).intervalIntegrable
  refine intervalIntegral.integral_mono_on hR h2 h1 fun r hr ↦ ?_
  exact inv_anti₀ (by positivity : 0 < max (h₁ r) 1) (max_le_max (hle r hr.1) le_rfl)

/-- Any nonnegative constant function is a Täcklind function. -/
theorem isTacklindFunction_const {c : ℝ} (hc : 0 ≤ c) : IsTacklindFunction (fun _ ↦ c) := by
  refine ⟨fun _ _ ↦ hc, fun _ _ _ _ _ ↦ le_rfl, ?_⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  refine tendsto_atTop.mpr fun M ↦ ?_
  have hpos : 0 < (max c 1)⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (1 + max M 0 * max c 1)] with R hR
  have h1 : max M 0 ≤ (R - 1) * (max c 1)⁻¹ := by
    rw [le_mul_inv_iff₀ (by positivity : 0 < max c 1)]
    linarith
  exact (le_max_left M 0).trans h1

/-- Any nonnegative affine-linear function `r ↦ a * r + b` (`0 ≤ a`, `0 ≤ b`) is a Täcklind
function. -/
theorem isTacklindFunction_linear {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsTacklindFunction (fun r ↦ a * r + b) := by
  have hnonneg : ∀ r, 0 ≤ r → 0 ≤ a * r + b := fun r hr ↦ by positivity
  have hmono : MonotoneOn (fun r ↦ a * r + b) (Ici 0) := fun _ _ _ _ hxy ↦ by
    nlinarith
  refine ⟨hnonneg, hmono, ?_⟩
  set C : ℝ := a + b + 1
  have hC : 0 < C := by positivity
  have htlog : Tendsto (fun R : ℝ ↦ C⁻¹ * Real.log R) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (inv_pos.mpr hC)
  refine tendsto_atTop_mono' atTop ?_ htlog
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hint1 : IntervalIntegrable (fun r ↦ C⁻¹ * r⁻¹) MeasureTheory.volume 1 R := by
    refine ContinuousOn.intervalIntegrable fun r hr ↦ ?_
    rw [uIcc_of_le hR] at hr
    exact (continuousAt_const.mul (continuousAt_inv₀ (by linarith [hr.1]))).continuousWithinAt
  have hint2 : IntervalIntegrable (fun r ↦ (max (a * r + b) 1)⁻¹) MeasureTheory.volume 1 R :=
    ((antitoneOn_inv_max_one hmono).mono
      (uIcc_subset_Ici_of_nonneg zero_le_one (zero_le_one.trans hR))).intervalIntegrable
  have hmonoInt : ∫ r in (1 : ℝ)..R, C⁻¹ * r⁻¹ ≤ ∫ r in (1 : ℝ)..R, (max (a * r + b) 1)⁻¹ := by
    refine intervalIntegral.integral_mono_on hR hint1 hint2 fun r hr ↦ ?_
    have hr1 : 1 ≤ r := hr.1
    have hmax : max (a * r + b) 1 ≤ r * C := by
      refine max_le ?_ (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left hr1 hb]
    rw [← mul_inv, mul_comm C r]
    exact inv_anti₀ (by positivity : 0 < max (a * r + b) 1) hmax
  have hval : ∫ r in (1 : ℝ)..R, C⁻¹ * r⁻¹ = C⁻¹ * Real.log R := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith), div_one]
  exact hval ▸ hmonoInt

/-- The logarithmic profile `r ↦ Real.log (r + c)` (`1 ≤ c`) is a Täcklind function. -/
theorem isTacklindFunction_log_add {c : ℝ} (hc : 1 ≤ c) :
    IsTacklindFunction (fun r ↦ Real.log (r + c)) := by
  refine isTacklindFunction_of_le (isTacklindFunction_linear zero_le_one (zero_le_one.trans hc))
    (fun r hr ↦ Real.log_nonneg (by linarith))
    (fun x hx y hy hxy ↦ Real.log_le_log (by linarith [hx.out]) (by linarith))
    le_rfl (fun r hr ↦ ?_)
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < r + c)
  linarith

/-- **Geometric Täcklind sum divergence.** For any Täcklind function `h`, ratio `q > 1`, scale
`c > 0`, and initial radius `R₀ > 0`, the weighted geometric sum
`∑ j ∈ Finset.Icc 1 N, q ^ j * R₀ / max (h (c * q ^ j * R₀)) 1` diverges to `+∞` as `N → ∞`. -/
theorem IsTacklindFunction.div_sum_tendsto_atTop {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {q c R₀ : ℝ} (hq : 1 < q) (hc : 0 < c) (hR₀ : 0 < R₀) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 N, q ^ j * R₀ / max (h (c * q ^ j * R₀)) 1)
      atTop atTop := by
  set g : ℝ → ℝ := fun r ↦ (max (h r) 1)⁻¹
  set a : ℕ → ℝ := fun j ↦ c * q ^ j * R₀
  have hq0 : 0 < q := zero_lt_one.trans hq
  have ha_pos : ∀ j : ℕ, 0 < a j := fun j ↦ by simp only [a]; positivity
  have ha_le : ∀ j : ℕ, a j ≤ a (j + 1) := fun j ↦ by
    simp only [a, pow_succ]
    have hpos : 0 < c * q ^ j * R₀ := by positivity
    nlinarith
  have hg : AntitoneOn g (Ici 0) := antitoneOn_inv_max_one hh.2.1
  have hint : ∀ j : ℕ, IntervalIntegrable g MeasureTheory.volume (a j) (a (j + 1)) := fun j ↦
    (hg.mono (uIcc_subset_Ici_of_nonneg (ha_pos j).le (ha_pos (j + 1)).le)).intervalIntegrable
  have hstep : ∀ j : ℕ,
      ∫ r in a j..a (j + 1), g r ≤ c * (q - 1) * (q ^ j * R₀ / max (h (a j)) 1) := by
    intro j
    have hconst : ∫ _ in a j..a (j + 1), g (a j) = (a (j + 1) - a j) * g (a j) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hmono := intervalIntegral.integral_mono_on (ha_le j) (hint j)
      continuousOn_const.intervalIntegrable fun r hr ↦
        hg (ha_pos j).le ((ha_pos j).le.trans hr.1) hr.1
    refine hmono.trans_eq ?_
    rw [hconst]
    simp only [a, g, pow_succ, div_eq_mul_inv]
    ring
  have hint_top : Tendsto (fun N : ℕ ↦ ∫ r in a 1..a (N + 1), g r) atTop atTop := by
    have ht1 := tendsto_integral_inv_max_one_atTop hh.2.1 zero_le_one (ha_pos 1).le hh.2.2
    have ha_tend : Tendsto (fun N : ℕ ↦ a (N + 1)) atTop atTop := by
      have hp := (tendsto_pow_atTop_atTop_of_one_lt hq).comp (tendsto_add_atTop_nat 1)
      have hp1 := hp.const_mul_atTop (mul_pos hc hR₀)
      refine hp1.congr fun N ↦ ?_
      simp only [a, Function.comp_apply]; ring
    exact ht1.comp ha_tend
  have hK : 0 < c * (q - 1) := mul_pos hc (sub_pos.mpr hq)
  have hscaled := hint_top.const_mul_atTop (inv_pos.mpr hK)
  refine tendsto_atTop_mono (fun N ↦ ?_) hscaled
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.le_add_left 1 N)
    (fun k _ ↦ hint k)
  have hIcc : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext k; simp
  have hle_sum : ∫ r in a 1..a (N + 1), g r ≤
      (c * (q - 1)) * ∑ j ∈ Finset.Icc 1 N, q ^ j * R₀ / max (h (c * q ^ j * R₀)) 1 := by
    rw [← hsum, hIcc, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hstep j
  rw [inv_mul_le_iff₀ hK]
  exact hle_sum

/-- Dimension-scaled geometric Täcklind sum divergence used in the shrinking-cube iteration. -/
theorem IsTacklindFunction.scaled_div_sum_tendsto_atTop {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {d : ℕ} (hd : 1 ≤ d) {c R₀ : ℝ} (hc : 0 < c) (hR₀ : 0 < R₀) :
    Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 N,
        c * ((2 * (d : ℝ)) ^ j * R₀ / max (h (Real.sqrt d * (2 * (d : ℝ)) ^ j * R₀)) 1))
      atTop atTop := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hq : (1 : ℝ) < 2 * d := by linarith
  have hbase := hh.div_sum_tendsto_atTop hq (Real.sqrt_pos.mpr hd_pos) hR₀
  simpa only [← Finset.mul_sum] using hbase.const_mul_atTop hc

end TacklindFunction

/-! ### Täcklind spatial growth classes -/

section TacklindGrowth

variable {ι : Type*} [Fintype ι] {u v : ℝ → EuclideanSpace ℝ ι → ℝ} {T T' : ℝ} {h : ℝ → ℝ}

/-- Täcklind spatial growth of rate `h` on `[0, T] × EuclideanSpace ℝ ι`: there exists `B ≥ 0`
such that `|u t x| ≤ B * exp (‖x‖ * h ‖x‖)` for all `t ∈ [0, T]` and `x`. -/
def HasTacklindGrowthOn (u : ℝ → EuclideanSpace ℝ ι → ℝ) (T : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ B, 0 ≤ B ∧ ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ B * Real.exp (‖x‖ * h ‖x‖)

/-- Definitional unfolding of `HasTacklindGrowthOn`. -/
theorem hasTacklindGrowthOn_def (u : ℝ → EuclideanSpace ℝ ι → ℝ) (T : ℝ) (h : ℝ → ℝ) :
    HasTacklindGrowthOn u T h =
      (∃ B, 0 ≤ B ∧ ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ B * Real.exp (‖x‖ * h ‖x‖)) := by
  rw [HasTacklindGrowthOn]

/-- Definitional characterization of `HasTacklindGrowthOn`. -/
@[simp, grind =]
theorem hasTacklindGrowthOn_iff :
    HasTacklindGrowthOn u T h ↔
      ∃ B, 0 ≤ B ∧ ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ B * Real.exp (‖x‖ * h ‖x‖) := by
  rw [hasTacklindGrowthOn_def]

/-- `HasTacklindGrowthOn` is monotone on sub-horizons `T' ≤ T`. -/
theorem HasTacklindGrowthOn.mono (hu : HasTacklindGrowthOn u T h) (hT : T' ≤ T) :
    HasTacklindGrowthOn u T' h := by
  obtain ⟨B, hB, hub⟩ := hu
  exact ⟨B, hB, fun _ ht x ↦ hub ⟨ht.1, ht.2.trans hT⟩ x⟩

/-- `HasTacklindGrowthOn` is closed under negation. -/
theorem HasTacklindGrowthOn.neg (hu : HasTacklindGrowthOn u T h) :
    HasTacklindGrowthOn (-u) T h := by
  obtain ⟨B, hB, hub⟩ := hu
  exact ⟨B, hB, fun _ ht x ↦ by simpa using hub ht x⟩

/-- `HasTacklindGrowthOn` is closed under addition. -/
theorem HasTacklindGrowthOn.add (hu : HasTacklindGrowthOn u T h)
    (hv : HasTacklindGrowthOn v T h) : HasTacklindGrowthOn (u + v) T h := by
  obtain ⟨B₁, hB₁, h₁⟩ := hu
  obtain ⟨B₂, hB₂, h₂⟩ := hv
  refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun t ht x ↦ ?_⟩
  simp only [Pi.add_apply, add_mul]
  exact (abs_add_le (u t x) (v t x)).trans (add_le_add (h₁ ht x) (h₂ ht x))

/-- `HasTacklindGrowthOn` is closed under subtraction. -/
theorem HasTacklindGrowthOn.sub (hu : HasTacklindGrowthOn u T h)
    (hv : HasTacklindGrowthOn v T h) : HasTacklindGrowthOn (u - v) T h :=
  sub_eq_add_neg u v ▸ hu.add hv.neg

/-- Multiplication by any real constant preserves `HasTacklindGrowthOn`. -/
theorem HasTacklindGrowthOn.const_mul (hu : HasTacklindGrowthOn u T h) (c : ℝ) :
    HasTacklindGrowthOn (fun t x ↦ c * u t x) T h := by
  obtain ⟨B, hB, hub⟩ := hu
  refine ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun t ht x ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hub ht x) (abs_nonneg c)

/-- Scalar multiplication by any real constant preserves `HasTacklindGrowthOn`. -/
theorem HasTacklindGrowthOn.smul (hu : HasTacklindGrowthOn u T h) (c : ℝ) :
    HasTacklindGrowthOn (c • u) T h :=
  hu.const_mul c

/-- Any function in the Tychonoff quadratic-exponential growth class satisfies
`HasTacklindGrowthOn` with linear Täcklind profile `r ↦ A * r`. -/
theorem HasTychonoffGrowthOn.hasTacklindGrowthOn (hu : TauCeti.PDE.HasTychonoffGrowthOn u T) :
    ∃ A, 0 ≤ A ∧ IsTacklindFunction (fun r ↦ A * r) ∧ HasTacklindGrowthOn u T (fun r ↦ A * r) := by
  obtain ⟨M, hM, A, hA, hub⟩ := TauCeti.PDE.hasTychonoffGrowthOn_iff.mp hu
  refine ⟨A, hA, by simpa only [add_zero] using isTacklindFunction_linear hA le_rfl,
    M, hM, fun t ht x ↦ ?_⟩
  simpa only [sq, mul_left_comm, mul_comm] using hub ht x

end TacklindGrowth

/-! ### Cube geometry and hyperbolic-cosine barriers -/

section CubeBarrier

private def cube (ι : Type*) (r : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i : ι, |x i| ≤ r}

private theorem isClosed_cube {ι : Type*} (r : ℝ) : IsClosed (cube ι r) := by
  rw [show cube ι r = ⋂ i : ι, {x : EuclideanSpace ℝ ι | |x i| ≤ r} by ext x; simp [cube]]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) continuous_const

private theorem norm_le_of_mem_cube {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 ≤ r)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ cube ι r) :
    ‖x‖ ≤ Real.sqrt (Fintype.card ι) * r := by
  have hsq : ‖x‖ ^ 2 ≤ (Fintype.card ι : ℝ) * r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖x i‖ ^ 2
        = ∑ i : ι, |x i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _ : ι, r ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (Fintype.card ι : ℝ) * r ^ 2 := by simp
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt ((Fintype.card ι : ℝ) * r ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (Fintype.card ι) * r := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hr]

private theorem isCompact_cube {ι : Type*} [Finite ι] {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (cube ι r) := by
  let := Fintype.ofFinite ι
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (Real.sqrt (Fintype.card ι) * r))
    (isClosed_cube r) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_cube hr hx

private theorem mem_cube_of_norm_le {ι : Type*} [Fintype ι] {r : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ r) : x ∈ cube ι r := fun i ↦
  (Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i).trans hx

private theorem cube_mono {ι : Type*} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    cube ι r₁ ⊆ cube ι r₂ := fun _ hx i ↦ (hx i).trans hr

private theorem exists_abs_eq_of_mem_frontier_cube {ι : Type*} [Finite ι]
    {r : ℝ} {x : EuclideanSpace ℝ ι} (hx : x ∈ frontier (cube ι r)) :
    x ∈ cube ι r ∧ ∃ i : ι, |x i| = r := by
  let := Fintype.ofFinite ι
  have hmem : x ∈ cube ι r := by
    have hxcl := hx.1
    rwa [(isClosed_cube r).closure_eq] at hxcl
  refine ⟨hmem, ?_⟩
  set U : Set (EuclideanSpace ℝ ι) := ⋂ i : ι, {y : EuclideanSpace ℝ ι | |y i| < r}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous) continuous_const
  have hU_sub : U ⊆ cube ι r := fun y hy i ↦ ((mem_iInter.mp hy) i).le
  have hxU : x ∉ U := fun h ↦ hx.2 (interior_maximal hU_sub hU_open h)
  simp only [U, mem_iInter, not_forall] at hxU
  obtain ⟨i, hi⟩ := hxU
  exact ⟨i, le_antisymm (hmem i) (not_lt.mp hi)⟩

private def coshBarrier (ι : Type*) [Fintype ι] (lam t : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp ((Fintype.card ι : ℝ) * lam ^ 2 * t) * ∏ i : ι, Real.cosh (lam * x i)

private theorem coshBarrier_pos {ι : Type*} [Fintype ι] (lam t : ℝ) (x : EuclideanSpace ℝ ι) :
    0 < coshBarrier ι lam t x :=
  mul_pos (Real.exp_pos _) (Finset.prod_pos fun _ _ ↦ Real.cosh_pos _)

private theorem coshBarrier_ge_half_exp_of_mem_frontier_cube {ι : Type*} [Fintype ι] [Nonempty ι]
    {lam r t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ frontier (cube ι r)) :
    (1 / 2 : ℝ) * Real.exp (lam * r) ≤ coshBarrier ι lam t x := by
  classical
  obtain ⟨_, i, hi⟩ := exists_abs_eq_of_mem_frontier_cube hx
  have hexp1 : 1 ≤ Real.exp ((Fintype.card ι : ℝ) * lam ^ 2 * t) :=
    Real.one_le_exp (by positivity)
  have hprod_ge : (1 : ℝ) ≤ ∏ j ∈ Finset.univ.erase i, Real.cosh (lam * x j) :=
    Finset.prod_induction _ (fun y ↦ 1 ≤ y) (fun _ _ ha hb ↦ by nlinarith) le_rfl
      fun j _ ↦ Real.one_le_cosh _
  have hcosh_ge : (1 / 2 : ℝ) * Real.exp (lam * r) ≤ Real.cosh (lam * x i) := by
    rw [← Real.cosh_abs, abs_mul, abs_of_nonneg hlam, hi, Real.cosh_eq]
    have := Real.exp_pos (-(lam * r))
    linarith
  have hsplit : ∏ j : ι, Real.cosh (lam * x j) =
      Real.cosh (lam * x i) * ∏ j ∈ Finset.univ.erase i, Real.cosh (lam * x j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ Real.cosh (lam * x j)) (Finset.mem_univ i)).symm
  have hcosh_le_prod : Real.cosh (lam * x i) ≤ ∏ j : ι, Real.cosh (lam * x j) := by
    rw [hsplit]
    exact le_mul_of_one_le_right (Real.cosh_pos _).le hprod_ge
  have h1 : (1 / 2 : ℝ) * Real.exp (lam * r) ≤ ∏ j : ι, Real.cosh (lam * x j) :=
    hcosh_ge.trans hcosh_le_prod
  exact h1.trans (le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ ↦ (Real.cosh_pos _).le) hexp1)

private theorem coshBarrier_le_exp {ι : Type*} [Fintype ι] {lam r' Δs t : ℝ} (hlam : 0 ≤ lam)
    (ht : t ≤ Δs) {x : EuclideanSpace ℝ ι} (hx : x ∈ cube ι r') :
    coshBarrier ι lam t x ≤
      Real.exp ((Fintype.card ι : ℝ) * lam ^ 2 * Δs + (Fintype.card ι : ℝ) * lam * r') := by
  have hcosh_le : ∀ j : ι, Real.cosh (lam * x j) ≤ Real.exp (lam * r') := fun j ↦ by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have habs : |lam * x j| ≤ lam * r' := by
      rw [abs_mul, abs_of_nonneg hlam]
      exact mul_le_mul_of_nonneg_left (hx j) hlam
    have h1 : Real.exp |lam * x j| ≤ Real.exp (lam * r') := Real.exp_le_exp.mpr habs
    have h2 : Real.exp (-|lam * x j|) ≤ Real.exp |lam * x j| :=
      Real.exp_le_exp.mpr (by linarith [abs_nonneg (lam * x j)])
    linarith
  have hprod : ∏ j : ι, Real.cosh (lam * x j) ≤ Real.exp ((Fintype.card ι : ℝ) * lam * r') := by
    calc ∏ j : ι, Real.cosh (lam * x j)
        ≤ ∏ _ ∈ (Finset.univ : Finset ι), Real.exp (lam * r') :=
          Finset.prod_le_prod₀ (f := fun j ↦ Real.cosh (lam * x j))
            (g := fun _ ↦ Real.exp (lam * r'))
            (fun _ _ ↦ (Real.cosh_pos _).le) fun j _ ↦ hcosh_le j
      _ = Real.exp (lam * r') ^ Fintype.card ι := by simp
      _ = Real.exp ((Fintype.card ι : ℝ) * lam * r') := by
          rw [← Real.exp_natCast_mul]; ring_nf
  have hexp : Real.exp ((Fintype.card ι : ℝ) * lam ^ 2 * t) ≤
      Real.exp ((Fintype.card ι : ℝ) * lam ^ 2 * Δs) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [coshBarrier, Real.exp_add]
  exact mul_le_mul hexp hprod (Finset.prod_nonneg fun _ _ ↦ (Real.cosh_pos _).le)
    (Real.exp_pos _).le

private theorem continuous_uncurry_coshBarrier {ι : Type*} [Fintype ι] (lam : ℝ) :
    Continuous (Function.uncurry (coshBarrier ι lam)) := by
  classical
  refine Continuous.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst)) ?_
  have hprod : ∀ s : Finset ι,
      Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦ ∏ i ∈ s, Real.cosh (lam * p.2 i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s _ ih =>
      have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦ Real.cosh (lam * p.2 i) :=
        Real.continuous_cosh.comp
          (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd))
      exact (h1.mul ih).congr fun p ↦ by simp [Finset.prod_insert ‹i ∉ s›]
  exact hprod Finset.univ

private theorem contDiff_coshBarrier {ι : Type*} [Fintype ι] (lam t : ℝ) :
    ContDiff ℝ 2 (coshBarrier ι lam t) := by
  classical
  refine contDiff_const.mul ?_
  have hprod : ∀ s : Finset ι,
      ContDiff ℝ 2 fun x : EuclideanSpace ℝ ι ↦ ∏ i ∈ s, Real.cosh (lam * x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert i s _ ih =>
      have hcomp : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ Real.cosh (lam * x i)) :=
        (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).cosh
      simpa [Finset.prod_insert ‹i ∉ s›] using hcomp.mul ih
  exact hprod Finset.univ

private theorem hasDerivAt_coshBarrier {ι : Type*} [Fintype ι] (lam t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    HasDerivAt (fun s ↦ coshBarrier ι lam s x)
      ((Fintype.card ι : ℝ) * lam ^ 2 * coshBarrier ι lam t x) t := by
  have hd : HasDerivAt (fun s ↦ Real.exp ((Fintype.card ι : ℝ) * lam ^ 2 * s))
      ((Fintype.card ι : ℝ) * lam ^ 2 * Real.exp ((Fintype.card ι : ℝ) * lam ^ 2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (Fintype.card ι : ℝ) * lam ^ 2 * s)
        ((Fintype.card ι : ℝ) * lam ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul ((Fintype.card ι : ℝ) * lam ^ 2)
    exact hlin.exp.congr_deriv (by ring)
  simpa [coshBarrier, mul_assoc] using hd.mul_const (∏ i : ι, Real.cosh (lam * x i))

private theorem fderiv_apply_line_eq_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ∀ y, DifferentiableAt ℝ f y) (x v : E) (t : ℝ) :
    fderiv ℝ f (x + t • v) v = deriv (fun s : ℝ ↦ f (x + s • v)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact ((hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline).deriv.symm

private theorem laplacian_coshBarrier {ι : Type*} [Fintype ι] (lam t : ℝ)
    (x : EuclideanSpace ℝ ι) :
    Δ (coshBarrier ι lam t) x = (Fintype.card ι : ℝ) * lam ^ 2 * coshBarrier ι lam t x := by
  classical
  have hcd := contDiff_coshBarrier (ι := ι) lam t
  have hdiff : ∀ y, DifferentiableAt ℝ (coshBarrier ι lam t) y := fun y ↦
    (hcd.contDiffAt (x := y)).differentiableAt (by norm_num)
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (coshBarrier ι lam t)) x :=
    ((hcd.contDiffAt (x := x)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  rw [TauCeti.PDE.laplacian_eq_sum_fderiv_fderiv_single]
  have hcoord : ∀ i : ι,
      fderiv ℝ (fderiv ℝ (coshBarrier ι lam t)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      lam ^ 2 * coshBarrier ι lam t x := by
    intro i
    set e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
    have h2 : fderiv ℝ (fderiv ℝ (coshBarrier ι lam t)) x e e =
        deriv (fun s : ℝ ↦ fderiv ℝ (coshBarrier ι lam t) (x + s • e) e) 0 := by
      have hfd0 : HasFDerivAt (fderiv ℝ (coshBarrier ι lam t))
          (fderiv ℝ (fderiv ℝ (coshBarrier ι lam t)) x) (x + (0 : ℝ) • e) := by
        simpa using hdiff1.hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (coshBarrier ι lam t) (x + s • e))
          (fderiv ℝ (fderiv ℝ (coshBarrier ι lam t)) x e) 0 :=
        hfd0.comp_hasDerivAt 0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)
      exact ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt 0 hl).deriv.symm
    have hev : (fun s : ℝ ↦ fderiv ℝ (coshBarrier ι lam t) (x + s • e) e) =
        fun s : ℝ ↦ deriv (fun u : ℝ ↦ coshBarrier ι lam t (x + u • e)) s :=
      funext fun s ↦ fderiv_apply_line_eq_deriv hdiff x e s
    set C : ℝ := Real.exp ((Fintype.card ι : ℝ) * lam ^ 2 * t) *
        ∏ j ∈ Finset.univ.erase i, Real.cosh (lam * x j)
    have hslice : (fun u : ℝ ↦ coshBarrier ι lam t (x + u • e)) =
        fun u : ℝ ↦ C * Real.cosh (lam * (x i + u)) := by
      funext u
      simp only [coshBarrier, C]
      have hprod : ∏ j : ι, Real.cosh (lam * (x + u • e) j) =
          Real.cosh (lam * (x i + u)) * ∏ j ∈ Finset.univ.erase i, Real.cosh (lam * x j) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Real.cosh (lam * (x + u • e) j))
          (Finset.mem_univ i)]
        congr 1
        · simp [e]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [e, hji]
      rw [hprod]; ring
    have hd1 : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ coshBarrier ι lam t (x + u • e)) s) =
        fun s : ℝ ↦ C * (lam * Real.sinh (lam * (x i + s))) := by
      funext s
      rw [hslice]
      have harg : HasDerivAt (fun u : ℝ ↦ lam * (x i + u)) lam s := by
        simpa using ((hasDerivAt_id s).const_add (x i)).const_mul lam
      exact ((Real.hasDerivAt_cosh _).comp s harg |>.const_mul C).congr_deriv (by ring) |>.deriv
    have hd2 : HasDerivAt (fun s : ℝ ↦ C * (lam * Real.sinh (lam * (x i + s))))
        (C * (lam * (lam * Real.cosh (lam * (x i + 0))))) 0 := by
      have harg : HasDerivAt (fun s : ℝ ↦ lam * (x i + s)) lam 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul lam
      have hsinh := ((Real.hasDerivAt_sinh (lam * (x i + 0))).comp 0 harg).const_mul (C * lam)
      have hsinh' : HasDerivAt (fun s : ℝ ↦ C * (lam * Real.sinh (lam * (x i + s))))
          (C * (lam * (lam * Real.cosh (lam * (x i + 0))))) 0 := by
        simpa only [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using hsinh
      exact hsinh'
    rw [h2, hev, hd1, hd2.deriv]
    simp only [coshBarrier, C, add_zero]
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ Real.cosh (lam * x j)) (Finset.mem_univ i)]
    ring
  simp only [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

private theorem abs_le_of_eq_laplacian_on_cube {ι : Type*} [Fintype ι] [Nonempty ι]
    {v : ℝ → EuclideanSpace ℝ ι → ℝ} {T t₀ Δs R B M₀ lam : ℝ}
    (hR : 0 < R) (_hΔs : 0 < Δs) (hB : 0 ≤ B) (hlam : 0 < lam)
    (ht₀ : 0 ≤ t₀) (ht₀_end : t₀ + Δs ≤ T)
    (hcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ v s x) t = Δ (v t) x)
    (hinit : ∀ y ∈ cube ι (2 * (Fintype.card ι : ℝ) * R), |v t₀ y| ≤ M₀)
    (hlat : ∀ s ∈ Icc 0 Δs, ∀ y ∈ frontier (cube ι (2 * (Fintype.card ι : ℝ) * R)),
      |v (t₀ + s) y| ≤ B * Real.exp ((1 / 4 : ℝ) * lam * (2 * (Fintype.card ι : ℝ) * R)))
    (hstep : (Fintype.card ι : ℝ) * lam ^ 2 * Δs ≤
      (1 / 16 : ℝ) * lam * (2 * (Fintype.card ι : ℝ) * R)) :
    ∀ s ∈ Icc 0 Δs, ∀ x ∈ cube ι R,
      |v (t₀ + s) x| ≤
        M₀ + 2 * B * Real.exp (-(3 / 16 : ℝ) * lam * (2 * (Fintype.card ι : ℝ) * R)) := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hd_ge_one : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  set r' : ℝ := 2 * d * R
  have hr'_pos : 0 < r' := by positivity
  have hM₀ : 0 ≤ M₀ :=
    (abs_nonneg (v t₀ 0)).trans (hinit 0 fun _ ↦ by simpa using hr'_pos.le)
  set C : ℝ := 2 * B * Real.exp (-(3 / 4 : ℝ) * lam * r')
  have hC : 0 ≤ C := by positivity
  have hK : IsCompact (cube ι r') := isCompact_cube hr'_pos.le
  have hv_shift_cont :
      ContinuousOn (Function.uncurry fun s x ↦ v (t₀ + s) x) (Icc 0 Δs ×ˢ univ) := by
    simpa only [add_comm t₀] using TauCeti.PDE.continuousOn_uncurry_add_time hcont ht₀ ht₀_end
  have hbar_cont : ContinuousOn (Function.uncurry fun s x ↦ C * coshBarrier ι lam s x)
      (Icc 0 Δs ×ˢ cube ι r') :=
    continuousOn_const.mul (continuous_uncurry_coshBarrier lam).continuousOn
  have hv_shift_cd : ∀ ⦃s⦄, s ∈ Ioo 0 Δs → ∀ ⦃x⦄, x ∈ interior (cube ι r') →
      ContDiffAt ℝ 2 (fun y ↦ v (t₀ + s) y) x := fun s hs x _ ↦
    hcd ⟨by linarith [hs.1, ht₀], by linarith [hs.2, ht₀_end]⟩ x
  have hv_shift_diff : ∀ ⦃s⦄, s ∈ Ioo 0 Δs → ∀ ⦃x⦄, x ∈ interior (cube ι r') →
      DifferentiableAt ℝ (fun τ ↦ v (t₀ + τ) x) s := fun s hs x _ ↦ by
    simpa only [add_comm t₀] using
      TauCeti.PDE.differentiableAt_add_time hdiff ht₀ ht₀_end hs x
  have hbar_diff : ∀ ⦃s⦄, s ∈ Ioo 0 Δs → ∀ ⦃x⦄, x ∈ interior (cube ι r') →
      DifferentiableAt ℝ (fun τ ↦ C * coshBarrier ι lam τ x) s := fun s _ x _ ↦
    ((hasDerivAt_coshBarrier lam s x).const_mul C).differentiableAt
  have hv_shift_pde : ∀ ⦃s⦄, s ∈ Ioo 0 Δs → ∀ ⦃x⦄, x ∈ interior (cube ι r') →
      deriv (fun τ ↦ v (t₀ + τ) x) s = Δ (fun y ↦ v (t₀ + s) y) x := fun s hs x _ ↦ by
    have h1 : (fun τ ↦ v (t₀ + τ) x) = fun τ ↦ v (τ + t₀) x := funext fun τ ↦ by ring_nf
    rw [h1, deriv_comp_add_const (fun τ ↦ v τ x) t₀ s, add_comm t₀ s]
    exact hpde (t := s + t₀) ⟨by linarith [hs.1, ht₀], by linarith [hs.2, ht₀_end]⟩ x
  have hbar_pde : ∀ ⦃s⦄, s ∈ Ioo 0 Δs → ∀ ⦃x⦄, x ∈ interior (cube ι r') →
      deriv (fun τ ↦ C * coshBarrier ι lam τ x) s = Δ (fun y ↦ C * coshBarrier ι lam s y) x := by
    intro s _ x _
    have hd1 : deriv (fun τ ↦ C * coshBarrier ι lam τ x) s =
        C * (d * lam ^ 2 * coshBarrier ι lam s x) :=
      ((hasDerivAt_coshBarrier lam s x).const_mul C).deriv
    have hsmul : (fun y ↦ C * coshBarrier ι lam s y) = C • coshBarrier ι lam s := rfl
    rw [hd1, hsmul, InnerProductSpace.laplacian_smul C ((contDiff_coshBarrier lam s).contDiffAt),
      laplacian_coshBarrier, smul_eq_mul]
  have hlat_bar : ∀ ⦃s⦄, s ∈ Icc 0 Δs → ∀ ⦃x⦄, x ∈ frontier (cube ι r') →
      B * Real.exp ((1 / 4 : ℝ) * lam * r') ≤ C * coshBarrier ι lam s x := by
    intro s hs x hx
    have hcb := coshBarrier_ge_half_exp_of_mem_frontier_cube hlam.le hs.1 hx
    have hexp_split : Real.exp ((1 / 4 : ℝ) * lam * r') =
        Real.exp (-(3 / 4 : ℝ) * lam * r') * Real.exp (lam * r') := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc B * Real.exp ((1 / 4 : ℝ) * lam * r')
        = B * (Real.exp (-(3 / 4 : ℝ) * lam * r') * Real.exp (lam * r')) := by rw [hexp_split]
      _ = C * ((1 / 2 : ℝ) * Real.exp (lam * r')) := by simp only [C]; ring
      _ ≤ C * coshBarrier ι lam s x := mul_le_mul_of_nonneg_left hcb hC
  have hupper : ∀ ⦃s⦄, s ∈ Icc 0 Δs → ∀ ⦃x⦄, x ∈ cube ι r' →
      v (t₀ + s) x - C * coshBarrier ι lam s x ≤ M₀ := by
    refine TauCeti.le_of_deriv_le_laplacian_le_parabolicBoundary hK
      ((hv_shift_cont.mono (prod_mono le_rfl (subset_univ _))).sub hbar_cont)
      (fun s hs x hx ↦
        (hv_shift_cd hs hx).sub (((contDiff_coshBarrier lam s).contDiffAt).const_smul C))
      (fun s hs x hx ↦ (hv_shift_diff hs hx).fun_sub (hbar_diff hs hx))
      (fun s hs x hx ↦ ?_)
      (fun x hx ↦ by
        rw [add_zero]
        have hpos : 0 ≤ C * coshBarrier ι lam 0 x :=
          mul_nonneg hC (coshBarrier_pos lam 0 x).le
        linarith [(le_abs_self (v t₀ x)).trans (hinit x hx)])
      (fun s hs x hx ↦ by
        have hb1 := (le_abs_self (v (t₀ + s) x)).trans (hlat s hs x hx)
        have hb2 := hlat_bar hs hx
        linarith [hb1, hb2, hM₀])
    have hdsub : deriv (fun τ ↦ v (t₀ + τ) x - C * coshBarrier ι lam τ x) s =
        deriv (fun τ ↦ v (t₀ + τ) x) s - deriv (fun τ ↦ C * coshBarrier ι lam τ x) s :=
      ((hv_shift_diff hs hx).hasDerivAt.fun_sub (hbar_diff hs hx).hasDerivAt).deriv
    have hlapsub : Δ (fun y ↦ v (t₀ + s) y - C * coshBarrier ι lam s y) x =
        Δ (fun y ↦ v (t₀ + s) y) x - Δ (fun y ↦ C * coshBarrier ι lam s y) x :=
      (hv_shift_cd hs hx).laplacian_sub (((contDiff_coshBarrier lam s).contDiffAt).const_smul C)
    rw [hdsub, hlapsub, hv_shift_pde hs hx, hbar_pde hs hx]
  have hlower : ∀ ⦃s⦄, s ∈ Icc 0 Δs → ∀ ⦃x⦄, x ∈ cube ι r' →
      -v (t₀ + s) x - C * coshBarrier ι lam s x ≤ M₀ := by
    refine TauCeti.le_of_deriv_le_laplacian_le_parabolicBoundary hK
      ((hv_shift_cont.mono (prod_mono le_rfl (subset_univ _))).neg.sub hbar_cont)
      (fun s hs x hx ↦
        (hv_shift_cd hs hx).neg.sub (((contDiff_coshBarrier lam s).contDiffAt).const_smul C))
      (fun s hs x hx ↦ (hv_shift_diff hs hx).neg.fun_sub (hbar_diff hs hx))
      (fun s hs x hx ↦ ?_)
      (fun x hx ↦ by
        rw [add_zero]
        have hpos : 0 ≤ C * coshBarrier ι lam 0 x :=
          mul_nonneg hC (coshBarrier_pos lam 0 x).le
        linarith [(neg_le_abs (v t₀ x)).trans (hinit x hx)])
      (fun s hs x hx ↦ by
        have hb1 := (neg_le_abs (v (t₀ + s) x)).trans (hlat s hs x hx)
        have hb2 := hlat_bar hs hx
        linarith [hb1, hb2, hM₀])
    have hdsub : deriv (fun τ ↦ -v (t₀ + τ) x - C * coshBarrier ι lam τ x) s =
        -deriv (fun τ ↦ v (t₀ + τ) x) s - deriv (fun τ ↦ C * coshBarrier ι lam τ x) s := by
      simpa using ((hv_shift_diff hs hx).hasDerivAt.neg.fun_sub (hbar_diff hs hx).hasDerivAt).deriv
    have hlapsub : Δ (fun y ↦ -v (t₀ + s) y - C * coshBarrier ι lam s y) x =
        -Δ (fun y ↦ v (t₀ + s) y) x - Δ (fun y ↦ C * coshBarrier ι lam s y) x := by
      have h1 : Δ (fun y ↦ -v (t₀ + s) y - C * coshBarrier ι lam s y) x =
          Δ (fun y ↦ -v (t₀ + s) y) x - Δ (fun y ↦ C * coshBarrier ι lam s y) x :=
        (hv_shift_cd hs hx).neg.laplacian_sub
          (((contDiff_coshBarrier lam s).contDiffAt).const_smul C)
      have hneg : Δ (fun y ↦ -v (t₀ + s) y) x = -Δ (fun y ↦ v (t₀ + s) y) x :=
        congrFun (laplacian_neg (f := fun y ↦ v (t₀ + s) y)) x
      rw [h1, hneg]
    rw [hdsub, hlapsub, hv_shift_pde hs hx, hbar_pde hs hx]
  intro s hs x hx
  have hx' : x ∈ cube ι r' := cube_mono (by nlinarith) hx
  have hcb_le := coshBarrier_le_exp (lam := lam) (r' := R) (Δs := Δs) hlam.le hs.2 hx
  have hexp_le : d * lam ^ 2 * Δs + d * lam * R ≤ (9 / 16 : ℝ) * lam * r' := by
    have hdr : d * lam * R = (1 / 2 : ℝ) * lam * r' := by simp only [r']; ring
    linarith
  have hCcb : C * coshBarrier ι lam s x ≤
      2 * B * Real.exp (-(3 / 16 : ℝ) * lam * r') := by
    calc C * coshBarrier ι lam s x
        ≤ C * Real.exp (d * lam ^ 2 * Δs + d * lam * R) :=
          mul_le_mul_of_nonneg_left hcb_le hC
      _ ≤ C * Real.exp ((9 / 16 : ℝ) * lam * r') :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC
      _ = 2 * B * Real.exp (-(3 / 16 : ℝ) * lam * r') := by
          simp only [C, mul_assoc, ← Real.exp_add]
          ring_nf
  have hu1 := hupper hs hx'
  have hu2 := hlower hs hx'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem eq_zero_of_hasTacklindGrowthOn_unit {ι : Type*} [Fintype ι]
    {v : ℝ → EuclideanSpace ℝ ι → ℝ} {T : ℝ} {h : ℝ → ℝ}
    (hh : IsTacklindFunction h)
    (hcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ v s x) t = Δ (v t) x)
    (hgrowth : HasTacklindGrowthOn v T h)
    (hinit : ∀ x, v 0 x = 0) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, v t x = 0 := by
  classical
  by_cases hne : Nonempty ι
  · obtain ⟨B, hB, hv_bound⟩ := hgrowth
    set d : ℝ := (Fintype.card ι : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    have hd_ge_one : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
    have hq_gt : 1 < 2 * d := by linarith
    intro t₀ ht₀ x₀
    rcases ht₀.1.eq_or_lt with rfl | ht₀_pos
    · exact hinit x₀
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
    rw [zero_add]
    have hgeom : Summable (fun j : ℕ ↦ 2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ j)) := by
      have hrate : 0 < (3 / 2 : ℝ) * d := by positivity
      have hsum_nat : Summable (fun n : ℕ ↦ (Real.exp (-((3 / 2 : ℝ) * d))) ^ n) :=
        summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
      have hsubseq : Summable (fun j : ℕ ↦ (Real.exp (-((3 / 2 : ℝ) * d))) ^ (2 ^ j)) :=
        hsum_nat.comp_injective (Nat.pow_right_injective le_rfl)
      refine (hsubseq.mul_left (2 * B)).congr fun j ↦ ?_
      rw [← Real.exp_natCast_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring_nf
    have htail_tend : Tendsto (fun K : ℕ ↦
        ∑' m : ℕ, 2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ (m + (K + 1))))
        atTop (𝓝 0) := by
      have hpart := hgeom.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have hconst : Tendsto
          (fun _ : ℕ ↦ ∑' i : ℕ, 2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ i))
          atTop (𝓝 (∑' i : ℕ, 2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ i))) :=
        tendsto_const_nhds
      have hsub0 : Tendsto (fun K : ℕ ↦
          (∑' i : ℕ, 2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ i)) -
            ∑ i ∈ Finset.range (K + 1),
              2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ i))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using hconst.sub hpart
      refine hsub0.congr fun K ↦ ?_
      rw [← hgeom.sum_add_tsum_nat_add (K + 1)]
      ring
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail_tend (ε / 2) (by positivity)
    set R₀ : ℝ := max (max 1 ‖x₀‖) ((2 : ℝ) ^ K₀)
    have hR₀_ge_one : 1 ≤ R₀ := (le_max_left 1 _).trans (le_max_left _ _)
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge_one
    have hR₀_norm : ‖x₀‖ ≤ R₀ := (le_max_right 1 _).trans (le_max_left _ _)
    have hR₀_K₀ : (2 : ℝ) ^ K₀ ≤ R₀ := le_max_right _ _
    let r : ℕ → ℝ := fun j ↦ (2 * d) ^ j * R₀
    let M : ℕ → ℝ := fun j ↦ max (h (Real.sqrt d * r (j + 1))) 1
    let lam : ℕ → ℝ := fun j ↦ 4 * Real.sqrt d * M j
    let Δs : ℕ → ℝ := fun j ↦ (1 / (32 * d * Real.sqrt d)) * (r j / M j)
    have hr_pos : ∀ j : ℕ, 0 < r j := fun j ↦ by simp only [r]; positivity
    have hM_ge_one : ∀ j : ℕ, 1 ≤ M j := fun j ↦ le_max_right _ _
    have hM_pos : ∀ j : ℕ, 0 < M j := fun j ↦ zero_lt_one.trans_le (hM_ge_one j)
    have hlam_pos : ∀ j : ℕ, 0 < lam j := fun j ↦ by
      simp only [lam]; have := Real.sqrt_pos.mpr hd_pos; positivity
    have hΔs_pos : ∀ j : ℕ, 0 < Δs j := fun j ↦ by
      simp only [Δs]; have := Real.sqrt_pos.mpr hd_pos; positivity
    have hsum_tend : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc 1 N, Δs j) atTop atTop := by
      have hsd := hh.scaled_div_sum_tendsto_atTop (d := Fintype.card ι) Fintype.card_pos
        (by have := Real.sqrt_pos.mpr hd_pos; positivity : 0 < 1 / (32 * d * Real.sqrt d))
        (mul_pos (zero_lt_one.trans hq_gt) hR₀_pos)
      have hsd' := hsd.const_mul_atTop (by positivity : 0 < 1 / (2 * d))
      refine hsd'.congr fun N ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Δs, M, r, pow_succ]
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have harg : Real.sqrt (Fintype.card ι : ℝ) * (2 * (Fintype.card ι : ℝ)) ^ j * (2 * d * R₀) =
          Real.sqrt d * ((2 * d) ^ j * (2 * d) * R₀) := by dsimp only [d]; ring
      rw [harg]
      dsimp only [d]
      field_simp
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hsum_tend t₀)
    set N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right N₀ 1
    have hNsum : t₀ ≤ ∑ j ∈ Finset.Icc 1 N, Δs j := hN₀ N (le_max_left N₀ 1)
    let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.Icc (N + 1 - k) N, Δs j
    have hS_zero : S 0 = 0 := by simp [S]
    have hS_step : ∀ k < N, S (k + 1) = S k + Δs (N - k) := by
      intro k hk
      simp only [S]
      have hsub1 : N + 1 - (k + 1) = N - k := by omega
      have hsub2 : N + 1 - k = N - k + 1 := by omega
      rw [hsub1, hsub2, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : N - k ≤ N),
        Finset.sum_insert (by simp), add_comm]
    have hS_N : S N = ∑ j ∈ Finset.Icc 1 N, Δs j := by
      simp only [S, Nat.add_sub_cancel_left]
    let tGrid : ℕ → ℝ := fun k ↦ min (S k) t₀
    have htGrid_zero : tGrid 0 = 0 := by simp [tGrid, hS_zero, ht₀.1]
    have htGrid_N : tGrid N = t₀ := min_eq_right (hS_N ▸ hNsum)
    have htGrid_step : ∀ k < N, ∃ δ ∈ Icc 0 (Δs (N - k)), tGrid (k + 1) = tGrid k + δ := by
      intro k hk
      refine ⟨tGrid (k + 1) - tGrid k, ⟨sub_nonneg.mpr (min_le_min ?_ le_rfl), ?_⟩, by ring⟩
      · rw [hS_step k hk]
        linarith [(hΔs_pos (N - k)).le]
      · simp only [tGrid, hS_step k hk]
        rcases le_total (S k) t₀ with hSk | hSk
        · rw [min_eq_left hSk]
          linarith [min_le_left (S k + Δs (N - k)) t₀]
        · rw [min_eq_right hSk, min_eq_right (by linarith [(hΔs_pos (N - k)).le])]
          linarith [(hΔs_pos (N - k)).le]
    have htGrid_le_T : ∀ k ≤ N, tGrid k ∈ Icc 0 T := fun k _ ↦
      ⟨le_min (Finset.sum_nonneg fun j _ ↦ (hΔs_pos j).le) ht₀.1, (min_le_right _ _).trans ht₀.2⟩
    let stepErr : ℕ → ℝ := fun j ↦ 2 * B * Real.exp (-(3 / 16 : ℝ) * lam j * r (j + 1))
    have hstepErr_le : ∀ j : ℕ, 1 ≤ j →
        stepErr j ≤ 2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ (j + K₀)) := by
      intro j hj
      have hlam_ge : 4 * Real.sqrt d ≤ lam j := by
        simp only [lam]; nlinarith [hM_ge_one j, Real.sqrt_nonneg d]
      have hrt_ge : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr hd_ge_one
      have hr'_ge : 2 * d * (2 : ℝ) ^ (j + K₀) ≤ r (j + 1) := by
        have hpow : (2 : ℝ) ^ j ≤ (2 * d) ^ j :=
          pow_le_pow_left₀ zero_le_two (by linarith) j
        calc 2 * d * (2 : ℝ) ^ (j + K₀)
            = 2 * d * ((2 : ℝ) ^ j * (2 : ℝ) ^ K₀) := by rw [pow_add]
          _ ≤ 2 * d * ((2 * d) ^ j * R₀) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hpow hR₀_K₀ (by positivity) (by positivity))
                (by positivity)
          _ = r (j + 1) := by simp only [r, pow_succ]; ring
      have hexp_bound : (3 / 2 : ℝ) * d * (2 : ℝ) ^ (j + K₀) ≤
          (3 / 16 : ℝ) * lam j * r (j + 1) := by
        calc (3 / 2 : ℝ) * d * (2 : ℝ) ^ (j + K₀)
            = (3 / 4 : ℝ) * 1 * (2 * d * (2 : ℝ) ^ (j + K₀)) := by ring
          _ ≤ (3 / 4 : ℝ) * Real.sqrt d * r (j + 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hrt_ge (by positivity)) hr'_ge
                (by positivity) (by positivity)
          _ = (3 / 16 : ℝ) * (4 * Real.sqrt d) * r (j + 1) := by ring
          _ ≤ (3 / 16 : ℝ) * lam j * r (j + 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlam_ge (by positivity)) (hr_pos (j + 1)).le
      have he3 : -(3 / 16 * lam j * r (j + 1)) ≤ -(3 / 2 * d * (2 : ℝ) ^ (j + K₀)) :=
        neg_le_neg hexp_bound
      have hexp_le := Real.exp_le_exp.mpr he3
      have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 * B)
      simpa only [stepErr, neg_mul, mul_assoc] using hmul
    have hbound_ind : ∀ k ≤ N, ∀ x ∈ cube ι (r (N + 1 - k)),
        |v (tGrid k) x| ≤ ∑ m ∈ Finset.Ico 0 k, stepErr (N - m) := by
      intro k hk
      induction k with
      | zero =>
        intro x _
        simp [htGrid_zero, hinit x]
      | succ k ih =>
        intro x hx
        have hkN : k < N := Nat.lt_of_succ_le hk
        set j : ℕ := N - k
        have hj1 : 1 ≤ j := by omega
        have hr_next : r (j + 1) = 2 * d * r j := by
          simp only [r, pow_succ]; ring
        have hsub1 : N + 1 - (k + 1) = j := by omega
        have hsub2 : N + 1 - k = j + 1 := by omega
        rw [hsub1] at hx
        obtain ⟨δ, hδ_mem, hδ_eq⟩ := htGrid_step k hkN
        rw [hδ_eq]
        rcases hδ_mem.1.eq_or_lt with rfl | hδ_pos
        · rw [add_zero]
          have hmem' : x ∈ cube ι (r (j + 1)) := by
            rw [hr_next]
            exact cube_mono (by nlinarith [hr_pos j]) hx
          have hprev := ih hkN.le x (hsub2 ▸ hmem')
          rw [Finset.sum_Ico_succ_top (Nat.zero_le k)]
          linarith [show 0 ≤ stepErr (N - k) by simp only [stepErr]; positivity]
        · have hstep_ineq : d * lam j ^ 2 * Δs j ≤ (1 / 16 : ℝ) * lam j * r (j + 1) := by
            have hrt_ne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
            have hM_ne : M j ≠ 0 := (hM_pos j).ne'
            have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd_pos.le
            calc d * lam j ^ 2 * Δs j
                = d * (4 * Real.sqrt d * M j) ^ 2 *
                    ((1 / (32 * d * Real.sqrt d)) * (r j / M j)) := rfl
              _ = (1 / 2 : ℝ) * Real.sqrt d * M j * r j := by
                  field_simp [hrt_ne, hM_ne, hd_pos.ne']
                  nlinarith [hsq]
              _ = (1 / 16 : ℝ) * lam j * (2 * r j) := by simp only [lam]; ring
              _ ≤ (1 / 16 : ℝ) * lam j * (2 * d * r j) :=
                  mul_le_mul_of_nonneg_left (by nlinarith [hr_pos j, hd_ge_one]) (by positivity)
              _ = (1 / 16 : ℝ) * lam j * r (j + 1) := by rw [hr_next]
          have hlat : ∀ s ∈ Icc 0 δ, ∀ y ∈ frontier (cube ι (2 * d * r j)),
              |v (tGrid k + s) y| ≤ B * Real.exp ((1 / 4 : ℝ) * lam j * (2 * d * r j)) := by
            intro s hs y hy
            have hy_mem : y ∈ cube ι (r (j + 1)) := by
              rw [hr_next]
              exact (exists_abs_eq_of_mem_frontier_cube hy).1
            have hy_norm : ‖y‖ ≤ Real.sqrt d * r (j + 1) := norm_le_of_mem_cube (hr_pos _).le hy_mem
            have hs_mem : tGrid k + s ∈ Icc 0 T := by
              refine ⟨by linarith [(htGrid_le_T k hkN.le).1, hs.1], ?_⟩
              have hts : tGrid k + s ≤ tGrid (k + 1) := by
                rw [hδ_eq]; linarith [hs.2]
              exact hts.trans (htGrid_le_T (k + 1) hk).2
            have hh_le : h ‖y‖ ≤ M j := by
              have hmono := hh.2.1 (norm_nonneg y)
                (mul_nonneg (Real.sqrt_nonneg d) (hr_pos (j + 1)).le) hy_norm
              exact hmono.trans (le_max_left _ _)
            have harg_le : ‖y‖ * h ‖y‖ ≤ (1 / 4 : ℝ) * lam j * (2 * d * r j) := by
              rw [← hr_next]
              have hlam_eq : (1 / 4 : ℝ) * lam j * r (j + 1) = (Real.sqrt d * r (j + 1)) * M j := by
                simp only [lam]; ring
              rw [hlam_eq]
              exact mul_le_mul hy_norm hh_le (hh.1 ‖y‖ (norm_nonneg y)) (by positivity)
            exact (hv_bound hs_mem y).trans
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg_le) hB)
          have hstep_δ : (Fintype.card ι : ℝ) * lam j ^ 2 * δ ≤
              (1 / 16 : ℝ) * lam j * (2 * (Fintype.card ι : ℝ) * r j) := by
            dsimp only [d] at hstep_ineq hr_next
            exact (mul_le_mul_of_nonneg_left hδ_mem.2 (by positivity)).trans
              (hr_next ▸ hstep_ineq)
          have hres := abs_le_of_eq_laplacian_on_cube (hr_pos j) hδ_pos hB (hlam_pos j)
            (htGrid_le_T k hkN.le).1 (by rw [← hδ_eq]; exact (htGrid_le_T (k + 1) hk).2)
            hcont hcd hdiff hpde
            (fun y hy ↦ ih hkN.le y (by rw [hsub2, hr_next]; exact hy))
            hlat
            hstep_δ
            δ ⟨hδ_pos.le, le_rfl⟩ x hx
          have hr_next' : r (j + 1) = 2 * (Fintype.card ι : ℝ) * r j := hr_next
          rw [Finset.sum_Ico_succ_top (Nat.zero_le k)]
          simpa only [stepErr, j, hr_next'] using hres
    have hx₀_mem : x₀ ∈ cube ι (r (N + 1 - N)) := by
      rw [Nat.add_sub_cancel_left]
      have hpow1 : 1 ≤ (2 * d) ^ 1 := by simp; linarith
      exact mem_cube_of_norm_le (hR₀_norm.trans (by simp only [r]; nlinarith))
    have hfinal := hbound_ind N le_rfl x₀ hx₀_mem
    rw [htGrid_N] at hfinal
    have hreindex : ∑ m ∈ Finset.Ico 0 N, stepErr (N - m) = ∑ j ∈ Finset.Icc 1 N, stepErr j := by
      refine Finset.sum_bij (fun m _ ↦ N - m) ?_ ?_ ?_ ?_
      · intro m hm
        have hmN : m < N := (Finset.mem_Ico.mp hm).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro m₁ hm₁ m₂ hm₂ heq
        have hm₁N : m₁ < N := (Finset.mem_Ico.mp hm₁).2
        have hm₂N : m₂ < N := (Finset.mem_Ico.mp hm₂).2
        omega
      · intro j hj
        obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
        exact ⟨N - j, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hreindex] at hfinal
    have hsum_le : ∑ j ∈ Finset.Icc 1 N, stepErr j ≤
        ∑ j ∈ Finset.Icc 1 N, 2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ (j + K₀)) :=
      Finset.sum_le_sum fun j hj ↦ hstepErr_le j (Finset.mem_Icc.mp hj).1
    have htail_le : ∑ j ∈ Finset.Icc 1 N,
        2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ (j + K₀)) ≤
        ∑' m : ℕ, 2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ (m + (K₀ + 1))) := by
      have hsumm : Summable (fun m : ℕ ↦
          2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ (m + (K₀ + 1)))) :=
        (summable_nat_add_iff (K₀ + 1)).mpr hgeom
      have hshift_sum : ∑ j ∈ Finset.Icc 1 N,
          2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ (j + K₀)) =
          ∑ m ∈ Finset.Ico 0 N,
            2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ (m + (K₀ + 1))) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
          dsimp only [N] at hjN
          exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : 1 ≤ j₁ := (Finset.mem_Icc.mp hj₁).1
          have h2 : 1 ≤ j₂ := (Finset.mem_Icc.mp hj₂).1
          omega
        · intro m hm
          have hmN : m < N := (Finset.mem_Ico.mp hm).2
          dsimp only [N] at hmN ⊢
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [show j - 1 + (K₀ + 1) = j + K₀ by omega]
      rw [hshift_sum]
      exact hsumm.sum_le_tsum (Finset.Ico 0 N) fun m _ ↦ by positivity
    have htsum_lt :
        ∑' m : ℕ, 2 * B * Real.exp (-((3 / 2 : ℝ) * d) * (2 : ℝ) ^ (m + (K₀ + 1))) < ε := by
      have habs0 := hK₀ K₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at habs0
      linarith
    linarith
  · rw [not_nonempty_iff] at hne
    intro t₀ ht₀ x₀
    have hx₀ : x₀ = 0 := Subsingleton.elim x₀ 0
    subst hx₀
    have hlap0 : ∀ ⦃t⦄, t ∈ Ioo 0 T → Δ (v t) (0 : EuclideanSpace ℝ ι) = 0 := fun t _ ↦ by
      rw [TauCeti.PDE.laplacian_eq_sum_fderiv_fderiv_single]
      simp
    have hd0 : ∀ t ∈ Ioo 0 T, deriv (fun s ↦ v s (0 : EuclideanSpace ℝ ι)) t = 0 := fun t ht ↦ by
      rw [hpde ht 0, hlap0 ht]
    have hconst0 : ContinuousOn (fun p : ℝ × Unit ↦ v p.1 0) (Icc 0 T ×ˢ univ) :=
      hcont.comp (continuous_fst.continuousOn.prodMk continuousOn_const)
        fun p (hp : p ∈ (Icc 0 T ×ˢ univ : Set (ℝ × Unit))) ↦ ⟨hp.1, mem_univ ()⟩
    have hup : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃u : Unit⦄, u ∈ (univ : Set Unit) →
        v t 0 ≤ 0 :=
      TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary
        (u := fun t (_ : Unit) ↦ v t 0) isCompact_univ hconst0
        (fun t ht _ _ ↦ hdiff ht 0)
        (fun t ht _ _ _ _ ↦ (hd0 t ht).le)
        (fun _ _ ↦ (hinit 0).le)
        (fun _ _ _ hx ↦ False.elim (by simp at hx))
    have hlo : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃u : Unit⦄, u ∈ (univ : Set Unit) →
        -v t 0 ≤ 0 :=
      TauCeti.le_of_deriv_nonpos_of_isLocalMax_le_parabolicBoundary
        (u := fun t (_ : Unit) ↦ -v t 0) isCompact_univ hconst0.neg
        (fun t ht _ _ ↦ (hdiff ht 0).neg)
        (fun t ht _ _ _ _ ↦ by
          have hdneg : deriv (fun s ↦ -v s 0) t = -deriv (fun s ↦ v s 0) t :=
            (hdiff ht 0).hasDerivAt.neg.deriv
          rw [hdneg, hd0 t ht]; simp)
        (fun _ _ ↦ by simp [hinit 0])
        (fun _ _ _ hx ↦ False.elim (by simp at hx))
    linarith [hup ht₀ (mem_univ ()), hlo ht₀ (mem_univ ())]

/-! ### Multidimensional and one-dimensional Täcklind uniqueness theorems -/

section MainTheorems

/-- **Täcklind uniqueness theorem (`u = 0` form).** Any classical solution of
`∂ₜ u = κ Δ u` (`κ > 0`) on `(0, T) × EuclideanSpace ℝ ι`, continuous on
`[0, T] × EuclideanSpace ℝ ι`, belonging to a Täcklind spatial growth class
`HasTacklindGrowthOn u T h` and vanishing at `t = 0`, vanishes identically on
`[0, T] × EuclideanSpace ℝ ι`. -/
theorem eq_zero_of_hasTacklindGrowthOn {ι : Type*} [Fintype ι]
    {u : ℝ → EuclideanSpace ℝ ι → ℝ} {T κ : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hh : IsTacklindFunction h)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = κ * Δ (u t) x)
    (hgrowth : HasTacklindGrowthOn u T h)
    (hinit : ∀ x, u 0 x = 0) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = 0 := by
  let v : ℝ → EuclideanSpace ℝ ι → ℝ := fun s x ↦ u (s / κ) x
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 (κ * T) ×ˢ univ) := by
    have hmap : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦ (p.1 / κ, p.2) :=
      Continuous.prodMk (continuous_fst.div_const κ) continuous_snd
    exact hcont.comp hmap.continuousOn fun p hp ↦
      ⟨⟨div_nonneg hp.1.1 hκ.le, (div_le_iff₀ hκ).mpr (by linarith [hp.1.2])⟩, mem_univ _⟩
  have hv_cd : ∀ ⦃s⦄, s ∈ Ioo 0 (κ * T) → ∀ x, ContDiffAt ℝ 2 (v s) x := fun s hs x ↦
    hcd ⟨div_pos hs.1 hκ, (div_lt_iff₀ hκ).mpr (by linarith [hs.2])⟩ x
  have hv_diff : ∀ ⦃s⦄, s ∈ Ioo 0 (κ * T) → ∀ x, DifferentiableAt ℝ (fun τ ↦ v τ x) s :=
    fun s hs x ↦ by
      have hs' : s / κ ∈ Ioo 0 T := ⟨div_pos hs.1 hκ, (div_lt_iff₀ hκ).mpr (by linarith [hs.2])⟩
      exact DifferentiableAt.comp (g := fun τ ↦ u τ x) (f := fun τ ↦ τ / κ) s
        (hdiff hs' x) (by fun_prop)
  have hv_pde : ∀ ⦃s⦄, s ∈ Ioo 0 (κ * T) → ∀ x, deriv (fun τ ↦ v τ x) s = Δ (v s) x := by
    intro s hs x
    have hs' : s / κ ∈ Ioo 0 T := ⟨div_pos hs.1 hκ, (div_lt_iff₀ hκ).mpr (by linarith [hs.2])⟩
    have hd1 : deriv (fun τ ↦ v τ x) s = deriv (fun τ ↦ u τ x) (s / κ) * (1 / κ) := by
      have hcomp := (hdiff hs' x).hasDerivAt.comp s ((hasDerivAt_id s).div_const κ)
      simpa [v, Function.comp_def] using hcomp.deriv
    rw [hd1, hpde hs' x]
    simp only [v]
    field_simp [hκ.ne']
  have hv_growth : HasTacklindGrowthOn v (κ * T) h := by
    obtain ⟨B, hB, hub⟩ := hgrowth
    refine ⟨B, hB, fun s hs x ↦ hub ⟨div_nonneg hs.1 hκ.le,
      (div_le_iff₀ hκ).mpr (by linarith [hs.2])⟩ x⟩
  have hv_init : ∀ x, v 0 x = 0 := fun x ↦ by simp [v, hinit x]
  have hv0 := eq_zero_of_hasTacklindGrowthOn_unit hh hv_cont hv_cd hv_diff hv_pde hv_growth hv_init
  intro t ht x
  have ht' : κ * t ∈ Icc 0 (κ * T) :=
    ⟨mul_nonneg hκ.le ht.1, mul_le_mul_of_nonneg_left ht.2 hκ.le⟩
  have hres := hv0 ht' x
  simpa [v, mul_div_cancel_left₀ t hκ.ne'] using hres

/-- **Täcklind uniqueness theorem (`u = v` comparison form).** Two classical solutions of
`∂ₜ u = κ Δ u` (`κ > 0`) on `(0, T) × EuclideanSpace ℝ ι`, continuous on
`[0, T] × EuclideanSpace ℝ ι`, belonging to the Täcklind growth class
`HasTacklindGrowthOn · T h` and agreeing at `t = 0`, coincide everywhere on
`[0, T] × EuclideanSpace ℝ ι`. -/
theorem eq_of_hasTacklindGrowthOn {ι : Type*} [Fintype ι]
    {u v : ℝ → EuclideanSpace ℝ ι → ℝ} {T κ : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hh : IsTacklindFunction h)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hupde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = κ * Δ (u t) x)
    (hvpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ v s x) t = κ * Δ (v t) x)
    (hugrowth : HasTacklindGrowthOn u T h)
    (hvgrowth : HasTacklindGrowthOn v T h)
    (hinit : ∀ x, u 0 x = v 0 x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = v t x := by
  have hdiff0 := eq_zero_of_hasTacklindGrowthOn (u := u - v) hκ hh
    (hucont.sub hvcont)
    (fun t ht x ↦ (hucd ht x).sub (hvcd ht x))
    (fun t ht x ↦ (hudiff ht x).fun_sub (hvdiff ht x))
    (fun t ht x ↦ by
      have hd1 : deriv (fun s ↦ (u - v) s x) t =
          deriv (fun s ↦ u s x) t - deriv (fun s ↦ v s x) t := by
        change deriv (fun s ↦ u s x - v s x) t = _
        exact ((hudiff ht x).hasDerivAt.sub (hvdiff ht x).hasDerivAt).deriv
      have hlap1 : Δ ((u - v) t) x = Δ (u t) x - Δ (v t) x :=
        (hucd ht x).laplacian_sub (hvcd ht x)
      simp only [Pi.sub_apply] at hd1 hlap1 ⊢
      rw [hd1, hlap1, hupde ht x, hvpde ht x]
      ring)
    (hugrowth.sub hvgrowth)
    (fun x ↦ sub_eq_zero.mpr (hinit x))
  intro t ht x
  exact sub_eq_zero.mp (hdiff0 ht x)

/-- One-dimensional Täcklind spatial growth on `[0, T] × ℝ`: there exists `B ≥ 0` such that
`|u t x| ≤ B * exp (|x| * h |x|)` for all `t ∈ [0, T]` and `x ∈ ℝ`. -/
def HasTacklindGrowthOnReal (u : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) : Prop :=
  ∃ B, 0 ≤ B ∧ ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ B * Real.exp (|x| * h |x|)

/-- Definitional unfolding of `HasTacklindGrowthOnReal`. -/
theorem hasTacklindGrowthOnReal_def (u : ℝ → ℝ → ℝ) (T : ℝ) (h : ℝ → ℝ) :
    HasTacklindGrowthOnReal u T h =
      (∃ B, 0 ≤ B ∧ ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ B * Real.exp (|x| * h |x|)) := by
  rw [HasTacklindGrowthOnReal]

/-- Definitional characterization of `HasTacklindGrowthOnReal`. -/
@[simp, grind =]
theorem hasTacklindGrowthOnReal_iff {u : ℝ → ℝ → ℝ} {T : ℝ} {h : ℝ → ℝ} :
    HasTacklindGrowthOnReal u T h ↔
      ∃ B, 0 ≤ B ∧ ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ B * Real.exp (|x| * h |x|) := by
  rw [hasTacklindGrowthOnReal_def]

private def liftRealToFin1 (u : ℝ → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  u t (x 0)

private def fin1ProjCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)

private theorem norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x 0)]

private theorem laplacian_liftRealToFin1 {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hfcd : ContDiffAt ℝ 2 f (x 0)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y 0)) x = deriv (deriv f) (x 0) := by
  rw [TauCeti.PDE.laplacian_eq_sum_fderiv_fderiv_single, Finset.univ_unique, Finset.sum_singleton]
  have hp : ∀ y : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) fin1ProjCLM y := fun y ↦
    fin1ProjCLM.hasFDerivAt
  have h1 : ∀ y : EuclideanSpace ℝ (Fin 1),
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) y
        (EuclideanSpace.single default 1) = deriv f (y 0) := by
    intro y
    by_cases hdy : DifferentiableAt ℝ f (y 0)
    · have hcomp := hdy.hasDerivAt.comp_hasFDerivAt y (hp y)
      change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) _ y at hcomp
      rw [hcomp.fderiv]
      simp [fin1ProjCLM]
    · have hnd : ¬ DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) y := by
        intro hdiff
        have hfd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0))
            (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) y)
            (y + (0 : ℝ) • EuclideanSpace.single default 1) := by
          simpa using hdiff.hasFDerivAt
        have hline : HasDerivAt
            (fun s : ℝ ↦ y + s • EuclideanSpace.single default 1)
            (EuclideanSpace.single default 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single default 1)).const_add y
        have hcomp := hfd0.comp_hasDerivAt 0 hline
        have heq :
            (fun s : ℝ ↦ f (fin1ProjCLM (y + s • EuclideanSpace.single default 1))) =
              fun s ↦ f (y 0 + s) := by
          ext s; simp [fin1ProjCLM]
        change HasDerivAt (fun s : ℝ ↦ f (fin1ProjCLM (y + s • EuclideanSpace.single default 1)))
          _ 0 at hcomp
        rw [heq] at hcomp
        have hshift : DifferentiableAt ℝ (fun u ↦ u - y 0) (y 0) := by fun_prop
        have hcomp0 : DifferentiableAt ℝ (fun s ↦ f (y 0 + s)) (y 0 - y 0) := by
          simpa [sub_self] using hcomp.differentiableAt
        have hcomp2 := DifferentiableAt.comp (g := fun s ↦ f (y 0 + s)) (f := fun u ↦ u - y 0)
          (y 0) hcomp0 hshift
        dsimp only [Function.comp_def] at hcomp2
        have hfeq : (fun u ↦ f (y 0 + (u - y 0))) = f := funext fun u ↦ by simp
        rw [hfeq] at hcomp2
        exact hdy hcomp2
      rw [fderiv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hdy]
      simp
  have hcd2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)) x :=
    hfcd.comp x fin1ProjCLM.contDiff.contDiffAt
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0))) x :=
    (hcd2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hfd0 : HasFDerivAt (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0)))
      (fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0))) x)
      (x + (0 : ℝ) • EuclideanSpace.single default 1) := by
    simpa using hdiff1.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single default 1)
      (EuclideanSpace.single default 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single default 1)).const_add x
  have hl := hfd0.comp_hasDerivAt 0 hline
  have h2 : fderiv ℝ (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0))) x
      (EuclideanSpace.single default 1) (EuclideanSpace.single default 1) =
      deriv (fun s : ℝ ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0))
          (x + s • EuclideanSpace.single default 1) (EuclideanSpace.single default 1)) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single default 1)).hasFDerivAt.comp_hasDerivAt 0
      hl).deriv.symm
  have hev : (fun s : ℝ ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ f (z 0))
      (x + s • EuclideanSpace.single default 1) (EuclideanSpace.single default 1)) =
      fun s : ℝ ↦ deriv f (x 0 + s) := by
    ext s
    rw [h1]
    simp
  rw [h2, hev]
  have hdf_cd : ContDiffAt ℝ 1 (fun z : ℝ ↦ fderiv ℝ f z (1 : ℝ)) (x 0) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp (x 0)
      (hfcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hdf_eq : (fun z : ℝ ↦ fderiv ℝ f z (1 : ℝ)) = deriv f := by
    ext z
    by_cases hdz : DifferentiableAt ℝ f z
    · rw [hdz.hasDerivAt.hasFDerivAt.fderiv]
      simp
    · rw [fderiv_zero_of_not_differentiableAt hdz, deriv_zero_of_not_differentiableAt hdz]
      simp
  rw [hdf_eq] at hdf_cd
  have hdf_diff : DifferentiableAt ℝ (deriv f) (x 0) := hdf_cd.differentiableAt one_ne_zero
  have hshift : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
  have hcomp := (by simpa using hdf_diff.hasDerivAt : HasDerivAt (deriv f) (deriv (deriv f) (x 0))
    (x 0 + 0)).comp (0 : ℝ) hshift
  simpa [Function.comp_def] using hcomp.deriv

/-- **One-dimensional Täcklind uniqueness theorem (`u = 0` form).** Any classical solution of
`∂ₜ u = κ ∂ₓ² u` (`κ > 0`) on `(0, T) × ℝ`, continuous on `[0, T] × ℝ`, satisfying
`HasTacklindGrowthOnReal u T h` and `u 0 = 0`, vanishes identically on `[0, T] × ℝ`. -/
theorem eq_zero_of_hasTacklindGrowthOnReal {u : ℝ → ℝ → ℝ} {T κ : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hh : IsTacklindFunction h)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = κ * deriv (deriv (u t)) x)
    (hgrowth : HasTacklindGrowthOnReal u T h)
    (hinit : ∀ x, u 0 x = 0) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = 0 := by
  have hproj : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (p.1, p.2 0) :=
    Continuous.prodMk continuous_fst (fin1ProjCLM.continuous.comp continuous_snd)
  have hlift := eq_zero_of_hasTacklindGrowthOn (u := liftRealToFin1 u) hκ hh
    (hcont.comp hproj.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    (fun t ht x ↦ (hcd ht (x 0)).comp x fin1ProjCLM.contDiff.contDiffAt)
    (fun t ht x ↦ hdiff ht (x 0))
    (fun t ht x ↦ by
      change deriv (fun s ↦ u s (x 0)) t = κ * Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ u t (y 0)) x
      rw [laplacian_liftRealToFin1 (hcd ht (x 0)), hpde ht (x 0)])
    (by
      obtain ⟨B, hB, hub⟩ := hgrowth
      refine ⟨B, hB, fun t ht x ↦ ?_⟩
      simp only [liftRealToFin1, norm_fin1_eq_abs]
      exact hub ht (x 0))
    (fun x ↦ hinit (x 0))
  intro t ht x
  have hx : (EuclideanSpace.single (0 : Fin 1) x) 0 = x := by simp
  simpa [liftRealToFin1, hx] using hlift ht (EuclideanSpace.single 0 x)

/-- **One-dimensional Täcklind uniqueness theorem (`u = v` comparison form).** Two classical
solutions of `∂ₜ u = κ ∂ₓ² u` (`κ > 0`) on `(0, T) × ℝ`, continuous on `[0, T] × ℝ`, satisfying
`HasTacklindGrowthOnReal · T h` and agreeing at `t = 0`, coincide everywhere on `[0, T] × ℝ`. -/
theorem eq_of_hasTacklindGrowthOnReal {u v : ℝ → ℝ → ℝ} {T κ : ℝ} {h : ℝ → ℝ}
    (hκ : 0 < κ) (hh : IsTacklindFunction h)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hupde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ u s x) t = κ * deriv (deriv (u t)) x)
    (hvpde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ v s x) t = κ * deriv (deriv (v t)) x)
    (hugrowth : HasTacklindGrowthOnReal u T h)
    (hvgrowth : HasTacklindGrowthOnReal v T h)
    (hinit : ∀ x, u 0 x = v 0 x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x = v t x := by
  have hproj : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (p.1, p.2 0) :=
    Continuous.prodMk continuous_fst (fin1ProjCLM.continuous.comp continuous_snd)
  have hlift := eq_of_hasTacklindGrowthOn (u := liftRealToFin1 u) (v := liftRealToFin1 v) hκ hh
    (hucont.comp hproj.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    (hvcont.comp hproj.continuousOn fun p hp ↦ ⟨hp.1, mem_univ _⟩)
    (fun t ht x ↦ (hucd ht (x 0)).comp x fin1ProjCLM.contDiff.contDiffAt)
    (fun t ht x ↦ (hvcd ht (x 0)).comp x fin1ProjCLM.contDiff.contDiffAt)
    (fun t ht x ↦ hudiff ht (x 0))
    (fun t ht x ↦ hvdiff ht (x 0))
    (fun t ht x ↦ by
      change deriv (fun s ↦ u s (x 0)) t = κ * Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ u t (y 0)) x
      rw [laplacian_liftRealToFin1 (hucd ht (x 0)), hupde ht (x 0)])
    (fun t ht x ↦ by
      change deriv (fun s ↦ v s (x 0)) t = κ * Δ (fun y : EuclideanSpace ℝ (Fin 1) ↦ v t (y 0)) x
      rw [laplacian_liftRealToFin1 (hvcd ht (x 0)), hvpde ht (x 0)])
    (by
      obtain ⟨B, hB, hub⟩ := hugrowth
      refine ⟨B, hB, fun t ht x ↦ ?_⟩
      simp only [liftRealToFin1, norm_fin1_eq_abs]
      exact hub ht (x 0))
    (by
      obtain ⟨B, hB, hub⟩ := hvgrowth
      refine ⟨B, hB, fun t ht x ↦ ?_⟩
      simp only [liftRealToFin1, norm_fin1_eq_abs]
      exact hub ht (x 0))
    (fun x ↦ hinit (x 0))
  intro t ht x
  have hx : (EuclideanSpace.single (0 : Fin 1) x) 0 = x := by simp
  simpa [liftRealToFin1, hx] using hlift ht (EuclideanSpace.single 0 x)

end MainTheorems

end CubeBarrier

end ParabolicPDE

end
