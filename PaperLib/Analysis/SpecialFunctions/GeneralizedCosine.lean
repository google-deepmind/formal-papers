module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized Power-Potential Cosine and Quarter-Period

This module develops the generalized power-potential cosine function $C_n(u)$ (hyperelliptic or
Ateb cosine) and its quarter-period $K_n$ for positive integers $n \ge 1$, parametrizing the unit
energy level curve $v^2 + c^{2n} = 1$ and solving the Hamiltonian initial-value problem
$C_n'' + n C_n^{2n - 1} = 0$, $C_n(0) = 1$, $C_n'(0) = 0$.

Starting from the quarter-period integral $K_n = \int_0^1 (1 - s^{2n})^{-1/2}\,ds$, we establish
interval integrability on $[-1, 1]$, the Euler Beta evaluation
$K_n = \mathrm{B}\bigl(\frac{1}{2n}, \frac{1}{2}\bigr) / (2n)$, positivity, and the classical
specializations $K_1 = \pi / 2$ and $K_2 = \varpi / 2$ (half of Gauss's lemniscate constant).
We then define the inverse power-cosine $\mathrm{arccos}_n(z) = \int_z^1 (1 - s^{2n})^{-1/2}\,ds$
on $[-1, 1]$, prove its reflection symmetry, continuity, strict antitonicity, bijection onto
$[0, 2K_n]$, interior derivative, and equality with $\arccos$ at $n = 1$.

Inverting $\mathrm{arccos}_n$ on $[0, 2K_n]$ and extending globally by the continuous periodic
triangle fold $u \mapsto (2K_n / \pi) \arccos(\cos(\pi u / (2K_n)))$ defines $C_n : \mathbb{R} \to
[-1, 1]$. We prove evenness, $2K_n$-antiperiodicity, $4K_n$-periodicity, minimality of the
primitive period $4K_n$, global $C^2$ regularity, the first-order invariant
$(C_n')^2 + C_n^{2n} = 1$, the second-order differential equation $C_n'' + n C_n^{2n - 1} = 0$,
the specializations $C_1(u) = \cos(u)$ and $C_2(u) = \mathrm{cn}(\sqrt{2}\,u; 1 / \sqrt{2})$,
phase-plane coordinate reconstruction on $v^2 + c^{2n} = 1$, and exact solution of the scaled
nonlinear oscillator $\dot{x} = v / m$, $\dot{v} = -n x^{2n - 1}$ via `ODE_solution_unique_univ`.

## Main declarations

* `Real.powerCosQuarterPeriod`, `Real.powerCosQuarterPeriod_def`,
  `Real.intervalIntegrable_one_sub_pow_two_mul_rpow`, `Real.powerCosQuarterPeriod_eq_beta`,
  `Real.powerCosQuarterPeriod_pos`, `Real.powerCosQuarterPeriod_one`,
  `Real.powerCosQuarterPeriod_two`: generalized quarter-period $K_n$, integrability, Beta form,
  positivity, and circular / lemniscate specializations.
* `Real.powerArcCos`, `Real.powerArcCos_def`, `Real.powerArcCos_one`, `Real.powerArcCos_zero`,
  `Real.powerArcCos_neg_one`, `Real.powerArcCos_neg`, `Real.continuousOn_powerArcCos`,
  `Real.strictAntiOn_powerArcCos`, `Real.bijOn_powerArcCos`, `Real.hasDerivAt_powerArcCos`,
  `Real.powerArcCos_one_eq_arccos`: inverse power-cosine on $[-1, 1]$.
* `Real.powerCos`, `Real.powerCos_def`, `Real.continuous_powerCos`, `Real.abs_powerCos_le_one`,
  `Real.powerArcCos_powerCos`, `Real.powerCos_powerArcCos`, `Real.powerCos_neg`,
  `Real.powerCos_antiperiodic`, `Real.powerCos_periodic`, `Real.powerCos_zero`,
  `Real.powerCos_quarterPeriod`, `Real.powerCos_two_mul_quarterPeriod`,
  `Real.isLeast_powerCos_period`: global power-potential cosine, periodicity, and inverse laws.
* `Real.hasDerivAt_powerCos_of_mem_Ioo`, `Real.hasDerivAt_powerCos`,
  `Real.continuous_deriv_powerCos`, `Real.deriv_powerCos_zero`, `Real.deriv_powerCos_neg`,
  `Real.deriv_powerCos_antiperiodic`, `Real.deriv_powerCos_periodic`,
  `Real.deriv_powerCos_sq_add_powerCos_pow`, `Real.hasDerivAt_deriv_powerCos`,
  `Real.contDiff_two_powerCos`: global $C^2$ regularity, first-order invariant, and ODE.
* `Real.powerCos_one_eq_cos`, `Real.powerCos_two_eq_jacobiCn`, `Real.exists_powerCos_deriv_eq`,
  `Real.eq_scaled_powerCos_of_ode`: trigonometric and elliptic specializations, phase-plane
  reconstruction, and scaled Hamiltonian oscillator representation.

## References

* A. M. Escobar-Ruiz, R. Azuaje, *Nonlinear Lissajous orbits and particular superintegrability*,
  arXiv:2606.25145 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Real

/-! ### Private calculus and elementary power helpers -/

/-- If `F` is continuous on `ℝ`, has derivative `g t` for every `t` with `0 < |t - x₀| < δ`,
and `g` is continuous at `x₀`, then `F` has derivative `g x₀` at `x₀`. -/
private lemma hasDerivAt_of_continuousAt_deriv {F g : ℝ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hF : Continuous F)
    (hderiv : ∀ t, 0 < |t - x₀| → |t - x₀| < δ → HasDerivAt F (g t) t)
    (hg : ContinuousAt g x₀) :
    HasDerivAt F (g x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hg ε hε
  refine ⟨min δ η, lt_min hδ hη_pos, fun t ht hdist ↦ ?_⟩
  rw [mem_compl_singleton_iff] at ht
  rw [Real.dist_eq] at hdist ⊢
  have hdist_δ : |t - x₀| < δ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_η : |t - x₀| < η := lt_of_lt_of_le hdist (min_le_right _ _)
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F g hlt hF.continuousOn
      (fun y hy ↦ hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.2.ne)) (by
        rw [abs_of_neg (sub_neg.mpr hy.2)]
        rw [abs_of_neg (sub_neg.mpr hlt)] at hdist_δ
        linarith [hy.1]))
    have hslope' : slope F x₀ t = g c := by
      rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub, hslope]
    rw [hslope']
    have hc_dist : dist c x₀ < η := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      rw [abs_of_neg (sub_neg.mpr hlt)] at hdist_η
      linarith [hc.1]
    simpa [Real.dist_eq] using hη hc_dist
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F g hgt hF.continuousOn
      (fun y hy ↦ hderiv y (abs_pos.mpr (sub_ne_zero.mpr hy.1.ne')) (by
        rw [abs_of_pos (sub_pos.mpr hy.1)]
        rw [abs_of_pos (sub_pos.mpr hgt)] at hdist_δ
        linarith [hy.2]))
    rw [slope_def_field, ← hslope]
    have hc_dist : dist c x₀ < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at hdist_η
      linarith [hc.2]
    simpa [Real.dist_eq] using hη hc_dist

private lemma pow_two_mul_eq_abs {n : ℕ} (s : ℝ) : s ^ (2 * n) = |s| ^ (2 * n) := by
  rw [pow_mul, pow_mul, sq_abs]

private lemma abs_le_of_pow_two_mul_le {n : ℕ} (hn : 1 ≤ n) {s A : ℝ} (hA : 0 ≤ A)
    (hs : s ^ (2 * n) ≤ A ^ (2 * n)) : |s| ≤ A := by
  by_contra hgt
  push Not at hgt
  have hlt : A ^ (2 * n) < |s| ^ (2 * n) :=
    pow_lt_pow_left₀ hgt hA (Nat.mul_pos two_pos hn).ne'
  rw [← pow_two_mul_eq_abs] at hlt
  linarith

private lemma abs_lt_one_of_pow_two_mul_lt_one {n : ℕ} {s : ℝ}
    (hs : s ^ (2 * n) < 1) : |s| < 1 := by
  by_contra hge
  push Not at hge
  have hle : (1 : ℝ) ^ (2 * n) ≤ |s| ^ (2 * n) :=
    pow_le_pow_left₀ zero_le_one hge (2 * n)
  rw [one_pow, ← pow_two_mul_eq_abs] at hle
  linarith

private lemma pow_two_mul_lt_one_of_abs_lt_one {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : |s| < 1) :
    s ^ (2 * n) < 1 := by
  rw [pow_two_mul_eq_abs]
  calc |s| ^ (2 * n) < 1 ^ (2 * n) :=
        pow_lt_pow_left₀ hs (abs_nonneg s) (Nat.mul_pos two_pos hn).ne'
    _ = 1 := one_pow _

private lemma pow_two_mul_le_one_of_abs_le_one {n : ℕ} {s : ℝ} (hs : |s| ≤ 1) :
    s ^ (2 * n) ≤ 1 := by
  rw [pow_two_mul_eq_abs]
  calc |s| ^ (2 * n) ≤ 1 ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg s) hs _
    _ = 1 := one_pow _

/-! ### Quarter-period `K_n` and integrability -/

/-- The generalized power-potential quarter-period
$K_n = \int_0^1 (1 - s^{2n})^{-1/2}\,ds$ for $n \in \mathbb{N}$. -/
def powerCosQuarterPeriod (n : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)

/-- Definitional unfolding of `Real.powerCosQuarterPeriod`. -/
theorem powerCosQuarterPeriod_def (n : ℕ) :
    powerCosQuarterPeriod n = ∫ s in (0 : ℝ)..1, (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ) := by
  rw [powerCosQuarterPeriod]

/-- For every integer $n \ge 1$, the integrand $(1 - s^{2n})^{-1/2}$ is interval-integrable
on $[-1, 1]$. -/
theorem intervalIntegrable_one_sub_pow_two_mul_rpow {n : ℕ} (hn : 1 ≤ n) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ))
      MeasureTheory.volume (-1) 1 := by
  have hp0 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hb0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hraw := TauCeti.intervalIntegrable_one_sub_rpow_rpow hp0 hb0
  have hfun : (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) =
      fun t : ℝ ↦ (1 - t ^ (2 * (n : ℝ))) ^ ((1 / 2 : ℝ) - 1) := by
    ext s
    rw [← Real.rpow_natCast s (2 * n)]
    push_cast
    norm_num
  have h01 : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) volume 0 1 := by
    rw [hfun]
    exact hraw
  have hm10 : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) volume (-1) 0 := by
    have h := (h01.comp_sub_left 0).symm
    have hsub : (fun s : ℝ ↦ (1 - (0 - s) ^ (2 * n)) ^ (-1 / 2 : ℝ)) =
        fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ) := by
      ext s
      simp only [zero_sub, (even_two_mul n).neg_pow]
    have h1 : IntervalIntegrable (fun s : ℝ ↦ (1 - (0 - s) ^ (2 * n)) ^ (-1 / 2 : ℝ))
        volume (0 - 1) (0 - 0) := h
    rw [hsub, zero_sub, sub_zero] at h1
    exact h1
  exact hm10.trans h01

/-- Euler Beta evaluation of the generalized quarter-period: for $n \ge 1$,
$K_n = \mathrm{B}\bigl(\frac{1}{2n}, \frac{1}{2}\bigr) / (2n)$. -/
theorem powerCosQuarterPeriod_eq_beta {n : ℕ} (hn : 1 ≤ n) :
    powerCosQuarterPeriod n = ProbabilityTheory.beta (1 / (2 * (n : ℝ))) (1 / 2) / (2 * n) := by
  have hp0 : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hb0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hbeta := TauCeti.integral_one_sub_rpow_rpow hp0 hb0
  rw [powerCosQuarterPeriod_def]
  have heq : (∫ s in (0 : ℝ)..1, (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) =
      ∫ t in (0 : ℝ)..1, (1 - t ^ (2 * (n : ℝ))) ^ ((1 / 2 : ℝ) - 1) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← Real.rpow_natCast s (2 * n)]
    push_cast
    norm_num
  rw [heq, hbeta, ← one_div]

/-- For every integer $n \ge 1$, the quarter-period $K_n$ is strictly positive. -/
theorem powerCosQuarterPeriod_pos {n : ℕ} (hn : 1 ≤ n) : 0 < powerCosQuarterPeriod n := by
  rw [powerCosQuarterPeriod_eq_beta hn]
  exact div_pos (ProbabilityTheory.beta_pos (by positivity) (by norm_num)) (by positivity)

/-- Classical trigonometric specialization: $K_1 = \pi / 2$. -/
@[simp, grind =]
theorem powerCosQuarterPeriod_one : powerCosQuarterPeriod 1 = π / 2 := by
  rw [powerCosQuarterPeriod_eq_beta (le_refl 1)]
  norm_num
  rw [ProbabilityTheory.beta]
  norm_num
  rw [Real.Gamma_one_half_eq, Real.mul_self_sqrt pi_pos.le]

/-- Lemniscate specialization: $K_2 = \varpi / 2$, half of Gauss's lemniscate constant. -/
@[simp, grind =]
theorem powerCosQuarterPeriod_two :
    powerCosQuarterPeriod 2 = TauCeti.Real.lemniscateConstant / 2 := by
  rw [powerCosQuarterPeriod_def, TauCeti.Real.lemniscateConstant_def]
  norm_num

/-! ### The inverse power-cosine `powerArcCos` -/

/-- The inverse power-potential cosine $\mathrm{arccos}_n(z) = \int_z^1 (1 - s^{2n})^{-1/2}\,ds$
for $n \in \mathbb{N}$ and $z \in \mathbb{R}$. -/
def powerArcCos (n : ℕ) (z : ℝ) : ℝ :=
  ∫ s in z..1, (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)

/-- Definitional unfolding of `Real.powerArcCos`. -/
theorem powerArcCos_def (n : ℕ) (z : ℝ) :
    powerArcCos n z = ∫ s in z..1, (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ) := by
  rw [powerArcCos]

/-- Endpoint value at $z = 1$: $\mathrm{arccos}_n(1) = 0$. -/
@[simp, grind =]
theorem powerArcCos_one (n : ℕ) : powerArcCos n 1 = 0 := by
  rw [powerArcCos_def, intervalIntegral.integral_same]

/-- Midpoint value at $z = 0$: $\mathrm{arccos}_n(0) = K_n$. -/
@[simp, grind =]
theorem powerArcCos_zero (n : ℕ) : powerArcCos n 0 = powerCosQuarterPeriod n := by
  rw [powerArcCos_def, powerCosQuarterPeriod_def]

/-- Endpoint value at $z = -1$: for $n \ge 1$, $\mathrm{arccos}_n(-1) = 2 K_n$. -/
theorem powerArcCos_neg_one {n : ℕ} (hn : 1 ≤ n) :
    powerArcCos n (-1) = 2 * powerCosQuarterPeriod n := by
  have hI := intervalIntegrable_one_sub_pow_two_mul_rpow hn
  have h01 : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) volume 0 1 :=
    hI.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num) right_mem_uIcc)
  have hm10 : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) volume (-1) 0 :=
    hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le (by norm_num)]; norm_num))
  rw [powerArcCos_def, ← intervalIntegral.integral_add_adjacent_intervals hm10 h01]
  have hsym : (∫ s in (-1 : ℝ)..0, (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) =
      ∫ s in (0 : ℝ)..1, (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ))
    simp only [neg_zero, (even_two_mul n).neg_pow] at h
    exact h.symm
  rw [hsym, ← powerCosQuarterPeriod_def]
  ring

/-- Reflection identity on $[-1, 1]$: for $n \ge 1$ and $z \in [-1, 1]$,
$\mathrm{arccos}_n(-z) = 2 K_n - \mathrm{arccos}_n(z)$. -/
theorem powerArcCos_neg {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    powerArcCos n (-z) = 2 * powerCosQuarterPeriod n - powerArcCos n z := by
  have hI := intervalIntegrable_one_sub_pow_two_mul_rpow hn
  have hnz : (-z) ∈ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le (by norm_num)]
    exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) volume (-1) (-z) :=
    hI.mono_set (uIcc_subset_uIcc left_mem_uIcc hnz)
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) volume (-z) 1 :=
    hI.mono_set (uIcc_subset_uIcc hnz right_mem_uIcc)
  have hsym : powerArcCos n z = ∫ s in (-1 : ℝ)..(-z), (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ) := by
    rw [powerArcCos_def]
    have h := intervalIntegral.integral_comp_neg (a := z) (b := 1)
      (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ))
    simp only [(even_two_mul n).neg_pow] at h
    exact h
  have hsum : powerArcCos n z + powerArcCos n (-z) = 2 * powerCosQuarterPeriod n := by
    rw [hsym, powerArcCos_def, intervalIntegral.integral_add_adjacent_intervals h1 h2,
      ← powerArcCos_def, powerArcCos_neg_one hn]
  linarith

/-- For every integer $n \ge 1$, $\mathrm{arccos}_n$ is continuous on $[-1, 1]$. -/
theorem continuousOn_powerArcCos {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (powerArcCos n) (Icc (-1) 1) := by
  have hI := intervalIntegrable_one_sub_pow_two_mul_rpow hn
  have hcont := (intervalIntegral.continuousOn_primitive_interval' hI right_mem_uIcc).neg
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hcont
  refine hcont.congr fun z _ ↦ ?_
  rw [Pi.neg_apply, intervalIntegral.integral_symm, ← powerArcCos_def, neg_neg]

/-- For every integer $n \ge 1$ and $z \in (-1, 1)$, $\mathrm{arccos}_n$ is differentiable at $z$
with derivative $-(1 - z^{2n})^{-1/2}$. -/
theorem hasDerivAt_powerArcCos {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (powerArcCos n) (-((1 - z ^ (2 * n)) ^ (-1 / 2 : ℝ))) z := by
  have hI := intervalIntegrable_one_sub_pow_two_mul_rpow hn
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) volume z 1 :=
    hI.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (by norm_num)]; exact Ioo_subset_Icc_self hz) right_mem_uIcc)
  have hcontOn : ContinuousOn (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) (Ioo (-1) 1) := by
    refine (continuousOn_const.sub (continuousOn_id.pow (2 * n))).rpow_const fun s hs ↦ Or.inl ?_
    exact sub_ne_zero.mpr (pow_two_mul_lt_one_of_abs_lt_one hn (abs_lt.mpr hs)).ne'
  have hcontAt : ContinuousAt (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) z :=
    hcontOn.continuousAt (Ioo_mem_nhds hz.1 hz.2)
  have hmeas : StronglyMeasurableAtFilter
      (fun s : ℝ ↦ (1 - s ^ (2 * n)) ^ (-1 / 2 : ℝ)) (𝓝 z) volume :=
    hcontOn.stronglyMeasurableAtFilter isOpen_Ioo z hz
  have hderiv := intervalIntegral.integral_hasDerivAt_left hint hmeas hcontAt
  simpa only [← powerArcCos_def] using hderiv

/-- For every integer $n \ge 1$, $\mathrm{arccos}_n$ is strictly decreasing on $[-1, 1]$. -/
theorem strictAntiOn_powerArcCos {n : ℕ} (hn : 1 ≤ n) :
    StrictAntiOn (powerArcCos n) (Icc (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (-1) 1) (continuousOn_powerArcCos hn) fun z hz ↦ ?_
  rw [interior_Icc] at hz
  rw [(hasDerivAt_powerArcCos hn hz).deriv, neg_lt_zero]
  have hsub : 0 < 1 - z ^ (2 * n) :=
    sub_pos.mpr (pow_two_mul_lt_one_of_abs_lt_one hn (abs_lt.mpr hz))
  exact rpow_pos_of_pos hsub _

/-- For every integer $n \ge 1$, $\mathrm{arccos}_n$ maps $[-1, 1]$ bijectively onto
$[0, 2 K_n]$. -/
theorem bijOn_powerArcCos {n : ℕ} (hn : 1 ≤ n) :
    BijOn (powerArcCos n) (Icc (-1) 1) (Icc 0 (2 * powerCosQuarterPeriod n)) := by
  refine ⟨fun z hz ↦ ?_, (strictAntiOn_powerArcCos hn).injOn, fun u hu ↦ ?_⟩
  · constructor
    · rw [← powerArcCos_one n]
      exact (strictAntiOn_powerArcCos hn).antitoneOn hz (by norm_num) hz.2
    · rw [← powerArcCos_neg_one hn]
      exact (strictAntiOn_powerArcCos hn).antitoneOn (by norm_num) hz hz.1
  · have hu' : u ∈ Icc (powerArcCos n 1) (powerArcCos n (-1)) := by
      rwa [powerArcCos_one, powerArcCos_neg_one hn]
    exact intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) (continuousOn_powerArcCos hn) hu'

/-- At $n = 1$, $\mathrm{arccos}_1$ coincides with $\arccos$ on $[-1, 1]$. -/
theorem powerArcCos_one_eq_arccos {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    powerArcCos 1 z = arccos z := by
  rcases eq_or_lt_of_le hz.1 with rfl | hgt
  · rw [powerArcCos_neg_one (le_refl 1), powerCosQuarterPeriod_one, arccos_neg_one]
    ring
  rcases eq_or_lt_of_le hz.2 with rfl | hlt
  · rw [powerArcCos_one, arccos_one]
  have hdiff : ∀ t ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun s ↦ powerArcCos 1 s - arccos s) 0 t := by
    intro t ht
    have h1 := hasDerivAt_powerArcCos (n := 1) (le_refl 1) ht
    have h2 := hasDerivAt_arccos (x := t) (by linarith [ht.1]) (by linarith [ht.2])
    have hsub : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have heq : (1 - t ^ (2 * 1)) ^ (-1 / 2 : ℝ) = 1 / √(1 - t ^ 2) := by
      rw [mul_one, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg hsub.le, sqrt_eq_rpow,
        ← one_div]
    rw [heq] at h1
    exact (h1.sub h2).congr_deriv (sub_self _)
  have hconst : powerArcCos 1 z - arccos z = powerArcCos 1 0 - arccos 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (-1 : ℝ) 1).isPreconnected
      (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hdiff t ht).deriv) ⟨hgt, hlt⟩ (by norm_num)
  rw [powerArcCos_zero, powerCosQuarterPeriod_one, arccos_zero] at hconst
  linarith

/-! ### Private folding and principal-branch properties for `powerCos` -/

private lemma foldCos_mem_Icc {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    (2 * powerCosQuarterPeriod n / π) * arccos (cos (π * u / (2 * powerCosQuarterPeriod n))) ∈
      Icc 0 (2 * powerCosQuarterPeriod n) := by
  have hpos : 0 < 2 * powerCosQuarterPeriod n / π :=
    div_pos (mul_pos two_pos (powerCosQuarterPeriod_pos hn)) pi_pos
  have hlo : 0 ≤ arccos (cos (π * u / (2 * powerCosQuarterPeriod n))) := arccos_nonneg _
  have hhi : arccos (cos (π * u / (2 * powerCosQuarterPeriod n))) ≤ π := arccos_le_pi _
  refine ⟨mul_nonneg hpos.le hlo, ?_⟩
  calc (2 * powerCosQuarterPeriod n / π) * arccos (cos (π * u / (2 * powerCosQuarterPeriod n)))
      ≤ (2 * powerCosQuarterPeriod n / π) * π := mul_le_mul_of_nonneg_left hhi hpos.le
    _ = 2 * powerCosQuarterPeriod n := div_mul_cancel₀ _ pi_ne_zero

private lemma foldCos_eq_self {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : u ∈ Icc 0 (2 * powerCosQuarterPeriod n)) :
    (2 * powerCosQuarterPeriod n / π) *
        arccos (cos (π * u / (2 * powerCosQuarterPeriod n))) = u := by
  have hK : powerCosQuarterPeriod n ≠ 0 := (powerCosQuarterPeriod_pos hn).ne'
  have hT : 0 < 2 * powerCosQuarterPeriod n := mul_pos two_pos (powerCosQuarterPeriod_pos hn)
  have hlo : 0 ≤ π * u / (2 * powerCosQuarterPeriod n) := by positivity [hu.1, pi_pos.le]
  have hhi : π * u / (2 * powerCosQuarterPeriod n) ≤ π := by
    rw [div_le_iff₀ hT]
    have := mul_le_mul_of_nonneg_left hu.2 pi_pos.le
    linarith
  rw [arccos_cos hlo hhi]
  field_simp [pi_ne_zero, hK]

private lemma foldCos_mem_Ioo_of_sin_ne_zero {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hsin : sin (π * u / (2 * powerCosQuarterPeriod n)) ≠ 0) :
    (2 * powerCosQuarterPeriod n / π) * arccos (cos (π * u / (2 * powerCosQuarterPeriod n))) ∈
      Ioo 0 (2 * powerCosQuarterPeriod n) := by
  have hpos : 0 < 2 * powerCosQuarterPeriod n / π :=
    div_pos (mul_pos two_pos (powerCosQuarterPeriod_pos hn)) pi_pos
  have hsq : cos (π * u / (2 * powerCosQuarterPeriod n)) ^ 2 < 1 := by
    have hpyth := sin_sq_add_cos_sq (π * u / (2 * powerCosQuarterPeriod n))
    have hspos : 0 < sin (π * u / (2 * powerCosQuarterPeriod n)) ^ 2 := sq_pos_of_ne_zero hsin
    linarith
  have habs : |cos (π * u / (2 * powerCosQuarterPeriod n))| < 1 := by
    have hlt : |cos (π * u / (2 * powerCosQuarterPeriod n))| ^ 2 < 1 ^ 2 := by
      simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (cos (π * u / (2 * powerCosQuarterPeriod n)))]
  have hlo : 0 < arccos (cos (π * u / (2 * powerCosQuarterPeriod n))) :=
    arccos_pos.mpr (abs_lt.mp habs).2
  have hhi : arccos (cos (π * u / (2 * powerCosQuarterPeriod n))) < π :=
    arccos_lt_pi.mpr (abs_lt.mp habs).1
  refine ⟨mul_pos hpos hlo, ?_⟩
  calc (2 * powerCosQuarterPeriod n / π) * arccos (cos (π * u / (2 * powerCosQuarterPeriod n)))
      < (2 * powerCosQuarterPeriod n / π) * π := mul_lt_mul_of_pos_left hhi hpos
    _ = 2 * powerCosQuarterPeriod n := div_mul_cancel₀ _ pi_ne_zero

private lemma hasDerivAt_foldCos {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hsin : sin (π * u / (2 * powerCosQuarterPeriod n)) ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦
        (2 * powerCosQuarterPeriod n / π) * arccos (cos (π * t / (2 * powerCosQuarterPeriod n))))
      (if 0 ≤ sin (π * u / (2 * powerCosQuarterPeriod n)) then 1 else -1) u := by
  have hT : 0 < 2 * powerCosQuarterPeriod n := mul_pos two_pos (powerCosQuarterPeriod_pos hn)
  have hsq : cos (π * u / (2 * powerCosQuarterPeriod n)) ^ 2 < 1 := by
    have hpyth := sin_sq_add_cos_sq (π * u / (2 * powerCosQuarterPeriod n))
    have hspos : 0 < sin (π * u / (2 * powerCosQuarterPeriod n)) ^ 2 := sq_pos_of_ne_zero hsin
    linarith
  have habs : |cos (π * u / (2 * powerCosQuarterPeriod n))| < 1 := by
    have hlt : |cos (π * u / (2 * powerCosQuarterPeriod n))| ^ 2 < 1 ^ 2 := by
      simpa [sq_abs] using hsq
    nlinarith [abs_nonneg (cos (π * u / (2 * powerCosQuarterPeriod n)))]
  have hlin : HasDerivAt (fun t : ℝ ↦ π * t / (2 * powerCosQuarterPeriod n))
      (π / (2 * powerCosQuarterPeriod n)) u := by
    simpa [mul_one] using (((hasDerivAt_id u).const_mul π).div_const (2 * powerCosQuarterPeriod n))
  have hcos : HasDerivAt (fun t : ℝ ↦ cos (π * t / (2 * powerCosQuarterPeriod n)))
      (-sin (π * u / (2 * powerCosQuarterPeriod n)) * (π / (2 * powerCosQuarterPeriod n))) u :=
    (hasDerivAt_cos _).comp u hlin
  have harccos : HasDerivAt arccos
      (-(1 / √(1 - cos (π * u / (2 * powerCosQuarterPeriod n)) ^ 2)))
      (cos (π * u / (2 * powerCosQuarterPeriod n))) :=
    hasDerivAt_arccos (x := cos (π * u / (2 * powerCosQuarterPeriod n)))
      (by linarith [(abs_lt.mp habs).1]) (by linarith [(abs_lt.mp habs).2])
  have hcomp := (harccos.comp u hcos).const_mul (2 * powerCosQuarterPeriod n / π)
  refine hcomp.congr_deriv ?_
  have hsqrt : √(1 - cos (π * u / (2 * powerCosQuarterPeriod n)) ^ 2) =
      |sin (π * u / (2 * powerCosQuarterPeriod n))| := by
    have hpyth : 1 - cos (π * u / (2 * powerCosQuarterPeriod n)) ^ 2 =
        sin (π * u / (2 * powerCosQuarterPeriod n)) ^ 2 := by
      linarith [sin_sq_add_cos_sq (π * u / (2 * powerCosQuarterPeriod n))]
    rw [hpyth, sqrt_sq_eq_abs]
  rw [hsqrt]
  have hK : powerCosQuarterPeriod n ≠ 0 := (powerCosQuarterPeriod_pos hn).ne'
  split_ifs with hge
  · have hspos : 0 < sin (π * u / (2 * powerCosQuarterPeriod n)) :=
      lt_of_le_of_ne hge (Ne.symm hsin)
    rw [abs_of_pos hspos]
    field_simp [pi_ne_zero, hK, hspos.ne']
  · have hsneg : sin (π * u / (2 * powerCosQuarterPeriod n)) < 0 := not_le.mp hge
    rw [abs_of_neg hsneg]
    field_simp [pi_ne_zero, hK, hsneg.ne]

private lemma sin_ne_zero_of_abs_sub_lt {n : ℕ} (hn : 1 ≤ n) {x t : ℝ}
    (hsin : sin (π * x / (2 * powerCosQuarterPeriod n)) = 0)
    (hpos : 0 < |t - x|) (hlt : |t - x| < 2 * powerCosQuarterPeriod n) :
    sin (π * t / (2 * powerCosQuarterPeriod n)) ≠ 0 := by
  have hT : 0 < 2 * powerCosQuarterPeriod n := mul_pos two_pos (powerCosQuarterPeriod_pos hn)
  intro hsint
  rw [sin_eq_zero_iff] at hsin hsint
  obtain ⟨k, hk⟩ := hsin
  obtain ⟨m, hm⟩ := hsint
  have hsub : π * (t - x) / (2 * powerCosQuarterPeriod n) = ((m : ℝ) - k) * π := by
    have h1 : π * t / (2 * powerCosQuarterPeriod n) - π * x / (2 * powerCosQuarterPeriod n) =
        ((m : ℝ) - k) * π := by linarith
    linarith [show π * (t - x) / (2 * powerCosQuarterPeriod n) =
      π * t / (2 * powerCosQuarterPeriod n) - π * x / (2 * powerCosQuarterPeriod n) by ring]
  have hmk : |((m : ℝ) - k)| * π < π := by
    have h1 : |π * (t - x) / (2 * powerCosQuarterPeriod n)| = |((m : ℝ) - k)| * π := by
      rw [hsub, abs_mul, abs_of_pos pi_pos]
    rw [← h1, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hT]
    have := mul_lt_mul_of_pos_left hlt pi_pos
    rw [div_lt_iff₀ hT]
    linarith
  have hlt_one : |((m - k : ℤ) : ℝ)| < 1 := by
    push_cast
    nlinarith [pi_pos]
  have hzero : m - k = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ |((m - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  have htx : t - x = 0 := by
    have hm_eq : (m : ℝ) = k := by exact_mod_cast sub_eq_zero.mp hzero
    rw [hm_eq, sub_self, zero_mul] at hsub
    have hmul : π * (t - x) = 0 := by
      have := congrArg (· * (2 * powerCosQuarterPeriod n)) hsub
      simpa [div_mul_cancel₀ _ hT.ne'] using this
    exact (mul_eq_zero.mp hmul).resolve_left pi_ne_zero
  rw [htx, abs_zero] at hpos
  exact lt_irrefl 0 hpos

private def negPowerArcCosOrderIso {n : ℕ} (hn : 1 ≤ n) :
    Icc (-1 : ℝ) 1 ≃o Icc (-(2 * powerCosQuarterPeriod n)) 0 where
  toFun z := ⟨-powerArcCos n z.val,
    ⟨by linarith [((bijOn_powerArcCos hn).mapsTo z.property).2],
      by linarith [((bijOn_powerArcCos hn).mapsTo z.property).1]⟩⟩
  invFun v := ⟨Function.invFunOn (powerArcCos n) (Icc (-1) 1) (-v.val),
    Function.invFunOn_mem ((bijOn_powerArcCos hn).surjOn
      ⟨by linarith [v.property.2], by linarith [v.property.1]⟩)⟩
  left_inv z := Subtype.ext <| by
    have hz := (bijOn_powerArcCos hn).mapsTo z.property
    have hmem : -(-powerArcCos n z.val) ∈ Icc 0 (2 * powerCosQuarterPeriod n) := by
      simpa only [neg_neg] using hz
    have heq : powerArcCos n (Function.invFunOn (powerArcCos n) (Icc (-1) 1)
          (- -powerArcCos n z.val)) = powerArcCos n z.val :=
      (Function.invFunOn_eq ((bijOn_powerArcCos hn).surjOn hmem)).trans (neg_neg _)
    exact (bijOn_powerArcCos hn).injOn
      (Function.invFunOn_mem ((bijOn_powerArcCos hn).surjOn hmem)) z.property heq
  right_inv v := Subtype.ext <| by
    have hv : -v.val ∈ Icc 0 (2 * powerCosQuarterPeriod n) :=
      ⟨by linarith [v.property.2], by linarith [v.property.1]⟩
    have h := Function.invFunOn_eq ((bijOn_powerArcCos hn).surjOn hv)
    linarith
  map_rel_iff' {z₁ z₂} := by
    change -powerArcCos n z₁.val ≤ -powerArcCos n z₂.val ↔ z₁.val ≤ z₂.val
    rw [neg_le_neg_iff]
    exact (strictAntiOn_powerArcCos hn).le_iff_ge z₂.property z₁.property

private lemma continuousOn_invFunOn_powerArcCos {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (Function.invFunOn (powerArcCos n) (Icc (-1) 1))
      (Icc 0 (2 * powerCosQuarterPeriod n)) := by
  have hcont_neg : ContinuousOn (fun v : ℝ ↦ Function.invFunOn (powerArcCos n) (Icc (-1) 1) (-v))
      (Icc (-(2 * powerCosQuarterPeriod n)) 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtypeVal.comp (negPowerArcCosOrderIso hn).toHomeomorph.symm.continuous
  have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc 0 (2 * powerCosQuarterPeriod n))
      (Icc (-(2 * powerCosQuarterPeriod n)) 0) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hcomp := hcont_neg.comp continuous_neg.continuousOn hmaps
  refine hcomp.congr fun u _ ↦ ?_
  simp only [Function.comp_apply, neg_neg]

private lemma invFunOn_powerArcCos_two_mul_sub {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : u ∈ Icc 0 (2 * powerCosQuarterPeriod n)) :
    Function.invFunOn (powerArcCos n) (Icc (-1) 1) (2 * powerCosQuarterPeriod n - u) =
      -Function.invFunOn (powerArcCos n) (Icc (-1) 1) u := by
  have hsub : 2 * powerCosQuarterPeriod n - u ∈ Icc 0 (2 * powerCosQuarterPeriod n) :=
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hz_mem := Function.invFunOn_mem ((bijOn_powerArcCos hn).surjOn hu)
  have hnegz_mem : -Function.invFunOn (powerArcCos n) (Icc (-1) 1) u ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [hz_mem.2], by linarith [hz_mem.1]⟩
  have h1 := Function.invFunOn_eq ((bijOn_powerArcCos hn).surjOn hsub)
  have h2 : powerArcCos n (-Function.invFunOn (powerArcCos n) (Icc (-1) 1) u) =
      2 * powerCosQuarterPeriod n - u := by
    rw [powerArcCos_neg hn hz_mem, Function.invFunOn_eq ((bijOn_powerArcCos hn).surjOn hu)]
  exact (bijOn_powerArcCos hn).injOn
    (Function.invFunOn_mem ((bijOn_powerArcCos hn).surjOn hsub)) hnegz_mem (h1.trans h2.symm)

private lemma hasDerivAt_invFunOn_powerArcCos {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : u ∈ Ioo 0 (2 * powerCosQuarterPeriod n)) :
    HasDerivAt (Function.invFunOn (powerArcCos n) (Icc (-1) 1))
      (-√(1 - Function.invFunOn (powerArcCos n) (Icc (-1) 1) u ^ (2 * n))) u := by
  set z := Function.invFunOn (powerArcCos n) (Icc (-1) 1) u
  have huIcc : u ∈ Icc 0 (2 * powerCosQuarterPeriod n) := Ioo_subset_Icc_self hu
  have hzIcc : z ∈ Icc (-1 : ℝ) 1 := Function.invFunOn_mem ((bijOn_powerArcCos hn).surjOn huIcc)
  have hz_eq : powerArcCos n z = u := Function.invFunOn_eq ((bijOn_powerArcCos hn).surjOn huIcc)
  have hzIoo : z ∈ Ioo (-1 : ℝ) 1 := by
    constructor
    · refine lt_of_le_of_ne hzIcc.1 ?_
      rintro heq
      rw [← heq, powerArcCos_neg_one hn] at hz_eq
      linarith [hu.2]
    · refine lt_of_le_of_ne hzIcc.2 ?_
      rintro heq
      rw [heq, powerArcCos_one] at hz_eq
      linarith [hu.1]
  have h1z : 0 < 1 - z ^ (2 * n) :=
    sub_pos.mpr (pow_two_mul_lt_one_of_abs_lt_one hn (abs_lt.mpr hzIoo))
  have hd_neg : -((1 - z ^ (2 * n)) ^ (-1 / 2 : ℝ)) ≠ 0 :=
    neg_ne_zero.mpr (rpow_pos_of_pos h1z _).ne'
  have hcont : ContinuousAt (Function.invFunOn (powerArcCos n) (Icc (-1) 1)) u :=
    (continuousOn_invFunOn_powerArcCos hn).continuousAt (Icc_mem_nhds hu.1 hu.2)
  have hfg : ∀ᶠ t in 𝓝 u,
      powerArcCos n (Function.invFunOn (powerArcCos n) (Icc (-1) 1) t) = t := by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with t ht
    exact Function.invFunOn_eq ((bijOn_powerArcCos hn).surjOn ht)
  have hinv := (hasDerivAt_powerArcCos hn hzIoo).of_local_left_inverse hcont hd_neg hfg
  refine hinv.congr_deriv ?_
  rw [inv_neg, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg h1z.le, inv_inv,
    ← sqrt_eq_rpow]

/-! ### Generalized power-potential cosine `powerCos`: symmetries and calculus -/

/-- The generalized power-potential cosine $C_n : \mathbb{R} \to [-1, 1]$ for $n \in \mathbb{N}$,
inverting $\mathrm{arccos}_n$ on $[0, 2 K_n]$ and extended globally by evenness and
$2 K_n$-antiperiodicity via the continuous triangle fold
$u \mapsto \frac{2 K_n}{\pi} \arccos\!\left(\cos\!\left(\frac{\pi u}{2 K_n}\right)\right)$. -/
def powerCos (n : ℕ) (u : ℝ) : ℝ :=
  Function.invFunOn (powerArcCos n) (Icc (-1) 1)
    ((2 * powerCosQuarterPeriod n / π) * arccos (cos (π * u / (2 * powerCosQuarterPeriod n))))

/-- Definitional unfolding of `Real.powerCos`. -/
theorem powerCos_def (n : ℕ) (u : ℝ) :
    powerCos n u =
      Function.invFunOn (powerArcCos n) (Icc (-1) 1)
        ((2 * powerCosQuarterPeriod n / π) *
          arccos (cos (π * u / (2 * powerCosQuarterPeriod n)))) := by
  rw [powerCos]

/-- Global continuity of $C_n$ on $\mathbb{R}$. -/
theorem continuous_powerCos (n : ℕ) : Continuous (powerCos n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hK0 : powerCosQuarterPeriod 0 = 0 := by
      rw [powerCosQuarterPeriod_def]
      simp [Real.zero_rpow]
    have hconst : powerCos 0 = fun _ ↦ Function.invFunOn (powerArcCos 0) (Icc (-1) 1) 0 := by
      ext u
      rw [powerCos_def, hK0]
      simp
    rw [hconst]
    exact continuous_const
  · have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
    have hfold : Continuous (fun u : ℝ ↦ (2 * powerCosQuarterPeriod n / π) *
        arccos (cos (π * u / (2 * powerCosQuarterPeriod n)))) := by fun_prop
    have hcomp := (continuousOn_invFunOn_powerArcCos hn).comp_continuous hfold (foldCos_mem_Icc hn)
    have hfun : (Function.invFunOn (powerArcCos n) (Icc (-1) 1) ∘ fun u : ℝ ↦
        (2 * powerCosQuarterPeriod n / π) *
          arccos (cos (π * u / (2 * powerCosQuarterPeriod n)))) = powerCos n :=
      funext fun u ↦ (powerCos_def n u).symm
    rwa [hfun] at hcomp

/-- Global range bound: for $n \ge 1$ and $u \in \mathbb{R}$, $|C_n(u)| \le 1$. -/
theorem abs_powerCos_le_one {n : ℕ} (hn : 1 ≤ n) (u : ℝ) : |powerCos n u| ≤ 1 := by
  rw [powerCos_def]
  exact abs_le.mpr (Function.invFunOn_mem ((bijOn_powerArcCos hn).surjOn (foldCos_mem_Icc hn u)))

/-- Right-inverse law: for $n \ge 1$ and $u \in [0, 2 K_n]$, $\mathrm{arccos}_n(C_n(u)) = u$. -/
theorem powerArcCos_powerCos {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : u ∈ Icc 0 (2 * powerCosQuarterPeriod n)) :
    powerArcCos n (powerCos n u) = u := by
  rw [powerCos_def, foldCos_eq_self hn hu]
  exact Function.invFunOn_eq ((bijOn_powerArcCos hn).surjOn hu)

/-- Left-inverse law: for $n \ge 1$ and $z \in [-1, 1]$, $C_n(\mathrm{arccos}_n(z)) = z$. -/
theorem powerCos_powerArcCos {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    powerCos n (powerArcCos n z) = z := by
  have hmem := (bijOn_powerArcCos hn).mapsTo hz
  rw [powerCos_def, foldCos_eq_self hn hmem]
  exact (bijOn_powerArcCos hn).injOn
    (Function.invFunOn_mem ((bijOn_powerArcCos hn).surjOn hmem)) hz
    (Function.invFunOn_eq ((bijOn_powerArcCos hn).surjOn hmem))

/-- Evenness of $C_n$ on $\mathbb{R}$: $C_n(-u) = C_n(u)$ for all $n \in \mathbb{N}$ and
$u \in \mathbb{R}$. -/
theorem powerCos_neg (n : ℕ) (u : ℝ) : powerCos n (-u) = powerCos n u := by
  rw [powerCos_def, powerCos_def,
    show π * (-u) / (2 * powerCosQuarterPeriod n) = -(π * u / (2 * powerCosQuarterPeriod n)) by
      ring,
    cos_neg]

/-- Half-period antiperiodicity: for $n \ge 1$, $C_n(u + 2 K_n) = -C_n(u)$ for all
$u \in \mathbb{R}$. -/
theorem powerCos_antiperiodic {n : ℕ} (hn : 1 ≤ n) :
    Function.Antiperiodic (powerCos n) (2 * powerCosQuarterPeriod n) := by
  intro u
  have hT : powerCosQuarterPeriod n ≠ 0 := (powerCosQuarterPeriod_pos hn).ne'
  have harg : π * (u + 2 * powerCosQuarterPeriod n) / (2 * powerCosQuarterPeriod n) =
      π * u / (2 * powerCosQuarterPeriod n) + π := by
    field_simp [hT]
  rw [powerCos_def, powerCos_def, harg, cos_add_pi, arccos_neg]
  have hsub : (2 * powerCosQuarterPeriod n / π) *
      (π - arccos (cos (π * u / (2 * powerCosQuarterPeriod n)))) =
      2 * powerCosQuarterPeriod n - (2 * powerCosQuarterPeriod n / π) *
        arccos (cos (π * u / (2 * powerCosQuarterPeriod n))) := by
    field_simp [pi_ne_zero]
  rw [hsub]
  exact invFunOn_powerArcCos_two_mul_sub hn (foldCos_mem_Icc hn u)

/-- Full-period periodicity: for $n \ge 1$, $C_n(u + 4 K_n) = C_n(u)$ for all $u \in \mathbb{R}$. -/
theorem powerCos_periodic {n : ℕ} (hn : 1 ≤ n) :
    Function.Periodic (powerCos n) (4 * powerCosQuarterPeriod n) := by
  have h := (powerCos_antiperiodic hn).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- Initial value at $0$: for $n \ge 1$, $C_n(0) = 1$. -/
@[simp, grind =]
theorem powerCos_zero {n : ℕ} (hn : 1 ≤ n) : powerCos n 0 = 1 := by
  simpa only [powerArcCos_one] using powerCos_powerArcCos hn (z := 1) (by norm_num)

/-- Quarter-period zero: for $n \ge 1$, $C_n(K_n) = 0$. -/
@[simp, grind =]
theorem powerCos_quarterPeriod {n : ℕ} (hn : 1 ≤ n) :
    powerCos n (powerCosQuarterPeriod n) = 0 := by
  simpa only [powerArcCos_zero] using powerCos_powerArcCos hn (z := 0) (by norm_num)

/-- Half-period value: for $n \ge 1$, $C_n(2 K_n) = -1$. -/
@[simp, grind =]
theorem powerCos_two_mul_quarterPeriod {n : ℕ} (hn : 1 ≤ n) :
    powerCos n (2 * powerCosQuarterPeriod n) = -1 := by
  simpa only [zero_add] using (powerCos_antiperiodic hn 0).trans (by rw [powerCos_zero hn])

/-- Primitive period minimality: for $n \ge 1$, $4 K_n$ is the least positive period of $C_n$. -/
theorem isLeast_powerCos_period {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {p | 0 < p ∧ Function.Periodic (powerCos n) p} (4 * powerCosQuarterPeriod n) := by
  have hK : 0 < powerCosQuarterPeriod n := powerCosQuarterPeriod_pos hn
  refine ⟨⟨by positivity, powerCos_periodic hn⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hp_val : powerCos n p = 1 := by
    have h := (hper 0).symm
    rw [zero_add, powerCos_zero hn] at h
    exact h.symm
  rcases le_or_gt p (2 * powerCosQuarterPeriod n) with hle | hgt
  · have hmem : p ∈ Icc 0 (2 * powerCosQuarterPeriod n) := ⟨hp.le, hle⟩
    have hp0 : p = 0 := by
      rw [← powerArcCos_powerCos hn hmem, hp_val, powerArcCos_one]
    linarith
  · have hmem : p - 2 * powerCosQuarterPeriod n ∈ Icc 0 (2 * powerCosQuarterPeriod n) :=
      ⟨by linarith, by linarith⟩
    have hval : powerCos n (p - 2 * powerCosQuarterPeriod n) = -1 := by
      have h := powerCos_antiperiodic hn (p - 2 * powerCosQuarterPeriod n)
      rw [sub_add_cancel, hp_val] at h
      linarith
    have hsub : p - 2 * powerCosQuarterPeriod n = 2 * powerCosQuarterPeriod n := by
      rw [← powerArcCos_powerCos hn hmem, hval, powerArcCos_neg_one hn]
    linarith

private lemma abs_powerCos_eq_one_of_sin_eq_zero {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hsin : sin (π * u / (2 * powerCosQuarterPeriod n)) = 0) : |powerCos n u| = 1 := by
  have habs_cos : |cos (π * u / (2 * powerCosQuarterPeriod n))| = 1 := by
    have hpyth := sin_sq_add_cos_sq (π * u / (2 * powerCosQuarterPeriod n))
    rw [hsin, zero_pow two_ne_zero, zero_add] at hpyth
    have hsq : |cos (π * u / (2 * powerCosQuarterPeriod n))| ^ 2 = 1 := by
      simpa [sq_abs] using hpyth
    nlinarith [abs_nonneg (cos (π * u / (2 * powerCosQuarterPeriod n)))]
  rcases eq_or_eq_neg_of_abs_eq habs_cos with h1 | hm1
  · have hval : powerCos n u = 1 := by
      rw [powerCos_def, h1, arccos_one, mul_zero]
      have h := powerCos_zero hn
      rw [powerCos_def, show π * (0 : ℝ) / (2 * powerCosQuarterPeriod n) = 0 by ring,
        cos_zero, arccos_one, mul_zero] at h
      exact h
    simp [hval]
  · have hval : powerCos n u = -1 := by
      rw [powerCos_def, hm1, arccos_neg_one,
        show (2 * powerCosQuarterPeriod n / π) * π = 2 * powerCosQuarterPeriod n by
          field_simp [pi_ne_zero]]
      have h := powerCos_two_mul_quarterPeriod hn
      rw [powerCos_def, foldCos_eq_self hn ⟨by linarith [powerCosQuarterPeriod_pos hn], le_rfl⟩]
        at h
      exact h
    simp [hval]

private lemma abs_powerCos_lt_one_of_sin_ne_zero {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hsin : sin (π * u / (2 * powerCosQuarterPeriod n)) ≠ 0) : |powerCos n u| < 1 := by
  set v := (2 * powerCosQuarterPeriod n / π) * arccos (cos (π * u / (2 * powerCosQuarterPeriod n)))
  have hvIoo : v ∈ Ioo 0 (2 * powerCosQuarterPeriod n) := foldCos_mem_Ioo_of_sin_ne_zero hn hsin
  have hvIcc : v ∈ Icc 0 (2 * powerCosQuarterPeriod n) := Ioo_subset_Icc_self hvIoo
  have hcos_eq : powerCos n u = powerCos n v := by
    rw [powerCos_def, powerCos_def, foldCos_eq_self hn hvIcc]
  rw [hcos_eq, abs_lt]
  have hanti : StrictAntiOn (powerCos n) (Icc 0 (2 * powerCosQuarterPeriod n)) := by
    intro a ha b hb hab
    by_contra hle
    push Not at hle
    have hmono : powerArcCos n (powerCos n b) ≤ powerArcCos n (powerCos n a) :=
      (strictAntiOn_powerArcCos hn).antitoneOn
        (abs_le.mp (abs_powerCos_le_one hn a)) (abs_le.mp (abs_powerCos_le_one hn b)) hle
    rw [powerArcCos_powerCos hn hb, powerArcCos_powerCos hn ha] at hmono
    linarith
  constructor
  · rw [← powerCos_two_mul_quarterPeriod hn]
    exact hanti hvIcc ⟨by linarith [powerCosQuarterPeriod_pos hn], le_rfl⟩ hvIoo.2
  · rw [← powerCos_zero hn]
    exact hanti ⟨le_rfl, by linarith [powerCosQuarterPeriod_pos hn]⟩ hvIcc hvIoo.1

private lemma hasDerivAt_powerCos_explicit {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    HasDerivAt (powerCos n)
      (-(if 0 ≤ sin (π * u / (2 * powerCosQuarterPeriod n)) then (1 : ℝ) else -1) *
        √(1 - powerCos n u ^ (2 * n))) u := by
  have hT : 0 < 2 * powerCosQuarterPeriod n := mul_pos two_pos (powerCosQuarterPeriod_pos hn)
  let g : ℝ → ℝ := fun t ↦
    -(if 0 ≤ sin (π * t / (2 * powerCosQuarterPeriod n)) then (1 : ℝ) else -1) *
      √(1 - powerCos n t ^ (2 * n))
  have haway : ∀ t, sin (π * t / (2 * powerCosQuarterPeriod n)) ≠ 0 →
      HasDerivAt (powerCos n) (g t) t := by
    intro t hsin
    have hv := foldCos_mem_Ioo_of_sin_ne_zero hn hsin
    have h1 := hasDerivAt_invFunOn_powerArcCos hn hv
    have h2 := hasDerivAt_foldCos hn hsin
    have hcomp := h1.comp t h2
    have hfun : (Function.invFunOn (powerArcCos n) (Icc (-1) 1) ∘ fun s : ℝ ↦
        (2 * powerCosQuarterPeriod n / π) *
          arccos (cos (π * s / (2 * powerCosQuarterPeriod n)))) = powerCos n :=
      funext fun s ↦ (powerCos_def n s).symm
    rw [hfun] at hcomp
    refine hcomp.congr_deriv ?_
    simp only [g, ← powerCos_def]
    ring
  by_cases hsin : sin (π * u / (2 * powerCosQuarterPeriod n)) = 0
  · have habs_cos : |powerCos n u| = 1 := abs_powerCos_eq_one_of_sin_eq_zero hn hsin
    have hpow1 : powerCos n u ^ (2 * n) = 1 := by
      rw [pow_two_mul_eq_abs, habs_cos, one_pow]
    have hgu : g u = 0 := by simp [g, hpow1]
    have hg_cont : ContinuousAt g u := by
      rw [ContinuousAt, hgu, tendsto_zero_iff_norm_tendsto_zero]
      have hrad : ContinuousAt (fun t : ℝ ↦ √(1 - powerCos n t ^ (2 * n))) u :=
        ((continuous_const.sub ((continuous_powerCos n).pow (2 * n))).sqrt).continuousAt
      have hrad0 : √(1 - powerCos n u ^ (2 * n)) = 0 := by rw [hpow1, sub_self, sqrt_zero]
      have hrad_tend : Tendsto (fun t : ℝ ↦ √(1 - powerCos n t ^ (2 * n))) (𝓝 u) (𝓝 0) := by
        simpa only [hrad0] using hrad.tendsto
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hrad_tend
      have habs_if : |-(if 0 ≤ sin (π * t / (2 * powerCosQuarterPeriod n)) then (1 : ℝ) else -1)| =
          1 := by
        split_ifs <;> norm_num
      simp only [g, Real.norm_eq_abs, abs_mul, habs_if, one_mul, abs_of_nonneg (sqrt_nonneg _),
        le_rfl]
    refine hasDerivAt_of_continuousAt_deriv hT (continuous_powerCos n) (fun t hpos hlt ↦ ?_) hg_cont
    exact haway t (sin_ne_zero_of_abs_sub_lt hn hsin hpos hlt)
  · exact haway u hsin

/-- For every integer $n \ge 1$, $C_n$ is everywhere differentiable on $\mathbb{R}$. -/
theorem hasDerivAt_powerCos {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    HasDerivAt (powerCos n) (deriv (powerCos n) u) u := by
  have h := hasDerivAt_powerCos_explicit hn u
  rw [h.deriv]
  exact h

private lemma deriv_powerCos_eq_sign_mul {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    deriv (powerCos n) u =
      -(if 0 ≤ sin (π * u / (2 * powerCosQuarterPeriod n)) then (1 : ℝ) else -1) *
        √(1 - powerCos n u ^ (2 * n)) :=
  (hasDerivAt_powerCos_explicit hn u).deriv

/-- Interior derivative formula on $(0, 2 K_n)$: for $n \ge 1$ and $u \in (0, 2 K_n)$,
$C_n$ has derivative $-\sqrt{1 - C_n(u)^{2n}}$ at $u$. -/
theorem hasDerivAt_powerCos_of_mem_Ioo {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hu : u ∈ Ioo 0 (2 * powerCosQuarterPeriod n)) :
    HasDerivAt (powerCos n) (-√(1 - powerCos n u ^ (2 * n))) u := by
  have hT : 0 < 2 * powerCosQuarterPeriod n := mul_pos two_pos (powerCosQuarterPeriod_pos hn)
  have hsin_pos : 0 < sin (π * u / (2 * powerCosQuarterPeriod n)) :=
    sin_pos_of_pos_of_lt_pi (div_pos (mul_pos pi_pos hu.1) hT)
      ((div_lt_iff₀ hT).mpr (by nlinarith [pi_pos, hu.2]))
  have h := hasDerivAt_powerCos_explicit hn u
  simpa only [hsin_pos.le, ↓reduceIte, neg_mul, one_mul] using h

/-- First-order energy identity: for $n \ge 1$ and every $u \in \mathbb{R}$,
$(C_n'(u))^2 + C_n(u)^{2n} = 1$. -/
theorem deriv_powerCos_sq_add_powerCos_pow {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    deriv (powerCos n) u ^ 2 + powerCos n u ^ (2 * n) = 1 := by
  rw [deriv_powerCos_eq_sign_mul hn u, mul_pow]
  have hif : (-(if 0 ≤ sin (π * u / (2 * powerCosQuarterPeriod n)) then (1 : ℝ) else -1)) ^ 2 =
      1 := by
    split_ifs <;> norm_num
  have hle : powerCos n u ^ (2 * n) ≤ 1 :=
    pow_two_mul_le_one_of_abs_le_one (abs_powerCos_le_one hn u)
  rw [hif, one_mul, sq_sqrt (sub_nonneg.mpr hle)]
  ring

/-- Derivative of $C_n$ at the origin: for $n \ge 1$, $C_n'(0) = 0$. -/
@[simp, grind =]
theorem deriv_powerCos_zero {n : ℕ} (hn : 1 ≤ n) : deriv (powerCos n) 0 = 0 := by
  have h := deriv_powerCos_sq_add_powerCos_pow hn 0
  rw [powerCos_zero hn, one_pow] at h
  nlinarith

/-- Oddness of $C_n'$: for $n \ge 1$ and $u \in \mathbb{R}$, $C_n'(-u) = -C_n'(u)$. -/
theorem deriv_powerCos_neg {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    deriv (powerCos n) (-u) = -deriv (powerCos n) u := by
  have h1 : HasDerivAt (fun t ↦ powerCos n (-t)) (deriv (powerCos n) (-u) * (-1)) u :=
    (hasDerivAt_powerCos hn (-u)).comp u (hasDerivAt_id u).neg
  have h2 : HasDerivAt (fun t ↦ powerCos n (-t)) (deriv (powerCos n) u) u := by
    have heq : (fun t ↦ powerCos n (-t)) = powerCos n := funext (powerCos_neg n)
    rw [heq]
    exact hasDerivAt_powerCos hn u
  linarith [h1.unique h2]

/-- Half-period antiperiodicity of $C_n'$: for $n \ge 1$, $C_n'(u + 2 K_n) = -C_n'(u)$. -/
theorem deriv_powerCos_antiperiodic {n : ℕ} (hn : 1 ≤ n) :
    Function.Antiperiodic (deriv (powerCos n)) (2 * powerCosQuarterPeriod n) := by
  intro u
  have h1 : HasDerivAt (fun t ↦ powerCos n (t + 2 * powerCosQuarterPeriod n))
      (deriv (powerCos n) (u + 2 * powerCosQuarterPeriod n)) u := by
    have h := (hasDerivAt_powerCos hn (u + 2 * powerCosQuarterPeriod n)).comp u
      ((hasDerivAt_id u).add_const (2 * powerCosQuarterPeriod n))
    exact h.congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun t ↦ powerCos n (t + 2 * powerCosQuarterPeriod n))
      (-deriv (powerCos n) u) u := by
    have heq : (fun t ↦ powerCos n (t + 2 * powerCosQuarterPeriod n)) = fun t ↦ -powerCos n t :=
      funext (powerCos_antiperiodic hn)
    rw [heq]
    exact (hasDerivAt_powerCos hn u).neg
  exact h1.unique h2

/-- Full-period periodicity of $C_n'$: for $n \ge 1$, $C_n'(u + 4 K_n) = C_n'(u)$. -/
theorem deriv_powerCos_periodic {n : ℕ} (hn : 1 ≤ n) :
    Function.Periodic (deriv (powerCos n)) (4 * powerCosQuarterPeriod n) := by
  have h := (deriv_powerCos_antiperiodic hn).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- Global continuity of $C_n'$ on $\mathbb{R}$ for every $n \ge 1$. -/
theorem continuous_deriv_powerCos {n : ℕ} (hn : 1 ≤ n) : Continuous (deriv (powerCos n)) := by
  have hrad : Continuous (fun t : ℝ ↦ √(1 - powerCos n t ^ (2 * n))) :=
    (continuous_const.sub ((continuous_powerCos n).pow (2 * n))).sqrt
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy (sin (π * u / (2 * powerCosQuarterPeriod n))) 0 with hneg | hzero | hpos
  · have hcont_sin : ContinuousAt (fun t : ℝ ↦ sin (π * t / (2 * powerCosQuarterPeriod n))) u := by
      fun_prop
    have hev : deriv (powerCos n) =ᶠ[𝓝 u] fun t ↦ √(1 - powerCos n t ^ (2 * n)) := by
      filter_upwards [hcont_sin.eventually (gt_mem_nhds hneg)] with t ht
      rw [deriv_powerCos_eq_sign_mul hn t]
      simp only [ht.not_ge, ↓reduceIte, neg_neg, one_mul]
    exact hrad.continuousAt.congr hev.symm
  · have habs_cos : |powerCos n u| = 1 := abs_powerCos_eq_one_of_sin_eq_zero hn hzero
    have hpow1 : powerCos n u ^ (2 * n) = 1 := by rw [pow_two_mul_eq_abs, habs_cos, one_pow]
    have hdu : deriv (powerCos n) u = 0 := by
      rw [deriv_powerCos_eq_sign_mul hn u, hpow1, sub_self, sqrt_zero, mul_zero]
    rw [ContinuousAt, hdu, tendsto_zero_iff_norm_tendsto_zero]
    have hrad0 : √(1 - powerCos n u ^ (2 * n)) = 0 := by rw [hpow1, sub_self, sqrt_zero]
    have htend : Tendsto (fun t : ℝ ↦ √(1 - powerCos n t ^ (2 * n))) (𝓝 u) (𝓝 0) := by
      simpa only [hrad0] using (hrad.continuousAt (x := u)).tendsto
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) htend
    have habs_if : |-(if 0 ≤ sin (π * t / (2 * powerCosQuarterPeriod n)) then (1 : ℝ) else -1)| =
        1 := by
      split_ifs <;> norm_num
    rw [deriv_powerCos_eq_sign_mul hn t, Real.norm_eq_abs, abs_mul, habs_if, one_mul,
      abs_of_nonneg (sqrt_nonneg _)]
  · have hcont_sin : ContinuousAt (fun t : ℝ ↦ sin (π * t / (2 * powerCosQuarterPeriod n))) u := by
      fun_prop
    have hev : deriv (powerCos n) =ᶠ[𝓝 u] fun t ↦ -√(1 - powerCos n t ^ (2 * n)) := by
      filter_upwards [hcont_sin.eventually (lt_mem_nhds hpos)] with t ht
      rw [deriv_powerCos_eq_sign_mul hn t]
      simp only [ht.le, ↓reduceIte, neg_mul, one_mul]
    exact hrad.continuousAt.neg.congr hev.symm

private lemma sin_eq_zero_of_deriv_powerCos_eq_zero {n : ℕ} (hn : 1 ≤ n) {u : ℝ}
    (hdu : deriv (powerCos n) u = 0) :
    sin (π * u / (2 * powerCosQuarterPeriod n)) = 0 := by
  by_contra hne
  have hlt := pow_two_mul_lt_one_of_abs_lt_one hn (abs_powerCos_lt_one_of_sin_ne_zero hn hne)
  have hpyth := deriv_powerCos_sq_add_powerCos_pow hn u
  rw [hdu, zero_pow two_ne_zero, zero_add] at hpyth
  linarith

/-- Second-order ODE for the generalized power-potential cosine: for every $n \ge 1$ and
every $u \in \mathbb{R}$, $C_n'$ is differentiable at $u$ with derivative $-n C_n(u)^{2n - 1}$. -/
theorem hasDerivAt_deriv_powerCos {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    HasDerivAt (deriv (powerCos n)) (-(n : ℝ) * powerCos n u ^ (2 * n - 1)) u := by
  have hT : 0 < 2 * powerCosQuarterPeriod n := mul_pos two_pos (powerCosQuarterPeriod_pos hn)
  have hne_case : ∀ t, deriv (powerCos n) t ≠ 0 →
      HasDerivAt (deriv (powerCos n)) (-(n : ℝ) * powerCos n t ^ (2 * n - 1)) t := by
    intro t hdt
    have hsub_pos : 0 < 1 - powerCos n t ^ (2 * n) := by
      have hpyth := deriv_powerCos_sq_add_powerCos_pow hn t
      have hsq : 0 < deriv (powerCos n) t ^ 2 := sq_pos_of_ne_zero hdt
      linarith
    have hpow_deriv : HasDerivAt (fun s ↦ 1 - powerCos n s ^ (2 * n))
        (-(2 * (n : ℝ) * powerCos n t ^ (2 * n - 1) * deriv (powerCos n) t)) t := by
      have h1 : HasDerivAt (fun s ↦ powerCos n s ^ (2 * n))
          (((2 * n : ℕ) : ℝ) * powerCos n t ^ (2 * n - 1) * deriv (powerCos n) t) t :=
        (hasDerivAt_powerCos hn t).pow (2 * n)
      push_cast at h1
      exact ((hasDerivAt_const t (1 : ℝ)).sub h1).congr_deriv (by ring)
    have hsqrt_deriv : HasDerivAt (fun s ↦ √(1 - powerCos n s ^ (2 * n)))
        (-(2 * (n : ℝ) * powerCos n t ^ (2 * n - 1) * deriv (powerCos n) t) /
          (2 * √(1 - powerCos n t ^ (2 * n)))) t :=
      hpow_deriv.sqrt hsub_pos.ne'
    rcases lt_or_gt_of_ne hdt with hneg | hpos
    · have hev : deriv (powerCos n) =ᶠ[𝓝 t] fun s ↦ -√(1 - powerCos n s ^ (2 * n)) := by
        filter_upwards [(continuous_deriv_powerCos hn).continuousAt.eventually
          (gt_mem_nhds hneg)] with s hs
        have hsq : √(1 - powerCos n s ^ (2 * n)) = -deriv (powerCos n) s := by
          have hpyth := deriv_powerCos_sq_add_powerCos_pow hn s
          have hsub : 1 - powerCos n s ^ (2 * n) = (-deriv (powerCos n) s) ^ 2 := by linarith
          rw [hsub, sqrt_sq (by linarith)]
        linarith
      have hsqrt_val : √(1 - powerCos n t ^ (2 * n)) = -deriv (powerCos n) t := by
        have hpyth := deriv_powerCos_sq_add_powerCos_pow hn t
        have hsub : 1 - powerCos n t ^ (2 * n) = (-deriv (powerCos n) t) ^ 2 := by linarith
        rw [hsub, sqrt_sq (by linarith)]
      refine hsqrt_deriv.neg.congr_of_eventuallyEq hev |>.congr_deriv ?_
      rw [hsqrt_val]
      field_simp [hneg.ne]
    · have hev : deriv (powerCos n) =ᶠ[𝓝 t] fun s ↦ √(1 - powerCos n s ^ (2 * n)) := by
        filter_upwards [(continuous_deriv_powerCos hn).continuousAt.eventually
          (lt_mem_nhds hpos)] with s hs
        have hpyth := deriv_powerCos_sq_add_powerCos_pow hn s
        have hsub : 1 - powerCos n s ^ (2 * n) = deriv (powerCos n) s ^ 2 := by linarith
        rw [hsub, sqrt_sq hs.le]
      have hsqrt_val : √(1 - powerCos n t ^ (2 * n)) = deriv (powerCos n) t := by
        have hpyth := deriv_powerCos_sq_add_powerCos_pow hn t
        have hsub : 1 - powerCos n t ^ (2 * n) = deriv (powerCos n) t ^ 2 := by linarith
        rw [hsub, sqrt_sq hpos.le]
      refine hsqrt_deriv.congr_of_eventuallyEq hev |>.congr_deriv ?_
      rw [hsqrt_val]
      field_simp [hpos.ne']
  by_cases hdu : deriv (powerCos n) u = 0
  · have hsin0 : sin (π * u / (2 * powerCosQuarterPeriod n)) = 0 :=
      sin_eq_zero_of_deriv_powerCos_eq_zero hn hdu
    have hg_cont : ContinuousAt (fun t : ℝ ↦ -(n : ℝ) * powerCos n t ^ (2 * n - 1)) u :=
      (continuous_const.mul ((continuous_powerCos n).pow (2 * n - 1))).continuousAt
    refine hasDerivAt_of_continuousAt_deriv hT (continuous_deriv_powerCos hn)
      (fun t hpos hlt ↦ ?_) hg_cont
    refine hne_case t fun hdt ↦ ?_
    exact sin_ne_zero_of_abs_sub_lt hn hsin0 hpos hlt
      (sin_eq_zero_of_deriv_powerCos_eq_zero hn hdt)
  · exact hne_case u hdu

/-- Global $C^2$ regularity of $C_n$ on $\mathbb{R}$ for every $n \ge 1$. -/
theorem contDiff_two_powerCos {n : ℕ} (hn : 1 ≤ n) : ContDiff ℝ 2 (powerCos n) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_powerCos hn u).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_deriv_powerCos hn u).differentiableAt, ?_⟩
  have hderiv : deriv (deriv (powerCos n)) = fun u ↦ -(n : ℝ) * powerCos n u ^ (2 * n - 1) :=
    funext fun u ↦ (hasDerivAt_deriv_powerCos hn u).deriv
  rw [hderiv]
  exact continuous_const.mul ((continuous_powerCos n).pow (2 * n - 1))

/-! ### Classical and elliptic specializations -/

/-- At $n = 1$, $C_1$ coincides with the classical cosine function on $\mathbb{R}$. -/
@[simp, grind =]
theorem powerCos_one_eq_cos (u : ℝ) : powerCos 1 u = cos u := by
  have hmem : cos u ∈ Icc (-1 : ℝ) 1 := ⟨neg_one_le_cos u, cos_le_one u⟩
  have hfold : (2 * powerCosQuarterPeriod 1 / π) *
      arccos (cos (π * u / (2 * powerCosQuarterPeriod 1))) = powerArcCos 1 (cos u) := by
    rw [powerCosQuarterPeriod_one]
    have h2 : 2 * (π / 2) = π := by ring
    rw [h2, div_self pi_ne_zero, one_mul, mul_div_cancel_left₀ _ pi_ne_zero,
      powerArcCos_one_eq_arccos hmem]
  have hcos := powerCos_powerArcCos (le_refl 1) hmem
  rw [powerCos_def, foldCos_eq_self (le_refl 1) ((bijOn_powerArcCos (le_refl 1)).mapsTo hmem)]
    at hcos
  rw [powerCos_def, hfold, hcos]

/-- At $n = 2$, $C_2$ agrees globally with the lemniscate Jacobi elliptic cosine:
$C_2(u) = \mathrm{cn}(\sqrt{2}\,u;\, 1 / \sqrt{2})$. -/
theorem powerCos_two_eq_jacobiCn (u : ℝ) :
    powerCos 2 u = TauCeti.Real.jacobiCn (1 / √2) (√2 * u) := by
  set k : ℝ := 1 / √2
  have hk_sq : k ^ 2 = 1 / 2 := by
    dsimp only [k]
    rw [div_pow, one_pow, sq_sqrt (by norm_num)]
  have hk : k ^ 2 < 1 := by linarith
  let f : ℝ → ℝ × ℝ := fun t ↦ (powerCos 2 t, deriv (powerCos 2) t)
  let g' : ℝ → ℝ := fun t ↦ -(√2 * TauCeti.Real.jacobiSn k (√2 * t) *
    TauCeti.Real.jacobiDn k (√2 * t))
  let g : ℝ → ℝ × ℝ := fun t ↦ (TauCeti.Real.jacobiCn k (√2 * t), g' t)
  let v : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ (p.2, -2 * p.1 ^ 3)
  let s : ℝ → Set (ℝ × ℝ) := fun _ ↦ {p : ℝ × ℝ | |p.1| ≤ 1}
  have hv_lip : ∀ t, LipschitzOnWith 6 (v t) (s t) := by
    intro t
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p hp q hq
    have hp1 : |p.1| ≤ 1 := hp
    have hq1 : |q.1| ≤ 1 := hq
    have h2 : dist (-2 * p.1 ^ 3) (-2 * q.1 ^ 3) ≤ 6 * dist p q := by
      rw [Real.dist_eq, show -2 * p.1 ^ 3 - -2 * q.1 ^ 3 =
          (-2) * ((p.1 - q.1) * (p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2)) by ring,
        abs_mul, abs_neg, abs_of_pos two_pos, abs_mul]
      have hquad : |p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2| ≤ 3 := by
        calc |p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2|
            ≤ |p.1 ^ 2 + p.1 * q.1| + |q.1 ^ 2| := abs_add_le _ _
          _ ≤ |p.1 ^ 2| + |p.1 * q.1| + |q.1 ^ 2| := add_le_add (abs_add_le _ _) le_rfl
          _ = |p.1| ^ 2 + |p.1| * |q.1| + |q.1| ^ 2 := by simp only [abs_pow, abs_mul]
          _ ≤ 1 ^ 2 + 1 * 1 + 1 ^ 2 := by
              nlinarith [abs_nonneg p.1, abs_nonneg q.1]
          _ = 3 := by norm_num
      have h1_le : |p.1 - q.1| ≤ dist p q := by
        rw [Prod.dist_eq, Real.dist_eq]
        exact le_max_left _ _
      calc 2 * (|p.1 - q.1| * |p.1 ^ 2 + p.1 * q.1 + q.1 ^ 2|)
          ≤ 2 * (dist p q * 3) := by
            gcongr
        _ = 6 * dist p q := by ring
    have h1 : dist p.2 q.2 ≤ 6 * dist p q := by
      calc dist p.2 q.2 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
        _ ≤ 6 * dist p q := by linarith [dist_nonneg (x := p) (y := q)]
    rw [Prod.dist_eq]
    exact max_le h1 h2
  have hf_sol : ∀ t, HasDerivAt f (v t (f t)) t ∧ f t ∈ s t := by
    intro t
    refine ⟨?_, abs_powerCos_le_one (n := 2) (by norm_num) t⟩
    exact (hasDerivAt_powerCos (n := 2) (by norm_num) t).prodMk
      ((hasDerivAt_deriv_powerCos (n := 2) (by norm_num) t).congr_deriv
        (by dsimp only [v, f]; norm_num))
  have hg_sol : ∀ t, HasDerivAt g (v t (g t)) t ∧ g t ∈ s t := by
    intro t
    have hsn_cn := TauCeti.Real.jacobiSn_sq_add_jacobiCn_sq k (√2 * t)
    refine ⟨?_, ?_⟩
    · have hlin : HasDerivAt (fun τ : ℝ ↦ √2 * τ) √2 t := by
        simpa [mul_one] using (hasDerivAt_id t).const_mul √2
      have hg1 : HasDerivAt (fun τ ↦ TauCeti.Real.jacobiCn k (√2 * τ)) (g' t) t := by
        have h := (TauCeti.Real.hasDerivAt_jacobiCn hk (√2 * t)).comp t hlin
        exact h.congr_deriv (by dsimp only [g']; ring)
      have hsn_d : HasDerivAt (fun τ ↦ TauCeti.Real.jacobiSn k (√2 * τ))
          (√2 * TauCeti.Real.jacobiCn k (√2 * t) * TauCeti.Real.jacobiDn k (√2 * t)) t := by
        have h := (TauCeti.Real.hasDerivAt_jacobiSn hk (√2 * t)).comp t hlin
        exact h.congr_deriv (by ring)
      have hdn_d : HasDerivAt (fun τ ↦ TauCeti.Real.jacobiDn k (√2 * τ))
          (√2 * (-k ^ 2 * TauCeti.Real.jacobiSn k (√2 * t) *
            TauCeti.Real.jacobiCn k (√2 * t))) t := by
        have h := (TauCeti.Real.hasDerivAt_jacobiDn hk (√2 * t)).comp t hlin
        exact h.congr_deriv (by ring)
      have hprod : HasDerivAt (fun τ ↦
            TauCeti.Real.jacobiSn k (√2 * τ) * TauCeti.Real.jacobiDn k (√2 * τ))
          (√2 * TauCeti.Real.jacobiCn k (√2 * t) *
            (TauCeti.Real.jacobiDn k (√2 * t) ^ 2 -
              k ^ 2 * TauCeti.Real.jacobiSn k (√2 * t) ^ 2)) t := by
        exact (hsn_d.mul hdn_d).congr_deriv (by ring)
      have hdn_sq := TauCeti.Real.jacobiDn_sq hk.le (√2 * t)
      have hg2 : HasDerivAt g' (-2 * TauCeti.Real.jacobiCn k (√2 * t) ^ 3) t := by
        have heq : g' = fun τ ↦ -(√2 * (TauCeti.Real.jacobiSn k (√2 * τ) *
            TauCeti.Real.jacobiDn k (√2 * τ))) := by
          ext τ
          dsimp only [g']
          ring
        rw [heq]
        have h := (hprod.const_mul √2).neg
        refine h.congr_deriv ?_
        have hdiff : TauCeti.Real.jacobiDn k (√2 * t) ^ 2 -
            k ^ 2 * TauCeti.Real.jacobiSn k (√2 * t) ^ 2 =
            TauCeti.Real.jacobiCn k (√2 * t) ^ 2 := by
          rw [hdn_sq, hk_sq]
          linarith
        rw [hdiff]
        calc -(√2 * (√2 * TauCeti.Real.jacobiCn k (√2 * t) *
              TauCeti.Real.jacobiCn k (√2 * t) ^ 2))
            = -(√2 * √2) * TauCeti.Real.jacobiCn k (√2 * t) ^ 3 := by ring
          _ = -2 * TauCeti.Real.jacobiCn k (√2 * t) ^ 3 := by
              rw [Real.mul_self_sqrt (by norm_num)]
      exact hg1.prodMk hg2
    · have hle : TauCeti.Real.jacobiCn k (√2 * t) ^ 2 ≤ 1 ^ 2 := by
        rw [one_pow]
        linarith [sq_nonneg (TauCeti.Real.jacobiSn k (√2 * t))]
      exact abs_le_of_pow_two_mul_le (n := 1) (le_refl 1) zero_le_one (by simpa using hle)
  have h0 : f 0 = g 0 := by
    ext
    · simp only [f, g, powerCos_zero (by norm_num : 1 ≤ 2), mul_zero,
        TauCeti.Real.jacobiCn_zero]
    · simp only [f, g, g', deriv_powerCos_zero (by norm_num : 1 ≤ 2), mul_zero,
        TauCeti.Real.jacobiSn_zero, mul_zero, zero_mul, neg_zero]
  have huniq := ODE_solution_unique_univ hv_lip hf_sol hg_sol h0
  exact congrArg Prod.fst (congrFun huniq u)

/-! ### Phase-plane reconstruction and scaled Hamiltonian oscillator -/

/-- Phase-plane coordinate reconstruction: for every integer $n \ge 1$ and every pair
$(c, v) \in \mathbb{R}^2$ satisfying $v^2 + c^{2n} = 1$, there exists a phase
$u \in [0, 4 K_n)$ such that $C_n(u) = c$ and $C_n'(u) = v$. -/
theorem exists_powerCos_deriv_eq {n : ℕ} (hn : 1 ≤ n) {c v : ℝ} (h : v ^ 2 + c ^ (2 * n) = 1) :
    ∃ u ∈ Ico 0 (4 * powerCosQuarterPeriod n),
      powerCos n u = c ∧ deriv (powerCos n) u = v := by
  have hK : 0 < powerCosQuarterPeriod n := powerCosQuarterPeriod_pos hn
  have hc_pow : c ^ (2 * n) ≤ 1 := by linarith [sq_nonneg v]
  have hc_abs : |c| ≤ 1 := by
    refine abs_le_of_pow_two_mul_le hn zero_le_one ?_
    rwa [one_pow]
  have hcIcc : c ∈ Icc (-1 : ℝ) 1 := abs_le.mp hc_abs
  set θ : ℝ := powerArcCos n c
  have hθIcc : θ ∈ Icc 0 (2 * powerCosQuarterPeriod n) := (bijOn_powerArcCos hn).mapsTo hcIcc
  have hcosθ : powerCos n θ = c := powerCos_powerArcCos hn hcIcc
  have hdθ_sq : deriv (powerCos n) θ ^ 2 = v ^ 2 := by
    have hpyth := deriv_powerCos_sq_add_powerCos_pow hn θ
    rw [hcosθ] at hpyth
    linarith
  have hdθ_nonpos : deriv (powerCos n) θ ≤ 0 := by
    rcases eq_or_lt_of_le hθIcc.1 with h0 | hpos
    · rw [← h0, deriv_powerCos_zero hn]
    · rcases eq_or_lt_of_le hθIcc.2 with h2K | hlt
      · have hd2K : deriv (powerCos n) (2 * powerCosQuarterPeriod n) = 0 := by
          have ha := deriv_powerCos_antiperiodic hn 0
          rw [zero_add, deriv_powerCos_zero hn, neg_zero] at ha
          exact ha
        rw [h2K, hd2K]
      · rw [(hasDerivAt_powerCos_of_mem_Ioo hn ⟨hpos, hlt⟩).deriv]
        exact neg_nonpos.mpr (sqrt_nonneg _)
  rcases le_or_gt v 0 with hv | hv
  · refine ⟨θ, ⟨hθIcc.1, by linarith [hθIcc.2]⟩, hcosθ, ?_⟩
    nlinarith
  · have hc_pow_lt : c ^ (2 * n) < 1 := by
      have hv_pos : 0 < v ^ 2 := sq_pos_of_pos hv
      linarith
    have hc_abs_lt : |c| < 1 := abs_lt_one_of_pow_two_mul_lt_one hc_pow_lt
    have hθ_pos : 0 < θ := by
      rw [← powerArcCos_one n]
      exact strictAntiOn_powerArcCos hn hcIcc (by norm_num) (abs_lt.mp hc_abs_lt).2
    have hθ_lt : θ < 2 * powerCosQuarterPeriod n := by
      rw [← powerArcCos_neg_one hn]
      exact strictAntiOn_powerArcCos hn (by norm_num) hcIcc (abs_lt.mp hc_abs_lt).1
    refine ⟨4 * powerCosQuarterPeriod n - θ, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · have heq : 4 * powerCosQuarterPeriod n - θ = -θ + 4 * powerCosQuarterPeriod n := by ring
      rw [heq, powerCos_periodic hn (-θ), powerCos_neg, hcosθ]
    · have h1 : HasDerivAt (fun t ↦ powerCos n (4 * powerCosQuarterPeriod n - t))
          (deriv (powerCos n) (4 * powerCosQuarterPeriod n - θ) * (-1)) θ :=
        (hasDerivAt_powerCos hn (4 * powerCosQuarterPeriod n - θ)).comp θ
          (((hasDerivAt_const θ (4 * powerCosQuarterPeriod n)).sub (hasDerivAt_id θ)).congr_deriv
            (by ring))
      have h2 : HasDerivAt (fun t ↦ powerCos n (4 * powerCosQuarterPeriod n - t))
          (deriv (powerCos n) θ) θ := by
        have heq : (fun t ↦ powerCos n (4 * powerCosQuarterPeriod n - t)) = powerCos n := by
          ext t
          rw [show 4 * powerCosQuarterPeriod n - t = -t + 4 * powerCosQuarterPeriod n by ring,
            powerCos_periodic hn (-t), powerCos_neg]
        rw [heq]
        exact hasDerivAt_powerCos hn θ
      have hd_eq : deriv (powerCos n) (4 * powerCosQuarterPeriod n - θ) =
          -deriv (powerCos n) θ := by
        linarith [h1.unique h2]
      rw [hd_eq]
      nlinarith

private lemma lipschitzOnWith_powerOscillator {n : ℕ} {m A : ℝ} (hm : 0 < m) (hA : 0 ≤ A) :
    LipschitzOnWith
      (max (Real.toNNReal (1 / m))
        (Real.toNNReal ((n : ℝ) * (2 * n - 1 : ℕ) * A ^ (2 * n - 2))))
      (fun p : ℝ × ℝ ↦ (p.2 / m, -(n : ℝ) * p.1 ^ (2 * n - 1)))
      {p : ℝ × ℝ | |p.1| ≤ A} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp q hq
  set K : NNReal := max (Real.toNNReal (1 / m))
    (Real.toNNReal ((n : ℝ) * (2 * n - 1 : ℕ) * A ^ (2 * n - 2)))
  have hp1 : |p.1| ≤ A := hp
  have hq1 : |q.1| ≤ A := hq
  have h1 : dist (p.2 / m) (q.2 / m) ≤ (K : ℝ) * dist p q := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hm, ← one_div_mul_eq_div]
    have hK1 : 1 / m ≤ (K : ℝ) := by
      have hm1 : 1 / m ≤ (Real.toNNReal (1 / m) : ℝ) := by
        rw [Real.coe_toNNReal _ (div_nonneg zero_le_one hm.le)]
      have hmax : Real.toNNReal (1 / m) ≤ K := le_max_left _ _
      exact hm1.trans (by exact_mod_cast hmax)
    have h2_le : |p.2 - q.2| ≤ dist p q := by
      rw [Prod.dist_eq, Real.dist_eq]
      exact le_max_right _ _
    exact mul_le_mul hK1 h2_le (abs_nonneg _) K.val_nonneg
  have hsum_le : |∑ i ∈ Finset.range (2 * n - 1), p.1 ^ i * q.1 ^ (2 * n - 1 - 1 - i)| ≤
      ((2 * n - 1 : ℕ) : ℝ) * A ^ (2 * n - 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range (2 * n - 1), |p.1 ^ i * q.1 ^ (2 * n - 1 - 1 - i)|
        ≤ ∑ _i ∈ Finset.range (2 * n - 1), A ^ (2 * n - 2) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [abs_mul, abs_pow, abs_pow]
          have hle1 : |p.1| ^ i ≤ A ^ i := pow_le_pow_left₀ (abs_nonneg _) hp1 _
          have hle2 : |q.1| ^ (2 * n - 1 - 1 - i) ≤ A ^ (2 * n - 1 - 1 - i) :=
            pow_le_pow_left₀ (abs_nonneg _) hq1 _
          calc |p.1| ^ i * |q.1| ^ (2 * n - 1 - 1 - i)
              ≤ A ^ i * A ^ (2 * n - 1 - 1 - i) :=
                mul_le_mul hle1 hle2 (pow_nonneg (abs_nonneg _) _) (pow_nonneg hA _)
            _ = A ^ (i + (2 * n - 1 - 1 - i)) := (pow_add A _ _).symm
            _ = A ^ (2 * n - 2) := by congr 1; omega
      _ = ((2 * n - 1 : ℕ) : ℝ) * A ^ (2 * n - 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hK2 : (n : ℝ) * (2 * n - 1 : ℕ) * A ^ (2 * n - 2) ≤ (K : ℝ) := by
    have hm2 : (n : ℝ) * (2 * n - 1 : ℕ) * A ^ (2 * n - 2) ≤
        (Real.toNNReal ((n : ℝ) * (2 * n - 1 : ℕ) * A ^ (2 * n - 2)) : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
    have hmax : Real.toNNReal ((n : ℝ) * (2 * n - 1 : ℕ) * A ^ (2 * n - 2)) ≤ K :=
      le_max_right _ _
    exact hm2.trans (by exact_mod_cast hmax)
  have h1_le : |p.1 - q.1| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have h2 : dist (-(n : ℝ) * p.1 ^ (2 * n - 1)) (-(n : ℝ) * q.1 ^ (2 * n - 1)) ≤
      (K : ℝ) * dist p q := by
    rw [Real.dist_eq,
      show -(n : ℝ) * p.1 ^ (2 * n - 1) - -(n : ℝ) * q.1 ^ (2 * n - 1) =
        (-(n : ℝ)) * (p.1 ^ (2 * n - 1) - q.1 ^ (2 * n - 1)) by ring,
      abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), ← geom_sum₂_mul p.1 q.1 (2 * n - 1),
      abs_mul]
    have hmul : |∑ i ∈ Finset.range (2 * n - 1), p.1 ^ i * q.1 ^ (2 * n - 1 - 1 - i)| *
          |p.1 - q.1| ≤
        (((2 * n - 1 : ℕ) : ℝ) * A ^ (2 * n - 2)) * dist p q :=
      mul_le_mul hsum_le h1_le (abs_nonneg _) (by positivity)
    have hmul2 : (n : ℝ) *
          (|∑ i ∈ Finset.range (2 * n - 1), p.1 ^ i * q.1 ^ (2 * n - 1 - 1 - i)| *
            |p.1 - q.1|) ≤
        ((n : ℝ) * (2 * n - 1 : ℕ) * A ^ (2 * n - 2)) * dist p q := by
      have h := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg n)
      linarith
    exact hmul2.trans (mul_le_mul_of_nonneg_right hK2 dist_nonneg)
  rw [Prod.dist_eq]
  exact max_le h1 h2

/-- Exact global solution of the scaled Hamiltonian nonlinear oscillator
$\dot{x} = v / m$, $\dot{v} = -n x^{2n - 1}$ with energy $E > 0$ and mass $m > 0$: every
solution on $\mathbb{R}$ has the amplitude-frequency representation
$x(t) = (2E)^{1/(2n)} C_n\bigl((2E)^{(n - 1)/(2n)} t / \sqrt{m} + \varphi\bigr)$. -/
theorem eq_scaled_powerCos_of_ode {n : ℕ} (hn : 1 ≤ n) {m E : ℝ} (hm : 0 < m) (hE : 0 < E)
    {x v : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (v t / m) t)
    (hv : ∀ t, HasDerivAt v (-(n : ℝ) * x t ^ (2 * n - 1)) t)
    (hinit : v 0 ^ 2 / (2 * m) + x 0 ^ (2 * n) / 2 = E) :
    ∃ φ : ℝ, ∀ t : ℝ,
      x t = (2 * E) ^ (1 / (2 * (n : ℝ))) *
        powerCos n ((2 * E) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) / √m * t + φ) := by
  have hE2 : 0 < 2 * E := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  let H : ℝ → ℝ := fun t ↦ v t ^ 2 / (2 * m) + x t ^ (2 * n) / 2
  have hH_deriv : ∀ t, HasDerivAt H 0 t := by
    intro t
    have h1 : HasDerivAt (fun τ ↦ v τ ^ 2 / (2 * m))
        (2 * v t * (-(n : ℝ) * x t ^ (2 * n - 1)) / (2 * m)) t := by
      have hv2 := (hv t).pow 2
      exact (hv2.div_const (2 * m)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun τ ↦ x τ ^ (2 * n) / 2)
        (((2 * n : ℕ) : ℝ) * x t ^ (2 * n - 1) * (v t / m) / 2) t :=
      ((hx t).pow (2 * n)).div_const 2
    refine (h1.add h2).congr_deriv ?_
    push_cast
    field_simp [hm.ne']
    ring
  have hH_const : ∀ t, H t = E := fun t ↦ by
    have h := is_const_of_deriv_eq_zero (fun τ ↦ (hH_deriv τ).differentiableAt)
      (fun τ ↦ (hH_deriv τ).deriv) t 0
    rw [h]
    exact hinit
  set A : ℝ := (2 * E) ^ (1 / (2 * (n : ℝ)))
  set α : ℝ := (2 * E) ^ (((n : ℝ) - 1) / (2 * (n : ℝ))) / √m
  have hA_pos : 0 < A := rpow_pos_of_pos hE2 _
  have hα_pos : 0 < α := div_pos (rpow_pos_of_pos hE2 _) (sqrt_pos.mpr hm)
  have hA_pow : A ^ (2 * n) = 2 * E := by
    dsimp only [A]
    rw [← rpow_natCast, ← rpow_mul hE2.le]
    push_cast
    rw [one_div_mul_cancel (by positivity), rpow_one]
  have hmAα_sq : (m * A * α) ^ 2 = 2 * m * E := by
    have hAα : A * α = (2 * E) ^ (1 / 2 : ℝ) / √m := by
      dsimp only [A, α]
      rw [mul_div_assoc', ← rpow_add hE2]
      have hexp : 1 / (2 * (n : ℝ)) + ((n : ℝ) - 1) / (2 * (n : ℝ)) = 1 / 2 := by
        field_simp [hn_pos.ne']
        ring
      rw [hexp]
    rw [mul_assoc, mul_pow, hAα, div_pow,
      ← Real.rpow_natCast ((2 * E) ^ (1 / 2 : ℝ)) 2, ← rpow_mul hE2.le]
    norm_num
    rw [sq_sqrt hm.le]
    field_simp [hm.ne']
  have hc₀v₀ : (v 0 / (m * A * α)) ^ 2 + (x 0 / A) ^ (2 * n) = 1 := by
    rw [div_pow, div_pow, hmAα_sq, hA_pow]
    have h1 : v 0 ^ 2 / (2 * m * E) + x 0 ^ (2 * n) / (2 * E) =
        (v 0 ^ 2 / (2 * m) + x 0 ^ (2 * n) / 2) / E := by
      field_simp [hm.ne', hE.ne']
    rw [h1, hinit, div_self hE.ne']
  obtain ⟨φ, _, hφc, hφv⟩ := exists_powerCos_deriv_eq hn hc₀v₀
  refine ⟨φ, fun t ↦ ?_⟩
  let f : ℝ → ℝ × ℝ := fun τ ↦ (x τ, v τ)
  let y : ℝ → ℝ := fun τ ↦ A * powerCos n (α * τ + φ)
  let w : ℝ → ℝ := fun τ ↦ m * A * α * deriv (powerCos n) (α * τ + φ)
  let g : ℝ → ℝ × ℝ := fun τ ↦ (y τ, w τ)
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ p ↦ (p.2 / m, -(n : ℝ) * p.1 ^ (2 * n - 1))
  let S : ℝ → Set (ℝ × ℝ) := fun _ ↦ {p : ℝ × ℝ | |p.1| ≤ A}
  have hF_lip : ∀ τ, LipschitzOnWith
      (max (Real.toNNReal (1 / m))
        (Real.toNNReal ((n : ℝ) * (2 * n - 1 : ℕ) * A ^ (2 * n - 2))))
      (F τ) (S τ) :=
    fun _ ↦ lipschitzOnWith_powerOscillator hm hA_pos.le
  have hf_sol : ∀ τ, HasDerivAt f (F τ (f τ)) τ ∧ f τ ∈ S τ := by
    intro τ
    refine ⟨(hx τ).prodMk (hv τ), ?_⟩
    have hle : x τ ^ (2 * n) ≤ A ^ (2 * n) := by
      have hH := hH_const τ
      have hv_nn : 0 ≤ v τ ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
      rw [hA_pow]
      dsimp only [H] at hH
      linarith
    exact abs_le_of_pow_two_mul_le hn hA_pos.le hle
  have hcoeff : m * A * α ^ 2 = A ^ (2 * n - 1) := by
    have hmul : (m * A * α ^ 2) * (m * A) = A ^ (2 * n - 1) * (m * A) := by
      have hpow_succ : A ^ (2 * n - 1) * A = A ^ (2 * n) := by
        rw [← pow_succ, show 2 * n - 1 + 1 = 2 * n by omega]
      calc (m * A * α ^ 2) * (m * A) = (m * A * α) ^ 2 := by ring
        _ = 2 * m * E := hmAα_sq
        _ = m * A ^ (2 * n) := by rw [hA_pow]; ring
        _ = m * (A ^ (2 * n - 1) * A) := by rw [hpow_succ]
        _ = A ^ (2 * n - 1) * (m * A) := by ring
    exact mul_right_cancel₀ (mul_pos hm hA_pos).ne' hmul
  have hg_sol : ∀ τ, HasDerivAt g (F τ (g τ)) τ ∧ g τ ∈ S τ := by
    intro τ
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s + φ) α τ := by
      simpa [mul_one] using ((hasDerivAt_id τ).const_mul α).add_const φ
    have hy_deriv : HasDerivAt y (w τ / m) τ := by
      have h := ((hasDerivAt_powerCos hn (α * τ + φ)).comp τ hlin).const_mul A
      refine h.congr_deriv ?_
      dsimp only [w]
      field_simp [hm.ne']
    have hw_deriv : HasDerivAt w (-(n : ℝ) * y τ ^ (2 * n - 1)) τ := by
      have h := ((hasDerivAt_deriv_powerCos hn (α * τ + φ)).comp τ hlin).const_mul (m * A * α)
      refine h.congr_deriv ?_
      dsimp only [y]
      calc m * A * α * (-(n : ℝ) * powerCos n (α * τ + φ) ^ (2 * n - 1) * α)
          = -(n : ℝ) * ((m * A * α ^ 2) * powerCos n (α * τ + φ) ^ (2 * n - 1)) := by ring
        _ = -(n : ℝ) * (A ^ (2 * n - 1) * powerCos n (α * τ + φ) ^ (2 * n - 1)) := by
            rw [hcoeff]
        _ = -(n : ℝ) * (A * powerCos n (α * τ + φ)) ^ (2 * n - 1) := by rw [mul_pow]
    refine ⟨hy_deriv.prodMk hw_deriv, ?_⟩
    change |y τ| ≤ A
    dsimp only [y]
    rw [abs_mul, abs_of_pos hA_pos]
    exact mul_le_of_le_one_right hA_pos.le (abs_powerCos_le_one hn _)
  have h0 : f 0 = g 0 := by
    ext
    · dsimp only [f, g, y]
      rw [mul_zero, zero_add, hφc, mul_div_cancel₀ _ hA_pos.ne']
    · dsimp only [f, g, w]
      rw [mul_zero, zero_add, hφv, mul_div_cancel₀ _ (by positivity)]
  have huniq := ODE_solution_unique_univ hF_lip hf_sol hg_sol h0
  exact congrArg Prod.fst (congrFun huniq t)

end Real

end
