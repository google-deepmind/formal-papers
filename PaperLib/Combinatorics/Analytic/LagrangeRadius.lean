module

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Analytic.SaddlePoint

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Analytic Radius, Branch Function, and Convergence of Lagrange Series

This module connects the formal Lagrange inversion series
`g = PowerSeries.lagrangeSeries ψ hψ₀` of a nonnegative-coefficient power series
`ψ : ℝ⟦X⟧` (`HasNonnegCoeffs ψ`, `0 < coeff 0 ψ`, `0 < ψ.radius`) to complex and real
analytic function theory:

1. **Nonnegativity and comparison**: `g` inherits `HasNonnegCoeffs` and dominates rescaled
   coefficients of `ψ`, so `0 < g.radius` implies `0 < ψ.radius`.
2. **Monotonicity and unimodality of `t ↦ t / ψ(t)`**: for `ψ` with at least two positive
   coefficients (`HasTwoPosCoeffs ψ`), if `ψ.tiltedMean τ = 1` at an interior point
   `0 < τ < R₀`, then `t ↦ t / ψ.evalAt t` is strictly increasing on `[0, τ]` and strictly
   decreasing on `[τ, R₀)`, attaining its strict maximum `ρ = τ / ψ.evalAt τ` at `τ`. If
   instead `ψ.tiltedMean ≤ 1` on `(0, R₀)` (or `ψ` is a positive degree-`1` polynomial), then
   `t ↦ t / ψ.evalAt t` is strictly increasing on `[0, R₀)` (respectively `[0, ∞)`).
3. **Exact convergence radius and functional equation**: for `0 < t` with
   `ENNReal.ofReal t < ψ.radius`, Cauchy bounds give `ENNReal.ofReal (t / ψ.evalAt t) ≤ g.radius`.
   Conversely, combining the intermediate value theorem, the complex functional equation
   `g.evalAt z = z * ψ.evalAt (g.evalAt z)`, the analytic inverse function theorem, and the
   Vivanti–Pringsheim singularity theorem shows `ENNReal.ofReal (g.evalAt r) < ψ.radius` for
   all `0 ≤ r` with `ENNReal.ofReal r < g.radius`. Consequently
   `g.radius = ⨆ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal t < ψ.radius),`
   `ENNReal.ofReal (t / ψ.evalAt t)` and `g.evalAt (w / ψ.evalAt w) = w` on
   `g.evalAt '' Metric.ball 0 R_g`.
4. **Critical apex convergence**: when `ψ.tiltedMean τ = 1` with `0 < τ` and
   `ENNReal.ofReal τ < ψ.radius`, `g.radius = ENNReal.ofReal ρ` for `ρ = τ / ψ.evalAt τ`, the
   series `∑ coeff n g * ρ ^ n` converges, `g.evalAt` is continuous on `Metric.closedBall 0 ρ`,
   `g.evalAt ρ = τ`, `g.evalAt (t / ψ.evalAt t) = t` for all `t ∈ Set.Icc 0 τ`, and
   `Tendsto g.evalAt (𝓝[<] ρ) (𝓝 τ)`.

## Main declarations

* `PowerSeries.hasNonnegCoeffs_lagrangeSeries`, `PowerSeries.coeff_succ_lagrangeSeries_ge`,
  `PowerSeries.radius_pos_of_radius_lagrangeSeries_pos`,
  `PowerSeries.hasTwoPosCoeffs_of_tiltedMean_eq`.
* `PowerSeries.hasDerivAt_div_evalAt`, `PowerSeries.deriv_div_evalAt`,
  `PowerSeries.strictMonoOn_div_evalAt_of_tiltedMean_eq`,
  `PowerSeries.strictAntiOn_div_evalAt_of_tiltedMean_eq`,
  `PowerSeries.div_evalAt_lt_of_tiltedMean_eq`, `PowerSeries.div_evalAt_le_of_tiltedMean_eq`,
  `PowerSeries.strictMonoOn_div_evalAt_of_tiltedMean_le_one`,
  `PowerSeries.tiltedMean_lt_one_of_deg_eq_one`,
  `PowerSeries.strictMonoOn_div_evalAt_of_deg_eq_one`.
* `PowerSeries.le_radius_lagrangeSeries`, `PowerSeries.evalAt_lagrangeSeries_lt_radius`,
  `PowerSeries.norm_evalAt_lagrangeSeries_lt_radius`,
  `PowerSeries.evalAt_lagrangeSeries_eq_mul`, `PowerSeries.evalAt_lagrangeSeries_eq_mul_real`,
  `PowerSeries.evalAt_evalAt_lagrangeSeries_ne_zero`, `PowerSeries.evalAt_div_evalAt_eq_id`.
* `PowerSeries.radius_lagrangeSeries_eq_iSup`,
  `PowerSeries.radius_lagrangeSeries_eq_of_tiltedMean_eq`,
  `PowerSeries.summable_coeff_lagrangeSeries_mul_rho_pow`,
  `PowerSeries.continuousOn_evalAt_lagrangeSeries_closedBall`,
  `PowerSeries.evalAt_lagrangeSeries_rho_eq_apex`,
  `PowerSeries.evalAt_lagrangeSeries_div_evalAt`,
  `PowerSeries.tendsto_evalAt_lagrangeSeries_nhdsLT`.

## References

* Víctor J. Maciá, *Galton-Watson processes, simple varieties of trees and Khinchin families*,
  arXiv:2506.18370 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped ENNReal NNReal PowerSeries Topology

namespace PowerSeries

private lemma onOpenDisc_of_ofReal_le {f : ℝ⟦X⟧} {R₀ : ℝ}
    (hR : ENNReal.ofReal R₀ ≤ f.radius) : f.OnOpenDisc R₀ := by
  rw [onOpenDisc_iff]
  intro r hr0 hr
  apply isRestricted_of_lt_radius
  rw [Real.eNorm_eq_ofReal hr0.le]
  exact ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans hr)).mpr hr).trans_le hR

private lemma exists_gt_ofReal_le_radius {f : ℝ⟦X⟧} {t : ℝ}
    (ht : ENNReal.ofReal t < f.radius) :
    ∃ s : ℝ, t < s ∧ ENNReal.ofReal s ≤ f.radius := by
  rcases eq_or_ne f.radius ⊤ with htop | hfin
  · exact ⟨t + 1, lt_add_one t, htop ▸ le_top⟩
  · have hpos : 0 < f.radius.toReal :=
      ENNReal.toReal_pos ((zero_le.trans_lt ht).ne') hfin
    refine ⟨f.radius.toReal, ?_, (ENNReal.ofReal_toReal hfin).le⟩
    rw [← ENNReal.ofReal_lt_ofReal_iff hpos, ENNReal.ofReal_toReal hfin]
    exact ht

/-! ### Nonnegativity, Positivity, and Coefficient Comparison -/

section NonnegAndPos

/-- If `ψ : ℝ⟦X⟧` has nonnegative coefficients and invertible constant term, then
`0 < coeff 0 ψ`. -/
theorem coeff_zero_pos_of_isUnit {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) : 0 < coeff 0 ψ := by
  have hne : coeff 0 ψ ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact hψ₀.ne_zero
  exact lt_of_le_of_ne (coeff_nonneg ψ 0) hne.symm

/-- If `0 < coeff 0 ψ` for `ψ : ℝ⟦X⟧`, then `constantCoeff ψ` is a unit in `ℝ`. -/
theorem isUnit_constantCoeff_of_coeff_zero_pos {ψ : ℝ⟦X⟧} (h0 : 0 < coeff 0 ψ) :
    IsUnit (constantCoeff ψ) := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact h0.ne'.isUnit

/-- **Nonnegativity of Lagrange inversion series**: if `ψ : ℝ⟦X⟧` has nonnegative coefficients
and invertible constant term `hψ₀`, then `lagrangeSeries ψ hψ₀` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_lagrangeSeries {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) : HasNonnegCoeffs (lagrangeSeries ψ hψ₀) := by
  rw [hasNonnegCoeffs_iff]
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_lagrangeSeries]
  | succ n =>
    rw [coeff_succ_lagrangeSeries]
    refine mul_nonneg ?_ (coeff_nonneg (ψ ^ (n + 1)) n)
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, eq_ratCast]
    positivity

private theorem coeff_pow_ge_mul_coeff_zero_pow {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m : ℝ) * coeff 0 ψ ^ (m - 1) * coeff n ψ ≤ coeff n (ψ ^ m) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmul : coeff n (ψ ^ (m + 1)) =
        ∑ p ∈ Finset.antidiagonal n, coeff p.1 (ψ ^ m) * coeff p.2 ψ := by
      rw [pow_succ, coeff_mul]
    have hsub : {(n, 0), (0, n)} ⊆ Finset.antidiagonal n := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp
    have hne : (n, 0) ≠ (0, n) := fun h ↦ by
      have : n = 0 := congrArg Prod.fst h
      omega
    have hsum : coeff n (ψ ^ m) * coeff 0 ψ + coeff 0 (ψ ^ m) * coeff n ψ ≤
        coeff n (ψ ^ (m + 1)) := by
      rw [hmul, ← Finset.sum_pair hne (f := fun p : ℕ × ℕ ↦ coeff p.1 (ψ ^ m) * coeff p.2 ψ)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
        mul_nonneg (coeff_nonneg (ψ ^ m) p.1) (coeff_nonneg ψ p.2)
    have h0m : coeff 0 (ψ ^ m) = coeff 0 ψ ^ m := by
      rw [coeff_zero_eq_constantCoeff_apply, map_pow, coeff_zero_eq_constantCoeff_apply]
    have hpow : coeff 0 ψ ^ (m - 1) * coeff 0 ψ = coeff 0 ψ ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have hstep : (m : ℝ) * coeff 0 ψ ^ m * coeff n ψ + coeff 0 ψ ^ m * coeff n ψ ≤
        coeff n (ψ ^ (m + 1)) := by
      calc (m : ℝ) * coeff 0 ψ ^ m * coeff n ψ + coeff 0 ψ ^ m * coeff n ψ
          = ((m : ℝ) * coeff 0 ψ ^ (m - 1) * coeff n ψ) * coeff 0 ψ +
              coeff 0 (ψ ^ m) * coeff n ψ := by rw [h0m, ← hpow]; ring
        _ ≤ coeff n (ψ ^ m) * coeff 0 ψ + coeff 0 (ψ ^ m) * coeff n ψ := by
            gcongr
            exact coeff_nonneg ψ 0
        _ ≤ coeff n (ψ ^ (m + 1)) := hsum
    simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hstep

/-- **Lower coefficient bound for Lagrange series**: for `ψ : ℝ⟦X⟧` with nonnegative coefficients
and invertible constant term `hψ₀`,
`coeff 0 ψ ^ n * coeff n ψ ≤ coeff (n + 1) (lagrangeSeries ψ hψ₀)` for every `n : ℕ`. -/
theorem coeff_succ_lagrangeSeries_ge {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) (n : ℕ) :
    coeff 0 ψ ^ n * coeff n ψ ≤ coeff (n + 1) (lagrangeSeries ψ hψ₀) := by
  cases n with
  | zero =>
    rw [pow_zero, one_mul, zero_add, coeff_one_lagrangeSeries, coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [coeff_succ_lagrangeSeries]
    have hge := coeff_pow_ge_mul_coeff_zero_pow (ψ := ψ) (m := n + 2) (n := n + 1)
      (by omega) (by omega)
    have hcast : algebraMap ℚ ℝ (1 / ((n + 1 : ℕ) + 1 : ℚ)) = ((n : ℝ) + 2)⁻¹ := by
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
      push_cast
      ring
    rw [hcast]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    calc coeff 0 ψ ^ (n + 1) * coeff (n + 1) ψ
        = ((n : ℝ) + 2)⁻¹ *
            (((n + 2 : ℕ) : ℝ) * coeff 0 ψ ^ (n + 2 - 1) * coeff (n + 1) ψ) := by
          rw [show n + 2 - 1 = n + 1 by omega]
          push_cast
          field_simp [hpos.ne']
      _ ≤ ((n : ℝ) + 2)⁻¹ * coeff (n + 1) (ψ ^ (n + 1 + 1)) := by
          gcongr

/-- If the Lagrange inversion series `lagrangeSeries ψ hψ₀` has positive radius of convergence,
then `ψ` also has positive radius of convergence. -/
theorem radius_pos_of_radius_lagrangeSeries_pos {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) (hg : 0 < (lagrangeSeries ψ hψ₀).radius) :
    0 < ψ.radius := by
  let g := lagrangeSeries ψ hψ₀
  obtain ⟨s, hs0, hs⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hg
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hs0)
  have hres : g.IsRestricted (s : ℝ) :=
    isRestricted_of_lt_radius (by simpa [Real.eNorm_eq_ofReal hs_pos.le] using hs)
  obtain ⟨C, -, hC⟩ := hres.exists_nonneg_norm_coeff_mul_pow_le
  have h0 : 0 < coeff 0 ψ := coeff_zero_pos_of_isUnit hψ₀
  have hbound : ∀ n : ℕ, ‖coeff n ψ‖ * (coeff 0 ψ * s : ℝ) ^ n ≤ C / s := fun n ↦ by
    have hgn : 0 ≤ coeff (n + 1) g := (hasNonnegCoeffs_lagrangeSeries hψ₀).coeff_nonneg (n + 1)
    have hCn := hC (n + 1)
    rw [Real.norm_of_nonneg hgn, abs_of_pos hs_pos] at hCn
    rw [Real.norm_of_nonneg (coeff_nonneg ψ n), mul_pow, mul_left_comm, ← mul_assoc]
    calc (coeff 0 ψ ^ n * coeff n ψ) * (s : ℝ) ^ n
        ≤ coeff (n + 1) g * (s : ℝ) ^ n := by
          gcongr
          exact coeff_succ_lagrangeSeries_ge hψ₀ n
      _ = coeff (n + 1) g * (s : ℝ) ^ (n + 1) / s := by
          rw [pow_succ]
          field_simp [hs_pos.ne']
      _ ≤ C / s := by gcongr
  let r : ℝ≥0 := ⟨coeff 0 ψ * s, by positivity⟩
  have hr_pos : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (mul_pos h0 hs_pos))
  exact hr_pos.trans_le (le_radius_of_bound (C / s) hbound)

/-- If `ψ : ℝ⟦X⟧` has nonnegative coefficients, `0 < coeff 0 ψ`, and `ψ.OnOpenDisc R₀`, then
`0 < ψ.evalAt r` for every `0 ≤ r < R₀`. -/
theorem evalAt_pos_of_coeff_zero_pos {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ] {R₀ r : ℝ}
    (h0 : 0 < coeff 0 ψ) (hψ : ψ.OnOpenDisc R₀) (hr0 : 0 ≤ r) (hr : r < R₀) :
    0 < ψ.evalAt r := by
  have hle := coeff_mul_pow_le_evalAt hψ hr0 hr 0
  rw [pow_zero, mul_one] at hle
  exact h0.trans_le hle

private lemma tiltedMean_gt_one_of_coeff_zero_eq_zero {ψ : ℝ⟦X⟧} [HasTwoPosCoeffs ψ]
    {R₀ t : ℝ} (hψ : ψ.OnOpenDisc R₀) (h0 : coeff 0 ψ = 0) (ht0 : 0 < t) (htR : t < R₀) :
    1 < ψ.tiltedMean t := by
  have hψt : 0 < ψ.evalAt t := evalAt_pos_of_hasTwoPosCoeffs hψ ht0 htR
  have ht_abs : |t| < R₀ := by rwa [abs_of_pos ht0]
  have hdiff : HasSum (fun n : ℕ ↦ ((n : ℝ) - 1) * coeff n ψ * t ^ n)
      (t * (d⁄dX ψ).evalAt t - ψ.evalAt t) := by
    have h1 := hψ.hasSum_mul_evalAt_derivative ht_abs
    have h0' : HasSum (fun n : ℕ ↦ coeff n ψ * t ^ n) (ψ.evalAt t) := by
      convert hψ.hasSum_evalAt (by rwa [Real.norm_eq_abs]) using 1
    refine (h1.sub h0').congr_fun fun n ↦ ?_
    ring
  obtain ⟨_, ⟨i, j, hij, hi, hj⟩⟩ := hasTwoPosCoeffs_iff.mp ‹HasTwoPosCoeffs ψ›
  have hi0 : i ≠ 0 := fun h ↦ by simp [h, h0] at hi
  have hj0 : j ≠ 0 := fun h ↦ by simp [h, h0] at hj
  obtain ⟨m, hm2, hm_pos⟩ : ∃ m : ℕ, 2 ≤ m ∧ 0 < coeff m ψ := by
    by_cases hi1 : i = 1
    · exact ⟨j, by omega, hj⟩
    · exact ⟨i, by omega, hi⟩
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ ((n : ℝ) - 1) * coeff n ψ * t ^ n := fun n ↦ by
    rcases n with _ | _ | n
    · simp [h0]
    · simp
    · have : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      exact mul_nonneg (mul_nonneg this (coeff_nonneg ψ _)) (pow_nonneg ht0.le _)
  have hterm_pos : 0 < ((m : ℝ) - 1) * coeff m ψ * t ^ m := by
    have hm_gt : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    positivity
  have hsum_pos : 0 < t * (d⁄dX ψ).evalAt t - ψ.evalAt t := by
    rw [← hdiff.tsum_eq]
    exact hdiff.summable.tsum_pos hterm_nonneg m hterm_pos
  rw [tiltedMean_def, one_lt_div hψt]
  linarith

/-- If `[HasTwoPosCoeffs ψ]`, `ψ.OnOpenDisc R₀`, `0 < τ < R₀`, and `ψ.tiltedMean τ = 1`, then
necessarily `0 < coeff 0 ψ`. -/
theorem coeff_zero_pos_of_tiltedMean_eq {ψ : ℝ⟦X⟧} [HasTwoPosCoeffs ψ] {R₀ τ : ℝ}
    (hψ : ψ.OnOpenDisc R₀) (hτ0 : 0 < τ) (hτR : τ < R₀) (hmean : ψ.tiltedMean τ = 1) :
    0 < coeff 0 ψ := by
  by_contra hle
  push Not at hle
  have h0 : coeff 0 ψ = 0 := le_antisymm hle (coeff_nonneg ψ 0)
  have hgt := tiltedMean_gt_one_of_coeff_zero_eq_zero hψ h0 hτ0 hτR
  linarith

/-- If `[HasTwoPosCoeffs ψ]`, `ψ.OnOpenDisc R₀`, `0 < τ < R₀`, and `ψ.tiltedMean τ = 1`, then
`constantCoeff ψ` is a unit in `ℝ`. -/
theorem isUnit_constantCoeff_of_tiltedMean_eq {ψ : ℝ⟦X⟧} [HasTwoPosCoeffs ψ] {R₀ τ : ℝ}
    (hψ : ψ.OnOpenDisc R₀) (hτ0 : 0 < τ) (hτR : τ < R₀) (hmean : ψ.tiltedMean τ = 1) :
    IsUnit (constantCoeff ψ) :=
  isUnit_constantCoeff_of_coeff_zero_pos (coeff_zero_pos_of_tiltedMean_eq hψ hτ0 hτR hmean)

/-- If `ψ : ℝ⟦X⟧` has nonnegative coefficients, `IsUnit (constantCoeff ψ)`, and
`ψ.tiltedMean τ = 1` at some `0 < τ < R₀` where `ψ.OnOpenDisc R₀`, then `ψ` necessarily has at
least two positive coefficients (`HasTwoPosCoeffs ψ`). -/
theorem hasTwoPosCoeffs_of_tiltedMean_eq {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {R₀ τ : ℝ} (hψ : ψ.OnOpenDisc R₀) (hτ0 : 0 < τ)
    (hτR : τ < R₀) (hmean : ψ.tiltedMean τ = 1) : HasTwoPosCoeffs ψ := by
  have h0 : 0 < coeff 0 ψ := coeff_zero_pos_of_isUnit hψ₀
  have hψτ : 0 < ψ.evalAt τ := evalAt_pos_of_coeff_zero_pos h0 hψ hτ0.le hτR
  have hτ_abs : |τ| < R₀ := by rwa [abs_of_pos hτ0]
  have hdiff : HasSum (fun n : ℕ ↦ ((n : ℝ) - 1) * coeff n ψ * τ ^ n) 0 := by
    have h1 := hψ.hasSum_mul_evalAt_derivative hτ_abs
    have h0' : HasSum (fun n : ℕ ↦ coeff n ψ * τ ^ n) (ψ.evalAt τ) := by
      convert hψ.hasSum_evalAt (by rwa [Real.norm_eq_abs]) using 1
    have heq : τ * (d⁄dX ψ).evalAt τ - ψ.evalAt τ = 0 := by
      rw [tiltedMean_def, div_eq_one_iff_eq hψτ.ne'] at hmean
      exact sub_eq_zero.mpr hmean
    refine heq ▸ (h1.sub h0').congr_fun fun n ↦ ?_
    ring
  rw [← hasSum_nat_add_iff' 2] at hdiff
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_sub,
    neg_mul, one_mul, pow_zero, mul_one, Nat.cast_one, sub_self, zero_mul, add_zero] at hdiff
  have hpos_sum : 0 < ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) * coeff (n + 2) ψ * τ ^ (n + 2) := by
    rw [hdiff.tsum_eq]
    simpa using h0
  by_contra hnot
  rw [hasTwoPosCoeffs_iff] at hnot
  push Not at hnot
  have hzero : ∀ n : ℕ, coeff (n + 2) ψ = 0 := fun n ↦ by
    by_contra hne
    have hpos : 0 < coeff (n + 2) ψ := lt_of_le_of_ne (coeff_nonneg ψ (n + 2)) (Ne.symm hne)
    exact (hnot ‹HasNonnegCoeffs ψ› 0 (n + 2) (by omega) h0).not_gt hpos
  have htsum0 : ∑' n : ℕ, (((n + 2 : ℕ) : ℝ) - 1) * coeff (n + 2) ψ * τ ^ (n + 2) = 0 := by
    simp [hzero]
  linarith

end NonnegAndPos

/-! ### Monotonicity and Unimodality of `t ↦ t / ψ(t)` -/

section DivEvalAt

/-- Derivative of `x ↦ x / ψ.evalAt x` in terms of Hayman's tilted mean `ψ.tiltedMean`. -/
theorem hasDerivAt_div_evalAt {ψ : ℝ⟦X⟧} {R₀ t : ℝ} (hψ : ψ.OnOpenDisc R₀)
    (ht : |t| < R₀) (hψt : ψ.evalAt t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ x / ψ.evalAt x) ((1 - ψ.tiltedMean t) / ψ.evalAt t) t := by
  refine ((hasDerivAt_id t).div (hψ.hasDerivAt_evalAt ht) hψt).congr_deriv ?_
  rw [tiltedMean_def]
  simp only [id_eq]
  field_simp [hψt]

/-- `deriv` companion to `PowerSeries.hasDerivAt_div_evalAt`. -/
theorem deriv_div_evalAt {ψ : ℝ⟦X⟧} {R₀ t : ℝ} (hψ : ψ.OnOpenDisc R₀)
    (ht : |t| < R₀) (hψt : ψ.evalAt t ≠ 0) :
    deriv (fun x : ℝ ↦ x / ψ.evalAt x) t = (1 - ψ.tiltedMean t) / ψ.evalAt t :=
  (hasDerivAt_div_evalAt hψ ht hψt).deriv

/-- **Left-branch monotonicity of `t ↦ t / ψ(t)`**: if `[HasTwoPosCoeffs ψ]`, `ψ.OnOpenDisc R₀`,
`0 < τ < R₀`, and `ψ.tiltedMean τ = 1`, then `t ↦ t / ψ.evalAt t` is strictly increasing on
`Set.Icc 0 τ`. -/
theorem strictMonoOn_div_evalAt_of_tiltedMean_eq {ψ : ℝ⟦X⟧} [HasTwoPosCoeffs ψ] {R₀ τ : ℝ}
    (hψ : ψ.OnOpenDisc R₀) (hτ0 : 0 < τ) (hτR : τ < R₀) (hmean : ψ.tiltedMean τ = 1) :
    StrictMonoOn (fun t : ℝ ↦ t / ψ.evalAt t) (Set.Icc 0 τ) := by
  have h0 : 0 < coeff 0 ψ := coeff_zero_pos_of_tiltedMean_eq hψ hτ0 hτR hmean
  have hpos : ∀ t ∈ Set.Icc 0 τ, 0 < ψ.evalAt t := fun t ht ↦
    evalAt_pos_of_coeff_zero_pos h0 hψ ht.1 (ht.2.trans_lt hτR)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 τ) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have ht_abs : |t| < R₀ := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans_lt hτR
    exact (hasDerivAt_div_evalAt hψ ht_abs (hpos t ht).ne').continuousAt.continuousWithinAt
  · rw [interior_Icc] at ht
    have ht_abs : |t| < R₀ := by
      rw [abs_of_pos ht.1]
      exact ht.2.trans hτR
    have hψt : 0 < ψ.evalAt t := hpos t (Set.Ioo_subset_Icc_self ht)
    rw [deriv_div_evalAt hψ ht_abs hψt.ne']
    have hlt : ψ.tiltedMean t < 1 := by
      rw [← hmean]
      exact strictMonoOn_tiltedMean hψ ⟨ht.1, ht.2.trans hτR⟩ ⟨hτ0, hτR⟩ ht.2
    exact div_pos (sub_pos.mpr hlt) hψt

/-- **Right-branch monotonicity of `t ↦ t / ψ(t)`**: if `[HasTwoPosCoeffs ψ]`, `ψ.OnOpenDisc R₀`,
`0 < τ < R₀`, and `ψ.tiltedMean τ = 1`, then `t ↦ t / ψ.evalAt t` is strictly decreasing on
`Set.Ico τ R₀`. -/
theorem strictAntiOn_div_evalAt_of_tiltedMean_eq {ψ : ℝ⟦X⟧} [HasTwoPosCoeffs ψ] {R₀ τ : ℝ}
    (hψ : ψ.OnOpenDisc R₀) (hτ0 : 0 < τ) (hτR : τ < R₀) (hmean : ψ.tiltedMean τ = 1) :
    StrictAntiOn (fun t : ℝ ↦ t / ψ.evalAt t) (Set.Ico τ R₀) := by
  have h0 : 0 < coeff 0 ψ := coeff_zero_pos_of_tiltedMean_eq hψ hτ0 hτR hmean
  have hpos : ∀ t ∈ Set.Ico τ R₀, 0 < ψ.evalAt t := fun t ht ↦
    evalAt_pos_of_coeff_zero_pos h0 hψ (hτ0.le.trans ht.1) ht.2
  refine strictAntiOn_of_deriv_neg (convex_Ico τ R₀) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have ht_abs : |t| < R₀ := by
      rw [abs_of_pos (hτ0.trans_le ht.1)]
      exact ht.2
    exact (hasDerivAt_div_evalAt hψ ht_abs (hpos t ht).ne').continuousAt.continuousWithinAt
  · rw [interior_Ico] at ht
    have ht_pos : 0 < t := hτ0.trans ht.1
    have ht_abs : |t| < R₀ := by
      rw [abs_of_pos ht_pos]
      exact ht.2
    have hψt : 0 < ψ.evalAt t := hpos t (Set.Ioo_subset_Ico_self ht)
    rw [deriv_div_evalAt hψ ht_abs hψt.ne']
    have hgt : 1 < ψ.tiltedMean t := by
      rw [← hmean]
      exact strictMonoOn_tiltedMean hψ ⟨hτ0, hτR⟩ ⟨ht_pos, ht.2⟩ ht.1
    exact div_neg_of_neg_of_pos (sub_neg.mpr hgt) hψt

/-- **Strict global unimodal maximum**: under the hypotheses of
`strictMonoOn_div_evalAt_of_tiltedMean_eq`, `t / ψ.evalAt t < τ / ψ.evalAt τ` for every
`t ∈ Set.Ico 0 R₀` with `t ≠ τ`. -/
theorem div_evalAt_lt_of_tiltedMean_eq {ψ : ℝ⟦X⟧} [HasTwoPosCoeffs ψ] {R₀ τ t : ℝ}
    (hψ : ψ.OnOpenDisc R₀) (hτ0 : 0 < τ) (hτR : τ < R₀) (hmean : ψ.tiltedMean τ = 1)
    (ht : t ∈ Set.Ico 0 R₀) (hne : t ≠ τ) :
    t / ψ.evalAt t < τ / ψ.evalAt τ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_div_evalAt_of_tiltedMean_eq hψ hτ0 hτR hmean
      ⟨ht.1, hlt.le⟩ ⟨hτ0.le, le_rfl⟩ hlt
  · exact strictAntiOn_div_evalAt_of_tiltedMean_eq hψ hτ0 hτR hmean
      ⟨le_rfl, hτR⟩ ⟨hgt.le, ht.2⟩ hgt

/-- **Global unimodal maximum**: under the hypotheses of
`strictMonoOn_div_evalAt_of_tiltedMean_eq`, `t / ψ.evalAt t ≤ τ / ψ.evalAt τ` for every
`t ∈ Set.Ico 0 R₀`. -/
theorem div_evalAt_le_of_tiltedMean_eq {ψ : ℝ⟦X⟧} [HasTwoPosCoeffs ψ] {R₀ τ t : ℝ}
    (hψ : ψ.OnOpenDisc R₀) (hτ0 : 0 < τ) (hτR : τ < R₀) (hmean : ψ.tiltedMean τ = 1)
    (ht : t ∈ Set.Ico 0 R₀) :
    t / ψ.evalAt t ≤ τ / ψ.evalAt τ := by
  rcases eq_or_ne t τ with rfl | hne
  · exact le_rfl
  · exact (div_evalAt_lt_of_tiltedMean_eq hψ hτ0 hτR hmean ht hne).le

/-- If `[HasTwoPosCoeffs ψ]`, `ψ.OnOpenDisc R₀`, and `ψ.tiltedMean ≤ 1` on `Set.Ioo 0 R₀`, then
in fact `ψ.tiltedMean t < 1` for every `t ∈ Set.Ioo 0 R₀`. -/
theorem tiltedMean_lt_one_of_tiltedMean_le_one {ψ : ℝ⟦X⟧} [HasTwoPosCoeffs ψ] {R₀ : ℝ}
    (hψ : ψ.OnOpenDisc R₀) (hle : ∀ t ∈ Set.Ioo 0 R₀, ψ.tiltedMean t ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 R₀) : ψ.tiltedMean t < 1 := by
  let t' : ℝ := (t + R₀) / 2
  have htt' : t < t' := by dsimp only [t']; linarith [ht.2]
  have ht' : t' ∈ Set.Ioo 0 R₀ := ⟨by dsimp only [t']; linarith [ht.1, ht.2],
    by dsimp only [t']; linarith [ht.2]⟩
  exact (strictMonoOn_tiltedMean hψ ht ht' htt').trans_le (hle t' ht')

/-- **Monotonicity in the subcritical regime**: if `[HasTwoPosCoeffs ψ]`, `ψ.OnOpenDisc R₀`, and
`ψ.tiltedMean t ≤ 1` for all `t ∈ Set.Ioo 0 R₀`, then `t ↦ t / ψ.evalAt t` is strictly increasing
on `Set.Ico 0 R₀`. -/
theorem strictMonoOn_div_evalAt_of_tiltedMean_le_one {ψ : ℝ⟦X⟧} [HasTwoPosCoeffs ψ] {R₀ : ℝ}
    (hψ : ψ.OnOpenDisc R₀) (hle : ∀ t ∈ Set.Ioo 0 R₀, ψ.tiltedMean t ≤ 1) :
    StrictMonoOn (fun t : ℝ ↦ t / ψ.evalAt t) (Set.Ico 0 R₀) := by
  rcases le_or_gt R₀ 0 with hR₀ | hR₀
  · rw [Set.Ico_eq_empty (not_lt.mpr hR₀)]
    exact Set.subsingleton_empty.strictMonoOn _
  have h0 : 0 < coeff 0 ψ := by
    by_contra hle0
    push Not at hle0
    have h0eq : coeff 0 ψ = 0 := le_antisymm hle0 (coeff_nonneg ψ 0)
    have hmid : R₀ / 2 ∈ Set.Ioo 0 R₀ := ⟨half_pos hR₀, half_lt_self hR₀⟩
    have hgt := tiltedMean_gt_one_of_coeff_zero_eq_zero hψ h0eq hmid.1 hmid.2
    linarith [hle (R₀ / 2) hmid]
  have hpos : ∀ t ∈ Set.Ico 0 R₀, 0 < ψ.evalAt t := fun t ht ↦
    evalAt_pos_of_coeff_zero_pos h0 hψ ht.1 ht.2
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 R₀) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have ht_abs : |t| < R₀ := by rw [abs_of_nonneg ht.1]; exact ht.2
    exact (hasDerivAt_div_evalAt hψ ht_abs (hpos t ht).ne').continuousAt.continuousWithinAt
  · rw [interior_Ico] at ht
    have ht_abs : |t| < R₀ := by rw [abs_of_pos ht.1]; exact ht.2
    have hψt : 0 < ψ.evalAt t := hpos t (Set.Ioo_subset_Ico_self ht)
    rw [deriv_div_evalAt hψ ht_abs hψt.ne']
    exact div_pos (sub_pos.mpr (tiltedMean_lt_one_of_tiltedMean_le_one hψ hle ht)) hψt

private lemma evalAt_of_deg_le_one {ψ : ℝ⟦X⟧} (hdeg : ∀ n ≥ 2, coeff n ψ = 0) (t : ℝ) :
    ψ.evalAt t = coeff 0 ψ + coeff 1 ψ * t := by
  rw [evalAt_def]
  have hsum : HasSum (fun n : ℕ ↦ coeff n ψ • t ^ n) (coeff 0 ψ + coeff 1 ψ * t) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, smul_eq_mul,
      mul_one, pow_one]
    have hzero : (fun n : ℕ ↦ coeff (n + 2) ψ * t ^ (n + 2)) = 0 := by
      ext n
      rw [Pi.zero_apply, hdeg (n + 2) (by omega), zero_mul]
    rw [hzero, sub_self]
    exact hasSum_zero
  exact hsum.tsum_eq

private lemma evalAt_deriv_of_deg_le_one {ψ : ℝ⟦X⟧} (hdeg : ∀ n ≥ 2, coeff n ψ = 0) (t : ℝ) :
    (d⁄dX ψ).evalAt t = coeff 1 ψ := by
  rw [evalAt_def]
  have hsum : HasSum (fun n : ℕ ↦ coeff n (d⁄dX ψ) • t ^ n) (coeff 1 ψ) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, coeff_derivative, Nat.cast_zero, zero_add,
      mul_one, pow_zero, smul_eq_mul]
    have hzero : (fun n : ℕ ↦ coeff (n + 1 + 1) ψ * (↑(n + 1) + 1 : ℝ) * t ^ (n + 1)) = 0 := by
      ext n
      rw [Pi.zero_apply, hdeg (n + 1 + 1) (by omega), zero_mul, zero_mul]
    rw [hzero, sub_self]
    exact hasSum_zero
  exact hsum.tsum_eq

/-- **Subcriticality of positive degree-`1` polynomials**: if `0 < coeff 0 ψ`, `0 < coeff 1 ψ`,
and `coeff n ψ = 0` for all `n ≥ 2`, then `ψ.tiltedMean t < 1` for every `t ≥ 0`. -/
theorem tiltedMean_lt_one_of_deg_eq_one {ψ : ℝ⟦X⟧} (h0 : 0 < coeff 0 ψ) (h1 : 0 < coeff 1 ψ)
    (hdeg : ∀ n ≥ 2, coeff n ψ = 0) {t : ℝ} (ht : 0 ≤ t) :
    ψ.tiltedMean t < 1 := by
  rw [tiltedMean_def, evalAt_of_deg_le_one hdeg, evalAt_deriv_of_deg_le_one hdeg]
  have hden : 0 < coeff 0 ψ + coeff 1 ψ * t := add_pos_of_pos_of_nonneg h0 (mul_nonneg h1.le ht)
  rw [div_lt_one hden]
  linarith

/-- **Global monotonicity for positive degree-`1` polynomials**: if `0 < coeff 0 ψ`,
`0 < coeff 1 ψ`, and `coeff n ψ = 0` for all `n ≥ 2`, then `t ↦ t / ψ.evalAt t` is strictly
increasing on `Set.Ici 0`. -/
theorem strictMonoOn_div_evalAt_of_deg_eq_one {ψ : ℝ⟦X⟧} (h0 : 0 < coeff 0 ψ)
    (h1 : 0 < coeff 1 ψ) (hdeg : ∀ n ≥ 2, coeff n ψ = 0) :
    StrictMonoOn (fun t : ℝ ↦ t / ψ.evalAt t) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [evalAt_of_deg_le_one hdeg t₁, evalAt_of_deg_le_one hdeg t₂]
  have hd₁ : 0 < coeff 0 ψ + coeff 1 ψ * t₁ :=
    add_pos_of_pos_of_nonneg h0 (mul_nonneg h1.le ht₁)
  have hd₂ : 0 < coeff 0 ψ + coeff 1 ψ * t₂ :=
    add_pos_of_pos_of_nonneg h0 (mul_nonneg h1.le ht₂)
  rw [div_lt_div_iff₀ hd₁ hd₂]
  nlinarith

end DivEvalAt

/-! ### Radius Lower Bound, Open-Disc Range, and Functional Equation -/

section RadiusAndFunctionalEq

private lemma onOpenDisc_evalAt_pow {R₀ : ℝ} (f : ℝ⟦X⟧) (hf : f.OnOpenDisc R₀)
    {z : ℂ} (hz : ‖z‖ < R₀) (k : ℕ) :
    (f ^ k).evalAt z = f.evalAt z ^ k := by
  induction k with
  | zero => simp [evalAt_one]
  | succ k ih =>
    rw [pow_succ, (hf.pow k).evalAt_mul hf hz, ih, pow_succ]

private lemma onOpenDisc_evalAt_pow_real {R₀ : ℝ} (f : ℝ⟦X⟧) (hf : f.OnOpenDisc R₀)
    {r : ℝ} (hr : ‖r‖ < R₀) (k : ℕ) :
    (f ^ k).evalAt r = f.evalAt r ^ k := by
  induction k with
  | zero => simp [evalAt_one]
  | succ k ih =>
    rw [pow_succ, (hf.pow k).evalAt_mul hf hr, ih, pow_succ]

/-- **Cauchy lower bound on the convergence radius of a Lagrange series**: if `ψ : ℝ⟦X⟧` has
nonnegative coefficients, `hψ₀ : IsUnit (constantCoeff ψ)`, and `0 < t` with
`ENNReal.ofReal t < ψ.radius`, then
`ENNReal.ofReal (t / ψ.evalAt t) ≤ (lagrangeSeries ψ hψ₀).radius`. -/
theorem le_radius_lagrangeSeries {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {t : ℝ} (ht0 : 0 < t) (ht : ENNReal.ofReal t < ψ.radius) :
    ENNReal.ofReal (t / ψ.evalAt t) ≤ (lagrangeSeries ψ hψ₀).radius := by
  set g := lagrangeSeries ψ hψ₀
  obtain ⟨s, hts, hsR⟩ := exists_gt_ofReal_le_radius ht
  have hψ : ψ.OnOpenDisc s := onOpenDisc_of_ofReal_le hsR
  have h0 : 0 < coeff 0 ψ := coeff_zero_pos_of_isUnit hψ₀
  have hψt : 0 < ψ.evalAt t := evalAt_pos_of_coeff_zero_pos h0 hψ ht0.le hts
  let r : ℝ := t / ψ.evalAt t
  have hr_pos : 0 < r := div_pos ht0 hψt
  let r_nn : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hbound : ∀ n : ℕ, ‖coeff n g‖ * (r_nn : ℝ) ^ n ≤ t := fun n ↦ by
    cases n with
    | zero =>
      simp [g, coeff_zero_eq_constantCoeff_apply, ht0.le]
    | succ n =>
      have hgn : 0 ≤ coeff (n + 1) g := (hasNonnegCoeffs_lagrangeSeries hψ₀).coeff_nonneg (n + 1)
      rw [Real.norm_of_nonneg hgn]
      change coeff (n + 1) g * r ^ (n + 1) ≤ t
      rw [coeff_succ_lagrangeSeries]
      have hpow_disc : (ψ ^ (n + 1)).OnOpenDisc s := hψ.pow (n + 1)
      have hcauchy : coeff n (ψ ^ (n + 1)) ≤ (ψ ^ (n + 1)).evalAt t / t ^ n :=
        coeff_le_evalAt_div_pow hpow_disc ht0 hts n
      rw [onOpenDisc_evalAt_pow_real ψ hψ (by rwa [Real.norm_of_nonneg ht0.le]) (n + 1)] at hcauchy
      have hinv_le : algebraMap ℚ ℝ (1 / (n + 1 : ℚ)) ≤ 1 := by
        simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
        exact div_le_one_of_le₀ (by linarith) (by positivity)
      have hinv_nonneg : 0 ≤ algebraMap ℚ ℝ (1 / (n + 1 : ℚ)) := by
        simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
        positivity
      calc algebraMap ℚ ℝ (1 / (n + 1 : ℚ)) * coeff n (ψ ^ (n + 1)) * r ^ (n + 1)
          ≤ 1 * (ψ.evalAt t ^ (n + 1) / t ^ n) * (t / ψ.evalAt t) ^ (n + 1) := by
            gcongr
            exact coeff_nonneg (ψ ^ (n + 1)) n
        _ = t := by
            rw [one_mul, div_pow, pow_succ t n]
            field_simp [ht0.ne', hψt.ne']
  have hrad := le_radius_of_bound t hbound
  have hr_eq : (r_nn : ℝ≥0∞) = ENNReal.ofReal r := (ENNReal.ofReal_coe_nnreal (p := r_nn)).symm
  rwa [hr_eq] at hrad

private lemma evalAt_lagrangeSeries_eq_mul_of_lt {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {R_g R_ψ : ℝ}
    (hg_disc : (lagrangeSeries ψ hψ₀).OnOpenDisc R_g) (hψ_disc : ψ.OnOpenDisc R_ψ)
    {z : ℂ} (hzR : ‖z‖ < R_g) (hwR : (lagrangeSeries ψ hψ₀).evalAt ‖z‖ < R_ψ) :
    (lagrangeSeries ψ hψ₀).evalAt z = z * ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt z) := by
  set g := lagrangeSeries ψ hψ₀
  have hg_nonneg : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSeries hψ₀
  have hg0 : constantCoeff g = 0 := constantCoeff_lagrangeSeries ψ hψ₀
  let f : ℕ → ℕ → ℂ := fun k n ↦
    ((coeff k ψ : ℝ) : ℂ) * ((coeff n (g ^ k) : ℝ) : ℂ) * z ^ n
  have hnorm : ∀ k n : ℕ, ‖f k n‖ = coeff k ψ * coeff n (g ^ k) * ‖z‖ ^ n := fun k n ↦ by
    simp only [f, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (coeff_nonneg ψ k),
      Real.norm_of_nonneg ((instHasNonnegCoeffsPow g k).coeff_nonneg n)]
  have hrow_norm : ∀ k : ℕ, Summable fun n : ℕ ↦ ‖f k n‖ := fun k ↦ by
    simp_rw [hnorm k]
    have hsum := ((hg_disc.pow k).hasSum_evalAt
      (by rwa [Real.norm_of_nonneg (norm_nonneg z)] : ‖‖z‖‖ < R_g)).summable
    simpa only [smul_eq_mul, mul_assoc] using hsum.mul_left (coeff k ψ)
  have hrow_tsum_norm : ∀ k : ℕ, ∑' n : ℕ, ‖f k n‖ = coeff k ψ * g.evalAt ‖z‖ ^ k := fun k ↦ by
    simp_rw [hnorm k, mul_assoc, tsum_mul_left]
    have hsum := ((hg_disc.pow k).hasSum_evalAt
      (by rwa [Real.norm_of_nonneg (norm_nonneg z)] : ‖‖z‖‖ < R_g)).tsum_eq
    simp only [smul_eq_mul] at hsum
    rw [hsum, onOpenDisc_evalAt_pow_real g hg_disc
      (by rwa [Real.norm_of_nonneg (norm_nonneg z)]) k]
  have houter_norm : Summable fun k : ℕ ↦ ∑' n : ℕ, ‖f k n‖ := by
    simp_rw [hrow_tsum_norm]
    have hg_nn : 0 ≤ g.evalAt ‖z‖ := evalAt_nonneg hg_disc (norm_nonneg z) hzR
    have hsum := (hψ_disc.hasSum_evalAt
      (by rwa [Real.norm_of_nonneg hg_nn] : ‖g.evalAt ‖z‖‖ < R_ψ)).summable
    simpa only [smul_eq_mul] using hsum
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) :=
    (summable_prod_of_nonneg fun p ↦ norm_nonneg _).mpr ⟨hrow_norm, houter_norm⟩
  have hprod : Summable (Function.uncurry f) := Summable.of_norm hprod_norm
  have hrow : ∀ k : ℕ, Summable (f k) := fun k ↦ Summable.of_norm (hrow_norm k)
  have hcol : ∀ n : ℕ, Summable (fun k : ℕ ↦ f k n) := fun n ↦ by
    refine summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ ?_
    have hnk : n < k := by
      simp only [Finset.mem_range, not_lt] at hk
      exact hk
    have hcoeff0 : coeff n (g ^ k) = 0 := coeff_of_lt_order _
      ((Nat.cast_lt.mpr hnk).trans_le (le_order_pow_of_constantCoeff_eq_zero k hg0))
    simp [f, hcoeff0]
  have hcomm := hprod.tsum_comm' hrow hcol
  have hrhs : ∑' k : ℕ, ∑' n : ℕ, f k n = ψ.evalAt (g.evalAt z) := by
    have h1 : ∀ k : ℕ, ∑' n : ℕ, f k n = ((coeff k ψ : ℝ) : ℂ) * g.evalAt z ^ k := fun k ↦ by
      simp only [f, mul_assoc, tsum_mul_left]
      have hgk := ((hg_disc.pow k).hasSum_evalAt hzR).tsum_eq
      simp only [Algebra.smul_def, Complex.coe_algebraMap] at hgk
      rw [hgk, onOpenDisc_evalAt_pow g hg_disc hzR k]
    simp_rw [h1]
    have hgz_norm : ‖g.evalAt z‖ < R_ψ := (norm_evalAt_complex_le hg_disc hzR).trans_lt hwR
    have hsum := (hψ_disc.hasSum_evalAt hgz_norm).tsum_eq
    simpa only [Algebra.smul_def, Complex.coe_algebraMap] using hsum
  have hlhs : ∑' n : ℕ, ∑' k : ℕ, f k n =
      ∑' n : ℕ, ((coeff (n + 1) g : ℝ) : ℂ) * z ^ n := by
    refine tsum_congr fun n ↦ ?_
    have hsum_fin : ∑' k : ℕ, f k n = ∑ k ∈ Finset.range (n + 1), f k n := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hnk : n < k := by
        simp only [Finset.mem_range, not_lt] at hk
        exact hk
      have hcoeff0 : coeff n (g ^ k) = 0 := coeff_of_lt_order _
        ((Nat.cast_lt.mpr hnk).trans_le (le_order_pow_of_constantCoeff_eq_zero k hg0))
      simp [f, hcoeff0]
    rw [hsum_fin]
    have hsub : coeff n (ψ.subst g) = coeff (n + 1) g := by
      have heq := congrArg (coeff (n + 1)) (lagrangeSeries_eq_X_mul_subst ψ hψ₀)
      simpa only [g, coeff_succ_X_mul] using heq.symm
    rw [← hsub, coeff_subst_eq_sum_range ψ hg0 n]
    simp only [f, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  have hmul_z : z * ψ.evalAt (g.evalAt z) =
      ∑' n : ℕ, ((coeff (n + 1) g : ℝ) : ℂ) * z ^ (n + 1) := by
    rw [← hrhs, ← hcomm, hlhs, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']
    ring
  have hg_sum := (hg_disc.hasSum_evalAt hzR).summable
  have hg_split := hg_sum.tsum_eq_zero_add
  have hg0' : coeff 0 g • z ^ 0 = 0 := by
    simp [g, coeff_zero_eq_constantCoeff_apply]
  rw [hg0', zero_add] at hg_split
  rw [hmul_z, evalAt_def g z, hg_split]
  refine tsum_congr fun n ↦ ?_
  simp [Algebra.smul_def]

private lemma analyticOnNhd_evalAt_eball {f : ℝ⟦X⟧} (hf : 0 < f.radius) :
    AnalyticOnNhd ℂ (f.map (algebraMap ℝ ℂ)).evalAt (Metric.eball (0 : ℂ) f.radius) := by
  let fc : ℂ⟦X⟧ := f.map (algebraMap ℝ ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n fc
  have hfc_rad : fc.radius = f.radius := radius_map _ Complex.norm_real
  have hp_rad : p.radius = f.radius := by
    rw [← radius_eq_radius_ofScalars ℂ fc, hfc_rad]
  have hp_pos : 0 < p.radius := hp_rad ▸ hf
  have hsum : fc.evalAt = p.sum := funext fun z ↦ evalAt_eq_ofScalarsSum fc z
  rw [hsum, ← hp_rad]
  exact (p.hasFPowerSeriesOnBall hp_pos).analyticOnNhd

private lemma hasDerivAt_evalAt_complex_of_lt {f : ℝ⟦X⟧} {z : ℂ} (hz : ‖z‖ₑ < f.radius) :
    HasDerivAt (f.map (algebraMap ℝ ℂ)).evalAt ((d⁄dX f).evalAt z) z := by
  let fc : ℂ⟦X⟧ := f.map (algebraMap ℝ ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ coeff n fc
  have hfc_rad : fc.radius = f.radius := radius_map _ Complex.norm_real
  have hp_rad : p.radius = f.radius := by
    rw [← radius_eq_radius_ofScalars ℂ fc, hfc_rad]
  have hp_pos : 0 < p.radius := hp_rad ▸ (zero_le.trans_lt hz)
  have hfp : HasFPowerSeriesOnBall fc.evalAt p 0 f.radius := by
    have hsum : fc.evalAt = p.sum := funext fun w ↦ evalAt_eq_ofScalarsSum fc w
    rw [hsum, ← hp_rad]
    exact p.hasFPowerSeriesOnBall hp_pos
  have hmem : z ∈ Metric.eball (0 : ℂ) f.radius := by
    rwa [Metric.mem_eball, edist_zero_right]
  have han : AnalyticAt ℂ fc.evalAt z := hfp.analyticOnNhd z hmem
  have hderiv : deriv fc.evalAt z = (d⁄dX f).evalAt z := by
    rw [← iteratedDeriv_one]
    have hit := hfp.iteratedDeriv_eq_tsum_descFactorial_mul_pow hz 1
    rw [hit, evalAt_def]
    obtain ⟨R₀, hR₀, hR₀_rad⟩ : ∃ R₀ : ℝ, ‖z‖ < R₀ ∧ ENNReal.ofReal R₀ ≤ f.radius := by
      rcases eq_or_ne f.radius ⊤ with htop | hfin
      · exact ⟨‖z‖ + 1, lt_add_one _, htop ▸ le_top⟩
      · refine ⟨f.radius.toReal, ?_, (ENNReal.ofReal_toReal hfin).le⟩
        have hpos : 0 < f.radius.toReal :=
          ENNReal.toReal_pos ((zero_le.trans_lt hz).ne') hfin
        rwa [← ENNReal.ofReal_lt_ofReal_iff hpos, ENNReal.ofReal_toReal hfin, ofReal_norm]
    have hdf := (onOpenDisc_of_ofReal_le hR₀_rad).derivative
    have hsum_d : Summable fun n : ℕ ↦ coeff n (d⁄dX f) • z ^ n :=
      Summable.of_norm (hdf.summable_norm_smul_pow hR₀)
    have hterm : ∀ n : ℕ,
        ((n + 1 : ℕ).descFactorial 1 : ℂ) * coeff (n + 1) fc * z ^ (n + 1 - 1) =
        coeff n (d⁄dX f) • z ^ n := fun n ↦ by
      rw [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.add_sub_cancel,
        coeff_derivative, Algebra.smul_def, Complex.coe_algebraMap]
      simp only [fc, coeff_map, Complex.coe_algebraMap]
      push_cast
      ring
    have hsum_k : Summable fun k : ℕ ↦
        (k.descFactorial 1 : ℂ) * coeff k fc * z ^ (k - 1) := by
      rw [← summable_nat_add_iff 1]
      exact hsum_d.congr fun n ↦ (hterm n).symm
    rw [hsum_k.tsum_eq_zero_add, Nat.descFactorial_of_lt (by omega : 0 < 1), Nat.cast_zero,
      zero_mul, zero_mul, zero_add]
    exact tsum_congr hterm
  exact hderiv ▸ han.differentiableAt.hasDerivAt

/-- **Open-disc range of the Lagrange inversion branch**: for `[HasNonnegCoeffs ψ]`,
`hψ₀ : IsUnit (constantCoeff ψ)`, and every `0 ≤ r` with
`ENNReal.ofReal r < (lagrangeSeries ψ hψ₀).radius`, we have
`ENNReal.ofReal ((lagrangeSeries ψ hψ₀).evalAt r) < ψ.radius`. -/
theorem evalAt_lagrangeSeries_lt_radius {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ENNReal.ofReal r < (lagrangeSeries ψ hψ₀).radius) :
    ENNReal.ofReal ((lagrangeSeries ψ hψ₀).evalAt r) < ψ.radius := by
  set g := lagrangeSeries ψ hψ₀
  have hg_rad_pos : 0 < g.radius := zero_le.trans_lt hr
  have hψ_rad_pos : 0 < ψ.radius := radius_pos_of_radius_lagrangeSeries_pos hψ₀ hg_rad_pos
  rcases eq_or_ne ψ.radius ⊤ with htop | hfin
  · exact htop ▸ ENNReal.ofReal_lt_top
  set Rψ : ℝ := ψ.radius.toReal
  have hRψ_pos : 0 < Rψ := ENNReal.toReal_pos hψ_rad_pos.ne' hfin
  have hRψ_eq : ψ.radius = ENNReal.ofReal Rψ := (ENNReal.ofReal_toReal hfin).symm
  have hψ_disc : ψ.OnOpenDisc Rψ := onOpenDisc_of_ofReal_le hRψ_eq.ge
  by_contra hnot
  rw [hRψ_eq, ENNReal.ofReal_lt_ofReal_iff hRψ_pos] at hnot
  push Not at hnot
  obtain ⟨R₁, hrR₁, hR₁_rad⟩ := exists_gt_ofReal_le_radius hr
  have hg_disc : g.OnOpenDisc R₁ := onOpenDisc_of_ofReal_le hR₁_rad
  have hg_nonneg : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSeries hψ₀
  have hg0 : g.evalAt (0 : ℝ) = 0 := by
    rw [evalAt_at_zero (A := ℝ), Algebra.algebraMap_self, RingHom.id_apply]
    exact constantCoeff_lagrangeSeries ψ hψ₀
  have hr_pos : 0 < r := by
    rcases hr0.eq_or_lt with rfl | hlt
    · rw [hg0] at hnot; linarith
    · exact hlt
  have hg_cont : ContinuousOn g.evalAt (Set.Icc 0 r) := fun x hx ↦ by
    have hx_abs : |x| < R₁ := by
      rw [abs_of_nonneg hx.1]
      exact hx.2.trans_lt hrR₁
    exact (hg_disc.hasDerivAt_evalAt hx_abs).continuousAt.continuousWithinAt
  obtain ⟨T, hT_mem, hT_eq⟩ :=
    intermediate_value_Icc hr0 hg_cont ⟨by simpa only [hg0] using hRψ_pos.le, hnot⟩
  have hT_pos : 0 < T := by
    rcases hT_mem.1.eq_or_lt with h0 | hlt
    · rw [← h0, hg0] at hT_eq
      linarith
    · exact hlt
  have hTR₁ : T < R₁ := hT_mem.2.trans_lt hrR₁
  have hg_mono : StrictMonoOn g.evalAt (Set.Ico 0 R₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 R₁) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hx_abs : |x| < R₁ := by rw [abs_of_nonneg hx.1]; exact hx.2
      exact (hg_disc.hasDerivAt_evalAt hx_abs).continuousAt.continuousWithinAt
    · rw [interior_Ico] at hx
      have hx_abs : |x| < R₁ := by rw [abs_of_pos hx.1]; exact hx.2
      rw [(hg_disc.hasDerivAt_evalAt hx_abs).deriv]
      have h0ψ : 0 < coeff 0 ψ := coeff_zero_pos_of_isUnit hψ₀
      have hdg0 : 0 < coeff 0 (d⁄dX g) := by
        rw [coeff_derivative]
        simpa [g, coeff_zero_eq_constantCoeff_apply] using h0ψ
      exact evalAt_pos_of_coeff_zero_pos hdg0 hg_disc.derivative hx.1.le hx.2
  have hfeq_ball : ∀ z ∈ Metric.ball (0 : ℂ) T, g.evalAt z = z * ψ.evalAt (g.evalAt z) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzR₁ : ‖z‖ < R₁ := hz.trans hTR₁
    have hgzRψ : g.evalAt ‖z‖ < Rψ := by
      rw [← hT_eq]
      exact hg_mono ⟨norm_nonneg z, hzR₁⟩ ⟨hT_pos.le, hTR₁⟩ hz
    exact evalAt_lagrangeSeries_eq_mul_of_lt hψ₀ hg_disc hψ_disc hzR₁ hgzRψ
  let G : ℂ → ℂ := (g.map (algebraMap ℝ ℂ)).evalAt
  have hG_eq : ∀ z : ℂ, G z = g.evalAt z := fun z ↦ evalAt_map_algebraMap g z
  have hT_eball : ‖(T : ℂ)‖ₑ < g.radius := by
    have hT_enorm : ‖(T : ℂ)‖ₑ = ENNReal.ofReal T := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hT_pos.le]
    rw [hT_enorm]
    exact ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans_lt hrR₁)).mpr hTR₁).trans_le hR₁_rad
  have hG_an : AnalyticAt ℂ G (T : ℂ) :=
    analyticOnNhd_evalAt_eball hg_rad_pos _ (by rwa [Metric.mem_eball, edist_zero_right])
  have hG_deriv : HasDerivAt G (((d⁄dX g).evalAt T : ℝ) : ℂ) (T : ℂ) := by
    simpa only [evalAt_complex_ofReal] using hasDerivAt_evalAt_complex_of_lt hT_eball
  have hdgT_pos : 0 < (d⁄dX g).evalAt T := by
    have hdg0 : 0 < coeff 0 (d⁄dX g) := by
      rw [coeff_derivative]
      simpa [g, coeff_zero_eq_constantCoeff_apply] using coeff_zero_pos_of_isUnit hψ₀
    exact evalAt_pos_of_coeff_zero_pos hdg0 hg_disc.derivative hT_pos.le hTR₁
  have hG_deriv_ne : deriv G (T : ℂ) ≠ 0 := by
    rw [hG_deriv.deriv]
    exact Complex.ofReal_ne_zero.mpr hdgT_pos.ne'
  let H : ℂ → ℂ := hG_an.hasStrictDerivAt.localInverse G (deriv G (T : ℂ)) (T : ℂ) hG_deriv_ne
  have hH_an : AnalyticAt ℂ H (G (T : ℂ)) := hG_an.analyticAt_localInverse hG_deriv_ne
  have hGT_eq : G (T : ℂ) = (Rψ : ℂ) := by rw [hG_eq, evalAt_complex_ofReal, hT_eq]
  have hH_an_Rψ : AnalyticAt ℂ H (Rψ : ℂ) := hGT_eq ▸ hH_an
  have hH_left : ∀ᶠ z in 𝓝 (T : ℂ), H (G z) = z :=
    hG_an.hasStrictDerivAt.eventually_left_inverse hG_deriv_ne
  have hH_Rψ : H (Rψ : ℂ) = (T : ℂ) := by
    rw [← hGT_eq]
    exact hH_left.self_of_nhds
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.eventually_nhds_iff.mp hH_left
  let δ : ℝ := min δ₀ (T / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hT_pos)
  have hδ_lt_T : δ < T := (min_le_right _ _).trans_lt (half_lt_self hT_pos)
  have hH_ball : ∀ z ∈ Metric.ball (T : ℂ) δ, H (G z) = z := fun z hz ↦
    hδ₀_ball (Metric.ball_subset_ball (min_le_left _ _) hz)
  let x₁ : ℝ := T - δ / 2
  have hx₁_pos : 0 < x₁ := by dsimp only [x₁]; linarith
  have hx₁_lt_T : x₁ < T := by dsimp only [x₁]; linarith
  let y₀ : ℝ := g.evalAt x₁
  have hy₀_pos : 0 < y₀ := by
    rw [← hg0]
    exact hg_mono ⟨le_rfl, hr0.trans_lt hrR₁⟩
      ⟨hx₁_pos.le, hx₁_lt_T.trans hTR₁⟩ hx₁_pos
  have hy₀_lt : y₀ < Rψ := by
    rw [← hT_eq]
    exact hg_mono ⟨hx₁_pos.le, hx₁_lt_T.trans hTR₁⟩ ⟨hT_pos.le, hTR₁⟩ hx₁_lt_T
  have hψ_on_Ioo : ∀ y ∈ Set.Ioo y₀ Rψ, ψ.evalAt (y : ℂ) = (y : ℂ) / H (y : ℂ) := by
    intro y hy
    have hg_cont₁ : ContinuousOn g.evalAt (Set.Icc x₁ T) :=
      hg_cont.mono fun x hx ↦ ⟨hx₁_pos.le.trans hx.1, hx.2.trans hT_mem.2⟩
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hx₁_lt_T.le hg_cont₁
      ⟨hy.1.le, (hT_eq ▸ hy.2).le⟩
    have hx_lt_T : x < T := by
      rcases hx_mem.2.eq_or_lt with rfl | hlt
      · linarith [hy.2]
      · exact hlt
    have hx_pos : 0 < x := hx₁_pos.trans_le hx_mem.1
    have hx_ball_T : (x : ℂ) ∈ Metric.ball (T : ℂ) δ := by
      rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hx_lt_T), neg_sub]
      have hx₁_mem := hx_mem.1
      dsimp only [x₁] at hx₁_mem
      linarith
    have hx_ball_0 : (x : ℂ) ∈ Metric.ball (0 : ℂ) T := by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    have hHx : H (y : ℂ) = (x : ℂ) := by
      have hGx : G (x : ℂ) = (y : ℂ) := by rw [hG_eq, evalAt_complex_ofReal, hx_eq]
      rw [← hGx]
      exact hH_ball (x : ℂ) hx_ball_T
    have hfeq := hfeq_ball (x : ℂ) hx_ball_0
    rw [evalAt_complex_ofReal, hx_eq, ← hHx] at hfeq
    have hHy_ne : H (y : ℂ) ≠ 0 := by
      rw [hHx]
      exact Complex.ofReal_ne_zero.mpr hx_pos.ne'
    exact (eq_div_iff hHy_ne).mpr (by linear_combination -hfeq)
  let Φ : ℂ → ℂ := fun w ↦ w / H w
  have hΦ_an : AnalyticAt ℂ Φ (Rψ : ℂ) :=
    analyticAt_id.div hH_an_Rψ (by rw [hH_Rψ]; exact Complex.ofReal_ne_zero.mpr hT_pos.ne')
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := hΦ_an.exists_ball_analyticOnNhd
  let ε : ℝ := min ε₀ ((Rψ - y₀) / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (half_pos (sub_pos.mpr hy₀_lt))
  have hε_lt : ε < Rψ - y₀ := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hy₀_lt))
  have hΦ_ball : AnalyticOnNhd ℂ Φ (Metric.ball (Rψ : ℂ) ε) :=
    hε₀_ball.mono (Metric.ball_subset_ball (min_le_left _ _))
  let Ψ : ℂ → ℂ := (ψ.map (algebraMap ℝ ℂ)).evalAt
  have hΨ_ball : AnalyticOnNhd ℂ Ψ (Metric.ball (0 : ℂ) Rψ) := by
    refine (analyticOnNhd_evalAt_eball hψ_rad_pos).mono fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [Metric.mem_eball, edist_zero_right, hRψ_eq, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hRψ_pos).mpr hw
  let U : Set ℂ := Metric.ball (0 : ℂ) Rψ ∩ Metric.ball (Rψ : ℂ) ε
  have hU_pre : IsPreconnected U :=
    ((convex_ball (0 : ℂ) Rψ).inter (convex_ball (Rψ : ℂ) ε)).isPreconnected
  let x₀ : ℝ := Rψ - ε / 2
  have hx₀_gt : y₀ < x₀ := by dsimp only [x₀]; linarith
  have hx₀_pos : 0 < x₀ := hy₀_pos.trans hx₀_gt
  have hx₀_lt : x₀ < Rψ := by dsimp only [x₀]; linarith
  have hx₀_U : (x₀ : ℂ) ∈ U := by
    refine ⟨?_, ?_⟩
    · rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le]
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show x₀ - Rψ = -(ε / 2) by dsimp only [x₀]; ring, abs_neg,
        abs_of_pos (half_pos hε_pos)]
      linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (x₀ : ℂ), Φ w = Ψ w := by
    let seq : ℕ → ℝ := fun n ↦ x₀ + (ε / 4) / ((n : ℝ) + 1)
    have hseq_tend : Tendsto (fun n : ℕ ↦ (seq n : ℂ)) atTop (𝓝[≠] (x₀ : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ Set.mem_compl_singleton_iff.mpr ?_⟩
      · have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have h0 : Tendsto seq atTop (𝓝 (x₀ + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
        rw [add_zero] at h0
        exact Complex.continuous_ofReal.continuousAt.tendsto.comp h0
      · exact Complex.ofReal_inj.not.mpr (lt_add_of_pos_right x₀ (by positivity)).ne'
    refine hseq_tend.frequently (Eventually.of_forall (fun n ↦ ?_)).frequently
    have hpos_div : 0 < (ε / 4) / ((n : ℝ) + 1) := by positivity
    have hle_div : (ε / 4) / ((n : ℝ) + 1) ≤ ε / 4 :=
      div_le_self (by positivity) (by linarith)
    have hmem : seq n ∈ Set.Ioo y₀ Rψ := by
      dsimp only [seq, x₀] at *
      exact ⟨by linarith, by linarith [hε_pos]⟩
    rw [show Φ (seq n : ℂ) = (seq n : ℂ) / H (seq n : ℂ) from rfl, ← hψ_on_Ioo (seq n) hmem]
    exact (evalAt_map_algebraMap ψ (seq n : ℂ)).symm
  have heqOn : Set.EqOn Φ Ψ U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (hΦ_ball.mono Set.inter_subset_right) (hΨ_ball.mono Set.inter_subset_left) hU_pre hx₀_U hfreq
  let Φ' : ℂ → ℂ := fun w ↦ if ‖w‖ < Rψ then Ψ w else Φ w
  have hΦ'_eq : Φ' =ᶠ[𝓝 (Rψ : ℂ)] Φ := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Metric.ball (Rψ : ℂ) ε, Metric.ball_mem_nhds _ hε_pos, fun w hw ↦ ?_⟩
    dsimp only [Φ']
    split_ifs with hnorm
    · exact (heqOn ⟨by rwa [Metric.mem_ball, dist_zero_right], hw⟩).symm
    · rfl
  have hΦ'_an : AnalyticAt ℂ Φ' (Rψ : ℂ) :=
    (hΦ_ball (Rψ : ℂ) (Metric.mem_ball_self hε_pos)).congr hΦ'_eq.symm
  refine not_exists_analyticAt_radius_of_hasNonnegCoeffs hRψ_pos hRψ_eq ⟨Φ', hΦ'_an, fun x hx ↦ ?_⟩
  have hnorm_x : ‖(x : ℂ)‖ < Rψ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    exact hx.2
  dsimp only [Φ']
  split_ifs
  simp only [Ψ, evalAt_map_algebraMap, evalAt_complex_ofReal]

/-- **Complex open-disc range of the Lagrange inversion branch**: for `[HasNonnegCoeffs ψ]`,
`hψ₀ : IsUnit (constantCoeff ψ)`, and every `z : ℂ` with
`‖z‖ₑ < (lagrangeSeries ψ hψ₀).radius`, we have
`‖(lagrangeSeries ψ hψ₀).evalAt z‖ₑ < ψ.radius`. -/
theorem norm_evalAt_lagrangeSeries_lt_radius {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {z : ℂ}
    (hz : ‖z‖ₑ < (lagrangeSeries ψ hψ₀).radius) :
    ‖(lagrangeSeries ψ hψ₀).evalAt z‖ₑ < ψ.radius := by
  set g := lagrangeSeries ψ hψ₀
  have hg_nonneg : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSeries hψ₀
  have hz_ofReal : ENNReal.ofReal ‖z‖ < g.radius := by rwa [ofReal_norm]
  obtain ⟨R₁, hzR₁, hR₁_rad⟩ := exists_gt_ofReal_le_radius hz_ofReal
  have hg_disc : g.OnOpenDisc R₁ := onOpenDisc_of_ofReal_le hR₁_rad
  have hnorm_le : ‖g.evalAt z‖ ≤ g.evalAt ‖z‖ := norm_evalAt_complex_le hg_disc hzR₁
  have hlt := evalAt_lagrangeSeries_lt_radius hψ₀ (norm_nonneg z) hz_ofReal
  have hen : ‖g.evalAt z‖ₑ ≤ ENNReal.ofReal (g.evalAt ‖z‖) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hnorm_le
  exact hen.trans_lt hlt

/-- **Complex functional equation for Lagrange inversion series**: for `[HasNonnegCoeffs ψ]`,
`hψ₀ : IsUnit (constantCoeff ψ)`, and every `z : ℂ` with
`‖z‖ₑ < (lagrangeSeries ψ hψ₀).radius`,
`(lagrangeSeries ψ hψ₀).evalAt z = z * ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt z)`. -/
theorem evalAt_lagrangeSeries_eq_mul {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {z : ℂ}
    (hz : ‖z‖ₑ < (lagrangeSeries ψ hψ₀).radius) :
    (lagrangeSeries ψ hψ₀).evalAt z = z * ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt z) := by
  set g := lagrangeSeries ψ hψ₀
  have hz_ofReal : ENNReal.ofReal ‖z‖ < g.radius := by rwa [ofReal_norm]
  obtain ⟨R_g, hzR_g, hRg_rad⟩ := exists_gt_ofReal_le_radius hz_ofReal
  have hgz_rad : ENNReal.ofReal (g.evalAt ‖z‖) < ψ.radius :=
    evalAt_lagrangeSeries_lt_radius hψ₀ (norm_nonneg z) hz_ofReal
  have hg_nonneg : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSeries hψ₀
  have hg_disc : g.OnOpenDisc R_g := onOpenDisc_of_ofReal_le hRg_rad
  obtain ⟨R_ψ, hgzR_ψ, hRψ_rad⟩ := exists_gt_ofReal_le_radius hgz_rad
  have hψ_disc : ψ.OnOpenDisc R_ψ := onOpenDisc_of_ofReal_le hRψ_rad
  exact evalAt_lagrangeSeries_eq_mul_of_lt hψ₀ hg_disc hψ_disc hzR_g hgzR_ψ

/-- **Real functional equation for Lagrange inversion series**: for `[HasNonnegCoeffs ψ]`,
`hψ₀ : IsUnit (constantCoeff ψ)`, and every `r : ℝ` with
`‖r‖ₑ < (lagrangeSeries ψ hψ₀).radius`,
`(lagrangeSeries ψ hψ₀).evalAt r = r * ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt r)`. -/
theorem evalAt_lagrangeSeries_eq_mul_real {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {r : ℝ}
    (hr : ‖r‖ₑ < (lagrangeSeries ψ hψ₀).radius) :
    (lagrangeSeries ψ hψ₀).evalAt r = r * ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt r) := by
  have hz : ‖(r : ℂ)‖ₑ < (lagrangeSeries ψ hψ₀).radius := by
    simpa only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs] using hr
  have h := evalAt_lagrangeSeries_eq_mul hψ₀ hz
  simp only [evalAt_complex_ofReal, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Along the convergence disc `‖z‖ₑ < (lagrangeSeries ψ hψ₀).radius`, the outer series
`ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt z)` never vanishes. -/
theorem evalAt_evalAt_lagrangeSeries_ne_zero {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {z : ℂ}
    (hz : ‖z‖ₑ < (lagrangeSeries ψ hψ₀).radius) :
    ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt z) ≠ 0 := by
  intro hzero
  have hmul := evalAt_lagrangeSeries_eq_mul hψ₀ hz
  rw [hzero, mul_zero] at hmul
  rw [hmul, evalAt_at_zero (A := ℂ)] at hzero
  exact (Complex.ofReal_ne_zero.mpr (coeff_zero_pos_of_isUnit hψ₀).ne')
    (by simpa only [Complex.coe_algebraMap, coeff_zero_eq_constantCoeff_apply] using hzero)

/-- **Complex left-inverse identity on the full open disc of convergence**: for every
`w ∈ (fun z : ℂ ↦ g.evalAt z) '' Metric.eball 0 g.radius`, `g.evalAt (w / ψ.evalAt w) = w`. -/
theorem evalAt_div_evalAt_eq_id_eball {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {w : ℂ}
    (hw : w ∈ (fun z : ℂ ↦ (lagrangeSeries ψ hψ₀).evalAt z) ''
      Metric.eball (0 : ℂ) (lagrangeSeries ψ hψ₀).radius) :
    (lagrangeSeries ψ hψ₀).evalAt (w / ψ.evalAt w) = w := by
  rcases hw with ⟨z, hz, rfl⟩
  rw [Metric.mem_eball, edist_zero_right] at hz
  have hmul := evalAt_lagrangeSeries_eq_mul hψ₀ hz
  have hne := evalAt_evalAt_lagrangeSeries_ne_zero hψ₀ hz
  have hdiv : (lagrangeSeries ψ hψ₀).evalAt z / ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt z) = z := by
    calc (lagrangeSeries ψ hψ₀).evalAt z / ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt z)
        = (z * ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt z)) /
            ψ.evalAt ((lagrangeSeries ψ hψ₀).evalAt z) := by rw [← hmul]
      _ = z := mul_div_cancel_right₀ z hne
  rw [hdiv]

/-- **Complex left-inverse identity on the image disc**: if `ENNReal.ofReal R_g ≤ g.radius` and
`w ∈ (fun z : ℂ ↦ g.evalAt z) '' Metric.ball 0 R_g`, then `g.evalAt (w / ψ.evalAt w) = w`. -/
theorem evalAt_div_evalAt_eq_id {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {R_g : ℝ}
    (hRg : ENNReal.ofReal R_g ≤ (lagrangeSeries ψ hψ₀).radius)
    {w : ℂ} (hw : w ∈ (fun z : ℂ ↦ (lagrangeSeries ψ hψ₀).evalAt z) '' Metric.ball 0 R_g) :
    (lagrangeSeries ψ hψ₀).evalAt (w / ψ.evalAt w) = w := by
  rcases hw with ⟨z, hz_ball, rfl⟩
  rw [Metric.mem_ball, dist_zero_right] at hz_ball
  refine evalAt_div_evalAt_eq_id_eball hψ₀ ⟨z, ?_, rfl⟩
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
  exact ((ENNReal.ofReal_lt_ofReal_iff
    (lt_of_le_of_lt (norm_nonneg z) hz_ball)).mpr hz_ball).trans_le hRg

end RadiusAndFunctionalEq

/-! ### Exact Radius Characterization and Boundary Convergence at the Apex -/

section RadiusAndApex

/-- **Variational radius formula for nonnegative Lagrange series**: for `ψ : ℝ⟦X⟧` with
`HasNonnegCoeffs ψ` and `hψ₀ : IsUnit (constantCoeff ψ)`,
`(lagrangeSeries ψ hψ₀).radius = ⨆ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal t < ψ.radius),`
`ENNReal.ofReal (t / ψ.evalAt t)`. -/
theorem radius_lagrangeSeries_eq_iSup {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) :
    (lagrangeSeries ψ hψ₀).radius =
      ⨆ (t : ℝ) (_ : 0 < t ∧ ENNReal.ofReal t < ψ.radius),
        ENNReal.ofReal (t / ψ.evalAt t) := by
  set g := lagrangeSeries ψ hψ₀
  refine le_antisymm ?_ (iSup₂_le fun t ⟨ht0, ht⟩ ↦ le_radius_lagrangeSeries hψ₀ ht0 ht)
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  rcases eq_zero_or_pos r with rfl | hr0
  · simp
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr0
  have hr_ofReal : ENNReal.ofReal (r : ℝ) < g.radius := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hr
  let t : ℝ := g.evalAt (r : ℝ)
  have hg_nonneg : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSeries hψ₀
  obtain ⟨R₁, hrR₁, hR₁_rad⟩ := exists_gt_ofReal_le_radius hr_ofReal
  have hg_disc : g.OnOpenDisc R₁ := onOpenDisc_of_ofReal_le hR₁_rad
  have ht_pos : 0 < t := by
    have h1 : coeff 1 g * (r : ℝ) ^ 1 ≤ g.evalAt (r : ℝ) :=
      coeff_mul_pow_le_evalAt hg_disc hr_pos.le hrR₁ 1
    rw [pow_one, coeff_one_lagrangeSeries, ← coeff_zero_eq_constantCoeff_apply] at h1
    exact (mul_pos (coeff_zero_pos_of_isUnit hψ₀) hr_pos).trans_le h1
  have ht_rad : ENNReal.ofReal t < ψ.radius :=
    evalAt_lagrangeSeries_lt_radius hψ₀ hr_pos.le hr_ofReal
  have hr_enorm : ‖(r : ℝ)‖ₑ < g.radius := by
    simpa only [Real.eNorm_eq_ofReal hr_pos.le] using hr_ofReal
  have hmul : t = (r : ℝ) * ψ.evalAt t := evalAt_lagrangeSeries_eq_mul_real hψ₀ hr_enorm
  obtain ⟨Rψ, htRψ, hRψ_rad⟩ := exists_gt_ofReal_le_radius ht_rad
  have hψt_pos : 0 < ψ.evalAt t := evalAt_pos_of_coeff_zero_pos
    (coeff_zero_pos_of_isUnit hψ₀) (onOpenDisc_of_ofReal_le hRψ_rad) ht_pos.le htRψ
  have hdiv : t / ψ.evalAt t = (r : ℝ) := by
    conv_lhs => arg 1; rw [hmul]
    rw [mul_div_cancel_right₀ _ hψt_pos.ne']
  rw [← ENNReal.ofReal_coe_nnreal, ← hdiv]
  exact le_iSup₂ (f := fun t (_ : 0 < t ∧ ENNReal.ofReal t < ψ.radius) ↦
    ENNReal.ofReal (t / ψ.evalAt t)) t ⟨ht_pos, ht_rad⟩

/-- **Exact Lagrange convergence radius in the critical case**: if `ψ : ℝ⟦X⟧` has nonnegative
coefficients, `hψ₀ : IsUnit (constantCoeff ψ)`, `0 < τ`, `ENNReal.ofReal τ < ψ.radius`, and
`ψ.tiltedMean τ = 1`, then `(lagrangeSeries ψ hψ₀).radius = ENNReal.ofReal (τ / ψ.evalAt τ)`. -/
theorem radius_lagrangeSeries_eq_of_tiltedMean_eq {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1) :
    (lagrangeSeries ψ hψ₀).radius = ENNReal.ofReal (τ / ψ.evalAt τ) := by
  rw [radius_lagrangeSeries_eq_iSup]
  refine le_antisymm (iSup₂_le fun t ⟨ht0, ht⟩ ↦ ?_) ?_
  · obtain ⟨R₀, hmaxR₀, hR₀_rad⟩ :=
      exists_gt_ofReal_le_radius (by rw [ENNReal.ofReal_max]; exact max_lt ht hτ)
    have hψ_disc : ψ.OnOpenDisc R₀ := onOpenDisc_of_ofReal_le hR₀_rad
    have hτR₀ : τ < R₀ := (le_max_right t τ).trans_lt hmaxR₀
    have htR₀ : t < R₀ := (le_max_left t τ).trans_lt hmaxR₀
    have : HasTwoPosCoeffs ψ := hasTwoPosCoeffs_of_tiltedMean_eq hψ₀ hψ_disc hτ0 hτR₀ hmean
    exact ENNReal.ofReal_le_ofReal
      (div_evalAt_le_of_tiltedMean_eq hψ_disc hτ0 hτR₀ hmean ⟨ht0.le, htR₀⟩)
  · exact le_iSup₂ (f := fun t (_ : 0 < t ∧ ENNReal.ofReal t < ψ.radius) ↦
      ENNReal.ofReal (t / ψ.evalAt t)) τ ⟨hτ0, hτ⟩

private lemma rho_pos_of_tiltedMean_eq {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) :
    0 < τ / ψ.evalAt τ := by
  obtain ⟨R₀, hτR₀, hR₀_rad⟩ := exists_gt_ofReal_le_radius hτ
  have hψτ : 0 < ψ.evalAt τ := evalAt_pos_of_coeff_zero_pos
    (coeff_zero_pos_of_isUnit hψ₀) (onOpenDisc_of_ofReal_le hR₀_rad) hτ0.le hτR₀
  exact div_pos hτ0 hψτ

private lemma evalAt_lagrangeSeries_lt_apex {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < τ / ψ.evalAt τ) :
    (lagrangeSeries ψ hψ₀).evalAt r < τ := by
  set g := lagrangeSeries ψ hψ₀
  set ρ : ℝ := τ / ψ.evalAt τ
  have hrad : g.radius = ENNReal.ofReal ρ :=
    radius_lagrangeSeries_eq_of_tiltedMean_eq hψ₀ hτ0 hτ hmean
  have hρ_pos : 0 < ρ := rho_pos_of_tiltedMean_eq hψ₀ hτ0 hτ
  have hg_disc : g.OnOpenDisc ρ := onOpenDisc_of_ofReal_le hrad.ge
  by_contra hnot
  push Not at hnot
  have hg_nonneg : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSeries hψ₀
  have hg0 : g.evalAt (0 : ℝ) = 0 := by
    rw [evalAt_at_zero (A := ℝ), Algebra.algebraMap_self, RingHom.id_apply]
    exact constantCoeff_lagrangeSeries ψ hψ₀
  have hg_cont : ContinuousOn g.evalAt (Set.Icc 0 r) := fun x hx ↦ by
    have hx_abs : |x| < ρ := by
      rw [abs_of_nonneg hx.1]
      exact hx.2.trans_lt hr
    exact (hg_disc.hasDerivAt_evalAt hx_abs).continuousAt.continuousWithinAt
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ :=
    intermediate_value_Icc hr0 hg_cont ⟨by simpa only [hg0] using hτ0.le, hnot⟩
  have hr₀_lt : r₀ < ρ := hr₀_mem.2.trans_lt hr
  have hr₀_enorm : ‖r₀‖ₑ < g.radius := by
    rw [hrad, Real.eNorm_eq_ofReal hr₀_mem.1]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hr₀_lt
  have hmul := evalAt_lagrangeSeries_eq_mul_real hψ₀ hr₀_enorm
  dsimp only [g] at hr₀_eq
  rw [hr₀_eq] at hmul
  obtain ⟨R₀, hτR₀, hR₀_rad⟩ := exists_gt_ofReal_le_radius hτ
  have hψτ_pos : 0 < ψ.evalAt τ := evalAt_pos_of_coeff_zero_pos
    (coeff_zero_pos_of_isUnit hψ₀) (onOpenDisc_of_ofReal_le hR₀_rad) hτ0.le hτR₀
  have hr₀_eq_rho : r₀ = ρ := by
    dsimp only [ρ]
    exact (eq_div_iff hψτ_pos.ne').mpr hmul.symm
  linarith

/-- **Boundary summability at the critical radius**: when `ψ : ℝ⟦X⟧` has nonnegative
coefficients, `hψ₀ : IsUnit (constantCoeff ψ)`, `0 < τ`, `ENNReal.ofReal τ < ψ.radius`, and
`ψ.tiltedMean τ = 1`, the series `∑ coeff n (lagrangeSeries ψ hψ₀) * ρ ^ n` converges at
`ρ = τ / ψ.evalAt τ`. -/
theorem summable_coeff_lagrangeSeries_mul_rho_pow {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1) :
    Summable fun n : ℕ ↦ coeff n (lagrangeSeries ψ hψ₀) * (τ / ψ.evalAt τ) ^ n := by
  set g := lagrangeSeries ψ hψ₀
  set ρ : ℝ := τ / ψ.evalAt τ
  have hρ_pos : 0 < ρ := rho_pos_of_tiltedMean_eq hψ₀ hτ0 hτ
  have hg_nonneg : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSeries hψ₀
  have hrad : g.radius = ENNReal.ofReal ρ :=
    radius_lagrangeSeries_eq_of_tiltedMean_eq hψ₀ hτ0 hτ hmean
  have hg_disc : g.OnOpenDisc ρ := onOpenDisc_of_ofReal_le hrad.ge
  refine summable_of_sum_range_le (c := τ)
    (fun n ↦ mul_nonneg (hg_nonneg.coeff_nonneg n) (pow_nonneg hρ_pos.le n)) fun N ↦ ?_
  let P : ℝ → ℝ := fun r ↦ ∑ n ∈ Finset.range N, coeff n g * r ^ n
  have hP_cont : ContinuousAt P ρ := by fun_prop
  have hP_le : ∀ᶠ r in 𝓝[<] ρ, P r ≤ τ := by
    filter_upwards [Ioo_mem_nhdsLT hρ_pos] with r ⟨hr0, hr⟩
    have hsum := (hg_disc.hasSum_evalAt (by rwa [Real.norm_of_nonneg hr0.le])).summable
    have hle_eval : P r ≤ g.evalAt r := by
      rw [evalAt_def]
      simpa only [P, smul_eq_mul] using hsum.sum_le_tsum (Finset.range N) fun n _ ↦
        smul_nonneg (hg_nonneg.coeff_nonneg n) (pow_nonneg hr0.le n)
    exact hle_eval.trans (evalAt_lagrangeSeries_lt_apex hψ₀ hτ0 hτ hmean hr0.le hr).le
  exact le_of_tendsto (hP_cont.tendsto.mono_left nhdsWithin_le_nhds) hP_le

/-- **Closed-disc continuity of the Lagrange inversion branch**: under the critical-apex
hypotheses, `(lagrangeSeries ψ hψ₀).evalAt` is continuous on `Metric.closedBall (0 : ℂ) ρ` where
`ρ = τ / ψ.evalAt τ`. -/
theorem continuousOn_evalAt_lagrangeSeries_closedBall {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1) :
    ContinuousOn (fun z : ℂ ↦ (lagrangeSeries ψ hψ₀).evalAt z)
      (Metric.closedBall (0 : ℂ) (τ / ψ.evalAt τ)) := by
  set g := lagrangeSeries ψ hψ₀
  set ρ : ℝ := τ / ψ.evalAt τ
  have hg_nonneg : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSeries hψ₀
  have hu : Summable fun n : ℕ ↦ coeff n g * ρ ^ n :=
    summable_coeff_lagrangeSeries_mul_rho_pow hψ₀ hτ0 hτ hmean
  have hfun : (fun z : ℂ ↦ g.evalAt z) = fun z : ℂ ↦ ∑' n : ℕ, coeff n g • z ^ n := by
    ext z
    exact evalAt_def g z
  rw [hfun]
  refine continuousOn_tsum
    (fun n ↦ (by fun_prop : Continuous fun z : ℂ ↦ coeff n g • z ^ n).continuousOn) hu
    fun n z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [norm_smul, norm_pow, Real.norm_of_nonneg (hg_nonneg.coeff_nonneg n)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz n)
    (hg_nonneg.coeff_nonneg n)

private lemma continuousOn_evalAt_lagrangeSeries_Icc {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1) :
    ContinuousOn (fun r : ℝ ↦ (lagrangeSeries ψ hψ₀).evalAt r)
      (Set.Icc 0 (τ / ψ.evalAt τ)) := by
  set g := lagrangeSeries ψ hψ₀
  set ρ : ℝ := τ / ψ.evalAt τ
  have hcont_c := continuousOn_evalAt_lagrangeSeries_closedBall hψ₀ hτ0 hτ hmean
  have hmaps : Set.MapsTo (fun r : ℝ ↦ (r : ℂ)) (Set.Icc 0 ρ) (Metric.closedBall (0 : ℂ) ρ) := by
    intro r hr
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact hr.2
  have hcomp : ContinuousOn (fun r : ℝ ↦ (g.evalAt (r : ℂ)).re) (Set.Icc 0 ρ) :=
    Complex.continuous_re.comp_continuousOn
      (hcont_c.comp Complex.continuous_ofReal.continuousOn hmaps)
  refine hcomp.congr fun r _ ↦ ?_
  dsimp only
  rw [evalAt_complex_ofReal, Complex.ofReal_re]

private lemma evalAt_lagrangeSeries_div_evalAt_of_Ico {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1)
    {t : ℝ} (ht : t ∈ Set.Ico 0 τ) :
    (lagrangeSeries ψ hψ₀).evalAt (t / ψ.evalAt t) = t := by
  set g := lagrangeSeries ψ hψ₀
  set ρ : ℝ := τ / ψ.evalAt τ
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [zero_div, evalAt_at_zero (A := ℝ), Algebra.algebraMap_self, RingHom.id_apply]
    exact constantCoeff_lagrangeSeries ψ hψ₀
  obtain ⟨R₀, hτR₀, hR₀_rad⟩ := exists_gt_ofReal_le_radius hτ
  have hψ_disc : ψ.OnOpenDisc R₀ := onOpenDisc_of_ofReal_le hR₀_rad
  have : HasTwoPosCoeffs ψ := hasTwoPosCoeffs_of_tiltedMean_eq hψ₀ hψ_disc hτ0 hτR₀ hmean
  have hmono := strictMonoOn_div_evalAt_of_tiltedMean_eq hψ_disc hτ0 hτR₀ hmean
  have h0ψ : 0 < coeff 0 ψ := coeff_zero_pos_of_isUnit hψ₀
  have hψt_pos : 0 < ψ.evalAt t := evalAt_pos_of_coeff_zero_pos h0ψ hψ_disc ht0.le (ht.2.trans hτR₀)
  let r : ℝ := t / ψ.evalAt t
  have hr0 : 0 ≤ r := (div_pos ht0 hψt_pos).le
  have hr_lt : r < ρ := hmono ⟨ht0.le, ht.2.le⟩ ⟨hτ0.le, le_rfl⟩ ht.2
  have hrad : g.radius = ENNReal.ofReal ρ :=
    radius_lagrangeSeries_eq_of_tiltedMean_eq hψ₀ hτ0 hτ hmean
  have hρ_pos : 0 < ρ := rho_pos_of_tiltedMean_eq hψ₀ hτ0 hτ
  have hg_disc : g.OnOpenDisc ρ := onOpenDisc_of_ofReal_le hrad.ge
  have hg_nonneg : HasNonnegCoeffs g := hasNonnegCoeffs_lagrangeSeries hψ₀
  let u : ℝ := g.evalAt r
  have hu0 : 0 ≤ u := evalAt_nonneg hg_disc hr0 hr_lt
  have hu_lt : u < τ := evalAt_lagrangeSeries_lt_apex hψ₀ hτ0 hτ hmean hr0 hr_lt
  have hr_enorm : ‖r‖ₑ < g.radius := by
    rw [hrad, Real.eNorm_eq_ofReal hr0]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hr_lt
  have hmul := evalAt_lagrangeSeries_eq_mul_real hψ₀ hr_enorm
  have hψu_pos : 0 < ψ.evalAt u :=
    evalAt_pos_of_coeff_zero_pos h0ψ hψ_disc hu0 (hu_lt.trans hτR₀)
  have hdiv_eq : u / ψ.evalAt u = t / ψ.evalAt t := by
    dsimp only [u, r] at hmul ⊢
    exact (div_eq_iff hψu_pos.ne').mpr hmul
  exact hmono.injOn ⟨hu0, hu_lt.le⟩ ⟨ht0.le, ht.2.le⟩ hdiv_eq

/-- **Boundary value at the critical apex**: under the critical-apex hypotheses,
`(lagrangeSeries ψ hψ₀).evalAt (τ / ψ.evalAt τ) = τ`. -/
theorem evalAt_lagrangeSeries_rho_eq_apex {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1) :
    (lagrangeSeries ψ hψ₀).evalAt (τ / ψ.evalAt τ) = τ := by
  set g := lagrangeSeries ψ hψ₀
  set ρ : ℝ := τ / ψ.evalAt τ
  obtain ⟨R₀, hτR₀, hR₀_rad⟩ := exists_gt_ofReal_le_radius hτ
  have hψ_disc : ψ.OnOpenDisc R₀ := onOpenDisc_of_ofReal_le hR₀_rad
  have : HasTwoPosCoeffs ψ := hasTwoPosCoeffs_of_tiltedMean_eq hψ₀ hψ_disc hτ0 hτR₀ hmean
  have h0ψ : 0 < coeff 0 ψ := coeff_zero_pos_of_isUnit hψ₀
  have hψτ_pos : 0 < ψ.evalAt τ := evalAt_pos_of_coeff_zero_pos h0ψ hψ_disc hτ0.le hτR₀
  have hτ_abs : |τ| < R₀ := by rwa [abs_of_pos hτ0]
  have hmono := strictMonoOn_div_evalAt_of_tiltedMean_eq hψ_disc hτ0 hτR₀ hmean
  let h : ℝ → ℝ := fun t ↦ t / ψ.evalAt t
  have hh_cont : ContinuousAt h τ :=
    (hasDerivAt_div_evalAt hψ_disc hτ_abs hψτ_pos.ne').continuousAt
  have hh_tendsto : Tendsto h (𝓝[<] τ) (𝓝[<] ρ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h
      (hh_cont.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hτ0] with t ⟨ht0, htτ⟩
    exact hmono ⟨ht0.le, htτ.le⟩ ⟨hτ0.le, le_rfl⟩ htτ
  have hρ_pos : 0 < ρ := rho_pos_of_tiltedMean_eq hψ₀ hτ0 hτ
  have hg_cont : ContinuousOn (fun r : ℝ ↦ g.evalAt r) (Set.Icc 0 ρ) :=
    continuousOn_evalAt_lagrangeSeries_Icc hψ₀ hτ0 hτ hmean
  have hg_tendsto : Tendsto (fun r : ℝ ↦ g.evalAt r) (𝓝[<] ρ) (𝓝 (g.evalAt ρ)) := by
    have hcwa : ContinuousWithinAt (fun r : ℝ ↦ g.evalAt r) (Set.Icc 0 ρ) ρ :=
      hg_cont ρ ⟨hρ_pos.le, le_rfl⟩
    exact hcwa.tendsto.mono_left (nhdsWithin_le_iff.mpr (Filter.mem_of_superset
      (Ioo_mem_nhdsLT hρ_pos) Set.Ioo_subset_Icc_self))
  have hcomp : Tendsto (fun t : ℝ ↦ g.evalAt (h t)) (𝓝[<] τ) (𝓝 (g.evalAt ρ)) :=
    hg_tendsto.comp hh_tendsto
  have hev_id : (fun t : ℝ ↦ g.evalAt (h t)) =ᶠ[𝓝[<] τ] id := by
    filter_upwards [Ioo_mem_nhdsLT hτ0] with t ⟨ht0, htτ⟩
    exact evalAt_lagrangeSeries_div_evalAt_of_Ico hψ₀ hτ0 hτ hmean ⟨ht0.le, htτ⟩
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[<] τ) (𝓝 τ) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (hcomp.congr' hev_id) hid

/-- **Exact real inverse identity on `[0, τ]`**: under the critical-apex hypotheses,
`(lagrangeSeries ψ hψ₀).evalAt (t / ψ.evalAt t) = t` for every `t ∈ Set.Icc 0 τ`. -/
theorem evalAt_lagrangeSeries_div_evalAt {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    (lagrangeSeries ψ hψ₀).evalAt (t / ψ.evalAt t) = t := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · exact evalAt_lagrangeSeries_rho_eq_apex hψ₀ hτ0 hτ hmean
  · exact evalAt_lagrangeSeries_div_evalAt_of_Ico hψ₀ hτ0 hτ hmean ⟨ht.1, hlt⟩

/-- **Left-radial convergence to the critical apex**: under the critical-apex hypotheses,
`Tendsto (fun r : ℝ ↦ (lagrangeSeries ψ hψ₀).evalAt r) (𝓝[<] (τ / ψ.evalAt τ)) (𝓝 τ)`. -/
theorem tendsto_evalAt_lagrangeSeries_nhdsLT {ψ : ℝ⟦X⟧} [HasNonnegCoeffs ψ]
    (hψ₀ : IsUnit (constantCoeff ψ)) {τ : ℝ} (hτ0 : 0 < τ)
    (hτ : ENNReal.ofReal τ < ψ.radius) (hmean : ψ.tiltedMean τ = 1) :
    Tendsto (fun r : ℝ ↦ (lagrangeSeries ψ hψ₀).evalAt r)
      (𝓝[<] (τ / ψ.evalAt τ)) (𝓝 τ) := by
  set g := lagrangeSeries ψ hψ₀
  set ρ : ℝ := τ / ψ.evalAt τ
  have hρ_pos : 0 < ρ := rho_pos_of_tiltedMean_eq hψ₀ hτ0 hτ
  have hg_cont : ContinuousOn (fun r : ℝ ↦ g.evalAt r) (Set.Icc 0 ρ) :=
    continuousOn_evalAt_lagrangeSeries_Icc hψ₀ hτ0 hτ hmean
  have hlim : Tendsto (fun r : ℝ ↦ g.evalAt r) (𝓝[<] ρ) (𝓝 (g.evalAt ρ)) :=
    (hg_cont ρ ⟨hρ_pos.le, le_rfl⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hρ_pos) Set.Ioo_subset_Icc_self))
  rwa [evalAt_lagrangeSeries_rho_eq_apex hψ₀ hτ0 hτ hmean] at hlim

end RadiusAndApex

/-! ### Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Cayley tree witness (critical radius)**: for `ψ = exp ℝ` (`rootedTreeSeries ℝ`),
the critical point is `τ = 1`, `ρ = Real.exp (-1)`, and `(rootedTreeSeries ℝ).radius =
ENNReal.ofReal (Real.exp (-1))`. -/
theorem radius_rootedTreeSeries_real :
    (rootedTreeSeries ℝ).radius = ENNReal.ofReal (Real.exp (-1)) := by
  have hψ₀ : IsUnit (constantCoeff (exp ℝ)) := by simp
  have hτ : ENNReal.ofReal (1 : ℝ) < (exp ℝ).radius := by
    rw [radius_eq_top_iff.mpr isEntire_exp_real]
    exact ENNReal.ofReal_lt_top
  have hmean : (exp ℝ).tiltedMean 1 = 1 := tiltedMean_exp_real 1
  have hrad := radius_lagrangeSeries_eq_of_tiltedMean_eq hψ₀ one_pos hτ hmean
  rw [evalAt_exp_real 1, one_div, ← Real.exp_neg] at hrad
  simpa only [rootedTreeSeries_def] using hrad

/-- **Cayley tree witness (apex evaluation and left limit)**: `(rootedTreeSeries ℝ).evalAt
(Real.exp (-1)) = 1` and `Tendsto (rootedTreeSeries ℝ).evalAt (𝓝[<] Real.exp (-1)) (𝓝 1)`. -/
theorem evalAt_and_tendsto_rootedTreeSeries_real :
    (rootedTreeSeries ℝ).evalAt (Real.exp (-1)) = 1 ∧
      Tendsto (fun r : ℝ ↦ (rootedTreeSeries ℝ).evalAt r) (𝓝[<] Real.exp (-1)) (𝓝 1) := by
  have hψ₀ : IsUnit (constantCoeff (exp ℝ)) := by simp
  have hτ : ENNReal.ofReal (1 : ℝ) < (exp ℝ).radius := by
    rw [radius_eq_top_iff.mpr isEntire_exp_real]
    exact ENNReal.ofReal_lt_top
  have hmean : (exp ℝ).tiltedMean 1 = 1 := tiltedMean_exp_real 1
  have hev := evalAt_lagrangeSeries_rho_eq_apex hψ₀ one_pos hτ hmean
  have hlim := tendsto_evalAt_lagrangeSeries_nhdsLT hψ₀ one_pos hτ hmean
  rw [evalAt_exp_real 1, one_div, ← Real.exp_neg] at hev hlim
  exact ⟨by simpa only [rootedTreeSeries_def] using hev,
    by simpa only [rootedTreeSeries_def] using hlim⟩

/-- **Binary tree witness (`ψ = (1 + X) ^ 2`)**: for `ψ = (1 + X : ℝ⟦X⟧) ^ 2`, the critical
point is `τ = 1` with `ρ = 1 / 4`, `(lagrangeSeries ψ hψ₀).radius = ENNReal.ofReal (1 / 4)`,
and `(lagrangeSeries ψ hψ₀).evalAt (1 / 4 : ℝ) = 1`. -/
theorem radius_and_evalAt_lagrangeSeries_one_add_X_sq :
    let ψ : ℝ⟦X⟧ := (1 + X : ℝ⟦X⟧) ^ 2
    let hψ₀ : IsUnit (constantCoeff ψ) := by simp [ψ]
    (lagrangeSeries ψ hψ₀).radius = ENNReal.ofReal (1 / 4) ∧
      (lagrangeSeries ψ hψ₀).evalAt (1 / 4 : ℝ) = 1 := by
  intro ψ hψ₀
  have hpoly : ψ = (((1 + Polynomial.X : Polynomial ℝ) ^ 2 : Polynomial ℝ) : ℝ⟦X⟧) := by
    simp [ψ]
  have hrad_top : ψ.radius = ⊤ := by
    rw [hpoly]
    exact radius_coe _
  have hτ : ENNReal.ofReal (1 : ℝ) < ψ.radius := by
    rw [hrad_top]
    exact ENNReal.ofReal_lt_top
  have hmean : ψ.tiltedMean 1 = 1 := by
    rw [tiltedMean_one_add_X_pow 2 (by norm_num : (-1 : ℝ) < 1)]
    norm_num
  have hval : 1 / ψ.evalAt 1 = (1 / 4 : ℝ) := by
    rw [evalAt_one_add_X_pow 2 1]
    norm_num
  have hrad := radius_lagrangeSeries_eq_of_tiltedMean_eq hψ₀ one_pos hτ hmean
  have hev := evalAt_lagrangeSeries_rho_eq_apex hψ₀ one_pos hτ hmean
  rw [hval] at hrad hev
  exact ⟨hrad, hev⟩

/-- **Degree-`1` separation witness (`ψ = 1 + X`)**: for `ψ = 1 + X : ℝ⟦X⟧`, `ψ.tiltedMean t < 1`
for all `t ≥ 0` (so no critical solution `ψ.tiltedMean τ = 1` exists), `t ↦ t / ψ.evalAt t` is
strictly increasing on `Set.Ici 0`, and `(lagrangeSeries ψ hψ₀).radius = ENNReal.ofReal 1`. -/
theorem tiltedMean_and_radius_lagrangeSeries_one_add_X :
    let ψ : ℝ⟦X⟧ := 1 + X
    let hψ₀ : IsUnit (constantCoeff ψ) := by simp [ψ]
    (∀ t : ℝ, 0 ≤ t → ψ.tiltedMean t < 1) ∧
      StrictMonoOn (fun t : ℝ ↦ t / ψ.evalAt t) (Set.Ici 0) ∧
      (lagrangeSeries ψ hψ₀).radius = ENNReal.ofReal 1 := by
  intro ψ hψ₀
  have h0 : 0 < coeff 0 ψ := by simp [ψ]
  have h1 : 0 < coeff 1 ψ := by simp [ψ]
  have hdeg : ∀ n ≥ 2, coeff n ψ = 0 := fun n hn ↦ by
    simp only [ψ, map_add, coeff_one, coeff_X]
    have hn0 : n ≠ 0 := by omega
    have hn1 : n ≠ 1 := by omega
    simp [hn0, hn1]
  refine ⟨fun t ht ↦ tiltedMean_lt_one_of_deg_eq_one h0 h1 hdeg ht,
    strictMonoOn_div_evalAt_of_deg_eq_one h0 h1 hdeg, ?_⟩
  rw [radius_lagrangeSeries_eq_iSup]
  have hrad_top : ψ.radius = ⊤ := by
    have hpoly : ψ = ((1 + Polynomial.X : Polynomial ℝ) : ℝ⟦X⟧) := by simp [ψ]
    rw [hpoly]
    exact radius_coe _
  refine le_antisymm (iSup₂_le fun t ⟨ht0, _⟩ ↦ ?_) ?_
  · rw [evalAt_of_deg_le_one hdeg, show coeff 0 ψ = 1 by simp [ψ],
      show coeff 1 ψ = 1 by simp [ψ], one_mul]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (by linarith)).mpr (by linarith))
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_zero_or_pos r with rfl | hr0
    · simp
    have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr0
    have hr_lt1 : (r : ℝ) < 1 := by
      have hr_coe : (r : ℝ≥0∞) < 1 := by
        simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one] using hr
      exact NNReal.coe_lt_one.mpr (ENNReal.coe_lt_one_iff.mp hr_coe)
    let t : ℝ := (r : ℝ) / (1 - (r : ℝ))
    have ht_pos : 0 < t := div_pos hr_pos (sub_pos.mpr hr_lt1)
    have ht_rad : ENNReal.ofReal t < ψ.radius := by
      rw [hrad_top]
      exact ENNReal.ofReal_lt_top
    have hdiv : t / ψ.evalAt t = (r : ℝ) := by
      rw [evalAt_of_deg_le_one hdeg, show coeff 0 ψ = 1 by simp [ψ],
        show coeff 1 ψ = 1 by simp [ψ], one_mul]
      dsimp only [t]
      have h1r : 1 - (r : ℝ) ≠ 0 := (sub_pos.mpr hr_lt1).ne'
      field_simp [h1r]
      ring
    rw [← ENNReal.ofReal_coe_nnreal, ← hdiv]
    exact le_iSup₂ (f := fun t (_ : 0 < t ∧ ENNReal.ofReal t < ψ.radius) ↦
      ENNReal.ofReal (t / ψ.evalAt t)) t ⟨ht_pos, ht_rad⟩

end Witnesses

end PowerSeries
