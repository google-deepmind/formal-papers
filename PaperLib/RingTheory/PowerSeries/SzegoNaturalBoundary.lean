/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.PowerSeries.NaturalBoundary
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Szegő's Natural Boundary Theorem

This module proves **Szegő's Natural Boundary Theorem (1922)**: if a complex formal power series
`f : ℂ⟦X⟧` has only finitely many distinct coefficients, then either its unit circle of convergence
is a natural boundary (`PowerSeries.HasNaturalBoundary`), or its coefficients are eventually
periodic, so that `(1 - X ^ m) * f = P` for some positive integer `m` and polynomial `P : ℂ[X]`,
giving the rational identity `f(z) = P(z) / (1 - z ^ m)` on the open unit disc `‖z‖ < 1`. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.PowerSeries.hasConvergenceRadius_one_of_finite_range_coeff_of_not_eventually_zero`:
  a complex formal power series with finite coefficient range that is not eventually zero has
  convergence radius `1`.
* Analytic continuation implies eventual periodicity
  (`szego_eventually_periodic_of_finite_range_coeff_of_hasAnalyticContinuationAt` in
  `PaperLib.PowerSeries`): if a complex formal power series with finite coefficient range admits
  an analytic continuation at a point of modulus `1`, then its coefficients are eventually periodic.
* `PaperLib.PowerSeries.szego_exists_poly_one_sub_X_pow_mul`:
  under the same hypotheses, there exist `P : ℂ[X]` and `m > 0` with `(1 - X ^ m) * f = P`.
* `PaperLib.PowerSeries.szego_naturalBoundary_or_rational`:
  Szegő's dichotomy: a complex formal power series with finite coefficient range either has a
  natural boundary or satisfies `(1 - X ^ m) * f = P` for some `P : ℂ[X]` and `m > 0`.
* `PaperLib.PowerSeries.evalSeries_eq_div_one_sub_pow_of_poly_mul`:
  evaluation formula `f.evalSeries z = P.eval z / (1 - z ^ m)` for `‖z‖ < 1`.

## Implementation notes

Suppose `f : ℂ⟦X⟧` has finite coefficient range and admits an analytic continuation across a point
`z₀` on the unit circle. When the coefficients are not eventually zero, `f` has convergence radius
`1` and extends analytically to `Ω = Metric.ball 0 1 ∪ Metric.ball z₀ (2 * η)`. Using an explicit
holomorphic test map `ψ(w) = z₀ * w * exp (ε * ((1 + ρ * w) / (1 - ρ * w) - 1 / 2))` mapping the
closed unit disc into `Ω` with `ψ(0) = 0` and `‖ψ'(0)‖ = exp (ε / 2) > 1`, the weighted tail
functions `u_N(w) = (w - w₁) * (w - w₂) * f_N(ψ(w))` are uniformly bounded on `‖w‖ = 1`
independently of `N`, where `w₁, w₂` are the two unit-circle points with `‖ψ(w)‖ = 1`. Applying
the pigeonhole principle on `L`-blocks of coefficients and the maximum modulus principle to
`(u_{N₁}(w) - u_{N₂}(w)) / w ^ k₀` forces any sufficiently long matching block to extend to an
eventual period.

## References

* G. Szegő, *Über Potenzreihen mit endlich vielen verschiedenen Koeffizienten*, Sitzungsber. Preuss.
  Akad. Wiss. Phys.-Math. Kl., 1922, pp. 88–91.
* G. Szegő, *Tschebyscheffsche Polynome und nichtfortsetzbare Potenzreihen*, Math. Ann., 1922
  (`doi:10.1007/bf01458039`).
* F. Carlson, *Über Potenzreihen mit endlich vielen verschiedenen Koeffizienten*, Math. Ann. **79**
  (1918), 237–245 (`doi:10.1007/bf01458206`).
* R. Remmert, *Theory of Complex Functions*, Springer-Verlag, New York, 1991
  (`doi:10.1007/978-1-4612-0939-3`).
* Ashot V. Kakosyan, Lev B. Klebanov, *On an arithmetical property of moments and cumulants*,
  arXiv:2403.11906 (2024) (source licensed under CC0 1.0).

## Tags

power series, natural boundary, Szegő theorem, analytic continuation, rational function
-/

public section

namespace PaperLib.PowerSeries

open scoped _root_.PowerSeries ENNReal NNReal Polynomial Topology

/-! ### Finite coefficient bounds and convergence radius -/

private theorem exists_bounds_of_finite_range {f : ℂ⟦X⟧}
    (hfin : (Set.range (fun n : ℕ ↦ _root_.PowerSeries.coeff n f)).Finite) :
    ∃ M δ : ℝ, 0 < M ∧ 0 < δ ∧
      (∀ n : ℕ, ‖_root_.PowerSeries.coeff n f‖ ≤ M) ∧
      (∀ m n : ℕ, _root_.PowerSeries.coeff m f ≠ _root_.PowerSeries.coeff n f →
        δ ≤ ‖_root_.PowerSeries.coeff m f - _root_.PowerSeries.coeff n f‖) := by
  classical
  let S : Finset ℂ := hfin.toFinset
  let M : ℝ := 1 + ∑ c ∈ S, ‖c‖
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ c ∈ S, ‖c‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hM_bound : ∀ n : ℕ, ‖_root_.PowerSeries.coeff n f‖ ≤ M := fun n ↦ by
    have hmem : _root_.PowerSeries.coeff n f ∈ S := hfin.mem_toFinset.mpr ⟨n, rfl⟩
    have hle : ‖_root_.PowerSeries.coeff n f‖ ≤ ∑ c ∈ S, ‖c‖ :=
      Finset.single_le_sum (f := fun c : ℂ ↦ ‖c‖) (fun _ _ ↦ norm_nonneg _) hmem
    linarith
  let D : Finset (ℂ × ℂ) := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
  by_cases hD : D.Nonempty
  · obtain ⟨p, hpD, hpmin⟩ := D.exists_min_image (fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖) hD
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpD).2
    refine ⟨M, ‖p.1 - p.2‖, hM_pos, norm_pos_iff.mpr (sub_ne_zero.mpr hpne), hM_bound, ?_⟩
    intro m n hne
    have hmem : (_root_.PowerSeries.coeff m f, _root_.PowerSeries.coeff n f) ∈ D :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hfin.mem_toFinset.mpr ⟨m, rfl⟩, hfin.mem_toFinset.mpr ⟨n, rfl⟩⟩, hne⟩
    exact hpmin _ hmem
  · refine ⟨M, 1, hM_pos, zero_lt_one, hM_bound, ?_⟩
    intro m n hne
    exact absurd ⟨(_root_.PowerSeries.coeff m f, _root_.PowerSeries.coeff n f),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hfin.mem_toFinset.mpr ⟨m, rfl⟩, hfin.mem_toFinset.mpr ⟨n, rfl⟩⟩, hne⟩⟩ hD

/-- A complex formal power series whose coefficients take only finitely many distinct values and
are not eventually zero has convergence radius `1`. -/
theorem hasConvergenceRadius_one_of_finite_range_coeff_of_not_eventually_zero
    {f : ℂ⟦X⟧} (hfin : (Set.range (fun n : ℕ ↦ _root_.PowerSeries.coeff n f)).Finite)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, _root_.PowerSeries.coeff n f ≠ 0) :
    _root_.PowerSeries.HasConvergenceRadius f 1 := by
  classical
  obtain ⟨M, -, -, -, hM_bound, -⟩ := exists_bounds_of_finite_range hfin
  rw [_root_.PowerSeries.hasConvergenceRadius_def]
  refine ⟨zero_lt_one, ?_, ?_⟩
  · intro z hz
    have hgeom : Summable fun n : ℕ ↦ M * ‖z‖ ^ n :=
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left M
    refine Summable.of_norm_bounded hgeom fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hM_bound n) (pow_nonneg (norm_nonneg z) n)
  · intro z hz hsum
    let Snz : Finset ℂ := hfin.toFinset.filter (· ≠ 0)
    obtain ⟨n₀, -, hn₀⟩ := hinf 0
    have hSnz : Snz.Nonempty :=
      ⟨_root_.PowerSeries.coeff n₀ f,
        Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨n₀, rfl⟩, hn₀⟩⟩
    obtain ⟨c₀, hc₀, hc₀_min⟩ := Snz.exists_min_image (fun c : ℂ ↦ ‖c‖) hSnz
    have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr (Finset.mem_filter.mp hc₀).2
    have htend : Filter.Tendsto (fun n ↦ ‖_root_.PowerSeries.coeff n f * z ^ n‖)
        Filter.atTop (𝓝 0) := by
      simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hc₀_pos))
    obtain ⟨n, hnN, hne⟩ := hinf N
    have hlt := hN n hnN
    have hc_le : ‖c₀‖ ≤ ‖_root_.PowerSeries.coeff n f‖ :=
      hc₀_min _ (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨n, rfl⟩, hne⟩)
    have hpow : (1 : ℝ) ≤ ‖z‖ ^ n := one_le_pow₀ hz.le
    have hmul : ‖_root_.PowerSeries.coeff n f‖ ≤ ‖_root_.PowerSeries.coeff n f * z ^ n‖ := by
      rw [norm_mul, norm_pow]
      exact le_mul_of_one_le_right (norm_nonneg _) hpow
    linarith

/-! ### Elementary analytic and algebraic estimates for Szegő's test map -/

private theorem analyticOnNhd_evalSeries_ball_of_bounded {g : ℂ⟦X⟧} {C : ℝ}
    (hC : ∀ n : ℕ, ‖_root_.PowerSeries.coeff n g‖ ≤ C) :
    AnalyticOnNhd ℂ (_root_.PowerSeries.evalSeries g) (Metric.ball 0 1) := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ _root_.PowerSeries.coeff n g
  have h1 : (1 : ℝ≥0∞) ≤ _root_.PowerSeries.radius g := by
    refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨r, hgr, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hr1' : (r : ℝ) < 1 := ENNReal.coe_lt_one_iff.mp hr1
    have hrestr : _root_.PowerSeries.IsRestricted (r : ℝ) g := by
      rw [_root_.PowerSeries.isRestricted_iff']
      have hgeom : Filter.Tendsto (fun n : ℕ ↦ (max C 0) * (r : ℝ) ^ n) Filter.atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r) hr1').const_mul (max C 0)
      refine squeeze_zero
        (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg (NNReal.coe_nonneg r) n))
        (fun n ↦ mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left C 0))
          (pow_nonneg (NNReal.coe_nonneg r) n))
        hgeom
    have hle : (r : ℝ≥0∞) ≤ _root_.PowerSeries.radius g := by
      simpa using _root_.PowerSeries.le_radius_of_isRestricted hrestr
    exact hgr.not_ge hle
  have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    rwa [← _root_.PowerSeries.radius_eq_radius_ofScalars ℂ g]
  have hp_pos : 0 < p.radius := zero_lt_one.trans_le hp_rad
  have hball : HasFPowerSeriesOnBall p.sum p 0 p.radius := p.hasFPowerSeriesOnBall hp_pos
  have hfun : p.sum = _root_.PowerSeries.evalSeries g := funext fun z ↦
    (_root_.PowerSeries.evalSeries_eq_ofScalarsSum g z).symm
  rw [hfun] at hball
  refine hball.analyticOnNhd.mono fun z hz ↦ ?_
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hz
  exact Metric.eball_subset_eball hp_rad hz'

private theorem re_one_add_div_one_sub {ζ : ℂ} (hζ : 1 - ζ ≠ 0) :
    ((1 + ζ) / (1 - ζ)).re = (1 - ‖ζ‖ ^ 2) / ‖1 - ζ‖ ^ 2 := by
  have hden : Complex.normSq (1 - ζ) = ‖1 - ζ‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hζsq : Complex.normSq ζ = ‖ζ‖ ^ 2 := Complex.normSq_eq_norm_sq _
  rw [Complex.div_re, hden]
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im, zero_add, zero_sub]
  rw [← hζsq, Complex.normSq_apply]
  have hpos : ‖1 - ζ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ)
  field_simp [hpos]
  ring

private theorem abs_exp_sub_one_ge_of_ge_neg_one {x : ℝ} (hx : -1 ≤ x) :
    Real.exp (-1) * |x| ≤ |Real.exp x - 1| := by
  by_cases h0 : 0 ≤ x
  · have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hexp_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]
    nlinarith
  · push Not at h0
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hle1 : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr h0.le
    have hexp_ge : Real.exp (-1) ≤ Real.exp x := Real.exp_le_exp.mpr hx
    rw [abs_of_neg h0, abs_of_nonpos (by linarith)]
    have hstep : Real.exp x * (-x) ≤ 1 - Real.exp x := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      linarith
    have hstep2 : Real.exp (-1) * (-x) ≤ Real.exp x * (-x) :=
      mul_le_mul_of_nonneg_right hexp_ge (by linarith)
    linarith

private theorem norm_mul_roots_on_circle {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(w - (⟨c, s⟩ : ℂ)) * (w - (⟨c, -s⟩ : ℂ))‖ = 2 * |w.re - c| := by
  have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq w
    rw [hw, one_pow, Complex.normSq_apply] at h
    linarith
  have hprod : (w - (⟨c, s⟩ : ℂ)) * (w - (⟨c, -s⟩ : ℂ)) =
      ((2 * (w.re - c) : ℝ) : ℂ) * w := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith
    · simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      nlinarith
  rw [hprod, norm_mul, Complex.norm_real, hw, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]

private theorem geom_sum_div_pow_le {r : ℝ} (hr : 1 < r) (N : ℕ) :
    (∑ k ∈ Finset.range N, r ^ k) / r ^ N ≤ 1 / (r - 1) := by
  have hr_pos : 0 < r := by linarith
  have hsub_pos : 0 < r - 1 := by linarith
  have hpow_pos : 0 < r ^ N := pow_pos hr_pos N
  rw [geom_sum_eq (ne_of_gt hr), div_div, div_le_div_iff₀ (mul_pos hsub_pos hpow_pos) hsub_pos]
  nlinarith

/-- Construction of Szegő's explicit holomorphic test map `ψ(w) = w * φ(w)` mapping
`Metric.closedBall 0 1` into `Metric.ball 0 1 ∪ Metric.ball z₀ (2 * η)` with `‖φ 0‖ = exp (ε / 2)`
and exact unit-circle factor `(w - w₁) * (w - w₂)` controlled by `|‖ψ w‖ - 1|`. -/
private theorem exists_szego_test_map {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2) :
    ∃ (φ : ℂ → ℂ) (ε K : ℝ) (w₁ w₂ : ℂ),
      0 < ε ∧ 0 < K ∧ ‖w₁‖ = 1 ∧ ‖w₂‖ = 1 ∧
      AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) ∧
      ‖φ 0‖ = Real.exp (ε / 2) ∧
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        w * φ w ∈ Metric.ball (0 : ℂ) 1 ∪ Metric.ball z₀ (2 * η)) ∧
      (∀ w : ℂ, ‖w‖ = 1 → ‖(w - w₁) * (w - w₂)‖ ≤ K * |‖w * φ w‖ - 1|) := by
  -- Step 1: Set Szegő map parameters `α`, `ρ`, `Cρ`, `ε` and define `h`, `φ`.
  set α : ℝ := η / 2 with hα_def
  have hα_pos : 0 < α := by linarith
  have hα_le : α ≤ 1 / 4 := by linarith
  set ρ : ℝ := 1 - α ^ 2 / 64 with hρ_def
  have hρ_gt : 1 / 2 < ρ := by rw [hρ_def]; nlinarith
  have hρ_pos : 0 < ρ := by linarith
  have hρ_lt : ρ < 1 := by rw [hρ_def]; nlinarith
  set Cρ : ℝ := (1 + ρ) / (1 - ρ) + 1 / 2 with hCρ_def
  have hCρ_pos : 0 < Cρ := by
    have : 0 < (1 + ρ) / (1 - ρ) := div_pos (by linarith) (by linarith)
    linarith
  set ε : ℝ := (α ^ 2 / 128) / Cρ with hε_def
  have hε_pos : 0 < ε := div_pos (by positivity) hCρ_pos
  have hεCρ : ε * Cρ = α ^ 2 / 128 := div_mul_cancel₀ _ hCρ_pos.ne'
  let h : ℂ → ℂ := fun w ↦
    (ε : ℂ) * ((1 + (ρ : ℂ) * w) / (1 - (ρ : ℂ) * w) - (1 / 2 : ℂ))
  let φ : ℂ → ℂ := fun w ↦ z₀ * Complex.exp (h w)
  have h1sub_ne : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 - (ρ : ℂ) * w ≠ 0 := by
    intro w hw h0
    have heq : (ρ : ℂ) * w = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖(ρ : ℂ) * w‖ = 1 := by rw [heq, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] at hnorm
    nlinarith
  -- Step 2: Uniform bound and analyticity of `h` and `φ` on `closedBall 0 1`, plus `‖φ 0‖`.
  have hh_bound : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖h w‖ ≤ ε * Cρ := by
    intro w hw
    have hnum : ‖1 + (ρ : ℂ) * w‖ ≤ 1 + ρ := by
      calc
        ‖1 + (ρ : ℂ) * w‖ ≤ ‖(1 : ℂ)‖ + ‖(ρ : ℂ) * w‖ := norm_add_le _ _
        _ = 1 + ρ * ‖w‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        _ ≤ 1 + ρ := by nlinarith
    have hden : 1 - ρ ≤ ‖1 - (ρ : ℂ) * w‖ := by
      have hrev := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * w)
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le] at hrev
      nlinarith
    have hdiv : ‖(1 + (ρ : ℂ) * w) / (1 - (ρ : ℂ) * w)‖ ≤ (1 + ρ) / (1 - ρ) := by
      rw [norm_div]
      exact div_le_div₀ (by linarith) hnum (by linarith) hden
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc
      ‖h w‖ = ε * ‖(1 + (ρ : ℂ) * w) / (1 - (ρ : ℂ) * w) - (1 / 2 : ℂ)‖ := by
        simp only [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      _ ≤ ε * (‖(1 + (ρ : ℂ) * w) / (1 - (ρ : ℂ) * w)‖ + ‖(1 / 2 : ℂ)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hε_pos.le
      _ ≤ ε * Cρ := by
        rw [hhalf, hCρ_def]
        exact mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
  have hh_an : AnalyticOnNhd ℂ h (Metric.closedBall 0 1) := by
    intro w hw
    have hw' : ‖w‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
    have hnum : AnalyticAt ℂ (fun ζ : ℂ ↦ 1 + (ρ : ℂ) * ζ) w :=
      analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    have hden : AnalyticAt ℂ (fun ζ : ℂ ↦ 1 - (ρ : ℂ) * ζ) w :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact analyticAt_const.mul ((hnum.div hden (h1sub_ne w hw')).sub analyticAt_const)
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.closedBall 0 1) := fun w hw ↦
    analyticAt_const.mul ((analyticAt_cexp (z := h w)).comp (hh_an w hw))
  have hh0 : (h 0).re = ε / 2 := by
    simp only [h, mul_zero, add_zero, sub_zero, div_one]
    have : (1 - (1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
    rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    norm_num
    ring
  have hφ0 : ‖φ 0‖ = Real.exp (ε / 2) := by
    simp only [φ, norm_mul, hz₀, one_mul, Complex.norm_exp, hh0]
  -- Step 3: Verify `w ↦ w * φ w` maps `closedBall 0 1` into `ball 0 1 ∪ ball z₀ (2 * η)`.
  have hmaps : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      w * φ w ∈ Metric.ball (0 : ℂ) 1 ∪ Metric.ball z₀ (2 * η) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hhw : ‖h w‖ ≤ α ^ 2 / 128 := by linarith [hh_bound w hw]
    by_cases hnear : ‖w - 1‖ < α
    · right
      rw [Metric.mem_ball, dist_eq_norm]
      have hhw1 : ‖h w‖ ≤ 1 := by nlinarith
      have hexp_sub : ‖Complex.exp (h w) - 1‖ ≤ 2 * ‖h w‖ :=
        Complex.norm_exp_sub_one_le hhw1
      have hrew : w * φ w - z₀ = z₀ * (w * (Complex.exp (h w) - 1) + (w - 1)) := by
        simp only [φ]
        ring
      rw [hrew, norm_mul, hz₀, one_mul]
      calc
        ‖w * (Complex.exp (h w) - 1) + (w - 1)‖
          ≤ ‖w * (Complex.exp (h w) - 1)‖ + ‖w - 1‖ := norm_add_le _ _
        _ = ‖w‖ * ‖Complex.exp (h w) - 1‖ + ‖w - 1‖ := by rw [norm_mul]
        _ ≤ 1 * (2 * (α ^ 2 / 128)) + α := by nlinarith [norm_nonneg (Complex.exp (h w) - 1)]
        _ < 2 * η := by rw [hα_def] at hα_pos hα_le ⊢; nlinarith
    · push Not at hnear
      left
      rw [Metric.mem_ball, dist_zero_right]
      have hψ_norm : ‖w * φ w‖ = ‖w‖ * Real.exp (h w).re := by
        simp only [φ, norm_mul, hz₀, one_mul, Complex.norm_exp]
      rw [hψ_norm]
      by_cases hsmall : ‖w‖ < Real.exp (-(ε * Cρ))
      · have hre_le : (h w).re ≤ ε * Cρ :=
          (Complex.re_le_norm (h w)).trans (hh_bound w hw)
        have hexp_le : Real.exp (h w).re ≤ Real.exp (ε * Cρ) := Real.exp_le_exp.mpr hre_le
        calc
          ‖w‖ * Real.exp (h w).re
            ≤ ‖w‖ * Real.exp (ε * Cρ) := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg w)
          _ < Real.exp (-(ε * Cρ)) * Real.exp (ε * Cρ) :=
              mul_lt_mul_of_pos_right hsmall (Real.exp_pos _)
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      · push Not at hsmall
        have hw_lb : 1 - ε * Cρ ≤ ‖w‖ := by linarith [Real.add_one_le_exp (-(ε * Cρ))]
        have hden_lb : α / 2 ≤ ‖1 - (ρ : ℂ) * w‖ := by
          have htri : ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ) - (ρ : ℂ) * w‖ + ‖((1 - ρ : ℝ) : ℂ) * w‖ := by
            have := norm_sub_le ((1 : ℂ) - (ρ : ℂ) * w) (((1 - ρ : ℝ) : ℂ) * w)
            have heq : ((1 : ℂ) - (ρ : ℂ) * w) - ((1 - ρ : ℝ) : ℂ) * w = 1 - w := by
              push_cast
              ring
            linarith [heq ▸ this]
          have h1w : ‖(1 : ℂ) - w‖ = ‖w - 1‖ := norm_sub_rev 1 w
          have h2 : ‖((1 - ρ : ℝ) : ℂ) * w‖ = (1 - ρ) * ‖w‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          rw [h1w, h2] at htri
          have h1mρ : 1 - ρ = α ^ 2 / 64 := by linarith only [hρ_def]
          nlinarith only [htri, hnear, h1mρ, hw, hα_pos, hα_le]
        have hre_div : ((1 + (ρ : ℂ) * w) / (1 - (ρ : ℂ) * w)).re =
            (1 - ρ ^ 2 * ‖w‖ ^ 2) / ‖1 - (ρ : ℂ) * w‖ ^ 2 := by
          rw [re_one_add_div_one_sub (h1sub_ne w hw), norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ_pos.le, mul_pow]
        have h1mρ : 1 - ρ = α ^ 2 / 64 := by linarith only [hρ_def]
        have hnum_ub : 1 - ρ ^ 2 * ‖w‖ ^ 2 ≤ 3 * α ^ 2 / 64 := by
          have h1 : 1 - ρ ^ 2 ≤ α ^ 2 / 32 := by nlinarith only [h1mρ, hρ_lt]
          have hw_sub : 1 - ‖w‖ ≤ α ^ 2 / 128 := by linarith only [hw_lb, hεCρ]
          have h2 : 1 - ‖w‖ ^ 2 ≤ α ^ 2 / 64 := by
            nlinarith only [hw_sub, hw, norm_nonneg w]
          have h3 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
          have h4 : ρ ^ 2 ≤ 1 := by nlinarith only [hρ_pos, hρ_lt]
          nlinarith only [h1, h2, h3, h4]
        have hden_sq : α ^ 2 / 4 ≤ ‖1 - (ρ : ℂ) * w‖ ^ 2 := by nlinarith only [hden_lb, hα_pos]
        have hden_sq_pos : 0 < ‖1 - (ρ : ℂ) * w‖ ^ 2 := by nlinarith only [hden_sq, hα_pos]
        have hquot_lt : (1 - ρ ^ 2 * ‖w‖ ^ 2) / ‖1 - (ρ : ℂ) * w‖ ^ 2 < 1 / 2 := by
          rw [div_lt_iff₀ hden_sq_pos]
          nlinarith only [hnum_ub, hden_sq, hα_pos]
        have hh_re_neg : (h w).re < 0 := by
          have hhre : (h w).re =
              ε * (((1 + (ρ : ℂ) * w) / (1 - (ρ : ℂ) * w)).re - 1 / 2) := by
            simp only [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, Complex.sub_re]
            norm_num
          rw [hhre, hre_div]
          nlinarith only [hquot_lt, hε_pos]
        have hexp_lt : Real.exp (h w).re < 1 := Real.exp_lt_one_iff.mpr hh_re_neg
        calc
          ‖w‖ * Real.exp (h w).re ≤ 1 * Real.exp (h w).re :=
            mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le
          _ < 1 := by linarith
  -- Step 4: Construct the exact unit-circle roots `w₁, w₂` and prove the circle lower bound.
  set cstar : ℝ := (3 * ρ ^ 2 - 1) / (2 * ρ) with hcstar_def
  have hcstar_lt : cstar < 1 := by
    rw [hcstar_def, div_lt_iff₀ (by linarith : 0 < 2 * ρ)]
    nlinarith
  have hcstar_gt : -1 < cstar := by
    rw [hcstar_def, lt_div_iff₀ (by linarith : 0 < 2 * ρ)]
    nlinarith
  have h1sub_cstar : 0 < 1 - cstar ^ 2 := by nlinarith
  let sstar : ℝ := Real.sqrt (1 - cstar ^ 2)
  have hcs_sq : cstar ^ 2 + sstar ^ 2 = 1 := by
    rw [Real.sq_sqrt h1sub_cstar.le]
    ring
  let w₁ : ℂ := ⟨cstar, sstar⟩
  let w₂ : ℂ := ⟨cstar, -sstar⟩
  have hw₁_norm : ‖w₁‖ = 1 := by
    have hsq : ‖w₁‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa only [w₁, ← sq] using hcs_sq
    nlinarith only [hsq, norm_nonneg w₁]
  have hw₂_norm : ‖w₂‖ = 1 := by
    have hsq : ‖w₂‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simpa only [w₂, ← sq, neg_sq] using hcs_sq
    nlinarith only [hsq, norm_nonneg w₂]
  let K : ℝ := 8 / (ε * ρ * Real.exp (-1))
  have hK_pos : 0 < K := by positivity
  refine ⟨φ, ε, K, w₁, w₂, hε_pos, hK_pos, hw₁_norm, hw₂_norm, hφ_an, hφ0, hmaps, ?_⟩
  intro w hw
  have hprod_eq : ‖(w - w₁) * (w - w₂)‖ = 2 * |w.re - cstar| :=
    norm_mul_roots_on_circle hcs_sq hw
  have hw_le : ‖w‖ ≤ 1 := hw.le
  have hψ_norm : ‖w * φ w‖ = Real.exp (h w).re := by
    simp only [φ, norm_mul, hz₀, hw, one_mul, Complex.norm_exp]
  have h1sub_sq : ‖1 - (ρ : ℂ) * w‖ ^ 2 = 1 - 2 * ρ * w.re + ρ ^ 2 := by
    have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have hsq := Complex.normSq_eq_norm_sq w
      rw [hw, one_pow, Complex.normSq_apply] at hsq
      linarith only [hsq]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      add_zero, zero_sub]
    nlinarith only [hwsq]
  have h1sub_pos : 0 < ‖1 - (ρ : ℂ) * w‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (h1sub_ne w hw_le)) 2
  have h1sub_le4 : ‖1 - (ρ : ℂ) * w‖ ^ 2 ≤ 4 := by
    have h1 : ‖1 - (ρ : ℂ) * w‖ ≤ 2 := by
      calc
        ‖1 - (ρ : ℂ) * w‖ ≤ ‖(1 : ℂ)‖ + ‖(ρ : ℂ) * w‖ := norm_sub_le _ _
        _ = 1 + ρ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le, hw, mul_one]
        _ ≤ 2 := by linarith only [hρ_lt]
    nlinarith only [h1, norm_nonneg (1 - (ρ : ℂ) * w)]
  have hh_re_eq : (h w).re = ε * ρ * (w.re - cstar) / ‖1 - (ρ : ℂ) * w‖ ^ 2 := by
    have hhre : (h w).re =
        ε * (((1 + (ρ : ℂ) * w) / (1 - (ρ : ℂ) * w)).re - 1 / 2) := by
      simp only [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.sub_re]
      norm_num
    rw [hhre, re_one_add_div_one_sub (h1sub_ne w hw_le), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le, hw, mul_one, h1sub_sq]
    set D : ℝ := 1 - 2 * ρ * w.re + ρ ^ 2 with hD_def
    have hD_ne : D ≠ 0 := by linarith only [h1sub_sq, h1sub_pos, hD_def]
    have h2ρ_ne : (2 : ℝ) * ρ ≠ 0 := by linarith only [hρ_pos]
    rw [hcstar_def]
    field_simp [hD_ne, h2ρ_ne]
    rw [hD_def]
    ring
  have hh_re_abs : (ε * ρ / 4) * |w.re - cstar| ≤ |(h w).re| := by
    rw [hh_re_eq, abs_div, abs_of_pos h1sub_pos, abs_mul,
      abs_of_pos (mul_pos hε_pos hρ_pos), le_div_iff₀ h1sub_pos]
    have : (ε * ρ / 4) * |w.re - cstar| * ‖1 - (ρ : ℂ) * w‖ ^ 2 ≤
        (ε * ρ / 4) * |w.re - cstar| * 4 :=
      mul_le_mul_of_nonneg_left h1sub_le4 (by positivity)
    linarith only [this]
  have hh_re_ge : -1 ≤ (h w).re := by
    have h1 : |(h w).re| ≤ ‖h w‖ := Complex.abs_re_le_norm (h w)
    have h2 : ‖h w‖ ≤ α ^ 2 / 128 := by linarith only [hh_bound w hw_le, hεCρ]
    have h3 : α ^ 2 / 128 ≤ 1 := by nlinarith only [hα_pos, hα_le]
    linarith only [(abs_le.mp (h1.trans (h2.trans h3))).1]
  have hexp_lb : Real.exp (-1) * |(h w).re| ≤ |‖w * φ w‖ - 1| := by
    rw [hψ_norm]
    exact abs_exp_sub_one_ge_of_ge_neg_one hh_re_ge
  rw [hprod_eq]
  have hcomb : Real.exp (-1) * ((ε * ρ / 4) * |w.re - cstar|) ≤ |‖w * φ w‖ - 1| :=
    (mul_le_mul_of_nonneg_left hh_re_abs (Real.exp_pos _).le).trans hexp_lb
  have hmulK : K * (Real.exp (-1) * ((ε * ρ / 4) * |w.re - cstar|)) = 2 * |w.re - cstar| := by
    dsimp only [K]
    have hne : ε * ρ * Real.exp (-1) ≠ 0 := by positivity
    field_simp [hne]
    ring
  calc
    2 * |w.re - cstar| = K * (Real.exp (-1) * ((ε * ρ / 4) * |w.re - cstar|)) := hmulK.symm
    _ ≤ K * |‖w * φ w‖ - 1| := mul_le_mul_of_nonneg_left hcomb hK_pos.le

private noncomputable def szegoTailSeries (f : ℂ⟦X⟧) (N : ℕ) : ℂ⟦X⟧ :=
  _root_.PowerSeries.mk fun k ↦ _root_.PowerSeries.coeff (N + k) f

private noncomputable def szegoTailFun (f : ℂ⟦X⟧) (F : ℂ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  if z = 0 then _root_.PowerSeries.coeff N f
  else (F z - ∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * z ^ k) / z ^ N

/-- Analyticity and growth bounds for the tail functions of a power series extending analytically
to a domain `Ω ⊇ Metric.ball 0 1`. -/
private theorem szego_tailFun_props {f : ℂ⟦X⟧} {F : ℂ → ℂ} {Ω : Set ℂ} {M : ℝ}
    (hM_pos : 0 < M) (hM_bound : ∀ n : ℕ, ‖_root_.PowerSeries.coeff n f‖ ≤ M)
    (hrad : _root_.PowerSeries.HasConvergenceRadius f 1)
    (hF_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = _root_.PowerSeries.evalSeries f z)
    (hF_an : AnalyticOnNhd ℂ F Ω) :
    (∀ N : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      szegoTailFun f F N z = _root_.PowerSeries.evalSeries (szegoTailSeries f N) z) ∧
    (∀ N : ℕ, AnalyticOnNhd ℂ (szegoTailFun f F N) Ω) ∧
    (∀ N : ℕ, ∀ z : ℂ, ‖z‖ < 1 → ‖szegoTailFun f F N z‖ ≤ M / (1 - ‖z‖)) ∧
    (∀ N : ℕ, ∀ z : ℂ, 1 < ‖z‖ → ‖szegoTailFun f F N z‖ ≤ ‖F z‖ + M / (‖z‖ - 1)) := by
  -- Step 1: Identify `szegoTailFun f F N` with the shifted power series on `ball 0 1`.
  have htail_eq_ball : ∀ N : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      szegoTailFun f F N z = _root_.PowerSeries.evalSeries (szegoTailSeries f N) z := by
    intro N z hz
    have hz' : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    by_cases hz0 : z = 0
    · subst hz0
      simp only [szegoTailFun, ↓reduceIte, _root_.PowerSeries.evalSeries_at_zero,
        ← _root_.PowerSeries.coeff_zero_eq_constantCoeff, szegoTailSeries,
        _root_.PowerSeries.coeff_mk, add_zero]
    · simp only [szegoTailFun, hz0, ↓reduceIte, hF_ball z hz]
      have hsum : Summable fun n : ℕ ↦ _root_.PowerSeries.coeff n f * z ^ n :=
        hrad.summable_of_norm_lt hz'
      have hsplit := hsum.sum_add_tsum_nat_add N
      rw [_root_.PowerSeries.evalSeries_def]
      have hsub : (∑' n : ℕ, _root_.PowerSeries.coeff n f * z ^ n) -
            ∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * z ^ k =
          ∑' k : ℕ, _root_.PowerSeries.coeff (k + N) f * z ^ (k + N) :=
        (eq_sub_of_add_eq' hsplit).symm
      rw [hsub]
      have hfac : (∑' k : ℕ, _root_.PowerSeries.coeff (k + N) f * z ^ (k + N)) =
          z ^ N * ∑' k : ℕ, _root_.PowerSeries.coeff (N + k) f * z ^ k := by
        rw [← tsum_mul_left]
        congr 1
        ext k
        rw [add_comm k N, pow_add]
        ring
      rw [hfac, mul_div_cancel_left₀ _ (pow_ne_zero N hz0), _root_.PowerSeries.evalSeries_def]
      congr 1
      ext k
      simp only [szegoTailSeries, _root_.PowerSeries.coeff_mk]
  -- Step 2: Deduce analyticity of `szegoTailFun f F N` on `Ω`.
  have htail_an : ∀ N : ℕ, AnalyticOnNhd ℂ (szegoTailFun f F N) Ω := by
    intro N z hz
    by_cases hz1 : z ∈ Metric.ball (0 : ℂ) 1
    · have hts_an : AnalyticOnNhd ℂ
          (_root_.PowerSeries.evalSeries (szegoTailSeries f N)) (Metric.ball 0 1) :=
        analyticOnNhd_evalSeries_ball_of_bounded (C := M) fun k ↦ by
          simpa only [szegoTailSeries, _root_.PowerSeries.coeff_mk] using hM_bound (N + k)
      exact (hts_an z hz1).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball 0 1, Metric.isOpen_ball.mem_nhds hz1,
            fun w hw ↦ (htail_eq_ball N w hw).symm⟩)
    · have hz0 : z ≠ 0 := by
        intro h
        subst h
        exact hz1 (Metric.mem_ball_self zero_lt_one)
      have hsum_an : AnalyticAt ℂ
          (fun w : ℂ ↦ ∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * w ^ k) z := by
        have hpoly_eq : (fun w : ℂ ↦ ∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * w ^ k) =
            fun w : ℂ ↦ (∑ k ∈ Finset.range N,
              Polynomial.monomial k (_root_.PowerSeries.coeff k f)).eval w := by
          ext w
          change (∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * w ^ k) =
            (Polynomial.evalRingHom w)
              (∑ k ∈ Finset.range N, Polynomial.monomial k (_root_.PowerSeries.coeff k f))
          rw [map_sum]
          simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
        rw [hpoly_eq]
        exact AnalyticOnNhd.eval_polynomial _ z (Set.mem_univ z)
      have hdiv_an : AnalyticAt ℂ (fun w : ℂ ↦
          (F w - ∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * w ^ k) / w ^ N) z :=
        ((hF_an z hz).sub hsum_an).div (analyticAt_id.pow N) (pow_ne_zero N hz0)
      refine hdiv_an.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{w : ℂ | w ≠ 0}, isOpen_ne.mem_nhds hz0, fun w hw ↦ ?_⟩)
      simp only [szegoTailFun, Set.mem_ofPred_eq.mp hw, ↓reduceIte]
  -- Step 3: Establish interior (`‖z‖ < 1`) and exterior (`1 < ‖z‖`) uniform growth bounds.
  have htail_bound_lt : ∀ N : ℕ, ∀ z : ℂ, ‖z‖ < 1 → ‖szegoTailFun f F N z‖ ≤ M / (1 - ‖z‖) := by
    intro N z hz
    rw [htail_eq_ball N z (by simpa only [Metric.mem_ball, dist_zero_right] using hz),
      _root_.PowerSeries.evalSeries_def]
    have hgeom : Summable fun k : ℕ ↦ M * ‖z‖ ^ k :=
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left M
    have hterm_le : ∀ k : ℕ, ‖_root_.PowerSeries.coeff k (szegoTailSeries f N) * z ^ k‖ ≤
        M * ‖z‖ ^ k := fun k ↦ by
      rw [norm_mul, norm_pow, szegoTailSeries, _root_.PowerSeries.coeff_mk]
      exact mul_le_mul_of_nonneg_right (hM_bound (N + k)) (pow_nonneg (norm_nonneg z) k)
    have hsum_norm : Summable fun k : ℕ ↦
        ‖_root_.PowerSeries.coeff k (szegoTailSeries f N) * z ^ k‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
    calc
      ‖∑' k : ℕ, _root_.PowerSeries.coeff k (szegoTailSeries f N) * z ^ k‖
        ≤ ∑' k : ℕ, ‖_root_.PowerSeries.coeff k (szegoTailSeries f N) * z ^ k‖ :=
            norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, M * ‖z‖ ^ k := hsum_norm.tsum_le_tsum hterm_le hgeom
      _ = M * ∑' k : ℕ, ‖z‖ ^ k := tsum_mul_left
      _ = M / (1 - ‖z‖) := by
            rw [tsum_geometric_of_lt_one (norm_nonneg z) hz, div_eq_mul_inv]
  have htail_bound_gt : ∀ N : ℕ, ∀ z : ℂ, 1 < ‖z‖ →
      ‖szegoTailFun f F N z‖ ≤ ‖F z‖ + M / (‖z‖ - 1) := by
    intro N z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hpow_ge : (1 : ℝ) ≤ ‖z‖ ^ N := one_le_pow₀ hz.le
    have hpow_pos : 0 < ‖z‖ ^ N := by linarith
    simp only [szegoTailFun, hz0, ↓reduceIte, norm_div, norm_pow]
    have htri : ‖F z - ∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * z ^ k‖ ≤
        ‖F z‖ + ∑ k ∈ Finset.range N, M * ‖z‖ ^ k := by
      calc
        ‖F z - ∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * z ^ k‖
          ≤ ‖F z‖ + ‖∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * z ^ k‖ :=
              norm_sub_le _ _
        _ ≤ ‖F z‖ + ∑ k ∈ Finset.range N, ‖_root_.PowerSeries.coeff k f * z ^ k‖ :=
              add_le_add_right (norm_sum_le _ _) _
        _ ≤ ‖F z‖ + ∑ k ∈ Finset.range N, M * ‖z‖ ^ k := by
              refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_right (hM_bound k) (pow_nonneg (norm_nonneg z) k)
    have hF_div : ‖F z‖ / ‖z‖ ^ N ≤ ‖F z‖ := div_le_self (norm_nonneg _) hpow_ge
    have hgeom_div : (∑ k ∈ Finset.range N, M * ‖z‖ ^ k) / ‖z‖ ^ N ≤ M / (‖z‖ - 1) := by
      rw [← Finset.mul_sum, mul_div_assoc]
      calc
        M * ((∑ k ∈ Finset.range N, ‖z‖ ^ k) / ‖z‖ ^ N)
          ≤ M * (1 / (‖z‖ - 1)) := mul_le_mul_of_nonneg_left (geom_sum_div_pow_le hz N) hM_pos.le
        _ = M / (‖z‖ - 1) := by ring
    calc
      ‖F z - ∑ k ∈ Finset.range N, _root_.PowerSeries.coeff k f * z ^ k‖ / ‖z‖ ^ N
        ≤ (‖F z‖ + ∑ k ∈ Finset.range N, M * ‖z‖ ^ k) / ‖z‖ ^ N :=
            div_le_div_of_nonneg_right htri hpow_pos.le
      _ = ‖F z‖ / ‖z‖ ^ N + (∑ k ∈ Finset.range N, M * ‖z‖ ^ k) / ‖z‖ ^ N := add_div _ _ _
      _ ≤ ‖F z‖ + M / (‖z‖ - 1) := add_le_add hF_div hgeom_div
  exact ⟨htail_eq_ball, htail_an, htail_bound_lt, htail_bound_gt⟩

/-! ### Szegő's theorem: eventual periodicity from analytic continuation -/

private theorem szego_tail_diff_eq_of_eq_lt {f : ℂ⟦X⟧} {F : ℂ → ℂ} {M : ℝ}
    (hM_bound : ∀ n : ℕ, ‖_root_.PowerSeries.coeff n f‖ ≤ M)
    (htail_eq_ball : ∀ N : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      szegoTailFun f F N z = _root_.PowerSeries.evalSeries (szegoTailSeries f N) z)
    {N₁ N₂ k₀ : ℕ} (hk₀_min : ∀ k < k₀,
      _root_.PowerSeries.coeff (N₁ + k) f = _root_.PowerSeries.coeff (N₂ + k) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    szegoTailFun f F N₁ z - szegoTailFun f F N₂ z =
      z ^ k₀ * _root_.PowerSeries.evalSeries
        (_root_.PowerSeries.mk fun j ↦
          _root_.PowerSeries.coeff (N₁ + k₀ + j) f - _root_.PowerSeries.coeff (N₂ + k₀ + j) f)
        z := by
  have hz_norm : ‖z‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  let d : ℂ⟦X⟧ := _root_.PowerSeries.mk fun j ↦
    _root_.PowerSeries.coeff (N₁ + k₀ + j) f - _root_.PowerSeries.coeff (N₂ + k₀ + j) f
  rw [htail_eq_ball N₁ z hz, htail_eq_ball N₂ z hz,
    _root_.PowerSeries.evalSeries_def, _root_.PowerSeries.evalSeries_def]
  have hsum_tail : ∀ N : ℕ, Summable fun k : ℕ ↦
      _root_.PowerSeries.coeff k (szegoTailSeries f N) * z ^ k := fun N ↦ by
    have hgeom : Summable fun k : ℕ ↦ M * ‖z‖ ^ k :=
      (summable_geometric_of_lt_one (norm_nonneg _) hz_norm).mul_left M
    refine Summable.of_norm_bounded hgeom fun k ↦ ?_
    rw [norm_mul, norm_pow, szegoTailSeries, _root_.PowerSeries.coeff_mk]
    exact mul_le_mul_of_nonneg_right (hM_bound _) (pow_nonneg (norm_nonneg _) k)
  have hsum1 := hsum_tail N₁
  have hsum2 := hsum_tail N₂
  rw [← hsum1.tsum_sub hsum2]
  have hsplit := (hsum1.sub hsum2).sum_add_tsum_nat_add k₀
  have hzero_fin :
      ∑ k ∈ Finset.range k₀,
        (_root_.PowerSeries.coeff k (szegoTailSeries f N₁) * z ^ k -
          _root_.PowerSeries.coeff k (szegoTailSeries f N₂) * z ^ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [szegoTailSeries, _root_.PowerSeries.coeff_mk,
      hk₀_min k (Finset.mem_range.mp hk), sub_self]
  rw [hzero_fin, zero_add] at hsplit
  rw [← hsplit, _root_.PowerSeries.evalSeries_def, ← tsum_mul_left]
  congr 1
  ext j
  have hc1 : _root_.PowerSeries.coeff (j + k₀) (szegoTailSeries f N₁) =
      _root_.PowerSeries.coeff (N₁ + k₀ + j) f := by
    simpa only [szegoTailSeries, _root_.PowerSeries.coeff_mk] using
      congrArg (fun k ↦ _root_.PowerSeries.coeff k f) (show N₁ + (j + k₀) = N₁ + k₀ + j by omega)
  have hc2 : _root_.PowerSeries.coeff (j + k₀) (szegoTailSeries f N₂) =
      _root_.PowerSeries.coeff (N₂ + k₀ + j) f := by
    simpa only [szegoTailSeries, _root_.PowerSeries.coeff_mk] using
      congrArg (fun k ↦ _root_.PowerSeries.coeff k f) (show N₂ + (j + k₀) = N₂ + k₀ + j by omega)
  have hcd : _root_.PowerSeries.coeff j d =
      _root_.PowerSeries.coeff (N₁ + k₀ + j) f - _root_.PowerSeries.coeff (N₂ + k₀ + j) f :=
    _root_.PowerSeries.coeff_mk j _
  rw [hc1, hc2, hcd, pow_add]
  ring

private theorem szego_circle_uniform_bound {f : ℂ⟦X⟧} {F : ℂ → ℂ} {M : ℝ}
    (hM_bound : ∀ n : ℕ, ‖_root_.PowerSeries.coeff n f‖ ≤ M)
    (htail_bound_lt : ∀ N : ℕ, ∀ z : ℂ, ‖z‖ < 1 → ‖szegoTailFun f F N z‖ ≤ M / (1 - ‖z‖))
    (htail_bound_gt : ∀ N : ℕ, ∀ z : ℂ, 1 < ‖z‖ →
      ‖szegoTailFun f F N z‖ ≤ ‖F z‖ + M / (‖z‖ - 1))
    {φ : ℂ → ℂ} {K CF : ℝ} {w₁ w₂ : ℂ} (hK_pos : 0 < K)
    (hw₁_norm : ‖w₁‖ = 1) (hw₂_norm : ‖w₂‖ = 1) (hCF_nonneg : 0 ≤ CF)
    (hCF_bound : ∀ w : ℂ, ‖w‖ = 1 → ‖F (w * φ w)‖ ≤ CF)
    (hcircle_bound : ∀ w : ℂ, ‖w‖ = 1 → ‖(w - w₁) * (w - w₂)‖ ≤ K * |‖w * φ w‖ - 1|) :
    ∀ N : ℕ, ∀ w : ℂ, ‖w‖ = 1 →
      ‖(w - w₁) * (w - w₂) * szegoTailFun f F N (w * φ w)‖ ≤ 4 * CF + K * M := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM_bound 0)
  let B : ℝ := 4 * CF + K * M
  have hB_nonneg : 0 ≤ B := by positivity
  intro N w hw
  have hcb := hcircle_bound w hw
  have hprod_le4 : ‖(w - w₁) * (w - w₂)‖ ≤ 4 := by
    rw [norm_mul]
    have h1 : ‖w - w₁‖ ≤ 2 := by
      calc
        ‖w - w₁‖ ≤ ‖w‖ + ‖w₁‖ := norm_sub_le _ _
        _ = 2 := by rw [hw, hw₁_norm]; norm_num
    have h2 : ‖w - w₂‖ ≤ 2 := by
      calc
        ‖w - w₂‖ ≤ ‖w‖ + ‖w₂‖ := norm_sub_le _ _
        _ = 2 := by rw [hw, hw₂_norm]; norm_num
    nlinarith [norm_nonneg (w - w₁), norm_nonneg (w - w₂)]
  rw [norm_mul]
  rcases lt_trichotomy ‖w * φ w‖ 1 with hlt | heq | hgt
  · have habs : |‖w * φ w‖ - 1| = 1 - ‖w * φ w‖ := by
      rw [abs_of_neg (by linarith)]; ring
    rw [habs] at hcb
    have htb := htail_bound_lt N (w * φ w) hlt
    have h1sub : 0 < 1 - ‖w * φ w‖ := by linarith
    calc
      ‖(w - w₁) * (w - w₂)‖ * ‖szegoTailFun f F N (w * φ w)‖
        ≤ (K * (1 - ‖w * φ w‖)) * (M / (1 - ‖w * φ w‖)) :=
            mul_le_mul hcb htb (norm_nonneg _) (by positivity)
      _ = K * M := by field_simp [h1sub.ne']
      _ ≤ B := by dsimp only [B]; linarith
  · rw [heq, sub_self, abs_zero, mul_zero] at hcb
    have h0 : ‖(w - w₁) * (w - w₂)‖ = 0 := le_antisymm hcb (norm_nonneg _)
    rw [h0, zero_mul]
    exact hB_nonneg
  · have habs : |‖w * φ w‖ - 1| = ‖w * φ w‖ - 1 := abs_of_pos (by linarith)
    rw [habs] at hcb
    have htb := htail_bound_gt N (w * φ w) hgt
    have hsub1 : 0 < ‖w * φ w‖ - 1 := by linarith
    calc
      ‖(w - w₁) * (w - w₂)‖ * ‖szegoTailFun f F N (w * φ w)‖
        ≤ ‖(w - w₁) * (w - w₂)‖ * (‖F (w * φ w)‖ + M / (‖w * φ w‖ - 1)) :=
            mul_le_mul_of_nonneg_left htb (norm_nonneg _)
      _ = ‖(w - w₁) * (w - w₂)‖ * ‖F (w * φ w)‖ +
          ‖(w - w₁) * (w - w₂)‖ * (M / (‖w * φ w‖ - 1)) := mul_add _ _ _
      _ ≤ 4 * CF + (K * (‖w * φ w‖ - 1)) * (M / (‖w * φ w‖ - 1)) :=
          add_le_add
            (mul_le_mul hprod_le4 (hCF_bound w hw) (norm_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_right hcb (by positivity))
      _ = B := by
          have : (K * (‖w * φ w‖ - 1)) * (M / (‖w * φ w‖ - 1)) = K * M := by
            field_simp [hsub1.ne']
          rw [this]

private theorem szego_maxModulus_contradiction {f : ℂ⟦X⟧} {F : ℂ → ℂ} {Ω : Set ℂ} {M δ : ℝ}
    (hδ_pos : 0 < δ) (hM_bound : ∀ n : ℕ, ‖_root_.PowerSeries.coeff n f‖ ≤ M)
    (hδ_sep : ∀ m n : ℕ, _root_.PowerSeries.coeff m f ≠ _root_.PowerSeries.coeff n f →
      δ ≤ ‖_root_.PowerSeries.coeff m f - _root_.PowerSeries.coeff n f‖)
    (htail_eq_ball : ∀ N : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      szegoTailFun f F N z = _root_.PowerSeries.evalSeries (szegoTailSeries f N) z)
    (htail_an : ∀ N : ℕ, AnalyticOnNhd ℂ (szegoTailFun f F N) Ω)
    {φ : ℂ → ℂ} {ε B : ℝ} {w₁ w₂ : ℂ} (hε_pos : 0 < ε)
    (hw₁_norm : ‖w₁‖ = 1) (hw₂_norm : ‖w₂‖ = 1)
    (hφ_an : AnalyticOnNhd ℂ φ (Metric.closedBall 0 1)) (hφ0_norm : ‖φ 0‖ = Real.exp (ε / 2))
    (hψ_maps : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, w * φ w ∈ Ω)
    (hu_bound : ∀ N : ℕ, ∀ w : ℂ, ‖w‖ = 1 →
      ‖(w - w₁) * (w - w₂) * szegoTailFun f F N (w * φ w)‖ ≤ B)
    {L N₁ N₂ : ℕ} (hL_ineq : 2 * B < δ * Real.exp ((ε / 2) * (L : ℝ)))
    (hmatch : ∀ k < L,
      _root_.PowerSeries.coeff (N₁ + k) f = _root_.PowerSeries.coeff (N₂ + k) f)
    (hne_ex : ∃ k : ℕ,
      _root_.PowerSeries.coeff (N₁ + k) f ≠ _root_.PowerSeries.coeff (N₂ + k) f) : False := by
  classical
  let ψ : ℂ → ℂ := fun w ↦ w * φ w
  have hψ_an : AnalyticOnNhd ℂ ψ (Metric.closedBall 0 1) := fun w hw ↦
    analyticAt_id.mul (hφ_an w hw)
  let u : ℕ → ℂ → ℂ := fun N w ↦ (w - w₁) * (w - w₂) * szegoTailFun f F N (ψ w)
  let k₀ : ℕ := Nat.find hne_ex
  have hk₀_ne : _root_.PowerSeries.coeff (N₁ + k₀) f ≠ _root_.PowerSeries.coeff (N₂ + k₀) f :=
    Nat.find_spec hne_ex
  have hk₀_min : ∀ k < k₀,
      _root_.PowerSeries.coeff (N₁ + k) f = _root_.PowerSeries.coeff (N₂ + k) f := fun k hk ↦
    by_contra fun hne ↦ Nat.find_min hne_ex hk hne
  have hL_le_k₀ : L ≤ k₀ := by
    by_contra hlt
    push Not at hlt
    exact hk₀_ne (hmatch k₀ hlt)
  let Ufun : ℂ → ℂ := fun w ↦
    if w = 0 then w₁ * w₂ * (φ 0) ^ k₀ *
      (_root_.PowerSeries.coeff (N₁ + k₀) f - _root_.PowerSeries.coeff (N₂ + k₀) f)
    else (u N₁ w - u N₂ w) / w ^ k₀
  have hu_an : ∀ N : ℕ, AnalyticOnNhd ℂ (u N) (Metric.closedBall 0 1) := fun N w hw ↦
    ((analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)).mul
      ((htail_an N (ψ w) (hψ_maps w hw)).comp (hψ_an w hw))
  -- Step 1: Remove the removable singularity at `w = 0` so `Ufun` is analytic on `closedBall 0 1`.
  have hUfun_an : AnalyticOnNhd ℂ Ufun (Metric.closedBall 0 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      let d : ℂ⟦X⟧ := _root_.PowerSeries.mk fun j ↦
        _root_.PowerSeries.coeff (N₁ + k₀ + j) f - _root_.PowerSeries.coeff (N₂ + k₀ + j) f
      have hd_an : AnalyticOnNhd ℂ (_root_.PowerSeries.evalSeries d) (Metric.ball 0 1) :=
        analyticOnNhd_evalSeries_ball_of_bounded (C := 2 * M) fun j ↦ by
          rw [show _root_.PowerSeries.coeff j d =
              _root_.PowerSeries.coeff (N₁ + k₀ + j) f - _root_.PowerSeries.coeff (N₂ + k₀ + j) f
            from _root_.PowerSeries.coeff_mk j _]
          calc
            ‖_root_.PowerSeries.coeff (N₁ + k₀ + j) f - _root_.PowerSeries.coeff (N₂ + k₀ + j) f‖
              ≤ ‖_root_.PowerSeries.coeff (N₁ + k₀ + j) f‖ +
                  ‖_root_.PowerSeries.coeff (N₂ + k₀ + j) f‖ := norm_sub_le _ _
            _ ≤ 2 * M := by linarith [hM_bound (N₁ + k₀ + j), hM_bound (N₂ + k₀ + j)]
      have hψ0 : ψ 0 = 0 := by simp only [ψ, zero_mul]
      have h0_cl : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := Metric.mem_closedBall_self zero_le_one
      have hV_nhds : {ζ : ℂ | ψ ζ ∈ Metric.ball (0 : ℂ) 1} ∈ 𝓝 (0 : ℂ) :=
        (hψ_an 0 h0_cl).continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (by simp only [hψ0, Metric.mem_ball_self zero_lt_one]))
      let G : ℂ → ℂ := fun ζ ↦
        (ζ - w₁) * (ζ - w₂) * (φ ζ) ^ k₀ * _root_.PowerSeries.evalSeries d (ψ ζ)
      have hG_an : AnalyticAt ℂ G 0 := by
        have h1 : AnalyticAt ℂ (fun ζ : ℂ ↦ (ζ - w₁) * (ζ - w₂)) 0 :=
          (analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)
        have h2 : AnalyticAt ℂ (fun ζ : ℂ ↦ (φ ζ) ^ k₀) 0 := (hφ_an 0 h0_cl).pow k₀
        have h3 : AnalyticAt ℂ (fun ζ : ℂ ↦ _root_.PowerSeries.evalSeries d (ψ ζ)) 0 :=
          (hd_an (ψ 0) (by simp only [hψ0, Metric.mem_ball_self zero_lt_one])).comp
            (hψ_an 0 h0_cl)
        exact (h1.mul h2).mul h3
      refine hG_an.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{ζ : ℂ | ψ ζ ∈ Metric.ball (0 : ℂ) 1}, hV_nhds, fun ζ hζ ↦ ?_⟩)
      by_cases hζ0 : ζ = 0
      · subst hζ0
        simp only [G, Ufun, ↓reduceIte, hψ0, _root_.PowerSeries.evalSeries_at_zero,
          zero_sub, neg_mul_neg]
        have hd0 : _root_.PowerSeries.constantCoeff d =
            _root_.PowerSeries.coeff (N₁ + k₀) f - _root_.PowerSeries.coeff (N₂ + k₀) f := by
          rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff]
          exact _root_.PowerSeries.coeff_mk 0 _
        rw [hd0]
      · simp only [Ufun, hζ0, ↓reduceIte, u]
        have hdiff := szego_tail_diff_eq_of_eq_lt hM_bound htail_eq_ball hk₀_min hζ
        have hnum : (ζ - w₁) * (ζ - w₂) * szegoTailFun f F N₁ (ψ ζ) -
            (ζ - w₁) * (ζ - w₂) * szegoTailFun f F N₂ (ψ ζ) = ζ ^ k₀ * G ζ := by
          calc
            (ζ - w₁) * (ζ - w₂) * szegoTailFun f F N₁ (ψ ζ) -
                (ζ - w₁) * (ζ - w₂) * szegoTailFun f F N₂ (ψ ζ)
              = (ζ - w₁) * (ζ - w₂) *
                  (szegoTailFun f F N₁ (ψ ζ) - szegoTailFun f F N₂ (ψ ζ)) := by ring
            _ = (ζ - w₁) * (ζ - w₂) * ((ψ ζ) ^ k₀ * _root_.PowerSeries.evalSeries d (ψ ζ)) := by
                  rw [hdiff]
            _ = ζ ^ k₀ * G ζ := by simp only [ψ, G]; rw [mul_pow]; ring
        rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero k₀ hζ0)]
    · have hdiv_an : AnalyticAt ℂ (fun ζ : ℂ ↦ (u N₁ ζ - u N₂ ζ) / ζ ^ k₀) w :=
        ((hu_an N₁ w hw).sub (hu_an N₂ w hw)).div (analyticAt_id.pow k₀) (pow_ne_zero k₀ hw0)
      refine hdiv_an.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{ζ : ℂ | ζ ≠ 0}, isOpen_ne.mem_nhds hw0, fun ζ hζ ↦ ?_⟩)
      simp only [Ufun, Set.mem_ofPred_eq.mp hζ, ↓reduceIte]
  -- Step 2: Apply maximum modulus on `ball 0 1` to contradict `2 * B < δ * exp(ε * L / 2)`.
  have hdiff : DiffContOnCl ℂ Ufun (Metric.ball 0 1) :=
    ⟨hUfun_an.differentiableOn.mono Metric.ball_subset_closedBall,
      hUfun_an.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) 1), ‖Ufun w‖ ≤ 2 * B := by
    intro w hw
    have hw_sphere : ‖w‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    simp only [Ufun, hw0, ↓reduceIte, norm_div, norm_pow, hw_sphere, one_pow, div_one]
    calc
      ‖u N₁ w - u N₂ w‖ ≤ ‖u N₁ w‖ + ‖u N₂ w‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hu_bound N₁ w hw_sphere) (hu_bound N₂ w hw_sphere)
      _ = 2 * B := by ring
  have hmax : ‖Ufun 0‖ ≤ 2 * B :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfront
      (subset_closure (Metric.mem_ball_self zero_lt_one))
  have hU0_norm : ‖Ufun 0‖ = Real.exp ((ε / 2) * (k₀ : ℝ)) *
      ‖_root_.PowerSeries.coeff (N₁ + k₀) f - _root_.PowerSeries.coeff (N₂ + k₀) f‖ := by
    simp only [Ufun, ↓reduceIte, norm_mul, norm_pow, hw₁_norm, hw₂_norm, one_mul, hφ0_norm]
    rw [← Real.exp_natCast_mul, mul_comm (k₀ : ℝ) (ε / 2)]
  have hexp_mono : Real.exp ((ε / 2) * (L : ℝ)) ≤ Real.exp ((ε / 2) * (k₀ : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hL_le_k₀) (by linarith))
  have hU0_ge : δ * Real.exp ((ε / 2) * (L : ℝ)) ≤ ‖Ufun 0‖ := by
    rw [hU0_norm, mul_comm δ]
    exact mul_le_mul hexp_mono (hδ_sep _ _ hk₀_ne) hδ_pos.le (Real.exp_pos _).le
  linarith

/-- **Szegő's Natural Boundary Theorem (eventual periodicity form)**: if `f : ℂ⟦X⟧` has only
finitely many distinct coefficients and admits an analytic continuation at some point `z₀` on the
unit circle `‖z₀‖ = 1`, then its coefficient sequence is eventually periodic. -/
theorem szego_eventually_periodic_of_finite_range_coeff_of_hasAnalyticContinuationAt
    {f : ℂ⟦X⟧} (hfin : (Set.range (fun n : ℕ ↦ _root_.PowerSeries.coeff n f)).Finite)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) (hcont : _root_.PowerSeries.HasAnalyticContinuationAt f 1 z₀) :
    ∃ m N : ℕ, 0 < m ∧ ∀ n ≥ N,
      _root_.PowerSeries.coeff (n + m) f = _root_.PowerSeries.coeff n f := by
  classical
  -- Step 1: Handle the polynomial case (eventually zero coefficients).
  by_cases hpoly : ∃ N : ℕ, ∀ n ≥ N, _root_.PowerSeries.coeff n f = 0
  · obtain ⟨N, hN⟩ := hpoly
    refine ⟨1, N, zero_lt_one, fun n hn ↦ ?_⟩
    rw [hN (n + 1) (by omega), hN n hn]
  have hinf : ∀ N : ℕ, ∃ n ≥ N, _root_.PowerSeries.coeff n f ≠ 0 := fun N ↦ by
    by_contra h
    push Not at h
    exact hpoly ⟨N, h⟩
  have hrad : _root_.PowerSeries.HasConvergenceRadius f 1 :=
    hasConvergenceRadius_one_of_finite_range_coeff_of_not_eventually_zero hfin hinf
  obtain ⟨M, δ, hM_pos, hδ_pos, hM_bound, hδ_sep⟩ := exists_bounds_of_finite_range hfin
  -- Step 2: Unpack the analytic continuation and glue `F` on `Ω = ball 0 1 ∪ ball z₀ (2 * η)`.
  rw [_root_.PowerSeries.hasAnalyticContinuationAt_def] at hcont
  obtain ⟨U, g, hU_open, hz₀U, hg_an, hgf⟩ := hcont
  obtain ⟨rU, hrU_pos, hball_rU⟩ := Metric.isOpen_iff.mp hU_open z₀ hz₀U
  let η : ℝ := min (rU / 3) (1 / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  have hball_U : Metric.ball z₀ (2 * η) ⊆ U := fun z hz ↦ by
    apply hball_rU
    rw [Metric.mem_ball] at hz ⊢
    linarith [min_le_left (rU / 3) (1 / 2)]
  let Ω : Set ℂ := Metric.ball 0 1 ∪ Metric.ball z₀ (2 * η)
  let F : ℂ → ℂ := fun z ↦ if ‖z‖ < 1 then _root_.PowerSeries.evalSeries f z else g z
  have hF_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, F z = _root_.PowerSeries.evalSeries f z := fun z hz ↦
    ite_eq_left (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  have hF_cont : ∀ z ∈ Metric.ball z₀ (2 * η), F z = g z := fun z hz ↦ by
    by_cases hlt : ‖z‖ < 1
    · rw [show F z = _root_.PowerSeries.evalSeries f z from ite_eq_left hlt]
      exact (hgf z ⟨hball_U hz, by simpa only [Metric.mem_ball, dist_zero_right] using hlt⟩).symm
    · exact ite_eq_right hlt
  have hF_an : AnalyticOnNhd ℂ F Ω := fun z hz ↦ by
    rcases hz with hz1 | hz2
    · exact (hrad.analyticOnNhd_ball z hz1).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball 0 1, Metric.isOpen_ball.mem_nhds hz1, fun w hw ↦ (hF_ball w hw).symm⟩)
    · exact (hg_an z (hball_U hz2)).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball z₀ (2 * η), Metric.isOpen_ball.mem_nhds hz2,
            fun w hw ↦ (hF_cont w hw).symm⟩)
  -- Step 3: Obtain tail functions, Szegő's test map `ψ(w) = w * φ(w)`, and uniform circle bound.
  obtain ⟨htail_eq_ball, htail_an, htail_bound_lt, htail_bound_gt⟩ :=
    szego_tailFun_props hM_pos hM_bound hrad hF_ball hF_an
  obtain ⟨φ, ε, K, w₁, w₂, hε_pos, hK_pos, hw₁_norm, hw₂_norm, hφ_an, hφ0_norm, hψ_maps,
    hcircle_bound⟩ := exists_szego_test_map hz₀ hη_pos hη_le
  let ψ : ℂ → ℂ := fun w ↦ w * φ w
  have hψ_an : AnalyticOnNhd ℂ ψ (Metric.closedBall 0 1) := fun w hw ↦
    analyticAt_id.mul (hφ_an w hw)
  have hFψ_an : AnalyticOnNhd ℂ (fun w ↦ F (ψ w)) (Metric.closedBall 0 1) := fun w hw ↦
    (hF_an (ψ w) (hψ_maps w hw)).comp (hψ_an w hw)
  have hFψ_cont : ContinuousOn (fun w ↦ F (ψ w)) (Metric.sphere 0 1) :=
    hFψ_an.continuousOn.mono Metric.sphere_subset_closedBall
  obtain ⟨CF₀, hCF₀⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hFψ_cont
  let CF : ℝ := max CF₀ 0
  have hu_bound := szego_circle_uniform_bound hM_bound htail_bound_lt htail_bound_gt hK_pos
    hw₁_norm hw₂_norm (le_max_right _ _)
    (fun w hw ↦ (hCF₀ w (by simpa only [Metric.mem_sphere, dist_zero_right] using hw)).trans
      (le_max_left _ _))
    hcircle_bound
  -- Step 4: Pigeonhole on `L`-blocks of coefficients + maximum modulus contradiction if mismatch.
  let B : ℝ := 4 * CF + K * M
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 * B / δ) / (ε / 2))
  have hL_ineq : 2 * B < δ * Real.exp ((ε / 2) * (L : ℝ)) := by
    have h1 : 2 * B / δ < (ε / 2) * (L : ℝ) := by
      have := (div_lt_iff₀ (show (0 : ℝ) < ε / 2 by linarith)).mp hL
      linarith
    have h2 : 2 * B < δ * ((ε / 2) * (L : ℝ)) := by linarith [(div_lt_iff₀ hδ_pos).mp h1]
    have h3 : 1 + (ε / 2) * (L : ℝ) ≤ Real.exp ((ε / 2) * (L : ℝ)) := by
      linarith [Real.add_one_le_exp ((ε / 2) * (L : ℝ))]
    nlinarith
  let Sset : Set ℂ := Set.range (fun n : ℕ ↦ _root_.PowerSeries.coeff n f)
  let instFiniteSset : Finite Sset := hfin.to_subtype
  let Φ : ℕ → (Fin L → Sset) := fun N k ↦ ⟨_root_.PowerSeries.coeff (N + k) f, ⟨N + k, rfl⟩⟩
  obtain ⟨a, b, hab, hΦab⟩ := Finite.exists_ne_map_eq_of_infinite Φ
  have hpair : ∃ N₁ N₂ : ℕ, N₁ < N₂ ∧ ∀ k < L,
      _root_.PowerSeries.coeff (N₁ + k) f = _root_.PowerSeries.coeff (N₂ + k) f := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt, fun k hk ↦ congrArg Subtype.val (congrFun hΦab ⟨k, hk⟩)⟩
    · exact ⟨b, a, hgt, fun k hk ↦ (congrArg Subtype.val (congrFun hΦab ⟨k, hk⟩)).symm⟩
  obtain ⟨N₁, N₂, hN₁₂, hmatch⟩ := hpair
  by_cases hall : ∀ k : ℕ,
      _root_.PowerSeries.coeff (N₁ + k) f = _root_.PowerSeries.coeff (N₂ + k) f
  · refine ⟨N₂ - N₁, N₁, Nat.sub_pos_of_lt hN₁₂, fun n hn ↦ ?_⟩
    have h1 : _root_.PowerSeries.coeff (n + (N₂ - N₁)) f =
        _root_.PowerSeries.coeff (N₂ + (n - N₁)) f :=
      congrArg (fun k ↦ _root_.PowerSeries.coeff k f) (by omega)
    have h2 : _root_.PowerSeries.coeff n f = _root_.PowerSeries.coeff (N₁ + (n - N₁)) f :=
      congrArg (fun k ↦ _root_.PowerSeries.coeff k f) (by omega)
    rw [h1, h2]
    exact (hall (n - N₁)).symm
  · have hne_ex : ∃ k : ℕ,
        _root_.PowerSeries.coeff (N₁ + k) f ≠ _root_.PowerSeries.coeff (N₂ + k) f := by
      by_contra h
      push Not at h
      exact hall h
    exact absurd
      (szego_maxModulus_contradiction hδ_pos hM_bound hδ_sep htail_eq_ball htail_an
        hε_pos hw₁_norm hw₂_norm hφ_an hφ0_norm hψ_maps hu_bound hL_ineq hmatch hne_ex)
      id

/-! ### Rationality and natural boundary dichotomy -/

private theorem exists_polynomial_of_coeff_eq_zero_ge {g : ℂ⟦X⟧} {N : ℕ}
    (hN : ∀ n ≥ N, _root_.PowerSeries.coeff n g = 0) :
    ∃ P : Polynomial ℂ, (P : ℂ⟦X⟧) = g := by
  refine ⟨∑ k ∈ Finset.range N, Polynomial.monomial k (_root_.PowerSeries.coeff k g), ?_⟩
  ext n
  rw [Polynomial.coeff_coe]
  change (Polynomial.lcoeff ℂ n)
      (∑ k ∈ Finset.range N, Polynomial.monomial k (_root_.PowerSeries.coeff k g)) =
    _root_.PowerSeries.coeff n g
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hlt : n < N
  · rw [Finset.sum_eq_single n]
    · exact Finsupp.single_eq_same
    · intro k _ hkn
      exact Finsupp.single_eq_of_ne hkn.symm
    · intro hn'
      exact absurd (Finset.mem_range.mpr hlt) hn'
  · rw [Finset.sum_eq_zero]
    · exact (hN n (by omega)).symm
    · intro k hk
      have hkl : k < N := Finset.mem_range.mp hk
      have hne : k ≠ n := by omega
      exact Finsupp.single_eq_of_ne hne.symm

/-- If a complex formal power series `f` with finitely many distinct coefficients admits an
analytic continuation at some point `z₀` of modulus `1`, then there exist a polynomial `P : ℂ[X]`
and a positive integer `m` such that `(1 - X ^ m) * f = P` in `ℂ⟦X⟧`. -/
theorem szego_exists_poly_one_sub_X_pow_mul
    {f : ℂ⟦X⟧} (hfin : (Set.range (fun n : ℕ ↦ _root_.PowerSeries.coeff n f)).Finite)
    {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) (hcont : _root_.PowerSeries.HasAnalyticContinuationAt f 1 z₀) :
    ∃ (P : Polynomial ℂ) (m : ℕ), 0 < m ∧
      ((1 - Polynomial.X ^ m : Polynomial ℂ) : ℂ⟦X⟧) * f = (P : ℂ⟦X⟧) := by
  obtain ⟨m, N, hm, hper⟩ :=
    szego_eventually_periodic_of_finite_range_coeff_of_hasAnalyticContinuationAt hfin hz₀ hcont
  let g : ℂ⟦X⟧ := ((1 - Polynomial.X ^ m : Polynomial ℂ) : ℂ⟦X⟧) * f
  have hg_zero : ∀ n ≥ N + m, _root_.PowerSeries.coeff n g = 0 := by
    intro n hn
    have hg_eq : g = f - _root_.PowerSeries.X ^ m * f := by
      simp only [g, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
      ring
    rw [hg_eq, map_sub, _root_.PowerSeries.coeff_X_pow_mul']
    have hmn : m ≤ n := by omega
    simp only [hmn, ↓reduceIte]
    have heq := hper (n - m) (by omega)
    rw [Nat.sub_add_cancel hmn] at heq
    rw [heq, sub_self]
  obtain ⟨P, hP⟩ := exists_polynomial_of_coeff_eq_zero_ge hg_zero
  exact ⟨P, m, hm, hP.symm⟩

/-- **Szegő's Natural Boundary Theorem (dichotomy)**: if a complex formal power series `f : ℂ⟦X⟧`
has only finitely many distinct coefficients, then either `f` has a natural boundary, or there exist
a polynomial `P : ℂ[X]` and a positive integer `m` such that `(1 - X ^ m) * f = P` in `ℂ⟦X⟧`. -/
theorem szego_naturalBoundary_or_rational
    {f : ℂ⟦X⟧} (hfin : (Set.range (fun n : ℕ ↦ _root_.PowerSeries.coeff n f)).Finite) :
    _root_.PowerSeries.HasNaturalBoundary f ∨
      ∃ (P : Polynomial ℂ) (m : ℕ), 0 < m ∧
        ((1 - Polynomial.X ^ m : Polynomial ℂ) : ℂ⟦X⟧) * f = (P : ℂ⟦X⟧) := by
  classical
  by_cases hpoly : ∃ N : ℕ, ∀ n ≥ N, _root_.PowerSeries.coeff n f = 0
  · obtain ⟨N, hN⟩ := hpoly
    obtain ⟨p, hp⟩ := exists_polynomial_of_coeff_eq_zero_ge hN
    refine Or.inr ⟨(1 - Polynomial.X ^ 1) * p, 1, zero_lt_one, ?_⟩
    rw [Polynomial.coe_mul, hp]
  · have hinf : ∀ N : ℕ, ∃ n ≥ N, _root_.PowerSeries.coeff n f ≠ 0 := fun N ↦ by
      by_contra h
      push Not at h
      exact hpoly ⟨N, h⟩
    have hrad : _root_.PowerSeries.HasConvergenceRadius f 1 :=
      hasConvergenceRadius_one_of_finite_range_coeff_of_not_eventually_zero hfin hinf
    by_cases hcont : ∃ z₀ : ℂ, ‖z₀‖ = 1 ∧ _root_.PowerSeries.HasAnalyticContinuationAt f 1 z₀
    · obtain ⟨z₀, hz₀, hc⟩ := hcont
      exact Or.inr (szego_exists_poly_one_sub_X_pow_mul hfin hz₀ hc)
    · left
      rw [_root_.PowerSeries.hasNaturalBoundary_def]
      exact ⟨1, hrad, fun z₀ hz₀ hc ↦ hcont ⟨z₀, hz₀, hc⟩⟩

/-- If `(1 - X ^ m) * f = P` in `ℂ⟦X⟧` with `0 < m` and `f` either has convergence radius `1` or
is a polynomial, then `f.evalSeries z = P.eval z / (1 - z ^ m)` for every `z : ℂ` with `‖z‖ < 1`.
-/
theorem evalSeries_eq_div_one_sub_pow_of_poly_mul
    {f : ℂ⟦X⟧} {P : Polynomial ℂ} {m : ℕ} (hm : 0 < m)
    (hf : _root_.PowerSeries.HasConvergenceRadius f 1 ∨ ∃ p : Polynomial ℂ, f = (p : ℂ⟦X⟧))
    (hmul : ((1 - Polynomial.X ^ m : Polynomial ℂ) : ℂ⟦X⟧) * f = (P : ℂ⟦X⟧))
    {z : ℂ} (hz : ‖z‖ < 1) :
    _root_.PowerSeries.evalSeries f z = P.eval z / (1 - z ^ m) := by
  have hden : 1 - z ^ m ≠ 0 := by
    intro h0
    have hzm : z ^ m = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖z ^ m‖ = 1 := by rw [hzm, norm_one]
    rw [norm_pow] at hnorm
    have hlt : ‖z‖ ^ m < 1 := pow_lt_one₀ (norm_nonneg z) hz hm.ne'
    linarith
  have heq : (1 - z ^ m) * _root_.PowerSeries.evalSeries f z = P.eval z := by
    rcases hf with hrad | ⟨p, rfl⟩
    · have h := hrad.evalSeries_eq_of_poly_mul hmul hz
      simpa only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X] using h
    · have hpoly : (1 - Polynomial.X ^ m : Polynomial ℂ) * p = P := by
        apply Polynomial.coe_injective ℂ
        simpa only [Polynomial.coe_mul] using hmul
      have heval := congrArg (fun Q : Polynomial ℂ ↦ Q.eval z) hpoly
      simpa only [_root_.PowerSeries.evalSeries_coe, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X] using heval
  exact (eq_div_iff hden).mpr (by rw [mul_comm]; exact heq)

end PaperLib.PowerSeries

end
