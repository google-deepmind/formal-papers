/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient

import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polyak–Łojasiewicz Gradient Dominance and Quadratic Growth

This module proves Karimi–Nutini–Schmidt's implication from the smooth Polyak–Łojasiewicz (PL)
gradient-dominance inequality to the global quadratic growth condition on arbitrary real Hilbert
spaces (without convexity or finite dimensionality via discrete gradient-descent path telescoping),
together with the converse implication from quadratic growth to PL for convex differentiable
functions, finite-dimensional and convex attainment of `Optimization.HasQuadraticGrowthOn`, and
nonconvex PL and quartic sharpness witnesses.

## Main declarations

- `Optimization.hasLipschitzGrad_norm_grad_sq_le_two_mul_sub`: self-bounding gradient inequality
  `‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar)` for any global lower bound `fStar ≤ f`.
- `Optimization.isPolyakLojasiewicz_infDist_sq_le`,
  `Optimization.hasQuadraticGrowthOn_of_isPolyakLojasiewicz_convex`,
  `Optimization.hasQuadraticGrowthOn_of_isPolyakLojasiewicz_finiteDimensional`:
  Karimi–Nutini–Schmidt PL-to-quadratic-growth theorems on real Hilbert spaces.
- `Optimization.isPolyakLojasiewicz_of_hasQuadraticGrowthOn`: convex differentiable QG-to-PL
  converse (`μ / 4`-PL from `μ`-quadratic growth).
- `Optimization.exists_nonconvex_pl_and_quadraticGrowth_witness`,
  `Optimization.not_isPolyakLojasiewicz_pow_four_div_four`: nonconvex PL/QG witness via
  `TauCeti.plNonconvexWitness` and quartic sharpness counterexample.

## References

* Lionel Tondji, Ion Necoara, Dirk A. Lorenz, *Acceleration and restart for the randomized
  Bregman-Kaczmarz method*, arXiv:2310.17338 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Optimization

open PaperLib.Optimization (HasQuadraticGrowthOn)

section PLToQuadraticGrowth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Self-bounding gradient inequality from any global lower bound `fStar ≤ f`: if `0 < L`,
`HasLipschitzGrad L f g`, and `∀ y, fStar ≤ f y`, then `‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar)`. -/
theorem hasLipschitzGrad_norm_grad_sq_le_two_mul_sub {L fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hlow : ∀ y : H, fStar ≤ f y)
    (x : H) :
    ‖g x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  have hstep := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - (1 / L) • g x)
  rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hL.le), mul_pow] at hstep
  have h1 : (1 / L) * ‖g x‖ ^ 2 - L / 2 * ((1 / L) ^ 2 * ‖g x‖ ^ 2) = 1 / (2 * L) * ‖g x‖ ^ 2 := by
    have hL0 : L ≠ 0 := hL.ne'
    field_simp
    ring
  have hf_le : fStar ≤ f (x - (1 / L) • g x) := hlow _
  have hdiv : 1 / (2 * L) * ‖g x‖ ^ 2 ≤ f x - fStar := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * L)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at hmul

private lemma gd_step_path_bound {L μ fStar η : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (hη : η ∈ Ioo 0 (2 / L))
    (u₀ : H) (k : ℕ) :
    let u := (fun u ↦ u - η • g u)^[k] u₀
    let uNext := (fun u ↦ u - η • g u)^[k + 1] u₀
    let r := Real.sqrt (f u - fStar)
    let rNext := Real.sqrt (f uNext - fStar)
    (1 - η * L / 2) * Real.sqrt (μ / 2) * ‖uNext - u‖ ≤ r - rNext := by
  intro u uNext r rNext
  have hη_pos : 0 < η := hη.1
  have hηL : η * L < 2 := (lt_div_iff₀ hL).1 hη.2
  have hfac : 0 < 1 - η * L / 2 := by linarith
  have huNext : uNext = u - η • g u := Function.iterate_succ_apply' _ k u₀
  have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq u uNext
  rw [huNext, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le,
    mul_pow, ← huNext] at hsm
  have hdesc : η * (1 - η * L / 2) * ‖g u‖ ^ 2 ≤ (f u - fStar) - (f uNext - fStar) := by
    nlinarith
  have hr_nonneg : 0 ≤ f u - fStar := hpl.sub_nonneg u
  have hrNext_nonneg : 0 ≤ f uNext - fStar := hpl.sub_nonneg uNext
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · have hgnorm := hasLipschitzGrad_norm_grad_sq_le_two_mul_sub hL hsmooth hpl.le_apply u
    rw [← hr0, mul_zero] at hgnorm
    have hgz : g u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hgnorm (sq_nonneg _)))
    have hueq : uNext = u := by rw [huNext, hgz, smul_zero, sub_zero]
    simp [r, rNext, hueq, ← hr0]
  · have hr_sq_pos : 0 < r := Real.sqrt_pos.mpr hr_pos
    have hr_le : rNext ≤ r := by
      refine Real.sqrt_le_sqrt ?_
      have hnn : 0 ≤ η * (1 - η * L / 2) * ‖g u‖ ^ 2 := by positivity
      linarith
    have hsum_le : r + rNext ≤ 2 * r := by linarith
    have hdiff_sq : (r - rNext) * (r + rNext) = (f u - fStar) - (f uNext - fStar) := by
      rw [show (r - rNext) * (r + rNext) = r ^ 2 - rNext ^ 2 by ring,
        Real.sq_sqrt hr_nonneg, Real.sq_sqrt hrNext_nonneg]
    have hpl_sqrt : Real.sqrt (2 * μ) * r ≤ ‖g u‖ := by
      rw [← Real.sqrt_mul (by linarith [hpl.pos] : 0 ≤ 2 * μ), ← Real.sqrt_sq (norm_nonneg (g u))]
      exact Real.sqrt_le_sqrt (hpl.two_mul_sub_le_norm_sq u)
    have hnorm_step : ‖uNext - u‖ = η * ‖g u‖ := by
      rw [huNext, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le]
    have hprod_le : (1 - η * L / 2) * Real.sqrt (2 * μ) * r * ‖uNext - u‖ ≤
        (r - rNext) * (2 * r) := by
      calc (1 - η * L / 2) * Real.sqrt (2 * μ) * r * ‖uNext - u‖
          = η * (1 - η * L / 2) * (Real.sqrt (2 * μ) * r) * ‖g u‖ := by rw [hnorm_step]; ring
        _ ≤ η * (1 - η * L / 2) * ‖g u‖ * ‖g u‖ := by
            have hcoeff : 0 ≤ η * (1 - η * L / 2) := mul_nonneg hη_pos.le hfac.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpl_sqrt hcoeff) (norm_nonneg _)
        _ = η * (1 - η * L / 2) * ‖g u‖ ^ 2 := by ring
        _ ≤ (f u - fStar) - (f uNext - fStar) := hdesc
        _ = (r - rNext) * (r + rNext) := hdiff_sq.symm
        _ ≤ (r - rNext) * (2 * r) := mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.mpr hr_le)
    have halg : Real.sqrt (2 * μ) = 2 * Real.sqrt (μ / 2) := by
      rw [show 2 * μ = 4 * (μ / 2) by ring, Real.sqrt_mul (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hfinal : ((1 - η * L / 2) * Real.sqrt (μ / 2) * ‖uNext - u‖) * (2 * r) ≤
        (r - rNext) * (2 * r) := by
      calc ((1 - η * L / 2) * Real.sqrt (μ / 2) * ‖uNext - u‖) * (2 * r)
          = (1 - η * L / 2) * (2 * Real.sqrt (μ / 2)) * r * ‖uNext - u‖ := by ring
        _ = (1 - η * L / 2) * Real.sqrt (2 * μ) * r * ‖uNext - u‖ := by rw [← halg]
        _ ≤ (r - rNext) * (2 * r) := hprod_le
    exact le_of_mul_le_mul_right hfinal (by positivity)

variable [CompleteSpace H]

private lemma exists_minimizer_approx_of_pl {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (x₀ : H)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ∃ xStar : H, f xStar = fStar ∧
      (1 - ε) * Real.sqrt (μ / 2) * ‖x₀ - xStar‖ ≤ Real.sqrt (f x₀ - fStar) := by
  rcases (hpl.sub_nonneg x₀).eq_or_lt with h0' | hpos'
  · refine ⟨x₀, by linarith, ?_⟩
    simp [← h0']
  let η : ℝ := min (1 / L) (2 * ε / L)
  have hη_pos : 0 < η := lt_min (one_div_pos.mpr hL) (div_pos (by linarith [hε.1]) hL)
  have hη_lt : η < 2 / L := (min_le_left _ _).trans_lt (by
    rw [div_lt_div_iff_of_pos_right hL]; norm_num)
  have hη_mem : η ∈ Ioo 0 (2 / L) := ⟨hη_pos, hη_lt⟩
  have hη_eps : 1 - ε ≤ 1 - η * L / 2 := by
    have hle : η ≤ 2 * ε / L := min_le_right _ _
    have hmul : η * L ≤ 2 * ε := (le_div_iff₀ hL).mp hle
    linarith
  have hfac_pos : 0 < (1 - η * L / 2) * Real.sqrt (μ / 2) := by
    have hμ : 0 < μ := hpl.pos
    have h1 : 0 < 1 - η * L / 2 := by linarith [hε.2]
    positivity
  let u : ℕ → H := fun k ↦ (fun z ↦ z - η • g z)^[k] x₀
  let r : ℕ → ℝ := fun k ↦ Real.sqrt (f (u k) - fStar)
  have hstep : ∀ k : ℕ, ‖u (k + 1) - u k‖ ≤
      ((1 - η * L / 2) * Real.sqrt (μ / 2))⁻¹ * (r k - r (k + 1)) := fun k ↦ by
    have hbd := gd_step_path_bound hL hsmooth hpl hη_mem x₀ k
    exact (le_inv_mul_iff₀ hfac_pos).mpr hbd
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, dist (u k) (u (k + 1)) ≤
      ((1 - η * L / 2) * Real.sqrt (μ / 2))⁻¹ * r 0 := fun N ↦ by
    have htele : ∑ k ∈ Finset.range N, (r k - r (k + 1)) = r 0 - r N := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, dist (u k) (u (k + 1))
        = ∑ k ∈ Finset.range N, ‖u (k + 1) - u k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [dist_comm, dist_eq_norm]
      _ ≤ ∑ k ∈ Finset.range N,
            ((1 - η * L / 2) * Real.sqrt (μ / 2))⁻¹ * (r k - r (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ((1 - η * L / 2) * Real.sqrt (μ / 2))⁻¹ * ∑ k ∈ Finset.range N, (r k - r (k + 1)) :=
          (Finset.mul_sum _ _ _).symm
      _ = ((1 - η * L / 2) * Real.sqrt (μ / 2))⁻¹ * (r 0 - r N) := by rw [htele]
      _ ≤ ((1 - η * L / 2) * Real.sqrt (μ / 2))⁻¹ * r 0 := by
          gcongr; exact sub_le_self _ (Real.sqrt_nonneg _)
  have hsumm : Summable fun k : ℕ ↦ dist (u k) (u (k + 1)) :=
    summable_of_sum_range_le (fun _ ↦ dist_nonneg) hsum_le
  have hcauchy : CauchySeq u := cauchySeq_of_summable_dist hsumm
  obtain ⟨xStar, hxStar⟩ := CompleteSpace.complete hcauchy
  have hdecay : Tendsto (fun k ↦ f (u k) - fStar) atTop (𝓝 0) := by
    have h0 := TauCeti.sub_le_pow_mul_of_isPolyakLojasiewicz hL
      hsmooth.apply_le_add_inner_add_div_norm_sq hpl hη_mem x₀ 0
    have hc_pos : 0 < 2 * μ * η * (1 - η * L / 2) := h0.1
    have hbound : ∀ k : ℕ, 0 ≤ f (u k) - fStar ∧
        f (u k) - fStar ≤ (1 - 2 * μ * η * (1 - η * L / 2)) ^ k * (f x₀ - fStar) := fun k ↦ by
      have hk := TauCeti.sub_le_pow_mul_of_isPolyakLojasiewicz hL
        hsmooth.apply_le_add_inner_add_div_norm_sq hpl hη_mem x₀ k
      exact ⟨hk.2.1, hk.2.2⟩
    have h1c_nonneg : 0 ≤ 1 - 2 * μ * η * (1 - η * L / 2) := by
      have h1 := (hbound 1).2
      have h1nn := (hbound 1).1
      rw [pow_one] at h1
      exact nonneg_of_mul_nonneg_left (h1nn.trans h1) hpos'
    have h1c_lt : 1 - 2 * μ * η * (1 - η * L / 2) < 1 := by linarith
    have hpow : Tendsto (fun k : ℕ ↦ (1 - 2 * μ * η * (1 - η * L / 2)) ^ k * (f x₀ - fStar))
        atTop (𝓝 (0 * (f x₀ - fStar))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1c_nonneg h1c_lt).mul_const _
    rw [zero_mul] at hpow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2)
  have hf_lim : Tendsto (fun k ↦ f (u k) - fStar) atTop (𝓝 (f xStar - fStar)) :=
    ((hsmooth.continuous.tendsto xStar).comp hxStar).sub_const fStar
  have hf_star : f xStar = fStar := sub_eq_zero.mp (tendsto_nhds_unique hf_lim hdecay)
  have hdist_le : ‖x₀ - xStar‖ ≤ ((1 - η * L / 2) * Real.sqrt (μ / 2))⁻¹ * r 0 := by
    have hnorm_lim : Tendsto (fun N : ℕ ↦ dist (u 0) (u N)) atTop (𝓝 (dist (u 0) xStar)) :=
      (tendsto_const_nhds.dist hxStar)
    have hnorm_lim' : Tendsto (fun N : ℕ ↦ dist (u 0) (u N)) atTop (𝓝 ‖x₀ - xStar‖) := by
      simpa [u, dist_eq_norm] using hnorm_lim
    refine le_of_tendsto hnorm_lim' (Eventually.of_forall fun N ↦ ?_)
    exact (dist_le_range_sum_dist u N).trans (hsum_le N)
  refine ⟨xStar, hf_star, ?_⟩
  have hmul : (1 - η * L / 2) * Real.sqrt (μ / 2) * ‖x₀ - xStar‖ ≤ r 0 :=
    (le_inv_mul_iff₀ hfac_pos).mp hdist_le
  have hleft : (1 - ε) * Real.sqrt (μ / 2) * ‖x₀ - xStar‖ ≤
      (1 - η * L / 2) * Real.sqrt (μ / 2) * ‖x₀ - xStar‖ := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_eps (Real.sqrt_nonneg _))
      (norm_nonneg _)
  exact hleft.trans hmul

/-- **Karimi–Nutini–Schmidt PL-to-quadratic-growth distance bound** on an arbitrary real Hilbert
space `H` (without convexity or finite dimensionality): if `0 < L`, `HasLipschitzGrad L f g`, and
`IsPolyakLojasiewicz μ fStar f g`, then the minimizer set `{z | f z = fStar}` is nonempty and
`μ / 2 * (Metric.infDist x₀ {z | f z = fStar}) ^ 2 ≤ f x₀ - fStar` for every `x₀ : H`. -/
theorem isPolyakLojasiewicz_infDist_sq_le {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) (x₀ : H) :
    ({z : H | f z = fStar}).Nonempty ∧
      μ / 2 * (Metric.infDist x₀ {z : H | f z = fStar}) ^ 2 ≤ f x₀ - fStar := by
  obtain ⟨xStar0, hxStar0, _⟩ := exists_minimizer_approx_of_pl hL hsmooth hpl x₀ (ε := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  refine ⟨⟨xStar0, hxStar0⟩, ?_⟩
  have heps : ∀ ε ∈ Ioo (0 : ℝ) 1,
      (1 - ε) ^ 2 * (μ / 2) * (Metric.infDist x₀ {z : H | f z = fStar}) ^ 2 ≤ f x₀ - fStar := by
    intro ε hε
    obtain ⟨xStar, hxStar, hbound⟩ := exists_minimizer_approx_of_pl hL hsmooth hpl x₀ hε
    have hinf : Metric.infDist x₀ {z : H | f z = fStar} ≤ ‖x₀ - xStar‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hxStar
    have hle : (1 - ε) * Real.sqrt (μ / 2) * Metric.infDist x₀ {z : H | f z = fStar} ≤
        Real.sqrt (f x₀ - fStar) := by
      calc (1 - ε) * Real.sqrt (μ / 2) * Metric.infDist x₀ {z : H | f z = fStar}
          ≤ (1 - ε) * Real.sqrt (μ / 2) * ‖x₀ - xStar‖ := by
            gcongr; exact mul_nonneg (by linarith [hε.2]) (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (f x₀ - fStar) := hbound
    have hsq := pow_le_pow_left₀ (by
      have h1 : 0 ≤ 1 - ε := by linarith [hε.2]
      have h2 : 0 ≤ Metric.infDist x₀ {z : H | f z = fStar} := Metric.infDist_nonneg
      positivity) hle 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hpl.pos] : 0 ≤ μ / 2),
      Real.sq_sqrt (hpl.sub_nonneg x₀)] at hsq
    linarith
  have hlim : Tendsto (fun ε : ℝ ↦
      (1 - ε) ^ 2 * (μ / 2) * (Metric.infDist x₀ {z : H | f z = fStar}) ^ 2)
      (𝓝[>] 0) (𝓝 ((1 - 0) ^ 2 * (μ / 2) * (Metric.infDist x₀ {z : H | f z = fStar}) ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hevt : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1 - ε) ^ 2 * (μ / 2) * (Metric.infDist x₀ {z : H | f z = fStar}) ^ 2 ≤ f x₀ - fStar :=
    eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ heps ε hε
  simpa using le_of_tendsto hlim hevt

/-- **Karimi–Nutini–Schmidt PL-to-quadratic-growth** for convex smooth PL functions on an arbitrary
real Hilbert space `H` (via Hilbert projection onto the closed convex minimizer set). -/
theorem hasQuadraticGrowthOn_of_isPolyakLojasiewicz_convex {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    HasQuadraticGrowthOn f Set.univ μ := by
  let S : Set H := {z : H | f z = fStar}
  have hne : S.Nonempty := (isPolyakLojasiewicz_infDist_sq_le hL hsmooth hpl 0).1
  have hclosed : IsClosed S := isClosed_eq hsmooth.continuous continuous_const
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hle : f (a • x + b • y) ≤ a * f x + b * f y := hf.2 (mem_univ x) (mem_univ y) ha hb hab
    have hx' : f x = fStar := hx
    have hy' : f y = fStar := hy
    rw [hx', hy', ← add_mul, hab, one_mul] at hle
    exact le_antisymm hle (hpl.le_apply _)
  refine ⟨hpl.pos, Set.univ_nonempty, convex_univ, isClosed_univ, fun x _ ↦ ?_⟩
  let xBar := GameTheory.hilbertProjection S hne hclosed.isComplete hconv x
  have hxBar : xBar ∈ S := GameTheory.hilbertProjection_mem S hne hclosed.isComplete hconv x
  have hmin : ∀ y ∈ Set.univ, f xBar ≤ f y := fun y _ ↦ hxBar.symm ▸ hpl.le_apply y
  have hdist : ‖x - xBar‖ = Metric.infDist x S := by
    rw [GameTheory.norm_sub_hilbertProjection_eq_iInf S hne hclosed.isComplete hconv x,
      Metric.infDist_eq_iInf]
    simp [dist_eq_norm]
  have hqg := (isPolyakLojasiewicz_infDist_sq_le hL hsmooth hpl x).2
  rw [← hdist] at hqg
  have hfxBar : f xBar = fStar := hxBar
  exact ⟨xBar, mem_univ xBar, hmin, by rwa [hfxBar]⟩

/-- **Karimi–Nutini–Schmidt PL-to-quadratic-growth** in finite dimension (without convexity). -/
theorem hasQuadraticGrowthOn_of_isPolyakLojasiewicz_finiteDimensional [FiniteDimensional ℝ H]
    {L μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    HasQuadraticGrowthOn f Set.univ μ := by
  let S : Set H := {z : H | f z = fStar}
  have hclosed : IsClosed S := isClosed_eq hsmooth.continuous continuous_const
  refine ⟨hpl.pos, Set.univ_nonempty, convex_univ, isClosed_univ, fun x _ ↦ ?_⟩
  have hne : S.Nonempty := (isPolyakLojasiewicz_infDist_sq_le hL hsmooth hpl x).1
  obtain ⟨xBar, hxBar, hdist⟩ := hclosed.exists_infDist_eq_dist hne x
  have hmin : ∀ y ∈ Set.univ, f xBar ≤ f y := fun y _ ↦ hxBar.symm ▸ hpl.le_apply y
  have hqg := (isPolyakLojasiewicz_infDist_sq_le hL hsmooth hpl x).2
  rw [hdist, dist_eq_norm] at hqg
  have hfxBar : f xBar = fStar := hxBar
  exact ⟨xBar, mem_univ xBar, hmin, by rwa [hfxBar]⟩

end PLToQuadraticGrowth

section ConvexQGToPL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Convex quadratic growth implies Polyak–Łojasiewicz** (with modulus `μ / 4`): if
`ConvexOn ℝ Set.univ f`, `∀ x, HasFDerivAt f (innerSL ℝ (g x)) x`,
`HasQuadraticGrowthOn f Set.univ μ`, and `f x0 = fStar` minimizes `f`, then
`IsPolyakLojasiewicz (μ / 4) fStar f g`. -/
theorem isPolyakLojasiewicz_of_hasQuadraticGrowthOn {μ fStar : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hd : ∀ x : H, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hQG : HasQuadraticGrowthOn f Set.univ μ)
    (hmin : ∃ x0 : H, f x0 = fStar ∧ ∀ y : H, fStar ≤ f y) :
    TauCeti.IsPolyakLojasiewicz (μ / 4) fStar f g := by
  obtain ⟨x0, hx0, hlow⟩ := hmin
  refine ⟨by linarith [hQG.pos], fun x ↦ ⟨hlow x, ?_⟩⟩
  obtain ⟨xBar, -, hxBar_min, hgrowth⟩ := hQG.exists_isMinOn (mem_univ x)
  have hfxBar : f xBar = fStar := le_antisymm (hx0 ▸ hxBar_min x0 (mem_univ x0)) (hlow xBar)
  rw [hfxBar] at hgrowth
  have hconv := hf.add_inner_le_of_hasFDerivAt (hd x) xBar
  have hdiff : f x - fStar ≤ ⟪g x, x - xBar⟫ := by
    have h1 : ⟪g x, x - xBar⟫ = -⟪g x, xBar - x⟫ := by
      rw [show x - xBar = -(xBar - x) by abel, inner_neg_right]
    linarith [hfxBar]
  have hcs : f x - fStar ≤ ‖g x‖ * ‖x - xBar‖ :=
    hdiff.trans (real_inner_le_norm (g x) (x - xBar))
  have hsub_nn : 0 ≤ f x - fStar := sub_nonneg.mpr (hlow x)
  have hsq : (f x - fStar) ^ 2 ≤ ‖g x‖ ^ 2 * ‖x - xBar‖ ^ 2 := by
    have h := pow_le_pow_left₀ hsub_nn hcs 2
    rwa [mul_pow] at h
  have hμ : 0 < μ := hQG.pos
  have hmul : (f x - fStar) ^ 2 * (μ / 2) ≤ ‖g x‖ ^ 2 * (f x - fStar) := by
    calc (f x - fStar) ^ 2 * (μ / 2)
        ≤ (‖g x‖ ^ 2 * ‖x - xBar‖ ^ 2) * (μ / 2) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = ‖g x‖ ^ 2 * (μ / 2 * ‖x - xBar‖ ^ 2) := by ring
      _ ≤ ‖g x‖ ^ 2 * (f x - fStar) := mul_le_mul_of_nonneg_left hgrowth (sq_nonneg _)
  rcases hsub_nn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact sq_nonneg _
  · have hdiv : (f x - fStar) * (μ / 2) ≤ ‖g x‖ ^ 2 := by
      have h' : ((f x - fStar) * (μ / 2)) * (f x - fStar) ≤ ‖g x‖ ^ 2 * (f x - fStar) := by
        linarith
      exact le_of_mul_le_mul_right h' hpos
    linarith

end ConvexQGToPL

section Witnesses

/-- Positive nonconvex witness: `TauCeti.plNonconvexWitness` satisfies both the Polyak–Łojasiewicz
condition (`μ = 1 / 32`) and global quadratic growth (`μ = 1 / 32`) on `ℝ` without being convex. -/
theorem exists_nonconvex_pl_and_quadraticGrowth_witness :
    ¬ ConvexOn ℝ Set.univ TauCeti.plNonconvexWitness ∧
      TauCeti.IsPolyakLojasiewicz (1 / 32) 0 TauCeti.plNonconvexWitness
        (fun t ↦ 2 * t + 3 * Real.sin (2 * t)) ∧
      HasQuadraticGrowthOn TauCeti.plNonconvexWitness Set.univ (1 / 32) := by
  have hpl := TauCeti.isPolyakLojasiewicz_plNonconvexWitness
  have hsmooth : TauCeti.HasLipschitzGrad (8 : ℝ) TauCeti.plNonconvexWitness
      (fun t ↦ 2 * t + 3 * Real.sin (2 * t)) := by
    refine ⟨by norm_num, fun t ↦ ?_, fun x y ↦ ?_⟩
    · have hd := (TauCeti.hasDerivAt_plNonconvexWitness t).hasFDerivAt
      convert hd using 1
      ext
      simp [innerSL_apply_apply, mul_comm]
    · have hsin : |Real.sin (2 * x) - Real.sin (2 * y)| ≤ |2 * x - 2 * y| :=
        Real.abs_sin_sub_sin_le (2 * x) (2 * y)
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |(2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y))| ≤
          2 * |x - y| + 3 * |Real.sin (2 * x) - Real.sin (2 * y)| := by
        calc |(2 * x + 3 * Real.sin (2 * x)) - (2 * y + 3 * Real.sin (2 * y))|
            = |(2 * (x - y)) + 3 * (Real.sin (2 * x) - Real.sin (2 * y))| := by ring_nf
          _ ≤ |2 * (x - y)| + |3 * (Real.sin (2 * x) - Real.sin (2 * y))| := abs_add_le _ _
          _ = 2 * |x - y| + 3 * |Real.sin (2 * x) - Real.sin (2 * y)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
      have h2 : |2 * x - 2 * y| = 2 * |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
  exact ⟨TauCeti.not_convexOn_plNonconvexWitness, hpl,
    hasQuadraticGrowthOn_of_isPolyakLojasiewicz_finiteDimensional (by norm_num) hsmooth hpl⟩

/-- Negative sharpness witness: `x ↦ x ^ 4 / 4` on `ℝ` fails `TauCeti.IsPolyakLojasiewicz` for
every `μ > 0` and every `fStar : ℝ`. -/
theorem not_isPolyakLojasiewicz_pow_four_div_four (μ fStar : ℝ) :
    ¬ TauCeti.IsPolyakLojasiewicz μ fStar (fun x : ℝ ↦ x ^ 4 / 4) (fun x : ℝ ↦ x ^ 3) := by
  intro hpl
  have hμ : 0 < μ := hpl.pos
  have hf_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 4 / 4) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have h1 : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
      have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        calc a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
            = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (x - y) ^ 2 := by ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x - y)]
    have h2 : (a * x ^ 2 + b * y ^ 2) ^ 2 ≤ a * x ^ 4 + b * y ^ 4 := by
      have hdiff : a * x ^ 4 + b * y ^ 4 - (a * x ^ 2 + b * y ^ 2) ^ 2 =
          a * b * (x ^ 2 - y ^ 2) ^ 2 := by
        calc a * x ^ 4 + b * y ^ 4 - (a * x ^ 2 + b * y ^ 2) ^ 2
            = (a + b) * (a * x ^ 4 + b * y ^ 4) - (a * x ^ 2 + b * y ^ 2) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b * (x ^ 2 - y ^ 2) ^ 2 := by ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x ^ 2 - y ^ 2)]
    have hsq_le : ((a * x + b * y) ^ 2) ^ 2 ≤ (a * x ^ 2 + b * y ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    linarith [show (a * x + b * y) ^ 4 = ((a * x + b * y) ^ 2) ^ 2 by ring]
  have hd : ∀ x : ℝ, HasFDerivAt (fun z : ℝ ↦ z ^ 4 / 4) (innerSL ℝ (x ^ 3)) x := fun x ↦ by
    have h4 : HasDerivAt (fun z : ℝ ↦ z ^ 4 / 4) ((4 * x ^ 3) / 4) x :=
      (hasDerivAt_pow 4 x).div_const 4
    rw [show (4 * x ^ 3) / 4 = x ^ 3 by ring] at h4
    convert h4.hasFDerivAt using 1
    ext; simp [innerSL_apply_apply, mul_comm]
  have h0_eq : (0 : ℝ) ^ 4 / 4 = fStar := hpl.apply_eq_of_eq_zero (x := 0) (by norm_num)
  have hfStar0 : fStar = 0 := by linarith
  subst hfStar0
  let x : ℝ := Real.sqrt (μ / 4)
  have hx_sq : x ^ 2 = μ / 4 := Real.sq_sqrt (by positivity)
  have h2 := hpl.two_mul_sub_le_norm_sq x
  rw [sub_zero, Real.norm_eq_abs, sq_abs] at h2
  have h2_eq : 2 * μ * (x ^ 4 / 4) = μ * (x ^ 2) ^ 2 / 2 := by ring
  have h3_eq : (x ^ 3) ^ 2 = (x ^ 2) ^ 3 := by ring
  rw [h2_eq, h3_eq, hx_sq] at h2
  have hlt : (μ / 4) ^ 3 < μ * (μ / 4) ^ 2 / 2 := by
    have hpos : 0 < μ ^ 3 := pow_pos hμ 3
    linarith
  linarith

end Witnesses

end Optimization
