/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.NeumannHelmholtz

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# One-Dimensional Elliptic and Parabolic Neumann Maximum, Barrier, and Comparison Principles

Classical maximum, minimum, constant-barrier, comparison, and uniqueness principles on compact
intervals `[a, b]` (`a < b`) with Neumann or oblique boundary conditions:

1. **1D elliptic Neumann maximum and strong positivity principles**
   (`PDE.interval_elliptic_neumann_nonpos_of_bdd`,
   `PDE.interval_elliptic_neumann_nonneg_of_bdd`,
   `PDE.interval_elliptic_neumann_pos_of_nonneg_of_exists_pos`,
   `PDE.interval_elliptic_neumann_eq_zero_or_pos_of_nonneg`,
   `PDE.interval_elliptic_neumann_le_const`,
   `PDE.interval_elliptic_neumann_lt_const_of_exists_lt`):
   active-locus coercive weak maximum/minimum principles via `z(x) - ε (x - (a + b) / 2)^2`,
   together with closed-interval strong positivity combining the interior strong maximum principle
   and both endpoint Hopf lemmas from `PaperLib.Analysis.EllipticPDE.NeumannHelmholtz`.
2. **1D parabolic Neumann weak maximum, minimum, barrier, comparison, and uniqueness principles**
   (`PDE.interval_parabolic_neumann_max_principle_nonpos`,
   `PDE.interval_parabolic_neumann_min_principle_nonneg`,
   `PDE.interval_parabolic_neumann_constant_upper_bound`,
   `PDE.interval_parabolic_neumann_constant_lower_bound`,
   `PDE.interval_parabolic_neumann_comparison_le`,
   `PDE.interval_parabolic_neumann_unique`):
   variable-diffusivity maximum/minimum principles on `[a, b] × [t₀, T]` via the barrier
   `exp (-λ (t - t₀)) w(x, t) - ε (M (t - t₀) + (x - (a + b) / 2)^2)`, constant invariant
   barriers, and one-sided Lipschitz parabolic reaction-diffusion comparison.
3. **Shared positivity-interval helper**
   (`PDE.exists_interval_positive_lower_bound`):
   extracts a compact interior subinterval `[x₀ - r₀, x₀ + r₀] ⊆ (a, b)` on which a continuous
   function taking a strictly positive value on `[a, b]` stays uniformly bounded away from zero.

## Main declarations

* `PDE.exists_interval_positive_lower_bound`
* `PDE.interval_elliptic_neumann_nonpos_of_bdd`
* `PDE.interval_elliptic_neumann_nonneg_of_bdd`
* `PDE.interval_elliptic_neumann_pos_of_nonneg_of_exists_pos`
* `PDE.interval_elliptic_neumann_eq_zero_or_pos_of_nonneg`
* `PDE.interval_elliptic_neumann_le_const`
* `PDE.interval_elliptic_neumann_lt_const_of_exists_lt`
* `PDE.interval_parabolic_neumann_max_principle_nonpos`
* `PDE.interval_parabolic_neumann_min_principle_nonneg`
* `PDE.interval_parabolic_neumann_constant_upper_bound`
* `PDE.interval_parabolic_neumann_constant_lower_bound`
* `PDE.interval_parabolic_neumann_comparison_le`
* `PDE.interval_parabolic_neumann_unique`

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter Metric Real Set Topology TauCeti.PDE

/-! ### Calculus and positivity-interval helpers -/

section Helpers

private lemma second_deriv_sub_quad_at {f : ℝ → ℝ} {x₀ c : ℝ}
    (hf_diff : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y)
    (hf_diff2 : DifferentiableAt ℝ (deriv f) x₀) (m : ℝ) :
    HasDerivAt (deriv (fun y ↦ f y - c * (y - m) ^ 2)) (deriv (deriv f) x₀ - 2 * c) x₀ := by
  have hquad_d : ∀ y : ℝ, HasDerivAt (fun t ↦ c * (t - m) ^ 2) (2 * c * (y - m)) y :=
    fun y ↦ by
      have hm : HasDerivAt (fun t : ℝ ↦ t - m) 1 y := (hasDerivAt_id y).sub_const m
      have h1 : HasDerivAt (fun t : ℝ ↦ (t - m) ^ 2) (2 * (y - m) ^ (2 - 1) * 1) y :=
        hm.fun_pow 2
      exact (h1.const_mul c).congr_deriv (by ring)
  have hlin_d : HasDerivAt (fun y : ℝ ↦ 2 * c * (y - m)) (2 * c) x₀ := by
    simpa using ((hasDerivAt_id x₀).sub_const m).const_mul (2 * c)
  refine (hf_diff2.hasDerivAt.sub hlin_d).congr_of_eventuallyEq ?_
  filter_upwards [hf_diff] with y hy
  exact (hy.hasDerivAt.fun_sub (hquad_d y)).deriv

private lemma deriv_sub_quad_left {f : ℝ → ℝ} {a b d c : ℝ}
    (hf : HasDerivWithinAt f d (Ici a) a) :
    HasDerivWithinAt (fun y ↦ f y - c * (y - (a + b) / 2) ^ 2)
      (d + c * (b - a)) (Ici a) a := by
  have hm : HasDerivAt (fun t : ℝ ↦ t - (a + b) / 2) 1 a :=
    (hasDerivAt_id a).sub_const ((a + b) / 2)
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - (a + b) / 2) ^ 2)
      (2 * (a - (a + b) / 2) ^ (2 - 1) * 1) a :=
    hm.fun_pow 2
  have h2 : HasDerivWithinAt (fun t ↦ c * (t - (a + b) / 2) ^ 2) (-(c * (b - a))) (Ici a) a :=
    ((h1.const_mul c).hasDerivWithinAt (s := Ici a)).congr_deriv (by ring)
  simpa only [sub_neg_eq_add] using hf.fun_sub h2

private lemma deriv_sub_quad_right {f : ℝ → ℝ} {a b d c : ℝ}
    (hf : HasDerivWithinAt f d (Iic b) b) :
    HasDerivWithinAt (fun y ↦ f y - c * (y - (a + b) / 2) ^ 2)
      (d - c * (b - a)) (Iic b) b := by
  have hm : HasDerivAt (fun t : ℝ ↦ t - (a + b) / 2) 1 b :=
    (hasDerivAt_id b).sub_const ((a + b) / 2)
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - (a + b) / 2) ^ 2)
      (2 * (b - (a + b) / 2) ^ (2 - 1) * 1) b :=
    hm.fun_pow 2
  have h2 : HasDerivWithinAt (fun t ↦ c * (t - (a + b) / 2) ^ 2) (c * (b - a)) (Iic b) b :=
    ((h1.const_mul c).hasDerivWithinAt (s := Iic b)).congr_deriv (by ring)
  exact hf.fun_sub h2

private lemma deriv_nonneg_of_left_max {g : ℝ → ℝ} {a t : ℝ} (hat : a < t)
    (hg : DifferentiableAt ℝ g t) (hmax : ∀ s ∈ Icc a t, g s ≤ g t) : 0 ≤ deriv g t := by
  have hloc : IsLocalMaxOn g (Iic t) t :=
    Filter.mem_of_superset (Icc_mem_nhdsLE hat) fun s hs ↦ hmax s hs
  exact hloc.hasDerivWithinAt_Iic_nonneg hg.hasDerivAt.hasDerivWithinAt

/-- If `w` is continuous on `[a, b]` (`a < b`) and strictly positive at some point `y₀ ∈ [a, b]`,
then there exist an interior center `x₀ ∈ (a, b)`, radius `r₀ > 0`, and lower bound `c₀ > 0` such
that `[x₀ - r₀, x₀ + r₀] ⊆ (a, b)` and `c₀ ≤ w x` for all `x ∈ [x₀ - r₀, x₀ + r₀]`. -/
theorem exists_interval_positive_lower_bound {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_cont : ContinuousOn w (Icc a b)) (hpos : ∃ y₀ ∈ Icc a b, 0 < w y₀) :
    ∃ x₀ ∈ Ioo a b, ∃ r₀ > 0, ∃ c₀ > 0,
      Icc (x₀ - r₀) (x₀ + r₀) ⊆ Ioo a b ∧ ∀ x ∈ Icc (x₀ - r₀) (x₀ + r₀), c₀ ≤ w x := by
  obtain ⟨y₀, hy₀, hwy₀⟩ := hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hw_cont y₀ hy₀) (w y₀ / 2)
    (half_pos hwy₀)
  let l : ℝ := max a (y₀ - δ / 2)
  let r : ℝ := min b (y₀ + δ / 2)
  have hlr : l < r := lt_min
    (max_lt hab (by linarith [hy₀.2, hδ]))
    (max_lt (by linarith [hy₀.1, hδ]) (by linarith [hδ]))
  have hla : a ≤ l := le_max_left _ _
  have hrb : r ≤ b := min_le_left _ _
  let x₀ : ℝ := (l + r) / 2
  let r₀ : ℝ := (r - l) / 4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hsub_lr : Icc (x₀ - r₀) (x₀ + r₀) ⊆ Ioo l r := fun x hx ↦ by
    dsimp [x₀, r₀] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub_ab : Icc (x₀ - r₀) (x₀ + r₀) ⊆ Ioo a b :=
    hsub_lr.trans (Ioo_subset_Ioo hla hrb)
  refine ⟨x₀, ⟨by dsimp [x₀]; linarith [hla, hlr], by dsimp [x₀]; linarith [hrb, hlr]⟩,
    r₀, hr₀, w y₀ / 2, half_pos hwy₀, hsub_ab, fun x hx ↦ ?_⟩
  have hx_ab : x ∈ Icc a b := Ioo_subset_Icc_self (hsub_ab hx)
  have hx_lr : x ∈ Ioo l r := hsub_lr hx
  have hdist : dist x y₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right a (y₀ - δ / 2), hx_lr.1],
      by linarith [min_le_right b (y₀ + δ / 2), hx_lr.2]⟩
  have hdist_w := hball hx_ab hdist
  rw [Real.dist_eq, abs_lt] at hdist_w
  linarith

end Helpers

/-! ### Section 1: 1D Elliptic Neumann Maximum, Minimum, Barrier, and Positivity Principles -/

section EllipticNeumann

/-- Active-locus 1D elliptic Neumann weak maximum principle on `[a, b]` (`a < b`):
if `z` is continuous on `[a, b]`, differentiable on `(a, b)`, satisfies `0 ≤ z'' - c z` with
`0 < c₀ ≤ c` on `{x ∈ (a, b) | 0 < z x}`, and has nonpositive outward derivatives whenever
`0 < z` at an endpoint, then `z ≤ 0` everywhere on `[a, b]`. -/
theorem interval_elliptic_neumann_nonpos_of_bdd {z c : ℝ → ℝ} {a b c₀ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, 0 < z x → DifferentiableAt ℝ (deriv z) x)
    (hc_ge : ∀ x ∈ Ioo a b, 0 < z x → c₀ ≤ c x)
    (hL : ∀ x ∈ Ioo a b, 0 < z x → 0 ≤ deriv (deriv z) x - c x * z x)
    (ha_bc : 0 < z a → ∃ d, HasDerivWithinAt z d (Ici a) a ∧ 0 ≤ d)
    (hb_bc : 0 < z b → ∃ d, HasDerivWithinAt z d (Iic b) b ∧ d ≤ 0) :
    ∀ x ∈ Icc a b, z x ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨y₀, hy₀, hzy₀⟩ := hnot
  obtain ⟨x_M, hx_M, hx_M_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hz_cont
  have hM_pos : 0 < z x_M := lt_of_lt_of_le hzy₀ (hx_M_max hy₀)
  set m : ℝ := (a + b) / 2
  set R : ℝ := (b - a) / 2
  have hR : 0 < R := by dsimp [R]; linarith
  let ε : ℝ := min (z x_M / (4 * R ^ 2)) (c₀ * z x_M / 5)
  have hε : 0 < ε :=
    lt_min (div_pos hM_pos (by positivity)) (div_pos (mul_pos hc₀ hM_pos) (by norm_num))
  let v : ℝ → ℝ := fun x ↦ z x - ε * (x - m) ^ 2
  have hv_cont : ContinuousOn v (Icc a b) :=
    hz_cont.sub (by fun_prop : Continuous fun x ↦ ε * (x - m) ^ 2).continuousOn
  obtain ⟨x₁, hx₁, hx₁_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hv_cont
  have hx₁_ge : z x_M / 2 < v x₁ := by
    have hxm_bd : (x_M - m) ^ 2 ≤ R ^ 2 := by
      dsimp [m, R]
      have habs : |x_M - (a + b) / 2| ≤ (b - a) / 2 :=
        abs_le.mpr ⟨by linarith [hx_M.1], by linarith [hx_M.2]⟩
      nlinarith [sq_abs (x_M - (a + b) / 2), abs_nonneg (x_M - (a + b) / 2)]
    have hεR : ε * R ^ 2 ≤ z x_M / 4 := by
      have hle : ε ≤ z x_M / (4 * R ^ 2) := min_le_left _ _
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg R)
      have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
      field_simp at this ⊢; linarith
    have hvxM_strict : z x_M / 2 < v x_M := by
      dsimp [v]
      have h1 : ε * (x_M - m) ^ 2 ≤ z x_M / 4 :=
        le_trans (mul_le_mul_of_nonneg_left hxm_bd hε.le) hεR
      linarith
    exact lt_of_lt_of_le hvxM_strict (hx₁_max hx_M)
  have hzx₁_ge : z x_M / 2 < z x₁ := by
    have : v x₁ ≤ z x₁ := by dsimp [v]; linarith [mul_nonneg hε.le (sq_nonneg (x₁ - m))]
    linarith
  have hzx₁_pos : 0 < z x₁ := lt_trans (half_pos hM_pos) hzx₁_ge
  by_cases hx₁a : x₁ = a
  · subst hx₁a
    obtain ⟨d, hd_deriv, hd_nn⟩ := ha_bc hzx₁_pos
    have hv_deriv := deriv_sub_quad_left (b := b) (c := ε) hd_deriv
    have hv_loc : IsLocalMaxOn v (Ici x₁) x₁ :=
      Filter.mem_of_superset (Icc_mem_nhdsGE hab) fun y hy ↦ hx₁_max hy
    have hv_deriv' : HasDerivWithinAt v (d + ε * (b - x₁)) (Ici x₁) x₁ := by
      simpa only [v, m] using hv_deriv
    have hv_np : d + ε * (b - x₁) ≤ 0 := hv_loc.hasDerivWithinAt_Ici_nonpos hv_deriv'
    nlinarith [sub_pos.mpr hab]
  · by_cases hx₁b : x₁ = b
    · subst hx₁b
      obtain ⟨d, hd_deriv, hd_np⟩ := hb_bc hzx₁_pos
      have hv_deriv := deriv_sub_quad_right (a := a) (c := ε) hd_deriv
      have hv_loc : IsLocalMaxOn v (Iic x₁) x₁ :=
        Filter.mem_of_superset (Icc_mem_nhdsLE hab) fun y hy ↦ hx₁_max hy
      have hv_deriv' : HasDerivWithinAt v (d - ε * (x₁ - a)) (Iic x₁) x₁ := by
        simpa only [v, m] using hv_deriv
      have hv_nn : 0 ≤ d - ε * (x₁ - a) := hv_loc.hasDerivWithinAt_Iic_nonneg hv_deriv'
      nlinarith [sub_pos.mpr hab]
    · have hx₁_Ioo : x₁ ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hx₁.1 (Ne.symm hx₁a), lt_of_le_of_ne hx₁.2 hx₁b⟩
      have hdv_has : HasDerivAt (deriv v) (deriv (deriv z) x₁ - 2 * ε) x₁ :=
        second_deriv_sub_quad_at (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx₁_Ioo) hz_diff)
          (hz_diff2 x₁ hx₁_Ioo hzx₁_pos) m
      have hv_loc : IsLocalMax v x₁ :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx₁_Ioo) fun y hy ↦
          hx₁_max (Ioo_subset_Icc_self hy)
      have hv_contAt : ContinuousAt v x₁ := by
        have hsub : DifferentiableAt ℝ (fun y : ℝ ↦ y - m) x₁ := differentiableAt_id.sub_const m
        exact ((hz_diff x₁ hx₁_Ioo).sub ((hsub.fun_pow 2).const_mul ε)).continuousAt
      have hv_dd_np : deriv (deriv z) x₁ - 2 * ε ≤ 0 := by
        rw [← hdv_has.deriv]
        exact TauCeti.deriv_deriv_nonpos_of_isLocalMax hv_contAt hv_loc
      have hε_ub : 2 * ε ≤ 2 * (c₀ * z x_M / 5) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have hc_bd : c₀ * (z x_M / 2) < c x₁ * z x₁ := by
        have h1 : c₀ * (z x_M / 2) ≤ c₀ * z x₁ :=
          mul_le_mul_of_nonneg_left hzx₁_ge.le hc₀.le
        have h2 : c₀ * z x₁ ≤ c x₁ * z x₁ :=
          mul_le_mul_of_nonneg_right (hc_ge x₁ hx₁_Ioo hzx₁_pos) hzx₁_pos.le
        nlinarith [hc₀, hzx₁_ge]
      nlinarith [hL x₁ hx₁_Ioo hzx₁_pos, mul_pos hc₀ hM_pos]

/-- Active-locus 1D elliptic Neumann weak minimum principle on `[a, b]` (`a < b`):
if `z` satisfies `z'' - c z ≤ 0` with `0 < c₀ ≤ c` and inward Neumann derivatives `z'(a) ≤ 0`,
`z'(b) ≥ 0` on `{z < 0}`, then `0 ≤ z` everywhere on `[a, b]`. -/
theorem interval_elliptic_neumann_nonneg_of_bdd {z c : ℝ → ℝ} {a b c₀ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, z x < 0 → DifferentiableAt ℝ (deriv z) x)
    (hc_ge : ∀ x ∈ Ioo a b, z x < 0 → c₀ ≤ c x)
    (hL : ∀ x ∈ Ioo a b, z x < 0 → deriv (deriv z) x - c x * z x ≤ 0)
    (ha_bc : z a < 0 → ∃ d, HasDerivWithinAt z d (Ici a) a ∧ d ≤ 0)
    (hb_bc : z b < 0 → ∃ d, HasDerivWithinAt z d (Iic b) b ∧ 0 ≤ d) :
    ∀ x ∈ Icc a b, 0 ≤ z x := by
  have hnp := interval_elliptic_neumann_nonpos_of_bdd (z := fun x ↦ -z x) (c := c) hab hc₀
    hz_cont.neg (fun x hx ↦ (hz_diff x hx).neg)
    (fun x hx hneg ↦ by
      have hdiff_neg : deriv (fun y ↦ -z y) = fun y ↦ -deriv z y := funext fun y ↦ deriv.neg
      rw [hdiff_neg]
      exact (hz_diff2 x hx (neg_pos.mp hneg)).neg)
    (fun x hx hneg ↦ hc_ge x hx (neg_pos.mp hneg))
    (fun x hx hneg ↦ by
      have hdiff_neg : deriv (fun y ↦ -z y) = fun y ↦ -deriv z y := funext fun y ↦ deriv.neg
      have hdd : deriv (fun y ↦ -deriv z y) x = -deriv (deriv z) x := deriv.neg
      rw [hdiff_neg, hdd]
      linarith [hL x hx (neg_pos.mp hneg)])
    (fun hneg ↦ by
      obtain ⟨d, hd, hle⟩ := ha_bc (neg_pos.mp hneg)
      exact ⟨-d, hd.neg, neg_nonneg.mpr hle⟩)
    (fun hneg ↦ by
      obtain ⟨d, hd, hge⟩ := hb_bc (neg_pos.mp hneg)
      exact ⟨-d, hd.neg, neg_nonpos.mpr hge⟩)
  intro x hx; exact neg_nonpos.mp (hnp x hx)

/-- Closed-interval 1D elliptic Neumann strong positivity principle: if `z ≥ 0` on `[a, b]`
(`a < b`), `z'' - c z ≤ 0` on `(a, b)` with `0 ≤ c ≤ M`, `z'(a) ≤ 0`, `z'(b) ≥ 0`, and
`z x₀ > 0` at some `x₀ ∈ [a, b]`, then `0 < z x` for all `x ∈ [a, b]`. -/
theorem interval_elliptic_neumann_pos_of_nonneg_of_exists_pos {z c : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv z) x)
    (hc_nonneg : ∀ x ∈ Ioo a b, 0 ≤ c x) (hc_le : ∀ x ∈ Ioo a b, c x ≤ M)
    (hL : ∀ x ∈ Ioo a b, deriv (deriv z) x - c x * z x ≤ 0)
    (hz_nonneg : ∀ x ∈ Icc a b, 0 ≤ z x)
    {d_a d_b : ℝ} (ha_deriv : HasDerivWithinAt z d_a (Ici a) a) (ha_np : d_a ≤ 0)
    (hb_deriv : HasDerivWithinAt z d_b (Iic b) b) (hb_nn : 0 ≤ d_b)
    (hpos : ∃ x₀ ∈ Icc a b, 0 < z x₀) :
    ∀ x ∈ Icc a b, 0 < z x := by
  intro x hx
  by_contra hle
  push Not at hle
  have hzx : z x = 0 := le_antisymm hle (hz_nonneg x hx)
  by_cases hxa : x = a
  · rw [hxa] at hzx
    linarith [pos_of_hasDerivWithinAt_Ici_of_deriv_deriv_sub_mul_nonpos hz_cont hz_diff hz_diff2
      hc_nonneg hc_le hL hzx hpos ha_deriv]
  · by_cases hxb : x = b
    · rw [hxb] at hzx
      linarith [neg_of_hasDerivWithinAt_Iic_of_deriv_deriv_sub_mul_nonpos hz_cont hz_diff hz_diff2
        hc_nonneg hc_le hL hzx hpos hb_deriv]
    · have hx_Ioo : x ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa), lt_of_le_of_ne hx.2 hxb⟩
      obtain ⟨x₀, hx₀, hzx₀⟩ := hpos
      have hall := eq_zero_on_Icc_of_deriv_deriv_sub_mul_nonpos_of_exists_Ioo_eq_zero hab
        hz_cont hz_diff hz_diff2 hc_nonneg hc_le hL (hz_nonneg a (left_mem_Icc.mpr hab.le))
        (hz_nonneg b (right_mem_Icc.mpr hab.le)) ⟨x, hx_Ioo, hzx⟩
      linarith [hall x₀ hx₀]

/-- Closed-interval 1D elliptic Neumann dichotomy for nonnegative supersolutions: under the
hypotheses of `interval_elliptic_neumann_pos_of_nonneg_of_exists_pos`, either `z = 0` identically
on `[a, b]` or `0 < z x` everywhere on `[a, b]`. -/
theorem interval_elliptic_neumann_eq_zero_or_pos_of_nonneg {z c : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv z) x)
    (hc_nonneg : ∀ x ∈ Ioo a b, 0 ≤ c x) (hc_le : ∀ x ∈ Ioo a b, c x ≤ M)
    (hL : ∀ x ∈ Ioo a b, deriv (deriv z) x - c x * z x ≤ 0)
    (hz_nonneg : ∀ x ∈ Icc a b, 0 ≤ z x)
    {d_a d_b : ℝ} (ha_deriv : HasDerivWithinAt z d_a (Ici a) a) (ha_np : d_a ≤ 0)
    (hb_deriv : HasDerivWithinAt z d_b (Iic b) b) (hb_nn : 0 ≤ d_b) :
    (∀ x ∈ Icc a b, z x = 0) ∨ (∀ x ∈ Icc a b, 0 < z x) := by
  by_cases hpos : ∃ x₀ ∈ Icc a b, 0 < z x₀
  · exact Or.inr (interval_elliptic_neumann_pos_of_nonneg_of_exists_pos hab hz_cont hz_diff
      hz_diff2 hc_nonneg hc_le hL hz_nonneg ha_deriv ha_np hb_deriv hb_nn hpos)
  · push Not at hpos
    exact Or.inl fun x hx ↦ le_antisymm (hpos x hx) (hz_nonneg x hx)

/-- Constant upper barrier for 1D elliptic Neumann equations: if `0 < c₀ ≤ c`,
`-(c x * M) ≤ z'' - c z` on `(a, b) ∩ {z > M}`, and `z'(a) ≥ 0`, `z'(b) ≤ 0` when `z > M`, then
`z ≤ M` on `[a, b]`. -/
theorem interval_elliptic_neumann_le_const {z c : ℝ → ℝ} {a b c₀ M : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, M < z x → DifferentiableAt ℝ (deriv z) x)
    (hc_ge : ∀ x ∈ Ioo a b, M < z x → c₀ ≤ c x)
    (hL : ∀ x ∈ Ioo a b, M < z x → 0 ≤ deriv (deriv z) x - c x * (z x - M))
    (ha_bc : M < z a → ∃ d, HasDerivWithinAt z d (Ici a) a ∧ 0 ≤ d)
    (hb_bc : M < z b → ∃ d, HasDerivWithinAt z d (Iic b) b ∧ d ≤ 0) :
    ∀ x ∈ Icc a b, z x ≤ M := by
  have hnp := interval_elliptic_neumann_nonpos_of_bdd (z := fun x ↦ z x - M) (c := c) hab hc₀
    (hz_cont.sub continuousOn_const) (fun x hx ↦ (hz_diff x hx).sub_const M)
    (fun x hx hpos ↦ by
      have hsub : deriv (fun y ↦ z y - M) = deriv z := funext fun y ↦ deriv_sub_const M
      rw [hsub]
      exact hz_diff2 x hx (sub_pos.mp hpos))
    (fun x hx hpos ↦ hc_ge x hx (sub_pos.mp hpos))
    (fun x hx hpos ↦ by
      have hsub : deriv (fun y ↦ z y - M) = deriv z := funext fun y ↦ deriv_sub_const M
      rw [hsub]
      exact hL x hx (sub_pos.mp hpos))
    (fun hpos ↦ by
      obtain ⟨d, hd, hd_nn⟩ := ha_bc (sub_pos.mp hpos)
      exact ⟨d, hd.sub_const M, hd_nn⟩)
    (fun hpos ↦ by
      obtain ⟨d, hd, hd_np⟩ := hb_bc (sub_pos.mp hpos)
      exact ⟨d, hd.sub_const M, hd_np⟩)
  intro x hx
  linarith [hnp x hx]

/-- Strict constant upper bound via closed-interval elliptic strong positivity: if `z ≤ M` on
`[a, b]`, `(M - z)'' - c (M - z) ≤ 0` with `0 ≤ c ≤ B` on `(a, b)`, `z'(a) ≥ 0`, `z'(b) ≤ 0`,
and `z x₀ < M` at some `x₀ ∈ [a, b]`, then `z x < M` everywhere on `[a, b]`. -/
theorem interval_elliptic_neumann_lt_const_of_exists_lt {z c : ℝ → ℝ} {a b B M : ℝ}
    (hab : a < b) (hz_cont : ContinuousOn z (Icc a b))
    (hz_diff : ∀ x ∈ Ioo a b, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo a b, DifferentiableAt ℝ (deriv z) x)
    (hc_nonneg : ∀ x ∈ Ioo a b, 0 ≤ c x) (hc_le : ∀ x ∈ Ioo a b, c x ≤ B)
    (hL : ∀ x ∈ Ioo a b, 0 ≤ deriv (deriv z) x + c x * (M - z x))
    (hz_le : ∀ x ∈ Icc a b, z x ≤ M)
    {d_a d_b : ℝ} (ha_deriv : HasDerivWithinAt z d_a (Ici a) a) (ha_nn : 0 ≤ d_a)
    (hb_deriv : HasDerivWithinAt z d_b (Iic b) b) (hb_np : d_b ≤ 0)
    (hlt : ∃ x₀ ∈ Icc a b, z x₀ < M) :
    ∀ x ∈ Icc a b, z x < M := by
  have hpos := interval_elliptic_neumann_pos_of_nonneg_of_exists_pos (z := fun x ↦ M - z x)
    (c := c) (M := B) hab (continuousOn_const.sub hz_cont)
    (fun x hx ↦ (hz_diff x hx).const_sub M)
    (fun x hx ↦ by
      have hderiv_sub : deriv (fun y ↦ M - z y) = fun y ↦ -deriv z y := funext fun y ↦ by
        rw [deriv_const_sub]
      rw [hderiv_sub]
      exact (hz_diff2 x hx).neg)
    hc_nonneg hc_le
    (fun x hx ↦ by
      have hderiv_sub : deriv (fun y ↦ M - z y) = fun y ↦ -deriv z y := funext fun y ↦ by
        rw [deriv_const_sub]
      have hdd : deriv (fun y ↦ -deriv z y) x = -deriv (deriv z) x := deriv.neg
      rw [hderiv_sub, hdd]
      linarith [hL x hx])
    (fun x hx ↦ sub_nonneg.mpr (hz_le x hx))
    (ha_deriv.const_sub M) (neg_nonpos.mpr ha_nn)
    (hb_deriv.const_sub M) (neg_nonneg.mpr hb_np)
    (by obtain ⟨x₀, hx₀, hx₀_lt⟩ := hlt; exact ⟨x₀, hx₀, sub_pos.mpr hx₀_lt⟩)
  intro x hx
  linarith [hpos x hx]

end EllipticNeumann

/-! ### Section 2: 1D Parabolic Neumann Weak Maximum, Barrier, and Comparison Principles -/

section ParabolicNeumannWeak

private lemma parabolic_interior_false {a b t₀ T D₀ L M m ε : ℝ} {w α : ℝ → ℝ → ℝ}
    {x₁ t₁ : ℝ} (hε : 0 < ε) (hα_nn : 0 ≤ α x₁ t₁) (hα_le : α x₁ t₁ ≤ D₀)
    (hM_def : M = 2 * D₀ + 1) (hx₁ : x₁ ∈ Ioo a b) (ht₀t₁ : t₀ < t₁) (ht₁ : t₁ ∈ Icc t₀ T)
    (hw_pos : 0 < w x₁ t₁) (hw_diff_x : ∀ y ∈ Ioo a b, DifferentiableAt ℝ (fun z ↦ w z t₁) y)
    (hw_diff_t : DifferentiableAt ℝ (w x₁) t₁)
    (hw_diff2 : DifferentiableAt ℝ (deriv (fun y ↦ w y t₁)) x₁)
    (hw_pde : deriv (w x₁) t₁ - α x₁ t₁ * deriv (deriv (fun y ↦ w y t₁)) x₁ ≤ L * w x₁ t₁)
    (hmax : IsMaxOn (fun p : ℝ × ℝ ↦
      exp (-(L + 1) * (p.2 - t₀)) * w p.1 p.2 - ε * (M * (p.2 - t₀) + (p.1 - m) ^ 2))
      (Icc a b ×ˢ Icc t₀ T) (x₁, t₁)) : False := by
  set lam : ℝ := L + 1
  set E : ℝ := exp (-lam * (t₁ - t₀))
  have hE_pos : 0 < E := exp_pos _
  let φ : ℝ → ℝ := fun s ↦
    exp (-lam * (s - t₀)) * w x₁ s - ε * (M * (s - t₀) + (x₁ - m) ^ 2)
  have hφ_deriv : HasDerivAt φ (E * (deriv (w x₁) t₁ - lam * w x₁ t₁) - ε * M) t₁ := by
    have he : HasDerivAt (fun s : ℝ ↦ exp (-lam * (s - t₀))) (E * (-lam)) t₁ := by
      simpa [E] using (((hasDerivAt_id t₁).sub_const t₀).const_mul (-lam)).exp
    have hp : HasDerivAt (fun s : ℝ ↦ ε * (M * (s - t₀) + (x₁ - m) ^ 2)) (ε * M) t₁ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ M * (s - t₀)) M t₁ := by
        simpa using ((hasDerivAt_id t₁).sub_const t₀).const_mul M
      simpa using (h1.add_const ((x₁ - m) ^ 2)).const_mul ε
    exact ((he.mul hw_diff_t.hasDerivAt).sub hp).congr_deriv (by ring)
  have hdt_nn : 0 ≤ E * (deriv (w x₁) t₁ - lam * w x₁ t₁) - ε * M := by
    rw [← hφ_deriv.deriv]
    exact deriv_nonneg_of_left_max ht₀t₁ hφ_deriv.differentiableAt fun s hs ↦
      hmax (a := (x₁, s)) ⟨Ioo_subset_Icc_self hx₁, hs.1, hs.2.trans ht₁.2⟩
  let g : ℝ → ℝ := fun y ↦ E * w y t₁ - ε * (M * (t₁ - t₀) + (y - m) ^ 2)
  let f₁ : ℝ → ℝ := fun y ↦ E * w y t₁
  have hf₁_diff : ∀ᶠ y in 𝓝 x₁, DifferentiableAt ℝ f₁ y :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx₁) fun y hy ↦ (hw_diff_x y hy).const_mul E
  have hderiv_ev : deriv f₁ =ᶠ[𝓝 x₁] fun y ↦ E * deriv (fun z ↦ w z t₁) y :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx₁) fun y hy ↦
      ((hw_diff_x y hy).hasDerivAt.const_mul E).deriv
  have hf₁_d2 : HasDerivAt (deriv f₁) (E * deriv (deriv (fun y ↦ w y t₁)) x₁) x₁ :=
    (hw_diff2.hasDerivAt.const_mul E).congr_of_eventuallyEq hderiv_ev
  have hg_eq : g = fun y ↦ (f₁ y - ε * (y - m) ^ 2) - ε * (M * (t₁ - t₀)) := by
    funext y; dsimp [g, f₁]; ring
  have hg_d2 : HasDerivAt (deriv g) (E * deriv (deriv (fun y ↦ w y t₁)) x₁ - 2 * ε) x₁ := by
    have hq := second_deriv_sub_quad_at (f := f₁) (c := ε) hf₁_diff hf₁_d2.differentiableAt m
    rw [hf₁_d2.deriv] at hq
    have hsub : deriv g = fun y ↦ deriv (fun z ↦ f₁ z - ε * (z - m) ^ 2) y := by
      funext y; rw [hg_eq, deriv_sub_const]
    rwa [hsub]
  have hg_loc : IsLocalMax g x₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₁] with y hy
    exact hmax (a := (y, t₁)) ⟨Ioo_subset_Icc_self hy, ht₁⟩
  have hg_contAt : ContinuousAt g x₁ := by
    rw [hg_eq]
    have hsub : DifferentiableAt ℝ (fun y : ℝ ↦ y - m) x₁ := differentiableAt_id.sub_const m
    exact ((hf₁_diff.self_of_nhds.sub ((hsub.fun_pow 2).const_mul ε)).sub_const _).continuousAt
  have hdx_np : E * deriv (deriv (fun y ↦ w y t₁)) x₁ - 2 * ε ≤ 0 := by
    rw [← hg_d2.deriv]
    exact TauCeti.deriv_deriv_nonpos_of_isLocalMax hg_contAt hg_loc
  have hneg : E * (deriv (w x₁) t₁ - α x₁ t₁ * deriv (deriv (fun y ↦ w y t₁)) x₁ -
      lam * w x₁ t₁) < 0 := by
    refine mul_neg_of_pos_of_neg hE_pos ?_
    dsimp [lam]
    linarith
  nlinarith

/-- Active-locus 1D parabolic Neumann weak maximum principle on `[a, b] × [t₀, T]`:
if `w` is continuous on `[a, b] × [t₀, T]`, nonpositive at `t₀`, spatially differentiable on
`(a, b) × (t₀, T]`, and on `{w > 0}` satisfies `t`-differentiability, second `x`-differentiability,
`w_t - α w_{xx} ≤ L w` with `0 ≤ α ≤ D₀`, and nonpositive outward Neumann derivatives at `a, b`,
then `w ≤ 0` everywhere on `[a, b] × [t₀, T]`. -/
theorem interval_parabolic_neumann_max_principle_nonpos {a b t₀ T D₀ L : ℝ} (hab : a < b)
    (ht₀T : t₀ ≤ T) (hD₀ : 0 ≤ D₀) {w α : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (hw_init : ∀ x ∈ Icc a b, w x t₀ ≤ 0)
    (hw_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, 0 < w x t → DifferentiableAt ℝ (w x) t)
    (hw_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, 0 < w x t →
      DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x)
    (hα_nonneg : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, 0 < w x t → 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, 0 < w x t → α x t ≤ D₀)
    (hw_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, 0 < w x t →
      deriv (w x) t - α x t * deriv (deriv (fun y ↦ w y t)) x ≤ L * w x t)
    (ha_bc : ∀ t ∈ Ioc t₀ T, 0 < w a t →
      ∃ d, HasDerivWithinAt (fun y ↦ w y t) d (Ici a) a ∧ 0 ≤ d)
    (hb_bc : ∀ t ∈ Ioc t₀ T, 0 < w b t →
      ∃ d, HasDerivWithinAt (fun y ↦ w y t) d (Iic b) b ∧ d ≤ 0) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, w x t ≤ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, t₀', ht₀', hwx₀⟩ := hnot
  set lam : ℝ := L + 1
  set M : ℝ := 2 * D₀ + 1
  set m : ℝ := (a + b) / 2
  set R : ℝ := (b - a) / 2
  have hM_pos : 0 < M := by dsimp [M]; linarith
  set H : ℝ := M * (T - t₀) + R ^ 2 + 1
  have hH_pos : 0 < H := by
    have : 0 ≤ M * (T - t₀) := mul_nonneg hM_pos.le (sub_nonneg.mpr ht₀T)
    positivity
  set ε : ℝ := exp (-lam * (t₀' - t₀)) * w x₀ t₀' / (2 * H)
  have hε_pos : 0 < ε := div_pos (mul_pos (exp_pos _) hwx₀) (by positivity)
  let v : ℝ × ℝ → ℝ := fun p ↦
    exp (-lam * (p.2 - t₀)) * w p.1 p.2 - ε * (M * (p.2 - t₀) + (p.1 - m) ^ 2)
  have hv_cont : ContinuousOn v (Icc a b ×ˢ Icc t₀ T) := by
    have he : Continuous fun p : ℝ × ℝ ↦ exp (-lam * (p.2 - t₀)) := by fun_prop
    have hp : Continuous fun p : ℝ × ℝ ↦ ε * (M * (p.2 - t₀) + (p.1 - m) ^ 2) := by fun_prop
    exact (he.continuousOn.mul hw_cont).sub hp.continuousOn
  obtain ⟨⟨x₁, t₁⟩, hmem₁, hmax₁⟩ := isCompact_Icc.prod isCompact_Icc |>.exists_isMaxOn
    ((nonempty_Icc.mpr hab.le).prod (nonempty_Icc.mpr ht₀T)) hv_cont
  have hx₁ : x₁ ∈ Icc a b := hmem₁.1
  have ht₁ : t₁ ∈ Icc t₀ T := hmem₁.2
  have hxm_bd : (x₀ - m) ^ 2 ≤ R ^ 2 := by
    dsimp [m, R]
    have habs : |x₀ - (a + b) / 2| ≤ (b - a) / 2 :=
      abs_le.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩
    nlinarith [sq_abs (x₀ - (a + b) / 2), abs_nonneg (x₀ - (a + b) / 2)]
  have hv₀_pos : 0 < v (x₀, t₀') := by
    have hbd : M * (t₀' - t₀) + (x₀ - m) ^ 2 ≤ H := by
      dsimp [H]; nlinarith [ht₀'.2]
    have hεH : ε * H = exp (-lam * (t₀' - t₀)) * w x₀ t₀' / 2 := by
      dsimp [ε]; field_simp [hH_pos.ne']
    have hle : ε * (M * (t₀' - t₀) + (x₀ - m) ^ 2) ≤ ε * H :=
      mul_le_mul_of_nonneg_left hbd hε_pos.le
    change 0 < exp (-lam * (t₀' - t₀)) * w x₀ t₀' - ε * (M * (t₀' - t₀) + (x₀ - m) ^ 2)
    linarith [mul_pos (exp_pos (-lam * (t₀' - t₀))) hwx₀]
  have hv₁_pos : 0 < v (x₁, t₁) := lt_of_lt_of_le hv₀_pos (hmax₁ ⟨hx₀, ht₀'⟩)
  have hquad_nn : 0 ≤ M * (t₁ - t₀) + (x₁ - m) ^ 2 :=
    add_nonneg (mul_nonneg hM_pos.le (sub_nonneg.mpr ht₁.1)) (sq_nonneg _)
  have hw₁_pos : 0 < w x₁ t₁ := by
    have h1 : 0 < exp (-lam * (t₁ - t₀)) * w x₁ t₁ := by
      change 0 < exp (-lam * (t₁ - t₀)) * w x₁ t₁ - ε * (M * (t₁ - t₀) + (x₁ - m) ^ 2)
        at hv₁_pos
      linarith [mul_nonneg hε_pos.le hquad_nn]
    exact (mul_pos_iff_of_pos_left (exp_pos _)).mp h1
  have ht₁_ne : t₁ ≠ t₀ := fun h ↦ by
    rw [h] at hw₁_pos
    linarith [hw_init x₁ hx₁]
  have ht₁_Ioc : t₁ ∈ Ioc t₀ T := ⟨lt_of_le_of_ne ht₁.1 ht₁_ne.symm, ht₁.2⟩
  by_cases hx₁a : x₁ = a
  · subst hx₁a
    obtain ⟨d, hd_deriv, hd_nn⟩ := ha_bc t₁ ht₁_Ioc hw₁_pos
    have hconst_d := hd_deriv.const_mul (exp (-lam * (t₁ - t₀)))
    have hq := deriv_sub_quad_left (b := b) (c := ε) hconst_d
    have hsub_eq : (fun y : ℝ ↦
        exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (M * (t₁ - t₀) + (y - m) ^ 2)) =
        fun y : ℝ ↦ (exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (y - m) ^ 2) -
          ε * (M * (t₁ - t₀)) := by
      funext y; ring
    have hv_slice : HasDerivWithinAt (fun y : ℝ ↦ v (y, t₁))
        (exp (-lam * (t₁ - t₀)) * d + ε * (b - x₁)) (Ici x₁) x₁ := by
      change HasDerivWithinAt (fun y : ℝ ↦
        exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (M * (t₁ - t₀) + (y - m) ^ 2)) _ (Ici x₁) x₁
      rw [hsub_eq]
      have hq' : HasDerivWithinAt
          (fun y ↦ exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (y - m) ^ 2)
          (exp (-lam * (t₁ - t₀)) * d + ε * (b - x₁)) (Ici x₁) x₁ := by
        simpa only [m] using hq
      exact hq'.sub_const (ε * (M * (t₁ - t₀)))
    have hloc : IsLocalMaxOn (fun y : ℝ ↦ v (y, t₁)) (Ici x₁) x₁ :=
      Filter.mem_of_superset (Icc_mem_nhdsGE hab) fun y hy ↦ hmax₁ (a := (y, t₁)) ⟨hy, ht₁⟩
    have hnp := hloc.hasDerivWithinAt_Ici_nonpos hv_slice
    have hexp_nn : 0 ≤ exp (-lam * (t₁ - t₀)) * d := mul_nonneg (exp_pos _).le hd_nn
    nlinarith [sub_pos.mpr hab]
  · by_cases hx₁b : x₁ = b
    · subst hx₁b
      obtain ⟨d, hd_deriv, hd_np⟩ := hb_bc t₁ ht₁_Ioc hw₁_pos
      have hconst_d := hd_deriv.const_mul (exp (-lam * (t₁ - t₀)))
      have hq := deriv_sub_quad_right (a := a) (c := ε) hconst_d
      have hsub_eq : (fun y : ℝ ↦
          exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (M * (t₁ - t₀) + (y - m) ^ 2)) =
          fun y : ℝ ↦ (exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (y - m) ^ 2) -
            ε * (M * (t₁ - t₀)) := by
        funext y; ring
      have hv_slice : HasDerivWithinAt (fun y : ℝ ↦ v (y, t₁))
          (exp (-lam * (t₁ - t₀)) * d - ε * (x₁ - a)) (Iic x₁) x₁ := by
        change HasDerivWithinAt (fun y : ℝ ↦
          exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (M * (t₁ - t₀) + (y - m) ^ 2)) _ (Iic x₁) x₁
        rw [hsub_eq]
        have hq' : HasDerivWithinAt
            (fun y ↦ exp (-lam * (t₁ - t₀)) * w y t₁ - ε * (y - m) ^ 2)
            (exp (-lam * (t₁ - t₀)) * d - ε * (x₁ - a)) (Iic x₁) x₁ := by
          simpa only [m] using hq
        exact hq'.sub_const (ε * (M * (t₁ - t₀)))
      have hloc : IsLocalMaxOn (fun y : ℝ ↦ v (y, t₁)) (Iic x₁) x₁ :=
        Filter.mem_of_superset (Icc_mem_nhdsLE hab) fun y hy ↦ hmax₁ (a := (y, t₁)) ⟨hy, ht₁⟩
      have hnn := hloc.hasDerivWithinAt_Iic_nonneg hv_slice
      have hexp_np : exp (-lam * (t₁ - t₀)) * d ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hd_np
      nlinarith [sub_pos.mpr hab]
    · have hx₁_Ioo : x₁ ∈ Ioo a b :=
        ⟨lt_of_le_of_ne hx₁.1 (Ne.symm hx₁a), lt_of_le_of_ne hx₁.2 hx₁b⟩
      exact parabolic_interior_false hε_pos (hα_nonneg x₁ hx₁_Ioo t₁ ht₁_Ioc hw₁_pos)
        (hα_le x₁ hx₁_Ioo t₁ ht₁_Ioc hw₁_pos) rfl hx₁_Ioo ht₁_Ioc.1 ht₁ hw₁_pos
        (hw_diff_x t₁ ht₁_Ioc) (hw_diff_t x₁ hx₁_Ioo t₁ ht₁_Ioc hw₁_pos)
        (hw_diff2_x x₁ hx₁_Ioo t₁ ht₁_Ioc hw₁_pos) (hw_pde x₁ hx₁_Ioo t₁ ht₁_Ioc hw₁_pos) hmax₁

/-- Dual active-locus 1D parabolic Neumann weak minimum principle on `[a, b] × [t₀, T]`:
if `v` is continuous on `[a, b] × [t₀, T]`, nonnegative at `t₀`, spatially differentiable on
`(a, b) × (t₀, T]`, and on `{v < 0}` satisfies `L v ≤ v_t - α v_{xx}` (`0 ≤ α ≤ D₀`) with
inward boundary signs `v_x(a, t) ≤ 0`, `v_x(b, t) ≥ 0`, then `0 ≤ v` everywhere on
`[a, b] × [t₀, T]`. -/
theorem interval_parabolic_neumann_min_principle_nonneg {a b t₀ T D₀ L : ℝ} (hab : a < b)
    (ht₀T : t₀ ≤ T) (hD₀ : 0 ≤ D₀) {v α : ℝ → ℝ → ℝ}
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (hv_init : ∀ x ∈ Icc a b, 0 ≤ v x t₀)
    (hv_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hv_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < 0 → DifferentiableAt ℝ (v x) t)
    (hv_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < 0 →
      DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x)
    (hα_nonneg : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < 0 → 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < 0 → α x t ≤ D₀)
    (hv_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < 0 →
      L * v x t ≤ deriv (v x) t - α x t * deriv (deriv (fun y ↦ v y t)) x)
    (ha_bc : ∀ t ∈ Ioc t₀ T, v a t < 0 →
      ∃ d, HasDerivWithinAt (fun y ↦ v y t) d (Ici a) a ∧ d ≤ 0)
    (hb_bc : ∀ t ∈ Ioc t₀ T, v b t < 0 →
      ∃ d, HasDerivWithinAt (fun y ↦ v y t) d (Iic b) b ∧ 0 ≤ d) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, 0 ≤ v x t := by
  have hnp := interval_parabolic_neumann_max_principle_nonpos (w := fun x t ↦ -v x t) (α := α)
    (L := L) hab ht₀T hD₀ hv_cont.neg (fun x hx ↦ neg_nonpos.mpr (hv_init x hx))
    (fun t ht x hx ↦ (hv_diff_x t ht x hx).neg)
    (fun x hx t ht hpos ↦ (hv_diff_t x hx t ht (neg_pos.mp hpos)).neg)
    (fun x hx t ht hpos ↦ by
      have hneg_d : deriv (fun y ↦ -v y t) = fun y ↦ -deriv (fun z ↦ v z t) y :=
        funext fun y ↦ deriv.neg
      rw [hneg_d]
      exact (hv_diff2_x x hx t ht (neg_pos.mp hpos)).neg)
    (fun x hx t ht hpos ↦ hα_nonneg x hx t ht (neg_pos.mp hpos))
    (fun x hx t ht hpos ↦ hα_le x hx t ht (neg_pos.mp hpos))
    (fun x hx t ht hpos ↦ by
      have hneg_t : deriv (fun s ↦ -v x s) t = -deriv (v x) t := deriv.neg
      have hneg_d : deriv (fun y ↦ -v y t) = fun y ↦ -deriv (fun z ↦ v z t) y :=
        funext fun y ↦ deriv.neg
      have hdd : deriv (fun y ↦ -deriv (fun z ↦ v z t) y) x =
          -deriv (deriv (fun z ↦ v z t)) x := deriv.neg
      rw [hneg_t, hneg_d, hdd]
      linarith [hv_pde x hx t ht (neg_pos.mp hpos)])
    (fun t ht hpos ↦ by
      obtain ⟨d, hd, hle⟩ := ha_bc t ht (neg_pos.mp hpos)
      exact ⟨-d, hd.neg, neg_nonneg.mpr hle⟩)
    (fun t ht hpos ↦ by
      obtain ⟨d, hd, hge⟩ := hb_bc t ht (neg_pos.mp hpos)
      exact ⟨-d, hd.neg, neg_nonpos.mpr hge⟩)
  intro x hx t ht; exact neg_nonpos.mp (hnp x hx t ht)

/-- Constant upper barrier for 1D parabolic Neumann reaction-diffusion subsolutions on
`[a, b] × [t₀, T]`: if `u ≤ M` at `t₀`, `u_t - α u_{xx} ≤ g x t (u x t)` with
`g x t y ≤ L * (y - M)` for `M < y`, and `u_x(a, t) ≥ 0`, `u_x(b, t) ≤ 0` on `{u > M}`,
then `u ≤ M` everywhere on `[a, b] × [t₀, T]`. -/
theorem interval_parabolic_neumann_constant_upper_bound {a b t₀ T D₀ L M : ℝ} (hab : a < b)
    (ht₀T : t₀ ≤ T) (hD₀ : 0 ≤ D₀) {u α : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (hu_init : ∀ x ∈ Icc a b, u x t₀ ≤ M)
    (hu_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, M < u x t → DifferentiableAt ℝ (u x) t)
    (hu_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, M < u x t →
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hα_nonneg : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, M < u x t → 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, M < u x t → α x t ≤ D₀)
    (hu_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, M < u x t →
      deriv (u x) t - α x t * deriv (deriv (fun y ↦ u y t)) x ≤ g x t (u x t))
    (hg_lip : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, ∀ y, M < y → g x t y ≤ L * (y - M))
    (ha_bc : ∀ t ∈ Ioc t₀ T, M < u a t →
      ∃ d, HasDerivWithinAt (fun y ↦ u y t) d (Ici a) a ∧ 0 ≤ d)
    (hb_bc : ∀ t ∈ Ioc t₀ T, M < u b t →
      ∃ d, HasDerivWithinAt (fun y ↦ u y t) d (Iic b) b ∧ d ≤ 0) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, u x t ≤ M := by
  have hnp := interval_parabolic_neumann_max_principle_nonpos (w := fun x t ↦ u x t - M)
    (α := α) hab ht₀T hD₀ (hu_cont.sub continuousOn_const)
    (fun x hx ↦ sub_nonpos.mpr (hu_init x hx))
    (fun t ht x hx ↦ (hu_diff_x t ht x hx).sub_const M)
    (fun x hx t ht hpos ↦ (hu_diff_t x hx t ht (sub_pos.mp hpos)).sub_const M)
    (fun x hx t ht hpos ↦ by
      have hsub : deriv (fun y ↦ u y t - M) = deriv (fun y ↦ u y t) :=
        funext fun y ↦ deriv_sub_const M
      rw [hsub]
      exact hu_diff2_x x hx t ht (sub_pos.mp hpos))
    (fun x hx t ht hpos ↦ hα_nonneg x hx t ht (sub_pos.mp hpos))
    (fun x hx t ht hpos ↦ hα_le x hx t ht (sub_pos.mp hpos))
    (fun x hx t ht hpos ↦ by
      have hsub : deriv (fun y ↦ u y t - M) = deriv (fun y ↦ u y t) :=
        funext fun y ↦ deriv_sub_const M
      rw [deriv_sub_const M, hsub]
      exact (hu_pde x hx t ht (sub_pos.mp hpos)).trans
        (hg_lip x hx t ht (u x t) (sub_pos.mp hpos)))
    (fun t ht hpos ↦ by
      obtain ⟨d, hd, hd_nn⟩ := ha_bc t ht (sub_pos.mp hpos)
      exact ⟨d, hd.sub_const M, hd_nn⟩)
    (fun t ht hpos ↦ by
      obtain ⟨d, hd, hd_np⟩ := hb_bc t ht (sub_pos.mp hpos)
      exact ⟨d, hd.sub_const M, hd_np⟩)
  intro x hx t ht
  linarith [hnp x hx t ht]

/-- Constant lower barrier for 1D parabolic Neumann reaction-diffusion supersolutions on
`[a, b] × [t₀, T]`: if `m ≤ u` at `t₀`, `g x t (u x t) ≤ u_t - α u_{xx}` with
`-L * (m - y) ≤ g x t y` for `y < m`, and `u_x(a, t) ≤ 0`, `u_x(b, t) ≥ 0` on `{u < m}`,
then `m ≤ u` everywhere on `[a, b] × [t₀, T]`. -/
theorem interval_parabolic_neumann_constant_lower_bound {a b t₀ T D₀ L m : ℝ} (hab : a < b)
    (ht₀T : t₀ ≤ T) (hD₀ : 0 ≤ D₀) {u α : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (hu_init : ∀ x ∈ Icc a b, m ≤ u x t₀)
    (hu_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hu_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, u x t < m → DifferentiableAt ℝ (u x) t)
    (hu_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, u x t < m →
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hα_nonneg : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, u x t < m → 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, u x t < m → α x t ≤ D₀)
    (hu_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, u x t < m →
      g x t (u x t) ≤ deriv (u x) t - α x t * deriv (deriv (fun y ↦ u y t)) x)
    (hg_lip : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, ∀ y, y < m → -(L * (m - y)) ≤ g x t y)
    (ha_bc : ∀ t ∈ Ioc t₀ T, u a t < m →
      ∃ d, HasDerivWithinAt (fun y ↦ u y t) d (Ici a) a ∧ d ≤ 0)
    (hb_bc : ∀ t ∈ Ioc t₀ T, u b t < m →
      ∃ d, HasDerivWithinAt (fun y ↦ u y t) d (Iic b) b ∧ 0 ≤ d) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, m ≤ u x t := by
  have hnn := interval_parabolic_neumann_min_principle_nonneg (v := fun x t ↦ u x t - m)
    (α := α) (L := L) hab ht₀T hD₀ (hu_cont.sub continuousOn_const)
    (fun x hx ↦ sub_nonneg.mpr (hu_init x hx))
    (fun t ht x hx ↦ (hu_diff_x t ht x hx).sub_const m)
    (fun x hx t ht hlt ↦ (hu_diff_t x hx t ht (sub_neg.mp hlt)).sub_const m)
    (fun x hx t ht hlt ↦ by
      have hsub : deriv (fun y ↦ u y t - m) = deriv (fun y ↦ u y t) :=
        funext fun y ↦ deriv_sub_const m
      rw [hsub]
      exact hu_diff2_x x hx t ht (sub_neg.mp hlt))
    (fun x hx t ht hlt ↦ hα_nonneg x hx t ht (sub_neg.mp hlt))
    (fun x hx t ht hlt ↦ hα_le x hx t ht (sub_neg.mp hlt))
    (fun x hx t ht hlt ↦ by
      have hsub : deriv (fun y ↦ u y t - m) = deriv (fun y ↦ u y t) :=
        funext fun y ↦ deriv_sub_const m
      rw [deriv_sub_const m, hsub]
      have h1 := hg_lip x hx t ht (u x t) (sub_neg.mp hlt)
      have h2 := hu_pde x hx t ht (sub_neg.mp hlt)
      linarith)
    (fun t ht hlt ↦ by
      obtain ⟨d, hd, hd_np⟩ := ha_bc t ht (sub_neg.mp hlt)
      exact ⟨d, hd.sub_const m, hd_np⟩)
    (fun t ht hlt ↦ by
      obtain ⟨d, hd, hd_nn⟩ := hb_bc t ht (sub_neg.mp hlt)
      exact ⟨d, hd.sub_const m, hd_nn⟩)
  intro x hx t ht
  linarith [hnn x hx t ht]

/-- 1D parabolic Neumann comparison principle on `[a, b] × [t₀, T]` for one-sided Lipschitz
reaction-diffusion equations `u_t - α u_{xx} ≤ g x t (u)` versus `g x t (v) ≤ v_t - α v_{xx}`. -/
theorem interval_parabolic_neumann_comparison_le {a b t₀ T D₀ L : ℝ} (hab : a < b)
    (ht₀T : t₀ ≤ T) (hD₀ : 0 ≤ D₀) {u v α : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (h_init : ∀ x ∈ Icc a b, u x t₀ ≤ v x t₀)
    (hu_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hv_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hu_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < u x t → DifferentiableAt ℝ (u x) t)
    (hv_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < u x t → DifferentiableAt ℝ (v x) t)
    (hu_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < u x t →
      DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hv_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < u x t →
      DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x)
    (hα_nonneg : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < u x t → 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < u x t → α x t ≤ D₀)
    (hu_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < u x t →
      deriv (u x) t - α x t * deriv (deriv (fun y ↦ u y t)) x ≤ g x t (u x t))
    (hv_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < u x t →
      g x t (v x t) ≤ deriv (v x) t - α x t * deriv (deriv (fun y ↦ v y t)) x)
    (hg_lip : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, v x t < u x t →
      g x t (u x t) - g x t (v x t) ≤ L * (u x t - v x t))
    (ha_bc : ∀ t ∈ Ioc t₀ T, v a t < u a t → ∃ du dv,
      HasDerivWithinAt (fun y ↦ u y t) du (Ici a) a ∧
      HasDerivWithinAt (fun y ↦ v y t) dv (Ici a) a ∧ dv ≤ du)
    (hb_bc : ∀ t ∈ Ioc t₀ T, v b t < u b t → ∃ du dv,
      HasDerivWithinAt (fun y ↦ u y t) du (Iic b) b ∧
      HasDerivWithinAt (fun y ↦ v y t) dv (Iic b) b ∧ du ≤ dv) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, u x t ≤ v x t := by
  have hnp := interval_parabolic_neumann_max_principle_nonpos (w := fun x t ↦ u x t - v x t)
    (α := α) hab ht₀T hD₀ (hu_cont.sub hv_cont) (fun x hx ↦ sub_nonpos.mpr (h_init x hx))
    (fun t ht x hx ↦ (hu_diff_x t ht x hx).sub (hv_diff_x t ht x hx))
    (fun x hx t ht hlt ↦
      (hu_diff_t x hx t ht (sub_pos.mp hlt)).sub (hv_diff_t x hx t ht (sub_pos.mp hlt)))
    (fun x hx t ht hlt ↦ by
      have hEv : ∀ᶠ y in 𝓝 x, deriv (fun z ↦ u z t - v z t) y =
          deriv (fun z ↦ u z t) y - deriv (fun z ↦ v z t) y :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          deriv_sub (hu_diff_x t ht y hy) (hv_diff_x t ht y hy)
      have hlt' : v x t < u x t := sub_pos.mp hlt
      exact ((hu_diff2_x x hx t ht hlt').hasDerivAt.sub
        (hv_diff2_x x hx t ht hlt').hasDerivAt).congr_of_eventuallyEq hEv |>.differentiableAt)
    (fun x hx t ht hlt ↦ hα_nonneg x hx t ht (sub_pos.mp hlt))
    (fun x hx t ht hlt ↦ hα_le x hx t ht (sub_pos.mp hlt))
    (fun x hx t ht hlt ↦ by
      have hlt' : v x t < u x t := sub_pos.mp hlt
      have hdt : deriv (fun s ↦ u x s - v x s) t = deriv (u x) t - deriv (v x) t :=
        deriv_sub (hu_diff_t x hx t ht hlt') (hv_diff_t x hx t ht hlt')
      have hEv : ∀ᶠ y in 𝓝 x, deriv (fun z ↦ u z t - v z t) y =
          deriv (fun z ↦ u z t) y - deriv (fun z ↦ v z t) y :=
        Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y hy ↦
          deriv_sub (hu_diff_x t ht y hy) (hv_diff_x t ht y hy)
      have hdxx : deriv (deriv (fun z ↦ u z t - v z t)) x =
          deriv (deriv (fun z ↦ u z t)) x - deriv (deriv (fun z ↦ v z t)) x :=
        (((hu_diff2_x x hx t ht hlt').hasDerivAt.sub
          (hv_diff2_x x hx t ht hlt').hasDerivAt).congr_of_eventuallyEq hEv).deriv
      rw [hdt, hdxx]
      nlinarith [hu_pde x hx t ht hlt', hv_pde x hx t ht hlt', hg_lip x hx t ht hlt'])
    (fun t ht hlt ↦ by
      obtain ⟨du, dv, hdu, hdv, hle⟩ := ha_bc t ht (sub_pos.mp hlt)
      exact ⟨du - dv, hdu.sub hdv, sub_nonneg.mpr hle⟩)
    (fun t ht hlt ↦ by
      obtain ⟨du, dv, hdu, hdv, hle⟩ := hb_bc t ht (sub_pos.mp hlt)
      exact ⟨du - dv, hdu.sub hdv, sub_nonpos.mpr hle⟩)
  intro x hx t ht
  linarith [hnp x hx t ht]

/-- Classical uniqueness corollary for the 1D parabolic Neumann initial-boundary value problem
on `[a, b] × [t₀, T]` under a one-sided Lipschitz reaction term `g`. -/
theorem interval_parabolic_neumann_unique {a b t₀ T D₀ L : ℝ} (hab : a < b)
    (ht₀T : t₀ ≤ T) (hD₀ : 0 ≤ D₀) {u v α : ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (hv_cont : ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (h_init : ∀ x ∈ Icc a b, u x t₀ = v x t₀)
    (hu_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hv_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ v y t) x)
    (hu_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (u x) t)
    (hv_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (v x) t)
    (hu_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (deriv (fun y ↦ u y t)) x)
    (hv_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (deriv (fun y ↦ v y t)) x)
    (hα_nonneg : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, 0 ≤ α x t)
    (hα_le : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, α x t ≤ D₀)
    (hu_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T,
      deriv (u x) t - α x t * deriv (deriv (fun y ↦ u y t)) x = g x t (u x t))
    (hv_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T,
      deriv (v x) t - α x t * deriv (deriv (fun y ↦ v y t)) x = g x t (v x t))
    (hg_lip : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, ∀ y₁ y₂, y₂ < y₁ →
      g x t y₁ - g x t y₂ ≤ L * (y₁ - y₂))
    (ha_bc : ∀ t ∈ Ioc t₀ T,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Ici a) a ∧
      HasDerivWithinAt (fun y ↦ v y t) 0 (Ici a) a)
    (hb_bc : ∀ t ∈ Ioc t₀ T,
      HasDerivWithinAt (fun y ↦ u y t) 0 (Iic b) b ∧
      HasDerivWithinAt (fun y ↦ v y t) 0 (Iic b) b) :
    ∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, u x t = v x t := by
  have huv := interval_parabolic_neumann_comparison_le hab ht₀T hD₀ hu_cont hv_cont
    (fun x hx ↦ (h_init x hx).le) hu_diff_x hv_diff_x
    (fun x hx t ht _ ↦ hu_diff_t x hx t ht) (fun x hx t ht _ ↦ hv_diff_t x hx t ht)
    (fun x hx t ht _ ↦ hu_diff2_x x hx t ht) (fun x hx t ht _ ↦ hv_diff2_x x hx t ht)
    (fun x hx t ht _ ↦ hα_nonneg x hx t ht) (fun x hx t ht _ ↦ hα_le x hx t ht)
    (fun x hx t ht _ ↦ (hu_pde x hx t ht).le) (fun x hx t ht _ ↦ (hv_pde x hx t ht).ge)
    (fun x hx t ht hlt ↦ hg_lip x hx t ht (u x t) (v x t) hlt)
    (fun t ht _ ↦ ⟨0, 0, (ha_bc t ht).1, (ha_bc t ht).2, le_rfl⟩)
    (fun t ht _ ↦ ⟨0, 0, (hb_bc t ht).1, (hb_bc t ht).2, le_rfl⟩)
  have hvu := interval_parabolic_neumann_comparison_le hab ht₀T hD₀ hv_cont hu_cont
    (fun x hx ↦ (h_init x hx).symm.le) hv_diff_x hu_diff_x
    (fun x hx t ht _ ↦ hv_diff_t x hx t ht) (fun x hx t ht _ ↦ hu_diff_t x hx t ht)
    (fun x hx t ht _ ↦ hv_diff2_x x hx t ht) (fun x hx t ht _ ↦ hu_diff2_x x hx t ht)
    (fun x hx t ht _ ↦ hα_nonneg x hx t ht) (fun x hx t ht _ ↦ hα_le x hx t ht)
    (fun x hx t ht _ ↦ (hv_pde x hx t ht).le) (fun x hx t ht _ ↦ (hu_pde x hx t ht).ge)
    (fun x hx t ht hlt ↦ hg_lip x hx t ht (v x t) (u x t) hlt)
    (fun t ht _ ↦ ⟨0, 0, (ha_bc t ht).2, (ha_bc t ht).1, le_rfl⟩)
    (fun t ht _ ↦ ⟨0, 0, (hb_bc t ht).2, (hb_bc t ht).1, le_rfl⟩)
  intro x hx t ht
  exact le_antisymm (huv x hx t ht) (hvu x hx t ht)

end ParabolicNeumannWeak

end PDE

end
