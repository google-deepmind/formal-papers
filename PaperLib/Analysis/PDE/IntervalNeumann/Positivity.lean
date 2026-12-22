/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.IntervalNeumann.Comparison

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# One-Dimensional Parabolic Neumann Strong Positivity and Sharpness Witnesses

Strong positivity and dichotomy principles for nonnegative supersolutions of 1D parabolic Neumann
reaction-diffusion equations on `[a, b] × [t₀, T]`, together with non-vacuity and sharpness
witnesses for both the elliptic and parabolic 1D Neumann maximum principles:

1. **Parabolic Neumann strong positivity and dichotomy**
   (`PDE.interval_parabolic_neumann_pos_of_nonneg_of_ne_zero`,
   `PDE.interval_parabolic_neumann_eq_zero_or_pos_of_nonneg`):
   under uniform parabolicity `0 < d₀ ≤ α ≤ D₀`, `w ≥ 0`, `L w ≤ w_t - α w_{xx}`, inward
   Neumann boundary signs `w_x(a, t) ≤ 0` and `w_x(b, t) ≥ 0`, and nontrivial initial data
   `∃ y₀ ∈ [a, b], 0 < w y₀ t₀`, comparing against the explicit expanding-support quadratic-cutoff
   subsolution `c₀ exp (-K (t - t₀)) (max 0 (1 - ((x - x₀) / (r₀ + vel (t - t₀)))²))²` proves
   `0 < w x t` everywhere on `[a, b] × (t₀, T]`.
2. **Non-vacuity and boundary/coercivity sharpness witnesses**
   (`PDE.interval_parabolic_neumann_positivity_witness`,
   `PDE.interval_parabolic_neumann_without_bc_counterexample`,
   `PDE.interval_elliptic_neumann_zero_coeff_counterexample`):
   an explicit exponential-cosine heat solution `1 + exp (-t) cos x` on `[0, π] × [0, 1]`
   propagating strict positivity from `w(π, 0) = 0`, the quadratic heat counterexample
   `x² + 2 t - 1` demonstrating necessity of the Neumann boundary sign, and the constant
   solution `1` demonstrating necessity of positive elliptic coercivity `0 < c₀`.

## Main declarations

* `PDE.interval_parabolic_neumann_pos_of_nonneg_of_ne_zero`
* `PDE.interval_parabolic_neumann_eq_zero_or_pos_of_nonneg`
* `PDE.interval_parabolic_neumann_positivity_witness`
* `PDE.interval_parabolic_neumann_without_bc_counterexample`
* `PDE.interval_elliptic_neumann_zero_coeff_counterexample`

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open Filter Metric Real Set Topology

/-! ### Private `C¹` quadratic cutoff and expanding-support subsolution -/

section Helpers

private def quadCutoff (s : ℝ) : ℝ := (max 0 (1 - s ^ 2)) ^ 2

private lemma quadCutoff_nonneg (s : ℝ) : 0 ≤ quadCutoff s := sq_nonneg _

private lemma quadCutoff_le_one (s : ℝ) : quadCutoff s ≤ 1 := by
  dsimp [quadCutoff]
  have h0 : 0 ≤ max (0 : ℝ) (1 - s ^ 2) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - s ^ 2) ≤ 1 := max_le (by norm_num) (by linarith [sq_nonneg s])
  nlinarith

private lemma quadCutoff_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ |s|) : quadCutoff s = 0 := by
  dsimp [quadCutoff]
  have hsq : 1 ≤ s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  rw [max_eq_left (by linarith)]
  norm_num

private lemma quadCutoff_eq_of_abs_lt_one {s : ℝ} (hs : |s| < 1) :
    quadCutoff s = (1 - s ^ 2) ^ 2 := by
  dsimp [quadCutoff]
  have hsq : s ^ 2 < 1 := by nlinarith [sq_abs s, abs_nonneg s]
  rw [max_eq_right (by linarith)]

private lemma abs_lt_one_of_quadCutoff_pos {s : ℝ} (h : 0 < quadCutoff s) : |s| < 1 := by
  by_contra hle
  push Not at hle
  rw [quadCutoff_eq_zero_of_one_le hle] at h
  linarith

private lemma continuous_quadCutoff : Continuous quadCutoff := by
  change Continuous fun s : ℝ ↦ (max 0 (1 - s ^ 2)) ^ 2
  fun_prop

private lemma hasDerivAt_quadCutoff (s : ℝ) :
    HasDerivAt quadCutoff (if |s| < 1 then -4 * s * (1 - s ^ 2) else 0) s := by
  have hpoly : ∀ y : ℝ, HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) (-4 * y * (1 - y ^ 2)) y :=
    fun y ↦ by
      have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
        simpa using (hasDerivAt_id y).fun_pow 2
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * y) y :=
        ((hasDerivAt_const y (1 : ℝ)).fun_sub hsq).congr_deriv (by ring)
      exact (h1.fun_pow 2).congr_deriv (by ring)
  rcases lt_trichotomy |s| 1 with hlt | heq | hgt
  · have hite : (if |s| < 1 then -4 * s * (1 - s ^ 2) else 0) = -4 * s * (1 - s ^ 2) := by
      split_ifs
      · rfl
      · contradiction
    rw [hite]
    have hev : (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) =ᶠ[𝓝 s] quadCutoff :=
      Filter.Eventually.mono (continuous_abs.continuousAt.eventually (gt_mem_nhds hlt))
        fun y hy ↦ (quadCutoff_eq_of_abs_lt_one hy).symm
    exact (hpoly s).congr_of_eventuallyEq hev.symm
  · have hnot : ¬|s| < 1 := not_lt_of_ge heq.ge
    have hite : (if |s| < 1 then -4 * s * (1 - s ^ 2) else 0) = 0 := by split_ifs; rfl
    rw [hite]
    have hconst_ge : ∀ y : ℝ, 1 ≤ |y| → quadCutoff y = 0 := fun y hy ↦
      quadCutoff_eq_zero_of_one_le hy
    have hright : HasDerivWithinAt quadCutoff 0 (Ici 1) 1 := by
      refine (hasDerivWithinAt_const (1 : ℝ) (Ici (1 : ℝ)) (0 : ℝ)).congr (fun y hy ↦ ?_)
        (hconst_ge 1 (by simp))
      exact hconst_ge y (by
        rw [abs_of_nonneg (by linarith [mem_Ici.mp hy])]; exact mem_Ici.mp hy)
    have hleft : HasDerivWithinAt quadCutoff 0 (Iic (-1)) (-1) := by
      refine (hasDerivWithinAt_const (-1 : ℝ) (Iic (-1 : ℝ)) (0 : ℝ)).congr (fun y hy ↦ ?_)
        (hconst_ge (-1) (by simp))
      exact hconst_ge y (by
        rw [abs_of_nonpos (by linarith [mem_Iic.mp hy])]
        linarith [mem_Iic.mp hy])
    rcases abs_eq zero_le_one |>.mp heq with rfl | rfl
    · have hleft' : HasDerivWithinAt quadCutoff 0 (Iic 1) 1 := by
        have hev : (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) =ᶠ[𝓝[Iic 1] 1] quadCutoff := by
          filter_upwards [Ioc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1)] with y hy
          dsimp [quadCutoff]
          rw [max_eq_right (by nlinarith [hy.1, hy.2])]
        have h1 : HasDerivWithinAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) 0 (Iic 1) 1 :=
          ((hpoly 1).hasDerivWithinAt (s := Iic 1)).congr_deriv (by ring)
        exact h1.congr_of_eventuallyEq hev.symm (by simp [quadCutoff])
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hleft'.union hright
    · have hright' : HasDerivWithinAt quadCutoff 0 (Ici (-1)) (-1) := by
        have hev : (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) =ᶠ[𝓝[Ici (-1)] (-1)] quadCutoff := by
          filter_upwards [Ico_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1)] with y hy
          dsimp [quadCutoff]
          rw [max_eq_right (by nlinarith [hy.1, hy.2])]
        have h1 : HasDerivWithinAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) 0 (Ici (-1)) (-1) :=
          ((hpoly (-1)).hasDerivWithinAt (s := Ici (-1))).congr_deriv (by ring)
        exact h1.congr_of_eventuallyEq hev.symm (by simp [quadCutoff])
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hleft.union hright'
  · have hnot : ¬|s| < 1 := not_lt_of_gt hgt
    have hite : (if |s| < 1 then -4 * s * (1 - s ^ 2) else 0) = 0 := by split_ifs; rfl
    rw [hite]
    have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 s] quadCutoff :=
      Filter.Eventually.mono (continuous_abs.continuousAt.eventually (lt_mem_nhds hgt))
        fun y hy ↦ (quadCutoff_eq_zero_of_one_le hy.le).symm
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_quadCutoff_poly (s : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -4 * y * (1 - y ^ 2)) (12 * s ^ 2 - 4) s := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * s ^ 2) s := by
    simpa using (hasDerivAt_id s).fun_pow 3
  have h1 : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3 - 4 * y) (12 * s ^ 2 - 4) s := by
    have ha : HasDerivAt (fun y : ℝ ↦ 4 * y ^ 3) (4 * (3 * s ^ 2)) s := hpow.const_mul 4
    have hb : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 s := by simpa using (hasDerivAt_id s).const_mul 4
    exact (ha.fun_sub hb).congr_deriv (by ring)
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by ring)

private def expandingBump (x₀ r₀ vel K t₀ x t : ℝ) : ℝ :=
  exp (-K * (t - t₀)) * quadCutoff ((x - x₀) / (r₀ + vel * (t - t₀)))

private lemma expandingBump_continuousOn {x₀ r₀ vel K t₀ : ℝ}
    (hr₀ : 0 < r₀) (hvel : 0 < vel) :
    ContinuousOn (fun p : ℝ × ℝ ↦ expandingBump x₀ r₀ vel K t₀ p.1 p.2)
      (Set.univ ×ˢ Ici t₀) := by
  intro p hp
  have hR_pos : 0 < r₀ + vel * (p.2 - t₀) := by
    nlinarith [mem_Ici.mp hp.2]
  have hdiv : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 - x₀) / (r₀ + vel * (q.2 - t₀))) p :=
    (continuousAt_fst.sub continuousAt_const).div
      (continuousAt_const.add (continuousAt_const.mul (continuousAt_snd.sub continuousAt_const)))
      hR_pos.ne'
  have he : ContinuousAt (fun q : ℝ × ℝ ↦ exp (-K * (q.2 - t₀))) p := by
    change ContinuousAt ((fun z : ℝ ↦ exp (-K * (z - t₀))) ∘ Prod.snd) p
    have hc : Continuous fun q : ℝ × ℝ ↦ exp (-K * (q.2 - t₀)) :=
      continuous_exp.comp (continuous_const.mul (continuous_snd.sub continuous_const))
    exact hc.continuousAt
  exact (he.mul (continuous_quadCutoff.continuousAt.comp hdiv)).continuousWithinAt

private lemma expandingBump_hasDerivAt_x {x₀ r₀ vel K t₀ x t : ℝ} :
    HasDerivAt (fun y ↦ expandingBump x₀ r₀ vel K t₀ y t)
      (exp (-K * (t - t₀)) *
        (if |(x - x₀) / (r₀ + vel * (t - t₀))| < 1 then
          -4 * ((x - x₀) / (r₀ + vel * (t - t₀))) *
            (1 - ((x - x₀) / (r₀ + vel * (t - t₀))) ^ 2)
        else 0) / (r₀ + vel * (t - t₀))) x := by
  set R : ℝ := r₀ + vel * (t - t₀)
  have hs : HasDerivAt (fun y : ℝ ↦ (y - x₀) / R) (1 / R) x := by
    simpa using ((hasDerivAt_id x).sub_const x₀).div_const R
  have hc := (hasDerivAt_quadCutoff ((x - x₀) / R)).comp x hs
  refine (hc.const_mul (exp (-K * (t - t₀)))).congr_deriv ?_
  rw [← mul_assoc, mul_one_div]

private lemma expandingBump_interior_derivs {x₀ r₀ vel K t₀ x t : ℝ}
    (hR : 0 < r₀ + vel * (t - t₀)) (hs : |(x - x₀) / (r₀ + vel * (t - t₀))| < 1) :
    HasDerivAt (fun τ ↦ expandingBump x₀ r₀ vel K t₀ x τ)
      (exp (-K * (t - t₀)) *
        (-K * (1 - ((x - x₀) / (r₀ + vel * (t - t₀))) ^ 2) ^ 2 +
          4 * ((x - x₀) / (r₀ + vel * (t - t₀))) ^ 2 *
            (1 - ((x - x₀) / (r₀ + vel * (t - t₀))) ^ 2) * vel / (r₀ + vel * (t - t₀)))) t ∧
    HasDerivAt (deriv (fun y ↦ expandingBump x₀ r₀ vel K t₀ y t))
      (exp (-K * (t - t₀)) *
        (12 * ((x - x₀) / (r₀ + vel * (t - t₀))) ^ 2 - 4) / (r₀ + vel * (t - t₀)) ^ 2) x := by
  set R : ℝ := r₀ + vel * (t - t₀)
  set s : ℝ := (x - x₀) / R
  have hcont1 : Continuous fun τ : ℝ ↦ r₀ + vel * (τ - t₀) := by fun_prop
  have hcont2 : ContinuousAt (fun τ : ℝ ↦ |(x - x₀) / (r₀ + vel * (τ - t₀))|) t :=
    (continuousAt_const.div hcont1.continuousAt hR.ne').abs
  have hev_lt : ∀ᶠ τ in 𝓝 t, |(x - x₀) / (r₀ + vel * (τ - t₀))| < 1 :=
    hcont2.eventually (gt_mem_nhds hs)
  have hlin : HasDerivAt (fun τ : ℝ ↦ vel * (τ - t₀)) vel t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul vel
  have hR_d : HasDerivAt (fun τ : ℝ ↦ r₀ + vel * (τ - t₀)) vel t := by
    simpa using hlin.const_add r₀
  have hs_d : HasDerivAt (fun τ ↦ (x - x₀) / (r₀ + vel * (τ - t₀)))
      (-(x - x₀) * vel / R ^ 2) t :=
    ((hasDerivAt_const t (x - x₀)).fun_div hR_d hR.ne').congr_deriv (by ring)
  have hs_sq : HasDerivAt (fun τ ↦ ((x - x₀) / (r₀ + vel * (τ - t₀))) ^ 2)
      (2 * s * (-(x - x₀) * vel / R ^ 2)) t := by
    simpa [s, R] using hs_d.fun_pow 2
  have h1 : HasDerivAt (fun τ ↦ 1 - ((x - x₀) / (r₀ + vel * (τ - t₀))) ^ 2)
      (-2 * s * (-(x - x₀) * vel / R ^ 2)) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub hs_sq).congr_deriv (by ring)
  have hpoly_d : HasDerivAt (fun τ ↦ (1 - ((x - x₀) / (r₀ + vel * (τ - t₀))) ^ 2) ^ 2)
      (4 * s ^ 2 * (1 - s ^ 2) * vel / R) t := by
    have hR' : r₀ + vel * (t - t₀) ≠ 0 := hR.ne'
    exact (h1.fun_pow 2).congr_deriv (by dsimp [s, R]; field_simp [hR']; ring)
  have he_in : HasDerivAt (fun τ : ℝ ↦ -K * (τ - t₀)) (-K) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (-K)
  have he_d : HasDerivAt (fun τ ↦ exp (-K * (τ - t₀))) (exp (-K * (t - t₀)) * (-K)) t := he_in.exp
  have hprod : HasDerivAt
      (fun τ ↦ exp (-K * (τ - t₀)) * (1 - ((x - x₀) / (r₀ + vel * (τ - t₀))) ^ 2) ^ 2)
      (exp (-K * (t - t₀)) * (-K * (1 - s ^ 2) ^ 2 + 4 * s ^ 2 * (1 - s ^ 2) * vel / R)) t :=
    (he_d.fun_mul hpoly_d).congr_deriv (by dsimp [s, R]; ring)
  refine ⟨hprod.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [hev_lt] with τ hτ
    dsimp [expandingBump]
    rw [quadCutoff_eq_of_abs_lt_one hτ]
  · have hcont_x : ContinuousAt (fun y : ℝ ↦ |(y - x₀) / R|) x :=
      ((continuousAt_id.sub continuousAt_const).div_const R).abs
    have hev_x : ∀ᶠ y in 𝓝 x, |(y - x₀) / R| < 1 := hcont_x.eventually (gt_mem_nhds hs)
    have hsx : HasDerivAt (fun y : ℝ ↦ (y - x₀) / R) (1 / R) x := by
      simpa using ((hasDerivAt_id x).sub_const x₀).div_const R
    have hpoly_x : HasDerivAt
        (fun y ↦ exp (-K * (t - t₀)) * (-4 * ((y - x₀) / R) * (1 - ((y - x₀) / R) ^ 2)) / R)
        (exp (-K * (t - t₀)) * (12 * s ^ 2 - 4) / R ^ 2) x :=
      ((((hasDerivAt_quadCutoff_poly s).comp x hsx).const_mul
        (exp (-K * (t - t₀)))).div_const R).congr_deriv (by dsimp [s, R]; field_simp [hR.ne'])
    refine hpoly_x.congr_of_eventuallyEq ?_
    filter_upwards [hev_x] with y hy
    rw [(expandingBump_hasDerivAt_x (x₀ := x₀) (r₀ := r₀) (vel := vel) (K := K) (t₀ := t₀)
      (x := y) (t := t)).deriv]
    split_ifs with hcond
    · rfl
    · exact absurd hy hcond

private lemma expandingBump_pde_nonpos {x₀ r₀ vel K t₀ x t d₀ D₀ L α_val R₁ : ℝ}
    (hr₀ : 0 < r₀) (hvel : 0 < vel) (hd₀ : 0 < d₀) (hdα : d₀ ≤ α_val) (hαD : α_val ≤ D₀)
    (ht₀ : t₀ ≤ t) (hR₁ : r₀ + vel * (t - t₀) ≤ R₁)
    (hs : |(x - x₀) / (r₀ + vel * (t - t₀))| < 1)
    (hK : K = max (-L) 0 + (4 * vel / r₀ + 12 * D₀ / r₀ ^ 2) ^ 2 /
      (4 * (8 * d₀ / R₁ ^ 2)) + 1) :
    exp (-K * (t - t₀)) *
      (-K * (1 - ((x - x₀) / (r₀ + vel * (t - t₀))) ^ 2) ^ 2 +
        4 * ((x - x₀) / (r₀ + vel * (t - t₀))) ^ 2 *
          (1 - ((x - x₀) / (r₀ + vel * (t - t₀))) ^ 2) * vel / (r₀ + vel * (t - t₀))) -
      α_val * (exp (-K * (t - t₀)) *
        (12 * ((x - x₀) / (r₀ + vel * (t - t₀))) ^ 2 - 4) / (r₀ + vel * (t - t₀)) ^ 2) ≤
      L * expandingBump x₀ r₀ vel K t₀ x t := by
  set R : ℝ := r₀ + vel * (t - t₀)
  set s : ℝ := (x - x₀) / R
  have hR_ge : r₀ ≤ R := by dsimp [R]; nlinarith
  have hR_pos : 0 < R := lt_of_lt_of_le hr₀ hR_ge
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le hR_pos hR₁
  set q : ℝ := 1 - s ^ 2
  have hs_sq_nn : 0 ≤ s ^ 2 := sq_nonneg _
  have hs_sq_lt : s ^ 2 < 1 := by nlinarith [sq_abs s, abs_nonneg s]
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_le : q ≤ 1 := by dsimp [q]; linarith
  have hB : expandingBump x₀ r₀ vel K t₀ x t = exp (-K * (t - t₀)) * q ^ 2 := by
    dsimp [expandingBump, q, s, R]
    rw [quadCutoff_eq_of_abs_lt_one hs]
  rw [hB]
  set A₀ : ℝ := 8 * d₀ / R₁ ^ 2
  set B₀ : ℝ := 4 * vel / r₀ + 12 * D₀ / r₀ ^ 2
  have hA₀_pos : 0 < A₀ := by positivity
  have hKL : B₀ ^ 2 / (4 * A₀) ≤ K + L := by
    rw [hK]
    linarith [le_max_left (-L) 0]
  have hvel_bd : 4 * s ^ 2 * q * vel / R ≤ (4 * vel / r₀) * q := by
    have h1 : s ^ 2 * vel / R ≤ vel / r₀ := by
      have hsr : s ^ 2 ≤ 1 := hs_sq_lt.le
      have hdiv : vel / R ≤ vel / r₀ := div_le_div_of_nonneg_left hvel.le hr₀ hR_ge
      calc s ^ 2 * vel / R = s ^ 2 * (vel / R) := by ring
        _ ≤ 1 * (vel / R) := mul_le_mul_of_nonneg_right hsr (div_pos hvel hR_pos).le
        _ = vel / R := one_mul _
        _ ≤ vel / r₀ := hdiv
    have h2 : (s ^ 2 * vel / R) * q ≤ (vel / r₀) * q := mul_le_mul_of_nonneg_right h1 hq_pos.le
    calc 4 * s ^ 2 * q * vel / R = 4 * (s ^ 2 * vel / R * q) := by ring
      _ ≤ 4 * (vel / r₀ * q) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (4 * vel / r₀) * q := by ring
  have h12 : 12 * s ^ 2 - 4 = 8 - 12 * q := by dsimp [q]; ring
  have hdiff_bd1 : 12 * α_val * q / R ^ 2 ≤ (12 * D₀ / r₀ ^ 2) * q := by
    have hR2 : r₀ ^ 2 ≤ R ^ 2 := by nlinarith
    have hD₀_nn : 0 ≤ D₀ := le_trans hd₀.le (le_trans hdα hαD)
    have hdiv : α_val / R ^ 2 ≤ D₀ / r₀ ^ 2 := calc
      α_val / R ^ 2 ≤ D₀ / R ^ 2 := div_le_div_of_nonneg_right hαD (sq_nonneg R)
      _ ≤ D₀ / r₀ ^ 2 := div_le_div_of_nonneg_left hD₀_nn (sq_pos_of_pos hr₀) hR2
    have h2 : (α_val / R ^ 2) * q ≤ (D₀ / r₀ ^ 2) * q := mul_le_mul_of_nonneg_right hdiv hq_pos.le
    calc 12 * α_val * q / R ^ 2 = 12 * (α_val / R ^ 2 * q) := by ring
      _ ≤ 12 * (D₀ / r₀ ^ 2 * q) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (12 * D₀ / r₀ ^ 2) * q := by ring
  have hdiff_bd2 : A₀ ≤ 8 * α_val / R ^ 2 := by
    have hR2 : R ^ 2 ≤ R₁ ^ 2 := by nlinarith
    have hdiv : d₀ / R₁ ^ 2 ≤ α_val / R ^ 2 := calc
      d₀ / R₁ ^ 2 ≤ d₀ / R ^ 2 := div_le_div_of_nonneg_left hd₀.le (sq_pos_of_pos hR_pos) hR2
      _ ≤ α_val / R ^ 2 := div_le_div_of_nonneg_right hdα (sq_nonneg R)
    dsimp [A₀]
    calc 8 * d₀ / R₁ ^ 2 = 8 * (d₀ / R₁ ^ 2) := by ring
      _ ≤ 8 * (α_val / R ^ 2) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = 8 * α_val / R ^ 2 := by ring
  have hquad_np : -(K + L) * q ^ 2 + B₀ * q - A₀ ≤ 0 := by
    have h1 : -(K + L) * q ^ 2 ≤ -(B₀ ^ 2 / (4 * A₀)) * q ^ 2 := by
      nlinarith [sq_nonneg q]
    have h2 : -(B₀ ^ 2 / (4 * A₀)) * q ^ 2 + B₀ * q - A₀ =
        -(B₀ * q - 2 * A₀) ^ 2 / (4 * A₀) := by
      field_simp [hA₀_pos.ne']; ring
    have h3 : -(B₀ * q - 2 * A₀) ^ 2 / (4 * A₀) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith)
    linarith
  have hexp_pos : 0 < exp (-K * (t - t₀)) := exp_pos _
  have hid : exp (-K * (t - t₀)) * (-K * q ^ 2 + 4 * s ^ 2 * q * vel / R) -
      α_val * (exp (-K * (t - t₀)) * (12 * s ^ 2 - 4) / R ^ 2) -
      L * (exp (-K * (t - t₀)) * q ^ 2) =
      exp (-K * (t - t₀)) * (-(K + L) * q ^ 2 + 4 * s ^ 2 * q * vel / R +
        12 * α_val * q / R ^ 2 - 8 * α_val / R ^ 2) := by
    rw [h12]; ring
  have hinner : -(K + L) * q ^ 2 + 4 * s ^ 2 * q * vel / R +
      12 * α_val * q / R ^ 2 - 8 * α_val / R ^ 2 ≤ 0 := by
    dsimp [B₀] at hquad_np
    linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hinner]

end Helpers

/-! ### Section 3: 1D Parabolic Neumann Strong Positivity and Dichotomy -/

section ParabolicNeumannStrong

/-- Strong positivity for 1D parabolic Neumann supersolutions on `[a, b] × [t₀, T]`:
if `0 < d₀ ≤ α ≤ D₀`, `0 ≤ w` on `[a, b] × [t₀, T]`, `L w ≤ w_t - α w_{xx}` on `(a, b) × (t₀, T]`,
`w_x(a, t) ≤ 0` and `w_x(b, t) ≥ 0` on `(t₀, T]`, and `w y₀ t₀ > 0` for some `y₀ ∈ [a, b]`,
then `0 < w x t` for every `t ∈ (t₀, T]` and every `x ∈ [a, b]`. -/
theorem interval_parabolic_neumann_pos_of_nonneg_of_ne_zero {a b t₀ T d₀ D₀ L : ℝ} (hab : a < b)
    (ht₀T : t₀ ≤ T) (hd₀ : 0 < d₀) (hdD : d₀ ≤ D₀) {w α : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (hw_nonneg : ∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, 0 ≤ w x t)
    (hw_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (w x) t)
    (hw_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x)
    (hα_ge : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, d₀ ≤ α x t)
    (hα_le : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, α x t ≤ D₀)
    (hw_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T,
      L * w x t ≤ deriv (w x) t - α x t * deriv (deriv (fun y ↦ w y t)) x)
    (ha_bc : ∀ t ∈ Ioc t₀ T, ∃ d, HasDerivWithinAt (fun y ↦ w y t) d (Ici a) a ∧ d ≤ 0)
    (hb_bc : ∀ t ∈ Ioc t₀ T, ∃ d, HasDerivWithinAt (fun y ↦ w y t) d (Iic b) b ∧ 0 ≤ d)
    (hpos : ∃ y₀ ∈ Icc a b, 0 < w y₀ t₀) :
    ∀ t ∈ Ioc t₀ T, ∀ x ∈ Icc a b, 0 < w x t := by
  intro t₁ ht₁ x hx
  have ht₀_mem : t₀ ∈ Icc t₀ T := left_mem_Icc.mpr ht₀T
  have hw₀_cont : ContinuousOn (fun y : ℝ ↦ w y t₀) (Icc a b) :=
    hw_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦ ⟨hy, ht₀_mem⟩
  obtain ⟨x₀, hx₀, r₀, hr₀, c₀, hc₀, hsub_ab, hlb⟩ :=
    exists_interval_positive_lower_bound hab hw₀_cont hpos
  let vel : ℝ := 2 * (b - a) / (t₁ - t₀)
  have hvel : 0 < vel := div_pos (by linarith) (sub_pos.mpr ht₁.1)
  let R₁ : ℝ := r₀ + 2 * (b - a)
  let A₀ : ℝ := 8 * d₀ / R₁ ^ 2
  let B₀ : ℝ := 4 * vel / r₀ + 12 * D₀ / r₀ ^ 2
  let K : ℝ := max (-L) 0 + B₀ ^ 2 / (4 * A₀) + 1
  let B : ℝ → ℝ → ℝ := fun y t ↦ c₀ * expandingBump x₀ r₀ vel K t₀ y t
  have hD₀ : 0 ≤ D₀ := le_trans hd₀.le hdD
  have hB_cont : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2) (Icc a b ×ˢ Icc t₀ t₁) :=
    continuousOn_const.mul ((expandingBump_continuousOn hr₀ hvel).mono
      fun p hp ↦ ⟨trivial, hp.2.1⟩)
  have hsub_t : Icc t₀ t₁ ⊆ Icc t₀ T := Icc_subset_Icc_right ht₁.2
  have hsub_Ioc : Ioc t₀ t₁ ⊆ Ioc t₀ T := Ioc_subset_Ioc_right ht₁.2
  have hs_of_pos : ∀ y ∈ Ioo a b, ∀ t ∈ Ioc t₀ t₁, 0 < B y t - w y t →
      |(y - x₀) / (r₀ + vel * (t - t₀))| < 1 := fun y hy t ht hpos_z ↦ by
    have hw_nn : 0 ≤ w y t :=
      hw_nonneg y (Ioo_subset_Icc_self hy) t (hsub_t (Ioc_subset_Icc_self ht))
    have hB_pos : 0 < B y t := by linarith
    have hqc_pos : 0 < quadCutoff ((y - x₀) / (r₀ + vel * (t - t₀))) := by
      by_contra hle
      push Not at hle
      have hq0 := le_antisymm hle (quadCutoff_nonneg _)
      dsimp [B, expandingBump] at hB_pos
      rw [hq0, mul_zero, mul_zero] at hB_pos
      linarith
    exact abs_lt_one_of_quadCutoff_pos hqc_pos
  have hle_B : ∀ y ∈ Icc a b, ∀ t ∈ Icc t₀ t₁, B y t - w y t ≤ 0 := by
    refine interval_parabolic_neumann_max_principle_nonpos (w := fun y t ↦ B y t - w y t)
      (α := α) (L := L) hab ht₁.1.le hD₀
      (hB_cont.sub (hw_cont.mono (prod_mono_right hsub_t)))
      (fun y hy ↦ ?_) (fun t ht y hy ↦ ?_) (fun y hy t ht hpos_z ↦ ?_)
      (fun y hy t ht hpos_z ↦ ?_) (fun y hy t ht hpos_z ↦ ?_) (fun y hy t ht hpos_z ↦ ?_)
      (fun y hy t ht hpos_z ↦ ?_) (fun t ht _ ↦ ?_) (fun t ht _ ↦ ?_)
    · dsimp [B, expandingBump]
      simp only [sub_self, mul_zero, add_zero, exp_zero, one_mul]
      by_cases hy_sub : y ∈ Icc (x₀ - r₀) (x₀ + r₀)
      · have hq1 := quadCutoff_le_one ((y - x₀) / r₀)
        have hlb_y := hlb y hy_sub
        nlinarith
      · have hgt : 1 ≤ |(y - x₀) / r₀| := by
          rw [abs_div, abs_of_pos hr₀, one_le_div hr₀]
          by_contra hlt
          push Not at hlt
          rw [abs_lt] at hlt
          exact hy_sub ⟨by linarith, by linarith⟩
        rw [quadCutoff_eq_zero_of_one_le hgt, mul_zero]
        linarith [hw_nonneg y hy t₀ ht₀_mem]
    · exact ((expandingBump_hasDerivAt_x (x₀ := x₀) (r₀ := r₀) (vel := vel) (K := K) (t₀ := t₀)
        (x := y) (t := t)).differentiableAt.const_mul c₀).sub
        (hw_diff_x t (hsub_Ioc ht) y hy)
    · have hR : 0 < r₀ + vel * (t - t₀) := by nlinarith [ht.1]
      have hs := hs_of_pos y hy t ht hpos_z
      exact ((expandingBump_interior_derivs hR hs).1.differentiableAt.const_mul c₀).sub
        (hw_diff_t y hy t (hsub_Ioc ht))
    · have hR : 0 < r₀ + vel * (t - t₀) := by nlinarith [ht.1]
      have hs := hs_of_pos y hy t ht hpos_z
      have hEv : ∀ᶠ z in 𝓝 y,
          deriv (fun u ↦ B u t - w u t) z =
            c₀ * deriv (fun u ↦ expandingBump x₀ r₀ vel K t₀ u t) z -
              deriv (fun u ↦ w u t) z := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        have hBd : DifferentiableAt ℝ (fun u ↦ expandingBump x₀ r₀ vel K t₀ u t) z :=
          (expandingBump_hasDerivAt_x (x₀ := x₀) (r₀ := r₀) (vel := vel) (K := K) (t₀ := t₀)
            (x := z) (t := t)).differentiableAt
        have hwd : DifferentiableAt ℝ (fun u ↦ w u t) z := hw_diff_x t (hsub_Ioc ht) z hz
        exact ((hBd.hasDerivAt.const_mul c₀).fun_sub hwd.hasDerivAt).deriv
      exact (((expandingBump_interior_derivs hR hs).2.const_mul c₀).sub
        (hw_diff2_x y hy t (hsub_Ioc ht)).hasDerivAt).congr_of_eventuallyEq hEv
          |>.differentiableAt
    · exact le_trans hd₀.le (hα_ge y hy t (hsub_Ioc ht))
    · exact hα_le y hy t (hsub_Ioc ht)
    · have hR : 0 < r₀ + vel * (t - t₀) := by nlinarith [ht.1]
      have hs := hs_of_pos y hy t ht hpos_z
      have hInt := expandingBump_interior_derivs (K := K) hR hs
      have hBd_t : DifferentiableAt ℝ (fun τ ↦ expandingBump x₀ r₀ vel K t₀ y τ) t :=
        hInt.1.differentiableAt
      have hdt : deriv (fun τ ↦ B y τ - w y τ) t =
          c₀ * deriv (fun τ ↦ expandingBump x₀ r₀ vel K t₀ y τ) t - deriv (w y) t :=
        ((hBd_t.hasDerivAt.const_mul c₀).fun_sub
          (hw_diff_t y hy t (hsub_Ioc ht)).hasDerivAt).deriv
      have hEv : ∀ᶠ z in 𝓝 y,
          deriv (fun u ↦ B u t - w u t) z =
            c₀ * deriv (fun u ↦ expandingBump x₀ r₀ vel K t₀ u t) z -
              deriv (fun u ↦ w u t) z := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        have hBd : DifferentiableAt ℝ (fun u ↦ expandingBump x₀ r₀ vel K t₀ u t) z :=
          (expandingBump_hasDerivAt_x (x₀ := x₀) (r₀ := r₀) (vel := vel) (K := K) (t₀ := t₀)
            (x := z) (t := t)).differentiableAt
        have hwd : DifferentiableAt ℝ (fun u ↦ w u t) z := hw_diff_x t (hsub_Ioc ht) z hz
        exact ((hBd.hasDerivAt.const_mul c₀).fun_sub hwd.hasDerivAt).deriv
      have hdxx := (((hInt.2.const_mul c₀).sub
        (hw_diff2_x y hy t (hsub_Ioc ht)).hasDerivAt).congr_of_eventuallyEq hEv).deriv
      have hR_le : r₀ + vel * (t - t₀) ≤ R₁ := by
        have hvel_le : vel * (t - t₀) ≤ 2 * (b - a) := by
          have : vel * (t₁ - t₀) = 2 * (b - a) := by
            dsimp [vel]; field_simp [(sub_pos.mpr ht₁.1).ne']
          nlinarith [ht.2]
        dsimp [R₁]; linarith
      have hB_pde := expandingBump_pde_nonpos (L := L) hr₀ hvel hd₀
        (hα_ge y hy t (hsub_Ioc ht)) (hα_le y hy t (hsub_Ioc ht)) ht.1.le hR_le hs rfl
      rw [hInt.1.deriv] at hdt
      rw [hdt, hdxx]
      have hw_ineq := hw_pde y hy t (hsub_Ioc ht)
      nlinarith
    · have hR : 0 < r₀ + vel * (t - t₀) := by nlinarith [ht.1]
      have hB_d := (expandingBump_hasDerivAt_x (x₀ := x₀) (r₀ := r₀) (vel := vel) (K := K)
        (t₀ := t₀) (x := a) (t := t)).const_mul c₀
      have hB_nn : 0 ≤ c₀ * (exp (-K * (t - t₀)) *
          (if |(a - x₀) / (r₀ + vel * (t - t₀))| < 1 then
            -4 * ((a - x₀) / (r₀ + vel * (t - t₀))) *
              (1 - ((a - x₀) / (r₀ + vel * (t - t₀))) ^ 2)
          else 0) / (r₀ + vel * (t - t₀))) := by
        apply mul_nonneg hc₀.le
        apply div_nonneg _ hR.le
        apply mul_nonneg (exp_pos _).le
        split_ifs with hlt
        · have hs_neg : (a - x₀) / (r₀ + vel * (t - t₀)) < 0 :=
            div_neg_of_neg_of_pos (sub_neg.mpr hx₀.1) hR
          have h1s : 0 < 1 - ((a - x₀) / (r₀ + vel * (t - t₀))) ^ 2 := by
            rw [← sq_abs]
            nlinarith [abs_nonneg ((a - x₀) / (r₀ + vel * (t - t₀))), hlt]
          nlinarith
        · exact le_rfl
      obtain ⟨dw, hdw, hdw_np⟩ := ha_bc t (hsub_Ioc ht)
      exact ⟨_, hB_d.hasDerivWithinAt.fun_sub hdw, by linarith⟩
    · have hR : 0 < r₀ + vel * (t - t₀) := by nlinarith [ht.1]
      have hB_d := (expandingBump_hasDerivAt_x (x₀ := x₀) (r₀ := r₀) (vel := vel) (K := K)
        (t₀ := t₀) (x := b) (t := t)).const_mul c₀
      have hB_np : c₀ * (exp (-K * (t - t₀)) *
          (if |(b - x₀) / (r₀ + vel * (t - t₀))| < 1 then
            -4 * ((b - x₀) / (r₀ + vel * (t - t₀))) *
              (1 - ((b - x₀) / (r₀ + vel * (t - t₀))) ^ 2)
          else 0) / (r₀ + vel * (t - t₀))) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos hc₀.le
        apply div_nonpos_of_nonpos_of_nonneg _ hR.le
        apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        split_ifs with hlt
        · have hs_pos : 0 < (b - x₀) / (r₀ + vel * (t - t₀)) :=
            div_pos (sub_pos.mpr hx₀.2) hR
          have h1s : 0 < 1 - ((b - x₀) / (r₀ + vel * (t - t₀))) ^ 2 := by
            rw [← sq_abs]
            nlinarith [abs_nonneg ((b - x₀) / (r₀ + vel * (t - t₀))), hlt]
          nlinarith
        · exact le_rfl
      obtain ⟨dw, hdw, hdw_nn⟩ := hb_bc t (hsub_Ioc ht)
      exact ⟨_, hB_d.hasDerivWithinAt.fun_sub hdw, by linarith⟩
  have hB_le_w : B x t₁ ≤ w x t₁ := by
    linarith [hle_B x hx t₁ (right_mem_Icc.mpr ht₁.1.le)]
  have hR_t₁ : r₀ + vel * (t₁ - t₀) = R₁ := by
    dsimp [vel, R₁]; field_simp [(sub_pos.mpr ht₁.1).ne']
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith
  have habs_lt : |(x - x₀) / (r₀ + vel * (t₁ - t₀))| < 1 := by
    rw [hR_t₁, abs_div, abs_of_pos hR₁_pos, div_lt_one hR₁_pos, abs_lt]
    dsimp [R₁]
    exact ⟨by linarith [hx.1, hx₀.2], by linarith [hx.2, hx₀.1]⟩
  have hB_pos : 0 < B x t₁ := by
    dsimp [B, expandingBump]
    rw [quadCutoff_eq_of_abs_lt_one habs_lt]
    have hs_sq : ((x - x₀) / (r₀ + vel * (t₁ - t₀))) ^ 2 < 1 := by
      nlinarith [sq_abs ((x - x₀) / (r₀ + vel * (t₁ - t₀))),
        abs_nonneg ((x - x₀) / (r₀ + vel * (t₁ - t₀)))]
    exact mul_pos hc₀ (mul_pos (exp_pos _) (sq_pos_of_pos (by linarith)))
  exact lt_of_lt_of_le hB_pos hB_le_w

/-- Dichotomy for nonnegative 1D parabolic Neumann supersolutions on `[a, b] × [t₀, T]`:
either the initial slice `w(·, t₀)` vanishes identically on `[a, b]`, or `0 < w x t` everywhere
on `[a, b] × (t₀, T]`. -/
theorem interval_parabolic_neumann_eq_zero_or_pos_of_nonneg {a b t₀ T d₀ D₀ L : ℝ} (hab : a < b)
    (ht₀T : t₀ ≤ T) (hd₀ : 0 < d₀) (hdD : d₀ ≤ D₀) {w α : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc a b ×ˢ Icc t₀ T))
    (hw_nonneg : ∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ T, 0 ≤ w x t)
    (hw_diff_x : ∀ t ∈ Ioc t₀ T, ∀ x ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ w y t) x)
    (hw_diff_t : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (w x) t)
    (hw_diff2_x : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, DifferentiableAt ℝ (deriv (fun y ↦ w y t)) x)
    (hα_ge : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, d₀ ≤ α x t)
    (hα_le : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T, α x t ≤ D₀)
    (hw_pde : ∀ x ∈ Ioo a b, ∀ t ∈ Ioc t₀ T,
      L * w x t ≤ deriv (w x) t - α x t * deriv (deriv (fun y ↦ w y t)) x)
    (ha_bc : ∀ t ∈ Ioc t₀ T, ∃ d, HasDerivWithinAt (fun y ↦ w y t) d (Ici a) a ∧ d ≤ 0)
    (hb_bc : ∀ t ∈ Ioc t₀ T, ∃ d, HasDerivWithinAt (fun y ↦ w y t) d (Iic b) b ∧ 0 ≤ d) :
    (∀ x ∈ Icc a b, w x t₀ = 0) ∨ (∀ t ∈ Ioc t₀ T, ∀ x ∈ Icc a b, 0 < w x t) := by
  by_cases hpos : ∃ y₀ ∈ Icc a b, 0 < w y₀ t₀
  · exact Or.inr (interval_parabolic_neumann_pos_of_nonneg_of_ne_zero hab ht₀T hd₀ hdD hw_cont
      hw_nonneg hw_diff_x hw_diff_t hw_diff2_x hα_ge hα_le hw_pde ha_bc hb_bc hpos)
  · push Not at hpos
    exact Or.inl fun x hx ↦ le_antisymm (hpos x hx) (hw_nonneg x hx t₀ (left_mem_Icc.mpr ht₀T))

end ParabolicNeumannStrong

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness for 1D parabolic Neumann strong positivity.**
On `[0, π] × [0, 1]`, the smooth heat solution `w(x, t) = 1 + exp (-t) cos x` is nonnegative,
satisfies `w_t - w_{xx} = 0`, obeys homogeneous Neumann boundary conditions at `x = 0` and `x = π`,
vanishes at `(π, 0)`, and becomes strictly positive on `[0, π] × (0, 1]` by
`interval_parabolic_neumann_pos_of_nonneg_of_ne_zero`. -/
theorem interval_parabolic_neumann_positivity_witness :
    let w : ℝ → ℝ → ℝ := fun x t ↦ 1 + exp (-t) * cos x
    ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc 0 Real.pi ×ˢ Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w x t) ∧
      (∀ x ∈ Ioo (0 : ℝ) Real.pi, ∀ t ∈ Ioc (0 : ℝ) 1,
        deriv (w x) t - deriv (deriv (fun y ↦ w y t)) x = 0) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        HasDerivWithinAt (fun y ↦ w y t) 0 (Ici 0) 0 ∧
        HasDerivWithinAt (fun y ↦ w y t) 0 (Iic Real.pi) Real.pi) ∧
      w Real.pi 0 = 0 ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) Real.pi, 0 < w x t) := by
  let w : ℝ → ℝ → ℝ := fun x t ↦ 1 + exp (-t) * cos x
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc 0 Real.pi ×ˢ Icc 0 1) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ 1 + exp (-p.2) * cos p.1) := by fun_prop
    exact hc.continuousOn
  have hnn : ∀ x ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w x t := by
    intro x _ t ht
    have hexp_le : exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    have hcos_ge : -1 ≤ cos x := neg_one_le_cos x
    dsimp [w]
    nlinarith [exp_pos (-t)]
  have hdx : ∀ t x : ℝ, HasDerivAt (fun y ↦ w y t) (-(exp (-t) * sin x)) x := fun t x ↦
    (((hasDerivAt_cos x).const_mul (exp (-t))).const_add 1).congr_deriv (by ring)
  have hdxx : ∀ t x : ℝ, HasDerivAt (deriv (fun y ↦ w y t)) (-(exp (-t) * cos x)) x :=
    fun t x ↦ by
      have hderiv_eq : deriv (fun y ↦ w y t) = fun y ↦ -(exp (-t) * sin y) :=
        funext fun y ↦ (hdx t y).deriv
      rw [hderiv_eq]
      exact (((hasDerivAt_sin x).const_mul (exp (-t))).neg).congr_deriv (by ring)
  have hdt : ∀ x t : ℝ, HasDerivAt (w x) (-(exp (-t) * cos x)) t := fun x t ↦ by
    have he : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-(exp (-t))) t :=
      (hasDerivAt_neg t).exp.congr_deriv (by ring)
    exact ((he.mul_const (cos x)).const_add 1).congr_deriv (by ring)
  have hpde : ∀ x ∈ Ioo (0 : ℝ) Real.pi, ∀ t ∈ Ioc (0 : ℝ) 1,
      deriv (w x) t - deriv (deriv (fun y ↦ w y t)) x = 0 := fun x _ t _ ↦ by
    rw [(hdt x t).deriv, (hdxx t x).deriv, sub_self]
  have hbc : ∀ t ∈ Ioc (0 : ℝ) 1,
      HasDerivWithinAt (fun y ↦ w y t) 0 (Ici 0) 0 ∧
      HasDerivWithinAt (fun y ↦ w y t) 0 (Iic Real.pi) Real.pi := fun t _ ↦ by
    refine ⟨?_, ?_⟩
    · exact ((hdx t 0).hasDerivWithinAt (s := Ici 0)).congr_deriv (by simp [sin_zero])
    · exact ((hdx t Real.pi).hasDerivWithinAt (s := Iic Real.pi)).congr_deriv (by simp [sin_pi])
  have hpos : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) Real.pi, 0 < w x t :=
    interval_parabolic_neumann_pos_of_nonneg_of_ne_zero (α := fun _ _ ↦ 1) (L := 0)
      Real.pi_pos zero_le_one zero_lt_one le_rfl hcont hnn
      (fun t _ x _ ↦ (hdx t x).differentiableAt)
      (fun x _ t _ ↦ (hdt x t).differentiableAt)
      (fun x _ t _ ↦ (hdxx t x).differentiableAt)
      (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl)
      (fun x hx t ht ↦ by rw [zero_mul, one_mul, hpde x hx t ht])
      (fun t ht ↦ ⟨0, (hbc t ht).1, le_rfl⟩)
      (fun t ht ↦ ⟨0, (hbc t ht).2, le_rfl⟩)
      ⟨0, left_mem_Icc.mpr Real.pi_pos.le, by norm_num [w]⟩
  exact ⟨hcont, hnn, hpde, hbc, by simp [cos_pi], hpos⟩

/-- **Sharpness counterexample: the Neumann boundary condition cannot be dropped.**
On `[-1, 1] × [0, 1]`, the quadratic heat solution `w(x, t) = x² + 2 t - 1` satisfies
`w_t - w_{xx} = 0` on `(-1, 1) × (0, 1]` and `w(x, 0) ≤ 0` on `[-1, 1]`, yet violates the
boundary sign conditions (`w_x(-1, t) = -2 < 0` and `w_x(1, t) = 2 > 0`) and attains
`w(0, 1) = 1 > 0`. -/
theorem interval_parabolic_neumann_without_bc_counterexample :
    let w : ℝ → ℝ → ℝ := fun x t ↦ x ^ 2 + 2 * t - 1
    ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc (-1) 1 ×ˢ Icc 0 1) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, w x 0 ≤ 0) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
        deriv (w x) t - deriv (deriv (fun y ↦ w y t)) x = 0) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        HasDerivWithinAt (fun y ↦ w y t) (-2) (Ici (-1)) (-1) ∧
        HasDerivWithinAt (fun y ↦ w y t) 2 (Iic 1) 1) ∧
      0 < w 0 1 := by
  let w : ℝ → ℝ → ℝ := fun x t ↦ x ^ 2 + 2 * t - 1
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (Icc (-1) 1 ×ˢ Icc 0 1) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 + 2 * p.2 - 1) := by fun_prop
    exact hc.continuousOn
  have hdx : ∀ t x : ℝ, HasDerivAt (fun y ↦ w y t) (2 * x) x := fun t x ↦ by
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_id x).fun_pow 2
    exact (hsq.add_const (2 * t)).sub_const 1
  have hdxx : ∀ t x : ℝ, HasDerivAt (deriv (fun y ↦ w y t)) 2 x := fun t x ↦ by
    have hderiv_eq : deriv (fun y ↦ w y t) = fun y ↦ 2 * y := funext fun y ↦ (hdx t y).deriv
    rw [hderiv_eq]
    simpa using (hasDerivAt_id x).const_mul 2
  have hdt : ∀ x t : ℝ, HasDerivAt (w x) 2 t := fun x t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact (hlin.const_add (x ^ 2)).sub_const 1
  refine ⟨hcont, ?_, ?_, ?_, by norm_num [w]⟩
  · intro x hx
    dsimp [w]
    nlinarith [hx.1, hx.2]
  · intro x _ t _
    rw [(hdt x t).deriv, (hdxx t x).deriv, sub_self]
  · intro t _
    exact ⟨((hdx t (-1)).hasDerivWithinAt (s := Ici (-1))).congr_deriv (by ring),
      ((hdx t 1).hasDerivWithinAt (s := Iic 1)).congr_deriv (by ring)⟩

/-- **Sharpness counterexample: positive elliptic coercivity `0 < c₀` cannot be omitted.**
On `[0, 1]` with `c ≡ 0`, the constant function `z ≡ 1` satisfies `z'' - 0 * z = 0` on `(0, 1)`
and homogeneous Neumann conditions `z'(0^+) = z'(1^-) = 0`, yet `0 < z x` everywhere on `[0, 1]`. -/
theorem interval_elliptic_neumann_zero_coeff_counterexample :
    let z : ℝ → ℝ := fun _ ↦ 1
    ContinuousOn z (Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv z) x - 0 * z x = 0) ∧
      HasDerivWithinAt z 0 (Ici (0 : ℝ)) 0 ∧
      HasDerivWithinAt z 0 (Iic (1 : ℝ)) 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, 0 < z x := by
  let z : ℝ → ℝ := fun _ ↦ 1
  have hderiv_eq : deriv z = fun _ ↦ 0 := funext fun x ↦ deriv_const x (1 : ℝ)
  refine ⟨continuousOn_const, fun x _ ↦ ?_, hasDerivWithinAt_const 0 (Ici (0 : ℝ)) 1,
    hasDerivWithinAt_const 1 (Iic (1 : ℝ)) 1, fun _ _ ↦ zero_lt_one⟩
  rw [hderiv_eq, deriv_const x (0 : ℝ), zero_mul, sub_zero]

end Witnesses

end PDE

end
