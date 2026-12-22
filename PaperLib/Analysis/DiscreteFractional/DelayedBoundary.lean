/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.DiscreteFractional.LinearStability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Complex.Conformal.Hurwitz

/-!
# Stability Boundary and Disk Zero-Freeness for Delayed Discrete Fractional Systems

Develops the parametric stability boundary curve, two-parameter stability region, and closed unit
disk root-exclusion theory for scalar discrete fractional difference equations of order
$0 < \alpha \le 1$ with a one-step linear delay term under standard Lean axioms:

1. **Parametric stability boundary curve**: definitions of
   `DiscreteFractional.delayedBoundaryB` and `DiscreteFractional.delayedBoundaryA`, cotangent
   and sine-quotient representations, positivity of the denominator angle on $(0, \pi)$,
   reflection symmetry under $t \mapsto 2\pi - t$, and closed-form reduction at integer order
   $\alpha = 1$.
2. **Monotonicity, endpoint limits, and curve bounds**: strict monotonicity of
   `DiscreteFractional.delayedBoundaryB` and strict antitonicity of
   `DiscreteFractional.delayedBoundaryA` on $(0, \pi)$, one-sided limits as $t \to 0^+$ and
   $t \to \pi^-$, order bijection onto $(1, 2/\alpha - 1)$ for $0 < \alpha < 1$, and strict
   separation between the lower line $1 - 2^\alpha(1 + b)$ and the upper parametric arc.
3. **Stability region and closed-disk zero-freeness**: definition of
   `DiscreteFractional.delayedCharSymbol` and `DiscreteFractional.delayedStabilityRegion`,
   slice characterizations at $b = 0$ and $\alpha = 1$, openness and connectedness of the
   stability region, exact unit-circle root characterization at $z = 1$, $z = -1$, and
   $z = e^{-i t}$, and zero-freeness of $(1 - b z)(1 - z)^\alpha - (a - 1) z$ on the closed unit
   disk $\{z \in \mathbb{C} \mid \|z\| \le 1\}$ throughout the stability region via Hurwitz's
   theorem.

## References

* Sachin Bhalekar, Janardhan Chevala, Prashant M. Gade, *Dynamical Analysis Of Fractional Order
  Generalized Logistic Map*, arXiv:2409.07174 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace DiscreteFractional

/-! ### Parametric Stability Boundary Curve -/

section BoundaryCurve

/-- Horizontal coordinate $B_\alpha(t)$ of the parametric stability boundary curve for a delayed
linear discrete fractional equation of order $\alpha$. -/
noncomputable def delayedBoundaryB (α t : ℝ) : ℝ :=
  Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) / Real.sin (α * Real.pi / 2 - t * α / 2)

/-- Definitional unfolding of `DiscreteFractional.delayedBoundaryB`. -/
theorem delayedBoundaryB_def (α : ℝ) :
    delayedBoundaryB α = fun t ↦
      Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) /
        Real.sin (α * Real.pi / 2 - t * α / 2) := rfl

@[grind =]
theorem delayedBoundaryB_apply (α t : ℝ) :
    delayedBoundaryB α t =
      Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) /
        Real.sin (α * Real.pi / 2 - t * α / 2) := rfl

/-- Vertical coordinate $A_\alpha(t)$ of the parametric stability boundary curve for a delayed
linear discrete fractional equation of order $\alpha$. -/
noncomputable def delayedBoundaryA (α t : ℝ) : ℝ :=
  (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
    (Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) -
      Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) *
        (Real.cos (α * Real.pi / 2 - t * α / 2) /
          Real.sin (α * Real.pi / 2 - t * α / 2))) + 1

/-- Definitional unfolding of `DiscreteFractional.delayedBoundaryA`. -/
theorem delayedBoundaryA_def (α : ℝ) :
    delayedBoundaryA α = fun t ↦
      (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
        (Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) -
          Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) *
            (Real.cos (α * Real.pi / 2 - t * α / 2) /
              Real.sin (α * Real.pi / 2 - t * α / 2))) + 1 := rfl

@[grind =]
theorem delayedBoundaryA_apply (α t : ℝ) :
    delayedBoundaryA α t =
      (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
        (Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) -
          Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) *
            (Real.cos (α * Real.pi / 2 - t * α / 2) /
              Real.sin (α * Real.pi / 2 - t * α / 2))) + 1 := rfl

/-- Cotangent representation of `DiscreteFractional.delayedBoundaryA`. -/
theorem delayedBoundaryA_eq_cot (α t : ℝ) :
    delayedBoundaryA α t =
      (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
        (Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) -
          Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) *
            Real.cot (α * Real.pi / 2 - t * α / 2)) + 1 := by
  rw [delayedBoundaryA_apply, Real.cot_eq_cos_div_sin]

/-- Positivity of $\sin(\alpha \pi / 2 - t \alpha / 2)$ for $0 < \alpha \le 1$ and
$t \in (0, \pi)$. -/
theorem sin_delayedAngle_pos {α t : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    0 < Real.sin (α * Real.pi / 2 - t * α / 2) := by
  have hsub : 0 < Real.pi - t := sub_pos.mpr ht.2
  rw [show α * Real.pi / 2 - t * α / 2 = α * (Real.pi - t) / 2 by ring]
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  linarith [mul_le_mul_of_nonneg_right h1 hsub.le, ht.1]

/-- Sine-ratio representation of `DiscreteFractional.delayedBoundaryB` in terms of $\pi - t$. -/
theorem delayedBoundaryB_eq_sin_div (α t : ℝ) :
    delayedBoundaryB α t =
      Real.sin ((1 - α / 2) * (Real.pi - t)) / Real.sin ((α / 2) * (Real.pi - t)) := by
  rw [delayedBoundaryB_apply,
    show α * Real.pi / 2 + t * (1 - α / 2) = Real.pi - (1 - α / 2) * (Real.pi - t) by ring,
    Real.sin_pi_sub, show α * Real.pi / 2 - t * α / 2 = (α / 2) * (Real.pi - t) by ring]

/-- Simplified single-fraction representation of `DiscreteFractional.delayedBoundaryA` for
$0 < \alpha \le 1$ and $t \in (0, \pi)$. -/
theorem delayedBoundaryA_eq_one_sub {α t : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    delayedBoundaryA α t =
      1 - (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
        (Real.sin t / Real.sin (α * (Real.pi - t) / 2)) := by
  have hsin : Real.sin (α * Real.pi / 2 - t * α / 2) ≠ 0 := (sin_delayedAngle_pos h0 h1 ht).ne'
  rw [delayedBoundaryA_apply]
  set φ : ℝ := α * Real.pi / 2 + t * (1 - α / 2)
  set ψ : ℝ := α * Real.pi / 2 - t * α / 2
  have hdiff : ψ - φ = -t := by dsimp [φ, ψ]; ring
  have hnum : Real.cos φ * Real.sin ψ - Real.sin φ * Real.cos ψ = -Real.sin t := by
    rw [← Real.sin_neg, ← hdiff, Real.sin_sub ψ φ]; ring
  have htrig : Real.cos φ - Real.sin φ * (Real.cos ψ / Real.sin ψ) =
      -(Real.sin t / Real.sin ψ) := by
    rw [show Real.cos φ - Real.sin φ * (Real.cos ψ / Real.sin ψ) =
      (Real.cos φ * Real.sin ψ - Real.sin φ * Real.cos ψ) / Real.sin ψ by field_simp [hsin],
      hnum, neg_div]
  rw [show α * (Real.pi - t) / 2 = ψ by dsimp [ψ]; ring, htrig]; ring

/-- Reflection invariance of `DiscreteFractional.delayedBoundaryB` under $t \mapsto 2\pi - t$. -/
theorem delayedBoundaryB_two_pi_sub (α t : ℝ) :
    delayedBoundaryB α (2 * Real.pi - t) = delayedBoundaryB α t := by
  rw [delayedBoundaryB_eq_sin_div, delayedBoundaryB_eq_sin_div,
    show (1 - α / 2) * (Real.pi - (2 * Real.pi - t)) = -((1 - α / 2) * (Real.pi - t)) by ring,
    show (α / 2) * (Real.pi - (2 * Real.pi - t)) = -((α / 2) * (Real.pi - t)) by ring,
    Real.sin_neg, Real.sin_neg, neg_div_neg_eq]

/-- Reflection invariance of `DiscreteFractional.delayedBoundaryA` under $t \mapsto 2\pi - t$. -/
theorem delayedBoundaryA_two_pi_sub (α t : ℝ) :
    delayedBoundaryA α (2 * Real.pi - t) = delayedBoundaryA α t := by
  rw [delayedBoundaryA_apply, delayedBoundaryA_apply]
  have hs : Real.sin ((2 * Real.pi - t) / 2) = Real.sin (t / 2) := by
    rw [show (2 * Real.pi - t) / 2 = Real.pi - t / 2 by ring, Real.sin_pi_sub]
  have hφ1 : α * Real.pi / 2 + (2 * Real.pi - t) * (1 - α / 2) =
      Real.pi + (1 - α / 2) * (Real.pi - t) := by ring
  have hφ2 : α * Real.pi / 2 + t * (1 - α / 2) =
      Real.pi - (1 - α / 2) * (Real.pi - t) := by ring
  have hcosφ : Real.cos (α * Real.pi / 2 + (2 * Real.pi - t) * (1 - α / 2)) =
      Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) := by
    rw [hφ1, hφ2, add_comm Real.pi, Real.cos_add_pi, Real.cos_pi_sub]
  have hsinφ : Real.sin (α * Real.pi / 2 + (2 * Real.pi - t) * (1 - α / 2)) =
      -Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) := by
    rw [hφ1, hφ2, add_comm Real.pi, Real.sin_add_pi, Real.sin_pi_sub]
  rw [hs, hcosφ, hsinφ,
    show α * Real.pi / 2 - (2 * Real.pi - t) * α / 2 = -(α * Real.pi / 2 - t * α / 2) by ring,
    Real.cos_neg, Real.sin_neg, div_neg]
  ring

/-- At integer order $\alpha = 1$, `DiscreteFractional.delayedBoundaryB 1 t = 1` for every
$t \in (0, \pi)$. -/
theorem delayedBoundaryB_one {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    delayedBoundaryB 1 t = 1 := by
  have hpos := sin_delayedAngle_pos zero_lt_one le_rfl ht
  rw [delayedBoundaryB_apply, show (1 : ℝ) * Real.pi / 2 + t * (1 - 1 / 2) =
    Real.pi - ((1 : ℝ) * Real.pi / 2 - t * 1 / 2) by ring, Real.sin_pi_sub, div_self hpos.ne']

/-- At integer order $\alpha = 1$,
`DiscreteFractional.delayedBoundaryA 1 t = 1 - 4 * Real.sin (t / 2) ^ 2` for $t \in (0, \pi)$. -/
theorem delayedBoundaryA_one {t : ℝ} (ht : t ∈ Set.Ioo 0 Real.pi) :
    delayedBoundaryA 1 t = 1 - 4 * Real.sin (t / 2) ^ 2 := by
  rw [delayedBoundaryA_eq_one_sub zero_lt_one le_rfl ht, Real.rpow_one, Real.rpow_one]
  have hcos : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  have hsin_t : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    conv_lhs => rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul]
  rw [show (1 : ℝ) * (Real.pi - t) / 2 = Real.pi / 2 - t / 2 by ring, Real.sin_pi_div_two_sub,
    hsin_t, mul_div_cancel_right₀ _ hcos.ne']; ring

end BoundaryCurve

/-! ### Monotonicity, Endpoint Limits, and Range of the Boundary Curve -/

section MonotonicityAndRange

/-- For $0 < \alpha < 1$ and $t \in (0, \pi)$, $1 < B_\alpha(t)$. -/
theorem one_lt_delayedBoundaryB {α t : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    1 < delayedBoundaryB α t := by
  rw [delayedBoundaryB_eq_sin_div]
  set u : ℝ := Real.pi - t
  have hu0 : 0 < u := sub_pos.mpr ht.2
  have huπ : u < Real.pi := by dsimp [u]; linarith [ht.1]
  have hden : 0 < Real.sin ((α / 2) * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  rw [one_lt_div hden, ← sub_pos, Real.sin_sub_sin]
  have hsin_pos : 0 < Real.sin (((1 - α / 2) * u - (α / 2) * u) / 2) := by
    rw [show ((1 - α / 2) * u - (α / 2) * u) / 2 = (1 - α) * u / 2 by ring]
    have h1α : 0 < 1 - α := sub_pos.mpr h1
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hcos_pos : 0 < Real.cos (((1 - α / 2) * u + (α / 2) * u) / 2) := by
    rw [show ((1 - α / 2) * u + (α / 2) * u) / 2 = u / 2 by ring]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

private lemma strictAntiOn_sin_mul_div_sin {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p ≤ 1) :
    StrictAntiOn (fun u ↦ Real.sin (p * u) / Real.sin (q * u)) (Set.Ioo 0 Real.pi) := by
  have hp0 : 0 < p := hq0.trans hqp
  let φ : ℝ → ℝ := fun x ↦
    q * Real.sin (p * x) * Real.cos (q * x) - p * Real.cos (p * x) * Real.sin (q * x)
  have hsq_pos : ∀ u ∈ Set.Ioo 0 Real.pi, 0 < Real.sin (q * u) := fun u hu ↦
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hq0 hu.1)
      (lt_of_lt_of_le (mul_lt_mul_of_pos_right hqp hu.1)
        (le_trans (mul_le_of_le_one_left hu.1.le hp1) hu.2.le))
  have hφ_deriv : ∀ x : ℝ,
      HasDerivAt φ ((p ^ 2 - q ^ 2) * Real.sin (p * x) * Real.sin (q * x)) x :=
    fun x ↦ by
      have hdp : HasDerivAt (fun y ↦ p * y) p x := by simpa using (hasDerivAt_id x).const_mul p
      have hdq : HasDerivAt (fun y ↦ q * y) q x := by simpa using (hasDerivAt_id x).const_mul q
      convert ((hdp.sin.const_mul q).mul hdq.cos).sub ((hdp.cos.const_mul p).mul hdq.sin) using 1
      ring
  have hφ_mono : StrictMonoOn φ (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (fun x _ ↦ (hφ_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx; rw [(hφ_deriv x).deriv]
    have hpq : 0 < p ^ 2 - q ^ 2 := by nlinarith
    have hsp_pos : 0 < Real.sin (p * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hp0 hx.1)
        (lt_of_le_of_lt (mul_le_of_le_one_left hx.1.le hp1) hx.2)
    have hsq := hsq_pos x hx
    positivity
  let g : ℝ → ℝ := fun u ↦ Real.sin (p * u) / Real.sin (q * u)
  have hg_deriv : ∀ u ∈ Set.Ioo 0 Real.pi,
      HasDerivAt g (-φ u / Real.sin (q * u) ^ 2) u := fun u hu ↦ by
    have hdp : HasDerivAt (fun y ↦ p * y) p u := by simpa using (hasDerivAt_id u).const_mul p
    have hdq : HasDerivAt (fun y ↦ q * y) q u := by simpa using (hasDerivAt_id u).const_mul q
    convert hdp.sin.div hdq.sin (hsq_pos u hu).ne' using 1; ring
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi)
    (fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt) fun u hu ↦ ?_
  rw [interior_Ioo] at hu; rw [(hg_deriv u hu).deriv]
  have hφu : 0 < φ u := by
    simpa [φ] using hφ_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu.1.le, hu.2.le⟩ hu.1
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hφu) (sq_pos_of_pos (hsq_pos u hu))

/-- Strict monotonicity of `DiscreteFractional.delayedBoundaryB` on $(0, \pi)$ for
$0 < \alpha < 1$. -/
theorem strictMonoOn_delayedBoundaryB {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    StrictMonoOn (delayedBoundaryB α) (Set.Ioo 0 Real.pi) := by
  have hanti := strictAntiOn_sin_mul_div_sin (p := 1 - α / 2) (q := α / 2)
    (by linarith) (by linarith) (by linarith)
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [delayedBoundaryB_eq_sin_div, delayedBoundaryB_eq_sin_div]
  exact hanti ⟨sub_pos.mpr ht₂.2, by linarith [ht₂.1]⟩
    ⟨sub_pos.mpr ht₁.2, by linarith [ht₁.1]⟩ (by linarith)

/-- Strict antitonicity of `DiscreteFractional.delayedBoundaryA` on $(0, \pi)$ for
$0 < \alpha \le 1$. -/
theorem strictAntiOn_delayedBoundaryA {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    StrictAntiOn (delayedBoundaryA α) (Set.Ioo 0 Real.pi) := by
  have hanti_ratio := strictAntiOn_sin_mul_div_sin (p := 1) (q := α / 2)
    (by linarith) (by linarith) le_rfl
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [delayedBoundaryA_eq_one_sub h0 h1 ht₁, delayedBoundaryA_eq_one_sub h0 h1 ht₂]
  have hsin1_pos : 0 < Real.sin (t₁ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht₁.1]) (by linarith [ht₁.2, Real.pi_pos])
  have hrpow_lt : (Real.sin (t₁ / 2)) ^ α < (Real.sin (t₂ / 2)) ^ α :=
    Real.rpow_lt_rpow hsin1_pos.le
      (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht₁.1, Real.pi_pos])
        (by linarith [ht₂.2]) (by linarith)) h0
  have hrat_eq : ∀ t : ℝ, Real.sin t / Real.sin (α * (Real.pi - t) / 2) =
      Real.sin (1 * (Real.pi - t)) / Real.sin ((α / 2) * (Real.pi - t)) := fun t ↦ by
    rw [one_mul, Real.sin_pi_sub, show α * (Real.pi - t) / 2 = (α / 2) * (Real.pi - t) by ring]
  have hrat_lt : Real.sin t₁ / Real.sin (α * (Real.pi - t₁) / 2) <
      Real.sin t₂ / Real.sin (α * (Real.pi - t₂) / 2) := by
    rw [hrat_eq t₁, hrat_eq t₂]
    exact hanti_ratio ⟨sub_pos.mpr ht₂.2, by linarith [ht₂.1]⟩
      ⟨sub_pos.mpr ht₁.2, by linarith [ht₁.1]⟩ (by linarith)
  have hrat1_pos : 0 < Real.sin t₁ / Real.sin (α * (Real.pi - t₁) / 2) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi ht₁.1 ht₁.2)
      (by rw [show α * (Real.pi - t₁) / 2 = α * Real.pi / 2 - t₁ * α / 2 by ring]
          exact sin_delayedAngle_pos h0 h1 ht₁)
  have hprod_lt := mul_lt_mul'' hrpow_lt hrat_lt (Real.rpow_pos_of_pos hsin1_pos α).le
    hrat1_pos.le
  linarith [mul_lt_mul_of_pos_left hprod_lt (Real.rpow_pos_of_pos zero_lt_two α)]

private lemma tendsto_sin_mul_div_sin_mul_zero {p q : ℝ} (hq : q ≠ 0) :
    Tendsto (fun u : ℝ ↦ Real.sin (p * u) / Real.sin (q * u)) (𝓝[>] 0) (𝓝 (p / q)) := by
  have hslope : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
  by_cases hp : p = 0
  · subst hp; simp only [zero_mul, Real.sin_zero, zero_div]; exact tendsto_const_nhds
  · have hmap : ∀ c : ℝ, c ≠ 0 → Tendsto (fun u : ℝ ↦ c * u) (𝓝[>] 0) (𝓝[≠] 0) :=
      fun c hc ↦ tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero c)).mono_left
          nhdsWithin_le_nhds)
        (Filter.Eventually.mono self_mem_nhdsWithin fun u (hu : 0 < u) ↦ mul_ne_zero hc hu.ne')
    have hcomb : Tendsto (fun u : ℝ ↦
        (Real.sin (p * u) / (p * u)) / (Real.sin (q * u) / (q * u)) * (p / q))
        (𝓝[>] 0) (𝓝 ((1 / 1) * (p / q))) :=
      ((hslope.comp (hmap p hp)).div (hslope.comp (hmap q hq)) one_ne_zero).mul tendsto_const_nhds
    rw [div_one, one_mul] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    field_simp [hu.ne', hp, hq]

/-- Right-hand limit $\lim_{t \to 0^+} B_\alpha(t) = 1$ for $0 < \alpha \le 1$. -/
theorem tendsto_delayedBoundaryB_nhdsWithin_zero {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    Tendsto (delayedBoundaryB α) (𝓝[>] 0) (𝓝 1) := by
  have hsin_pos : 0 < Real.sin (α * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc1 : Continuous fun t : ℝ ↦ Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) := by fun_prop
  have hc2 : Continuous fun t : ℝ ↦ Real.sin (α * Real.pi / 2 - t * α / 2) := by fun_prop
  have hcont : ContinuousAt (delayedBoundaryB α) 0 := by
    rw [delayedBoundaryB_def]
    exact hc1.continuousAt.div hc2.continuousAt (by simpa using hsin_pos.ne')
  have hval : delayedBoundaryB α 0 = 1 := by
    rw [delayedBoundaryB_apply]; simp [hsin_pos.ne']
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Left-hand limit $\lim_{t \to \pi^-} B_\alpha(t) = 2 / \alpha - 1$ for $0 < \alpha$. -/
theorem tendsto_delayedBoundaryB_nhdsWithin_pi {α : ℝ} (h0 : 0 < α) :
    Tendsto (delayedBoundaryB α) (𝓝[<] Real.pi) (𝓝 (2 / α - 1)) := by
  have hsub : Tendsto (fun t : ℝ ↦ Real.pi - t) (𝓝[<] Real.pi) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto' Real.pi 0 (sub_self _)).mono_left
        nhdsWithin_le_nhds)
      (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : t < Real.pi) ↦ sub_pos.mpr ht)
  have hrat := (tendsto_sin_mul_div_sin_mul_zero (p := 1 - α / 2) (q := α / 2)
    (by positivity)).comp hsub
  have hα : α ≠ 0 := h0.ne'
  rw [show (1 - α / 2) / (α / 2) = 2 / α - 1 by field_simp] at hrat
  exact hrat.congr fun t ↦ (delayedBoundaryB_eq_sin_div α t).symm

/-- Right-hand limit $\lim_{t \to 0^+} A_\alpha(t) = 1$ for $0 < \alpha \le 1$. -/
theorem tendsto_delayedBoundaryA_nhdsWithin_zero {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    Tendsto (delayedBoundaryA α) (𝓝[>] 0) (𝓝 1) := by
  have hsin_pos : 0 < Real.sin (α * Real.pi / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc0 : Continuous fun t : ℝ ↦ Real.sin (t / 2) := by fun_prop
  have hrpow : Tendsto (fun t : ℝ ↦ (Real.sin (t / 2)) ^ α) (𝓝 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ ↦ Real.sin (t / 2)) (𝓝 0) (𝓝 0) := by
      simpa using hc0.tendsto 0
    simpa [Function.comp_def, Real.zero_rpow h0.ne'] using
      (Real.continuousAt_rpow_const 0 α (Or.inr h0.le)).tendsto.comp hc
  have hc1 : Continuous fun t : ℝ ↦ Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) := by fun_prop
  have hc2 : Continuous fun t : ℝ ↦ Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) := by fun_prop
  have hc3 : Continuous fun t : ℝ ↦ Real.cos (α * Real.pi / 2 - t * α / 2) := by fun_prop
  have hc4 : Continuous fun t : ℝ ↦ Real.sin (α * Real.pi / 2 - t * α / 2) := by fun_prop
  have htrig : ContinuousAt (fun t : ℝ ↦
      Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) -
        Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) *
          (Real.cos (α * Real.pi / 2 - t * α / 2) /
            Real.sin (α * Real.pi / 2 - t * α / 2))) 0 :=
    hc1.continuousAt.sub (hc2.continuousAt.mul
      (hc3.continuousAt.div hc4.continuousAt (by simpa using hsin_pos.ne')))
  have hfull : Tendsto (delayedBoundaryA α) (𝓝 0) (𝓝 1) := by
    rw [delayedBoundaryA_def]
    simpa using ((tendsto_const_nhds.mul hrpow).mul htrig.tendsto).add tendsto_const_nhds
  exact hfull.mono_left nhdsWithin_le_nhds

/-- Left-hand limit $\lim_{t \to \pi^-} A_\alpha(t) = 1 - 2^{\alpha + 1} / \alpha$ for
$0 < \alpha \le 1$. -/
theorem tendsto_delayedBoundaryA_nhdsWithin_pi {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    Tendsto (delayedBoundaryA α) (𝓝[<] Real.pi) (𝓝 (1 - (2 : ℝ) ^ (α + 1) / α)) := by
  have hsub : Tendsto (fun t : ℝ ↦ Real.pi - t) (𝓝[<] Real.pi) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.sub continuous_id).tendsto' Real.pi 0 (sub_self _)).mono_left
        nhdsWithin_le_nhds)
      (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : t < Real.pi) ↦ sub_pos.mpr ht)
  have hrat := (tendsto_sin_mul_div_sin_mul_zero (p := 1) (q := α / 2) (by positivity)).comp hsub
  have hc0 : Continuous fun t : ℝ ↦ Real.sin (t / 2) := by fun_prop
  have hrpow : Tendsto (fun t : ℝ ↦ (Real.sin (t / 2)) ^ α) (𝓝[<] Real.pi) (𝓝 1) := by
    have hsin : Tendsto (fun t : ℝ ↦ Real.sin (t / 2)) (𝓝 Real.pi) (𝓝 1) := by
      simpa using hc0.tendsto Real.pi
    have hpow := (Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)).tendsto.comp hsin
    rw [Real.one_rpow] at hpow; exact hpow.mono_left nhdsWithin_le_nhds
  have hcomb : Tendsto (fun t : ℝ ↦
      1 - (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
        (Real.sin (1 * (Real.pi - t)) / Real.sin ((α / 2) * (Real.pi - t))))
      (𝓝[<] Real.pi) (𝓝 (1 - (2 : ℝ) ^ α * 1 * (1 / (α / 2)))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul hrpow).mul hrat)
  have hα : α ≠ 0 := h0.ne'
  rw [show 1 - (2 : ℝ) ^ α * 1 * (1 / (α / 2)) = 1 - (2 : ℝ) ^ (α + 1) / α by
    rw [Real.rpow_add_one two_ne_zero α]; field_simp] at hcomb
  have hmem : Set.Ioo 0 Real.pi ∈ 𝓝[<] Real.pi := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT Real.pi_pos]; exact self_mem_nhdsWithin
  refine hcomb.congr' ?_
  filter_upwards [hmem] with t ht
  rw [delayedBoundaryA_eq_one_sub h0 h1 ht, one_mul, Real.sin_pi_sub,
    show α * (Real.pi - t) / 2 = (α / 2) * (Real.pi - t) by ring]

private lemma continuousOn_delayedBoundaryB {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    ContinuousOn (delayedBoundaryB α) (Set.Ioo 0 Real.pi) := by
  have hc1 : Continuous fun t : ℝ ↦ Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) := by fun_prop
  have hc2 : Continuous fun t : ℝ ↦ Real.sin (α * Real.pi / 2 - t * α / 2) := by fun_prop
  rw [delayedBoundaryB_def]
  exact hc1.continuousOn.div hc2.continuousOn fun t ht ↦ (sin_delayedAngle_pos h0 h1 ht).ne'

private lemma continuousOn_delayedBoundaryA {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    ContinuousOn (delayedBoundaryA α) (Set.Ioo 0 Real.pi) := by
  have hc0 : Continuous fun t : ℝ ↦ Real.sin (t / 2) := by fun_prop
  have hc1 : Continuous fun t : ℝ ↦ Real.sin (α * (Real.pi - t) / 2) := by fun_prop
  refine ContinuousOn.congr ?_ fun t ht ↦ delayedBoundaryA_eq_one_sub h0 h1 ht
  refine continuousOn_const.sub ((continuousOn_const.mul ?_).mul
    (Real.continuous_sin.continuousOn.div hc1.continuousOn fun t ht ↦ ?_))
  · intro t ht
    have hs : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    exact ((Real.continuousAt_rpow_const _ α (Or.inl hs.ne')).comp_of_eq
      hc0.continuousAt rfl).continuousWithinAt
  · rw [show α * (Real.pi - t) / 2 = α * Real.pi / 2 - t * α / 2 by ring]
    exact (sin_delayedAngle_pos h0 h1 ht).ne'

/-- For $0 < \alpha < 1$, the image of $(0, \pi)$ under `DiscreteFractional.delayedBoundaryB α`
is $(1, 2 / \alpha - 1)$. -/
theorem image_delayedBoundaryB_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    delayedBoundaryB α '' Set.Ioo 0 Real.pi = Set.Ioo 1 (2 / α - 1) := by
  have hmono := strictMonoOn_delayedBoundaryB h0 h1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨one_lt_delayedBoundaryB h0 h1 ht, ?_⟩
    set t' : ℝ := (t + Real.pi) / 2
    have ht' : t' ∈ Set.Ioo 0 Real.pi :=
      ⟨by dsimp [t']; linarith [ht.1, Real.pi_pos], by dsimp [t']; linarith [ht.2]⟩
    have hmem : Set.Ioo t' Real.pi ∈ 𝓝[<] Real.pi := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT ht'.2]; exact self_mem_nhdsWithin
    have hle' : delayedBoundaryB α t' ≤ 2 / α - 1 :=
      ge_of_tendsto (tendsto_delayedBoundaryB_nhdsWithin_pi h0)
        (Filter.Eventually.mono hmem fun u hu ↦ (hmono ht' ⟨ht'.1.trans hu.1, hu.2⟩ hu.1).le)
    exact lt_of_lt_of_le (hmono ht ht' (by dsimp [t']; linarith [ht.2])) hle'
  · have hl₁ : (𝓝[>] (0 : ℝ)) ≤ 𝓟 (Set.Ioo 0 Real.pi) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT Real.pi_pos]; exact inf_le_right
    have hl₂ : (𝓝[<] Real.pi) ≤ 𝓟 (Set.Ioo 0 Real.pi) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT Real.pi_pos]; exact inf_le_right
    exact isPreconnected_Ioo.intermediate_value_Ioo hl₁ hl₂
      (continuousOn_delayedBoundaryB h0 h1.le)
      (tendsto_delayedBoundaryB_nhdsWithin_zero h0 h1.le)
      (tendsto_delayedBoundaryB_nhdsWithin_pi h0)

/-- For $0 < \alpha < 1$, `DiscreteFractional.delayedBoundaryB α` restricts to a bijection from
$(0, \pi)$ onto $(1, 2 / \alpha - 1)$. -/
theorem bijOn_delayedBoundaryB {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Set.BijOn (delayedBoundaryB α) (Set.Ioo 0 Real.pi) (Set.Ioo 1 (2 / α - 1)) :=
  image_delayedBoundaryB_Ioo h0 h1 ▸ (strictMonoOn_delayedBoundaryB h0 h1).injOn.bijOn_image

/-- For $0 < \alpha \le 1$ and $t \in (0, \pi)$, the lower line $1 - 2^\alpha(1 + B_\alpha(t))$
lies strictly below the parametric boundary value $A_\alpha(t)$. -/
theorem lower_lt_delayedBoundaryA {α t : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    1 - (2 : ℝ) ^ α * (1 + delayedBoundaryB α t) < delayedBoundaryA α t := by
  set ψ : ℝ := α * (Real.pi - t) / 2
  have hψ_eq : α * Real.pi / 2 - t * α / 2 = ψ := by dsimp [ψ]; ring
  have hsinψ : 0 < Real.sin ψ := by rw [← hψ_eq]; exact sin_delayedAngle_pos h0 h1 ht
  rw [delayedBoundaryA_eq_one_sub h0 h1 ht, delayedBoundaryB_apply, hψ_eq,
    show α * Real.pi / 2 + t * (1 - α / 2) = t + ψ by dsimp [ψ]; ring, one_add_div hsinψ.ne']
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
  suffices hnum : (Real.sin (t / 2)) ^ α * Real.sin t < Real.sin ψ + Real.sin (t + ψ) by
    have hdiv : (Real.sin (t / 2)) ^ α * (Real.sin t / Real.sin ψ) <
        (Real.sin ψ + Real.sin (t + ψ)) / Real.sin ψ := by
      rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hnum hsinψ
    linarith [mul_lt_mul_of_pos_left hdiv h2pos]
  have hsum : Real.sin ψ + Real.sin (t + ψ) =
      2 * Real.cos (t / 2) * Real.sin (t / 2 + ψ) := by
    rw [add_comm (Real.sin ψ), Real.sin_add_sin, show (t + ψ + ψ) / 2 = t / 2 + ψ by ring,
      show (t + ψ - ψ) / 2 = t / 2 by ring]; ring
  have hsin_half : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  have hcos_half : 0 < Real.cos (t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  have hsin_t : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
    conv_lhs => rw [show t = 2 * (t / 2) by ring]; exact Real.sin_two_mul (t / 2)
  have hlhs : (Real.sin (t / 2)) ^ α * Real.sin t =
      2 * Real.cos (t / 2) * (Real.sin (t / 2)) ^ (1 + α) := by
    rw [hsin_t, add_comm 1 α, Real.rpow_add_one hsin_half.ne']; ring
  rw [hlhs, hsum]
  have hsub : 0 < Real.pi - t := sub_pos.mpr ht.2
  have hψ_pos : 0 < ψ := by dsimp [ψ]; positivity
  have hang_le : t / 2 + ψ ≤ Real.pi / 2 := by
    have hle := mul_le_mul_of_nonneg_right h1 hsub.le
    dsimp [ψ]; linarith
  have hsin_lt_one : Real.sin (t / 2) < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.1, Real.pi_pos]) le_rfl
      (by linarith [ht.2])
  have hrpow_lt : (Real.sin (t / 2)) ^ (1 + α) < Real.sin (t / 2) := by
    conv_rhs => rw [← Real.rpow_one (Real.sin (t / 2))]
    exact Real.rpow_lt_rpow_of_exponent_gt hsin_half hsin_lt_one (by linarith)
  have hsin_lt : Real.sin (t / 2) < Real.sin (t / 2 + ψ) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [ht.1, Real.pi_pos]) hang_le (by linarith)
  exact mul_lt_mul_of_pos_left (hrpow_lt.trans hsin_lt) (by positivity)

/-- For $0 < \alpha \le 1$ and $t \in (0, \pi)$, $A_\alpha(t) < 1$. -/
theorem delayedBoundaryA_lt_one {α t : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    delayedBoundaryA α t < 1 := by
  rw [delayedBoundaryA_eq_one_sub h0 h1 ht]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
  have hs_half : 0 < (Real.sin (t / 2)) ^ α :=
    Real.rpow_pos_of_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])) α
  have hs_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hs_den : 0 < Real.sin (α * (Real.pi - t) / 2) := by
    rw [show α * (Real.pi - t) / 2 = α * Real.pi / 2 - t * α / 2 by ring]
    exact sin_delayedAngle_pos h0 h1 ht
  linarith [show 0 < (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
    (Real.sin t / Real.sin (α * (Real.pi - t) / 2)) by positivity]

end MonotonicityAndRange

/-! ### Delayed Characteristic Symbol, Stability Region, and Disk Zero-Freeness -/

section StabilityRegion

/-- Characteristic symbol $(1 - b z)(1 - z)^\alpha - (a - 1) z$ of a scalar linear discrete
fractional Volterra equation of order $\alpha$ with instantaneous multiplier $a$ and one-step
delay coefficient $b$. -/
noncomputable def delayedCharSymbol (α a b : ℝ) (z : ℂ) : ℂ :=
  (1 - (b : ℂ) * z) * (1 - z) ^ (α : ℂ) - ((a - 1 : ℝ) : ℂ) * z

/-- Definitional unfolding of `DiscreteFractional.delayedCharSymbol`. -/
theorem delayedCharSymbol_def (α a b : ℝ) :
    delayedCharSymbol α a b = fun z ↦
      (1 - (b : ℂ) * z) * (1 - z) ^ (α : ℂ) - ((a - 1 : ℝ) : ℂ) * z := rfl

@[simp, grind =]
theorem delayedCharSymbol_apply (α a b : ℝ) (z : ℂ) :
    delayedCharSymbol α a b z =
      (1 - (b : ℂ) * z) * (1 - z) ^ (α : ℂ) - ((a - 1 : ℝ) : ℂ) * z := rfl

/-- At vanishing delay $b = 0$, `DiscreteFractional.delayedCharSymbol` reduces to the undelayed
characteristic symbol $(1 - z)^\alpha - (a - 1) z$. -/
theorem delayedCharSymbol_zero_right (α a : ℝ) (z : ℂ) :
    delayedCharSymbol α a 0 z = (1 - z) ^ (α : ℂ) - ((a - 1 : ℝ) : ℂ) * z := by
  simp [delayedCharSymbol_apply]

/-- At the origin $z = 0$, `DiscreteFractional.delayedCharSymbol α a b 0 = 1`. -/
theorem delayedCharSymbol_at_zero (α a b : ℝ) :
    delayedCharSymbol α a b 0 = 1 := by
  simp [delayedCharSymbol_apply]

/-- Two-parameter asymptotic stability region in the $(b, a)$-plane for a delayed scalar linear
discrete fractional equation of order $\alpha$. -/
def delayedStabilityRegion (α : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 - (2 : ℝ) ^ α * (1 + p.1) < p.2 ∧
    ((p.1 < 1 ∧ p.2 < 1) ∨
      (α < 1 ∧ ((p.1 = 1 ∧ p.2 < 1) ∨
        ∃ t ∈ Set.Ioo 0 Real.pi,
          delayedBoundaryB α t = p.1 ∧ p.2 < delayedBoundaryA α t)))}

/-- Definitional unfolding of `DiscreteFractional.delayedStabilityRegion`. -/
theorem delayedStabilityRegion_def (α : ℝ) :
    delayedStabilityRegion α =
      {p | 1 - (2 : ℝ) ^ α * (1 + p.1) < p.2 ∧
        ((p.1 < 1 ∧ p.2 < 1) ∨
          (α < 1 ∧ ((p.1 = 1 ∧ p.2 < 1) ∨
            ∃ t ∈ Set.Ioo 0 Real.pi,
              delayedBoundaryB α t = p.1 ∧ p.2 < delayedBoundaryA α t)))} := rfl

@[simp, grind =]
theorem mem_delayedStabilityRegion_iff {α : ℝ} {p : ℝ × ℝ} :
    p ∈ delayedStabilityRegion α ↔
      1 - (2 : ℝ) ^ α * (1 + p.1) < p.2 ∧
        ((p.1 < 1 ∧ p.2 < 1) ∨
          (α < 1 ∧ ((p.1 = 1 ∧ p.2 < 1) ∨
            ∃ t ∈ Set.Ioo 0 Real.pi,
              delayedBoundaryB α t = p.1 ∧ p.2 < delayedBoundaryA α t))) := Iff.rfl

/-- Slice of `DiscreteFractional.delayedStabilityRegion` along $b = 0$ for $0 < \alpha$. -/
theorem zero_left_mem_delayedStabilityRegion_iff {α a : ℝ} (h0 : 0 < α) :
    (0, a) ∈ delayedStabilityRegion α ↔ 1 - (2 : ℝ) ^ α < a ∧ a < 1 := by
  rw [mem_delayedStabilityRegion_iff]; simp only [add_zero, mul_one]
  refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨hlo, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨hlo, Or.inl ⟨zero_lt_one, hhi⟩⟩⟩
  rcases hhi with ⟨_, ha1⟩ | ⟨hα1, ⟨h01, _⟩ | ⟨t, ht, hBt, _⟩⟩
  · exact ha1
  · norm_num at h01
  · linarith [one_lt_delayedBoundaryB h0 hα1 ht]

/-- Explicit triangular characterization of `DiscreteFractional.delayedStabilityRegion 1`. -/
theorem mem_delayedStabilityRegion_one_iff {b a : ℝ} :
    (b, a) ∈ delayedStabilityRegion 1 ↔ -1 - 2 * b < a ∧ b < 1 ∧ a < 1 := by
  rw [mem_delayedStabilityRegion_iff]
  simp only [Real.rpow_one, lt_irrefl (1 : ℝ), false_and, or_false]
  exact ⟨fun ⟨hlo, hb, ha⟩ ↦ ⟨by linarith, hb, ha⟩, fun ⟨hlo, hb, ha⟩ ↦ ⟨by linarith, hb, ha⟩⟩

private noncomputable def delayedUpperCap (α b : ℝ) : ℝ :=
  if b ≤ 1 then 1 else delayedBoundaryA α (Function.invFunOn (delayedBoundaryB α)
    (Set.Ioo 0 Real.pi) b)

private lemma mem_delayedStabilityRegion_iff_cap {α b a : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (b, a) ∈ delayedStabilityRegion α ↔
      b < 2 / α - 1 ∧ 1 - (2 : ℝ) ^ α * (1 + b) < a ∧ a < delayedUpperCap α b := by
  have hbij := bijOn_delayedBoundaryB h0 h1
  have hinv := hbij.invOn_invFunOn
  have hgt1 : 1 < 2 / α - 1 := by rw [lt_sub_iff_add_lt, lt_div_iff₀ h0]; linarith
  rw [mem_delayedStabilityRegion_iff]
  constructor
  · rintro ⟨hlo, ⟨hb1, ha1⟩ | ⟨_, ⟨rfl, ha1⟩ | ⟨t, ht, rfl, haA⟩⟩⟩
    · exact ⟨hb1.trans hgt1, hlo, by simpa [delayedUpperCap, hb1.le] using ha1⟩
    · exact ⟨hgt1, hlo, by simpa [delayedUpperCap] using ha1⟩
    · have hBt_mem : delayedBoundaryB α t ∈ Set.Ioo 1 (2 / α - 1) := hbij.mapsTo ht
      refine ⟨hBt_mem.2, hlo, ?_⟩
      simp only [delayedUpperCap, not_le.mpr hBt_mem.1, ↓reduceIte]; rwa [hinv.1 ht]
  · rintro ⟨hb_hi, hlo, ha_hi⟩
    refine ⟨hlo, ?_⟩
    rcases lt_trichotomy b 1 with hb1 | rfl | hb1
    · simp only [delayedUpperCap, hb1.le, ↓reduceIte] at ha_hi; exact Or.inl ⟨hb1, ha_hi⟩
    · simp only [delayedUpperCap, le_refl, ↓reduceIte] at ha_hi
      exact Or.inr ⟨h1, Or.inl ⟨rfl, ha_hi⟩⟩
    · simp only [delayedUpperCap, not_le.mpr hb1, ↓reduceIte] at ha_hi
      exact Or.inr ⟨h1, Or.inr ⟨Function.invFunOn (delayedBoundaryB α) (Set.Ioo 0 Real.pi) b,
        hbij.surjOn.mapsTo_invFunOn ⟨hb1, hb_hi⟩, hinv.2 ⟨hb1, hb_hi⟩, ha_hi⟩⟩

private lemma continuousOn_delayedUpperCap {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ContinuousOn (delayedUpperCap α) (Set.Iio (2 / α - 1)) := by
  have hbij := bijOn_delayedBoundaryB h0 h1
  have hinv := hbij.invOn_invFunOn
  have hmono := strictMonoOn_delayedBoundaryB h0 h1
  let τ : ℝ → ℝ := Function.invFunOn (delayedBoundaryB α) (Set.Ioo 0 Real.pi)
  have hgt1 : 1 < 2 / α - 1 := by rw [lt_sub_iff_add_lt, lt_div_iff₀ h0]; linarith
  have hτ_mono : StrictMonoOn τ (Set.Ioo 1 (2 / α - 1)) := fun b₁ hb₁ b₂ hb₂ hlt ↦ by
    have ht₁ := hbij.surjOn.mapsTo_invFunOn hb₁
    have ht₂ := hbij.surjOn.mapsTo_invFunOn hb₂
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have := congrArg (delayedBoundaryB α) heq
      rw [hinv.2 hb₁, hinv.2 hb₂] at this; linarith
    · have := hmono ht₂ ht₁ hgt
      rw [hinv.2 hb₁, hinv.2 hb₂] at this; linarith
  have hτ_img : τ '' Set.Ioo 1 (2 / α - 1) = Set.Ioo 0 Real.pi :=
    (hbij.symm hinv.symm).image_eq
  have hτ_cont : ContinuousOn τ (Set.Ioo 1 (2 / α - 1)) := fun b₀ hb₀ ↦ by
    have ht₀ : τ b₀ ∈ Set.Ioo 0 Real.pi := hbij.surjOn.mapsTo_invFunOn hb₀
    refine (hτ_mono.continuousAt_of_image_mem_nhds (Ioo_mem_nhds hb₀.1 hb₀.2)
      ?_).continuousWithinAt
    rw [hτ_img]
    exact Ioo_mem_nhds ht₀.1 ht₀.2
  have hτ_one : Tendsto τ (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [Metric.tendsto_nhds]; intro ε hε
      set t₂ : ℝ := min (ε / 2) (Real.pi / 2)
      have ht₂ : t₂ ∈ Set.Ioo 0 Real.pi := ⟨lt_min (half_pos hε) (half_pos Real.pi_pos),
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)⟩
      have hBt₂ : 1 < delayedBoundaryB α t₂ := one_lt_delayedBoundaryB h0 h1 ht₂
      have hmem : Set.Ioo 1 (delayedBoundaryB α t₂) ∈ 𝓝[>] (1 : ℝ) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hBt₂]; exact self_mem_nhdsWithin
      refine Filter.Eventually.mono hmem fun b hb ↦ ?_
      have hb_mem : b ∈ Set.Ioo 1 (2 / α - 1) := ⟨hb.1, hb.2.trans (hbij.mapsTo ht₂).2⟩
      have hτb : τ b ∈ Set.Ioo 0 Real.pi := hbij.surjOn.mapsTo_invFunOn hb_mem
      have hlt2 : τ b < t₂ := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · linarith [congrArg (delayedBoundaryB α) heq, hinv.2 hb_mem, hb.2]
        · linarith [hmono ht₂ hτb hlt, hinv.2 hb_mem, hb.2]
      rw [Real.dist_eq, sub_zero, abs_of_pos hτb.1]
      exact hlt2.trans (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
    · have hmem : Set.Ioo 1 (2 / α - 1) ∈ 𝓝[>] (1 : ℝ) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hgt1]; exact self_mem_nhdsWithin
      exact Filter.Eventually.mono hmem fun b hb ↦ (hbij.surjOn.mapsTo_invFunOn hb).1
  intro b hb; rw [Set.mem_Iio] at hb; refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy b 1 with hb1 | rfl | hb1
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) b).congr ?_
    filter_upwards [Iio_mem_nhds hb1] with x hx; simp [delayedUpperCap, le_of_lt hx]
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, show delayedUpperCap α 1 = 1 by simp [delayedUpperCap]]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < 1)
      simp [delayedUpperCap, hx.le]
    · rw [ContinuousWithinAt, show delayedUpperCap α 1 = 1 by simp [delayedUpperCap]]
      refine ((tendsto_delayedBoundaryA_nhdsWithin_zero h0 h1.le).comp hτ_one).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
      simp [delayedUpperCap, not_le.mpr hx, τ]
  · have hb_mem : b ∈ Set.Ioo 1 (2 / α - 1) := ⟨hb1, hb⟩
    have hcomp : ContinuousWithinAt (fun x ↦ delayedBoundaryA α (τ x))
        (Set.Ioo 1 (2 / α - 1)) b :=
      (continuousOn_delayedBoundaryA h0 h1.le (τ b)
        (hbij.surjOn.mapsTo_invFunOn hb_mem)).comp (hτ_cont b hb_mem)
        fun x hx ↦ hbij.surjOn.mapsTo_invFunOn hx
    refine (hcomp.continuousAt (Ioo_mem_nhds hb1 hb)).congr ?_
    filter_upwards [Ioo_mem_nhds hb1 hb] with x hx
    simp [delayedUpperCap, not_le.mpr hx.1, τ]

/-- Openness of `DiscreteFractional.delayedStabilityRegion α` in $\mathbb{R}^2$ for
$0 < \alpha \le 1$. -/
theorem isOpen_delayedStabilityRegion {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    IsOpen (delayedStabilityRegion α) := by
  rcases lt_or_eq_of_le h1 with hlt | rfl
  · rw [isOpen_iff_mem_nhds]
    rintro ⟨b, a⟩ hmem
    rw [mem_delayedStabilityRegion_iff_cap h0 hlt] at hmem
    obtain ⟨hb, hlo, hhi⟩ := hmem
    have hcL : Continuous fun p : ℝ × ℝ ↦ 1 - (2 : ℝ) ^ α * (1 + p.1) := by fun_prop
    have hcR : ContinuousAt (fun p : ℝ × ℝ ↦ delayedUpperCap α p.1) (b, a) :=
      ContinuousAt.comp (g := delayedUpperCap α) (f := Prod.fst)
        ((continuousOn_delayedUpperCap h0 hlt b hb).continuousAt (isOpen_Iio.mem_nhds hb))
        continuous_fst.continuousAt
    have hmem1 : {p : ℝ × ℝ | p.1 < 2 / α - 1} ∈ 𝓝 (b, a) :=
      (isOpen_Iio.preimage continuous_fst).mem_nhds hb
    filter_upwards [hmem1, hcL.continuousAt.eventually_lt continuous_snd.continuousAt hlo,
      continuous_snd.continuousAt.eventually_lt hcR hhi] with ⟨b', a'⟩ hp1 hp2 hp3
    exact (mem_delayedStabilityRegion_iff_cap h0 hlt).mpr ⟨hp1, hp2, hp3⟩
  · have heq : delayedStabilityRegion 1 =
        {p : ℝ × ℝ | -1 - 2 * p.1 < p.2} ∩
          ({p : ℝ × ℝ | p.1 < 1} ∩ {p : ℝ × ℝ | p.2 < 1}) := by
      ext ⟨b, a⟩; exact mem_delayedStabilityRegion_one_iff
    rw [heq]
    exact (isOpen_lt (by fun_prop) continuous_snd).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_snd continuous_const))

/-- Connectedness of `DiscreteFractional.delayedStabilityRegion α` for $0 < \alpha \le 1$. -/
theorem isConnected_delayedStabilityRegion {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    IsConnected (delayedStabilityRegion α) := by
  rcases lt_or_eq_of_le h1 with hlt | rfl
  · have hbij := bijOn_delayedBoundaryB h0 hlt
    have hinv := hbij.invOn_invFunOn
    have hgap : ∀ b ∈ Set.Ioo (-1 : ℝ) (2 / α - 1),
        1 - (2 : ℝ) ^ α * (1 + b) < delayedUpperCap α b := fun b hb ↦ by
      by_cases hb1 : b ≤ 1
      · simp only [delayedUpperCap, hb1, ↓reduceIte]
        linarith [mul_pos (Real.rpow_pos_of_pos zero_lt_two α) (by linarith [hb.1] : 0 < 1 + b)]
      · push Not at hb1
        have hb_mem : b ∈ Set.Ioo 1 (2 / α - 1) := ⟨hb1, hb.2⟩
        simp only [delayedUpperCap, not_le.mpr hb1, ↓reduceIte]
        have hlow := lower_lt_delayedBoundaryA h0 hlt.le (hbij.surjOn.mapsTo_invFunOn hb_mem)
        rwa [hinv.2 hb_mem] at hlow
    let D : Set (ℝ × ℝ) := Set.Ioo (-1 : ℝ) (2 / α - 1) ×ˢ Set.Ioo (0 : ℝ) 1
    let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦
      (q.1, (1 - q.2) * (1 - (2 : ℝ) ^ α * (1 + q.1)) + q.2 * delayedUpperCap α q.1)
    have hgt1 : 1 < 2 / α - 1 := by rw [lt_sub_iff_add_lt, lt_div_iff₀ h0]; linarith
    have hD_conn : IsConnected D :=
      ⟨⟨(0, 1 / 2), ⟨by norm_num, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩,
        ((convex_Ioo (-1) (2 / α - 1)).prod (convex_Ioo 0 1)).isPreconnected⟩
    have hL : Continuous fun q : ℝ × ℝ ↦ 1 - (2 : ℝ) ^ α * (1 + q.1) := by fun_prop
    have hU : ContinuousOn (fun q : ℝ × ℝ ↦ delayedUpperCap α q.1) D :=
      (continuousOn_delayedUpperCap h0 hlt).comp continuous_fst.continuousOn fun _ hq ↦ hq.1.2
    have hΦ_cont : ContinuousOn Φ D :=
      continuous_fst.continuousOn.prodMk
        ((((continuous_const.sub continuous_snd).continuousOn).mul hL.continuousOn).add
          (continuous_snd.continuousOn.mul hU))
    have himg : Φ '' D = delayedStabilityRegion α := by
      ext ⟨b, a⟩; rw [mem_delayedStabilityRegion_iff_cap h0 hlt]
      constructor
      · rintro ⟨⟨b', s⟩, ⟨hb', hs⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        have hg := hgap b' hb'
        exact ⟨hb'.2, by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
      · rintro ⟨hb_hi, hlo, hhi⟩
        have hb_lo : -1 < b := by
          by_cases hb1 : b ≤ 1
          · simp only [delayedUpperCap, hb1, ↓reduceIte] at hhi
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
            linarith [pos_of_mul_pos_right (by linarith : 0 < (2 : ℝ) ^ α * (1 + b)) h2pos.le]
          · linarith
        set L : ℝ := 1 - (2 : ℝ) ^ α * (1 + b)
        set U : ℝ := delayedUpperCap α b
        have hLU : 0 < U - L := sub_pos.mpr (hlo.trans hhi)
        refine ⟨(b, (a - L) / (U - L)), ⟨⟨hb_lo, hb_hi⟩, div_pos (sub_pos.mpr hlo) hLU,
          (div_lt_one hLU).mpr (by linarith)⟩, ?_⟩
        change (b, (1 - (a - L) / (U - L)) * L + (a - L) / (U - L) * U) = (b, a)
        ext
        · rfl
        · have hne : U - L ≠ 0 := hLU.ne'
          field_simp; ring
    rw [← himg]; exact hD_conn.image Φ hΦ_cont
  · refine ⟨⟨(0, 0), mem_delayedStabilityRegion_one_iff.mpr ⟨by norm_num, zero_lt_one,
        zero_lt_one⟩⟩, ?_⟩
    have hconv : Convex ℝ (delayedStabilityRegion 1) := by
      rintro ⟨b₁, a₁⟩ h₁ ⟨b₂, a₂⟩ h₂ u v hu hv huv
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      rw [mem_delayedStabilityRegion_one_iff] at h₁ h₂ ⊢
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        subst hv1; exact ⟨by linarith, by linarith, by linarith⟩
      · exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    exact hconv.isPreconnected

/-- At $z = 1$ and $0 < \alpha$, `DiscreteFractional.delayedCharSymbol α a b 1 = 0` holds if and
only if $a = 1$. -/
theorem delayedCharSymbol_at_one_eq_zero_iff {α a b : ℝ} (h0 : 0 < α) :
    delayedCharSymbol α a b 1 = 0 ↔ a = 1 := by
  rw [delayedCharSymbol_apply, sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr h0.ne'),
    mul_zero, zero_sub, mul_one, neg_eq_zero, Complex.ofReal_eq_zero, sub_eq_zero]

/-- At $z = -1$, `DiscreteFractional.delayedCharSymbol α a b (-1) = 0` holds if and only if
$a = 1 - 2^\alpha(1 + b)$. -/
theorem delayedCharSymbol_at_neg_one_eq_zero_iff {α a b : ℝ} :
    delayedCharSymbol α a b (-1) = 0 ↔ a = 1 - (2 : ℝ) ^ α * (1 + b) := by
  have h2c : (1 : ℂ) - (-1 : ℂ) = ↑(2 : ℝ) := by push_cast; ring
  rw [delayedCharSymbol_apply, h2c,
    show (1 : ℂ) - (b : ℂ) * (-1 : ℂ) = ((1 + b : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow zero_le_two, sub_eq_add_neg,
    show -(((a - 1 : ℝ) : ℂ) * (-1 : ℂ)) = ((a - 1 : ℝ) : ℂ) by ring,
    ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_eq_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma exp_mul_I_delayedCharSymbol_eq {α a b t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    Complex.exp ((t : ℂ) * Complex.I) *
        delayedCharSymbol α a b (Complex.exp (-(t : ℂ) * Complex.I)) =
      (((2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
          (Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) -
            b * Real.cos (α * Real.pi / 2 - t * α / 2)) - (a - 1) : ℝ) : ℂ) +
        (((2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
          (Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) -
            b * Real.sin (α * Real.pi / 2 - t * α / 2)) : ℝ) : ℂ) * Complex.I := by
  set r : ℝ := 2 * Real.sin (t / 2)
  have hsin_half : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hr : 0 < r := by dsimp [r]; positivity
  set θ : ℝ := (Real.pi - t) / 2
  have hθ_lo : -Real.pi < θ := by dsimp [θ]; linarith [ht.2, Real.pi_pos]
  have hθ_hi : θ ≤ Real.pi := by dsimp [θ]; linarith [ht.1, Real.pi_pos]
  have h1z : (1 : ℂ) - Complex.exp (-(t : ℂ) * Complex.I) =
      Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr,
      show -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hcos_t : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        conv_lhs => rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul']
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      rw [show θ = Real.pi / 2 - t / 2 by dsimp [θ]; ring, Real.cos_pi_div_two_sub, hcos_t]
      dsimp [r]; ring
    · simp only [Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
        zero_sub, neg_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      conv_lhs => rw [show t = 2 * (t / 2) by ring, Real.sin_two_mul]
      rw [show θ = Real.pi / 2 - t / 2 by dsimp [θ]; ring, Real.sin_pi_div_two_sub]
  have hcpow : ((1 : ℂ) - Complex.exp (-(t : ℂ) * Complex.I)) ^ (α : ℂ) =
      (((2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α : ℝ) : ℂ) *
        Complex.exp (((α * Real.pi / 2 - t * α / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [h1z, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simpa using hθ_lo) (by simpa using hθ_hi)]
    have hexp_split : Complex.exp (((Real.log r : ℂ) + (θ : ℂ) * Complex.I) * (α : ℂ)) =
        Complex.exp (((Real.log r * α : ℝ) : ℂ)) *
          Complex.exp (((α * Real.pi / 2 - t * α / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; ring
    rw [hexp_split, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr,
      Real.mul_rpow zero_le_two hsin_half.le]
  rw [delayedCharSymbol_apply, hcpow]
  have hexp0 : (t : ℂ) * Complex.I + -(t : ℂ) * Complex.I = 0 := by ring
  have hexp1 : Complex.exp ((t : ℂ) * Complex.I) *
      (1 - (b : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) =
      Complex.exp ((t : ℂ) * Complex.I) - (b : ℂ) := by
    rw [mul_sub, mul_one, mul_left_comm, ← Complex.exp_add, hexp0, Complex.exp_zero, mul_one]
  have hexp2 : Complex.exp ((t : ℂ) * Complex.I) *
      (((a - 1 : ℝ) : ℂ) * Complex.exp (-(t : ℂ) * Complex.I)) = ((a - 1 : ℝ) : ℂ) := by
    rw [mul_left_comm, ← Complex.exp_add, hexp0, Complex.exp_zero, mul_one]
  rw [mul_sub, ← mul_assoc, hexp1, hexp2]
  set c : ℝ := (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α
  set ψ : ℝ := α * Real.pi / 2 - t * α / 2
  set φ : ℝ := α * Real.pi / 2 + t * (1 - α / 2)
  have hprod : (Complex.exp ((t : ℂ) * Complex.I) - (b : ℂ)) *
      ((c : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) =
      (c : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) -
        (b : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by
    have htψ : (t : ℂ) * Complex.I + (ψ : ℂ) * Complex.I = (φ : ℂ) * Complex.I := by
      dsimp [φ, ψ]; push_cast; ring
    calc (Complex.exp ((t : ℂ) * Complex.I) - (b : ℂ)) *
          ((c : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))
        = (c : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * Complex.exp ((ψ : ℂ) * Complex.I) -
            (b : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by ring
      _ = (c : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) -
            (b : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I)) := by rw [← Complex.exp_add, htψ]
  have heuler : ∀ x : ℝ,
      Complex.exp ((x : ℂ) * Complex.I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I :=
    fun x ↦ by rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hprod, heuler φ, heuler ψ]; push_cast; ring

private lemma sin_delayedAngle_ne_zero_of_ne_pi {α t : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) (hne : t ≠ Real.pi) :
    Real.sin (α * Real.pi / 2 - t * α / 2) ≠ 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (sin_delayedAngle_pos h0 h1 ⟨ht.1, hlt⟩).ne'
  · have hpos :=
      sin_delayedAngle_pos h0 h1 (t := 2 * Real.pi - t) ⟨by linarith [ht.2], by linarith⟩
    rw [show α * Real.pi / 2 - t * α / 2 = -(α * Real.pi / 2 - (2 * Real.pi - t) * α / 2) by ring,
      Real.sin_neg]
    exact neg_ne_zero.mpr hpos.ne'

/-- Boundary root identity: for $0 < \alpha \le 1$ and $t \in (0, 2\pi) \setminus \{\pi\}$,
at $(b, a) = (B_\alpha(t), A_\alpha(t))$ the characteristic symbol vanishes at $z = e^{-i t}$. -/
theorem delayedCharSymbol_exp_neg_mul_I_eq_zero {α t : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) (hne : t ≠ Real.pi) :
    delayedCharSymbol α (delayedBoundaryA α t) (delayedBoundaryB α t)
      (Complex.exp (-(t : ℂ) * Complex.I)) = 0 := by
  have hsin := sin_delayedAngle_ne_zero_of_ne_pi h0 h1 ht hne
  apply mul_left_cancel₀ (Complex.exp_ne_zero ((t : ℂ) * Complex.I))
  rw [mul_zero, exp_mul_I_delayedCharSymbol_eq ht]
  have him : Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) -
      delayedBoundaryB α t * Real.sin (α * Real.pi / 2 - t * α / 2) = 0 := by
    rw [delayedBoundaryB_apply, div_mul_cancel₀ _ hsin, sub_self]
  have hre : (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α *
      (Real.cos (α * Real.pi / 2 + t * (1 - α / 2)) -
        delayedBoundaryB α t * Real.cos (α * Real.pi / 2 - t * α / 2)) -
      (delayedBoundaryA α t - 1) = 0 := by
    rw [delayedBoundaryB_apply, delayedBoundaryA_apply]; ring
  rw [him, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, hre, Complex.ofReal_zero]

/-- Zero-freeness of `DiscreteFractional.delayedCharSymbol` on the unit circle $\|z\| = 1$ for
every $(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$ when $0 < \alpha \le 1$. -/
theorem delayedCharSymbol_ne_zero_of_norm_eq_one {α a b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) {z : ℂ} (hz : ‖z‖ = 1) :
    delayedCharSymbol α a b z ≠ 0 := by
  intro hzero
  by_cases hz1 : z = 1
  · subst hz1
    have ha1 : a = 1 := (delayedCharSymbol_at_one_eq_zero_iff h0).mp hzero
    subst ha1; rw [mem_delayedStabilityRegion_iff] at hmem
    rcases hmem.2 with ⟨_, hlt⟩ | ⟨_, ⟨_, hlt⟩ | ⟨t, ht, _, hlt⟩⟩
    · exact lt_irrefl 1 hlt
    · exact lt_irrefl 1 hlt
    · exact lt_irrefl 1 (hlt.trans (delayedBoundaryA_lt_one h0 h1 ht))
  by_cases hzn1 : z = -1
  · subst hzn1
    linarith [delayedCharSymbol_at_neg_one_eq_zero_iff.mp hzero, hmem.1]
  have harg_ne0 : z.arg ≠ 0 := fun h ↦ by
    have hp := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, h, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hp
    exact hz1 hp.symm
  have harg_ne_pi : z.arg ≠ Real.pi := fun h ↦ by
    have hp := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul, h, Complex.exp_pi_mul_I] at hp
    exact hzn1 hp.symm
  have hex_t : ∃ t ∈ Set.Ioo 0 (2 * Real.pi), t ≠ Real.pi ∧
      z = Complex.exp (-(t : ℂ) * Complex.I) := by
    have hp := (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [hz, Complex.ofReal_one, one_mul] at hp
    rcases lt_or_gt_of_ne harg_ne0 with hneg | hpos
    · exact ⟨-z.arg, ⟨neg_pos.mpr hneg, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]⟩,
        by linarith [Complex.neg_pi_lt_arg z], by simpa using hp⟩
    · have hlt_pi : z.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi z) harg_ne_pi
      refine ⟨2 * Real.pi - z.arg, ⟨by linarith, by linarith⟩, by linarith, ?_⟩
      have hexp : Complex.exp (-((2 * Real.pi - z.arg : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) *
            Complex.exp ((z.arg : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]; exact hp
  obtain ⟨t, ht, hne_pi, rfl⟩ := hex_t
  have hmul := exp_mul_I_delayedCharSymbol_eq (a := a) (b := b) (α := α) ht
  rw [hzero, mul_zero] at hmul
  have hre0 := congrArg Complex.re hmul.symm
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, Complex.zero_re] at hre0
  have him0 := congrArg Complex.im hmul.symm
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at him0
  have hc_pos : 0 < (2 : ℝ) ^ α * (Real.sin (t / 2)) ^ α :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two α)
      (Real.rpow_pos_of_pos
        (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])) α)
  have him_inner : Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) -
      b * Real.sin (α * Real.pi / 2 - t * α / 2) = 0 :=
    (mul_eq_zero.mp him0).resolve_left hc_pos.ne'
  have hb_eq : b = delayedBoundaryB α t := by
    rw [delayedBoundaryB_apply]
    exact (eq_div_iff (sin_delayedAngle_ne_zero_of_ne_pi h0 h1 ht hne_pi)).mpr
      (sub_eq_zero.mp him_inner).symm
  have ha_eq : a = delayedBoundaryA α t := by
    rw [hb_eq, delayedBoundaryB_apply] at hre0
    rw [delayedBoundaryA_apply]
    have hdiv : Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) /
        Real.sin (α * Real.pi / 2 - t * α / 2) * Real.cos (α * Real.pi / 2 - t * α / 2) =
        Real.sin (α * Real.pi / 2 + t * (1 - α / 2)) *
          (Real.cos (α * Real.pi / 2 - t * α / 2) /
            Real.sin (α * Real.pi / 2 - t * α / 2)) := by ring
    rw [hdiv] at hre0; linarith
  have hex_t0 : ∃ t₀ ∈ Set.Ioo 0 Real.pi,
      b = delayedBoundaryB α t₀ ∧ a = delayedBoundaryA α t₀ := by
    rcases lt_or_gt_of_ne hne_pi with hlt | hgt
    · exact ⟨t, ⟨ht.1, hlt⟩, hb_eq, ha_eq⟩
    · exact ⟨2 * Real.pi - t, ⟨by linarith [ht.2], by linarith⟩,
        by rw [delayedBoundaryB_two_pi_sub, hb_eq], by rw [delayedBoundaryA_two_pi_sub, ha_eq]⟩
  obtain ⟨t₀, ht₀, hb₀, ha₀⟩ := hex_t0
  rcases lt_or_eq_of_le h1 with hlt1 | rfl
  · have hb_gt1 : 1 < b := hb₀ ▸ one_lt_delayedBoundaryB h0 hlt1 ht₀
    rw [mem_delayedStabilityRegion_iff] at hmem
    rcases hmem.2 with ⟨hb_lt1, _⟩ | ⟨_, ⟨hb_eq1, _⟩ | ⟨t₁, ht₁, hBt₁, ha_lt⟩⟩
    · linarith
    · linarith
    · have ht_eq : t₁ = t₀ :=
        (strictMonoOn_delayedBoundaryB h0 hlt1).injOn ht₁ ht₀ (hBt₁.trans hb₀)
      subst ht_eq; linarith
  · linarith [hb₀.trans (delayedBoundaryB_one ht₀),
      (mem_delayedStabilityRegion_one_iff.mp hmem).2.1]

private lemma norm_delayedCharSymbol_sub_le {α a₁ b₁ a₂ b₂ : ℝ} (h0 : 0 < α) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ‖delayedCharSymbol α a₁ b₁ z - delayedCharSymbol α a₂ b₂ z‖ ≤
      |b₁ - b₂| * (2 : ℝ) ^ α + |a₁ - a₂| := by
  have hdiff : delayedCharSymbol α a₁ b₁ z - delayedCharSymbol α a₂ b₂ z =
      -((b₁ - b₂ : ℝ) : ℂ) * z * (1 - z) ^ (α : ℂ) - ((a₁ - a₂ : ℝ) : ℂ) * z := by
    simp only [delayedCharSymbol_apply]; push_cast; ring
  rw [hdiff]
  have h1z : ‖1 - z‖ ≤ 2 := (norm_sub_le 1 z).trans (by rw [norm_one]; linarith)
  have hcpow : ‖(1 - z) ^ (α : ℂ)‖ ≤ (2 : ℝ) ^ α := by
    rw [Complex.norm_cpow_real]
    exact Real.rpow_le_rpow (norm_nonneg _) h1z h0.le
  calc ‖-((b₁ - b₂ : ℝ) : ℂ) * z * (1 - z) ^ (α : ℂ) - ((a₁ - a₂ : ℝ) : ℂ) * z‖
      ≤ ‖-((b₁ - b₂ : ℝ) : ℂ) * z * (1 - z) ^ (α : ℂ)‖ + ‖((a₁ - a₂ : ℝ) : ℂ) * z‖ :=
        norm_sub_le _ _
    _ = |b₁ - b₂| * ‖z‖ * ‖(1 - z) ^ (α : ℂ)‖ + |a₁ - a₂| * ‖z‖ := by
        rw [norm_mul, norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |b₁ - b₂| * 1 * (2 : ℝ) ^ α + |a₁ - a₂| * 1 := by gcongr
    _ = |b₁ - b₂| * (2 : ℝ) ^ α + |a₁ - a₂| := by ring

private lemma differentiableOn_delayedCharSymbol_ball (α a b : ℝ) :
    DifferentiableOn ℂ (delayedCharSymbol α a b) (Metric.ball 0 1) := by
  intro z hz; rw [Metric.mem_ball, dist_zero_right] at hz
  have hre : 0 < (1 - z).re := by
    have hle := Complex.re_le_norm z; simp only [Complex.sub_re, Complex.one_re]; linarith
  have hcp := (Complex.hasStrictDerivAt_cpow_const (c := (α : ℂ))
    (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).hasDerivAt.differentiableAt.comp z
    ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
  have hlin1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - (b : ℂ) * w) z :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
  have hlin2 : DifferentiableAt ℂ (fun w : ℂ ↦ ((a - 1 : ℝ) : ℂ) * w) z :=
    (differentiableAt_const _).mul differentiableAt_id
  rw [delayedCharSymbol_def]; exact ((hlin1.mul hcp).sub hlin2).differentiableWithinAt

private lemma continuousOn_delayedCharSymbol_closedBall {α : ℝ} (h0 : 0 < α) (a b : ℝ) :
    ContinuousOn (delayedCharSymbol α a b) (Metric.closedBall 0 1) := by
  have hcp : ContinuousOn (fun z : ℂ ↦ (1 - z) ^ (α : ℂ)) (Metric.closedBall 0 1) := by
    intro z hz; rw [Metric.mem_closedBall, dist_zero_right] at hz
    by_cases hne : z = 1
    · subst hne
      rw [ContinuousWithinAt, sub_self, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr h0.ne'),
        tendsto_zero_iff_norm_tendsto_zero]
      have hc : Continuous (fun w : ℂ ↦ ‖1 - w‖) := (continuous_const.sub continuous_id).norm
      have hbase : Tendsto (fun w : ℂ ↦ ‖1 - w‖)
          (𝓝[(Metric.closedBall (0 : ℂ) 1)] 1) (𝓝 0) := by
        simpa using (hc.continuousAt (x := (1 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
      have hrpow : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow h0.ne'] using
          (Real.continuousAt_rpow_const 0 α (Or.inr h0.le)).tendsto
      exact (hrpow.comp hbase).congr fun w ↦ (Complex.norm_cpow_real (1 - w) α).symm
    · have hsq : z.re * z.re + z.im * z.im ≤ 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
      have hre : z.re < 1 := by
        by_contra hge; push Not at hge
        exact hne (Complex.ext (by simp only [Complex.one_re]; nlinarith [sq_nonneg z.im])
          (by simp only [Complex.one_im]; nlinarith))
      have hslit : 1 - z ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [sub_pos.mpr hre]))
      exact ((Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt.differentiableAt.comp z
        ((differentiableAt_const (1 : ℂ)).sub
          differentiableAt_id)).continuousAt.continuousWithinAt
  have hl1 : Continuous fun z : ℂ ↦ 1 - (b : ℂ) * z := by fun_prop
  have hl2 : Continuous fun z : ℂ ↦ ((a - 1 : ℝ) : ℂ) * z := by fun_prop
  rw [delayedCharSymbol_def]; exact (hl1.continuousOn.mul hcp).sub hl2.continuousOn

/-- Main closed-disk zero-freeness theorem: for $0 < \alpha \le 1$ and
$(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$, the characteristic symbol
$(1 - b z)(1 - z)^\alpha - (a - 1) z$ has no zeros in the closed unit disk
$\{z \in \mathbb{C} \mid \|z\| \le 1\}$. -/
theorem delayedCharSymbol_ne_zero_of_mem_delayedStabilityRegion {α a b : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hmem : (b, a) ∈ delayedStabilityRegion α)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    delayedCharSymbol α a b z ≠ 0 := by
  let R : Set (ℝ × ℝ) := delayedStabilityRegion α
  let K : Set ℂ := Metric.closedBall 0 1
  let S : Set (ℝ × ℝ) := {p ∈ R | ∀ w ∈ K, delayedCharSymbol α p.2 p.1 w ≠ 0}
  have hR_open : IsOpen R := isOpen_delayedStabilityRegion h0 h1
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; rintro ⟨b₀, a₀⟩ ⟨hp₀R, hp₀z⟩
    obtain ⟨w₀, hw₀K, hw₀_min⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMinOn
      (Metric.nonempty_closedBall.mpr zero_le_one)
      (continuousOn_delayedCharSymbol_closedBall h0 a₀ b₀).norm
    set m : ℝ := ‖delayedCharSymbol α a₀ b₀ w₀‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hp₀z w₀ hw₀K)
    have hlip_cont : Continuous fun p : ℝ × ℝ ↦ |p.1 - b₀| * (2 : ℝ) ^ α + |p.2 - a₀| := by
      fun_prop
    have hU : {p : ℝ × ℝ | |p.1 - b₀| * (2 : ℝ) ^ α + |p.2 - a₀| < m / 2} ∈ 𝓝 (b₀, a₀) :=
      (isOpen_lt hlip_cont continuous_const).mem_nhds (by simp [half_pos hm_pos])
    filter_upwards [hR_open.mem_nhds hp₀R, hU] with ⟨b', a'⟩ hp'R hp'U
    refine ⟨hp'R, fun w hwK ↦ ?_⟩
    have hbd := norm_delayedCharSymbol_sub_le (a₁ := a₀) (b₁ := b₀) (a₂ := a') (b₂ := b')
      h0 (by simpa [K, dist_zero_right] using hwK)
    rw [abs_sub_comm b₀ b', abs_sub_comm a₀ a'] at hbd
    have hmin_w : m ≤ ‖delayedCharSymbol α a₀ b₀ w‖ := hw₀_min hwK
    have htri := norm_le_insert' (delayedCharSymbol α a₀ b₀ w) (delayedCharSymbol α a' b' w)
    exact norm_pos_iff.mp (by dsimp at hp'U; linarith)
  have hS_rel_closed : ∀ p ∈ R, p ∈ closure S → p ∈ S := by
    rintro ⟨b₀, a₀⟩ hp₀R hp₀_cl
    obtain ⟨seq, hseqS, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hp₀_cl
    refine ⟨hp₀R, fun w hwK ↦ ?_⟩
    rcases lt_or_eq_of_le (by simpa [K, dist_zero_right] using hwK : ‖w‖ ≤ 1) with hw_lt | hw_eq
    · let Ω : Set ℂ := Metric.ball 0 1
      let F : ℕ → ℂ → ℂ := fun n u ↦ delayedCharSymbol α (seq n).2 (seq n).1 u
      let g : ℂ → ℂ := delayedCharSymbol α a₀ b₀
      have hconv_u : TendstoUniformlyOn F g atTop Ω := by
        rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
        have hc_err : Continuous fun p : ℝ × ℝ ↦ |p.1 - b₀| * (2 : ℝ) ^ α + |p.2 - a₀| := by
          fun_prop
        have herr : Tendsto (fun n : ℕ ↦
            |(seq n).1 - b₀| * (2 : ℝ) ^ α + |(seq n).2 - a₀|) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (hc_err.tendsto (b₀, a₀)).comp hseq_lim
        filter_upwards [herr.eventually (gt_mem_nhds hε)] with n hn u huΩ
        rw [dist_comm, dist_eq_norm]
        exact (norm_delayedCharSymbol_sub_le h0
          (by simpa [Ω, dist_zero_right] using huΩ : ‖u‖ < 1).le).trans_lt hn
      have hne_freq : ∃ᶠ n in atTop, ∀ u ∈ Ω, F n u ≠ 0 :=
        (Filter.Eventually.of_forall fun n u huΩ ↦
          (hseqS n).2 u (Metric.ball_subset_closedBall huΩ)).frequently
      have hnc : ¬ ∀ u ∈ Ω, g u = 0 := fun hall ↦ by
        have h00 := hall 0 (Metric.mem_ball_self zero_lt_one); simp [g] at h00
      exact TauCeti.hurwitz_forall_ne Metric.isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
        (Filter.Eventually.of_forall fun n ↦
          differentiableOn_delayedCharSymbol_ball α (seq n).2 (seq n).1)
        hconv_u.tendstoLocallyUniformlyOn hne_freq hnc w
        (by simpa [Ω, dist_zero_right] using hw_lt)
    · exact delayedCharSymbol_ne_zero_of_norm_eq_one h0 h1 hp₀R hw_eq
  have hgt1 : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow one_lt_two h0
  have h00_R : ((0 : ℝ), (0 : ℝ)) ∈ R :=
    (zero_left_mem_delayedStabilityRegion_iff h0).mpr ⟨by linarith, zero_lt_one⟩
  have h00_S : ((0 : ℝ), (0 : ℝ)) ∈ S :=
    ⟨h00_R, fun w hwK ↦ by
      rw [delayedCharSymbol_zero_right]
      exact one_sub_cpow_sub_ne_zero_of_norm_le_one h0 h1 (by linarith) zero_lt_one
        (by simpa [K, dist_zero_right] using hwK)⟩
  have hsub : R ⊆ S :=
    (isConnected_delayedStabilityRegion h0 h1).isPreconnected.subset_left_of_subset_union
      hS_open isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun p hpR ↦ by
        by_cases hpcl : p ∈ closure S
        · exact Or.inl (hS_rel_closed p hpR hpcl)
        · exact Or.inr hpcl)
      ⟨(0, 0), h00_R, h00_S⟩
  exact (hsub hmem).2 z (by simpa [K, dist_zero_right] using hz)

end StabilityRegion

end DiscreteFractional
