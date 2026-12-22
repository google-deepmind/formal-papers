/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import PaperLib.Analysis.Real.DiniDeriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# One-Sided Derivatives of Finite Extrema, Supremum Norms, and Span Oscillations

This module establishes the one-sided differential calculus of absolute value compositions,
finite pointwise extrema (the finite Danskin directional derivative formulas), supremum norms
`‖u t‖`, and span oscillations `sup' (u t) - inf' (u t)` of differentiable `X → ℝ`-valued curves,
together with right-derivative and finite-partition monotonicity/antitonicity gluing criteria on
half-open intervals `Set.Ico a b`.

## Main declarations

* `Real.hasDerivWithinAt_abs_Ioi_of_hasDerivAt`, `Real.hasDerivWithinAt_abs_Iio_of_hasDerivAt`,
  `Real.abs_derivWithin_abs_Ioi_eq`, `Real.abs_derivWithin_abs_Iio_eq`: exact right-hand and
  left-hand derivatives of `t ↦ |f t|` at any point where `f` has two-sided derivative `f'`, whose
  absolute values always equal `|f'|`.
* `Real.hasDerivWithinAt_sup'_Ioi`, `Real.hasDerivWithinAt_sup'_Iio`,
  `Real.hasDerivWithinAt_inf'_Ioi`, `Real.hasDerivWithinAt_inf'_Iio`: finite-family Danskin
  one-sided derivative formulas for `Finset.univ.sup'` and `Finset.univ.inf'` over `[Fintype X]
  [Nonempty X]`.
* `Real.exists_hasDerivWithinAt_norm_pi_of_hasDerivAt`,
  `Real.abs_deriv_norm_pi_le_of_hasDerivAt`,
  `Real.exists_hasDerivWithinAt_norm_pi_of_isOpen`: existence and sharp `‖u'‖` upper bounds for
  the left and right derivatives (and two-sided derivative, when it exists) of `t ↦ ‖u t‖` for
  curves `u : ℝ → X → ℝ`.
* `Real.exists_hasDerivWithinAt_span_pi_of_hasDerivAt`,
  `Real.abs_deriv_span_pi_le_of_hasDerivAt`,
  `Real.exists_hasDerivWithinAt_span_pi_of_isOpen`: existence and sharp span-oscillation bounds
  `max |dL| |dR| ≤ sup' u' - inf' u'` for the left and right derivatives of
  `t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) - Finset.univ.inf' Finset.univ_nonempty (u t)`.
* `Real.antitoneOn_Ico_of_hasDerivWithinAt_Ioi_nonpos`,
  `Real.monotoneOn_Ico_of_hasDerivWithinAt_Ioi_nonneg`,
  `Real.antitoneOn_Ico_of_finite_partition`,
  `Real.monotoneOn_Ico_of_finite_partition`: propagation of monotonicity and antitonicity on
  `Set.Ico a b` from pointwise right-derivative sign bounds and across strictly increasing finite
  partitions.
* `Real.norm_pi_fin2_tie_sharpness`, `Real.span_pi_fin2_tie_sharpness`: concrete `Fin 2` tie-point
  witnesses `u t = fun i ↦ if i = 0 then t else -t` attaining exact equality in the supremum-norm
  and span-oscillation derivative bounds while failing two-sided differentiability at `0`.

## References

* Rubin Zhang, Ning Zhang, *Graph-diameter criteria and sharp dissipation in discrete
  Wasserstein-Fisher geometry*, arXiv:2610.38129 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### 1. One-Sided Derivatives of `|f t|` -/

section AbsDeriv

/-- If `f : ℝ → ℝ` has two-sided derivative `f'` at `θ`, then `t ↦ |f t|` has right-hand derivative
`if 0 < f θ then f' else if f θ < 0 then -f' else |f'|` within `Set.Ioi θ` at `θ`. -/
theorem hasDerivWithinAt_abs_Ioi_of_hasDerivAt {f : ℝ → ℝ} {f' θ : ℝ}
    (hf : HasDerivAt f f' θ) :
    HasDerivWithinAt (fun t ↦ |f t|)
      (if 0 < f θ then f' else if f θ < 0 then -f' else |f'|) (Set.Ioi θ) θ := by
  split_ifs with hpos hneg
  · exact ((hasDerivAt_abs_pos hpos).comp θ hf).hasDerivWithinAt.congr_deriv (one_mul f')
  · exact ((hasDerivAt_abs_neg hneg).comp θ hf).hasDerivWithinAt.congr_deriv (by ring)
  · have hzero : f θ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl θ)]
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsGT_le_nhdsNE θ)
    have hcont : Tendsto (fun t ↦ |slope f θ t|) (𝓝[>] θ) (𝓝 |f'|) :=
      continuous_abs.continuousAt.tendsto.comp hslope
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : θ < t)
    have hsub : 0 < t - θ := sub_pos.mpr ht
    simp [slope_def_field, hzero, abs_div, abs_of_pos hsub]

/-- If `f : ℝ → ℝ` has two-sided derivative `f'` at `θ`, then `t ↦ |f t|` has left-hand derivative
`if 0 < f θ then f' else if f θ < 0 then -f' else -|f'|` within `Set.Iio θ` at `θ`. -/
theorem hasDerivWithinAt_abs_Iio_of_hasDerivAt {f : ℝ → ℝ} {f' θ : ℝ}
    (hf : HasDerivAt f f' θ) :
    HasDerivWithinAt (fun t ↦ |f t|)
      (if 0 < f θ then f' else if f θ < 0 then -f' else -|f'|) (Set.Iio θ) θ := by
  split_ifs with hpos hneg
  · exact ((hasDerivAt_abs_pos hpos).comp θ hf).hasDerivWithinAt.congr_deriv (one_mul f')
  · exact ((hasDerivAt_abs_neg hneg).comp θ hf).hasDerivWithinAt.congr_deriv (by ring)
  · have hzero : f θ = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl θ)]
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsLT_le_nhdsNE θ)
    have hcont : Tendsto (fun t ↦ -|slope f θ t|) (𝓝[<] θ) (𝓝 (-|f'|)) :=
      (continuous_neg.comp continuous_abs).continuousAt.tendsto.comp hslope
    refine hcont.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < θ)
    have hsub : t - θ < 0 := sub_neg.mpr ht
    have hne1 : t - θ ≠ 0 := hsub.ne
    have hne2 : -(t - θ) ≠ 0 := neg_ne_zero.mpr hne1
    simp only [slope_def_field, hzero, sub_zero, abs_div, abs_of_neg hsub]
    field_simp [hne1, hne2]
    ring

/-- The right-hand derivative formula for `t ↦ |f t|` at `θ` has absolute value `|f'|`, and equals
`derivWithin (fun t ↦ |f t|) (Set.Ioi θ) θ` whenever `HasDerivAt f f' θ`. -/
theorem abs_derivWithin_abs_Ioi_eq {f : ℝ → ℝ} {f' θ : ℝ} (hf : HasDerivAt f f' θ) :
    |(if 0 < f θ then f' else if f θ < 0 then -f' else |f'|)| = |f'| ∧
      |derivWithin (fun t ↦ |f t|) (Set.Ioi θ) θ| = |f'| := by
  have h1 : |(if 0 < f θ then f' else if f θ < 0 then -f' else |f'|)| = |f'| := by
    split_ifs <;> simp
  refine ⟨h1, ?_⟩
  rw [(hasDerivWithinAt_abs_Ioi_of_hasDerivAt hf).derivWithin (uniqueDiffWithinAt_Ioi θ), h1]

/-- The left-hand derivative formula for `t ↦ |f t|` at `θ` has absolute value `|f'|`, and equals
`derivWithin (fun t ↦ |f t|) (Set.Iio θ) θ` whenever `HasDerivAt f f' θ`. -/
theorem abs_derivWithin_abs_Iio_eq {f : ℝ → ℝ} {f' θ : ℝ} (hf : HasDerivAt f f' θ) :
    |(if 0 < f θ then f' else if f θ < 0 then -f' else -|f'|)| = |f'| ∧
      |derivWithin (fun t ↦ |f t|) (Set.Iio θ) θ| = |f'| := by
  have h1 : |(if 0 < f θ then f' else if f θ < 0 then -f' else -|f'|)| = |f'| := by
    split_ifs <;> simp
  refine ⟨h1, ?_⟩
  rw [(hasDerivWithinAt_abs_Iio_of_hasDerivAt hf).derivWithin (uniqueDiffWithinAt_Iio θ), h1]

end AbsDeriv

/-! ### 2. Finite-Family Danskin One-Sided Derivative Theorems -/

section FiniteDanskinHelpers

private lemma sup'_neg_eq_neg_inf' {X : Type*} {s : Finset X} (hs : s.Nonempty) (g : X → ℝ) :
    s.sup' hs (fun x ↦ -g x) = -s.inf' hs g := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro x hx
    exact neg_le_neg (Finset.inf'_le g hx)
  · rw [neg_le, Finset.le_inf'_iff]
    intro x hx
    exact neg_le.mp (Finset.le_sup' (fun y ↦ -g y) hx)

private lemma hasDerivWithinAt_comp_neg_Ioi_of_Iio {g : ℝ → ℝ} {g' θ : ℝ}
    (hg : HasDerivWithinAt g g' (Set.Iio θ) θ) :
    HasDerivWithinAt (fun t ↦ g (-t)) (-g') (Set.Ioi (-θ)) (-θ) := by
  have hmaps : Set.MapsTo Neg.neg (Set.Ioi (-θ)) (Set.Iio θ) := fun t (ht : -θ < t) ↦ neg_lt.mp ht
  have hneg : HasDerivWithinAt Neg.neg (-1 : ℝ) (Set.Ioi (-θ)) (-θ) :=
    (hasDerivAt_neg (-θ)).hasDerivWithinAt
  have hg' : HasDerivWithinAt g g' (Set.Iio θ) (- -θ) := by simpa only [neg_neg] using hg
  exact (hg'.comp (-θ) hneg hmaps).congr_deriv (by ring)

private lemma hasDerivWithinAt_Iio_of_comp_neg_Ioi {g : ℝ → ℝ} {g' θ : ℝ}
    (hg : HasDerivWithinAt (fun t ↦ g (-t)) (-g') (Set.Ioi (-θ)) (-θ)) :
    HasDerivWithinAt g g' (Set.Iio θ) θ := by
  have hmaps : Set.MapsTo Neg.neg (Set.Iio θ) (Set.Ioi (-θ)) := fun t (ht : t < θ) ↦ neg_lt_neg ht
  have hneg : HasDerivWithinAt Neg.neg (-1 : ℝ) (Set.Iio θ) θ :=
    (hasDerivAt_neg θ).hasDerivWithinAt
  have hcomp := (hg.comp θ hneg hmaps).congr_deriv (by ring : -g' * -1 = g')
  exact hcomp.congr (fun t _ ↦ by simp) (by simp)

end FiniteDanskinHelpers

section FiniteDanskin

variable {X : Type*} [Fintype X] [Nonempty X]

private lemma filter_eq_sup'_nonempty (g : X → ℝ) :
    (Finset.univ.filter fun x ↦ g x = Finset.univ.sup' Finset.univ_nonempty g).Nonempty := by
  obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, heq.symm⟩⟩

private lemma filter_eq_inf'_nonempty (g : X → ℝ) :
    (Finset.univ.filter fun x ↦ g x = Finset.univ.inf' Finset.univ_nonempty g).Nonempty := by
  obtain ⟨x, hx, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, heq.symm⟩⟩

/-- **Finite Danskin Theorem (right derivative of `sup'`)**: if each `f x : ℝ → ℝ` has right-hand
derivative `f' x` at `θ`, then the pointwise maximum `t ↦ Finset.univ.sup' _ (fun x ↦ f x t)` has
right-hand derivative equal to the maximum of `f'` over the active maximizer set at `θ`. -/
theorem hasDerivWithinAt_sup'_Ioi {f : X → ℝ → ℝ} {f' : X → ℝ} {θ : ℝ}
    (hf : ∀ x, HasDerivWithinAt (f x) (f' x) (Set.Ioi θ) θ)
    (hargmax :
      (Finset.univ.filter fun x ↦
        f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y θ)).Nonempty) :
    HasDerivWithinAt (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x t))
      ((Finset.univ.filter fun x ↦
        f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y θ)).sup' hargmax f')
      (Set.Ioi θ) θ := by
  set M : ℝ → ℝ := fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x t)
  set argmax : Finset X := Finset.univ.filter fun x ↦ f x θ = M θ
  set L : ℝ := argmax.sup' hargmax f'
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl θ), tendsto_order]
  constructor
  · intro a ha
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hargmax f'
    have hx₀_f : f x₀ θ = M θ := (Finset.mem_filter.mp hx₀_mem).2
    have hslope₀ :=
      (tendsto_order.mp ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl θ)).mp (hf x₀))).1 a
        (ha.trans_eq hx₀_eq)
    filter_upwards [self_mem_nhdsWithin, hslope₀] with t (ht : θ < t) hst
    refine hst.trans_le ?_
    simp only [slope_def_field]
    exact div_le_div_of_nonneg_right
      (sub_le_sub (Finset.le_sup' (fun x ↦ f x t) (Finset.mem_univ x₀)) hx₀_f.ge)
      (sub_pos.mpr ht).le
  · intro b hb
    have hbound : ∀ x : X, ∀ᶠ t in 𝓝[>] θ, (f x t - M θ) / (t - θ) < b := by
      intro x
      by_cases hx : f x θ = M θ
      · have hx_mem : x ∈ argmax := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        have hfx' : f' x < b := (Finset.le_sup' f' hx_mem).trans_lt hb
        have h1 :=
          (tendsto_order.mp ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl θ)).mp (hf x))).2
            b hfx'
        filter_upwards [h1] with t ht
        simpa [slope_def_field, hx] using ht
      · have hle : f x θ ≤ M θ := Finset.le_sup' (fun y ↦ f y θ) (Finset.mem_univ x)
        have hlt : f x θ < M θ := lt_of_le_of_ne hle hx
        set γ : ℝ := M θ - f x θ
        have hγ : 0 < γ := sub_pos.mpr hlt
        have hcont : ContinuousWithinAt (f x) (Set.Ioi θ) θ := (hf x).continuousWithinAt
        have hev_val : ∀ᶠ t in 𝓝[>] θ, f x t < M θ - γ / 2 := by
          refine (tendsto_order.mp hcont).2 (M θ - γ / 2) ?_
          dsimp [γ]; linarith
        have hquot_ev : ∀ᶠ t in 𝓝[>] θ, -(γ / 2) / (t - θ) < b := by
          by_cases hb0 : 0 ≤ b
          · filter_upwards [self_mem_nhdsWithin] with t (ht : θ < t)
            exact (div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr ht)).trans_le hb0
          · push Not at hb0
            have hδ : 0 < (γ / 2) / (-b) := div_pos (half_pos hγ) (neg_pos.mpr hb0)
            filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right θ hδ)] with t ⟨ht1, ht2⟩
            have hsub_pos : 0 < t - θ := sub_pos.mpr ht1
            rw [div_lt_iff₀ hsub_pos]
            have hlt_mul : (t - θ) * (-b) < γ / 2 :=
              (lt_div_iff₀ (neg_pos.mpr hb0)).mp (by linarith)
            linarith
        filter_upwards [self_mem_nhdsWithin, hev_val, hquot_ev] with t (ht : θ < t) hval hq
        have hdiv : (f x t - M θ) / (t - θ) ≤ -(γ / 2) / (t - θ) :=
          div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr ht).le
        exact hdiv.trans_lt hq
    filter_upwards [Filter.eventually_all.mpr hbound] with t ht
    obtain ⟨x_t, -, hx_t⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x ↦ f x t)
    simp only [slope_def_field]
    change (Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x t) - M θ) / (t - θ) < b
    rw [hx_t]
    exact ht x_t

/-- **Finite Danskin Theorem (left derivative of `sup'`)**: if each `f x : ℝ → ℝ` has left-hand
derivative `f' x` at `θ`, then the pointwise maximum `t ↦ Finset.univ.sup' _ (fun x ↦ f x t)` has
left-hand derivative equal to the minimum of `f'` over the active maximizer set at `θ`. -/
theorem hasDerivWithinAt_sup'_Iio {f : X → ℝ → ℝ} {f' : X → ℝ} {θ : ℝ}
    (hf : ∀ x, HasDerivWithinAt (f x) (f' x) (Set.Iio θ) θ)
    (hargmax :
      (Finset.univ.filter fun x ↦
        f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y θ)).Nonempty) :
    HasDerivWithinAt (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ f x t))
      ((Finset.univ.filter fun x ↦
        f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y θ)).inf' hargmax f')
      (Set.Iio θ) θ := by
  have hg : ∀ x, HasDerivWithinAt (fun t ↦ f x (-t)) (-f' x) (Set.Ioi (-θ)) (-θ) :=
    fun x ↦ hasDerivWithinAt_comp_neg_Ioi_of_Iio (hf x)
  have hargmax' :
      (Finset.univ.filter fun x ↦
        f x (- -θ) = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y (- -θ))).Nonempty := by
    simpa only [neg_neg] using hargmax
  have hright := hasDerivWithinAt_sup'_Ioi hg hargmax'
  have hderiv_eq :
      (Finset.univ.filter fun x ↦
        f x (- -θ) = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y (- -θ))).sup'
          hargmax' (fun x ↦ -f' x) =
      -((Finset.univ.filter fun x ↦
        f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ f y θ)).inf' hargmax f') := by
    simp_rw [neg_neg]
    exact sup'_neg_eq_neg_inf' hargmax f'
  exact hasDerivWithinAt_Iio_of_comp_neg_Ioi (hright.congr_deriv hderiv_eq)

/-- **Finite Danskin Theorem (right derivative of `inf'`)**: if each `f x : ℝ → ℝ` has right-hand
derivative `f' x` at `θ`, then the pointwise minimum `t ↦ Finset.univ.inf' _ (fun x ↦ f x t)` has
right-hand derivative equal to the minimum of `f'` over the active minimizer set at `θ`. -/
theorem hasDerivWithinAt_inf'_Ioi {f : X → ℝ → ℝ} {f' : X → ℝ} {θ : ℝ}
    (hf : ∀ x, HasDerivWithinAt (f x) (f' x) (Set.Ioi θ) θ)
    (hargmin :
      (Finset.univ.filter fun x ↦
        f x θ = Finset.univ.inf' Finset.univ_nonempty (fun y ↦ f y θ)).Nonempty) :
    HasDerivWithinAt (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun x ↦ f x t))
      ((Finset.univ.filter fun x ↦
        f x θ = Finset.univ.inf' Finset.univ_nonempty (fun y ↦ f y θ)).inf' hargmin f')
      (Set.Ioi θ) θ := by
  have hneg : ∀ x, HasDerivWithinAt (fun t ↦ -f x t) (-f' x) (Set.Ioi θ) θ :=
    fun x ↦ (hf x).neg
  have hfilt : (Finset.univ.filter fun x ↦
      -f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -f y θ)) =
    (Finset.univ.filter fun x ↦
      f x θ = Finset.univ.inf' Finset.univ_nonempty (fun y ↦ f y θ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      sup'_neg_eq_neg_inf' Finset.univ_nonempty (fun y ↦ f y θ), neg_inj]
  have hargmax : (Finset.univ.filter fun x ↦
      -f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -f y θ)).Nonempty :=
    hfilt.symm ▸ hargmin
  have hsup := (hasDerivWithinAt_sup'_Ioi hneg hargmax).neg
  have hderiv : -((Finset.univ.filter fun x ↦
      -f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -f y θ)).sup'
        hargmax (fun x ↦ -f' x)) =
    (Finset.univ.filter fun x ↦
      f x θ = Finset.univ.inf' Finset.univ_nonempty (fun y ↦ f y θ)).inf' hargmin f' := by
    rw [sup'_neg_eq_neg_inf', neg_neg]
    congr 1
  exact (hsup.congr_deriv hderiv).congr
    (fun t _ ↦ by
      change _ = -(Finset.univ.sup' Finset.univ_nonempty (fun x ↦ -f x t))
      rw [sup'_neg_eq_neg_inf', neg_neg])
    (by
      change _ = -(Finset.univ.sup' Finset.univ_nonempty (fun x ↦ -f x θ))
      rw [sup'_neg_eq_neg_inf', neg_neg])

/-- **Finite Danskin Theorem (left derivative of `inf'`)**: if each `f x : ℝ → ℝ` has left-hand
derivative `f' x` at `θ`, then the pointwise minimum `t ↦ Finset.univ.inf' _ (fun x ↦ f x t)` has
left-hand derivative equal to the maximum of `f'` over the active minimizer set at `θ`. -/
theorem hasDerivWithinAt_inf'_Iio {f : X → ℝ → ℝ} {f' : X → ℝ} {θ : ℝ}
    (hf : ∀ x, HasDerivWithinAt (f x) (f' x) (Set.Iio θ) θ)
    (hargmin :
      (Finset.univ.filter fun x ↦
        f x θ = Finset.univ.inf' Finset.univ_nonempty (fun y ↦ f y θ)).Nonempty) :
    HasDerivWithinAt (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun x ↦ f x t))
      ((Finset.univ.filter fun x ↦
        f x θ = Finset.univ.inf' Finset.univ_nonempty (fun y ↦ f y θ)).sup' hargmin f')
      (Set.Iio θ) θ := by
  have hneg : ∀ x, HasDerivWithinAt (fun t ↦ -f x t) (-f' x) (Set.Iio θ) θ :=
    fun x ↦ (hf x).neg
  have hfilt : (Finset.univ.filter fun x ↦
      -f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -f y θ)) =
    (Finset.univ.filter fun x ↦
      f x θ = Finset.univ.inf' Finset.univ_nonempty (fun y ↦ f y θ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      sup'_neg_eq_neg_inf' Finset.univ_nonempty (fun y ↦ f y θ), neg_inj]
  have hargmax : (Finset.univ.filter fun x ↦
      -f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -f y θ)).Nonempty :=
    hfilt.symm ▸ hargmin
  have hsup := (hasDerivWithinAt_sup'_Iio hneg hargmax).neg
  have hinf_neg : ∀ (s : Finset X) (hs : s.Nonempty),
      -(s.inf' hs (fun x ↦ -f' x)) = s.sup' hs f' := by
    intro s hs
    have h := sup'_neg_eq_neg_inf' hs (fun x ↦ -f' x)
    simp only [neg_neg] at h
    exact h.symm
  have hderiv : -((Finset.univ.filter fun x ↦
      -f x θ = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -f y θ)).inf'
        hargmax (fun x ↦ -f' x)) =
    (Finset.univ.filter fun x ↦
      f x θ = Finset.univ.inf' Finset.univ_nonempty (fun y ↦ f y θ)).sup' hargmin f' := by
    rw [hinf_neg]
    congr 1
  exact (hsup.congr_deriv hderiv).congr
    (fun t _ ↦ by
      change _ = -(Finset.univ.sup' Finset.univ_nonempty (fun x ↦ -f x t))
      rw [sup'_neg_eq_neg_inf', neg_neg])
    (by
      change _ = -(Finset.univ.sup' Finset.univ_nonempty (fun x ↦ -f x θ))
      rw [sup'_neg_eq_neg_inf', neg_neg])

end FiniteDanskin

/-! ### 3. Supremum Norm and Span Oscillation One-Sided Derivative Bounds -/

section NormAndSpanBounds

variable {X : Type*} [Fintype X] [Nonempty X]

private lemma norm_pi_eq_sup'_abs (v : X → ℝ) :
    ‖v‖ = Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |v x|) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro x
    simpa only [Real.norm_eq_abs] using Finset.le_sup' (fun y ↦ |v y|) (Finset.mem_univ x)
  · rw [Finset.sup'_le_iff]
    intro x _
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v x

/-- If `u : ℝ → X → ℝ` has two-sided derivative `u'` at `θ`, then `t ↦ ‖u t‖` admits left-hand and
right-hand derivatives `dL` and `dR` at `θ` satisfying `max |dL| |dR| ≤ ‖u'‖`. -/
theorem exists_hasDerivWithinAt_norm_pi_of_hasDerivAt {u : ℝ → X → ℝ} {u' : X → ℝ} {θ : ℝ}
    (hu : HasDerivAt u u' θ) :
    ∃ dL dR : ℝ,
      HasDerivWithinAt (fun t ↦ ‖u t‖) dL (Set.Iio θ) θ ∧
        HasDerivWithinAt (fun t ↦ ‖u t‖) dR (Set.Ioi θ) θ ∧
        max |dL| |dR| ≤ ‖u'‖ := by
  have hcoord : ∀ x, HasDerivAt (fun t ↦ u t x) (u' x) θ := hasDerivAt_pi.mp hu
  let gR : X → ℝ := fun x ↦ if 0 < u θ x then u' x else if u θ x < 0 then -u' x else |u' x|
  let gL : X → ℝ := fun x ↦ if 0 < u θ x then u' x else if u θ x < 0 then -u' x else -|u' x|
  have hgR : ∀ x, HasDerivWithinAt (fun t ↦ |u t x|) (gR x) (Set.Ioi θ) θ :=
    fun x ↦ hasDerivWithinAt_abs_Ioi_of_hasDerivAt (hcoord x)
  have hgL : ∀ x, HasDerivWithinAt (fun t ↦ |u t x|) (gL x) (Set.Iio θ) θ :=
    fun x ↦ hasDerivWithinAt_abs_Iio_of_hasDerivAt (hcoord x)
  have hfun : (fun t ↦ ‖u t‖) =
      fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun x ↦ |u t x|) :=
    funext fun t ↦ norm_pi_eq_sup'_abs (u t)
  set argmax := Finset.univ.filter fun x ↦
    |u θ x| = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ |u θ y|)
  have hargmax : argmax.Nonempty := filter_eq_sup'_nonempty (fun y ↦ |u θ y|)
  refine ⟨argmax.inf' hargmax gL, argmax.sup' hargmax gR, ?_, ?_, ?_⟩
  · rw [hfun]; exact hasDerivWithinAt_sup'_Iio hgL hargmax
  · rw [hfun]; exact hasDerivWithinAt_sup'_Ioi hgR hargmax
  · refine max_le ?_ ?_
    · obtain ⟨xL, _, hxL⟩ := Finset.exists_mem_eq_inf' hargmax gL
      rw [hxL, (abs_derivWithin_abs_Iio_eq (hcoord xL)).1]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm u' xL
    · obtain ⟨xR, _, hxR⟩ := Finset.exists_mem_eq_sup' hargmax gR
      rw [hxR, (abs_derivWithin_abs_Ioi_eq (hcoord xR)).1]
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm u' xR

/-- If `u : ℝ → X → ℝ` has two-sided derivative `u'` at `θ` and `t ↦ ‖u t‖` has two-sided
derivative `d` at `θ`, then `|d| ≤ ‖u'‖`. -/
theorem abs_deriv_norm_pi_le_of_hasDerivAt {u : ℝ → X → ℝ} {u' : X → ℝ} {θ d : ℝ}
    (hu : HasDerivAt u u' θ) (hnorm : HasDerivAt (fun t ↦ ‖u t‖) d θ) :
    |d| ≤ ‖u'‖ := by
  obtain ⟨dL, dR, -, hdR, hmax⟩ := exists_hasDerivWithinAt_norm_pi_of_hasDerivAt hu
  have hd_eq : d = dR :=
    (uniqueDiffWithinAt_Ioi θ).eq_deriv _ hnorm.hasDerivWithinAt hdR
  exact hd_eq ▸ (le_max_right |dL| |dR|).trans hmax

/-- Open-set localization of `exists_hasDerivWithinAt_norm_pi_of_hasDerivAt`: if `E` is open,
`θ ∈ E`, and `HasDerivWithinAt u u' E θ`, then `t ↦ ‖u t‖` has left and right derivatives at `θ`
bounded in absolute value by `‖u'‖`. -/
theorem exists_hasDerivWithinAt_norm_pi_of_isOpen {u : ℝ → X → ℝ} {u' : X → ℝ} {E : Set ℝ} {θ : ℝ}
    (hE : IsOpen E) (hθ : θ ∈ E) (hu : HasDerivWithinAt u u' E θ) :
    ∃ dL dR : ℝ,
      HasDerivWithinAt (fun t ↦ ‖u t‖) dL (Set.Iio θ) θ ∧
        HasDerivWithinAt (fun t ↦ ‖u t‖) dR (Set.Ioi θ) θ ∧
        max |dL| |dR| ≤ ‖u'‖ :=
  exists_hasDerivWithinAt_norm_pi_of_hasDerivAt (hu.hasDerivAt (hE.mem_nhds hθ))

private lemma abs_sub_le_span (v : X → ℝ) (x y : X) :
    |v x - v y| ≤
      Finset.univ.sup' Finset.univ_nonempty v - Finset.univ.inf' Finset.univ_nonempty v := by
  rw [abs_le]
  have hx_sup : v x ≤ Finset.univ.sup' Finset.univ_nonempty v :=
    Finset.le_sup' v (Finset.mem_univ x)
  have hx_inf : Finset.univ.inf' Finset.univ_nonempty v ≤ v x :=
    Finset.inf'_le v (Finset.mem_univ x)
  have hy_sup : v y ≤ Finset.univ.sup' Finset.univ_nonempty v :=
    Finset.le_sup' v (Finset.mem_univ y)
  have hy_inf : Finset.univ.inf' Finset.univ_nonempty v ≤ v y :=
    Finset.inf'_le v (Finset.mem_univ y)
  constructor <;> linarith

/-- If `u : ℝ → X → ℝ` has two-sided derivative `u'` at `θ`, then the span oscillation
`t ↦ sup' (u t) - inf' (u t)` admits left-hand and right-hand derivatives `dL` and `dR` at `θ`
satisfying `max |dL| |dR| ≤ sup' u' - inf' u'`. -/
theorem exists_hasDerivWithinAt_span_pi_of_hasDerivAt {u : ℝ → X → ℝ} {u' : X → ℝ} {θ : ℝ}
    (hu : HasDerivAt u u' θ) :
    ∃ dL dR : ℝ,
      HasDerivWithinAt
          (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
            Finset.univ.inf' Finset.univ_nonempty (u t))
          dL (Set.Iio θ) θ ∧
        HasDerivWithinAt
          (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
            Finset.univ.inf' Finset.univ_nonempty (u t))
          dR (Set.Ioi θ) θ ∧
        max |dL| |dR| ≤
          Finset.univ.sup' Finset.univ_nonempty u' -
            Finset.univ.inf' Finset.univ_nonempty u' := by
  have hcoord : ∀ x, HasDerivAt (fun t ↦ u t x) (u' x) θ := hasDerivAt_pi.mp hu
  have hR : ∀ x, HasDerivWithinAt (fun t ↦ u t x) (u' x) (Set.Ioi θ) θ :=
    fun x ↦ (hcoord x).hasDerivWithinAt
  have hL : ∀ x, HasDerivWithinAt (fun t ↦ u t x) (u' x) (Set.Iio θ) θ :=
    fun x ↦ (hcoord x).hasDerivWithinAt
  set argmax := Finset.univ.filter fun x ↦
    u θ x = Finset.univ.sup' Finset.univ_nonempty (u θ)
  set argmin := Finset.univ.filter fun x ↦
    u θ x = Finset.univ.inf' Finset.univ_nonempty (u θ)
  have hargmax : argmax.Nonempty := filter_eq_sup'_nonempty (u θ)
  have hargmin : argmin.Nonempty := filter_eq_inf'_nonempty (u θ)
  refine ⟨argmax.inf' hargmax u' - argmin.sup' hargmin u',
    argmax.sup' hargmax u' - argmin.inf' hargmin u',
    (hasDerivWithinAt_sup'_Iio hL hargmax).sub (hasDerivWithinAt_inf'_Iio hL hargmin),
    (hasDerivWithinAt_sup'_Ioi hR hargmax).sub (hasDerivWithinAt_inf'_Ioi hR hargmin),
    max_le ?_ ?_⟩
  · obtain ⟨xL, _, hxL⟩ := Finset.exists_mem_eq_inf' hargmax u'
    obtain ⟨yL, _, hyL⟩ := Finset.exists_mem_eq_sup' hargmin u'
    rw [hxL, hyL]
    exact abs_sub_le_span u' xL yL
  · obtain ⟨xR, _, hxR⟩ := Finset.exists_mem_eq_sup' hargmax u'
    obtain ⟨yR, _, hyR⟩ := Finset.exists_mem_eq_inf' hargmin u'
    rw [hxR, hyR]
    exact abs_sub_le_span u' xR yR

/-- If `u : ℝ → X → ℝ` has two-sided derivative `u'` at `θ` and the span oscillation
`t ↦ sup' (u t) - inf' (u t)` has two-sided derivative `d` at `θ`, then
`|d| ≤ sup' u' - inf' u'`. -/
theorem abs_deriv_span_pi_le_of_hasDerivAt {u : ℝ → X → ℝ} {u' : X → ℝ} {θ d : ℝ}
    (hu : HasDerivAt u u' θ)
    (hspan : HasDerivAt
      (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
        Finset.univ.inf' Finset.univ_nonempty (u t)) d θ) :
    |d| ≤
      Finset.univ.sup' Finset.univ_nonempty u' -
        Finset.univ.inf' Finset.univ_nonempty u' := by
  obtain ⟨dL, dR, -, hdR, hmax⟩ := exists_hasDerivWithinAt_span_pi_of_hasDerivAt hu
  have hd_eq : d = dR :=
    (uniqueDiffWithinAt_Ioi θ).eq_deriv _ hspan.hasDerivWithinAt hdR
  exact hd_eq ▸ (le_max_right |dL| |dR|).trans hmax

/-- Open-set localization of `exists_hasDerivWithinAt_span_pi_of_hasDerivAt`: if `E` is open,
`θ ∈ E`, and `HasDerivWithinAt u u' E θ`, then `t ↦ sup' (u t) - inf' (u t)` has left and right
derivatives at `θ` bounded in absolute value by `sup' u' - inf' u'`. -/
theorem exists_hasDerivWithinAt_span_pi_of_isOpen {u : ℝ → X → ℝ} {u' : X → ℝ} {E : Set ℝ} {θ : ℝ}
    (hE : IsOpen E) (hθ : θ ∈ E) (hu : HasDerivWithinAt u u' E θ) :
    ∃ dL dR : ℝ,
      HasDerivWithinAt
          (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
            Finset.univ.inf' Finset.univ_nonempty (u t))
          dL (Set.Iio θ) θ ∧
        HasDerivWithinAt
          (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
            Finset.univ.inf' Finset.univ_nonempty (u t))
          dR (Set.Ioi θ) θ ∧
        max |dL| |dR| ≤
          Finset.univ.sup' Finset.univ_nonempty u' -
            Finset.univ.inf' Finset.univ_nonempty u' :=
  exists_hasDerivWithinAt_span_pi_of_hasDerivAt (hu.hasDerivAt (hE.mem_nhds hθ))

end NormAndSpanBounds

/-! ### 4. Right-Derivative Monotonicity and Finite-Partition Gluing on `Set.Ico a b` -/

section MonotonicityAndPartitions

/-- If `f : ℝ → ℝ` is continuous on `Set.Ico a b` and has a nonpositive right-hand derivative at
every `x ∈ Set.Ico a b`, then `f` is antitone on `Set.Ico a b`. -/
theorem antitoneOn_Ico_of_hasDerivWithinAt_Ioi_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Ico a b))
    (hd : ∀ x ∈ Set.Ico a b, ∃ dR ≤ 0, HasDerivWithinAt f dR (Set.Ioi x) x) :
    AntitoneOn f (Set.Ico a b) := by
  refine antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ico a b) hf countable_empty ?_
  intro x ⟨hx, _⟩
  obtain ⟨dR, hdR_le, hdR⟩ := hd x hx
  rw [(hasDerivWithinAt_Ioi_iff_dini.mp hdR).2]
  exact EReal.coe_nonpos.mpr hdR_le

/-- If `f : ℝ → ℝ` is continuous on `Set.Ico a b` and has a nonnegative right-hand derivative at
every `x ∈ Set.Ico a b`, then `f` is monotone on `Set.Ico a b`. -/
theorem monotoneOn_Ico_of_hasDerivWithinAt_Ioi_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Ico a b))
    (hd : ∀ x ∈ Set.Ico a b, ∃ dR ≥ 0, HasDerivWithinAt f dR (Set.Ioi x) x) :
    MonotoneOn f (Set.Ico a b) := by
  refine monotoneOn_of_upperRightDini_nonneg_off_countable (convex_Ico a b) hf countable_empty ?_
  intro x ⟨hx, _⟩
  obtain ⟨dR, hdR_ge, hdR⟩ := hd x hx
  rw [(hasDerivWithinAt_Ioi_iff_dini.mp hdR).1]
  exact EReal.coe_nonneg.mpr hdR_ge

private lemma le_of_monotoneOn_Ioo_of_continuousOn {f : ℝ → ℝ} {u v : ℝ}
    (huv : u ≤ v) (hf_cont : ContinuousOn f (Set.Icc u v))
    (hf_mono : MonotoneOn f (Set.Ioo u v)) :
    f u ≤ f v := by
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  let w : ℝ := (u + v) / 2
  have hwu : u < w := by dsimp [w]; linarith
  have hwv : w < v := by dsimp [w]; linarith
  have hwIoo : w ∈ Set.Ioo u v := ⟨hwu, hwv⟩
  have hfu_le : f u ≤ f w := by
    have htend : Tendsto f (𝓝[>] u) (𝓝 (f u)) :=
      ((hf_cont u (left_mem_Icc.mpr hlt.le)).mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hwv.le))).mono_left
        (nhdsWithin_le_iff.mpr (Ioc_mem_nhdsGT hwu))
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hwu] with x hx
    exact hf_mono ⟨hx.1, hx.2.trans hwv⟩ hwIoo hx.2.le
  have hfw_le : f w ≤ f v := by
    have htend : Tendsto f (𝓝[<] v) (𝓝 (f v)) :=
      ((hf_cont v (right_mem_Icc.mpr hlt.le)).mono
        (Ico_subset_Icc_self.trans (Icc_subset_Icc_left hwu.le))).mono_left
        (nhdsWithin_le_iff.mpr (Ico_mem_nhdsLT hwv))
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT hwv] with y hy
    exact hf_mono hwIoo ⟨hwu.trans hy.1, hy.2⟩ hy.1.le
  exact hfu_le.trans hfw_le

/-- **Finite-Partition Monotonicity Gluing on `Set.Ico a b`**: if `f : ℝ → ℝ` is continuous on
`Set.Ico a b` and monotone on each open subinterval `Set.Ioo (c i.castSucc) (c i.succ)` of a
strictly increasing partition `c : Fin (l + 1) → ℝ` with `c 0 = a` and `c (Fin.last l) = b`, then
`f` is monotone on `Set.Ico a b`. -/
theorem monotoneOn_Ico_of_finite_partition {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Ico a b)) {l : ℕ} {c : Fin (l + 1) → ℝ}
    (hc_mono : StrictMono c) (hc0 : c 0 = a) (hcl : c (Fin.last l) = b)
    (hsub : ∀ i : Fin l, MonotoneOn f (Set.Ioo (c i.castSucc) (c i.succ))) :
    MonotoneOn f (Set.Ico a b) := by
  have hc_ge_a : ∀ j : Fin (l + 1), a ≤ c j := fun j ↦ hc0 ▸ hc_mono.monotone (Fin.zero_le j)
  have hstep : ∀ k : ℕ, (hk : k ≤ l) →
      ∀ u ∈ Set.Ico a b, ∀ v ∈ Set.Ico a b, u ≤ v → v ≤ c ⟨k, Nat.lt_succ_of_le hk⟩ →
        f u ≤ f v := by
    intro k
    induction k with
    | zero =>
      intro hk u hu v _ huv hv0
      have hv_eq : v = a := le_antisymm (hv0.trans_eq hc0) (hu.1.trans huv)
      have hu_eq : u = a := le_antisymm (huv.trans_eq hv_eq) hu.1
      rw [hu_eq, hv_eq]
    | succ k ih =>
      intro hk u hu v hv huv hvk1
      let idx : Fin l := ⟨k, hk⟩
      have hcast : idx.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ := rfl
      have hsucc : idx.succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := rfl
      rcases huv.eq_or_lt with rfl | huv_lt
      · exact le_rfl
      · by_cases hvk : v ≤ c idx.castSucc
        · exact ih (Nat.le_of_lt hk) u hu v hv huv (hcast ▸ hvk)
        · push Not at hvk
          let w : ℝ := max u (c idx.castSucc)
          have huw : u ≤ w := le_max_left _ _
          have hcw : c idx.castSucc ≤ w := le_max_right _ _
          have hwv : w < v := max_lt_iff.mpr ⟨huv_lt, hvk⟩
          have hw_Ico : w ∈ Set.Ico a b := ⟨(hc_ge_a idx.castSucc).trans hcw, hwv.trans hv.2⟩
          have h1 : f u ≤ f w := by
            rcases le_total u (c idx.castSucc) with huc | hcu
            · have hw_eq : w = c idx.castSucc := max_eq_right huc
              exact ih (Nat.le_of_lt hk) u hu w hw_Ico huw (hcast ▸ hw_eq.le)
            · rw [show w = u from max_eq_left hcu]
          have h2 : f w ≤ f v := by
            refine le_of_monotoneOn_Ioo_of_continuousOn hwv.le
              (hf.mono fun z hz ↦ ⟨hw_Ico.1.trans hz.1, lt_of_le_of_lt hz.2 hv.2⟩)
              ((hsub idx).mono fun z hz ↦ ⟨hcw.trans_lt hz.1, hz.2.trans_le (hsucc ▸ hvk1)⟩)
          exact h1.trans h2
  intro x hx y hy hxy
  have hlast : (⟨l, Nat.lt_succ_self l⟩ : Fin (l + 1)) = Fin.last l := rfl
  exact hstep l le_rfl x hx y hy hxy (hlast ▸ hcl ▸ hy.2.le)

/-- **Finite-Partition Antitonicity Gluing on `Set.Ico a b`**: if `f : ℝ → ℝ` is continuous on
`Set.Ico a b` and antitone on each open subinterval `Set.Ioo (c i.castSucc) (c i.succ)` of a
strictly increasing partition `c : Fin (l + 1) → ℝ` with `c 0 = a` and `c (Fin.last l) = b`, then
`f` is antitone on `Set.Ico a b`. -/
theorem antitoneOn_Ico_of_finite_partition {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Ico a b)) {l : ℕ} {c : Fin (l + 1) → ℝ}
    (hc_mono : StrictMono c) (hc0 : c 0 = a) (hcl : c (Fin.last l) = b)
    (hsub : ∀ i : Fin l, AntitoneOn f (Set.Ioo (c i.castSucc) (c i.succ))) :
    AntitoneOn f (Set.Ico a b) := by
  have hmono : MonotoneOn (fun t ↦ -f t) (Set.Ico a b) :=
    monotoneOn_Ico_of_finite_partition hf.neg hc_mono hc0 hcl fun i ↦ (hsub i).neg
  exact fun _ hx _ hy hxy ↦ neg_le_neg_iff.mp (hmono hx hy hxy)

end MonotonicityAndPartitions

/-! ### 5. Concrete `Fin 2` Tie-Point Witnesses -/

section Fin2Witnesses

/-- Concrete tie-point witness on `Fin 2` for `u t = fun i ↦ if i = 0 then t else -t`:
`‖u t‖ = |t|` has left-hand derivative `-1`, right-hand derivative `1`, attains exact equality
`max |-1| |1| = 1 = ‖u'‖` in the supremum-norm bound at `0`, and is not two-sided differentiable
at `0`. -/
theorem norm_pi_fin2_tie_sharpness :
    let u : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else -t
    let u' : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    (∀ t, HasDerivAt u u' t) ∧
      (∀ t, ‖u t‖ = |t|) ∧
      ‖u'‖ = 1 ∧
      HasDerivWithinAt (fun t ↦ ‖u t‖) (-1) (Set.Iio 0) 0 ∧
      HasDerivWithinAt (fun t ↦ ‖u t‖) 1 (Set.Ioi 0) 0 ∧
      max |(-1 : ℝ)| |(1 : ℝ)| = ‖u'‖ ∧
      ¬ DifferentiableAt ℝ (fun t ↦ ‖u t‖) 0 := by
  dsimp only
  let u : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else -t
  let u' : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hu_deriv : ∀ t, HasDerivAt u u' t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, u, u']
      exact hasDerivAt_id' t
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, u, u']
      exact (hasDerivAt_id' t).neg
  have hu_norm : ∀ t, ‖u t‖ = |t| := by
    intro t
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (abs_nonneg t)]
      intro i
      fin_cases i <;> simp [u]
    · simpa [u] using norm_le_pi_norm (u t) 0
  have hu'_norm : ‖u'‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> simp [u']
    · simpa [u'] using norm_le_pi_norm u' 0
  have hfun : (fun t ↦ ‖u t‖) = (abs : ℝ → ℝ) := funext hu_norm
  have hdL : HasDerivWithinAt (fun t ↦ ‖u t‖) (-1) (Set.Iio 0) 0 := by
    rw [hfun]
    simpa using hasDerivWithinAt_abs_Iio_of_hasDerivAt (hasDerivAt_id (0 : ℝ))
  have hdR : HasDerivWithinAt (fun t ↦ ‖u t‖) 1 (Set.Ioi 0) 0 := by
    rw [hfun]
    simpa using hasDerivWithinAt_abs_Ioi_of_hasDerivAt (hasDerivAt_id (0 : ℝ))
  refine ⟨hu_deriv, hu_norm, hu'_norm, hdL, hdR, ?_, ?_⟩
  · rw [hu'_norm]; norm_num
  · rw [hfun]; exact not_differentiableAt_abs_zero

/-- Concrete tie-point witness on `Fin 2` for `u t = fun i ↦ if i = 0 then t else -t`:
the span oscillation `sup' (u t) - inf' (u t) = 2 * |t|` has left-hand derivative `-2`, right-hand
derivative `2`, attains exact equality `max |-2| |2| = 2 = sup' u' - inf' u'` at `0`, and is not
two-sided differentiable at `0`. -/
theorem span_pi_fin2_tie_sharpness :
    let u : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else -t
    let u' : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    (∀ t, HasDerivAt u u' t) ∧
      (∀ t, Finset.univ.sup' Finset.univ_nonempty (u t) -
        Finset.univ.inf' Finset.univ_nonempty (u t) = 2 * |t|) ∧
      Finset.univ.sup' Finset.univ_nonempty u' -
        Finset.univ.inf' Finset.univ_nonempty u' = 2 ∧
      HasDerivWithinAt
        (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
          Finset.univ.inf' Finset.univ_nonempty (u t)) (-2) (Set.Iio 0) 0 ∧
      HasDerivWithinAt
        (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
          Finset.univ.inf' Finset.univ_nonempty (u t)) 2 (Set.Ioi 0) 0 ∧
      max |(-2 : ℝ)| |(2 : ℝ)| =
        Finset.univ.sup' Finset.univ_nonempty u' -
          Finset.univ.inf' Finset.univ_nonempty u' ∧
      ¬ DifferentiableAt ℝ
        (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
          Finset.univ.inf' Finset.univ_nonempty (u t)) 0 := by
  dsimp only
  let u : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else -t
  let u' : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hu_deriv : ∀ t, HasDerivAt u u' t := norm_pi_fin2_tie_sharpness.1
  have hsup_t : ∀ t, Finset.univ.sup' Finset.univ_nonempty (u t) = |t| := by
    intro t
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i
      · simp [u, le_abs_self]
      · simp [u, neg_le_abs]
    · rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        exact Finset.le_sup'_of_le (u t) (Finset.mem_univ 0) (by simp [u])
      · rw [abs_of_nonpos ht]
        exact Finset.le_sup'_of_le (u t) (Finset.mem_univ 1) (by simp [u])
  have hinf_t : ∀ t, Finset.univ.inf' Finset.univ_nonempty (u t) = -|t| := by
    intro t
    apply le_antisymm
    · rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        exact Finset.inf'_le_of_le (u t) (Finset.mem_univ 1) (by simp [u])
      · rw [abs_of_nonpos ht]
        exact Finset.inf'_le_of_le (u t) (Finset.mem_univ 0) (by simp [u, neg_neg])
    · rw [Finset.le_inf'_iff]
      intro i _
      fin_cases i
      · simp [u, neg_abs_le]
      · simp [u, le_abs_self]
  have hspan_t : ∀ t, Finset.univ.sup' Finset.univ_nonempty (u t) -
      Finset.univ.inf' Finset.univ_nonempty (u t) = 2 * |t| := by
    intro t
    rw [hsup_t, hinf_t]
    ring
  have hspan_u' : Finset.univ.sup' Finset.univ_nonempty u' -
      Finset.univ.inf' Finset.univ_nonempty u' = 2 := by
    simpa [u, u'] using hspan_t 1
  have hfun : (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
      Finset.univ.inf' Finset.univ_nonempty (u t)) = fun t ↦ 2 * |t| :=
    funext hspan_t
  have hdL : HasDerivWithinAt
      (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
        Finset.univ.inf' Finset.univ_nonempty (u t)) (-2) (Set.Iio 0) 0 := by
    rw [hfun]
    have h1 := (hasDerivWithinAt_abs_Iio_of_hasDerivAt (hasDerivAt_id (0 : ℝ))).const_mul 2
    exact h1.congr_deriv (by norm_num)
  have hdR : HasDerivWithinAt
      (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (u t) -
        Finset.univ.inf' Finset.univ_nonempty (u t)) 2 (Set.Ioi 0) 0 := by
    rw [hfun]
    have h1 := (hasDerivWithinAt_abs_Ioi_of_hasDerivAt (hasDerivAt_id (0 : ℝ))).const_mul 2
    exact h1.congr_deriv (by norm_num)
  refine ⟨hu_deriv, hspan_t, hspan_u', hdL, hdR, ?_, ?_⟩
  · rw [hspan_u']; norm_num
  · intro hdiff
    rw [hfun] at hdiff
    have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have hhalf := hdiff.const_mul (1 / 2 : ℝ)
      exact hhalf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by dsimp; ring)
    exact not_differentiableAt_abs_zero habs

end Fin2Witnesses

end Real
