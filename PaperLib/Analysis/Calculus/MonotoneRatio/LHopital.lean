/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Darboux Sign Permanence and the Monotone l'Hôpital Rule

This module develops the Anderson--Vamanamurthy--Vuorinen **monotone l'Hôpital rule** for real
functions on bounded intervals without assuming continuity of derivatives. Using Darboux's
intermediate value property for derivatives (`PaperLib.Real.deriv_pos_or_deriv_neg_of_ne_zero`), a
differentiable denominator `g` whose derivative never vanishes on `(a, b)` is strictly monotone on
`[a, b]`, so adjacent chord increments `g x - g a` and `g y - g x` share the same strict sign.
Combining Cauchy's mean value theorem on `[a, x]` and `[x, y]` with the positive-weight mediant
identity `(A + B) / (u + v) - A / u = (v / (u + v)) * (B / v - A / u)` transfers weak and strict
monotonicity (both increasing and decreasing) from `x ↦ deriv f x / deriv g x` on `(a, b)` to the
left-endpoint chord quotient `x ↦ (f x - f a) / (g x - g a)` (including the origin-vanishing ratio
`x ↦ f x / g x` when `f a = 0` and `g a = 0`) and, by reflection, to the right-endpoint chord
quotient `x ↦ (f x - f b) / (g x - g b)`. We also establish one- and two-sided endpoint extensions
under within-interval continuity and exhibit a smooth polynomial counterexample showing that
`deriv g x ≠ 0` throughout `(a, b)` is indispensable even when `g x - g a ≠ 0` on `(a, b)` and
`deriv f / deriv g` extends smoothly and strictly monotonically across an interior critical point.

## Main declarations

* `PaperLib.Real.deriv_pos_or_deriv_neg_of_ne_zero`,
  `PaperLib.Real.strictMonoOn_or_strictAntiOn_Icc_of_deriv_ne_zero`,
  `PaperLib.Real.sub_ne_zero_of_deriv_ne_zero`: Darboux sign permanence on `(a, b)` and resulting
  strict monotonicity and nonvanishing chord differences on `[a, b]`.
* `PaperLib.Real.mediant_sub_div_of_same_sign`: positive-weight mediant difference identity
  `(A + B) / (u + v) - A / u = (v / (u + v)) * (B / v - A / u)` with `0 < v / (u + v) < 1` for
  same-sign increments `u, v`.
* `PaperLib.Real.monotoneOn_div_sub_left_of_deriv_div`,
  `PaperLib.Real.antitoneOn_div_sub_left_of_deriv_div`,
  `PaperLib.Real.strictMonoOn_div_sub_left_of_deriv_div`,
  `PaperLib.Real.strictAntiOn_div_sub_left_of_deriv_div`:
  Anderson--Vamanamurthy--Vuorinen monotone l'Hôpital rule at the left endpoint `a` in all four
  monotonicity modes.
* `PaperLib.Real.monotoneOn_div_of_deriv_div`, `PaperLib.Real.antitoneOn_div_of_deriv_div`,
  `PaperLib.Real.strictMonoOn_div_of_deriv_div`, `PaperLib.Real.strictAntiOn_div_of_deriv_div`:
  specialization of the left-endpoint monotone l'Hôpital rule to `x ↦ f x / g x` when `f a = 0`
  and `g a = 0`.
* `PaperLib.Real.monotoneOn_div_sub_right_of_deriv_div`,
  `PaperLib.Real.antitoneOn_div_sub_right_of_deriv_div`,
  `PaperLib.Real.strictMonoOn_div_sub_right_of_deriv_div`,
  `PaperLib.Real.strictAntiOn_div_sub_right_of_deriv_div`,
  `PaperLib.Real.monotoneOn_div_of_deriv_div_right`,
  `PaperLib.Real.antitoneOn_div_of_deriv_div_right`,
  `PaperLib.Real.strictMonoOn_div_of_deriv_div_right`,
  `PaperLib.Real.strictAntiOn_div_of_deriv_div_right`:
  Anderson--Vamanamurthy--Vuorinen monotone l'Hôpital rule at the right endpoint `b` and its
  `f b = 0`, `g b = 0` specialization in all four monotonicity modes.
* `PaperLib.Real.monotoneOn_div_of_deriv_div_chain`,
  `PaperLib.Real.antitoneOn_div_of_deriv_div_chain`,
  `PaperLib.Real.strictMonoOn_div_of_deriv_div_chain`,
  `PaperLib.Real.strictAntiOn_div_of_deriv_div_chain`: iterated monotone l'Hôpital rule
  propagating monotonicity along an `n`-step chain of vanishing pairs.
* `PaperLib.Real.monotoneOn_Ioc_of_monotoneOn_Ioo`,
  `PaperLib.Real.antitoneOn_Ioc_of_antitoneOn_Ioo`,
  `PaperLib.Real.strictMonoOn_Ioc_of_strictMonoOn_Ioo`,
  `PaperLib.Real.strictAntiOn_Ioc_of_strictAntiOn_Ioo`,
  `PaperLib.Real.monotoneOn_Ico_of_monotoneOn_Ioo`,
  `PaperLib.Real.antitoneOn_Ico_of_antitoneOn_Ioo`,
  `PaperLib.Real.strictMonoOn_Ico_of_strictMonoOn_Ioo`,
  `PaperLib.Real.strictAntiOn_Ico_of_strictAntiOn_Ioo`,
  `PaperLib.Real.monotoneOn_Icc_of_monotoneOn_Ioo`,
  `PaperLib.Real.antitoneOn_Icc_of_antitoneOn_Ioo`,
  `PaperLib.Real.strictMonoOn_Icc_of_strictMonoOn_Ioo`,
  `PaperLib.Real.strictAntiOn_Icc_of_strictAntiOn_Ioo`:
  extension of weak and strict monotonicity from `(a, b)` to `(a, b]`, `[a, b)`, and `[a, b]` under
  within-interval endpoint continuity.
* `PaperLib.Real.monotoneOn_div_sub_of_tendsto_nhdsGT`,
  `PaperLib.Real.antitoneOn_div_sub_of_tendsto_nhdsGT`,
  `PaperLib.Real.strictMonoOn_div_sub_of_tendsto_nhdsGT`,
  `PaperLib.Real.strictAntiOn_div_sub_of_tendsto_nhdsGT`,
  `PaperLib.Real.monotoneOn_div_of_tendsto_nhdsGT_zero`,
  `PaperLib.Real.antitoneOn_div_of_tendsto_nhdsGT_zero`,
  `PaperLib.Real.strictMonoOn_div_of_tendsto_nhdsGT_zero`,
  `PaperLib.Real.strictAntiOn_div_of_tendsto_nhdsGT_zero`,
  `PaperLib.Real.monotoneOn_div_sub_of_tendsto_nhdsLT`,
  `PaperLib.Real.antitoneOn_div_sub_of_tendsto_nhdsLT`,
  `PaperLib.Real.strictMonoOn_div_sub_of_tendsto_nhdsLT`,
  `PaperLib.Real.strictAntiOn_div_sub_of_tendsto_nhdsLT`,
  `PaperLib.Real.monotoneOn_div_of_tendsto_nhdsLT_zero`,
  `PaperLib.Real.antitoneOn_div_of_tendsto_nhdsLT_zero`,
  `PaperLib.Real.strictMonoOn_div_of_tendsto_nhdsLT_zero`,
  `PaperLib.Real.strictAntiOn_div_of_tendsto_nhdsLT_zero`:
  open-interval `(a, b)` monotone l'Hôpital rules under one-sided endpoint limits
  `Tendsto f (𝓝[>] a) (𝓝 Lf)` / `Tendsto f (𝓝[<] b) (𝓝 Lf)` and zero-limit specializations.
* `PaperLib.Real.monotoneOn_div_sub_Ioi_of_tendsto_nhdsGT`,
  `PaperLib.Real.antitoneOn_div_sub_Ioi_of_tendsto_nhdsGT`,
  `PaperLib.Real.strictMonoOn_div_sub_Ioi_of_tendsto_nhdsGT`,
  `PaperLib.Real.strictAntiOn_div_sub_Ioi_of_tendsto_nhdsGT`,
  `PaperLib.Real.monotoneOn_div_Ioi_of_tendsto_nhdsGT_zero`,
  `PaperLib.Real.antitoneOn_div_Ioi_of_tendsto_nhdsGT_zero`,
  `PaperLib.Real.strictMonoOn_div_Ioi_of_tendsto_nhdsGT_zero`,
  `PaperLib.Real.strictAntiOn_div_Ioi_of_tendsto_nhdsGT_zero`,
  `PaperLib.Real.monotoneOn_div_Ioi_of_zero`,
  `PaperLib.Real.antitoneOn_div_Ioi_of_zero`,
  `PaperLib.Real.strictMonoOn_div_Ioi_of_zero`,
  `PaperLib.Real.strictAntiOn_div_Ioi_of_zero`:
  half-line `(a, ∞)` monotone l'Hôpital rules under right-endpoint limits or right-continuity
  with vanishing at `a`.
* `PaperLib.Real.superadditive_of_monotoneOn_div_id`,
  `PaperLib.Real.strictSuperadditive_of_strictMonoOn_div_id`,
  `PaperLib.Real.subadditive_of_antitoneOn_div_id`,
  `PaperLib.Real.strictSubadditive_of_strictAntiOn_div_id`,
  `PaperLib.Real.superadditive_Ioi_of_monotoneOn_div_id`,
  `PaperLib.Real.strictSuperadditive_Ioi_of_strictMonoOn_div_id`,
  `PaperLib.Real.subadditive_Ioi_of_antitoneOn_div_id`,
  `PaperLib.Real.strictSubadditive_Ioi_of_strictAntiOn_div_id`:
  quotient-monotonicity superadditivity and subadditivity criteria on subsets of `(0, ∞)` and on
  `(0, ∞)`.
* `PaperLib.Real.deriv_zero_sharpness_cubic_quad`,
  `PaperLib.Real.exists_not_monotoneOn_div_sub_left_of_deriv_zero`: explicit smooth
  cubic-over-quadratic counterexample on `[-2, 3 / 2]` and existential sharpness witness showing
  that a single interior zero of `deriv g` can destroy both monotonicity and antitonicity of
  `x ↦ (f x - f a) / (g x - g a)` on `(a, b)` even when `0 < g x - g a` on `(a, b]` and
  `x ↦ deriv f x / deriv g x` extends continuously across the critical point to a strictly
  increasing function on `(a, b)`.

## References

* Christophe Chesneau, Marko Kostic, Branko Malesevic, Bojan Banjac, Yogesh J. Bagul, *New
  Refinements of Cusa-Huygens inequality*, arXiv:2009.01688 (2020) (source licensed under CC BY
  4.0).
-/

public section

open Filter Real Set
open scoped Topology

namespace PaperLib.Real

/-! ### Darboux Sign Permanence and Nonvanishing Chord Increments -/

/-- **Darboux sign permanence**: if `g` is differentiable on `(a, b)` and `deriv g` never vanishes
on `(a, b)`, then either `deriv g` is strictly positive throughout `(a, b)` or `deriv g` is
strictly negative throughout `(a, b)`, without assuming continuity of `deriv g`. -/
theorem deriv_pos_or_deriv_neg_of_ne_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg : DifferentiableOn ℝ g (Set.Ioo a b))
    (hne : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, 0 < deriv g x) ∨ (∀ x ∈ Set.Ioo a b, deriv g x < 0) := by
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivWithinAt g (deriv g x) (Set.Ioo a b) x := fun x hx ↦
    ((hg x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.hasDerivWithinAt
  exact (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b) hderiv hne).symm

/-- If `a < b` and `g` is continuous on `[a, b]`, differentiable on `(a, b)`, and has nonvanishing
derivative on `(a, b)`, then `g` is either strictly increasing on `[a, b]` or strictly decreasing
on `[a, b]`. -/
theorem strictMonoOn_or_strictAntiOn_Icc_of_deriv_ne_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hgc : ContinuousOn g (Set.Icc a b))
    (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hne : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) :
    StrictMonoOn g (Set.Icc a b) ∨ StrictAntiOn g (Set.Icc a b) := by
  have hm_mem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne (hne _ hm_mem) with hmid_neg | hmid_pos
  · right
    have hneg : ∀ x ∈ Set.Ioo a b, deriv g x < 0 :=
      (deriv_pos_or_deriv_neg_of_ne_zero hgd hne).resolve_left fun hpos ↦
        (hmid_neg.trans (hpos _ hm_mem)).false
    exact strictAntiOn_of_deriv_neg (convex_Icc a b) hgc fun x hx ↦
      hneg x (interior_Icc (a := a) (b := b) ▸ hx)
  · left
    have hpos : ∀ x ∈ Set.Ioo a b, 0 < deriv g x :=
      (deriv_pos_or_deriv_neg_of_ne_zero hgd hne).resolve_right fun hneg ↦
        ((hneg _ hm_mem).trans hmid_pos).false
    exact strictMonoOn_of_deriv_pos (convex_Icc a b) hgc fun x hx ↦
      hpos x (interior_Icc (a := a) (b := b) ▸ hx)

/-- If `g` is continuous on `[a, b]`, differentiable on `(a, b)`, and satisfies `deriv g x ≠ 0` on
`(a, b)`, then `g x - g y ≠ 0` for any distinct points `x, y ∈ [a, b]`. -/
theorem sub_ne_zero_of_deriv_ne_zero {g : ℝ → ℝ} {a b : ℝ}
    (hgc : ContinuousOn g (Set.Icc a b))
    (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hne : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≠ y) :
    g x - g y ≠ 0 := by
  have hab : a < b := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact (hx.1.trans_lt hlt).trans_le hy.2
    · exact (hy.1.trans_lt hgt).trans_le hx.2
  rcases strictMonoOn_or_strictAntiOn_Icc_of_deriv_ne_zero hab hgc hgd hne with hmono | hanti
  · exact sub_ne_zero.mpr (hmono.injOn.ne hx hy hxy)
  · exact sub_ne_zero.mpr (hanti.injOn.ne hx hy hxy)

/-! ### Mediant Identity and Cauchy Mean-Value Decomposition -/

/-- **Mediant difference identity for same-sign increments**: if `u` and `v` are either both
strictly positive or both strictly negative, then `u ≠ 0`, `v ≠ 0`, `u + v ≠ 0`, the convex weight
`v / (u + v)` lies strictly in `(0, 1)`, and
`(A + B) / (u + v) - A / u = (v / (u + v)) * (B / v - A / u)`. -/
theorem mediant_sub_div_of_same_sign {A B u v : ℝ}
    (huv : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0)) :
    u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ 0 < v / (u + v) ∧ v / (u + v) < 1 ∧
      (A + B) / (u + v) - A / u = (v / (u + v)) * (B / v - A / u) := by
  have hsigns : u ≠ 0 ∧ v ≠ 0 ∧ u + v ≠ 0 ∧ 0 < v / (u + v) ∧ v / (u + v) < 1 := by
    rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine ⟨hu.ne', hv.ne', by linarith, div_pos hv (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith)⟩
    · refine ⟨hu.ne, hv.ne, by linarith, div_pos_of_neg_of_neg hv (by linarith),
        (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
  rcases hsigns with ⟨hu, hv, huv_ne, hpos, hlt⟩
  refine ⟨hu, hv, huv_ne, hpos, hlt, ?_⟩
  field_simp [hu, hv, huv_ne]
  ring

private lemma exists_deriv_div_decomp_left {f g : ℝ → ℝ} {a b x y : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t ≠ 0)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (hxy : x < y) :
    ∃ ξ₁ ∈ Set.Ioo a b, ∃ ξ₂ ∈ Set.Ioo a b, ∃ lam : ℝ,
      ξ₁ < ξ₂ ∧ 0 < lam ∧
      (f y - f a) / (g y - g a) - (f x - f a) / (g x - g a) =
        lam * (deriv f ξ₂ / deriv g ξ₂ - deriv f ξ₁ / deriv g ξ₁) := by
  have hab : a < b := hx.1.trans hx.2
  have hax_sub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2.le
  have hxy_sub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1.le hy.2.le
  have hax_oo : Set.Ioo a x ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right hx.2.le
  have hxy_oo : Set.Ioo x y ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo hx.1.le hy.2.le
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab.le
  have hx_mem : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx
  have hy_mem : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy
  have huv : (0 < g x - g a ∧ 0 < g y - g x) ∨ (g x - g a < 0 ∧ g y - g x < 0) := by
    rcases strictMonoOn_or_strictAntiOn_Icc_of_deriv_ne_zero hab hgc hgd hg' with hmono | hanti
    · exact Or.inl ⟨sub_pos.mpr (hmono ha_mem hx_mem hx.1), sub_pos.mpr (hmono hx_mem hy_mem hxy)⟩
    · exact Or.inr ⟨sub_neg.mpr (hanti ha_mem hx_mem hx.1), sub_neg.mpr (hanti hx_mem hy_mem hxy)⟩
  obtain ⟨hu, hv, _, hlam, _, hmed⟩ :=
    mediant_sub_div_of_same_sign (A := f x - f a) (B := f y - f x) huv
  obtain ⟨ξ₁, hξ₁_ax, hcmvt₁⟩ := exists_ratio_deriv_eq_ratio_slope f hx.1
    (hfc.mono hax_sub) (hfd.mono hax_oo) g (hgc.mono hax_sub) (hgd.mono hax_oo)
  obtain ⟨ξ₂, hξ₂_xy, hcmvt₂⟩ := exists_ratio_deriv_eq_ratio_slope f hxy
    (hfc.mono hxy_sub) (hfd.mono hxy_oo) g (hgc.mono hxy_sub) (hgd.mono hxy_oo)
  have hξ₁ : ξ₁ ∈ Set.Ioo a b := hax_oo hξ₁_ax
  have hξ₂ : ξ₂ ∈ Set.Ioo a b := hxy_oo hξ₂_xy
  have hgξ₁ : deriv g ξ₁ ≠ 0 := hg' ξ₁ hξ₁
  have hgξ₂ : deriv g ξ₂ ≠ 0 := hg' ξ₂ hξ₂
  have hslope₁ : (f x - f a) / (g x - g a) = deriv f ξ₁ / deriv g ξ₁ := by
    rw [div_eq_div_iff hu hgξ₁]
    linarith [hcmvt₁]
  have hslope₂ : (f y - f x) / (g y - g x) = deriv f ξ₂ / deriv g ξ₂ := by
    rw [div_eq_div_iff hv hgξ₂]
    linarith [hcmvt₂]
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, (g y - g x) / ((g x - g a) + (g y - g x)),
    hξ₁_ax.2.trans hξ₂_xy.1, hlam, ?_⟩
  have hadd_f : (f x - f a) + (f y - f x) = f y - f a := by ring
  have hadd_g : (g x - g a) + (g y - g x) = g y - g a := by ring
  rw [← hadd_f, ← hadd_g, hmed, hadd_g, hslope₁, hslope₂]

/-! ### Left-Endpoint Monotone l'Hôpital Rule -/

/-- **Monotone l'Hôpital rule (left endpoint, nondecreasing)**: if `f` and `g` are continuous on
`[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is nondecreasing on `(a, b)`, then `x ↦ (f x - f a) / (g x - g a)` is
nondecreasing on `(a, b)`. -/
theorem monotoneOn_div_sub_left_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ (f x - f a) / (g x - g a)) (Set.Ioo a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
    exists_deriv_div_decomp_left hfc hgc hfd hgd hg' hx hy hlt
  exact sub_nonneg.mp (heq ▸ mul_nonneg hlam.le (sub_nonneg.mpr (hmono hξ₁ hξ₂ hξ_lt.le)))

/-- **Monotone l'Hôpital rule (left endpoint, nonincreasing)**: if `f` and `g` are continuous on
`[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is nonincreasing on `(a, b)`, then `x ↦ (f x - f a) / (g x - g a)` is
nonincreasing on `(a, b)`. -/
theorem antitoneOn_div_sub_left_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ (f x - f a) / (g x - g a)) (Set.Ioo a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
    exists_deriv_div_decomp_left hfc hgc hfd hgd hg' hx hy hlt
  exact sub_nonpos.mp
    (heq ▸ mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr (hanti hξ₁ hξ₂ hξ_lt.le)))

/-- **Monotone l'Hôpital rule (left endpoint, strictly increasing)**: if `f` and `g` are continuous
on `[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is strictly increasing on `(a, b)`, then
`x ↦ (f x - f a) / (g x - g a)` is strictly increasing on `(a, b)`. -/
theorem strictMonoOn_div_sub_left_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ (f x - f a) / (g x - g a)) (Set.Ioo a b) := by
  intro x hx y hy hlt
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
    exists_deriv_div_decomp_left hfc hgc hfd hgd hg' hx hy hlt
  exact sub_pos.mp (heq ▸ mul_pos hlam (sub_pos.mpr (hmono hξ₁ hξ₂ hξ_lt)))

/-- **Monotone l'Hôpital rule (left endpoint, strictly decreasing)**: if `f` and `g` are continuous
on `[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is strictly decreasing on `(a, b)`, then
`x ↦ (f x - f a) / (g x - g a)` is strictly decreasing on `(a, b)`. -/
theorem strictAntiOn_div_sub_left_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ (f x - f a) / (g x - g a)) (Set.Ioo a b) := by
  intro x hx y hy hlt
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
    exists_deriv_div_decomp_left hfc hgc hfd hgd hg' hx hy hlt
  exact sub_neg.mp (heq ▸ mul_neg_of_pos_of_neg hlam (sub_neg.mpr (hanti hξ₁ hξ₂ hξ_lt)))

/-- **Monotone l'Hôpital rule (origin-vanishing ratio, nondecreasing)**: if `f` and `g` are
continuous on `[a, b]`, vanish at `a`, and are differentiable on `(a, b)` with `deriv g x ≠ 0` on
`(a, b)`, and if `x ↦ deriv f x / deriv g x` is nondecreasing on `(a, b)`, then `x ↦ f x / g x` is
nondecreasing on `(a, b)`. -/
theorem monotoneOn_div_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) (hfa : f a = 0) (hga : g a = 0)
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [hfa, hga, sub_zero] using
    monotoneOn_div_sub_left_of_deriv_div hfc hgc hfd hgd hg' hmono

/-- **Monotone l'Hôpital rule (origin-vanishing ratio, nonincreasing)**: if `f` and `g` are
continuous on `[a, b]`, vanish at `a`, and are differentiable on `(a, b)` with `deriv g x ≠ 0` on
`(a, b)`, and if `x ↦ deriv f x / deriv g x` is nonincreasing on `(a, b)`, then `x ↦ f x / g x` is
nonincreasing on `(a, b)`. -/
theorem antitoneOn_div_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) (hfa : f a = 0) (hga : g a = 0)
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [hfa, hga, sub_zero] using
    antitoneOn_div_sub_left_of_deriv_div hfc hgc hfd hgd hg' hanti

/-- **Monotone l'Hôpital rule (origin-vanishing ratio, strictly increasing)**: if `f` and `g` are
continuous on `[a, b]`, vanish at `a`, and are differentiable on `(a, b)` with `deriv g x ≠ 0` on
`(a, b)`, and if `x ↦ deriv f x / deriv g x` is strictly increasing on `(a, b)`, then
`x ↦ f x / g x` is strictly increasing on `(a, b)`. -/
theorem strictMonoOn_div_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) (hfa : f a = 0) (hga : g a = 0)
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [hfa, hga, sub_zero] using
    strictMonoOn_div_sub_left_of_deriv_div hfc hgc hfd hgd hg' hmono

/-- **Monotone l'Hôpital rule (origin-vanishing ratio, strictly decreasing)**: if `f` and `g` are
continuous on `[a, b]`, vanish at `a`, and are differentiable on `(a, b)` with `deriv g x ≠ 0` on
`(a, b)`, and if `x ↦ deriv f x / deriv g x` is strictly decreasing on `(a, b)`, then
`x ↦ f x / g x` is strictly decreasing on `(a, b)`. -/
theorem strictAntiOn_div_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) (hfa : f a = 0) (hga : g a = 0)
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [hfa, hga, sub_zero] using
    strictAntiOn_div_sub_left_of_deriv_div hfc hgc hfd hgd hg' hanti

/-! ### Right-Endpoint Monotone l'Hôpital Rule -/

private lemma exists_deriv_div_decomp_right {f g : ℝ → ℝ} {a b x y : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t ≠ 0)
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (hxy : x < y) :
    ∃ ξ₁ ∈ Set.Ioo a b, ∃ ξ₂ ∈ Set.Ioo a b, ∃ lam : ℝ,
      ξ₁ < ξ₂ ∧ 0 < lam ∧
      (f y - f b) / (g y - g b) - (f x - f b) / (g x - g b) =
        lam * (deriv f ξ₂ / deriv g ξ₂ - deriv f ξ₁ / deriv g ξ₁) := by
  have hmaps_cc : Set.MapsTo Neg.neg (Set.Icc (-b) (-a)) (Set.Icc a b) := fun t ht ↦
    ⟨le_neg.mp ht.2, neg_le.mp ht.1⟩
  have hmaps_oo : Set.MapsTo Neg.neg (Set.Ioo (-b) (-a)) (Set.Ioo a b) := fun t ht ↦
    ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
  have hfc' : ContinuousOn (fun t ↦ f (-t)) (Set.Icc (-b) (-a)) :=
    hfc.comp continuous_neg.continuousOn hmaps_cc
  have hgc' : ContinuousOn (fun t ↦ g (-t)) (Set.Icc (-b) (-a)) :=
    hgc.comp continuous_neg.continuousOn hmaps_cc
  have hderiv_neg : ∀ {h : ℝ → ℝ}, DifferentiableOn ℝ h (Set.Ioo a b) →
      ∀ t ∈ Set.Ioo (-b) (-a), HasDerivAt (fun s ↦ h (-s)) (-deriv h (-t)) t := by
    intro h hhd t ht
    have hdiff : DifferentiableAt ℝ h (-t) :=
      (hhd (-t) (hmaps_oo ht)).differentiableAt (isOpen_Ioo.mem_nhds (hmaps_oo ht))
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hdiff.hasDerivAt.comp t (hasDerivAt_neg t)
  have hfd' : DifferentiableOn ℝ (fun t ↦ f (-t)) (Set.Ioo (-b) (-a)) := fun t ht ↦
    (hderiv_neg hfd t ht).differentiableAt.differentiableWithinAt
  have hgd' : DifferentiableOn ℝ (fun t ↦ g (-t)) (Set.Ioo (-b) (-a)) := fun t ht ↦
    (hderiv_neg hgd t ht).differentiableAt.differentiableWithinAt
  have hg'_neg : ∀ t ∈ Set.Ioo (-b) (-a), deriv (fun s ↦ g (-s)) t ≠ 0 := fun t ht ↦ by
    rw [(hderiv_neg hgd t ht).deriv]
    exact neg_ne_zero.mpr (hg' (-t) (hmaps_oo ht))
  have hy_neg : -y ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩
  have hx_neg : -x ∈ Set.Ioo (-b) (-a) := ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩
  obtain ⟨η₁, hη₁, η₂, hη₂, lam, hη_lt, hlam, heq⟩ :=
    exists_deriv_div_decomp_left hfc' hgc' hfd' hgd' hg'_neg hy_neg hx_neg (neg_lt_neg hxy)
  refine ⟨-η₂, hmaps_oo hη₂, -η₁, hmaps_oo hη₁, lam, neg_lt_neg hη_lt, hlam, ?_⟩
  have hr₁ : deriv (fun s ↦ f (-s)) η₁ / deriv (fun s ↦ g (-s)) η₁ =
      deriv f (-η₁) / deriv g (-η₁) := by
    rw [(hderiv_neg hfd η₁ hη₁).deriv, (hderiv_neg hgd η₁ hη₁).deriv, neg_div_neg_eq]
  have hr₂ : deriv (fun s ↦ f (-s)) η₂ / deriv (fun s ↦ g (-s)) η₂ =
      deriv f (-η₂) / deriv g (-η₂) := by
    rw [(hderiv_neg hfd η₂ hη₂).deriv, (hderiv_neg hgd η₂ hη₂).deriv, neg_div_neg_eq]
  simp only [neg_neg] at heq
  rw [hr₁, hr₂] at heq
  linarith

/-- **Monotone l'Hôpital rule (right endpoint, nondecreasing)**: if `f` and `g` are continuous on
`[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is nondecreasing on `(a, b)`, then `x ↦ (f x - f b) / (g x - g b)` is
nondecreasing on `(a, b)`. -/
theorem monotoneOn_div_sub_right_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ (f x - f b) / (g x - g b)) (Set.Ioo a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
    exists_deriv_div_decomp_right hfc hgc hfd hgd hg' hx hy hlt
  exact sub_nonneg.mp (heq ▸ mul_nonneg hlam.le (sub_nonneg.mpr (hmono hξ₁ hξ₂ hξ_lt.le)))

/-- **Monotone l'Hôpital rule (right endpoint, nonincreasing)**: if `f` and `g` are continuous on
`[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is nonincreasing on `(a, b)`, then `x ↦ (f x - f b) / (g x - g b)` is
nonincreasing on `(a, b)`. -/
theorem antitoneOn_div_sub_right_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ (f x - f b) / (g x - g b)) (Set.Ioo a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
    exists_deriv_div_decomp_right hfc hgc hfd hgd hg' hx hy hlt
  exact sub_nonpos.mp
    (heq ▸ mul_nonpos_of_nonneg_of_nonpos hlam.le (sub_nonpos.mpr (hanti hξ₁ hξ₂ hξ_lt.le)))

/-- **Monotone l'Hôpital rule (right endpoint, strictly increasing)**: if `f` and `g` are continuous
on `[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is strictly increasing on `(a, b)`, then
`x ↦ (f x - f b) / (g x - g b)` is strictly increasing on `(a, b)`. -/
theorem strictMonoOn_div_sub_right_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ (f x - f b) / (g x - g b)) (Set.Ioo a b) := by
  intro x hx y hy hlt
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
    exists_deriv_div_decomp_right hfc hgc hfd hgd hg' hx hy hlt
  exact sub_pos.mp (heq ▸ mul_pos hlam (sub_pos.mpr (hmono hξ₁ hξ₂ hξ_lt)))

/-- **Monotone l'Hôpital rule (right endpoint, strictly decreasing)**: if `f` and `g` are continuous
on `[a, b]` and differentiable on `(a, b)` with `deriv g x ≠ 0` on `(a, b)`, and if
`x ↦ deriv f x / deriv g x` is strictly decreasing on `(a, b)`, then
`x ↦ (f x - f b) / (g x - g b)` is strictly decreasing on `(a, b)`. -/
theorem strictAntiOn_div_sub_right_of_deriv_div {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ (f x - f b) / (g x - g b)) (Set.Ioo a b) := by
  intro x hx y hy hlt
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, lam, hξ_lt, hlam, heq⟩ :=
    exists_deriv_div_decomp_right hfc hgc hfd hgd hg' hx hy hlt
  exact sub_neg.mp (heq ▸ mul_neg_of_pos_of_neg hlam (sub_neg.mpr (hanti hξ₁ hξ₂ hξ_lt)))

/-- **Monotone l'Hôpital rule (right-endpoint vanishing ratio, nondecreasing)**: if `f` and `g` are
continuous on `[a, b]`, vanish at `b`, and are differentiable on `(a, b)` with `deriv g x ≠ 0` on
`(a, b)`, and if `x ↦ deriv f x / deriv g x` is nondecreasing on `(a, b)`, then `x ↦ f x / g x` is
nondecreasing on `(a, b)`. -/
theorem monotoneOn_div_of_deriv_div_right {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) (hfb : f b = 0) (hgb : g b = 0)
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [hfb, hgb, sub_zero] using
    monotoneOn_div_sub_right_of_deriv_div hfc hgc hfd hgd hg' hmono

/-- **Monotone l'Hôpital rule (right-endpoint vanishing ratio, nonincreasing)**: if `f` and `g` are
continuous on `[a, b]`, vanish at `b`, and are differentiable on `(a, b)` with `deriv g x ≠ 0` on
`(a, b)`, and if `x ↦ deriv f x / deriv g x` is nonincreasing on `(a, b)`, then `x ↦ f x / g x` is
nonincreasing on `(a, b)`. -/
theorem antitoneOn_div_of_deriv_div_right {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) (hfb : f b = 0) (hgb : g b = 0)
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [hfb, hgb, sub_zero] using
    antitoneOn_div_sub_right_of_deriv_div hfc hgc hfd hgd hg' hanti

/-- **Monotone l'Hôpital rule (right-endpoint vanishing ratio, strictly increasing)**: if `f` and
`g` are continuous on `[a, b]`, vanish at `b`, and are differentiable on `(a, b)` with
`deriv g x ≠ 0` on `(a, b)`, and if `x ↦ deriv f x / deriv g x` is strictly increasing on `(a, b)`,
then `x ↦ f x / g x` is strictly increasing on `(a, b)`. -/
theorem strictMonoOn_div_of_deriv_div_right {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) (hfb : f b = 0) (hgb : g b = 0)
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [hfb, hgb, sub_zero] using
    strictMonoOn_div_sub_right_of_deriv_div hfc hgc hfd hgd hg' hmono

/-- **Monotone l'Hôpital rule (right-endpoint vanishing ratio, strictly decreasing)**: if `f` and
`g` are continuous on `[a, b]`, vanish at `b`, and are differentiable on `(a, b)` with
`deriv g x ≠ 0` on `(a, b)`, and if `x ↦ deriv f x / deriv g x` is strictly decreasing on `(a, b)`,
then `x ↦ f x / g x` is strictly decreasing on `(a, b)`. -/
theorem strictAntiOn_div_of_deriv_div_right {f g : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0) (hfb : f b = 0) (hgb : g b = 0)
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [hfb, hgb, sub_zero] using
    strictAntiOn_div_sub_right_of_deriv_div hfc hgc hfd hgd hg' hanti

/-! ### Iterated Monotone l'Hôpital Rule Along a Vanishing Chain -/

/-- **Iterated monotone l'Hôpital rule (nondecreasing)**: for an integer `n ≥ 1` and families
`f, g : ℕ → ℝ → ℝ` continuous on `[a, b]`, vanishing at `a`, and differentiable on `(a, b)` with
`deriv (g j) x ≠ 0` on `(a, b)` for `j < n` and
`deriv (f j) x / deriv (g j) x = f (j + 1) x / g (j + 1) x` on `(a, b)` for `j + 1 < n`, if
`x ↦ deriv (f (n - 1)) x / deriv (g (n - 1)) x` is nondecreasing on `(a, b)`, then
`x ↦ f 0 x / g 0 x` is nondecreasing on `(a, b)`. -/
theorem monotoneOn_div_of_deriv_div_chain {f g : ℕ → ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hfc : ∀ j < n, ContinuousOn (f j) (Set.Icc a b))
    (hgc : ∀ j < n, ContinuousOn (g j) (Set.Icc a b))
    (hfd : ∀ j < n, DifferentiableOn ℝ (f j) (Set.Ioo a b))
    (hgd : ∀ j < n, DifferentiableOn ℝ (g j) (Set.Ioo a b))
    (hg' : ∀ j < n, ∀ x ∈ Set.Ioo a b, deriv (g j) x ≠ 0)
    (hfa : ∀ j < n, f j a = 0)
    (hga : ∀ j < n, g j a = 0)
    (hstep : ∀ j, j + 1 < n → ∀ x ∈ Set.Ioo a b,
      deriv (f j) x / deriv (g j) x = f (j + 1) x / g (j + 1) x)
    (hmono : MonotoneOn (fun x ↦ deriv (f (n - 1)) x / deriv (g (n - 1)) x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ f 0 x / g 0 x) (Set.Ioo a b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k generalizing f g with
  | zero =>
    exact monotoneOn_div_of_deriv_div (hfc 0 (by omega)) (hgc 0 (by omega))
      (hfd 0 (by omega)) (hgd 0 (by omega)) (hg' 0 (by omega))
      (hfa 0 (by omega)) (hga 0 (by omega)) hmono
  | succ m ih =>
    have hnext : MonotoneOn (fun x ↦ f 1 x / g 1 x) (Set.Ioo a b) :=
      ih (f := fun j ↦ f (j + 1)) (g := fun j ↦ g (j + 1)) (by omega)
        (fun j hj ↦ hfc (j + 1) (by omega)) (fun j hj ↦ hgc (j + 1) (by omega))
        (fun j hj ↦ hfd (j + 1) (by omega)) (fun j hj ↦ hgd (j + 1) (by omega))
        (fun j hj ↦ hg' (j + 1) (by omega)) (fun j hj ↦ hfa (j + 1) (by omega))
        (fun j hj ↦ hga (j + 1) (by omega))
        (fun j hj ↦ hstep (j + 1) (by omega)) hmono
    refine monotoneOn_div_of_deriv_div (hfc 0 (by omega)) (hgc 0 (by omega))
      (hfd 0 (by omega)) (hgd 0 (by omega)) (hg' 0 (by omega))
      (hfa 0 (by omega)) (hga 0 (by omega)) ?_
    intro x hx y hy hxy
    dsimp only
    rw [hstep 0 (by omega) x hx, hstep 0 (by omega) y hy]
    exact hnext hx hy hxy

/-- **Iterated monotone l'Hôpital rule (nonincreasing)**: under the hypotheses of
`PaperLib.Real.monotoneOn_div_of_deriv_div_chain`, if
`x ↦ deriv (f (n - 1)) x / deriv (g (n - 1)) x` is nonincreasing on `(a, b)`, then
`x ↦ f 0 x / g 0 x` is nonincreasing on `(a, b)`. -/
theorem antitoneOn_div_of_deriv_div_chain {f g : ℕ → ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hfc : ∀ j < n, ContinuousOn (f j) (Set.Icc a b))
    (hgc : ∀ j < n, ContinuousOn (g j) (Set.Icc a b))
    (hfd : ∀ j < n, DifferentiableOn ℝ (f j) (Set.Ioo a b))
    (hgd : ∀ j < n, DifferentiableOn ℝ (g j) (Set.Ioo a b))
    (hg' : ∀ j < n, ∀ x ∈ Set.Ioo a b, deriv (g j) x ≠ 0)
    (hfa : ∀ j < n, f j a = 0)
    (hga : ∀ j < n, g j a = 0)
    (hstep : ∀ j, j + 1 < n → ∀ x ∈ Set.Ioo a b,
      deriv (f j) x / deriv (g j) x = f (j + 1) x / g (j + 1) x)
    (hanti : AntitoneOn (fun x ↦ deriv (f (n - 1)) x / deriv (g (n - 1)) x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ f 0 x / g 0 x) (Set.Ioo a b) := by
  have hm := monotoneOn_div_of_deriv_div_chain (f := fun j x ↦ -f j x) (g := g) hn
    (fun j hj ↦ (hfc j hj).neg) hgc (fun j hj ↦ (hfd j hj).neg) hgd hg'
    (fun j hj ↦ neg_eq_zero.mpr (hfa j hj)) hga
    (fun j hj x hx ↦ by rw [deriv.fun_neg, neg_div, hstep j hj x hx, neg_div])
    (fun x hx y hy hxy ↦ by
      dsimp only
      rw [deriv.fun_neg, deriv.fun_neg, neg_div, neg_div]
      exact neg_le_neg (hanti hx hy hxy))
  intro x hx y hy hxy
  exact neg_le_neg_iff.mp (by simpa only [neg_div] using hm hx hy hxy)

/-- **Iterated monotone l'Hôpital rule (strictly increasing)**: for an integer `n ≥ 1` and families
`f, g : ℕ → ℝ → ℝ` continuous on `[a, b]`, vanishing at `a`, and differentiable on `(a, b)` with
`deriv (g j) x ≠ 0` on `(a, b)` for `j < n` and
`deriv (f j) x / deriv (g j) x = f (j + 1) x / g (j + 1) x` on `(a, b)` for `j + 1 < n`, if
`x ↦ deriv (f (n - 1)) x / deriv (g (n - 1)) x` is strictly increasing on `(a, b)`, then
`x ↦ f 0 x / g 0 x` is strictly increasing on `(a, b)`. -/
theorem strictMonoOn_div_of_deriv_div_chain {f g : ℕ → ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hfc : ∀ j < n, ContinuousOn (f j) (Set.Icc a b))
    (hgc : ∀ j < n, ContinuousOn (g j) (Set.Icc a b))
    (hfd : ∀ j < n, DifferentiableOn ℝ (f j) (Set.Ioo a b))
    (hgd : ∀ j < n, DifferentiableOn ℝ (g j) (Set.Ioo a b))
    (hg' : ∀ j < n, ∀ x ∈ Set.Ioo a b, deriv (g j) x ≠ 0)
    (hfa : ∀ j < n, f j a = 0)
    (hga : ∀ j < n, g j a = 0)
    (hstep : ∀ j, j + 1 < n → ∀ x ∈ Set.Ioo a b,
      deriv (f j) x / deriv (g j) x = f (j + 1) x / g (j + 1) x)
    (hmono : StrictMonoOn (fun x ↦ deriv (f (n - 1)) x / deriv (g (n - 1)) x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ f 0 x / g 0 x) (Set.Ioo a b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k generalizing f g with
  | zero =>
    exact strictMonoOn_div_of_deriv_div (hfc 0 (by omega)) (hgc 0 (by omega))
      (hfd 0 (by omega)) (hgd 0 (by omega)) (hg' 0 (by omega))
      (hfa 0 (by omega)) (hga 0 (by omega)) hmono
  | succ m ih =>
    have hnext : StrictMonoOn (fun x ↦ f 1 x / g 1 x) (Set.Ioo a b) :=
      ih (f := fun j ↦ f (j + 1)) (g := fun j ↦ g (j + 1)) (by omega)
        (fun j hj ↦ hfc (j + 1) (by omega)) (fun j hj ↦ hgc (j + 1) (by omega))
        (fun j hj ↦ hfd (j + 1) (by omega)) (fun j hj ↦ hgd (j + 1) (by omega))
        (fun j hj ↦ hg' (j + 1) (by omega)) (fun j hj ↦ hfa (j + 1) (by omega))
        (fun j hj ↦ hga (j + 1) (by omega))
        (fun j hj ↦ hstep (j + 1) (by omega)) hmono
    refine strictMonoOn_div_of_deriv_div (hfc 0 (by omega)) (hgc 0 (by omega))
      (hfd 0 (by omega)) (hgd 0 (by omega)) (hg' 0 (by omega))
      (hfa 0 (by omega)) (hga 0 (by omega)) ?_
    intro x hx y hy hxy
    dsimp only
    rw [hstep 0 (by omega) x hx, hstep 0 (by omega) y hy]
    exact hnext hx hy hxy

/-- **Iterated monotone l'Hôpital rule (strictly decreasing)**: under the hypotheses of
`PaperLib.Real.strictMonoOn_div_of_deriv_div_chain`, if
`x ↦ deriv (f (n - 1)) x / deriv (g (n - 1)) x` is strictly decreasing on `(a, b)`, then
`x ↦ f 0 x / g 0 x` is strictly decreasing on `(a, b)`. -/
theorem strictAntiOn_div_of_deriv_div_chain {f g : ℕ → ℝ → ℝ} {a b : ℝ} {n : ℕ}
    (hn : 1 ≤ n)
    (hfc : ∀ j < n, ContinuousOn (f j) (Set.Icc a b))
    (hgc : ∀ j < n, ContinuousOn (g j) (Set.Icc a b))
    (hfd : ∀ j < n, DifferentiableOn ℝ (f j) (Set.Ioo a b))
    (hgd : ∀ j < n, DifferentiableOn ℝ (g j) (Set.Ioo a b))
    (hg' : ∀ j < n, ∀ x ∈ Set.Ioo a b, deriv (g j) x ≠ 0)
    (hfa : ∀ j < n, f j a = 0)
    (hga : ∀ j < n, g j a = 0)
    (hstep : ∀ j, j + 1 < n → ∀ x ∈ Set.Ioo a b,
      deriv (f j) x / deriv (g j) x = f (j + 1) x / g (j + 1) x)
    (hanti : StrictAntiOn (fun x ↦ deriv (f (n - 1)) x / deriv (g (n - 1)) x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ f 0 x / g 0 x) (Set.Ioo a b) := by
  have hm := strictMonoOn_div_of_deriv_div_chain (f := fun j x ↦ -f j x) (g := g) hn
    (fun j hj ↦ (hfc j hj).neg) hgc (fun j hj ↦ (hfd j hj).neg) hgd hg'
    (fun j hj ↦ neg_eq_zero.mpr (hfa j hj)) hga
    (fun j hj x hx ↦ by rw [deriv.fun_neg, neg_div, hstep j hj x hx, neg_div])
    (fun x hx y hy hxy ↦ by
      dsimp only
      rw [deriv.fun_neg, deriv.fun_neg, neg_div, neg_div]
      exact neg_lt_neg (hanti hx hy hxy))
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (by simpa only [neg_div] using hm hx hy hxy)

/-! ### Endpoint Continuity Extensions and Sharpness of Nonvanishing `deriv g` -/

/-- If `h` is nondecreasing on `(a, b)` and continuous at `b` within `(a, b]`, then `h` is
nondecreasing on `(a, b]`. -/
theorem monotoneOn_Ioc_of_monotoneOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : MonotoneOn h (Set.Ioo a b)) (hb : ContinuousWithinAt h (Set.Ioc a b) b) :
    MonotoneOn h (Set.Ioc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  rcases hy.2.eq_or_lt with rfl | hyb
  · have hsub : Set.Ioo x y ⊆ Set.Ioc a y := fun w hw ↦ ⟨hx.1.trans hw.1, hw.2.le⟩
    have hcont : Filter.Tendsto h (𝓝[<] y) (𝓝 (h y)) := by
      have hnhds : 𝓝[Set.Ioo x y] y = 𝓝[<] y :=
        nhdsWithin_eq_nhdsWithin' (Ioi_mem_nhds hlt) (by ext t; simp [and_comm])
      rw [← hnhds]
      exact hb.mono hsub
    refine ge_of_tendsto hcont ?_
    filter_upwards [Ioo_mem_nhdsLT hlt] with w hw
    exact hm ⟨hx.1, hlt⟩ ⟨hx.1.trans hw.1, hw.2⟩ hw.1.le
  · exact hm ⟨hx.1, hlt.trans hyb⟩ ⟨hy.1, hyb⟩ hxy

/-- If `h` is nonincreasing on `(a, b)` and continuous at `b` within `(a, b]`, then `h` is
nonincreasing on `(a, b]`. -/
theorem antitoneOn_Ioc_of_antitoneOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : AntitoneOn h (Set.Ioo a b)) (hb : ContinuousWithinAt h (Set.Ioc a b) b) :
    AntitoneOn h (Set.Ioc a b) := by
  intro x hx y hy hxy
  exact neg_le_neg_iff.mp
    (monotoneOn_Ioc_of_monotoneOn_Ioo (h := fun t ↦ -h t)
      (fun u hu v hv huv ↦ neg_le_neg (hm hu hv huv)) hb.neg hx hy hxy)

/-- If `h` is strictly increasing on `(a, b)` and continuous at `b` within `(a, b]`, then `h` is
strictly increasing on `(a, b]`. -/
theorem strictMonoOn_Ioc_of_strictMonoOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : StrictMonoOn h (Set.Ioo a b)) (hb : ContinuousWithinAt h (Set.Ioc a b) b) :
    StrictMonoOn h (Set.Ioc a b) := by
  intro x hx y hy hxy
  have hxz : x < (x + y) / 2 := by linarith
  have hzy : (x + y) / 2 < y := by linarith
  have hx_oo : x ∈ Set.Ioo a b := ⟨hx.1, hxy.trans_le hy.2⟩
  have hz_oo : (x + y) / 2 ∈ Set.Ioo a b := ⟨hx.1.trans hxz, hzy.trans_le hy.2⟩
  exact (hm hx_oo hz_oo hxz).trans_le
    (monotoneOn_Ioc_of_monotoneOn_Ioo hm.monotoneOn hb ⟨hz_oo.1, hz_oo.2.le⟩ hy hzy.le)

/-- If `h` is strictly decreasing on `(a, b)` and continuous at `b` within `(a, b]`, then `h` is
strictly decreasing on `(a, b]`. -/
theorem strictAntiOn_Ioc_of_strictAntiOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : StrictAntiOn h (Set.Ioo a b)) (hb : ContinuousWithinAt h (Set.Ioc a b) b) :
    StrictAntiOn h (Set.Ioc a b) := by
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp
    (strictMonoOn_Ioc_of_strictMonoOn_Ioo (h := fun t ↦ -h t)
      (fun u hu v hv huv ↦ neg_lt_neg (hm hu hv huv)) hb.neg hx hy hxy)

private lemma continuousWithinAt_neg_Ioc_of_Ico {h : ℝ → ℝ} {a b : ℝ}
    (ha : ContinuousWithinAt h (Set.Ico a b) a) :
    ContinuousWithinAt (fun t ↦ h (-t)) (Set.Ioc (-b) (-a)) (-a) := by
  have hmaps : Set.MapsTo Neg.neg (Set.Ioc (-b) (-a)) (Set.Ico a b) := fun t ht ↦
    ⟨le_neg.mp ht.2, neg_lt.mp ht.1⟩
  have ha' : ContinuousWithinAt h (Set.Ico a b) (- -a) := by rwa [neg_neg]
  exact ha'.comp continuous_neg.continuousWithinAt hmaps

/-- If `h` is nondecreasing on `(a, b)` and continuous at `a` within `[a, b)`, then `h` is
nondecreasing on `[a, b)`. -/
theorem monotoneOn_Ico_of_monotoneOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : MonotoneOn h (Set.Ioo a b)) (ha : ContinuousWithinAt h (Set.Ico a b) a) :
    MonotoneOn h (Set.Ico a b) := by
  intro x hx y hy hxy
  have hanti : AntitoneOn (fun t ↦ h (-t)) (Set.Ioo (-b) (-a)) := fun u hu v hv huv ↦
    hm ⟨lt_neg.mp hv.2, neg_lt.mp hv.1⟩ ⟨lt_neg.mp hu.2, neg_lt.mp hu.1⟩ (neg_le_neg huv)
  simpa only [neg_neg] using
    antitoneOn_Ioc_of_antitoneOn_Ioo hanti (continuousWithinAt_neg_Ioc_of_Ico ha)
      ⟨neg_lt_neg hy.2, neg_le_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩ (neg_le_neg hxy)

/-- If `h` is nonincreasing on `(a, b)` and continuous at `a` within `[a, b)`, then `h` is
nonincreasing on `[a, b)`. -/
theorem antitoneOn_Ico_of_antitoneOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : AntitoneOn h (Set.Ioo a b)) (ha : ContinuousWithinAt h (Set.Ico a b) a) :
    AntitoneOn h (Set.Ico a b) := by
  intro x hx y hy hxy
  have hmono : MonotoneOn (fun t ↦ h (-t)) (Set.Ioo (-b) (-a)) := fun u hu v hv huv ↦
    hm ⟨lt_neg.mp hv.2, neg_lt.mp hv.1⟩ ⟨lt_neg.mp hu.2, neg_lt.mp hu.1⟩ (neg_le_neg huv)
  simpa only [neg_neg] using
    monotoneOn_Ioc_of_monotoneOn_Ioo hmono (continuousWithinAt_neg_Ioc_of_Ico ha)
      ⟨neg_lt_neg hy.2, neg_le_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩ (neg_le_neg hxy)

/-- If `h` is strictly increasing on `(a, b)` and continuous at `a` within `[a, b)`, then `h` is
strictly increasing on `[a, b)`. -/
theorem strictMonoOn_Ico_of_strictMonoOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : StrictMonoOn h (Set.Ioo a b)) (ha : ContinuousWithinAt h (Set.Ico a b) a) :
    StrictMonoOn h (Set.Ico a b) := by
  intro x hx y hy hxy
  have hanti : StrictAntiOn (fun t ↦ h (-t)) (Set.Ioo (-b) (-a)) := fun u hu v hv huv ↦
    hm ⟨lt_neg.mp hv.2, neg_lt.mp hv.1⟩ ⟨lt_neg.mp hu.2, neg_lt.mp hu.1⟩ (neg_lt_neg huv)
  simpa only [neg_neg] using
    strictAntiOn_Ioc_of_strictAntiOn_Ioo hanti (continuousWithinAt_neg_Ioc_of_Ico ha)
      ⟨neg_lt_neg hy.2, neg_le_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩ (neg_lt_neg hxy)

/-- If `h` is strictly decreasing on `(a, b)` and continuous at `a` within `[a, b)`, then `h` is
strictly decreasing on `[a, b)`. -/
theorem strictAntiOn_Ico_of_strictAntiOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : StrictAntiOn h (Set.Ioo a b)) (ha : ContinuousWithinAt h (Set.Ico a b) a) :
    StrictAntiOn h (Set.Ico a b) := by
  intro x hx y hy hxy
  have hmono : StrictMonoOn (fun t ↦ h (-t)) (Set.Ioo (-b) (-a)) := fun u hu v hv huv ↦
    hm ⟨lt_neg.mp hv.2, neg_lt.mp hv.1⟩ ⟨lt_neg.mp hu.2, neg_lt.mp hu.1⟩ (neg_lt_neg huv)
  simpa only [neg_neg] using
    strictMonoOn_Ioc_of_strictMonoOn_Ioo hmono (continuousWithinAt_neg_Ioc_of_Ico ha)
      ⟨neg_lt_neg hy.2, neg_le_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_le_neg hx.1⟩ (neg_lt_neg hxy)

/-- If `h` is nondecreasing on `(a, b)` and continuous at both endpoints `a` and `b` within
`[a, b]`, then `h` is nondecreasing on `[a, b]`. -/
theorem monotoneOn_Icc_of_monotoneOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : MonotoneOn h (Set.Ioo a b))
    (ha : ContinuousWithinAt h (Set.Icc a b) a) (hb : ContinuousWithinAt h (Set.Icc a b) b) :
    MonotoneOn h (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hxz : x < (x + y) / 2 := by linarith
  have hzy : (x + y) / 2 < y := by linarith
  have hz_co : (x + y) / 2 ∈ Set.Ico a b := ⟨hx.1.trans hxz.le, hzy.trans_le hy.2⟩
  have hz_oc : (x + y) / 2 ∈ Set.Ioc a b := ⟨hx.1.trans_lt hxz, hzy.le.trans hy.2⟩
  exact (monotoneOn_Ico_of_monotoneOn_Ioo hm (ha.mono Set.Ico_subset_Icc_self)
      ⟨hx.1, hlt.trans_le hy.2⟩ hz_co hxz.le).trans
    (monotoneOn_Ioc_of_monotoneOn_Ioo hm (hb.mono Set.Ioc_subset_Icc_self)
      hz_oc ⟨hx.1.trans_lt hlt, hy.2⟩ hzy.le)

/-- If `h` is nonincreasing on `(a, b)` and continuous at both endpoints `a` and `b` within
`[a, b]`, then `h` is nonincreasing on `[a, b]`. -/
theorem antitoneOn_Icc_of_antitoneOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : AntitoneOn h (Set.Ioo a b))
    (ha : ContinuousWithinAt h (Set.Icc a b) a) (hb : ContinuousWithinAt h (Set.Icc a b) b) :
    AntitoneOn h (Set.Icc a b) := by
  intro x hx y hy hxy
  exact neg_le_neg_iff.mp
    (monotoneOn_Icc_of_monotoneOn_Ioo (h := fun t ↦ -h t)
      (fun u hu v hv huv ↦ neg_le_neg (hm hu hv huv)) ha.neg hb.neg hx hy hxy)

/-- If `h` is strictly increasing on `(a, b)` and continuous at both endpoints `a` and `b` within
`[a, b]`, then `h` is strictly increasing on `[a, b]`. -/
theorem strictMonoOn_Icc_of_strictMonoOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : StrictMonoOn h (Set.Ioo a b))
    (ha : ContinuousWithinAt h (Set.Icc a b) a) (hb : ContinuousWithinAt h (Set.Icc a b) b) :
    StrictMonoOn h (Set.Icc a b) := by
  intro x hx y hy hlt
  have hxz : x < (x + y) / 2 := by linarith
  have hzy : (x + y) / 2 < y := by linarith
  have hz_co : (x + y) / 2 ∈ Set.Ico a b := ⟨hx.1.trans hxz.le, hzy.trans_le hy.2⟩
  have hz_oc : (x + y) / 2 ∈ Set.Ioc a b := ⟨hx.1.trans_lt hxz, hzy.le.trans hy.2⟩
  exact (strictMonoOn_Ico_of_strictMonoOn_Ioo hm (ha.mono Set.Ico_subset_Icc_self)
      ⟨hx.1, hlt.trans_le hy.2⟩ hz_co hxz).trans
    (strictMonoOn_Ioc_of_strictMonoOn_Ioo hm (hb.mono Set.Ioc_subset_Icc_self)
      hz_oc ⟨hx.1.trans_lt hlt, hy.2⟩ hzy)

/-- If `h` is strictly decreasing on `(a, b)` and continuous at both endpoints `a` and `b` within
`[a, b]`, then `h` is strictly decreasing on `[a, b]`. -/
theorem strictAntiOn_Icc_of_strictAntiOn_Ioo {h : ℝ → ℝ} {a b : ℝ}
    (hm : StrictAntiOn h (Set.Ioo a b))
    (ha : ContinuousWithinAt h (Set.Icc a b) a) (hb : ContinuousWithinAt h (Set.Icc a b) b) :
    StrictAntiOn h (Set.Icc a b) := by
  intro x hx y hy hlt
  exact neg_lt_neg_iff.mp
    (strictMonoOn_Icc_of_strictMonoOn_Ioo (h := fun t ↦ -h t)
      (fun u hu v hv huv ↦ neg_lt_neg (hm hu hv huv)) ha.neg hb.neg hx hy hlt)

/-- **Cubic-over-quadratic sharpness counterexample for `deriv g x ≠ 0` on `[-2, 3 / 2]`**: for
`f x = -(2 / 3) * x ^ 3` and `g x = 4 - x ^ 2` with interior point `0 ∈ (-2, 3 / 2)`, both `f` and
`g` are `ContDiff ℝ ⊤` on `ℝ`, `deriv g 0 = 0`, `deriv g x = -2 * x` is nonzero throughout
`(-2, 3 / 2) \ {0}`, the left-endpoint denominator difference satisfies
`g x - g (-2) = 4 - x ^ 2 > 0` on `(-2, 3 / 2]`, and `deriv f x / deriv g x = x` for all `x ≠ 0`
(so the derivative ratio is strictly increasing on `(-2, 3 / 2) \ {0}` and extends continuously by
`0` at `x = 0` to a strictly increasing function on `(-2, 3 / 2)`), yet the left-endpoint chord
quotient `(f x - f (-2)) / (g x - g (-2)) = -2 * (x ^ 2 - 2 * x + 4) / (3 * (2 - x))` on
`(-2, 3 / 2]` is neither nondecreasing nor nonincreasing on `(-2, 3 / 2)`. -/
theorem deriv_zero_sharpness_cubic_quad :
    (0 : ℝ) ∈ Set.Ioo (-2 : ℝ) (3 / 2) ∧
    ContDiff ℝ ⊤ (fun x : ℝ ↦ -(2 / 3) * x ^ 3) ∧
    ContDiff ℝ ⊤ (fun x : ℝ ↦ 4 - x ^ 2) ∧
    deriv (fun x : ℝ ↦ 4 - x ^ 2) 0 = 0 ∧
    (∀ x : ℝ, deriv (fun t : ℝ ↦ 4 - t ^ 2) x = -2 * x) ∧
    (∀ x ∈ Set.Ioo (-2 : ℝ) (3 / 2), x ≠ 0 → deriv (fun t : ℝ ↦ 4 - t ^ 2) x ≠ 0) ∧
    (∀ x ∈ Set.Ioc (-2 : ℝ) (3 / 2),
      (4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2) = 4 - x ^ 2 ∧
        0 < (4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2)) ∧
    (∀ x : ℝ, x ≠ 0 →
      deriv (fun t : ℝ ↦ -(2 / 3) * t ^ 3) x / deriv (fun t : ℝ ↦ 4 - t ^ 2) x = x) ∧
    StrictMonoOn
      (fun x : ℝ ↦ deriv (fun t : ℝ ↦ -(2 / 3) * t ^ 3) x / deriv (fun t : ℝ ↦ 4 - t ^ 2) x)
      (Set.Ioo (-2 : ℝ) (3 / 2) \ {0}) ∧
    ContinuousOn
      (fun x : ℝ ↦ if x = 0 then (0 : ℝ)
        else deriv (fun t : ℝ ↦ -(2 / 3) * t ^ 3) x / deriv (fun t : ℝ ↦ 4 - t ^ 2) x)
      (Set.Ioo (-2 : ℝ) (3 / 2)) ∧
    StrictMonoOn
      (fun x : ℝ ↦ if x = 0 then (0 : ℝ)
        else deriv (fun t : ℝ ↦ -(2 / 3) * t ^ 3) x / deriv (fun t : ℝ ↦ 4 - t ^ 2) x)
      (Set.Ioo (-2 : ℝ) (3 / 2)) ∧
    (∀ x ∈ Set.Ioc (-2 : ℝ) (3 / 2),
      ((-(2 / 3) * x ^ 3) - (-(2 / 3) * (-2 : ℝ) ^ 3)) / ((4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2)) =
        -2 * (x ^ 2 - 2 * x + 4) / (3 * (2 - x))) ∧
    ¬ MonotoneOn
      (fun x : ℝ ↦
        ((-(2 / 3) * x ^ 3) - (-(2 / 3) * (-2 : ℝ) ^ 3)) / ((4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2)))
      (Set.Ioo (-2 : ℝ) (3 / 2)) ∧
    ¬ AntitoneOn
      (fun x : ℝ ↦
        ((-(2 / 3) * x ^ 3) - (-(2 / 3) * (-2 : ℝ) ^ 3)) / ((4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2)))
      (Set.Ioo (-2 : ℝ) (3 / 2)) := by
  have hdf : ∀ x : ℝ, deriv (fun t : ℝ ↦ -(2 / 3) * t ^ 3) x = -2 * x ^ 2 := fun x ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ -(2 / 3) * t ^ 3) (-(2 / 3 : ℝ) * (3 * x ^ (3 - 1))) x :=
      (hasDerivAt_pow 3 x).const_mul (-(2 / 3 : ℝ))
    rw [h.deriv]
    ring
  have hdg : ∀ x : ℝ, deriv (fun t : ℝ ↦ 4 - t ^ 2) x = -2 * x := fun x ↦ by
    have h : HasDerivAt (fun t : ℝ ↦ 4 - t ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_pow 2 x)
    rw [h.deriv]
    ring
  have hratio_ne : ∀ x : ℝ, x ≠ 0 →
      deriv (fun t : ℝ ↦ -(2 / 3) * t ^ 3) x / deriv (fun t : ℝ ↦ 4 - t ^ 2) x = x := by
    intro x hx
    rw [hdf x, hdg x]
    have h2x : (-2 : ℝ) * x ≠ 0 := mul_ne_zero (by norm_num) hx
    calc (-2 * x ^ 2) / (-2 * x) = ((-2 * x) * x) / (-2 * x) := by ring
      _ = x := mul_div_cancel_left₀ x h2x
  have hratio_ext :
      (fun x : ℝ ↦ if x = 0 then (0 : ℝ)
        else deriv (fun t : ℝ ↦ -(2 / 3) * t ^ 3) x / deriv (fun t : ℝ ↦ 4 - t ^ 2) x) = id := by
    ext x
    split_ifs with hx
    · simp only [hx, id_eq]
    · exact hratio_ne x hx
  have hg_pos : ∀ x ∈ Set.Ioc (-2 : ℝ) (3 / 2),
      (4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2) = 4 - x ^ 2 ∧
        0 < (4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2) := by
    intro x hx
    have hsub : (4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2) = 4 - x ^ 2 := by ring
    have hfac : 4 - x ^ 2 = (2 + x) * (2 - x) := by ring
    exact ⟨hsub, hsub.symm ▸ hfac.symm ▸ mul_pos (by linarith [hx.1]) (by linarith [hx.2])⟩
  have hchord : ∀ x ∈ Set.Ioc (-2 : ℝ) (3 / 2),
      ((-(2 / 3) * x ^ 3) - (-(2 / 3) * (-2 : ℝ) ^ 3)) / ((4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2)) =
        -2 * (x ^ 2 - 2 * x + 4) / (3 * (2 - x)) := by
    intro x hx
    have hd1 : (4 - x ^ 2) - (4 - (-2 : ℝ) ^ 2) ≠ 0 := (hg_pos x hx).2.ne'
    have hd2 : 3 * (2 - x) ≠ 0 := mul_ne_zero (by norm_num) (by linarith [hx.2])
    rw [div_eq_div_iff hd1 hd2]
    ring
  refine ⟨⟨by norm_num, by norm_num⟩, by fun_prop, by fun_prop, by simp only [hdg, mul_zero],
    hdg, ?_, hg_pos, hratio_ne, ?_, ?_, ?_, hchord, ?_, ?_⟩
  · intro x _ hx0
    rw [hdg x]
    exact mul_ne_zero (by norm_num) hx0
  · intro x hx y hy hxy
    dsimp only
    rw [hratio_ne x hx.2, hratio_ne y hy.2]
    exact hxy
  · rw [hratio_ext]
    exact continuous_id.continuousOn
  · rw [hratio_ext]
    exact strictMono_id.strictMonoOn _
  · intro hmono
    have h0 : (0 : ℝ) ∈ Set.Ioo (-2) (3 / 2) := ⟨by norm_num, by norm_num⟩
    have h1 : (1 : ℝ) ∈ Set.Ioo (-2) (3 / 2) := ⟨by norm_num, by norm_num⟩
    have h01 := hmono h0 h1 (by norm_num)
    dsimp only at h01
    norm_num at h01
  · intro hanti
    have hm1 : (-1 : ℝ) ∈ Set.Ioo (-2) (3 / 2) := ⟨by norm_num, by norm_num⟩
    have h0 : (0 : ℝ) ∈ Set.Ioo (-2) (3 / 2) := ⟨by norm_num, by norm_num⟩
    have hm10 := hanti hm1 h0 (by norm_num)
    dsimp only at hm10
    norm_num at hm10

/-- **Sharpness of `deriv g x ≠ 0` in the monotone l'Hôpital rule**: there exist polynomials `f`
and `g` on `[a, b]` and a unique interior critical point `c ∈ (a, b)` of `g` such that `g x - g a`
never vanishes on `(a, b)` and `x ↦ deriv f x / deriv g x` is strictly increasing both on
`(a, b) \ {c}` and on `(a, b)`, yet `x ↦ (f x - f a) / (g x - g a)` is neither nondecreasing nor
nonincreasing on `(a, b)`. -/
theorem exists_not_monotoneOn_div_sub_left_of_deriv_zero :
    ∃ (f g : ℝ → ℝ) (a b c : ℝ),
      a < b ∧ c ∈ Set.Ioo a b ∧
      ContinuousOn f (Set.Icc a b) ∧ ContinuousOn g (Set.Icc a b) ∧
      DifferentiableOn ℝ f (Set.Ioo a b) ∧ DifferentiableOn ℝ g (Set.Ioo a b) ∧
      deriv g c = 0 ∧ (∀ x ∈ Set.Ioo a b \ {c}, deriv g x ≠ 0) ∧
      (∀ x ∈ Set.Ioo a b, g x - g a ≠ 0) ∧
      StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b \ {c}) ∧
      StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b) ∧
      ¬ MonotoneOn (fun x ↦ (f x - f a) / (g x - g a)) (Set.Ioo a b) ∧
      ¬ AntitoneOn (fun x ↦ (f x - f a) / (g x - g a)) (Set.Ioo a b) := by
  obtain ⟨hc, hf_smooth, hg_smooth, hdg0, _, hdg_ne, hg_pos, _, hmono_punct, _, hmono_ext, _,
    hnot_mono, hnot_anti⟩ := deriv_zero_sharpness_cubic_quad
  refine ⟨fun x ↦ -(2 / 3) * x ^ 3, fun x ↦ 4 - x ^ 2, -2, 3 / 2, 0, by norm_num, hc,
    hf_smooth.continuous.continuousOn, hg_smooth.continuous.continuousOn,
    (hf_smooth.differentiable WithTop.top_ne_zero).differentiableOn,
    (hg_smooth.differentiable WithTop.top_ne_zero).differentiableOn,
    hdg0, fun x hx ↦ hdg_ne x hx.1 hx.2,
    fun x hx ↦ (hg_pos x (Set.Ioo_subset_Ioc_self hx)).2.ne', hmono_punct, ?_,
    hnot_mono, hnot_anti⟩
  refine hmono_ext.congr fun x _ ↦ ?_
  dsimp only
  split_ifs with hx
  · simp only [hx, hdg0, div_zero]
  · rfl

/-! ### One-Sided Limit Monotone l'Hôpital Rule on Open Intervals -/

private lemma neg_div_sub_eq (a b c d : ℝ) : (-a - -b) / (c - d) = -((a - b) / (c - d)) := by
  ring

private lemma continuousOn_update_Icc_of_tendsto_nhdsGT {f : ℝ → ℝ} {a b L : ℝ}
    (hf : ContinuousOn f (Set.Ioc a b)) (hfL : Tendsto f (𝓝[>] a) (𝓝 L)) :
    ContinuousOn (Function.update f a L) (Set.Icc a b) := by
  classical
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, Function.update_self]
    have hsub : Set.Icc a b \ {a} ⊆ Set.Ioi a := fun y hy ↦ lt_of_le_of_ne hy.1.1 (Ne.symm hy.2)
    refine (hfL.congr' (eventually_nhdsWithin_of_forall fun y (hy : a < y) ↦
      (Function.update_of_ne hy.ne' L f).symm)).mono_left (nhdsWithin_mono a hsub)
  · have hnhds : 𝓝[Set.Icc a b] x = 𝓝[Set.Ioc a b] x := by
      refine nhdsWithin_eq_nhdsWithin' (Ioi_mem_nhds hax) ?_
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]; grind
    have hcont : ContinuousWithinAt (Function.update f a L) (Set.Ioc a b) x :=
      (hf x ⟨hax, hx.2⟩).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun y hy ↦ Function.update_of_ne hy.1.ne' L f)
        (Function.update_of_ne hax.ne' L f)
    rwa [ContinuousWithinAt, hnhds]

private lemma exists_update_left_Icc {f g : ℝ → ℝ} {a b Lf Lg x y : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ t ∈ Set.Ioo a b, deriv g t ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 Lf)) (hga : Tendsto g (𝓝[>] a) (𝓝 Lg))
    (hx : x ∈ Set.Ioo a b) (hy : y ∈ Set.Ioo a b) (hxy : x < y) :
    ∃ c : ℝ, x ∈ Set.Ioo a c ∧ y ∈ Set.Ioo a c ∧ Set.Ioo a c ⊆ Set.Ioo a b ∧
      ContinuousOn (Function.update f a Lf) (Set.Icc a c) ∧
      ContinuousOn (Function.update g a Lg) (Set.Icc a c) ∧
      DifferentiableOn ℝ (Function.update f a Lf) (Set.Ioo a c) ∧
      DifferentiableOn ℝ (Function.update g a Lg) (Set.Ioo a c) ∧
      (∀ t ∈ Set.Ioo a c, deriv (Function.update g a Lg) t ≠ 0) ∧
      (∀ t ∈ Set.Ioo a c,
        deriv (Function.update f a Lf) t / deriv (Function.update g a Lg) t =
          deriv f t / deriv g t) := by
  classical
  let c : ℝ := (y + b) / 2
  have hyc : y < c := by dsimp [c]; linarith [hy.2]
  have hcb : c < b := by dsimp [c]; linarith [hy.2]
  have hsub_oo : Set.Ioo a c ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo_right hcb.le
  have hsub_oc : Set.Ioc a c ⊆ Set.Ioo a b := Set.Ioc_subset_Ioo_right hcb
  have hf_eq : ∀ t ∈ Set.Ioo a c, deriv (Function.update f a Lf) t = deriv f t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (eventually_nhds_iff.mpr
      ⟨Set.Ioi a, fun u hu ↦ Function.update_of_ne hu.ne' Lf f, isOpen_Ioi, ht.1⟩)
  have hg_eq : ∀ t ∈ Set.Ioo a c, deriv (Function.update g a Lg) t = deriv g t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (eventually_nhds_iff.mpr
      ⟨Set.Ioi a, fun u hu ↦ Function.update_of_ne hu.ne' Lg g, isOpen_Ioi, ht.1⟩)
  refine ⟨c, ⟨hx.1, hxy.trans hyc⟩, ⟨hy.1, hyc⟩, hsub_oo,
    continuousOn_update_Icc_of_tendsto_nhdsGT (hfd.mono hsub_oc).continuousOn hfa,
    continuousOn_update_Icc_of_tendsto_nhdsGT (hgd.mono hsub_oc).continuousOn hga,
    (hfd.mono hsub_oo).congr fun t ht ↦ Function.update_of_ne ht.1.ne' Lf f,
    (hgd.mono hsub_oo).congr fun t ht ↦ Function.update_of_ne ht.1.ne' Lg g,
    fun t ht ↦ by rw [hg_eq t ht]; exact hg' t (hsub_oo ht),
    fun t ht ↦ by rw [hf_eq t ht, hg_eq t ht]⟩

private lemma reflected_nhdsGT_data {f g : ℝ → ℝ} {a b Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 Lf)) (hgb : Tendsto g (𝓝[<] b) (𝓝 Lg)) :
    DifferentiableOn ℝ (fun t ↦ f (-t)) (Set.Ioo (-b) (-a)) ∧
      DifferentiableOn ℝ (fun t ↦ g (-t)) (Set.Ioo (-b) (-a)) ∧
      (∀ t ∈ Set.Ioo (-b) (-a), deriv (fun s ↦ g (-s)) t ≠ 0) ∧
      Tendsto (fun t ↦ f (-t)) (𝓝[>] (-b)) (𝓝 Lf) ∧
      Tendsto (fun t ↦ g (-t)) (𝓝[>] (-b)) (𝓝 Lg) ∧
      (∀ t ∈ Set.Ioo (-b) (-a),
        deriv (fun s ↦ f (-s)) t / deriv (fun s ↦ g (-s)) t = deriv f (-t) / deriv g (-t)) := by
  have hmaps : Set.MapsTo Neg.neg (Set.Ioo (-b) (-a)) (Set.Ioo a b) := fun t ht ↦
    ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
  have hderiv : ∀ {h : ℝ → ℝ}, DifferentiableOn ℝ h (Set.Ioo a b) →
      ∀ t ∈ Set.Ioo (-b) (-a), HasDerivAt (fun s ↦ h (-s)) (-deriv h (-t)) t := by
    intro h hhd t ht
    have hd : DifferentiableAt ℝ h (-t) :=
      (hhd (-t) (hmaps ht)).differentiableAt (isOpen_Ioo.mem_nhds (hmaps ht))
    simpa only [Function.comp_def, mul_neg, mul_one] using hd.hasDerivAt.comp t (hasDerivAt_neg t)
  refine ⟨fun t ht ↦ (hderiv hfd t ht).differentiableAt.differentiableWithinAt,
    fun t ht ↦ (hderiv hgd t ht).differentiableAt.differentiableWithinAt,
    fun t ht ↦ by rw [(hderiv hgd t ht).deriv]; exact neg_ne_zero.mpr (hg' (-t) (hmaps ht)),
    hfb.comp tendsto_neg_nhdsGT_neg, hgb.comp tendsto_neg_nhdsGT_neg,
    fun t ht ↦ by rw [(hderiv hfd t ht).deriv, (hderiv hgd t ht).deriv, neg_div_neg_eq]⟩

/-- **Monotone l'Hôpital rule (open-interval right-limit at `a`, nondecreasing)**. -/
theorem monotoneOn_div_sub_of_tendsto_nhdsGT {f g : ℝ → ℝ} {a b Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 Lf)) (hga : Tendsto g (𝓝[>] a) (𝓝 Lg))
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo a b) := by
  classical
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hlt
  · exact le_rfl
  obtain ⟨c, hx', hy', hsub, hf₁_c, hg₁_c, hf₁_d, hg₁_d, hg₁', hratio⟩ :=
    exists_update_left_Icc hfd hgd hg' hfa hga hx hy hlt
  have hle := monotoneOn_div_sub_left_of_deriv_div hf₁_c hg₁_c hf₁_d hg₁_d hg₁'
    (fun s hs t ht hst ↦ by
      dsimp only; rw [hratio s hs, hratio t ht]; exact hmono (hsub hs) (hsub ht) hst)
    hx' hy' hlt.le
  simpa only [Function.update_self, Function.update_of_ne hx.1.ne',
    Function.update_of_ne hy.1.ne'] using hle

/-- **Monotone l'Hôpital rule (open-interval right-limit at `a`, nonincreasing)**. -/
theorem antitoneOn_div_sub_of_tendsto_nhdsGT {f g : ℝ → ℝ} {a b Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 Lf)) (hga : Tendsto g (𝓝[>] a) (𝓝 Lg))
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo a b) := by
  have hres := monotoneOn_div_sub_of_tendsto_nhdsGT hfd.neg hgd hg' hfa.neg hga
    fun x hx y hy hxy ↦ by simp only [deriv.neg', neg_div]; exact neg_le_neg (hanti hx hy hxy)
  intro x hx y hy hxy
  have hle := hres hx hy hxy
  simp only [Pi.neg_apply, neg_div_sub_eq] at hle
  exact neg_le_neg_iff.mp hle

/-- **Monotone l'Hôpital rule (open-interval right-limit at `a`, strictly increasing)**. -/
theorem strictMonoOn_div_sub_of_tendsto_nhdsGT {f g : ℝ → ℝ} {a b Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 Lf)) (hga : Tendsto g (𝓝[>] a) (𝓝 Lg))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo a b) := by
  classical
  intro x hx y hy hxy
  obtain ⟨c, hx', hy', hsub, hf₁_c, hg₁_c, hf₁_d, hg₁_d, hg₁', hratio⟩ :=
    exists_update_left_Icc hfd hgd hg' hfa hga hx hy hxy
  have hlt := strictMonoOn_div_sub_left_of_deriv_div hf₁_c hg₁_c hf₁_d hg₁_d hg₁'
    (fun s hs t ht hst ↦ by
      dsimp only; rw [hratio s hs, hratio t ht]; exact hmono (hsub hs) (hsub ht) hst)
    hx' hy' hxy
  simpa only [Function.update_self, Function.update_of_ne hx.1.ne',
    Function.update_of_ne hy.1.ne'] using hlt

/-- **Monotone l'Hôpital rule (open-interval right-limit at `a`, strictly decreasing)**. -/
theorem strictAntiOn_div_sub_of_tendsto_nhdsGT {f g : ℝ → ℝ} {a b Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 Lf)) (hga : Tendsto g (𝓝[>] a) (𝓝 Lg))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo a b) := by
  have hres := strictMonoOn_div_sub_of_tendsto_nhdsGT hfd.neg hgd hg' hfa.neg hga
    fun x hx y hy hxy ↦ by simp only [deriv.neg', neg_div]; exact neg_lt_neg (hanti hx hy hxy)
  intro x hx y hy hxy
  have hlt := hres hx hy hxy
  simp only [Pi.neg_apply, neg_div_sub_eq] at hlt
  exact neg_lt_neg_iff.mp hlt

/-- **Monotone l'Hôpital rule (open-interval zero right-limit at `a`, nondecreasing)**. -/
theorem monotoneOn_div_of_tendsto_nhdsGT_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [sub_zero] using monotoneOn_div_sub_of_tendsto_nhdsGT hfd hgd hg' hfa hga hmono

/-- **Monotone l'Hôpital rule (open-interval zero right-limit at `a`, nonincreasing)**. -/
theorem antitoneOn_div_of_tendsto_nhdsGT_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [sub_zero] using antitoneOn_div_sub_of_tendsto_nhdsGT hfd hgd hg' hfa hga hanti

/-- **Monotone l'Hôpital rule (open-interval zero right-limit at `a`, strictly increasing)**. -/
theorem strictMonoOn_div_of_tendsto_nhdsGT_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [sub_zero] using strictMonoOn_div_sub_of_tendsto_nhdsGT hfd hgd hg' hfa hga hmono

/-- **Monotone l'Hôpital rule (open-interval zero right-limit at `a`, strictly decreasing)**. -/
theorem strictAntiOn_div_of_tendsto_nhdsGT_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [sub_zero] using strictAntiOn_div_sub_of_tendsto_nhdsGT hfd hgd hg' hfa hga hanti

/-- **Monotone l'Hôpital rule (open-interval left-limit at `b`, nondecreasing)**. -/
theorem monotoneOn_div_sub_of_tendsto_nhdsLT {f g : ℝ → ℝ} {a b Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 Lf)) (hgb : Tendsto g (𝓝[<] b) (𝓝 Lg))
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo a b) := by
  obtain ⟨hf₁, hg₁, hg₁', hf₁b, hg₁b, hrat⟩ := reflected_nhdsGT_data hfd hgd hg' hfb hgb
  have hanti := antitoneOn_div_sub_of_tendsto_nhdsGT hf₁ hg₁ hg₁' hf₁b hg₁b fun u hu v hv huv ↦ by
    dsimp only; rw [hrat u hu, hrat v hv]
    exact hmono ⟨lt_neg.mp hv.2, neg_lt.mp hv.1⟩ ⟨lt_neg.mp hu.2, neg_lt.mp hu.1⟩
      (neg_le_neg huv)
  intro x hx y hy hxy
  simpa only [neg_neg] using hanti ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩
    ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩ (neg_le_neg hxy)

/-- **Monotone l'Hôpital rule (open-interval left-limit at `b`, nonincreasing)**. -/
theorem antitoneOn_div_sub_of_tendsto_nhdsLT {f g : ℝ → ℝ} {a b Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 Lf)) (hgb : Tendsto g (𝓝[<] b) (𝓝 Lg))
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo a b) := by
  have hres := monotoneOn_div_sub_of_tendsto_nhdsLT hfd.neg hgd hg' hfb.neg hgb
    fun x hx y hy hxy ↦ by simp only [deriv.neg', neg_div]; exact neg_le_neg (hanti hx hy hxy)
  intro x hx y hy hxy
  have hle := hres hx hy hxy
  simp only [Pi.neg_apply, neg_div_sub_eq] at hle
  exact neg_le_neg_iff.mp hle

/-- **Monotone l'Hôpital rule (open-interval left-limit at `b`, strictly increasing)**. -/
theorem strictMonoOn_div_sub_of_tendsto_nhdsLT {f g : ℝ → ℝ} {a b Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 Lf)) (hgb : Tendsto g (𝓝[<] b) (𝓝 Lg))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo a b) := by
  obtain ⟨hf₁, hg₁, hg₁', hf₁b, hg₁b, hrat⟩ := reflected_nhdsGT_data hfd hgd hg' hfb hgb
  have hanti := strictAntiOn_div_sub_of_tendsto_nhdsGT hf₁ hg₁ hg₁' hf₁b hg₁b fun u hu v hv huv ↦ by
    dsimp only; rw [hrat u hu, hrat v hv]
    exact hmono ⟨lt_neg.mp hv.2, neg_lt.mp hv.1⟩ ⟨lt_neg.mp hu.2, neg_lt.mp hu.1⟩
      (neg_lt_neg huv)
  intro x hx y hy hxy
  simpa only [neg_neg] using hanti ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩
    ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩ (neg_lt_neg hxy)

/-- **Monotone l'Hôpital rule (open-interval left-limit at `b`, strictly decreasing)**. -/
theorem strictAntiOn_div_sub_of_tendsto_nhdsLT {f g : ℝ → ℝ} {a b Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 Lf)) (hgb : Tendsto g (𝓝[<] b) (𝓝 Lg))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioo a b) := by
  have hres := strictMonoOn_div_sub_of_tendsto_nhdsLT hfd.neg hgd hg' hfb.neg hgb
    fun x hx y hy hxy ↦ by simp only [deriv.neg', neg_div]; exact neg_lt_neg (hanti hx hy hxy)
  intro x hx y hy hxy
  have hlt := hres hx hy hxy
  simp only [Pi.neg_apply, neg_div_sub_eq] at hlt
  exact neg_lt_neg_iff.mp hlt

/-- **Monotone l'Hôpital rule (open-interval zero left-limit at `b`, nondecreasing)**. -/
theorem monotoneOn_div_of_tendsto_nhdsLT_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    MonotoneOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [sub_zero] using monotoneOn_div_sub_of_tendsto_nhdsLT hfd hgd hg' hfb hgb hmono

/-- **Monotone l'Hôpital rule (open-interval zero left-limit at `b`, nonincreasing)**. -/
theorem antitoneOn_div_of_tendsto_nhdsLT_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    AntitoneOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [sub_zero] using antitoneOn_div_sub_of_tendsto_nhdsLT hfd hgd hg' hfb hgb hanti

/-- **Monotone l'Hôpital rule (open-interval zero left-limit at `b`, strictly increasing)**. -/
theorem strictMonoOn_div_of_tendsto_nhdsLT_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictMonoOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [sub_zero] using strictMonoOn_div_sub_of_tendsto_nhdsLT hfd hgd hg' hfb hgb hmono

/-- **Monotone l'Hôpital rule (open-interval zero left-limit at `b`, strictly decreasing)**. -/
theorem strictAntiOn_div_of_tendsto_nhdsLT_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioo a b)) (hgd : DifferentiableOn ℝ g (Set.Ioo a b))
    (hg' : ∀ x ∈ Set.Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioo a b)) :
    StrictAntiOn (fun x ↦ f x / g x) (Set.Ioo a b) := by
  simpa only [sub_zero] using strictAntiOn_div_sub_of_tendsto_nhdsLT hfd hgd hg' hfb hgb hanti

/-! ### Half-Line `(a, ∞)` Monotone l'Hôpital Rule -/

/-- **Monotone l'Hôpital rule on `(a, ∞)` (right-limit at `a`, nondecreasing)**. -/
theorem monotoneOn_div_sub_Ioi_of_tendsto_nhdsGT {f g : ℝ → ℝ} {a Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 Lf)) (hga : Tendsto g (𝓝[>] a) (𝓝 Lg))
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    MonotoneOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioi a) := by
  intro x hx y hy hxy
  have hsub : Set.Ioo a (max x y + 1) ⊆ Set.Ioi a := Set.Ioo_subset_Ioi_self
  exact (monotoneOn_div_sub_of_tendsto_nhdsGT (hfd.mono hsub) (hgd.mono hsub)
    (fun t ht ↦ hg' t ht.1) hfa hga (hmono.mono hsub))
    ⟨hx, by linarith [le_max_left x y]⟩ ⟨hy, by linarith [le_max_right x y]⟩ hxy

/-- **Monotone l'Hôpital rule on `(a, ∞)` (right-limit at `a`, nonincreasing)**. -/
theorem antitoneOn_div_sub_Ioi_of_tendsto_nhdsGT {f g : ℝ → ℝ} {a Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 Lf)) (hga : Tendsto g (𝓝[>] a) (𝓝 Lg))
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    AntitoneOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioi a) := by
  intro x hx y hy hxy
  have hsub : Set.Ioo a (max x y + 1) ⊆ Set.Ioi a := Set.Ioo_subset_Ioi_self
  exact (antitoneOn_div_sub_of_tendsto_nhdsGT (hfd.mono hsub) (hgd.mono hsub)
    (fun t ht ↦ hg' t ht.1) hfa hga (hanti.mono hsub))
    ⟨hx, by linarith [le_max_left x y]⟩ ⟨hy, by linarith [le_max_right x y]⟩ hxy

/-- **Monotone l'Hôpital rule on `(a, ∞)` (right-limit at `a`, strictly increasing)**. -/
theorem strictMonoOn_div_sub_Ioi_of_tendsto_nhdsGT {f g : ℝ → ℝ} {a Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 Lf)) (hga : Tendsto g (𝓝[>] a) (𝓝 Lg))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    StrictMonoOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioi a) := by
  intro x hx y hy hxy
  have hsub : Set.Ioo a (max x y + 1) ⊆ Set.Ioi a := Set.Ioo_subset_Ioi_self
  exact (strictMonoOn_div_sub_of_tendsto_nhdsGT (hfd.mono hsub) (hgd.mono hsub)
    (fun t ht ↦ hg' t ht.1) hfa hga (hmono.mono hsub))
    ⟨hx, by linarith [le_max_left x y]⟩ ⟨hy, by linarith [le_max_right x y]⟩ hxy

/-- **Monotone l'Hôpital rule on `(a, ∞)` (right-limit at `a`, strictly decreasing)**. -/
theorem strictAntiOn_div_sub_Ioi_of_tendsto_nhdsGT {f g : ℝ → ℝ} {a Lf Lg : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 Lf)) (hga : Tendsto g (𝓝[>] a) (𝓝 Lg))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    StrictAntiOn (fun x ↦ (f x - Lf) / (g x - Lg)) (Set.Ioi a) := by
  intro x hx y hy hxy
  have hsub : Set.Ioo a (max x y + 1) ⊆ Set.Ioi a := Set.Ioo_subset_Ioi_self
  exact (strictAntiOn_div_sub_of_tendsto_nhdsGT (hfd.mono hsub) (hgd.mono hsub)
    (fun t ht ↦ hg' t ht.1) hfa hga (hanti.mono hsub))
    ⟨hx, by linarith [le_max_left x y]⟩ ⟨hy, by linarith [le_max_right x y]⟩ hxy

/-- **Monotone l'Hôpital rule on `(a, ∞)` (zero right-limit at `a`, nondecreasing)**. -/
theorem monotoneOn_div_Ioi_of_tendsto_nhdsGT_zero {f g : ℝ → ℝ} {a : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    MonotoneOn (fun x ↦ f x / g x) (Set.Ioi a) := by
  simpa only [sub_zero] using monotoneOn_div_sub_Ioi_of_tendsto_nhdsGT hfd hgd hg' hfa hga hmono

/-- **Monotone l'Hôpital rule on `(a, ∞)` (zero right-limit at `a`, nonincreasing)**. -/
theorem antitoneOn_div_Ioi_of_tendsto_nhdsGT_zero {f g : ℝ → ℝ} {a : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    AntitoneOn (fun x ↦ f x / g x) (Set.Ioi a) := by
  simpa only [sub_zero] using antitoneOn_div_sub_Ioi_of_tendsto_nhdsGT hfd hgd hg' hfa hga hanti

/-- **Monotone l'Hôpital rule on `(a, ∞)` (zero right-limit at `a`, strictly increasing)**. -/
theorem strictMonoOn_div_Ioi_of_tendsto_nhdsGT_zero {f g : ℝ → ℝ} {a : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    StrictMonoOn (fun x ↦ f x / g x) (Set.Ioi a) := by
  simpa only [sub_zero] using strictMonoOn_div_sub_Ioi_of_tendsto_nhdsGT hfd hgd hg' hfa hga hmono

/-- **Monotone l'Hôpital rule on `(a, ∞)` (zero right-limit at `a`, strictly decreasing)**. -/
theorem strictAntiOn_div_Ioi_of_tendsto_nhdsGT_zero {f g : ℝ → ℝ} {a : ℝ}
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    StrictAntiOn (fun x ↦ f x / g x) (Set.Ioi a) := by
  simpa only [sub_zero] using strictAntiOn_div_sub_Ioi_of_tendsto_nhdsGT hfd hgd hg' hfa hga hanti

/-- **Monotone l'Hôpital rule on `(a, ∞)` from endpoint vanishing (nondecreasing)**. -/
theorem monotoneOn_div_Ioi_of_zero {f g : ℝ → ℝ} {a : ℝ}
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hfca : ContinuousWithinAt f (Set.Ioi a) a) (hgca : ContinuousWithinAt g (Set.Ioi a) a)
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hmono : MonotoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    MonotoneOn (fun x ↦ f x / g x) (Set.Ioi a) :=
  monotoneOn_div_Ioi_of_tendsto_nhdsGT_zero hfd hgd hg'
    (by simpa only [ContinuousWithinAt, hfa0] using hfca)
    (by simpa only [ContinuousWithinAt, hga0] using hgca) hmono

/-- **Monotone l'Hôpital rule on `(a, ∞)` from endpoint vanishing (nonincreasing)**. -/
theorem antitoneOn_div_Ioi_of_zero {f g : ℝ → ℝ} {a : ℝ}
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hfca : ContinuousWithinAt f (Set.Ioi a) a) (hgca : ContinuousWithinAt g (Set.Ioi a) a)
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hanti : AntitoneOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    AntitoneOn (fun x ↦ f x / g x) (Set.Ioi a) :=
  antitoneOn_div_Ioi_of_tendsto_nhdsGT_zero hfd hgd hg'
    (by simpa only [ContinuousWithinAt, hfa0] using hfca)
    (by simpa only [ContinuousWithinAt, hga0] using hgca) hanti

/-- **Monotone l'Hôpital rule on `(a, ∞)` from endpoint vanishing (strictly increasing)**. -/
theorem strictMonoOn_div_Ioi_of_zero {f g : ℝ → ℝ} {a : ℝ}
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hfca : ContinuousWithinAt f (Set.Ioi a) a) (hgca : ContinuousWithinAt g (Set.Ioi a) a)
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    StrictMonoOn (fun x ↦ f x / g x) (Set.Ioi a) :=
  strictMonoOn_div_Ioi_of_tendsto_nhdsGT_zero hfd hgd hg'
    (by simpa only [ContinuousWithinAt, hfa0] using hfca)
    (by simpa only [ContinuousWithinAt, hga0] using hgca) hmono

/-- **Monotone l'Hôpital rule on `(a, ∞)` from endpoint vanishing (strictly decreasing)**. -/
theorem strictAntiOn_div_Ioi_of_zero {f g : ℝ → ℝ} {a : ℝ}
    (hfa0 : f a = 0) (hga0 : g a = 0)
    (hfca : ContinuousWithinAt f (Set.Ioi a) a) (hgca : ContinuousWithinAt g (Set.Ioi a) a)
    (hfd : DifferentiableOn ℝ f (Set.Ioi a)) (hgd : DifferentiableOn ℝ g (Set.Ioi a))
    (hg' : ∀ x ∈ Set.Ioi a, deriv g x ≠ 0)
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Set.Ioi a)) :
    StrictAntiOn (fun x ↦ f x / g x) (Set.Ioi a) :=
  strictAntiOn_div_Ioi_of_tendsto_nhdsGT_zero hfd hgd hg'
    (by simpa only [ContinuousWithinAt, hfa0] using hfca)
    (by simpa only [ContinuousWithinAt, hga0] using hgca) hanti

/-! ### Quotient-Monotonicity Superadditivity and Subadditivity -/

/-- **Quotient-monotonicity superadditivity criterion**: if `s ⊆ (0, ∞)` and `x ↦ f x / x` is
nondecreasing on `s`, then `f x + f y ≤ f (x + y)` for all `x, y ∈ s` with `x + y ∈ s`. -/
theorem superadditive_of_monotoneOn_div_id {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : MonotoneOn (fun x ↦ f x / x) s) (hs : s ⊆ Set.Ioi 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x + y ∈ s) :
    f x + f y ≤ f (x + y) := by
  have hx0 : 0 < x := hs hx
  have hy0 : 0 < y := hs hy
  have hxy0 : 0 < x + y := hs hxy
  have h1 : f x ≤ x * (f (x + y) / (x + y)) :=
    (div_le_iff₀ hx0).mp (hmono hx hxy (by linarith)) |>.trans_eq (mul_comm _ _)
  have h2 : f y ≤ y * (f (x + y) / (x + y)) :=
    (div_le_iff₀ hy0).mp (hmono hy hxy (by linarith)) |>.trans_eq (mul_comm _ _)
  calc f x + f y ≤ x * (f (x + y) / (x + y)) + y * (f (x + y) / (x + y)) := add_le_add h1 h2
    _ = (x + y) * (f (x + y) / (x + y)) := by ring
    _ = f (x + y) := mul_div_cancel₀ _ hxy0.ne'

/-- **Quotient-monotonicity strict superadditivity criterion**: if `s ⊆ (0, ∞)` and `x ↦ f x / x`
is strictly increasing on `s`, then `f x + f y < f (x + y)` for all `x, y ∈ s` with
`x + y ∈ s`. -/
theorem strictSuperadditive_of_strictMonoOn_div_id {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : StrictMonoOn (fun x ↦ f x / x) s) (hs : s ⊆ Set.Ioi 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x + y ∈ s) :
    f x + f y < f (x + y) := by
  have hx0 : 0 < x := hs hx
  have hy0 : 0 < y := hs hy
  have hxy0 : 0 < x + y := hs hxy
  have h1 : f x < x * (f (x + y) / (x + y)) :=
    (div_lt_iff₀ hx0).mp (hmono hx hxy (by linarith)) |>.trans_eq (mul_comm _ _)
  have h2 : f y < y * (f (x + y) / (x + y)) :=
    (div_lt_iff₀ hy0).mp (hmono hy hxy (by linarith)) |>.trans_eq (mul_comm _ _)
  calc f x + f y < x * (f (x + y) / (x + y)) + y * (f (x + y) / (x + y)) := add_lt_add h1 h2
    _ = (x + y) * (f (x + y) / (x + y)) := by ring
    _ = f (x + y) := mul_div_cancel₀ _ hxy0.ne'

/-- **Quotient-monotonicity subadditivity criterion**: if `s ⊆ (0, ∞)` and `x ↦ f x / x` is
nonincreasing on `s`, then `f (x + y) ≤ f x + f y` for all `x, y ∈ s` with `x + y ∈ s`. -/
theorem subadditive_of_antitoneOn_div_id {f : ℝ → ℝ} {s : Set ℝ}
    (hanti : AntitoneOn (fun x ↦ f x / x) s) (hs : s ⊆ Set.Ioi 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x + y ∈ s) :
    f (x + y) ≤ f x + f y := by
  have hmono : MonotoneOn (fun x ↦ (-f x) / x) s := by simpa [neg_div] using hanti.neg
  linarith [superadditive_of_monotoneOn_div_id hmono hs hx hy hxy]

/-- **Quotient-monotonicity strict subadditivity criterion**: if `s ⊆ (0, ∞)` and `x ↦ f x / x`
is strictly decreasing on `s`, then `f (x + y) < f x + f y` for all `x, y ∈ s` with
`x + y ∈ s`. -/
theorem strictSubadditive_of_strictAntiOn_div_id {f : ℝ → ℝ} {s : Set ℝ}
    (hanti : StrictAntiOn (fun x ↦ f x / x) s) (hs : s ⊆ Set.Ioi 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x + y ∈ s) :
    f (x + y) < f x + f y := by
  have hmono : StrictMonoOn (fun x ↦ (-f x) / x) s := by simpa [neg_div] using hanti.neg
  linarith [strictSuperadditive_of_strictMonoOn_div_id hmono hs hx hy hxy]

/-- Specialization of `PaperLib.Real.superadditive_of_monotoneOn_div_id` to `(0, ∞)`. -/
theorem superadditive_Ioi_of_monotoneOn_div_id {f : ℝ → ℝ}
    (hmono : MonotoneOn (fun x ↦ f x / x) (Set.Ioi 0)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x + f y ≤ f (x + y) :=
  superadditive_of_monotoneOn_div_id hmono Set.Subset.rfl hx hy (add_pos hx hy)

/-- Specialization of `PaperLib.Real.strictSuperadditive_of_strictMonoOn_div_id` to
`(0, ∞)`. -/
theorem strictSuperadditive_Ioi_of_strictMonoOn_div_id {f : ℝ → ℝ}
    (hmono : StrictMonoOn (fun x ↦ f x / x) (Set.Ioi 0)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f x + f y < f (x + y) :=
  strictSuperadditive_of_strictMonoOn_div_id hmono Set.Subset.rfl hx hy (add_pos hx hy)

/-- Specialization of `PaperLib.Real.subadditive_of_antitoneOn_div_id` to `(0, ∞)`. -/
theorem subadditive_Ioi_of_antitoneOn_div_id {f : ℝ → ℝ}
    (hanti : AntitoneOn (fun x ↦ f x / x) (Set.Ioi 0)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f (x + y) ≤ f x + f y :=
  subadditive_of_antitoneOn_div_id hanti Set.Subset.rfl hx hy (add_pos hx hy)

/-- Specialization of `PaperLib.Real.strictSubadditive_of_strictAntiOn_div_id` to
`(0, ∞)`. -/
theorem strictSubadditive_Ioi_of_strictAntiOn_div_id {f : ℝ → ℝ}
    (hanti : StrictAntiOn (fun x ↦ f x / x) (Set.Ioi 0)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f (x + y) < f x + f y :=
  strictSubadditive_of_strictAntiOn_div_id hanti Set.Subset.rfl hx hy (add_pos hx hy)

end PaperLib.Real
