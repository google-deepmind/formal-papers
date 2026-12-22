/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Continuous

/-!
# Scalar Concave Subdifferentials, One-Sided Derivatives, and Envelope Differentiability

Subdifferential calculus and differentiability results for real-valued concave functions on
intervals in $\mathbb{R}$: characterization of the concave subdifferential via right- and
left-derivatives, intermediate and mean value theorems for concave subdifferentials, the
one-dimensional Benveniste--Scheinkman envelope differentiability lemma, and almost-everywhere
second differentiability of scalar concave functions.

## Main declarations

* `ConcaveOn.scalarSubdiff`, `ConcaveOn.scalarSubdiff_def`, `ConcaveOn.mem_scalarSubdiff_iff`:
  subdifferential (superdifferential) of a scalar concave function.
* `ConcaveOn.hasDerivWithinAt_rightDeriv_of_mem_interior`,
  `ConcaveOn.hasDerivWithinAt_leftDeriv_of_mem_interior`,
  `ConcaveOn.rightDeriv_le_leftDeriv_of_mem_interior`,
  `ConcaveOn.antitoneOn_rightDeriv`, `ConcaveOn.antitoneOn_leftDeriv`:
  one-sided differentiability and monotonicity on the interior.
* `ConcaveOn.scalarSubdiff_eq_Icc_of_mem_interior`,
  `ConcaveOn.nonempty_scalarSubdiff_of_mem_interior`:
  interval representation $\partial G(x) = [D_+ G(x), D_- G(x)]$.
* `ConcaveOn.exists_mem_scalarSubdiff_of_le_of_le`,
  `ConcaveOn.exists_slope_mem_scalarSubdiff`:
  intermediate value and mean value theorems for scalar concave subdifferentials.
* `ConcaveOn.hasDerivAt_of_le_of_hasDerivAt`:
  one-dimensional Benveniste--Scheinkman envelope differentiability criterion.
* `ConcaveOn.ae_differentiableAt_deriv`:
  almost-everywhere second differentiability of a differentiable scalar concave function.

## References

* Yuhki Hosoya, *On the Fragility of the Basis on the Hamilton-Jacobi-Bellman Equation in
  Economic Dynamics*, arXiv:2203.10595 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ConcaveOn

section Subdifferential

/-- The concave subdifferential (superdifferential) of `G : ℝ → ℝ` on `U : Set ℝ` at `x : ℝ`:
the set of slopes `p : ℝ` satisfying `G y - G x ≤ p * (y - x)` for all `y ∈ U`. -/
@[expose] def scalarSubdiff (U : Set ℝ) (G : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {p : ℝ | ∀ y ∈ U, G y - G x ≤ p * (y - x)}

/-- Definitional unfolding of `ConcaveOn.scalarSubdiff`. -/
theorem scalarSubdiff_def (U : Set ℝ) (G : ℝ → ℝ) (x : ℝ) :
    scalarSubdiff U G x = {p : ℝ | ∀ y ∈ U, G y - G x ≤ p * (y - x)} := rfl

/-- Membership characterization for `ConcaveOn.scalarSubdiff`. -/
theorem mem_scalarSubdiff_iff {U : Set ℝ} {G : ℝ → ℝ} {x p : ℝ} :
    p ∈ scalarSubdiff U G x ↔ ∀ y ∈ U, G y - G x ≤ p * (y - x) := Iff.rfl

end Subdifferential

section OneSidedDeriv

variable {U : Set ℝ} {G : ℝ → ℝ} {x : ℝ}

/-- Right differentiability of a scalar concave function at an interior point. -/
theorem hasDerivWithinAt_rightDeriv_of_mem_interior (hfc : ConcaveOn ℝ U G)
    (hx : x ∈ interior U) :
    HasDerivWithinAt G (derivWithin G (Ioi x) x) (Ioi x) x := by
  have hneg := hfc.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have hd : HasDerivWithinAt G (-derivWithin (-G) (Ioi x) x) (Ioi x) x := by
    simpa only [Pi.neg_apply, neg_neg] using hneg.neg
  rwa [hd.derivWithin (uniqueDiffWithinAt_Ioi x)]

/-- Left differentiability of a scalar concave function at an interior point. -/
theorem hasDerivWithinAt_leftDeriv_of_mem_interior (hfc : ConcaveOn ℝ U G)
    (hx : x ∈ interior U) :
    HasDerivWithinAt G (derivWithin G (Iio x) x) (Iio x) x := by
  have hneg := hfc.neg.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have hd : HasDerivWithinAt G (-derivWithin (-G) (Iio x) x) (Iio x) x := by
    simpa only [Pi.neg_apply, neg_neg] using hneg.neg
  rwa [hd.derivWithin (uniqueDiffWithinAt_Iio x)]

/-- At any interior point of a scalar concave function, the right derivative is at most the
left derivative. -/
theorem rightDeriv_le_leftDeriv_of_mem_interior (hfc : ConcaveOn ℝ U G) (hx : x ∈ interior U) :
    derivWithin G (Ioi x) x ≤ derivWithin G (Iio x) x := by
  have hle := hfc.neg.leftDeriv_le_rightDeriv_of_mem_interior hx
  have hr : derivWithin (-G) (Ioi x) x = -derivWithin G (Ioi x) x :=
    (hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hx).neg.derivWithin (uniqueDiffWithinAt_Ioi x)
  have hl : derivWithin (-G) (Iio x) x = -derivWithin G (Iio x) x :=
    (hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hx).neg.derivWithin (uniqueDiffWithinAt_Iio x)
  linarith

/-- The right derivative of a scalar concave function is antitone on the interior. -/
theorem antitoneOn_rightDeriv (hfc : ConcaveOn ℝ U G) :
    AntitoneOn (fun y ↦ derivWithin G (Ioi y) y) (interior U) := by
  intro y hy z hz hyz
  have hm := hfc.neg.monotoneOn_rightDeriv hy hz hyz
  have hry : derivWithin (-G) (Ioi y) y = -derivWithin G (Ioi y) y :=
    (hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hy).neg.derivWithin (uniqueDiffWithinAt_Ioi y)
  have hrz : derivWithin (-G) (Ioi z) z = -derivWithin G (Ioi z) z :=
    (hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hz).neg.derivWithin (uniqueDiffWithinAt_Ioi z)
  linarith

/-- The left derivative of a scalar concave function is antitone on the interior. -/
theorem antitoneOn_leftDeriv (hfc : ConcaveOn ℝ U G) :
    AntitoneOn (fun y ↦ derivWithin G (Iio y) y) (interior U) := by
  intro y hy z hz hyz
  have hm := hfc.neg.monotoneOn_leftDeriv hy hz hyz
  have hly : derivWithin (-G) (Iio y) y = -derivWithin G (Iio y) y :=
    (hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hy).neg.derivWithin (uniqueDiffWithinAt_Iio y)
  have hlz : derivWithin (-G) (Iio z) z = -derivWithin G (Iio z) z :=
    (hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hz).neg.derivWithin (uniqueDiffWithinAt_Iio z)
  linarith

/-- Characterization of the concave subdifferential at an interior point as the closed interval
`[D_+ G(x), D_- G(x)]`. -/
theorem scalarSubdiff_eq_Icc_of_mem_interior (hfc : ConcaveOn ℝ U G) (hx : x ∈ interior U) :
    scalarSubdiff U G x = Icc (derivWithin G (Ioi x) x) (derivWithin G (Iio x) x) := by
  ext p
  simp only [mem_scalarSubdiff_iff, mem_Icc]
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · have htend := hasDerivWithinAt_iff_tendsto_slope.mp
        (hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hx)
      simp only [mem_Ioi, lt_self_iff_false, not_false_eq_true,
        sdiff_singleton_eq_self] at htend
      have hnhds : Ioi x ∩ U ∈ 𝓝[>] x :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx))
      refine le_of_tendsto htend (Filter.eventually_of_mem hnhds ?_)
      rintro y ⟨hyx : x < y, hyU⟩
      rw [slope_def_field]
      exact (div_le_iff₀ (sub_pos.mpr hyx)).mpr (hp y hyU)
    · have htend := hasDerivWithinAt_iff_tendsto_slope.mp
        (hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hx)
      simp only [mem_Iio, lt_self_iff_false, not_false_eq_true,
        sdiff_singleton_eq_self] at htend
      have hnhds : Iio x ∩ U ∈ 𝓝[<] x :=
        inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx))
      refine ge_of_tendsto htend (Filter.eventually_of_mem hnhds ?_)
      rintro y ⟨hyx : y < x, hyU⟩
      rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
      refine (le_div_iff₀ (sub_pos.mpr hyx)).mpr ?_
      linarith [hp y hyU]
  · rintro ⟨hpr, hpl⟩ y hyU
    rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hsl : derivWithin G (Iio x) x ≤ slope G y x :=
        hfc.leftDeriv_le_slope hyU (interior_subset hx) hyx
          (hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hx).differentiableWithinAt
      rw [slope_def_field] at hsl
      have hmul : p * (x - y) ≤ G x - G y :=
        (le_div_iff₀ (sub_pos.mpr hyx)).mp (hpl.trans hsl)
      linarith
    · simp
    · have hsl : slope G x y ≤ derivWithin G (Ioi x) x :=
        hfc.slope_le_rightDeriv (interior_subset hx) hyU hxy
          (hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hx).differentiableWithinAt
      rw [slope_def_field] at hsl
      have hmul : G y - G x ≤ p * (y - x) :=
        (div_le_iff₀ (sub_pos.mpr hxy)).mp (hsl.trans hpr)
      linarith

/-- Nonemptiness of the scalar concave subdifferential at an interior point. -/
theorem nonempty_scalarSubdiff_of_mem_interior (hfc : ConcaveOn ℝ U G) (hx : x ∈ interior U) :
    (scalarSubdiff U G x).Nonempty := by
  rw [hfc.scalarSubdiff_eq_Icc_of_mem_interior hx]
  exact nonempty_Icc.mpr (hfc.rightDeriv_le_leftDeriv_of_mem_interior hx)

end OneSidedDeriv

section IVTAndMVT

variable {U : Set ℝ} {G : ℝ → ℝ}

/-- **Intermediate value theorem for scalar concave subdifferentials.**
If `G` is concave on `U`, `x₁ < x₂` are interior points of `U`, `p ∈ ∂G(x₁)`, `q ∈ ∂G(x₂)`, and
`q ≤ r ≤ p`, then there exists `x ∈ [x₁, x₂]` such that `r ∈ ∂G(x)`. -/
theorem exists_mem_scalarSubdiff_of_le_of_le (hfc : ConcaveOn ℝ U G)
    {x₁ x₂ p q r : ℝ} (hx₁ : x₁ ∈ interior U) (hx₂ : x₂ ∈ interior U) (hx₁₂ : x₁ < x₂)
    (hp : p ∈ scalarSubdiff U G x₁) (hq : q ∈ scalarSubdiff U G x₂)
    (hqr : q ≤ r) (hrp : r ≤ p) :
    ∃ x ∈ Icc x₁ x₂, r ∈ scalarSubdiff U G x := by
  rw [hfc.scalarSubdiff_eq_Icc_of_mem_interior hx₁] at hp
  rw [hfc.scalarSubdiff_eq_Icc_of_mem_interior hx₂] at hq
  by_cases hr₁ : derivWithin G (Ioi x₁) x₁ ≤ r
  · refine ⟨x₁, left_mem_Icc.mpr hx₁₂.le, ?_⟩
    rw [hfc.scalarSubdiff_eq_Icc_of_mem_interior hx₁]
    exact ⟨hr₁, hrp.trans hp.2⟩
  by_cases hr₂ : r ≤ derivWithin G (Iio x₂) x₂
  · refine ⟨x₂, right_mem_Icc.mpr hx₁₂.le, ?_⟩
    rw [hfc.scalarSubdiff_eq_Icc_of_mem_interior hx₂]
    exact ⟨hq.1.trans hqr, hr₂⟩
  push Not at hr₁ hr₂
  have hIcc_int : Icc x₁ x₂ ⊆ interior U :=
    hfc.1.interior.ordConnected.out hx₁ hx₂
  let g : ℝ → ℝ := fun y ↦ G y - r * y
  have hg_cont : ContinuousOn g (Icc x₁ x₂) :=
    (hfc.continuousOn_interior.mono hIcc_int).sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨x, hxI, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx₁₂.le) hg_cont
  have hx_ne₁ : x ≠ x₁ := by
    intro hxeq
    subst hxeq
    have hdg : HasDerivWithinAt g (derivWithin G (Ioi x) x - r) (Ioi x) x :=
      ((hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hx₁).sub
        ((hasDerivAt_id x).const_mul r).hasDerivWithinAt).congr_deriv (by ring)
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hdg
    simp only [mem_Ioi, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self] at htend
    have hev : ∀ᶠ y in 𝓝[>] x, 0 < slope g x y :=
      htend.eventually (lt_mem_nhds (sub_pos.mpr hr₁))
    obtain ⟨y, hy⟩ := (hev.and (Ioo_mem_nhdsGT hx₁₂)).exists
    have hpos : 0 < (g y - g x) / (y - x) := by simpa [slope_def_field] using hy.1
    have hgy : g x < g y := by
      have := (div_pos_iff_of_pos_right (sub_pos.mpr hy.2.1)).mp hpos
      linarith
    exact not_lt_of_ge (hxmax (Ioo_subset_Icc_self hy.2)) hgy
  have hx_ne₂ : x ≠ x₂ := by
    intro hxeq
    subst hxeq
    have hdg : HasDerivWithinAt g (derivWithin G (Iio x) x - r) (Iio x) x :=
      ((hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hx₂).sub
        ((hasDerivAt_id x).const_mul r).hasDerivWithinAt).congr_deriv (by ring)
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hdg
    simp only [mem_Iio, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self] at htend
    have hev : ∀ᶠ y in 𝓝[<] x, slope g x y < 0 :=
      htend.eventually (gt_mem_nhds (sub_neg.mpr hr₂))
    obtain ⟨y, hy⟩ := (hev.and (Ioo_mem_nhdsLT hx₁₂)).exists
    have hneg : (g y - g x) / (y - x) < 0 := by simpa [slope_def_field] using hy.1
    have hgy : g x < g y := by
      have hsub_neg : y - x < 0 := sub_neg.mpr hy.2.2
      have hnum_pos : 0 < g y - g x := by
        by_contra hle
        have : (g y - g x) / (y - x) ≥ 0 := div_nonneg_of_nonpos (not_lt.mp hle) hsub_neg.le
        linarith
      linarith
    exact not_lt_of_ge (hxmax (Ioo_subset_Icc_self hy.2)) hgy
  have hx_ioo : x ∈ Ioo x₁ x₂ :=
    ⟨lt_of_le_of_ne hxI.1 hx_ne₁.symm, lt_of_le_of_ne hxI.2 hx_ne₂⟩
  have hx_int : x ∈ interior U := hIcc_int hxI
  refine ⟨x, hxI, ?_⟩
  rw [hfc.scalarSubdiff_eq_Icc_of_mem_interior hx_int]
  refine ⟨?_, ?_⟩
  · have hdg : HasDerivWithinAt g (derivWithin G (Ioi x) x - r) (Ioi x) x :=
      ((hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hx_int).sub
        ((hasDerivAt_id x).const_mul r).hasDerivWithinAt).congr_deriv (by ring)
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hdg
    simp only [mem_Ioi, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self] at htend
    have hnonpos : derivWithin G (Ioi x) x - r ≤ 0 := by
      refine le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hx_ioo.2) ?_)
      intro y hy
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hxmax ⟨hx_ioo.1.le.trans hy.1.le, hy.2.le⟩)) (sub_nonneg.mpr hy.1.le)
    linarith
  · have hdg : HasDerivWithinAt g (derivWithin G (Iio x) x - r) (Iio x) x :=
      ((hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hx_int).sub
        ((hasDerivAt_id x).const_mul r).hasDerivWithinAt).congr_deriv (by ring)
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hdg
    simp only [mem_Iio, lt_self_iff_false, not_false_eq_true, sdiff_singleton_eq_self] at htend
    have hnonneg : 0 ≤ derivWithin G (Iio x) x - r := by
      refine ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hx_ioo.1) ?_)
      intro y hy
      rw [slope_def_field]
      exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (hxmax ⟨hy.1.le, hy.2.le.trans hx_ioo.2.le⟩)) (sub_nonpos.mpr hy.2.le)
    linarith

/-- **Mean value theorem for scalar concave subdifferentials.**
If `G` is concave on `U` and `x₁ < x₂` are interior points of `U`, then there exists
`x ∈ [x₁, x₂]` such that `(G x₂ - G x₁) / (x₂ - x₁) ∈ ∂G(x)`. -/
theorem exists_slope_mem_scalarSubdiff (hfc : ConcaveOn ℝ U G)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ interior U) (hx₂ : x₂ ∈ interior U) (hx₁₂ : x₁ < x₂) :
    ∃ x ∈ Icc x₁ x₂, (G x₂ - G x₁) / (x₂ - x₁) ∈ scalarSubdiff U G x := by
  have hp : derivWithin G (Iio x₁) x₁ ∈ scalarSubdiff U G x₁ := by
    rw [hfc.scalarSubdiff_eq_Icc_of_mem_interior hx₁]
    exact right_mem_Icc.mpr (hfc.rightDeriv_le_leftDeriv_of_mem_interior hx₁)
  have hq : derivWithin G (Ioi x₂) x₂ ∈ scalarSubdiff U G x₂ := by
    rw [hfc.scalarSubdiff_eq_Icc_of_mem_interior hx₂]
    exact left_mem_Icc.mpr (hfc.rightDeriv_le_leftDeriv_of_mem_interior hx₂)
  have hqr : derivWithin G (Ioi x₂) x₂ ≤ (G x₂ - G x₁) / (x₂ - x₁) := by
    have h1 := hfc.rightDeriv_le_leftDeriv_of_mem_interior hx₂
    have h2 := hfc.leftDeriv_le_slope (interior_subset hx₁) (interior_subset hx₂) hx₁₂
      (hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hx₂).differentiableWithinAt
    rw [slope_def_field] at h2
    exact h1.trans h2
  have hrp : (G x₂ - G x₁) / (x₂ - x₁) ≤ derivWithin G (Iio x₁) x₁ := by
    have h1 := hfc.slope_le_rightDeriv (interior_subset hx₁) (interior_subset hx₂) hx₁₂
      (hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hx₁).differentiableWithinAt
    have h2 := hfc.rightDeriv_le_leftDeriv_of_mem_interior hx₁
    rw [slope_def_field] at h1
    exact h1.trans h2
  exact hfc.exists_mem_scalarSubdiff_of_le_of_le hx₁ hx₂ hx₁₂ hp hq hqr hrp

end IVTAndMVT

section EnvelopeAndSecondDeriv

variable {U : Set ℝ} {G W : ℝ → ℝ} {x₀ w' : ℝ}

/-- **One-dimensional Benveniste--Scheinkman differentiability criterion.**
If `G` is concave on `U`, `x₀ ∈ interior U`, `W ≤ G` on `U` with `W x₀ = G x₀`, and `W` has
derivative `w'` at `x₀`, then `G` is differentiable at `x₀` with derivative `w'`. -/
theorem hasDerivAt_of_le_of_hasDerivAt (hfc : ConcaveOn ℝ U G) (hx₀ : x₀ ∈ interior U)
    (hle : ∀ x ∈ U, W x ≤ G x) (heq : W x₀ = G x₀) (hW : HasDerivAt W w' x₀) :
    HasDerivAt G w' x₀ := by
  have hw_le_r : w' ≤ derivWithin G (Ioi x₀) x₀ := by
    have htend : Tendsto (slope W x₀) (𝓝[>] x₀) (𝓝 w') :=
      (hasDerivAt_iff_tendsto_slope.mp hW).mono_left
        (nhdsWithin_mono x₀ fun _ (hx : x₀ < _) ↦ hx.ne')
    have hnhds : Ioi x₀ ∩ U ∈ 𝓝[>] x₀ :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx₀))
    refine le_of_tendsto htend (Filter.eventually_of_mem hnhds ?_)
    rintro x ⟨hx : x₀ < x, hxU⟩
    have hsl : slope G x₀ x ≤ derivWithin G (Ioi x₀) x₀ :=
      hfc.slope_le_rightDeriv (interior_subset hx₀) hxU hx
        (hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hx₀).differentiableWithinAt
    rw [slope_def_field] at hsl ⊢
    rw [← heq] at hsl
    exact ((div_le_div_iff_of_pos_right (sub_pos.mpr hx)).mpr
      (sub_le_sub_right (hle x hxU) (W x₀))).trans hsl
  have hl_le_w : derivWithin G (Iio x₀) x₀ ≤ w' := by
    have htend : Tendsto (slope W x₀) (𝓝[<] x₀) (𝓝 w') :=
      (hasDerivAt_iff_tendsto_slope.mp hW).mono_left
        (nhdsWithin_mono x₀ fun _ (hx : _ < x₀) ↦ hx.ne)
    have hnhds : Iio x₀ ∩ U ∈ 𝓝[<] x₀ :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx₀))
    refine ge_of_tendsto htend (Filter.eventually_of_mem hnhds ?_)
    rintro x ⟨hx : x < x₀, hxU⟩
    have hsl : derivWithin G (Iio x₀) x₀ ≤ slope G x x₀ :=
      hfc.leftDeriv_le_slope hxU (interior_subset hx₀) hx
        (hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hx₀).differentiableWithinAt
    rw [slope_def_field] at hsl ⊢
    rw [← neg_div_neg_eq (W x - W x₀) (x - x₀), neg_sub, neg_sub, heq]
    have hstep : (G x₀ - G x) / (x₀ - x) ≤ (G x₀ - W x) / (x₀ - x) :=
      (div_le_div_iff_of_pos_right (sub_pos.mpr hx)).mpr (sub_le_sub_left (hle x hxU) (G x₀))
    exact hsl.trans hstep
  have hrl := hfc.rightDeriv_le_leftDeriv_of_mem_interior hx₀
  have hr_eq : derivWithin G (Ioi x₀) x₀ = w' := le_antisymm (hrl.trans hl_le_w) hw_le_r
  have hl_eq : derivWithin G (Iio x₀) x₀ = w' := le_antisymm hl_le_w (hw_le_r.trans hrl)
  have hr : HasDerivWithinAt G w' (Ici x₀) x₀ :=
    (hr_eq ▸ hfc.hasDerivWithinAt_rightDeriv_of_mem_interior hx₀).Ici_of_Ioi
  have hl : HasDerivWithinAt G w' (Iic x₀) x₀ :=
    (hl_eq ▸ hfc.hasDerivWithinAt_leftDeriv_of_mem_interior hx₀).Iic_of_Iio
  have huniv : HasDerivWithinAt G w' univ x₀ := by
    simpa only [Iic_union_Ici] using hl.union hr
  exact hasDerivWithinAt_univ.mp huniv

/-- **Almost-everywhere second differentiability of a differentiable scalar concave function.**
If `G` is concave on `U` and differentiable at every point of `interior U`, then `deriv G` is
differentiable almost everywhere on `interior U` (one-dimensional Alexandrov theorem). -/
theorem ae_differentiableAt_deriv (hfc : ConcaveOn ℝ U G)
    (hdiff : ∀ x ∈ interior U, DifferentiableAt ℝ G x) :
    ∀ᵐ x ∂volume.restrict (interior U), DifferentiableAt ℝ (deriv G) x := by
  have hfc_int : ConcaveOn ℝ (interior U) G := hfc.subset interior_subset hfc.1.interior
  have hanti : AntitoneOn (deriv G) (interior U) := hfc_int.antitoneOn_deriv hdiff
  let P : ℚ × ℚ → Prop := fun p ↦ (p.1 : ℝ) < (p.2 : ℝ) ∧ Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ interior U
  have hcov : interior U ⊆ ⋃ p : {p : ℚ × ℚ // P p}, Ioo (p.val.1 : ℝ) (p.val.2 : ℝ) := by
    intro x hx
    obtain ⟨a, b, hxab, habU⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hx)
    obtain ⟨q₁, hq₁a, hq₁x⟩ := exists_rat_btwn hxab.1
    obtain ⟨q₂, hqx₂, hq₂b⟩ := exists_rat_btwn hxab.2
    have hP : P (q₁, q₂) :=
      ⟨hq₁x.trans hqx₂, fun y hy ↦ habU ⟨hq₁a.trans_le hy.1, hy.2.trans_lt hq₂b⟩⟩
    exact mem_iUnion.mpr ⟨⟨(q₁, q₂), hP⟩, ⟨hq₁x, hqx₂⟩⟩
  rw [ae_restrict_iff' measurableSet_interior]
  have hae_pair : ∀ p : {p : ℚ × ℚ // P p},
      ∀ᵐ x : ℝ, x ∈ Ioo (p.val.1 : ℝ) (p.val.2 : ℝ) → DifferentiableAt ℝ (deriv G) x := by
    rintro ⟨⟨q₁, q₂⟩, hq₁₂, hsub⟩
    let clamp : ℝ → ℝ := fun x ↦ max (q₁ : ℝ) (min (q₂ : ℝ) x)
    have hclamp_mono : Monotone clamp := fun x y hxy ↦
      max_le_max_left _ (min_le_min_left _ hxy)
    have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc (q₁ : ℝ) (q₂ : ℝ) := fun x ↦
      ⟨le_max_left _ _, max_le hq₁₂.le (min_le_left _ _)⟩
    have hext_anti : Antitone (fun x ↦ deriv G (clamp x)) := fun x y hxy ↦
      hanti (hsub (hclamp_mem x)) (hsub (hclamp_mem y)) (hclamp_mono hxy)
    filter_upwards [hext_anti.neg.ae_differentiableAt] with x hx hxI
    have hx_diff : DifferentiableAt ℝ (fun y ↦ deriv G (clamp y)) x := by
      simpa using hx.neg
    refine hx_diff.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy
    simp [clamp, min_eq_right hy.2.le, max_eq_right hy.1.le]
  filter_upwards [ae_all_iff.mpr hae_pair] with x hall hxU
  obtain ⟨p, hxp⟩ := mem_iUnion.mp (hcov hxU)
  exact hall p hxp

end EnvelopeAndSecondDeriv

end ConcaveOn
