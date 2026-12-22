module

public import PaperLib.Analysis.Real.DiniDeriv

import PaperLib.Data.EReal.Lattice
import PaperLib.Topology.Semicontinuity.BaireApproximation
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semicontinuous Dini Integral Inequalities, Bruckner–Ostrow Convexity, and Local Semiconvexity

This module develops one-sided semicontinuous monotonicity and integral comparison principles for
extended-real Dini derivatives on `ℝ`, proves the Bruckner–Ostrow Dini convexity criterion and
countable-exceptional differentiability of convex and locally semiconvex functions, and establishes
the exponential-factor Dini monotonicity theorem for `t ↦ exp (c * t) * upperRightDini f t`.

## Main declarations

* `Real.antitoneOn_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos`,
  `Real.monotoneOn_of_upperSemicontinuousOn_of_upperRightDini_nonneg`,
  `Real.le_of_lowerSemicontinuousOn_of_continuousWithinAt_of_lowerRightDini_nonpos`:
  semicontinuous Dini antitonicity and monotonicity criteria on closed and open intervals.
* `Real.sub_le_intervalIntegral_of_lowerRightDini_le`,
  `Real.sub_le_intervalIntegral_of_upperRightDini_le`,
  `Real.upperRightDini_le_of_sub_le_intervalIntegral`,
  `Real.sub_le_intervalIntegral_iff_upperRightDini_le`:
  Muratori–Savaré integral–Dini lemma, its converse at upper-semicontinuity points, and equivalence.
* `Real.convexOn_of_monotoneOn_upperRightDini` (and `lowerRightDini`, `upperLeftDini`,
  `lowerLeftDini`), `Real.convexOn_iff_monotoneOn_upperRightDini`,
  `Real.exists_hasDerivWithinAt_Ioi_of_convexOn`, `Real.exists_hasDerivWithinAt_Iio_of_convexOn`,
  `Real.countable_not_differentiableAt_of_convexOn`:
  Bruckner–Ostrow convexity criteria and differentiability properties of convex functions.
* `Real.LocallySemiconvexOn`, `Real.LocallySemiconvexOn.continuousOn`,
  `Real.LocallySemiconvexOn.exists_hasDerivWithinAt_Ioi`,
  `Real.LocallySemiconvexOn.exists_hasDerivWithinAt_Iio`,
  `Real.LocallySemiconvexOn.countable_not_differentiableAt`:
  local semiconvexity predicate and regularity theory on open subsets of `ℝ`.
* `Real.upperRightDini_exp_mul_sub_integral`,
  `Real.convexOn_exp_mul_sub_integral_of_monotoneOn_exp_upperRightDini`,
  `Real.locallySemiconvexOn_of_monotoneOn_exp_upperRightDini`,
  `Real.convexOn_of_monotoneOn_exp_upperRightDini_of_antitoneOn`:
  exponential-factor Dini monotonicity and local semiconvexity theorems (plus `Set.Ioi` forms).

## References

* Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, Christopher Wang, *Extensions of true
  skewness for unimodal distributions*, arXiv:2209.11139 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### 1. Semicontinuous Dini Monotonicity and Antitonicity -/

/-- **Lower-semicontinuous right-Dini antitonicity**: if `f : ℝ → ℝ` is lower semicontinuous on
`Set.Icc a b` and satisfies `lowerRightDini f x ≤ 0` for every `x ∈ Set.Ico a b`, then `f` is
antitone on `Set.Icc a b`. -/
theorem antitoneOn_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ico a b, lowerRightDini f x ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact le_rfl
  by_contra! hfxy
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Icc_subset_Icc hx.1 hy.2
  let ε : ℝ := (f y - f x) / (2 * (y - x))
  have hε : 0 < ε := div_pos (sub_pos.mpr hfxy) (mul_pos zero_lt_two (sub_pos.mpr hxy'))
  have hε_mul : ε * (y - x) = (f y - f x) / 2 := by
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy'.ne'
    dsimp [ε]; field_simp [hne]
  let g : ℝ → ℝ := fun t ↦ f t + (-ε * t + ε * x)
  have hlin : Continuous (fun t : ℝ ↦ -ε * t + ε * x) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hg_lsc : LowerSemicontinuousOn g (Set.Icc x y) :=
    (hf.mono hsub).add hlin.continuousOn.lowerSemicontinuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := hg_lsc.exists_isMinOn (nonempty_Icc.mpr hxy'.le) isCompact_Icc
  have hgx_lt_gy : g x < g y := by dsimp [g]; linarith
  have ht₀_lt_y : t₀ < y := lt_of_le_of_ne ht₀.2 fun heq ↦
    not_lt_of_ge (heq ▸ hmin (left_mem_Icc.mpr hxy'.le)) hgx_lt_gy
  have ht₀_Ico : t₀ ∈ Set.Ico a b := ⟨hx.1.trans ht₀.1, ht₀_lt_y.trans_le hy.2⟩
  have h_nonneg : (0 : EReal) ≤ lowerRightDini g t₀ := by
    rw [lowerRightDini_def]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioc_mem_nhdsGT ht₀_lt_y] with t ht
    have hgt : g t₀ ≤ g t := hmin ⟨ht₀.1.trans ht.1.le, ht.2⟩
    exact EReal.coe_nonneg.mpr <| by
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr hgt) (sub_nonneg.mpr ht.1.le)
  have h_neg : lowerRightDini g t₀ < 0 := by
    rw [lowerRightDini_add_linear]
    calc
      lowerRightDini f t₀ + ((-ε : ℝ) : EReal)
        ≤ 0 + ((-ε : ℝ) : EReal) := add_le_add_left (hd t₀ ht₀_Ico) _
      _ = ((-ε : ℝ) : EReal) := zero_add _
      _ < 0 := EReal.coe_neg'.mpr (neg_lt_zero.mpr hε)
  exact not_lt_of_ge h_nonneg h_neg

/-- Endpoint inequality form of `antitoneOn_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos`. -/
theorem le_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : LowerSemicontinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ico a b, lowerRightDini f x ≤ 0) : f b ≤ f a :=
  antitoneOn_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos hf hd
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- **Lower-semicontinuous right-Dini antitonicity (`upperRightDini` form)**. -/
theorem antitoneOn_of_lowerSemicontinuousOn_of_upperRightDini_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ico a b, upperRightDini f x ≤ 0) : AntitoneOn f (Set.Icc a b) :=
  antitoneOn_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos hf fun x hx ↦
    (lowerRightDini_le_upperRightDini f x).trans (hd x hx)

/-- **Upper-semicontinuous right-Dini monotonicity**: if `f : ℝ → ℝ` is upper semicontinuous on
`Set.Icc a b` and satisfies `0 ≤ upperRightDini f x` on `Set.Ico a b`, then `f` is monotone on
`Set.Icc a b`. -/
theorem monotoneOn_of_upperSemicontinuousOn_of_upperRightDini_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ico a b, 0 ≤ upperRightDini f x) : MonotoneOn f (Set.Icc a b) := by
  have hanti : AntitoneOn (fun t ↦ -f t) (Set.Icc a b) := by
    refine antitoneOn_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos
      (lowerSemicontinuousOn_neg_iff.mpr hf) fun x hx ↦ ?_
    rw [lowerRightDini_neg, EReal.neg_le, neg_zero]
    exact hd x hx
  exact fun _ hx _ hy hxy ↦ neg_le_neg_iff.mp (hanti hx hy hxy)

/-- **Upper-semicontinuous right-Dini monotonicity (`lowerRightDini` form)**. -/
theorem monotoneOn_of_upperSemicontinuousOn_of_lowerRightDini_nonneg {f : ℝ → ℝ} {a b : ℝ}
    (hf : UpperSemicontinuousOn f (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ico a b, 0 ≤ lowerRightDini f x) : MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_upperSemicontinuousOn_of_upperRightDini_nonneg hf fun x hx ↦
    (hd x hx).trans (lowerRightDini_le_upperRightDini f x)

/-- **Open-interval semicontinuous Dini antitonicity**: if `f` is lower semicontinuous on
`Set.Icc a b`, satisfies `Filter.limsup (fun x ↦ (f x : EReal)) (𝓝[>] a) ≤ f a` at `a`, and
satisfies `lowerRightDini f x ≤ 0` on `Set.Ioo a b`, then `f` is antitone on `Set.Icc a b`. -/
theorem antitoneOn_of_lowerSemicontinuousOn_of_limsup_le_of_lowerRightDini_nonpos
    {f : ℝ → ℝ} {a b : ℝ} (hf : LowerSemicontinuousOn f (Set.Icc a b))
    (ha : Filter.limsup (fun x ↦ (f x : EReal)) (𝓝[>] a) ≤ (f a : EReal))
    (hd : ∀ x ∈ Set.Ioo a b, lowerRightDini f x ≤ 0) : AntitoneOn f (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | hxy'
  · exact le_rfl
  rcases hx.1.eq_or_lt with rfl | hax
  · have hfy_le : (f y : EReal) ≤ (f a : EReal) := by
      refine le_trans (Filter.le_limsup_of_frequently_le (Filter.Eventually.frequently ?_)
        (by isBoundedDefault)) ha
      filter_upwards [Ioo_mem_nhdsGT hxy'] with c hc
      exact EReal.coe_le_coe_iff.mpr <|
        le_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos hc.2.le
          (hf.mono (Icc_subset_Icc hc.1.le hy.2))
          fun t ht ↦ hd t ⟨hc.1.trans_le ht.1, ht.2.trans_le hy.2⟩
    exact EReal.coe_le_coe_iff.mp hfy_le
  · exact le_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos hxy'.le
      (hf.mono (Icc_subset_Icc hx.1 hy.2)) fun t ht ↦
        hd t ⟨hax.trans_le ht.1, ht.2.trans_le hy.2⟩

/-- Endpoint inequality on `Set.Ioo a b` under extended-real right upper semicontinuity at `a`. -/
theorem le_of_lowerSemicontinuousOn_of_limsup_le_of_lowerRightDini_nonpos {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : LowerSemicontinuousOn f (Set.Icc a b))
    (ha : Filter.limsup (fun x ↦ (f x : EReal)) (𝓝[>] a) ≤ (f a : EReal))
    (hd : ∀ x ∈ Set.Ioo a b, lowerRightDini f x ≤ 0) : f b ≤ f a :=
  antitoneOn_of_lowerSemicontinuousOn_of_limsup_le_of_lowerRightDini_nonpos hf ha hd
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

/-- Endpoint inequality on `Set.Ioo a b` under `UpperSemicontinuousWithinAt f (Set.Ioi a) a`. -/
theorem le_of_lowerSemicontinuousOn_of_upperSemicontinuousWithinAt_of_lowerRightDini_nonpos
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : LowerSemicontinuousOn f (Set.Icc a b))
    (ha : UpperSemicontinuousWithinAt f (Set.Ioi a) a)
    (hd : ∀ x ∈ Set.Ioo a b, lowerRightDini f x ≤ 0) : f b ≤ f a := by
  refine le_of_lowerSemicontinuousOn_of_limsup_le_of_lowerRightDini_nonpos hab hf ?_ hd
  by_contra! hlt
  set L : EReal := Filter.limsup (fun x ↦ (f x : EReal)) (𝓝[>] a)
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, f a < r ∧ (r : EReal) < L := by
    by_cases hbot : L = ⊥
    · rw [hbot] at hlt; exact (not_lt_bot hlt).elim
    · by_cases htop : L = ⊤
      · exact ⟨f a + 1, lt_add_one _, htop ▸ EReal.coe_lt_top _⟩
      · set s : ℝ := L.toReal
        have hL : L = (s : EReal) := (EReal.coe_toReal htop hbot).symm
        have hlt' : f a < s := by rwa [hL, EReal.coe_lt_coe_iff] at hlt
        refine ⟨(f a + s) / 2, by linarith, ?_⟩
        rw [hL, EReal.coe_lt_coe_iff]
        linarith
  have hle : L ≤ (r : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [ha r hr1] with x hx
    exact EReal.coe_le_coe_iff.mpr hx.le
  exact not_lt_of_ge hle hr2

/-- Endpoint inequality on `Set.Ioo a b` when `f` is right-continuous at `a` within `Set.Ici a`. -/
theorem le_of_lowerSemicontinuousOn_of_continuousWithinAt_of_lowerRightDini_nonpos
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : LowerSemicontinuousOn f (Set.Icc a b))
    (ha : ContinuousWithinAt f (Set.Ici a) a)
    (hd : ∀ x ∈ Set.Ioo a b, lowerRightDini f x ≤ 0) : f b ≤ f a :=
  le_of_lowerSemicontinuousOn_of_upperSemicontinuousWithinAt_of_lowerRightDini_nonpos hab hf
    (ha.mono Ioi_subset_Ici_self).upperSemicontinuousWithinAt hd

/-! ### 2. Muratori–Savaré Integral–Dini Lemma and Upper-Semicontinuous Equivalence -/

private lemma limsup_add_coe (u : ℝ → EReal) (l : Filter ℝ) (d : ℝ) :
    Filter.limsup (fun y ↦ u y + (d : EReal)) l = Filter.limsup u l + (d : EReal) :=
  ((EReal.addRightCoeOrderIso d).limsup_apply (u := u) (f := l)).symm

private lemma liminf_add_coe (u : ℝ → EReal) (l : Filter ℝ) (d : ℝ) :
    Filter.liminf (fun y ↦ u y + (d : EReal)) l = Filter.liminf u l + (d : EReal) :=
  ((EReal.addRightCoeOrderIso d).liminf_apply (u := u) (f := l)).symm

private lemma eq_add_coe_of_forall_pos_bounds {A B : EReal} {c : ℝ}
    (hupper : ∀ ε : ℝ, 0 < ε → A ≤ B + ((c + ε : ℝ) : EReal))
    (hlower : ∀ ε : ℝ, 0 < ε → B + ((c - ε : ℝ) : EReal) ≤ A) : A = B + (c : EReal) := by
  by_cases hbot : B = ⊥
  · have h1 := hupper 1 zero_lt_one; rw [hbot, EReal.bot_add] at h1 ⊢
    exact le_antisymm h1 bot_le
  · by_cases htop : B = ⊤
    · have h1 := hlower 1 zero_lt_one; rw [htop] at h1 ⊢
      simp only [EReal.top_add_coe] at h1 ⊢
      exact le_antisymm le_top h1
    · have hB : B = (B.toReal : EReal) := (EReal.coe_toReal htop hbot).symm
      have hA_bot : A ≠ ⊥ := fun hA ↦ by
        have h1 := hlower 1 zero_lt_one; rw [hB, hA, ← EReal.coe_add] at h1
        exact EReal.coe_ne_bot _ (le_antisymm h1 bot_le)
      have hA_top : A ≠ ⊤ := fun hA ↦ by
        have h1 := hupper 1 zero_lt_one; rw [hB, hA, ← EReal.coe_add] at h1
        exact EReal.coe_ne_top _ (le_antisymm le_top h1)
      have hA : A = (A.toReal : EReal) := (EReal.coe_toReal hA_top hA_bot).symm
      rw [hA, hB, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      · have h := hupper ε hε; rw [hA, hB, ← EReal.coe_add, EReal.coe_le_coe_iff] at h; linarith
      · have h := hlower ε hε; rw [hA, hB, ← EReal.coe_add, EReal.coe_le_coe_iff] at h; linarith

private lemma limsup_add_tendsto_coe {u : ℝ → EReal} {v : ℝ → ℝ} {l : Filter ℝ} {c : ℝ}
    (hv : Tendsto v l (𝓝 c)) :
    Filter.limsup (fun y ↦ u y + (v y : EReal)) l = Filter.limsup u l + (c : EReal) := by
  refine eq_add_coe_of_forall_pos_bounds (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · have hev : ∀ᶠ y in l, u y + (v y : EReal) ≤ u y + ((c + ε : ℝ) : EReal) := by
      filter_upwards [hv.eventually (ge_mem_nhds (by linarith : c < c + ε))] with y hy
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr hy) _
    simpa only [limsup_add_coe] using
      Filter.limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)
  · have hev : ∀ᶠ y in l, u y + ((c - ε : ℝ) : EReal) ≤ u y + (v y : EReal) := by
      filter_upwards [hv.eventually (le_mem_nhds (by linarith : c - ε < c))] with y hy
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr hy) _
    simpa only [limsup_add_coe] using
      Filter.limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)

private lemma liminf_add_tendsto_coe {u : ℝ → EReal} {v : ℝ → ℝ} {l : Filter ℝ} {c : ℝ}
    (hv : Tendsto v l (𝓝 c)) :
    Filter.liminf (fun y ↦ u y + (v y : EReal)) l = Filter.liminf u l + (c : EReal) := by
  refine eq_add_coe_of_forall_pos_bounds (fun ε hε ↦ ?_) (fun ε hε ↦ ?_)
  · have hev : ∀ᶠ y in l, u y + (v y : EReal) ≤ u y + ((c + ε : ℝ) : EReal) := by
      filter_upwards [hv.eventually (ge_mem_nhds (by linarith : c < c + ε))] with y hy
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr hy) _
    simpa only [liminf_add_coe] using
      Filter.liminf_le_liminf hev (by isBoundedDefault) (by isBoundedDefault)
  · have hev : ∀ᶠ y in l, u y + ((c - ε : ℝ) : EReal) ≤ u y + (v y : EReal) := by
      filter_upwards [hv.eventually (le_mem_nhds (by linarith : c - ε < c))] with y hy
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr hy) _
    simpa only [liminf_add_coe] using
      Filter.liminf_le_liminf hev (by isBoundedDefault) (by isBoundedDefault)

/-- Adding a function `g` with right derivative `g'` within `Set.Ioi t` shifts `lowerRightDini`
unconditionally by `(g' : EReal)`. -/
theorem lowerRightDini_add_of_hasDerivWithinAt_Ioi {f g : ℝ → ℝ} {t g' : ℝ}
    (hg : HasDerivWithinAt g g' (Set.Ioi t) t) :
    lowerRightDini (fun s ↦ f s + g s) t = lowerRightDini f t + (g' : EReal) := by
  have hgt : Tendsto (slope g t) (𝓝[>] t) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp hg
  have heq : (fun y ↦ ((slope (fun s ↦ f s + g s) t y : ℝ) : EReal)) =
      fun y ↦ ((slope f t y : ℝ) : EReal) + ((slope g t y : ℝ) : EReal) := by
    ext y; rw [← EReal.coe_add]; congr 1; simp only [slope_def_field]; ring
  rw [lowerRightDini_def, lowerRightDini_def, heq]
  exact liminf_add_tendsto_coe hgt

/-- Subtracting a function `g` with right derivative `g'` within `Set.Ioi t` shifts
`lowerRightDini` unconditionally by `-(g' : EReal)`. -/
theorem lowerRightDini_sub_of_hasDerivWithinAt_Ioi {f g : ℝ → ℝ} {t g' : ℝ}
    (hg : HasDerivWithinAt g g' (Set.Ioi t) t) :
    lowerRightDini (fun s ↦ f s - g s) t = lowerRightDini f t - (g' : EReal) := by
  simpa only [← sub_eq_add_neg, EReal.coe_neg] using
    lowerRightDini_add_of_hasDerivWithinAt_Ioi (f := f) (g := fun s ↦ -g s) hg.neg

private lemma sub_le_intervalIntegral_of_continuous {f φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : LowerSemicontinuousOn f (Set.Icc a b)) (hφ : Continuous φ)
    (hd : ∀ t ∈ Set.Ico a b, lowerRightDini f t ≤ (φ t : EReal)) :
    f b - f a ≤ ∫ t in a..b, φ t := by
  let G : ℝ → ℝ := fun t ↦ ∫ s in a..t, φ s
  have hG_deriv : ∀ t, HasDerivAt G (φ t) t := fun t ↦ (hφ.integral_hasStrictDerivAt a t).hasDerivAt
  have hG_cont : Continuous G := Differentiable.continuous fun t ↦ (hG_deriv t).differentiableAt
  let h : ℝ → ℝ := fun t ↦ f t + -G t
  have hnegG : Continuous (fun t ↦ -G t) := continuous_neg.comp hG_cont
  have hh_lsc : LowerSemicontinuousOn h (Set.Icc a b) :=
    hf.add hnegG.continuousOn.lowerSemicontinuousOn
  have hh_dini : ∀ t ∈ Set.Ico a b, lowerRightDini h t ≤ 0 := by
    intro t ht
    have hfun : h = fun s ↦ f s - G s := by ext s; simp [h, sub_eq_add_neg]
    rw [hfun, lowerRightDini_sub_of_hasDerivWithinAt_Ioi (hG_deriv t).hasDerivWithinAt]
    exact ((EReal.subRightCoeOrderIso (φ t)).monotone (hd t ht)).trans
      (by simp [EReal.subRightCoeOrderIso_apply])
  have hba : h b ≤ h a := le_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos hab hh_lsc hh_dini
  have hGa : G a = 0 := intervalIntegral.integral_same
  dsimp [h] at hba; linarith

private lemma upperSemicontinuous_subtype_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hg : UpperSemicontinuousOn g (Set.Icc a b)) :
    UpperSemicontinuous (fun x : Set.Icc a b ↦ g x.val) := by
  intro x y hxy
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (hg x.val x.property y hxy)
  exact Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun z hz ↦ hsub ⟨hz, z.property⟩⟩

private lemma sub_le_intervalIntegral_of_bddBelow_usc {f g : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hf : LowerSemicontinuousOn f (Set.Icc a b)) (hg : UpperSemicontinuousOn g (Set.Icc a b))
    (hm : ∀ t ∈ Set.Icc a b, m ≤ g t)
    (hd : ∀ t ∈ Set.Ico a b, lowerRightDini f t ≤ (g t : EReal)) :
    f b - f a ≤ ∫ t in a..b, g t := by
  let _ : Fact (a ≤ b) := ⟨hab⟩
  let gSub : Set.Icc a b → ℝ := fun x ↦ g x.val
  have husc : UpperSemicontinuous gSub := upperSemicontinuous_subtype_Icc hg
  have habove : BddAbove (Set.range gSub) := husc.bddAbove_range
  obtain ⟨M, hM⟩ := husc.bddAbove_range
  let C : ℝ := max |m| |M|
  have h_abs : ∀ x : Set.Icc a b, |gSub x| ≤ C := fun x ↦ abs_le.mpr
    ⟨(neg_le_neg (le_max_left |m| |M|)).trans ((neg_abs_le m).trans (hm x.val x.property)),
     (hM ⟨x, rfl⟩).trans ((le_abs_self M).trans (le_max_right |m| |M|))⟩
  let φ : ℕ → ℝ → ℝ := fun n t ↦ baireSupApprox gSub n (Set.projIcc a b hab t)
  have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦
    (continuous_baireSupApprox habove n).comp continuous_projIcc
  have hφ_ge : ∀ n, ∀ t ∈ Set.Icc a b, g t ≤ φ n t := fun n t ht ↦ by
    simpa only [φ, gSub, Set.projIcc_of_mem hab ht] using le_baireSupApprox habove n ⟨t, ht⟩
  have h_step : ∀ n, f b - f a ≤ ∫ t in a..b, φ n t := fun n ↦
    sub_le_intervalIntegral_of_continuous hab hf (hφ_cont n) fun t ht ↦
      (hd t ht).trans (EReal.coe_le_coe_iff.mpr (hφ_ge n t (Ico_subset_Icc_self ht)))
  have htend : Tendsto (fun n ↦ ∫ t in a..b, φ n t) atTop (𝓝 (∫ t in a..b, g t)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun n ↦ (hφ_cont n).measurable.aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun n ↦ ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t _ ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_baireSupApprox_le h_abs n (Set.projIcc a b hab t)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      have ht' : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
      simpa only [φ, gSub, Set.projIcc_of_mem hab ht'] using husc.tendsto_baireSupApprox ⟨t, ht'⟩
  exact ge_of_tendsto' htend h_step

/-- **Muratori–Savaré Integral–Dini Lemma (Lemma A.1)**: if `a ≤ b`, `f` is lower semicontinuous
on `Set.Icc a b`, `g` is upper semicontinuous on `Set.Icc a b` and Lebesgue integrable on `a..b`,
and `lowerRightDini f t ≤ g t` for every `t ∈ Set.Ico a b`, then
`f b - f a ≤ ∫ t in a..b, g t`. -/
theorem sub_le_intervalIntegral_of_lowerRightDini_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : LowerSemicontinuousOn f (Set.Icc a b)) (hg : UpperSemicontinuousOn g (Set.Icc a b))
    (hint : IntervalIntegrable g MeasureTheory.volume a b)
    (hd : ∀ t ∈ Set.Ico a b, lowerRightDini f t ≤ (g t : EReal)) :
    f b - f a ≤ ∫ t in a..b, g t := by
  obtain ⟨B₀, hB₀⟩ := hg.bddAbove_of_isCompact isCompact_Icc
  let B : ℝ := max B₀ 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hg_le_B : ∀ t ∈ Set.Icc a b, g t ≤ B := fun t ht ↦
    (hB₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  let gM : ℕ → ℝ → ℝ := fun M t ↦ max (g t) (-(M : ℝ))
  have h_step : ∀ M : ℕ, f b - f a ≤ ∫ t in a..b, gM M t := fun M ↦
    sub_le_intervalIntegral_of_bddBelow_usc hab hf (hg.sup upperSemicontinuousOn_const)
      (fun _ _ ↦ le_max_right _ _) fun t ht ↦
        (hd t ht).trans (EReal.coe_le_coe_iff.mpr (le_max_left _ _))
  have hint_Ioc : IntegrableOn g (Set.Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint
  have hdom_int : IntegrableOn (fun t ↦ |g t| + B) (Set.Ioc a b) volume :=
    hint_Ioc.norm.add (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have htend : Tendsto (fun M ↦ ∫ t in a..b, gM M t) atTop (𝓝 (∫ t in a..b, g t)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t ↦ |g t| + B)
      (fun M ↦ hint_Ioc.aestronglyMeasurable.sup aestronglyMeasurable_const)
      hdom_int (fun M ↦ ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      have ht' : t ∈ Set.Icc a b := Ioc_subset_Icc_self ht
      have h1 : gM M t ≤ B := max_le (hg_le_B t ht') (by linarith [Nat.cast_nonneg (α := ℝ) M])
      have h2 : g t ≤ gM M t := le_max_left _ _
      rw [Real.norm_eq_abs]
      rcases le_or_gt 0 (gM M t) with hpos | hneg
      · rw [abs_of_nonneg hpos]; linarith [abs_nonneg (g t)]
      · rw [abs_of_neg hneg, abs_of_neg (h2.trans_lt hneg)]; linarith
    · refine ae_of_all _ fun t ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (-g t)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM ↦ ?_
      have hMN : (N : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM
      exact max_eq_left (by linarith)
  exact ge_of_tendsto' htend h_step

/-- `upperRightDini` specialization of `sub_le_intervalIntegral_of_lowerRightDini_le`. -/
theorem sub_le_intervalIntegral_of_upperRightDini_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : LowerSemicontinuousOn f (Set.Icc a b)) (hg : UpperSemicontinuousOn g (Set.Icc a b))
    (hint : IntervalIntegrable g MeasureTheory.volume a b)
    (hd : ∀ t ∈ Set.Ico a b, upperRightDini f t ≤ (g t : EReal)) :
    f b - f a ≤ ∫ t in a..b, g t :=
  sub_le_intervalIntegral_of_lowerRightDini_le hab hf hg hint fun t ht ↦
    (lowerRightDini_le_upperRightDini f t).trans (hd t ht)

/-- **Converse of the Integral–Dini Lemma**: if `g` is upper semicontinuous on `Set.Icc a b` and
Lebesgue integrable on `a..b`, and `f t - f s ≤ ∫ r in s..t, g r` holds on every subinterval
`a ≤ s ≤ t ≤ b`, then `upperRightDini f t ≤ g t` for every `t ∈ Set.Ico a b`. -/
theorem upperRightDini_le_of_sub_le_intervalIntegral {f g : ℝ → ℝ} {a b : ℝ}
    (hg : UpperSemicontinuousOn g (Set.Icc a b))
    (hint : IntervalIntegrable g MeasureTheory.volume a b)
    (hsub : ∀ s t, a ≤ s → s ≤ t → t ≤ b → f t - f s ≤ ∫ r in s..t, g r) :
    ∀ t ∈ Set.Ico a b, upperRightDini f t ≤ (g t : EReal) := by
  intro t ⟨hat, htb⟩
  have hab : a ≤ b := hat.trans htb.le
  have hbound : ∀ M : ℝ, g t < M → upperRightDini f t ≤ (M : EReal) := by
    intro M hM
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hg t ⟨hat, htb.le⟩ M hM)
    let y₁ : ℝ := min b (t + δ / 2)
    have hty₁ : t < y₁ := lt_min htb (by linarith)
    rw [upperRightDini_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT hty₁] with y hy
    have hyb : y ≤ b := hy.2.le.trans (min_le_left _ _)
    have hint_ty : IntervalIntegrable g volume t y :=
      hint.mono_set (by rw [uIcc_of_le hy.1.le, uIcc_of_le hab]; exact Icc_subset_Icc hat hyb)
    have hint_le : ∫ r in t..y, g r ≤ ∫ _ in t..y, M := by
      refine intervalIntegral.integral_mono_on hy.1.le hint_ty intervalIntegrable_const
        fun r hr ↦ ?_
      have hr_Icc : r ∈ Set.Icc a b := ⟨hat.trans hr.1, hr.2.trans hyb⟩
      have hr_ball : r ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
        have : y < t + δ / 2 := hy.2.trans_le (min_le_right _ _)
        linarith [hr.2]
      exact (hδ ⟨hr_ball, hr_Icc⟩).le
    have hdiff : f y - f t ≤ (y - t) * M := by
      simpa [intervalIntegral.integral_const] using (hsub t y hat hy.1.le hyb).trans hint_le
    exact EReal.coe_le_coe_iff.mpr <| by
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hy.1)]; linarith
  by_contra! hlt
  set D : EReal := upperRightDini f t
  by_cases hbot : D = ⊥
  · rw [hbot] at hlt; exact not_lt_bot hlt
  · by_cases htop : D = ⊤
    · have h := hbound (g t + 1) (lt_add_one _)
      rw [htop] at h
      exact not_lt_of_ge h (EReal.coe_lt_top _)
    · set r : ℝ := D.toReal
      have hD : D = (r : EReal) := (EReal.coe_toReal htop hbot).symm
      have hlt' : g t < r := by rwa [hD, EReal.coe_lt_coe_iff] at hlt
      have h := hbound ((g t + r) / 2) (by linarith)
      rw [hD, EReal.coe_le_coe_iff] at h; linarith

/-- **Muratori–Savaré Integral–Dini Equivalence (`upperRightDini`)**. -/
theorem sub_le_intervalIntegral_iff_upperRightDini_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Set.Icc a b)) (hg : UpperSemicontinuousOn g (Set.Icc a b))
    (hint : IntervalIntegrable g MeasureTheory.volume a b) :
    (∀ s t, a ≤ s → s ≤ t → t ≤ b → f t - f s ≤ ∫ r in s..t, g r) ↔
      ∀ t ∈ Set.Ico a b, upperRightDini f t ≤ (g t : EReal) := by
  refine ⟨upperRightDini_le_of_sub_le_intervalIntegral hg hint, fun hd s t has hst htb ↦ ?_⟩
  have hab : a ≤ b := has.trans (hst.trans htb)
  have hsub : Set.Icc s t ⊆ Set.Icc a b := Icc_subset_Icc has htb
  exact sub_le_intervalIntegral_of_upperRightDini_le hst (hf.mono hsub) (hg.mono hsub)
    (hint.mono_set (by rwa [uIcc_of_le hst, uIcc_of_le hab]))
    fun r hr ↦ hd r ⟨has.trans hr.1, hr.2.trans_le htb⟩

/-- **Muratori–Savaré Integral–Dini Equivalence (`lowerRightDini`)**. -/
theorem sub_le_intervalIntegral_iff_lowerRightDini_le {f g : ℝ → ℝ} {a b : ℝ}
    (hf : LowerSemicontinuousOn f (Set.Icc a b)) (hg : UpperSemicontinuousOn g (Set.Icc a b))
    (hint : IntervalIntegrable g MeasureTheory.volume a b) :
    (∀ s t, a ≤ s → s ≤ t → t ≤ b → f t - f s ≤ ∫ r in s..t, g r) ↔
      ∀ t ∈ Set.Ico a b, lowerRightDini f t ≤ (g t : EReal) := by
  rw [sub_le_intervalIntegral_iff_upperRightDini_le hf hg hint]
  refine ⟨fun h t ht ↦ (lowerRightDini_le_upperRightDini f t).trans (h t ht), fun hd t ht ↦ ?_⟩
  exact upperRightDini_le_of_sub_le_intervalIntegral hg hint
    (fun s r has hsr hrb ↦ by
      have hab : a ≤ b := has.trans (hsr.trans hrb)
      have hsub : Set.Icc s r ⊆ Set.Icc a b := Icc_subset_Icc has hrb
      exact sub_le_intervalIntegral_of_lowerRightDini_le hsr (hf.mono hsub) (hg.mono hsub)
        (hint.mono_set (by rwa [uIcc_of_le hsr, uIcc_of_le hab]))
        fun u hu ↦ hd u ⟨has.trans hu.1, hu.2.trans_le hrb⟩) t ht

/-! ### 3. Bruckner–Ostrow Convexity Criterion and Differentiability of Convex Functions -/

private lemma exists_interior_peak_of_slope_lt {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ContinuousOn f I) {x y z : ℝ} (hx : x ∈ I) (hz : z ∈ I) (hxy : x < y) (hyz : y < z)
    (hsl : (f z - f y) / (z - y) < (f y - f x) / (y - x)) :
    ∃ x' z' m : ℝ, x' < y ∧ y < z' ∧ Set.Icc x' z' ⊆ interior I ∧
      ContinuousOn (fun t ↦ f t + (-m * t + m * y)) (Set.Icc x' z') ∧
      f x' + (-m * x' + m * y) < f y + (-m * y + m * y) ∧
      f z' + (-m * z' + m * y) < f y + (-m * y + m * y) := by
  have hxzI : Set.Icc x z ⊆ I := hI.ordConnected.out hx hz
  have hIoo_int : Set.Ioo x z ⊆ interior I :=
    interior_maximal (Ioo_subset_Icc_self.trans hxzI) isOpen_Ioo
  let m : ℝ := ((f y - f x) / (y - x) + (f z - f y) / (z - y)) / 2
  have hm1 : (f z - f y) / (z - y) < m := by dsimp [m]; linarith
  have hm2 : m < (f y - f x) / (y - x) := by dsimp [m]; linarith
  have ht_left : Tendsto (fun t ↦ (f y - f t) / (y - t)) (𝓝[Set.Ioo x y] x)
      (𝓝 ((f y - f x) / (y - x))) := by
    have hfx : Tendsto f (𝓝[Set.Ioo x y] x) (𝓝 (f x)) :=
      (hf x hx).mono ((Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hyz.le)).trans hxzI)
    have hsub : Tendsto (fun t ↦ y - t) (𝓝[Set.Ioo x y] x) (𝓝 (y - x)) :=
      (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_const_nhds.sub hfx).div hsub (sub_ne_zero.mpr hxy.ne')
  have ht_right : Tendsto (fun t ↦ (f t - f y) / (t - y)) (𝓝[Set.Ioo y z] z)
      (𝓝 ((f z - f y) / (z - y))) := by
    have hfz : Tendsto f (𝓝[Set.Ioo y z] z) (𝓝 (f z)) :=
      (hf z hz).mono ((Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hxy.le)).trans hxzI)
    have hsub : Tendsto (fun t ↦ t - y) (𝓝[Set.Ioo y z] z) (𝓝 (z - y)) :=
      (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (hfz.sub tendsto_const_nhds).div hsub (sub_ne_zero.mpr hyz.ne')
  have _ : (𝓝[Set.Ioo x y] x).NeBot := left_nhdsWithin_Ioo_neBot hxy
  have _ : (𝓝[Set.Ioo y z] z).NeBot := right_nhdsWithin_Ioo_neBot hyz
  obtain ⟨x', hx'mem, hx'lt⟩ :=
    ((ht_left.eventually (lt_mem_nhds hm2)).and self_mem_nhdsWithin).exists
  obtain ⟨z', hz'mem, hz'lt⟩ :=
    ((ht_right.eventually (gt_mem_nhds hm1)).and self_mem_nhdsWithin).exists
  have hsub_int : Set.Icc x' z' ⊆ interior I :=
    fun t ht ↦ hIoo_int ⟨hx'lt.1.trans_le ht.1, ht.2.trans_lt hz'lt.2⟩
  have hlin : Continuous (fun t : ℝ ↦ -m * t + m * y) :=
    (continuous_const.mul continuous_id).add continuous_const
  have hmul_l : m * (y - x') < f y - f x' := (lt_div_iff₀ (sub_pos.mpr hx'lt.2)).mp hx'mem
  have hmul_r : f z' - f y < m * (z' - y) := (div_lt_iff₀ (sub_pos.mpr hz'lt.1)).mp hz'mem
  exact ⟨x', z', m, hx'lt.2, hz'lt.1, hsub_int,
    (hf.mono (hsub_int.trans interior_subset)).add hlin.continuousOn, by linarith, by linarith⟩

/-- **Bruckner–Ostrow Convexity Criterion (`upperRightDini`, 1962)**: if `f : ℝ → ℝ` is continuous
on a convex set `I` and `upperRightDini f` is monotone on `interior I`, then `f` is convex on
`I`. -/
theorem convexOn_of_monotoneOn_upperRightDini {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ContinuousOn f I) (hmono : MonotoneOn (upperRightDini f) (interior I)) :
    ConvexOn ℝ I f := by
  refine convexOn_of_slope_mono_adjacent hI fun {x y z} hx hz hxy hyz ↦ ?_
  by_contra! hsl
  obtain ⟨x', z', m, hx'y, hyz', hsub_int, hg_cont, hgx', hgz'⟩ :=
    exists_interior_peak_of_slope_lt hI hf hx hz hxy hyz hsl
  let g : ℝ → ℝ := fun t ↦ f t + (-m * t + m * y)
  have hg_mono : MonotoneOn (upperRightDini g) (Set.Icc x' z') := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
    rw [upperRightDini_add_linear, upperRightDini_add_linear]
    exact add_le_add_left (hmono (hsub_int ht₁) (hsub_int ht₂) ht₁₂) _
  have hex_neg : ∃ t₂ ∈ Set.Ico y z', upperRightDini g t₂ < 0 := by
    by_contra! hnonneg
    exact not_lt_of_ge (monotoneOn_of_upperSemicontinuousOn_of_upperRightDini_nonneg
      (hg_cont.mono (Icc_subset_Icc_left hx'y.le)).upperSemicontinuousOn hnonneg
      (left_mem_Icc.mpr hyz'.le) (right_mem_Icc.mpr hyz'.le) hyz'.le) hgz'
  obtain ⟨t₂, ht₂, ht₂_neg⟩ := hex_neg
  have hle_left : g y ≤ g x' :=
    antitoneOn_of_lowerSemicontinuousOn_of_upperRightDini_nonpos
      (hg_cont.mono (Icc_subset_Icc_right hyz'.le)).lowerSemicontinuousOn
      (fun t₁ ht₁ ↦ (hg_mono ⟨ht₁.1, ht₁.2.le.trans hyz'.le⟩ ⟨hx'y.le.trans ht₂.1, ht₂.2.le⟩
        (ht₁.2.le.trans ht₂.1)).trans ht₂_neg.le)
      (left_mem_Icc.mpr hx'y.le) (right_mem_Icc.mpr hx'y.le) hx'y.le
  exact not_lt_of_ge hle_left hgx'

/-- **Bruckner–Ostrow Convexity Criterion (`lowerRightDini`)**: if `f : ℝ → ℝ` is continuous on a
convex set `I` and `lowerRightDini f` is monotone on `interior I`, then `f` is convex on `I`. -/
theorem convexOn_of_monotoneOn_lowerRightDini {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ContinuousOn f I) (hmono : MonotoneOn (lowerRightDini f) (interior I)) :
    ConvexOn ℝ I f := by
  refine convexOn_of_slope_mono_adjacent hI fun {x y z} hx hz hxy hyz ↦ ?_
  by_contra! hsl
  obtain ⟨x', z', m, hx'y, hyz', hsub_int, hg_cont, hgx', hgz'⟩ :=
    exists_interior_peak_of_slope_lt hI hf hx hz hxy hyz hsl
  let g : ℝ → ℝ := fun t ↦ f t + (-m * t + m * y)
  have hg_mono : MonotoneOn (lowerRightDini g) (Set.Icc x' z') := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
    rw [lowerRightDini_add_linear, lowerRightDini_add_linear]
    exact add_le_add_left (hmono (hsub_int ht₁) (hsub_int ht₂) ht₁₂) _
  have hex_neg : ∃ t₂ ∈ Set.Ico y z', lowerRightDini g t₂ < 0 := by
    by_contra! hnonneg
    exact not_lt_of_ge (monotoneOn_of_upperSemicontinuousOn_of_lowerRightDini_nonneg
      (hg_cont.mono (Icc_subset_Icc_left hx'y.le)).upperSemicontinuousOn hnonneg
      (left_mem_Icc.mpr hyz'.le) (right_mem_Icc.mpr hyz'.le) hyz'.le) hgz'
  obtain ⟨t₂, ht₂, ht₂_neg⟩ := hex_neg
  have hle_left : g y ≤ g x' :=
    le_of_lowerSemicontinuousOn_of_lowerRightDini_nonpos hx'y.le
      (hg_cont.mono (Icc_subset_Icc_right hyz'.le)).lowerSemicontinuousOn fun t₁ ht₁ ↦
        (hg_mono ⟨ht₁.1, ht₁.2.le.trans hyz'.le⟩ ⟨hx'y.le.trans ht₂.1, ht₂.2.le⟩
          (ht₁.2.le.trans ht₂.1)).trans ht₂_neg.le
  exact not_lt_of_ge hle_left hgx'

/-- **Bruckner–Ostrow Convexity Criterion (`lowerLeftDini`)**: if `f : ℝ → ℝ` is continuous on a
convex set `I` and `lowerLeftDini f` is monotone on `interior I`, then `f` is convex on `I`. -/
theorem convexOn_of_monotoneOn_lowerLeftDini {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ContinuousOn f I) (hmono : MonotoneOn (lowerLeftDini f) (interior I)) :
    ConvexOn ℝ I f := by
  let I' : Set ℝ := Neg.neg ⁻¹' I
  have hI' : Convex ℝ I' := hI.is_linear_preimage IsLinearMap.isLinearMap_neg
  have hf' : ContinuousOn (fun t ↦ f (-t)) I' := hf.comp continuous_neg.continuousOn fun _ hx ↦ hx
  have hint_eq : interior I' = Neg.neg ⁻¹' interior I :=
    ((Homeomorph.neg ℝ).preimage_interior I).symm
  have hconv' : ConvexOn ℝ I' (fun t ↦ f (-t)) := by
    refine convexOn_of_monotoneOn_upperRightDini hI' hf' ?_
    rw [hint_eq]
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    rw [upperRightDini_comp_neg, upperRightDini_comp_neg, EReal.neg_le_neg_iff]
    exact hmono hx₂ hx₁ (neg_le_neg hx₁₂)
  simpa [Function.comp_def] using
    (hconv'.comp_affineMap (-AffineMap.id ℝ ℝ)).subset (fun x hx ↦ by simpa [I'] using hx) hI

/-- **Bruckner–Ostrow Convexity Criterion (`upperLeftDini`)**: if `f : ℝ → ℝ` is continuous on a
convex set `I` and `upperLeftDini f` is monotone on `interior I`, then `f` is convex on `I`. -/
theorem convexOn_of_monotoneOn_upperLeftDini {f : ℝ → ℝ} {I : Set ℝ} (hI : Convex ℝ I)
    (hf : ContinuousOn f I) (hmono : MonotoneOn (upperLeftDini f) (interior I)) :
    ConvexOn ℝ I f := by
  let I' : Set ℝ := Neg.neg ⁻¹' I
  have hI' : Convex ℝ I' := hI.is_linear_preimage IsLinearMap.isLinearMap_neg
  have hf' : ContinuousOn (fun t ↦ f (-t)) I' := hf.comp continuous_neg.continuousOn fun _ hx ↦ hx
  have hint_eq : interior I' = Neg.neg ⁻¹' interior I :=
    ((Homeomorph.neg ℝ).preimage_interior I).symm
  have hconv' : ConvexOn ℝ I' (fun t ↦ f (-t)) := by
    refine convexOn_of_monotoneOn_lowerRightDini hI' hf' ?_
    rw [hint_eq]
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    rw [lowerRightDini_comp_neg, lowerRightDini_comp_neg, EReal.neg_le_neg_iff]
    exact hmono hx₂ hx₁ (neg_le_neg hx₁₂)
  simpa [Function.comp_def] using
    (hconv'.comp_affineMap (-AffineMap.id ℝ ℝ)).subset (fun x hx ↦ by simpa [I'] using hx) hI

/-- Every convex function `f` on `I` admits a finite right derivative at every `x ∈ interior I`. -/
theorem exists_hasDerivWithinAt_Ioi_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    {x : ℝ} (hx : x ∈ interior I) : ∃ f' : ℝ, HasDerivWithinAt f f' (Set.Ioi x) x :=
  ⟨derivWithin f (Set.Ioi x) x, hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx⟩

/-- Every convex function `f` on `I` admits a finite left derivative at every `x ∈ interior I`. -/
theorem exists_hasDerivWithinAt_Iio_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    {x : ℝ} (hx : x ∈ interior I) : ∃ f' : ℝ, HasDerivWithinAt f f' (Set.Iio x) x :=
  ⟨derivWithin f (Set.Iio x) x, hf.hasDerivWithinAt_leftDeriv_of_mem_interior hx⟩

/-- Every convex function `f` on `I` admits finite left and right derivatives `fL ≤ fR` at every
`x ∈ interior I`. -/
theorem exists_oneSidedDeriv_le_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    {x : ℝ} (hx : x ∈ interior I) :
    ∃ fL fR : ℝ, HasDerivWithinAt f fL (Set.Iio x) x ∧
      HasDerivWithinAt f fR (Set.Ioi x) x ∧ fL ≤ fR :=
  ⟨derivWithin f (Set.Iio x) x, derivWithin f (Set.Ioi x) x,
    hf.hasDerivWithinAt_leftDeriv_of_mem_interior hx,
    hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx,
    hf.leftDeriv_le_rightDeriv_of_mem_interior hx⟩

/-- For any convex function `f` on `I`, `upperRightDini f` is monotone on `interior I`. -/
theorem monotoneOn_upperRightDini_interior_of_convexOn {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ConvexOn ℝ I f) : MonotoneOn (upperRightDini f) (interior I) := by
  intro x hx y hy hxy
  have hd_x := hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have hd_y := hf.hasDerivWithinAt_rightDeriv_of_mem_interior hy
  rw [(hasDerivWithinAt_Ioi_iff_dini.mp hd_x).1, (hasDerivWithinAt_Ioi_iff_dini.mp hd_y).1,
    EReal.coe_le_coe_iff]
  exact hf.monotoneOn_rightDeriv hx hy hxy

/-- **Open-Interval Bruckner–Ostrow Equivalence (`upperRightDini`)**: on an open convex set
`I : Set ℝ`, a continuous function `f : ℝ → ℝ` is convex on `I` if and only if `upperRightDini f`
is monotone on `I`. -/
theorem convexOn_iff_monotoneOn_upperRightDini {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf : ContinuousOn f I) :
    ConvexOn ℝ I f ↔ MonotoneOn (upperRightDini f) I := by
  refine ⟨fun hconv ↦ ?_, fun hmono ↦ convexOn_of_monotoneOn_upperRightDini hI hf ?_⟩
  · simpa only [hI_open.interior_eq] using monotoneOn_upperRightDini_interior_of_convexOn hconv
  · simpa only [hI_open.interior_eq] using hmono

/-- **Open-Interval Bruckner–Ostrow Equivalence (`lowerRightDini`)**. -/
theorem convexOn_iff_monotoneOn_lowerRightDini {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf : ContinuousOn f I) :
    ConvexOn ℝ I f ↔ MonotoneOn (lowerRightDini f) I := by
  refine ⟨fun hconv x hx y hy hxy ↦ ?_, fun hmono ↦ convexOn_of_monotoneOn_lowerRightDini hI hf ?_⟩
  · have hx' : x ∈ interior I := by rwa [hI_open.interior_eq]
    have hy' : y ∈ interior I := by rwa [hI_open.interior_eq]
    have hd_x := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hx'
    have hd_y := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hy'
    rw [(hasDerivWithinAt_Ioi_iff_dini.mp hd_x).2, (hasDerivWithinAt_Ioi_iff_dini.mp hd_y).2,
      EReal.coe_le_coe_iff]
    exact hconv.monotoneOn_rightDeriv hx' hy' hxy
  · simpa only [hI_open.interior_eq] using hmono

/-- **Open-Interval Bruckner–Ostrow Equivalence (`upperLeftDini`)**. -/
theorem convexOn_iff_monotoneOn_upperLeftDini {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf : ContinuousOn f I) :
    ConvexOn ℝ I f ↔ MonotoneOn (upperLeftDini f) I := by
  refine ⟨fun hconv x hx y hy hxy ↦ ?_, fun hmono ↦ convexOn_of_monotoneOn_upperLeftDini hI hf ?_⟩
  · have hx' : x ∈ interior I := by rwa [hI_open.interior_eq]
    have hy' : y ∈ interior I := by rwa [hI_open.interior_eq]
    have hd_x := hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hx'
    have hd_y := hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hy'
    rw [(hasDerivWithinAt_Iio_iff_dini.mp hd_x).1, (hasDerivWithinAt_Iio_iff_dini.mp hd_y).1,
      EReal.coe_le_coe_iff]
    exact hconv.monotoneOn_leftDeriv hx' hy' hxy
  · simpa only [hI_open.interior_eq] using hmono

/-- **Open-Interval Bruckner–Ostrow Equivalence (`lowerLeftDini`)**. -/
theorem convexOn_iff_monotoneOn_lowerLeftDini {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf : ContinuousOn f I) :
    ConvexOn ℝ I f ↔ MonotoneOn (lowerLeftDini f) I := by
  refine ⟨fun hconv x hx y hy hxy ↦ ?_, fun hmono ↦ convexOn_of_monotoneOn_lowerLeftDini hI hf ?_⟩
  · have hx' : x ∈ interior I := by rwa [hI_open.interior_eq]
    have hy' : y ∈ interior I := by rwa [hI_open.interior_eq]
    have hd_x := hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hx'
    have hd_y := hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hy'
    rw [(hasDerivWithinAt_Iio_iff_dini.mp hd_x).2, (hasDerivWithinAt_Iio_iff_dini.mp hd_y).2,
      EReal.coe_le_coe_iff]
    exact hconv.monotoneOn_leftDeriv hx' hy' hxy
  · simpa only [hI_open.interior_eq] using hmono

/-- **Countable non-differentiability locus on `interior I`**: for any convex function `f` on `I`,
the set `{x ∈ interior I | ¬ DifferentiableAt ℝ f x}` is countable. -/
theorem countable_not_differentiableAt_interior_of_convexOn {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ConvexOn ℝ I f) : {x ∈ interior I | ¬ DifferentiableAt ℝ f x}.Countable := by
  let fR : ℝ → ℝ := fun x ↦ derivWithin f (Set.Ioi x) x
  refine hf.monotoneOn_rightDeriv.countable_not_continuousWithinAt.mono ?_
  rintro x ⟨hx, hndiff⟩
  refine ⟨hx, fun hcont ↦ hndiff ?_⟩
  have hcontAt : ContinuousAt fR x := hcont.continuousAt (isOpen_interior.mem_nhds hx)
  have hL_le_R : derivWithin f (Set.Iio x) x ≤ fR x := hf.leftDeriv_le_rightDeriv_of_mem_interior hx
  have hR_le_L : fR x ≤ derivWithin f (Set.Iio x) x := by
    have htend : Tendsto fR (𝓝[<] x) (𝓝 (fR x)) := hcontAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx),
      self_mem_nhdsWithin] with z hz (hzx : z < x)
    exact (hf.rightDeriv_le_slope_of_mem_interior hz (interior_subset hx) hzx).trans
      (hf.slope_le_leftDeriv_of_mem_interior (interior_subset hz) hx hzx)
  have heq : derivWithin f (Set.Iio x) x = derivWithin f (Set.Ioi x) x :=
    le_antisymm hL_le_R hR_le_L
  have hdR := hasDerivWithinAt_Ioi_iff_dini.mp (hf.hasDerivWithinAt_rightDeriv_of_mem_interior hx)
  have hdL := hasDerivWithinAt_Iio_iff_dini.mp
    ((hf.hasDerivWithinAt_leftDeriv_of_mem_interior hx).congr_deriv heq)
  exact (hasDerivAt_iff_dini.mpr ⟨hdR.1, hdR.2, hdL.1, hdL.2⟩).differentiableAt

/-- **Countable non-differentiability locus on open convex sets**: if `f : ℝ → ℝ` is convex on an
open set `I`, then `{x ∈ I | ¬ DifferentiableAt ℝ f x}` is countable. -/
theorem countable_not_differentiableAt_of_convexOn {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f)
    (hI : IsOpen I) : {x ∈ I | ¬ DifferentiableAt ℝ f x}.Countable := by
  simpa only [hI.interior_eq] using countable_not_differentiableAt_interior_of_convexOn hf

/-! ### 4. Local Semiconvexity on Subsets of `ℝ` -/

/-- A function `f : ℝ → ℝ` is *locally semiconvex* on `I : Set ℝ` if on every non-degenerate closed
subinterval `Set.Icc a b ⊆ I` (`a < b`), adding `C * t ^ 2` for a suitable `C : ℝ` renders `f`
convex on `Set.Icc a b`. -/
def LocallySemiconvexOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ a b, a < b → Set.Icc a b ⊆ I → ∃ C : ℝ, ConvexOn ℝ (Set.Icc a b) (fun t ↦ f t + C * t ^ 2)

/-- Definitional expansion of `Real.LocallySemiconvexOn`. -/
theorem locallySemiconvexOn_def (f : ℝ → ℝ) (I : Set ℝ) :
    LocallySemiconvexOn f I =
      (∀ a b, a < b → Set.Icc a b ⊆ I →
        ∃ C : ℝ, ConvexOn ℝ (Set.Icc a b) (fun t ↦ f t + C * t ^ 2)) := rfl

@[simp, grind =]
theorem locallySemiconvexOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    LocallySemiconvexOn f I ↔
      ∀ a b, a < b → Set.Icc a b ⊆ I →
        ∃ C : ℝ, ConvexOn ℝ (Set.Icc a b) (fun t ↦ f t + C * t ^ 2) := Iff.rfl

private lemma convexOn_sq (s : Set ℝ) (hs : Convex ℝ s) : ConvexOn ℝ s (fun t : ℝ ↦ t ^ 2) :=
  (Even.convexOn_pow (n := 2) (by decide)).subset (subset_univ s) hs

/-- Normalization of `LocallySemiconvexOn` to nonnegative semiconvexity moduli `0 ≤ C`. -/
theorem locallySemiconvexOn_iff_exists_nonneg {f : ℝ → ℝ} {I : Set ℝ} :
    LocallySemiconvexOn f I ↔
      ∀ a b, a < b → Set.Icc a b ⊆ I →
        ∃ C : ℝ, 0 ≤ C ∧ ConvexOn ℝ (Set.Icc a b) (fun t ↦ f t + C * t ^ 2) := by
  refine ⟨fun hf a b hab hsub ↦ ?_, fun h a b hab hsub ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hf a b hab hsub
    refine ⟨max C 0, le_max_right C 0, ?_⟩
    have hdiff : 0 ≤ max C 0 - C := sub_nonneg.mpr (le_max_left C 0)
    convert hC.add ((convexOn_sq (Set.Icc a b) (convex_Icc a b)).smul hdiff) using 1
    ext t; simp only [Pi.add_apply, smul_eq_mul]; ring
  · obtain ⟨C, -, hC⟩ := h a b hab hsub; exact ⟨C, hC⟩

/-- Every function convex on `I` is locally semiconvex on `I` (with `C = 0`). -/
theorem _root_.ConvexOn.locallySemiconvexOn {f : ℝ → ℝ} {I : Set ℝ} (hf : ConvexOn ℝ I f) :
    LocallySemiconvexOn f I := fun a b _ hsub ↦
  ⟨0, by simpa using hf.subset hsub (convex_Icc a b)⟩

/-- `LocallySemiconvexOn` is antitone with respect to domain inclusion. -/
theorem LocallySemiconvexOn.mono {f : ℝ → ℝ} {I J : Set ℝ} (hf : LocallySemiconvexOn f J)
    (hIJ : I ⊆ J) : LocallySemiconvexOn f I :=
  fun a b hab hsub ↦ hf a b hab (hsub.trans hIJ)

/-- Pointwise addition preserves `LocallySemiconvexOn`. -/
theorem LocallySemiconvexOn.add {f g : ℝ → ℝ} {I : Set ℝ} (hf : LocallySemiconvexOn f I)
    (hg : LocallySemiconvexOn g I) : LocallySemiconvexOn (fun t ↦ f t + g t) I := by
  intro a b hab hsub
  obtain ⟨C₁, hC₁⟩ := hf a b hab hsub
  obtain ⟨C₂, hC₂⟩ := hg a b hab hsub
  refine ⟨C₁ + C₂, ?_⟩
  convert hC₁.add hC₂ using 1; ext t; simp only [Pi.add_apply]; ring

/-- Nonnegative scalar multiplication preserves `LocallySemiconvexOn`. -/
theorem LocallySemiconvexOn.smul {f : ℝ → ℝ} {I : Set ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hf : LocallySemiconvexOn f I) : LocallySemiconvexOn (fun t ↦ α * f t) I := by
  intro a b hab hsub
  obtain ⟨C, hC⟩ := hf a b hab hsub
  refine ⟨α * C, ?_⟩
  convert hC.smul hα using 1; ext t; simp only [smul_eq_mul]; ring

/-- Every locally semiconvex function on `I` is continuous on `interior I`. -/
theorem LocallySemiconvexOn.continuousOn_interior {f : ℝ → ℝ} {I : Set ℝ}
    (hf : LocallySemiconvexOn f I) : ContinuousOn f (interior I) := by
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hIcc : Set.Icc (x - r) (x + r) ⊆ interior I := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [r] at ht; linarith [ht.1], by dsimp [r] at ht; linarith [ht.2]⟩
  obtain ⟨C, hC⟩ := hf (x - r) (x + r) (by linarith) (hIcc.trans interior_subset)
  have hx_int : x ∈ interior (Set.Icc (x - r) (x + r)) := by
    rw [interior_Icc]; exact ⟨by linarith, by linarith⟩
  have hcont_g : ContinuousAt (fun t ↦ f t + C * t ^ 2) x :=
    (hC.continuousOn_interior x hx_int).continuousAt (isOpen_interior.mem_nhds hx_int)
  have hsq_cont : ContinuousAt (fun t : ℝ ↦ C * t ^ 2) x :=
    (continuous_const.mul (continuous_pow 2)).continuousAt
  have hcont_f : ContinuousAt f x := by
    convert hcont_g.sub hsq_cont using 1; ext t; simp
  exact hcont_f.continuousWithinAt

/-- Every locally semiconvex function on an open set `I` is continuous on `I`. -/
theorem LocallySemiconvexOn.continuousOn {f : ℝ → ℝ} {I : Set ℝ} (hf : LocallySemiconvexOn f I)
    (hI : IsOpen I) : ContinuousOn f I := by
  simpa only [hI.interior_eq] using hf.continuousOn_interior

/-- At every point `x ∈ interior I`, a locally semiconvex function `f` on `I` admits finite left
and right derivatives `fL ≤ fR`. -/
theorem LocallySemiconvexOn.exists_oneSidedDeriv_le_interior {f : ℝ → ℝ} {I : Set ℝ}
    (hf : LocallySemiconvexOn f I) {x : ℝ} (hx : x ∈ interior I) :
    ∃ fL fR : ℝ, HasDerivWithinAt f fL (Set.Iio x) x ∧
      HasDerivWithinAt f fR (Set.Ioi x) x ∧ fL ≤ fR := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hIcc : Set.Icc (x - r) (x + r) ⊆ I := fun t ht ↦ interior_subset <| hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [r] at ht; linarith [ht.1], by dsimp [r] at ht; linarith [ht.2]⟩
  obtain ⟨C, hC⟩ := hf (x - r) (x + r) (by linarith) hIcc
  have hx_int : x ∈ interior (Set.Icc (x - r) (x + r)) := by
    rw [interior_Icc]; exact ⟨by linarith, by linarith⟩
  obtain ⟨gL, gR, hgL, hgR, hle⟩ := exists_oneSidedDeriv_le_of_convexOn hC hx_int
  have hsq : HasDerivAt (fun t : ℝ ↦ C * t ^ 2) (C * (2 * x ^ 1)) x :=
    (hasDerivAt_pow 2 x).const_mul C
  have hL' : HasDerivWithinAt f (gL - C * (2 * x ^ 1)) (Set.Iio x) x := by
    convert hgL.sub hsq.hasDerivWithinAt using 1; ext t; simp
  have hR' : HasDerivWithinAt f (gR - C * (2 * x ^ 1)) (Set.Ioi x) x := by
    convert hgR.sub hsq.hasDerivWithinAt using 1; ext t; simp
  exact ⟨gL - C * (2 * x ^ 1), gR - C * (2 * x ^ 1), hL', hR', by linarith⟩

/-- On an open set `I`, every locally semiconvex function admits finite left and right derivatives
`fL ≤ fR` at every `x ∈ I`. -/
theorem LocallySemiconvexOn.exists_oneSidedDeriv_le {f : ℝ → ℝ} {I : Set ℝ}
    (hf : LocallySemiconvexOn f I) (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ fL fR : ℝ, HasDerivWithinAt f fL (Set.Iio x) x ∧
      HasDerivWithinAt f fR (Set.Ioi x) x ∧ fL ≤ fR :=
  hf.exists_oneSidedDeriv_le_interior (by rwa [hI.interior_eq])

/-- Existence of finite right derivatives everywhere on an open set `I` for
`LocallySemiconvexOn`. -/
theorem LocallySemiconvexOn.exists_hasDerivWithinAt_Ioi {f : ℝ → ℝ} {I : Set ℝ}
    (hf : LocallySemiconvexOn f I) (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ f' : ℝ, HasDerivWithinAt f f' (Set.Ioi x) x := by
  obtain ⟨_, fR, -, hfR, -⟩ := hf.exists_oneSidedDeriv_le hI hx
  exact ⟨fR, hfR⟩

/-- Existence of finite left derivatives everywhere on an open set `I` for `LocallySemiconvexOn`. -/
theorem LocallySemiconvexOn.exists_hasDerivWithinAt_Iio {f : ℝ → ℝ} {I : Set ℝ}
    (hf : LocallySemiconvexOn f I) (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ f' : ℝ, HasDerivWithinAt f f' (Set.Iio x) x := by
  obtain ⟨fL, _, hfL, -, -⟩ := hf.exists_oneSidedDeriv_le hI hx
  exact ⟨fL, hfL⟩

/-- For any locally semiconvex function `f` on `I`, `{x ∈ interior I | ¬ DifferentiableAt ℝ f x}`
is countable. -/
theorem LocallySemiconvexOn.countable_not_differentiableAt_interior {f : ℝ → ℝ} {I : Set ℝ}
    (hf : LocallySemiconvexOn f I) : {x ∈ interior I | ¬ DifferentiableAt ℝ f x}.Countable := by
  classical
  let E : ℚ × ℚ → Set ℝ := fun p ↦
    if (p.1 : ℝ) < (p.2 : ℝ) ∧ Set.Icc (p.1 : ℝ) (p.2 : ℝ) ⊆ interior I then
      {x ∈ Set.Ioo (p.1 : ℝ) (p.2 : ℝ) | ¬ DifferentiableAt ℝ f x}
    else ∅
  have hE_cnt : ∀ p : ℚ × ℚ, (E p).Countable := by
    intro p; dsimp only [E]; split_ifs with hp
    · obtain ⟨C, hC⟩ := hf p.1 p.2 hp.1 (hp.2.trans interior_subset)
      have hconv_Ioo : ConvexOn ℝ (Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) (fun t ↦ f t + C * t ^ 2) :=
        hC.subset Ioo_subset_Icc_self (convex_Ioo _ _)
      refine (countable_not_differentiableAt_of_convexOn hconv_Ioo isOpen_Ioo).mono ?_
      rintro x ⟨hx, hndiff⟩
      refine ⟨hx, fun hdiff_g ↦ hndiff ?_⟩
      have hsq : DifferentiableAt ℝ (fun t : ℝ ↦ C * t ^ 2) x :=
        differentiableAt_const C |>.mul (differentiableAt_pow 2)
      convert hdiff_g.sub hsq using 1; ext t; simp
    · exact countable_empty
  refine (Set.countable_iUnion hE_cnt).mono ?_
  rintro x ⟨hx, hndiff⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
  obtain ⟨q₁, hq₁_low, hq₁x⟩ := exists_rat_btwn (sub_lt_self x hr)
  obtain ⟨q₂, hxq₂, hq₂_high⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
  have hq₁₂ : (q₁ : ℝ) < (q₂ : ℝ) := hq₁x.trans hxq₂
  have hsub : Set.Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ interior I := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine mem_iUnion.mpr ⟨(q₁, q₂), ?_⟩
  simp only [E, hq₁₂, hsub, and_self, ↓reduceIte]
  exact ⟨⟨hq₁x, hxq₂⟩, hndiff⟩

/-- **Countable non-differentiability locus of locally semiconvex functions**: on any open set
`I : Set ℝ`, `{x ∈ I | ¬ DifferentiableAt ℝ f x}` is countable. -/
theorem LocallySemiconvexOn.countable_not_differentiableAt {f : ℝ → ℝ} {I : Set ℝ}
    (hf : LocallySemiconvexOn f I) (hI : IsOpen I) :
    {x ∈ I | ¬ DifferentiableAt ℝ f x}.Countable := by
  simpa only [hI.interior_eq] using hf.countable_not_differentiableAt_interior

/-! ### 5. Exponential-Factor Dini Monotonicity and Local Semiconvexity -/

private noncomputable def mulPosCoeOrderIso {k : ℝ} (hk : 0 < k) : EReal ≃o EReal where
  toFun x := (k : EReal) * x
  invFun x := ((k⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    dsimp only
    cases x with
    | bot => rw [EReal.coe_mul_bot_of_pos hk, EReal.coe_mul_bot_of_pos (inv_pos.mpr hk)]
    | top => rw [EReal.coe_mul_top_of_pos hk, EReal.coe_mul_top_of_pos (inv_pos.mpr hk)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, inv_mul_cancel_left₀ hk.ne']
  right_inv x := by
    dsimp only
    cases x with
    | bot => rw [EReal.coe_mul_bot_of_pos (inv_pos.mpr hk), EReal.coe_mul_bot_of_pos hk]
    | top => rw [EReal.coe_mul_top_of_pos (inv_pos.mpr hk), EReal.coe_mul_top_of_pos hk]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, mul_inv_cancel_left₀ hk.ne']
  map_rel_iff' {x y} := by
    cases x <;> cases y <;>
      simp [EReal.coe_mul_bot_of_pos hk, EReal.coe_mul_top_of_pos hk, ← EReal.coe_mul,
        mul_le_mul_iff_of_pos_left hk, EReal.coe_ne_bot, EReal.coe_ne_top]

private lemma hasDerivAt_integral_exp_mul {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (c : ℝ) {δ : ℝ} (hδ : δ ∈ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun r ↦ c * ∫ s in δ..r, f s * Real.exp (c * s))
      (c * (f t * Real.exp (c * t))) t := by
  let ψ : ℝ → ℝ := fun s ↦ f s * Real.exp (c * s)
  have hψ_cont : ContinuousOn ψ I :=
    hf.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hint : IntervalIntegrable ψ volume δ t :=
    (hψ_cont.mono (hI.ordConnected.uIcc_subset hδ ht)).intervalIntegrable
  have hcontAt : ContinuousAt ψ t := (hψ_cont t ht).continuousAt (hI_open.mem_nhds ht)
  exact (intervalIntegral.integral_hasStrictDerivAt_right hint
    (hψ_cont.stronglyMeasurableAtFilter hI_open t ht) hcontAt).hasDerivAt.const_mul c

private lemma tendsto_exp_mul_sub_integral_rem {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (c : ℝ) {δ t : ℝ} (hδ : δ ∈ I) (ht : t ∈ I) :
    Tendsto (fun y ↦ f y * slope (fun r ↦ Real.exp (c * r)) t y -
        slope (fun r ↦ c * ∫ s in δ..r, f s * Real.exp (c * s)) t y) (𝓝[>] t) (𝓝 0) ∧
      (fun y ↦ ((slope (fun r ↦ Real.exp (c * r) * f r -
          c * ∫ s in δ..r, f s * Real.exp (c * s)) t y : ℝ) : EReal)) =
        fun y ↦ (Real.exp (c * t) : EReal) * ((slope f t y : ℝ) : EReal) +
          (((f y * slope (fun r ↦ Real.exp (c * r)) t y -
            slope (fun r ↦ c * ∫ s in δ..r, f s * Real.exp (c * s)) t y : ℝ)) : EReal) := by
  have hft : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
    ((hf t ht).continuousAt (hI_open.mem_nhds ht)).tendsto.mono_left nhdsWithin_le_nhds
  have hexp_d : HasDerivAt (fun r ↦ Real.exp (c * r)) (Real.exp (c * t) * c) t :=
    ((hasDerivAt_id t).const_mul c).exp.congr_deriv (by dsimp only [id]; ring)
  have hexp_sl : Tendsto (slope (fun r ↦ Real.exp (c * r)) t) (𝓝[>] t)
      (𝓝 (Real.exp (c * t) * c)) :=
    (hasDerivAt_iff_tendsto_slope.mp hexp_d).mono_left (nhdsGT_le_nhdsNE t)
  have hint_sl : Tendsto (slope (fun r ↦ c * ∫ s in δ..r, f s * Real.exp (c * s)) t) (𝓝[>] t)
      (𝓝 (c * (f t * Real.exp (c * t)))) :=
    (hasDerivAt_iff_tendsto_slope.mp
      (hasDerivAt_integral_exp_mul hI_open hI hf c hδ ht)).mono_left (nhdsGT_le_nhdsNE t)
  refine ⟨?_, ?_⟩
  · simpa [show f t * (Real.exp (c * t) * c) - c * (f t * Real.exp (c * t)) = 0 by ring] using
      (hft.mul hexp_sl).sub hint_sl
  · ext y; rw [← EReal.coe_mul, ← EReal.coe_add]; congr 1; simp only [slope_def_field]; ring

/-- For `f` continuous on an open convex set `I` and `δ, t ∈ I`, the auxiliary function
`r ↦ exp (c * r) * f r - c * ∫ s in δ..r, f s * exp (c * s)` satisfies
`upperRightDini · t = exp (c * t) * upperRightDini f t`. -/
theorem upperRightDini_exp_mul_sub_integral {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (c : ℝ) {δ t : ℝ} (hδ : δ ∈ I) (ht : t ∈ I) :
    upperRightDini (fun r ↦ Real.exp (c * r) * f r - c * ∫ s in δ..r, f s * Real.exp (c * s)) t =
      (Real.exp (c * t) : EReal) * upperRightDini f t := by
  obtain ⟨hrem, heq⟩ := tendsto_exp_mul_sub_integral_rem hI_open hI hf c hδ ht
  rw [upperRightDini_def, heq, limsup_add_tendsto_coe hrem, EReal.coe_zero, add_zero,
    upperRightDini_def]
  exact ((mulPosCoeOrderIso (Real.exp_pos (c * t))).limsup_apply
    (u := fun y ↦ ((slope f t y : ℝ) : EReal)) (f := 𝓝[>] t)).symm

/-- Companion `lowerRightDini` identity for
`r ↦ exp (c * r) * f r - c * ∫ s in δ..r, f s * exp (c * s)`. -/
theorem lowerRightDini_exp_mul_sub_integral {f : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hI : Convex ℝ I) (hf : ContinuousOn f I) (c : ℝ) {δ t : ℝ} (hδ : δ ∈ I) (ht : t ∈ I) :
    lowerRightDini (fun r ↦ Real.exp (c * r) * f r - c * ∫ s in δ..r, f s * Real.exp (c * s)) t =
      (Real.exp (c * t) : EReal) * lowerRightDini f t := by
  obtain ⟨hrem, heq⟩ := tendsto_exp_mul_sub_integral_rem hI_open hI hf c hδ ht
  rw [lowerRightDini_def, heq, liminf_add_tendsto_coe hrem, EReal.coe_zero, add_zero,
    lowerRightDini_def]
  exact ((mulPosCoeOrderIso (Real.exp_pos (c * t))).liminf_apply
    (u := fun y ↦ ((slope f t y : ℝ) : EReal)) (f := 𝓝[>] t)).symm

/-- **Convexity of `u_δ` under exponential-factor Dini monotonicity**: if `f` is continuous on an
open convex set `I` and `t ↦ exp (c * t) * upperRightDini f t` is monotone on `I`, then for every
`δ ∈ I` the function `r ↦ exp (c * r) * f r - c * ∫ s in δ..r, f s * exp (c * s)` is convex on
`I`. -/
theorem convexOn_exp_mul_sub_integral_of_monotoneOn_exp_upperRightDini {f : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} (hI_open : IsOpen I) (hI : Convex ℝ I) (hf : ContinuousOn f I)
    (hmono : MonotoneOn (fun t ↦ (Real.exp (c * t) : EReal) * upperRightDini f t) I)
    {δ : ℝ} (hδ : δ ∈ I) :
    ConvexOn ℝ I (fun r ↦ Real.exp (c * r) * f r - c * ∫ s in δ..r, f s * Real.exp (c * s)) := by
  have hu_cont : ContinuousOn
      (fun r ↦ Real.exp (c * r) * f r - c * ∫ s in δ..r, f s * Real.exp (c * s)) I := by
    refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf).sub
      (fun t ht ↦ ?_)
    exact (hasDerivAt_integral_exp_mul hI_open hI hf c hδ ht).continuousAt.continuousWithinAt
  refine (convexOn_iff_monotoneOn_upperRightDini hI_open hI hu_cont).mpr fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_
  rw [upperRightDini_exp_mul_sub_integral hI_open hI hf c hδ ht₁,
    upperRightDini_exp_mul_sub_integral hI_open hI hf c hδ ht₂]
  exact hmono ht₁ ht₂ ht₁₂

/-- **Local semiconvexity from exponential-factor Dini monotonicity**: if `f` is continuous on an
open convex set `I` and `t ↦ exp (c * t) * upperRightDini f t` is monotone on `I`, then `f` is
locally semiconvex on `I`. -/
theorem locallySemiconvexOn_of_monotoneOn_exp_upperRightDini {f : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (hI_open : IsOpen I) (hI : Convex ℝ I) (hf : ContinuousOn f I)
    (hmono : MonotoneOn (fun t ↦ (Real.exp (c * t) : EReal) * upperRightDini f t) I) :
    LocallySemiconvexOn f I := by
  intro α β hαβ hsub
  have hαI : α ∈ I := hsub (left_mem_Icc.mpr hαβ.le)
  let u : ℝ → ℝ := fun r ↦ Real.exp (c * r) * f r - c * ∫ s in α..r, f s * Real.exp (c * s)
  let G : ℝ → ℝ := fun r ↦ c * ∫ s in α..r, f s * Real.exp (c * s)
  have hu_conv : ConvexOn ℝ I u :=
    convexOn_exp_mul_sub_integral_of_monotoneOn_exp_upperRightDini hI_open hI hf hmono hαI
  let w : ℝ → ℝ := fun t ↦ derivWithin u (Set.Ioi t) t
  have hw_mono : MonotoneOn w I := by
    simpa only [hI_open.interior_eq] using hu_conv.monotoneOn_rightDeriv
  let M : ℝ := max |w α| |w β|
  have hw_abs : ∀ t ∈ Set.Icc α β, |w t| ≤ M := fun t ht ↦ abs_le.mpr
    ⟨(neg_le_neg (le_max_left |w α| |w β|)).trans
        ((neg_abs_le (w α)).trans (hw_mono hαI (hsub ht) ht.1)),
     (hw_mono (hsub ht) (hsub (right_mem_Icc.mpr hαβ.le)) ht.2).trans
        ((le_abs_self (w β)).trans (le_max_right |w α| |w β|))⟩
  let K : ℝ := |c| * max (Real.exp (-c * α)) (Real.exp (-c * β))
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have hexp_lip : ∀ t₁ ∈ Set.Icc α β, ∀ t₂ ∈ Set.Icc α β, t₁ ≤ t₂ →
      |Real.exp (-c * t₂) - Real.exp (-c * t₁)| ≤ K * (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ ht₁₂
    have hd : ∀ t ∈ Set.Icc t₁ t₂,
        HasDerivWithinAt (fun s ↦ Real.exp (-c * s)) (-c * Real.exp (-c * t))
          (Set.Icc t₁ t₂) t := fun t _ ↦
      (((hasDerivAt_id t).const_mul (-c)).exp.congr_deriv
        (by dsimp only [id]; ring)).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Icc t₁ t₂, ‖-c * Real.exp (-c * t)‖ ≤ K := by
      intro t ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      have ht_αβ : α ≤ t ∧ t ≤ β := ⟨ht₁.1.trans ht.1, ht.2.trans ht₂.2⟩
      rcases le_or_gt 0 (-c) with hc | hc
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_αβ.2 hc)).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht_αβ.1 hc.le)).trans
          (le_max_left _ _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁₂)] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc t₁ t₂)
        (left_mem_Icc.mpr ht₁₂) (right_mem_Icc.mpr ht₁₂)
  have hf_rightDeriv : ∀ t ∈ I,
      HasDerivWithinAt f (Real.exp (-c * t) * w t) (Set.Ioi t) t := by
    intro t ht
    have ht_int : t ∈ interior I := by rwa [hI_open.interior_eq]
    have hu_d : HasDerivWithinAt u (w t) (Set.Ioi t) t :=
      hu_conv.hasDerivWithinAt_rightDeriv_of_mem_interior ht_int
    have hG_d : HasDerivWithinAt G (c * (f t * Real.exp (c * t))) (Set.Ioi t) t :=
      (hasDerivAt_integral_exp_mul hI_open hI hf c hαI ht).hasDerivWithinAt
    have hexp_d : HasDerivWithinAt (fun r ↦ Real.exp (-c * r))
        (-c * Real.exp (-c * t)) (Set.Ioi t) t :=
      (((hasDerivAt_id t).const_mul (-c)).exp.congr_deriv
        (by dsimp only [id]; ring)).hasDerivWithinAt
    have hprod := hexp_d.mul (hu_d.add hG_d)
    have hfun : ((fun r ↦ Real.exp (-c * r)) * (u + G)) = f := by
      ext r; simp only [Pi.mul_apply, Pi.add_apply, u, G]
      rw [sub_add_cancel, ← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
        one_mul]
    have hval : -c * Real.exp (-c * t) * (u + G) t +
        Real.exp (-c * t) * (w t + c * (f t * Real.exp (c * t))) =
        Real.exp (-c * t) * w t := by
      have hut : (u + G) t = Real.exp (c * t) * f t := by simp only [Pi.add_apply, u, G]; ring
      have hexp1 : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      rw [hut]
      linear_combination (-c * f t + c * f t) * hexp1
    rw [hfun] at hprod
    exact hprod.congr_deriv hval
  refine ⟨M * K / 2, convexOn_of_monotoneOn_upperRightDini (convex_Icc α β)
    ((hf.mono hsub).add ((continuous_const.mul (continuous_pow 2)).continuousOn)) ?_⟩
  rw [interior_Icc]
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have ht₁_Icc : t₁ ∈ Set.Icc α β := Ioo_subset_Icc_self ht₁
  have ht₂_Icc : t₂ ∈ Set.Icc α β := Ioo_subset_Icc_self ht₂
  have hd₁ : HasDerivWithinAt (fun t ↦ f t + M * K / 2 * t ^ 2)
      (Real.exp (-c * t₁) * w t₁ + M * K * t₁) (Set.Ioi t₁) t₁ :=
    ((hf_rightDeriv t₁ (hsub ht₁_Icc)).add
      ((hasDerivAt_pow 2 t₁).const_mul (M * K / 2)).hasDerivWithinAt).congr_deriv (by ring)
  have hd₂ : HasDerivWithinAt (fun t ↦ f t + M * K / 2 * t ^ 2)
      (Real.exp (-c * t₂) * w t₂ + M * K * t₂) (Set.Ioi t₂) t₂ :=
    ((hf_rightDeriv t₂ (hsub ht₂_Icc)).add
      ((hasDerivAt_pow 2 t₂).const_mul (M * K / 2)).hasDerivWithinAt).congr_deriv (by ring)
  rw [(hasDerivWithinAt_Ioi_iff_dini.mp hd₁).1, (hasDerivWithinAt_Ioi_iff_dini.mp hd₂).1,
    EReal.coe_le_coe_iff]
  have h1 : 0 ≤ Real.exp (-c * t₂) * (w t₂ - w t₁) :=
    mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hw_mono (hsub ht₁_Icc) (hsub ht₂_Icc) ht₁₂))
  have h2 : |w t₁ * (Real.exp (-c * t₂) - Real.exp (-c * t₁))| ≤ M * (K * (t₂ - t₁)) := by
    rw [abs_mul]
    exact mul_le_mul (hw_abs t₁ ht₁_Icc) (hexp_lip t₁ ht₁_Icc t₂ ht₂_Icc ht₁₂)
      (abs_nonneg _) hM_nonneg
  have h3 := neg_abs_le (w t₁ * (Real.exp (-c * t₂) - Real.exp (-c * t₁)))
  have hid : Real.exp (-c * t₂) * w t₂ - Real.exp (-c * t₁) * w t₁ =
      Real.exp (-c * t₂) * (w t₂ - w t₁) +
        w t₁ * (Real.exp (-c * t₂) - Real.exp (-c * t₁)) := by ring
  linarith

/-- Finite left and right derivatives everywhere on `I` under exponential-factor Dini
monotonicity. -/
theorem exists_oneSidedDeriv_le_of_monotoneOn_exp_upperRightDini {f : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (hI_open : IsOpen I) (hI : Convex ℝ I) (hf : ContinuousOn f I)
    (hmono : MonotoneOn (fun t ↦ (Real.exp (c * t) : EReal) * upperRightDini f t) I)
    {t : ℝ} (ht : t ∈ I) :
    ∃ fL fR : ℝ, HasDerivWithinAt f fL (Set.Iio t) t ∧
      HasDerivWithinAt f fR (Set.Ioi t) t ∧ fL ≤ fR :=
  (locallySemiconvexOn_of_monotoneOn_exp_upperRightDini hI_open hI hf hmono).exists_oneSidedDeriv_le
    hI_open ht

/-- Countable non-differentiability locus on `I` under exponential-factor Dini monotonicity. -/
theorem countable_not_differentiableAt_of_monotoneOn_exp_upperRightDini {f : ℝ → ℝ} {I : Set ℝ}
    {c : ℝ} (hI_open : IsOpen I) (hI : Convex ℝ I) (hf : ContinuousOn f I)
    (hmono : MonotoneOn (fun t ↦ (Real.exp (c * t) : EReal) * upperRightDini f t) I) :
    {t ∈ I | ¬ DifferentiableAt ℝ f t}.Countable :=
  (locallySemiconvexOn_of_monotoneOn_exp_upperRightDini hI_open hI hf
    hmono).countable_not_differentiableAt hI_open

private lemma mul_le_mul_of_pos_of_nonpos_ereal {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {x : EReal}
    (hx : x ≤ 0) : (b : EReal) * x ≤ (a : EReal) * x := by
  cases x with
  | bot => rw [EReal.coe_mul_bot_of_pos (ha.trans_le hab), EReal.coe_mul_bot_of_pos ha]
  | top => exact (not_le_of_gt EReal.zero_lt_top hx).elim
  | coe r =>
    rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonpos_right hab (EReal.coe_nonpos.mp hx)

/-- **Antitone convexity upgrade under exponential-factor Dini monotonicity**: if `0 ≤ c`, `f` is
continuous and antitone on an open convex set `I`, and `t ↦ exp (c * t) * upperRightDini f t` is
monotone on `I`, then `f` is convex on `I`. -/
theorem convexOn_of_monotoneOn_exp_upperRightDini_of_antitoneOn {f : ℝ → ℝ} {I : Set ℝ} {c : ℝ}
    (hI_open : IsOpen I) (hI : Convex ℝ I) (hf : ContinuousOn f I) (hc : 0 ≤ c)
    (hanti : AntitoneOn f I)
    (hmono : MonotoneOn (fun t ↦ (Real.exp (c * t) : EReal) * upperRightDini f t) I) :
    ConvexOn ℝ I f := by
  refine (convexOn_iff_monotoneOn_upperRightDini hI_open hI hf).mpr fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_
  have hd_nonpos : upperRightDini f t₁ ≤ 0 := by
    rw [upperRightDini_def]
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hI_open.mem_nhds ht₁),
      self_mem_nhdsWithin] with y hy (hxy : t₁ < y)
    exact EReal.coe_nonpos.mpr <| by
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti ht₁ hy hxy.le))
        (sub_nonneg.mpr hxy.le)
  have hexp_le : Real.exp (c * t₁) ≤ Real.exp (c * t₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₁₂ hc)
  exact (mulPosCoeOrderIso (Real.exp_pos (c * t₂))).le_iff_le.mp
    ((mul_le_mul_of_pos_of_nonpos_ereal (Real.exp_pos _) hexp_le hd_nonpos).trans
      (hmono ht₁ ht₂ ht₁₂))

/-- Specialization to rays `Set.Ioi a`: for every `δ > a`,
`u_δ(t) = exp (c * t) * f t - c * ∫ s in δ..t, f s * exp (c * s)` is convex on `Set.Ioi δ` and
satisfies `upperRightDini u_δ t = exp (c * t) * upperRightDini f t` on `Set.Ioi a`. -/
theorem convexOn_Ioi_exp_mul_sub_integral_of_monotoneOn_exp_upperRightDini {f : ℝ → ℝ} {a c δ : ℝ}
    (hδ : a < δ) (hf : ContinuousOn f (Set.Ioi a))
    (hmono : MonotoneOn (fun t ↦ (Real.exp (c * t) : EReal) * upperRightDini f t) (Set.Ioi a)) :
    ConvexOn ℝ (Set.Ioi δ)
        (fun r ↦ Real.exp (c * r) * f r - c * ∫ s in δ..r, f s * Real.exp (c * s)) ∧
      ∀ t ∈ Set.Ioi a,
        upperRightDini
          (fun r ↦ Real.exp (c * r) * f r - c * ∫ s in δ..r, f s * Real.exp (c * s)) t =
          (Real.exp (c * t) : EReal) * upperRightDini f t :=
  ⟨(convexOn_exp_mul_sub_integral_of_monotoneOn_exp_upperRightDini isOpen_Ioi (convex_Ioi a)
    hf hmono hδ).subset (Ioi_subset_Ioi hδ.le) (convex_Ioi δ), fun _ ht ↦
    upperRightDini_exp_mul_sub_integral isOpen_Ioi (convex_Ioi a) hf c hδ ht⟩

/-- Specialization to rays `Set.Ioi a` of
`locallySemiconvexOn_of_monotoneOn_exp_upperRightDini`. -/
theorem locallySemiconvexOn_Ioi_of_monotoneOn_exp_upperRightDini {f : ℝ → ℝ} {a c : ℝ}
    (hf : ContinuousOn f (Set.Ioi a))
    (hmono : MonotoneOn (fun t ↦ (Real.exp (c * t) : EReal) * upperRightDini f t) (Set.Ioi a)) :
    LocallySemiconvexOn f (Set.Ioi a) :=
  locallySemiconvexOn_of_monotoneOn_exp_upperRightDini isOpen_Ioi (convex_Ioi a) hf hmono

/-- Specialization to rays `Set.Ioi a` of
`convexOn_of_monotoneOn_exp_upperRightDini_of_antitoneOn`. -/
theorem convexOn_Ioi_of_monotoneOn_exp_upperRightDini_of_antitoneOn {f : ℝ → ℝ} {a c : ℝ}
    (hf : ContinuousOn f (Set.Ioi a)) (hc : 0 ≤ c) (hanti : AntitoneOn f (Set.Ioi a))
    (hmono : MonotoneOn (fun t ↦ (Real.exp (c * t) : EReal) * upperRightDini f t) (Set.Ioi a)) :
    ConvexOn ℝ (Set.Ioi a) f :=
  convexOn_of_monotoneOn_exp_upperRightDini_of_antitoneOn isOpen_Ioi (convex_Ioi a) hf hc hanti
    hmono

/-! ### 6. Sharpness Counterexamples and Separation Witnesses -/

/-- The step indicator `Set.indicator (Set.Ici 0) (fun _ ↦ 1)` has right derivative `0` at every
point `x : ℝ`. -/
theorem hasDerivWithinAt_Ioi_indicator_Ici (x : ℝ) :
    HasDerivWithinAt (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) 0 (Set.Ioi x) x := by
  rcases le_or_gt (0 : ℝ) x with hx | hx
  · refine (hasDerivWithinAt_const x (Set.Ioi x) (1 : ℝ)).congr
      (fun y (hy : x < y) ↦ Set.indicator_of_mem (hx.trans hy.le) _) (Set.indicator_of_mem hx _)
  · refine (hasDerivWithinAt_const x (Set.Ioi x) (0 : ℝ)).congr_of_eventuallyEq ?_
      (Set.indicator_of_notMem (not_le.mpr hx) _)
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    exact Set.indicator_of_notMem (not_le.mpr hy.2) _

/-- At every `x : ℝ`, `upperRightDini` of `Set.indicator (Set.Ici 0) (fun _ ↦ 1)` equals `0`. -/
@[simp]
theorem upperRightDini_indicator_Ici (x : ℝ) :
    upperRightDini (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) x = 0 := by
  simpa using (hasDerivWithinAt_Ioi_iff_dini.mp (hasDerivWithinAt_Ioi_indicator_Ici x)).1

/-- At every `x : ℝ`, `lowerRightDini` of `Set.indicator (Set.Ici 0) (fun _ ↦ 1)` equals `0`. -/
@[simp]
theorem lowerRightDini_indicator_Ici (x : ℝ) :
    lowerRightDini (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) x = 0 := by
  simpa using (hasDerivWithinAt_Ioi_iff_dini.mp (hasDerivWithinAt_Ioi_indicator_Ici x)).2

/-- `Set.indicator (Set.Ici 0) (fun _ ↦ 1)` fails lower semicontinuity at `0`. -/
theorem not_lowerSemicontinuousAt_indicator_Ici_zero :
    ¬ LowerSemicontinuousAt (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) (0 : ℝ) := by
  intro hlsc
  have hev := hlsc (1 / 2 : ℝ) (by norm_num [Set.indicator_of_mem])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem : -δ / 2 < 0 := by linarith
  have hdist : dist (-δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hmem]; linarith
  have hval : (1 / 2 : ℝ) < Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) (-δ / 2) :=
    hball hdist
  rw [Set.indicator_of_notMem (not_le.mpr hmem)] at hval
  linarith

/-- **Lower-semicontinuity sharpness witness**: `Set.indicator (Set.Ici 0) (fun _ ↦ 1)` is upper
semicontinuous and right-continuous everywhere on `ℝ` and has `upperRightDini = 0` everywhere on
`ℝ`, yet fails `LowerSemicontinuousOn · (Set.Icc (-1) 1)` and fails `f 1 ≤ f (-1)`. -/
theorem indicator_Ici_dini_sharpness :
    let f := Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))
    UpperSemicontinuous f ∧
      (∀ x : ℝ, ContinuousWithinAt f (Set.Ici x) x) ∧
      (∀ x : ℝ, upperRightDini f x = 0) ∧
      ¬ LowerSemicontinuousOn f (Set.Icc (-1) 1) ∧
      ¬ (f 1 ≤ f (-1)) := by
  refine ⟨isClosed_Ici.upperSemicontinuous_indicator zero_le_one,
    fun x ↦ (hasDerivWithinAt_Ioi_iff_Ici.mp
      (hasDerivWithinAt_Ioi_indicator_Ici x)).continuousWithinAt,
    upperRightDini_indicator_Ici, fun hlsc ↦ ?_, ?_⟩
  · apply not_lowerSemicontinuousAt_indicator_Ici_zero
    have h0 : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
    have hnhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    intro y hy
    simpa [nhdsWithin_eq_nhds.mpr hnhds] using hlsc 0 h0 y hy
  · simp [Set.indicator_of_mem, Set.indicator_of_notMem]

/-- Non-vacuity witness: `abs : ℝ → ℝ` is convex (via `convexOn_of_monotoneOn_upperRightDini`) and
locally semiconvex on `Set.univ`. -/
theorem locallySemiconvexOn_abs_univ :
    ConvexOn ℝ Set.univ (abs : ℝ → ℝ) ∧ LocallySemiconvexOn abs Set.univ := by
  have hd : ∀ x : ℝ, upperRightDini abs x = if x < 0 then (-1 : EReal) else 1 := by
    intro x
    split_ifs with hx
    · have hd_neg : HasDerivWithinAt abs (-1 : ℝ) (Set.Ioi x) x := by
        refine (hasDerivWithinAt_id x (Set.Ioi x)).neg.congr_of_eventuallyEq ?_ (abs_of_neg hx)
        filter_upwards [Ioo_mem_nhdsGT hx] with y hy
        exact abs_of_neg hy.2
      simpa using (hasDerivWithinAt_Ioi_iff_dini.mp hd_neg).1
    · have hx0 : 0 ≤ x := not_lt.mp hx
      have hd_pos : HasDerivWithinAt abs (1 : ℝ) (Set.Ioi x) x :=
        (hasDerivWithinAt_id x (Set.Ioi x)).congr
          (fun y (hy : x < y) ↦ abs_of_pos (hx0.trans_lt hy)) (abs_of_nonneg hx0)
      simpa using (hasDerivWithinAt_Ioi_iff_dini.mp hd_pos).1
  have hconv : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) := by
    refine convexOn_of_monotoneOn_upperRightDini convex_univ continuous_abs.continuousOn ?_
    intro x _ y _ hxy
    rw [hd x, hd y]
    split_ifs with hx hy hy
    · exact le_rfl
    · exact (EReal.coe_neg'.mpr neg_one_lt_zero).le.trans zero_le_one
    · exact (hx (hxy.trans_lt hy)).elim
    · exact le_rfl
  exact ⟨hconv, hconv.locallySemiconvexOn⟩

/-- At `0`, `abs` has strict jump `-1 < 1` between its left and right derivatives and is not
differentiable. -/
theorem abs_oneSidedDeriv_zero_and_not_differentiableAt :
    HasDerivWithinAt abs (-1 : ℝ) (Set.Iio (0 : ℝ)) (0 : ℝ) ∧
      HasDerivWithinAt abs (1 : ℝ) (Set.Ioi (0 : ℝ)) (0 : ℝ) ∧
      ¬ DifferentiableAt ℝ abs (0 : ℝ) := by
  have hL : HasDerivWithinAt abs (-1 : ℝ) (Set.Iio (0 : ℝ)) (0 : ℝ) :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Iio 0)).neg.congr
      (fun x (hx : x < 0) ↦ abs_of_neg hx) (by simp)
  have hR : HasDerivWithinAt abs (1 : ℝ) (Set.Ioi (0 : ℝ)) (0 : ℝ) :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0)).congr
      (fun x (hx : 0 < x) ↦ abs_of_pos hx) (by simp)
  refine ⟨hL, hR, fun hdiff ↦ ?_⟩
  have h1 := (hasDerivAt_iff_dini.mp hdiff.hasDerivAt).1
  have h2 := (hasDerivAt_iff_dini.mp hdiff.hasDerivAt).2.2.1
  rw [(hasDerivWithinAt_Ioi_iff_dini.mp hR).1] at h1
  rw [(hasDerivWithinAt_Iio_iff_dini.mp hL).1] at h2
  have heq : (1 : ℝ) = -1 := EReal.coe_eq_coe_iff.mp (h1.trans h2.symm)
  norm_num at heq

/-- Negative witness for `LocallySemiconvexOn`: `x ↦ -|x|` is not locally semiconvex on
`Set.univ`. -/
theorem not_locallySemiconvexOn_neg_abs :
    ¬ LocallySemiconvexOn (fun x : ℝ ↦ -|x|) Set.univ := by
  intro hsemi
  obtain ⟨fL, fR, hfL, hfR, hle⟩ := hsemi.exists_oneSidedDeriv_le isOpen_univ (mem_univ (0 : ℝ))
  obtain ⟨habsL, habsR, -⟩ := abs_oneSidedDeriv_zero_and_not_differentiableAt
  have hL_eq : fL = 1 := by
    have h1 := (hasDerivWithinAt_Iio_iff_dini.mp hfL).1
    have h2 := (hasDerivWithinAt_Iio_iff_dini.mp habsL.neg).1
    linarith [EReal.coe_eq_coe_iff.mp (h2.symm.trans h1)]
  have hR_eq : fR = -1 := by
    have h1 := (hasDerivWithinAt_Ioi_iff_dini.mp hfR).1
    have h2 := (hasDerivWithinAt_Ioi_iff_dini.mp habsR.neg).1
    linarith [EReal.coe_eq_coe_iff.mp (h2.symm.trans h1)]
  linarith

/-- Separation witness: `x ↦ -x ^ 2` is locally semiconvex on `Set.univ` (taking `C = 1`). -/
theorem locallySemiconvexOn_neg_sq : LocallySemiconvexOn (fun x : ℝ ↦ -x ^ 2) Set.univ := by
  intro a b _ _
  refine ⟨1, ?_⟩
  have h0 : (fun t : ℝ ↦ -t ^ 2 + 1 * t ^ 2) = fun _ ↦ 0 := by ext t; ring
  rw [h0]
  exact convexOn_const 0 (convex_Icc a b)

/-- `x ↦ -x ^ 2` is not convex on `Set.univ`. -/
theorem not_convexOn_neg_sq_univ : ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ -x ^ 2) := by
  intro hconv
  have h := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  norm_num at h

/-- `x ↦ -x ^ 2` is not convex on `Set.Ioi 0`. -/
theorem not_convexOn_neg_sq_Ioi : ¬ ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ -x ^ 2) := by
  intro hconv
  have h := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (3 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  norm_num at h

end Real
