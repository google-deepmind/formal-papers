/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separable Concave Resource Allocation under Two-Threshold Tariffs

Foundational convex-analytic and variational theory for separable strictly concave resource
allocation on box domains under two-threshold piecewise-linear tariffs:

1. **Box Projection / Clamping (`PaperLib.SeparableTariff.clampBox`)**:
   - `clampBox`, `clampBox_def`, `clampBox_apply`, `clampBox_mem_Icc`, `clampBox_eq_self`,
     `clampBox_eq_left`, `clampBox_eq_right`, `monotone_clampBox`, `continuous_clampBox`, and
     `clampBox_clampBox_eq_inter`.
2. **1D Strictly Concave Surplus Maximization on `[a, b]`**:
   - `concaveOn_sub_linear_mul` and `strictConcaveOn_sub_linear_mul`: preservation of concavity
     and strict concavity under linear price subtraction `x ↦ u x - p * x`.
   - `le_add_deriv_mul_sub_of_concaveOn` and `lt_add_deriv_mul_sub_of_strictConcaveOn`:
     first-order tangent upper bounds on convex sets `C : Set ℝ` via within-set derivatives and
     midpoint strict concavity.
   - `deriv_antitoneOn_of_concaveOn`: antitonicity of within-interval derivatives on `Set.Icc a b`.
   - `sub_mul_le_clampBox_of_strictConcaveOn`, `sub_mul_lt_clampBox_of_strictConcaveOn`, and
     `eq_clampBox_of_isMaxOn_sub_mul`: global optimality, strict suboptimality, and uniqueness of
     the clamped inverse-marginal-utility response on `Set.Icc a b`.
3. **Separable Product-Box Maximization**:
   - `antitone_clampBox_comp` and `continuous_clampBox_comp`: antitonicity and continuity of
     clamped antitone demand responses.
   - `sum_sub_sum_mul_le_clampBox` and `eq_clampBox_of_isMaxOn_sum_sub`: global optimality and
     uniqueness over product boxes `Set.pi Set.univ fun k ↦ Set.Icc (a k) (b k)`.
4. **Two-Threshold Piecewise-Linear Tariff**:
   - `twoThresholdRate`, `twoThresholdRate_def`, `twoThresholdRate_apply`, `twoThresholdCost`,
     `twoThresholdCost_def`, `twoThresholdCost_apply`, `twoThresholdCost_eq_max`,
     `convexOn_twoThresholdCost`, `continuous_twoThresholdCost`, and
     `mul_sub_le_twoThresholdCost_sub`.
5. **Antitone Market-Clearing Root Existence and Summand Uniqueness**:
   - `exists_antitone_root_Icc` and `antitone_sum_summand_eq_of_sum_eq`.
6. **Concrete `Fin 2` Witness**:
   - `exists_separableTariff_witness_fin2`.

## Main declarations

All public declarations below live in `namespace PaperLib.SeparableTariff`:

- `clampBox`, `clampBox_def`, `clampBox_apply`, `clampBox_mem_Icc`, `clampBox_eq_self`,
  `clampBox_eq_left`, `clampBox_eq_right`, `monotone_clampBox`, `continuous_clampBox`,
  `clampBox_clampBox_eq_inter`.
- `concaveOn_sub_linear_mul`, `strictConcaveOn_sub_linear_mul`,
  `le_add_deriv_mul_sub_of_concaveOn`, `lt_add_deriv_mul_sub_of_strictConcaveOn`,
  `deriv_antitoneOn_of_concaveOn`, `sub_mul_le_clampBox_of_strictConcaveOn`,
  `sub_mul_lt_clampBox_of_strictConcaveOn`, `eq_clampBox_of_isMaxOn_sub_mul`.
- `antitone_clampBox_comp`, `continuous_clampBox_comp`, `sum_sub_sum_mul_le_clampBox`,
  `eq_clampBox_of_isMaxOn_sum_sub`.
- `twoThresholdRate`, `twoThresholdRate_def`, `twoThresholdRate_apply`, `twoThresholdCost`,
  `twoThresholdCost_def`, `twoThresholdCost_apply`, `twoThresholdCost_eq_max`,
  `convexOn_twoThresholdCost`, `continuous_twoThresholdCost`, `mul_sub_le_twoThresholdCost_sub`.
- `exists_antitone_root_Icc`, `antitone_sum_summand_eq_of_sum_eq`.
- `exists_separableTariff_witness_fin2`.

## References

* Ahmed S. Alahmed, Guido Cavraro, Andrey Bernstein, Lang Tong, *Network-Aware and
  Welfare-Maximizing Dynamic Pricing for Energy Sharing*, arXiv:2404.02458 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace PaperLib.SeparableTariff

/-! ### Box Projection / Clamping -/

section ClampBox

/-- Clamping (metric projection) of `x : ℝ` onto the interval `[a, b]`, defined by
`max a (min b x)`. -/
noncomputable def clampBox (a b x : ℝ) : ℝ :=
  max a (min b x)

lemma clampBox_def (a b : ℝ) : clampBox a b = fun x ↦ max a (min b x) := by rfl

@[simp, grind =]
lemma clampBox_apply (a b x : ℝ) : clampBox a b x = max a (min b x) := by rfl

/-- When `a ≤ b`, `clampBox a b x` lies in `Set.Icc a b`. -/
theorem clampBox_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    clampBox a b x ∈ Set.Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_left b x)⟩

/-- Clamping acts as the identity on `Set.Icc a b`. -/
theorem clampBox_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    clampBox a b x = x := by
  rw [clampBox_apply, min_eq_right hx.2, max_eq_right hx.1]

/-- Clamping saturates at the lower endpoint `a` whenever `x ≤ a`. -/
theorem clampBox_eq_left {a b x : ℝ} (hx : x ≤ a) :
    clampBox a b x = a := by
  rw [clampBox_apply]
  exact max_eq_left ((min_le_right b x).trans hx)

/-- When `a ≤ b`, clamping saturates at the upper endpoint `b` whenever `b ≤ x`. -/
theorem clampBox_eq_right {a b x : ℝ} (hab : a ≤ b) (hx : b ≤ x) :
    clampBox a b x = b := by
  rw [clampBox_apply, min_eq_left hx, max_eq_right hab]

/-- When `a ≤ b`, `clampBox a b` is monotone on `ℝ`. -/
theorem monotone_clampBox {a b : ℝ} (hab : a ≤ b) :
    Monotone (clampBox a b) := by
  intro x y hxy
  rcases le_total y b with hyb | hby
  · rw [clampBox_apply, clampBox_apply]
    exact max_le_max_left a (min_le_min_left b hxy)
  · exact (clampBox_mem_Icc hab x).2.trans (clampBox_eq_right hab hby).ge

/-- `clampBox a b` is continuous on `ℝ`. -/
theorem continuous_clampBox (a b : ℝ) :
    Continuous (clampBox a b) := by
  rw [clampBox_def]
  exact continuous_const.max (continuous_const.min continuous_id)

/-- Composition of two compatible box clampings equals clamping onto the intersection box
`[max a a', min b b']`. -/
theorem clampBox_clampBox_eq_inter {a b a' b' x : ℝ}
    (hab : a ≤ b) (ha'b' : a' ≤ b') (h1 : a ≤ b') (h2 : a' ≤ b) :
    clampBox a' b' (clampBox a b x) = clampBox (max a a') (min b b') x := by
  have hlohi : max a a' ≤ min b b' := max_le (le_min hab h1) (le_min h2 ha'b')
  rw [clampBox_apply, clampBox_apply, clampBox_apply, min_max_distrib_left, min_eq_right h1,
    ← max_assoc, max_comm a' a, min_left_comm, min_assoc]

end ClampBox

/-! ### 1D Strictly Concave Surplus Maximization on `[a, b]` -/

section OneDimConcaveMax

/-- Subtracting a linear term `p * x` preserves concavity on `C`. -/
theorem concaveOn_sub_linear_mul {C : Set ℝ} {u : ℝ → ℝ} (hu : ConcaveOn ℝ C u) (p : ℝ) :
    ConcaveOn ℝ C (fun x ↦ u x - p * x) := by
  refine ⟨hu.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hu_ineq := hu.2 hx hy ha hb hab
  change a * u x + b * u y ≤ u (a * x + b * y) at hu_ineq
  change a * (u x - p * x) + b * (u y - p * y) ≤ u (a * x + b * y) - p * (a * x + b * y)
  calc a * (u x - p * x) + b * (u y - p * y)
      = (a * u x + b * u y) - p * (a * x + b * y) := by ring
    _ ≤ u (a * x + b * y) - p * (a * x + b * y) := sub_le_sub_right hu_ineq _

/-- Subtracting a linear term `p * x` preserves strict concavity on `C`. -/
theorem strictConcaveOn_sub_linear_mul {C : Set ℝ} {u : ℝ → ℝ}
    (hu : StrictConcaveOn ℝ C u) (p : ℝ) :
    StrictConcaveOn ℝ C (fun x ↦ u x - p * x) := by
  refine ⟨hu.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hu_ineq := hu.2 hx hy hxy ha hb hab
  change a * u x + b * u y < u (a * x + b * y) at hu_ineq
  change a * (u x - p * x) + b * (u y - p * y) < u (a * x + b * y) - p * (a * x + b * y)
  calc a * (u x - p * x) + b * (u y - p * y)
      = (a * u x + b * u y) - p * (a * x + b * y) := by ring
    _ < u (a * x + b * y) - p * (a * x + b * y) := sub_lt_sub_right hu_ineq _

/-- First-order tangent upper bound for a concave function `h` on `C` with within-set derivative
`h'` at `x₀ ∈ C`. -/
theorem le_add_deriv_mul_sub_of_concaveOn {C : Set ℝ} {h : ℝ → ℝ} {x₀ h' x : ℝ}
    (hh : ConcaveOn ℝ C h) (hx₀ : x₀ ∈ C) (hh' : HasDerivWithinAt h h' C x₀) (hx : x ∈ C) :
    h x ≤ h x₀ + h' * (x - x₀) := by
  rcases eq_or_ne x x₀ with rfl | hne
  · simp
  let z : ℝ → ℝ := fun t ↦ (1 - t) • x₀ + t • x
  have hcont : Continuous z :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hz0 : z 0 = x₀ := by simp [z]
  have htend_nhds : Tendsto z (𝓝[>] 0) (𝓝 x₀) := by
    rw [← hz0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hz_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ C \ {x₀} := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    refine ⟨hh.1 hx₀ hx (by linarith [ht.2] : 0 ≤ 1 - t) (ht.1.le : 0 ≤ t) (by ring),
      fun heq ↦ ?_⟩
    have hprod : t * (x - x₀) = 0 := by
      change (1 - t) * x₀ + t * x = x₀ at heq
      linarith
    rcases mul_eq_zero.mp hprod with ht0 | hdiff
    · exact ht.1.ne' ht0
    · exact hne (sub_eq_zero.mp hdiff)
  have htend_within : Tendsto z (𝓝[>] 0) (𝓝[C \ {x₀}] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend_nhds, hz_mem⟩
  have hslope_tend : Tendsto (fun t ↦ (x - x₀) * slope h x₀ (z t)) (𝓝[>] 0)
      (𝓝 ((x - x₀) * h')) :=
    tendsto_const_nhds.mul ((hasDerivWithinAt_iff_tendsto_slope.mp hh').comp htend_within)
  have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), h x - h x₀ ≤ (x - x₀) * slope h x₀ (z t) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconc := hh.2 hx₀ hx (by linarith [ht.2] : 0 ≤ 1 - t) (ht.1.le : 0 ≤ t) (by ring)
    change (1 - t) * h x₀ + t * h x ≤ h (z t) at hconc
    have hdiv : h x - h x₀ ≤ (h (z t) - h x₀) / t := by
      rw [le_div_iff₀ ht.1]
      linarith
    have hslope_eq : (x - x₀) * slope h x₀ (z t) = (h (z t) - h x₀) / t := by
      rw [slope_def_field]
      have hz_sub : z t - x₀ = t * (x - x₀) := by
        change (1 - t) * x₀ + t * x - x₀ = t * (x - x₀)
        ring
      rw [hz_sub]
      have hne_sub : x - x₀ ≠ 0 := sub_ne_zero.mpr hne
      field_simp [ht.1.ne', hne_sub]
    rwa [hslope_eq]
  have hlim : h x - h x₀ ≤ (x - x₀) * h' := ge_of_tendsto hslope_tend hev_le
  linarith

/-- Strict first-order tangent upper bound for a strictly concave function `h` on `C` at any
`x ∈ C` with `x ≠ x₀`, proved via the midpoint `(1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x`. -/
theorem lt_add_deriv_mul_sub_of_strictConcaveOn {C : Set ℝ} {h : ℝ → ℝ} {x₀ h' x : ℝ}
    (hh : StrictConcaveOn ℝ C h) (hx₀ : x₀ ∈ C) (hh' : HasDerivWithinAt h h' C x₀)
    (hx : x ∈ C) (hne : x ≠ x₀) :
    h x < h x₀ + h' * (x - x₀) := by
  let m : ℝ := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x
  have hm_mem : m ∈ C := hh.1 hx₀ hx (by norm_num) (by norm_num) (by norm_num)
  have hm_lt : (1 / 2 : ℝ) • h x₀ + (1 / 2 : ℝ) • h x < h m :=
    hh.2 hx₀ hx hne.symm (by norm_num) (by norm_num) (by norm_num)
  have hm_le : h m ≤ h x₀ + h' * (m - x₀) :=
    le_add_deriv_mul_sub_of_concaveOn hh.concaveOn hx₀ hh' hm_mem
  have hm_sub : m - x₀ = (1 / 2 : ℝ) * (x - x₀) := by
    change (1 / 2 : ℝ) * x₀ + (1 / 2 : ℝ) * x - x₀ = (1 / 2 : ℝ) * (x - x₀)
    ring
  change (1 / 2 : ℝ) * h x₀ + (1 / 2 : ℝ) * h x < h m at hm_lt
  rw [hm_sub] at hm_le
  linarith

/-- Within-interval derivative of a concave function on `Set.Icc a b` is antitone on
`Set.Icc a b`. -/
theorem deriv_antitoneOn_of_concaveOn {a b : ℝ} {h h' : ℝ → ℝ}
    (hh : ConcaveOn ℝ (Set.Icc a b) h)
    (hh' : ∀ x ∈ Set.Icc a b, HasDerivWithinAt h (h' x) (Set.Icc a b) x) :
    AntitoneOn h' (Set.Icc a b) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  have h1 := le_add_deriv_mul_sub_of_concaveOn hh hx (hh' x hx) hy
  have h2 := le_add_deriv_mul_sub_of_concaveOn hh hy (hh' y hy) hx
  have hprod : 0 ≤ (h' x - h' y) * (y - x) := by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hprod (sub_pos.mpr hlt))

private lemma sub_mul_clampBox_spec {a b : ℝ} {u L f : ℝ → ℝ}
    (hab : a ≤ b) (hu : StrictConcaveOn ℝ (Set.Icc a b) u)
    (hL : ∀ x ∈ Set.Icc a b, HasDerivWithinAt u (L x) (Set.Icc a b) x)
    (hLc : ContinuousOn L (Set.Icc a b)) (hf : Antitone f)
    (hfL : ∀ x ∈ Set.Icc a b, f (L x) = x) (p : ℝ) :
    let xStar := clampBox a b (f p)
    xStar ∈ Set.Icc a b ∧
      (∀ x ∈ Set.Icc a b, u x - p * x ≤ u xStar - p * xStar) ∧
      (∀ x ∈ Set.Icc a b, x ≠ xStar → u x - p * x < u xStar - p * xStar) := by
  intro xStar
  have hxStar : xStar ∈ Set.Icc a b := clampBox_mem_Icc hab (f p)
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hsign : ∀ x ∈ Set.Icc a b, (L xStar - p) * (x - xStar) ≤ 0 := by
    intro x hx
    rcases le_total (L a) p with hp_high | hp_le_a
    · have hfp : f p ≤ a := by
        simpa only [hfL a ha_mem] using hf hp_high
      have hx_eq : xStar = a := clampBox_eq_left hfp
      rw [hx_eq]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hp_high) (sub_nonneg.mpr hx.1)
    · rcases le_total p (L b) with hp_low | hp_ge_b
      · have hfp : b ≤ f p := by
          simpa only [hfL b hb_mem] using hf hp_low
        have hx_eq : xStar = b := clampBox_eq_right hab hfp
        rw [hx_eq]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp_low) (sub_nonpos.mpr hx.2)
      · obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
          intermediate_value_Icc' hab hLc ⟨hp_ge_b, hp_le_a⟩
        have hfp : f p = x₀ := by
          rw [← hx₀_eq, hfL x₀ hx₀_mem]
        have hx_eq : xStar = x₀ := by
          dsimp only [xStar]
          rw [hfp]
          exact clampBox_eq_self hx₀_mem
        rw [hx_eq, hx₀_eq, sub_self, zero_mul]
  have hh_deriv_raw : HasDerivWithinAt (fun y : ℝ ↦ u y - p * y) (L xStar - p * 1)
      (Set.Icc a b) xStar :=
    (hL xStar hxStar).sub ((hasDerivWithinAt_id xStar (Set.Icc a b)).const_mul p)
  have hh_deriv : HasDerivWithinAt (fun y : ℝ ↦ u y - p * y) (L xStar - p)
      (Set.Icc a b) xStar := by
    rwa [mul_one] at hh_deriv_raw
  refine ⟨hxStar, fun x hx ↦ ?_, fun x hx hne ↦ ?_⟩
  · have hle := le_add_deriv_mul_sub_of_concaveOn
      (concaveOn_sub_linear_mul hu.concaveOn p) hxStar hh_deriv hx
    linarith [hsign x hx]
  · have hlt := lt_add_deriv_mul_sub_of_strictConcaveOn
      (strictConcaveOn_sub_linear_mul hu p) hxStar hh_deriv hx hne
    linarith [hsign x hx]

/-- Global optimality of the clamped inverse-marginal-utility response `clampBox a b (f p)`
for maximizing `x ↦ u x - p * x` over `Set.Icc a b`. -/
theorem sub_mul_le_clampBox_of_strictConcaveOn {a b : ℝ} {u L f : ℝ → ℝ}
    (hab : a ≤ b) (hu : StrictConcaveOn ℝ (Set.Icc a b) u)
    (hL : ∀ x ∈ Set.Icc a b, HasDerivWithinAt u (L x) (Set.Icc a b) x)
    (hLc : ContinuousOn L (Set.Icc a b)) (hf : Antitone f)
    (hfL : ∀ x ∈ Set.Icc a b, f (L x) = x) (p : ℝ) :
    ∀ x ∈ Set.Icc a b, u x - p * x ≤ u (clampBox a b (f p)) - p * clampBox a b (f p) :=
  (sub_mul_clampBox_spec hab hu hL hLc hf hfL p).2.1

/-- Strict suboptimality of any `x ∈ Set.Icc a b` distinct from `clampBox a b (f p)` for
maximizing `x ↦ u x - p * x` over `Set.Icc a b`. -/
theorem sub_mul_lt_clampBox_of_strictConcaveOn {a b : ℝ} {u L f : ℝ → ℝ}
    (hab : a ≤ b) (hu : StrictConcaveOn ℝ (Set.Icc a b) u)
    (hL : ∀ x ∈ Set.Icc a b, HasDerivWithinAt u (L x) (Set.Icc a b) x)
    (hLc : ContinuousOn L (Set.Icc a b)) (hf : Antitone f)
    (hfL : ∀ x ∈ Set.Icc a b, f (L x) = x) (p : ℝ) :
    ∀ x ∈ Set.Icc a b, x ≠ clampBox a b (f p) →
      u x - p * x < u (clampBox a b (f p)) - p * clampBox a b (f p) :=
  (sub_mul_clampBox_spec hab hu hL hLc hf hfL p).2.2

/-- Uniqueness of the maximizer `clampBox a b (f p)` of `y ↦ u y - p * y` on `Set.Icc a b`. -/
theorem eq_clampBox_of_isMaxOn_sub_mul {a b : ℝ} {u L f : ℝ → ℝ}
    (hab : a ≤ b) (hu : StrictConcaveOn ℝ (Set.Icc a b) u)
    (hL : ∀ x ∈ Set.Icc a b, HasDerivWithinAt u (L x) (Set.Icc a b) x)
    (hLc : ContinuousOn L (Set.Icc a b)) (hf : Antitone f)
    (hfL : ∀ x ∈ Set.Icc a b, f (L x) = x) (p : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc a b)
    (hmax : IsMaxOn (fun y : ℝ ↦ u y - p * y) (Set.Icc a b) x) :
    x = clampBox a b (f p) := by
  by_contra hne
  have hlt := sub_mul_lt_clampBox_of_strictConcaveOn hab hu hL hLc hf hfL p x hx hne
  have hle := hmax (clampBox_mem_Icc hab (f p))
  change u (clampBox a b (f p)) - p * clampBox a b (f p) ≤ u x - p * x at hle
  linarith

end OneDimConcaveMax

/-! ### Separable Product-Box Maximization -/

section ProductBoxMax

/-- Composition of box clamping `clampBox a b` with an antitone function `f` is antitone when
`a ≤ b`. -/
theorem antitone_clampBox_comp {a b : ℝ} {f : ℝ → ℝ} (hf : Antitone f) (hab : a ≤ b) :
    Antitone (fun p ↦ clampBox a b (f p)) :=
  (monotone_clampBox hab).comp_antitone hf

/-- Composition of box clamping `clampBox a b` with a continuous function `f` is continuous. -/
theorem continuous_clampBox_comp {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun p ↦ clampBox a b (f p)) :=
  (continuous_clampBox a b).comp hf

/-- Global optimality of the coordinatewise clamped response
`dStar k := clampBox (a k) (b k) (f k (p k))` for maximizing
`(∑ k, u k (d k)) - ∑ k, p k * d k` over the product box
`Set.pi Set.univ fun k : ι ↦ Set.Icc (a k) (b k)`. -/
theorem sum_sub_sum_mul_le_clampBox {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} {u L f : ι → ℝ → ℝ}
    (hab : ∀ k : ι, a k ≤ b k)
    (hu : ∀ k : ι, StrictConcaveOn ℝ (Set.Icc (a k) (b k)) (u k))
    (hL : ∀ k : ι, ∀ x ∈ Set.Icc (a k) (b k),
      HasDerivWithinAt (u k) (L k x) (Set.Icc (a k) (b k)) x)
    (hLc : ∀ k : ι, ContinuousOn (L k) (Set.Icc (a k) (b k)))
    (hf : ∀ k : ι, Antitone (f k))
    (hfL : ∀ k : ι, ∀ x ∈ Set.Icc (a k) (b k), f k (L k x) = x)
    (p : ι → ℝ) :
    ∀ d ∈ Set.pi Set.univ (fun k : ι ↦ Set.Icc (a k) (b k)),
      (∑ k : ι, u k (d k)) - ∑ k : ι, p k * d k ≤
        (∑ k : ι, u k (clampBox (a k) (b k) (f k (p k)))) -
          ∑ k : ι, p k * clampBox (a k) (b k) (f k (p k)) := by
  intro d hd
  have hsum : ∑ k : ι, (u k (d k) - p k * d k) ≤
      ∑ k : ι, (u k (clampBox (a k) (b k) (f k (p k))) -
        p k * clampBox (a k) (b k) (f k (p k))) :=
    Finset.sum_le_sum fun k _ ↦
      sub_mul_le_clampBox_of_strictConcaveOn (hab k) (hu k) (hL k) (hLc k) (hf k) (hfL k)
        (p k) (d k) (hd k (Set.mem_univ k))
  simpa only [Finset.sum_sub_distrib] using hsum

/-- Uniqueness of the global maximizer `fun k ↦ clampBox (a k) (b k) (f k (p k))` of
`q ↦ (∑ k, u k (q k)) - ∑ k, p k * q k` on the product box
`Set.pi Set.univ fun k : ι ↦ Set.Icc (a k) (b k)`. -/
theorem eq_clampBox_of_isMaxOn_sum_sub {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} {u L f : ι → ℝ → ℝ}
    (hab : ∀ k : ι, a k ≤ b k)
    (hu : ∀ k : ι, StrictConcaveOn ℝ (Set.Icc (a k) (b k)) (u k))
    (hL : ∀ k : ι, ∀ x ∈ Set.Icc (a k) (b k),
      HasDerivWithinAt (u k) (L k x) (Set.Icc (a k) (b k)) x)
    (hLc : ∀ k : ι, ContinuousOn (L k) (Set.Icc (a k) (b k)))
    (hf : ∀ k : ι, Antitone (f k))
    (hfL : ∀ k : ι, ∀ x ∈ Set.Icc (a k) (b k), f k (L k x) = x)
    (p : ι → ℝ)
    {d : ι → ℝ} (hd : d ∈ Set.pi Set.univ (fun k : ι ↦ Set.Icc (a k) (b k)))
    (hmax : IsMaxOn (fun q : ι → ℝ ↦ (∑ k : ι, u k (q k)) - ∑ k : ι, p k * q k)
      (Set.pi Set.univ (fun k : ι ↦ Set.Icc (a k) (b k))) d) :
    d = fun k : ι ↦ clampBox (a k) (b k) (f k (p k)) := by
  let dStar : ι → ℝ := fun k ↦ clampBox (a k) (b k) (f k (p k))
  have hdStar : dStar ∈ Set.pi Set.univ (fun k : ι ↦ Set.Icc (a k) (b k)) :=
    fun k _ ↦ clampBox_mem_Icc (hab k) (f k (p k))
  ext k₀
  by_contra hne
  have hlt_k₀ : u k₀ (d k₀) - p k₀ * d k₀ < u k₀ (dStar k₀) - p k₀ * dStar k₀ :=
    sub_mul_lt_clampBox_of_strictConcaveOn (hab k₀) (hu k₀) (hL k₀) (hLc k₀) (hf k₀) (hfL k₀)
      (p k₀) (d k₀) (hd k₀ (Set.mem_univ k₀)) hne
  have hsum_lt : ∑ k : ι, (u k (d k) - p k * d k) <
      ∑ k : ι, (u k (dStar k) - p k * dStar k) :=
    Finset.sum_lt_sum
      (fun k _ ↦ sub_mul_le_clampBox_of_strictConcaveOn (hab k) (hu k) (hL k) (hLc k) (hf k)
        (hfL k) (p k) (d k) (hd k (Set.mem_univ k)))
      ⟨k₀, Finset.mem_univ k₀, hlt_k₀⟩
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_lt
  have hle := hmax hdStar
  change (∑ k : ι, u k (dStar k)) - ∑ k : ι, p k * dStar k ≤
    (∑ k : ι, u k (d k)) - ∑ k : ι, p k * d k at hle
  linarith

end ProductBoxMax

/-! ### Two-Threshold Piecewise-Linear Tariff -/

section TwoThresholdTariff

/-- Marginal tariff rate `twoThresholdRate pHigh pLow z`: equals `pHigh` when `0 ≤ z` and `pLow`
when `z < 0`. -/
noncomputable def twoThresholdRate (pHigh pLow z : ℝ) : ℝ :=
  if 0 ≤ z then pHigh else pLow

lemma twoThresholdRate_def (pHigh pLow : ℝ) :
    twoThresholdRate pHigh pLow = fun z ↦ if 0 ≤ z then pHigh else pLow := by rfl

@[simp, grind =]
lemma twoThresholdRate_apply (pHigh pLow z : ℝ) :
    twoThresholdRate pHigh pLow z = if 0 ≤ z then pHigh else pLow := by rfl

/-- Total two-threshold piecewise-linear tariff cost `twoThresholdRate pHigh pLow z * z`. -/
noncomputable def twoThresholdCost (pHigh pLow z : ℝ) : ℝ :=
  twoThresholdRate pHigh pLow z * z

lemma twoThresholdCost_def (pHigh pLow : ℝ) :
    twoThresholdCost pHigh pLow = fun z ↦ twoThresholdRate pHigh pLow z * z := by rfl

@[simp, grind =]
lemma twoThresholdCost_apply (pHigh pLow z : ℝ) :
    twoThresholdCost pHigh pLow z = twoThresholdRate pHigh pLow z * z := by rfl

/-- When `pLow ≤ pHigh`, `twoThresholdCost pHigh pLow z = max (pHigh * z) (pLow * z)`. -/
theorem twoThresholdCost_eq_max {pHigh pLow : ℝ} (hp : pLow ≤ pHigh) (z : ℝ) :
    twoThresholdCost pHigh pLow z = max (pHigh * z) (pLow * z) := by
  rw [twoThresholdCost_apply, twoThresholdRate_apply]
  split_ifs with hz
  · exact (max_eq_left (mul_le_mul_of_nonneg_right hp hz)).symm
  · have hzn : z ≤ 0 := le_of_not_ge hz
    exact (max_eq_right (mul_le_mul_of_nonpos_right hp hzn)).symm

/-- When `pLow ≤ pHigh`, `twoThresholdCost pHigh pLow` is convex on `Set.univ`. -/
theorem convexOn_twoThresholdCost {pHigh pLow : ℝ} (hp : pLow ≤ pHigh) :
    ConvexOn ℝ Set.univ (twoThresholdCost pHigh pLow) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  change twoThresholdCost pHigh pLow (a * x + b * y) ≤
    a * twoThresholdCost pHigh pLow x + b * twoThresholdCost pHigh pLow y
  rw [twoThresholdCost_eq_max hp (a * x + b * y), twoThresholdCost_eq_max hp x,
    twoThresholdCost_eq_max hp y]
  refine max_le ?_ ?_
  · calc pHigh * (a * x + b * y)
        = a * (pHigh * x) + b * (pHigh * y) := by ring
      _ ≤ a * max (pHigh * x) (pLow * x) + b * max (pHigh * y) (pLow * y) := by
        gcongr <;> exact le_max_left _ _
  · calc pLow * (a * x + b * y)
        = a * (pLow * x) + b * (pLow * y) := by ring
      _ ≤ a * max (pHigh * x) (pLow * x) + b * max (pHigh * y) (pLow * y) := by
        gcongr <;> exact le_max_right _ _

/-- `twoThresholdCost pHigh pLow` is continuous on `ℝ` for all `pHigh, pLow : ℝ`. -/
theorem continuous_twoThresholdCost (pHigh pLow : ℝ) :
    Continuous (twoThresholdCost pHigh pLow) := by
  rcases le_total pLow pHigh with hp | hp
  · have h_eq : twoThresholdCost pHigh pLow = fun z ↦ max (pHigh * z) (pLow * z) :=
      funext (twoThresholdCost_eq_max hp)
    rw [h_eq]
    exact (continuous_const.mul continuous_id).max (continuous_const.mul continuous_id)
  · have h_eq : twoThresholdCost pHigh pLow = fun z ↦ min (pHigh * z) (pLow * z) := by
      ext z
      rw [twoThresholdCost_apply, twoThresholdRate_apply]
      split_ifs with hz
      · exact (min_eq_left (mul_le_mul_of_nonneg_right hp hz)).symm
      · exact (min_eq_right (mul_le_mul_of_nonpos_right hp (le_of_not_ge hz))).symm
    rw [h_eq]
    exact (continuous_const.mul continuous_id).min (continuous_const.mul continuous_id)

/-- Variational subgradient inequality for `twoThresholdCost pHigh pLow` when `pLow ≤ pHigh`:
any subgradient `μ` matching `pHigh` for `z₀ > 0`, `[pLow, pHigh]` for `z₀ = 0`, and `pLow` for
`z₀ < 0` satisfies `μ * (z - z₀) ≤ twoThresholdCost pHigh pLow z - twoThresholdCost pHigh pLow z₀`
for all `z : ℝ`. -/
theorem mul_sub_le_twoThresholdCost_sub {pHigh pLow z₀ μ : ℝ} (hp : pLow ≤ pHigh)
    (hpos : 0 < z₀ → μ = pHigh) (hzero : z₀ = 0 → μ ∈ Set.Icc pLow pHigh)
    (hneg : z₀ < 0 → μ = pLow) :
    ∀ z : ℝ, μ * (z - z₀) ≤ twoThresholdCost pHigh pLow z - twoThresholdCost pHigh pLow z₀ := by
  intro z
  rw [twoThresholdCost_eq_max hp z]
  rcases lt_trichotomy z₀ 0 with hz₀_neg | rfl | hz₀_pos
  · have hc₀ : twoThresholdCost pHigh pLow z₀ = pLow * z₀ := by
      rw [twoThresholdCost_apply, twoThresholdRate_apply]
      split_ifs <;> linarith
    rw [hneg hz₀_neg, hc₀]
    linarith [le_max_right (pHigh * z) (pLow * z)]
  · obtain ⟨hlow, hhigh⟩ := hzero rfl
    have hc₀ : twoThresholdCost pHigh pLow 0 = 0 := by simp
    rw [sub_zero, hc₀, sub_zero]
    rcases le_total 0 z with hz | hz
    · exact (mul_le_mul_of_nonneg_right hhigh hz).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonpos_right hlow hz).trans (le_max_right _ _)
  · have hc₀ : twoThresholdCost pHigh pLow z₀ = pHigh * z₀ := by
      rw [twoThresholdCost_apply, twoThresholdRate_apply]
      split_ifs <;> linarith
    rw [hpos hz₀_pos, hc₀]
    linarith [le_max_left (pHigh * z) (pLow * z)]

end TwoThresholdTariff

/-! ### Antitone Market-Clearing Root Existence and Summand Uniqueness -/

section MarketClearing

/-- Intermediate value existence of a market-clearing dual price `μ ∈ Set.Icc pLow pHigh` solving
`D μ = G` for a continuous antitone aggregate demand function `D` whenever
`G ∈ Set.Icc (D pHigh) (D pLow)`. -/
theorem exists_antitone_root_Icc {pLow pHigh : ℝ} {D : ℝ → ℝ} {G : ℝ}
    (hp : pLow ≤ pHigh) (hDc : Continuous D) (hDa : Antitone D)
    (hG : G ∈ Set.Icc (D pHigh) (D pLow)) :
    ∃ μ ∈ Set.Icc pLow pHigh, D μ = G := by
  have hbounds : D pHigh ≤ D pLow := hDa hp
  exact intermediate_value_Icc' hp hDc.continuousOn hG

/-- Coordinatewise summand equality from sum equality for a finite family of antitone functions:
if each `d k : ℝ → ℝ` is antitone and `∑ k, d k μ₁ = ∑ k, d k μ₂`, then `d k μ₁ = d k μ₂` for
every `k : ι`. -/
theorem antitone_sum_summand_eq_of_sum_eq {ι : Type*} [Fintype ι] {d : ι → ℝ → ℝ}
    (hd : ∀ k : ι, Antitone (d k)) {μ₁ μ₂ : ℝ}
    (hsum : ∑ k : ι, d k μ₁ = ∑ k : ι, d k μ₂) :
    ∀ k : ι, d k μ₁ = d k μ₂ := by
  intro k
  wlog hle : μ₁ ≤ μ₂ generalizing μ₁ μ₂
  · exact (this hsum.symm (le_of_not_ge hle)).symm
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ d j μ₁ - d j μ₂ :=
    fun j _ ↦ sub_nonneg.mpr (hd j hle)
  have hsum_zero : ∑ j : ι, (d j μ₁ - d j μ₂) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hk_zero : d k μ₁ - d k μ₂ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero k (Finset.mem_univ k)
  exact sub_eq_zero.mp hk_zero

end MarketClearing

/-! ### Concrete `Fin 2` Witness -/

section Witness

private lemma quadConcaveOn_Icc {a b c₁ c₂ : ℝ} (hc₂ : 0 < c₂) :
    StrictConcaveOn ℝ (Set.Icc a b) (fun x : ℝ ↦ c₁ * x - c₂ * (x * x)) := by
  refine LinearOrder.strictConcaveOn_of_lt (convex_Icc a b)
    fun x _ y _ hxy α β hα hβ hαβ ↦ ?_
  have hβ_eq : β = 1 - α := by linarith
  have hpos : 0 < c₂ * α * (1 - α) * ((x - y) * (x - y)) := by
    have h1α : 0 < 1 - α := by linarith
    have hxy' : 0 < x - y := sub_pos.mpr hxy
    positivity
  change α * (c₁ * x - c₂ * (x * x)) + β * (c₁ * y - c₂ * (y * y)) <
    c₁ * (α * x + β * y) - c₂ * ((α * x + β * y) * (α * x + β * y))
  rw [hβ_eq]
  linarith [show c₁ * (α * x + (1 - α) * y) - c₂ * ((α * x + (1 - α) * y) * (α * x + (1 - α) * y)) -
    (α * (c₁ * x - c₂ * (x * x)) + (1 - α) * (c₁ * y - c₂ * (y * y))) =
    c₂ * α * (1 - α) * ((x - y) * (x - y)) by ring]

/-- Concrete `Fin 2` witness instantiating box bounds `a = (0, 2)`, `b = (3, 4)`, strictly
concave quadratic utilities `u₀(x) = 4 x - (1 / 2) x^2` and `u₁(x) = 6 x - x^2`, two-threshold
tariff rates `(pLow, pHigh) = (1, 5)`, market-clearing price `μ = 3 ∈ [1, 5]` meeting target
demand `G = 3` with interior coordinate `dStar 0 = 1` and boundary-clamped coordinate
`dStar 1 = 2`, box optimality, and global tariff-penalized welfare optimality. -/
theorem exists_separableTariff_witness_fin2 :
    ∃ (a b : Fin 2 → ℝ) (u L f : Fin 2 → ℝ → ℝ) (pLow pHigh G μ : ℝ) (dStar : Fin 2 → ℝ),
      (∀ k : Fin 2, a k ≤ b k) ∧
      (∀ k : Fin 2, StrictConcaveOn ℝ (Set.Icc (a k) (b k)) (u k)) ∧
      (∀ k : Fin 2, ∀ x ∈ Set.Icc (a k) (b k),
        HasDerivWithinAt (u k) (L k x) (Set.Icc (a k) (b k)) x) ∧
      (∀ k : Fin 2, ContinuousOn (L k) (Set.Icc (a k) (b k))) ∧
      (∀ k : Fin 2, Antitone (f k)) ∧
      (∀ k : Fin 2, ∀ x ∈ Set.Icc (a k) (b k), f k (L k x) = x) ∧
      pLow ≤ pHigh ∧ μ ∈ Set.Icc pLow pHigh ∧
      dStar = (fun k : Fin 2 ↦ clampBox (a k) (b k) (f k μ)) ∧
      dStar 0 = 1 ∧ dStar 1 = 2 ∧
      ∑ k : Fin 2, dStar k = G ∧
      G ∈ Set.Icc (∑ k : Fin 2, clampBox (a k) (b k) (f k pHigh))
        (∑ k : Fin 2, clampBox (a k) (b k) (f k pLow)) ∧
      (∃ μ₀ ∈ Set.Icc pLow pHigh, (∑ k : Fin 2, clampBox (a k) (b k) (f k μ₀)) = G) ∧
      (∀ μ' : ℝ, (∑ k : Fin 2, clampBox (a k) (b k) (f k μ')) = G →
        ∀ k : Fin 2, clampBox (a k) (b k) (f k μ') = dStar k) ∧
      twoThresholdCost pHigh pLow 0 = 0 ∧
      twoThresholdCost pHigh pLow 1 = 5 ∧
      twoThresholdCost pHigh pLow (-2) = -2 ∧
      IsMaxOn (fun d : Fin 2 → ℝ ↦ (∑ k : Fin 2, u k (d k)) - ∑ k : Fin 2, μ * d k)
        (Set.pi Set.univ (fun k : Fin 2 ↦ Set.Icc (a k) (b k))) dStar ∧
      (∀ d : Fin 2 → ℝ, d ∈ Set.pi Set.univ (fun k : Fin 2 ↦ Set.Icc (a k) (b k)) →
        IsMaxOn (fun q : Fin 2 → ℝ ↦ (∑ k : Fin 2, u k (q k)) - ∑ k : Fin 2, μ * q k)
          (Set.pi Set.univ (fun k : Fin 2 ↦ Set.Icc (a k) (b k))) d → d = dStar) ∧
      IsMaxOn (fun d : Fin 2 → ℝ ↦
          (∑ k : Fin 2, u k (d k)) - twoThresholdCost pHigh pLow ((∑ k : Fin 2, d k) - G))
        (Set.pi Set.univ (fun k : Fin 2 ↦ Set.Icc (a k) (b k))) dStar := by
  let a : Fin 2 → ℝ := ![0, 2]
  let b : Fin 2 → ℝ := ![3, 4]
  let u : Fin 2 → ℝ → ℝ :=
    fun k x ↦ if k = 0 then 4 * x - (1 / 2 : ℝ) * (x * x) else 6 * x - x * x
  let L : Fin 2 → ℝ → ℝ := fun k x ↦ if k = 0 then 4 - x else 6 - 2 * x
  let f : Fin 2 → ℝ → ℝ := fun k p ↦ if k = 0 then 4 - p else 3 - p / 2
  have hab : ∀ k : Fin 2, a k ≤ b k := by
    rw [Fin.forall_fin_two]
    exact ⟨by norm_num [a, b], by norm_num [a, b]⟩
  have hu : ∀ k : Fin 2, StrictConcaveOn ℝ (Set.Icc (a k) (b k)) (u k) := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · exact (quadConcaveOn_Icc (a := a 0) (b := b 0) (c₁ := 4) (c₂ := 1 / 2)
        (by norm_num)).congr (fun x _ ↦ by simp [u])
    · exact (quadConcaveOn_Icc (a := a 1) (b := b 1) (c₁ := 6) one_pos).congr
        (fun x _ ↦ by simp [u])
  have hL : ∀ k : Fin 2, ∀ x ∈ Set.Icc (a k) (b k),
      HasDerivWithinAt (u k) (L k x) (Set.Icc (a k) (b k)) x := by
    rw [Fin.forall_fin_two]
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · have hd0 : HasDerivAt (fun y : ℝ ↦ 4 * y - (1 / 2 : ℝ) * (y * y))
          (4 * 1 - (1 / 2 : ℝ) * (1 * x + x * 1)) x :=
        ((hasDerivAt_id x).const_mul 4).sub
          (((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ))
      have hd0' : HasDerivAt (fun y : ℝ ↦ 4 * y - (1 / 2 : ℝ) * (y * y)) (4 - x) x := by
        convert hd0 using 1
        ring
      exact hd0'.hasDerivWithinAt.congr (fun y _ ↦ by simp [u]) (by simp [u])
    · have hd1 : HasDerivAt (fun y : ℝ ↦ 6 * y - y * y) (6 * 1 - (1 * x + x * 1)) x :=
        ((hasDerivAt_id x).const_mul 6).sub ((hasDerivAt_id x).mul (hasDerivAt_id x))
      have hd1' : HasDerivAt (fun y : ℝ ↦ 6 * y - y * y) (6 - 2 * x) x := by
        convert hd1 using 1
        ring
      exact hd1'.hasDerivWithinAt.congr (fun y _ ↦ by simp [u]) (by simp [u])
  have hLc : ∀ k : Fin 2, ContinuousOn (L k) (Set.Icc (a k) (b k)) := by
    rw [Fin.forall_fin_two]
    have hc0 : ContinuousOn (fun x : ℝ ↦ 4 - x) (Set.Icc (a 0) (b 0)) :=
      continuousOn_const.sub continuousOn_id
    have hc1 : ContinuousOn (fun x : ℝ ↦ 6 - 2 * x) (Set.Icc (a 1) (b 1)) :=
      continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
    exact ⟨hc0.congr (fun x _ ↦ by simp [L]), hc1.congr (fun x _ ↦ by simp [L])⟩
  have hf : ∀ k : Fin 2, Antitone (f k) := by
    rw [Fin.forall_fin_two]
    refine ⟨fun p q hpq ↦ ?_, fun p q hpq ↦ ?_⟩
    · simp only [f, ↓reduceIte]; linarith
    · simp only [f, Fin.reduceEq, ↓reduceIte]; linarith
  have hf_cont : ∀ k : Fin 2, Continuous (f k) := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · exact (continuous_const.sub continuous_id : Continuous (fun p : ℝ ↦ 4 - p)).congr
        (fun p ↦ by simp [f])
    · exact (continuous_const.sub (continuous_id.div_const 2) :
        Continuous (fun p : ℝ ↦ 3 - p / 2)).congr (fun p ↦ by simp [f])
  have hfL : ∀ k : Fin 2, ∀ x ∈ Set.Icc (a k) (b k), f k (L k x) = x := by
    rw [Fin.forall_fin_two]
    refine ⟨fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · simp only [f, L, ↓reduceIte]; ring
    · simp only [f, L, Fin.reduceEq, ↓reduceIte]; ring
  let dResp : Fin 2 → ℝ → ℝ := fun k p ↦ clampBox (a k) (b k) (f k p)
  have hdResp_anti : ∀ k : Fin 2, Antitone (dResp k) :=
    fun k ↦ antitone_clampBox_comp (hf k) (hab k)
  have hdResp_cont : ∀ k : Fin 2, Continuous (dResp k) :=
    fun k ↦ continuous_clampBox_comp (hf_cont k)
  let D : ℝ → ℝ := fun p ↦ ∑ k : Fin 2, dResp k p
  have hD_cont : Continuous D :=
    ((hdResp_cont 0).add (hdResp_cont 1)).congr (fun p ↦ by simp [D, Fin.sum_univ_two])
  have hD_anti : Antitone D :=
    fun p q hpq ↦ Finset.sum_le_sum fun k _ ↦ hdResp_anti k hpq
  have hD5 : D 5 = 2 := by
    simp [D, dResp, Fin.sum_univ_two, a, b, f]
    norm_num
  have hD1 : D 1 = 11 / 2 := by
    simp [D, dResp, Fin.sum_univ_two, a, b, f]
    norm_num
  have hG_mem : (3 : ℝ) ∈ Set.Icc (D 5) (D 1) := by
    rw [hD5, hD1]
    exact ⟨by norm_num, by norm_num⟩
  have hroot := exists_antitone_root_Icc (by norm_num : (1 : ℝ) ≤ 5) hD_cont hD_anti hG_mem
  let dStar : Fin 2 → ℝ := fun k ↦ dResp k 3
  have hd0 : dStar 0 = 1 := by
    simp [dStar, dResp, a, b, f]
    norm_num
  have hd1 : dStar 1 = 2 := by
    simp [dStar, dResp, a, b, f]
    norm_num
  have hsum_d : ∑ k : Fin 2, dStar k = 3 := by
    rw [Fin.sum_univ_two, hd0, hd1]
    norm_num
  have hsummand_uniq : ∀ μ' : ℝ, (∑ k : Fin 2, dResp k μ') = 3 →
      ∀ k : Fin 2, dResp k μ' = dStar k :=
    fun μ' hsum' ↦ antitone_sum_summand_eq_of_sum_eq hdResp_anti (hsum'.trans hsum_d.symm)
  have hc0 : twoThresholdCost 5 1 0 = 0 := by simp
  have hc1 : twoThresholdCost 5 1 1 = 5 := by simp
  have hcm2 : twoThresholdCost 5 1 (-2) = -2 := by
    rw [twoThresholdCost_apply, twoThresholdRate_apply]
    split_ifs <;> linarith
  have hbox_max : IsMaxOn (fun d : Fin 2 → ℝ ↦ (∑ k : Fin 2, u k (d k)) - ∑ k : Fin 2, 3 * d k)
      (Set.pi Set.univ (fun k : Fin 2 ↦ Set.Icc (a k) (b k))) dStar :=
    sum_sub_sum_mul_le_clampBox hab hu hL hLc hf hfL (fun _ ↦ 3)
  have hbox_uniq : ∀ d : Fin 2 → ℝ,
      d ∈ Set.pi Set.univ (fun k : Fin 2 ↦ Set.Icc (a k) (b k)) →
      IsMaxOn (fun q : Fin 2 → ℝ ↦ (∑ k : Fin 2, u k (q k)) - ∑ k : Fin 2, 3 * q k)
        (Set.pi Set.univ (fun k : Fin 2 ↦ Set.Icc (a k) (b k))) d → d = dStar :=
    fun d hd hmax ↦ eq_clampBox_of_isMaxOn_sum_sub hab hu hL hLc hf hfL (fun _ ↦ 3) hd hmax
  have hwelfare_max : IsMaxOn (fun d : Fin 2 → ℝ ↦
      (∑ k : Fin 2, u k (d k)) - twoThresholdCost 5 1 ((∑ k : Fin 2, d k) - 3))
      (Set.pi Set.univ (fun k : Fin 2 ↦ Set.Icc (a k) (b k))) dStar := by
    intro d hd
    change (∑ k : Fin 2, u k (d k)) - twoThresholdCost 5 1 ((∑ k : Fin 2, d k) - 3) ≤
      (∑ k : Fin 2, u k (dStar k)) - twoThresholdCost 5 1 ((∑ k : Fin 2, dStar k) - 3)
    have hbox_le := hbox_max hd
    change (∑ k : Fin 2, u k (d k)) - ∑ k : Fin 2, 3 * d k ≤
      (∑ k : Fin 2, u k (dStar k)) - ∑ k : Fin 2, 3 * dStar k at hbox_le
    have hsub_le := mul_sub_le_twoThresholdCost_sub (pHigh := 5) (pLow := 1) (z₀ := 0) (μ := 3)
      (by norm_num) (fun h ↦ absurd h (lt_irrefl 0))
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (fun h ↦ absurd h (lt_irrefl 0))
      ((∑ k : Fin 2, d k) - 3)
    rw [hsum_d, sub_self, hc0, sub_zero]
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hbox_le
    linarith
  exact ⟨a, b, u, L, f, 1, 5, 3, 3, dStar, hab, hu, hL, hLc, hf, hfL,
    by norm_num, ⟨by norm_num, by norm_num⟩, rfl, hd0, hd1, hsum_d, hG_mem, hroot,
    hsummand_uniq, hc0, hc1, hcm2, hbox_max, hbox_uniq, hwelfare_max⟩

end Witness

end PaperLib.SeparableTariff
