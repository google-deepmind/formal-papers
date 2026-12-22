/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.Floor
import TauCeti.Analysis.Convex.Alexandrov

/-!
# One-Dimensional Convex Subdifferentials, Derivatives, and Convex Envelopes

Theory of one-dimensional real convex functions, covering almost-everywhere differentiability,
first-order contact optimality, derivative constancy on linearity intervals and martingale
barycenters, one-sided slope derivatives with Borel measurability, and lower semicontinuous
convex envelopes on `ℝ`:

1. **Almost-everywhere differentiability (`Convex.ae_differentiableAt_of_convexOn`)**: every
   convex function `ψ : ℝ → ℝ` on `Set.univ` is differentiable almost everywhere with respect to
   any additive Haar measure `μ` on `ℝ`, Lebesgue `volume`, and any measure `ν ≪ volume`.
2. **First-order contact optimality**:
   * `Convex.deriv_eq_of_le_of_eq`: if `g ≤ ψ` everywhere on `ℝ`, `g y₀ = ψ y₀`, and both are
     differentiable at `y₀`, then `deriv g y₀ = deriv ψ y₀`.
   * `Convex.differentiableAt_and_deriv_eq_of_convexOn_le_of_eq`: if a convex function `c` is
     majorized by `η` with `c y₀ = η y₀` and `DifferentiableAt ℝ η y₀`, then `c` is
     differentiable at `y₀` with `deriv c y₀ = deriv η y₀`.
   * `Convex.eq_of_strictConvexOn_deriv_eq`: `deriv c` is injective on differentiability points of
     a strictly convex function `c`.
3. **Linearity intervals and martingale barycenters**:
   * `Convex.eq_affine_on_Icc_of_convexOn_of_deriv_eq` and
     `Convex.deriv_eq_of_convexOn_of_le_of_deriv_eq`: equal derivatives at `y₁ ≤ y₂` force `ψ` to
     be affine with constant derivative throughout `Set.Icc y₁ y₂`.
   * `Convex.ae_deriv_eq_deriv_center_of_integral_id_eq` and
     `Convex.ae_deriv_eq_deriv_barycenter_of_integral_id_eq`: if `κ` is a probability measure with
     barycenter `x` such that `deriv ψ y = m` for `κ`-almost every `y`, then `ψ` is differentiable
     at `x` with `deriv ψ x = m`.
4. **One-sided slope derivatives and Borel measurability**:
   * `Convex.rightDeriv1D` and `Convex.leftDeriv1D` defined via `sInf` and `sSup` of secant slopes,
     with `_def` and `_apply` lemmas, supporting-line inequalities
     (`Convex.le_add_rightDeriv1D_mul`, `Convex.le_add_leftDeriv1D_mul`), subgradient interval
     characterization (`Convex.forall_le_add_mul_iff`), secant-limit representations, and joint
     Borel measurability (`Convex.measurable_rightDeriv1D`, `Convex.measurable_leftDeriv1D`).
5. **Lower semicontinuous convex envelope (`Convex.lscConvexEnvelope1D`)**:
   * Pointwise supremum over `EReal` of all affine minorants `t ↦ a * t + b`, with monotonicity,
     pointwise domination, lower semicontinuity, convexity of the `.toReal` locus, and Fatou-type
     `limsup` inequality (`Convex.limsup_lscConvexEnvelope1D_le`).
6. **Examples**: exact one-sided derivatives and non-differentiability of `abs` at `0`, and
   closed-form evaluation of `Convex.lscConvexEnvelope1D` for the non-convex double-well
   potential `t ↦ (t ^ 2 - 1) ^ 2`.

## Main declarations

* `Convex.ae_differentiableAt_of_convexOn`, `Convex.ae_differentiableAt_volume_of_convexOn`,
  `Convex.ae_differentiableAt_of_convexOn_of_ac`.
* `Convex.deriv_eq_of_le_of_eq`, `Convex.differentiableAt_and_deriv_eq_of_convexOn_le_of_eq`,
  `Convex.eq_of_strictConvexOn_deriv_eq`.
* `Convex.eq_affine_on_Icc_of_convexOn_of_deriv_eq`,
  `Convex.deriv_eq_of_convexOn_of_le_of_deriv_eq`,
  `Convex.ae_deriv_eq_deriv_center_of_integral_id_eq`,
  `Convex.ae_deriv_eq_deriv_barycenter_of_integral_id_eq`.
* `Convex.rightDeriv1D`, `Convex.rightDeriv1D_def`, `Convex.rightDeriv1D_apply`,
  `Convex.leftDeriv1D`, `Convex.leftDeriv1D_def`, `Convex.leftDeriv1D_apply`,
  `Convex.rightDeriv1D_eq_derivWithin`, `Convex.leftDeriv1D_eq_derivWithin`,
  `Convex.leftDeriv1D_le_rightDeriv1D`, `Convex.le_add_rightDeriv1D_mul`,
  `Convex.le_add_leftDeriv1D_mul`, `Convex.forall_le_add_mul_iff`,
  `Convex.tendsto_secant_rightDeriv1D`, `Convex.tendsto_secant_leftDeriv1D`,
  `Convex.measurable_rightDeriv1D`, `Convex.measurable_leftDeriv1D`.
* `Convex.lscConvexEnvelope1D`, `Convex.lscConvexEnvelope1D_def`,
  `Convex.lscConvexEnvelope1D_apply`, `Convex.lscConvexEnvelope1D_mono`,
  `Convex.lscConvexEnvelope1D_le`, `Convex.affine_le_lscConvexEnvelope1D`,
  `Convex.lowerSemicontinuous_lscConvexEnvelope1D`, `Convex.convexOn_toReal_lscConvexEnvelope1D`,
  `Convex.convexOn_toReal_lscConvexEnvelope1D_of_nonneg`, `Convex.limsup_lscConvexEnvelope1D_le`,
  `Convex.limsup_lscConvexEnvelope1D_le_of_ne_top`.
* `Convex.rightDeriv1D_abs_zero`, `Convex.leftDeriv1D_abs_zero`,
  `Convex.not_differentiableAt_abs_zero`, `Convex.differentiableAt_abs_of_ne_zero`,
  `Convex.not_convexOn_doubleWell`, `Convex.lscConvexEnvelope1D_doubleWell_of_mem_Icc`,
  `Convex.lscConvexEnvelope1D_doubleWell_of_one_le_abs`.

## Axioms

All results in this module are proved under the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## References

* Tongseok Lim, *Optimal exercise decision of American options under model uncertainty*,
  arXiv:2310.14473 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Convex

/-! ### 1. Almost-everywhere differentiability on `ℝ` -/

/-- A convex function `ψ : ℝ → ℝ` on `Set.univ` is differentiable almost everywhere with respect
to any additive Haar measure `μ` on `ℝ`. -/
theorem ae_differentiableAt_of_convexOn {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (μ : Measure ℝ) [Measure.IsAddHaarMeasure μ] :
    ∀ᵐ y ∂μ, DifferentiableAt ℝ ψ y := by
  filter_upwards [hψ.ae_differentiableAt_of_mem (μ := μ)] with y hy
  exact hy (Set.mem_univ y)

/-- A convex function `ψ : ℝ → ℝ` on `Set.univ` is Lebesgue almost everywhere differentiable. -/
theorem ae_differentiableAt_volume_of_convexOn {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) :
    ∀ᵐ y ∂(volume : Measure ℝ), DifferentiableAt ℝ ψ y :=
  ae_differentiableAt_of_convexOn hψ volume

/-- A convex function `ψ : ℝ → ℝ` on `Set.univ` is differentiable almost everywhere with respect
to any Borel measure `ν` absolutely continuous with respect to Lebesgue `volume`. -/
theorem ae_differentiableAt_of_convexOn_of_ac {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    {ν : Measure ℝ} (hν : ν ≪ (volume : Measure ℝ)) :
    ∀ᵐ y ∂ν, DifferentiableAt ℝ ψ y :=
  hν (ae_differentiableAt_volume_of_convexOn hψ)

/-! ### 2. Contact and majorization first-order optimality -/

/-- If `g ≤ ψ` everywhere on `ℝ` with equality at `y₀`, and both `g` and `ψ` are differentiable
at `y₀`, then `deriv g y₀ = deriv ψ y₀`. -/
theorem deriv_eq_of_le_of_eq {g ψ : ℝ → ℝ} {y₀ : ℝ}
    (hle : ∀ y : ℝ, g y ≤ ψ y) (heq : g y₀ = ψ y₀)
    (hg : DifferentiableAt ℝ g y₀) (hψ : DifferentiableAt ℝ ψ y₀) :
    deriv g y₀ = deriv ψ y₀ := by
  have hmin : IsLocalMin (fun y ↦ ψ y - g y) y₀ :=
    Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [heq, sub_self]
      exact sub_nonneg.mpr (hle y)
  have h0 : deriv (ψ - g) y₀ = 0 := hmin.deriv_eq_zero
  rw [deriv_sub hψ hg, sub_eq_zero] at h0
  exact h0.symm

/-- If a convex function `c : ℝ → ℝ` is majorized by `η : ℝ → ℝ` on `ℝ` with `c y₀ = η y₀` and
`η` is differentiable at `y₀`, then `c` is differentiable at `y₀` with `deriv c y₀ = deriv η y₀`. -/
theorem differentiableAt_and_deriv_eq_of_convexOn_le_of_eq {c η : ℝ → ℝ} {y₀ : ℝ}
    (hc : ConvexOn ℝ Set.univ c) (hle : ∀ y : ℝ, c y ≤ η y) (heq : c y₀ = η y₀)
    (hη : DifferentiableAt ℝ η y₀) :
    DifferentiableAt ℝ c y₀ ∧ deriv c y₀ = deriv η y₀ := by
  have hy₀ : y₀ ∈ interior (Set.univ : Set ℝ) := by simp
  have hR : HasDerivWithinAt c (derivWithin c (Set.Ioi y₀) y₀) (Set.Ioi y₀) y₀ :=
    hc.hasDerivWithinAt_rightDeriv_of_mem_interior hy₀
  have hL : HasDerivWithinAt c (derivWithin c (Set.Iio y₀) y₀) (Set.Iio y₀) y₀ :=
    hc.hasDerivWithinAt_leftDeriv_of_mem_interior hy₀
  have hLR : derivWithin c (Set.Iio y₀) y₀ ≤ derivWithin c (Set.Ioi y₀) y₀ :=
    hc.leftDeriv_le_rightDeriv_of_mem_interior hy₀
  have hR_le : derivWithin c (Set.Ioi y₀) y₀ ≤ deriv η y₀ := by
    have hlim : Filter.Tendsto (slope η y₀) (nhdsWithin y₀ (Set.Ioi y₀)) (nhds (deriv η y₀)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp
        hη.hasDerivAt.hasDerivWithinAt
    have hstep : Filter.Tendsto (fun n : ℕ ↦ y₀ + 1 / ((n : ℝ) + 1))
        Filter.atTop (nhdsWithin y₀ (Set.Ioi y₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · simpa using (tendsto_const_nhds (x := y₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_Ioi, lt_add_iff_pos_right, one_div, inv_pos]
        positivity
    refine le_of_tendsto_of_tendsto tendsto_const_nhds (hlim.comp hstep)
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hy : y₀ < y₀ + 1 / ((n : ℝ) + 1) := by
      simp only [lt_add_iff_pos_right, one_div, inv_pos]
      positivity
    have h1 := hc.rightDeriv_le_slope_of_mem_interior hy₀ (Set.mem_univ _) hy
    have h2 : slope c y₀ (y₀ + 1 / ((n : ℝ) + 1)) ≤ slope η y₀ (y₀ + 1 / ((n : ℝ) + 1)) := by
      rw [slope_def_field, slope_def_field, heq]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hle _) (η y₀)) (sub_nonneg.mpr hy.le)
    exact h1.trans h2
  have hle_L : deriv η y₀ ≤ derivWithin c (Set.Iio y₀) y₀ := by
    have hlim : Filter.Tendsto (slope η y₀) (nhdsWithin y₀ (Set.Iio y₀)) (nhds (deriv η y₀)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.mpr le_rfl)).mp
        hη.hasDerivAt.hasDerivWithinAt
    have hstep : Filter.Tendsto (fun n : ℕ ↦ y₀ - 1 / ((n : ℝ) + 1))
        Filter.atTop (nhdsWithin y₀ (Set.Iio y₀)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
      · simpa using (tendsto_const_nhds (x := y₀)).sub tendsto_one_div_add_atTop_nhds_zero_nat
      · simp only [Set.mem_Iio, sub_lt_self_iff, one_div, inv_pos]
        positivity
    refine le_of_tendsto_of_tendsto (hlim.comp hstep) tendsto_const_nhds
      (Filter.Eventually.of_forall fun n ↦ ?_)
    have hy : y₀ - 1 / ((n : ℝ) + 1) < y₀ := by
      simp only [sub_lt_self_iff, one_div, inv_pos]
      positivity
    have h1 := hc.slope_le_leftDeriv_of_mem_interior (Set.mem_univ _) hy₀ hy
    rw [slope_comm c] at h1
    have h2 : slope η y₀ (y₀ - 1 / ((n : ℝ) + 1)) ≤ slope c y₀ (y₀ - 1 / ((n : ℝ) + 1)) := by
      rw [slope_comm η, slope_comm c, slope_def_field, slope_def_field, heq]
      exact div_le_div_of_nonneg_right (sub_le_sub_left (hle _) (η y₀)) (sub_nonneg.mpr hy.le)
    exact h2.trans h1
  have hR_eq : derivWithin c (Set.Ioi y₀) y₀ = deriv η y₀ := le_antisymm hR_le (hle_L.trans hLR)
  have hL_eq : derivWithin c (Set.Iio y₀) y₀ = deriv η y₀ := le_antisymm (hLR.trans hR_le) hle_L
  rw [hR_eq] at hR
  rw [hL_eq] at hL
  have hL_sl := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.mpr le_rfl)).mp hL
  have hR_sl := (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp hR
  have hcompl : ({y₀}ᶜ : Set ℝ) = Set.Iio y₀ ∪ Set.Ioi y₀ := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hsl : Filter.Tendsto (slope c y₀) (nhdsWithin y₀ {y₀}ᶜ) (nhds (deriv η y₀)) := by
    rw [hcompl, nhdsWithin_union]
    exact hL_sl.sup hR_sl
  have hhas : HasDerivAt c (deriv η y₀) y₀ := hasDerivAt_iff_tendsto_slope.mpr hsl
  exact ⟨hhas.differentiableAt, hhas.deriv⟩

/-- The derivative of a strictly convex function `c : ℝ → ℝ` on `Set.univ` is injective on its
differentiability locus. -/
theorem eq_of_strictConvexOn_deriv_eq {c : ℝ → ℝ} {y₁ y₂ : ℝ}
    (hc : StrictConvexOn ℝ Set.univ c)
    (h₁ : DifferentiableAt ℝ c y₁) (h₂ : DifferentiableAt ℝ c y₂)
    (hderiv : deriv c y₁ = deriv c y₂) :
    y₁ = y₂ := by
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · have hlt₁ := hc.deriv_lt_slope (Set.mem_univ y₁) (Set.mem_univ y₂) hlt h₁
    have hlt₂ := hc.slope_lt_deriv (Set.mem_univ y₁) (Set.mem_univ y₂) hlt h₂
    linarith
  · rfl
  · have hlt₁ := hc.deriv_lt_slope (Set.mem_univ y₂) (Set.mem_univ y₁) hgt h₂
    have hlt₂ := hc.slope_lt_deriv (Set.mem_univ y₂) (Set.mem_univ y₁) hgt h₁
    linarith

/-! ### 3. Constancy on linearity intervals and martingale barycenters -/

private theorem support_line_le_of_convexOn_differentiableAt {ψ : ℝ → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) {y₀ : ℝ} (hy₀ : DifferentiableAt ℝ ψ y₀) (t : ℝ) :
    ψ y₀ + deriv ψ y₀ * (t - y₀) ≤ ψ t := by
  rcases lt_trichotomy y₀ t with hlt | rfl | hgt
  · have hsl := hψ.deriv_le_slope (Set.mem_univ y₀) (Set.mem_univ t) hlt hy₀
    rw [slope_def_field] at hsl
    have hpos : 0 < t - y₀ := sub_pos.mpr hlt
    have hmul := (le_div_iff₀ hpos).mp hsl
    linarith
  · simp
  · have hsl := hψ.slope_le_deriv (Set.mem_univ t) (Set.mem_univ y₀) hgt hy₀
    rw [slope_def_field] at hsl
    have hpos : 0 < y₀ - t := sub_pos.mpr hgt
    have hmul := (div_le_iff₀ hpos).mp hsl
    linarith

/-- If a convex function `ψ : ℝ → ℝ` on `Set.univ` is differentiable at `y₁` and `y₂` with
`deriv ψ y₁ = deriv ψ y₂`, then `ψ` coincides with the affine supporting line through `y₁` on
all of `Set.Icc y₁ y₂`. -/
theorem eq_affine_on_Icc_of_convexOn_of_deriv_eq {ψ : ℝ → ℝ} {y₁ y₂ x : ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ)
    (hy₁ : DifferentiableAt ℝ ψ y₁) (hy₂ : DifferentiableAt ℝ ψ y₂)
    (hderiv : deriv ψ y₁ = deriv ψ y₂) (hx : x ∈ Set.Icc y₁ y₂) :
    ψ x = ψ y₁ + deriv ψ y₁ * (x - y₁) := by
  have hlower : ψ y₁ + deriv ψ y₁ * (x - y₁) ≤ ψ x :=
    support_line_le_of_convexOn_differentiableAt hψ hy₁ x
  have hy₂_ge : ψ y₁ + deriv ψ y₁ * (y₂ - y₁) ≤ ψ y₂ :=
    support_line_le_of_convexOn_differentiableAt hψ hy₁ y₂
  have hy₁_ge : ψ y₂ + deriv ψ y₂ * (y₁ - y₂) ≤ ψ y₁ :=
    support_line_le_of_convexOn_differentiableAt hψ hy₂ y₁
  have hy₂_eq : ψ y₂ = ψ y₁ + deriv ψ y₁ * (y₂ - y₁) := by
    rw [← hderiv] at hy₁_ge
    linarith
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hlt
  · have hxeq : x = y₁ := le_antisymm hx.2 hx.1
    subst hxeq
    simp
  · set θ : ℝ := (x - y₁) / (y₂ - y₁)
    have hpos : 0 < y₂ - y₁ := sub_pos.mpr hlt
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hx.1) hpos.le
    have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hx.2 y₁)
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have hcomb : (1 - θ) • y₁ + θ • y₂ = x := by
      dsimp only [θ, smul_eq_mul]
      field_simp [hpos.ne']
      ring
    have hconv := hψ.2 (Set.mem_univ y₁) (Set.mem_univ y₂) h1θ hθ0 (sub_add_cancel 1 θ)
    rw [hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hupper : ψ x ≤ ψ y₁ + deriv ψ y₁ * (x - y₁) := by
      have hθmul : θ * (y₂ - y₁) = x - y₁ := div_mul_cancel₀ (x - y₁) hpos.ne'
      calc
        ψ x ≤ (1 - θ) * ψ y₁ + θ * ψ y₂ := hconv
        _ = (1 - θ) * ψ y₁ + θ * (ψ y₁ + deriv ψ y₁ * (y₂ - y₁)) := by rw [hy₂_eq]
        _ = ψ y₁ + deriv ψ y₁ * (θ * (y₂ - y₁)) := by ring
        _ = ψ y₁ + deriv ψ y₁ * (x - y₁) := by rw [hθmul]
    exact le_antisymm hupper hlower

/-- If a convex function `ψ : ℝ → ℝ` on `Set.univ` has `y₁ ≤ x ≤ y₂`, `DifferentiableAt ℝ ψ y₁`,
`DifferentiableAt ℝ ψ y₂`, and `deriv ψ y₁ = deriv ψ y₂`, then `ψ` is differentiable at `x` with
`deriv ψ x = deriv ψ y₁`. -/
theorem deriv_eq_of_convexOn_of_le_of_deriv_eq {ψ : ℝ → ℝ} {y₁ y₂ x : ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) (hy₁x : y₁ ≤ x) (hxy₂ : x ≤ y₂)
    (hy₁ : DifferentiableAt ℝ ψ y₁) (hy₂ : DifferentiableAt ℝ ψ y₂)
    (hderiv : deriv ψ y₁ = deriv ψ y₂) :
    DifferentiableAt ℝ ψ x ∧ deriv ψ x = deriv ψ y₁ := by
  rcases eq_or_lt_of_le hy₁x with rfl | hlt₁
  · exact ⟨hy₁, rfl⟩
  · rcases eq_or_lt_of_le hxy₂ with rfl | hlt₂
    · exact ⟨hy₂, hderiv.symm⟩
    · let g : ℝ → ℝ := fun t ↦ ψ y₁ + deriv ψ y₁ * (t - y₁)
      have hev : ψ =ᶠ[nhds x] g := by
        filter_upwards [Ioo_mem_nhds hlt₁ hlt₂] with t ht
        exact eq_affine_on_Icc_of_convexOn_of_deriv_eq hψ hy₁ hy₂ hderiv (Ioo_subset_Icc_self ht)
      have hg_has : HasDerivAt g (deriv ψ y₁) x := by
        simpa [g] using ((hasDerivAt_id x).sub_const y₁ |>.const_mul (deriv ψ y₁)).const_add (ψ y₁)
      refine ⟨hev.differentiableAt_iff.mpr hg_has.differentiableAt, ?_⟩
      rw [hev.deriv_eq, hg_has.deriv]

/-- Martingale barycenter derivative constancy: if `ψ : ℝ → ℝ` is convex on `Set.univ`, `κ` is a
probability measure on `ℝ` with `Integrable id κ` and `∫ y, y ∂κ = x`, and `κ`-almost surely
`ψ` is differentiable with `deriv ψ y = m`, then `ψ` is differentiable at `x` with
`deriv ψ x = m`. -/
theorem ae_deriv_eq_deriv_center_of_integral_id_eq {ψ : ℝ → ℝ} {κ : Measure ℝ}
    [IsProbabilityMeasure κ] {x m : ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) (hint : Integrable id κ) (hbary : ∫ y, y ∂κ = x)
    (hae : ∀ᵐ y ∂κ, DifferentiableAt ℝ ψ y ∧ deriv ψ y = m) :
    DifferentiableAt ℝ ψ x ∧ deriv ψ x = m := by
  have hint' : Integrable (fun y : ℝ ↦ y) κ := hint
  have hsub_int : Integrable (fun y : ℝ ↦ y - x) κ := hint'.sub (integrable_const x)
  have hsub_zero : ∫ y : ℝ, (y - x) ∂κ = 0 := by
    rw [integral_sub hint' (integrable_const x), integral_const]
    simp [hbary]
  by_cases hdirac : ∀ᵐ y ∂κ, y = x
  · obtain ⟨y, ⟨hdiff, hdm⟩, rfl⟩ := (hae.and hdirac).exists
    exact ⟨hdiff, hdm⟩
  · have hex_lt : ∃ y₁ : ℝ, (DifferentiableAt ℝ ψ y₁ ∧ deriv ψ y₁ = m) ∧ y₁ < x := by
      by_contra! hall
      have hnonneg : 0 ≤ᵐ[κ] fun y : ℝ ↦ y - x := by
        filter_upwards [hae] with y hy
        exact sub_nonneg.mpr (hall y hy)
      have hae0 : (fun y : ℝ ↦ y - x) =ᵐ[κ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hsub_int).mp hsub_zero
      apply hdirac
      filter_upwards [hae0] with y hy
      exact sub_eq_zero.mp hy
    have hex_gt : ∃ y₂ : ℝ, (DifferentiableAt ℝ ψ y₂ ∧ deriv ψ y₂ = m) ∧ x < y₂ := by
      by_contra! hall
      have hneg_int : Integrable (fun y : ℝ ↦ x - y) κ := (integrable_const x).sub hint'
      have hneg_zero : ∫ y : ℝ, (x - y) ∂κ = 0 := by
        rw [integral_sub (integrable_const x) hint', integral_const]
        simp [hbary]
      have hnonneg : 0 ≤ᵐ[κ] fun y : ℝ ↦ x - y := by
        filter_upwards [hae] with y hy
        exact sub_nonneg.mpr (hall y hy)
      have hae0 : (fun y : ℝ ↦ x - y) =ᵐ[κ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonneg hneg_int).mp hneg_zero
      apply hdirac
      filter_upwards [hae0] with y hy
      exact (sub_eq_zero.mp hy).symm
    obtain ⟨y₁, ⟨hd₁, hm₁⟩, hy₁x⟩ := hex_lt
    obtain ⟨y₂, ⟨hd₂, hm₂⟩, hxy₂⟩ := hex_gt
    obtain ⟨hdx, hder⟩ := deriv_eq_of_convexOn_of_le_of_deriv_eq hψ hy₁x.le hxy₂.le hd₁ hd₂
      (hm₁.trans hm₂.symm)
    exact ⟨hdx, hder.trans hm₁⟩

/-- Under the hypotheses of `Convex.ae_deriv_eq_deriv_center_of_integral_id_eq`, `deriv ψ y`
equals `deriv ψ x` for `κ`-almost every `y`. -/
theorem ae_deriv_eq_deriv_barycenter_of_integral_id_eq {ψ : ℝ → ℝ} {κ : Measure ℝ}
    [IsProbabilityMeasure κ] {x m : ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) (hint : Integrable id κ) (hbary : ∫ y, y ∂κ = x)
    (hae : ∀ᵐ y ∂κ, DifferentiableAt ℝ ψ y ∧ deriv ψ y = m) :
    ∀ᵐ y ∂κ, deriv ψ y = deriv ψ x := by
  have hcenter := ae_deriv_eq_deriv_center_of_integral_id_eq hψ hint hbary hae
  filter_upwards [hae] with y hy
  exact hy.2.trans hcenter.2.symm

/-! ### 4. One-sided slope derivatives and Borel measurability -/

/-- Right-hand slope derivative of `H : ℝ → ℝ` at `x : ℝ`, defined as the infimum of forward
secant slopes `(H y - H x) / (y - x)` for `y > x`. -/
@[expose] noncomputable def rightDeriv1D (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun y ↦ (H y - H x) / (y - x)) '' Set.Ioi x)

/-- Unapplied definitional equation for `Convex.rightDeriv1D`. -/
theorem rightDeriv1D_def (H : ℝ → ℝ) :
    rightDeriv1D H = fun x ↦ sInf ((fun y ↦ (H y - H x) / (y - x)) '' Set.Ioi x) :=
  rfl

/-- Applied definitional equation for `Convex.rightDeriv1D`. -/
theorem rightDeriv1D_apply (H : ℝ → ℝ) (x : ℝ) :
    rightDeriv1D H x = sInf ((fun y ↦ (H y - H x) / (y - x)) '' Set.Ioi x) :=
  rfl

/-- Left-hand slope derivative of `H : ℝ → ℝ` at `x : ℝ`, defined as the supremum of backward
secant slopes `(H y - H x) / (y - x)` for `y < x`. -/
@[expose] noncomputable def leftDeriv1D (H : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup ((fun y ↦ (H y - H x) / (y - x)) '' Set.Iio x)

/-- Unapplied definitional equation for `Convex.leftDeriv1D`. -/
theorem leftDeriv1D_def (H : ℝ → ℝ) :
    leftDeriv1D H = fun x ↦ sSup ((fun y ↦ (H y - H x) / (y - x)) '' Set.Iio x) :=
  rfl

/-- Applied definitional equation for `Convex.leftDeriv1D`. -/
theorem leftDeriv1D_apply (H : ℝ → ℝ) (x : ℝ) :
    leftDeriv1D H x = sSup ((fun y ↦ (H y - H x) / (y - x)) '' Set.Iio x) :=
  rfl

/-- For a convex function `H : ℝ → ℝ` on `Set.univ`, `rightDeriv1D H x` coincides with
`derivWithin H (Set.Ioi x) x`. -/
theorem rightDeriv1D_eq_derivWithin {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (x : ℝ) :
    rightDeriv1D H x = derivWithin H (Set.Ioi x) x := by
  have h := hH.rightDeriv_eq_sInf_slope_of_mem_interior (x := x) (by simp)
  have hset : {y : ℝ | y ∈ (Set.univ : Set ℝ) ∧ x < y} = Set.Ioi x := by
    ext y
    simp
  rw [h, hset, rightDeriv1D_apply]
  congr 1
  ext r
  simp [slope_def_field]

/-- For a convex function `H : ℝ → ℝ` on `Set.univ`, `leftDeriv1D H x` coincides with
`derivWithin H (Set.Iio x) x`. -/
theorem leftDeriv1D_eq_derivWithin {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (x : ℝ) :
    leftDeriv1D H x = derivWithin H (Set.Iio x) x := by
  have h := hH.leftDeriv_eq_sSup_slope_of_mem_interior (x := x) (by simp)
  have hset : {y : ℝ | y ∈ (Set.univ : Set ℝ) ∧ y < x} = Set.Iio x := by
    ext y
    simp
  rw [h, hset, leftDeriv1D_apply]
  congr 1
  ext r
  simp [slope_def_field]

/-- For a convex function `H : ℝ → ℝ` on `Set.univ`, `leftDeriv1D H x ≤ rightDeriv1D H x`. -/
theorem leftDeriv1D_le_rightDeriv1D {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (x : ℝ) :
    leftDeriv1D H x ≤ rightDeriv1D H x := by
  rw [leftDeriv1D_eq_derivWithin hH, rightDeriv1D_eq_derivWithin hH]
  exact hH.leftDeriv_le_rightDeriv_of_mem_interior (by simp)

/-- Supporting-line inequality for `Convex.rightDeriv1D` on a convex function `H : ℝ → ℝ`. -/
theorem le_add_rightDeriv1D_mul {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (x y : ℝ) :
    H x + rightDeriv1D H x * (y - x) ≤ H y := by
  rw [rightDeriv1D_eq_derivWithin hH]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsl := hH.rightDeriv_le_slope_of_mem_interior (by simp) (Set.mem_univ y) hlt
    rw [slope_def_field] at hsl
    have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hsl
    linarith
  · simp
  · have hsl₁ := hH.slope_le_leftDeriv_of_mem_interior (Set.mem_univ y) (by simp) hgt
    have hsl₂ := hH.leftDeriv_le_rightDeriv_of_mem_interior (x := x) (by simp)
    have hsl : slope H y x ≤ derivWithin H (Set.Ioi x) x := hsl₁.trans hsl₂
    rw [slope_def_field] at hsl
    have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp hsl
    linarith

/-- Supporting-line inequality for `Convex.leftDeriv1D` on a convex function `H : ℝ → ℝ`. -/
theorem le_add_leftDeriv1D_mul {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (x y : ℝ) :
    H x + leftDeriv1D H x * (y - x) ≤ H y := by
  rw [leftDeriv1D_eq_derivWithin hH]
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsl₁ := hH.leftDeriv_le_rightDeriv_of_mem_interior (x := x) (by simp)
    have hsl₂ := hH.rightDeriv_le_slope_of_mem_interior (by simp) (Set.mem_univ y) hlt
    have hsl : derivWithin H (Set.Iio x) x ≤ slope H x y := hsl₁.trans hsl₂
    rw [slope_def_field] at hsl
    have hmul := (le_div_iff₀ (sub_pos.mpr hlt)).mp hsl
    linarith
  · simp
  · have hsl := hH.slope_le_leftDeriv_of_mem_interior (Set.mem_univ y) (by simp) hgt
    rw [slope_def_field] at hsl
    have hmul := (div_le_iff₀ (sub_pos.mpr hgt)).mp hsl
    linarith

/-- Characterization of 1D subgradients of a convex function `H : ℝ → ℝ`: a slope `m : ℝ`
supports `H` at `x` if and only if `leftDeriv1D H x ≤ m ∧ m ≤ rightDeriv1D H x`. -/
theorem forall_le_add_mul_iff {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (x m : ℝ) :
    (∀ y : ℝ, H x + m * (y - x) ≤ H y) ↔ leftDeriv1D H x ≤ m ∧ m ≤ rightDeriv1D H x := by
  constructor
  · intro hsup
    refine ⟨?_, ?_⟩
    · rw [leftDeriv1D_apply]
      refine csSup_le ?_ ?_
      · refine ⟨(H (x - 1) - H x) / ((x - 1) - x), x - 1, ?_, rfl⟩
        simp
      · rintro _ ⟨y, hy, rfl⟩
        have hy_le := hsup y
        rw [div_le_iff_of_neg (sub_neg.mpr hy)]
        linarith
    · rw [rightDeriv1D_apply]
      refine le_csInf ?_ ?_
      · refine ⟨(H (x + 1) - H x) / ((x + 1) - x), x + 1, ?_, rfl⟩
        simp
      · rintro _ ⟨y, hy, rfl⟩
        have hpos : 0 < y - x := sub_pos.mpr hy
        have hy_le := hsup y
        rw [le_div_iff₀ hpos]
        linarith
  · rintro ⟨hL, hR⟩ y
    rcases le_total x y with hxy | hyx
    · calc
        H x + m * (y - x) ≤ H x + rightDeriv1D H x * (y - x) := by
          gcongr
        _ ≤ H y := le_add_rightDeriv1D_mul hH x y
    · have hsub : y - x ≤ 0 := sub_nonpos.mpr hyx
      calc
        H x + m * (y - x) ≤ H x + leftDeriv1D H x * (y - x) := by
          have : m * (y - x) ≤ leftDeriv1D H x * (y - x) :=
            mul_le_mul_of_nonpos_right hL hsub
          linarith
        _ ≤ H y := le_add_leftDeriv1D_mul hH x y

/-- Realization of `Convex.rightDeriv1D H x` as the sequential limit of forward secant slopes
`((n : ℝ) + 1) * (H (x + 1 / ((n : ℝ) + 1)) - H x)`. -/
theorem tendsto_secant_rightDeriv1D {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (H (x + 1 / ((n : ℝ) + 1)) - H x))
      Filter.atTop (nhds (rightDeriv1D H x)) := by
  have hhas : HasDerivWithinAt H (rightDeriv1D H x) (Set.Ioi x) x := by
    rw [rightDeriv1D_eq_derivWithin hH]
    exact hH.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have hsl : Filter.Tendsto (slope H x) (nhdsWithin x (Set.Ioi x)) (nhds (rightDeriv1D H x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp hhas
  have hstep : Filter.Tendsto (fun n : ℕ ↦ x + 1 / ((n : ℝ) + 1))
      Filter.atTop (nhdsWithin x (Set.Ioi x)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · simpa using (tendsto_const_nhds (x := x)).add tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [Set.mem_Ioi, lt_add_iff_pos_right, one_div, inv_pos]
      positivity
  have hcomp := hsl.comp hstep
  refine hcomp.congr fun n ↦ ?_
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, one_div, div_inv_eq_mul]
  exact mul_comm _ _

/-- Realization of `Convex.leftDeriv1D H x` as the sequential limit of backward secant slopes
`((n : ℝ) + 1) * (H x - H (x - 1 / ((n : ℝ) + 1)))`. -/
theorem tendsto_secant_leftDeriv1D {H : ℝ → ℝ} (hH : ConvexOn ℝ Set.univ H) (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (H x - H (x - 1 / ((n : ℝ) + 1))))
      Filter.atTop (nhds (leftDeriv1D H x)) := by
  have hhas : HasDerivWithinAt H (leftDeriv1D H x) (Set.Iio x) x := by
    rw [leftDeriv1D_eq_derivWithin hH]
    exact hH.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
  have hsl : Filter.Tendsto (slope H x) (nhdsWithin x (Set.Iio x)) (nhds (leftDeriv1D H x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.mpr le_rfl)).mp hhas
  have hstep : Filter.Tendsto (fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1))
      Filter.atTop (nhdsWithin x (Set.Iio x)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · simpa using (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [Set.mem_Iio, sub_lt_self_iff, one_div, inv_pos]
      positivity
  have hcomp := hsl.comp hstep
  refine hcomp.congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Function.comp_apply, slope_def_field, sub_sub_cancel_left, one_div]
  field_simp [hpos.ne']
  ring

private theorem measurable_comp_of_measurable_of_continuous {H : ℝ → ℝ → ℝ}
    (hH_meas : ∀ y : ℝ, Measurable (fun x ↦ H x y))
    (hH_cont : ∀ x : ℝ, Continuous (H x))
    {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun x ↦ H x (g x)) := by
  let approx : ℕ → ℝ → ℝ := fun k x ↦ (Int.floor ((2 : ℝ) ^ k * g x) : ℝ) / (2 : ℝ) ^ k
  have happrox_meas : ∀ k : ℕ, Measurable (fun x ↦ H x (approx k x)) := by
    intro k
    let q : ℤ → ℝ := fun m ↦ (m : ℝ) / (2 : ℝ) ^ k
    let idx : ℝ → ℤ := fun x ↦ Int.floor ((2 : ℝ) ^ k * g x)
    have hidx : Measurable idx := (measurable_const.mul hg).floor
    intro s hs
    have hpre : (fun x ↦ H x (approx k x)) ⁻¹' s =
        ⋃ m : ℤ, (idx ⁻¹' {m} ∩ (fun x ↦ H x (q m)) ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact ⟨idx x, rfl, hx⟩
      · rintro ⟨m, rfl, hx⟩
        exact hx
    rw [hpre]
    refine MeasurableSet.iUnion fun m ↦ ?_
    exact (hidx (measurableSet_singleton m)).inter (hH_meas (q m) hs)
  have htendsto : ∀ x : ℝ, Filter.Tendsto (fun k : ℕ ↦ H x (approx k x))
      Filter.atTop (nhds (H x (g x))) := by
    intro x
    refine (hH_cont x).continuousAt.tendsto.comp ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hfl1 : (Int.floor ((2 : ℝ) ^ k * g x) : ℝ) ≤ (2 : ℝ) ^ k * g x :=
      Int.floor_le _
    have hfl2 : (2 : ℝ) ^ k * g x - 1 < (Int.floor ((2 : ℝ) ^ k * g x) : ℝ) := by
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ k * g x)]
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ k < ε := by
      have : (1 / 2 : ℝ) ^ k = (1 : ℝ) / (2 : ℝ) ^ k := by simp
      linarith
    refine ⟨?_, ?_⟩
    · have h1 : (-1 : ℝ) / (2 : ℝ) ^ k < approx k x - g x := by
        dsimp only [approx]
        rw [div_sub' hpow_pos.ne', div_lt_div_iff_of_pos_right hpow_pos]
        linarith
      rw [neg_div] at h1
      linarith
    · have h2 : approx k x - g x ≤ 0 := by
        dsimp only [approx]
        rw [div_sub' hpow_pos.ne']
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpow_pos.le
      linarith
  exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr htendsto)

/-- Joint Borel measurability of the diagonal right derivative `x ↦ rightDeriv1D (H x) x` for a
family of convex functions `H : ℝ → ℝ → ℝ` that is measurable in `x` for each `y`. -/
theorem measurable_rightDeriv1D {H : ℝ → ℝ → ℝ}
    (hH_meas : ∀ y : ℝ, Measurable (fun x ↦ H x y))
    (hH_conv : ∀ x : ℝ, ConvexOn ℝ Set.univ (H x)) :
    Measurable (fun x ↦ rightDeriv1D (H x) x) := by
  have hH_cont : ∀ x : ℝ, Continuous (H x) := fun x ↦ by
    have h := (hH_conv x).continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  have hdiag : Measurable (fun x ↦ H x x) :=
    measurable_comp_of_measurable_of_continuous hH_meas hH_cont measurable_id
  have hseq : ∀ n : ℕ,
      Measurable (fun x ↦ ((n : ℝ) + 1) * (H x (x + 1 / ((n : ℝ) + 1)) - H x x)) := by
    intro n
    have hshift : Measurable (fun x ↦ H x (x + 1 / ((n : ℝ) + 1))) :=
      measurable_comp_of_measurable_of_continuous hH_meas hH_cont
        (measurable_id.add measurable_const)
    exact measurable_const.mul (hshift.sub hdiag)
  exact measurable_of_tendsto_metrizable hseq
    (tendsto_pi_nhds.mpr fun x ↦ tendsto_secant_rightDeriv1D (hH_conv x) x)

/-- Joint Borel measurability of the diagonal left derivative `x ↦ leftDeriv1D (H x) x` for a
family of convex functions `H : ℝ → ℝ → ℝ` that is measurable in `x` for each `y`. -/
theorem measurable_leftDeriv1D {H : ℝ → ℝ → ℝ}
    (hH_meas : ∀ y : ℝ, Measurable (fun x ↦ H x y))
    (hH_conv : ∀ x : ℝ, ConvexOn ℝ Set.univ (H x)) :
    Measurable (fun x ↦ leftDeriv1D (H x) x) := by
  have hH_cont : ∀ x : ℝ, Continuous (H x) := fun x ↦ by
    have h := (hH_conv x).continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at h
  have hdiag : Measurable (fun x ↦ H x x) :=
    measurable_comp_of_measurable_of_continuous hH_meas hH_cont measurable_id
  have hseq : ∀ n : ℕ,
      Measurable (fun x ↦ ((n : ℝ) + 1) * (H x x - H x (x - 1 / ((n : ℝ) + 1)))) := by
    intro n
    have hshift : Measurable (fun x ↦ H x (x - 1 / ((n : ℝ) + 1))) :=
      measurable_comp_of_measurable_of_continuous hH_meas hH_cont
        (measurable_id.sub measurable_const)
    exact measurable_const.mul (hdiag.sub hshift)
  exact measurable_of_tendsto_metrizable hseq
    (tendsto_pi_nhds.mpr fun x ↦ tendsto_secant_leftDeriv1D (hH_conv x) x)

/-! ### 5. One-dimensional lower semicontinuous convex envelope -/

/-- The one-dimensional lower semicontinuous convex envelope of `g : ℝ → EReal`, defined
pointwise as the `EReal` supremum of all global real affine minorants `t ↦ a * t + b`. -/
@[expose] noncomputable def lscConvexEnvelope1D (g : ℝ → EReal) (y : ℝ) : EReal :=
  sSup {z : EReal | ∃ a b : ℝ,
    (∀ t : ℝ, ((a * t + b : ℝ) : EReal) ≤ g t) ∧ z = ((a * y + b : ℝ) : EReal)}

/-- Unapplied definitional equation for `Convex.lscConvexEnvelope1D`. -/
theorem lscConvexEnvelope1D_def (g : ℝ → EReal) :
    lscConvexEnvelope1D g = fun y ↦ sSup {z : EReal | ∃ a b : ℝ,
      (∀ t : ℝ, ((a * t + b : ℝ) : EReal) ≤ g t) ∧ z = ((a * y + b : ℝ) : EReal)} :=
  rfl

/-- Applied definitional equation for `Convex.lscConvexEnvelope1D`. -/
theorem lscConvexEnvelope1D_apply (g : ℝ → EReal) (y : ℝ) :
    lscConvexEnvelope1D g y = sSup {z : EReal | ∃ a b : ℝ,
      (∀ t : ℝ, ((a * t + b : ℝ) : EReal) ≤ g t) ∧ z = ((a * y + b : ℝ) : EReal)} :=
  rfl

/-- Monotonicity of `Convex.lscConvexEnvelope1D`: if `g₁ ≤ g₂` pointwise on `ℝ`, then
`lscConvexEnvelope1D g₁ ≤ lscConvexEnvelope1D g₂` pointwise. -/
theorem lscConvexEnvelope1D_mono {g₁ g₂ : ℝ → EReal} (hle : ∀ y : ℝ, g₁ y ≤ g₂ y) (y : ℝ) :
    lscConvexEnvelope1D g₁ y ≤ lscConvexEnvelope1D g₂ y := by
  rw [lscConvexEnvelope1D_apply, lscConvexEnvelope1D_apply]
  refine sSup_le_sSup ?_
  rintro z ⟨a, b, hmin, rfl⟩
  exact ⟨a, b, fun t ↦ (hmin t).trans (hle t), rfl⟩

/-- `Convex.lscConvexEnvelope1D g` is bounded above pointwise by `g`. -/
theorem lscConvexEnvelope1D_le (g : ℝ → EReal) (y : ℝ) :
    lscConvexEnvelope1D g y ≤ g y := by
  rw [lscConvexEnvelope1D_apply]
  refine sSup_le ?_
  rintro z ⟨a, b, hmin, rfl⟩
  exact hmin y

/-- Every global real affine minorant `t ↦ a * t + b` of `g` lies below `lscConvexEnvelope1D g`. -/
theorem affine_le_lscConvexEnvelope1D {g : ℝ → EReal} {a b : ℝ}
    (h : ∀ t : ℝ, ((a * t + b : ℝ) : EReal) ≤ g t) (y : ℝ) :
    ((a * y + b : ℝ) : EReal) ≤ lscConvexEnvelope1D g y :=
  le_sSup ⟨a, b, h, rfl⟩

/-- `Convex.lscConvexEnvelope1D g` is lower semicontinuous on `ℝ` for every `g : ℝ → EReal`. -/
theorem lowerSemicontinuous_lscConvexEnvelope1D (g : ℝ → EReal) :
    LowerSemicontinuous (lscConvexEnvelope1D g) := by
  intro y c hc
  have hc' : c < lscConvexEnvelope1D g y := hc
  rw [lscConvexEnvelope1D_apply, lt_sSup_iff] at hc'
  obtain ⟨_, ⟨a, b, hmin, rfl⟩, hcy⟩ := hc'
  have hcont : Continuous (fun t : ℝ ↦ ((a * t + b : ℝ) : EReal)) :=
    EReal.continuous_coe_iff.mpr (by fun_prop)
  filter_upwards [(hcont.isOpen_preimage (Set.Ioi c) isOpen_Ioi).mem_nhds hcy] with t ht
  exact lt_of_lt_of_le ht (affine_le_lscConvexEnvelope1D hmin t)

/-- On any convex set `s : Set ℝ` where `lscConvexEnvelope1D g` avoids `⊤`, if `g` admits at
least one real affine minorant, then `y ↦ (lscConvexEnvelope1D g y).toReal` is convex on `s`. -/
theorem convexOn_toReal_lscConvexEnvelope1D {g : ℝ → EReal} {s : Set ℝ}
    (hs : Convex ℝ s) (hminor : ∃ a₀ b₀ : ℝ, ∀ t : ℝ, ((a₀ * t + b₀ : ℝ) : EReal) ≤ g t)
    (htop : ∀ y ∈ s, lscConvexEnvelope1D g y ≠ ⊤) :
    ConvexOn ℝ s (fun y ↦ (lscConvexEnvelope1D g y).toReal) := by
  obtain ⟨a₀, b₀, hmin₀⟩ := hminor
  have hbot : ∀ y : ℝ, lscConvexEnvelope1D g y ≠ ⊥ := by
    intro y hbot_y
    have hle := affine_le_lscConvexEnvelope1D hmin₀ y
    rw [hbot_y] at hle
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hle)
  refine ⟨hs, ?_⟩
  intro y₁ hy₁ y₂ hy₂ α β hα hβ hαβ
  have hcoe₁ : ((lscConvexEnvelope1D g y₁).toReal : EReal) = lscConvexEnvelope1D g y₁ :=
    EReal.coe_toReal (htop y₁ hy₁) (hbot y₁)
  have hcoe₂ : ((lscConvexEnvelope1D g y₂).toReal : EReal) = lscConvexEnvelope1D g y₂ :=
    EReal.coe_toReal (htop y₂ hy₂) (hbot y₂)
  have hconv_mem : α • y₁ + β • y₂ ∈ s := hs hy₁ hy₂ hα hβ hαβ
  have hcoe_comb : ((lscConvexEnvelope1D g (α • y₁ + β • y₂)).toReal : EReal) =
      lscConvexEnvelope1D g (α • y₁ + β • y₂) :=
    EReal.coe_toReal (htop _ hconv_mem) (hbot _)
  rw [← EReal.coe_le_coe_iff, hcoe_comb, lscConvexEnvelope1D_apply]
  refine sSup_le ?_
  rintro _ ⟨a, b, hmin, rfl⟩
  rw [EReal.coe_le_coe_iff]
  have h1 : a * y₁ + b ≤ (lscConvexEnvelope1D g y₁).toReal := by
    rw [← EReal.coe_le_coe_iff, hcoe₁]
    exact affine_le_lscConvexEnvelope1D hmin y₁
  have h2 : a * y₂ + b ≤ (lscConvexEnvelope1D g y₂).toReal := by
    rw [← EReal.coe_le_coe_iff, hcoe₂]
    exact affine_le_lscConvexEnvelope1D hmin y₂
  simp only [smul_eq_mul]
  calc
    a * (α * y₁ + β * y₂) + b = α * (a * y₁ + b) + β * (a * y₂ + b) := by
      calc
        a * (α * y₁ + β * y₂) + b = α * (a * y₁) + β * (a * y₂) + (α + β) * b := by
          rw [hαβ]; ring
        _ = α * (a * y₁ + b) + β * (a * y₂ + b) := by ring
    _ ≤ α * (lscConvexEnvelope1D g y₁).toReal + β * (lscConvexEnvelope1D g y₂).toReal := by
      gcongr

/-- Specialization of `Convex.convexOn_toReal_lscConvexEnvelope1D` to nonnegative functions
`g : ℝ → EReal`. -/
theorem convexOn_toReal_lscConvexEnvelope1D_of_nonneg {g : ℝ → EReal} {s : Set ℝ}
    (hs : Convex ℝ s) (hnonneg : ∀ t : ℝ, 0 ≤ g t)
    (htop : ∀ y ∈ s, lscConvexEnvelope1D g y ≠ ⊤) :
    ConvexOn ℝ s (fun y ↦ (lscConvexEnvelope1D g y).toReal) :=
  convexOn_toReal_lscConvexEnvelope1D hs ⟨0, 0, fun t ↦ by simpa using hnonneg t⟩ htop

/-- Fatou-type `limsup` inequality for one-dimensional lower semicontinuous convex envelopes:
for any sequence `g : ℕ → ℝ → EReal` with `0 ≤ g n y`, at any interior point `y` of the
finiteness domain of `t ↦ Filter.limsup (fun n ↦ g n t) Filter.atTop` (witnessed by points
`t₁ < y` and `t₂ > y` where the pointwise `limsup` is not `⊤`),
`Filter.limsup (fun n ↦ lscConvexEnvelope1D (g n) y) Filter.atTop` is bounded above by
`lscConvexEnvelope1D (fun t ↦ Filter.limsup (fun n ↦ g n t) Filter.atTop) y`. -/
theorem limsup_lscConvexEnvelope1D_le {g : ℕ → ℝ → EReal}
    (hnonneg : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ g n y) {y : ℝ}
    (hleft : ∃ t₁ < y, Filter.limsup (fun n ↦ g n t₁) Filter.atTop ≠ ⊤)
    (hright : ∃ t₂ > y, Filter.limsup (fun n ↦ g n t₂) Filter.atTop ≠ ⊤) :
    Filter.limsup (fun n ↦ lscConvexEnvelope1D (g n) y) Filter.atTop ≤
      lscConvexEnvelope1D (fun t ↦ Filter.limsup (fun n ↦ g n t) Filter.atTop) y := by
  let G : ℝ → EReal := fun t ↦ Filter.limsup (fun n ↦ g n t) Filter.atTop
  have hG_nonneg : ∀ t : ℝ, 0 ≤ G t := fun t ↦
    Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun n ↦ hnonneg n t)
  have h0_le : (0 : EReal) ≤ lscConvexEnvelope1D G y := by
    have h0 := affine_le_lscConvexEnvelope1D (g := G) (a := 0) (b := 0)
      (fun t ↦ by
        have h : ((0 : ℝ) : EReal) ≤ G t := by simpa using hG_nonneg t
        simpa using h) y
    simpa using h0
  by_contra! hlt
  obtain ⟨w, hw_gt, hw⟩ := exists_between hlt
  have hw_pos : (0 : EReal) < w := lt_of_le_of_lt h0_le hw_gt
  cases w using EReal.rec with
  | bot => exact (not_lt_of_ge bot_le hw_pos).elim
  | top => exact (not_top_lt hw).elim
  | coe z =>
    have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun n ↦ lscConvexEnvelope1D (g n) y) :=
      isCoboundedUnder_le_of_le Filter.atTop fun n ↦ by
        have h0 := affine_le_lscConvexEnvelope1D (g := g n) (a := 0) (b := 0)
          (fun t ↦ by
            have h : ((0 : ℝ) : EReal) ≤ g n t := by simpa using hnonneg n t
            simpa using h) y
        simpa using h0
    have hfreq_z : ∃ᶠ n in Filter.atTop, (z : EReal) < lscConvexEnvelope1D (g n) y :=
      Filter.frequently_lt_of_lt_limsup hcob hw
    have hfreq_aff : ∃ᶠ n in Filter.atTop,
        ∃ a b : ℝ, (∀ t : ℝ, ((a * t + b : ℝ) : EReal) ≤ g n t) ∧ z < a * y + b := by
      refine hfreq_z.mono fun n hn ↦ ?_
      rw [lscConvexEnvelope1D_apply, lt_sSup_iff] at hn
      obtain ⟨_, ⟨a, b, hmin, rfl⟩, hza⟩ := hn
      exact ⟨a, b, hmin, EReal.coe_lt_coe_iff.mp hza⟩
    have hG_ne_bot : ∀ t : ℝ, G t ≠ ⊥ := fun t hbot ↦ by
      have h := hG_nonneg t
      rw [hbot] at h
      exact not_lt_of_ge h (EReal.bot_lt_coe 0)
    have hy_le : G y ≠ ⊤ → z ≤ (G y).toReal := by
      intro hy_top
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hlt_M : G y < (((G y).toReal + ε : ℝ) : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal hy_top (hG_ne_bot y)]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hev_M : ∀ᶠ n in Filter.atTop, g n y ≤ (((G y).toReal + ε : ℝ) : EReal) :=
        (Filter.eventually_lt_of_limsup_lt hlt_M).mono fun _ h ↦ h.le
      obtain ⟨n, ⟨a, b, hmin, hza⟩, hgn⟩ := (hfreq_aff.and_eventually hev_M).exists
      have hle1 : ((a * y + b : ℝ) : EReal) ≤ (((G y).toReal + ε : ℝ) : EReal) :=
        (hmin y).trans hgn
      exact lt_of_lt_of_le hza (EReal.coe_le_coe_iff.mp hle1)
    let L : Set ℝ := {s : ℝ | ∃ t : ℝ, t < y ∧ G t ≠ ⊤ ∧ s = (z - (G t).toReal) / (y - t)}
    let U : Set ℝ := {s : ℝ | ∃ t : ℝ, y < t ∧ G t ≠ ⊤ ∧ s = ((G t).toReal - z) / (t - y)}
    have hL_nonempty : L.Nonempty := by
      obtain ⟨t₁, ht₁y, ht₁_top⟩ := hleft
      exact ⟨(z - (G t₁).toReal) / (y - t₁), t₁, ht₁y, ht₁_top, rfl⟩
    have hU_nonempty : U.Nonempty := by
      obtain ⟨t₂, hyt₂, ht₂_top⟩ := hright
      exact ⟨((G t₂).toReal - z) / (t₂ - y), t₂, hyt₂, ht₂_top, rfl⟩
    have hL_le_U : ∀ l ∈ L, ∀ u ∈ U, l ≤ u := by
      rintro _ ⟨t₁, ht₁y, ht₁_top, rfl⟩ _ ⟨t₂, hyt₂, ht₂_top, rfl⟩
      have hy_t₁ : 0 < y - t₁ := sub_pos.mpr ht₁y
      have ht₂_y : 0 < t₂ - y := sub_pos.mpr hyt₂
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let δ : ℝ := ε * min (y - t₁) (t₂ - y) / 4
      have hδ : 0 < δ := by positivity
      have hlt₁ : G t₁ < (((G t₁).toReal + δ : ℝ) : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal ht₁_top (hG_ne_bot t₁)]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hlt₂ : G t₂ < (((G t₂).toReal + δ : ℝ) : EReal) := by
        conv_lhs => rw [← EReal.coe_toReal ht₂_top (hG_ne_bot t₂)]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hev₁ : ∀ᶠ n in Filter.atTop, g n t₁ ≤ (((G t₁).toReal + δ : ℝ) : EReal) :=
        (Filter.eventually_lt_of_limsup_lt hlt₁).mono fun _ h ↦ h.le
      have hev₂ : ∀ᶠ n in Filter.atTop, g n t₂ ≤ (((G t₂).toReal + δ : ℝ) : EReal) :=
        (Filter.eventually_lt_of_limsup_lt hlt₂).mono fun _ h ↦ h.le
      obtain ⟨n, ⟨a, b, hmin, hza⟩, hgn₁, hgn₂⟩ :=
        (hfreq_aff.and_eventually (hev₁.and hev₂)).exists
      have ha₁ : a * t₁ + b ≤ (G t₁).toReal + δ :=
        EReal.coe_le_coe_iff.mp ((hmin t₁).trans hgn₁)
      have ha₂ : a * t₂ + b ≤ (G t₂).toReal + δ :=
        EReal.coe_le_coe_iff.mp ((hmin t₂).trans hgn₂)
      have hlower_a : (z - ((G t₁).toReal + δ)) / (y - t₁) ≤ a := by
        rw [div_le_iff₀ hy_t₁]
        linarith
      have hupper_a : a ≤ (((G t₂).toReal + δ) - z) / (t₂ - y) := by
        rw [le_div_iff₀ ht₂_y]
        linarith
      have hδ₁ : δ / (y - t₁) ≤ ε / 4 := by
        rw [div_le_iff₀ hy_t₁]
        have hmin_le : min (y - t₁) (t₂ - y) ≤ y - t₁ := min_le_left _ _
        dsimp only [δ]
        nlinarith
      have hδ₂ : δ / (t₂ - y) ≤ ε / 4 := by
        rw [div_le_iff₀ ht₂_y]
        have hmin_le : min (y - t₁) (t₂ - y) ≤ t₂ - y := min_le_right _ _
        dsimp only [δ]
        nlinarith
      have hstep1 : (z - (G t₁).toReal) / (y - t₁) ≤ a + ε / 4 := by
        have hid : (z - (G t₁).toReal) / (y - t₁) =
            (z - ((G t₁).toReal + δ)) / (y - t₁) + δ / (y - t₁) := by ring
        linarith
      have hstep2 : a ≤ ((G t₂).toReal - z) / (t₂ - y) + ε / 4 := by
        have hid : (((G t₂).toReal + δ) - z) / (t₂ - y) =
            ((G t₂).toReal - z) / (t₂ - y) + δ / (t₂ - y) := by ring
        linarith
      linarith
    obtain ⟨u₀, hu₀⟩ := hU_nonempty
    have hL_bdd : BddAbove L := ⟨u₀, fun l hl ↦ hL_le_U l hl u₀ hu₀⟩
    let a : ℝ := sSup L
    have haL : ∀ l ∈ L, l ≤ a := fun l hl ↦ le_csSup hL_bdd hl
    have haU : ∀ u ∈ U, a ≤ u := fun u hu ↦ csSup_le hL_nonempty fun l hl ↦ hL_le_U l hl u hu
    set b : ℝ := z - a * y
    have hminor_G : ∀ t : ℝ, ((a * t + b : ℝ) : EReal) ≤ G t := by
      intro t
      by_cases ht_top : G t = ⊤
      · rw [ht_top]
        exact le_top
      · rw [← EReal.coe_toReal ht_top (hG_ne_bot t), EReal.coe_le_coe_iff]
        rcases lt_trichotomy t y with hty | rfl | hyt
        · have hmem : (z - (G t).toReal) / (y - t) ∈ L := ⟨t, hty, ht_top, rfl⟩
          have hle_a := haL _ hmem
          rw [div_le_iff₀ (sub_pos.mpr hty)] at hle_a
          dsimp only [b]
          linarith
        · dsimp only [b]
          linarith [hy_le ht_top]
        · have hmem : ((G t).toReal - z) / (t - y) ∈ U := ⟨t, hyt, ht_top, rfl⟩
          have ha_le := haU _ hmem
          rw [le_div_iff₀ (sub_pos.mpr hyt)] at ha_le
          dsimp only [b]
          linarith
    have h := affine_le_lscConvexEnvelope1D hminor_G y
    have hby : a * y + b = z := by dsimp only [b]; ring
    rw [hby] at h
    exact not_lt_of_ge h hw_gt

/-- Specialization of `Convex.limsup_lscConvexEnvelope1D_le` when the pointwise `limsup` of
`g n` is finite everywhere on `ℝ`. -/
theorem limsup_lscConvexEnvelope1D_le_of_ne_top {g : ℕ → ℝ → EReal}
    (hnonneg : ∀ n : ℕ, ∀ y : ℝ, 0 ≤ g n y)
    (htop : ∀ t : ℝ, Filter.limsup (fun n ↦ g n t) Filter.atTop ≠ ⊤) (y : ℝ) :
    Filter.limsup (fun n ↦ lscConvexEnvelope1D (g n) y) Filter.atTop ≤
      lscConvexEnvelope1D (fun t ↦ Filter.limsup (fun n ↦ g n t) Filter.atTop) y :=
  limsup_lscConvexEnvelope1D_le hnonneg ⟨y - 1, by linarith, htop (y - 1)⟩
    ⟨y + 1, by linarith, htop (y + 1)⟩

/-! ### 6. Examples -/

/-- The right-hand slope derivative of `abs` at `0` equals `1`. -/
theorem rightDeriv1D_abs_zero : rightDeriv1D abs 0 = 1 := by
  rw [rightDeriv1D_apply]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨1, by simp, by simp⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_Ioi] at hy
    dsimp only
    rw [abs_zero, sub_zero, sub_zero, abs_of_pos hy, div_self hy.ne']
    norm_num
  · refine le_csInf ⟨1, 1, by simp, by simp⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_Ioi] at hy
    dsimp only
    rw [abs_zero, sub_zero, sub_zero, abs_of_pos hy, div_self hy.ne']

/-- The left-hand slope derivative of `abs` at `0` equals `-1`. -/
theorem leftDeriv1D_abs_zero : leftDeriv1D abs 0 = -1 := by
  rw [leftDeriv1D_apply]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨-1, -1, by simp, by norm_num⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_Iio] at hy
    dsimp only
    rw [abs_zero, sub_zero, sub_zero, abs_of_neg hy, neg_div, div_self hy.ne]
  · refine le_csSup ⟨0, ?_⟩ ⟨-1, by simp, by norm_num⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_Iio] at hy
    dsimp only
    rw [abs_zero, sub_zero, sub_zero, abs_of_neg hy, neg_div, div_self hy.ne]
    norm_num

/-- `abs : ℝ → ℝ` is not differentiable at `0`. -/
theorem not_differentiableAt_abs_zero : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) (0 : ℝ) := by
  intro hdiff
  have h1 : HasDerivWithinAt (abs : ℝ → ℝ) (deriv (abs : ℝ → ℝ) 0) (Set.Ioi 0) 0 :=
    hdiff.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Set.Ioi 0) 0 := by
    refine ((hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0))).congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact abs_of_pos hy
  have h3 : HasDerivWithinAt (abs : ℝ → ℝ) (deriv (abs : ℝ → ℝ) 0) (Set.Iio 0) 0 :=
    hdiff.hasDerivAt.hasDerivWithinAt
  have h4 : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Set.Iio 0) 0 := by
    refine (((hasDerivWithinAt_id (0 : ℝ) (Set.Iio 0)).neg)).congr_of_eventuallyEq ?_ (by simp)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact abs_of_neg hy
  have hd1 : deriv (abs : ℝ → ℝ) 0 = 1 := by
    have h := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq h1 h2)
    simpa using h
  have hd2 : deriv (abs : ℝ → ℝ) 0 = -1 := by
    have h := congrArg (fun f : ℝ →L[ℝ] ℝ ↦ f 1) ((uniqueDiffWithinAt_Iio (0 : ℝ)).eq h3 h4)
    simpa using h
  linarith

/-- `abs : ℝ → ℝ` is differentiable at every `x ≠ 0`. -/
theorem differentiableAt_abs_of_ne_zero {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ abs x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : (abs : ℝ → ℝ) =ᶠ[nhds x] fun y ↦ -y := by
      filter_upwards [Iio_mem_nhds hneg] with y hy
      exact abs_of_neg hy
    exact hev.differentiableAt_iff.mpr (differentiableAt_id.neg)
  · have hev : (abs : ℝ → ℝ) =ᶠ[nhds x] fun y ↦ y := by
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      exact abs_of_pos hy
    exact hev.differentiableAt_iff.mpr differentiableAt_id

/-- The double-well potential `t ↦ (t ^ 2 - 1) ^ 2` is not convex on `ℝ`. -/
theorem not_convexOn_doubleWell : ¬ ConvexOn ℝ Set.univ (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) := by
  intro hconv
  have h := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)) (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)) (by norm_num)
  norm_num at h

/-- On `Set.Icc (-1) 1`, the lower semicontinuous convex envelope of the double-well potential
`t ↦ (t ^ 2 - 1) ^ 2` vanishes identically. -/
theorem lscConvexEnvelope1D_doubleWell_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    lscConvexEnvelope1D (fun t : ℝ ↦ (((t ^ 2 - 1) ^ 2 : ℝ) : EReal)) y = 0 := by
  refine le_antisymm ?_ ?_
  · rw [lscConvexEnvelope1D_apply]
    refine sSup_le ?_
    rintro _ ⟨a, b, hmin, rfl⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    have hm1 : a * (-1) + b ≤ 0 := by
      have h := EReal.coe_le_coe_iff.mp (hmin (-1))
      norm_num at h
      linarith
    have hp1 : a * 1 + b ≤ 0 := by
      have h := EReal.coe_le_coe_iff.mp (hmin 1)
      norm_num at h
      linarith
    rcases hy with ⟨hy1, hy2⟩
    nlinarith
  · have h0 := affine_le_lscConvexEnvelope1D
      (g := fun t : ℝ ↦ (((t ^ 2 - 1) ^ 2 : ℝ) : EReal)) (a := 0) (b := 0)
      (fun t ↦ by
        rw [EReal.coe_le_coe_iff]
        have : 0 ≤ (t ^ 2 - 1) ^ 2 := sq_nonneg _
        linarith) y
    simpa using h0

/-- For `1 ≤ |y|`, the lower semicontinuous convex envelope of the double-well potential
`t ↦ (t ^ 2 - 1) ^ 2` agrees with `(y ^ 2 - 1) ^ 2`. -/
theorem lscConvexEnvelope1D_doubleWell_of_one_le_abs {y : ℝ} (hy : 1 ≤ |y|) :
    lscConvexEnvelope1D (fun t : ℝ ↦ (((t ^ 2 - 1) ^ 2 : ℝ) : EReal)) y =
      (((y ^ 2 - 1) ^ 2 : ℝ) : EReal) := by
  refine le_antisymm (lscConvexEnvelope1D_le _ y) ?_
  have hy2 : 1 ≤ y ^ 2 := by
    have hsq : (1 : ℝ) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ zero_le_one hy 2
    rw [sq_abs] at hsq
    linarith
  let a : ℝ := 4 * y * (y ^ 2 - 1)
  let b : ℝ := (y ^ 2 - 1) ^ 2 - a * y
  have hmin : ∀ t : ℝ, ((a * t + b : ℝ) : EReal) ≤ (((t ^ 2 - 1) ^ 2 : ℝ) : EReal) := by
    intro t
    rw [EReal.coe_le_coe_iff]
    dsimp only [a, b]
    have hid : (t ^ 2 - 1) ^ 2 -
        (4 * y * (y ^ 2 - 1) * t + ((y ^ 2 - 1) ^ 2 - 4 * y * (y ^ 2 - 1) * y)) =
        (t - y) ^ 2 * ((t + y) ^ 2 + 2 * (y ^ 2 - 1)) := by ring
    have hnonneg : 0 ≤ (t - y) ^ 2 * ((t + y) ^ 2 + 2 * (y ^ 2 - 1)) := by
      have h1 : 0 ≤ (t - y) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (t + y) ^ 2 + 2 * (y ^ 2 - 1) := by nlinarith [sq_nonneg (t + y)]
      exact mul_nonneg h1 h2
    linarith
  have h := affine_le_lscConvexEnvelope1D hmin y
  have hval : a * y + b = (y ^ 2 - 1) ^ 2 := by dsimp only [b]; ring
  rwa [hval] at h

end Convex
