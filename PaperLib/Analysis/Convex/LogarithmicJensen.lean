/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Convex.IntegralInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Continuous

/-!
# Convexity Inequalities for Logarithmic Measure and Windowed Infima

This module formalizes zero-anchored scaling and countable superadditivity for nonnegative convex
functions on `[0, +∞)`, together with Kon'kov's logarithmic-measure Jensen-type lower bound for
multiplicative windowed essential and pointwise infima (A. A. Kon'kov, *Sb. Math.* **213** (2022),
319–340, Lemma 3.1): monotonicity, continuity, star-shaped scaling, and arbitrary-index series
superadditivity on `Set.Ici 0`; upper semicontinuity and Borel measurability of `windowedEssInf`,
`windowedInf`, `windowedEssInfIoi`, and `windowedInfIoi`; bounded-interval, `intervalIntegral`,
unbounded-ray (`Set.Ioi`), and unconditional `ℝ≥0∞` (`lintegral`) inequalities; and concrete
quadratic and sharpness witnesses.

## Main declarations

* `Convex.monotoneOn_Ici_of_convexOn_map_zero_nonneg`,
  `Convex.continuousOn_Ici_of_convexOn_map_zero_nonneg`, `Convex.convexOn_Ici_map_mul_le`,
  `Convex.convexOn_Ici_mul_map_le`, `Convex.convexOn_Ici_sum_le`
* `Convex.summable_comp_of_convexOn_Ici`, `Convex.tsum_comp_le_of_convexOn_Ici`,
  `Convex.summable_subtype_comp_of_convexOn_Ici`, `Convex.tsum_subtype_comp_le_of_convexOn_Ici`,
  `Convex.ennrealConvexLift`, `Convex.tsum_ennreal_comp_le_of_convexOn_Ici`
* `Convex.logJensenConstA`, `Convex.logJensenConstB`, `Convex.windowedEssInf`,
  `Convex.windowedInf`, `Convex.windowedEssInfIoi`, `Convex.windowedInfIoi`
* `Convex.upperSemicontinuousOn_windowedEssInf`, `Convex.measurable_windowedEssInf`,
  `Convex.upperSemicontinuousOn_windowedInf`, `Convex.measurable_windowedInf`,
  `Convex.upperSemicontinuousOn_windowedEssInfIoi`, `Convex.measurable_windowedEssInfIoi`,
  `Convex.upperSemicontinuousOn_windowedInfIoi`, `Convex.measurable_windowedInfIoi`
* `Convex.integrableOn_convex_windowedEssInf_div`, `Convex.logJensen_windowedEssInf_Ioo_le`,
  `Convex.logJensen_windowedEssInf_intervalIntegral_le`, `Convex.logJensen_windowedInf_Ioo_le`,
  `Convex.lintegral_convex_windowedEssInf_Ioo_le`,
  `Convex.integrableOn_convex_windowedEssInfIoi_div`, `Convex.logJensen_windowedEssInfIoi_le`,
  `Convex.logJensen_windowedInfIoi_le`, `Convex.lintegral_convex_windowedEssInfIoi_le`
* `Convex.logJensen_sq_const_one_witness`, `Convex.logJensen_sharpness_map_zero_ne_zero`,
  `Convex.logJensen_sharpness_sqrt_not_convex`

## References

* A. A. Kon'kov, *On blow-up conditions for solutions of differential inequalities with
  $\varphi$-Laplacian*, arXiv:2212.13493 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Convex

open TauCeti

section ZeroAnchoredSuperadditivity

/-- Star-shaped contraction at `0`: if `H : ℝ → ℝ` is convex on `[0, +∞)` with `H 0 = 0`, then
`H (θ * x) ≤ θ * H x` for all `0 ≤ θ ≤ 1` and `0 ≤ x`. -/
theorem convexOn_Ici_map_mul_le {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    {θ x : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hx : 0 ≤ x) :
    H (θ * x) ≤ θ * H x := by
  have h := @hconv.2 _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr hx) (1 - θ) θ
    (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simpa only [smul_eq_mul, mul_zero, hH0, zero_add] using h

/-- Star-shaped expansion at `0`: if `H : ℝ → ℝ` is convex on `[0, +∞)` with `H 0 = 0`, then
`c * H x ≤ H (c * x)` for all `1 ≤ c` and `0 ≤ x`. -/
theorem convexOn_Ici_mul_map_le {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    c * H x ≤ H (c * x) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have hinv := convexOn_Ici_map_mul_le hconv hH0 (inv_nonneg.mpr hc_pos.le)
    (inv_le_one_of_one_le₀ hc) (mul_nonneg hc_pos.le hx)
  rw [inv_mul_cancel_left₀ hc_pos.ne'] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul

/-- Any nonnegative convex function on `[0, +∞)` vanishing at `0` is monotone on `[0, +∞)`. -/
theorem monotoneOn_Ici_of_convexOn_map_zero_nonneg {H : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) :
    MonotoneOn H (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  rcases (mem_Ici.mp hy).eq_or_lt with rfl | hy_pos
  · rw [le_antisymm hxy hx]
  · have hθ0 : 0 ≤ x / y := div_nonneg hx hy_pos.le
    have hθ1 : x / y ≤ 1 := (div_le_one hy_pos).mpr hxy
    have hscale := convexOn_Ici_map_mul_le hconv hH0 hθ0 hθ1 hy_pos.le
    rw [div_mul_cancel₀ x hy_pos.ne'] at hscale
    exact hscale.trans (mul_le_of_le_one_left (hH_nonneg y hy_pos.le) hθ1)

/-- Any nonnegative convex function on `[0, +∞)` vanishing at `0` is continuous on `[0, +∞)`. -/
theorem continuousOn_Ici_of_convexOn_map_zero_nonneg {H : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) :
    ContinuousOn H (Ici (0 : ℝ)) :=
  hconv.continuousOn_Ici_of_monotoneOn
    (monotoneOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg)

/-- Finite-sum superadditivity on `[0, +∞)` for convex `H` with `H 0 = 0` (covering both empty and
nonempty `Finset`s). -/
theorem convexOn_Ici_sum_le {ι : Type*} {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H)
    (hH0 : H 0 = 0) (F : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ F, 0 ≤ a i) :
    ∑ i ∈ F, H (a i) ≤ H (∑ i ∈ F, a i) := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp [hH0]
  · exact petrovic_sum_superadditive hconv hH0.le hF ha

private lemma sum_comp_le_map_tsum {ι : Type*} {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H)
    (hH0 : H 0 = 0) (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hsum : Summable a) (F : Finset ι) :
    ∑ i ∈ F, H (a i) ≤ H (∑' i, a i) := by
  have hmono := monotoneOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg
  exact (convexOn_Ici_sum_le hconv hH0 F fun i _ ↦ ha i).trans <|
    hmono (Finset.sum_nonneg fun i _ ↦ ha i) (tsum_nonneg ha)
      (hsum.sum_le_tsum F fun i _ ↦ ha i)

/-- **Summability preservation under zero-anchored convex maps**: if `H : ℝ → ℝ` is convex and
nonnegative on `[0, +∞)` with `H 0 = 0`, then `Summable a` implies `Summable (fun i ↦ H (a i))` for
every nonnegative family `a : ι → ℝ`. -/
theorem summable_comp_of_convexOn_Ici {ι : Type*} {H : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : Summable a) :
    Summable (fun i ↦ H (a i)) :=
  summable_of_sum_le (fun i ↦ hH_nonneg (a i) (ha i))
    (sum_comp_le_map_tsum hconv hH0 hH_nonneg ha hsum)

/-- **Infinite-series superadditivity on `[0, +∞)`**: if `H : ℝ → ℝ` is convex and nonnegative on
`[0, +∞)` with `H 0 = 0`, then `∑' i, H (a i) ≤ H (∑' i, a i)` for every nonnegative summable
family `a : ι → ℝ`. -/
theorem tsum_comp_le_of_convexOn_Ici {ι : Type*} {H : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hsum : Summable a) :
    ∑' i, H (a i) ≤ H (∑' i, a i) :=
  Real.tsum_le_of_sum_le (fun i ↦ hH_nonneg (a i) (ha i))
    (sum_comp_le_map_tsum hconv hH0 hH_nonneg ha hsum)

/-- Subseries summability preservation over a subset `s : Set ℕ` for zero-anchored nonnegative
convex `H` on `[0, +∞)`. -/
theorem summable_subtype_comp_of_convexOn_Ici {H : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (s : Set ℕ) {a : ℕ → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : Summable (fun i : s ↦ a i)) :
    Summable (fun i : s ↦ H (a i)) :=
  summable_comp_of_convexOn_Ici hconv hH0 hH_nonneg (fun i ↦ ha i.val i.property) hsum

/-- Subseries superadditivity `(∑' i : s, H (a i)) ≤ H (∑' i : s, a i)` over `s : Set ℕ` for
zero-anchored nonnegative convex `H` on `[0, +∞)`. -/
theorem tsum_subtype_comp_le_of_convexOn_Ici {H : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (s : Set ℕ) {a : ℕ → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : Summable (fun i : s ↦ a i)) :
    (∑' i : s, H (a i)) ≤ H (∑' i : s, a i) :=
  tsum_comp_le_of_convexOn_Ici hconv hH0 hH_nonneg (fun i ↦ ha i.val i.property) hsum

/-- Canonical monotone lift of `H : ℝ → ℝ` from `[0, +∞)` to `ℝ≥0∞`,
`ennrealConvexLift H z = ⨆ (x ≥ 0) (_ : ENNReal.ofReal x ≤ z), ENNReal.ofReal (H x)`. -/
noncomputable def ennrealConvexLift (H : ℝ → ℝ) (z : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : ℝ) (_ : 0 ≤ x) (_ : ENNReal.ofReal x ≤ z), ENNReal.ofReal (H x)

/-- Defining formula for `ennrealConvexLift`. -/
theorem ennrealConvexLift_def (H : ℝ → ℝ) (z : ℝ≥0∞) :
    ennrealConvexLift H z =
      ⨆ (x : ℝ) (_ : 0 ≤ x) (_ : ENNReal.ofReal x ≤ z), ENNReal.ofReal (H x) := by rfl

@[simp, grind =] theorem ennrealConvexLift_zero (H : ℝ → ℝ) :
    ennrealConvexLift H 0 = ENNReal.ofReal (H 0) := by
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ iSup_le fun hx0 ↦ ?_
    have h0 : x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp (nonpos_iff_eq_zero.mp hx0)) hx
    subst h0; exact le_rfl
  · exact le_iSup₂_of_le 0 le_rfl (le_iSup_of_le (by simp) le_rfl)

/-- On finite nonnegative reals `ENNReal.ofReal y` (`0 ≤ y`), `ennrealConvexLift H` agrees with
`ENNReal.ofReal (H y)` whenever `H` is monotone on `[0, +∞)`. -/
theorem ennrealConvexLift_ofReal {H : ℝ → ℝ} (hmono : MonotoneOn H (Ici (0 : ℝ)))
    {y : ℝ} (hy : 0 ≤ y) :
    ennrealConvexLift H (ENNReal.ofReal y) = ENNReal.ofReal (H y) := by
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ iSup_le fun hxy ↦ ?_
    exact ENNReal.ofReal_le_ofReal (hmono hx hy ((ENNReal.ofReal_le_ofReal_iff hy).mp hxy))
  · exact le_iSup₂_of_le y hy (le_iSup_of_le le_rfl le_rfl)

/-- `ennrealConvexLift H` is unconditionally monotone on `ℝ≥0∞`. -/
theorem ennrealConvexLift_mono (H : ℝ → ℝ) : Monotone (ennrealConvexLift H) :=
  fun _ _ hzw ↦ iSup₂_mono fun _ _ ↦ iSup_le fun hxz ↦ le_iSup_of_le (hxz.trans hzw) le_rfl

/-- If `H` is convex on `[0, +∞)` with `H 0 = 0` and takes a strictly positive value at some
`x₀ ≥ 0`, then `ennrealConvexLift H ⊤ = ⊤`. -/
theorem ennrealConvexLift_top_eq_top {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H)
    (hH0 : H 0 = 0) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hpos : 0 < H x₀) :
    ennrealConvexLift H ⊤ = ⊤ := by
  by_contra hne
  set r := (ennrealConvexLift H ⊤).toReal
  have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
  set c := max (1 : ℝ) ((r + 1) / H x₀)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hcx : 0 ≤ c * x₀ := mul_nonneg (zero_le_one.trans hc1) hx₀
  have hr_le : r + 1 ≤ H (c * x₀) :=
    ((div_le_iff₀ hpos).mp (le_max_right _ _)).trans (convexOn_Ici_mul_map_le hconv hH0 hc1 hx₀)
  have hle_lift : ENNReal.ofReal (r + 1) ≤ ennrealConvexLift H ⊤ :=
    (ENNReal.ofReal_le_ofReal hr_le).trans
      (le_iSup₂_of_le (c * x₀) hcx (le_iSup_of_le le_top le_rfl))
  have hbad : r + 1 ≤ r := (ENNReal.ofReal_le_iff_le_toReal hne).mp hle_lift
  linarith

private lemma eq_zero_or_top_of_convexOn_Ici {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H)
    (hH0 : H 0 = 0) (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) :
    (∀ x, 0 ≤ x → H x = 0) ∨ ennrealConvexLift H ⊤ = ⊤ := by
  by_cases hall : ∀ x, 0 ≤ x → H x = 0
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨x₀, hx₀, hne⟩ := hall
    exact Or.inr (ennrealConvexLift_top_eq_top hconv hH0 hx₀
      ((hH_nonneg x₀ hx₀).lt_of_ne' hne))

/-- Unconditional `ℝ≥0∞` series superadditivity for zero-anchored nonnegative convex `H` on
`[0, +∞)`, requiring no summability hypothesis on `a`. -/
theorem tsum_ennreal_comp_le_of_convexOn_Ici {ι : Type*} {H : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑' i, ENNReal.ofReal (H (a i)) ≤ ennrealConvexLift H (∑' i, ENNReal.ofReal (a i)) := by
  have hmono := monotoneOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg
  rcases eq_or_ne (∑' i, ENNReal.ofReal (a i)) ⊤ with htop | hfin
  · rw [htop]
    rcases eq_zero_or_top_of_convexOn_Ici hconv hH0 hH_nonneg with hzero | hlift_top
    · simp [fun i ↦ hzero (a i) (ha i)]
    · rw [hlift_top]; exact le_top
  · have hsum : Summable a := by
      refine summable_of_sum_le (c := (∑' i, ENNReal.ofReal (a i)).toReal) ha fun F ↦ ?_
      have hle : ENNReal.ofReal (∑ i ∈ F, a i) ≤ ∑' i, ENNReal.ofReal (a i) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ha i]
        exact sum_le_tsum F
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
    have hsumH := summable_comp_of_convexOn_Ici hconv hH0 hH_nonneg ha hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hH_nonneg (a i) (ha i)) hsumH,
      ← ENNReal.ofReal_tsum_of_nonneg ha hsum, ennrealConvexLift_ofReal hmono (tsum_nonneg ha)]
    exact ENNReal.ofReal_le_ofReal (tsum_comp_le_of_convexOn_Ici hconv hH0 hH_nonneg ha hsum)

end ZeroAnchoredSuperadditivity

section WindowedInfima

/-- Outer prefactor `A(μ, ν) = (min (log μ) (log ν))⁻¹` in Kon'kov's logarithmic-measure
windowed-infimum Jensen inequality. -/
noncomputable def logJensenConstA (μ ν : ℝ) : ℝ :=
  (min (Real.log μ) (Real.log ν))⁻¹

/-- Defining formula for `logJensenConstA`. -/
theorem logJensenConstA_def (μ ν : ℝ) :
    logJensenConstA μ ν = (min (Real.log μ) (Real.log ν))⁻¹ := by rfl

/-- Inner argument scale `B(μ, ν) = min (log μ) (log ν) / 2` in Kon'kov's logarithmic-measure
windowed-infimum Jensen inequality. -/
noncomputable def logJensenConstB (μ ν : ℝ) : ℝ :=
  min (Real.log μ) (Real.log ν) / 2

/-- Defining formula for `logJensenConstB`. -/
theorem logJensenConstB_def (μ ν : ℝ) :
    logJensenConstB μ ν = min (Real.log μ) (Real.log ν) / 2 := by rfl

/-- Strict positivity of `logJensenConstA μ ν` when `1 < μ` and `1 < ν`. -/
theorem logJensenConstA_pos {μ ν : ℝ} (hμ : 1 < μ) (hν : 1 < ν) :
    0 < logJensenConstA μ ν :=
  inv_pos.mpr (lt_min (Real.log_pos hμ) (Real.log_pos hν))

/-- Strict positivity of `logJensenConstB μ ν` when `1 < μ` and `1 < ν`. -/
theorem logJensenConstB_pos {μ ν : ℝ} (hμ : 1 < μ) (hν : 1 < ν) :
    0 < logJensenConstB μ ν :=
  half_pos (lt_min (Real.log_pos hμ) (Real.log_pos hν))

/-- Symmetry of `logJensenConstA` in `μ` and `ν`. -/
theorem logJensenConstA_symm (μ ν : ℝ) :
    logJensenConstA ν μ = logJensenConstA μ ν := by
  rw [logJensenConstA_def, logJensenConstA_def, min_comm]

/-- Symmetry of `logJensenConstB` in `μ` and `ν`. -/
theorem logJensenConstB_symm (μ ν : ℝ) :
    logJensenConstB ν μ = logJensenConstB μ ν := by
  rw [logJensenConstB_def, logJensenConstB_def, min_comm]

/-- Product identity `logJensenConstA μ ν * logJensenConstB μ ν = 1 / 2` for `1 < μ` and `1 < ν`. -/
theorem logJensenConstA_mul_constB {μ ν : ℝ} (hμ : 1 < μ) (hν : 1 < ν) :
    logJensenConstA μ ν * logJensenConstB μ ν = 1 / 2 := by
  have hpos : 0 < min (Real.log μ) (Real.log ν) := lt_min (Real.log_pos hμ) (Real.log_pos hν)
  rw [logJensenConstA_def, logJensenConstB_def]
  field_simp [hpos.ne']

/-- Bounded-interval multiplicative windowed essential infimum of `Φ` at `t` over
`(t / ν, ν * t) ∩ (t₁, t₂)` with respect to Lebesgue measure. -/
noncomputable def windowedEssInf (ν t₁ t₂ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ Ioo t₁ t₂))

/-- Defining formula for `windowedEssInf`. -/
theorem windowedEssInf_def (ν t₁ t₂ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    windowedEssInf ν t₁ t₂ Φ t =
      essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ Ioo t₁ t₂)) := by rfl

/-- Bounded-interval multiplicative windowed pointwise infimum of `Φ` at `t` over
`(t / ν, ν * t) ∩ (t₁, t₂)`. -/
noncomputable def windowedInf (ν t₁ t₂ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ Ioo t₁ t₂))

/-- Defining formula for `windowedInf`. -/
theorem windowedInf_def (ν t₁ t₂ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    windowedInf ν t₁ t₂ Φ t = sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ Ioo t₁ t₂)) := by rfl

/-- Unbounded half-line multiplicative windowed essential infimum of `Φ` at `t` over
`(t / ν, ν * t) ∩ (t₁, +∞)` with respect to Lebesgue measure. -/
noncomputable def windowedEssInfIoi (ν t₁ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ Ioi t₁))

/-- Defining formula for `windowedEssInfIoi`. -/
theorem windowedEssInfIoi_def (ν t₁ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    windowedEssInfIoi ν t₁ Φ t =
      essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ Ioi t₁)) := by rfl

/-- Unbounded half-line multiplicative windowed pointwise infimum of `Φ` at `t` over
`(t / ν, ν * t) ∩ (t₁, +∞)`. -/
noncomputable def windowedInfIoi (ν t₁ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ Ioi t₁))

/-- Defining formula for `windowedInfIoi`. -/
theorem windowedInfIoi_def (ν t₁ : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    windowedInfIoi ν t₁ Φ t = sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ Ioi t₁)) := by rfl

section PrivateWindowHelpers

private lemma isCoboundedUnder_ge_ae_real {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hμ : μ ≠ 0) (f : α → ℝ) :
    IsCoboundedUnder (· ≥ ·) (ae μ) f := by
  have hne : NeBot (ae μ) := ae_neBot.mpr hμ
  by_contra hnot
  have hall : ∀ n : ℕ, ∀ᵐ x ∂μ, (n : ℝ) < f x := fun n ↦ by
    by_contra hfreq
    exact hnot (IsCoboundedUnder.of_frequently_le
      (by simpa only [not_eventually, not_lt] using hfreq))
  obtain ⟨x, hx⟩ := (ae_all_iff.mpr hall).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (f x)
  exact (hx n).not_gt hn

private lemma isBoundedUnder_ge_restrict_of_forall {D W : Set ℝ} (hW : MeasurableSet W)
    {Φ : ℝ → ℝ} {B₀ : ℝ} (hsub : W ⊆ D) (hΦ : ∀ s ∈ D, B₀ ≤ Φ s) :
    IsBoundedUnder (· ≥ ·) (ae (volume.restrict W)) Φ :=
  ⟨B₀, eventually_map.mpr ((ae_restrict_mem hW).mono fun s hs ↦ hΦ s (hsub hs))⟩

private lemma Ioo_eq_iUnion_shrunk (a b : ℝ) :
    Ioo a b = ⋃ n : ℕ, Ioo (a + 1 / ((n : ℝ) + 1)) (b - 1 / ((n : ℝ) + 1)) := by
  ext x
  simp only [mem_iUnion]
  refine ⟨fun ⟨hax, hxb⟩ ↦ ?_, fun ⟨n, hax, hxb⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hax) (sub_pos.mpr hxb))
    exact ⟨n, by linarith [lt_of_lt_of_le hn (min_le_left _ _)],
      by linarith [lt_of_lt_of_le hn (min_le_right _ _)]⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, by linarith⟩

private lemma isOpen_volume_window_inter_ne_zero (ν : ℝ) (E : Set ℝ) :
    IsOpen {t : ℝ | volume (Ioo (t / ν) (ν * t) ∩ E) ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  have hunion : Ioo (t₀ / ν) (ν * t₀) ∩ E =
      ⋃ n : ℕ, (Ioo (t₀ / ν + 1 / ((n : ℝ) + 1)) (ν * t₀ - 1 / ((n : ℝ) + 1)) ∩ E) := by
    rw [Ioo_eq_iUnion_shrunk (t₀ / ν) (ν * t₀), iUnion_inter]
  have hne : ¬ ∀ n : ℕ,
      volume (Ioo (t₀ / ν + 1 / ((n : ℝ) + 1)) (ν * t₀ - 1 / ((n : ℝ) + 1)) ∩ E) = 0 := by
    rwa [← measure_iUnion_null_iff, ← hunion]
  push Not at hne
  obtain ⟨n, hn⟩ := hne
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  set V : Set ℝ :=
    {t : ℝ | t / ν < t₀ / ν + 1 / ((n : ℝ) + 1) ∧ ν * t₀ - 1 / ((n : ℝ) + 1) < ν * t}
  have hV_open : IsOpen V :=
    (isOpen_lt (continuous_id.div_const ν) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_id))
  refine Filter.mem_of_superset (hV_open.mem_nhds ⟨by linarith, by linarith⟩) fun t ht hzero ↦ hn ?_
  refine le_antisymm ?_ zero_le
  rw [← hzero]
  exact measure_mono fun s ⟨hsI, hsE⟩ ↦ ⟨⟨ht.1.trans hsI.1, hsI.2.trans ht.2⟩, hsE⟩

private lemma isOpen_window_inter_nonempty (ν : ℝ) (E : Set ℝ) :
    IsOpen {t : ℝ | (Ioo (t / ν) (ν * t) ∩ E).Nonempty} := by
  have heq : {t : ℝ | (Ioo (t / ν) (ν * t) ∩ E).Nonempty} =
      ⋃ s ∈ E, {t : ℝ | t / ν < s ∧ s < ν * t} := by
    ext t
    simp only [mem_ofPred_eq, Set.Nonempty, mem_inter_iff, mem_iUnion, exists_prop]
    tauto
  rw [heq]
  exact isOpen_biUnion fun s _ ↦
    (isOpen_lt (continuous_id.div_const ν) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul continuous_id))

private lemma essInf_window_eq_zero_of_measure_zero {ν : ℝ} {D : Set ℝ}
    (Φ : ℝ → ℝ) {t : ℝ} (h0 : volume (Ioo (t / ν) (ν * t) ∩ D) = 0) :
    essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ D)) = 0 := by
  have hres : volume.restrict (Ioo (t / ν) (ν * t) ∩ D) = 0 := Measure.restrict_eq_zero.mpr h0
  rw [hres, essInf_eq_sSup]
  simp

private lemma essInf_window_lt_iff {ν : ℝ} {D : Set ℝ} (hD : MeasurableSet D)
    {Φ : ℝ → ℝ} {B₀ : ℝ} (hΦ : ∀ s ∈ D, B₀ ≤ Φ s) {t : ℝ}
    (ht : volume (Ioo (t / ν) (ν * t) ∩ D) ≠ 0) (α : ℝ) :
    essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ D)) < α ↔
      volume (Ioo (t / ν) (ν * t) ∩ (D ∩ {s : ℝ | Φ s < α})) ≠ 0 := by
  set W := Ioo (t / ν) (ν * t) ∩ D
  have hW : MeasurableSet W := measurableSet_Ioo.inter hD
  set μ := volume.restrict W
  have hμ : μ ≠ 0 := by rwa [Ne, Measure.restrict_eq_zero]
  have hcobdd : IsCoboundedUnder (· ≥ ·) (ae μ) Φ := isCoboundedUnder_ge_ae_real hμ Φ
  have hbdd : IsBoundedUnder (· ≥ ·) (ae μ) Φ :=
    isBoundedUnder_ge_restrict_of_forall hW inter_subset_right hΦ
  have hinter : Ioo (t / ν) (ν * t) ∩ (D ∩ {s : ℝ | Φ s < α}) = {s : ℝ | Φ s < α} ∩ W := by
    ext s; simp only [W, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [hinter, ← Measure.restrict_apply' hW]
  refine ⟨fun hlt hnull ↦ ?_, fun hne ↦ ?_⟩
  · have hae : (fun _ : ℝ ↦ α) ≤ᵐ[μ] Φ := by
      rw [EventuallyLE, ae_iff]
      simpa only [not_le] using hnull
    exact (le_essInf_of_ae_le α hae hcobdd).not_gt hlt
  · have hunion : {s : ℝ | Φ s < α} = ⋃ n : ℕ, {s : ℝ | Φ s ≤ α - 1 / ((n : ℝ) + 1)} := by
      ext s
      simp only [mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hs ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
        exact ⟨n, by linarith⟩
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hex : ¬ ∀ n : ℕ, μ {s : ℝ | Φ s ≤ α - 1 / ((n : ℝ) + 1)} = 0 := by
      rwa [← measure_iUnion_null_iff, ← hunion]
    push Not at hex
    obtain ⟨n, hn⟩ := hex
    by_contra! hge
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hae := ae_lt_of_lt_essInf (by linarith : α - 1 / ((n : ℝ) + 1) < essInf Φ μ) hbdd
    rw [ae_iff] at hae
    exact hn (by simpa only [not_lt] using hae)

private lemma sInf_window_lt_iff {ν : ℝ} {D : Set ℝ} {Φ : ℝ → ℝ} {B₀ : ℝ}
    (hΦ : ∀ s ∈ D, B₀ ≤ Φ s) {t : ℝ} (ht : (Ioo (t / ν) (ν * t) ∩ D).Nonempty) (α : ℝ) :
    sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ D)) < α ↔
      (Ioo (t / ν) (ν * t) ∩ (D ∩ {s : ℝ | Φ s < α})).Nonempty := by
  have hbdd : BddBelow (Φ '' (Ioo (t / ν) (ν * t) ∩ D)) :=
    ⟨B₀, by rintro _ ⟨s, ⟨_, hsD⟩, rfl⟩; exact hΦ s hsD⟩
  rw [csInf_lt_iff hbdd (ht.image Φ)]
  refine ⟨fun ⟨_, ⟨s, ⟨hsI, hsD⟩, rfl⟩, hsα⟩ ↦ ⟨s, hsI, hsD, hsα⟩,
    fun ⟨s, hsI, hsD, hsα⟩ ↦ ⟨Φ s, ⟨s, ⟨hsI, hsD⟩, rfl⟩, hsα⟩⟩

private lemma upperSemicontinuousOn_and_measurable_of_open_sublevel {f : ℝ → ℝ} {U : Set ℝ}
    (hU : IsOpen U) (V : ℝ → Set ℝ) (hV : ∀ α, IsOpen (V α))
    (h_on : ∀ t ∈ U, ∀ α, f t < α ↔ t ∈ V α) (h_off : ∀ t ∉ U, f t = 0) :
    UpperSemicontinuousOn f U ∧ Measurable f := by
  refine ⟨fun t ht α hα ↦ ?_, measurable_of_Iio fun α ↦ ?_⟩
  · refine Filter.mem_of_superset
      (nhdsWithin_le_nhds ((hU.inter (hV α)).mem_nhds ⟨ht, (h_on t ht α).mp hα⟩)) ?_
    exact fun t' ⟨ht'U, ht'V⟩ ↦ (h_on t' ht'U α).mpr ht'V
  · have hdecomp : f ⁻¹' Iio α = (U ∩ V α) ∪ (if 0 < α then Uᶜ else ∅) := by
      ext t
      by_cases ht : t ∈ U
      · simp [ht, h_on t ht α]
      · simp [ht, h_off t ht]
    rw [hdecomp]
    refine (hU.inter (hV α)).measurableSet.union ?_
    split_ifs
    · exact hU.measurableSet.compl
    · exact MeasurableSet.empty

private lemma usc_and_meas_sInf_window {ν : ℝ} {D : Set ℝ} {Φ : ℝ → ℝ} {B₀ : ℝ}
    (hΦ : ∀ s ∈ D, B₀ ≤ Φ s) :
    UpperSemicontinuousOn (fun t ↦ sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ D)))
        {t : ℝ | (Ioo (t / ν) (ν * t) ∩ D).Nonempty} ∧
      Measurable (fun t ↦ sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ D))) :=
  upperSemicontinuousOn_and_measurable_of_open_sublevel (isOpen_window_inter_nonempty ν D)
    (fun α ↦ {t : ℝ | (Ioo (t / ν) (ν * t) ∩ (D ∩ {s : ℝ | Φ s < α})).Nonempty})
    (fun α ↦ isOpen_window_inter_nonempty ν (D ∩ {s : ℝ | Φ s < α}))
    (fun _ ht α ↦ sInf_window_lt_iff hΦ ht α)
    (fun _ ht ↦ by simp [not_nonempty_iff_eq_empty.mp ht])

private lemma usc_and_meas_essInf_window {ν : ℝ} {D : Set ℝ} (hD : MeasurableSet D)
    {Φ : ℝ → ℝ} {B₀ : ℝ} (hΦ : ∀ s ∈ D, B₀ ≤ Φ s) :
    UpperSemicontinuousOn (fun t ↦ essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ D)))
        {t : ℝ | volume (Ioo (t / ν) (ν * t) ∩ D) ≠ 0} ∧
      Measurable (fun t ↦ essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ D))) :=
  upperSemicontinuousOn_and_measurable_of_open_sublevel (isOpen_volume_window_inter_ne_zero ν D)
    (fun α ↦ {t : ℝ | volume (Ioo (t / ν) (ν * t) ∩ (D ∩ {s : ℝ | Φ s < α})) ≠ 0})
    (fun α ↦ isOpen_volume_window_inter_ne_zero ν (D ∩ {s : ℝ | Φ s < α}))
    (fun _ ht α ↦ essInf_window_lt_iff hD hΦ ht α)
    (fun _ ht ↦ essInf_window_eq_zero_of_measure_zero Φ (not_ne_iff.mp ht))

private lemma sInf_le_essInf_window {ν : ℝ} {D : Set ℝ} (hD : IsOpen D)
    {Φ : ℝ → ℝ} (hΦ : ∀ s ∈ D, 0 ≤ Φ s) (t : ℝ) :
    0 ≤ sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ D)) ∧
      sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ D)) ≤
        essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ D)) := by
  rcases (Ioo (t / ν) (ν * t) ∩ D).eq_empty_or_nonempty with hempty | hne
  · have h0 : volume (Ioo (t / ν) (ν * t) ∩ D) = 0 := by simp [hempty]
    rw [essInf_window_eq_zero_of_measure_zero Φ h0, hempty]
    simp
  · set W := Ioo (t / ν) (ν * t) ∩ D
    have hW_open : IsOpen W := isOpen_Ioo.inter hD
    have hμ : volume.restrict W ≠ 0 :=
      Measure.restrict_eq_zero.not.mpr (hW_open.measure_ne_zero volume hne)
    have hbdd : BddBelow (Φ '' W) := ⟨0, by rintro _ ⟨s, ⟨_, hsD⟩, rfl⟩; exact hΦ s hsD⟩
    have h0_le : 0 ≤ sInf (Φ '' W) :=
      le_csInf (hne.image Φ) (by rintro _ ⟨s, ⟨_, hsD⟩, rfl⟩; exact hΦ s hsD)
    refine ⟨h0_le, le_essInf_of_ae_le _ ?_ (isCoboundedUnder_ge_ae_real hμ Φ)⟩
    exact (ae_restrict_mem hW_open.measurableSet).mono fun s hs ↦ csInf_le hbdd ⟨s, hs, rfl⟩

private lemma essInf_eq_sInf_window_of_continuousOn {ν : ℝ} {D : Set ℝ} (hD : IsOpen D)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ s ∈ D, 0 ≤ Φ s) (hΦ_cont : ContinuousOn Φ D) (t : ℝ) :
    essInf Φ (volume.restrict (Ioo (t / ν) (ν * t) ∩ D)) =
      sInf (Φ '' (Ioo (t / ν) (ν * t) ∩ D)) := by
  rcases (Ioo (t / ν) (ν * t) ∩ D).eq_empty_or_nonempty with hempty | hne
  · have h0 : volume (Ioo (t / ν) (ν * t) ∩ D) = 0 := by simp [hempty]
    rw [essInf_window_eq_zero_of_measure_zero Φ h0, hempty]
    simp
  · refine le_antisymm ?_ (sInf_le_essInf_window hD hΦ_nonneg t).2
    set W := Ioo (t / ν) (ν * t) ∩ D
    have hW_open : IsOpen W := isOpen_Ioo.inter hD
    have hvol : volume W ≠ 0 := hW_open.measure_ne_zero volume hne
    by_contra! hlt
    obtain ⟨α, h1, h2⟩ := exists_between hlt
    obtain ⟨s₀, hs₀I, hs₀D, hs₀α⟩ := (sInf_window_lt_iff hΦ_nonneg hne α).mp h1
    have hopen_sub : IsOpen (W ∩ {s : ℝ | Φ s < α}) :=
      (hΦ_cont.mono inter_subset_right).isOpen_inter_preimage hW_open isOpen_Iio
    have hvol_sub : volume (Ioo (t / ν) (ν * t) ∩ (D ∩ {s : ℝ | Φ s < α})) ≠ 0 := by
      have heq : Ioo (t / ν) (ν * t) ∩ (D ∩ {s : ℝ | Φ s < α}) = W ∩ {s : ℝ | Φ s < α} := by
        ext s; simp only [W, mem_inter_iff, mem_ofPred_eq]; tauto
      rw [heq]
      exact hopen_sub.measure_ne_zero volume ⟨s₀, ⟨hs₀I, hs₀D⟩, hs₀α⟩
    exact ((essInf_window_lt_iff hD.measurableSet hΦ_nonneg hvol α).mpr hvol_sub).not_gt h2

private lemma mem_window_self_of_pos {ν t : ℝ} (hν : 1 < ν) (ht : 0 < t) :
    t ∈ Ioo (t / ν) (ν * t) :=
  ⟨div_lt_self ht hν, lt_mul_of_one_lt_left ht hν⟩

end PrivateWindowHelpers

/-- Nonnegativity of `windowedInf ν t₁ t₂ Φ t` when `Φ ≥ 0` on `(t₁, t₂)`. -/
theorem windowedInf_nonneg (ν t₁ t₂ : ℝ) {Φ : ℝ → ℝ} (hΦ : ∀ s ∈ Ioo t₁ t₂, 0 ≤ Φ s) (t : ℝ) :
    0 ≤ windowedInf ν t₁ t₂ Φ t :=
  (sInf_le_essInf_window isOpen_Ioo hΦ t).1

/-- Pointwise bound `windowedInf ν t₁ t₂ Φ t ≤ windowedEssInf ν t₁ t₂ Φ t` when `Φ ≥ 0` on
`(t₁, t₂)`. -/
theorem windowedInf_le_windowedEssInf (ν t₁ t₂ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ s ∈ Ioo t₁ t₂, 0 ≤ Φ s) (t : ℝ) :
    windowedInf ν t₁ t₂ Φ t ≤ windowedEssInf ν t₁ t₂ Φ t :=
  (sInf_le_essInf_window isOpen_Ioo hΦ t).2

/-- Nonnegativity of `windowedEssInf ν t₁ t₂ Φ t` when `Φ ≥ 0` on `(t₁, t₂)`. -/
theorem windowedEssInf_nonneg (ν t₁ t₂ : ℝ) {Φ : ℝ → ℝ} (hΦ : ∀ s ∈ Ioo t₁ t₂, 0 ≤ Φ s) (t : ℝ) :
    0 ≤ windowedEssInf ν t₁ t₂ Φ t :=
  (windowedInf_nonneg ν t₁ t₂ hΦ t).trans (windowedInf_le_windowedEssInf ν t₁ t₂ hΦ t)

/-- Nonnegativity of `windowedInfIoi ν t₁ Φ t` when `Φ ≥ 0` on `(t₁, +∞)`. -/
theorem windowedInfIoi_nonneg (ν t₁ : ℝ) {Φ : ℝ → ℝ} (hΦ : ∀ s ∈ Ioi t₁, 0 ≤ Φ s) (t : ℝ) :
    0 ≤ windowedInfIoi ν t₁ Φ t :=
  (sInf_le_essInf_window isOpen_Ioi hΦ t).1

/-- Pointwise bound `windowedInfIoi ν t₁ Φ t ≤ windowedEssInfIoi ν t₁ Φ t` when `Φ ≥ 0` on
`(t₁, +∞)`. -/
theorem windowedInfIoi_le_windowedEssInfIoi (ν t₁ : ℝ) {Φ : ℝ → ℝ}
    (hΦ : ∀ s ∈ Ioi t₁, 0 ≤ Φ s) (t : ℝ) :
    windowedInfIoi ν t₁ Φ t ≤ windowedEssInfIoi ν t₁ Φ t :=
  (sInf_le_essInf_window isOpen_Ioi hΦ t).2

/-- Nonnegativity of `windowedEssInfIoi ν t₁ Φ t` when `Φ ≥ 0` on `(t₁, +∞)`. -/
theorem windowedEssInfIoi_nonneg (ν t₁ : ℝ) {Φ : ℝ → ℝ} (hΦ : ∀ s ∈ Ioi t₁, 0 ≤ Φ s) (t : ℝ) :
    0 ≤ windowedEssInfIoi ν t₁ Φ t :=
  (windowedInfIoi_nonneg ν t₁ hΦ t).trans (windowedInfIoi_le_windowedEssInfIoi ν t₁ hΦ t)

/-- Upper semicontinuity of `windowedInf ν t₁ t₂ Φ` on `(t₁, t₂)` when `1 < ν`, `0 < t₁`, and
`Φ` is bounded below on `(t₁, t₂)`. -/
theorem upperSemicontinuousOn_windowedInf {ν t₁ t₂ : ℝ} (hν : 1 < ν) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} {B₀ : ℝ} (hΦ : ∀ s ∈ Ioo t₁ t₂, B₀ ≤ Φ s) :
    UpperSemicontinuousOn (windowedInf ν t₁ t₂ Φ) (Ioo t₁ t₂) :=
  (usc_and_meas_sInf_window hΦ).1.mono fun t ht ↦
    ⟨t, mem_window_self_of_pos hν (ht₁.trans ht.1), ht⟩

/-- Upper semicontinuity of `windowedEssInf ν t₁ t₂ Φ` on `(t₁, t₂)` when `1 < ν`, `0 < t₁`, and
`Φ` is bounded below on `(t₁, t₂)`. -/
theorem upperSemicontinuousOn_windowedEssInf {ν t₁ t₂ : ℝ} (hν : 1 < ν) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} {B₀ : ℝ} (hΦ : ∀ s ∈ Ioo t₁ t₂, B₀ ≤ Φ s) :
    UpperSemicontinuousOn (windowedEssInf ν t₁ t₂ Φ) (Ioo t₁ t₂) :=
  (usc_and_meas_essInf_window measurableSet_Ioo hΦ).1.mono fun t ht ↦
    (isOpen_Ioo.inter isOpen_Ioo).measure_ne_zero volume
      ⟨t, mem_window_self_of_pos hν (ht₁.trans ht.1), ht⟩

/-- Upper semicontinuity of `windowedInfIoi ν t₁ Φ` on `(t₁, +∞)` when `1 < ν`, `0 < t₁`, and
`Φ` is bounded below on `(t₁, +∞)`. -/
theorem upperSemicontinuousOn_windowedInfIoi {ν t₁ : ℝ} (hν : 1 < ν) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} {B₀ : ℝ} (hΦ : ∀ s ∈ Ioi t₁, B₀ ≤ Φ s) :
    UpperSemicontinuousOn (windowedInfIoi ν t₁ Φ) (Ioi t₁) :=
  (usc_and_meas_sInf_window hΦ).1.mono fun t ht ↦
    ⟨t, mem_window_self_of_pos hν (ht₁.trans ht), ht⟩

/-- Upper semicontinuity of `windowedEssInfIoi ν t₁ Φ` on `(t₁, +∞)` when `1 < ν`, `0 < t₁`, and
`Φ` is bounded below on `(t₁, +∞)`. -/
theorem upperSemicontinuousOn_windowedEssInfIoi {ν t₁ : ℝ} (hν : 1 < ν) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} {B₀ : ℝ} (hΦ : ∀ s ∈ Ioi t₁, B₀ ≤ Φ s) :
    UpperSemicontinuousOn (windowedEssInfIoi ν t₁ Φ) (Ioi t₁) :=
  (usc_and_meas_essInf_window measurableSet_Ioi hΦ).1.mono fun t ht ↦
    (isOpen_Ioo.inter isOpen_Ioi).measure_ne_zero volume
      ⟨t, mem_window_self_of_pos hν (ht₁.trans ht), ht⟩

/-- Borel measurability of `windowedInf ν t₁ t₂ Φ` when `Φ` is bounded below on `(t₁, t₂)`. -/
theorem measurable_windowedInf (ν t₁ t₂ : ℝ) {Φ : ℝ → ℝ} {B₀ : ℝ}
    (hΦ : ∀ s ∈ Ioo t₁ t₂, B₀ ≤ Φ s) :
    Measurable (windowedInf ν t₁ t₂ Φ) :=
  (usc_and_meas_sInf_window hΦ).2

/-- Borel measurability of `windowedEssInf ν t₁ t₂ Φ` when `Φ` is bounded below on `(t₁, t₂)`. -/
theorem measurable_windowedEssInf (ν t₁ t₂ : ℝ) {Φ : ℝ → ℝ} {B₀ : ℝ}
    (hΦ : ∀ s ∈ Ioo t₁ t₂, B₀ ≤ Φ s) :
    Measurable (windowedEssInf ν t₁ t₂ Φ) :=
  (usc_and_meas_essInf_window measurableSet_Ioo hΦ).2

/-- Borel measurability of `windowedInfIoi ν t₁ Φ` when `Φ` is bounded below on `(t₁, +∞)`. -/
theorem measurable_windowedInfIoi (ν t₁ : ℝ) {Φ : ℝ → ℝ} {B₀ : ℝ}
    (hΦ : ∀ s ∈ Ioi t₁, B₀ ≤ Φ s) :
    Measurable (windowedInfIoi ν t₁ Φ) :=
  (usc_and_meas_sInf_window hΦ).2

/-- Borel measurability of `windowedEssInfIoi ν t₁ Φ` when `Φ` is bounded below on `(t₁, +∞)`. -/
theorem measurable_windowedEssInfIoi (ν t₁ : ℝ) {Φ : ℝ → ℝ} {B₀ : ℝ}
    (hΦ : ∀ s ∈ Ioi t₁, B₀ ≤ Φ s) :
    Measurable (windowedEssInfIoi ν t₁ Φ) :=
  (usc_and_meas_essInf_window measurableSet_Ioi hΦ).2

/-- When `Φ` is nonnegative and continuous on `(t₁, t₂)`, `windowedEssInf` coincides everywhere
with `windowedInf`. -/
theorem windowedEssInf_eq_windowedInf_of_continuousOn (ν t₁ t₂ : ℝ) {Φ : ℝ → ℝ}
    (hΦ_nonneg : ∀ s ∈ Ioo t₁ t₂, 0 ≤ Φ s) (hΦ_cont : ContinuousOn Φ (Ioo t₁ t₂)) (t : ℝ) :
    windowedEssInf ν t₁ t₂ Φ t = windowedInf ν t₁ t₂ Φ t :=
  essInf_eq_sInf_window_of_continuousOn isOpen_Ioo hΦ_nonneg hΦ_cont t

/-- When `Φ` is nonnegative and continuous on `(t₁, +∞)`, `windowedEssInfIoi` coincides everywhere
with `windowedInfIoi`. -/
theorem windowedEssInfIoi_eq_windowedInfIoi_of_continuousOn (ν t₁ : ℝ) {Φ : ℝ → ℝ}
    (hΦ_nonneg : ∀ s ∈ Ioi t₁, 0 ≤ Φ s) (hΦ_cont : ContinuousOn Φ (Ioi t₁)) (t : ℝ) :
    windowedEssInfIoi ν t₁ Φ t = windowedInfIoi ν t₁ Φ t :=
  essInf_eq_sInf_window_of_continuousOn isOpen_Ioi hΦ_nonneg hΦ_cont t

end WindowedInfima

section LogarithmicJensen

section PrivatePartitionHelpers

private lemma measurable_comp_nonneg {H ψ : ℝ → ℝ} (hH_cont : ContinuousOn H (Ici (0 : ℝ)))
    (hψ_meas : Measurable ψ) (hψ_nonneg : ∀ t, 0 ≤ ψ t) :
    Measurable (fun t ↦ H (ψ t)) := by
  have hclamped : Continuous (fun x : ℝ ↦ H (max x 0)) :=
    hH_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  have heq : (fun t ↦ H (ψ t)) = fun t ↦ H (max (ψ t) 0) := by
    ext t; rw [max_eq_left (hψ_nonneg t)]
  rw [heq]
  exact hclamped.measurable.comp hψ_meas

private lemma setIntegral_inv_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioo a b) volume ∧
      ∫ s in Ioo a b, s⁻¹ = Real.log (b / a) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Icc a b) :=
    continuousOn_inv₀.mono fun s hs ↦ (ha.trans_le hs.1).ne'
  refine ⟨hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact integral_inv_of_pos ha (ha.trans_le hab)

private lemma diff_biUnion_Ioo_subset_image (a : ℕ → ℝ) (m : ℕ) :
    Ioo (a 0) (a m) \ (⋃ k ∈ Finset.range m, Ioo (a k) (a (k + 1))) ⊆
      (Finset.range (m + 1)).image a := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro x ⟨hxI, hxnot⟩
    simp only [Finset.mem_range, mem_iUnion, exists_prop, not_exists, not_and] at hxnot
    rcases lt_trichotomy x (a m) with hlt | rfl | hgt
    · have hx_sub : x ∈ Ioo (a 0) (a m) \ (⋃ k ∈ Finset.range m, Ioo (a k) (a (k + 1))) := by
        refine ⟨⟨hxI.1, hlt⟩, ?_⟩
        simp only [Finset.mem_range, mem_iUnion, exists_prop, not_exists, not_and]
        exact fun k hk ↦ hxnot k (by omega)
      exact Finset.image_subset_image (Finset.range_mono (Nat.le_succ _)) (ih hx_sub)
    · exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩
    · exact False.elim (hxnot m (by omega) ⟨hgt, hxI.2⟩)

private lemma ae_eq_biUnion_Ioo_of_strictMono {a : ℕ → ℝ} (ha : StrictMono a) (m : ℕ) :
    (⋃ k ∈ Finset.range m, Ioo (a k) (a (k + 1)) : Set ℝ) =ᵐ[volume] Ioo (a 0) (a m) := by
  have hsub : (⋃ k ∈ Finset.range m, Ioo (a k) (a (k + 1))) ⊆ Ioo (a 0) (a m) := by
    intro x hx
    simp only [Finset.mem_range, mem_iUnion] at hx
    obtain ⟨k, hk, hxk1, hxk2⟩ := hx
    exact ⟨(ha.monotone (Nat.zero_le k)).trans_lt hxk1, hxk2.trans_le (ha.monotone hk)⟩
  have hnull : volume (Ioo (a 0) (a m) \ (⋃ k ∈ Finset.range m, Ioo (a k) (a (k + 1)))) = 0 :=
    measure_mono_null (diff_biUnion_Ioo_subset_image a m) (Finset.measure_zero _ volume)
  exact ae_eq_set.mpr
    ⟨measure_mono_null (sdiff_eq_empty.mpr hsub ▸ Subset.rfl) measure_empty, hnull⟩

private lemma pairwiseDisjoint_Ioo_of_strictMono {a : ℕ → ℝ} (ha : StrictMono a) (m : ℕ) :
    (↑(Finset.range m) : Set ℕ).PairwiseDisjoint (fun k ↦ Ioo (a k) (a (k + 1))) := by
  intro j _ k _ hjk
  rw [Function.onFun, Set.disjoint_iff]
  intro x ⟨hxj, hxk⟩
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact (hxj.2.trans_le (ha.monotone hlt)).not_gt hxk.1
  · exact (hxk.2.trans_le (ha.monotone hgt)).not_gt hxj.1

private lemma logJensen_subinterval_bound {ν t₁ t₂ B δ₀ u v : ℝ} (hν : 1 < ν) (hB : 0 ≤ B)
    {H : ℝ → ℝ} (hmono : MonotoneOn H (Ici (0 : ℝ))) (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_uv : IntegrableOn (fun s ↦ Φ s / s) (Ioo u v) volume)
    (hg_meas : Measurable (fun t ↦ H (B * windowedEssInf ν t₁ t₂ Φ t) / t))
    (hu : 0 < u) (huv : u < v) (hv_le : v ≤ ν * u) (hsub : Ioo u v ⊆ Ioo t₁ t₂)
    (hB_le : B ≤ Real.log (v / u)) (hlog_le : Real.log (v / u) ≤ δ₀) :
    IntegrableOn (fun t ↦ H (B * windowedEssInf ν t₁ t₂ Φ t) / t) (Ioo u v) volume ∧
      0 ≤ ∫ s in Ioo u v, Φ s / s ∧
      ∫ t in Ioo u v, H (B * windowedEssInf ν t₁ t₂ Φ t) / t ≤
        δ₀ * H (∫ s in Ioo u v, Φ s / s) := by
  set Ik := Ioo u v
  have hμk_ne : volume.restrict Ik ≠ 0 :=
    Measure.restrict_eq_zero.not.mpr (isOpen_Ioo.measure_ne_zero volume (nonempty_Ioo.mpr huv))
  set ck := essInf Φ (volume.restrict Ik)
  have hck_nonneg : 0 ≤ ck :=
    le_essInf_of_ae_le 0
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hΦ_nonneg s (hsub hs))
      (isCoboundedUnder_ge_ae_real hμk_ne Φ)
  have hwin_le_ck : ∀ t ∈ Ik, windowedEssInf ν t₁ t₂ Φ t ≤ ck := fun t ht ↦ by
    have hIk_in_W : Ik ⊆ Ioo (t / ν) (ν * t) ∩ Ioo t₁ t₂ := fun s hs ↦
      ⟨⟨(div_lt_iff₀' (zero_lt_one.trans hν)).mpr (ht.2.trans_le (hv_le.trans
          (mul_le_mul_of_nonneg_left hs.1.le (zero_lt_one.trans hν).le))),
        hs.2.trans_le (hv_le.trans (mul_le_mul_of_nonneg_left ht.1.le
          (zero_lt_one.trans hν).le))⟩, hsub hs⟩
    exact essInf_antitone_measure
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hIk_in_W le_rfl))
      (isBoundedUnder_ge_restrict_of_forall (measurableSet_Ioo.inter measurableSet_Ioo)
        inter_subset_right hΦ_nonneg)
      (isCoboundedUnder_ge_ae_real hμk_ne Φ)
  obtain ⟨hinv_int, hinv_val⟩ := setIntegral_inv_Ioo hu huv.le
  have hIk_int_nonneg : 0 ≤ ∫ s in Ik, Φ s / s :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦
      div_nonneg (hΦ_nonneg s (hsub hs)) (hu.trans hs.1).le
  have hBck_le_int : B * ck ≤ ∫ s in Ik, Φ s / s := by
    have hae_ck : ∀ᵐ s ∂(volume.restrict Ik), ck * s⁻¹ ≤ Φ s / s := by
      filter_upwards [ae_essInf_le (isBoundedUnder_ge_restrict_of_forall measurableSet_Ioo
          hsub hΦ_nonneg), ae_restrict_mem measurableSet_Ioo] with s hs_ck hs_mem
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hs_ck (inv_nonneg.mpr (hu.trans hs_mem.1).le)
    calc B * ck ≤ Real.log (v / u) * ck := mul_le_mul_of_nonneg_right hB_le hck_nonneg
      _ = ∫ s in Ik, ck * s⁻¹ := by rw [integral_const_mul, hinv_val, mul_comm]
      _ ≤ ∫ s in Ik, Φ s / s := integral_mono_ae (hinv_int.const_mul ck) hΦ_uv hae_ck
  set Mk := H (∫ s in Ik, Φ s / s)
  have hψ_nn : ∀ t, 0 ≤ B * windowedEssInf ν t₁ t₂ Φ t := fun t ↦
    mul_nonneg hB (windowedEssInf_nonneg ν t₁ t₂ hΦ_nonneg t)
  have hg_le_dom : ∀ t ∈ Ik,
      0 ≤ H (B * windowedEssInf ν t₁ t₂ Φ t) / t ∧
        H (B * windowedEssInf ν t₁ t₂ Φ t) / t ≤ Mk * t⁻¹ := fun t ht ↦ by
    have ht_pos : 0 < t := hu.trans ht.1
    have hH_le : H (B * windowedEssInf ν t₁ t₂ Φ t) ≤ Mk :=
      hmono (hψ_nn t) hIk_int_nonneg
        ((mul_le_mul_of_nonneg_left (hwin_le_ck t ht) hB).trans hBck_le_int)
    refine ⟨div_nonneg (hH_nonneg _ (hψ_nn t)) ht_pos.le, ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hH_le (inv_nonneg.mpr ht_pos.le)
  have hg_Ik : IntegrableOn (fun t ↦ H (B * windowedEssInf ν t₁ t₂ Φ t) / t) Ik volume := by
    refine (hinv_int.const_mul Mk).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (hg_le_dom t ht).1]
    exact (hg_le_dom t ht).2
  have hint_g_le :
      ∫ t in Ik, H (B * windowedEssInf ν t₁ t₂ Φ t) / t ≤ δ₀ * Mk := by
    have hmono_int := setIntegral_mono_on hg_Ik (hinv_int.const_mul Mk) measurableSet_Ioo
      fun t ht ↦ (hg_le_dom t ht).2
    rw [integral_const_mul, hinv_val] at hmono_int
    exact hmono_int.trans
      ((mul_le_mul_of_nonneg_left hlog_le (hH_nonneg _ hIk_int_nonneg)).trans_eq (mul_comm Mk δ₀))
  exact ⟨hg_Ik, hIk_int_nonneg, hint_g_le⟩

private lemma logJensen_windowedEssInf_Ioo_core {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioo t₁ t₂) volume) :
    IntegrableOn
        (fun t ↦ H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t)
        (Ioo t₁ t₂) volume ∧
      logJensenConstA μ ν *
          ∫ t in Ioo t₁ t₂, H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t ≤
        H (∫ t in Ioo t₁ t₂, Φ t / t) := by
  have hmono := monotoneOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg
  have hcont := continuousOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg
  set δ₀ := min (Real.log μ) (Real.log ν)
  have hδ₀_pos : 0 < δ₀ := lt_min (Real.log_pos hμ) (Real.log_pos hν)
  have hB_pos : 0 < logJensenConstB μ ν := logJensenConstB_pos hμ hν
  set L := Real.log (t₂ / t₁)
  have hL_ge_δ₀ : δ₀ ≤ L :=
    (min_le_left _ _).trans (Real.log_le_log (zero_lt_one.trans hμ) ((le_div_iff₀ ht₁).mpr ht₁₂))
  have hquot_ge_one : 1 ≤ L / δ₀ := (one_le_div hδ₀_pos).mpr hL_ge_δ₀
  set m : ℕ := ⌈L / δ₀⌉₊
  have hm_pos : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr (zero_lt_one.trans_le hquot_ge_one))
  have hm_le : (m : ℝ) ≤ 2 * (L / δ₀) := by
    have hlt := Nat.ceil_lt_add_one (zero_le_one.trans hquot_ge_one); linarith
  set r : ℝ := L / (m : ℝ)
  have hr_pos : 0 < r := div_pos (hδ₀_pos.trans_le hL_ge_δ₀) hm_pos
  have hr_le_δ₀ : r ≤ δ₀ :=
    (div_le_iff₀ hm_pos).mpr (((div_le_iff₀ hδ₀_pos).mp (Nat.le_ceil _)).trans_eq (mul_comm _ _))
  have hB_le_r : logJensenConstB μ ν ≤ r := by
    rw [logJensenConstB_def, le_div_iff₀ hm_pos]
    exact (mul_le_mul_of_nonneg_left hm_le (half_pos hδ₀_pos).le).trans_eq
      (by field_simp [hδ₀_pos.ne'])
  set a : ℕ → ℝ := fun k ↦ t₁ * Real.exp ((k : ℝ) * r)
  have ha0 : a 0 = t₁ := by simp [a]
  have ham : a m = t₂ := by
    dsimp only [a, r]
    rw [mul_div_cancel₀ _ hm_pos.ne', Real.exp_log (div_pos (ht₁.trans_le
      ((le_mul_of_one_le_left ht₁.le hμ.le).trans ht₁₂)) ht₁), mul_div_cancel₀ _ ht₁.ne']
  have ha_pos : ∀ k, 0 < a k := fun k ↦ mul_pos ht₁ (Real.exp_pos _)
  have ha_strict : StrictMono a := fun j k hjk ↦
    mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hjk) hr_pos)) ht₁
  have ha_ratio : ∀ k, a (k + 1) / a k = Real.exp r := fun k ↦ by
    dsimp only [a]
    rw [mul_div_mul_left _ _ ht₁.ne', ← Real.exp_sub, Nat.cast_add, Nat.cast_one]; ring_nf
  have hexp_r_le_ν : Real.exp r ≤ ν :=
    (Real.exp_le_exp.mpr (hr_le_δ₀.trans (min_le_right _ _))).trans_eq
      (Real.exp_log (zero_lt_one.trans hν))
  set g : ℝ → ℝ := fun t ↦ H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t
  have hg_meas : Measurable g :=
    (measurable_comp_nonneg hcont
      (measurable_const.mul (measurable_windowedEssInf ν t₁ t₂ hΦ_nonneg))
      (fun t ↦ mul_nonneg hB_pos.le (windowedEssInf_nonneg ν t₁ t₂ hΦ_nonneg t))).div measurable_id
  have hIk_sub : ∀ k ∈ Finset.range m, Ioo (a k) (a (k + 1)) ⊆ Ioo t₁ t₂ := fun k hk x hx ↦ by
    rw [← ha0, ← ham]
    exact ⟨(ha_strict.monotone (Nat.zero_le k)).trans_lt hx.1,
      hx.2.trans_le (ha_strict.monotone (Finset.mem_range.mp hk))⟩
  have hIk_step : ∀ k ∈ Finset.range m,
      IntegrableOn g (Ioo (a k) (a (k + 1))) volume ∧
        0 ≤ ∫ s in Ioo (a k) (a (k + 1)), Φ s / s ∧
        ∫ t in Ioo (a k) (a (k + 1)), g t ≤
          δ₀ * H (∫ s in Ioo (a k) (a (k + 1)), Φ s / s) := fun k hk ↦ by
    have hlog_eq : Real.log (a (k + 1) / a k) = r := by rw [ha_ratio k, Real.log_exp]
    have hv_le : a (k + 1) ≤ ν * a k :=
      (div_le_iff₀ (ha_pos k)).mp ((ha_ratio k).trans_le hexp_r_le_ν)
    exact logJensen_subinterval_bound hν hB_pos.le hmono hH_nonneg hΦ_nonneg
      (hΦ_int.mono_set (hIk_sub k hk)) hg_meas (ha_pos k) (ha_strict (Nat.lt_succ_self k))
      hv_le (hIk_sub k hk) (hlog_eq ▸ hB_le_r) (hlog_eq ▸ hr_le_δ₀)
  have hae_part :
      (⋃ k ∈ Finset.range m, Ioo (a k) (a (k + 1)) : Set ℝ) =ᵐ[volume] Ioo t₁ t₂ := by
    simpa only [ha0, ham] using ae_eq_biUnion_Ioo_of_strictMono ha_strict m
  have hdisj := pairwiseDisjoint_Ioo_of_strictMono ha_strict m
  have hg_int : IntegrableOn g (Ioo t₁ t₂) volume :=
    (integrableOn_finset_iUnion.mpr fun k hk ↦ (hIk_step k hk).1).congr_set_ae hae_part.symm
  have hsum_g : ∫ t in Ioo t₁ t₂, g t =
      ∑ k ∈ Finset.range m, ∫ t in Ioo (a k) (a (k + 1)), g t := by
    rw [← setIntegral_congr_set hae_part,
      integral_biUnion_finset (Finset.range m) (fun _ _ ↦ measurableSet_Ioo) hdisj
        fun k hk ↦ (hIk_step k hk).1]
  have hsum_Φ : ∫ s in Ioo t₁ t₂, Φ s / s =
      ∑ k ∈ Finset.range m, ∫ s in Ioo (a k) (a (k + 1)), Φ s / s := by
    rw [← setIntegral_congr_set hae_part,
      integral_biUnion_finset (Finset.range m) (fun _ _ ↦ measurableSet_Ioo) hdisj
        fun k hk ↦ hΦ_int.mono_set (hIk_sub k hk)]
  have htot : ∫ t in Ioo t₁ t₂, g t ≤ δ₀ * H (∫ s in Ioo t₁ t₂, Φ s / s) := by
    calc ∫ t in Ioo t₁ t₂, g t
        = ∑ k ∈ Finset.range m, ∫ t in Ioo (a k) (a (k + 1)), g t := hsum_g
      _ ≤ ∑ k ∈ Finset.range m, δ₀ * H (∫ s in Ioo (a k) (a (k + 1)), Φ s / s) :=
          Finset.sum_le_sum fun k hk ↦ (hIk_step k hk).2.2
      _ = δ₀ * ∑ k ∈ Finset.range m, H (∫ s in Ioo (a k) (a (k + 1)), Φ s / s) := by
          rw [← Finset.mul_sum]
      _ ≤ δ₀ * H (∑ k ∈ Finset.range m, ∫ s in Ioo (a k) (a (k + 1)), Φ s / s) :=
          mul_le_mul_of_nonneg_left
            (convexOn_Ici_sum_le hconv hH0 (Finset.range m) fun k hk ↦ (hIk_step k hk).2.1)
            hδ₀_pos.le
      _ = δ₀ * H (∫ s in Ioo t₁ t₂, Φ s / s) := by rw [← hsum_Φ]
  refine ⟨hg_int, ?_⟩
  rw [logJensenConstA_def]
  have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hδ₀_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hδ₀_pos.ne', one_mul] at hmul

private lemma integrableOn_and_integral_mono_windowed {B : ℝ} (hB : 0 ≤ B)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) {D : Set ℝ} (hD : MeasurableSet D)
    (hD_pos : ∀ t ∈ D, 0 < t) {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁_meas : Measurable ψ₁)
    (hψ₁_nn : ∀ t, 0 ≤ ψ₁ t) (hψ₂_nn : ∀ t, 0 ≤ ψ₂ t) (hle : ∀ t, ψ₁ t ≤ ψ₂ t)
    (hint₂ : IntegrableOn (fun t ↦ H (B * ψ₂ t) / t) D volume) :
    IntegrableOn (fun t ↦ H (B * ψ₁ t) / t) D volume ∧
      ∫ t in D, H (B * ψ₁ t) / t ≤ ∫ t in D, H (B * ψ₂ t) / t := by
  have hmono := monotoneOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg
  have hcont := continuousOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg
  have hmeas₁ : Measurable (fun t ↦ H (B * ψ₁ t) / t) :=
    (measurable_comp_nonneg hcont (measurable_const.mul hψ₁_meas)
      fun t ↦ mul_nonneg hB (hψ₁_nn t)).div measurable_id
  have hdom : ∀ t ∈ D, H (B * ψ₁ t) / t ≤ H (B * ψ₂ t) / t := fun t ht ↦
    div_le_div_of_nonneg_right
      (hmono (mul_nonneg hB (hψ₁_nn t)) (mul_nonneg hB (hψ₂_nn t))
        (mul_le_mul_of_nonneg_left (hle t) hB))
      (hD_pos t ht).le
  have hint₁ : IntegrableOn (fun t ↦ H (B * ψ₁ t) / t) D volume := by
    refine hint₂.mono' hmeas₁.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (hH_nonneg _ (mul_nonneg hB (hψ₁_nn t))) (hD_pos t ht).le)]
    exact hdom t ht
  exact ⟨hint₁, setIntegral_mono_on hint₁ hint₂ hD hdom⟩

private lemma lintegral_convex_window_le_of_real {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) {D : Set ℝ} (hD : MeasurableSet D)
    (hD_pos : ∀ t ∈ D, 0 < t) {Φ ψ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ D, 0 ≤ Φ t)
    (hΦ_meas : AEMeasurable Φ (volume.restrict D)) (hψ_nn : ∀ t, 0 ≤ ψ t)
    (hreal : IntegrableOn (fun t ↦ Φ t / t) D volume →
      IntegrableOn (fun t ↦ H (B * ψ t) / t) D volume ∧
        A * ∫ t in D, H (B * ψ t) / t ≤ H (∫ t in D, Φ t / t)) :
    ENNReal.ofReal A * ∫⁻ t in D, ENNReal.ofReal (H (B * ψ t) / t) ≤
      ennrealConvexLift H (∫⁻ t in D, ENNReal.ofReal (Φ t / t)) := by
  have hmono := monotoneOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg
  rcases eq_or_ne (∫⁻ t in D, ENNReal.ofReal (Φ t / t)) ⊤ with htop | hfin
  · rw [htop]
    rcases eq_zero_or_top_of_convexOn_Ici hconv hH0 hH_nonneg with hzero | hlift_top
    · have h0_fn : ∀ t ∈ D, ENNReal.ofReal (H (B * ψ t) / t) = 0 := fun t _ ↦ by
        rw [hzero _ (mul_nonneg hB (hψ_nn t)), zero_div, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun hD h0_fn, lintegral_zero, mul_zero]
      exact zero_le
    · rw [hlift_top]; exact le_top
  · have hΦ_int : IntegrableOn (fun t ↦ Φ t / t) D volume := by
      refine ⟨(hΦ_meas.div measurable_id.aemeasurable).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lt_top_iff_ne_top]
      rwa [setLIntegral_congr_fun hD fun t ht ↦
        Real.eNorm_eq_ofReal (div_nonneg (hΦ_nonneg t ht) (hD_pos t ht).le)]
    obtain ⟨hg_int, hg_le⟩ := hreal hΦ_int
    have hg_nn : 0 ≤ᵐ[volume.restrict D] fun t ↦ H (B * ψ t) / t :=
      (ae_restrict_mem hD).mono fun t ht ↦
        div_nonneg (hH_nonneg _ (mul_nonneg hB (hψ_nn t))) (hD_pos t ht).le
    have hΦ_nn : 0 ≤ᵐ[volume.restrict D] fun t ↦ Φ t / t :=
      (ae_restrict_mem hD).mono fun t ht ↦ div_nonneg (hΦ_nonneg t ht) (hD_pos t ht).le
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, ← ENNReal.ofReal_mul hA,
      ← ofReal_integral_eq_lintegral_ofReal hΦ_int hΦ_nn,
      ennrealConvexLift_ofReal hmono (integral_nonneg_of_ae hΦ_nn)]
    exact ENNReal.ofReal_le_ofReal hg_le

end PrivatePartitionHelpers

/-- **Integrability in Kon'kov's bounded-interval logarithmic Jensen inequality**: for `1 < μ`,
`1 < ν`, `0 < t₁`, `μ * t₁ ≤ t₂`, zero-anchored nonnegative convex `H` on `[0, +∞)`, and
`Φ ≥ 0` on `(t₁, t₂)` with `t ↦ Φ t / t` integrable on `(t₁, t₂)`, the transformed function
`t ↦ H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t` is integrable on `(t₁, t₂)`. -/
theorem integrableOn_convex_windowedEssInf_div {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioo t₁ t₂) volume) :
    IntegrableOn
      (fun t ↦ H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t)
      (Ioo t₁ t₂) volume :=
  (logJensen_windowedEssInf_Ioo_core hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂ hΦ_nonneg hΦ_int).1

/-- **Kon'kov's logarithmic-measure windowed-essential-infimum Jensen inequality on `(t₁, t₂)`**:
for `1 < μ`, `1 < ν`, `0 < t₁`, `μ * t₁ ≤ t₂`, convex `H : ℝ → ℝ` on `[0, +∞)` with `H 0 = 0` and
`∀ x ≥ 0, 0 ≤ H x`, and nonnegative `Φ` on `(t₁, t₂)` with `t ↦ Φ t / t` integrable on `(t₁, t₂)`,
`logJensenConstA μ ν * ∫ t in Ioo t₁ t₂, H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t`
is at most `H (∫ t in Ioo t₁ t₂, Φ t / t)`. -/
theorem logJensen_windowedEssInf_Ioo_le {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioo t₁ t₂) volume) :
    logJensenConstA μ ν *
        ∫ t in Ioo t₁ t₂, H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t ≤
      H (∫ t in Ioo t₁ t₂, Φ t / t) :=
  (logJensen_windowedEssInf_Ioo_core hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂ hΦ_nonneg hΦ_int).2

/-- `IntervalIntegrable` counterpart of `integrableOn_convex_windowedEssInf_div` on `t₁..t₂`. -/
theorem intervalIntegrable_convex_windowedEssInf_div {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_int : IntervalIntegrable (fun t ↦ Φ t / t) volume t₁ t₂) :
    IntervalIntegrable
      (fun t ↦ H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t) volume t₁ t₂ := by
  have hle : t₁ ≤ t₂ := (le_mul_of_one_le_left ht₁.le hμ.le).trans ht₁₂
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle] at hΦ_int ⊢
  exact integrableOn_convex_windowedEssInf_div hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂ hΦ_nonneg hΦ_int

/-- `intervalIntegral` (`∫ t in t₁..t₂, ...`) formulation of Kon'kov's logarithmic-measure
windowed-essential-infimum Jensen inequality. -/
theorem logJensen_windowedEssInf_intervalIntegral_le {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_int : IntervalIntegrable (fun t ↦ Φ t / t) volume t₁ t₂) :
    logJensenConstA μ ν *
        (∫ t in t₁..t₂, H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t) ≤
      H (∫ t in t₁..t₂, Φ t / t) := by
  have hle : t₁ ≤ t₂ := (le_mul_of_one_le_left ht₁.le hμ.le).trans ht₁₂
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact logJensen_windowedEssInf_Ioo_le hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂ hΦ_nonneg
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hΦ_int)

/-- Integrability of `t ↦ H (logJensenConstB μ ν * windowedInf ν t₁ t₂ Φ t) / t` on `(t₁, t₂)`. -/
theorem integrableOn_convex_windowedInf_div {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioo t₁ t₂) volume) :
    IntegrableOn
      (fun t ↦ H (logJensenConstB μ ν * windowedInf ν t₁ t₂ Φ t) / t)
      (Ioo t₁ t₂) volume :=
  (integrableOn_and_integral_mono_windowed (logJensenConstB_pos hμ hν).le hconv hH0 hH_nonneg
    measurableSet_Ioo (fun _ ht ↦ ht₁.trans ht.1) (measurable_windowedInf ν t₁ t₂ hΦ_nonneg)
    (windowedInf_nonneg ν t₁ t₂ hΦ_nonneg) (windowedEssInf_nonneg ν t₁ t₂ hΦ_nonneg)
    (windowedInf_le_windowedEssInf ν t₁ t₂ hΦ_nonneg)
    (integrableOn_convex_windowedEssInf_div hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂ hΦ_nonneg hΦ_int)).1

/-- Pointwise-infimum (`windowedInf`) corollary of Kon'kov's logarithmic-measure Jensen inequality
on `(t₁, t₂)`. -/
theorem logJensen_windowedInf_Ioo_le {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioo t₁ t₂) volume) :
    logJensenConstA μ ν *
        ∫ t in Ioo t₁ t₂, H (logJensenConstB μ ν * windowedInf ν t₁ t₂ Φ t) / t ≤
      H (∫ t in Ioo t₁ t₂, Φ t / t) := by
  have hle := (integrableOn_and_integral_mono_windowed (logJensenConstB_pos hμ hν).le hconv hH0
    hH_nonneg measurableSet_Ioo (fun _ ht ↦ ht₁.trans ht.1)
    (measurable_windowedInf ν t₁ t₂ hΦ_nonneg) (windowedInf_nonneg ν t₁ t₂ hΦ_nonneg)
    (windowedEssInf_nonneg ν t₁ t₂ hΦ_nonneg) (windowedInf_le_windowedEssInf ν t₁ t₂ hΦ_nonneg)
    (integrableOn_convex_windowedEssInf_div hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂
      hΦ_nonneg hΦ_int)).2
  exact (mul_le_mul_of_nonneg_left hle (logJensenConstA_pos hμ hν).le).trans
    (logJensen_windowedEssInf_Ioo_le hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂ hΦ_nonneg hΦ_int)

/-- `intervalIntegral` (`∫ t in t₁..t₂, ...`) pointwise-infimum (`windowedInf`) corollary of
Kon'kov's logarithmic-measure Jensen inequality. -/
theorem logJensen_windowedInf_intervalIntegral_le {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_int : IntervalIntegrable (fun t ↦ Φ t / t) volume t₁ t₂) :
    logJensenConstA μ ν *
        (∫ t in t₁..t₂, H (logJensenConstB μ ν * windowedInf ν t₁ t₂ Φ t) / t) ≤
      H (∫ t in t₁..t₂, Φ t / t) := by
  have hle : t₁ ≤ t₂ := (le_mul_of_one_le_left ht₁.le hμ.le).trans ht₁₂
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact logJensen_windowedInf_Ioo_le hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂ hΦ_nonneg
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hΦ_int)

/-- **Unconditional `ℝ≥0∞` (`lintegral`) logarithmic-measure Jensen inequality on `(t₁, t₂)`**:
requires only `AEMeasurable Φ` and `0 ≤ Φ` on `(t₁, t₂)`, with no integrability assumption. -/
theorem lintegral_convex_windowedEssInf_Ioo_le {μ ν t₁ t₂ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁) (ht₁₂ : μ * t₁ ≤ t₂)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioo t₁ t₂, 0 ≤ Φ t)
    (hΦ_meas : AEMeasurable Φ (volume.restrict (Ioo t₁ t₂))) :
    ENNReal.ofReal (logJensenConstA μ ν) *
        ∫⁻ t in Ioo t₁ t₂,
          ENNReal.ofReal (H (logJensenConstB μ ν * windowedEssInf ν t₁ t₂ Φ t) / t) ≤
      ennrealConvexLift H (∫⁻ t in Ioo t₁ t₂, ENNReal.ofReal (Φ t / t)) :=
  lintegral_convex_window_le_of_real (logJensenConstA_pos hμ hν).le (logJensenConstB_pos hμ hν).le
    hconv hH0 hH_nonneg measurableSet_Ioo (fun _ ht ↦ ht₁.trans ht.1) hΦ_nonneg hΦ_meas
    (windowedEssInf_nonneg ν t₁ t₂ hΦ_nonneg)
    (logJensen_windowedEssInf_Ioo_core hμ hν hconv hH0 hH_nonneg ht₁ ht₁₂ hΦ_nonneg)

private lemma logJensen_windowedEssInfIoi_core {μ ν t₁ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioi t₁, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioi t₁) volume) :
    IntegrableOn
        (fun t ↦ H (logJensenConstB μ ν * windowedEssInfIoi ν t₁ Φ t) / t)
        (Ioi t₁) volume ∧
      logJensenConstA μ ν *
          ∫ t in Ioi t₁, H (logJensenConstB μ ν * windowedEssInfIoi ν t₁ Φ t) / t ≤
        H (∫ t in Ioi t₁, Φ t / t) := by
  have hmono := monotoneOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg
  have hcont := continuousOn_Ici_of_convexOn_map_zero_nonneg hconv hH0 hH_nonneg
  have hA_pos := logJensenConstA_pos hμ hν
  have hB_pos := logJensenConstB_pos hμ hν
  set g : ℝ → ℝ := fun t ↦ H (logJensenConstB μ ν * windowedEssInfIoi ν t₁ Φ t) / t
  have hψ_nonneg : ∀ t, 0 ≤ logJensenConstB μ ν * windowedEssInfIoi ν t₁ Φ t := fun t ↦
    mul_nonneg hB_pos.le (windowedEssInfIoi_nonneg ν t₁ hΦ_nonneg t)
  have hg_meas : Measurable g :=
    (measurable_comp_nonneg hcont (measurable_const.mul (measurable_windowedEssInfIoi ν t₁
      hΦ_nonneg)) hψ_nonneg).div measurable_id
  set S : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) * (μ * t₁)
  set R : ℕ → ℝ := fun k ↦ ν * S k
  have hμt₁_pos : 0 < μ * t₁ := mul_pos (zero_lt_one.trans hμ) ht₁
  have hR_ge : ∀ k, μ * t₁ ≤ R k := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hSk : μ * t₁ ≤ S k := le_mul_of_one_le_left hμt₁_pos.le (by linarith)
    exact hSk.trans (le_mul_of_one_le_left (hμt₁_pos.le.trans hSk) hν.le)
  have hwin_eq : ∀ k, ∀ t ∈ Ioo t₁ (S k),
      windowedEssInfIoi ν t₁ Φ t = windowedEssInf ν t₁ (R k) Φ t := fun k t ht ↦ by
    have hset : Ioo (t / ν) (ν * t) ∩ Ioi t₁ = Ioo (t / ν) (ν * t) ∩ Ioo t₁ (R k) := by
      ext s
      simp only [mem_inter_iff, mem_Ioi]
      exact ⟨fun ⟨hsI, hs1⟩ ↦ ⟨hsI, hs1, hsI.2.trans (mul_lt_mul_of_pos_left ht.2
        (zero_lt_one.trans hν))⟩, fun ⟨hsI, hs1, _⟩ ↦ ⟨hsI, hs1⟩⟩
    rw [windowedEssInfIoi_def, windowedEssInf_def, hset]
  set M := (logJensenConstA μ ν)⁻¹ * H (∫ t in Ioi t₁, Φ t / t)
  have hΦ_Ioi_nn : 0 ≤ ∫ t in Ioi t₁, Φ t / t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ div_nonneg (hΦ_nonneg t ht) (ht₁.trans ht).le
  have hM_nonneg : 0 ≤ M := mul_nonneg (inv_nonneg.mpr hA_pos.le) (hH_nonneg _ hΦ_Ioi_nn)
  have hSk_bound : ∀ k, ∫⁻ t in Ioo t₁ (S k), ENNReal.ofReal (g t) ≤ ENNReal.ofReal M := fun k ↦ by
    have hΦ_Rk_nn : ∀ t ∈ Ioo t₁ (R k), 0 ≤ Φ t := fun t ht ↦ hΦ_nonneg t ht.1
    have hΦ_Rk_int : IntegrableOn (fun t ↦ Φ t / t) (Ioo t₁ (R k)) volume :=
      hΦ_int.mono_set Ioo_subset_Ioi_self
    obtain ⟨hg_Rk_int, hg_Rk_le⟩ :=
      logJensen_windowedEssInf_Ioo_core hμ hν hconv hH0 hH_nonneg ht₁ (hR_ge k) hΦ_Rk_nn hΦ_Rk_int
    have hS_sub_R : Ioo t₁ (S k) ⊆ Ioo t₁ (R k) :=
      Ioo_subset_Ioo_right (le_mul_of_one_le_left (mul_pos (by positivity) hμt₁_pos).le hν.le)
    have hcongr : ∫⁻ t in Ioo t₁ (S k), ENNReal.ofReal (g t) =
        ∫⁻ t in Ioo t₁ (S k),
          ENNReal.ofReal (H (logJensenConstB μ ν * windowedEssInf ν t₁ (R k) Φ t) / t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp only [g, hwin_eq k t ht]
    have hg_Rk_ae_nn : 0 ≤ᵐ[volume.restrict (Ioo t₁ (R k))]
        fun t ↦ H (logJensenConstB μ ν * windowedEssInf ν t₁ (R k) Φ t) / t :=
      (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        div_nonneg (hH_nonneg _ (mul_nonneg hB_pos.le
          (windowedEssInf_nonneg ν t₁ (R k) hΦ_Rk_nn t))) (ht₁.trans ht.1).le
    have hint_Rk_le_Ioi : ∫ t in Ioo t₁ (R k), Φ t / t ≤ ∫ t in Ioi t₁, Φ t / t :=
      setIntegral_mono_set hΦ_int
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          div_nonneg (hΦ_nonneg t ht) (ht₁.trans ht).le)
        (Eventually.of_forall Ioo_subset_Ioi_self)
    have hint_Rk_nn : 0 ≤ ∫ t in Ioo t₁ (R k), Φ t / t :=
      setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        div_nonneg (hΦ_Rk_nn t ht) (ht₁.trans ht.1).le
    have hreal_bound :
        ∫ t in Ioo t₁ (R k), H (logJensenConstB μ ν * windowedEssInf ν t₁ (R k) Φ t) / t ≤ M := by
      have h1 := mul_le_mul_of_nonneg_left hg_Rk_le (inv_nonneg.mpr hA_pos.le)
      rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (hmono hint_Rk_nn hΦ_Ioi_nn hint_Rk_le_Ioi) (inv_nonneg.mpr hA_pos.le))
    calc ∫⁻ t in Ioo t₁ (S k), ENNReal.ofReal (g t)
        ≤ ∫⁻ t in Ioo t₁ (R k),
            ENNReal.ofReal (H (logJensenConstB μ ν * windowedEssInf ν t₁ (R k) Φ t) / t) :=
          hcongr.trans_le (lintegral_mono_set hS_sub_R)
      _ = ENNReal.ofReal (∫ t in Ioo t₁ (R k),
            H (logJensenConstB μ ν * windowedEssInf ν t₁ (R k) Φ t) / t) :=
          (ofReal_integral_eq_lintegral_ofReal hg_Rk_int hg_Rk_ae_nn).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hreal_bound
  set fk : ℕ → ℝ → ℝ≥0∞ := fun k ↦ (Ioo t₁ (S k)).indicator (fun t ↦ ENNReal.ofReal (g t))
  have hfk_meas : ∀ k, Measurable (fk k) := fun k ↦
    (ENNReal.measurable_ofReal.comp hg_meas).indicator measurableSet_Ioo
  have hfk_mono : Monotone fk := fun j k hjk t ↦
    indicator_le_indicator_of_subset (Ioo_subset_Ioo_right (mul_le_mul_of_nonneg_right
      (by linarith [(Nat.cast_le (α := ℝ)).mpr hjk]) hμt₁_pos.le)) (fun _ ↦ zero_le) t
  have hfk_sup : (fun t ↦ ⨆ k, fk k t) = (Ioi t₁).indicator (fun t ↦ ENNReal.ofReal (g t)) := by
    ext t
    by_cases ht : t ∈ Ioi t₁
    · obtain ⟨k, hk⟩ := exists_nat_gt (t / (μ * t₁))
      have ht_mem : t ∈ Ioo t₁ (S k) := ⟨ht, by
        have hlt : t < (k : ℝ) * (μ * t₁) := (div_lt_iff₀ hμt₁_pos).mp hk
        dsimp only [S]; linarith⟩
      rw [indicator_of_mem ht]
      refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup_of_le k (by simp [fk, ht_mem]))
      by_cases hj : t ∈ Ioo t₁ (S j) <;> simp [fk, hj]
    · simp only [fk, indicator_of_notMem ht]
      exact ENNReal.iSup_eq_zero.mpr fun k ↦
        indicator_of_notMem (fun (hmem : t ∈ Ioo t₁ (S k)) ↦ ht hmem.1) _
  have hlintegral_le : ∫⁻ t in Ioi t₁, ENNReal.ofReal (g t) ≤ ENNReal.ofReal M := by
    rw [← lintegral_indicator measurableSet_Ioi, ← hfk_sup, lintegral_iSup hfk_meas hfk_mono]
    refine iSup_le fun k ↦ ?_
    dsimp only [fk]
    rw [lintegral_indicator measurableSet_Ioo]
    exact hSk_bound k
  have hg_int : IntegrableOn g (Ioi t₁) volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      Real.eNorm_eq_ofReal (div_nonneg (hH_nonneg _ (hψ_nonneg t)) (ht₁.trans ht).le)]
    exact hlintegral_le.trans_lt ENNReal.ofReal_lt_top
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ioi t₁)] g :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
      div_nonneg (hH_nonneg _ (hψ_nonneg t)) (ht₁.trans ht).le
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn] at hlintegral_le
  refine ⟨hg_int, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left
    ((ENNReal.ofReal_le_ofReal_iff hM_nonneg).mp hlintegral_le) hA_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at hmul

/-- **Integrability in Kon'kov's unbounded half-line logarithmic Jensen inequality**: on
`(t₁, +∞)` (`0 < t₁`), integrability of `t ↦ Φ t / t` implies integrability of
`t ↦ H (logJensenConstB μ ν * windowedEssInfIoi ν t₁ Φ t) / t`. -/
theorem integrableOn_convex_windowedEssInfIoi_div {μ ν t₁ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioi t₁, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioi t₁) volume) :
    IntegrableOn
      (fun t ↦ H (logJensenConstB μ ν * windowedEssInfIoi ν t₁ Φ t) / t)
      (Ioi t₁) volume :=
  (logJensen_windowedEssInfIoi_core hμ hν hconv hH0 hH_nonneg ht₁ hΦ_nonneg hΦ_int).1

/-- **Kon'kov's logarithmic-measure windowed-essential-infimum Jensen inequality on `(t₁, +∞)`**:
for `1 < μ`, `1 < ν`, `0 < t₁`, convex `H : ℝ → ℝ` on `[0, +∞)` with `H 0 = 0` and `0 ≤ H`, and
nonnegative `Φ` on `(t₁, +∞)` with `t ↦ Φ t / t` integrable on `(t₁, +∞)`,
`logJensenConstA μ ν * ∫ t in Ioi t₁, H (logJensenConstB μ ν * windowedEssInfIoi ν t₁ Φ t) / t ≤
H (∫ t in Ioi t₁, Φ t / t)`. -/
theorem logJensen_windowedEssInfIoi_le {μ ν t₁ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioi t₁, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioi t₁) volume) :
    logJensenConstA μ ν *
        ∫ t in Ioi t₁, H (logJensenConstB μ ν * windowedEssInfIoi ν t₁ Φ t) / t ≤
      H (∫ t in Ioi t₁, Φ t / t) :=
  (logJensen_windowedEssInfIoi_core hμ hν hconv hH0 hH_nonneg ht₁ hΦ_nonneg hΦ_int).2

/-- Integrability of `t ↦ H (logJensenConstB μ ν * windowedInfIoi ν t₁ Φ t) / t` on `(t₁, +∞)`. -/
theorem integrableOn_convex_windowedInfIoi_div {μ ν t₁ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioi t₁, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioi t₁) volume) :
    IntegrableOn
      (fun t ↦ H (logJensenConstB μ ν * windowedInfIoi ν t₁ Φ t) / t)
      (Ioi t₁) volume :=
  (integrableOn_and_integral_mono_windowed (logJensenConstB_pos hμ hν).le hconv hH0 hH_nonneg
    measurableSet_Ioi (fun _ ht ↦ ht₁.trans ht) (measurable_windowedInfIoi ν t₁ hΦ_nonneg)
    (windowedInfIoi_nonneg ν t₁ hΦ_nonneg) (windowedEssInfIoi_nonneg ν t₁ hΦ_nonneg)
    (windowedInfIoi_le_windowedEssInfIoi ν t₁ hΦ_nonneg)
    (integrableOn_convex_windowedEssInfIoi_div hμ hν hconv hH0 hH_nonneg ht₁ hΦ_nonneg hΦ_int)).1

/-- Pointwise-infimum (`windowedInfIoi`) corollary of Kon'kov's logarithmic-measure Jensen
inequality on `(t₁, +∞)`. -/
theorem logJensen_windowedInfIoi_le {μ ν t₁ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioi t₁, 0 ≤ Φ t)
    (hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioi t₁) volume) :
    logJensenConstA μ ν *
        ∫ t in Ioi t₁, H (logJensenConstB μ ν * windowedInfIoi ν t₁ Φ t) / t ≤
      H (∫ t in Ioi t₁, Φ t / t) := by
  have hle := (integrableOn_and_integral_mono_windowed (logJensenConstB_pos hμ hν).le hconv hH0
    hH_nonneg measurableSet_Ioi (fun _ ht ↦ ht₁.trans ht)
    (measurable_windowedInfIoi ν t₁ hΦ_nonneg) (windowedInfIoi_nonneg ν t₁ hΦ_nonneg)
    (windowedEssInfIoi_nonneg ν t₁ hΦ_nonneg) (windowedInfIoi_le_windowedEssInfIoi ν t₁ hΦ_nonneg)
    (integrableOn_convex_windowedEssInfIoi_div hμ hν hconv hH0 hH_nonneg ht₁ hΦ_nonneg hΦ_int)).2
  exact (mul_le_mul_of_nonneg_left hle (logJensenConstA_pos hμ hν).le).trans
    (logJensen_windowedEssInfIoi_le hμ hν hconv hH0 hH_nonneg ht₁ hΦ_nonneg hΦ_int)

/-- **Unconditional `ℝ≥0∞` (`lintegral`) logarithmic-measure Jensen inequality on `(t₁, +∞)`**:
requires only `AEMeasurable Φ` and `0 ≤ Φ` on `(t₁, +∞)`, holding even when
`∫⁻ t in Ioi t₁, ENNReal.ofReal (Φ t / t) = ⊤`. -/
theorem lintegral_convex_windowedEssInfIoi_le {μ ν t₁ : ℝ} (hμ : 1 < μ) (hν : 1 < ν)
    {H : ℝ → ℝ} (hconv : ConvexOn ℝ (Ici (0 : ℝ)) H) (hH0 : H 0 = 0)
    (hH_nonneg : ∀ x, 0 ≤ x → 0 ≤ H x) (ht₁ : 0 < t₁)
    {Φ : ℝ → ℝ} (hΦ_nonneg : ∀ t ∈ Ioi t₁, 0 ≤ Φ t)
    (hΦ_meas : AEMeasurable Φ (volume.restrict (Ioi t₁))) :
    ENNReal.ofReal (logJensenConstA μ ν) *
        ∫⁻ t in Ioi t₁,
          ENNReal.ofReal (H (logJensenConstB μ ν * windowedEssInfIoi ν t₁ Φ t) / t) ≤
      ennrealConvexLift H (∫⁻ t in Ioi t₁, ENNReal.ofReal (Φ t / t)) :=
  lintegral_convex_window_le_of_real (logJensenConstA_pos hμ hν).le (logJensenConstB_pos hμ hν).le
    hconv hH0 hH_nonneg measurableSet_Ioi (fun _ ht ↦ ht₁.trans ht) hΦ_nonneg hΦ_meas
    (windowedEssInfIoi_nonneg ν t₁ hΦ_nonneg)
    (logJensen_windowedEssInfIoi_core hμ hν hconv hH0 hH_nonneg ht₁ hΦ_nonneg)

end LogarithmicJensen

section WitnessesAndSharpness

private lemma windowedEssInf_const_on_Ioo {ν t₁ t₂ : ℝ} (hν : 1 < ν) (ht₁ : 0 < t₁) (c : ℝ)
    {t : ℝ} (ht : t ∈ Ioo t₁ t₂) :
    windowedEssInf ν t₁ t₂ (fun _ ↦ c) t = c := by
  have hne : (Ioo (t / ν) (ν * t) ∩ Ioo t₁ t₂).Nonempty :=
    ⟨t, mem_window_self_of_pos hν (ht₁.trans ht.1), ht⟩
  exact essInf_const c
    (Measure.restrict_eq_zero.not.mpr ((isOpen_Ioo.inter isOpen_Ioo).measure_ne_zero volume hne))

/-- **Concrete quadratic positive witness**: for `H(x) = x ^ 2` and `Φ(t) = 1` on `(1, exp 1)` with
`μ = ν = exp 1`, all hypotheses of Kon'kov's logarithmic-measure Jensen inequality hold, with
`logJensenConstA (exp 1) (exp 1) = 1`, `logJensenConstB (exp 1) (exp 1) = 1 / 2`, strictly positive
left-hand side `1 / 4`, and right-hand side `1`. -/
theorem logJensen_sq_const_one_witness :
    let e := Real.exp 1
    let H : ℝ → ℝ := fun x ↦ x ^ 2
    let Φ : ℝ → ℝ := fun _ ↦ 1
    1 < e ∧ ConvexOn ℝ (Ici (0 : ℝ)) H ∧ H 0 = 0 ∧ (∀ x, 0 ≤ x → 0 ≤ H x) ∧
      logJensenConstA e e = 1 ∧ logJensenConstB e e = 1 / 2 ∧
      logJensenConstA e e *
          ∫ t in Ioo 1 e, H (logJensenConstB e e * windowedEssInf e 1 e Φ t) / t = 1 / 4 ∧
      H (∫ t in Ioo 1 e, Φ t / t) = 1 := by
  intro e H Φ
  have he : 1 < e := Real.one_lt_exp_iff.mpr zero_lt_one
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) H :=
    (even_two.strictConvexOn_pow two_ne_zero).convexOn.subset (subset_univ _) (convex_Ici 0)
  have hA : logJensenConstA e e = 1 := by simp [e, logJensenConstA_def]
  have hB : logJensenConstB e e = 1 / 2 := by simp [e, logJensenConstB_def]
  obtain ⟨_, hinv_e⟩ := setIntegral_inv_Ioo zero_lt_one he.le
  have hlog_e : Real.log (e / 1) = 1 := by simp [e]
  have hint_one : ∫ t in Ioo 1 e, Φ t / t = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ one_div t), hinv_e, hlog_e]
  have hint_lhs :
      ∫ t in Ioo 1 e, H (logJensenConstB e e * windowedEssInf e 1 e Φ t) / t = 1 / 4 := by
    have hcongr : ∀ t ∈ Ioo 1 e,
        H (logJensenConstB e e * windowedEssInf e 1 e Φ t) / t = (1 / 4 : ℝ) * t⁻¹ := fun t ht ↦ by
      rw [windowedEssInf_const_on_Ioo he zero_lt_one 1 ht, hB]
      dsimp only [H]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hinv_e, hlog_e]; ring
  exact ⟨he, hconv, by norm_num [H], fun x _ ↦ sq_nonneg x, hA, hB,
    by rw [hA, hint_lhs]; norm_num, by rw [hint_one]; norm_num [H]⟩

/-- **Sharpness of `H 0 = 0`**: `H(x) = x ^ 2 + 1` is convex and nonnegative on `[0, +∞)` with
`H 0 = 1`, yet for `Φ = 0` on `(1, +∞)` (`t ↦ Φ t / t` integrable with integral `0`), the half-line
integrand `t ↦ H (B * windowedEssInfIoi ν 1 Φ t) / t` fails to be integrable on `(1, +∞)` for every
`1 < ν` and every `B : ℝ`, and for every `1 < μ`, `1 < ν`, `A > 0`, and `B : ℝ` there exists
`t₂ ≥ μ * 1` violating the bounded-interval inequality. -/
theorem logJensen_sharpness_map_zero_ne_zero :
    let H : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    let Φ : ℝ → ℝ := fun _ ↦ 0
    ConvexOn ℝ (Ici (0 : ℝ)) H ∧ (∀ x, 0 ≤ x → 0 ≤ H x) ∧ H 0 = 1 ∧
      IntegrableOn (fun t ↦ Φ t / t) (Ioi 1) volume ∧
      (∀ ν B : ℝ, 1 < ν →
        ¬ IntegrableOn (fun t ↦ H (B * windowedEssInfIoi ν 1 Φ t) / t) (Ioi 1) volume) ∧
      (∀ μ ν A B : ℝ, 1 < μ → 1 < ν → 0 < A →
        ∃ t₂ : ℝ, μ * 1 ≤ t₂ ∧
          H (∫ t in Ioo 1 t₂, Φ t / t) <
            A * ∫ t in Ioo 1 t₂, H (B * windowedEssInf ν 1 t₂ Φ t) / t) := by
  intro H Φ
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) H :=
    ((even_two.strictConvexOn_pow two_ne_zero).convexOn.subset (subset_univ _)
      (convex_Ici 0)).add_const 1
  refine ⟨hconv, fun x _ ↦ by positivity, by norm_num [H], by simp [Φ], ?_, ?_⟩
  · intro ν B hν hint
    have hwin0 : ∀ t ∈ Ioi (1 : ℝ), windowedEssInfIoi ν 1 Φ t = 0 := fun t ht ↦
      essInf_const 0 (Measure.restrict_eq_zero.not.mpr
        ((isOpen_Ioo.inter isOpen_Ioi).measure_ne_zero volume
          ⟨t, mem_window_self_of_pos hν (zero_lt_one.trans ht), ht⟩))
    have hinv_Ioi : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioi 1) volume :=
      hint.congr_fun (fun t ht ↦ by simp [H, hwin0 t ht]) measurableSet_Ioi
    obtain ⟨N, hN⟩ := exists_nat_gt (∫ t in Ioi (1 : ℝ), t⁻¹)
    obtain ⟨_, hvalN⟩ := setIntegral_inv_Ioo zero_lt_one (Real.one_le_exp (Nat.cast_nonneg N))
    have hle_Ioi : ∫ t in Ioo (1 : ℝ) (Real.exp N), t⁻¹ ≤ ∫ t in Ioi (1 : ℝ), t⁻¹ :=
      setIntegral_mono_set hinv_Ioi
        ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
          inv_nonneg.mpr (zero_lt_one.trans ht).le)
        (Eventually.of_forall Ioo_subset_Ioi_self)
    rw [hvalN, div_one, Real.log_exp] at hle_Ioi
    linarith
  · intro μ ν A B hμ hν hA
    set L := max (Real.log μ) (1 / A + 1)
    set t₂ := Real.exp L
    have ht₂_ge_μ : μ * 1 ≤ t₂ := by
      rw [mul_one, ← Real.exp_log (zero_lt_one.trans hμ)]
      exact Real.exp_le_exp.mpr (le_max_left _ _)
    obtain ⟨_, hvalL⟩ :=
      setIntegral_inv_Ioo zero_lt_one ((le_mul_of_one_le_left zero_le_one hμ.le).trans ht₂_ge_μ)
    have hrhs : ∫ t in Ioo 1 t₂, H (B * windowedEssInf ν 1 t₂ Φ t) / t = L := by
      have hcongr : ∀ t ∈ Ioo 1 t₂, H (B * windowedEssInf ν 1 t₂ Φ t) / t = t⁻¹ := fun t ht ↦ by
        rw [windowedEssInf_const_on_Ioo hν zero_lt_one 0 ht]; simp [H]
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr, hvalL, div_one, Real.log_exp]
    refine ⟨t₂, ht₂_ge_μ, ?_⟩
    rw [show H (∫ t in Ioo 1 t₂, Φ t / t) = 1 by simp [Φ, H], hrhs]
    have hmul := mul_le_mul_of_nonneg_left (le_max_right (Real.log μ) (1 / A + 1)) hA.le
    have hcalc : A * (1 / A + 1) = 1 + A := by field_simp [hA.ne']
    linarith

/-- **Sharpness of convexity**: `H(x) = Real.sqrt (max x 0)` satisfies `H 0 = 0`, `0 ≤ H`, and
monotonicity on `ℝ`, yet fails two-point superadditivity (`H 2 < H 1 + H 1`) and, for every
`1 < μ`, `1 < ν`, `A > 0`, and `B > 0`, fails the logarithmic-measure windowed-infimum inequality
on `(1, t₂)` with `Φ = 1` for sufficiently large `t₂ ≥ μ * 1`. -/
theorem logJensen_sharpness_sqrt_not_convex :
    let H : ℝ → ℝ := fun x ↦ Real.sqrt (max x 0)
    let Φ : ℝ → ℝ := fun _ ↦ 1
    H 0 = 0 ∧ (∀ x, 0 ≤ H x) ∧ Monotone H ∧ H (1 + 1) < H 1 + H 1 ∧
      ∀ μ ν A B : ℝ, 1 < μ → 1 < ν → 0 < A → 0 < B →
        ∃ t₂ : ℝ, μ * 1 ≤ t₂ ∧ IntegrableOn (fun t ↦ Φ t / t) (Ioo 1 t₂) volume ∧
          H (∫ t in Ioo 1 t₂, Φ t / t) <
            A * ∫ t in Ioo 1 t₂, H (B * windowedEssInf ν 1 t₂ Φ t) / t := by
  intro H Φ
  have hnot_super : H (1 + 1) < H 1 + H 1 := by
    dsimp only [H]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, max_eq_left (by norm_num : (0 : ℝ) ≤ 2),
      max_eq_left zero_le_one, Real.sqrt_one]
    have hlt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨by simp [H], fun _ ↦ Real.sqrt_nonneg _,
    fun _ _ hxy ↦ Real.sqrt_le_sqrt (max_le_max_right 0 hxy), hnot_super, ?_⟩
  intro μ ν A B hμ hν hA hB
  have hAB_pos : 0 < A * Real.sqrt B := mul_pos hA (Real.sqrt_pos.mpr hB)
  set L := max (Real.log μ) ((A * Real.sqrt B)⁻¹ ^ 2 + 1)
  have hL_pos : 0 < L := (Real.log_pos hμ).trans_le (le_max_left _ _)
  set t₂ := Real.exp L
  have ht₂_ge_μ : μ * 1 ≤ t₂ := by
    rw [mul_one, ← Real.exp_log (zero_lt_one.trans hμ)]
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  obtain ⟨hinv_int, hvalL⟩ :=
    setIntegral_inv_Ioo zero_lt_one ((le_mul_of_one_le_left zero_le_one hμ.le).trans ht₂_ge_μ)
  have hΦ_int : IntegrableOn (fun t ↦ Φ t / t) (Ioo 1 t₂) volume :=
    hinv_int.congr_fun (fun t _ ↦ (one_div t).symm) measurableSet_Ioo
  have hint_Φ : ∫ t in Ioo 1 t₂, Φ t / t = L := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun t _ ↦ one_div t), hvalL, div_one, Real.log_exp]
  have hint_H : ∫ t in Ioo 1 t₂, H (B * windowedEssInf ν 1 t₂ Φ t) / t = Real.sqrt B * L := by
    have hcongr : ∀ t ∈ Ioo 1 t₂,
        H (B * windowedEssInf ν 1 t₂ Φ t) / t = Real.sqrt B * t⁻¹ := fun t ht ↦ by
      rw [windowedEssInf_const_on_Ioo hν zero_lt_one 1 ht, mul_one]
      dsimp only [H]
      rw [max_eq_left hB.le, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hvalL, div_one,
      Real.log_exp]
  refine ⟨t₂, ht₂_ge_μ, hΦ_int, ?_⟩
  rw [hint_Φ, hint_H, ← mul_assoc]
  dsimp only [H]
  rw [max_eq_left hL_pos.le]
  have hsqrt_gt : (A * Real.sqrt B)⁻¹ < Real.sqrt L := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hAB_pos.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) ((lt_add_one _).trans_le (le_max_right _ _))
  have hmul1 : 1 < A * Real.sqrt B * Real.sqrt L := by
    have h := mul_lt_mul_of_pos_left hsqrt_gt hAB_pos
    rwa [mul_inv_cancel₀ hAB_pos.ne'] at h
  have hmul2 := mul_lt_mul_of_pos_right hmul1 (Real.sqrt_pos.mpr hL_pos)
  rwa [one_mul, mul_assoc (A * Real.sqrt B), Real.mul_self_sqrt hL_pos.le] at hmul2

end WitnessesAndSharpness

end Convex

