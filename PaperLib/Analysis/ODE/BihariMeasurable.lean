/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.BihariOsgood
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Concave Osgood Moduli and Measurable Bihari–Osgood Inequalities

This module extends `PaperLib.Analysis.ODE.BihariOsgood` from continuous weights and continuous
functions to concave Osgood moduli, integrable $L^1$ weights, and measurable bounded functions:

1. **Concave modulus monotonicity, scaling, and integrable compositions**:
   - `ODE.concaveOn_Ici_monotoneOn_of_nonneg`: any nonnegative concave function on `[0, ∞)` is
     nondecreasing on `[0, ∞)`.
   - `ODE.concave_mul_le_max_mul_one`: for concave nondecreasing `κ` on `[0, ∞)` with `0 ≤ κ 0`,
     `κ (c * r) ≤ max c 1 * κ r` for all `c ≥ 0` and `r ≥ 0`.
   - `ODE.isOsgoodModulus_concave_mul_const`: if `κ` is a concave Osgood modulus and `0 < c`, then
     `fun r ↦ κ (c * r)` is an Osgood modulus.
   - `ODE.IsOsgoodModulus.integrableOn_comp_Icc`: composing an Osgood modulus with an `a.e.`
     nonnegative, `a.e.` bounded-above strongly measurable function on `Icc a b` yields an
     `IntegrableOn` function on `Icc a b`.
2. **Increment and measurable $L^1$-weight Bihari–Osgood zero-trapping inequalities**:
   - `ODE.eq_zero_of_sub_le_integral_mul_osgood`: uniform-partition increment zero-trapping lemma
     for continuous nondecreasing `z` with `z a = 0` and `z t - z s ≤ ∫ τ in s..t, β τ * ω (z τ)`
     under an `IntegrableOn` nonnegative weight `β`.
   - `ODE.ae_eq_zero_of_ae_le_integral_mul_osgood_of_integrableOn`,
     `ODE.eq_zero_of_le_integral_mul_osgood_of_integrableOn`: almost-everywhere and pointwise
     $L^1$-weight Bihari–Osgood zero-trapping theorems.
   - `ODE.ae_eq_zero_of_ae_le_outer_mul_integral_mul_osgood`,
     `ODE.eq_zero_of_le_outer_mul_integral_mul_osgood`: outer $L^1$-weight zero-trapping theorems
     `u t ≤ lam t * ∫ s in a..t, κ (u s)` for concave Osgood moduli `κ`.
3. **Singular $L^1$-weight examples and sharpness**:
   - `ODE.invSqrtWeight_integrableOn`, `ODE.not_bddAbove_invSqrtWeight`,
     `ODE.not_continuousOn_invSqrtWeight`, `ODE.eq_zero_on_Icc_of_le_integral_invSqrt_mul_osgood`,
     `ODE.eq_zero_on_Icc_of_le_invSqrt_mul_integral_osgood`:
     singular unbounded $L^1$ weight `t ↦ t ^ (-(1 / 2 : ℝ))` on `[0, 1]`.
   - `ODE.concaveOn_two_mul_sqrt_max`, `ODE.exists_ne_zero_of_le_integral_two_mul_sqrt_max`:
     sharpness example `u t = t ^ 2` for the concave non-Osgood modulus
     `r ↦ 2 * Real.sqrt (max r 0)`.

## Main declarations

* `ODE.concaveOn_Ici_monotoneOn_of_nonneg`, `ODE.concave_mul_le_max_mul_one`,
  `ODE.isOsgoodModulus_concave_mul_const`, `ODE.IsOsgoodModulus.integrableOn_comp_Icc`.
* `ODE.eq_zero_of_sub_le_integral_mul_osgood`,
  `ODE.ae_eq_zero_of_ae_le_integral_mul_osgood_of_integrableOn`,
  `ODE.eq_zero_of_le_integral_mul_osgood_of_integrableOn`.
* `ODE.ae_eq_zero_of_ae_le_outer_mul_integral_mul_osgood`,
  `ODE.eq_zero_of_le_outer_mul_integral_mul_osgood`.
* `ODE.invSqrtWeight_integrableOn`, `ODE.not_bddAbove_invSqrtWeight`,
  `ODE.not_continuousOn_invSqrtWeight`, `ODE.eq_zero_on_Icc_of_le_integral_invSqrt_mul_osgood`,
  `ODE.eq_zero_on_Icc_of_le_invSqrt_mul_integral_osgood`, `ODE.concaveOn_two_mul_sqrt_max`,
  `ODE.exists_ne_zero_of_le_integral_two_mul_sqrt_max`.

## References

* Anas Dheyab Khalaf, Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
  non-Lipschitz coefficients*, arXiv:2009.06449 (2020) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### Concave modulus scaling, monotonicity, and integrable compositions -/

section ConcaveModulus

/-- Any function `κ : ℝ → ℝ` that is concave and nonnegative on `[0, ∞)` is nondecreasing on
`[0, ∞)`. -/
theorem concaveOn_Ici_monotoneOn_of_nonneg {κ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici (0 : ℝ)) κ) (hnonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ κ x) :
    MonotoneOn κ (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  by_contra hlt
  push Not at hlt
  have hx_lt_y : x < y := lt_of_le_of_ne hxy fun hEq ↦ hlt.ne (congrArg κ hEq.symm)
  let m : ℝ := (κ y - κ x) / (y - x)
  have hm_neg : m < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr hx_lt_y)
  have hm_pos : 0 < -m := neg_pos.mpr hm_neg
  have hκy : 0 ≤ κ y := hnonneg y hy
  let z : ℝ := y + (κ y + 1) / (-m)
  have hy_lt_z : y < z := lt_add_of_pos_right y (by positivity)
  have hz : z ∈ Ici (0 : ℝ) := le_trans hy hy_lt_z.le
  have hslope := hconc.slope_anti_adjacent hx hz hx_lt_y hy_lt_z
  have hzy : 0 < z - y := sub_pos.mpr hy_lt_z
  have hκz_le : κ z - κ y ≤ m * (z - y) := (div_le_iff₀ hzy).mp hslope
  have hmul : m * (z - y) = -(κ y + 1) := by
    dsimp [z]
    rw [add_sub_cancel_left]
    field_simp [hm_neg.ne]
  have hκz_lt : κ z < 0 := by linarith [hκz_le, hmul]
  exact absurd (hnonneg z hz) (not_le.mpr hκz_lt)

/-- **Uniform linear rescaling bound for concave nondecreasing moduli.**
If `κ` is concave and nondecreasing on `[0, ∞)` with `0 ≤ κ 0`, then
`κ (c * r) ≤ max c 1 * κ r` for all `c ≥ 0` and `r ≥ 0`. -/
theorem concave_mul_le_max_mul_one {κ : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Ici (0 : ℝ)) κ) (hmono : MonotoneOn κ (Ici (0 : ℝ)))
    (h0 : 0 ≤ κ 0) {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    κ (c * r) ≤ max c 1 * κ r := by
  rcases le_or_gt c 1 with hc1 | hc1
  · rw [max_eq_right hc1, one_mul]
    exact hmono (mul_nonneg hc hr) hr (by nlinarith)
  · have hc_pos : 0 < c := zero_lt_one.trans hc1
    rw [max_eq_left hc1.le]
    have h1c_nn : 0 ≤ 1 / c := by positivity
    have hrem_nn : 0 ≤ 1 - 1 / c := sub_nonneg.mpr (div_le_one_of_le₀ hc1.le hc_pos.le)
    have hconv := hconc.2 (mul_nonneg hc hr) self_mem_Ici h1c_nn hrem_nn (add_sub_cancel (1 / c) 1)
    have harg : (1 / c) • (c * r) + (1 - 1 / c) • (0 : ℝ) = r := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      field_simp [hc_pos.ne']
    rw [harg] at hconv
    simp only [smul_eq_mul] at hconv
    have hrem_κ0 : 0 ≤ (1 - 1 / c) * κ 0 := mul_nonneg hrem_nn h0
    have hdiv_le : (1 / c) * κ (c * r) ≤ κ r := by linarith
    calc
      κ (c * r) = c * ((1 / c) * κ (c * r)) := by field_simp [hc_pos.ne']
      _ ≤ c * κ r := mul_le_mul_of_nonneg_left hdiv_le hc_pos.le

/-- Positive argument rescaling `r ↦ κ (c * r)` (`0 < c`) preserves `ODE.IsOsgoodModulus` when
`κ` is concave on `[0, ∞)`. -/
theorem isOsgoodModulus_concave_mul_const {κ : ℝ → ℝ}
    (hκ : IsOsgoodModulus κ) (hconc : ConcaveOn ℝ (Ici (0 : ℝ)) κ) {c : ℝ} (hc : 0 < c) :
    IsOsgoodModulus (fun r ↦ κ (c * r)) := by
  have hcont : ContinuousOn (fun r ↦ κ (c * r)) (Ici 0) :=
    hκ.1.comp (continuousOn_const.mul continuousOn_id) fun r hr ↦ mul_nonneg hc.le hr
  have hmono : MonotoneOn (fun r ↦ κ (c * r)) (Ici 0) := fun x hx y hy hxy ↦
    hκ.2.1 (mul_nonneg hc.le hx) (mul_nonneg hc.le hy) (mul_le_mul_of_nonneg_left hxy hc.le)
  have h0 : κ (c * 0) = 0 := by simp [hκ.2.2.1]
  have hpos : ∀ r > 0, 0 < κ (c * r) := fun r hr ↦ hκ.2.2.2.1 (c * r) (mul_pos hc hr)
  have hκ_scaled : IsOsgoodModulus (fun r ↦ max c 1 * κ r) :=
    hκ.const_mul (lt_max_of_lt_right zero_lt_one)
  refine IsOsgoodModulus.of_le_on_Ioi hcont hmono h0 hpos hκ_scaled one_pos fun r hr ↦ ?_
  exact concave_mul_le_max_mul_one hconc hκ.2.1 hκ.2.2.1.ge hc.le hr.1.le

private lemma osgood_nonneg {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ω r := by
  rw [← hω.2.2.1]
  exact hω.2.1 self_mem_Ici hr hr

/-- Composing an Osgood modulus `κ` with an `a.e.` nonnegative, `a.e.` bounded-above strongly
measurable function `u` on a compact interval `Icc a b` yields an `IntegrableOn` function on
`Icc a b`. -/
theorem IsOsgoodModulus.integrableOn_comp_Icc {κ : ℝ → ℝ} (hκ : IsOsgoodModulus κ)
    {u : ℝ → ℝ} {a b : ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] u)
    (hu_bdd : ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), u t ≤ M) :
    IntegrableOn (fun t ↦ κ (u t)) (Icc a b) := by
  obtain ⟨M, huM⟩ := hu_bdd
  let M' : ℝ := max M 0
  have hκ_cont_max : Continuous (fun r ↦ κ (max r 0)) :=
    continuousOn_univ.mp <|
      hκ.1.comp (continuous_id.max continuous_const).continuousOn fun r _ ↦ le_max_right r 0
  have h_meas_max :
      AEStronglyMeasurable (fun t ↦ κ (max (u t) 0)) (volume.restrict (Icc a b)) :=
    hκ_cont_max.comp_aestronglyMeasurable hu_meas
  have h_ae_eq :
      (fun t ↦ κ (max (u t) 0)) =ᵐ[volume.restrict (Icc a b)] fun t ↦ κ (u t) := by
    filter_upwards [hu_nn] with t ht
    have ht0 : 0 ≤ u t := ht
    rw [max_eq_left ht0]
  have h_meas : AEStronglyMeasurable (fun t ↦ κ (u t)) (volume.restrict (Icc a b)) :=
    h_meas_max.congr h_ae_eq
  refine Integrable.mono' (integrableOn_const (C := κ M') (hs := measure_Icc_lt_top.ne)) h_meas ?_
  filter_upwards [hu_nn, huM] with t ht0 htM
  have ht0' : 0 ≤ u t := ht0
  have htM' : u t ≤ M' := htM.trans (le_max_left M 0)
  rw [Real.norm_eq_abs, abs_of_nonneg (osgood_nonneg hκ ht0')]
  exact hκ.2.1 ht0' (le_max_right M 0) htM'

end ConcaveModulus

/-! ### Increment and measurable $L^1$-weight Bihari–Osgood zero-trapping -/

section MeasurableBihariOsgood

private lemma intervalIntegrable_inv_osgood {ω : ℝ → ℝ} (hω : IsOsgoodModulus ω)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    IntervalIntegrable (fun r ↦ (ω r)⁻¹) volume r₁ r₂ := by
  have hsub : uIcc r₁ r₂ ⊆ Ici 0 := fun r hr ↦ (lt_min hr₁ hr₂).le.trans hr.1
  refine ((hω.1.mono hsub).inv₀ fun r hr ↦ ?_).intervalIntegrable
  exact (hω.2.2.2.1 r ((lt_min hr₁ hr₂).trans_le hr.1)).ne'

private lemma intervalIntegrable_of_subset_Icc {g : ℝ → ℝ} {a b s t : ℝ}
    (hg : IntegrableOn g (Icc a b)) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    IntervalIntegrable g volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    (hg.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc has htb)))

private lemma intervalIntegrable_mul_osgood_of_continuousOn {ω β z : ℝ → ℝ} {a b s t : ℝ}
    (hω : IsOsgoodModulus ω) (hβ : IntegrableOn β (Icc a b))
    (hz : ContinuousOn z (Icc a b)) (hz₀ : ∀ τ ∈ Icc a b, 0 ≤ z τ)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    IntervalIntegrable (fun τ ↦ β τ * ω (z τ)) volume s t := by
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hωz_cont : ContinuousOn (fun τ ↦ ω (z τ)) (Icc s t) :=
    hω.1.comp (hz.mono hsub) fun τ hτ ↦ hz₀ τ (hsub hτ)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := s) (b := t)).bddAbove_image hωz_cont.norm
  have hβ_st : IntegrableOn β (Ioc s t) := hβ.mono_set (Ioc_subset_Icc_self.trans hsub)
  have hωz_meas : AEStronglyMeasurable (fun τ ↦ ω (z τ)) (volume.restrict (Ioc s t)) :=
    (hωz_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr ?_
  refine hβ_st.mul_bdd (c := C) hωz_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  exact hC ⟨τ, Ioc_subset_Icc_self hτ, rfl⟩

private lemma integrableOn_mul_osgood_comp {ω β u : ℝ → ℝ} {a b M : ℝ}
    (hω : IsOsgoodModulus ω) (hβ : IntegrableOn β (Icc a b))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] u)
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Icc a b), u t ≤ M) :
    IntegrableOn (fun t ↦ β t * ω (u t)) (Icc a b) := by
  have hcomp := hω.integrableOn_comp_Icc hu_meas hu_nn ⟨M, hu_bdd⟩
  refine hβ.mul_bdd (c := ω (max M 0)) hcomp.aestronglyMeasurable ?_
  filter_upwards [hu_nn, hu_bdd] with t ht0 htM
  have ht0' : 0 ≤ u t := ht0
  rw [Real.norm_eq_abs, abs_of_nonneg (osgood_nonneg hω ht0')]
  exact hω.2.1 ht0' (le_max_right M 0) (htM.trans (le_max_left M 0))

/-- **Increment Bihari–Osgood zero-trapping lemma.**
Let `ω` be an Osgood modulus, `β ∈ L¹([a, b])` be nonnegative on `[a, b]`, and `z` be continuous
and nondecreasing on `[a, b]` with `z a = 0` (when `a ≤ b`). If
`z t - z s ≤ ∫ τ in s..t, β τ * ω (z τ)` for all `a ≤ s ≤ t ≤ b`, then `z t = 0` for all
`t ∈ [a, b]`. -/
theorem eq_zero_of_sub_le_integral_mul_osgood {ω β z : ℝ → ℝ} {a b : ℝ}
    (hω : IsOsgoodModulus ω)
    (hβ : IntegrableOn β (Icc a b)) (hβ₀ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hz : ContinuousOn z (Icc a b)) (hzm : MonotoneOn z (Icc a b))
    (hza : a ≤ b → z a = 0)
    (hle : ∀ s t, a ≤ s → s ≤ t → t ≤ b → z t - z s ≤ ∫ τ in s..t, β τ * ω (z τ)) :
    ∀ t ∈ Icc a b, z t = 0 := by
  intro t₁ ht₁
  have hat₁ : a ≤ t₁ := ht₁.1
  have ht₁b : t₁ ≤ b := ht₁.2
  have hab : a ≤ b := hat₁.trans ht₁b
  have hza_eq : z a = 0 := hza hab
  have hz_nn : ∀ t ∈ Icc a b, 0 ≤ z t := fun t ht ↦ by
    rw [← hza_eq]
    exact hzm ⟨le_rfl, hab⟩ ht ht.1
  by_contra hne
  have hz₁_pos : 0 < z t₁ := lt_of_le_of_ne (hz_nn t₁ ht₁) (Ne.symm hne)
  have hat₁_lt : a < t₁ := lt_of_le_of_ne hat₁ fun hEq ↦ by
    rw [← hEq, hza_eq] at hz₁_pos
    exact (lt_irrefl (0 : ℝ)) hz₁_pos
  let B : ℝ := 2 * ∫ τ in a..t₁, β τ
  have hωd := hω.2.2.2.2 (z t₁) hz₁_pos
  obtain ⟨ε, hε_mem, hε_gt⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hz₁_pos) (hωd.eventually_gt_atTop B)).exists
  have hε_pos : 0 < ε := hε_mem.1
  let w : ℝ → ℝ := fun t ↦ ε + z t
  have hsub_at₁ : Icc a t₁ ⊆ Icc a b := Icc_subset_Icc_right ht₁b
  have hw_cont : ContinuousOn w (Icc a t₁) := continuousOn_const.add (hz.mono hsub_at₁)
  have hw_mono : MonotoneOn w (Icc a t₁) := fun x hx y hy hxy ↦
    add_le_add_right (hzm (hsub_at₁ hx) (hsub_at₁ hy) hxy) ε
  have hw_a : w a = ε := by simp [w, hza_eq]
  have hωε_pos : 0 < ω ε := hω.2.2.2.1 ε hε_pos
  have hω_uc : UniformContinuousOn ω (Icc ε (w t₁)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hω.1.mono fun r hr ↦ hε_pos.le.trans hr.1)
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hω_uc (ω ε) hωε_pos
  have hw_uc : UniformContinuousOn w (Icc a t₁) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hw_cont
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hw_uc δ hδ_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t₁ - a) / η)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hstep_lt : (t₁ - a) / (N : ℝ) < η := by
    have hlt_N : (t₁ - a) / η < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (Nat.le_succ N₀))
    rw [div_lt_iff₀ hN_pos]
    nlinarith [(div_lt_iff₀ hη_pos).mp hlt_N]
  let τ : ℕ → ℝ := fun i ↦ a + (i : ℝ) * (t₁ - a) / (N : ℝ)
  have hτ_mem : ∀ i ≤ N, τ i ∈ Icc a t₁ := fun i hi ↦ by
    refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    have hiR : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
    have hdiv : (i : ℝ) * (t₁ - a) / (N : ℝ) ≤ t₁ - a := by
      rw [div_le_iff₀ hN_pos]
      nlinarith [hat₁_lt.le]
    linarith
  have hτ_mono : ∀ i < N, τ i ≤ τ (i + 1) := fun i _ ↦ by
    have hdiff : τ (i + 1) - τ i = (t₁ - a) / (N : ℝ) := by dsimp [τ]; push_cast; ring
    have hnn : 0 ≤ (t₁ - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hat₁_lt.le) hN_pos.le
    linarith
  have hw_mem : ∀ i ≤ N, w (τ i) ∈ Icc ε (w t₁) := fun i hi ↦
    ⟨hw_a ▸ hw_mono ⟨le_rfl, hat₁_lt.le⟩ (hτ_mem i hi) (hτ_mem i hi).1,
      hw_mono (hτ_mem i hi) ⟨hat₁_lt.le, le_rfl⟩ (hτ_mem i hi).2⟩
  have hstep_bound : ∀ i < N,
      (∫ r in w (τ i)..w (τ (i + 1)), (ω r)⁻¹) ≤ 2 * ∫ σ in τ i..τ (i + 1), β σ := by
    intro i hi
    have hi_mem := hτ_mem i hi.le
    have hi1_mem := hτ_mem (i + 1) hi
    have hτ_le := hτ_mono i hi
    have hτ_dist : dist (τ i) (τ (i + 1)) < η := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hτ_le), neg_sub]
      have hdiff : τ (i + 1) - τ i = (t₁ - a) / (N : ℝ) := by
        dsimp [τ]; push_cast; ring
      rwa [hdiff]
    have hw_dist : dist (w (τ i)) (w (τ (i + 1))) < δ :=
      hη_uc (τ i) hi_mem (τ (i + 1)) hi1_mem hτ_dist
    have hω_diff : dist (ω (w (τ i))) (ω (w (τ (i + 1)))) < ω ε :=
      hδ_uc (w (τ i)) (hw_mem i hi.le) (w (τ (i + 1))) (hw_mem (i + 1) hi) hw_dist
    have hω_eps_le : ω ε ≤ ω (w (τ i)) :=
      hω.2.1 hε_pos.le (hε_pos.le.trans (hw_mem i hi.le).1) (hw_mem i hi.le).1
    have hω_ratio : ω (w (τ (i + 1))) ≤ 2 * ω (w (τ i)) := by
      rw [Real.dist_eq] at hω_diff
      linarith [(abs_lt.mp hω_diff).1]
    have hwi_pos : 0 < w (τ i) := hε_pos.trans_le (hw_mem i hi.le).1
    have hwi1_pos : 0 < w (τ (i + 1)) := hε_pos.trans_le (hw_mem (i + 1) hi).1
    have hw_le : w (τ i) ≤ w (τ (i + 1)) := hw_mono hi_mem hi1_mem hτ_le
    have hωwi_pos : 0 < ω (w (τ i)) := hω.2.2.2.1 _ hwi_pos
    have hlhs_le : (∫ r in w (τ i)..w (τ (i + 1)), (ω r)⁻¹) ≤
        (ω (w (τ i)))⁻¹ * (w (τ (i + 1)) - w (τ i)) := by
      have hint_inv := intervalIntegrable_inv_osgood hω hwi_pos hwi1_pos
      have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (ω (w (τ i)))⁻¹) volume
          (w (τ i)) (w (τ (i + 1))) := intervalIntegrable_const
      have hmono_int := intervalIntegral.integral_mono_on hw_le hint_inv hint_const fun r hr ↦
        inv_anti₀ hωwi_pos (hω.2.1 hwi_pos.le (hwi_pos.le.trans hr.1) hr.1)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono_int
    have hβ_int : IntervalIntegrable β volume (τ i) (τ (i + 1)) :=
      intervalIntegrable_of_subset_Icc hβ hi_mem.1 hτ_le (hi1_mem.2.trans ht₁b)
    have hβω_int : IntervalIntegrable (fun σ ↦ β σ * ω (z σ)) volume (τ i) (τ (i + 1)) :=
      intervalIntegrable_mul_osgood_of_continuousOn hω hβ hz hz_nn hi_mem.1 hτ_le
        (hi1_mem.2.trans ht₁b)
    have hrhs_le : w (τ (i + 1)) - w (τ i) ≤
        (∫ σ in τ i..τ (i + 1), β σ) * ω (w (τ (i + 1))) := by
      have hwz : w (τ (i + 1)) - w (τ i) = z (τ (i + 1)) - z (τ i) := by dsimp [w]; ring
      rw [hwz]
      refine (hle (τ i) (τ (i + 1)) hi_mem.1 hτ_le (hi1_mem.2.trans ht₁b)).trans ?_
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on hτ_le hβω_int (hβ_int.mul_const _) fun σ hσ ↦ ?_
      have hσ_mem : σ ∈ Icc a b := ⟨hi_mem.1.trans hσ.1, hσ.2.trans (hi1_mem.2.trans ht₁b)⟩
      have hzσ_le : z σ ≤ w (τ (i + 1)) := by
        have h1 : z σ ≤ z (τ (i + 1)) := hzm hσ_mem (hsub_at₁ hi1_mem) hσ.2
        dsimp [w]; linarith
      exact mul_le_mul_of_nonneg_left
        (hω.2.1 (hz_nn σ hσ_mem) hwi1_pos.le hzσ_le) (hβ₀ σ hσ_mem)
    have hβ_nn : 0 ≤ ∫ σ in τ i..τ (i + 1), β σ :=
      intervalIntegral.integral_nonneg hτ_le fun σ hσ ↦
        hβ₀ σ ⟨hi_mem.1.trans hσ.1, hσ.2.trans (hi1_mem.2.trans ht₁b)⟩
    have hstep1 := hlhs_le.trans (mul_le_mul_of_nonneg_left hrhs_le (inv_nonneg.mpr hωwi_pos.le))
    have hstep2 : (ω (w (τ i)))⁻¹ * ((∫ σ in τ i..τ (i + 1), β σ) * ω (w (τ (i + 1)))) =
        (ω (w (τ (i + 1))) * (ω (w (τ i)))⁻¹) * ∫ σ in τ i..τ (i + 1), β σ := by ring
    have hfac_le : ω (w (τ (i + 1))) * (ω (w (τ i)))⁻¹ ≤ 2 := by
      rw [mul_inv_le_iff₀ hωwi_pos]; linarith
    exact hstep1.trans (hstep2 ▸ mul_le_mul_of_nonneg_right hfac_le hβ_nn)
  have hsum_le :
      (∑ i ∈ Finset.range N, ∫ r in w (τ i)..w (τ (i + 1)), (ω r)⁻¹) ≤
        ∑ i ∈ Finset.range N, 2 * ∫ σ in τ i..τ (i + 1), β σ :=
    Finset.sum_le_sum fun i hi ↦ hstep_bound i (Finset.mem_range.mp hi)
  have hlhs_sum :
      (∑ i ∈ Finset.range N, ∫ r in w (τ i)..w (τ (i + 1)), (ω r)⁻¹) =
        ∫ r in ε..(ε + z t₁), (ω r)⁻¹ := by
    have hτ0 : w (τ 0) = ε := by simp [τ, hw_a]
    have hτN : w (τ N) = ε + z t₁ := by
      have hN_eq : τ N = t₁ := by dsimp [τ]; field_simp [hN_pos.ne']; ring
      simp [w, hN_eq]
    rw [← hτN, ← hτ0]
    exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      intervalIntegrable_inv_osgood hω (hε_pos.trans_le (hw_mem k hk.le).1)
        (hε_pos.trans_le (hw_mem (k + 1) hk).1)
  have hrhs_sum :
      (∑ i ∈ Finset.range N, 2 * ∫ σ in τ i..τ (i + 1), β σ) = B := by
    rw [← Finset.mul_sum]
    have hτ0 : τ 0 = a := by simp [τ]
    have hτN : τ N = t₁ := by dsimp [τ]; field_simp [hN_pos.ne']; ring
    have hsum_β : (∑ i ∈ Finset.range N, ∫ σ in τ i..τ (i + 1), β σ) = ∫ σ in a..t₁, β σ := by
      rw [← hτN, ← hτ0]
      exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
        intervalIntegrable_of_subset_Icc hβ (hτ_mem k hk.le).1 (hτ_mono k hk)
          ((hτ_mem (k + 1) hk).2.trans ht₁b)
    rw [hsum_β]
  have hsplit_eps : (∫ r in ε..(z t₁), (ω r)⁻¹) ≤ ∫ r in ε..(ε + z t₁), (ω r)⁻¹ := by
    have hint1 := intervalIntegrable_inv_osgood hω hε_pos hz₁_pos
    have hint2 := intervalIntegrable_inv_osgood hω hz₁_pos (by linarith : 0 < ε + z t₁)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hnn : 0 ≤ ∫ r in (z t₁)..(ε + z t₁), (ω r)⁻¹ :=
      intervalIntegral.integral_nonneg (by linarith) fun r hr ↦
        inv_nonneg.mpr (hω.2.2.2.1 r (hz₁_pos.trans_le hr.1)).le
    linarith
  rw [hlhs_sum, hrhs_sum] at hsum_le
  linarith

/-- **Almost-everywhere $L^1$-weight Bihari–Osgood zero-trapping theorem.**
If `ω` is an Osgood modulus, `u` is strongly measurable, `a.e.` nonnegative, and `a.e.` bounded
above on `[a, b]`, `β ∈ L¹([a, b])` is `a.e.` nonnegative on `[a, b]`, and
`u t ≤ ∫ s in a..t, β s * ω (u s)` for `a.e.` `t ∈ [a, b]`, then `u t = 0` for `a.e.`
`t ∈ [a, b]`. -/
theorem ae_eq_zero_of_ae_le_integral_mul_osgood_of_integrableOn
    {u β ω : ℝ → ℝ} {a b : ℝ}
    (hω : IsOsgoodModulus ω)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] u)
    (hu_bdd : ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), u t ≤ M)
    (hβ_int : IntegrableOn β (Icc a b))
    (hβ_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] β)
    (hle : ∀ᵐ t ∂volume.restrict (Icc a b), u t ≤ ∫ s in a..t, β s * ω (u s)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), u t = 0 := by
  rcases le_or_gt a b with hab | hba
  · let βpos : ℝ → ℝ := fun s ↦ max (β s) 0
    let upos : ℝ → ℝ := fun s ↦ max (u s) 0
    have hβpos_ae : β =ᵐ[volume.restrict (Icc a b)] βpos :=
      hβ_nn.mono fun s hs ↦ (max_eq_left (hs : (0 : ℝ) ≤ β s)).symm
    have hβpos_int : IntegrableOn βpos (Icc a b) := hβ_int.congr_fun_ae hβpos_ae
    have hupos_ae : u =ᵐ[volume.restrict (Icc a b)] upos :=
      hu_nn.mono fun s hs ↦ (max_eq_left (hs : (0 : ℝ) ≤ u s)).symm
    have hupos_meas : AEStronglyMeasurable upos (volume.restrict (Icc a b)) :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable hu_meas
    obtain ⟨M, huM⟩ := hu_bdd
    have hprod_int : IntegrableOn (fun s ↦ βpos s * ω (upos s)) (Icc a b) :=
      integrableOn_mul_osgood_comp hω hβpos_int hupos_meas
        (ae_of_all _ fun _ ↦ le_max_right _ _) (huM.mono fun _ ht ↦ max_le_max_right 0 ht)
    let z : ℝ → ℝ := fun t ↦ ∫ s in a..t, βpos s * ω (upos s)
    have hz_cont : ContinuousOn z (Icc a b) := by
      have hcont := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hprod_int)
      rwa [uIcc_of_le hab] at hcont
    have hz_mono : MonotoneOn z (Icc a b) := fun s hs t ht hst ↦ by
      have hsub := intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_subset_Icc hprod_int le_rfl ht.1 ht.2)
        (intervalIntegrable_of_subset_Icc hprod_int le_rfl hs.1 hs.2)
      have hnn : 0 ≤ ∫ τ in s..t, βpos τ * ω (upos τ) :=
        intervalIntegral.integral_nonneg hst fun τ _ ↦
          mul_nonneg (le_max_right _ _) (osgood_nonneg hω (le_max_right _ _))
      linarith
    have hz_eq : ∀ t ∈ Icc a b, (∫ s in a..t, β s * ω (u s)) = z t := fun t ht ↦ by
      dsimp only [z]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine integral_congr_ae ?_
      have hsub_t : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      filter_upwards [ae_mono (Measure.restrict_mono hsub_t le_rfl) hβpos_ae,
        ae_mono (Measure.restrict_mono hsub_t le_rfl) hupos_ae] with s hsβ hsu
      rw [hsβ, hsu]
    have hupos_le_z : ∀ᵐ τ ∂volume.restrict (Icc a b), upos τ ≤ z τ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_nn, hle] with τ hτ hτ0 hτle
      have hτ0' : 0 ≤ u τ := hτ0
      simpa [upos, max_eq_left hτ0', hz_eq τ hτ] using hτle
    have hz_sub : ∀ s t, a ≤ s → s ≤ t → t ≤ b → z t - z s ≤ ∫ τ in s..t, βpos τ * ω (z τ) := by
      intro s t has hst htb
      dsimp only [z]
      rw [intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_subset_Icc hprod_int le_rfl (has.trans hst) htb)
        (intervalIntegrable_of_subset_Icc hprod_int le_rfl has (hst.trans htb))]
      have hz_nn : ∀ τ ∈ Icc a b, 0 ≤ z τ := fun τ hτ ↦ by
        have hz_a : z a = 0 := intervalIntegral.integral_same
        rw [← hz_a]
        exact hz_mono ⟨le_rfl, hab⟩ hτ hτ.1
      refine intervalIntegral.integral_mono_ae_restrict hst
        (intervalIntegrable_of_subset_Icc hprod_int has hst htb)
        (intervalIntegrable_mul_osgood_of_continuousOn hω hβpos_int hz_cont hz_nn has hst htb) ?_
      have hsub_st : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_mono (Measure.restrict_mono hsub_st le_rfl) hupos_le_z] with τ hτ hτle
      exact mul_le_mul_of_nonneg_left
        (hω.2.1 (le_max_right _ _) (hz_nn τ (hsub_st hτ)) hτle) (le_max_right _ _)
    have hz_zero := eq_zero_of_sub_le_integral_mul_osgood hω hβpos_int
      (fun _ _ ↦ le_max_right _ _) hz_cont hz_mono (fun _ ↦ intervalIntegral.integral_same) hz_sub
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_nn, hupos_le_z] with t ht ht0 htle
    have ht0' : 0 ≤ u t := ht0
    have h0 : upos t = 0 := le_antisymm (htle.trans (hz_zero t ht).le) (le_max_right _ _)
    dsimp only [upos] at h0
    rwa [max_eq_left ht0'] at h0
  · simp [Icc_eq_empty_of_lt hba]

/-- **Pointwise $L^1$-weight Bihari–Osgood zero-trapping theorem.**
If `ω` is an Osgood modulus, `u` is strongly measurable with `0 ≤ u t ≤ M` on `[a, b]`,
`β ∈ L¹([a, b])` with `0 ≤ β t` on `[a, b]`, and `u t ≤ ∫ s in a..t, β s * ω (u s)` for all
`t ∈ [a, b]`, then `u t = 0` for all `t ∈ [a, b]`. -/
theorem eq_zero_of_le_integral_mul_osgood_of_integrableOn
    {u β ω : ℝ → ℝ} {a b M : ℝ}
    (hω : IsOsgoodModulus ω)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_nn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hu_bdd : ∀ t ∈ Icc a b, u t ≤ M)
    (hβ_int : IntegrableOn β (Icc a b))
    (hβ_nn : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hle : ∀ t ∈ Icc a b, u t ≤ ∫ s in a..t, β s * ω (u s)) :
    ∀ t ∈ Icc a b, u t = 0 := by
  have h_ae : ∀ᵐ t ∂volume.restrict (Icc a b), u t = 0 :=
    ae_eq_zero_of_ae_le_integral_mul_osgood_of_integrableOn hω hu_meas
      (ae_restrict_of_forall_mem measurableSet_Icc hu_nn)
      ⟨M, ae_restrict_of_forall_mem measurableSet_Icc hu_bdd⟩
      hβ_int (ae_restrict_of_forall_mem measurableSet_Icc hβ_nn)
      (ae_restrict_of_forall_mem measurableSet_Icc hle)
  intro t ht
  have hint_zero : (∫ s in a..t, β s * ω (u s)) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    have h_ae_sub := ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) h_ae
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [h_ae_sub] with s hs
    simp [hs, hω.2.2.1]
  exact le_antisymm ((hle t ht).trans hint_zero.le) (hu_nn t ht)

/-- **Almost-everywhere outer $L^1$-weight Bihari–Osgood zero-trapping theorem.**
If `κ` is a concave Osgood modulus, `u` is strongly measurable, `a.e.` nonnegative, and `a.e.`
bounded above on `[a, b]`, `lam ∈ L¹([a, b])` is `a.e.` nonnegative on `[a, b]`, and
`u t ≤ lam t * ∫ s in a..t, κ (u s)` for `a.e.` `t ∈ [a, b]`, then `u t = 0` for `a.e.`
`t ∈ [a, b]`. -/
theorem ae_eq_zero_of_ae_le_outer_mul_integral_mul_osgood
    {u lam κ : ℝ → ℝ} {a b : ℝ}
    (hκ : IsOsgoodModulus κ) (hκ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) κ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] u)
    (hu_bdd : ∃ M : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), u t ≤ M)
    (hlam_int : IntegrableOn lam (Icc a b))
    (hlam_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] lam)
    (hle : ∀ᵐ t ∂volume.restrict (Icc a b), u t ≤ lam t * ∫ s in a..t, κ (u s)) :
    ∀ᵐ t ∂volume.restrict (Icc a b), u t = 0 := by
  rcases le_or_gt a b with hab | hba
  · let upos : ℝ → ℝ := fun s ↦ max (u s) 0
    let lampos : ℝ → ℝ := fun s ↦ max (lam s) 0
    let β : ℝ → ℝ := fun s ↦ max (lampos s) 1
    have hupos_ae : u =ᵐ[volume.restrict (Icc a b)] upos :=
      hu_nn.mono fun s hs ↦ (max_eq_left (hs : (0 : ℝ) ≤ u s)).symm
    have hlampos_ae : lam =ᵐ[volume.restrict (Icc a b)] lampos :=
      hlam_nn.mono fun s hs ↦ (max_eq_left (hs : (0 : ℝ) ≤ lam s)).symm
    have hlampos_int : IntegrableOn lampos (Icc a b) := hlam_int.congr_fun_ae hlampos_ae
    have hβ_meas : AEStronglyMeasurable β (volume.restrict (Icc a b)) :=
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        hlampos_int.aestronglyMeasurable)
    have hβ_int : IntegrableOn β (Icc a b) := by
      refine Integrable.mono'
        (hlampos_int.norm.add (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)))
        hβ_meas ?_
      filter_upwards with s
      have hnn : 0 ≤ β s := le_trans zero_le_one (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [β, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left (le_max_right _ _))
    have hupos_meas : AEStronglyMeasurable upos (volume.restrict (Icc a b)) :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable hu_meas
    obtain ⟨M, huM⟩ := hu_bdd
    have hκupos_int : IntegrableOn (fun s ↦ κ (upos s)) (Icc a b) :=
      hκ.integrableOn_comp_Icc hupos_meas (ae_of_all _ fun _ ↦ le_max_right _ _)
        ⟨max M 0, huM.mono fun _ ht ↦ max_le_max_right 0 ht⟩
    let z : ℝ → ℝ := fun t ↦ ∫ s in a..t, κ (upos s)
    have hz_cont : ContinuousOn z (Icc a b) := by
      have hcont := intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hκupos_int)
      rwa [uIcc_of_le hab] at hcont
    have hz_mono : MonotoneOn z (Icc a b) := fun s hs t ht hst ↦ by
      have hsub := intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_subset_Icc hκupos_int le_rfl ht.1 ht.2)
        (intervalIntegrable_of_subset_Icc hκupos_int le_rfl hs.1 hs.2)
      have hnn : 0 ≤ ∫ τ in s..t, κ (upos τ) :=
        intervalIntegral.integral_nonneg hst fun τ _ ↦ osgood_nonneg hκ (le_max_right _ _)
      linarith
    have hz_nn : ∀ τ ∈ Icc a b, 0 ≤ z τ := fun τ hτ ↦ by
      have hza : z a = 0 := intervalIntegral.integral_same
      rw [← hza]
      exact hz_mono ⟨le_rfl, hab⟩ hτ hτ.1
    have hz_eq : ∀ t ∈ Icc a b, (∫ s in a..t, κ (u s)) = z t := fun t ht ↦ by
      dsimp only [z]
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
      refine integral_congr_ae ?_
      have hsub_t : Ioc a t ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      filter_upwards [ae_mono (Measure.restrict_mono hsub_t le_rfl) hupos_ae] with s hsu
      rw [hsu]
    have hupos_le : ∀ᵐ τ ∂volume.restrict (Icc a b), upos τ ≤ lampos τ * z τ := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_nn, hlam_nn, hle]
        with τ hτ hτ0 hlam0 hτle
      have hτ0' : 0 ≤ u τ := hτ0
      have hlam0' : 0 ≤ lam τ := hlam0
      simpa [upos, lampos, max_eq_left hτ0', max_eq_left hlam0', hz_eq τ hτ] using hτle
    have hz_sub : ∀ s t, a ≤ s → s ≤ t → t ≤ b → z t - z s ≤ ∫ τ in s..t, β τ * κ (z τ) := by
      intro s t has hst htb
      dsimp only [z]
      rw [intervalIntegral.integral_interval_sub_left
        (intervalIntegrable_of_subset_Icc hκupos_int le_rfl (has.trans hst) htb)
        (intervalIntegrable_of_subset_Icc hκupos_int le_rfl has (hst.trans htb))]
      refine intervalIntegral.integral_mono_ae_restrict hst
        (intervalIntegrable_of_subset_Icc hκupos_int has hst htb)
        (intervalIntegrable_mul_osgood_of_continuousOn hκ hβ_int hz_cont hz_nn has hst htb) ?_
      have hsub_st : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_mono (Measure.restrict_mono hsub_st le_rfl) hupos_le] with τ hτ hτle
      have hτ_ab := hsub_st hτ
      have hmul_nn : 0 ≤ lampos τ * z τ := mul_nonneg (le_max_right _ _) (hz_nn τ hτ_ab)
      refine (hκ.2.1 (le_max_right _ _) hmul_nn hτle).trans ?_
      exact concave_mul_le_max_mul_one hκ_conc hκ.2.1 hκ.2.2.1.ge
        (le_max_right _ _) (hz_nn τ hτ_ab)
    have hz_zero := eq_zero_of_sub_le_integral_mul_osgood hκ hβ_int
      (fun _ _ ↦ le_trans zero_le_one (le_max_right _ _)) hz_cont hz_mono
      (fun _ ↦ intervalIntegral.integral_same) hz_sub
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_nn, hle] with t ht ht0 htle
    have ht0' : 0 ≤ u t := ht0
    have hle0 : u t ≤ 0 := by simpa [hz_eq t ht, hz_zero t ht] using htle
    exact le_antisymm hle0 ht0'
  · simp [Icc_eq_empty_of_lt hba]

/-- **Pointwise outer $L^1$-weight Bihari–Osgood zero-trapping theorem.**
If `κ` is a concave Osgood modulus, `u` is strongly measurable with `0 ≤ u t ≤ M` on `[a, b]`,
`lam ∈ L¹([a, b])` with `0 ≤ lam t` on `[a, b]`, and `u t ≤ lam t * ∫ s in a..t, κ (u s)` for
all `t ∈ [a, b]`, then `u t = 0` for all `t ∈ [a, b]`. -/
theorem eq_zero_of_le_outer_mul_integral_mul_osgood
    {u lam κ : ℝ → ℝ} {a b M : ℝ}
    (hκ : IsOsgoodModulus κ) (hκ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) κ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b)))
    (hu_nn : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hu_bdd : ∀ t ∈ Icc a b, u t ≤ M)
    (hlam_int : IntegrableOn lam (Icc a b))
    (hlam_nn : ∀ t ∈ Icc a b, 0 ≤ lam t)
    (hle : ∀ t ∈ Icc a b, u t ≤ lam t * ∫ s in a..t, κ (u s)) :
    ∀ t ∈ Icc a b, u t = 0 := by
  have h_ae : ∀ᵐ t ∂volume.restrict (Icc a b), u t = 0 :=
    ae_eq_zero_of_ae_le_outer_mul_integral_mul_osgood hκ hκ_conc hu_meas
      (ae_restrict_of_forall_mem measurableSet_Icc hu_nn)
      ⟨M, ae_restrict_of_forall_mem measurableSet_Icc hu_bdd⟩
      hlam_int (ae_restrict_of_forall_mem measurableSet_Icc hlam_nn)
      (ae_restrict_of_forall_mem measurableSet_Icc hle)
  intro t ht
  have hint_zero : (∫ s in a..t, κ (u s)) = 0 := by
    rw [intervalIntegral.integral_of_le ht.1]
    have h_ae_sub := ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl) h_ae
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [h_ae_sub] with s hs
    simp [hs, hκ.2.2.1]
  have hle0 : u t ≤ 0 := by simpa [hint_zero] using hle t ht
  exact le_antisymm hle0 (hu_nn t ht)

end MeasurableBihariOsgood

/-! ### Singular $L^1$-weight examples and sharpness -/

section Examples

/-- The unbounded singular $L^1$ weight `t ↦ t ^ (-(1 / 2 : ℝ))` is integrable on `[0, 1]`. -/
theorem invSqrtWeight_integrableOn :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Icc (0 : ℝ) 1) := by
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).congr_set_ae
    Ioc_ae_eq_Icc.symm

/-- The singular $L^1$ weight `t ↦ t ^ (-(1 / 2 : ℝ))` is unbounded above on `[0, 1]`. -/
theorem not_bddAbove_invSqrtWeight :
    ¬ BddAbove ((fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) '' Icc (0 : ℝ) 1) := by
  rintro ⟨M, hM⟩
  let C : ℝ := max M 1 + 1
  have hC1 : (1 : ℝ) < C := by dsimp [C]; linarith [le_max_right M 1]
  let t : ℝ := (C ^ 2)⁻¹
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hmem : t ^ (-(1 / 2 : ℝ)) ∈ (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ))) '' Icc (0 : ℝ) 1 :=
    ⟨t, ⟨ht_pos.le, ht_le1⟩, rfl⟩
  have heval : t ^ (-(1 / 2 : ℝ)) = C := by
    have hsq : t = C ^ (-2 : ℝ) := by
      dsimp [t]
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    rw [hsq, ← Real.rpow_mul (by positivity)]
    norm_num
  have hle : C ≤ M := heval ▸ hM hmem
  dsimp [C] at hle
  linarith [le_max_left M 1]

/-- The singular $L^1$ weight `t ↦ t ^ (-(1 / 2 : ℝ))` is not continuous on `[0, 1]`, so
`ODE.eq_zero_of_le_integral_mul_osgood_of_integrableOn` strictly generalizes
`ODE.eq_zero_of_le_integral_mul_osgood`. -/
theorem not_continuousOn_invSqrtWeight :
    ¬ ContinuousOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Icc (0 : ℝ) 1) :=
  fun hc ↦ not_bddAbove_invSqrtWeight (isCompact_Icc.bddAbove_image hc)

/-- Application of `ODE.eq_zero_of_le_integral_mul_osgood_of_integrableOn` to the unbounded
singular $L^1$ weight `t ↦ t ^ (-(1 / 2 : ℝ))` on `[0, 1]`. -/
theorem eq_zero_on_Icc_of_le_integral_invSqrt_mul_osgood {u ω : ℝ → ℝ} {M : ℝ}
    (hω : IsOsgoodModulus ω)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)))
    (hu_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u t)
    (hu_bdd : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ M)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ ∫ s in (0 : ℝ)..t, s ^ (-(1 / 2 : ℝ)) * ω (u s)) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t = 0 :=
  eq_zero_of_le_integral_mul_osgood_of_integrableOn hω hu_meas hu_nn hu_bdd
    invSqrtWeight_integrableOn (fun _ ht ↦ Real.rpow_nonneg ht.1 _) hle

/-- Application of `ODE.eq_zero_of_le_outer_mul_integral_mul_osgood` to the unbounded singular
outer $L^1$ weight `t ↦ t ^ (-(1 / 2 : ℝ))` on `[0, 1]`. -/
theorem eq_zero_on_Icc_of_le_invSqrt_mul_integral_osgood {u κ : ℝ → ℝ} {M : ℝ}
    (hκ : IsOsgoodModulus κ) (hκ_conc : ConcaveOn ℝ (Ici (0 : ℝ)) κ)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)))
    (hu_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u t)
    (hu_bdd : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ M)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, u t ≤ t ^ (-(1 / 2 : ℝ)) * ∫ s in (0 : ℝ)..t, κ (u s)) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t = 0 :=
  eq_zero_of_le_outer_mul_integral_mul_osgood hκ hκ_conc hu_meas hu_nn hu_bdd
    invSqrtWeight_integrableOn (fun _ ht ↦ Real.rpow_nonneg ht.1 _) hle

/-- The non-Osgood modulus `r ↦ 2 * Real.sqrt (max r 0)` is concave on `[0, ∞)`. -/
theorem concaveOn_two_mul_sqrt_max :
    ConcaveOn ℝ (Ici (0 : ℝ)) (fun r ↦ 2 * Real.sqrt (max r 0)) := by
  have hsqrt : ConcaveOn ℝ (Ici (0 : ℝ)) (fun r ↦ Real.sqrt (max r 0)) :=
    ConcaveOn.congr Real.strictConcaveOn_sqrt.concaveOn fun r hr ↦ by rw [max_eq_left hr]
  exact hsqrt.smul (by norm_num : (0 : ℝ) ≤ 2)

/-- **Sharpness for a non-Osgood concave modulus.**
For the concave modulus `r ↦ 2 * Real.sqrt (max r 0)` (which violates Osgood's reciprocal
divergence criterion by `ODE.not_isOsgoodModulus_two_mul_sqrt_max`), the bounded measurable
nonnegative function `u t = t ^ 2` satisfies `u t ≤ ∫ s in 0..t, 1 * (2 * Real.sqrt (max (u s) 0))`
for all `t ∈ [0, 1]`, yet `u 1 ≠ 0`. -/
theorem exists_ne_zero_of_le_integral_two_mul_sqrt_max :
    ∃ u : ℝ → ℝ,
      AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u t ∧ u t ≤ 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        u t ≤ ∫ s in (0 : ℝ)..t, (1 : ℝ) * (2 * Real.sqrt (max (u s) 0))) ∧
      u 1 ≠ 0 := by
  refine ⟨fun t ↦ t ^ 2, (continuous_pow 2).aestronglyMeasurable, ?_, ?_, by norm_num⟩
  · intro t ht
    exact ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
  · intro t ht
    have hcongr : (∫ s in (0 : ℝ)..t, (1 : ℝ) * (2 * Real.sqrt (max (s ^ 2) 0))) =
        ∫ s in (0 : ℝ)..t, 2 * s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [one_mul, max_eq_left (sq_nonneg s), Real.sqrt_sq hs.1]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    nlinarith [ht.1]

end Examples

end ODE
