/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.PiecewiseLinear.Epigraph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Half-Line Antiderivative Conjugates and Elastic BPR Latencies

Univariate Legendre--Fenchel conjugate theory for continuous monotone latency functions
`τ : ℝ → ℝ` on `[0, ∞)`, bridging directly to `TauCeti.fenchelConjugate` and
`TauCeti.subdifferential` for `innerₗ ℝ`, and specializing to elastic BPR and shifted-power
congestion latencies and their `μ → 0⁺` asymptotic limits.

## Main declarations

- **Antiderivative & coercivity**: `halfLineAntideriv`, `halfLineAntideriv_sub`,
  `hasDerivAt_halfLineAntideriv_of_pos`, `hasDerivWithinAt_halfLineAntideriv_Ici`,
  `continuousOn_halfLineAntideriv`, `hasDerivAt_halfLineAntideriv`,
  `halfLineAntideriv_add_mul_sub_le`, `halfLineAntideriv_add_mul_sub_lt`,
  `convexOn_Ici_halfLineAntideriv`, `strictConvexOn_Ici_halfLineAntideriv`,
  `IsHalfLineCoerciveLatency` (with `_def`, `_iff`, and projections).
- **Extended-real bridge & Fenchel duality**: `halfLineAntiderivExt`, `halfLineAntiderivConjDom`,
  `halfLineAntiderivConj`, `fenchelConjugate_halfLineAntiderivExt_ne_bot`,
  `fenchelConjugate_halfLineAntiderivExt_ne_top_iff`,
  `coe_halfLineAntiderivConj_eq_fenchelConjugate`, `halfLineAntiderivConj_nonneg`,
  `mem_halfLineAntiderivConjDom_of_le`, `mul_le_halfLineAntideriv_add_conj`,
  `mem_halfLineAntiderivConjDom_of_le_zero_val`, `halfLineAntiderivConj_of_le_zero_val`,
  `apply_mem_halfLineAntiderivConjDom`, `halfLineAntiderivConj_apply_eq`,
  `isGreatest_halfLineAntideriv_conj`, `halfLineAntideriv_eq_sSup_conj`,
  `convex_halfLineAntiderivConjDom`, `convexOn_halfLineAntiderivConj`,
  `monotoneOn_halfLineAntiderivConj`.
- **Right-inverse & differentiability**: `halfLineLatencyInv`, `halfLineLatencyInv_of_le_zero`,
  `halfLineAntiderivConjDom_eq_univ`, `halfLineLatencyInv_nonneg`, `halfLineLatencyInv_pos_iff`,
  `apply_halfLineLatencyInv_eq`, `halfLineLatencyInv_apply_eq`,
  `halfLineLatencyInv_eq_zero_or_apply_eq`, `le_apply_halfLineLatencyInv`,
  `halfLineLatencyInv_eq_iff`, `monotone_halfLineLatencyInv`, `strictMonoOn_halfLineLatencyInv`,
  `continuous_halfLineLatencyInv`, `halfLineAntiderivConj_eq_mul_sub`,
  `halfLineAntideriv_add_conj_eq_mul_iff`, `halfLineAntiderivConj_add_mul_sub_le`,
  `hasDerivAt_halfLineAntiderivConj`, `continuous_halfLineAntiderivConj`,
  `convexOn_univ_halfLineAntiderivConj`, `halfLineLatencyInv_mem_subdifferential`,
  `mem_subdifferential_halfLineAntiderivConj_iff`.
- **Elastic BPR & shifted-power latencies**: `elasticBprLatency`, `elasticBprLatency_zero`,
  `elasticBprLatency_one_div_four_eq_bprLatency`, `isHalfLineCoerciveLatency_elasticBprLatency`,
  `halfLineLatencyInv_elasticBprLatency`, `tendsto_elasticBprLatency_zero_of_lt`,
  `elasticBprLatency_self_cap`, `tendsto_elasticBprLatency_atTop_of_gt`, `shiftedPowerLatency`,
  `shiftedPowerLatency_zero`, `shiftedPowerLatency_one_div_four`,
  `isHalfLineCoerciveLatency_shiftedPowerLatency`, `halfLineLatencyInv_shiftedPowerLatency`,
  `tendsto_shiftedPowerLatency_atTop_of_pos`.
- **Witnesses**: `isHalfLineCoerciveLatency_affine_one`, `halfLineAntideriv_affine_one`,
  `halfLineLatencyInv_affine_one`, `halfLineAntiderivConj_affine_one`,
  `not_isHalfLineCoerciveLatency_const_one`, `two_notMem_halfLineAntiderivConjDom_const_one`,
  `fenchelConjugate_halfLineAntiderivExt_const_one_two`.

## References

* Ekaterina Kotliarova, Alexander Gasnikov, Evgenia Gasnikova, Demyan Yarmoshik, *Finding
  equilibrium in two-stage traffic assignment model*, arXiv:2012.04516 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

/-! ### Antiderivative and coercive half-line latencies -/

section Antiderivative

/-- Half-line antiderivative `u ↦ ∫ z in (0 : ℝ)..u, τ z` of a function `τ : ℝ → ℝ`. -/
def halfLineAntideriv (τ : ℝ → ℝ) (u : ℝ) : ℝ := ∫ z in (0 : ℝ)..u, τ z

theorem halfLineAntideriv_def (τ : ℝ → ℝ) (u : ℝ) :
    halfLineAntideriv τ u = ∫ z in (0 : ℝ)..u, τ z := rfl

@[simp, grind =]
theorem halfLineAntideriv_zero (τ : ℝ → ℝ) : halfLineAntideriv τ 0 = 0 := by
  simp [halfLineAntideriv]

private lemma intervalIntegrable_of_continuousOn_Ici {τ : ℝ → ℝ} (hτ : ContinuousOn τ (Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable τ volume a b := by
  refine (hτ.mono fun z hz ↦ ?_).intervalIntegrable
  simp only [mem_Ici, mem_uIcc] at hz ⊢
  rcases hz with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith

private lemma convex_tangent_combo {a b x y z s c : ℝ} (hab : a + b = 1)
    (hz : z = a * x + b * y) : a * (s + c * (x - z)) + b * (s + c * (y - z)) = s := by
  linear_combination (s - c * z) * hab - c * hz

private lemma const_mul_le_integral_of_mono {τ : ℝ → ℝ} (hc : ContinuousOn τ (Ici 0))
    (hm : MonotoneOn τ (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * τ a ≤ ∫ z in a..b, τ z := by
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (intervalIntegrable_of_continuousOn_Ici hc ha (le_trans ha hab))
      fun z hz ↦ hm ha (le_trans ha hz.1) hz.1

private lemma integral_le_const_mul_of_mono {τ : ℝ → ℝ} (hc : ContinuousOn τ (Ici 0))
    (hm : MonotoneOn τ (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ z in a..b, τ z ≤ (b - a) * τ b := by
  simpa [intervalIntegral.integral_const, smul_eq_mul] using
    intervalIntegral.integral_mono_on hab
      (intervalIntegrable_of_continuousOn_Ici hc ha (le_trans ha hab))
      intervalIntegrable_const fun z hz ↦ hm (le_trans ha hz.1) (le_trans ha hab) hz.2

variable {τ : ℝ → ℝ}

/-- Difference of `halfLineAntideriv τ` on `[0, ∞)` equals the oriented interval integral. -/
theorem halfLineAntideriv_sub (hτ : ContinuousOn τ (Ici 0)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    halfLineAntideriv τ v - halfLineAntideriv τ u = ∫ z in u..v, τ z := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Ici hτ le_rfl hu)
    (intervalIntegrable_of_continuousOn_Ici hτ hu hv)
  rw [halfLineAntideriv_def, halfLineAntideriv_def]; linarith

/-- For `τ` continuous on `[0, ∞)`, `halfLineAntideriv τ` has derivative `τ u` at `u > 0`. -/
theorem hasDerivAt_halfLineAntideriv_of_pos (hτ : ContinuousOn τ (Ici 0)) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (halfLineAntideriv τ) (τ u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_of_continuousOn_Ici hτ le_rfl hu.le)
    ((hτ.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi u hu)
    (hτ.continuousAt (Ici_mem_nhds hu))

/-- For `τ` continuous on `[0, ∞)`, `halfLineAntideriv τ` has derivative `τ u` within `[0, ∞)`. -/
theorem hasDerivWithinAt_halfLineAntideriv_Ici (hτ : ContinuousOn τ (Ici 0)) {u : ℝ}
    (hu : 0 ≤ u) : HasDerivWithinAt (halfLineAntideriv τ) (τ u) (Ici 0) u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · exact intervalIntegral.integral_hasDerivWithinAt_right
      (intervalIntegrable_of_continuousOn_Ici hτ le_rfl le_rfl)
      ((hτ.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
      ((hτ 0 le_rfl).mono Ioi_subset_Ici_self)
  · exact (hasDerivAt_halfLineAntideriv_of_pos hτ hpos).hasDerivWithinAt

/-- For `τ` continuous on `[0, ∞)`, `halfLineAntideriv τ` is continuous on `[0, ∞)`. -/
theorem continuousOn_halfLineAntideriv (hτ : ContinuousOn τ (Ici 0)) :
    ContinuousOn (halfLineAntideriv τ) (Ici 0) :=
  fun _ hu ↦ (hasDerivWithinAt_halfLineAntideriv_Ici hτ hu).continuousWithinAt

/-- For globally continuous `τ : ℝ → ℝ`, `halfLineAntideriv τ` has derivative `τ u` everywhere. -/
theorem hasDerivAt_halfLineAntideriv (hτ : Continuous τ) (u : ℝ) :
    HasDerivAt (halfLineAntideriv τ) (τ u) u :=
  (hτ.integral_hasStrictDerivAt 0 u).hasDerivAt

/-- Supporting tangent inequality for a continuous monotone latency on `[0, ∞)`. -/
theorem halfLineAntideriv_add_mul_sub_le (hc : ContinuousOn τ (Ici 0)) (hm : MonotoneOn τ (Ici 0))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    halfLineAntideriv τ u + τ u * (v - u) ≤ halfLineAntideriv τ v := by
  have hsub := halfLineAntideriv_sub hc hu hv
  rcases le_total u v with huv | hvu
  · linarith [const_mul_le_integral_of_mono hc hm hu huv]
  · rw [intervalIntegral.integral_symm] at hsub
    linarith [integral_le_const_mul_of_mono hc hm hv hvu]

/-- Strict supporting tangent inequality for a continuous strictly monotone latency on `[0, ∞)`. -/
theorem halfLineAntideriv_add_mul_sub_lt (hc : ContinuousOn τ (Ici 0))
    (hs : StrictMonoOn τ (Ici 0)) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : u ≠ v) :
    halfLineAntideriv τ u + τ u * (v - u) < halfLineAntideriv τ v := by
  have hm := hs.monotoneOn
  have hsub := halfLineAntideriv_sub hc hu hv
  set m := (u + v) / 2 with hm_def
  have hm0 : 0 ≤ m := by linarith
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Ici hc hu hm0)
      (intervalIntegrable_of_continuousOn_Ici hc hm0 hv)).symm
    have h1 := const_mul_le_integral_of_mono hc hm hu (by linarith : u ≤ m)
    have h2 := const_mul_le_integral_of_mono hc hm hm0 (by linarith : m ≤ v)
    have hmul := mul_lt_mul_of_pos_left (hs hu hm0 (by linarith)) (by linarith : 0 < v - m)
    linarith
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Ici hc hv hm0)
      (intervalIntegrable_of_continuousOn_Ici hc hm0 hu)).symm
    have h1 := integral_le_const_mul_of_mono hc hm hv (by linarith : v ≤ m)
    have h2 := integral_le_const_mul_of_mono hc hm hm0 (by linarith : m ≤ u)
    have hmul := mul_lt_mul_of_pos_left (hs hm0 hu (by linarith)) (by linarith : 0 < m - v)
    rw [intervalIntegral.integral_symm] at hsub
    linarith

/-- If `τ` is continuous and monotone on `[0, ∞)`, `halfLineAntideriv τ` is convex on `[0, ∞)`. -/
theorem convexOn_Ici_halfLineAntideriv (hc : ContinuousOn τ (Ici 0)) (hm : MonotoneOn τ (Ici 0)) :
    ConvexOn ℝ (Ici 0) (halfLineAntideriv τ) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z := a * x + b * y with hz_def
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left (halfLineAntideriv_add_mul_sub_le hc hm hz hx) ha)
    (mul_le_mul_of_nonneg_left (halfLineAntideriv_add_mul_sub_le hc hm hz hy) hb)
  linarith [convex_tangent_combo hab hz_def (s := halfLineAntideriv τ z) (c := τ z)]

/-- If `τ` is continuous and strictly monotone on `[0, ∞)`, `halfLineAntideriv τ` is strictly
convex on `[0, ∞)`. -/
theorem strictConvexOn_Ici_halfLineAntideriv (hc : ContinuousOn τ (Ici 0))
    (hs : StrictMonoOn τ (Ici 0)) : StrictConvexOn ℝ (Ici 0) (halfLineAntideriv τ) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z := a * x + b * y with hz_def
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)
  have hcomb := add_lt_add
    (mul_lt_mul_of_pos_left
      (halfLineAntideriv_add_mul_sub_lt hc hs hz hx fun h ↦ hxy (by nlinarith)) ha)
    (mul_lt_mul_of_pos_left
      (halfLineAntideriv_add_mul_sub_lt hc hs hz hy fun h ↦ hxy (by nlinarith)) hb)
  linarith [convex_tangent_combo hab hz_def (s := halfLineAntideriv τ z) (c := τ z)]

/-- A real function `τ : ℝ → ℝ` is a *half-line coercive latency* if it is continuous and strictly
increasing on `[0, ∞)` and diverges to `+∞` at `+∞`. -/
def IsHalfLineCoerciveLatency (τ : ℝ → ℝ) : Prop :=
  ContinuousOn τ (Ici 0) ∧ StrictMonoOn τ (Ici 0) ∧ Tendsto τ atTop atTop

theorem isHalfLineCoerciveLatency_def (τ : ℝ → ℝ) :
    IsHalfLineCoerciveLatency τ ↔
      ContinuousOn τ (Ici 0) ∧ StrictMonoOn τ (Ici 0) ∧ Tendsto τ atTop atTop := Iff.rfl

@[simp, grind =]
theorem isHalfLineCoerciveLatency_iff (τ : ℝ → ℝ) :
    IsHalfLineCoerciveLatency τ ↔
      ContinuousOn τ (Ici 0) ∧ StrictMonoOn τ (Ici 0) ∧ Tendsto τ atTop atTop := Iff.rfl

/-- Continuity projection of `IsHalfLineCoerciveLatency`. -/
theorem IsHalfLineCoerciveLatency.continuousOn (hτ : IsHalfLineCoerciveLatency τ) :
    ContinuousOn τ (Ici 0) := hτ.1

/-- Strict monotonicity projection of `IsHalfLineCoerciveLatency`. -/
theorem IsHalfLineCoerciveLatency.strictMonoOn (hτ : IsHalfLineCoerciveLatency τ) :
    StrictMonoOn τ (Ici 0) := hτ.2.1

/-- Weak monotonicity projection of `IsHalfLineCoerciveLatency`. -/
theorem IsHalfLineCoerciveLatency.monotoneOn (hτ : IsHalfLineCoerciveLatency τ) :
    MonotoneOn τ (Ici 0) := hτ.2.1.monotoneOn

/-- Divergence-to-`+∞` projection of `IsHalfLineCoerciveLatency`. -/
theorem IsHalfLineCoerciveLatency.tendsto_atTop (hτ : IsHalfLineCoerciveLatency τ) :
    Tendsto τ atTop atTop := hτ.2.2

end Antiderivative

/-! ### Extended-real extension and exact `TauCeti.fenchelConjugate` bridge -/

section ConjugateBridge

/-- Extended-real indicator extension of `halfLineAntideriv τ`, equal to `⊤` on `(-∞, 0)`. -/
def halfLineAntiderivExt (τ : ℝ → ℝ) (u : ℝ) : EReal :=
  if 0 ≤ u then (halfLineAntideriv τ u : EReal) else ⊤

theorem halfLineAntiderivExt_def (τ : ℝ → ℝ) (u : ℝ) :
    halfLineAntiderivExt τ u = if 0 ≤ u then (halfLineAntideriv τ u : EReal) else ⊤ := rfl

/-- On `[0, ∞)`, `halfLineAntiderivExt τ u` is the coercion of `halfLineAntideriv τ u`. -/
theorem halfLineAntiderivExt_of_nonneg (τ : ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    halfLineAntiderivExt τ u = (halfLineAntideriv τ u : EReal) := by
  simp [halfLineAntiderivExt, hu]

/-- On `(-∞, 0)`, `halfLineAntiderivExt τ u` equals `⊤`. -/
theorem halfLineAntiderivExt_of_neg (τ : ℝ → ℝ) {u : ℝ} (hu : u < 0) :
    halfLineAntiderivExt τ u = ⊤ := by
  simp [halfLineAntiderivExt, not_le.mpr hu]

@[simp, grind =]
theorem halfLineAntiderivExt_zero (τ : ℝ → ℝ) : halfLineAntiderivExt τ 0 = 0 := by
  simp [halfLineAntiderivExt]

/-- The extended-real antiderivative never takes the value `⊥`. -/
theorem halfLineAntiderivExt_ne_bot (τ : ℝ → ℝ) (u : ℝ) : halfLineAntiderivExt τ u ≠ ⊥ := by
  rw [halfLineAntiderivExt_def]; split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

/-- Effective domain of the real-valued half-line conjugate: slopes `t` for which
`u ↦ u * t - halfLineAntideriv τ u` is bounded above on `[0, ∞)`. -/
def halfLineAntiderivConjDom (τ : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | BddAbove ((fun u : ℝ ↦ u * t - halfLineAntideriv τ u) '' Ici 0)}

theorem halfLineAntiderivConjDom_def (τ : ℝ → ℝ) :
    halfLineAntiderivConjDom τ =
      {t : ℝ | BddAbove ((fun u : ℝ ↦ u * t - halfLineAntideriv τ u) '' Ici 0)} := rfl

@[simp, grind =]
theorem mem_halfLineAntiderivConjDom_iff (τ : ℝ → ℝ) (t : ℝ) :
    t ∈ halfLineAntiderivConjDom τ ↔
      BddAbove ((fun u : ℝ ↦ u * t - halfLineAntideriv τ u) '' Ici 0) := Iff.rfl

/-- Real-valued half-line Legendre--Fenchel conjugate, semantically guarded by
`t ∈ halfLineAntiderivConjDom τ`. -/
def halfLineAntiderivConj (τ : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun u : ℝ ↦ u * t - halfLineAntideriv τ u) '' Ici 0)

theorem halfLineAntiderivConj_def (τ : ℝ → ℝ) (t : ℝ) :
    halfLineAntiderivConj τ t =
      sSup ((fun u : ℝ ↦ u * t - halfLineAntideriv τ u) '' Ici 0) := rfl

private lemma image_conj_nonempty (τ : ℝ → ℝ) (t : ℝ) :
    ((fun u : ℝ ↦ u * t - halfLineAntideriv τ u) '' Ici 0).Nonempty := ⟨0, 0, le_rfl, by simp⟩

private lemma inner_real_eq_mul (u t : ℝ) : innerₗ ℝ u t = u * t := by
  simp [innerₗ_apply_apply, mul_comm]

private lemma affine_conj_term {a b t₁ t₂ u s : ℝ} (hab : a + b = 1) :
    u * (a * t₁ + b * t₂) - s = a * (u * t₁ - s) + b * (u * t₂ - s) := by
  linear_combination s * hab

/-- The extended-real Legendre--Fenchel conjugate of `halfLineAntiderivExt τ` never equals `⊥`. -/
theorem fenchelConjugate_halfLineAntiderivExt_ne_bot (τ : ℝ → ℝ) (t : ℝ) :
    fenchelConjugate (innerₗ ℝ) (halfLineAntiderivExt τ) t ≠ ⊥ := by
  refine fenchelConjugate_ne_bot (innerₗ ℝ) (x := 0) ?_ t
  rw [halfLineAntiderivExt_zero]; exact EReal.coe_ne_top 0

private lemma fenchelConjugate_halfLineAntiderivExt_le_coe_iff (τ : ℝ → ℝ) (t M : ℝ) :
    fenchelConjugate (innerₗ ℝ) (halfLineAntiderivExt τ) t ≤ (M : EReal) ↔
      ∀ u : ℝ, 0 ≤ u → u * t - halfLineAntideriv τ u ≤ M := by
  rw [fenchelConjugate_le_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u ↦ ?_⟩
  · have h1 := h u
    rwa [inner_real_eq_mul, halfLineAntiderivExt_of_nonneg τ hu, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at h1
  · by_cases hu : 0 ≤ u
    · rw [inner_real_eq_mul, halfLineAntiderivExt_of_nonneg τ hu, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      exact h u hu
    · rw [halfLineAntiderivExt_of_neg τ (not_le.mp hu), EReal.sub_top]; exact bot_le

/-- Finiteness characterization: `fenchelConjugate (innerₗ ℝ) (halfLineAntiderivExt τ) t ≠ ⊤`
if and only if `t ∈ halfLineAntiderivConjDom τ`. -/
theorem fenchelConjugate_halfLineAntiderivExt_ne_top_iff (τ : ℝ → ℝ) (t : ℝ) :
    fenchelConjugate (innerₗ ℝ) (halfLineAntiderivExt τ) t ≠ ⊤ ↔
      t ∈ halfLineAntiderivConjDom τ := by
  constructor
  · intro hne
    have hbot := fenchelConjugate_halfLineAntiderivExt_ne_bot τ t
    refine ⟨(fenchelConjugate (innerₗ ℝ) (halfLineAntiderivExt τ) t).toReal, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (fenchelConjugate_halfLineAntiderivExt_le_coe_iff τ t _).mp
      (by rw [EReal.coe_toReal hne hbot]) u hu
  · rintro ⟨M, hM⟩ htop
    have hle := (fenchelConjugate_halfLineAntiderivExt_le_coe_iff τ t M).mpr fun u hu ↦
      hM ⟨u, hu, rfl⟩
    rw [htop] at hle
    exact EReal.coe_ne_top M (top_le_iff.mp hle)

/-- Exact bridge to `TauCeti.fenchelConjugate`: for `t ∈ halfLineAntiderivConjDom τ`,
`(halfLineAntiderivConj τ t : EReal) = fenchelConjugate (innerₗ ℝ) (halfLineAntiderivExt τ) t`. -/
theorem coe_halfLineAntiderivConj_eq_fenchelConjugate {τ : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ halfLineAntiderivConjDom τ) :
    (halfLineAntiderivConj τ t : EReal) =
      fenchelConjugate (innerₗ ℝ) (halfLineAntiderivExt τ) t := by
  have hne_top := (fenchelConjugate_halfLineAntiderivExt_ne_top_iff τ t).mpr ht
  have hne_bot := fenchelConjugate_halfLineAntiderivExt_ne_bot τ t
  refine le_antisymm ?_ ((fenchelConjugate_halfLineAntiderivExt_le_coe_iff τ t _).mpr fun u hu ↦
    le_csSup ht ⟨u, hu, rfl⟩)
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff]
  refine csSup_le (image_conj_nonempty τ t) ?_
  rintro _ ⟨u, hu, rfl⟩
  have hsub := sub_le_fenchelConjugate (innerₗ ℝ) (halfLineAntiderivExt τ) u t
  rwa [inner_real_eq_mul, halfLineAntiderivExt_of_nonneg τ hu, ← EReal.coe_sub,
    ← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hsub

/-- The real-valued conjugate is nonnegative on its effective domain. -/
theorem halfLineAntiderivConj_nonneg {τ : ℝ → ℝ} {t : ℝ} (ht : t ∈ halfLineAntiderivConjDom τ) :
    0 ≤ halfLineAntiderivConj τ t :=
  le_csSup ht ⟨0, le_rfl, by simp⟩

/-- Downward closure of `halfLineAntiderivConjDom τ`. -/
theorem mem_halfLineAntiderivConjDom_of_le {τ : ℝ → ℝ} {t₁ t₂ : ℝ} (hle : t₁ ≤ t₂)
    (ht₂ : t₂ ∈ halfLineAntiderivConjDom τ) : t₁ ∈ halfLineAntiderivConjDom τ := by
  rcases ht₂ with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hle hu) _) (hM ⟨u, hu, rfl⟩)

/-- **Fenchel--Young inequality** on `[0, ∞)` for `t ∈ halfLineAntiderivConjDom τ`. -/
theorem mul_le_halfLineAntideriv_add_conj {τ : ℝ → ℝ} {u t : ℝ} (hu : 0 ≤ u)
    (ht : t ∈ halfLineAntiderivConjDom τ) :
    u * t ≤ halfLineAntideriv τ u + halfLineAntiderivConj τ t := by
  have h : u * t - halfLineAntideriv τ u ≤ halfLineAntiderivConj τ t :=
    le_csSup ht ⟨u, hu, rfl⟩
  linarith

section MonoConj
variable {τ : ℝ → ℝ} (hc : ContinuousOn τ (Ici 0)) (hm : MonotoneOn τ (Ici 0))
include hc hm

private lemma mul_sub_le_zero_of_le_zero_val {t u : ℝ} (ht : t ≤ τ 0) (hu : 0 ≤ u) :
    u * t - halfLineAntideriv τ u ≤ 0 := by
  have htan := halfLineAntideriv_add_mul_sub_le hc hm le_rfl hu
  rw [halfLineAntideriv_zero, zero_add, sub_zero] at htan
  linarith [mul_le_mul_of_nonneg_left ht hu]

/-- Every slope `t ≤ τ 0` lies in `halfLineAntiderivConjDom τ` for continuous monotone `τ`. -/
theorem mem_halfLineAntiderivConjDom_of_le_zero_val {t : ℝ} (ht : t ≤ τ 0) :
    t ∈ halfLineAntiderivConjDom τ :=
  ⟨0, by rintro _ ⟨u, hu, rfl⟩; exact mul_sub_le_zero_of_le_zero_val hc hm ht hu⟩

/-- For `τ` continuous and monotone on `[0, ∞)` and `t ≤ τ 0`, the conjugate vanishes. -/
theorem halfLineAntiderivConj_of_le_zero_val {t : ℝ} (ht : t ≤ τ 0) :
    halfLineAntiderivConj τ t = 0 :=
  le_antisymm (csSup_le (image_conj_nonempty τ t)
      (by rintro _ ⟨u, hu, rfl⟩; exact mul_sub_le_zero_of_le_zero_val hc hm ht hu))
    (halfLineAntiderivConj_nonneg (mem_halfLineAntiderivConjDom_of_le_zero_val hc hm ht))

/-- For `τ` continuous and monotone on `[0, ∞)` and `0 ≤ u`, `τ u` lies in the effective domain. -/
theorem apply_mem_halfLineAntiderivConjDom {u : ℝ} (hu : 0 ≤ u) :
    τ u ∈ halfLineAntiderivConjDom τ :=
  ⟨u * τ u - halfLineAntideriv τ u, by
    rintro _ ⟨v, hv, rfl⟩; linarith [halfLineAntideriv_add_mul_sub_le hc hm hu hv]⟩

/-- **Fenchel--Young equality** at `t = τ u` for continuous monotone `τ` on `[0, ∞)`. -/
theorem halfLineAntiderivConj_apply_eq {u : ℝ} (hu : 0 ≤ u) :
    halfLineAntiderivConj τ (τ u) = u * τ u - halfLineAntideriv τ u :=
  le_antisymm (csSup_le (image_conj_nonempty τ (τ u)) fun _ ⟨v, hv, h⟩ ↦
      h ▸ by linarith [halfLineAntideriv_add_mul_sub_le hc hm hu hv])
    (le_csSup (apply_mem_halfLineAntiderivConjDom hc hm hu) ⟨u, hu, rfl⟩)

/-- Greatest-element biconjugate representation attained at `t = τ u`. -/
theorem isGreatest_halfLineAntideriv_conj {u : ℝ} (hu : 0 ≤ u) :
    IsGreatest ((fun t ↦ u * t - halfLineAntiderivConj τ t) '' halfLineAntiderivConjDom τ)
      (halfLineAntideriv τ u) := by
  refine ⟨⟨τ u, apply_mem_halfLineAntiderivConjDom hc hm hu, ?_⟩, ?_⟩
  · dsimp only; rw [halfLineAntiderivConj_apply_eq hc hm hu]; ring
  · rintro _ ⟨t, ht, rfl⟩; linarith [mul_le_halfLineAntideriv_add_conj hu ht]

/-- **Biconjugate identity** on the half-line for continuous monotone `τ` on `[0, ∞)`. -/
theorem halfLineAntideriv_eq_sSup_conj {u : ℝ} (hu : 0 ≤ u) :
    halfLineAntideriv τ u =
      sSup ((fun t ↦ u * t - halfLineAntiderivConj τ t) '' halfLineAntiderivConjDom τ) :=
  (isGreatest_halfLineAntideriv_conj hc hm hu).csSup_eq.symm

end MonoConj

/-- The effective conjugate domain `halfLineAntiderivConjDom τ` is convex. -/
theorem convex_halfLineAntiderivConjDom (τ : ℝ → ℝ) : Convex ℝ (halfLineAntiderivConjDom τ) := by
  intro t₁ ⟨M₁, hM₁⟩ t₂ ⟨M₂, hM₂⟩ a b ha hb hab
  refine ⟨a * M₁ + b * M₂, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  simp only [smul_eq_mul]
  rw [affine_conj_term hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (hM₁ ⟨u, hu, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (hM₂ ⟨u, hu, rfl⟩) hb)

/-- The half-line conjugate is convex on its effective domain. -/
theorem convexOn_halfLineAntiderivConj (τ : ℝ → ℝ) :
    ConvexOn ℝ (halfLineAntiderivConjDom τ) (halfLineAntiderivConj τ) := by
  refine ⟨convex_halfLineAntiderivConjDom τ, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine csSup_le (image_conj_nonempty τ (a * t₁ + b * t₂)) ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only; rw [affine_conj_term hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup ht₁ ⟨u, hu, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (le_csSup ht₂ ⟨u, hu, rfl⟩) hb)

/-- The half-line conjugate is monotone on its effective domain. -/
theorem monotoneOn_halfLineAntiderivConj (τ : ℝ → ℝ) :
    MonotoneOn (halfLineAntiderivConj τ) (halfLineAntiderivConjDom τ) := by
  intro t₁ _ t₂ ht₂ hle
  refine csSup_le (image_conj_nonempty τ t₁) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hle hu) _) (le_csSup ht₂ ⟨u, hu, rfl⟩)

end ConjugateBridge

/-! ### Clamped right-inverse and coercive differentiability -/

section CoerciveInverse

/-- Clamped right-inverse of `τ : ℝ → ℝ` on `[0, ∞)`: `0` for `t ≤ τ 0`, and
`sSup {u : ℝ | 0 ≤ u ∧ τ u ≤ t}` otherwise. -/
def halfLineLatencyInv (τ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ τ 0 then 0 else sSup {u : ℝ | 0 ≤ u ∧ τ u ≤ t}

theorem halfLineLatencyInv_def (τ : ℝ → ℝ) (t : ℝ) :
    halfLineLatencyInv τ t = if t ≤ τ 0 then 0 else sSup {u : ℝ | 0 ≤ u ∧ τ u ≤ t} := rfl

/-- Below the zero-flow threshold `τ 0`, the right-inverse is clamped to `0`. -/
theorem halfLineLatencyInv_of_le_zero (τ : ℝ → ℝ) {t : ℝ} (ht : t ≤ τ 0) :
    halfLineLatencyInv τ t = 0 := by
  simp [halfLineLatencyInv, ht]

section Coercive
variable {τ : ℝ → ℝ} (hτ : IsHalfLineCoerciveLatency τ)
include hτ

private lemma exists_nonneg_apply_eq {t : ℝ} (ht : τ 0 ≤ t) : ∃ u : ℝ, 0 ≤ u ∧ τ u = t := by
  have hev : ∀ᶠ u in atTop, t ≤ τ u := hτ.tendsto_atTop.eventually (eventually_ge_atTop t)
  obtain ⟨R, hR, hR0⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc hR0
    (hτ.continuousOn.mono fun _ hx ↦ hx.1) ⟨ht, hR⟩
  exact ⟨u, hu.1, hu_eq⟩

private lemma sublevel_eq_Icc {u₀ : ℝ} (hu₀ : 0 ≤ u₀) :
    {u : ℝ | 0 ≤ u ∧ τ u ≤ τ u₀} = Icc 0 u₀ := by
  ext u
  simp only [mem_ofPred_eq, mem_Icc, and_congr_right_iff]
  exact fun hu ↦ hτ.strictMonoOn.le_iff_le hu hu₀

/-- For a coercive half-line latency, the effective conjugate domain is all of `ℝ`. -/
theorem halfLineAntiderivConjDom_eq_univ : halfLineAntiderivConjDom τ = univ := by
  refine eq_univ_iff_forall.mpr fun t ↦ ?_
  rcases le_or_gt t (τ 0) with ht | ht
  · exact mem_halfLineAntiderivConjDom_of_le_zero_val hτ.continuousOn hτ.monotoneOn ht
  · obtain ⟨u, hu, rfl⟩ := exists_nonneg_apply_eq hτ ht.le
    exact apply_mem_halfLineAntiderivConjDom hτ.continuousOn hτ.monotoneOn hu

private lemma halfLineLatencyInv_eq_of_gt {t u₀ : ℝ} (hlt : τ 0 < t) (hu₀ : 0 ≤ u₀)
    (hEq : τ u₀ = t) : halfLineLatencyInv τ t = u₀ := by
  rw [halfLineLatencyInv_def]; simp only [not_le.mpr hlt, ↓reduceIte]
  rw [← hEq, sublevel_eq_Icc hτ hu₀, csSup_Icc hu₀]

/-- For a coercive latency, `halfLineLatencyInv τ t` is always nonnegative. -/
theorem halfLineLatencyInv_nonneg (t : ℝ) : 0 ≤ halfLineLatencyInv τ t := by
  by_cases ht : t ≤ τ 0
  · rw [halfLineLatencyInv_of_le_zero τ ht]
  · obtain ⟨u₀, hu₀, hEq⟩ := exists_nonneg_apply_eq hτ (not_le.mp ht).le
    rwa [halfLineLatencyInv_eq_of_gt hτ (not_le.mp ht) hu₀ hEq]

/-- For a coercive latency, `0 < halfLineLatencyInv τ t` if and only if `τ 0 < t`. -/
theorem halfLineLatencyInv_pos_iff (t : ℝ) : 0 < halfLineLatencyInv τ t ↔ τ 0 < t := by
  by_cases ht : t ≤ τ 0
  · simp [halfLineLatencyInv_of_le_zero τ ht, not_lt.mpr ht]
  · have hlt : τ 0 < t := not_le.mp ht
    obtain ⟨u₀, hu₀, hEq⟩ := exists_nonneg_apply_eq hτ hlt.le
    rw [halfLineLatencyInv_eq_of_gt hτ hlt hu₀ hEq]
    exact ⟨fun _ ↦ hlt, fun _ ↦ lt_of_le_of_ne hu₀ fun h ↦ hlt.ne (h ▸ hEq)⟩

/-- Right-inverse identity: for a coercive latency and `τ 0 ≤ t`, `τ (halfLineLatencyInv τ t) = t`.
-/
theorem apply_halfLineLatencyInv_eq {t : ℝ} (ht : τ 0 ≤ t) : τ (halfLineLatencyInv τ t) = t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [halfLineLatencyInv_of_le_zero τ le_rfl]
  · obtain ⟨u₀, hu₀, hEq⟩ := exists_nonneg_apply_eq hτ hlt.le
    rw [halfLineLatencyInv_eq_of_gt hτ hlt hu₀ hEq, hEq]

/-- Left-inverse identity on `[0, ∞)`: for a coercive latency and `0 ≤ u`,
`halfLineLatencyInv τ (τ u) = u`. -/
theorem halfLineLatencyInv_apply_eq {u : ℝ} (hu : 0 ≤ u) : halfLineLatencyInv τ (τ u) = u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · exact halfLineLatencyInv_of_le_zero τ le_rfl
  · exact halfLineLatencyInv_eq_of_gt hτ (hτ.strictMonoOn le_rfl hu hpos) hu rfl

/-- Complementarity: either `halfLineLatencyInv τ t = 0` or `τ (halfLineLatencyInv τ t) = t`. -/
theorem halfLineLatencyInv_eq_zero_or_apply_eq (t : ℝ) :
    halfLineLatencyInv τ t = 0 ∨ τ (halfLineLatencyInv τ t) = t := by
  by_cases ht : t ≤ τ 0
  · exact Or.inl (halfLineLatencyInv_of_le_zero τ ht)
  · exact Or.inr (apply_halfLineLatencyInv_eq hτ (not_le.mp ht).le)

/-- Dual inequality of complementarity: `t ≤ τ (halfLineLatencyInv τ t)` for every `t : ℝ`. -/
theorem le_apply_halfLineLatencyInv (t : ℝ) : t ≤ τ (halfLineLatencyInv τ t) := by
  by_cases ht : t ≤ τ 0
  · rwa [halfLineLatencyInv_of_le_zero τ ht]
  · rw [apply_halfLineLatencyInv_eq hτ (not_le.mp ht).le]

/-- Full complementarity characterization of `halfLineLatencyInv τ t = u`. -/
theorem halfLineLatencyInv_eq_iff (t u : ℝ) :
    halfLineLatencyInv τ t = u ↔ (u = 0 ∧ t ≤ τ 0) ∨ (0 ≤ u ∧ τ u = t) := by
  constructor
  · rintro rfl
    by_cases ht : t ≤ τ 0
    · exact Or.inl ⟨halfLineLatencyInv_of_le_zero τ ht, ht⟩
    · exact Or.inr ⟨halfLineLatencyInv_nonneg hτ t,
        apply_halfLineLatencyInv_eq hτ (not_le.mp ht).le⟩
  · rintro (⟨rfl, ht⟩ | ⟨hu, rfl⟩)
    · exact halfLineLatencyInv_of_le_zero τ ht
    · exact halfLineLatencyInv_apply_eq hτ hu

/-- For a coercive latency, `halfLineLatencyInv τ` is monotone on `ℝ`. -/
theorem monotone_halfLineLatencyInv : Monotone (halfLineLatencyInv τ) := by
  intro t₁ t₂ hle
  by_cases ht₁ : t₁ ≤ τ 0
  · rw [halfLineLatencyInv_of_le_zero τ ht₁]; exact halfLineLatencyInv_nonneg hτ t₂
  · have h1 : τ 0 < t₁ := not_le.mp ht₁
    exact (hτ.strictMonoOn.le_iff_le (halfLineLatencyInv_nonneg hτ t₁)
      (halfLineLatencyInv_nonneg hτ t₂)).mp
      (by rwa [apply_halfLineLatencyInv_eq hτ h1.le,
        apply_halfLineLatencyInv_eq hτ (le_trans h1.le hle)])

/-- For a coercive latency, `halfLineLatencyInv τ` is strictly monotone on `[τ 0, ∞)`. -/
theorem strictMonoOn_halfLineLatencyInv :
    StrictMonoOn (halfLineLatencyInv τ) (Ici (τ 0)) := fun _ ht₁ _ ht₂ hlt ↦
  (hτ.strictMonoOn.lt_iff_lt (halfLineLatencyInv_nonneg hτ _)
    (halfLineLatencyInv_nonneg hτ _)).mp
    (by rwa [apply_halfLineLatencyInv_eq hτ ht₁, apply_halfLineLatencyInv_eq hτ ht₂])

/-- For a coercive latency, `halfLineLatencyInv τ` is globally continuous on `ℝ`. -/
theorem continuous_halfLineLatencyInv : Continuous (halfLineLatencyInv τ) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  set u := halfLineLatencyInv τ t
  have hu : 0 ≤ u := halfLineLatencyInv_nonneg hτ t
  have hε2 : 0 < ε / 2 := half_pos hε
  have hu_plus : u + ε / 2 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
  have hδ₁ : 0 < τ (u + ε / 2) - t := by
    have h1 : τ u < τ (u + ε / 2) := hτ.strictMonoOn hu hu_plus (by linarith)
    linarith [le_apply_halfLineLatencyInv hτ t]
  have h_upper : ∀ t', t' ≤ τ (u + ε / 2) → halfLineLatencyInv τ t' ≤ u + ε / 2 := fun t' h ↦ by
    have hm := monotone_halfLineLatencyInv hτ h
    rwa [halfLineLatencyInv_apply_eq hτ hu_plus] at hm
  by_cases hsmall : u ≤ ε / 2
  · refine ⟨τ (u + ε / 2) - t, hδ₁, fun t' ht' ↦ ?_⟩
    rw [Real.dist_eq] at ht' ⊢
    have := h_upper t' (by linarith [(abs_lt.mp ht').2])
    have := halfLineLatencyInv_nonneg hτ t'
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · have hu_minus : u - ε / 2 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith)
    have hτu : τ u = t :=
      apply_halfLineLatencyInv_eq hτ ((halfLineLatencyInv_pos_iff hτ t).mp (by linarith)).le
    have hδ₂ : 0 < t - τ (u - ε / 2) := by
      have h1 : τ (u - ε / 2) < τ u := hτ.strictMonoOn hu_minus hu (by linarith); linarith
    set δ := min (τ (u + ε / 2) - t) (t - τ (u - ε / 2))
    refine ⟨δ, lt_min hδ₁ hδ₂, fun t' ht' ↦ ?_⟩
    rw [Real.dist_eq] at ht' ⊢
    have hdm1 : δ ≤ τ (u + ε / 2) - t := min_le_left _ _
    have hdm2 : δ ≤ t - τ (u - ε / 2) := min_le_right _ _
    have h1 := h_upper t' (by linarith [(abs_lt.mp ht').2])
    have h2 : u - ε / 2 ≤ halfLineLatencyInv τ t' := by
      have hm := monotone_halfLineLatencyInv hτ (by linarith [(abs_lt.mp ht').1] :
        τ (u - ε / 2) ≤ t')
      rwa [halfLineLatencyInv_apply_eq hτ hu_minus] at hm
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Attainment formula for the conjugate under coercivity. -/
theorem halfLineAntiderivConj_eq_mul_sub (t : ℝ) :
    halfLineAntiderivConj τ t =
      halfLineLatencyInv τ t * t - halfLineAntideriv τ (halfLineLatencyInv τ t) := by
  by_cases ht : t ≤ τ 0
  · rw [halfLineAntiderivConj_of_le_zero_val hτ.continuousOn hτ.monotoneOn ht,
      halfLineLatencyInv_of_le_zero τ ht]; simp
  · have heq := apply_halfLineLatencyInv_eq hτ (not_le.mp ht).le
    have hconj := halfLineAntiderivConj_apply_eq hτ.continuousOn hτ.monotoneOn
      (halfLineLatencyInv_nonneg hτ t)
    rwa [heq] at hconj

/-- Strict Fenchel--Young equality characterization under coercivity for `0 ≤ u`. -/
theorem halfLineAntideriv_add_conj_eq_mul_iff {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    halfLineAntideriv τ u + halfLineAntiderivConj τ t = u * t ↔ u = halfLineLatencyInv τ t := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; linarith [halfLineAntiderivConj_eq_mul_sub hτ t]⟩
  by_contra hne
  by_cases ht : t ≤ τ 0
  · have hu₀ := halfLineLatencyInv_of_le_zero τ ht
    have hconj := halfLineAntiderivConj_of_le_zero_val hτ.continuousOn hτ.monotoneOn ht
    have htan := halfLineAntideriv_add_mul_sub_lt hτ.continuousOn hτ.strictMonoOn le_rfl hu
      fun h ↦ hne (by linarith)
    rw [halfLineAntideriv_zero, zero_add, sub_zero] at htan
    linarith [mul_le_mul_of_nonneg_left ht hu]
  · have htan := halfLineAntideriv_add_mul_sub_lt hτ.continuousOn hτ.strictMonoOn
      (halfLineLatencyInv_nonneg hτ t) hu (Ne.symm hne)
    rw [apply_halfLineLatencyInv_eq hτ (not_le.mp ht).le] at htan
    linarith [halfLineAntiderivConj_eq_mul_sub hτ t]

/-- Supporting line inequality for the conjugate under coercivity. -/
theorem halfLineAntiderivConj_add_mul_sub_le (t t' : ℝ) :
    halfLineAntiderivConj τ t + halfLineLatencyInv τ t * (t' - t) ≤
      halfLineAntiderivConj τ t' := by
  have ht' : t' ∈ halfLineAntiderivConjDom τ := by rw [halfLineAntiderivConjDom_eq_univ hτ]; trivial
  linarith [mul_le_halfLineAntideriv_add_conj (halfLineLatencyInv_nonneg hτ t) ht',
    halfLineAntiderivConj_eq_mul_sub hτ t]

/-- Differentiability of the conjugate: `halfLineAntiderivConj τ` is everywhere differentiable
with derivative `halfLineLatencyInv τ t`. -/
theorem hasDerivAt_halfLineAntiderivConj (t : ℝ) :
    HasDerivAt (halfLineAntiderivConj τ) (halfLineLatencyInv τ t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hcont : ContinuousAt (halfLineLatencyInv τ) t :=
    (continuous_halfLineLatencyInv hτ).continuousAt
  have hev : ∀ᶠ t' in 𝓝 t, |halfLineLatencyInv τ t' - halfLineLatencyInv τ t| ≤ c := by
    filter_upwards [hcont.eventually (Metric.ball_mem_nhds _ hc)] with t' ht'
    exact (by simpa [Metric.mem_ball, Real.dist_eq] using ht' :
      |halfLineLatencyInv τ t' - halfLineLatencyInv τ t| < c).le
  filter_upwards [hev] with t' ht'
  have h1 := halfLineAntiderivConj_add_mul_sub_le hτ t t'
  have h2 := halfLineAntiderivConj_add_mul_sub_le hτ t' t
  set r := halfLineAntiderivConj τ t' - halfLineAntiderivConj τ t -
    (t' - t) * halfLineLatencyInv τ t
  have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
  have habs_r : |r| ≤ |halfLineLatencyInv τ t' - halfLineLatencyInv τ t| * |t' - t| := by
    rw [abs_of_nonneg hr_nonneg, ← abs_mul]
    exact le_trans (by dsimp [r]; linarith) (le_abs_self _)
  simp only [Real.norm_eq_abs, smul_eq_mul]
  exact le_trans habs_r (mul_le_mul_of_nonneg_right ht' (abs_nonneg _))

/-- For a coercive latency, `halfLineAntiderivConj τ` is globally continuous on `ℝ`. -/
theorem continuous_halfLineAntiderivConj : Continuous (halfLineAntiderivConj τ) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_halfLineAntiderivConj hτ t).continuousAt

/-- For a coercive latency, `halfLineAntiderivConj τ` is globally convex on `ℝ`. -/
theorem convexOn_univ_halfLineAntiderivConj : ConvexOn ℝ univ (halfLineAntiderivConj τ) := by
  rw [← halfLineAntiderivConjDom_eq_univ hτ]; exact convexOn_halfLineAntiderivConj τ

/-- For a coercive latency, `halfLineLatencyInv τ t` belongs to `TauCeti.subdifferential` of
`s ↦ (halfLineAntiderivConj τ s : EReal)` at `t`. -/
theorem halfLineLatencyInv_mem_subdifferential (t : ℝ) :
    halfLineLatencyInv τ t ∈
      subdifferential (innerₗ ℝ) (fun s ↦ (halfLineAntiderivConj τ s : EReal)) t := by
  rw [mem_subdifferential_coe_iff]
  intro t'; rw [inner_real_eq_mul]; linarith [halfLineAntiderivConj_add_mul_sub_le hτ t t']

/-- Singleton subdifferential characterization for a coercive latency: the exact subdifferential
of `s ↦ (halfLineAntiderivConj τ s : EReal)` at `t` consists solely of `halfLineLatencyInv τ t`. -/
theorem mem_subdifferential_halfLineAntiderivConj_iff (t g : ℝ) :
    g ∈ subdifferential (innerₗ ℝ) (fun s ↦ (halfLineAntiderivConj τ s : EReal)) t ↔
      g = halfLineLatencyInv τ t := by
  refine ⟨fun hg ↦ ?_, by rintro rfl; exact halfLineLatencyInv_mem_subdifferential hτ t⟩
  rw [mem_subdifferential_coe_iff] at hg
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_halfLineAntiderivConj hτ t)
  have hle_right : g ≤ halfLineLatencyInv τ t := by
    refine ge_of_tendsto
      (hslope.mono_left (nhdsWithin_mono t fun _ hx ↦ ne_of_gt (mem_Ioi.mp hx))) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hsub := hg x; rw [inner_real_eq_mul] at hsub
    rw [slope_def_field]; exact (le_div_iff₀ (sub_pos.mpr hx)).mpr (by linarith)
  have hle_left : halfLineLatencyInv τ t ≤ g := by
    refine le_of_tendsto
      (hslope.mono_left (nhdsWithin_mono t fun _ hx ↦ ne_of_lt (mem_Iio.mp hx))) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hsub := hg x; rw [inner_real_eq_mul] at hsub
    rw [slope_def_field]; exact (div_le_iff_of_neg (sub_neg.mpr hx)).mpr (by linarith)
  exact le_antisymm hle_right hle_left

end Coercive
end CoerciveInverse

/-! ### Elastic BPR and shifted-power latencies and the `μ → 0⁺` limit -/

section ParametricLatencies

private lemma tendsto_rpow_one_div_atTop {b : ℝ} (hb : 1 < b) :
    Tendsto (fun μ : ℝ ↦ b ^ (1 / μ)) (𝓝[>] 0) atTop := by
  simpa [Function.comp_def, one_div] using
    (tendsto_rpow_atTop_of_base_gt_one b hb).comp tendsto_inv_nhdsGT_zero

/-- Standard elastic Bureau of Public Roads (BPR) latency function
`u ↦ tBar * (1 + κ * (u / fBar) ^ (1 / μ))`. -/
def elasticBprLatency (tBar fBar κ μ u : ℝ) : ℝ :=
  tBar * (1 + κ * (u / fBar) ^ (1 / μ))

theorem elasticBprLatency_def (tBar fBar κ μ u : ℝ) :
    elasticBprLatency tBar fBar κ μ u = tBar * (1 + κ * (u / fBar) ^ (1 / μ)) := rfl

@[simp, grind =]
theorem elasticBprLatency_zero (tBar fBar κ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    elasticBprLatency tBar fBar κ μ 0 = tBar := by
  rw [elasticBprLatency_def, zero_div, Real.zero_rpow (one_div_ne_zero hμ)]; ring

/-- At `μ = 1 / 4`, `elasticBprLatency` equals `Optimization.bprLatency`. -/
theorem elasticBprLatency_one_div_four_eq_bprLatency (tBar fBar κ u : ℝ) :
    elasticBprLatency tBar fBar κ (1 / 4) u = Optimization.bprLatency tBar κ fBar u := by
  rw [elasticBprLatency_def, Optimization.bprLatency_def]
  have hexp : (1 : ℝ) / (1 / 4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

/-- For positive parameters `tBar, fBar, κ, μ > 0`, `elasticBprLatency tBar fBar κ μ` is
coercive. -/
theorem isHalfLineCoerciveLatency_elasticBprLatency {tBar fBar κ μ : ℝ}
    (ht : 0 < tBar) (hf : 0 < fBar) (hκ : 0 < κ) (hμ : 0 < μ) :
    IsHalfLineCoerciveLatency (elasticBprLatency tBar fBar κ μ) := by
  have hp : 0 < 1 / μ := one_div_pos.mpr hμ
  refine ⟨?_, fun u₁ hu₁ u₂ _ hlt ↦ ?_, ?_⟩
  · exact (continuous_const.mul (continuous_const.add
      (continuous_const.mul ((Real.continuous_rpow_const hp.le).comp
        (continuous_id.div_const fBar))))).continuousOn
  · rw [elasticBprLatency_def, elasticBprLatency_def]
    have hrpow := Real.rpow_lt_rpow (div_nonneg hu₁ hf.le) (div_lt_div_of_pos_right hlt hf) hp
    exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_left hrpow hκ) 1) ht
  · have hrpow := (tendsto_rpow_atTop hp).comp (Tendsto.atTop_div_const hf tendsto_id)
    exact Tendsto.const_mul_atTop ht
      (tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop hκ hrpow))

/-- Closed-form right-inverse of `elasticBprLatency` for `tBar ≤ t` and positive parameters. -/
theorem halfLineLatencyInv_elasticBprLatency {tBar fBar κ μ t : ℝ}
    (htBar : 0 < tBar) (hf : 0 < fBar) (hκ : 0 < κ) (hμ : 0 < μ) (ht : tBar ≤ t) :
    halfLineLatencyInv (elasticBprLatency tBar fBar κ μ) t =
      fBar * ((t / tBar - 1) / κ) ^ μ := by
  rw [halfLineLatencyInv_eq_iff (isHalfLineCoerciveLatency_elasticBprLatency htBar hf hκ hμ)]
  have hbase : 0 ≤ (t / tBar - 1) / κ :=
    div_nonneg (sub_nonneg.mpr ((one_le_div htBar).mpr ht)) hκ.le
  refine Or.inr ⟨mul_nonneg hf.le (Real.rpow_nonneg hbase μ), ?_⟩
  rw [elasticBprLatency_def, mul_div_cancel_left₀ _ hf.ne', ← Real.rpow_mul hbase,
    mul_one_div_cancel hμ.ne', Real.rpow_one, mul_div_cancel₀ _ hκ.ne']
  field_simp [htBar.ne']; ring

/-- **Nesterov--de Palma sub-capacity limit (`μ → 0⁺`)**: for `0 ≤ u < fBar`, the elastic BPR
latency converges to `tBar` as `μ → 0⁺`. -/
theorem tendsto_elasticBprLatency_zero_of_lt (tBar κ : ℝ) {fBar u : ℝ}
    (hf : 0 < fBar) (hu : 0 ≤ u) (huf : u < fBar) :
    Tendsto (fun μ ↦ elasticBprLatency tBar fBar κ μ u) (𝓝[>] 0) (𝓝 tBar) := by
  have hbase : Tendsto (fun μ : ℝ ↦ (u / fBar) ^ (1 / μ)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def, one_div] using (tendsto_rpow_atTop_of_base_lt_one (u / fBar)
      (lt_of_lt_of_le (by norm_num) (div_nonneg hu hf.le)) ((div_lt_one hf).mpr huf)).comp
      tendsto_inv_nhdsGT_zero
  simpa [elasticBprLatency_def] using
    (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hbase)) :
      Tendsto (fun μ : ℝ ↦ tBar * (1 + κ * (u / fBar) ^ (1 / μ))) (𝓝[>] 0)
        (𝓝 (tBar * (1 + κ * 0))))

/-- At capacity `u = fBar` (`fBar ≠ 0`), elastic BPR latency equals `tBar * (1 + κ)` for all `μ`. -/
theorem elasticBprLatency_self_cap (tBar κ μ : ℝ) {fBar : ℝ} (hf : fBar ≠ 0) :
    elasticBprLatency tBar fBar κ μ fBar = tBar * (1 + κ) := by
  rw [elasticBprLatency_def, div_self hf, Real.one_rpow, mul_one]

/-- **Nesterov--de Palma super-capacity blow-up (`μ → 0⁺`)**: for `fBar < u` and positive
`tBar, fBar, κ`, elastic BPR latency diverges to `+∞` as `μ → 0⁺`. -/
theorem tendsto_elasticBprLatency_atTop_of_gt {tBar fBar κ u : ℝ}
    (ht : 0 < tBar) (hf : 0 < fBar) (hκ : 0 < κ) (huf : fBar < u) :
    Tendsto (fun μ ↦ elasticBprLatency tBar fBar κ μ u) (𝓝[>] 0) atTop :=
  Tendsto.const_mul_atTop ht (tendsto_atTop_add_const_left _ 1
    (Tendsto.const_mul_atTop hκ (tendsto_rpow_one_div_atTop ((one_lt_div hf).mpr huf))))

/-- Shifted-power congestion latency `u ↦ tBar * (1 + κ * (u / fBar)) ^ (1 / μ)`. -/
def shiftedPowerLatency (tBar fBar κ μ u : ℝ) : ℝ :=
  tBar * (1 + κ * (u / fBar)) ^ (1 / μ)

theorem shiftedPowerLatency_def (tBar fBar κ μ u : ℝ) :
    shiftedPowerLatency tBar fBar κ μ u = tBar * (1 + κ * (u / fBar)) ^ (1 / μ) := rfl

@[simp, grind =]
theorem shiftedPowerLatency_zero (tBar fBar κ μ : ℝ) :
    shiftedPowerLatency tBar fBar κ μ 0 = tBar := by
  rw [shiftedPowerLatency_def, zero_div, mul_zero, add_zero, Real.one_rpow, mul_one]

/-- At `μ = 1 / 4`, `shiftedPowerLatency` equals `tBar * (1 + κ * (u / fBar)) ^ 4`. -/
theorem shiftedPowerLatency_one_div_four (tBar fBar κ u : ℝ) :
    shiftedPowerLatency tBar fBar κ (1 / 4) u = tBar * (1 + κ * (u / fBar)) ^ 4 := by
  rw [shiftedPowerLatency_def]
  have hexp : (1 : ℝ) / (1 / 4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_natCast]

/-- For positive parameters `tBar, fBar, κ, μ > 0`, `shiftedPowerLatency` is coercive. -/
theorem isHalfLineCoerciveLatency_shiftedPowerLatency {tBar fBar κ μ : ℝ}
    (ht : 0 < tBar) (hf : 0 < fBar) (hκ : 0 < κ) (hμ : 0 < μ) :
    IsHalfLineCoerciveLatency (shiftedPowerLatency tBar fBar κ μ) := by
  have hp : 0 < 1 / μ := one_div_pos.mpr hμ
  refine ⟨?_, fun u₁ hu₁ u₂ _ hlt ↦ ?_, ?_⟩
  · exact (continuous_const.mul ((Real.continuous_rpow_const hp.le).comp
      (continuous_const.add (continuous_const.mul (continuous_id.div_const fBar))))).continuousOn
  · rw [shiftedPowerLatency_def, shiftedPowerLatency_def]
    have hnonneg : 0 ≤ 1 + κ * (u₁ / fBar) :=
      add_nonneg zero_le_one (mul_nonneg hκ.le (div_nonneg hu₁ hf.le))
    have hbase := add_lt_add_right (mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hlt hf) hκ) 1
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hnonneg hbase hp) ht
  · have hadd := tendsto_atTop_add_const_left atTop 1
      (Tendsto.const_mul_atTop hκ (Tendsto.atTop_div_const hf tendsto_id))
    exact Tendsto.const_mul_atTop ht ((tendsto_rpow_atTop hp).comp hadd)

/-- Closed-form right-inverse of `shiftedPowerLatency` for `tBar ≤ t` and positive parameters. -/
theorem halfLineLatencyInv_shiftedPowerLatency {tBar fBar κ μ t : ℝ}
    (htBar : 0 < tBar) (hf : 0 < fBar) (hκ : 0 < κ) (hμ : 0 < μ) (ht : tBar ≤ t) :
    halfLineLatencyInv (shiftedPowerLatency tBar fBar κ μ) t =
      fBar * ((t / tBar) ^ μ - 1) / κ := by
  rw [halfLineLatencyInv_eq_iff (isHalfLineCoerciveLatency_shiftedPowerLatency htBar hf hκ hμ)]
  have hge1 : 1 ≤ t / tBar := (one_le_div htBar).mpr ht
  refine Or.inr ⟨div_nonneg (mul_nonneg hf.le (sub_nonneg.mpr (Real.one_le_rpow hge1 hμ.le))) hκ.le,
    ?_⟩
  rw [shiftedPowerLatency_def]
  have hsimp : 1 + κ * (fBar * ((t / tBar) ^ μ - 1) / κ / fBar) = (t / tBar) ^ μ := by
    field_simp [hκ.ne', hf.ne']; ring
  rw [hsimp, ← Real.rpow_mul (by linarith), mul_one_div_cancel hμ.ne', Real.rpow_one,
    mul_div_cancel₀ _ htBar.ne']

/-- **Contrast with elastic BPR as `μ → 0⁺`**: for *every* `0 < u` (even strictly below capacity
`u < fBar`), `shiftedPowerLatency tBar fBar κ μ u` diverges to `+∞` as `μ → 0⁺`. -/
theorem tendsto_shiftedPowerLatency_atTop_of_pos {tBar fBar κ u : ℝ}
    (ht : 0 < tBar) (hf : 0 < fBar) (hκ : 0 < κ) (hu : 0 < u) :
    Tendsto (fun μ ↦ shiftedPowerLatency tBar fBar κ μ u) (𝓝[>] 0) atTop :=
  Tendsto.const_mul_atTop ht
    (tendsto_rpow_one_div_atTop (lt_add_of_pos_right 1 (mul_pos hκ (div_pos hu hf))))

end ParametricLatencies

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: `u ↦ 1 + u` is a coercive half-line latency. -/
theorem isHalfLineCoerciveLatency_affine_one :
    IsHalfLineCoerciveLatency (fun u : ℝ ↦ 1 + u) :=
  ⟨(continuous_const.add continuous_id).continuousOn, fun _ _ _ _ h ↦ by linarith,
    tendsto_atTop_add_const_left atTop 1 tendsto_id⟩

/-- Exact antiderivative of the positive witness `u ↦ 1 + u`. -/
theorem halfLineAntideriv_affine_one (u : ℝ) :
    halfLineAntideriv (fun z : ℝ ↦ 1 + z) u = u + u ^ 2 / 2 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun z : ℝ ↦ z + (1 / 2 : ℝ) * (z * z)) (1 + x) x := by
    intro x _
    have h1 := (hasDerivAt_id' x).fun_add
      (((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).const_mul (1 / 2 : ℝ))
    convert h1 using 1
    ring
  rw [halfLineAntideriv_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.add continuous_id).intervalIntegrable _ _)]
  ring

/-- Exact clamped right-inverse of the positive witness `u ↦ 1 + u`. -/
theorem halfLineLatencyInv_affine_one (t : ℝ) :
    halfLineLatencyInv (fun u : ℝ ↦ 1 + u) t = max (t - 1) 0 := by
  rw [halfLineLatencyInv_eq_iff isHalfLineCoerciveLatency_affine_one]
  by_cases ht : t ≤ 1
  · exact Or.inl ⟨max_eq_right (sub_nonpos.mpr ht), by linarith⟩
  · have hgt : 1 < t := not_le.mp ht
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]; exact Or.inr ⟨by linarith, by ring⟩

/-- Exact conjugate of the positive witness `u ↦ 1 + u`. -/
theorem halfLineAntiderivConj_affine_one (t : ℝ) :
    halfLineAntiderivConj (fun u : ℝ ↦ 1 + u) t = (max (t - 1) 0) ^ 2 / 2 := by
  rw [halfLineAntiderivConj_eq_mul_sub isHalfLineCoerciveLatency_affine_one,
    halfLineLatencyInv_affine_one, halfLineAntideriv_affine_one]
  by_cases ht : t ≤ 1
  · rw [max_eq_right (sub_nonpos.mpr ht)]; ring
  · rw [max_eq_left (sub_nonneg.mpr (not_le.mp ht).le)]; ring

/-- Negative witness: the constant latency `u ↦ 1` is not coercive. -/
theorem not_isHalfLineCoerciveLatency_const_one :
    ¬ IsHalfLineCoerciveLatency (fun _ : ℝ ↦ (1 : ℝ)) := fun h ↦
  lt_irrefl (1 : ℝ) (h.strictMonoOn le_rfl zero_le_one zero_lt_one)

/-- Sharpness witness: for `u ↦ 1`, slope `2` fails to lie in `halfLineAntiderivConjDom`. -/
theorem two_notMem_halfLineAntiderivConjDom_const_one :
    (2 : ℝ) ∉ halfLineAntiderivConjDom (fun _ : ℝ ↦ (1 : ℝ)) := by
  rintro ⟨M, hM⟩
  set u : ℝ := max (M + 1) 0
  have hle : u * 2 - halfLineAntideriv (fun _ : ℝ ↦ (1 : ℝ)) u ≤ M := hM ⟨u, le_max_right _ _, rfl⟩
  have hint : halfLineAntideriv (fun _ : ℝ ↦ (1 : ℝ)) u = u := by simp [halfLineAntideriv_def]
  rw [hint] at hle; linarith [le_max_left (M + 1) (0 : ℝ)]

/-- Sharpness witness in the extended-real conjugate: for `u ↦ 1`, the conjugate equals `⊤` at
slope `2`. -/
theorem fenchelConjugate_halfLineAntiderivExt_const_one_two :
    fenchelConjugate (innerₗ ℝ) (halfLineAntiderivExt (fun _ : ℝ ↦ (1 : ℝ))) 2 = ⊤ := by
  by_contra hne
  exact two_notMem_halfLineAntiderivConjDom_const_one
    ((fenchelConjugate_halfLineAntiderivExt_ne_top_iff _ 2).mp hne)

end Witnesses

end TauCeti
