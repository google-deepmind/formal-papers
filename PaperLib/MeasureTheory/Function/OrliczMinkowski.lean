module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Generalized Minkowski Integral Inequality and Extended Luxemburg Seminorms

This module develops extended Young functions `extendYoung Φ : ℝ≥0∞ → ℝ≥0∞`, submultiplicativity,
invertible Young functions with their generalized inverses `youngInvENN`, the `ℝ≥0∞`-valued
Luxemburg seminorm `eLuxemburgNormENN`, Fatou's lemma and section measurability for Luxemburg
seminorms, Jensen's inequality for extended Young functions on probability spaces, and the sharp
constant-one generalized Minkowski integral inequality for both Lebesgue and Bochner integrals.

## Main declarations

* `MeasureTheory.extendYoung`, `MeasureTheory.IsSubmultiplicativeYoung`,
  `MeasureTheory.IsInvertibleYoung`, `MeasureTheory.youngInvENN`,
  `MeasureTheory.eLuxemburgNormENN`.
* `MeasureTheory.IsYoungFunction.monotone_extendYoung`,
  `MeasureTheory.IsYoungFunction.measurable_extendYoung`,
  `MeasureTheory.IsYoungFunction.extendYoung_mul_le`,
  `MeasureTheory.IsYoungFunction.extendYoung_convex_le`,
  `MeasureTheory.IsYoungFunction.continuousWithinAt_extendYoung_Iic`.
* `MeasureTheory.IsSubmultiplicativeYoung.extendYoung_mul_le`,
  `MeasureTheory.isSubmultiplicativeYoung_powerYoung`,
  `MeasureTheory.IsYoungFunction.one_le_apply_one_of_isSubmultiplicative`,
  `MeasureTheory.not_isSubmultiplicativeYoung_half_powerYoung_two`.
* `MeasureTheory.IsInvertibleYoung.strictMono`, `MeasureTheory.IsInvertibleYoung.continuous`,
  `MeasureTheory.IsInvertibleYoung.exists_apply_eq`,
  `MeasureTheory.isInvertibleYoung_powerYoung`, `MeasureTheory.isInvertibleYoung_expYoung`,
  `MeasureTheory.not_isInvertibleYoung_barrierYoung`.
* `MeasureTheory.IsInvertibleYoung.extendYoung_youngInvENN`,
  `MeasureTheory.IsInvertibleYoung.youngInvENN_extendYoung`,
  `MeasureTheory.IsInvertibleYoung.le_youngInvENN_iff`,
  `MeasureTheory.IsInvertibleYoung.youngInvENN_le_iff`,
  `MeasureTheory.youngInvENN_powerYoung`,
  `MeasureTheory.IsInvertibleYoung.youngInvENN_sq_le_youngInvENN_sq_arg`.
* `MeasureTheory.eLuxemburgNormENN_enorm_eq`, `MeasureTheory.eLuxemburgNormENN_le_coe_iff`,
  `MeasureTheory.lintegral_div_eLuxemburgNormENN_le_one`,
  `MeasureTheory.eLuxemburgNormENN_eq_zero_iff`, `MeasureTheory.eLuxemburgNormENN_const_mul`,
  `MeasureTheory.eLuxemburgNormENN_add_le`, `MeasureTheory.eLuxemburgNormENN_powerYoung`,
  `MeasureTheory.eLuxemburgNormENN_const_one`, `MeasureTheory.eLuxemburgNorm_const_one`,
  `MeasureTheory.eLuxemburgNorm_indicator_const_one`,
  `MeasureTheory.eLuxemburgNormENN_liminf_le`,
  `MeasureTheory.eLuxemburgNorm_le_liminf_of_tendsto_ae`,
  `MeasureTheory.aemeasurable_eLuxemburgNormENN_prod_left`,
  `MeasureTheory.aemeasurable_eLuxemburgNorm_prod_left`.
* `MeasureTheory.IsYoungFunction.extendYoung_lintegral_le`,
  `MeasureTheory.eLuxemburgNormENN_lintegral_le`,
  `MeasureTheory.eLuxemburgNorm_integral_le`,
  `MeasureTheory.eLuxemburgNorm_integral_le_two_mul`.

## References

* Lucas Yong, *Weighted Orlicz-Poincaré inequalities in product spaces*, arXiv:2409.19102 (2025)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section ExtendedYoung

/-- Extension of a profile `Φ : ℝ≥0 → ℝ≥0∞` to `ℝ≥0∞` sending `∞` to `∞`. -/
def extendYoung (Φ : ℝ≥0 → ℝ≥0∞) (x : ℝ≥0∞) : ℝ≥0∞ :=
  match x with
  | ⊤ => ⊤
  | (r : ℝ≥0) => Φ r

/-- Definitional unfolding of `MeasureTheory.extendYoung`. -/
theorem extendYoung_def (Φ : ℝ≥0 → ℝ≥0∞) (x : ℝ≥0∞) :
    extendYoung Φ x = match x with | ⊤ => ⊤ | (r : ℝ≥0) => Φ r := (rfl)

@[simp, grind =]
theorem extendYoung_coe (Φ : ℝ≥0 → ℝ≥0∞) (r : ℝ≥0) : extendYoung Φ (r : ℝ≥0∞) = Φ r := (rfl)

@[simp, grind =]
theorem extendYoung_top (Φ : ℝ≥0 → ℝ≥0∞) : extendYoung Φ ⊤ = ⊤ := (rfl)

/-- If `Φ 0 = 0`, then `extendYoung Φ 0 = 0`. -/
theorem extendYoung_zero {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Φ 0 = 0) : extendYoung Φ 0 = 0 := by
  simpa only [← ENNReal.coe_zero, extendYoung_coe] using hΦ

/-- The extension `extendYoung Φ` of a Young function `Φ` is monotone on `ℝ≥0∞`. -/
theorem IsYoungFunction.monotone_extendYoung {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    Monotone (extendYoung Φ) := by
  intro x y hxy
  cases x with
  | top => simp [top_unique hxy]
  | coe a =>
    cases y with
    | top => simp
    | coe b => exact hΦ.monotone (ENNReal.coe_le_coe.1 hxy)

/-- The extension `extendYoung Φ` of a Young function `Φ` is Borel measurable on `ℝ≥0∞`. -/
@[fun_prop]
theorem IsYoungFunction.measurable_extendYoung {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    Measurable (extendYoung Φ) :=
  hΦ.monotone_extendYoung.measurable

/-- Star-shaped scaling for `extendYoung Φ` on `ℝ≥0∞`:
`extendYoung Φ (θ * x) ≤ θ * extendYoung Φ x` for `θ : ℝ≥0` with `θ ≤ 1`. -/
theorem IsYoungFunction.extendYoung_mul_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {θ : ℝ≥0} (hθ : θ ≤ 1) (x : ℝ≥0∞) :
    extendYoung Φ ((θ : ℝ≥0∞) * x) ≤ (θ : ℝ≥0∞) * extendYoung Φ x := by
  cases x with
  | top =>
    rcases eq_or_ne θ 0 with rfl | hθ0
    · simp [extendYoung_zero hΦ.map_zero]
    · rw [ENNReal.mul_top (ENNReal.coe_ne_zero.2 hθ0), extendYoung_top,
        ENNReal.mul_top (ENNReal.coe_ne_zero.2 hθ0)]
  | coe r =>
    rw [← ENNReal.coe_mul, extendYoung_coe, extendYoung_coe]
    exact hΦ.map_mul_le hθ r

/-- Convexity of `extendYoung Φ` on `ℝ≥0∞`. -/
theorem IsYoungFunction.extendYoung_convex_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {a b : ℝ≥0∞} {t₁ t₂ : ℝ≥0} (ht : t₁ + t₂ = 1) :
    extendYoung Φ ((t₁ : ℝ≥0∞) * a + (t₂ : ℝ≥0∞) * b) ≤
      (t₁ : ℝ≥0∞) * extendYoung Φ a + (t₂ : ℝ≥0∞) * extendYoung Φ b := by
  cases a with
  | top =>
    rcases eq_or_ne t₁ 0 with rfl | ht₁
    · rw [zero_add] at ht; subst ht; simp
    · rw [extendYoung_top, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ht₁), top_add]
      exact le_top
  | coe r₁ =>
    cases b with
    | top =>
      rcases eq_or_ne t₂ 0 with rfl | ht₂
      · rw [add_zero] at ht; subst ht; simp
      · have htop : (t₂ : ℝ≥0∞) * extendYoung Φ ⊤ = ⊤ := by
          rw [extendYoung_top, ENNReal.mul_top (ENNReal.coe_ne_zero.2 ht₂)]
        rw [htop, add_top]; exact le_top
    | coe r₂ =>
      rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
        extendYoung_coe, extendYoung_coe, extendYoung_coe]
      exact hΦ.convex_le ht

/-- Left-continuity of `extendYoung Φ` at every `x : ℝ≥0∞`. -/
theorem IsYoungFunction.continuousWithinAt_extendYoung_Iic {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (x : ℝ≥0∞) :
    ContinuousWithinAt (extendYoung Φ) (Iic x) x := by
  cases x with
  | top =>
    rw [Iic_top, continuousWithinAt_univ]
    refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun M ↦ ?_
    obtain ⟨R, hR⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.tendsto_atTop M)
    filter_upwards [Ioi_mem_nhds (ENNReal.coe_lt_top (r := R))] with y hy
    cases y with
    | top => simp [ENNReal.coe_lt_top]
    | coe r => rw [extendYoung_coe]; exact hR r (ENNReal.coe_lt_coe.1 hy).le
  | coe r =>
    have hcont_toNN : ContinuousWithinAt ENNReal.toNNReal (Iic (r : ℝ≥0∞)) (r : ℝ≥0∞) :=
      (ENNReal.continuousOn_toNNReal.mono fun _ hy ↦
        (hy.trans_lt ENNReal.coe_lt_top).ne) _ (mem_Iic.2 le_rfl)
    have hmaps : MapsTo ENNReal.toNNReal (Iic (r : ℝ≥0∞)) (Iic r) := fun y hy ↦ by
      lift y to ℝ≥0 using (hy.trans_lt ENNReal.coe_lt_top).ne with s
      simpa using ENNReal.coe_le_coe.1 hy
    have hcomp : ContinuousWithinAt (fun y : ℝ≥0∞ ↦ Φ y.toNNReal) (Iic (r : ℝ≥0∞)) (r : ℝ≥0∞) :=
      (hΦ.continuousWithinAt_Iic r).comp hcont_toNN hmaps
    refine hcomp.congr (fun y hy ↦ ?_) (by simp)
    lift y to ℝ≥0 using (hy.trans_lt ENNReal.coe_lt_top).ne with s
    simp

/-- A profile `Φ : ℝ≥0 → ℝ≥0∞` is *submultiplicative* if `Φ (s * t) ≤ Φ s * Φ t` for all
`s t : ℝ≥0`. -/
def IsSubmultiplicativeYoung (Φ : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∀ s t : ℝ≥0, Φ (s * t) ≤ Φ s * Φ t

@[simp, grind =]
theorem isSubmultiplicativeYoung_iff {Φ : ℝ≥0 → ℝ≥0∞} :
    IsSubmultiplicativeYoung Φ ↔ ∀ s t : ℝ≥0, Φ (s * t) ≤ Φ s * Φ t := Iff.rfl

/-- Extended submultiplicativity on `ℝ≥0∞` for a submultiplicative Young function. -/
theorem IsSubmultiplicativeYoung.extendYoung_mul_le {Φ : ℝ≥0 → ℝ≥0∞}
    (hsub : IsSubmultiplicativeYoung Φ) (hΦ0 : Φ 0 = 0) (hΦpos : ∀ t : ℝ≥0, 0 < t → 0 < Φ t)
    (x y : ℝ≥0∞) :
    extendYoung Φ (x * y) ≤ extendYoung Φ x * extendYoung Φ y := by
  cases x with
  | top =>
    cases y with
    | top => simp
    | coe s =>
      rcases eq_or_ne s 0 with rfl | hs
      · simp [extendYoung_zero hΦ0]
      · rw [extendYoung_top, extendYoung_coe,
          ENNReal.top_mul (ENNReal.coe_ne_zero.2 hs), extendYoung_top,
          ENNReal.top_mul (hΦpos s (pos_iff_ne_zero.2 hs)).ne']
  | coe r =>
    cases y with
    | top =>
      rcases eq_or_ne r 0 with rfl | hr
      · simp [extendYoung_zero hΦ0]
      · rw [extendYoung_coe, extendYoung_top,
          ENNReal.mul_top (ENNReal.coe_ne_zero.2 hr), extendYoung_top,
          ENNReal.mul_top (hΦpos r (pos_iff_ne_zero.2 hr)).ne']
    | coe s =>
      rw [← ENNReal.coe_mul, extendYoung_coe, extendYoung_coe, extendYoung_coe]
      exact hsub r s

/-- Every power profile `powerYoung p` with `0 ≤ p` is submultiplicative. -/
theorem isSubmultiplicativeYoung_powerYoung {p : ℝ} (hp : 0 ≤ p) :
    IsSubmultiplicativeYoung (powerYoung p) := fun s t ↦ by
  rw [powerYoung_apply, powerYoung_apply, powerYoung_apply, ENNReal.coe_mul,
    ENNReal.mul_rpow_of_nonneg _ _ hp]

/-- If a Young function `Φ` is submultiplicative and `0 < Φ 1 < ∞`, then `1 ≤ Φ 1`. -/
theorem IsYoungFunction.one_le_apply_one_of_isSubmultiplicative {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (hsub : IsSubmultiplicativeYoung Φ)
    (hpos : 0 < Φ 1) (hlt : Φ 1 < ∞) : 1 ≤ Φ 1 := by
  have hpos' : 0 < Φ 1 := hΦ.map_zero ▸ hpos
  have h2 : Φ 1 * 1 ≤ Φ 1 * Φ 1 := by simpa using hsub 1 1
  exact (ENNReal.mul_le_mul_iff_right hpos'.ne' hlt.ne).1 h2

/-- Negative witness: `t ↦ (1 / 2) * t ^ 2` is not submultiplicative (fails at `s = t = 1`). -/
theorem not_isSubmultiplicativeYoung_half_powerYoung_two :
    ¬ IsSubmultiplicativeYoung (fun t : ℝ≥0 ↦ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * powerYoung 2 t) := by
  intro hsub
  have h1 := hsub 1 1
  simp only [mul_one, powerYoung_apply, ENNReal.coe_one, ENNReal.one_rpow] at h1
  have h2 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ ((1 / 2 * (1 / 2) : ℝ≥0) : ℝ≥0∞) := by
    simpa [ENNReal.coe_mul] using h1
  have h3 : (1 / 2 : ℝ≥0) ≤ 1 / 2 * (1 / 2) := ENNReal.coe_le_coe.1 h2
  have h4 : (1 / 2 : ℝ) ≤ 1 / 2 * (1 / 2) := by exact_mod_cast h3
  norm_num at h4

/-- A profile `Φ : ℝ≥0 → ℝ≥0∞` is an *invertible Young function* if it is a finite-valued
Young function that is strictly positive on `(0, ∞)`. -/
def IsInvertibleYoung (Φ : ℝ≥0 → ℝ≥0∞) : Prop :=
  IsYoungFunction Φ ∧ (∀ t : ℝ≥0, Φ t < ∞) ∧ (∀ t : ℝ≥0, 0 < t → 0 < Φ t)

@[simp, grind =]
theorem isInvertibleYoung_iff {Φ : ℝ≥0 → ℝ≥0∞} :
    IsInvertibleYoung Φ ↔
      IsYoungFunction Φ ∧ (∀ t : ℝ≥0, Φ t < ∞) ∧ (∀ t : ℝ≥0, 0 < t → 0 < Φ t) := Iff.rfl

/-- Every invertible Young function is a Young function. -/
theorem IsInvertibleYoung.isYoungFunction {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) :
    IsYoungFunction Φ := hΦ.1

/-- Every invertible Young function takes finite values on `ℝ≥0`. -/
theorem IsInvertibleYoung.lt_top {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) (t : ℝ≥0) :
    Φ t < ∞ := hΦ.2.1 t

/-- Every invertible Young function is strictly positive on `(0, ∞)`. -/
theorem IsInvertibleYoung.pos_of_pos {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {t : ℝ≥0} (ht : 0 < t) : 0 < Φ t := hΦ.2.2 t ht

/-- Every invertible Young function is strictly increasing on `ℝ≥0`. -/
theorem IsInvertibleYoung.strictMono {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) :
    StrictMono Φ := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | _
  · rw [hΦ.isYoungFunction.map_zero]; exact hΦ.pos_of_pos hab
  · have hb0 : 0 < b := lt_of_le_of_lt zero_le hab
    have hθ : a / b < 1 := (div_lt_one hb0).2 hab
    have hscale : Φ a ≤ ((a / b : ℝ≥0) : ℝ≥0∞) * Φ b := by
      simpa [div_mul_cancel₀ a hb0.ne'] using hΦ.isYoungFunction.map_mul_le hθ.le b
    refine hscale.trans_lt ?_
    simpa [one_mul] using
      (ENNReal.mul_lt_mul_iff_left (hΦ.pos_of_pos hb0).ne' (hΦ.lt_top b).ne).2
        (ENNReal.coe_lt_one_iff.2 hθ)

/-- Every finite-valued Young function has continuous real part on `ℝ≥0`. -/
private lemma continuous_toReal_of_isYoungFunction_lt_top {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (hfin : ∀ t : ℝ≥0, Φ t < ∞) :
    Continuous (fun t : ℝ≥0 ↦ (Φ t).toReal) := by
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ (Φ x.toNNReal).toReal) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set x' : ℝ≥0 := ⟨x, hx⟩; set y' : ℝ≥0 := ⟨y, hy⟩
    set a' : ℝ≥0 := ⟨a, ha⟩; set b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq (by rw [NNReal.coe_add, NNReal.coe_one]; exact hab)
    have hle := hΦ.convex_le (a := x') (b := y') hab'
    have htoReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin x').ne,
        ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin y').ne⟩) hle
    have hcomb : (a • x + b • y).toNNReal = a' * x' + b' * y' := NNReal.eq <| by
      rw [smul_eq_mul, smul_eq_mul,
        Real.coe_toNNReal _ (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)),
        NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul]
      rfl
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin x').ne)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin y').ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal] at htoReal
    dsimp only
    rw [hcomb, Real.toNNReal_of_nonneg hx, Real.toNNReal_of_nonneg hy, smul_eq_mul, smul_eq_mul]
    exact htoReal
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · refine Metric.continuousAt_iff.2 fun ε hε ↦ ?_
    have h0 : (Φ 0).toReal = 0 := by simp [hΦ.map_zero]
    set δ : ℝ := min 1 (ε / ((Φ 1).toReal + 1))
    have hpos1 : 0 < (Φ 1).toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := Φ 1)]
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hpos1)
    refine ⟨δ, hδ, fun s hs ↦ ?_⟩
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg s.coe_nonneg] at hs
    have hs1 : s ≤ 1 := by exact_mod_cast (hs.trans_le (min_le_left _ _)).le
    have htoReal : (Φ s).toReal ≤ (s : ℝ) * (Φ 1).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin 1).ne)
        (by simpa [mul_one] using hΦ.map_mul_le hs1 1)
      simpa [ENNReal.toReal_mul] using h
    rw [Real.dist_eq, h0, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    calc (Φ s).toReal ≤ (s : ℝ) * (Φ 1).toReal := htoReal
      _ ≤ (s : ℝ) * ((Φ 1).toReal + 1) := by nlinarith [s.coe_nonneg]
      _ < δ * ((Φ 1).toReal + 1) := mul_lt_mul_of_pos_right hs hpos1
      _ ≤ (ε / ((Φ 1).toReal + 1)) * ((Φ 1).toReal + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hpos1.le
      _ = ε := div_mul_cancel₀ ε hpos1.ne'
  · have hIoi : (t : ℝ) ∈ interior (Ici (0 : ℝ)) := by
      rw [interior_Ici]; exact NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    have hcomp : ContinuousAt (fun s : ℝ≥0 ↦ (Φ ((s : ℝ).toNNReal)).toReal) t :=
      (hconv.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hIoi)).comp
        NNReal.continuous_coe.continuousAt
    simpa [Real.toNNReal_coe] using hcomp

/-- Every invertible Young function is continuous on `ℝ≥0`. -/
theorem IsInvertibleYoung.continuous {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) :
    Continuous Φ := by
  have hfn : Φ = fun t : ℝ≥0 ↦ ENNReal.ofReal ((Φ t).toReal) := by
    ext t; exact (ENNReal.ofReal_toReal (hΦ.lt_top t).ne).symm
  rw [hfn]
  exact ENNReal.continuous_ofReal.comp
    (continuous_toReal_of_isYoungFunction_lt_top hΦ.isYoungFunction hΦ.lt_top)

/-- Every invertible Young function is surjective onto `[0, ∞)` (every finite `y : ℝ≥0∞` is attained
by some `t : ℝ≥0`). -/
theorem IsInvertibleYoung.exists_apply_eq {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {y : ℝ≥0∞} (hy : y < ∞) : ∃ t : ℝ≥0, Φ t = y := by
  lift y to ℝ≥0 using hy.ne with r
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.isYoungFunction.tendsto_atTop r)
  have hmem : (r : ℝ≥0∞) ∈ Icc (Φ 0) (Φ b) :=
    ⟨by simp [hΦ.isYoungFunction.map_zero], (hb b le_rfl).le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (zero_le (a := b)) hΦ.continuous.continuousOn hmem
  exact ⟨t, ht⟩

/-- For every `1 ≤ p`, `powerYoung p` is an invertible Young function. -/
theorem isInvertibleYoung_powerYoung {p : ℝ} (hp : 1 ≤ p) : IsInvertibleYoung (powerYoung p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨isYoungFunction_powerYoung hp, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [powerYoung_apply]; exact ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.coe_ne_top
  · rw [powerYoung_apply]; exact ENNReal.rpow_pos (ENNReal.coe_pos.2 ht) ENNReal.coe_ne_top

/-- `expYoung` (`t ↦ exp t - 1`) is an invertible Young function. -/
theorem isInvertibleYoung_expYoung : IsInvertibleYoung expYoung := by
  refine ⟨isYoungFunction_expYoung, fun t ↦ by simp [expYoung_apply], fun t ht ↦ ?_⟩
  rw [expYoung_apply, ENNReal.ofReal_pos, sub_pos, Real.one_lt_exp_iff]
  exact ht

/-- `barrierYoung` is not an invertible Young function. -/
theorem not_isInvertibleYoung_barrierYoung : ¬ IsInvertibleYoung barrierYoung := fun h ↦ by
  have hlt := h.lt_top 2
  simp [barrierYoung_apply, show ¬((2 : ℝ≥0) ≤ 1) by norm_num] at hlt

/-- The generalized inverse `Φ⁻¹(y) = ⨆ {t : ℝ≥0 | Φ t ≤ y}` valued in `ℝ≥0∞`. -/
def youngInvENN (Φ : ℝ≥0 → ℝ≥0∞) (y : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (t : ℝ≥0) (_ : Φ t ≤ y), (t : ℝ≥0∞)

/-- Definitional unfolding of `MeasureTheory.youngInvENN`. -/
theorem youngInvENN_def (Φ : ℝ≥0 → ℝ≥0∞) :
    youngInvENN Φ = fun y : ℝ≥0∞ ↦ ⨆ (t : ℝ≥0) (_ : Φ t ≤ y), (t : ℝ≥0∞) := (rfl)

/-- `youngInvENN Φ` is monotone on `ℝ≥0∞`. -/
theorem monotone_youngInvENN (Φ : ℝ≥0 → ℝ≥0∞) : Monotone (youngInvENN Φ) :=
  fun _ _ hxy ↦ iSup₂_le fun t ht ↦ le_iSup₂_of_le t (ht.trans hxy) le_rfl

/-- If `Φ` is finite-valued on `ℝ≥0`, then `youngInvENN Φ ⊤ = ⊤`. -/
theorem youngInvENN_top {Φ : ℝ≥0 → ℝ≥0∞} (hfin : ∀ t : ℝ≥0, Φ t < ∞) :
    youngInvENN Φ ⊤ = ⊤ :=
  ENNReal.eq_top_of_forall_nnreal_le fun r ↦ le_iSup₂_of_le r (hfin r).le le_rfl

/-- For an invertible Young function `Φ`, `youngInvENN Φ 0 = 0`. -/
theorem IsInvertibleYoung.youngInvENN_zero {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) :
    youngInvENN Φ 0 = 0 := by
  rw [youngInvENN_def, ← nonpos_iff_eq_zero]
  refine iSup₂_le fun t ht ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  · exact ((hΦ.pos_of_pos (pos_iff_ne_zero.2 ht0)).not_ge ht).elim

/-- For an invertible Young function `Φ`, `youngInvENN Φ (Φ t) = t`. -/
theorem IsInvertibleYoung.youngInvENN_apply {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (t : ℝ≥0) : youngInvENN Φ (Φ t) = (t : ℝ≥0∞) :=
  le_antisymm (iSup₂_le fun _ hs ↦ ENNReal.coe_le_coe.2 (hΦ.strictMono.le_iff_le.1 hs))
    (le_iSup₂_of_le t le_rfl le_rfl)

/-- For an invertible Young function `Φ`, `youngInvENN Φ (extendYoung Φ x) = x`. -/
theorem IsInvertibleYoung.youngInvENN_extendYoung {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (x : ℝ≥0∞) : youngInvENN Φ (extendYoung Φ x) = x := by
  cases x with
  | top => simpa using youngInvENN_top hΦ.lt_top
  | coe r => exact hΦ.youngInvENN_apply r

/-- For an invertible Young function `Φ`, `extendYoung Φ (youngInvENN Φ y) = y`. -/
theorem IsInvertibleYoung.extendYoung_youngInvENN {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    (y : ℝ≥0∞) : extendYoung Φ (youngInvENN Φ y) = y := by
  cases y with
  | top => rw [youngInvENN_top hΦ.lt_top, extendYoung_top]
  | coe r =>
    obtain ⟨t, ht⟩ := hΦ.exists_apply_eq (ENNReal.coe_lt_top (r := r))
    rw [← ht, hΦ.youngInvENN_apply t, extendYoung_coe]

/-- For an invertible Young function `Φ`, `0 < y → 0 < youngInvENN Φ y`. -/
theorem IsInvertibleYoung.youngInvENN_pos {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {y : ℝ≥0∞} (hy : 0 < y) : 0 < youngInvENN Φ y := by
  by_contra! hle
  have hy0 : y = 0 := by
    rw [← hΦ.extendYoung_youngInvENN y, nonpos_iff_eq_zero.1 hle,
      extendYoung_zero hΦ.isYoungFunction.map_zero]
  exact hy.ne' hy0

/-- For an invertible Young function `Φ`, `y < ⊤ → youngInvENN Φ y < ⊤`. -/
theorem IsInvertibleYoung.youngInvENN_lt_top {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {y : ℝ≥0∞} (hy : y < ∞) : youngInvENN Φ y < ∞ := by
  obtain ⟨t, ht⟩ := hΦ.exists_apply_eq hy
  rw [← ht, hΦ.youngInvENN_apply t]
  exact ENNReal.coe_lt_top

/-- Galois equivalence: `x ≤ youngInvENN Φ y ↔ extendYoung Φ x ≤ y`. -/
theorem IsInvertibleYoung.le_youngInvENN_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {x y : ℝ≥0∞} : x ≤ youngInvENN Φ y ↔ extendYoung Φ x ≤ y :=
  ⟨fun h ↦ by
     simpa [hΦ.extendYoung_youngInvENN y] using hΦ.isYoungFunction.monotone_extendYoung h,
   fun h ↦ by simpa [hΦ.youngInvENN_extendYoung x] using monotone_youngInvENN Φ h⟩

/-- Galois equivalence: `youngInvENN Φ y ≤ x ↔ y ≤ extendYoung Φ x`. -/
theorem IsInvertibleYoung.youngInvENN_le_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {x y : ℝ≥0∞} : youngInvENN Φ y ≤ x ↔ y ≤ extendYoung Φ x :=
  ⟨fun h ↦ by
     simpa [hΦ.extendYoung_youngInvENN y] using hΦ.isYoungFunction.monotone_extendYoung h,
   fun h ↦ by simpa [hΦ.youngInvENN_extendYoung x] using monotone_youngInvENN Φ h⟩

/-- Closed-form inverse of `powerYoung p`:
`youngInvENN (powerYoung p) y = y ^ (1 / p)` for `1 ≤ p`. -/
theorem youngInvENN_powerYoung {p : ℝ} (hp : 1 ≤ p) (y : ℝ≥0∞) :
    youngInvENN (powerYoung p) y = y ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hinv := isInvertibleYoung_powerYoung hp
  have hext : extendYoung (powerYoung p) (y ^ (1 / p)) = y := by
    cases y with
    | top => rw [ENNReal.top_rpow_of_pos (one_div_pos.2 hp0), extendYoung_top]
    | coe r =>
      have hne : (r : ℝ≥0∞) ^ (1 / p) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hp0).le ENNReal.coe_ne_top
      lift (r : ℝ≥0∞) ^ (1 / p) to ℝ≥0 using hne with s hs
      rw [extendYoung_coe, powerYoung_apply, hs, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
  calc youngInvENN (powerYoung p) y
      = youngInvENN (powerYoung p) (extendYoung (powerYoung p) (y ^ (1 / p))) := by rw [hext]
    _ = y ^ (1 / p) := hinv.youngInvENN_extendYoung _

/-- Submultiplicativity implies `(youngInvENN Φ y) ^ 2 ≤ youngInvENN Φ (y ^ 2)`. -/
theorem IsInvertibleYoung.youngInvENN_sq_le_youngInvENN_sq_arg {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsInvertibleYoung Φ) (hsub : IsSubmultiplicativeYoung Φ) (y : ℝ≥0∞) :
    (youngInvENN Φ y) ^ 2 ≤ youngInvENN Φ (y ^ 2) := by
  rw [hΦ.le_youngInvENN_iff, sq, sq]
  calc extendYoung Φ (youngInvENN Φ y * youngInvENN Φ y)
      ≤ extendYoung Φ (youngInvENN Φ y) * extendYoung Φ (youngInvENN Φ y) :=
        hsub.extendYoung_mul_le hΦ.isYoungFunction.map_zero (fun _ ht ↦ hΦ.pos_of_pos ht) _ _
    _ = y * y := by rw [hΦ.extendYoung_youngInvENN]

end ExtendedYoung

section LuxemburgENN

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β] [SeminormedAddCommGroup E]

/-- The `ℝ≥0∞`-valued Luxemburg seminorm of `g : α → ℝ≥0∞` with respect to `Φ` and `μ`:
`⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, extendYoung Φ (g x / c) ∂μ ≤ 1), (c : ℝ≥0∞)`. -/
def eLuxemburgNormENN (Φ : ℝ≥0 → ℝ≥0∞) (g : α → ℝ≥0∞) (μ : Measure α) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, extendYoung Φ (g x / (c : ℝ≥0∞)) ∂μ ≤ 1), (c : ℝ≥0∞)

/-- Definitional unfolding of `MeasureTheory.eLuxemburgNormENN`. -/
theorem eLuxemburgNormENN_def (Φ : ℝ≥0 → ℝ≥0∞) (g : α → ℝ≥0∞) (μ : Measure α) :
    eLuxemburgNormENN Φ g μ =
      ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, extendYoung Φ (g x / (c : ℝ≥0∞)) ∂μ ≤ 1), (c : ℝ≥0∞) :=
  (rfl)

/-- Agreement with `eLuxemburgNorm` on `x ↦ ‖f x‖ₑ`. -/
theorem eLuxemburgNormENN_enorm_eq (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    eLuxemburgNormENN Φ (fun x ↦ ‖f x‖ₑ) μ = eLuxemburgNorm Φ f μ := by
  rw [eLuxemburgNormENN_def, eLuxemburgNorm_def]
  congr 1; ext c; congr 1; ext hc
  have hfn : ∀ x, extendYoung Φ (‖f x‖ₑ / (c : ℝ≥0∞)) = Φ (‖f x‖₊ / c) := fun x ↦ by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_div hc.ne', extendYoung_coe]
  simp_rw [hfn]

/-- The `ℝ≥0∞`-valued Luxemburg seminorm of `0` vanishes when `Φ 0 = 0`. -/
@[simp, grind =]
theorem eLuxemburgNormENN_zero {Φ : ℝ≥0 → ℝ≥0∞} (hΦ0 : Φ 0 = 0) (μ : Measure α) :
    eLuxemburgNormENN Φ (0 : α → ℝ≥0∞) μ = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, eLuxemburgNormENN_def]
    exact iInf₂_le_of_le c hc (iInf_le _ (by simp [extendYoung_zero hΦ0]))

/-- The `ℝ≥0∞`-valued Luxemburg seminorm vanishes identically on the zero measure. -/
@[simp]
theorem eLuxemburgNormENN_zero_measure (Φ : ℝ≥0 → ℝ≥0∞) (g : α → ℝ≥0∞) :
    eLuxemburgNormENN Φ g (0 : Measure α) = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, eLuxemburgNormENN_def]
    exact iInf₂_le_of_le c hc (iInf_le _ (by simp))

/-- Almost-everywhere congruence invariance of `MeasureTheory.eLuxemburgNormENN`. -/
theorem eLuxemburgNormENN_congr_ae {Φ : ℝ≥0 → ℝ≥0∞} {g₁ g₂ : α → ℝ≥0∞} {μ : Measure α}
    (h : g₁ =ᵐ[μ] g₂) : eLuxemburgNormENN Φ g₁ μ = eLuxemburgNormENN Φ g₂ μ := by
  have hint : ∀ c : ℝ≥0,
      ∫⁻ x, extendYoung Φ (g₁ x / c) ∂μ = ∫⁻ x, extendYoung Φ (g₂ x / c) ∂μ := fun c ↦
    lintegral_congr_ae (h.mono fun _ hx ↦ congrArg (fun u ↦ extendYoung Φ (u / c)) hx)
  simp_rw [eLuxemburgNormENN_def, hint]

/-- Almost-everywhere monotonicity of `MeasureTheory.eLuxemburgNormENN` for Young functions. -/
theorem eLuxemburgNormENN_mono_ae {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {g₁ g₂ : α → ℝ≥0∞} {μ : Measure α} (h : g₁ ≤ᵐ[μ] g₂) :
    eLuxemburgNormENN Φ g₁ μ ≤ eLuxemburgNormENN Φ g₂ μ :=
  le_iInf₂ fun c hc ↦ le_iInf fun hg₂ ↦ iInf₂_le_of_le c hc <| iInf_le _ <|
    (lintegral_mono_ae (h.mono fun _ hx ↦
      hΦ.monotone_extendYoung (ENNReal.div_le_div_right hx _))).trans hg₂

/-- **Threshold attainment** for `eLuxemburgNormENN`:
`eLuxemburgNormENN Φ g μ ≤ c ↔ ∫⁻ x, extendYoung Φ (g x / c) ∂μ ≤ 1` (`0 < c`). -/
theorem eLuxemburgNormENN_le_coe_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {g : α → ℝ≥0∞} {μ : Measure α} (hg : AEMeasurable g μ) {c : ℝ≥0} (hc : 0 < c) :
    eLuxemburgNormENN Φ g μ ≤ (c : ℝ≥0∞) ↔ ∫⁻ x, extendYoung Φ (g x / (c : ℝ≥0∞)) ∂μ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hint ↦ iInf₂_le_of_le c hc (iInf_le _ hint)⟩
  set cSeq : ℕ → ℝ≥0 := fun n ↦ c * (1 + ((n : ℝ≥0) + 1)⁻¹)
  have hc_lt : ∀ n, c < cSeq n := fun n ↦
    lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1 (inv_pos.2 (by positivity)))
  have hseq_le : ∀ n, ∫⁻ x, extendYoung Φ (g x / (cSeq n : ℝ≥0∞)) ∂μ ≤ 1 := fun n ↦ by
    have hlt := hle.trans_lt (ENNReal.coe_lt_coe.2 (hc_lt n))
    simp only [eLuxemburgNormENN_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, _, hd_int, hdc⟩ := hlt
    exact (lintegral_mono fun x ↦ hΦ.monotone_extendYoung
      (ENNReal.div_le_div_left hdc.le (g x))).trans hd_int
  have hae_meas : ∀ n, AEMeasurable (fun x ↦ extendYoung Φ (g x / (cSeq n : ℝ≥0∞))) μ := fun n ↦
    hΦ.measurable_extendYoung.comp_aemeasurable (hg.div_const _)
  have hmono : ∀ x, Monotone (fun n ↦ extendYoung Φ (g x / (cSeq n : ℝ≥0∞))) := fun x m n hmn ↦
    hΦ.monotone_extendYoung <| ENNReal.div_le_div_left
      (ENNReal.coe_le_coe.2 <| mul_le_mul_of_nonneg_left
        (add_le_add_right (inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hmn) 1)) 1)
        zero_le) (g x)
  have hsup : ∀ x, (⨆ n, extendYoung Φ (g x / (cSeq n : ℝ≥0∞))) =
      extendYoung Φ (g x / (c : ℝ≥0∞)) := fun x ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ c * (1 + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (c * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have htend_c : Tendsto cSeq atTop (𝓝 c) := by simpa [cSeq] using h1
    cases hx : g x with
    | top =>
      have htop : ∀ n, (⊤ : ℝ≥0∞) / (cSeq n : ℝ≥0∞) = ⊤ := fun n ↦
        ENNReal.top_div_of_ne_top ENNReal.coe_ne_top
      simp [htop, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top]
    | coe r =>
      have hmem : ∀ n, (r : ℝ≥0∞) / (cSeq n : ℝ≥0∞) ≤ (r : ℝ≥0∞) / (c : ℝ≥0∞) := fun n ↦
        ENNReal.div_le_div_left (ENNReal.coe_le_coe.2 (hc_lt n).le) _
      have htend_div : Tendsto (fun n ↦ (r : ℝ≥0∞) / (cSeq n : ℝ≥0∞)) atTop
          (𝓝 ((r : ℝ≥0∞) / (c : ℝ≥0∞))) := by
        have hcoe : ∀ n, (r : ℝ≥0∞) / (cSeq n : ℝ≥0∞) = ((r / cSeq n : ℝ≥0) : ℝ≥0∞) := fun n ↦
          (ENNReal.coe_div (hc.trans (hc_lt n)).ne').symm
        simp_rw [hcoe, ← ENNReal.coe_div hc.ne']
        exact (ENNReal.continuous_coe.tendsto _).comp (tendsto_const_nhds.div htend_c hc.ne')
      have htend_within : Tendsto (fun n ↦ (r : ℝ≥0∞) / (cSeq n : ℝ≥0∞)) atTop
          (𝓝[≤] ((r : ℝ≥0∞) / (c : ℝ≥0∞))) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_div
          (Eventually.of_forall hmem)
      have hmono_r : Monotone (fun n ↦ extendYoung Φ ((r : ℝ≥0∞) / (cSeq n : ℝ≥0∞))) := by
        simpa [hx] using hmono x
      exact tendsto_nhds_unique
        (tendsto_atTop_ciSup hmono_r ⟨extendYoung Φ ((r : ℝ≥0∞) / (c : ℝ≥0∞)), by
          rintro _ ⟨n, rfl⟩; exact hΦ.monotone_extendYoung (hmem n)⟩)
        ((hΦ.continuousWithinAt_extendYoung_Iic _).tendsto.comp htend_within)
  have hmct := lintegral_iSup' hae_meas (Eventually.of_forall hmono)
  simp_rw [hsup] at hmct
  exact hmct ▸ iSup_le hseq_le

/-- **Modular attainment at `eLuxemburgNormENN`** when `0 < eLuxemburgNormENN Φ g μ < ∞`. -/
theorem lintegral_div_eLuxemburgNormENN_le_one {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {g : α → ℝ≥0∞} {μ : Measure α} (hg : AEMeasurable g μ)
    (h0 : eLuxemburgNormENN Φ g μ ≠ 0) (htop : eLuxemburgNormENN Φ g μ ≠ ∞) :
    ∫⁻ x, extendYoung Φ (g x / eLuxemburgNormENN Φ g μ) ∂μ ≤ 1 := by
  have hc : 0 < (eLuxemburgNormENN Φ g μ).toNNReal := ENNReal.toNNReal_pos h0 htop
  have hle := (eLuxemburgNormENN_le_coe_iff hΦ hg hc).1 (ENNReal.coe_toNNReal htop).symm.le
  rwa [ENNReal.coe_toNNReal htop] at hle

/-- **Nullity characterization**: `eLuxemburgNormENN Φ g μ = 0 ↔ g =ᵐ[μ] 0`. -/
theorem eLuxemburgNormENN_eq_zero_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {g : α → ℝ≥0∞} {μ : Measure α} (hg : AEMeasurable g μ) :
    eLuxemburgNormENN Φ g μ = 0 ↔ g =ᵐ[μ] 0 := by
  constructor
  · intro h0
    have h_eps : ∀ ε : ℝ≥0, 0 < ε → μ {x | (ε : ℝ≥0∞) ≤ g x} = 0 := fun ε hε ↦ by
      by_contra hμ_ne
      obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, 1 < (M : ℝ≥0∞) * μ {x | (ε : ℝ≥0∞) ≤ g x} := by
        rcases eq_or_ne (μ {x | (ε : ℝ≥0∞) ≤ g x}) ∞ with htop | hfin
        · exact ⟨1, by rw [htop, ENNReal.coe_one, one_mul]; exact ENNReal.one_lt_top⟩
        · lift μ {x | (ε : ℝ≥0∞) ≤ g x} to ℝ≥0 using hfin with m
          have hm0 : 0 < m := pos_iff_ne_zero.2 (by exact_mod_cast hμ_ne)
          exact ⟨2 / m, by rw [← ENNReal.coe_mul, div_mul_cancel₀ 2 hm0.ne']; norm_cast⟩
      obtain ⟨u, huM, hu0⟩ := ((ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.tendsto_atTop M).and
        (eventually_gt_atTop 0)).exists
      have hc : 0 < ε / u := div_pos hε hu0
      have hint := (eLuxemburgNormENN_le_coe_iff hΦ hg hc).1 (h0 ▸ zero_le)
      have hsub : {x | (ε : ℝ≥0∞) ≤ g x} ⊆
          {x | Φ u ≤ extendYoung Φ (g x / ((ε / u : ℝ≥0) : ℝ≥0∞))} := fun x hx ↦ by
        rw [← extendYoung_coe Φ u]
        refine hΦ.monotone_extendYoung ?_
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hc.ne'))
          (Or.inl ENNReal.coe_ne_top), ← ENNReal.coe_mul, mul_div_cancel₀ _ hu0.ne']
        exact hx
      have hge := (mul_le_mul_of_nonneg_right huM.le zero_le).trans <|
        (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans <|
          mul_meas_ge_le_lintegral₀
            (hΦ.measurable_extendYoung.comp_aemeasurable (hg.div_const _)) (Φ u)
      exact (hM.trans_le (hge.trans hint)).false
    have hae : ∀ᵐ x ∂μ, ∀ n : ℕ, g x < ((1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) :=
      ae_all_iff.2 fun n ↦ ae_iff.2 (by simpa only [not_lt] using h_eps _ (by positivity))
    filter_upwards [hae] with x hx
    have hlt_top : g x ≠ ∞ := ((hx 0).trans ENNReal.coe_lt_top).ne
    lift g x to ℝ≥0 using hlt_top with r
    simp only [Pi.zero_apply, ENNReal.coe_eq_zero]
    exact le_antisymm
      (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (ENNReal.coe_lt_coe.1 (hx n)).le) zero_le
  · intro hae
    rw [eLuxemburgNormENN_congr_ae hae, eLuxemburgNormENN_zero hΦ.map_zero]

/-- **Positive homogeneity of `eLuxemburgNormENN`** for any `a : ℝ≥0∞` (including `0` and `∞`). -/
theorem eLuxemburgNormENN_const_mul {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (a : ℝ≥0∞) {g : α → ℝ≥0∞} {μ : Measure α} (hg : AEMeasurable g μ) :
    eLuxemburgNormENN Φ (fun x ↦ a * g x) μ = a * eLuxemburgNormENN Φ g μ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa [Pi.zero_def] using eLuxemburgNormENN_zero hΦ.map_zero μ
  rcases eq_or_ne a ∞ with rfl | hatop
  · rcases eq_or_ne (eLuxemburgNormENN Φ g μ) 0 with hg0 | hg0
    · rw [hg0, mul_zero]
      have hae : (fun x ↦ ∞ * g x) =ᵐ[μ] 0 :=
        ((eLuxemburgNormENN_eq_zero_iff hΦ hg).1 hg0).mono fun x hx ↦ by simp [hx]
      rw [eLuxemburgNormENN_congr_ae hae, eLuxemburgNormENN_zero hΦ.map_zero]
    · rw [ENNReal.top_mul hg0]
      by_contra hlt
      lift eLuxemburgNormENN Φ (fun x ↦ ∞ * g x) μ to ℝ≥0 using hlt with r hr
      have hle : eLuxemburgNormENN Φ (fun x ↦ ∞ * g x) μ ≤ ((r + 1 : ℝ≥0) : ℝ≥0∞) := by
        rw [← hr]; exact ENNReal.coe_le_coe.2 le_self_add
      have hint := (eLuxemburgNormENN_le_coe_iff hΦ (hg.const_mul ∞) (by positivity)).1 hle
      have hpos_meas : μ {x | g x ≠ 0} ≠ 0 := fun hμ0 ↦
        hg0 ((eLuxemburgNormENN_eq_zero_iff hΦ hg).2
          (by rw [Filter.EventuallyEq, ae_iff]; simpa using hμ0))
      have htop_int : ∫⁻ x, extendYoung Φ (∞ * g x / ((r + 1 : ℝ≥0) : ℝ≥0∞)) ∂μ = ∞ := by
        have hsub : {x | g x ≠ 0} ⊆
            {x | ∞ ≤ extendYoung Φ (∞ * g x / ((r + 1 : ℝ≥0) : ℝ≥0∞))} := fun x hx ↦ by
          rw [mem_ofPred_eq, ENNReal.top_mul hx, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top,
            extendYoung_top]
        have hge := (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans <|
          mul_meas_ge_le_lintegral₀
            (hΦ.measurable_extendYoung.comp_aemeasurable ((hg.const_mul ∞).div_const _)) ∞
        rw [ENNReal.top_mul hpos_meas] at hge
        exact top_unique hge
      rw [htop_int] at hint
      exact ENNReal.one_lt_top.not_ge hint
  · lift a to ℝ≥0 using hatop with k
    have hk0 : 0 < k := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 ha0)
    have hscale : ∀ (r : ℝ≥0) (hr : 0 < r) (u : α → ℝ≥0∞),
        eLuxemburgNormENN Φ (fun x ↦ (r : ℝ≥0∞) * u x) μ ≤ (r : ℝ≥0∞) * eLuxemburgNormENN Φ u μ :=
      fun r hr u ↦ by
        rw [← ENNReal.inv_mul_le_iff (ENNReal.coe_ne_zero.2 hr.ne') ENNReal.coe_ne_top,
          eLuxemburgNormENN_def, eLuxemburgNormENN_def]
        refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
        have hfn : ∀ x, (r : ℝ≥0∞) * u x / ((r * c : ℝ≥0) : ℝ≥0∞) = u x / (c : ℝ≥0∞) := fun x ↦ by
          rw [ENNReal.coe_mul, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl (ENNReal.coe_ne_zero.2 hr.ne')) (Or.inl ENNReal.coe_ne_top),
            div_eq_mul_inv]
          calc (r : ℝ≥0∞) * u x * ((r : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)⁻¹)
              = ((r : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹) * (u x * (c : ℝ≥0∞)⁻¹) := by ring
            _ = u x * (c : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hr.ne') ENNReal.coe_ne_top, one_mul]
        have hint' : ∫⁻ x, extendYoung Φ ((r : ℝ≥0∞) * u x / ((r * c : ℝ≥0) : ℝ≥0∞)) ∂μ ≤ 1 := by
          simpa only [hfn] using hint
        exact (mul_le_mul_of_nonneg_left
          (iInf₂_le_of_le (r * c) (mul_pos hr hc) (iInf_le _ hint')) zero_le).trans_eq (by
            rw [ENNReal.coe_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel (ENNReal.coe_ne_zero.2 hr.ne') ENNReal.coe_ne_top, one_mul])
    refine le_antisymm (hscale k hk0 g) ?_
    have hback : (fun x ↦ (k⁻¹ : ℝ≥0) * ((k : ℝ≥0∞) * g x)) = g := by
      ext x
      rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hk0.ne', ENNReal.coe_one, one_mul]
    have hle := mul_le_mul_of_nonneg_left
      (hscale k⁻¹ (inv_pos.2 hk0) (fun x ↦ (k : ℝ≥0∞) * g x))
      (zero_le (a := (k : ℝ≥0∞)))
    rw [hback, ← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ hk0.ne', ENNReal.coe_one, one_mul]
      at hle
    exact hle

/-- **Triangle inequality for `eLuxemburgNormENN`.** -/
theorem eLuxemburgNormENN_add_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {g₁ g₂ : α → ℝ≥0∞} {μ : Measure α} (hg₁ : AEMeasurable g₁ μ) (hg₂ : AEMeasurable g₂ μ) :
    eLuxemburgNormENN Φ (g₁ + g₂) μ ≤ eLuxemburgNormENN Φ g₁ μ + eLuxemburgNormENN Φ g₂ μ := by
  have hzero : ∀ {u v : α → ℝ≥0∞}, AEMeasurable u μ → eLuxemburgNormENN Φ u μ = 0 →
      eLuxemburgNormENN Φ (u + v) μ = eLuxemburgNormENN Φ v μ := fun hu hu0 ↦
    eLuxemburgNormENN_congr_ae <| ((eLuxemburgNormENN_eq_zero_iff hΦ hu).1 hu0).mono fun x hx ↦ by
      simp [hx]
  rcases eq_or_ne (eLuxemburgNormENN Φ g₁ μ) ∞ with htop | hfin₁
  · simp [htop]
  rcases eq_or_ne (eLuxemburgNormENN Φ g₂ μ) ∞ with htop | hfin₂
  · simp [htop]
  rcases eq_or_ne (eLuxemburgNormENN Φ g₁ μ) 0 with h0 | h0₁
  · rw [h0, zero_add, hzero hg₁ h0]
  rcases eq_or_ne (eLuxemburgNormENN Φ g₂ μ) 0 with h0 | h0₂
  · rw [h0, add_zero, add_comm g₁ g₂, hzero hg₂ h0]
  lift eLuxemburgNormENN Φ g₁ μ to ℝ≥0 using hfin₁ with a ha
  lift eLuxemburgNormENN Φ g₂ μ to ℝ≥0 using hfin₂ with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 h0₁)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 h0₂)
  have hab0 : 0 < a + b := add_pos ha0 hb0
  rw [← ENNReal.coe_add, eLuxemburgNormENN_le_coe_iff hΦ (hg₁.add hg₂) hab0]
  have hint₁ : ∫⁻ x, extendYoung Φ (g₁ x / a) ∂μ ≤ 1 :=
    (eLuxemburgNormENN_le_coe_iff hΦ hg₁ ha0).1 ha.symm.le
  have hint₂ : ∫⁻ x, extendYoung Φ (g₂ x / b) ∂μ ≤ 1 :=
    (eLuxemburgNormENN_le_coe_iff hΦ hg₂ hb0).1 hb.symm.le
  have ht : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab0.ne']
  have hpt : ∀ x, extendYoung Φ ((g₁ + g₂) x / ((a + b : ℝ≥0) : ℝ≥0∞)) ≤
      ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * extendYoung Φ (g₁ x / a) +
        ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * extendYoung Φ (g₂ x / b) := fun x ↦ by
    have h1 : ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * (g₁ x / a) = g₁ x / ((a + b : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div hab0.ne', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc (a : ℝ≥0∞) * ((a + b : ℝ≥0) : ℝ≥0∞)⁻¹ * (g₁ x * (a : ℝ≥0∞)⁻¹)
          = g₁ x * ((a : ℝ≥0∞) * (a : ℝ≥0∞)⁻¹) * ((a + b : ℝ≥0) : ℝ≥0∞)⁻¹ := by ring
        _ = g₁ x * ((a + b : ℝ≥0) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 ha0.ne') ENNReal.coe_ne_top, mul_one]
    have h2 : ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * (g₂ x / b) = g₂ x / ((a + b : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_div hab0.ne', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc (b : ℝ≥0∞) * ((a + b : ℝ≥0) : ℝ≥0∞)⁻¹ * (g₂ x * (b : ℝ≥0∞)⁻¹)
          = g₂ x * ((b : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹) * ((a + b : ℝ≥0) : ℝ≥0∞)⁻¹ := by ring
        _ = g₂ x * ((a + b : ℝ≥0) : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hb0.ne') ENNReal.coe_ne_top, mul_one]
    have hsum : (g₁ + g₂) x / ((a + b : ℝ≥0) : ℝ≥0∞) =
        ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * (g₁ x / a) + ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * (g₂ x / b) := by
      rw [h1, h2, Pi.add_apply, ENNReal.add_div]
    rw [hsum]
    exact hΦ.extendYoung_convex_le ht
  have hm₁ : AEMeasurable (fun x ↦ ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * extendYoung Φ (g₁ x / a)) μ :=
    (hΦ.measurable_extendYoung.comp_aemeasurable (hg₁.div_const _)).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left' hm₁, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (add_le_add (mul_le_mul_of_nonneg_left hint₁ zero_le)
    (mul_le_mul_of_nonneg_left hint₂ zero_le)).trans_eq
    (by rw [mul_one, mul_one, ← ENNReal.coe_add, ht, ENNReal.coe_one])

/-- Exact `Lᵖ` recovery for `eLuxemburgNormENN`:
`eLuxemburgNormENN (powerYoung p) g μ = (∫⁻ x, g x ^ p ∂μ) ^ (1 / p)` for `1 ≤ p`. -/
theorem eLuxemburgNormENN_powerYoung {p : ℝ} (hp : 1 ≤ p) {g : α → ℝ≥0∞} {μ : Measure α}
    (hg : AEMeasurable g μ) :
    eLuxemburgNormENN (powerYoung p) g μ = (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hext : ∀ z : ℝ≥0∞, extendYoung (powerYoung p) z = z ^ p := fun z ↦ by
    cases z with
    | top => simp [ENNReal.top_rpow_of_pos hp0]
    | coe r => simp [powerYoung_apply]
  have hcond : ∀ {c : ℝ≥0}, 0 < c →
      (∫⁻ x, extendYoung (powerYoung p) (g x / (c : ℝ≥0∞)) ∂μ ≤ 1 ↔
        (∫⁻ x, g x ^ p ∂μ) ^ (1 / p) ≤ (c : ℝ≥0∞)) := by
    intro c hc
    have hcp0 : (c : ℝ≥0∞) ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.2 hc) ENNReal.coe_ne_top).ne'
    have hcp_top : (c : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
    have hfn : ∀ x, extendYoung (powerYoung p) (g x / (c : ℝ≥0∞)) =
        ((c : ℝ≥0∞) ^ p)⁻¹ * g x ^ p := fun x ↦ by
      rw [hext, ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv, mul_comm]
    simp_rw [hfn]
    rw [lintegral_const_mul'' _ (hg.pow_const p),
      ENNReal.inv_mul_le_iff hcp0 hcp_top, mul_one, one_div, ENNReal.rpow_inv_le_iff hp0]
  refine le_antisymm ?_ (le_iInf₂ fun _ hc ↦ le_iInf fun hint ↦ (hcond hc).1 hint)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  have hc : 0 < ((∫⁻ x, g x ^ p ∂μ) ^ (1 / p)).toNNReal + ε :=
    add_pos_of_nonneg_of_pos zero_le hε
  rw [← ENNReal.coe_toNNReal hlt.ne, ← ENNReal.coe_add]
  exact (eLuxemburgNormENN_le_coe_iff (isYoungFunction_powerYoung hp) hg hc).2 <|
    (hcond hc).2 <| (ENNReal.coe_toNNReal hlt.ne).symm.trans_le <| ENNReal.coe_le_coe.2 le_self_add

/-- Exact Luxemburg norm of the constant function `1 : α → ℝ≥0∞` for an invertible Young function:
`eLuxemburgNormENN Φ (fun _ ↦ 1) μ = (youngInvENN Φ (μ univ)⁻¹)⁻¹`. -/
theorem eLuxemburgNormENN_const_one {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) (μ : Measure α) :
    eLuxemburgNormENN Φ (fun _ ↦ 1) μ = (youngInvENN Φ (μ univ)⁻¹)⁻¹ := by
  have hcond : ∀ {c : ℝ≥0}, 0 < c →
      (∫⁻ _ : α, extendYoung Φ (1 / (c : ℝ≥0∞)) ∂μ ≤ 1 ↔
        (youngInvENN Φ (μ univ)⁻¹)⁻¹ ≤ (c : ℝ≥0∞)) := by
    intro c hc
    have h1c : (1 : ℝ≥0∞) / (c : ℝ≥0∞) = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [one_div, ENNReal.coe_inv hc.ne']
    rw [lintegral_const, h1c, extendYoung_coe]
    rcases eq_or_ne (μ univ) 0 with hμ0 | hμ0
    · simp [hμ0, youngInvENN_top hΦ.lt_top]
    rcases eq_or_ne (μ univ) ∞ with hμtop | hμtop
    · rw [hμtop, ENNReal.inv_top, hΦ.youngInvENN_zero, ENNReal.inv_zero, top_le_iff]
      rw [ENNReal.mul_top (hΦ.pos_of_pos (inv_pos.2 hc)).ne']
      simp [ENNReal.coe_ne_top]
    · rw [← ENNReal.le_div_iff_mul_le (Or.inl hμ0) (Or.inl hμtop), one_div,
        ← extendYoung_coe Φ c⁻¹, ← hΦ.le_youngInvENN_iff, ENNReal.coe_inv hc.ne',
        ← ENNReal.inv_le_inv, inv_inv]
  refine le_antisymm ?_ (le_iInf₂ fun _ hc ↦ le_iInf fun hint ↦ (hcond hc).1 hint)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_
  have hc : 0 < ((youngInvENN Φ (μ univ)⁻¹)⁻¹).toNNReal + ε :=
    add_pos_of_nonneg_of_pos zero_le hε
  rw [← ENNReal.coe_toNNReal hlt.ne, ← ENNReal.coe_add]
  exact iInf₂_le_of_le _ hc <| iInf_le _ <| (hcond hc).2 <|
    (ENNReal.coe_toNNReal hlt.ne).symm.trans_le <| ENNReal.coe_le_coe.2 le_self_add

/-- Exact Luxemburg norm of the constant function `1 : α → ℝ` for an invertible Young function. -/
theorem eLuxemburgNorm_const_one {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ) (μ : Measure α) :
    eLuxemburgNorm Φ (fun _ : α ↦ (1 : ℝ)) μ = (youngInvENN Φ (μ univ)⁻¹)⁻¹ := by
  rw [← eLuxemburgNormENN_enorm_eq]
  simpa using eLuxemburgNormENN_const_one hΦ μ

/-- Exact Luxemburg norm of the indicator function `s.indicator (fun _ ↦ (1 : ℝ))` for a measurable
set `s` and an invertible Young function `Φ`. -/
theorem eLuxemburgNorm_indicator_const_one {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsInvertibleYoung Φ)
    {s : Set α} (hs : MeasurableSet s) (μ : Measure α) :
    eLuxemburgNorm Φ (s.indicator (fun _ ↦ (1 : ℝ))) μ = (youngInvENN Φ (μ s)⁻¹)⁻¹ := by
  have hres : eLuxemburgNorm Φ (s.indicator (fun _ ↦ (1 : ℝ))) μ =
      eLuxemburgNorm Φ (fun _ : α ↦ (1 : ℝ)) (μ.restrict s) := by
    rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
    congr 1; ext c; congr 1; ext hc
    have hfn : (fun x ↦ Φ (‖s.indicator (fun _ ↦ (1 : ℝ)) x‖₊ / c)) =
        s.indicator (fun _ ↦ Φ (‖(1 : ℝ)‖₊ / c)) := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, hΦ.isYoungFunction.map_zero]
    rw [hfn, lintegral_indicator hs]
  rw [hres, eLuxemburgNorm_const_one hΦ (μ.restrict s), Measure.restrict_apply_univ]

/-- Helper: `r * (1 - 1 / (n + 2))` approaches `r` from below in `ℝ≥0`. -/
private lemma tendsto_sub_one_div_add_two (r : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ r * (1 - 1 / ((n : ℝ≥0) + 2))) atTop (𝓝 r) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 2)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
  have h1 : Tendsto (fun n : ℕ ↦ r * (1 - 1 / ((n : ℝ≥0) + 2))) atTop (𝓝 (r * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
  simpa using h1

/-- Lower semicontinuity of `extendYoung Φ` along `liminf`. -/
private lemma extendYoung_liminf_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (u : ℕ → ℝ≥0∞) :
    extendYoung Φ (liminf u atTop) ≤ liminf (fun k ↦ extendYoung Φ (u k)) atTop := by
  set l := liminf u atTop
  rcases eq_or_ne l 0 with hl0 | hl0
  · rw [hl0, extendYoung_zero hΦ.map_zero]; exact zero_le
  · refine le_of_forall_lt fun w hw ↦ ?_
    have hexists : ∃ z < l, w < extendYoung Φ z := by
      cases hl : l with
      | top =>
        rw [hl] at hw
        have hopen : ∀ᶠ z in 𝓝 (⊤ : ℝ≥0∞), w < extendYoung Φ z := by
          have hc := hΦ.continuousWithinAt_extendYoung_Iic ⊤
          rw [Iic_top, continuousWithinAt_univ] at hc
          exact hc.tendsto (Ioi_mem_nhds hw)
        obtain ⟨x₀, hx₀_lt, hx₀⟩ := ENNReal.nhds_top_basis.eventually_iff.1 hopen
        lift x₀ to ℝ≥0 using hx₀_lt.ne with r
        exact ⟨((r + 1 : ℝ≥0) : ℝ≥0∞), ENNReal.coe_lt_top,
          hx₀ (ENNReal.coe_lt_coe.2 (lt_add_one r))⟩
      | coe r =>
        rw [hl] at hl0 hw
        have hr0 : 0 < r := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hl0)
        set aSeq : ℕ → ℝ≥0∞ := fun n ↦ ((r * (1 - 1 / ((n : ℝ≥0) + 2)) : ℝ≥0) : ℝ≥0∞)
        have ha_lt : ∀ n, aSeq n < (r : ℝ≥0∞) := fun n ↦ by
          refine ENNReal.coe_lt_coe.2 ?_
          have h1 : 1 - (1 : ℝ≥0) / ((n : ℝ≥0) + 2) < 1 := tsub_lt_self zero_lt_one (by positivity)
          exact (mul_lt_mul_of_pos_left h1 hr0).trans_eq (mul_one r)
        have htend_w : Tendsto aSeq atTop (𝓝[≤] (r : ℝ≥0∞)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((ENNReal.continuous_coe.tendsto r).comp (tendsto_sub_one_div_add_two r))
            (Eventually.of_forall fun n ↦ (ha_lt n).le)
        have hev : ∀ᶠ n in atTop, w < extendYoung Φ (aSeq n) :=
          ((hΦ.continuousWithinAt_extendYoung_Iic (r : ℝ≥0∞)).tendsto.comp htend_w)
            (Ioi_mem_nhds hw)
        obtain ⟨n, hn⟩ := hev.exists
        exact ⟨aSeq n, ha_lt n, hn⟩
    obtain ⟨z, hzl, hzw⟩ := hexists
    have hev : ∀ᶠ k in atTop, z < u k :=
      Filter.eventually_lt_of_lt_liminf hzl (by isBoundedDefault)
    exact hzw.trans_le (Filter.le_liminf_of_le (by isBoundedDefault)
      (hev.mono fun k hk ↦ hΦ.monotone_extendYoung hk.le))

/-- **Fatou's lemma for `eLuxemburgNormENN`**:
the norm of a pointwise `liminf` is bounded by the `liminf` of the norms. -/
theorem eLuxemburgNormENN_liminf_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {g : ℕ → α → ℝ≥0∞} {μ : Measure α} (hg : ∀ n, AEMeasurable (g n) μ) :
    eLuxemburgNormENN Φ (fun x ↦ liminf (fun n ↦ g n x) atTop) μ ≤
      liminf (fun n ↦ eLuxemburgNormENN Φ (g n) μ) atTop := by
  set L := liminf (fun n ↦ eLuxemburgNormENN Φ (g n) μ) atTop
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hLtop ↦ ?_
  set c : ℝ≥0 := L.toNNReal + ε
  have hc : 0 < c := add_pos_of_nonneg_of_pos zero_le hε
  have hLc : L < (c : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hLtop.ne]
    exact ENNReal.coe_lt_coe.2 (lt_add_of_pos_right _ hε)
  have hfreq : ∃ᶠ n in atTop, eLuxemburgNormENN Φ (g n) μ < (c : ℝ≥0∞) :=
    Filter.frequently_lt_of_liminf_lt (f := atTop) (u := fun n ↦ eLuxemburgNormENN Φ (g n) μ)
      (by isBoundedDefault) hLc
  obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hsub_int : ∀ k, ∫⁻ x, extendYoung Φ (g (φ k) x / (c : ℝ≥0∞)) ∂μ ≤ 1 := fun k ↦
    (eLuxemburgNormENN_le_coe_iff hΦ (hg (φ k)) hc).1 (hφ_lt k).le
  have hlim_le : ∀ x, extendYoung Φ (liminf (fun n ↦ g n x) atTop / (c : ℝ≥0∞)) ≤
      liminf (fun k ↦ extendYoung Φ (g (φ k) x / (c : ℝ≥0∞))) atTop := fun x ↦ by
    have ha_le : liminf (fun n ↦ g n x) atTop ≤ liminf (fun k ↦ g (φ k) x) atTop :=
      hφ_mono.tendsto_atTop.liminf_le_liminf_comp
    have hdiv_le : liminf (fun n ↦ g n x) atTop / (c : ℝ≥0∞) ≤
        liminf (fun k ↦ g (φ k) x / (c : ℝ≥0∞)) atTop := by
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.liminf_mul_const_of_ne_top (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hc.ne')),
        mul_comm (c : ℝ≥0∞)⁻¹]
      exact mul_le_mul_of_nonneg_right ha_le zero_le
    exact (hΦ.monotone_extendYoung hdiv_le).trans
      (extendYoung_liminf_le hΦ (fun k ↦ g (φ k) x / (c : ℝ≥0∞)))
  have hmeas_sub : ∀ k, AEMeasurable (fun x ↦ extendYoung Φ (g (φ k) x / (c : ℝ≥0∞))) μ := fun k ↦
    hΦ.measurable_extendYoung.comp_aemeasurable ((hg (φ k)).div_const _)
  have hint_le : ∫⁻ x, extendYoung Φ (liminf (fun n ↦ g n x) atTop / (c : ℝ≥0∞)) ∂μ ≤ 1 := by
    calc ∫⁻ x, extendYoung Φ (liminf (fun n ↦ g n x) atTop / (c : ℝ≥0∞)) ∂μ
        ≤ ∫⁻ x, liminf (fun k ↦ extendYoung Φ (g (φ k) x / (c : ℝ≥0∞))) atTop ∂μ :=
          lintegral_mono hlim_le
      _ ≤ liminf (fun k ↦ ∫⁻ x, extendYoung Φ (g (φ k) x / (c : ℝ≥0∞)) ∂μ) atTop :=
          lintegral_liminf_le' hmeas_sub
      _ ≤ 1 := Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ by
          obtain ⟨k, hk⟩ := hb.exists
          exact hk.trans (hsub_int k)
  rw [← ENNReal.coe_toNNReal hLtop.ne, ← ENNReal.coe_add]
  exact iInf₂_le_of_le c hc (iInf_le _ hint_le)

/-- **Fatou's lemma for `eLuxemburgNorm`**: if `f n → f` `μ`-a.e., then
`eLuxemburgNorm Φ f μ ≤ liminf (fun n ↦ eLuxemburgNorm Φ (f n) μ) atTop`. -/
theorem eLuxemburgNorm_le_liminf_of_tendsto_ae {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : ℕ → α → E} {g : α → E} {μ : Measure α}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (htend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    eLuxemburgNorm Φ g μ ≤ liminf (fun n ↦ eLuxemburgNorm Φ (f n) μ) atTop := by
  have heq : (fun x ↦ ‖g x‖ₑ) =ᵐ[μ] fun x ↦ liminf (fun n ↦ ‖f n x‖ₑ) atTop :=
    htend.mono fun x hx ↦ (hx.eNorm.liminf_eq).symm
  rw [← eLuxemburgNormENN_enorm_eq Φ g μ, eLuxemburgNormENN_congr_ae heq]
  simp_rw [← eLuxemburgNormENN_enorm_eq Φ (f _) μ]
  exact eLuxemburgNormENN_liminf_le hΦ (fun n ↦ (hf n).eNorm)

/-- **Section measurability for `eLuxemburgNormENN`**: for jointly a.e. measurable `F` on
`μ.prod ν`, `y ↦ eLuxemburgNormENN Φ (fun x ↦ F x y) μ` is `AEMeasurable` with respect to `ν`. -/
theorem aemeasurable_eLuxemburgNormENN_prod_left {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {F : α → β → ℝ≥0∞}
    (hF : AEMeasurable (Function.uncurry F) (μ.prod ν)) :
    AEMeasurable (fun y ↦ eLuxemburgNormENN Φ (fun x ↦ F x y) μ) ν := by
  set G : α → β → ℝ≥0∞ := Function.curry (hF.mk _)
  have hG_meas : Measurable (Function.uncurry G) := by simpa [G] using hF.measurable_mk
  have hFG : ∀ᵐ y ∂ν, (fun x ↦ F x y) =ᵐ[μ] fun x ↦ G x y :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hF.ae_eq_mk)
  have hEq : (fun y ↦ eLuxemburgNormENN Φ (fun x ↦ F x y) μ) =ᵐ[ν]
      fun y ↦ eLuxemburgNormENN Φ (fun x ↦ G x y) μ :=
    hFG.mono fun _ hy ↦ eLuxemburgNormENN_congr_ae hy
  refine AEMeasurable.congr ?_ hEq.symm
  have hrat : ∀ y, eLuxemburgNormENN Φ (fun x ↦ G x y) μ =
      ⨅ (q : {q : ℚ // 0 < q}),
        if ∫⁻ x, extendYoung Φ (G x y / (Real.toNNReal q.val : ℝ≥0∞)) ∂μ ≤ 1
        then (Real.toNNReal q.val : ℝ≥0∞) else ⊤ := fun y ↦ by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun q ↦ ?_
      have hq0 : 0 < Real.toNNReal q.val := Real.toNNReal_pos.2 (by exact_mod_cast q.property)
      split_ifs with hq
      · exact iInf₂_le_of_le (Real.toNNReal q.val) hq0 (iInf_le _ hq)
      · exact le_top
    · refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
      obtain ⟨q, hcq, hqε⟩ := exists_rat_btwn (show (c : ℝ) < (c : ℝ) + (ε : ℝ) by linarith)
      have hqR_pos : (0 : ℝ) < (q : ℝ) := lt_trans (NNReal.coe_pos.2 hc) hcq
      have hqpos : (0 : ℚ) < q := Rat.cast_pos.1 hqR_pos
      have hcq' : c ≤ Real.toNNReal q := by
        rw [← Real.toNNReal_coe (r := c)]
        exact Real.toNNReal_mono hcq.le
      have hq_int : ∫⁻ x, extendYoung Φ (G x y / (Real.toNNReal q : ℝ≥0∞)) ∂μ ≤ 1 :=
        (lintegral_mono fun _ ↦ hΦ.monotone_extendYoung
          (ENNReal.div_le_div_left (ENNReal.coe_le_coe.2 hcq') _)).trans hint
      have hle_q : (⨅ (r : {r : ℚ // 0 < r}),
          if ∫⁻ x, extendYoung Φ (G x y / (Real.toNNReal r.val : ℝ≥0∞)) ∂μ ≤ 1
          then (Real.toNNReal r.val : ℝ≥0∞) else ⊤) ≤ (Real.toNNReal q : ℝ≥0∞) := by
        have hi := iInf_le (fun r : {r : ℚ // 0 < r} ↦
          if ∫⁻ x, extendYoung Φ (G x y / (Real.toNNReal r.val : ℝ≥0∞)) ∂μ ≤ 1
          then (Real.toNNReal r.val : ℝ≥0∞) else ⊤) ⟨q, hqpos⟩
        simpa only [hq_int, ↓reduceIte] using hi
      refine hle_q.trans ?_
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe,
        Real.coe_toNNReal _ hqR_pos.le, NNReal.coe_add]
      exact hqε.le
  simp_rw [hrat]
  refine Measurable.aemeasurable (Measurable.iInf fun q ↦ ?_)
  have hI : Measurable (fun y ↦ ∫⁻ x, extendYoung Φ (G x y / (Real.toNNReal q.val : ℝ≥0∞)) ∂μ) :=
    (hΦ.measurable_extendYoung.comp (hG_meas.div_const _)).lintegral_prod_left'
  exact measurable_const.ite (measurableSet_le hI measurable_const) measurable_const

/-- **Section measurability for `eLuxemburgNorm`**: for jointly `AEStronglyMeasurable` `F` on
`μ.prod ν`, `y ↦ eLuxemburgNorm Φ (fun x ↦ F (x, y)) μ` is `AEMeasurable` with respect to `ν`. -/
theorem aemeasurable_eLuxemburgNorm_prod_left {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {F : α × β → E}
    (hF : AEStronglyMeasurable F (μ.prod ν)) :
    AEMeasurable (fun y ↦ eLuxemburgNorm Φ (fun x ↦ F (x, y)) μ) ν := by
  simp_rw [← eLuxemburgNormENN_enorm_eq]
  exact aemeasurable_eLuxemburgNormENN_prod_left hΦ (F := fun x y ↦ ‖F (x, y)‖ₑ) hF.eNorm

end LuxemburgENN

section JensenAndMinkowski

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Secant-slope monotonicity for a Young function `Φ` at `u < a < v` with `Φ v < ∞`. -/
private lemma secant_le_secant_of_isYoungFunction {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {u a v : ℝ≥0} (hua : u < a) (hav : a < v) (hFv : Φ v < ∞) :
    ((Φ a).toReal - (Φ u).toReal) / ((a : ℝ) - u) ≤
      ((Φ v).toReal - (Φ a).toReal) / ((v : ℝ) - a) := by
  have hvu : 0 < (v : ℝ) - u := by
    have : (u : ℝ) < v := by exact_mod_cast hua.trans hav
    linarith
  have hva : 0 < (v : ℝ) - a := by
    have : (a : ℝ) < v := by exact_mod_cast hav
    linarith
  have hau : 0 < (a : ℝ) - u := by
    have : (u : ℝ) < a := by exact_mod_cast hua
    linarith
  set t₁ : ℝ≥0 := ⟨((v : ℝ) - a) / ((v : ℝ) - u), div_nonneg hva.le hvu.le⟩
  set t₂ : ℝ≥0 := ⟨((a : ℝ) - u) / ((v : ℝ) - u), div_nonneg hau.le hvu.le⟩
  have ht₁ : (t₁ : ℝ) = ((v : ℝ) - a) / ((v : ℝ) - u) := rfl
  have ht₂ : (t₂ : ℝ) = ((a : ℝ) - u) / ((v : ℝ) - u) := rfl
  have ht : t₁ + t₂ = 1 := NNReal.eq <| by
    rw [NNReal.coe_add, NNReal.coe_one, ht₁, ht₂]; field_simp [hvu.ne']; ring
  have ha_comb : t₁ * u + t₂ * v = a := NNReal.eq <| by
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, ht₁, ht₂]; field_simp [hvu.ne']; ring
  have hFa_lt_top : Φ a < ∞ := (hΦ.monotone hav.le).trans_lt hFv
  have hFu_lt_top : Φ u < ∞ := (hΦ.monotone hua.le).trans_lt hFa_lt_top
  have hconv := hΦ.convex_le (a := u) (b := v) ht
  rw [ha_comb] at hconv
  have hR := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hFu_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.coe_ne_top hFv.ne⟩) hconv
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hFu_lt_top.ne)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hFv.ne),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    ht₁, ht₂] at hR
  rw [div_le_div_iff₀ hau hva]
  have hmul := mul_le_mul_of_nonneg_right hR hvu.le
  have hsimp : (((v : ℝ) - a) / ((v : ℝ) - u) * (Φ u).toReal +
      ((a : ℝ) - u) / ((v : ℝ) - u) * (Φ v).toReal) * ((v : ℝ) - u) =
      ((v : ℝ) - a) * (Φ u).toReal + ((a : ℝ) - u) * (Φ v).toReal := by
    field_simp [hvu.ne']
  rw [hsimp] at hmul
  nlinarith

/-- Coercivity implies `∫⁻ t, g t ∂P < ∞` whenever `∫⁻ t, extendYoung Φ (g t) ∂P < ∞` on a
probability space. -/
private lemma lintegral_lt_top_of_extendYoung_lintegral_ne_top {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {P : Measure α} [IsProbabilityMeasure P] {g : α → ℝ≥0∞}
    (hJfin : ∫⁻ t, extendYoung Φ (g t) ∂P ≠ ∞) : ∫⁻ t, g t ∂P < ∞ := by
  obtain ⟨x₂, hx₂⟩ := hΦ.exists_pos
  have hx₂0 : 0 < x₂ := by
    by_contra! hle
    rw [nonpos_iff_eq_zero.1 hle, hΦ.map_zero] at hx₂
    exact lt_irrefl 0 hx₂
  obtain ⟨r, hr0, hr_le⟩ : ∃ r : ℝ≥0, 0 < r ∧ (r : ℝ≥0∞) ≤ Φ x₂ := by
    rcases eq_or_ne (Φ x₂) ∞ with htop | hfin
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · lift Φ x₂ to ℝ≥0 using hfin with r hr
      exact ⟨r, ENNReal.coe_pos.1 hx₂, le_rfl⟩
  have hlin : ∀ t,
      g t ≤ (x₂ : ℝ≥0∞) + ((x₂ / r : ℝ≥0) : ℝ≥0∞) * extendYoung Φ (g t) := fun t ↦ by
    cases g t with
    | top =>
      rw [extendYoung_top,
        ENNReal.mul_top (ENNReal.coe_ne_zero.2 (div_pos hx₂0 hr0).ne'), add_top]
    | coe u =>
      rcases le_total u x₂ with hle | hge
      · exact (ENNReal.coe_le_coe.2 hle).trans le_self_add
      · refine le_add_of_nonneg_of_le zero_le ?_
        have hu0 : 0 < u := hx₂0.trans_le hge
        have hscale : Φ x₂ ≤ ((x₂ / u : ℝ≥0) : ℝ≥0∞) * Φ u := by
          simpa [div_mul_cancel₀ x₂ hu0.ne'] using
            hΦ.map_mul_le (div_le_one_of_le₀ hge hu0.le) u
        have h1 : ((u / x₂ * r : ℝ≥0) : ℝ≥0∞) ≤ Φ u := by
          have h2 := mul_le_mul_of_nonneg_left (hr_le.trans hscale)
            (a := ((u / x₂ : ℝ≥0) : ℝ≥0∞)) zero_le
          have hc : (u / x₂ : ℝ≥0) * (x₂ / u) = 1 := by
            rw [div_mul_div_cancel₀ hx₂0.ne', div_self hu0.ne']
          rwa [← ENNReal.coe_mul, ← mul_assoc, ← ENNReal.coe_mul, hc, ENNReal.coe_one, one_mul]
            at h2
        rw [extendYoung_coe]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (a := ((x₂ / r : ℝ≥0) : ℝ≥0∞)) zero_le)
        rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
        have : x₂ / r * (u / x₂ * r) = u := by field_simp [hx₂0.ne', hr0.ne']
        exact this.symm.le
  calc ∫⁻ t, g t ∂P
      ≤ ∫⁻ t, ((x₂ : ℝ≥0∞) + ((x₂ / r : ℝ≥0) : ℝ≥0∞) * extendYoung Φ (g t)) ∂P :=
        lintegral_mono hlin
    _ = (x₂ : ℝ≥0∞) + ((x₂ / r : ℝ≥0) : ℝ≥0∞) * ∫⁻ t, extendYoung Φ (g t) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    _ < ∞ := ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top,
        ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 hJfin)⟩

/-- **Jensen's inequality for extended Young functions**: on a probability space `(α, P)`, for any
Young function `Φ` and `AEMeasurable` `g : α → ℝ≥0∞`,
`extendYoung Φ (∫⁻ t, g t ∂P) ≤ ∫⁻ t, extendYoung Φ (g t) ∂P`. -/
theorem IsYoungFunction.extendYoung_lintegral_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {P : Measure α} [IsProbabilityMeasure P] {g : α → ℝ≥0∞} (hg : AEMeasurable g P) :
    extendYoung Φ (∫⁻ t, g t ∂P) ≤ ∫⁻ t, extendYoung Φ (g t) ∂P := by
  set I := ∫⁻ t, g t ∂P
  set J := ∫⁻ t, extendYoung Φ (g t) ∂P
  rcases eq_or_ne J ∞ with hJtop | hJfin
  · rw [hJtop]; exact le_top
  have hF_lt_top : ∀ᵐ t ∂P, extendYoung Φ (g t) < ∞ :=
    ae_lt_top' (hΦ.measurable_extendYoung.comp_aemeasurable hg) hJfin
  have hg_lt_top : ∀ᵐ t ∂P, g t < ∞ := hF_lt_top.mono fun t ht ↦ by
    by_contra htop; rw [not_lt, top_le_iff] at htop; simp [htop] at ht
  have hI_lt_top : I < ∞ := lintegral_lt_top_of_extendYoung_lintegral_ne_top hΦ hJfin
  rcases eq_or_ne I 0 with hI0 | hI0
  · rw [hI0, extendYoung_zero hΦ.map_zero]; exact zero_le
  lift I to ℝ≥0 using hI_lt_top.ne with m hm
  have hm0 : 0 < m := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hI0)
  have hle_of_lt : ∀ a : ℝ≥0, 0 < a → a < m → Φ a ≤ J := by
    intro a ha0 ham
    have hex_b : ∃ b : ℝ≥0, a < b ∧ Φ b < ∞ := by
      by_contra! hall
      have hga : ∀ᵐ t ∂P, g t ≤ (a : ℝ≥0∞) := by
        filter_upwards [hg_lt_top, hF_lt_top] with t hgt hFt
        lift g t to ℝ≥0 using hgt.ne with u
        by_contra hgt'
        rw [not_le, ENNReal.coe_lt_coe] at hgt'
        rw [extendYoung_coe] at hFt
        exact hFt.not_ge (hall u hgt')
      have hIa : I ≤ (a : ℝ≥0∞) :=
        (lintegral_mono_ae hga).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
      rw [← hm] at hIa
      exact ham.not_ge (ENNReal.coe_le_coe.1 hIa)
    obtain ⟨b, hab, hFb_lt_top⟩ := hex_b
    have hFa_lt_top : Φ a < ∞ := (hΦ.monotone hab.le).trans_lt hFb_lt_top
    set S : Set ℝ := (fun u : ℝ≥0 ↦ ((Φ a).toReal - (Φ u).toReal) / ((a : ℝ) - u)) '' Iio a
    have hS_ne : S.Nonempty := ⟨_, ⟨0, ha0, rfl⟩⟩
    have hS_bdd : BddAbove S := ⟨((Φ b).toReal - (Φ a).toReal) / ((b : ℝ) - a), by
      rintro _ ⟨u, hu, rfl⟩; exact secant_le_secant_of_isYoungFunction hΦ hu hab hFb_lt_top⟩
    set k : ℝ := sSup S
    have hk_nonneg : 0 ≤ k := by
      refine le_trans ?_ (le_csSup hS_bdd ⟨0, ha0, rfl⟩)
      dsimp only
      have h0 : (Φ 0).toReal = 0 := by simp [hΦ.map_zero]
      rw [h0, NNReal.coe_zero, sub_zero, sub_zero]
      exact div_nonneg ENNReal.toReal_nonneg a.coe_nonneg
    have hsupp : ∀ x : ℝ≥0, Φ x < ∞ →
        (Φ a).toReal + k * ((x : ℝ) - a) ≤ (Φ x).toReal := fun x hFx ↦ by
      rcases lt_trichotomy x a with hxa | rfl | hax
      · have hax_pos : 0 < (a : ℝ) - x := by
          have : (x : ℝ) < a := by exact_mod_cast hxa
          linarith
        have hmul := (div_le_iff₀ hax_pos).1 (le_csSup hS_bdd ⟨x, hxa, rfl⟩)
        linarith
      · simp
      · have hxa_pos : 0 < (x : ℝ) - a := by
          have : (a : ℝ) < x := by exact_mod_cast hax
          linarith
        have hle : k ≤ ((Φ x).toReal - (Φ a).toReal) / ((x : ℝ) - a) :=
          csSup_le hS_ne (by
            rintro _ ⟨u, hu, rfl⟩; exact secant_le_secant_of_isYoungFunction hΦ hu hax hFx)
        have hmul := (le_div_iff₀ hxa_pos).1 hle
        linarith
    set k' : ℝ≥0 := ⟨k, hk_nonneg⟩
    have hk'_eq : ENNReal.ofReal k = (k' : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    have hae_ineq : ∀ᵐ t ∂P,
        Φ a + (k' : ℝ≥0∞) * g t ≤ extendYoung Φ (g t) + (k' : ℝ≥0∞) * (a : ℝ≥0∞) := by
      filter_upwards [hg_lt_top, hF_lt_top] with t hgt hFt
      lift g t to ℝ≥0 using hgt.ne with x
      rw [extendYoung_coe] at hFt ⊢
      have hR' : (Φ a).toReal + k * (x : ℝ) ≤ (Φ x).toReal + k * (a : ℝ) := by
        linarith [hsupp x hFt]
      have h1 : Φ a + (k' : ℝ≥0∞) * (x : ℝ≥0∞) =
          ENNReal.ofReal ((Φ a).toReal + k * (x : ℝ)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hk_nonneg x.coe_nonneg),
          ENNReal.ofReal_toReal hFa_lt_top.ne, ENNReal.ofReal_mul hk_nonneg,
          ENNReal.ofReal_coe_nnreal, hk'_eq]
      have h2 : Φ x + (k' : ℝ≥0∞) * (a : ℝ≥0∞) =
          ENNReal.ofReal ((Φ x).toReal + k * (a : ℝ)) := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hk_nonneg a.coe_nonneg),
          ENNReal.ofReal_toReal hFt.ne, ENNReal.ofReal_mul hk_nonneg,
          ENNReal.ofReal_coe_nnreal, hk'_eq]
      rw [h1, h2]
      exact ENNReal.ofReal_le_ofReal hR'
    have hint_ineq : Φ a + (k' : ℝ≥0∞) * (m : ℝ≥0∞) ≤ J + (k' : ℝ≥0∞) * (a : ℝ≥0∞) := by
      have h1 := lintegral_mono_ae hae_ineq
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_const_mul' _ _ ENNReal.coe_ne_top,
        lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at h1
      simpa [I, J, hm] using h1
    have hka_le : (k' : ℝ≥0∞) * (a : ℝ≥0∞) ≤ (k' : ℝ≥0∞) * (m : ℝ≥0∞) :=
      mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 ham.le) zero_le
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)).1
      ((add_le_add_right hka_le (Φ a)).trans hint_ineq)
  rw [extendYoung_coe]
  set aSeq : ℕ → ℝ≥0 := fun n ↦ m * (1 - (1 / ((n : ℝ≥0) + 2)))
  have ha_pos : ∀ n, 0 < aSeq n := fun n ↦ by
    refine mul_pos hm0 (tsub_pos_of_lt ?_)
    rw [one_div, inv_lt_one_iff₀]
    right
    exact_mod_cast (show (1 : ℕ) < n + 2 by omega)
  have ha_lt : ∀ n, aSeq n < m := fun n ↦ by
    have h1 : 1 - (1 / ((n : ℝ≥0) + 2)) < 1 := tsub_lt_self zero_lt_one (by positivity)
    exact (mul_lt_mul_of_pos_left h1 hm0).trans_eq (mul_one m)
  have htend_within : Tendsto aSeq atTop (𝓝[≤] m) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_sub_one_div_add_two m) (Eventually.of_forall fun n ↦ (ha_lt n).le)
  exact le_of_tendsto ((hΦ.continuousWithinAt_Iic m).tendsto.comp htend_within)
    (Eventually.of_forall fun n ↦ hle_of_lt (aSeq n) (ha_pos n) (ha_lt n))

/-- **Sharp (constant-one) Generalized Minkowski Integral Inequality for `eLuxemburgNormENN`** on
s-finite product spaces `(α, μ) × (β, ν)` for any Young function `Φ`. -/
theorem eLuxemburgNormENN_lintegral_le {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {F : α → β → ℝ≥0∞}
    (hF : AEMeasurable (Function.uncurry F) (μ.prod ν)) :
    eLuxemburgNormENN Φ (fun x ↦ ∫⁻ y, F x y ∂ν) μ ≤
      ∫⁻ y, eLuxemburgNormENN Φ (fun x ↦ F x y) μ ∂ν := by
  set n : β → ℝ≥0∞ := fun y ↦ eLuxemburgNormENN Φ (fun x ↦ F x y) μ
  set R : ℝ≥0∞ := ∫⁻ y, n y ∂ν
  have hn_meas : AEMeasurable n ν := aemeasurable_eLuxemburgNormENN_prod_left hΦ hF
  rcases eq_or_ne R ∞ with hRtop | hRfin
  · rw [hRtop]; exact le_top
  set G : α → β → ℝ≥0∞ := Function.curry (hF.mk _)
  have hG_meas : Measurable (Function.uncurry G) := by simpa [G] using hF.measurable_mk
  have hFG_prod : ∀ᵐ p ∂μ.prod ν, Function.uncurry F p = Function.uncurry G p := hF.ae_eq_mk
  have hFG_y : ∀ᵐ y ∂ν, (fun x ↦ F x y) =ᵐ[μ] fun x ↦ G x y :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hFG_prod)
  have hF_meas_y : ∀ᵐ y ∂ν, AEMeasurable (fun x ↦ F x y) μ :=
    hFG_y.mono fun _ hy ↦ (hG_meas.comp measurable_prodMk_right).aemeasurable.congr hy.symm
  rcases eq_or_ne R 0 with hR0 | hR0
  · have hn0 : n =ᵐ[ν] 0 := (lintegral_eq_zero_iff' hn_meas).1 hR0
    have hG_zero_y : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, G x y = 0 := by
      filter_upwards [hn0, hF_meas_y, hFG_y] with y hy0 hFy hFGy
      exact ((eLuxemburgNormENN_eq_zero_iff hΦ hFy).1 hy0).mp
        (hFGy.mono fun _ hxe hx0 ↦ hxe.symm.trans hx0)
    have hG_prod0 : ∀ᵐ p ∂μ.prod ν, Function.uncurry G p = 0 := by
      have hswap_meas : MeasurableSet {p : β × α | Function.uncurry G p.swap = 0} :=
        (hG_meas.comp measurable_swap) (measurableSet_singleton 0)
      have hswap : ∀ᵐ p ∂ν.prod μ, Function.uncurry G p.swap = 0 :=
        (Measure.ae_prod_iff_ae_ae hswap_meas).2 hG_zero_y
      simpa using Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap
    have hF_prod0 : ∀ᵐ p ∂μ.prod ν, Function.uncurry F p = 0 :=
      hFG_prod.mp (hG_prod0.mono fun _ hG0 hFG ↦ hFG.trans hG0)
    have hG0 : (fun x ↦ ∫⁻ y, F x y ∂ν) =ᵐ[μ] 0 :=
      (Measure.ae_ae_of_ae_prod hF_prod0).mono fun _ hx ↦ by simpa using lintegral_congr_ae hx
    rw [eLuxemburgNormENN_congr_ae hG0, eLuxemburgNormENN_zero hΦ.map_zero]
    exact zero_le
  have hR_lt_top : R < ∞ := lt_top_iff_ne_top.2 hRfin
  have hn_lt_top : ∀ᵐ y ∂ν, n y < ∞ := ae_lt_top' hn_meas hRfin
  lift R to ℝ≥0 using hRfin with r hr
  have hr0 : 0 < r := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hR0)
  set w : β → ℝ≥0∞ := fun y ↦ n y / (r : ℝ≥0∞)
  have hw_meas : AEMeasurable w ν := hn_meas.div_const _
  set P : Measure β := ν.withDensity w
  have hP_univ : P univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    simp_rw [w, div_eq_mul_inv]
    rw [lintegral_mul_const'' _ hn_meas, show (∫⁻ a, n a ∂ν) = (r : ℝ≥0∞) from hr.symm,
      ENNReal.mul_inv_cancel (ENNReal.coe_ne_zero.2 hr0.ne') ENNReal.coe_ne_top]
  have _ : IsProbabilityMeasure P := ⟨hP_univ⟩
  set n' : β → ℝ≥0∞ := hn_meas.mk n
  have hn'_meas : Measurable n' := hn_meas.measurable_mk
  have hnn' : n =ᵐ[ν] n' := hn_meas.ae_eq_mk
  set s' : Set β := {y | n' y ≠ 0 ∧ n' y ≠ ∞}
  have hs'_meas : MeasurableSet s' :=
    (hn'_meas (measurableSet_singleton 0)).compl.inter (hn'_meas (measurableSet_singleton ∞)).compl
  set H : α → β → ℝ≥0∞ := fun x y ↦ if y ∈ s' then G x y / n' y else 0
  have hH_meas : Measurable (Function.uncurry H) :=
    (hG_meas.div (hn'_meas.comp measurable_snd)).ite (measurable_snd hs'_meas) measurable_const
  have hG_zero_off : ∀ᵐ p ∂μ.prod ν, p.2 ∉ s' → Function.uncurry G p = 0 := by
    have hswap_ae : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, y ∉ s' → G x y = 0 := by
      filter_upwards [hnn', hn_lt_top, hF_meas_y, hFG_y] with y hy_eq hy_top hFy hFGy
      by_cases hys : y ∈ s'
      · exact Eventually.of_forall fun _ h ↦ (h hys).elim
      · have hn_zero : n y = 0 := by
          simp only [s', mem_ofPred_eq, not_and_or, not_not] at hys
          rcases hys with h0 | htop
          · exact hy_eq.trans h0
          · exact ((hy_eq.symm ▸ hy_top).ne htop).elim
        exact ((eLuxemburgNormENN_eq_zero_iff hΦ hFy).1 hn_zero).mp
          (hFGy.mono fun _ hxe hx0 _ ↦ hxe.symm.trans hx0)
    have hset : MeasurableSet {p : β × α | p.1 ∉ s' → G p.2 p.1 = 0} := by
      have heq : {p : β × α | p.1 ∉ s' → G p.2 p.1 = 0} =
          (Prod.fst ⁻¹' s') ∪ ((fun p : β × α ↦ G p.2 p.1) ⁻¹' {0}) := by
        ext p; simp [imp_iff_not_or]
      rw [heq]
      exact (measurable_fst hs'_meas).union
        ((hG_meas.comp measurable_swap) (measurableSet_singleton 0))
    exact (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hset).2 hswap_ae)).mono fun _ hp ↦ hp
  have hInt_eq : (fun x ↦ (∫⁻ y, F x y ∂ν) / (r : ℝ≥0∞)) =ᵐ[μ] fun x ↦ ∫⁻ y, H x y ∂P := by
    filter_upwards [Measure.ae_ae_of_ae_prod hFG_prod, Measure.ae_ae_of_ae_prod hG_zero_off]
      with x hxFG hxoff
    have hP_eq : ∫⁻ y, H x y ∂P = ∫⁻ y, w y * H x y ∂ν := by
      simpa [P] using lintegral_withDensity_eq_lintegral_mul₀' hw_meas
        (hH_meas.comp measurable_prodMk_left).aemeasurable
    rw [hP_eq, div_eq_mul_inv,
      ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hr0.ne'))]
    refine lintegral_congr_ae ?_
    filter_upwards [hxFG, hxoff, hnn'] with y hyFG hyoff hyn
    have hyFG' : F x y = G x y := hyFG
    have hyoff' : y ∉ s' → G x y = 0 := hyoff
    by_cases hys : y ∈ s'
    · simp only [H, hys, ↓reduceIte, w, div_eq_mul_inv]
      rw [hyFG', hyn]
      calc G x y * (r : ℝ≥0∞)⁻¹
          = (n' y * (n' y)⁻¹) * G x y * (r : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel hys.1 hys.2, one_mul]
        _ = n' y * (r : ℝ≥0∞)⁻¹ * (G x y * (n' y)⁻¹) := by ring
    · simp only [H, hys, ↓reduceIte, mul_zero]
      rw [hyFG', hyoff' hys, zero_mul]
  rw [eLuxemburgNormENN_le_coe_iff hΦ hF.lintegral_prod_right hr0]
  have h1 : ∫⁻ x, extendYoung Φ ((∫⁻ y, F x y ∂ν) / (r : ℝ≥0∞)) ∂μ =
      ∫⁻ x, extendYoung Φ (∫⁻ y, H x y ∂P) ∂μ :=
    lintegral_congr_ae (hInt_eq.mono fun _ hx ↦ congrArg (extendYoung Φ) hx)
  rw [h1]
  have h2 : ∫⁻ x, extendYoung Φ (∫⁻ y, H x y ∂P) ∂μ ≤
      ∫⁻ x, ∫⁻ y, extendYoung Φ (H x y) ∂P ∂μ :=
    lintegral_mono fun _ ↦
      hΦ.extendYoung_lintegral_le (hH_meas.comp measurable_prodMk_left).aemeasurable
  refine h2.trans ?_
  have hFH_meas : AEMeasurable (Function.uncurry fun x y ↦ extendYoung Φ (H x y)) (μ.prod P) :=
    (hΦ.measurable_extendYoung.comp hH_meas).aemeasurable
  rw [lintegral_lintegral_swap hFH_meas]
  have hinner_le : ∀ᵐ y ∂P, ∫⁻ x, extendYoung Φ (H x y) ∂μ ≤ 1 := by
    have hnu : ∀ᵐ y ∂ν, ∫⁻ x, extendYoung Φ (H x y) ∂μ ≤ 1 := by
      filter_upwards [hnn', hF_meas_y, hFG_y] with y hy_eq hFy hFGy
      by_cases hys : y ∈ s'
      · have hn0 : n y ≠ 0 := by rw [hy_eq]; exact hys.1
        have hntop : n y ≠ ∞ := by rw [hy_eq]; exact hys.2
        have hcongr : (fun x ↦ extendYoung Φ (H x y)) =ᵐ[μ]
            fun x ↦ extendYoung Φ (F x y / n y) :=
          hFGy.mono fun _ hx ↦ by simp [H, hys, hx, hy_eq]
        rw [lintegral_congr_ae hcongr]
        exact lintegral_div_eLuxemburgNormENN_le_one hΦ hFy hn0 hntop
      · simp [H, hys, extendYoung_zero hΦ.map_zero]
    exact (withDensity_absolutelyContinuous ν w).ae_le hnu
  calc ∫⁻ y, ∫⁻ x, extendYoung Φ (H x y) ∂μ ∂P
      ≤ ∫⁻ _ : β, (1 : ℝ≥0∞) ∂P := lintegral_mono_ae hinner_le
    _ = 1 := by rw [lintegral_const, measure_univ, mul_one]

/-- **Sharp (constant-one) Generalized Minkowski Integral Inequality for Bochner integrals**:
for any Young function `Φ`, s-finite measures `μ, ν`, normed space `E` over `ℝ`, and jointly
`AEStronglyMeasurable` `F : α × β → E`,
`eLuxemburgNorm Φ (fun x ↦ ∫ y, F (x, y) ∂ν) μ ≤ ∫⁻ y, eLuxemburgNorm Φ (fun x ↦ F (x, y)) μ ∂ν`. -/
theorem eLuxemburgNorm_integral_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {F : α × β → E} (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eLuxemburgNorm Φ (fun x ↦ ∫ y, F (x, y) ∂ν) μ ≤
      ∫⁻ y, eLuxemburgNorm Φ (fun x ↦ F (x, y)) μ ∂ν := by
  rw [← eLuxemburgNormENN_enorm_eq]
  simp_rw [← eLuxemburgNormENN_enorm_eq Φ (fun x ↦ F (x, _)) μ]
  have hmono : eLuxemburgNormENN Φ (fun x ↦ ‖∫ y, F (x, y) ∂ν‖ₑ) μ ≤
      eLuxemburgNormENN Φ (fun x ↦ ∫⁻ y, ‖F (x, y)‖ₑ ∂ν) μ :=
    eLuxemburgNormENN_mono_ae hΦ (Eventually.of_forall fun _ ↦ eNorm_integral_le_lintegral_eNorm _)
  exact hmono.trans (eLuxemburgNormENN_lintegral_le hΦ (F := fun x y ↦ ‖F (x, y)‖ₑ) hF.eNorm)

/-- **Factor-2 Generalized Minkowski Integral Inequality** (matching Korobenko–Milshstein–Yong
Lemma 2.8). -/
theorem eLuxemburgNorm_integral_le_two_mul [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {F : α × β → E} (hF : AEStronglyMeasurable F (μ.prod ν)) :
    eLuxemburgNorm Φ (fun x ↦ ∫ y, F (x, y) ∂ν) μ ≤
      2 * ∫⁻ y, eLuxemburgNorm Φ (fun x ↦ F (x, y)) μ ∂ν :=
  (eLuxemburgNorm_integral_le hΦ hF).trans
    (le_mul_of_one_le_left zero_le one_le_two)

end JensenAndMinkowski

section Witnesses

/-- Positive nontrivial witness on `(Icc (0 : ℝ) 1, volume)`: `eLuxemburgNormENN` distinguishes
the constant function `⊤` (norm `⊤`) from `0` (norm `0`). -/
theorem eLuxemburgNormENN_top_ne_zero_Icc :
    eLuxemburgNormENN (powerYoung 2) (fun _ : ℝ ↦ (⊤ : ℝ≥0∞)) (volume.restrict (Icc (0 : ℝ) 1)) =
        ⊤ ∧
      eLuxemburgNormENN (powerYoung 2) (0 : ℝ → ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) 1)) = 0 := by
  have hΦ := isYoungFunction_powerYoung (p := 2) (by norm_num)
  refine ⟨?_, eLuxemburgNormENN_zero hΦ.map_zero _⟩
  rw [eLuxemburgNormENN_powerYoung (p := 2) (by norm_num) aemeasurable_const]
  have hvol : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp
  rw [lintegral_const, ENNReal.top_rpow_of_pos (by norm_num), hvol, mul_one,
    ENNReal.top_rpow_of_pos (by norm_num)]

/-- Sharpness witness for constant `1` in `eLuxemburgNorm_integral_le`: for `F (x, y) = 1` on
`[0, 1] × [0, 1]` and `Φ = powerYoung 2`, both sides equal `1`. -/
theorem eLuxemburgNorm_integral_sharp_const_one :
    eLuxemburgNorm (powerYoung 2)
        (fun _ : ℝ ↦ ∫ _ : ℝ, (1 : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)))
        (volume.restrict (Icc (0 : ℝ) 1)) =
      ∫⁻ _ : ℝ, eLuxemburgNorm (powerYoung 2) (fun _ : ℝ ↦ (1 : ℝ))
        (volume.restrict (Icc (0 : ℝ) 1)) ∂(volume.restrict (Icc (0 : ℝ) 1)) ∧
    eLuxemburgNorm (powerYoung 2)
        (fun _ : ℝ ↦ ∫ _ : ℝ, (1 : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)))
        (volume.restrict (Icc (0 : ℝ) 1)) = 1 := by
  have hvol : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp
  have h1 : eLuxemburgNorm (powerYoung 2) (fun _ : ℝ ↦ (1 : ℝ))
      (volume.restrict (Icc (0 : ℝ) 1)) = 1 := by
    rw [eLuxemburgNorm_const_one (isInvertibleYoung_powerYoung (by norm_num)), hvol, inv_one,
      youngInvENN_powerYoung (by norm_num), ENNReal.one_rpow, inv_one]
  have hint : ∫ _ : ℝ, (1 : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1 := by
    rw [integral_const, smul_eq_mul, mul_one, measureReal_def, hvol, ENNReal.toReal_one]
  simp only [hint, h1, lintegral_const, hvol, mul_one, and_self]

end Witnesses

end MeasureTheory
