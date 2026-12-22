module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Extended Young Functions, Legendre–Fenchel Complements, Orlicz Modulars, and Luxemburg Seminorms

For an arbitrary measure space `(α, μ)` and a seminormed group `E`, Orlicz spaces unify `Lᵖ(μ)`
(`1 ≤ p < ∞`), `L^∞(μ)`, and exponential integrability classes via extended convex gauges
`Φ : ℝ≥0 → ℝ≥0∞` (`[0, ∞) → [0, ∞]`), developing Legendre–Fenchel duality, Luxemburg seminorms,
the Orlicz–Hölder inequality, global `Δ₂` modular equivalence, and `expYoung` separation.

## Main declarations

* `MeasureTheory.IsYoungFunction`, `MeasureTheory.youngComplement`, `MeasureTheory.powerYoung`,
  `MeasureTheory.barrierYoung`, `MeasureTheory.expYoung`, `MeasureTheory.orliczModular`,
  `MeasureTheory.eLuxemburgNorm`, `MeasureTheory.MemOrlicz`, `MeasureTheory.SatisfiesDelta2`,
  `MeasureTheory.orliczSubmodule`, `MeasureTheory.expSeparationProfile`.
* `MeasureTheory.IsYoungFunction.map_mul_le`, `MeasureTheory.IsYoungFunction.monotone`,
  `MeasureTheory.IsYoungFunction.measurable`, `MeasureTheory.IsYoungFunction.tendsto_atTop`,
  `MeasureTheory.mul_le_add_youngComplement`, `MeasureTheory.IsYoungFunction.youngComplement`,
  `MeasureTheory.isYoungFunction_powerYoung`, `MeasureTheory.isYoungFunction_barrierYoung`,
  `MeasureTheory.isYoungFunction_expYoung`, `MeasureTheory.youngComplement_barrierYoung`,
  `MeasureTheory.youngComplement_powerYoung_one`.
* `MeasureTheory.eLuxemburgNorm_le_coe_iff`, `MeasureTheory.eLuxemburgNorm_le_one_iff`,
  `MeasureTheory.lintegral_div_eLuxemburgNorm_le_one`, `MeasureTheory.eLuxemburgNorm_eq_zero_iff`,
  `MeasureTheory.eLuxemburgNorm_eq_zero_iff_ae_eq_zero`, `MeasureTheory.eLuxemburgNorm_add_le`,
  `MeasureTheory.eLuxemburgNorm_const_smul`, `MeasureTheory.eLuxemburgNorm_powerYoung`,
  `MeasureTheory.memOrlicz_powerYoung_iff`, `MeasureTheory.eLuxemburgNorm_barrierYoung`,
  `MeasureTheory.memOrlicz_barrierYoung_iff`.
* `MeasureTheory.lintegral_enorm_mul_le_two_mul_eLuxemburgNorm`,
  `MeasureTheory.eLuxemburgNorm_lt_top_of_orliczModular_lt_top`,
  `MeasureTheory.eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top`,
  `MeasureTheory.eLuxemburgNorm_lt_top_iff_orliczModular_lt_top`,
  `MeasureTheory.memOrlicz_iff_orliczModular_lt_top`, `MeasureTheory.satisfiesDelta2_powerYoung`,
  `MeasureTheory.not_satisfiesDelta2_expYoung`,
  `MeasureTheory.orliczModular_expYoung_expSeparationProfile_lt_top`,
  `MeasureTheory.orliczModular_expYoung_two_smul_expSeparationProfile_eq_top`.

## References

* Rabab Elarabi, Mouhssine El-Arabi, Mohamed Rhoudaf, *Certain properties of Generalization of
  $L^p-$Spaces for $0 < p < 1$*, arXiv:2205.10633 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section YoungFunctions

/-- An extended function `Φ : ℝ≥0 → ℝ≥0∞` (`[0, ∞) → [0, ∞]`) is a *Young function* if `Φ 0 = 0`,
`Φ` is convex on `ℝ≥0`, `Φ` is left-continuous (`ContinuousWithinAt Φ (Set.Iic x) x` for all `x`),
`∃ x₁ > 0, Φ x₁ < ∞`, and `∃ x₂, 0 < Φ x₂`. -/
def IsYoungFunction (Φ : ℝ≥0 → ℝ≥0∞) : Prop :=
  Φ 0 = 0 ∧ (∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      Φ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * Φ a + (t₂ : ℝ≥0∞) * Φ b) ∧
    (∀ x : ℝ≥0, ContinuousWithinAt Φ (Iic x) x) ∧
    ((∃ x₁ : ℝ≥0, 0 < x₁ ∧ Φ x₁ < ∞) ∧ ∃ x₂ : ℝ≥0, 0 < Φ x₂)

/-- Simp/grind equivalence characterization of `MeasureTheory.IsYoungFunction`. -/
@[simp, grind =] theorem isYoungFunction_iff {Φ : ℝ≥0 → ℝ≥0∞} : IsYoungFunction Φ ↔
    Φ 0 = 0 ∧ (∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 → Φ (t₁ * a + t₂ * b) ≤ t₁ * Φ a + t₂ * Φ b) ∧
      (∀ x : ℝ≥0, ContinuousWithinAt Φ (Iic x) x) ∧
      ((∃ x₁ > 0, Φ x₁ < ∞) ∧ ∃ x₂, 0 < Φ x₂) := Iff.rfl

/-- Every Young function vanishes at `0`. -/
theorem IsYoungFunction.map_zero {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) : Φ 0 = 0 := hΦ.1

/-- Convexity inequality for a Young function `Φ` on `ℝ≥0`. -/
theorem IsYoungFunction.convex_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {a b t₁ t₂ : ℝ≥0} (ht : t₁ + t₂ = 1) :
    Φ (t₁ * a + t₂ * b) ≤ (t₁ : ℝ≥0∞) * Φ a + (t₂ : ℝ≥0∞) * Φ b := hΦ.2.1 a b t₁ t₂ ht

/-- Left-continuity of a Young function `Φ` at any `x : ℝ≥0`. -/
theorem IsYoungFunction.continuousWithinAt_Iic {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (x : ℝ≥0) : ContinuousWithinAt Φ (Iic x) x := hΦ.2.2.1 x

/-- Every Young function takes a finite value at some strictly positive point. -/
theorem IsYoungFunction.exists_lt_top {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    ∃ x₁ : ℝ≥0, 0 < x₁ ∧ Φ x₁ < ∞ := hΦ.2.2.2.1

/-- Every Young function takes a strictly positive value at some point of `ℝ≥0`. -/
theorem IsYoungFunction.exists_pos {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    ∃ x₂ : ℝ≥0, 0 < Φ x₂ := hΦ.2.2.2.2

/-- The *Legendre–Fenchel complementary function*
`youngComplement Φ s = ⨆ t : ℝ≥0, (t * s - Φ t)`. -/
def youngComplement (Φ : ℝ≥0 → ℝ≥0∞) (s : ℝ≥0) : ℝ≥0∞ := ⨆ t : ℝ≥0, ((t : ℝ≥0∞) * (s : ℝ≥0∞) - Φ t)

/-- Definitional unfolding of `MeasureTheory.youngComplement`. -/
theorem youngComplement_def (Φ : ℝ≥0 → ℝ≥0∞) :
    youngComplement Φ = fun s : ℝ≥0 ↦ ⨆ t : ℝ≥0, ((t : ℝ≥0∞) * (s : ℝ≥0∞) - Φ t) := (rfl)

/-- Pointwise evaluation of `MeasureTheory.youngComplement`. -/
@[simp, grind =] theorem youngComplement_apply (Φ : ℝ≥0 → ℝ≥0∞) (s : ℝ≥0) :
    youngComplement Φ s = ⨆ t : ℝ≥0, ((t : ℝ≥0∞) * (s : ℝ≥0∞) - Φ t) := (rfl)

/-- At `0`, the Legendre–Fenchel complement `youngComplement Φ` vanishes. -/
theorem youngComplement_zero_apply (Φ : ℝ≥0 → ℝ≥0∞) : youngComplement Φ 0 = 0 := by
  simp [youngComplement_apply]

/-- The *power Young function* `Φ_p(t) = t ^ p` on `ℝ≥0` valued in `ℝ≥0∞`. -/
def powerYoung (p : ℝ) (t : ℝ≥0) : ℝ≥0∞ := (t : ℝ≥0∞) ^ p

/-- Definitional unfolding of `MeasureTheory.powerYoung`. -/
theorem powerYoung_def (p : ℝ) : powerYoung p = fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ p := (rfl)

/-- Pointwise evaluation of `MeasureTheory.powerYoung`. -/
@[simp, grind =]
theorem powerYoung_apply (p : ℝ) (t : ℝ≥0) : powerYoung p t = (t : ℝ≥0∞) ^ p := (rfl)

/-- The *barrier Young function* `Φ_∞(t)`, equal to `0` on `[0, 1]` and `∞` on `(1, ∞)`. -/
def barrierYoung (t : ℝ≥0) : ℝ≥0∞ := if t ≤ 1 then 0 else ∞

/-- Definitional unfolding of `MeasureTheory.barrierYoung`. -/
theorem barrierYoung_def : barrierYoung = fun t : ℝ≥0 ↦ if t ≤ 1 then 0 else ∞ := (rfl)

/-- Pointwise evaluation of `MeasureTheory.barrierYoung`. -/
@[simp, grind =]
theorem barrierYoung_apply (t : ℝ≥0) : barrierYoung t = if t ≤ 1 then 0 else ∞ := (rfl)

/-- The *exponential Young function* `Φ_exp(t) = exp t - 1` on `ℝ≥0` valued in `ℝ≥0∞`. -/
def expYoung (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (t : ℝ) - 1)

/-- Definitional unfolding of `MeasureTheory.expYoung`. -/
theorem expYoung_def : expYoung = fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (t : ℝ) - 1) := (rfl)

/-- Pointwise evaluation of `MeasureTheory.expYoung`. -/
@[simp, grind =]
theorem expYoung_apply (t : ℝ≥0) : expYoung t = ENNReal.ofReal (Real.exp (t : ℝ) - 1) := (rfl)

/-- **Star-shaped scaling for Young functions**: `Φ (θ * x) ≤ θ * Φ x` for `θ ≤ 1`. -/
theorem IsYoungFunction.map_mul_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {θ : ℝ≥0} (hθ : θ ≤ 1) (x : ℝ≥0) : Φ (θ * x) ≤ (θ : ℝ≥0∞) * Φ x := by
  simpa [hΦ.map_zero] using hΦ.convex_le (a := x) (b := 0) (add_tsub_cancel_of_le hθ)

/-- Every Young function is monotone increasing on `ℝ≥0`. -/
theorem IsYoungFunction.monotone {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) : Monotone Φ := by
  intro x y hxy
  rcases eq_or_ne y 0 with rfl | hy
  · rw [nonpos_iff_eq_zero.1 hxy]
  · have hθ : x / y ≤ 1 := div_le_one_of_le₀ hxy zero_le
    exact (div_mul_cancel₀ x hy ▸ hΦ.map_mul_le hθ y).trans
      ((mul_le_mul_of_nonneg_right (ENNReal.coe_le_one_iff.2 hθ) zero_le).trans_eq (one_mul _))

/-- Every Young function is Borel measurable on `ℝ≥0`. -/
@[fun_prop]
theorem IsYoungFunction.measurable {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) : Measurable Φ :=
  hΦ.monotone.measurable

private lemma exists_pos_and_coe_le_of_isYoungFunction {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    ∃ x₂ r : ℝ≥0, 0 < x₂ ∧ 0 < r ∧ (r : ℝ≥0∞) ≤ Φ x₂ := by
  obtain ⟨x₂, hx₂⟩ := hΦ.exists_pos
  have hx₂_pos : 0 < x₂ := by
    by_contra! hle; exact lt_irrefl 0 ((nonpos_iff_eq_zero.1 hle ▸ hΦ.map_zero) ▸ hx₂)
  rcases eq_or_ne (Φ x₂) ∞ with htop | hfin
  · exact ⟨x₂, 1, hx₂_pos, zero_lt_one, htop ▸ le_top⟩
  · lift Φ x₂ to ℝ≥0 using hfin with r hr
    exact ⟨x₂, r, hx₂_pos, ENNReal.coe_pos.1 hx₂, hr.le⟩

private lemma mul_coe_le_of_isYoungFunction {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {x₂ y r : ℝ≥0} (hx₂ : 0 < x₂) (hyx₂ : x₂ ≤ y) (hr : (r : ℝ≥0∞) ≤ Φ x₂) :
    ((y / x₂ * r : ℝ≥0) : ℝ≥0∞) ≤ Φ y := by
  have hy0 : 0 < y := hx₂.trans_le hyx₂
  have hscale : Φ x₂ ≤ ((x₂ / y : ℝ≥0) : ℝ≥0∞) * Φ y := by
    simpa [div_mul_cancel₀ x₂ hy0.ne'] using hΦ.map_mul_le (div_le_one_of_le₀ hyx₂ hy0.le) y
  have h2 : ((y / x₂ : ℝ≥0) : ℝ≥0∞) * (r : ℝ≥0∞) ≤
      ((y / x₂ : ℝ≥0) : ℝ≥0∞) * (((x₂ / y : ℝ≥0) : ℝ≥0∞) * Φ y) :=
    mul_le_mul_of_nonneg_left (hr.trans hscale) zero_le
  have hcancel : (y / x₂ : ℝ≥0) * (x₂ / y) = 1 := by
    rw [div_mul_div_cancel₀ hx₂.ne', div_self hy0.ne']
  rwa [← ENNReal.coe_mul, ← mul_assoc, ← ENNReal.coe_mul, hcancel, ENNReal.coe_one, one_mul] at h2

/-- **Coercivity of Young functions**: `Tendsto Φ atTop (𝓝 ∞)`. -/
theorem IsYoungFunction.tendsto_atTop {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    Tendsto Φ atTop (𝓝 ∞) := by
  obtain ⟨x₂, c, hx₂_pos, hc0, hc_le⟩ := exists_pos_and_coe_le_of_isYoungFunction hΦ
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M
  filter_upwards [eventually_ge_atTop (max x₂ ((M + 1) * x₂ / c))] with y hy
  have hyM : (M + 1) * x₂ ≤ y * c := (div_le_iff₀ hc0).1 ((le_max_right _ _).trans hy)
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ((lt_add_one M).trans_le
    (by rwa [div_mul_eq_mul_div, le_div_iff₀ hx₂_pos])))
    (mul_coe_le_of_isYoungFunction hΦ hx₂_pos ((le_max_left _ _).trans hy) hc_le)

/-- **Young's inequality**: `(t : ℝ≥0∞) * (s : ℝ≥0∞) ≤ Φ t + youngComplement Φ s`. -/
theorem mul_le_add_youngComplement (Φ : ℝ≥0 → ℝ≥0∞) (t s : ℝ≥0) :
    (t : ℝ≥0∞) * (s : ℝ≥0∞) ≤ Φ t + youngComplement Φ s := by
  rw [add_comm, ← tsub_le_iff_right, youngComplement_apply]
  exact le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * (s : ℝ≥0∞) - Φ u) t

/-- For any profile `Φ : ℝ≥0 → ℝ≥0∞`, `youngComplement Φ` is monotone increasing. -/
theorem monotone_youngComplement (Φ : ℝ≥0 → ℝ≥0∞) : Monotone (youngComplement Φ) :=
  fun _ _ huv ↦ iSup_mono fun _ ↦
    tsub_le_tsub_right (mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 huv) zero_le) _

/-- **Stability of Young functions under Legendre–Fenchel conjugation.** -/
theorem IsYoungFunction.youngComplement {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) :
    IsYoungFunction (MeasureTheory.youngComplement Φ) := by
  refine ⟨youngComplement_zero_apply Φ, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro a b t₁ t₂ ht
    rw [youngComplement_apply, iSup_le_iff]; intro t
    have ht1 : (t₁ : ℝ≥0∞) + (t₂ : ℝ≥0∞) = 1 := by exact_mod_cast ht
    refine (?_ : _ ≤ (t₁ : ℝ≥0∞) * (_ - Φ t) + (t₂ : ℝ≥0∞) * (_ - Φ t)).trans
      (by gcongr <;> exact le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * _ - Φ u) t)
    rcases eq_or_ne (Φ t) ∞ with htop | _
    · simp [htop]
    refine tsub_le_iff_right.2 ?_
    calc (t : ℝ≥0∞) * ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞)
        = (t₁ : ℝ≥0∞) * ((t : ℝ≥0∞) * a) + (t₂ : ℝ≥0∞) * ((t : ℝ≥0∞) * b) := by push_cast; ring
      _ ≤ (t₁ : ℝ≥0∞) * (((t : ℝ≥0∞) * a - Φ t) + Φ t) +
            (t₂ : ℝ≥0∞) * (((t : ℝ≥0∞) * b - Φ t) + Φ t) := by gcongr <;> exact le_tsub_add
      _ = ((t₁ : ℝ≥0∞) * ((t : ℝ≥0∞) * a - Φ t) + (t₂ : ℝ≥0∞) * ((t : ℝ≥0∞) * b - Φ t)) +
            ((t₁ : ℝ≥0∞) + (t₂ : ℝ≥0∞)) * Φ t := by ring
      _ = _ := by rw [ht1, one_mul]
  · intro x
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · rw [youngComplement_apply, lt_iSup_iff] at hc
      obtain ⟨t, ht⟩ := hc
      have hcont : Continuous (fun y : ℝ≥0 ↦ (t : ℝ≥0∞) * (y : ℝ≥0∞) - Φ t) := by
        rcases eq_or_ne (Φ t) ∞ with htop | hfin
        · simp only [htop, ENNReal.sub_top]; exact continuous_const
        · lift Φ t to ℝ≥0 using hfin with r
          have hfn : (fun y : ℝ≥0 ↦ (t : ℝ≥0∞) * (y : ℝ≥0∞) - (r : ℝ≥0∞)) =
              fun y : ℝ≥0 ↦ ((t * y - r : ℝ≥0) : ℝ≥0∞) := by
            ext y; rw [← ENNReal.coe_mul, ← ENNReal.coe_sub]
          rw [hfn]; exact ENNReal.continuous_coe.comp (by fun_prop)
      filter_upwards [nhdsWithin_le_nhds (hcont.tendsto x (Ioi_mem_nhds ht))] with y hy
      exact lt_of_lt_of_le hy (le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * (y : ℝ≥0∞) - Φ u) t)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (monotone_youngComplement Φ hy).trans_lt hc
  · obtain ⟨x₂, r, hx₂_pos, hr0, hr_le⟩ := exists_pos_and_coe_le_of_isYoungFunction hΦ
    refine ⟨r / x₂, div_pos hr0 hx₂_pos, lt_of_le_of_lt ?_ (ENNReal.coe_lt_top (r := r))⟩
    rw [youngComplement_apply, iSup_le_iff]; intro t
    rcases le_total t x₂ with hle | hge
    · exact tsub_le_self.trans (by
        rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
        exact (mul_le_mul_of_nonneg_right hle zero_le).trans_eq (mul_div_cancel₀ r hx₂_pos.ne'))
    · have h2 := mul_coe_le_of_isYoungFunction hΦ hx₂_pos hge hr_le
      have hswap : t / x₂ * r = t * (r / x₂) := by rw [div_mul_eq_mul_div, mul_div_assoc]
      rw [hswap, ENNReal.coe_mul] at h2; simp [tsub_eq_zero_of_le h2]
  · obtain ⟨x₁, hx₁_pos, hx₁_lt⟩ := hΦ.exists_lt_top
    lift Φ x₁ to ℝ≥0 using hx₁_lt.ne with m hm
    refine ⟨(m + 1) / x₁,
      lt_of_lt_of_le (b := (x₁ : ℝ≥0∞) * (((m + 1) / x₁ : ℝ≥0) : ℝ≥0∞) - Φ x₁) ?_
        (le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (((m + 1) / x₁ : ℝ≥0) : ℝ≥0∞) - Φ t) x₁)⟩
    rw [← hm, ← ENNReal.coe_mul, mul_div_cancel₀ _ hx₁_pos.ne', ← ENNReal.coe_sub,
      add_tsub_cancel_left, ENNReal.coe_one]
    exact zero_lt_one

/-- For every `1 ≤ p < ∞`, `powerYoung p` (`t ↦ t ^ p`) is a Young function. -/
theorem isYoungFunction_powerYoung {p : ℝ} (hp : 1 ≤ p) : IsYoungFunction (powerYoung p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine ⟨by simp [ENNReal.zero_rpow_of_pos hp0], ?_, fun x ↦
      (ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe).continuousWithinAt,
      ⟨⟨1, zero_lt_one, by simp [ENNReal.one_lt_top]⟩, ⟨1, by simp⟩⟩⟩
  intro a b t₁ t₂ ht
  have hc := (convexOn_rpow hp).2 (mem_Ici.2 a.coe_nonneg) (mem_Ici.2 b.coe_nonneg)
    t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht)
  simp only [smul_eq_mul] at hc
  simp only [powerYoung_apply, ← ENNReal.coe_rpow_of_nonneg _ hp0.le]
  norm_cast at hc ⊢

/-- The barrier profile `barrierYoung` (`0` on `[0, 1]`, `∞` on `(1, ∞)`) is a Young function. -/
theorem isYoungFunction_barrierYoung : IsYoungFunction barrierYoung := by
  refine ⟨by simp, ?_, ?_,
    ⟨⟨1, zero_lt_one, by simp⟩, ⟨2, by simp [show ¬(2 : ℝ≥0) ≤ 1 by norm_num]⟩⟩⟩
  · intro a b t₁ t₂ ht
    by_cases ha : a ≤ 1
    · by_cases hb : b ≤ 1
      · have hcomb : t₁ * a + t₂ * b ≤ 1 :=
          (add_le_add (mul_le_mul_of_nonneg_left ha zero_le)
            (mul_le_mul_of_nonneg_left hb zero_le)).trans_eq (by rw [mul_one, mul_one, ht])
        simp [hcomb]
      · rcases eq_or_ne t₂ 0 with rfl | ht₂
        · rw [add_zero] at ht; subst ht; simp [ha]
        · rw [barrierYoung_apply b, ite_eq_right_iff.2 fun h ↦ (hb h).elim,
            ENNReal.mul_top (ENNReal.coe_ne_zero.2 ht₂), add_top]; exact le_top
    · rcases eq_or_ne t₁ 0 with rfl | ht₁
      · rw [zero_add] at ht; subst ht; simp
      · rw [barrierYoung_apply a, ite_eq_right_iff.2 fun h ↦ (ha h).elim,
          ENNReal.mul_top (ENNReal.coe_ne_zero.2 ht₁), top_add]; exact le_top
  · intro x
    rcases le_or_gt x 1 with hx | hx
    · have heq : EqOn barrierYoung (fun _ ↦ 0) (Iic x) := fun y (hy : y ≤ x) ↦ by
        simp [barrierYoung_apply, hy.trans hx]
      exact continuousWithinAt_const.congr heq (by simp [barrierYoung_apply, hx])
    · have hnhds : (fun _ : ℝ≥0 ↦ (∞ : ℝ≥0∞)) =ᶠ[𝓝 x] barrierYoung := by
        filter_upwards [Ioi_mem_nhds hx] with y (hy : 1 < y)
        simp [barrierYoung_apply, not_le.2 hy]
      exact (continuousAt_const.congr hnhds).continuousWithinAt

/-- The exponential profile `expYoung` (`t ↦ exp t - 1`) is a Young function. -/
theorem isYoungFunction_expYoung : IsYoungFunction expYoung := by
  refine ⟨by simp, ?_, fun x ↦
      (ENNReal.continuous_ofReal.comp ((Real.continuous_exp.comp NNReal.continuous_coe).sub
        continuous_const)).continuousWithinAt,
      ⟨⟨1, zero_lt_one, by simp [ENNReal.ofReal_lt_top]⟩,
        ⟨1, by simp [Real.one_lt_exp_iff.2 zero_lt_one]⟩⟩⟩
  intro a b t₁ t₂ ht
  have ht' : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
  have hc := convexOn_exp.2 (mem_univ (a : ℝ)) (mem_univ (b : ℝ)) t₁.coe_nonneg t₂.coe_nonneg ht'
  simp only [smul_eq_mul] at hc
  have hsub : Real.exp (t₁ * a + t₂ * b : ℝ≥0) - 1 ≤
      (t₁ : ℝ) * (Real.exp a - 1) + (t₂ : ℝ) * (Real.exp b - 1) := by push_cast; linarith
  have ha0 : 0 ≤ Real.exp (a : ℝ) - 1 := sub_nonneg.2 (Real.one_le_exp a.coe_nonneg)
  have hb0 : 0 ≤ Real.exp (b : ℝ) - 1 := sub_nonneg.2 (Real.one_le_exp b.coe_nonneg)
  simp only [expYoung_apply]
  exact (ENNReal.ofReal_le_ofReal hsub).trans_eq (by
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg ha0) (mul_nonneg t₂.coe_nonneg hb0),
      ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal])

/-- The identically zero profile `0 : ℝ≥0 → ℝ≥0∞` fails to be a Young function. -/
theorem not_isYoungFunction_zero : ¬ IsYoungFunction (0 : ℝ≥0 → ℝ≥0∞) :=
  fun h ↦ let ⟨_, hx₂⟩ := h.exists_pos; lt_irrefl (0 : ℝ≥0∞) hx₂

/-- Positive non-vacuity witness for `MeasureTheory.IsYoungFunction` on `ℝ≥0 → ℝ≥0∞`. -/
theorem exists_isYoungFunction : ∃ Φ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ :=
  ⟨powerYoung 1, isYoungFunction_powerYoung le_rfl⟩

/-- Negative non-tautology witness for `MeasureTheory.IsYoungFunction` on `ℝ≥0 → ℝ≥0∞`. -/
theorem exists_not_isYoungFunction : ∃ Φ : ℝ≥0 → ℝ≥0∞, ¬ IsYoungFunction Φ :=
  ⟨0, not_isYoungFunction_zero⟩

/-- The Legendre–Fenchel complement of `barrierYoung` is `powerYoung 1` (`s ↦ s`). -/
@[simp] theorem youngComplement_barrierYoung : youngComplement barrierYoung = powerYoung 1 := by
  ext s; rw [youngComplement_apply, powerYoung_apply, ENNReal.rpow_one]
  refine le_antisymm (iSup_le fun t ↦ ?_)
    (by simpa using le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (s : ℝ≥0∞) - barrierYoung t) 1)
  by_cases ht : t ≤ 1
  · simp only [barrierYoung_apply, ht, ↓reduceIte, tsub_zero]
    exact (mul_le_mul_of_nonneg_right (ENNReal.coe_le_one_iff.2 ht) zero_le).trans_eq (one_mul _)
  · simp [barrierYoung_apply, ht]

/-- The Legendre–Fenchel complement of `powerYoung 1` (`t ↦ t`) is `barrierYoung`. -/
@[simp] theorem youngComplement_powerYoung_one : youngComplement (powerYoung 1) = barrierYoung := by
  ext s; rw [youngComplement_apply, barrierYoung_apply]
  split_ifs with hs
  · rw [← nonpos_iff_eq_zero, iSup_le_iff]; intro t
    refine le_of_eq (tsub_eq_zero_of_le ?_)
    rw [powerYoung_apply, ENNReal.rpow_one]
    exact (mul_le_mul_of_nonneg_left (ENNReal.coe_le_one_iff.2 hs) zero_le).trans_eq (mul_one _)
  · have hd : 0 < s - 1 := tsub_pos_of_lt (not_le.1 hs)
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    set t : ℝ≥0 := r / (s - 1)
    have hts : t * s - t = r := by
      calc t * s - t = t * s - t * 1 := by rw [mul_one]
        _ = r := by rw [← mul_tsub t s 1, div_mul_cancel₀ r hd.ne']
    have hts' : (r : ℝ≥0∞) = (t : ℝ≥0∞) * (s : ℝ≥0∞) - powerYoung 1 t := by
      rw [powerYoung_apply, ENNReal.rpow_one, ← ENNReal.coe_mul, ← ENNReal.coe_sub, hts]
    exact hts' ▸ le_iSup (fun u : ℝ≥0 ↦ (u : ℝ≥0∞) * (s : ℝ≥0∞) - powerYoung 1 u) t

end YoungFunctions

section ModularAndNorm

/-- A profile `Φ : ℝ≥0 → ℝ≥0∞` satisfies the *global `Δ₂` condition* if there exists `K : ℝ≥0`
such that `Φ (2 * t) ≤ K * Φ t` for all `t : ℝ≥0`. -/
def SatisfiesDelta2 (Φ : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ K : ℝ≥0, ∀ t : ℝ≥0, Φ (2 * t) ≤ (K : ℝ≥0∞) * Φ t

/-- Simp/grind equivalence characterization of `MeasureTheory.SatisfiesDelta2`. -/
@[simp, grind =] theorem satisfiesDelta2_iff {Φ : ℝ≥0 → ℝ≥0∞} :
    SatisfiesDelta2 Φ ↔ ∃ K : ℝ≥0, ∀ t : ℝ≥0, Φ (2 * t) ≤ (K : ℝ≥0∞) * Φ t := Iff.rfl

variable {α 𝕜 E E₁ E₂ : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
/-- The *Orlicz modular* `ρ_Φ(f; μ) = ∫⁻ x, Φ ‖f x‖₊ ∂μ` of `f : α → E`. -/
def orliczModular (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : ℝ≥0∞ := ∫⁻ x, Φ ‖f x‖₊ ∂μ

/-- Definitional unfolding of `MeasureTheory.orliczModular`. -/
theorem orliczModular_def (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    orliczModular Φ f μ = ∫⁻ x, Φ ‖f x‖₊ ∂μ := (rfl)

/-- The Orlicz modular of the zero function vanishes whenever `Φ 0 = 0`. -/
@[simp, grind =]
theorem orliczModular_zero_of_map_zero {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Φ 0 = 0) (μ : Measure α) :
    orliczModular Φ (0 : α → E) μ = 0 := by simp [orliczModular_def, hΦ]

/-- The Orlicz modular vanishes identically on the zero measure. -/
@[simp] theorem orliczModular_zero_measure (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) :
    orliczModular Φ f (0 : Measure α) = 0 := by simp [orliczModular_def]

/-- Negation invariance of `MeasureTheory.orliczModular`. -/
@[simp] theorem orliczModular_neg (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    orliczModular Φ (-f) μ = orliczModular Φ f μ := by simp [orliczModular_def]

/-- Almost-everywhere `nnnorm` congruence invariance of `MeasureTheory.orliczModular`. -/
theorem orliczModular_congr_nnnorm_ae {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) : orliczModular Φ f μ = orliczModular Φ g μ :=
  lintegral_congr_ae (hfg.mono fun _ hx ↦ congrArg Φ hx)

/-- Almost-everywhere congruence invariance of `MeasureTheory.orliczModular`. -/
theorem orliczModular_congr_ae {Φ : ℝ≥0 → ℝ≥0∞} {f g : α → E} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    orliczModular Φ f μ = orliczModular Φ g μ :=
  orliczModular_congr_nnnorm_ae (hfg.mono fun _ hx ↦ by rw [hx])

/-- The *Luxemburg seminorm* `⨅ (c > 0) (_ : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1), (c : ℝ≥0∞)`. -/
def eLuxemburgNorm (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1), (c : ℝ≥0∞)

/-- Definitional unfolding of `MeasureTheory.eLuxemburgNorm`. -/
theorem eLuxemburgNorm_def (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    eLuxemburgNorm Φ f μ = ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1), ↑c := (rfl)

/-- The Luxemburg seminorm of the zero function vanishes whenever `Φ 0 = 0`. -/
@[simp, grind =]
theorem eLuxemburgNorm_zero_of_map_zero {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Φ 0 = 0) (μ : Measure α) :
    eLuxemburgNorm Φ (0 : α → E) μ = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, eLuxemburgNorm_def]
    exact iInf₂_le_of_le c hc (iInf_le _ (by simp [hΦ]))

/-- The Luxemburg seminorm vanishes identically on the zero measure. -/
@[simp] theorem eLuxemburgNorm_zero_measure (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) :
    eLuxemburgNorm Φ f (0 : Measure α) = 0 :=
  nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ by
    rw [zero_add, eLuxemburgNorm_def]
    exact iInf₂_le_of_le c hc (iInf_le _ (by simp))

/-- Negation invariance of the Luxemburg seminorm. -/
@[simp, grind =] theorem eLuxemburgNorm_neg (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) :
    eLuxemburgNorm Φ (-f) μ = eLuxemburgNorm Φ f μ := by simp [eLuxemburgNorm_def]

/-- Almost-everywhere `nnnorm` congruence invariance of `MeasureTheory.eLuxemburgNorm`. -/
theorem eLuxemburgNorm_congr_nnnorm_ae {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ = ‖g x‖₊) : eLuxemburgNorm Φ f μ = eLuxemburgNorm Φ g μ := by
  have hint : ∀ c : ℝ≥0, ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ = ∫⁻ x, Φ (‖g x‖₊ / c) ∂μ := fun c ↦
    lintegral_congr_ae (hfg.mono fun _ hx ↦ congrArg (fun u ↦ Φ (u / c)) hx)
  simp_rw [eLuxemburgNorm_def, hint]

/-- Almost-everywhere congruence invariance of `MeasureTheory.eLuxemburgNorm`. -/
theorem eLuxemburgNorm_congr_ae {Φ : ℝ≥0 → ℝ≥0∞} {f g : α → E} {μ : Measure α} (hfg : f =ᵐ[μ] g) :
    eLuxemburgNorm Φ f μ = eLuxemburgNorm Φ g μ :=
  eLuxemburgNorm_congr_nnnorm_ae (hfg.mono fun _ hx ↦ by rw [hx])

/-- Almost-everywhere monotonicity of `MeasureTheory.eLuxemburgNorm` for monotone `Φ`. -/
theorem eLuxemburgNorm_mono_ae {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : Monotone Φ)
    {f : α → E₁} {g : α → E₂} {μ : Measure α} (hfg : ∀ᵐ x ∂μ, ‖f x‖₊ ≤ ‖g x‖₊) :
    eLuxemburgNorm Φ f μ ≤ eLuxemburgNorm Φ g μ :=
  le_iInf₂ fun c hc ↦ le_iInf fun hg ↦ iInf₂_le_of_le c hc <| iInf_le _ <|
    (lintegral_mono_ae (hfg.mono fun _ hx ↦ hΦ (div_le_div_of_nonneg_right hx zero_le))).trans hg

/-- Membership in the *Orlicz space* `L^Φ(μ)`:
`AEStronglyMeasurable f μ ∧ eLuxemburgNorm Φ f μ < ∞`. -/
def MemOrlicz (Φ : ℝ≥0 → ℝ≥0∞) (f : α → E) (μ : Measure α) : Prop :=
  AEStronglyMeasurable f μ ∧ eLuxemburgNorm Φ f μ < ∞

/-- Simp/grind equivalence characterization of `MeasureTheory.MemOrlicz`. -/
@[simp, grind =] theorem memOrlicz_iff {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E} {μ : Measure α} :
    MemOrlicz Φ f μ ↔ AEStronglyMeasurable f μ ∧ eLuxemburgNorm Φ f μ < ∞ := Iff.rfl

/-- Every function in `MemOrlicz Φ f μ` is `μ`-almost everywhere strongly measurable. -/
theorem MemOrlicz.aestronglyMeasurable {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E} {μ : Measure α}
    (hf : MemOrlicz Φ f μ) : AEStronglyMeasurable f μ := hf.1

/-- Every function in `MemOrlicz Φ f μ` has finite Luxemburg seminorm (`< ∞`). -/
theorem MemOrlicz.eLuxemburgNorm_lt_top {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E} {μ : Measure α}
    (hf : MemOrlicz Φ f μ) : eLuxemburgNorm Φ f μ < ∞ := hf.2

/-- Membership in `MemOrlicz Φ · μ` is invariant under almost-everywhere equality. -/
theorem MemOrlicz.congr_ae {Φ : ℝ≥0 → ℝ≥0∞} {f g : α → E} {μ : Measure α}
    (hf : MemOrlicz Φ f μ) (hfg : f =ᵐ[μ] g) : MemOrlicz Φ g μ :=
  ⟨hf.1.congr hfg, (eLuxemburgNorm_congr_ae hfg.symm).trans_lt hf.2⟩

/-- **Threshold attainment**: `eLuxemburgNorm Φ f μ ≤ c ↔ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1` (`0 < c`). -/
theorem eLuxemburgNorm_le_coe_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) {c : ℝ≥0} (hc : 0 < c) :
    eLuxemburgNorm Φ f μ ≤ (c : ℝ≥0∞) ↔ ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hint ↦ iInf₂_le_of_le c hc (iInf_le _ hint)⟩
  set cSeq : ℕ → ℝ≥0 := fun n ↦ c * (1 + ((n : ℝ≥0) + 1)⁻¹)
  have hc_lt : ∀ n, c < cSeq n := fun n ↦
    lt_mul_of_one_lt_right hc (lt_add_of_pos_right 1 (inv_pos.2 (by positivity)))
  have hseq_le : ∀ n, ∫⁻ x, Φ (‖f x‖₊ / cSeq n) ∂μ ≤ 1 := fun n ↦ by
    have hlt := hle.trans_lt (ENNReal.coe_lt_coe.2 (hc_lt n))
    simp only [eLuxemburgNorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨d, hd0, hd_int, hdc⟩ := hlt
    exact (lintegral_mono fun x ↦ hΦ.monotone
      (div_le_div_of_nonneg_left zero_le hd0 (ENNReal.coe_le_coe.1 hdc.le))).trans hd_int
  have hae_meas : ∀ n, AEMeasurable (fun x ↦ Φ (‖f x‖₊ / cSeq n)) μ := fun n ↦
    hΦ.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const (cSeq n))
  have hmono : ∀ x, Monotone (fun n ↦ Φ (‖f x‖₊ / cSeq n)) := fun x m n hmn ↦
    hΦ.monotone <| div_le_div_of_nonneg_left zero_le (hc.trans (hc_lt n)) <|
      mul_le_mul_of_nonneg_left
        (add_le_add_right (inv_anti₀ (by positivity) (add_le_add_left (Nat.cast_le.2 hmn) 1)) 1)
        zero_le
  have hsup : ∀ x, (⨆ n, Φ (‖f x‖₊ / cSeq n)) = Φ (‖f x‖₊ / c) := fun x ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ c * (1 + 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (c * (1 + 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have htend_c : Tendsto cSeq atTop (𝓝 c) := by simpa [cSeq] using h1
    have hmem : ∀ n, ‖f x‖₊ / cSeq n ≤ ‖f x‖₊ / c := fun n ↦
      div_le_div_of_nonneg_left zero_le hc (hc_lt n).le
    have htend_within : Tendsto (fun n ↦ ‖f x‖₊ / cSeq n) atTop (𝓝[≤] (‖f x‖₊ / c)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.div htend_c hc.ne') (Eventually.of_forall hmem)
    exact tendsto_nhds_unique
      (tendsto_atTop_ciSup (hmono x) ⟨Φ (‖f x‖₊ / c), by
        rintro _ ⟨n, rfl⟩; exact hΦ.monotone (hmem n)⟩)
      ((hΦ.continuousWithinAt_Iic (‖f x‖₊ / c)).tendsto.comp htend_within)
  have hmct := lintegral_iSup' hae_meas (Eventually.of_forall hmono)
  simp_rw [hsup] at hmct; exact hmct ▸ iSup_le hseq_le

/-- **Unit-ball characterization**: `eLuxemburgNorm Φ f μ ≤ 1 ↔ orliczModular Φ f μ ≤ 1`. -/
theorem eLuxemburgNorm_le_one_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm Φ f μ ≤ 1 ↔ orliczModular Φ f μ ≤ 1 := by
  simpa [orliczModular_def] using eLuxemburgNorm_le_coe_iff hΦ hf zero_lt_one

/-- **Modular attainment at the Luxemburg norm** when `0 < eLuxemburgNorm Φ f μ < ∞`. -/
theorem lintegral_div_eLuxemburgNorm_le_one {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ)
    (h0 : eLuxemburgNorm Φ f μ ≠ 0) (htop : eLuxemburgNorm Φ f μ ≠ ∞) :
    ∫⁻ x, Φ (‖f x‖₊ / (eLuxemburgNorm Φ f μ).toNNReal) ∂μ ≤ 1 :=
  (eLuxemburgNorm_le_coe_iff hΦ hf (ENNReal.toNNReal_pos h0 htop)).1
    (ENNReal.coe_toNNReal htop).symm.le

/-- **Nullity characterization**: `eLuxemburgNorm Φ f μ = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ = 0`. -/
theorem eLuxemburgNorm_eq_zero_iff {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm Φ f μ = 0 ↔ ∀ᵐ x ∂μ, ‖f x‖ = 0 := by
  constructor
  · intro h0
    have h_eps : ∀ ε : ℝ≥0, 0 < ε → μ {x | ε ≤ ‖f x‖₊} = 0 := fun ε hε ↦ by
      by_contra hμ_ne
      obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, 1 < (M : ℝ≥0∞) * μ {x | ε ≤ ‖f x‖₊} := by
        rcases eq_or_ne (μ {x | ε ≤ ‖f x‖₊}) ∞ with htop | hfin
        · exact ⟨1, by rw [htop, ENNReal.coe_one, one_mul]; exact ENNReal.one_lt_top⟩
        · lift μ {x | ε ≤ ‖f x‖₊} to ℝ≥0 using hfin with m
          have hm0 : 0 < m := pos_iff_ne_zero.2 (by exact_mod_cast hμ_ne)
          exact ⟨2 / m, by rw [← ENNReal.coe_mul, div_mul_cancel₀ 2 hm0.ne']; norm_cast⟩
      obtain ⟨u, huM, hu0⟩ := ((ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.tendsto_atTop M).and
        (eventually_gt_atTop 0)).exists
      have hc : 0 < ε / u := div_pos hε hu0
      have hint := (eLuxemburgNorm_le_coe_iff hΦ hf hc).1 (h0 ▸ zero_le)
      have hsub : {x | ε ≤ ‖f x‖₊} ⊆ {x | Φ u ≤ Φ (‖f x‖₊ / (ε / u))} := fun x (hx : ε ≤ ‖f x‖₊) ↦
        hΦ.monotone (by rwa [le_div_iff₀ hc, mul_div_left_comm, div_self hu0.ne', mul_one])
      have hge := (mul_le_mul_of_nonneg_right huM.le zero_le).trans <|
        (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans <|
          mul_meas_ge_le_lintegral₀
            (hΦ.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const _)) (Φ u)
      exact (hM.trans_le (hge.trans hint)).false
    have hae : ∀ᵐ x ∂μ, ∀ n : ℕ, ‖f x‖₊ < 1 / ((n : ℝ≥0) + 1) :=
      ae_all_iff.2 fun n ↦ ae_iff.2 (by simpa only [not_lt] using h_eps _ (by positivity))
    filter_upwards [hae] with x hx
    rw [← coe_nnNorm, NNReal.coe_eq_zero]
    exact le_antisymm
      (le_of_tendsto_of_tendsto' (b := atTop) tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat fun n ↦ (hx n).le) zero_le
  · intro hae
    refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
    rw [zero_add, eLuxemburgNorm_le_coe_iff hΦ hf hc]
    have hae0 : (fun x ↦ Φ (‖f x‖₊ / c)) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [hae] with x hx
      rw [show ‖f x‖₊ = 0 from NNReal.eq (by simpa using hx), zero_div, hΦ.map_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero]; exact zero_le_one

/-- On a normed group `F`, `eLuxemburgNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0`. -/
theorem eLuxemburgNorm_eq_zero_iff_ae_eq_zero {F : Type*} [NormedAddCommGroup F]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {f : α → F} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) : eLuxemburgNorm Φ f μ = 0 ↔ f =ᵐ[μ] 0 := by
  rw [eLuxemburgNorm_eq_zero_iff hΦ hf]
  simp only [norm_eq_zero, Filter.EventuallyEq, Pi.zero_apply]

/-- **Triangle inequality for the Luxemburg seminorm.** -/
theorem eLuxemburgNorm_add_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f g : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLuxemburgNorm Φ (f + g) μ ≤ eLuxemburgNorm Φ f μ + eLuxemburgNorm Φ g μ := by
  have hzero : ∀ {u v : α → E}, AEStronglyMeasurable u μ → eLuxemburgNorm Φ u μ = 0 →
      eLuxemburgNorm Φ (u + v) μ = eLuxemburgNorm Φ v μ := by
    intro u v hu hu0
    refine eLuxemburgNorm_congr_nnnorm_ae ?_
    filter_upwards [(eLuxemburgNorm_eq_zero_iff hΦ hu).1 hu0] with x hx
    ext; simp only [Pi.add_apply, coe_nnNorm]
    exact le_antisymm ((norm_add_le _ _).trans_eq (by rw [hx, zero_add]))
      (by simpa [hx] using norm_sub_le (u x + v x) (u x))
  rcases eq_or_ne (eLuxemburgNorm Φ f μ) ∞ with hftop | hffin
  · simp [hftop]
  rcases eq_or_ne (eLuxemburgNorm Φ g μ) ∞ with hgtop | hgfin
  · simp [hgtop]
  rcases eq_or_ne (eLuxemburgNorm Φ f μ) 0 with hf0 | hf0
  · rw [hf0, zero_add, hzero hf hf0]
  rcases eq_or_ne (eLuxemburgNorm Φ g μ) 0 with hg0 | hg0
  · rw [hg0, add_zero, add_comm f g, hzero hg hg0]
  lift eLuxemburgNorm Φ f μ to ℝ≥0 using hffin with a ha
  lift eLuxemburgNorm Φ g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hg0)
  have hab0 : 0 < a + b := add_pos ha0 hb0
  rw [← ENNReal.coe_add, eLuxemburgNorm_le_coe_iff hΦ (hf.add hg) hab0]
  have hint_f : ∫⁻ x, Φ (‖f x‖₊ / a) ∂μ ≤ 1 := (eLuxemburgNorm_le_coe_iff hΦ hf ha0).1 ha.symm.le
  have hint_g : ∫⁻ x, Φ (‖g x‖₊ / b) ∂μ ≤ 1 := (eLuxemburgNorm_le_coe_iff hΦ hg hb0).1 hb.symm.le
  have ht : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab0.ne']
  have hpt : ∀ x, Φ (‖(f + g) x‖₊ / (a + b)) ≤
      ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * Φ (‖f x‖₊ / a) +
        ((b / (a + b) : ℝ≥0) : ℝ≥0∞) * Φ (‖g x‖₊ / b) := fun x ↦ by
    have h1 : a / (a + b) * (‖f x‖₊ / a) = ‖f x‖₊ / (a + b) := by
      rw [div_mul_div_comm, mul_comm a, mul_div_mul_right _ _ ha0.ne']
    have h2 : b / (a + b) * (‖g x‖₊ / b) = ‖g x‖₊ / (a + b) := by
      rw [div_mul_div_comm, mul_comm b, mul_div_mul_right _ _ hb0.ne']
    refine (hΦ.monotone ?_).trans (hΦ.convex_le ht)
    rw [h1, h2, ← add_div]; exact div_le_div_of_nonneg_right (nnNorm_add_le (f x) (g x)) zero_le
  have hm_f : AEMeasurable (fun x ↦ ((a / (a + b) : ℝ≥0) : ℝ≥0∞) * Φ (‖f x‖₊ / a)) μ :=
    (hΦ.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const a)).const_mul _
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left' hm_f, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (add_le_add (mul_le_mul_of_nonneg_left hint_f zero_le)
    (mul_le_mul_of_nonneg_left hint_g zero_le)).trans_eq
    (by rw [mul_one, mul_one, ← ENNReal.coe_add, ht, ENNReal.coe_one])

/-- **Scalar homogeneity of the Luxemburg seminorm** for any profile `Φ` with `Φ 0 = 0`. -/
theorem eLuxemburgNorm_const_smul_of_map_zero [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ0 : Φ 0 = 0) (k : 𝕜) (f : α → E) (μ : Measure α) :
    eLuxemburgNorm Φ (k • f) μ = ‖k‖ₑ * eLuxemburgNorm Φ f μ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [eLuxemburgNorm_zero_of_map_zero hΦ0]
  · have hscale : ∀ (k' : 𝕜) (hk' : k' ≠ 0) (g : α → E),
        eLuxemburgNorm Φ (k' • g) μ ≤ ‖k'‖ₑ * eLuxemburgNorm Φ g μ := fun k' hk' g ↦ by
      have hk'0 : 0 < ‖k'‖₊ := nnNorm_pos.2 hk'
      have hke0 : ‖k'‖ₑ ≠ 0 := eNorm_ne_zero.2 hk'
      rw [← ENNReal.inv_mul_le_iff hke0 eNorm_ne_top, eLuxemburgNorm_def, eLuxemburgNorm_def]
      refine le_iInf₂ fun c hc ↦ le_iInf fun hint ↦ ?_
      have hint' : ∫⁻ x, Φ (‖(k' • g) x‖₊ / (‖k'‖₊ * c)) ∂μ ≤ 1 := by
        simpa only [Pi.smul_apply, nnNorm_smul, mul_div_mul_left _ _ hk'0.ne'] using hint
      exact (mul_le_mul_of_nonneg_left
        (iInf₂_le_of_le (‖k'‖₊ * c) (mul_pos hk'0 hc) (iInf_le _ hint')) zero_le).trans_eq (by
          rw [ENNReal.coe_mul, ← eNorm_eq_nnNorm, ← mul_assoc,
            ENNReal.inv_mul_cancel hke0 eNorm_ne_top, one_mul])
    refine le_antisymm (hscale k hk f) ?_
    exact (inv_smul_smul₀ hk f ▸ mul_le_mul_of_nonneg_left
      (hscale k⁻¹ (inv_ne_zero hk) (k • f)) zero_le).trans_eq
      (by rw [← mul_assoc, ← eNorm_mul, mul_inv_cancel₀ hk, eNorm_one, one_mul])

/-- **Scalar homogeneity of the Luxemburg seminorm** for a Young function `Φ`. -/
theorem eLuxemburgNorm_const_smul [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (k : 𝕜) (f : α → E) (μ : Measure α) :
    eLuxemburgNorm Φ (k • f) μ = ‖k‖ₑ * eLuxemburgNorm Φ f μ :=
  eLuxemburgNorm_const_smul_of_map_zero hΦ.map_zero k f μ

/-- The zero function belongs to `L^Φ(μ)` for any Young function `Φ`. -/
theorem MemOrlicz.zero {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (μ : Measure α) :
    MemOrlicz Φ (0 : α → E) μ :=
  ⟨aestronglyMeasurable_zero, by simp [eLuxemburgNorm_zero_of_map_zero hΦ.map_zero]⟩

/-- Closure of `MemOrlicz Φ · μ` under addition. -/
theorem MemOrlicz.add {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f g : α → E} {μ : Measure α} (hf : MemOrlicz Φ f μ) (hg : MemOrlicz Φ g μ) :
    MemOrlicz Φ (f + g) μ :=
  ⟨hf.1.add hg.1, (eLuxemburgNorm_add_le hΦ hf.1 hg.1).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

/-- Closure of `MemOrlicz Φ · μ` under negation. -/
theorem MemOrlicz.neg {Φ : ℝ≥0 → ℝ≥0∞} {f : α → E} {μ : Measure α} (hf : MemOrlicz Φ f μ) :
    MemOrlicz Φ (-f) μ := ⟨hf.1.neg, by simpa using hf.2⟩

/-- Closure of `MemOrlicz Φ · μ` under subtraction. -/
theorem MemOrlicz.sub {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f g : α → E} {μ : Measure α} (hf : MemOrlicz Φ f μ) (hg : MemOrlicz Φ g μ) :
    MemOrlicz Φ (f - g) μ := by simpa [sub_eq_add_neg] using hf.add hΦ hg.neg

/-- Closure of `MemOrlicz Φ · μ` under scalar multiplication over a normed field `𝕜`. -/
theorem MemOrlicz.const_smul [NormedField 𝕜] [NormedSpace 𝕜 E] {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) {f : α → E} {μ : Measure α} (k : 𝕜) (hf : MemOrlicz Φ f μ) :
    MemOrlicz Φ (k • f) μ :=
  ⟨hf.1.const_smul k,
    (eLuxemburgNorm_const_smul hΦ k f μ).trans_lt (ENNReal.mul_lt_top eNorm_lt_top hf.2)⟩

variable (𝕜 E) in
/-- **The Orlicz space as a `𝕜`-linear subspace of `α → E`.** -/
def orliczSubmodule [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (μ : Measure α) : Submodule 𝕜 (α → E) where
  carrier := {f | MemOrlicz Φ f μ}
  zero_mem' := MemOrlicz.zero hΦ μ
  add_mem' hf hg := hf.add hΦ hg
  smul_mem' k _ hf := hf.const_smul hΦ k

/-- Membership characterization for `MeasureTheory.orliczSubmodule`. -/
@[simp, grind =] theorem mem_orliczSubmodule_iff [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) {μ : Measure α} {f : α → E} :
    f ∈ orliczSubmodule 𝕜 E hΦ μ ↔ MemOrlicz Φ f μ := Iff.rfl

/-- **Exact `Lᵖ(μ)` norm recovery (`1 ≤ p < ∞`)**:
`eLuxemburgNorm (powerYoung p) f μ = eLpNorm f (ENNReal.ofReal p) μ`. -/
theorem eLuxemburgNorm_powerYoung {p : ℝ} (hp : 1 ≤ p) {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm (powerYoung p) f μ = eLpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp0.le]
  have hcond : ∀ {c : ℝ≥0}, 0 < c →
      (∫⁻ x, powerYoung p (‖f x‖₊ / c) ∂μ ≤ 1 ↔ eLpNorm' f p μ ≤ (c : ℝ≥0∞)) := by
    intro c hc
    have hcp0 : (c : ℝ≥0∞) ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.2 hc) ENNReal.coe_ne_top).ne'
    have hcp_top : (c : ℝ≥0∞) ^ p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.coe_ne_top
    have hfn : ∀ x, powerYoung p (‖f x‖₊ / c) = ((c : ℝ≥0∞) ^ p)⁻¹ * ‖f x‖ₑ ^ p := fun x ↦ by
      rw [powerYoung_apply, ENNReal.coe_div hc.ne', eNorm_eq_nnNorm,
        ENNReal.div_rpow_of_nonneg _ _ hp0.le, div_eq_mul_inv, mul_comm]
    simp_rw [hfn, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hcp0)]
    rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp0, ENNReal.inv_mul_le_iff hcp0 hcp_top,
      mul_one, ENNReal.rpow_le_rpow_iff hp0]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_)
    (le_iInf₂ fun _ hc ↦ le_iInf fun hint ↦ (hcond hc).1 hint)
  have hc : 0 < (eLpNorm' f p μ).toNNReal + ε := add_pos_of_nonneg_of_pos zero_le hε
  rw [← ENNReal.coe_toNNReal hlt.ne, ← ENNReal.coe_add]
  exact iInf₂_le_of_le _ hc <| iInf_le _ <| (hcond hc).2 <|
    (ENNReal.coe_toNNReal hlt.ne).symm.trans_le <| ENNReal.coe_le_coe.2 le_self_add

/-- **Unconditional `Lᵖ(μ)` membership recovery (`1 ≤ p < ∞`).** -/
theorem memOrlicz_powerYoung_iff {p : ℝ} (hp : 1 ≤ p) {f : α → E} {μ : Measure α} :
    MemOrlicz (powerYoung p) f μ ↔ MemLp f (ENNReal.ofReal p) μ :=
  ⟨fun ⟨hf, hlt⟩ ↦ by
      rwa [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le hp)).ne',
        ← eLuxemburgNorm_powerYoung hp hf],
    fun h ↦ ⟨h.aestronglyMeasurable,
      (eLuxemburgNorm_powerYoung hp h.aestronglyMeasurable).trans_lt h.eLpNorm_lt_top⟩⟩

/-- **Exact `L^∞(μ)` essential-supremum recovery**:
`eLuxemburgNorm barrierYoung f μ = eLpNormEssSup f μ`. -/
theorem eLuxemburgNorm_barrierYoung {f : α → E} {μ : Measure α} (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm barrierYoung f μ = eLpNormEssSup f μ := by
  have hcond : ∀ {c : ℝ≥0}, 0 < c →
      (∫⁻ x, barrierYoung (‖f x‖₊ / c) ∂μ ≤ 1 ↔ eLpNormEssSup f μ ≤ (c : ℝ≥0∞)) := by
    intro c hc
    have hdiv : ∀ x, ‖f x‖₊ / c ≤ 1 ↔ ‖f x‖ₑ ≤ (c : ℝ≥0∞) := fun x ↦ by
      rw [div_le_one₀ hc, ← ENNReal.coe_le_coe, eNorm_eq_nnNorm]
    refine ⟨fun hint ↦ eLpNormEssSup_le_of_ae_eNorm_bound ?_, fun hle ↦ ?_⟩
    · filter_upwards [ae_lt_top'
        (isYoungFunction_barrierYoung.measurable.comp_aemeasurable
          (hf.nnNorm.aemeasurable.div_const c))
        (hint.trans_lt ENNReal.one_lt_top).ne] with x hx
      rw [← hdiv]; by_contra hgt; simp [barrierYoung_apply, hgt] at hx
    · have hae0 : (fun x ↦ barrierYoung (‖f x‖₊ / c)) =ᵐ[μ] fun _ ↦ 0 :=
        (ae_le_eLpNormEssSup (f := f) (μ := μ)).mono fun x hx ↦ by
          simp [barrierYoung_apply, (hdiv x).2 (hx.trans hle)]
      rw [lintegral_congr_ae hae0, lintegral_zero]; exact zero_le_one
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε hlt ↦ ?_)
    (le_iInf₂ fun _ hc ↦ le_iInf fun hint ↦ (hcond hc).1 hint)
  have hc : 0 < (eLpNormEssSup f μ).toNNReal + ε := add_pos_of_nonneg_of_pos zero_le hε
  rw [← ENNReal.coe_toNNReal hlt.ne, ← ENNReal.coe_add]
  exact iInf₂_le_of_le _ hc <| iInf_le _ <| (hcond hc).2 <|
    (ENNReal.coe_toNNReal hlt.ne).symm.trans_le <| ENNReal.coe_le_coe.2 le_self_add

/-- Exact `L^∞(μ)` `eLpNorm` recovery: `eLuxemburgNorm barrierYoung f μ = eLpNorm f ∞ μ`. -/
theorem eLuxemburgNorm_barrierYoung_eq_eLpNorm_top {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) : eLuxemburgNorm barrierYoung f μ = eLpNorm f ∞ μ := by
  rw [eLuxemburgNorm_barrierYoung hf, eLpNorm_exponent_top hf]

/-- **Unconditional `L^∞(μ)` membership recovery.** -/
theorem memOrlicz_barrierYoung_iff {f : α → E} {μ : Measure α} :
    MemOrlicz barrierYoung f μ ↔ MemLp f ∞ μ :=
  ⟨fun ⟨hf, hlt⟩ ↦ by
      rwa [memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero,
        ← eLuxemburgNorm_barrierYoung_eq_eLpNorm_top hf],
    fun h ↦ ⟨h.aestronglyMeasurable,
      (eLuxemburgNorm_barrierYoung_eq_eLpNorm_top h.aestronglyMeasurable).trans_lt
        h.eLpNorm_lt_top⟩⟩

/-- **Orlicz–Hölder inequality**:
`∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ 2 * eLuxemburgNorm Φ f μ * eLuxemburgNorm (youngComplement Φ) g μ`. -/
theorem lintegral_enorm_mul_le_two_mul_eLuxemburgNorm {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E₁} {g : α → E₂} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤
      2 * eLuxemburgNorm Φ f μ * eLuxemburgNorm (youngComplement Φ) g μ := by
  have hΦc : IsYoungFunction (youngComplement Φ) := hΦ.youngComplement
  rcases eq_or_ne (eLuxemburgNorm Φ f μ) 0 with hf0 | hf0
  · have hae : (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [(eLuxemburgNorm_eq_zero_iff hΦ hf).1 hf0] with x hx
      rw [eNorm_eq_nnNorm, show ‖f x‖₊ = 0 from NNReal.eq (by simpa using hx),
        ENNReal.coe_zero, zero_mul]
    rw [lintegral_congr_ae hae, lintegral_zero]; exact zero_le
  rcases eq_or_ne (eLuxemburgNorm (youngComplement Φ) g μ) 0 with hg0 | hg0
  · have hae : (fun x ↦ ‖f x‖ₑ * ‖g x‖ₑ) =ᵐ[μ] fun _ ↦ 0 := by
      filter_upwards [(eLuxemburgNorm_eq_zero_iff hΦc hg).1 hg0] with x hx
      rw [eNorm_eq_nnNorm (g x), show ‖g x‖₊ = 0 from NNReal.eq (by simpa using hx),
        ENNReal.coe_zero, mul_zero]
    rw [lintegral_congr_ae hae, lintegral_zero]; exact zero_le
  rcases eq_or_ne (eLuxemburgNorm Φ f μ) ∞ with hftop | hffin
  · rw [hftop, ENNReal.mul_top two_ne_zero, ENNReal.top_mul hg0]; exact le_top
  rcases eq_or_ne (eLuxemburgNorm (youngComplement Φ) g μ) ∞ with hgtop | hgfin
  · rw [hgtop, mul_assoc, ENNReal.mul_top hf0, ENNReal.mul_top two_ne_zero]; exact le_top
  lift eLuxemburgNorm Φ f μ to ℝ≥0 using hffin with a ha
  lift eLuxemburgNorm (youngComplement Φ) g μ to ℝ≥0 using hgfin with b hb
  have ha0 : 0 < a := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hf0)
  have hb0 : 0 < b := ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hg0)
  have hint_f : ∫⁻ x, Φ (‖f x‖₊ / a) ∂μ ≤ 1 := (eLuxemburgNorm_le_coe_iff hΦ hf ha0).1 ha.symm.le
  have hint_g : ∫⁻ x, youngComplement Φ (‖g x‖₊ / b) ∂μ ≤ 1 :=
    (eLuxemburgNorm_le_coe_iff hΦc hg hb0).1 hb.symm.le
  have hab0 : ((a * b : ℝ≥0) : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (mul_pos ha0 hb0).ne'
  have hdiv_int : (((a * b : ℝ≥0) : ℝ≥0∞))⁻¹ * ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ 2 := by
    have hfn : ∀ x, (((a * b : ℝ≥0) : ℝ≥0∞))⁻¹ * (‖f x‖ₑ * ‖g x‖ₑ) =
        ((‖f x‖₊ / a : ℝ≥0) : ℝ≥0∞) * ((‖g x‖₊ / b : ℝ≥0) : ℝ≥0∞) := fun x ↦ by
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
        ← ENNReal.coe_inv (mul_pos ha0 hb0).ne', ← ENNReal.coe_mul]
      congr 1; field_simp [ha0.ne', hb0.ne']
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hab0)]; simp_rw [hfn]
    have hm : AEMeasurable (fun x ↦ Φ (‖f x‖₊ / a)) μ :=
      hΦ.measurable.comp_aemeasurable (hf.nnNorm.aemeasurable.div_const a)
    refine (lintegral_mono fun _ ↦ mul_le_add_youngComplement Φ _ _).trans ?_
    rw [lintegral_add_left' hm]
    exact (add_le_add hint_f hint_g).trans_eq one_add_one_eq_two
  rw [ENNReal.inv_mul_le_iff hab0 ENNReal.coe_ne_top, mul_comm] at hdiv_int
  exact hdiv_int.trans_eq (by rw [ENNReal.coe_mul, mul_assoc])

/-- **Finite modular implies finite Luxemburg seminorm** for any Young function `Φ`. -/
theorem eLuxemburgNorm_lt_top_of_orliczModular_lt_top {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} (hmod : orliczModular Φ f μ < ∞) :
    eLuxemburgNorm Φ f μ < ∞ := by
  lift orliczModular Φ f μ to ℝ≥0 using hmod.ne with M hM
  set c : ℝ≥0 := max 1 M
  have hc1 : 1 ≤ c := le_max_left 1 M
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hint : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1 := by
    refine (lintegral_mono fun x ↦ by
      simpa [div_eq_inv_mul] using hΦ.map_mul_le (inv_le_one_of_one_le₀ hc1) ‖f x‖₊).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← orliczModular_def, ← hM, ← ENNReal.coe_mul]
    exact ENNReal.coe_le_one_iff.2
      ((inv_mul_le_iff₀ hc0).2 ((le_max_right 1 M).trans_eq (mul_one c).symm))
  exact (iInf₂_le_of_le c hc0 (iInf_le _ hint)).trans_lt ENNReal.coe_lt_top

private lemma satisfiesDelta2_pow_two_mul {Φ : ℝ≥0 → ℝ≥0∞} {K : ℝ≥0}
    (hK : ∀ t : ℝ≥0, Φ (2 * t) ≤ (K : ℝ≥0∞) * Φ t) (n : ℕ) (t : ℝ≥0) :
    Φ (2 ^ n * t) ≤ ((K ^ n : ℝ≥0) : ℝ≥0∞) * Φ t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, mul_assoc, pow_succ, ENNReal.coe_mul, mul_assoc]
      exact (ih (2 * t)).trans (mul_le_mul_of_nonneg_left (hK t) zero_le)

/-- **Global `Δ₂` all-scales modular characterization**:
`eLuxemburgNorm Φ f μ < ∞ ↔ ∀ c : ℝ≥0, 0 < c → ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ < ∞`. -/
theorem eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (hΔ2 : SatisfiesDelta2 Φ) {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm Φ f μ < ∞ ↔ ∀ c : ℝ≥0, 0 < c → ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ < ∞ := by
  refine ⟨fun hfin c hc ↦ ?_, fun hall ↦
    eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ
      (by simpa [orliczModular_def] using hall 1 zero_lt_one)⟩
  obtain ⟨K, hK⟩ := hΔ2
  lift eLuxemburgNorm Φ f μ to ℝ≥0 using hfin.ne with r hr
  obtain ⟨m, hm⟩ := exists_nat_ge (r / c)
  have hrc : r ≤ 2 ^ m * c := (div_le_iff₀ hc).1
    (hm.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
  have hint1 : ∫⁻ x, Φ (‖f x‖₊ / (2 ^ m * c)) ∂μ ≤ 1 :=
    (eLuxemburgNorm_le_coe_iff hΦ hf (mul_pos (pow_pos two_pos m) hc)).1
      (hr.symm.le.trans (ENNReal.coe_le_coe.2 hrc))
  have heq : ∀ x, ‖f x‖₊ / c = 2 ^ m * (‖f x‖₊ / (2 ^ m * c)) := fun x ↦ by
    rw [← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero m two_ne_zero)]
  simp_rw [heq]
  refine ((lintegral_mono fun _ ↦ satisfiesDelta2_pow_two_mul hK m _).trans ?_).trans_lt
    (ENNReal.coe_lt_top (r := K ^ m))
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (mul_le_mul_of_nonneg_left hint1 zero_le).trans_eq (mul_one _)

/-- **Global `Δ₂` unit-modular equivalence**:
`eLuxemburgNorm Φ f μ < ∞ ↔ orliczModular Φ f μ < ∞`. -/
theorem eLuxemburgNorm_lt_top_iff_orliczModular_lt_top {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (hΔ2 : SatisfiesDelta2 Φ) {f : α → E} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    eLuxemburgNorm Φ f μ < ∞ ↔ orliczModular Φ f μ < ∞ :=
  ⟨fun hfin ↦ by
    simpa [orliczModular_def] using
      (eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hΦ hΔ2 hf).1 hfin 1 zero_lt_one,
    eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ⟩

/-- **Global `Δ₂` characterization of `MemOrlicz`.** -/
theorem memOrlicz_iff_orliczModular_lt_top {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (hΔ2 : SatisfiesDelta2 Φ) {f : α → E} {μ : Measure α} :
    MemOrlicz Φ f μ ↔ AEStronglyMeasurable f μ ∧ orliczModular Φ f μ < ∞ :=
  ⟨fun ⟨hf, hlt⟩ ↦ ⟨hf, (eLuxemburgNorm_lt_top_iff_orliczModular_lt_top hΦ hΔ2 hf).1 hlt⟩,
    fun ⟨hf, hmod⟩ ↦ ⟨hf, eLuxemburgNorm_lt_top_of_orliczModular_lt_top hΦ hmod⟩⟩

/-- Every nonnegative power profile `powerYoung p` (`0 ≤ p`) satisfies `SatisfiesDelta2`. -/
theorem satisfiesDelta2_powerYoung {p : ℝ} (hp : 0 ≤ p) : SatisfiesDelta2 (powerYoung p) :=
  ⟨(2 : ℝ≥0) ^ p, fun t ↦ by
    rw [powerYoung_apply, powerYoung_apply, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ hp,
      ENNReal.coe_rpow_of_nonneg 2 hp]⟩

end ModularAndNorm

section ExponentialSeparation
/-- **Failure of global `Δ₂` for `expYoung`.** -/
theorem not_satisfiesDelta2_expYoung : ¬ SatisfiesDelta2 expYoung := by
  rintro ⟨K, hK⟩
  have hexp_pos : 0 < Real.exp ((K + 1 : ℝ≥0) : ℝ) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (by positivity))
  have h2t : Real.exp ((2 * (K + 1) : ℝ≥0) : ℝ) - 1 =
      (Real.exp ((K + 1 : ℝ≥0) : ℝ) + 1) * (Real.exp ((K + 1 : ℝ≥0) : ℝ) - 1) := by
    push_cast; rw [two_mul, Real.exp_add]; ring
  have hle := hK (K + 1)
  rw [expYoung_apply, expYoung_apply, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg K) hexp_pos.le), h2t] at hle
  have hge : Real.exp ((K + 1 : ℝ≥0) : ℝ) + 1 ≤ (K : ℝ) := le_of_mul_le_mul_right hle hexp_pos
  have hexp_gt := Real.add_one_le_exp ((K + 1 : ℝ≥0) : ℝ)
  have hcast : ((K + 1 : ℝ≥0) : ℝ) = (K : ℝ) + 1 := NNReal.coe_add K 1
  linarith

/-- Positive non-vacuity witness for `MeasureTheory.SatisfiesDelta2` among Young functions. -/
theorem exists_satisfiesDelta2 : ∃ Φ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ ∧ SatisfiesDelta2 Φ :=
  ⟨powerYoung 1, isYoungFunction_powerYoung le_rfl, satisfiesDelta2_powerYoung zero_le_one⟩

/-- Negative non-tautology witness for `MeasureTheory.SatisfiesDelta2` among Young functions. -/
theorem exists_not_satisfiesDelta2 : ∃ Φ : ℝ≥0 → ℝ≥0∞, IsYoungFunction Φ ∧ ¬ SatisfiesDelta2 Φ :=
  ⟨expYoung, isYoungFunction_expYoung, not_satisfiesDelta2_expYoung⟩

/-- The logarithmic test profile `x ↦ -(1 / 2) * Real.log x` separating `expYoung` modulars on
`(0, 1)`. -/
def expSeparationProfile (x : ℝ) : ℝ := -(1 / 2) * Real.log x

/-- Definitional unfolding of `MeasureTheory.expSeparationProfile`. -/
theorem expSeparationProfile_def : expSeparationProfile = fun x ↦ -(1 / 2) * Real.log x := (rfl)

/-- Pointwise evaluation of `MeasureTheory.expSeparationProfile`. -/
@[simp, grind =]
theorem expSeparationProfile_apply (x : ℝ) : expSeparationProfile x = -(1 / 2) * Real.log x :=
  (rfl)

/-- `expSeparationProfile` is almost everywhere strongly measurable on `((0, 1), dx)`. -/
theorem aestronglyMeasurable_expSeparationProfile :
    AEStronglyMeasurable expSeparationProfile (volume.restrict (Ioo 0 1)) :=
  (by fun_prop : Measurable fun x : ℝ ↦ -(1 / 2) * Real.log x).aestronglyMeasurable

/-- On `((0, 1), dx)`, `expSeparationProfile` has finite `expYoung` Orlicz modular (`< ∞`). -/
theorem orliczModular_expYoung_expSeparationProfile_lt_top :
    orliczModular expYoung expSeparationProfile (volume.restrict (Ioo 0 1)) < ∞ := by
  rw [orliczModular_def]
  have hcongr : ∫⁻ x in Ioo (0 : ℝ) 1, expYoung ‖expSeparationProfile x‖₊ =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)) - 1) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      have hlog : Real.log x < 0 := Real.log_neg hx.1 hx.2
      have hpos : 0 ≤ expSeparationProfile x := by rw [expSeparationProfile_apply]; linarith
      rw [expYoung_apply, coe_nnNorm, Real.norm_of_nonneg hpos, expSeparationProfile_apply,
        mul_comm (-(1 / 2 : ℝ)), ← Real.rpow_def_of_pos hx.1]
  rw [hcongr]
  refine (setLIntegral_mono (g := fun x : ℝ ↦ ENNReal.ofReal (x ^ (-(1 / 2 : ℝ)))) (by fun_prop)
    fun _ _ ↦ ENNReal.ofReal_le_ofReal (by linarith)).trans_lt ?_
  rw [TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) zero_le_one]; exact ENNReal.ofReal_lt_top

/-- On `((0, 1), dx)`, `expSeparationProfile` belongs to `MemOrlicz expYoung`. -/
theorem memOrlicz_expYoung_expSeparationProfile :
    MemOrlicz expYoung expSeparationProfile (volume.restrict (Ioo 0 1)) :=
  ⟨aestronglyMeasurable_expSeparationProfile,
    eLuxemburgNorm_lt_top_of_orliczModular_lt_top isYoungFunction_expYoung
      orliczModular_expYoung_expSeparationProfile_lt_top⟩

/-- **Exponential modular separation**: `(2 : ℝ) • expSeparationProfile` has infinite modular on
`(0, 1)`. -/
theorem orliczModular_expYoung_two_smul_expSeparationProfile_eq_top :
    orliczModular expYoung ((2 : ℝ) • expSeparationProfile) (volume.restrict (Ioo 0 1)) = ∞ := by
  rw [orliczModular_def]
  have hcongr : ∫⁻ x in Ioo (0 : ℝ) 1, expYoung ‖((2 : ℝ) • expSeparationProfile) x‖₊ =
      ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ) - 1) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      have hlog : Real.log x < 0 := Real.log_neg hx.1 hx.2
      have hval : ((2 : ℝ) • expSeparationProfile) x = -Real.log x := by
        simp only [Pi.smul_apply, smul_eq_mul, expSeparationProfile_apply]; ring
      have hexp : Real.exp (-Real.log x) = x ^ (-1 : ℝ) := by
        rw [Real.rpow_def_of_pos hx.1]; ring_nf
      rw [expYoung_apply, coe_nnNorm, hval, Real.norm_of_nonneg (by linarith), hexp]
  rw [hcongr]
  have hadd : (∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ) - 1)) +
      ∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞) = ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) := by
    rw [← lintegral_add_right _ measurable_const]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hge1 : 1 ≤ x ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]; exact (one_le_inv₀ hx.1).2 hx.2.le
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.2 hge1) zero_le_one, sub_add_cancel]
  have hdiv : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-1 : ℝ)) = ∞ := by
    by_contra hne
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x : ℝ ↦ x ^ (-1 : ℝ) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ Real.rpow_nonneg hx.1.le _
    have hint := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1
      ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) hnn).1 hne)
    norm_num at hint
  by_contra hlt
  have h1 : (∫⁻ _ in Ioo (0 : ℝ) 1, (1 : ℝ≥0∞)) ≠ ∞ := by
    rw [setLIntegral_const, Real.volume_Ioo]; simp
  exact hdiv.not_lt
    (hadd ▸ ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hlt, lt_top_iff_ne_top.2 h1⟩)

/-- **Negative witness for `MemOrlicz` on `(ℝ, volume)`.** The nonzero constant function `1 : ℝ → ℝ`
does not belong to the Orlicz space `L^{powerYoung 1}(volume)` on `ℝ`. -/
theorem not_memOrlicz_powerYoung_one_const_real :
    ¬ MemOrlicz (powerYoung 1) (fun _ : ℝ ↦ (1 : ℝ)) volume := by
  rw [memOrlicz_iff_orliczModular_lt_top (isYoungFunction_powerYoung le_rfl)
    (satisfiesDelta2_powerYoung zero_le_one)]
  rintro ⟨_, hlt⟩
  simp [orliczModular_def, powerYoung_apply] at hlt

/-- **Non-tautology of `MemOrlicz` on `(ℝ, volume)`.** There exist a Young function `Φ` and a
strongly measurable function `f : ℝ → ℝ` failing `MemOrlicz Φ f volume`. -/
theorem exists_not_memOrlicz_real :
    ∃ (Φ : ℝ≥0 → ℝ≥0∞) (f : ℝ → ℝ),
      IsYoungFunction Φ ∧ AEStronglyMeasurable f volume ∧ ¬ MemOrlicz Φ f volume :=
  ⟨powerYoung 1, fun _ ↦ 1, isYoungFunction_powerYoung le_rfl, aestronglyMeasurable_const,
    not_memOrlicz_powerYoung_one_const_real⟩

end ExponentialSeparation
end MeasureTheory
