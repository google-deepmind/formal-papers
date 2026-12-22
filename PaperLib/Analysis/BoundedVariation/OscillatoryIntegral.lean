module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import PaperLib.MeasureTheory.Integral.SecondMeanValue
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Oscillation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Oscillatory Integrals with Bounded-Variation and Absolutely Continuous Weights

This module develops quantitative oscillation bounds for interval integrals weighted by functions
of bounded variation or absolutely continuous functions with bounded-variation derivatives:

1. **Bounded-variation Jordan splitting and Du Bois–Reymond oscillation estimates**
   (`intervalIntegral`): splitting a function of bounded variation on `[a, b]` into two
   nondecreasing nonnegative pieces anchored at `a` whose endpoint sum equals the total variation,
   yielding `O(K)` subinterval and prefix-integral bounds on `[a, b]` as well as integrability
   and interior-anchored `O(K)` bounds on open intervals `(a, b)` via interior trimming.
2. **General-frequency trigonometric integral bounds** (`Real`): extending
   `TauCeti.abs_integral_cos_mul_add_le` to `Real.sin` and to arbitrary nonzero frequencies `ω ≠ 0`.
3. **Bounded-variation trigonometric oscillation bounds** (`intervalIntegral`): `O(|ω|⁻¹)`
   estimates for `∫ x in a..b, g x * cos (ω * x)` and `∫ x in a..b, g x * sin (ω * x)` on closed
   intervals `[a, b]`, uniformly across subintervals `[a, y]` (`y ∈ [a, b]`), and on open
   intervals `(a, b)`.
4. **Integration by parts and `O(|ω|⁻²)` estimates for `AC` weights with `BV` derivatives**
   (`intervalIntegral`): `C¹`-to-`AC`/`BV` bridges on `[a, b]`, trigonometric integration by parts
   for `AbsolutelyContinuousOnInterval` weights, and `O(|ω|⁻¹) + O(|ω|⁻²)` bounds both for
   `deriv g` of bounded variation on `(a, b)` and for an almost-everywhere derivative `g'` of
   bounded variation on `[a, b]`.
5. **Non-vacuity and sharpness witnesses** (`intervalIntegral`): an `O(|ω|⁻¹)` linear weight
   `x` on `[0, 1]`, an `O(ω⁻²)` vanishing-endpoint quadratic weight `x * (1 - x)` on `[0, 1]`,
   and the non-decaying high-frequency oscillation `∫ x in 0..2π, cos (n * x) * cos (n * x) = π`
   when uniform total variation fails.

## Main declarations

- `intervalIntegral.exists_monotoneOn_split_Icc`: anchored Jordan decomposition of a
  bounded-variation function on `[a, b]` whose endpoint sum equals
  `(eVariationOn g (Icc a b)).toReal`.
- `intervalIntegral.abs_integral_mul_le_of_boundedVariationOn_of_subinterval`,
  `intervalIntegral.abs_integral_mul_le_of_boundedVariationOn`: Du Bois–Reymond oscillation bounds
  on `[a, b]` from uniform subinterval or prefix primitive bounds.
- `intervalIntegral.intervalIntegrable_mul_of_boundedVariationOn_Ioo`,
  `intervalIntegral.abs_integral_mul_le_of_boundedVariationOn_Ioo`: interval integrability and
  Du Bois–Reymond oscillation bound for weights of bounded variation on `(a, b)`.
- `Real.abs_integral_sin_mul_add_le`, `Real.abs_integral_cos_mul_add_le_of_ne_zero`,
  `Real.abs_integral_sin_mul_add_le_of_ne_zero`: general-frequency trigonometric oscillation
  bounds for `k > 0` and `ω ≠ 0`.
- `intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn`,
  `intervalIntegral.abs_integral_mul_sin_le_of_boundedVariationOn`,
  `intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn_of_mem_Icc`,
  `intervalIntegral.abs_integral_mul_sin_le_of_boundedVariationOn_of_mem_Icc`,
  `intervalIntegral.abs_integral_mul_cos_le_of_boundedVariationOn_Ioo`,
  `intervalIntegral.abs_integral_mul_sin_le_of_boundedVariationOn_Ioo`: `O(|ω|⁻¹)` oscillatory
  cosine and sine estimates for bounded-variation weights on `[a, b]`, uniformly on `[a, y]`,
  and on `(a, b)`.
- `intervalIntegral.boundedVariationOn_of_contDiffOn_one`,
  `intervalIntegral.absolutelyContinuousOnInterval_of_contDiffOn_one`: `C¹` regularity bridges on
  closed intervals `[a, b]`.
- `intervalIntegral.integral_mul_cos_eq_ibp_of_absolutelyContinuousOnInterval`,
  `intervalIntegral.integral_mul_sin_eq_ibp_of_absolutelyContinuousOnInterval`: integration by parts
  against `cos (ω * x)` and `sin (ω * x)` for absolutely continuous weights.
- `intervalIntegral.abs_integral_mul_cos_le_of_absolutelyContinuousOnInterval_Ioo`,
  `intervalIntegral.abs_integral_mul_sin_le_of_absolutelyContinuousOnInterval_Ioo`,
  `intervalIntegral.abs_integral_mul_cos_le_of_absolutelyContinuousOnInterval_of_ae_hasDerivAt`,
  `intervalIntegral.abs_integral_mul_sin_le_of_absolutelyContinuousOnInterval_of_ae_hasDerivAt`:
  `O(|ω|⁻¹) + O(|ω|⁻²)` bounds for absolutely continuous weights with bounded-variation
  derivatives on `(a, b)` or a.e. derivatives on `[a, b]`.
- `intervalIntegral.abs_integral_id_mul_cos_le`,
  `intervalIntegral.abs_integral_quad_mul_sin_le`,
  `intervalIntegral.integral_cos_mul_cos_two_pi`,
  `intervalIntegral.not_tendsto_integral_cos_sq`: concrete witnesses and high-frequency sharpness
  counterexample.

## References

* Mirza Karamehmedović, Faouzi Triki, *Localization and the landscape function for regular
  Sturm-Liouville operators*, arXiv:2306.16137 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### 1. BV decomposition and Du Bois–Reymond oscillation estimates -/

namespace intervalIntegral

section BoundedVariationSplitting

/-- An anchored Jordan decomposition on `[a, b]` (`a ≤ b`): if `g` has bounded variation on
`Set.Icc a b`, then there exist functions `p₀, q₀ : ℝ → ℝ` monotone nondecreasing on `Set.Icc a b`
with `p₀ a = 0`, `q₀ a = 0`, `0 ≤ p₀ x`, `0 ≤ q₀ x`, `g x = g a + p₀ x - q₀ x` for all
`x ∈ Set.Icc a b`, and `p₀ b + q₀ b = (eVariationOn g (Set.Icc a b)).toReal`. -/
theorem exists_monotoneOn_split_Icc {a b : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hg : BoundedVariationOn g (Icc a b)) :
    ∃ p₀ q₀ : ℝ → ℝ, MonotoneOn p₀ (Icc a b) ∧ MonotoneOn q₀ (Icc a b) ∧
      p₀ a = 0 ∧ q₀ a = 0 ∧
      (∀ x ∈ Icc a b, 0 ≤ p₀ x ∧ 0 ≤ q₀ x ∧ g x = g a + p₀ x - q₀ x) ∧
      p₀ b + q₀ b = (eVariationOn g (Icc a b)).toReal := by
  obtain ⟨p, q, hp, hq, hpq, hvar⟩ :=
    hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  let p₀ : ℝ → ℝ := fun x ↦ p x - p a
  let q₀ : ℝ → ℝ := fun x ↦ q x - q a
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hp₀ : MonotoneOn p₀ (Icc a b) :=
    fun x hx y hy hxy ↦ sub_le_sub_right (hp hx hy hxy) (p a)
  have hq₀ : MonotoneOn q₀ (Icc a b) :=
    fun x hx y hy hxy ↦ sub_le_sub_right (hq hx hy hxy) (q a)
  refine ⟨p₀, q₀, hp₀, hq₀, sub_self _, sub_self _, fun x hx ↦ ?_, ?_⟩
  · have hgx : g x = p x - q x := congrFun hpq x
    have hga : g a = p a - q a := congrFun hpq a
    refine ⟨sub_nonneg.mpr (hp ha hx hx.1), sub_nonneg.mpr (hq ha hx hx.1), ?_⟩
    dsimp only [p₀, q₀]
    linarith
  · calc
      p₀ b + q₀ b = (p b - p a) + (q b - q a) := rfl
      _ = variationOnFromTo g (Icc a b) a b := hvar a ha b hb
      _ = (eVariationOn g (Icc a b ∩ Icc a b)).toReal :=
        variationOnFromTo.eq_of_le g (Icc a b) hab
      _ = (eVariationOn g (Icc a b)).toReal := by rw [inter_self]

private lemma abs_integral_mul_le_of_boundedVariationOn_aux {a b M₀ K₀ : ℝ} {g h : ℝ → ℝ}
    (hab : a ≤ b) (hg : BoundedVariationOn g (Icc a b))
    (hh : IntervalIntegrable h volume a b)
    (hM₀ : |∫ x in a..b, h x| ≤ M₀)
    (hK₀ : ∀ ξ ∈ Icc a b, |∫ x in ξ..b, h x| ≤ K₀) :
    |∫ x in a..b, g x * h x| ≤ |g a| * M₀ + (eVariationOn g (Icc a b)).toReal * K₀ := by
  obtain ⟨p₀, q₀, hp₀, hq₀, hpa, hqa, hsplit, hpq_sum⟩ := exists_monotoneOn_split_Icc hab hg
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hpb_nn : 0 ≤ p₀ b := (hsplit b hb).1
  have hqb_nn : 0 ≤ q₀ b := (hsplit b hb).2.1
  have hh_ga : IntervalIntegrable (fun x ↦ g a * h x) volume a b := hh.const_mul (g a)
  have hh_p : IntervalIntegrable (fun x ↦ p₀ x * h x) volume a b :=
    hh.monotoneOn_mul (uIcc_of_le hab ▸ hp₀)
  have hh_q : IntervalIntegrable (fun x ↦ q₀ x * h x) volume a b :=
    hh.monotoneOn_mul (uIcc_of_le hab ▸ hq₀)
  have heq : EqOn (fun x ↦ g x * h x) (fun x ↦ g a * h x + p₀ x * h x - q₀ x * h x) (uIcc a b) := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hxg := (hsplit x hx).2.2
    dsimp only
    rw [hxg]
    ring
  rw [integral_congr heq, integral_sub (hh_ga.add hh_p) hh_q, integral_add hh_ga hh_p,
    integral_const_mul]
  obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_Icc_integral_mul_eq_of_monotoneOn hab hp₀ hh
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_Icc_integral_mul_eq_of_monotoneOn hab hq₀ hh
  rw [hpa, zero_mul, zero_add] at hξ₁_eq
  rw [hqa, zero_mul, zero_add] at hξ₂_eq
  rw [hξ₁_eq, hξ₂_eq]
  have htri :
      |g a * (∫ x in a..b, h x) + p₀ b * (∫ x in ξ₁..b, h x) - q₀ b * (∫ x in ξ₂..b, h x)| ≤
        |g a| * |∫ x in a..b, h x| + p₀ b * |∫ x in ξ₁..b, h x| + q₀ b * |∫ x in ξ₂..b, h x| := by
    calc
      |g a * (∫ x in a..b, h x) + p₀ b * (∫ x in ξ₁..b, h x) - q₀ b * (∫ x in ξ₂..b, h x)|
          ≤ |g a * (∫ x in a..b, h x) + p₀ b * (∫ x in ξ₁..b, h x)| +
            |q₀ b * (∫ x in ξ₂..b, h x)| := abs_sub _ _
      _ ≤ |g a * (∫ x in a..b, h x)| + |p₀ b * (∫ x in ξ₁..b, h x)| +
            |q₀ b * (∫ x in ξ₂..b, h x)| := by gcongr; exact abs_add_le _ _
      _ = |g a| * |∫ x in a..b, h x| + p₀ b * |∫ x in ξ₁..b, h x| +
            q₀ b * |∫ x in ξ₂..b, h x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpb_nn, abs_of_nonneg hqb_nn]
  calc
    |g a * (∫ x in a..b, h x) + p₀ b * (∫ x in ξ₁..b, h x) - q₀ b * (∫ x in ξ₂..b, h x)|
        ≤ |g a| * |∫ x in a..b, h x| + p₀ b * |∫ x in ξ₁..b, h x| +
          q₀ b * |∫ x in ξ₂..b, h x| := htri
    _ ≤ |g a| * M₀ + p₀ b * K₀ + q₀ b * K₀ := by
        gcongr
        · exact hK₀ ξ₁ hξ₁
        · exact hK₀ ξ₂ hξ₂
    _ = |g a| * M₀ + (eVariationOn g (Icc a b)).toReal * K₀ := by
        rw [← hpq_sum]
        ring

/-- **Du Bois–Reymond oscillation bound from subinterval bounds**: if `a ≤ b`, `g` has bounded
variation on `Set.Icc a b`, `h` is interval-integrable on `a..b`, and `|∫ x in u..v, h x| ≤ K`
for all `u ≤ v` in `Set.Icc a b`, then
`|∫ x in a..b, g x * h x| ≤ (|g a| + (eVariationOn g (Icc a b)).toReal) * K`. -/
theorem abs_integral_mul_le_of_boundedVariationOn_of_subinterval {a b K : ℝ} {g h : ℝ → ℝ}
    (hab : a ≤ b) (hg : BoundedVariationOn g (Icc a b))
    (hh : IntervalIntegrable h volume a b)
    (hbound : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → |∫ x in u..v, h x| ≤ K) :
    |∫ x in a..b, g x * h x| ≤ (|g a| + (eVariationOn g (Icc a b)).toReal) * K := by
  have haux := abs_integral_mul_le_of_boundedVariationOn_aux hab hg hh
    (hbound a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab)
    (fun ξ hξ ↦ hbound ξ hξ b ⟨hab, le_rfl⟩ hξ.2)
  linarith

/-- **Du Bois–Reymond oscillation bound from prefix bounds**: if `a ≤ b`, `g` has bounded
variation on `Set.Icc a b`, `h` is interval-integrable on `a..b`, and `|∫ t in a..x, h t| ≤ M`
for all `x ∈ Set.Icc a b`, then
`|∫ x in a..b, g x * h x| ≤ (|g a| + 2 * (eVariationOn g (Icc a b)).toReal) * M`. -/
theorem abs_integral_mul_le_of_boundedVariationOn {a b M : ℝ} {g h : ℝ → ℝ}
    (hab : a ≤ b) (hg : BoundedVariationOn g (Icc a b))
    (hh : IntervalIntegrable h volume a b)
    (hbound : ∀ x ∈ Icc a b, |∫ t in a..x, h t| ≤ M) :
    |∫ x in a..b, g x * h x| ≤ (|g a| + 2 * (eVariationOn g (Icc a b)).toReal) * M := by
  have hsub : ∀ ξ ∈ Icc a b, |∫ x in ξ..b, h x| ≤ 2 * M := by
    intro ξ hξ
    have hh_aξ : IntervalIntegrable h volume a ξ :=
      hh.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ hξ))
    rw [← integral_interval_sub_left hh hh_aξ]
    calc
      |(∫ x in a..b, h x) - ∫ x in a..ξ, h x|
          ≤ |∫ x in a..b, h x| + |∫ x in a..ξ, h x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbound b ⟨hab, le_rfl⟩) (hbound ξ hξ)
      _ = 2 * M := by ring
  have haux := abs_integral_mul_le_of_boundedVariationOn_aux hab hg hh
    (hbound b ⟨hab, le_rfl⟩) hsub
  linarith

private lemma monotone_ext_Ioo {a b c V : ℝ} {f : ℝ → ℝ}
    (hV : 0 ≤ V) (hf : MonotoneOn f (Ioo a b))
    (hbd : ∀ x ∈ Ioo a b, |f x - f c| ≤ V) :
    let fext : ℝ → ℝ := fun x ↦ if x ≤ a then f c - V else if b ≤ x then f c + V else f x
    Monotone fext ∧ EqOn fext f (Ioo a b) := by
  intro fext
  have hf_left : ∀ {x}, x ≤ a → fext x = f c - V := fun hx ↦ by
    dsimp only [fext]; split_ifs; rfl
  have hf_right : ∀ {x}, a < x → b ≤ x → fext x = f c + V := fun hxa hxb ↦ by
    dsimp only [fext]
    split_ifs with h1
    · exact False.elim (not_le_of_gt hxa h1)
    · rfl
  have hf_mid : ∀ {x}, x ∈ Ioo a b → fext x = f x := fun hx ↦ by
    dsimp only [fext]
    split_ifs with hxa hxb
    · exact False.elim (not_le_of_gt hx.1 hxa)
    · exact False.elim (not_le_of_gt hx.2 hxb)
    · rfl
  have hlow : ∀ y : ℝ, a < y → f c - V ≤ fext y := by
    intro y hy
    by_cases hyb : b ≤ y
    · rw [hf_right hy hyb]; linarith
    · rw [hf_mid ⟨hy, lt_of_not_ge hyb⟩]
      linarith [(abs_le.mp (hbd y ⟨hy, lt_of_not_ge hyb⟩)).1]
  have hhigh : ∀ x : ℝ, x < b → fext x ≤ f c + V := by
    intro x hx
    by_cases hxa : x ≤ a
    · rw [hf_left hxa]; linarith
    · rw [hf_mid ⟨lt_of_not_ge hxa, hx⟩]
      linarith [(abs_le.mp (hbd x ⟨lt_of_not_ge hxa, hx⟩)).2]
  refine ⟨fun x y hxy ↦ ?_, fun x hx ↦ hf_mid hx⟩
  by_cases hy_a : y ≤ a
  · rw [hf_left (hxy.trans hy_a), hf_left hy_a]
  · have hy_gt : a < y := lt_of_not_ge hy_a
    by_cases hx_a : x ≤ a
    · rw [hf_left hx_a]
      exact hlow y hy_gt
    · have hx_gt : a < x := lt_of_not_ge hx_a
      by_cases hx_b : b ≤ x
      · rw [hf_right hx_gt hx_b, hf_right hy_gt (hx_b.trans hxy)]
      · have hx_lt : x < b := lt_of_not_ge hx_b
        by_cases hy_b : b ≤ y
        · rw [hf_right hy_gt hy_b]
          exact hhigh x hx_lt
        · rw [hf_mid ⟨hx_gt, hx_lt⟩, hf_mid ⟨hy_gt, lt_of_not_ge hy_b⟩]
          exact hf ⟨hx_gt, hx_lt⟩ ⟨hy_gt, lt_of_not_ge hy_b⟩ hxy

private lemma split_piece_abs_sub_le {a b c : ℝ} {g p q : ℝ → ℝ}
    (hg : BoundedVariationOn g (Ioo a b)) (hc : c ∈ Ioo a b)
    (hp : MonotoneOn p (Ioo a b)) (hq : MonotoneOn q (Ioo a b))
    (hvar : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      (p y - p x) + (q y - q x) = variationOnFromTo g (Ioo a b) x y) :
    (∀ x ∈ Ioo a b, |p x - p c| ≤ (eVariationOn g (Ioo a b)).toReal) ∧
      (∀ x ∈ Ioo a b, |q x - q c| ≤ (eVariationOn g (Ioo a b)).toReal) := by
  let V : ℝ := (eVariationOn g (Ioo a b)).toReal
  have hsub : ∀ x ∈ Ioo a b,
      |p x - p c| ≤ V ∧ |q x - q c| ≤ V := by
    intro x hx
    rcases le_total c x with hcx | hxc
    · have h1 : 0 ≤ p x - p c := sub_nonneg.mpr (hp hc hx hcx)
      have h2 : 0 ≤ q x - q c := sub_nonneg.mpr (hq hc hx hcx)
      have hsum : (p x - p c) + (q x - q c) = variationOnFromTo g (Ioo a b) c x := hvar c hc x hx
      have hle : variationOnFromTo g (Ioo a b) c x ≤ V :=
        (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hg)
      rw [abs_of_nonneg h1, abs_of_nonneg h2]
      exact ⟨by linarith, by linarith⟩
    · have h1 : 0 ≤ p c - p x := sub_nonneg.mpr (hp hx hc hxc)
      have h2 : 0 ≤ q c - q x := sub_nonneg.mpr (hq hx hc hxc)
      have hsum : (p c - p x) + (q c - q x) = variationOnFromTo g (Ioo a b) x c := hvar x hx c hc
      have hle : variationOnFromTo g (Ioo a b) x c ≤ V :=
        (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hg)
      rw [abs_sub_comm (p x) (p c), abs_of_nonneg h1, abs_sub_comm (q x) (q c), abs_of_nonneg h2]
      exact ⟨by linarith, by linarith⟩
  exact ⟨fun x hx ↦ (hsub x hx).1, fun x hx ↦ (hsub x hx).2⟩

/-- If `a < b`, `g` has bounded variation on `Set.Ioo a b`, and `h` is interval-integrable on
`a..b`, then `fun x ↦ g x * h x` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_mul_of_boundedVariationOn_Ioo {a b : ℝ} {g h : ℝ → ℝ}
    (hab : a < b) (hg : BoundedVariationOn g (Ioo a b))
    (hh : IntervalIntegrable h volume a b) :
    IntervalIntegrable (fun x ↦ g x * h x) volume a b := by
  let c : ℝ := (a + b) / 2
  have hca : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc : c ∈ Ioo a b := ⟨hca, hcb⟩
  let V : ℝ := (eVariationOn g (Ioo a b)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨p, q, hp, hq, hpq, hvar⟩ :=
    hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  obtain ⟨hp_bd, hq_bd⟩ := split_piece_abs_sub_le hg hc hp hq hvar
  obtain ⟨hp_ext, hp_eq⟩ := monotone_ext_Ioo hV hp hp_bd
  obtain ⟨hq_ext, hq_eq⟩ := monotone_ext_Ioo hV hq hq_bd
  let pext : ℝ → ℝ := fun x ↦ if x ≤ a then p c - V else if b ≤ x then p c + V else p x
  let qext : ℝ → ℝ := fun x ↦ if x ≤ a then q c - V else if b ≤ x then q c + V else q x
  have hgext_meas :
      AEStronglyMeasurable (fun x ↦ (pext x - qext x) * h x) (volume.restrict (Ι a b)) :=
    (hp_ext.measurable.sub hq_ext.measurable).aestronglyMeasurable.mul
      hh.aestronglyMeasurable_restrict_uIoc
  have hae_Ioo : ∀ᵐ x ∂volume.restrict (Ι a b), x ∈ Ioo a b := by
    rw [uIoc_of_le hab.le, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [Measure.ae_ne volume b] with x hxb hx
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have hae_eq :
      (fun x ↦ (pext x - qext x) * h x) =ᵐ[volume.restrict (Ι a b)] (fun x ↦ g x * h x) := by
    filter_upwards [hae_Ioo] with x hx
    have hpx : pext x = p x := hp_eq hx
    have hqx : qext x = q x := hq_eq hx
    have hgx : g x = p x - q x := congrFun hpq x
    rw [hpx, hqx, hgx]
  have hmeas : AEStronglyMeasurable (fun x ↦ g x * h x) (volume.restrict (Ι a b)) :=
    hgext_meas.congr hae_eq
  have hdom :
      (fun x ↦ ‖g x * h x‖) ≤ᵐ[volume.restrict (Ι a b)] (fun x ↦ (|g c| + V) * |h x|) := by
    filter_upwards [hae_Ioo] with x hx
    have hgx_bd : |g x| ≤ |g c| + V := by
      calc
        |g x| = |g c + (g x - g c)| := by ring_nf
        _ ≤ |g c| + |g x - g c| := abs_add_le _ _
        _ ≤ |g c| + V := by
          gcongr
          rw [← Real.dist_eq]
          exact hg.dist_le hx hc
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hgx_bd (abs_nonneg _)
  exact (hh.abs.const_mul (|g c| + V)).mono_fun' hmeas hdom

/-- **Open-interval Du Bois–Reymond oscillation bound**: if `a < b`, `g` has bounded variation
on `Set.Ioo a b`, `h` is interval-integrable on `a..b`, and `|∫ x in u..v, h x| ≤ K` for
all `u ≤ v` in `Set.Ioo a b`, then
`|∫ x in a..b, g x * h x| ≤ (|g ((a + b) / 2)| + 2 * (eVariationOn g (Ioo a b)).toReal) * K`. -/
theorem abs_integral_mul_le_of_boundedVariationOn_Ioo {a b K : ℝ} {g h : ℝ → ℝ}
    (hab : a < b) (hg : BoundedVariationOn g (Ioo a b))
    (hh : IntervalIntegrable h volume a b)
    (hbound : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, u ≤ v → |∫ x in u..v, h x| ≤ K) :
    |∫ x in a..b, g x * h x| ≤
      (|g ((a + b) / 2)| + 2 * (eVariationOn g (Ioo a b)).toReal) * K := by
  have hgh := intervalIntegrable_mul_of_boundedVariationOn_Ioo hab hg hh
  let F : ℝ → ℝ := fun y ↦ ∫ x in a..y, g x * h x
  have hF : ContinuousOn F (Icc a b) :=
    uIcc_of_le hab.le ▸ continuousOn_primitive_interval' hgh left_mem_uIcc
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (hbound c hc c hc le_rfl)
  have hhalf_pos : 0 < (b - a) / 2 := by linarith
  have h_ev : Ioo 0 ((b - a) / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hhalf_pos
  have hT_tendsto :
      Tendsto (fun δ ↦ ∫ x in (a + δ)..(b - δ), g x * h x) (𝓝[>] 0)
        (𝓝 (∫ x in a..b, g x * h x)) := by
    have ha_t : Tendsto (fun δ : ℝ ↦ a + δ) (𝓝[>] 0) (𝓝[Icc a b] a) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun δ : ℝ ↦ a + δ) (𝓝[>] 0) (𝓝 (a + 0)) :=
          (tendsto_const_nhds.add tendsto_id).mono_left nhdsWithin_le_nhds
        simpa using h0
      · filter_upwards [h_ev] with δ hδ
        exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hb_t : Tendsto (fun δ : ℝ ↦ b - δ) (𝓝[>] 0) (𝓝[Icc a b] b) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun δ : ℝ ↦ b - δ) (𝓝[>] 0) (𝓝 (b - 0)) :=
          (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
        simpa using h0
      · filter_upwards [h_ev] with δ hδ
        exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    have hFa : Tendsto (fun δ ↦ F (a + δ)) (𝓝[>] 0) (𝓝 (F a)) :=
      (hF a ⟨le_rfl, hab.le⟩).tendsto.comp ha_t
    have hFa0 : Tendsto (fun δ ↦ F (a + δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [F] using hFa
    have hFb : Tendsto (fun δ ↦ F (b - δ)) (𝓝[>] 0) (𝓝 (∫ x in a..b, g x * h x)) :=
      (hF b ⟨hab.le, le_rfl⟩).tendsto.comp hb_t
    have hdiff := hFb.sub hFa0
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [h_ev] with δ hδ
    have haδ : a + δ ∈ uIcc a b := by
      rw [uIcc_of_le hab.le]
      exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hbδ : b - δ ∈ uIcc a b := by
      rw [uIcc_of_le hab.le]
      exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    exact integral_interval_sub_left (hgh.mono_set (uIcc_subset_uIcc_left hbδ))
      (hgh.mono_set (uIcc_subset_uIcc_left haδ))
  have hT_abs_tendsto :
      Tendsto (fun δ ↦ |∫ x in (a + δ)..(b - δ), g x * h x|) (𝓝[>] 0)
        (𝓝 |∫ x in a..b, g x * h x|) :=
    hT_tendsto.abs
  have hT_le : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      |∫ x in (a + δ)..(b - δ), g x * h x| ≤
        (|g c| + 2 * (eVariationOn g (Ioo a b)).toReal) * K := by
    filter_upwards [h_ev] with δ hδ
    have hle : a + δ ≤ b - δ := by linarith [hδ.2]
    have hsub : Icc (a + δ) (b - δ) ⊆ Ioo a b := fun x hx ↦
      ⟨by linarith [hδ.1, hx.1], by linarith [hδ.1, hx.2]⟩
    have haδ_mem : a + δ ∈ Ioo a b := hsub ⟨le_rfl, hle⟩
    have hg_sub : BoundedVariationOn g (Icc (a + δ) (b - δ)) := hg.mono hsub
    have hh_sub : IntervalIntegrable h volume (a + δ) (b - δ) :=
      hh.mono_set (by rw [uIcc_of_le hle, uIcc_of_le hab.le]; exact hsub.trans Ioo_subset_Icc_self)
    have hsub_bd := abs_integral_mul_le_of_boundedVariationOn_of_subinterval hle hg_sub hh_sub
      (fun u hu v hv huv ↦ hbound u (hsub hu) v (hsub hv) huv)
    have hga_bd : |g (a + δ)| ≤ |g c| + (eVariationOn g (Ioo a b)).toReal := by
      calc
        |g (a + δ)| = |g c + (g (a + δ) - g c)| := by ring_nf
        _ ≤ |g c| + |g (a + δ) - g c| := abs_add_le _ _
        _ ≤ |g c| + (eVariationOn g (Ioo a b)).toReal := by
          gcongr
          rw [← Real.dist_eq]
          exact hg.dist_le haδ_mem hc
    have hvar_bd :
        (eVariationOn g (Icc (a + δ) (b - δ))).toReal ≤ (eVariationOn g (Ioo a b)).toReal :=
      ENNReal.toReal_mono hg (eVariationOn.mono g hsub)
    calc
      |∫ x in (a + δ)..(b - δ), g x * h x|
          ≤ (|g (a + δ)| + (eVariationOn g (Icc (a + δ) (b - δ))).toReal) * K := hsub_bd
      _ ≤ (|g c| + (eVariationOn g (Ioo a b)).toReal + (eVariationOn g (Ioo a b)).toReal) * K := by
          gcongr
      _ = (|g c| + 2 * (eVariationOn g (Ioo a b)).toReal) * K := by ring
  exact le_of_tendsto hT_abs_tendsto hT_le

end BoundedVariationSplitting

end intervalIntegral

/-! ### 2. General-frequency trigonometric oscillation bounds -/

namespace Real

/-- For `k > 0`, `|∫ x in a..b, sin (k * x + c)| ≤ 2 / k`. -/
theorem abs_integral_sin_mul_add_le {k : ℝ} (hk : 0 < k) (a b c : ℝ) :
    |∫ x in a..b, sin (k * x + c)| ≤ 2 / k := by
  have heq : ∀ x : ℝ, sin (k * x + c) = cos (k * x + (c - π / 2)) := fun x ↦ by
    rw [show k * x + (c - π / 2) = (k * x + c) - π / 2 by ring, cos_sub_pi_div_two]
  simp_rw [heq]
  exact TauCeti.abs_integral_cos_mul_add_le hk a b (c - π / 2)

/-- For any nonzero frequency `ω ≠ 0`, `|∫ x in a..b, cos (ω * x + c)| ≤ 2 / |ω|`. -/
theorem abs_integral_cos_mul_add_le_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (a b c : ℝ) :
    |∫ x in a..b, cos (ω * x + c)| ≤ 2 / |ω| := by
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · rw [abs_of_neg hneg]
    have heq : ∀ x : ℝ, cos (ω * x + c) = cos ((-ω) * x + (-c)) := fun x ↦ by
      rw [show (-ω) * x + (-c) = -(ω * x + c) by ring, cos_neg]
    simp_rw [heq]
    exact TauCeti.abs_integral_cos_mul_add_le (neg_pos.mpr hneg) a b (-c)
  · rw [abs_of_pos hpos]
    exact TauCeti.abs_integral_cos_mul_add_le hpos a b c

/-- For any nonzero frequency `ω ≠ 0`, `|∫ x in a..b, sin (ω * x + c)| ≤ 2 / |ω|`. -/
theorem abs_integral_sin_mul_add_le_of_ne_zero {ω : ℝ} (hω : ω ≠ 0) (a b c : ℝ) :
    |∫ x in a..b, sin (ω * x + c)| ≤ 2 / |ω| := by
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · rw [abs_of_neg hneg]
    have heq : ∀ x : ℝ, sin (ω * x + c) = -sin ((-ω) * x + (-c)) := fun x ↦ by
      calc
        sin (ω * x + c) = -sin (-(ω * x + c)) := by rw [sin_neg, neg_neg]
        _ = -sin ((-ω) * x + (-c)) := by ring_nf
    simp_rw [heq, intervalIntegral.integral_neg, abs_neg]
    exact abs_integral_sin_mul_add_le (neg_pos.mpr hneg) a b (-c)
  · rw [abs_of_pos hpos]
    exact abs_integral_sin_mul_add_le hpos a b c

end Real

/-! ### 3. Bounded-variation trigonometric specializations -/

namespace intervalIntegral

section BoundedVariationTrig

private lemma intervalIntegrable_cos_mul (ω a b : ℝ) :
    IntervalIntegrable (fun x ↦ Real.cos (ω * x)) volume a b :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable a b

private lemma intervalIntegrable_sin_mul (ω a b : ℝ) :
    IntervalIntegrable (fun x ↦ Real.sin (ω * x)) volume a b :=
  (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a b

/-- Oscillatory cosine bound on `[a, b]` (`a ≤ b`) for a bounded-variation weight `g`:
`|∫ x in a..b, g x * cos (ω * x)| ≤ (|g a| + (eVariationOn g (Icc a b)).toReal) * (2 / |ω|)`. -/
theorem abs_integral_mul_cos_le_of_boundedVariationOn {a b ω : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hω : ω ≠ 0) (hg : BoundedVariationOn g (Icc a b)) :
    |∫ x in a..b, g x * Real.cos (ω * x)| ≤
      (|g a| + (eVariationOn g (Icc a b)).toReal) * (2 / |ω|) :=
  abs_integral_mul_le_of_boundedVariationOn_of_subinterval hab hg
    (intervalIntegrable_cos_mul ω a b)
    (fun u _ v _ _ ↦ by simpa using Real.abs_integral_cos_mul_add_le_of_ne_zero hω u v 0)

/-- Oscillatory sine bound on `[a, b]` (`a ≤ b`) for a bounded-variation weight `g`:
`|∫ x in a..b, g x * sin (ω * x)| ≤ (|g a| + (eVariationOn g (Icc a b)).toReal) * (2 / |ω|)`. -/
theorem abs_integral_mul_sin_le_of_boundedVariationOn {a b ω : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hω : ω ≠ 0) (hg : BoundedVariationOn g (Icc a b)) :
    |∫ x in a..b, g x * Real.sin (ω * x)| ≤
      (|g a| + (eVariationOn g (Icc a b)).toReal) * (2 / |ω|) :=
  abs_integral_mul_le_of_boundedVariationOn_of_subinterval hab hg
    (intervalIntegrable_sin_mul ω a b)
    (fun u _ v _ _ ↦ by simpa using Real.abs_integral_sin_mul_add_le_of_ne_zero hω u v 0)

/-- Uniform prefix cosine bound over `y ∈ Set.Icc a b` for a bounded-variation weight `g` on
`Set.Icc a b`. -/
theorem abs_integral_mul_cos_le_of_boundedVariationOn_of_mem_Icc {a b ω y : ℝ} {g : ℝ → ℝ}
    (hω : ω ≠ 0) (hg : BoundedVariationOn g (Icc a b)) (hy : y ∈ Icc a b) :
    |∫ x in a..y, g x * Real.cos (ω * x)| ≤
      (|g a| + (eVariationOn g (Icc a b)).toReal) * (2 / |ω|) := by
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right hy.2
  refine (abs_integral_mul_cos_le_of_boundedVariationOn hy.1 hω (hg.mono hsub)).trans ?_
  have hvar : (eVariationOn g (Icc a y)).toReal ≤ (eVariationOn g (Icc a b)).toReal :=
    ENNReal.toReal_mono hg (eVariationOn.mono g hsub)
  have hpos : 0 ≤ 2 / |ω| := by positivity
  gcongr

/-- Uniform prefix sine bound over `y ∈ Set.Icc a b` for a bounded-variation weight `g` on
`Set.Icc a b`. -/
theorem abs_integral_mul_sin_le_of_boundedVariationOn_of_mem_Icc {a b ω y : ℝ} {g : ℝ → ℝ}
    (hω : ω ≠ 0) (hg : BoundedVariationOn g (Icc a b)) (hy : y ∈ Icc a b) :
    |∫ x in a..y, g x * Real.sin (ω * x)| ≤
      (|g a| + (eVariationOn g (Icc a b)).toReal) * (2 / |ω|) := by
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc_right hy.2
  refine (abs_integral_mul_sin_le_of_boundedVariationOn hy.1 hω (hg.mono hsub)).trans ?_
  have hvar : (eVariationOn g (Icc a y)).toReal ≤ (eVariationOn g (Icc a b)).toReal :=
    ENNReal.toReal_mono hg (eVariationOn.mono g hsub)
  have hpos : 0 ≤ 2 / |ω| := by positivity
  gcongr

/-- Open-interval oscillatory cosine bound on `(a, b)` (`a < b`) for a weight `g` of bounded
variation on `Set.Ioo a b`. -/
theorem abs_integral_mul_cos_le_of_boundedVariationOn_Ioo {a b ω : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hω : ω ≠ 0) (hg : BoundedVariationOn g (Ioo a b)) :
    |∫ x in a..b, g x * Real.cos (ω * x)| ≤
      (|g ((a + b) / 2)| + 2 * (eVariationOn g (Ioo a b)).toReal) * (2 / |ω|) :=
  abs_integral_mul_le_of_boundedVariationOn_Ioo hab hg
    (intervalIntegrable_cos_mul ω a b)
    (fun u _ v _ _ ↦ by simpa using Real.abs_integral_cos_mul_add_le_of_ne_zero hω u v 0)

/-- Open-interval oscillatory sine bound on `(a, b)` (`a < b`) for a weight `g` of bounded
variation on `Set.Ioo a b`. -/
theorem abs_integral_mul_sin_le_of_boundedVariationOn_Ioo {a b ω : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hω : ω ≠ 0) (hg : BoundedVariationOn g (Ioo a b)) :
    |∫ x in a..b, g x * Real.sin (ω * x)| ≤
      (|g ((a + b) / 2)| + 2 * (eVariationOn g (Ioo a b)).toReal) * (2 / |ω|) :=
  abs_integral_mul_le_of_boundedVariationOn_Ioo hab hg
    (intervalIntegrable_sin_mul ω a b)
    (fun u _ v _ _ ↦ by simpa using Real.abs_integral_sin_mul_add_le_of_ne_zero hω u v 0)

end BoundedVariationTrig

/-! ### 4. Integration by parts and `O(|ω|⁻²)` bounds for `AC` weights -/

section AbsolutelyContinuousOscillation

/-- A `C¹` function on `Set.Icc a b` (`a ≤ b`) is absolutely continuous on `a..b`. -/
theorem absolutelyContinuousOnInterval_of_contDiffOn_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {g : ℝ → E} (hab : a ≤ b) (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    AbsolutelyContinuousOnInterval g a b :=
  (uIcc_of_le hab ▸ hg).absolutelyContinuousOnInterval

/-- A `C¹` function on `Set.Icc a b` (`a ≤ b`) has bounded variation on `Set.Icc a b`. -/
theorem boundedVariationOn_of_contDiffOn_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {g : ℝ → E} (hab : a ≤ b) (hg : ContDiffOn ℝ 1 g (Icc a b)) :
    BoundedVariationOn g (Icc a b) :=
  uIcc_of_le hab ▸ (absolutelyContinuousOnInterval_of_contDiffOn_one hab hg).boundedVariationOn

private lemma lipschitzWith_sin_div (ω : ℝ) :
    LipschitzWith 1 (fun x : ℝ ↦ Real.sin (ω * x) / ω) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  by_cases hω : ω = 0
  · subst hω
    simp
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
  calc
    |Real.sin (ω * x) - Real.sin (ω * y)| / |ω|
        ≤ |ω * x - ω * y| / |ω| := div_le_div_of_nonneg_right
          (by simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (ω * x) (ω * y))
          (abs_nonneg ω)
    _ = |ω * (x - y)| / |ω| := by ring_nf
    _ = |x - y| := by rw [abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hω)]

private lemma lipschitzWith_neg_cos_div (ω : ℝ) :
    LipschitzWith 1 (fun x : ℝ ↦ -Real.cos (ω * x) / ω) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  by_cases hω : ω = 0
  · subst hω
    simp
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
  calc
    |-Real.cos (ω * x) - -Real.cos (ω * y)| / |ω|
        = |Real.cos (ω * x) - Real.cos (ω * y)| / |ω| := by rw [← abs_neg]; ring_nf
    _ ≤ |ω * x - ω * y| / |ω| := div_le_div_of_nonneg_right
          (by simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (ω * x) (ω * y))
          (abs_nonneg ω)
    _ = |ω * (x - y)| / |ω| := by ring_nf
    _ = |x - y| := by rw [abs_mul, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hω)]

/-- Integration by parts against `cos (ω * x)` (`ω ≠ 0`) for an absolutely continuous weight
`g` on `uIcc a b`. -/
theorem integral_mul_cos_eq_ibp_of_absolutelyContinuousOnInterval {a b ω : ℝ} {g : ℝ → ℝ}
    (hω : ω ≠ 0) (hg : AbsolutelyContinuousOnInterval g a b) :
    ∫ x in a..b, g x * Real.cos (ω * x) =
      (g b * Real.sin (ω * b) - g a * Real.sin (ω * a)) / ω -
        (∫ x in a..b, deriv g x * Real.sin (ω * x)) / ω := by
  let S : ℝ → ℝ := fun x ↦ Real.sin (ω * x) / ω
  have hS : AbsolutelyContinuousOnInterval S a b :=
    (lipschitzWith_sin_div ω).lipschitzOnWith.absolutelyContinuousOnInterval
  have hS_deriv : ∀ x : ℝ, deriv S x = Real.cos (ω * x) := fun x ↦ by
    have hd : HasDerivAt S (Real.cos (ω * x) * ω / ω) x :=
      ((Real.hasDerivAt_sin (ω * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul ω)).div_const ω
    rw [hd.deriv, mul_div_cancel_right₀ _ hω]
  have hibp := hg.integral_mul_deriv_eq_deriv_mul hS
  simp_rw [hS_deriv] at hibp
  rw [hibp]
  have hsub : ∫ x in a..b, deriv g x * S x = (∫ x in a..b, deriv g x * Real.sin (ω * x)) / ω := by
    simp only [S, ← mul_div_assoc, intervalIntegral.integral_div]
  rw [hsub]
  dsimp only [S]
  ring

/-- Integration by parts against `sin (ω * x)` (`ω ≠ 0`) for an absolutely continuous weight
`g` on `uIcc a b`. -/
theorem integral_mul_sin_eq_ibp_of_absolutelyContinuousOnInterval {a b ω : ℝ} {g : ℝ → ℝ}
    (hω : ω ≠ 0) (hg : AbsolutelyContinuousOnInterval g a b) :
    ∫ x in a..b, g x * Real.sin (ω * x) =
      (g a * Real.cos (ω * a) - g b * Real.cos (ω * b)) / ω +
        (∫ x in a..b, deriv g x * Real.cos (ω * x)) / ω := by
  let C : ℝ → ℝ := fun x ↦ -Real.cos (ω * x) / ω
  have hC : AbsolutelyContinuousOnInterval C a b :=
    (lipschitzWith_neg_cos_div ω).lipschitzOnWith.absolutelyContinuousOnInterval
  have hC_deriv : ∀ x : ℝ, deriv C x = Real.sin (ω * x) := fun x ↦ by
    have hd : HasDerivAt C (-( (-Real.sin (ω * x)) * ω ) / ω) x :=
      (((Real.hasDerivAt_cos (ω * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul ω)).neg).div_const ω
    rw [hd.deriv]
    field_simp
  have hibp := hg.integral_mul_deriv_eq_deriv_mul hC
  simp_rw [hC_deriv] at hibp
  rw [hibp]
  have hsub : ∫ x in a..b, deriv g x * C x = -(∫ x in a..b, deriv g x * Real.cos (ω * x)) / ω := by
    have hpt : ∀ x : ℝ, deriv g x * C x = -(deriv g x * Real.cos (ω * x)) / ω := fun x ↦ by
      dsimp only [C]; ring
    simp_rw [hpt, intervalIntegral.integral_div, intervalIntegral.integral_neg]
  rw [hsub]
  dsimp only [C]
  ring

private lemma abs_ibp_trig_bound_aux {I B R C ω : ℝ} (hω : ω ≠ 0)
    (hI : I = B / ω - R / ω ∨ I = B / ω + R / ω)
    (hB : |B| ≤ C)
    {M : ℝ} (hR : |R| ≤ M * (2 / |ω|)) :
    |I| ≤ C / |ω| + M * (2 / ω ^ 2) := by
  have htri : |I| ≤ |B| / |ω| + |R| / |ω| := by
    rcases hI with rfl | rfl
    · calc
        |B / ω - R / ω| ≤ |B / ω| + |R / ω| := abs_sub _ _
        _ = |B| / |ω| + |R| / |ω| := by rw [abs_div, abs_div]
    · calc
        |B / ω + R / ω| ≤ |B / ω| + |R / ω| := abs_add_le _ _
        _ = |B| / |ω| + |R| / |ω| := by rw [abs_div, abs_div]
  have hsq : (2 / |ω|) / |ω| = 2 / ω ^ 2 := by
    rw [div_div, ← sq, sq_abs]
  calc
    |I| ≤ |B| / |ω| + |R| / |ω| := htri
    _ ≤ C / |ω| + (M * (2 / |ω|)) / |ω| := by gcongr
    _ = C / |ω| + M * (2 / ω ^ 2) := by rw [mul_div_assoc, hsq]

private lemma abs_sub_trig_mul_le {a b u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |a * u - b * v| ≤ |a| + |b| := by
  calc
    |a * u - b * v| ≤ |a * u| + |b * v| := abs_sub _ _
    _ = |a| * |u| + |b| * |v| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * 1 + |b| * 1 := by gcongr
    _ = |a| + |b| := by ring

/-- `O(|ω|⁻¹) + O(|ω|⁻²)` oscillatory cosine bound for an absolutely continuous weight `g` on
`[a, b]` (`a < b`) whose derivative `deriv g` has bounded variation on `Set.Ioo a b`. -/
theorem abs_integral_mul_cos_le_of_absolutelyContinuousOnInterval_Ioo {a b ω : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hω : ω ≠ 0) (hg : AbsolutelyContinuousOnInterval g a b)
    (hg' : BoundedVariationOn (deriv g) (Ioo a b)) :
    |∫ x in a..b, g x * Real.cos (ω * x)| ≤
      (|g a| + |g b|) / |ω| +
        (|deriv g ((a + b) / 2)| + 2 * (eVariationOn (deriv g) (Ioo a b)).toReal) * (2 / ω ^ 2) :=
  abs_ibp_trig_bound_aux hω
    (Or.inl (integral_mul_cos_eq_ibp_of_absolutelyContinuousOnInterval hω hg))
    ((abs_sub_trig_mul_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans_eq
      (add_comm _ _))
    (abs_integral_mul_sin_le_of_boundedVariationOn_Ioo hab hω hg')

/-- `O(|ω|⁻¹) + O(|ω|⁻²)` oscillatory sine bound for an absolutely continuous weight `g` on
`[a, b]` (`a < b`) whose derivative `deriv g` has bounded variation on `Set.Ioo a b`. -/
theorem abs_integral_mul_sin_le_of_absolutelyContinuousOnInterval_Ioo {a b ω : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hω : ω ≠ 0) (hg : AbsolutelyContinuousOnInterval g a b)
    (hg' : BoundedVariationOn (deriv g) (Ioo a b)) :
    |∫ x in a..b, g x * Real.sin (ω * x)| ≤
      (|g a| + |g b|) / |ω| +
        (|deriv g ((a + b) / 2)| + 2 * (eVariationOn (deriv g) (Ioo a b)).toReal) * (2 / ω ^ 2) :=
  abs_ibp_trig_bound_aux hω
    (Or.inr (integral_mul_sin_eq_ibp_of_absolutelyContinuousOnInterval hω hg))
    (abs_sub_trig_mul_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
    (abs_integral_mul_cos_le_of_boundedVariationOn_Ioo hab hω hg')

private lemma integral_deriv_mul_eq_of_ae_hasDerivAt {a b : ℝ} {g g' φ : ℝ → ℝ} (hab : a ≤ b)
    (hderiv : ∀ᵐ x, x ∈ Icc a b → HasDerivAt g (g' x) x) :
    ∫ x in a..b, deriv g x * φ x = ∫ x in a..b, g' x * φ x := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  filter_upwards [hderiv] with x hx hmem
  rw [(hx (Ioc_subset_Icc_self hmem)).deriv]

/-- `O(|ω|⁻¹) + O(|ω|⁻²)` oscillatory cosine bound for an absolutely continuous weight `g` on
`[a, b]` (`a ≤ b`) having an almost-everywhere derivative `g'` of bounded variation on
`Set.Icc a b`. -/
theorem abs_integral_mul_cos_le_of_absolutelyContinuousOnInterval_of_ae_hasDerivAt
    {a b ω : ℝ} {g g' : ℝ → ℝ} (hab : a ≤ b) (hω : ω ≠ 0)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hderiv : ∀ᵐ x, x ∈ Icc a b → HasDerivAt g (g' x) x)
    (hg' : BoundedVariationOn g' (Icc a b)) :
    |∫ x in a..b, g x * Real.cos (ω * x)| ≤
      (|g a| + |g b|) / |ω| + (|g' a| + (eVariationOn g' (Icc a b)).toReal) * (2 / ω ^ 2) := by
  have hibp := integral_mul_cos_eq_ibp_of_absolutelyContinuousOnInterval hω hg
  rw [integral_deriv_mul_eq_of_ae_hasDerivAt hab hderiv] at hibp
  exact abs_ibp_trig_bound_aux hω (Or.inl hibp)
    ((abs_sub_trig_mul_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)).trans_eq
      (add_comm _ _))
    (abs_integral_mul_sin_le_of_boundedVariationOn hab hω hg')

/-- `O(|ω|⁻¹) + O(|ω|⁻²)` oscillatory sine bound for an absolutely continuous weight `g` on
`[a, b]` (`a ≤ b`) having an almost-everywhere derivative `g'` of bounded variation on
`Set.Icc a b`. -/
theorem abs_integral_mul_sin_le_of_absolutelyContinuousOnInterval_of_ae_hasDerivAt
    {a b ω : ℝ} {g g' : ℝ → ℝ} (hab : a ≤ b) (hω : ω ≠ 0)
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hderiv : ∀ᵐ x, x ∈ Icc a b → HasDerivAt g (g' x) x)
    (hg' : BoundedVariationOn g' (Icc a b)) :
    |∫ x in a..b, g x * Real.sin (ω * x)| ≤
      (|g a| + |g b|) / |ω| + (|g' a| + (eVariationOn g' (Icc a b)).toReal) * (2 / ω ^ 2) := by
  have hibp := integral_mul_sin_eq_ibp_of_absolutelyContinuousOnInterval hω hg
  rw [integral_deriv_mul_eq_of_ae_hasDerivAt hab hderiv] at hibp
  exact abs_ibp_trig_bound_aux hω (Or.inr hibp)
    (abs_sub_trig_mul_le (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
    (abs_integral_mul_cos_le_of_boundedVariationOn hab hω hg')

end AbsolutelyContinuousOscillation

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive `O(|ω|⁻¹)` witness: for the linear weight `x` on `[0, 1]` and any `ω ≠ 0`,
`|∫ x in (0 : ℝ)..1, x * cos (ω * x)| ≤ 2 / |ω|`. -/
theorem abs_integral_id_mul_cos_le {ω : ℝ} (hω : ω ≠ 0) :
    |∫ x in (0 : ℝ)..1, x * Real.cos (ω * x)| ≤ 2 / |ω| := by
  have h := abs_integral_mul_cos_le_of_boundedVariationOn (a := (0 : ℝ)) (b := 1)
    (g := id) zero_le_one hω (BoundedVariationOn.id_Icc 0 1)
  simpa [eVariationOn_id_Icc] using h

/-- Positive `O(ω⁻²)` witness: for the vanishing-endpoint quadratic weight `x * (1 - x)` on
`[0, 1]` and any `ω ≠ 0`, `|∫ x in (0 : ℝ)..1, (x * (1 - x)) * sin (ω * x)| ≤ 6 / ω ^ 2`. -/
theorem abs_integral_quad_mul_sin_le {ω : ℝ} (hω : ω ≠ 0) :
    |∫ x in (0 : ℝ)..1, x * (1 - x) * Real.sin (ω * x)| ≤ 6 / ω ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ x * (1 - x)
  let g' : ℝ → ℝ := fun x ↦ 1 - 2 * x
  have hg_cont : ContDiffOn ℝ 1 g (Icc 0 1) :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).contDiffOn
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    absolutelyContinuousOnInterval_of_contDiffOn_one zero_le_one hg_cont
  have hderiv : ∀ᵐ x, x ∈ Icc (0 : ℝ) 1 → HasDerivAt g (g' x) x := by
    refine Filter.Eventually.of_forall fun x _ ↦ ?_
    have hd := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
    exact hd.congr_deriv (by dsimp [g']; ring)
  have hneg_mono : MonotoneOn (fun x ↦ 2 * x - 1) (Icc (0 : ℝ) 1) :=
    fun x _ y _ hxy ↦ by linarith
  have hvar_eq : eVariationOn g' (Icc (0 : ℝ) 1) = ENNReal.ofReal 2 := by
    have heq :
        eVariationOn g' (Icc (0 : ℝ) 1) = eVariationOn (fun x ↦ 2 * x - 1) (Icc (0 : ℝ) 1) := by
      calc
        eVariationOn g' (Icc (0 : ℝ) 1) = eVariationOn (-g') (Icc (0 : ℝ) 1) :=
          eVariationOn.neg.symm
        _ = eVariationOn (fun x ↦ 2 * x - 1) (Icc (0 : ℝ) 1) :=
          eVariationOn.congr fun x _ ↦ by dsimp [g']; ring
    rw [heq, ← inter_self (Icc (0 : ℝ) 1), hneg_mono.eVariationOn_eq (by simp) (by simp)]
    norm_num
  have hg'_bv : BoundedVariationOn g' (Icc 0 1) := by
    simp [BoundedVariationOn, hvar_eq]
  have h := abs_integral_mul_sin_le_of_absolutelyContinuousOnInterval_of_ae_hasDerivAt
    zero_le_one hω hg_ac hderiv hg'_bv
  rw [hvar_eq, ENNReal.toReal_ofReal (by norm_num)] at h
  dsimp only [g, g'] at h
  norm_num at h
  calc
    |∫ x in (0 : ℝ)..1, x * (1 - x) * Real.sin (ω * x)| ≤ 3 * (2 / ω ^ 2) := h
    _ = 6 / ω ^ 2 := by ring

/-- Exact `L²([0, 2π])` norm identity: for every integer `n ≥ 1`,
`∫ x in (0 : ℝ)..(2 * π), cos (n * x) * cos (n * x) = π`. -/
theorem integral_cos_mul_cos_two_pi {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * x) * Real.cos ((n : ℝ) * x) = Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : (fun x : ℝ ↦ Real.cos ((n : ℝ) * x) * Real.cos ((n : ℝ) * x)) =
      fun x ↦ Real.cos ((n : ℝ) * x) ^ 2 := by
    ext x
    rw [sq]
  rw [hsq, integral_comp_mul_left (fun u ↦ Real.cos u ^ 2) hn_pos.ne', mul_zero, smul_eq_mul,
    integral_cos_sq]
  have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * n)
  rw [hsin, Real.sin_zero, mul_zero, mul_zero, sub_zero, sub_zero, zero_add]
  field_simp [hn_pos.ne']

/-- Sharpness counterexample (boundedness alone without uniform total-variation control does not
imply oscillatory decay): `∫ x in 0..2π, cos (n * x) * cos (n * x) = π` for all `n ≥ 1`, so the
sequence fails to converge to `0` as `n → ∞`. -/
theorem not_tendsto_integral_cos_sq :
    ¬ Tendsto (fun n : ℕ ↦
        ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * x) * Real.cos ((n : ℝ) * x))
      atTop (𝓝 0) := by
  intro hlim
  have hconst : Tendsto (fun _ : ℕ ↦ Real.pi) atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact integral_cos_mul_cos_two_pi hn
  exact Real.pi_ne_zero (tendsto_const_nhds_iff.mp hconst)

end Witnesses

end intervalIntegral
