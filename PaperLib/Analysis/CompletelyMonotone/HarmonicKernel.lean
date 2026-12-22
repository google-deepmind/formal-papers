module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.LevyKhintchine.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.CompletelyMonotone.Composition

/-!
# Harmonic Kernels, Harmonic Transforms, and Bernstein Representation

This module develops the real and complex harmonic kernels on `[0, 1]` and the associated
harmonic Bernstein and harmonic moment transforms of finite Borel measures on `unitInterval`:

1. **Harmonic-number kernels (totalization-guarded)**: `HarmonicMoment.harmonicBernsteinKernel` and
   `HarmonicMoment.harmonicMomentKernel`, guarding the removable singularities at `t = 0` and
   `t = 1` so that `harmonicBernsteinKernel 0 t = if t = 0 then 1 else 0`,
   `harmonicBernsteinKernel 1 t = 1`, and `harmonicMomentKernel 0 t = 1`.
2. **Kernel estimates and calculus**: nonnegativity, uniform upper bounds, monotonicity in `s`,
   continuity on `[0, 1]` for `s > 0`, and measurability of `harmonicBernsteinKernel`; FTC uniform
   bound `‖harmonicMomentKernel z t‖ ≤ ‖z + 1‖` on `{z : ℂ | 0 ≤ z.re} × [0, 1]` via
   `intervalIntegral.integral_cpow`, complex derivative formula on `{z : ℂ | 0 < z.re}`, and
   uniform derivative bound `‖deriv (fun w : ℂ ↦ harmonicMomentKernel w t) z‖ ≤ 1`.
3. **Harmonic transforms and Lévy–Khintchine theorem**: `HarmonicMoment.harmonicBernsteinTransform`
   and `HarmonicMoment.harmonicMomentTransform`, integrability, real-to-complex bridge, evaluation
   at `0`, `1`, and natural numbers, explicit construction of the Lévy measure
   `HarmonicMoment.harmonicLevyMeasure` proving
   `HarmonicMoment.isBernsteinFunction_harmonicBernsteinTransform`, strict positivity dichotomy on
   `(0, ∞)` for nonzero measures, half-step concavity inequality, holomorphicity on
   `{z : ℂ | 0 < z.re}`, and continuity on `{z : ℂ | 0 ≤ z.re}`.

## Main declarations

* `HarmonicMoment.harmonicBernsteinKernel`, `HarmonicMoment.harmonicBernsteinKernel_def`,
  `HarmonicMoment.harmonicBernsteinKernel_natCast_add_one`,
  `HarmonicMoment.harmonicBernsteinKernel_nonneg`,
  `HarmonicMoment.harmonicBernsteinKernel_le_of_mem_Icc`,
  `HarmonicMoment.harmonicBernsteinKernel_monotoneOn`,
  `HarmonicMoment.continuousOn_harmonicBernsteinKernel_Icc`,
  `HarmonicMoment.measurable_harmonicBernsteinKernel`
* `HarmonicMoment.harmonicMomentKernel`, `HarmonicMoment.harmonicMomentKernel_def`,
  `HarmonicMoment.harmonicMomentKernel_natCast`, `HarmonicMoment.harmonicMomentKernel_ofReal`,
  `HarmonicMoment.norm_harmonicMomentKernel_le`, `HarmonicMoment.hasDerivAt_harmonicMomentKernel`,
  `HarmonicMoment.norm_deriv_harmonicMomentKernel_le`
* `HarmonicMoment.harmonicBernsteinTransform`, `HarmonicMoment.harmonicMomentTransform`,
  `HarmonicMoment.harmonicLevyMeasure`,
  `HarmonicMoment.isBernsteinLevyMeasure_harmonicLevyMeasure`,
  `HarmonicMoment.harmonicBernsteinTransform_eq_bernsteinLevyKhintchineExponent`,
  `HarmonicMoment.isBernsteinFunction_harmonicBernsteinTransform`,
  `HarmonicMoment.harmonicBernsteinTransform_pos`,
  `HarmonicMoment.harmonicBernsteinTransform_add_half_le_two_mul`,
  `HarmonicMoment.differentiableOn_harmonicMomentTransform`,
  `HarmonicMoment.continuousOn_harmonicMomentTransform`

## References

* Yuerang Li, Zipeng Wang, *On the converse of the Shimorin--Peláez--Rättyä--Wick theorem*,
  arXiv:2604.10464 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal unitInterval

namespace HarmonicMoment

/-! ### 1. Real harmonic-Bernstein kernel -/

/-- Totalization-guarded real harmonic-Bernstein kernel `(s, t) ↦ (1 - t ^ s) / (1 - t)`,
returning `s` at `t = 1` and `1` at `t = 0` to avoid the `0 ^ 0 = 1` discontinuity at `s = 0`. -/
def harmonicBernsteinKernel (s t : ℝ) : ℝ :=
  if t = 1 then s else if t = 0 then 1 else (1 - t ^ s) / (1 - t)

/-- Definitional unfolding of `harmonicBernsteinKernel`. -/
theorem harmonicBernsteinKernel_def (s t : ℝ) :
    harmonicBernsteinKernel s t =
      if t = 1 then s else if t = 0 then 1 else (1 - t ^ s) / (1 - t) := by
  rfl

/-- At `t = 1`, `harmonicBernsteinKernel s 1` evaluates to `s`. -/
@[simp, grind =]
theorem harmonicBernsteinKernel_one_right (s : ℝ) :
    harmonicBernsteinKernel s 1 = s := by
  rw [harmonicBernsteinKernel_def]; simp

/-- At `t = 0`, `harmonicBernsteinKernel s 0` evaluates to `1`. -/
@[simp, grind =]
theorem harmonicBernsteinKernel_zero_right (s : ℝ) :
    harmonicBernsteinKernel s 0 = 1 := by
  rw [harmonicBernsteinKernel_def]; simp

/-- Away from `t = 0` and `t = 1`, `harmonicBernsteinKernel s t = (1 - t ^ s) / (1 - t)`. -/
theorem harmonicBernsteinKernel_of_ne (s : ℝ) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    harmonicBernsteinKernel s t = (1 - t ^ s) / (1 - t) := by
  rw [harmonicBernsteinKernel_def]; simp [ht0, ht1]

/-- At `s = 0`, `harmonicBernsteinKernel 0 t` equals `1` if `t = 0` and `0` otherwise. -/
@[simp, grind =]
theorem harmonicBernsteinKernel_zero_left (t : ℝ) :
    harmonicBernsteinKernel 0 t = if t = 0 then 1 else 0 := by
  rw [harmonicBernsteinKernel_def]
  by_cases ht1 : t = 1
  · simp [ht1]
  · by_cases ht0 : t = 0 <;> simp [ht0, ht1]

/-- At `s = 1`, `harmonicBernsteinKernel 1 t` equals `1` identically. -/
@[simp, grind =]
theorem harmonicBernsteinKernel_one_left (t : ℝ) :
    harmonicBernsteinKernel 1 t = 1 := by
  rw [harmonicBernsteinKernel_def]
  by_cases ht1 : t = 1
  · simp [ht1]
  · by_cases ht0 : t = 0
    · simp [ht0]
    · simp [ht0, ht1, sub_ne_zero.mpr (Ne.symm ht1)]

/-- At `s = n + 1` (`n : ℕ`), `harmonicBernsteinKernel ((n : ℝ) + 1) t` equals the geometric
partial sum `∑ k ∈ Finset.range (n + 1), t ^ k`. -/
theorem harmonicBernsteinKernel_natCast_add_one (n : ℕ) (t : ℝ) :
    harmonicBernsteinKernel ((n : ℝ) + 1) t = ∑ k ∈ Finset.range (n + 1), t ^ k := by
  by_cases ht1 : t = 1
  · subst ht1; simp
  · by_cases ht0 : t = 0
    · subst ht0
      rw [harmonicBernsteinKernel_zero_right, Finset.sum_range_succ']
      simp
    · rw [harmonicBernsteinKernel_of_ne _ ht0 ht1]
      have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast, Real.rpow_natCast]
      have hgeom : (∑ k ∈ Finset.range (n + 1), t ^ k) * (1 - t) = 1 - t ^ (n + 1) := by
        simpa using geom_sum_mul_neg t (n + 1)
      exact ((eq_div_iff (sub_ne_zero.mpr (Ne.symm ht1))).mpr hgeom).symm

/-- For `s ≥ 0` and `t ∈ [0, 1]`, `harmonicBernsteinKernel s t ≥ 0`. -/
theorem harmonicBernsteinKernel_nonneg {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ harmonicBernsteinKernel s t := by
  by_cases ht1 : t = 1
  · simpa [ht1] using hs
  · by_cases ht0 : t = 0
    · simp [ht0]
    · rw [harmonicBernsteinKernel_of_ne s ht0 ht1]
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hrpow : t ^ s ≤ 1 := Real.rpow_le_one ht_pos.le ht.2 hs
      exact div_nonneg (sub_nonneg.mpr hrpow) (sub_nonneg.mpr ht_lt.le)

/-- For `s ≤ 1` and `t ∈ [0, 1]`, `harmonicBernsteinKernel s t ≤ 1`. -/
theorem harmonicBernsteinKernel_le_one {s t : ℝ} (hs1 : s ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : harmonicBernsteinKernel s t ≤ 1 := by
  by_cases ht1 : t = 1
  · simpa [ht1] using hs1
  · by_cases ht0 : t = 0
    · simp [ht0]
    · rw [harmonicBernsteinKernel_of_ne s ht0 ht1]
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hrpow : t ≤ t ^ s := by
        simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 hs1
      exact (div_le_one (sub_pos.mpr ht_lt)).mpr (sub_le_sub_left hrpow 1)

/-- For `1 ≤ s` and `t ∈ [0, 1]`, `harmonicBernsteinKernel s t ≤ s`. -/
theorem harmonicBernsteinKernel_le_self {s t : ℝ} (hs : 1 ≤ s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    harmonicBernsteinKernel s t ≤ s := by
  by_cases ht1 : t = 1
  · simp [ht1]
  · by_cases ht0 : t = 0
    · simpa [ht0] using hs
    · rw [harmonicBernsteinKernel_of_ne s ht0 ht1]
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hint : ∫ u in t..1, u ^ (s - 1) = (1 - t ^ s) / s := by
        have h := integral_rpow (a := t) (b := 1) (Or.inl (by linarith : -1 < s - 1))
        simpa [sub_add_cancel] using h
      have hcont : ContinuousOn (fun u : ℝ ↦ u ^ (s - 1)) (Set.Icc t 1) :=
        fun u hu ↦ (Real.continuousAt_rpow_const u (s - 1)
          (Or.inl (ht_pos.trans_le hu.1).ne')).continuousWithinAt
      have hmono : ∫ u in t..1, u ^ (s - 1) ≤ ∫ _ in t..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on ht_lt.le
          (hcont.intervalIntegrable_of_Icc ht_lt.le) intervalIntegrable_const fun u hu ↦ ?_
        exact Real.rpow_le_one (ht_pos.le.trans hu.1) hu.2 (sub_nonneg.mpr hs)
      rw [hint, intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
      have hs_pos : 0 < s := zero_lt_one.trans_le hs
      have hnum : 1 - t ^ s ≤ s * (1 - t) := by
        rwa [div_le_iff₀ hs_pos, mul_comm _ s] at hmono
      exact (div_le_iff₀ (sub_pos.mpr ht_lt)).mpr hnum

/-- Uniform upper bound on `[0, 1]` for `harmonicBernsteinKernel`: for `t ∈ [0, 1]`,
`harmonicBernsteinKernel s t ≤ max s 1`. -/
theorem harmonicBernsteinKernel_le_of_mem_Icc {s t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : harmonicBernsteinKernel s t ≤ max s 1 := by
  rcases le_total s 1 with hs1 | hs1
  · exact (harmonicBernsteinKernel_le_one hs1 ht).trans (le_max_right s 1)
  · exact (harmonicBernsteinKernel_le_self hs1 ht).trans (le_max_left s 1)

/-- For fixed `t ∈ [0, 1]`, `s ↦ harmonicBernsteinKernel s t` is monotone nondecreasing on
`[0, ∞)`. -/
theorem harmonicBernsteinKernel_monotoneOn {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MonotoneOn (fun s : ℝ ↦ harmonicBernsteinKernel s t) (Set.Ici 0) := by
  intro s₁ _ s₂ _ hs₁₂
  dsimp only
  by_cases ht1 : t = 1
  · simpa [ht1] using hs₁₂
  · by_cases ht0 : t = 0
    · simp [ht0]
    · rw [harmonicBernsteinKernel_of_ne s₁ ht0 ht1, harmonicBernsteinKernel_of_ne s₂ ht0 ht1]
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hrpow : t ^ s₂ ≤ t ^ s₁ := Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 hs₁₂
      exact div_le_div_of_nonneg_right (sub_le_sub_left hrpow 1) (sub_nonneg.mpr ht_lt.le)

/-- For `0 < s`, `harmonicBernsteinKernel s` is continuous on all of `ℝ`. -/
theorem continuous_harmonicBernsteinKernel {s : ℝ} (hs : 0 < s) :
    Continuous (harmonicBernsteinKernel s) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases ht1 : t₀ = 1
  · subst ht1
    rw [ContinuousAt, harmonicBernsteinKernel_one_right, tendsto_iff_seq_tendsto]
    intro u hu
    have hslope : Tendsto (slope (fun x : ℝ ↦ x ^ s) 1) (𝓝[≠] 1) (𝓝 s) := by
      have hderiv : HasDerivAt (fun x : ℝ ↦ x ^ s) s 1 := by
        simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := s) (Or.inl one_ne_zero)
      exact hasDerivAt_iff_tendsto_slope.mp hderiv
    have hcont_at : Tendsto (fun t : ℝ ↦ harmonicBernsteinKernel s t) (𝓝 1) (𝓝 s) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 1 hδ) fun t ht ↦ ?_
      by_cases hteq : t = 1
      · simpa [hteq] using hε
      · have hsl : slope (fun x : ℝ ↦ x ^ s) 1 t = harmonicBernsteinKernel s t := by
          rw [slope_def_field, Real.one_rpow]
          by_cases ht0 : t = 0
          · subst ht0
            rw [harmonicBernsteinKernel_zero_right, Real.zero_rpow hs.ne']
            ring
          · rw [harmonicBernsteinKernel_of_ne s ht0 hteq]
            have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm hteq)
            have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr hteq
            field_simp [h1t, ht1']
            ring
        rw [← hsl]
        exact hball hteq (Metric.mem_ball.mp ht)
    exact hcont_at.comp hu
  · have h_eq : harmonicBernsteinKernel s =ᶠ[𝓝 t₀] fun t : ℝ ↦ (1 - t ^ s) / (1 - t) := by
      refine Filter.eventually_of_mem (isOpen_ne.mem_nhds ht1) fun t ht ↦ ?_
      by_cases ht0 : t = 0
      · subst ht0; simp [Real.zero_rpow hs.ne']
      · exact harmonicBernsteinKernel_of_ne s ht0 ht
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 - t ^ s) / (1 - t)) t₀ :=
      ContinuousAt.div
        (continuousAt_const.sub (Real.continuous_rpow_const hs.le).continuousAt)
        (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (Ne.symm ht1))
    rw [ContinuousAt]
    have hval : harmonicBernsteinKernel s t₀ = (1 - t₀ ^ s) / (1 - t₀) := h_eq.eq_of_nhds
    rw [hval]
    exact hcont.tendsto.congr' h_eq.symm

/-- For `0 < s`, `harmonicBernsteinKernel s` is continuous on `[0, 1]`. -/
theorem continuousOn_harmonicBernsteinKernel_Icc {s : ℝ} (hs : 0 < s) :
    ContinuousOn (harmonicBernsteinKernel s) (Set.Icc 0 1) :=
  (continuous_harmonicBernsteinKernel hs).continuousOn

/-- For every `s : ℝ`, `harmonicBernsteinKernel s` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_harmonicBernsteinKernel (s : ℝ) :
    Measurable (harmonicBernsteinKernel s) := by
  rw [funext (harmonicBernsteinKernel_def s)]
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_const.sub (measurable_id.pow_const s)).div (measurable_const.sub measurable_id)

/-! ### 2. Complex harmonic moment kernel -/

/-- Totalization-guarded complex harmonic moment kernel `(z, t) ↦ (1 - t ^ (z + 1)) / (1 - t)`,
returning `z + 1` at `t = 1` and `1` at `t = 0`. -/
def harmonicMomentKernel (z : ℂ) (t : ℝ) : ℂ :=
  if t = 1 then z + 1 else if t = 0 then 1 else (1 - (t : ℂ) ^ (z + 1)) / (1 - (t : ℂ))

/-- Definitional unfolding of `harmonicMomentKernel`. -/
theorem harmonicMomentKernel_def (z : ℂ) (t : ℝ) :
    harmonicMomentKernel z t =
      if t = 1 then z + 1 else if t = 0 then 1 else (1 - (t : ℂ) ^ (z + 1)) / (1 - (t : ℂ)) := by
  rfl

/-- At `t = 1`, `harmonicMomentKernel z 1` evaluates to `z + 1`. -/
@[simp, grind =]
theorem harmonicMomentKernel_one_right (z : ℂ) :
    harmonicMomentKernel z 1 = z + 1 := by
  rw [harmonicMomentKernel_def]; simp

/-- At `t = 0`, `harmonicMomentKernel z 0` evaluates to `1`. -/
@[simp, grind =]
theorem harmonicMomentKernel_zero_right (z : ℂ) :
    harmonicMomentKernel z 0 = 1 := by
  rw [harmonicMomentKernel_def]; simp

/-- Away from `t = 0` and `t = 1`, `harmonicMomentKernel z t = (1 - t ^ (z + 1)) / (1 - t)`. -/
theorem harmonicMomentKernel_of_ne (z : ℂ) {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    harmonicMomentKernel z t = (1 - (t : ℂ) ^ (z + 1)) / (1 - (t : ℂ)) := by
  rw [harmonicMomentKernel_def]; simp [ht0, ht1]

/-- At `z = 0`, `harmonicMomentKernel 0 t` equals `1` identically. -/
@[simp, grind =]
theorem harmonicMomentKernel_zero_left (t : ℝ) :
    harmonicMomentKernel 0 t = 1 := by
  rw [harmonicMomentKernel_def]
  by_cases ht1 : t = 1
  · simp [ht1]
  · by_cases ht0 : t = 0
    · simp [ht0]
    · have hne : (1 : ℂ) - (t : ℂ) ≠ 0 := by
        rw [sub_ne_zero]; exact Ne.symm (Complex.ofReal_ne_one.mpr ht1)
      simp [ht0, ht1, div_self hne]

/-- At `z = (n : ℂ)` (`n : ℕ`), `harmonicMomentKernel (n : ℂ) t` equals the finite geometric sum
`∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ k`. -/
theorem harmonicMomentKernel_natCast (n : ℕ) (t : ℝ) :
    harmonicMomentKernel (n : ℂ) t = ∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ k := by
  by_cases ht1 : t = 1
  · subst ht1; simp
  · by_cases ht0 : t = 0
    · subst ht0
      rw [harmonicMomentKernel_zero_right, Finset.sum_range_succ']
      simp
    · rw [harmonicMomentKernel_of_ne _ ht0 ht1]
      have hcast : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.cpow_natCast]
      have hgeom : (∑ k ∈ Finset.range (n + 1), (t : ℂ) ^ k) * (1 - (t : ℂ)) =
          1 - (t : ℂ) ^ (n + 1) := by
        simpa using geom_sum_mul_neg (t : ℂ) (n + 1)
      have hne : (1 : ℂ) - (t : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Ne.symm (Complex.ofReal_ne_one.mpr ht1))
      exact ((eq_div_iff hne).mpr hgeom).symm

/-- For real `s` and `t ∈ [0, 1]`, `harmonicMomentKernel (s : ℂ) t` agrees with the coerced
real kernel `(harmonicBernsteinKernel (s + 1) t : ℂ)`. -/
theorem harmonicMomentKernel_ofReal (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    harmonicMomentKernel (s : ℂ) t = (harmonicBernsteinKernel (s + 1) t : ℂ) := by
  by_cases ht1 : t = 1
  · subst ht1; simp
  · by_cases ht0 : t = 0
    · subst ht0; simp
    · rw [harmonicMomentKernel_of_ne _ ht0 ht1, harmonicBernsteinKernel_of_ne _ ht0 ht1]
      have hpow : (t : ℂ) ^ ((s : ℂ) + 1) = ((t ^ (s + 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_cpow ht.1 (s + 1)]
      rw [hpow]
      push_cast; rfl

/-- For every `z : ℂ`, `harmonicMomentKernel z` is Borel-measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_harmonicMomentKernel (z : ℂ) :
    Measurable (harmonicMomentKernel z) := by
  rw [funext (harmonicMomentKernel_def z)]
  refine Measurable.ite (measurableSet_singleton 1) measurable_const ?_
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  exact (measurable_const.sub
    (Complex.continuous_ofReal.measurable.pow_const (z + 1))).div
      (measurable_const.sub Complex.continuous_ofReal.measurable)

/-- For fixed `t : ℝ`, `z ↦ harmonicMomentKernel z t` is continuous on `ℂ`. -/
theorem continuous_harmonicMomentKernel_left (t : ℝ) :
    Continuous (fun z : ℂ ↦ harmonicMomentKernel z t) := by
  simp_rw [harmonicMomentKernel_def]
  split_ifs with ht1 ht0
  · fun_prop
  · exact continuous_const
  · have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    have hpow : ∀ z : ℂ, (t : ℂ) ^ (z + 1) = Complex.exp (Complex.log (t : ℂ) * (z + 1)) :=
      fun z ↦ Complex.cpow_def_of_ne_zero htc (z + 1)
    simp_rw [hpow]
    exact Continuous.div_const (continuous_const.sub (by fun_prop)) _

/-- Uniform kernel bound on the closed right half-plane: for `0 ≤ z.re` and `t ∈ [0, 1]`,
`‖harmonicMomentKernel z t‖ ≤ ‖z + 1‖`. -/
theorem norm_harmonicMomentKernel_le {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖harmonicMomentKernel z t‖ ≤ ‖z + 1‖ := by
  by_cases ht1 : t = 1
  · subst ht1; simp
  · by_cases ht0 : t = 0
    · subst ht0
      rw [harmonicMomentKernel_zero_right, norm_one]
      exact (show (1 : ℝ) ≤ (z + 1).re by simp [hz]).trans (Complex.re_le_norm (z + 1))
    · rw [harmonicMomentKernel_of_ne z ht0 ht1]
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
      have hre_gt : -1 < z.re := by linarith
      have hz1_ne : z + 1 ≠ 0 := by
        intro h0
        have hre0 := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre0
        linarith
      have hftc : (1 : ℂ) - (t : ℂ) ^ (z + 1) = (z + 1) * ∫ u : ℝ in t..1, (u : ℂ) ^ z := by
        have hint := integral_cpow (a := t) (b := 1) (Or.inl hre_gt)
        simp only [Complex.ofReal_one, Complex.one_cpow] at hint
        rw [hint, mul_div_cancel₀ _ hz1_ne]
      have hnorm_int : ‖∫ u : ℝ in t..1, (u : ℂ) ^ z‖ ≤ 1 * |1 - t| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
        rw [Set.uIoc_of_le ht_lt.le] at hu
        have hu_pos : 0 < u := ht_pos.trans hu.1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hu_pos z]
        exact Real.rpow_le_one hu_pos.le hu.2 hz
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
      have hnorm_den : ‖(1 : ℂ) - (t : ℂ)‖ = 1 - t := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_of_nonneg h1t_pos.le]
      rw [hftc, norm_div, norm_mul, hnorm_den]
      rw [one_mul, abs_of_pos h1t_pos] at hnorm_int
      calc
        ‖z + 1‖ * ‖∫ u : ℝ in t..1, (u : ℂ) ^ z‖ / (1 - t)
            ≤ ‖z + 1‖ * (1 - t) / (1 - t) := by gcongr
        _ = ‖z + 1‖ := mul_div_cancel_right₀ _ h1t_pos.ne'

/-- Complex derivative of `w ↦ harmonicMomentKernel w t` for every `t ∈ [0, 1]` and `z : ℂ`. -/
theorem hasDerivAt_harmonicMomentKernel {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ harmonicMomentKernel w t)
      (if t = 1 then 1 else if t = 0 then 0 else
        -((Real.log t : ℂ) * (t : ℂ) ^ (z + 1)) / (1 - (t : ℂ))) z := by
  simp_rw [harmonicMomentKernel_def]
  split_ifs with ht1 ht0
  · simpa using (hasDerivAt_id z).add_const (1 : ℂ)
  · exact hasDerivAt_const z (1 : ℂ)
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hpow : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w + 1))
        ((t : ℂ) ^ (z + 1) * Complex.log (t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).add_const (1 : ℂ)).const_cpow (Or.inl htc)
    have hsub := hpow.const_sub (1 : ℂ)
    have hdiv := hsub.div_const (1 - (t : ℂ))
    refine hdiv.congr_deriv ?_
    rw [Complex.ofReal_log ht_pos.le]
    ring

/-- Uniform derivative bound on the closed right half-plane: for `t ∈ [0, 1]` and `0 ≤ z.re`,
`‖deriv (fun w : ℂ ↦ harmonicMomentKernel w t) z‖ ≤ 1`. -/
theorem norm_deriv_harmonicMomentKernel_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖deriv (fun w : ℂ ↦ harmonicMomentKernel w t) z‖ ≤ 1 := by
  rw [(hasDerivAt_harmonicMomentKernel ht z).deriv]
  split_ifs with ht1 ht0
  · simp
  · simp
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
    have hlog_neg : Real.log t < 0 := Real.log_neg ht_pos ht_lt
    have hrpow_le : t ^ (z.re + 1) ≤ t := by
      have h := Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt.le (by linarith : 1 ≤ z.re + 1)
      simpa using h
    have hneg_mul_log : -t * Real.log t ≤ 1 - t := by
      simpa [Real.negMulLog_def] using Real.negMulLog_le_one_sub_self ht_pos.le
    have hnorm_num : ‖-((Real.log t : ℂ) * (t : ℂ) ^ (z + 1))‖ =
        (-Real.log t) * t ^ (z.re + 1) := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonpos hlog_neg.le,
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos (z + 1), Complex.add_re, Complex.one_re]
    have hnorm_den : ‖(1 : ℂ) - (t : ℂ)‖ = 1 - t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg h1t_pos.le]
    rw [norm_div, hnorm_num, hnorm_den, div_le_one h1t_pos]
    calc
      (-Real.log t) * t ^ (z.re + 1)
          ≤ (-Real.log t) * t := mul_le_mul_of_nonneg_left hrpow_le (neg_nonneg.mpr hlog_neg.le)
      _ = -t * Real.log t := by ring
      _ ≤ 1 - t := hneg_mul_log

/-! ### 3. Harmonic transforms and Lévy–Khintchine representation -/

/-- The real harmonic-Bernstein transform `s ↦ ∫ t, harmonicBernsteinKernel s t ∂ν` of a Borel
measure `ν` on `unitInterval`. -/
def harmonicBernsteinTransform (ν : Measure unitInterval) (s : ℝ) : ℝ :=
  ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂ν

/-- Definitional unfolding of `harmonicBernsteinTransform`. -/
theorem harmonicBernsteinTransform_def (ν : Measure unitInterval) (s : ℝ) :
    harmonicBernsteinTransform ν s =
      ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂ν := by
  rfl

/-- The complex harmonic moment transform `z ↦ ∫ t, harmonicMomentKernel z t ∂ν` of a Borel
measure `ν` on `unitInterval`. -/
def harmonicMomentTransform (ν : Measure unitInterval) (z : ℂ) : ℂ :=
  ∫ t : unitInterval, harmonicMomentKernel z (t : ℝ) ∂ν

/-- Definitional unfolding of `harmonicMomentTransform`. -/
theorem harmonicMomentTransform_def (ν : Measure unitInterval) (z : ℂ) :
    harmonicMomentTransform ν z = ∫ t : unitInterval, harmonicMomentKernel z (t : ℝ) ∂ν := by
  rfl

/-- For any finite Borel measure `ν` on `unitInterval` and `s ≥ 0`, the real harmonic-Bernstein
kernel is `ν`-integrable. -/
theorem integrable_harmonicBernsteinKernel (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun t : unitInterval ↦ harmonicBernsteinKernel s (t : ℝ)) ν := by
  refine (integrable_const (max s 1)).mono'
    ((measurable_harmonicBernsteinKernel s).comp measurable_subtypeVal).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (harmonicBernsteinKernel_nonneg hs t.property)]
  exact harmonicBernsteinKernel_le_of_mem_Icc t.property

/-- For any finite Borel measure `ν` on `unitInterval` and `z : ℂ` with `0 ≤ z.re`, the complex
harmonic moment kernel is `ν`-integrable. -/
theorem integrable_harmonicMomentKernel (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {z : ℂ} (hz : 0 ≤ z.re) :
    Integrable (fun t : unitInterval ↦ harmonicMomentKernel z (t : ℝ)) ν := by
  refine (integrable_const ‖z + 1‖).mono'
    ((measurable_harmonicMomentKernel z).comp measurable_subtypeVal).aestronglyMeasurable
    (.of_forall fun t ↦ norm_harmonicMomentKernel_le hz t.property)

/-- Real-to-complex bridge: for `s ≥ 0`, `harmonicMomentTransform ν (s : ℂ)` is the coercion of
`harmonicBernsteinTransform ν (s + 1)`. -/
theorem harmonicMomentTransform_ofReal (ν : Measure unitInterval) [IsFiniteMeasure ν]
    {s : ℝ} (hs : 0 ≤ s) :
    harmonicMomentTransform ν (s : ℂ) = (harmonicBernsteinTransform ν (s + 1) : ℂ) := by
  rw [harmonicMomentTransform_def, harmonicBernsteinTransform_def]
  have heq : (fun t : unitInterval ↦ harmonicMomentKernel (s : ℂ) (t : ℝ)) =
      fun t : unitInterval ↦ Complex.ofRealCLM (harmonicBernsteinKernel (s + 1) (t : ℝ)) := by
    ext t
    exact harmonicMomentKernel_ofReal s t.property
  rw [heq, Complex.ofRealCLM.integral_comp_comm
    (integrable_harmonicBernsteinKernel ν (by linarith))]
  rfl

/-- The harmonic-Bernstein transform of the zero measure vanishes identically. -/
@[simp, grind =]
theorem harmonicBernsteinTransform_zero_measure (s : ℝ) :
    harmonicBernsteinTransform 0 s = 0 := by
  simp [harmonicBernsteinTransform_def]

/-- The complex harmonic moment transform of the zero measure vanishes identically. -/
@[simp, grind =]
theorem harmonicMomentTransform_zero_measure (z : ℂ) :
    harmonicMomentTransform 0 z = 0 := by
  simp [harmonicMomentTransform_def]

/-- At `s = 0`, `harmonicBernsteinTransform ν 0` equals the mass `ν.real {0}` at the origin. -/
theorem harmonicBernsteinTransform_zero (ν : Measure unitInterval) :
    harmonicBernsteinTransform ν 0 = ν.real {(0 : unitInterval)} := by
  rw [harmonicBernsteinTransform_def, ← integral_indicator_one (measurableSet_singleton 0)]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [harmonicBernsteinKernel_zero_left]
  by_cases ht : t = 0
  · simp [ht]
  · simp [ht]

/-- At `s = 1`, `harmonicBernsteinTransform ν 1` equals the total real mass `ν.real Set.univ`. -/
theorem harmonicBernsteinTransform_one (ν : Measure unitInterval) :
    harmonicBernsteinTransform ν 1 = ν.real Set.univ := by
  simp [harmonicBernsteinTransform_def]

/-- At `z = 0`, `harmonicMomentTransform ν 0` equals the total real mass `(ν.real Set.univ : ℂ)`. -/
@[simp, grind =]
theorem harmonicMomentTransform_zero (ν : Measure unitInterval) :
    harmonicMomentTransform ν 0 = (ν.real Set.univ : ℂ) := by
  simp [harmonicMomentTransform_def]

/-- At `s = n + 1` (`n : ℕ`), `harmonicBernsteinTransform ν ((n : ℝ) + 1)` equals the `n`-th
harmonic partial sum of the moments of `ν`. -/
theorem harmonicBernsteinTransform_natCast_add_one (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (n : ℕ) :
    harmonicBernsteinTransform ν ((n : ℝ) + 1) =
      ∑ k ∈ Finset.range (n + 1), ∫ t : unitInterval, (t : ℝ) ^ k ∂ν := by
  rw [harmonicBernsteinTransform_def]
  simp_rw [harmonicBernsteinKernel_natCast_add_one]
  exact integral_finsetSum _ fun k _ ↦
    (continuous_subtypeVal.pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- At `z = (n : ℂ)` (`n : ℕ`), `harmonicMomentTransform ν (n : ℂ)` equals the `n`-th harmonic
partial sum of the complexified moments of `ν`. -/
theorem harmonicMomentTransform_natCast (ν : Measure unitInterval) [IsFiniteMeasure ν] (n : ℕ) :
    harmonicMomentTransform ν (n : ℂ) =
      ∑ k ∈ Finset.range (n + 1), ∫ t : unitInterval, (t : ℂ) ^ k ∂ν := by
  rw [harmonicMomentTransform_def]
  simp_rw [harmonicMomentKernel_natCast]
  exact integral_finsetSum _ fun k _ ↦
    ((Complex.continuous_ofReal.comp continuous_subtypeVal).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- Evaluating `harmonicBernsteinTransform` on a Dirac point mass recovers
`harmonicBernsteinKernel`. -/
theorem harmonicBernsteinTransform_dirac (r : unitInterval) (s : ℝ) :
    harmonicBernsteinTransform (Measure.dirac r) s = harmonicBernsteinKernel s (r : ℝ) := by
  rw [harmonicBernsteinTransform_def, integral_dirac]

/-- Evaluating `harmonicMomentTransform` on a Dirac point mass recovers `harmonicMomentKernel`. -/
theorem harmonicMomentTransform_dirac (r : unitInterval) (z : ℂ) :
    harmonicMomentTransform (Measure.dirac r) z = harmonicMomentKernel z (r : ℝ) := by
  rw [harmonicMomentTransform_def, integral_dirac]

/-- Explicit Bernstein Lévy measure on `ℝ≥0` associated to a Borel measure `ν` on `unitInterval`,
obtained by weighting `ν` restricted to `(0, 1)` by `(1 - t)⁻¹` and pushing forward along
`t ↦ (-Real.log t).toNNReal`. -/
def harmonicLevyMeasure (ν : Measure unitInterval) : Measure ℝ≥0 :=
  ((ν.restrict {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1}).withDensity
    (fun t : unitInterval ↦ ENNReal.ofReal (1 - (t : ℝ))⁻¹)).map
      (fun t : unitInterval ↦ (-Real.log (t : ℝ)).toNNReal)

/-- Definitional unfolding of `harmonicLevyMeasure`. -/
theorem harmonicLevyMeasure_def (ν : Measure unitInterval) :
    harmonicLevyMeasure ν =
      ((ν.restrict {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1}).withDensity
        (fun t : unitInterval ↦ ENNReal.ofReal (1 - (t : ℝ))⁻¹)).map
          (fun t : unitInterval ↦ (-Real.log (t : ℝ)).toNNReal) := by
  rfl

private lemma unitInterval_interior_measurableSet :
    MeasurableSet {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1} :=
  (isOpen_lt continuous_const continuous_subtypeVal).measurableSet.inter
    (isOpen_lt continuous_subtypeVal continuous_const).measurableSet

private lemma min_one_neg_log_div_le_two {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    min 1 (-Real.log t) / (1 - t) ≤ 2 := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [div_le_iff₀ h1t]
  rcases le_or_gt t (1 / 2) with hle | hlt
  · exact (min_le_left _ _).trans (by linarith)
  · have hlog : -Real.log t ≤ t⁻¹ - 1 := by
      rw [← Real.log_inv]
      exact Real.log_le_sub_one_of_pos (inv_pos.mpr ht0)
    have hdiv : t⁻¹ - 1 ≤ 2 * (1 - t) := by
      have ht_half : 1 / 2 < t := hlt
      have ht_inv : t⁻¹ < 2 := by
        rw [inv_lt_comm₀ ht0 two_pos]; linarith
      calc
        t⁻¹ - 1 = (1 - t) * t⁻¹ := by field_simp [ht0.ne']
        _ ≤ (1 - t) * 2 := mul_le_mul_of_nonneg_left ht_inv.le h1t.le
        _ = 2 * (1 - t) := mul_comm _ _
    exact (min_le_right _ _).trans (hlog.trans hdiv)

/-- For every finite Borel measure `ν` on `unitInterval`, `harmonicLevyMeasure ν` satisfies the
Bernstein Lévy measure conditions (`{0}` has measure zero and `x ↦ min 1 x` is integrable). -/
theorem isBernsteinLevyMeasure_harmonicLevyMeasure (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    IsBernsteinLevyMeasure (harmonicLevyMeasure ν) := by
  let U : Set unitInterval := {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
  let φ : unitInterval → ℝ≥0 := fun t ↦ (-Real.log (t : ℝ)).toNNReal
  let w : unitInterval → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 - (t : ℝ))⁻¹
  have hU_meas : MeasurableSet U := unitInterval_interior_measurableSet
  have hφ_meas : Measurable φ :=
    measurable_real_toNNReal.comp (Real.measurable_log.comp measurable_subtypeVal).neg
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_subtypeVal).inv)
  rw [isBernsteinLevyMeasure_iff, harmonicLevyMeasure_def]
  constructor
  · rw [Measure.map_apply hφ_meas (measurableSet_singleton 0),
      withDensity_apply _ (hφ_meas (measurableSet_singleton 0))]
    have hinter : φ ⁻¹' {0} ∩ U = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hφ0 htU
      have hlog_neg : Real.log (t : ℝ) < 0 := Real.log_neg htU.1 htU.2
      have hφ_pos : 0 < φ t := by
        dsimp [φ]
        exact Real.toNNReal_pos.mpr (neg_pos.mpr hlog_neg)
      exact hφ_pos.ne' hφ0
    rw [Measure.restrict_restrict (hφ_meas (measurableSet_singleton 0)), hinter,
      Measure.restrict_empty, lintegral_zero_measure]
  · refine (integrable_map_measure
      (by fun_prop : Continuous fun x : ℝ≥0 ↦ min 1 (x : ℝ)).aestronglyMeasurable
      hφ_meas.aemeasurable).mpr ?_
    rw [integrable_withDensity_iff hw_meas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hae_meas : AEStronglyMeasurable
        (fun x : unitInterval ↦ ((fun x : ℝ≥0 ↦ min 1 (x : ℝ)) ∘ φ) x * (w x).toReal)
        (ν.restrict U) := by
      have hsm : Measurable
          (fun x : unitInterval ↦ ((fun x : ℝ≥0 ↦ min 1 (x : ℝ)) ∘ φ) x * (w x).toReal) :=
        (measurable_const.min (NNReal.continuous_coe.measurable.comp hφ_meas)).mul
          (ENNReal.measurable_toReal.comp hw_meas)
      exact hsm.aestronglyMeasurable
    refine (integrable_const (2 : ℝ)).mono' hae_meas ?_
    refine (ae_restrict_mem hU_meas).mono fun t htU ↦ ?_
    have hlog_neg : Real.log (t : ℝ) < 0 := Real.log_neg htU.1 htU.2
    have hφ_eq : ((φ t : ℝ≥0) : ℝ) = -Real.log (t : ℝ) := by
      dsimp [φ]; exact Real.coe_toNNReal _ (neg_nonneg.mpr hlog_neg.le)
    have hw_eq : (w t).toReal = (1 - (t : ℝ))⁻¹ := by
      dsimp [w]; exact ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr htU.2.le))
    have hnonneg : 0 ≤ min 1 (-Real.log (t : ℝ)) * (1 - (t : ℝ))⁻¹ :=
      mul_nonneg (le_min zero_le_one (neg_nonneg.mpr hlog_neg.le))
        (inv_nonneg.mpr (sub_nonneg.mpr htU.2.le))
    simp only [Function.comp_def]
    rw [hw_eq, hφ_eq, Real.norm_of_nonneg hnonneg, ← div_eq_mul_inv]
    exact min_one_neg_log_div_le_two htU.1 htU.2

/-- **Lévy–Khintchine representation of `harmonicBernsteinTransform ν`.** For any finite Borel
measure `ν` on `unitInterval` and `s ≥ 0`, `harmonicBernsteinTransform ν s` equals
`bernsteinLevyKhintchineExponent (ν.real {0}) (ν.real {1}) (harmonicLevyMeasure ν) s`. -/
theorem harmonicBernsteinTransform_eq_bernsteinLevyKhintchineExponent (ν : Measure unitInterval)
    [IsFiniteMeasure ν] {s : ℝ} (hs : 0 ≤ s) :
    harmonicBernsteinTransform ν s =
      bernsteinLevyKhintchineExponent (ν.real {(0 : unitInterval)}) (ν.real {(1 : unitInterval)})
        (harmonicLevyMeasure ν) s := by
  let U : Set unitInterval := {t : unitInterval | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
  let φ : unitInterval → ℝ≥0 := fun t ↦ (-Real.log (t : ℝ)).toNNReal
  let w : unitInterval → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 - (t : ℝ))⁻¹
  have hU_meas : MeasurableSet U := unitInterval_interior_measurableSet
  have hφ_meas : Measurable φ :=
    measurable_real_toNNReal.comp (Real.measurable_log.comp measurable_subtypeVal).neg
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp ((measurable_const.sub measurable_subtypeVal).inv)
  have hdisj01 : Disjoint ({(0 : unitInterval)} : Set unitInterval) {(1 : unitInterval)} := by
    simp
  have hdisj01U : Disjoint ({(0 : unitInterval), (1 : unitInterval)} : Set unitInterval) U := by
    rw [Set.disjoint_left]
    rintro t (rfl | rfl) htU
    · exact absurd htU.1 (by simp)
    · exact absurd htU.2 (by simp)
  have huniv : ({(0 : unitInterval), (1 : unitInterval)} ∪ U : Set unitInterval) = Set.univ := by
    ext t
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · exact Or.inl (Or.inl (Subtype.ext h0))
    · rcases eq_or_ne (t : ℝ) 1 with h1 | h1
      · exact Or.inl (Or.inr (Subtype.ext h1))
      · exact Or.inr ⟨lt_of_le_of_ne t.property.1 (Ne.symm h0), lt_of_le_of_ne t.property.2 h1⟩
  have hdecomp : ν = ν.restrict {0} + ν.restrict {1} + ν.restrict U := by
    have h01 : ν.restrict {(0 : unitInterval), 1} = ν.restrict {0} + ν.restrict {1} := by
      rw [← Set.singleton_union]
      exact Measure.restrict_union hdisj01 (measurableSet_singleton 1)
    have hfull : ν = ν.restrict {(0 : unitInterval), 1} + ν.restrict U := by
      conv_lhs => rw [← Measure.restrict_univ (μ := ν), ← huniv]
      exact Measure.restrict_union hdisj01U hU_meas
    rwa [h01] at hfull
  have hint := integrable_harmonicBernsteinKernel ν hs
  have hsplit : harmonicBernsteinTransform ν s =
      (∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {0})) +
      (∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {1})) +
      (∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict U)) := by
    rw [harmonicBernsteinTransform_def]
    conv_lhs => rw [hdecomp]
    rw [integral_add_measure
      ((hint.mono_measure Measure.restrict_le_self).add_measure
        (hint.mono_measure Measure.restrict_le_self))
      (hint.mono_measure Measure.restrict_le_self),
      integral_add_measure
        (hint.mono_measure Measure.restrict_le_self)
        (hint.mono_measure Measure.restrict_le_self)]
  have hp0 : ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {0}) =
      ν.real {(0 : unitInterval)} := by
    have hcongr : ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {0}) =
        ∫ _ : unitInterval, (1 : ℝ) ∂(ν.restrict {0}) := by
      refine integral_congr_ae ((ae_restrict_mem (measurableSet_singleton 0)).mono fun t ht ↦ ?_)
      rw [Set.mem_singleton_iff.mp ht]; simp
    rw [hcongr, integral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← measureReal_def]
  have hp1 : ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {1}) =
      ν.real {(1 : unitInterval)} * s := by
    have hcongr : ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict {1}) =
        ∫ _ : unitInterval, s ∂(ν.restrict {1}) := by
      refine integral_congr_ae ((ae_restrict_mem (measurableSet_singleton 1)).mono fun t ht ↦ ?_)
      rw [Set.mem_singleton_iff.mp ht]; simp
    rw [hcongr, integral_const, smul_eq_mul, measureReal_def,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, ← measureReal_def]
  have hpU : ∫ t : unitInterval, harmonicBernsteinKernel s (t : ℝ) ∂(ν.restrict U) =
      bernsteinLevyJumpExponent (harmonicLevyMeasure ν) s := by
    rw [bernsteinLevyJumpExponent_apply, harmonicLevyMeasure_def,
      integral_map hφ_meas.aemeasurable (by fun_prop :
        Continuous fun x : ℝ≥0 ↦ 1 - Real.exp (-(s * (x : ℝ)))).aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hw_meas
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ((ae_restrict_mem hU_meas).mono fun t htU ↦ ?_)
    have hlog_neg : Real.log (t : ℝ) < 0 := Real.log_neg htU.1 htU.2
    have hφ_eq : ((φ t : ℝ≥0) : ℝ) = -Real.log (t : ℝ) := by
      dsimp [φ]; exact Real.coe_toNNReal _ (neg_nonneg.mpr hlog_neg.le)
    have hw_eq : (w t).toReal = (1 - (t : ℝ))⁻¹ := by
      dsimp [w]; exact ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr htU.2.le))
    have hexp_eq : Real.exp (-(s * (φ t : ℝ))) = (t : ℝ) ^ s := by
      rw [hφ_eq, mul_neg, neg_neg, mul_comm, Real.rpow_def_of_pos htU.1]
    dsimp only
    rw [smul_eq_mul, hw_eq, hexp_eq, harmonicBernsteinKernel_of_ne s htU.1.ne' htU.2.ne,
      div_eq_inv_mul]
  rw [bernsteinLevyKhintchineExponent_apply, hsplit, hp0, hp1, hpU]

/-- **Main Bernstein theorem for harmonic transforms:** for every finite Borel measure `ν` on
`unitInterval`, `harmonicBernsteinTransform ν` is a Bernstein function (`IsBernsteinFunction`). -/
theorem isBernsteinFunction_harmonicBernsteinTransform (ν : Measure unitInterval)
    [IsFiniteMeasure ν] : IsBernsteinFunction (harmonicBernsteinTransform ν) := by
  have hlk := isBernsteinFunction_bernsteinLevyKhintchineExponent
    (isBernsteinLevyMeasure_harmonicLevyMeasure ν)
    (measureReal_nonneg (μ := ν) (s := {(0 : unitInterval)}))
    (measureReal_nonneg (μ := ν) (s := {(1 : unitInterval)}))
  exact hlk.congr fun _ hs ↦ harmonicBernsteinTransform_eq_bernsteinLevyKhintchineExponent ν hs

/-- Strict positivity dichotomy for `harmonicBernsteinTransform`: if `ν` is a nonzero finite Borel
measure on `unitInterval`, then `0 < harmonicBernsteinTransform ν s` for all `s > 0`. -/
theorem harmonicBernsteinTransform_pos (ν : Measure unitInterval) [IsFiniteMeasure ν]
    (hν : ν ≠ 0) {s : ℝ} (hs : 0 < s) : 0 < harmonicBernsteinTransform ν s := by
  have hbf := isBernsteinFunction_harmonicBernsteinTransform ν
  refine (hbf.nonneg hs.le).lt_of_ne' fun h0 ↦ ?_
  have h1 := hbf.eq_zero_of_eq_zero hs h0 zero_le_one
  rw [harmonicBernsteinTransform_one, measureReal_eq_zero_iff] at h1
  exact hν (Measure.measure_univ_eq_zero.mp h1)

/-- Half-step concavity inequality for `harmonicBernsteinTransform`: for every `n : ℕ`,
`harmonicBernsteinTransform ν (n + 1 / 2) ≤ 2 * harmonicBernsteinTransform ν ((n + 1 : ℝ) / 2)`. -/
theorem harmonicBernsteinTransform_add_half_le_two_mul (ν : Measure unitInterval)
    [IsFiniteMeasure ν] (n : ℕ) :
    harmonicBernsteinTransform ν ((n : ℝ) + 1 / 2) ≤
      2 * harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2) := by
  have hbf := isBernsteinFunction_harmonicBernsteinTransform ν
  have ht_pos : 0 < ((n : ℝ) + 1) / 2 := by positivity
  have hts : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + 1 / 2 := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hdiv : ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1) / 2) ≤ 2 := by
    rw [div_le_iff₀ ht_pos]
    linarith
  calc
    harmonicBernsteinTransform ν ((n : ℝ) + 1 / 2)
        ≤ (((n : ℝ) + 1 / 2) / (((n : ℝ) + 1) / 2)) *
            harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2) :=
          hbf.apply_le_div_mul_apply ht_pos hts
    _ ≤ 2 * harmonicBernsteinTransform ν (((n : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_right hdiv (hbf.nonneg ht_pos.le)

/-- Holomorphicity of the complex harmonic moment transform `harmonicMomentTransform ν` on the open
right half-plane `{z : ℂ | 0 < z.re}`. -/
theorem differentiableOn_harmonicMomentTransform (ν : Measure unitInterval)
    [IsFiniteMeasure ν] :
    DifferentiableOn ℂ (harmonicMomentTransform ν) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_pos : 0 < z₀.re := hz₀
  let F' : ℂ → unitInterval → ℂ := fun w t ↦
    if (t : ℝ) = 1 then 1 else if (t : ℝ) = 0 then 0 else
      -((Real.log (t : ℝ) : ℂ) * ((t : ℝ) : ℂ) ^ (w + 1)) / (1 - ((t : ℝ) : ℂ))
  have hball_re : ∀ w ∈ Metric.ball z₀ z₀.re, 0 ≤ w.re := fun w hw ↦ by
    have hre : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
    have hlt : ‖w - z₀‖ < z₀.re := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    linarith [(abs_le.mp (hre.trans hlt.le)).1]
  have hF'_meas : Measurable (F' z₀) := by
    dsimp [F']
    refine Measurable.ite (measurableSet_singleton (1 : ℝ) |>.preimage measurable_subtypeVal)
      measurable_const ?_
    refine Measurable.ite (measurableSet_singleton (0 : ℝ) |>.preimage measurable_subtypeVal)
      measurable_const ?_
    exact ((Complex.continuous_ofReal.measurable.comp
      (Real.measurable_log.comp measurable_subtypeVal)).mul
      ((Complex.continuous_ofReal.measurable.comp measurable_subtypeVal).pow_const
        (z₀ + 1))).neg.div
      (measurable_const.sub (Complex.continuous_ofReal.measurable.comp measurable_subtypeVal))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := fun w (t : unitInterval) ↦ harmonicMomentKernel w (t : ℝ))
    (F' := F') (bound := fun _ : unitInterval ↦ (1 : ℝ)) (Metric.ball_mem_nhds z₀ hz₀_pos)
    (.of_forall fun w ↦
      ((measurable_harmonicMomentKernel w).comp measurable_subtypeVal).aestronglyMeasurable)
    (integrable_harmonicMomentKernel ν hz₀_pos.le)
    hF'_meas.aestronglyMeasurable
    (.of_forall fun t w hw ↦ by
      have hhas := hasDerivAt_harmonicMomentKernel t.property w
      have hderiv_eq : F' w t = deriv (fun v : ℂ ↦ harmonicMomentKernel v (t : ℝ)) w :=
        hhas.deriv.symm
      rw [hderiv_eq]
      exact norm_deriv_harmonicMomentKernel_le t.property (hball_re w hw))
    (integrable_const (1 : ℝ))
    (.of_forall fun t w _ ↦ hasDerivAt_harmonicMomentKernel t.property w)
  have heq : (fun w : ℂ ↦ ∫ t : unitInterval, harmonicMomentKernel w (t : ℝ) ∂ν) =
      harmonicMomentTransform ν := funext (fun w ↦ (harmonicMomentTransform_def ν w).symm)
  rw [heq] at hd
  exact hd.2.differentiableAt.differentiableWithinAt

/-- Continuity of the complex harmonic moment transform `harmonicMomentTransform ν` on the closed
right half-plane `{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_harmonicMomentTransform (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    ContinuousOn (harmonicMomentTransform ν) {z : ℂ | 0 ≤ z.re} := by
  intro z₀ hz₀
  have heq : (fun z : ℂ ↦ ∫ t : unitInterval, harmonicMomentKernel z (t : ℝ) ∂ν) =
      harmonicMomentTransform ν := funext (fun z ↦ (harmonicMomentTransform_def ν z).symm)
  rw [← heq]
  refine continuousWithinAt_of_dominated (μ := ν)
    (F := fun z (t : unitInterval) ↦ harmonicMomentKernel z (t : ℝ))
    (bound := fun _ : unitInterval ↦ ‖z₀ + 1‖ + 1) ?_ ?_ (integrable_const _) ?_
  · exact .of_forall fun z ↦
      ((measurable_harmonicMomentKernel z).comp measurable_subtypeVal).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ one_pos),
      self_mem_nhdsWithin] with z hz_ball hz_re
    refine .of_forall fun t ↦ ?_
    have hz_norm : ‖z + 1‖ ≤ ‖z₀ + 1‖ + 1 := by
      have hsub : z + 1 = (z₀ + 1) + (z - z₀) := by ring
      rw [hsub]
      exact (norm_add_le _ _).trans (by linarith [Metric.mem_ball.mp hz_ball, dist_eq_norm z z₀])
    exact (norm_harmonicMomentKernel_le hz_re t.property).trans hz_norm
  · refine .of_forall fun t ↦ ?_
    exact (continuous_harmonicMomentKernel_left (t : ℝ)).continuousWithinAt

end HarmonicMoment

end
