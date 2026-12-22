module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex $C^2$ Triangle Densities and Hermite Interpolation

This module develops compactly supported symmetric tent ("triangle") second-derivative densities on
bounded real intervals `(0, c)`, their twice-differentiable convex primitives, and $C^2$ convex
Hermite interpolation of prescribed endpoint values, slopes, and nonnegative second derivatives:

1. **Triangle density (`Real.triangleDensity`)**: for `0 < c`, `0 < P`, and `τ ∈ (0, c)`, the
   continuous nonnegative tent density
   `t ↦ (P / min τ (c - τ)) * max 0 (1 - |t - τ| / min τ (c - τ))` supported inside `(0, c)` with
   total mass `P` (`Real.integral_triangleDensity`) and first moment `P * τ`
   (`Real.integral_mul_triangleDensity`), extended by `0` outside the admissible parameter regime.
2. **Triangle primitive (`Real.trianglePrimitive`)**: the second-order Volterra integral
   `x ↦ y₀ + d₀ * x + ∫ t in 0..x, triangleDensity c P τ t * (x - t)`, proved to be `ContDiff ℝ 2`
   (`Real.contDiff_two_trianglePrimitive`) and globally convex on `ℝ`
   (`Real.convexOn_univ_trianglePrimitive`), with exact first and second derivatives and exact
   endpoint data `(y₀, d₀, 0)` at `0` and `(y₀ + d₀ * c + P * (c - τ), d₀ + P, 0)` at `c`.
3. **Convex $C^2$ Hermite interpolation (`Real.exists_convex_contDiff_two_hermite`)**: given
   `a < b`, `0 ≤ s₀`, `0 ≤ s₁`, `d₀ < d₁`, and strict secant compatibility
   `y₁ - y₀ - d₀ * (b - a) ∈ (0, (d₁ - d₀) * (b - a))`, there exists `g : ℝ → ℝ` with
   `ContDiff ℝ 2 g` and `ConvexOn ℝ Set.univ g` matching `(y₀, d₀, s₀)` at `a` and `(y₁, d₁, s₁)` at
   `b`. A concrete worked instance on `[1, 3]` matching `(2, 1, 3)` at `1` and `(6, 5, 7)` at `3`
   is recorded as `Real.exists_convex_contDiff_two_hermite_benchmark`.

## Main declarations

* `Real.triangleDensity`, `Real.triangleDensity_def`, `Real.triangleDensity_of_pos`,
  `Real.triangleDensity_of_not`, `Real.triangleDensity_symm`, `Real.continuous_triangleDensity`,
  `Real.triangleDensity_nonneg`, `Real.triangleDensity_le_peak`, `Real.triangleDensity_self`,
  `Real.triangleDensity_eq_zero_of_abs_ge`, `Real.triangleDensity_eq_zero_of_notMem_Ioo`,
  `Real.triangleDensity_zero`, `Real.triangleDensity_right`,
  `Real.triangleDensity_eq_zero_of_nonpos`, `Real.triangleDensity_eq_zero_of_le`,
  `Real.integral_triangleDensity`, `Real.integral_mul_triangleDensity`.
* `Real.trianglePrimitive`, `Real.trianglePrimitive_def`, `Real.trianglePrimitive_eq_sub`,
  `Real.hasDerivAt_trianglePrimitive`, `Real.deriv_trianglePrimitive`,
  `Real.differentiable_trianglePrimitive`, `Real.hasDerivAt_deriv_trianglePrimitive`,
  `Real.deriv2_trianglePrimitive`, `Real.differentiable_deriv_trianglePrimitive`,
  `Real.contDiff_two_trianglePrimitive`, `Real.convexOn_univ_trianglePrimitive`,
  `Real.trianglePrimitive_zero`, `Real.deriv_trianglePrimitive_zero`,
  `Real.deriv2_trianglePrimitive_zero`, `Real.trianglePrimitive_right`,
  `Real.deriv_trianglePrimitive_right`, `Real.deriv2_trianglePrimitive_right`.
* `Real.exists_convex_contDiff_two_hermite`, `Real.exists_convex_contDiff_two_hermite_benchmark`.

## References

* Paweł Goldstein, Piotr Hajłasz, *$\mathbf{C^2}$-Lusin approximation of convex functions: one
  variable case*, arXiv:2505.22975 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace Real

/-! ### 1. Triangle Density and Its Moments -/

section TriangleDensity

/-- Symmetric tent ("triangle") density on `(0, c)` centered at `τ` with half-width
`min τ (c - τ)` and total mass `P`, extended by `0` when `¬ (0 < c ∧ 0 < P ∧ τ ∈ Set.Ioo 0 c)`. -/
noncomputable def triangleDensity (c P τ t : ℝ) : ℝ :=
  if 0 < c ∧ 0 < P ∧ τ ∈ Set.Ioo 0 c then
    (P / min τ (c - τ)) * max 0 (1 - |t - τ| / min τ (c - τ))
  else 0

/-- Definitional unfolding of `Real.triangleDensity`. -/
theorem triangleDensity_def (c P τ t : ℝ) :
    triangleDensity c P τ t =
      if 0 < c ∧ 0 < P ∧ τ ∈ Set.Ioo 0 c then
        (P / min τ (c - τ)) * max 0 (1 - |t - τ| / min τ (c - τ))
      else 0 := by
  rw [triangleDensity]

/-- Formula for `Real.triangleDensity` in the admissible parameter regime. -/
theorem triangleDensity_of_pos {c P τ : ℝ} (hc : 0 < c) (hP : 0 < P) (hτ : τ ∈ Set.Ioo 0 c)
    (t : ℝ) :
    triangleDensity c P τ t =
      (P / min τ (c - τ)) * max 0 (1 - |t - τ| / min τ (c - τ)) := by
  rw [triangleDensity_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hc, hP, hτ⟩)

/-- Vanishing of `Real.triangleDensity` outside the admissible parameter regime. -/
theorem triangleDensity_of_not {c P τ : ℝ} (h : ¬ (0 < c ∧ 0 < P ∧ τ ∈ Set.Ioo 0 c))
    (t : ℝ) : triangleDensity c P τ t = 0 := by
  rw [triangleDensity_def]
  split_ifs
  rfl

/-- Reflection symmetry of `Real.triangleDensity` about `c / 2`. -/
theorem triangleDensity_symm (c P τ t : ℝ) :
    triangleDensity c P (c - τ) (c - t) = triangleDensity c P τ t := by
  have hmem : (c - τ) ∈ Set.Ioo 0 c ↔ τ ∈ Set.Ioo 0 c := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hmin : min (c - τ) (c - (c - τ)) = min τ (c - τ) := by
    rw [sub_sub_cancel, min_comm]
  have habs : |(c - t) - (c - τ)| = |t - τ| := by
    rw [show (c - t) - (c - τ) = -(t - τ) by ring, abs_neg]
  simp only [triangleDensity_def, hmem, hmin, habs]

/-- `Real.triangleDensity c P τ` is continuous on `ℝ`. -/
theorem continuous_triangleDensity (c P τ : ℝ) : Continuous (triangleDensity c P τ) := by
  by_cases h : 0 < c ∧ 0 < P ∧ τ ∈ Set.Ioo 0 c
  · have hfun : triangleDensity c P τ =
        fun t ↦ (P / min τ (c - τ)) * max 0 (1 - |t - τ| / min τ (c - τ)) :=
      funext (triangleDensity_of_pos h.1 h.2.1 h.2.2)
    rw [hfun]
    fun_prop
  · have hfun : triangleDensity c P τ = fun _ ↦ 0 :=
      funext (triangleDensity_of_not h)
    rw [hfun]
    exact continuous_const

/-- `Real.triangleDensity` is everywhere nonnegative. -/
theorem triangleDensity_nonneg (c P τ t : ℝ) : 0 ≤ triangleDensity c P τ t := by
  by_cases h : 0 < c ∧ 0 < P ∧ τ ∈ Set.Ioo 0 c
  · rcases h with ⟨hc, hP, hτ⟩
    have hm : 0 < min τ (c - τ) := lt_min hτ.1 (sub_pos.mpr hτ.2)
    rw [triangleDensity_of_pos hc hP hτ]
    positivity
  · rw [triangleDensity_of_not h]

/-- Pointwise upper bound on `Real.triangleDensity` by its peak height `P / min τ (c - τ)`. -/
theorem triangleDensity_le_peak {c P τ : ℝ} (hc : 0 < c) (hP : 0 < P) (hτ : τ ∈ Set.Ioo 0 c)
    (t : ℝ) : triangleDensity c P τ t ≤ P / min τ (c - τ) := by
  have hm : 0 < min τ (c - τ) := lt_min hτ.1 (sub_pos.mpr hτ.2)
  have hmax : max 0 (1 - |t - τ| / min τ (c - τ)) ≤ 1 := by
    refine max_le zero_le_one ?_
    have hdiv : 0 ≤ |t - τ| / min τ (c - τ) := by positivity
    linarith
  rw [triangleDensity_of_pos hc hP hτ]
  calc (P / min τ (c - τ)) * max 0 (1 - |t - τ| / min τ (c - τ))
      ≤ (P / min τ (c - τ)) * 1 := mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = P / min τ (c - τ) := mul_one _

/-- Peak value of `Real.triangleDensity` at its center `τ`. -/
theorem triangleDensity_self {c P τ : ℝ} (hc : 0 < c) (hP : 0 < P) (hτ : τ ∈ Set.Ioo 0 c) :
    triangleDensity c P τ τ = P / min τ (c - τ) := by
  rw [triangleDensity_of_pos hc hP hτ]
  simp

/-- `Real.triangleDensity` vanishes whenever `min τ (c - τ) ≤ |t - τ|`. -/
theorem triangleDensity_eq_zero_of_abs_ge {c P τ t : ℝ} (ht : min τ (c - τ) ≤ |t - τ|) :
    triangleDensity c P τ t = 0 := by
  by_cases h : 0 < c ∧ 0 < P ∧ τ ∈ Set.Ioo 0 c
  · rcases h with ⟨hc, hP, hτ⟩
    have hm : 0 < min τ (c - τ) := lt_min hτ.1 (sub_pos.mpr hτ.2)
    have hdiv : 1 ≤ |t - τ| / min τ (c - τ) := (one_le_div hm).mpr ht
    have hmax : max 0 (1 - |t - τ| / min τ (c - τ)) = 0 := max_eq_left (by linarith)
    rw [triangleDensity_of_pos hc hP hτ, hmax, mul_zero]
  · exact triangleDensity_of_not h t

/-- `Real.triangleDensity` vanishes outside `(0, c)`. -/
theorem triangleDensity_eq_zero_of_notMem_Ioo {c P τ t : ℝ} (ht : t ∉ Set.Ioo 0 c) :
    triangleDensity c P τ t = 0 := by
  by_cases h : 0 < c ∧ 0 < P ∧ τ ∈ Set.Ioo 0 c
  · rcases h with ⟨_, _, hτ⟩
    refine triangleDensity_eq_zero_of_abs_ge ?_
    rcases not_and_or.mp ht with ht0 | htc
    · have ht_le : t ≤ 0 := not_lt.mp ht0
      have h1 : min τ (c - τ) ≤ τ := min_le_left _ _
      have h2 : τ ≤ |t - τ| := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.1])]
        linarith
      exact h1.trans h2
    · have hc_le : c ≤ t := not_lt.mp htc
      have h1 : min τ (c - τ) ≤ c - τ := min_le_right _ _
      have h2 : c - τ ≤ |t - τ| := by
        rw [abs_of_nonneg (by linarith [hτ.2])]
        linarith
      exact h1.trans h2
  · exact triangleDensity_of_not h t

/-- `Real.triangleDensity` vanishes at the left endpoint `0`. -/
@[simp, grind =]
theorem triangleDensity_zero (c P τ : ℝ) : triangleDensity c P τ 0 = 0 :=
  triangleDensity_eq_zero_of_notMem_Ioo (by simp)

/-- `Real.triangleDensity` vanishes at the right endpoint `c`. -/
@[simp, grind =]
theorem triangleDensity_right (c P τ : ℝ) : triangleDensity c P τ c = 0 :=
  triangleDensity_eq_zero_of_notMem_Ioo (by simp)

/-- `Real.triangleDensity` vanishes for all `t ≤ 0`. -/
theorem triangleDensity_eq_zero_of_nonpos {c P τ t : ℝ} (ht : t ≤ 0) :
    triangleDensity c P τ t = 0 :=
  triangleDensity_eq_zero_of_notMem_Ioo fun h ↦ not_lt_of_ge ht h.1

/-- `Real.triangleDensity` vanishes for all `t ≥ c`. -/
theorem triangleDensity_eq_zero_of_le {c P τ t : ℝ} (ht : c ≤ t) :
    triangleDensity c P τ t = 0 :=
  triangleDensity_eq_zero_of_notMem_Ioo fun h ↦ not_lt_of_ge ht h.2

private lemma integral_split_four {g : ℝ → ℝ} (hg : Continuous g) (a b c d : ℝ) :
    ∫ t in a..d, g t =
      ((∫ t in a..b, g t) + ∫ t in b..c, g t) + ((∫ t in c..d, g t)) := by
  have h1 : ∫ t in a..d, g t = (∫ t in a..c, g t) + ∫ t in c..d, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable a c) (hg.intervalIntegrable c d)).symm
  have h2 : ∫ t in a..c, g t = (∫ t in a..b, g t) + ∫ t in b..c, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable a b) (hg.intervalIntegrable b c)).symm
  rw [h1, h2]

private lemma integral_triangleDensity_left_half {c P τ : ℝ} (hc : 0 < c) (hP : 0 < P)
    (hτ : τ ∈ Set.Ioo 0 c) :
    ∫ t in (τ - min τ (c - τ))..τ, triangleDensity c P τ t = P / 2 := by
  set m : ℝ := min τ (c - τ)
  have hm : 0 < m := lt_min hτ.1 (sub_pos.mpr hτ.2)
  have hm_ne : m ≠ 0 := hm.ne'
  have hcongr : Set.EqOn (triangleDensity c P τ) (fun t ↦ (P / m ^ 2) * (t - (τ - m)))
      (Set.uIcc (τ - m) τ) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [triangleDensity_of_pos hc hP hτ]
    have habs : |t - τ| = τ - t := by rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    have hnonneg : 0 ≤ 1 - (τ - t) / m := by
      have hdiv : (τ - t) / m ≤ 1 := (div_le_one hm).mpr (by linarith [ht.1])
      linarith
    rw [habs, max_eq_right hnonneg]
    change P / m * (1 - (τ - t) / m) = P / m ^ 2 * (t - (τ - m))
    field_simp
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (τ - m) τ,
      HasDerivAt (fun u ↦ (P / (2 * m ^ 2)) * (u - (τ - m)) ^ 2)
        ((P / m ^ 2) * (t - (τ - m))) t := by
    intro t _
    have h1 : HasDerivAt (fun u ↦ u - (τ - m)) 1 t := (hasDerivAt_id t).sub_const (τ - m)
    have h2 : HasDerivAt (fun u ↦ (u - (τ - m)) ^ 2) (2 * (t - (τ - m)) ^ 1 * 1) t := h1.pow 2
    refine (h2.const_mul (P / (2 * m ^ 2))).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun t ↦ (P / m ^ 2) * (t - (τ - m))) volume (τ - m) τ :=
    (by fun_prop : Continuous fun t ↦ (P / m ^ 2) * (t - (τ - m))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  field_simp
  ring

/-- Total mass of `Real.triangleDensity c P τ` on `[0, c]` equals `P`. -/
theorem integral_triangleDensity {c P τ : ℝ} (hc : 0 < c) (hP : 0 < P) (hτ : τ ∈ Set.Ioo 0 c) :
    ∫ t in (0 : ℝ)..c, triangleDensity c P τ t = P := by
  set m : ℝ := min τ (c - τ)
  set φ : ℝ → ℝ := triangleDensity c P τ
  have hcont : Continuous φ := continuous_triangleDensity c P τ
  have hsplit : ∫ t in (0 : ℝ)..c, φ t =
      ((∫ t in (0 : ℝ)..(τ - m), φ t) + ∫ t in (τ - m)..τ, φ t) +
        ((∫ t in τ..(τ + m), φ t) + ∫ t in (τ + m)..c, φ t) := by
    rw [integral_split_four hcont 0 (τ - m) τ c,
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable τ (τ + m)) (hcont.intervalIntegrable (τ + m) c)).symm]
  have hleft_zero : ∫ t in (0 : ℝ)..(τ - m), φ t = 0 := by
    have h0 : ∀ t ∈ Set.uIcc 0 (τ - m), φ t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le (sub_nonneg.mpr (min_le_left _ _))] at ht
      refine triangleDensity_eq_zero_of_abs_ge ?_
      have hm : 0 ≤ m := le_min hτ.1.le (sub_nonneg.mpr hτ.2.le)
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2, hm])]
      linarith [ht.2]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hright_zero : ∫ t in (τ + m)..c, φ t = 0 := by
    have h0 : ∀ t ∈ Set.uIcc (τ + m) c, φ t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le (add_le_of_le_sub_left (min_le_right _ _))] at ht
      refine triangleDensity_eq_zero_of_abs_ge ?_
      have hm : 0 ≤ m := le_min hτ.1.le (sub_nonneg.mpr hτ.2.le)
      rw [abs_of_nonneg (by linarith [ht.1, hm])]
      linarith [ht.1]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hleft_half : ∫ t in (τ - m)..τ, φ t = P / 2 :=
    integral_triangleDensity_left_half hc hP hτ
  have hright_half : ∫ t in τ..(τ + m), φ t = P / 2 := by
    have hrefl : ∫ t in (τ - m)..τ, φ (2 * τ - t) = ∫ t in τ..(τ + m), φ t := by
      rw [intervalIntegral.integral_comp_sub_left φ (2 * τ)]
      ring_nf
    have hsymm : ∀ t, φ (2 * τ - t) = φ t := fun t ↦ by
      simp only [φ, triangleDensity_def]
      rw [show (2 * τ - t) - τ = -(t - τ) by ring, abs_neg]
    simp_rw [hsymm] at hrefl
    rw [← hrefl, hleft_half]
  rw [hsplit, hleft_zero, hleft_half, hright_half, hright_zero]
  ring

/-- First moment of `Real.triangleDensity c P τ` on `[0, c]` equals `P * τ`. -/
theorem integral_mul_triangleDensity {c P τ : ℝ} (hc : 0 < c) (hP : 0 < P)
    (hτ : τ ∈ Set.Ioo 0 c) :
    ∫ t in (0 : ℝ)..c, t * triangleDensity c P τ t = P * τ := by
  set m : ℝ := min τ (c - τ)
  set φ : ℝ → ℝ := triangleDensity c P τ
  set ψ : ℝ → ℝ := fun t ↦ (t - τ) * φ t
  have hcont_φ : Continuous φ := continuous_triangleDensity c P τ
  have hcont_ψ : Continuous ψ := (continuous_id.sub continuous_const).mul hcont_φ
  have hdecomp : ∫ t in (0 : ℝ)..c, t * φ t =
      (∫ t in (0 : ℝ)..c, ψ t) + τ * ∫ t in (0 : ℝ)..c, φ t := by
    have hfun : (fun t ↦ t * φ t) = fun t ↦ ψ t + τ * φ t := funext fun t ↦ by simp only [ψ]; ring
    rw [hfun, intervalIntegral.integral_add (hcont_ψ.intervalIntegrable 0 c)
      ((hcont_φ.const_mul τ).intervalIntegrable 0 c), intervalIntegral.integral_const_mul]
  have hsplit : ∫ t in (0 : ℝ)..c, ψ t =
      ((∫ t in (0 : ℝ)..(τ - m), ψ t) + ∫ t in (τ - m)..τ, ψ t) +
        ((∫ t in τ..(τ + m), ψ t) + ∫ t in (τ + m)..c, ψ t) := by
    rw [integral_split_four hcont_ψ 0 (τ - m) τ c,
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_ψ.intervalIntegrable τ (τ + m)) (hcont_ψ.intervalIntegrable (τ + m) c)).symm]
  have hleft_zero : ∫ t in (0 : ℝ)..(τ - m), ψ t = 0 := by
    have h0 : ∀ t ∈ Set.uIcc 0 (τ - m), ψ t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le (sub_nonneg.mpr (min_le_left _ _))] at ht
      have hm : 0 ≤ m := le_min hτ.1.le (sub_nonneg.mpr hτ.2.le)
      have hφ0 : φ t = 0 := triangleDensity_eq_zero_of_abs_ge <| by
        rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2, hm])]
        linarith [ht.2]
      simp [ψ, hφ0]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hright_zero : ∫ t in (τ + m)..c, ψ t = 0 := by
    have h0 : ∀ t ∈ Set.uIcc (τ + m) c, ψ t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le (add_le_of_le_sub_left (min_le_right _ _))] at ht
      have hm : 0 ≤ m := le_min hτ.1.le (sub_nonneg.mpr hτ.2.le)
      have hφ0 : φ t = 0 := triangleDensity_eq_zero_of_abs_ge <| by
        rw [abs_of_nonneg (by linarith [ht.1, hm])]
        linarith [ht.1]
      simp [ψ, hφ0]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hodd : ∫ t in (τ - m)..τ, ψ t = - ∫ t in τ..(τ + m), ψ t := by
    have hrefl : ∫ t in (τ - m)..τ, ψ (2 * τ - t) = ∫ t in τ..(τ + m), ψ t := by
      rw [intervalIntegral.integral_comp_sub_left ψ (2 * τ)]
      ring_nf
    have hanti : (fun t ↦ ψ (2 * τ - t)) = fun t ↦ -ψ t := funext fun t ↦ by
      have hφs : φ (2 * τ - t) = φ t := by
        simp only [φ, triangleDensity_def]
        rw [show (2 * τ - t) - τ = -(t - τ) by ring, abs_neg]
      simp only [ψ, hφs]
      ring
    rw [hanti, intervalIntegral.integral_neg] at hrefl
    linarith
  have hψ_zero : ∫ t in (0 : ℝ)..c, ψ t = 0 := by
    rw [hsplit, hleft_zero, hright_zero, hodd]
    ring
  rw [hdecomp, hψ_zero, integral_triangleDensity hc hP hτ]
  ring

end TriangleDensity

/-! ### 2. Second-Order Volterra Primitives and Convexity -/

section TrianglePrimitive

private noncomputable def secondPrimitive (φ : ℝ → ℝ) (y₀ d₀ x : ℝ) : ℝ :=
  y₀ + d₀ * x + ∫ t in (0 : ℝ)..x, φ t * (x - t)

private lemma secondPrimitive_eq_sub {φ : ℝ → ℝ} (hφ : Continuous φ) (y₀ d₀ x : ℝ) :
    secondPrimitive φ y₀ d₀ x =
      y₀ + d₀ * x + x * (∫ t in (0 : ℝ)..x, φ t) - ∫ t in (0 : ℝ)..x, t * φ t := by
  have hint1 : IntervalIntegrable (fun t ↦ x * φ t) volume 0 x :=
    (hφ.const_mul x).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun t ↦ t * φ t) volume 0 x :=
    (continuous_id.mul hφ).intervalIntegrable 0 x
  have hfun : (fun t ↦ φ t * (x - t)) = fun t ↦ x * φ t - t * φ t := funext fun t ↦ by ring
  rw [secondPrimitive, hfun, intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul]
  ring

private lemma hasDerivAt_secondPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ) (y₀ d₀ x : ℝ) :
    HasDerivAt (secondPrimitive φ y₀ d₀) (d₀ + ∫ t in (0 : ℝ)..x, φ t) x := by
  have hfun : secondPrimitive φ y₀ d₀ =
      fun u ↦ y₀ + d₀ * u + u * (∫ t in (0 : ℝ)..u, φ t) - ∫ t in (0 : ℝ)..u, t * φ t :=
    funext (secondPrimitive_eq_sub hφ y₀ d₀)
  rw [hfun]
  have hI0 : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, φ t) (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 x)
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  have hI1 : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, t * φ t) (x * φ x) x :=
    intervalIntegral.integral_hasDerivAt_right ((continuous_id.mul hφ).intervalIntegrable 0 x)
      (continuous_id.mul hφ).aestronglyMeasurable.stronglyMeasurableAtFilter
      (continuous_id.mul hφ).continuousAt
  have hlin : HasDerivAt (fun u ↦ y₀ + d₀ * u) d₀ x := by
    simpa using ((hasDerivAt_id x).const_mul d₀).const_add y₀
  have hprod : HasDerivAt (fun u ↦ u * ∫ t in (0 : ℝ)..u, φ t)
      (1 * (∫ t in (0 : ℝ)..x, φ t) + x * φ x) x :=
    (hasDerivAt_id x).mul hI0
  refine ((hlin.add hprod).sub hI1).congr_deriv ?_
  ring

private lemma deriv_secondPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ) (y₀ d₀ x : ℝ) :
    deriv (secondPrimitive φ y₀ d₀) x = d₀ + ∫ t in (0 : ℝ)..x, φ t :=
  (hasDerivAt_secondPrimitive hφ y₀ d₀ x).deriv

private lemma differentiable_secondPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ) (y₀ d₀ : ℝ) :
    Differentiable ℝ (secondPrimitive φ y₀ d₀) :=
  fun x ↦ (hasDerivAt_secondPrimitive hφ y₀ d₀ x).differentiableAt

private lemma hasDerivAt_deriv_secondPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ) (y₀ d₀ x : ℝ) :
    HasDerivAt (deriv (secondPrimitive φ y₀ d₀)) (φ x) x := by
  have hfun : deriv (secondPrimitive φ y₀ d₀) = fun u ↦ d₀ + ∫ t in (0 : ℝ)..u, φ t :=
    funext (deriv_secondPrimitive hφ y₀ d₀)
  rw [hfun]
  have hI0 : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, φ t) (φ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 x)
      hφ.aestronglyMeasurable.stronglyMeasurableAtFilter hφ.continuousAt
  simpa using hI0.const_add d₀

private lemma deriv2_secondPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ) (y₀ d₀ x : ℝ) :
    deriv^[2] (secondPrimitive φ y₀ d₀) x = φ x :=
  (hasDerivAt_deriv_secondPrimitive hφ y₀ d₀ x).deriv

private lemma differentiable_deriv_secondPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ) (y₀ d₀ : ℝ) :
    Differentiable ℝ (deriv (secondPrimitive φ y₀ d₀)) :=
  fun x ↦ (hasDerivAt_deriv_secondPrimitive hφ y₀ d₀ x).differentiableAt

private lemma contDiff_two_secondPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ) (y₀ d₀ : ℝ) :
    ContDiff ℝ 2 (secondPrimitive φ y₀ d₀) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨differentiable_secondPrimitive hφ y₀ d₀, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_deriv_secondPrimitive hφ y₀ d₀, ?_⟩
  have hfun : deriv (deriv (secondPrimitive φ y₀ d₀)) = φ :=
    funext (deriv2_secondPrimitive hφ y₀ d₀)
  rwa [hfun]

private lemma convexOn_univ_secondPrimitive {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) (y₀ d₀ : ℝ) :
    ConvexOn ℝ Set.univ (secondPrimitive φ y₀ d₀) := by
  refine convexOn_of_deriv2_nonneg' convex_univ
    (differentiable_secondPrimitive hφ y₀ d₀).differentiableOn
    (differentiable_deriv_secondPrimitive hφ y₀ d₀).differentiableOn fun x _ ↦ ?_
  rw [deriv2_secondPrimitive hφ y₀ d₀ x]
  exact hφ_nonneg x

/-- Twice-differentiable convex primitive of `Real.triangleDensity c P τ` with value `y₀` and
slope `d₀` at `0`: `x ↦ y₀ + d₀ * x + ∫ t in 0..x, triangleDensity c P τ t * (x - t)`. -/
noncomputable def trianglePrimitive (c y₀ d₀ P τ x : ℝ) : ℝ :=
  y₀ + d₀ * x + ∫ t in (0 : ℝ)..x, triangleDensity c P τ t * (x - t)

/-- Definitional unfolding of `Real.trianglePrimitive`. -/
theorem trianglePrimitive_def (c y₀ d₀ P τ x : ℝ) :
    trianglePrimitive c y₀ d₀ P τ x =
      y₀ + d₀ * x + ∫ t in (0 : ℝ)..x, triangleDensity c P τ t * (x - t) := by
  rw [trianglePrimitive]

private lemma trianglePrimitive_eq_secondPrimitive (c y₀ d₀ P τ : ℝ) :
    trianglePrimitive c y₀ d₀ P τ = secondPrimitive (triangleDensity c P τ) y₀ d₀ :=
  funext fun x ↦ by rw [trianglePrimitive_def, secondPrimitive]

/-- Decomposition of `Real.trianglePrimitive` separating `x * ∫_0^x` and `∫_0^x t * ...`. -/
theorem trianglePrimitive_eq_sub (c y₀ d₀ P τ x : ℝ) :
    trianglePrimitive c y₀ d₀ P τ x =
      y₀ + d₀ * x + x * (∫ t in (0 : ℝ)..x, triangleDensity c P τ t) -
        ∫ t in (0 : ℝ)..x, t * triangleDensity c P τ t := by
  rw [trianglePrimitive_eq_secondPrimitive]
  exact secondPrimitive_eq_sub (continuous_triangleDensity c P τ) y₀ d₀ x

/-- Derivative relation (`HasDerivAt`) for `Real.trianglePrimitive` at every point `x : ℝ`. -/
theorem hasDerivAt_trianglePrimitive (c y₀ d₀ P τ x : ℝ) :
    HasDerivAt (trianglePrimitive c y₀ d₀ P τ)
      (d₀ + ∫ t in (0 : ℝ)..x, triangleDensity c P τ t) x := by
  rw [trianglePrimitive_eq_secondPrimitive]
  exact hasDerivAt_secondPrimitive (continuous_triangleDensity c P τ) y₀ d₀ x

/-- First derivative of `Real.trianglePrimitive c y₀ d₀ P τ` at `x`. -/
theorem deriv_trianglePrimitive (c y₀ d₀ P τ x : ℝ) :
    deriv (trianglePrimitive c y₀ d₀ P τ) x = d₀ + ∫ t in (0 : ℝ)..x, triangleDensity c P τ t := by
  rw [trianglePrimitive_eq_secondPrimitive]
  exact deriv_secondPrimitive (continuous_triangleDensity c P τ) y₀ d₀ x

/-- Differentiability of `Real.trianglePrimitive c y₀ d₀ P τ` on `ℝ`. -/
theorem differentiable_trianglePrimitive (c y₀ d₀ P τ : ℝ) :
    Differentiable ℝ (trianglePrimitive c y₀ d₀ P τ) := by
  rw [trianglePrimitive_eq_secondPrimitive]
  exact differentiable_secondPrimitive (continuous_triangleDensity c P τ) y₀ d₀

/-- Derivative relation (`HasDerivAt`) for `deriv (Real.trianglePrimitive c y₀ d₀ P τ)` at `x`. -/
theorem hasDerivAt_deriv_trianglePrimitive (c y₀ d₀ P τ x : ℝ) :
    HasDerivAt (deriv (trianglePrimitive c y₀ d₀ P τ)) (triangleDensity c P τ x) x := by
  rw [trianglePrimitive_eq_secondPrimitive]
  exact hasDerivAt_deriv_secondPrimitive (continuous_triangleDensity c P τ) y₀ d₀ x

/-- Second derivative of `Real.trianglePrimitive c y₀ d₀ P τ` at `x` equals
`Real.triangleDensity c P τ x`. -/
theorem deriv2_trianglePrimitive (c y₀ d₀ P τ x : ℝ) :
    deriv^[2] (trianglePrimitive c y₀ d₀ P τ) x = triangleDensity c P τ x := by
  rw [trianglePrimitive_eq_secondPrimitive]
  exact deriv2_secondPrimitive (continuous_triangleDensity c P τ) y₀ d₀ x

/-- Differentiability of `deriv (Real.trianglePrimitive c y₀ d₀ P τ)` on `ℝ`. -/
theorem differentiable_deriv_trianglePrimitive (c y₀ d₀ P τ : ℝ) :
    Differentiable ℝ (deriv (trianglePrimitive c y₀ d₀ P τ)) := by
  rw [trianglePrimitive_eq_secondPrimitive]
  exact differentiable_deriv_secondPrimitive (continuous_triangleDensity c P τ) y₀ d₀

/-- `Real.trianglePrimitive c y₀ d₀ P τ` is `C^2` on `ℝ`. -/
theorem contDiff_two_trianglePrimitive (c y₀ d₀ P τ : ℝ) :
    ContDiff ℝ 2 (trianglePrimitive c y₀ d₀ P τ) := by
  rw [trianglePrimitive_eq_secondPrimitive]
  exact contDiff_two_secondPrimitive (continuous_triangleDensity c P τ) y₀ d₀

/-- `Real.trianglePrimitive c y₀ d₀ P τ` is globally convex on `ℝ`. -/
theorem convexOn_univ_trianglePrimitive (c y₀ d₀ P τ : ℝ) :
    ConvexOn ℝ Set.univ (trianglePrimitive c y₀ d₀ P τ) := by
  rw [trianglePrimitive_eq_secondPrimitive]
  exact convexOn_univ_secondPrimitive (continuous_triangleDensity c P τ)
    (triangleDensity_nonneg c P τ) y₀ d₀

/-- Value of `Real.trianglePrimitive c y₀ d₀ P τ` at `0`. -/
@[simp, grind =]
theorem trianglePrimitive_zero (c y₀ d₀ P τ : ℝ) :
    trianglePrimitive c y₀ d₀ P τ 0 = y₀ := by
  simp [trianglePrimitive_def]

/-- First derivative of `Real.trianglePrimitive c y₀ d₀ P τ` at `0`. -/
@[simp, grind =]
theorem deriv_trianglePrimitive_zero (c y₀ d₀ P τ : ℝ) :
    deriv (trianglePrimitive c y₀ d₀ P τ) 0 = d₀ := by
  simp [deriv_trianglePrimitive]

/-- Second derivative of `Real.trianglePrimitive c y₀ d₀ P τ` at `0`. -/
@[simp, grind =]
theorem deriv2_trianglePrimitive_zero (c y₀ d₀ P τ : ℝ) :
    deriv^[2] (trianglePrimitive c y₀ d₀ P τ) 0 = 0 := by
  simp [deriv2_trianglePrimitive]

/-- Value of `Real.trianglePrimitive c y₀ d₀ P τ` at the right endpoint `c`. -/
theorem trianglePrimitive_right {c y₀ d₀ P τ : ℝ} (hc : 0 < c) (hP : 0 < P)
    (hτ : τ ∈ Set.Ioo 0 c) :
    trianglePrimitive c y₀ d₀ P τ c = y₀ + d₀ * c + P * (c - τ) := by
  rw [trianglePrimitive_eq_sub, integral_triangleDensity hc hP hτ,
    integral_mul_triangleDensity hc hP hτ]
  ring

/-- First derivative of `Real.trianglePrimitive c y₀ d₀ P τ` at the right endpoint `c`. -/
theorem deriv_trianglePrimitive_right {c y₀ d₀ P τ : ℝ} (hc : 0 < c) (hP : 0 < P)
    (hτ : τ ∈ Set.Ioo 0 c) :
    deriv (trianglePrimitive c y₀ d₀ P τ) c = d₀ + P := by
  rw [deriv_trianglePrimitive, integral_triangleDensity hc hP hτ]

/-- Second derivative of `Real.trianglePrimitive c y₀ d₀ P τ` at the right endpoint `c`. -/
@[simp, grind =]
theorem deriv2_trianglePrimitive_right (c y₀ d₀ P τ : ℝ) :
    deriv^[2] (trianglePrimitive c y₀ d₀ P τ) c = 0 := by
  simp [deriv2_trianglePrimitive]

end TrianglePrimitive

/-! ### 3. Convex $C^2$ Hermite Interpolation -/

section HermiteInterpolation

private noncomputable def boundarySpike (s δ t : ℝ) : ℝ :=
  s * max 0 (1 - t / δ)

private lemma continuous_boundarySpike (s δ : ℝ) : Continuous (boundarySpike s δ) := by
  unfold boundarySpike
  fun_prop

private lemma boundarySpike_nonneg {s : ℝ} (hs : 0 ≤ s) (δ t : ℝ) :
    0 ≤ boundarySpike s δ t := by
  rw [boundarySpike]
  positivity

private lemma boundarySpike_zero (s δ : ℝ) : boundarySpike s δ 0 = s := by
  simp [boundarySpike]

private lemma boundarySpike_eq_zero_of_le {s δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) :
    boundarySpike s δ t = 0 := by
  have h1 : 1 ≤ t / δ := (one_le_div hδ).mpr ht
  have hmax : max 0 (1 - t / δ) = 0 := max_eq_left (by linarith)
  rw [boundarySpike, hmax, mul_zero]

private lemma integral_boundarySpike {s δ c : ℝ} (hδ : 0 < δ) (hδc : δ ≤ c) :
    ∫ t in (0 : ℝ)..c, boundarySpike s δ t = s * δ / 2 := by
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hcont : Continuous (boundarySpike s δ) := continuous_boundarySpike s δ
  have hsplit : ∫ t in (0 : ℝ)..c, boundarySpike s δ t =
      (∫ t in (0 : ℝ)..δ, boundarySpike s δ t) + ∫ t in δ..c, boundarySpike s δ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ c)).symm
  have hright : ∫ t in δ..c, boundarySpike s δ t = 0 := by
    have h0 : ∀ t ∈ Set.uIcc δ c, boundarySpike s δ t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le hδc] at ht
      exact boundarySpike_eq_zero_of_le hδ ht.1
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hleft : ∫ t in (0 : ℝ)..δ, boundarySpike s δ t = s * δ / 2 := by
    have hcongr : Set.EqOn (boundarySpike s δ) (fun t ↦ s * (1 - t / δ)) (Set.uIcc 0 δ) := by
      intro t ht
      rw [Set.uIcc_of_le hδ.le] at ht
      have hdiv : t / δ ≤ 1 := (div_le_one hδ).mpr ht.2
      rw [boundarySpike, max_eq_right (by linarith)]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc 0 δ,
        HasDerivAt (fun u ↦ -(s * δ / 2) * (1 - u / δ) ^ 2) (s * (1 - t / δ)) t := by
      intro t _
      have h1 : HasDerivAt (fun u ↦ 1 - u / δ) (0 - 1 / δ) t :=
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const δ)
      have h2 : HasDerivAt (fun u ↦ (1 - u / δ) ^ 2) (2 * (1 - t / δ) ^ 1 * (0 - 1 / δ)) t :=
        h1.pow 2
      refine (h2.const_mul (-(s * δ / 2))).congr_deriv ?_
      field_simp
      ring
    have hint : IntervalIntegrable (fun t ↦ s * (1 - t / δ)) volume 0 δ :=
      (by fun_prop : Continuous fun t ↦ s * (1 - t / δ)).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp
    ring
  rw [hsplit, hleft, hright, add_zero]

private lemma integral_mul_boundarySpike {s δ c : ℝ} (hδ : 0 < δ) (hδc : δ ≤ c) :
    ∫ t in (0 : ℝ)..c, t * boundarySpike s δ t = s * δ ^ 2 / 6 := by
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have hcont : Continuous (fun t ↦ t * boundarySpike s δ t) :=
    continuous_id.mul (continuous_boundarySpike s δ)
  have hsplit : ∫ t in (0 : ℝ)..c, t * boundarySpike s δ t =
      (∫ t in (0 : ℝ)..δ, t * boundarySpike s δ t) + ∫ t in δ..c, t * boundarySpike s δ t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ c)).symm
  have hright : ∫ t in δ..c, t * boundarySpike s δ t = 0 := by
    have h0 : ∀ t ∈ Set.uIcc δ c, t * boundarySpike s δ t = 0 := by
      intro t ht
      rw [Set.uIcc_of_le hδc] at ht
      simp [boundarySpike_eq_zero_of_le hδ ht.1]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have hleft : ∫ t in (0 : ℝ)..δ, t * boundarySpike s δ t = s * δ ^ 2 / 6 := by
    have hcongr : Set.EqOn (fun t ↦ t * boundarySpike s δ t)
        (fun t ↦ s * t - (s / δ) * t ^ 2) (Set.uIcc 0 δ) := by
      intro t ht
      rw [Set.uIcc_of_le hδ.le] at ht
      have hdiv : t / δ ≤ 1 := (div_le_one hδ).mpr ht.2
      dsimp only [boundarySpike]
      rw [max_eq_right (by linarith)]
      ring
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ t ∈ Set.uIcc 0 δ,
        HasDerivAt (fun u ↦ (s / 2) * u ^ 2 - (s / (3 * δ)) * u ^ 3)
          (s * t - (s / δ) * t ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun u ↦ (s / 2) * u ^ 2 - (s / (3 * δ)) * u ^ 3)
          ((s / 2) * (2 * t ^ 1) - (s / (3 * δ)) * (3 * t ^ 2)) t :=
        ((hasDerivAt_pow 2 t).const_mul (s / 2)).sub
          ((hasDerivAt_pow 3 t).const_mul (s / (3 * δ)))
      refine h1.congr_deriv ?_
      field_simp
    have hint : IntervalIntegrable (fun t ↦ s * t - (s / δ) * t ^ 2) volume 0 δ :=
      (by fun_prop : Continuous fun t ↦ s * t - (s / δ) * t ^ 2).intervalIntegrable 0 δ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp
    ring
  rw [hsplit, hleft, hright, add_zero]

private lemma exists_convex_contDiff_two_hermite_zero {c : ℝ} (hc : 0 < c)
    (y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁) (hd : d₀ < d₁)
    (hy : y₁ - y₀ - d₀ * c ∈ Set.Ioo 0 ((d₁ - d₀) * c)) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
      f 0 = y₀ ∧ deriv f 0 = d₀ ∧ deriv^[2] f 0 = s₀ ∧
      f c = y₁ ∧ deriv f c = d₁ ∧ deriv^[2] f c = s₁ := by
  set Ptot : ℝ := d₁ - d₀
  have hPtot : 0 < Ptot := sub_pos.mpr hd
  set Mtot : ℝ := d₁ * c - (y₁ - y₀)
  have hMtot_pos : 0 < Mtot := by dsimp [Mtot]; linarith [hy.2]
  have hMtot_lt : Mtot < Ptot * c := by dsimp [Mtot, Ptot]; linarith [hy.1]
  set m₀ : ℝ := min Mtot (Ptot * c - Mtot)
  have hm₀_pos : 0 < m₀ := lt_min hMtot_pos (sub_pos.mpr hMtot_lt)
  have hm₀_le_left : m₀ ≤ Mtot := min_le_left _ _
  have hm₀_le_right : m₀ ≤ Ptot * c - Mtot := min_le_right _ _
  have hm₀_le_half : m₀ ≤ Ptot * c / 2 := by linarith
  set S : ℝ := s₀ + s₁ + 1
  have hS_pos : 0 < S := by positivity
  set δ : ℝ := min (c / 3) (m₀ / (2 * S * c))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le_third : δ ≤ c / 3 := min_le_left _ _
  have hδ_le_c : δ ≤ c := by linarith
  have hδ_le_bound : δ ≤ m₀ / (2 * S * c) := min_le_right _ _
  have hscδ_le : (s₀ + s₁) * c * δ ≤ m₀ / 2 := by
    have hmul : δ * (2 * S * c) ≤ m₀ := (le_div_iff₀ (by positivity)).mp hδ_le_bound
    have hle_S : (s₀ + s₁) * c * δ ≤ S * c * δ := by
      have h1 : s₀ + s₁ ≤ S := by dsimp [S]; linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hc.le) hδ_pos.le
    linarith
  have hδ_sq_le : δ ^ 2 ≤ c * δ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hδ_le_c hδ_pos.le
  set P' : ℝ := Ptot - (s₀ + s₁) * δ / 2
  set M' : ℝ := Mtot - (s₀ * δ ^ 2 / 6 + c * (s₁ * δ / 2) - s₁ * δ ^ 2 / 6)
  have hP'_pos : 0 < P' := by
    have hmul : ((s₀ + s₁) * δ / 2) * c < Ptot * c := by
      have h1 : ((s₀ + s₁) * δ / 2) * c = ((s₀ + s₁) * c * δ) / 2 := by ring
      have h2 : 0 < Ptot * c := mul_pos hPtot hc
      linarith
    have hlt := lt_of_mul_lt_mul_right hmul hc.le
    dsimp [P']
    linarith
  have hM'_pos : 0 < M' := by
    have h1 : s₀ * δ ^ 2 / 6 ≤ s₀ * (c * δ) / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_sq_le hs₀) (by positivity)
    have h2 : 0 ≤ s₁ * δ ^ 2 / 6 := by positivity
    have h3 : s₀ * (c * δ) / 6 + c * (s₁ * δ / 2) ≤ (s₀ + s₁) * c * δ := by
      have hs0_nonneg : 0 ≤ s₀ * c * δ := by positivity
      have hs1_nonneg : 0 ≤ s₁ * c * δ := by positivity
      linarith
    dsimp [M']
    linarith
  have hM'_lt : M' < P' * c := by
    have hdiff : P' * c - M' =
        (Ptot * c - Mtot) - (s₀ * c * δ / 2 - s₀ * δ ^ 2 / 6 + s₁ * δ ^ 2 / 6) := by
      dsimp [P', M']
      ring
    have h1 : s₁ * δ ^ 2 / 6 ≤ s₁ * (c * δ) / 6 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_sq_le hs₁) (by positivity)
    have h2 : 0 ≤ s₀ * δ ^ 2 / 6 := by positivity
    have h3 : s₀ * c * δ / 2 + s₁ * (c * δ) / 6 ≤ (s₀ + s₁) * c * δ := by
      have hs0_nonneg : 0 ≤ s₀ * c * δ := by positivity
      have hs1_nonneg : 0 ≤ s₁ * c * δ := by positivity
      linarith
    linarith
  set τ' : ℝ := M' / P'
  have hτ'_mem : τ' ∈ Set.Ioo 0 c := by
    rw [mul_comm] at hM'_lt
    exact ⟨div_pos hM'_pos hP'_pos, (div_lt_iff₀ hP'_pos).mpr hM'_lt⟩
  have hPτ' : P' * τ' = M' := mul_div_cancel₀ M' hP'_pos.ne'
  set b₀ : ℝ → ℝ := boundarySpike s₀ δ
  set b₁ : ℝ → ℝ := fun t ↦ boundarySpike s₁ δ (c - t)
  set φ : ℝ → ℝ := fun t ↦ triangleDensity c P' τ' t + b₀ t + b₁ t
  have hcont_b₀ : Continuous b₀ := continuous_boundarySpike s₀ δ
  have hcont_b₁ : Continuous b₁ :=
    (continuous_boundarySpike s₁ δ).comp (continuous_const.sub continuous_id)
  have hcont_φ : Continuous φ :=
    ((continuous_triangleDensity c P' τ').add hcont_b₀).add hcont_b₁
  have hφ_nonneg : ∀ t, 0 ≤ φ t := fun t ↦
    add_nonneg (add_nonneg (triangleDensity_nonneg c P' τ' t) (boundarySpike_nonneg hs₀ δ t))
      (boundarySpike_nonneg hs₁ δ (c - t))
  have hint_tri : IntervalIntegrable (triangleDensity c P' τ') volume 0 c :=
    (continuous_triangleDensity c P' τ').intervalIntegrable 0 c
  have hint_b₀ : IntervalIntegrable b₀ volume 0 c := hcont_b₀.intervalIntegrable 0 c
  have hint_b₁ : IntervalIntegrable b₁ volume 0 c := hcont_b₁.intervalIntegrable 0 c
  have hb₁_eq : ∫ t in (0 : ℝ)..c, b₁ t = s₁ * δ / 2 := by
    have hcomp := intervalIntegral.integral_comp_sub_left (boundarySpike s₁ δ) c (a := 0) (b := c)
    rw [sub_self, sub_zero] at hcomp
    change ∫ t in (0 : ℝ)..c, boundarySpike s₁ δ (c - t) = s₁ * δ / 2
    rw [hcomp, integral_boundarySpike hδ_pos hδ_le_c]
  have hint_φ : ∫ t in (0 : ℝ)..c, φ t = Ptot := by
    have h1 : ∫ t in (0 : ℝ)..c, φ t =
        ((∫ t in (0 : ℝ)..c, triangleDensity c P' τ' t) + ∫ t in (0 : ℝ)..c, b₀ t) +
          ∫ t in (0 : ℝ)..c, b₁ t := by
      rw [intervalIntegral.integral_add (hint_tri.add hint_b₀) hint_b₁,
        intervalIntegral.integral_add hint_tri hint_b₀]
    rw [h1, integral_triangleDensity hc hP'_pos hτ'_mem,
      integral_boundarySpike hδ_pos hδ_le_c, hb₁_eq]
    dsimp [P']
    ring
  set f : ℝ → ℝ := secondPrimitive φ y₀ d₀
  refine ⟨f, contDiff_two_secondPrimitive hcont_φ y₀ d₀,
    convexOn_univ_secondPrimitive hcont_φ hφ_nonneg y₀ d₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [f, secondPrimitive]
  · simp [f, deriv_secondPrimitive hcont_φ]
  · rw [deriv2_secondPrimitive hcont_φ]
    simp only [φ, b₀, b₁, triangleDensity_zero, sub_zero]
    rw [boundarySpike_zero, boundarySpike_eq_zero_of_le hδ_pos hδ_le_c]
    ring
  · have hint_t_tri : IntervalIntegrable (fun t ↦ t * triangleDensity c P' τ' t) volume 0 c :=
      hint_tri.continuousOn_mul continuousOn_id
    have hint_t_b₀ : IntervalIntegrable (fun t ↦ t * b₀ t) volume 0 c :=
      hint_b₀.continuousOn_mul continuousOn_id
    have hint_t_b₁ : IntervalIntegrable (fun t ↦ t * b₁ t) volume 0 c :=
      hint_b₁.continuousOn_mul continuousOn_id
    have hint_b₁_raw : IntervalIntegrable (boundarySpike s₁ δ) volume 0 c :=
      (continuous_boundarySpike s₁ δ).intervalIntegrable 0 c
    have hint_t_b₁_raw : IntervalIntegrable (fun t ↦ t * boundarySpike s₁ δ t) volume 0 c :=
      hint_b₁_raw.continuousOn_mul continuousOn_id
    have hint_t_φ : ∫ t in (0 : ℝ)..c, t * φ t = Mtot := by
      have hfun : (fun t ↦ t * φ t) =
          fun t ↦ (t * triangleDensity c P' τ' t + t * b₀ t) + t * b₁ t :=
        funext fun t ↦ by simp only [φ]; ring
      have h1 : ∫ t in (0 : ℝ)..c, t * φ t =
          ((∫ t in (0 : ℝ)..c, t * triangleDensity c P' τ' t) +
            ∫ t in (0 : ℝ)..c, t * b₀ t) + ∫ t in (0 : ℝ)..c, t * b₁ t := by
        rw [hfun, intervalIntegral.integral_add (hint_t_tri.add hint_t_b₀) hint_t_b₁,
          intervalIntegral.integral_add hint_t_tri hint_t_b₀]
      have htb₁_eq : ∫ t in (0 : ℝ)..c, t * b₁ t = c * (s₁ * δ / 2) - s₁ * δ ^ 2 / 6 := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u ↦ (c - u) * boundarySpike s₁ δ u) c (a := 0) (b := c)
        rw [sub_self, sub_zero] at hcomp
        have hfun1 : (fun u ↦ (c - (c - u)) * boundarySpike s₁ δ (c - u)) =
            fun u ↦ u * b₁ u := funext fun u ↦ by simp only [b₁, sub_sub_cancel]
        rw [hfun1] at hcomp
        have hsub : ∫ u in (0 : ℝ)..c, (c - u) * boundarySpike s₁ δ u =
            c * (∫ u in (0 : ℝ)..c, boundarySpike s₁ δ u) -
              ∫ u in (0 : ℝ)..c, u * boundarySpike s₁ δ u := by
          have hf : (fun u ↦ (c - u) * boundarySpike s₁ δ u) =
              fun u ↦ c * boundarySpike s₁ δ u - u * boundarySpike s₁ δ u :=
            funext fun u ↦ by ring
          rw [hf, intervalIntegral.integral_sub (hint_b₁_raw.const_mul c) hint_t_b₁_raw,
            intervalIntegral.integral_const_mul]
        rw [hcomp, hsub, integral_boundarySpike hδ_pos hδ_le_c,
          integral_mul_boundarySpike hδ_pos hδ_le_c]
      rw [h1, integral_mul_triangleDensity hc hP'_pos hτ'_mem,
        integral_mul_boundarySpike hδ_pos hδ_le_c, htb₁_eq, hPτ']
      dsimp [M']
      ring
    dsimp [f]
    rw [secondPrimitive_eq_sub hcont_φ, hint_φ, hint_t_φ]
    dsimp [Ptot, Mtot]
    ring
  · dsimp [f]
    rw [deriv_secondPrimitive hcont_φ, hint_φ]
    dsimp [Ptot]
    ring
  · rw [deriv2_secondPrimitive hcont_φ]
    simp only [φ, b₀, b₁, triangleDensity_right, sub_self]
    rw [boundarySpike_eq_zero_of_le hδ_pos hδ_le_c, boundarySpike_zero]
    ring

/-- Existence of a globally convex $C^2$ Hermite interpolant `g : ℝ → ℝ` on `[a, b]` (`a < b`)
matching arbitrary endpoint values `y₀, y₁`, strictly increasing slopes `d₀ < d₁`, and
nonnegative second derivatives `0 ≤ s₀`, `0 ≤ s₁` whenever the secant increment
`y₁ - y₀ - d₀ * (b - a)` lies strictly between `0` and `(d₁ - d₀) * (b - a)`. -/
theorem exists_convex_contDiff_two_hermite {a b : ℝ} (hab : a < b)
    (y₀ d₀ s₀ y₁ d₁ s₁ : ℝ) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁) (hd : d₀ < d₁)
    (hy : y₁ - y₀ - d₀ * (b - a) ∈ Set.Ioo 0 ((d₁ - d₀) * (b - a))) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ConvexOn ℝ Set.univ g ∧
      g a = y₀ ∧ deriv g a = d₀ ∧ deriv^[2] g a = s₀ ∧
      g b = y₁ ∧ deriv g b = d₁ ∧ deriv^[2] g b = s₁ := by
  obtain ⟨f, hf_c2, hf_conv, hf0, hfd0, hfdd0, hfc, hfdc, hfddc⟩ :=
    exists_convex_contDiff_two_hermite_zero (sub_pos.mpr hab) y₀ d₀ s₀ y₁ d₁ s₁ hs₀ hs₁ hd hy
  set g : ℝ → ℝ := fun x ↦ f (x - a)
  have hf1 : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ∞ω) + 1) f from hf_c2)).2.2).differentiable
      (by simp)
  have hderiv : ∀ x, deriv g x = deriv f (x - a) := fun x ↦ by
    have hd1 := (hf1 (x - a)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const a)
    change deriv (f ∘ fun z ↦ z - a) x = deriv f (x - a)
    simpa using hd1.deriv
  have hderiv2 : ∀ x, deriv^[2] g x = deriv^[2] f (x - a) := fun x ↦ by
    have hfun : deriv g = (deriv f) ∘ fun z ↦ z - a := funext hderiv
    have hd2 := (hf2 (x - a)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const a)
    change deriv (deriv g) x = deriv (deriv f) (x - a)
    rw [hfun]
    simpa using hd2.deriv
  refine ⟨g, hf_c2.comp (contDiff_id.sub contDiff_const),
    ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlin : (u • x + v • y) - a = u • (x - a) + v • (y - a) := by
      simp only [smul_eq_mul]
      calc u * x + v * y - a = u * x + v * y - (u + v) * a := by rw [huv, one_mul]
        _ = u * (x - a) + v * (y - a) := by ring
    change f ((u • x + v • y) - a) ≤ u • f (x - a) + v • f (y - a)
    rw [hlin]
    exact hf_conv.2 trivial trivial hu hv huv
  · simp [g, hf0]
  · simp [hderiv, hfd0]
  · simp [hderiv2, hfdd0]
  · simp [g, hfc]
  · simp [hderiv, hfdc]
  · simp [hderiv2, hfddc]

end HermiteInterpolation

/-! ### 4. Worked Example -/

section Examples

/-- Worked instance of `Real.exists_convex_contDiff_two_hermite` on `[1, 3]` matching endpoint
values `(2, 6)`, slopes `(1, 5)`, and second derivatives `(3, 7)`. -/
theorem exists_convex_contDiff_two_hermite_benchmark :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ ConvexOn ℝ Set.univ g ∧
      g 1 = 2 ∧ deriv g 1 = 1 ∧ deriv^[2] g 1 = 3 ∧
      g 3 = 6 ∧ deriv g 3 = 5 ∧ deriv^[2] g 3 = 7 :=
  exists_convex_contDiff_two_hermite (by norm_num) 2 1 3 6 5 7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Examples

end Real
