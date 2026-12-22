/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Regularity of the Fundamental Equation of Information

This module proves the one-dimensional Aczél–Daróczy regularity theorem for symmetric information
functions `h : ℝ → ℝ` on `Set.Ioo (0 : ℝ) 1`, characterizing all regular solutions of
`h x = h (1 - x)` and the fundamental equation of information
$$h(x) + (1 - x)\, h\!\left(\frac{y}{1 - x}\right)
  = h(y) + (1 - y)\, h\!\left(\frac{x}{1 - y}\right)
  \qquad (x, y > 0,\ x + y < 1)$$
as scalar multiples `c * Real.shannonInfo1D x` under four progressively weaker hypotheses:

1. **Interval integrability (`Real.eq_mul_shannonInfo1D_of_intervalIntegrable`)**: integrating
   against `y` over `[(1 - x)/4, (1 - x)/2]` expresses `h` in terms of primitives `F` and `G`,
   bootstrapping continuity to `C²` regularity on `(0, 1)` and yielding the second-order ODE
   `h'' t = C / (t * (1 - t))` on `(0, 1)`.
2. **Continuity (`Real.eq_mul_shannonInfo1D_of_continuousOn`)**: immediate corollary of interval
   integrability.
3. **Local boundedness on an open subinterval (`Real.eq_mul_shannonInfo1D_of_bddOn_Ioo`)**: given
   the logarithmic representation `h x = x * l x + (1 - x) * l (1 - x)`, boundedness on `(a, b)`
   forces uniform boundedness near `0` and on all of `(0, 1)`, which iterates via `H (x ^ 2)` to
   vanishing at `1⁻` and `0⁺`, continuity on `(0, 1)`, and reduction to the continuous case.
4. **Pointwise continuity (`Real.eq_mul_shannonInfo1D_of_continuousAt`)** and **almost-everywhere
   strong measurability (`Real.eq_mul_shannonInfo1D_of_aestronglyMeasurable`)**: deduced by
   establishing local boundedness on an open subinterval.

## Main declarations

- `Real.shannonInfo1D`, `Real.shannonInfo1D_def`, `Real.shannonInfo1D_apply`,
  `Real.shannonInfo1D_symm`, `Real.shannonInfo1D_half`, `Real.shannonInfo1D_feim`:
  the 1D Shannon information function `x * Real.log x + (1 - x) * Real.log (1 - x)` and its
  symmetry, midpoint evaluation, and fundamental-equation identity.
- `Real.IsSymmInfoFun1D`, `Real.isSymmInfoFun1D_def`, `Real.isSymmInfoFun1D_iff`,
  `Real.isSymmInfoFun1D_congr`, `Real.isSymmInfoFun1D_mul_shannonInfo1D`,
  `Real.not_isSymmInfoFun1D_id`: predicate for symmetric 1D information functions, congruence, and
  positive/negative witnesses.
- `Real.eq_mul_shannonInfo1D_of_intervalIntegrable`: classification under interval integrability on
  closed subintervals of `(0, 1)`.
- `Real.eq_mul_shannonInfo1D_of_continuousOn`: classification under continuity on `(0, 1)`.
- `Real.eq_mul_shannonInfo1D_of_bddOn_Ioo`: classification under boundedness on a subinterval
  `(a, b) ⊆ (0, 1)` together with the logarithmic representation.
- `Real.eq_mul_shannonInfo1D_of_continuousAt`: classification under continuity at a single point
  in `(0, 1)` together with the logarithmic representation.
- `Real.eq_mul_shannonInfo1D_of_aestronglyMeasurable`: classification under almost-everywhere
  strong measurability on `(0, 1)` together with the logarithmic representation.

## References

* Eszter Gselmann, *On the modified entropy equation*, arXiv:1307.0655 (2013) (source licensed
  under CC BY 3.0).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Interval Topology

namespace Real

section Definitions

/-- The one-dimensional Shannon information function
`x ↦ x * Real.log x + (1 - x) * Real.log (1 - x)`. -/
noncomputable def shannonInfo1D (x : ℝ) : ℝ :=
  x * Real.log x + (1 - x) * Real.log (1 - x)

/-- Definitional equality for `Real.shannonInfo1D`. -/
theorem shannonInfo1D_def :
    shannonInfo1D = fun x : ℝ ↦ x * Real.log x + (1 - x) * Real.log (1 - x) := rfl

/-- Pointwise evaluation of `Real.shannonInfo1D`. -/
@[simp, grind =]
theorem shannonInfo1D_apply (x : ℝ) :
    shannonInfo1D x = x * Real.log x + (1 - x) * Real.log (1 - x) := rfl

/-- Reflection symmetry `Real.shannonInfo1D (1 - x) = Real.shannonInfo1D x`. -/
theorem shannonInfo1D_symm (x : ℝ) : shannonInfo1D (1 - x) = shannonInfo1D x := by
  simp only [shannonInfo1D_apply, sub_sub_cancel]
  ring

/-- Value of `Real.shannonInfo1D` at `1 / 2`. -/
theorem shannonInfo1D_half : shannonInfo1D (1 / 2) = -Real.log 2 := by
  simp only [shannonInfo1D_apply]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, one_div, Real.log_inv]
  ring

/-- `Real.shannonInfo1D` satisfies the fundamental equation of information on `0 < x`, `0 < y`,
`x + y < 1`. -/
theorem shannonInfo1D_feim {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1) :
    shannonInfo1D x + (1 - x) * shannonInfo1D (y / (1 - x)) =
      shannonInfo1D y + (1 - y) * shannonInfo1D (x / (1 - y)) := by
  have hx1 : 0 < 1 - x := by linarith
  have hy1 : 0 < 1 - y := by linarith
  have hxy1 : 0 < 1 - x - y := by linarith
  have h1mx : 1 - y / (1 - x) = (1 - x - y) / (1 - x) := by
    field_simp [hx1.ne']
  have h1my : 1 - x / (1 - y) = (1 - x - y) / (1 - y) := by
    field_simp [hy1.ne']
    ring
  simp only [shannonInfo1D_apply, h1mx, h1my]
  rw [Real.log_div hy.ne' hx1.ne', Real.log_div hxy1.ne' hx1.ne',
    Real.log_div hx.ne' hy1.ne', Real.log_div hxy1.ne' hy1.ne']
  field_simp [hx1.ne', hy1.ne']
  ring

/-- A function `h : ℝ → ℝ` is a **symmetric 1D information function** if `h x = h (1 - x)` on
`Set.Ioo (0 : ℝ) 1` and `h` satisfies the fundamental equation of information
`h x + (1 - x) * h (y / (1 - x)) = h y + (1 - y) * h (x / (1 - y))` whenever `0 < x`, `0 < y`,
and `x + y < 1`. -/
def IsSymmInfoFun1D (h : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo (0 : ℝ) 1, h x = h (1 - x)) ∧
    ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x + y < 1 →
      h x + (1 - x) * h (y / (1 - x)) = h y + (1 - y) * h (x / (1 - y))

/-- Definitional equality for `Real.IsSymmInfoFun1D`. -/
theorem isSymmInfoFun1D_def (h : ℝ → ℝ) :
    IsSymmInfoFun1D h =
      ((∀ x ∈ Ioo (0 : ℝ) 1, h x = h (1 - x)) ∧
        ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x + y < 1 →
          h x + (1 - x) * h (y / (1 - x)) = h y + (1 - y) * h (x / (1 - y))) :=
  rfl

/-- Characterization of `Real.IsSymmInfoFun1D`. -/
@[simp, grind =]
theorem isSymmInfoFun1D_iff {h : ℝ → ℝ} :
    IsSymmInfoFun1D h ↔
      (∀ x ∈ Ioo (0 : ℝ) 1, h x = h (1 - x)) ∧
        ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x + y < 1 →
          h x + (1 - x) * h (y / (1 - x)) = h y + (1 - y) * h (x / (1 - y)) :=
  Iff.rfl

/-- Congruence for `Real.IsSymmInfoFun1D` under pointwise equality on `Set.Ioo (0 : ℝ) 1`. -/
theorem isSymmInfoFun1D_congr {h₁ h₂ : ℝ → ℝ} (heq : ∀ x ∈ Ioo (0 : ℝ) 1, h₁ x = h₂ x) :
    IsSymmInfoFun1D h₁ ↔ IsSymmInfoFun1D h₂ := by
  have hstep : ∀ {f g : ℝ → ℝ}, (∀ x ∈ Ioo (0 : ℝ) 1, f x = g x) →
      IsSymmInfoFun1D f → IsSymmInfoFun1D g := by
    intro f g hfg hf
    refine ⟨fun x hx ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
    · have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
      rw [← hfg x hx, ← hfg (1 - x) h1x]
      exact hf.1 x hx
    · have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, by linarith⟩
      have hy1 : y ∈ Ioo (0 : ℝ) 1 := ⟨hy, by linarith⟩
      have hyx : y / (1 - x) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos hy (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      have hxy' : x / (1 - y) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
      rw [← hfg x hx1, ← hfg (y / (1 - x)) hyx, ← hfg y hy1, ← hfg (x / (1 - y)) hxy']
      exact hf.2 hx hy hxy
  exact ⟨hstep heq, hstep fun x hx ↦ (heq x hx).symm⟩

/-- Positive witness: every scalar multiple of `Real.shannonInfo1D` satisfies
`Real.IsSymmInfoFun1D`. -/
theorem isSymmInfoFun1D_mul_shannonInfo1D (c : ℝ) :
    IsSymmInfoFun1D (fun x ↦ c * shannonInfo1D x) := by
  refine ⟨fun x _ ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
  · dsimp only
    rw [shannonInfo1D_symm]
  have hfeim := shannonInfo1D_feim hx hy hxy
  linear_combination c * hfeim

/-- Negative witness: the identity function does not satisfy `Real.IsSymmInfoFun1D`. -/
theorem not_isSymmInfoFun1D_id : ¬ IsSymmInfoFun1D id := by
  intro h
  have heq := h.1 (1 / 4) ⟨by norm_num, by norm_num⟩
  simp only [id_eq] at heq
  norm_num at heq

private lemma isSymmInfoFun1D_sub {h₁ h₂ : ℝ → ℝ}
    (h1 : IsSymmInfoFun1D h₁) (h2 : IsSymmInfoFun1D h₂) :
    IsSymmInfoFun1D (fun x ↦ h₁ x - h₂ x) := by
  refine ⟨fun x hx ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
  · dsimp only
    rw [h1.1 x hx, h2.1 x hx]
  · dsimp only
    have e1 := h1.2 hx hy hxy
    have e2 := h2.2 hx hy hxy
    linear_combination e1 - e2

end Definitions

section IntervalIntegrable

private lemma intervalIntegrable_Ioo {h : ℝ → ℝ}
    (hint : ∀ ⦃a b : ℝ⦄, 0 < a → a < b → b < 1 → IntervalIntegrable h volume a b)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable h volume a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hint ha.1 hab hb.2
  · exact IntervalIntegrable.refl
  · exact (hint hb.1 hba ha.2).symm

private lemma intervalIntegrable_div_cube {h : ℝ → ℝ}
    (hint : ∀ ⦃a b : ℝ⦄, 0 < a → a < b → b < 1 → IntervalIntegrable h volume a b)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fun u ↦ h u / u ^ 3) volume a b := by
  have hcont : ContinuousOn (fun u : ℝ ↦ (u ^ 3)⁻¹) [[a, b]] :=
    continuousOn_inv₀.comp (continuous_pow 3).continuousOn fun u hu ↦
      pow_ne_zero 3 (lt_of_lt_of_le (lt_min ha.1 hb.1) hu.1).ne'
  simpa only [div_eq_mul_inv, mul_comm] using
    (intervalIntegrable_Ioo hint ha hb).continuousOn_mul hcont

private lemma aux_maps_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (1 - x) / 4 ∈ Ioo (0 : ℝ) 1 ∧ (1 - x) / 2 ∈ Ioo (0 : ℝ) 1 ∧
      4 * x / (3 + x) ∈ Ioo (0 : ℝ) 1 ∧ 2 * x / (1 + x) ∈ Ioo (0 : ℝ) 1 := by
  rcases hx with ⟨hx0, hx1⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩⟩

private lemma hasDerivAt_const_div_one_sub {a t : ℝ} (ht : 1 - t ≠ 0) :
    HasDerivAt (fun s ↦ a / (1 - s)) (a / (1 - t) ^ 2) t := by
  have hd := (hasDerivAt_const t a).fun_div ((hasDerivAt_id' t).const_sub 1) ht
  convert hd using 1
  ring

private lemma integral_formula_of_isSymmInfoFun1D {h : ℝ → ℝ} (hh : IsSymmInfoFun1D h)
    (hint : ∀ ⦃a b : ℝ⦄, 0 < a → a < b → b < 1 → IntervalIntegrable h volume a b)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let F : ℝ → ℝ := fun t ↦ ∫ s in (1 / 2 : ℝ)..t, h s
    let G : ℝ → ℝ := fun t ↦ ∫ u in (1 / 2 : ℝ)..t, h u / u ^ 3
    let K₀ : ℝ := ∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), h s
    h x = (4 / (1 - x)) * (F ((1 - x) / 2) - F ((1 - x) / 4) +
      x ^ 2 * (G (2 * x / (1 + x)) - G (4 * x / (3 + x))) - (1 - x) ^ 2 * K₀) := by
  intro F G K₀
  rcases hx with ⟨hx0, hx1⟩
  have h1x : 0 < 1 - x := by linarith
  let a : ℝ := (1 - x) / 4
  let b : ℝ := (1 - x) / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have ha0 : 0 < a := by dsimp [a]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have ha_mem : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, hab.trans hb1⟩
  have hb_mem : b ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hab, hb1⟩
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h14 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have heqOn : EqOn (fun y ↦ h x + (1 - x) * h (y / (1 - x)))
      (fun y ↦ h y + (1 - y) * h (x / (1 - y))) (uIcc a b) := by
    intro y hy
    rw [uIcc_of_le hab.le] at hy
    exact hh.2 hx0 (ha0.trans_le hy.1) (by dsimp [b] at hy; linarith [hy.2])
  have h_int_eq := intervalIntegral.integral_congr (μ := volume) heqOn
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ h x) volume a b := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun y ↦ (1 - x) * h (y / (1 - x))) volume a b := by
    have hcomp : IntervalIntegrable (fun y ↦ h (y * (1 - x)⁻¹)) volume a b := by
      have hsub := (intervalIntegrable_Ioo hint h14 h12).comp_mul_right (c := (1 - x)⁻¹)
      have h_mul : (1 / 4 : ℝ) / (1 - x)⁻¹ = a := by dsimp [a]; field_simp [h1x.ne']
      have h_mul2 : (1 / 2 : ℝ) / (1 - x)⁻¹ = b := by dsimp [b]; field_simp [h1x.ne']
      rwa [h_mul, h_mul2] at hsub
    simpa only [div_eq_mul_inv] using hcomp.const_mul (1 - x)
  have hi3 : IntervalIntegrable h volume a b := intervalIntegrable_Ioo hint ha_mem hb_mem
  let u₁ : ℝ := 4 * x / (3 + x)
  let u₂ : ℝ := 2 * x / (1 + x)
  have hu₁_pos : 0 < u₁ := div_pos (by linarith) (by linarith)
  have hu₁₂ : u₁ < u₂ := by
    dsimp [u₁, u₂]; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hu₂_lt : u₂ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hu₁_mem : u₁ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁_pos, hu₁₂.trans hu₂_lt⟩
  have hu₂_mem : u₂ ∈ Ioo (0 : ℝ) 1 := ⟨hu₁_pos.trans hu₁₂, hu₂_lt⟩
  let φ : ℝ → ℝ := fun u ↦ 1 - x / u
  let φ' : ℝ → ℝ := fun u ↦ x / u ^ 2
  have hφ_cont : ContinuousOn φ [[u₁, u₂]] :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id fun u hu ↦
      (lt_of_lt_of_le (lt_min hu₁_pos (hu₁_pos.trans hu₁₂)) hu.1).ne')
  have hφ_deriv : ∀ u ∈ Ioo (min u₁ u₂) (max u₁ u₂), HasDerivAt φ (φ' u) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (lt_min hu₁_pos (hu₁_pos.trans hu₁₂)) hu.1.le
    have hd := ((hasDerivAt_const u x).fun_div (hasDerivAt_id' u) hu_pos.ne').const_sub 1
    convert hd using 1
    simp only [φ', zero_mul, mul_one, zero_sub, neg_div]
    ring
  have hφ'_nn : ∀ u ∈ Ioo (min u₁ u₂) (max u₁ u₂), 0 ≤ φ' u := fun u _ ↦ by
    dsimp [φ']; positivity
  have hφu₁ : φ u₁ = a := by dsimp [φ, u₁, a]; field_simp [hx0.ne']; ring
  have hφu₂ : φ u₂ = b := by dsimp [φ, u₂, b]; field_simp [hx0.ne']; ring
  let g : ℝ → ℝ := fun y ↦ (1 - y) * h (x / (1 - y))
  have hcomp_eq : ∀ u ∈ [[u₁, u₂]], (g ∘ φ) u * φ' u = x ^ 2 * (h u / u ^ 3) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (lt_min hu₁_pos (hu₁_pos.trans hu₁₂)) hu.1
    dsimp [g, φ, φ']
    rw [show 1 - (1 - x / u) = x / u by ring,
      show x / (x / u) = u by field_simp [hx0.ne', hu_pos.ne'] ]
    field_simp [hu_pos.ne']
  have hi4 : IntervalIntegrable g volume a b := by
    have hi4_u : IntervalIntegrable (fun u ↦ (g ∘ φ) u * φ' u) volume u₁ u₂ :=
      ((intervalIntegrable_div_cube hint hu₁_mem hu₂_mem).const_mul (x ^ 2)).congr
        fun u hu ↦ (hcomp_eq u (Ioc_subset_Icc_self hu)).symm
    rw [← hφu₁, ← hφu₂]
    exact (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg hφ_cont hφ_deriv
      hφ'_nn).mp hi4_u
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hi3 hi4] at h_int_eq
  have hint1 : (∫ _ in a..b, h x) = ((1 - x) / 4) * h x := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [a, b]; ring
  have hint2 : (∫ y in a..b, (1 - x) * h (y / (1 - x))) = (1 - x) ^ 2 * K₀ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div h h1x.ne',
      smul_eq_mul, show a / (1 - x) = 1 / 4 by dsimp [a]; field_simp [h1x.ne'],
      show b / (1 - x) = 1 / 2 by dsimp [b]; field_simp [h1x.ne'] ]
    dsimp [K₀]; ring
  have hint3 : (∫ y in a..b, h y) = F ((1 - x) / 2) - F ((1 - x) / 4) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_Ioo hint h12 ha_mem) (intervalIntegrable_Ioo hint ha_mem hb_mem)
    dsimp [F, a, b] at hadj ⊢; linarith
  have hint4 : (∫ y in a..b, g y) = x ^ 2 * (G u₂ - G u₁) := by
    have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
      hφ_cont hφ_deriv hφ'_nn
    rw [hφu₁, hφu₂] at hcov
    rw [← hcov, intervalIntegral.integral_congr hcomp_eq, intervalIntegral.integral_const_mul]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_div_cube hint h12 hu₁_mem)
      (intervalIntegrable_div_cube hint hu₁_mem hu₂_mem)
    rw [show (∫ u in u₁..u₂, h u / u ^ 3) = G u₂ - G u₁ by dsimp only [G]; linarith]
  rw [hint1, hint2, hint3, hint4] at h_int_eq
  have h41x : ((1 - x) / 4) * h x = F ((1 - x) / 2) - F ((1 - x) / 4) +
      x ^ 2 * (G (2 * x / (1 + x)) - G (4 * x / (3 + x))) - (1 - x) ^ 2 * K₀ := by
    dsimp [u₁, u₂] at h_int_eq; linarith
  calc h x = (4 / (1 - x)) * (((1 - x) / 4) * h x) := by field_simp [h1x.ne']
    _ = _ := by rw [h41x]

private lemma contDiffOn_formula {F G : ℝ → ℝ} {K₀ : ℝ} {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n F (Ioo (0 : ℝ) 1)) (hG : ContDiffOn ℝ n G (Ioo (0 : ℝ) 1)) :
    ContDiffOn ℝ n (fun x ↦ (4 / (1 - x)) * (F ((1 - x) / 2) - F ((1 - x) / 4) +
      x ^ 2 * (G (2 * x / (1 + x)) - G (4 * x / (3 + x))) - (1 - x) ^ 2 * K₀))
      (Ioo (0 : ℝ) 1) := by
  let S : Set ℝ := Ioo (0 : ℝ) 1
  have h1mx : ContDiffOn ℝ n (fun x : ℝ ↦ 1 - x) S := contDiffOn_const.sub contDiffOn_id
  have h4div : ContDiffOn ℝ n (fun x : ℝ ↦ 4 / (1 - x)) S :=
    contDiffOn_const.div h1mx fun x hx ↦ sub_ne_zero.mpr hx.2.ne'
  have hF1 := hF.comp (h1mx.div_const 2) fun _ hx ↦ (aux_maps_mem_Ioo hx).2.1
  have hF2 := hF.comp (h1mx.div_const 4) fun _ hx ↦ (aux_maps_mem_Ioo hx).1
  have hG1 := hG.comp ((contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
    fun x hx ↦ by dsimp; linarith [hx.1]) fun _ hx ↦ (aux_maps_mem_Ioo hx).2.2.2
  have hG2 := hG.comp ((contDiffOn_const.mul contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
    fun x hx ↦ by dsimp; linarith [hx.1]) fun _ hx ↦ (aux_maps_mem_Ioo hx).2.2.1
  exact h4div.mul (((hF1.sub hF2).add ((contDiffOn_id.pow 2).mul (hG1.sub hG2))).sub
    ((h1mx.pow 2).mul contDiffOn_const))

private lemma continuousOn_primitive_Ioo {f : ℝ → ℝ}
    (hf : ∀ ⦃a b : ℝ⦄, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 →
      IntervalIntegrable f volume a b) :
    ContinuousOn (fun t ↦ ∫ s in (1 / 2 : ℝ)..t, f s) (Ioo (0 : ℝ) 1) := by
  intro t ht
  have ht1 : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht2 : (t + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmem : Icc (t / 2) ((t + 1) / 2) ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have h12 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hbase : ContinuousWithinAt (fun u ↦ ∫ s in t..u, f s) (Icc (t / 2) ((t + 1) / 2)) t := by
    refine intervalIntegral.continuousWithinAt_primitive (measure_singleton t) ?_
    rw [min_eq_right (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
    exact hf ht1 ht2
  have hcw : ContinuousWithinAt (fun u ↦ ∫ s in (1 / 2 : ℝ)..u, f s)
      (Icc (t / 2) ((t + 1) / 2)) t := by
    refine ((continuousWithinAt_const (b := ∫ s in (1 / 2 : ℝ)..t, f s)
      (s := Icc (t / 2) ((t + 1) / 2)) (x := t)).add hbase).congr (fun u hu ↦ ?_) (by simp)
    have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ht1.1 hu.1, lt_of_le_of_lt hu.2 ht2.2⟩
    exact (intervalIntegral.integral_add_adjacent_intervals (hf h12 ht) (hf ht hu_mem)).symm
  exact (hcw.continuousAt hmem).continuousWithinAt

private lemma contDiffOn_two_of_intervalIntegrable {h : ℝ → ℝ} (hh : IsSymmInfoFun1D h)
    (hint : ∀ ⦃a b : ℝ⦄, 0 < a → a < b → b < 1 → IntervalIntegrable h volume a b) :
    ContDiffOn ℝ 2 h (Ioo (0 : ℝ) 1) := by
  let S : Set ℝ := Ioo (0 : ℝ) 1
  let F : ℝ → ℝ := fun t ↦ ∫ s in (1 / 2 : ℝ)..t, h s
  let G : ℝ → ℝ := fun t ↦ ∫ u in (1 / 2 : ℝ)..t, h u / u ^ 3
  let K₀ : ℝ := ∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), h s
  let φ : ℝ → ℝ := fun x ↦ (4 / (1 - x)) * (F ((1 - x) / 2) - F ((1 - x) / 4) +
    x ^ 2 * (G (2 * x / (1 + x)) - G (4 * x / (3 + x))) - (1 - x) ^ 2 * K₀)
  have h_eq : EqOn h φ S := fun _ hx ↦ integral_formula_of_isSymmInfoFun1D hh hint hx
  have hF0 : ContDiffOn ℝ 0 F S := contDiffOn_zero.mpr <|
    continuousOn_primitive_Ioo fun _ _ ha hb ↦ intervalIntegrable_Ioo hint ha hb
  have hG0 : ContDiffOn ℝ 0 G S := contDiffOn_zero.mpr <|
    continuousOn_primitive_Ioo fun _ _ ha hb ↦ intervalIntegrable_div_cube hint ha hb
  have hC0 : ContDiffOn ℝ 0 h S := (contDiffOn_formula hF0 hG0).congr fun _ hx ↦ h_eq hx
  have hcont_h : ContinuousOn h S := contDiffOn_zero.mp hC0
  have h12 : (1 / 2 : ℝ) ∈ S := ⟨by norm_num, by norm_num⟩
  have hF_hasDeriv : ∀ t ∈ S, HasDerivAt F (h t) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_Ioo hint h12 ht)
      (hcont_h.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hcont_h.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hG_cont_int : ContinuousOn (fun u ↦ h u / u ^ 3) S :=
    hcont_h.div (continuousOn_id.pow 3) fun u hu ↦ pow_ne_zero 3 hu.1.ne'
  have hG_hasDeriv : ∀ t ∈ S, HasDerivAt G (h t / t ^ 3) t := fun t ht ↦
    intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_div_cube hint h12 ht)
      (hG_cont_int.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hG_cont_int.continuousAt (isOpen_Ioo.mem_nhds ht))
  have hstep : ∀ m : ℕ, ContDiffOn ℝ m h S → ContDiffOn ℝ (m + 1 : ℕ) h S := by
    intro m hm
    have hFm : ContDiffOn ℝ (m + 1 : ℕ) F S := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      exact ⟨fun t ht ↦ (hF_hasDeriv t ht).differentiableAt.differentiableWithinAt,
        by simp, hm.congr fun t ht ↦ (hF_hasDeriv t ht).deriv⟩
    have hGm : ContDiffOn ℝ (m + 1 : ℕ) G S := by
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun t ht ↦ (hG_hasDeriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (hm.div (contDiffOn_id.pow 3) fun u hu ↦ pow_ne_zero 3 hu.1.ne').congr
        fun t ht ↦ (hG_hasDeriv t ht).deriv
    exact (contDiffOn_formula hFm hGm).congr fun _ hx ↦ h_eq hx
  exact hstep 1 (hstep 0 hC0)

private lemma deriv_deriv_eq_of_isSymmInfoFun1D {h : ℝ → ℝ} (hh : IsSymmInfoFun1D h)
    (hC2 : ContDiffOn ℝ 2 h (Ioo (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv h) t = (deriv (deriv h) (1 / 2) / 4) / (t * (1 - t)) := by
  let S : Set ℝ := Ioo (0 : ℝ) 1
  have hdiff : ∀ z ∈ S, HasDerivAt h (deriv h z) z := fun z hz ↦
    ((hC2.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hz)).hasDerivAt
  have hC1d : ContDiffOn ℝ 1 (deriv h) S := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hC2
    exact hC2.2.2
  have hdiff' : ∀ z ∈ S, HasDerivAt (deriv h) (deriv (deriv h) z) z := fun z hz ↦
    ((hC1d.differentiableOn (by norm_num)).differentiableAt (isOpen_Ioo.mem_nhds hz)).hasDerivAt
  have hfirst : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x + y < 1 →
      deriv h x - h (y / (1 - x)) + (y / (1 - x)) * deriv h (y / (1 - x)) =
        deriv h (x / (1 - y)) := by
    intro x y hx hy hxy
    have hx1 : 0 < 1 - x := by linarith
    have hy1 : 0 < 1 - y := by linarith
    have hyxS : y / (1 - x) ∈ S := ⟨div_pos hy hx1, (div_lt_one hx1).mpr (by linarith)⟩
    have hxyS : x / (1 - y) ∈ S := ⟨div_pos hx hy1, (div_lt_one hy1).mpr (by linarith)⟩
    have hL_comp : HasDerivAt (fun s ↦ h (y / (1 - s)))
        (deriv h (y / (1 - x)) * (y / (1 - x) ^ 2)) x :=
      (hdiff _ hyxS).comp x (hasDerivAt_const_div_one_sub hx1.ne')
    have hL_prod : HasDerivAt (fun s ↦ (1 - s) * h (y / (1 - s)))
        ((-1) * h (y / (1 - x)) + (1 - x) * (deriv h (y / (1 - x)) * (y / (1 - x) ^ 2))) x := by
      simpa using ((hasDerivAt_id' x).const_sub 1).fun_mul hL_comp
    have hL := (hdiff x ⟨hx, by linarith⟩).fun_add hL_prod
    have hR_q : HasDerivAt (fun s ↦ s / (1 - y)) (1 / (1 - y)) x := by
      simpa only [one_mul] using (hasDerivAt_id' x).div_const (1 - y)
    have hR : HasDerivAt (fun s ↦ h y + (1 - y) * h (s / (1 - y)))
        ((1 - y) * (deriv h (x / (1 - y)) * (1 / (1 - y)))) x := by
      simpa only [zero_add, Function.comp_def] using
        (hasDerivAt_const x (h y)).fun_add (((hdiff _ hxyS).comp x hR_q).const_mul (1 - y))
    have hev : (fun s ↦ h y + (1 - y) * h (s / (1 - y))) =ᶠ[𝓝 x]
        fun s ↦ h s + (1 - s) * h (y / (1 - s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨hx, by linarith⟩ : x ∈ Ioo 0 (1 - y))] with s hs
      exact (hh.2 hs.1 hy (by linarith [hs.2])).symm
    have heq := (hL.congr_of_eventuallyEq hev).unique hR
    field_simp [hx1.ne', hy1.ne'] at heq ⊢
    linarith
  have hsecond : ∀ ⦃x y : ℝ⦄, 0 < x → 0 < y → x + y < 1 →
      (y / (1 - x) ^ 2) * deriv (deriv h) (y / (1 - x)) =
        (x / (1 - y) ^ 2) * deriv (deriv h) (x / (1 - y)) := by
    intro x y hx hy hxy
    have hx1 : 0 < 1 - x := by linarith
    have hy1 : 0 < 1 - y := by linarith
    have hyxS : y / (1 - x) ∈ S := ⟨div_pos hy hx1, (div_lt_one hx1).mpr (by linarith)⟩
    have hxyS : x / (1 - y) ∈ S := ⟨div_pos hx hy1, (div_lt_one hy1).mpr (by linarith)⟩
    have hq1 : HasDerivAt (fun s ↦ s / (1 - x)) (1 / (1 - x)) y := by
      simpa only [one_mul] using (hasDerivAt_id' y).div_const (1 - x)
    have hh1 := (hdiff _ hyxS).comp y hq1
    have hd1 : HasDerivAt (fun s ↦ deriv h (s / (1 - x)))
        (deriv (deriv h) (y / (1 - x)) * (1 / (1 - x))) y := by
      simpa only [Function.comp_def] using (hdiff' _ hyxS).comp y hq1
    have hL := ((hasDerivAt_const y (deriv h x)).fun_sub hh1).fun_add (hq1.fun_mul hd1)
    have hR : HasDerivAt (fun s ↦ deriv h (x / (1 - s)))
        (deriv (deriv h) (x / (1 - y)) * (x / (1 - y) ^ 2)) y := by
      simpa only [Function.comp_def] using
        (hdiff' _ hxyS).comp y (hasDerivAt_const_div_one_sub hy1.ne')
    have hev : (fun s ↦ deriv h (x / (1 - s))) =ᶠ[𝓝 y]
        fun s ↦ deriv h x - h (s / (1 - x)) + (s / (1 - x)) * deriv h (s / (1 - x)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨hy, by linarith⟩ : y ∈ Ioo 0 (1 - x))] with s hs
      exact (hfirst hx hs.1 (by linarith [hs.2])).symm
    have heq := (hL.congr_of_eventuallyEq hev).unique hR
    field_simp [hx1.ne', hy1.ne'] at heq ⊢
    linarith
  have ht0 := ht.1; have ht1 := ht.2; have h2t : 0 < 2 - t := by linarith
  let x : ℝ := t / (2 - t); let y : ℝ := (1 - t) / (2 - t)
  have h2 := hsecond (div_pos ht0 h2t) (div_pos (by linarith) h2t)
    (show t / (2 - t) + (1 - t) / (2 - t) < 1 by rw [← add_div, div_lt_one h2t]; linarith)
  have h1mx : 1 - x = 2 * (1 - t) / (2 - t) := by dsimp [x]; field_simp [h2t.ne']; ring
  have h1my : 1 - y = 1 / (2 - t) := by dsimp [y]; field_simp [h2t.ne']; ring
  rw [show y / (1 - x) = 1 / 2 by rw [h1mx]; dsimp [y]; field_simp [h2t.ne', (sub_pos.mpr ht1).ne'],
    show x / (1 - y) = t by rw [h1my]; dsimp [x]; field_simp [h2t.ne'],
    show y / (1 - x) ^ 2 = (2 - t) / (4 * (1 - t)) by
      rw [h1mx]; dsimp [y]; field_simp [h2t.ne', (sub_pos.mpr ht1).ne']; norm_num,
    show x / (1 - y) ^ 2 = t * (2 - t) by rw [h1my]; dsimp [x]; field_simp [h2t.ne'] ] at h2
  have h2_mul := congrArg (· * (4 * (1 - t) * t)) h2
  field_simp [h2t.ne', ht0.ne', (sub_pos.mpr ht1).ne'] at h2_mul
  rw [eq_div_iff (mul_ne_zero ht0.ne' (sub_pos.mpr ht1).ne')]
  linarith

private lemma hasDerivAt_shannonInfo1D_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt shannonInfo1D (Real.log t - Real.log (1 - t)) t ∧
      HasDerivAt (fun s ↦ Real.log s - Real.log (1 - s)) (1 / (t * (1 - t))) t := by
  have ht0 := ht.1.ne'; have h1t0 := (sub_pos.mpr ht.2).ne'
  have hd1 : HasDerivAt (fun s ↦ s * Real.log s) (Real.log t + 1) t := by
    convert (hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht0) using 1; field_simp [ht0]
  have h1t_d : HasDerivAt (fun s ↦ 1 - s) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_id' t).const_sub 1
  have hlog1t : HasDerivAt (fun s ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
    simpa only [Function.comp_def, mul_neg, mul_one, neg_div, one_div] using
      (Real.hasDerivAt_log h1t0).comp t h1t_d
  have hd2 : HasDerivAt (fun s ↦ (1 - s) * Real.log (1 - s)) (-Real.log (1 - t) - 1) t := by
    convert h1t_d.fun_mul hlog1t using 1; field_simp [h1t0]; ring
  refine ⟨?_, ?_⟩
  · have hsum : HasDerivAt (fun s ↦ s * Real.log s + (1 - s) * Real.log (1 - s))
        ((Real.log t + 1) + (-Real.log (1 - t) - 1)) t := hd1.fun_add hd2
    rw [show (fun s ↦ s * Real.log s + (1 - s) * Real.log (1 - s)) = shannonInfo1D from
      funext fun s ↦ (shannonInfo1D_apply s).symm] at hsum
    convert hsum using 1; ring
  · convert (Real.hasDerivAt_log ht0).fun_sub hlog1t using 1; field_simp [ht0, h1t0]; ring

/-- **Interval-integrable classification**: if `h` is a symmetric 1D information function and
interval integrable on every closed subinterval `[a, b] ⊆ (0, 1)`, then `h x = c * shannonInfo1D x`
on `Set.Ioo (0 : ℝ) 1` for some `c : ℝ`. -/
theorem eq_mul_shannonInfo1D_of_intervalIntegrable {h : ℝ → ℝ} (hh : IsSymmInfoFun1D h)
    (hint : ∀ ⦃a b : ℝ⦄, 0 < a → a < b → b < 1 → IntervalIntegrable h volume a b) :
    ∃ c : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, h x = c * shannonInfo1D x := by
  have hC2 := contDiffOn_two_of_intervalIntegrable hh hint
  let C : ℝ := deriv (deriv h) (1 / 2) / 4
  let D : ℝ → ℝ := fun t ↦ h t - C * shannonInfo1D t
  let S : Set ℝ := Ioo (0 : ℝ) 1
  have hC2d : ContDiffOn ℝ 1 (deriv h) S := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hC2
    exact hC2.2.2
  have hD_deriv : ∀ t ∈ S, HasDerivAt D (deriv h t - C * (Real.log t - Real.log (1 - t))) t :=
    fun t ht ↦ ((hC2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt.fun_sub ((hasDerivAt_shannonInfo1D_Ioo ht).1.const_mul C)
  have hD'_eq : ∀ t ∈ S, deriv D t = deriv h t - C * (Real.log t - Real.log (1 - t)) :=
    fun t ht ↦ (hD_deriv t ht).deriv
  have hD'_hasDeriv : ∀ t ∈ S, HasDerivAt (deriv D) 0 t := by
    intro t ht
    have hsub := ((hC2d.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds ht)).hasDerivAt.fun_sub ((hasDerivAt_shannonInfo1D_Ioo ht).2.const_mul C)
    rw [show deriv (deriv h) t - C * (1 / (t * (1 - t))) = 0 by
      rw [deriv_deriv_eq_of_isSymmInfoFun1D hh hC2 ht]; dsimp [C]; ring] at hsub
    exact hsub.congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hD'_eq s hs)
  obtain ⟨A, hA⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hD'_hasDeriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hD'_hasDeriv t ht).deriv)
  have hDA_hasDeriv : ∀ t ∈ S, HasDerivAt (fun s ↦ D s - A * s) 0 t := by
    intro t ht
    have h1 := hD_deriv t ht
    rw [← hD'_eq t ht, hA t ht] at h1
    simpa only [sub_self, mul_one] using h1.fun_sub ((hasDerivAt_id' t).const_mul A)
  obtain ⟨B, hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hDA_hasDeriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hDA_hasDeriv t ht).deriv)
  have hD_lin : ∀ t ∈ S, D t = A * t + B := fun t ht ↦ by linarith [hB t ht]
  have hD_symm : IsSymmInfoFun1D D := isSymmInfoFun1D_sub hh (isSymmInfoFun1D_mul_shannonInfo1D C)
  have hA0 : A = 0 := by
    have hs := hD_symm.1 (1 / 4) ⟨by norm_num, by norm_num⟩
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, hD_lin _ ⟨by norm_num, by norm_num⟩,
      hD_lin _ ⟨by norm_num, by norm_num⟩] at hs
    linarith
  have hB0 : B = 0 := by
    have hfe := hD_symm.2 (x := 1 / 4) (y := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rw [show (1 / 2 : ℝ) / (1 - 1 / 4) = 2 / 3 by norm_num,
      show (1 / 4 : ℝ) / (1 - 1 / 2) = 1 / 2 by norm_num,
      hD_lin _ ⟨by norm_num, by norm_num⟩, hD_lin _ ⟨by norm_num, by norm_num⟩,
      hD_lin _ ⟨by norm_num, by norm_num⟩, hA0] at hfe
    linarith
  refine ⟨C, fun x hx ↦ ?_⟩
  have hDx : D x = 0 := by rw [hD_lin x hx, hA0, hB0]; ring
  dsimp only [D] at hDx; linarith

/-- **Continuous classification**: if `h` is a symmetric 1D information function and continuous on
`Set.Ioo (0 : ℝ) 1`, then `h x = c * shannonInfo1D x` on `Set.Ioo (0 : ℝ) 1` for some `c : ℝ`. -/
theorem eq_mul_shannonInfo1D_of_continuousOn {h : ℝ → ℝ} (hh : IsSymmInfoFun1D h)
    (hc : ContinuousOn h (Ioo (0 : ℝ) 1)) :
    ∃ c : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, h x = c * shannonInfo1D x :=
  eq_mul_shannonInfo1D_of_intervalIntegrable hh fun _ _ ha hab hb ↦
    (hc.mono (Icc_subset_Ioo ha hb)).intervalIntegrable_of_Icc hab.le

end IntervalIntegrable

section BoundedAndContinuousAt

private lemma four_term_identity_of_log {h l : ℝ → ℝ}
    (hl : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a * b) = l a + l b)
    (hrep : ∀ x ∈ Ioo (0 : ℝ) 1, h x = x * l x + (1 - x) * l (1 - x))
    {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    h t + t * h x = h (t * x) + (1 - t * x) * h (t * (1 - x) / (1 - t * x)) := by
  have hl1 : l 1 = 0 := by
    have h11 := hl zero_lt_one zero_lt_one
    rw [mul_one] at h11
    linarith
  have hl_div : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a / b) = l a - l b := by
    intro a b ha hb
    have hm := hl (div_pos ha hb) hb
    rw [div_mul_cancel₀ a hb.ne'] at hm
    linarith
  have htx0 : 0 < t * x := mul_pos ht.1 hx.1
  have htx1 : t * x < 1 := (mul_lt_mul_of_pos_left hx.2 ht.1).trans (by linarith [ht.2])
  have htx : t * x ∈ Ioo (0 : ℝ) 1 := ⟨htx0, htx1⟩
  have h1tx : 0 < 1 - t * x := sub_pos.mpr htx1
  have ht1x : 0 < t * (1 - x) := mul_pos ht.1 (sub_pos.mpr hx.2)
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hw : t * (1 - x) / (1 - t * x) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht1x h1tx, (div_lt_one h1tx).mpr (by nlinarith [ht.2, hx.1])⟩
  have h1mw : 1 - t * (1 - x) / (1 - t * x) = (1 - t) / (1 - t * x) := by
    field_simp [h1tx.ne']; ring
  rw [hrep t ht, hrep x hx, hrep (t * x) htx, hrep (t * (1 - x) / (1 - t * x)) hw, h1mw,
    hl ht.1 hx.1, hl_div ht1x h1tx, hl_div h1t h1tx, hl ht.1 (sub_pos.mpr hx.2)]
  field_simp [h1tx.ne']; ring

private lemma bdd_near_zero_of_bddOn_Ioo {h l : ℝ → ℝ}
    (hl : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a * b) = l a + l b)
    (hrep : ∀ x ∈ Ioo (0 : ℝ) 1, h x = x * l x + (1 - x) * l (1 - x))
    {a b M : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hM : ∀ x ∈ Ioo a b, |h x| ≤ M) :
    ∃ ε₁ K : ℝ, 0 < ε₁ ∧ ε₁ < 1 / 2 ∧ 0 ≤ K ∧ ∀ z ∈ Ioo (0 : ℝ) ε₁, |h z| ≤ K := by
  let a' : ℝ := (3 * a + b) / 4; let b' : ℝ := (a + 3 * b) / 4
  have ha'_lt : a < a' := by dsimp [a']; linarith
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hb'_lt : b' < b := by dsimp [b']; linarith
  have ha'0 : 0 < a' := ha.trans ha'_lt
  have hb'1 : b' < 1 := hb'_lt.trans hb
  let p₀ : ℝ := min ((b - a) / 4) (1 / 2)
  have hp₀ : 0 < p₀ := lt_min (by linarith) (by norm_num)
  have hstep : ∀ ⦃p x : ℝ⦄, p ∈ Ioo (0 : ℝ) p₀ → x ∈ Ioo a' b' →
      |h (p * x) - x * h p| ≤ 2 * M := by
    intro p x hp hx
    have hp1 : p < 1 := hp.2.trans_le ((min_le_right _ _).trans (by norm_num))
    have hx_mem : x ∈ Ioo a b := ⟨ha'_lt.trans hx.1, hx.2.trans hb'_lt⟩
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans hx_mem.1, hx_mem.2.trans hb⟩
    have hpx1 : p * x < 1 := (mul_lt_mul_of_pos_left hx01.2 hp.1).trans (by linarith)
    have h1px : 0 < 1 - p * x := sub_pos.mpr hpx1
    have hq_mem : (1 - x) / (1 - p * x) ∈ Ioo (1 - b) (1 - a) := by
      refine ⟨(lt_div_iff₀ h1px).mpr ?_, (div_lt_iff₀ h1px).mpr ?_⟩
      · have hlt : (1 - x) * (1 - p * x) < 1 - x := by
          nlinarith [mul_pos hp.1 hx01.1, sub_pos.mpr hx01.2]
        exact (mul_lt_mul_of_pos_right (by linarith [hx_mem.2]) h1px).trans hlt
      · have hp_ba : p < (b - a) / 4 := hp.2.trans_le (min_le_left _ _)
        have hpx_lt : p * x < p := mul_lt_of_lt_one_right hp.1 hx01.2
        have hapx : 0 < a * p * x := mul_pos (mul_pos ha hp.1) hx01.1
        have hxa' : (b - a) / 4 < x - a := by dsimp [a'] at hx; linarith [hx.1]
        nlinarith
    have hw_eq : x * (1 - p) / (1 - x * p) = 1 - (1 - x) / (1 - p * x) := by
      have h1xp : 1 - x * p ≠ 0 := by linarith [mul_comm x p]
      field_simp [h1px.ne', h1xp]; ring
    have hw_mem : x * (1 - p) / (1 - x * p) ∈ Ioo a b := by
      rw [hw_eq]; exact ⟨by linarith [hq_mem.2], by linarith [hq_mem.1]⟩
    have hid := four_term_identity_of_log hl hrep hx01 ⟨hp.1, hp1⟩
    have hdiff : h (p * x) - x * h p = h x - (1 - p * x) * h (x * (1 - p) / (1 - x * p)) := by
      rw [mul_comm p x]; linarith
    rw [hdiff]
    calc |h x - (1 - p * x) * h (x * (1 - p) / (1 - x * p))|
        ≤ |h x| + (1 - p * x) * |h (x * (1 - p) / (1 - x * p))| := by
          have := abs_sub (h x) ((1 - p * x) * h (x * (1 - p) / (1 - x * p)))
          rwa [abs_mul, abs_of_pos h1px] at this
      _ ≤ M + 1 * M := add_le_add (hM x hx_mem)
          (mul_le_mul (by linarith [mul_pos hp.1 hx01.1]) (hM _ hw_mem) (abs_nonneg _) zero_le_one)
      _ = 2 * M := by ring
  let p₁ : ℝ := p₀ / 2
  have hp₁0 : 0 < p₁ := by dsimp [p₁]; positivity
  have hp₁_mem : p₁ ∈ Ioo (0 : ℝ) p₀ := ⟨hp₁0, by dsimp [p₁]; linarith⟩
  let K : ℝ := max (|h p₁|) (2 * M / (1 - b'))
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (le_max_left _ _)
  have hK_step : b' * K + 2 * M ≤ K := by
    have hmul := (div_le_iff₀ (sub_pos.mpr hb'1)).mp (le_max_right (|h p₁|) (2 * M / (1 - b')))
    linarith
  have hpow_ind : ∀ n : ℕ, 1 ≤ n → ∀ z : ℝ, p₁ * a' ^ n < z → z < p₁ * b' ^ n →
      |h z| ≤ K := by
    intro n hn; induction n with
    | zero => omega
    | succ n ih =>
      intro z hzl hzu
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hzp : z / p₁ ∈ Ioo a' b' :=
          ⟨(lt_div_iff₀ hp₁0).mpr (by simpa [mul_comm] using hzl),
            (div_lt_iff₀ hp₁0).mpr (by simpa [mul_comm] using hzu)⟩
        have hs := hstep hp₁_mem hzp; rw [mul_div_cancel₀ z hp₁0.ne'] at hs
        have htri := abs_sub_abs_le_abs_sub (h z) ((z / p₁) * h p₁)
        rw [abs_mul, abs_of_pos (div_pos (lt_trans (by positivity) hzl) hp₁0)] at htri
        have hzp_le : (z / p₁) * |h p₁| ≤ b' * K :=
          mul_le_mul hzp.2.le (le_max_left _ _) (abs_nonneg _) (ha'0.trans ha'b').le
        linarith
      · have hA_lt_D : p₁ * a' ^ n < z / a' := (lt_div_iff₀ ha'0).mpr (by
          calc p₁ * a' ^ n * a' = p₁ * a' ^ (n + 1) := by ring
            _ < z := hzl)
        have hC_lt_B : z / b' < p₁ * b' ^ n := (div_lt_iff₀ (ha'0.trans ha'b')).mpr (by
          calc z < p₁ * b' ^ (n + 1) := hzu
            _ = p₁ * b' ^ n * b' := by ring)
        have hA_lt_B := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ha'b' ha'0.le hn_pos.ne') hp₁0
        have hC_lt_D := div_lt_div_of_pos_left (lt_trans (mul_pos hp₁0 (pow_pos ha'0 _)) hzl)
          ha'0 ha'b'
        let L := max (p₁ * a' ^ n) (z / b'); let R := min (p₁ * b' ^ n) (z / a')
        have hLR : L < R := lt_min (max_lt hA_lt_B hC_lt_B) (max_lt hA_lt_D hC_lt_D)
        let w : ℝ := (L + R) / 2
        have hwL : L < w := by dsimp [w]; linarith
        have hwR : w < R := by dsimp [w]; linarith
        have hw_AB : p₁ * a' ^ n < w ∧ w < p₁ * b' ^ n :=
          ⟨(le_max_left _ _).trans_lt hwL, hwR.trans_le (min_le_left _ _)⟩
        have hw_CD : z / b' < w ∧ w < z / a' :=
          ⟨(le_max_right _ _).trans_lt hwL, hwR.trans_le (min_le_right _ _)⟩
        have hw0 : 0 < w := lt_trans (mul_pos hp₁0 (pow_pos ha'0 _)) hw_AB.1
        have hw_p₀ : w < p₀ := hw_AB.2.trans_le ((mul_le_of_le_one_right hp₁0.le
          (pow_le_one₀ (ha'0.trans ha'b').le hb'1.le)).trans hp₁_mem.2.le)
        have hzw_mem : z / w ∈ Ioo a' b' := by
          have hza' := (lt_div_iff₀ ha'0).mp hw_CD.2
          have hzb' := (div_lt_iff₀ (ha'0.trans ha'b')).mp hw_CD.1
          exact ⟨(lt_div_iff₀ hw0).mpr (by linarith), (div_lt_iff₀ hw0).mpr (by linarith)⟩
        have hs := hstep ⟨hw0, hw_p₀⟩ hzw_mem; rw [mul_div_cancel₀ z hw0.ne'] at hs
        have htri := abs_sub_abs_le_abs_sub (h z) ((z / w) * h w)
        rw [abs_mul, abs_of_pos (div_pos (lt_trans (by positivity) hzl) hw0)] at htri
        have hzw_le : (z / w) * |h w| ≤ b' * K :=
          mul_le_mul hzw_mem.2.le (ih hn_pos w hw_AB.1 hw_AB.2) (abs_nonneg _)
            (ha'0.trans ha'b').le
        linarith
  obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one (ha'0.trans ha'b')
    ((div_lt_one (ha'0.trans ha'b')).mpr ha'b')
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra hm0; have hm_zero : m₀ = 0 := by omega
    rw [hm_zero, pow_zero] at hm₀; linarith [hb'1]
  have hm_cov : ∀ m : ℕ, m₀ ≤ m → a' ^ m < b' ^ (m + 1) := by
    intro m hm
    have hpow_lt : (a' / b') ^ m < b' :=
      (pow_le_pow_of_le_one (div_pos ha'0 (ha'0.trans ha'b')).le
        ((div_lt_one (ha'0.trans ha'b')).mpr ha'b').le hm).trans_lt hm₀
    rw [div_pow, div_lt_iff₀ (pow_pos (ha'0.trans ha'b') m)] at hpow_lt
    simpa only [pow_succ'] using hpow_lt
  let ε₁ : ℝ := p₁ * b' ^ m₀
  have hε₁_half : ε₁ < 1 / 2 := by
    have hp₁_half : p₁ ≤ 1 / 4 := by dsimp [p₁, p₀]; linarith [min_le_right ((b - a) / 4) (1 / 2)]
    have hbpow : b' ^ m₀ < 1 := pow_lt_one₀ (ha'0.trans ha'b').le hb'1 (by omega)
    nlinarith
  refine ⟨ε₁, K, mul_pos hp₁0 (pow_pos (ha'0.trans ha'b') m₀), hε₁_half, hK0, fun z hz ↦ ?_⟩
  have hex : ∃ n : ℕ, m₀ ≤ n ∧ p₁ * a' ^ n < z := by
    obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (div_pos hz.1 hp₁0) (ha'b'.trans hb'1)
    refine ⟨max m₀ n₁, le_max_left _ _, ?_⟩
    rw [← lt_div_iff₀' hp₁0]
    exact (pow_le_pow_of_le_one ha'0.le (ha'b'.trans hb'1).le (le_max_right _ _)).trans_lt hn₁
  let n : ℕ := Nat.find hex
  have hn_spec : m₀ ≤ n ∧ p₁ * a' ^ n < z := Nat.find_spec hex
  have hzu : z < p₁ * b' ^ n := by
    rcases eq_or_lt_of_le hn_spec.1 with hm_eq | hm_lt
    · rw [← hm_eq]; exact hz.2
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hk_ge : m₀ ≤ k := by omega
      have hzk : z ≤ p₁ * a' ^ k := by
        by_contra hlt; push Not at hlt
        exact Nat.find_min hex (show k < n by omega) ⟨hk_ge, hlt⟩
      rw [hk]; exact hzk.trans_lt (mul_lt_mul_of_pos_left (hm_cov k hk_ge) hp₁0)
  exact hpow_ind n (hm₀_pos.trans hn_spec.1) z hn_spec.2 hzu

private lemma bdd_Ioo_of_bddOn_Ioo {h l : ℝ → ℝ}
    (hl : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a * b) = l a + l b)
    (hrep : ∀ x ∈ Ioo (0 : ℝ) 1, h x = x * l x + (1 - x) * l (1 - x))
    {a b M : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hM : ∀ x ∈ Ioo a b, |h x| ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Ioo (0 : ℝ) 1, |h x| ≤ K := by
  obtain ⟨ε₁, K₀, hε₁0, hε₁_half, hK₀, hbdd⟩ := bdd_near_zero_of_bddOn_Ioo hl hrep ha hab hb hM
  let t : ℝ := ε₁ / 2
  have ht_mem : t ∈ Ioo (0 : ℝ) ε₁ := ⟨by positivity, by dsimp [t]; linarith⟩
  refine ⟨3 * K₀ / t, by positivity, fun x hx ↦ ?_⟩
  have htx_mem : t * x ∈ Ioo (0 : ℝ) ε₁ :=
    ⟨mul_pos ht_mem.1 hx.1, (mul_lt_mul_of_pos_left hx.2 ht_mem.1).trans (by linarith [ht_mem.2])⟩
  have h1tx : 3 / 4 < 1 - t * x := by
    have htx_q : t * x < 1 / 4 :=
      (mul_lt_mul_of_pos_left hx.2 ht_mem.1).trans (by dsimp [t]; linarith)
    linarith
  have hw_mem : t * (1 - x) / (1 - t * x) ∈ Ioo (0 : ℝ) ε₁ := by
    refine ⟨div_pos (mul_pos ht_mem.1 (sub_pos.mpr hx.2)) (by linarith), (div_lt_iff₀ (by
      linarith)).mpr ?_⟩
    have ht1x : t * (1 - x) < t := mul_lt_of_lt_one_right ht_mem.1 (by linarith [hx.1])
    dsimp [t] at ht1x ⊢; nlinarith
  have hid := four_term_identity_of_log hl hrep ⟨ht_mem.1, ht_mem.2.trans (by linarith)⟩ hx
  have h1tx_pos : 0 < 1 - t * x := by linarith
  have hbound : t * |h x| ≤ 3 * K₀ := by
    rw [← abs_of_pos ht_mem.1, ← abs_mul,
      show t * h x = h (t * x) + (1 - t * x) * h (t * (1 - x) / (1 - t * x)) - h t by linarith]
    have hle1 := abs_sub (h (t * x) + (1 - t * x) * h (t * (1 - x) / (1 - t * x))) (h t)
    have hle2 := abs_add_le (h (t * x)) ((1 - t * x) * h (t * (1 - x) / (1 - t * x)))
    rw [abs_mul, abs_of_pos h1tx_pos] at hle2
    have hm := mul_le_mul (by linarith [mul_pos ht_mem.1 hx.1] : 1 - t * x ≤ 1) (hbdd _ hw_mem)
      (abs_nonneg _) zero_le_one
    linarith [hbdd _ htx_mem, hbdd _ ht_mem]
  exact (le_div_iff₀' ht_mem.1).mpr hbound

private lemma abs_shannonInfo1D_le_two {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    |shannonInfo1D x| ≤ 2 := by
  have hpart : ∀ {u : ℝ}, u ∈ Ioo (0 : ℝ) 1 → |u * Real.log u| ≤ 1 := by
    intro u hu
    have hinv : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu.1)
    rw [Real.log_inv] at hinv
    have hul : -(u * Real.log u) ≤ 1 := by
      calc -(u * Real.log u) = u * (-Real.log u) := by ring
        _ ≤ u * (u⁻¹ - 1) := mul_le_mul_of_nonneg_left hinv hu.1.le
        _ = 1 - u := by field_simp [hu.1.ne']
        _ ≤ 1 := by linarith [hu.1]
    rwa [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hu.1.le (Real.log_neg hu.1 hu.2).le)]
  rw [shannonInfo1D_apply]
  exact (abs_add_le _ _).trans
    (by linarith [hpart hx, hpart ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩])

private lemma square_identity_of_half_zero {H ltilde : ℝ → ℝ}
    (hl : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → ltilde (a * b) = ltilde a + ltilde b)
    (hrep : ∀ x ∈ Ioo (0 : ℝ) 1, H x = x * ltilde x + (1 - x) * ltilde (1 - x))
    (h_half : H (1 / 2) = 0) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    H (x ^ 2) = 2 * x * H x + 2 * (1 - x) * H ((1 + x) / 2) := by
  have hl1 : ltilde 1 = 0 := by
    have h11 := hl zero_lt_one zero_lt_one; rw [mul_one] at h11; linarith
  have hl_half : ltilde (1 / 2) = 0 := by
    have hh := hrep (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [h_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hh; linarith
  have hl_div2 : ∀ ⦃a : ℝ⦄, 0 < a → ltilde (a / 2) = ltilde a := fun a ha ↦ by
    have hm := hl ha (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [show a * (1 / 2) = a / 2 by ring, hl_half, add_zero] at hm
  rw [hrep (x ^ 2) ⟨pow_pos hx.1 2, pow_lt_one₀ hx.1.le hx.2 (by norm_num)⟩, hrep x hx,
    hrep ((1 + x) / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    show 1 - x ^ 2 = (1 - x) * (1 + x) by ring, sq, hl hx.1 hx.1,
    hl (sub_pos.mpr hx.2) (by linarith [hx.1]), show 1 - (1 + x) / 2 = (1 - x) / 2 by ring,
    hl_div2 (by linarith [hx.1]), hl_div2 (sub_pos.mpr hx.2)]
  ring

private lemma tendsto_nhdsLT_one_of_square_bdd {H : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |H x| ≤ K)
    (h_sq : ∀ x ∈ Ioo (0 : ℝ) 1, H (x ^ 2) = 2 * x * H x + 2 * (1 - x) * H ((1 + x) / 2)) :
    Tendsto H (𝓝[<] 1) (𝓝 0) := by
  let δ : ℕ → ℝ := fun n ↦ (1 / 10 : ℝ) * (1 / 3) ^ n
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_le : ∀ n : ℕ, δ n ≤ 1 / 10 := fun n ↦ by
    dsimp [δ]; have hp : (1 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
  have hind : ∀ n : ℕ, ∀ x ∈ Ioo (1 - δ n) 1, |H x| ≤ (2 / 3) ^ n * K := by
    intro n; induction n with
    | zero =>
      intro x hx; have hx1 := hx.1; simp only [δ, pow_zero, mul_one] at hx1
      simpa only [pow_zero, one_mul] using h_bdd x ⟨by linarith, hx.2⟩
    | succ n ih =>
      intro x hx
      have hdn : δ (n + 1) = δ n / 3 := by dsimp [δ]; ring
      have hx_gt : 9 / 10 < x := by have := hδ_le (n + 1); linarith [hx.1]
      have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hx.2⟩
      have hx_lower : 1 - δ n / 3 < x := hdn ▸ hx.1
      have h1 := ih (x ^ 2) ⟨by nlinarith [hδ_pos n, sq_nonneg (δ n / 3)],
        pow_lt_one₀ hx01.1.le hx01.2 (by norm_num)⟩
      have h2 := ih ((1 + x) / 2) ⟨by linarith [hδ_pos n], by linarith [hx.2]⟩
      have hHx : H x = (H (x ^ 2) - 2 * (1 - x) * H ((1 + x) / 2)) / (2 * x) := by
        have := h_sq x hx01; field_simp [hx01.1.ne']; linarith
      have h2x_pos : 0 < 2 * x := by linarith [hx01.1]
      have h21x_pos : 0 < 2 * (1 - x) := by linarith [hx01.2]
      rw [hHx, abs_div, abs_of_pos h2x_pos]
      have hnum : |H (x ^ 2) - 2 * (1 - x) * H ((1 + x) / 2)| ≤
          (3 - 2 * x) * ((2 / 3) ^ n * K) := by
        have htri := abs_sub (H (x ^ 2)) (2 * (1 - x) * H ((1 + x) / 2))
        rw [abs_mul, abs_of_pos h21x_pos] at htri
        have hm := mul_le_mul_of_nonneg_left h2 h21x_pos.le
        linarith
      have hfrac : (3 - 2 * x) / (2 * x) ≤ 2 / 3 := (div_le_iff₀ h2x_pos).mpr (by linarith)
      calc |H (x ^ 2) - 2 * (1 - x) * H ((1 + x) / 2)| / (2 * x)
          ≤ ((3 - 2 * x) * ((2 / 3) ^ n * K)) / (2 * x) :=
            div_le_div_of_nonneg_right hnum h2x_pos.le
        _ = ((3 - 2 * x) / (2 * x)) * ((2 / 3) ^ n * K) := by ring
        _ ≤ (2 / 3) * ((2 / 3) ^ n * K) := mul_le_mul_of_nonneg_right hfrac (by positivity)
        _ = (2 / 3) ^ (n + 1) * K := by ring
  rw [Metric.tendsto_nhds]; intro ε hε
  have htend : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n * K) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)
    simpa only [zero_mul] using hpow.mul_const K
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioi_mem_nhds (by linarith [hδ_pos N] : 1 - δ N < 1)] with x hx_gt hx_lt
  rw [Real.dist_eq, sub_zero]; exact (hind N x ⟨hx_gt, hx_lt⟩).trans_lt hN

private lemma continuousOn_of_tendsto_nhdsGT_zero {H : ℝ → ℝ} (hH : IsSymmInfoFun1D H)
    (h0 : Tendsto H (𝓝[>] 0) (𝓝 0)) : ContinuousOn H (Ioo (0 : ℝ) 1) := by
  have hleft : ∀ x₀ ∈ Ioo (0 : ℝ) 1, ContinuousWithinAt H (Iio x₀) x₀ := by
    intro x₀ hx₀
    rw [ContinuousWithinAt]
    have h_eq : ∀ᶠ x in 𝓝[<] x₀, H x = (x / x₀) * H x₀ + H (1 - x / x₀) -
        (1 - x) * H ((x₀ - x) / (x₀ * (1 - x))) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds hx₀.1)] with x hx_lt hx_gt
      have hx1 : x < 1 := hx_lt.trans hx₀.2
      let u : ℝ := 1 - x / x₀
      have hu0 : 0 < u := sub_pos.mpr ((div_lt_one hx₀.1).mpr hx_lt)
      have huv : u + x < 1 := by
        dsimp [u]
        have hx0 : 0 < x := hx_gt
        have h1 : 1 - x / x₀ + x < 1 ↔ x < x / x₀ := by constructor <;> intro h <;> linarith
        rw [h1, lt_div_iff₀ hx₀.1]; nlinarith [hx₀.2, hx0]
      have hfe := hH.2 hu0 hx_gt huv
      rw [show x / (1 - u) = x₀ by dsimp [u]; field_simp [hx₀.1.ne', hx_gt.ne']; ring,
        show u / (1 - x) = (x₀ - x) / (x₀ * (1 - x)) by
          dsimp [u]; field_simp [hx₀.1.ne', (sub_pos.mpr hx1).ne'] ] at hfe
      dsimp [u] at hfe; linarith
    have ht1 : Tendsto (fun x : ℝ ↦ (x / x₀) * H x₀) (𝓝[<] x₀) (𝓝 (H x₀)) := by
      have hc : ContinuousAt (fun x : ℝ ↦ (x / x₀) * H x₀) x₀ :=
        (continuousAt_id.div_const x₀).mul continuousAt_const
      simpa only [div_self hx₀.1.ne', one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have ht2 : Tendsto (fun x : ℝ ↦ H (1 - x / x₀)) (𝓝[<] x₀) (𝓝 0) := by
      refine h0.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
      · have hc : ContinuousAt (fun x : ℝ ↦ 1 - x / x₀) x₀ :=
          continuousAt_const.sub (continuousAt_id.div_const x₀)
        simpa only [div_self hx₀.1.ne', sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx_lt
        exact sub_pos.mpr ((div_lt_one hx₀.1).mpr hx_lt)
    have ht3 : Tendsto (fun x : ℝ ↦ (1 - x) * H ((x₀ - x) / (x₀ * (1 - x)))) (𝓝[<] x₀) (𝓝 0) := by
      have h_mul1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] x₀) (𝓝 (1 - x₀)) :=
        ((continuousAt_const.sub continuousAt_id :
          ContinuousAt (fun x : ℝ ↦ 1 - x) x₀).tendsto).mono_left nhdsWithin_le_nhds
      have h_mul2 : Tendsto (fun x : ℝ ↦ H ((x₀ - x) / (x₀ * (1 - x)))) (𝓝[<] x₀) (𝓝 0) := by
        refine h0.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · have hc : ContinuousAt (fun x : ℝ ↦ (x₀ - x) / (x₀ * (1 - x))) x₀ :=
            (continuousAt_const.sub continuousAt_id).div
              (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
              (mul_ne_zero hx₀.1.ne' (sub_pos.mpr hx₀.2).ne')
          simpa only [sub_self, zero_div] using hc.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds hx₀.2)] with x hx_lt hx1
          exact div_pos (sub_pos.mpr hx_lt) (mul_pos hx₀.1 (sub_pos.mpr hx1))
      simpa only [mul_zero] using h_mul1.mul h_mul2
    have hcomb := (ht1.add ht2).sub ht3
    simp only [add_zero, sub_zero] at hcomb
    exact hcomb.congr' (h_eq.mono fun _ h ↦ h.symm)
  intro x₀ hx₀
  have hright : ContinuousWithinAt H (Ioi x₀) x₀ := by
    have hmap : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] x₀) (𝓝[<] (1 - x₀)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuousAt_const.sub continuousAt_id :
        ContinuousAt (fun x : ℝ ↦ 1 - x) x₀).tendsto).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with x hx_gt; exact sub_lt_sub_left hx_gt 1⟩
    have hcomp := (hleft (1 - x₀) ⟨sub_pos.mpr hx₀.2, sub_lt_self 1 hx₀.1⟩).tendsto.comp hmap
    rw [← hH.1 x₀ hx₀] at hcomp
    exact hcomp.congr' (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx₀.2)] with x hx1 hx2
      exact (hH.1 x ⟨hx₀.1.trans hx1, hx2⟩).symm)
  exact (continuousAt_iff_continuous_left'_right'.mpr ⟨hleft x₀ hx₀, hright⟩).continuousWithinAt

/-- **Bounded-on-subinterval classification**: if `h` is a symmetric 1D information function
represented on `Set.Ioo (0 : ℝ) 1` as `h x = x * l x + (1 - x) * l (1 - x)` for a logarithmic map
`l` on `(0, ∞)` and `x ↦ |h x|` is bounded above on some open subinterval `(a, b) ⊆ (0, 1)`, then
`h x = c * shannonInfo1D x` on `Set.Ioo (0 : ℝ) 1` for some `c : ℝ`. -/
theorem eq_mul_shannonInfo1D_of_bddOn_Ioo {h l : ℝ → ℝ} (hh : IsSymmInfoFun1D h)
    (hl : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a * b) = l a + l b)
    (hrep : ∀ x ∈ Ioo (0 : ℝ) 1, h x = x * l x + (1 - x) * l (1 - x))
    (hbdd : ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ BddAbove ((fun x ↦ |h x|) '' Ioo a b)) :
    ∃ c : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, h x = c * shannonInfo1D x := by
  obtain ⟨a, b, ha, hab, hb, ⟨M, hM⟩⟩ := hbdd
  obtain ⟨K, hK0, hK⟩ := bdd_Ioo_of_bddOn_Ioo hl hrep ha hab hb fun x hx ↦ hM ⟨x, hx, rfl⟩
  let c : ℝ := -h (1 / 2) / Real.log 2
  let H : ℝ → ℝ := fun x ↦ h x - c * shannonInfo1D x
  let ltilde : ℝ → ℝ := fun x ↦ l x - c * Real.log x
  have hH_symm := isSymmInfoFun1D_sub hh (isSymmInfoFun1D_mul_shannonInfo1D c)
  have hl_tilde : ∀ ⦃u v : ℝ⦄, 0 < u → 0 < v → ltilde (u * v) = ltilde u + ltilde v :=
    fun u v hu hv ↦ by dsimp [ltilde]; rw [hl hu hv, Real.log_mul hu.ne' hv.ne']; ring
  have hH_rep : ∀ x ∈ Ioo (0 : ℝ) 1, H x = x * ltilde x + (1 - x) * ltilde (1 - x) :=
    fun x hx ↦ by dsimp only [H, ltilde, shannonInfo1D]; rw [hrep x hx]; ring
  have hH_half : H (1 / 2) = 0 := by
    dsimp only [H, c]; rw [shannonInfo1D_half]
    field_simp [(Real.log_pos one_lt_two).ne']; ring
  have hH_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |H x| ≤ K + |c| * 2 := fun x hx ↦ by
    dsimp [H]
    calc |h x - c * shannonInfo1D x| ≤ |h x| + |c| * |shannonInfo1D x| := by
          simpa only [abs_mul] using abs_sub (h x) (c * shannonInfo1D x)
      _ ≤ K + |c| * 2 := add_le_add (hK x hx)
          (mul_le_mul_of_nonneg_left (abs_shannonInfo1D_le_two hx) (abs_nonneg _))
  have h_tend1 := tendsto_nhdsLT_one_of_square_bdd (by positivity) hH_bdd
    fun x hx ↦ square_identity_of_half_zero hl_tilde hH_rep hH_half hx
  have h_tend0 : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have hmap : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 0 := continuousAt_const.sub continuousAt_id
        simpa only [sub_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx_pos
        exact sub_lt_self 1 hx_pos
    refine (h_tend1.comp hmap).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with
      x hx0 hx1
    exact (hH_symm.1 x ⟨hx0, hx1⟩).symm
  obtain ⟨c', hc'⟩ := eq_mul_shannonInfo1D_of_continuousOn hH_symm
    (continuousOn_of_tendsto_nhdsGT_zero hH_symm h_tend0)
  refine ⟨c + c', fun x hx ↦ ?_⟩
  have hHx : h x - c * shannonInfo1D x = c' * shannonInfo1D x := hc' x hx
  linarith

/-- **Pointwise-continuity classification**: if `h` is a symmetric 1D information function
represented on `Set.Ioo (0 : ℝ) 1` as `h x = x * l x + (1 - x) * l (1 - x)` for a logarithmic map
`l` on `(0, ∞)` and is continuous at a single point `x₀ ∈ Set.Ioo (0 : ℝ) 1`, then
`h x = c * shannonInfo1D x` on `Set.Ioo (0 : ℝ) 1` for some `c : ℝ`. -/
theorem eq_mul_shannonInfo1D_of_continuousAt {h l : ℝ → ℝ} (hh : IsSymmInfoFun1D h)
    (hl : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a * b) = l a + l b)
    (hrep : ∀ x ∈ Ioo (0 : ℝ) 1, h x = x * l x + (1 - x) * l (1 - x))
    (hc : ∃ x₀ ∈ Ioo (0 : ℝ) 1, ContinuousAt h x₀) :
    ∃ c : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, h x = c * shannonInfo1D x := by
  obtain ⟨x₀, hx₀, hx₀c⟩ := hc
  obtain ⟨δ, hδ, hball⟩ := (Metric.continuousAt_iff.mp hx₀c) 1 zero_lt_one
  let δ' : ℝ := min δ (min x₀ (1 - x₀) / 2)
  have hδ' : 0 < δ' := lt_min hδ (div_pos (lt_min hx₀.1 (sub_pos.mpr hx₀.2)) two_pos)
  have hδ'_le1 : δ' ≤ x₀ / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le)
  have hδ'_le2 : δ' ≤ (1 - x₀) / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le)
  refine eq_mul_shannonInfo1D_of_bddOn_Ioo hh hl hrep ⟨x₀ - δ', x₀ + δ',
    by linarith [hx₀.1], by linarith, by linarith [hx₀.2], |h x₀| + 1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hfx := hball (x := x) (by
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rw [Real.dist_eq] at hfx
  linarith [abs_sub_abs_le_abs_sub (h x) (h x₀)]

end BoundedAndContinuousAt

section Measurable

private lemma volume_preimage_div_one_sub_lt {B : Set ℝ} (hB : MeasurableSet B)
    {x : ℝ} (hx : x ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    volume (Ioo (0 : ℝ) (1 - x) ∩ (fun y ↦ x / (1 - y)) ⁻¹' B) ≤ 4 * volume B := by
  let S : Set ℝ := B ∩ Ioo x 1
  have hS : MeasurableSet S := hB.inter measurableSet_Ioo
  let φ : ℝ → ℝ := fun u ↦ 1 - x / u
  have himg : Ioo (0 : ℝ) (1 - x) ∩ (fun y ↦ x / (1 - y)) ⁻¹' B = φ '' S := by
    ext y; simp only [mem_inter_iff, mem_Ioo, mem_preimage, mem_image, S, φ]; constructor
    · rintro ⟨⟨hy0, hy1x⟩, hyB⟩
      have h1y : 0 < 1 - y := by linarith [hx.1]
      refine ⟨x / (1 - y), ⟨hyB, (lt_div_iff₀ h1y).mpr (by nlinarith [hx.1, hy0]),
        (div_lt_one h1y).mpr (by linarith)⟩, ?_⟩
      field_simp [h1y.ne', (by linarith [hx.1] : x ≠ 0)]; ring
    · rintro ⟨u, ⟨huB, hxu, hu1⟩, rfl⟩
      have hu0 : 0 < u := lt_trans (by linarith [hx.1]) hxu
      have hdiv_eq : x / (1 - (1 - x / u)) = u := by
        rw [show 1 - (1 - x / u) = x / u by ring]
        field_simp [hu0.ne', (by linarith [hx.1] : x ≠ 0)]
      have hxxu : x < x / u := (lt_div_iff₀ hu0).mpr (by nlinarith [hx.1, hu1])
      exact ⟨⟨sub_pos.mpr ((div_lt_one hu0).mpr hxu), by linarith⟩, by rwa [hdiv_eq]⟩
  have hderiv : ∀ u ∈ S, HasDerivWithinAt φ (x / u ^ 2) S u := fun u hu ↦ by
    have hu0 : 0 < u := lt_trans (by linarith [hx.1]) hu.2.1
    refine ((hasDerivAt_const u x).fun_div (hasDerivAt_id' u) hu0.ne').const_sub 1
      |>.hasDerivWithinAt.congr_deriv ?_
    simp only [zero_mul, mul_one, zero_sub, neg_div]; ring
  have hinj : InjOn φ S := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hdiv : x / u₁ = x / u₂ := by dsimp [φ] at heq; linarith
    have hx0 : 0 < x := by linarith [hx.1]
    field_simp [(hx0.trans hu₁.2.1).ne', (hx0.trans hu₂.2.1).ne', hx0.ne'] at hdiv
    exact hdiv.symm
  rw [himg]
  have hlint := lintegral_image_eq_lintegral_abs_deriv_mul hS hderiv hinj 1
  simp only [Pi.one_apply, mul_one, setLIntegral_one] at hlint
  calc volume (φ '' S) = ∫⁻ u in S, ENNReal.ofReal |x / u ^ 2| := hlint
    _ ≤ ∫⁻ _ in S, (4 : ENNReal) := setLIntegral_mono measurable_const fun u hu ↦ by
        have hx0 : 0 < x := by linarith [hx.1]
        have hu0 : 0 < u := hx0.trans hu.2.1
        have hle : |x / u ^ 2| ≤ 4 := by
          rw [abs_of_pos (div_pos hx0 (sq_pos_of_pos hu0)), div_le_iff₀ (sq_pos_of_pos hu0)]
          have : x ^ 2 < u ^ 2 := by nlinarith [hu.2.1]
          nlinarith [hx.1]
        simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hle
    _ = 4 * volume S := by simp
    _ ≤ 4 * volume B := by gcongr; exact inter_subset_left

/-- **Almost-everywhere measurable classification**: if `h` is a symmetric 1D information function
represented on `Set.Ioo (0 : ℝ) 1` as `h x = x * l x + (1 - x) * l (1 - x)` for a logarithmic map
`l` on `(0, ∞)` and is almost-everywhere strongly measurable on `Set.Ioo (0 : ℝ) 1`, then
`h x = c * shannonInfo1D x` on `Set.Ioo (0 : ℝ) 1` for some `c : ℝ`. -/
theorem eq_mul_shannonInfo1D_of_aestronglyMeasurable {h l : ℝ → ℝ} (hh : IsSymmInfoFun1D h)
    (hl : ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → l (a * b) = l a + l b)
    (hrep : ∀ x ∈ Ioo (0 : ℝ) 1, h x = x * l x + (1 - x) * l (1 - x))
    (hm : AEStronglyMeasurable h (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∃ c : ℝ, ∀ x ∈ Ioo (0 : ℝ) 1, h x = c * shannonInfo1D x := by
  let g : ℝ → ℝ := hm.mk h
  let Bad₀ : Set ℝ := toMeasurable volume (Ioo (0 : ℝ) 1 ∩ {x : ℝ | h x ≠ g x})
  have hBad₀_zero : volume Bad₀ = 0 := by
    rw [measure_toMeasurable]
    have hae : (volume.restrict (Ioo (0 : ℝ) 1)) {x : ℝ | h x ≠ g x} = 0 := hm.ae_eq_mk
    rwa [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at hae
  let Bad : ℕ → Set ℝ := fun n ↦ (Ioo (0 : ℝ) 1 ∩ {x : ℝ | (n : ℝ) < |g x|}) ∪ Bad₀
  have hBad_meas : ∀ n : ℕ, MeasurableSet (Bad n) := fun n ↦
    (measurableSet_Ioo.inter (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp hm.stronglyMeasurable_mk.measurable))).union
      (measurableSet_toMeasurable volume _)
  have hBad_anti : Antitone Bad := fun m n hmn x hx ↦ by
    rcases hx with ⟨hxI, hxg⟩ | hx0
    · refine Or.inl ⟨hxI, ?_⟩; simp only [mem_ofPred_eq] at hxg ⊢
      exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) hxg
    · exact Or.inr hx0
  have hBad_fin : volume (Bad 0) ≠ ⊤ := by
    have hle : volume (Bad 0) ≤ volume (Ioo (0 : ℝ) 1) + volume Bad₀ := by
      refine (measure_union_le _ _).trans ?_; gcongr; exact inter_subset_left
    rw [hBad₀_zero, add_zero, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at hle
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  have hBad_inter : ⋂ n : ℕ, Bad n = Bad₀ := by
    ext x; simp only [mem_iInter, mem_union, mem_inter_iff, mem_ofPred_eq, Bad]
    exact ⟨fun hx ↦ by
      by_contra hx0; obtain ⟨n, hn⟩ := exists_nat_gt |g x|
      rcases hx n with ⟨⟨_, hgt⟩, _⟩ | hx0'
      · linarith
      · exact hx0 hx0', fun hx0 _ ↦ Or.inr hx0⟩
  have htend : Tendsto (volume ∘ Bad) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (fun n ↦ (hBad_meas n).nullMeasurableSet)
      hBad_anti ⟨0, hBad_fin⟩
    rwa [hBad_inter, hBad₀_zero] at h
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
    (by norm_num : (0 : ℝ) < 1 / 40)))).exists
  let B : Set ℝ := Bad N
  have hB_lt : volume B < ENNReal.ofReal (1 / 40) := hN
  have h_le_N : ∀ z ∈ Ioo (0 : ℝ) 1, z ∉ B → |h z| ≤ N := fun z hz hzB ↦ by
    have hz_eq : h z = g z := by
      by_contra hne; exact hzB (Or.inr (subset_toMeasurable volume _ ⟨hz, hne⟩))
    rw [hz_eq]; exact not_lt.mp fun hlt ↦ hzB (Or.inl ⟨hz, hlt⟩)
  have hbdd_quarter : ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4), |h x| ≤ 3 * (N : ℝ) := by
    intro x hx
    let S₁ := Ioo (0 : ℝ) (1 - x) ∩ B
    let S₂ := Ioo (0 : ℝ) (1 - x) ∩ (fun y ↦ y / (1 - x)) ⁻¹' B
    let S₃ := Ioo (0 : ℝ) (1 - x) ∩ (fun y ↦ x / (1 - y)) ⁻¹' B
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have h1x_lt1 : 1 - x < 1 := by linarith [hx.1]
    have hS₁ : volume S₁ < ENNReal.ofReal (1 / 40) :=
      (measure_mono inter_subset_right).trans_lt hB_lt
    have hS₂ : volume S₂ < ENNReal.ofReal (1 / 40) := by
      have hpre : (fun y ↦ y / (1 - x)) ⁻¹' B = ((1 - x)⁻¹ * ·) ⁻¹' B := by
        ext y; simp only [mem_preimage, div_eq_inv_mul]
      have hvol : volume (((1 - x)⁻¹ * ·) ⁻¹' B) = ENNReal.ofReal (1 - x) * volume B := by
        rw [Real.volume_preimage_mul_left (inv_ne_zero h1x_pos.ne'), inv_inv, abs_of_pos h1x_pos]
      calc volume S₂ ≤ volume ((fun y ↦ y / (1 - x)) ⁻¹' B) := measure_mono inter_subset_right
        _ = ENNReal.ofReal (1 - x) * volume B := by rw [hpre, hvol]
        _ ≤ 1 * volume B := by gcongr; exact ENNReal.ofReal_le_one.mpr h1x_lt1.le
        _ < ENNReal.ofReal (1 / 40) := by simpa only [one_mul] using hB_lt
    have hS₃ : volume S₃ < ENNReal.ofReal (1 / 10) := by
      have h4 := ENNReal.mul_lt_mul_right (by norm_num : (4 : ENNReal) ≠ 0) (by norm_num) hB_lt
      have h4eq : (4 : ENNReal) * ENNReal.ofReal (1 / 40) = ENNReal.ofReal (1 / 10) := by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num
      exact (volume_preimage_div_one_sub_lt (hBad_meas N) hx).trans_lt (h4eq ▸ h4)
    have hsum : volume (S₁ ∪ S₂ ∪ S₃) < volume (Ioo (0 : ℝ) (1 - x)) := by
      have hle : volume (S₁ ∪ S₂ ∪ S₃) ≤ volume S₁ + volume S₂ + volume S₃ := by
        refine (measure_union_le _ _).trans ?_; gcongr; exact measure_union_le _ _
      have h320 : ENNReal.ofReal (1 / 40) + ENNReal.ofReal (1 / 40) + ENNReal.ofReal (1 / 10) =
          ENNReal.ofReal (3 / 20) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; congr 1; norm_num
      have hIoo : ENNReal.ofReal (3 / 20) < volume (Ioo (0 : ℝ) (1 - x)) := by
        rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_lt_ofReal_iff h1x_pos]; linarith [hx.2]
      exact (hle.trans_lt (ENNReal.add_lt_add (ENNReal.add_lt_add hS₁ hS₂) hS₃)).trans
        (h320 ▸ hIoo)
    have hnonempty : (Ioo (0 : ℝ) (1 - x) \ (S₁ ∪ S₂ ∪ S₃)).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      exact (measure_mono hempty).not_gt hsum
    obtain ⟨y, hy_mem, hy_not⟩ := hnonempty
    simp only [mem_union, not_or] at hy_not
    have hfe := hh.2 (by linarith [hx.1] : 0 < x) hy_mem.1 (by linarith [hy_mem.2])
    have hxeq : h x = h y + (1 - y) * h (x / (1 - y)) - (1 - x) * h (y / (1 - x)) := by linarith
    have h1y : 0 < 1 - y := by linarith [hy_mem.1, hy_mem.2, hx.2]
    rw [hxeq]
    have hle1 := abs_sub (h y + (1 - y) * h (x / (1 - y))) ((1 - x) * h (y / (1 - x)))
    have hle2 := abs_add_le (h y) ((1 - y) * h (x / (1 - y)))
    rw [abs_mul, abs_of_pos h1y] at hle2; rw [abs_mul, abs_of_pos h1x_pos] at hle1
    have hb1 := h_le_N y ⟨hy_mem.1, hy_mem.2.trans h1x_lt1⟩ fun h ↦ hy_not.1.1 ⟨hy_mem, h⟩
    have hb2 := h_le_N _ ⟨div_pos (by linarith [hx.1]) h1y, (div_lt_one h1y).mpr (by
      linarith [hy_mem.2])⟩ fun h ↦ hy_not.2 ⟨hy_mem, h⟩
    have hb3 := h_le_N _ ⟨div_pos hy_mem.1 h1x_pos, (div_lt_one h1x_pos).mpr hy_mem.2⟩
      fun h ↦ hy_not.1.2 ⟨hy_mem, h⟩
    have hm2 := mul_le_mul (by linarith [hy_mem.1] : 1 - y ≤ 1) hb2 (abs_nonneg _) zero_le_one
    have hm3 := mul_le_mul h1x_lt1.le hb3 (abs_nonneg _) zero_le_one
    linarith
  refine eq_mul_shannonInfo1D_of_bddOn_Ioo hh hl hrep ⟨1 / 4, 3 / 4, by norm_num, by norm_num,
    by norm_num, 3 * (N : ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact hbdd_quarter x hx

end Measurable

end Real
