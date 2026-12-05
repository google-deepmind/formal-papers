/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear Drift Bounds and Superlinear Riccati Integral Blow-Up

This module establishes differential and integral comparison inequalities on half-lines `[t₀, ∞)`
and proves finite-time blow-up (nonexistence of global solutions on `[0, ∞)`) for differentiable
functions `V : ℝ → ℝ` subject to a linear negative drift bound coupled with a superlinear
quartic dissipation inequality:
1. **Linear drift upper bound and unboundedness**: `ODE.linear_drift_le`,
   `ODE.eventually_le_neg_of_hasDerivAt_le_neg_const`, and
   `ODE.not_bounded_of_hasDerivAt_le_neg_const`.
2. **Integral differential inequality and quartic Riccati comparison**:
   `ODE.le_sub_mul_intervalIntegral_of_hasDerivAt_le` and `ODE.quartic_integral_blowup`,
   proving nonexistence of global solutions to `V' ≤ -c |V|⁴` on `[t₀, ∞)` when `V ≤ -c₀ < 0`.
3. **Superlinear integral blow-up and exponent-`1` sharpness witness**:
   `ODE.superlinear_integral_blowup` and `ODE.exists_linear_integral_decay_witness`.

## Main declarations

* `ODE.linear_drift_le`: linear upper bound `V t ≤ V t₀ - c * (t - t₀)` on `[t₀, ∞)` from
  `V' t ≤ -c`.
* `ODE.eventually_le_neg_of_hasDerivAt_le_neg_const`: eventual strict negativity `V t ≤ -c₀` for
  `t ≥ max 0 (V 0 / c₀ + 1)` when `c₀ > 0` and `V' t ≤ -c₀` on `(0, ∞)`.
* `ODE.not_bounded_of_hasDerivAt_le_neg_const`: unboundedness of `V` on `[t₀, ∞)` when `c > 0`
  and `V' t ≤ -c`.
* `ODE.le_sub_mul_intervalIntegral_of_hasDerivAt_le`: integral upper bound
  `f t ≤ f t₀ - c * ∫ s in t₀..t, g s` from `f' t ≤ -c * g t`.
* `ODE.quartic_integral_blowup`: nonexistence of a global function `V` on `[t₀, ∞)` satisfying
  `V t ≤ -c₀ < 0` and `V' t ≤ -c * |V t| ^ 4` (`c > 0`).
* `ODE.superlinear_integral_blowup`: nonexistence of global functions `V, E` on `[0, ∞)`
  satisfying `0 ≤ E t`, `V' t ≤ -c₀ - c₁ * E t`, and `|V t| ^ 4 ≤ C₂ * E t` for `c₀, c₁, C₂ > 0`.
* `ODE.exists_linear_integral_decay_witness`: global bounded witness `V t = E t = exp (-t)` on
  `[0, ∞)` for the critical exponent `1` (`HasDerivAt V (-E t) t` and `|V t| ≤ E t`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace ODE

/-! ## 1. Linear Drift Bounds and Unboundedness -/

section LinearDrift

/-- If `V : ℝ → ℝ` is continuous on `[t₀, ∞)` and satisfies `HasDerivAt V (V' t) t` with
`V' t ≤ -c` for all `t > t₀`, then `V t ≤ V t₀ - c * (t - t₀)` for all `t ≥ t₀`. -/
theorem linear_drift_le {t₀ c : ℝ} {V V' : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hV_deriv : ∀ t > t₀, HasDerivAt V (V' t) t)
    (hV_le : ∀ t > t₀, V' t ≤ -c) :
    ∀ t ≥ t₀, V t ≤ V t₀ - c * (t - t₀) := by
  let g : ℝ → ℝ := fun t ↦ V t + c * t
  have hg_cont : ContinuousOn g (Set.Ici t₀) :=
    hV_cont.add (continuousOn_const.mul continuousOn_id)
  have hg_diff : ∀ t ∈ interior (Set.Ici t₀),
      HasDerivWithinAt g (V' t + c) (interior (Set.Ici t₀)) t := by
    intro t ht
    rw [interior_Ici] at ht
    have h1 : HasDerivAt g (V' t + c * 1) t :=
      (hV_deriv t ht).add ((hasDerivAt_id t).const_mul c)
    rw [mul_one] at h1
    exact h1.hasDerivWithinAt
  have hg_nonpos : ∀ t ∈ interior (Set.Ici t₀), V' t + c ≤ 0 := by
    intro t ht
    rw [interior_Ici] at ht
    linarith [hV_le t ht]
  have hg_anti : AntitoneOn g (Set.Ici t₀) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) hg_cont hg_diff hg_nonpos
  intro t ht
  have hle : g t ≤ g t₀ := hg_anti (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp only [g] at hle
  linarith

/-- If `c₀ > 0`, `V : ℝ → ℝ` is continuous on `[0, ∞)`, and `HasDerivAt V (V' t) t` with
`V' t ≤ -c₀` for all `t > 0`, then `V t ≤ -c₀` for every `t ≥ max 0 (V 0 / c₀ + 1)`. -/
theorem eventually_le_neg_of_hasDerivAt_le_neg_const {c₀ : ℝ} {V V' : ℝ → ℝ}
    (hc₀ : 0 < c₀)
    (hV_cont : ContinuousOn V (Set.Ici 0))
    (hV_deriv : ∀ t > 0, HasDerivAt V (V' t) t)
    (hV_le : ∀ t > 0, V' t ≤ -c₀) :
    ∀ t ≥ max 0 (V 0 / c₀ + 1), V t ≤ -c₀ := by
  intro t ht
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : V 0 / c₀ + 1 ≤ t := le_trans (le_max_right _ _) ht
  have hdrift : V t ≤ V 0 - c₀ * (t - 0) :=
    linear_drift_le hV_cont hV_deriv hV_le t ht0
  have hmul : V 0 + c₀ ≤ c₀ * t := by
    have hmul' : (V 0 / c₀ + 1) * c₀ ≤ t * c₀ :=
      mul_le_mul_of_nonneg_right ht1 hc₀.le
    rw [add_mul, div_mul_cancel₀ _ hc₀.ne', one_mul] at hmul'
    linarith
  linarith

/-- If `c > 0`, `V : ℝ → ℝ` is continuous on `[t₀, ∞)`, and `HasDerivAt V (V' t) t` with
`V' t ≤ -c` for all `t > t₀`, then `V` is not bounded on `[t₀, ∞)`. -/
theorem not_bounded_of_hasDerivAt_le_neg_const {t₀ c : ℝ} {V V' : ℝ → ℝ}
    (hc : 0 < c)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hV_deriv : ∀ t > t₀, HasDerivAt V (V' t) t)
    (hV_le : ∀ t > t₀, V' t ≤ -c) :
    ¬ ∃ B : ℝ, ∀ t ≥ t₀, |V t| ≤ B := by
  rintro ⟨B, hB⟩
  let t : ℝ := t₀ + (|V t₀| + |B| + 1) / c
  have hnum : 0 ≤ |V t₀| + |B| + 1 := by positivity
  have ht : t₀ ≤ t := le_add_of_nonneg_right (div_nonneg hnum hc.le)
  have hdrift : V t ≤ V t₀ - c * (t - t₀) :=
    linear_drift_le hV_cont hV_deriv hV_le t ht
  have hsub : c * (t - t₀) = |V t₀| + |B| + 1 := by
    have hdiff : t - t₀ = (|V t₀| + |B| + 1) / c := by dsimp only [t]; ring
    rw [hdiff, mul_div_cancel₀ _ hc.ne']
  have habs_t : |V t| ≤ B := hB t ht
  have hlow : -|B| ≤ V t := by
    have h1 : -B ≤ V t := (abs_le.mp habs_t).1
    have h2 : B ≤ |B| := le_abs_self B
    linarith
  have hhigh : V t₀ ≤ |V t₀| := le_abs_self (V t₀)
  linarith

end LinearDrift

/-! ## 2. Integral Differential Inequality and Quartic Riccati Comparison -/

section QuarticComparison

private lemma continuousOn_intervalIntegral_Ici {t₀ : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici t₀)) :
    ContinuousOn (fun t ↦ ∫ s in t₀..t, g s) (Set.Ici t₀) := by
  intro t ht
  have ht0 : t₀ ≤ t := ht
  have ht' : t ∈ Set.Icc t₀ (t + 1) := ⟨ht0, by linarith⟩
  have hsub : Set.Icc t₀ (t + 1) ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hint : IntegrableOn g (Set.Icc t₀ (t + 1)) volume :=
    (hg_cont.mono hsub).integrableOn_Icc
  have hcont_Ioc : ContinuousOn (fun x ↦ ∫ s in Set.Ioc t₀ x, g s) (Set.Icc t₀ (t + 1)) :=
    intervalIntegral.continuousOn_primitive hint
  have hcont_Icc : ContinuousOn (fun x ↦ ∫ s in t₀..x, g s) (Set.Icc t₀ (t + 1)) :=
    hcont_Ioc.congr fun x hx ↦ intervalIntegral.integral_of_le hx.1
  have hwithin : ContinuousWithinAt (fun x ↦ ∫ s in t₀..x, g s) (Set.Icc t₀ (t + 1)) t :=
    hcont_Icc t ht'
  refine hwithin.mono_of_mem_nhdsWithin ?_
  rcases eq_or_lt_of_le ht0 with rfl | hlt
  · exact Icc_mem_nhdsGE (by linarith)
  · exact nhdsWithin_le_nhds (Icc_mem_nhds hlt (by linarith))

private lemma hasDerivAt_intervalIntegral_of_gt {t₀ t : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ici t₀)) (ht : t₀ < t) :
    HasDerivAt (fun x ↦ ∫ s in t₀..x, g s) (g t) t := by
  have ht1 : t < t + 1 := by linarith
  have hnhds : Set.Icc t₀ (t + 1) ∈ 𝓝 t := Icc_mem_nhds ht ht1
  have hsub : Set.Icc t₀ (t + 1) ⊆ Set.Ici t₀ := Set.Icc_subset_Ici_self
  have hg_Icc : ContinuousOn g (Set.Icc t₀ (t + 1)) := hg_cont.mono hsub
  have hint : IntervalIntegrable g volume t₀ t :=
    (hg_Icc.mono (Set.Icc_subset_Icc_right ht1.le)).intervalIntegrable_of_Icc ht.le
  have hsub_oo : Set.Ioo t₀ (t + 1) ⊆ Set.Ici t₀ := fun _ hx ↦ hx.1.le
  have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hg_cont.mono hsub_oo) t ⟨ht, ht1⟩
  have hcontAt : ContinuousAt g t := hg_Icc.continuousAt hnhds
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- If `f` is continuous on `[t₀, ∞)`, `g` is continuous on `[t₀, ∞)`, `c ≥ 0`, and
`HasDerivAt f (f' t) t` with `f' t ≤ -c * g t` for all `t > t₀`, then
`f t ≤ f t₀ - c * ∫ s in t₀..t, g s` for every `t ≥ t₀`. -/
theorem le_sub_mul_intervalIntegral_of_hasDerivAt_le {t₀ c : ℝ} {f f' g : ℝ → ℝ}
    (hc : 0 ≤ c)
    (hf_cont : ContinuousOn f (Set.Ici t₀))
    (hg_cont : ContinuousOn g (Set.Ici t₀))
    (hf_deriv : ∀ t > t₀, HasDerivAt f (f' t) t)
    (hf_le : ∀ t > t₀, f' t ≤ -c * g t) :
    ∀ t ≥ t₀, f t ≤ f t₀ - c * ∫ s in t₀..t, g s := by
  let F : ℝ → ℝ := fun t ↦ f t + c * ∫ s in t₀..t, g s
  have hA_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, g s) (Set.Ici t₀) :=
    continuousOn_intervalIntegral_Ici hg_cont
  have hF_cont : ContinuousOn F (Set.Ici t₀) :=
    hf_cont.add (continuousOn_const.mul hA_cont)
  have hF_deriv : ∀ t > t₀, HasDerivAt F (f' t + c * g t) t := by
    intro t ht
    exact (hf_deriv t ht).add ((hasDerivAt_intervalIntegral_of_gt hg_cont ht).const_mul c)
  have hF_le : ∀ t > t₀, f' t + c * g t ≤ -0 := by
    intro t ht
    have _ := hc
    linarith [hf_le t ht]
  intro t ht
  have hdrift : F t ≤ F t₀ - 0 * (t - t₀) :=
    linear_drift_le hF_cont hF_deriv hF_le t ht
  have hFt₀ : F t₀ = f t₀ := by
    dsimp only [F]
    rw [intervalIntegral.integral_same, mul_zero, add_zero]
  have hFt : F t = f t + c * ∫ s in t₀..t, g s := rfl
  linarith

/-- Nonexistence of a global function `V : ℝ → ℝ` on `[t₀, ∞)` bounded above by `-c₀ < 0` and
satisfying the quartic Riccati differential inequality `V' t ≤ -c * |V t| ^ 4` (`c > 0`). -/
theorem quartic_integral_blowup {t₀ c₀ c : ℝ} {V V' : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hc : 0 < c)
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hV_deriv : ∀ t > t₀, HasDerivAt V (V' t) t)
    (hV_neg : ∀ t ≥ t₀, V t ≤ -c₀)
    (hV_ineq : ∀ t > t₀, V' t ≤ -c * |V t| ^ 4) :
    False := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, |V s| ^ 4
  have hV4_cont : ContinuousOn (fun s ↦ |V s| ^ 4) (Set.Ici t₀) :=
    (hV_cont.abs).pow 4
  have hA_cont : ContinuousOn A (Set.Ici t₀) :=
    continuousOn_intervalIntegral_Ici hV4_cont
  have hA_deriv : ∀ t > t₀, HasDerivAt A (|V t| ^ 4) t :=
    fun t ht ↦ hasDerivAt_intervalIntegral_of_gt hV4_cont ht
  have hA_nonneg : ∀ t ≥ t₀, 0 ≤ A t := by
    intro t ht
    exact intervalIntegral.integral_nonneg ht (fun s _ ↦ pow_nonneg (abs_nonneg _) 4)
  have hV_int : ∀ t ≥ t₀, V t ≤ V t₀ - c * A t :=
    le_sub_mul_intervalIntegral_of_hasDerivAt_le hc.le hV_cont hV4_cont hV_deriv hV_ineq
  have hA_riccati : ∀ t > t₀, c ^ 4 * A t ^ 4 ≤ |V t| ^ 4 := by
    intro t ht
    have hVt : V t ≤ V t₀ - c * A t := hV_int t ht.le
    have hVt₀ : V t₀ ≤ -c₀ := hV_neg t₀ le_rfl
    have hcA_nonneg : 0 ≤ c * A t := mul_nonneg hc.le (hA_nonneg t ht.le)
    have hcA_le : c * A t ≤ |V t| := by
      have hneg : V t ≤ -(c * A t) := by linarith
      have habs : c * A t ≤ -V t := by linarith
      exact habs.trans (neg_le_abs (V t))
    calc
      c ^ 4 * A t ^ 4 = (c * A t) ^ 4 := by ring
      _ ≤ |V t| ^ 4 := pow_le_pow_left₀ hcA_nonneg hcA_le 4
  let t₁ : ℝ := t₀ + 1
  have ht₀_t₁ : t₀ ≤ t₁ := by dsimp only [t₁]; linarith
  have hA_t₁_pos : 0 < A t₁ := by
    have hconst_int : ∫ _ in t₀..t₁, c₀ ^ 4 = c₀ ^ 4 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [t₁]
      ring
    have hmono_int : ∫ _ in t₀..t₁, c₀ ^ 4 ≤ A t₁ := by
      refine intervalIntegral.integral_mono_on ht₀_t₁
        intervalIntegrable_const ?_ ?_
      · exact (hV4_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht₀_t₁
      · intro s hs
        have hs0 : t₀ ≤ s := hs.1
        have hVs : c₀ ≤ |V s| := by
          have h1 : V s ≤ -c₀ := hV_neg s hs0
          have h2 : c₀ ≤ -V s := by linarith
          exact h2.trans (neg_le_abs (V s))
        exact pow_le_pow_left₀ hc₀.le hVs 4
    have hc₀_pow : 0 < c₀ ^ 4 := pow_pos hc₀ 4
    linarith
  have hA_mono : MonotoneOn A (Set.Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ |V t| ^ 4)
      (convex_Ici t₀) hA_cont ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hA_deriv t ht).hasDerivWithinAt
    · intro t _
      exact pow_nonneg (abs_nonneg (V t)) 4
  have hA_pos : ∀ t ≥ t₁, 0 < A t := by
    intro t ht
    have ht0 : t₀ ≤ t := le_trans ht₀_t₁ ht
    exact lt_of_lt_of_le hA_t₁_pos (hA_mono ht₀_t₁ ht0 ht)
  let φ : ℝ → ℝ := fun t ↦ (A t)⁻¹ ^ 3
  have hφ_cont : ContinuousOn φ (Set.Ici t₁) := by
    have hA_cont₁ : ContinuousOn A (Set.Ici t₁) :=
      hA_cont.mono (Set.Ici_subset_Ici.mpr ht₀_t₁)
    intro t ht
    exact ((hA_cont₁ t ht).inv₀ (hA_pos t ht).ne').pow 3
  have hφ_deriv : ∀ t > t₁, HasDerivAt φ (-3 * |V t| ^ 4 / A t ^ 4) t := by
    intro t ht
    have ht_ge : t₁ ≤ t := ht.le
    have ht0 : t₀ < t := lt_of_le_of_lt ht₀_t₁ ht
    have hAt_pos : 0 < A t := hA_pos t ht_ge
    have h1 : HasDerivAt (fun x ↦ (A x)⁻¹) (-(|V t| ^ 4) / A t ^ 2) t :=
      (hA_deriv t ht0).inv hAt_pos.ne'
    have h2 : HasDerivAt φ ((3 : ℕ) * (A t)⁻¹ ^ 2 * (-(|V t| ^ 4) / A t ^ 2)) t :=
      h1.pow 3
    convert h2 using 1
    push_cast
    field_simp [hAt_pos.ne']
  have hφ_le : ∀ t ≥ t₁, φ t ≤ φ t₁ - 3 * c ^ 4 * (t - t₁) := by
    refine linear_drift_le hφ_cont hφ_deriv ?_
    intro t ht
    have ht0 : t₀ < t := lt_of_le_of_lt ht₀_t₁ ht
    have hAt_pos : 0 < A t := hA_pos t ht.le
    have hAt4_pos : 0 < A t ^ 4 := pow_pos hAt_pos 4
    have hric : c ^ 4 * A t ^ 4 ≤ |V t| ^ 4 := hA_riccati t ht0
    have hdiv : c ^ 4 ≤ |V t| ^ 4 / A t ^ 4 :=
      (le_div_iff₀ hAt4_pos).mpr hric
    have hneg : -3 * |V t| ^ 4 / A t ^ 4 = -3 * (|V t| ^ 4 / A t ^ 4) := by ring
    linarith
  let t₂ : ℝ := t₁ + φ t₁ / (3 * c ^ 4) + 1
  have hφ_t₁_pos : 0 < φ t₁ := pow_pos (inv_pos.mpr hA_t₁_pos) 3
  have hc4_pos : 0 < 3 * c ^ 4 := by positivity
  have ht₂_gt : t₁ < t₂ := by
    dsimp only [t₂]
    have hdiv_nonneg : 0 ≤ φ t₁ / (3 * c ^ 4) := div_nonneg hφ_t₁_pos.le hc4_pos.le
    linarith
  have hφ_t₂_le : φ t₂ ≤ φ t₁ - 3 * c ^ 4 * (t₂ - t₁) := hφ_le t₂ ht₂_gt.le
  have hsub2 : 3 * c ^ 4 * (t₂ - t₁) = φ t₁ + 3 * c ^ 4 := by
    dsimp only [t₂]
    have hdiff : t₁ + φ t₁ / (3 * c ^ 4) + 1 - t₁ = φ t₁ / (3 * c ^ 4) + 1 := by ring
    rw [hdiff, mul_add, mul_div_cancel₀ _ hc4_pos.ne', mul_one]
  have hφ_t₂_pos : 0 < φ t₂ := pow_pos (inv_pos.mpr (hA_pos t₂ ht₂_gt.le)) 3
  linarith

end QuarticComparison

/-! ## 3. Superlinear Integral Blow-Up and Sharpness Witness -/

section MainBlowup

/-- Nonexistence of global functions `V, E : ℝ → ℝ` on `[0, ∞)` satisfying `0 ≤ E t`,
`HasDerivAt V (V' t) t` with `V' t ≤ -c₀ - c₁ * E t`, and `|V t| ^ 4 ≤ C₂ * E t` for
positive constants `c₀, c₁, C₂ > 0`. -/
theorem superlinear_integral_blowup {c₀ c₁ C₂ : ℝ} {V V' E : ℝ → ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hC₂ : 0 < C₂)
    (hV_deriv : ∀ t ≥ 0, HasDerivAt V (V' t) t)
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t)
    (hV_ineq : ∀ t ≥ 0, V' t ≤ -c₀ - c₁ * E t)
    (hVE : ∀ t ≥ 0, |V t| ^ 4 ≤ C₂ * E t) :
    False := by
  have hV_cont : ContinuousOn V (Set.Ici 0) :=
    fun t ht ↦ (hV_deriv t ht).continuousAt.continuousWithinAt
  have hV_drift : ∀ t > 0, V' t ≤ -c₀ := by
    intro t ht
    have hE0 : 0 ≤ c₁ * E t := mul_nonneg hc₁.le (hE_nonneg t ht.le)
    linarith [hV_ineq t ht.le]
  let t₀ : ℝ := max 0 (V 0 / c₀ + 1)
  have ht₀_nonneg : 0 ≤ t₀ := le_max_left _ _
  have hV_neg : ∀ t ≥ t₀, V t ≤ -c₀ :=
    eventually_le_neg_of_hasDerivAt_le_neg_const hc₀ hV_cont (fun t ht ↦ hV_deriv t ht.le) hV_drift
  have hV_riccati : ∀ t > t₀, V' t ≤ -(c₁ / C₂) * |V t| ^ 4 := by
    intro t ht
    have ht_nonneg : 0 ≤ t := le_trans ht₀_nonneg ht.le
    have h1 : V' t ≤ -c₀ - c₁ * E t := hV_ineq t ht_nonneg
    have h2 : |V t| ^ 4 / C₂ ≤ E t := (div_le_iff₀' hC₂).mpr (hVE t ht_nonneg)
    have h3 : c₁ * (|V t| ^ 4 / C₂) ≤ c₁ * E t := mul_le_mul_of_nonneg_left h2 hc₁.le
    have h4 : (c₁ / C₂) * |V t| ^ 4 = c₁ * (|V t| ^ 4 / C₂) := by ring
    linarith
  exact quartic_integral_blowup hc₀ (div_pos hc₁ hC₂)
    (hV_cont.mono (Set.Ici_subset_Ici.mpr ht₀_nonneg))
    (fun t ht ↦ hV_deriv t (le_trans ht₀_nonneg ht.le))
    hV_neg
    hV_riccati

/-- Sharpness witness for critical exponent `1` (in place of `4`): `V t = exp (-t)` and
`E t = exp (-t)` satisfy `HasDerivAt V (-E t) t`, `0 < E t`, and `|V t| ≤ E t` for all `t ≥ 0`,
while `V` remains globally bounded (`|V t| ≤ 1`) on `[0, ∞)`. -/
theorem exists_linear_integral_decay_witness :
    ∃ V E : ℝ → ℝ,
      V 0 = 1 ∧
      ContinuousOn E (Set.Ici 0) ∧
      (∀ t ≥ 0, 0 < E t) ∧
      (∀ t ≥ 0, HasDerivAt V (-E t) t) ∧
      (∀ t ≥ 0, |V t| ≤ E t) ∧
      (∀ t ≥ 0, |V t| ≤ 1) := by
  refine ⟨fun t ↦ Real.exp (-t), fun t ↦ Real.exp (-t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  · intro t _
    exact Real.exp_pos (-t)
  · intro t _
    have h : HasDerivAt (fun x ↦ Real.exp (-x)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    convert h using 1
    ring
  · intro t _
    rw [abs_of_pos (Real.exp_pos (-t))]
  · intro t ht
    rw [abs_of_pos (Real.exp_pos (-t))]
    exact Real.exp_le_one_iff.mpr (by linarith)

end MainBlowup

end ODE
