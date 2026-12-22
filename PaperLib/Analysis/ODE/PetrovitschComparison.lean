/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Petrovitsch Differential Inequalities and Square-Root Comparison

Classical and time-varying Petrovitsch differential comparison principles for scalar functions
satisfying square-root differential inequalities of the form
`y'(t) ≤ 2 p(t) y(t) + 2 q(t) √(y(t))` or `-2 p(t) y(t) - 2 q(t) √(y(t)) ≤ y'(t)` on `[a, b]`:

1. **Inhomogeneous linear ODI comparison** extending `TauCeti.Analysis.ODE.ScalarComparison`:
   - `ODE.le_mul_exp_integral_add_integral_of_hasDerivAt_le`: upper variation-of-constants bound
     for `u'(t) ≤ p(t) u(t) + g(t)`.
   - `ODE.mul_exp_neg_integral_sub_integral_le_of_hasDerivAt_ge`: lower variation-of-constants
     bound for `-p(t) u(t) - g(t) ≤ u'(t)`.
   - `ODE.mul_exp_integral_add_integral_le_of_hasDerivAt_ge`: signed lower variation-of-constants
     bound for `p(t) u(t) + g(t) ≤ u'(t)`.
2. **Nonnegative (`0 ≤ y`, `0 ≤ q`) Petrovitsch comparison** via `ε`-regularization
   `r_ε(t) = √(y(t) + ε^2)` for arbitrary-sign linear rates `p` and nonnegative forcing `q`:
   - Time-varying `p`: `ODE.sqrt_le_exp_integral_add_integral_of_hasDerivAt_le`,
     `ODE.sub_integral_exp_neg_integral_le_sqrt_of_hasDerivAt_ge`.
   - Constant `p : ℝ`: `ODE.sqrt_le_of_hasDerivAt_le_mul_add_mul_sqrt`,
     `ODE.le_sq_of_hasDerivAt_le_mul_add_mul_sqrt`, `ODE.sub_integral_le_sqrt_of_hasDerivAt_ge`,
     `ODE.max_zero_sq_le_of_hasDerivAt_ge`, together with forward-ray `[a, ∞)` extensions
     `ODE.sqrt_le_of_hasDerivAt_le_mul_add_mul_sqrt_Ici` and
     `ODE.sub_integral_le_sqrt_of_hasDerivAt_ge_Ici`.
3. **Strictly positive (`0 < y`, signed `q` allowed) Petrovitsch comparison**:
   - Time-varying `p`: `ODE.sqrt_le_exp_integral_add_integral_of_pos`,
     `ODE.exp_integral_add_integral_le_sqrt_of_pos`.
   - Constant `p`: `ODE.sqrt_le_of_hasDerivAt_le_of_pos`, `ODE.le_sqrt_of_hasDerivAt_ge_of_pos`,
     `ODE.max_zero_sq_le_of_hasDerivAt_ge_of_pos`, `ODE.sqrt_eq_of_hasDerivAt_eq_of_pos`,
     `ODE.eq_sq_of_hasDerivAt_eq_of_pos`.
4. **Positivity propagation and zero-trapping**:
   - `ODE.pos_of_hasDerivAt_ge_of_sub_integral_pos`, `ODE.eq_zero_of_hasDerivAt_le_two_mul`.
5. **Exact model profiles, equality witnesses, finite-time extinction, and sharpness
   counterexamples**:
   - `ODE.petrovitschUpperProfile`, `ODE.petrovitschLowerProfile`, and their evaluation/calculus
     APIs.
   - `ODE.petrovitsch_upper_equality_witness`, `ODE.petrovitsch_lower_equality_witness`,
     `ODE.petrovitsch_extinction_witness`, `ODE.petrovitsch_omitted_max_zero_counterexample`,
     `ODE.petrovitsch_signed_q_counterexample`, `ODE.petrovitsch_signed_q_pos_witness`,
     `ODE.petrovitsch_pos_omitted_max_zero_counterexample`.

## Main declarations

* `ODE.le_mul_exp_integral_add_integral_of_hasDerivAt_le`
* `ODE.mul_exp_neg_integral_sub_integral_le_of_hasDerivAt_ge`
* `ODE.mul_exp_integral_add_integral_le_of_hasDerivAt_ge`
* `ODE.sqrt_le_exp_integral_add_integral_of_hasDerivAt_le`
* `ODE.sub_integral_exp_neg_integral_le_sqrt_of_hasDerivAt_ge`
* `ODE.sqrt_le_of_hasDerivAt_le_mul_add_mul_sqrt`
* `ODE.le_sq_of_hasDerivAt_le_mul_add_mul_sqrt`
* `ODE.sub_integral_le_sqrt_of_hasDerivAt_ge`
* `ODE.max_zero_sq_le_of_hasDerivAt_ge`
* `ODE.sqrt_le_of_hasDerivAt_le_mul_add_mul_sqrt_Ici`
* `ODE.sub_integral_le_sqrt_of_hasDerivAt_ge_Ici`
* `ODE.sqrt_le_exp_integral_add_integral_of_pos`
* `ODE.exp_integral_add_integral_le_sqrt_of_pos`
* `ODE.sqrt_le_of_hasDerivAt_le_of_pos`
* `ODE.le_sqrt_of_hasDerivAt_ge_of_pos`
* `ODE.max_zero_sq_le_of_hasDerivAt_ge_of_pos`
* `ODE.sqrt_eq_of_hasDerivAt_eq_of_pos`
* `ODE.eq_sq_of_hasDerivAt_eq_of_pos`
* `ODE.pos_of_hasDerivAt_ge_of_sub_integral_pos`
* `ODE.eq_zero_of_hasDerivAt_le_two_mul`
* `ODE.petrovitschUpperProfile`, `ODE.petrovitschLowerProfile`
* `ODE.petrovitsch_upper_equality_witness`, `ODE.petrovitsch_lower_equality_witness`
* `ODE.petrovitsch_extinction_witness`, `ODE.petrovitsch_omitted_max_zero_counterexample`
* `ODE.petrovitsch_signed_q_counterexample`, `ODE.petrovitsch_signed_q_pos_witness`
* `ODE.petrovitsch_pos_omitted_max_zero_counterexample`

## References

* Giacomo Albi, Michael Herty, Dante Kalise, Chiara Segala, *Moment-Driven Predictive Control of
  Mean-Field Collective Dynamics*, arXiv:2101.01970 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ODE

/-! ### Local primitive and integrating-factor helpers -/

section Helpers

private lemma continuousOn_primitive_Icc_of_ii {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf_int : IntervalIntegrable f volume a b) :
    ContinuousOn (fun r ↦ ∫ s in a..r, f s) (Icc a b) := by
  simpa only [uIcc_of_le hab] using
    (intervalIntegral.continuousOn_primitive_interval' hf_int left_mem_uIcc)

private lemma hasDerivAt_primitive_Ioo_of_ii {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Ioo a b)) (hf_int : IntervalIntegrable f volume a b)
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun x ↦ ∫ s in a..x, f s) (f r) r := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact hf_int.mono_set (uIcc_subset_uIcc_left (by
      simpa only [uIcc_of_le hab] using Ioo_subset_Icc_self hr))
  · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hf_cont r hr
  · exact hf_cont.continuousAt (isOpen_Ioo.mem_nhds hr)

private lemma intervalIntegrable_sub_of_ii {a b : ℝ} {p : ℝ → ℝ}
    (hp_int : IntervalIntegrable p volume a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ s ∈ uIcc a t, ∫ τ in a..t, p τ = (∫ τ in a..s, p τ) + ∫ τ in s..t, p τ := by
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hsub1 : uIcc a s ⊆ uIcc a b := by
    rw [uIcc_of_le hs.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc le_rfl (hs.2.trans ht.2)
  have hsub2 : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hs.2, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc hs.1 ht.2
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hp_int.mono_set hsub1) (hp_int.mono_set hsub2)).symm

private lemma exp_primitive_mul_integral_eq {a t : ℝ} {p g : ℝ → ℝ}
    (ht : a ≤ t) (hp_int : IntervalIntegrable p volume a t) (c : ℝ) :
    Real.exp (c * ∫ τ in a..t, p τ) *
        ∫ s in a..t, Real.exp (-c * ∫ τ in a..s, p τ) * g s =
      ∫ s in a..t, g s * Real.exp (c * ∫ τ in s..t, p τ) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hadj := intervalIntegrable_sub_of_ii hp_int ⟨ht, le_rfl⟩ s hs
  have hexp : Real.exp (c * ∫ τ in a..t, p τ) * Real.exp (-c * ∫ τ in a..s, p τ) =
      Real.exp (c * ∫ τ in s..t, p τ) := by
    rw [← Real.exp_add]
    congr 1
    rw [hadj]
    ring
  calc Real.exp (c * ∫ τ in a..t, p τ) * (Real.exp (-c * ∫ τ in a..s, p τ) * g s)
      = g s * (Real.exp (c * ∫ τ in a..t, p τ) * Real.exp (-c * ∫ τ in a..s, p τ)) := by ring
    _ = g s * Real.exp (c * ∫ τ in s..t, p τ) := by rw [hexp]

private lemma intervalIntegrable_mul_exp_tail {a b : ℝ} {p h : ℝ → ℝ}
    (hp_int : IntervalIntegrable p volume a b) (hh_int : IntervalIntegrable h volume a b)
    (c : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ h s * Real.exp (c * ∫ τ in s..t, p τ)) volume a t := by
  have hsub_at : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Icc_subset_Icc_right ht.2
  have hp_at : IntervalIntegrable p volume a t := hp_int.mono_set hsub_at
  have hh_at : IntervalIntegrable h volume a t := hh_int.mono_set hsub_at
  have hP_cont : ContinuousOn (fun s ↦ ∫ τ in a..s, p τ) (uIcc a t) :=
    uIcc_of_le ht.1 ▸ continuousOn_primitive_Icc_of_ii ht.1 hp_at
  have hker_cont : ContinuousOn
      (fun s ↦ Real.exp (c * ((∫ τ in a..t, p τ) - ∫ τ in a..s, p τ))) (uIcc a t) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (continuousOn_const.sub hP_cont))
  refine (hh_at.mul_continuousOn hker_cont).congr ?_
  intro s hs
  rw [uIoc_of_le ht.1] at hs
  have hadj := intervalIntegrable_sub_of_ii hp_at ⟨ht.1, le_rfl⟩ s
    (uIcc_of_le ht.1 ▸ Ioc_subset_Icc_self hs)
  have hsub_eq : (∫ τ in a..t, p τ) - ∫ τ in a..s, p τ = ∫ τ in s..t, p τ := by linarith
  dsimp only
  rw [hsub_eq]

private lemma exp_primitive_conv_spec {a t : ℝ} {p g : ℝ → ℝ}
    (ht : a ≤ t) (hp_cont : ContinuousOn p (Ioo a t)) (hp_int : IntervalIntegrable p volume a t)
    (hg_cont : ContinuousOn g (Ioo a t)) (hg_int : IntervalIntegrable g volume a t) (c : ℝ) :
    ∃ J : ℝ → ℝ, ContinuousOn J (Icc a t) ∧ J a = 0 ∧
      (∀ r ∈ Ioo a t, HasDerivAt J (c * p r * J r + g r) r) ∧
      J t = ∫ s in a..t, g s * Real.exp (c * ∫ τ in s..t, p τ) := by
  let P : ℝ → ℝ := fun r ↦ ∫ s in a..r, p s
  let J : ℝ → ℝ := fun r ↦ Real.exp (c * P r) * ∫ s in a..r, Real.exp (-c * P s) * g s
  have hP_cont : ContinuousOn P (Icc a t) := continuousOn_primitive_Icc_of_ii ht hp_int
  have hP_deriv : ∀ r ∈ Ioo a t, HasDerivAt P (p r) r :=
    fun r hr ↦ hasDerivAt_primitive_Ioo_of_ii ht hp_cont hp_int hr
  let k : ℝ → ℝ := fun s ↦ Real.exp (-c * P s) * g s
  have hk_cont : ContinuousOn k (Ioo a t) :=
    (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hP_cont.mono Ioo_subset_Icc_self))).mul hg_cont
  have hk_int : IntervalIntegrable k volume a t := by
    have hker : ContinuousOn (fun s ↦ Real.exp (-c * P s)) (uIcc a t) := by
      rw [uIcc_of_le ht]
      exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hP_cont)
    exact hg_int.continuousOn_mul hker
  have hK_cont : ContinuousOn (fun r ↦ ∫ s in a..r, k s) (Icc a t) :=
    continuousOn_primitive_Icc_of_ii ht hk_int
  have hK_deriv : ∀ r ∈ Ioo a t, HasDerivAt (fun r ↦ ∫ s in a..r, k s) (k r) r :=
    fun r hr ↦ hasDerivAt_primitive_Ioo_of_ii ht hk_cont hk_int hr
  refine ⟨J, (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hP_cont)).mul hK_cont,
    by simp [J], fun r hr ↦ ?_, exp_primitive_mul_integral_eq ht hp_int c⟩
  have h1 : HasDerivAt (fun x ↦ Real.exp (c * P x)) (c * p r * Real.exp (c * P r)) r := by
    simpa only [mul_comm, mul_assoc] using ((hP_deriv r hr).const_mul c).exp
  refine (h1.mul (hK_deriv r hr)).congr_deriv ?_
  have hexp_cancel : Real.exp (c * P r) * Real.exp (-c * P r) = 1 := by
    rw [← Real.exp_add]; simp [neg_mul]
  dsimp only [J, k]
  linear_combination g r * hexp_cancel

end Helpers

/-! ### Inhomogeneous linear differential inequalities -/

section InhomogeneousLinear

/-- **Upper inhomogeneous linear differential inequality on `[a, b]`** (extending
`TauCeti.le_mul_exp_integral_of_deriv_le_mul`).
If `u` is continuous on `[a, b]`, differentiable with derivative `u'` on `(a, b)`, `p` and `g` are
continuous on `(a, b)` and interval integrable on `a..b`, and `u' t ≤ p t * u t + g t` on `(a, b)`,
then for every `t ∈ Icc a b`,
`u t ≤ u a * Real.exp (∫ s in a..t, p s) + ∫ s in a..t, g s * Real.exp (∫ τ in s..t, p τ)`. -/
theorem le_mul_exp_integral_add_integral_of_hasDerivAt_le {a b : ℝ} {u u' p g : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hp_cont : ContinuousOn p (Ioo a b)) (hp_int : IntervalIntegrable p volume a b)
    (hg_cont : ContinuousOn g (Ioo a b)) (hg_int : IntervalIntegrable g volume a b)
    (hineq : ∀ t ∈ Ioo a b, u' t ≤ p t * u t + g t) :
    ∀ t ∈ Icc a b,
      u t ≤ u a * Real.exp (∫ s in a..t, p s) + ∫ s in a..t, g s * Real.exp (∫ τ in s..t, p τ) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  have hsub_Icc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hsub_Ioo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have hsub_uIcc : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact hsub_Icc
  have hp_at := hp_int.mono_set hsub_uIcc
  obtain ⟨J, hJ_cont, hJa, hJ_deriv, hJt⟩ := exp_primitive_conv_spec ht.1 (hp_cont.mono hsub_Ioo)
    hp_at (hg_cont.mono hsub_Ioo) (hg_int.mono_set hsub_uIcc) 1
  have hw_le : (u t - J t) ≤ (u a - J a) * Real.exp (∫ s in a..t, p s) :=
    TauCeti.le_mul_exp_integral_of_deriv_le_mul ht.1 ((hu_cont.mono hsub_Icc).fun_sub hJ_cont)
      (hp_cont.mono hsub_Ioo) hp_at
      (fun r hr ↦ (hu' r (hsub_Ioo hr)).fun_sub (hJ_deriv r hr))
      (fun r hr ↦ by have h := hineq r (hsub_Ioo hr); linarith)
  simp only [one_mul] at hJt
  rw [hJa, sub_zero] at hw_le
  linarith [hw_le, hJt]

/-- **Lower inhomogeneous linear differential inequality on `[a, b]`** (extending
`TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg`).
If `u` is continuous on `[a, b]`, differentiable with derivative `u'` on `(a, b)`, `p` and `g` are
continuous on `(a, b)` and interval integrable on `a..b`, and `-p t * u t - g t ≤ u' t` on
`(a, b)`, then for every `t ∈ Icc a b`,
`u a * Real.exp (-∫ s in a..t, p s) - ∫ s in a..t, g s * Real.exp (-∫ τ in s..t, p τ) ≤ u t`. -/
theorem mul_exp_neg_integral_sub_integral_le_of_hasDerivAt_ge {a b : ℝ} {u u' p g : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hp_cont : ContinuousOn p (Ioo a b)) (hp_int : IntervalIntegrable p volume a b)
    (hg_cont : ContinuousOn g (Ioo a b)) (hg_int : IntervalIntegrable g volume a b)
    (hineq : ∀ t ∈ Ioo a b, -p t * u t - g t ≤ u' t) :
    ∀ t ∈ Icc a b,
      u a * Real.exp (-∫ s in a..t, p s) -
        ∫ s in a..t, g s * Real.exp (-∫ τ in s..t, p τ) ≤ u t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · simp
  have hsub_Icc : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hsub_Ioo : Ioo a t ⊆ Ioo a b := Ioo_subset_Ioo_right ht.2
  have hsub_uIcc : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]; exact hsub_Icc
  have hp_at := hp_int.mono_set hsub_uIcc
  obtain ⟨J, hJ_cont, hJa, hJ_deriv, hJt⟩ := exp_primitive_conv_spec ht.1 (hp_cont.mono hsub_Ioo)
    hp_at (hg_cont.mono hsub_Ioo) (hg_int.mono_set hsub_uIcc) (-1)
  have hw_le : (u a + J a) * Real.exp (-∫ s in a..t, p s) ≤ u t + J t :=
    TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
      ((hu_cont.mono hsub_Icc).fun_add hJ_cont) (hp_cont.mono hsub_Ioo) hp_at
      (fun r hr ↦ (hu' r (hsub_Ioo hr)).fun_add (hJ_deriv r hr))
      (fun r hr ↦ by have h := hineq r (hsub_Ioo hr); linarith)
  simp only [neg_one_mul] at hJt
  rw [hJa, add_zero] at hw_le
  linarith [hw_le, hJt]

/-- **Signed lower inhomogeneous linear differential inequality on `[a, b]`**.
If `u` is continuous on `[a, b]`, differentiable with derivative `u'` on `(a, b)`, `p` and `g` are
continuous on `(a, b)` and interval integrable on `a..b`, and `p t * u t + g t ≤ u' t` on `(a, b)`,
then for every `t ∈ Icc a b`,
`u a * Real.exp (∫ s in a..t, p s) + ∫ s in a..t, g s * Real.exp (∫ τ in s..t, p τ) ≤ u t`. -/
theorem mul_exp_integral_add_integral_le_of_hasDerivAt_ge {a b : ℝ} {u u' p g : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hp_cont : ContinuousOn p (Ioo a b)) (hp_int : IntervalIntegrable p volume a b)
    (hg_cont : ContinuousOn g (Ioo a b)) (hg_int : IntervalIntegrable g volume a b)
    (hineq : ∀ t ∈ Ioo a b, p t * u t + g t ≤ u' t) :
    ∀ t ∈ Icc a b,
      u a * Real.exp (∫ s in a..t, p s) + ∫ s in a..t, g s * Real.exp (∫ τ in s..t, p τ) ≤ u t := by
  have h := le_mul_exp_integral_add_integral_of_hasDerivAt_le (u := fun t ↦ -u t)
    (u' := fun t ↦ -u' t) (g := fun t ↦ -g t)
    hu_cont.fun_neg (fun t ht ↦ (hu' t ht).fun_neg) hp_cont hp_int hg_cont.fun_neg hg_int.neg
    (fun t ht ↦ by linarith [hineq t ht])
  intro t ht
  have ht_le := h t ht
  simp only [neg_mul, intervalIntegral.integral_neg] at ht_le
  linarith

end InhomogeneousLinear

/-! ### Petrovitsch comparison for nonnegative solutions (`0 ≤ y`, `0 ≤ q`) -/

section NonnegPetrovitsch

private lemma sqrt_eps_error_bound {y p q : ℝ} {ε : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) (hq : 0 ≤ q) :
    let r := Real.sqrt (y + ε ^ 2)
    0 < r ∧ -p * (ε ^ 2 / r) ≤ |p| * ε ∧ q * (Real.sqrt y / r) ≤ q := by
  intro r
  have hpos : 0 < y + ε ^ 2 := add_pos_of_nonneg_of_pos hy (sq_pos_of_pos hε)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hε_le : ε ≤ r := by
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ r := Real.sqrt_le_sqrt (le_add_of_nonneg_left hy)
  have hdiv_le : ε ^ 2 / r ≤ ε := by
    rw [div_le_iff₀ hr_pos]
    nlinarith [hε.le, hε_le]
  have hp_bound : -p * (ε ^ 2 / r) ≤ |p| * ε := by
    have h1 : -p * (ε ^ 2 / r) ≤ |p| * (ε ^ 2 / r) :=
      mul_le_mul_of_nonneg_right (neg_le_abs p) (div_nonneg (sq_nonneg ε) hr_pos.le)
    have h2 : |p| * (ε ^ 2 / r) ≤ |p| * ε :=
      mul_le_mul_of_nonneg_left hdiv_le (abs_nonneg p)
    exact h1.trans h2
  have hsqrt_le : Real.sqrt y / r ≤ 1 := by
    rw [div_le_one hr_pos]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hq_bound : q * (Real.sqrt y / r) ≤ q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt_le hq
  exact ⟨hr_pos, hp_bound, hq_bound⟩

private lemma sqrt_add_sq_regularization {a b : ℝ} {y y' : ℝ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t) :
    let r : ℝ → ℝ := fun s ↦ Real.sqrt (y s + ε ^ 2)
    ContinuousOn r (Icc a b) ∧ ∀ s ∈ Ioo a b, HasDerivAt r (y' s / (2 * r s)) s := by
  intro r
  refine ⟨(hy_cont.add continuousOn_const).sqrt, fun s hs ↦ ?_⟩
  have hpos : 0 < y s + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (hy_nn s (Ioo_subset_Icc_self hs)) (sq_pos_of_pos hε)
  refine ((Real.hasDerivAt_sqrt hpos.ne').comp s ((hy' s hs).add_const (ε ^ 2))).congr_deriv ?_
  dsimp only [r]
  ring

private lemma integral_eps_abs_add_eq {a b t c ε : ℝ} {p q : ℝ → ℝ}
    (hp_int : IntervalIntegrable p volume a b) (hq_int : IntervalIntegrable q volume a b)
    (ht : t ∈ Icc a b) :
    (∫ s in a..t, (|p s| * ε + q s) * Real.exp (c * ∫ τ in s..t, p τ)) =
      ε * (∫ s in a..t, |p s| * Real.exp (c * ∫ τ in s..t, p τ)) +
        ∫ s in a..t, q s * Real.exp (c * ∫ τ in s..t, p τ) := by
  have hC_int := intervalIntegrable_mul_exp_tail hp_int hp_int.abs c ht
  have hq_exp_int := intervalIntegrable_mul_exp_tail hp_int hq_int c ht
  have hcongr : (fun s ↦ (|p s| * ε + q s) * Real.exp (c * ∫ τ in s..t, p τ)) =
      fun s ↦ ε * (|p s| * Real.exp (c * ∫ τ in s..t, p τ)) +
        q s * Real.exp (c * ∫ τ in s..t, p τ) := by
    ext s; ring
  rw [hcongr, intervalIntegral.integral_add (hC_int.const_mul ε) hq_exp_int,
    intervalIntegral.integral_const_mul]

/-- **Time-varying upper Petrovitsch comparison for nonnegative solutions (`0 ≤ y`, `0 ≤ q`)**.
If `y` is continuous and nonnegative on `[a, b]`, differentiable with derivative `y'` on `(a, b)`,
`p` and `q` are continuous on `(a, b)` and interval integrable on `a..b`, `0 ≤ q` on `(a, b)`,
and `y' t ≤ 2 * p t * y t + 2 * q t * Real.sqrt (y t)` on `(a, b)`, then for all `t ∈ Icc a b`,
`Real.sqrt (y t) ≤ Real.sqrt (y a) * Real.exp (∫ s in a..t, p s) +`
`∫ s in a..t, q s * Real.exp (∫ τ in s..t, p τ)`. -/
theorem sqrt_le_exp_integral_add_integral_of_hasDerivAt_le {a b : ℝ} {y y' p q : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hp_cont : ContinuousOn p (Ioo a b)) (hp_int : IntervalIntegrable p volume a b)
    (hq_nn : ∀ t ∈ Ioo a b, 0 ≤ q t) (hq_cont : ContinuousOn q (Ioo a b))
    (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, y' t ≤ 2 * p t * y t + 2 * q t * Real.sqrt (y t)) :
    ∀ t ∈ Icc a b,
      Real.sqrt (y t) ≤
        Real.sqrt (y a) * Real.exp (∫ s in a..t, p s) +
          ∫ s in a..t, q s * Real.exp (∫ τ in s..t, p τ) := by
  intro t ht
  let C : ℝ := ∫ s in a..t, |p s| * Real.exp (∫ τ in s..t, p τ)
  have hε_bound : ∀ ε > 0, Real.sqrt (y t) ≤
      Real.sqrt (y a + ε ^ 2) * Real.exp (∫ s in a..t, p s) + ε * C +
        ∫ s in a..t, q s * Real.exp (∫ τ in s..t, p τ) := by
    intro ε hε
    let r : ℝ → ℝ := fun s ↦ Real.sqrt (y s + ε ^ 2)
    obtain ⟨hr_cont, hr'⟩ := sqrt_add_sq_regularization hε hy_nn hy_cont hy'
    have hr_ineq : ∀ s ∈ Ioo a b, y' s / (2 * r s) ≤ p s * r s + (|p s| * ε + q s) := by
      intro s hs
      obtain ⟨hr_pos, hp_err, hq_err⟩ :=
        sqrt_eps_error_bound (p := p s) hε (hy_nn s (Ioo_subset_Icc_self hs)) (hq_nn s hs)
      have hr_ne : r s ≠ 0 := hr_pos.ne'
      have hr_sq : r s ^ 2 = y s + ε ^ 2 :=
        Real.sq_sqrt (by linarith [hy_nn s (Ioo_subset_Icc_self hs), sq_nonneg ε])
      rw [div_le_iff₀ (by positivity : 0 < 2 * r s)]
      have h1 : y' s ≤ 2 * p s * (r s ^ 2 - ε ^ 2) + 2 * q s * Real.sqrt (y s) := by
        rw [hr_sq, add_sub_cancel_right]; exact hineq s hs
      have h2 : (2 * p s * (r s ^ 2 - ε ^ 2) + 2 * q s * Real.sqrt (y s)) =
          (p s * r s + (-p s * (ε ^ 2 / r s) + q s * (Real.sqrt (y s) / r s))) * (2 * r s) := by
        field_simp [hr_ne]; ring
      have h4 : (p s * r s + (-p s * (ε ^ 2 / r s) + q s * (Real.sqrt (y s) / r s))) * (2 * r s) ≤
          (p s * r s + (|p s| * ε + q s)) * (2 * r s) :=
        mul_le_mul_of_nonneg_right (by linarith [hp_err, hq_err]) (by positivity)
      exact (h1.trans_eq h2).trans h4
    have hlin := le_mul_exp_integral_add_integral_of_hasDerivAt_le hr_cont hr' hp_cont hp_int
      ((hp_cont.abs.fun_mul continuousOn_const).fun_add hq_cont)
      ((hp_int.abs.mul_const ε).add hq_int) hr_ineq t ht
    have hsplit : (∫ s in a..t, (|p s| * ε + q s) * Real.exp (∫ τ in s..t, p τ)) =
        ε * C + ∫ s in a..t, q s * Real.exp (∫ τ in s..t, p τ) := by
      simpa only [one_mul] using integral_eps_abs_add_eq (c := 1) (ε := ε) hp_int hq_int ht
    have hsqrt_le : Real.sqrt (y t) ≤ r t :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    linarith [hsqrt_le, hlin, hsplit]
  have htend : Tendsto
      (fun ε : ℝ ↦ Real.sqrt (y a + ε ^ 2) * Real.exp (∫ s in a..t, p s) + ε * C +
        ∫ s in a..t, q s * Real.exp (∫ τ in s..t, p τ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (y a) * Real.exp (∫ s in a..t, p s) +
        ∫ s in a..t, q s * Real.exp (∫ τ in s..t, p τ))) := by
    have hcont : Continuous (fun ε : ℝ ↦
        Real.sqrt (y a + ε ^ 2) * Real.exp (∫ s in a..t, p s) + ε * C +
          ∫ s in a..t, q s * Real.exp (∫ τ in s..t, p τ)) := by fun_prop
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_mul] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)

/-- **Time-varying lower Petrovitsch comparison for nonnegative solutions (`0 ≤ y`, `0 ≤ q`)**.
If `y` is continuous and nonnegative on `[a, b]`, differentiable with derivative `y'` on `(a, b)`,
`p` and `q` are continuous on `(a, b)` and interval integrable on `a..b`, `0 ≤ q` on `(a, b)`,
and `-2 * p t * y t - 2 * q t * Real.sqrt (y t) ≤ y' t` on `(a, b)`, then for all `t ∈ Icc a b`,
`Real.sqrt (y a) * Real.exp (-∫ s in a..t, p s) -`
`∫ s in a..t, q s * Real.exp (-∫ τ in s..t, p τ) ≤ Real.sqrt (y t)`. -/
theorem sub_integral_exp_neg_integral_le_sqrt_of_hasDerivAt_ge {a b : ℝ} {y y' p q : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hp_cont : ContinuousOn p (Ioo a b)) (hp_int : IntervalIntegrable p volume a b)
    (hq_nn : ∀ t ∈ Ioo a b, 0 ≤ q t) (hq_cont : ContinuousOn q (Ioo a b))
    (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, -2 * p t * y t - 2 * q t * Real.sqrt (y t) ≤ y' t) :
    ∀ t ∈ Icc a b,
      Real.sqrt (y a) * Real.exp (-∫ s in a..t, p s) -
          ∫ s in a..t, q s * Real.exp (-∫ τ in s..t, p τ) ≤
        Real.sqrt (y t) := by
  intro t ht
  let C : ℝ := ∫ s in a..t, |p s| * Real.exp (-∫ τ in s..t, p τ)
  have hε_bound : ∀ ε > 0,
      Real.sqrt (y a) * Real.exp (-∫ s in a..t, p s) - ε * C -
          ∫ s in a..t, q s * Real.exp (-∫ τ in s..t, p τ) ≤
        Real.sqrt (y t + ε ^ 2) := by
    intro ε hε
    let r : ℝ → ℝ := fun s ↦ Real.sqrt (y s + ε ^ 2)
    obtain ⟨hr_cont, hr'⟩ := sqrt_add_sq_regularization hε hy_nn hy_cont hy'
    have hr_ineq : ∀ s ∈ Ioo a b, -p s * r s - (|p s| * ε + q s) ≤ y' s / (2 * r s) := by
      intro s hs
      obtain ⟨hr_pos, hp_err, hq_err⟩ :=
        sqrt_eps_error_bound (p := p s) hε (hy_nn s (Ioo_subset_Icc_self hs)) (hq_nn s hs)
      have hr_ne : r s ≠ 0 := hr_pos.ne'
      have hr_sq : r s ^ 2 = y s + ε ^ 2 :=
        Real.sq_sqrt (by linarith [hy_nn s (Ioo_subset_Icc_self hs), sq_nonneg ε])
      rw [le_div_iff₀ (by positivity : 0 < 2 * r s)]
      have h1 : -2 * p s * (r s ^ 2 - ε ^ 2) - 2 * q s * Real.sqrt (y s) ≤ y' s := by
        rw [hr_sq, add_sub_cancel_right]; exact hineq s hs
      have h4 : (-p s * r s - (|p s| * ε + q s)) * (2 * r s) ≤
          (-p s * r s + p s * (ε ^ 2 / r s) - q s * (Real.sqrt (y s) / r s)) * (2 * r s) :=
        mul_le_mul_of_nonneg_right (by linarith [hp_err, hq_err]) (by positivity)
      calc (-p s * r s - (|p s| * ε + q s)) * (2 * r s)
          ≤ (-p s * r s + p s * (ε ^ 2 / r s) - q s * (Real.sqrt (y s) / r s)) * (2 * r s) := h4
        _ = -2 * p s * (r s ^ 2 - ε ^ 2) - 2 * q s * Real.sqrt (y s) := by
            field_simp [hr_ne]; ring
        _ ≤ y' s := h1
    have hlin := mul_exp_neg_integral_sub_integral_le_of_hasDerivAt_ge hr_cont hr' hp_cont hp_int
      ((hp_cont.abs.fun_mul continuousOn_const).fun_add hq_cont)
      ((hp_int.abs.mul_const ε).add hq_int) hr_ineq t ht
    have hsplit : (∫ s in a..t, (|p s| * ε + q s) * Real.exp (-∫ τ in s..t, p τ)) =
        ε * C + ∫ s in a..t, q s * Real.exp (-∫ τ in s..t, p τ) := by
      simpa only [neg_one_mul] using integral_eps_abs_add_eq (c := -1) (ε := ε) hp_int hq_int ht
    have hmul_a : Real.sqrt (y a) * Real.exp (-∫ s in a..t, p s) ≤
        r a * Real.exp (-∫ s in a..t, p s) :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε)))
        (Real.exp_nonneg _)
    linarith [hmul_a, hlin, hsplit]
  have htend_lhs : Tendsto
      (fun ε : ℝ ↦ Real.sqrt (y a) * Real.exp (-∫ s in a..t, p s) - ε * C -
        ∫ s in a..t, q s * Real.exp (-∫ τ in s..t, p τ))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (y a) * Real.exp (-∫ s in a..t, p s) -
        ∫ s in a..t, q s * Real.exp (-∫ τ in s..t, p τ))) := by
    have hcont : Continuous (fun ε : ℝ ↦
        Real.sqrt (y a) * Real.exp (-∫ s in a..t, p s) - ε * C -
          ∫ s in a..t, q s * Real.exp (-∫ τ in s..t, p τ)) := by fun_prop
    simpa only [zero_mul, sub_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have htend_rhs : Tendsto (fun ε : ℝ ↦ Real.sqrt (y t + ε ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (y t))) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt (y t + ε ^ 2)) := by fun_prop
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)

/-- **Upper square-root Petrovitsch comparison for nonnegative solutions (`0 ≤ y`, `0 ≤ q`,
arbitrary `p : ℝ`)**.
If `y` is continuous and nonnegative on `[a, b]`, differentiable with derivative `y'` on `(a, b)`,
`q` is continuous on `(a, b)`, interval integrable on `a..b`, and nonnegative on `(a, b)`, and
`y' t ≤ 2 * p * y t + 2 * q t * Real.sqrt (y t)` on `(a, b)`, then for all `t ∈ Icc a b`,
`Real.sqrt (y t) ≤ Real.sqrt (y a) * Real.exp (p * (t - a)) +`
`∫ s in a..t, q s * Real.exp (p * (t - s))`. -/
theorem sqrt_le_of_hasDerivAt_le_mul_add_mul_sqrt {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_nn : ∀ t ∈ Ioo a b, 0 ≤ q t) (hq_cont : ContinuousOn q (Ioo a b))
    (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, y' t ≤ 2 * p * y t + 2 * q t * Real.sqrt (y t)) :
    ∀ t ∈ Icc a b,
      Real.sqrt (y t) ≤
        Real.sqrt (y a) * Real.exp (p * (t - a)) +
          ∫ s in a..t, q s * Real.exp (p * (t - s)) := by
  have h := sqrt_le_exp_integral_add_integral_of_hasDerivAt_le (p := fun _ ↦ p)
    hy_nn hy_cont hy' continuousOn_const intervalIntegrable_const hq_nn hq_cont hq_int hineq
  intro t ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ p] using h t ht

/-- **Squared upper Petrovitsch comparison for nonnegative solutions (`0 ≤ y`, `0 ≤ q`)**. -/
theorem le_sq_of_hasDerivAt_le_mul_add_mul_sqrt {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_nn : ∀ t ∈ Ioo a b, 0 ≤ q t) (hq_cont : ContinuousOn q (Ioo a b))
    (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, y' t ≤ 2 * p * y t + 2 * q t * Real.sqrt (y t)) :
    ∀ t ∈ Icc a b,
      y t ≤ (Real.sqrt (y a) * Real.exp (p * (t - a)) +
        ∫ s in a..t, q s * Real.exp (p * (t - s))) ^ 2 := by
  have h := sqrt_le_of_hasDerivAt_le_mul_add_mul_sqrt hy_nn hy_cont hy' hq_nn hq_cont hq_int hineq
  intro t ht
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (y t)) (h t ht) 2
  simpa only [Real.sq_sqrt (hy_nn t ht)] using hsq

/-- **Lower square-root Petrovitsch comparison for nonnegative solutions (`0 ≤ y`, `0 ≤ q`,
arbitrary `p : ℝ`)**. -/
theorem sub_integral_le_sqrt_of_hasDerivAt_ge {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_nn : ∀ t ∈ Ioo a b, 0 ≤ q t) (hq_cont : ContinuousOn q (Ioo a b))
    (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, -2 * p * y t - 2 * q t * Real.sqrt (y t) ≤ y' t) :
    ∀ t ∈ Icc a b,
      Real.sqrt (y a) * Real.exp (-p * (t - a)) -
          ∫ s in a..t, q s * Real.exp (-p * (t - s)) ≤
        Real.sqrt (y t) := by
  have h := sub_integral_exp_neg_integral_le_sqrt_of_hasDerivAt_ge (p := fun _ ↦ p)
    hy_nn hy_cont hy' continuousOn_const intervalIntegrable_const hq_nn hq_cont hq_int hineq
  intro t ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul, neg_mul, mul_comm _ p] using h t ht

/-- **Guarded squared lower Petrovitsch comparison for nonnegative solutions (`0 ≤ y`, `0 ≤ q`)**.
Clamping the lower square-root envelope by `max 0` is essential because the envelope may become
negative after extinction. -/
theorem max_zero_sq_le_of_hasDerivAt_ge {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_nn : ∀ t ∈ Ioo a b, 0 ≤ q t) (hq_cont : ContinuousOn q (Ioo a b))
    (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, -2 * p * y t - 2 * q t * Real.sqrt (y t) ≤ y' t) :
    ∀ t ∈ Icc a b,
      (max 0 (Real.sqrt (y a) * Real.exp (-p * (t - a)) -
        ∫ s in a..t, q s * Real.exp (-p * (t - s)))) ^ 2 ≤ y t := by
  have h := sub_integral_le_sqrt_of_hasDerivAt_ge hy_nn hy_cont hy' hq_nn hq_cont hq_int hineq
  intro t ht
  have hle : max 0 (Real.sqrt (y a) * Real.exp (-p * (t - a)) -
      ∫ s in a..t, q s * Real.exp (-p * (t - s))) ≤ Real.sqrt (y t) :=
    max_le (Real.sqrt_nonneg _) (h t ht)
  have hsq := pow_le_pow_left₀ (le_max_left _ _) hle 2
  simpa only [Real.sq_sqrt (hy_nn t ht)] using hsq

/-- **Forward-ray upper Petrovitsch comparison on `[a, ∞)` (`0 ≤ y`, `0 ≤ q`)**. -/
theorem sqrt_le_of_hasDerivAt_le_mul_add_mul_sqrt_Ici {a p : ℝ} {y y' q : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Ici a, 0 ≤ y t) (hy_cont : ContinuousOn y (Ici a))
    (hy' : ∀ t ∈ Ioi a, HasDerivAt y (y' t) t)
    (hq_nn : ∀ t ∈ Ioi a, 0 ≤ q t) (hq_cont : ContinuousOn q (Ioi a))
    (hq_int : ∀ t ∈ Ici a, IntervalIntegrable q volume a t)
    (hineq : ∀ t ∈ Ioi a, y' t ≤ 2 * p * y t + 2 * q t * Real.sqrt (y t)) :
    ∀ t ∈ Ici a,
      Real.sqrt (y t) ≤
        Real.sqrt (y a) * Real.exp (p * (t - a)) +
          ∫ s in a..t, q s * Real.exp (p * (t - s)) := by
  intro t ht
  exact sqrt_le_of_hasDerivAt_le_mul_add_mul_sqrt
    (fun s hs ↦ hy_nn s hs.1) (hy_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hy' s hs.1) (fun s hs ↦ hq_nn s hs.1)
    (hq_cont.mono Ioo_subset_Ioi_self) (hq_int t ht)
    (fun s hs ↦ hineq s hs.1) t (right_mem_Icc.mpr ht)

/-- **Forward-ray lower Petrovitsch comparison on `[a, ∞)` (`0 ≤ y`, `0 ≤ q`)**. -/
theorem sub_integral_le_sqrt_of_hasDerivAt_ge_Ici {a p : ℝ} {y y' q : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Ici a, 0 ≤ y t) (hy_cont : ContinuousOn y (Ici a))
    (hy' : ∀ t ∈ Ioi a, HasDerivAt y (y' t) t)
    (hq_nn : ∀ t ∈ Ioi a, 0 ≤ q t) (hq_cont : ContinuousOn q (Ioi a))
    (hq_int : ∀ t ∈ Ici a, IntervalIntegrable q volume a t)
    (hineq : ∀ t ∈ Ioi a, -2 * p * y t - 2 * q t * Real.sqrt (y t) ≤ y' t) :
    ∀ t ∈ Ici a,
      Real.sqrt (y a) * Real.exp (-p * (t - a)) -
          ∫ s in a..t, q s * Real.exp (-p * (t - s)) ≤
        Real.sqrt (y t) := by
  intro t ht
  exact sub_integral_le_sqrt_of_hasDerivAt_ge
    (fun s hs ↦ hy_nn s hs.1) (hy_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hy' s hs.1) (fun s hs ↦ hq_nn s hs.1)
    (hq_cont.mono Ioo_subset_Ioi_self) (hq_int t ht)
    (fun s hs ↦ hineq s hs.1) t (right_mem_Icc.mpr ht)

end NonnegPetrovitsch

/-! ### Petrovitsch comparison for strictly positive solutions (`0 < y`, signed `q`) -/

section PosPetrovitsch

private lemma hasDerivAt_sqrt_pos_of_hasDerivAt {y y' : ℝ → ℝ} {s : ℝ}
    (hy_pos : 0 < y s) (hy' : HasDerivAt y (y' s) s) :
    HasDerivAt (fun x ↦ Real.sqrt (y x)) (y' s / (2 * Real.sqrt (y s))) s := by
  refine ((Real.hasDerivAt_sqrt hy_pos.ne').comp s hy').congr_deriv ?_
  ring

/-- **Time-varying upper Petrovitsch comparison for strictly positive solutions (`0 < y`, signed
`q`)**. When `y` is strictly positive on `[a, b]`, no sign condition on `q` is needed. -/
theorem sqrt_le_exp_integral_add_integral_of_pos {a b : ℝ} {y y' p q : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Icc a b, 0 < y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hp_cont : ContinuousOn p (Ioo a b)) (hp_int : IntervalIntegrable p volume a b)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, y' t ≤ 2 * p t * y t + 2 * q t * Real.sqrt (y t)) :
    ∀ t ∈ Icc a b,
      Real.sqrt (y t) ≤
        Real.sqrt (y a) * Real.exp (∫ s in a..t, p s) +
          ∫ s in a..t, q s * Real.exp (∫ τ in s..t, p τ) := by
  refine le_mul_exp_integral_add_integral_of_hasDerivAt_le hy_cont.sqrt
    (fun t ht ↦ hasDerivAt_sqrt_pos_of_hasDerivAt (hy_pos t (Ioo_subset_Icc_self ht)) (hy' t ht))
    hp_cont hp_int hq_cont hq_int fun t ht ↦ ?_
  have hy_p := hy_pos t (Ioo_subset_Icc_self ht)
  have hsq : Real.sqrt (y t) ^ 2 = y t := Real.sq_sqrt hy_p.le
  rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (y t))]
  calc y' t ≤ 2 * p t * y t + 2 * q t * Real.sqrt (y t) := hineq t ht
    _ = 2 * p t * (Real.sqrt (y t) ^ 2) + 2 * q t * Real.sqrt (y t) := by rw [hsq]
    _ = (p t * Real.sqrt (y t) + q t) * (2 * Real.sqrt (y t)) := by ring

/-- **Time-varying lower Petrovitsch comparison for strictly positive solutions (`0 < y`, signed
`q`)**. When `y` is strictly positive on `[a, b]`, no sign condition on `q` is needed. -/
theorem exp_integral_add_integral_le_sqrt_of_pos {a b : ℝ} {y y' p q : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Icc a b, 0 < y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hp_cont : ContinuousOn p (Ioo a b)) (hp_int : IntervalIntegrable p volume a b)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, 2 * p t * y t + 2 * q t * Real.sqrt (y t) ≤ y' t) :
    ∀ t ∈ Icc a b,
      Real.sqrt (y a) * Real.exp (∫ s in a..t, p s) +
          ∫ s in a..t, q s * Real.exp (∫ τ in s..t, p τ) ≤
        Real.sqrt (y t) := by
  refine mul_exp_integral_add_integral_le_of_hasDerivAt_ge hy_cont.sqrt
    (fun t ht ↦ hasDerivAt_sqrt_pos_of_hasDerivAt (hy_pos t (Ioo_subset_Icc_self ht)) (hy' t ht))
    hp_cont hp_int hq_cont hq_int fun t ht ↦ ?_
  have hy_p := hy_pos t (Ioo_subset_Icc_self ht)
  have hsq : Real.sqrt (y t) ^ 2 = y t := Real.sq_sqrt hy_p.le
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (y t))]
  calc (p t * Real.sqrt (y t) + q t) * (2 * Real.sqrt (y t))
      = 2 * p t * (Real.sqrt (y t) ^ 2) + 2 * q t * Real.sqrt (y t) := by ring
    _ = 2 * p t * y t + 2 * q t * Real.sqrt (y t) := by rw [hsq]
    _ ≤ y' t := hineq t ht

/-- **Upper square-root Petrovitsch comparison for strictly positive solutions (`0 < y`, signed
`q`)**. -/
theorem sqrt_le_of_hasDerivAt_le_of_pos {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Icc a b, 0 < y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, y' t ≤ 2 * p * y t + 2 * q t * Real.sqrt (y t)) :
    ∀ t ∈ Icc a b,
      Real.sqrt (y t) ≤
        Real.sqrt (y a) * Real.exp (p * (t - a)) +
          ∫ s in a..t, q s * Real.exp (p * (t - s)) := by
  have h := sqrt_le_exp_integral_add_integral_of_pos (p := fun _ ↦ p)
    hy_pos hy_cont hy' continuousOn_const intervalIntegrable_const hq_cont hq_int hineq
  intro t ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ p] using h t ht

/-- **Lower square-root Petrovitsch comparison for strictly positive solutions (`0 < y`, signed
`q`)**. -/
theorem le_sqrt_of_hasDerivAt_ge_of_pos {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Icc a b, 0 < y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, 2 * p * y t + 2 * q t * Real.sqrt (y t) ≤ y' t) :
    ∀ t ∈ Icc a b,
      Real.sqrt (y a) * Real.exp (p * (t - a)) +
          ∫ s in a..t, q s * Real.exp (p * (t - s)) ≤
        Real.sqrt (y t) := by
  have h := exp_integral_add_integral_le_sqrt_of_pos (p := fun _ ↦ p)
    hy_pos hy_cont hy' continuousOn_const intervalIntegrable_const hq_cont hq_int hineq
  intro t ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm _ p] using h t ht

/-- **Guarded squared lower Petrovitsch comparison for strictly positive solutions (`0 < y`, signed
`q`)**. Even when `y > 0` everywhere, `max 0` remains essential because a negative forcing `q` can
drive the lower envelope below zero. -/
theorem max_zero_sq_le_of_hasDerivAt_ge_of_pos {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Icc a b, 0 < y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, 2 * p * y t + 2 * q t * Real.sqrt (y t) ≤ y' t) :
    ∀ t ∈ Icc a b,
      (max 0 (Real.sqrt (y a) * Real.exp (p * (t - a)) +
        ∫ s in a..t, q s * Real.exp (p * (t - s)))) ^ 2 ≤ y t := by
  have h := le_sqrt_of_hasDerivAt_ge_of_pos hy_pos hy_cont hy' hq_cont hq_int hineq
  intro t ht
  have hle : max 0 (Real.sqrt (y a) * Real.exp (p * (t - a)) +
      ∫ s in a..t, q s * Real.exp (p * (t - s))) ≤ Real.sqrt (y t) :=
    max_le (Real.sqrt_nonneg _) (h t ht)
  have hsq := pow_le_pow_left₀ (le_max_left _ _) hle 2
  simpa only [Real.sq_sqrt (hy_pos t ht).le] using hsq

/-- **Exact square-root representation for strictly positive solutions of
`y'(t) = 2 * p * y(t) + 2 * q(t) * √(y(t))`** (signed `q` allowed). -/
theorem sqrt_eq_of_hasDerivAt_eq_of_pos {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Icc a b, 0 < y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_int : IntervalIntegrable q volume a b)
    (heq : ∀ t ∈ Ioo a b, y' t = 2 * p * y t + 2 * q t * Real.sqrt (y t)) :
    ∀ t ∈ Icc a b,
      Real.sqrt (y t) =
        Real.sqrt (y a) * Real.exp (p * (t - a)) +
          ∫ s in a..t, q s * Real.exp (p * (t - s)) := by
  have hle := sqrt_le_of_hasDerivAt_le_of_pos hy_pos hy_cont hy' hq_cont hq_int
    (fun t ht ↦ (heq t ht).le)
  have hge := le_sqrt_of_hasDerivAt_ge_of_pos hy_pos hy_cont hy' hq_cont hq_int
    (fun t ht ↦ (heq t ht).ge)
  exact fun t ht ↦ le_antisymm (hle t ht) (hge t ht)

/-- **Exact squared representation for strictly positive solutions of
`y'(t) = 2 * p * y(t) + 2 * q(t) * √(y(t))`** (signed `q` allowed). -/
theorem eq_sq_of_hasDerivAt_eq_of_pos {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_pos : ∀ t ∈ Icc a b, 0 < y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_cont : ContinuousOn q (Ioo a b)) (hq_int : IntervalIntegrable q volume a b)
    (heq : ∀ t ∈ Ioo a b, y' t = 2 * p * y t + 2 * q t * Real.sqrt (y t)) :
    ∀ t ∈ Icc a b,
      y t = (Real.sqrt (y a) * Real.exp (p * (t - a)) +
        ∫ s in a..t, q s * Real.exp (p * (t - s))) ^ 2 := by
  have h := sqrt_eq_of_hasDerivAt_eq_of_pos hy_pos hy_cont hy' hq_cont hq_int heq
  intro t ht
  rw [← h t ht, Real.sq_sqrt (hy_pos t ht).le]

end PosPetrovitsch

/-! ### Positivity propagation and homogeneous zero-trapping -/

section PositivityAndZeroTrap

/-- **Positivity propagation from the lower Petrovitsch envelope**.
If `y ≥ 0` satisfies `-2 * p * y - 2 * q * √y ≤ y'` with `q ≥ 0` on `(a, b)`, then `0 < y t`
at every `t ∈ Icc a b` where the lower square-root envelope
`√(y a) * Real.exp (-p * (t - a)) - ∫ s in a..t, q s * Real.exp (-p * (t - s))` is strictly
positive. -/
theorem pos_of_hasDerivAt_ge_of_sub_integral_pos {a b p : ℝ} {y y' q : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hq_nn : ∀ t ∈ Ioo a b, 0 ≤ q t) (hq_cont : ContinuousOn q (Ioo a b))
    (hq_int : IntervalIntegrable q volume a b)
    (hineq : ∀ t ∈ Ioo a b, -2 * p * y t - 2 * q t * Real.sqrt (y t) ≤ y' t)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hpos : 0 < Real.sqrt (y a) * Real.exp (-p * (t - a)) -
      ∫ s in a..t, q s * Real.exp (-p * (t - s))) :
    0 < y t := by
  have hlow := max_zero_sq_le_of_hasDerivAt_ge hy_nn hy_cont hy' hq_nn hq_cont hq_int hineq t ht
  rw [max_eq_right hpos.le] at hlow
  exact lt_of_lt_of_le (sq_pos_of_pos hpos) hlow

/-- **Homogeneous zero-trapping (`q = 0`)**: if `0 ≤ y` on `[a, b]`, `y a = 0`, and
`y' t ≤ 2 * p * y t` on `(a, b)`, then `y` vanishes identically on `[a, b]` (in sharp contrast to
`q > 0`, where `y(t) = (∫_a^t q(s) exp(p(t-s)) ds)^2` can escape `0`). -/
theorem eq_zero_of_hasDerivAt_le_two_mul {a b p : ℝ} {y y' : ℝ → ℝ}
    (hy_nn : ∀ t ∈ Icc a b, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc a b))
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t) (hy_a : y a = 0)
    (hineq : ∀ t ∈ Ioo a b, y' t ≤ 2 * p * y t) :
    ∀ t ∈ Icc a b, y t = 0 := by
  have hle := le_sq_of_hasDerivAt_le_mul_add_mul_sqrt (q := fun _ ↦ 0) hy_nn hy_cont hy'
    (fun _ _ ↦ le_rfl) continuousOn_const intervalIntegrable_const
    (fun t ht ↦ by simpa only [zero_mul, mul_zero, add_zero] using hineq t ht)
  intro t ht
  have h0 : y t ≤ 0 := by
    simpa only [hy_a, Real.sqrt_zero, zero_mul, intervalIntegral.integral_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hle t ht
  exact le_antisymm h0 (hy_nn t ht)

end PositivityAndZeroTrap

/-! ### Explicit model profiles, equality witnesses, and sharpness counterexamples -/

section Witnesses

/-- Exact upper Petrovitsch model square-root profile
`r₀ * exp(p (t - a)) + ∫ s in a..t, q₀ * exp(p (t - s))`. -/
def petrovitschUpperProfile (r₀ p q₀ a t : ℝ) : ℝ :=
  r₀ * Real.exp (p * (t - a)) + ∫ s in a..t, q₀ * Real.exp (p * (t - s))

/-- Definitional unfolding of `ODE.petrovitschUpperProfile`. -/
theorem petrovitschUpperProfile_def (r₀ p q₀ a : ℝ) :
    petrovitschUpperProfile r₀ p q₀ a = fun t ↦
      r₀ * Real.exp (p * (t - a)) + ∫ s in a..t, q₀ * Real.exp (p * (t - s)) := rfl

/-- Pointwise evaluation formula for `ODE.petrovitschUpperProfile`. -/
@[simp, grind =]
theorem petrovitschUpperProfile_apply (r₀ p q₀ a t : ℝ) :
    petrovitschUpperProfile r₀ p q₀ a t =
      r₀ * Real.exp (p * (t - a)) + ∫ s in a..t, q₀ * Real.exp (p * (t - s)) := rfl

/-- Value of `ODE.petrovitschUpperProfile` at the initial point `t = a`. -/
theorem petrovitschUpperProfile_at_left (r₀ p q₀ a : ℝ) :
    petrovitschUpperProfile r₀ p q₀ a a = r₀ := by
  simp [petrovitschUpperProfile_apply]

/-- Nonnegativity of `ODE.petrovitschUpperProfile` for `0 ≤ r₀`, `0 ≤ q₀`, and `a ≤ t`. -/
theorem petrovitschUpperProfile_nonneg {r₀ p q₀ a t : ℝ}
    (hr₀ : 0 ≤ r₀) (hq₀ : 0 ≤ q₀) (hat : a ≤ t) :
    0 ≤ petrovitschUpperProfile r₀ p q₀ a t := by
  rw [petrovitschUpperProfile_apply]
  have h1 : 0 ≤ r₀ * Real.exp (p * (t - a)) := mul_nonneg hr₀ (Real.exp_nonneg _)
  have h2 : 0 ≤ ∫ s in a..t, q₀ * Real.exp (p * (t - s)) :=
    intervalIntegral.integral_nonneg hat fun s _ ↦ mul_nonneg hq₀ (Real.exp_nonneg _)
  exact add_nonneg h1 h2

private lemma hasDerivAt_exp_conv_const (p q₀ a t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in a..x, q₀ * Real.exp (p * (x - s)))
      (p * (∫ s in a..t, q₀ * Real.exp (p * (t - s))) + q₀) t := by
  let F : ℝ → ℝ := fun x ↦ Real.exp (p * (x - a)) * ∫ s in a..x, q₀ * Real.exp (-p * (s - a))
  have hEq : (fun x ↦ ∫ s in a..x, q₀ * Real.exp (p * (x - s))) = F := by
    ext x
    dsimp only [F]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp : Real.exp (p * (x - a)) * Real.exp (-p * (s - a)) = Real.exp (p * (x - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc q₀ * Real.exp (p * (x - s))
        = q₀ * (Real.exp (p * (x - a)) * Real.exp (-p * (s - a))) := by rw [hexp]
      _ = Real.exp (p * (x - a)) * (q₀ * Real.exp (-p * (s - a))) := by ring
  rw [hEq]
  have hcont_ker : Continuous (fun s : ℝ ↦ q₀ * Real.exp (-p * (s - a))) := by fun_prop
  have hd_int : HasDerivAt (fun x ↦ ∫ s in a..x, q₀ * Real.exp (-p * (s - a)))
      (q₀ * Real.exp (-p * (t - a))) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont_ker.intervalIntegrable a t)
      (hcont_ker.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_ker.continuousAt
  have hd_exp : HasDerivAt (fun x ↦ Real.exp (p * (x - a)))
      (p * Real.exp (p * (t - a))) t := by
    simpa only [id_eq, mul_one, mul_comm] using (((hasDerivAt_id t).sub_const a).const_mul p).exp
  refine (hd_exp.mul hd_int).congr_deriv ?_
  have hexp_cancel : Real.exp (p * (t - a)) * Real.exp (-p * (t - a)) = 1 := by
    rw [← Real.exp_add]; simp
  have hFt : F t = ∫ s in a..t, q₀ * Real.exp (p * (t - s)) := congrFun hEq.symm t
  dsimp only [F] at hFt ⊢
  rw [← hFt]
  linear_combination q₀ * hexp_cancel

/-- Exact pointwise derivative of `ODE.petrovitschUpperProfile`. -/
theorem hasDerivAt_petrovitschUpperProfile (r₀ p q₀ a t : ℝ) :
    HasDerivAt (petrovitschUpperProfile r₀ p q₀ a)
      (p * petrovitschUpperProfile r₀ p q₀ a t + q₀) t := by
  have hd1 : HasDerivAt (fun x ↦ r₀ * Real.exp (p * (x - a)))
      (p * (r₀ * Real.exp (p * (t - a)))) t := by
    have hd := (((hasDerivAt_id t).sub_const a).const_mul p).exp.const_mul r₀
    exact hd.congr_deriv (by simp only [id_eq, mul_one]; ring)
  have hd2 := hasDerivAt_exp_conv_const p q₀ a t
  refine (hd1.add hd2).congr_deriv ?_
  simp only [petrovitschUpperProfile_apply]
  ring

/-- Exact lower Petrovitsch model square-root profile
`r₀ * exp(-p (t - a)) - ∫ s in a..t, q₀ * exp(-p (t - s))`. -/
def petrovitschLowerProfile (r₀ p q₀ a t : ℝ) : ℝ :=
  r₀ * Real.exp (-p * (t - a)) - ∫ s in a..t, q₀ * Real.exp (-p * (t - s))

/-- Definitional unfolding of `ODE.petrovitschLowerProfile`. -/
theorem petrovitschLowerProfile_def (r₀ p q₀ a : ℝ) :
    petrovitschLowerProfile r₀ p q₀ a = fun t ↦
      r₀ * Real.exp (-p * (t - a)) - ∫ s in a..t, q₀ * Real.exp (-p * (t - s)) := rfl

/-- Pointwise evaluation formula for `ODE.petrovitschLowerProfile`. -/
@[simp, grind =]
theorem petrovitschLowerProfile_apply (r₀ p q₀ a t : ℝ) :
    petrovitschLowerProfile r₀ p q₀ a t =
      r₀ * Real.exp (-p * (t - a)) - ∫ s in a..t, q₀ * Real.exp (-p * (t - s)) := rfl

/-- Value of `ODE.petrovitschLowerProfile` at the initial point `t = a`. -/
theorem petrovitschLowerProfile_at_left (r₀ p q₀ a : ℝ) :
    petrovitschLowerProfile r₀ p q₀ a a = r₀ := by
  simp [petrovitschLowerProfile_apply]

/-- Exact pointwise derivative of `ODE.petrovitschLowerProfile`. -/
theorem hasDerivAt_petrovitschLowerProfile (r₀ p q₀ a t : ℝ) :
    HasDerivAt (petrovitschLowerProfile r₀ p q₀ a)
      (-p * petrovitschLowerProfile r₀ p q₀ a t - q₀) t := by
  have hd := hasDerivAt_petrovitschUpperProfile r₀ (-p) (-q₀) a t
  have hEq : petrovitschLowerProfile r₀ p q₀ a = petrovitschUpperProfile r₀ (-p) (-q₀) a := by
    ext x
    simp only [petrovitschLowerProfile_apply, petrovitschUpperProfile_apply, neg_mul,
      intervalIntegral.integral_neg, sub_eq_add_neg]
  rw [hEq]
  refine hd.congr_deriv ?_
  ring

/-- **Parametric upper Petrovitsch equality witness**: for any `a, b, p : ℝ`, `r₀ ≥ 0`, and
`q₀ ≥ 0`, the `C¹` nonnegative function `y t = (petrovitschUpperProfile r₀ p q₀ a t) ^ 2`
satisfies `y a = r₀ ^ 2`, solves `y' t = 2 * p * y t + 2 * q₀ * √(y t)` on `[a, ∞)`,
and attains exact equality in `ODE.sqrt_le_of_hasDerivAt_le_mul_add_mul_sqrt` and
`ODE.le_sq_of_hasDerivAt_le_mul_add_mul_sqrt` for all `t ∈ Icc a b`. -/
theorem petrovitsch_upper_equality_witness {a b r₀ q₀ : ℝ} (p : ℝ)
    (hr₀ : 0 ≤ r₀) (hq₀ : 0 ≤ q₀) :
    ∃ y : ℝ → ℝ, y a = r₀ ^ 2 ∧ (∀ t ∈ Ici a, 0 ≤ y t) ∧ ContinuousOn y (Icc a b) ∧
      (∀ t ∈ Ici a, HasDerivAt y (2 * p * y t + 2 * q₀ * Real.sqrt (y t)) t) ∧
      (∀ t ∈ Icc a b,
        Real.sqrt (y t) =
          Real.sqrt (y a) * Real.exp (p * (t - a)) +
            ∫ s in a..t, q₀ * Real.exp (p * (t - s)) ∧
        y t = (Real.sqrt (y a) * Real.exp (p * (t - a)) +
          ∫ s in a..t, q₀ * Real.exp (p * (t - s))) ^ 2) := by
  let r := petrovitschUpperProfile r₀ p q₀ a
  let y : ℝ → ℝ := fun t ↦ (r t) ^ 2
  have hr_diff : Differentiable ℝ r :=
    fun t ↦ (hasDerivAt_petrovitschUpperProfile r₀ p q₀ a t).differentiableAt
  refine ⟨y, by simp [y, r], fun t _ ↦ sq_nonneg _,
    (hr_diff.continuous.pow 2).continuousOn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hdr := hasDerivAt_petrovitschUpperProfile r₀ p q₀ a t
    have hdy : HasDerivAt y (2 * r t * (p * r t + q₀)) t := by
      simpa only [y, r, mul_assoc] using (hdr.fun_pow 2).congr_deriv (by ring)
    have hr_nn : 0 ≤ r t := petrovitschUpperProfile_nonneg hr₀ hq₀ ht
    refine hdy.congr_deriv ?_
    rw [show Real.sqrt (y t) = r t from Real.sqrt_sq hr_nn]
    dsimp only [y]
    ring
  · have hrt : Real.sqrt (y t) = r t :=
      Real.sqrt_sq (petrovitschUpperProfile_nonneg hr₀ hq₀ ht.1)
    have hra : Real.sqrt (y a) = r₀ := by simp [y, r, Real.sqrt_sq hr₀]
    refine ⟨?_, ?_⟩
    · rw [hrt, hra]; rfl
    · rw [hra]; rfl

/-- **Parametric lower Petrovitsch equality witness**: for any `a ≤ b`, `p : ℝ`, `q₀ ≥ 0`, there
exists `y` strictly positive on `[a, b]` solving `y' t = -2 * p * y t - 2 * q₀ * √(y t)` and
attaining exact equality in `ODE.sub_integral_le_sqrt_of_hasDerivAt_ge` and
`ODE.max_zero_sq_le_of_hasDerivAt_ge` for all `t ∈ Icc a b`. -/
theorem petrovitsch_lower_equality_witness {a b q₀ : ℝ} (p : ℝ)
    (hab : a ≤ b) (hq₀ : 0 ≤ q₀) :
    ∃ y : ℝ → ℝ, (∀ t ∈ Icc a b, 0 < y t) ∧ ContinuousOn y (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivAt y (-2 * p * y t - 2 * q₀ * Real.sqrt (y t)) t) ∧
      (∀ t ∈ Icc a b,
        Real.sqrt (y t) =
          Real.sqrt (y a) * Real.exp (-p * (t - a)) -
            ∫ s in a..t, q₀ * Real.exp (-p * (t - s)) ∧
        y t = (max 0 (Real.sqrt (y a) * Real.exp (-p * (t - a)) -
          ∫ s in a..t, q₀ * Real.exp (-p * (t - s)))) ^ 2) := by
  let r₀ : ℝ := Real.exp (p * (b - a)) * (∫ s in a..b, q₀ * Real.exp (-p * (b - s))) + 1
  let r := petrovitschLowerProfile r₀ p q₀ a
  let y : ℝ → ℝ := fun t ↦ (r t) ^ 2
  have hr_pos : ∀ t ∈ Icc a b, 0 < r t := by
    intro t ht
    have hconv_le : Real.exp (p * (t - a)) * (∫ s in a..t, q₀ * Real.exp (-p * (t - s))) ≤
        Real.exp (p * (b - a)) * (∫ s in a..b, q₀ * Real.exp (-p * (b - s))) := by
      have hL : Real.exp (p * (t - a)) * (∫ s in a..t, q₀ * Real.exp (-p * (t - s))) =
          ∫ s in a..t, q₀ * Real.exp (p * (s - a)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
      have hR : Real.exp (p * (b - a)) * (∫ s in a..b, q₀ * Real.exp (-p * (b - s))) =
          ∫ s in a..b, q₀ * Real.exp (p * (s - a)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [mul_left_comm, ← Real.exp_add]
        congr 2; ring
      rw [hL, hR]
      refine intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun s ↦ mul_nonneg hq₀ (Real.exp_nonneg _)) ?_
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable a b
    have hr₀_gt : ∫ s in a..t, q₀ * Real.exp (-p * (t - s)) <
        r₀ * Real.exp (-p * (t - a)) := by
      have hmul := mul_lt_mul_of_pos_right
        (lt_of_le_of_lt hconv_le (lt_add_one _)) (Real.exp_pos (-p * (t - a)))
      have hexp1 : Real.exp (p * (t - a)) * (∫ s in a..t, q₀ * Real.exp (-p * (t - s))) *
          Real.exp (-p * (t - a)) = ∫ s in a..t, q₀ * Real.exp (-p * (t - s)) := by
        rw [mul_right_comm, ← Real.exp_add]; simp
      rwa [hexp1] at hmul
    dsimp only [r, petrovitschLowerProfile]
    linarith
  have hr_diff : Differentiable ℝ r :=
    fun t ↦ (hasDerivAt_petrovitschLowerProfile r₀ p q₀ a t).differentiableAt
  refine ⟨y, fun t ht ↦ sq_pos_of_pos (hr_pos t ht),
    (hr_diff.continuous.pow 2).continuousOn, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hdr := hasDerivAt_petrovitschLowerProfile r₀ p q₀ a t
    have hdy : HasDerivAt y (2 * r t * (-p * r t - q₀)) t := by
      simpa only [y, r, mul_assoc] using (hdr.fun_pow 2).congr_deriv (by ring)
    refine hdy.congr_deriv ?_
    rw [show Real.sqrt (y t) = r t from Real.sqrt_sq (hr_pos t ht).le]
    dsimp only [y]
    ring
  · have hr₀_nn : 0 ≤ r₀ := by
      dsimp only [r₀]
      have h_int : 0 ≤ ∫ s in a..b, q₀ * Real.exp (-p * (b - s)) :=
        intervalIntegral.integral_nonneg hab fun s _ ↦ mul_nonneg hq₀ (Real.exp_nonneg _)
      positivity
    have hrt : Real.sqrt (y t) = r t := Real.sqrt_sq (hr_pos t ht).le
    have hra : Real.sqrt (y a) = r₀ := by simp [y, r, Real.sqrt_sq hr₀_nn]
    have hrt_nn : 0 ≤ r t := (hr_pos t ht).le
    refine ⟨by rw [hrt, hra]; rfl, ?_⟩
    rw [hra, show r₀ * Real.exp (-p * (t - a)) - ∫ s in a..t, q₀ * Real.exp (-p * (t - s)) = r t
      from rfl, max_eq_right hrt_nn]

/-- **Finite-time extinction witness attaining exact `max 0` lower-bound equality**:
on `[0, 2]`, `y t = (max 0 (1 - t)) ^ 2` is continuous, nonnegative, differentiable everywhere with
`y' t = -2 * √(y t)` (`p = 0`, `q = 1`), vanishes identically on `[1, 2]`, and attains exact
equality in both `ODE.sub_integral_le_sqrt_of_hasDerivAt_ge` (on `[0, 1]`) and
`ODE.max_zero_sq_le_of_hasDerivAt_ge` (across all of `[0, 2]`). -/
theorem petrovitsch_extinction_witness :
    let y : ℝ → ℝ := fun t ↦ (max 0 (1 - t)) ^ 2
    (∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ y t) ∧
    ContinuousOn y (Icc (0 : ℝ) 2) ∧
    (∀ t, HasDerivAt y (-2 * 0 * y t - 2 * 1 * Real.sqrt (y t)) t) ∧
    (∀ t ∈ Icc (1 : ℝ) 2, y t = 0) ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      Real.sqrt (y t) =
        max 0 (Real.sqrt (y 0) * Real.exp (-0 * (t - 0)) -
          ∫ s in (0 : ℝ)..t, 1 * Real.exp (-0 * (t - s))) ∧
      y t =
        (max 0 (Real.sqrt (y 0) * Real.exp (-0 * (t - 0)) -
          ∫ s in (0 : ℝ)..t, 1 * Real.exp (-0 * (t - s)))) ^ 2) := by
  intro y
  have hy_cont : Continuous y := (continuous_const.max (continuous_const.sub continuous_id)).pow 2
  have hy_deriv : ∀ t, HasDerivAt y (-2 * 0 * y t - 2 * 1 * Real.sqrt (y t)) t := by
    intro t
    have hsqrt : Real.sqrt (y t) = max 0 (1 - t) := Real.sqrt_sq (le_max_left _ _)
    have htar : -2 * 0 * y t - 2 * 1 * Real.sqrt (y t) = -2 * max 0 (1 - t) := by
      rw [hsqrt]; ring
    rw [htar]
    rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hEv : y =ᶠ[𝓝 t] fun s ↦ (1 - s) ^ 2 := by
        filter_upwards [Iio_mem_nhds ht1] with s hs
        dsimp only [y]
        rw [max_eq_right (by linarith [mem_Iio.mp hs] : (0 : ℝ) ≤ 1 - s)]
      have hd : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2 * (1 - t)) t := by
        have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        exact (hd1.fun_pow 2).congr_deriv (by ring)
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - t)]
      exact hd.congr_of_eventuallyEq hEv
    · rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ h : ℝ, ‖h⁻¹ • (y (1 + h) - y 1)‖ ≤ |h| := by
        intro h
        by_cases hh : h = 0
        · simp [hh]
        have hy1 : y 1 = 0 := by simp [y]
        rw [smul_eq_mul, inv_mul_eq_div, hy1, sub_zero, Real.norm_eq_abs, abs_div]
        have hnum : |y (1 + h)| ≤ h ^ 2 := by
          dsimp only [y]
          rw [abs_of_nonneg (sq_nonneg _)]
          have h1 : 1 - (1 + h) = -h := by ring
          rw [h1]
          rcases le_or_gt 0 (-h) with hneg | hpos
          · rw [max_eq_right hneg, neg_sq]
          · rw [max_eq_left hpos.le, zero_pow two_ne_zero]
            exact sq_nonneg h
        calc |y (1 + h)| / |h| ≤ h ^ 2 / |h| := by gcongr
          _ = |h| := by rw [← sq_abs, sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hh)]
      refine squeeze_zero_norm hbound ?_
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · have hEv : y =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        dsimp only [y]
        rw [max_eq_left (by linarith [mem_Ioi.mp hs] : 1 - s ≤ 0), zero_pow two_ne_zero]
      rw [max_eq_left (by linarith : 1 - t ≤ 0), mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hEv
  refine ⟨fun t _ ↦ sq_nonneg _, hy_cont.continuousOn, hy_deriv, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · dsimp only [y]
    rw [max_eq_left (by linarith [ht.1] : 1 - t ≤ 0), zero_pow two_ne_zero]
  · have hy0 : Real.sqrt (y 0) = 1 := by simp [y]
    have hsqrt : Real.sqrt (y t) = max 0 (1 - t) := Real.sqrt_sq (le_max_left _ _)
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero, hy0]
    rw [hsqrt]
    exact ⟨rfl, rfl⟩

/-- **Sharpness counterexample for omitting `max 0` in `ODE.max_zero_sq_le_of_hasDerivAt_ge`**:
for `y t = (max 0 (1 - t)) ^ 2` on `[0, 2]` with `p = 0` and `q = 1`, all hypotheses of
`ODE.max_zero_sq_le_of_hasDerivAt_ge` hold, yet at `t = 2` the unclamped square is strictly
larger than `y 2 = 0 < 1`. -/
theorem petrovitsch_omitted_max_zero_counterexample :
    ∃ (y y' q : ℝ → ℝ) (a b p : ℝ),
      a ≤ b ∧ (∀ t ∈ Icc a b, 0 ≤ y t) ∧ ContinuousOn y (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt y (y' t) t) ∧
      (∀ t ∈ Ioo a b, 0 ≤ q t) ∧ ContinuousOn q (Ioo a b) ∧
      IntervalIntegrable q volume a b ∧
      (∀ t ∈ Ioo a b, -2 * p * y t - 2 * q t * Real.sqrt (y t) ≤ y' t) ∧
      ∃ t ∈ Icc a b,
        y t < (Real.sqrt (y a) * Real.exp (-p * (t - a)) -
          ∫ s in a..t, q s * Real.exp (-p * (t - s))) ^ 2 := by
  obtain ⟨hy_nn, hy_cont, hy_deriv, hy_zero, _⟩ := petrovitsch_extinction_witness
  refine ⟨fun t ↦ (max 0 (1 - t)) ^ 2, fun t ↦ -2 * 0 * (max 0 (1 - t)) ^ 2 -
      2 * 1 * Real.sqrt ((max 0 (1 - t)) ^ 2), fun _ ↦ 1, 0, 2, 0, by norm_num,
    hy_nn, hy_cont, fun t _ ↦ hy_deriv t, fun _ _ ↦ zero_le_one, continuousOn_const,
    intervalIntegrable_const, fun _ _ ↦ le_rfl, 2, ⟨by norm_num, le_rfl⟩, ?_⟩
  rw [hy_zero 2 ⟨by norm_num, le_rfl⟩]
  norm_num

/-- **Sharpness counterexample for omitting `0 ≤ q` when `y` can vanish**:
the zero solution `y ≡ 0` on `[0, 1]` with `p = 0` and `q ≡ -1` satisfies both
`y' t ≤ 2 * p * y t + 2 * q t * √(y t)` and `-2 * p * y t - 2 * q t * √(y t) ≤ y' t`, yet
violates both the upper and lower Petrovitsch bounds at `t = 1`. -/
theorem petrovitsch_signed_q_counterexample :
    ∃ (y y' q : ℝ → ℝ) (a b p : ℝ),
      a ≤ b ∧ (∀ t ∈ Icc a b, 0 ≤ y t) ∧ ContinuousOn y (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt y (y' t) t) ∧ ContinuousOn q (Ioo a b) ∧
      IntervalIntegrable q volume a b ∧
      (∀ t ∈ Ioo a b, y' t = 2 * p * y t + 2 * q t * Real.sqrt (y t)) ∧
      (∀ t ∈ Ioo a b, -2 * p * y t - 2 * q t * Real.sqrt (y t) = y' t) ∧
      ∃ t ∈ Icc a b,
        Real.sqrt (y a) * Real.exp (p * (t - a)) +
            ∫ s in a..t, q s * Real.exp (p * (t - s)) < Real.sqrt (y t) ∧
        Real.sqrt (y t) <
          Real.sqrt (y a) * Real.exp (-p * (t - a)) -
            ∫ s in a..t, q s * Real.exp (-p * (t - s)) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ -1, 0, 1, 0, zero_le_one,
    fun _ _ ↦ le_rfl, continuousOn_const, fun t _ ↦ hasDerivAt_const t (0 : ℝ),
    continuousOn_const, intervalIntegrable_const,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  simp

/-- **Positive witness with strictly negative `q`**: on `[0, 1]`, `y t = (2 - t) ^ 2` is strictly
positive (`1 ≤ y t`), has `q ≡ -1 < 0`, solves `y' t = 2 * 0 * y t + 2 * (-1) * √(y t)`, and
attains exact equality in `ODE.sqrt_le_of_hasDerivAt_le_of_pos` and
`ODE.le_sqrt_of_hasDerivAt_ge_of_pos`. -/
theorem petrovitsch_signed_q_pos_witness :
    let y : ℝ → ℝ := fun t ↦ (2 - t) ^ 2
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < y t) ∧ ContinuousOn y (Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt y (2 * 0 * y t + 2 * (-1) * Real.sqrt (y t)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      Real.sqrt (y t) =
        Real.sqrt (y 0) * Real.exp (0 * (t - 0)) +
          ∫ s in (0 : ℝ)..t, (-1 : ℝ) * Real.exp (0 * (t - s))) := by
  intro y
  have hy_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < y t := fun t ht ↦
    sq_pos_of_pos (by linarith [ht.2] : 0 < 2 - t)
  have hy_cont : ContinuousOn y (Icc (0 : ℝ) 1) :=
    ((continuous_const.sub continuous_id).pow 2).continuousOn
  have hy_d : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt y (2 * 0 * y t + 2 * (-1) * Real.sqrt (y t)) t := by
    intro t ht
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
      simpa using (hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id t)
    have hd : HasDerivAt y (-2 * (2 - t)) t := (hd1.fun_pow 2).congr_deriv (by ring)
    refine hd.congr_deriv ?_
    rw [show Real.sqrt (y t) = 2 - t from Real.sqrt_sq (by linarith [ht.2] : 0 ≤ 2 - t)]
    ring
  refine ⟨hy_pos, hy_cont, hy_d, sqrt_eq_of_hasDerivAt_eq_of_pos hy_pos hy_cont hy_d
    continuousOn_const intervalIntegrable_const (fun _ _ ↦ rfl)⟩

/-- **Sharpness counterexample for omitting `max 0` even when `0 < y` everywhere**:
for `y ≡ 1` on `[0, 1]` with `p = 0` and `q ≡ -10`, all hypotheses of
`ODE.max_zero_sq_le_of_hasDerivAt_ge_of_pos` hold, yet at `t = 1` the unclamped square is
`(-9)^2 = 81 > 1 = y 1`. -/
theorem petrovitsch_pos_omitted_max_zero_counterexample :
    ∃ (y y' q : ℝ → ℝ) (a b p : ℝ),
      a ≤ b ∧ (∀ t ∈ Icc a b, 0 < y t) ∧ ContinuousOn y (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt y (y' t) t) ∧
      ContinuousOn q (Ioo a b) ∧ IntervalIntegrable q volume a b ∧
      (∀ t ∈ Ioo a b, 2 * p * y t + 2 * q t * Real.sqrt (y t) ≤ y' t) ∧
      ∃ t ∈ Icc a b,
        y t < (Real.sqrt (y a) * Real.exp (p * (t - a)) +
          ∫ s in a..t, q s * Real.exp (p * (t - s))) ^ 2 := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ -10, 0, 1, 0, zero_le_one,
    fun _ _ ↦ zero_lt_one, continuousOn_const, fun t _ ↦ hasDerivAt_const t (1 : ℝ),
    continuousOn_const, intervalIntegrable_const,
    fun _ _ ↦ by norm_num, 1, ⟨zero_le_one, le_rfl⟩, by norm_num⟩

end Witnesses

end ODE

end
