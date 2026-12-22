module

public import PaperLib.Dynamics.NonautonomousDichotomy.ScalarBohlSpectrum

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Variation of Constants and Half-Line Coppel Admissibility

This module develops the variation-of-constants theory, tail-to-half-line dichotomy extension,
and the half-line Coppel admissibility characterization for bounded continuous scalar linear
differential equations `x'(t) = f(t) x(t)` on `[0, \infty)`:

1. Variation-of-constants solution `Dynamics.inhomogSol`, half-line differentiability
   `Dynamics.hasDerivWithinAt_inhomogSol`, solution uniqueness
   `Dynamics.eq_inhomogSol_of_hasDerivWithinAt`, and tail-to-half-line dichotomy extension lemmas
   `Dynamics.hasForwardScalarExpDichotomy_of_tail` and
   `Dynamics.hasBackwardScalarExpDichotomy_of_tail`.
2. Half-line Coppel admissibility theorem equating `HasScalarExpDichotomy f 0` with bounded
   solvability of `x' = f(t) x + v(t)` for all bounded continuous `v`, bounded solvability for
   `v ≡ 1`, and bounded solvability for some bounded continuous `v` with
   `0 < liminf_{t → ∞} |v(t)|`, together with the sharp sign characterizations for
   `bohlUpper f < 0` and `0 < bohlLower f`.

## Main declarations

- `Dynamics.inhomogSol`, `Dynamics.inhomogSol_eq_sub`, `Dynamics.hasDerivWithinAt_inhomogSol`,
  `Dynamics.eq_inhomogSol_of_hasDerivWithinAt`, `Dynamics.hasDerivWithinAt_iff_eq_inhomogSol`
- `Dynamics.hasForwardScalarExpDichotomy_of_tail`,
  `Dynamics.hasBackwardScalarExpDichotomy_of_tail`
- `Dynamics.hasScalarExpDichotomy_zero_iff_forall_bounded_inhomog`,
  `Dynamics.bohlUpper_neg_iff_forall_inhomog_bounded`,
  `Dynamics.bohlLower_pos_iff_existsUnique_bounded_inhomog`,
  `Dynamics.hasScalarExpDichotomy_zero_iff_bounded_one`,
  `Dynamics.hasScalarExpDichotomy_zero_iff_exists_liminf_pos_bounded`

## References

* Gonzalo Robledo, Ramiro Bustamante, *Generalizing the Levins metapopulation model to time
  varying colonization and extinction rates*, arXiv:2504.20396 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology intervalIntegral

namespace Dynamics

/-! ### 1. Variation of constants and tail-to-half-line extension -/

section VariationOfConstants

/-- Variation-of-constants formula
`Φ_f(t, s) x₀ + ∫ r in s..t, Φ_f(t, r) v(r)` for `x'(t) = f(t) x(t) + v(t)` on `[0, ∞)`. -/
noncomputable def inhomogSol (f v : ℝ → ℝ) (s x₀ t : ℝ) : ℝ :=
  scalarPropagator f t s * x₀ + ∫ r in s..t, scalarPropagator f t r * v r

lemma inhomogSol_def (f v : ℝ → ℝ) :
    inhomogSol f v = fun s x₀ t ↦
      scalarPropagator f t s * x₀ + ∫ r in s..t, scalarPropagator f t r * v r := rfl

@[simp, grind =]
lemma inhomogSol_apply (f v : ℝ → ℝ) (s x₀ t : ℝ) :
    inhomogSol f v s x₀ t =
      scalarPropagator f t s * x₀ + ∫ r in s..t, scalarPropagator f t r * v r := rfl

/-- At the initial time `t = s`, `inhomogSol f v s x₀ s = x₀`. -/
lemma inhomogSol_self (f v : ℝ → ℝ) (s x₀ : ℝ) : inhomogSol f v s x₀ s = x₀ := by
  simp

/-- On `[0, ∞)`, `inhomogSol f v s x₀` solves the forced linear ODE `x' = f x + v` whenever
`f` and `v` are continuous on `[0, ∞)` and `0 ≤ s`. -/
theorem hasDerivWithinAt_inhomogSol {f v : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hv : ContinuousOn v (Ici 0)) {s : ℝ} (hs : 0 ≤ s) (x₀ : ℝ) :
    ∀ t ∈ Ici 0, HasDerivWithinAt (inhomogSol f v s x₀)
      (f t * inhomogSol f v s x₀ t + v t) (Ici 0) t := by
  intro t ht
  have hprop_cont : ContinuousOn (fun r ↦ scalarPropagator f s r) (Ici 0) := fun r hr ↦
    (hasDerivWithinAt_scalarPropagator_snd hf hs hr).continuousWithinAt
  let g : ℝ → ℝ := fun r ↦ scalarPropagator f s r * v r
  have hg_cont : ContinuousOn g (Ici 0) := hprop_cont.mul hv
  let g' : ℝ → ℝ := fun r ↦ g (max 0 r)
  have hg'_cont : Continuous g' :=
    hg_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hcongr : EqOn (inhomogSol f v s x₀)
      (fun τ ↦ scalarPropagator f τ s * (x₀ + ∫ r in s..τ, g' r)) (Ici 0) := fun τ hτ ↦ by
    dsimp only
    rw [inhomogSol_apply, mul_add]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr0 : 0 ≤ r := ordConnected_Ici.uIcc_subset hs hτ hr
    dsimp only [g', g]
    rw [max_eq_right hr0, ← mul_assoc, scalarPropagator_mul hf hτ hs hr0]
  have hd_int : HasDerivWithinAt (fun τ ↦ x₀ + ∫ r in s..τ, g' r) (g' t) (Ici 0) t :=
    ((hg'_cont.integral_hasStrictDerivAt s t).hasDerivAt.hasDerivWithinAt
      (s := Ici 0)).const_add x₀
  have hd_prod := (hasDerivWithinAt_scalarPropagator_fst hf hs ht).mul hd_int
  refine (hd_prod.congr hcongr (hcongr ht)).congr_deriv ?_
  have hg't : g' t = scalarPropagator f s t * v t := by
    dsimp only [g', g]
    rw [max_eq_right ht]
  have hmul_self : scalarPropagator f t s * scalarPropagator f s t = 1 := by
    rw [scalarPropagator_mul hf ht hs ht, scalarPropagator_self]
  have hval := hcongr ht
  dsimp only at hval
  rw [hg't]
  calc
    f t * scalarPropagator f t s * (x₀ + ∫ r in s..t, g' r) +
        scalarPropagator f t s * (scalarPropagator f s t * v t)
      = f t * (scalarPropagator f t s * (x₀ + ∫ r in s..t, g' r)) +
          (scalarPropagator f t s * scalarPropagator f s t) * v t := by ring
    _ = f t * inhomogSol f v s x₀ t + v t := by rw [← hval, hmul_self, one_mul]

/-- Uniqueness of solutions of the forced linear ODE `x' = f x + v` on `[0, ∞)`: every solution
satisfies the variation-of-constants formula for all `t, s ≥ 0`. -/
theorem eq_inhomogSol_of_hasDerivWithinAt {f v x : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hv : ContinuousOn v (Ici 0))
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) :
    ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → x t = inhomogSol f v s (x s) t := by
  intro t s ht hs
  let y : ℝ → ℝ := fun τ ↦ x τ - inhomogSol f v s (x s) τ
  have hy_deriv : ∀ τ ∈ Ici 0, HasDerivWithinAt y (f τ * y τ) (Ici 0) τ := fun τ hτ ↦ by
    have hd := (hx τ hτ).sub (hasDerivWithinAt_inhomogSol hf hv hs (x s) τ hτ)
    exact hd.congr_deriv (by dsimp only [y]; ring)
  have hy_eq := eq_scalarPropagator_mul_of_hasDerivWithinAt hf hy_deriv hs ht
  have hys : y s = 0 := by
    dsimp only [y]
    rw [inhomogSol_self, sub_self]
  rw [hys, mul_zero] at hy_eq
  exact sub_eq_zero.mp hy_eq

/-- Reversed-endpoint identity for the variation-of-constants formula:
`inhomogSol f v t x₀ s = scalarPropagator f s t * x₀ - ∫ r in s..t, scalarPropagator f s r * v r`.
-/
lemma inhomogSol_eq_sub (f v : ℝ → ℝ) (t x₀ s : ℝ) :
    inhomogSol f v t x₀ s =
      scalarPropagator f s t * x₀ - ∫ r in s..t, scalarPropagator f s r * v r := by
  rw [inhomogSol_apply, intervalIntegral.integral_symm s t, sub_eq_add_neg]

/-- Equivalence between solving `x' = f x + v` on `[0, ∞)` and satisfying the
variation-of-constants identity for all `t, s ≥ 0`. -/
theorem hasDerivWithinAt_iff_eq_inhomogSol {f v x : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hv : ContinuousOn v (Ici 0)) :
    (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) ↔
      ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → x t = inhomogSol f v s (x s) t := by
  refine ⟨eq_inhomogSol_of_hasDerivWithinAt hf hv, fun h t ht ↦ ?_⟩
  have heq : EqOn x (inhomogSol f v 0 (x 0)) (Ici 0) := fun τ hτ ↦ h τ 0 hτ le_rfl
  have hd := (hasDerivWithinAt_inhomogSol hf hv le_rfl (x 0) t ht).congr heq (heq ht)
  rwa [← heq ht] at hd

private lemma scalarPropagator_le_exp_bound {f : ℝ → ℝ} {M : ℝ} (hf_bdd : ∀ r ≥ 0, |f r| ≤ M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scalarPropagator f a b ≤ Real.exp (M * |a - b|) := by
  have hnorm : |∫ r in b..a, f r| ≤ M * |a - b| := by
    calc |∫ r in b..a, f r|
        = ‖∫ r in b..a, f r‖ := (Real.norm_eq_abs _).symm
      _ ≤ M * |a - b| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
          have hr0 : 0 ≤ r := (ordConnected_Ici.uIcc_subset hb ha) (uIoc_subset_uIcc hr)
          simpa only [Real.norm_eq_abs] using hf_bdd r hr0
  rw [scalarPropagator_apply, Real.exp_le_exp]
  exact (le_abs_self _).trans hnorm

private lemma exp_neg_mul_le_scalarPropagator {f : ℝ → ℝ} {M R : ℝ}
    (hf_bdd : ∀ r ≥ 0, |f r| ≤ M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hdist : |a - b| ≤ R) :
    Real.exp (-M * R) ≤ scalarPropagator f a b := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0 le_rfl)
  have hsub := scalarPropagator_le_exp_bound hf_bdd hb ha
  rw [abs_sub_comm] at hsub
  have hle : Real.exp (M * |a - b|) ≤ Real.exp (M * R) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hdist hM
  calc Real.exp (-M * R)
      = (Real.exp (M * R))⁻¹ := by rw [← Real.exp_neg, neg_mul]
    _ ≤ (Real.exp (M * |a - b|))⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (Real.exp_pos _)).mpr hle
    _ ≤ (scalarPropagator f b a)⁻¹ :=
        (inv_le_inv₀ (Real.exp_pos _) (scalarPropagator_pos _ _ _)).mpr hsub
    _ = scalarPropagator f a b := scalarPropagator_inv f b a

private lemma scalarPropagator_neg_eq_swap (f : ℝ → ℝ) (t s : ℝ) :
    scalarPropagator (fun r ↦ -f r) t s = scalarPropagator f s t := by
  rw [scalarPropagator_apply, scalarPropagator_apply, intervalIntegral.integral_neg,
    intervalIntegral.integral_symm t s, neg_neg]

/-- Tail-to-half-line forward extension: if `f` is continuous and bounded on `[0, ∞)` and the
forward exponential decay bound holds on `Tstar ≤ s ≤ t`, then `HasForwardScalarExpDichotomy f 0`
holds on all of `[0, ∞)`. -/
theorem hasForwardScalarExpDichotomy_of_tail {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    {M Tstar C₀ α : ℝ} (hf_bdd : ∀ r ≥ 0, |f r| ≤ M) (hT : 0 ≤ Tstar) (hC₀ : 1 ≤ C₀)
    (hα : 0 < α)
    (htail : ∀ t s : ℝ, Tstar ≤ s → s ≤ t →
      scalarPropagator f t s ≤ C₀ * Real.exp (-α * (t - s))) :
    HasForwardScalarExpDichotomy f 0 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0 le_rfl)
  let K : ℝ := C₀ * Real.exp ((M + α) * Tstar)
  have hK : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le hC₀ (Real.one_le_exp (mul_nonneg (by linarith) hT))
  refine ⟨K, α, hK, hα, fun τ s hs hst ↦ ?_⟩
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
  by_cases hsT : Tstar ≤ s
  · calc scalarPropagator f τ s
        ≤ C₀ * Real.exp (-α * (τ - s)) := htail τ s hsT hst
      _ ≤ K * Real.exp (-α * (τ - s)) := by
          gcongr
          exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  · have hs_lt : s < Tstar := lt_of_not_ge hsT
    by_cases hτT : Tstar ≤ τ
    · have hcoc := scalarPropagator_mul hf_cont (hT.trans hτT) hT hs
      have h1 : scalarPropagator f τ Tstar ≤ C₀ * Real.exp (-α * (τ - Tstar)) :=
        htail τ Tstar le_rfl hτT
      have h2 : scalarPropagator f Tstar s ≤ Real.exp (M * (Tstar - s)) := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hs_lt.le)] using
          scalarPropagator_le_exp_bound hf_bdd hT hs
      calc scalarPropagator f τ s
          = scalarPropagator f τ Tstar * scalarPropagator f Tstar s := hcoc.symm
        _ ≤ (C₀ * Real.exp (-α * (τ - Tstar))) * Real.exp (M * (Tstar - s)) :=
            mul_le_mul h1 h2 (scalarPropagator_pos _ _ _).le (by positivity)
        _ = (C₀ * Real.exp ((M + α) * (Tstar - s))) * Real.exp (-α * (τ - s)) := by
            rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
            congr 2
            ring
        _ ≤ K * Real.exp (-α * (τ - s)) := by
            dsimp only [K]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Real.exp_le_exp]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · have hτ_lt : τ < Tstar := lt_of_not_ge hτT
      have h1 : scalarPropagator f τ s ≤ Real.exp (M * (τ - s)) := by
        simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using
          scalarPropagator_le_exp_bound hf_bdd (hs.trans hst) hs
      calc scalarPropagator f τ s
          ≤ Real.exp (M * (τ - s)) := h1
        _ = Real.exp ((M + α) * (τ - s)) * Real.exp (-α * (τ - s)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp ((M + α) * Tstar) * Real.exp (-α * (τ - s)) := by
            gcongr
            linarith
        _ ≤ K * Real.exp (-α * (τ - s)) := by
            gcongr
            exact le_mul_of_one_le_left (by positivity) hC₀

/-- Tail-to-half-line backward extension: if `f` is continuous and bounded on `[0, ∞)` and the
backward exponential decay bound holds on `Tstar ≤ s ≤ t`, then `HasBackwardScalarExpDichotomy f 0`
holds on all of `[0, ∞)`. -/
theorem hasBackwardScalarExpDichotomy_of_tail {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    {M Tstar C₀ η : ℝ} (hf_bdd : ∀ r ≥ 0, |f r| ≤ M) (hT : 0 ≤ Tstar) (hC₀ : 1 ≤ C₀)
    (hη : 0 < η)
    (htail : ∀ t s : ℝ, Tstar ≤ s → s ≤ t →
      scalarPropagator f s t ≤ C₀ * Real.exp (-η * (t - s))) :
    HasBackwardScalarExpDichotomy f 0 := by
  let g : ℝ → ℝ := fun r ↦ -f r
  have hg_cont : ContinuousOn g (Ici 0) := hf_cont.neg
  have hg_bdd : ∀ r ≥ 0, |g r| ≤ M := fun r hr ↦ by simpa only [g, abs_neg] using hf_bdd r hr
  have hfwd := hasForwardScalarExpDichotomy_of_tail hg_cont hg_bdd hT hC₀ hη
    (fun t s hs hst ↦ by
      change scalarPropagator (fun r ↦ -f r) t s ≤ C₀ * Real.exp (-η * (t - s))
      rw [scalarPropagator_neg_eq_swap]
      exact htail t s hs hst)
  obtain ⟨L, γ, hL, hγ, hbound⟩ := hfwd
  refine ⟨L, γ, hL, hγ, fun τ s hτ hτs ↦ ?_⟩
  have hb := hbound s τ hτ hτs
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hb ⊢
  change scalarPropagator (fun r ↦ -f r) s τ ≤ _ at hb
  rwa [scalarPropagator_neg_eq_swap] at hb

end VariationOfConstants

/-! ### 2. Half-line Coppel admissibility theorem -/

section CoppelAdmissibility

private lemma integral_exp_neg_sub_le {a t : ℝ} (ha : 0 < a) :
    ∫ r in (0 : ℝ)..t, Real.exp (-a * (t - r)) ≤ a⁻¹ := by
  let F : ℝ → ℝ := fun r ↦ a⁻¹ * Real.exp (-a * (t - r))
  have hF : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt F (Real.exp (-a * (t - r))) r := fun r _ ↦ by
    have hd_lin : HasDerivAt (fun u ↦ -a * (t - u)) a r := by
      have h := ((hasDerivAt_const r t).sub (hasDerivAt_id r)).const_mul (-a)
      exact h.congr_deriv (by ring)
    have hd := hd_lin.exp.const_mul a⁻¹
    exact hd.congr_deriv (by field_simp [ha.ne'])
  have hcont : Continuous fun r ↦ Real.exp (-a * (t - r)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 t)]
  have hdiff : F t - F 0 = a⁻¹ * (1 - Real.exp (-a * t)) := by
    dsimp only [F]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
    ring
  rw [hdiff]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

private lemma integral_exp_neg_mul_le {a s b : ℝ} (ha : 0 < a) :
    ∫ r in s..b, Real.exp (-a * (r - s)) ≤ a⁻¹ := by
  let F : ℝ → ℝ := fun r ↦ -a⁻¹ * Real.exp (-a * (r - s))
  have hF : ∀ r ∈ uIcc s b, HasDerivAt F (Real.exp (-a * (r - s))) r := fun r _ ↦ by
    have hd_lin : HasDerivAt (fun u ↦ -a * (u - s)) (-a) r := by
      have h := ((hasDerivAt_id r).sub (hasDerivAt_const r s)).const_mul (-a)
      exact h.congr_deriv (by ring)
    have hd := hd_lin.exp.const_mul (-a⁻¹)
    exact hd.congr_deriv (by field_simp [ha.ne'])
  have hcont : Continuous fun r ↦ Real.exp (-a * (r - s)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable s b)]
  have hdiff : F b - F s = a⁻¹ * (1 - Real.exp (-a * (b - s))) := by
    dsimp only [F]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    ring
  rw [hdiff]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

private lemma forall_bounded_of_hasForwardScalarExpDichotomy {f v x : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    {Mv : ℝ} (hv_bdd : ∀ t ≥ 0, |v t| ≤ Mv) (hfwd : HasForwardScalarExpDichotomy f 0)
    (hx : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) :
    ∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx := by
  obtain ⟨K, α, hK, hα, hbound⟩ := hfwd
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  have hMv_nn : 0 ≤ Mv := (abs_nonneg _).trans (hv_bdd 0 le_rfl)
  refine ⟨K * |x 0| + K * Mv * α⁻¹, fun t ht ↦ ?_⟩
  rw [eq_inhomogSol_of_hasDerivWithinAt hf_cont hv_cont hx t 0 ht le_rfl, inhomogSol_apply]
  have hprop0 : scalarPropagator f t 0 ≤ K * Real.exp (-α * t) := by
    have h := hbound t 0 le_rfl ht
    simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_zero] using h
  have hexp0 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hterm1 : |scalarPropagator f t 0 * x 0| ≤ K * |x 0| := by
    rw [abs_mul, abs_of_pos (scalarPropagator_pos f t 0)]
    calc scalarPropagator f t 0 * |x 0|
        ≤ (K * Real.exp (-α * t)) * |x 0| := mul_le_mul_of_nonneg_right hprop0 (abs_nonneg _)
      _ ≤ (K * 1) * |x 0| := by gcongr
      _ = K * |x 0| := by ring
  have hint_cont : ContinuousOn (fun r ↦ ‖scalarPropagator f t r * v r‖) (Icc 0 t) := by
    have h1 : ContinuousOn (fun r ↦ scalarPropagator f t r) (Ici 0) := fun r hr ↦
      (hasDerivWithinAt_scalarPropagator_snd hf_cont ht hr).continuousWithinAt
    exact ((h1.mono Icc_subset_Ici_self).mul (hv_cont.mono Icc_subset_Ici_self)).norm
  have hrhs_cont : ContinuousOn (fun r ↦ (K * Mv) * Real.exp (-α * (t - r))) (Icc 0 t) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      ).continuousOn
  have hmono : ∫ r in (0 : ℝ)..t, ‖scalarPropagator f t r * v r‖ ≤
      ∫ r in (0 : ℝ)..t, (K * Mv) * Real.exp (-α * (t - r)) := by
    refine intervalIntegral.integral_mono_on ht (hint_cont.intervalIntegrable_of_Icc ht)
      (hrhs_cont.intervalIntegrable_of_Icc ht) fun r hr ↦ ?_
    have hprop := hbound t r hr.1 hr.2
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (scalarPropagator_pos f t r)]
    calc scalarPropagator f t r * |v r|
        ≤ (K * Real.exp (-α * (t - r))) * Mv :=
          mul_le_mul hprop (hv_bdd r hr.1) (abs_nonneg _) (by positivity)
      _ = (K * Mv) * Real.exp (-α * (t - r)) := by ring
  have hterm2 : |∫ r in (0 : ℝ)..t, scalarPropagator f t r * v r| ≤ K * Mv * α⁻¹ := by
    calc |∫ r in (0 : ℝ)..t, scalarPropagator f t r * v r|
        = ‖∫ r in (0 : ℝ)..t, scalarPropagator f t r * v r‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ r in (0 : ℝ)..t, ‖scalarPropagator f t r * v r‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ r in (0 : ℝ)..t, (K * Mv) * Real.exp (-α * (t - r)) := hmono
      _ = (K * Mv) * ∫ r in (0 : ℝ)..t, Real.exp (-α * (t - r)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (K * Mv) * α⁻¹ :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_sub_le hα) (mul_nonneg hK_pos.le hMv_nn)
      _ = K * Mv * α⁻¹ := by ring
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

private lemma existsUnique_bounded_of_hasBackwardScalarExpDichotomy {f v : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    {Mv : ℝ} (hv_bdd : ∀ t ≥ 0, |v t| ≤ Mv) (hbwd : HasBackwardScalarExpDichotomy f 0) :
    (∃ x : ℝ → ℝ, (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) ∧
        (∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx)) ∧
      (∀ x₁ x₂ : ℝ → ℝ,
        (∀ t ∈ Ici 0, HasDerivWithinAt x₁ (f t * x₁ t + v t) (Ici 0) t) →
        (∃ B₁ : ℝ, ∀ t ≥ 0, |x₁ t| ≤ B₁) →
        (∀ t ∈ Ici 0, HasDerivWithinAt x₂ (f t * x₂ t + v t) (Ici 0) t) →
        (∃ B₂ : ℝ, ∀ t ≥ 0, |x₂ t| ≤ B₂) →
        EqOn x₁ x₂ (Ici 0)) := by
  obtain ⟨L, η, hL, hη, hbound⟩ := hbwd
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hMv_nn : 0 ≤ Mv := (abs_nonneg _).trans (hv_bdd 0 le_rfl)
  let u : ℝ → ℝ := fun r ↦ scalarPropagator f 0 r * v r
  have hu_cont : ContinuousOn u (Ici 0) := by
    have hprop : ContinuousOn (fun r ↦ scalarPropagator f 0 r) (Ici 0) := fun r hr ↦
      (hasDerivWithinAt_scalarPropagator_snd hf_cont le_rfl hr).continuousWithinAt
    exact hprop.mul hv_cont
  have hu_int_loc : ∀ b : ℝ, IntegrableOn u (Ioc 0 b) := fun b ↦ by
    by_cases hb : 0 ≤ b
    · exact ((hu_cont.mono Icc_subset_Ici_self).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (not_lt.mpr (not_le.mp hb).le)]
      exact integrableOn_empty
  have hu_int : IntegrableOn u (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (L * Mv * η⁻¹) 0 hu_int_loc
      tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hnorm_cont : ContinuousOn (fun r ↦ ‖u r‖) (Icc 0 b) :=
      (hu_cont.mono Icc_subset_Ici_self).norm
    have hrhs_cont : ContinuousOn (fun r ↦ (L * Mv) * Real.exp (-η * (r - 0))) (Icc 0 b) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        ).continuousOn
    calc ∫ r in (0 : ℝ)..b, ‖u r‖
        ≤ ∫ r in (0 : ℝ)..b, (L * Mv) * Real.exp (-η * (r - 0)) := by
          refine intervalIntegral.integral_mono_on hb (hnorm_cont.intervalIntegrable_of_Icc hb)
            (hrhs_cont.intervalIntegrable_of_Icc hb) fun r hr ↦ ?_
          have hprop := hbound 0 r le_rfl hr.1
          simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, sub_zero] at hprop
          rw [Real.norm_eq_abs, show u r = scalarPropagator f 0 r * v r from rfl, abs_mul,
            abs_of_pos (scalarPropagator_pos f 0 r), sub_zero]
          calc scalarPropagator f 0 r * |v r|
              ≤ (L * Real.exp (-η * r)) * Mv :=
                mul_le_mul hprop (hv_bdd r hr.1) (abs_nonneg _) (by positivity)
            _ = (L * Mv) * Real.exp (-η * r) := by ring
      _ = (L * Mv) * ∫ r in (0 : ℝ)..b, Real.exp (-η * (r - 0)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (L * Mv) * η⁻¹ :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hη) (mul_nonneg hL_pos.le hMv_nn)
      _ = L * Mv * η⁻¹ := by ring
  let g : ℝ → ℝ := fun t ↦ ∫ r in Ioi t, u r
  let x : ℝ → ℝ := fun t ↦ -scalarPropagator f t 0 * g t
  let u' : ℝ → ℝ := fun r ↦ u (max 0 r)
  have hu'_cont : Continuous u' :=
    hu_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hg_eq : EqOn g (fun τ ↦ g 0 - ∫ r in (0 : ℝ)..τ, u' r) (Ici 0) := fun τ hτ ↦ by
    dsimp only [g]
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi hu_int hτ
    have hint_eq : ∫ r in (0 : ℝ)..τ, u r = ∫ r in (0 : ℝ)..τ, u' r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        have hr0 : 0 ≤ r := ordConnected_Ici.uIcc_subset le_rfl hτ hr
        dsimp only [u']
        rw [max_eq_right hr0]
    linarith
  have hx_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t := fun t ht ↦ by
    have hd_g : HasDerivWithinAt g (-u t) (Ici 0) t := by
      have hd_prim := (hu'_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.hasDerivWithinAt
        (s := Ici 0)
      have hd_sub := (hasDerivWithinAt_const t (Ici 0) (g 0)).sub hd_prim
      have hu't : u' t = u t := by dsimp only [u']; rw [max_eq_right ht]
      rw [zero_sub, hu't] at hd_sub
      exact hd_sub.congr hg_eq (hg_eq ht)
    have hd_x := (hasDerivWithinAt_scalarPropagator_fst hf_cont le_rfl ht).neg.mul hd_g
    refine hd_x.congr_deriv ?_
    have hmul_self : scalarPropagator f t 0 * scalarPropagator f 0 t = 1 := by
      rw [scalarPropagator_mul hf_cont ht le_rfl ht, scalarPropagator_self]
    dsimp only [x, u]
    calc -(f t * scalarPropagator f t 0) * g t +
            -scalarPropagator f t 0 * -(scalarPropagator f 0 t * v t)
        = f t * (-scalarPropagator f t 0 * g t) +
            (scalarPropagator f t 0 * scalarPropagator f 0 t) * v t := by ring
      _ = f t * x t + v t := by rw [hmul_self, one_mul]
  have hx_bdd : ∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx := by
    refine ⟨L * Mv * η⁻¹, fun t ht ↦ ?_⟩
    have hu_int_t : IntegrableOn u (Ioi t) := hu_int.mono_set (Ioi_subset_Ioi ht)
    have htend : Tendsto (fun b : ℝ ↦ -scalarPropagator f t 0 * ∫ r in t..b, u r) atTop
        (𝓝 (x t)) :=
      (intervalIntegral_tendsto_integral_Ioi t hu_int_t tendsto_id).const_mul
        (-scalarPropagator f t 0)
    refine le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htend) ?_
    filter_upwards [eventually_ge_atTop t] with b hb
    dsimp only [Function.comp_def]
    have hpull : -scalarPropagator f t 0 * ∫ r in t..b, u r =
        -∫ r in t..b, scalarPropagator f t r * v r := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr0 : 0 ≤ r := ordConnected_Ici.uIcc_subset ht (ht.trans hb) hr
      dsimp only [u]
      calc -scalarPropagator f t 0 * (scalarPropagator f 0 r * v r)
          = -((scalarPropagator f t 0 * scalarPropagator f 0 r) * v r) := by ring
        _ = -(scalarPropagator f t r * v r) := by
            rw [scalarPropagator_mul hf_cont ht le_rfl hr0]
    have hcont_r : ContinuousOn (fun r ↦ ‖scalarPropagator f t r * v r‖) (Icc t b) := by
      have h1 : ContinuousOn (fun r ↦ scalarPropagator f t r) (Ici 0) := fun r hr ↦
        (hasDerivWithinAt_scalarPropagator_snd hf_cont ht hr).continuousWithinAt
      exact ((h1.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht))).mul
        (hv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)))).norm
    have hrhs_r : ContinuousOn (fun r ↦ (L * Mv) * Real.exp (-η * (r - t))) (Icc t b) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        ).continuousOn
    rw [hpull, abs_neg]
    calc |∫ r in t..b, scalarPropagator f t r * v r|
        = ‖∫ r in t..b, scalarPropagator f t r * v r‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ r in t..b, ‖scalarPropagator f t r * v r‖ :=
          intervalIntegral.norm_integral_le_integral_norm hb
      _ ≤ ∫ r in t..b, (L * Mv) * Real.exp (-η * (r - t)) := by
          refine intervalIntegral.integral_mono_on hb (hcont_r.intervalIntegrable_of_Icc hb)
            (hrhs_r.intervalIntegrable_of_Icc hb) fun r hr ↦ ?_
          have hprop := hbound t r ht hr.1
          simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (scalarPropagator_pos f t r)]
          calc scalarPropagator f t r * |v r|
              ≤ (L * Real.exp (-η * (r - t))) * Mv :=
                mul_le_mul hprop (hv_bdd r (ht.trans hr.1)) (abs_nonneg _) (by positivity)
            _ = (L * Mv) * Real.exp (-η * (r - t)) := by ring
      _ = (L * Mv) * ∫ r in t..b, Real.exp (-η * (r - t)) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (L * Mv) * η⁻¹ :=
          mul_le_mul_of_nonneg_left (integral_exp_neg_mul_le hη) (mul_nonneg hL_pos.le hMv_nn)
      _ = L * Mv * η⁻¹ := by ring
  refine ⟨⟨x, hx_deriv, hx_bdd⟩, fun x₁ x₂ hx₁ ⟨B₁, hB₁⟩ hx₂ ⟨B₂, hB₂⟩ t₀ ht₀ ↦ ?_⟩
  let y : ℝ → ℝ := fun t ↦ x₁ t - x₂ t
  have hy_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt y (f t * y t) (Ici 0) t := fun t ht ↦
    ((hx₁ t ht).sub (hx₂ t ht)).congr_deriv (by dsimp only [y]; ring)
  have hy_bd : ∀ t ≥ 0, |y t| ≤ B₁ + B₂ := fun t ht ↦
    (abs_sub _ _).trans (add_le_add (hB₁ t ht) (hB₂ t ht))
  have hB12 : 0 ≤ B₁ + B₂ := (abs_nonneg _).trans (hy_bd 0 le_rfl)
  have hlim : Tendsto (fun t : ℝ ↦ L * (B₁ + B₂) * Real.exp (-η * (t - t₀))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -η * (t - t₀)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη)
        (tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (L * (B₁ + B₂))
  have hy0_le : |y t₀| ≤ 0 := by
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun t ↦ ?_
    by_cases ht : t₀ ≤ t
    · have hy_eq := eq_scalarPropagator_mul_of_hasDerivWithinAt hf_cont hy_deriv (ht₀.trans ht) ht₀
      have hprop := hbound t₀ t ht₀ ht
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hprop
      rw [hy_eq, abs_mul, abs_of_pos (scalarPropagator_pos f t₀ t)]
      calc scalarPropagator f t₀ t * |y t|
          ≤ (L * Real.exp (-η * (t - t₀))) * (B₁ + B₂) :=
            mul_le_mul hprop (hy_bd t (ht₀.trans ht)) (abs_nonneg _) (by positivity)
        _ = L * (B₁ + B₂) * Real.exp (-η * (t - t₀)) := by ring
    · have hle : |y t₀| ≤ B₁ + B₂ := hy_bd t₀ ht₀
      have h1 : 1 ≤ Real.exp (-η * (t - t₀)) := Real.one_le_exp (by nlinarith [not_le.mp ht])
      calc |y t₀|
          ≤ 1 * (B₁ + B₂) * 1 := by linarith
        _ ≤ L * (B₁ + B₂) * Real.exp (-η * (t - t₀)) := by gcongr
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hy0_le)

private lemma exists_pos_lower_bound_of_lt_liminf {v : ℝ → ℝ}
    (hlim : 0 < Filter.liminf (fun t ↦ |v t|) Filter.atTop) :
    ∃ δ T₀ : ℝ, 0 < δ ∧ 0 ≤ T₀ ∧ ∀ t ≥ T₀, δ ≤ |v t| := by
  let δ : ℝ := Filter.liminf (fun t ↦ |v t|) Filter.atTop / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hbdd : IsBoundedUnder (· ≥ ·) Filter.atTop (fun t ↦ |v t|) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hev : ∀ᶠ t in Filter.atTop, δ < |v t| :=
    eventually_lt_of_lt_liminf (by dsimp [δ]; linarith) hbdd
  obtain ⟨T', hT'⟩ := eventually_atTop.mp hev
  exact ⟨δ, max 0 T', hδ, le_max_left _ _, fun t ht ↦ (hT' t ((le_max_right _ _).trans ht)).le⟩

private lemma monotoneOn_Ici_of_hasDerivWithinAt_nonneg {h h' : ℝ → ℝ} {a : ℝ}
    (hh : ∀ x ∈ Ici a, HasDerivWithinAt h (h' x) (Ici a) x)
    (hh' : ∀ x ∈ Ici a, 0 ≤ h' x) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) : h s ≤ h t := by
  have hcont : ContinuousOn (fun _ : ℝ ↦ h s) (Icc s t) := continuousOn_const
  have hderiv_const : ∀ x ∈ Ico s t, HasDerivWithinAt (fun _ : ℝ ↦ h s) 0 (Ici x) x :=
    fun x _ ↦ hasDerivWithinAt_const x (Ici x) (h s)
  have hBcont : ContinuousOn h (Icc s t) := fun x hx ↦
    (hh x (hs.trans hx.1)).continuousWithinAt.mono
      (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs))
  have hBderiv : ∀ x ∈ Ico s t, HasDerivWithinAt h (h' x) (Ici x) x := fun x hx ↦
    (hh x (hs.trans hx.1)).mono (Ici_subset_Ici.mpr (hs.trans hx.1))
  exact image_le_of_deriv_right_le_deriv_boundary hcont hderiv_const le_rfl hBcont hBderiv
    (fun x hx ↦ hh' x (hs.trans hx.1)) (right_mem_Icc.mpr hst)

private lemma antitoneOn_Ici_of_hasDerivWithinAt_nonpos {h h' : ℝ → ℝ} {a : ℝ}
    (hh : ∀ x ∈ Ici a, HasDerivWithinAt h (h' x) (Ici a) x)
    (hh' : ∀ x ∈ Ici a, h' x ≤ 0) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) : h t ≤ h s := by
  have hle := monotoneOn_Ici_of_hasDerivWithinAt_nonneg
    (fun x hx ↦ (hh x hx).neg) (fun x hx ↦ neg_nonneg.mpr (hh' x hx)) hs hst
  dsimp only [Pi.neg_apply] at hle
  linarith

private lemma hasBackwardScalarExpDichotomy_of_neg_sol {f v x : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    {M B δ T₀ : ℝ} (hf_bdd : ∀ r ≥ 0, |f r| ≤ M) (hx_bdd : ∀ t ≥ 0, |x t| ≤ B)
    (hx_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t)
    (hδ : 0 < δ) (hT₀ : 0 ≤ T₀) (hv_lb : ∀ t ≥ T₀, δ ≤ v t)
    (hx_neg : ∀ t ≥ T₀, x t < 0) :
    HasBackwardScalarExpDichotomy f 0 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0 le_rfl)
  let y : ℝ → ℝ := fun t ↦ -x t
  have hy_pos : ∀ t ≥ T₀, 0 < y t := fun t ht ↦ neg_pos.mpr (hx_neg t ht)
  have hy_bdd : ∀ t ≥ 0, |y t| ≤ B := fun t ht ↦ by simpa only [y, abs_neg] using hx_bdd t ht
  have hB_pos : 0 < B := lt_of_lt_of_le (hy_pos T₀ le_rfl)
    ((le_abs_self _).trans (hy_bdd T₀ hT₀))
  let C : ℝ := B / δ
  have hC_pos : 0 < C := div_pos hB_pos hδ
  have hy_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt y (f t * y t + (-v t)) (Ici 0) t :=
    fun t ht ↦ ((hx_deriv t ht).neg).congr_deriv (by dsimp only [y]; ring)
  let g : ℝ → ℝ := fun r ↦ -f r
  have hg_cont : ContinuousOn g (Ici 0) := hf_cont.neg
  have hg_bdd : ∀ r ≥ 0, |g r| ≤ M := fun r hr ↦ by simpa only [g, abs_neg] using hf_bdd r hr
  have hint_bd : ∀ s t : ℝ, T₀ ≤ s → s ≤ t → ∫ r in s..t, scalarPropagator g r s ≤ C := by
    intro s t hs hst
    have hs0 : 0 ≤ s := hT₀.trans hs
    have ht0 : 0 ≤ t := hs0.trans hst
    have hy_eq := eq_inhomogSol_of_hasDerivWithinAt hf_cont hv_cont.neg hy_deriv s t hs0 ht0
    rw [inhomogSol_apply] at hy_eq
    have hint_flip : ∫ r in t..s, scalarPropagator f s r * (-v) r =
        ∫ r in s..t, scalarPropagator f s r * v r := by
      simp_rw [Pi.neg_apply, mul_neg]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_symm t s]
    rw [hint_flip] at hy_eq
    have hy_le : y s ≤ B := (le_abs_self _).trans (hy_bdd s hs0)
    have h1_nn : 0 ≤ scalarPropagator f s t * y t :=
      mul_nonneg (scalarPropagator_pos f s t).le (hy_pos t (hs.trans hst)).le
    have hint_le_B : ∫ r in s..t, scalarPropagator f s r * v r ≤ B := by linarith
    have hprop_g : ContinuousOn (fun r ↦ scalarPropagator g r s) (Icc s t) := fun r hr ↦
      ((hasDerivWithinAt_scalarPropagator_fst hg_cont hs0
        (hs0.trans hr.1)).continuousWithinAt).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0))
    have hcont1 : ContinuousOn (fun r ↦ δ * scalarPropagator g r s) (Icc s t) :=
      continuousOn_const.mul hprop_g
    have hprop_f : ContinuousOn (fun r ↦ scalarPropagator f s r) (Icc s t) := fun r hr ↦
      ((hasDerivWithinAt_scalarPropagator_snd hf_cont hs0
        (hs0.trans hr.1)).continuousWithinAt).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0))
    have hcont2 : ContinuousOn (fun r ↦ scalarPropagator f s r * v r) (Icc s t) :=
      hprop_f.mul (hv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0)))
    have hmono : δ * ∫ r in s..t, scalarPropagator g r s ≤
        ∫ r in s..t, scalarPropagator f s r * v r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hst (hcont1.intervalIntegrable_of_Icc hst)
        (hcont2.intervalIntegrable_of_Icc hst) fun r hr ↦ ?_
      change δ * scalarPropagator (fun u ↦ -f u) r s ≤ scalarPropagator f s r * v r
      rw [scalarPropagator_neg_eq_swap]
      calc δ * scalarPropagator f s r
          = scalarPropagator f s r * δ := by ring
        _ ≤ scalarPropagator f s r * v r :=
            mul_le_mul_of_nonneg_left (hv_lb r (hs.trans hr.1))
              (scalarPropagator_pos f s r).le
    have hle_B : δ * ∫ r in s..t, scalarPropagator g r s ≤ B := hmono.trans hint_le_B
    exact (le_div_iff₀' hδ).mpr hle_B
  have h_int_loc : ∀ b : ℝ, IntegrableOn (fun r ↦ scalarPropagator g r T₀) (Ioc T₀ b) := fun b ↦ by
    by_cases hb : T₀ ≤ b
    · have hcont : ContinuousOn (fun r ↦ scalarPropagator g r T₀) (Icc T₀ b) := fun r hr ↦
        ((hasDerivWithinAt_scalarPropagator_fst hg_cont hT₀
          (hT₀.trans hr.1)).continuousWithinAt).mono
          (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₀))
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · rw [Ioc_eq_empty (not_lt.mpr (not_le.mp hb).le)]
      exact integrableOn_empty
  have h_int : IntegrableOn (fun r ↦ scalarPropagator g r T₀) (Ioi T₀) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C T₀ h_int_loc tendsto_id ?_
    filter_upwards [eventually_ge_atTop T₀] with b hb
    have hnorm : ∫ r in T₀..b, ‖scalarPropagator g r T₀‖ =
        ∫ r in T₀..b, scalarPropagator g r T₀ :=
      intervalIntegral.integral_congr fun r _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (scalarPropagator_pos g r T₀)]
    rw [hnorm]
    exact hint_bd T₀ b le_rfl hb
  let H : ℝ → ℝ := fun s ↦ ∫ r in Ioi s, scalarPropagator g r T₀
  let q : ℝ → ℝ := fun s ↦ scalarPropagator g T₀ s * H s
  let φ : ℝ → ℝ := fun r ↦ scalarPropagator g (max 0 r) T₀
  have hφ_cont : Continuous φ := by
    have h1 : ContinuousOn (fun r ↦ scalarPropagator g r T₀) (Ici 0) := fun r hr ↦
      (hasDerivWithinAt_scalarPropagator_fst hg_cont hT₀ hr).continuousWithinAt
    exact h1.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left _ _
  have hH_eq : EqOn H (fun s ↦ H T₀ - ∫ r in T₀..s, φ r) (Ici T₀) := fun s hs ↦ by
    dsimp only [H]
    have hsub := intervalIntegral.integral_Ioi_sub_Ioi h_int hs
    have hint : ∫ r in T₀..s, scalarPropagator g r T₀ = ∫ r in T₀..s, φ r :=
      intervalIntegral.integral_congr fun r hr ↦ by
        have hr0 : 0 ≤ r := hT₀.trans (ordConnected_Ici.uIcc_subset le_rfl hs hr)
        dsimp only [φ]
        rw [max_eq_right hr0]
    linarith
  have hq_deriv : ∀ s ∈ Ici T₀, HasDerivWithinAt q (-g s * q s - 1) (Ici T₀) s := fun s hs ↦ by
    have hs0 : 0 ≤ s := hT₀.trans hs
    have hd_H : HasDerivWithinAt H (-scalarPropagator g s T₀) (Ici T₀) s := by
      have hd_prim := (hφ_cont.integral_hasStrictDerivAt T₀ s).hasDerivAt.hasDerivWithinAt
        (s := Ici T₀)
      have hd_sub := (hasDerivWithinAt_const s (Ici T₀) (H T₀)).sub hd_prim
      have hφs : φ s = scalarPropagator g s T₀ := by dsimp only [φ]; rw [max_eq_right hs0]
      rw [zero_sub, hφs] at hd_sub
      exact hd_sub.congr hH_eq (hH_eq hs)
    have hd_prop : HasDerivWithinAt (fun σ ↦ scalarPropagator g T₀ σ)
        (-g s * scalarPropagator g T₀ s) (Ici T₀) s :=
      (hasDerivWithinAt_scalarPropagator_snd hg_cont hT₀ hs0).mono (Ici_subset_Ici.mpr hT₀)
    have hd_q := hd_prop.mul hd_H
    refine hd_q.congr_deriv ?_
    have hmul : scalarPropagator g T₀ s * scalarPropagator g s T₀ = 1 := by
      rw [scalarPropagator_mul hg_cont hT₀ hs0 hT₀, scalarPropagator_self]
    dsimp only [q]
    calc (-g s * scalarPropagator g T₀ s) * H s +
          scalarPropagator g T₀ s * -scalarPropagator g s T₀
        = -g s * (scalarPropagator g T₀ s * H s) -
            scalarPropagator g T₀ s * scalarPropagator g s T₀ := by ring
      _ = -g s * q s - 1 := by rw [hmul]
  have hq_ub : ∀ s ≥ T₀, q s ≤ C := fun s hs ↦ by
    have hs0 : 0 ≤ s := hT₀.trans hs
    have h_int_s : IntegrableOn (fun r ↦ scalarPropagator g r T₀) (Ioi s) :=
      h_int.mono_set (Ioi_subset_Ioi hs)
    have htend : Tendsto (fun b : ℝ ↦ scalarPropagator g T₀ s *
        ∫ r in s..b, scalarPropagator g r T₀) atTop (𝓝 (q s)) :=
      (intervalIntegral_tendsto_integral_Ioi s h_int_s tendsto_id).const_mul _
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop s] with b hb
    have hpull : scalarPropagator g T₀ s * ∫ r in s..b, scalarPropagator g r T₀ =
        ∫ r in s..b, scalarPropagator g r s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr0 : 0 ≤ r := ordConnected_Ici.uIcc_subset hs0 (hs0.trans hb) hr
      rw [mul_comm, scalarPropagator_mul hg_cont hr0 hT₀ hs0]
    rw [hpull]
    exact hint_bd s b hs hb
  have hq_lb : ∀ s ≥ T₀, Real.exp (-M) ≤ q s := fun s hs ↦ by
    have hs0 : 0 ≤ s := hT₀.trans hs
    have hs1 : s ≤ s + 1 := by linarith
    have hs1_nn : 0 ≤ s + 1 := by linarith
    have h_int_s : IntegrableOn (fun r ↦ scalarPropagator g r T₀) (Ioi s) :=
      h_int.mono_set (Ioi_subset_Ioi hs)
    have hmono_set : ∫ r in s..(s + 1), scalarPropagator g r T₀ ≤ H s := by
      rw [intervalIntegral.integral_of_le hs1]
      exact setIntegral_mono_set h_int_s (Eventually.of_forall fun r ↦
        (scalarPropagator_pos g r T₀).le) Ioc_subset_Ioi_self.eventuallySubset
    have hmul_le : ∫ r in s..(s + 1), scalarPropagator g r s ≤ q s := by
      have hpull : ∫ r in s..(s + 1), scalarPropagator g r s =
          scalarPropagator g T₀ s * ∫ r in s..(s + 1), scalarPropagator g r T₀ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        have hr0 : 0 ≤ r := ordConnected_Ici.uIcc_subset hs0 hs1_nn hr
        rw [mul_comm, scalarPropagator_mul hg_cont hr0 hT₀ hs0]
      rw [hpull]
      exact mul_le_mul_of_nonneg_left hmono_set (scalarPropagator_pos g T₀ s).le
    have hcont_l : ContinuousOn (fun _ : ℝ ↦ Real.exp (-M)) (Icc s (s + 1)) := continuousOn_const
    have hcont_r : ContinuousOn (fun r ↦ scalarPropagator g r s) (Icc s (s + 1)) := fun r hr ↦
      ((hasDerivWithinAt_scalarPropagator_fst hg_cont hs0
        (hs0.trans hr.1)).continuousWithinAt).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0))
    have hbot : Real.exp (-M) ≤ ∫ r in s..(s + 1), scalarPropagator g r s := by
      have hconst : Real.exp (-M) = ∫ _ in s..(s + 1), Real.exp (-M) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on hs1 (hcont_l.intervalIntegrable_of_Icc hs1)
        (hcont_r.intervalIntegrable_of_Icc hs1) fun r hr ↦ ?_
      simpa only [mul_one] using exp_neg_mul_le_scalarPropagator (R := 1) hg_bdd
        (hs0.trans hr.1) hs0 (by rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2])
    exact hbot.trans hmul_le
  have hC_ge : 1 ≤ C * Real.exp M := by
    have h1 := (hq_lb T₀ le_rfl).trans (hq_ub T₀ le_rfl)
    calc 1
        = Real.exp (-M) * Real.exp M := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ C * Real.exp M := by gcongr
  let h : ℝ → ℝ := fun r ↦ q r * scalarPropagator g r T₀ * Real.exp (r / C)
  have hh_deriv : ∀ r ∈ Ici T₀,
      HasDerivWithinAt h (scalarPropagator g r T₀ * Real.exp (r / C) * (q r / C - 1))
        (Ici T₀) r := fun r hr ↦ by
    have hr0 : 0 ≤ r := hT₀.trans hr
    have hd_prop : HasDerivWithinAt (fun u ↦ scalarPropagator g u T₀)
        (g r * scalarPropagator g r T₀) (Ici T₀) r :=
      (hasDerivWithinAt_scalarPropagator_fst hg_cont hT₀ hr0).mono (Ici_subset_Ici.mpr hT₀)
    have hd_exp : HasDerivWithinAt (fun u ↦ Real.exp (u / C)) (C⁻¹ * Real.exp (r / C))
        (Ici T₀) r := by
      have hfun : (fun u : ℝ ↦ u / C) = fun u ↦ C⁻¹ * u := by ext u; ring
      have hd_lin : HasDerivAt (fun u ↦ u / C) C⁻¹ r := by
        rw [hfun]
        simpa only [mul_one] using (hasDerivAt_id' r).const_mul C⁻¹
      exact (hd_lin.exp.hasDerivWithinAt (s := Ici T₀)).congr_deriv (by ring)
    have hd_prod := ((hq_deriv r hr).mul hd_prop).mul hd_exp
    refine hd_prod.congr_deriv ?_
    dsimp only [Pi.mul_apply]
    field_simp [hC_pos.ne']
    ring
  have hh_nonpos : ∀ r ∈ Ici T₀,
      scalarPropagator g r T₀ * Real.exp (r / C) * (q r / C - 1) ≤ 0 := fun r hr ↦ by
    have hq_div : q r / C - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hC_pos]
      exact hq_ub r hr
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (scalarPropagator_pos _ _ _).le (Real.exp_pos _).le) hq_div
  refine hasBackwardScalarExpDichotomy_of_tail hf_cont hf_bdd hT₀ hC_ge (inv_pos.mpr hC_pos) ?_
  intro t s hs hst
  have hs0 : 0 ≤ s := hT₀.trans hs
  have ht0 : 0 ≤ t := hs0.trans hst
  have hle : h t ≤ h s := antitoneOn_Ici_of_hasDerivWithinAt_nonpos hh_deriv hh_nonpos hs hst
  have hqt_pos : 0 < q t := (Real.exp_pos _).trans_le (hq_lb t (hs.trans hst))
  have h_fac : 0 < scalarPropagator g T₀ s * (q t)⁻¹ * Real.exp (-t / C) :=
    mul_pos (mul_pos (scalarPropagator_pos _ _ _) (inv_pos.mpr hqt_pos)) (Real.exp_pos _)
  have hmul := mul_le_mul_of_nonneg_right hle h_fac.le
  have hcoc : scalarPropagator g t T₀ * scalarPropagator g T₀ s = scalarPropagator g t s :=
    scalarPropagator_mul hg_cont ht0 hT₀ hs0
  have hcoc_s : scalarPropagator g s T₀ * scalarPropagator g T₀ s = 1 := by
    rw [scalarPropagator_mul hg_cont hs0 hT₀ hs0, scalarPropagator_self]
  have hexp_t : Real.exp (t / C) * Real.exp (-t / C) = 1 := by
    rw [← Real.exp_add, show t / C + -t / C = 0 by ring, Real.exp_zero]
  have hexp_s : Real.exp (s / C) * Real.exp (-t / C) = Real.exp (-C⁻¹ * (t - s)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hC_pos.ne']
    ring
  have hleft : scalarPropagator g t s =
      h t * (scalarPropagator g T₀ s * (q t)⁻¹ * Real.exp (-t / C)) := by
    dsimp only [h]
    calc scalarPropagator g t s
        = scalarPropagator g t T₀ * scalarPropagator g T₀ s := hcoc.symm
      _ = (q t * (q t)⁻¹) * (scalarPropagator g t T₀ * scalarPropagator g T₀ s) *
            (Real.exp (t / C) * Real.exp (-t / C)) := by
          rw [mul_inv_cancel₀ hqt_pos.ne', hexp_t, one_mul, mul_one]
      _ = (q t * scalarPropagator g t T₀ * Real.exp (t / C)) *
            (scalarPropagator g T₀ s * (q t)⁻¹ * Real.exp (-t / C)) := by ring
  have hright : h s * (scalarPropagator g T₀ s * (q t)⁻¹ * Real.exp (-t / C)) =
      (q s / q t) * Real.exp (-C⁻¹ * (t - s)) := by
    dsimp only [h]
    calc (q s * scalarPropagator g s T₀ * Real.exp (s / C)) *
          (scalarPropagator g T₀ s * (q t)⁻¹ * Real.exp (-t / C))
        = (q s * (q t)⁻¹) * (scalarPropagator g s T₀ * scalarPropagator g T₀ s) *
            (Real.exp (s / C) * Real.exp (-t / C)) := by ring
      _ = (q s / q t) * Real.exp (-C⁻¹ * (t - s)) := by
          rw [hcoc_s, hexp_s, mul_one, div_eq_mul_inv]
  rw [← hleft, hright] at hmul
  have hqt_lb : Real.exp (-M) ≤ q t := hq_lb t (hs.trans hst)
  have hq_ratio : q s / q t ≤ C * Real.exp M := by
    calc q s / q t
        ≤ C / Real.exp (-M) := div_le_div₀ hC_pos.le (hq_ub s hs) (Real.exp_pos _) hqt_lb
      _ = C * Real.exp M := by rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  change scalarPropagator f s t ≤ _
  rw [← scalarPropagator_neg_eq_swap]
  exact hmul.trans (mul_le_mul_of_nonneg_right hq_ratio (Real.exp_pos _).le)

private lemma hasForwardScalarExpDichotomy_of_exists_nonneg_sol {f v x : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    {M B δ T₀ t₁ : ℝ} (hf_bdd : ∀ r ≥ 0, |f r| ≤ M) (hx_bdd : ∀ t ≥ 0, |x t| ≤ B)
    (hx_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t)
    (hδ : 0 < δ) (hT₀ : 0 ≤ T₀) (hv_lb : ∀ t ≥ T₀, δ ≤ v t)
    (ht₁ : T₀ ≤ t₁) (hx₁ : 0 ≤ x t₁) :
    HasForwardScalarExpDichotomy f 0 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0 le_rfl)
  let T₁ : ℝ := t₁ + 1
  have hT₁_ge : T₀ ≤ T₁ := by dsimp [T₁]; linarith
  have hT₁_nonneg : 0 ≤ T₁ := hT₀.trans hT₁_ge
  have hx_pos : ∀ s ≥ T₁, 0 < x s := fun s hs ↦ by
    have ht₁_nn : 0 ≤ t₁ := hT₀.trans ht₁
    have hs_nn : 0 ≤ s := hT₁_nonneg.trans hs
    have hst₁ : t₁ ≤ s := by dsimp [T₁] at hs; linarith
    have hs_sub : 1 ≤ s - t₁ := by dsimp [T₁] at hs; linarith
    rw [eq_inhomogSol_of_hasDerivWithinAt hf_cont hv_cont hx_deriv s t₁ hs_nn ht₁_nn,
      inhomogSol_apply]
    have h1_nn : 0 ≤ scalarPropagator f s t₁ * x t₁ :=
      mul_nonneg (scalarPropagator_pos f s t₁).le hx₁
    have hconst : ContinuousOn (fun _ : ℝ ↦ Real.exp (-M * (s - t₁)) * δ) (Icc t₁ s) :=
      continuousOn_const
    have hprop_f : ContinuousOn (fun r ↦ scalarPropagator f s r) (Icc t₁ s) := fun r hr ↦
      ((hasDerivWithinAt_scalarPropagator_snd hf_cont hs_nn
        (ht₁_nn.trans hr.1)).continuousWithinAt).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁_nn))
    have hcont : ContinuousOn (fun r ↦ scalarPropagator f s r * v r) (Icc t₁ s) :=
      hprop_f.mul (hv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁_nn)))
    have hint_pos : 0 < ∫ r in t₁..s, scalarPropagator f s r * v r := by
      have hlow : (s - t₁) * (Real.exp (-M * (s - t₁)) * δ) =
          ∫ _ in t₁..s, Real.exp (-M * (s - t₁)) * δ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      have hmono : ∫ _ in t₁..s, Real.exp (-M * (s - t₁)) * δ ≤
          ∫ r in t₁..s, scalarPropagator f s r * v r := by
        refine intervalIntegral.integral_mono_on hst₁ (hconst.intervalIntegrable_of_Icc hst₁)
          (hcont.intervalIntegrable_of_Icc hst₁) fun r hr ↦ ?_
        have hr0 : 0 ≤ r := ht₁_nn.trans hr.1
        have hprop_ge : Real.exp (-M * (s - t₁)) ≤ scalarPropagator f s r :=
          exp_neg_mul_le_scalarPropagator hf_bdd hs_nn hr0
            (by rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]; linarith [hr.1])
        exact mul_le_mul hprop_ge (hv_lb r (ht₁.trans hr.1)) hδ.le
          (scalarPropagator_pos _ _ _).le
      have hprod_pos : 0 < (s - t₁) * (Real.exp (-M * (s - t₁)) * δ) := by positivity
      linarith
    linarith
  have hB_pos : 0 < B := lt_of_lt_of_le (hx_pos T₁ le_rfl)
    ((le_abs_self _).trans (hx_bdd T₁ hT₁_nonneg))
  let C : ℝ := B / δ
  have hC_pos : 0 < C := div_pos hB_pos hδ
  have hint_bd : ∀ s t : ℝ, T₁ ≤ s → s ≤ t → ∫ r in s..t, scalarPropagator f t r ≤ C := by
    intro s t hs hst
    have hs0 : 0 ≤ s := hT₁_nonneg.trans hs
    have ht0 : 0 ≤ t := hs0.trans hst
    have hxt := eq_inhomogSol_of_hasDerivWithinAt hf_cont hv_cont hx_deriv t s ht0 hs0
    rw [inhomogSol_apply] at hxt
    have h1_nn : 0 ≤ scalarPropagator f t s * x s :=
      mul_nonneg (scalarPropagator_pos f t s).le (hx_pos s hs).le
    have hxt_le : x t ≤ B := (le_abs_self _).trans (hx_bdd t ht0)
    have hint_le_B : ∫ r in s..t, scalarPropagator f t r * v r ≤ B := by linarith
    have hprop_f : ContinuousOn (fun r ↦ scalarPropagator f t r) (Icc s t) := fun r hr ↦
      ((hasDerivWithinAt_scalarPropagator_snd hf_cont ht0
        (hs0.trans hr.1)).continuousWithinAt).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0))
    have hcont1 : ContinuousOn (fun r ↦ δ * scalarPropagator f t r) (Icc s t) :=
      continuousOn_const.mul hprop_f
    have hcont2 : ContinuousOn (fun r ↦ scalarPropagator f t r * v r) (Icc s t) :=
      hprop_f.mul (hv_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0)))
    have hmono : δ * ∫ r in s..t, scalarPropagator f t r ≤
        ∫ r in s..t, scalarPropagator f t r * v r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hst (hcont1.intervalIntegrable_of_Icc hst)
        (hcont2.intervalIntegrable_of_Icc hst) fun r hr ↦ ?_
      calc δ * scalarPropagator f t r
          = scalarPropagator f t r * δ := by ring
        _ ≤ scalarPropagator f t r * v r :=
            mul_le_mul_of_nonneg_left (hv_lb r (hT₁_ge.trans (hs.trans hr.1)))
              (scalarPropagator_pos f t r).le
    exact (le_div_iff₀' hδ).mpr (hmono.trans hint_le_B)
  let p : ℝ → ℝ := inhomogSol f (fun _ ↦ 1) T₁ 0
  have hp_eq : ∀ t : ℝ, p t = ∫ r in T₁..t, scalarPropagator f t r := fun t ↦ by
    dsimp only [p]
    simp only [inhomogSol_apply, mul_zero, zero_add, mul_one]
  have hp_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt p (f t * p t + 1) (Ici 0) t := fun t ht ↦ by
    simpa only [Pi.one_apply] using
      hasDerivWithinAt_inhomogSol hf_cont continuousOn_const hT₁_nonneg 0 t ht
  let Tstar : ℝ := T₁ + 1
  have hTstar_ge : T₁ ≤ Tstar := by dsimp [Tstar]; linarith
  have hTstar_nn : 0 ≤ Tstar := hT₁_nonneg.trans hTstar_ge
  have hp_ub : ∀ t ≥ Tstar, p t ≤ C := fun t ht ↦ by
    rw [hp_eq]
    exact hint_bd T₁ t le_rfl (hTstar_ge.trans ht)
  have hp_lb : ∀ t ≥ Tstar, Real.exp (-M) ≤ p t := fun t ht ↦ by
    have ht0 : 0 ≤ t := hTstar_nn.trans ht
    have ht1 : T₁ ≤ t - 1 := by dsimp [Tstar] at ht; linarith
    have ht1_nn : 0 ≤ t - 1 := hT₁_nonneg.trans ht1
    have hcont : ContinuousOn (fun r ↦ scalarPropagator f t r) (Icc T₁ t) := fun r hr ↦
      ((hasDerivWithinAt_scalarPropagator_snd hf_cont ht0
        (hT₁_nonneg.trans hr.1)).continuousWithinAt).mono
        (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₁_nonneg))
    have hint1 : IntervalIntegrable (fun r ↦ scalarPropagator f t r) volume T₁ (t - 1) :=
      (hcont.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc ht1
    have hint2 : IntervalIntegrable (fun r ↦ scalarPropagator f t r) volume (t - 1) t :=
      (hcont.mono (Icc_subset_Icc ht1 le_rfl)).intervalIntegrable_of_Icc (by linarith)
    have hsplit : p t = (∫ r in T₁..(t - 1), scalarPropagator f t r) +
        ∫ r in (t - 1)..t, scalarPropagator f t r := by
      rw [hp_eq, intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hnonneg : 0 ≤ ∫ r in T₁..(t - 1), scalarPropagator f t r :=
      intervalIntegral.integral_nonneg ht1 fun r _ ↦ (scalarPropagator_pos f t r).le
    have hcont_l : ContinuousOn (fun _ : ℝ ↦ Real.exp (-M)) (Icc (t - 1) t) := continuousOn_const
    have hcont_r : ContinuousOn (fun r ↦ scalarPropagator f t r) (Icc (t - 1) t) :=
      hcont.mono (Icc_subset_Icc ht1 le_rfl)
    have hbot : Real.exp (-M) ≤ ∫ r in (t - 1)..t, scalarPropagator f t r := by
      have hconst : Real.exp (-M) = ∫ _ in (t - 1)..t, Real.exp (-M) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont_l.intervalIntegrable_of_Icc (by linarith))
        (hcont_r.intervalIntegrable_of_Icc (by linarith)) fun r hr ↦ ?_
      simpa only [mul_one] using exp_neg_mul_le_scalarPropagator (R := 1) hf_bdd ht0
        (ht1_nn.trans hr.1) (by rw [abs_of_nonneg (sub_nonneg.mpr hr.2)]; linarith [hr.1])
    linarith
  have hC_ge : 1 ≤ C * Real.exp M := by
    have h1 := (hp_lb Tstar le_rfl).trans (hp_ub Tstar le_rfl)
    calc 1
        = Real.exp (-M) * Real.exp M := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ C * Real.exp M := by gcongr
  let k : ℝ → ℝ := fun r ↦ p r * scalarPropagator f Tstar r * Real.exp (-r / C)
  have hk_deriv : ∀ r ∈ Ici Tstar,
      HasDerivWithinAt k (scalarPropagator f Tstar r * Real.exp (-r / C) * (1 - p r / C))
        (Ici Tstar) r := fun r hr ↦ by
    have hr0 : 0 ≤ r := hTstar_nn.trans hr
    have hd_p : HasDerivWithinAt p (f r * p r + 1) (Ici Tstar) r :=
      (hp_deriv r hr0).mono (Ici_subset_Ici.mpr hTstar_nn)
    have hd_prop : HasDerivWithinAt (fun u ↦ scalarPropagator f Tstar u)
        (-f r * scalarPropagator f Tstar r) (Ici Tstar) r :=
      (hasDerivWithinAt_scalarPropagator_snd hf_cont hTstar_nn hr0).mono
        (Ici_subset_Ici.mpr hTstar_nn)
    have hd_exp : HasDerivWithinAt (fun u ↦ Real.exp (-u / C))
        (-C⁻¹ * Real.exp (-r / C)) (Ici Tstar) r := by
      have hfun : (fun u : ℝ ↦ -u / C) = fun u ↦ -C⁻¹ * u := by ext u; ring
      have hd_lin : HasDerivAt (fun u ↦ -u / C) (-C⁻¹) r := by
        rw [hfun]
        simpa only [mul_one] using (hasDerivAt_id' r).const_mul (-C⁻¹)
      exact (hd_lin.exp.hasDerivWithinAt (s := Ici Tstar)).congr_deriv (by ring)
    have hd_prod := (hd_p.mul hd_prop).mul hd_exp
    refine hd_prod.congr_deriv ?_
    dsimp only [Pi.mul_apply]
    field_simp [hC_pos.ne']
    ring
  have hk_nonneg : ∀ r ∈ Ici Tstar,
      0 ≤ scalarPropagator f Tstar r * Real.exp (-r / C) * (1 - p r / C) := fun r hr ↦ by
    have hsub : 0 ≤ 1 - p r / C := by
      rw [sub_nonneg, div_le_one hC_pos]
      exact hp_ub r hr
    exact mul_nonneg (mul_nonneg (scalarPropagator_pos _ _ _).le (Real.exp_pos _).le) hsub
  refine hasForwardScalarExpDichotomy_of_tail hf_cont hf_bdd hTstar_nn hC_ge (inv_pos.mpr hC_pos) ?_
  intro t s hs hst
  have hs0 : 0 ≤ s := hTstar_nn.trans hs
  have ht0 : 0 ≤ t := hs0.trans hst
  have hle : k s ≤ k t := monotoneOn_Ici_of_hasDerivWithinAt_nonneg hk_deriv hk_nonneg hs hst
  have hps_pos : 0 < p s := (Real.exp_pos _).trans_le (hp_lb s hs)
  have h_fac : 0 < scalarPropagator f t Tstar * (p s)⁻¹ * Real.exp (s / C) :=
    mul_pos (mul_pos (scalarPropagator_pos _ _ _) (inv_pos.mpr hps_pos)) (Real.exp_pos _)
  have hmul := mul_le_mul_of_nonneg_right hle h_fac.le
  have hcoc : scalarPropagator f t Tstar * scalarPropagator f Tstar s = scalarPropagator f t s :=
    scalarPropagator_mul hf_cont ht0 hTstar_nn hs0
  have hcoc_t : scalarPropagator f Tstar t * scalarPropagator f t Tstar = 1 := by
    rw [scalarPropagator_mul hf_cont hTstar_nn ht0 hTstar_nn, scalarPropagator_self]
  have hexp_s : Real.exp (-s / C) * Real.exp (s / C) = 1 := by
    rw [← Real.exp_add, show -s / C + s / C = 0 by ring, Real.exp_zero]
  have hexp_t : Real.exp (-t / C) * Real.exp (s / C) = Real.exp (-C⁻¹ * (t - s)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hC_pos.ne']
    ring
  have hleft : scalarPropagator f t s =
      k s * (scalarPropagator f t Tstar * (p s)⁻¹ * Real.exp (s / C)) := by
    dsimp only [k]
    calc scalarPropagator f t s
        = scalarPropagator f t Tstar * scalarPropagator f Tstar s := hcoc.symm
      _ = (p s * (p s)⁻¹) * (scalarPropagator f Tstar s * scalarPropagator f t Tstar) *
            (Real.exp (-s / C) * Real.exp (s / C)) := by
          rw [mul_inv_cancel₀ hps_pos.ne', hexp_s, one_mul, mul_one, mul_comm
            (scalarPropagator f Tstar s)]
      _ = (p s * scalarPropagator f Tstar s * Real.exp (-s / C)) *
            (scalarPropagator f t Tstar * (p s)⁻¹ * Real.exp (s / C)) := by ring
  have hright : k t * (scalarPropagator f t Tstar * (p s)⁻¹ * Real.exp (s / C)) =
      (p t / p s) * Real.exp (-C⁻¹ * (t - s)) := by
    dsimp only [k]
    calc (p t * scalarPropagator f Tstar t * Real.exp (-t / C)) *
          (scalarPropagator f t Tstar * (p s)⁻¹ * Real.exp (s / C))
        = (p t * (p s)⁻¹) * (scalarPropagator f Tstar t * scalarPropagator f t Tstar) *
            (Real.exp (-t / C) * Real.exp (s / C)) := by ring
      _ = (p t / p s) * Real.exp (-C⁻¹ * (t - s)) := by
          rw [hcoc_t, hexp_t, mul_one, div_eq_mul_inv]
  rw [← hleft, hright] at hmul
  have hp_ratio : p t / p s ≤ C * Real.exp M := by
    calc p t / p s
        ≤ C / Real.exp (-M) := div_le_div₀ hC_pos.le (hp_ub t (hs.trans hst)) (Real.exp_pos _)
          (hp_lb s hs)
      _ = C * Real.exp M := by rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  exact hmul.trans (mul_le_mul_of_nonneg_right hp_ratio (Real.exp_pos _).le)

private lemma hasScalarExpDichotomy_of_pos_forcing {f v x : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hv_cont : ContinuousOn v (Ici 0))
    {M B δ T₀ : ℝ} (hf_bdd : ∀ r ≥ 0, |f r| ≤ M) (hx_bdd : ∀ t ≥ 0, |x t| ≤ B)
    (hx_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t)
    (hδ : 0 < δ) (hT₀ : 0 ≤ T₀) (hv_lb : ∀ t ≥ T₀, δ ≤ v t) :
    HasScalarExpDichotomy f 0 := by
  by_cases hneg : ∀ t ≥ T₀, x t < 0
  · exact Or.inr (hasBackwardScalarExpDichotomy_of_neg_sol hf_cont hv_cont hf_bdd hx_bdd
      hx_deriv hδ hT₀ hv_lb hneg)
  · push Not at hneg
    obtain ⟨t₁, ht₁, hx₁⟩ := hneg
    exact Or.inl (hasForwardScalarExpDichotomy_of_exists_nonneg_sol hf_cont hv_cont hf_bdd hx_bdd
      hx_deriv hδ hT₀ hv_lb ht₁ hx₁)

private lemma hasScalarExpDichotomy_of_liminf_pos_bounded {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M)
    {v x : ℝ → ℝ} (hv_cont : ContinuousOn v (Ici 0))
    (hlim : 0 < Filter.liminf (fun t ↦ |v t|) Filter.atTop)
    (hx_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t)
    (hx_bdd : ∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx) :
    HasScalarExpDichotomy f 0 := by
  obtain ⟨M, hM⟩ := hf_bdd
  obtain ⟨B, hB⟩ := hx_bdd
  obtain ⟨δ, T₀, hδ, hT₀, h_abs_lb⟩ := exists_pos_lower_bound_of_lt_liminf hlim
  have hv_ne : ∀ t ≥ T₀, v t ≠ 0 := fun t ht h0 ↦ by
    have hle := h_abs_lb t ht
    rw [h0, abs_zero] at hle
    linarith
  have hv_cont_T₀ : ContinuousOn v (Ici T₀) := hv_cont.mono (Ici_subset_Ici.mpr hT₀)
  rcases lt_trichotomy (v T₀) 0 with hT₀_neg | hT₀_zero | hT₀_pos
  · have hv_neg : ∀ t ≥ T₀, v t ≤ -δ := fun t ht ↦ by
      have h_not_pos : ¬ 0 ≤ v t := fun hvt ↦ by
        obtain ⟨c, hc, hc0⟩ := isPreconnected_Ici.intermediate_value₂
          (self_mem_Ici (a := T₀)) ht hv_cont_T₀ continuousOn_const hT₀_neg.le hvt
        exact hv_ne c hc hc0
      have hlt : v t < 0 := lt_of_not_ge h_not_pos
      have hle := h_abs_lb t ht
      rw [abs_of_neg hlt] at hle
      linarith
    have hx_neg_deriv : ∀ t ∈ Ici 0, HasDerivWithinAt (-x) (f t * (-x t) + (-v t)) (Ici 0) t :=
      fun t ht ↦ ((hx_deriv t ht).neg).congr_deriv (by ring)
    exact hasScalarExpDichotomy_of_pos_forcing hf_cont hv_cont.neg hM
      (fun t ht ↦ by simpa only [Pi.neg_apply, abs_neg] using hB t ht)
      hx_neg_deriv hδ hT₀ (fun t ht ↦ by dsimp only [Pi.neg_apply]; linarith [hv_neg t ht])
  · exact False.elim (hv_ne T₀ le_rfl hT₀_zero)
  · have hv_pos : ∀ t ≥ T₀, δ ≤ v t := fun t ht ↦ by
      have h_not_neg : ¬ v t ≤ 0 := fun hvt ↦ by
        obtain ⟨c, hc, hc0⟩ := isPreconnected_Ici.intermediate_value₂
          ht (self_mem_Ici (a := T₀)) hv_cont_T₀ continuousOn_const hvt hT₀_pos.le
        exact hv_ne c hc hc0
      have hgt : 0 < v t := lt_of_not_ge h_not_neg
      have hle := h_abs_lb t ht
      rw [abs_of_pos hgt] at hle
      exact hle
    exact hasScalarExpDichotomy_of_pos_forcing hf_cont hv_cont hM hB hx_deriv hδ hT₀ hv_pos

/-- **Half-line Coppel admissibility theorem (`(a) ↔ (b)`)**: `x' = f(t) x` has a half-line
exponential dichotomy at `0` if and only if for every bounded continuous forcing `v` on `[0, ∞)`,
`x' = f(t) x + v(t)` admits at least one bounded solution on `[0, ∞)`. -/
theorem hasScalarExpDichotomy_zero_iff_forall_bounded_inhomog {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    HasScalarExpDichotomy f 0 ↔
      ∀ v : ℝ → ℝ, ContinuousOn v (Ici 0) → (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) →
        ∃ x : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) ∧
          (∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx) := by
  constructor
  · rintro (hfwd | hbwd) v hv_cont ⟨Mv, hv_bdd⟩
    · refine ⟨inhomogSol f v 0 0, hasDerivWithinAt_inhomogSol hf_cont hv_cont le_rfl 0, ?_⟩
      exact forall_bounded_of_hasForwardScalarExpDichotomy hf_cont hv_cont hv_bdd hfwd
        (hasDerivWithinAt_inhomogSol hf_cont hv_cont le_rfl 0)
    · exact (existsUnique_bounded_of_hasBackwardScalarExpDichotomy hf_cont hv_cont hv_bdd hbwd).1
  · intro hall
    obtain ⟨x, hx_deriv, hx_bdd⟩ :=
      hall (fun _ ↦ 1) continuousOn_const ⟨1, fun _ _ ↦ by norm_num⟩
    have hlim : 0 < Filter.liminf (fun _ : ℝ ↦ |(1 : ℝ)|) Filter.atTop := by
      simp
    exact hasScalarExpDichotomy_of_liminf_pos_bounded hf_cont hf_bdd continuousOn_const
      hlim hx_deriv hx_bdd

/-- **Half-line Coppel admissibility theorem (`(a) ↔ (c)`)**: `x' = f(t) x` has a half-line
exponential dichotomy at `0` if and only if `z'(t) = f(t) z(t) + 1` admits a bounded solution
on `[0, ∞)`. -/
theorem hasScalarExpDichotomy_zero_iff_bounded_one {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    HasScalarExpDichotomy f 0 ↔
      ∃ z : ℝ → ℝ,
        (∀ t ∈ Ici 0, HasDerivWithinAt z (f t * z t + 1) (Ici 0) t) ∧
        (∃ Bz : ℝ, ∀ t ≥ 0, |z t| ≤ Bz) := by
  constructor
  · intro hdic
    exact (hasScalarExpDichotomy_zero_iff_forall_bounded_inhomog hf_cont hf_bdd).mp hdic
      (fun _ ↦ 1) continuousOn_const ⟨1, fun _ _ ↦ by norm_num⟩
  · rintro ⟨z, hz_deriv, hz_bdd⟩
    have hlim : 0 < Filter.liminf (fun _ : ℝ ↦ |(1 : ℝ)|) Filter.atTop := by
      simp
    exact hasScalarExpDichotomy_of_liminf_pos_bounded hf_cont hf_bdd continuousOn_const
      hlim hz_deriv hz_bdd

/-- **Half-line Coppel admissibility theorem (`(a) ↔ (d)`)**: `x' = f(t) x` has a half-line
exponential dichotomy at `0` if and only if there exist a bounded continuous forcing `v` with
`0 < liminf_{t → ∞} |v(t)|` and a bounded solution `x` of `x' = f(t) x + v(t)` on `[0, ∞)`. -/
theorem hasScalarExpDichotomy_zero_iff_exists_liminf_pos_bounded {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    HasScalarExpDichotomy f 0 ↔
      ∃ v : ℝ → ℝ, ContinuousOn v (Ici 0) ∧ (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) ∧
        (0 < Filter.liminf (fun t ↦ |v t|) Filter.atTop) ∧
        ∃ x : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) ∧
          (∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx) := by
  constructor
  · intro hdic
    obtain ⟨z, hz_deriv, hz_bdd⟩ :=
      (hasScalarExpDichotomy_zero_iff_bounded_one hf_cont hf_bdd).mp hdic
    exact ⟨fun _ ↦ 1, continuousOn_const, ⟨1, fun _ _ ↦ by norm_num⟩, by simp, z, hz_deriv,
      hz_bdd⟩
  · rintro ⟨v, hv_cont, _, hlim, x, hx_deriv, hx_bdd⟩
    exact hasScalarExpDichotomy_of_liminf_pos_bounded hf_cont hf_bdd hv_cont hlim hx_deriv hx_bdd

/-- **Half-line Coppel sign characterization (`(i)`)**: `β⁺(f) < 0` if and only if for every
bounded continuous forcing `v` on `[0, ∞)`, all solutions of `x' = f(t) x + v(t)` on `[0, ∞)`
are bounded. -/
theorem bohlUpper_neg_iff_forall_inhomog_bounded {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    bohlUpper f < 0 ↔
      ∀ v : ℝ → ℝ, ContinuousOn v (Ici 0) → (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) →
        ∀ x : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) →
          ∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx := by
  constructor
  · intro hneg v hv_cont ⟨Mv, hv_bdd⟩ x hx
    have hfwd := (hasForwardScalarExpDichotomy_iff hf_bdd 0).mpr hneg
    exact forall_bounded_of_hasForwardScalarExpDichotomy hf_cont hv_cont hv_bdd hfwd hx
  · intro hall
    have hex : ∀ v : ℝ → ℝ, ContinuousOn v (Ici 0) → (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) →
        ∃ x : ℝ → ℝ, (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) ∧
          (∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx) := fun v hv_cont hv_bdd ↦
      ⟨inhomogSol f v 0 0, hasDerivWithinAt_inhomogSol hf_cont hv_cont le_rfl 0,
        hall v hv_cont hv_bdd _ (hasDerivWithinAt_inhomogSol hf_cont hv_cont le_rfl 0)⟩
    have hdic := (hasScalarExpDichotomy_zero_iff_forall_bounded_inhomog hf_cont hf_bdd).mpr hex
    rcases hdic with hfwd | hbwd
    · exact (hasForwardScalarExpDichotomy_iff hf_bdd 0).mp hfwd
    · have hpos : 0 < bohlLower f := (hasBackwardScalarExpDichotomy_iff hf_bdd 0).mp hbwd
      have hsol : ∀ t ∈ Ici 0,
          HasDerivWithinAt (fun τ ↦ scalarPropagator f τ 0)
            (f t * scalarPropagator f t 0 + 0) (Ici 0) t := fun t ht ↦ by
        simpa only [add_zero] using hasDerivWithinAt_scalarPropagator_fst hf_cont le_rfl ht
      obtain ⟨Bx, hBx⟩ :=
        hall (fun _ ↦ 0) continuousOn_const ⟨0, fun _ _ ↦ by norm_num⟩ _ hsol
      have htend := tendsto_atTop_abs_of_bohlLower_pos hf_cont hf_bdd hpos
        (fun t ht ↦ by simpa only [add_zero] using hsol t ht) le_rfl
        (by rw [scalarPropagator_self]; exact one_ne_zero)
      obtain ⟨t, ht_gt, ht0⟩ :=
        ((tendsto_atTop.mp htend (Bx + 1)).and (eventually_ge_atTop (0 : ℝ))).exists
      linarith [hBx t ht0]

/-- **Half-line Coppel sign characterization (`(ii)`)**: `0 < β⁻(f)` if and only if for every
bounded continuous forcing `v` on `[0, ∞)`, `x' = f(t) x + v(t)` admits a unique bounded
solution on `[0, ∞)`. -/
theorem bohlLower_pos_iff_existsUnique_bounded_inhomog {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_bdd : ∃ M : ℝ, ∀ t ≥ 0, |f t| ≤ M) :
    0 < bohlLower f ↔
      ∀ v : ℝ → ℝ, ContinuousOn v (Ici 0) → (∃ Mv : ℝ, ∀ t ≥ 0, |v t| ≤ Mv) →
        (∃ x : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x (f t * x t + v t) (Ici 0) t) ∧
          (∃ Bx : ℝ, ∀ t ≥ 0, |x t| ≤ Bx)) ∧
        (∀ x₁ x₂ : ℝ → ℝ,
          (∀ t ∈ Ici 0, HasDerivWithinAt x₁ (f t * x₁ t + v t) (Ici 0) t) →
          (∃ B₁ : ℝ, ∀ t ≥ 0, |x₁ t| ≤ B₁) →
          (∀ t ∈ Ici 0, HasDerivWithinAt x₂ (f t * x₂ t + v t) (Ici 0) t) →
          (∃ B₂ : ℝ, ∀ t ≥ 0, |x₂ t| ≤ B₂) →
          EqOn x₁ x₂ (Ici 0)) := by
  constructor
  · intro hpos v hv_cont ⟨Mv, hv_bdd⟩
    have hbwd := (hasBackwardScalarExpDichotomy_iff hf_bdd 0).mpr hpos
    exact existsUnique_bounded_of_hasBackwardScalarExpDichotomy hf_cont hv_cont hv_bdd hbwd
  · intro hall
    have hdic := (hasScalarExpDichotomy_zero_iff_forall_bounded_inhomog hf_cont hf_bdd).mpr
      fun v hv_cont hv_bdd ↦ (hall v hv_cont hv_bdd).1
    rcases hdic with hfwd | hbwd
    · have hneg : bohlUpper f < 0 := (hasForwardScalarExpDichotomy_iff hf_bdd 0).mp hfwd
      have h0_sol : ∀ t ∈ Ici 0, HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
          (f t * (0 : ℝ) + 0) (Ici 0) t := fun t _ ↦ by
        simpa only [mul_zero, add_zero] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
      have h1_sol : ∀ t ∈ Ici 0, HasDerivWithinAt (fun τ ↦ scalarPropagator f τ 0)
          (f t * scalarPropagator f t 0 + 0) (Ici 0) t := fun t ht ↦ by
        simpa only [add_zero] using hasDerivWithinAt_scalarPropagator_fst hf_cont le_rfl ht
      have h1_bdd := (bohlUpper_neg_iff_forall_inhomog_bounded hf_cont hf_bdd).mp hneg
        (fun _ ↦ 0) continuousOn_const ⟨0, fun _ _ ↦ by norm_num⟩ _ h1_sol
      have heq := (hall (fun _ ↦ 0) continuousOn_const ⟨0, fun _ _ ↦ by norm_num⟩).2
        (fun _ ↦ 0) (fun τ ↦ scalarPropagator f τ 0) h0_sol ⟨0, fun _ _ ↦ by norm_num⟩
        h1_sol h1_bdd
      have h01 := heq (self_mem_Ici (a := (0 : ℝ)))
      dsimp only at h01
      rw [scalarPropagator_self] at h01
      exact False.elim (zero_ne_one h01)
    · exact (hasBackwardScalarExpDichotomy_iff hf_bdd 0).mp hbwd

end CoppelAdmissibility

end Dynamics
