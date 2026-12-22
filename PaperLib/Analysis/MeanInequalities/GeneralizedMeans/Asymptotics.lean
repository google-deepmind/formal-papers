/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MeanInequalities.GeneralizedMeans.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Continuity, Strict Monotonicity, and Asymptotics of Generalized Means

This module establishes the analytic regularity, strict order monotonicity, sharp strict
Lehmer–Hölder comparisons, and extremal asymptotic limits (`α → ±∞`) for weighted Hölder power
means (`PaperLib.Real.holderMean`) and weighted Lehmer means (`PaperLib.Real.lehmerMean`).

## Main results

* `PaperLib.Real.continuous_holderMean`: continuity of `α ↦ holderMean s w x α` on all of `ℝ`
  (including the logarithmic limit at `α = 0`).
* `PaperLib.Real.continuous_lehmerMean`: continuity of `α ↦ lehmerMean s w x α` on all of `ℝ`.
* `PaperLib.Real.tendsto_holderMean_atTop`, `PaperLib.Real.tendsto_holderMean_atBot`: convergence
  of `PaperLib.Real.holderMean s w x α` to `s.sup' hs x` as `α → +∞` and to `s.inf' hs x` as
  `α → -∞`.
* `PaperLib.Real.tendsto_lehmerMean_atTop`, `PaperLib.Real.tendsto_lehmerMean_atBot`: convergence
  of `PaperLib.Real.lehmerMean s w x α` to `s.sup' hs x` as `α → +∞` and to `s.inf' hs x` as
  `α → -∞`.
* `PaperLib.Real.strictMono_lehmerMean`, `PaperLib.Real.strictMono_holderMean`: strict
  monotonicity in `α` under nonnegative weights with at least two distinct positive-weight sample
  values.
* `PaperLib.Real.lehmerMean_lt_holderMean_of_lt_one`,
  `PaperLib.Real.holderMean_lt_lehmerMean_of_one_lt`: strict separation `lehmerMean < holderMean`
  for `α < 1` and `holderMean < lehmerMean` for `1 < α`.

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Mathematics and Its Applications 560,
  Springer, Dordrecht, 2003, DOI: `10.1007/978-94-017-0399-4`, ISBN `978-90-481-6383-0`.
* D. S. Mitrinović, *Analytic Inequalities*, Grundlehren der mathematischen Wissenschaften 165,
  Springer, Berlin, 1970, DOI: `10.1007/978-3-642-99970-3`, ISBN `978-3-642-99972-7`.
* T.-P. Lin, *The Power Mean and the Logarithmic Mean*, Amer. Math. Monthly 81 (1974), no. 8,
  879–883, DOI: `10.1080/00029890.1974.11993684`.
* Y.-M. Chu and M.-K. Wang, *Optimal Lehmer Mean Bounds for the Toader Mean*, Results Math. 61
  (2012), no. 3–4, 223–229, DOI: `10.1007/s00025-010-0090-9`.
* Djemel Ziou, Issam Fakir, *Deriving Lehmer and H\"older means as maximum weighted likelihood
  estimates for the multivariate exponential family*, arXiv:2405.00964 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Finset Topology

namespace PaperLib.Real

section Helpers

private lemma exists_pos_weight_of_sum_pos {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw_sum : 0 < ∑ i ∈ s, w i) :
    ∃ i ∈ s, 0 < w i := by
  by_contra! hle
  have hzero : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos fun i hi ↦ hle i hi
  linarith

private lemma sum_pos_of_nondeg {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (h_nondeg : ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) :
    0 < ∑ i ∈ s, w i := by
  obtain ⟨i₀, hi₀, _, _, hwi₀, _, _⟩ := h_nondeg
  exact lt_of_lt_of_le hwi₀ (Finset.single_le_sum hw hi₀)

private lemma sum_mul_rpow_pos_of_exists {ι : Type*} {s : Finset ι} {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_pos : ∃ i ∈ s, 0 < w i) :
    0 < ∑ i ∈ s, w i * x i ^ α := by
  obtain ⟨i₀, hi₀, hwi₀⟩ := hw_pos
  refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · exact mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi).le α)
  · exact mul_pos hwi₀ (Real.rpow_pos_of_pos (hx i₀ hi₀) α)

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun α : ℝ ↦ ∑ i ∈ s, f i α) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
  | insert i s hi ih =>
    have hf_s : ∀ j ∈ s, Continuous (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun α : ℝ ↦ ∑ j ∈ insert i s, f j α) = f i + fun α : ℝ ↦ ∑ j ∈ s, f j α from by
      ext α
      simp only [Finset.sum_insert hi, Pi.add_apply]]
    exact (hf i (Finset.mem_insert_self i s)).add (ih hf_s)

private lemma continuous_weighted_rpow_sum {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) :
    Continuous (fun α : ℝ ↦ ∑ i ∈ s, w i * x i ^ α) :=
  continuous_sum_finset s (fun i α ↦ w i * x i ^ α) fun i hi ↦
    continuous_const.mul (Real.continuous_const_rpow (hx i hi).ne')

private lemma rpow_ne_rpow_of_ne {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hγ : γ ≠ 0) :
    a ^ γ ≠ b ^ γ := by
  rcases lt_or_gt_of_ne hab with hab | hba <;> rcases lt_or_gt_of_ne hγ with hγ | hγ
  · exact (Real.rpow_lt_rpow_of_neg ha hab hγ).ne'
  · exact (Real.rpow_lt_rpow ha.le hab hγ).ne
  · exact (Real.rpow_lt_rpow_of_neg hb hba hγ).ne
  · exact (Real.rpow_lt_rpow hb.le hba hγ).ne'

private lemma holderMean_div_rpow_eq {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ α / b ^ (α - 1) = a * (a / b) ^ (α - 1) := by
  rw [Real.div_rpow ha.le hb.le, ← mul_div_assoc]
  nth_rw 2 [← Real.rpow_one a]
  rw [← Real.rpow_add ha 1 (α - 1), add_sub_cancel]

end Helpers

/-! ### 1. Continuity with Respect to the Order Parameter -/

section Continuity

/-- Continuity of the weighted Hölder mean `PaperLib.Real.holderMean s w x` with respect to the
order parameter `α : ℝ`. -/
theorem continuous_holderMean {ι : Type*} {s : Finset ι} (_hs : s.Nonempty) {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) :
    Continuous (fun α : ℝ ↦ holderMean s w x α) := by
  let W : ℝ := ∑ i ∈ s, w i
  let Q : ℝ → ℝ := fun α ↦ (∑ i ∈ s, w i * x i ^ α) / W
  have hw_pos : ∃ i ∈ s, 0 < w i := exists_pos_weight_of_sum_pos hw_sum
  have hQ_pos : ∀ α : ℝ, 0 < Q α := fun α ↦
    div_pos (sum_mul_rpow_pos_of_exists α hx hw hw_pos) hw_sum
  have hQ_cont : Continuous Q := (continuous_weighted_rpow_sum hx).div_const W
  rw [continuous_iff_continuousAt]
  intro α₀
  by_cases hα₀ : α₀ = 0
  · subst hα₀
    rw [← continuousWithinAt_compl_self]
    have hsum_deriv :
        HasDerivAt (fun α : ℝ ↦ ∑ i ∈ s, w i * x i ^ α)
          (∑ i ∈ s, w i * Real.log (x i)) 0 := by
      have hterm : ∀ i ∈ s,
          HasDerivAt (fun α : ℝ ↦ w i * x i ^ α) (w i * Real.log (x i)) 0 := by
        intro i hi
        have hpow : HasDerivAt (fun α : ℝ ↦ x i ^ α) (Real.log (x i)) 0 := by
          simpa using (Real.hasStrictDerivAt_const_rpow (hx i hi) 0).hasDerivAt
        exact hpow.const_mul (w i)
      rw [show (fun α : ℝ ↦ ∑ i ∈ s, w i * x i ^ α) = ∑ i ∈ s, fun α : ℝ ↦ w i * x i ^ α from by
        ext α
        simp only [Finset.sum_apply]]
      exact HasDerivAt.sum hterm
    have hQ0 : Q 0 = 1 := by
      simp [Q, W, div_self hw_sum.ne']
    have hQ_deriv : HasDerivAt Q ((∑ i ∈ s, w i * Real.log (x i)) / W) 0 :=
      hsum_deriv.div_const W
    have hlog_deriv :
        HasDerivAt (fun α : ℝ ↦ Real.log (Q α))
          ((∑ i ∈ s, w i * Real.log (x i)) / W) 0 := by
      have h := hQ_deriv.log (by rw [hQ0]; exact one_ne_zero)
      simpa [hQ0] using h
    have hslope :
        Tendsto (fun α : ℝ ↦ (1 / α) * Real.log (Q α)) (𝓝[≠] 0)
          (𝓝 ((∑ i ∈ s, w i * Real.log (x i)) / W)) := by
      have hs := hlog_deriv.tendsto_slope_zero
      simpa [hQ0, smul_eq_mul, one_div] using hs
    have hexp :
        Tendsto (fun α : ℝ ↦ Real.exp ((1 / α) * Real.log (Q α))) (𝓝[≠] 0)
          (𝓝 (holderMean s w x 0)) := by
      rw [holderMean_zero]
      exact Real.continuous_exp.continuousAt.tendsto.comp hslope
    refine tendsto_nhdsWithin_congr (fun α (hα : α ≠ 0) ↦ ?_) hexp
    rw [holderMean_apply_of_ne_zero s w x hα, Real.rpow_def_of_pos (hQ_pos α), mul_comm]
  · have hpow_cont : ContinuousAt (fun α : ℝ ↦ Q α ^ (1 / α)) α₀ :=
      hQ_cont.continuousAt.rpow (continuousAt_const.div continuousAt_id hα₀)
        (Or.inl (hQ_pos α₀).ne')
    refine hpow_cont.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hα₀] with α hα
    exact holderMean_apply_of_ne_zero s w x hα

/-- Continuity of the weighted Lehmer mean `PaperLib.Real.lehmerMean s w x` with respect to the
order parameter `α : ℝ`. -/
theorem continuous_lehmerMean {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_pos : ∃ i ∈ s, 0 < w i) :
    Continuous (fun α : ℝ ↦ lehmerMean s w x α) := by
  rw [lehmerMean_def]
  have hnum : Continuous (fun α : ℝ ↦ ∑ i ∈ s, w i * x i ^ α) :=
    continuous_weighted_rpow_sum hx
  have hden : Continuous (fun α : ℝ ↦ ∑ i ∈ s, w i * x i ^ (α - 1)) :=
    continuous_sum_finset s (fun i α ↦ w i * x i ^ (α - 1)) fun i hi ↦
      continuous_const.mul ((Real.continuous_const_rpow (hx i hi).ne').comp
        (continuous_id.sub continuous_const))
  refine hnum.div hden fun α ↦ ?_
  exact (sum_mul_rpow_pos_of_exists (α - 1) hx hw hw_pos).ne'

end Continuity

/-! ### 2. Asymptotic Limits as `α → ±∞` -/

section Asymptotics

/-- As `α → +∞`, the weighted Hölder mean `PaperLib.Real.holderMean s w x α` converges to `s.sup' hs
x` when all weights and sample values are strictly positive. -/
theorem tendsto_holderMean_atTop {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 < w i) :
    Tendsto (fun α : ℝ ↦ holderMean s w x α) atTop (𝓝 (s.sup' hs x)) := by
  set M := s.sup' hs x
  obtain ⟨i₀, hi₀, hiM⟩ := Finset.exists_mem_eq_sup' hs x
  have hM_pos : 0 < M := by change 0 < s.sup' hs x; rw [hiM]; exact hx i₀ hi₀
  have hw_nonneg : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ (hw i hi).le
  have hw_sum : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  set W := ∑ i ∈ s, w i
  have hratio_pos : 0 < w i₀ / W := div_pos (hw i₀ hi₀) hw_sum
  have hlow_lim : Tendsto (fun α : ℝ ↦ (w i₀ / W) ^ (1 / α) * M) atTop (𝓝 M) := by
    have hpow : Tendsto (fun α : ℝ ↦ (w i₀ / W) ^ (1 / α)) atTop (𝓝 ((w i₀ / W) ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow (tendsto_const_nhds.div_atTop tendsto_id) (Or.inl hratio_pos.ne')
    simpa using hpow.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [holderMean_apply_of_ne_zero s w x hα.ne']
    have hsingle : w i₀ * M ^ α ≤ ∑ i ∈ s, w i * x i ^ α := by
      have hterm : w i₀ * M ^ α = w i₀ * x i₀ ^ α := by
        change w i₀ * (s.sup' hs x) ^ α = w i₀ * x i₀ ^ α
        rw [hiM]
      rw [hterm]
      exact Finset.single_le_sum (fun i hi ↦ mul_nonneg (hw i hi).le
        (Real.rpow_nonneg (hx i hi).le α)) hi₀
    have hdiv : (w i₀ / W) * M ^ α ≤ (∑ i ∈ s, w i * x i ^ α) / W := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsingle hw_sum.le
    have hrpow := Real.rpow_le_rpow (mul_nonneg hratio_pos.le (Real.rpow_nonneg hM_pos.le α))
      hdiv (one_div_pos.mpr hα).le
    rw [Real.mul_rpow hratio_pos.le (Real.rpow_nonneg hM_pos.le α),
      ← Real.rpow_mul hM_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one] at hrpow
    exact hrpow
  · exact Eventually.of_forall fun α ↦ holderMean_le_sup' hs α hx hw_nonneg hw_sum

/-- As `α → -∞`, the weighted Hölder mean `PaperLib.Real.holderMean s w x α` converges to `s.inf' hs
x` when all weights and sample values are strictly positive. -/
theorem tendsto_holderMean_atBot {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 < w i) :
    Tendsto (fun α : ℝ ↦ holderMean s w x α) atBot (𝓝 (s.inf' hs x)) := by
  set m := s.inf' hs x
  obtain ⟨i₀, hi₀, him⟩ := Finset.exists_mem_eq_inf' hs x
  have hm_pos : 0 < m := by change 0 < s.inf' hs x; rw [him]; exact hx i₀ hi₀
  have hw_nonneg : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ (hw i hi).le
  have hw_sum : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  set W := ∑ i ∈ s, w i
  have hratio_pos : 0 < w i₀ / W := div_pos (hw i₀ hi₀) hw_sum
  have hhigh_lim : Tendsto (fun α : ℝ ↦ (w i₀ / W) ^ (1 / α) * m) atBot (𝓝 m) := by
    have hpow : Tendsto (fun α : ℝ ↦ (w i₀ / W) ^ (1 / α)) atBot (𝓝 ((w i₀ / W) ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow (tendsto_const_nhds.div_atBot tendsto_id) (Or.inl hratio_pos.ne')
    simpa using hpow.mul_const m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh_lim ?_ ?_
  · exact Eventually.of_forall fun α ↦ inf'_le_holderMean hs α hx hw_nonneg hw_sum
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with α hα
    rw [holderMean_apply_of_ne_zero s w x hα.ne]
    have hsingle : w i₀ * m ^ α ≤ ∑ i ∈ s, w i * x i ^ α := by
      have hterm : w i₀ * m ^ α = w i₀ * x i₀ ^ α := by
        change w i₀ * (s.inf' hs x) ^ α = w i₀ * x i₀ ^ α
        rw [him]
      rw [hterm]
      exact Finset.single_le_sum (fun i hi ↦ mul_nonneg (hw i hi).le
        (Real.rpow_nonneg (hx i hi).le α)) hi₀
    have hdiv : (w i₀ / W) * m ^ α ≤ (∑ i ∈ s, w i * x i ^ α) / W := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsingle hw_sum.le
    have hlow_pos : 0 < (w i₀ / W) * m ^ α := mul_pos hratio_pos (Real.rpow_pos_of_pos hm_pos α)
    have hrpow := Real.rpow_le_rpow_of_nonpos hlow_pos hdiv (one_div_neg.mpr hα).le
    rw [Real.mul_rpow hratio_pos.le (Real.rpow_nonneg hm_pos.le α),
      ← Real.rpow_mul hm_pos.le, mul_one_div_cancel hα.ne, Real.rpow_one] at hrpow
    exact hrpow

/-- As `α → +∞`, the weighted Lehmer mean `PaperLib.Real.lehmerMean s w x α` converges to `s.sup' hs
x` when all weights and sample values are strictly positive. -/
theorem tendsto_lehmerMean_atTop {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 < w i) :
    Tendsto (fun α : ℝ ↦ lehmerMean s w x α) atTop (𝓝 (s.sup' hs x)) := by
  have hw_nonneg : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ (hw i hi).le
  have hw_sum : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_holderMean_atTop hs hx hw) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα
    exact holderMean_le_lehmerMean_of_one_le hx hw_nonneg hα
  · exact Eventually.of_forall fun α ↦ lehmerMean_le_sup' hs α hx hw_nonneg hw_sum

/-- As `α → -∞`, the weighted Lehmer mean `PaperLib.Real.lehmerMean s w x α` converges to `s.inf' hs
x` when all weights and sample values are strictly positive. -/
theorem tendsto_lehmerMean_atBot {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 < w i) :
    Tendsto (fun α : ℝ ↦ lehmerMean s w x α) atBot (𝓝 (s.inf' hs x)) := by
  have hw_nonneg : ∀ i ∈ s, 0 ≤ w i := fun i hi ↦ (hw i hi).le
  have hw_sum : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_holderMean_atBot hs hx hw) ?_ ?_
  · exact Eventually.of_forall fun α ↦ inf'_le_lehmerMean hs α hx hw_nonneg hw_sum
  · filter_upwards [eventually_le_atBot (1 : ℝ)] with α hα
    exact lehmerMean_le_holderMean_of_le_one hx hw_nonneg hα

end Asymptotics

/-! ### 3. Strict Monotonicity and Strict Lehmer–Hölder Comparisons -/

section StrictMonotonicity

private lemma two_mul_lehmer_cross_diff {ι : Type*} {s : Finset ι} (w x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (α β : ℝ) :
    2 * ((∑ i ∈ s, w i * x i ^ β) * (∑ j ∈ s, w j * x j ^ (α - 1)) -
      (∑ i ∈ s, w i * x i ^ α) * (∑ j ∈ s, w j * x j ^ (β - 1))) =
      ∑ i ∈ s, ∑ j ∈ s,
        w i * w j * x i ^ (α - 1) * x j ^ (α - 1) *
          (x i ^ (β - α) - x j ^ (β - α)) * (x i - x j) := by
  let Aα := ∑ i ∈ s, w i * x i ^ α
  let Aβ := ∑ i ∈ s, w i * x i ^ β
  let Bα := ∑ j ∈ s, w j * x j ^ (α - 1)
  let Bβ := ∑ j ∈ s, w j * x j ^ (β - 1)
  have h1 : Aβ * Bα = ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i ^ β * x j ^ (α - 1)) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : Aβ * Bα = ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x j ^ β * x i ^ (α - 1)) := by
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h3 : Aα * Bβ = ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i ^ α * x j ^ (β - 1)) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h4 : Aα * Bβ = ∑ i ∈ s, ∑ j ∈ s, w i * w j * (x j ^ α * x i ^ (β - 1)) := by
    rw [h3, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hcomb :
      2 * (Aβ * Bα - Aα * Bβ) =
        ∑ i ∈ s, ∑ j ∈ s,
          w i * w j *
            (x i ^ β * x j ^ (α - 1) + x j ^ β * x i ^ (α - 1) -
              x i ^ α * x j ^ (β - 1) - x j ^ α * x i ^ (β - 1)) := by
    calc
      2 * (Aβ * Bα - Aα * Bβ)
        = (Aβ * Bα + Aβ * Bα) - (Aα * Bβ + Aα * Bβ) := by ring
      _ = ((∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i ^ β * x j ^ (α - 1))) +
            (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x j ^ β * x i ^ (α - 1)))) -
          ((∑ i ∈ s, ∑ j ∈ s, w i * w j * (x i ^ α * x j ^ (β - 1))) +
            (∑ i ∈ s, ∑ j ∈ s, w i * w j * (x j ^ α * x i ^ (β - 1)))) := by
          rw [← h1, ← h2, ← h3, ← h4]
      _ = ∑ i ∈ s, ∑ j ∈ s,
            w i * w j *
              (x i ^ β * x j ^ (α - 1) + x j ^ β * x i ^ (α - 1) -
                x i ^ α * x j ^ (β - 1) - x j ^ α * x i ^ (β - 1)) := by
          simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
  change 2 * (Aβ * Bα - Aα * Bβ) = _
  rw [hcomb]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  have hi_pos : 0 < x i := hx i hi
  have hj_pos : 0 < x j := hx j hj
  have hpi₁ : x i ^ (α - 1) * x i ^ (β - α) = x i ^ (β - 1) := by
    rw [← Real.rpow_add hi_pos]
    ring_nf
  have hpi₂ : x i ^ (β - 1) * x i = x i ^ β := by
    rw [← Real.rpow_add_one hi_pos.ne' (β - 1), sub_add_cancel]
  have hpi₃ : x i ^ (α - 1) * x i = x i ^ α := by
    rw [← Real.rpow_add_one hi_pos.ne' (α - 1), sub_add_cancel]
  have hpj₁ : x j ^ (α - 1) * x j ^ (β - α) = x j ^ (β - 1) := by
    rw [← Real.rpow_add hj_pos]
    ring_nf
  have hpj₂ : x j ^ (β - 1) * x j = x j ^ β := by
    rw [← Real.rpow_add_one hj_pos.ne' (β - 1), sub_add_cancel]
  have hpj₃ : x j ^ (α - 1) * x j = x j ^ α := by
    rw [← Real.rpow_add_one hj_pos.ne' (α - 1), sub_add_cancel]
  calc
    w i * w j *
        (x i ^ β * x j ^ (α - 1) + x j ^ β * x i ^ (α - 1) -
          x i ^ α * x j ^ (β - 1) - x j ^ α * x i ^ (β - 1))
      = w i * w j *
          ((x i ^ (α - 1) * x i ^ (β - α) * x i) * x j ^ (α - 1) +
           (x j ^ (α - 1) * x j ^ (β - α) * x j) * x i ^ (α - 1) -
           (x i ^ (α - 1) * x i) * (x j ^ (α - 1) * x j ^ (β - α)) -
           (x j ^ (α - 1) * x j) * (x i ^ (α - 1) * x i ^ (β - α))) := by
          rw [hpi₁, hpi₂, hpi₃, hpj₁, hpj₂, hpj₃]
    _ = w i * w j * x i ^ (α - 1) * x j ^ (α - 1) *
          (x i ^ (β - α) - x j ^ (β - α)) * (x i - x j) := by
          ring

/-- Strict monotonicity of the weighted Lehmer mean `PaperLib.Real.lehmerMean s w x` in the order
parameter `α` under nonnegative weights with at least two distinct positive-weight sample values. -/
theorem strictMono_lehmerMean {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h_nondeg : ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) :
    StrictMono (fun α : ℝ ↦ lehmerMean s w x α) := by
  intro α β hαβ
  obtain ⟨i₀, hi₀, j₀, hj₀, hwi₀, hwj₀, hx₀⟩ := h_nondeg
  have hw_pos : ∃ i ∈ s, 0 < w i := ⟨i₀, hi₀, hwi₀⟩
  have hdenα : 0 < ∑ j ∈ s, w j * x j ^ (α - 1) :=
    sum_mul_rpow_pos_of_exists (α - 1) hx hw hw_pos
  have hdenβ : 0 < ∑ j ∈ s, w j * x j ^ (β - 1) :=
    sum_mul_rpow_pos_of_exists (β - 1) hx hw hw_pos
  dsimp only
  rw [lehmerMean_apply, lehmerMean_apply, div_lt_div_iff₀ hdenα hdenβ]
  let f : ι → ι → ℝ := fun i j ↦
    w i * w j * x i ^ (α - 1) * x j ^ (α - 1) * (x i ^ (β - α) - x j ^ (β - α)) * (x i - x j)
  have hf_nonneg : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ f i j := by
    intro i hi j hj
    have hpre : 0 ≤ w i * w j * x i ^ (α - 1) * x j ^ (α - 1) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
        (Real.rpow_nonneg (hx i hi).le _)) (Real.rpow_nonneg (hx j hj).le _)
    have hprod : 0 ≤ (x i ^ (β - α) - x j ^ (β - α)) * (x i - x j) := by
      rcases le_total (x i) (x j) with hij | hji
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (Real.rpow_le_rpow (hx i hi).le hij (sub_nonneg.mpr hαβ.le)))
          (sub_nonpos.mpr hij)
      · exact mul_nonneg
          (sub_nonneg.mpr (Real.rpow_le_rpow (hx j hj).le hji (sub_nonneg.mpr hαβ.le)))
          (sub_nonneg.mpr hji)
    dsimp only [f]
    rw [mul_assoc (w i * w j * x i ^ (α - 1) * x j ^ (α - 1))]
    exact mul_nonneg hpre hprod
  have hf_pos : 0 < f i₀ j₀ := by
    have hpre : 0 < w i₀ * w j₀ * x i₀ ^ (α - 1) * x j₀ ^ (α - 1) := by
      refine mul_pos (mul_pos (mul_pos hwi₀ hwj₀)
        (Real.rpow_pos_of_pos (hx i₀ hi₀) _)) (Real.rpow_pos_of_pos (hx j₀ hj₀) _)
    have hprod : 0 < (x i₀ ^ (β - α) - x j₀ ^ (β - α)) * (x i₀ - x j₀) := by
      rcases lt_or_gt_of_ne hx₀ with hij | hji
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (Real.rpow_lt_rpow (hx i₀ hi₀).le hij (sub_pos.mpr hαβ)))
          (sub_neg.mpr hij)
      · exact mul_pos
          (sub_pos.mpr (Real.rpow_lt_rpow (hx j₀ hj₀).le hji (sub_pos.mpr hαβ)))
          (sub_pos.mpr hji)
    dsimp only [f]
    rw [mul_assoc (w i₀ * w j₀ * x i₀ ^ (α - 1) * x j₀ ^ (α - 1))]
    exact mul_pos hpre hprod
  have hsum_pos : 0 < ∑ i ∈ s, ∑ j ∈ s, f i j :=
    Finset.sum_pos' (fun i hi ↦ Finset.sum_nonneg (hf_nonneg i hi))
      ⟨i₀, hi₀, Finset.sum_pos' (hf_nonneg i₀ hi₀) ⟨j₀, hj₀, hf_pos⟩⟩
  have h_ident := two_mul_lehmer_cross_diff w x hx α β
  dsimp only [f] at hsum_pos
  linarith

private lemma rpow_div_sum_lt_div_sum_of_gt {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h_nondeg : ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧ x i ≠ x j)
    {γ δ : ℝ} (hγ : γ ≠ 0) (hδ : 1 < δ / γ) :
    ((∑ i ∈ s, w i * x i ^ γ) / ∑ m ∈ s, w m) ^ (δ / γ) <
      (∑ i ∈ s, w i * x i ^ δ) / ∑ m ∈ s, w m := by
  obtain ⟨i₀, hi₀, j₀, hj₀, hwi₀, hwj₀, hx₀⟩ := h_nondeg
  have hw_sum : 0 < ∑ m ∈ s, w m :=
    lt_of_lt_of_le hwi₀ (Finset.single_le_sum hw hi₀)
  have hp₀ : ∀ i ∈ s, 0 ≤ w i / ∑ m ∈ s, w m := fun i hi ↦ div_nonneg (hw i hi) hw_sum.le
  have hp₁ : ∑ i ∈ s, w i / ∑ m ∈ s, w m = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv, div_self hw_sum.ne']
  have hjensen := ((_root_.strictConvexOn_rpow hδ).map_sum_lt_iff_of_nonneg hp₀ hp₁
    (fun i hi ↦ show x i ^ γ ∈ Set.Ici 0 from Real.rpow_nonneg (hx i hi).le γ)).mpr
    ⟨i₀, hi₀, j₀, hj₀, div_ne_zero hwi₀.ne' hw_sum.ne', div_ne_zero hwj₀.ne' hw_sum.ne',
      rpow_ne_rpow_of_ne (hx i₀ hi₀) (hx j₀ hj₀) hx₀ hγ⟩
  have hrhs : ∑ i ∈ s, (w i / ∑ m ∈ s, w m) • (x i ^ γ) ^ (δ / γ) =
      (∑ i ∈ s, w i * x i ^ δ) / ∑ m ∈ s, w m := by
    have hterm : ∀ i ∈ s,
        (w i / ∑ m ∈ s, w m) • (x i ^ γ) ^ (δ / γ) = (w i * x i ^ δ) * (∑ m ∈ s, w m)⁻¹ := by
      intro i hi
      rw [smul_eq_mul, ← Real.rpow_mul (hx i hi).le, mul_div_cancel₀ δ hγ,
        div_mul_eq_mul_div, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hlhs : ∑ i ∈ s, (w i / ∑ m ∈ s, w m) • x i ^ γ =
      (∑ i ∈ s, w i * x i ^ γ) / ∑ m ∈ s, w m := by
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
  rwa [hlhs, hrhs] at hjensen

private lemma holderMean_zero_rpow_lt {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h_nondeg : ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧ x i ≠ x j)
    {γ : ℝ} (hγ : γ ≠ 0) :
    holderMean s w x 0 ^ γ < (∑ i ∈ s, w i * x i ^ γ) / ∑ m ∈ s, w m := by
  obtain ⟨i₀, hi₀, j₀, hj₀, hwi₀, hwj₀, hx₀⟩ := h_nondeg
  have hw_sum : 0 < ∑ m ∈ s, w m :=
    lt_of_lt_of_le hwi₀ (Finset.single_le_sum hw hi₀)
  have hp₀ : ∀ i ∈ s, 0 ≤ w i / ∑ m ∈ s, w m := fun i hi ↦ div_nonneg (hw i hi) hw_sum.le
  have hp₁ : ∑ i ∈ s, w i / ∑ m ∈ s, w m = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv, div_self hw_sum.ne']
  have hlog_ne : γ * Real.log (x i₀) ≠ γ * Real.log (x j₀) := by
    intro heq
    exact hx₀ ((Real.log_injOn_pos (hx i₀ hi₀) (hx j₀ hj₀)) (mul_left_cancel₀ hγ heq))
  have hjensen := (_root_.strictConvexOn_exp.map_sum_lt_iff_of_nonneg hp₀ hp₁
    (fun i _ ↦ Set.mem_univ (γ * Real.log (x i)))).mpr
    ⟨i₀, hi₀, j₀, hj₀, div_ne_zero hwi₀.ne' hw_sum.ne', div_ne_zero hwj₀.ne' hw_sum.ne', hlog_ne⟩
  have hlhs : Real.exp (∑ i ∈ s, (w i / ∑ m ∈ s, w m) • (γ * Real.log (x i))) =
      holderMean s w x 0 ^ γ := by
    have hsum : ∑ i ∈ s, (w i / ∑ m ∈ s, w m) • (γ * Real.log (x i)) =
        γ * ((∑ i ∈ s, w i * Real.log (x i)) / ∑ m ∈ s, w m) := by
      have hterm : ∀ i ∈ s,
          (w i / ∑ m ∈ s, w m) • (γ * Real.log (x i)) =
            γ * ((w i * Real.log (x i)) * (∑ m ∈ s, w m)⁻¹) := by
        intro i _
        rw [smul_eq_mul, div_eq_mul_inv]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [hsum, holderMean_zero, ← Real.exp_mul, mul_comm]
  have hrhs : ∑ i ∈ s, (w i / ∑ m ∈ s, w m) • Real.exp (γ * Real.log (x i)) =
      (∑ i ∈ s, w i * x i ^ γ) / ∑ m ∈ s, w m := by
    have hterm : ∀ i ∈ s,
        (w i / ∑ m ∈ s, w m) • Real.exp (γ * Real.log (x i)) =
          (w i * x i ^ γ) * (∑ m ∈ s, w m)⁻¹ := by
      intro i hi
      rw [smul_eq_mul, mul_comm γ (Real.log (x i)), ← Real.rpow_def_of_pos (hx i hi),
        div_mul_eq_mul_div, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← div_eq_mul_inv]
  rwa [hlhs, hrhs] at hjensen

/-- Strict monotonicity of the weighted Hölder mean `PaperLib.Real.holderMean s w x` in the order
parameter `α` under nonnegative weights with at least two distinct positive-weight sample values. -/
theorem strictMono_holderMean {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h_nondeg : ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) :
    StrictMono (fun α : ℝ ↦ holderMean s w x α) := by
  have hw_sum : 0 < ∑ i ∈ s, w i := sum_pos_of_nondeg hw h_nondeg
  have hw_pos : ∃ i ∈ s, 0 < w i := exists_pos_weight_of_sum_pos hw_sum
  have hzero_pos : ∀ {γ : ℝ}, 0 < γ → holderMean s w x 0 < holderMean s w x γ := by
    intro γ hγ
    have hH0 : 0 < holderMean s w x 0 := holderMean_pos 0 hx hw hw_sum
    have hj := holderMean_zero_rpow_lt hx hw h_nondeg hγ.ne'
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hH0.le γ) hj (one_div_pos.mpr hγ)
    rwa [← Real.rpow_mul hH0.le, mul_one_div_cancel hγ.ne', Real.rpow_one,
      ← holderMean_apply_of_ne_zero s w x hγ.ne'] at hpow
  have hzero_neg : ∀ {γ : ℝ}, γ < 0 → holderMean s w x γ < holderMean s w x 0 := by
    intro γ hγ
    have hH0 : 0 < holderMean s w x 0 := holderMean_pos 0 hx hw hw_sum
    have hj := holderMean_zero_rpow_lt hx hw h_nondeg hγ.ne
    have hpow := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hH0 γ) hj (one_div_neg.mpr hγ)
    rwa [← Real.rpow_mul hH0.le, mul_one_div_cancel hγ.ne, Real.rpow_one,
      ← holderMean_apply_of_ne_zero s w x hγ.ne] at hpow
  intro α β hlt
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · rcases lt_trichotomy β 0 with hβ | rfl | hβ
    · have hq : 1 < α / β := (one_lt_div_of_neg hβ).mpr hlt
      have hj := rpow_div_sum_lt_div_sum_of_gt hx hw h_nondeg hβ.ne hq
      have hnumβ_pos : 0 < (∑ i ∈ s, w i * x i ^ β) / ∑ m ∈ s, w m :=
        div_pos (sum_mul_rpow_pos_of_exists β hx hw hw_pos) hw_sum
      have hpow := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hnumβ_pos (α / β)) hj
        (one_div_neg.mpr hα)
      have hexp : (α / β) * (1 / α) = 1 / β := by field_simp [hα.ne, hβ.ne]
      rw [← Real.rpow_mul hnumβ_pos.le, hexp,
        ← holderMean_apply_of_ne_zero s w x hβ.ne,
        ← holderMean_apply_of_ne_zero s w x hα.ne] at hpow
      exact hpow
    · exact hzero_neg hα
    · exact (hzero_neg hα).trans (hzero_pos hβ)
  · exact hzero_pos hlt
  · have hβ : 0 < β := lt_trans hα hlt
    have hq : 1 < β / α := (one_lt_div hα).mpr hlt
    have hj := rpow_div_sum_lt_div_sum_of_gt hx hw h_nondeg hα.ne' hq
    have hnumα_pos : 0 < (∑ i ∈ s, w i * x i ^ α) / ∑ m ∈ s, w m :=
      div_pos (sum_mul_rpow_pos_of_exists α hx hw hw_pos) hw_sum
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hnumα_pos.le (β / α)) hj
      (one_div_pos.mpr hβ)
    have hexp : (β / α) * (1 / β) = 1 / α := by field_simp [hα.ne', hβ.ne']
    rw [← Real.rpow_mul hnumα_pos.le, hexp,
      ← holderMean_apply_of_ne_zero s w x hα.ne',
      ← holderMean_apply_of_ne_zero s w x hβ.ne'] at hpow
    exact hpow

/-- Strict Lehmer–Hölder upper bound for orders below `1`: under non-degeneracy,
`lehmerMean s w x α < holderMean s w x α` whenever `α < 1`. -/
theorem lehmerMean_lt_holderMean_of_lt_one {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {α : ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h_nondeg : ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) (hα : α < 1) :
    lehmerMean s w x α < holderMean s w x α := by
  by_cases hα₀ : α = 0
  · subst hα₀
    rw [lehmerMean_zero s w x hx]
    exact strictMono_holderMean hx hw h_nondeg (by norm_num)
  · have hw_sum : 0 < ∑ i ∈ s, w i := sum_pos_of_nondeg hw h_nondeg
    rw [lehmerMean_eq_holderMean_div hα₀ hα.ne hw_sum hx hw]
    set Hα := holderMean s w x α
    set Hprev := holderMean s w x (α - 1)
    have hHα_pos : 0 < Hα := holderMean_pos α hx hw hw_sum
    have hHprev_pos : 0 < Hprev := holderMean_pos (α - 1) hx hw hw_sum
    have hlt : Hprev < Hα :=
      strictMono_holderMean hx hw h_nondeg (sub_lt_self α zero_lt_one)
    have hratio_gt : 1 < Hα / Hprev := (one_lt_div hHprev_pos).mpr hlt
    have hrpow_lt : (Hα / Hprev) ^ (α - 1) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hratio_gt (sub_neg.mpr hα)
    rw [holderMean_div_rpow_eq hHα_pos hHprev_pos]
    calc
      Hα * (Hα / Hprev) ^ (α - 1) < Hα * 1 := mul_lt_mul_of_pos_left hrpow_lt hHα_pos
      _ = Hα := mul_one Hα

/-- Strict Lehmer–Hölder lower bound for orders above `1`: under non-degeneracy,
`holderMean s w x α < lehmerMean s w x α` whenever `1 < α`. -/
theorem holderMean_lt_lehmerMean_of_one_lt {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {α : ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h_nondeg : ∃ i ∈ s, ∃ j ∈ s, 0 < w i ∧ 0 < w j ∧ x i ≠ x j) (hα : 1 < α) :
    holderMean s w x α < lehmerMean s w x α := by
  have hα₀ : α ≠ 0 := by linarith
  have hw_sum : 0 < ∑ i ∈ s, w i := sum_pos_of_nondeg hw h_nondeg
  rw [lehmerMean_eq_holderMean_div hα₀ hα.ne' hw_sum hx hw]
  set Hα := holderMean s w x α
  set Hprev := holderMean s w x (α - 1)
  have hHα_pos : 0 < Hα := holderMean_pos α hx hw hw_sum
  have hHprev_pos : 0 < Hprev := holderMean_pos (α - 1) hx hw hw_sum
  have hlt : Hprev < Hα :=
    strictMono_holderMean hx hw h_nondeg (sub_lt_self α zero_lt_one)
  have hratio_gt : 1 < Hα / Hprev := (one_lt_div hHprev_pos).mpr hlt
  have hrpow_gt : 1 < (Hα / Hprev) ^ (α - 1) :=
    Real.one_lt_rpow hratio_gt (sub_pos.mpr hα)
  rw [holderMean_div_rpow_eq hHα_pos hHprev_pos]
  calc
    Hα = Hα * 1 := (mul_one Hα).symm
    _ < Hα * (Hα / Hprev) ^ (α - 1) := mul_lt_mul_of_pos_left hrpow_gt hHα_pos

end StrictMonotonicity

end PaperLib.Real
