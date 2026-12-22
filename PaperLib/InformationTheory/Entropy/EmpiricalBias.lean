module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Control.TeamControl.EmpiricalFiber
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Sample Bias of Plug-In Shannon Entropy Estimators (Miller–Madow)

This module develops finite-sample and asymptotic bias expansions for the plug-in Shannon entropy
estimator `InformationTheory.pmfShannonEntropyReal (PaperLib.ProbabilityTheory.empiricalPMF ...)`
on finite alphabets under i.i.d. sampling, together with the Miller–Madow bias-corrected estimator
`InformationTheory.millerMadowEntropy`.

## Main declarations

* `InformationTheory.millerMadowEntropy`, `InformationTheory.millerMadowEntropy_def`,
  `InformationTheory.millerMadowEntropy_unique`: Miller–Madow bias-corrected Shannon entropy
  estimator.
* `InformationTheory.integral_empiricalDist_apply`,
  `InformationTheory.integral_empiricalDist_sub_sq`,
  `InformationTheory.abs_integral_empiricalDist_sub_cube_le`,
  `InformationTheory.integral_empiricalDist_sub_pow_four_le`: unbiasedness, variance, and exact
  order-$O(n^{-2})$ third and fourth central moment bounds for empirical frequencies.
* `InformationTheory.integrable_pmfShannonEntropyReal_empiricalPMF`,
  `InformationTheory.exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub`,
  `InformationTheory.exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub_of_pos`,
  `InformationTheory.isBigO_integral_pmfShannonEntropyReal_empiricalPMF_sub`,
  `InformationTheory.isLittleO_integral_pmfShannonEntropyReal_empiricalPMF_sub`,
  `InformationTheory.isBigO_integral_pmfShannonEntropyReal_empiricalPMF_sub_of_pos`,
  `InformationTheory.isLittleO_integral_pmfShannonEntropyReal_empiricalPMF_sub_of_pos`:
  finite-sample $O(n^{-2})$ and asymptotic $o(n^{-1})$ Miller–Madow bias formulas for arbitrary
  finite probability mass functions and their full-support specializations.

## References

* G. A. Miller, *Note on the bias of information estimates*, in *Information Theory in Psychology
  II-B*, ed. H. Quastler, Free Press, 1955, pp. 95–100.
* G. P. Basharin, *On a statistical estimate for the entropy of a sequence of independent random
  variables*, Theory Probab. Appl. 4 (1959), 333–336.
* B. Harris, *The statistical estimation of entropy in the non-parametric case*, in *Topics in
  Information Theory*, ed. I. Csiszár, North-Holland, 1975, pp. 323–355.
* Amadou Diadié Bâ, *Bias-Corrected Estimators for Joint Entropy, Conditional Entropy, and
  Mutual Information in the Discrete Bivariate Case: Theory and an Application to Motor
  Insurance*, arXiv:2610.02558 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

section MillerMadowDefinition

/-- The Miller–Madow bias-corrected Shannon entropy estimator for a finite sample
`x : Fin n → α` on a finite alphabet `α`, adding `(|α| - 1) / (2n)` to the plug-in empirical
Shannon entropy. -/
@[expose] def millerMadowEntropy {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) : ℝ :=
  pmfShannonEntropyReal (empiricalPMF x) + ((Fintype.card α : ℝ) - 1) / (2 * (n : ℝ))

/-- Definitional unfolding of `InformationTheory.millerMadowEntropy`. -/
lemma millerMadowEntropy_def {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ} [NeZero n]
    (x : Fin n → α) :
    millerMadowEntropy x =
      pmfShannonEntropyReal (empiricalPMF x) + ((Fintype.card α : ℝ) - 1) / (2 * (n : ℝ)) :=
  rfl

/-- On a singleton alphabet `Unique α`, the Miller–Madow estimator vanishes identically. -/
@[simp]
lemma millerMadowEntropy_unique {α : Type*} [Fintype α] [DecidableEq α] [Unique α] {n : ℕ}
    [NeZero n] (x : Fin n → α) : millerMadowEntropy x = 0 := by
  have heq : empiricalPMF x = PMF.pure (default : α) := by
    ext a
    rw [Unique.eq_default a]
    have hsum := (empiricalPMF x).tsum_coe
    rw [tsum_fintype, Fintype.sum_unique] at hsum
    simp [PMF.pure_apply, hsum]
  rw [millerMadowEntropy_def, heq, pmfShannonEntropyReal_pure, Fintype.card_unique]
  norm_num

end MillerMadowDefinition

section AnalyticalBounds

private lemma hasDerivAt_log_one_add {u : ℝ} (hu : -1 < u) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + u)⁻¹ u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have hlog : HasDerivAt Real.log (1 + u)⁻¹ (1 + u) := Real.hasDerivAt_log (by linarith)
  simpa only [Function.comp_def, mul_one] using hlog.comp u h1

private lemma hasDerivAt_one_add_mul_log {u : ℝ} (hu : -1 < u) :
    HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.log (1 + t)) (Real.log (1 + u) + 1) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := (hasDerivAt_id u).const_add 1
  have h2 := hasDerivAt_log_one_add hu
  have hmul := h1.mul h2
  have hne : 1 + u ≠ 0 := by linarith
  convert hmul using 1
  field_simp [hne]

private lemma deriv_nonneg_nonneg_on_Ici {f f' : ℝ → ℝ} {a : ℝ}
    (hf_cont : ContinuousOn f (Ici a))
    (hf_deriv : ∀ u ∈ Ioi a, HasDerivAt f (f' u) u)
    (hf'_nn : ∀ u ∈ Ioi a, 0 ≤ f' u)
    (ha0 : f a = 0) : ∀ u ∈ Ici a, 0 ≤ f u := by
  intro u hu
  have hdiff : DifferentiableOn ℝ f (interior (Ici a)) := by
    rw [interior_Ici]
    intro x hx
    exact (hf_deriv x hx).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici a) hf_cont hdiff fun x hx ↦ by
    rw [interior_Ici] at hx
    rw [(hf_deriv x hx).deriv]
    exact hf'_nn x hx
  exact ha0 ▸ hmono self_mem_Ici hu hu

private lemma deriv_nonpos_nonneg_on_Iic {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_cont : ContinuousOn f (Icc a b))
    (hf_deriv : ∀ u ∈ Ioo a b, HasDerivAt f (f' u) u)
    (hf'_np : ∀ u ∈ Ioo a b, f' u ≤ 0)
    (hb0 : f b = 0) : ∀ u ∈ Icc a b, 0 ≤ f u := by
  intro u hu
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    rw [interior_Icc]
    intro x hx
    exact (hf_deriv x hx).differentiableAt.differentiableWithinAt
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hf_cont hdiff fun x hx ↦ by
    rw [interior_Icc] at hx
    rw [(hf_deriv x hx).deriv]
    exact hf'_np x hx
  exact hb0 ▸ hanti hu (right_mem_Icc.mpr hab) hu.2

private lemma negMulLog_one_add_remainder_bounds {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    0 ≤ (1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6) ∧
      (1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6) ≤ u ^ 4 / 6 := by
  let g : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - (t + t ^ 2 / 2 - t ^ 3 / 6)
  let g' : ℝ → ℝ := fun t ↦ Real.log (1 + t) - t + t ^ 2 / 2
  let g'' : ℝ → ℝ := fun t ↦ t ^ 2 / (1 + t)
  have hg_deriv : ∀ t, -1 < t → HasDerivAt g (g' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_one_add_mul_log ht
    have h2 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2 - s ^ 3 / 6) (1 + t - t ^ 2 / 2) t := by
      have hsub := ((hasDerivAt_id' t).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6)
      convert hsub using 1
      ring
    convert h1.fun_sub h2 using 1
    dsimp [g']; ring
  have hg'_deriv : ∀ t, -1 < t → HasDerivAt g' (g'' t) t := fun t ht ↦ by
    have h1 := hasDerivAt_log_one_add ht
    have h2 : HasDerivAt (fun s : ℝ ↦ -s + s ^ 2 / 2) (-1 + t) t := by
      have hadd := (hasDerivAt_id' t).neg.fun_add ((hasDerivAt_pow 2 t).div_const 2)
      convert hadd using 1
      ring
    have hne : 1 + t ≠ 0 := by linarith
    have heq : g' = fun s ↦ Real.log (1 + s) + (-s + s ^ 2 / 2) := by
      funext s; dsimp [g']; ring
    rw [heq]
    exact (h1.fun_add h2).congr_deriv (by dsimp [g'']; field_simp [hne]; ring)
  have hmem_ne : ∀ t ∈ Ici (-(1 / 2 : ℝ)), 1 + t ≠ 0 := fun t ht ↦ by
    have hge : -(1 / 2 : ℝ) ≤ t := ht
    linarith
  have hg_cont : ContinuousOn g (Ici (-(1 / 2 : ℝ))) := by
    refine ContinuousOn.sub ?_ (by fun_prop)
    refine ContinuousOn.mul (by fun_prop) ?_
    exact Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ hmem_ne t ht
  have hg'_cont : ContinuousOn g' (Ici (-(1 / 2 : ℝ))) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ (by fun_prop)) (by fun_prop)
    exact Real.continuousOn_log.comp (by fun_prop) fun t ht ↦ hmem_ne t ht
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg'_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ g' t := deriv_nonneg_nonneg_on_Ici
    (hg'_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
    (fun t ht ↦ hg'_deriv t (by linarith [mem_Ioi.mp ht]))
    (fun t ht ↦ div_nonneg (sq_nonneg t) (by linarith [mem_Ioi.mp ht])) hg'0
  have hg'_np : ∀ t ∈ Icc (-(1 / 2 : ℝ)) 0, g' t ≤ 0 := by
    have h := deriv_nonpos_nonneg_on_Iic (a := -(1 / 2 : ℝ)) (b := 0) (by norm_num)
      (hg'_cont.neg.mono Icc_subset_Ici_self)
      (fun t ht ↦ (hg'_deriv t (by linarith [ht.1])).neg)
      (fun t ht ↦ neg_nonpos.mpr (div_nonneg (sq_nonneg t) (by linarith [ht.1])))
      (by simp [hg'0])
    intro t ht
    have ht' := h t ht
    simp only [Pi.neg_apply] at ht'
    linarith
  have hg_low : 0 ≤ g u := by
    rcases le_total 0 u with h0 | h0
    · exact deriv_nonneg_nonneg_on_Ici (hg_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
        (fun t ht ↦ hg_deriv t (by linarith [mem_Ioi.mp ht]))
        (fun t ht ↦ hg'_nn t (le_of_lt ht)) hg0 u h0
    · exact deriv_nonpos_nonneg_on_Iic (a := -(1 / 2 : ℝ)) (b := 0) (by norm_num)
        (hg_cont.mono Icc_subset_Ici_self)
        (fun t ht ↦ hg_deriv t (by linarith [ht.1]))
        (fun t ht ↦ hg'_np t ⟨ht.1.le, ht.2.le⟩) hg0 u ⟨hu, h0⟩
  let h : ℝ → ℝ := fun t ↦ t ^ 4 / 6 - g t
  let h' : ℝ → ℝ := fun t ↦ 2 / 3 * t ^ 3 - g' t
  let h'' : ℝ → ℝ := fun t ↦ t ^ 2 * (1 + 2 * t) / (1 + t)
  have hh_deriv : ∀ t, -1 < t → HasDerivAt h (h' t) t := fun t ht ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 6) (2 / 3 * t ^ 3) t := by
      convert (hasDerivAt_pow 4 t).div_const 6 using 1; ring
    exact hp.fun_sub (hg_deriv t ht)
  have hh'_deriv : ∀ t, -1 < t → HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ 2 / 3 * s ^ 3) (2 * t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ)) using 1; ring
    have hne : 1 + t ≠ 0 := by linarith
    convert hp.fun_sub (hg'_deriv t ht) using 1
    dsimp [h'', g'']; field_simp [hne]; ring
  have hh_cont : ContinuousOn h (Ici (-(1 / 2 : ℝ))) :=
    ContinuousOn.sub (by fun_prop) hg_cont
  have hh'_cont : ContinuousOn h' (Ici (-(1 / 2 : ℝ))) :=
    ContinuousOn.sub (by fun_prop) hg'_cont
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hh'0 : h' 0 = 0 := by simp [h', hg'0]
  have hh''_nn : ∀ t, -(1 / 2 : ℝ) ≤ t → 0 ≤ h'' t := fun t ht ↦
    div_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) (by linarith)
  have hh'_nn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ h' t := deriv_nonneg_nonneg_on_Ici
    (hh'_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
    (fun t ht ↦ hh'_deriv t (by linarith [mem_Ioi.mp ht]))
    (fun t ht ↦ hh''_nn t (by linarith [mem_Ioi.mp ht])) hh'0
  have hh'_np : ∀ t ∈ Icc (-(1 / 2 : ℝ)) 0, h' t ≤ 0 := by
    have hneg := deriv_nonpos_nonneg_on_Iic (a := -(1 / 2 : ℝ)) (b := 0) (by norm_num)
      (hh'_cont.neg.mono Icc_subset_Ici_self)
      (fun t ht ↦ (hh'_deriv t (by linarith [ht.1])).neg)
      (fun t ht ↦ neg_nonpos.mpr (hh''_nn t ht.1.le))
      (by simp [hh'0])
    intro t ht
    have ht' := hneg t ht
    simp only [Pi.neg_apply] at ht'
    linarith
  have hh_nn : 0 ≤ h u := by
    rcases le_total 0 u with h0 | h0
    · exact deriv_nonneg_nonneg_on_Ici (hh_cont.mono (Ici_subset_Ici.mpr (by norm_num)))
        (fun t ht ↦ hh_deriv t (by linarith [mem_Ioi.mp ht]))
        (fun t ht ↦ hh'_nn t (le_of_lt ht)) hh0 u h0
    · exact deriv_nonpos_nonneg_on_Iic (a := -(1 / 2 : ℝ)) (b := 0) (by norm_num)
        (hh_cont.mono Icc_subset_Ici_self)
        (fun t ht ↦ hh_deriv t (by linarith [ht.1]))
        (fun t ht ↦ hh'_np t ⟨ht.1.le, ht.2.le⟩) hh0 u ⟨hu, h0⟩
  exact ⟨hg_low, by dsimp [h, g] at hh_nn ⊢; linarith⟩

private lemma abs_negMulLog_sub_cubic_le (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1) :
    ∃ K ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1,
      |Real.negMulLog x - (Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀) -
        (x - p₀) ^ 2 / (2 * p₀) + (x - p₀) ^ 3 / (6 * p₀ ^ 2))| ≤ K * (x - p₀) ^ 4 := by
  let P : ℝ → ℝ := fun x ↦ Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀) -
    (x - p₀) ^ 2 / (2 * p₀) + (x - p₀) ^ 3 / (6 * p₀ ^ 2)
  let B : ℝ := 1 + (|Real.negMulLog p₀| + (|Real.log p₀| + 1) + (2 * p₀)⁻¹ + (6 * p₀ ^ 2)⁻¹)
  let K : ℝ := max (1 / (6 * p₀ ^ 3)) (16 * B / p₀ ^ 4)
  refine ⟨K, le_trans (by positivity) (le_max_left _ _), fun x hx ↦ ?_⟩
  by_cases hgood : p₀ / 2 ≤ x
  · let u : ℝ := (x - p₀) / p₀
    have hu_ge : -(1 / 2 : ℝ) ≤ u := by
      dsimp [u]
      rw [le_div_iff₀ hp₀]
      linarith
    have hx_eq : x = p₀ * (1 + u) := by dsimp [u]; field_simp [hp₀.ne']; ring
    have hu1_pos : 0 < 1 + u := by linarith
    have hid : Real.negMulLog x - P x =
        -p₀ * ((1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6)) := by
      rw [Real.negMulLog, hx_eq, Real.log_mul hp₀.ne' hu1_pos.ne']
      dsimp [P, u, Real.negMulLog]
      field_simp [hp₀.ne']
      ring
    obtain ⟨h0, h1⟩ := negMulLog_one_add_remainder_bounds hu_ge
    rw [hid, abs_mul, abs_neg, abs_of_pos hp₀, abs_of_nonneg h0]
    have hpow : p₀ * (u ^ 4 / 6) = 1 / (6 * p₀ ^ 3) * (x - p₀) ^ 4 := by
      dsimp [u]; field_simp [hp₀.ne']
    calc
      p₀ * ((1 + u) * Real.log (1 + u) - (u + u ^ 2 / 2 - u ^ 3 / 6))
          ≤ p₀ * (u ^ 4 / 6) := mul_le_mul_of_nonneg_left h1 hp₀.le
      _ = 1 / (6 * p₀ ^ 3) * (x - p₀) ^ 4 := hpow
      _ ≤ K * (x - p₀) ^ 4 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hgood
    have hdiff_ge : p₀ / 2 ≤ |x - p₀| := by
      rw [abs_of_neg (by linarith)]; linarith
    have hpow_ge : (p₀ / 2) ^ 4 ≤ (x - p₀) ^ 4 := by
      have hsq : (p₀ / 2) ^ 2 ≤ (x - p₀) ^ 2 := by
        rw [← sq_abs (x - p₀)]
        exact sq_le_sq' (by linarith) hdiff_ge
      calc
        (p₀ / 2) ^ 4 = ((p₀ / 2) ^ 2) ^ 2 := by ring
        _ ≤ ((x - p₀) ^ 2) ^ 2 :=
              sq_le_sq' (by linarith [sq_nonneg (p₀ / 2), sq_nonneg (x - p₀)]) hsq
        _ = (x - p₀) ^ 4 := by ring
    have hlog_le : Real.negMulLog x ≤ 1 := by
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hlin : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)
        rw [Real.log_inv] at hlin
        rw [Real.negMulLog]
        calc
          -x * Real.log x = x * (-Real.log x) := by ring
          _ ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hlin hx.1
          _ = 1 - x := by field_simp [hx0]
          _ ≤ 1 := by linarith [hx.1]
    have hneg_abs : |Real.negMulLog x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.negMulLog_nonneg hx.1 hx.2], hlog_le⟩
    have hxp : |x - p₀| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hp₁], by linarith [hx.2, hp₀]⟩
    have hxp2 : (x - p₀) ^ 2 ≤ 1 := by
      simpa using sq_le_sq' (by linarith [abs_nonneg (x - p₀), hxp]) hxp
    have hxp3 : |x - p₀| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hxp
    have hP_abs : |P x| ≤ |Real.negMulLog p₀| + (|Real.log p₀| + 1) + (2 * p₀)⁻¹ +
        (6 * p₀ ^ 2)⁻¹ := by
      dsimp [P]
      have h1 : |(Real.log p₀ + 1) * (x - p₀)| ≤ |Real.log p₀| + 1 := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hxp (abs_nonneg _)).trans
          (by rw [mul_one]; exact (abs_add_le _ _).trans (by norm_num))
      have h2 : |(x - p₀) ^ 2 / (2 * p₀)| ≤ (2 * p₀)⁻¹ := by
        rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_pos (by positivity : 0 < (2 * p₀)⁻¹)]
        exact mul_le_of_le_one_left (by positivity) hxp2
      have h3 : |(x - p₀) ^ 3 / (6 * p₀ ^ 2)| ≤ (6 * p₀ ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, abs_mul, abs_pow (x - p₀) 3,
          abs_of_pos (by positivity : 0 < (6 * p₀ ^ 2)⁻¹)]
        exact mul_le_of_le_one_left (by positivity) hxp3
      calc
        |Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀) - (x - p₀) ^ 2 / (2 * p₀) +
            (x - p₀) ^ 3 / (6 * p₀ ^ 2)|
            ≤ |Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀) - (x - p₀) ^ 2 / (2 * p₀)| +
                |(x - p₀) ^ 3 / (6 * p₀ ^ 2)| := abs_add_le _ _
        _ ≤ |Real.negMulLog p₀ - (Real.log p₀ + 1) * (x - p₀)| +
              |(x - p₀) ^ 2 / (2 * p₀)| + |(x - p₀) ^ 3 / (6 * p₀ ^ 2)| := by
                gcongr; exact abs_sub _ _
        _ ≤ |Real.negMulLog p₀| + |(Real.log p₀ + 1) * (x - p₀)| +
              |(x - p₀) ^ 2 / (2 * p₀)| + |(x - p₀) ^ 3 / (6 * p₀ ^ 2)| := by
                gcongr; exact abs_sub _ _
        _ ≤ |Real.negMulLog p₀| + (|Real.log p₀| + 1) + (2 * p₀)⁻¹ + (6 * p₀ ^ 2)⁻¹ := by
                gcongr
    have hdiff_le : |Real.negMulLog x - P x| ≤ B :=
      (abs_sub _ _).trans (add_le_add hneg_abs hP_abs)
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have h16 : B = (16 * B / p₀ ^ 4) * (p₀ / 2) ^ 4 := by
      field_simp [hp₀.ne']; ring
    calc
      |Real.negMulLog x - P x| ≤ B := hdiff_le
      _ = (16 * B / p₀ ^ 4) * (p₀ / 2) ^ 4 := h16
      _ ≤ (16 * B / p₀ ^ 4) * (x - p₀) ^ 4 :=
            mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ ≤ K * (x - p₀) ^ 4 := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end AnalyticalBounds

section Moments

section CenteredIndHelpers

private def centeredInd {α : Type*} [DecidableEq α] (p : PMF α) (a z : α) : ℝ :=
  (if z = a then (1 : ℝ) else 0) - (p a).toReal

private lemma abs_centeredInd_le_one {α : Type*} [DecidableEq α] (p : PMF α) (a z : α) :
    |centeredInd p a z| ≤ 1 := by
  have hp0 : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
  have hp1 : (p a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
  dsimp [centeredInd]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma measurable_centeredInd {α : Type*} [Finite α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (a : α) : Measurable (centeredInd p a) :=
  Measurable.of_discrete

private lemma integral_pmf_eval_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (g : α → ℝ) :
    ∫ z, g z ∂p.toMeasure = ∑ z : α, (p z).toReal * g z := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_eq_mul, Measure.real, p.toMeasure_apply_singleton z (measurableSet_singleton z)]

private lemma empiricalDist_sub_eq_avg_centeredInd {Ω α : Type*} [DecidableEq α]
    {n : ℕ} [NeZero n] (p : PMF α) (Z : Fin n → Ω → α) (a : α) (ω : Ω) :
    empiricalDist (fun k ↦ Z k ω) a - (p a).toReal =
      ((n : ℝ))⁻¹ * ∑ k : Fin n, centeredInd p a (Z k ω) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [empiricalDist_apply, empiricalCount_def, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, centeredInd, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]

private lemma mul_three_eq_prod_pow {n : ℕ} (f : Fin n → ℝ) (i j k : Fin n) :
    f i * f j * f k = ∏ t : Fin n,
      f t ^ ((if t = i then 1 else 0) + (if t = j then 1 else 0) + (if t = k then 1 else 0)) := by
  simp_rw [pow_add, Finset.prod_mul_distrib]
  have hsingle (x : Fin n) : (∏ t : Fin n, f t ^ (if t = x then 1 else 0)) = f x := by
    rw [Finset.prod_eq_single x]
    · simp
    · intro t _ htx; simp [htx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsingle i, hsingle j, hsingle k]

private lemma mul_four_eq_prod_pow {n : ℕ} (f : Fin n → ℝ) (i j k l : Fin n) :
    f i * f j * f k * f l = ∏ t : Fin n, f t ^
      ((if t = i then 1 else 0) + (if t = j then 1 else 0) +
        (if t = k then 1 else 0) + (if t = l then 1 else 0)) := by
  simp_rw [pow_add, Finset.prod_mul_distrib]
  have hsingle (x : Fin n) : (∏ t : Fin n, f t ^ (if t = x then 1 else 0)) = f x := by
    rw [Finset.prod_eq_single x]
    · simp
    · intro t _ htx; simp [htx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  rw [hsingle i, hsingle j, hsingle k, hsingle l]

end CenteredIndHelpers

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [IsProbabilityMeasure P] in
private lemma integral_centeredInd_eq_zero (p : PMF α) (a : α) {Z : Ω → α}
    (hZ : HasLaw Z p.toMeasure P) : ∫ ω, centeredInd p a (Z ω) ∂P = 0 := by
  let := Fintype.ofFinite α
  rw [← integral_map hZ.aemeasurable (measurable_centeredInd p a).aestronglyMeasurable,
    hZ.map_eq, integral_pmf_eval_eq_sum]
  have hsplit : (∑ z : α, (p z).toReal * centeredInd p a z) =
      (∑ z : α, (p z).toReal * if z = a then (1 : ℝ) else 0) -
        ∑ z : α, (p z).toReal * (p a).toReal := by
    simp_rw [centeredInd, mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, ← Finset.sum_mul]
  have hsum_p : ∑ z : α, (p z).toReal = 1 := by
    have hsum := p.tsum_coe
    rw [tsum_fintype] at hsum
    have hts := ENNReal.toReal_sum (s := (Finset.univ : Finset α)) (fun z _ ↦ p.apply_ne_top z)
    rw [hsum, ENNReal.toReal_one] at hts
    exact hts.symm
  have hind : (∑ z : α, (p z).toReal * if z = a then (1 : ℝ) else 0) = (p a).toReal := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro z _ hza; simp [hza]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hind, hsum_p, one_mul, sub_self]

omit [IsProbabilityMeasure P] in
private lemma integral_centeredInd_sq (p : PMF α) (a : α) {Z : Ω → α}
    (hZ : HasLaw Z p.toMeasure P) :
    ∫ ω, centeredInd p a (Z ω) ^ 2 ∂P = (p a).toReal * (1 - (p a).toReal) := by
  let := Fintype.ofFinite α
  have hm : AEStronglyMeasurable (fun z ↦ centeredInd p a z ^ 2) (P.map Z) :=
    Measurable.of_discrete.aestronglyMeasurable
  rw [← integral_map hZ.aemeasurable hm, hZ.map_eq, integral_pmf_eval_eq_sum]
  have hsplit : ∀ z : α, (p z).toReal * centeredInd p a z ^ 2 =
      (if z = a then (p a).toReal * (1 - (p a).toReal) ^ 2 else (p z).toReal * (p a).toReal ^ 2) :=
    fun z ↦ by
      dsimp [centeredInd]
      split_ifs with hz
      · subst hz; ring
      · ring
  simp_rw [hsplit]
  have hsum_p : ∑ z : α, (p z).toReal = 1 := by
    have hsum := p.tsum_coe
    rw [tsum_fintype] at hsum
    have hts := ENNReal.toReal_sum (s := (Finset.univ : Finset α)) (fun z _ ↦ p.apply_ne_top z)
    rw [hsum, ENNReal.toReal_one] at hts
    exact hts.symm
  have hrest : (∑ z ∈ Finset.univ.erase a, (p z).toReal) = 1 - (p a).toReal := by
    have := Finset.add_sum_erase Finset.univ (fun z ↦ (p z).toReal) (Finset.mem_univ a)
    linarith
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
  simp only [↓reduceIte]
  have hsum2 : (∑ x ∈ Finset.univ.erase a,
      if x = a then (p a).toReal * (1 - (p a).toReal) ^ 2 else (p x).toReal * (p a).toReal ^ 2) =
      (1 - (p a).toReal) * (p a).toReal ^ 2 := by
    have hcongr : ∀ x ∈ Finset.univ.erase a,
        (if x = a then (p a).toReal * (1 - (p a).toReal) ^ 2
          else (p x).toReal * (p a).toReal ^ 2) =
          (p x).toReal * (p a).toReal ^ 2 := fun x hx ↦ by
      simp [Finset.ne_of_mem_erase hx]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hrest]
  rw [hsum2]; ring

private lemma integrable_centeredInd_pow {n : ℕ} (p : PMF α) (a : α) {Z : Fin n → Ω → α}
    (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) (m : Fin n → ℕ) :
    Integrable (fun ω ↦ ∏ t : Fin n, centeredInd p a (Z t ω) ^ m t) P := by
  refine Integrable.of_mem_Icc (-1) 1 ?_ (ae_of_all _ fun ω ↦ ?_)
  · refine Finset.aemeasurable_fun_prod (Finset.univ : Finset (Fin n)) fun t _ ↦ ?_
    exact ((measurable_centeredInd p a).pow_const (m t)).comp_aemeasurable (hZ t).aemeasurable
  · have hbd : |∏ t : Fin n, centeredInd p a (Z t ω) ^ m t| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun t _ ↦ by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_centeredInd_le_one p a (Z t ω))
    exact abs_le.mp hbd

omit [IsProbabilityMeasure P] in
private lemma integral_prod_centeredInd_pow_eq_zero {n : ℕ} {p : PMF α} (a : α)
    {Z : Fin n → Ω → α} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P)
    {m : Fin n → ℕ} {t₀ : Fin n} (ht₀ : m t₀ = 1) :
    ∫ ω, ∏ t : Fin n, centeredInd p a (Z t ω) ^ m t ∂P = 0 := by
  have hcomp := hindep.integral_fun_prod_comp (f := fun t z ↦ centeredInd p a z ^ m t)
    (fun k ↦ (hZ k).aemeasurable)
    (fun k ↦ ((measurable_centeredInd p a).pow_const (m k)).aestronglyMeasurable)
  rw [hcomp]
  refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
  simp only [ht₀, pow_one]
  exact integral_centeredInd_eq_zero p a (hZ t₀)

/-- Each empirical frequency `empiricalDist (fun k ↦ Z k ω) a` is an unbiased estimator of
`(p a).toReal` for i.i.d. samples from `p`. -/
theorem integral_empiricalDist_apply {n : ℕ} [NeZero n] (p : PMF α) (a : α)
    {Z : Fin n → Ω → α} (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    ∫ ω, empiricalDist (fun k ↦ Z k ω) a ∂P = (p a).toReal := by
  have h_eq (ω : Ω) : empiricalDist (fun k ↦ Z k ω) a =
      (p a).toReal + ((n : ℝ))⁻¹ * ∑ k : Fin n, centeredInd p a (Z k ω) := by
    linarith [empiricalDist_sub_eq_avg_centeredInd p Z a ω]
  have hint_k (k : Fin n) : Integrable (fun ω ↦ centeredInd p a (Z k ω)) P :=
    Integrable.of_mem_Icc (-1) 1
      ((measurable_centeredInd p a).comp_aemeasurable (hZ k).aemeasurable)
      (ae_of_all _ fun ω ↦ abs_le.mp (abs_centeredInd_le_one p a (Z k ω)))
  have hint_sum : Integrable (fun ω ↦ ∑ k : Fin n, centeredInd p a (Z k ω)) P :=
    integrable_finsetSum Finset.univ fun k _ ↦ hint_k k
  simp_rw [h_eq]
  rw [integral_add (integrable_const _) (hint_sum.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
  simp [integral_centeredInd_eq_zero p a (hZ _)]

/-- Exact variance formula `E[(p̂_n(a) - p_a)^2] = p_a (1 - p_a) / n` for i.i.d. samples from
`p`. -/
theorem integral_empiricalDist_sub_sq {n : ℕ} [NeZero n] (p : PMF α) (a : α)
    {Z : Fin n → Ω → α} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    ∫ ω, (empiricalDist (fun k ↦ Z k ω) a - (p a).toReal) ^ 2 ∂P =
      (p a).toReal * (1 - (p a).toReal) / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have heq (ω : Ω) : (empiricalDist (fun k ↦ Z k ω) a - (p a).toReal) ^ 2 =
      ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        centeredInd p a (Z i ω) * centeredInd p a (Z j ω) := by
    rw [empiricalDist_sub_eq_avg_centeredInd, mul_pow, inv_pow,
      sq (∑ k : Fin n, centeredInd p a (Z k ω)), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hint_pair (i j : Fin n) :
      Integrable (fun ω ↦ centeredInd p a (Z i ω) * centeredInd p a (Z j ω)) P :=
    Integrable.of_mem_Icc (-1) 1
      (((measurable_centeredInd p a).comp_aemeasurable (hZ i).aemeasurable).mul
        ((measurable_centeredInd p a).comp_aemeasurable (hZ j).aemeasurable))
      (ae_of_all _ fun ω ↦ abs_le.mp (by
        rw [abs_mul]
        exact (mul_le_mul (abs_centeredInd_le_one p a _) (abs_centeredInd_le_one p a _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)))
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_pair i j]
  have hinner (i : Fin n) :
      ∫ ω, ∑ j : Fin n, centeredInd p a (Z i ω) * centeredInd p a (Z j ω) ∂P =
        (p a).toReal * (1 - (p a).toReal) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_pair i j, Finset.sum_eq_single i]
    · simpa only [← sq] using integral_centeredInd_sq p a (hZ i)
    · intro j _ hji
      have hind := ((hindep.indepFun hji.symm).comp (measurable_centeredInd p a)
        (measurable_centeredInd p a)).integral_fun_mul_eq_mul_integral
        ((measurable_centeredInd p a).comp_aemeasurable (hZ i).aemeasurable).aestronglyMeasurable
        ((measurable_centeredInd p a).comp_aemeasurable (hZ j).aemeasurable).aestronglyMeasurable
      dsimp only [Function.comp_def] at hind
      rw [hind, integral_centeredInd_eq_zero p a (hZ i), integral_centeredInd_eq_zero p a (hZ j),
        mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]

/-- Explicit $O(n^{-2})$ bound `|E[(p̂_n(a) - p_a)^3]| ≤ n⁻²` for the third central moment of
empirical frequencies under i.i.d. sampling. -/
theorem abs_integral_empiricalDist_sub_cube_le {n : ℕ} [NeZero n] (p : PMF α) (a : α)
    {Z : Fin n → Ω → α} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    |∫ ω, (empiricalDist (fun k ↦ Z k ω) a - (p a).toReal) ^ 3 ∂P| ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have h2 (ω : Ω) : (∑ j : Fin n, centeredInd p a (Z j ω)) *
      (∑ k : Fin n, centeredInd p a (Z k ω)) =
      ∑ j : Fin n, ∑ k : Fin n, centeredInd p a (Z j ω) * centeredInd p a (Z k ω) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have heq (ω : Ω) : (empiricalDist (fun k ↦ Z k ω) a - (p a).toReal) ^ 3 =
      ((n : ℝ) ^ 3)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        centeredInd p a (Z i ω) * centeredInd p a (Z j ω) * centeredInd p a (Z k ω) := by
    rw [empiricalDist_sub_eq_avg_centeredInd, mul_pow, inv_pow]
    congr 1
    rw [pow_three (∑ k : Fin n, centeredInd p a (Z k ω)), h2, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← mul_assoc]
  have hint3 (i j k : Fin n) : Integrable (fun ω ↦
      centeredInd p a (Z i ω) * centeredInd p a (Z j ω) * centeredInd p a (Z k ω)) P := by
    have hmul : (fun ω ↦ centeredInd p a (Z i ω) * centeredInd p a (Z j ω) *
        centeredInd p a (Z k ω)) = fun ω ↦ ∏ t : Fin n, centeredInd p a (Z t ω) ^
          ((if t = i then 1 else 0) + (if t = j then 1 else 0) + (if t = k then 1 else 0)) := by
      funext ω; exact mul_three_eq_prod_pow (fun t ↦ centeredInd p a (Z t ω)) i j k
    rw [hmul]; exact integrable_centeredInd_pow p a hZ _
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint3 i j k]
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∫ ω,
      centeredInd p a (Z i ω) * centeredInd p a (Z j ω) * centeredInd p a (Z k ω) ∂P) =
      ∑ i : Fin n, ∫ ω, centeredInd p a (Z i ω) ^ 3 ∂P := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp_rw [pow_three, mul_assoc]
      · intro k _ hki
        have h1 : (fun ω ↦ centeredInd p a (Z i ω) * centeredInd p a (Z i ω) *
            centeredInd p a (Z k ω)) = fun ω ↦ ∏ t : Fin n, centeredInd p a (Z t ω) ^
              ((if t = i then 1 else 0) + (if t = i then 1 else 0) +
                (if t = k then 1 else 0)) := by
          funext ω; exact mul_three_eq_prod_pow (fun t ↦ centeredInd p a (Z t ω)) i i k
        rw [h1]
        exact integral_prod_centeredInd_pow_eq_zero a hindep hZ (t₀ := k) (by simp [hki])
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have h1 : (fun ω ↦ centeredInd p a (Z i ω) * centeredInd p a (Z j ω) *
          centeredInd p a (Z k ω)) = fun ω ↦ ∏ t : Fin n, centeredInd p a (Z t ω) ^
            ((if t = i then 1 else 0) + (if t = j then 1 else 0) + (if t = k then 1 else 0)) := by
        funext ω; exact mul_three_eq_prod_pow (fun t ↦ centeredInd p a (Z t ω)) i j k
      rw [h1]
      by_cases hjk : k = j
      · exact integral_prod_centeredInd_pow_eq_zero a hindep hZ (t₀ := i)
          (by simp [hji.symm, hjk])
      · by_cases hik : k = i
        · exact integral_prod_centeredInd_pow_eq_zero a hindep hZ (t₀ := j)
            (by simp [hji, hik])
        · exact integral_prod_centeredInd_pow_eq_zero a hindep hZ (t₀ := k)
            (by simp [hik, hjk])
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint3 _ j k]
  simp_rw [integral_finsetSum Finset.univ fun k _ ↦ hint3 _ _ k]
  rw [hsum_eq]
  have hdiag : |∑ i : Fin n, ∫ ω, centeredInd p a (Z i ω) ^ 3 ∂P| ≤ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ i : Fin n, |∫ ω, centeredInd p a (Z i ω) ^ 3 ∂P|
          ≤ ∑ i : Fin n, ∫ ω, |centeredInd p a (Z i ω) ^ 3| ∂P :=
            Finset.sum_le_sum fun i _ ↦ abs_integral_le_integral_abs
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle : ∀ ω, |centeredInd p a (Z i ω) ^ 3| ≤ 1 := fun ω ↦ by
              rw [abs_pow]
              exact pow_le_one₀ (abs_nonneg _) (abs_centeredInd_le_one p a _)
            exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const 1) (ae_of_all _ hle)).trans_eq (by simp)
      _ = n := by simp
  have hinv_nn : 0 ≤ ((n : ℝ) ^ 3)⁻¹ := by positivity
  rw [abs_mul, abs_of_nonneg hinv_nn]
  calc
    ((n : ℝ) ^ 3)⁻¹ * |∑ i : Fin n, ∫ ω, centeredInd p a (Z i ω) ^ 3 ∂P|
        ≤ ((n : ℝ) ^ 3)⁻¹ * n := mul_le_mul_of_nonneg_left hdiag hinv_nn
    _ = ((n : ℝ) ^ 2)⁻¹ := by
        have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        field_simp [hn]

omit [IsProbabilityMeasure P] in
private lemma prod_four_centeredInd_eq_zero_of_not_paired {n : ℕ} {p : PMF α} (a : α)
    {Z : Fin n → Ω → α} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P)
    {i j k l : Fin n} (hnot : ¬ ((i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k))) :
    ∫ ω, centeredInd p a (Z i ω) * centeredInd p a (Z j ω) *
      centeredInd p a (Z k ω) * centeredInd p a (Z l ω) ∂P = 0 := by
  have h1 : (fun ω ↦ centeredInd p a (Z i ω) * centeredInd p a (Z j ω) *
      centeredInd p a (Z k ω) * centeredInd p a (Z l ω)) = fun ω ↦
        ∏ t : Fin n, centeredInd p a (Z t ω) ^
          ((if t = i then 1 else 0) + (if t = j then 1 else 0) +
            (if t = k then 1 else 0) + (if t = l then 1 else 0)) := by
    funext ω; exact mul_four_eq_prod_pow (fun t ↦ centeredInd p a (Z t ω)) i j k l
  rw [h1]
  by_cases hij : i = j
  · have hkl : k ≠ l := fun h ↦ hnot (Or.inl ⟨hij, h⟩)
    by_cases hik : i = k
    · have hli : l ≠ i := fun h ↦ hkl (hik.symm.trans h.symm)
      have hlj : l ≠ j := fun h ↦ hli (h.trans hij.symm)
      exact integral_prod_centeredInd_pow_eq_zero a hindep hZ (t₀ := l)
        (by simp [hli, hlj, hkl.symm])
    · have hki : k ≠ i := Ne.symm hik
      have hkj : k ≠ j := fun h ↦ hki (h.trans hij.symm)
      exact integral_prod_centeredInd_pow_eq_zero a hindep hZ (t₀ := k)
        (by simp [hki, hkj, hkl])
  · by_cases hik : i = k
    · have hjl : j ≠ l := fun h ↦ hnot (Or.inr (Or.inl ⟨hik, h⟩))
      have hji : j ≠ i := Ne.symm hij
      have hjk : j ≠ k := fun h ↦ hji (h.trans hik.symm)
      exact integral_prod_centeredInd_pow_eq_zero a hindep hZ (t₀ := j)
        (by simp [hji, hjk, hjl])
    · by_cases hil : i = l
      · have hjk : j ≠ k := fun h ↦ hnot (Or.inr (Or.inr ⟨hil, h⟩))
        have hji : j ≠ i := Ne.symm hij
        have hjl : j ≠ l := fun h ↦ hji (h.trans hil.symm)
        exact integral_prod_centeredInd_pow_eq_zero a hindep hZ (t₀ := j)
          (by simp [hji, hjk, hjl])
      · exact integral_prod_centeredInd_pow_eq_zero a hindep hZ (t₀ := i)
          (by simp [hij, hik, hil])

/-- Explicit $O(n^{-2})$ bound `E[(p̂_n(a) - p_a)^4] ≤ 3 / n^2` for the fourth central moment of
empirical frequencies under i.i.d. sampling. -/
theorem integral_empiricalDist_sub_pow_four_le {n : ℕ} [NeZero n] (p : PMF α) (a : α)
    {Z : Fin n → Ω → α} (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    ∫ ω, (empiricalDist (fun k ↦ Z k ω) a - (p a).toReal) ^ 4 ∂P ≤ 3 / (n : ℝ) ^ 2 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let F : Fin n × Fin n × Fin n × Fin n → Ω → ℝ := fun q ω ↦
    centeredInd p a (Z q.1 ω) * centeredInd p a (Z q.2.1 ω) *
      centeredInd p a (Z q.2.2.1 ω) * centeredInd p a (Z q.2.2.2 ω)
  have h2 (ω : Ω) : (∑ i : Fin n, centeredInd p a (Z i ω)) *
      (∑ j : Fin n, centeredInd p a (Z j ω)) =
      ∑ i : Fin n, ∑ j : Fin n, centeredInd p a (Z i ω) * centeredInd p a (Z j ω) := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have heq (ω : Ω) : (empiricalDist (fun k ↦ Z k ω) a - (p a).toReal) ^ 4 =
      ((n : ℝ) ^ 4)⁻¹ * ∑ q : Fin n × Fin n × Fin n × Fin n, F q ω := by
    rw [empiricalDist_sub_eq_avg_centeredInd, mul_pow, inv_pow]
    congr 1
    rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, sq, h2, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [F]; ring
  have hint4 (q : Fin n × Fin n × Fin n × Fin n) : Integrable (F q) P := by
    have h1 : F q = fun ω ↦ ∏ t : Fin n, centeredInd p a (Z t ω) ^
        ((if t = q.1 then 1 else 0) + (if t = q.2.1 then 1 else 0) +
          (if t = q.2.2.1 then 1 else 0) + (if t = q.2.2.2 then 1 else 0)) := by
      funext ω
      exact mul_four_eq_prod_pow (fun t ↦ centeredInd p a (Z t ω)) q.1 q.2.1 q.2.2.1 q.2.2.2
    rw [h1]; exact integrable_centeredInd_pow p a hZ _
  simp_rw [heq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ ↦ hint4 q]
  let S₁ : Finset (Fin n × Fin n × Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).image (fun u : Fin n × Fin n ↦ (u.1, u.1, u.2, u.2))
  let S₂ : Finset (Fin n × Fin n × Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).image (fun u : Fin n × Fin n ↦ (u.1, u.2, u.1, u.2))
  let S₃ : Finset (Fin n × Fin n × Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).image (fun u : Fin n × Fin n ↦ (u.1, u.2, u.2, u.1))
  let S : Finset (Fin n × Fin n × Fin n × Fin n) := S₁ ∪ (S₂ ∪ S₃)
  have hmemS (q : Fin n × Fin n × Fin n × Fin n) :
      ((q.1 = q.2.1 ∧ q.2.2.1 = q.2.2.2) ∨ (q.1 = q.2.2.1 ∧ q.2.1 = q.2.2.2) ∨
        (q.1 = q.2.2.2 ∧ q.2.1 = q.2.2.1)) → q ∈ S := by
    rcases q with ⟨i, j, k, l⟩
    dsimp only
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, k), Finset.mem_univ _, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have hsum_eq : ∑ q : Fin n × Fin n × Fin n × Fin n, ∫ ω, F q ω ∂P =
      ∑ q ∈ S, ∫ ω, F q ω ∂P := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro q _ hqS
    exact prod_four_centeredInd_eq_zero_of_not_paired a hindep hZ
      fun h ↦ hqS (hmemS q h)
  have hS_card : S.card ≤ 3 * n ^ 2 := by
    have hc (T : Fin n × Fin n → Fin n × Fin n × Fin n × Fin n) :
        ((Finset.univ ×ˢ Finset.univ).image T).card ≤ n ^ 2 := by
      refine Finset.card_image_le.trans ?_
      simp [sq]
    calc
      S.card ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
      _ ≤ S₁.card + (S₂.card + S₃.card) := by gcongr; exact Finset.card_union_le _ _
      _ ≤ n ^ 2 + (n ^ 2 + n ^ 2) := add_le_add (hc _) (add_le_add (hc _) (hc _))
      _ = 3 * n ^ 2 := by ring
  have hbd_S : ∑ q ∈ S, ∫ ω, F q ω ∂P ≤ 3 * (n : ℝ) ^ 2 := by
    calc
      ∑ q ∈ S, ∫ ω, F q ω ∂P ≤ ∑ _q ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun q _ ↦ ?_
        have hle : ∀ ω, F q ω ≤ 1 := fun ω ↦ (le_abs_self _).trans <| by
          dsimp [F]
          simp_rw [abs_mul]
          have h12 : |centeredInd p a (Z q.1 ω)| * |centeredInd p a (Z q.2.1 ω)| ≤ 1 :=
            (mul_le_mul (abs_centeredInd_le_one p a _) (abs_centeredInd_le_one p a _)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          have h123 : |centeredInd p a (Z q.1 ω)| * |centeredInd p a (Z q.2.1 ω)| *
              |centeredInd p a (Z q.2.2.1 ω)| ≤ 1 :=
            (mul_le_mul h12 (abs_centeredInd_le_one p a _)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
          exact (mul_le_mul h123 (abs_centeredInd_le_one p a _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact (integral_mono (hint4 q) (integrable_const 1) hle).trans_eq (by simp)
      _ = (S.card : ℝ) := by simp
      _ ≤ 3 * (n : ℝ) ^ 2 := by exact_mod_cast hS_card
  rw [hsum_eq]
  calc
    ((n : ℝ) ^ 4)⁻¹ * ∑ q ∈ S, ∫ ω, F q ω ∂P
        ≤ ((n : ℝ) ^ 4)⁻¹ * (3 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hbd_S (by positivity)
    _ = 3 / (n : ℝ) ^ 2 := by field_simp [hn]

end Moments

section MillerMadowBias

section MillerMadowHelpers

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_empiricalPMF_apply {n : ℕ} [NeZero n] {Z : Fin n → Ω → α}
    (hZ : ∀ k, AEMeasurable (Z k) P) (a : α) :
    AEMeasurable (fun ω ↦ (empiricalPMF (fun k ↦ Z k ω) a).toReal) P := by
  have heq (ω : Ω) : (empiricalPMF (fun k ↦ Z k ω) a).toReal =
      ((n : ℝ))⁻¹ * ∑ k : Fin n, if Z k ω = a then (1 : ℝ) else 0 := by
    rw [toReal_empiricalPMF_apply, empiricalDist_apply, empiricalCount_def, Finset.card_filter,
      Nat.cast_sum]
    simp [div_eq_inv_mul]
  simp_rw [heq]
  refine (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_).const_mul _
  exact (Measurable.of_discrete (f := fun z : α ↦ if z = a then (1 : ℝ) else 0)).comp_aemeasurable
    (hZ k)

omit [IsProbabilityMeasure P] [Fintype α] [DecidableEq α] [MeasurableSpace α]
  [MeasurableSingletonClass α] in
private lemma negMulLog_le_one_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) : Real.negMulLog x ≤ 1 := by
  by_cases hz : x = 0
  · simp [hz]
  · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hz)
    have hlin := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hlin
    rw [Real.negMulLog]
    calc
      -x * Real.log x = x * (-Real.log x) := by ring
      _ ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hlin hx0
      _ = 1 - x := by field_simp [hz]
      _ ≤ 1 := by linarith

private lemma integrable_negMulLog_empiricalPMF_apply {n : ℕ} [NeZero n] {Z : Fin n → Ω → α}
    (hZ : ∀ k, AEMeasurable (Z k) P) (a : α) :
    Integrable (fun ω ↦ Real.negMulLog (empiricalPMF (fun k ↦ Z k ω) a).toReal) P :=
  Integrable.of_mem_Icc 0 1
    (Real.continuous_negMulLog.measurable.comp_aemeasurable (aemeasurable_empiricalPMF_apply hZ a))
    (ae_of_all _ fun _ ↦ ⟨Real.negMulLog_nonneg ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top ((empiricalPMF _).coe_le_one a)),
      negMulLog_le_one_of_nonneg ENNReal.toReal_nonneg⟩)

end MillerMadowHelpers

section TermBiasHelpers

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Finite α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [IsProbabilityMeasure P] [Finite α] in
private lemma integral_negMulLog_empiricalDist_of_not_mem_support {n : ℕ}
    {p : PMF α} {a : α} (ha : a ∉ p.support) {Z : Fin n → Ω → α}
    (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    ∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P = 0 := by
  have hpa : p a = 0 := (p.apply_eq_zero_iff a).2 ha
  have hzero : ∀ k : Fin n, ∀ᵐ ω ∂P, Z k ω ≠ a := fun k ↦ by
    have hpre : P {ω | Z k ω = a} = 0 := by
      have hm := (hZ k).map_eq
      have : P {ω | Z k ω = a} = (P.map (Z k)) {a} := by
        rw [Measure.map_apply_of_aemeasurable (hZ k).aemeasurable (measurableSet_singleton a)]
        rfl
      rw [this, hm, p.toMeasure_apply_singleton a (measurableSet_singleton a), hpa]
    exact ae_iff.2 (by simpa [ne_eq, not_not] using hpre)
  have hall : ∀ᵐ ω ∂P, ∀ k : Fin n, Z k ω ≠ a := ae_all_iff.mpr hzero
  have hae : (fun ω ↦ Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a)) =ᵐ[P] 0 :=
    hall.mono fun ω hω ↦ by
      simp [empiricalDist_apply, (empiricalCount_eq_zero_iff _ _).mpr hω]
  simp [integral_congr_ae hae]

private lemma term_bias_bound_of_mem_support {p : PMF α} {a : α} (ha : a ∈ p.support) :
    ∃ C_a ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (Z : Fin n → Ω → α),
      iIndepFun Z P → (∀ k, HasLaw (Z k) p.toMeasure P) →
      |∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P -
          (Real.negMulLog (p a).toReal - (1 - (p a).toReal) / (2 * (n : ℝ)))| ≤
        C_a / (n : ℝ) ^ 2 := by
  let := Fintype.ofFinite α
  have hp_pos : 0 < (p a).toReal :=
    ENNReal.toReal_pos ((p.mem_support_iff a).1 ha) (p.apply_ne_top a)
  have hp_le : (p a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
  obtain ⟨K, hK_nn, hK⟩ := abs_negMulLog_sub_cubic_le (p a).toReal hp_pos hp_le
  refine ⟨1 / (6 * (p a).toReal ^ 2) + 3 * K, by positivity, fun n _ Z hindep hZ ↦ ?_⟩
  let D : Ω → ℝ := fun ω ↦ empiricalDist (fun k ↦ Z k ω) a - (p a).toReal
  let Q : Ω → ℝ := fun ω ↦ Real.negMulLog (p a).toReal -
    (Real.log (p a).toReal + 1) * D ω - D ω ^ 2 / (2 * (p a).toReal) +
    D ω ^ 3 / (6 * (p a).toReal ^ 2)
  have hint_nml : Integrable (fun ω ↦ Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a)) P := by
    have heq : (fun ω ↦ Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a)) =
        fun ω ↦ Real.negMulLog (empiricalPMF (fun k ↦ Z k ω) a).toReal := by
      funext ω; rw [toReal_empiricalPMF_apply]
    rw [heq]
    exact integrable_negMulLog_empiricalPMF_apply (fun k ↦ (hZ k).aemeasurable) a
  have hD_aem : AEMeasurable D P :=
    ((aemeasurable_empiricalPMF_apply (fun k ↦ (hZ k).aemeasurable) a).sub_const
      (p a).toReal).congr (ae_of_all _ fun ω ↦ by simp [D, toReal_empiricalPMF_apply])
  have hint_D : Integrable D P :=
    Integrable.of_mem_Icc (-1) 1 hD_aem (ae_of_all _ fun ω ↦ by
      have h0 := empiricalDist_nonneg (fun k ↦ Z k ω) a
      have h1 : empiricalDist (fun k ↦ Z k ω) a ≤ 1 := by
        rw [← toReal_empiricalPMF_apply]
        exact ENNReal.toReal_mono ENNReal.one_ne_top ((empiricalPMF _).coe_le_one a)
      exact ⟨by linarith, by linarith⟩)
  have hint_D2 : Integrable (fun ω ↦ D ω ^ 2) P :=
    Integrable.of_mem_Icc 0 1 (hD_aem.pow_const 2) (ae_of_all _ fun ω ↦ by
      have h0 := empiricalDist_nonneg (fun k ↦ Z k ω) a
      have h1 : empiricalDist (fun k ↦ Z k ω) a ≤ 1 := by
        rw [← toReal_empiricalPMF_apply]
        exact ENNReal.toReal_mono ENNReal.one_ne_top ((empiricalPMF _).coe_le_one a)
      have hab : |D ω| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨sq_nonneg _, by simpa using sq_le_sq' (by linarith [abs_nonneg (D ω)]) hab⟩)
  have hint_D3 : Integrable (fun ω ↦ D ω ^ 3) P :=
    Integrable.of_mem_Icc (-1) 1 (hD_aem.pow_const 3) (ae_of_all _ fun ω ↦ by
      have h0 := empiricalDist_nonneg (fun k ↦ Z k ω) a
      have h1 : empiricalDist (fun k ↦ Z k ω) a ≤ 1 := by
        rw [← toReal_empiricalPMF_apply]
        exact ENNReal.toReal_mono ENNReal.one_ne_top ((empiricalPMF _).coe_le_one a)
      have hab : |D ω| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact abs_le.mp (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hab))
  have hint_D4 : Integrable (fun ω ↦ D ω ^ 4) P :=
    Integrable.of_mem_Icc 0 1 (hD_aem.pow_const 4) (ae_of_all _ fun ω ↦ by
      have h0 := empiricalDist_nonneg (fun k ↦ Z k ω) a
      have h1 : empiricalDist (fun k ↦ Z k ω) a ≤ 1 := by
        rw [← toReal_empiricalPMF_apply]
        exact ENNReal.toReal_mono ENNReal.one_ne_top ((empiricalPMF _).coe_le_one a)
      have hab : |D ω| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨by positivity, by
        rw [← abs_of_nonneg (by positivity : 0 ≤ D ω ^ 4), abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hab⟩)
  have hint1 : Integrable (fun ω ↦ Real.negMulLog (p a).toReal -
      (Real.log (p a).toReal + 1) * D ω) P :=
    (integrable_const _).sub (hint_D.const_mul _)
  have hint2 : Integrable (fun ω ↦ Real.negMulLog (p a).toReal -
      (Real.log (p a).toReal + 1) * D ω - D ω ^ 2 / (2 * (p a).toReal)) P :=
    hint1.sub (hint_D2.div_const _)
  have hint_Q : Integrable Q P := hint2.add (hint_D3.div_const _)
  have hQ_int : ∫ ω, Q ω ∂P = Real.negMulLog (p a).toReal - (1 - (p a).toReal) / (2 * (n : ℝ)) +
      (∫ ω, D ω ^ 3 ∂P) / (6 * (p a).toReal ^ 2) := by
    dsimp [Q]
    rw [integral_add hint2 (hint_D3.div_const _), integral_sub hint1 (hint_D2.div_const _),
      integral_sub (integrable_const _) (hint_D.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_div, integral_div]
    have hD_int : ∫ ω, D ω ∂P = 0 := by
      dsimp [D]
      have hmeas : AEMeasurable (fun ω ↦ empiricalDist (fun k ↦ Z k ω) a) P :=
        (aemeasurable_empiricalPMF_apply (fun k ↦ (hZ k).aemeasurable) a).congr
          (ae_of_all _ fun ω ↦ toReal_empiricalPMF_apply _ _)
      have hint_ed : Integrable (fun ω ↦ empiricalDist (fun k ↦ Z k ω) a) P :=
        Integrable.of_mem_Icc 0 1 hmeas (ae_of_all _ fun ω ↦
          ⟨empiricalDist_nonneg _ _, by
            rw [← toReal_empiricalPMF_apply]
            exact ENNReal.toReal_mono ENNReal.one_ne_top ((empiricalPMF _).coe_le_one a)⟩)
      rw [integral_sub hint_ed (integrable_const _), integral_empiricalDist_apply p a hZ,
        integral_const, probReal_univ, one_smul, sub_self]
    have hD2_int : ∫ ω, D ω ^ 2 ∂P = (p a).toReal * (1 - (p a).toReal) / n :=
      integral_empiricalDist_sub_sq p a hindep hZ
    rw [hD_int, mul_zero, sub_zero, hD2_int]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hp_ne : (p a).toReal ≠ 0 := hp_pos.ne'
    field_simp [hn, hp_ne]
  have hpt : ∀ ω, |Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) - Q ω| ≤ K * D ω ^ 4 :=
    fun ω ↦ by
      have h0 := empiricalDist_nonneg (fun k ↦ Z k ω) a
      have h1 : empiricalDist (fun k ↦ Z k ω) a ≤ 1 := by
        rw [← toReal_empiricalPMF_apply]
        exact ENNReal.toReal_mono ENNReal.one_ne_top ((empiricalPMF _).coe_le_one a)
      exact hK (empiricalDist (fun k ↦ Z k ω) a) ⟨h0, h1⟩
  have hrem_le : |∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P - ∫ ω, Q ω ∂P| ≤
      3 * K / (n : ℝ) ^ 2 := by
    rw [← integral_sub hint_nml hint_Q]
    calc
      |∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) - Q ω ∂P|
          ≤ ∫ ω, |Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) - Q ω| ∂P :=
            abs_integral_le_integral_abs
      _ ≤ ∫ ω, K * D ω ^ 4 ∂P :=
            integral_mono ((hint_nml.sub hint_Q).abs) (hint_D4.const_mul K) hpt
      _ = K * ∫ ω, D ω ^ 4 ∂P := integral_const_mul _ _
      _ ≤ K * (3 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (integral_empiricalDist_sub_pow_four_le p a hindep hZ) hK_nn
      _ = 3 * K / (n : ℝ) ^ 2 := by ring
  have h3_le : |(∫ ω, D ω ^ 3 ∂P) / (6 * (p a).toReal ^ 2)| ≤
      1 / (6 * (p a).toReal ^ 2) / (n : ℝ) ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 6 * (p a).toReal ^ 2)]
    have hcube := abs_integral_empiricalDist_sub_cube_le p a hindep hZ
    have h1 : |∫ ω, D ω ^ 3 ∂P| / (6 * (p a).toReal ^ 2) ≤
        ((n : ℝ) ^ 2)⁻¹ / (6 * (p a).toReal ^ 2) :=
      div_le_div_of_nonneg_right hcube (by positivity)
    have h2 : ((n : ℝ) ^ 2)⁻¹ / (6 * (p a).toReal ^ 2) =
        1 / (6 * (p a).toReal ^ 2) / (n : ℝ) ^ 2 := by
      have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have hp_ne : (p a).toReal ≠ 0 := hp_pos.ne'
      field_simp [hn, hp_ne]
    exact h1.trans_eq h2
  have hsplit : ∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P -
      (Real.negMulLog (p a).toReal - (1 - (p a).toReal) / (2 * (n : ℝ))) =
      (∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P - ∫ ω, Q ω ∂P) +
        (∫ ω, D ω ^ 3 ∂P) / (6 * (p a).toReal ^ 2) := by
    rw [hQ_int]; ring
  rw [hsplit]
  calc
    |(∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P - ∫ ω, Q ω ∂P) +
        (∫ ω, D ω ^ 3 ∂P) / (6 * (p a).toReal ^ 2)|
        ≤ |∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P - ∫ ω, Q ω ∂P| +
            |(∫ ω, D ω ^ 3 ∂P) / (6 * (p a).toReal ^ 2)| := abs_add_le _ _
    _ ≤ 3 * K / (n : ℝ) ^ 2 + 1 / (6 * (p a).toReal ^ 2) / (n : ℝ) ^ 2 := add_le_add hrem_le h3_le
    _ = (1 / (6 * (p a).toReal ^ 2) + 3 * K) / (n : ℝ) ^ 2 := by ring

end TermBiasHelpers

variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype α] [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Integrability of the plug-in empirical Shannon entropy on a finite alphabet. -/
theorem integrable_pmfShannonEntropyReal_empiricalPMF {n : ℕ} [NeZero n] {Z : Fin n → Ω → α}
    (hZ : ∀ k, AEMeasurable (Z k) P) :
    Integrable (fun ω ↦ pmfShannonEntropyReal (empiricalPMF fun k ↦ Z k ω)) P := by
  simp_rw [pmfShannonEntropyReal_def]
  exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_negMulLog_empiricalPMF_apply hZ a

/-- **Finite-sample Miller–Madow Shannon entropy bias bound** for an arbitrary finite-alphabet
`PMF`: for any `p : PMF α`, there exists `C ≥ 0` depending only on `p` such that for every sample
size `n ≥ 1` and i.i.d. sample `Z : Fin n → Ω → α` from `p`,
`|E[H(p̂_n)] - (H(p) - (|supp(p)| - 1) / (2n))| ≤ C / n^2`. -/
theorem exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (p : PMF α) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (Z : Fin n → Ω → α),
      iIndepFun Z P → (∀ k, HasLaw (Z k) p.toMeasure P) →
      |∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ Z k ω) ∂P -
          (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 := by
  classical
  let suppFin : Finset α := Finset.univ.filter (fun a ↦ a ∈ p.support)
  have hsupp_card : p.support.ncard = suppFin.card := by
    rw [← Set.ncard_coe_finset suppFin]
    congr 1; ext a; simp [suppFin]
  have hterm : ∀ a : α, ∃ C_a ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (Z : Fin n → Ω → α),
      iIndepFun Z P → (∀ k, HasLaw (Z k) p.toMeasure P) →
      |∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P -
          (Real.negMulLog (p a).toReal -
            (if a ∈ p.support then (1 - (p a).toReal) / (2 * (n : ℝ)) else 0))| ≤
        C_a / (n : ℝ) ^ 2 := fun a ↦ by
    by_cases ha : a ∈ p.support
    · obtain ⟨C_a, hC_nn, hC⟩ := term_bias_bound_of_mem_support (P := P) ha
      exact ⟨C_a, hC_nn, fun n _ Z hi hZ ↦ by simpa only [ha, ↓reduceIte] using hC n Z hi hZ⟩
    · have hpa0 : (p a).toReal = 0 := by simp [(p.apply_eq_zero_iff a).2 ha]
      exact ⟨0, le_rfl, fun n _ Z _ hZ ↦ by
        simp only [ha, ↓reduceIte, hpa0, Real.negMulLog_zero, sub_zero, zero_div]
        rw [integral_negMulLog_empiricalDist_of_not_mem_support ha hZ, abs_zero]⟩
  choose C_a hC_nn hC using hterm
  refine ⟨∑ a : α, C_a a, Finset.sum_nonneg fun a _ ↦ hC_nn a, fun n _ Z hindep hZ ↦ ?_⟩
  have hint_a (a : α) :
      Integrable (fun ω ↦ Real.negMulLog (empiricalPMF (fun k ↦ Z k ω) a).toReal) P :=
    integrable_negMulLog_empiricalPMF_apply (fun k ↦ (hZ k).aemeasurable) a
  have hint_sum_eq :
      ∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ Z k ω) ∂P =
        ∑ a : α, ∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P := by
    simp only [pmfShannonEntropyReal_def]
    rw [integral_finsetSum Finset.univ fun a _ ↦ hint_a a]
    exact Finset.sum_congr rfl fun a _ ↦ integral_congr_ae <| ae_of_all _ fun ω ↦ by
      dsimp only
      rw [toReal_empiricalPMF_apply]
  have hsum_bias :
      (∑ a : α, if a ∈ p.support then (1 - (p a).toReal) / (2 * (n : ℝ)) else 0) =
        ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)) := by
    rw [← Finset.sum_filter, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hsum_supp : ∑ a ∈ suppFin, (p a).toReal = 1 := by
      have hsum := p.tsum_coe
      rw [tsum_fintype] at hsum
      have hfull : ∑ a : α, (p a).toReal = 1 := by
        have hts := ENNReal.toReal_sum (s := (Finset.univ : Finset α)) (fun a _ ↦ p.apply_ne_top a)
        rw [hsum, ENNReal.toReal_one] at hts
        exact hts.symm
      rw [← hfull]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ ha ↦ ?_
      simp only [suppFin, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp [(p.apply_eq_zero_iff a).2 ha]
    have hsupp_eq : (suppFin.card : ℝ) -
        ∑ a ∈ Finset.univ.filter (fun a ↦ a ∈ p.support), (p a).toReal =
        (p.support.ncard : ℝ) - 1 := by
      rw [← hsupp_card]
      exact congrArg ((p.support.ncard : ℝ) - ·) hsum_supp
    rw [hsupp_eq]
  have hdiff_eq :
      ∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ Z k ω) ∂P -
          (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ))) =
        ∑ a : α, (∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P -
          (Real.negMulLog (p a).toReal -
            (if a ∈ p.support then (1 - (p a).toReal) / (2 * (n : ℝ)) else 0))) := by
    rw [hint_sum_eq, pmfShannonEntropyReal_def, ← hsum_bias]
    simp_rw [Finset.sum_sub_distrib]
  rw [hdiff_eq]
  calc
    |∑ a : α, (∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P -
          (Real.negMulLog (p a).toReal -
            (if a ∈ p.support then (1 - (p a).toReal) / (2 * (n : ℝ)) else 0)))|
        ≤ ∑ a : α, |∫ ω, Real.negMulLog (empiricalDist (fun k ↦ Z k ω) a) ∂P -
            (Real.negMulLog (p a).toReal -
              (if a ∈ p.support then (1 - (p a).toReal) / (2 * (n : ℝ)) else 0))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : α, C_a a / (n : ℝ) ^ 2 := Finset.sum_le_sum fun a _ ↦ hC a n Z hindep hZ
    _ = (∑ a : α, C_a a) / (n : ℝ) ^ 2 := (Finset.sum_div _ _ _).symm

/-- Full-support specialization of
`InformationTheory.exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub`: when
`∀ a, 0 < p a`, `|E[H(p̂_n)] - (H(p) - (|α| - 1) / (2n))| ≤ C / n^2` for all `n ≥ 1`. -/
theorem exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub_of_pos (p : PMF α)
    (hp : ∀ a : α, 0 < p a) :
    ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) [NeZero n] (Z : Fin n → Ω → α),
      iIndepFun Z P → (∀ k, HasLaw (Z k) p.toMeasure P) →
      |∫ ω, pmfShannonEntropyReal (empiricalPMF fun k ↦ Z k ω) ∂P -
          (pmfShannonEntropyReal p - ((Fintype.card α : ℝ) - 1) / (2 * (n : ℝ)))| ≤
        C / (n : ℝ) ^ 2 := by
  have hsupp : p.support = Set.univ := by
    ext a; simp [PMF.mem_support_iff, (hp a).ne']
  have hncard : p.support.ncard = Fintype.card α := by
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]
  simpa only [hncard] using exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (P := P) p

/-- **Asymptotic $O(n^{-2})$ Miller–Madow bias formula**: for an i.i.d. sequence `Z : ℕ → Ω → α`
with law `p`, `E[H(p̂_n)] - H(p) + (|supp(p)| - 1) / (2n) = O(n⁻²)` as `n → ∞`. -/
theorem isBigO_integral_pmfShannonEntropyReal_empiricalPMF_sub (p : PMF α) {Z : ℕ → Ω → α}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    (fun n : ℕ ↦ (if hn : n = 0 then 0 else
        let _ : NeZero n := ⟨hn⟩
        ∫ ω, pmfShannonEntropyReal (empiricalPMF fun k : Fin n ↦ Z k ω) ∂P -
          (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ))))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨C, _, hC⟩ := exists_bound_integral_pmfShannonEntropyReal_empiricalPMF_sub (P := P) p
  refine Asymptotics.isBigO_of_le' atTop (c := C) ?_
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · let _ : NeZero n := ⟨hn⟩
    simp only [hn, ↓reduceDIte, Real.norm_eq_abs]
    have hpre : iIndepFun (fun k : Fin n ↦ Z k.val) P := hindep.precomp Fin.val_injective
    have hbound := hC n (fun k : Fin n ↦ Z k.val) hpre (fun k ↦ hZ k.val)
    rw [abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) ^ 2)⁻¹)]
    calc
      |∫ ω, pmfShannonEntropyReal (empiricalPMF fun k : Fin n ↦ Z k.val ω) ∂P -
          (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ)))|
          ≤ C / (n : ℝ) ^ 2 := hbound
      _ = C * ((n : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _

/-- **Asymptotic $o(1/n)$ Miller–Madow bias formula**: for an i.i.d. sequence `Z : ℕ → Ω → α`
with law `p`, `E[H(p̂_n)] - H(p) + (|supp(p)| - 1) / (2n) = o(1/n)` as `n → ∞`. -/
theorem isLittleO_integral_pmfShannonEntropyReal_empiricalPMF_sub (p : PMF α) {Z : ℕ → Ω → α}
    (hindep : iIndepFun Z P) (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    (fun n : ℕ ↦ (if hn : n = 0 then 0 else
        let _ : NeZero n := ⟨hn⟩
        ∫ ω, pmfShannonEntropyReal (empiricalPMF fun k : Fin n ↦ Z k ω) ∂P -
          (pmfShannonEntropyReal p - ((p.support.ncard : ℝ) - 1) / (2 * (n : ℝ))))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  have hO := isBigO_integral_pmfShannonEntropyReal_empiricalPMF_sub p hindep hZ
  have ho : (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) =o[atTop] fun n : ℕ ↦ (n : ℝ)⁻¹ := by
    have h_inv_o : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] fun _ : ℕ ↦ (1 : ℝ) :=
      (Asymptotics.isLittleO_iff_tendsto (fun _ h ↦ absurd h one_ne_zero)).mpr
        (by simpa [Function.comp_def] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    have hmul := h_inv_o.mul_isBigO (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop)
    refine hmul.congr' (Eventually.of_forall fun n ↦ by ring) (Eventually.of_forall fun n ↦ by ring)
  exact hO.trans_isLittleO ho

/-- Full-support $O(n^{-2})$ Miller–Madow bias formula (`Miller1955`, `Basharin1959`,
`Harris1975`). -/
theorem isBigO_integral_pmfShannonEntropyReal_empiricalPMF_sub_of_pos (p : PMF α)
    (hp : ∀ a : α, 0 < p a) {Z : ℕ → Ω → α} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    (fun n : ℕ ↦ (if hn : n = 0 then 0 else
        let _ : NeZero n := ⟨hn⟩
        ∫ ω, pmfShannonEntropyReal (empiricalPMF fun k : Fin n ↦ Z k ω) ∂P -
          (pmfShannonEntropyReal p - ((Fintype.card α : ℝ) - 1) / (2 * (n : ℝ))))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  have hsupp : p.support = Set.univ := by ext a; simp [PMF.mem_support_iff, (hp a).ne']
  have hncard : p.support.ncard = Fintype.card α := by
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]
  simpa only [hncard] using isBigO_integral_pmfShannonEntropyReal_empiricalPMF_sub p hindep hZ

/-- Full-support $o(1/n)$ Miller–Madow bias formula (`Miller1955`, `Basharin1959`,
`Harris1975`). -/
theorem isLittleO_integral_pmfShannonEntropyReal_empiricalPMF_sub_of_pos (p : PMF α)
    (hp : ∀ a : α, 0 < p a) {Z : ℕ → Ω → α} (hindep : iIndepFun Z P)
    (hZ : ∀ k, HasLaw (Z k) p.toMeasure P) :
    (fun n : ℕ ↦ (if hn : n = 0 then 0 else
        let _ : NeZero n := ⟨hn⟩
        ∫ ω, pmfShannonEntropyReal (empiricalPMF fun k : Fin n ↦ Z k ω) ∂P -
          (pmfShannonEntropyReal p - ((Fintype.card α : ℝ) - 1) / (2 * (n : ℝ))))) =o[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  have hsupp : p.support = Set.univ := by ext a; simp [PMF.mem_support_iff, (hp a).ne']
  have hncard : p.support.ncard = Fintype.card α := by
    rw [hsupp, Set.ncard_univ, Nat.card_eq_fintype_card]
  simpa only [hncard] using isLittleO_integral_pmfShannonEntropyReal_empiricalPMF_sub p hindep hZ

end MillerMadowBias

end InformationTheory
end
