/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Function

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Generalized Kolmogorov, Hölder, and Lehmer Means

This module develops the real-analytic theory of **Kolmogorov generalized `f`-means**,
**weighted Hölder (power) means**, **weighted Lehmer means**, and their associated
**value-selection `v`-weights** on finite datasets.

## Main definitions

* `PaperLib.Real.kolmogorovMean`: Kolmogorov's quasi-arithmetic `f`-mean via
  `Function.invFunOn f (Set.Ici 0)`.
* `PaperLib.Real.holderMean`: weighted Hölder power mean of order `α ∈ ℝ`.
* `PaperLib.Real.lehmerMean`: weighted Lehmer mean
  `(∑ i ∈ s, w i * x i ^ α) / (∑ i ∈ s, w i * x i ^ (α - 1))`.
* `PaperLib.Real.lehmerWeight`, `PaperLib.Real.holderWeight`: value-selection `v`-weights.

## Main results

* `PaperLib.Real.kolmogorovMean_eq_of_eq`, `PaperLib.Real.kolmogorovMean_const`,
  `PaperLib.Real.inf'_le_kolmogorovMean`, `PaperLib.Real.kolmogorovMean_le_sup'`:
  uniqueness, idempotence on constants, and internality bounds via the intermediate value theorem.
* `PaperLib.Real.holderMean_zero`, `PaperLib.Real.holderMean_apply_of_ne_zero`,
  `PaperLib.Real.holderMean_one`, `PaperLib.Real.holderMean_neg_one`,
  `PaperLib.Real.holderMean_const`, `PaperLib.Real.holderMean_pos`,
  `PaperLib.Real.holderMean_rpow_eq`, `PaperLib.Real.inf'_le_holderMean`,
  `PaperLib.Real.holderMean_le_sup'`, `PaperLib.Real.holderMean_eq_kolmogorovMean`:
  classical arithmetic (`α = 1`), geometric (`α = 0`), and harmonic (`α = -1`) specializations,
  power-sum identity, positivity, internality, and identification with
  `PaperLib.Real.kolmogorovMean` for unweighted positive orders.
* `PaperLib.Real.lehmerMean_one`, `PaperLib.Real.lehmerMean_zero`,
  `PaperLib.Real.lehmerMean_half_pair`, `PaperLib.Real.lehmerMean_const`,
  `PaperLib.Real.lehmerMean_pos`, `PaperLib.Real.inf'_le_lehmerMean`,
  `PaperLib.Real.lehmerMean_le_sup'`, `PaperLib.Real.lehmerMean_eq_holderMean_div`:
  arithmetic, harmonic, and binary geometric midpoint specializations, internality bounds, and the
  bridge identity `lehmerMean s w x α = holderMean s w x α ^ α / holderMean s w x (α - 1) ^ (α -
  1)`.
* `PaperLib.Real.sum_lehmerWeight_eq_one`, `PaperLib.Real.sum_lehmerWeight_mul_eq_lehmerMean`,
  `PaperLib.Real.sum_holderWeight_eq_holderMean_rpow`,
  `PaperLib.Real.sum_holderWeight_mul_rpow_eq_holderMean`,
  `PaperLib.Real.strictMono_lehmerWeight_one`, `PaperLib.Real.strictAnti_lehmerWeight_zero`,
  `PaperLib.Real.strictAnti_holderWeight_of_lt_one`,
  `PaperLib.Real.strictMono_holderWeight_of_one_lt`:
  summation identities, binary Lehmer weight monotonicity, and threshold monotonicity of Hölder
  weights around `1`.
* `PaperLib.Real.holderMean_mono`, `PaperLib.Real.lehmerMean_mono`,
  `PaperLib.Real.lehmerMean_le_holderMean_of_le_one`,
  `PaperLib.Real.holderMean_le_lehmerMean_of_one_le`,
  `PaperLib.Real.lehmerMean_le_holderMean_one`, `PaperLib.Real.holderMean_one_le_lehmerMean`:
  monotonicity in `α` for both families and sharp comparisons across `α = 1`.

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

open Finset Function Set

namespace PaperLib.Real

/-! ### 1. Kolmogorov Generalized `f`-Mean -/

section KolmogorovMean

/-- The Kolmogorov generalized `f`-mean of `x : ι → ℝ` on `s : Finset ι` with respect to
`f : ℝ → ℝ` on `[0, ∞)`. -/
noncomputable def kolmogorovMean {ι : Type*} (s : Finset ι) (f : ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  Function.invFunOn f (Set.Ici 0) ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i))

/-- Definitional expansion of `PaperLib.Real.kolmogorovMean`. -/
theorem kolmogorovMean_def {ι : Type*} (s : Finset ι) (f : ℝ → ℝ) :
    kolmogorovMean s f = fun x ↦
      Function.invFunOn f (Set.Ici 0) ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i)) := by rfl

/-- Pointwise evaluation formula for `PaperLib.Real.kolmogorovMean`. -/
@[grind =]
theorem kolmogorovMean_apply {ι : Type*} (s : Finset ι) (f : ℝ → ℝ) (x : ι → ℝ) :
    kolmogorovMean s f x =
      Function.invFunOn f (Set.Ici 0) ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i)) := by rfl

/-- If `f` is strictly monotone on `[0, ∞)` and `y ≥ 0` satisfies
`f y = (s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i)`, then `PaperLib.Real.kolmogorovMean s f x = y`. -/
theorem kolmogorovMean_eq_of_eq {ι : Type*} {s : Finset ι} {f : ℝ → ℝ} {x : ι → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ici 0)) {y : ℝ} (hy₀ : 0 ≤ y)
    (hy : f y = (s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i)) :
    kolmogorovMean s f x = y := by
  let b : ℝ := (s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i)
  have hb : ∃ a ∈ Set.Ici (0 : ℝ), f a = b := ⟨y, hy₀, hy⟩
  have hmem : Function.invFunOn f (Set.Ici 0) b ∈ Set.Ici 0 := Function.invFunOn_mem hb
  have heq : f (Function.invFunOn f (Set.Ici 0) b) = f y :=
    (Function.invFunOn_eq hb).trans hy.symm
  exact hf_mono.injOn hmem hy₀ heq

/-- On a nonempty finite set `s`, `PaperLib.Real.kolmogorovMean` of a constant function `c ≥ 0`
equals `c` whenever `f` is strictly monotone on `[0, ∞)`. -/
theorem kolmogorovMean_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ici 0)) {x : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ i ∈ s, x i = c) :
    kolmogorovMean s f x = c := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hsum : ∑ i ∈ s, f (x i) = (s.card : ℝ) * f c := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [hx i hi]), Finset.sum_const, nsmul_eq_mul]
  apply kolmogorovMean_eq_of_eq hf_mono hc
  rw [hsum, inv_mul_cancel_left₀ hcard]

private lemma exists_mem_Icc_kolmogorovMean_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ℝ → ℝ} (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∃ y ∈ Set.Icc (s.inf' hs x) (s.sup' hs x), kolmogorovMean s f x = y := by
  set m := s.inf' hs x
  set M := s.sup' hs x
  obtain ⟨i₀, hi₀, him⟩ := Finset.exists_mem_eq_inf' hs x
  have hm₀ : 0 ≤ m := by change 0 ≤ s.inf' hs x; rw [him]; exact hx i₀ hi₀
  have hmM : m ≤ M := by change s.inf' hs x ≤ s.sup' hs x; rw [him]; exact Finset.le_sup' x hi₀
  have hsub : Set.Icc m M ⊆ Set.Ici 0 := fun z hz ↦ le_trans hm₀ hz.1
  have hM₀ : 0 ≤ M := le_trans hm₀ hmM
  have hle : ∀ i ∈ s, f m ≤ f (x i) := fun i hi ↦
    hf_mono.monotoneOn hm₀ (hx i hi) (Finset.inf'_le x hi)
  have hge : ∀ i ∈ s, f (x i) ≤ f M := fun i hi ↦
    hf_mono.monotoneOn (hx i hi) hM₀ (Finset.le_sup' x hi)
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := hcard_pos.ne'
  have hsum_le : f m ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i) := by
    have h1 : (s.card : ℝ) * f m ≤ ∑ i ∈ s, f (x i) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hle
    calc
      f m = (s.card : ℝ)⁻¹ * ((s.card : ℝ) * f m) := (inv_mul_cancel_left₀ hcard_ne _).symm
      _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcard_pos.le)
  have hsum_ge : (s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i) ≤ f M := by
    have h1 : ∑ i ∈ s, f (x i) ≤ (s.card : ℝ) * f M := by
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hge
    calc
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, f (x i)
        ≤ (s.card : ℝ)⁻¹ * ((s.card : ℝ) * f M) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcard_pos.le)
      _ = f M := inv_mul_cancel_left₀ hcard_ne _
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    intermediate_value_Icc hmM (hf_cont.mono hsub) ⟨hsum_le, hsum_ge⟩
  exact ⟨y, hy_mem, kolmogorovMean_eq_of_eq hf_mono (le_trans hm₀ hy_mem.1) hy_eq⟩

/-- Lower internality bound: `s.inf' hs x ≤ PaperLib.Real.kolmogorovMean s f x` for nonnegative data
`x` when `f` is continuous and strictly monotone on `[0, ∞)`. -/
theorem inf'_le_kolmogorovMean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    s.inf' hs x ≤ kolmogorovMean s f x := by
  obtain ⟨y, hy, rfl⟩ := exists_mem_Icc_kolmogorovMean_eq hs hf_mono hf_cont hx
  exact hy.1

/-- Upper internality bound: `PaperLib.Real.kolmogorovMean s f x ≤ s.sup' hs x` for nonnegative data
`x` when `f` is continuous and strictly monotone on `[0, ∞)`. -/
theorem kolmogorovMean_le_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f : ℝ → ℝ}
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0))
    {x : ι → ℝ} (hx : ∀ i ∈ s, 0 ≤ x i) :
    kolmogorovMean s f x ≤ s.sup' hs x := by
  obtain ⟨y, hy, rfl⟩ := exists_mem_Icc_kolmogorovMean_eq hs hf_mono hf_cont hx
  exact hy.2

end KolmogorovMean

/-! ### 2. Weighted Hölder (Power) Mean -/

section HolderMean

/-- The weighted Hölder (power) mean of `x : ι → ℝ` on `s : Finset ι` with weights `w : ι → ℝ`
and order `α : ℝ`. -/
noncomputable def holderMean {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) : ℝ :=
  if α = 0 then
    Real.exp ((∑ i ∈ s, w i * Real.log (x i)) / ∑ i ∈ s, w i)
  else
    ((∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i) ^ (1 / α)

/-- Definitional expansion of `PaperLib.Real.holderMean`. -/
theorem holderMean_def {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) :
    holderMean s w x α =
      if α = 0 then
        Real.exp ((∑ i ∈ s, w i * Real.log (x i)) / ∑ i ∈ s, w i)
      else
        ((∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i) ^ (1 / α) := by rfl

/-- At order `α = 0`, `PaperLib.Real.holderMean` reduces to the weighted geometric mean. -/
@[simp, grind =]
theorem holderMean_zero {ι : Type*} (s : Finset ι) (w x : ι → ℝ) :
    holderMean s w x 0 =
      Real.exp ((∑ i ∈ s, w i * Real.log (x i)) / ∑ i ∈ s, w i) := by
  rw [holderMean_def]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

/-- For nonzero order `α ≠ 0`, `PaperLib.Real.holderMean` evaluates to the `1 / α`-th power of the
weighted `α`-th moment. -/
@[grind =]
theorem holderMean_apply_of_ne_zero {ι : Type*} (s : Finset ι) (w x : ι → ℝ) {α : ℝ}
    (hα : α ≠ 0) :
    holderMean s w x α =
      ((∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i) ^ (1 / α) := by
  rw [holderMean_def]
  split_ifs with h
  · exact (hα h).elim
  · rfl

/-- At order `α = 1`, `PaperLib.Real.holderMean` reduces to the weighted arithmetic mean. -/
@[simp, grind =]
theorem holderMean_one {ι : Type*} (s : Finset ι) (w x : ι → ℝ) :
    holderMean s w x 1 = (∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i := by
  rw [holderMean_apply_of_ne_zero s w x one_ne_zero]
  simp

/-- At order `α = -1` for positive data `x`, `PaperLib.Real.holderMean` reduces to the weighted
harmonic mean. -/
theorem holderMean_neg_one {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) :
    holderMean s w x (-1) = (∑ i ∈ s, w i) / ∑ i ∈ s, w i / x i := by
  rw [holderMean_apply_of_ne_zero s w x (by norm_num)]
  have hsum : ∑ i ∈ s, w i * x i ^ (-1 : ℝ) = ∑ i ∈ s, w i / x i := by
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Real.rpow_neg (hx i hi).le 1, Real.rpow_one, div_eq_mul_inv]
  have hexp : (1 : ℝ) / (-1 : ℝ) = -1 := by norm_num
  rw [hsum, hexp, Real.rpow_neg_one, inv_div]

/-- Raising `PaperLib.Real.holderMean s w x α` to `α` recovers the weighted `α`-th moment when `α ≠
0` and the weighted `α`-th moment is nonnegative. -/
theorem holderMean_rpow_eq {ι : Type*} (s : Finset ι) (w x : ι → ℝ) {α : ℝ} (hα : α ≠ 0)
    (h_nonneg : 0 ≤ (∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i) :
    holderMean s w x α ^ α = (∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i := by
  rw [holderMean_apply_of_ne_zero s w x hα, ← Real.rpow_mul h_nonneg,
    one_div_mul_cancel hα, Real.rpow_one]

/-- Idempotence of `PaperLib.Real.holderMean`: on constant positive data `c > 0` with nonzero total
weight, `PaperLib.Real.holderMean s w x α = c`. -/
theorem holderMean_const {ι : Type*} {s : Finset ι} {w x : ι → ℝ} (α : ℝ) {c : ℝ}
    (hw : ∑ i ∈ s, w i ≠ 0) (hc : 0 < c) (hx : ∀ i ∈ s, x i = c) :
    holderMean s w x α = c := by
  by_cases hα : α = 0
  · subst hα
    have hsum : ∑ i ∈ s, w i * Real.log (x i) = (∑ i ∈ s, w i) * Real.log c := by
      rw [Finset.sum_congr rfl (fun i hi ↦ by rw [hx i hi]), ← Finset.sum_mul]
    rw [holderMean_zero, hsum, mul_div_cancel_left₀ _ hw, Real.exp_log hc]
  · have hsum : ∑ i ∈ s, w i * x i ^ α = (∑ i ∈ s, w i) * c ^ α := by
      rw [Finset.sum_congr rfl (fun i hi ↦ by rw [hx i hi]), ← Finset.sum_mul]
    rw [holderMean_apply_of_ne_zero s w x hα, hsum, mul_div_cancel_left₀ _ hw,
      ← Real.rpow_mul hc.le, mul_one_div_cancel hα, Real.rpow_one]

private lemma sum_mul_rpow_pos {ι : Type*} {s : Finset ι} {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) :
    0 < ∑ i ∈ s, w i * x i ^ α := by
  have hex : ∃ i₀ ∈ s, 0 < w i₀ := by
    by_contra! hle
    have hzero : ∑ i ∈ s, w i ≤ 0 := Finset.sum_nonpos (fun i hi ↦ hle i hi)
    linarith
  obtain ⟨i₀, hi₀, hwi₀⟩ := hex
  refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨i₀, hi₀, ?_⟩
  · exact mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi).le α)
  · exact mul_pos hwi₀ (Real.rpow_pos_of_pos (hx i₀ hi₀) α)

private lemma sum_eq_zero_of_weights_zero {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hwi : ∀ i ∈ s, w i = 0) (f : ι → ℝ) :
    ∑ i ∈ s, w i * f i = 0 :=
  Finset.sum_eq_zero (fun i hi ↦ by rw [hwi i hi, zero_mul])

/-- Strict positivity of `PaperLib.Real.holderMean` for positive data `x`, nonnegative weights `w`,
and strictly positive total weight. -/
theorem holderMean_pos {ι : Type*} {s : Finset ι} {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) :
    0 < holderMean s w x α := by
  by_cases hα : α = 0
  · subst hα
    rw [holderMean_zero]
    exact Real.exp_pos _
  · rw [holderMean_apply_of_ne_zero s w x hα]
    exact Real.rpow_pos_of_pos (div_pos (sum_mul_rpow_pos α hx hw hw_sum) hw_sum) _

/-- Lower internality bound: `s.inf' hs x ≤ PaperLib.Real.holderMean s w x α` for positive data `x`,
nonnegative weights `w`, and strictly positive total weight. -/
theorem inf'_le_holderMean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) :
    s.inf' hs x ≤ holderMean s w x α := by
  set m := s.inf' hs x
  obtain ⟨i₀, hi₀, him⟩ := Finset.exists_mem_eq_inf' hs x
  have hm_pos : 0 < m := by change 0 < s.inf' hs x; rw [him]; exact hx i₀ hi₀
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · rw [holderMean_apply_of_ne_zero s w x hα.ne]
    have hle : ∀ i ∈ s, w i * x i ^ α ≤ w i * m ^ α := fun i hi ↦
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hm_pos (Finset.inf'_le x hi) hα.le) (hw i hi)
    have hdiv : (∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i ≤ m ^ α := by
      rw [div_le_iff₀ hw_sum, mul_comm]
      simpa [← Finset.sum_mul] using Finset.sum_le_sum hle
    have hquot_pos : 0 < (∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i :=
      div_pos (sum_mul_rpow_pos α hx hw hw_sum) hw_sum
    have hinv_neg : 1 / α ≤ 0 := (one_div_neg.mpr hα).le
    calc
      m = (m ^ α) ^ (1 / α) := by
        rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hα.ne, Real.rpow_one]
      _ ≤ ((∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i) ^ (1 / α) :=
        Real.rpow_le_rpow_of_nonpos hquot_pos hdiv hinv_neg
  · rw [holderMean_zero]
    have hle : ∀ i ∈ s, w i * Real.log m ≤ w i * Real.log (x i) := fun i hi ↦
      mul_le_mul_of_nonneg_left
        ((Real.log_le_log_iff hm_pos (hx i hi)).mpr (Finset.inf'_le x hi)) (hw i hi)
    have hdiv : Real.log m ≤ (∑ i ∈ s, w i * Real.log (x i)) / ∑ i ∈ s, w i := by
      rw [le_div_iff₀ hw_sum, mul_comm]
      simpa [← Finset.sum_mul] using Finset.sum_le_sum hle
    calc
      m = Real.exp (Real.log m) := (Real.exp_log hm_pos).symm
      _ ≤ Real.exp ((∑ i ∈ s, w i * Real.log (x i)) / ∑ i ∈ s, w i) :=
        Real.exp_le_exp.mpr hdiv
  · rw [holderMean_apply_of_ne_zero s w x hα.ne']
    have hle : ∀ i ∈ s, w i * m ^ α ≤ w i * x i ^ α := fun i hi ↦
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hm_pos.le (Finset.inf'_le x hi) hα.le) (hw i hi)
    have hdiv : m ^ α ≤ (∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i := by
      rw [le_div_iff₀ hw_sum, mul_comm]
      simpa [← Finset.sum_mul] using Finset.sum_le_sum hle
    have hinv_pos : 0 ≤ 1 / α := (one_div_pos.mpr hα).le
    calc
      m = (m ^ α) ^ (1 / α) := by
        rw [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one]
      _ ≤ ((∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i) ^ (1 / α) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hm_pos.le α) hdiv hinv_pos

/-- Upper internality bound: `PaperLib.Real.holderMean s w x α ≤ s.sup' hs x` for positive data `x`,
nonnegative weights `w`, and strictly positive total weight. -/
theorem holderMean_le_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) :
    holderMean s w x α ≤ s.sup' hs x := by
  set M := s.sup' hs x
  obtain ⟨i₀, hi₀, hiM⟩ := Finset.exists_mem_eq_sup' hs x
  have hM_pos : 0 < M := by change 0 < s.sup' hs x; rw [hiM]; exact hx i₀ hi₀
  rcases lt_trichotomy α 0 with hα | rfl | hα
  · rw [holderMean_apply_of_ne_zero s w x hα.ne]
    have hle : ∀ i ∈ s, w i * M ^ α ≤ w i * x i ^ α := fun i hi ↦
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (hx i hi) (Finset.le_sup' x hi) hα.le) (hw i hi)
    have hdiv : M ^ α ≤ (∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i := by
      rw [le_div_iff₀ hw_sum, mul_comm]
      simpa [← Finset.sum_mul] using Finset.sum_le_sum hle
    have hinv_neg : 1 / α ≤ 0 := (one_div_neg.mpr hα).le
    calc
      ((∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i) ^ (1 / α)
        ≤ (M ^ α) ^ (1 / α) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hM_pos α) hdiv hinv_neg
      _ = M := by
        rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hα.ne, Real.rpow_one]
  · rw [holderMean_zero]
    have hle : ∀ i ∈ s, w i * Real.log (x i) ≤ w i * Real.log M := fun i hi ↦
      mul_le_mul_of_nonneg_left
        ((Real.log_le_log_iff (hx i hi) hM_pos).mpr (Finset.le_sup' x hi)) (hw i hi)
    have hdiv : (∑ i ∈ s, w i * Real.log (x i)) / ∑ i ∈ s, w i ≤ Real.log M := by
      rw [div_le_iff₀ hw_sum, mul_comm]
      simpa [← Finset.sum_mul] using Finset.sum_le_sum hle
    calc
      Real.exp ((∑ i ∈ s, w i * Real.log (x i)) / ∑ i ∈ s, w i)
        ≤ Real.exp (Real.log M) := Real.exp_le_exp.mpr hdiv
      _ = M := Real.exp_log hM_pos
  · rw [holderMean_apply_of_ne_zero s w x hα.ne']
    have hle : ∀ i ∈ s, w i * x i ^ α ≤ w i * M ^ α := fun i hi ↦
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hx i hi).le (Finset.le_sup' x hi) hα.le) (hw i hi)
    have hdiv : (∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i ≤ M ^ α := by
      rw [div_le_iff₀ hw_sum, mul_comm]
      simpa [← Finset.sum_mul] using Finset.sum_le_sum hle
    have hquot_nonneg : 0 ≤ (∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i :=
      div_nonneg (Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi).le α)) hw_sum.le
    have hinv_pos : 0 ≤ 1 / α := (one_div_pos.mpr hα).le
    calc
      ((∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i) ^ (1 / α)
        ≤ (M ^ α) ^ (1 / α) := Real.rpow_le_rpow hquot_nonneg hdiv hinv_pos
      _ = M := by
        rw [← Real.rpow_mul hM_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one]

/-- Identification of the unweighted positive-order Hölder mean with the Kolmogorov power mean
for `f t = t ^ α`. -/
theorem holderMean_eq_kolmogorovMean {ι : Type*} (s : Finset ι) (x : ι → ℝ) {α : ℝ}
    (hα : 0 < α) (hx : ∀ i ∈ s, 0 ≤ x i) :
    holderMean s (fun _ ↦ 1) x α = kolmogorovMean s (fun t ↦ t ^ α) x := by
  have hf_mono : StrictMonoOn (fun t : ℝ ↦ t ^ α) (Set.Ici 0) :=
    fun a ha b _ hab ↦ Real.rpow_lt_rpow ha hab hα
  have hsum_nonneg : 0 ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, x i ^ α :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i hi ↦ Real.rpow_nonneg (hx i hi) α)
  have hrew : ((∑ i ∈ s, (1 : ℝ) * x i ^ α) / ∑ i ∈ s, (1 : ℝ)) =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, x i ^ α := by
    simp [div_eq_inv_mul]
  rw [holderMean_apply_of_ne_zero s (fun _ ↦ 1) x hα.ne', hrew]
  set y : ℝ := ((s.card : ℝ)⁻¹ * ∑ i ∈ s, x i ^ α) ^ (1 / α)
  have hy₀ : 0 ≤ y := Real.rpow_nonneg hsum_nonneg (1 / α)
  have hy_eq : y ^ α = (s.card : ℝ)⁻¹ * ∑ i ∈ s, x i ^ α := by
    rw [← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hα.ne', Real.rpow_one]
  exact (kolmogorovMean_eq_of_eq hf_mono hy₀ hy_eq).symm

end HolderMean

/-! ### 3. Weighted Lehmer Mean and the Hölder Bridge Identity -/

section LehmerMean

/-- The weighted Lehmer mean of `x : ι → ℝ` on `s : Finset ι` with weights `w : ι → ℝ` and
order `α : ℝ`. -/
noncomputable def lehmerMean {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) : ℝ :=
  (∑ i ∈ s, w i * x i ^ α) / (∑ i ∈ s, w i * x i ^ (α - 1))

/-- Definitional expansion of `PaperLib.Real.lehmerMean`. -/
theorem lehmerMean_def {ι : Type*} (s : Finset ι) (w x : ι → ℝ) :
    lehmerMean s w x = fun α ↦
      (∑ i ∈ s, w i * x i ^ α) / (∑ i ∈ s, w i * x i ^ (α - 1)) := by rfl

/-- Pointwise evaluation formula for `PaperLib.Real.lehmerMean`. -/
@[grind =]
theorem lehmerMean_apply {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) :
    lehmerMean s w x α =
      (∑ i ∈ s, w i * x i ^ α) / (∑ i ∈ s, w i * x i ^ (α - 1)) := by rfl

/-- At order `α = 1`, `PaperLib.Real.lehmerMean` equals the weighted arithmetic mean
`PaperLib.Real.holderMean s w x 1`. -/
@[simp, grind =]
theorem lehmerMean_one {ι : Type*} (s : Finset ι) (w x : ι → ℝ) :
    lehmerMean s w x 1 = holderMean s w x 1 := by
  rw [lehmerMean_apply, holderMean_one]
  simp

/-- At order `α = 0` for positive data `x`, `PaperLib.Real.lehmerMean` equals the weighted harmonic
mean `PaperLib.Real.holderMean s w x (-1)`. -/
theorem lehmerMean_zero {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) :
    lehmerMean s w x 0 = holderMean s w x (-1) := by
  rw [lehmerMean_apply, holderMean_neg_one s w x hx]
  simp [div_eq_mul_inv, Real.rpow_neg_one]

/-- On `Fin 2` with equal positive weights and positive entries, `PaperLib.Real.lehmerMean` at `α =
1 / 2` equals `√(x 0 * x 1)` and `PaperLib.Real.holderMean` at `α = 0`. -/
theorem lehmerMean_half_pair (w x : Fin 2 → ℝ) (hw₀ : 0 < w 0) (hw₁ : w 0 = w 1)
    (hx₀ : 0 < x 0) (hx₁ : 0 < x 1) :
    lehmerMean Finset.univ w x (1 / 2) = √(x 0 * x 1) ∧
      √(x 0 * x 1) = holderMean Finset.univ w x 0 := by
  have hs₀ : 0 < √(x 0) := Real.sqrt_pos.mpr hx₀
  have hs₁ : 0 < √(x 1) := Real.sqrt_pos.mpr hx₁
  have hhalf_sub : (1 : ℝ) / 2 - 1 = -(1 / 2) := by norm_num
  have hL : lehmerMean Finset.univ w x (1 / 2) = √(x 0 * x 1) := by
    rw [lehmerMean_apply, Fin.sum_univ_two, Fin.sum_univ_two, hhalf_sub,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.rpow_neg hx₀.le, Real.rpow_neg hx₁.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← hw₁, Real.sqrt_mul hx₀.le]
    field_simp [hw₀.ne', hs₀.ne', hs₁.ne']
    ring
  have hH : √(x 0 * x 1) = holderMean Finset.univ w x 0 := by
    rw [holderMean_zero, Fin.sum_univ_two, Fin.sum_univ_two, ← hw₁]
    have hlog : (w 0 * Real.log (x 0) + w 0 * Real.log (x 1)) / (w 0 + w 0) =
        Real.log √(x 0 * x 1) := by
      rw [Real.sqrt_eq_rpow, Real.log_rpow (mul_pos hx₀ hx₁), Real.log_mul hx₀.ne' hx₁.ne']
      field_simp [hw₀.ne']
      ring
    rw [hlog, Real.exp_log (Real.sqrt_pos.mpr (mul_pos hx₀ hx₁))]
  exact ⟨hL, hH⟩

/-- Idempotence of `PaperLib.Real.lehmerMean`: on constant positive data `c > 0` with nonzero total
weight, `PaperLib.Real.lehmerMean s w x α = c`. -/
theorem lehmerMean_const {ι : Type*} {s : Finset ι} {w x : ι → ℝ} (α : ℝ) {c : ℝ}
    (hw : ∑ i ∈ s, w i ≠ 0) (hc : 0 < c) (hx : ∀ i ∈ s, x i = c) :
    lehmerMean s w x α = c := by
  have hnum : ∑ i ∈ s, w i * x i ^ α = (∑ i ∈ s, w i) * c ^ α := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [hx i hi]), ← Finset.sum_mul]
  have hden : ∑ i ∈ s, w i * x i ^ (α - 1) = (∑ i ∈ s, w i) * c ^ (α - 1) := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [hx i hi]), ← Finset.sum_mul]
  rw [lehmerMean_apply, hnum, hden, mul_div_mul_left _ _ hw, ← Real.rpow_sub hc,
    sub_sub_cancel, Real.rpow_one]

/-- Strict positivity of `PaperLib.Real.lehmerMean` for positive data `x`, nonnegative weights `w`,
and strictly positive total weight. -/
theorem lehmerMean_pos {ι : Type*} {s : Finset ι} {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) :
    0 < lehmerMean s w x α := by
  rw [lehmerMean_apply]
  exact div_pos (sum_mul_rpow_pos α hx hw hw_sum) (sum_mul_rpow_pos (α - 1) hx hw hw_sum)

/-- Lower internality bound: `s.inf' hs x ≤ PaperLib.Real.lehmerMean s w x α` for positive data `x`,
nonnegative weights `w`, and strictly positive total weight. -/
theorem inf'_le_lehmerMean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) :
    s.inf' hs x ≤ lehmerMean s w x α := by
  set m := s.inf' hs x
  have hden_pos : 0 < ∑ i ∈ s, w i * x i ^ (α - 1) := sum_mul_rpow_pos (α - 1) hx hw hw_sum
  have hle : ∀ i ∈ s, m * (w i * x i ^ (α - 1)) ≤ w i * x i ^ α := by
    intro i hi
    have hcoeff : 0 ≤ w i * x i ^ (α - 1) :=
      mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi).le (α - 1))
    calc
      m * (w i * x i ^ (α - 1)) ≤ x i * (w i * x i ^ (α - 1)) :=
        mul_le_mul_of_nonneg_right (Finset.inf'_le x hi) hcoeff
      _ = w i * (x i ^ (α - 1) * x i) := by ring
      _ = w i * x i ^ α := by rw [← Real.rpow_add_one (hx i hi).ne' (α - 1), sub_add_cancel]
  rw [lehmerMean_apply, le_div_iff₀ hden_pos, Finset.mul_sum]
  exact Finset.sum_le_sum hle

/-- Upper internality bound: `PaperLib.Real.lehmerMean s w x α ≤ s.sup' hs x` for positive data `x`,
nonnegative weights `w`, and strictly positive total weight. -/
theorem lehmerMean_le_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) :
    lehmerMean s w x α ≤ s.sup' hs x := by
  set M := s.sup' hs x
  have hden_pos : 0 < ∑ i ∈ s, w i * x i ^ (α - 1) := sum_mul_rpow_pos (α - 1) hx hw hw_sum
  have hle : ∀ i ∈ s, w i * x i ^ α ≤ M * (w i * x i ^ (α - 1)) := by
    intro i hi
    have hcoeff : 0 ≤ w i * x i ^ (α - 1) :=
      mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi).le (α - 1))
    calc
      w i * x i ^ α = w i * (x i ^ (α - 1) * x i) := by
        rw [← Real.rpow_add_one (hx i hi).ne' (α - 1), sub_add_cancel]
      _ = x i * (w i * x i ^ (α - 1)) := by ring
      _ ≤ M * (w i * x i ^ (α - 1)) :=
        mul_le_mul_of_nonneg_right (Finset.le_sup' x hi) hcoeff
  rw [lehmerMean_apply, div_le_iff₀ hden_pos, Finset.mul_sum]
  exact Finset.sum_le_sum hle

/-- Bridge identity between weighted Lehmer and Hölder means for `α ≠ 0` and `α ≠ 1`:
`lehmerMean s w x α = holderMean s w x α ^ α / holderMean s w x (α - 1) ^ (α - 1)`. -/
theorem lehmerMean_eq_holderMean_div {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {α : ℝ}
    (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (hw_sum : 0 < ∑ i ∈ s, w i)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    lehmerMean s w x α =
      holderMean s w x α ^ α / holderMean s w x (α - 1) ^ (α - 1) := by
  have hnum_nonneg : 0 ≤ (∑ i ∈ s, w i * x i ^ α) / ∑ i ∈ s, w i :=
    div_nonneg (sum_mul_rpow_pos α hx hw hw_sum).le hw_sum.le
  have hden_nonneg : 0 ≤ (∑ i ∈ s, w i * x i ^ (α - 1)) / ∑ i ∈ s, w i :=
    div_nonneg (sum_mul_rpow_pos (α - 1) hx hw hw_sum).le hw_sum.le
  rw [holderMean_rpow_eq s w x hα₀ hnum_nonneg,
    holderMean_rpow_eq s w x (sub_ne_zero.mpr hα₁) hden_nonneg,
    div_div_div_cancel_right₀ hw_sum.ne', lehmerMean_apply]

end LehmerMean

/-! ### 4. Value-Selection `v`-Weights -/

section Weights

/-- The normalized Lehmer value-selection weight
`(w i * x i ^ (α - 1)) / ∑ m ∈ s, w m * x m ^ (α - 1)`. -/
noncomputable def lehmerWeight {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) (i : ι) : ℝ :=
  (w i * x i ^ (α - 1)) / ∑ m ∈ s, w m * x m ^ (α - 1)

/-- Definitional expansion of `PaperLib.Real.lehmerWeight`. -/
theorem lehmerWeight_def {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) :
    lehmerWeight s w x α =
      fun i ↦ (w i * x i ^ (α - 1)) / ∑ m ∈ s, w m * x m ^ (α - 1) := by rfl

/-- Pointwise evaluation formula for `PaperLib.Real.lehmerWeight`. -/
@[grind =]
theorem lehmerWeight_apply {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) (i : ι) :
    lehmerWeight s w x α i =
      (w i * x i ^ (α - 1)) / ∑ m ∈ s, w m * x m ^ (α - 1) := by rfl

/-- The Hölder value-selection weight `(w i * x i ^ (α - 1)) / ∑ m ∈ s, w m`. -/
noncomputable def holderWeight {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) (i : ι) : ℝ :=
  (w i * x i ^ (α - 1)) / ∑ m ∈ s, w m

/-- Definitional expansion of `PaperLib.Real.holderWeight`. -/
theorem holderWeight_def {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) :
    holderWeight s w x α =
      fun i ↦ (w i * x i ^ (α - 1)) / ∑ m ∈ s, w m := by rfl

/-- Pointwise evaluation formula for `PaperLib.Real.holderWeight`. -/
@[grind =]
theorem holderWeight_apply {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (α : ℝ) (i : ι) :
    holderWeight s w x α i =
      (w i * x i ^ (α - 1)) / ∑ m ∈ s, w m := by rfl

/-- The Lehmer value-selection weights sum to `1` over `s`. -/
theorem sum_lehmerWeight_eq_one {ι : Type*} {s : Finset ι} {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) :
    ∑ i ∈ s, lehmerWeight s w x α i = 1 := by
  have hden_pos : 0 < ∑ m ∈ s, w m * x m ^ (α - 1) := sum_mul_rpow_pos (α - 1) hx hw hw_sum
  simp_rw [lehmerWeight_apply, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self hden_pos.ne'

/-- Barycentric representation: `PaperLib.Real.lehmerMean s w x α` equals the
`PaperLib.Real.lehmerWeight`-weighted average of `x`. -/
theorem sum_lehmerWeight_mul_eq_lehmerMean {ι : Type*} {s : Finset ι} {w x : ι → ℝ} (α : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) :
    ∑ i ∈ s, lehmerWeight s w x α i * x i = lehmerMean s w x α := by
  have hterm : ∀ i ∈ s,
      lehmerWeight s w x α i * x i =
        (w i * x i ^ α) * (∑ m ∈ s, w m * x m ^ (α - 1))⁻¹ := by
    intro i hi
    rw [lehmerWeight_apply, div_mul_eq_mul_div, mul_assoc,
      ← Real.rpow_add_one (hx i hi).ne' (α - 1), sub_add_cancel, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← div_eq_mul_inv, lehmerMean_apply]

/-- The sum of Hölder value-selection weights equals `PaperLib.Real.holderMean s w x (α - 1) ^ (α -
1)` for `α ≠ 1`. -/
theorem sum_holderWeight_eq_holderMean_rpow {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {α : ℝ}
    (hα : α ≠ 1) (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, holderWeight s w x α i = holderMean s w x (α - 1) ^ (α - 1) := by
  have hnonneg : 0 ≤ (∑ i ∈ s, w i * x i ^ (α - 1)) / ∑ m ∈ s, w m :=
    div_nonneg
      (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.rpow_nonneg (hx i hi).le (α - 1)))
      (Finset.sum_nonneg hw)
  simp_rw [holderWeight_apply, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  exact (holderMean_rpow_eq s w x (sub_ne_zero.mpr hα) hnonneg).symm

/-- For `α ≠ 0`, `(∑ i ∈ s, holderWeight s w x α i * x i) ^ (1 / α) = holderMean s w x α`. -/
theorem sum_holderWeight_mul_rpow_eq_holderMean {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    {α : ℝ} (hα : α ≠ 0) (hx : ∀ i ∈ s, 0 < x i) :
    (∑ i ∈ s, holderWeight s w x α i * x i) ^ (1 / α) = holderMean s w x α := by
  have hterm : ∀ i ∈ s,
      holderWeight s w x α i * x i = (w i * x i ^ α) * (∑ m ∈ s, w m)⁻¹ := by
    intro i hi
    rw [holderWeight_apply, div_mul_eq_mul_div, mul_assoc,
      ← Real.rpow_add_one (hx i hi).ne' (α - 1), sub_add_cancel, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← div_eq_mul_inv,
    holderMean_apply_of_ne_zero s w x hα]

/-- On `Fin 2` with `0 < x 0 < x 1` and positive weights, the Lehmer weight on index `1` is
strictly increasing in `α`. -/
theorem strictMono_lehmerWeight_one {w x : Fin 2 → ℝ} (hw₀ : 0 < w 0) (hw₁ : 0 < w 1)
    (hx₀ : 0 < x 0) (hx₀₁ : x 0 < x 1) :
    StrictMono (fun α ↦ lehmerWeight Finset.univ w x α 1) := by
  intro α β hαβ
  have hx₁ : 0 < x 1 := lt_trans hx₀ hx₀₁
  have hden_pos : ∀ γ : ℝ, 0 < w 0 * x 0 ^ (γ - 1) + w 1 * x 1 ^ (γ - 1) := fun γ ↦
    add_pos (mul_pos hw₀ (Real.rpow_pos_of_pos hx₀ _)) (mul_pos hw₁ (Real.rpow_pos_of_pos hx₁ _))
  simp only [lehmerWeight_apply, Fin.sum_univ_two]
  rw [div_lt_div_iff₀ (hden_pos α) (hden_pos β)]
  have hexp : x 0 ^ (β - α) < x 1 ^ (β - α) := Real.rpow_lt_rpow hx₀.le hx₀₁ (sub_pos.mpr hαβ)
  have hfac : 0 < w 0 * w 1 * x 0 ^ (α - 1) * x 1 ^ (α - 1) := by positivity
  have hdiff : 0 < (w 0 * w 1 * x 0 ^ (α - 1) * x 1 ^ (α - 1)) * (x 1 ^ (β - α) - x 0 ^ (β - α)) :=
    mul_pos hfac (sub_pos.mpr hexp)
  have hpow₀ : x 0 ^ (α - 1) * x 0 ^ (β - α) = x 0 ^ (β - 1) := by
    rw [← Real.rpow_add hx₀]
    ring_nf
  have hpow₁ : x 1 ^ (α - 1) * x 1 ^ (β - α) = x 1 ^ (β - 1) := by
    rw [← Real.rpow_add hx₁]
    ring_nf
  have hdiff_eq :
      w 1 * x 1 ^ (β - 1) * (w 0 * x 0 ^ (α - 1) + w 1 * x 1 ^ (α - 1)) -
        w 1 * x 1 ^ (α - 1) * (w 0 * x 0 ^ (β - 1) + w 1 * x 1 ^ (β - 1)) =
        (w 0 * w 1 * x 0 ^ (α - 1) * x 1 ^ (α - 1)) * (x 1 ^ (β - α) - x 0 ^ (β - α)) := by
    calc
      w 1 * x 1 ^ (β - 1) * (w 0 * x 0 ^ (α - 1) + w 1 * x 1 ^ (α - 1)) -
          w 1 * x 1 ^ (α - 1) * (w 0 * x 0 ^ (β - 1) + w 1 * x 1 ^ (β - 1))
        = w 0 * w 1 * (x 1 ^ (β - 1) * x 0 ^ (α - 1) - x 1 ^ (α - 1) * x 0 ^ (β - 1)) := by ring
      _ = w 0 * w 1 * ((x 1 ^ (α - 1) * x 1 ^ (β - α)) * x 0 ^ (α - 1) -
            x 1 ^ (α - 1) * (x 0 ^ (α - 1) * x 0 ^ (β - α))) := by rw [hpow₀, hpow₁]
      _ = (w 0 * w 1 * x 0 ^ (α - 1) * x 1 ^ (α - 1)) * (x 1 ^ (β - α) - x 0 ^ (β - α)) := by ring
  linarith [hdiff, hdiff_eq]

/-- On `Fin 2` with `0 < x 0 < x 1` and positive weights, the Lehmer weight on index `0` is
strictly decreasing in `α`. -/
theorem strictAnti_lehmerWeight_zero {w x : Fin 2 → ℝ} (hw₀ : 0 < w 0) (hw₁ : 0 < w 1)
    (hx₀ : 0 < x 0) (hx₀₁ : x 0 < x 1) :
    StrictAnti (fun α ↦ lehmerWeight Finset.univ w x α 0) := by
  intro α β hαβ
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < x i := by
    intro i _
    fin_cases i
    · exact hx₀
    · exact lt_trans hx₀ hx₀₁
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact hw₀.le
    · exact hw₁.le
  have hw_sum : 0 < ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i := by
    rw [Fin.sum_univ_two]
    exact add_pos hw₀ hw₁
  have hsumα := sum_lehmerWeight_eq_one α hx hw hw_sum
  have hsumβ := sum_lehmerWeight_eq_one β hx hw hw_sum
  rw [Fin.sum_univ_two] at hsumα hsumβ
  have hlt := strictMono_lehmerWeight_one hw₀ hw₁ hx₀ hx₀₁ hαβ
  linarith

/-- When `0 < x i < 1` and `0 < w i` (with all weights nonnegative), `holderWeight s w x · i` is
strictly decreasing in `α`. -/
theorem strictAnti_holderWeight_of_lt_one {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {i : ι}
    (hi : i ∈ s) (hwi : 0 < w i) (hw : ∀ m ∈ s, 0 ≤ w m) (hx₀ : 0 < x i) (hx₁ : x i < 1) :
    StrictAnti (fun α ↦ holderWeight s w x α i) := by
  intro α β hαβ
  have hw_sum : 0 < ∑ m ∈ s, w m :=
    lt_of_lt_of_le hwi (Finset.single_le_sum hw hi)
  simp only [holderWeight_apply]
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ hwi) hw_sum
  exact Real.rpow_lt_rpow_of_exponent_gt hx₀ hx₁ (sub_lt_sub_right hαβ 1)

/-- When `1 < x i` and `0 < w i` (with all weights nonnegative), `holderWeight s w x · i` is
strictly increasing in `α`. -/
theorem strictMono_holderWeight_of_one_lt {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {i : ι}
    (hi : i ∈ s) (hwi : 0 < w i) (hw : ∀ m ∈ s, 0 ≤ w m) (hx₁ : 1 < x i) :
    StrictMono (fun α ↦ holderWeight s w x α i) := by
  intro α β hαβ
  have hw_sum : 0 < ∑ m ∈ s, w m :=
    lt_of_lt_of_le hwi (Finset.single_le_sum hw hi)
  simp only [holderWeight_apply]
  refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ?_ hwi) hw_sum
  exact Real.rpow_lt_rpow_of_exponent_lt hx₁ (sub_lt_sub_right hαβ 1)

end Weights

/-! ### 5. Monotonicity in `α`, Lehmer–Hölder Comparison, and Concrete Witnesses -/

section MonotonicityAndComparison

private lemma holderMean_mono_of_pos_lt {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    holderMean s w x α ≤ holderMean s w x β := by
  have hβ : 0 < β := lt_trans hα hαβ
  have hp₀ : ∀ i ∈ s, 0 ≤ w i / ∑ m ∈ s, w m := fun i hi ↦ div_nonneg (hw i hi) hw_sum.le
  have hp₁ : ∑ i ∈ s, w i / ∑ m ∈ s, w m = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv, div_self hw_sum.ne']
  have hq : 1 ≤ β / α := (one_le_div hα).mpr hαβ.le
  have hjensen := (_root_.convexOn_rpow hq).map_sum_le hp₀ hp₁
    (fun i hi ↦ show x i ^ α ∈ Set.Ici 0 from Real.rpow_nonneg (hx i hi).le α)
  have hrhs : ∑ i ∈ s, (w i / ∑ m ∈ s, w m) • (x i ^ α) ^ (β / α) =
      (∑ i ∈ s, w i * x i ^ β) / ∑ m ∈ s, w m := by
    have hterm : ∀ i ∈ s,
        (w i / ∑ m ∈ s, w m) • (x i ^ α) ^ (β / α) = (w i * x i ^ β) * (∑ m ∈ s, w m)⁻¹ := by
      intro i hi
      rw [smul_eq_mul, ← Real.rpow_mul (hx i hi).le, mul_div_cancel₀ β hα.ne',
        div_mul_eq_mul_div, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hlhs : ∑ i ∈ s, (w i / ∑ m ∈ s, w m) • x i ^ α =
      (∑ i ∈ s, w i * x i ^ α) / ∑ m ∈ s, w m := by
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hlhs, hrhs] at hjensen
  have hnumα_pos : 0 < (∑ i ∈ s, w i * x i ^ α) / ∑ m ∈ s, w m :=
    div_pos (sum_mul_rpow_pos α hx hw hw_sum) hw_sum
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnumα_pos.le (β / α)) hjensen
    (one_div_pos.mpr hβ).le
  have hexp : (β / α) * (1 / β) = 1 / α := by field_simp [hα.ne', hβ.ne']
  rw [← Real.rpow_mul hnumα_pos.le, hexp,
    ← holderMean_apply_of_ne_zero s w x hα.ne', ← holderMean_apply_of_ne_zero s w x hβ.ne'] at hpow
  exact hpow

private lemma holderMean_mono_of_lt_neg {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i)
    {α β : ℝ} (hαβ : α < β) (hβ : β < 0) :
    holderMean s w x α ≤ holderMean s w x β := by
  have hα : α < 0 := lt_trans hαβ hβ
  have hp₀ : ∀ i ∈ s, 0 ≤ w i / ∑ m ∈ s, w m := fun i hi ↦ div_nonneg (hw i hi) hw_sum.le
  have hp₁ : ∑ i ∈ s, w i / ∑ m ∈ s, w m = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv, div_self hw_sum.ne']
  have hq : 1 ≤ α / β := (one_le_div_of_neg hβ).mpr hαβ.le
  have hjensen := (_root_.convexOn_rpow hq).map_sum_le hp₀ hp₁
    (fun i hi ↦ show x i ^ β ∈ Set.Ici 0 from Real.rpow_nonneg (hx i hi).le β)
  have hrhs : ∑ i ∈ s, (w i / ∑ m ∈ s, w m) • (x i ^ β) ^ (α / β) =
      (∑ i ∈ s, w i * x i ^ α) / ∑ m ∈ s, w m := by
    have hterm : ∀ i ∈ s,
        (w i / ∑ m ∈ s, w m) • (x i ^ β) ^ (α / β) = (w i * x i ^ α) * (∑ m ∈ s, w m)⁻¹ := by
      intro i hi
      rw [smul_eq_mul, ← Real.rpow_mul (hx i hi).le, mul_div_cancel₀ α hβ.ne,
        div_mul_eq_mul_div, div_eq_mul_inv]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hlhs : ∑ i ∈ s, (w i / ∑ m ∈ s, w m) • x i ^ β =
      (∑ i ∈ s, w i * x i ^ β) / ∑ m ∈ s, w m := by
    simp_rw [smul_eq_mul, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul]
  rw [hlhs, hrhs] at hjensen
  have hnumβ_pos : 0 < (∑ i ∈ s, w i * x i ^ β) / ∑ m ∈ s, w m :=
    div_pos (sum_mul_rpow_pos β hx hw hw_sum) hw_sum
  have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hnumβ_pos (α / β)) hjensen
    (one_div_neg.mpr hα).le
  have hexp : (α / β) * (1 / α) = 1 / β := by field_simp [hα.ne, hβ.ne]
  rw [← Real.rpow_mul hnumβ_pos.le, hexp,
    ← holderMean_apply_of_ne_zero s w x hβ.ne, ← holderMean_apply_of_ne_zero s w x hα.ne] at hpow
  exact hpow

private lemma holderMean_zero_rpow_le {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i) (γ : ℝ) :
    holderMean s w x 0 ^ γ ≤ (∑ i ∈ s, w i * x i ^ γ) / ∑ m ∈ s, w m := by
  have hp₀ : ∀ i ∈ s, 0 ≤ w i / ∑ m ∈ s, w m := fun i hi ↦ div_nonneg (hw i hi) hw_sum.le
  have hp₁ : ∑ i ∈ s, w i / ∑ m ∈ s, w m = 1 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv, div_self hw_sum.ne']
  have hjensen :=
    _root_.convexOn_exp.map_sum_le hp₀ hp₁ (fun i _ ↦ Set.mem_univ (γ * Real.log (x i)))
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

/-- Monotonicity of `PaperLib.Real.holderMean` in the order parameter `α` via Jensen's inequality.
-/
theorem holderMean_mono {ι : Type*} {s : Finset ι} (_hs : s.Nonempty) {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_sum : 0 < ∑ i ∈ s, w i)
    {α β : ℝ} (hαβ : α ≤ β) :
    holderMean s w x α ≤ holderMean s w x β := by
  have hzero_pos : ∀ {γ : ℝ}, 0 < γ → holderMean s w x 0 ≤ holderMean s w x γ := by
    intro γ hγ
    have hH0 : 0 < holderMean s w x 0 := holderMean_pos 0 hx hw hw_sum
    have hj := holderMean_zero_rpow_le hx hw hw_sum γ
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hH0.le γ) hj (one_div_pos.mpr hγ).le
    rwa [← Real.rpow_mul hH0.le, mul_one_div_cancel hγ.ne', Real.rpow_one,
      ← holderMean_apply_of_ne_zero s w x hγ.ne'] at hpow
  have hzero_neg : ∀ {γ : ℝ}, γ < 0 → holderMean s w x γ ≤ holderMean s w x 0 := by
    intro γ hγ
    have hH0 : 0 < holderMean s w x 0 := holderMean_pos 0 hx hw hw_sum
    have hj := holderMean_zero_rpow_le hx hw hw_sum γ
    have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hH0 γ) hj
      (one_div_neg.mpr hγ).le
    rwa [← Real.rpow_mul hH0.le, mul_one_div_cancel hγ.ne, Real.rpow_one,
      ← holderMean_apply_of_ne_zero s w x hγ.ne] at hpow
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact le_rfl
  · rcases lt_trichotomy α 0 with hα | rfl | hα
    · rcases lt_trichotomy β 0 with hβ | rfl | hβ
      · exact holderMean_mono_of_lt_neg hx hw hw_sum hlt hβ
      · exact hzero_neg hα
      · exact (hzero_neg hα).trans (hzero_pos hβ)
    · exact hzero_pos hlt
    · exact holderMean_mono_of_pos_lt hx hw hw_sum hα hlt

/-- Monotonicity of `PaperLib.Real.lehmerMean` in the order parameter `α`, proved via the
symmetrized double-sum identity. -/
theorem lehmerMean_mono {ι : Type*} {s : Finset ι} {w x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) {α β : ℝ} (hαβ : α ≤ β) :
    lehmerMean s w x α ≤ lehmerMean s w x β := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg hw) with hw₀ | hw_pos
  · have hwi : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hw₀.symm
    have h0 : ∀ γ : ℝ, lehmerMean s w x γ = 0 := fun γ ↦ by
      rw [lehmerMean_apply, sum_eq_zero_of_weights_zero hwi, zero_div]
    rw [h0 α, h0 β]
  · have hdenα : 0 < ∑ j ∈ s, w j * x j ^ (α - 1) := sum_mul_rpow_pos (α - 1) hx hw hw_pos
    have hdenβ : 0 < ∑ j ∈ s, w j * x j ^ (β - 1) := sum_mul_rpow_pos (β - 1) hx hw hw_pos
    rw [lehmerMean_apply, lehmerMean_apply, div_le_div_iff₀ hdenα hdenβ]
    let Aα := ∑ i ∈ s, w i * x i ^ α
    let Aβ := ∑ i ∈ s, w i * x i ^ β
    let Bα := ∑ j ∈ s, w j * x j ^ (α - 1)
    let Bβ := ∑ j ∈ s, w j * x j ^ (β - 1)
    have h_ident :
        2 * (Aβ * Bα - Aα * Bβ) =
          ∑ i ∈ s, ∑ j ∈ s,
            w i * w j * x i ^ (α - 1) * x j ^ (α - 1) *
              (x i ^ (β - α) - x j ^ (β - α)) * (x i - x j) := by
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
    have hsum_nonneg :
        0 ≤ ∑ i ∈ s, ∑ j ∈ s,
          w i * w j * x i ^ (α - 1) * x j ^ (α - 1) *
            (x i ^ (β - α) - x j ^ (β - α)) * (x i - x j) := by
      refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_
      have hpre : 0 ≤ w i * w j * x i ^ (α - 1) * x j ^ (α - 1) := by
        refine mul_nonneg (mul_nonneg (mul_nonneg (hw i hi) (hw j hj))
          (Real.rpow_nonneg (hx i hi).le _)) (Real.rpow_nonneg (hx j hj).le _)
      have hprod : 0 ≤ (x i ^ (β - α) - x j ^ (β - α)) * (x i - x j) := by
        rcases le_total (x i) (x j) with hij | hji
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (Real.rpow_le_rpow (hx i hi).le hij (sub_nonneg.mpr hαβ)))
            (sub_nonpos.mpr hij)
        · exact mul_nonneg
            (sub_nonneg.mpr (Real.rpow_le_rpow (hx j hj).le hji (sub_nonneg.mpr hαβ)))
            (sub_nonneg.mpr hji)
      rw [mul_assoc (w i * w j * x i ^ (α - 1) * x j ^ (α - 1))]
      exact mul_nonneg hpre hprod
    change Aα * Bβ ≤ Aβ * Bα
    linarith [h_ident, hsum_nonneg]

/-- For `α ≤ 1`, the weighted Lehmer mean is bounded above by the weighted Hölder mean of the
same order: `lehmerMean s w x α ≤ holderMean s w x α`. -/
theorem lehmerMean_le_holderMean_of_le_one {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {α : ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hα : α ≤ 1) :
    lehmerMean s w x α ≤ holderMean s w x α := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg hw) with hw₀ | hw_pos
  · have hwi : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hw₀.symm
    have hL : lehmerMean s w x α = 0 := by
      rw [lehmerMean_apply, sum_eq_zero_of_weights_zero hwi, zero_div]
    rw [hL]
    by_cases hα₀ : α = 0
    · subst hα₀
      rw [holderMean_zero, sum_eq_zero_of_weights_zero hwi, zero_div, Real.exp_zero]
      norm_num
    · rw [holderMean_apply_of_ne_zero s w x hα₀, sum_eq_zero_of_weights_zero hwi, zero_div,
        Real.zero_rpow (one_div_ne_zero hα₀)]
  · have hs : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp at hw_pos
    rcases eq_or_lt_of_le hα with rfl | hα_lt
    · exact (lehmerMean_one s w x).le
    · by_cases hα₀ : α = 0
      · subst hα₀
        rw [lehmerMean_zero s w x hx]
        exact holderMean_mono hs hx hw hw_pos (by norm_num)
      · rw [lehmerMean_eq_holderMean_div hα₀ hα_lt.ne hw_pos hx hw]
        set Hα := holderMean s w x α
        set Hprev := holderMean s w x (α - 1)
        have hHα_pos : 0 < Hα := holderMean_pos α hx hw hw_pos
        have hHprev_pos : 0 < Hprev := holderMean_pos (α - 1) hx hw hw_pos
        have hmono : Hprev ≤ Hα := holderMean_mono hs hx hw hw_pos (sub_le_self α zero_le_one)
        have hratio_ge : 1 ≤ Hα / Hprev := (one_le_div hHprev_pos).mpr hmono
        have hrpow_le : (Hα / Hprev) ^ (α - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hratio_ge (sub_nonpos.mpr hα_lt.le)
        have hdecomp : Hα ^ α / Hprev ^ (α - 1) = Hα * (Hα / Hprev) ^ (α - 1) := by
          rw [Real.div_rpow hHα_pos.le hHprev_pos.le, ← mul_div_assoc]
          nth_rw 2 [← Real.rpow_one Hα]
          rw [← Real.rpow_add hHα_pos 1 (α - 1), add_sub_cancel]
        rw [hdecomp]
        calc
          Hα * (Hα / Hprev) ^ (α - 1) ≤ Hα * 1 :=
            mul_le_mul_of_nonneg_left hrpow_le hHα_pos.le
          _ = Hα := mul_one Hα

/-- For `1 ≤ α`, the weighted Hölder mean is bounded above by the weighted Lehmer mean of the
same order: `holderMean s w x α ≤ lehmerMean s w x α`. -/
theorem holderMean_le_lehmerMean_of_one_le {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {α : ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hα : 1 ≤ α) :
    holderMean s w x α ≤ lehmerMean s w x α := by
  have hα₀ : α ≠ 0 := by linarith
  rcases eq_or_lt_of_le (Finset.sum_nonneg hw) with hw₀ | hw_pos
  · have hwi : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hw₀.symm
    have hL : lehmerMean s w x α = 0 := by
      rw [lehmerMean_apply, sum_eq_zero_of_weights_zero hwi, zero_div]
    have hH : holderMean s w x α = 0 := by
      rw [holderMean_apply_of_ne_zero s w x hα₀, sum_eq_zero_of_weights_zero hwi, zero_div,
        Real.zero_rpow (one_div_ne_zero hα₀)]
    rw [hH, hL]
  · have hs : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      subst hempty
      simp at hw_pos
    rcases eq_or_lt_of_le hα with rfl | hα_gt
    · exact (lehmerMean_one s w x).symm.le
    · rw [lehmerMean_eq_holderMean_div hα₀ hα_gt.ne' hw_pos hx hw]
      set Hα := holderMean s w x α
      set Hprev := holderMean s w x (α - 1)
      have hHα_pos : 0 < Hα := holderMean_pos α hx hw hw_pos
      have hHprev_pos : 0 < Hprev := holderMean_pos (α - 1) hx hw hw_pos
      have hmono : Hprev ≤ Hα := holderMean_mono hs hx hw hw_pos (sub_le_self α zero_le_one)
      have hratio_ge : 1 ≤ Hα / Hprev := (one_le_div hHprev_pos).mpr hmono
      have hrpow_ge : 1 ≤ (Hα / Hprev) ^ (α - 1) :=
        Real.one_le_rpow hratio_ge (sub_nonneg.mpr hα_gt.le)
      have hdecomp : Hα ^ α / Hprev ^ (α - 1) = Hα * (Hα / Hprev) ^ (α - 1) := by
        rw [Real.div_rpow hHα_pos.le hHprev_pos.le, ← mul_div_assoc]
        nth_rw 2 [← Real.rpow_one Hα]
        rw [← Real.rpow_add hHα_pos 1 (α - 1), add_sub_cancel]
      rw [hdecomp]
      calc
        Hα = Hα * 1 := (mul_one Hα).symm
        _ ≤ Hα * (Hα / Hprev) ^ (α - 1) :=
          mul_le_mul_of_nonneg_left hrpow_ge hHα_pos.le

/-- Arithmetic mean upper bound: for `α ≤ 1`, `lehmerMean s w x α ≤ holderMean s w x 1`. -/
theorem lehmerMean_le_holderMean_one {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {α : ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hα : α ≤ 1) :
    lehmerMean s w x α ≤ holderMean s w x 1 := by
  rw [← lehmerMean_one]
  exact lehmerMean_mono hx hw hα

/-- Arithmetic mean lower bound: for `1 ≤ α`, `holderMean s w x 1 ≤ lehmerMean s w x α`. -/
theorem holderMean_one_le_lehmerMean {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {α : ℝ}
    (hx : ∀ i ∈ s, 0 < x i) (hw : ∀ i ∈ s, 0 ≤ w i) (hα : 1 ≤ α) :
    holderMean s w x 1 ≤ lehmerMean s w x α := by
  rw [← lehmerMean_one]
  exact lehmerMean_mono hx hw hα

end MonotonicityAndComparison

/-! ### 6. Concrete Benchmark Witnesses on `Fin 2` -/

section Witnesses

-- Exact harmonic mean evaluation on `![1, 4]` with unit weights: `holderMean = 8 / 5` at `α = -1`.
private theorem holderMean_witness_neg_one :
    holderMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] (-1) = 8 / 5 := by
  rw [holderMean_neg_one Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] (by
    intro i _
    fin_cases i <;> norm_num)]
  simp [Fin.sum_univ_two]
  norm_num

-- Exact harmonic mean evaluation via Lehmer mean on `![1, 4]` with unit weights:
-- `lehmerMean = 8 / 5` at `α = 0`.
private theorem lehmerMean_witness_zero :
    lehmerMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] 0 = 8 / 5 := by
  rw [lehmerMean_zero Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] (by
    intro i _
    fin_cases i <;> norm_num)]
  exact holderMean_witness_neg_one

-- Exact geometric mean evaluation on `![1, 4]` with unit weights: `holderMean = 2` at `α = 0`.
private theorem holderMean_witness_zero :
    holderMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] 0 = 2 := by
  have h := lehmerMean_half_pair (![1, 1] : Fin 2 → ℝ) ![1, 4]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt : √((![1, 4] : Fin 2 → ℝ) 0 * (![1, 4] : Fin 2 → ℝ) 1) = 2 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  exact h.2.symm.trans hsqrt

-- Exact geometric mean evaluation via Lehmer mean on `![1, 4]` with unit weights:
-- `lehmerMean = 2` at `α = 1 / 2`.
private theorem lehmerMean_witness_half :
    lehmerMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] (1 / 2) = 2 := by
  have h := lehmerMean_half_pair (![1, 1] : Fin 2 → ℝ) ![1, 4]
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsqrt : √((![1, 4] : Fin 2 → ℝ) 0 * (![1, 4] : Fin 2 → ℝ) 1) = 2 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  exact h.1.trans hsqrt

-- Exact arithmetic mean evaluation on `![1, 4]` with unit weights: `holderMean = 5 / 2` at `α = 1`.
private theorem holderMean_witness_one :
    holderMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] 1 = 5 / 2 := by
  simp [Fin.sum_univ_two]
  norm_num

-- Exact arithmetic mean evaluation via Lehmer mean on `![1, 4]` with unit weights:
-- `lehmerMean = 5 / 2` at `α = 1`.
private theorem lehmerMean_witness_one :
    lehmerMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] 1 = 5 / 2 := by
  rw [lehmerMean_one]
  exact holderMean_witness_one

-- Exact contraharmonic mean evaluation via Lehmer mean on `![1, 4]` with unit weights:
-- `lehmerMean = 17 / 5` at `α = 2`.
private theorem lehmerMean_witness_two :
    lehmerMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] 2 = 17 / 5 := by
  rw [lehmerMean_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

-- Strict separation `lehmerMean < holderMean` at `α = -1` on `![1, 4]` (`20 / 17 < 8 / 5`).
private theorem lehmerMean_lt_holderMean_witness_neg_one :
    lehmerMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] (-1) <
      holderMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] (-1) := by
  rw [holderMean_witness_neg_one, lehmerMean_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have h41 : (4 : ℝ) ^ (-1 : ℝ) = 1 / 4 := by norm_num
  have h42 : (4 : ℝ) ^ ((-1 : ℝ) - 1) = 1 / 16 := by
    rw [show (-1 : ℝ) - 1 = (-2 : ℤ) by norm_num, Real.rpow_intCast]
    norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Real.one_rpow, h41, h42]
  norm_num

-- Strict separation `holderMean < lehmerMean` at `α = 2` on `![1, 4]` (`√(17 / 2) < 17 / 5`).
private theorem holderMean_lt_lehmerMean_witness_two :
    holderMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] 2 <
      lehmerMean Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] 2 := by
  rw [lehmerMean_witness_two,
    holderMean_apply_of_ne_zero Finset.univ (![1, 1] : Fin 2 → ℝ) ![1, 4] two_ne_zero,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  have hval : (((1 : ℝ) ^ (2 : ℝ) + (4 : ℝ) ^ (2 : ℝ)) / (1 + 1)) ^ (1 / (2 : ℝ)) = √(17 / 2) := by
    rw [← Real.sqrt_eq_rpow]
    norm_num
  rw [hval]
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

end Witnesses

end PaperLib.Real
