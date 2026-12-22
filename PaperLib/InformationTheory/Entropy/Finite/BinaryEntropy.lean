/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.BinaryTsallis
public import PaperLib.InformationTheory.Entropy.Finite.RealShannon
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Data.Nat.Choose.Sum

/-!
# Real-Valued Binary Shannon Entropy in Nats and Bits

Real-valued binary Shannon entropy $h(p) = -p\log p - (1-p)\log(1-p)$ (nats) and
$h_2(p) = h(p)/\log 2$ (base-2 bits), bridged to `Real.binEntropy`,
`InformationTheory.binShannonEntropy`, and `InformationTheory.finShannonEntropy` on `Bool` and
`Fin 2`, together with derivatives, second derivatives, strict concavity, strict monotonicity and
antitonicity, sharp quadratic lower and upper bounds, and the combinatorial binomial-tail bound
$\sum_{k \le m} \binom{n}{k} \le \exp(n\, h(m/n))$ for $2m \le n$.

## Main declarations

- `InformationTheory.realBinaryEntropy`, `InformationTheory.realBinaryEntropyBits` and bridges to
  `Real.binEntropy`, `InformationTheory.binShannonEntropy`, `InformationTheory.finShannonEntropy`,
  and `InformationTheory.finShannonEntropyBits`.
- Evaluations at `0`, `1`, `1 / 2`, reflection symmetry `1 - p`, nonnegativity, positivity, and
  maximum characterization.
- Continuity on `ℝ` and `[0, 1]`, `HasDerivAt` and `deriv` formulas
  $h'(p) = \log((1 - p) / p)$ and $h_2'(p) = \log_2((1 - p) / p)$ on $(0, 1)$, second derivative
  $-1 / (p(1 - p))$, strict concavity on $[0, 1]$, strict monotonicity on $[0, 1/2]$, and strict
  antitonicity on $[1/2, 1]$.
- Sharp quadratic bounds: `four_mul_self_mul_one_sub_le_realBinaryEntropyBits`
  ($4p(1 - p) \le h_2(p)$) and `realBinaryEntropy_le_log_two_sub_two_mul_sq`
  ($h(p) \le \log 2 - 2(p - 1/2)^2$).
- Combinatorial binomial-tail bounds `sum_choose_le_exp_mul_realBinaryEntropy` and
  `sum_choose_le_two_rpow_mul_realBinaryEntropyBits`.

## References

* Justin Gilmer, *A constant lower bound for the union-closed sets conjecture*, arXiv:2211.09055
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset Set

namespace InformationTheory

section DefsAndBridges

/-- Natural-base real binary Shannon entropy
$h(p) = \mathrm{negMulLog}(p) + \mathrm{negMulLog}(1 - p)$ (in nats), coinciding with
`Real.binEntropy`. -/
abbrev realBinaryEntropy : ℝ → ℝ :=
  Real.binEntropy

/-- Definitional unfolding of `InformationTheory.realBinaryEntropy`. -/
lemma realBinaryEntropy_def (p : ℝ) :
    realBinaryEntropy p = Real.negMulLog p + Real.negMulLog (1 - p) :=
  Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p

/-- Exact equality with Mathlib's `Real.binEntropy`. -/
lemma realBinaryEntropy_eq_binEntropy (p : ℝ) :
    realBinaryEntropy p = Real.binEntropy p :=
  rfl

/-- Function-level equality `realBinaryEntropy = Real.binEntropy`. -/
lemma realBinaryEntropy_eq_binEntropy_fun :
    realBinaryEntropy = Real.binEntropy :=
  rfl

/-- Exact equality with `InformationTheory.binShannonEntropy`. -/
theorem realBinaryEntropy_eq_binShannonEntropy (p : ℝ) :
    realBinaryEntropy p = binShannonEntropy p :=
  rfl

/-- Bridge from `realBinaryEntropy` to `finShannonEntropy` on `Bool`. -/
theorem realBinaryEntropy_eq_finShannonEntropy_bool (p : ℝ) :
    realBinaryEntropy p = finShannonEntropy (fun b : Bool ↦ if b then p else 1 - p) := by
  rw [realBinaryEntropy_def, finShannonEntropy_def, Fintype.sum_bool]
  simp

/-- Bridge from `realBinaryEntropy` to `finShannonEntropy` on `Fin 2`. -/
theorem realBinaryEntropy_eq_finShannonEntropy_fin_two (p : ℝ) :
    realBinaryEntropy p = finShannonEntropy ![p, 1 - p] := by
  rw [realBinaryEntropy_def, finShannonEntropy_def, Fin.sum_univ_two]
  simp

/-- Base-2 real binary Shannon entropy $h_2(p) = h(p) / \log 2$ (in bits). -/
@[expose] def realBinaryEntropyBits (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Definitional unfolding of `InformationTheory.realBinaryEntropyBits`. -/
lemma realBinaryEntropyBits_def (p : ℝ) :
    realBinaryEntropyBits p = realBinaryEntropy p / Real.log 2 :=
  rfl

/-- Bridge from `realBinaryEntropyBits` to `finShannonEntropyBits` on `Bool`. -/
theorem realBinaryEntropyBits_eq_finShannonEntropyBits_bool (p : ℝ) :
    realBinaryEntropyBits p = finShannonEntropyBits (fun b : Bool ↦ if b then p else 1 - p) := by
  rw [realBinaryEntropyBits_def, finShannonEntropyBits_def,
    realBinaryEntropy_eq_finShannonEntropy_bool]

/-- `realBinaryEntropy 0 = 0`. -/
@[grind =] lemma realBinaryEntropy_zero : realBinaryEntropy 0 = 0 :=
  Real.binEntropy_zero

/-- `realBinaryEntropy 1 = 0`. -/
@[grind =] lemma realBinaryEntropy_one : realBinaryEntropy 1 = 0 :=
  Real.binEntropy_one

/-- `realBinaryEntropy (1 / 2) = Real.log 2`. -/
lemma realBinaryEntropy_half : realBinaryEntropy (1 / 2) = Real.log 2 := by
  rw [one_div]
  exact Real.binEntropy_two_inv

/-- `realBinaryEntropyBits 0 = 0`. -/
@[simp, grind =] lemma realBinaryEntropyBits_zero : realBinaryEntropyBits 0 = 0 := by
  simp [realBinaryEntropyBits_def]

/-- `realBinaryEntropyBits 1 = 0`. -/
@[simp, grind =] lemma realBinaryEntropyBits_one : realBinaryEntropyBits 1 = 0 := by
  simp [realBinaryEntropyBits_def]

/-- `realBinaryEntropyBits (1 / 2) = 1`. -/
lemma realBinaryEntropyBits_half : realBinaryEntropyBits (1 / 2) = 1 := by
  rw [realBinaryEntropyBits_def, realBinaryEntropy_half,
    div_self (Real.log_pos (by norm_num)).ne']

/-- Reflection symmetry $h(1 - p) = h(p)$ in nats. -/
theorem realBinaryEntropy_one_sub (p : ℝ) : realBinaryEntropy (1 - p) = realBinaryEntropy p :=
  Real.binEntropy_one_sub p

/-- Reflection symmetry $h_2(1 - p) = h_2(p)$ in bits. -/
theorem realBinaryEntropyBits_one_sub (p : ℝ) :
    realBinaryEntropyBits (1 - p) = realBinaryEntropyBits p := by
  rw [realBinaryEntropyBits_def, realBinaryEntropyBits_def, realBinaryEntropy_one_sub]

/-- Nonnegativity of `realBinaryEntropy` on `[0, 1]`. -/
theorem realBinaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ realBinaryEntropy p :=
  Real.binEntropy_nonneg hp0 hp1

/-- Strict positivity of `realBinaryEntropy` on `(0, 1)`. -/
theorem realBinaryEntropy_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < realBinaryEntropy p :=
  Real.binEntropy_pos hp0 hp1

/-- Global upper bound `realBinaryEntropy p ≤ Real.log 2`. -/
theorem realBinaryEntropy_le_log_two (p : ℝ) : realBinaryEntropy p ≤ Real.log 2 :=
  Real.binEntropy_le_log_two

/-- `realBinaryEntropy p = 0 ↔ p = 0 ∨ p = 1`. -/
theorem realBinaryEntropy_eq_zero_iff (p : ℝ) :
    realBinaryEntropy p = 0 ↔ p = 0 ∨ p = 1 :=
  Real.binEntropy_eq_zero

/-- `realBinaryEntropy p = Real.log 2 ↔ p = 1 / 2`. -/
theorem realBinaryEntropy_eq_log_two_iff (p : ℝ) :
    realBinaryEntropy p = Real.log 2 ↔ p = 1 / 2 := by
  rw [Real.binEntropy_eq_log_two, one_div]

/-- Nonnegativity of `realBinaryEntropyBits` on `[0, 1]`. -/
theorem realBinaryEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ realBinaryEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le

/-- Strict positivity of `realBinaryEntropyBits` on `(0, 1)`. -/
theorem realBinaryEntropyBits_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < realBinaryEntropyBits p :=
  div_pos (Real.binEntropy_pos hp0 hp1) (Real.log_pos (by norm_num))

/-- Global upper bound `realBinaryEntropyBits p ≤ 1`. -/
theorem realBinaryEntropyBits_le_one (p : ℝ) : realBinaryEntropyBits p ≤ 1 := by
  rw [realBinaryEntropyBits_def, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

/-- `realBinaryEntropyBits p = 0 ↔ p = 0 ∨ p = 1`. -/
theorem realBinaryEntropyBits_eq_zero_iff (p : ℝ) :
    realBinaryEntropyBits p = 0 ↔ p = 0 ∨ p = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [realBinaryEntropyBits_def, div_eq_zero_iff, or_iff_left hlog2,
    realBinaryEntropy_eq_zero_iff]

/-- `realBinaryEntropyBits p = 1 ↔ p = 1 / 2`. -/
theorem realBinaryEntropyBits_eq_one_iff (p : ℝ) :
    realBinaryEntropyBits p = 1 ↔ p = 1 / 2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [realBinaryEntropyBits_def, div_eq_one_iff_eq hlog2, realBinaryEntropy_eq_log_two_iff]

end DefsAndBridges

section CalculusAndConvexity

/-- Global continuity of `realBinaryEntropy` on `ℝ`. -/
theorem continuous_realBinaryEntropy : Continuous realBinaryEntropy :=
  Real.binEntropy_continuous

/-- Continuity of `realBinaryEntropy` on `[0, 1]`. -/
theorem continuousOn_realBinaryEntropy_Icc :
    ContinuousOn realBinaryEntropy (Set.Icc (0 : ℝ) 1) :=
  Real.binEntropy_continuous.continuousOn

/-- Global continuity of `realBinaryEntropyBits` on `ℝ`. -/
theorem continuous_realBinaryEntropyBits : Continuous realBinaryEntropyBits := by
  unfold realBinaryEntropyBits
  exact Real.binEntropy_continuous.div_const _

/-- Continuity of `realBinaryEntropyBits` on `[0, 1]`. -/
theorem continuousOn_realBinaryEntropyBits_Icc :
    ContinuousOn realBinaryEntropyBits (Set.Icc (0 : ℝ) 1) :=
  continuous_realBinaryEntropyBits.continuousOn

/-- Exact first derivative on `(0, 1)`: $h'(p) = \log((1 - p) / p)$. -/
theorem hasDerivAt_realBinaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt realBinaryEntropy (Real.log ((1 - p) / p)) p := by
  rw [Real.log_div (sub_pos.mpr hp1).ne' hp0.ne']
  exact Real.hasDerivAt_binEntropy hp0.ne' hp1.ne

/-- First derivative formula `deriv realBinaryEntropy p = Real.log ((1 - p) / p)` on `(0, 1)`. -/
theorem deriv_realBinaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv realBinaryEntropy p = Real.log ((1 - p) / p) :=
  (hasDerivAt_realBinaryEntropy hp0 hp1).deriv

/-- Exact base-2 first derivative on `(0, 1)`: $h_2'(p) = \log_2((1 - p) / p)$. -/
theorem hasDerivAt_realBinaryEntropyBits {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt realBinaryEntropyBits (Real.logb 2 ((1 - p) / p)) p := by
  rw [← Real.log_div_log]
  exact (hasDerivAt_realBinaryEntropy hp0 hp1).div_const (Real.log 2)

/-- First derivative formula for `realBinaryEntropyBits` on `(0, 1)`. -/
theorem deriv_realBinaryEntropyBits {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    deriv realBinaryEntropyBits p = Real.logb 2 ((1 - p) / p) :=
  (hasDerivAt_realBinaryEntropyBits hp0 hp1).deriv

/-- Exact second derivative via `HasDerivAt` on `(0, 1)`:
$h''(p) = -1 / (p(1 - p))$. -/
theorem hasDerivAt_deriv_realBinaryEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (deriv realBinaryEntropy) (-1 / (p * (1 - p))) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h_eq : deriv realBinaryEntropy =ᶠ[𝓝 p] fun x ↦ Real.log (1 - x) - Real.log x :=
    Filter.Eventually.of_forall Real.deriv_binEntropy
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - p)⁻¹) p := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p := (hasDerivAt_id p).const_sub 1
    simpa [Function.comp_def] using (Real.hasDerivAt_log h1p.ne').comp p hsub
  have hd2 : HasDerivAt Real.log p⁻¹ p := Real.hasDerivAt_log hp0.ne'
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x) - Real.log x)
      (-(1 - p)⁻¹ - p⁻¹) p := hd1.sub hd2
  have hval : -(1 - p)⁻¹ - p⁻¹ = -1 / (p * (1 - p)) := by
    field_simp [hp0.ne', h1p.ne']
    ring
  rw [hval] at hd
  exact hd.congr_of_eventuallyEq h_eq

/-- Iterated second derivative formula `deriv^[2] realBinaryEntropy p = -1 / (p * (1 - p))`. -/
theorem deriv2_realBinaryEntropy (p : ℝ) :
    deriv^[2] realBinaryEntropy p = -1 / (p * (1 - p)) :=
  Real.deriv2_binEntropy

/-- Iterated second derivative formula for `realBinaryEntropyBits`. -/
theorem deriv2_realBinaryEntropyBits (p : ℝ) :
    deriv^[2] realBinaryEntropyBits p = -1 / (p * (1 - p) * Real.log 2) := by
  have hfun : realBinaryEntropyBits = fun x ↦ Real.binEntropy x / Real.log 2 := rfl
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  have hd1 : deriv realBinaryEntropyBits = fun x ↦ deriv Real.binEntropy x / Real.log 2 := by
    funext x
    rw [hfun]
    exact deriv_div_const (Real.log 2)
  rw [hd1, deriv_div_const (Real.log 2)]
  have h2 := Real.deriv2_binEntropy (p := p)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at h2
  rw [h2, div_div]

/-- Strict concavity of `realBinaryEntropy` on `[0, 1]`. -/
theorem strictConcaveOn_realBinaryEntropy :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) realBinaryEntropy :=
  Real.strictConcave_binEntropy

/-- Strict concavity of `realBinaryEntropyBits` on `[0, 1]`. -/
theorem strictConcaveOn_realBinaryEntropyBits :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) realBinaryEntropyBits := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  simp only [realBinaryEntropyBits_def, smul_eq_mul]
  calc a * (Real.binEntropy x / Real.log 2) + b * (Real.binEntropy y / Real.log 2)
      = (a * Real.binEntropy x + b * Real.binEntropy y) / Real.log 2 := by ring
    _ < Real.binEntropy (a * x + b * y) / Real.log 2 :=
        div_lt_div_of_pos_right h (Real.log_pos (by norm_num))

/-- Strict monotonicity of `realBinaryEntropy` on `[0, 1 / 2]`. -/
theorem strictMonoOn_realBinaryEntropy :
    StrictMonoOn realBinaryEntropy (Set.Icc (0 : ℝ) (1 / 2)) := by
  rw [one_div]
  exact Real.binEntropy_strictMonoOn

/-- Strict antitonicity of `realBinaryEntropy` on `[1 / 2, 1]`. -/
theorem strictAntiOn_realBinaryEntropy :
    StrictAntiOn realBinaryEntropy (Set.Icc (1 / 2 : ℝ) 1) := by
  rw [one_div]
  exact Real.binEntropy_strictAntiOn

/-- Strict monotonicity of `realBinaryEntropyBits` on `[0, 1 / 2]`. -/
theorem strictMonoOn_realBinaryEntropyBits :
    StrictMonoOn realBinaryEntropyBits (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  rw [realBinaryEntropyBits_def, realBinaryEntropyBits_def]
  exact div_lt_div_of_pos_right (strictMonoOn_realBinaryEntropy hx hy hxy)
    (Real.log_pos (by norm_num))

/-- Strict antitonicity of `realBinaryEntropyBits` on `[1 / 2, 1]`. -/
theorem strictAntiOn_realBinaryEntropyBits :
    StrictAntiOn realBinaryEntropyBits (Set.Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [realBinaryEntropyBits_def, realBinaryEntropyBits_def]
  exact div_lt_div_of_pos_right (strictAntiOn_realBinaryEntropy hx hy hxy)
    (Real.log_pos (by norm_num))

end CalculusAndConvexity

section QuadraticBounds

private lemma four_mul_log_two_quad_le_on_half {p : ℝ} (hp0 : 0 ≤ p) (hp_half : p ≤ 1 / 2) :
    4 * Real.log 2 * p * (1 - p) ≤ realBinaryEntropy p := by
  let f : ℝ → ℝ := fun x ↦ realBinaryEntropy x - 4 * Real.log 2 * x * (1 - x)
  suffices hf_nn : 0 ≤ f p by
    dsimp only [f] at hf_nn; linarith
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine (continuousOn_realBinaryEntropy_Icc.mono
      (Set.Icc_subset_Icc_right (by norm_num))).sub ?_
    fun_prop
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2)) hcont
  have hfc_neg : f c < 0 := lt_of_le_of_lt (hc_min ⟨hp0, hp_half⟩) hlt
  have hf0 : f 0 = 0 := by simp [f]
  have hf_half : f (1 / 2) = 0 := by
    dsimp only [f]
    rw [realBinaryEntropy_half]
    ring
  have hc0 : 0 < c := lt_of_le_of_ne hc_mem.1 fun h0 ↦ by
    rw [← h0, hf0] at hfc_neg; exact lt_irrefl 0 hfc_neg
  have hc_half : c < 1 / 2 := lt_of_le_of_ne hc_mem.2 fun h1 ↦ by
    rw [h1, hf_half] at hfc_neg; exact lt_irrefl 0 hfc_neg
  have hc1 : c < 1 := by linarith
  let df : ℝ → ℝ := fun x ↦ Real.log ((1 - x) / x) - 4 * Real.log 2 * (1 - 2 * x)
  have hdf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (df x) x := fun x hx ↦ by
    have hpoly : HasDerivAt (fun t : ℝ ↦ 4 * Real.log 2 * t * (1 - t))
        (4 * Real.log 2 * (1 - 2 * x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 4 * Real.log 2 * (t - t ^ 2))
          (4 * Real.log 2 * (1 - 2 * x)) x := by
        simpa [mul_one] using
          ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).congr_deriv (by ring))).const_mul
            (4 * Real.log 2)
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      ring
    exact (hasDerivAt_realBinaryEntropy hx.1 hx.2).sub hpoly
  have hlocmin : IsLocalMin f c :=
    hc_min.isLocalMin (Icc_mem_nhds hc0 hc_half)
  have hdfc0 : df c = 0 := by
    have h0 := hlocmin.deriv_eq_zero
    rw [(hdf c ⟨hc0, hc1⟩).deriv] at h0
    exact h0
  have hddf : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt df (-1 / (x * (1 - x)) + 8 * Real.log 2) x := fun x hx ↦ by
    have hlog_eq : (fun t : ℝ ↦ Real.log ((1 - t) / t)) =ᶠ[𝓝 x] deriv realBinaryEntropy := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact (deriv_realBinaryEntropy ht.1 ht.2).symm
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) / t)) (-1 / (x * (1 - x))) x :=
      (hasDerivAt_deriv_realBinaryEntropy hx.1 hx.2).congr_of_eventuallyEq hlog_eq
    have h2 : HasDerivAt (fun t : ℝ ↦ 4 * Real.log 2 * (1 - 2 * t)) (-(8 * Real.log 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
        simpa using (hasDerivAt_id x |>.const_mul (2 : ℝ)).const_sub (1 : ℝ)
      exact (hlin.const_mul (4 * Real.log 2)).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hdd_nonneg : 0 ≤ -1 / (c * (1 - c)) + 8 * Real.log 2 := by
    by_contra hdd_neg
    push Not at hdd_neg
    have hlim := hasDerivAt_iff_tendsto_slope.mp (hddf c ⟨hc0, hc1⟩)
    have hneg : ∀ᶠ x in 𝓝[≠] c, slope df c x < 0 := hlim.eventually (gt_mem_nhds hdd_neg)
    have hnhds : ∀ᶠ x in 𝓝 c, x ≠ c → slope df c x < 0 := eventually_nhdsWithin_iff.mp hneg
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhds
    let b : ℝ := c + min (δ / 2) ((1 / 2 - c) / 2)
    have hcb : c < b := by
      dsimp only [b]
      have : 0 < min (δ / 2) ((1 / 2 - c) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hb_half : b < 1 / 2 := by
      dsimp only [b]
      have : min (δ / 2) ((1 / 2 - c) / 2) ≤ (1 / 2 - c) / 2 := min_le_right _ _
      linarith
    have hanti : StrictAntiOn f (Set.Icc c b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc c b) ?_ ?_
      · exact hcont.mono (Set.Icc_subset_Icc hc0.le hb_half.le)
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans hc0 hx.1
        have hx1 : x < 1 := by linarith [hx.2, hb_half]
        rw [(hdf x ⟨hx0, hx1⟩).deriv]
        have hdist : dist x c < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
          have hle : b - c ≤ δ / 2 := by
            dsimp only [b]
            linarith [min_le_left (δ / 2) ((1 / 2 - c) / 2)]
          linarith [hx.2]
        have hslope : slope df c x < 0 := hδ hdist (ne_of_gt hx.1)
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hx.1)] at hslope
        linarith
    have hfb_lt : f b < f c :=
      hanti (Set.left_mem_Icc.mpr hcb.le) (Set.right_mem_Icc.mpr hcb.le) hcb
    have hfb_ge : f c ≤ f b := hc_min ⟨by linarith, hb_half.le⟩
    linarith
  have hdf_mono : StrictMonoOn df (Set.Icc c (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc c (1 / 2)) ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le hc0 hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      exact (((continuousAt_const.sub continuousAt_id).div continuousAt_id hx0.ne').log
        (div_pos (sub_pos.mpr hx1) hx0).ne').continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := lt_trans hc0 hx.1
      have hx1 : x < 1 := by linarith [hx.2]
      rw [(hddf x ⟨hx0, hx1⟩).deriv]
      have hprod_lt : c * (1 - c) < x * (1 - x) := by
        nlinarith [hx.1, hx.2, hc_half]
      have hcprod_pos : 0 < c * (1 - c) := mul_pos hc0 (sub_pos.mpr hc1)
      have hinv_lt : 1 / (x * (1 - x)) < 1 / (c * (1 - c)) :=
        one_div_lt_one_div_of_lt hcprod_pos hprod_lt
      simp only [neg_div] at hdd_nonneg ⊢
      linarith
  have hdf_half : df (1 / 2) = 0 := by
    dsimp only [df]
    have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, Real.log_one]
    ring
  have hlt_df : df c < df (1 / 2) :=
    hdf_mono (Set.left_mem_Icc.mpr hc_half.le) (Set.right_mem_Icc.mpr hc_half.le) hc_half
  linarith

/-- Sharp quadratic lower bound in nats on `[0, 1]`:
$4 (\log 2)\, p(1 - p) \le h(p)$. -/
theorem four_mul_log_two_mul_self_mul_one_sub_le_realBinaryEntropy {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    4 * Real.log 2 * p * (1 - p) ≤ realBinaryEntropy p := by
  by_cases h : p ≤ 1 / 2
  · exact four_mul_log_two_quad_le_on_half hp0 h
  · push Not at h
    have h1 := four_mul_log_two_quad_le_on_half (p := 1 - p) (by linarith) (by linarith)
    rw [realBinaryEntropy_one_sub] at h1
    have hring :
        4 * Real.log 2 * (1 - p) * (1 - (1 - p)) = 4 * Real.log 2 * p * (1 - p) := by ring
    linarith

/-- Sharp quadratic lower bound in bits on `[0, 1]`:
$4 p(1 - p) \le h_2(p)$. -/
theorem four_mul_self_mul_one_sub_le_realBinaryEntropyBits {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    4 * p * (1 - p) ≤ realBinaryEntropyBits p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [realBinaryEntropyBits_def, le_div_iff₀ hlog2]
  have h := four_mul_log_two_mul_self_mul_one_sub_le_realBinaryEntropy hp0 hp1
  linarith

/-- Sharp quadratic upper bound in nats on `[0, 1]`:
$h(p) \le \log 2 - 2 (p - 1 / 2)^2$. -/
theorem realBinaryEntropy_le_log_two_sub_two_mul_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    realBinaryEntropy p ≤ Real.log 2 - 2 * (p - 1 / 2) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ Real.log 2 - 2 * (x - 1 / 2) ^ 2 - realBinaryEntropy x
  suffices hg_nn : 0 ≤ g p by
    dsimp only [g] at hg_nn; linarith
  have hg_cont : Continuous g := by
    unfold g
    exact (continuous_const.sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).sub
      continuous_realBinaryEntropy
  let dg : ℝ → ℝ := fun x ↦ -4 * (x - 1 / 2) - Real.log ((1 - x) / x)
  have hdg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (dg x) x := fun x hx ↦ by
    have hpoly : HasDerivAt (fun t : ℝ ↦ Real.log 2 - 2 * (t - 1 / 2) ^ 2)
        (-4 * (x - 1 / 2)) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x :=
        ((((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).pow 2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp only [id_eq]; ring)
      exact ((hsq.const_mul (2 : ℝ)).const_sub (Real.log 2)).congr_deriv (by ring)
    exact hpoly.sub (hasDerivAt_realBinaryEntropy hx.1 hx.2)
  have hdg_mono : MonotoneOn dg (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · refine ContinuousOn.sub (by fun_prop) ?_
      intro x hx
      exact (((continuousAt_const.sub continuousAt_id).div continuousAt_id hx.1.ne').log
        (div_pos (sub_pos.mpr hx.2) hx.1).ne').continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hlog_eq : (fun t : ℝ ↦ Real.log ((1 - t) / t)) =ᶠ[𝓝 x] deriv realBinaryEntropy := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact (deriv_realBinaryEntropy ht.1 ht.2).symm
      have h1 : HasDerivAt (fun t : ℝ ↦ -4 * (t - 1 / 2)) (-4) x := by
        simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (-4 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) / t)) (-1 / (x * (1 - x))) x :=
        (hasDerivAt_deriv_realBinaryEntropy hx.1 hx.2).congr_of_eventuallyEq hlog_eq
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hlog_eq : (fun t : ℝ ↦ Real.log ((1 - t) / t)) =ᶠ[𝓝 x] deriv realBinaryEntropy := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        exact (deriv_realBinaryEntropy ht.1 ht.2).symm
      have h1 : HasDerivAt (fun t : ℝ ↦ -4 * (t - 1 / 2)) (-4) x := by
        simpa using ((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (-4 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.log ((1 - t) / t)) (-1 / (x * (1 - x))) x :=
        (hasDerivAt_deriv_realBinaryEntropy hx.1 hx.2).congr_of_eventuallyEq hlog_eq
      have hdg' : HasDerivAt dg (-4 - -1 / (x * (1 - x))) x := h1.sub h2
      rw [hdg'.deriv]
      have hprod_pos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
      have hprod_le : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
      have hinv_ge : 4 ≤ 1 / (x * (1 - x)) := by
        rw [le_div_iff₀ hprod_pos]; linarith
      simp only [neg_div]
      linarith
  have hdg_half : dg (1 / 2) = 0 := by
    dsimp only [dg]
    have h1 : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
    rw [h1, Real.log_one]; ring
  have hg_half : g (1 / 2) = 0 := by
    dsimp only [g]
    rw [realBinaryEntropy_half]
    ring
  have hg_Ioo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g x := by
    intro x hx
    rcases le_total x (1 / 2) with hle | hge
    · have hanti : AntitoneOn g (Set.Icc x (1 / 2)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x (1 / 2)) hg_cont.continuousOn ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hx.1 ht.1, by linarith [ht.2]⟩
          exact (hdg t ht_Ioo).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hx.1 ht.1, by linarith [ht.2]⟩
          rw [(hdg t ht_Ioo).deriv]
          have hle' := hdg_mono ht_Ioo (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) ht.2.le
          linarith
      have := hanti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
      linarith
    · have hmono : MonotoneOn g (Set.Icc (1 / 2) x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (1 / 2) x) hg_cont.continuousOn ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], lt_trans ht.2 hx.2⟩
          exact (hdg t ht_Ioo).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], lt_trans ht.2 hx.2⟩
          rw [(hdg t ht_Ioo).deriv]
          have hge' := hdg_mono (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) ht_Ioo ht.1.le
          linarith
      have := hmono (Set.left_mem_Icc.mpr hge) (Set.right_mem_Icc.mpr hge) hge
      linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  by_cases hp_int : p ∈ Set.Ioo (0 : ℝ) 1
  · exact hg_Ioo p hp_int
  · rcases eq_or_lt_of_le hp0 with rfl | hp0'
    · dsimp only [g]
      rw [realBinaryEntropy_zero]
      linarith
    · have hp1' : p = 1 := le_antisymm hp1 (not_lt.mp fun hlt ↦ hp_int ⟨hp0', hlt⟩)
      subst hp1'
      dsimp only [g]
      rw [realBinaryEntropy_one]
      linarith

/-- Sharp quadratic upper bound in bits on `[0, 1]`:
$h_2(p) \le 1 - \frac{2}{\log 2}(p - 1 / 2)^2$. -/
theorem realBinaryEntropyBits_le_one_sub_two_div_log_two_mul_sq {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    realBinaryEntropyBits p ≤ 1 - (2 / Real.log 2) * (p - 1 / 2) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := realBinaryEntropy_le_log_two_sub_two_mul_sq hp0 hp1
  rw [realBinaryEntropyBits_def]
  have hdiv := div_le_div_of_nonneg_right h hlog2.le
  have hrhs : (Real.log 2 - 2 * (p - 1 / 2) ^ 2) / Real.log 2 =
      1 - (2 / Real.log 2) * (p - 1 / 2) ^ 2 := by
    field_simp [hlog2.ne']
  linarith

end QuadraticBounds

section BinomialTail

/-- Combinatorial binomial-tail entropy bound (in nats):
for $2 m \le n$, $\sum_{k=0}^{m} \binom{n}{k} \le \exp\bigl(n\, h(m / n)\bigr)$. -/
theorem sum_choose_le_exp_mul_realBinaryEntropy {n m : ℕ} (hm : 2 * m ≤ n) :
    (∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ)) ≤
      Real.exp ((n : ℝ) * realBinaryEntropy ((m : ℝ) / n)) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hn_pos : 0 < n := by omega
    have hmn : m ≤ n := by omega
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    set p : ℝ := (m : ℝ) / n
    have hp0 : 0 < p := div_pos hm_rpos hn_rpos
    have hp_half : p ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_rpos (by norm_num : (0 : ℝ) < 2)]
      have : (2 * m : ℕ) ≤ n := hm
      exact_mod_cast (by omega : m * 2 ≤ 1 * n)
    have hp1 : p < 1 := by linarith
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hbinom :
        (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) = 1 := by
      have h := add_pow p (1 - p) n
      simp only [add_sub_cancel, one_pow] at h
      exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h.symm
    have hterm_le : ∀ k ∈ Finset.range (m + 1),
        (n.choose k : ℝ) * (p ^ m * (1 - p) ^ (n - m)) ≤
          (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkn : k ≤ n := le_trans hkm hmn
      have hpow_le : p ^ m * (1 - p) ^ (n - m) ≤ p ^ k * (1 - p) ^ (n - k) := by
        have hmk : p ^ m = p ^ k * p ^ (m - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkm]
        have hnk : (1 - p) ^ (n - k) = (1 - p) ^ (n - m) * (1 - p) ^ (m - k) := by
          rw [← pow_add, show n - m + (m - k) = n - k by omega]
        rw [hmk, hnk]
        have hple : p ^ (m - k) ≤ (1 - p) ^ (m - k) :=
          pow_le_pow_left₀ hp0.le (by linarith) (m - k)
        have hnn : 0 ≤ p ^ k * (1 - p) ^ (n - m) := by positivity
        nlinarith
      have hc_nn : (0 : ℝ) ≤ n.choose k := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hpow_le hc_nn
      linarith
    have hsum_le :
        (∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ)) * (p ^ m * (1 - p) ^ (n - m)) ≤ 1 := by
      rw [Finset.sum_mul]
      calc ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) * (p ^ m * (1 - p) ^ (n - m))
          ≤ ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) :=
            Finset.sum_le_sum hterm_le
        _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hmn))
              fun k _ _ ↦ by positivity
        _ = 1 := hbinom
    have hexp_eq : p ^ m * (1 - p) ^ (n - m) = Real.exp (-((n : ℝ) * realBinaryEntropy p)) := by
      rw [realBinaryEntropy_def, Real.negMulLog_def]
      dsimp only
      have hnp : (n : ℝ) * p = (m : ℝ) := mul_div_cancel₀ (m : ℝ) hn_rpos.ne'
      have hn1p : (n : ℝ) * (1 - p) = ((n - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmn]; linarith
      have hlog : Real.log (p ^ m * (1 - p) ^ (n - m)) =
          -((n : ℝ) * (-p * Real.log p + -(1 - p) * Real.log (1 - p))) := by
        rw [Real.log_mul (pow_pos hp0 m).ne' (pow_pos h1p (n - m)).ne', Real.log_pow, Real.log_pow]
        rw [← hnp, ← hn1p]
        ring
      rw [← hlog, Real.exp_log (mul_pos (pow_pos hp0 m) (pow_pos h1p (n - m)))]
    rw [hexp_eq, Real.exp_neg] at hsum_le
    have hexp_pos : 0 < Real.exp ((n : ℝ) * realBinaryEntropy p) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right hsum_le hexp_pos.le
    rw [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one, one_mul] at hmul
    exact hmul

/-- Combinatorial binomial-tail entropy bound (in base-2 bits):
for $2 m \le n$, $\sum_{k=0}^{m} \binom{n}{k} \le 2^{n\, h_2(m / n)}$. -/
theorem sum_choose_le_two_rpow_mul_realBinaryEntropyBits {n m : ℕ} (hm : 2 * m ≤ n) :
    (∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ)) ≤
      (2 : ℝ) ^ ((n : ℝ) * realBinaryEntropyBits ((m : ℝ) / n)) := by
  have h := sum_choose_le_exp_mul_realBinaryEntropy hm
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), realBinaryEntropyBits_def]
  have heq : Real.log 2 * ((n : ℝ) * (realBinaryEntropy ((m : ℝ) / n) / Real.log 2)) =
      (n : ℝ) * realBinaryEntropy ((m : ℝ) / n) := by
    field_simp [hlog2]
  rw [heq]
  exact h

/-- Non-vacuity witness: at $p = 1/4$, binary entropy satisfies strict monotonicity
$0 < h(1/4) < h(1/2) = \log 2$ and the quadratic bounds hold strictly non-trivially, and for
$(n, m) = (4, 1)$ the binomial tail $\sum_{k \le 1} \binom{4}{k} = 5$ is bounded by
$\exp(4\, h(1/4))$. -/
example :
    ∃ p ∈ Set.Ioo (0 : ℝ) (1 / 2),
      0 < realBinaryEntropy p ∧
      realBinaryEntropy p < Real.log 2 ∧
      4 * p * (1 - p) ≤ realBinaryEntropyBits p ∧
      realBinaryEntropy p ≤ Real.log 2 - 2 * (p - 1 / 2) ^ 2 ∧
      (5 : ℝ) ≤ Real.exp (4 * realBinaryEntropy p) := by
  refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact realBinaryEntropy_pos (by norm_num) (by norm_num)
  · rw [← realBinaryEntropy_half]
    exact strictMonoOn_realBinaryEntropy ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num)
  · exact four_mul_self_mul_one_sub_le_realBinaryEntropyBits (by norm_num) (by norm_num)
  · exact realBinaryEntropy_le_log_two_sub_two_mul_sq (by norm_num) (by norm_num)
  · have h := sum_choose_le_exp_mul_realBinaryEntropy (n := 4) (m := 1) (by omega)
    have hsum : (∑ k ∈ Finset.range 2, ((4 : ℕ).choose k : ℝ)) = 5 := by
      simp [Finset.sum_range_succ]; norm_num
    simpa [hsum] using h

end BinomialTail

end InformationTheory

end
