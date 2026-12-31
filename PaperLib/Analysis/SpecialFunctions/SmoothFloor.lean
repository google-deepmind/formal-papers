/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Smooth Heaviside and Smooth Floor Approximations

This module develops the double-exponential smooth Heaviside approximation `Real.smoothHeaviside`
and the truncated smooth floor approximation `Real.smoothFloor`:

1. **Smooth Heaviside (`Real.smoothHeaviside`)**: the real-analytic Gumbel-type transition
   $h(x) = \exp(-e^{-x})$ on $\mathbb{R}$, together with its origin value $h(0) = e^{-1}$, strict
   range bounds $0 < h(x) < 1$, strict monotonicity, positive derivative $h'(x) = h(x)e^{-x}$,
   $C^\omega$ smoothness (`ContDiff ℝ ⊤`), asymptotic limits $1$ at $+\infty$ and $0$ at $-\infty$,
   and sharp exponential tail and derivative decay estimates $1 - e^{-x} < h(x) < e^x$ and
   $h'(x) < e^{-|x|}$.
2. **Smooth floor (`Real.smoothFloor`)**: the truncated sum
   $F_{\tau, a, b}(x) = a + \sum_{q \in [a + 1, b) \cap \mathbb{Z}} h(\tau(x - q))$ over integer
   thresholds. The sum is constant when $b \le a + 1$, lies in $(a, b - 1)$ when $a + 2 \le b$,
   and lies in $[a, b]$ when $a < b$. It is $C^\omega$ for all parameters, nondecreasing for
   $\tau \ge 0$, and strictly increasing and nonconstant on every unit interval when
   $\tau > 0$ and $a + 2 \le b$. Pointwise convergence to $\lfloor x \rfloor$ as
   $\tau \to \infty$ holds for noninteger $x \in [a, b)$, with limit $q - 1 + e^{-1}$ at
   interior integers $a < q < b$. The module also gives exponential derivative decay and
   non-integrality under the stated hypotheses, with counterexamples to the nonconstancy and
   non-integrality claims in Bouchet–Audet–Bourdin (arXiv:2112.00413), Remark 3.1,
   under the original range $a < b$, $\tau > 0$.

## Main declarations

* `Real.smoothHeaviside`, `Real.smoothHeaviside_def`, `Real.smoothHeaviside_apply`,
  `Real.smoothHeaviside_zero`: definition, unfolding lemmas, and origin evaluation $e^{-1}$.
* `Real.smoothHeaviside_pos`, `Real.smoothHeaviside_lt_one`, `Real.smoothHeaviside_mem_Ioo`,
  `Real.strictMono_smoothHeaviside`, `Real.monotone_smoothHeaviside`: range in $(0, 1)$ and
  global monotonicity.
* `Real.hasDerivAt_smoothHeaviside`, `Real.deriv_smoothHeaviside`,
  `Real.deriv_smoothHeaviside_pos`, `Real.contDiff_smoothHeaviside`,
  `Real.continuous_smoothHeaviside`, `Real.differentiable_smoothHeaviside`: derivative formula,
  strict positivity of the derivative, and global $C^\omega$ smoothness.
* `Real.tendsto_smoothHeaviside_atTop`, `Real.tendsto_smoothHeaviside_atBot`: limits at $\pm\infty$.
* `Real.one_sub_exp_neg_lt_smoothHeaviside`, `Real.one_sub_exp_neg_le_smoothHeaviside`,
  `Real.smoothHeaviside_lt_exp`, `Real.deriv_smoothHeaviside_lt_exp_neg_abs`: sharp exponential
  tail and derivative decay inequalities.
* `Real.smoothFloor`, `Real.smoothFloor_def`, `Real.smoothFloor_apply`, `Real.smoothFloor_of_le`,
  `Real.smoothFloor_of_succ`: truncated smooth floor definition and degenerate interval reductions.
* `Real.smoothFloor_mem_Ioo`, `Real.smoothFloor_mem_Icc`: open and closed range bounds.
* `Real.contDiff_smoothFloor`, `Real.continuous_smoothFloor`, `Real.differentiable_smoothFloor`,
  `Real.hasDerivAt_smoothFloor`, `Real.deriv_smoothFloor`, `Real.deriv_smoothFloor_nonneg`,
  `Real.deriv_smoothFloor_pos`, `Real.strictMono_smoothFloor`, `Real.monotone_smoothFloor`,
  `Real.not_constOn_Ico_smoothFloor`: global $C^\omega$ smoothness, calculus, monotonicity, and
  failure of constancy on unit intervals $[q, q + 1)$ when $\tau > 0$ and $a + 2 \le b$.
* `Real.abs_deriv_smoothFloor_le`: exponential derivative bound away from integer thresholds.
* `Real.tendsto_smoothFloor_atTop_of_not_int`, `Real.tendsto_smoothFloor_atTop_int`: pointwise
  limits as $\tau \to \infty$ for noninteger $x \in [a, b)$ and at interior integer points.
* `Real.smoothFloor_not_mem_range_int_of_two`,
  `Real.smoothFloor_int_not_mem_range_int_of_exp_le`: non-integrality theorems.
* `Real.smoothFloor_succ_const_and_int`, `Real.exists_tau_smoothFloor_zero_three_eq_one`:
  sharpness counterexamples for interval length and exponential threshold.

## References

* P. -Y. Bouchet, C. Audet, L. Bourdin, *A derivative-free approach to optimal control problems
  with piecewise constant Mayer cost function*, arXiv:2112.00413 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private Arithmetic and Filter Helpers -/

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma two_mul_lt_exp {t : ℝ} (ht : 0 < t) : 2 * t < Real.exp t := by
  have h1 : t ≤ Real.exp (t - 1) := by
    linarith [Real.add_one_le_exp (t - 1)]
  have h2 : t * Real.exp 1 ≤ Real.exp t := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos 1).le
    rwa [Real.exp_sub, div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at hmul
  have h3 : 2 * t < t * Real.exp 1 := by
    nlinarith [two_lt_exp_one]
  exact h3.trans_le h2

private lemma card_Ico_cast_real {m n : ℤ} (hmn : m ≤ n) :
    ((Finset.Ico m n).card : ℝ) = (n : ℝ) - (m : ℝ) := by
  rw [Int.card_Ico]
  have hnn : (0 : ℤ) ≤ n - m := by omega
  have hcast : ((n - m).toNat : ℤ) = n - m := Int.toNat_of_nonneg hnn
  have hr : (((n - m).toNat : ℤ) : ℝ) = ((n - m : ℤ) : ℝ) := by exact_mod_cast hcast
  push_cast at hr
  linarith

private lemma not_mem_range_int_of_mem_Ioo {m : ℤ} {y : ℝ}
    (hy : y ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1)) :
    y ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨k, rfl⟩
  have h1 : m < k := Int.cast_lt.mp hy.1
  have h2 : k < m + 1 := Int.cast_lt.mp (by push_cast; exact hy.2)
  omega

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun τ ↦ ∑ i ∈ s, f i τ) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Double-Exponential Smooth Heaviside Approximation -/

/-- The smooth Heaviside (Gumbel-type) transition function `x ↦ Real.exp (-Real.exp (-x))`. -/
noncomputable def smoothHeaviside (x : ℝ) : ℝ :=
  Real.exp (-Real.exp (-x))

/-- Definitional unfolding of `Real.smoothHeaviside`. -/
theorem smoothHeaviside_def (x : ℝ) :
    smoothHeaviside x = Real.exp (-Real.exp (-x)) := rfl

/-- Evaluation formula for `Real.smoothHeaviside`. -/
@[simp, grind =]
theorem smoothHeaviside_apply (x : ℝ) :
    smoothHeaviside x = Real.exp (-Real.exp (-x)) := rfl

/-- Value of `Real.smoothHeaviside` at the origin: `Real.exp (-1)`. -/
theorem smoothHeaviside_zero : smoothHeaviside 0 = Real.exp (-1) := by
  simp

/-- `Real.smoothHeaviside` is strictly positive everywhere on `ℝ`. -/
theorem smoothHeaviside_pos (x : ℝ) : 0 < smoothHeaviside x := by
  rw [smoothHeaviside_apply]
  exact Real.exp_pos _

/-- `Real.smoothHeaviside` is strictly bounded above by `1` everywhere on `ℝ`. -/
theorem smoothHeaviside_lt_one (x : ℝ) : smoothHeaviside x < 1 := by
  rw [smoothHeaviside_apply, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (Real.exp_pos (-x)))

/-- `Real.smoothHeaviside x` lies in the open unit interval `(0, 1)` for every `x : ℝ`. -/
theorem smoothHeaviside_mem_Ioo (x : ℝ) : smoothHeaviside x ∈ Set.Ioo 0 1 :=
  ⟨smoothHeaviside_pos x, smoothHeaviside_lt_one x⟩

/-- `Real.smoothHeaviside` is strictly increasing on `ℝ`. -/
theorem strictMono_smoothHeaviside : StrictMono smoothHeaviside := by
  intro x y hxy
  rw [smoothHeaviside_apply, smoothHeaviside_apply]
  exact Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hxy)))

/-- `Real.smoothHeaviside` is monotone increasing on `ℝ`. -/
theorem monotone_smoothHeaviside : Monotone smoothHeaviside :=
  strictMono_smoothHeaviside.monotone

/-- `Real.smoothHeaviside` is differentiable at every `x : ℝ` with derivative
`smoothHeaviside x * Real.exp (-x)`. -/
theorem hasDerivAt_smoothHeaviside (x : ℝ) :
    HasDerivAt smoothHeaviside (smoothHeaviside x * Real.exp (-x)) x := by
  have hfun : smoothHeaviside = fun t : ℝ ↦ Real.exp (-Real.exp (-t)) :=
    funext smoothHeaviside_apply
  rw [hfun]
  convert (hasDerivAt_id x).neg.exp.neg.exp using 1
  · funext t
    simp
  · simp only [Pi.neg_apply, id_eq]
    ring

/-- Pointwise derivative formula for `Real.smoothHeaviside`. -/
theorem deriv_smoothHeaviside (x : ℝ) :
    deriv smoothHeaviside x = smoothHeaviside x * Real.exp (-x) :=
  (hasDerivAt_smoothHeaviside x).deriv

/-- The derivative of `Real.smoothHeaviside` is strictly positive everywhere on `ℝ`. -/
theorem deriv_smoothHeaviside_pos (x : ℝ) : 0 < deriv smoothHeaviside x := by
  rw [deriv_smoothHeaviside]
  exact mul_pos (smoothHeaviside_pos x) (Real.exp_pos (-x))

/-- `Real.smoothHeaviside` is globally real-analytic (`ContDiff ℝ ⊤`) on `ℝ`. -/
theorem contDiff_smoothHeaviside : ContDiff ℝ ⊤ smoothHeaviside := by
  have hfun : smoothHeaviside = fun t : ℝ ↦ Real.exp (-Real.exp (-t)) :=
    funext smoothHeaviside_apply
  rw [hfun]
  exact contDiff_id.neg.exp.neg.exp

/-- `Real.smoothHeaviside` is globally continuous on `ℝ`. -/
theorem continuous_smoothHeaviside : Continuous smoothHeaviside :=
  contDiff_smoothHeaviside.continuous

/-- `Real.smoothHeaviside` is globally differentiable on `ℝ`. -/
theorem differentiable_smoothHeaviside : Differentiable ℝ smoothHeaviside :=
  fun x ↦ (hasDerivAt_smoothHeaviside x).differentiableAt

/-- As `x → +∞`, `Real.smoothHeaviside x` tends to `1`. -/
theorem tendsto_smoothHeaviside_atTop : Tendsto smoothHeaviside atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ -Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have hfun : smoothHeaviside = fun x : ℝ ↦ Real.exp (-Real.exp (-x)) :=
    funext smoothHeaviside_apply
  rw [hfun]
  have h2 := Real.continuous_exp.continuousAt.tendsto.comp h1
  simpa [Function.comp_def] using h2

/-- As `x → -∞`, `Real.smoothHeaviside x` tends to `0`. -/
theorem tendsto_smoothHeaviside_atBot : Tendsto smoothHeaviside atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ -Real.exp (-x)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  have hfun : smoothHeaviside = fun x : ℝ ↦ Real.exp (-Real.exp (-x)) :=
    funext smoothHeaviside_apply
  rw [hfun]
  exact Real.tendsto_exp_atBot.comp h1

/-- Strict exponential lower bound `1 - Real.exp (-x) < Real.smoothHeaviside x` for all `x : ℝ`
(nontrivial and positive when `0 < x`). -/
theorem one_sub_exp_neg_lt_smoothHeaviside (x : ℝ) :
    1 - Real.exp (-x) < smoothHeaviside x := by
  rw [smoothHeaviside_apply]
  have hne : -Real.exp (-x) ≠ 0 := neg_ne_zero.mpr (Real.exp_pos (-x)).ne'
  linarith [Real.add_one_lt_exp hne]

/-- Exponential lower bound `1 - Real.exp (-x) ≤ Real.smoothHeaviside x` for all `x : ℝ`. -/
theorem one_sub_exp_neg_le_smoothHeaviside (x : ℝ) :
    1 - Real.exp (-x) ≤ smoothHeaviside x :=
  (one_sub_exp_neg_lt_smoothHeaviside x).le

/-- Strict exponential upper bound `Real.smoothHeaviside x < Real.exp x` for all `x : ℝ`
(giving exponential decay as `x → -∞`). -/
theorem smoothHeaviside_lt_exp (x : ℝ) : smoothHeaviside x < Real.exp x := by
  rw [smoothHeaviside_apply]
  exact Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (-x)])

/-- Sharp exponential derivative bound `deriv Real.smoothHeaviside x < Real.exp (-|x|)` for all
`x : ℝ`. -/
theorem deriv_smoothHeaviside_lt_exp_neg_abs (x : ℝ) :
    deriv smoothHeaviside x < Real.exp (-|x|) := by
  rw [deriv_smoothHeaviside]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    simpa only [one_mul] using
      mul_lt_mul_of_pos_right (smoothHeaviside_lt_one x) (Real.exp_pos (-x))
  · rw [abs_of_nonpos hx, neg_neg]
    rcases hx.eq_or_lt with rfl | hlt
    · simp only [neg_zero, Real.exp_zero, mul_one]
      exact smoothHeaviside_lt_one 0
    · have hexp : 2 * (-x) < Real.exp (-x) := two_mul_lt_exp (neg_pos.mpr hlt)
      have h1 : smoothHeaviside x < Real.exp (2 * x) := by
        rw [smoothHeaviside_apply]
        exact Real.exp_lt_exp.mpr (by linarith)
      calc
        smoothHeaviside x * Real.exp (-x)
            < Real.exp (2 * x) * Real.exp (-x) :=
          mul_lt_mul_of_pos_right h1 (Real.exp_pos (-x))
        _ = Real.exp x := by rw [← Real.exp_add]; ring_nf

/-! ### Truncated Smooth Floor Approximation -/

/-- The truncated smooth floor approximation on `[a, b)` with sharpness parameter `τ`:
`smoothFloor τ a b x = a + ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (x - q))`. -/
noncomputable def smoothFloor (τ : ℝ) (a b : ℤ) (x : ℝ) : ℝ :=
  (a : ℝ) + ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (x - (q : ℝ)))

/-- Definitional unfolding of `Real.smoothFloor`. -/
theorem smoothFloor_def (τ : ℝ) (a b : ℤ) (x : ℝ) :
    smoothFloor τ a b x =
      (a : ℝ) + ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (x - (q : ℝ))) := rfl

/-- Evaluation formula for `Real.smoothFloor`. -/
@[simp, grind =]
theorem smoothFloor_apply (τ : ℝ) (a b : ℤ) (x : ℝ) :
    smoothFloor τ a b x =
      (a : ℝ) + ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (x - (q : ℝ))) := rfl

/-- Whenever `b ≤ a + 1`, the threshold set `Finset.Ico (a + 1) b` is empty and
`Real.smoothFloor τ a b x` reduces identically to `(a : ℝ)`. -/
theorem smoothFloor_of_le (τ : ℝ) {a b : ℤ} (h : b ≤ a + 1) (x : ℝ) :
    smoothFloor τ a b x = (a : ℝ) := by
  rw [smoothFloor_apply, Finset.Ico_eq_empty_of_le h, Finset.sum_empty, add_zero]

/-- On the single-integer interval `[a, a + 1)`, `Real.smoothFloor τ a (a + 1) x = (a : ℝ)`. -/
theorem smoothFloor_of_succ (τ : ℝ) (a : ℤ) (x : ℝ) :
    smoothFloor τ a (a + 1) x = (a : ℝ) :=
  smoothFloor_of_le τ le_rfl x

/-- Whenever `a + 2 ≤ b`, `Real.smoothFloor τ a b x` lies strictly in the open interval
`(a, b - 1)`. -/
theorem smoothFloor_mem_Ioo (τ : ℝ) {a b : ℤ} (hab : a + 2 ≤ b) (x : ℝ) :
    smoothFloor τ a b x ∈ Set.Ioo (a : ℝ) ((b : ℝ) - 1) := by
  have hne : (Finset.Ico (a + 1) b).Nonempty :=
    ⟨a + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hpos : 0 < ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (x - (q : ℝ))) :=
    Finset.sum_pos (fun q _ ↦ smoothHeaviside_pos _) hne
  have hlt : ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (x - (q : ℝ))) <
      ∑ _q ∈ Finset.Ico (a + 1) b, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne (fun q _ ↦ smoothHeaviside_lt_one _)
  have hcard : ((Finset.Ico (a + 1) b).card : ℝ) = (b : ℝ) - (a : ℝ) - 1 := by
    rw [card_Ico_cast_real (by omega)]
    push_cast
    ring
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hlt
  rw [smoothFloor_apply]
  exact ⟨by linarith, by linarith⟩

/-- Whenever `a < b`, `Real.smoothFloor τ a b x` lies in the closed interval `[a, b]`. -/
theorem smoothFloor_mem_Icc (τ : ℝ) {a b : ℤ} (hab : a < b) (x : ℝ) :
    smoothFloor τ a b x ∈ Set.Icc (a : ℝ) (b : ℝ) := by
  rcases eq_or_lt_of_le (by omega : a + 1 ≤ b) with h | h
  · rw [← h, smoothFloor_of_succ]
    exact ⟨le_rfl, by push_cast; linarith⟩
  · have hmem := smoothFloor_mem_Ioo τ (by omega : a + 2 ≤ b) x
    exact ⟨hmem.1.le, by linarith [hmem.2]⟩

/-- For all parameters `τ : ℝ` and `a b : ℤ`, `Real.smoothFloor τ a b` is globally real-analytic
(`ContDiff ℝ ⊤`). -/
theorem contDiff_smoothFloor (τ : ℝ) (a b : ℤ) : ContDiff ℝ ⊤ (smoothFloor τ a b) := by
  have hfun : smoothFloor τ a b =
      fun x : ℝ ↦ (a : ℝ) + ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (x - (q : ℝ))) :=
    funext (smoothFloor_apply τ a b)
  rw [hfun]
  refine contDiff_const.add (ContDiff.sum fun q _ ↦ ?_)
  exact contDiff_smoothHeaviside.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- `Real.smoothFloor τ a b` is globally continuous on `ℝ`. -/
theorem continuous_smoothFloor (τ : ℝ) (a b : ℤ) : Continuous (smoothFloor τ a b) :=
  (contDiff_smoothFloor τ a b).continuous

/-- `Real.smoothFloor τ a b` is globally differentiable on `ℝ`. -/
theorem differentiable_smoothFloor (τ : ℝ) (a b : ℤ) : Differentiable ℝ (smoothFloor τ a b) :=
  (contDiff_smoothFloor τ a b).differentiable (by simp)

/-- `Real.smoothFloor τ a b` is differentiable at every `x : ℝ` with explicit derivative sum. -/
theorem hasDerivAt_smoothFloor (τ : ℝ) (a b : ℤ) (x : ℝ) :
    HasDerivAt (smoothFloor τ a b)
      (∑ q ∈ Finset.Ico (a + 1) b,
        τ * (smoothHeaviside (τ * (x - (q : ℝ))) * Real.exp (-(τ * (x - (q : ℝ)))))) x := by
  have hfun : smoothFloor τ a b =
      fun t : ℝ ↦ (a : ℝ) + ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (t - (q : ℝ))) :=
    funext (smoothFloor_apply τ a b)
  rw [hfun]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (t - (q : ℝ))))
      (∑ q ∈ Finset.Ico (a + 1) b,
        τ * (smoothHeaviside (τ * (x - (q : ℝ))) * Real.exp (-(τ * (x - (q : ℝ)))))) x := by
    refine HasDerivAt.fun_sum fun q _ ↦ ?_
    have hcomp := (((hasDerivAt_id x).sub_const (q : ℝ)).const_mul τ).neg.exp.neg.exp
    convert hcomp using 1
    · funext t
      simp
    · simp only [Pi.neg_apply, id_eq, smoothHeaviside_apply]
      ring
  simpa using hsum.const_add (a : ℝ)

/-- Pointwise derivative formula for `Real.smoothFloor τ a b`. -/
theorem deriv_smoothFloor (τ : ℝ) (a b : ℤ) (x : ℝ) :
    deriv (smoothFloor τ a b) x =
      ∑ q ∈ Finset.Ico (a + 1) b,
        τ * (smoothHeaviside (τ * (x - (q : ℝ))) * Real.exp (-(τ * (x - (q : ℝ))))) :=
  (hasDerivAt_smoothFloor τ a b x).deriv

/-- When `0 ≤ τ`, `deriv (Real.smoothFloor τ a b) x ≥ 0` everywhere on `ℝ`. -/
theorem deriv_smoothFloor_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (a b : ℤ) (x : ℝ) :
    0 ≤ deriv (smoothFloor τ a b) x := by
  rw [deriv_smoothFloor]
  exact Finset.sum_nonneg fun q _ ↦
    mul_nonneg hτ (mul_nonneg (smoothHeaviside_pos _).le (Real.exp_pos _).le)

/-- When `0 < τ` and `a + 2 ≤ b`, `deriv (Real.smoothFloor τ a b) x > 0` everywhere on `ℝ`. -/
theorem deriv_smoothFloor_pos {τ : ℝ} (hτ : 0 < τ) {a b : ℤ} (hab : a + 2 ≤ b) (x : ℝ) :
    0 < deriv (smoothFloor τ a b) x := by
  rw [deriv_smoothFloor]
  refine Finset.sum_pos (fun q _ ↦ ?_) ⟨a + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  exact mul_pos hτ (mul_pos (smoothHeaviside_pos _) (Real.exp_pos _))

/-- When `0 ≤ τ`, `Real.smoothFloor τ a b` is monotone increasing on `ℝ`. -/
theorem monotone_smoothFloor {τ : ℝ} (hτ : 0 ≤ τ) (a b : ℤ) : Monotone (smoothFloor τ a b) := by
  intro x y hxy
  rw [smoothFloor_apply, smoothFloor_apply]
  refine add_le_add_right (Finset.sum_le_sum fun q _ ↦ ?_) (a : ℝ)
  exact monotone_smoothHeaviside (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) hτ)

/-- When `0 < τ` and `a + 2 ≤ b`, `Real.smoothFloor τ a b` is strictly increasing on `ℝ`. -/
theorem strictMono_smoothFloor {τ : ℝ} (hτ : 0 < τ) {a b : ℤ} (hab : a + 2 ≤ b) :
    StrictMono (smoothFloor τ a b) := by
  intro x y hxy
  rw [smoothFloor_apply, smoothFloor_apply]
  refine add_lt_add_right ?_ (a : ℝ)
  refine Finset.sum_lt_sum_of_nonempty ⟨a + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩ ?_
  intro q _
  exact strictMono_smoothHeaviside (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hτ)

/-- For `0 < τ` and `a + 2 ≤ b`, `Real.smoothFloor τ a b` is never constant on any half-open
unit interval `[q, q + 1)` (`q : ℤ`). -/
theorem not_constOn_Ico_smoothFloor {τ : ℝ} (hτ : 0 < τ) {a b : ℤ} (hab : a + 2 ≤ b) (q : ℤ) :
    ¬ ∃ c : ℝ, ∀ x ∈ Set.Ico (q : ℝ) ((q : ℝ) + 1), smoothFloor τ a b x = c := by
  rintro ⟨c, hc⟩
  have h1 : (q : ℝ) ∈ Set.Ico (q : ℝ) ((q : ℝ) + 1) := ⟨le_rfl, by linarith⟩
  have h2 : (q : ℝ) + 1 / 2 ∈ Set.Ico (q : ℝ) ((q : ℝ) + 1) := ⟨by linarith, by linarith⟩
  have hlt : smoothFloor τ a b (q : ℝ) < smoothFloor τ a b ((q : ℝ) + 1 / 2) :=
    strictMono_smoothFloor hτ hab (by linarith)
  rw [hc _ h1, hc _ h2] at hlt
  exact lt_irrefl c hlt

/-- Quantitative derivative decay away from integer thresholds: if `0 ≤ τ` and `|x - q| ≥ δ`
for all `q ∈ Finset.Ico (a + 1) b`, then
`|deriv (smoothFloor τ a b) x| ≤ ((Finset.Ico (a + 1) b).card : ℝ) * (τ * Real.exp (-τ * δ))`. -/
theorem abs_deriv_smoothFloor_le {τ : ℝ} (hτ : 0 ≤ τ) {a b : ℤ} {x δ : ℝ}
    (hdist : ∀ q ∈ Finset.Ico (a + 1) b, δ ≤ |x - (q : ℝ)|) :
    |deriv (smoothFloor τ a b) x| ≤
      ((Finset.Ico (a + 1) b).card : ℝ) * (τ * Real.exp (-τ * δ)) := by
  rw [abs_of_nonneg (deriv_smoothFloor_nonneg hτ a b x), deriv_smoothFloor]
  have hterm : ∀ q ∈ Finset.Ico (a + 1) b,
      τ * (smoothHeaviside (τ * (x - (q : ℝ))) * Real.exp (-(τ * (x - (q : ℝ))))) ≤
        τ * Real.exp (-τ * δ) := by
    intro q hq
    have h1 : smoothHeaviside (τ * (x - (q : ℝ))) * Real.exp (-(τ * (x - (q : ℝ)))) <
        Real.exp (-|τ * (x - (q : ℝ))|) := by
      rw [← deriv_smoothHeaviside]
      exact deriv_smoothHeaviside_lt_exp_neg_abs (τ * (x - (q : ℝ)))
    have h2 : τ * δ ≤ |τ * (x - (q : ℝ))| := by
      rw [abs_mul, abs_of_nonneg hτ]
      exact mul_le_mul_of_nonneg_left (hdist q hq) hτ
    have h3 : Real.exp (-|τ * (x - (q : ℝ))|) ≤ Real.exp (-τ * δ) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left (h1.le.trans h3) hτ
  calc
    ∑ q ∈ Finset.Ico (a + 1) b,
        τ * (smoothHeaviside (τ * (x - (q : ℝ))) * Real.exp (-(τ * (x - (q : ℝ)))))
        ≤ ∑ _q ∈ Finset.Ico (a + 1) b, τ * Real.exp (-τ * δ) := Finset.sum_le_sum hterm
    _ = ((Finset.Ico (a + 1) b).card : ℝ) * (τ * Real.exp (-τ * δ)) := by
      simp [nsmul_eq_mul]

/-- Pointwise convergence of `Real.smoothFloor τ a b x` to `(⌊x⌋ : ℝ)` as `τ → ∞` for any
non-integer `x ∈ [a, b)`. -/
theorem tendsto_smoothFloor_atTop_of_not_int {a b : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (a : ℝ) (b : ℝ)) (hx_int : x ∉ Set.range (Int.cast : ℤ → ℝ)) :
    Tendsto (fun τ ↦ smoothFloor τ a b x) atTop (𝓝 (⌊x⌋ : ℝ)) := by
  classical
  set k : ℤ := ⌊x⌋
  have hak : a ≤ k := Int.le_floor.mpr hx.1
  have hkb : k < b := Int.cast_lt.mp ((Int.floor_le x).trans_lt hx.2)
  have hkx : (k : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hx_int ⟨k, heq⟩
  have hlim : Tendsto
      (fun τ : ℝ ↦ (a : ℝ) + ∑ q ∈ Finset.Ico (a + 1) b, smoothHeaviside (τ * (x - (q : ℝ))))
      atTop (𝓝 ((a : ℝ) + ∑ q ∈ Finset.Ico (a + 1) b, if q ≤ k then (1 : ℝ) else 0)) := by
    refine tendsto_const_nhds.add (tendsto_finset_sum_real _ fun q _ ↦ ?_)
    by_cases hqk : q ≤ k
    · simp only [hqk, ↓reduceIte]
      have hpos : 0 < x - (q : ℝ) := by
        have hqk' : (q : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hqk
        linarith
      exact tendsto_smoothHeaviside_atTop.comp (tendsto_id.atTop_mul_const hpos)
    · simp only [hqk, ↓reduceIte]
      have hneg : x - (q : ℝ) < 0 := by
        have hqk' : (k : ℝ) + 1 ≤ (q : ℝ) := by
          have : k + 1 ≤ q := by omega
          exact_mod_cast this
        have hxk1 : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
        linarith
      exact tendsto_smoothHeaviside_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
  have hval : (a : ℝ) + ∑ q ∈ Finset.Ico (a + 1) b, (if q ≤ k then (1 : ℝ) else 0) = (k : ℝ) := by
    have hfilter : (Finset.Ico (a + 1) b).filter (· ≤ k) = Finset.Ico (a + 1) (k + 1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      hfilter, card_Ico_cast_real (by omega)]
    push_cast
    ring
  simpa only [smoothFloor_apply, hval] using hlim

/-- Pointwise convergence of `Real.smoothFloor τ a b q` to `(q : ℝ) - 1 + Real.exp (-1)` as
`τ → ∞` at every interior integer `q ∈ Finset.Ico (a + 1) b`. -/
theorem tendsto_smoothFloor_atTop_int {a b q : ℤ} (hq : q ∈ Finset.Ico (a + 1) b) :
    Tendsto (fun τ ↦ smoothFloor τ a b (q : ℝ)) atTop (𝓝 ((q : ℝ) - 1 + Real.exp (-1))) := by
  classical
  obtain ⟨haq, hqb⟩ := Finset.mem_Ico.mp hq
  have hlim : Tendsto
      (fun τ : ℝ ↦ (a : ℝ) + ∑ q' ∈ Finset.Ico (a + 1) b,
        smoothHeaviside (τ * ((q : ℝ) - (q' : ℝ))))
      atTop (𝓝 ((a : ℝ) + ∑ q' ∈ Finset.Ico (a + 1) b,
        if q' < q then (1 : ℝ) else if q' = q then Real.exp (-1) else 0)) := by
    refine tendsto_const_nhds.add (tendsto_finset_sum_real _ fun q' _ ↦ ?_)
    rcases lt_trichotomy q' q with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte]
      have hpos : 0 < (q : ℝ) - (q' : ℝ) := sub_pos.mpr (Int.cast_lt.mpr hlt)
      exact tendsto_smoothHeaviside_atTop.comp (tendsto_id.atTop_mul_const hpos)
    · simp only [heq, lt_self_iff_false, ↓reduceIte, sub_self, mul_zero, smoothHeaviside_zero]
      exact tendsto_const_nhds
    · simp only [hgt.not_gt, ↓reduceIte, hgt.ne']
      have hneg : (q : ℝ) - (q' : ℝ) < 0 := sub_neg.mpr (Int.cast_lt.mpr hgt)
      exact tendsto_smoothHeaviside_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
  have hsplit : (∑ q' ∈ Finset.Ico (a + 1) b,
        if q' < q then (1 : ℝ) else if q' = q then Real.exp (-1) else 0) =
      (∑ q' ∈ Finset.Ico (a + 1) b, if q' < q then (1 : ℝ) else 0) +
        ∑ q' ∈ Finset.Ico (a + 1) b, if q' = q then Real.exp (-1) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rcases lt_trichotomy q' q with hlt | heq | hgt
    · simp [hlt, hlt.ne]
    · simp [heq]
    · simp [hgt.not_gt, hgt.ne']
  have hfilter : (Finset.Ico (a + 1) b).filter (· < q) = Finset.Ico (a + 1) q := by
    ext q'
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  have heq_sum : (∑ q' ∈ Finset.Ico (a + 1) b, if q' = q then Real.exp (-1) else 0) =
      Real.exp (-1) := by
    simp [hq]
  have hval : (a : ℝ) + (∑ q' ∈ Finset.Ico (a + 1) b,
        if q' < q then (1 : ℝ) else if q' = q then Real.exp (-1) else 0) =
      (q : ℝ) - 1 + Real.exp (-1) := by
    rw [hsplit, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, hfilter, card_Ico_cast_real haq, heq_sum]
    push_cast
    ring
  simpa only [smoothFloor_apply, hval] using hlim

/-- When `b = a + 2`, `Real.smoothFloor τ a (a + 2) x` never attains an integer value for any
`τ, x : ℝ`. -/
theorem smoothFloor_not_mem_range_int_of_two (τ : ℝ) (a : ℤ) (x : ℝ) :
    smoothFloor τ a (a + 2) x ∉ Set.range (Int.cast : ℤ → ℝ) := by
  have hmem := smoothFloor_mem_Ioo τ (by omega : a + 2 ≤ a + 2) x
  have hmem' : smoothFloor τ a (a + 2) x ∈ Set.Ioo (a : ℝ) ((a : ℝ) + 1) := by
    refine ⟨hmem.1, ?_⟩
    push_cast at hmem
    linarith [hmem.2]
  exact not_mem_range_int_of_mem_Ioo hmem'

/-- Under the exponential threshold `((Finset.Ico (a + 1) b).card : ℝ) * Real.exp (-τ) ≤
Real.exp (-1)` with `a + 2 ≤ b` and `0 < τ`, `Real.smoothFloor τ a b (k : ℝ)` is never an
integer for any `k : ℤ`. -/
theorem smoothFloor_int_not_mem_range_int_of_exp_le {τ : ℝ} (hτ : 0 < τ) {a b : ℤ}
    (hab : a + 2 ≤ b)
    (hexp : ((Finset.Ico (a + 1) b).card : ℝ) * Real.exp (-τ) ≤ Real.exp (-1)) (k : ℤ) :
    smoothFloor τ a b (k : ℝ) ∉ Set.range (Int.cast : ℤ → ℝ) := by
  classical
  set S : Finset ℤ := Finset.Ico (a + 1) b
  have hne : S.Nonempty := ⟨a + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hexp_lt_one : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hub_gt : ∀ {q : ℤ}, k < q → smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) < Real.exp (-τ) := by
    intro q hkq
    have hle : (k : ℝ) - (q : ℝ) ≤ -1 := by
      have : k + 1 ≤ q := by omega
      have hcast : (k : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast this
      linarith
    have hmul : τ * ((k : ℝ) - (q : ℝ)) ≤ -τ := by nlinarith [hτ]
    exact (smoothHeaviside_lt_exp _).trans_le (Real.exp_le_exp.mpr hmul)
  have hub_lt :
      ∀ {q : ℤ}, q < k → 1 - smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) < Real.exp (-τ) := by
    intro q hqk
    have hge : 1 ≤ (k : ℝ) - (q : ℝ) := by
      have : q + 1 ≤ k := by omega
      have hcast : (q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hmul : τ ≤ τ * ((k : ℝ) - (q : ℝ)) := by nlinarith [hτ]
    have hlow : 1 - Real.exp (-(τ * ((k : ℝ) - (q : ℝ)))) <
        smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) :=
      one_sub_exp_neg_lt_smoothHeaviside _
    have hexp_le : Real.exp (-(τ * ((k : ℝ) - (q : ℝ)))) ≤ Real.exp (-τ) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  rcases le_or_gt k a with hka | hak
  · have hpos : 0 < ∑ q ∈ S, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) :=
      Finset.sum_pos (fun q _ ↦ smoothHeaviside_pos _) hne
    have hlt : ∑ q ∈ S, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) <
        ∑ _q ∈ S, Real.exp (-τ) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun q hq ↦ ?_
      have hqa : a + 1 ≤ q := (Finset.mem_Ico.mp hq).1
      exact hub_gt (by omega)
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    have hmem : smoothFloor τ a b (k : ℝ) ∈ Set.Ioo (a : ℝ) ((a : ℝ) + 1) := by
      rw [smoothFloor_apply]
      exact ⟨by linarith, by linarith⟩
    exact not_mem_range_int_of_mem_Ioo hmem
  · rcases le_or_gt b k with hbk | hkb
    · have hpos : 0 < ∑ q ∈ S, (1 - smoothHeaviside (τ * ((k : ℝ) - (q : ℝ)))) :=
        Finset.sum_pos (fun q _ ↦ sub_pos.mpr (smoothHeaviside_lt_one _)) hne
      have hlt : ∑ q ∈ S, (1 - smoothHeaviside (τ * ((k : ℝ) - (q : ℝ)))) <
          ∑ _q ∈ S, Real.exp (-τ) := by
        refine Finset.sum_lt_sum_of_nonempty hne fun q hq ↦ ?_
        have hqb : q < b := (Finset.mem_Ico.mp hq).2
        exact hub_lt (by omega)
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hpos hlt
      have hcard : (S.card : ℝ) = (b : ℝ) - (a : ℝ) - 1 := by
        rw [card_Ico_cast_real (by omega)]
        push_cast
        ring
      have hmem : smoothFloor τ a b (k : ℝ) ∈
          Set.Ioo (((b - 2 : ℤ) : ℝ)) (((b - 2 : ℤ) : ℝ) + 1) := by
        rw [smoothFloor_apply]
        push_cast
        constructor <;> linarith
      exact not_mem_range_int_of_mem_Ioo hmem
    · have hkS : k ∈ S := Finset.mem_Ico.mpr ⟨by omega, hkb⟩
      set S_lt : Finset ℤ := S.filter (· < k)
      set S_gt : Finset ℤ := S.filter (k < ·)
      have hS_lt_eq : S_lt = Finset.Ico (a + 1) k := by
        ext q
        simp only [S_lt, S, Finset.mem_filter, Finset.mem_Ico]
        omega
      have hS_lt_card_lt : S_lt.card < S.card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
        have := hsub hkS
        simp [S_lt] at this
      have hS_gt_card_lt : S_gt.card < S.card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
        have := hsub hkS
        simp [S_gt] at this
      have hsum_eq : (∑ q ∈ S, if q = k then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) =
          Real.exp (-1) := by
        simp [hkS]
      have hsum_lt : (∑ q ∈ S, if q < k then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) =
          ∑ q ∈ S_lt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) := by
        simp [S_lt, Finset.sum_filter]
      have hsum_gt : (∑ q ∈ S, if k < q then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) =
          ∑ q ∈ S_gt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) := by
        simp [S_gt, Finset.sum_filter]
      have hsum_split : ∑ q ∈ S, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) =
          (∑ q ∈ S_lt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ)))) +
            Real.exp (-1) +
            ∑ q ∈ S_gt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) := by
        have hdecomp : ∀ q : ℤ, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) =
            (if q < k then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) +
              (if q = k then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) +
              (if k < q then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) := by
          intro q
          rcases lt_trichotomy q k with h1 | rfl | h2
          · simp [h1, h1.ne, h1.not_gt]
          · simp
          · simp [h2, h2.ne', h2.not_gt]
        calc
          ∑ q ∈ S, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ)))
              = ∑ q ∈ S, ((if q < k then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) +
                  (if q = k then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) +
                  (if k < q then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0)) :=
            Finset.sum_congr rfl fun q _ ↦ hdecomp q
          _ = (∑ q ∈ S, if q < k then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) +
                (∑ q ∈ S, if q = k then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) +
                (∑ q ∈ S, if k < q then smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) else 0) := by
            simp only [Finset.sum_add_distrib]
          _ = (∑ q ∈ S_lt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ)))) + Real.exp (-1) +
                ∑ q ∈ S_gt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) := by
            rw [hsum_lt, hsum_eq, hsum_gt]
      have h_lt_sum : (S_lt.card : ℝ) - ∑ q ∈ S_lt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) <
          Real.exp (-1) := by
        have hle : ∑ q ∈ S_lt, (1 - smoothHeaviside (τ * ((k : ℝ) - (q : ℝ)))) ≤
            ∑ _q ∈ S_lt, Real.exp (-τ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          exact (hub_lt (Finset.mem_filter.mp hq).2).le
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hle
        have hstrict : (S_lt.card : ℝ) * Real.exp (-τ) < (S.card : ℝ) * Real.exp (-τ) :=
          mul_lt_mul_of_pos_right (Int.cast_lt.mpr (by exact_mod_cast hS_lt_card_lt))
            (Real.exp_pos _)
        linarith
      have h_lt_nonneg : 0 ≤ (S_lt.card : ℝ) -
          ∑ q ∈ S_lt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) := by
        have hle : ∑ q ∈ S_lt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) ≤ ∑ _q ∈ S_lt, (1 : ℝ) :=
          Finset.sum_le_sum fun q _ ↦ (smoothHeaviside_lt_one _).le
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
        linarith
      have h_gt_nonneg : 0 ≤ ∑ q ∈ S_gt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) :=
        Finset.sum_nonneg fun q _ ↦ (smoothHeaviside_pos _).le
      have h_gt_sum : ∑ q ∈ S_gt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) < Real.exp (-1) := by
        have hle : ∑ q ∈ S_gt, smoothHeaviside (τ * ((k : ℝ) - (q : ℝ))) ≤
            ∑ _q ∈ S_gt, Real.exp (-τ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          exact (hub_gt (Finset.mem_filter.mp hq).2).le
        simp only [Finset.sum_const, nsmul_eq_mul] at hle
        have hstrict : (S_gt.card : ℝ) * Real.exp (-τ) < (S.card : ℝ) * Real.exp (-τ) :=
          mul_lt_mul_of_pos_right (Int.cast_lt.mpr (by exact_mod_cast hS_gt_card_lt))
            (Real.exp_pos _)
        linarith
      have hS_lt_card : (S_lt.card : ℝ) = (k : ℝ) - (a : ℝ) - 1 := by
        rw [hS_lt_eq, card_Ico_cast_real (by omega)]
        push_cast
        ring
      have htwo_exp : 2 * Real.exp (-1) < 1 := by
        have hmul := mul_lt_mul_of_pos_right two_lt_exp_one (Real.exp_pos (-1))
        rw [← Real.exp_add] at hmul
        simpa using hmul
      have hmem : smoothFloor τ a b (k : ℝ) ∈
          Set.Ioo (((k - 1 : ℤ) : ℝ)) (((k - 1 : ℤ) : ℝ) + 1) := by
        rw [smoothFloor_apply, hsum_split]
        push_cast
        constructor <;> linarith
      exact not_mem_range_int_of_mem_Ioo hmem

/-- Sharpness witness for `a + 2 ≤ b`: when `b = a + 1`, `Real.smoothFloor τ a (a + 1)` equals
the constant function `fun _ ↦ (a : ℝ)`, so it is constant on every unit interval `[q, q + 1)`
and takes integer values everywhere. -/
theorem smoothFloor_succ_const_and_int (τ : ℝ) (a : ℤ) :
    smoothFloor τ a (a + 1) = (fun _ ↦ (a : ℝ)) ∧
      (∀ q : ℤ, ∃ c : ℝ, ∀ x ∈ Set.Ico (q : ℝ) ((q : ℝ) + 1),
        smoothFloor τ a (a + 1) x = c) ∧
      ∀ x : ℝ, smoothFloor τ a (a + 1) x ∈ Set.range (Int.cast : ℤ → ℝ) := by
  have hfun : smoothFloor τ a (a + 1) = fun _ ↦ (a : ℝ) :=
    funext (smoothFloor_of_succ τ a)
  refine ⟨hfun, fun q ↦ ⟨(a : ℝ), fun x _ ↦ smoothFloor_of_succ τ a x⟩,
    fun x ↦ ⟨a, (smoothFloor_of_succ τ a x).symm⟩⟩

/-- Sharpness witness for the exponential threshold: at `a = 0`, `b = 3`, `k = 2`, there exists
`τ > 0` (namely `τ = -Real.log (-Real.log (1 - Real.exp (-1)))`) such that
`Real.smoothFloor τ 0 3 ((2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ)`. -/
theorem exists_tau_smoothFloor_zero_three_eq_one :
    ∃ τ : ℝ, 0 < τ ∧ smoothFloor τ 0 3 ((2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have htwo_exp : 2 * Real.exp (-1) < 1 := by
    have hmul := mul_lt_mul_of_pos_right two_lt_exp_one hexp_pos
    rw [← Real.exp_add] at hmul
    simpa using hmul
  have h1m_pos : 0 < 1 - Real.exp (-1) := by linarith
  have h1m_lt_one : 1 - Real.exp (-1) < 1 := by linarith
  have hexp_lt_1m : Real.exp (-1) < 1 - Real.exp (-1) := by linarith
  have hlog1_gt : -1 < Real.log (1 - Real.exp (-1)) := by
    simpa [Real.log_exp] using Real.log_lt_log hexp_pos hexp_lt_1m
  have hlog1_neg : Real.log (1 - Real.exp (-1)) < 0 := by
    simpa [Real.log_one] using Real.log_lt_log h1m_pos h1m_lt_one
  have hneg_log1_pos : 0 < -Real.log (1 - Real.exp (-1)) := by linarith
  have hneg_log1_lt_one : -Real.log (1 - Real.exp (-1)) < 1 := by linarith
  have hlog2_neg : Real.log (-Real.log (1 - Real.exp (-1))) < 0 := by
    simpa [Real.log_one] using Real.log_lt_log hneg_log1_pos hneg_log1_lt_one
  refine ⟨-Real.log (-Real.log (1 - Real.exp (-1))), by linarith, ?_⟩
  set τ : ℝ := -Real.log (-Real.log (1 - Real.exp (-1)))
  have hIco : Finset.Ico (0 + 1 : ℤ) 3 = ({1, 2} : Finset ℤ) := by decide
  rw [smoothFloor_apply, hIco, Finset.sum_pair (by decide)]
  have hτ_val : smoothHeaviside (τ * (((2 : ℤ) : ℝ) - ((1 : ℤ) : ℝ))) = 1 - Real.exp (-1) := by
    have hsub : ((2 : ℤ) : ℝ) - ((1 : ℤ) : ℝ) = 1 := by norm_num
    rw [hsub, mul_one, smoothHeaviside_apply]
    have hneg_τ : -τ = Real.log (-Real.log (1 - Real.exp (-1))) := by simp [τ]
    rw [hneg_τ, Real.exp_log hneg_log1_pos, neg_neg, Real.exp_log h1m_pos]
  have h0_val : smoothHeaviside (τ * (((2 : ℤ) : ℝ) - ((2 : ℤ) : ℝ))) = Real.exp (-1) := by
    simp
  rw [hτ_val, h0_val]
  norm_num

end Real

end
