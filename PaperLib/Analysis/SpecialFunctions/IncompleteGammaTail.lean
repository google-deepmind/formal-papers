module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Upper Incomplete Gamma Tail Bounds and Stretched-Exponential Integrals

This module establishes quantitative upper bounds for `Real.upperIncompleteGamma` ($\Gamma(a, x)$)
across all real shape parameters $a \in \mathbb{R}$ (the sub-unit shape bound for $a \le 1$,
Natalis's rational upper bound for $a \ge 1$ and $x > a - 1$, Gabcke's linear-shape bound for
$a \ge 1$ and $x \ge a$, and the unified $\max(a, 1)$ bound for $x \ge \max(a, 1)$), and applies
them to evaluate and bound tail integrals and infinite series of stretched-exponential profiles
$t \mapsto t^p \exp\bigl(-(t / A)^{1 / B}\bigr)$ on $(x, \infty)$.

## Main declarations

* `Real.upperIncompleteGamma_le_rpow_mul_exp_of_le_one`,
  `Real.upperIncompleteGamma_le_div_mul_rpow_mul_exp`,
  `Real.upperIncompleteGamma_le_mul_rpow_mul_exp`,
  `Real.upperIncompleteGamma_le_max_mul`:
  sub-unit shape bound, Natalis's rational upper bound, Gabcke's bound, and the unified
  $\max(a, 1)\, x^{a - 1} \mathrm{e}^{-x}$ upper bound on `Real.upperIncompleteGamma`.
* `Real.integrableOn_rpow_mul_exp_neg_div_rpow_Ioi`,
  `Real.integral_Ioi_rpow_mul_exp_neg_div_rpow`,
  `Real.integral_Ioi_rpow_mul_exp_neg_div_rpow_le`:
  integrability, exact incomplete-Gamma evaluation, and tail upper bound for stretched-exponential
  integrals $\int_x^\infty t^p \exp(-(t / A)^{1 / B})\,\mathrm{d}t$.
* `Real.strictAntiOn_rpow_mul_exp_neg_div_rpow`,
  `Real.antitoneOn_rpow_mul_exp_neg_div_rpow`:
  strict and non-strict antitonicity of $t \mapsto t^p \exp(-(t / A)^{1 / B})$ on
  $[A(p B)^B, \infty)$ for $p, A, B > 0$.
* `Real.summable_nat_rpow_mul_exp_neg_div_rpow`,
  `Real.summable_nat_add_rpow_mul_exp_neg_div_rpow`,
  `Real.summable_add_one_rpow_mul_exp_neg_div_rpow`,
  `Real.tsum_add_one_rpow_mul_exp_neg_div_rpow_le_integral`,
  `Real.tsum_nat_add_one_rpow_mul_exp_neg_div_rpow_le_integral`:
  summability and series-integral tail comparison for stretched-exponential sequences.
* `Real.rpow_mul_exp_neg_div_rpow_le`:
  exponential-power absorption trade-off for $y^u \exp(-(y / A)^{1 / B})$.
* `Real.upperIncompleteGamma_one_one_eq_max_bound`,
  `Real.upperIncompleteGamma_two_one_half_gt_gabcke`:
  concrete attainment and threshold sharpness witnesses.

## References

* David Krieg, Paweł Siedlecki, Mario Ullrich, Henryk Woźniakowski, *Exponential tractability of
  $L_2$-approximation with function values*, arXiv:2205.04141 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Natalis's rational upper bound, sub-unit shape bound, and Gabcke's bound -/

/-- Sub-unit shape upper bound on the upper incomplete Gamma function: for all `a ≤ 1` and
`0 < x`, `Γ(a, x) ≤ x ^ (a - 1) * exp (-x)`. -/
theorem upperIncompleteGamma_le_rpow_mul_exp_of_le_one {a x : ℝ} (ha : a ≤ 1) (hx : 0 < x) :
    upperIncompleteGamma a x ≤ x ^ (a - 1) * Real.exp (-x) := by
  rw [upperIncompleteGamma_eq_integral hx.le]
  have hexp : x ^ (a - 1) * Real.exp (-x) =
      ∫ t in Ioi x, x ^ (a - 1) * (t ^ ((1 : ℝ) - 1) * Real.exp (-t)) := by
    rw [integral_const_mul, ← upperIncompleteGamma_eq_integral hx.le,
      upperIncompleteGamma_one_left hx.le]
  rw [hexp]
  refine setIntegral_mono_on (integrableOn_rpow_mul_exp_neg_Ioi hx)
    ((integrableOn_rpow_mul_exp_neg_Ioi hx).const_mul (x ^ (a - 1))) measurableSet_Ioi
    fun t (ht : x < t) ↦ ?_
  have ht_one : t ^ ((1 : ℝ) - 1) = 1 := by norm_num
  rw [ht_one, one_mul]
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos hx ht.le (by linarith)) (exp_nonneg _)

/-- Natalis's rational upper bound on the upper incomplete Gamma function: for all `1 ≤ a` and
`a - 1 < x`, `Γ(a, x) ≤ (x / (x - a + 1)) * x ^ (a - 1) * exp (-x)`. -/
theorem upperIncompleteGamma_le_div_mul_rpow_mul_exp {a x : ℝ} (ha : 1 ≤ a) (hx : a - 1 < x) :
    upperIncompleteGamma a x ≤ x / (x - a + 1) * x ^ (a - 1) * Real.exp (-x) := by
  have hx0 : 0 < x := by linarith
  have hden : 0 < x - a + 1 := by linarith
  let c : ℝ := x / (x - a + 1)
  have hint1 : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) (Ioi x) :=
    integrableOn_rpow_mul_exp_neg_Ioi hx0
  have hint0 : IntegrableOn (fun t : ℝ ↦ t ^ (a - 2) * Real.exp (-t)) (Ioi x) := by
    simpa only [sub_sub, one_add_one_eq_two] using
      integrableOn_rpow_mul_exp_neg_Ioi (s := a - 1) hx0
  let F' : ℝ → ℝ := fun t ↦
    c * (t ^ (a - 1) * Real.exp (-t)) - c * (a - 1) * (t ^ (a - 2) * Real.exp (-t))
  have hintF' : IntegrableOn F' (Ioi x) :=
    (hint1.const_mul c).sub (hint0.const_mul (c * (a - 1)))
  have hderiv : ∀ t ∈ Ici x,
      HasDerivAt (fun u : ℝ ↦ -(c * u ^ (a - 1) * Real.exp (-u))) (F' t) t := fun t ht ↦ by
    have ht0 : 0 < t := hx0.trans_le ht
    have h1 := hasDerivAt_rpow_const (p := a - 1) (Or.inl ht0.ne')
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have heq : a - 1 - 1 = a - 2 := by ring
    convert ((h1.const_mul c).mul h2).neg using 1
    dsimp only [F']
    rw [heq]
    ring
  have htend : Tendsto (fun u : ℝ ↦ -(c * u ^ (a - 1) * Real.exp (-u))) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a - 1) 1 zero_lt_one).const_mul c
    simpa only [one_mul, neg_mul, mul_zero, neg_zero, mul_assoc] using h0.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hintF' htend
  rw [zero_sub, neg_neg] at hftc
  rw [upperIncompleteGamma_eq_integral hx0.le, ← hftc]
  refine setIntegral_mono_on hint1 hintF' measurableSet_Ioi fun t (ht : x < t) ↦ ?_
  have ht0 : 0 < t := hx0.trans ht
  have ht_pow : t ^ (a - 1) = t * t ^ (a - 2) := by
    have hsub := rpow_sub_one ht0.ne' (a - 1)
    have heq : a - 1 - 1 = a - 2 := by ring
    rw [heq] at hsub
    rw [hsub, mul_div_cancel₀ _ ht0.ne']
  have hdiff : F' t - t ^ (a - 1) * Real.exp (-t) =
      (a - 1) * (t - x) / (x - a + 1) * (t ^ (a - 2) * Real.exp (-t)) := by
    dsimp only [F', c]
    rw [ht_pow]
    field_simp [hden.ne']
    ring
  have hnonneg : 0 ≤ F' t - t ^ (a - 1) * Real.exp (-t) := by
    rw [hdiff]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le)
      (mul_nonneg (rpow_nonneg ht0.le _) (exp_nonneg _))
  linarith

/-- Gabcke's upper bound on the upper incomplete Gamma function: for all `1 ≤ a` and `a ≤ x`,
`Γ(a, x) ≤ a * x ^ (a - 1) * exp (-x)`. -/
theorem upperIncompleteGamma_le_mul_rpow_mul_exp {a x : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) :
    upperIncompleteGamma a x ≤ a * x ^ (a - 1) * Real.exp (-x) := by
  have hx_gt : a - 1 < x := by linarith
  have hden : 0 < x - a + 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hrat : x / (x - a + 1) ≤ a := by
    rw [div_le_iff₀ hden]
    nlinarith
  refine (upperIncompleteGamma_le_div_mul_rpow_mul_exp ha hx_gt).trans ?_
  have hpos : 0 ≤ x ^ (a - 1) * Real.exp (-x) :=
    mul_nonneg (rpow_nonneg hx0.le _) (exp_nonneg _)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hrat hpos

/-- Unified threshold bound on the upper incomplete Gamma function across all real shapes `a : ℝ`:
whenever `max a 1 ≤ x`, `Γ(a, x) ≤ max a 1 * x ^ (a - 1) * exp (-x)`. -/
theorem upperIncompleteGamma_le_max_mul (a : ℝ) {x : ℝ} (hx : max a 1 ≤ x) :
    upperIncompleteGamma a x ≤ max a 1 * x ^ (a - 1) * Real.exp (-x) := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right a 1).trans hx)
  rcases le_total a 1 with ha | ha
  · rw [max_eq_right ha, one_mul]
    exact upperIncompleteGamma_le_rpow_mul_exp_of_le_one ha hx0
  · rw [max_eq_left ha]
    exact upperIncompleteGamma_le_mul_rpow_mul_exp ha ((le_max_left a 1).trans hx)

/-! ### Stretched-exponential tail integrals -/

private lemma hasDerivAt_div_rpow {A B t : ℝ} (hA : 0 < A) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (u / A) ^ (1 / B)) ((t / A) ^ (1 / B - 1) / (A * B)) t := by
  have h1 := hasDerivAt_rpow_const (x := t / A) (p := 1 / B) (Or.inl (div_pos ht hA).ne')
  have h2 : HasDerivAt (fun u : ℝ ↦ u / A) (1 / A) t := (hasDerivAt_id' t).div_const A
  have hcomp := h1.comp t h2
  rw [Function.comp_def] at hcomp
  exact hcomp.congr_deriv (by ring)

private lemma hasDerivAt_stretchedExpPrimitive (p : ℝ) {A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : 0 < t) :
    HasDerivAt
      (fun u : ℝ ↦ -(A ^ (p + 1) * B *
        upperIncompleteGamma ((p + 1) * B) ((u / A) ^ (1 / B))))
      (t ^ p * Real.exp (-((t / A) ^ (1 / B)))) t := by
  have hw : 0 < t / A := div_pos ht hA
  have hu : 0 < (t / A) ^ (1 / B) := rpow_pos_of_pos hw (1 / B)
  have hcomp := (hasDerivAt_upperIncompleteGamma ((p + 1) * B) hu).comp t
    (hasDerivAt_div_rpow hA ht)
  rw [Function.comp_def] at hcomp
  have hneg := (hcomp.const_mul (A ^ (p + 1) * B)).neg
  rw [Pi.neg_def] at hneg
  refine hneg.congr_deriv ?_
  have hpow1 : ((t / A) ^ (1 / B)) ^ ((p + 1) * B - 1) * (t / A) ^ (1 / B - 1) =
      (t / A) ^ p := by
    rw [← rpow_mul hw.le, ← rpow_add hw]
    congr 1
    field_simp [hB.ne']
    ring
  have hAp : A ^ (p + 1) = A ^ p * A := rpow_add_one hA.ne' p
  have hAt : A ^ p * (t / A) ^ p = t ^ p := by
    rw [← mul_rpow hA.le hw.le, mul_div_cancel₀ t hA.ne']
  calc
    -(A ^ (p + 1) * B *
        (-(((t / A) ^ (1 / B)) ^ ((p + 1) * B - 1) * Real.exp (-((t / A) ^ (1 / B)))) *
          ((t / A) ^ (1 / B - 1) / (A * B))))
      = (A ^ p * A * B) * (((t / A) ^ (1 / B)) ^ ((p + 1) * B - 1) *
          (t / A) ^ (1 / B - 1)) * Real.exp (-((t / A) ^ (1 / B))) / (A * B) := by
        rw [hAp]
        ring
    _ = (A ^ p * ((t / A) ^ p)) * Real.exp (-((t / A) ^ (1 / B))) *
          ((A * B) / (A * B)) := by
        rw [hpow1]
        ring
    _ = t ^ p * Real.exp (-((t / A) ^ (1 / B))) := by
        rw [hAt, div_self (mul_pos hA hB).ne', mul_one]

private lemma tendsto_stretchedExpPrimitive_atTop (p : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    Tendsto
      (fun u : ℝ ↦ -(A ^ (p + 1) * B *
        upperIncompleteGamma ((p + 1) * B) ((u / A) ^ (1 / B))))
      atTop (𝓝 0) := by
  have hdiv : Tendsto (fun u : ℝ ↦ u / A) atTop atTop :=
    Tendsto.atTop_div_const hA tendsto_id
  have hrpow : Tendsto (fun u : ℝ ↦ (u / A) ^ (1 / B)) atTop atTop := by
    simpa only [Function.comp_def] using (_root_.tendsto_rpow_atTop (one_div_pos.2 hB)).comp hdiv
  have hgam := (tendsto_upperIncompleteGamma_atTop ((p + 1) * B)).comp hrpow
  simpa only [Function.comp_def, Pi.neg_def, mul_zero, neg_zero] using
    (hgam.const_mul (A ^ (p + 1) * B)).neg

/-- For every `p : ℝ` and `A, B, x > 0`, the stretched-exponential profile
`t ↦ t ^ p * exp (-((t / A) ^ (1 / B)))` is integrable on `(x, ∞)`. -/
theorem integrableOn_rpow_mul_exp_neg_div_rpow_Ioi (p : ℝ) {A B x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * Real.exp (-((t / A) ^ (1 / B)))) (Set.Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ ht ↦ hasDerivAt_stretchedExpPrimitive p hA hB (hx.trans_le ht))
    (fun _ ht ↦ mul_nonneg (rpow_nonneg (hx.trans ht).le p) (exp_nonneg _))
    (tendsto_stretchedExpPrimitive_atTop p hA hB)

/-- Exact evaluation of the stretched-exponential tail integral in terms of
`Real.upperIncompleteGamma`: for every `p : ℝ` and `A, B, x > 0`,
`∫ t in (x, ∞), t ^ p * exp (-((t / A) ^ (1 / B)))` equals
`A ^ (p + 1) * B * Γ((p + 1) * B, (x / A) ^ (1 / B))`. -/
theorem integral_Ioi_rpow_mul_exp_neg_div_rpow (p : ℝ) {A B x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : 0 < x) :
    ∫ t in Set.Ioi x, t ^ p * Real.exp (-((t / A) ^ (1 / B))) =
      A ^ (p + 1) * B * upperIncompleteGamma ((p + 1) * B) ((x / A) ^ (1 / B)) := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ ht ↦ hasDerivAt_stretchedExpPrimitive p hA hB (hx.trans_le ht))
    (fun _ ht ↦ mul_nonneg (rpow_nonneg (hx.trans ht).le p) (exp_nonneg _))
    (tendsto_stretchedExpPrimitive_atTop p hA hB)
  simpa only [zero_sub, neg_neg] using h

/-- Explicit upper bound on the stretched-exponential tail integral: for every `p : ℝ`,
`A, B > 0`, and `x ≥ A * max ((p + 1) * B) 1 ^ B`,
`∫ t in (x, ∞), t ^ p * exp (-((t / A) ^ (1 / B)))` is bounded above by
`A ^ (1 / B) * B * max ((p + 1) * B) 1 * x ^ (p + 1 - 1 / B) * exp (-((x / A) ^ (1 / B)))`. -/
theorem integral_Ioi_rpow_mul_exp_neg_div_rpow_le (p : ℝ) {A B x : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hx : A * max ((p + 1) * B) 1 ^ B ≤ x) :
    ∫ t in Set.Ioi x, t ^ p * Real.exp (-((t / A) ^ (1 / B))) ≤
      A ^ (1 / B) * B * max ((p + 1) * B) 1 * x ^ (p + 1 - 1 / B) *
        Real.exp (-((x / A) ^ (1 / B))) := by
  set M : ℝ := max ((p + 1) * B) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx0 : 0 < x := lt_of_lt_of_le (mul_pos hA (rpow_pos_of_pos hM_pos B)) hx
  rw [integral_Ioi_rpow_mul_exp_neg_div_rpow p hA hB hx0]
  have hxA : M ^ B ≤ x / A := (le_div_iff₀' hA).2 hx
  have hu : M ≤ (x / A) ^ (1 / B) := by
    have hMB : (M ^ B) ^ (1 / B) = M := by
      rw [← rpow_mul hM_pos.le, mul_one_div_cancel hB.ne', rpow_one]
    rw [← hMB]
    exact rpow_le_rpow (rpow_nonneg hM_pos.le B) hxA (one_div_pos.2 hB).le
  have hgam := upperIncompleteGamma_le_max_mul ((p + 1) * B) hu
  have hAB_nonneg : 0 ≤ A ^ (p + 1) * B := mul_nonneg (rpow_nonneg hA.le _) hB.le
  have hstep := mul_le_mul_of_nonneg_left hgam hAB_nonneg
  refine hstep.trans_eq ?_
  have hpow : ((x / A) ^ (1 / B)) ^ ((p + 1) * B - 1) =
      x ^ (p + 1 - 1 / B) / A ^ (p + 1 - 1 / B) := by
    rw [← rpow_mul (div_pos hx0 hA).le]
    have hexp_eq : 1 / B * ((p + 1) * B - 1) = p + 1 - 1 / B := by
      field_simp [hB.ne']
    rw [hexp_eq, div_rpow hx0.le hA.le]
  have hApow : A ^ (p + 1) / A ^ (p + 1 - 1 / B) = A ^ (1 / B) := by
    rw [← rpow_sub hA]
    congr 1
    ring
  calc
    A ^ (p + 1) * B * (M * ((x / A) ^ (1 / B)) ^ ((p + 1) * B - 1) *
        Real.exp (-((x / A) ^ (1 / B))))
      = (A ^ (p + 1) / A ^ (p + 1 - 1 / B)) * B * M * x ^ (p + 1 - 1 / B) *
          Real.exp (-((x / A) ^ (1 / B))) := by
        rw [hpow]
        ring
    _ = A ^ (1 / B) * B * M * x ^ (p + 1 - 1 / B) * Real.exp (-((x / A) ^ (1 / B))) := by
        rw [hApow]

/-! ### Monotonicity, summability, series comparison, and power absorption -/

private lemma hasDerivAt_rpow_mul_exp_neg_div_rpow {p A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ p * Real.exp (-((u / A) ^ (1 / B))))
      (t ^ (p - 1) * Real.exp (-((t / A) ^ (1 / B))) * (p - (t / A) ^ (1 / B) / B)) t := by
  have hw : 0 < t / A := div_pos ht hA
  have h1 := hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht.ne')
  have hneg := (hasDerivAt_div_rpow (B := B) hA ht).neg
  rw [Pi.neg_def] at hneg
  have h2 := hneg.exp
  refine (h1.mul h2).congr_deriv ?_
  have htp : t ^ p = t ^ (p - 1) * t := by
    rw [← rpow_add_one ht.ne' (p - 1), sub_add_cancel]
  have hw_pow : (t / A) * (t / A) ^ (1 / B - 1) = (t / A) ^ (1 / B) := by
    nth_rw 1 [← rpow_one (t / A)]
    rw [← rpow_add hw, add_sub_cancel]
  calc
    p * t ^ (p - 1) * Real.exp (-((t / A) ^ (1 / B))) +
        t ^ p * (Real.exp (-((t / A) ^ (1 / B))) *
          -((t / A) ^ (1 / B - 1) / (A * B)))
      = p * t ^ (p - 1) * Real.exp (-((t / A) ^ (1 / B))) -
          t ^ (p - 1) * ((t / A) * (t / A) ^ (1 / B - 1)) / B *
            Real.exp (-((t / A) ^ (1 / B))) := by
        rw [htp]
        field_simp [hA.ne', hB.ne']
        ring
    _ = t ^ (p - 1) * Real.exp (-((t / A) ^ (1 / B))) * (p - (t / A) ^ (1 / B) / B) := by
        rw [hw_pow]
        ring

/-- For `p, A, B > 0`, the stretched-exponential profile
`t ↦ t ^ p * exp (-((t / A) ^ (1 / B)))` is strictly antitone on `[A * (p * B) ^ B, ∞)`. -/
theorem strictAntiOn_rpow_mul_exp_neg_div_rpow {p A B : ℝ} (hp : 0 < p) (hA : 0 < A)
    (hB : 0 < B) :
    StrictAntiOn (fun t : ℝ ↦ t ^ p * Real.exp (-((t / A) ^ (1 / B))))
      (Set.Ici (A * (p * B) ^ B)) := by
  have ht0 : 0 < A * (p * B) ^ B := mul_pos hA (rpow_pos_of_pos (mul_pos hp hB) B)
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p * Real.exp (-((t / A) ^ (1 / B))))
      (Ici (A * (p * B) ^ B)) := fun t ht ↦
    (hasDerivAt_rpow_mul_exp_neg_div_rpow hA hB (ht0.trans_le ht)).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ici _) hcont fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht_pos : 0 < t := ht0.trans ht
  rw [(hasDerivAt_rpow_mul_exp_neg_div_rpow hA hB ht_pos).deriv]
  have htA : (p * B) ^ B < t / A := (lt_div_iff₀' hA).2 ht
  have hpB_lt : p * B < (t / A) ^ (1 / B) := by
    have hpB_eq : (((p * B) ^ B) ^ (1 / B)) = p * B := by
      rw [← rpow_mul (mul_pos hp hB).le, mul_one_div_cancel hB.ne', rpow_one]
    rw [← hpB_eq]
    exact rpow_lt_rpow (rpow_nonneg (mul_pos hp hB).le B) htA (one_div_pos.2 hB)
  have hfac_neg : p - (t / A) ^ (1 / B) / B < 0 := by
    have hp_lt : p < (t / A) ^ (1 / B) / B := (lt_div_iff₀ hB).2 hpB_lt
    linarith
  exact mul_neg_of_pos_of_neg
    (mul_pos (rpow_pos_of_pos ht_pos _) (exp_pos _)) hfac_neg

/-- For `p, A, B > 0`, the stretched-exponential profile
`t ↦ t ^ p * exp (-((t / A) ^ (1 / B)))` is antitone on `[A * (p * B) ^ B, ∞)`. -/
theorem antitoneOn_rpow_mul_exp_neg_div_rpow {p A B : ℝ} (hp : 0 < p) (hA : 0 < A)
    (hB : 0 < B) :
    AntitoneOn (fun t : ℝ ↦ t ^ p * Real.exp (-((t / A) ^ (1 / B))))
      (Set.Ici (A * (p * B) ^ B)) :=
  (strictAntiOn_rpow_mul_exp_neg_div_rpow hp hA hB).antitoneOn

/-- For all `0 ≤ p` and `A, B > 0`, the stretched-exponential sequence
`k ↦ (k : ℝ) ^ p * exp (-(((k : ℝ) / A) ^ (1 / B)))` is summable over `ℕ`. -/
theorem summable_nat_rpow_mul_exp_neg_div_rpow {p A B : ℝ} (hp : 0 ≤ p) (hA : 0 < A)
    (hB : 0 < B) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ p * Real.exp (-(((k : ℝ) / A) ^ (1 / B)))) := by
  let q : ℝ := p + 1
  have hq : 0 < q := by linarith
  let N : ℕ := ⌊A * (q * B) ^ B⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have hN_ge : A * (q * B) ^ B ≤ (N : ℝ) := by
    exact_mod_cast (Nat.lt_floor_add_one (A * (q * B) ^ B)).le
  have hsum_q : Summable (fun k : ℕ ↦ (k : ℝ) ^ q * Real.exp (-(((k : ℝ) / A) ^ (1 / B)))) :=
    ((antitoneOn_rpow_mul_exp_neg_div_rpow hq hA hB).mono
      (Ici_subset_Ici.2 hN_ge)).summable_of_integrableOn_Ioi
      (integrableOn_rpow_mul_exp_neg_div_rpow_Ioi q hA hB hN_pos)
      (fun t ht ↦ mul_nonneg (rpow_nonneg (hN_pos.trans ht).le q) (exp_nonneg _))
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) p) (exp_nonneg _))
    (fun k ↦ ?_) ((summable_nat_add_iff 1).2 hsum_q)
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hk1 (by linarith : p ≤ q)) (exp_nonneg _)

/-- Shifted natural-number summability for stretched-exponential sequences: for all `0 ≤ p`,
`A, B > 0`, and `n : ℕ`, `k ↦ ((n + k : ℕ) : ℝ) ^ p * exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B)))`
is summable. -/
theorem summable_nat_add_rpow_mul_exp_neg_div_rpow {p A B : ℝ} (hp : 0 ≤ p) (hA : 0 < A)
    (hB : 0 < B) (n : ℕ) :
    Summable (fun k : ℕ ↦ ((n + k : ℕ) : ℝ) ^ p *
      Real.exp (-((((n + k : ℕ) : ℝ) / A) ^ (1 / B)))) := by
  simpa only [Nat.add_comm n] using
    (summable_nat_add_iff n).2 (summable_nat_rpow_mul_exp_neg_div_rpow hp hA hB)

/-- Real-shifted summability for stretched-exponential sequences: for all `0 ≤ p`, `A, B > 0`,
and `-1 ≤ x`, `k ↦ (x + 1 + (k : ℝ)) ^ p * exp (-(((x + 1 + (k : ℝ)) / A) ^ (1 / B)))` is
summable. -/
theorem summable_add_one_rpow_mul_exp_neg_div_rpow {p A B x : ℝ} (hp : 0 ≤ p) (hA : 0 < A)
    (hB : 0 < B) (hx : -1 ≤ x) :
    Summable (fun k : ℕ ↦ (x + 1 + (k : ℝ)) ^ p *
      Real.exp (-(((x + 1 + (k : ℝ)) / A) ^ (1 / B)))) := by
  have hx1 : 0 ≤ x + 1 := by linarith
  rcases hp.eq_or_lt with rfl | hp_pos
  · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (summable_nat_rpow_mul_exp_neg_div_rpow le_rfl hA hB)
    simp only [rpow_zero, one_mul]
    apply exp_le_exp.2
    apply neg_le_neg
    exact rpow_le_rpow (div_nonneg (Nat.cast_nonneg k) hA.le)
      (div_le_div_of_nonneg_right (by linarith) hA.le) (one_div_pos.2 hB).le
  · let N : ℕ := ⌊A * (p * B) ^ B⌋₊ + 1
    have hN_ge : A * (p * B) ^ B ≤ (N : ℝ) := by
      exact_mod_cast (Nat.lt_floor_add_one (A * (p * B) ^ B)).le
    have hanti := antitoneOn_rpow_mul_exp_neg_div_rpow hp_pos hA hB
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (rpow_nonneg (by positivity) p) (exp_nonneg _))
      (fun k ↦ ?_)
      ((summable_nat_add_iff N).2 (summable_nat_rpow_mul_exp_neg_div_rpow hp hA hB))
    have hkN : A * (p * B) ^ B ≤ ((k + N : ℕ) : ℝ) :=
      hN_ge.trans (by exact_mod_cast Nat.le_add_left N k)
    have hk_le : ((k + N : ℕ) : ℝ) ≤ x + 1 + ((k + N : ℕ) : ℝ) := by linarith
    exact hanti hkN (hkN.trans hk_le) hk_le

/-- Series-integral comparison for real-shifted stretched-exponential tails: for all `p, A, B > 0`
and `x ≥ A * (p * B) ^ B`,
`∑' k : ℕ, (x + 1 + k) ^ p * exp (-((x + 1 + k) / A) ^ (1 / B))` is at most
`∫ t in (x, ∞), t ^ p * exp (-((t / A) ^ (1 / B)))`. -/
theorem tsum_add_one_rpow_mul_exp_neg_div_rpow_le_integral {p A B x : ℝ} (hp : 0 < p)
    (hA : 0 < A) (hB : 0 < B) (hx : A * (p * B) ^ B ≤ x) :
    ∑' k : ℕ, (x + 1 + (k : ℝ)) ^ p *
      Real.exp (-(((x + 1 + (k : ℝ)) / A) ^ (1 / B))) ≤
      ∫ t in Set.Ioi x, t ^ p * Real.exp (-((t / A) ^ (1 / B))) := by
  have hx0 : 0 < x := lt_of_lt_of_le (mul_pos hA (rpow_pos_of_pos (mul_pos hp hB) B)) hx
  let f : ℝ → ℝ := fun t ↦ t ^ p * Real.exp (-((t / A) ^ (1 / B)))
  have hanti : AntitoneOn f (Ici x) :=
    (antitoneOn_rpow_mul_exp_neg_div_rpow hp hA hB).mono (Ici_subset_Ici.2 hx)
  have hint : IntegrableOn f (Ioi x) :=
    integrableOn_rpow_mul_exp_neg_div_rpow_Ioi p hA hB hx0
  refine Real.tsum_le_of_sum_range_le
    (fun k ↦ mul_nonneg (rpow_nonneg (by positivity) p) (exp_nonneg _)) fun M ↦ ?_
  have hsum_eq : (∑ k ∈ Finset.range M, f (x + 1 + (k : ℝ))) =
      ∑ k ∈ Finset.range M, f (x + ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    push_cast
    ring
  rw [hsum_eq]
  refine ((hanti.mono Icc_subset_Ici_self).sum_le_integral).trans ?_
  rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right (Nat.cast_nonneg M))]
  exact setIntegral_mono_set hint
    (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t ht ↦ mul_nonneg (rpow_nonneg (hx0.trans ht).le p) (exp_nonneg _))
    Ioc_subset_Ioi_self.eventuallySubset

/-- Natural-number specialization of the stretched-exponential series-integral comparison: for
`p, A, B > 0` and `n : ℕ` with `A * (p * B) ^ B ≤ (n : ℝ)`,
`∑' k : ℕ, (n + 1 + k) ^ p * exp (-((n + 1 + k) / A) ^ (1 / B))` is at most
`∫ t in (n, ∞), t ^ p * exp (-((t / A) ^ (1 / B)))`. -/
theorem tsum_nat_add_one_rpow_mul_exp_neg_div_rpow_le_integral {p A B : ℝ} {n : ℕ}
    (hp : 0 < p) (hA : 0 < A) (hB : 0 < B) (hn : A * (p * B) ^ B ≤ (n : ℝ)) :
    ∑' k : ℕ, ((n + 1 + k : ℕ) : ℝ) ^ p *
      Real.exp (-((((n + 1 + k : ℕ) : ℝ) / A) ^ (1 / B))) ≤
      ∫ t in Set.Ioi (n : ℝ), t ^ p * Real.exp (-((t / A) ^ (1 / B))) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    tsum_add_one_rpow_mul_exp_neg_div_rpow_le_integral hp hA hB hn

/-- Exponential-power absorption trade-off: for all `A, B, y, δ, u > 0`,
`y ^ u * exp (-((y / A) ^ (1 / B)))` is bounded above by
`A ^ u * δ ^ (-(u * B)) * exp ((u * B * δ - 1) * (y / A) ^ (1 / B))`. -/
theorem rpow_mul_exp_neg_div_rpow_le {A B y δ u : ℝ} (hA : 0 < A) (hB : 0 < B) (hy : 0 < y)
    (hδ : 0 < δ) (hu : 0 < u) :
    y ^ u * Real.exp (-((y / A) ^ (1 / B))) ≤
      A ^ u * δ ^ (-(u * B)) * Real.exp ((u * B * δ - 1) * (y / A) ^ (1 / B)) := by
  set z : ℝ := (y / A) ^ (1 / B)
  have hz : 0 < z := rpow_pos_of_pos (div_pos hy hA) (1 / B)
  set w : ℝ := δ * z
  have hw : 0 < w := mul_pos hδ hz
  have hw_exp : w ≤ Real.exp w := by
    linarith [add_one_le_exp w]
  have hpow : w ^ (u * B) ≤ (Real.exp w) ^ (u * B) :=
    rpow_le_rpow hw.le hw_exp (mul_pos hu hB).le
  have hlhs : w ^ (u * B) = δ ^ (u * B) * (y ^ u / A ^ u) := by
    rw [show w = δ * z from rfl, mul_rpow hδ.le hz.le]
    have hz_pow : z ^ (u * B) = y ^ u / A ^ u := by
      rw [show z = (y / A) ^ (1 / B) from rfl, ← rpow_mul (div_pos hy hA).le]
      have hexp_eq : 1 / B * (u * B) = u := by field_simp [hB.ne']
      rw [hexp_eq, div_rpow hy.le hA.le]
    rw [hz_pow]
  have hrhs : (Real.exp w) ^ (u * B) = Real.exp (u * B * δ * z) := by
    rw [← exp_mul]
    congr 1
    dsimp only [w]
    ring
  rw [hlhs, hrhs] at hpow
  have hfac_pos : 0 ≤ A ^ u * δ ^ (-(u * B)) * Real.exp (-z) :=
    mul_nonneg (mul_nonneg (rpow_nonneg hA.le u) (rpow_nonneg hδ.le _)) (exp_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hpow hfac_pos
  have hA_ne : A ^ u ≠ 0 := (rpow_pos_of_pos hA u).ne'
  have hδ_cancel : δ ^ (-(u * B)) * δ ^ (u * B) = 1 := by
    rw [← rpow_add hδ, neg_add_cancel, rpow_zero]
  have hleft : A ^ u * δ ^ (-(u * B)) * Real.exp (-z) * (δ ^ (u * B) * (y ^ u / A ^ u)) =
      y ^ u * Real.exp (-z) := by
    calc
      A ^ u * δ ^ (-(u * B)) * Real.exp (-z) * (δ ^ (u * B) * (y ^ u / A ^ u))
        = (δ ^ (-(u * B)) * δ ^ (u * B)) * (A ^ u * (y ^ u / A ^ u)) * Real.exp (-z) := by ring
      _ = y ^ u * Real.exp (-z) := by
        rw [hδ_cancel, one_mul, mul_div_cancel₀ _ hA_ne]
  have hright : A ^ u * δ ^ (-(u * B)) * Real.exp (-z) * Real.exp (u * B * δ * z) =
      A ^ u * δ ^ (-(u * B)) * Real.exp ((u * B * δ - 1) * z) := by
    rw [mul_assoc (A ^ u * δ ^ (-(u * B))), ← exp_add]
    congr 2
    ring
  rwa [hleft, hright] at hmul

/-! ### Concrete evaluation and threshold sharpness witnesses -/

/-- Exact attainment of the unified upper bound `upperIncompleteGamma_le_max_mul` at
`(a, x) = (1, 1)`: `Γ(1, 1) = max 1 1 * 1 ^ (1 - 1) * exp (-1) = exp (-1)`. -/
theorem upperIncompleteGamma_one_one_eq_max_bound :
    upperIncompleteGamma 1 1 = max 1 1 * (1 : ℝ) ^ ((1 : ℝ) - 1) * Real.exp (-1) := by
  rw [upperIncompleteGamma_one_one, max_self, one_rpow, one_mul, one_mul]

/-- Strict failure of Gabcke's bound `Γ(a, x) ≤ a * x ^ (a - 1) * exp (-x)` below the threshold
`x = a`: at `a = 2` and `x = 1 / 2`, `2 * (1 / 2) ^ (2 - 1) * exp (-1 / 2) < Γ(2, 1 / 2)`. -/
theorem upperIncompleteGamma_two_one_half_gt_gabcke :
    2 * (1 / 2 : ℝ) ^ ((2 : ℝ) - 1) * Real.exp (-(1 / 2 : ℝ)) <
      upperIncompleteGamma 2 (1 / 2) := by
  have hrec := upperIncompleteGamma_add_one zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hone := upperIncompleteGamma_one_left (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  have hpow1 : (1 / 2 : ℝ) ^ (1 : ℝ) = 1 / 2 := rpow_one (1 / 2)
  have hpow2 : (1 / 2 : ℝ) ^ ((2 : ℝ) - 1) = 1 / 2 := by norm_num
  rw [htwo, hone, hpow1] at hrec
  rw [hrec, hpow2]
  have hexp : 0 < Real.exp (-(1 / 2 : ℝ)) := exp_pos _
  linarith

end Real

end
