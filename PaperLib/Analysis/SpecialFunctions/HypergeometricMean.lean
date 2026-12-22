/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.PowerMean
public import PaperLib.Analysis.MeanInequalities.StolarskyMean.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Gaussian Hypergeometric Means, Weighted Power Means, and Endpoint Orders

This module develops Carlson's Gaussian hypergeometric mean `Real.hypergeomMean`, the two-point
weighted power mean `Real.binPowerMean` of $(x, 1)$ with weights $(w, 1 - w)$, the $(1, 1 - x)$
specialization of Stolarsky's identric mean `PaperLib.Real.identricMean` (from
`PaperLib.Analysis.MeanInequalities.StolarskyMean.Basic`), and the
Stolarsky–Pittenger–Richards–Barnard–Tiedeman endpoint power-mean orders `Real.hypergeomFirstOrder`
and `Real.hypergeomSecondOrder`:

1. **Two-point weighted power mean (`Real.binPowerMean`)**: defined for all $p \in \mathbb{R}$ with
   geometric-mean continuation $x^w$ at $p = 0$, bridged to `Convex.weightedPowerMean`, shown
   continuous and strictly increasing in $p$ for $x > 0$, $x \ne 1$, $w \in (0, 1)$, and
   differentiated on $(0, 1)$.
2. **Identric mean specialization (`Real.identricMean_one_one_sub`)**: specialization of
   `PaperLib.Real.identricMean` (from `PaperLib.Analysis.MeanInequalities.StolarskyMean.Basic`) to
   $(1, 1 - x)$ on $(0, 1)$, matching `Real.hypergeomMean 0 1 2 x`.
3. **Carlson's Gaussian hypergeometric mean (`Real.hypergeomMean`)**: defined by
   ${}_2F_1(-a, b; c; x)^{1 / a}$ for $a \ne 0$ and its logarithmic series limit at $a = 0$, with
   strict positivity for $0 < b < c$ and $|x| < 1$, closed forms at $a = 1$, $b = c$, $c = -a$, and
   $(0, 1, 2)$, uniform derivative on $(-1, 1)$, and order continuity as $a \to 0$.
4. **Endpoint power-mean orders (`Real.hypergeomFirstOrder`, `Real.hypergeomSecondOrder`)**:
   strict convexity of $a \mapsto \log(\Gamma(c)\Gamma(c + a - b)/(\Gamma(c + a)\Gamma(c - b)))$
   via trigamma monotonicity, strict monotonicity and sharp $(0, 1)$ bounds for $p_2(a, b, c)$, and
   the left boundary limit $\lim_{x \to 1^-} M(a, b, c; x) = (1 - b / c)^{1 / p_2(a, b, c)}$.
5. **Barnard–Richards–Tiedeman conjecture (`Real.BarnardRichardsTiedemanConjecture`)**: canonical
   sharp global power-mean comparison conjecture on $(0, 1)$ with conditional projections and the
   unconditional $a = 1$ boundary identity.

All proved theorems rely exclusively on standard Lean axioms.

## Main declarations

* `Real.binPowerMean`, `Real.binPowerMean_eq_weightedPowerMean`, `Real.tendsto_binPowerMean_zero`,
  `Real.continuous_binPowerMean_order`, `Real.strictMono_binPowerMean_order`.
* `Real.identricMean_one_one_sub`.
* `Real.hypergeomMean`, `Real.ordinaryHypergeometric_pos_of_pos_lt`, `Real.hypergeomMean_pos`,
  `Real.hasDerivAt_hypergeomMean`, `Real.tendsto_hypergeomMean_zero_order`,
  `Real.hypergeomMean_zero_one_two`.
* `Real.hypergeomFirstOrder`, `Real.hypergeomSecondOrder`, `Real.strictMonoOn_hypergeomSecondOrder`,
  `Real.hypergeomSecondOrder_pos`, `Real.hypergeomSecondOrder_lt_one`,
  `Real.one_lt_hypergeomSecondOrder`, `Real.tendsto_hypergeomMean_one_left`.
* `Real.BarnardRichardsTiedemanConjecture`, `Real.hypergeomMean_one_eq_binPowerMean`.

## References

* B. C. Carlson, *Some inequalities for hypergeometric functions*, Proc. Amer. Math. Soc. **17**
  (1966), 32–39.
* K. B. Stolarsky, *The power and generalized logarithmic means*, Amer. Math. Monthly **87**
  (1980), 545–548.
* A. O. Pittenger, *Inequalities between arithmetic and logarithmic means*, Univ. Beograd. Publ.
  Elektrotehn. Fak. Ser. Mat. Fiz. **680** (1980), 15–18.
* K. C. Richards, *Sharp power mean bounds for the Gaussian hypergeometric function*, J. Math.
  Anal. Appl. **308** (2005), 303–313.
* R. W. Barnard, K. C. Richards, and H. C. Tiedeman, *A survey of some bounds for Gauss'
  hypergeometric function and related bivariate means*, J. Math. Inequal. **4** (2010), no. 1,
  45–52.
* Zhen-Hang Yang, Jing-Feng Tian, *The second type of power mean bounds for the hypergeometric
  mean*, arXiv:2610.13699 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Polynomial Set
open scoped Nat Topology

namespace Real

/-! ### 1. Two-Point Weighted Power Mean (`binPowerMean`) -/

/-- The two-point weighted power mean $M_p(x, 1; w)$ of $(x, 1)$ with weights $(w, 1 - w)$,
defined by $(w x^p + 1 - w)^{1 / p}$ for $p \ne 0$ and continuously extended by $x^w$ at
$p = 0$. -/
def binPowerMean (p x w : ℝ) : ℝ :=
  if p = 0 then x ^ w else (w * x ^ p + 1 - w) ^ (1 / p)

/-- Unapplied definitional unfolding of `Real.binPowerMean`. -/
theorem binPowerMean_def :
    binPowerMean = fun p x w ↦ if p = 0 then x ^ w else (w * x ^ p + 1 - w) ^ (1 / p) := (rfl)

/-- Pointwise evaluation of `Real.binPowerMean`. -/
theorem binPowerMean_apply (p x w : ℝ) :
    binPowerMean p x w = if p = 0 then x ^ w else (w * x ^ p + 1 - w) ^ (1 / p) := (rfl)

/-- At order $p = 0$, `Real.binPowerMean` evaluates to the weighted geometric mean $x^w$. -/
@[simp, grind =]
theorem binPowerMean_zero (x w : ℝ) : binPowerMean 0 x w = x ^ w := by simp [binPowerMean_apply]

/-- For nonzero order $p \ne 0$, `Real.binPowerMean` is $(w x^p + 1 - w)^{1 / p}$. -/
theorem binPowerMean_of_ne_zero {p : ℝ} (hp : p ≠ 0) (x w : ℝ) :
    binPowerMean p x w = (w * x ^ p + 1 - w) ^ (1 / p) := by simp [binPowerMean_apply, hp]

/-- For $p \ne 0$, `Real.binPowerMean p x w` agrees with `Convex.weightedPowerMean (1 / p)` on the
two-point tuple `![x, 1]` with weight vector `![w, 1 - w]`. -/
theorem binPowerMean_eq_weightedPowerMean {p : ℝ} (hp : p ≠ 0) (x w : ℝ) :
    binPowerMean p x w = Convex.weightedPowerMean (1 / p) ![w, 1 - w] ![x, 1] := by
  rw [binPowerMean_of_ne_zero hp, Convex.weightedPowerMean_apply, Fin.sum_univ_two]
  simp [add_sub_assoc]

/-- At $x = 1$, `Real.binPowerMean p 1 w = 1` for all $p, w \in \mathbb{R}$. -/
@[simp, grind =]
theorem binPowerMean_one_left (p w : ℝ) : binPowerMean p 1 w = 1 := by
  by_cases hp : p = 0 <;> simp [binPowerMean_apply, hp]

/-- At weight $w = 0$, `Real.binPowerMean p x 0 = 1` for all $p, x \in \mathbb{R}$. -/
@[simp, grind =]
theorem binPowerMean_weight_zero (p x : ℝ) : binPowerMean p x 0 = 1 := by
  by_cases hp : p = 0 <;> simp [binPowerMean_apply, hp]

/-- At weight $w = 1$, `Real.binPowerMean p x 1 = x` for every $p \in \mathbb{R}$ and $x \ge 0$. -/
theorem binPowerMean_weight_one (p : ℝ) {x : ℝ} (hx : 0 ≤ x) : binPowerMean p x 1 = x := by
  by_cases hp : p = 0
  · simp [hp]
  · rw [binPowerMean_of_ne_zero hp, one_mul, add_sub_cancel_right, ← rpow_mul hx,
      mul_one_div_cancel hp, rpow_one]

private lemma weight_combo_pos (p : ℝ) {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < w * x ^ p + 1 - w := by
  rcases hw0.eq_or_lt with rfl | hw_pos
  · norm_num
  · linarith [mul_pos hw_pos (rpow_pos_of_pos hx p), sub_nonneg.mpr hw1]

/-- `Real.binPowerMean p x w` is strictly positive whenever $x > 0$ and $w \in [0, 1]$. -/
theorem binPowerMean_pos (p : ℝ) {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < binPowerMean p x w := by
  by_cases hp : p = 0
  · rw [hp, binPowerMean_zero]; exact rpow_pos_of_pos hx w
  · rw [binPowerMean_of_ne_zero hp]; exact rpow_pos_of_pos (weight_combo_pos p hx hw0 hw1) (1 / p)

private lemma hasDerivAt_log_weight_combo (p : ℝ) {x w : ℝ} (hx : 0 < x)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    HasDerivAt (fun q ↦ log (w * x ^ q + 1 - w))
      (w * x ^ p * log x / (w * x ^ p + 1 - w)) p := by
  have hbase : HasDerivAt (fun q ↦ w * x ^ q + 1 - w) (w * (log x * x ^ p)) p := by
    simpa using (((hasDerivAt_id' p).const_rpow hx).const_mul w).add_const 1 |>.sub_const w
  exact (hbase.log (weight_combo_pos p hx hw0 hw1).ne').congr_deriv (by ring)

/-- As $p \to 0$, `Real.binPowerMean p x w` converges to $x^w$ for $x > 0$ and $w \in [0, 1]$. -/
theorem tendsto_binPowerMean_zero {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Tendsto (fun p ↦ binPowerMean p x w) (𝓝 0) (𝓝 (x ^ w)) := by
  rw [← binPowerMean_zero x w]
  refine (continuousAt_iff_punctured_nhds.mpr ?_).tendsto
  rw [binPowerMean_zero]
  have hd := (hasDerivAt_log_weight_combo 0 hx hw0 hw1).tendsto_slope_zero
  simp only [rpow_zero, mul_one, add_sub_cancel_left, div_one, zero_add, sub_zero, log_one,
    smul_eq_mul] at hd
  have hexp : Tendsto (fun p ↦ exp (p⁻¹ * log (w * x ^ p + 1 - w))) (𝓝[≠] 0) (𝓝 (x ^ w)) := by
    rw [rpow_def_of_pos hx, mul_comm (log x) w]; exact (continuous_exp.tendsto _).comp hd
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [mem_compl_singleton_iff] at hp
  rw [binPowerMean_of_ne_zero hp, rpow_def_of_pos (weight_combo_pos p hx hw0 hw1)]
  congr 1; ring

/-- For fixed $x > 0$ and $w \in [0, 1]$, `p ↦ Real.binPowerMean p x w` is continuous on `ℝ`. -/
theorem continuous_binPowerMean_order {x w : ℝ} (hx : 0 < x) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Continuous (fun p ↦ binPowerMean p x w) := by
  rw [continuous_iff_continuousAt]; intro p
  by_cases hp : p = 0
  · rw [hp, continuousAt_iff_punctured_nhds]
    exact (tendsto_binPowerMean_zero hx hw0 hw1).mono_left nhdsWithin_le_nhds |>.trans
      (by rw [binPowerMean_zero])
  · have hcont : ContinuousAt (fun q ↦ (w * x ^ q + 1 - w) ^ (1 / q)) p := by
      refine ContinuousAt.rpow ?_ (continuousAt_const.div continuousAt_id hp)
        (Or.inl (weight_combo_pos p hx hw0 hw1).ne')
      exact (((continuous_const.rpow continuous_id fun _ ↦ Or.inl hx.ne').const_mul w).add
        continuous_const).sub continuous_const |>.continuousAt
    refine hcont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hp] with q hq
    exact (binPowerMean_of_ne_zero hq x w).symm

/-- Left endpoint limit as $x \to 1^-$: for $p > 0$ and $w < 1$,
$\lim_{x \to 1^-} M_p(1 - x, 1; w) = (1 - w)^{1 / p}$. -/
theorem tendsto_binPowerMean_one_sub_one_left {p w : ℝ} (hp : 0 < p) (hw1 : w < 1) :
    Tendsto (fun x ↦ binPowerMean p (1 - x) w) (𝓝[<] 1) (𝓝 ((1 - w) ^ (1 / p))) := by
  have hc : Continuous (fun x : ℝ ↦ 1 - x) := by fun_prop
  have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 0) := by simpa using hc.tendsto 1
  have hsub : Tendsto (fun x : ℝ ↦ (1 - x) ^ p) (𝓝 1) (𝓝 0) := by
    simpa [Function.comp_def, zero_rpow hp.ne'] using
      (continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp h1
  have hbase : Tendsto (fun x : ℝ ↦ w * (1 - x) ^ p + 1 - w) (𝓝 1) (𝓝 (1 - w)) := by
    simpa using ((hsub.const_mul w).add_const 1).sub_const w
  have hrpow := (continuousAt_rpow_const (1 - w) (1 / p)
    (Or.inl (sub_pos.mpr hw1).ne')).tendsto.comp hbase
  exact (hrpow.mono_left nhdsWithin_le_nhds).congr fun x ↦
    (binPowerMean_of_ne_zero hp.ne' (1 - x) w).symm

/-- Derivative of $t \mapsto M_p(1 - t, 1; w)$ on $t \in (0, 1)$ for $p \ne 0$ and
$w \in (0, 1)$. -/
theorem hasDerivAt_binPowerMean_one_sub {p x w : ℝ} (hp : p ≠ 0) (hx : x ∈ Set.Ioo 0 1)
    (hw : w ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t ↦ binPowerMean p (1 - t) w)
      (- binPowerMean p (1 - x) w * (w * (1 - x) ^ (p - 1) / (w * (1 - x) ^ p + 1 - w))) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hS : 0 < w * (1 - x) ^ p + 1 - w := weight_combo_pos p h1x hw.1.le hw.2.le
  have hd_sub : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ p) (- (p * (1 - x) ^ (p - 1))) x := by
    simpa using ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).rpow_const (Or.inl h1x.ne')
  have hd_base : HasDerivAt (fun t : ℝ ↦ w * (1 - t) ^ p + 1 - w)
      (- (w * p * (1 - x) ^ (p - 1))) x := by
    simpa [mul_assoc] using ((hd_sub.const_mul w).add_const 1).sub_const w
  have hd_rpow := hd_base.rpow_const (p := 1 / p) (Or.inl hS.ne')
  have hev : (fun t ↦ binPowerMean p (1 - t) w) =ᶠ[𝓝 x]
      fun t ↦ (w * (1 - t) ^ p + 1 - w) ^ (1 / p) :=
    Eventually.of_forall fun t ↦ binPowerMean_of_ne_zero hp (1 - t) w
  refine (hd_rpow.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [binPowerMean_of_ne_zero hp, rpow_sub hS, rpow_one]
  field_simp [hp, hS.ne']

private lemma hasDerivAt_binPowerMean_order_pos {p x w : ℝ} (hp : p ≠ 0) (hx : 0 < x)
    (hx1 : x ≠ 1) (hw : w ∈ Set.Ioo 0 1) :
    ∃ d > 0, HasDerivAt (fun q ↦ binPowerMean q x w) d p := by
  let u : ℝ := x ^ p
  have hu_pos : 0 < u := rpow_pos_of_pos hx p
  have hu_ne : u ≠ 1 := fun hu1 ↦ hx1 <| by
    have h1 : log u = p * log x := log_rpow hx p
    rw [hu1, log_one] at h1
    rw [← exp_log hx, (mul_eq_zero.mp h1.symm).resolve_left hp, exp_zero]
  let S : ℝ := w * u + 1 - w
  have hS_pos : 0 < S := weight_combo_pos p hx hw.1.le hw.2.le
  have hconv : S * log S < w * (u * log u) := by
    have hc := strictConvexOn_mul_log.2 hu_pos.le zero_le_one hu_ne hw.1 (sub_pos.mpr hw.2)
      (add_sub_cancel w 1)
    simpa only [S, smul_eq_mul, mul_one, log_one, mul_zero, add_zero, add_sub_assoc] using hc
  have hd_quot : HasDerivAt (fun q ↦ log (w * x ^ q + 1 - w) / q)
      ((w * (u * log u) - S * log S) / (S * p ^ 2)) p := by
    refine ((hasDerivAt_log_weight_combo p hx hw.1.le hw.2.le).div (hasDerivAt_id' p)
      hp).congr_deriv ?_
    have hulog : log u = p * log x := log_rpow hx p
    change (w * u * log x / S * p - log S * 1) / p ^ 2 = _
    rw [hulog]; field_simp [hS_pos.ne', hp]
  have hev : (fun q ↦ binPowerMean q x w) =ᶠ[𝓝 p] fun q ↦ exp (log (w * x ^ q + 1 - w) / q) := by
    filter_upwards [isOpen_ne.mem_nhds hp] with q hq
    rw [binPowerMean_of_ne_zero hq, rpow_def_of_pos (weight_combo_pos q hx hw.1.le hw.2.le)]
    congr 1; ring
  refine ⟨_, ?_, hd_quot.exp.congr_of_eventuallyEq hev⟩
  have hnum : 0 < w * (u * log u) - S * log S := sub_pos.mpr hconv
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
  positivity

/-- **Strict monotonicity of the two-point weighted power mean in order $p$**: for $x > 0$ with
$x \ne 1$ and weight $w \in (0, 1)$, `p ↦ Real.binPowerMean p x w` is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_binPowerMean_order {x w : ℝ} (hx : 0 < x) (hx1 : x ≠ 1)
    (hw : w ∈ Set.Ioo 0 1) : StrictMono (fun p ↦ binPowerMean p x w) := by
  have hcont := continuous_binPowerMean_order hx hw.1.le hw.2.le
  have hneg : StrictMonoOn (fun p ↦ binPowerMean p x w) (Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 0) hcont.continuousOn fun p hp ↦ ?_
    rw [interior_Iic, mem_Iio] at hp
    obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_binPowerMean_order_pos hp.ne hx hx1 hw
    rwa [hd.deriv]
  have hpos : StrictMonoOn (fun p ↦ binPowerMean p x w) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun p hp ↦ ?_
    rw [interior_Ici, mem_Ioi] at hp
    obtain ⟨d, hd_pos, hd⟩ := hasDerivAt_binPowerMean_order_pos hp.ne' hx hx1 hw
    rwa [hd.deriv]
  intro p q hpq
  rcases le_or_gt q 0 with hq0 | hq0
  · exact hneg (hpq.le.trans hq0) hq0 hpq
  · rcases le_or_gt 0 p with hp0 | hp0
    · exact hpos hp0 hq0.le hpq
    · exact (hneg hp0.le le_rfl hp0).trans (hpos le_rfl hq0.le hq0)

/-! ### 2. Identric Mean Specialization (`identricMean_one_one_sub`) -/

/-- Evaluation of `PaperLib.Real.identricMean 1 (1 - x)` for $x \in (0, 1)$. -/
theorem identricMean_one_one_sub {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    PaperLib.Real.identricMean 1 (1 - x) = exp (- (1 - x) * log (1 - x) / x - 1) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hne : (1 : ℝ) ≠ 1 - x := by linarith [hx.1]
  rw [PaperLib.Real.identricMean_of_pos_ne_exp_sub_one one_pos h1x hne, log_one, mul_zero,
    sub_zero]
  congr 1
  have hx0 : x ≠ 0 := hx.1.ne'
  field_simp [hx0]; ring

/-! ### 3. Carlson's Gaussian Hypergeometric Mean (`hypergeomMean`) -/

/-- Carlson's Gaussian hypergeometric mean $M(a, b, c; x)$, defined for $a \ne 0$ by
${}_2F_1(-a, b; c; x)^{1 / a}$ and extended to $a = 0$ by
$\exp\bigl(-\sum_{n=0}^\infty \frac{(b)_{n+1}}{(c)_{n+1}} \frac{x^{n+1}}{n + 1}\bigr)$. -/
def hypergeomMean (a b c x : ℝ) : ℝ :=
  if a = 0 then
    exp (- ∑' n : ℕ, ((ascPochhammer ℝ (n + 1)).eval b /
      (ascPochhammer ℝ (n + 1)).eval c) * (x ^ (n + 1) / ((n : ℝ) + 1)))
  else (ordinaryHypergeometric (-a) b c x) ^ (1 / a)

/-- Unapplied definitional unfolding of `Real.hypergeomMean`. -/
theorem hypergeomMean_def :
    hypergeomMean = fun a b c x ↦
      if a = 0 then exp (- ∑' n : ℕ, ((ascPochhammer ℝ (n + 1)).eval b /
        (ascPochhammer ℝ (n + 1)).eval c) * (x ^ (n + 1) / ((n : ℝ) + 1)))
      else (ordinaryHypergeometric (-a) b c x) ^ (1 / a) := (rfl)

/-- Pointwise evaluation of `Real.hypergeomMean`. -/
theorem hypergeomMean_apply (a b c x : ℝ) :
    hypergeomMean a b c x =
      if a = 0 then exp (- ∑' n : ℕ, ((ascPochhammer ℝ (n + 1)).eval b /
        (ascPochhammer ℝ (n + 1)).eval c) * (x ^ (n + 1) / ((n : ℝ) + 1)))
      else (ordinaryHypergeometric (-a) b c x) ^ (1 / a) := (rfl)

/-- At order $a = 0$, `Real.hypergeomMean` evaluates to its exponential power-series limit. -/
@[simp, grind =]
theorem hypergeomMean_zero_order (b c x : ℝ) :
    hypergeomMean 0 b c x = exp (- ∑' n : ℕ, ((ascPochhammer ℝ (n + 1)).eval b /
      (ascPochhammer ℝ (n + 1)).eval c) * (x ^ (n + 1) / ((n : ℝ) + 1))) := by
  simp [hypergeomMean_apply]

/-- For $a \ne 0$, `Real.hypergeomMean a b c x` equals ${}_2F_1(-a, b; c; x)^{1 / a}$. -/
theorem hypergeomMean_of_ne_zero {a : ℝ} (ha : a ≠ 0) (b c x : ℝ) :
    hypergeomMean a b c x = (ordinaryHypergeometric (-a) b c x) ^ (1 / a) := by
  simp [hypergeomMean_apply, ha]

/-- At argument $x = 0$, `Real.hypergeomMean a b c 0 = 1` for all parameters $a, b, c$. -/
@[simp, grind =]
theorem hypergeomMean_zero_arg (a b c : ℝ) : hypergeomMean a b c 0 = 1 := by
  by_cases ha : a = 0 <;> simp [hypergeomMean_apply, ha]

/-- At order $a = 1$ with $c \ne 0$, `Real.hypergeomMean 1 b c x = 1 - (b / c) * x`. -/
theorem hypergeomMean_one_order (b : ℝ) {c : ℝ} (hc : c ≠ 0) (x : ℝ) :
    hypergeomMean 1 b c x = 1 - b / c * x := by
  rw [hypergeomMean_of_ne_zero one_ne_zero, div_one, rpow_one, ordinaryHypergeometric,
    ordinaryHypergeometric_sum_eq, tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, ascPochhammer_zero, eval_one, mul_one,
      pow_zero, smul_eq_mul, Nat.factorial_one, ascPochhammer_one, eval_X, one_mul, pow_one]
    field_simp [hc]; ring
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have h0 : (ascPochhammer ℝ n).eval (-(1 : ℝ)) = 0 := by
      simpa using ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) (k := 1) (by omega)
    simp [h0]

private lemma ordinaryHypergeometric_zero_left (b c x : ℝ) :
    ordinaryHypergeometric 0 b c x = 1 := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h0 : (ascPochhammer ℝ (m + 1)).eval (0 : ℝ) = 0 := by simp
    simp [h0]

/-- **Strict positivity of ${}_2F_1(-a, b; c; x)$ on $(-1, 1)$**: for all $a \in \mathbb{R}$,
$0 < b < c$, and $|x| < 1$, `0 < ordinaryHypergeometric (-a) b c x`. -/
theorem ordinaryHypergeometric_pos_of_pos_lt (a : ℝ) {b c x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hx : |x| < 1) : 0 < ordinaryHypergeometric (-a) b c x := by
  have hcb : 0 < c - b := sub_pos.mpr hbc
  have hc_pos : 0 < c := hb.trans hbc
  rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_eq_euler_integral (-a) hb hbc hx]
  simp only [neg_neg]
  have hgam_pos : 0 < Gamma c / (Gamma b * Gamma (c - b)) := by
    positivity [Gamma_pos_of_pos hc_pos, Gamma_pos_of_pos hb, Gamma_pos_of_pos hcb]
  let m : ℝ := min ((1 - |x|) ^ a) ((1 + |x|) ^ a)
  have h1mx : 0 < 1 - |x| := sub_pos.mpr hx
  have hm_pos : 0 < m := lt_min (rpow_pos_of_pos h1mx a) (rpow_pos_of_pos (by positivity) a)
  let w : ℝ → ℝ := fun t ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1)
  have hw_int : IntervalIntegrable w MeasureTheory.volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hb hcb
  have hcont_fac : ContinuousOn (fun t : ℝ ↦ (1 - x * t) ^ a) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.rpow_const (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun t ht ↦ Or.inl ?_
    have hxt : |x * t| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_right (abs_nonneg x) ht.2
    linarith [le_abs_self (x * t)]
  have hint_prod : IntervalIntegrable (fun t ↦ w t * (1 - x * t) ^ a) MeasureTheory.volume 0 1 :=
    hw_int.mul_continuousOn hcont_fac
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, m * w t ≤ w t * (1 - x * t) ^ a := fun t ht ↦ by
    have hw_nn : 0 ≤ w t := mul_nonneg (rpow_nonneg ht.1 _) (rpow_nonneg (sub_nonneg.mpr ht.2) _)
    have hxt_abs : |x * t| ≤ |x| := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_right (abs_nonneg x) ht.2
    have hlo : 1 - |x| ≤ 1 - x * t := by linarith [le_abs_self (x * t)]
    have hhi : 1 - x * t ≤ 1 + |x| := by linarith [neg_le_abs (x * t)]
    have hm_le : m ≤ (1 - x * t) ^ a := by
      rcases le_or_gt 0 a with ha0 | ha0
      · exact (min_le_left _ _).trans (rpow_le_rpow h1mx.le hlo ha0)
      · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos (h1mx.trans_le hlo) hhi ha0.le)
    nlinarith
  have hint_mono :=
    intervalIntegral.integral_mono_on zero_le_one (hw_int.const_mul m) hint_prod hlow
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have hbeta_eval : Gamma c / (Gamma b * Gamma (c - b)) * ∫ t in (0 : ℝ)..1, w t = 1 := by
    have h0 := ordinaryHypergeometric_eq_euler_integral 0 hb hbc (by norm_num : |(0 : ℝ)| < 1)
    rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_zero_left] at h0
    simpa [w] using h0.symm
  have hbeta_pos : 0 < ∫ t in (0 : ℝ)..1, w t := by
    by_contra hnp; linarith [mul_nonpos_of_nonneg_of_nonpos hgam_pos.le (not_lt.mp hnp)]
  exact mul_pos hgam_pos ((mul_pos hm_pos hbeta_pos).trans_le hint_mono)

/-- `Real.hypergeomMean a b c x` is strictly positive for all $a \in \mathbb{R}$, $0 < b < c$,
and $|x| < 1$. -/
theorem hypergeomMean_pos (a : ℝ) {b c x : ℝ} (hb : 0 < b) (hbc : b < c) (hx : |x| < 1) :
    0 < hypergeomMean a b c x := by
  by_cases ha : a = 0
  · rw [ha, hypergeomMean_zero_order]; exact exp_pos _
  · rw [hypergeomMean_of_ne_zero ha]
    exact rpow_pos_of_pos (ordinaryHypergeometric_pos_of_pos_lt a hb hbc hx) (1 / a)

private lemma ascPochhammer_eval_pos_of_pos {b : ℝ} (hb : 0 < b) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]; exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-- When $b = c > 0$ and $x \in (0, 1)$, `Real.hypergeomMean a b b x = 1 - x` for all
$a \in \mathbb{R}$. -/
theorem hypergeomMean_eq_one_sub_of_eq (a : ℝ) {b x : ℝ} (hb : 0 < b) (hx : x ∈ Set.Ioo 0 1) :
    hypergeomMean a b b x = 1 - x := by
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  by_cases ha : a = 0
  · rw [ha, hypergeomMean_zero_order]
    have htsum : (∑' n : ℕ, ((ascPochhammer ℝ (n + 1)).eval b / (ascPochhammer ℝ (n + 1)).eval b) *
        (x ^ (n + 1) / ((n : ℝ) + 1))) = - log (1 - x) := by
      refine ((hasSum_pow_div_log_of_abs_lt_one hx_abs).congr_fun fun n ↦ ?_).tsum_eq
      rw [div_self (ascPochhammer_eval_pos_of_pos hb (n + 1)).ne', one_mul]
    rw [htsum, neg_neg, exp_log h1x]
  · rw [hypergeomMean_of_ne_zero ha]
    have hb_ne : ∀ n : ℕ, b + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [ordinaryHypergeometric_euler_transform (-a) b hb_ne hx_abs, sub_self,
      ordinaryHypergeometric_symm _ 0 b x, ordinaryHypergeometric_zero_left, mul_one,
      show b - -a - b = a by ring, ← rpow_mul h1x.le, mul_one_div_cancel ha, rpow_one]

/-- When $a < 0$ and $x \in (0, 1)$, `Real.hypergeomMean a b (-a) x = (1 - x) ^ (-b / a)`. -/
theorem hypergeomMean_neg_self {a b x : ℝ} (ha : a < 0) (hx : x ∈ Set.Ioo 0 1) :
    hypergeomMean a b (-a) x = (1 - x) ^ (-b / a) := by
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have ha_ne : ∀ n : ℕ, -a + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [hypergeomMean_of_ne_zero ha.ne, ordinaryHypergeometric_symm (-a) b (-a) x,
    ordinaryHypergeometric_euler_transform b (-a) ha_ne hx_abs, sub_self,
    ordinaryHypergeometric_symm _ 0 (-a) x, ordinaryHypergeometric_zero_left, mul_one,
    show -a - b - -a = -b by ring, ← rpow_mul h1x.le, show -b * (1 / a) = -b / a by ring]

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (u : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval u = u * (ascPochhammer ℝ n).eval (u + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma pochhammer_ratio_pos_le_one {b c : ℝ} (hb : 0 < b) (hbc : b < c) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c ∧
      (ascPochhammer ℝ n).eval b / (ascPochhammer ℝ n).eval c ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc_pos : 0 < c + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hb_pos : 0 < b + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm]
    refine ⟨mul_pos ih.1 (div_pos hb_pos hc_pos), ?_⟩
    exact (mul_le_mul ih.2 ((div_le_one hc_pos).mpr (by linarith)) (by positivity)
      zero_le_one).trans_eq (one_mul 1)

/-- Uniform derivative of `x ↦ Real.hypergeomMean a b c x` on $(-1, 1)$ for all $a \in \mathbb{R}$
and $0 < b < c$. -/
theorem hasDerivAt_hypergeomMean (a : ℝ) {b c x : ℝ} (hb : 0 < b) (hbc : b < c) (hx : |x| < 1) :
    HasDerivAt (hypergeomMean a b c)
      (- (b / c) * (ordinaryHypergeometric (1 - a) (b + 1) (c + 1) x /
        ordinaryHypergeometric (-a) b c x) * hypergeomMean a b c x) x := by
  have hc_pos : 0 < c := hb.trans hbc
  by_cases ha : a = 0
  · subst ha
    simp only [sub_zero, neg_zero, ordinaryHypergeometric_zero_left, div_one]
    let r : ℝ := (|x| + 1) / 2
    have hr_lt : r < 1 := by dsimp [r]; linarith
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hxr : x ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; dsimp [r]; linarith
    let g : ℕ → ℝ → ℝ := fun n y ↦ ((ascPochhammer ℝ (n + 1)).eval b /
      (ascPochhammer ℝ (n + 1)).eval c) * (y ^ (n + 1) / ((n : ℝ) + 1))
    let g' : ℕ → ℝ → ℝ := fun n y ↦
      ((ascPochhammer ℝ (n + 1)).eval b / (ascPochhammer ℝ (n + 1)).eval c) * y ^ n
    have hg_deriv : ∀ n y, y ∈ Metric.ball (0 : ℝ) r → HasDerivAt (g n) (g' n y) y :=
      fun n y _ ↦ by
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        exact (((hasDerivAt_pow (n + 1) y).div_const ((n : ℝ) + 1)).congr_deriv
          (by push_cast; field_simp [hn1])).const_mul _
    have hg_bound : ∀ n y, y ∈ Metric.ball (0 : ℝ) r → ‖g' n y‖ ≤ r ^ n := fun n y hy ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      have hpr := pochhammer_ratio_pos_le_one hb hbc (n + 1)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpr.1, abs_pow]
      exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg y) n) hpr.2 |>.trans
        (pow_le_pow_left₀ (abs_nonneg y) hy.le n)
    have hd_tsum := hasDerivAt_tsum_of_isPreconnected
      (summable_geometric_of_lt_one hr_pos.le hr_lt) Metric.isOpen_ball
      (convex_ball 0 r).isPreconnected hg_deriv hg_bound (Metric.mem_ball_self hr_pos)
      (summable_zero.congr fun n ↦ by simp [g]) hxr
    have hg'_sum : (∑' n : ℕ, g' n x) = (b / c) * ordinaryHypergeometric 1 (b + 1) (c + 1) x := by
      have hhs := (hasSum_ordinaryHypergeometric (1 : ℝ) (b + 1) (c + 1)
        (by simpa [Real.norm_eq_abs] using hx)).mul_left (b / c)
      refine (hhs.congr_fun fun n ↦ ?_).tsum_eq
      have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      have hc1_ne := (ascPochhammer_eval_pos_of_pos (by positivity : 0 < c + 1) n).ne'
      dsimp [g']
      rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
        eval_ascPochhammer_succ_left_real n b, eval_ascPochhammer_succ_left_real n c]
      field_simp [hn_ne, hc_pos.ne', hc1_ne]
    rw [hg'_sum] at hd_tsum
    have hev : hypergeomMean 0 b c =ᶠ[𝓝 x] fun y ↦ exp (- ∑' n : ℕ, g n y) :=
      Eventually.of_forall fun y ↦ hypergeomMean_zero_order b c y
    refine (hd_tsum.neg.exp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hypergeomMean_zero_order]; dsimp [g]; ring
  · have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hF_pos := ordinaryHypergeometric_pos_of_pos_lt a hb hbc hx
    have hd_F := hasDerivAt_ordinaryHypergeometric (-a) b hc_ne
      (by simpa [Real.norm_eq_abs] using hx)
    have hev : hypergeomMean a b c =ᶠ[𝓝 x] fun y ↦ (ordinaryHypergeometric (-a) b c y) ^ (1 / a) :=
      Eventually.of_forall fun y ↦ hypergeomMean_of_ne_zero ha b c y
    refine ((hd_F.rpow_const (p := 1 / a) (Or.inl hF_pos.ne')).congr_of_eventuallyEq
      hev).congr_deriv ?_
    rw [hypergeomMean_of_ne_zero ha, rpow_sub hF_pos, rpow_one, show -a + 1 = 1 - a by ring]
    field_simp [ha, hc_pos.ne', hF_pos.ne']

/-! #### Parameter Differentiation of ${}_2F_1(-t, b; c; x)$ at $t = 0$ -/

private def pochNegQuot (m : ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ Finset.range m, ((j : ℝ) + 1 - t) / ((j : ℝ) + 2)

private lemma pochNegQuot_eq_ascPochhammer (m : ℕ) (t : ℝ) :
    ((m + 1)! : ℝ)⁻¹ * (ascPochhammer ℝ (m + 1)).eval (-t) = (-t) * pochNegQuot m t := by
  induction m with
  | zero => simp [pochNegQuot]
  | succ m ih =>
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hm1 : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, Nat.factorial_succ, Nat.cast_mul, mul_inv,
      ascPochhammer_succ_eval, pochNegQuot, Finset.prod_range_succ, ← pochNegQuot,
      show ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl, ← mul_assoc (-t), ← ih]
    field_simp [hm2, hm1]; ring

private lemma pochNegQuot_zero (m : ℕ) : pochNegQuot m 0 = 1 / ((m : ℝ) + 1) := by
  induction m with
  | zero => simp [pochNegQuot]
  | succ m ih =>
    rw [pochNegQuot, Finset.prod_range_succ, ← pochNegQuot, ih]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    push_cast; field_simp [hm1, hm2]; ring

private lemma pochNegQuot_mul_factorial (m : ℕ) (t : ℝ) :
    pochNegQuot m t * ((m + 1)! : ℝ) = (ascPochhammer ℝ m).eval (1 - t) := by
  induction m with
  | zero => simp [pochNegQuot]
  | succ m ih =>
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    rw [pochNegQuot, Finset.prod_range_succ, ← pochNegQuot, show m + 1 + 1 = (m + 1) + 1 from rfl,
      Nat.factorial_succ, Nat.cast_mul, show ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 by push_cast; ring,
      ascPochhammer_succ_eval, ← ih]
    field_simp [hm2]; ring

private lemma ascPochhammer_eval_nonneg {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    0 ≤ (ascPochhammer ℝ m).eval u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) m])

private lemma ascPochhammer_mono_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (m : ℕ) :
    (ascPochhammer ℝ m).eval u ≤ (ascPochhammer ℝ m).eval v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (ascPochhammer_eval_nonneg (hu.trans huv) m)

private lemma pochNegQuot_nonneg {t : ℝ} (ht : t ≤ 1 / 2) (m : ℕ) : 0 ≤ pochNegQuot m t :=
  Finset.prod_nonneg fun j _ ↦ div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by positivity)

private lemma hasDerivAt_pochNegQuot {t : ℝ} (ht : t < 1 / 2) (m : ℕ) :
    HasDerivAt (pochNegQuot m)
      (- pochNegQuot m t * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1 - t)) t := by
  induction m with
  | zero =>
    simp only [pochNegQuot, Finset.prod_range_zero, Finset.sum_range_zero, mul_zero]
    exact hasDerivAt_const t 1
  | succ m ih =>
    have hmt : (m : ℝ) + 1 - t ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hfac : HasDerivAt (fun s : ℝ ↦ ((m : ℝ) + 1 - s) / ((m : ℝ) + 2))
        (-1 / ((m : ℝ) + 2)) t := by
      simpa [neg_div] using ((hasDerivAt_const t ((m : ℝ) + 1)).sub (hasDerivAt_id' t)).div_const
        ((m : ℝ) + 2)
    have hev : pochNegQuot (m + 1) =ᶠ[𝓝 t]
        fun s ↦ pochNegQuot m s * (((m : ℝ) + 1 - s) / ((m : ℝ) + 2)) :=
      Eventually.of_forall fun s ↦ by rw [pochNegQuot, Finset.prod_range_succ, ← pochNegQuot]
    refine ((ih.mul hfac).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [pochNegQuot]
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    field_simp [hmt, hm2]; ring

private lemma harmonic_mul_ascPochhammer_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (m : ℕ) :
    (δ / 2) * (∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)) * (ascPochhammer ℝ m).eval (1 + δ) ≤
      (ascPochhammer ℝ m).eval (1 + 2 * δ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hstep1 := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1 + δ + (m : ℝ))
    have hquo : (1 + δ + (m : ℝ)) / ((m : ℝ) + 1) ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hpmono := ascPochhammer_mono_nonneg (by positivity : 0 ≤ 1 + δ)
      (by linarith : 1 + δ ≤ 1 + 2 * δ) m
    have hp_nn := ascPochhammer_eval_nonneg (by positivity : 0 ≤ 1 + δ) m
    have hstep2 : (δ / 2) * (1 / ((m : ℝ) + 1)) *
        ((ascPochhammer ℝ m).eval (1 + δ) * (1 + δ + (m : ℝ))) ≤
        δ * (ascPochhammer ℝ m).eval (1 + 2 * δ) := by
      calc (δ / 2) * (1 / ((m : ℝ) + 1)) *
            ((ascPochhammer ℝ m).eval (1 + δ) * (1 + δ + (m : ℝ)))
          = ((δ / 2) * ((1 + δ + (m : ℝ)) / ((m : ℝ) + 1))) *
              (ascPochhammer ℝ m).eval (1 + δ) := by ring
        _ ≤ δ * (ascPochhammer ℝ m).eval (1 + δ) := mul_le_mul_of_nonneg_right (by nlinarith) hp_nn
        _ ≤ δ * (ascPochhammer ℝ m).eval (1 + 2 * δ) := mul_le_mul_of_nonneg_left hpmono hδ0.le
    linarith

private lemma coeff_pos_of_pos_params {u b c : ℝ} (hu : 0 < u) (hb : 0 < b) (hc : 0 < c)
    (n : ℕ) : 0 < ordinaryHypergeometricCoefficient u b c n := by
  rw [ordinaryHypergeometricCoefficient]
  have hn_pos : (0 : ℝ) < n ! := Nat.cast_pos.mpr n.factorial_pos
  positivity [ascPochhammer_eval_pos_of_pos hu n, ascPochhammer_eval_pos_of_pos hb n,
    ascPochhammer_eval_pos_of_pos hc n]

private lemma summable_pochhammer_ratio_div_succ {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    Summable (fun m : ℕ ↦
      ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) / ((m : ℝ) + 1)) := by
  let δ : ℝ := (c - b) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hc_pos : 0 < c := hb.trans hbc
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsum := ((summable_nat_add_iff 1).mpr
    (summable_ordinaryHypergeometricCoefficient (a := δ) (b := b) (c := c) hc_ne
      (by dsimp [δ]; linarith))).mul_left (1 / δ)
  refine Summable.of_nonneg_of_le
    (fun m ↦ div_nonneg (pochhammer_ratio_pos_le_one hb hbc (m + 1)).1.le (by positivity))
    (fun m ↦ ?_) hsum
  rw [abs_of_pos (coeff_pos_of_pos_params hδ hb hc_pos (m + 1))]
  have hq : 1 / ((m : ℝ) + 1) ≤ (ascPochhammer ℝ m).eval (1 + δ) / ((m + 1)! : ℝ) := by
    rw [← pochNegQuot_zero m, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)),
      pochNegQuot_mul_factorial, sub_zero]
    exact ascPochhammer_mono_nonneg zero_le_one (by linarith) m
  calc ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) / ((m : ℝ) + 1)
      = ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) *
          (1 / ((m : ℝ) + 1)) := div_eq_mul_one_div _ _
    _ ≤ ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) *
          ((ascPochhammer ℝ m).eval (1 + δ) / ((m + 1)! : ℝ)) :=
        mul_le_mul_of_nonneg_left hq (pochhammer_ratio_pos_le_one hb hbc (m + 1)).1.le
    _ = 1 / δ * ordinaryHypergeometricCoefficient δ b c (m + 1) := by
        rw [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left_real m δ,
          show δ + 1 = 1 + δ by ring]
        have hm1 : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hc1 := (ascPochhammer_eval_pos_of_pos hc_pos (m + 1)).ne'
        field_simp [hδ.ne', hm1, hc1]

private lemma hasDerivAt_tsum_hypergeomCoeff_zero {b c x : ℝ} (hb : 0 < b) (hbc : b < c)
    (hx : |x| ≤ 1) :
    HasDerivAt (fun t ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient (-t) b c n * x ^ n)
      (- ∑' m : ℕ, ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) *
        (x ^ (m + 1) / ((m : ℝ) + 1))) 0 := by
  have hc_pos : 0 < c := hb.trans hbc
  let δ : ℝ := min ((c - b) / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_cb : δ ≤ (c - b) / 4 := min_le_left _ _
  let g : ℕ → ℝ → ℝ := fun n t ↦ ordinaryHypergeometricCoefficient (-t) b c n * x ^ n
  let g' : ℕ → ℝ → ℝ := fun n t ↦ match n with
    | 0 => 0
    | m + 1 =>
      ((- pochNegQuot m t + t * pochNegQuot m t * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1 - t)) *
        ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c)) * x ^ (m + 1)
  let u : ℕ → ℝ := fun n ↦ match n with
    | 0 => 0
    | m + 1 => (5 / (2 * δ)) * |ordinaryHypergeometricCoefficient (2 * δ) b c (m + 1)|
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr
      (summable_ordinaryHypergeometricCoefficient (a := 2 * δ) (b := b) (c := c) hc_ne
        (by linarith))).mul_left (5 / (2 * δ))
  have hg_deriv : ∀ n t, t ∈ Metric.ball (0 : ℝ) δ → HasDerivAt (g n) (g' n t) t := fun n t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    cases n with
    | zero =>
      have heq : g 0 = fun _ ↦ 1 := by ext s; simp [g, ordinaryHypergeometricCoefficient]
      rw [heq]; exact hasDerivAt_const t 1
    | succ m =>
      have ht_half : t < 1 / 2 := (le_abs_self t).trans_lt (ht.trans_le hδ_half)
      have hd_prod := ((hasDerivAt_id' t).neg.mul (hasDerivAt_pochNegQuot ht_half m)).mul_const
        (((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) * x ^ (m + 1))
      have hev : g (m + 1) =ᶠ[𝓝 t] fun s ↦ ((-s) * pochNegQuot m s) *
          (((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) * x ^ (m + 1)) :=
        Eventually.of_forall fun s ↦ by
          dsimp [g]; rw [ordinaryHypergeometricCoefficient, pochNegQuot_eq_ascPochhammer]; ring
      exact (hd_prod.congr_of_eventuallyEq hev).congr_deriv (by dsimp [g']; ring)
  have hg_bound : ∀ n t, t ∈ Metric.ball (0 : ℝ) δ → ‖g' n t‖ ≤ u n := fun n t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    cases n with
    | zero => simp [g', u]
    | succ m =>
      rw [Real.norm_eq_abs]
      have ht_le : |t| ≤ δ := ht.le
      have ht_hi : t ≤ 1 / 2 := (le_abs_self t).trans (ht_le.trans hδ_half)
      have ht_lo : -δ ≤ t := by linarith [neg_le_abs t]
      have hQ_nn : 0 ≤ pochNegQuot m t := pochNegQuot_nonneg ht_hi m
      have hQ_le : pochNegQuot m t ≤ (ascPochhammer ℝ m).eval (1 + δ) / ((m + 1)! : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _)), pochNegQuot_mul_factorial]
        exact ascPochhammer_mono_nonneg (by linarith) (by linarith) m
      have hQ_le2 : pochNegQuot m t ≤ (ascPochhammer ℝ m).eval (1 + 2 * δ) / ((m + 1)! : ℝ) :=
        hQ_le.trans (div_le_div_of_nonneg_right
          (ascPochhammer_mono_nonneg (by linarith) (by linarith : 1 + δ ≤ 1 + 2 * δ) m)
          (Nat.cast_nonneg _))
      have hsum_le : ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1 - t) ≤
          2 * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj1 : 0 < (j : ℝ) + 1 := by positivity
        have hden : ((j : ℝ) + 1) / 2 ≤ (j : ℝ) + 1 - t := by linarith [Nat.cast_nonneg (α := ℝ) j]
        exact (one_div_le_one_div_of_le (half_pos hj1) hden).trans_eq (by field_simp [hj1.ne'])
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1 - t) :=
        Finset.sum_nonneg fun j _ ↦ by
          have : 0 < (j : ℝ) + 1 - t := by linarith [Nat.cast_nonneg (α := ℝ) j]
          positivity
      have hQ_rhs_nn : 0 ≤ (ascPochhammer ℝ m).eval (1 + δ) / ((m + 1)! : ℝ) :=
        div_nonneg (ascPochhammer_eval_nonneg (by positivity) m) (Nat.cast_nonneg _)
      have hterm2 : |t * pochNegQuot m t * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1 - t)| ≤
          4 * ((ascPochhammer ℝ m).eval (1 + 2 * δ) / ((m + 1)! : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hQ_nn, abs_of_nonneg hsum_nn]
        have h1 := mul_le_mul (mul_le_mul ht_le hQ_le hQ_nn hδ_pos.le) hsum_le hsum_nn
          (mul_nonneg hδ_pos.le hQ_rhs_nn)
        have h4 := mul_le_mul_of_nonneg_left
          (harmonic_mul_ascPochhammer_le hδ_pos (by linarith) m) (by norm_num : (0 : ℝ) ≤ 4)
        have hdiv := div_le_div_of_nonneg_right h4 (Nat.cast_nonneg (m + 1)!)
        refine h1.trans ?_
        calc (δ * ((ascPochhammer ℝ m).eval (1 + δ) / ((m + 1)! : ℝ))) *
              (2 * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1))
            = (4 * ((δ / 2) * (∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1)) *
                (ascPochhammer ℝ m).eval (1 + δ))) / ((m + 1)! : ℝ) := by ring
          _ ≤ 4 * ((ascPochhammer ℝ m).eval (1 + 2 * δ) / ((m + 1)! : ℝ)) := by
              simpa only [mul_div_assoc] using hdiv
      have hcomb : |- pochNegQuot m t +
          t * pochNegQuot m t * ∑ j ∈ Finset.range m, 1 / ((j : ℝ) + 1 - t)| ≤
          5 * ((ascPochhammer ℝ m).eval (1 + 2 * δ) / ((m + 1)! : ℝ)) := by
        refine (abs_add_le _ _).trans ?_; rw [abs_neg, abs_of_nonneg hQ_nn]; linarith
      have hpr := pochhammer_ratio_pos_le_one hb hbc (m + 1)
      have hxpow : |x ^ (m + 1)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
      have hc2_pos := coeff_pos_of_pos_params (by positivity : 0 < 2 * δ) hb hc_pos (m + 1)
      dsimp [g', u]
      rw [abs_mul, abs_mul, abs_of_pos hpr.1, abs_of_pos hc2_pos]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hcomb hpr.1.le) hxpow (abs_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num)
          (div_nonneg (ascPochhammer_eval_nonneg (by positivity) m) (Nat.cast_nonneg _)))
          hpr.1.le)).trans_eq ?_
      rw [mul_one, ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left_real m (2 * δ),
        show 2 * δ + 1 = 1 + 2 * δ by ring]
      have hm1 : ((m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hc1 := (ascPochhammer_eval_pos_of_pos hc_pos (m + 1)).ne'
      field_simp [hδ_pos.ne', hm1, hc1]
  have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ_pos
  have hg0 : Summable (fun n ↦ g n 0) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [g, ordinaryHypergeometricCoefficient]
  have hd := hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
    (convex_ball 0 δ).isPreconnected hg_deriv hg_bound h0_mem hg0 h0_mem
  refine hd.congr_deriv ?_
  have hsum_g' : Summable (fun n ↦ g' n 0) := hu_sum.of_norm_bounded fun n ↦ hg_bound n 0 h0_mem
  rw [← hsum_g'.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, g', zero_add, ← tsum_neg]
  exact tsum_congr fun m ↦ by rw [pochNegQuot_zero]; ring

/-- **Order continuity of `Real.hypergeomMean` at $a = 0$**: for $0 < b < c$ and $|x| < 1$,
$\lim_{a \to 0} M(a, b, c; x) = M(0, b, c; x)$. -/
theorem tendsto_hypergeomMean_zero_order {b c x : ℝ} (hb : 0 < b) (hbc : b < c) (hx : |x| < 1) :
    Tendsto (fun a ↦ hypergeomMean a b c x) (𝓝 0) (𝓝 (hypergeomMean 0 b c x)) := by
  refine (continuousAt_iff_punctured_nhds.mpr ?_).tendsto
  have hev_F : (fun a ↦ ordinaryHypergeometric (-a) b c x) =ᶠ[𝓝 0]
      fun t ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient (-t) b c n * x ^ n :=
    Eventually.of_forall fun a ↦
      (hasSum_ordinaryHypergeometric (-a) b c (by simpa [Real.norm_eq_abs] using hx)).tsum_eq.symm
  have hd_F := (hasDerivAt_tsum_hypergeomCoeff_zero hb hbc hx.le).congr_of_eventuallyEq hev_F
  have h0 : ordinaryHypergeometric (-0 : ℝ) b c x = 1 := by
    rw [neg_zero, ordinaryHypergeometric_zero_left]
  have hd_log : HasDerivAt (fun a ↦ log (ordinaryHypergeometric (-a) b c x))
      (- ∑' m : ℕ, ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) *
        (x ^ (m + 1) / ((m : ℝ) + 1))) 0 :=
    (hd_F.log (by rw [h0]; exact one_ne_zero)).congr_deriv (by rw [h0, div_one])
  have hslope := hd_log.tendsto_slope_zero
  simp only [neg_zero, ordinaryHypergeometric_zero_left, log_one, zero_add, sub_zero,
    smul_eq_mul] at hslope
  have hexp := (continuous_exp.tendsto _).comp hslope
  rw [← hypergeomMean_zero_order] at hexp
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [mem_compl_singleton_iff] at ha
  rw [hypergeomMean_of_ne_zero ha,
    rpow_def_of_pos (ordinaryHypergeometric_pos_of_pos_lt a hb hbc hx)]
  dsimp only [Function.comp_def]; congr 1; ring

/-- At $(a, b, c) = (0, 1, 2)$, `Real.hypergeomMean 0 1 2 x` coincides with Stolarsky's identric
mean `PaperLib.Real.identricMean 1 (1 - x)` for all $x \in (0, 1)$. -/
theorem hypergeomMean_zero_one_two {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    hypergeomMean 0 1 2 x = PaperLib.Real.identricMean 1 (1 - x) := by
  have hx_abs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hs1 := hasSum_pow_div_log_of_abs_lt_one hx_abs
  have hs2 : HasSum (fun n : ℕ ↦ x ^ (n + 2) / ((n : ℝ) + 2)) (- log (1 - x) - x) := by
    have h := (hasSum_nat_add_iff' 1).mpr hs1
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
    exact h.congr_fun fun n ↦ by rw [show n + 1 + 1 = n + 2 from rfl]; push_cast; ring
  have hdiff := hs1.sub (hs2.mul_left (1 / x))
  have hterm_eq : (fun n : ℕ ↦
      ((ascPochhammer ℝ (n + 1)).eval (1 : ℝ) / (ascPochhammer ℝ (n + 1)).eval (2 : ℝ)) *
        (x ^ (n + 1) / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ x ^ (n + 1) / ((n : ℝ) + 1) - (1 / x) * (x ^ (n + 2) / ((n : ℝ) + 2)) := by
    ext n
    have hp2 : (ascPochhammer ℝ (n + 1)).eval (2 : ℝ) = ((n : ℝ) + 2) * ((n + 1)! : ℝ) := by
      have h := eval_ascPochhammer_succ_left_real (n + 1) 1
      rw [one_add_one_eq_two, one_mul, ascPochhammer_eval_one,
        show n + 1 + 1 = (n + 1).succ from rfl, Nat.factorial_succ, Nat.cast_mul] at h
      rw [← h]; push_cast; ring
    rw [ascPochhammer_eval_one, hp2, pow_succ x (n + 1)]
    have hn1_fac : ((n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    field_simp [hn1_fac, hn1, hn2, hx_ne]; ring
  rw [hypergeomMean_zero_order, hterm_eq, hdiff.tsum_eq, identricMean_one_one_sub hx]
  congr 1; field_simp [hx_ne]; ring

/-! ### 4. Endpoint Power-Mean Orders & Left Boundary Limit -/

/-- The first ($x \to 0^+$ curvature) power-mean order $p_1(a, c) = (a + c) / (1 + c)$. -/
def hypergeomFirstOrder (a c : ℝ) : ℝ := (a + c) / (1 + c)

/-- Unapplied definitional unfolding of `Real.hypergeomFirstOrder`. -/
theorem hypergeomFirstOrder_def : hypergeomFirstOrder = fun a c ↦ (a + c) / (1 + c) := (rfl)

/-- Pointwise evaluation of `Real.hypergeomFirstOrder`. -/
@[simp, grind =]
theorem hypergeomFirstOrder_apply (a c : ℝ) : hypergeomFirstOrder a c = (a + c) / (1 + c) := (rfl)

/-- The second ($x \to 1^-$ boundary) power-mean order $p_2(a, b, c)$, matching
$\lim_{x \to 1^-} M(a, b, c; x) = (1 - b / c)^{1 / p_2(a, b, c)}$. -/
def hypergeomSecondOrder (a b c : ℝ) : ℝ :=
  if a = 0 then log (1 - b / c) / (digamma (c - b) - digamma c)
  else a * log (1 - b / c) / log (Gamma c * Gamma (c + a - b) / (Gamma (c + a) * Gamma (c - b)))

/-- Unapplied definitional unfolding of `Real.hypergeomSecondOrder`. -/
theorem hypergeomSecondOrder_def :
    hypergeomSecondOrder = fun a b c ↦
      if a = 0 then log (1 - b / c) / (digamma (c - b) - digamma c)
      else a * log (1 - b / c) /
        log (Gamma c * Gamma (c + a - b) / (Gamma (c + a) * Gamma (c - b))) := (rfl)

/-- Pointwise evaluation of `Real.hypergeomSecondOrder`. -/
theorem hypergeomSecondOrder_apply (a b c : ℝ) :
    hypergeomSecondOrder a b c =
      if a = 0 then log (1 - b / c) / (digamma (c - b) - digamma c)
      else a * log (1 - b / c) /
        log (Gamma c * Gamma (c + a - b) / (Gamma (c + a) * Gamma (c - b))) := (rfl)

/-- At $a = 0$, `Real.hypergeomSecondOrder 0 b c` equals
`log (1 - b / c) / (digamma (c - b) - digamma c)`. -/
@[simp, grind =]
theorem hypergeomSecondOrder_zero (b c : ℝ) :
    hypergeomSecondOrder 0 b c = log (1 - b / c) / (digamma (c - b) - digamma c) := by
  simp [hypergeomSecondOrder_apply]

/-- Off $a = 0$, `Real.hypergeomSecondOrder a b c` is expressed via the logarithmic Gamma ratio. -/
theorem hypergeomSecondOrder_of_ne_zero {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    hypergeomSecondOrder a b c = a * log (1 - b / c) /
      log (Gamma c * Gamma (c + a - b) / (Gamma (c + a) * Gamma (c - b))) := by
  simp [hypergeomSecondOrder_apply, ha]

private lemma log_one_sub_div_neg {b c : ℝ} (hb : 0 < b) (hbc : b < c) : log (1 - b / c) < 0 :=
  log_neg (sub_pos.mpr ((div_lt_one (hb.trans hbc)).mpr hbc))
    (sub_lt_self 1 (div_pos hb (hb.trans hbc)))

/-- At $a = 1$ with $0 < b < c$, `Real.hypergeomSecondOrder 1 b c = 1`. -/
theorem hypergeomSecondOrder_one {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    hypergeomSecondOrder 1 b c = 1 := by
  have hc_pos : 0 < c := hb.trans hbc
  have hcb_pos : 0 < c - b := sub_pos.mpr hbc
  rw [hypergeomSecondOrder_of_ne_zero one_ne_zero, one_mul,
    show c + 1 - b = (c - b) + 1 by ring, Gamma_add_one hc_pos.ne', Gamma_add_one hcb_pos.ne',
    show Gamma c * ((c - b) * Gamma (c - b)) / (c * Gamma c * Gamma (c - b)) = 1 - b / c by
      field_simp [hc_pos.ne', (Gamma_pos_of_pos hc_pos).ne', (Gamma_pos_of_pos hcb_pos).ne']]
  exact div_self (log_one_sub_div_neg hb hbc).ne

private def logGammaRatio (b c a : ℝ) : ℝ :=
  log (Gamma c * Gamma (c + a - b) / (Gamma (c + a) * Gamma (c - b)))

private lemma logGammaRatio_eq_sum {a b c : ℝ} (hb : 0 < b) (hbc : b < c) (ha : b - c < a) :
    logGammaRatio b c a =
      log (Gamma c) + log (Gamma (c + a - b)) - log (Gamma (c + a)) - log (Gamma (c - b)) := by
  have hGc := Gamma_pos_of_pos (hb.trans hbc); have hGcb := Gamma_pos_of_pos (sub_pos.mpr hbc)
  have hGcab := Gamma_pos_of_pos (by linarith : 0 < c + a - b)
  have hGca := Gamma_pos_of_pos (by linarith : 0 < c + a)
  rw [logGammaRatio, log_div (mul_pos hGc hGcab).ne' (mul_pos hGca hGcb).ne',
    log_mul hGc.ne' hGcab.ne', log_mul hGca.ne' hGcb.ne']; ring

private lemma hasDerivAt_logGammaRatio {a b c : ℝ} (hb : 0 < b) (hbc : b < c) (ha : b - c < a) :
    HasDerivAt (logGammaRatio b c) (digamma (c + a - b) - digamma (c + a)) a := by
  have hcab_ne : ∀ m : ℕ, c + a - b ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hca_ne : ∀ m : ℕ, c + a ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd1 : HasDerivAt (fun t ↦ log (Gamma (c + t - b))) (digamma (c + a - b)) a := by
    simpa [Function.comp_def] using
      (hasDerivAt_log_Gamma hcab_ne).comp a (((hasDerivAt_id' a).const_add c).sub_const b)
  have hd2 : HasDerivAt (fun t ↦ log (Gamma (c + t))) (digamma (c + a)) a := by
    simpa [Function.comp_def] using
      (hasDerivAt_log_Gamma hca_ne).comp a ((hasDerivAt_id' a).const_add c)
  have hd :=
    (((hasDerivAt_const a (log (Gamma c))).add hd1).sub hd2).sub_const (log (Gamma (c - b)))
  have hev : logGammaRatio b c =ᶠ[𝓝 a] fun t ↦
      log (Gamma c) + log (Gamma (c + t - b)) - log (Gamma (c + t)) - log (Gamma (c - b)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with t ht; exact logGammaRatio_eq_sum hb hbc ht
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- **Continuity of `Real.hypergeomSecondOrder` at $a = 0$**: for $0 < b < c$,
$\lim_{a \to 0} p_2(a, b, c) = p_2(0, b, c)$. -/
theorem tendsto_hypergeomSecondOrder_zero {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    Tendsto (fun a ↦ hypergeomSecondOrder a b c) (𝓝 0) (𝓝 (hypergeomSecondOrder 0 b c)) := by
  refine (continuousAt_iff_punctured_nhds.mpr ?_).tendsto
  rw [hypergeomSecondOrder_zero]
  have h0_mem : (0 : ℝ) > b - c := by linarith
  have hd := (hasDerivAt_logGammaRatio hb hbc h0_mem).tendsto_slope_zero
  have h0_val : logGammaRatio b c 0 = 0 := by
    rw [logGammaRatio_eq_sum hb hbc h0_mem, add_zero]; ring
  simp only [zero_add, add_zero, h0_val, sub_zero, smul_eq_mul] at hd
  have hdig_lt : digamma (c - b) - digamma c < 0 :=
    sub_neg.mpr (strictMonoOn_digamma_Ioi (sub_pos.mpr hbc) (hb.trans hbc) (by linarith))
  have hquot : Tendsto (fun t ↦ log (1 - b / c) / (t⁻¹ * logGammaRatio b c t)) (𝓝[≠] 0)
      (𝓝 (log (1 - b / c) / (digamma (c - b) - digamma c))) :=
    tendsto_const_nhds.div hd hdig_lt.ne
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [mem_compl_singleton_iff] at ha
  rw [hypergeomSecondOrder_of_ne_zero ha, logGammaRatio]; field_simp [ha]

private lemma strictAntiOn_polygamma_one_Ioi : StrictAntiOn (polygamma 1) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (contDiffOn_polygamma_Ioi 1).continuousOn
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [← polygamma_succ 1 x]
  have hpos := neg_one_pow_mul_polygamma_pos (m := 2) (by omega) hx
  linarith [show (-1 : ℝ) ^ (2 + 1) * polygamma 2 x = - polygamma 2 x by ring]

private lemma hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt digamma (polygamma 1 x) x := by
  have hp := (differentiableAt_polygamma 0 fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
  rwa [funext polygamma_zero, ← polygamma_one] at hp

private lemma strictMonoOn_deriv_logGammaRatio {b c : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun a ↦ digamma (c + a - b) - digamma (c + a)) (Ioi (b - c)) := by
  have hder : ∀ a ∈ Ioi (b - c), HasDerivAt (fun t ↦ digamma (c + t - b) - digamma (c + t))
      (polygamma 1 (c + a - b) - polygamma 1 (c + a)) a := fun a ha ↦ by
    rw [mem_Ioi] at ha
    have hd1 : HasDerivAt (fun t ↦ digamma (c + t - b)) (polygamma 1 (c + a - b)) a := by
      simpa [Function.comp_def] using (hasDerivAt_digamma_of_pos (by linarith)).comp a
        (((hasDerivAt_id' a).const_add c).sub_const b)
    have hd2 : HasDerivAt (fun t ↦ digamma (c + t)) (polygamma 1 (c + a)) a := by
      simpa [Function.comp_def] using (hasDerivAt_digamma_of_pos (by linarith)).comp a
        ((hasDerivAt_id' a).const_add c)
    exact hd1.sub hd2
  refine strictMonoOn_of_deriv_pos (convex_Ioi (b - c))
    (fun a ha ↦ (hder a ha).differentiableAt.continuousAt.continuousWithinAt) fun a ha ↦ ?_
  rw [interior_Ioi] at ha; rw [(hder a ha).deriv]; rw [mem_Ioi] at ha
  exact sub_pos.mpr (strictAntiOn_polygamma_one_Ioi (show (0 : ℝ) < c + a - b by linarith)
    (show (0 : ℝ) < c + a by linarith) (by linarith))

private lemma strictConvexOn_logGammaRatio {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    StrictConvexOn ℝ (Ioi (b - c)) (logGammaRatio b c) := by
  have hmono : StrictMonoOn (deriv (logGammaRatio b c)) (interior (Ioi (b - c))) := by
    rw [interior_Ioi]
    exact (strictMonoOn_deriv_logGammaRatio hb).congr fun a ha ↦
      ((hasDerivAt_logGammaRatio hb hbc ha).deriv).symm
  exact hmono.strictConvexOn_of_deriv (convex_Ioi (b - c))
    fun a ha ↦ (hasDerivAt_logGammaRatio hb hbc ha).differentiableAt.continuousAt.continuousWithinAt

private def secondOrderSlope (b c a : ℝ) : ℝ :=
  if a = 0 then digamma (c - b) - digamma c else logGammaRatio b c a / a

private lemma secondOrderSlope_zero (b c : ℝ) :
    secondOrderSlope b c 0 = digamma (c - b) - digamma c := by simp [secondOrderSlope]

private lemma secondOrderSlope_of_ne_zero {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    secondOrderSlope b c a = logGammaRatio b c a / a := by simp [secondOrderSlope, ha]

private lemma strictMonoOn_secondOrderSlope {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    StrictMonoOn (secondOrderSlope b c) (Ioi (b - c)) := by
  have hconv := strictConvexOn_logGammaRatio hb hbc
  have hd_mono := strictMonoOn_deriv_logGammaRatio (c := c) hb
  have h0_mem : (0 : ℝ) ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith
  have h0_val : logGammaRatio b c 0 = 0 := by
    rw [logGammaRatio_eq_sum hb hbc h0_mem, add_zero]; ring
  have h_lt_zero : ∀ u ∈ Ioi (b - c), u < 0 → secondOrderSlope b c u < secondOrderSlope b c 0 :=
    fun u hu hu0 ↦ by
      have hcont : ContinuousOn (logGammaRatio b c) (Icc u 0) := fun x hx ↦
        (hasDerivAt_logGammaRatio hb hbc
          (hu.trans_le hx.1)).differentiableAt.continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hu0 hcont
        fun x hx ↦ hasDerivAt_logGammaRatio hb hbc (hu.trans hx.1)
      rw [h0_val, zero_sub, zero_sub, neg_div_neg_eq] at hslope
      rw [secondOrderSlope_of_ne_zero hu0.ne, secondOrderSlope_zero, ← hslope]
      simpa using hd_mono (hu.trans hξ.1) h0_mem hξ.2
  have h_gt_zero : ∀ v ∈ Ioi (b - c), 0 < v → secondOrderSlope b c 0 < secondOrderSlope b c v :=
    fun v _ hv0 ↦ by
      have hcont : ContinuousOn (logGammaRatio b c) (Icc 0 v) := fun x hx ↦
        (hasDerivAt_logGammaRatio hb hbc
          (h0_mem.trans_le hx.1)).differentiableAt.continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hv0 hcont
        fun x hx ↦ hasDerivAt_logGammaRatio hb hbc (h0_mem.trans hx.1)
      rw [h0_val, sub_zero, sub_zero] at hslope
      rw [secondOrderSlope_zero, secondOrderSlope_of_ne_zero hv0.ne', ← hslope]
      simpa using hd_mono h0_mem (h0_mem.trans hξ.1) hξ.1
  intro u hu v hv huv
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · rcases lt_trichotomy v 0 with hv0 | rfl | hv0
    · have hw1 : 0 < v / u := div_pos_of_neg_of_neg hv0 hu0
      have hw2 : 0 < 1 - v / u := sub_pos.mpr ((div_lt_one_of_neg hu0).mpr huv)
      have hc := hconv.2 hu h0_mem hu0.ne hw1 hw2 (add_sub_cancel _ _)
      simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ v hu0.ne, h0_val] at hc
      rw [secondOrderSlope_of_ne_zero hu0.ne, secondOrderSlope_of_ne_zero hv0.ne,
        ← neg_div_neg_eq _ u, ← neg_div_neg_eq _ v,
        div_lt_div_iff₀ (neg_pos.mpr hu0) (neg_pos.mpr hv0)]
      have hmul := mul_lt_mul_of_neg_left hc hu0
      linarith [show u * (v / u * logGammaRatio b c u) = v * logGammaRatio b c u by
        field_simp [hu0.ne]]
    · exact h_lt_zero u hu hu0
    · exact (h_lt_zero u hu hu0).trans (h_gt_zero v hv hv0)
  · exact h_gt_zero v hv huv
  · have hv0 : 0 < v := hu0.trans huv
    have hw1 : 0 < u / v := div_pos hu0 hv0
    have hw2 : 0 < 1 - u / v := sub_pos.mpr ((div_lt_one hv0).mpr huv)
    have hc := hconv.2 hv h0_mem hv0.ne' hw1 hw2 (add_sub_cancel _ _)
    simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ u hv0.ne', h0_val] at hc
    rw [secondOrderSlope_of_ne_zero hu0.ne', secondOrderSlope_of_ne_zero hv0.ne',
      div_lt_div_iff₀ hu0 hv0]
    have hmul := mul_lt_mul_of_pos_right hc hv0
    linarith [show u / v * logGammaRatio b c v * v = logGammaRatio b c v * u by
      field_simp [hv0.ne']]

private lemma secondOrderSlope_neg {a b c : ℝ} (hb : 0 < b) (hbc : b < c) (ha : b - c < a) :
    secondOrderSlope b c a < 0 := by
  have h0_mem : (0 : ℝ) ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith
  have hanti : StrictAntiOn (logGammaRatio b c) (Ioi (b - c)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi (b - c))
      (fun x hx ↦
        (hasDerivAt_logGammaRatio hb hbc hx).differentiableAt.continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx; rw [(hasDerivAt_logGammaRatio hb hbc hx).deriv]; rw [mem_Ioi] at hx
    exact sub_neg.mpr (strictMonoOn_digamma_Ioi (by rw [mem_Ioi]; linarith)
      (by rw [mem_Ioi]; linarith) (by linarith))
  have h0_val : logGammaRatio b c 0 = 0 := by
    rw [logGammaRatio_eq_sum hb hbc h0_mem, add_zero]; ring
  rcases lt_trichotomy a 0 with ha0 | rfl | ha0
  · rw [secondOrderSlope_of_ne_zero ha0.ne]
    exact div_neg_of_pos_of_neg (by rw [← h0_val]; exact hanti ha h0_mem ha0) ha0
  · rw [secondOrderSlope_zero]
    exact sub_neg.mpr (strictMonoOn_digamma_Ioi (sub_pos.mpr hbc) (hb.trans hbc) (by linarith))
  · rw [secondOrderSlope_of_ne_zero ha0.ne']
    exact div_neg_of_neg_of_pos (by rw [← h0_val]; exact hanti h0_mem ha ha0) ha0

private lemma hypergeomSecondOrder_eq_div_slope (a b c : ℝ) :
    hypergeomSecondOrder a b c = log (1 - b / c) / secondOrderSlope b c a := by
  by_cases ha : a = 0
  · simp [ha, secondOrderSlope_zero]
  · rw [hypergeomSecondOrder_of_ne_zero ha, secondOrderSlope_of_ne_zero ha, logGammaRatio]
    field_simp [ha]

private lemma secondOrderSlope_one {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    secondOrderSlope b c 1 = log (1 - b / c) := by
  have hc_pos : 0 < c := hb.trans hbc
  have hcb_pos : 0 < c - b := sub_pos.mpr hbc
  have hGc : Gamma c ≠ 0 := (Gamma_pos_of_pos hc_pos).ne'
  have hGcb : Gamma (c - b) ≠ 0 := (Gamma_pos_of_pos hcb_pos).ne'
  rw [secondOrderSlope_of_ne_zero one_ne_zero, div_one, logGammaRatio,
    show c + 1 - b = (c - b) + 1 by ring, Gamma_add_one hc_pos.ne', Gamma_add_one hcb_pos.ne',
    show Gamma c * ((c - b) * Gamma (c - b)) / (c * Gamma c * Gamma (c - b)) = 1 - b / c by
      field_simp [hc_pos.ne', hGc, hGcb]]

/-- **Strict monotonicity of `Real.hypergeomSecondOrder`** on $(b - c, \infty)$ for $0 < b < c$. -/
theorem strictMonoOn_hypergeomSecondOrder {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    StrictMonoOn (fun a ↦ hypergeomSecondOrder a b c) (Set.Ioi (b - c)) := by
  intro u hu v hv huv; dsimp only
  rw [hypergeomSecondOrder_eq_div_slope, hypergeomSecondOrder_eq_div_slope]
  have hL : log (1 - b / c) < 0 := log_one_sub_div_neg hb hbc
  have hSu : secondOrderSlope b c u < 0 := secondOrderSlope_neg hb hbc hu
  have hSv : secondOrderSlope b c v < 0 := secondOrderSlope_neg hb hbc hv
  have hSl := strictMonoOn_secondOrderSlope hb hbc hu hv huv
  rw [← neg_div_neg_eq _ (secondOrderSlope b c u), ← neg_div_neg_eq _ (secondOrderSlope b c v),
    div_lt_div_iff₀ (neg_pos.mpr hSu) (neg_pos.mpr hSv)]
  nlinarith

/-- For $a < 1$, $a \ne 0$, $0 < b$, and $\max(b, b - a) < c$, the secant slope of the logarithmic
Gamma ratio satisfies
$\log\bigl(\Gamma(c)\Gamma(c + a - b) / (\Gamma(c + a)\Gamma(c - b))\bigr) / a < \log(1 - b / c)
< 0$. -/
theorem log_gamma_ratio_div_lt_log_one_sub {a b c : ℝ} (ha : a < 1) (ha0 : a ≠ 0) (hb : 0 < b)
    (hc : max b (b - a) < c) :
    log (Gamma c * Gamma (c + a - b) / (Gamma (c + a) * Gamma (c - b))) / a < log (1 - b / c) ∧
      log (1 - b / c) < 0 := by
  have hbc : b < c := (le_max_left _ _).trans_lt hc
  have habc : a ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith [(le_max_right b (b - a)).trans_lt hc]
  have h1_mem : (1 : ℝ) ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith
  refine ⟨?_, log_one_sub_div_neg hb hbc⟩
  have hlt := strictMonoOn_secondOrderSlope hb hbc habc h1_mem ha
  rwa [secondOrderSlope_of_ne_zero ha0, logGammaRatio, secondOrderSlope_one hb hbc] at hlt

/-- For $0 < b < c$, $\psi(c - b) - \psi(c) < \log(1 - b / c)$. -/
theorem digamma_sub_digamma_lt_log_one_sub {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    digamma (c - b) - digamma c < log (1 - b / c) := by
  have h0_mem : (0 : ℝ) ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith
  have h1_mem : (1 : ℝ) ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith
  have hlt := strictMonoOn_secondOrderSlope hb hbc h0_mem h1_mem zero_lt_one
  rwa [secondOrderSlope_zero, secondOrderSlope_one hb hbc] at hlt

/-- `Real.hypergeomSecondOrder a b c` is strictly positive whenever $0 < b$ and
$\max(b, b - a) < c$. -/
theorem hypergeomSecondOrder_pos {a b c : ℝ} (hb : 0 < b) (hc : max b (b - a) < c) :
    0 < hypergeomSecondOrder a b c := by
  have hbc : b < c := (le_max_left _ _).trans_lt hc
  have habc : b - c < a := by linarith [(le_max_right b (b - a)).trans_lt hc]
  rw [hypergeomSecondOrder_eq_div_slope]
  exact div_pos_of_neg_of_neg (log_one_sub_div_neg hb hbc) (secondOrderSlope_neg hb hbc habc)

/-- For $a < 1$, $0 < b$, and $\max(b, b - a) < c$, `Real.hypergeomSecondOrder a b c < 1`. -/
theorem hypergeomSecondOrder_lt_one {a b c : ℝ} (ha : a < 1) (hb : 0 < b)
    (hc : max b (b - a) < c) : hypergeomSecondOrder a b c < 1 := by
  have hbc : b < c := (le_max_left _ _).trans_lt hc
  have habc : a ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith [(le_max_right b (b - a)).trans_lt hc]
  have h1_mem : (1 : ℝ) ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith
  rw [← hypergeomSecondOrder_one hb hbc]
  exact strictMonoOn_hypergeomSecondOrder hb hbc habc h1_mem ha

/-- For $a > 1$ and $0 < b < c$, `1 < Real.hypergeomSecondOrder a b c`. -/
theorem one_lt_hypergeomSecondOrder {a b c : ℝ} (ha : 1 < a) (hb : 0 < b) (hbc : b < c) :
    1 < hypergeomSecondOrder a b c := by
  have h1_mem : (1 : ℝ) ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith
  have ha_mem : a ∈ Ioi (b - c) := by rw [mem_Ioi]; linarith
  rw [← hypergeomSecondOrder_one hb hbc]
  exact strictMonoOn_hypergeomSecondOrder hb hbc h1_mem ha_mem ha

private lemma tsum_pochhammer_ratio_div_succ {b c : ℝ} (hb : 0 < b) (hbc : b < c) :
    (∑' m : ℕ, ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) /
      ((m : ℝ) + 1)) = digamma c - digamma (c - b) := by
  have hd_ser := hasDerivAt_tsum_hypergeomCoeff_zero (x := 1) hb hbc (by norm_num)
  simp only [one_pow, mul_one, one_div] at hd_ser
  have h0_mem : (0 : ℝ) > b - c := by linarith
  have hd_gam := hasDerivAt_logGammaRatio hb hbc h0_mem
  simp only [add_zero] at hd_gam
  have h0_val : logGammaRatio b c 0 = 0 := by
    rw [logGammaRatio_eq_sum hb hbc h0_mem, add_zero]; ring
  have hd_exp : HasDerivAt (fun t ↦ exp (logGammaRatio b c t))
      (digamma (c - b) - digamma c) 0 := by simpa [h0_val] using hd_gam.exp
  have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hev : (fun t ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient (-t) b c n) =ᶠ[𝓝 0]
      fun t ↦ exp (logGammaRatio b c t) := by
    filter_upwards [isOpen_Ioi.mem_nhds h0_mem] with t ht
    rw [mem_Ioi] at ht
    have hpos : 0 < Gamma c * Gamma (c + t - b) / (Gamma (c + t) * Gamma (c - b)) := by
      positivity [Gamma_pos_of_pos (hb.trans hbc), Gamma_pos_of_pos (by linarith : 0 < c + t - b),
        Gamma_pos_of_pos (by linarith : 0 < c + t), Gamma_pos_of_pos (sub_pos.mpr hbc)]
    rw [logGammaRatio, exp_log hpos,
      tsum_ordinaryHypergeometricCoefficient (a := -t) (b := b) (c := c) hc_ne (by linarith)]
    congr 3 <;> ring
  have heq := (hd_exp.congr_of_eventuallyEq hev).unique hd_ser
  simp only [div_eq_mul_inv] at heq ⊢; linarith

/-- **Left boundary limit of `Real.hypergeomMean` as $x \to 1^-$**: for all $a \in \mathbb{R}$,
$0 < b$, and $\max(b, b - a) < c$,
$\lim_{x \to 1^-} M(a, b, c; x) = (1 - b / c)^{1 / p_2(a, b, c)}$. -/
theorem tendsto_hypergeomMean_one_left {a b c : ℝ} (hb : 0 < b) (hc : max b (b - a) < c) :
    Tendsto (hypergeomMean a b c) (𝓝[<] 1)
      (𝓝 ((1 - b / c) ^ (1 / hypergeomSecondOrder a b c))) := by
  have hbc : b < c := (le_max_left _ _).trans_lt hc
  have habc : b - c < a := by linarith [(le_max_right b (b - a)).trans_lt hc]
  have hc_pos : 0 < c := hb.trans hbc
  have h1bc_pos : 0 < 1 - b / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hbc)
  have hL_ne : log (1 - b / c) ≠ 0 := (log_one_sub_div_neg hb hbc).ne
  by_cases ha : a = 0
  · subst ha
    let bound : ℕ → ℝ := fun m ↦
      ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) / ((m : ℝ) + 1)
    have h_lim : ∀ m : ℕ, Tendsto (fun x : ℝ ↦
        ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) *
          (x ^ (m + 1) / ((m : ℝ) + 1))) (𝓝[<] 1) (𝓝 (bound m)) := fun m ↦ by
      have hc_m : Continuous (fun x : ℝ ↦
          ((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) *
            (x ^ (m + 1) / ((m : ℝ) + 1))) := by fun_prop
      simpa [bound, div_eq_mul_inv, mul_assoc] using (hc_m.tendsto 1).mono_left nhdsWithin_le_nhds
    have h_dom : ∀ᶠ x in 𝓝[<] (1 : ℝ), ∀ m : ℕ,
        ‖((ascPochhammer ℝ (m + 1)).eval b / (ascPochhammer ℝ (m + 1)).eval c) *
          (x ^ (m + 1) / ((m : ℝ) + 1))‖ ≤ bound m := by
      have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := by
        rw [← Ioi_inter_Iio]
        exact inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds zero_lt_one)) self_mem_nhdsWithin
      filter_upwards [hIoo] with x hx m
      have hpr := (pochhammer_ratio_pos_le_one hb hbc (m + 1)).1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpr, abs_div, abs_pow, abs_of_pos hx.1,
        abs_of_pos (by positivity : 0 < (m : ℝ) + 1), ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hpr.le (pow_le_one₀ hx.1.le hx.2.le)) (by positivity)
    have ht := tendsto_tsum_of_dominated_convergence (summable_pochhammer_ratio_div_succ hb hbc)
      h_lim h_dom
    rw [show (∑' m : ℕ, bound m) = digamma c - digamma (c - b) from
      tsum_pochhammer_ratio_div_succ hb hbc] at ht
    have hexp := (continuous_exp.tendsto _).comp ht.neg
    have htarget : exp (- (digamma c - digamma (c - b))) =
        (1 - b / c) ^ (1 / hypergeomSecondOrder 0 b c) := by
      rw [hypergeomSecondOrder_zero, rpow_def_of_pos h1bc_pos]
      set L := log (1 - b / c); clear_value L; congr 1; field_simp [hL_ne]; ring
    rw [htarget] at hexp; exact hexp.congr fun x ↦ (hypergeomMean_zero_order b c x).symm
  · have hc_ne : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
    let G : ℝ := Gamma c * Gamma (c + a - b) / (Gamma (c + a) * Gamma (c - b))
    have hG_pos : 0 < G := by
      dsimp [G]
      positivity [Gamma_pos_of_pos hc_pos, Gamma_pos_of_pos (by linarith : 0 < c + a - b),
        Gamma_pos_of_pos (by linarith : 0 < c + a), Gamma_pos_of_pos (sub_pos.mpr hbc)]
    have htF : Tendsto (ordinaryHypergeometric (-a) b c) (𝓝[<] 1) (𝓝 G) := by
      simpa [G, show c - -a - b = c + a - b by ring, show c - -a = c + a by ring] using
        tendsto_ordinaryHypergeometric_one_left (a := -a) (b := b) (c := c) hc_ne (by linarith)
    have htrpow := (continuousAt_rpow_const G (1 / a) (Or.inl hG_pos.ne')).tendsto.comp htF
    have hlogG_ne : log G ≠ 0 := by
      have hS := (secondOrderSlope_neg hb hbc habc).ne
      rw [secondOrderSlope_of_ne_zero ha, logGammaRatio] at hS
      change log G / a ≠ 0 at hS; exact fun h0 ↦ hS (by rw [h0, zero_div])
    have htarget : G ^ (1 / a) = (1 - b / c) ^ (1 / hypergeomSecondOrder a b c) := by
      rw [hypergeomSecondOrder_of_ne_zero ha, rpow_def_of_pos hG_pos, rpow_def_of_pos h1bc_pos]
      change exp (log G * (1 / a)) = exp (log (1 - b / c) * (1 / (a * log (1 - b / c) / log G)))
      set L := log (1 - b / c); clear_value L; set LG := log G; clear_value LG
      congr 1; field_simp [ha, hL_ne, hlogG_ne]
    rw [htarget] at htrpow; exact htrpow.congr fun x ↦ (hypergeomMean_of_ne_zero ha b c x).symm

/-! ### 5. Barnard–Richards–Tiedeman Sharp Power-Mean Conjecture -/

/-- **Barnard–Richards–Tiedeman conjecture** (R. W. Barnard, K. C. Richards, and H. C. Tiedeman,
*J. Math. Inequal.* **4** (2010), no. 1, 45–52, Conjecture 2.1): for all $a \le 1$, $b > 0$, and
$c > \max(b, b - a)$, on $x \in (0, 1)$, Carlson's hypergeometric mean $M(a, b, c; x)$ is bounded
above by the endpoint-matched weighted power mean $M_{p_2(a, b, c)}(1 - x, 1; b / c)$ whenever
$c \ge \max(1 - 2a, 2b)$, and bounded below by $M_{p_2(a, b, c)}(1 - x, 1; b / c)$ whenever
$c \le \min(1 - 2a, 2b)$. -/
def BarnardRichardsTiedemanConjecture : Prop :=
  ∀ a b c : ℝ, a ≤ 1 → 0 < b → max b (b - a) < c →
    ((max (1 - 2 * a) (2 * b) ≤ c → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        hypergeomMean a b c x ≤ binPowerMean (hypergeomSecondOrder a b c) (1 - x) (b / c)) ∧
      (c ≤ min (1 - 2 * a) (2 * b) → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        binPowerMean (hypergeomSecondOrder a b c) (1 - x) (b / c) ≤ hypergeomMean a b c x))

/-- Definitional equality for `Real.BarnardRichardsTiedemanConjecture`. -/
theorem barnardRichardsTiedemanConjecture_def :
    BarnardRichardsTiedemanConjecture =
      ∀ a b c : ℝ, a ≤ 1 → 0 < b → max b (b - a) < c →
        ((max (1 - 2 * a) (2 * b) ≤ c → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            hypergeomMean a b c x ≤ binPowerMean (hypergeomSecondOrder a b c) (1 - x) (b / c)) ∧
          (c ≤ min (1 - 2 * a) (2 * b) → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            binPowerMean (hypergeomSecondOrder a b c) (1 - x) (b / c) ≤
              hypergeomMean a b c x)) := (rfl)

/-- Unfolding equivalence for `Real.BarnardRichardsTiedemanConjecture`. -/
@[simp, grind =]
theorem barnardRichardsTiedemanConjecture_iff :
    BarnardRichardsTiedemanConjecture ↔
      ∀ a b c : ℝ, a ≤ 1 → 0 < b → max b (b - a) < c →
        ((max (1 - 2 * a) (2 * b) ≤ c → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            hypergeomMean a b c x ≤ binPowerMean (hypergeomSecondOrder a b c) (1 - x) (b / c)) ∧
          (c ≤ min (1 - 2 * a) (2 * b) → ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            binPowerMean (hypergeomSecondOrder a b c) (1 - x) (b / c) ≤
              hypergeomMean a b c x)) := Iff.rfl

/-- Upper comparison projection of `Real.BarnardRichardsTiedemanConjecture` under
$\max(1 - 2a, 2b) \le c$. -/
theorem BarnardRichardsTiedemanConjecture.le_of_max_le (h : BarnardRichardsTiedemanConjecture)
    {a b c x : ℝ} (ha : a ≤ 1) (hb : 0 < b) (hc : max b (b - a) < c)
    (hmax : max (1 - 2 * a) (2 * b) ≤ c) (hx : x ∈ Set.Ioo 0 1) :
    hypergeomMean a b c x ≤ binPowerMean (hypergeomSecondOrder a b c) (1 - x) (b / c) :=
  (h a b c ha hb hc).1 hmax x hx

/-- Lower comparison projection of `Real.BarnardRichardsTiedemanConjecture` under
$c \le \min(1 - 2a, 2b)$. -/
theorem BarnardRichardsTiedemanConjecture.ge_of_le_min (h : BarnardRichardsTiedemanConjecture)
    {a b c x : ℝ} (ha : a ≤ 1) (hb : 0 < b) (hc : max b (b - a) < c)
    (hmin : c ≤ min (1 - 2 * a) (2 * b)) (hx : x ∈ Set.Ioo 0 1) :
    binPowerMean (hypergeomSecondOrder a b c) (1 - x) (b / c) ≤ hypergeomMean a b c x :=
  (h a b c ha hb hc).2 hmin x hx

/-- Unconditional boundary identity at $a = 1$: for $0 < b < c$ and all $x \in \mathbb{R}$,
`Real.hypergeomMean 1 b c x` equals
`Real.binPowerMean (Real.hypergeomSecondOrder 1 b c) (1 - x) (b / c)`. -/
theorem hypergeomMean_one_eq_binPowerMean {b c : ℝ} (hb : 0 < b) (hbc : b < c) (x : ℝ) :
    hypergeomMean 1 b c x = binPowerMean (hypergeomSecondOrder 1 b c) (1 - x) (b / c) := by
  have hc_ne : c ≠ 0 := (hb.trans hbc).ne'
  rw [hypergeomMean_one_order b hc_ne x, hypergeomSecondOrder_one hb hbc,
    binPowerMean_of_ne_zero one_ne_zero, div_one, rpow_one, rpow_one]
  ring

end Real
