module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Concentration.EfronStein

/-!
# The Moment Efron--Stein Inequality

This module proves the Boucheron--Bousquet--Lugosi--Massart (2005) / Boucheron--Lugosi--Massart
(2013) moment Efron--Stein inequality bounding the `L^q` norm (`q ≥ 2`) of the positive deviation
`(f(X) - E[f(X)])_+` by `√(2 * bblmKappa * q) * ‖√V_+‖_q`, where `V_+` is the positive
Efron--Stein conditional variance sum on a finite product of independent coordinates.

## Main declarations

* `ProbabilityTheory.bblmKappa`, `ProbabilityTheory.bblmKappa_def`,
  `ProbabilityTheory.bblmKappa_pos`, `ProbabilityTheory.bblmKappa_le_two`,
  `ProbabilityTheory.inv_two_mul_bblmKappa`: the universal BBLM constant
  `κ = e^(1/2) / (2 * (e^(1/2) - 1))`.
* `ProbabilityTheory.phiEntropyPow`, `ProbabilityTheory.phiEntropyPow_def`,
  `ProbabilityTheory.phiEntropyPow_const`, `ProbabilityTheory.phiEntropyPow_nonneg`,
  `ProbabilityTheory.phiEntropyPow_two_eq_variance`, `ProbabilityTheory.phiEntropyPow_prod_le`,
  `ProbabilityTheory.phiEntropyPow_pi_le`: the power `Φ`-entropy for `1 < p ≤ 2` and its
  tensorization over two-factor and finite product probability measures.
* `ProbabilityTheory.efronSteinVPlus`, `ProbabilityTheory.efronSteinVPlus_def`,
  `ProbabilityTheory.efronSteinVPlus_apply`, `ProbabilityTheory.efronSteinVPlus_nonneg`,
  `ProbabilityTheory.measurable_efronSteinVPlus`: the positive Efron--Stein conditional variance
  sum `V_+(x) = ∑ i, ∫ (f(x) - f(update x i y))_+ ^ 2 dμ_i(y)`.
* `ProbabilityTheory.moment_efronStein_posPart_pi`,
  `ProbabilityTheory.iIndepFun.moment_efronStein_posPart`: the moment Efron--Stein inequality on
  `Measure.pi` and for general mutually independent random variables.
* `ProbabilityTheory.exists_nontrivial_moment_efronStein_witness`: domain-authentic `[Nontrivial]`
  witness on `Fin 2 → ℝ` with product Rademacher law.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 0. Shared Helpers -/

private lemma integrable_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[μ] f)
    (hfp : MemLp f (ENNReal.ofReal p) μ) : Integrable (fun ω ↦ (f ω) ^ p) μ := by
  have hnorm := hfp.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hnorm
  exact hnorm.congr (hf0.mono fun ω hω ↦ by simp [Real.norm_of_nonneg hω])

private lemma memLp_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {u : Ω → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hus : MemLp u (ENNReal.ofReal s) μ) :
    MemLp (fun x ↦ (u x) ^ r) (ENNReal.ofReal (s / r)) μ := by
  have hne0 : ENNReal.ofReal (s / r) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (div_pos hs hr)
  have hsm : AEStronglyMeasurable (fun x ↦ (u x) ^ r) μ :=
    (hus.aestronglyMeasurable.aemeasurable.pow_const r).aestronglyMeasurable
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hne0 ENNReal.ofReal_ne_top hsm,
    ENNReal.toReal_ofReal (div_pos hs hr).le]
  have hEq : (fun x ↦ ‖(u x) ^ r‖ₑ ^ (s / r)) = fun x ↦ ‖u x‖ₑ ^ s := by
    ext x
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (hu0 x) r), Real.eNorm_eq_ofReal (hu0 x),
      ← ENNReal.ofReal_rpow_of_nonneg (hu0 x) hr.le, ← ENNReal.rpow_mul,
      mul_div_cancel₀ _ hr.ne']
  rw [hEq]
  have h := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hs)
    ENNReal.ofReal_ne_top hus.aestronglyMeasurable).mp hus.eLpNorm_lt_top
  rwa [ENNReal.toReal_ofReal hs.le] at h

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hmp : MeasurePreserving φ μ ν) {g : β → ℝ} (hg : Measurable g) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hg.aestronglyMeasurable)]

private lemma max_sub_zero_sq_le_sq (a : ℝ) : (max a 0) ^ 2 ≤ a ^ 2 := by
  rcases le_total 0 a with h | h
  · rw [max_eq_left h]
  · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _

private lemma integrable_posPart_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : MemLp g 2 μ) : Integrable (fun x ↦ (max (g x) 0) ^ 2) μ := by
  have hsq : Integrable (fun x ↦ (g x) ^ 2) μ := by simpa using hg.integrable_sq
  exact hsq.mono' ((hg.aestronglyMeasurable.sup aestronglyMeasurable_const).pow 2)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg (max (g x) 0))]
      exact max_sub_zero_sq_le_sq _)

private lemma memLp_posPart_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {q : ℝ} (m : ℝ) (hf : Measurable f)
    (hfq : MemLp f (ENNReal.ofReal q) μ) :
    MemLp (fun x ↦ max (f x - m) 0) (ENNReal.ofReal q) μ :=
  (hfq.sub (memLp_const m)).mono ((hf.sub measurable_const).max measurable_const
    |>.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      change max (f x - m) 0 ≤ ‖f x - m‖
      rw [Real.norm_eq_abs]; exact max_le (le_abs_self _) (abs_nonneg _))

private lemma rpow_pred_mul_self {p x : ℝ} (hp1 : 1 < p) (hx : 0 ≤ x) :
    x ^ (p - 1) * x = x ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
  · calc x ^ (p - 1) * x = x ^ (p - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (p - 1 + 1) := (Real.rpow_add hx' _ _).symm
      _ = x ^ p := by rw [sub_add_cancel]

/-! ### 1. The BBLM Universal Constant -/

section Constant

/-- The universal constant `κ = exp (1 / 2) / (2 * (exp (1 / 2) - 1))` appearing in the
Boucheron--Bousquet--Lugosi--Massart moment Efron--Stein inequality. -/
noncomputable def bblmKappa : ℝ :=
  Real.exp (1 / 2) / (2 * (Real.exp (1 / 2) - 1))

/-- Definitional expansion of `bblmKappa`. -/
theorem bblmKappa_def :
    bblmKappa = Real.exp (1 / 2) / (2 * (Real.exp (1 / 2) - 1)) := by rfl

/-- The BBLM constant `bblmKappa` is strictly positive. -/
theorem bblmKappa_pos : 0 < bblmKappa := by
  rw [bblmKappa_def]
  have h1 : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  exact div_pos (Real.exp_pos _) (by linarith)

/-- The BBLM constant `bblmKappa` satisfies `bblmKappa ≤ 2`. -/
theorem bblmKappa_le_two : bblmKappa ≤ 2 := by
  rw [bblmKappa_def]
  have h1 : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  have h2 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  rw [div_le_iff₀ (by linarith)]; linarith

/-- Inversion identity `(2 * bblmKappa)⁻¹ = 1 - exp (-1 / 2)`. -/
theorem inv_two_mul_bblmKappa : (2 * bblmKappa)⁻¹ = 1 - Real.exp (-(1 / 2 : ℝ)) := by
  rw [bblmKappa_def]
  have h1 : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp_ne : Real.exp (1 / 2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
  have hsub_ne : Real.exp (1 / 2 : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr h1.ne'
  rw [Real.exp_neg]; field_simp

private lemma one_lt_two_mul_bblmKappa : 1 < 2 * bblmKappa := by
  have h1 : (1 : ℝ) < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  rw [bblmKappa_def]
  have hden : 0 < Real.exp (1 / 2) - 1 := by linarith
  rw [show 2 * (Real.exp (1 / 2) / (2 * (Real.exp (1 / 2) - 1))) =
      Real.exp (1 / 2) / (Real.exp (1 / 2) - 1) by field_simp, one_lt_div hden]
  linarith

end Constant

/-! ### 2. Power `Φ`-Entropy and Tensorization -/

section PhiEntropyPow

/-- The power `Φ`-entropy `Ent_Φ(f) = ∫ f ^ p dμ - (∫ f dμ) ^ p` of a real-valued function `f`
with respect to a measure `μ`. -/
noncomputable def phiEntropyPow {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (f : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  ∫ ω, (f ω) ^ p ∂μ - (∫ ω, f ω ∂μ) ^ p

/-- Definitional expansion of `phiEntropyPow`. -/
theorem phiEntropyPow_def {Ω : Type*} [MeasurableSpace Ω] (p : ℝ) (f : Ω → ℝ) (μ : Measure Ω) :
    phiEntropyPow p f μ = ∫ ω, (f ω) ^ p ∂μ - (∫ ω, f ω ∂μ) ^ p := by rfl

/-- The power `Φ`-entropy of a constant function under a probability measure vanishes. -/
@[simp]
theorem phiEntropyPow_const {Ω : Type*} [MeasurableSpace Ω] (p c : ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : phiEntropyPow p (fun _ ↦ c) μ = 0 := by
  simp [phiEntropyPow_def]

private lemma phiEntropyPow_comp_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hmp : MeasurePreserving φ μ ν) (p : ℝ) {f : β → ℝ} (hf : Measurable f) :
    phiEntropyPow p (fun x ↦ f (φ x)) μ = phiEntropyPow p f ν := by
  simp only [phiEntropyPow_def]
  rw [integral_comp_measurePreserving hmp (hf.pow_const p), integral_comp_measurePreserving hmp hf]

/-- For `1 ≤ p`, a probability measure `μ`, and an a.e. nonnegative `L^p(μ)` function `f`, the
power `Φ`-entropy `phiEntropyPow p f μ` is nonnegative by Jensen's inequality. -/
theorem phiEntropyPow_nonneg {Ω : Type*} [MeasurableSpace Ω] {p : ℝ} {f : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hp : 1 ≤ p) (hf0 : 0 ≤ᵐ[μ] f)
    (hfp : MemLp f (ENNReal.ofReal p) μ) : 0 ≤ phiEntropyPow p f μ := by
  rw [phiEntropyPow_def, sub_nonneg]
  have hp0 : 0 < p := by linarith
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  exact (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const hp0.le).continuousOn
    isClosed_Ici hf0 ((hfp.mono_exponent h1).integrable le_rfl)
    (integrable_rpow_of_memLp hp0 hf0 hfp)

/-- For `p = 2` and a square-integrable function `f` under a probability measure `μ`,
`phiEntropyPow 2 f μ` equals `variance f μ`. -/
theorem phiEntropyPow_two_eq_variance {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hf : MemLp f 2 μ) :
    phiEntropyPow 2 f μ = variance f μ := by
  rw [phiEntropyPow_def, variance_eq_sub hf]
  simp only [Pi.pow_apply, Real.rpow_two]

/-! #### Two-factor tensorization via joint convexity of power Bregman divergence (`1 < p ≤ 2`) -/

private noncomputable def bregmanPow (p : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.1 ^ p - p * z.2 ^ (p - 1) * z.1 + (p - 1) * z.2 ^ p

private lemma bregmanPow_nonneg {p : ℝ} (hp1 : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ bregmanPow p (x, y) := by
  have hp0 : 0 < p := by linarith
  have ham := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / p) (w₂ := (p - 1) / p)
    (p₁ := x ^ p) (p₂ := y ^ p) (by positivity) (by positivity)
    (Real.rpow_nonneg hx p) (Real.rpow_nonneg hy p) (by field_simp; ring)
  rw [← Real.rpow_mul hx, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul hy, mul_div_cancel₀ _ hp0.ne'] at ham
  have hmul := mul_le_mul_of_nonneg_left ham hp0.le
  have h1 : p * (1 / p * x ^ p + (p - 1) / p * y ^ p) = x ^ p + (p - 1) * y ^ p := by
    field_simp
  rw [h1] at hmul
  dsimp only [bregmanPow]
  linarith

private lemma bregmanPow_le {p : ℝ} (hp1 : 1 < p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bregmanPow p (x, y) ≤ x ^ p + (p - 1) * y ^ p := by
  dsimp only [bregmanPow]
  have hterm : 0 ≤ p * y ^ (p - 1) * x :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hy _)) hx
  linarith

private lemma bregmanPow_hessian_nonneg {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (dx dy : ℝ) :
    0 ≤ p * (p - 1) * (x ^ (p - 2) * dx ^ 2 - 2 * y ^ (p - 2) * dx * dy +
      ((p - 1) * y ^ (p - 2) + (2 - p) * y ^ (p - 3) * x) * dy ^ 2) := by
  have hpp : 0 < p * (p - 1) := mul_pos (by linarith) (by linarith)
  refine mul_nonneg hpp.le ?_
  set u := x / y
  have hu : 0 < u := div_pos hx hy
  have hpow : u ^ (2 - p) ≤ (p - 1) + (2 - p) * u := by
    have ham := Real.geom_mean_le_arith_mean2_weighted (w₁ := p - 1) (w₂ := 2 - p)
      (p₁ := 1) (p₂ := u) (by linarith) (by linarith) zero_le_one hu.le (by ring)
    simpa only [Real.one_rpow, one_mul, mul_one] using ham
  have hxpow : x ^ (p - 2) * x ^ (2 - p) = 1 := by
    rw [← Real.rpow_add hx]; norm_num
  have hupow : u ^ (2 - p) = x ^ (2 - p) * y ^ (p - 2) := by
    rw [Real.div_rpow hx.le hy.le, div_eq_mul_inv, ← Real.rpow_neg hy.le]; congr 2; ring
  have hy3 : y ^ (p - 3) * x = y ^ (p - 2) * u := by
    rw [show u = y ^ (-1 : ℝ) * x by rw [Real.rpow_neg_one, inv_mul_eq_div]]
    rw [← mul_assoc, ← Real.rpow_add hy]; congr 2; ring
  have hquad : x ^ (p - 2) * dx ^ 2 - 2 * y ^ (p - 2) * dx * dy +
      ((p - 1) * y ^ (p - 2) + (2 - p) * y ^ (p - 3) * x) * dy ^ 2 =
      x ^ (p - 2) * (dx - x ^ (2 - p) * y ^ (p - 2) * dy) ^ 2 +
      y ^ (p - 2) * ((p - 1) + (2 - p) * u - u ^ (2 - p)) * dy ^ 2 := by
    rw [mul_assoc (2 - p), hy3, hupow]
    have h1 : x ^ (p - 2) * (x ^ (2 - p) * y ^ (p - 2)) = y ^ (p - 2) := by
      rw [← mul_assoc, hxpow, one_mul]
    have h2 : x ^ (p - 2) * (x ^ (2 - p) * y ^ (p - 2)) ^ 2 =
        y ^ (p - 2) * (x ^ (2 - p) * y ^ (p - 2)) := by
      calc x ^ (p - 2) * (x ^ (2 - p) * y ^ (p - 2)) ^ 2
          = (x ^ (p - 2) * (x ^ (2 - p) * y ^ (p - 2))) * (x ^ (2 - p) * y ^ (p - 2)) := by ring
        _ = y ^ (p - 2) * (x ^ (2 - p) * y ^ (p - 2)) := by rw [h1]
    linear_combination 2 * dx * dy * h1 - dy ^ 2 * h2
  rw [hquad]
  exact add_nonneg (mul_nonneg (Real.rpow_pos_of_pos hx _).le (sq_nonneg _))
    (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hy _).le (by linarith)) (sq_nonneg _))

private lemma convexOn_bregmanPow_Ioi {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ConvexOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (bregmanPow p) := by
  refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  set dx := z₂.1 - z₁.1
  set dy := z₂.2 - z₁.2
  set xc : ℝ → ℝ := fun t ↦ z₁.1 + t * dx
  set yc : ℝ → ℝ := fun t ↦ z₁.2 + t * dy
  have hz11 : 0 < z₁.1 := hz₁.1
  have hz12 : 0 < z₁.2 := hz₁.2
  have hz21 : 0 < z₂.1 := hz₂.1
  have hz22 : 0 < z₂.2 := hz₂.2
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < xc t ∧ 0 < yc t := fun t ht ↦ by
    have h1 : xc t = (1 - t) * z₁.1 + t * z₂.1 := by simp only [xc, dx]; ring
    have h2 : yc t = (1 - t) * z₁.2 + t * z₂.2 := by simp only [yc, dy]; ring
    rw [h1, h2]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hz11
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1t hz11.le) (mul_pos ht0 hz21)
    · rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa using hz12
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1t hz12.le) (mul_pos ht0 hz22)
  set φ : ℝ → ℝ := fun t ↦ bregmanPow p (xc t, yc t)
  set φ' : ℝ → ℝ := fun t ↦
    p * ((xc t) ^ (p - 1) - (yc t) ^ (p - 1)) * dx +
      p * (p - 1) * (yc t) ^ (p - 2) * (yc t - xc t) * dy
  set φ'' : ℝ → ℝ := fun t ↦
    p * (p - 1) * ((xc t) ^ (p - 2) * dx ^ 2 - 2 * (yc t) ^ (p - 2) * dx * dy +
      ((p - 1) * (yc t) ^ (p - 2) + (2 - p) * (yc t) ^ (p - 3) * xc t) * dy ^ 2)
  have hxc : ∀ t, HasDerivAt xc dx t := fun t ↦ by
    simpa [xc] using ((hasDerivAt_id t).mul_const dx).const_add z₁.1
  have hyc : ∀ t, HasDerivAt yc dy t := fun t ↦ by
    simpa [yc] using ((hasDerivAt_id t).mul_const dy).const_add z₁.2
  have hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    obtain ⟨hxt, hyt⟩ := hpos t ht
    have h1 := (hxc t).rpow_const (Or.inl hxt.ne') (p := p)
    have h2 := ((hyc t).rpow_const (Or.inl hyt.ne') (p := p - 1)).mul (hxc t)
    have h3 := (hyc t).rpow_const (Or.inl hyt.ne') (p := p)
    have h4 := (h1.sub (h2.const_mul p)).add (h3.const_mul (p - 1))
    have h4' : HasDerivAt φ _ t := h4.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        dsimp only [φ, bregmanPow, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
    refine h4'.congr_deriv ?_
    have hy1 : yc t ^ (p - 2) * yc t = yc t ^ (p - 1) := by
      rw [← Real.rpow_add_one hyt.ne']; congr 1; ring
    have hy2 : yc t ^ (p - 1 - 1) = yc t ^ (p - 2) := by congr 1; ring
    dsimp only [φ']
    rw [hy2]
    linear_combination -p * (p - 1) * dy * hy1
  have hφ'' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    obtain ⟨hxt, hyt⟩ := hpos t ht
    have h1 := ((hxc t).rpow_const (Or.inl hxt.ne') (p := p - 1)).sub
      ((hyc t).rpow_const (Or.inl hyt.ne') (p := p - 1))
    have h1' := (h1.const_mul p).mul_const dx
    have h2 := (((hyc t).rpow_const (Or.inl hyt.ne') (p := p - 2)).mul
      ((hyc t).sub (hxc t))).const_mul (p * (p - 1)) |>.mul_const dy
    have h3 : HasDerivAt φ' _ t := (h1'.add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by
        dsimp only [φ', Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
    refine h3.congr_deriv ?_
    have hy1 : yc t ^ (p - 3) * yc t = yc t ^ (p - 2) := by
      rw [← Real.rpow_add_one hyt.ne']; congr 1; ring
    have hy2 : yc t ^ (p - 2 - 1) = yc t ^ (p - 3) := by congr 1; ring
    have hx1 : p - 1 - 1 = p - 2 := by ring
    dsimp only [φ'', Pi.sub_apply]
    rw [hx1, hy2]
    linear_combination p * (p - 1) * (p - 2) * dy ^ 2 * hy1
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) φ :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hφ' t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (hφ'' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ bregmanPow_hessian_nonneg hp1 hp2 (hpos t (interior_subset ht)).1
        (hpos t (interior_subset ht)).2 dx dy)
  have hcomb := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  have h0 : φ 0 = bregmanPow p z₁ := by simp [φ, xc, yc]
  have h1 : φ 1 = bregmanPow p z₂ := by simp [φ, xc, yc, dx, dy]
  have hmid : (xc (a • (0 : ℝ) + b • (1 : ℝ)), yc (a • (0 : ℝ) + b • (1 : ℝ))) =
      a • z₁ + b • z₂ := by
    ext
    · simp only [xc, dx, smul_eq_mul, Prod.fst_add, Prod.smul_fst]; linear_combination -z₁.1 * hab
    · simp only [yc, dy, smul_eq_mul, Prod.snd_add, Prod.smul_snd]; linear_combination -z₁.2 * hab
  simpa only [φ, h0, h1, hmid] using hcomb

private lemma continuous_bregmanPow {p : ℝ} (hp1 : 1 < p) : Continuous (bregmanPow p) := by
  have hp0 : 0 ≤ p := by linarith
  have hpm1 : 0 ≤ p - 1 := by linarith
  exact (((Real.continuous_rpow_const hp0).comp continuous_fst).sub
    ((continuous_const.mul ((Real.continuous_rpow_const hpm1).comp continuous_snd)).mul
      continuous_fst)).add (continuous_const.mul ((Real.continuous_rpow_const hp0).comp
        continuous_snd))

private lemma convexOn_bregmanPow {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ConvexOn ℝ (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) (bregmanPow p) := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hcont : Continuous (bregmanPow p) := continuous_bregmanPow hp1
  have hz11 : 0 ≤ z₁.1 := hz₁.1
  have hz12 : 0 ≤ z₁.2 := hz₁.2
  have hz21 : 0 ≤ z₂.1 := hz₂.1
  have hz22 : 0 ≤ z₂.2 := hz₂.2
  have hshift : ∀ n : ℕ,
      bregmanPow p (a • (z₁.1 + ((n : ℝ) + 1)⁻¹, z₁.2 + ((n : ℝ) + 1)⁻¹) +
        b • (z₂.1 + ((n : ℝ) + 1)⁻¹, z₂.2 + ((n : ℝ) + 1)⁻¹)) ≤
      a * bregmanPow p (z₁.1 + ((n : ℝ) + 1)⁻¹, z₁.2 + ((n : ℝ) + 1)⁻¹) +
        b * bregmanPow p (z₂.1 + ((n : ℝ) + 1)⁻¹, z₂.2 + ((n : ℝ) + 1)⁻¹) := fun n ↦ by
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hmem1 : (z₁.1 + ((n : ℝ) + 1)⁻¹, z₁.2 + ((n : ℝ) + 1)⁻¹) ∈
        Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
      ⟨add_pos_of_nonneg_of_pos hz11 hpos, add_pos_of_nonneg_of_pos hz12 hpos⟩
    have hmem2 : (z₂.1 + ((n : ℝ) + 1)⁻¹, z₂.2 + ((n : ℝ) + 1)⁻¹) ∈
        Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
      ⟨add_pos_of_nonneg_of_pos hz21 hpos, add_pos_of_nonneg_of_pos hz22 hpos⟩
    exact (convexOn_bregmanPow_Ioi hp1 hp2).2 hmem1 hmem2 ha hb hab
  have htend0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by rw [one_div]
  have ht1 : Tendsto (fun n : ℕ ↦ (z₁.1 + ((n : ℝ) + 1)⁻¹, z₁.2 + ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 z₁) := by
    rw [nhds_prod_eq]
    simpa only [add_zero] using
      (tendsto_const_nhds.add htend0).prodMk (tendsto_const_nhds.add htend0)
  have ht2 : Tendsto (fun n : ℕ ↦ (z₂.1 + ((n : ℝ) + 1)⁻¹, z₂.2 + ((n : ℝ) + 1)⁻¹))
      atTop (𝓝 z₂) := by
    rw [nhds_prod_eq]
    simpa only [add_zero] using
      (tendsto_const_nhds.add htend0).prodMk (tendsto_const_nhds.add htend0)
  exact le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp ((ht1.const_smul a).add
    (ht2.const_smul b))) ((hcont.continuousAt.tendsto.comp ht1).const_mul a |>.add
    ((hcont.continuousAt.tendsto.comp ht2).const_mul b)) (Eventually.of_forall hshift)

/-- **Two-factor tensorization of power `Φ`-entropy**: for `1 < p ≤ 2`, probability measures `μ₁`
and `μ₂`, and a nonnegative measurable `f ∈ L^p(μ₁ ⊗ μ₂)`,
`phiEntropyPow p f (μ₁.prod μ₂)` is at most the sum of its conditional `Φ`-entropies. -/
theorem phiEntropyPow_prod_le {α₁ α₂ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {f : α₁ × α₂ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfp : MemLp f (ENNReal.ofReal p) (μ₁.prod μ₂)) :
    phiEntropyPow p f (μ₁.prod μ₂) ≤
      ∫ x₁, phiEntropyPow p (fun x₂ ↦ f (x₁, x₂)) μ₂ ∂μ₁ +
        ∫ x₂, phiEntropyPow p (fun x₁ ↦ f (x₁, x₂)) μ₁ ∂μ₂ := by
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hf_int : Integrable f (μ₁.prod μ₂) := (hfp.mono_exponent h1p).integrable le_rfl
  have hfp_int : Integrable (fun z ↦ (f z) ^ p) (μ₁.prod μ₂) :=
    integrable_rpow_of_memLp hp0 (ae_of_all _ hf0) hfp
  set g₀ : α₁ → ℝ := fun x₁ ↦ ∫ x₂, f (x₁, x₂) ∂μ₂
  set g₁ : α₂ → ℝ := fun x₂ ↦ ∫ x₁, f (x₁, x₂) ∂μ₁
  set m : ℝ := ∫ z, f z ∂(μ₁.prod μ₂)
  have hg₀_meas : Measurable g₀ := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hg₁_meas : Measurable g₁ := hf.stronglyMeasurable.integral_prod_left'.measurable
  have hg₀0 : ∀ x₁, 0 ≤ g₀ x₁ := fun x₁ ↦ integral_nonneg fun x₂ ↦ hf0 _
  have hg₁0 : ∀ x₂, 0 ≤ g₁ x₂ := fun x₂ ↦ integral_nonneg fun x₁ ↦ hf0 _
  have hm0 : 0 ≤ m := integral_nonneg hf0
  have hg₀_int : Integrable g₀ μ₁ := hf_int.integral_prod_left
  have hg₁_int : Integrable g₁ μ₂ := hf_int.integral_prod_right
  have hg₀p_int : Integrable (fun x₁ ↦ (g₀ x₁) ^ p) μ₁ := by
    refine hfp_int.integral_prod_left.mono' (hg₀_meas.pow_const p).aestronglyMeasurable ?_
    filter_upwards [hfp.ae_memLp_prod_right] with x₁ hx₁
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg₀0 x₁) p)]
    have hj := phiEntropyPow_nonneg hp1.le (ae_of_all _ fun x₂ ↦ hf0 (x₁, x₂)) hx₁
    rw [phiEntropyPow_def, sub_nonneg] at hj; exact hj
  have hg₁p_int : Integrable (fun x₂ ↦ (g₁ x₂) ^ p) μ₂ := by
    refine hfp_int.integral_prod_right.mono' (hg₁_meas.pow_const p).aestronglyMeasurable ?_
    filter_upwards [(hfp.comp_measurePreserving Measure.measurePreserving_swap).ae_memLp_prod_right]
      with x₂ hx₂
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg₁0 x₂) p)]
    have hj := phiEntropyPow_nonneg hp1.le (ae_of_all _ fun x₁ ↦ hf0 (x₁, x₂)) hx₂
    rw [phiEntropyPow_def, sub_nonneg] at hj; exact hj
  have hdecomp : phiEntropyPow p f (μ₁.prod μ₂) =
      ∫ x₁, phiEntropyPow p (fun x₂ ↦ f (x₁, x₂)) μ₂ ∂μ₁ + phiEntropyPow p g₀ μ₁ := by
    simp only [phiEntropyPow_def]
    rw [integral_prod _ hfp_int, integral_prod _ hf_int,
      integral_sub hfp_int.integral_prod_left hg₀p_int]
    ring
  rw [hdecomp]
  refine add_le_add_right ?_ _
  set B : α₁ × α₂ → ℝ := fun z ↦ bregmanPow p (f z, g₁ z.2)
  have hB_meas : Measurable B :=
    (continuous_bregmanPow hp1).measurable.comp (hf.prodMk (hg₁_meas.comp measurable_snd))
  have hB_int : Integrable B (μ₁.prod μ₂) := by
    refine (hfp_int.add ((hg₁p_int.comp_snd μ₁).const_mul (p - 1))).mono'
      hB_meas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (bregmanPow_nonneg hp1 (hf0 z) (hg₁0 z.2))]
    exact bregmanPow_le hp1 (hf0 z) (hg₁0 z.2)
  have hB0_int : Integrable (fun x₁ ↦ bregmanPow p (g₀ x₁, m)) μ₁ := by
    have hmeas : Measurable (fun x₁ ↦ bregmanPow p (g₀ x₁, m)) :=
      (continuous_bregmanPow hp1).measurable.comp (hg₀_meas.prodMk measurable_const)
    refine (hg₀p_int.add (integrable_const ((p - 1) * m ^ p))).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun x₁ ↦ ?_)
    rw [Real.norm_of_nonneg (bregmanPow_nonneg hp1 (hg₀0 x₁) hm0)]
    exact bregmanPow_le hp1 (hg₀0 x₁) hm0
  have hjen_ae : ∀ᵐ x₁ ∂μ₁, bregmanPow p (g₀ x₁, m) ≤ ∫ x₂, B (x₁, x₂) ∂μ₂ := by
    filter_upwards [hf_int.prod_right_ae, hB_int.prod_right_ae] with x₁ hx₁ hBx₁
    have hpair : Integrable (fun x₂ ↦ (f (x₁, x₂), g₁ x₂)) μ₂ := hx₁.prodMk hg₁_int
    have hmem : ∀ᵐ x₂ ∂μ₂, (f (x₁, x₂), g₁ x₂) ∈ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) :=
      ae_of_all _ fun x₂ ↦ ⟨hf0 (x₁, x₂), hg₁0 x₂⟩
    have hj := (convexOn_bregmanPow hp1 hp2).map_integral_le
      (continuous_bregmanPow hp1).continuousOn (isClosed_Ici.prod isClosed_Ici) hmem hpair hBx₁
    have hint_eq : ∫ x₂, (f (x₁, x₂), g₁ x₂) ∂μ₂ = (g₀ x₁, m) := by
      rw [integral_pair hx₁ hg₁_int]
      exact Prod.ext rfl (integral_prod_symm _ hf_int).symm
    rwa [hint_eq] at hj
  have hLHS_eq : ∫ x₁, bregmanPow p (g₀ x₁, m) ∂μ₁ = phiEntropyPow p g₀ μ₁ := by
    have hlin : Integrable (fun x₁ ↦ p * m ^ (p - 1) * g₀ x₁) μ₁ :=
      hg₀_int.const_mul (p * m ^ (p - 1))
    simp only [bregmanPow, phiEntropyPow_def]
    rw [integral_add (f := fun x₁ ↦ g₀ x₁ ^ p - p * m ^ (p - 1) * g₀ x₁)
        (g := fun _ ↦ (p - 1) * m ^ p) (hg₀p_int.sub hlin) (integrable_const _),
      integral_sub (f := fun x₁ ↦ g₀ x₁ ^ p) (g := fun x₁ ↦ p * m ^ (p - 1) * g₀ x₁) hg₀p_int hlin,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hm_eq : ∫ x₁, g₀ x₁ ∂μ₁ = m := (integral_prod _ hf_int).symm
    rw [hm_eq, mul_assoc, rpow_pred_mul_self hp1 hm0]
    ring
  have hRHS_eq : ∫ x₁, ∫ x₂, B (x₁, x₂) ∂μ₂ ∂μ₁ =
      ∫ x₂, phiEntropyPow p (fun x₁ ↦ f (x₁, x₂)) μ₁ ∂μ₂ := by
    rw [← integral_prod _ hB_int, integral_prod_symm _ hB_int]
    refine integral_congr_ae ?_
    filter_upwards [hf_int.prod_left_ae, hfp_int.prod_left_ae] with x₂ hx₂ hpx₂
    have hlin : Integrable (fun x₁ ↦ p * (g₁ x₂) ^ (p - 1) * f (x₁, x₂)) μ₁ :=
      hx₂.const_mul (p * (g₁ x₂) ^ (p - 1))
    simp only [B, bregmanPow, phiEntropyPow_def]
    rw [integral_add (f := fun x₁ ↦ f (x₁, x₂) ^ p - p * (g₁ x₂) ^ (p - 1) * f (x₁, x₂))
        (g := fun _ ↦ (p - 1) * (g₁ x₂) ^ p) (hpx₂.sub hlin) (integrable_const _),
      integral_sub (f := fun x₁ ↦ f (x₁, x₂) ^ p)
        (g := fun x₁ ↦ p * (g₁ x₂) ^ (p - 1) * f (x₁, x₂)) hpx₂ hlin,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ x₁, (f (x₁, x₂)) ^ p ∂μ₁) - p * (g₁ x₂) ^ (p - 1) * g₁ x₂ +
      (p - 1) * (g₁ x₂) ^ p = (∫ x₁, (f (x₁, x₂)) ^ p ∂μ₁) - (g₁ x₂) ^ p
    rw [mul_assoc, rpow_pred_mul_self hp1 (hg₁0 x₂)]
    ring
  rw [← hLHS_eq, ← hRHS_eq]
  exact integral_mono_ae hB0_int hB_int.integral_prod_left hjen_ae

/-! #### Finite-product tensorization for `phiEntropyPow` (`1 < p ≤ 2`) -/

private lemma measurable_phiEntropyPow_update {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SFinite (μ i)] {p : ℝ}
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (i : ι) :
    Measurable (fun x ↦ phiEntropyPow p (fun y ↦ f (Function.update x i y)) (μ i)) := by
  have hcomp : Measurable (fun q : (∀ j, α j) × α i ↦ f (Function.update q.1 i q.2)) :=
    hf.comp measurable_update'
  exact ((hcomp.pow_const p).stronglyMeasurable.integral_prod_right'.measurable).sub
    ((hcomp.stronglyMeasurable.integral_prod_right'.measurable).pow_const p)

private lemma integrable_phiEntropyPow_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] {p : ℝ} (hp1 : 1 < p)
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hfp : MemLp f (ENNReal.ofReal p) (Measure.pi μ)) (i : ι) :
    Integrable (fun x ↦ phiEntropyPow p (fun y ↦ f (Function.update x i y)) (μ i))
      (Measure.pi μ) := by
  have hdom := (TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable
    (integrable_rpow_of_memLp (by linarith) (ae_of_all _ hf0) hfp)
  refine hdom.integral_prod_left.mono'
    (measurable_phiEntropyPow_update μ hf i).aestronglyMeasurable ?_
  filter_upwards [TauCeti.ae_memLp_pi_update μ i hfp] with x hx
  rw [Real.norm_of_nonneg (phiEntropyPow_nonneg hp1.le (ae_of_all _ fun y ↦ hf0 _) hx),
    phiEntropyPow_def]
  exact sub_le_self _ (Real.rpow_nonneg (integral_nonneg fun y ↦ hf0 _) p)

private lemma phiEntropyPow_pi_fin_le : ∀ {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {p : ℝ} (_hp1 : 1 < p) (_hp2 : p ≤ 2) {f : (∀ i, α i) → ℝ} (_hf : Measurable f)
    (_hf0 : ∀ x, 0 ≤ f x) (_hfp : MemLp f (ENNReal.ofReal p) (Measure.pi μ)),
    phiEntropyPow p f (Measure.pi μ) ≤
      ∑ i : Fin n, ∫ x, phiEntropyPow p (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ
  | 0, _, _, μ, _, p, _, _, f, _, _, _ => by
    have hconst : f = fun _ ↦ f default := funext fun x ↦ by rw [Subsingleton.elim x default]
    rw [hconst, phiEntropyPow_const]; simp
  | n + 1, α, _, μ, _, p, hp1, hp2, f, hf, hf0, hfp => by
    set e := MeasurableEquiv.piFinSuccAbove α 0 with he
    set P' : Measure (∀ j : Fin n, α (Fin.succAbove 0 j)) :=
      Measure.pi fun j ↦ μ (Fin.succAbove 0 j)
    have mps := (measurePreserving_piFinSuccAbove μ 0).symm e
    set F : α 0 × (∀ j : Fin n, α (Fin.succAbove 0 j)) → ℝ := fun q ↦ f (e.symm q) with hFdef
    have hFm : Measurable F := hf.comp e.symm.measurable
    have hF0 : ∀ q, 0 ≤ F q := fun q ↦ hf0 (e.symm q)
    have hFL : MemLp F (ENNReal.ofReal p) ((μ 0).prod P') := hfp.comp_measurePreserving mps
    set G : Fin (n + 1) → (∀ i, α i) → ℝ :=
      fun i x ↦ phiEntropyPow p (fun y ↦ f (Function.update x i y)) (μ i) with hGdef
    have hG_int : ∀ i, Integrable (G i) (Measure.pi μ) :=
      fun i ↦ integrable_phiEntropyPow_update μ hp1 hf hf0 hfp i
    have hG_eq : ∀ (j : Fin n) (a : α 0) (w : ∀ j, α (Fin.succAbove 0 j)),
        phiEntropyPow p (fun y ↦ F (a, Function.update w j y)) (μ (Fin.succAbove 0 j)) =
          G (Fin.succAbove 0 j) (e.symm (a, w)) := fun j a w ↦ by
      simp only [hFdef, hGdef, he, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply, Fin.insertNth_update]
    have hFp_int := integrable_rpow_of_memLp (by linarith) (ae_of_all _ hF0) hFL
    have hslice_int : Integrable (fun a ↦ phiEntropyPow p (fun w ↦ F (a, w)) P') (μ 0) := by
      refine hFp_int.integral_prod_left.mono'
        (((hFm.pow_const p).stronglyMeasurable.integral_prod_right'.sub
          ((hFm.stronglyMeasurable.integral_prod_right'.measurable.pow_const p
            ).stronglyMeasurable)).aestronglyMeasurable) ?_
      filter_upwards [hFL.ae_memLp_prod_right] with a ha
      rw [Real.norm_of_nonneg (phiEntropyPow_nonneg hp1.le (ae_of_all _ fun w ↦ hF0 (a, w)) ha),
        phiEntropyPow_def]
      exact sub_le_self _ (Real.rpow_nonneg (integral_nonneg fun w ↦ hF0 (a, w)) p)
    have hGp_int : ∀ j : Fin n, Integrable (fun q ↦ G (Fin.succAbove 0 j) (e.symm q))
        ((μ 0).prod P') := fun j ↦ mps.integrable_comp_of_integrable (hG_int _)
    have h1 : ∫ a, phiEntropyPow p (fun w ↦ F (a, w)) P' ∂(μ 0) ≤
        ∑ j : Fin n, ∫ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ := by
      calc ∫ a, phiEntropyPow p (fun w ↦ F (a, w)) P' ∂(μ 0)
          ≤ ∫ a, ∑ j : Fin n, ∫ w, G (Fin.succAbove 0 j) (e.symm (a, w)) ∂P' ∂(μ 0) := by
            refine integral_mono_ae hslice_int
              (integrable_finsetSum _ fun j _ ↦ (hGp_int j).integral_prod_left) ?_
            filter_upwards [hFL.ae_memLp_prod_right] with a ha
            simpa only [hG_eq] using phiEntropyPow_pi_fin_le (α := fun j ↦ α (Fin.succAbove 0 j))
              (fun j ↦ μ (Fin.succAbove 0 j)) hp1 hp2 (f := fun w ↦ F (a, w))
              (hFm.comp measurable_prodMk_left) (fun w ↦ hF0 (a, w)) ha
        _ = ∑ j : Fin n, ∫ a, ∫ w, G (Fin.succAbove 0 j) (e.symm (a, w)) ∂P' ∂(μ 0) :=
            integral_finsetSum _ fun j _ ↦ (hGp_int j).integral_prod_left
        _ = ∑ j : Fin n, ∫ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [← integral_prod _ (hGp_int j)]; exact mps.integral_comp' (G (Fin.succAbove 0 j))
    have h2 : ∫ w, phiEntropyPow p (fun a ↦ F (a, w)) (μ 0) ∂P' =
        ∫ x, G 0 x ∂Measure.pi μ := by
      have hG0 : Integrable (fun q ↦ G 0 (e.symm q)) ((μ 0).prod P') :=
        mps.integrable_comp_of_integrable (hG_int 0)
      rw [← mps.integral_comp' (G 0), integral_prod_symm _ hG0]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      have hconst : ∀ a, G 0 (e.symm (a, w)) = phiEntropyPow p (fun y ↦ F (y, w)) (μ 0) :=
        fun a ↦ by
          simp only [hGdef, hFdef, he, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv_apply, Fin.update_insertNth]
      simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]
    calc phiEntropyPow p f (Measure.pi μ)
        = phiEntropyPow p F ((μ 0).prod P') := (phiEntropyPow_comp_measurePreserving mps p hf).symm
      _ ≤ (∫ a, phiEntropyPow p (fun w ↦ F (a, w)) P' ∂(μ 0)) +
          ∫ w, phiEntropyPow p (fun a ↦ F (a, w)) (μ 0) ∂P' :=
          phiEntropyPow_prod_le hp1 hp2 hFm hF0 hFL
      _ ≤ (∑ j : Fin n, ∫ x, G (Fin.succAbove 0 j) x ∂Measure.pi μ) +
          ∫ x, G 0 x ∂Measure.pi μ := add_le_add h1 h2.le
      _ = ∑ i, ∫ x, G i x ∂Measure.pi μ := by rw [Fin.sum_univ_succAbove _ 0, add_comm]

/-- **Finite-product tensorization of power `Φ`-entropy**: for `1 < p ≤ 2`, a finite family of
probability measures `μ`, and a nonnegative measurable function `f ∈ L^p(Measure.pi μ)`,
`phiEntropyPow p f (Measure.pi μ) ≤ ∑ i, ∫ phiEntropyPow p (f (update x i ·)) (μ i)`. -/
theorem phiEntropyPow_pi_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {f : (∀ i, α i) → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hfp : MemLp f (ENNReal.ofReal p) (Measure.pi μ)) :
    phiEntropyPow p f (Measure.pi μ) ≤
      ∑ i : ι, ∫ x, phiEntropyPow p (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ := MeasurableEquiv.piCongrLeft α e
  have mp : MeasurePreserving Φ (Measure.pi fun k ↦ μ (e k)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ e
  have hupd : ∀ (k : Fin (Fintype.card ι)) (y : ∀ k, α (e k)) (v : α (e k)),
      Φ (Function.update y k v) = Function.update (Φ y) (e k) v := fun k y v ↦ by
    simpa [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using
      Function.piCongrLeft'_symm_update α e.symm y k v
  calc phiEntropyPow p f (Measure.pi μ)
      = phiEntropyPow p (fun x ↦ f (Φ x)) (Measure.pi fun k ↦ μ (e k)) :=
        (phiEntropyPow_comp_measurePreserving mp p hf).symm
    _ ≤ ∑ k, ∫ y, phiEntropyPow p (fun v ↦ f (Φ (Function.update y k v))) (μ (e k))
          ∂Measure.pi (fun k ↦ μ (e k)) :=
        phiEntropyPow_pi_fin_le (fun k ↦ μ (e k)) hp1 hp2 (hf.comp Φ.measurable)
          (fun x ↦ hf0 (Φ x)) (hfp.comp_measurePreserving mp)
    _ = ∑ k, ∫ x, phiEntropyPow p (fun v ↦ f (Function.update x (e k) v)) (μ (e k))
          ∂Measure.pi μ :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp_rw [hupd]
          exact mp.integral_comp' (fun x ↦ phiEntropyPow p
            (fun v ↦ f (Function.update x (e k) v)) (μ (e k)))
    _ = ∑ i, ∫ x, phiEntropyPow p (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ :=
        Equiv.sum_comp e fun i ↦
          ∫ x, phiEntropyPow p (fun y ↦ f (Function.update x i y)) (μ i) ∂Measure.pi μ

end PhiEntropyPow

/-! ### 3. Positive Efron--Stein Conditional Variance Sum -/

section EfronSteinVPlus

/-- The positive Efron--Stein conditional variance sum
`V_+(x) = ∑ i, ∫ (max (f x - f (Function.update x i y)) 0) ^ 2 dμ_i(y)`. -/
noncomputable def efronSteinVPlus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) : ℝ :=
  ∑ i : ι, ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i)

/-- Definitional expansion of `efronSteinVPlus`. -/
theorem efronSteinVPlus_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) :
    efronSteinVPlus μ f =
      fun x ↦ ∑ i : ι, ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i) := by rfl

/-- Pointwise evaluation of `efronSteinVPlus`. -/
@[simp, grind =]
theorem efronSteinVPlus_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    efronSteinVPlus μ f x =
      ∑ i : ι, ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i) := by rfl

/-- The positive Efron--Stein conditional variance sum is everywhere nonnegative. -/
theorem efronSteinVPlus_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → ℝ) (x : ∀ i, α i) :
    0 ≤ efronSteinVPlus μ f x :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Measurability of `efronSteinVPlus μ f` for measurable `f` and `s`-finite coordinate measures. -/
theorem measurable_efronSteinVPlus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, SFinite (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    Measurable (efronSteinVPlus μ f) := by
  rw [efronSteinVPlus_def]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((((hf.comp measurable_fst).sub (hf.comp measurable_update')).max measurable_const
      |>.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable)

end EfronSteinVPlus

/-! ### 4. The Moment Efron--Stein Inequality -/

section MomentEfronStein

private lemma variance_eq_integral_posPart_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → ℝ} (hg : MemLp g 2 ν) :
    variance g ν = ∫ x, ∫ y, (max (g x - g y) 0) ^ 2 ∂ν ∂ν := by
  have hprod := TauCeti.integral_norm_sub_sq_prod hg
  simp only [probReal_univ, one_mul, Real.norm_eq_abs, sq_abs] at hprod
  have hvar : variance g ν = ∫ x, (g x) ^ 2 ∂ν - (∫ x, g x ∂ν) ^ 2 := by
    rw [variance_eq_sub hg]; rfl
  have hpos_int : Integrable (fun z : α × α ↦ (max (g z.1 - g z.2) 0) ^ 2) (ν.prod ν) :=
    integrable_posPart_sq ((hg.comp_fst ν).sub (hg.comp_snd ν))
  have hpos_swap : Integrable (fun z : α × α ↦ (max (g z.2 - g z.1) 0) ^ 2) (ν.prod ν) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hpos_int
  have hswap : ∫ z : α × α, (max (g z.2 - g z.1) 0) ^ 2 ∂(ν.prod ν) =
      ∫ z : α × α, (max (g z.1 - g z.2) 0) ^ 2 ∂(ν.prod ν) :=
    Measure.measurePreserving_swap.integral_comp' (f := MeasurableEquiv.prodComm)
      (fun z ↦ (max (g z.1 - g z.2) 0) ^ 2)
  have hsplit : ∀ a b : ℝ, (a - b) ^ 2 = (max (a - b) 0) ^ 2 + (max (b - a) 0) ^ 2 := fun a b ↦ by
    rcases le_total b a with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have h2 : 2 * variance g ν = 2 * ∫ z : α × α, (max (g z.1 - g z.2) 0) ^ 2 ∂(ν.prod ν) := by
    rw [hvar, ← hprod]
    simp_rw [hsplit]
    rw [integral_add hpos_int hpos_swap, hswap]; ring
  rw [← integral_prod _ hpos_int]
  linarith

private lemma integral_posPart_sq_le_efronSteinVPlus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 (Measure.pi μ)) :
    ∫ x, (max (f x - ∫ y, f y ∂Measure.pi μ) 0) ^ 2 ∂Measure.pi μ ≤
      ∫ x, efronSteinVPlus μ f x ∂Measure.pi μ := by
  set P := Measure.pi μ
  set m := ∫ y, f y ∂P
  have hsub2 : MemLp (fun x ↦ f x - m) 2 P := hf2.sub (memLp_const m)
  have hsq_int : Integrable (fun x ↦ (f x - m) ^ 2) P := by simpa using hsub2.integrable_sq
  have hstep1 : ∫ x, (max (f x - m) 0) ^ 2 ∂P ≤ variance f P := by
    rw [variance_eq_integral hf.aemeasurable]
    exact integral_mono (integrable_posPart_sq hsub2) hsq_int fun x ↦ max_sub_zero_sq_le_sq _
  have hcoord_int : ∀ i : ι, Integrable
      (fun x ↦ ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i)) P := fun i ↦ by
    have hmp := TauCeti.measurePreserving_update_prod_pi μ i
    exact (integrable_posPart_sq
      ((hf2.comp_fst (μ i)).sub (hf2.comp_measurePreserving hmp))).integral_prod_left
  have hvar_ae : ∀ i : ι, ∀ᵐ x ∂P,
      evariance (fun y ↦ f (Function.update x i y)) (μ i) =
        ENNReal.ofReal (∫ y₁, ∫ y₂,
          (max (f (Function.update x i y₁) - f (Function.update x i y₂)) 0) ^ 2 ∂(μ i) ∂(μ i)) :=
    fun i ↦ (TauCeti.ae_memLp_pi_update μ i hf2).mono fun x hx ↦ by
      rw [← variance_eq_integral_posPart_sq hx, hx.ofReal_variance_eq]
  have hinner_int : ∀ i : ι, Integrable (fun x ↦ ∫ y₁, ∫ y₂,
      (max (f (Function.update x i y₁) - f (Function.update x i y₂)) 0) ^ 2 ∂(μ i) ∂(μ i)) P :=
    fun i ↦ ((TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable
      (hcoord_int i)).integral_prod_left.congr (ae_of_all _ fun _ ↦ by
        simp only [Function.comp_apply, Function.update_idem])
  have hfin : ∀ i : ι, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P ≠ ∞ :=
    fun i ↦ by
      rw [lintegral_congr_ae (hvar_ae i)]
      exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp
          (hinner_int i).hasFiniteIntegral).ne
  have hcoord_eq : ∀ i : ι,
      (∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P).toReal =
        ∫ x, ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i) ∂P := fun i ↦ by
    rw [lintegral_congr_ae (hvar_ae i), ← integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (hinner_int i).aestronglyMeasurable]
    simpa only [Function.update_idem] using TauCeti.integral_integral_update_pi μ i (hcoord_int i)
  have hvar_le : variance f P ≤ ∫ x, efronSteinVPlus μ f x ∂P := by
    calc variance f P = (evariance f P).toReal := rfl
      _ ≤ (∑ i : ι, ∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i)
            (TauCeti.Probability.efronStein μ hf hf2)
      _ = ∑ i : ι, (∫⁻ x, evariance (fun y ↦ f (Function.update x i y)) (μ i) ∂P).toReal :=
          ENNReal.toReal_sum fun i _ ↦ hfin i
      _ = ∑ i : ι, ∫ x, ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i) ∂P :=
          Finset.sum_congr rfl fun i _ ↦ hcoord_eq i
      _ = ∫ x, efronSteinVPlus μ f x ∂P := by
          simp only [efronSteinVPlus_apply]
          exact (integral_finsetSum Finset.univ fun i _ ↦ hcoord_int i).symm
  exact hstep1.trans hvar_le

private lemma rpow_sub_le_mul_rpow_sub {p u v : ℝ} (hp1 : 1 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ p - v ^ p ≤ p * u ^ (p - 1) * (u - v) := by
  rcases eq_or_lt_of_le hu with rfl | hu'
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero, zero_mul, zero_sub]
    exact neg_nonpos.mpr (Real.rpow_nonneg hv p)
  rcases le_total v u with hvu | huv
  · rcases eq_or_lt_of_le hvu with rfl | hvu'
    · simp
    obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) hvu'
      (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hv.trans_lt hx.1).ne'))
    have hslope : u ^ p - v ^ p = p * c ^ (p - 1) * (u - v) := by
      have hne : u - v ≠ 0 := sub_ne_zero.mpr hvu'.ne'
      field_simp at hcmvt; linarith
    rw [hslope]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hv.trans hc.1.le) hc.2.le (by linarith)) (by linarith)) (by linarith)
  · rcases eq_or_lt_of_le huv with rfl | huv'
    · simp
    obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
      (fun t ↦ p * t ^ (p - 1)) huv'
      (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
      (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hu'.trans hx.1).ne'))
    have hslope : v ^ p - u ^ p = p * c ^ (p - 1) * (v - u) := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr huv'.ne'
      field_simp at hcmvt; linarith
    have hle : p * u ^ (p - 1) * (v - u) ≤ p * c ^ (p - 1) * (v - u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu hc.1.le (by linarith)) (by linarith)) (by linarith)
    linarith

private lemma phiEntropyPow_le_one_coord_indicator {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {p : ℝ} (hp1 : 1 < p) {g : α → ℝ}
    (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgp : MemLp g (ENNReal.ofReal p) ν) :
    phiEntropyPow p g ν ≤
      p * ∫ z : α × α,
        (if g z.2 < g z.1 then ((g z.1) ^ (p - 1) - (g z.2) ^ (p - 1)) * (g z.1 - g z.2) else 0)
        ∂(ν.prod ν) := by
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hg_int : Integrable g ν := (hgp.mono_exponent h1p).integrable le_rfl
  have hgp_int : Integrable (fun x ↦ (g x) ^ p) ν :=
    integrable_rpow_of_memLp hp0 (ae_of_all _ hg0) hgp
  have hgp1_int : Integrable (fun x ↦ (g x) ^ (p - 1)) ν := by
    refine (hgp_int.add (integrable_const (1 : ℝ))).mono'
      (hg.pow_const (p - 1)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg0 x) _)]
    change (g x) ^ (p - 1) ≤ (g x) ^ p + 1
    rcases le_total (g x) 1 with h1 | h1
    · exact (Real.rpow_le_one (hg0 x) h1 (by linarith)).trans
        (by linarith [Real.rpow_nonneg (hg0 x) p])
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : p - 1 ≤ p)).trans (by linarith)
  set mg := ∫ y, g y ∂ν
  set A : α × α → ℝ := fun z ↦ (g z.1) ^ (p - 1) * (g z.1 - g z.2)
  set S : α × α → ℝ := fun z ↦ ((g z.1) ^ (p - 1) - (g z.2) ^ (p - 1)) * (g z.1 - g z.2)
  set K : α × α → ℝ := fun z ↦ if g z.2 < g z.1 then S z else 0
  have hterm_int : Integrable (fun x ↦ (g x) ^ (p - 1) * (g x - mg)) ν := by
    have heq : (fun x ↦ (g x) ^ (p - 1) * (g x - mg)) =
        fun x ↦ (g x) ^ p - mg * (g x) ^ (p - 1) := by
      ext x; rw [mul_sub, rpow_pred_mul_self hp1 (hg0 x), mul_comm]
    rw [heq]; exact hgp_int.sub (hgp1_int.const_mul mg)
  have hstep1 : phiEntropyPow p g ν ≤ p * ∫ x, (g x) ^ (p - 1) * (g x - mg) ∂ν := by
    rw [phiEntropyPow_def, ← integral_const_mul,
      show (∫ x, (g x) ^ p ∂ν) - mg ^ p = ∫ x, ((g x) ^ p - mg ^ p) ∂ν by
        rw [integral_sub hgp_int (integrable_const _), integral_const, probReal_univ, one_smul]]
    exact integral_mono (hgp_int.sub (integrable_const _)) (hterm_int.const_mul p) fun x ↦ by
      simpa only [mul_assoc] using rpow_sub_le_mul_rpow_sub hp1 (hg0 x) (integral_nonneg hg0)
  have hA_int : Integrable A (ν.prod ν) := by
    have heq : A = fun z ↦ (g z.1) ^ p - (g z.1) ^ (p - 1) * g z.2 := by
      ext z; dsimp only [A]; rw [mul_sub, rpow_pred_mul_self hp1 (hg0 z.1)]
    rw [heq]; exact (hgp_int.comp_fst ν).sub (hgp1_int.mul_prod hg_int)
  have hdouble : ∫ x, (g x) ^ (p - 1) * (g x - mg) ∂ν = ∫ z, A z ∂(ν.prod ν) := by
    rw [integral_prod _ hA_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [A]
    rw [integral_const_mul, integral_sub (integrable_const _) hg_int, integral_const,
      probReal_univ, one_smul]
  have hA_swap := Measure.measurePreserving_swap.integrable_comp_of_integrable hA_int
  have hS_eq : S = fun z ↦ A z + (A ∘ Prod.swap) z := funext fun z ↦ by
    dsimp only [S, A, Function.comp_apply, Prod.swap]; ring
  have hS_int : Integrable S (ν.prod ν) := hS_eq ▸ hA_int.add hA_swap
  have hK_int : Integrable K (ν.prod ν) :=
    (hS_int.indicator (measurableSet_lt (hg.comp measurable_snd) (hg.comp measurable_fst))).congr
      (ae_of_all _ fun z ↦ by simp only [K, Set.indicator, Set.mem_ofPred_eq, Function.comp_apply])
  have hK_swap := Measure.measurePreserving_swap.integrable_comp_of_integrable hK_int
  have hS_split : S = fun z ↦ K z + (K ∘ Prod.swap) z := funext fun z ↦ by
    dsimp only [K, S, Function.comp_apply, Prod.swap]
    rcases lt_trichotomy (g z.2) (g z.1) with h | h | h
    · rw [ite_eq_left h, ite_eq_right h.asymm, add_zero]
    · rw [ite_eq_right h.not_lt, ite_eq_right h.symm.not_lt, h]; ring
    · rw [ite_eq_right h.asymm, ite_eq_left h, zero_add]; ring
  have hswapA : ∫ z, (A ∘ Prod.swap) z ∂(ν.prod ν) = ∫ z, A z ∂(ν.prod ν) :=
    Measure.measurePreserving_swap.integral_comp' (f := MeasurableEquiv.prodComm) A
  have hswapK : ∫ z, (K ∘ Prod.swap) z ∂(ν.prod ν) = ∫ z, K z ∂(ν.prod ν) :=
    Measure.measurePreserving_swap.integral_comp' (f := MeasurableEquiv.prodComm) K
  have h2eq : 2 * ∫ z, A z ∂(ν.prod ν) = 2 * ∫ z, K z ∂(ν.prod ν) := by
    have h1 : ∫ z, S z ∂(ν.prod ν) = 2 * ∫ z, A z ∂(ν.prod ν) := by
      rw [hS_eq]; dsimp only; rw [integral_add hA_int hA_swap, hswapA]; ring
    have h2 : ∫ z, S z ∂(ν.prod ν) = 2 * ∫ z, K z ∂(ν.prod ν) := by
      rw [hS_split]; dsimp only; rw [integral_add hK_int hK_swap, hswapK]; ring
    linarith
  rw [hdouble] at hstep1
  exact hstep1.trans_eq (by congr 1; linarith)

private lemma integral_rpow_inv_le_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) {u : Ω → ℝ}
    (hu0 : ∀ x, 0 ≤ u x) (hus : MemLp u (ENNReal.ofReal s) μ) :
    (∫ x, (u x) ^ r ∂μ) ^ (1 / r) ≤ (∫ x, (u x) ^ s ∂μ) ^ (1 / s) := by
  have hs : 0 < s := hr.trans_le hrs
  have hjen := phiEntropyPow_nonneg ((one_le_div hr).mpr hrs)
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hu0 x) r) (memLp_rpow_of_memLp hr hs hu0 hus)
  rw [phiEntropyPow_def, sub_nonneg] at hjen
  have hsimp : ∫ x, ((u x) ^ r) ^ (s / r) ∂μ = ∫ x, (u x) ^ s ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← Real.rpow_mul (hu0 x), mul_div_cancel₀ _ hr.ne'])
  rw [hsimp] at hjen
  have hnn : 0 ≤ ∫ x, (u x) ^ r ∂μ := integral_nonneg fun x ↦ Real.rpow_nonneg (hu0 x) r
  calc (∫ x, (u x) ^ r ∂μ) ^ (1 / r)
      = ((∫ x, (u x) ^ r ∂μ) ^ (s / r)) ^ (1 / s) := by
        rw [← Real.rpow_mul hnn]; congr 1; field_simp
    _ ≤ (∫ x, (u x) ^ s ∂μ) ^ (1 / s) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hjen (by positivity)

private lemma phiEntropyPow_one_coord_posPart_bound {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {q : ℝ} (hq : 2 < q) (m : ℝ)
    {g : α → ℝ} (hg : Measurable g) (hg2 : MemLp g 2 ν)
    (hU : MemLp (fun y ↦ (max (g y - m) 0) ^ (q - 1)) (ENNReal.ofReal (q / (q - 1))) ν)
    (hAi : Integrable (fun y₁ ↦ (max (g y₁ - m) 0) ^ (q - 2) *
      ∫ y₂, (max (g y₁ - g y₂) 0) ^ 2 ∂ν) ν) :
    phiEntropyPow (q / (q - 1)) (fun y ↦ (max (g y - m) 0) ^ (q - 1)) ν ≤
      q * ∫ y₁, (max (g y₁ - m) 0) ^ (q - 2) * ∫ y₂, (max (g y₁ - g y₂) 0) ^ 2 ∂ν ∂ν := by
  set p : ℝ := q / (q - 1)
  set Y : α → ℝ := fun y ↦ max (g y - m) 0
  set U : α → ℝ := fun y ↦ (Y y) ^ (q - 1)
  have hqm1 : 1 < q - 1 := by linarith
  have hp1 : 1 < p := by rw [one_lt_div (by linarith)]; linarith
  have hY_meas : Measurable Y := (hg.sub measurable_const).max measurable_const
  have hY0 : ∀ y, 0 ≤ Y y := fun y ↦ le_max_right _ _
  have hU_meas : Measurable U := hY_meas.pow_const (q - 1)
  have hU0 : ∀ y, 0 ≤ U y := fun y ↦ Real.rpow_nonneg (hY0 y) (q - 1)
  have h1 := phiEntropyPow_le_one_coord_indicator hp1 hU_meas hU0 hU
  set H : α × α → ℝ := fun z ↦ (Y z.1) ^ (q - 2) * (max (g z.1 - g z.2) 0) ^ 2
  have hH_meas : Measurable H :=
    ((hY_meas.comp measurable_fst).pow_const (q - 2)).mul
      ((((hg.comp measurable_fst).sub (hg.comp measurable_snd)).max measurable_const).pow_const 2)
  have hH_int : Integrable H (ν.prod ν) := by
    rw [integrable_prod_iff hH_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun y₁ ↦
      (integrable_posPart_sq ((memLp_const (g y₁)).sub hg2)).const_mul ((Y y₁) ^ (q - 2)), ?_⟩
    have heq : (fun y₁ ↦ ∫ y₂, ‖H (y₁, y₂)‖ ∂ν) =
        fun y₁ ↦ (Y y₁) ^ (q - 2) * ∫ y₂, (max (g y₁ - g y₂) 0) ^ 2 ∂ν := by
      ext y₁
      simp only [H, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ ↦
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hY0 _) _) (sq_nonneg _)))
    rwa [heq]
  have hpt_le : ∀ z : α × α,
      (if U z.2 < U z.1 then ((U z.1) ^ (p - 1) - (U z.2) ^ (p - 1)) * (U z.1 - U z.2) else 0) ≤
      (q - 1) * H z := fun z ↦ by
    split_ifs with hlt
    · have hba : Y z.2 < Y z.1 := by
        by_contra hnot; push Not at hnot
        exact hlt.not_ge (Real.rpow_le_rpow (hY0 _) hnot (by linarith))
      have hpm1 : p - 1 = 1 / (q - 1) := by simp only [p]; field_simp; ring
      have hUp : ∀ y, (U y) ^ (p - 1) = Y y := fun y ↦ by
        simp only [U, hpm1]
        rw [← Real.rpow_mul (hY0 y), mul_one_div_cancel (by linarith), Real.rpow_one]
      rw [hUp, hUp]
      have hmvt : (Y z.1) ^ (q - 1) - (Y z.2) ^ (q - 1) ≤
          (q - 1) * (Y z.1) ^ (q - 2) * (Y z.1 - Y z.2) := by
        simpa only [show q - 1 - 1 = q - 2 by ring] using
          rpow_sub_le_mul_rpow_sub hqm1 (hY0 _) (hY0 _)
      have hdiff : Y z.1 - Y z.2 ≤ max (g z.1 - g z.2) 0 := by
        simp only [Y]
        have := le_max_right (g z.2 - m) 0; have := le_max_left (g z.2 - m) 0
        have := le_max_right (g z.1 - g z.2) 0; have := le_max_left (g z.1 - g z.2) 0
        rcases max_cases (g z.1 - m) 0 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      calc (Y z.1 - Y z.2) * ((Y z.1) ^ (q - 1) - (Y z.2) ^ (q - 1))
          ≤ (Y z.1 - Y z.2) * ((q - 1) * (Y z.1) ^ (q - 2) * (Y z.1 - Y z.2)) :=
            mul_le_mul_of_nonneg_left hmvt (by linarith)
        _ = (q - 1) * ((Y z.1) ^ (q - 2) * (Y z.1 - Y z.2) ^ 2) := by ring
        _ ≤ (q - 1) * H z :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) hdiff 2) (Real.rpow_nonneg (hY0 _) _)) (by linarith)
    · exact mul_nonneg (by linarith) (mul_nonneg (Real.rpow_nonneg (hY0 _) _) (sq_nonneg _))
  have hind_int : Integrable (fun z : α × α ↦
      if U z.2 < U z.1 then ((U z.1) ^ (p - 1) - (U z.2) ^ (p - 1)) * (U z.1 - U z.2) else 0)
      (ν.prod ν) := by
    have hsm : AEStronglyMeasurable (fun z : α × α ↦
        if U z.2 < U z.1 then ((U z.1) ^ (p - 1) - (U z.2) ^ (p - 1)) * (U z.1 - U z.2) else 0)
        (ν.prod ν) :=
      ((((((hU_meas.comp measurable_fst).pow_const (p - 1)).sub
        ((hU_meas.comp measurable_snd).pow_const (p - 1))).mul
        ((hU_meas.comp measurable_fst).sub (hU_meas.comp measurable_snd))).indicator
        (measurableSet_lt (hU_meas.comp measurable_snd) (hU_meas.comp measurable_fst)))
        |>.aestronglyMeasurable).congr (ae_of_all _ fun z ↦ by
          simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply, Pi.mul_apply,
            Pi.sub_apply])
    refine (hH_int.const_mul (q - 1)).mono' hsm (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by
      split_ifs with hlt
      · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hU0 _) hlt.le (by linarith)))
          (sub_nonneg.mpr hlt.le)
      · exact le_rfl)]
    exact hpt_le z
  have h2 := integral_mono hind_int (hH_int.const_mul (q - 1)) hpt_le
  rw [integral_const_mul, integral_prod _ hH_int] at h2
  have hH_eq : ∫ y₁, ∫ y₂, H (y₁, y₂) ∂ν ∂ν =
      ∫ y₁, (Y y₁) ^ (q - 2) * ∫ y₂, (max (g y₁ - g y₂) 0) ^ 2 ∂ν ∂ν :=
    integral_congr_ae (ae_of_all _ fun y₁ ↦ by simp only [H, integral_const_mul])
  rw [hH_eq] at h2
  have hpq : p * (q - 1) = q := by simp only [p]; field_simp
  calc phiEntropyPow p U ν
      ≤ p * ((q - 1) * ∫ y₁, (Y y₁) ^ (q - 2) * ∫ y₂, (max (g y₁ - g y₂) 0) ^ 2 ∂ν ∂ν) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ = q * ∫ y₁, (Y y₁) ^ (q - 2) * ∫ y₂, (max (g y₁ - g y₂) 0) ^ 2 ∂ν ∂ν := by
        rw [← mul_assoc, hpq]

private lemma moment_efronStein_recurrence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {q : ℝ} (hq : 2 < q) (hf : Measurable f)
    (hfq : MemLp f (ENNReal.ofReal q) (Measure.pi μ))
    (hvq : MemLp (fun x ↦ Real.sqrt (efronSteinVPlus μ f x)) (ENNReal.ofReal q) (Measure.pi μ)) :
    ∫ x, (max (f x - ∫ y, f y ∂Measure.pi μ) 0) ^ q ∂Measure.pi μ -
        (∫ x, (max (f x - ∫ y, f y ∂Measure.pi μ) 0) ^ (q - 1) ∂Measure.pi μ) ^ (q / (q - 1)) ≤
      q * (∫ x, (max (f x - ∫ y, f y ∂Measure.pi μ) 0) ^ q ∂Measure.pi μ) ^ ((q - 2) / q) *
        (∫ x, (Real.sqrt (efronSteinVPlus μ f x)) ^ q ∂Measure.pi μ) ^ (2 / q) := by
  set P := Measure.pi μ
  set m := ∫ y, f y ∂P
  set Y : (∀ i, α i) → ℝ := fun x ↦ max (f x - m) 0
  set p : ℝ := q / (q - 1)
  have hq0 : 0 < q := by linarith
  have hqm2 : 0 < q - 2 := by linarith
  have hp1 : 1 < p := by rw [one_lt_div (by linarith)]; linarith
  have hp2 : p ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hY_meas : Measurable Y := (hf.sub measurable_const).max measurable_const
  have hY0 : ∀ x, 0 ≤ Y x := fun x ↦ le_max_right _ _
  have hYq : MemLp Y (ENNReal.ofReal q) P := memLp_posPart_sub m hf hfq
  set U : (∀ i, α i) → ℝ := fun x ↦ (Y x) ^ (q - 1)
  have hU_meas : Measurable U := hY_meas.pow_const (q - 1)
  have hU0 : ∀ x, 0 ≤ U x := fun x ↦ Real.rpow_nonneg (hY0 x) (q - 1)
  have hUp_eq : ∀ x, (U x) ^ p = (Y x) ^ q := fun x ↦ by
    simp only [U, p]; rw [← Real.rpow_mul (hY0 x), mul_div_cancel₀ _ (by linarith)]
  have hU_mem : MemLp U (ENNReal.ofReal p) P := memLp_rpow_of_memLp (by linarith) hq0 hY0 hYq
  have hLHS_eq : phiEntropyPow p U P =
      ∫ x, (Y x) ^ q ∂P - (∫ x, (Y x) ^ (q - 1) ∂P) ^ (q / (q - 1)) := by
    simp only [phiEntropyPow_def, hUp_eq, U, p]
  have hYqm2_mem : MemLp (fun x ↦ (Y x) ^ (q - 2)) (ENNReal.ofReal (q / (q - 2))) P :=
    memLp_rpow_of_memLp hqm2 hq0 hY0 hYq
  have hV_mem : MemLp (efronSteinVPlus μ f) (ENNReal.ofReal (q / 2)) P := by
    have hsq := memLp_rpow_of_memLp (r := 2) (s := q) (by norm_num) hq0
      (fun x ↦ Real.sqrt_nonneg (efronSteinVPlus μ f x)) hvq
    have heq : (fun x ↦ (Real.sqrt (efronSteinVPlus μ f x)) ^ (2 : ℝ)) = efronSteinVPlus μ f := by
      ext x; rw [Real.rpow_two, Real.sq_sqrt (efronSteinVPlus_nonneg μ f x)]
    rwa [heq] at hsq
  have hconj : Real.HolderConjugate (q / (q - 2)) (q / 2) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div hqm2]; linarith, ?_⟩; field_simp; ring
  have hYV_int : Integrable (fun x ↦ (Y x) ^ (q - 2) * efronSteinVPlus μ f x) P := by
    have hht : ENNReal.HolderTriple (ENNReal.ofReal (q / (q - 2))) (ENNReal.ofReal (q / 2)) 1 :=
      ⟨by rw [← ENNReal.ofReal_inv_of_pos (div_pos hq0 hqm2),
            ← ENNReal.ofReal_inv_of_pos (by linarith),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            hconj.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
    exact hYqm2_mem.integrable_mul hV_mem
  have hAi_int : ∀ i : ι, Integrable (fun x ↦ (Y x) ^ (q - 2) *
      ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i)) P := fun i ↦ by
    have hm : Measurable (fun x ↦ (Y x) ^ (q - 2) *
        ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i)) :=
      (hY_meas.pow_const (q - 2)).mul
        ((((hf.comp measurable_fst).sub (hf.comp measurable_update')).max measurable_const
          |>.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable)
    refine hYV_int.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hY0 x) _)
      (integral_nonneg fun _ ↦ sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j ↦ ∫ y, (max (f x - f (Function.update x j y)) 0) ^ 2 ∂(μ j))
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i))
      (Real.rpow_nonneg (hY0 x) _)
  have hf2 : MemLp f 2 P := hfq.mono_exponent (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq.le)
  have hcoord : ∀ i : ι,
      ∫ x, phiEntropyPow p (fun y ↦ U (Function.update x i y)) (μ i) ∂P ≤
        q * ∫ x, (Y x) ^ (q - 2) *
          (∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i)) ∂P := fun i ↦ by
    set Ai : (∀ j, α j) → ℝ := fun x ↦
      (Y x) ^ (q - 2) * ∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i)
    have hAi_prod : Integrable (fun w : (∀ j, α j) × α i ↦ Ai (Function.update w.1 i w.2))
        (P.prod (μ i)) :=
      (TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable (hAi_int i)
    have hcoord_ae : ∀ᵐ x ∂P,
        phiEntropyPow p (fun y ↦ U (Function.update x i y)) (μ i) ≤
          q * ∫ y₁, Ai (Function.update x i y₁) ∂(μ i) := by
      filter_upwards [TauCeti.ae_memLp_pi_update μ i hU_mem,
        TauCeti.ae_memLp_pi_update μ i hf2, hAi_prod.prod_right_ae] with x hxU hxf2 hxAi
      have hAi' : Integrable (fun y₁ ↦ (max (f (Function.update x i y₁) - m) 0) ^ (q - 2) *
          ∫ y₂, (max (f (Function.update x i y₁) - f (Function.update x i y₂)) 0) ^ 2 ∂(μ i))
          (μ i) := by simpa only [Ai, Y, Function.update_idem] using hxAi
      simpa only [Ai, Y, U, p, Function.update_idem, Function.comp_apply] using
        phiEntropyPow_one_coord_posPart_bound hq m (hf.comp (measurable_update x)) hxf2 hxU hAi'
    have h3 := integral_mono_ae (integrable_phiEntropyPow_update μ hp1 hU_meas hU0 hU_mem i)
      (hAi_prod.integral_prod_left.const_mul q) hcoord_ae
    rwa [integral_const_mul, TauCeti.integral_integral_update_pi μ i (hAi_int i)] at h3
  have hsum_le : phiEntropyPow p U P ≤ q * ∫ x, (Y x) ^ (q - 2) * efronSteinVPlus μ f x ∂P := by
    calc phiEntropyPow p U P
        ≤ ∑ i : ι, ∫ x, phiEntropyPow p (fun y ↦ U (Function.update x i y)) (μ i) ∂P :=
          phiEntropyPow_pi_le μ hp1 hp2 hU_meas hU0 hU_mem
      _ ≤ ∑ i : ι, q * ∫ x, (Y x) ^ (q - 2) *
            (∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i)) ∂P :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = q * ∑ i : ι, ∫ x, (Y x) ^ (q - 2) *
            (∫ y, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂(μ i)) ∂P :=
          (Finset.mul_sum _ _ _).symm
      _ = q * ∫ x, (Y x) ^ (q - 2) * efronSteinVPlus μ f x ∂P := by
          congr 1; rw [← integral_finsetSum Finset.univ fun i _ ↦ hAi_int i]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            simp only [efronSteinVPlus_apply, Finset.mul_sum])
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (hY0 x) _)
    (ae_of_all _ fun x ↦ efronSteinVPlus_nonneg μ f x) hYqm2_mem hV_mem
  have h1eq : (∫ x, ((Y x) ^ (q - 2)) ^ (q / (q - 2)) ∂P) ^ (1 / (q / (q - 2))) =
      (∫ x, (Y x) ^ q ∂P) ^ ((q - 2) / q) := by
    rw [one_div_div]; congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [← Real.rpow_mul (hY0 x), mul_div_cancel₀ _ hqm2.ne'])
  have h2eq : (∫ x, (efronSteinVPlus μ f x) ^ (q / 2) ∂P) ^ (1 / (q / 2)) =
      (∫ x, (Real.sqrt (efronSteinVPlus μ f x)) ^ q ∂P) ^ (2 / q) := by
    rw [one_div_div]; congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (efronSteinVPlus_nonneg μ f x)]
      congr 1; ring)
  rw [h1eq, h2eq] at hholder
  rw [← hLHS_eq]
  exact hsum_le.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hholder hq0.le)

private lemma bblm_induction_step_algebra {q a aq1 b : ℝ} (hq : 2 < q) (ha : 0 ≤ a)
    (haq1 : 0 ≤ aq1) (hb : 0 ≤ b)
    (hrec : a ^ q - aq1 ^ q ≤ q * a ^ (q - 2) * b ^ 2)
    (hprev : aq1 ≤ Real.sqrt (2 * bblmKappa * (q - 1)) * b) :
    a ≤ Real.sqrt (2 * bblmKappa * q) * b := by
  by_contra hlt
  push Not at hlt
  have hκ : 0 < bblmKappa := bblmKappa_pos
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have ha_pos : 0 < a := (mul_nonneg (Real.sqrt_nonneg _) hb).trans_lt hlt
  have hsq_lt : 2 * bblmKappa * q * b ^ 2 < a ^ 2 := by
    have h1 := pow_lt_pow_left₀ hlt (mul_nonneg (Real.sqrt_nonneg _) hb) two_ne_zero
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
  have hratio : aq1 < Real.sqrt ((q - 1) / q) * a := by
    have hden_pos : 0 < Real.sqrt (2 * bblmKappa * q) := Real.sqrt_pos.mpr (by positivity)
    have hb_lt : b < a / Real.sqrt (2 * bblmKappa * q) := (lt_div_iff₀' hden_pos).mpr hlt
    calc aq1 ≤ Real.sqrt (2 * bblmKappa * (q - 1)) * b := hprev
      _ < Real.sqrt (2 * bblmKappa * (q - 1)) * (a / Real.sqrt (2 * bblmKappa * q)) :=
          mul_lt_mul_of_pos_left hb_lt (Real.sqrt_pos.mpr (by positivity))
      _ = (Real.sqrt (2 * bblmKappa * (q - 1)) / Real.sqrt (2 * bblmKappa * q)) * a := by ring
      _ = Real.sqrt ((q - 1) / q) * a := by
          rw [← Real.sqrt_div (by positivity)]; congr 2; field_simp
  have hpow_lt : aq1 ^ q < Real.exp (-(1 / 2 : ℝ)) * a ^ q := by
    have h1 : aq1 ^ q < (Real.sqrt ((q - 1) / q) * a) ^ q :=
      Real.rpow_lt_rpow haq1 hratio hq0
    rw [Real.mul_rpow (Real.sqrt_nonneg _) ha] at h1
    have h2 : (Real.sqrt ((q - 1) / q)) ^ q ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have hfrac : (q - 1) / q = 1 - 1 / q := by field_simp
      have hnn : 0 ≤ 1 - 1 / q := by rw [← hfrac]; positivity
      have hexp : 1 - 1 / q ≤ Real.exp (-(1 / q)) := by
        linarith [Real.add_one_le_exp (-(1 / q))]
      rw [hfrac, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
      calc (1 - 1 / q) ^ (1 / 2 * q)
          ≤ (Real.exp (-(1 / q))) ^ (1 / 2 * q) := Real.rpow_le_rpow hnn hexp (by positivity)
        _ = Real.exp (-(1 / q) * (1 / 2 * q)) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        _ = Real.exp (-(1 / 2 : ℝ)) := by congr 1; field_simp
    exact h1.trans_le (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg ha q))
  have hlower : (2 * bblmKappa)⁻¹ * a ^ q < a ^ q - aq1 ^ q := by
    rw [inv_two_mul_bblmKappa]; linarith
  have hupper : q * a ^ (q - 2) * b ^ 2 < (2 * bblmKappa)⁻¹ * a ^ q := by
    have h1 : q * b ^ 2 < (2 * bblmKappa)⁻¹ * a ^ 2 := by
      rw [inv_mul_eq_div, lt_div_iff₀ (by positivity)]; linarith
    have ha_pow : a ^ (q - 2) * a ^ 2 = a ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ha_pos]; congr 1; push_cast; ring
    calc q * a ^ (q - 2) * b ^ 2 = a ^ (q - 2) * (q * b ^ 2) := by ring
      _ < a ^ (q - 2) * ((2 * bblmKappa)⁻¹ * a ^ 2) :=
          mul_lt_mul_of_pos_left h1 (Real.rpow_pos_of_pos ha_pos _)
      _ = (2 * bblmKappa)⁻¹ * (a ^ (q - 2) * a ^ 2) := by ring
      _ = (2 * bblmKappa)⁻¹ * a ^ q := by rw [ha_pow]
  linarith

private lemma moment_efronStein_posPart_pi_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) :
    ∀ (n : ℕ) {q : ℝ}, 2 ≤ q → q ≤ 2 + (n : ℝ) →
      MemLp f (ENNReal.ofReal q) (Measure.pi μ) →
      MemLp (fun x ↦ Real.sqrt (efronSteinVPlus μ f x)) (ENNReal.ofReal q) (Measure.pi μ) →
      (∫ x, (max (f x - ∫ y, f y ∂Measure.pi μ) 0) ^ q ∂Measure.pi μ) ^ (1 / q) ≤
        Real.sqrt (2 * bblmKappa * q) *
          (∫ x, (Real.sqrt (efronSteinVPlus μ f x)) ^ q ∂Measure.pi μ) ^ (1 / q) := by
  set P := Measure.pi μ
  set m := ∫ y, f y ∂P
  set Y : (∀ i, α i) → ℝ := fun x ↦ max (f x - m) 0
  set W : (∀ i, α i) → ℝ := fun x ↦ Real.sqrt (efronSteinVPlus μ f x)
  have hY0 : ∀ x, 0 ≤ Y x := fun x ↦ le_max_right _ _
  have hW0 : ∀ x, 0 ≤ W x := fun x ↦ Real.sqrt_nonneg _
  have hL2 : ∀ {q : ℝ}, 2 ≤ q → MemLp f (ENNReal.ofReal q) P → MemLp W (ENNReal.ofReal q) P →
      (∫ x, (Y x) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ (∫ x, (W x) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
    intro q hq hfq _
    have hf2 : MemLp f 2 P := hfq.mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hq)
    have hbase := integral_posPart_sq_le_efronSteinVPlus μ hf hf2
    have hEq1 : (fun x ↦ (Y x) ^ (2 : ℝ)) = fun x ↦ (Y x) ^ 2 := by ext x; exact Real.rpow_two _
    have hEq2 : (fun x ↦ (W x) ^ (2 : ℝ)) = efronSteinVPlus μ f := by
      ext x; rw [Real.rpow_two, Real.sq_sqrt (efronSteinVPlus_nonneg μ f x)]
    rw [hEq1, hEq2]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hbase (by norm_num)
  intro n
  induction n with
  | zero =>
    intro q hq hqle hfq hvq
    have hq2 : q = 2 := by norm_num at hqle; linarith
    subst hq2
    have hconst : 1 ≤ Real.sqrt (2 * bblmKappa * 2) :=
      Real.le_sqrt_of_sq_le (by linarith [one_lt_two_mul_bblmKappa])
    calc (∫ x, (Y x) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)
        ≤ 1 * (∫ x, (W x) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
          rw [one_mul]; exact hL2 le_rfl hfq hvq
      _ ≤ Real.sqrt (2 * bblmKappa * 2) * (∫ x, (W x) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hconst
            (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hW0 x) _) _)
  | succ n ih =>
    intro q hq hqle hfq hvq
    rcases eq_or_lt_of_le hq with rfl | hq2
    · exact ih le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n]) hfq hvq
    have hq0 : 0 < q := by linarith
    have hrec_raw := moment_efronStein_recurrence μ hq2 hf hfq hvq
    set a := (∫ x, (Y x) ^ q ∂P) ^ (1 / q)
    set aq1 := (∫ x, (Y x) ^ (q - 1) ∂P) ^ (1 / (q - 1))
    set b := (∫ x, (W x) ^ q ∂P) ^ (1 / q)
    have ha0 : 0 ≤ a := Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hY0 x) q) _
    have haq10 : 0 ≤ aq1 :=
      Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hY0 x) (q - 1)) _
    have hb0 : 0 ≤ b := Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hW0 x) q) _
    have hrec : a ^ q - aq1 ^ q ≤ q * a ^ (q - 2) * b ^ 2 := by
      have ha_pow : a ^ q = ∫ x, (Y x) ^ q ∂P := by
        rw [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (hY0 x) q),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      have haq1_pow : aq1 ^ q = (∫ x, (Y x) ^ (q - 1) ∂P) ^ (q / (q - 1)) := by
        rw [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (hY0 x) (q - 1))]
        congr 1; ring
      have ha_qm2 : a ^ (q - 2) = (∫ x, (Y x) ^ q ∂P) ^ ((q - 2) / q) := by
        rw [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (hY0 x) q)]
        congr 1; ring
      have hb_sq : b ^ 2 = (∫ x, (W x) ^ q ∂P) ^ (2 / q) := by
        rw [← Real.rpow_natCast,
          ← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (hW0 x) q)]
        congr 1; push_cast; ring
      rw [ha_pow, haq1_pow, ha_qm2, hb_sq]; exact hrec_raw
    have hYq : MemLp Y (ENNReal.ofReal q) P := memLp_posPart_sub m hf hfq
    have hprev : aq1 ≤ Real.sqrt (2 * bblmKappa * (q - 1)) * b := by
      rcases le_or_gt q 3 with hq3 | hq3
      · have hY2 : MemLp Y (ENNReal.ofReal 2) P :=
          hYq.mono_exponent (ENNReal.ofReal_le_ofReal hq2.le)
        have hstep1 : aq1 ≤ (∫ x, (Y x) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
          integral_rpow_inv_le_of_le (r := q - 1) (s := 2) (by linarith) (by linarith) hY0 hY2
        have hstep2 := hL2 hq2.le hfq hvq
        have hstep3 : (∫ x, (W x) ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ b :=
          integral_rpow_inv_le_of_le (r := 2) (s := q) (by norm_num) hq2.le hW0 hvq
        have hconst : 1 ≤ Real.sqrt (2 * bblmKappa * (q - 1)) :=
          Real.le_sqrt_of_sq_le (by nlinarith [one_lt_two_mul_bblmKappa])
        calc aq1 ≤ 1 * b := by rw [one_mul]; exact hstep1.trans (hstep2.trans hstep3)
          _ ≤ Real.sqrt (2 * bblmKappa * (q - 1)) * b := mul_le_mul_of_nonneg_right hconst hb0
      · have hih := ih (q := q - 1) (by linarith) (by push_cast at hqle; linarith)
          (hfq.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith)))
          (hvq.mono_exponent (ENNReal.ofReal_le_ofReal (by linarith)))
        exact hih.trans (mul_le_mul_of_nonneg_left
          (integral_rpow_inv_le_of_le (r := q - 1) (s := q) (by linarith) (by linarith) hW0 hvq)
          (Real.sqrt_nonneg _))
    exact bblm_induction_step_algebra hq2 ha0 haq10 hb0 hrec hprev

/-- **The Moment Efron--Stein Inequality on `Measure.pi`** (Boucheron--Bousquet--Lugosi--Massart
2005 / Boucheron--Lugosi--Massart 2013): for `q ≥ 2`, independent coordinate probability measures
`μ`, and a measurable function `f ∈ L^q(Measure.pi μ)` with `√(efronSteinVPlus μ f) ∈ L^q`,
`‖(f - E[f])_+‖_q ≤ √(2 * bblmKappa * q) * ‖√(efronSteinVPlus μ f)‖_q`. -/
theorem moment_efronStein_posPart_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {q : ℝ} (hq : 2 ≤ q) (hf : Measurable f)
    (hfq : MemLp f (ENNReal.ofReal q) (Measure.pi μ))
    (hvq : MemLp (fun x ↦ Real.sqrt (efronSteinVPlus μ f x)) (ENNReal.ofReal q) (Measure.pi μ)) :
    (∫ x, (max (f x - ∫ y, f y ∂Measure.pi μ) 0) ^ q ∂Measure.pi μ) ^ (1 / q) ≤
      Real.sqrt (2 * bblmKappa * q) *
        (∫ x, (Real.sqrt (efronSteinVPlus μ f x)) ^ q ∂Measure.pi μ) ^ (1 / q) :=
  moment_efronStein_posPart_pi_aux μ hf (Nat.ceil (q - 2)) hq
    (by linarith [Nat.le_ceil (q - 2)]) hfq hvq

/-- **The Moment Efron--Stein Inequality for Mutually Independent Random Variables**: given
mutually independent measurable coordinates `X : ∀ i, Ω → α i` on a probability space `(Ω, ν)`,
`q ≥ 2`, and a measurable `f` with `f ∘ X ∈ L^q(ν)` and `√(V_+(X)) ∈ L^q(ν)`,
`‖(f(X) - E[f(X)])_+‖_q ≤ √(2 * bblmKappa * q) * ‖√(V_+(X))‖_q`. -/
theorem iIndepFun.moment_efronStein_posPart {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {X : ∀ i, Ω → α i}
    (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X ν)
    {f : (∀ i, α i) → ℝ} {q : ℝ} (hq : 2 ≤ q) (hf : Measurable f)
    (hfq : MemLp (fun ω ↦ f (fun i ↦ X i ω)) (ENNReal.ofReal q) ν)
    (hvq : MemLp (fun ω ↦ Real.sqrt (efronSteinVPlus (fun i ↦ ν.map (X i)) f (fun i ↦ X i ω)))
      (ENNReal.ofReal q) ν) :
    (∫ ω, (max (f (fun i ↦ X i ω) - ∫ ω', f (fun i ↦ X i ω') ∂ν) 0) ^ q ∂ν) ^ (1 / q) ≤
      Real.sqrt (2 * bblmKappa * q) *
        (∫ ω, (Real.sqrt (efronSteinVPlus (fun i ↦ ν.map (X i)) f (fun i ↦ X i ω))) ^ q ∂ν) ^
          (1 / q) := by
  set μ : ∀ i, Measure (α i) := fun i ↦ ν.map (X i)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
  set Φ : Ω → ∀ i, α i := fun ω i ↦ X i ω
  have hΦ : Measurable Φ := Measurable.of_eval hX
  have hmp : MeasurePreserving Φ ν (Measure.pi μ) :=
    ⟨hΦ, hindep.map_fun_eq_pi_map fun i ↦ (hX i).aemeasurable⟩
  have hfq_pi : MemLp f (ENNReal.ofReal q) (Measure.pi μ) := by
    rw [← hmp.map_eq]
    exact (memLp_map_measure_iff hf.aestronglyMeasurable hΦ.aemeasurable).mpr hfq
  have hW_meas : Measurable (fun x ↦ Real.sqrt (efronSteinVPlus μ f x)) :=
    (measurable_efronSteinVPlus μ hf).sqrt
  have hvq_pi : MemLp (fun x ↦ Real.sqrt (efronSteinVPlus μ f x)) (ENNReal.ofReal q)
      (Measure.pi μ) := by
    rw [← hmp.map_eq]
    exact (memLp_map_measure_iff hW_meas.aestronglyMeasurable hΦ.aemeasurable).mpr hvq
  have hm_eq : ∫ ω', f (Φ ω') ∂ν = ∫ y, f y ∂Measure.pi μ :=
    integral_comp_measurePreserving hmp hf
  have hL_eq : ∫ ω, (max (f (Φ ω) - ∫ ω', f (Φ ω') ∂ν) 0) ^ q ∂ν =
      ∫ x, (max (f x - ∫ y, f y ∂Measure.pi μ) 0) ^ q ∂Measure.pi μ := by
    rw [hm_eq]
    exact integral_comp_measurePreserving hmp
      (((hf.sub measurable_const).max measurable_const).pow_const q)
  have hR_eq : ∫ ω, (Real.sqrt (efronSteinVPlus μ f (Φ ω))) ^ q ∂ν =
      ∫ x, (Real.sqrt (efronSteinVPlus μ f x)) ^ q ∂Measure.pi μ :=
    integral_comp_measurePreserving hmp (hW_meas.pow_const q)
  rw [show (fun ω ↦ f (fun i ↦ X i ω)) = fun ω ↦ f (Φ ω) from rfl, hL_eq, hR_eq]
  exact moment_efronStein_posPart_pi μ hq hf hfq_pi hvq_pi

/-! ### 5. Domain-Authentic `[Nontrivial]` Witness -/

/-- Domain-authentic `[Nontrivial]` witness for `moment_efronStein_posPart_pi` on `Fin 2 → ℝ`
equipped with the product Rademacher law: `f(x) = x 0 + x 1` satisfies all hypotheses for every
`q ≥ 2`, has strictly positive `L^q` positive-deviation norm for every `q ≥ 2`, and attains the
exact values `‖(f - E[f])_+‖_2 = 1` and `‖√V_+‖_2 = √2`. -/
theorem exists_nontrivial_moment_efronStein_witness :
    ∃ f : (Fin 2 → ℝ) → ℝ,
      Measurable f ∧
      (∀ q : ℝ, 2 ≤ q →
        MemLp f (ENNReal.ofReal q)
          (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ∧
        MemLp (fun x ↦ Real.sqrt (efronSteinVPlus
          (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) f x))
          (ENNReal.ofReal q)
          (Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ∧
        0 < (∫ x, (max (f x - ∫ y, f y ∂Measure.pi fun _ : Fin 2 ↦
            TauCeti.Probability.rademacherMeasure) 0) ^ q
          ∂Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ^ (1 / q)) ∧
      (∫ x, (max (f x - ∫ y, f y ∂Measure.pi fun _ : Fin 2 ↦
          TauCeti.Probability.rademacherMeasure) 0) ^ (2 : ℝ)
        ∂Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ^ (1 / 2 : ℝ) = 1 ∧
      (∫ x, (Real.sqrt (efronSteinVPlus
          (fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) f x)) ^ (2 : ℝ)
        ∂Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure) ^ (1 / 2 : ℝ) =
        Real.sqrt 2 := by
  set μ : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  set P : Measure (Fin 2 → ℝ) := Measure.pi μ
  set f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
  have hf_meas : Measurable f := (measurable_pi_apply 0).add (measurable_pi_apply 1)
  have hrad_ae : ∀ᵐ y ∂TauCeti.Probability.rademacherMeasure, y ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
    rw [ae_iff]
    have h1 : TauCeti.Probability.rademacherMeasure {(-1 : ℝ), 1} = 1 := by
      rw [TauCeti.Probability.rademacherMeasure_eq]
      simp only [one_div, add_apply, smul_apply, measurableSet_insert, MeasurableSet.singleton,
        Measure.dirac_apply', mem_insert_iff, mem_singleton_iff, true_or, indicator_of_mem,
        Pi.one_apply, ENNReal.smul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        ENNReal.coe_inv, ENNReal.coe_ofNat, or_true]
      exact ENNReal.inv_two_add_inv_two
    change TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ)ᶜ = 0
    rw [prob_compl_eq_one_sub (by measurability), h1, tsub_self]
  have hint_P : ∀ (g : (Fin 2 → ℝ) → ℝ), Measurable g →
      ∫ x, g x ∂P = (1 / 4 : ℝ) * (g ![(-1 : ℝ), -1] + g ![(-1 : ℝ), 1] +
        g ![(1 : ℝ), -1] + g ![(1 : ℝ), 1]) := fun g hg ↦ by
    let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
    have hmp : MeasurePreserving e P
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
      have hcomp := ((MeasurePreserving.id _).prod
        (measurePreserving_piUnique (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure))).comp
          (measurePreserving_piFinSuccAbove μ 0)
      convert hcomp using 1; ext x <;> rfl
    have hinv : ∀ p : ℝ × ℝ, e.symm p = ![p.1, p.2] := fun p ↦ by
      ext i; fin_cases i <;> simp [e, MeasurableEquiv.finTwoArrow]
    have hgm : Integrable (fun p : ℝ × ℝ ↦ g (e.symm p))
        (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
      have hfin_supp : ∀ᵐ p ∂(TauCeti.Probability.rademacherMeasure.prod
          TauCeti.Probability.rademacherMeasure),
          p ∈ ({(-1 : ℝ), 1} : Set ℝ) ×ˢ ({(-1 : ℝ), 1} : Set ℝ) := by
        rw [Measure.ae_prod_mem_iff_ae_ae_mem (by measurability)]
        filter_upwards [hrad_ae] with a ha; filter_upwards [hrad_ae] with b hb; exact ⟨ha, hb⟩
      set C := max (max |g ![(-1 : ℝ), -1]| |g ![(-1 : ℝ), 1]|)
        (max |g ![(1 : ℝ), -1]| |g ![(1 : ℝ), 1]|)
      refine Integrable.of_bound (hg.comp e.symm.measurable).aestronglyMeasurable C ?_
      filter_upwards [hfin_supp] with ⟨a, b⟩ ⟨hp1, hp2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2
      rw [hinv, Real.norm_eq_abs]
      rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> simp only [C]
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
      · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_right (le_max_right _ _)
    rw [← (hmp.symm e).integral_comp' g, integral_prod _ hgm]
    simp_rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul, hinv]; ring
  have hmean : ∫ y, f y ∂P = 0 := by rw [hint_P f hf_meas]; simp [f]
  have hV_eval : ∀ x : Fin 2 → ℝ, efronSteinVPlus μ f x =
      ((1 / 2 : ℝ) * (max (x 0 + 1) 0) ^ 2 + (1 / 2 : ℝ) * (max (x 0 - 1) 0) ^ 2) +
      ((1 / 2 : ℝ) * (max (x 1 + 1) 0) ^ 2 + (1 / 2 : ℝ) * (max (x 1 - 1) 0) ^ 2) := fun x ↦ by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [efronSteinVPlus_apply, Fin.sum_univ_two]
    simp only [μ, TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul, f,
      Function.update_self, Function.update_of_ne h10, Function.update_of_ne h10.symm]
    ring_nf
  have hae_P : ∀ᵐ x ∂P, x ∈ ({![(-1 : ℝ), -1], ![(-1 : ℝ), 1], ![(1 : ℝ), -1], ![(1 : ℝ), 1]} :
      Set (Fin 2 → ℝ)) := by
    have hcoord : ∀ i : Fin 2, ∀ᵐ x ∂P, x i = -1 ∨ x i = 1 := fun i ↦
      (measurePreserving_eval μ i).quasiMeasurePreserving.ae (p := fun y ↦ y = -1 ∨ y = 1)
        (hrad_ae.mono fun y hy ↦ by
          simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy)
    filter_upwards [hcoord 0, hcoord 1] with x hx0 hx1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  refine ⟨f, hf_meas, fun q hq ↦ ⟨MemLp.of_bound hf_meas.aestronglyMeasurable 2 ?_,
      MemLp.of_bound (measurable_efronSteinVPlus μ hf_meas).sqrt.aestronglyMeasurable 2 ?_, ?_⟩,
      ?_, ?_⟩
  · filter_upwards [hae_P] with x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [Real.norm_eq_abs]; rcases hx with rfl | rfl | rfl | rfl <;> norm_num [f]
  · filter_upwards [hae_P] with x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), hV_eval]
    rcases hx with rfl | rfl | rfl | rfl <;> exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · rw [hmean, hint_P (fun x ↦ (max (f x - 0) 0) ^ q)
      (((hf_meas.sub measurable_const).max measurable_const).pow_const q)]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [show (1 / 4 : ℝ) * (max (-1 + -1 : ℝ) 0 ^ q + max (-1 + 1 : ℝ) 0 ^ q +
        max (1 + -1 : ℝ) 0 ^ q + max (1 + 1 : ℝ) 0 ^ q) = (1 / 4 : ℝ) * (2 : ℝ) ^ q by
      norm_num [Real.zero_rpow (by linarith : q ≠ 0)]]
    exact Real.rpow_pos_of_pos (by positivity) _
  · rw [hmean, hint_P (fun x ↦ (max (f x - 0) 0) ^ (2 : ℝ))
      (((hf_meas.sub measurable_const).max measurable_const).pow_const 2)]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, Real.rpow_two]
    norm_num
  · rw [hint_P (fun x ↦ (Real.sqrt (efronSteinVPlus μ f x)) ^ (2 : ℝ))
      ((measurable_efronSteinVPlus μ hf_meas).sqrt.pow_const 2)]
    simp_rw [Real.rpow_two, Real.sq_sqrt (efronSteinVPlus_nonneg μ f _), hV_eval]
    rw [show (1 / 4 : ℝ) * _ = 2 by norm_num, Real.sqrt_eq_rpow]

end MomentEfronStein

end ProbabilityTheory
