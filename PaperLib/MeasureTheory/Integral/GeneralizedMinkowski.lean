/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Generalized (Reverse) Minkowski Inequality for Negative Exponents

This module develops the generalized (reverse) Minkowski inequality for negative exponents
$p = -\gamma < 0$ ($\gamma > 0$), together with its convexity foundation, real-valued and
finite-sum corollaries, proportionality equality identity, and concrete examples:

1. **Negative-power convexity**: `PaperLib.MeasureTheory.convexOn_rpow_neg` proves convexity of
   $t \mapsto t^{-\gamma}$ on $(0, \infty)$ for $\gamma > 0$ directly from `convexOn_rpow`
   at exponent $\gamma + 1 \ge 1$, and `PaperLib.MeasureTheory.rpow_neg_add_div_le` extends the
   normalized two-point inequality
   $$
     \left(\frac{x + y}{A + B}\right)^{-\gamma}
     \le \frac{A}{A + B} \left(\frac{x}{A}\right)^{-\gamma}
       + \frac{B}{A + B} \left(\frac{y}{B}\right)^{-\gamma}
   $$
   to all $x, y \in \mathbb{R}_{\ge 0}^\infty$ and finite positive $A, B \in (0, \infty)$.
2. **Lebesgue reverse Minkowski inequality**: `PaperLib.MeasureTheory.lintegral_rpow_neg_add_ge`
   establishes
   $$
     \left(\int_\Omega f^{-\gamma}\,d\mu\right)^{-1/\gamma}
     + \left(\int_\Omega g^{-\gamma}\,d\mu\right)^{-1/\gamma}
     \le \left(\int_\Omega (f + g)^{-\gamma}\,d\mu\right)^{-1/\gamma}
   $$
   for all a.e. measurable $f, g : \Omega \to \mathbb{R}_{\ge 0}^\infty$ on an arbitrary measurable
   space $(\Omega, \mu)$ without extra integrability hypotheses, covering all boundary cases
   $A \in \{0, \infty\}$ and $B \in \{0, \infty\}$, alongside the proportionality equality identity
   `PaperLib.MeasureTheory.lintegral_rpow_neg_add_eq_smul`.
3. **Real-valued and discrete finite-sum corollaries**:
   `PaperLib.MeasureTheory.lintegral_ofReal_rpow_neg_add_ge`,
   `PaperLib.MeasureTheory.rpow_neg_inv_lintegral_ofReal_add_ge`,
   `PaperLib.MeasureTheory.integral_rpow_neg_add_ge`,
   `PaperLib.Finset.sum_rpow_neg_add_ge`, and `PaperLib.Finset.sum_rpow_neg_add_ge_of_pos`.
4. **Concrete examples**: exact proportionality equality, strict inequality, and zero-boundary
   examples on `Fin 2` with counting measure.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.MeasureTheory.convexOn_rpow_neg`, `PaperLib.MeasureTheory.rpow_neg_add_div_le`:
  real and extended-real negative-power convexity inequalities.
- `PaperLib.MeasureTheory.lintegral_rpow_neg_add_ge`,
  `PaperLib.MeasureTheory.lintegral_rpow_neg_add_eq_const_mul`,
  `PaperLib.MeasureTheory.lintegral_rpow_neg_add_eq_smul`:
  Lebesgue reverse Minkowski inequality in `ℝ≥0∞` and proportionality equality.
- `PaperLib.MeasureTheory.lintegral_ofReal_rpow_neg_add_ge`,
  `PaperLib.MeasureTheory.rpow_neg_inv_lintegral_ofReal_add_ge`,
  `PaperLib.MeasureTheory.integral_rpow_neg_add_ge`:
  corollaries for positive real-valued measurable functions.
- `PaperLib.Finset.sum_rpow_neg_add_ge`, `PaperLib.Finset.sum_rpow_neg_add_ge_of_pos`:
  discrete finite-sum reverse Minkowski inequalities in `ℝ≥0∞` and `ℝ`.

## References

- G. H. Hardy, J. E. Littlewood, and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
  Press, Cambridge, 1988, Theorem 198, ISBN 0-521-35880-9.
- A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, New York, 2010, doi:10.1007/978-0-387-68276-1.
* Qingyin Ma, Xinxin Zhang, *Optimal Savings under Transition Uncertainty and Learning
  Dynamics*, arXiv:2603.08663 (2026) (source licensed under CC BY 4.0).

## Tags

generalized Minkowski inequality, reverse Minkowski inequality, negative exponent,
Lebesgue integral, Bochner integral
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace PaperLib

namespace MeasureTheory

/-! ### Part 1: Convexity of negative powers on `(0, ∞)` and `ℝ≥0∞` -/

section NegativePowerConvexity

private lemma inv_rpow_add_one {t : ℝ} (ht : 0 < t) (γ : ℝ) :
    (t⁻¹) ^ (γ + 1) = t⁻¹ * t ^ (-γ) := by
  rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_add, Real.rpow_add ht, Real.rpow_neg_one,
    mul_comm]

/-- For `0 < γ`, the negative power function `t ↦ t ^ (-γ)` is convex on `(0, ∞)`. -/
theorem convexOn_rpow_neg {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ (Set.Ioi 0) fun t : ℝ ↦ t ^ (-γ) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [mem_Ioi] at hx hy
  simp only [smul_eq_mul]
  set S : ℝ := a * x + b * y
  have hS : 0 < S := by
    rcases lt_or_eq_of_le ha with ha' | rfl
    · positivity
    · have hb1 : b = 1 := by simpa using hab
      simp [S, hb1, hy]
  have hconv := (convexOn_rpow (by linarith : (1 : ℝ) ≤ γ + 1)).2
    (inv_pos.2 hx).le (inv_pos.2 hy).le (div_nonneg (mul_nonneg ha hx.le) hS.le)
    (div_nonneg (mul_nonneg hb hy.le) hS.le) (by rw [← add_div, div_self hS.ne'])
  simp only [smul_eq_mul] at hconv
  have harg : (a * x / S) * x⁻¹ + (b * y / S) * y⁻¹ = S⁻¹ := by
    field_simp [hS.ne', hx.ne', hy.ne']
    rw [hab]
  rw [harg, inv_rpow_add_one hS γ, inv_rpow_add_one hx γ, inv_rpow_add_one hy γ] at hconv
  have hrhs : (a * x / S) * (x⁻¹ * x ^ (-γ)) + (b * y / S) * (y⁻¹ * y ^ (-γ)) =
      S⁻¹ * (a * x ^ (-γ) + b * y ^ (-γ)) := by
    field_simp [hS.ne', hx.ne', hy.ne']
  rw [hrhs] at hconv
  exact (mul_le_mul_iff_right₀ (inv_pos.2 hS)).1 hconv

/-- **Pointwise negative-power convexity lemma on `ℝ≥0∞`.** For `0 < γ`, `0 < A`, `A < ⊤`,
`0 < B`, `B < ⊤`, and any `x y : ℝ≥0∞`,
`((x + y) / (A + B)) ^ (-γ) ≤ (A / (A + B)) * (x / A) ^ (-γ) + (B / (A + B)) * (y / B) ^ (-γ)`. -/
theorem rpow_neg_add_div_le {γ : ℝ} (hγ : 0 < γ) {A B : ℝ≥0∞}
    (hA0 : 0 < A) (hAtop : A < ⊤) (hB0 : 0 < B) (hBtop : B < ⊤) (x y : ℝ≥0∞) :
    ((x + y) / (A + B)) ^ (-γ) ≤
      (A / (A + B)) * (x / A) ^ (-γ) + (B / (A + B)) * (y / B) ^ (-γ) := by
  have hnegγ : -γ < 0 := neg_neg_of_pos hγ
  have hABtop : A + B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hAtop.ne, hBtop.ne⟩
  have hAw : A / (A + B) ≠ 0 := ENNReal.div_ne_zero.2 ⟨hA0.ne', hABtop⟩
  have hBw : B / (A + B) ≠ 0 := ENNReal.div_ne_zero.2 ⟨hB0.ne', hABtop⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [ENNReal.zero_div, ENNReal.zero_rpow_of_neg hnegγ, ENNReal.mul_top hAw]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [ENNReal.zero_div, ENNReal.zero_rpow_of_neg hnegγ, ENNReal.mul_top hBw]
  rcases eq_or_ne x ⊤ with rfl | hxtop
  · simp [ENNReal.top_div, hABtop, ENNReal.top_rpow_of_neg hnegγ]
  rcases eq_or_ne y ⊤ with rfl | hytop
  · simp [ENNReal.top_div, hABtop, ENNReal.top_rpow_of_neg hnegγ]
  lift A to NNReal using hAtop.ne
  lift B to NNReal using hBtop.ne
  lift x to NNReal using hxtop
  lift y to NNReal using hytop
  have ha0 : A ≠ 0 := mod_cast hA0.ne'
  have hb0 : B ≠ 0 := mod_cast hB0.ne'
  have hx0' : x ≠ 0 := mod_cast hx0
  have hy0' : y ≠ 0 := mod_cast hy0
  have hab0 : A + B ≠ 0 := add_ne_zero.2 (Or.inl ha0)
  have hxy0 : x + y ≠ 0 := add_ne_zero.2 (Or.inl hx0')
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_div hab0, ← ENNReal.coe_div hab0,
    ← ENNReal.coe_div hab0, ← ENNReal.coe_div ha0, ← ENNReal.coe_div hb0,
    ← ENNReal.coe_rpow_of_ne_zero (div_ne_zero hxy0 hab0) (-γ),
    ← ENNReal.coe_rpow_of_ne_zero (div_ne_zero hx0' ha0) (-γ),
    ← ENNReal.coe_rpow_of_ne_zero (div_ne_zero hy0' hb0) (-γ),
    ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  have hAr : (0 : ℝ) < A := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha0)
  have hBr : (0 : ℝ) < B := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hb0)
  have hxr : (0 : ℝ) < x := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hx0')
  have hyr : (0 : ℝ) < y := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hy0')
  have hABr : (0 : ℝ) < (A : ℝ) + B := add_pos hAr hBr
  have hconv := (convexOn_rpow_neg hγ).2 (div_pos hxr hAr) (div_pos hyr hBr)
    (div_nonneg hAr.le hABr.le) (div_nonneg hBr.le hABr.le)
    (by rw [← add_div, div_self hABr.ne'])
  simp only [smul_eq_mul] at hconv
  have hcomb : ((A : ℝ) / ((A : ℝ) + B)) * ((x : ℝ) / A) +
      ((B : ℝ) / ((A : ℝ) + B)) * ((y : ℝ) / B) = ((x : ℝ) + y) / ((A : ℝ) + B) := by
    field_simp [hAr.ne', hBr.ne', hABr.ne']
  rwa [hcomb] at hconv

end NegativePowerConvexity

/-! ### Part 2: Lebesgue reverse Minkowski inequality in `ℝ≥0∞` -/

section ENNRealGeneralizedMinkowski

private lemma ennreal_rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {r : ℝ} (hab : a ≤ b) (hr : r ≤ 0) :
    b ^ r ≤ a ^ r := by
  have hb : b ^ r = (b ^ (-r))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
  have ha : a ^ r = (a ^ (-r))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
  rw [hb, ha]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hab (neg_nonneg.2 hr))

private lemma ennreal_div_rpow_neg {γ : ℝ} (x : ℝ≥0∞) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    (x / c) ^ (-γ) = c ^ γ * x ^ (-γ) := by
  rw [div_eq_mul_inv, ENNReal.mul_rpow_eq_ite]
  simp [hc0, hctop, ENNReal.inv_rpow, ENNReal.rpow_neg, mul_comm]

private lemma lintegral_rpow_neg_eq_zero_of_rpow_inv_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {γ : ℝ} (hγ : 0 < γ) {f : Ω → ℝ≥0∞}
    (htop : (∫⁻ ω, f ω ^ (-γ) ∂μ) ^ (-1 / γ) = ⊤) :
    ∫⁻ ω, f ω ^ (-γ) ∂μ = 0 := by
  have h1 := congrArg (· ^ (-γ)) htop
  rw [← ENNReal.rpow_mul, neg_div, neg_mul_neg, one_div_mul_cancel hγ.ne', ENNReal.rpow_one,
    ENNReal.top_rpow_of_neg (neg_neg_of_pos hγ)] at h1
  exact h1

private lemma ennreal_rpow_neg_inv_mul_self {γ : ℝ} (hγ : γ ≠ 0) {x y : ℝ≥0∞}
    (hx : x = y ^ (-1 / γ)) (hx0 : x ≠ 0) (hxtop : x ≠ ⊤) :
    x ^ γ * y = 1 := by
  have hy : y = x ^ (-γ) := by
    rw [hx, ← ENNReal.rpow_mul, neg_div, neg_mul_neg, one_div_mul_cancel hγ, ENNReal.rpow_one]
  rw [hy, ← ENNReal.rpow_add _ _ hx0 hxtop, add_neg_cancel, ENNReal.rpow_zero]

/-- **Generalized (reverse) Minkowski inequality for Lebesgue integrals (`ℝ≥0∞` form).**
For any measurable space `(Ω, μ)`, `0 < γ`, and `AEMeasurable` functions `f g : Ω → ℝ≥0∞`,
`(∫⁻ ω, f ω ^ (-γ) ∂μ) ^ (-1 / γ) + (∫⁻ ω, g ω ^ (-γ) ∂μ) ^ (-1 / γ) ≤`
`(∫⁻ ω, (f ω + g ω) ^ (-γ) ∂μ) ^ (-1 / γ)`,
with no extra integrability or finiteness hypotheses. -/
theorem lintegral_rpow_neg_add_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {γ : ℝ} (hγ : 0 < γ) {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ ω, f ω ^ (-γ) ∂μ) ^ (-1 / γ) + (∫⁻ ω, g ω ^ (-γ) ∂μ) ^ (-1 / γ) ≤
      (∫⁻ ω, (f ω + g ω) ^ (-γ) ∂μ) ^ (-1 / γ) := by
  set I_f : ℝ≥0∞ := ∫⁻ ω, f ω ^ (-γ) ∂μ
  set I_g : ℝ≥0∞ := ∫⁻ ω, g ω ^ (-γ) ∂μ
  set I_fg : ℝ≥0∞ := ∫⁻ ω, (f ω + g ω) ^ (-γ) ∂μ
  set A : ℝ≥0∞ := I_f ^ (-1 / γ)
  set B : ℝ≥0∞ := I_g ^ (-1 / γ)
  have hnegγ : -γ < 0 := neg_neg_of_pos hγ
  have hinv_neg : -1 / γ < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hγ
  -- Step 1: Monotonicity bounds and boundary regimes A, B ∈ {0, ⊤}.
  have hfg_le_f : I_fg ≤ I_f :=
    lintegral_mono fun ω ↦ ennreal_rpow_le_rpow_of_nonpos le_self_add hnegγ.le
  have hfg_le_g : I_fg ≤ I_g :=
    lintegral_mono fun ω ↦ ennreal_rpow_le_rpow_of_nonpos le_add_self hnegγ.le
  have hA_le : A ≤ I_fg ^ (-1 / γ) := ennreal_rpow_le_rpow_of_nonpos hfg_le_f hinv_neg.le
  have hB_le : B ≤ I_fg ^ (-1 / γ) := ennreal_rpow_le_rpow_of_nonpos hfg_le_g hinv_neg.le
  rcases eq_or_ne A 0 with hA0 | hA0
  · simpa [hA0] using hB_le
  rcases eq_or_ne B 0 with hB0 | hB0
  · simpa [hB0] using hA_le
  rcases eq_or_ne A ⊤ with hAtop | hAtop
  · have hIf0 : I_f = 0 := lintegral_rpow_neg_eq_zero_of_rpow_inv_eq_top hγ hAtop
    have hIfg0 : I_fg = 0 := le_antisymm (hfg_le_f.trans_eq hIf0) zero_le
    simp [hIfg0, hinv_neg]
  rcases eq_or_ne B ⊤ with hBtop | hBtop
  · have hIg0 : I_g = 0 := lintegral_rpow_neg_eq_zero_of_rpow_inv_eq_top hγ hBtop
    have hIfg0 : I_fg = 0 := le_antisymm (hfg_le_g.trans_eq hIg0) zero_le
    simp [hIfg0, hinv_neg]
  -- Step 2: Pointwise convexity normalization for finite positive A and B.
  have hA_pos : 0 < A := pos_iff_ne_zero.2 hA0
  have hB_pos : 0 < B := pos_iff_ne_zero.2 hB0
  have hAB0 : A + B ≠ 0 := add_ne_zero.2 (Or.inl hA0)
  have hABtop : A + B ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hAtop, hBtop⟩
  have hpt : ∀ ω, (A + B) ^ γ * (f ω + g ω) ^ (-γ) ≤
      (A / (A + B)) * (A ^ γ * f ω ^ (-γ)) + (B / (A + B)) * (B ^ γ * g ω ^ (-γ)) := fun ω ↦ by
    simpa only [ennreal_div_rpow_neg (f ω + g ω) hAB0 hABtop,
      ennreal_div_rpow_neg (f ω) hA0 hAtop, ennreal_div_rpow_neg (g ω) hB0 hBtop] using
      rpow_neg_add_div_le hγ hA_pos hAtop.lt_top hB_pos hBtop.lt_top (f ω) (g ω)
  -- Step 3: Integrate the pointwise bound and invert the outer power.
  have hint_mono : ∫⁻ ω, (A + B) ^ γ * (f ω + g ω) ^ (-γ) ∂μ ≤
      ∫⁻ ω, (A / (A + B)) * (A ^ γ * f ω ^ (-γ)) +
        (B / (A + B)) * (B ^ γ * g ω ^ (-γ)) ∂μ :=
    lintegral_mono hpt
  have hL : ∫⁻ ω, (A + B) ^ γ * (f ω + g ω) ^ (-γ) ∂μ = (A + B) ^ γ * I_fg :=
    lintegral_const_mul'' _ ((hf.add hg).pow_const (-γ))
  have hm1 : AEMeasurable (fun ω ↦ (A / (A + B)) * (A ^ γ * f ω ^ (-γ))) μ :=
    ((hf.pow_const (-γ)).const_mul _).const_mul _
  have hR : ∫⁻ ω, (A / (A + B)) * (A ^ γ * f ω ^ (-γ)) +
      (B / (A + B)) * (B ^ γ * g ω ^ (-γ)) ∂μ =
      (A / (A + B)) * (A ^ γ * I_f) + (B / (A + B)) * (B ^ γ * I_g) := by
    rw [lintegral_add_left' hm1,
      lintegral_const_mul'' _ ((hf.pow_const (-γ)).const_mul _),
      lintegral_const_mul'' _ (hf.pow_const (-γ)),
      lintegral_const_mul'' _ ((hg.pow_const (-γ)).const_mul _),
      lintegral_const_mul'' _ (hg.pow_const (-γ))]
  have hA_cancel : A ^ γ * I_f = 1 := ennreal_rpow_neg_inv_mul_self hγ.ne' rfl hA0 hAtop
  have hB_cancel : B ^ γ * I_g = 1 := ennreal_rpow_neg_inv_mul_self hγ.ne' rfl hB0 hBtop
  have hmul_le_one : (A + B) ^ γ * I_fg ≤ 1 := by
    calc (A + B) ^ γ * I_fg
        = ∫⁻ ω, (A + B) ^ γ * (f ω + g ω) ^ (-γ) ∂μ := hL.symm
      _ ≤ ∫⁻ ω, (A / (A + B)) * (A ^ γ * f ω ^ (-γ)) +
            (B / (A + B)) * (B ^ γ * g ω ^ (-γ)) ∂μ := hint_mono
      _ = (A / (A + B)) * (A ^ γ * I_f) + (B / (A + B)) * (B ^ γ * I_g) := hR
      _ = A / (A + B) + B / (A + B) := by rw [hA_cancel, hB_cancel, mul_one, mul_one]
      _ = 1 := by rw [← ENNReal.add_div, ENNReal.div_self hAB0 hABtop]
  have hAB_cancel : (A + B) ^ (-γ) * (A + B) ^ γ = 1 := by
    rw [← ENNReal.rpow_add _ _ hAB0 hABtop, neg_add_cancel, ENNReal.rpow_zero]
  have hIfg_le : I_fg ≤ (A + B) ^ (-γ) := by
    calc I_fg = ((A + B) ^ (-γ) * (A + B) ^ γ) * I_fg := by rw [hAB_cancel, one_mul]
      _ = (A + B) ^ (-γ) * ((A + B) ^ γ * I_fg) := by rw [mul_assoc]
      _ ≤ (A + B) ^ (-γ) * 1 := mul_le_mul_right hmul_le_one _
      _ = (A + B) ^ (-γ) := mul_one _
  rw [neg_div, one_div, ← inv_neg, ENNReal.le_rpow_inv_iff_of_neg hnegγ]
  exact hIfg_le

private lemma lintegral_rpow_neg_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {γ : ℝ} (hγ : 0 < γ) {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c < ⊤) (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, (c * f ω) ^ (-γ) ∂μ) ^ (-1 / γ) = c * (∫⁻ ω, f ω ^ (-γ) ∂μ) ^ (-1 / γ) := by
  have hc_pow_0 : c ^ (-γ) ≠ 0 := (ENNReal.rpow_pos hc0 hctop.ne).ne'
  have hc_pow_top : c ^ (-γ) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hc0.ne' hctop.ne
  have hpt : (fun ω ↦ (c * f ω) ^ (-γ)) = fun ω ↦ c ^ (-γ) * f ω ^ (-γ) := by
    ext ω
    simp [hc0.ne', hctop.ne, ENNReal.mul_rpow_eq_ite]
  rw [hpt, lintegral_const_mul' _ _ hc_pow_top, ENNReal.mul_rpow_eq_ite]
  simp only [hc_pow_0, hc_pow_top, false_and, or_self, ↓reduceIte, ← ENNReal.rpow_mul]
  have hexp : -γ * (-1 / γ) = 1 := by field_simp [hγ.ne']
  rw [hexp, ENNReal.rpow_one]

/-- **Proportionality equality for `lintegral_rpow_neg_add_ge`** (constant-multiple form):
for `0 < γ`, `0 < c < ⊤`, and any `f : Ω → ℝ≥0∞`, equality holds when `g = fun ω ↦ c * f ω`. -/
theorem lintegral_rpow_neg_add_eq_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {γ : ℝ} (hγ : 0 < γ) {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c < ⊤) (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, f ω ^ (-γ) ∂μ) ^ (-1 / γ) + (∫⁻ ω, (c * f ω) ^ (-γ) ∂μ) ^ (-1 / γ) =
      (∫⁻ ω, (f ω + c * f ω) ^ (-γ) ∂μ) ^ (-1 / γ) := by
  have h1c0 : 0 < 1 + c := pos_iff_ne_zero.2 (add_ne_zero.2 (Or.inl one_ne_zero))
  have h1ctop : 1 + c < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hctop⟩
  have hsum : (fun ω ↦ (f ω + c * f ω) ^ (-γ)) = fun ω ↦ ((1 + c) * f ω) ^ (-γ) := by
    ext ω
    rw [add_mul, one_mul]
  rw [hsum, lintegral_rpow_neg_const_mul hγ hc0 hctop f,
    lintegral_rpow_neg_const_mul hγ h1c0 h1ctop f, add_mul, one_mul]

/-- **Proportionality equality for `lintegral_rpow_neg_add_ge`** (scalar-multiple form `c • f`):
for `0 < γ`, `0 < c < ⊤`, and any `f : Ω → ℝ≥0∞`, equality holds for `f` and `c • f`. -/
theorem lintegral_rpow_neg_add_eq_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {γ : ℝ} (hγ : 0 < γ) {c : ℝ≥0∞} (hc0 : 0 < c) (hctop : c < ⊤) (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, f ω ^ (-γ) ∂μ) ^ (-1 / γ) + (∫⁻ ω, (c • f) ω ^ (-γ) ∂μ) ^ (-1 / γ) =
      (∫⁻ ω, (f + c • f) ω ^ (-γ) ∂μ) ^ (-1 / γ) :=
  lintegral_rpow_neg_add_eq_const_mul hγ hc0 hctop f

end ENNRealGeneralizedMinkowski

/-! ### Part 3: Real-valued integral and discrete finite-sum corollaries -/

section RealAndFinsetCorollaries

/-- **Generalized (reverse) Minkowski inequality for positive real-valued measurable functions**
in `ℝ≥0∞`: if `0 < γ`, `f` and `g` are `AEMeasurable` with `0 < f ω` and `0 < g ω` a.e., then
`(∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ) ^ (-1 / γ) +`
`(∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ) ^ (-1 / γ) ≤`
`(∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ) ^ (-1 / γ)`. -/
theorem lintegral_ofReal_rpow_neg_add_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {γ : ℝ} (hγ : 0 < γ) {f g : Ω → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) (hg_pos : ∀ᵐ ω ∂μ, 0 < g ω) :
    (∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ) ^ (-1 / γ) +
      (∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ) ^ (-1 / γ) ≤
      (∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ) ^ (-1 / γ) := by
  have hf_ae : (fun ω ↦ ENNReal.ofReal (f ω ^ (-γ))) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (f ω) ^ (-γ) :=
    hf_pos.mono fun ω hω ↦ (ENNReal.ofReal_rpow_of_pos hω).symm
  have hg_ae : (fun ω ↦ ENNReal.ofReal (g ω ^ (-γ))) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (g ω) ^ (-γ) :=
    hg_pos.mono fun ω hω ↦ (ENNReal.ofReal_rpow_of_pos hω).symm
  have hfg_ae : (fun ω ↦ ENNReal.ofReal ((f ω + g ω) ^ (-γ))) =ᵐ[μ]
      fun ω ↦ (ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) ^ (-γ) := by
    filter_upwards [hf_pos, hg_pos] with ω hωf hωg
    rw [← ENNReal.ofReal_add hωf.le hωg.le, ENNReal.ofReal_rpow_of_pos (add_pos hωf hωg)]
  rw [lintegral_congr_ae hf_ae, lintegral_congr_ae hg_ae, lintegral_congr_ae hfg_ae]
  exact lintegral_rpow_neg_add_ge hγ hf.ennreal_ofReal hg.ennreal_ofReal

private lemma lintegral_ofReal_rpow_neg_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ : μ ≠ 0) {γ : ℝ} {h : Ω → ℝ} (hh : AEMeasurable h μ) (hh_pos : ∀ᵐ ω ∂μ, 0 < h ω) :
    0 < ∫⁻ ω, ENNReal.ofReal (h ω ^ (-γ)) ∂μ := by
  rw [pos_iff_ne_zero]
  intro h0
  have hae := (lintegral_eq_zero_iff' ((hh.pow_const (-γ)).ennreal_ofReal)).1 h0
  have hfalse : ∀ᵐ _ω ∂μ, False := by
    filter_upwards [hae, hh_pos] with ω hω hω_pos
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hω_pos (-γ))).ne' hω
  exact hμ (Measure.measure_univ_eq_zero.1 (by simpa [ae_iff] using hfalse))

private lemma lintegral_ofReal_add_rpow_neg_pos_and_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {γ : ℝ} (hγ : 0 < γ) {f g : Ω → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) (hg_pos : ∀ᵐ ω ∂μ, 0 < g ω)
    (hf_int_pos : 0 < ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ)
    (hf_int_lt : ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ < ⊤) :
    0 < ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ ∧
      ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ < ⊤ := by
  have hμ : μ ≠ 0 := by
    rintro rfl
    simp at hf_int_pos
  have hle : ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hf_pos, hg_pos] with ω hωf hωg
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos hωf (le_add_of_nonneg_right hωg.le) (neg_nonpos.2 hγ.le))
  have hlt : ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ < ⊤ := lt_of_le_of_lt hle hf_int_lt
  have hfg_pos : ∀ᵐ ω ∂μ, 0 < f ω + g ω := by
    filter_upwards [hf_pos, hg_pos] with ω hωf hωg
    exact add_pos hωf hωg
  exact ⟨lintegral_ofReal_rpow_neg_pos hμ (hf.add hg) hfg_pos, hlt⟩

/-- **Real-valued generalized (reverse) Minkowski inequality** for positive finite-integral
measurable functions: under `0 < γ`, a.e. positivity `0 < f`, `0 < g`, and positive finite
`ℝ≥0∞` integrals of `f ^ (-γ)` and `g ^ (-γ)`,
`(∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ).toReal ^ (-1 / γ) +`
`(∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ).toReal ^ (-1 / γ) ≤`
`(∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ).toReal ^ (-1 / γ)`. -/
theorem rpow_neg_inv_lintegral_ofReal_add_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {γ : ℝ} (hγ : 0 < γ) {f g : Ω → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) (hg_pos : ∀ᵐ ω ∂μ, 0 < g ω)
    (hf_int_pos : 0 < ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ)
    (hf_int_lt : ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ < ⊤)
    (hg_int_pos : 0 < ∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ)
    (hg_int_lt : ∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ < ⊤) :
    (∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ).toReal ^ (-1 / γ) +
      (∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ).toReal ^ (-1 / γ) ≤
      (∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ).toReal ^ (-1 / γ) := by
  obtain ⟨hfg_int_pos, hfg_int_lt⟩ :=
    lintegral_ofReal_add_rpow_neg_pos_and_lt_top hγ hf hg hf_pos hg_pos hf_int_pos hf_int_lt
  set I_f : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ
  set I_g : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ
  set I_fg : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ
  have hAf_top : I_f ^ (-1 / γ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hf_int_pos.ne' hf_int_lt.ne
  have hBg_top : I_g ^ (-1 / γ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hg_int_pos.ne' hg_int_lt.ne
  have hCfg_top : I_fg ^ (-1 / γ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero hfg_int_pos.ne' hfg_int_lt.ne
  rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ENNReal.toReal_rpow,
    ← ENNReal.toReal_add hAf_top hBg_top,
    ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hAf_top, hBg_top⟩) hCfg_top]
  exact lintegral_ofReal_rpow_neg_add_ge hγ hf hg hf_pos hg_pos

/-- **Bochner integral generalized (reverse) Minkowski inequality** for positive `L^{-γ}`-integrable
functions on a nonzero measure space: `ω ↦ (f ω + g ω) ^ (-γ)` is automatically `μ`-integrable
and `(∫ ω, f ω ^ (-γ) ∂μ) ^ (-1 / γ) + (∫ ω, g ω ^ (-γ) ∂μ) ^ (-1 / γ) ≤`
`(∫ ω, (f ω + g ω) ^ (-γ) ∂μ) ^ (-1 / γ)`. -/
theorem integral_rpow_neg_add_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hμ : μ ≠ 0)
    {γ : ℝ} (hγ : 0 < γ) {f g : Ω → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_pos : ∀ᵐ ω ∂μ, 0 < f ω) (hg_pos : ∀ᵐ ω ∂μ, 0 < g ω)
    (hf_int : Integrable (fun ω ↦ f ω ^ (-γ)) μ) (hg_int : Integrable (fun ω ↦ g ω ^ (-γ)) μ) :
    Integrable (fun ω ↦ (f ω + g ω) ^ (-γ)) μ ∧
      (∫ ω, f ω ^ (-γ) ∂μ) ^ (-1 / γ) + (∫ ω, g ω ^ (-γ) ∂μ) ^ (-1 / γ) ≤
        (∫ ω, (f ω + g ω) ^ (-γ) ∂μ) ^ (-1 / γ) := by
  have hfg_int : Integrable (fun ω ↦ (f ω + g ω) ^ (-γ)) μ := by
    refine hf_int.mono' ((hf.add hg).pow_const (-γ)).aestronglyMeasurable ?_
    filter_upwards [hf_pos, hg_pos] with ω hωf hωg
    have hpos : 0 < (f ω + g ω) ^ (-γ) := Real.rpow_pos_of_pos (add_pos hωf hωg) (-γ)
    rw [Real.norm_of_nonneg hpos.le]
    exact Real.rpow_le_rpow_of_nonpos hωf (le_add_of_nonneg_right hωg.le) (neg_nonpos.2 hγ.le)
  have hf_nn : 0 ≤ᵐ[μ] fun ω ↦ f ω ^ (-γ) :=
    hf_pos.mono fun _ h ↦ (Real.rpow_pos_of_pos h (-γ)).le
  have hg_nn : 0 ≤ᵐ[μ] fun ω ↦ g ω ^ (-γ) :=
    hg_pos.mono fun _ h ↦ (Real.rpow_pos_of_pos h (-γ)).le
  have hfg_nn : 0 ≤ᵐ[μ] fun ω ↦ (f ω + g ω) ^ (-γ) := by
    filter_upwards [hf_pos, hg_pos] with _ h1 h2
    exact (Real.rpow_pos_of_pos (add_pos h1 h2) (-γ)).le
  have hIf_eq : ENNReal.ofReal (∫ ω, f ω ^ (-γ) ∂μ) = ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hf_int hf_nn
  have hIg_eq : ENNReal.ofReal (∫ ω, g ω ^ (-γ) ∂μ) = ∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hg_int hg_nn
  have hIfg_eq : ENNReal.ofReal (∫ ω, (f ω + g ω) ^ (-γ) ∂μ) =
      ∫⁻ ω, ENNReal.ofReal ((f ω + g ω) ^ (-γ)) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfg_int hfg_nn
  have hf_int_pos : 0 < ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ :=
    lintegral_ofReal_rpow_neg_pos hμ hf hf_pos
  have hg_int_pos : 0 < ∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ :=
    lintegral_ofReal_rpow_neg_pos hμ hg hg_pos
  have hf_int_lt : ∫⁻ ω, ENNReal.ofReal (f ω ^ (-γ)) ∂μ < ⊤ :=
    hIf_eq ▸ ENNReal.ofReal_lt_top
  have hg_int_lt : ∫⁻ ω, ENNReal.ofReal (g ω ^ (-γ)) ∂μ < ⊤ :=
    hIg_eq ▸ ENNReal.ofReal_lt_top
  have hineq := rpow_neg_inv_lintegral_ofReal_add_ge hγ hf hg hf_pos hg_pos
    hf_int_pos hf_int_lt hg_int_pos hg_int_lt
  rw [← hIf_eq, ← hIg_eq, ← hIfg_eq,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_nn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hfg_nn)] at hineq
  exact ⟨hfg_int, hineq⟩

end RealAndFinsetCorollaries

end MeasureTheory

section FinsetGeneralizedMinkowski

open Finset

namespace Finset

/-- **Discrete generalized (reverse) Minkowski inequality for finite sums (`ℝ≥0∞` form).**
For any `s : Finset ι`, `0 < γ`, and `f g : ι → ℝ≥0∞`,
`(∑ i ∈ s, f i ^ (-γ)) ^ (-1 / γ) + (∑ i ∈ s, g i ^ (-γ)) ^ (-1 / γ) ≤`
`(∑ i ∈ s, (f i + g i) ^ (-γ)) ^ (-1 / γ)`. -/
theorem sum_rpow_neg_add_ge {ι : Type*} (s : Finset ι) {γ : ℝ} (hγ : 0 < γ)
    (f g : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i ^ (-γ)) ^ (-1 / γ) + (∑ i ∈ s, g i ^ (-γ)) ^ (-1 / γ) ≤
      (∑ i ∈ s, (f i + g i) ^ (-γ)) ^ (-1 / γ) := by
  let m : MeasurableSpace s := ⊤
  let μ : Measure s := @Measure.count s m
  have hm : ∀ h : ι → ℝ≥0∞, @Measurable s ℝ≥0∞ m _ (fun i : s ↦ h i) := fun _ _ _ ↦ trivial
  have hsum : ∀ h : ι → ℝ≥0∞, @lintegral s m μ (fun i : s ↦ h i) = ∑ i ∈ s, h i := fun h ↦ by
    rw [@lintegral_count' s m (fun i : s ↦ h i) (hm h), tsum_fintype, ← sum_attach s h]
    rfl
  rw [← hsum (fun i ↦ f i ^ (-γ)), ← hsum (fun i ↦ g i ^ (-γ)),
    ← hsum (fun i ↦ (f i + g i) ^ (-γ))]
  exact @PaperLib.MeasureTheory.lintegral_rpow_neg_add_ge s m μ γ hγ (fun i : s ↦ f i)
    (fun i : s ↦ g i) (hm f).aemeasurable (hm g).aemeasurable

/-- **Discrete generalized (reverse) Minkowski inequality for finite sums (`ℝ` form).**
For any nonempty `s : Finset ι`, `0 < γ`, and `f g : ι → ℝ` strictly positive on `s`,
`(∑ i ∈ s, f i ^ (-γ)) ^ (-1 / γ) + (∑ i ∈ s, g i ^ (-γ)) ^ (-1 / γ) ≤`
`(∑ i ∈ s, (f i + g i) ^ (-γ)) ^ (-1 / γ)`. -/
theorem sum_rpow_neg_add_ge_of_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {γ : ℝ} (hγ : 0 < γ) {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 < f i) (hg : ∀ i ∈ s, 0 < g i) :
    (∑ i ∈ s, f i ^ (-γ)) ^ (-1 / γ) + (∑ i ∈ s, g i ^ (-γ)) ^ (-1 / γ) ≤
      (∑ i ∈ s, (f i + g i) ^ (-γ)) ^ (-1 / γ) := by
  have hSf_pos : 0 < ∑ i ∈ s, f i ^ (-γ) :=
    sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hf i hi) (-γ)) hs
  have hSg_pos : 0 < ∑ i ∈ s, g i ^ (-γ) :=
    sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (hg i hi) (-γ)) hs
  have hSfg_pos : 0 < ∑ i ∈ s, (f i + g i) ^ (-γ) :=
    sum_pos (fun i hi ↦ Real.rpow_pos_of_pos (add_pos (hf i hi) (hg i hi)) (-γ)) hs
  have hRHS_pos : 0 < (∑ i ∈ s, (f i + g i) ^ (-γ)) ^ (-1 / γ) :=
    Real.rpow_pos_of_pos hSfg_pos (-1 / γ)
  rw [← ENNReal.ofReal_le_ofReal_iff hRHS_pos.le,
    ENNReal.ofReal_add (Real.rpow_pos_of_pos hSf_pos (-1 / γ)).le
      (Real.rpow_pos_of_pos hSg_pos (-1 / γ)).le,
    ← ENNReal.ofReal_rpow_of_pos hSf_pos, ← ENNReal.ofReal_rpow_of_pos hSg_pos,
    ← ENNReal.ofReal_rpow_of_pos hSfg_pos,
    ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ (Real.rpow_pos_of_pos (hf i hi) (-γ)).le),
    ENNReal.ofReal_sum_of_nonneg (fun i hi ↦ (Real.rpow_pos_of_pos (hg i hi) (-γ)).le),
    ENNReal.ofReal_sum_of_nonneg
      (fun i hi ↦ (Real.rpow_pos_of_pos (add_pos (hf i hi) (hg i hi)) (-γ)).le)]
  have hsum_f : ∑ i ∈ s, ENNReal.ofReal (f i ^ (-γ)) = ∑ i ∈ s, (ENNReal.ofReal (f i)) ^ (-γ) :=
    sum_congr rfl fun i hi ↦ (ENNReal.ofReal_rpow_of_pos (hf i hi)).symm
  have hsum_g : ∑ i ∈ s, ENNReal.ofReal (g i ^ (-γ)) = ∑ i ∈ s, (ENNReal.ofReal (g i)) ^ (-γ) :=
    sum_congr rfl fun i hi ↦ (ENNReal.ofReal_rpow_of_pos (hg i hi)).symm
  have hsum_fg : ∑ i ∈ s, ENNReal.ofReal ((f i + g i) ^ (-γ)) =
      ∑ i ∈ s, (ENNReal.ofReal (f i) + ENNReal.ofReal (g i)) ^ (-γ) :=
    sum_congr rfl fun i hi ↦ by
      rw [← ENNReal.ofReal_add (hf i hi).le (hg i hi).le,
        ENNReal.ofReal_rpow_of_pos (add_pos (hf i hi) (hg i hi))]
  rw [hsum_f, hsum_g, hsum_fg]
  exact sum_rpow_neg_add_ge s hγ (fun i ↦ ENNReal.ofReal (f i)) (fun i ↦ ENNReal.ofReal (g i))

end Finset

end FinsetGeneralizedMinkowski

namespace MeasureTheory

/-! ### Part 4: Concrete equality, strict inequality, and boundary examples -/

section Examples

-- Concrete proportionality equality example on `Fin 2` with counting measure and `γ = 1`.
example :
    let f : Fin 2 → ℝ≥0∞ := ![1, 2]
    let g : Fin 2 → ℝ≥0∞ := (3 : ℝ≥0∞) • f
    (∫⁻ i, f i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) +
        (∫⁻ i, g i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) =
      (∫⁻ i, (f i + g i) ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) ∧
      (∫⁻ i, (f i + g i) ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) = 8 / 3 := by
  intro f g
  refine ⟨lintegral_rpow_neg_add_eq_smul zero_lt_one (by norm_num) (by norm_num) f, ?_⟩
  simp only [f, g, lintegral_fintype, Fin.sum_univ_two, Measure.count_singleton',
    MeasurableSet.singleton, mul_one, Pi.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one,
    ENNReal.rpow_neg_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness)]
  simp only [ENNReal.toReal_inv, ne_eq, ENNReal.inv_eq_top, add_eq_zero, one_ne_zero,
    OfNat.ofNat_ne_zero, and_self, not_false_eq_true, mul_eq_zero, or_self, ENNReal.toReal_add,
    ENNReal.one_ne_top, ENNReal.ofNat_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofNat,
    ENNReal.toReal_div]
  norm_num

-- Concrete strict-inequality example on `Fin 2` with counting measure and `γ = 1` (`ℝ≥0∞`).
example :
    let f : Fin 2 → ℝ≥0∞ := ![1, 2]
    let g : Fin 2 → ℝ≥0∞ := ![2, 1]
    (∫⁻ i, f i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) +
        (∫⁻ i, g i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) = 4 / 3 ∧
      (∫⁻ i, (f i + g i) ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) = 3 / 2 ∧
      (∫⁻ i, f i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) +
        (∫⁻ i, g i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) <
        (∫⁻ i, (f i + g i) ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) := by
  intro f g
  have hL : (∫⁻ i, f i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) +
      (∫⁻ i, g i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) = 4 / 3 := by
    simp only [f, g, lintegral_fintype, Fin.sum_univ_two, Measure.count_singleton',
      MeasurableSet.singleton, mul_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one, ENNReal.rpow_neg_one]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness)]
    simp only [inv_one, ne_eq, ENNReal.inv_eq_top, add_eq_zero, one_ne_zero, ENNReal.inv_eq_zero,
      ENNReal.ofNat_ne_top, and_self, not_false_eq_true, ENNReal.toReal_add, ENNReal.toReal_inv,
      ENNReal.one_ne_top, OfNat.ofNat_ne_zero, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      ENNReal.toReal_div]
    norm_num
  have hR : (∫⁻ i, (f i + g i) ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) = 3 / 2 := by
    simp only [f, g, lintegral_fintype, Fin.sum_univ_two, Measure.count_singleton',
      MeasurableSet.singleton, mul_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one, ENNReal.rpow_neg_one]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness)]
    simp only [ENNReal.toReal_inv, ne_eq, ENNReal.inv_eq_top, add_eq_zero, one_ne_zero,
      OfNat.ofNat_ne_zero, and_self, not_false_eq_true, ENNReal.toReal_add, ENNReal.one_ne_top,
      ENNReal.ofNat_ne_top, ENNReal.toReal_one, ENNReal.toReal_ofNat, ENNReal.toReal_div]
    norm_num
  refine ⟨hL, hR, ?_⟩
  rw [hL, hR, ← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  norm_num

-- Concrete real-valued strict-inequality example on `Fin 2` with counting measure and `γ = 1`.
example :
    let f : Fin 2 → ℝ := ![1, 2]
    let g : Fin 2 → ℝ := ![2, 1]
    (∫⁻ i, ENNReal.ofReal (f i ^ (-1 : ℝ)) ∂Measure.count).toReal ^ (-1 / (1 : ℝ)) +
        (∫⁻ i, ENNReal.ofReal (g i ^ (-1 : ℝ)) ∂Measure.count).toReal ^ (-1 / (1 : ℝ)) = 4 / 3 ∧
      (∫⁻ i, ENNReal.ofReal ((f i + g i) ^ (-1 : ℝ)) ∂Measure.count).toReal ^ (-1 / (1 : ℝ)) =
        3 / 2 ∧
      (∫⁻ i, ENNReal.ofReal (f i ^ (-1 : ℝ)) ∂Measure.count).toReal ^ (-1 / (1 : ℝ)) +
        (∫⁻ i, ENNReal.ofReal (g i ^ (-1 : ℝ)) ∂Measure.count).toReal ^ (-1 / (1 : ℝ)) <
        (∫⁻ i, ENNReal.ofReal ((f i + g i) ^ (-1 : ℝ)) ∂Measure.count).toReal ^ (-1 / (1 : ℝ)) := by
  intro f g
  have hL : (∫⁻ i, ENNReal.ofReal (f i ^ (-1 : ℝ)) ∂Measure.count).toReal ^ (-1 / (1 : ℝ)) +
      (∫⁻ i, ENNReal.ofReal (g i ^ (-1 : ℝ)) ∂Measure.count).toReal ^ (-1 / (1 : ℝ)) = 4 / 3 := by
    simp only [Real.rpow_neg_one, lintegral_fintype, MeasurableSpace.measurableSet_top,
      Measure.count_singleton', mul_one, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      inv_one, ENNReal.ofReal_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.ofNat_pos,
      ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_ofNat, ne_eq, ENNReal.one_ne_top,
      not_false_eq_true, ENNReal.inv_eq_top, OfNat.ofNat_ne_zero, ENNReal.toReal_add,
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat, div_one, f, g]
    norm_num
  have hR : (∫⁻ i, ENNReal.ofReal ((f i + g i) ^ (-1 : ℝ)) ∂Measure.count).toReal ^
      (-1 / (1 : ℝ)) = 3 / 2 := by
    simp only [Real.rpow_neg_one, lintegral_fintype, MeasurableSpace.measurableSet_top,
      Measure.count_singleton', mul_one, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ne_eq, ENNReal.ofReal_ne_top,
      not_false_eq_true, ENNReal.toReal_add, div_one, f, g]
    norm_num
  exact ⟨hL, hR, by linarith⟩

-- Zero-value boundary example on `Fin 2` with counting measure and `γ = 1`.
example :
    let f : Fin 2 → ℝ≥0∞ := ![0, 1]
    let g : Fin 2 → ℝ≥0∞ := ![1, 1]
    (∫⁻ i, f i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) +
        (∫⁻ i, g i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) = 1 / 2 ∧
      (∫⁻ i, (f i + g i) ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) = 2 / 3 ∧
      (∫⁻ i, f i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) +
        (∫⁻ i, g i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) <
        (∫⁻ i, (f i + g i) ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) := by
  intro f g
  have hL : (∫⁻ i, f i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) +
      (∫⁻ i, g i ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) = 1 / 2 := by
    simp only [f, g, lintegral_fintype, Fin.sum_univ_two, Measure.count_singleton',
      MeasurableSet.singleton, mul_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one, ENNReal.rpow_neg_one,
      ENNReal.inv_zero, top_add, ENNReal.inv_top, zero_add]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness)]
    simp only [inv_one, ENNReal.toReal_inv, ne_eq, ENNReal.one_ne_top, not_false_eq_true,
      ENNReal.toReal_add, ENNReal.toReal_one, one_div, ENNReal.toReal_ofNat, inv_inj]
    norm_num
  have hR : (∫⁻ i, (f i + g i) ^ (-1 : ℝ) ∂Measure.count) ^ (-1 / (1 : ℝ)) = 2 / 3 := by
    simp only [f, g, lintegral_fintype, Fin.sum_univ_two, Measure.count_singleton',
      MeasurableSet.singleton, mul_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one, ENNReal.rpow_neg_one, zero_add]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness)]
    simp only [inv_one, ENNReal.toReal_inv, ne_eq, ENNReal.one_ne_top, not_false_eq_true,
      ENNReal.inv_eq_top, add_eq_zero, one_ne_zero, and_self, ENNReal.toReal_add,
      ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num
  refine ⟨hL, hR, ?_⟩
  rw [hL, hR, ← ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_div]
  norm_num

end Examples

end MeasureTheory

end PaperLib
