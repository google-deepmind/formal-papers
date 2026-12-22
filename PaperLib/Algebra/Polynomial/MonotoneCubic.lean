/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PaperLib.Algebra.Polynomial.QuadCubicClosed

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Monotone Real Cubics, Order Isomorphisms, and Unique Root Inversion

Building on `PaperLib.Algebra.Polynomial.QuadCubicClosed`, this module develops the algebraic
difference factorization, real asymptotic limits, surjectivity, monotonicity and bijectivity
characterizations, bundled order-isomorphism and homeomorphism constructors, and continuous
root-inversion API for degree-at-most-$3$ polynomial evaluation maps
`Polynomial.evalCubic a b c d y = a * y ^ 3 + b * y ^ 2 + c * y + d`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Polynomial.evalCubicOrderIso`: bundled order isomorphism `ℝ ≃o ℝ` given by
  `Polynomial.evalCubic a b c d` when `0 < a` and `b ^ 2 ≤ 3 * a * c`.
* `Polynomial.evalCubicHomeomorph`: bundled homeomorphism `ℝ ≃ₜ ℝ` induced by
  `Polynomial.evalCubicOrderIso`.
* `Polynomial.monotoneCubicRoot`: unique real root of `a * y ^ 3 + b * y ^ 2 + c * y + d = 0`
  when `0 < a` and `b ^ 2 ≤ 3 * a * c`.

## Main results

* `Polynomial.evalCubic_sub_evalCubic`: exact difference factorization over any commutative ring.
* `Polynomial.continuous_evalCubic`, `Polynomial.tendsto_evalCubic_atTop_of_pos`,
  `Polynomial.tendsto_evalCubic_atBot_of_pos`, `Polynomial.surjective_evalCubic_of_pos`,
  `Polynomial.surjective_evalCubic_of_ne_zero`, `IsCubicClosedField.real`: continuity, real
  asymptotics, surjectivity for `a ≠ 0`, and cubic closure of `ℝ`.
* `Polynomial.strictMono_evalCubic_of_sq_le`, `Polynomial.exists_three_roots_evalCubic_of_lt`,
  `Polynomial.not_injective_evalCubic_of_lt`, `Polynomial.strictMono_evalCubic_iff_of_pos`,
  `Polynomial.monotone_evalCubic_iff_of_pos`, `Polynomial.injective_evalCubic_iff_of_pos`,
  `Polynomial.bijective_evalCubic_iff_of_pos`: equivalence of `b ^ 2 ≤ 3 * a * c` with strict
  monotonicity, monotonicity, injectivity, and bijectivity for `0 < a`, plus explicit three-root
  witnesses when `3 * a * c < b ^ 2`.
* `Polynomial.existsUnique_evalCubic_eq_zero`, `Polynomial.evalCubic_monotoneCubicRoot`,
  `Polynomial.monotoneCubicRoot_eq_iff`, `Polynomial.eq_monotoneCubicRoot_iff`,
  `Polynomial.cubicRootSet_eq_singleton_monotoneCubicRoot`,
  `Polynomial.le_monotoneCubicRoot_iff`, `Polynomial.monotoneCubicRoot_le_iff`,
  `Polynomial.lt_monotoneCubicRoot_iff`, `Polynomial.monotoneCubicRoot_lt_iff`: unique root and
  order-comparison characterizations of `Polynomial.monotoneCubicRoot`.
* `Polynomial.strictAnti_monotoneCubicRoot`, `Polynomial.bijective_monotoneCubicRoot`,
  `Polynomial.continuous_monotoneCubicRoot`, `Polynomial.monotoneCubicRoot_neg_of_zero_sq`:
  strict antitonicity, bijectivity, continuity, and odd symmetry at `b = 0`.
* `Polynomial.monotoneCubicRoot_one_zero_one_neg_two`,
  `Polynomial.not_injective_evalCubic_one_zero_neg_three`,
  `Polynomial.cubicRootSet_one_zero_neg_three_zero`: concrete monotone and non-monotone witnesses.

## References

* S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics 211, Springer, New York, 2002,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* Pansheng Li, Dongling Wang, *Asymptotic stability of many numerical schemes for phase-field
  modeling*, arXiv:2411.06943 (2024) (source licensed under CC BY 4.0).

## Tags

polynomial, real cubic, monotone cubic, order isomorphism, homeomorphism, root inversion
-/

public section

namespace Polynomial

section DifferenceFactorization

/-- Over any commutative ring $R$, the difference of two evaluations of
$p(y) = a y^3 + b y^2 + c y + d$ factors as
$p(x) - p(y) = (x - y)(a(x^2 + x y + y^2) + b(x + y) + c)$. -/
theorem evalCubic_sub_evalCubic {R : Type*} [CommRing R] (a b c d x y : R) :
    evalCubic a b c d x - evalCubic a b c d y =
      (x - y) * (a * (x ^ 2 + x * y + y ^ 2) + b * (x + y) + c) := by
  simp only [evalCubic_apply]
  ring

end DifferenceFactorization

section RealContinuityLimitsAndSurjectivity

/-- Pointwise evaluation `Polynomial.evalCubic a b c d : ℝ → ℝ` is continuous for all
$a, b, c, d \in \mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_evalCubic (a b c d : ℝ) : Continuous (evalCubic a b c d) := by
  simpa only [eval_cubicPoly] using (cubicPoly a b c d).continuous

/-- For $a > 0$ in $\mathbb{R}$, $p(y) = a y^3 + b y^2 + c y + d \to +\infty$ as $y \to +\infty$. -/
theorem tendsto_evalCubic_atTop_of_pos {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    Filter.Tendsto (evalCubic a b c d) Filter.atTop Filter.atTop := by
  have hnat : (cubicPoly a b c d).natDegree = 3 := natDegree_cubicPoly_of_ne_zero ha.ne' b c d
  have hdeg : 0 < (cubicPoly a b c d).degree :=
    natDegree_pos_iff_degree_pos.mp (by omega)
  have hlc : 0 ≤ (cubicPoly a b c d).leadingCoeff := by
    rw [leadingCoeff, hnat, coeff_cubicPoly_three]
    exact ha.le
  simpa only [eval_cubicPoly] using
    (cubicPoly a b c d).tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc

/-- For $a > 0$ in $\mathbb{R}$, $p(y) = a y^3 + b y^2 + c y + d \to -\infty$ as $y \to -\infty$. -/
theorem tendsto_evalCubic_atBot_of_pos {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    Filter.Tendsto (evalCubic a b c d) Filter.atBot Filter.atBot := by
  have hneg : evalCubic a b c d = fun y ↦ -evalCubic a (-b) c (-d) (-y) := by
    ext y
    simp only [evalCubic_apply]
    ring
  rw [hneg]
  exact Filter.tendsto_neg_atTop_atBot.comp
    ((tendsto_evalCubic_atTop_of_pos ha (-b) c (-d)).comp Filter.tendsto_neg_atBot_atTop)

/-- Every real cubic `Polynomial.evalCubic a b c d` with positive leading coefficient $a > 0$ is
surjective onto $\mathbb{R}$. -/
theorem surjective_evalCubic_of_pos {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    Function.Surjective (evalCubic a b c d) :=
  (continuous_evalCubic a b c d).surjective
    (tendsto_evalCubic_atTop_of_pos ha b c d)
    (tendsto_evalCubic_atBot_of_pos ha b c d)

/-- Every real cubic `Polynomial.evalCubic a b c d` with nonzero leading coefficient $a \neq 0$ is
surjective onto $\mathbb{R}$. -/
theorem surjective_evalCubic_of_ne_zero {a : ℝ} (ha : a ≠ 0) (b c d : ℝ) :
    Function.Surjective (evalCubic a b c d) := by
  rcases lt_trichotomy 0 a with ha_pos | rfl | ha_neg
  · exact surjective_evalCubic_of_pos ha_pos b c d
  · exact absurd rfl ha
  · intro w
    obtain ⟨y, hy⟩ := surjective_evalCubic_of_pos (neg_pos.mpr ha_neg) (-b) (-c) (-d) (-w)
    exact ⟨y, by simp only [evalCubic_apply] at hy ⊢; linarith⟩

end RealContinuityLimitsAndSurjectivity

end Polynomial

namespace IsCubicClosedField

/-- The real field $\mathbb{R}$ is cubically closed (`IsCubicClosedField ℝ`): every degree-$3$
polynomial $a y^3 + b y^2 + c y + d$ over $\mathbb{R}$ with $a \neq 0$ admits a real root. -/
theorem real : IsCubicClosedField ℝ := by
  rw [isCubicClosedField_iff]
  intro a b c d ha
  simpa only [Polynomial.evalCubic_apply] using
    Polynomial.surjective_evalCubic_of_ne_zero ha b c d 0

end IsCubicClosedField

namespace Polynomial

section MonotonicityAndBijectivityCriteria

/-- If $a > 0$ and $b^2 \le 3 a c$ in $\mathbb{R}$, then `Polynomial.evalCubic a b c d` is strictly
increasing on $\mathbb{R}$ for every $d \in \mathbb{R}$. -/
theorem strictMono_evalCubic_of_sq_le {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d : ℝ) : StrictMono (evalCubic a b c d) := by
  intro y x hyx
  have hsub := evalCubic_sub_evalCubic a b c d x y
  have hxy : 0 < x - y := sub_pos.mpr hyx
  set Q : ℝ := a * (x ^ 2 + x * y + y ^ 2) + b * (x + y) + c
  have h12Q : 12 * a * Q =
      (3 * a * (x + y) + 2 * b) ^ 2 + 3 * a ^ 2 * (x - y) ^ 2 + 4 * (3 * a * c - b ^ 2) := by
    dsimp only [Q]
    ring
  have hQ_pos : 0 < Q := by
    have h12a : 0 < 12 * a := by linarith
    have h12Q_pos : 0 < 12 * a * Q := by
      rw [h12Q]
      have hsq1 : 0 ≤ (3 * a * (x + y) + 2 * b) ^ 2 := sq_nonneg _
      have hsq2 : 0 < 3 * a ^ 2 * (x - y) ^ 2 := by positivity
      linarith
    exact pos_of_mul_pos_right h12Q_pos h12a.le
  have hdiff : 0 < evalCubic a b c d x - evalCubic a b c d y := by
    rw [hsub]
    exact mul_pos hxy hQ_pos
  linarith

private lemma evalCubic_shift_inflection {a : ℝ} (ha : a ≠ 0) (b c d t : ℝ) :
    evalCubic a b c d (-b / (3 * a) + t) - evalCubic a b c d (-b / (3 * a)) =
      t * (a * t ^ 2 - (b ^ 2 - 3 * a * c) / (3 * a)) := by
  have h3a : 3 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  simp only [evalCubic_apply]
  field_simp [h3a]
  ring

private lemma mul_sq_sqrt_inflection {a b c : ℝ} (ha : 0 < a) (h : 3 * a * c < b ^ 2) :
    a * (Real.sqrt ((b ^ 2 - 3 * a * c) / (3 * a ^ 2))) ^ 2 = (b ^ 2 - 3 * a * c) / (3 * a) := by
  have hpos : 0 ≤ (b ^ 2 - 3 * a * c) / (3 * a ^ 2) :=
    div_nonneg (sub_nonneg.mpr h.le) (by positivity)
  rw [Real.sq_sqrt hpos]
  have ha0 : a ≠ 0 := ha.ne'
  field_simp [ha0]

private lemma exists_inflection_triple_of_lt {a b c : ℝ} (ha : 0 < a) (h : 3 * a * c < b ^ 2) :
    ∃ y₀ δ : ℝ, 0 < δ ∧
      (∀ d : ℝ, evalCubic a b c d (y₀ - δ) = evalCubic a b c d y₀) ∧
      (∀ d : ℝ, evalCubic a b c d (y₀ + δ) = evalCubic a b c d y₀) ∧
      (∀ d : ℝ, evalCubic a b c d (y₀ + δ / 2) < evalCubic a b c d y₀) := by
  set y₀ : ℝ := -b / (3 * a)
  set δ : ℝ := Real.sqrt ((b ^ 2 - 3 * a * c) / (3 * a ^ 2))
  have hδ_pos : 0 < δ :=
    Real.sqrt_pos.mpr (div_pos (sub_pos.mpr h) (by positivity))
  have haδ : a * δ ^ 2 = (b ^ 2 - 3 * a * c) / (3 * a) := mul_sq_sqrt_inflection ha h
  refine ⟨y₀, δ, hδ_pos, fun d ↦ ?_, fun d ↦ ?_, fun d ↦ ?_⟩
  · have hshift := evalCubic_shift_inflection ha.ne' b c d (-δ)
    rw [show -b / (3 * a) + -δ = y₀ - δ by ring, show -b / (3 * a) = y₀ from rfl,
      neg_sq, haδ, sub_self, mul_zero, sub_eq_zero] at hshift
    exact hshift
  · have hshift := evalCubic_shift_inflection ha.ne' b c d δ
    rw [show -b / (3 * a) = y₀ from rfl, haδ, sub_self, mul_zero, sub_eq_zero] at hshift
    exact hshift
  · have hshift := evalCubic_shift_inflection ha.ne' b c d (δ / 2)
    rw [show -b / (3 * a) = y₀ from rfl] at hshift
    have hcalc : (δ / 2) * (a * (δ / 2) ^ 2 - (b ^ 2 - 3 * a * c) / (3 * a)) =
        -(3 / 8) * (a * δ ^ 3) := by
      rw [← haδ]
      ring
    rw [hcalc] at hshift
    have hpos : 0 < a * δ ^ 3 := by positivity
    linarith

/-- When $a > 0$ and $3 a c < b^2$ in $\mathbb{R}$, there exist $d \in \mathbb{R}$ and three
strictly ordered real roots $y_1 < y_2 < y_3$ of `Polynomial.evalCubic a b c d`. -/
theorem exists_three_roots_evalCubic_of_lt {a b c : ℝ} (ha : 0 < a) (h : 3 * a * c < b ^ 2) :
    ∃ d y₁ y₂ y₃ : ℝ,
      y₁ < y₂ ∧ y₂ < y₃ ∧
        evalCubic a b c d y₁ = 0 ∧ evalCubic a b c d y₂ = 0 ∧ evalCubic a b c d y₃ = 0 := by
  obtain ⟨y₀, δ, hδ_pos, hleft, hright, _⟩ := exists_inflection_triple_of_lt ha h
  set d₀ : ℝ := -(a * y₀ ^ 3 + b * y₀ ^ 2 + c * y₀)
  have hy₀ : evalCubic a b c d₀ y₀ = 0 := by
    simp only [evalCubic_apply, d₀]
    ring
  exact ⟨d₀, y₀ - δ, y₀, y₀ + δ, by linarith, by linarith,
    (hleft d₀).trans hy₀, hy₀, (hright d₀).trans hy₀⟩

/-- When $a > 0$ and $3 a c < b^2$ in $\mathbb{R}$, `Polynomial.evalCubic a b c d` is not injective
for any $d \in \mathbb{R}$. -/
theorem not_injective_evalCubic_of_lt {a b c : ℝ} (ha : 0 < a) (h : 3 * a * c < b ^ 2) (d : ℝ) :
    ¬ Function.Injective (evalCubic a b c d) := by
  intro hinj
  obtain ⟨y₀, δ, hδ_pos, hleft, _, _⟩ := exists_inflection_triple_of_lt ha h
  have heq : y₀ - δ = y₀ := hinj (hleft d)
  linarith

private lemma not_monotone_evalCubic_of_lt {a b c : ℝ} (ha : 0 < a) (h : 3 * a * c < b ^ 2)
    (d : ℝ) : ¬ Monotone (evalCubic a b c d) := by
  intro hmono
  obtain ⟨y₀, δ, hδ_pos, _, _, hmid⟩ := exists_inflection_triple_of_lt ha h
  exact (hmid d).not_ge (hmono (by linarith))

/-- For $a > 0$ in $\mathbb{R}$, `Polynomial.evalCubic a b c d` is strictly increasing on
$\mathbb{R}$ if and only if $b^2 \le 3 a c$. -/
theorem strictMono_evalCubic_iff_of_pos {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    StrictMono (evalCubic a b c d) ↔ b ^ 2 ≤ 3 * a * c :=
  ⟨fun h ↦ le_of_not_gt fun hlt ↦ not_injective_evalCubic_of_lt ha hlt d h.injective,
    fun h ↦ strictMono_evalCubic_of_sq_le ha h d⟩

/-- For $a > 0$ in $\mathbb{R}$, `Polynomial.evalCubic a b c d` is nondecreasing (`Monotone`) on
$\mathbb{R}$ if and only if $b^2 \le 3 a c$. -/
theorem monotone_evalCubic_iff_of_pos {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    Monotone (evalCubic a b c d) ↔ b ^ 2 ≤ 3 * a * c :=
  ⟨fun h ↦ le_of_not_gt fun hlt ↦ not_monotone_evalCubic_of_lt ha hlt d h,
    fun h ↦ (strictMono_evalCubic_of_sq_le ha h d).monotone⟩

/-- For $a > 0$ in $\mathbb{R}$, `Polynomial.evalCubic a b c d` is injective on $\mathbb{R}$ if and
only if $b^2 \le 3 a c$. -/
theorem injective_evalCubic_iff_of_pos {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    Function.Injective (evalCubic a b c d) ↔ b ^ 2 ≤ 3 * a * c :=
  ⟨fun h ↦ le_of_not_gt fun hlt ↦ not_injective_evalCubic_of_lt ha hlt d h,
    fun h ↦ (strictMono_evalCubic_of_sq_le ha h d).injective⟩

/-- For $a > 0$ in $\mathbb{R}$, `Polynomial.evalCubic a b c d` is bijective on $\mathbb{R}$ if and
only if $b^2 \le 3 a c$. -/
theorem bijective_evalCubic_iff_of_pos {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    Function.Bijective (evalCubic a b c d) ↔ b ^ 2 ≤ 3 * a * c :=
  ⟨fun h ↦ (injective_evalCubic_iff_of_pos ha b c d).mp h.injective,
    fun h ↦ ⟨(strictMono_evalCubic_of_sq_le ha h d).injective,
      surjective_evalCubic_of_pos ha b c d⟩⟩

end MonotonicityAndBijectivityCriteria

section OrderIsoHomeomorphAndRootInversion

/-- Bundled order isomorphism `ℝ ≃o ℝ` given by `Polynomial.evalCubic a b c d` when $a > 0$ and
$b^2 \le 3 a c$. -/
noncomputable def evalCubicOrderIso {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (evalCubic a b c d)
    (strictMono_evalCubic_of_sq_le ha hdisc d)
    (surjective_evalCubic_of_pos ha b c d)

/-- Definitional unfolding of `Polynomial.evalCubicOrderIso`. -/
lemma evalCubicOrderIso_def {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c) (d : ℝ) :
    evalCubicOrderIso ha hdisc d =
      StrictMono.orderIsoOfSurjective (evalCubic a b c d)
        (strictMono_evalCubic_of_sq_le ha hdisc d)
        (surjective_evalCubic_of_pos ha b c d) := by rfl

/-- Evaluation of `Polynomial.evalCubicOrderIso` agrees with `Polynomial.evalCubic`. -/
@[simp, grind =]
lemma evalCubicOrderIso_apply {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c) (d y : ℝ) :
    evalCubicOrderIso ha hdisc d y = evalCubic a b c d y := by rfl

/-- Applying `Polynomial.evalCubic` to `(evalCubicOrderIso ha hdisc d).symm w` recovers `w`. -/
@[grind =]
lemma evalCubic_evalCubicOrderIso_symm {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d w : ℝ) : evalCubic a b c d ((evalCubicOrderIso ha hdisc d).symm w) = w :=
  (evalCubicOrderIso ha hdisc d).apply_symm_apply w

/-- Applying `(evalCubicOrderIso ha hdisc d).symm` to `evalCubic a b c d y` recovers `y`. -/
@[grind =]
lemma evalCubicOrderIso_symm_evalCubic {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d y : ℝ) : (evalCubicOrderIso ha hdisc d).symm (evalCubic a b c d y) = y :=
  (evalCubicOrderIso ha hdisc d).symm_apply_apply y

/-- Bundled homeomorphism `ℝ ≃ₜ ℝ` given by `Polynomial.evalCubic a b c d` when $a > 0$ and
$b^2 \le 3 a c$. -/
noncomputable def evalCubicHomeomorph {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d : ℝ) : ℝ ≃ₜ ℝ :=
  (evalCubicOrderIso ha hdisc d).toHomeomorph

/-- Definitional unfolding of `Polynomial.evalCubicHomeomorph`. -/
lemma evalCubicHomeomorph_def {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c) (d : ℝ) :
    evalCubicHomeomorph ha hdisc d = (evalCubicOrderIso ha hdisc d).toHomeomorph := by rfl

/-- Evaluation of `Polynomial.evalCubicHomeomorph` agrees with `Polynomial.evalCubic`. -/
@[simp, grind =]
lemma evalCubicHomeomorph_apply {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c) (d y : ℝ) :
    evalCubicHomeomorph ha hdisc d y = evalCubic a b c d y := by rfl

/-- Evaluation of `(Polynomial.evalCubicHomeomorph ha hdisc d).symm` agrees with
`(Polynomial.evalCubicOrderIso ha hdisc d).symm`. -/
@[simp, grind =]
lemma evalCubicHomeomorph_symm_apply {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d w : ℝ) :
    (evalCubicHomeomorph ha hdisc d).symm w = (evalCubicOrderIso ha hdisc d).symm w := by rfl

/-- For $a > 0$ and $b^2 \le 3 a c$ in $\mathbb{R}$, the cubic equation
$a y^3 + b y^2 + c y + d = 0$ admits a unique real solution for every $d \in \mathbb{R}$. -/
theorem existsUnique_evalCubic_eq_zero {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d : ℝ) : ∃! y : ℝ, evalCubic a b c d y = 0 :=
  ((bijective_evalCubic_iff_of_pos ha b c d).mpr hdisc).existsUnique 0

/-- The unique real root $(p_{a, b, c, d})^{-1}(0) \in \mathbb{R}$ of the monotone real cubic
$a y^3 + b y^2 + c y + d = 0$ when $a > 0$ and $b^2 \le 3 a c$. -/
noncomputable def monotoneCubicRoot {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d : ℝ) : ℝ :=
  (evalCubicOrderIso ha hdisc d).symm 0

/-- Definitional unfolding of `Polynomial.monotoneCubicRoot` as
`(evalCubicOrderIso ha hdisc d).symm 0`. -/
lemma monotoneCubicRoot_def {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c) (d : ℝ) :
    monotoneCubicRoot ha hdisc d = (evalCubicOrderIso ha hdisc d).symm 0 := by rfl

/-- `Polynomial.monotoneCubicRoot ha hdisc d` is a root of `Polynomial.evalCubic a b c d`. -/
@[grind =]
theorem evalCubic_monotoneCubicRoot {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d : ℝ) : evalCubic a b c d (monotoneCubicRoot ha hdisc d) = 0 := by
  rw [monotoneCubicRoot_def, evalCubic_evalCubicOrderIso_symm]

/-- `monotoneCubicRoot ha hdisc d = y` holds if and only if `evalCubic a b c d y = 0`. -/
theorem monotoneCubicRoot_eq_iff {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    {d y : ℝ} : monotoneCubicRoot ha hdisc d = y ↔ evalCubic a b c d y = 0 := by
  rw [monotoneCubicRoot_def, OrderIso.symm_apply_eq, evalCubicOrderIso_apply, eq_comm]

/-- `y = monotoneCubicRoot ha hdisc d` holds if and only if `evalCubic a b c d y = 0`. -/
theorem eq_monotoneCubicRoot_iff {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    {d y : ℝ} : y = monotoneCubicRoot ha hdisc d ↔ evalCubic a b c d y = 0 := by
  rw [eq_comm, monotoneCubicRoot_eq_iff]

/-- Expression of `Polynomial.monotoneCubicRoot` via the homogeneous ($d = 0$) order isomorphism:
$r_{a, b, c}(d) = \Phi_{a, b, c, 0}^{-1}(-d)$. -/
theorem monotoneCubicRoot_eq_symm_zero_neg {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d : ℝ) : monotoneCubicRoot ha hdisc d = (evalCubicOrderIso ha hdisc 0).symm (-d) := by
  rw [monotoneCubicRoot_eq_iff]
  have hshift (y : ℝ) : evalCubic a b c d y = evalCubic a b c 0 y + d := by
    simp only [evalCubic_apply]
    ring
  rw [hshift, evalCubic_evalCubicOrderIso_symm, neg_add_cancel]

/-- Two-sided inverse relation `monotoneCubicRoot ha hdisc (-evalCubic a b c 0 y) = y`. -/
@[grind =]
theorem monotoneCubicRoot_neg_evalCubic_zero {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (y : ℝ) : monotoneCubicRoot ha hdisc (-evalCubic a b c 0 y) = y := by
  rw [monotoneCubicRoot_eq_symm_zero_neg, neg_neg, evalCubicOrderIso_symm_evalCubic]

/-- For $a > 0$ and $b^2 \le 3 a c$ in $\mathbb{R}$, `Polynomial.cubicRootSet a b c d` is the
singleton `{monotoneCubicRoot ha hdisc d}`. -/
theorem cubicRootSet_eq_singleton_monotoneCubicRoot {a b c : ℝ} (ha : 0 < a)
    (hdisc : b ^ 2 ≤ 3 * a * c) (d : ℝ) :
    cubicRootSet a b c d = {monotoneCubicRoot ha hdisc d} := by
  ext y
  rw [cubicRootSet_def, Set.mem_ofPred_eq, Set.mem_singleton_iff, eq_monotoneCubicRoot_iff]

/-- Extended cardinality $\mathrm{encard} = 1$ of `Polynomial.cubicRootSet a b c d` when $a > 0$
and $b^2 \le 3 a c$. -/
theorem encard_cubicRootSet_eq_one_of_sq_le {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d : ℝ) : (cubicRootSet a b c d).encard = 1 := by
  rw [cubicRootSet_eq_singleton_monotoneCubicRoot ha hdisc d, Set.encard_singleton]

/-- Finite cardinality $\mathrm{ncard} = 1$ of `Polynomial.cubicRootSet a b c d` when $a > 0$ and
$b^2 \le 3 a c$. -/
theorem ncard_cubicRootSet_eq_one_of_sq_le {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    (d : ℝ) : (cubicRootSet a b c d).ncard = 1 := by
  rw [cubicRootSet_eq_singleton_monotoneCubicRoot ha hdisc d, Set.ncard_singleton]

/-- Upper order comparison with `Polynomial.monotoneCubicRoot`:
$y \le r_{a, b, c}(d) \iff a y^3 + b y^2 + c y + d \le 0$. -/
@[simp, grind =]
theorem le_monotoneCubicRoot_iff {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    {d y : ℝ} : y ≤ monotoneCubicRoot ha hdisc d ↔ evalCubic a b c d y ≤ 0 := by
  rw [monotoneCubicRoot_def, OrderIso.le_symm_apply, evalCubicOrderIso_apply]

/-- Lower order comparison with `Polynomial.monotoneCubicRoot`:
$r_{a, b, c}(d) \le y \iff 0 \le a y^3 + b y^2 + c y + d$. -/
@[simp, grind =]
theorem monotoneCubicRoot_le_iff {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    {d y : ℝ} : monotoneCubicRoot ha hdisc d ≤ y ↔ 0 ≤ evalCubic a b c d y := by
  rw [monotoneCubicRoot_def, OrderIso.symm_apply_le, evalCubicOrderIso_apply]

/-- Strict upper order comparison with `Polynomial.monotoneCubicRoot`:
$y < r_{a, b, c}(d) \iff a y^3 + b y^2 + c y + d < 0$. -/
@[simp, grind =]
theorem lt_monotoneCubicRoot_iff {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    {d y : ℝ} : y < monotoneCubicRoot ha hdisc d ↔ evalCubic a b c d y < 0 := by
  rw [monotoneCubicRoot_def, OrderIso.lt_symm_apply, evalCubicOrderIso_apply]

/-- Strict lower order comparison with `Polynomial.monotoneCubicRoot`:
$r_{a, b, c}(d) < y \iff 0 < a y^3 + b y^2 + c y + d$. -/
@[simp, grind =]
theorem monotoneCubicRoot_lt_iff {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c)
    {d y : ℝ} : monotoneCubicRoot ha hdisc d < y ↔ 0 < evalCubic a b c d y := by
  rw [monotoneCubicRoot_def, OrderIso.symm_apply_lt, evalCubicOrderIso_apply]

/-- The monotone cubic root functional $d \mapsto r_{a, b, c}(d)$ is strictly decreasing
(`StrictAnti`) on $\mathbb{R}$. -/
theorem strictAnti_monotoneCubicRoot {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c) :
    StrictAnti (monotoneCubicRoot ha hdisc) := by
  intro d₁ d₂ hd
  rw [monotoneCubicRoot_eq_symm_zero_neg, monotoneCubicRoot_eq_symm_zero_neg]
  exact (evalCubicOrderIso ha hdisc 0).symm.strictMono (neg_lt_neg hd)

/-- The monotone cubic root functional $d \mapsto r_{a, b, c}(d)$ is nonincreasing (`Antitone`) on
$\mathbb{R}$. -/
theorem antitone_monotoneCubicRoot {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c) :
    Antitone (monotoneCubicRoot ha hdisc) :=
  (strictAnti_monotoneCubicRoot ha hdisc).antitone

/-- The monotone cubic root functional $d \mapsto r_{a, b, c}(d)$ is bijective on $\mathbb{R}$. -/
theorem bijective_monotoneCubicRoot {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c) :
    Function.Bijective (monotoneCubicRoot ha hdisc) :=
  ⟨(strictAnti_monotoneCubicRoot ha hdisc).injective, fun y ↦
    ⟨-evalCubic a b c 0 y, monotoneCubicRoot_neg_evalCubic_zero ha hdisc y⟩⟩

/-- The monotone cubic root functional $d \mapsto r_{a, b, c}(d)$ is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_monotoneCubicRoot {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ 3 * a * c) :
    Continuous (monotoneCubicRoot ha hdisc) := by
  have heq : monotoneCubicRoot ha hdisc =
      fun d : ℝ ↦ (evalCubicOrderIso ha hdisc 0).symm (-d) := by
    ext d
    exact monotoneCubicRoot_eq_symm_zero_neg ha hdisc d
  rw [heq]
  exact (evalCubicOrderIso ha hdisc 0).symm.continuous.comp continuous_neg

/-- Odd symmetry of `Polynomial.monotoneCubicRoot` for depressed monotone cubics ($b = 0$):
$r_{a, 0, c}(-d) = -r_{a, 0, c}(d)$. -/
theorem monotoneCubicRoot_neg_of_zero_sq {a c : ℝ} (ha : 0 < a)
    (hdisc : (0 : ℝ) ^ 2 ≤ 3 * a * c) (d : ℝ) :
    monotoneCubicRoot ha hdisc (-d) = -monotoneCubicRoot ha hdisc d := by
  rw [monotoneCubicRoot_eq_iff]
  have hr := evalCubic_monotoneCubicRoot ha hdisc d
  simp only [evalCubic_apply] at hr ⊢
  linarith

/-- Vanishing at $d = 0$ of `Polynomial.monotoneCubicRoot` for depressed monotone cubics
($b = 0$). -/
@[simp, grind =]
theorem monotoneCubicRoot_zero_of_zero_sq {a c : ℝ} (ha : 0 < a)
    (hdisc : (0 : ℝ) ^ 2 ≤ 3 * a * c) :
    monotoneCubicRoot ha hdisc 0 = 0 := by
  have h := monotoneCubicRoot_neg_of_zero_sq ha hdisc 0
  rw [neg_zero] at h
  linarith

end OrderIsoHomeomorphAndRootInversion

section ConcreteWitnesses

/-- Concrete positive witness: the monotone real cubic $y^3 + y - 2 = 0$ has unique real root
`monotoneCubicRoot ... (-2) = 1`. -/
theorem monotoneCubicRoot_one_zero_one_neg_two :
    monotoneCubicRoot (a := 1) (b := 0) (c := 1) (by norm_num) (by norm_num) (-2) = 1 := by
  rw [monotoneCubicRoot_eq_iff]
  simp only [evalCubic_apply]
  norm_num

/-- Concrete singleton root-set witness: $\mathcal{Z}_3(1, 0, 1, -2) = \{1\}$ in $\mathbb{R}$. -/
theorem cubicRootSet_one_zero_one_neg_two :
    cubicRootSet (1 : ℝ) 0 1 (-2) = {1} := by
  rw [cubicRootSet_eq_singleton_monotoneCubicRoot (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ^ 2 ≤ 3 * 1 * 1) (-2), monotoneCubicRoot_one_zero_one_neg_two]

/-- Concrete negative witness: for every $d \in \mathbb{R}$, the real cubic
$y \mapsto y^3 - 3 y + d$ fails to be injective on $\mathbb{R}$. -/
theorem not_injective_evalCubic_one_zero_neg_three (d : ℝ) :
    ¬ Function.Injective (evalCubic (1 : ℝ) 0 (-3) d) :=
  not_injective_evalCubic_of_lt (by norm_num) (by norm_num) d

/-- Concrete three-root witness: $\mathcal{Z}_3(1, 0, -3, 0) = \{-\sqrt{3}, 0, \sqrt{3}\}$ in
$\mathbb{R}$, with $-\sqrt{3} < 0 < \sqrt{3}$. -/
theorem cubicRootSet_one_zero_neg_three_zero :
    cubicRootSet (1 : ℝ) 0 (-3) 0 = {-Real.sqrt 3, 0, Real.sqrt 3} ∧
      -Real.sqrt 3 < 0 ∧ (0 : ℝ) < Real.sqrt 3 := by
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, by linarith, hpos⟩
  ext y
  rw [mem_cubicRootSet_iff, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hfac : (1 : ℝ) * y ^ 3 + 0 * y ^ 2 + (-3) * y + 0 =
      y * (y + Real.sqrt 3) * (y - Real.sqrt 3) := by
    calc (1 : ℝ) * y ^ 3 + 0 * y ^ 2 + (-3) * y + 0
        = y * (y ^ 2 - 3) := by ring
      _ = y * (y ^ 2 - (Real.sqrt 3) ^ 2) := by rw [hsq]
      _ = y * (y + Real.sqrt 3) * (y - Real.sqrt 3) := by ring
  rw [hfac]
  constructor
  · intro hy
    rcases mul_eq_zero.mp hy with hy1 | hy2
    · rcases mul_eq_zero.mp hy1 with rfl | hy3
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> ring

end ConcreteWitnesses

end Polynomial
