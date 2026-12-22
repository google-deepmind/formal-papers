/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SchurConvex
public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Herfindahl–Hirschman Concentration Index, Tsallis Order-2 Entropy, and Schur Convexity

This module develops the mathematical theory of the Herfindahl–Hirschman concentration index
$H(p) = \sum_{x \in X} p(x)^2$, its normalized weight version
$H_{\mathrm{norm}}(w) = \sum_{x \in X} \bigl(w(x) / \sum_{y \in X} w(y)\bigr)^2$, and its
basis-point scaling $10000 \cdot H_{\mathrm{norm}}(w)$ over finite types `X : Type*`:

1. **Definitions and algebraic invariance**: `InformationTheory.herfindahlIndex`,
   `InformationTheory.marketShare`, `InformationTheory.normalizedHerfindahl`,
   `InformationTheory.basisPointsHerfindahl`, permutation invariance along equivalences,
   zero-sum scale invariance of `normalizedHerfindahl`, and evaluation on uniform and Dirac vectors.
2. **Exact Tsallis entropy of order 2 and variance decomposition**: the exact linear complementarity
   $H(p) = 1 - H_2(p)$ with order-$2$ Tsallis entropy (`InformationTheory.tsallisEntropy`), and
   the quadratic variance decomposition around the uniform distribution $|X|^{-1}$:
   $H(p) = |X|^{-1} + \sum_{x \in X} (p(x) - |X|^{-1})^2$.
3. **Sharp extremal bounds on probability distributions and the standard simplex**: sharp lower
   bound $|X|^{-1} \le H(p)$ and upper bound $H(p) \le 1$ on `ProbabilityTheory.IsProbDist p`
   and `Convexity.StdSimplex ℝ X`, with exact equality characterizations (uniform barycenter vs.
   Dirac vertices) and strict upper bound $H(p) < 1$ for full-support distributions on
   `[Nontrivial X]`.
4. **Strict Schur convexity and Robin Hood / Pigou–Dalton transfer monotonicity**: strict Schur
   convexity of `herfindahlIndex` on `Fin n → ℝ` via `Majorization.isStrictSchurConvexOn_sum_sq`,
   strict majorization monotonicity, the exact quadratic transfer identity
   $H(\mathrm{robinHood}(p, i, j, \delta)) = H(p) - 2\delta(p(i) - p(j) - \delta)$, and strict
   decrease under `TauCeti.IsAntitoneRobinHoodStep`.
5. **Slice and conditional concentration and uniform scaling ratio**: conditional slice
   distributions `InformationTheory.sliceDist`, slice Herfindahl index
   `InformationTheory.conditionalHerfindahl`, within-slice decomposition and coarse-graining
   aggregation bounds along fibers and product projections, product multiplicativity, and the
   uniform scaling ratio $H_{\mathrm{norm}}(\mathbf{1}_{X_2}) / H_{\mathrm{norm}}(\mathbf{1}_{X_1})
   = |X_1| / |X_2|$.
6. **Non-vacuity witnesses on `Fin 2` and `Fin 3`**: concrete strict-gap, majorization, uniform
   ratio, and basis-point witnesses.

## Main declarations

* `InformationTheory.herfindahlIndex`, `InformationTheory.marketShare`,
  `InformationTheory.normalizedHerfindahl`, `InformationTheory.basisPointsHerfindahl`
* `InformationTheory.herfindahlIndex_eq_one_sub_tsallisEntropy`,
  `InformationTheory.tsallisEntropy_two_eq_one_sub_herfindahlIndex`
* `InformationTheory.herfindahlIndex_eq_inv_card_add_sq_dev`
* `InformationTheory.inv_card_le_herfindahlIndex`,
  `InformationTheory.herfindahlIndex_eq_inv_card_iff`,
  `InformationTheory.herfindahlIndex_le_one`,
  `InformationTheory.herfindahlIndex_eq_one_iff`,
  `InformationTheory.herfindahlIndex_lt_one_of_nontrivial`
* `InformationTheory.isStrictSchurConvexOn_herfindahlIndex`,
  `InformationTheory.herfindahlIndex_lt_of_majorizedBy`,
  `InformationTheory.herfindahlIndex_lt_of_robinHood`
* `InformationTheory.sliceDist`, `InformationTheory.conditionalHerfindahl`,
  `InformationTheory.herfindahlIndex_eq_sum_fiber_mul_conditionalHerfindahl`,
  `InformationTheory.herfindahlIndex_le_herfindahlIndex_pushforward`,
  `InformationTheory.normalizedHerfindahl_uniform_ratio`
* `InformationTheory.exists_herfindahlIndex_strict_gap`

## Formalization notes

None.

## References

* Vikram Govindan, Wei Xie, *On the Stratification of Product Portfolios*, arXiv:2106.02917
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Function ProbabilityTheory Convexity TauCeti

namespace InformationTheory

/-! ### 1. Core Definitions and Algebraic API -/

section Definitions

variable {X Y : Type*}

/-- The unnormalized Herfindahl–Hirschman concentration index
$H(p) = \sum_{x \in X} p(x)^2$ of a real-valued vector $p : X \to \mathbb{R}$ on a finite type
$X$. -/
def herfindahlIndex [Fintype X] (p : X → ℝ) : ℝ :=
  ∑ x, p x ^ 2

/-- Definitional unfolding of `InformationTheory.herfindahlIndex`. -/
theorem herfindahlIndex_def [Fintype X] (p : X → ℝ) :
    herfindahlIndex p = ∑ x, p x ^ 2 := by
  rw [herfindahlIndex]

@[simp, grind =]
theorem herfindahlIndex_zero [Fintype X] :
    herfindahlIndex (0 : X → ℝ) = 0 := by
  simp [herfindahlIndex_def]

@[simp, grind =]
theorem herfindahlIndex_pi_single [Fintype X] [DecidableEq X] (a : X) :
    herfindahlIndex (Pi.single a (1 : ℝ)) = 1 := by
  rw [herfindahlIndex_def, Fintype.sum_eq_single a]
  · simp
  · intro x hx
    simp [hx]

@[simp, grind =]
theorem herfindahlIndex_neg [Fintype X] (p : X → ℝ) :
    herfindahlIndex (-p) = herfindahlIndex p := by
  simp [herfindahlIndex_def]

@[simp, grind =]
theorem herfindahlIndex_smul [Fintype X] (c : ℝ) (p : X → ℝ) :
    herfindahlIndex (c • p) = c ^ 2 * herfindahlIndex p := by
  simp only [herfindahlIndex_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

@[simp, grind =]
theorem herfindahlIndex_comp_equiv [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → ℝ) :
    herfindahlIndex (p ∘ e) = herfindahlIndex p := by
  rw [herfindahlIndex_def, herfindahlIndex_def]
  exact Equiv.sum_comp e fun y ↦ p y ^ 2

/-- The Herfindahl–Hirschman index of any real vector is nonnegative. -/
theorem herfindahlIndex_nonneg [Fintype X] (p : X → ℝ) :
    0 ≤ herfindahlIndex p := by
  rw [herfindahlIndex_def]
  exact Finset.sum_nonneg fun x _ ↦ sq_nonneg (p x)

/-- Herfindahl–Hirschman index of a constant vector $x \mapsto c$ on a finite type $X$. -/
theorem herfindahlIndex_const [Fintype X] (c : ℝ) :
    herfindahlIndex (fun _ : X ↦ c) = (Fintype.card X : ℝ) * c ^ 2 := by
  rw [herfindahlIndex_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Herfindahl–Hirschman index of the uniform distribution $x \mapsto |X|^{-1}$ on a nonempty
finite type $X$. -/
@[simp, grind =]
theorem herfindahlIndex_uniform [Fintype X] [Nonempty X] :
    herfindahlIndex (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) = (Fintype.card X : ℝ)⁻¹ := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [herfindahlIndex_const]
  field_simp [hcard]

/-- Normalized market-share vector $x \mapsto w(x) / \sum_{y \in X} w(y)$ associated to a
weight vector $w : X \to \mathbb{R}$. -/
def marketShare [Fintype X] (w : X → ℝ) (x : X) : ℝ :=
  w x / ∑ y, w y

/-- Definitional unfolding of `InformationTheory.marketShare`. -/
theorem marketShare_def [Fintype X] (w : X → ℝ) :
    marketShare w = fun x ↦ w x / ∑ y, w y := by
  funext x
  rw [marketShare]

/-- Pointwise evaluation of `InformationTheory.marketShare`. -/
@[simp, grind =]
theorem marketShare_apply [Fintype X] (w : X → ℝ) (x : X) :
    marketShare w x = w x / ∑ y, w y := by
  rw [marketShare]

/-- Market shares of the zero weight vector are zero. -/
theorem marketShare_zero [Fintype X] (x : X) :
    marketShare (0 : X → ℝ) x = 0 := by
  simp [marketShare_apply]

/-- Market shares of a nonnegative weight vector are nonnegative. -/
theorem marketShare_nonneg [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (x : X) :
    0 ≤ marketShare w x :=
  div_nonneg (hw x) (Finset.sum_nonneg fun y _ ↦ hw y)

/-- When the total weight $\sum_{y \in X} w(y)$ is nonzero, market shares sum to $1$. -/
theorem sum_marketShare_eq_one [Fintype X] {w : X → ℝ} (hw : ∑ y, w y ≠ 0) :
    ∑ x, marketShare w x = 1 := by
  simp only [marketShare_apply, ← Finset.sum_div, div_self hw]

/-- A nonnegative weight vector with nonzero total sum induces a probability distribution via
`InformationTheory.marketShare`. -/
theorem isProbDist_marketShare [Fintype X] {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hne : ∑ y, w y ≠ 0) :
    IsProbDist (marketShare w) :=
  isProbDist_iff.mpr ⟨marketShare_nonneg hw, sum_marketShare_eq_one hne⟩

/-- When $\sum_{y \in X} p(y) = 1$, `InformationTheory.marketShare p` coincides with $p$. -/
theorem marketShare_of_sum_eq_one [Fintype X] {p : X → ℝ} (hp : ∑ y, p y = 1) :
    marketShare p = p := by
  ext x
  simp [marketShare_apply, hp]

/-- The normalized Herfindahl–Hirschman index
$H_{\mathrm{norm}}(w) = \sum_{x \in X} \bigl(w(x) / \sum_{y \in X} w(y)\bigr)^2$ of a weight
vector $w : X \to \mathbb{R}$. -/
def normalizedHerfindahl [Fintype X] (w : X → ℝ) : ℝ :=
  ∑ x, (w x / ∑ y, w y) ^ 2

/-- Definitional unfolding of `InformationTheory.normalizedHerfindahl`. -/
theorem normalizedHerfindahl_def [Fintype X] (w : X → ℝ) :
    normalizedHerfindahl w = ∑ x, (w x / ∑ y, w y) ^ 2 := by
  rw [normalizedHerfindahl]

/-- `InformationTheory.normalizedHerfindahl w` equals `herfindahlIndex (marketShare w)`. -/
theorem normalizedHerfindahl_eq_herfindahlIndex_marketShare [Fintype X] (w : X → ℝ) :
    normalizedHerfindahl w = herfindahlIndex (marketShare w) := by
  simp only [normalizedHerfindahl_def, herfindahlIndex_def, marketShare_apply]

/-- `InformationTheory.normalizedHerfindahl w` factors as `herfindahlIndex w / (∑ y, w y) ^ 2`. -/
theorem normalizedHerfindahl_eq_herfindahlIndex_div [Fintype X] (w : X → ℝ) :
    normalizedHerfindahl w = herfindahlIndex w / (∑ y, w y) ^ 2 := by
  simp only [normalizedHerfindahl_def, herfindahlIndex_def, div_pow, ← Finset.sum_div]

@[simp, grind =]
theorem normalizedHerfindahl_zero [Fintype X] :
    normalizedHerfindahl (0 : X → ℝ) = 0 := by
  simp [normalizedHerfindahl_def]

@[simp, grind =]
theorem normalizedHerfindahl_pi_single [Fintype X] [DecidableEq X]
    (a : X) {c : ℝ} (hc : c ≠ 0) :
    normalizedHerfindahl (Pi.single a c) = 1 := by
  rw [normalizedHerfindahl_eq_herfindahlIndex_div, herfindahlIndex_def,
    Fintype.sum_eq_single a (fun x hx ↦ by simp [hx]),
    Fintype.sum_eq_single a (fun x hx ↦ by simp [hx])]
  simp [div_self (pow_ne_zero 2 hc)]

@[simp, grind =]
theorem normalizedHerfindahl_comp_equiv [Fintype X] [Fintype Y] (e : X ≃ Y) (w : Y → ℝ) :
    normalizedHerfindahl (w ∘ e) = normalizedHerfindahl w := by
  rw [normalizedHerfindahl_eq_herfindahlIndex_div, normalizedHerfindahl_eq_herfindahlIndex_div,
    herfindahlIndex_comp_equiv]
  simp only [Function.comp_apply, Equiv.sum_comp e w]

/-- Nonzero scaling invariance of `InformationTheory.normalizedHerfindahl`. -/
theorem normalizedHerfindahl_smul [Fintype X] {c : ℝ} (hc : c ≠ 0) (w : X → ℝ) :
    normalizedHerfindahl (c • w) = normalizedHerfindahl w := by
  simp only [normalizedHerfindahl_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    mul_div_mul_left _ _ hc]

/-- For unit-sum vectors $\sum_{y \in X} p(y) = 1$, `normalizedHerfindahl p` coincides with
`herfindahlIndex p`. -/
theorem normalizedHerfindahl_of_sum_eq_one [Fintype X] {p : X → ℝ} (hp : ∑ y, p y = 1) :
    normalizedHerfindahl p = herfindahlIndex p := by
  simp [normalizedHerfindahl_def, herfindahlIndex_def, hp]

/-- The normalized Herfindahl–Hirschman index is nonnegative. -/
theorem normalizedHerfindahl_nonneg [Fintype X] (w : X → ℝ) :
    0 ≤ normalizedHerfindahl w :=
  herfindahlIndex_nonneg (marketShare w)

/-- On a nonempty finite type $X$, any nonzero constant weight vector $x \mapsto c$ has
normalized Herfindahl index $|X|^{-1}$. -/
theorem normalizedHerfindahl_const [Fintype X] [Nonempty X] {c : ℝ} (hc : c ≠ 0) :
    normalizedHerfindahl (fun _ : X ↦ c) = (Fintype.card X : ℝ)⁻¹ := by
  rw [normalizedHerfindahl_eq_herfindahlIndex_div, herfindahlIndex_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_pow]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hcard, hc2]

/-- The basis-point Herfindahl–Hirschman index $10000 \cdot H_{\mathrm{norm}}(w)$ on the standard
$[0, 10000]$ scale. -/
def basisPointsHerfindahl [Fintype X] (w : X → ℝ) : ℝ :=
  10000 * normalizedHerfindahl w

/-- Definitional unfolding of `InformationTheory.basisPointsHerfindahl`. -/
theorem basisPointsHerfindahl_def [Fintype X] (w : X → ℝ) :
    basisPointsHerfindahl w = 10000 * normalizedHerfindahl w := by
  rw [basisPointsHerfindahl]

@[simp, grind =]
theorem basisPointsHerfindahl_zero [Fintype X] :
    basisPointsHerfindahl (0 : X → ℝ) = 0 := by
  simp [basisPointsHerfindahl_def]

@[simp, grind =]
theorem basisPointsHerfindahl_comp_equiv [Fintype X] [Fintype Y] (e : X ≃ Y) (w : Y → ℝ) :
    basisPointsHerfindahl (w ∘ e) = basisPointsHerfindahl w := by
  simp [basisPointsHerfindahl_def]

/-- Nonzero scaling invariance of `InformationTheory.basisPointsHerfindahl`. -/
theorem basisPointsHerfindahl_smul [Fintype X] {c : ℝ} (hc : c ≠ 0) (w : X → ℝ) :
    basisPointsHerfindahl (c • w) = basisPointsHerfindahl w := by
  simp [basisPointsHerfindahl_def, normalizedHerfindahl_smul hc]

/-- The basis-point Herfindahl–Hirschman index is nonnegative. -/
theorem basisPointsHerfindahl_nonneg [Fintype X] (w : X → ℝ) :
    0 ≤ basisPointsHerfindahl w :=
  mul_nonneg (by norm_num) (normalizedHerfindahl_nonneg w)

/-- On a nonempty finite type $X$, any nonzero constant weight vector $x \mapsto c$ has
basis-point Herfindahl index $10000 / |X|$. -/
theorem basisPointsHerfindahl_const [Fintype X] [Nonempty X] {c : ℝ} (hc : c ≠ 0) :
    basisPointsHerfindahl (fun _ : X ↦ c) = 10000 / (Fintype.card X : ℝ) := by
  rw [basisPointsHerfindahl_def, normalizedHerfindahl_const hc, div_eq_mul_inv]

end Definitions

/-! ### 2. Exact Tsallis Order-2 Connection and Variance Decomposition -/

section TsallisAndVariance

variable {X : Type*}

/-- Exact complementarity between `InformationTheory.herfindahlIndex` and order-$2$ Tsallis
entropy `InformationTheory.tsallisEntropy 2 p`: $H(p) = 1 - H_2(p)$. -/
theorem herfindahlIndex_eq_one_sub_tsallisEntropy [Fintype X] (p : X → ℝ) :
    herfindahlIndex p = 1 - tsallisEntropy 2 p := by
  rw [tsallisEntropy_of_ne_one (by norm_num), herfindahlIndex_def]
  have hpow : ∑ x : X, (p x) ^ (2 : ℝ) = ∑ x : X, p x ^ 2 :=
    Finset.sum_congr rfl fun x _ ↦ Real.rpow_two (p x)
  rw [hpow]
  ring

/-- Order-$2$ Tsallis entropy equals $1 - H(p)$ (`1 - herfindahlIndex p`). -/
theorem tsallisEntropy_two_eq_one_sub_herfindahlIndex [Fintype X] (p : X → ℝ) :
    tsallisEntropy 2 p = 1 - herfindahlIndex p := by
  linarith [herfindahlIndex_eq_one_sub_tsallisEntropy p]

/-- Sum identity $H(p) + H_2(p) = 1$ relating the Herfindahl–Hirschman index and order-$2$
Tsallis entropy. -/
theorem herfindahlIndex_add_tsallisEntropy_two [Fintype X] (p : X → ℝ) :
    herfindahlIndex p + tsallisEntropy 2 p = 1 := by
  linarith [herfindahlIndex_eq_one_sub_tsallisEntropy p]

/-- **Variance decomposition around the uniform distribution**: for every real vector
$p : X \to \mathbb{R}$ with $\sum_{x \in X} p(x) = 1$ on a nonempty finite type $X$,
$H(p) = |X|^{-1} + \sum_{x \in X} (p(x) - |X|^{-1})^2$. -/
theorem herfindahlIndex_eq_inv_card_add_sq_dev [Fintype X] [Nonempty X]
    {p : X → ℝ} (hp : ∑ x, p x = 1) :
    herfindahlIndex p = (Fintype.card X : ℝ)⁻¹ + ∑ x, (p x - (Fintype.card X : ℝ)⁻¹) ^ 2 := by
  set c : ℝ := (Fintype.card X : ℝ)⁻¹
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hhc : (Fintype.card X : ℝ) * c = 1 := mul_inv_cancel₀ hcard
  have hexp : ∑ x : X, (p x - c) ^ 2 =
      (∑ x : X, p x ^ 2) - 2 * c * (∑ x : X, p x) + (Fintype.card X : ℝ) * c ^ 2 := by
    have hterm : ∀ x : X, (p x - c) ^ 2 = p x ^ 2 - 2 * c * p x + c ^ 2 := fun x ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [herfindahlIndex_def, hexp, hp, mul_one,
    show (Fintype.card X : ℝ) * c ^ 2 = ((Fintype.card X : ℝ) * c) * c by ring, hhc, one_mul]
  ring

/-- Variance decomposition for `InformationTheory.normalizedHerfindahl` around $|X|^{-1}$ when
$\sum_{y \in X} w(y) \ne 0$. -/
theorem normalizedHerfindahl_eq_inv_card_add_sq_dev [Fintype X] [Nonempty X]
    {w : X → ℝ} (hw : ∑ y, w y ≠ 0) :
    normalizedHerfindahl w =
      (Fintype.card X : ℝ)⁻¹ + ∑ x, (marketShare w x - (Fintype.card X : ℝ)⁻¹) ^ 2 := by
  rw [normalizedHerfindahl_eq_herfindahlIndex_marketShare]
  exact herfindahlIndex_eq_inv_card_add_sq_dev (sum_marketShare_eq_one hw)

/-- Variance decomposition for the weight vector of any element of `Convexity.StdSimplex ℝ X`. -/
theorem herfindahlIndex_stdSimplex_eq_inv_card_add_sq_dev [Fintype X]
    (t : Convexity.StdSimplex ℝ X) :
    herfindahlIndex (t.weights : X → ℝ) =
      (Fintype.card X : ℝ)⁻¹ + ∑ x, (t.weights x - (Fintype.card X : ℝ)⁻¹) ^ 2 := by
  have _ : Nonempty X := t.nonempty
  exact herfindahlIndex_eq_inv_card_add_sq_dev t.total_of_fintype

end TsallisAndVariance

/-! ### 3. Sharp Extremal Bounds on Probability Distributions and the Standard Simplex -/

section ExtremalBounds

variable {X : Type*}

/-- **Uniform lower bound for unit-sum vectors**: on a nonempty finite type $X$, every real vector
$p : X \to \mathbb{R}$ with $\sum_{x \in X} p(x) = 1$ satisfies $|X|^{-1} \le H(p)$. -/
theorem inv_card_le_herfindahlIndex_of_sum_eq_one [Fintype X] [Nonempty X]
    {p : X → ℝ} (hp : ∑ x, p x = 1) :
    (Fintype.card X : ℝ)⁻¹ ≤ herfindahlIndex p := by
  rw [herfindahlIndex_eq_inv_card_add_sq_dev hp]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ ↦ sq_nonneg _)

/-- **Rigidity in the uniform lower bound for unit-sum vectors**: $H(p) = |X|^{-1}$ if and only
if $p(x) = |X|^{-1}$ for every $x \in X$. -/
theorem herfindahlIndex_eq_inv_card_iff_of_sum_eq_one [Fintype X] [Nonempty X]
    {p : X → ℝ} (hp : ∑ x, p x = 1) :
    herfindahlIndex p = (Fintype.card X : ℝ)⁻¹ ↔ ∀ x : X, p x = (Fintype.card X : ℝ)⁻¹ := by
  rw [herfindahlIndex_eq_inv_card_add_sq_dev hp, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ sq_nonneg _]
  refine forall_congr' fun x ↦ ?_
  simp [sub_eq_zero]

/-- **Sharp uniform lower bound on `ProbabilityTheory.IsProbDist`**: every finite probability
distribution $p$ on $X$ satisfies $|X|^{-1} \le H(p)$. -/
theorem inv_card_le_herfindahlIndex [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    (Fintype.card X : ℝ)⁻¹ ≤ herfindahlIndex p := by
  have _ : Nonempty X := hp.nonempty
  exact inv_card_le_herfindahlIndex_of_sum_eq_one hp.sum_eq_one

/-- **Rigidity of the lower bound on `ProbabilityTheory.IsProbDist`**: $H(p) = |X|^{-1}$ if and
only if $p$ is the uniform distribution $x \mapsto |X|^{-1}$. -/
theorem herfindahlIndex_eq_inv_card_iff [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    herfindahlIndex p = (Fintype.card X : ℝ)⁻¹ ↔ ∀ x : X, p x = (Fintype.card X : ℝ)⁻¹ := by
  have _ : Nonempty X := hp.nonempty
  exact herfindahlIndex_eq_inv_card_iff_of_sum_eq_one hp.sum_eq_one

/-- **Sharp Dirac upper bound on `ProbabilityTheory.IsProbDist`**: every finite probability
distribution $p$ on $X$ satisfies $H(p) \le 1$. -/
theorem herfindahlIndex_le_one [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    herfindahlIndex p ≤ 1 := by
  rw [herfindahlIndex_def, ← hp.sum_eq_one]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hx0 : 0 ≤ p x := hp.nonneg x
  have hx1 : p x ≤ 1 := hp.le_one x
  nlinarith

/-- **Rigidity of the upper bound on `ProbabilityTheory.IsProbDist`**: $H(p) = 1$ if and only if
some coordinate attains mass $1$ (i.e., $p$ is a Dirac point mass). -/
theorem herfindahlIndex_eq_one_iff [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    herfindahlIndex p = 1 ↔ ∃ x₀ : X, p x₀ = 1 := by
  constructor
  · intro h1
    have hsub : ∑ x : X, (p x - p x ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hp.sum_eq_one, ← herfindahlIndex_def, h1, sub_self]
    have hnonneg : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ p x - p x ^ 2 := fun x _ ↦ by
      have hx0 := hp.nonneg x
      have hx1 := hp.le_one x
      nlinarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsub
    obtain ⟨x₀, hx₀⟩ := hp.exists_pos
    have hfac : p x₀ * (1 - p x₀) = 0 := by
      linarith [hzero x₀ (Finset.mem_univ x₀)]
    rcases mul_eq_zero.mp hfac with h0 | h1'
    · linarith
    · exact ⟨x₀, by linarith⟩
  · rintro ⟨x₀, hx₀⟩
    classical
    have hother : ∀ x : X, x ≠ x₀ → p x = 0 := by
      intro x hne
      have hsum2 : p x₀ + p x ≤ ∑ y : X, p y := by
        have hsub : ({x₀, x} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hp.nonneg y
        rwa [Finset.sum_pair hne.symm] at hle
      linarith [hp.sum_eq_one, hp.nonneg x]
    rw [herfindahlIndex_def, Fintype.sum_eq_single x₀]
    · simp [hx₀]
    · intro x hx
      simp [hother x hx]

/-- **Dirac `Pi.single` characterization of $H(p) = 1$** for a finite probability
distribution. -/
theorem herfindahlIndex_eq_one_iff_eq_pi_single [Fintype X] [DecidableEq X]
    {p : X → ℝ} (hp : IsProbDist p) :
    herfindahlIndex p = 1 ↔ ∃ x₀ : X, p = Pi.single x₀ 1 := by
  rw [herfindahlIndex_eq_one_iff hp]
  refine exists_congr fun x₀ ↦ ⟨fun hx₀ ↦ ?_, fun h ↦ by simp [h]⟩
  ext x
  rcases eq_or_ne x x₀ with rfl | hne
  · simp [hx₀]
  · have hsum2 : p x₀ + p x ≤ ∑ y : X, p y := by
      have hsub : ({x₀, x} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hp.nonneg y
      rwa [Finset.sum_pair hne.symm] at hle
    have hpx : p x = 0 := by linarith [hp.sum_eq_one, hp.nonneg x]
    simp [hne, hpx]

/-- Characterization of strict upper bound $H(p) < 1$ on `ProbabilityTheory.IsProbDist`:
$H(p) < 1$ if and only if $p(x) < 1$ for every $x \in X$. -/
theorem herfindahlIndex_lt_one_iff [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    herfindahlIndex p < 1 ↔ ∀ x : X, p x < 1 := by
  rw [lt_iff_le_and_ne, and_iff_right (herfindahlIndex_le_one hp), ne_eq,
    herfindahlIndex_eq_one_iff hp, not_exists]
  refine forall_congr' fun x ↦ ⟨fun hne ↦ lt_of_le_of_ne (hp.le_one x) hne, fun hlt ↦ hlt.ne⟩

/-- On a nontrivial finite type $X$, every strictly positive probability distribution satisfies
$H(p) < 1$. -/
theorem herfindahlIndex_lt_one_of_nontrivial [Fintype X] [Nontrivial X]
    {p : X → ℝ} (hp : IsProbDist p) (hpos : ∀ x : X, 0 < p x) :
    herfindahlIndex p < 1 := by
  rw [herfindahlIndex_lt_one_iff hp]
  intro x
  obtain ⟨y, hyx⟩ := exists_ne x
  classical
  have hsub : ({x, y} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ hp.nonneg z
  rw [Finset.sum_pair hyx.symm, hp.sum_eq_one] at hle
  linarith [hpos y]

/-- On a nontrivial finite type $X$, the uniform distribution satisfies $H(\bar{p}_X) < 1$. -/
theorem herfindahlIndex_uniform_lt_one_of_nontrivial [Fintype X] [Nontrivial X] :
    herfindahlIndex (fun _ : X ↦ (Fintype.card X : ℝ)⁻¹) < 1 := by
  rw [herfindahlIndex_uniform]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr Fintype.one_lt_card)

/-- Sharp uniform lower bound on `Convexity.StdSimplex ℝ X`. -/
theorem inv_card_le_herfindahlIndex_stdSimplex [Fintype X] (t : Convexity.StdSimplex ℝ X) :
    (Fintype.card X : ℝ)⁻¹ ≤ herfindahlIndex (t.weights : X → ℝ) :=
  inv_card_le_herfindahlIndex (isProbDist_weights t)

/-- Rigidity of the uniform lower bound on `Convexity.StdSimplex ℝ X`: equality holds if and
only if `t = Convexity.StdSimplex.barycenter`. -/
theorem herfindahlIndex_stdSimplex_eq_inv_card_iff [Fintype X] [Nonempty X]
    (t : Convexity.StdSimplex ℝ X) :
    herfindahlIndex (t.weights : X → ℝ) = (Fintype.card X : ℝ)⁻¹ ↔
      t = Convexity.StdSimplex.barycenter := by
  rw [herfindahlIndex_eq_inv_card_iff (isProbDist_weights t)]
  refine ⟨fun h ↦ Convexity.StdSimplex.ext (Finsupp.ext fun x ↦ ?_), fun h x ↦ ?_⟩
  · rw [h, Convexity.StdSimplex.weights_barycenter_apply]
  · rw [h, Convexity.StdSimplex.weights_barycenter_apply]

/-- Sharp Dirac upper bound on `Convexity.StdSimplex ℝ X`. -/
theorem herfindahlIndex_stdSimplex_le_one [Fintype X] (t : Convexity.StdSimplex ℝ X) :
    herfindahlIndex (t.weights : X → ℝ) ≤ 1 :=
  herfindahlIndex_le_one (isProbDist_weights t)

/-- Rigidity of the upper bound on `Convexity.StdSimplex ℝ X`: equality holds if and only if
`t` is a Dirac vertex `Convexity.StdSimplex.single x₀`. -/
theorem herfindahlIndex_stdSimplex_eq_one_iff [Fintype X] (t : Convexity.StdSimplex ℝ X) :
    herfindahlIndex (t.weights : X → ℝ) = 1 ↔ ∃ x₀ : X, t = Convexity.StdSimplex.single x₀ := by
  rw [herfindahlIndex_eq_one_iff (isProbDist_weights t)]
  classical
  refine exists_congr fun x₀ ↦
    ⟨fun hx₀ ↦ Convexity.StdSimplex.ext (Finsupp.ext fun x ↦ ?_), fun h ↦ ?_⟩
  · rcases eq_or_ne x x₀ with rfl | hne
    · simp [hx₀]
    · have hp := isProbDist_weights t
      have hsum2 : t.weights x₀ + t.weights x ≤ ∑ y : X, t.weights y := by
        have hsub : ({x₀, x} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hp.nonneg y
        rwa [Finset.sum_pair hne.symm] at hle
      have htx : t.weights x = 0 := by linarith [hp.sum_eq_one, hp.nonneg x]
      simp [hne, htx]
  · simp [h]

/-- On a nontrivial finite type $X$, any point of `Convexity.StdSimplex ℝ X` with strictly
positive weights satisfies $H(t) < 1$. -/
theorem herfindahlIndex_stdSimplex_lt_one_of_nontrivial [Fintype X] [Nontrivial X]
    (t : Convexity.StdSimplex ℝ X) (hpos : ∀ x : X, 0 < t.weights x) :
    herfindahlIndex (t.weights : X → ℝ) < 1 :=
  herfindahlIndex_lt_one_of_nontrivial (isProbDist_weights t) hpos

/-- Sharp uniform lower bound on `InformationTheory.normalizedHerfindahl` for any weight vector
with nonzero total sum $\sum_{y \in X} w(y) \ne 0$. -/
theorem inv_card_le_normalizedHerfindahl [Fintype X] [Nonempty X]
    {w : X → ℝ} (hw : ∑ y, w y ≠ 0) :
    (Fintype.card X : ℝ)⁻¹ ≤ normalizedHerfindahl w := by
  rw [normalizedHerfindahl_eq_herfindahlIndex_marketShare]
  exact inv_card_le_herfindahlIndex_of_sum_eq_one (sum_marketShare_eq_one hw)

/-- Rigidity of the uniform lower bound for `InformationTheory.normalizedHerfindahl`: when
$\sum_{y \in X} w(y) \ne 0$, $H_{\mathrm{norm}}(w) = |X|^{-1}$ if and only if $w$ is constant. -/
theorem normalizedHerfindahl_eq_inv_card_iff [Fintype X] [Nonempty X]
    {w : X → ℝ} (hw : ∑ y, w y ≠ 0) :
    normalizedHerfindahl w = (Fintype.card X : ℝ)⁻¹ ↔
      ∀ x : X, w x = (∑ y, w y) / Fintype.card X := by
  rw [normalizedHerfindahl_eq_herfindahlIndex_marketShare,
    herfindahlIndex_eq_inv_card_iff_of_sum_eq_one (sum_marketShare_eq_one hw)]
  have hcard : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine forall_congr' fun x ↦ ?_
  rw [marketShare_apply]
  constructor <;> intro h <;> field_simp [hw, hcard] at h ⊢ <;> linarith

/-- Sharp upper bound $H_{\mathrm{norm}}(w) \le 1$ for any nonnegative weight vector $w$. -/
theorem normalizedHerfindahl_le_one [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    normalizedHerfindahl w ≤ 1 := by
  by_cases hsum : ∑ y, w y = 0
  · simp [normalizedHerfindahl_def, hsum]
  · rw [normalizedHerfindahl_eq_herfindahlIndex_marketShare]
    exact herfindahlIndex_le_one (isProbDist_marketShare hw hsum)

/-- Sharp upper bound $10000 \cdot H_{\mathrm{norm}}(w) \le 10000$ for any nonnegative weight
vector $w$. -/
theorem basisPointsHerfindahl_le_ten_thousand [Fintype X] {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    basisPointsHerfindahl w ≤ 10000 := by
  rw [basisPointsHerfindahl_def]
  linarith [normalizedHerfindahl_le_one hw]

end ExtremalBounds

/-! ### 4. Strict Schur Convexity and Robin Hood / Pigou–Dalton Transfer Monotonicity -/

section SchurAndRobinHood

/-- **Strict Schur convexity of the Herfindahl–Hirschman index**: for every $n \in \mathbb{N}$,
`p ↦ herfindahlIndex p` is strictly Schur convex on `Set.univ : Set (Fin n → ℝ)`. -/
theorem isStrictSchurConvexOn_herfindahlIndex (n : ℕ) :
    Majorization.IsStrictSchurConvexOn Set.univ (fun p : Fin n → ℝ ↦ herfindahlIndex p) := by
  simpa only [herfindahlIndex_def] using Majorization.isStrictSchurConvexOn_sum_sq (n := n)

/-- Schur convexity of `p ↦ herfindahlIndex p` on `Set.univ : Set (Fin n → ℝ)`. -/
theorem isSchurConvexOn_herfindahlIndex (n : ℕ) :
    Majorization.IsSchurConvexOn Set.univ (fun p : Fin n → ℝ ↦ herfindahlIndex p) :=
  (isStrictSchurConvexOn_herfindahlIndex n).isSchurConvexOn

/-- Weak majorization monotonicity: if $p \prec q$, then $H(p) \le H(q)$. -/
theorem herfindahlIndex_le_of_majorizedBy {n : ℕ} {p q : Fin n → ℝ}
    (h : TauCeti.MajorizedBy p q) :
    herfindahlIndex p ≤ herfindahlIndex q :=
  (Majorization.isSchurConvexOn_iff _ _).mp
    (isSchurConvexOn_herfindahlIndex n) (Set.mem_univ p) (Set.mem_univ q) h

/-- **Strict majorization monotonicity**: if $p \prec q$ and $p$ is not a permutation of $q$,
then $H(p) < H(q)$. -/
theorem herfindahlIndex_lt_of_majorizedBy {n : ℕ} {p q : Fin n → ℝ}
    (h : TauCeti.MajorizedBy p q) (hperm : ¬ ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ) :
    herfindahlIndex p < herfindahlIndex q :=
  ((Majorization.isStrictSchurConvexOn_iff _ _).mp
    (isStrictSchurConvexOn_herfindahlIndex n)).2 (Set.mem_univ p) (Set.mem_univ q) h hperm

/-- **Strict majorization monotonicity for sorted tuples**: if $p$ and $q$ are antitone,
$p \prec q$, and $p \ne q$, then $H(p) < H(q)$. -/
theorem herfindahlIndex_lt_of_majorizedBy_of_antitone {n : ℕ} {p q : Fin n → ℝ}
    (hp : Antitone p) (hq : Antitone q) (h : TauCeti.MajorizedBy p q) (hpq : p ≠ q) :
    herfindahlIndex p < herfindahlIndex q := by
  refine herfindahlIndex_lt_of_majorizedBy h fun hperm ↦ hpq ?_
  rw [← TauCeti.decSort_eq_iff_exists_perm, TauCeti.decSort_eq_self_of_antitone hp,
    TauCeti.decSort_eq_self_of_antitone hq] at hperm
  exact hperm

/-- **Exact quadratic transfer identity**: for distinct indices $i \ne j$ and any transfer
amount $\delta \in \mathbb{R}$,
$H(\mathrm{robinHood}(p, i, j, \delta)) = H(p) - 2\delta\bigl(p(i) - p(j) - \delta\bigr)$. -/
theorem herfindahlIndex_robinHood {X : Type*} [Fintype X] [DecidableEq X]
    (p : X → ℝ) {i j : X} (hij : i ≠ j) (δ : ℝ) :
    herfindahlIndex (TauCeti.robinHood p i j δ) =
      herfindahlIndex p - 2 * δ * (p i - p j - δ) := by
  let q : X → ℝ := TauCeti.robinHood p i j δ
  have hmem_j : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit : ∀ f : X → ℝ,
      ∑ k : X, f k = f i + (f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k) := by
    intro f
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f hmem_j]
  have htail : ∑ k ∈ (Finset.univ.erase i).erase j, q k ^ 2 =
      ∑ k ∈ (Finset.univ.erase i).erase j, p k ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    dsimp only [q]
    rw [TauCeti.robinHood_apply_of_ne p hki hkj]
  rw [herfindahlIndex_def, herfindahlIndex_def, hsplit (fun k ↦ q k ^ 2),
    hsplit (fun k ↦ p k ^ 2), htail]
  have hqi : q i = p i - δ := TauCeti.robinHood_apply_left p hij δ
  have hqj : q j = p j + δ := TauCeti.robinHood_apply_right p hij δ
  rw [hqi, hqj]
  ring

/-- **Pigou–Dalton / Robin Hood strict decrease**: transferring a positive amount
$0 < \delta < p(i) - p(j)$ from coordinate $i$ to coordinate $j$ strictly decreases $H(p)$. -/
theorem herfindahlIndex_robinHood_lt {X : Type*} [Fintype X] [DecidableEq X]
    {p : X → ℝ} {i j : X} (hij : i ≠ j) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < p i - p j) :
    herfindahlIndex (TauCeti.robinHood p i j δ) < herfindahlIndex p := by
  rw [herfindahlIndex_robinHood p hij δ]
  have hgap : 0 < p i - p j - δ := sub_pos.mpr hδ1
  nlinarith

/-- **Pigou–Dalton / Robin Hood weak decrease**: transferring $0 \le \delta \le p(i) - p(j)$
from coordinate $i$ to coordinate $j$ does not increase $H(p)$. -/
theorem herfindahlIndex_robinHood_le {X : Type*} [Fintype X] [DecidableEq X]
    {p : X → ℝ} {i j : X} (hij : i ≠ j) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ p i - p j) :
    herfindahlIndex (TauCeti.robinHood p i j δ) ≤ herfindahlIndex p := by
  rw [herfindahlIndex_robinHood p hij δ]
  have hgap : 0 ≤ p i - p j - δ := sub_nonneg.mpr hδ1
  nlinarith

private lemma robinHood_zero_eq {X : Type*} [DecidableEq X] (u : X → ℝ) (i j : X) :
    TauCeti.robinHood u i j 0 = u := by
  ext k
  rcases eq_or_ne i j with rfl | hij
  · simp
  · by_cases hki : k = i
    · rw [hki, TauCeti.robinHood_apply_left u hij, sub_zero]
    · by_cases hkj : k = j
      · rw [hkj, TauCeti.robinHood_apply_right u hij, add_zero]
      · rw [TauCeti.robinHood_apply_of_ne u hki hkj]

/-- **Strict decrease along an antitone Robin Hood step**: if `u` transitions to `v ≠ u` via
`TauCeti.IsAntitoneRobinHoodStep u v`, then $H(v) < H(u)$. -/
theorem herfindahlIndex_lt_of_robinHood {n : ℕ} {u v : Fin n → ℝ}
    (hstep : TauCeti.IsAntitoneRobinHoodStep u v) (hne : u ≠ v) :
    herfindahlIndex v < herfindahlIndex u := by
  rcases TauCeti.isAntitoneRobinHoodStep_iff.mp hstep with
    ⟨_, hv, i, j, δ, hij, hδ0, _, rfl⟩
  have hne_ij : i ≠ j := hij.ne
  have hδpos : 0 < δ := lt_of_le_of_ne hδ0 fun h0 ↦ hne (by rw [← h0, robinHood_zero_eq])
  have hv_le : u j + δ ≤ u i - δ := by
    have h := hv hij.le
    rwa [TauCeti.robinHood_apply_left u hne_ij, TauCeti.robinHood_apply_right u hne_ij] at h
  exact herfindahlIndex_robinHood_lt hne_ij hδpos (by linarith)

/-- **Strict decrease along a monotone Robin Hood step**: if `u` transitions to `v ≠ u` via
`TauCeti.IsMonotoneRobinHoodStep u v`, then $H(v) < H(u)$. -/
theorem herfindahlIndex_lt_of_isMonotoneRobinHoodStep {n : ℕ} {u v : Fin n → ℝ}
    (hstep : TauCeti.IsMonotoneRobinHoodStep u v) (hne : u ≠ v) :
    herfindahlIndex v < herfindahlIndex u := by
  have hstep' : TauCeti.IsMonotoneRobinHoodStep
      ((u ∘ Fin.rev) ∘ Fin.rev) ((v ∘ Fin.rev) ∘ Fin.rev) := by
    have hu : (u ∘ Fin.rev) ∘ Fin.rev = u := by ext k; simp
    have hv : (v ∘ Fin.rev) ∘ Fin.rev = v := by ext k; simp
    rwa [hu, hv]
  have hanti : TauCeti.IsAntitoneRobinHoodStep (u ∘ Fin.rev) (v ∘ Fin.rev) :=
    TauCeti.isAntitoneRobinHoodStep_iff_monotone_rev.mpr hstep'
  have hne_rev : u ∘ Fin.rev ≠ v ∘ Fin.rev :=
    fun h ↦ hne (funext fun k ↦ by simpa using congr_fun h k.rev)
  have hlt := herfindahlIndex_lt_of_robinHood hanti hne_rev
  have hu_eq : herfindahlIndex (u ∘ Fin.rev) = herfindahlIndex u :=
    herfindahlIndex_comp_equiv Fin.revPerm u
  have hv_eq : herfindahlIndex (v ∘ Fin.rev) = herfindahlIndex v :=
    herfindahlIndex_comp_equiv Fin.revPerm v
  linarith

end SchurAndRobinHood

/-! ### 5. Slice / Conditional Concentration and Uniform Scaling Ratio -/

section SliceAndRatio

variable {X Y : Type*}

/-- Conditional distribution $x \mapsto w(x) / \sum_{y \in S} w(y)$ obtained by restricting a
weight vector $w : X \to \mathbb{R}$ to a finite subset (slice) $S \subseteq X$. -/
def sliceDist (w : X → ℝ) (S : Finset X) (x : S) : ℝ :=
  w x.val / ∑ y ∈ S, w y

/-- Definitional unfolding of `InformationTheory.sliceDist`. -/
theorem sliceDist_def (w : X → ℝ) (S : Finset X) :
    sliceDist w S = fun x : S ↦ w x.val / ∑ y ∈ S, w y := by
  funext x
  rw [sliceDist]

/-- Pointwise evaluation of `InformationTheory.sliceDist`. -/
@[simp, grind =]
theorem sliceDist_apply (w : X → ℝ) (S : Finset X) (x : S) :
    sliceDist w S x = w x.val / ∑ y ∈ S, w y := by
  rw [sliceDist]

/-- When $w$ is nonnegative on $S$ with nonzero slice sum, `InformationTheory.sliceDist w S` is
a probability distribution on $S$. -/
theorem isProbDist_sliceDist {w : X → ℝ} {S : Finset X}
    (hw : ∀ x ∈ S, 0 ≤ w x) (hsum : ∑ y ∈ S, w y ≠ 0) :
    IsProbDist (sliceDist w S) := by
  rw [isProbDist_iff]
  have hsum_sub : ∑ x : S, w x.val = ∑ x ∈ S, w x := Finset.sum_coe_sort S w
  refine ⟨fun x ↦ div_nonneg (hw x.val x.property) (Finset.sum_nonneg hw), ?_⟩
  simp only [sliceDist_apply, ← Finset.sum_div, hsum_sub, div_self hsum]

/-- Conditional (within-slice) normalized Herfindahl index on a subset $S \subseteq X$:
$H_{\mathrm{norm}}(w|_S) = \sum_{x \in S} \bigl(w(x) / \sum_{y \in S} w(y)\bigr)^2$. -/
def conditionalHerfindahl (w : X → ℝ) (S : Finset X) : ℝ :=
  normalizedHerfindahl (fun x : S ↦ w x.val)

/-- Definitional unfolding of `InformationTheory.conditionalHerfindahl`. -/
theorem conditionalHerfindahl_def (w : X → ℝ) (S : Finset X) :
    conditionalHerfindahl w S = normalizedHerfindahl (fun x : S ↦ w x.val) := by
  rw [conditionalHerfindahl]

/-- `InformationTheory.conditionalHerfindahl w S` equals `herfindahlIndex (sliceDist w S)`. -/
theorem conditionalHerfindahl_eq_herfindahlIndex_sliceDist (w : X → ℝ) (S : Finset X) :
    conditionalHerfindahl w S = herfindahlIndex (sliceDist w S) := by
  simp only [conditionalHerfindahl_def, normalizedHerfindahl_def, herfindahlIndex_def,
    sliceDist_apply, Finset.sum_coe_sort S w]

/-- Rational form `conditionalHerfindahl w S = (∑ x ∈ S, w x ^ 2) / (∑ y ∈ S, w y) ^ 2`. -/
theorem conditionalHerfindahl_eq_sum_div (w : X → ℝ) (S : Finset X) :
    conditionalHerfindahl w S = (∑ x ∈ S, w x ^ 2) / (∑ y ∈ S, w y) ^ 2 := by
  rw [conditionalHerfindahl_def, normalizedHerfindahl_eq_herfindahlIndex_div, herfindahlIndex_def]
  simp only [Finset.sum_coe_sort S (fun x ↦ w x ^ 2), Finset.sum_coe_sort S w]

@[simp, grind =]
theorem conditionalHerfindahl_empty (w : X → ℝ) :
    conditionalHerfindahl w ∅ = 0 := by
  simp [conditionalHerfindahl_eq_sum_div]

@[simp, grind =]
theorem conditionalHerfindahl_univ [Fintype X] (w : X → ℝ) :
    conditionalHerfindahl w Finset.univ = normalizedHerfindahl w := by
  simp [conditionalHerfindahl_eq_sum_div, normalizedHerfindahl_eq_herfindahlIndex_div,
    herfindahlIndex_def]

/-- Sharp uniform lower bound $|S|^{-1} \le H_{\mathrm{norm}}(w|_S)$ on any nonempty slice $S$
with nonzero slice sum. -/
theorem inv_card_le_conditionalHerfindahl
    {w : X → ℝ} {S : Finset X} (hS : S.Nonempty) (hw : ∑ y ∈ S, w y ≠ 0) :
    (S.card : ℝ)⁻¹ ≤ conditionalHerfindahl w S := by
  have _ : Nonempty S := hS.coe_sort
  have hle := inv_card_le_normalizedHerfindahl (w := fun x : S ↦ w x.val)
    (by rwa [Finset.sum_coe_sort S w])
  simpa [conditionalHerfindahl_def, Fintype.card_coe] using hle

/-- Sharp upper bound $H_{\mathrm{norm}}(w|_S) \le 1$ on any slice $S$ where $w$ is
nonnegative. -/
theorem conditionalHerfindahl_le_one
    {w : X → ℝ} {S : Finset X} (hw : ∀ x ∈ S, 0 ≤ w x) :
    conditionalHerfindahl w S ≤ 1 := by
  rw [conditionalHerfindahl_def]
  exact normalizedHerfindahl_le_one fun x ↦ hw x.val x.property

/-- Quadratic slice Cauchy–Schwarz lower bound: for any nonempty finite subset $S \subseteq X$
and any $w : X \to \mathbb{R}$, $\bigl(\sum_{x \in S} w(x)\bigr)^2 / |S| \le
\sum_{x \in S} w(x)^2$. -/
theorem sq_sum_div_card_le_sum_sq_slice {w : X → ℝ} {S : Finset X} (hS : S.Nonempty) :
    (∑ x ∈ S, w x) ^ 2 / (S.card : ℝ) ≤ ∑ x ∈ S, w x ^ 2 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  set c : ℝ := (∑ y ∈ S, w y) / (S.card : ℝ)
  have hsq : 0 ≤ ∑ x ∈ S, (w x - c) ^ 2 := Finset.sum_nonneg fun x _ ↦ sq_nonneg _
  have hexp : ∑ x ∈ S, (w x - c) ^ 2 =
      (∑ x ∈ S, w x ^ 2) - 2 * c * (∑ x ∈ S, w x) + (S.card : ℝ) * c ^ 2 := by
    have hterm : ∀ x : X, (w x - c) ^ 2 = w x ^ 2 - 2 * c * w x + c ^ 2 := fun x ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
  have hid : 2 * c * (∑ x ∈ S, w x) - (S.card : ℝ) * c ^ 2 =
      (∑ x ∈ S, w x) ^ 2 / (S.card : ℝ) := by
    dsimp only [c]
    field_simp [hcard]
    ring
  linarith

/-- Quadratic slice aggregation upper bound: for any finite subset $S \subseteq X$ on which
$w \ge 0$, $\sum_{x \in S} w(x)^2 \le \bigl(\sum_{x \in S} w(x)\bigr)^2$. -/
theorem sum_sq_slice_le_sq_sum {w : X → ℝ} {S : Finset X} (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∑ x ∈ S, w x ^ 2 ≤ (∑ x ∈ S, w x) ^ 2 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hw_a : 0 ≤ w a := hw a (Finset.mem_cons_self a s)
    have hw_s : ∀ x ∈ s, 0 ≤ w x := fun x hx ↦ hw x (Finset.mem_cons_of_mem hx)
    have hsum_s : 0 ≤ ∑ x ∈ s, w x := Finset.sum_nonneg hw_s
    rw [Finset.sum_cons, Finset.sum_cons, add_sq]
    nlinarith [ih hw_s, mul_nonneg hw_a hsum_s]

/-- **Within-slice decomposition along a fiber map**: for any map $f : X \to Y$ between finite
types and any nonnegative weight vector $w : X \to \mathbb{R}$,
$H(w) = \sum_{y \in Y} W_y^2 \, H_{\mathrm{norm}}(w|_{f^{-1}(y)})$ where
$W_y = \sum_{f(x) = y} w(x)$. -/
theorem herfindahlIndex_eq_sum_fiber_mul_conditionalHerfindahl
    [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    herfindahlIndex w =
      ∑ y : Y, (∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), w x) ^ 2 *
        conditionalHerfindahl w (Finset.univ.filter (fun x ↦ f x = y)) := by
  have hfib : (∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), w x ^ 2) =
      ∑ x : X, w x ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ w x ^ 2)
  rw [herfindahlIndex_def, ← hfib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  set S : Finset X := Finset.univ.filter (fun x ↦ f x = y)
  rw [conditionalHerfindahl_eq_sum_div]
  by_cases hsum : ∑ x ∈ S, w x = 0
  · have hzero : ∀ x ∈ S, w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hw x).mp hsum
    have hsq : ∑ x ∈ S, w x ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [hzero x hx]
    rw [hsum, hsq]
    ring
  · rw [mul_div_cancel₀ _ (pow_ne_zero 2 hsum)]

/-- **Coarse-graining / aggregation monotonicity**: aggregating nonnegative weights along any
map $f : X \to Y$ does not decrease the unnormalized Herfindahl–Hirschman index. -/
theorem herfindahlIndex_le_herfindahlIndex_pushforward
    [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    herfindahlIndex w ≤
      herfindahlIndex (fun y : Y ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), w x) := by
  rw [herfindahlIndex_eq_sum_fiber_mul_conditionalHerfindahl f hw, herfindahlIndex_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hle := conditionalHerfindahl_le_one (w := w)
    (S := Finset.univ.filter (fun x ↦ f x = y)) (fun x _ ↦ hw x)
  nlinarith [sq_nonneg (∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), w x)]

/-- **Normalized coarse-graining monotonicity**: aggregating nonnegative weights along any map
$f : X \to Y$ does not decrease `InformationTheory.normalizedHerfindahl`. -/
theorem normalizedHerfindahl_le_normalizedHerfindahl_pushforward
    [Fintype X] [Fintype Y] [DecidableEq Y] (f : X → Y) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) :
    normalizedHerfindahl w ≤
      normalizedHerfindahl (fun y : Y ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), w x) := by
  rw [normalizedHerfindahl_eq_herfindahlIndex_div, normalizedHerfindahl_eq_herfindahlIndex_div]
  have hsum : (∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x ↦ f x = y), w x) = ∑ x : X, w x :=
    Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) w
  rw [hsum]
  exact div_le_div_of_nonneg_right (herfindahlIndex_le_herfindahlIndex_pushforward f hw)
    (sq_nonneg _)

/-- **Product multiplicativity**: on a product type $X_1 \times X_2$, the Herfindahl–Hirschman
index of a product weight $(x_1, x_2) \mapsto p_1(x_1) p_2(x_2)$ factors as
$H(p_1) \cdot H(p_2)$. -/
theorem herfindahlIndex_prod_mul {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    herfindahlIndex (fun z : X₁ × X₂ ↦ p₁ z.1 * p₂ z.2) =
      herfindahlIndex p₁ * herfindahlIndex p₂ := by
  simp only [herfindahlIndex_def, Fintype.sum_prod_type, mul_pow, Finset.sum_mul_sum]

/-- **Normalized product multiplicativity**: on a product type $X_1 \times X_2$,
$H_{\mathrm{norm}}(w_1 \otimes w_2) = H_{\mathrm{norm}}(w_1) \cdot H_{\mathrm{norm}}(w_2)$. -/
theorem normalizedHerfindahl_prod_mul {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    (w₁ : X₁ → ℝ) (w₂ : X₂ → ℝ) :
    normalizedHerfindahl (fun z : X₁ × X₂ ↦ w₁ z.1 * w₂ z.2) =
      normalizedHerfindahl w₁ * normalizedHerfindahl w₂ := by
  rw [normalizedHerfindahl_eq_herfindahlIndex_div, normalizedHerfindahl_eq_herfindahlIndex_div,
    normalizedHerfindahl_eq_herfindahlIndex_div, herfindahlIndex_prod_mul, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, mul_pow, div_mul_div_comm]

/-- **Product-slice lower bound**: for any $p : X_1 \times X_2 \to \mathbb{R}$ with `[Nonempty X₂]`,
$|X_2|^{-1} H(p_1) \le H(p)$ where $p_1(x_1) = \sum_{x_2 \in X_2} p(x_1, x_2)$ is the first
marginal. -/
theorem inv_card_mul_herfindahlIndex_fst_le {X₁ X₂ : Type*}
    [Fintype X₁] [Fintype X₂] [Nonempty X₂] (p : X₁ × X₂ → ℝ) :
    (Fintype.card X₂ : ℝ)⁻¹ * herfindahlIndex (fun x₁ : X₁ ↦ ∑ x₂ : X₂, p (x₁, x₂)) ≤
      herfindahlIndex p := by
  rw [herfindahlIndex_def, herfindahlIndex_def, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun x₁ _ ↦ ?_
  rw [inv_mul_eq_div]
  exact sq_sum_div_card_le_sum_sq_slice Finset.univ_nonempty

/-- **Product-slice upper bound**: for any nonnegative $p : X_1 \times X_2 \to \mathbb{R}$,
$H(p) \le H(p_1)$ where $p_1(x_1) = \sum_{x_2 \in X_2} p(x_1, x_2)$ is the first marginal. -/
theorem herfindahlIndex_le_herfindahlIndex_fst {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂]
    {p : X₁ × X₂ → ℝ} (hp : ∀ z, 0 ≤ p z) :
    herfindahlIndex p ≤ herfindahlIndex (fun x₁ : X₁ ↦ ∑ x₂ : X₂, p (x₁, x₂)) := by
  rw [herfindahlIndex_def, herfindahlIndex_def, Fintype.sum_prod_type]
  exact Finset.sum_le_sum fun x₁ _ ↦ sum_sq_slice_le_sq_sum fun x₂ _ ↦ hp (x₁, x₂)

/-- **Uniform scaling ratio**: for any two nonempty finite types $X_1, X_2$ and nonzero
constants $c_1, c_2 \ne 0$, the ratio of normalized uniform Herfindahl indices satisfies
$H_2 / H_1 = |X_1| / |X_2|$. -/
theorem normalizedHerfindahl_uniform_ratio {X₁ X₂ : Type*}
    [Fintype X₁] [Nonempty X₁] [Fintype X₂] [Nonempty X₂]
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    normalizedHerfindahl (fun _ : X₂ ↦ c₂) / normalizedHerfindahl (fun _ : X₁ ↦ c₁) =
      (Fintype.card X₁ : ℝ) / (Fintype.card X₂ : ℝ) := by
  rw [normalizedHerfindahl_const hc₂, normalizedHerfindahl_const hc₁, inv_div_inv]

/-- **Unit-weight uniform scaling ratio**: for any two nonempty finite types $X_1, X_2$,
$H_{\mathrm{norm}}(\mathbf{1}_{X_2}) / H_{\mathrm{norm}}(\mathbf{1}_{X_1}) = |X_1| / |X_2|$. -/
theorem normalizedHerfindahl_one_ratio {X₁ X₂ : Type*}
    [Fintype X₁] [Nonempty X₁] [Fintype X₂] [Nonempty X₂] :
    normalizedHerfindahl (fun _ : X₂ ↦ (1 : ℝ)) /
      normalizedHerfindahl (fun _ : X₁ ↦ (1 : ℝ)) =
      (Fintype.card X₁ : ℝ) / (Fintype.card X₂ : ℝ) :=
  normalizedHerfindahl_uniform_ratio one_ne_zero one_ne_zero

/-- **Slice uniform scaling ratio**: for any two nonempty finite slices $S_1 \subseteq X_1$ and
$S_2 \subseteq X_2$ with nonzero constant weights $c_1, c_2 \ne 0$,
$H_{\mathrm{norm}}(c_2|_{S_2}) / H_{\mathrm{norm}}(c_1|_{S_1}) = |S_1| / |S_2|$. -/
theorem conditionalHerfindahl_uniform_ratio {X₁ X₂ : Type*} {S₁ : Finset X₁} {S₂ : Finset X₂}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    conditionalHerfindahl (fun _ : X₂ ↦ c₂) S₂ /
      conditionalHerfindahl (fun _ : X₁ ↦ c₁) S₁ =
      (S₁.card : ℝ) / (S₂.card : ℝ) := by
  have _ : Nonempty S₁ := hS₁.coe_sort
  have _ : Nonempty S₂ := hS₂.coe_sort
  rw [conditionalHerfindahl_def, conditionalHerfindahl_def,
    normalizedHerfindahl_const (X := S₂) hc₂, normalizedHerfindahl_const (X := S₁) hc₁,
    inv_div_inv, Fintype.card_coe, Fintype.card_coe]

end SliceAndRatio

/-! ### 6. Concrete Non-Vacuity Witnesses on `Fin 2` and `Fin 3` -/

section Witnesses

/-- Uniform binary distribution `(1/2, 1/2)` on `Fin 2` attains $H(p) = 1/2$. -/
theorem herfindahlIndex_uniform_fin_two :
    herfindahlIndex (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) = 1 / 2 := by
  rw [herfindahlIndex_def, Fin.sum_univ_two]
  norm_num

/-- Uniform ternary distribution `(1/3, 1/3, 1/3)` on `Fin 3` attains $H(p) = 1/3$. -/
theorem herfindahlIndex_uniform_fin_three :
    herfindahlIndex (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) = 1 / 3 := by
  rw [herfindahlIndex_def, Fin.sum_univ_three]
  norm_num

/-- Dirac vertex `Pi.single 0 1` on `Fin 2` attains $H(p) = 1$. -/
theorem herfindahlIndex_pi_single_fin_two :
    herfindahlIndex (Pi.single (0 : Fin 2) (1 : ℝ)) = 1 :=
  herfindahlIndex_pi_single 0

/-- Non-vacuity strict-gap witness on `Fin 2`: `![3/4, 1/4]` is a probability distribution with
$1/2 < H(p) = 5/8 < 1$. -/
theorem exists_herfindahlIndex_strict_gap_fin_two :
    ∃ p : Fin 2 → ℝ, IsProbDist p ∧
      (Fintype.card (Fin 2) : ℝ)⁻¹ < herfindahlIndex p ∧ herfindahlIndex p < 1 := by
  refine ⟨![(3 / 4 : ℝ), 1 / 4], isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_two]
    norm_num
  · rw [herfindahlIndex_def, Fin.sum_univ_two]
    norm_num
  · rw [herfindahlIndex_def, Fin.sum_univ_two]
    norm_num

/-- Non-vacuity strict-gap witness on `Fin 3`: `![1/2, 1/3, 1/6]` is a probability distribution
with $1/3 < H(p) = 7/18 < 1$. -/
theorem exists_herfindahlIndex_strict_gap :
    ∃ p : Fin 3 → ℝ, IsProbDist p ∧
      (Fintype.card (Fin 3) : ℝ)⁻¹ < herfindahlIndex p ∧ herfindahlIndex p < 1 := by
  refine ⟨![(1 / 2 : ℝ), 1 / 3, 1 / 6], isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · rw [Fin.sum_univ_three]
    norm_num
  · rw [herfindahlIndex_def, Fin.sum_univ_three]
    norm_num
  · rw [herfindahlIndex_def, Fin.sum_univ_three]
    norm_num

/-- Non-vacuity majorization gap witness on `Fin 3`: `![1/2, 1/3, 1/6] ≺ ![2/3, 1/6, 1/6]`
via a Robin Hood transfer, with $H(p) = 7/18 < 1/2 = H(q)$. -/
theorem exists_herfindahlIndex_majorization_gap_fin_three :
    ∃ p q : Fin 3 → ℝ, IsProbDist p ∧ IsProbDist q ∧
      TauCeti.MajorizedBy p q ∧ herfindahlIndex p < herfindahlIndex q := by
  refine ⟨![(1 / 2 : ℝ), 1 / 3, 1 / 6], ![(2 / 3 : ℝ), 1 / 6, 1 / 6], ?_, ?_, ?_, ?_⟩
  · exact isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_three]; norm_num⟩
  · exact isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_three]; norm_num⟩
  · rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
    refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_,
      by rw [Fin.sum_univ_three, Fin.sum_univ_three]; norm_num⟩
    have hdec_p : TauCeti.decSort ![(1 / 2 : ℝ), 1 / 3, 1 / 6] = ![1 / 2, 1 / 3, 1 / 6] :=
      TauCeti.decSort_eq_self_of_antitone fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
    have hdec_q : TauCeti.decSort ![(2 / 3 : ℝ), 1 / 6, 1 / 6] = ![2 / 3, 1 / 6, 1 / 6] :=
      TauCeti.decSort_eq_self_of_antitone fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
    rw [hdec_p, hdec_q]
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
    · obtain rfl : k = 0 := by omega
      simp
    · rw [TauCeti.prefixSum_succ (by norm_num), TauCeti.prefixSum_succ (by norm_num),
        TauCeti.prefixSum_zero]
      norm_num
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with rfl | hk2
      · rw [TauCeti.prefixSum_succ (by norm_num), TauCeti.prefixSum_succ (by norm_num),
          TauCeti.prefixSum_succ (by norm_num), TauCeti.prefixSum_succ (by norm_num),
          TauCeti.prefixSum_zero]
        norm_num
      · rw [TauCeti.prefixSum_of_le hk2, TauCeti.prefixSum_of_le hk2,
          Fin.sum_univ_three, Fin.sum_univ_three]
        norm_num
  · rw [herfindahlIndex_def, herfindahlIndex_def, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num

/-- Concrete uniform scaling ratio check between `Fin 3` and `Fin 2`:
$H_{\mathrm{norm}}(\mathbf{1}_{\mathrm{Fin}\,3}) / H_{\mathrm{norm}}(\mathbf{1}_{\mathrm{Fin}\,2})
= 2 / 3$. -/
theorem normalizedHerfindahl_uniform_ratio_fin_two_fin_three :
    normalizedHerfindahl (fun _ : Fin 3 ↦ (1 : ℝ)) /
      normalizedHerfindahl (fun _ : Fin 2 ↦ (1 : ℝ)) = 2 / 3 := by
  rw [normalizedHerfindahl_one_ratio]
  norm_num

/-- Classic three-firm market share witness `(50, 30, 20)` with basis-point HHI $3800$. -/
theorem basisPointsHerfindahl_fin_three_witness :
    basisPointsHerfindahl ![(50 : ℝ), 30, 20] = 3800 := by
  rw [basisPointsHerfindahl_def, normalizedHerfindahl_def, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num

end Witnesses

end InformationTheory
