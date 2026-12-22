/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SignRegularity.Ostrowski
public import Mathlib.Analysis.Convex.Function
public import Mathlib.RingTheory.Algebraic.Defs

import PaperLib.FieldTheory.RatFunc.Derivative
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Non-Symmetric $t$-Convexity, Rational Equivalences, and Transcendental Counterexamples

This module introduces non-symmetric $t$-convexity, $t$-convexity, non-symmetric $t$-affinity,
and $t$-affinity for real-valued functions on $\mathbb{R}$, establishes their elementary algebraic
and affine-invariance properties, proves the equivalences between $\frac{1}{2}$-convexity,
non-symmetric $\frac{1}{2}$-convexity, $\frac{1}{3}$-convexity, and Jensen midconvexity (Kuhn
1984; Házy and Páles 2004), and proves Lewicki and Olbryś's theorem (2014, Example 3.1) that for
every transcendental $t \in \mathbb{R}$ over $\mathbb{Q}$, there exists a non-symmetric
$t$-convex function $f : \mathbb{R} \to \mathbb{R}$ that is not $t$-convex. All results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Real.NonSymmTConvex`: non-symmetric $t$-convexity
  $f(t x + (1 - t) y) \le t f(x) + (1 - t) f(y)$ for $x \le y$.
* `Real.TConvex`: $t$-convexity $f(t x + (1 - t) y) \le t f(x) + (1 - t) f(y)$ for all
  $x, y \in \mathbb{R}$.
* `Real.NonSymmTAffine`, `Real.TAffine`: non-symmetric $t$-affinity and $t$-affinity on
  $\mathbb{R}$.

## Main results

* `Real.nonSymmTConvex_def`, `Real.nonSymmTConvex_iff`, `Real.tConvex_def`, `Real.tConvex_iff`,
  `Real.nonSymmTAffine_def`, `Real.nonSymmTAffine_iff`, `Real.tAffine_def`, `Real.tAffine_iff`:
  definitional and inequality/equality characterizations of non-symmetric and symmetric
  $t$-convexity and $t$-affinity.
* `Real.TConvex.nonSymmTConvex`, `Real.TAffine.tConvex`, `Real.NonSymmTAffine.nonSymmTConvex`,
  `ConvexOn.tConvex`: implications from `ConvexOn` and $t$-affinity to $t$-convexity and
  non-symmetric $t$-convexity.
* `Real.NonSymmTConvex.add`, `Real.NonSymmTConvex.const_mul`, `Real.NonSymmTConvex.add_affine`,
  `Real.NonSymmTConvex.comp_affine`, `Real.NonSymmTConvex.comp_neg`,
  `Real.nonSymmTConvex_one_sub_iff_comp_neg`, `Real.TConvex.comp_neg`,
  `Real.tConvex_one_sub_iff_comp_neg`: algebraic closure, affine invariance, and reflection
  symmetry around $\frac{1}{2}$.
* `Real.tConvex_half_iff_nonSymmTConvex_half`, `Real.tConvex_half_iff_isMidConvex`,
  `Real.nonSymmTConvex_half_iff_isMidConvex`, `Real.tConvex_one_third_iff_isMidConvex`:
  equivalences among $\frac{1}{2}$-convexity, non-symmetric $\frac{1}{2}$-convexity,
  $\frac{1}{3}$-convexity, and `Real.IsMidConvex`.
* `Real.exists_nonSymmTConvex_not_tConvex_of_transcendental`: Lewicki and Olbryś's
  transcendental counterexample via $\mathbb{Q}(t)$-derivations on $\mathbb{R}$.
* `Real.nonSymmTConvex_id`, `Real.tConvex_sq`, `Real.not_nonSymmTConvex_neg_sq`:
  concrete examples and counterexamples.

## References

* Lewicki and Olbryś (2014), Example 3.1, transcendental counterexample for non-symmetric
  $t$-convexity.
* N. Kuhn, *A Note on t-Convex Functions*, International Series of Numerical Mathematics,
  Birkhäuser Basel, 1984, pp. 269–276, `doi:10.1007/978-3-0348-6259-2_25`.
* A. Házy and Z. Páles, *On Approximately Midconvex Functions*, Bull. London Math. Soc. **36**
  (2004), no. 3, 339–350, `doi:10.1112/s0024609303002807`.
* A. Azócar, J. Giménez, K. Nikodem, and J. L. Sánchez, *On strongly midconvex functions*,
  Opuscula Mathematica (2011), 15–26, `doi:10.7494/opmath.2011.31.1.15`.
* C. P. Niculescu and L.-E. Persson, *Convex Functions and Their Applications*, Springer, 2018,
  `doi:10.1007/978-3-319-78337-6`.
* D. S. Mitrinović, J. E. Pečarić, and A. M. Fink, *Classical and New Inequalities in Analysis*,
  Springer, 1993, `doi:10.1007/978-94-017-1043-5`.
* J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer, 2001,
  `doi:10.1007/978-3-642-56468-0`.
* Paolo Leonetti, *On non-symmetric $t$-convexity*, arXiv:2608.00067 (2026) (source licensed
  under CC0 1.0).

## Tags

non-symmetric t-convexity, t-convexity, midconvexity, Jensen convexity, transcendental
-/

public section

open scoped Polynomial

namespace Real

/-! ### Definitions and Elementary Closure Properties -/

/-- A function `f : ℝ → ℝ` is *non-symmetric `t`-convex* if
`f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y` for all `x ≤ y`. -/
@[expose] def NonSymmTConvex (t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ≤ y → f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y

/-- Definitional equality for `Real.NonSymmTConvex`. -/
theorem nonSymmTConvex_def (t : ℝ) (f : ℝ → ℝ) :
    NonSymmTConvex t f =
      ∀ ⦃x y : ℝ⦄, x ≤ y → f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y :=
  rfl

/-- Inequality characterization of `Real.NonSymmTConvex`. -/
theorem nonSymmTConvex_iff {t : ℝ} {f : ℝ → ℝ} :
    NonSymmTConvex t f ↔
      ∀ ⦃x y : ℝ⦄, x ≤ y → f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is *`t`-convex* if
`f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y` for all `x, y : ℝ`. -/
@[expose] def TConvex (t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y

/-- Definitional equality for `Real.TConvex`. -/
theorem tConvex_def (t : ℝ) (f : ℝ → ℝ) :
    TConvex t f = ∀ x y : ℝ, f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y :=
  rfl

/-- Inequality characterization of `Real.TConvex`. -/
theorem tConvex_iff {t : ℝ} {f : ℝ → ℝ} :
    TConvex t f ↔ ∀ x y : ℝ, f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is *non-symmetric `t`-affine* if
`f (t * x + (1 - t) * y) = t * f x + (1 - t) * f y` for all `x ≤ y`. -/
@[expose] def NonSymmTAffine (t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ≤ y → f (t * x + (1 - t) * y) = t * f x + (1 - t) * f y

/-- Definitional equality for `Real.NonSymmTAffine`. -/
theorem nonSymmTAffine_def (t : ℝ) (f : ℝ → ℝ) :
    NonSymmTAffine t f =
      ∀ ⦃x y : ℝ⦄, x ≤ y → f (t * x + (1 - t) * y) = t * f x + (1 - t) * f y :=
  rfl

/-- Equality characterization of `Real.NonSymmTAffine`. -/
theorem nonSymmTAffine_iff {t : ℝ} {f : ℝ → ℝ} :
    NonSymmTAffine t f ↔
      ∀ ⦃x y : ℝ⦄, x ≤ y → f (t * x + (1 - t) * y) = t * f x + (1 - t) * f y :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is *`t`-affine* if
`f (t * x + (1 - t) * y) = t * f x + (1 - t) * f y` for all `x, y : ℝ`. -/
@[expose] def TAffine (t : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (t * x + (1 - t) * y) = t * f x + (1 - t) * f y

/-- Definitional equality for `Real.TAffine`. -/
theorem tAffine_def (t : ℝ) (f : ℝ → ℝ) :
    TAffine t f = ∀ x y : ℝ, f (t * x + (1 - t) * y) = t * f x + (1 - t) * f y :=
  rfl

/-- Equality characterization of `Real.TAffine`. -/
theorem tAffine_iff {t : ℝ} {f : ℝ → ℝ} :
    TAffine t f ↔ ∀ x y : ℝ, f (t * x + (1 - t) * y) = t * f x + (1 - t) * f y :=
  Iff.rfl

/-- Every `t`-convex function is non-symmetric `t`-convex. -/
theorem TConvex.nonSymmTConvex {t : ℝ} {f : ℝ → ℝ} (hf : TConvex t f) :
    NonSymmTConvex t f := fun x y _ ↦ hf x y

/-- Every `t`-affine function is `t`-convex. -/
theorem TAffine.tConvex {t : ℝ} {f : ℝ → ℝ} (hf : TAffine t f) : TConvex t f :=
  fun x y ↦ (hf x y).le

/-- Every non-symmetric `t`-affine function is non-symmetric `t`-convex. -/
theorem NonSymmTAffine.nonSymmTConvex {t : ℝ} {f : ℝ → ℝ} (hf : NonSymmTAffine t f) :
    NonSymmTConvex t f := fun _ _ hxy ↦ (hf hxy).le

/-- Every `ℝ`-convex function on `Set.univ` is `t`-convex for every `t ∈ [0, 1]`. -/
theorem _root_.ConvexOn.tConvex {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : TConvex t f := fun x y ↦ by
  have h := @hf.2 x (Set.mem_univ x) y (Set.mem_univ y) t (1 - t) ht0 (sub_nonneg.mpr ht1)
    (add_sub_cancel t 1)
  simpa only [smul_eq_mul] using h

/-- Pointwise sums of non-symmetric `t`-convex functions are non-symmetric `t`-convex. -/
theorem NonSymmTConvex.add {t : ℝ} {f g : ℝ → ℝ} (hf : NonSymmTConvex t f)
    (hg : NonSymmTConvex t g) : NonSymmTConvex t (fun x ↦ f x + g x) := fun _ _ hxy ↦ by
  have h1 := hf hxy
  have h2 := hg hxy
  linarith

/-- Nonnegative scalar multiples of non-symmetric `t`-convex functions are non-symmetric
`t`-convex. -/
theorem NonSymmTConvex.const_mul {t c : ℝ} (hc : 0 ≤ c) {f : ℝ → ℝ}
    (hf : NonSymmTConvex t f) : NonSymmTConvex t (fun x ↦ c * f x) := fun _ _ hxy ↦ by
  have h := mul_le_mul_of_nonneg_left (hf hxy) hc
  linarith

/-- Adding an affine function `x ↦ a * x + b` preserves non-symmetric `t`-convexity. -/
theorem NonSymmTConvex.add_affine {t a b : ℝ} {f : ℝ → ℝ} (hf : NonSymmTConvex t f) :
    NonSymmTConvex t (fun x ↦ f x + (a * x + b)) := fun x y hxy ↦ by
  have h := hf hxy
  linarith

/-- Precomposing a non-symmetric `t`-convex function with a nondecreasing affine map
`x ↦ a + d * x` (`0 ≤ d`) preserves non-symmetric `t`-convexity. -/
theorem NonSymmTConvex.comp_affine {t a d : ℝ} (hd : 0 ≤ d) {f : ℝ → ℝ}
    (hf : NonSymmTConvex t f) : NonSymmTConvex t (fun x ↦ f (a + d * x)) := fun x y hxy ↦ by
  have hxy' : a + d * x ≤ a + d * y := by nlinarith
  have h := hf hxy'
  have harg : t * (a + d * x) + (1 - t) * (a + d * y) = a + d * (t * x + (1 - t) * y) := by ring
  rwa [harg] at h

/-- Reflection `x ↦ f (-x)` turns non-symmetric `t`-convexity into non-symmetric
`(1 - t)`-convexity. -/
theorem NonSymmTConvex.comp_neg {t : ℝ} {f : ℝ → ℝ} (hf : NonSymmTConvex t f) :
    NonSymmTConvex (1 - t) (fun x ↦ f (-x)) := fun x y hxy ↦ by
  have h := hf (neg_le_neg hxy)
  have harg : t * -y + (1 - t) * -x = -((1 - t) * x + (1 - (1 - t)) * y) := by ring
  rw [harg] at h
  linarith

/-- `f` is non-symmetric `(1 - t)`-convex if and only if `x ↦ f (-x)` is non-symmetric
`t`-convex. -/
theorem nonSymmTConvex_one_sub_iff_comp_neg {t : ℝ} {f : ℝ → ℝ} :
    NonSymmTConvex (1 - t) f ↔ NonSymmTConvex t (fun x ↦ f (-x)) := by
  refine ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
  · simpa only [sub_sub_cancel] using hf.comp_neg
  · simpa only [neg_neg] using hg.comp_neg

/-- Reflection `x ↦ f (-x)` turns `t`-convexity into `(1 - t)`-convexity. -/
theorem TConvex.comp_neg {t : ℝ} {f : ℝ → ℝ} (hf : TConvex t f) :
    TConvex (1 - t) (fun x ↦ f (-x)) := fun x y ↦ by
  have h := hf (-y) (-x)
  have harg : t * -y + (1 - t) * -x = -((1 - t) * x + (1 - (1 - t)) * y) := by ring
  rw [harg] at h
  linarith

/-- `f` is `(1 - t)`-convex if and only if `x ↦ f (-x)` is `t`-convex. -/
theorem tConvex_one_sub_iff_comp_neg {t : ℝ} {f : ℝ → ℝ} :
    TConvex (1 - t) f ↔ TConvex t (fun x ↦ f (-x)) := by
  refine ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
  · simpa only [sub_sub_cancel] using hf.comp_neg
  · simpa only [neg_neg] using hg.comp_neg

/-! ### Rational `t`-Convexity Equivalences at `t = 1/2` and `t = 1/3` -/

/-- A function `f : ℝ → ℝ` is `(1 / 2)`-convex if and only if it is non-symmetric
`(1 / 2)`-convex. -/
theorem tConvex_half_iff_nonSymmTConvex_half {f : ℝ → ℝ} :
    TConvex (1 / 2) f ↔ NonSymmTConvex (1 / 2) f := by
  refine ⟨TConvex.nonSymmTConvex, fun hf x y ↦ ?_⟩
  rcases le_total x y with hxy | hyx
  · exact hf hxy
  · have h := hf hyx
    have harg : (1 / 2 : ℝ) * y + (1 - 1 / 2) * x = (1 / 2) * x + (1 - 1 / 2) * y := by ring
    rw [harg] at h
    linarith

/-- A function `f : ℝ → ℝ` is `(1 / 2)`-convex if and only if it is midconvex
(`Real.IsMidConvex`). -/
theorem tConvex_half_iff_isMidConvex {f : ℝ → ℝ} :
    TConvex (1 / 2) f ↔ IsMidConvex f := by
  rw [tConvex_iff, isMidConvex_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h x y
    have harg : (1 / 2 : ℝ) * x + (1 - 1 / 2) * y = (x + y) / 2 := by ring
    rw [harg] at hxy
    linarith
  · have hxy := h x y
    have harg : (1 / 2 : ℝ) * x + (1 - 1 / 2) * y = (x + y) / 2 := by ring
    rw [harg]
    linarith

/-- A function `f : ℝ → ℝ` is non-symmetric `(1 / 2)`-convex if and only if it is midconvex. -/
theorem nonSymmTConvex_half_iff_isMidConvex {f : ℝ → ℝ} :
    NonSymmTConvex (1 / 2) f ↔ IsMidConvex f :=
  tConvex_half_iff_nonSymmTConvex_half.symm.trans tConvex_half_iff_isMidConvex

/-- **Kuhn–Nikodem–Páles Equivalence for `t = 1 / 3`.** A function `f : ℝ → ℝ` is
`(1 / 3)`-convex if and only if it is midconvex (`Real.IsMidConvex`). -/
theorem tConvex_one_third_iff_isMidConvex {f : ℝ → ℝ} :
    TConvex (1 / 3) f ↔ IsMidConvex f := by
  rw [tConvex_iff, isMidConvex_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · set u : ℝ := (3 * x + y) / 4
    set v : ℝ := (x + 3 * y) / 4
    have hu : (1 / 3 : ℝ) * v + (1 - 1 / 3) * x = u := by dsimp [u, v]; ring
    have hv : (1 / 3 : ℝ) * u + (1 - 1 / 3) * y = v := by dsimp [u, v]; ring
    have hm : (1 / 3 : ℝ) * x + (1 - 1 / 3) * v = (x + y) / 2 := by dsimp [v]; ring
    have h1 := h v x
    have h2 := h u y
    have h3 := h x v
    rw [hu] at h1
    rw [hv] at h2
    rw [hm] at h3
    linarith
  · set z : ℝ := (1 / 3 : ℝ) * x + (1 - 1 / 3) * y
    set w : ℝ := (2 * x + y) / 3
    have hz : (w + y) / 2 = z := by dsimp [z, w]; ring
    have hw : (x + z) / 2 = w := by dsimp [z, w]; ring
    have h1 := h w y
    have h2 := h x z
    rw [hz] at h1
    rw [hw] at h2
    linarith

/-! ### Lewicki and Olbryś's Transcendental Counterexample -/

private noncomputable def ratFuncEmbedOfTranscendental {t : ℝ} (ht : Transcendental ℚ t) :
    RatFunc ℚ →+* ℝ :=
  let φ : ℚ[X] →+* ℝ := (Polynomial.aeval t).toRingHom
  RatFunc.liftRingHom φ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ
      ((RingHom.injective_iff_ker_eq_bot φ).2
        ((RingHom.ker_eq_bot_iff_eq_zero φ).2 fun p hp ↦ by
          by_contra hp0
          exact ht ⟨p, hp0, hp⟩)))

private lemma ratFuncEmbedOfTranscendental_X {t : ℝ} (ht : Transcendental ℚ t) :
    ratFuncEmbedOfTranscendental ht RatFunc.X = t := by
  unfold ratFuncEmbedOfTranscendental
  rw [RatFunc.liftRingHom_X]
  exact Polynomial.aeval_X t

/-- **Lewicki and Olbryś's Theorem (2014, Example 3.1).** Let `t ∈ ℝ` be transcendental over
`ℚ`. Then there exists a non-symmetric `t`-convex function `f : ℝ → ℝ` which is not
`t`-convex. -/
theorem exists_nonSymmTConvex_not_tConvex_of_transcendental {t : ℝ}
    (ht : Transcendental ℚ t) :
    ∃ f : ℝ → ℝ, NonSymmTConvex t f ∧ ¬ TConvex t f := by
  -- Step 1: Embed `ℚ(X)` into `ℝ` via `X ↦ t` and choose a `ℚ(X)`-basis of `ℝ`.
  let ι : RatFunc ℚ →+* ℝ := ratFuncEmbedOfTranscendental ht
  let _ : Algebra (RatFunc ℚ) ℝ := RingHom.toAlgebra ι
  let b : Module.Basis (Module.Basis.ofVectorSpaceIndex (RatFunc ℚ) ℝ) (RatFunc ℚ) ℝ :=
    Module.Basis.ofVectorSpace (RatFunc ℚ) ℝ
  -- Step 2: Define `f` via the formal derivative on coordinates and prove additivity.
  let f : ℝ → ℝ := fun x ↦ (b.repr x).sum fun i r ↦ RatFunc.deriv r • b i
  have hf_add : ∀ x y : ℝ, f (x + y) = f x + f y := by
    intro x y
    dsimp [f]
    rw [map_add, Finsupp.sum_add_index']
    · intro i
      simp only [RatFunc.deriv_zero, zero_smul]
    · intro i r₁ r₂
      rw [RatFunc.deriv_add, add_smul]
  have hf_sub : ∀ x y : ℝ, f (x - y) = f x - f y := by
    intro x y
    have h := hf_add (x - y) y
    rw [sub_add_cancel] at h
    linarith
  -- Step 3: Use the Leibniz rule `D(X * r) - X * D(r) = r` to obtain `f (t * z) - t * f z = z`.
  have hf_mul_t : ∀ z : ℝ, f (t * z) - t * f z = z := by
    intro z
    have htz : ∀ w : ℝ, t * w = (RatFunc.X : RatFunc ℚ) • w := by
      intro w
      rw [Algebra.smul_def]
      change t * w = ι RatFunc.X * w
      rw [ratFuncEmbedOfTranscendental_X]
    have hrepr : b.repr (t * z) = (RatFunc.X : RatFunc ℚ) • b.repr z := by
      rw [htz z, map_smul]
    have hsum1 : f (t * z) =
        (b.repr z).sum fun i r ↦ (r + RatFunc.X * RatFunc.deriv r) • b i := by
      dsimp [f]
      rw [hrepr, Finsupp.sum_smul_index']
      · refine Finsupp.sum_congr fun i _ ↦ ?_
        rw [smul_eq_mul, RatFunc.deriv_mul, RatFunc.deriv_X, one_mul]
      · intro i
        simp only [RatFunc.deriv_zero, zero_smul]
    have hsum2 : t * f z =
        (b.repr z).sum fun i r ↦ (RatFunc.X * RatFunc.deriv r) • b i := by
      rw [htz (f z)]
      dsimp [f]
      rw [Finsupp.smul_sum]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [mul_smul]
    have hsum3 : (b.repr z).sum (fun i r ↦ r • b i) = z := b.linearCombination_repr z
    rw [hsum1, hsum2, ← Finsupp.sum_sub]
    have hsub : ((b.repr z).sum fun i r ↦
        ((r + RatFunc.X * RatFunc.deriv r) • b i - (RatFunc.X * RatFunc.deriv r) • b i)) =
        (b.repr z).sum fun i r ↦ r • b i := by
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [add_smul, add_sub_cancel_right]
    rw [hsub, hsum3]
  -- Step 4: Deduce `f (t * x + (1 - t) * y) - (t * f x + (1 - t) * f y) = x - y`.
  have hdiff : ∀ x y : ℝ,
      f (t * x + (1 - t) * y) - (t * f x + (1 - t) * f y) = x - y := by
    intro x y
    have h1 : t * x + (1 - t) * y = y + t * (x - y) := by ring
    have h2 : t * f x + (1 - t) * f y = f y + t * (f x - f y) := by ring
    rw [h1, h2, hf_add, ← hf_sub]
    have h3 := hf_mul_t (x - y)
    linarith
  refine ⟨f, fun x y hxy ↦ ?_, fun htc ↦ ?_⟩
  · have h := hdiff x y
    linarith
  · have h1 := htc 1 0
    have h2 := hdiff 1 0
    linarith

/-! ### Examples -/

/-- The identity map on `ℝ` is non-symmetric `t`-convex for every `t : ℝ`. -/
theorem nonSymmTConvex_id (t : ℝ) : NonSymmTConvex t id := fun x y _ ↦ by
  simp only [id_eq, le_refl]

/-- The squaring function `x ↦ x ^ 2` is `t`-convex on `ℝ` for every `t ∈ [0, 1]`. -/
theorem tConvex_sq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TConvex t (fun x : ℝ ↦ x ^ 2) := fun x y ↦ by
  have h1 : 0 ≤ t * (1 - t) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sq_nonneg (x - y))
  nlinarith

/-- The concave parabola `x ↦ -(x ^ 2)` is not non-symmetric `(1 / 3)`-convex. -/
theorem not_nonSymmTConvex_neg_sq :
    ¬ NonSymmTConvex (1 / 3) (fun x : ℝ ↦ -(x ^ 2)) := by
  intro h
  have h01 := h (show (0 : ℝ) ≤ 1 by norm_num)
  norm_num at h01

end Real
