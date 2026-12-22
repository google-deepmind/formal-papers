/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.IntegralInequalities

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# `$h$`-Convex Functions and Generalized Hermite--Hadamard Inequalities

Reusable theory of Varošanec `$h$`-convex and `$h$`-concave functions on convex subsets of
`ℝ`, algebraic and order closure, bridges to classical `ConvexOn` and `ConcaveOn`, Varošanec's
power-function classification for `x ↦ x ^ r` relative to `t ↦ t ^ k`, the
Sarikaya--Saglam--Yildirim Hermite--Hadamard inequalities, and separation witnesses:

1. **Core definitions and duality** (`Real.HConvexOn`, `Real.HConcaveOn`, `Real.hConvexOn_def`,
   `Real.hConvexOn_iff`, `Real.hConcaveOn_def`, `Real.hConcaveOn_iff`, `Real.hConcaveOn_iff_neg`):
   convex domains `s : Set ℝ` equipped with `f ((1 - t) * x + t * y) ≤ h (1 - t) * f x + h t * f y`
   (respectively the reverse inequality) for `t ∈ [0, 1]`, midpoint bounds, congruence, and
   subset restriction.
2. **Closure calculus and classical convexity bridges**: closure under addition, nonnegative
   scaling, pointwise supremum (when `0 ≤ h` on `[0, 1]`), comparison in `h` (when `0 ≤ f` on
   `s`), `OrdConnected` equivalences, exact equivalence `Real.HConvexOn s id f ↔ ConvexOn ℝ s f`,
   and the nonnegative super-identity inclusion `Real.ConvexOn.hConvexOn`.
3. **Varošanec's power-function classification**: `Real.hConvexOn_Ioi_rpow_rpow` and its exact
   `iff` characterizations on `(0, ∞)` and `(0, 1]`, plus the dual `$h$`-concave power criterion.
4. **Sarikaya--Saglam--Yildirim Hermite--Hadamard inequalities**: lower midpoint, upper endpoint,
   and combined double bounds on `[a, b]` and on arbitrary convex sets `s` containing `a < b`,
   specialization to `h(t) = t ^ k`, and direct recovery of `TauCeti.hermiteHadamardLowerDefect` /
   `TauCeti.hermiteHadamardUpperDefect` nonnegativity when `h = id`.
5. **Separation witnesses**: classical quadratic witness, strictly sublinear `x ^ (1 / 2)` witness
   on `[1, 4]` where classical Hermite--Hadamard fails on both sides while `$h$`-convex
   Hermite--Hadamard holds strictly, and sharp negative counterexamples for overly small `h`,
   nonpositive `h (1 / 2)`, and pointwise suprema with negative `h`.

## Main declarations

* Definitions & basic API: `Real.HConvexOn`, `Real.HConcaveOn`, `Real.hConvexOn_def`,
  `Real.hConvexOn_iff`, `Real.hConcaveOn_def`, `Real.hConcaveOn_iff`, `Real.hConcaveOn_iff_neg`,
  `Real.hConvexOn_iff_neg`, `Real.HConvexOn.convex`, `Real.HConcaveOn.convex`,
  `Real.HConvexOn.apply_le`, `Real.HConcaveOn.le_apply`, `Real.HConvexOn.midpoint_le`,
  `Real.HConcaveOn.le_midpoint`, `Real.HConvexOn.neg`, `Real.HConcaveOn.neg`,
  `Real.HConvexOn.congr`, `Real.HConcaveOn.congr`, `Real.HConvexOn.congr_h`,
  `Real.HConcaveOn.congr_h`, `Real.HConvexOn.subset`, `Real.HConcaveOn.subset`.
* Closure & bridges: `Real.HConvexOn.add`, `Real.HConcaveOn.add`, `Real.HConvexOn.smul`,
  `Real.HConcaveOn.smul`, `Real.HConvexOn.sup`, `Real.HConcaveOn.inf`, `Real.HConvexOn.mono_h`,
  `Real.HConcaveOn.mono_h`, `Real.hConvexOn_iff_ordConnected`, `Real.hConcaveOn_iff_ordConnected`,
  `Real.hConvexOn_id_iff_convexOn`, `Real.hConcaveOn_id_iff_concaveOn`,
  `Real.ConvexOn.hConvexOn`, `Real.ConcaveOn.hConcaveOn`.
* Power-function criterion: `Real.hConvexOn_Ioi_rpow_rpow`, `Real.hConvexOn_Ioi_rpow_rpow_iff`,
  `Real.hConvexOn_Ioc_rpow_rpow`, `Real.hConvexOn_Ioc_rpow_rpow_iff`,
  `Real.hConcaveOn_Ioi_rpow_rpow`, `Real.hConcaveOn_Ioc_rpow_rpow`.
* Hermite--Hadamard inequalities: `Real.HConvexOn.hermiteHadamard_lower`,
  `Real.HConvexOn.hermiteHadamard_upper`, `Real.HConvexOn.hermiteHadamard_bounds`,
  `Real.HConcaveOn.hermiteHadamard_lower`, `Real.HConcaveOn.hermiteHadamard_upper`,
  `Real.HConcaveOn.hermiteHadamard_bounds`, `Real.HConvexOn.hermiteHadamard_lower_of_mem`,
  `Real.HConvexOn.hermiteHadamard_upper_of_mem`, `Real.HConvexOn.hermiteHadamard_bounds_of_mem`,
  `Real.HConcaveOn.hermiteHadamard_lower_of_mem`, `Real.HConcaveOn.hermiteHadamard_upper_of_mem`,
  `Real.HConcaveOn.hermiteHadamard_bounds_of_mem`, `Real.HConvexOn.hermiteHadamard_id_bounds`,
  `Real.HConvexOn.hermiteHadamardDefects_nonneg_of_id`,
  `Real.HConvexOn.hermiteHadamard_rpow_bounds`.
* Witnesses: `Real.hConvexOn_univ_id_sq`, `Real.hermiteHadamard_sq_zero_one_witness`,
  `Real.hConvexOn_Ioi_sqrt_rpow`, `Real.not_convexOn_Ioi_rpow_half`,
  `Real.not_hConvexOn_Ioi_id_rpow_half`, `Real.hermiteHadamard_rpow_half_one_four_witness`,
  `Real.not_hConvexOn_Ioc_rpow_two_rpow_two`,
  `Real.not_hConvexOn_Ioc_rpow_half_rpow_three_fourths`,
  `Real.not_hermiteHadamard_lower_of_neg_h`,
  `Real.exists_hConvexOn_sup_not_hConvexOn_of_neg_h`.

## References

* Peter Olamide Olanipekun, *Fractional Integral Estimates of Hermite-Hadamard type in Global
  Nonpositive Curvature Spaces*, arXiv:2404.09400 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set

namespace Real

/-! ### Core definitions and basic API -/

section CoreDefs

/-- A function `f : ℝ → ℝ` is `$h$`-convex on `s : Set ℝ` if `s` is convex and
`f ((1 - t) * x + t * y) ≤ h (1 - t) * f x + h t * f y` for all `x, y ∈ s` and `t ∈ [0, 1]`. -/
def HConvexOn (s : Set ℝ) (h f : ℝ → ℝ) : Prop :=
  Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    f ((1 - t) * x + t * y) ≤ h (1 - t) * f x + h t * f y

/-- A function `f : ℝ → ℝ` is `$h$`-concave on `s : Set ℝ` if `s` is convex and
`h (1 - t) * f x + h t * f y ≤ f ((1 - t) * x + t * y)` for all `x, y ∈ s` and `t ∈ [0, 1]`. -/
def HConcaveOn (s : Set ℝ) (h f : ℝ → ℝ) : Prop :=
  Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
    h (1 - t) * f x + h t * f y ≤ f ((1 - t) * x + t * y)

/-- Defining equality for `Real.HConvexOn`. -/
theorem hConvexOn_def (s : Set ℝ) (h f : ℝ → ℝ) :
    HConvexOn s h f =
      (Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f ((1 - t) * x + t * y) ≤ h (1 - t) * f x + h t * f y) :=
  rfl

/-- Characterization of `Real.HConvexOn` via its defining conjunction. -/
@[grind =]
theorem hConvexOn_iff (s : Set ℝ) (h f : ℝ → ℝ) :
    HConvexOn s h f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f ((1 - t) * x + t * y) ≤ h (1 - t) * f x + h t * f y :=
  Iff.rfl

/-- Defining equality for `Real.HConcaveOn`. -/
theorem hConcaveOn_def (s : Set ℝ) (h f : ℝ → ℝ) :
    HConcaveOn s h f =
      (Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        h (1 - t) * f x + h t * f y ≤ f ((1 - t) * x + t * y)) :=
  rfl

/-- Characterization of `Real.HConcaveOn` via its defining conjunction. -/
@[grind =]
theorem hConcaveOn_iff (s : Set ℝ) (h f : ℝ → ℝ) :
    HConcaveOn s h f ↔
      Convex ℝ s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        h (1 - t) * f x + h t * f y ≤ f ((1 - t) * x + t * y) :=
  Iff.rfl

end CoreDefs

section BasicAPI

variable {s s' : Set ℝ} {h h₁ h₂ f g : ℝ → ℝ}

private lemma combo_mem_of_mem_Icc (hs : Convex ℝ s) {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) * x + t * y ∈ s := by
  simpa only [smul_eq_mul] using hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma one_sub_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩

/-- The domain of an `$h$`-convex function is convex. -/
theorem HConvexOn.convex (hf : HConvexOn s h f) : Convex ℝ s :=
  hf.1

/-- The domain of an `$h$`-concave function is convex. -/
theorem HConcaveOn.convex (hf : HConcaveOn s h f) : Convex ℝ s :=
  hf.1

/-- Pointwise defining inequality of an `$h$`-convex function. -/
theorem HConvexOn.apply_le (hf : HConvexOn s h f) {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    f ((1 - t) * x + t * y) ≤ h (1 - t) * f x + h t * f y :=
  hf.2 hx hy ht

/-- Pointwise defining inequality of an `$h$`-concave function. -/
theorem HConcaveOn.le_apply (hf : HConcaveOn s h f) {x y t : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    h (1 - t) * f x + h t * f y ≤ f ((1 - t) * x + t * y) :=
  hf.2 hx hy ht

/-- Midpoint inequality for an `$h$`-convex function:
`f ((x + y) / 2) ≤ h (1 / 2) * (f x + f y)` for all `x, y ∈ s`. -/
theorem HConvexOn.midpoint_le (hf : HConvexOn s h f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f ((x + y) / 2) ≤ h (1 / 2) * (f x + f y) := by
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hle := hf.2 hx hy hmem
  rw [show (1 - (1 / 2 : ℝ)) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring,
    show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hle
  linarith

/-- Midpoint inequality for an `$h$`-concave function:
`h (1 / 2) * (f x + f y) ≤ f ((x + y) / 2)` for all `x, y ∈ s`. -/
theorem HConcaveOn.le_midpoint (hf : HConcaveOn s h f) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    h (1 / 2) * (f x + f y) ≤ f ((x + y) / 2) := by
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hle := hf.2 hx hy hmem
  rw [show (1 - (1 / 2 : ℝ)) * x + (1 / 2 : ℝ) * y = (x + y) / 2 by ring,
    show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hle
  linarith

/-- Negating an `$h$`-convex function yields an `$h$`-concave function. -/
theorem HConvexOn.neg (hf : HConvexOn s h f) : HConcaveOn s h (-f) := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ ?_⟩
  have hle := hf.2 hx hy ht
  simp only [Pi.neg_apply]
  linarith

/-- Negating an `$h$`-concave function yields an `$h$`-convex function. -/
theorem HConcaveOn.neg (hf : HConcaveOn s h f) : HConvexOn s h (-f) := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ ?_⟩
  have hle := hf.2 hx hy ht
  simp only [Pi.neg_apply]
  linarith

/-- `-f` is `$h$`-convex on `s` if and only if `f` is `$h$`-concave on `s`. -/
@[simp]
theorem hConvexOn_neg_iff : HConvexOn s h (-f) ↔ HConcaveOn s h f :=
  ⟨fun hneg ↦ by simpa only [neg_neg] using hneg.neg, HConcaveOn.neg⟩

/-- `-f` is `$h$`-concave on `s` if and only if `f` is `$h$`-convex on `s`. -/
@[simp]
theorem hConcaveOn_neg_iff : HConcaveOn s h (-f) ↔ HConvexOn s h f :=
  ⟨fun hneg ↦ by simpa only [neg_neg] using hneg.neg, HConvexOn.neg⟩

/-- `f` is `$h$`-concave on `s` if and only if `-f` is `$h$`-convex on `s`. -/
theorem hConcaveOn_iff_neg : HConcaveOn s h f ↔ HConvexOn s h (-f) :=
  hConvexOn_neg_iff.symm

/-- `f` is `$h$`-convex on `s` if and only if `-f` is `$h$`-concave on `s`. -/
theorem hConvexOn_iff_neg : HConvexOn s h f ↔ HConcaveOn s h (-f) :=
  hConcaveOn_neg_iff.symm

/-- Congruence of `$h$`-convexity for functions agreeing pointwise on `s`. -/
theorem HConvexOn.congr (hf : HConvexOn s h f) (hfg : EqOn f g s) : HConvexOn s h g :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simpa only [← hfg hx, ← hfg hy, ← hfg (combo_mem_of_mem_Icc hf.1 hx hy ht)] using
      hf.2 hx hy ht⟩

/-- Congruence of `$h$`-concavity for functions agreeing pointwise on `s`. -/
theorem HConcaveOn.congr (hf : HConcaveOn s h f) (hfg : EqOn f g s) : HConcaveOn s h g :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simpa only [← hfg hx, ← hfg hy, ← hfg (combo_mem_of_mem_Icc hf.1 hx hy ht)] using
      hf.2 hx hy ht⟩

/-- Congruence of `$h$`-convexity under changing `h` on `[0, 1]`. -/
theorem HConvexOn.congr_h (hf : HConvexOn s h₁ f) (hh : EqOn h₁ h₂ (Icc 0 1)) :
    HConvexOn s h₂ f :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simpa only [← hh (one_sub_mem_Icc ht), ← hh ht] using hf.2 hx hy ht⟩

/-- Congruence of `$h$`-concavity under changing `h` on `[0, 1]`. -/
theorem HConcaveOn.congr_h (hf : HConcaveOn s h₁ f) (hh : EqOn h₁ h₂ (Icc 0 1)) :
    HConcaveOn s h₂ f :=
  ⟨hf.1, fun _ hx _ hy _ ht ↦ by
    simpa only [← hh (one_sub_mem_Icc ht), ← hh ht] using hf.2 hx hy ht⟩

/-- Restricting an `$h$`-convex function to a convex subset preserves `$h$`-convexity. -/
theorem HConvexOn.subset (hf : HConvexOn s h f) (hs' : s' ⊆ s) (hconv : Convex ℝ s') :
    HConvexOn s' h f :=
  ⟨hconv, fun _ hx _ hy _ ht ↦ hf.2 (hs' hx) (hs' hy) ht⟩

/-- Restricting an `$h$`-concave function to a convex subset preserves `$h$`-concavity. -/
theorem HConcaveOn.subset (hf : HConcaveOn s h f) (hs' : s' ⊆ s) (hconv : Convex ℝ s') :
    HConcaveOn s' h f :=
  ⟨hconv, fun _ hx _ hy _ ht ↦ hf.2 (hs' hx) (hs' hy) ht⟩

end BasicAPI

/-! ### Closure properties and bridges to classical convexity -/

section ClosureAndBridges

variable {s : Set ℝ} {h h₁ h₂ f g : ℝ → ℝ}

/-- The sum of two `$h$`-convex functions on `s` is `$h$`-convex on `s`. -/
theorem HConvexOn.add (hf : HConvexOn s h f) (hg : HConvexOn s h g) : HConvexOn s h (f + g) := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ ?_⟩
  have h1 := hf.2 hx hy ht
  have h2 := hg.2 hx hy ht
  simp only [Pi.add_apply]
  linarith

/-- The sum of two `$h$`-concave functions on `s` is `$h$`-concave on `s`. -/
theorem HConcaveOn.add (hf : HConcaveOn s h f) (hg : HConcaveOn s h g) :
    HConcaveOn s h (f + g) := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ ?_⟩
  have h1 := hf.2 hx hy ht
  have h2 := hg.2 hx hy ht
  simp only [Pi.add_apply]
  linarith

/-- Nonnegative scalar multiplication preserves `$h$`-convexity. -/
theorem HConvexOn.smul (hf : HConvexOn s h f) {c : ℝ} (hc : 0 ≤ c) :
    HConvexOn s h (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hf.2 hx hy ht) hc
  linarith

/-- Nonnegative scalar multiplication preserves `$h$`-concavity. -/
theorem HConcaveOn.smul (hf : HConcaveOn s h f) {c : ℝ} (hc : 0 ≤ c) :
    HConcaveOn s h (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hf.2 hx hy ht) hc
  linarith

/-- The pointwise supremum of two `$h$`-convex functions on `s` is `$h$`-convex whenever
`0 ≤ h t` for all `t ∈ [0, 1]`. -/
theorem HConvexOn.sup (hf : HConvexOn s h f) (hg : HConvexOn s h g)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t) : HConvexOn s h (f ⊔ g) := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ sup_le ?_ ?_⟩
  · exact (hf.2 hx hy ht).trans <| add_le_add
      (mul_le_mul_of_nonneg_left (le_sup_left (a := f x) (b := g x))
        (hh (1 - t) (one_sub_mem_Icc ht)))
      (mul_le_mul_of_nonneg_left (le_sup_left (a := f y) (b := g y)) (hh t ht))
  · exact (hg.2 hx hy ht).trans <| add_le_add
      (mul_le_mul_of_nonneg_left (le_sup_right (a := f x) (b := g x))
        (hh (1 - t) (one_sub_mem_Icc ht)))
      (mul_le_mul_of_nonneg_left (le_sup_right (a := f y) (b := g y)) (hh t ht))

/-- The pointwise infimum of two `$h$`-concave functions on `s` is `$h$`-concave whenever
`0 ≤ h t` for all `t ∈ [0, 1]`. -/
theorem HConcaveOn.inf (hf : HConcaveOn s h f) (hg : HConcaveOn s h g)
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ h t) : HConcaveOn s h (f ⊓ g) := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ le_inf ?_ ?_⟩
  · exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (inf_le_left (a := f x) (b := g x))
        (hh (1 - t) (one_sub_mem_Icc ht)))
      (mul_le_mul_of_nonneg_left (inf_le_left (a := f y) (b := g y)) (hh t ht)))
      (hf.2 hx hy ht)
  · exact le_trans (add_le_add
      (mul_le_mul_of_nonneg_left (inf_le_right (a := f x) (b := g x))
        (hh (1 - t) (one_sub_mem_Icc ht)))
      (mul_le_mul_of_nonneg_left (inf_le_right (a := f y) (b := g y)) (hh t ht)))
      (hg.2 hx hy ht)

/-- Monotonicity in the weight function `h`: if `f` is nonnegative on `s` and `$h₁$`-convex on `s`,
and `h₁ t ≤ h₂ t` for all `t ∈ [0, 1]`, then `f` is `$h₂$`-convex on `s`. -/
theorem HConvexOn.mono_h (hf : HConvexOn s h₁ f) (hf0 : ∀ x ∈ s, 0 ≤ f x)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, h₁ t ≤ h₂ t) : HConvexOn s h₂ f := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ (hf.2 hx hy ht).trans ?_⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_right (hle (1 - t) (one_sub_mem_Icc ht)) (hf0 x hx))
    (mul_le_mul_of_nonneg_right (hle t ht) (hf0 y hy))

/-- Monotonicity in the weight function `h` for `$h$`-concave functions: if `f` is nonnegative on
`s`, `$h₂$`-concave on `s`, and `h₁ t ≤ h₂ t` for all `t ∈ [0, 1]`, then `f` is `$h₁$`-concave on
`s`. -/
theorem HConcaveOn.mono_h (hf : HConcaveOn s h₂ f) (hf0 : ∀ x ∈ s, 0 ≤ f x)
    (hle : ∀ t ∈ Icc (0 : ℝ) 1, h₁ t ≤ h₂ t) : HConcaveOn s h₁ f := by
  refine ⟨hf.1, fun x hx y hy t ht ↦ le_trans ?_ (hf.2 hx hy ht)⟩
  exact add_le_add
    (mul_le_mul_of_nonneg_right (hle (1 - t) (one_sub_mem_Icc ht)) (hf0 x hx))
    (mul_le_mul_of_nonneg_right (hle t ht) (hf0 y hy))

/-- Characterization of `$h$`-convexity on `s : Set ℝ` using `Set.OrdConnected s`. -/
theorem hConvexOn_iff_ordConnected :
    HConvexOn s h f ↔
      s.OrdConnected ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        f ((1 - t) * x + t * y) ≤ h (1 - t) * f x + h t * f y := by
  rw [hConvexOn_iff, convex_iff_ordConnected]

/-- Characterization of `$h$`-concavity on `s : Set ℝ` using `Set.OrdConnected s`. -/
theorem hConcaveOn_iff_ordConnected :
    HConcaveOn s h f ↔
      s.OrdConnected ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃t : ℝ⦄, t ∈ Icc (0 : ℝ) 1 →
        h (1 - t) * f x + h t * f y ≤ f ((1 - t) * x + t * y) := by
  rw [hConcaveOn_iff, convex_iff_ordConnected]

/-- `$h$`-convexity with weight `h = id` coincides with classical `ConvexOn ℝ s f`. -/
theorem hConvexOn_id_iff_convexOn : HConvexOn s id f ↔ ConvexOn ℝ s f := by
  refine ⟨fun ⟨hs, hle⟩ ↦ ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩,
    fun ⟨hs, hle⟩ ↦ ⟨hs, fun x hx y hy t ht ↦ ?_⟩⟩
  · have hb1 : b ≤ 1 := hab ▸ le_add_of_nonneg_left ha
    have ha_eq : a = 1 - b := eq_sub_of_add_eq hab
    simpa only [ha_eq, id_eq, smul_eq_mul] using hle hx hy ⟨hb, hb1⟩
  · simpa only [id_eq, smul_eq_mul] using
      hle hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- `$h$`-concavity with weight `h = id` coincides with classical `ConcaveOn ℝ s f`. -/
theorem hConcaveOn_id_iff_concaveOn : HConcaveOn s id f ↔ ConcaveOn ℝ s f := by
  rw [hConcaveOn_iff_neg, hConvexOn_id_iff_convexOn, neg_convexOn_iff]

/-- Every nonnegative classically convex function on `s` is `$h$`-convex whenever `t ≤ h t` for
all `t ∈ [0, 1]`. -/
theorem ConvexOn.hConvexOn (hf : ConvexOn ℝ s f) (hf0 : ∀ x ∈ s, 0 ≤ f x)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ h t) : HConvexOn s h f :=
  (hConvexOn_id_iff_convexOn.mpr hf).mono_h hf0 ht

/-- Every nonnegative classically concave function on `s` is `$h$`-concave whenever `h t ≤ t` for
all `t ∈ [0, 1]`. -/
theorem ConcaveOn.hConcaveOn (hf : ConcaveOn ℝ s f) (hf0 : ∀ x ∈ s, 0 ≤ f x)
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, h t ≤ t) : HConcaveOn s h f :=
  (hConcaveOn_id_iff_concaveOn.mpr hf).mono_h hf0 ht

end ClosureAndBridges

/-! ### Varošanec's power-function classification -/

section PowerFunctions

private lemma convexOn_rpow_Ioi_of_nonpos {r : ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ r) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
  · exact continuousOn_id.rpow_const fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne'
  · intro x hx
    rw [interior_Ioi] at hx
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioi] at hx hy
    rw [(Real.hasDerivAt_rpow_const (Or.inl hx.ne')).deriv,
      (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).deriv]
    have hpow : y ^ (r - 1) ≤ x ^ (r - 1) :=
      Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
    exact mul_le_mul_of_nonpos_left hpow hr

private lemma le_rpow_on_Icc_of_le_one {k : ℝ} (hk : k ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ≤ t ^ k := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact Real.rpow_nonneg le_rfl k
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 hk

private lemma rpow_le_rpow_on_Icc_of_pos {k r : ℝ} (hr : 0 < r) (hkr : k ≤ r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ^ r ≤ t ^ k := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [Real.zero_rpow hr.ne']
    exact Real.rpow_nonneg le_rfl k
  · exact Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 hkr

private lemma not_hConvexOn_Ioc_rpow_of_gt_one {k r : ℝ} (hk : 1 < k) :
    ¬ HConvexOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) := by
  intro hconv
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hmid := hconv.midpoint_le h1 h1
  rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, Real.one_rpow] at hmid
  have hlt : (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hk
  rw [Real.rpow_one] at hlt
  linarith

private lemma not_hConvexOn_Ioc_rpow_of_lt_of_lt {k r : ℝ} (hr0 : 0 < r) (hrk : r < k) :
    ¬ HConvexOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) := by
  intro hconv
  have hpow_lt : (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) ^ r :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hrk
  have hk_pos : 0 < (1 / 2 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  set d : ℝ := (1 / 2 : ℝ) ^ r / (1 / 2 : ℝ) ^ k - 1 with hd_def
  have hd_pos : 0 < d := by
    rw [hd_def, sub_pos, one_lt_div hk_pos]
    exact hpow_lt
  set c : ℝ := min 1 ((d / 2) ^ (1 / r)) with hc_def
  have hc_pos : 0 < c := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hd_pos) _)
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_mem : c ∈ Ioc (0 : ℝ) 1 := ⟨hc_pos, hc_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hmid := hconv.midpoint_le hc_mem h1_mem
  rw [Real.one_rpow] at hmid
  have hcr : c ^ r ≤ d / 2 := by
    calc
      c ^ r ≤ ((d / 2) ^ (1 / r)) ^ r :=
        Real.rpow_le_rpow hc_pos.le (min_le_right _ _) hr0.le
      _ = d / 2 := by
        rw [← Real.rpow_mul (half_pos hd_pos).le, one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hrhs_lt : (1 / 2 : ℝ) ^ k * (c ^ r + 1) < (1 / 2 : ℝ) ^ r := by
    have hcr1 : c ^ r + 1 < d + 1 := by linarith
    have hmul : (1 / 2 : ℝ) ^ k * (c ^ r + 1) < (1 / 2 : ℝ) ^ k * (d + 1) :=
      mul_lt_mul_of_pos_left hcr1 hk_pos
    have hd_eq : (1 / 2 : ℝ) ^ k * (d + 1) = (1 / 2 : ℝ) ^ r := by
      rw [hd_def, sub_add_cancel, mul_div_cancel₀ _ hk_pos.ne']
    rwa [hd_eq] at hmul
  have hlhs_gt : (1 / 2 : ℝ) ^ r < ((c + 1) / 2) ^ r :=
    Real.rpow_lt_rpow (by norm_num) (by linarith) hr0
  linarith

/-- **Varošanec's power-function example on `(0, ∞)`**: `g(x) = x ^ r` is `$h_k$`-convex on
`Set.Ioi 0` for `h_k(t) = t ^ k` whenever `(k ≤ 1 ∧ (r ≤ 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r)`.
-/
theorem hConvexOn_Ioi_rpow_rpow {k r : ℝ}
    (hkr : (k ≤ 1 ∧ (r ≤ 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r)) :
    HConvexOn (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) := by
  rcases hkr with ⟨hk, hr | hr⟩ | ⟨hr0, hr1, hkr⟩
  · exact ConvexOn.hConvexOn (convexOn_rpow_Ioi_of_nonpos hr)
      (fun x hx ↦ Real.rpow_nonneg (mem_Ioi.mp hx).le r)
      (fun _ ht ↦ le_rpow_on_Icc_of_le_one hk ht)
  · exact ConvexOn.hConvexOn ((convexOn_rpow hr).subset Ioi_subset_Ici_self (convex_Ioi 0))
      (fun x hx ↦ Real.rpow_nonneg (mem_Ioi.mp hx).le r)
      (fun _ ht ↦ le_rpow_on_Icc_of_le_one hk ht)
  · refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy t ht ↦ ?_⟩
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hy0 : 0 ≤ y := (mem_Ioi.mp hy).le
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hsub : ((1 - t) * x + t * y) ^ r ≤ ((1 - t) * x) ^ r + (t * y) ^ r :=
      Real.rpow_add_le_add_rpow (mul_nonneg h1t hx0) (mul_nonneg ht.1 hy0) hr0.le hr1.le
    rw [Real.mul_rpow h1t hx0, Real.mul_rpow ht.1 hy0] at hsub
    refine hsub.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow_on_Icc_of_pos hr0 hkr (one_sub_mem_Icc ht)) (Real.rpow_nonneg hx0 r)
    · exact mul_le_mul_of_nonneg_right
        (rpow_le_rpow_on_Icc_of_pos hr0 hkr ht) (Real.rpow_nonneg hy0 r)

/-- Exact characterization of Varošanec's power-function example on `(0, 1]`:
`x ↦ x ^ r` is `$h_k$`-convex on `Set.Ioc 0 1` for `h_k(t) = t ^ k` if and only if
`(k ≤ 1 ∧ (r ≤ 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r)`. -/
theorem hConvexOn_Ioc_rpow_rpow_iff {k r : ℝ} :
    HConvexOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) ↔
      (k ≤ 1 ∧ (r ≤ 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r) := by
  refine ⟨fun hconv ↦ ?_, fun hkr ↦
    (hConvexOn_Ioi_rpow_rpow hkr).subset Ioc_subset_Ioi_self (convex_Ioc 0 1)⟩
  have hk1 : k ≤ 1 := by
    by_contra! hk
    exact not_hConvexOn_Ioc_rpow_of_gt_one hk hconv
  rcases le_or_gt r 0 with hr0 | hr0
  · exact Or.inl ⟨hk1, Or.inl hr0⟩
  · rcases le_or_gt 1 r with hr1 | hr1
    · exact Or.inl ⟨hk1, Or.inr hr1⟩
    · refine Or.inr ⟨hr0, hr1, ?_⟩
      by_contra! hrk
      exact not_hConvexOn_Ioc_rpow_of_lt_of_lt hr0 hrk hconv

/-- Restriction of Varošanec's power-function example to `Set.Ioc 0 1`. -/
theorem hConvexOn_Ioc_rpow_rpow {k r : ℝ}
    (hkr : (k ≤ 1 ∧ (r ≤ 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r)) :
    HConvexOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) :=
  hConvexOn_Ioc_rpow_rpow_iff.mpr hkr

/-- Exact characterization of Varošanec's power-function example on `(0, ∞)`:
`x ↦ x ^ r` is `$h_k$`-convex on `Set.Ioi 0` for `h_k(t) = t ^ k` if and only if
`(k ≤ 1 ∧ (r ≤ 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r)`. -/
theorem hConvexOn_Ioi_rpow_rpow_iff {k r : ℝ} :
    HConvexOn (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) ↔
      (k ≤ 1 ∧ (r ≤ 0 ∨ 1 ≤ r)) ∨ (0 < r ∧ r < 1 ∧ k ≤ r) :=
  ⟨fun hconv ↦ hConvexOn_Ioc_rpow_rpow_iff.mp
      (hconv.subset Ioc_subset_Ioi_self (convex_Ioc 0 1)),
    hConvexOn_Ioi_rpow_rpow⟩

/-- Dual `$h_k$`-concavity of power functions on `(0, ∞)`: when `0 ≤ r ≤ 1` and `1 ≤ k`,
`x ↦ x ^ r` is `$h_k$`-concave on `Set.Ioi 0` for `h_k(t) = t ^ k`. -/
theorem hConcaveOn_Ioi_rpow_rpow {k r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hk : 1 ≤ k) :
    HConcaveOn (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) := by
  refine ConcaveOn.hConcaveOn
    ((Real.concaveOn_rpow hr0 hr1).subset Ioi_subset_Ici_self (convex_Ioi 0))
    (fun x hx ↦ Real.rpow_nonneg (mem_Ioi.mp hx).le r) fun t ht ↦ ?_
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [Real.zero_rpow (by linarith)]
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 hk

/-- Dual `$h_k$`-concavity of power functions restricted to `Set.Ioc 0 1`. -/
theorem hConcaveOn_Ioc_rpow_rpow {k r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hk : 1 ≤ k) :
    HConcaveOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ k) (fun x : ℝ ↦ x ^ r) :=
  (hConcaveOn_Ioi_rpow_rpow hr0 hr1 hk).subset Ioc_subset_Ioi_self (convex_Ioc 0 1)

end PowerFunctions

/-! ### Sarikaya--Saglam--Yildirim Hermite--Hadamard inequalities -/

section HermiteHadamard

private lemma mapsTo_affine_left {a b : ℝ} (hab : a ≤ b) :
    MapsTo (fun t : ℝ ↦ (1 - t) * a + t * b) (Icc (0 : ℝ) 1) (Icc a b) := fun _ ht ↦
  ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma mapsTo_affine_right {a b : ℝ} (hab : a ≤ b) :
    MapsTo (fun t : ℝ ↦ t * a + (1 - t) * b) (Icc (0 : ℝ) 1) (Icc a b) := fun _ ht ↦
  ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩

private lemma intervalIntegrable_affine_pair {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ f ((1 - t) * a + t * b)) volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ ↦ f (t * a + (1 - t) * b)) volume 0 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlin (t : ℝ) : (1 - t) * a + t * b = (b - a) * t + a := by ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ f ((1 - t) * a + t * b)) volume 0 1 := by
    simp_rw [hlin]
    simpa [hne] using (hfi.comp_add_right a).comp_mul_left (c := b - a)
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ f (t * a + (1 - t) * b)) volume 0 1 := by
    have hswap : (fun t : ℝ ↦ f (t * a + (1 - t) * b)) =
        fun t ↦ f ((1 - (1 - t)) * a + (1 - t) * b) := by ext t; ring_nf
    rw [hswap]
    simpa using (hint1.comp_sub_left 1).symm
  exact ⟨hint1, hint2⟩

private lemma inv_sub_mul_integral_eq_unit {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    (b - a)⁻¹ * ∫ x in a..b, f x = ∫ t in (0 : ℝ)..1, f ((1 - t) * a + t * b) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hlin (t : ℝ) : (1 - t) * a + t * b = (b - a) * t + a := by ring
  simp_rw [hlin]
  rw [intervalIntegral.integral_comp_mul_add f hne a]
  simp [smul_eq_mul]

private lemma inv_sub_mul_integral_eq_unit_symm {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    (b - a)⁻¹ * ∫ x in a..b, f x = ∫ t in (0 : ℝ)..1, f (t * a + (1 - t) * b) := by
  have hswap : (fun t : ℝ ↦ f (t * a + (1 - t) * b)) =
      fun t ↦ f ((1 - (1 - t)) * a + (1 - t) * b) := by ext t; ring_nf
  rw [hswap, intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ f ((1 - u) * a + u * b)) 1]
  simpa using inv_sub_mul_integral_eq_unit hab

/-- **Sarikaya--Saglam--Yildirim lower Hermite--Hadamard inequality**: if `a < b`, `f` is
`$h$`-convex on `[a, b]` and interval integrable on `a..b`, and `0 < h (1 / 2)`, then
`f ((a + b) / 2) / (2 * h (1 / 2)) ≤ (b - a)⁻¹ * ∫ x in a..b, f x`. -/
theorem HConvexOn.hermiteHadamard_lower {a b : ℝ} {h f : ℝ → ℝ}
    (hf : HConvexOn (Icc a b) h f) (hab : a < b) (hh : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) :
    f ((a + b) / 2) / (2 * h (1 / 2)) ≤ (b - a)⁻¹ * ∫ x in a..b, f x := by
  obtain ⟨hint1, hint2⟩ := intervalIntegrable_affine_pair hab hfi
  have hmaps1 := mapsTo_affine_left hab.le
  have hmaps2 := mapsTo_affine_right hab.le
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      f ((a + b) / 2) ≤ h (1 / 2) * (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)) := by
    intro t ht
    have hmid := hf.midpoint_le (hmaps1 ht) (hmaps2 ht)
    rwa [show (((1 - t) * a + t * b) + (t * a + (1 - t) * b)) / 2 = (a + b) / 2 by ring] at hmid
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ h (1 / 2) * (f ((1 - t) * a + t * b) + f (t * a + (1 - t) * b)))
      volume 0 1 := (hint1.add hint2).const_mul (h (1 / 2))
  have himono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_rhs hpt
  rw [intervalIntegral.integral_const, sub_zero, one_smul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    ← inv_sub_mul_integral_eq_unit hab, ← inv_sub_mul_integral_eq_unit_symm hab] at himono
  have h2pos : 0 < 2 * h (1 / 2) := by positivity
  rw [div_le_iff₀ h2pos]
  linarith

/-- **Sarikaya--Saglam--Yildirim upper Hermite--Hadamard inequality**: if `a < b`, `f` is
`$h$`-convex on `[a, b]` and interval integrable on `a..b`, and `h` is interval integrable on
`0..1`, then `(b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) * ∫ t in (0 : ℝ)..1, h t`. -/
theorem HConvexOn.hermiteHadamard_upper {a b : ℝ} {h f : ℝ → ℝ}
    (hf : HConvexOn (Icc a b) h f) (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) (hhi : IntervalIntegrable h volume 0 1) :
    (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) * ∫ t in (0 : ℝ)..1, h t := by
  obtain ⟨hint1, _⟩ := intervalIntegrable_affine_pair hab hfi
  have hhi_symm : IntervalIntegrable (fun t : ℝ ↦ h (1 - t)) volume 0 1 := by
    simpa using (hhi.comp_sub_left 1).symm
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ h (1 - t) * f a + h t * f b) volume 0 1 :=
    (hhi_symm.mul_const (f a)).add (hhi.mul_const (f b))
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have himono := intervalIntegral.integral_mono_on zero_le_one hint1 hint_rhs
    fun t ht ↦ hf.2 ha_mem hb_mem ht
  rw [← inv_sub_mul_integral_eq_unit hab,
    intervalIntegral.integral_add (hhi_symm.mul_const (f a)) (hhi.mul_const (f b)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left h 1] at himono
  simp only [sub_zero, sub_self] at himono
  linarith

/-- **Sarikaya--Saglam--Yildirim double Hermite--Hadamard inequality** for `$h$`-convex functions
on `[a, b]`. -/
theorem HConvexOn.hermiteHadamard_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hf : HConvexOn (Icc a b) h f) (hab : a < b) (hh : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) (hhi : IntervalIntegrable h volume 0 1) :
    f ((a + b) / 2) / (2 * h (1 / 2)) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) * ∫ t in (0 : ℝ)..1, h t :=
  ⟨hf.hermiteHadamard_lower hab hh hfi, hf.hermiteHadamard_upper hab hfi hhi⟩

/-- Lower Hermite--Hadamard bound for `$h$`-concave functions on `[a, b]`. -/
theorem HConcaveOn.hermiteHadamard_lower {a b : ℝ} {h f : ℝ → ℝ}
    (hf : HConcaveOn (Icc a b) h f) (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) (hhi : IntervalIntegrable h volume 0 1) :
    (f a + f b) * ∫ t in (0 : ℝ)..1, h t ≤ (b - a)⁻¹ * ∫ x in a..b, f x := by
  have hneg := hf.neg.hermiteHadamard_upper hab hfi.neg hhi
  simp only [Pi.neg_apply, intervalIntegral.integral_neg] at hneg
  linarith

/-- Upper Hermite--Hadamard bound for `$h$`-concave functions on `[a, b]`. -/
theorem HConcaveOn.hermiteHadamard_upper {a b : ℝ} {h f : ℝ → ℝ}
    (hf : HConcaveOn (Icc a b) h f) (hab : a < b) (hh : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) :
    (b - a)⁻¹ * ∫ x in a..b, f x ≤ f ((a + b) / 2) / (2 * h (1 / 2)) := by
  have hneg := hf.neg.hermiteHadamard_lower hab hh hfi.neg
  simp only [Pi.neg_apply, intervalIntegral.integral_neg, neg_div] at hneg
  linarith

/-- **Sarikaya--Saglam--Yildirim double Hermite--Hadamard inequality** for `$h$`-concave
functions on `[a, b]`. -/
theorem HConcaveOn.hermiteHadamard_bounds {a b : ℝ} {h f : ℝ → ℝ}
    (hf : HConcaveOn (Icc a b) h f) (hab : a < b) (hh : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) (hhi : IntervalIntegrable h volume 0 1) :
    (f a + f b) * ∫ t in (0 : ℝ)..1, h t ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ f ((a + b) / 2) / (2 * h (1 / 2)) :=
  ⟨hf.hermiteHadamard_lower hab hfi hhi, hf.hermiteHadamard_upper hab hh hfi⟩

/-- Lower `$h$`-convex Hermite--Hadamard bound for endpoints `a < b` inside an arbitrary convex
domain `s`. -/
theorem HConvexOn.hermiteHadamard_lower_of_mem {s : Set ℝ} {h f : ℝ → ℝ} {a b : ℝ}
    (hf : HConvexOn s h f) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (hh : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) :
    f ((a + b) / 2) / (2 * h (1 / 2)) ≤ (b - a)⁻¹ * ∫ x in a..b, f x :=
  (hf.subset (segment_eq_Icc hab.le ▸ hf.convex.segment_subset ha hb)
    (convex_Icc a b)).hermiteHadamard_lower hab hh hfi

/-- Upper `$h$`-convex Hermite--Hadamard bound for endpoints `a < b` inside an arbitrary convex
domain `s`. -/
theorem HConvexOn.hermiteHadamard_upper_of_mem {s : Set ℝ} {h f : ℝ → ℝ} {a b : ℝ}
    (hf : HConvexOn s h f) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) (hhi : IntervalIntegrable h volume 0 1) :
    (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) * ∫ t in (0 : ℝ)..1, h t :=
  (hf.subset (segment_eq_Icc hab.le ▸ hf.convex.segment_subset ha hb)
    (convex_Icc a b)).hermiteHadamard_upper hab hfi hhi

/-- Double `$h$`-convex Hermite--Hadamard bound for endpoints `a < b` inside an arbitrary convex
domain `s`. -/
theorem HConvexOn.hermiteHadamard_bounds_of_mem {s : Set ℝ} {h f : ℝ → ℝ} {a b : ℝ}
    (hf : HConvexOn s h f) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (hh : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) (hhi : IntervalIntegrable h volume 0 1) :
    f ((a + b) / 2) / (2 * h (1 / 2)) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) * ∫ t in (0 : ℝ)..1, h t :=
  ⟨hf.hermiteHadamard_lower_of_mem ha hb hab hh hfi,
    hf.hermiteHadamard_upper_of_mem ha hb hab hfi hhi⟩

/-- Lower `$h$`-concave Hermite--Hadamard bound for endpoints `a < b` inside a convex domain `s`. -/
theorem HConcaveOn.hermiteHadamard_lower_of_mem {s : Set ℝ} {h f : ℝ → ℝ} {a b : ℝ}
    (hf : HConcaveOn s h f) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b)
    (hfi : IntervalIntegrable f volume a b) (hhi : IntervalIntegrable h volume 0 1) :
    (f a + f b) * ∫ t in (0 : ℝ)..1, h t ≤ (b - a)⁻¹ * ∫ x in a..b, f x :=
  (hf.subset (segment_eq_Icc hab.le ▸ hf.convex.segment_subset ha hb)
    (convex_Icc a b)).hermiteHadamard_lower hab hfi hhi

/-- Upper `$h$`-concave Hermite--Hadamard bound for endpoints `a < b` inside a convex domain `s`. -/
theorem HConcaveOn.hermiteHadamard_upper_of_mem {s : Set ℝ} {h f : ℝ → ℝ} {a b : ℝ}
    (hf : HConcaveOn s h f) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (hh : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) :
    (b - a)⁻¹ * ∫ x in a..b, f x ≤ f ((a + b) / 2) / (2 * h (1 / 2)) :=
  (hf.subset (segment_eq_Icc hab.le ▸ hf.convex.segment_subset ha hb)
    (convex_Icc a b)).hermiteHadamard_upper hab hh hfi

/-- Double `$h$`-concave Hermite--Hadamard bound for endpoints `a < b` inside a convex domain
`s`. -/
theorem HConcaveOn.hermiteHadamard_bounds_of_mem {s : Set ℝ} {h f : ℝ → ℝ} {a b : ℝ}
    (hf : HConcaveOn s h f) (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) (hh : 0 < h (1 / 2))
    (hfi : IntervalIntegrable f volume a b) (hhi : IntervalIntegrable h volume 0 1) :
    (f a + f b) * ∫ t in (0 : ℝ)..1, h t ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ f ((a + b) / 2) / (2 * h (1 / 2)) :=
  ⟨hf.hermiteHadamard_lower_of_mem ha hb hab hfi hhi,
    hf.hermiteHadamard_upper_of_mem ha hb hab hh hfi⟩

/-- When `h = id`, `$h$`-convex Hermite--Hadamard recovers the classical Hermite--Hadamard double
inequality from `TauCeti.hermiteHadamard_bounds_of_intervalIntegrable`. -/
theorem HConvexOn.hermiteHadamard_id_bounds {a b : ℝ} {f : ℝ → ℝ}
    (hf : HConvexOn (Icc a b) id f) (hab : a < b) (hfi : IntervalIntegrable f volume a b) :
    f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / 2 :=
  TauCeti.hermiteHadamard_bounds_of_intervalIntegrable hab (hConvexOn_id_iff_convexOn.mp hf) hfi

/-- Nonnegativity of `TauCeti.hermiteHadamardLowerDefect` and `TauCeti.hermiteHadamardUpperDefect`
for `id`-convex functions on `[a, b]` (`a ≤ b`). -/
theorem HConvexOn.hermiteHadamardDefects_nonneg_of_id {a b : ℝ} {f : ℝ → ℝ}
    (hf : HConvexOn (Icc a b) id f) (hab : a ≤ b) (hfi : IntervalIntegrable f volume a b) :
    0 ≤ TauCeti.hermiteHadamardLowerDefect f a b ∧
      0 ≤ TauCeti.hermiteHadamardUpperDefect f a b :=
  ⟨TauCeti.hermiteHadamardLowerDefect_nonneg_of_intervalIntegrable hab
      (hConvexOn_id_iff_convexOn.mp hf) hfi,
    TauCeti.hermiteHadamardUpperDefect_nonneg_of_intervalIntegrable hab
      (hConvexOn_id_iff_convexOn.mp hf) hfi⟩

/-- Dragomir--Fitzpatrick / Sarikaya--Saglam--Yildirim Hermite--Hadamard inequality for
power-weight `$h_k$`-convex functions (`h_k(t) = t ^ k`, `-1 < k`):
`2 ^ (k - 1) * f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / (k + 1)`. -/
theorem HConvexOn.hermiteHadamard_rpow_bounds {k a b : ℝ} {f : ℝ → ℝ}
    (hf : HConvexOn (Icc a b) (fun t : ℝ ↦ t ^ k) f) (hab : a < b) (hk : -1 < k)
    (hfi : IntervalIntegrable f volume a b) :
    2 ^ (k - 1) * f ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, f x ∧
      (b - a)⁻¹ * ∫ x in a..b, f x ≤ (f a + f b) / (k + 1) := by
  have hh_half : 0 < (1 / 2 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
  have hhi : IntervalIntegrable (fun t : ℝ ↦ t ^ k) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hk
  have hbounds := hf.hermiteHadamard_bounds hab hh_half hfi hhi
  have hlow_eq : f ((a + b) / 2) / (2 * (1 / 2 : ℝ) ^ k) = 2 ^ (k - 1) * f ((a + b) / 2) := by
    have h2 : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-k) := by
      rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
    have hmul : 2 * (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (1 - k) := by
      rw [h2]
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]
    rw [hmul, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, show -(1 - k) = k - 1 by ring, mul_comm]
  have hint_eq : ∫ t in (0 : ℝ)..1, t ^ k = (k + 1)⁻¹ := by
    rw [integral_rpow (Or.inl hk), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero, one_div]
  rw [hlow_eq, hint_eq, ← div_eq_mul_inv] at hbounds
  exact hbounds

end HermiteHadamard

/-! ### Positive and negative separation witnesses -/

section Witnesses

/-- Positive classical witness: `x ↦ x ^ 2` is `id`-convex on `Set.univ`. -/
theorem hConvexOn_univ_id_sq : HConvexOn univ id (fun x : ℝ ↦ x ^ 2) :=
  hConvexOn_id_iff_convexOn.mpr (even_two.strictConvexOn_pow two_ne_zero).convexOn

/-- Positive Hermite--Hadamard witness for `x ↦ x ^ 2` with `h = id` on `[0, 1]`, yielding
`1 / 4 ≤ 1 / 3 ≤ 1 / 2` together with strict positivity of both classical defects. -/
theorem hermiteHadamard_sq_zero_one_witness :
    HConvexOn (Icc (0 : ℝ) 1) id (fun x : ℝ ↦ x ^ 2) ∧
      ((1 - 0 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 ∧
      ((0 + 1 : ℝ) / 2) ^ 2 ≤ ((1 - 0 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, x ^ 2) ∧
      ((1 - 0 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, x ^ 2) ≤ ((0 : ℝ) ^ 2 + 1 ^ 2) / 2 ∧
      0 < TauCeti.hermiteHadamardLowerDefect (fun x : ℝ ↦ x ^ 2) 0 1 ∧
      0 < TauCeti.hermiteHadamardUpperDefect (fun x : ℝ ↦ x ^ 2) 0 1 := by
  have hconv : HConvexOn (Icc (0 : ℝ) 1) id (fun x : ℝ ↦ x ^ 2) :=
    hConvexOn_univ_id_sq.subset (subset_univ _) (convex_Icc 0 1)
  have hfi : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume 0 1 :=
    (continuous_pow 2).intervalIntegrable 0 1
  have hint : ((1 - 0 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by
    rw [integral_pow]
    norm_num
  have hbounds := hconv.hermiteHadamard_id_bounds zero_lt_one hfi
  have hstrict_cont : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Icc (0 : ℝ) 1) :=
    (continuous_pow 2).continuousOn
  have hstrict : StrictConvexOn ℝ (Icc (0 : ℝ) 1) (fun x : ℝ ↦ x ^ 2) :=
    (even_two.strictConvexOn_pow two_ne_zero).subset (subset_univ _) (convex_Icc 0 1)
  exact ⟨hconv, hint, hbounds.1, hbounds.2,
    TauCeti.hermiteHadamardLowerDefect_pos zero_lt_one hstrict_cont hstrict,
    TauCeti.hermiteHadamardUpperDefect_pos zero_lt_one hstrict_cont hstrict⟩

/-- Positive non-convex power witness: `x ↦ x ^ (1 / 2 : ℝ)` is `$h_{1/2}$`-convex on `(0, ∞)`
for `h_{1/2}(t) = t ^ (1 / 2 : ℝ)`. -/
theorem hConvexOn_Ioi_sqrt_rpow :
    HConvexOn (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
  hConvexOn_Ioi_rpow_rpow (Or.inr ⟨by norm_num, by norm_num, le_rfl⟩)

/-- `x ↦ x ^ (1 / 2 : ℝ)` fails classical convexity on `(0, ∞)`. -/
theorem not_convexOn_Ioi_rpow_half :
    ¬ ConvexOn ℝ (Ioi (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) := by
  intro hconv
  have hmid := hconv.2 (mem_Ioi.mpr zero_lt_one) (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 9))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hmid
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_three]
    norm_num
  have h5 : (2 : ℝ) < ((1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 9) ^ (1 / 2 : ℝ) := by
    have h2_eq : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
      norm_num
    rw [show (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 9 = 5 by norm_num]
    calc
      (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h2_eq
      _ < (5 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow zero_le_four (by norm_num : (4 : ℝ) < 5) (by norm_num)
  linarith

/-- Consequently, `x ↦ x ^ (1 / 2 : ℝ)` is not `id`-convex on `(0, ∞)`. -/
theorem not_hConvexOn_Ioi_id_rpow_half :
    ¬ HConvexOn (Ioi (0 : ℝ)) id (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) := by
  rw [hConvexOn_id_iff_convexOn]
  exact not_convexOn_Ioi_rpow_half

/-- Separation witness on `[1, 4]` for `f(x) = x ^ (1 / 2 : ℝ)` and `h(t) = t ^ (1 / 2 : ℝ)`:
the integral mean equals `14 / 9` and satisfies both `$h$`-convex Hermite--Hadamard bounds
strictly, while both classical Hermite--Hadamard bounds fail on `[1, 4]`. -/
theorem hermiteHadamard_rpow_half_one_four_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ (1 / 2 : ℝ)
    let h : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    HConvexOn (Icc (1 : ℝ) 4) h f ∧
      ((4 - 1 : ℝ)⁻¹ * ∫ x in (1 : ℝ)..4, f x) = 14 / 9 ∧
      (f ((1 + 4) / 2) / (2 * h (1 / 2)) < (4 - 1 : ℝ)⁻¹ * ∫ x in (1 : ℝ)..4, f x) ∧
      ((4 - 1 : ℝ)⁻¹ * ∫ x in (1 : ℝ)..4, f x < (f 1 + f 4) * ∫ t in (0 : ℝ)..1, h t) ∧
      ((4 - 1 : ℝ)⁻¹ * ∫ x in (1 : ℝ)..4, f x < f ((1 + 4) / 2)) ∧
      ((f 1 + f 4) / 2 < (4 - 1 : ℝ)⁻¹ * ∫ x in (1 : ℝ)..4, f x) := by
  intro f h
  have hsub : Icc (1 : ℝ) 4 ⊆ Ioi (0 : ℝ) := fun _ hx ↦ zero_lt_one.trans_le hx.1
  have hconv : HConvexOn (Icc (1 : ℝ) 4) h f :=
    hConvexOn_Ioi_sqrt_rpow.subset hsub (convex_Icc 1 4)
  have h4_32 : (4 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have h4_12 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have hint : ((4 - 1 : ℝ)⁻¹ * ∫ x in (1 : ℝ)..4, f x) = 14 / 9 := by
    simp only [f]
    rw [integral_rpow (Or.inl (by norm_num)), h4_32, Real.one_rpow]
    norm_num
  have hint_h : ∫ t in (0 : ℝ)..1, h t = 2 / 3 := by
    simp only [h]
    rw [integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.zero_rpow (by norm_num)]
    norm_num
  have hlow_eq : f ((1 + 4) / 2) / (2 * h (1 / 2)) = (5 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
    simp only [f, h]
    have hinv : (2 * (1 / 2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
        rw [← Real.rpow_add (by norm_num)]
        norm_num
      field_simp
      linarith
    rw [div_eq_mul_inv, hinv, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h14_9_eq : (14 / 9 : ℝ) = ((196 / 81 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [show (196 / 81 : ℝ) = (14 / 9 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlow_lt : (5 / 4 : ℝ) ^ (1 / 2 : ℝ) < 14 / 9 := by
    rw [h14_9_eq]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num : (5 / 4 : ℝ) < 196 / 81) (by norm_num)
  have hclass_low_lt : (14 / 9 : ℝ) < (5 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [h14_9_eq]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num : (196 / 81 : ℝ) < 5 / 2) (by norm_num)
  have hupp_lt : (14 / 9 : ℝ) < (f 1 + f 4) * ∫ t in (0 : ℝ)..1, h t := by
    rw [hint_h]
    simp only [f, Real.one_rpow, h4_12]
    norm_num
  have hclass_upp_lt : (f 1 + f 4) / 2 < 14 / 9 := by
    simp only [f, Real.one_rpow, h4_12]
    norm_num
  refine ⟨hconv, hint, ?_, ?_, ?_, ?_⟩
  · rw [hint, hlow_eq]; exact hlow_lt
  · rw [hint]; exact hupp_lt
  · rw [hint]; simpa only [f, show (1 + 4 : ℝ) / 2 = 5 / 2 by norm_num] using hclass_low_lt
  · rw [hint]; exact hclass_upp_lt

/-- Negative witness when `h` is too small (`k = 2 > 1`): `x ↦ x ^ 2` fails to be
`$h_2$`-convex even on `(0, 1]`. -/
theorem not_hConvexOn_Ioc_rpow_two_rpow_two :
    ¬ HConvexOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ (2 : ℝ)) (fun x : ℝ ↦ x ^ (2 : ℝ)) := by
  rw [hConvexOn_Ioc_rpow_rpow_iff]
  norm_num

/-- Negative witness in the sublinear power regime (`0 < r = 1/2 < k = 3/4 ≤ 1`):
`x ↦ x ^ (1 / 2 : ℝ)` fails to be `$h_{3/4}$`-convex on `(0, 1]`. -/
theorem not_hConvexOn_Ioc_rpow_half_rpow_three_fourths :
    ¬ HConvexOn (Ioc (0 : ℝ) 1) (fun t : ℝ ↦ t ^ (3 / 4 : ℝ)) (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) := by
  rw [hConvexOn_Ioc_rpow_rpow_iff]
  norm_num

/-- Sharpness witness for `0 < h (1 / 2)` in `Real.HConvexOn.hermiteHadamard_lower`: for
`h = fun _ ↦ -1` (where `2 * h (1 / 2) = -2 ≠ 0`), the constant function `f = fun _ ↦ -1` is
`$h$`-convex on `[0, 1]`, yet violates the lower Hermite--Hadamard inequality since
`∫ x in 0..1, -1 = -1 < 1 / 2 = (-1) / (2 * (-1))`. -/
theorem not_hermiteHadamard_lower_of_neg_h :
    HConvexOn (Icc (0 : ℝ) 1) (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (-1 : ℝ)) ∧
      ((1 - 0 : ℝ)⁻¹ * ∫ _x in (0 : ℝ)..1, (-1 : ℝ)) < (-1 : ℝ) / (2 * (-1 : ℝ)) := by
  refine ⟨⟨convex_Icc 0 1, fun _ _ _ _ _ _ ↦ by norm_num⟩, ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, one_smul]
  norm_num

private lemma hConvexOn_Icc_spike (p : ℝ) :
    HConvexOn (Icc (0 : ℝ) 1) (fun t ↦ if t = 3 / 4 then (-1 : ℝ) else 3)
      (fun x ↦ if x = p then (2 : ℝ) else 1) := by
  classical
  let h : ℝ → ℝ := fun t ↦ if t = 3 / 4 then -1 else 3
  let f : ℝ → ℝ := fun x ↦ if x = p then 2 else 1
  refine ⟨convex_Icc 0 1, fun x _ y _ t _ ↦ ?_⟩
  by_cases ht34 : t = 3 / 4
  · subst ht34
    have h14 : (1 - (3 / 4 : ℝ)) ≠ 3 / 4 := by norm_num
    change f ((1 - 3 / 4) * x + 3 / 4 * y) ≤ h (1 - 3 / 4) * f x + h (3 / 4) * f y
    simp only [h, ↓reduceIte, h14]
    by_cases hyp : y = p
    · have hfy : f y = 2 := by simp [f, hyp]
      by_cases hxp : x = p
      · have hfx : f x = 2 := by simp [f, hxp]
        have hfl : f ((1 - (3 / 4 : ℝ)) * x + (3 / 4 : ℝ) * y) ≤ 2 := by
          simp only [f]; split_ifs <;> norm_num
        linarith
      · have hfx : f x = 1 := by simp [f, hxp]
        have hfl : f ((1 - (3 / 4 : ℝ)) * x + (3 / 4 : ℝ) * y) = 1 := by
          simp only [f, ite_eq_right_iff]
          intro heq
          exact absurd (by linarith : x = p) hxp
        linarith
    · have hfx : 1 ≤ f x := by simp only [f]; split_ifs <;> norm_num
      have hfl : f ((1 - (3 / 4 : ℝ)) * x + (3 / 4 : ℝ) * y) ≤ 2 := by
        simp only [f]; split_ifs <;> norm_num
      have hfy : f y = 1 := by simp [f, hyp]
      linarith
  · by_cases ht14 : 1 - t = 3 / 4
    · have ht_eq : t = 1 / 4 := by linarith
      subst ht_eq
      change f ((1 - 1 / 4) * x + 1 / 4 * y) ≤ h (1 - 1 / 4) * f x + h (1 / 4) * f y
      simp only [h, ht14, ↓reduceIte, show (1 / 4 : ℝ) ≠ 3 / 4 by norm_num]
      by_cases hxp : x = p
      · have hfx : f x = 2 := by simp [f, hxp]
        by_cases hyp : y = p
        · have hfy : f y = 2 := by simp [f, hyp]
          have hfl : f ((1 - (1 / 4 : ℝ)) * x + (1 / 4 : ℝ) * y) ≤ 2 := by
            simp only [f]; split_ifs <;> norm_num
          linarith
        · have hfy : f y = 1 := by simp [f, hyp]
          have hfl : f ((1 - (1 / 4 : ℝ)) * x + (1 / 4 : ℝ) * y) = 1 := by
            simp only [f, ite_eq_right_iff]
            intro heq
            exact absurd (by linarith : y = p) hyp
          linarith
      · have hfy : 1 ≤ f y := by simp only [f]; split_ifs <;> norm_num
        have hfl : f ((1 - (1 / 4 : ℝ)) * x + (1 / 4 : ℝ) * y) ≤ 2 := by
          simp only [f]; split_ifs <;> norm_num
        have hfx : f x = 1 := by simp [f, hxp]
        linarith
    · have hfx : 1 ≤ f x := by simp only [f]; split_ifs <;> norm_num
      have hfy : 1 ≤ f y := by simp only [f]; split_ifs <;> norm_num
      have hfl : f ((1 - t) * x + t * y) ≤ 2 := by
        simp only [f]; split_ifs <;> norm_num
      change f ((1 - t) * x + t * y) ≤ h (1 - t) * f x + h t * f y
      simp only [h, ht34, ht14, ↓reduceIte]
      linarith

/-- Sharpness witness for `∀ t ∈ Icc 0 1, 0 ≤ h t` in `Real.HConvexOn.sup`: there exist `h, f, g`
with `Real.HConvexOn (Icc 0 1) h f` and `Real.HConvexOn (Icc 0 1) h g` such that `f ⊔ g` fails
`$h$`-convexity on `[0, 1]`. -/
theorem exists_hConvexOn_sup_not_hConvexOn_of_neg_h :
    ∃ h f g : ℝ → ℝ,
      HConvexOn (Icc (0 : ℝ) 1) h f ∧ HConvexOn (Icc (0 : ℝ) 1) h g ∧
        ¬ HConvexOn (Icc (0 : ℝ) 1) h (f ⊔ g) := by
  let h : ℝ → ℝ := fun t ↦ if t = 3 / 4 then -1 else 3
  let f : ℝ → ℝ := fun x ↦ if x = 3 / 4 then 2 else 1
  let g : ℝ → ℝ := fun x ↦ if x = 1 then 2 else 1
  refine ⟨h, f, g, hConvexOn_Icc_spike (3 / 4), hConvexOn_Icc_spike 1, fun hsup ↦ ?_⟩
  have hle := hsup.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Icc 0 1)
  simp only [Pi.sup_apply, h, f, g] at hle
  norm_num at hle

end Witnesses

end Real
