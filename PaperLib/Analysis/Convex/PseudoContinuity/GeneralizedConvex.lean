module

public import PaperLib.Analysis.Convex.PseudoContinuity.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Quasiconvex

import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Generalized Convexity, Normal Cones, and Minty Optimality Criteria

This module develops generalized convexity notions (semi-strict quasiconvexity and
pseudoconvexity), sublevel sets and associated normal cones (strict, sublevel, and adjusted),
and Minty-type variational-inequality optimality characterizations for continuous and
pseudo-continuous functions on real Hilbert spaces:

1. **Generalized convexity** (`PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn`,
   `PaperLib.PseudoContinuity.IsPseudoConvexOn`):
   - `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn s f` requires `QuasiconvexOn ℝ s f`
     together with strict segment decrease `f x < f y → f (t • x + (1 - t) • y) < f y` for
     `t ∈ (0, 1)`.
   - `PaperLib.PseudoContinuity.IsPseudoConvexOn s f` requires convexity of `s`, global
     differentiability of `f`, and `0 ≤ inner ℝ (gradient f x) (y - x) → f x ≤ f y` on `s`.
   - Inclusions `ConvexOn → IsSemiStrictlyQuasiconvexOn`, `ConvexOn → IsPseudoConvexOn` (under
     differentiability), `IsPseudoConvexOn → IsSemiStrictlyQuasiconvexOn → QuasiconvexOn`,
     stationary-point global optimality, and strictly monotone composition permanence.
2. **Sublevel sets and normal cones**:
   - Strict lower level set `PaperLib.PseudoContinuity.strictLowerLevelSet f x`, lower level set
     `PaperLib.PseudoContinuity.lowerLevelSet f x`, and Aussel–Hadjisavvas adjusted level set
     `PaperLib.PseudoContinuity.adjustedLevelSet f x`.
   - Strict normal cone `PaperLib.PseudoContinuity.strictNormalCone f x`, sublevel normal cone
     `PaperLib.PseudoContinuity.sublevelNormalCone f x`, and adjusted normal cone
     `PaperLib.PseudoContinuity.adjustedNormalCone f x`, with inclusions
     `sublevelNormalCone f x ⊆ adjustedNormalCone f x ⊆ strictNormalCone f x`, cone closure
     (`0 ∈`, nonnegative scaling, convexity, topological closedness), equality
     `adjustedLevelSet f x = lowerLevelSet f x` and
     `adjustedNormalCone f x = sublevelNormalCone f x`
     for semi-strictly quasiconvex functions, and invariance under order-equivalent and strictly
     monotone transformations.
3. **Minty normal-cone optimality characterizations**:
   - Unconditional necessity for `PaperLib.PseudoContinuity.sublevelNormalCone`:
     `PaperLib.PseudoContinuity.forall_inner_nonneg_sublevelNormalCone_of_isMinOn`.
   - Sufficiency for `PaperLib.PseudoContinuity.strictNormalCone` and
     `PaperLib.PseudoContinuity.adjustedNormalCone` under continuity and global quasiconvexity on
     real Hilbert spaces
     (`PaperLib.PseudoContinuity.isMinOn_of_forall_inner_nonneg_strictNormalCone`,
     `PaperLib.PseudoContinuity.isMinOn_of_forall_inner_nonneg_adjustedNormalCone`), proved via
     Hahn–Banach separation and `GameTheory.hilbertProjection` without finite-dimensionality
     assumptions.
   - Repaired necessity and full equivalence for `PaperLib.PseudoContinuity.adjustedNormalCone`
     under `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn Set.univ f` (as well as
     unconstrained `Set.univ` and strict minimality), together with pseudo-continuous extensions
     via Scalzo's representation theorem
     (`PaperLib.PseudoContinuity.exists_continuous_order_equiv_of_isPseudoContinuous`).
4. **Separation and sharpness witnesses on `ℝ`**:
   - Step function `x ↦ if x ≤ 0 then 1 else 0` on `[-1, 1]` separating `sublevelNormalCone`
     Minty stationarity from minimality (at `-1`) and minimality from `strictNormalCone` Minty
     stationarity (at `1`, tested at `y = 1/2`).
   - Continuous quasiconvex witness `x ↦ min 0 (1 - x)` on `[-1, 1]` refuting the unconstrained
     forward necessity of `adjustedNormalCone` at `xHat = -1`, `y = 0`.
   - Hierarchy witnesses separating `QuasiconvexOn` (`min |x| 1`), `IsSemiStrictlyQuasiconvexOn`
     (`x ^ 3`), `IsPseudoConvexOn` (`x ^ 3 + x`), and `ConvexOn` (`|x|`).

## Main definitions

* `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn`,
  `PaperLib.PseudoContinuity.IsPseudoConvexOn`,
  `PaperLib.PseudoContinuity.strictLowerLevelSet`,
  `PaperLib.PseudoContinuity.lowerLevelSet`,
  `PaperLib.PseudoContinuity.adjustedLevelSet`,
  `PaperLib.PseudoContinuity.strictNormalCone`,
  `PaperLib.PseudoContinuity.sublevelNormalCone`,
  `PaperLib.PseudoContinuity.adjustedNormalCone`.

## Main results

* `PaperLib.PseudoContinuity.isSemiStrictlyQuasiconvexOn_def`,
  `PaperLib.PseudoContinuity.isSemiStrictlyQuasiconvexOn_iff`,
  `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn.quasiconvexOn`,
  `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn.convex`,
  `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn.lt_of_lt`,
  `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn.mono`,
  `PaperLib.PseudoContinuity.ConvexOn.isSemiStrictlyQuasiconvexOn`,
  `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn.comp_strictMono`,
  `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn.comp_strictMonoOn`,
  `PaperLib.PseudoContinuity.QuasiconvexOn.of_lt_iff_lt`,
  `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn.of_lt_iff_lt`.
* `PaperLib.PseudoContinuity.isPseudoConvexOn_def`,
  `PaperLib.PseudoContinuity.isPseudoConvexOn_iff`,
  `PaperLib.PseudoContinuity.IsPseudoConvexOn.convex`,
  `PaperLib.PseudoContinuity.IsPseudoConvexOn.differentiable`,
  `PaperLib.PseudoContinuity.IsPseudoConvexOn.le_of_inner_nonneg`,
  `PaperLib.PseudoContinuity.IsPseudoConvexOn.mono`,
  `PaperLib.PseudoContinuity.ConvexOn.isPseudoConvexOn`,
  `PaperLib.PseudoContinuity.IsPseudoConvexOn.quasiconvexOn`,
  `PaperLib.PseudoContinuity.IsPseudoConvexOn.isSemiStrictlyQuasiconvexOn`,
  `PaperLib.PseudoContinuity.IsPseudoConvexOn.isMinOn_of_inner_nonneg`,
  `PaperLib.PseudoContinuity.IsPseudoConvexOn.comp_differentiable_strictMono`.
* `PaperLib.PseudoContinuity.strictLowerLevelSet_subset_adjustedLevelSet`,
  `PaperLib.PseudoContinuity.adjustedLevelSet_subset_lowerLevelSet`,
  `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn.adjustedLevelSet_eq_lowerLevelSet`,
  `PaperLib.PseudoContinuity.sublevelNormalCone_subset_adjustedNormalCone`,
  `PaperLib.PseudoContinuity.adjustedNormalCone_subset_strictNormalCone`,
  `PaperLib.PseudoContinuity.IsSemiStrictlyQuasiconvexOn.adjustedNormalCone_eq_sublevelNormalCone`,
  `PaperLib.PseudoContinuity.zero_mem_strictNormalCone`,
  `PaperLib.PseudoContinuity.zero_mem_sublevelNormalCone`,
  `PaperLib.PseudoContinuity.zero_mem_adjustedNormalCone`,
  `PaperLib.PseudoContinuity.convex_strictNormalCone`,
  `PaperLib.PseudoContinuity.convex_sublevelNormalCone`,
  `PaperLib.PseudoContinuity.convex_adjustedNormalCone`,
  `PaperLib.PseudoContinuity.isClosed_strictNormalCone`,
  `PaperLib.PseudoContinuity.isClosed_sublevelNormalCone`,
  `PaperLib.PseudoContinuity.isClosed_adjustedNormalCone`,
  `PaperLib.PseudoContinuity.smul_mem_strictNormalCone`,
  `PaperLib.PseudoContinuity.smul_mem_sublevelNormalCone`,
  `PaperLib.PseudoContinuity.smul_mem_adjustedNormalCone`,
  `PaperLib.PseudoContinuity.strictNormalCone_comp_strictMono`,
  `PaperLib.PseudoContinuity.sublevelNormalCone_comp_strictMono`,
  `PaperLib.PseudoContinuity.adjustedNormalCone_comp_strictMono`.
* `PaperLib.PseudoContinuity.forall_inner_nonneg_sublevelNormalCone_of_isMinOn`,
  `PaperLib.PseudoContinuity.isMinOn_of_forall_inner_nonneg_strictNormalCone`,
  `PaperLib.PseudoContinuity.forall_inner_nonneg_adjustedNormalCone_of_isMinOn`,
  `PaperLib.PseudoContinuity.forall_inner_nonneg_adjustedNormalCone_of_isMinOn_univ`,
  `PaperLib.PseudoContinuity.forall_inner_nonneg_adjustedNormalCone_of_strict_isMinOn`,
  `PaperLib.PseudoContinuity.isMinOn_of_forall_inner_nonneg_adjustedNormalCone`,
  `PaperLib.PseudoContinuity.isMinOn_iff_forall_inner_nonneg_adjustedNormalCone`,
  `PaperLib.PseudoContinuity.isMinOn_univ_iff_forall_inner_nonneg_adjustedNormalCone`.
* Pseudo-continuous Minty criteria and separation witnesses (all in `PaperLib.PseudoContinuity`):
  `isMinOn_of_forall_inner_nonneg_strictNormalCone_of_isPseudoContinuous`,
  `isMinOn_of_forall_inner_nonneg_adjustedNormalCone_of_isPseudoContinuous`,
  `isMinOn_iff_forall_inner_nonneg_adjustedNormalCone_of_isPseudoContinuous`,
  `isMinOn_univ_iff_forall_inner_nonneg_adjustedNormalCone_of_isPseudoContinuous`,
  `forall_inner_nonneg_sublevelNormalCone_neg_one_stepDown_and_not_isMinOn`,
  `isMinOn_one_stepDown_and_not_forall_inner_nonneg_strictNormalCone`,
  `not_forall_inner_nonneg_adjustedNormalCone_of_isMinOn_min_zero_one_sub`,
  `quasiconvexOn_min_abs_one`, `not_isSemiStrictlyQuasiconvexOn_min_abs_one`,
  `isSemiStrictlyQuasiconvexOn_cube_add_id`, `isPseudoConvexOn_cube_add_id`,
  `not_convexOn_cube_add_id`, `isSemiStrictlyQuasiconvexOn_cube`, `not_isPseudoConvexOn_cube`.

## References

* D. Aussel and N. Hadjisavvas, *Adjusted Sublevel Sets, Normal Operator, and Quasi-convex
  Programming*, SIAM J. Optim. (2005), DOI: `10.1137/040606958`.
* O. L. Mangasarian, *Pseudo-Convex Functions*, SIAM J. Control (1965),
  DOI: `10.1137/0303020`.
* O. L. Mangasarian, *Nonlinear Programming*, SIAM (1994),
  DOI: `10.1137/1.9781611971255`.
* K. J. Arrow and A. C. Enthoven, *Quasi-Concave Programming*, Econometrica (1961),
  DOI: `10.2307/1911819`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI: `10.1515/9781400873173`.
* Carlos Calderón, John Cotrina, *The generalized Nash game proposed by Rosen*, arXiv:2307.03532
  (2023) (source licensed under CC0 1.0).
-/

public section

open Filter Metric Set
open scoped Topology

namespace PaperLib.PseudoContinuity

section GeneralizedConvexity

section SemiStrictlyQuasiconvex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A real-valued function `f : E → ℝ` is *semi-strictly quasiconvex on `s : Set E`* if it is
quasiconvex on `s` and for every `x, y ∈ s` with `f x < f y` and every `t ∈ (0, 1)`, one has
`f (t • x + (1 - t) • y) < f y`. -/
@[expose]
def IsSemiStrictlyQuasiconvexOn (s : Set E) (f : E → ℝ) : Prop :=
  QuasiconvexOn ℝ s f ∧
    ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∀ t : ℝ, 0 < t → t < 1 → f (t • x + (1 - t) • y) < f y

/-- Definitional equality for `IsSemiStrictlyQuasiconvexOn`. -/
theorem isSemiStrictlyQuasiconvexOn_def (s : Set E) (f : E → ℝ) :
    IsSemiStrictlyQuasiconvexOn s f =
      (QuasiconvexOn ℝ s f ∧
        ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∀ t : ℝ, 0 < t → t < 1 →
          f (t • x + (1 - t) • y) < f y) :=
  rfl

/-- Logical equivalence unfolding `IsSemiStrictlyQuasiconvexOn`. -/
@[grind =]
theorem isSemiStrictlyQuasiconvexOn_iff {s : Set E} {f : E → ℝ} :
    IsSemiStrictlyQuasiconvexOn s f ↔
      QuasiconvexOn ℝ s f ∧
        ∀ x ∈ s, ∀ y ∈ s, f x < f y → ∀ t : ℝ, 0 < t → t < 1 →
          f (t • x + (1 - t) • y) < f y :=
  Iff.rfl

/-- Every semi-strictly quasiconvex function on `s` is quasiconvex on `s`. -/
theorem IsSemiStrictlyQuasiconvexOn.quasiconvexOn {s : Set E} {f : E → ℝ}
    (hf : IsSemiStrictlyQuasiconvexOn s f) : QuasiconvexOn ℝ s f :=
  hf.1

/-- The domain `s` of a semi-strictly quasiconvex function is convex. -/
theorem IsSemiStrictlyQuasiconvexOn.convex {s : Set E} {f : E → ℝ}
    (hf : IsSemiStrictlyQuasiconvexOn s f) : Convex ℝ s :=
  hf.1.convex

/-- Strict interior segment bound for `IsSemiStrictlyQuasiconvexOn`. -/
theorem IsSemiStrictlyQuasiconvexOn.lt_of_lt {s : Set E} {f : E → ℝ}
    (hf : IsSemiStrictlyQuasiconvexOn s f) {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hxy : f x < f y)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : f (t • x + (1 - t) • y) < f y :=
  hf.2 x hx y hy hxy t ht0 ht1

/-- Semi-strict quasiconvexity restricts to convex subsets. -/
theorem IsSemiStrictlyQuasiconvexOn.mono {s t : Set E} {f : E → ℝ}
    (hf : IsSemiStrictlyQuasiconvexOn s f) (hts : t ⊆ s) (ht : Convex ℝ t) :
    IsSemiStrictlyQuasiconvexOn t f :=
  ⟨Convex.quasiconvexOn_restrict hf.1 hts ht,
    fun x hx y hy hxy r hr0 hr1 ↦ hf.2 x (hts hx) y (hts hy) hxy r hr0 hr1⟩

/-- Every convex function on `s` is semi-strictly quasiconvex on `s`. -/
theorem ConvexOn.isSemiStrictlyQuasiconvexOn {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f) :
    IsSemiStrictlyQuasiconvexOn s f := by
  refine ⟨hf.quasiconvexOn, fun x hx y hy hxy t ht0 ht1 ↦ ?_⟩
  have hconv := hf.2 hx hy ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
  simp only [smul_eq_mul] at hconv
  nlinarith

/-- Postcomposing a semi-strictly quasiconvex function on `s` with a function `g : ℝ → ℝ`
strictly increasing on `f '' s` preserves semi-strict quasiconvexity on `s`. -/
theorem IsSemiStrictlyQuasiconvexOn.comp_strictMonoOn {s : Set E} {f : E → ℝ} {g : ℝ → ℝ}
    (hf : IsSemiStrictlyQuasiconvexOn s f) (hg : StrictMonoOn g (f '' s)) :
    IsSemiStrictlyQuasiconvexOn s (g ∘ f) := by
  refine ⟨?_, fun x hx y hy hxy t ht0 ht1 ↦ ?_⟩
  · rw [quasiconvexOn_iff_le_max]
    refine ⟨hf.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hle : f (a • x + b • y) ≤ max (f x) (f y) :=
      (quasiconvexOn_iff_le_max.mp hf.1).2 hx hy ha hb hab
    have hmem : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
    rcases le_total (f x) (f y) with hxy' | hyx'
    · rw [max_eq_right hxy'] at hle
      exact ((hg.le_iff_le (mem_image_of_mem f hmem) (mem_image_of_mem f hy)).mpr hle).trans
        (le_max_right _ _)
    · rw [max_eq_left hyx'] at hle
      exact ((hg.le_iff_le (mem_image_of_mem f hmem) (mem_image_of_mem f hx)).mpr hle).trans
        (le_max_left _ _)
  · have hlt : f x < f y :=
      (hg.lt_iff_lt (mem_image_of_mem f hx) (mem_image_of_mem f hy)).mp hxy
    have hmid : t • x + (1 - t) • y ∈ s :=
      hf.convex hx hy ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
    exact hg (mem_image_of_mem f hmid) (mem_image_of_mem f hy) (hf.lt_of_lt hx hy hlt ht0 ht1)

/-- Postcomposing a semi-strictly quasiconvex function on `s` with a globally strictly increasing
function `g : ℝ → ℝ` preserves semi-strict quasiconvexity on `s`. -/
theorem IsSemiStrictlyQuasiconvexOn.comp_strictMono {s : Set E} {f : E → ℝ} {g : ℝ → ℝ}
    (hf : IsSemiStrictlyQuasiconvexOn s f) (hg : StrictMono g) :
    IsSemiStrictlyQuasiconvexOn s (g ∘ f) :=
  hf.comp_strictMonoOn (hg.strictMonoOn _)

/-- Order-equivalence transfer for `QuasiconvexOn` on `s`. -/
theorem QuasiconvexOn.of_lt_iff_lt {s : Set E} {f u : E → ℝ} (hf : QuasiconvexOn ℝ s f)
    (hlt : ∀ x ∈ s, ∀ y ∈ s, u x < u y ↔ f x < f y) : QuasiconvexOn ℝ s u := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hf.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : a • x + b • y ∈ s := hf.convex hx hy ha hb hab
  have hle : ∀ p ∈ s, ∀ q ∈ s, u p ≤ u q ↔ f p ≤ f q := fun p hp q hq ↦ by
    rw [← not_lt, hlt q hq p hp, not_lt]
  have hfc := (quasiconvexOn_iff_le_max.mp hf).2 hx hy ha hb hab
  rcases le_max_iff.mp hfc with h1 | h2
  · exact le_max_of_le_left ((hle _ hmem _ hx).mpr h1)
  · exact le_max_of_le_right ((hle _ hmem _ hy).mpr h2)

/-- Order-equivalence transfer for `IsSemiStrictlyQuasiconvexOn` on `s`. -/
theorem IsSemiStrictlyQuasiconvexOn.of_lt_iff_lt {s : Set E} {f u : E → ℝ}
    (hf : IsSemiStrictlyQuasiconvexOn s f) (hlt : ∀ x ∈ s, ∀ y ∈ s, u x < u y ↔ f x < f y) :
    IsSemiStrictlyQuasiconvexOn s u := by
  refine ⟨QuasiconvexOn.of_lt_iff_lt hf.1 hlt, fun x hx y hy hxy t ht0 ht1 ↦ ?_⟩
  have hmem : t • x + (1 - t) • y ∈ s :=
    hf.convex hx hy ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
  exact (hlt _ hmem _ hy).mpr (hf.lt_of_lt hx hy ((hlt _ hx _ hy).mp hxy) ht0 ht1)

end SemiStrictlyQuasiconvex

section PseudoConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A function `f : E → ℝ` on a real Hilbert space `E` is *pseudoconvex on `s : Set E`* if `s` is
convex, `f` is everywhere differentiable on `E`, and for all `x, y ∈ s`,
`0 ≤ inner ℝ (gradient f x) (y - x)` implies `f x ≤ f y`. -/
@[expose]
def IsPseudoConvexOn (s : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ s ∧ Differentiable ℝ f ∧
    ∀ x ∈ s, ∀ y ∈ s, 0 ≤ inner ℝ (gradient f x) (y - x) → f x ≤ f y

/-- Definitional equality for `IsPseudoConvexOn`. -/
theorem isPseudoConvexOn_def (s : Set E) (f : E → ℝ) :
    IsPseudoConvexOn s f =
      (Convex ℝ s ∧ Differentiable ℝ f ∧
        ∀ x ∈ s, ∀ y ∈ s, 0 ≤ inner ℝ (gradient f x) (y - x) → f x ≤ f y) :=
  rfl

/-- Logical equivalence unfolding `IsPseudoConvexOn`. -/
@[grind =]
theorem isPseudoConvexOn_iff {s : Set E} {f : E → ℝ} :
    IsPseudoConvexOn s f ↔
      Convex ℝ s ∧ Differentiable ℝ f ∧
        ∀ x ∈ s, ∀ y ∈ s, 0 ≤ inner ℝ (gradient f x) (y - x) → f x ≤ f y :=
  Iff.rfl

/-- The domain `s` of a pseudoconvex function is convex. -/
theorem IsPseudoConvexOn.convex {s : Set E} {f : E → ℝ} (hf : IsPseudoConvexOn s f) :
    Convex ℝ s :=
  hf.1

/-- A pseudoconvex function on `s` is everywhere differentiable on `E`. -/
theorem IsPseudoConvexOn.differentiable {s : Set E} {f : E → ℝ} (hf : IsPseudoConvexOn s f) :
    Differentiable ℝ f :=
  hf.2.1

/-- First-order monotonicity implication of `IsPseudoConvexOn`. -/
theorem IsPseudoConvexOn.le_of_inner_nonneg {s : Set E} {f : E → ℝ} (hf : IsPseudoConvexOn s f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) (hgrad : 0 ≤ inner ℝ (gradient f x) (y - x)) :
    f x ≤ f y :=
  hf.2.2 x hx y hy hgrad

/-- Pseudoconvexity restricts to convex subsets. -/
theorem IsPseudoConvexOn.mono {s t : Set E} {f : E → ℝ} (hf : IsPseudoConvexOn s f)
    (hts : t ⊆ s) (ht : Convex ℝ t) : IsPseudoConvexOn t f :=
  ⟨ht, hf.2.1, fun x hx y hy hgrad ↦ hf.2.2 x (hts hx) y (hts hy) hgrad⟩

private lemma hasDerivAt_segment_gradient {f : E → ℝ} (hdiff : Differentiable ℝ f)
    (a d : E) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ f (a + t • d)) (inner ℝ (gradient f (a + t₀ • d)) d) t₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ a + t • d) d t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const d).const_add a
  have hcomp := (hdiff (a + t₀ • d)).hasFDerivAt.comp_hasDerivAt t₀ hline
  simpa [Function.comp_def, inner_gradient_left] using hcomp

/-- Every differentiable convex function on `s` is pseudoconvex on `s`. -/
theorem ConvexOn.isPseudoConvexOn {s : Set E} {f : E → ℝ} (hf : ConvexOn ℝ s f)
    (hdiff : Differentiable ℝ f) : IsPseudoConvexOn s f := by
  refine ⟨hf.1, hdiff, fun x hx y hy hgrad ↦ ?_⟩
  have hg := hasDerivAt_segment_gradient hdiff x (y - x) 0
  simp only [zero_smul, add_zero] at hg
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x)) (𝓝[>] (0 : ℝ))
      (𝓝 (inner ℝ (gradient f x) (y - x))) := by
    have h0 := (hasDerivAt_iff_tendsto_slope_zero.mp hg).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
    simpa [smul_eq_mul] using h0
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hconv := hf.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    rw [hpt] at hconv
    simp only [smul_eq_mul] at hconv
    have hsub : f (x + t • (y - x)) - f x ≤ t * (f y - f x) := by linarith
    calc t⁻¹ * (f (x + t • (y - x)) - f x) ≤ t⁻¹ * (t * (f y - f x)) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht0.le)
      _ = f y - f x := by field_simp [ht0.ne']
  have hbound : inner ℝ (gradient f x) (y - x) ≤ f y - f x := le_of_tendsto hslope hle
  linarith

/-- Every pseudoconvex function on `s` is quasiconvex on `s`. -/
theorem IsPseudoConvexOn.quasiconvexOn {s : Set E} {f : E → ℝ} (hf : IsPseudoConvexOn s f) :
    QuasiconvexOn ℝ s f := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  by_contra! hlt
  have hz : a • x + b • y ∈ s := hf.1 hx hy ha hb hab
  set z : E := a • x + b • y
  have hfxz : f x < f z := (le_max_left _ _).trans_lt hlt
  have hfyz : f y < f z := (le_max_right _ _).trans_lt hlt
  have ha0 : 0 < a := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp [z] at hfyz
    · exact ha'
  have hb0 : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simp [z] at hfxz
    · exact hb'
  have hix : inner ℝ (gradient f z) (x - z) < 0 :=
    lt_of_not_ge fun h ↦ hfxz.not_ge (hf.le_of_inner_nonneg hz hx h)
  have hiy : inner ℝ (gradient f z) (y - z) < 0 :=
    lt_of_not_ge fun h ↦ hfyz.not_ge (hf.le_of_inner_nonneg hz hy h)
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z)
        = (a • x + b • y) - (a + b) • z := by module
      _ = z - (1 : ℝ) • z := by rw [hab]
      _ = 0 := by simp
  have hinner0 : inner ℝ (gradient f z) (a • (x - z) + b • (y - z)) = 0 := by
    rw [hcomb, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hinner0
  have hneg : a * inner ℝ (gradient f z) (x - z) + b * inner ℝ (gradient f z) (y - z) < 0 :=
    add_neg (mul_neg_of_pos_of_neg ha0 hix) (mul_neg_of_pos_of_neg hb0 hiy)
  linarith

/-- Every pseudoconvex function on `s` is semi-strictly quasiconvex on `s`. -/
theorem IsPseudoConvexOn.isSemiStrictlyQuasiconvexOn {s : Set E} {f : E → ℝ}
    (hf : IsPseudoConvexOn s f) : IsSemiStrictlyQuasiconvexOn s f := by
  refine ⟨hf.quasiconvexOn, fun x hx y hy hxy t ht0 ht1 ↦ ?_⟩
  have hle : f (t • x + (1 - t) • y) ≤ f y := by
    have hqc := (quasiconvexOn_iff_le_max.mp hf.quasiconvexOn).2 hx hy ht0.le
      (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
    rwa [max_eq_right hxy.le] at hqc
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  let γ : ℝ → E := fun u ↦ y + u • (x - y)
  have hγ_eq : ∀ u : ℝ, γ u = u • x + (1 - u) • y := fun u ↦ by dsimp [γ]; module
  set z : E := t • x + (1 - t) • y
  have hz_mem : z ∈ s := hf.1 hx hy ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
  have hz_eq : γ t = z := hγ_eq t
  have hloc : IsLocalMax (f ∘ γ) t := by
    refine Filter.Eventually.mono (Ioo_mem_nhds ht0 ht1) fun u ⟨hu0, hu1⟩ ↦ ?_
    change f (γ u) ≤ f (γ t)
    rw [hγ_eq u, hz_eq, heq]
    have hqc := (quasiconvexOn_iff_le_max.mp hf.quasiconvexOn).2 hx hy hu0.le
      (sub_nonneg.mpr hu1.le) (add_sub_cancel u 1)
    rwa [max_eq_right hxy.le] at hqc
  have hderiv : HasDerivAt (f ∘ γ) (inner ℝ (gradient f z) (x - y)) t := by
    have h := hasDerivAt_segment_gradient hf.2.1 y (x - y) t
    simpa [Function.comp_def, γ, hz_eq] using h
  have h0 : inner ℝ (gradient f z) (x - y) = 0 := by
    rw [← hderiv.deriv]
    exact hloc.deriv_eq_zero
  have hxz : x - z = (1 - t) • (x - y) := by dsimp [z]; module
  have hinner_xz : inner ℝ (gradient f z) (x - z) = 0 := by
    rw [hxz, real_inner_smul_right, h0, mul_zero]
  have hfzx : f z ≤ f x := hf.le_of_inner_nonneg hz_mem hx (le_of_eq hinner_xz.symm)
  linarith

/-- Any stationary point of a pseudoconvex function on `s` is a global minimizer on `s`. -/
theorem IsPseudoConvexOn.isMinOn_of_inner_nonneg {s : Set E} {f : E → ℝ}
    (hf : IsPseudoConvexOn s f) {x : E} (hx : x ∈ s)
    (hstat : ∀ y ∈ s, 0 ≤ inner ℝ (gradient f x) (y - x)) : IsMinOn f s x :=
  fun y hy ↦ hf.le_of_inner_nonneg hx hy (hstat y hy)

/-- Postcomposing a pseudoconvex function `f` on `s` with a differentiable strictly monotone
function `g : ℝ → ℝ` having `0 < deriv g (f x)` for all `x ∈ s` preserves pseudoconvexity. -/
theorem IsPseudoConvexOn.comp_differentiable_strictMono {s : Set E} {f : E → ℝ} {g : ℝ → ℝ}
    (hf : IsPseudoConvexOn s f) (hg_diff : Differentiable ℝ g) (hg_mono : StrictMono g)
    (hg_pos : ∀ x ∈ s, 0 < deriv g (f x)) : IsPseudoConvexOn s (g ∘ f) := by
  refine ⟨hf.1, hg_diff.comp hf.2.1, fun x hx y hy hgrad ↦ ?_⟩
  have hderiv : HasFDerivAt (g ∘ f) (deriv g (f x) • fderiv ℝ f x) x := by
    have hg' := (hg_diff (f x)).hasDerivAt
    exact hg'.comp_hasFDerivAt x (hf.2.1 x).hasFDerivAt
  have hgrad_eq : gradient (g ∘ f) x = deriv g (f x) • gradient f x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, hderiv.fderiv, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, real_inner_smul_left, inner_gradient_left]
  rw [hgrad_eq, real_inner_smul_left] at hgrad
  have hinner : 0 ≤ inner ℝ (gradient f x) (y - x) :=
    (mul_nonneg_iff_of_pos_left (hg_pos x hx)).mp hgrad
  exact hg_mono.monotone (hf.le_of_inner_nonneg hx hy hinner)

end PseudoConvex

end GeneralizedConvexity

section LevelSetsAndNormalCones

section LevelSets

/-- The strict lower level set `{y : E | f y < f x}` of `f : E → ℝ` at `x : E`. -/
@[expose]
def strictLowerLevelSet {E : Type*} (f : E → ℝ) (x : E) : Set E :=
  {y : E | f y < f x}

/-- Definitional equality for `strictLowerLevelSet`. -/
theorem strictLowerLevelSet_def {E : Type*} (f : E → ℝ) (x : E) :
    strictLowerLevelSet f x = {y : E | f y < f x} :=
  rfl

/-- Membership characterization for `strictLowerLevelSet`. -/
@[simp, grind =]
theorem mem_strictLowerLevelSet_iff {E : Type*} {f : E → ℝ} {x y : E} :
    y ∈ strictLowerLevelSet f x ↔ f y < f x :=
  Iff.rfl

/-- A point never lies in its own strict lower level set. -/
theorem self_notMem_strictLowerLevelSet {E : Type*} (f : E → ℝ) (x : E) :
    x ∉ strictLowerLevelSet f x :=
  lt_irrefl (f x)

/-- The lower level set `{y : E | f y ≤ f x}` of `f : E → ℝ` at `x : E`. -/
@[expose]
def lowerLevelSet {E : Type*} (f : E → ℝ) (x : E) : Set E :=
  {y : E | f y ≤ f x}

/-- Definitional equality for `lowerLevelSet`. -/
theorem lowerLevelSet_def {E : Type*} (f : E → ℝ) (x : E) :
    lowerLevelSet f x = {y : E | f y ≤ f x} :=
  rfl

/-- Membership characterization for `lowerLevelSet`. -/
@[simp, grind =]
theorem mem_lowerLevelSet_iff {E : Type*} {f : E → ℝ} {x y : E} :
    y ∈ lowerLevelSet f x ↔ f y ≤ f x :=
  Iff.rfl

/-- Every point belongs to its own lower level set. -/
theorem self_mem_lowerLevelSet {E : Type*} (f : E → ℝ) (x : E) : x ∈ lowerLevelSet f x :=
  mem_lowerLevelSet_iff.mpr le_rfl

/-- Strict lower level sets are contained in lower level sets. -/
theorem strictLowerLevelSet_subset_lowerLevelSet {E : Type*} (f : E → ℝ) (x : E) :
    strictLowerLevelSet f x ⊆ lowerLevelSet f x :=
  fun _ hy ↦ mem_lowerLevelSet_iff.mpr (le_of_lt (mem_strictLowerLevelSet_iff.mp hy))

/-- If `f` is upper pseudo-continuous, every `strictLowerLevelSet f x` is open. -/
theorem IsUpperPseudoContinuous.isOpen_strictLowerLevelSet {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} (hf : IsUpperPseudoContinuous f) (x : E) : IsOpen (strictLowerLevelSet f x) :=
  hf.isOpen_lt x

/-- If `f` is lower pseudo-continuous, every `lowerLevelSet f x` is closed. -/
theorem IsLowerPseudoContinuous.isClosed_lowerLevelSet {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} (hf : IsLowerPseudoContinuous f) (x : E) : IsClosed (lowerLevelSet f x) :=
  hf.isClosed_le x

/-- If `f` is globally quasiconvex, every `strictLowerLevelSet f x` is convex. -/
theorem QuasiconvexOn.convex_strictLowerLevelSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : QuasiconvexOn ℝ Set.univ f) (x : E) :
    Convex ℝ (strictLowerLevelSet f x) := by
  simpa [strictLowerLevelSet] using hf.convex_lt (f x)

/-- If `f` is globally quasiconvex, every `lowerLevelSet f x` is convex. -/
theorem QuasiconvexOn.convex_lowerLevelSet {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : QuasiconvexOn ℝ Set.univ f) (x : E) :
    Convex ℝ (lowerLevelSet f x) := by
  simpa [lowerLevelSet] using hf (f x)

/-- The Aussel–Hadjisavvas adjusted level set `S_f^a(x)` on a pseudo-metric space `E`:
when `strictLowerLevelSet f x` is nonempty, it equals
`lowerLevelSet f x ∩ Metric.cthickening (Metric.infDist x (strictLowerLevelSet f x))
(strictLowerLevelSet f x)`; otherwise it equals `lowerLevelSet f x`. -/
@[expose]
noncomputable def adjustedLevelSet {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) (x : E) :
    Set E :=
  have := Classical.propDecidable (strictLowerLevelSet f x).Nonempty
  if (strictLowerLevelSet f x).Nonempty then
    lowerLevelSet f x ∩
      Metric.cthickening (Metric.infDist x (strictLowerLevelSet f x)) (strictLowerLevelSet f x)
  else lowerLevelSet f x

/-- Definitional equality for `adjustedLevelSet`. -/
theorem adjustedLevelSet_def {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) (x : E) :
    adjustedLevelSet f x =
      (have := Classical.propDecidable (strictLowerLevelSet f x).Nonempty
      if (strictLowerLevelSet f x).Nonempty then
        lowerLevelSet f x ∩
          Metric.cthickening (Metric.infDist x (strictLowerLevelSet f x))
            (strictLowerLevelSet f x)
      else lowerLevelSet f x) :=
  rfl

/-- Expansion of `adjustedLevelSet` when `strictLowerLevelSet f x` is nonempty. -/
theorem adjustedLevelSet_of_nonempty {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} {x : E}
    (hne : (strictLowerLevelSet f x).Nonempty) :
    adjustedLevelSet f x =
      lowerLevelSet f x ∩
        Metric.cthickening (Metric.infDist x (strictLowerLevelSet f x))
          (strictLowerLevelSet f x) := by
  classical
  simp [adjustedLevelSet, hne]

/-- Expansion of `adjustedLevelSet` when `strictLowerLevelSet f x` is empty. -/
theorem adjustedLevelSet_of_empty {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} {x : E}
    (hemp : strictLowerLevelSet f x = ∅) :
    adjustedLevelSet f x = lowerLevelSet f x := by
  classical
  simp [adjustedLevelSet, hemp]

/-- Membership characterization for `adjustedLevelSet`. -/
@[simp, grind =]
theorem mem_adjustedLevelSet_iff {E : Type*} [PseudoMetricSpace E] {f : E → ℝ} {x y : E} :
    y ∈ adjustedLevelSet f x ↔
      y ∈ lowerLevelSet f x ∧
        ((strictLowerLevelSet f x).Nonempty →
          y ∈ Metric.cthickening (Metric.infDist x (strictLowerLevelSet f x))
            (strictLowerLevelSet f x)) := by
  classical
  by_cases hne : (strictLowerLevelSet f x).Nonempty
  · simp [adjustedLevelSet, hne]
  · simp [adjustedLevelSet, hne]

/-- Every strict lower level set is contained in the adjusted level set. -/
theorem strictLowerLevelSet_subset_adjustedLevelSet {E : Type*} [PseudoMetricSpace E]
    (f : E → ℝ) (x : E) : strictLowerLevelSet f x ⊆ adjustedLevelSet f x := fun y hy ↦ by
  rw [mem_adjustedLevelSet_iff]
  exact ⟨strictLowerLevelSet_subset_lowerLevelSet f x hy,
    fun _ ↦ Metric.self_subset_cthickening _ hy⟩

/-- Every adjusted level set is contained in the lower level set. -/
theorem adjustedLevelSet_subset_lowerLevelSet {E : Type*} [PseudoMetricSpace E]
    (f : E → ℝ) (x : E) : adjustedLevelSet f x ⊆ lowerLevelSet f x := fun _ hy ↦
  (mem_adjustedLevelSet_iff.mp hy).1

/-- Every point belongs to its own adjusted level set. -/
theorem self_mem_adjustedLevelSet {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) (x : E) :
    x ∈ adjustedLevelSet f x := by
  rw [mem_adjustedLevelSet_iff]
  refine ⟨self_mem_lowerLevelSet f x, fun hne ↦ ?_⟩
  rw [Metric.mem_cthickening_iff, Metric.infDist,
    ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]

/-- For a globally semi-strictly quasiconvex function on a real normed space, the adjusted level
set coincides with the lower level set everywhere. -/
theorem IsSemiStrictlyQuasiconvexOn.adjustedLevelSet_eq_lowerLevelSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : IsSemiStrictlyQuasiconvexOn Set.univ f) (x : E) :
    adjustedLevelSet f x = lowerLevelSet f x := by
  refine Subset.antisymm (adjustedLevelSet_subset_lowerLevelSet f x) fun y hy ↦ ?_
  rw [mem_adjustedLevelSet_iff]
  refine ⟨hy, fun ⟨a, ha⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_lowerLevelSet_iff.mp hy) with hfx | hlt
  · refine Metric.closure_subset_cthickening _ _ ?_
    have hlim :
        Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ • a + (1 - ((n : ℝ) + 2)⁻¹) • y)
          atTop (𝓝 y) := by
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsum : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ • a + (1 - ((n : ℝ) + 2)⁻¹) • y)
          atTop (𝓝 ((0 : ℝ) • a + (1 - (0 : ℝ)) • y)) :=
        (ht.smul_const a).add ((tendsto_const_nhds.sub ht).smul_const y)
      simpa using hsum
    refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    have hn_lt : ((n : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      exact Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [mem_strictLowerLevelSet_iff, ← hfx]
    exact hf.lt_of_lt (Set.mem_univ a) (Set.mem_univ y) (hfx ▸ ha) hn_pos hn_lt
  · exact Metric.self_subset_cthickening _ hlt

end LevelSets

section NormalCones

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The strict normal cone `N^s(x)` associated to `strictLowerLevelSet f x`, equal to `Set.univ`
when `strictLowerLevelSet f x` is empty. -/
@[expose]
noncomputable def strictNormalCone (f : E → ℝ) (x : E) : Set E :=
  have := Classical.propDecidable (strictLowerLevelSet f x).Nonempty
  if (strictLowerLevelSet f x).Nonempty then
    {xStar : E | ∀ y ∈ strictLowerLevelSet f x, inner ℝ xStar (y - x) ≤ 0}
  else Set.univ

/-- Definitional equality for `strictNormalCone`. -/
theorem strictNormalCone_def (f : E → ℝ) (x : E) :
    strictNormalCone f x =
      (have := Classical.propDecidable (strictLowerLevelSet f x).Nonempty
      if (strictLowerLevelSet f x).Nonempty then
        {xStar : E | ∀ y ∈ strictLowerLevelSet f x, inner ℝ xStar (y - x) ≤ 0}
      else Set.univ) :=
  rfl

/-- Expansion of `strictNormalCone` when `strictLowerLevelSet f x` is nonempty. -/
theorem strictNormalCone_of_nonempty {f : E → ℝ} {x : E}
    (hne : (strictLowerLevelSet f x).Nonempty) :
    strictNormalCone f x =
      {xStar : E | ∀ y ∈ strictLowerLevelSet f x, inner ℝ xStar (y - x) ≤ 0} := by
  classical
  simp [strictNormalCone, hne]

/-- Expansion of `strictNormalCone` when `strictLowerLevelSet f x` is empty. -/
theorem strictNormalCone_of_empty {f : E → ℝ} {x : E}
    (hemp : strictLowerLevelSet f x = ∅) :
    strictNormalCone f x = Set.univ := by
  classical
  simp [strictNormalCone, hemp]

/-- Universal membership characterization for `strictNormalCone`: valid whether or not
`strictLowerLevelSet f x` is nonempty. -/
@[grind =]
theorem mem_strictNormalCone_iff {f : E → ℝ} {x xStar : E} :
    xStar ∈ strictNormalCone f x ↔ ∀ y ∈ strictLowerLevelSet f x, inner ℝ xStar (y - x) ≤ 0 := by
  classical
  by_cases hne : (strictLowerLevelSet f x).Nonempty
  · simp [strictNormalCone, hne]
  · simp only [strictNormalCone, hne, ↓reduceIte, mem_univ, true_iff]
    exact fun y hy ↦ (hne ⟨y, hy⟩).elim

/-- The sublevel normal cone `N(x)` associated to `lowerLevelSet f x`. -/
@[expose]
def sublevelNormalCone (f : E → ℝ) (x : E) : Set E :=
  {xStar : E | ∀ y ∈ lowerLevelSet f x, inner ℝ xStar (y - x) ≤ 0}

/-- Definitional equality for `sublevelNormalCone`. -/
theorem sublevelNormalCone_def (f : E → ℝ) (x : E) :
    sublevelNormalCone f x = {xStar : E | ∀ y ∈ lowerLevelSet f x, inner ℝ xStar (y - x) ≤ 0} :=
  rfl

/-- Membership characterization for `sublevelNormalCone`. -/
@[grind =]
theorem mem_sublevelNormalCone_iff {f : E → ℝ} {x xStar : E} :
    xStar ∈ sublevelNormalCone f x ↔ ∀ y ∈ lowerLevelSet f x, inner ℝ xStar (y - x) ≤ 0 :=
  Iff.rfl

/-- The adjusted normal cone `N^a(x)` associated to `adjustedLevelSet f x`. -/
@[expose]
def adjustedNormalCone (f : E → ℝ) (x : E) : Set E :=
  {xStar : E | ∀ y ∈ adjustedLevelSet f x, inner ℝ xStar (y - x) ≤ 0}

/-- Definitional equality for `adjustedNormalCone`. -/
theorem adjustedNormalCone_def (f : E → ℝ) (x : E) :
    adjustedNormalCone f x =
      {xStar : E | ∀ y ∈ adjustedLevelSet f x, inner ℝ xStar (y - x) ≤ 0} :=
  rfl

/-- Membership characterization for `adjustedNormalCone`. -/
@[grind =]
theorem mem_adjustedNormalCone_iff {f : E → ℝ} {x xStar : E} :
    xStar ∈ adjustedNormalCone f x ↔ ∀ y ∈ adjustedLevelSet f x, inner ℝ xStar (y - x) ≤ 0 :=
  Iff.rfl

/-- Inclusion `sublevelNormalCone f x ⊆ adjustedNormalCone f x`. -/
theorem sublevelNormalCone_subset_adjustedNormalCone (f : E → ℝ) (x : E) :
    sublevelNormalCone f x ⊆ adjustedNormalCone f x :=
  fun _ hxStar y hy ↦ hxStar y (adjustedLevelSet_subset_lowerLevelSet f x hy)

/-- Inclusion `adjustedNormalCone f x ⊆ strictNormalCone f x`. -/
theorem adjustedNormalCone_subset_strictNormalCone (f : E → ℝ) (x : E) :
    adjustedNormalCone f x ⊆ strictNormalCone f x := fun _ hxStar ↦
  mem_strictNormalCone_iff.mpr fun y hy ↦
    hxStar y (strictLowerLevelSet_subset_adjustedLevelSet f x hy)

/-- Inclusion `sublevelNormalCone f x ⊆ strictNormalCone f x`. -/
theorem sublevelNormalCone_subset_strictNormalCone (f : E → ℝ) (x : E) :
    sublevelNormalCone f x ⊆ strictNormalCone f x :=
  (sublevelNormalCone_subset_adjustedNormalCone f x).trans
    (adjustedNormalCone_subset_strictNormalCone f x)

/-- For a globally semi-strictly quasiconvex function, `adjustedNormalCone f x` equals
`sublevelNormalCone f x`. -/
theorem IsSemiStrictlyQuasiconvexOn.adjustedNormalCone_eq_sublevelNormalCone {f : E → ℝ}
    (hf : IsSemiStrictlyQuasiconvexOn Set.univ f) (x : E) :
    adjustedNormalCone f x = sublevelNormalCone f x := by
  ext xStar
  simp only [mem_adjustedNormalCone_iff, mem_sublevelNormalCone_iff,
    hf.adjustedLevelSet_eq_lowerLevelSet x]

private lemma zero_mem_polarAt (S : Set E) (x : E) :
    (0 : E) ∈ {xStar : E | ∀ y ∈ S, inner ℝ xStar (y - x) ≤ 0} := fun _ _ ↦ by
  simp

private lemma smul_mem_polarAt (S : Set E) (x : E) {c : ℝ} (hc : 0 ≤ c) {xStar : E}
    (hxStar : xStar ∈ {xStar : E | ∀ y ∈ S, inner ℝ xStar (y - x) ≤ 0}) :
    c • xStar ∈ {xStar : E | ∀ y ∈ S, inner ℝ xStar (y - x) ≤ 0} := fun y hy ↦ by
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hxStar y hy)

private lemma convex_polarAt (S : Set E) (x : E) :
    Convex ℝ {xStar : E | ∀ y ∈ S, inner ℝ xStar (y - x) ≤ 0} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb _ y hy
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx₁ y hy))
    (mul_nonpos_of_nonneg_of_nonpos hb (hx₂ y hy))

private lemma isClosed_polarAt (S : Set E) (x : E) :
    IsClosed {xStar : E | ∀ y ∈ S, inner ℝ xStar (y - x) ≤ 0} := by
  have heq : {xStar : E | ∀ y ∈ S, inner ℝ xStar (y - x) ≤ 0} =
      ⋂ y ∈ S, {xStar : E | inner ℝ xStar (y - x) ≤ 0} := by
    ext xStar
    simp
  rw [heq]
  exact isClosed_biInter fun y _ ↦
    isClosed_le (Continuous.inner continuous_id continuous_const) continuous_const

/-- Zero lies in `strictNormalCone f x`. -/
theorem zero_mem_strictNormalCone (f : E → ℝ) (x : E) : (0 : E) ∈ strictNormalCone f x :=
  mem_strictNormalCone_iff.mpr (zero_mem_polarAt _ x)

/-- Zero lies in `sublevelNormalCone f x`. -/
theorem zero_mem_sublevelNormalCone (f : E → ℝ) (x : E) : (0 : E) ∈ sublevelNormalCone f x :=
  zero_mem_polarAt _ x

/-- Zero lies in `adjustedNormalCone f x`. -/
theorem zero_mem_adjustedNormalCone (f : E → ℝ) (x : E) : (0 : E) ∈ adjustedNormalCone f x :=
  zero_mem_polarAt _ x

/-- `strictNormalCone f x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_strictNormalCone {f : E → ℝ} {x : E} {c : ℝ} (hc : 0 ≤ c) {xStar : E}
    (hxStar : xStar ∈ strictNormalCone f x) : c • xStar ∈ strictNormalCone f x :=
  mem_strictNormalCone_iff.mpr (smul_mem_polarAt _ x hc (mem_strictNormalCone_iff.mp hxStar))

/-- `sublevelNormalCone f x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_sublevelNormalCone {f : E → ℝ} {x : E} {c : ℝ} (hc : 0 ≤ c) {xStar : E}
    (hxStar : xStar ∈ sublevelNormalCone f x) : c • xStar ∈ sublevelNormalCone f x :=
  smul_mem_polarAt _ x hc hxStar

/-- `adjustedNormalCone f x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_adjustedNormalCone {f : E → ℝ} {x : E} {c : ℝ} (hc : 0 ≤ c) {xStar : E}
    (hxStar : xStar ∈ adjustedNormalCone f x) : c • xStar ∈ adjustedNormalCone f x :=
  smul_mem_polarAt _ x hc hxStar

/-- `strictNormalCone f x` is convex. -/
theorem convex_strictNormalCone (f : E → ℝ) (x : E) : Convex ℝ (strictNormalCone f x) := by
  have heq : strictNormalCone f x =
      {xStar : E | ∀ y ∈ strictLowerLevelSet f x, inner ℝ xStar (y - x) ≤ 0} := by
    ext xStar; exact mem_strictNormalCone_iff
  rw [heq]
  exact convex_polarAt _ x

/-- `sublevelNormalCone f x` is convex. -/
theorem convex_sublevelNormalCone (f : E → ℝ) (x : E) : Convex ℝ (sublevelNormalCone f x) :=
  convex_polarAt _ x

/-- `adjustedNormalCone f x` is convex. -/
theorem convex_adjustedNormalCone (f : E → ℝ) (x : E) : Convex ℝ (adjustedNormalCone f x) :=
  convex_polarAt _ x

/-- `strictNormalCone f x` is closed. -/
theorem isClosed_strictNormalCone (f : E → ℝ) (x : E) : IsClosed (strictNormalCone f x) := by
  have heq : strictNormalCone f x =
      {xStar : E | ∀ y ∈ strictLowerLevelSet f x, inner ℝ xStar (y - x) ≤ 0} := by
    ext xStar; exact mem_strictNormalCone_iff
  rw [heq]
  exact isClosed_polarAt _ x

/-- `sublevelNormalCone f x` is closed. -/
theorem isClosed_sublevelNormalCone (f : E → ℝ) (x : E) : IsClosed (sublevelNormalCone f x) :=
  isClosed_polarAt _ x

/-- `adjustedNormalCone f x` is closed. -/
theorem isClosed_adjustedNormalCone (f : E → ℝ) (x : E) : IsClosed (adjustedNormalCone f x) :=
  isClosed_polarAt _ x

end NormalCones

section OrderInvariance

/-- Order-equivalent functions share the same `strictLowerLevelSet`. -/
theorem strictLowerLevelSet_eq_of_lt_iff {E : Type*} {f u : E → ℝ}
    (hlt : ∀ a b : E, u a < u b ↔ f a < f b) (x : E) :
    strictLowerLevelSet u x = strictLowerLevelSet f x := by
  ext y
  exact hlt y x

/-- Order-equivalent functions share the same `lowerLevelSet`. -/
theorem lowerLevelSet_eq_of_lt_iff {E : Type*} {f u : E → ℝ}
    (hlt : ∀ a b : E, u a < u b ↔ f a < f b) (x : E) :
    lowerLevelSet u x = lowerLevelSet f x := by
  ext y
  simp only [mem_lowerLevelSet_iff, ← not_lt, hlt x y]

/-- Order-equivalent functions share the same `adjustedLevelSet`. -/
theorem adjustedLevelSet_eq_of_lt_iff {E : Type*} [PseudoMetricSpace E] {f u : E → ℝ}
    (hlt : ∀ a b : E, u a < u b ↔ f a < f b) (x : E) :
    adjustedLevelSet u x = adjustedLevelSet f x := by
  ext y
  simp only [mem_adjustedLevelSet_iff, lowerLevelSet_eq_of_lt_iff hlt x,
    strictLowerLevelSet_eq_of_lt_iff hlt x]

/-- Order-equivalent functions share the same `strictNormalCone`. -/
theorem strictNormalCone_eq_of_lt_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f u : E → ℝ} (hlt : ∀ a b : E, u a < u b ↔ f a < f b) (x : E) :
    strictNormalCone u x = strictNormalCone f x := by
  ext xStar
  simp only [mem_strictNormalCone_iff, strictLowerLevelSet_eq_of_lt_iff hlt x]

/-- Order-equivalent functions share the same `sublevelNormalCone`. -/
theorem sublevelNormalCone_eq_of_lt_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f u : E → ℝ} (hlt : ∀ a b : E, u a < u b ↔ f a < f b) (x : E) :
    sublevelNormalCone u x = sublevelNormalCone f x := by
  ext xStar
  simp only [mem_sublevelNormalCone_iff, lowerLevelSet_eq_of_lt_iff hlt x]

/-- Order-equivalent functions share the same `adjustedNormalCone`. -/
theorem adjustedNormalCone_eq_of_lt_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f u : E → ℝ} (hlt : ∀ a b : E, u a < u b ↔ f a < f b) (x : E) :
    adjustedNormalCone u x = adjustedNormalCone f x := by
  ext xStar
  simp only [mem_adjustedNormalCone_iff, adjustedLevelSet_eq_of_lt_iff hlt x]

/-- Postcomposing `f` by a function `g : ℝ → ℝ` strictly monotone on `Set.range f` preserves
`strictLowerLevelSet`. -/
theorem strictLowerLevelSet_comp_strictMonoOn {E : Type*} {f : E → ℝ} {g : ℝ → ℝ}
    (hg : StrictMonoOn g (Set.range f)) (x : E) :
    strictLowerLevelSet (g ∘ f) x = strictLowerLevelSet f x :=
  strictLowerLevelSet_eq_of_lt_iff
    (fun a b ↦ hg.lt_iff_lt (Set.mem_range_self a) (Set.mem_range_self b)) x

/-- Postcomposing `f` by a globally strictly monotone function preserves `strictLowerLevelSet`. -/
theorem strictLowerLevelSet_comp_strictMono {E : Type*} {f : E → ℝ} {g : ℝ → ℝ}
    (hg : StrictMono g) (x : E) :
    strictLowerLevelSet (g ∘ f) x = strictLowerLevelSet f x :=
  strictLowerLevelSet_comp_strictMonoOn (hg.strictMonoOn _) x

/-- Postcomposing `f` by a globally strictly monotone function preserves `lowerLevelSet`. -/
theorem lowerLevelSet_comp_strictMono {E : Type*} {f : E → ℝ} {g : ℝ → ℝ}
    (hg : StrictMono g) (x : E) :
    lowerLevelSet (g ∘ f) x = lowerLevelSet f x :=
  lowerLevelSet_eq_of_lt_iff (fun _ _ ↦ hg.lt_iff_lt) x

/-- Postcomposing `f` by a globally strictly monotone function preserves `adjustedLevelSet`. -/
theorem adjustedLevelSet_comp_strictMono {E : Type*} [PseudoMetricSpace E] {f : E → ℝ}
    {g : ℝ → ℝ} (hg : StrictMono g) (x : E) :
    adjustedLevelSet (g ∘ f) x = adjustedLevelSet f x :=
  adjustedLevelSet_eq_of_lt_iff (fun _ _ ↦ hg.lt_iff_lt) x

/-- Postcomposing `f` by a globally strictly monotone function preserves `strictNormalCone`. -/
theorem strictNormalCone_comp_strictMono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : ℝ → ℝ} (hg : StrictMono g) (x : E) :
    strictNormalCone (g ∘ f) x = strictNormalCone f x :=
  strictNormalCone_eq_of_lt_iff (fun _ _ ↦ hg.lt_iff_lt) x

/-- Postcomposing `f` by a globally strictly monotone function preserves `sublevelNormalCone`. -/
theorem sublevelNormalCone_comp_strictMono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : ℝ → ℝ} (hg : StrictMono g) (x : E) :
    sublevelNormalCone (g ∘ f) x = sublevelNormalCone f x :=
  sublevelNormalCone_eq_of_lt_iff (fun _ _ ↦ hg.lt_iff_lt) x

/-- Postcomposing `f` by a globally strictly monotone function preserves `adjustedNormalCone`. -/
theorem adjustedNormalCone_comp_strictMono {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {g : ℝ → ℝ} (hg : StrictMono g) (x : E) :
    adjustedNormalCone (g ∘ f) x = adjustedNormalCone f x :=
  adjustedNormalCone_eq_of_lt_iff (fun _ _ ↦ hg.lt_iff_lt) x

end OrderInvariance

end LevelSetsAndNormalCones

section MintyOptimality

section UnconditionalNecessity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Minty necessary optimality condition for `sublevelNormalCone`**: if `xHat` minimizes `f` on
`X`, then `0 ≤ inner ℝ yStar (y - xHat)` for every `y ∈ X` and every
`yStar ∈ sublevelNormalCone f y`. Requires no convexity on `X`, no regularity on `f`, and no
completeness on `E`. -/
theorem forall_inner_nonneg_sublevelNormalCone_of_isMinOn {X : Set E} {f : E → ℝ} {xHat : E}
    (hmin : IsMinOn f X xHat) :
    ∀ y ∈ X, ∀ yStar ∈ sublevelNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat) := by
  intro y hy yStar hyStar
  have hmem : xHat ∈ lowerLevelSet f y := mem_lowerLevelSet_iff.mpr (hmin hy)
  have hle : inner ℝ yStar (xHat - y) ≤ 0 := hyStar xHat hmem
  have hneg : y - xHat = -(xHat - y) := by abel
  rw [hneg, inner_neg_right, neg_nonneg]
  exact hle

/-- **Repaired necessity for `adjustedNormalCone` under semi-strict quasiconvexity**: when `f` is
globally semi-strictly quasiconvex, `adjustedNormalCone f y = sublevelNormalCone f y`, so every
minimizer `xHat` of `f` on `X` satisfies the Minty inequality for `adjustedNormalCone`. -/
theorem forall_inner_nonneg_adjustedNormalCone_of_isMinOn {X : Set E} {f : E → ℝ} {xHat : E}
    (hf_ssq : IsSemiStrictlyQuasiconvexOn Set.univ f) (hmin : IsMinOn f X xHat) :
    ∀ y ∈ X, ∀ yStar ∈ adjustedNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat) := by
  intro y hy yStar hyStar
  rw [hf_ssq.adjustedNormalCone_eq_sublevelNormalCone y] at hyStar
  exact forall_inner_nonneg_sublevelNormalCone_of_isMinOn hmin y hy yStar hyStar

/-- **Unconstrained necessity for `adjustedNormalCone` on `Set.univ`**: if `xHat` is a global
minimizer of `f` on `Set.univ`, then the Minty inequality holds for `adjustedNormalCone` with no
assumptions on `f`. -/
theorem forall_inner_nonneg_adjustedNormalCone_of_isMinOn_univ {f : E → ℝ} {xHat : E}
    (hmin : IsMinOn f Set.univ xHat) :
    ∀ y : E, ∀ yStar ∈ adjustedNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat) := by
  intro y yStar hyStar
  by_cases hne : (strictLowerLevelSet f y).Nonempty
  · obtain ⟨a, ha⟩ := hne
    have hlt : f xHat < f y := (hmin (Set.mem_univ a)).trans_lt ha
    have hle : inner ℝ yStar (xHat - y) ≤ 0 :=
      hyStar xHat (strictLowerLevelSet_subset_adjustedLevelSet f y hlt)
    have hneg : y - xHat = -(xHat - y) := by abel
    rw [hneg, inner_neg_right, neg_nonneg]
    exact hle
  · have hemp : strictLowerLevelSet f y = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hadj : adjustedLevelSet f y = lowerLevelSet f y := adjustedLevelSet_of_empty hemp
    have hle : inner ℝ yStar (xHat - y) ≤ 0 :=
      hyStar xHat (hadj ▸ mem_lowerLevelSet_iff.mpr (hmin (Set.mem_univ y)))
    have hneg : y - xHat = -(xHat - y) := by abel
    rw [hneg, inner_neg_right, neg_nonneg]
    exact hle

/-- **Strict-minimizer necessity for `adjustedNormalCone`**: if `xHat` strictly minimizes `f` on `X`
(`f xHat < f y` for all `y ∈ X` with `y ≠ xHat`), then the Minty inequality holds for
`adjustedNormalCone` with no assumptions on `f` or `X`. -/
theorem forall_inner_nonneg_adjustedNormalCone_of_strict_isMinOn {X : Set E} {f : E → ℝ}
    {xHat : E} (hstrict : ∀ y ∈ X, y ≠ xHat → f xHat < f y) :
    ∀ y ∈ X, ∀ yStar ∈ adjustedNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat) := by
  intro y hy yStar hyStar
  rcases eq_or_ne y xHat with rfl | hne
  · simp
  · have hle : inner ℝ yStar (xHat - y) ≤ 0 :=
      hyStar xHat (strictLowerLevelSet_subset_adjustedLevelSet f y (hstrict y hy hne))
    have hneg : y - xHat = -(xHat - y) := by abel
    rw [hneg, inner_neg_right, neg_nonneg]
    exact hle

end UnconditionalNecessity

section HilbertSufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma false_of_segment_strict_inner_neg {xHat y z zStar : E} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hz : z = t • xHat + (1 - t) • y)
    (hyz : inner ℝ zStar (y - z) < 0) (hzx : 0 ≤ inner ℝ zStar (z - xHat)) : False := by
  have hrel : (1 - t) • (y - z) = t • (z - xHat) := by
    rw [hz]
    module
  have hinner : (1 - t) * inner ℝ zStar (y - z) = t * inner ℝ zStar (z - xHat) := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, hrel]
  have hlhs : (1 - t) * inner ℝ zStar (y - z) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr ht1) hyz
  have hrhs : 0 ≤ t * inner ℝ zStar (z - xHat) := mul_nonneg ht0.le hzx
  linarith

private lemma exists_intermediate_on_segment {X : Set E} (hX : Convex ℝ X) {f : E → ℝ}
    (hf_cont : Continuous f) {xHat y : E} (hxHat : xHat ∈ X) (hy : y ∈ X) (hlt : f y < f xHat) :
    ∃ (t : ℝ) (z : E), 0 < t ∧ t < 1 ∧ z = t • xHat + (1 - t) • y ∧
      z ∈ X ∧ f y < f z ∧ f z < f xHat := by
  let γ : ℝ → E := fun t ↦ t • xHat + (1 - t) • y
  have hγ_cont : Continuous (f ∘ γ) :=
    hf_cont.comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))
  let m : ℝ := (f y + f xHat) / 2
  have h0 : (f ∘ γ) 0 = f y := by simp [γ]
  have h1 : (f ∘ γ) 1 = f xHat := by simp [γ]
  have hm_mem : m ∈ Set.Icc ((f ∘ γ) 0) ((f ∘ γ) 1) := by
    rw [h0, h1]
    dsimp only [m]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht_Icc, hft⟩ := intermediate_value_Icc zero_le_one hγ_cont.continuousOn hm_mem
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht_Icc.1 ?_
    rintro rfl
    rw [h0] at hft
    dsimp only [m] at hft
    linarith
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne ht_Icc.2 ?_
    rintro rfl
    rw [h1] at hft
    dsimp only [m] at hft
    linarith
  have hfz : f (γ t) = m := hft
  refine ⟨t, γ t, ht0, ht1, rfl,
    hX hxHat hy ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1), ?_, ?_⟩
  · rw [hfz]; dsimp only [m]; linarith
  · rw [hfz]; dsimp only [m]; linarith

variable [CompleteSpace E]

private lemma separate_open_convex_strictLower {f : E → ℝ} (hf_cont : Continuous f)
    (hf_qc : QuasiconvexOn ℝ Set.univ f) (z : E) :
    ∃ zStar : E, ∀ w ∈ strictLowerLevelSet f z, inner ℝ zStar (w - z) < 0 := by
  have hconv : Convex ℝ (strictLowerLevelSet f z) :=
    QuasiconvexOn.convex_strictLowerLevelSet hf_qc z
  have hopen : IsOpen (strictLowerLevelSet f z) :=
    (IsUpperPseudoContinuous.of_continuous hf_cont).isOpen_strictLowerLevelSet z
  obtain ⟨φ, hφ⟩ :=
    geometric_hahn_banach_open_point hconv hopen (self_notMem_strictLowerLevelSet f z)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm φ, fun w hw ↦ ?_⟩
  rw [inner_sub_right, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
    sub_lt_zero]
  exact hφ w hw

/-- **Minty sufficient optimality condition for `strictNormalCone`**: on a real Hilbert space `E`,
if `X` is convex, `f : E → ℝ` is continuous and globally quasiconvex, `xHat ∈ X`, and
`0 ≤ inner ℝ yStar (y - xHat)` holds for all `y ∈ X` and `yStar ∈ strictNormalCone f y`, then
`IsMinOn f X xHat`. -/
theorem isMinOn_of_forall_inner_nonneg_strictNormalCone {X : Set E} (hX : Convex ℝ X)
    {f : E → ℝ} (hf_cont : Continuous f) (hf_qc : QuasiconvexOn ℝ Set.univ f) {xHat : E}
    (hxHat : xHat ∈ X)
    (hMVI : ∀ y ∈ X, ∀ yStar ∈ strictNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat)) :
    IsMinOn f X xHat := by
  by_contra hnot
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, not_forall, not_le] at hnot
  obtain ⟨y, hy, hlt⟩ := hnot
  obtain ⟨t, z, ht0, ht1, hz_eq, hzX, hyz_lt, _⟩ :=
    exists_intermediate_on_segment hX hf_cont hxHat hy hlt
  obtain ⟨zStar, hzStar⟩ := separate_open_convex_strictLower hf_cont hf_qc z
  have hzStar_cone : zStar ∈ strictNormalCone f z :=
    mem_strictNormalCone_iff.mpr fun w hw ↦ (hzStar w hw).le
  exact false_of_segment_strict_inner_neg ht0 ht1 hz_eq (hzStar y hyz_lt)
    (hMVI z hzX zStar hzStar_cone)

/-- **Minty sufficient optimality condition for `adjustedNormalCone`**: on a real Hilbert space `E`,
if `X` is convex, `f : E → ℝ` is continuous and globally quasiconvex, `xHat ∈ X`, and
`0 ≤ inner ℝ yStar (y - xHat)` holds for all `y ∈ X` and `yStar ∈ adjustedNormalCone f y`, then
`IsMinOn f X xHat`. Requires no finite-dimensionality assumption on `E`. -/
theorem isMinOn_of_forall_inner_nonneg_adjustedNormalCone {X : Set E} (hX : Convex ℝ X)
    {f : E → ℝ} (hf_cont : Continuous f) (hf_qc : QuasiconvexOn ℝ Set.univ f) {xHat : E}
    (hxHat : xHat ∈ X)
    (hMVI : ∀ y ∈ X, ∀ yStar ∈ adjustedNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat)) :
    IsMinOn f X xHat := by
  by_contra hnot
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, not_forall, not_le] at hnot
  obtain ⟨y, hy, hlt⟩ := hnot
  obtain ⟨t, z, ht0, ht1, hz_eq, hzX, hyz_lt, _⟩ :=
    exists_intermediate_on_segment hX hf_cont hxHat hy hlt
  set S : Set E := strictLowerLevelSet f z
  have hS_ne : S.Nonempty := ⟨y, hyz_lt⟩
  have hS_conv : Convex ℝ S := QuasiconvexOn.convex_strictLowerLevelSet hf_qc z
  set ρ : ℝ := Metric.infDist z S
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := z) (s := S)) with hρ0 | hρ_pos
  · obtain ⟨zStar, hzStar⟩ := separate_open_convex_strictLower hf_cont hf_qc z
    have hclosed_half : IsClosed {w : E | inner ℝ zStar (w - z) ≤ 0} :=
      isClosed_le (Continuous.inner continuous_const (continuous_id.sub continuous_const))
        continuous_const
    have hS_sub_half : closure S ⊆ {w : E | inner ℝ zStar (w - z) ≤ 0} :=
      closure_minimal (fun w hw ↦ (hzStar w hw).le) hclosed_half
    have hρ0' : ρ = 0 := hρ0.symm
    have hadj_sub : adjustedLevelSet f z ⊆ closure S := by
      intro w hw
      have hct := (mem_adjustedLevelSet_iff.mp hw).2 hS_ne
      change w ∈ Metric.cthickening ρ S at hct
      rwa [hρ0', Metric.cthickening_zero] at hct
    have hzStar_cone : zStar ∈ adjustedNormalCone f z :=
      fun w hw ↦ hS_sub_half (hadj_sub hw)
    exact false_of_segment_strict_inner_neg ht0 ht1 hz_eq (hzStar y hyz_lt)
      (hMVI z hzX zStar hzStar_cone)
  · set K : Set E := closure S
    have hK_ne : K.Nonempty := hS_ne.closure
    have hK_comp : IsComplete K := isClosed_closure.isComplete
    have hK_conv : Convex ℝ K := hS_conv.closure
    set p : E := GameTheory.hilbertProjection K hK_ne hK_comp hK_conv z
    have hp_vi : ∀ w ∈ K, inner ℝ (z - p) (w - p) ≤ 0 :=
      fun _ hw ↦ GameTheory.inner_hilbertProjection_le_zero hK_ne hK_comp hK_conv z hw
    have hp_norm : ‖z - p‖ = ρ := by
      rw [GameTheory.norm_sub_hilbertProjection_eq_iInf]
      have hdist_eq : (⨅ w : ↥K, ‖z - w.val‖) = ⨅ w : ↥K, dist z w.val := by
        refine iInf_congr fun w ↦ (dist_eq_norm z w.val).symm
      rw [hdist_eq, ← Metric.infDist_eq_iInf]
      exact Metric.infDist_closure
    set zStar : E := z - p
    have hzStar_cone : zStar ∈ adjustedNormalCone f z := by
      intro w hw
      have hct := (mem_adjustedLevelSet_iff.mp hw).2 hS_ne
      change w ∈ Metric.cthickening ρ S at hct
      rw [Metric.mem_cthickening_iff] at hct
      have hinf_le : Metric.infDist w S ≤ ρ := by
        rw [Metric.infDist]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hct).trans_eq
          (ENNReal.toReal_ofReal hρ_pos.le)
      refine le_of_not_gt fun hpos ↦ ?_
      set ε : ℝ := inner ℝ zStar (w - z) / (2 * ρ)
      have hε_pos : 0 < ε := div_pos hpos (by positivity)
      obtain ⟨a, haS, hwa⟩ :=
        (Metric.infDist_lt_iff hS_ne).mp (hinf_le.trans_lt (lt_add_of_pos_right ρ hε_pos))
      rw [dist_eq_norm] at hwa
      have hsplit : w - z = (w - a) + (a - p) - (z - p) := by module
      have hap : inner ℝ zStar (a - p) ≤ 0 := hp_vi a (subset_closure haS)
      have hwa_inner : inner ℝ zStar (w - a) ≤ ‖zStar‖ * ‖w - a‖ := real_inner_le_norm _ _
      have hzz : inner ℝ zStar (z - p) = ‖zStar‖ ^ 2 := real_inner_self_eq_norm_sq zStar
      have hbound : inner ℝ zStar (w - z) ≤ ρ * ε := by
        rw [hsplit, inner_sub_right, inner_add_right, hzz, hp_norm]
        nlinarith [norm_nonneg zStar]
      have hhalf : ρ * ε = inner ℝ zStar (w - z) / 2 := by
        calc ρ * ε = (ρ / ρ) * (inner ℝ zStar (w - z) / 2) := by
              dsimp only [ε]
              ring
          _ = inner ℝ zStar (w - z) / 2 := by
              rw [div_self hρ_pos.ne', one_mul]
      linarith
    have hyz_inner : inner ℝ zStar (y - z) < 0 := by
      have hsplit : y - z = (y - p) - (z - p) := by module
      have hyp : inner ℝ zStar (y - p) ≤ 0 := hp_vi y (subset_closure hyz_lt)
      have hzz : inner ℝ zStar (z - p) = ‖zStar‖ ^ 2 := real_inner_self_eq_norm_sq zStar
      rw [hsplit, inner_sub_right, hzz, hp_norm]
      nlinarith [sq_pos_of_pos hρ_pos]
    exact false_of_segment_strict_inner_neg ht0 ht1 hz_eq hyz_inner
      (hMVI z hzX zStar hzStar_cone)

/-- **Full Minty adjusted-normal-cone characterization** for continuous semi-strictly quasiconvex
functions on a real Hilbert space: for `xHat ∈ X`, `IsMinOn f X xHat` holds if and only if
`0 ≤ inner ℝ yStar (y - xHat)` for all `y ∈ X` and `yStar ∈ adjustedNormalCone f y`. -/
theorem isMinOn_iff_forall_inner_nonneg_adjustedNormalCone {X : Set E} (hX : Convex ℝ X)
    {f : E → ℝ} (hf_cont : Continuous f) (hf_ssq : IsSemiStrictlyQuasiconvexOn Set.univ f)
    {xHat : E} (hxHat : xHat ∈ X) :
    IsMinOn f X xHat ↔
      ∀ y ∈ X, ∀ yStar ∈ adjustedNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat) :=
  ⟨forall_inner_nonneg_adjustedNormalCone_of_isMinOn hf_ssq,
    isMinOn_of_forall_inner_nonneg_adjustedNormalCone hX hf_cont hf_ssq.quasiconvexOn hxHat⟩

/-- **Unconstrained Minty adjusted-normal-cone characterization** on `Set.univ` for continuous
quasiconvex functions on a real Hilbert space. -/
theorem isMinOn_univ_iff_forall_inner_nonneg_adjustedNormalCone {f : E → ℝ}
    (hf_cont : Continuous f) (hf_qc : QuasiconvexOn ℝ Set.univ f) (xHat : E) :
    IsMinOn f Set.univ xHat ↔
      ∀ y : E, ∀ yStar ∈ adjustedNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat) :=
  ⟨fun hmin y yStar hyStar ↦
      forall_inner_nonneg_adjustedNormalCone_of_isMinOn_univ hmin y yStar hyStar,
    fun hMVI ↦ isMinOn_of_forall_inner_nonneg_adjustedNormalCone convex_univ hf_cont hf_qc
      (Set.mem_univ xHat) fun y _ yStar hyStar ↦ hMVI y yStar hyStar⟩

end HilbertSufficiency

section PseudoContinuousSufficiency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Minty sufficient optimality condition for `strictNormalCone` under pseudo-continuity**: on a
real Hilbert space `E`, continuity in `isMinOn_of_forall_inner_nonneg_strictNormalCone` may be
weakened to `IsPseudoContinuous f` via Scalzo's continuous order-equivalent representation. -/
theorem isMinOn_of_forall_inner_nonneg_strictNormalCone_of_isPseudoContinuous {X : Set E}
    (hX : Convex ℝ X) {f : E → ℝ} (hf_pc : IsPseudoContinuous f)
    (hf_qc : QuasiconvexOn ℝ Set.univ f) {xHat : E} (hxHat : xHat ∈ X)
    (hMVI : ∀ y ∈ X, ∀ yStar ∈ strictNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat)) :
    IsMinOn f X xHat := by
  obtain ⟨u, hu_cont, hu_le, hu_lt⟩ := exists_continuous_order_equiv_of_isPseudoContinuous hf_pc
  have hu_qc : QuasiconvexOn ℝ Set.univ u :=
    QuasiconvexOn.of_lt_iff_lt hf_qc fun a _ b _ ↦ hu_lt a b
  have hu_MVI : ∀ y ∈ X, ∀ yStar ∈ strictNormalCone u y, 0 ≤ inner ℝ yStar (y - xHat) := by
    intro y hy yStar hyStar
    rw [strictNormalCone_eq_of_lt_iff hu_lt y] at hyStar
    exact hMVI y hy yStar hyStar
  have hu_min := isMinOn_of_forall_inner_nonneg_strictNormalCone hX hu_cont hu_qc hxHat hu_MVI
  intro y hy
  exact (hu_le xHat y).mp (hu_min hy)

/-- **Minty sufficient optimality condition for `adjustedNormalCone` under pseudo-continuity**: on
a real Hilbert space `E`, continuity in `isMinOn_of_forall_inner_nonneg_adjustedNormalCone` may be
weakened to `IsPseudoContinuous f`. -/
theorem isMinOn_of_forall_inner_nonneg_adjustedNormalCone_of_isPseudoContinuous {X : Set E}
    (hX : Convex ℝ X) {f : E → ℝ} (hf_pc : IsPseudoContinuous f)
    (hf_qc : QuasiconvexOn ℝ Set.univ f) {xHat : E} (hxHat : xHat ∈ X)
    (hMVI : ∀ y ∈ X, ∀ yStar ∈ adjustedNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat)) :
    IsMinOn f X xHat := by
  obtain ⟨u, hu_cont, hu_le, hu_lt⟩ := exists_continuous_order_equiv_of_isPseudoContinuous hf_pc
  have hu_qc : QuasiconvexOn ℝ Set.univ u :=
    QuasiconvexOn.of_lt_iff_lt hf_qc fun a _ b _ ↦ hu_lt a b
  have hu_MVI : ∀ y ∈ X, ∀ yStar ∈ adjustedNormalCone u y, 0 ≤ inner ℝ yStar (y - xHat) := by
    intro y hy yStar hyStar
    rw [adjustedNormalCone_eq_of_lt_iff hu_lt y] at hyStar
    exact hMVI y hy yStar hyStar
  have hu_min := isMinOn_of_forall_inner_nonneg_adjustedNormalCone hX hu_cont hu_qc hxHat hu_MVI
  intro y hy
  exact (hu_le xHat y).mp (hu_min hy)

/-- **Full Minty adjusted-normal-cone characterization under pseudo-continuity** for globally
semi-strictly quasiconvex functions on a real Hilbert space. -/
theorem isMinOn_iff_forall_inner_nonneg_adjustedNormalCone_of_isPseudoContinuous {X : Set E}
    (hX : Convex ℝ X) {f : E → ℝ} (hf_pc : IsPseudoContinuous f)
    (hf_ssq : IsSemiStrictlyQuasiconvexOn Set.univ f) {xHat : E} (hxHat : xHat ∈ X) :
    IsMinOn f X xHat ↔
      ∀ y ∈ X, ∀ yStar ∈ adjustedNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat) :=
  ⟨forall_inner_nonneg_adjustedNormalCone_of_isMinOn hf_ssq,
    isMinOn_of_forall_inner_nonneg_adjustedNormalCone_of_isPseudoContinuous hX hf_pc
      hf_ssq.quasiconvexOn hxHat⟩

/-- **Unconstrained Minty adjusted-normal-cone characterization under pseudo-continuity** on
`Set.univ` for globally quasiconvex functions on a real Hilbert space. -/
theorem isMinOn_univ_iff_forall_inner_nonneg_adjustedNormalCone_of_isPseudoContinuous {f : E → ℝ}
    (hf_pc : IsPseudoContinuous f) (hf_qc : QuasiconvexOn ℝ Set.univ f) (xHat : E) :
    IsMinOn f Set.univ xHat ↔
      ∀ y : E, ∀ yStar ∈ adjustedNormalCone f y, 0 ≤ inner ℝ yStar (y - xHat) :=
  ⟨fun hmin y yStar hyStar ↦
      forall_inner_nonneg_adjustedNormalCone_of_isMinOn_univ hmin y yStar hyStar,
    fun hMVI ↦ isMinOn_of_forall_inner_nonneg_adjustedNormalCone_of_isPseudoContinuous convex_univ
      hf_pc hf_qc (Set.mem_univ xHat) fun y _ yStar hyStar ↦ hMVI y yStar hyStar⟩

end PseudoContinuousSufficiency

end MintyOptimality

section SeparationWitnesses

/-- For `x ↦ if x ≤ 0 then 1 else 0`, `sublevelNormalCone` equals `{0}` everywhere on `ℝ`. -/
theorem sublevelNormalCone_stepDown_eq_singleton_zero (x : ℝ) :
    sublevelNormalCone (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else 0) x = {0} := by
  ext xStar
  simp only [mem_sublevelNormalCone_iff, mem_lowerLevelSet_iff, RCLike.inner_apply, conj_trivial,
    mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h y _ ↦ by simp [h]⟩
  by_cases hx : x ≤ 0
  · have h1 := h (x + 1) (by by_cases h' : x + 1 ≤ 0 <;> simp [hx, h'])
    have h2 := h (x - 1) (by by_cases h' : x - 1 ≤ 0 <;> simp [hx, h'])
    nlinarith
  · have hxpos : 0 < x := lt_of_not_ge hx
    have h1 := h (x / 2) (by
      have hpos2 : ¬ x / 2 ≤ 0 := not_le.mpr (half_pos hxpos)
      simp [hx, hpos2])
    have h2 := h (x + 1) (by
      have hpos1 : ¬ x + 1 ≤ 0 := not_le.mpr (by linarith)
      simp [hx, hpos1])
    nlinarith

/-- For `x ↦ if x ≤ 0 then 1 else 0` and `x ≤ 0`, `strictNormalCone` equals `Set.Iic 0`. -/
theorem strictNormalCone_stepDown_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    strictNormalCone (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else 0) x = Set.Iic 0 := by
  ext xStar
  simp only [mem_strictNormalCone_iff, mem_strictLowerLevelSet_iff, RCLike.inner_apply,
    conj_trivial, mem_Iic]
  refine ⟨fun h ↦ ?_, fun hxStar y hy ↦ ?_⟩
  · have h1 : (if (1 : ℝ) ≤ 0 then (1 : ℝ) else 0) < (if x ≤ 0 then 1 else 0) := by
      have hnot : ¬ (1 : ℝ) ≤ 0 := by norm_num
      simp [hx, hnot]
    have hle := h 1 h1
    exact nonpos_of_mul_nonpos_right hle (by linarith)
  · have hypos : 0 < y := by
      by_contra hyn
      have hyn' : y ≤ 0 := not_lt.mp hyn
      simp [hx, hyn'] at hy
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hx.trans hypos.le)) hxStar

/-- For `x ↦ if x ≤ 0 then 1 else 0` and `0 < x`, `strictNormalCone` equals `Set.univ`. -/
theorem strictNormalCone_stepDown_of_pos {x : ℝ} (hx : 0 < x) :
    strictNormalCone (fun y : ℝ ↦ if y ≤ 0 then (1 : ℝ) else 0) x = Set.univ := by
  ext xStar
  simp only [mem_strictNormalCone_iff, mem_strictLowerLevelSet_iff, mem_univ, iff_true]
  intro y hy
  have hnot : ¬ x ≤ 0 := not_le.mpr hx
  by_cases hy0 : y ≤ 0
  · simp only [hnot, ↓reduceIte, hy0] at hy
    norm_num at hy
  · simp only [hnot, ↓reduceIte, hy0] at hy
    norm_num at hy

/-- Separation witness for sublevel normal-cone Minty sufficiency: on `[-1, 1]`, `xHat = -1`
satisfies the Minty inequality for `sublevelNormalCone` of `fun x ↦ if x ≤ 0 then 1 else 0`,
yet fails to be a minimizer on `[-1, 1]`. -/
theorem forall_inner_nonneg_sublevelNormalCone_neg_one_stepDown_and_not_isMinOn :
    let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else 0
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ yStar ∈ sublevelNormalCone f y,
        0 ≤ inner ℝ yStar (y - (-1))) ∧
      ¬ IsMinOn f (Set.Icc (-1 : ℝ) 1) (-1) := by
  intro f
  refine ⟨fun y _ yStar hyStar ↦ ?_, fun hmin ↦ ?_⟩
  · have hzero : yStar = 0 := by
      simpa [f, sublevelNormalCone_stepDown_eq_singleton_zero] using hyStar
    simp [hzero]
  · have h1 := hmin (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
    norm_num [f] at h1

/-- Separation witness for strict normal-cone Minty necessity: on `[-1, 1]`, `xHat = 1` minimizes
`fun x ↦ if x ≤ 0 then 1 else 0`, yet fails the Minty inequality for `strictNormalCone` at
`y = 1/2`. -/
theorem isMinOn_one_stepDown_and_not_forall_inner_nonneg_strictNormalCone :
    let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else 0
    IsMinOn f (Set.Icc (-1 : ℝ) 1) 1 ∧
      ¬ (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ yStar ∈ strictNormalCone f y, 0 ≤ inner ℝ yStar (y - 1)) := by
  intro f
  refine ⟨fun y _ ↦ ?_, fun hMVI ↦ ?_⟩
  · change f 1 ≤ f y
    have h1 : f 1 = 0 := by norm_num [f]
    rw [h1]
    by_cases hy : y ≤ 0 <;> simp [f, hy]
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hmem : (1 : ℝ) ∈ strictNormalCone f (1 / 2) := by
      rw [strictNormalCone_stepDown_of_pos (by norm_num)]
      trivial
    have hle := hMVI (1 / 2) hhalf 1 hmem
    simp only [RCLike.inner_apply, conj_trivial] at hle
    norm_num at hle

/-- Sharpness counterexample for the unconstrained forward necessity of `adjustedNormalCone`:
`f x = min 0 (1 - x)` is continuous and globally quasiconvex on `ℝ`, `X = [-1, 1]` is convex,
`xHat = -1 ∈ X` minimizes `f` on `X`, yet at `y = 0 ∈ X` we have `-1 ∈ adjustedNormalCone f 0`
with `inner ℝ (-1 : ℝ) (0 - (-1)) = -1 < 0`. -/
theorem not_forall_inner_nonneg_adjustedNormalCone_of_isMinOn_min_zero_one_sub :
    let f : ℝ → ℝ := fun x ↦ min 0 (1 - x)
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1
    Continuous f ∧ QuasiconvexOn ℝ Set.univ f ∧ Convex ℝ X ∧ (-1 : ℝ) ∈ X ∧ IsMinOn f X (-1) ∧
      ∃ y ∈ X, ∃ yStar ∈ adjustedNormalCone f y, inner ℝ yStar (y - (-1)) < 0 := by
  intro f X
  have hanti : Antitone f := fun a b hab ↦ min_le_min le_rfl (sub_le_sub_left hab 1)
  have hmin : IsMinOn f X (-1) := fun y ⟨_, hy1⟩ ↦ by
    change f (-1) ≤ f y
    have hf1 : f (-1) = 0 := by norm_num [f]
    have hfy : f y = 0 := min_eq_left (by linarith)
    linarith
  refine ⟨continuous_const.min (continuous_const.sub continuous_id), hanti.quasiconvexOn,
    convex_Icc (-1) 1, by norm_num [X], hmin, 0, by norm_num [X], -1, ?_, by norm_num⟩
  intro w hw
  have hS_ne : (strictLowerLevelSet f 0).Nonempty := ⟨2, by norm_num [f]⟩
  have hS_eq : strictLowerLevelSet f 0 = Set.Ioi (1 : ℝ) := by
    ext z
    simp [f]
  have hinf : Metric.infDist (0 : ℝ) (strictLowerLevelSet f 0) = 1 := by
    rw [hS_eq]
    refine le_antisymm ?_ ((Metric.le_infDist (by rw [← hS_eq]; exact hS_ne)).mpr fun z hz ↦ ?_)
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : Metric.infDist (0 : ℝ) (Set.Ioi 1) ≤ dist (0 : ℝ) (1 + ε) :=
        Metric.infDist_le_dist_of_mem (by simp [hε])
      rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hlt
      linarith
    · rw [Real.dist_eq, zero_sub, abs_of_neg (by linarith [mem_Ioi.mp hz])]
      linarith [mem_Ioi.mp hz]
  have hct := (mem_adjustedLevelSet_iff.mp hw).2 hS_ne
  rw [hinf, hS_eq, Metric.mem_cthickening_iff] at hct
  have h0_le_w : 0 ≤ w := by
    by_contra hw_neg
    push Not at hw_neg
    have hinf_w : 1 - w ≤ Metric.infDist w (Set.Ioi (1 : ℝ)) :=
      (Metric.le_infDist ⟨2, by simp⟩).mpr fun z hz ↦ by
        rw [Real.dist_eq, abs_of_neg (by linarith [mem_Ioi.mp hz])]
        linarith [mem_Ioi.mp hz]
    have htoReal : Metric.infDist w (Set.Ioi (1 : ℝ)) ≤ 1 := by
      rw [Metric.infDist]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hct).trans_eq
        (ENNReal.toReal_ofReal zero_le_one)
    linarith
  simp only [sub_zero, RCLike.inner_apply, conj_trivial]
  linarith

/-- Witness separating `QuasiconvexOn` from `IsSemiStrictlyQuasiconvexOn`: `x ↦ min |x| 1` is
continuous and globally quasiconvex on `ℝ`. -/
theorem quasiconvexOn_min_abs_one : QuasiconvexOn ℝ Set.univ (fun x : ℝ ↦ min |x| 1) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have habs : |a * x + b * y| ≤ max |x| |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * max |x| |y| + b * max |x| |y| :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max |x| |y| := by rw [← add_mul, hab, one_mul]
  rcases le_total |x| |y| with hxy | hyx
  · rw [max_eq_right hxy] at habs
    exact (min_le_min habs le_rfl).trans (le_max_right _ _)
  · rw [max_eq_left hyx] at habs
    exact (min_le_min habs le_rfl).trans (le_max_left _ _)

/-- Witness separating `QuasiconvexOn` from `IsSemiStrictlyQuasiconvexOn`: `x ↦ min |x| 1` is not
semi-strictly quasiconvex on `ℝ`. -/
theorem not_isSemiStrictlyQuasiconvexOn_min_abs_one :
    ¬ IsSemiStrictlyQuasiconvexOn Set.univ (fun x : ℝ ↦ min |x| 1) := by
  intro hssq
  have hlt := hssq.lt_of_lt (Set.mem_univ (0 : ℝ)) (Set.mem_univ 2) (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  norm_num at hlt

/-- Witness separating `IsSemiStrictlyQuasiconvexOn` and `IsPseudoConvexOn` from `ConvexOn`:
`x ↦ x ^ 3 + x` is globally semi-strictly quasiconvex on `ℝ`. -/
theorem isSemiStrictlyQuasiconvexOn_cube_add_id :
    IsSemiStrictlyQuasiconvexOn Set.univ (fun x : ℝ ↦ x ^ 3 + x) := by
  have hpow : StrictMono (fun x : ℝ ↦ x ^ 3) := (by decide : Odd 3).strictMono_pow
  have hmono : StrictMono (fun x : ℝ ↦ x ^ 3 + x) := fun a b hab ↦
    add_lt_add (hpow hab) hab
  exact (ConvexOn.isSemiStrictlyQuasiconvexOn (convexOn_id convex_univ)).comp_strictMono hmono

/-- Witness separating `IsPseudoConvexOn` from `ConvexOn`: `x ↦ x ^ 3 + x` is globally
pseudoconvex on `ℝ`. -/
theorem isPseudoConvexOn_cube_add_id :
    IsPseudoConvexOn Set.univ (fun x : ℝ ↦ x ^ 3 + x) := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ t ^ 3 + t) :=
    (differentiable_pow 3).add differentiable_id
  refine ⟨convex_univ, hdiff, fun x _ y _ hgrad ↦ ?_⟩
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3 + t) (3 * x ^ 2 + 1) x := by
    have hp := (hasDerivAt_pow 3 x).add (hasDerivAt_id x)
    simpa [Pi.add_def] using hp
  have hgrad_eq : gradient (fun t : ℝ ↦ t ^ 3 + t) x = 3 * x ^ 2 + 1 := by
    rw [gradient_eq_deriv', hd.deriv]
  rw [hgrad_eq] at hgrad
  simp only [RCLike.inner_apply, conj_trivial] at hgrad
  have hxy : x ≤ y := by nlinarith
  have hpow : Monotone (fun t : ℝ ↦ t ^ 3) := (by decide : Odd 3).strictMono_pow.monotone
  exact add_le_add (hpow hxy) hxy

/-- Witness separating `IsPseudoConvexOn` and `IsSemiStrictlyQuasiconvexOn` from `ConvexOn`:
`x ↦ x ^ 3 + x` is not convex on `ℝ`. -/
theorem not_convexOn_cube_add_id : ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 3 + x) := by
  intro hconv
  have h := hconv.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (0 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at h

/-- Witness separating `IsSemiStrictlyQuasiconvexOn` from `IsPseudoConvexOn`: `x ↦ x ^ 3` is
globally semi-strictly quasiconvex (and differentiable) on `ℝ`. -/
theorem isSemiStrictlyQuasiconvexOn_cube :
    IsSemiStrictlyQuasiconvexOn Set.univ (fun x : ℝ ↦ x ^ 3) :=
  (ConvexOn.isSemiStrictlyQuasiconvexOn (convexOn_id convex_univ)).comp_strictMono
    (by decide : Odd 3).strictMono_pow

/-- Witness separating `IsSemiStrictlyQuasiconvexOn` from `IsPseudoConvexOn`: `x ↦ x ^ 3` is not
pseudoconvex on `ℝ` (vanishing derivative at `0`). -/
theorem not_isPseudoConvexOn_cube : ¬ IsPseudoConvexOn Set.univ (fun x : ℝ ↦ x ^ 3) := by
  intro hpc
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3) 0 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  have hgrad0 : gradient (fun t : ℝ ↦ t ^ 3) 0 = 0 := by
    rw [gradient_eq_deriv', hd.deriv]
  have h := hpc.le_of_inner_nonneg (Set.mem_univ 0) (Set.mem_univ (-1)) (by simp [hgrad0])
  norm_num at h

end SeparationWitnesses
end PaperLib.PseudoContinuity
