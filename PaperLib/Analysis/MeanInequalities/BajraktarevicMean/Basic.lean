/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Real.OpenInterval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.ContinuousOn

import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Open-Interval Inverse Calculus, Multivariate Means, and Generalized Bajraktarević Means

This module establishes foundational real-analysis infrastructure for one-dimensional open-interval
inverse functions, general `n`-variable means and mean-comparison predicates, and generalized
**Bajraktarević means** on nonempty open real intervals:

1. **Open-interval inverse functions (`PaperLib.Real.intervalInv`) and derivative formulas**:
   Darboux sign permanence (`PaperLib.Real.IsOpenInterval.deriv_pos_or_neg`), strict monotonicity
   or antitonicity and injectivity on nonempty open intervals
   (`PaperLib.Real.IsOpenInterval.strictMonoOn_of_deriv_pos`,
   `PaperLib.Real.IsOpenInterval.strictAntiOn_of_deriv_neg`,
   `PaperLib.Real.IsOpenInterval.strictMonoOn_or_strictAntiOn`,
   `PaperLib.Real.injOn_of_strictMono_or_strictAnti`), openness and open-interval preservation of
   images (`PaperLib.Real.IsOpenInterval.isOpen_image`, `PaperLib.Real.IsOpenInterval.image`),
   left/right inverse and order-equivalence APIs (`PaperLib.Real.intervalInv_apply_eq`,
   `PaperLib.Real.apply_intervalInv_eq`, `PaperLib.Real.intervalInv_mem`,
   `PaperLib.Real.intervalInv_le_intervalInv_iff`,
   `PaperLib.Real.intervalInv_le_intervalInv_iff_of_strictAnti`), continuity
   (`PaperLib.Real.continuousOn_intervalInv`), first and second inverse derivative formulas
   (`PaperLib.Real.hasDerivAt_intervalInv`, `PaperLib.Real.hasDerivAt_deriv_intervalInv`), and
   `C^ℓ` inverse regularity (`PaperLib.Real.contDiffOn_intervalInv`).
2. **General `n`-variable means and comparison predicates**:
   `PaperLib.Real.IsMeanOn` (`_def`, `_iff`, `apply_mem`, `apply_diag`),
   `PaperLib.Real.IsStrictMeanOn` (`_def`, `_iff`, `isMeanOn`),
   `PaperLib.Real.LocallySmallerOn` (`_def`, `_iff`, `refl`, `trans`), and
   `PaperLib.Real.GloballySmallerOn` (`_def`, `_iff`, `locallySmallerOn`).
3. **Generalized Bajraktarević means (`PaperLib.Real.bajraktarevicMean`)**:
   definition `f⁻¹((∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i))` via `PaperLib.Real.intervalInv`,
   weighted-average image membership (`PaperLib.Real.weightedAvg_mem_image`), range membership and
   functional inversion (`PaperLib.Real.bajraktarevicMean_mem`,
   `PaperLib.Real.apply_bajraktarevicMean`), diagonal idempotence
   (`PaperLib.Real.bajraktarevicMean_diag`), unary collapse
   (`PaperLib.Real.bajraktarevicMean_finOne`), domain congruence
   (`PaperLib.Real.bajraktarevicMean_congr`), weak and strict mean properties
   (`PaperLib.Real.isMeanOn_bajraktarevicMean`, `PaperLib.Real.isStrictMeanOn_bajraktarevicMean`),
   threshold comparison equivalences (`PaperLib.Real.bajraktarevicMean_le_iff`), and concrete
   arithmetic/geometric comparisons on `(0, ∞)`.

## Main definitions

* `PaperLib.Real.intervalInv`
* `PaperLib.Real.IsMeanOn`
* `PaperLib.Real.IsStrictMeanOn`
* `PaperLib.Real.LocallySmallerOn`
* `PaperLib.Real.GloballySmallerOn`
* `PaperLib.Real.bajraktarevicMean`

## Main results

* `PaperLib.Real.IsOpenInterval.deriv_pos_or_neg`,
  `PaperLib.Real.IsOpenInterval.strictMonoOn_of_deriv_pos`,
  `PaperLib.Real.IsOpenInterval.strictAntiOn_of_deriv_neg`,
  `PaperLib.Real.IsOpenInterval.strictMonoOn_or_strictAntiOn`,
  `PaperLib.Real.injOn_of_strictMono_or_strictAnti`,
  `PaperLib.Real.IsOpenInterval.isOpen_image`, `PaperLib.Real.IsOpenInterval.image`,
  `PaperLib.Real.intervalInv_apply_eq`, `PaperLib.Real.apply_intervalInv_eq`,
  `PaperLib.Real.intervalInv_mem`, `PaperLib.Real.intervalInv_le_intervalInv_iff`,
  `PaperLib.Real.intervalInv_lt_intervalInv_iff`,
  `PaperLib.Real.intervalInv_le_intervalInv_iff_of_strictAnti`,
  `PaperLib.Real.intervalInv_lt_intervalInv_iff_of_strictAnti`,
  `PaperLib.Real.continuousOn_intervalInv`, `PaperLib.Real.hasDerivAt_intervalInv`,
  `PaperLib.Real.hasDerivAt_deriv_intervalInv`, `PaperLib.Real.contDiffOn_intervalInv`.
* `PaperLib.Real.weightedAvg_mem_image`, `PaperLib.Real.bajraktarevicMean_mem`,
  `PaperLib.Real.apply_bajraktarevicMean`, `PaperLib.Real.bajraktarevicMean_diag`,
  `PaperLib.Real.bajraktarevicMean_finOne`, `PaperLib.Real.bajraktarevicMean_congr`,
  `PaperLib.Real.isMeanOn_bajraktarevicMean`, `PaperLib.Real.isStrictMeanOn_bajraktarevicMean`,
  `PaperLib.Real.bajraktarevicMean_le_iff`, `PaperLib.Real.le_bajraktarevicMean_iff`,
  `PaperLib.Real.bajraktarevicMean_le_iff_of_strictAnti`,
  `PaperLib.Real.le_bajraktarevicMean_iff_of_strictAnti`,
  `PaperLib.Real.bajraktarevicMean_le_bajraktarevicMean_iff`.
* `PaperLib.Real.arithBajraktarevicMean_Ioi_eq`, `PaperLib.Real.geomBajraktarevicMean_Ioi_two_eq`,
  `PaperLib.Real.isStrictMeanOn_geomBajraktarevicMean_Ioi`,
  `PaperLib.Real.isStrictMeanOn_arithBajraktarevicMean_Ioi`,
  `PaperLib.Real.geomBajraktarevicMean_globallySmallerOn_arith`.

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Mathematics and Its Applications 560,
  Springer, Dordrecht, 2003, DOI: `10.1007/978-94-017-0399-4`.
* J. Matkowski, *Invariant and complementary quasi-arithmetic means*, Aequationes Mathematicae 57
  (1999), 87–107, DOI: `10.1007/s000100050072`.
* S. Abramovich, M. Klaričić Bakula, M. Matić, J. Pečarić, *A variant of Jensen–Steffensen's
  inequality and quasi-arithmetic means*, J. Math. Anal. Appl. 307 (2005), 370–386,
  DOI: `10.1016/j.jmaa.2004.10.027`.
* Richárd Grünwald, Zsolt Páles, *Local and global comparison of nonsymmetric generalized
  Bajraktarevi\'c means*, arXiv:2112.11871 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Real Set
open scoped Topology

namespace PaperLib.Real

/-! ### 1. Open-Interval Calculus and `PaperLib.Real.intervalInv` -/

/-- The inverse function of `f : ℝ → ℝ` restricted to `I : Set ℝ`, defined via
`Function.invFunOn f I`. -/
@[expose]
noncomputable def intervalInv (I : Set ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFunOn f I

/-- Definitional expansion of `PaperLib.Real.intervalInv`. -/
theorem intervalInv_def (I : Set ℝ) (f : ℝ → ℝ) :
    intervalInv I f = Function.invFunOn f I :=
  rfl

/-- Pointwise evaluation of `PaperLib.Real.intervalInv`. -/
@[simp, grind =]
theorem intervalInv_apply (I : Set ℝ) (f : ℝ → ℝ) (y : ℝ) :
    intervalInv I f y = Function.invFunOn f I y :=
  rfl

private lemma exists_Icc_mem_subset_of_isOpenInterval {I : Set ℝ} (hI : IsOpenInterval I)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ a b : ℝ, a < b ∧ x ∈ Set.Ioo a b ∧ y ∈ Set.Ioo a b ∧ Set.Icc a b ⊆ I := by
  have hu : min x y ∈ I := by
    rcases le_total x y with h | h <;> simp [h, hx, hy]
  have hv : max x y ∈ I := by
    rcases le_total x y with h | h <;> simp [h, hx, hy]
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hI.isOpen (min x y) hu
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hI.isOpen (max x y) hv
  have ha : min x y - ε₁ / 2 ∈ I :=
    hball₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have hb : max x y + ε₂ / 2 ∈ I :=
    hball₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  refine ⟨min x y - ε₁ / 2, max x y + ε₂ / 2, by linarith [min_le_max (a := x) (b := y)],
    ⟨by linarith [min_le_left x y], by linarith [le_max_left x y]⟩,
    ⟨by linarith [min_le_right x y], by linarith [le_max_right x y]⟩,
    hI.ordConnected.out ha hb⟩

private lemma deriv_same_sign_of_mem {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hne : ∀ x ∈ I, deriv f x ≠ 0)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    (0 < deriv f x ∧ 0 < deriv f y) ∨ (deriv f x < 0 ∧ deriv f y < 0) := by
  obtain ⟨a, b, _, hx_oo, hy_oo, hIcc⟩ := exists_Icc_mem_subset_of_isOpenInterval hI hx hy
  have hIoo : Set.Ioo a b ⊆ I := Set.Ioo_subset_Icc_self.trans hIcc
  rcases deriv_pos_or_deriv_neg_of_ne_zero (hf.mono hIoo)
      (fun z hz ↦ hne z (hIoo hz)) with hpos | hneg
  · exact Or.inl ⟨hpos x hx_oo, hpos y hy_oo⟩
  · exact Or.inr ⟨hneg x hx_oo, hneg y hy_oo⟩

/-- **Darboux sign permanence on an open interval**: if `f` is differentiable on a nonempty
open interval `I` and `deriv f` never vanishes on `I`, then either `0 < deriv f x` for all
`x ∈ I` or `deriv f x < 0` for all `x ∈ I`. -/
theorem IsOpenInterval.deriv_pos_or_neg {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hne : ∀ x ∈ I, deriv f x ≠ 0) :
    (∀ x ∈ I, 0 < deriv f x) ∨ (∀ x ∈ I, deriv f x < 0) := by
  obtain ⟨x₀, hx₀⟩ := hI.nonempty
  rcases lt_or_gt_of_ne (hne x₀ hx₀) with hneg₀ | hpos₀
  · right
    intro y hy
    rcases deriv_same_sign_of_mem hI hf hne hx₀ hy with ⟨hpos, _⟩ | ⟨_, hneg⟩
    · exact absurd hpos (not_lt.mpr hneg₀.le)
    · exact hneg
  · left
    intro y hy
    rcases deriv_same_sign_of_mem hI hf hne hx₀ hy with ⟨_, hpos⟩ | ⟨hneg, _⟩
    · exact hpos
    · exact absurd hneg (not_lt.mpr hpos₀.le)

/-- If `f` is differentiable on a nonempty open interval `I` with `0 < deriv f x` for all
`x ∈ I`, then `f` is strictly increasing on `I`. -/
theorem IsOpenInterval.strictMonoOn_of_deriv_pos {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hpos : ∀ x ∈ I, 0 < deriv f x) :
    StrictMonoOn f I :=
  _root_.strictMonoOn_of_deriv_pos hI.convex hf.continuousOn
    (by simpa only [hI.isOpen.interior_eq] using hpos)

/-- If `f` is differentiable on a nonempty open interval `I` with `deriv f x < 0` for all
`x ∈ I`, then `f` is strictly decreasing on `I`. -/
theorem IsOpenInterval.strictAntiOn_of_deriv_neg {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hneg : ∀ x ∈ I, deriv f x < 0) :
    StrictAntiOn f I :=
  _root_.strictAntiOn_of_deriv_neg hI.convex hf.continuousOn
    (by simpa only [hI.isOpen.interior_eq] using hneg)

/-- If `f` is differentiable on a nonempty open interval `I` and `deriv f` never vanishes on `I`,
then `f` is either strictly increasing on `I` or strictly decreasing on `I`. -/
theorem IsOpenInterval.strictMonoOn_or_strictAntiOn {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f I) (hne : ∀ x ∈ I, deriv f x ≠ 0) :
    StrictMonoOn f I ∨ StrictAntiOn f I :=
  (IsOpenInterval.deriv_pos_or_neg hI hf hne).imp
    (IsOpenInterval.strictMonoOn_of_deriv_pos hI hf)
    (IsOpenInterval.strictAntiOn_of_deriv_neg hI hf)

/-- A function that is either strictly increasing or strictly decreasing on `I` is injective on
`I`. -/
theorem injOn_of_strictMono_or_strictAnti {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictMonoOn f I ∨ StrictAntiOn f I) : Set.InjOn f I :=
  hf.elim StrictMonoOn.injOn StrictAntiOn.injOn

/-- The image `f '' I` of a nonempty open interval `I` under a continuous, strictly monotone
(increasing or decreasing) function `f` is open in `ℝ`. -/
theorem IsOpenInterval.isOpen_image {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) (hf : StrictMonoOn f I ∨ StrictAntiOn f I) :
    IsOpen (f '' I) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨a, b, hab, hx_oo, _, hIcc⟩ := exists_Icc_mem_subset_of_isOpenInterval hI hx hx
  have hIoo_sub : Set.Ioo a b ⊆ I := Set.Ioo_subset_Icc_self.trans hIcc
  rcases hf with hmono | hanti
  · refine ⟨Set.Ioo (f a) (f b), ?_, isOpen_Ioo,
      hmono (hIcc (Set.left_mem_Icc.mpr hab.le)) hx hx_oo.1,
      hmono hx (hIcc (Set.right_mem_Icc.mpr hab.le)) hx_oo.2⟩
    rw [← (hfc.mono hIcc).image_Ioo_of_strictMonoOn hab.le (hmono.mono hIcc)]
    exact Set.image_mono hIoo_sub
  · refine ⟨Set.Ioo (f b) (f a), ?_, isOpen_Ioo,
      hanti hx (hIcc (Set.right_mem_Icc.mpr hab.le)) hx_oo.2,
      hanti (hIcc (Set.left_mem_Icc.mpr hab.le)) hx hx_oo.1⟩
    rw [← (hfc.mono hIcc).image_Ioo_of_strictAntiOn hab.le (hanti.mono hIcc)]
    exact Set.image_mono hIoo_sub

/-- The image `f '' I` of a nonempty open interval `I` under a continuous, strictly monotone
(increasing or decreasing) function `f` is again a nonempty open interval. -/
theorem IsOpenInterval.image {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) (hf : StrictMonoOn f I ∨ StrictAntiOn f I) :
    IsOpenInterval (f '' I) :=
  ⟨hI.nonempty.image f, IsOpenInterval.isOpen_image hI hfc hf,
    isPreconnected_iff_ordConnected.mp (hI.isConnected.isPreconnected.image f hfc)⟩

/-- Left-inverse identity on `I`: if `f` is injective on `I` and `x ∈ I`, then
`intervalInv I f (f x) = x`. -/
theorem intervalInv_apply_eq {I : Set ℝ} {f : ℝ → ℝ} (hf : Set.InjOn f I)
    {x : ℝ} (hx : x ∈ I) : intervalInv I f (f x) = x :=
  hf.leftInvOn_invFunOn hx

/-- Right-inverse identity on `f '' I`: for every `y ∈ f '' I`,
`f (intervalInv I f y) = y`. -/
theorem apply_intervalInv_eq {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ f '' I) :
    f (intervalInv I f y) = y :=
  Function.invFunOn_eq hy

/-- Range membership for `PaperLib.Real.intervalInv`: for every `y ∈ f '' I`,
`intervalInv I f y ∈ I`. -/
theorem intervalInv_mem {I : Set ℝ} {f : ℝ → ℝ} {y : ℝ} (hy : y ∈ f '' I) :
    intervalInv I f y ∈ I :=
  Function.invFunOn_mem hy

/-- Order equivalence for `PaperLib.Real.intervalInv` when `f` is strictly increasing on `I`: for
`y₁, y₂ ∈ f '' I`, `intervalInv I f y₁ ≤ intervalInv I f y₂ ↔ y₁ ≤ y₂`. -/
theorem intervalInv_le_intervalInv_iff {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictMonoOn f I)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ f '' I) (hy₂ : y₂ ∈ f '' I) :
    intervalInv I f y₁ ≤ intervalInv I f y₂ ↔ y₁ ≤ y₂ := by
  have h := (hf.le_iff_le (intervalInv_mem hy₁) (intervalInv_mem hy₂)).symm
  rwa [apply_intervalInv_eq hy₁, apply_intervalInv_eq hy₂] at h

/-- Strict order equivalence for `PaperLib.Real.intervalInv` when `f` is strictly increasing on `I`:
for `y₁, y₂ ∈ f '' I`, `intervalInv I f y₁ < intervalInv I f y₂ ↔ y₁ < y₂`. -/
theorem intervalInv_lt_intervalInv_iff {I : Set ℝ} {f : ℝ → ℝ} (hf : StrictMonoOn f I)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ f '' I) (hy₂ : y₂ ∈ f '' I) :
    intervalInv I f y₁ < intervalInv I f y₂ ↔ y₁ < y₂ := by
  have h := (hf.lt_iff_lt (intervalInv_mem hy₁) (intervalInv_mem hy₂)).symm
  rwa [apply_intervalInv_eq hy₁, apply_intervalInv_eq hy₂] at h

/-- Order-reversing equivalence for `PaperLib.Real.intervalInv` when `f` is strictly decreasing on
`I`: for `y₁, y₂ ∈ f '' I`, `intervalInv I f y₁ ≤ intervalInv I f y₂ ↔ y₂ ≤ y₁`. -/
theorem intervalInv_le_intervalInv_iff_of_strictAnti {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictAntiOn f I) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ f '' I) (hy₂ : y₂ ∈ f '' I) :
    intervalInv I f y₁ ≤ intervalInv I f y₂ ↔ y₂ ≤ y₁ := by
  have h := (hf.le_iff_ge (intervalInv_mem hy₂) (intervalInv_mem hy₁)).symm
  rwa [apply_intervalInv_eq hy₁, apply_intervalInv_eq hy₂] at h

/-- Strict order-reversing equivalence for `PaperLib.Real.intervalInv` when `f` is strictly
decreasing on `I`: for `y₁, y₂ ∈ f '' I`, `intervalInv I f y₁ < intervalInv I f y₂ ↔ y₂ < y₁`. -/
theorem intervalInv_lt_intervalInv_iff_of_strictAnti {I : Set ℝ} {f : ℝ → ℝ}
    (hf : StrictAntiOn f I) {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ f '' I) (hy₂ : y₂ ∈ f '' I) :
    intervalInv I f y₁ < intervalInv I f y₂ ↔ y₂ < y₁ := by
  have h := (hf.lt_iff_gt (intervalInv_mem hy₂) (intervalInv_mem hy₁)).symm
  rwa [apply_intervalInv_eq hy₁, apply_intervalInv_eq hy₂] at h

/-- Continuity of `PaperLib.Real.intervalInv I f` on the image `f '' I` when `I` is a nonempty open
interval and `f` is continuous and strictly monotone (increasing or decreasing) on `I`. -/
theorem continuousOn_intervalInv {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) (hf : StrictMonoOn f I ∨ StrictAntiOn f I) :
    ContinuousOn (intervalInv I f) (f '' I) := by
  have hImgOpen : IsOpen (f '' I) := IsOpenInterval.isOpen_image hI hfc hf
  rw [hImgOpen.continuousOn_iff]
  intro y hy
  rcases hf with hmono | hanti
  · have hmono_inv : StrictMonoOn (intervalInv I f) (f '' I) := fun u hu v hv huv ↦
      (intervalInv_lt_intervalInv_iff hmono hu hv).mpr huv
    have himg_eq : intervalInv I f '' (f '' I) = I := hmono.injOn.invFunOn_image Subset.rfl
    refine hmono_inv.continuousAt_of_image_mem_nhds (hImgOpen.mem_nhds hy) ?_
    rw [himg_eq]
    exact hI.isOpen.mem_nhds (intervalInv_mem hy)
  · have hmono_neg : StrictMonoOn (-intervalInv I f) (f '' I) := by
      intro u hu v hv huv
      simp only [Pi.neg_apply, neg_lt_neg_iff]
      exact (intervalInv_lt_intervalInv_iff_of_strictAnti hanti hv hu).mpr huv
    have himg_eq : (-intervalInv I f) '' (f '' I) = (fun z : ℝ ↦ -z) '' I := by
      ext z
      simp only [Set.mem_image, Pi.neg_apply]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨intervalInv I f w, intervalInv_mem hw, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨f x, Set.mem_image_of_mem f hx, by rw [intervalInv_apply_eq hanti.injOn hx]⟩
    have hneg_open : IsOpen ((fun z : ℝ ↦ -z) '' I) :=
      (Homeomorph.neg ℝ).isOpenMap I hI.isOpen
    have hmem_neg : -intervalInv I f y ∈ (fun z : ℝ ↦ -z) '' I :=
      Set.mem_image_of_mem _ (intervalInv_mem hy)
    have hcont_neg : ContinuousAt (-intervalInv I f) y :=
      hmono_neg.continuousAt_of_image_mem_nhds (hImgOpen.mem_nhds hy)
        (by rw [himg_eq]; exact hneg_open.mem_nhds hmem_neg)
    simpa using hcont_neg.neg

/-- **First derivative of the open-interval inverse**: if `f` is differentiable on a nonempty
open interval `I` with nonvanishing derivative on `I`, then for every `x ∈ I`,
`PaperLib.Real.intervalInv I f` has derivative `(deriv f x)⁻¹` at `f x`. -/
theorem hasDerivAt_intervalInv {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hne : ∀ x ∈ I, deriv f x ≠ 0) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (intervalInv I f) (deriv f x)⁻¹ (f x) := by
  have hf_mono := IsOpenInterval.strictMonoOn_or_strictAntiOn hI hf hne
  have hImgOpen : IsOpen (f '' I) := IsOpenInterval.isOpen_image hI hf.continuousOn hf_mono
  have hnhds : f '' I ∈ 𝓝 (f x) := hImgOpen.mem_nhds (Set.mem_image_of_mem f hx)
  have hcont : ContinuousAt (intervalInv I f) (f x) :=
    (continuousOn_intervalInv hI hf.continuousOn hf_mono).continuousAt hnhds
  have hinv_x : intervalInv I f (f x) = x :=
    intervalInv_apply_eq (injOn_of_strictMono_or_strictAnti hf_mono) hx
  have hf_at : HasDerivAt f (deriv f x) x :=
    (hf.differentiableAt (hI.isOpen.mem_nhds hx)).hasDerivAt
  have hfg : ∀ᶠ y in 𝓝 (f x), f (intervalInv I f y) = y :=
    eventually_of_mem hnhds fun _ hy ↦ apply_intervalInv_eq hy
  exact HasDerivAt.of_local_left_inverse hcont (by simpa only [hinv_x] using hf_at)
    (hne x hx) hfg

/-- **Second derivative formula for the open-interval inverse**: if `f` is differentiable on a
nonempty open interval `I` with nonvanishing derivative on `I`, and `deriv f` is differentiable at
`x ∈ I`, then `deriv (PaperLib.Real.intervalInv I f)` has derivative
`- deriv (deriv f) x / (deriv f x) ^ 3` at `f x`. -/
theorem hasDerivAt_deriv_intervalInv {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f I) (hne : ∀ x ∈ I, deriv f x ≠ 0) {x : ℝ} (hx : x ∈ I)
    (hf' : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (deriv (intervalInv I f)) (- deriv (deriv f) x / (deriv f x) ^ 3) (f x) := by
  have hf_mono := IsOpenInterval.strictMonoOn_or_strictAntiOn hI hf hne
  have hImgOpen : IsOpen (f '' I) := IsOpenInterval.isOpen_image hI hf.continuousOn hf_mono
  have hnhds : f '' I ∈ 𝓝 (f x) := hImgOpen.mem_nhds (Set.mem_image_of_mem f hx)
  have hinv_x : intervalInv I f (f x) = x :=
    intervalInv_apply_eq (injOn_of_strictMono_or_strictAnti hf_mono) hx
  have h_inv_deriv : HasDerivAt (intervalInv I f) (deriv f x)⁻¹ (f x) :=
    hasDerivAt_intervalInv hI hf hne hx
  have h_comp : HasDerivAt (fun y ↦ deriv f (intervalInv I f y))
      (deriv (deriv f) x * (deriv f x)⁻¹) (f x) := by
    have hf'_at : HasDerivAt (deriv f) (deriv (deriv f) x) (intervalInv I f (f x)) := by
      simpa only [hinv_x] using hf'.hasDerivAt
    exact hf'_at.comp (f x) h_inv_deriv
  have h_inv_comp : HasDerivAt (fun y ↦ deriv f (intervalInv I f y))⁻¹
      (-(deriv (deriv f) x * (deriv f x)⁻¹) / (deriv f x) ^ 2) (f x) := by
    have hne_at : deriv f (intervalInv I f (f x)) ≠ 0 := by
      simpa only [hinv_x] using hne x hx
    simpa only [hinv_x] using h_comp.inv hne_at
  have h_eq : deriv (intervalInv I f) =ᶠ[𝓝 (f x)] (fun y ↦ deriv f (intervalInv I f y))⁻¹ := by
    refine eventually_of_mem hnhds fun y hy ↦ ?_
    have hz : intervalInv I f y ∈ I := intervalInv_mem hy
    have hfz : f (intervalInv I f y) = y := apply_intervalInv_eq hy
    have hy_deriv : HasDerivAt (intervalInv I f) (deriv f (intervalInv I f y))⁻¹ y := by
      simpa only [hfz] using hasDerivAt_intervalInv hI hf hne hz
    exact hy_deriv.deriv
  have h_alg : -(deriv (deriv f) x * (deriv f x)⁻¹) / (deriv f x) ^ 2 =
      - deriv (deriv f) x / (deriv f x) ^ 3 := by
    have hx0 : deriv f x ≠ 0 := hne x hx
    field_simp
  exact h_alg ▸ h_inv_comp.congr_of_eventuallyEq h_eq

/-- **Higher regularity of the open-interval inverse**: if `I` is a nonempty open interval,
`1 ≤ ℓ`, `f` is `C^ℓ` on `I`, and `deriv f` never vanishes on `I`, then
`PaperLib.Real.intervalInv I f` is `C^ℓ` on `f '' I`. -/
theorem contDiffOn_intervalInv {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    {ℓ : WithTop ℕ∞} (hℓ : 1 ≤ ℓ) (hf : ContDiffOn ℝ ℓ f I)
    (hne : ∀ x ∈ I, deriv f x ≠ 0) :
    ContDiffOn ℝ ℓ (intervalInv I f) (f '' I) := by
  have hℓ0 : ℓ ≠ 0 := by rintro rfl; exact absurd hℓ (by simp)
  have hf_diff : DifferentiableOn ℝ f I := hf.differentiableOn hℓ0
  have hf_mono := IsOpenInterval.strictMonoOn_or_strictAntiOn hI hf_diff hne
  have hf_inj := injOn_of_strictMono_or_strictAnti hf_mono
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  set x := intervalInv I f y
  have hx : x ∈ I := intervalInv_mem hy
  have hfx : f x = y := apply_intervalInv_eq hy
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f x) (hne x hx))
  have he : (e : ℝ →L[ℝ] ℝ) = fderiv ℝ f x := by
    have hf_at : HasDerivAt f (deriv f x) x :=
      (hf_diff.differentiableAt (hI.isOpen.mem_nhds hx)).hasDerivAt
    ext
    simp [e, hf_at.hasFDerivAt.fderiv]
  obtain ⟨Θ, hΘ, hxΘ, hΘI, hΘc⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hf hI.isOpen hx hℓ he
  have hyΘ : y ∈ Θ.target := by
    rw [← hfx, ← hΘ]
    exact Θ.map_source hxΘ
  have hcont_symm : ContDiffAt ℝ ℓ Θ.symm y :=
    hΘc.contDiffAt (Θ.open_target.mem_nhds hyΘ)
  have hev : intervalInv I f =ᶠ[𝓝 y] Θ.symm := by
    refine eventually_of_mem (Θ.open_target.mem_nhds hyΘ) fun w hw ↦ ?_
    have hw_src : Θ.symm w ∈ I := hΘI (Θ.map_target hw)
    have hfw : f (Θ.symm w) = w := by rw [← hΘ, Θ.right_inv hw]
    nth_rw 1 [← hfw]
    exact intervalInv_apply_eq hf_inj hw_src
  exact hcont_symm.congr_of_eventuallyEq hev

/-! ### 2. General `n`-Variable Means and Comparison Predicates -/

/-- A function `M : (Fin n → ℝ) → ℝ` is a mean on `I : Set ℝ` if for every tuple
`x : Fin n → ℝ` with entries in `I`, `M x` lies between some coordinate `x i` below and some
coordinate `x j` above. -/
@[expose]
def IsMeanOn (I : Set ℝ) (n : ℕ) (M : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → (∃ i, x i ≤ M x) ∧ (∃ i, M x ≤ x i)

/-- Definitional expansion of `PaperLib.Real.IsMeanOn`. -/
theorem isMeanOn_def (I : Set ℝ) (n : ℕ) (M : (Fin n → ℝ) → ℝ) :
    IsMeanOn I n M =
      (∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → (∃ i, x i ≤ M x) ∧ (∃ i, M x ≤ x i)) :=
  rfl

/-- Characterization of `PaperLib.Real.IsMeanOn`. -/
@[grind =]
theorem isMeanOn_iff {I : Set ℝ} {n : ℕ} {M : (Fin n → ℝ) → ℝ} :
    IsMeanOn I n M ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → (∃ i, x i ≤ M x) ∧ (∃ i, M x ≤ x i) :=
  Iff.rfl

/-- If `M` is a mean on an order-connected set `I` and all entries of `x` lie in `I`, then
`M x ∈ I`. -/
theorem IsMeanOn.apply_mem {I : Set ℝ} {n : ℕ} {M : (Fin n → ℝ) → ℝ}
    (hM : IsMeanOn I n M) (hI : I.OrdConnected) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I) :
    M x ∈ I := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hM x hx
  exact hI.out (hx i) (hx j) ⟨hi, hj⟩

/-- Every mean `M` on `I` is idempotent on constant tuples `(y, …, y)` for `y ∈ I`. -/
theorem IsMeanOn.apply_diag {I : Set ℝ} {n : ℕ} {M : (Fin n → ℝ) → ℝ}
    (hM : IsMeanOn I n M) {y : ℝ} (hy : y ∈ I) :
    M (fun _ ↦ y) = y := by
  obtain ⟨⟨_, hle⟩, ⟨_, hge⟩⟩ := hM (fun _ ↦ y) (fun _ ↦ hy)
  exact le_antisymm hge hle

/-- A function `M : (Fin n → ℝ) → ℝ` is a strict mean on `I : Set ℝ` if it is a mean on `I` and
whenever `x : Fin n → ℝ` has entries in `I` that are not all equal, `M x` lies strictly between
some coordinate `x i` below and some coordinate `x j` above. -/
@[expose]
def IsStrictMeanOn (I : Set ℝ) (n : ℕ) (M : (Fin n → ℝ) → ℝ) : Prop :=
  IsMeanOn I n M ∧
    ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → (∃ i j, x i < x j) →
      (∃ i, x i < M x) ∧ (∃ i, M x < x i)

/-- Definitional expansion of `PaperLib.Real.IsStrictMeanOn`. -/
theorem isStrictMeanOn_def (I : Set ℝ) (n : ℕ) (M : (Fin n → ℝ) → ℝ) :
    IsStrictMeanOn I n M =
      (IsMeanOn I n M ∧
        ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → (∃ i j, x i < x j) →
          (∃ i, x i < M x) ∧ (∃ i, M x < x i)) :=
  rfl

/-- Characterization of `PaperLib.Real.IsStrictMeanOn`. -/
@[grind =]
theorem isStrictMeanOn_iff {I : Set ℝ} {n : ℕ} {M : (Fin n → ℝ) → ℝ} :
    IsStrictMeanOn I n M ↔
      IsMeanOn I n M ∧
        ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → (∃ i j, x i < x j) →
          (∃ i, x i < M x) ∧ (∃ i, M x < x i) :=
  Iff.rfl

/-- Every strict mean on `I` is in particular a mean on `I`. -/
theorem IsStrictMeanOn.isMeanOn {I : Set ℝ} {n : ℕ} {M : (Fin n → ℝ) → ℝ}
    (hM : IsStrictMeanOn I n M) : IsMeanOn I n M :=
  hM.1

/-- Local mean comparison on `I`: `M` is locally smaller than `N` on `I` if there exists an open
subset `U` of `I ^ n` containing the diagonal `{(y, …, y) | y ∈ I}` such that `M x ≤ N x` for
all `x ∈ U`. -/
@[expose]
def LocallySmallerOn (I : Set ℝ) (n : ℕ) (M N : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ U : Set (Fin n → ℝ), IsOpen U ∧ (∀ x ∈ U, ∀ i, x i ∈ I) ∧
    (∀ y ∈ I, (fun _ : Fin n ↦ y) ∈ U) ∧ ∀ x ∈ U, M x ≤ N x

/-- Definitional expansion of `PaperLib.Real.LocallySmallerOn`. -/
theorem locallySmallerOn_def (I : Set ℝ) (n : ℕ) (M N : (Fin n → ℝ) → ℝ) :
    LocallySmallerOn I n M N =
      (∃ U : Set (Fin n → ℝ), IsOpen U ∧ (∀ x ∈ U, ∀ i, x i ∈ I) ∧
        (∀ y ∈ I, (fun _ : Fin n ↦ y) ∈ U) ∧ ∀ x ∈ U, M x ≤ N x) :=
  rfl

/-- Characterization of `PaperLib.Real.LocallySmallerOn`. -/
@[grind =]
theorem locallySmallerOn_iff {I : Set ℝ} {n : ℕ} {M N : (Fin n → ℝ) → ℝ} :
    LocallySmallerOn I n M N ↔
      ∃ U : Set (Fin n → ℝ), IsOpen U ∧ (∀ x ∈ U, ∀ i, x i ∈ I) ∧
        (∀ y ∈ I, (fun _ : Fin n ↦ y) ∈ U) ∧ ∀ x ∈ U, M x ≤ N x :=
  Iff.rfl

/-- Reflexivity of `PaperLib.Real.LocallySmallerOn` on an open set `I`. -/
theorem LocallySmallerOn.refl {I : Set ℝ} (hI : IsOpen I) {n : ℕ} (M : (Fin n → ℝ) → ℝ) :
    LocallySmallerOn I n M M :=
  ⟨Set.pi Set.univ (fun _ ↦ I), isOpen_set_pi Set.finite_univ fun _ _ ↦ hI,
    fun _ hx _ ↦ hx _ (Set.mem_univ _), fun _ hy _ _ ↦ hy, fun _ _ ↦ le_rfl⟩

/-- Transitivity of `PaperLib.Real.LocallySmallerOn`. -/
theorem LocallySmallerOn.trans {I : Set ℝ} {n : ℕ} {M N P : (Fin n → ℝ) → ℝ}
    (hMN : LocallySmallerOn I n M N) (hNP : LocallySmallerOn I n N P) :
    LocallySmallerOn I n M P := by
  obtain ⟨U₁, hU₁_open, hU₁_mem, hU₁_diag, hU₁_le⟩ := hMN
  obtain ⟨U₂, hU₂_open, _, hU₂_diag, hU₂_le⟩ := hNP
  exact ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, fun x hx ↦ hU₁_mem x hx.1,
    fun y hy ↦ ⟨hU₁_diag y hy, hU₂_diag y hy⟩, fun x hx ↦ (hU₁_le x hx.1).trans (hU₂_le x hx.2)⟩

/-- Global mean comparison on `I`: `M` is globally smaller than `N` on `I` if `M x ≤ N x` for
every tuple `x : Fin n → ℝ` with all coordinates in `I`. -/
@[expose]
def GloballySmallerOn (I : Set ℝ) (n : ℕ) (M N : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → M x ≤ N x

/-- Definitional expansion of `PaperLib.Real.GloballySmallerOn`. -/
theorem globallySmallerOn_def (I : Set ℝ) (n : ℕ) (M N : (Fin n → ℝ) → ℝ) :
    GloballySmallerOn I n M N = (∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → M x ≤ N x) :=
  rfl

/-- Characterization of `PaperLib.Real.GloballySmallerOn`. -/
@[grind =]
theorem globallySmallerOn_iff {I : Set ℝ} {n : ℕ} {M N : (Fin n → ℝ) → ℝ} :
    GloballySmallerOn I n M N ↔ ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → M x ≤ N x :=
  Iff.rfl

/-- Global comparison on an open set `I` implies local comparison on `I`. -/
theorem GloballySmallerOn.locallySmallerOn {I : Set ℝ} {n : ℕ} {M N : (Fin n → ℝ) → ℝ}
    (hMN : GloballySmallerOn I n M N) (hI : IsOpen I) :
    LocallySmallerOn I n M N :=
  ⟨Set.pi Set.univ (fun _ ↦ I), isOpen_set_pi Set.finite_univ fun _ _ ↦ hI,
    fun _ hx _ ↦ hx _ (Set.mem_univ _), fun _ hy _ _ ↦ hy,
    fun x hx ↦ hMN x fun i ↦ hx i (Set.mem_univ i)⟩

/-! ### 3. Generalized Bajraktarević Means -/

/-- The generalized **Bajraktarević mean** associated with a generator `f : ℝ → ℝ` on
`I : Set ℝ` and weight functions `p : Fin n → ℝ → ℝ`, evaluated at `x : Fin n → ℝ` as
`f⁻¹((∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i))` via `PaperLib.Real.intervalInv`. -/
@[expose]
noncomputable def bajraktarevicMean (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  intervalInv I f ((∑ i : Fin n, p i (x i) * f (x i)) / ∑ i : Fin n, p i (x i))

/-- Definitional expansion of `PaperLib.Real.bajraktarevicMean`. -/
theorem bajraktarevicMean_def (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    bajraktarevicMean I f p x =
      intervalInv I f ((∑ i : Fin n, p i (x i) * f (x i)) / ∑ i : Fin n, p i (x i)) :=
  rfl

/-- Unfolding lemma for `PaperLib.Real.bajraktarevicMean`. -/
@[simp, grind =]
theorem bajraktarevicMean_apply (I : Set ℝ) (f : ℝ → ℝ) {n : ℕ}
    (p : Fin n → ℝ → ℝ) (x : Fin n → ℝ) :
    bajraktarevicMean I f p x =
      intervalInv I f ((∑ i : Fin n, p i (x i) * f (x i)) / ∑ i : Fin n, p i (x i)) :=
  rfl

private lemma weightedAvg_bounds_of_nonneg {n : ℕ} {w y : Fin n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw_pos : 0 < ∑ i, w i) :
    ∃ i_min i_max : Fin n,
      (∀ i, y i_min ≤ y i) ∧ (∀ i, y i ≤ y i_max) ∧
      y i_min ≤ (∑ i, w i * y i) / ∑ i, w i ∧
      (∑ i, w i * y i) / ∑ i, w i ≤ y i_max := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hw_pos
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ y hne
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ y hne
  have hlo : y i_min ≤ (∑ i, w i * y i) / ∑ i, w i := by
    rw [le_div_iff₀ hw_pos, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hmin i (Finset.mem_univ i)) (hw i)
  have hhi : (∑ i, w i * y i) / ∑ i, w i ≤ y i_max := by
    rw [div_le_iff₀ hw_pos, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm (y i_max)]
    exact mul_le_mul_of_nonneg_left (hmax i (Finset.mem_univ i)) (hw i)
  exact ⟨i_min, i_max, fun i ↦ hmin i (Finset.mem_univ i),
    fun i ↦ hmax i (Finset.mem_univ i), hlo, hhi⟩

private lemma weightedAvg_strict_bounds_of_pos {n : ℕ} {w y : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (hne : ∃ i j, y i < y j) :
    ∃ i_min i_max : Fin n,
      y i_min < (∑ i, w i * y i) / ∑ i, w i ∧
      (∑ i, w i * y i) / ∑ i, w i < y i_max := by
  obtain ⟨i₀, j₀, hij⟩ := hne
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨i_min, _, hmin⟩ := Finset.exists_min_image Finset.univ y huniv
  obtain ⟨i_max, _, hmax⟩ := Finset.exists_max_image Finset.univ y huniv
  have hminmax : y i_min < y i_max :=
    (hmin i₀ (Finset.mem_univ i₀)).trans_lt (hij.trans_le (hmax j₀ (Finset.mem_univ j₀)))
  have hw_pos : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw i) huniv
  have hlo : y i_min < (∑ i, w i * y i) / ∑ i, w i := by
    rw [lt_div_iff₀ hw_pos, Finset.mul_sum, ← sub_pos, ← Finset.sum_sub_distrib]
    have hterm : ∀ i, w i * y i - y i_min * w i = w i * (y i - y i_min) := fun i ↦ by ring
    simp_rw [hterm]
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (hw i).le (sub_nonneg.mpr (hmin i (Finset.mem_univ i))))
      ⟨i_max, Finset.mem_univ i_max, mul_pos (hw i_max) (sub_pos.mpr hminmax)⟩
  have hhi : (∑ i, w i * y i) / ∑ i, w i < y i_max := by
    rw [div_lt_iff₀ hw_pos, Finset.mul_sum, ← sub_pos, ← Finset.sum_sub_distrib]
    have hterm : ∀ i, y i_max * w i - w i * y i = w i * (y i_max - y i) := fun i ↦ by ring
    simp_rw [hterm]
    exact Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (hw i).le (sub_nonneg.mpr (hmax i (Finset.mem_univ i))))
      ⟨i_min, Finset.mem_univ i_min, mul_pos (hw i_min) (sub_pos.mpr hminmax)⟩
  exact ⟨i_min, i_max, hlo, hhi⟩

/-- For any continuous generator `f` on a nonempty open interval `I`, any tuple `x` in `I ^ n`,
and nonnegative weights `p i (x i)` with strictly positive sum, the weighted average
`(∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i)` lies in the image `f '' I`. -/
theorem weightedAvg_mem_image {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) {n : ℕ} {p : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (hp_nonneg : ∀ i, 0 ≤ p i (x i))
    (hp_pos : 0 < ∑ i, p i (x i)) :
    ((∑ i : Fin n, p i (x i) * f (x i)) / ∑ i : Fin n, p i (x i)) ∈ f '' I := by
  obtain ⟨i_min, i_max, _, _, hlo, hhi⟩ := weightedAvg_bounds_of_nonneg hp_nonneg hp_pos
  have hord : (f '' I).OrdConnected :=
    isPreconnected_iff_ordConnected.mp (hI.isConnected.isPreconnected.image f hfc)
  exact hord.out (Set.mem_image_of_mem f (hx i_min)) (Set.mem_image_of_mem f (hx i_max))
    ⟨hlo, hhi⟩

/-- Range membership for `Real.bajraktarevicMean`: under nonnegativity and positive total weight,
`bajraktarevicMean I f p x ∈ I`. -/
theorem bajraktarevicMean_mem {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) {n : ℕ} {p : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (hp_nonneg : ∀ i, 0 ≤ p i (x i))
    (hp_pos : 0 < ∑ i, p i (x i)) :
    bajraktarevicMean I f p x ∈ I :=
  intervalInv_mem (weightedAvg_mem_image hI hfc hx hp_nonneg hp_pos)

/-- Applying the generator `f` to `Real.bajraktarevicMean I f p x` recovers the `f`-weighted
average `(∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i)`. -/
theorem apply_bajraktarevicMean {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) {n : ℕ} {p : Fin n → ℝ → ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ I) (hp_nonneg : ∀ i, 0 ≤ p i (x i))
    (hp_pos : 0 < ∑ i, p i (x i)) :
    f (bajraktarevicMean I f p x) =
      (∑ i : Fin n, p i (x i) * f (x i)) / ∑ i : Fin n, p i (x i) :=
  apply_intervalInv_eq (weightedAvg_mem_image hI hfc hx hp_nonneg hp_pos)

/-- Diagonal idempotence of `Real.bajraktarevicMean`: if `f` is injective on `I`, `y ∈ I`, and
`∑ i, p i y ≠ 0`, then `bajraktarevicMean I f p (fun _ ↦ y) = y`. -/
theorem bajraktarevicMean_diag {I : Set ℝ} {f : ℝ → ℝ} (hf : Set.InjOn f I) {n : ℕ}
    (p : Fin n → ℝ → ℝ) {y : ℝ} (hy : y ∈ I) (hp : ∑ i : Fin n, p i y ≠ 0) :
    bajraktarevicMean I f p (fun _ ↦ y) = y := by
  rw [bajraktarevicMean_apply, ← Finset.sum_mul, mul_div_cancel_left₀ _ hp,
    intervalInv_apply_eq hf hy]

/-- Unary collapse of `Real.bajraktarevicMean`: for `n = 1`, `x 0 ∈ I`, and `p 0 (x 0) ≠ 0`,
`bajraktarevicMean I f p x = x 0`. -/
theorem bajraktarevicMean_finOne {I : Set ℝ} {f : ℝ → ℝ} (hf : Set.InjOn f I)
    (p : Fin 1 → ℝ → ℝ) (x : Fin 1 → ℝ) (hx : x 0 ∈ I) (hp : p 0 (x 0) ≠ 0) :
    bajraktarevicMean I f p x = x 0 := by
  simp only [bajraktarevicMean_apply, Fin.sum_univ_one]
  rw [mul_div_cancel_left₀ _ hp, intervalInv_apply_eq hf hx]

/-- Domain congruence for `Real.bajraktarevicMean`: if `f₁` agrees with `f₂` on `I` and each
`p₁ i` agrees with `p₂ i` on `I`, then `bajraktarevicMean I f₁ p₁ x = bajraktarevicMean I f₂ p₂ x`
for every tuple `x` with entries in `I`. -/
theorem bajraktarevicMean_congr {I : Set ℝ} {f₁ f₂ : ℝ → ℝ} (hf : Set.EqOn f₁ f₂ I)
    {n : ℕ} {p₁ p₂ : Fin n → ℝ → ℝ} (hp : ∀ i, Set.EqOn (p₁ i) (p₂ i) I)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I) :
    bajraktarevicMean I f₁ p₁ x = bajraktarevicMean I f₂ p₂ x := by
  have hsum_num : ∑ i : Fin n, p₁ i (x i) * f₁ (x i) = ∑ i : Fin n, p₂ i (x i) * f₂ (x i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hp i (hx i), hf (hx i)]
  have hsum_den : ∑ i : Fin n, p₁ i (x i) = ∑ i : Fin n, p₂ i (x i) :=
    Finset.sum_congr rfl fun i _ ↦ hp i (hx i)
  simp only [bajraktarevicMean_apply, intervalInv_apply, hsum_num, hsum_den]
  have hpred : (fun a ↦ a ∈ I ∧ f₁ a = (∑ i, p₂ i (x i) * f₂ (x i)) / ∑ i, p₂ i (x i)) =
      (fun a ↦ a ∈ I ∧ f₂ a = (∑ i, p₂ i (x i) * f₂ (x i)) / ∑ i, p₂ i (x i)) :=
    funext fun a ↦ propext (and_congr_right fun ha ↦ by rw [hf ha])
  simp only [Function.invFunOn]
  split_ifs with h₁ h₂ h₂
  · congr 1
  · exact absurd (by simpa only [← hpred] using h₁) h₂
  · exact absurd (by simpa only [hpred] using h₂) h₁
  · rfl

/-- Every Bajraktarević mean with continuous, strictly monotone (increasing or decreasing)
generator on a nonempty open interval `I`, nonnegative weight functions, and everywhere strictly
positive total weight on `I ^ n` is a mean (`Real.IsMeanOn`) on `I`. -/
theorem isMeanOn_bajraktarevicMean {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) (hf : StrictMonoOn f I ∨ StrictAntiOn f I) {n : ℕ}
    {p : Fin n → ℝ → ℝ} (hp_nonneg : ∀ i, ∀ y ∈ I, 0 ≤ p i y)
    (hp_pos : ∀ x : Fin n → ℝ, (∀ i, x i ∈ I) → 0 < ∑ i, p i (x i)) :
    IsMeanOn I n (bajraktarevicMean I f p) := by
  intro x hx
  have hp₀ : ∀ i, 0 ≤ p i (x i) := fun i ↦ hp_nonneg i (x i) (hx i)
  have hp₁ : 0 < ∑ i, p i (x i) := hp_pos x hx
  obtain ⟨i_min, i_max, _, _, hlo, hhi⟩ := weightedAvg_bounds_of_nonneg hp₀ hp₁
  have hmem : bajraktarevicMean I f p x ∈ I := bajraktarevicMean_mem hI hfc hx hp₀ hp₁
  have happ : f (bajraktarevicMean I f p x) =
      (∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i) :=
    apply_bajraktarevicMean hI hfc hx hp₀ hp₁
  rw [← happ] at hlo hhi
  rcases hf with hmono | hanti
  · exact ⟨⟨i_min, (hmono.le_iff_le (hx i_min) hmem).mp hlo⟩,
      ⟨i_max, (hmono.le_iff_le hmem (hx i_max)).mp hhi⟩⟩
  · exact ⟨⟨i_max, (hanti.le_iff_ge hmem (hx i_max)).mp hhi⟩,
      ⟨i_min, (hanti.le_iff_ge (hx i_min) hmem).mp hlo⟩⟩

/-- Every Bajraktarević mean with continuous, strictly monotone (increasing or decreasing)
generator on a nonempty open interval `I`, positive dimension `0 < n`, and everywhere strictly
positive weight functions `0 < p i y` on `I` is a strict mean (`Real.IsStrictMeanOn`) on `I`. -/
theorem isStrictMeanOn_bajraktarevicMean {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) (hf : StrictMonoOn f I ∨ StrictAntiOn f I) {n : ℕ} (hn : 0 < n)
    {p : Fin n → ℝ → ℝ} (hp : ∀ i, ∀ y ∈ I, 0 < p i y) :
    IsStrictMeanOn I n (bajraktarevicMean I f p) := by
  refine ⟨isMeanOn_bajraktarevicMean hI hfc hf (fun i y hy ↦ (hp i y hy).le)
    (fun x hx ↦ Finset.sum_pos (fun i _ ↦ hp i (x i) (hx i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩), ?_⟩
  intro x hx hne
  have hp₀ : ∀ i, 0 ≤ p i (x i) := fun i ↦ (hp i (x i) (hx i)).le
  have hp₁ : 0 < ∑ i, p i (x i) :=
    Finset.sum_pos (fun i _ ↦ hp i (x i) (hx i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hmem : bajraktarevicMean I f p x ∈ I := bajraktarevicMean_mem hI hfc hx hp₀ hp₁
  have happ : f (bajraktarevicMean I f p x) =
      (∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i) :=
    apply_bajraktarevicMean hI hfc hx hp₀ hp₁
  obtain ⟨i₀, j₀, hij⟩ := hne
  rcases hf with hmono | hanti
  · obtain ⟨i_min, i_max, hlo, hhi⟩ :=
      weightedAvg_strict_bounds_of_pos (y := fun k ↦ f (x k)) (fun k ↦ hp k (x k) (hx k))
        ⟨i₀, j₀, hmono (hx i₀) (hx j₀) hij⟩
    rw [← happ] at hlo hhi
    exact ⟨⟨i_min, (hmono.lt_iff_lt (hx i_min) hmem).mp hlo⟩,
      ⟨i_max, (hmono.lt_iff_lt hmem (hx i_max)).mp hhi⟩⟩
  · obtain ⟨i_min, i_max, hlo, hhi⟩ :=
      weightedAvg_strict_bounds_of_pos (y := fun k ↦ f (x k)) (fun k ↦ hp k (x k) (hx k))
        ⟨j₀, i₀, hanti (hx i₀) (hx j₀) hij⟩
    rw [← happ] at hlo hhi
    exact ⟨⟨i_max, (hanti.lt_iff_gt hmem (hx i_max)).mp hhi⟩,
      ⟨i_min, (hanti.lt_iff_gt (hx i_min) hmem).mp hlo⟩⟩

private lemma sum_mul_sub_eq {n : ℕ} (w z : Fin n → ℝ) (c : ℝ) :
    (∑ i : Fin n, w i * z i) - c * ∑ i : Fin n, w i = ∑ i : Fin n, w i * (z i - c) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Ratio-free upper-bound equivalence for `Real.bajraktarevicMean` with a strictly increasing
generator `f`: for `y ∈ I`, `bajraktarevicMean I f p x ≤ y` if and only if
`∑ i, p i (x i) * (f (x i) - f y) ≤ 0`. -/
theorem bajraktarevicMean_le_iff {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) (hf : StrictMonoOn f I) {n : ℕ} {p : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I) (hp_nonneg : ∀ i, 0 ≤ p i (x i))
    (hp_pos : 0 < ∑ i, p i (x i)) {y : ℝ} (hy : y ∈ I) :
    bajraktarevicMean I f p x ≤ y ↔ ∑ i : Fin n, p i (x i) * (f (x i) - f y) ≤ 0 := by
  have hmem : bajraktarevicMean I f p x ∈ I := bajraktarevicMean_mem hI hfc hx hp_nonneg hp_pos
  have happ : f (bajraktarevicMean I f p x) =
      (∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i) :=
    apply_bajraktarevicMean hI hfc hx hp_nonneg hp_pos
  rw [← hf.le_iff_le hmem hy, happ, div_le_iff₀ hp_pos, ← sub_nonpos, sum_mul_sub_eq]

/-- Ratio-free lower-bound equivalence for `Real.bajraktarevicMean` with a strictly increasing
generator `f`: for `y ∈ I`, `y ≤ bajraktarevicMean I f p x` if and only if
`0 ≤ ∑ i, p i (x i) * (f (x i) - f y)`. -/
theorem le_bajraktarevicMean_iff {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) (hf : StrictMonoOn f I) {n : ℕ} {p : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I) (hp_nonneg : ∀ i, 0 ≤ p i (x i))
    (hp_pos : 0 < ∑ i, p i (x i)) {y : ℝ} (hy : y ∈ I) :
    y ≤ bajraktarevicMean I f p x ↔ 0 ≤ ∑ i : Fin n, p i (x i) * (f (x i) - f y) := by
  have hmem : bajraktarevicMean I f p x ∈ I := bajraktarevicMean_mem hI hfc hx hp_nonneg hp_pos
  have happ : f (bajraktarevicMean I f p x) =
      (∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i) :=
    apply_bajraktarevicMean hI hfc hx hp_nonneg hp_pos
  rw [← hf.le_iff_le hy hmem, happ, le_div_iff₀ hp_pos, ← sub_nonneg, sum_mul_sub_eq]

/-- Ratio-free upper-bound equivalence for `Real.bajraktarevicMean` with a strictly decreasing
generator `f`: for `y ∈ I`, `bajraktarevicMean I f p x ≤ y` if and only if
`0 ≤ ∑ i, p i (x i) * (f (x i) - f y)`. -/
theorem bajraktarevicMean_le_iff_of_strictAnti {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) (hf : StrictAntiOn f I) {n : ℕ} {p : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I) (hp_nonneg : ∀ i, 0 ≤ p i (x i))
    (hp_pos : 0 < ∑ i, p i (x i)) {y : ℝ} (hy : y ∈ I) :
    bajraktarevicMean I f p x ≤ y ↔ 0 ≤ ∑ i : Fin n, p i (x i) * (f (x i) - f y) := by
  have hmem : bajraktarevicMean I f p x ∈ I := bajraktarevicMean_mem hI hfc hx hp_nonneg hp_pos
  have happ : f (bajraktarevicMean I f p x) =
      (∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i) :=
    apply_bajraktarevicMean hI hfc hx hp_nonneg hp_pos
  rw [← hf.le_iff_ge hy hmem, happ, le_div_iff₀ hp_pos, ← sub_nonneg, sum_mul_sub_eq]

/-- Ratio-free lower-bound equivalence for `Real.bajraktarevicMean` with a strictly decreasing
generator `f`: for `y ∈ I`, `y ≤ bajraktarevicMean I f p x` if and only if
`∑ i, p i (x i) * (f (x i) - f y) ≤ 0`. -/
theorem le_bajraktarevicMean_iff_of_strictAnti {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hfc : ContinuousOn f I) (hf : StrictAntiOn f I) {n : ℕ} {p : Fin n → ℝ → ℝ}
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I) (hp_nonneg : ∀ i, 0 ≤ p i (x i))
    (hp_pos : 0 < ∑ i, p i (x i)) {y : ℝ} (hy : y ∈ I) :
    y ≤ bajraktarevicMean I f p x ↔ ∑ i : Fin n, p i (x i) * (f (x i) - f y) ≤ 0 := by
  have hmem : bajraktarevicMean I f p x ∈ I := bajraktarevicMean_mem hI hfc hx hp_nonneg hp_pos
  have happ : f (bajraktarevicMean I f p x) =
      (∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i) :=
    apply_bajraktarevicMean hI hfc hx hp_nonneg hp_pos
  rw [← hf.le_iff_ge hmem hy, happ, div_le_iff₀ hp_pos, ← sub_nonpos, sum_mul_sub_eq]

/-- Comparison equivalence between two Bajraktarević means with the same strictly increasing
generator `f` and weight families `p` and `q`:
`bajraktarevicMean I f p x ≤ bajraktarevicMean I f q x` if and only if
`(∑ i, p i (x i) * f (x i)) / ∑ i, p i (x i) ≤
(∑ i, q i (x i) * f (x i)) / ∑ i, q i (x i)`. -/
theorem bajraktarevicMean_le_bajraktarevicMean_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {f : ℝ → ℝ} (hfc : ContinuousOn f I) (hf : StrictMonoOn f I) {n : ℕ}
    {p q : Fin n → ℝ → ℝ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ I)
    (hp_nonneg : ∀ i, 0 ≤ p i (x i)) (hp_pos : 0 < ∑ i, p i (x i))
    (hq_nonneg : ∀ i, 0 ≤ q i (x i)) (hq_pos : 0 < ∑ i, q i (x i)) :
    bajraktarevicMean I f p x ≤ bajraktarevicMean I f q x ↔
      (∑ i : Fin n, p i (x i) * f (x i)) / ∑ i : Fin n, p i (x i) ≤
        (∑ i : Fin n, q i (x i) * f (x i)) / ∑ i : Fin n, q i (x i) :=
  intervalInv_le_intervalInv_iff hf
    (weightedAvg_mem_image hI hfc hx hp_nonneg hp_pos)
    (weightedAvg_mem_image hI hfc hx hq_nonneg hq_pos)

/-! ### 4. Concrete Witnesses on `(0, ∞)` -/

/-- On `(0, ∞)` with `n > 0` and unit weights `p _ _ = 1`, the Bajraktarević mean generated by
`id` equals the arithmetic mean `(∑ i, x i) / n`. -/
theorem arithBajraktarevicMean_Ioi_eq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioi (0 : ℝ)) :
    bajraktarevicMean (Set.Ioi (0 : ℝ)) id (fun _ _ ↦ 1) x = (∑ i : Fin n, x i) / n := by
  have hsum_pos : (0 : ℝ) < ∑ _i : Fin n, (1 : ℝ) := by simpa using hn
  have havg_mem : ((∑ i : Fin n, (1 : ℝ) * id (x i)) / ∑ _i : Fin n, (1 : ℝ)) ∈
      id '' Set.Ioi (0 : ℝ) :=
    weightedAvg_mem_image (p := fun _ _ ↦ (1 : ℝ)) (isOpenInterval_Ioi 0) continuousOn_id hx
      (fun _ ↦ zero_le_one) hsum_pos
  have havg_eq : ((∑ i : Fin n, (1 : ℝ) * id (x i)) / ∑ _i : Fin n, (1 : ℝ)) =
      (∑ i : Fin n, x i) / n := by
    simp
  rw [bajraktarevicMean_apply]
  have hinv := intervalInv_apply_eq (I := Set.Ioi (0 : ℝ)) (f := id)
    (Set.injOn_id (Set.Ioi 0)) (by simpa only [Set.image_id] using havg_mem)
  rw [id_eq] at hinv
  rw [hinv, havg_eq]

/-- On `(0, ∞)` with `n = 2` and unit weights, the Bajraktarević mean generated by `Real.log`
equals the binary geometric mean `√(x 0 * x 1)`. -/
theorem geomBajraktarevicMean_Ioi_two_eq {x : Fin 2 → ℝ} (hx : ∀ i, x i ∈ Set.Ioi (0 : ℝ)) :
    bajraktarevicMean (Set.Ioi (0 : ℝ)) Real.log (fun _ _ ↦ 1) x = √(x 0 * x 1) := by
  have hx0 : 0 < x 0 := hx 0
  have hx1 : 0 < x 1 := hx 1
  have hsqrt_pos : 0 < √(x 0 * x 1) := Real.sqrt_pos.mpr (mul_pos hx0 hx1)
  have hlog_eq : ((∑ i : Fin 2, (1 : ℝ) * Real.log (x i)) / ∑ _i : Fin 2, (1 : ℝ)) =
      Real.log (√(x 0 * x 1)) := by
    simp only [Fin.sum_univ_two, one_mul]
    rw [Real.log_sqrt (mul_pos hx0 hx1).le, Real.log_mul hx0.ne' hx1.ne']
    ring
  rw [bajraktarevicMean_apply, hlog_eq]
  exact intervalInv_apply_eq Real.strictMonoOn_log.injOn hsqrt_pos

/-- The binary Bajraktarević mean generated by `Real.log` with unit weights is a strict mean on
`(0, ∞)`. -/
theorem isStrictMeanOn_geomBajraktarevicMean_Ioi :
    IsStrictMeanOn (Set.Ioi (0 : ℝ)) 2
      (bajraktarevicMean (Set.Ioi (0 : ℝ)) Real.log (fun _ _ ↦ 1)) :=
  isStrictMeanOn_bajraktarevicMean (isOpenInterval_Ioi 0)
    (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)
    (Or.inl Real.strictMonoOn_log) (by decide) (fun _ _ _ ↦ zero_lt_one)

/-- The binary Bajraktarević mean generated by `id` with unit weights is a strict mean on
`(0, ∞)`. -/
theorem isStrictMeanOn_arithBajraktarevicMean_Ioi :
    IsStrictMeanOn (Set.Ioi (0 : ℝ)) 2
      (bajraktarevicMean (Set.Ioi (0 : ℝ)) id (fun _ _ ↦ 1)) :=
  isStrictMeanOn_bajraktarevicMean (isOpenInterval_Ioi 0) continuousOn_id
    (Or.inl (strictMono_id.strictMonoOn (Set.Ioi 0))) (by decide) (fun _ _ _ ↦ zero_lt_one)

/-- On `(0, ∞)`, the binary logarithmic-generator Bajraktarević mean (geometric mean) is globally
smaller than the identity-generator Bajraktarević mean (arithmetic mean). -/
theorem geomBajraktarevicMean_globallySmallerOn_arith :
    GloballySmallerOn (Set.Ioi (0 : ℝ)) 2
      (bajraktarevicMean (Set.Ioi (0 : ℝ)) Real.log (fun _ _ ↦ 1))
      (bajraktarevicMean (Set.Ioi (0 : ℝ)) id (fun _ _ ↦ 1)) := by
  intro x hx
  rw [geomBajraktarevicMean_Ioi_two_eq hx, arithBajraktarevicMean_Ioi_eq (by decide) hx]
  simp only [Fin.sum_univ_two, Nat.cast_ofNat]
  have hx0 : 0 ≤ x 0 := (hx 0).le
  have hx1 : 0 ≤ x 1 := (hx 1).le
  rw [Real.sqrt_mul hx0]
  nlinarith [sq_nonneg (√(x 0) - √(x 1)), Real.sq_sqrt hx0, Real.sq_sqrt hx1]

/-- Explicit witness at `(1, 4) ∈ (0, ∞)²` showing strict separation between the geometric
Bajraktarević mean (`2`) and the arithmetic Bajraktarević mean (`5 / 2`), together with the strict
mean inequalities `1 < 2 < 5 / 2 < 4`. -/
private theorem geomBajraktarevicMean_lt_arith_witness :
    let x : Fin 2 → ℝ := ![1, 4]
    bajraktarevicMean (Set.Ioi (0 : ℝ)) Real.log (fun _ _ ↦ 1) x = 2 ∧
      bajraktarevicMean (Set.Ioi (0 : ℝ)) id (fun _ _ ↦ 1) x = 5 / 2 ∧
      x 0 < bajraktarevicMean (Set.Ioi (0 : ℝ)) Real.log (fun _ _ ↦ 1) x ∧
      bajraktarevicMean (Set.Ioi (0 : ℝ)) Real.log (fun _ _ ↦ 1) x <
        bajraktarevicMean (Set.Ioi (0 : ℝ)) id (fun _ _ ↦ 1) x ∧
      bajraktarevicMean (Set.Ioi (0 : ℝ)) id (fun _ _ ↦ 1) x < x 1 := by
  intro x
  have hx : ∀ i : Fin 2, x i ∈ Set.Ioi (0 : ℝ) := by
    intro i
    fin_cases i <;> norm_num [x]
  have hg : bajraktarevicMean (Set.Ioi (0 : ℝ)) Real.log (fun _ _ ↦ 1) x = 2 := by
    rw [geomBajraktarevicMean_Ioi_two_eq hx]
    have h4 : √(4 : ℝ) = 2 := by
      have hsq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    simp [x, h4]
  have ha : bajraktarevicMean (Set.Ioi (0 : ℝ)) id (fun _ _ ↦ 1) x = 5 / 2 := by
    rw [arithBajraktarevicMean_Ioi_eq (by decide) hx]
    simp only [Fin.sum_univ_two, Nat.cast_ofNat, x]
    norm_num
  rw [hg, ha]
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> norm_num [x]

/-- Explicit witness for a genuinely non-quasi-arithmetic Bajraktarević mean on `(0, ∞)` with
state-dependent weight `p _ y = y` and generator `id` (the contraharmonic mean), verifying
`IsStrictMeanOn` and exact evaluation `5 / 2` at `(1, 3)` strictly between `1` and `3`. -/
private theorem contraharmonicBajraktarevicMean_witness :
    IsStrictMeanOn (Set.Ioi (0 : ℝ)) 2
      (bajraktarevicMean (Set.Ioi (0 : ℝ)) id (fun _ y ↦ y)) ∧
      bajraktarevicMean (Set.Ioi (0 : ℝ)) id (fun _ y ↦ y) ![1, 3] = 5 / 2 := by
  refine ⟨isStrictMeanOn_bajraktarevicMean (isOpenInterval_Ioi 0) continuousOn_id
    (Or.inl (strictMono_id.strictMonoOn (Set.Ioi 0))) (by decide) (fun _ _ hy ↦ hy), ?_⟩
  rw [bajraktarevicMean_apply]
  have hval : ((∑ i : Fin 2, (![1, 3] : Fin 2 → ℝ) i * id (![1, 3] i)) /
      ∑ i : Fin 2, (![1, 3] : Fin 2 → ℝ) i) = (5 / 2 : ℝ) := by
    simp only [Fin.sum_univ_two, id_eq]
    norm_num
  rw [hval]
  exact intervalInv_apply_eq (I := Set.Ioi (0 : ℝ)) (f := id)
    (Set.injOn_id (Set.Ioi 0)) (by norm_num)

end PaperLib.Real
