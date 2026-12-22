/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Almost Convex Metric Spaces and Iterated Thickening Additivity

A pseudometric space $(X, d)$ is *almost convex* if iterated open thickenings of every
nonempty subset satisfy the additive law
`thickening r (thickening ε s) = thickening (ε + r) s` for all $\varepsilon, r > 0$. Equivalently,
open balls satisfy `thickening r (ball x ε) = ball x (ε + r)`, or every pair $x, y \in X$ with
$d(x, y) < \varepsilon + r$ admits an approximate interpolation point $z \in X$ satisfying
$d(x, z) < r$ and $d(z, y) < \varepsilon$. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Metric.IsAlmostConvex`: typeclass characterizing almost convex pseudometric spaces via additive
  composition of positive open thickenings of nonempty subsets.

## Main results

* `Metric.isAlmostConvex_def`, `Metric.isAlmostConvex_iff`: equational and logical
  characterizations of `Metric.IsAlmostConvex`.
* `Metric.IsAlmostConvex.thickening_thickening`,
  `Metric.IsAlmostConvex.thickening_thickening_singleton`: iterated open thickening and
  open-ball thickening identities for arbitrary subsets (including `∅`) and singletons.
* `Metric.isAlmostConvex_iff_thickening_ball`,
  `Metric.isAlmostConvex_iff_exists_dist_lt_lt`, `Metric.IsAlmostConvex.exists_dist_lt_lt`:
  characterizations via open-ball thickenings and approximate metric interpolation.
* `Metric.IsAlmostConvex.cthickening_thickening`, `Metric.IsAlmostConvex.closure_thickening`,
  `Metric.IsAlmostConvex.thickening_cthickening`, `Metric.IsAlmostConvex.cthickening_cthickening`:
  extension of thickening additivity to closed thickenings and closures of open thickenings.
* `IsometryEquiv.isAlmostConvex_iff`, `Metric.instIsAlmostConvexOfSubsingleton`,
  `Metric.instIsAlmostConvexOfSeminormedSpace`, `Convex.isAlmostConvex`: isometric invariance,
  subsingleton and real seminormed instances, and convexity permanence for arbitrary convex
  subsets of real seminormed spaces.
* `Metric.not_isAlmostConvex_pair_zero_one`, `Metric.not_isAlmostConvex_int`: discrete
  counterexamples showing that neither `({0, 1} : Set ℝ)` nor `ℤ` is almost convex.

## References

* Gerald Beer, *Metric spaces with nice closed balls and distance functions for closed sets*,
  Bull. Aust. Math. Soc. **35** (1987), 81–96, `doi:10.1017/s000497270001306x`.
* Gerald Beer, *Topologies on Closed and Closed Convex Sets*, Mathematics and Its Applications,
  Kluwer Academic Publishers, 1993, `doi:10.1007/978-94-015-8149-3`.
* Yogesh Agarwal, Varun Jindal, *Set Convergences via bornology*, arXiv:2405.07705 (2024)
  (source licensed under CC BY 4.0).

## Tags

metric space, almost convex, thickening, closed thickening, convex set
-/

public section

open Set
open scoped ENNReal NNReal

namespace Metric

/-! ### Definition and Core API -/

section Definitions

/-- A pseudometric space `X` is *almost convex* if iterated open thickenings of every nonempty
subset satisfy `thickening r (thickening ε s) = thickening (ε + r) s` for all `0 < ε` and
`0 < r`. -/
class IsAlmostConvex (X : Type*) [PseudoMetricSpace X] : Prop where
  /-- Iterated open thickenings of nonempty subsets combine additively in radius. -/
  thickening_thickening_eq_add :
    ∀ s : Set X, s.Nonempty → ∀ ε r : ℝ, 0 < ε → 0 < r →
      thickening r (thickening ε s) = thickening (ε + r) s

/-- Explicit equational unfolding of `Metric.IsAlmostConvex`. -/
theorem isAlmostConvex_def (X : Type*) [PseudoMetricSpace X] :
    IsAlmostConvex X =
      ∀ s : Set X, s.Nonempty → ∀ ε r : ℝ, 0 < ε → 0 < r →
        thickening r (thickening ε s) = thickening (ε + r) s :=
  propext ⟨fun h ↦ h.thickening_thickening_eq_add, fun h ↦ ⟨h⟩⟩

/-- Logical characterization of `Metric.IsAlmostConvex`. -/
@[simp, grind =]
theorem isAlmostConvex_iff {X : Type*} [PseudoMetricSpace X] :
    IsAlmostConvex X ↔
      ∀ s : Set X, s.Nonempty → ∀ ε r : ℝ, 0 < ε → 0 < r →
        thickening r (thickening ε s) = thickening (ε + r) s :=
  ⟨fun h ↦ h.thickening_thickening_eq_add, fun h ↦ ⟨h⟩⟩

end Definitions

/-! ### Basic API and Characterizations -/

section BasicAPI

variable {X : Type*} [PseudoMetricSpace X]

/-- In an almost convex pseudometric space, iterated positive open thickenings of any subset
(empty or nonempty) satisfy `thickening r (thickening ε s) = thickening (ε + r) s`. -/
theorem IsAlmostConvex.thickening_thickening [IsAlmostConvex X] {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (s : Set X) :
    thickening r (thickening ε s) = thickening (ε + r) s := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact IsAlmostConvex.thickening_thickening_eq_add s hs ε r hε hr

/-- In an almost convex pseudometric space, the `r`-thickening of an open ball `ball x ε` equals
`ball x (ε + r)` for all `0 < ε` and `0 < r`. -/
theorem IsAlmostConvex.thickening_thickening_singleton [IsAlmostConvex X] {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (x : X) :
    thickening r (ball x ε) = ball x (ε + r) := by
  simpa only [thickening_singleton] using
    IsAlmostConvex.thickening_thickening hε hr ({x} : Set X)

/-- A pseudometric space `X` is almost convex if and only if for every `x : X` and `0 < ε, r`,
`thickening r (ball x ε) = ball x (ε + r)`. -/
theorem isAlmostConvex_iff_thickening_ball :
    IsAlmostConvex X ↔
      ∀ (x : X) {ε r : ℝ}, 0 < ε → 0 < r → thickening r (ball x ε) = ball x (ε + r) := by
  refine ⟨fun h x ε r hε hr ↦ @IsAlmostConvex.thickening_thickening_singleton _ _ h _ _ hε hr x,
    fun h ↦ ⟨fun s _ ε r hε hr ↦ ?_⟩⟩
  refine Subset.antisymm ?_ (fun x hx ↦ ?_)
  · simpa only [add_comm] using thickening_thickening_subset r ε s
  · obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    have hxball : x ∈ thickening r (ball y ε) := by
      rw [h y hε hr, mem_ball]
      exact hxy
    exact thickening_subset_of_subset r (ball_subset_thickening hy ε) hxball

/-- Approximate metric interpolation characterization of almost convexity: `X` is almost convex
if and only if whenever `dist x y < ε + r` with `0 < ε` and `0 < r`, there exists `z : X` with
`dist x z < r` and `dist z y < ε`. -/
theorem isAlmostConvex_iff_exists_dist_lt_lt :
    IsAlmostConvex X ↔
      ∀ ⦃x y : X⦄ {ε r : ℝ}, 0 < ε → 0 < r → dist x y < ε + r →
        ∃ z : X, dist x z < r ∧ dist z y < ε := by
  rw [isAlmostConvex_iff_thickening_ball]
  constructor
  · intro h x y ε r hε hr hxy
    have hx : x ∈ thickening r (ball y ε) := by
      rw [h y hε hr, mem_ball]
      exact hxy
    simpa only [mem_thickening_iff, mem_ball, exists_prop, and_comm] using hx
  · intro h x ε r hε hr
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · simpa only [add_comm] using thickening_ball x r ε
    · rw [mem_ball] at hy
      obtain ⟨z, hyz, hzx⟩ := h hε hr hy
      exact mem_thickening_iff.mpr ⟨z, mem_ball.mpr hzx, hyz⟩

/-- In an almost convex pseudometric space, any two points at distance `< ε + r` (`0 < ε`,
`0 < r`) admit an intermediate point `z` with `dist x z < r` and `dist z y < ε`. -/
theorem IsAlmostConvex.exists_dist_lt_lt [IsAlmostConvex X] {x y : X} {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) (hxy : dist x y < ε + r) :
    ∃ z : X, dist x z < r ∧ dist z y < ε :=
  isAlmostConvex_iff_exists_dist_lt_lt.mp inferInstance hε hr hxy

end BasicAPI

/-! ### Closed Thickenings and Closures -/

section ClosedThickenings

variable {X : Type*} [PseudoMetricSpace X]

/-- In an almost convex pseudometric space,
`cthickening r (thickening ε s) = cthickening (ε + r) s` for all `0 < ε`, `0 ≤ r`, and
`s : Set X`. -/
theorem IsAlmostConvex.cthickening_thickening [IsAlmostConvex X] {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 ≤ r) (s : Set X) :
    cthickening r (thickening ε s) = cthickening (ε + r) s := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · simpa only [add_comm] using cthickening_thickening_subset hr ε s
  · rw [mem_cthickening_iff]
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
    have hrδ_pos : 0 < r + (δ : ℝ) := add_pos_of_nonneg_of_pos hr hδ_pos
    have hlt : infEDist x s < ENNReal.ofReal (ε + (r + (δ : ℝ))) := by
      refine lt_of_le_of_lt hx ?_
      rw [ENNReal.ofReal_lt_ofReal_iff (add_pos hε hrδ_pos)]
      linarith
    have hx' : x ∈ thickening (r + (δ : ℝ)) (thickening ε s) := by
      rw [IsAlmostConvex.thickening_thickening hε hrδ_pos]
      exact hlt
    rw [mem_thickening_iff_infEDist_lt, ENNReal.ofReal_add hr hδ_pos.le,
      ENNReal.ofReal_coe_nnreal] at hx'
    exact hx'.le

/-- In an almost convex pseudometric space, the closure of any positive open thickening
`thickening ε s` (`0 < ε`) equals the closed thickening `cthickening ε s`. -/
theorem IsAlmostConvex.closure_thickening [IsAlmostConvex X] {ε : ℝ} (hε : 0 < ε)
    (s : Set X) :
    closure (thickening ε s) = cthickening ε s := by
  rw [← cthickening_zero, IsAlmostConvex.cthickening_thickening hε le_rfl, add_zero]

/-- In an almost convex pseudometric space,
`thickening r (cthickening ε s) = thickening (ε + r) s` for all `0 ≤ ε`, `0 < r`, and
`s : Set X`. -/
theorem IsAlmostConvex.thickening_cthickening [IsAlmostConvex X] {ε r : ℝ} (hε : 0 ≤ ε)
    (hr : 0 < r) (s : Set X) :
    thickening r (cthickening ε s) = thickening (ε + r) s := by
  rcases hε.eq_or_lt with rfl | hε'
  · rw [cthickening_zero, thickening_closure, zero_add]
  · rw [← IsAlmostConvex.closure_thickening hε', thickening_closure,
      IsAlmostConvex.thickening_thickening hε' hr]

/-- In an almost convex pseudometric space,
`cthickening r (cthickening ε s) = cthickening (ε + r) s` for all `0 ≤ ε`, `0 ≤ r`, and
`s : Set X`. -/
theorem IsAlmostConvex.cthickening_cthickening [IsAlmostConvex X] {ε r : ℝ} (hε : 0 ≤ ε)
    (hr : 0 ≤ r) (s : Set X) :
    cthickening r (cthickening ε s) = cthickening (ε + r) s := by
  rcases hε.eq_or_lt with rfl | hε'
  · rw [cthickening_zero, cthickening_closure, zero_add]
  · rw [← IsAlmostConvex.closure_thickening hε', cthickening_closure,
      IsAlmostConvex.cthickening_thickening hε' hr]

end ClosedThickenings

/-! ### Isometric Invariance and Canonical Instances -/

section InvarianceAndInstances

private lemma isAlmostConvex_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) (hX : IsAlmostConvex X) : IsAlmostConvex Y := by
  rw [isAlmostConvex_iff_exists_dist_lt_lt]
  intro u v ε r hε hr huv
  have huv' : dist (e.symm u) (e.symm v) < ε + r := by
    simpa only [e.symm.dist_eq] using huv
  obtain ⟨w, huw, hwv⟩ := isAlmostConvex_iff_exists_dist_lt_lt.mp hX hε hr huv'
  refine ⟨e w, ?_, ?_⟩
  · rw [← e.apply_symm_apply u, e.dist_eq]; exact huw
  · rw [← e.apply_symm_apply v, e.dist_eq]; exact hwv

/-- Almost convexity is invariant under isometric equivalence. -/
theorem _root_.IsometryEquiv.isAlmostConvex_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    IsAlmostConvex X ↔ IsAlmostConvex Y :=
  ⟨isAlmostConvex_of_isometryEquiv e, isAlmostConvex_of_isometryEquiv e.symm⟩

/-- Every subsingleton pseudometric space (including the empty space) is almost convex. -/
instance instIsAlmostConvexOfSubsingleton {X : Type*} [PseudoMetricSpace X] [Subsingleton X] :
    IsAlmostConvex X := by
  rw [isAlmostConvex_iff_exists_dist_lt_lt]
  intro x y ε r hε hr _
  refine ⟨x, ?_, ?_⟩
  · simpa only [dist_self] using hr
  · simpa only [Subsingleton.elim x y, dist_self] using hε

/-- Every real seminormed vector space is almost convex. -/
instance instIsAlmostConvexOfSeminormedSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : IsAlmostConvex E where
  thickening_thickening_eq_add s _ ε r hε hr := by
    rw [add_comm]
    exact _root_.thickening_thickening hr hε s

private lemma dist_convexCombo_lt {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} {a b c d : ℝ} (hb : 0 < b) (hab : a + b = 1) (hxy : ‖x - y‖ < c)
    (hbc : b * c = d) :
    dist x (a • x + b • y) < d := by
  have hdiff : x - (a • x + b • y) = b • (x - y) := by
    calc x - (a • x + b • y)
      _ = ((1 : ℝ) - a) • x - b • y := by rw [sub_smul, one_smul, sub_add_eq_sub_sub]
      _ = b • x - b • y := by rw [← hab, add_sub_cancel_left]
      _ = b • (x - y) := (smul_sub _ _ _).symm
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hb.le, ← hbc]
  exact mul_lt_mul_of_pos_left hxy hb

/-- Any real-convex subset of a real seminormed vector space is almost convex with respect to the
induced subspace pseudometric. -/
theorem _root_.Convex.isAlmostConvex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) : IsAlmostConvex C := by
  rw [isAlmostConvex_iff_exists_dist_lt_lt]
  intro x y ε r hε hr hxy
  have hsum : 0 < ε + r := add_pos hε hr
  have ha_pos : 0 < ε / (ε + r) := div_pos hε hsum
  have hb_pos : 0 < r / (ε + r) := div_pos hr hsum
  have hab : ε / (ε + r) + r / (ε + r) = 1 := by rw [← add_div, div_self hsum.ne']
  let z : C := ⟨(ε / (ε + r)) • (x : E) + (r / (ε + r)) • (y : E),
    hC x.property y.property ha_pos.le hb_pos.le hab⟩
  have hdist : ‖(x : E) - (y : E)‖ < ε + r := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hxy
  refine ⟨z, ?_, ?_⟩
  · exact dist_convexCombo_lt hb_pos hab hdist (div_mul_cancel₀ _ hsum.ne')
  · rw [Subtype.dist_eq, dist_comm]
    dsimp only [z]
    rw [add_comm ((ε / (ε + r)) • (x : E))]
    exact dist_convexCombo_lt ha_pos (add_comm _ _ |>.trans hab)
      (by rwa [norm_sub_rev]) (div_mul_cancel₀ _ hsum.ne')

end InvarianceAndInstances

/-! ### Discrete Counterexamples -/

section Counterexamples

/-- The two-point discrete subspace `({0, 1} : Set ℝ)` is not almost convex. -/
theorem not_isAlmostConvex_pair_zero_one : ¬ IsAlmostConvex ({0, 1} : Set ℝ) := by
  intro h
  let x : ({0, 1} : Set ℝ) := ⟨0, mem_insert 0 _⟩
  let y : ({0, 1} : Set ℝ) := ⟨1, mem_insert_of_mem 0 rfl⟩
  have hxy : dist x y < (1 : ℝ) + 1 := by
    simp only [Subtype.dist_eq, Real.dist_eq, x, y]
    norm_num
  obtain ⟨z, hxz, hzy⟩ := isAlmostConvex_iff_exists_dist_lt_lt.mp h one_pos one_pos hxy
  rcases z.property with hz0 | hz1
  · simp only [Subtype.dist_eq, Real.dist_eq, y, hz0] at hzy
    norm_num at hzy
  · rw [mem_singleton_iff] at hz1
    simp only [Subtype.dist_eq, Real.dist_eq, x, hz1] at hxz
    norm_num at hxz

/-- The metric space of integers `ℤ` is not almost convex. -/
theorem not_isAlmostConvex_int : ¬ IsAlmostConvex ℤ := by
  intro h
  have h01 : dist (0 : ℤ) 1 < (1 : ℝ) + 1 := by
    rw [Int.dist_eq]
    norm_num
  obtain ⟨z, h0z, hz1⟩ := isAlmostConvex_iff_exists_dist_lt_lt.mp h one_pos one_pos h01
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [Int.dist_eq] at hz1
    norm_num at hz1
  · linarith [Int.pairwise_one_le_dist hz0.symm]

end Counterexamples

end Metric
