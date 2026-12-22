module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.FixedPoint.Maia
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Takahashi Convex Metric Spaces and Non-Normable Geodesic Witness

A *Takahashi convex structure* on a pseudometric space $(X, d)$ is a continuous map
$W : X \times X \times [0, 1] \to X$ satisfying
$d(u, W(x, y; t)) \le t\,d(u, x) + (1 - t)\,d(u, y)$ for all $u, x, y \in X$ and $t \in [0, 1]$
(Takahashi, 1970). It generalizes real normed spaces and their convex subsets to non-linear
geodesic and tree-like metric spaces.

## Main declarations

- `Metric.TakahashiConvexStructure`: bundled continuous convex structure (`@[ext]` on `combo`),
  with `dist_left_combo_le`, `dist_right_combo_le`, `dist_left_combo_eq`, `dist_right_combo_eq`,
  `dist_combo_self_eq_zero`, `continuous_combo_param`, `combo_zero`, `combo_one`, `combo_self`,
  and `injective_combo_param`.
- `Metric.takahashiAvg`: averaged operator $x \mapsto W(x, T(x); t)$, with `takahashiAvg_def`,
  `takahashiAvg_apply`, `takahashiAvg_zero`, `takahashiAvg_one`, `dist_self_takahashiAvg_eq`,
  `dist_apply_takahashiAvg_eq`, `continuous_takahashiAvg`, `isFixedPt_takahashiAvg_of_isFixedPt`,
  `isFixedPt_takahashiAvg_iff`, and `fixedPoints_takahashiAvg`.
- `Metric.TakahashiConvexStructure.contractingWith_takahashiAvg`, `fixedPoint`, `fixedPoint_def`,
  `isFixedPt_fixedPoint`, `eq_fixedPoint_of_isFixedPt`, `fixedPoints_eq_singleton`,
  `existsUnique_fixedPt`, `tendsto_iterate_takahashiAvg`, `tendsto_of_succ_eq_combo`,
  `dist_iterate_add_sub_one_takahashiAvg_le`, `dist_sub_one_le_of_succ_eq_combo`,
  `apriori_dist_iterate_takahashiAvg_le`, `apriori_dist_iterate_takahashiAvg_le_mul`,
  `aposteriori_dist_iterate_takahashiAvg_le`: fixed-point theorem, convergence, and error bounds
  reusing `ContractingWith.dist_iterate_add_sub_one_fixedPoint_le`.
- `Metric.TakahashiConvexStructure.ofNormedSpace`, `ofConvex`: canonical affine structures on
  real seminormed spaces and convex subsets.
- `Metric.nonempty_takahashiConvexStructure_real`, `isEmpty_takahashiConvexStructure_of_finite`,
  `isEmpty_takahashiConvexStructure_bool`, `exists_metricSpace_bool_dist_one_and_isEmpty`,
  `isEmpty_takahashiConvexStructure_int`: nontrivial positive and negative witnesses.
- `Metric.MetricTripod`: complete nontrivial 3-ray metric tripod (`MetricSpace`, `CompleteSpace`,
  `Nontrivial`), with `radius`, `mkRay`, `toVec`, `tripodDist`, `tripodDist_eq_sum_toVec`,
  `geodesicCombo`, `takahashiConvexStructure`, `combo_ray_ray_half_of_ne`, `rotateRay`,
  `isometry_rotateRay`, `isFixedPt_rotateRay_origin`, `fixedPoints_rotateRay_eq_singleton`,
  `not_exists_dist_rotateRay_le`, `not_contractingWith_rotateRay`, `combo_rotateRay_half`,
  `dist_combo_rotateRay_half_le`, and `not_exists_injective_map_combo`.

## References

* Christof Schötz, *Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces*,
  arXiv:2310.13668 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Metric

open Filter Function Set
open scoped NNReal Topology unitInterval

/-! ### Takahashi Convex Structure and Distance Identities -/

/-- A *Takahashi convex structure* on a pseudometric space `(X, dist)` is a continuous map
`combo : X → X → unitInterval → X` satisfying
`dist u (combo x y t) ≤ t * dist u x + (1 - t) * dist u y` for all `u, x, y : X` and `t`. -/
@[ext]
structure TakahashiConvexStructure (X : Type*) [PseudoMetricSpace X] where
  /-- The convex combination map `W(x, y; t)`. -/
  combo : X → X → unitInterval → X
  /-- Continuity of `(x, y, t) ↦ W(x, y; t)`. -/
  continuous_combo : Continuous fun p : X × X × unitInterval ↦ combo p.1 p.2.1 p.2.2
  /-- Takahashi convexity inequality: `dist u (W x y t) ≤ t * dist u x + (1 - t) * dist u y`. -/
  dist_combo_le : ∀ (u x y : X) (t : unitInterval),
    dist u (combo x y t) ≤ (t : ℝ) * dist u x + (1 - (t : ℝ)) * dist u y

namespace TakahashiConvexStructure

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X] (W : TakahashiConvexStructure X)

/-- Upper bound `dist x (W.combo x y t) ≤ (1 - t) * dist x y` from the left endpoint `x`. -/
theorem dist_left_combo_le (x y : X) (t : unitInterval) :
    dist x (W.combo x y t) ≤ (1 - (t : ℝ)) * dist x y := by
  simpa only [dist_self, mul_zero, zero_add] using W.dist_combo_le x x y t

/-- Upper bound `dist y (W.combo x y t) ≤ t * dist x y` from the right endpoint `y`. -/
theorem dist_right_combo_le (x y : X) (t : unitInterval) :
    dist y (W.combo x y t) ≤ (t : ℝ) * dist x y := by
  simpa only [dist_self, mul_zero, add_zero, dist_comm y x] using W.dist_combo_le y x y t

private theorem dist_le_add_combo (x y : X) (t : unitInterval) :
    dist x y ≤ dist x (W.combo x y t) + dist y (W.combo x y t) := by
  rw [dist_comm y]; exact dist_triangle x (W.combo x y t) y

/-- Exact distance identity `dist x (W.combo x y t) = (1 - t) * dist x y`. -/
theorem dist_left_combo_eq (x y : X) (t : unitInterval) :
    dist x (W.combo x y t) = (1 - (t : ℝ)) * dist x y := by
  linarith [W.dist_left_combo_le x y t, W.dist_right_combo_le x y t, W.dist_le_add_combo x y t]

/-- Exact distance identity `dist y (W.combo x y t) = t * dist x y`. -/
theorem dist_right_combo_eq (x y : X) (t : unitInterval) :
    dist y (W.combo x y t) = (t : ℝ) * dist x y := by
  linarith [W.dist_left_combo_le x y t, W.dist_right_combo_le x y t, W.dist_le_add_combo x y t]

/-- Diagonal points have zero distance to their convex combinations on any pseudometric space. -/
theorem dist_combo_self_eq_zero (x : X) (t : unitInterval) : dist x (W.combo x x t) = 0 := by
  rw [W.dist_left_combo_eq, dist_self, mul_zero]

/-- Continuity of `t ↦ W.combo x y t` for fixed endpoints `x, y`. -/
theorem continuous_combo_param (x y : X) : Continuous fun t : unitInterval ↦ W.combo x y t :=
  W.continuous_combo.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

end PseudoMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X] (W : TakahashiConvexStructure X)

/-- Endpoint identity `W.combo x y 0 = y` on a metric space. -/
@[simp, grind =] theorem combo_zero (x y : X) : W.combo x y 0 = y :=
  (dist_eq_zero.mp (by rw [W.dist_right_combo_eq]; simp)).symm

/-- Endpoint identity `W.combo x y 1 = x` on a metric space. -/
@[simp, grind =] theorem combo_one (x y : X) : W.combo x y 1 = x :=
  (dist_eq_zero.mp (by rw [W.dist_left_combo_eq]; simp)).symm

/-- Idempotence `W.combo x x t = x` on a metric space. -/
@[simp, grind =] theorem combo_self (x : X) (t : unitInterval) : W.combo x x t = x :=
  (dist_eq_zero.mp (W.dist_combo_self_eq_zero x t)).symm

/-- For distinct endpoints `x ≠ y`, the segment parameterization `t ↦ W.combo x y t` is
injective on `unitInterval`. -/
theorem injective_combo_param {x y : X} (hxy : x ≠ y) : Injective (W.combo x y) := by
  intro t₁ t₂ ht
  have h : (t₁ : ℝ) * dist x y = (t₂ : ℝ) * dist x y := by
    rw [← W.dist_right_combo_eq x y t₁, ← W.dist_right_combo_eq x y t₂, ht]
  exact Subtype.ext (mul_right_cancel₀ (dist_ne_zero.mpr hxy) h)

end MetricSpace
end TakahashiConvexStructure

/-! ### Takahashi Averaged Operator -/

section AveragedPseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The Takahashi averaged operator `x ↦ W.combo x (T x) t` at weight `t : unitInterval`. -/
def takahashiAvg (W : TakahashiConvexStructure X) (T : X → X) (t : unitInterval) (x : X) : X :=
  W.combo x (T x) t

/-- Definitional unfolding of `takahashiAvg`. -/
theorem takahashiAvg_def (W : TakahashiConvexStructure X) (T : X → X) (t : unitInterval) :
    takahashiAvg W T t = fun x ↦ W.combo x (T x) t := rfl

@[simp, grind =] theorem takahashiAvg_apply (W : TakahashiConvexStructure X) (T : X → X)
    (t : unitInterval) (x : X) : takahashiAvg W T t x = W.combo x (T x) t := rfl

/-- Exact displacement `dist x (takahashiAvg W T t x) = (1 - t) * dist x (T x)`. -/
theorem dist_self_takahashiAvg_eq (W : TakahashiConvexStructure X) (T : X → X) (t : unitInterval)
    (x : X) : dist x (takahashiAvg W T t x) = (1 - (t : ℝ)) * dist x (T x) :=
  W.dist_left_combo_eq x (T x) t

/-- Exact distance `dist (T x) (takahashiAvg W T t x) = t * dist x (T x)`. -/
theorem dist_apply_takahashiAvg_eq (W : TakahashiConvexStructure X) (T : X → X) (t : unitInterval)
    (x : X) : dist (T x) (takahashiAvg W T t x) = (t : ℝ) * dist x (T x) :=
  W.dist_right_combo_eq x (T x) t

/-- If `T : X → X` is continuous, then `takahashiAvg W T t` is continuous. -/
theorem continuous_takahashiAvg (W : TakahashiConvexStructure X) {T : X → X} (hT : Continuous T)
    (t : unitInterval) : Continuous (takahashiAvg W T t) :=
  W.continuous_combo.comp (continuous_id.prodMk (hT.prodMk continuous_const))

end AveragedPseudoMetric

section AveragedMetric

variable {X : Type*} [MetricSpace X]

@[simp] theorem takahashiAvg_zero (W : TakahashiConvexStructure X) (T : X → X) :
    takahashiAvg W T 0 = T := funext fun x ↦ W.combo_zero x (T x)

@[simp] theorem takahashiAvg_one (W : TakahashiConvexStructure X) (T : X → X) :
    takahashiAvg W T 1 = id := funext fun x ↦ W.combo_one x (T x)

/-- Every fixed point of `T` is a fixed point of `takahashiAvg W T t` for all `t`. -/
theorem isFixedPt_takahashiAvg_of_isFixedPt (W : TakahashiConvexStructure X) {T : X → X}
    (t : unitInterval) {x : X} (hx : IsFixedPt T x) : IsFixedPt (takahashiAvg W T t) x := by
  change W.combo x (T x) t = x; rw [hx.eq, W.combo_self]

/-- For `(t : ℝ) < 1`, the fixed points of `takahashiAvg W T t` coincide with those of `T`. -/
theorem isFixedPt_takahashiAvg_iff (W : TakahashiConvexStructure X) {T : X → X}
    {t : unitInterval} (ht : (t : ℝ) < 1) {x : X} :
    IsFixedPt (takahashiAvg W T t) x ↔ IsFixedPt T x := by
  refine ⟨fun hx ↦ ?_, isFixedPt_takahashiAvg_of_isFixedPt W t⟩
  have hdist : dist x (takahashiAvg W T t x) = 0 := by rw [hx.eq, dist_self]
  rw [dist_self_takahashiAvg_eq] at hdist
  exact (dist_eq_zero.mp ((mul_eq_zero.mp hdist).resolve_left (sub_ne_zero.mpr (ne_of_gt ht)))).symm

/-- For `(t : ℝ) < 1`, the fixed-point set of `takahashiAvg W T t` equals `fixedPoints T`. -/
theorem fixedPoints_takahashiAvg (W : TakahashiConvexStructure X) (T : X → X)
    {t : unitInterval} (ht : (t : ℝ) < 1) :
    fixedPoints (takahashiAvg W T t) = fixedPoints T :=
  Set.ext fun _ ↦ isFixedPt_takahashiAvg_iff W ht

end AveragedMetric

/-! ### Contraction Bridge, Fixed-Point Theorem, and Geometric Error Bounds -/

namespace TakahashiConvexStructure

section ContractionBridge

variable {X : Type*} [MetricSpace X]

/-- If `W.combo x (T x) t` is `c`-contractive with `0 ≤ c < 1`, then `takahashiAvg W T t` is
`ContractingWith (Real.toNNReal c)`. -/
theorem contractingWith_takahashiAvg (W : TakahashiConvexStructure X) {T : X → X}
    {t : unitInterval} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c < 1)
    (hbound : ∀ x y : X, dist (W.combo x (T x) t) (W.combo y (T y) t) ≤ c * dist x y) :
    ContractingWith (Real.toNNReal c) (takahashiAvg W T t) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  · exact_mod_cast (by rwa [Real.coe_toNNReal c hc₀] : (Real.toNNReal c : ℝ) < 1)
  · rw [Real.coe_toNNReal c hc₀]; exact hbound x y

private theorem isFixedPt_of_takahashiAvg_contraction (W : TakahashiConvexStructure X) {T : X → X}
    {t : unitInterval} {c : ℝ} (hc₁ : c < 1)
    (hbound : ∀ x y : X, dist (W.combo x (T x) t) (W.combo y (T y) t) ≤ c * dist x y)
    {p : X} (hp : IsFixedPt (takahashiAvg W T t) p) : IsFixedPt T p := by
  rcases lt_or_eq_of_le t.property.2 with ht | ht
  · exact (isFixedPt_takahashiAvg_iff W ht).mp hp
  · have ht1 : t = 1 := Subtype.ext ht
    have hle : dist p (T p) ≤ c * dist p (T p) := by
      have h := hbound p (T p); rwa [ht1, W.combo_one, W.combo_one] at h
    exact (dist_eq_zero.mp (le_antisymm (by nlinarith [dist_nonneg (x := p) (y := T p)])
      dist_nonneg)).symm

private theorem eq_iterate_of_succ_eq_combo (W : TakahashiConvexStructure X) {T : X → X}
    {t : unitInterval} {x : ℕ → X} (hx : ∀ n : ℕ, x (n + 1) = W.combo (x n) (T (x n)) t)
    (n : ℕ) : x n = (takahashiAvg W T t)^[n] (x 0) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [hx k, ih, iterate_succ_apply', takahashiAvg_apply]

end ContractionBridge

section CompleteMetricSpace

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
variable (W : TakahashiConvexStructure X) {T : X → X} {t : unitInterval} {c : ℝ}
variable (hc₀ : 0 ≤ c) (hc₁ : c < 1)
variable (hbound : ∀ x y : X, dist (W.combo x (T x) t) (W.combo y (T y) t) ≤ c * dist x y)

/-- Canonical fixed point of `T` when `takahashiAvg W T t` is `c`-contractive (`0 ≤ c < 1`). -/
noncomputable def fixedPoint : X :=
  (W.contractingWith_takahashiAvg hc₀ hc₁ hbound).fixedPoint (takahashiAvg W T t)

/-- Definitional unfolding of `TakahashiConvexStructure.fixedPoint`. -/
theorem fixedPoint_def : W.fixedPoint hc₀ hc₁ hbound =
    (W.contractingWith_takahashiAvg hc₀ hc₁ hbound).fixedPoint (takahashiAvg W T t) := rfl

/-- `TakahashiConvexStructure.fixedPoint` is a fixed point of `T` (including `t = 1`). -/
theorem isFixedPt_fixedPoint : IsFixedPt T (W.fixedPoint hc₀ hc₁ hbound) :=
  isFixedPt_of_takahashiAvg_contraction W hc₁ hbound
    (W.contractingWith_takahashiAvg hc₀ hc₁ hbound).fixedPoint_isFixedPt

/-- Uniqueness of `TakahashiConvexStructure.fixedPoint`: every fixed point of `T` equals it. -/
theorem eq_fixedPoint_of_isFixedPt {q : X} (hq : IsFixedPt T q) :
    q = W.fixedPoint hc₀ hc₁ hbound :=
  (W.contractingWith_takahashiAvg hc₀ hc₁ hbound).fixedPoint_unique
    (isFixedPt_takahashiAvg_of_isFixedPt W t hq)

/-- The fixed-point set of `T` is the singleton `{W.fixedPoint hc₀ hc₁ hbound}`. -/
theorem fixedPoints_eq_singleton : fixedPoints T = {W.fixedPoint hc₀ hc₁ hbound} :=
  Set.ext fun _ ↦ ⟨fun hq ↦ W.eq_fixedPoint_of_isFixedPt hc₀ hc₁ hbound hq,
    fun hq ↦ hq.symm ▸ W.isFixedPt_fixedPoint hc₀ hc₁ hbound⟩

include W hc₀ hc₁ hbound in
/-- Existence and uniqueness of a fixed point of `T` under `c`-contractive `takahashiAvg W T t`. -/
theorem existsUnique_fixedPt : ∃! p : X, IsFixedPt T p :=
  ⟨W.fixedPoint hc₀ hc₁ hbound, W.isFixedPt_fixedPoint hc₀ hc₁ hbound,
    fun _ hq ↦ W.eq_fixedPoint_of_isFixedPt hc₀ hc₁ hbound hq⟩

/-- For any `x₀ : X`, `(takahashiAvg W T t)^[n] x₀` converges to `W.fixedPoint`. -/
theorem tendsto_iterate_takahashiAvg (x₀ : X) :
    Tendsto (fun n : ℕ ↦ (takahashiAvg W T t)^[n] x₀) atTop
      (𝓝 (W.fixedPoint hc₀ hc₁ hbound)) :=
  (W.contractingWith_takahashiAvg hc₀ hc₁ hbound).tendsto_iterate_fixedPoint x₀

/-- Any sequence satisfying `x (n + 1) = W.combo (x n) (T (x n)) t` converges to `W.fixedPoint`. -/
theorem tendsto_of_succ_eq_combo {x : ℕ → X}
    (hx : ∀ n : ℕ, x (n + 1) = W.combo (x n) (T (x n)) t) :
    Tendsto x atTop (𝓝 (W.fixedPoint hc₀ hc₁ hbound)) := by
  rw [show x = fun n : ℕ ↦ (takahashiAvg W T t)^[n] (x 0) from
    funext (eq_iterate_of_succ_eq_combo W hx)]
  exact W.tendsto_iterate_takahashiAvg hc₀ hc₁ hbound (x 0)

/-- Unified `(n, i)`-step geometric error bound via `ContractingWith` (`Maia`). -/
theorem dist_iterate_add_sub_one_takahashiAvg_le (x₀ : X) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    dist ((takahashiAvg W T t)^[n + i - 1] x₀) (W.fixedPoint hc₀ hc₁ hbound) ≤
      c ^ i / (1 - c) * dist ((takahashiAvg W T t)^[n] x₀) ((takahashiAvg W T t)^[n - 1] x₀) := by
  simpa only [Real.coe_toNNReal c hc₀, fixedPoint_def] using
    (W.contractingWith_takahashiAvg hc₀ hc₁ hbound).dist_iterate_add_sub_one_fixedPoint_le x₀ hn i

/-- Unified `(n, i)`-step error bound for recursive `x (k + 1) = W.combo (x k) (T (x k)) t`. -/
theorem dist_sub_one_le_of_succ_eq_combo {x : ℕ → X}
    (hx : ∀ k : ℕ, x (k + 1) = W.combo (x k) (T (x k)) t) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    dist (x (n + i - 1)) (W.fixedPoint hc₀ hc₁ hbound) ≤
      c ^ i / (1 - c) * dist (x n) (x (n - 1)) := by
  simpa only [← eq_iterate_of_succ_eq_combo W hx] using
    W.dist_iterate_add_sub_one_takahashiAvg_le hc₀ hc₁ hbound (x 0) hn i

/-- A priori error bound `dist (T_t^[i] x₀) p ≤ (c ^ i / (1 - c)) * dist x₀ (T_t x₀)`. -/
theorem apriori_dist_iterate_takahashiAvg_le (x₀ : X) (i : ℕ) :
    dist ((takahashiAvg W T t)^[i] x₀) (W.fixedPoint hc₀ hc₁ hbound) ≤
      c ^ i / (1 - c) * dist x₀ (takahashiAvg W T t x₀) := by
  have h := W.dist_iterate_add_sub_one_takahashiAvg_le hc₀ hc₁ hbound x₀ (le_refl 1) i
  rw [Nat.add_sub_cancel_left, Nat.sub_self, iterate_zero_apply, iterate_one, dist_comm _ x₀] at h
  exact h

/-- A priori error bound `dist (T_t^[i] x₀) p ≤ (c ^ i / (1 - c)) * ((1 - t) * dist x₀ (T x₀))`. -/
theorem apriori_dist_iterate_takahashiAvg_le_mul (x₀ : X) (i : ℕ) :
    dist ((takahashiAvg W T t)^[i] x₀) (W.fixedPoint hc₀ hc₁ hbound) ≤
      c ^ i / (1 - c) * ((1 - (t : ℝ)) * dist x₀ (T x₀)) := by
  simpa only [dist_self_takahashiAvg_eq] using
    W.apriori_dist_iterate_takahashiAvg_le hc₀ hc₁ hbound x₀ i

/-- A posteriori error bound (`n ≥ 1`):
`dist (T_t^[n] x₀) p ≤ (c / (1 - c)) * dist (T_t^[n] x₀) (T_t^[n - 1] x₀)`. -/
theorem aposteriori_dist_iterate_takahashiAvg_le (x₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    dist ((takahashiAvg W T t)^[n] x₀) (W.fixedPoint hc₀ hc₁ hbound) ≤
      c / (1 - c) * dist ((takahashiAvg W T t)^[n] x₀) ((takahashiAvg W T t)^[n - 1] x₀) := by
  simpa only [Nat.add_sub_cancel, pow_one] using
    W.dist_iterate_add_sub_one_takahashiAvg_le hc₀ hc₁ hbound x₀ hn 1

end CompleteMetricSpace

/-! ### Canonical Normed Space and Convex Subset Constructions -/

section NormedSpace

/-- Canonical affine Takahashi convex structure on any real seminormed (in particular normed)
vector space: `W(x, y; t) = t • x + (1 - t) • y`. -/
def ofNormedSpace (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    TakahashiConvexStructure E where
  combo x y t := (t : ℝ) • x + (1 - (t : ℝ)) • y
  continuous_combo := by fun_prop
  dist_combo_le u x y t := by
    have hdiff : u - ((t : ℝ) • x + (1 - (t : ℝ)) • y) =
        (t : ℝ) • (u - x) + (1 - (t : ℝ)) • (u - y) := by
      have hu : u = ((t : ℝ) + (1 - (t : ℝ))) • u := by rw [add_sub_cancel, one_smul]
      nth_rw 1 [hu]; rw [add_smul, smul_sub, smul_sub]; abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hdiff]
    calc ‖(t : ℝ) • (u - x) + (1 - (t : ℝ)) • (u - y)‖
        ≤ ‖(t : ℝ) • (u - x)‖ + ‖(1 - (t : ℝ)) • (u - y)‖ := norm_add_le _ _
      _ = (t : ℝ) * ‖u - x‖ + (1 - (t : ℝ)) * ‖u - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg t.property.1,
          Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)]

@[simp, grind =] theorem ofNormedSpace_combo (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) (t : unitInterval) :
    (ofNormedSpace E).combo x y t = (t : ℝ) • x + (1 - (t : ℝ)) • y := rfl

/-- Canonical affine Takahashi convex structure on any convex subset `C` of a real seminormed
vector space. -/
def ofConvex {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) : TakahashiConvexStructure C where
  combo x y t :=
    ⟨(t : ℝ) • (x : E) + (1 - (t : ℝ)) • (y : E),
      hC x.property y.property t.property.1 (sub_nonneg.mpr t.property.2) (add_sub_cancel
          (t : ℝ) 1)⟩
  continuous_combo := by fun_prop
  dist_combo_le u x y t := (ofNormedSpace E).dist_combo_le (u : E) (x : E) (y : E) t

@[simp, grind =] theorem ofConvex_combo {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) (x y : C) (t : unitInterval) :
    ((ofConvex hC).combo x y t : E) = (t : ℝ) • (x : E) + (1 - (t : ℝ)) • (y : E) := rfl

end NormedSpace

end TakahashiConvexStructure

/-! ### Positive and Negative Nontrivial Witnesses -/

section Witnesses

/-- Positive nontrivial witness: the real line `ℝ` admits a Takahashi convex structure. -/
theorem nonempty_takahashiConvexStructure_real : Nonempty (TakahashiConvexStructure ℝ) :=
  ⟨TakahashiConvexStructure.ofNormedSpace ℝ⟩

/-- No nontrivial finite metric space admits a Takahashi convex structure, because `W.combo x y`
injectively embeds the infinite interval `unitInterval` into `X` whenever `x ≠ y`. -/
theorem isEmpty_takahashiConvexStructure_of_finite {X : Type*} [MetricSpace X] [Finite X]
    [Nontrivial X] : IsEmpty (TakahashiConvexStructure X) := by
  refine ⟨fun W ↦ ?_⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hinj : Injective fun n : ℕ ↦ W.combo x y ⟨1 / ((n : ℝ) + 1),
      ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩ := by
    intro m n hmn
    have hval : (1 : ℝ) / ((m : ℝ) + 1) = 1 / ((n : ℝ) + 1) :=
      congrArg Subtype.val (W.injective_combo_param hxy hmn)
    have hcross := (div_eq_div_iff (by positivity : (m : ℝ) + 1 ≠ 0)
      (by positivity : (n : ℝ) + 1 ≠ 0)).mp hval
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  exact not_finite_iff_infinite.mpr (Infinite.of_injective _ hinj) ‹Finite X›

/-- Negative nontrivial witness: `Bool` admits no `TakahashiConvexStructure` under *any* metric
`m : MetricSpace Bool`. -/
theorem isEmpty_takahashiConvexStructure_bool (m : MetricSpace Bool) :
    IsEmpty (@TakahashiConvexStructure Bool m.toPseudoMetricSpace) :=
  @isEmpty_takahashiConvexStructure_of_finite Bool m _ _

/-- Explicit discrete metric witness on `Bool` with `dist true false = 1` admitting no
Takahashi convex structure. -/
theorem exists_metricSpace_bool_dist_one_and_isEmpty :
    ∃ m : MetricSpace Bool, m.dist true false = 1 ∧
      IsEmpty (@TakahashiConvexStructure Bool m.toPseudoMetricSpace) := by
  have hinj : Injective (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    fun a b hab ↦ by cases a <;> cases b <;> simp_all
  let m : MetricSpace Bool := MetricSpace.induced (fun b : Bool ↦ if b then (1 : ℝ) else 0)
    hinj inferInstance
  exact ⟨m, by change dist (1 : ℝ) (0 : ℝ) = 1; simp, isEmpty_takahashiConvexStructure_bool m⟩

/-- Negative nontrivial witness on a canonical Mathlib metric space: `ℤ` admits no
`TakahashiConvexStructure`, since `dist (0 : ℤ) z = 1/2` has no integer solution. -/
theorem isEmpty_takahashiConvexStructure_int : IsEmpty (TakahashiConvexStructure ℤ) := by
  refine ⟨fun W ↦ ?_⟩
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hmid := W.dist_left_combo_eq 0 1 half
  have h01 : dist (0 : ℤ) 1 = 1 := by simp [Int.dist_eq]
  rw [h01, Int.dist_eq] at hmid; dsimp [half] at hmid
  set n : ℤ := W.combo 0 1 half
  have habs : |(n : ℝ)| = 1 / 2 := by
    simpa [abs_neg] using (by linarith : |(0 : ℝ) - (n : ℝ)| = 1 / 2)
  rcases eq_or_eq_neg_of_abs_eq habs with h | h
  · have : (2 * n : ℤ) = 1 := (by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)); omega
  · have : (2 * n : ℤ) = -1 := (by exact_mod_cast (by linarith : (2 : ℝ) * n = -1)); omega

end Witnesses

/-! ### Non-Normable Complete Takahashi Convex Metric Space: `MetricTripod` -/

/-- A 3-ray metric tripod (`ℝ`-tree with three half-lines glued at `origin`), serving as a
complete, nontrivial, geodesic Takahashi convex metric space that admits no injective
convex-combination-preserving map into any real vector space. -/
inductive MetricTripod : Type
  /-- The central branch point (origin) where all three rays meet. -/
  | origin
  /-- The point at positive radial distance `r` along ray `arm : Fin 3`. -/
  | ray (arm : Fin 3) (r : ℝ) (hr : 0 < r)

namespace MetricTripod

/-- Radial distance from `origin`. -/
def radius : MetricTripod → ℝ
  | origin => 0
  | ray _ r _ => r

@[simp, grind =] theorem radius_origin : radius origin = 0 := rfl

@[simp, grind =] theorem radius_ray (arm : Fin 3) (r : ℝ) (hr : 0 < r) :
    radius (ray arm r hr) = r := rfl

/-- The radius of any point on `MetricTripod` is nonnegative. -/
theorem radius_nonneg : ∀ x : MetricTripod, 0 ≤ x.radius
  | origin => le_rfl
  | ray _ _ hr => hr.le

@[simp, grind =] theorem radius_eq_zero_iff : ∀ x : MetricTripod, x.radius = 0 ↔ x = origin
  | origin => by simp
  | ray _ r hr => by simp [hr.ne']

/-- Construct the point at nonnegative radius `r` along `arm`, collapsing `r ≤ 0` to `origin`. -/
noncomputable def mkRay (arm : Fin 3) (r : ℝ) : MetricTripod :=
  if hr : 0 < r then ray arm r hr else origin

@[simp, grind =] theorem mkRay_of_pos (arm : Fin 3) {r : ℝ} (hr : 0 < r) :
    mkRay arm r = ray arm r hr := by simp [mkRay, hr]

@[simp, grind =] theorem mkRay_of_nonpos (arm : Fin 3) {r : ℝ} (hr : r ≤ 0) :
    mkRay arm r = origin := by simp [mkRay, not_lt.mpr hr]

@[grind =] theorem mkRay_zero (arm : Fin 3) : mkRay arm 0 = origin :=
  mkRay_of_nonpos arm le_rfl

/-- For `0 ≤ r`, `(mkRay arm r).radius = r`. -/
theorem radius_mkRay (arm : Fin 3) {r : ℝ} (hr : 0 ≤ r) : (mkRay arm r).radius = r := by
  by_cases hpos : 0 < r <;> [simp [hpos]; simp [le_antisymm (not_lt.mp hpos) hr]]

/-- Canonical coordinate embedding of `MetricTripod` into `Fin 3 → ℝ`, sending `origin` to `0`
and `ray arm r _` to `r` in slot `arm` and `0` elsewhere. -/
def toVec : MetricTripod → Fin 3 → ℝ
  | origin, _ => 0
  | ray arm r _, i => if i = arm then r else 0

@[simp, grind =] theorem toVec_origin (i : Fin 3) : toVec origin i = 0 := rfl

@[simp, grind =] theorem toVec_ray (arm : Fin 3) (r : ℝ) (hr : 0 < r) (i : Fin 3) :
    toVec (ray arm r hr) i = if i = arm then r else 0 := rfl

private theorem toVec_nonneg (x : MetricTripod) (i : Fin 3) : 0 ≤ toVec x i := by
  cases x with | origin => exact le_rfl | ray a r hr => dsimp [toVec]; split_ifs <;> linarith

private theorem toVec_mul_eq_zero (x : MetricTripod) {i j : Fin 3} (hij : i ≠ j) :
    toVec x i * toVec x j = 0 := by
  cases x with
  | origin => simp
  | ray a r _ =>
    dsimp [toVec]; split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hij
    all_goals simp

private theorem toVec_mkRay (arm : Fin 3) {r : ℝ} (hr : 0 ≤ r) (i : Fin 3) :
    toVec (mkRay arm r) i = if i = arm then r else 0 := by
  by_cases hpos : 0 < r
  · simp [mkRay_of_pos arm hpos]
  · have h0 : r = 0 := le_antisymm (not_lt.mp hpos) hr; subst h0; simp

/-- Explicit tree distance on `MetricTripod`: `|r - s|` on the same ray and `r + s` across
distinct rays. -/
def tripodDist : MetricTripod → MetricTripod → ℝ
  | origin, origin => 0
  | origin, ray _ s _ => s
  | ray _ r _, origin => r
  | ray a r _, ray b s _ => if a = b then |r - s| else r + s

/-- The tree distance equals the `ℓ¹` sum of coordinate differences under `toVec`. -/
theorem tripodDist_eq_sum_toVec (x y : MetricTripod) :
    tripodDist x y = ∑ i : Fin 3, |toVec x i - toVec y i| := by
  cases x with
  | origin => cases y with
    | origin => simp [tripodDist]
    | ray b s hs => rw [tripodDist, Fin.sum_univ_three]; fin_cases b <;> simp [abs_of_pos hs]
  | ray a r hr => cases y with
    | origin => rw [tripodDist, Fin.sum_univ_three]; fin_cases a <;> simp [abs_of_pos hr]
    | ray b s hs =>
      rw [tripodDist, Fin.sum_univ_three]
      fin_cases a <;> fin_cases b <;> simp [abs_of_pos hr, abs_of_pos hs] <;> ring

/-- Canonical tree metric space instance on `MetricTripod`. -/
instance : MetricSpace MetricTripod where
  dist := tripodDist
  dist_self x := by cases x <;> simp [tripodDist]
  dist_comm x y := by
    rw [tripodDist_eq_sum_toVec, tripodDist_eq_sum_toVec]
    exact Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  dist_triangle x y z := by
    calc tripodDist x z = ∑ i : Fin 3, |toVec x i - toVec z i| := tripodDist_eq_sum_toVec x z
      _ ≤ ∑ i : Fin 3, (|toVec x i - toVec y i| + |toVec y i - toVec z i|) :=
        Finset.sum_le_sum fun i _ ↦ abs_sub_le (toVec x i) (toVec y i) (toVec z i)
      _ = tripodDist x y + tripodDist y z := by
        rw [Finset.sum_add_distrib, ← tripodDist_eq_sum_toVec, ← tripodDist_eq_sum_toVec]
  eq_of_dist_eq_zero {x y} h := by
    cases x with
    | origin => cases y with | origin => rfl | ray _ s hs => exact absurd h hs.ne'
    | ray a r hr => cases y with
      | origin => exact absurd h hr.ne'
      | ray b s hs =>
        dsimp [tripodDist] at h; split_ifs at h with hab
        · subst hab; have hrs := sub_eq_zero.mp (abs_eq_zero.mp h); subst hrs; rfl
        · linarith

/-- Default inhabitant of `MetricTripod` is `origin`. -/
instance : Inhabited MetricTripod := ⟨.origin⟩

/-- `MetricTripod` is nontrivial (`origin ≠ ray 0 1 zero_lt_one`). -/
instance : Nontrivial MetricTripod := ⟨origin, ray 0 1 zero_lt_one, by intro h; cases h⟩

@[simp, grind =] theorem tripodDist_eq_dist (x y : MetricTripod) : tripodDist x y = dist x y := rfl

@[simp, grind =] theorem dist_origin_ray (arm : Fin 3) (r : ℝ) (hr : 0 < r) :
    dist origin (ray arm r hr) = r := rfl

@[simp, grind =] theorem dist_ray_origin (arm : Fin 3) (r : ℝ) (hr : 0 < r) :
    dist (ray arm r hr) origin = r := rfl

@[simp, grind =] theorem dist_origin_eq_radius (x : MetricTripod) :
    dist origin x = x.radius := by cases x <;> rfl

@[simp, grind =] theorem dist_ray_ray_same (arm : Fin 3) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    dist (ray arm r hr) (ray arm s hs) = |r - s| := by
  change (if arm = arm then |r - s| else r + s) = |r - s|; simp

@[simp, grind =] theorem dist_ray_ray_ne {a b : Fin 3} (hab : a ≠ b) (r s : ℝ) (hr : 0 < r)
    (hs : 0 < s) : dist (ray a r hr) (ray b s hs) = r + s := by
  change (if a = b then |r - s| else r + s) = r + s; simp [hab]

private theorem lipschitzWith_toVec : LipschitzWith 1 toVec := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  exact fun i ↦ by
    rw [Real.dist_eq, ← tripodDist_eq_dist, tripodDist_eq_sum_toVec]
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (toVec x j - toVec y j)) (Finset.mem_univ i)

private theorem antilipschitzWith_toVec : AntilipschitzWith 3 toVec := by
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  rw [NNReal.coe_ofNat, ← tripodDist_eq_dist, tripodDist_eq_sum_toVec]
  calc ∑ i : Fin 3, |toVec x i - toVec y i|
      ≤ ∑ _i : Fin 3, dist (toVec x) (toVec y) := Finset.sum_le_sum fun i _ ↦ by
        simpa [Real.dist_eq] using dist_le_pi_dist (toVec x) (toVec y) i
    _ = 3 * dist (toVec x) (toVec y) := by simp

private theorem isEmbedding_toVec : Topology.IsEmbedding toVec :=
  antilipschitzWith_toVec.isEmbedding lipschitzWith_toVec.continuous

/-- `MetricTripod` is a complete metric space. -/
instance : CompleteSpace MetricTripod := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (lipschitzWith_toVec.uniformContinuous.comp_cauchySeq hu)
  have hvc : ∀ i, Tendsto (fun n ↦ toVec (u n) i) atTop (𝓝 (v i)) :=
    fun i ↦ (continuous_apply i).continuousAt.tendsto.comp hv
  have hnn : ∀ i, 0 ≤ v i := fun i ↦ ge_of_tendsto' (hvc i) fun n ↦ toVec_nonneg (u n) i
  have hmul : ∀ i j, i ≠ j → v i * v j = 0 := fun i j hij ↦ by
    have hprod := (hvc i).mul (hvc j)
    rw [show (fun n ↦ toVec (u n) i * toVec (u n) j) = fun _ ↦ (0 : ℝ) from
      funext fun n ↦ toVec_mul_eq_zero (u n) hij] at hprod
    exact tendsto_nhds_unique hprod tendsto_const_nhds
  obtain ⟨p, hp⟩ : ∃ p : MetricTripod, toVec p = v := by
    by_cases hall : ∀ i, v i = 0
    · exact ⟨origin, funext fun i ↦ (hall i).symm⟩
    · push Not at hall; obtain ⟨a, ha⟩ := hall
      refine ⟨ray a (v a) (lt_of_le_of_ne (hnn a) (Ne.symm ha)), funext fun i ↦ ?_⟩
      dsimp [toVec]; split_ifs with hia
      · subst hia; rfl
      · exact ((mul_eq_zero.mp (hmul i a hia)).resolve_right ha).symm
  exact ⟨p, isEmbedding_toVec.tendsto_nhds_iff.mpr (by simpa only [hp] using hv)⟩

/-- Geodesic convex combination along the unique path in `MetricTripod` from `y` (`t = 0`) to
`x` (`t = 1`). -/
noncomputable def geodesicCombo (x y : MetricTripod) (t : unitInterval) : MetricTripod :=
  match x, y with
  | origin, origin => origin
  | origin, ray b s _ => mkRay b ((1 - (t : ℝ)) * s)
  | ray a r _, origin => mkRay a ((t : ℝ) * r)
  | ray a r _, ray b s _ =>
    if a = b then mkRay a ((t : ℝ) * r + (1 - (t : ℝ)) * s)
    else let p : ℝ := (t : ℝ) * r - (1 - (t : ℝ)) * s; if 0 ≤ p then mkRay a p else mkRay b (-p)

private theorem signed_ray (a : Fin 3) (r : ℝ) (hr : 0 < r) (i : Fin 3) :
    2 * toVec (ray a r hr) i - (ray a r hr).radius = if i = a then r else -r := by
  simp only [toVec_ray, radius_ray]; split_ifs <;> ring

private theorem toVec_mkRay_diff_eq {a b i : Fin 3} (hab : a ≠ b) {r s u v : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ u * r - v * s) :
    toVec (mkRay a (u * r - v * s)) i =
      max 0 (u * (if i = a then r else -r) + v * (if i = b then s else -s)) := by
  rw [toVec_mkRay a hp]
  by_cases hia : i = a
  · subst hia; simp only [hab, ↓reduceIte]
    rw [show u * r + v * -s = u * r - v * s by ring, max_eq_right hp]
  · by_cases hib : i = b
    · subst hib; simp only [hia, ↓reduceIte]; rw [max_eq_left (by linarith)]
    · simp only [hia, hib, ↓reduceIte]; rw [max_eq_left (by nlinarith)]

private theorem toVec_geodesicCombo (x y : MetricTripod) (t : unitInterval) (i : Fin 3) :
    toVec (geodesicCombo x y t) i =
      max 0 ((t : ℝ) * (2 * toVec x i - x.radius) +
        (1 - (t : ℝ)) * (2 * toVec y i - y.radius)) := by
  have ht₀ : 0 ≤ (t : ℝ) := t.property.1; have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have hmk : ∀ (a : Fin 3) (r : ℝ), 0 ≤ r → toVec (mkRay a r) i = max 0 (if i = a then r else -r) :=
    fun a r hr ↦ by rw [toVec_mkRay a hr]; split_ifs <;>
      [exact (max_eq_right hr).symm; exact (max_eq_left (by linarith)).symm]
  cases x with
  | origin => cases y with
    | origin => simp [geodesicCombo]
    | ray b s hs =>
      rw [geodesicCombo, toVec_origin, radius_origin, signed_ray, hmk b _ (mul_nonneg h1t hs.le)]
      congr 1; split_ifs <;> ring
  | ray a r hr => cases y with
    | origin =>
      rw [geodesicCombo, signed_ray, toVec_origin, radius_origin, hmk a _ (mul_nonneg ht₀ hr.le)]
      congr 1; split_ifs <;> ring
    | ray b s hs =>
      rw [signed_ray, signed_ray]
      by_cases hab : a = b
      · subst hab; rw [show geodesicCombo (ray a r hr) (ray a s hs) t =
          mkRay a ((t : ℝ) * r + (1 - (t : ℝ)) * s) by simp [geodesicCombo], hmk a _ (by nlinarith)]
        congr 1; split_ifs <;> ring
      · by_cases hp : 0 ≤ (t : ℝ) * r - (1 - (t : ℝ)) * s
        · rw [show geodesicCombo (ray a r hr) (ray b s hs) t =
            mkRay a ((t : ℝ) * r - (1 - (t : ℝ)) * s) by
              simp only [geodesicCombo, hab, ↓reduceIte, hp]]
          exact toVec_mkRay_diff_eq hab hr hs ht₀ h1t hp
        · have hq : 0 ≤ (1 - (t : ℝ)) * s - (t : ℝ) * r := by linarith
          rw [show geodesicCombo (ray a r hr) (ray b s hs) t =
            mkRay b ((1 - (t : ℝ)) * s - (t : ℝ) * r) by
              simp only [geodesicCombo, hab, ↓reduceIte, hp]; ring_nf]
          simpa only [add_comm] using toVec_mkRay_diff_eq (Ne.symm hab) hs hr h1t ht₀ hq

private theorem geodesicCombo_symm (x y : MetricTripod) (t : unitInterval) :
    geodesicCombo x y t = geodesicCombo y x (σ t) := by
  apply isEmbedding_toVec.injective; ext i; rw [toVec_geodesicCombo, toVec_geodesicCombo]
  change max 0 _ = max 0 ((1 - (t : ℝ)) * _ + (1 - (1 - (t : ℝ))) * _); congr 1; ring

/-- Continuity of `MetricTripod.geodesicCombo` on `MetricTripod × MetricTripod × unitInterval`. -/
theorem continuous_geodesicCombo :
    Continuous fun p : MetricTripod × MetricTripod × unitInterval ↦
      geodesicCombo p.1 p.2.1 p.2.2 := by
  rw [isEmbedding_toVec.continuous_iff]; refine continuous_pi fun i ↦ ?_
  change Continuous fun p : MetricTripod × MetricTripod × unitInterval ↦
    toVec (geodesicCombo p.1 p.2.1 p.2.2) i
  rw [show (fun p : MetricTripod × MetricTripod × unitInterval ↦
      toVec (geodesicCombo p.1 p.2.1 p.2.2) i) =
      fun p ↦ max 0 ((p.2.2 : ℝ) * (2 * toVec p.1 i - dist origin p.1) +
        (1 - (p.2.2 : ℝ)) * (2 * toVec p.2.1 i - dist origin p.2.1)) from
    funext fun p ↦ by
      simpa only [dist_origin_eq_radius] using toVec_geodesicCombo p.1 p.2.1 p.2.2 i]
  have hvec : Continuous fun x : MetricTripod ↦ toVec x i :=
    (continuous_apply i).comp lipschitzWith_toVec.continuous
  fun_prop

private theorem dist_mkRay_eq (u : MetricTripod) (a : Fin 3) {v : ℝ} (hv : 0 ≤ v) :
    dist u (mkRay a v) = match u with
      | origin => v | ray c q _ => if c = a then |q - v| else q + v := by
  by_cases hpos : 0 < v
  · cases u with
    | origin => simp [mkRay_of_pos a hpos]
    | ray c q hq => rw [mkRay_of_pos a hpos]; by_cases hca : c = a <;> simp [hca]
  · have h0 : v = 0 := le_antisymm (not_lt.mp hpos) hv
    subst h0; cases u with | origin => simp | ray c q hq => simp [abs_of_pos hq]

private theorem dist_mkRay_same_arm_le (u : MetricTripod) (a : Fin 3) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (t : unitInterval) :
    dist u (mkRay a ((t : ℝ) * r + (1 - (t : ℝ)) * s)) ≤
      (t : ℝ) * dist u (mkRay a r) + (1 - (t : ℝ)) * dist u (mkRay a s) := by
  have ht₀ : 0 ≤ (t : ℝ) := t.property.1; have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  rw [dist_mkRay_eq u a (by nlinarith), dist_mkRay_eq u a hr, dist_mkRay_eq u a hs]
  cases u with
  | origin => exact le_rfl
  | ray c q hq =>
    by_cases hca : c = a
    · simp only [hca, ↓reduceIte]
      rw [show q - ((t : ℝ) * r + (1 - (t : ℝ)) * s) =
          (t : ℝ) * (q - r) + (1 - (t : ℝ)) * (q - s) by ring]
      calc |(t : ℝ) * (q - r) + (1 - (t : ℝ)) * (q - s)|
          ≤ |(t : ℝ) * (q - r)| + |(1 - (t : ℝ)) * (q - s)| := abs_add_le _ _
        _ = (t : ℝ) * |q - r| + (1 - (t : ℝ)) * |q - s| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ht₀, abs_of_nonneg h1t]
    · simp only [hca, ↓reduceIte]; linarith

private theorem dist_mkRay_diff_arm_le (u : MetricTripod) {a b : Fin 3} (hab : a ≠ b)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : unitInterval)
    (hp : 0 ≤ (t : ℝ) * r - (1 - (t : ℝ)) * s) :
    dist u (mkRay a ((t : ℝ) * r - (1 - (t : ℝ)) * s)) ≤
      (t : ℝ) * dist u (ray a r hr) + (1 - (t : ℝ)) * dist u (ray b s hs) := by
  have ht₀ : 0 ≤ (t : ℝ) := t.property.1; have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  rw [dist_mkRay_eq u a hp]
  cases u with
  | origin => simp only [dist_origin_ray]; nlinarith
  | ray c q hq =>
    by_cases hca : c = a
    · subst hca; simp only [↓reduceIte, dist_ray_ray_same, dist_ray_ray_ne hab]
      exact abs_le.mpr ⟨by nlinarith [neg_abs_le (q - r)], by nlinarith [le_abs_self (q - r)]⟩
    · by_cases hcb : c = b
      · subst hcb; simp only [hca, ↓reduceIte, dist_ray_ray_ne hca, dist_ray_ray_same]
        nlinarith [le_abs_self (q - s)]
      · simp only [hca, ↓reduceIte, dist_ray_ray_ne hca, dist_ray_ray_ne hcb]; nlinarith

/-- Takahashi convexity inequality for `MetricTripod.geodesicCombo`. -/
theorem dist_geodesicCombo_le (u x y : MetricTripod) (t : unitInterval) :
    dist u (geodesicCombo x y t) ≤ (t : ℝ) * dist u x + (1 - (t : ℝ)) * dist u y := by
  cases x with
  | origin => cases y with
    | origin => simp only [geodesicCombo]; linarith
    | ray b s hs =>
      simpa only [geodesicCombo, mul_zero, zero_add, mkRay_zero, mkRay_of_pos b hs] using
        dist_mkRay_same_arm_le u b le_rfl hs.le t
  | ray a r hr => cases y with
    | origin =>
      simpa only [geodesicCombo, mul_zero, add_zero, mkRay_zero, mkRay_of_pos a hr] using
        dist_mkRay_same_arm_le u a hr.le le_rfl t
    | ray b s hs =>
      by_cases hab : a = b
      · subst hab; simpa only [geodesicCombo, ↓reduceIte, mkRay_of_pos a hr, mkRay_of_pos a hs]
          using dist_mkRay_same_arm_le u a hr.le hs.le t
      · by_cases hp : 0 ≤ (t : ℝ) * r - (1 - (t : ℝ)) * s
        · rw [show geodesicCombo (ray a r hr) (ray b s hs) t =
            mkRay a ((t : ℝ) * r - (1 - (t : ℝ)) * s) by
              simp only [geodesicCombo, hab, ↓reduceIte, hp]]
          exact dist_mkRay_diff_arm_le u hab hr hs t hp
        · rw [geodesicCombo_symm (ray a r hr) (ray b s hs) t]
          have hst : (σ t : ℝ) = 1 - (t : ℝ) := rfl
          have hq : 0 ≤ (σ t : ℝ) * s - (1 - (σ t : ℝ)) * r := by rw [hst]; linarith
          rw [show geodesicCombo (ray b s hs) (ray a r hr) (σ t) =
            mkRay b ((σ t : ℝ) * s - (1 - (σ t : ℝ)) * r) by
              simp only [geodesicCombo, Ne.symm hab, ↓reduceIte, hq]]
          have h := dist_mkRay_diff_arm_le u (Ne.symm hab) hs hr (σ t) hq
          have hrhs : (σ t : ℝ) * dist u (ray b s hs) + (1 - (σ t : ℝ)) * dist u (ray a r hr) =
              (t : ℝ) * dist u (ray a r hr) + (1 - (t : ℝ)) * dist u (ray b s hs) := by
            rw [hst]; ring
          linarith

/-- Canonical geodesic Takahashi convex structure on `MetricTripod`. -/
noncomputable def takahashiConvexStructure : TakahashiConvexStructure MetricTripod where
  combo := geodesicCombo; continuous_combo := continuous_geodesicCombo
  dist_combo_le := dist_geodesicCombo_le

@[simp, grind =] theorem takahashiConvexStructure_combo (x y : MetricTripod) (t : unitInterval) :
    takahashiConvexStructure.combo x y t = geodesicCombo x y t := rfl

/-- For *any* Takahashi convex structure `W` on `MetricTripod`, the midpoint of two points at
equal positive radius `r` on distinct arms `a ≠ b` is uniquely `origin`. -/
theorem combo_ray_ray_half_of_ne (W : TakahashiConvexStructure MetricTripod)
    {a b : Fin 3} (hab : a ≠ b) {r : ℝ} (hr : 0 < r) :
    W.combo (ray a r hr) (ray b r hr) ⟨1 / 2, by constructor <;> norm_num⟩ = origin := by
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  set z : MetricTripod := W.combo (ray a r hr) (ray b r hr) half
  have hL : dist (ray a r hr) z = r := by
    have h := W.dist_left_combo_eq (ray a r hr) (ray b r hr) half
    rw [dist_ray_ray_ne hab] at h; dsimp [half] at h; linarith
  have hR : dist (ray b r hr) z = r := by
    have h := W.dist_right_combo_eq (ray a r hr) (ray b r hr) half
    rw [dist_ray_ray_ne hab] at h; dsimp [half] at h; linarith
  cases hz : z with
  | origin => rfl
  | ray c q hq =>
    by_cases hca : a = c
    · subst hca; rw [hz, dist_ray_ray_ne hab.symm] at hR; linarith
    · rw [hz, dist_ray_ray_ne hca] at hL; linarith

/-- Cyclic arm rotation `arm ↦ arm + 1` in `Fin 3`, fixing `origin`. -/
def rotateRay : MetricTripod → MetricTripod
  | origin => origin
  | ray arm r hr => ray (arm + 1) r hr

@[simp, grind =] theorem rotateRay_origin : rotateRay origin = origin := rfl

@[simp, grind =] theorem rotateRay_ray (arm : Fin 3) (r : ℝ) (hr : 0 < r) :
    rotateRay (ray arm r hr) = ray (arm + 1) r hr := rfl

/-- `rotateRay` preserves pairwise distances identically on `MetricTripod`. -/
@[simp] theorem dist_rotateRay (x y : MetricTripod) :
    dist (rotateRay x) (rotateRay y) = dist x y := by
  cases x with
  | origin => cases y <;> rfl
  | ray a r _ => cases y with | origin => rfl | ray b s _ =>
    change (if a + 1 = b + 1 then |r - s| else r + s) = if a = b then |r - s| else r + s; simp

/-- `rotateRay` is an isometry of `MetricTripod`. -/
theorem isometry_rotateRay : Isometry rotateRay := Isometry.of_dist_eq dist_rotateRay

/-- `origin` is a fixed point of `rotateRay`. -/
theorem isFixedPt_rotateRay_origin : IsFixedPt rotateRay origin := rfl

/-- `origin` is the unique fixed point of `rotateRay`. -/
theorem fixedPoints_rotateRay_eq_singleton : fixedPoints rotateRay = {origin} := by
  ext x; cases x with
  | origin => simp [IsFixedPt]
  | ray a r hr =>
    simp only [mem_fixedPoints, IsFixedPt, rotateRay_ray, mem_singleton_iff,
      MetricTripod.ray.injEq, and_true, reduceCtorEq, iff_false]
    fin_cases a <;> decide

/-- `rotateRay` is not a Banach contraction for any contraction constant `c < 1`. -/
theorem not_exists_dist_rotateRay_le :
    ¬ ∃ c : ℝ, c < 1 ∧ ∀ x y : MetricTripod, dist (rotateRay x) (rotateRay y) ≤ c * dist x y := by
  rintro ⟨c, hc1, hle⟩
  have h := hle origin (ray 0 1 zero_lt_one); rw [dist_rotateRay, dist_origin_ray] at h; linarith

/-- `rotateRay` is not `ContractingWith K` for any `K : ℝ≥0`. -/
theorem not_contractingWith_rotateRay (K : ℝ≥0) : ¬ ContractingWith K rotateRay := fun hK ↦
  not_exists_dist_rotateRay_le ⟨(K : ℝ), NNReal.coe_lt_one.mpr hK.1, hK.dist_le_mul⟩

/-- At `t = 1/2`, the Takahashi average of `rotateRay` collapses every point to `origin`. -/
theorem combo_rotateRay_half (W : TakahashiConvexStructure MetricTripod) (x : MetricTripod) :
    W.combo x (rotateRay x) ⟨1 / 2, by constructor <;> norm_num⟩ = origin := by
  cases x with
  | origin => exact W.combo_self origin _
  | ray a r hr => exact combo_ray_ray_half_of_ne W (by fin_cases a <;> decide) hr

/-- At `t = 1/2`, the Takahashi average of `rotateRay` satisfies the `c`-contraction bound for
every `c ≥ 0`. -/
theorem dist_combo_rotateRay_half_le {W : TakahashiConvexStructure MetricTripod} {c : ℝ}
    (hc : 0 ≤ c) (x y : MetricTripod) :
    dist (W.combo x (rotateRay x) ⟨1 / 2, by constructor <;> norm_num⟩)
      (W.combo y (rotateRay y) ⟨1 / 2, by constructor <;> norm_num⟩) ≤ c * dist x y := by
  rw [combo_rotateRay_half W x, combo_rotateRay_half W y, dist_self]
  exact mul_nonneg hc dist_nonneg

/-- Non-embeddability theorem: for *any* real vector space `E` (in particular any real normed
space) and *any* Takahashi convex structure `W` on `MetricTripod`, there is no injective map
`f : MetricTripod → E` preserving convex combinations. -/
theorem not_exists_injective_map_combo (E : Type*) [AddCommGroup E] [Module ℝ E]
    (W : TakahashiConvexStructure MetricTripod) :
    ¬ ∃ f : MetricTripod → E, Injective f ∧
      ∀ (x y : MetricTripod) (t : unitInterval),
        f (W.combo x y t) = (t : ℝ) • f x + (1 - (t : ℝ)) • f y := by
  rintro ⟨f, hinj, hmap⟩
  let e₀ := ray 0 1 zero_lt_one; let e₁ := ray 1 1 zero_lt_one; let e₂ := ray 2 1 zero_lt_one
  let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hsub : (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hmid : ∀ (k : Fin 3), (0 : Fin 3) ≠ k →
      (1 / 2 : ℝ) • f e₀ + (1 / 2 : ℝ) • f (ray k 1 zero_lt_one) = f origin := fun k hk ↦ by
    have h := hmap e₀ (ray k 1 zero_lt_one) half
    rw [combo_ray_ray_half_of_ne W hk zero_lt_one] at h
    simpa only [half, hsub] using h.symm
  have hfeq : f e₁ = f e₂ := by
    simpa [smul_smul] using congrArg ((2 : ℝ) • ·)
      (add_left_cancel ((hmid 1 (by decide)).trans (hmid 2 (by decide)).symm))
  exact absurd (MetricTripod.ray.inj (hinj hfeq)).1 (by decide)

end MetricTripod
end Metric
