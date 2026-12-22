module

public import PaperLib.Topology.MetricSpace.Doubling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import PaperLib.Topology.MetricSpace.SeparatedSet

/-!
# Dyadic Cube Decompositions of Bounded Doubling Metric Spaces

This module formalizes Christ's and Hytönen–Kairema's hierarchical dyadic cube decomposition on
bounded doubling metric spaces. Given a bounded nontrivial Borel subset `E` of a metric space `X`
whose subspace `↥E` is metric doubling, we construct a `Metric.DyadicCubeTree E` consisting of
finite separated center nets at geometrically shrinking scales, a parent map forming a rooted tree,
and Borel cubes partitioning `E` at every level with nested inheritance and uniform inner and outer
ball comparability.

## Main declarations

* `Metric.DyadicCubeTree`: structure packaging a rooted tree of finite center nets, parent links,
  and nested Borel partition cubes on a subset `E` of a metric space with uniform geometric scale
  ratio, inner ball containment, and outer ball containment.
* `Metric.DyadicCubeTree.scale`, `Metric.DyadicCubeTree.scale_def`,
  `Metric.DyadicCubeTree.scale_zero`, `Metric.DyadicCubeTree.scale_pos`,
  `Metric.DyadicCubeTree.scale_succ`, `Metric.DyadicCubeTree.scale_anti`,
  `Metric.DyadicCubeTree.tendsto_scale_zero`: geometric scale sequence $s_n = s_0 \delta^n$.
* `Metric.DyadicCubeTree.rootCenter_mem`, `Metric.DyadicCubeTree.mem_cube_self`,
  `Metric.DyadicCubeTree.cube_nonempty`, `Metric.DyadicCubeTree.cube_ne_empty`: basic center
  membership and nonemptiness of cubes.
* `Metric.DyadicCubeTree.ancestor`, `Metric.DyadicCubeTree.ancestor_self`,
  `Metric.DyadicCubeTree.ancestor_succ`, `Metric.DyadicCubeTree.ancestor_mem`,
  `Metric.DyadicCubeTree.cube_subset_ancestor`, `Metric.DyadicCubeTree.ancestor_trans`: iterated
  parent navigation along the dyadic tree.
* `Metric.DyadicCubeTree.disjoint_or_subset`, `Metric.DyadicCubeTree.existsUnique_mem_cube`,
  `Metric.DyadicCubeTree.measurableSet_cube`, `Metric.DyadicCubeTree.diam_cube_le`,
  `Metric.DyadicCubeTree.isBounded_cube`, `Metric.DyadicCubeTree.inner_ball_dist_compl_ge`:
  tree-combinatorial dichotomy, unique levelwise containment, Borel measurability, diameter and
  boundedness bounds, and inner-ball separation from the complement.
* `Metric.exists_dyadicCubeTree`: existence of a dyadic cube tree on any bounded nontrivial Borel
  subset `E` with doubling subspace `↥E`, with explicit constants `scaleRatio = 1 / 8`,
  `baseScale = 2 * Metric.diam E`, `innerConst = 1 / 3`, and `outerConst = 2`.
* `Metric.exists_dyadicCubeTree_Icc_real`: concrete witness on the compact unit interval
  `[0, 1] ⊆ ℝ`.

## Source correspondence

* — `Metric.DyadicCubeTree`, `Metric.exists_dyadicCubeTree`,
  `Metric.exists_dyadicCubeTree_Icc_real`.
* — `Metric.DyadicCubeTree`, `Metric.DyadicCubeTree.scale`,
  `Metric.DyadicCubeTree.scale_def`, `Metric.DyadicCubeTree.ancestor`.
* — `Metric.DyadicCubeTree.scale_zero`,
  `Metric.DyadicCubeTree.scale_pos`, `Metric.DyadicCubeTree.scale_succ`,
  `Metric.DyadicCubeTree.scale_anti`, `Metric.DyadicCubeTree.tendsto_scale_zero`,
  `Metric.DyadicCubeTree.rootCenter_mem`, `Metric.DyadicCubeTree.mem_cube_self`,
  `Metric.DyadicCubeTree.cube_nonempty`, `Metric.DyadicCubeTree.cube_ne_empty`,
  `Metric.DyadicCubeTree.ancestor_self`, `Metric.DyadicCubeTree.ancestor_succ`,
  `Metric.DyadicCubeTree.ancestor_mem`, `Metric.DyadicCubeTree.cube_subset_ancestor`,
  `Metric.DyadicCubeTree.ancestor_trans`, `Metric.DyadicCubeTree.disjoint_or_subset`,
  `Metric.DyadicCubeTree.existsUnique_mem_cube`, `Metric.DyadicCubeTree.measurableSet_cube`,
  `Metric.DyadicCubeTree.diam_cube_le`, `Metric.DyadicCubeTree.isBounded_cube`,
  `Metric.DyadicCubeTree.inner_ball_dist_compl_ge`.
* — `Metric.exists_dyadicCubeTree`,
  `Metric.exists_dyadicCubeTree_Icc_real`.

## References

* Jared Krandel, Raanan Schul, *Iterating the Big--Pieces operator and larger sets*,
  arXiv:2108.01581 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped MeasureTheory Topology

namespace Metric

section Definition

/-- A hierarchical dyadic cube decomposition on a subset `E` of a metric space `X`. At each level
`n : ℕ`, the finite nonempty set of centers `centers n ⊆ E` indexes a pairwise disjoint Borel
partition `cube n` of `E`, linked by `parent` into a tree rooted at `rootCenter` and comparable
with open balls of radius proportional to `baseScale * scaleRatio ^ n`. -/
structure DyadicCubeTree {X : Type*} [MetricSpace X] (E : Set X) where
  /-- Geometric contraction ratio between consecutive levels. -/
  scaleRatio : ℝ
  /-- Positivity of the geometric scale ratio. -/
  scaleRatio_pos : 0 < scaleRatio
  /-- Strict contraction of the geometric scale ratio. -/
  scaleRatio_lt_one : scaleRatio < 1
  /-- Base scale at level `0`. -/
  baseScale : ℝ
  /-- Positivity of the base scale. -/
  baseScale_pos : 0 < baseScale
  /-- Inner ball comparability constant. -/
  innerConst : ℝ
  /-- Positivity of the inner ball constant. -/
  innerConst_pos : 0 < innerConst
  /-- Outer ball comparability constant. -/
  outerConst : ℝ
  /-- Positivity of the outer ball constant. -/
  outerConst_pos : 0 < outerConst
  /-- Finite set of cube centers at each level `n`. -/
  centers : ℕ → Finset X
  /-- Every level's centers lie inside `E`. -/
  centers_subset : ∀ n, (centers n : Set X) ⊆ E
  /-- Every level has at least one center. -/
  centers_nonempty : ∀ n, (centers n).Nonempty
  /-- Unique center at level `0`. -/
  rootCenter : X
  /-- Level `0` consists solely of `rootCenter`. -/
  centers_zero : centers 0 = {rootCenter}
  /-- Parent map sending each level-`(n + 1)` center to a level-`n` center. -/
  parent : ℕ → X → X
  /-- The parent of every level-`(n + 1)` center belongs to level `n`. -/
  parent_mem : ∀ n z, z ∈ centers (n + 1) → parent n z ∈ centers n
  /-- Dyadic cube associated to level `n` and center `z`. -/
  cube : ℕ → X → Set X
  /-- The root cube at level `0` is all of `E`. -/
  cube_zero : cube 0 rootCenter = E
  /-- Every cube is contained in `E`. -/
  cube_subset : ∀ n z, z ∈ centers n → cube n z ⊆ E
  /-- Every cube is measurable for the Borel σ-algebra `borel X`. -/
  cube_borel : ∀ n z, z ∈ centers n → MeasurableSet[borel X] (cube n z)
  /-- Cubes at the same level are pairwise disjoint. -/
  cube_pairwiseDisjoint : ∀ n, (centers n : Set X).PairwiseDisjoint (cube n)
  /-- Cubes at each level cover `E`. -/
  iUnion_cube : ∀ n, (⋃ z ∈ centers n, cube n z) = E
  /-- Every child cube is contained in its parent cube. -/
  cube_subset_parent : ∀ n z, z ∈ centers (n + 1) → cube (n + 1) z ⊆ cube n (parent n z)
  /-- Every cube contains the intersection of `E` with an inner ball around its center. -/
  ball_inter_subset_cube : ∀ n z, z ∈ centers n →
    ball z (innerConst * baseScale * scaleRatio ^ n) ∩ E ⊆ cube n z
  /-- Every cube is contained in the intersection of `E` with an outer ball around its center. -/
  cube_subset_ball : ∀ n z, z ∈ centers n →
    cube n z ⊆ ball z (outerConst * baseScale * scaleRatio ^ n) ∩ E

end Definition

namespace DyadicCubeTree

variable {X : Type*} [MetricSpace X] {E : Set X}

/-- The characteristic scale `T.baseScale * T.scaleRatio ^ n` at level `n`. -/
def scale (T : DyadicCubeTree E) (n : ℕ) : ℝ :=
  T.baseScale * T.scaleRatio ^ n

/-- Explicit equational unfolding of `Metric.DyadicCubeTree.scale`. -/
lemma scale_def (T : DyadicCubeTree E) (n : ℕ) :
    T.scale n = T.baseScale * T.scaleRatio ^ n :=
  rfl

/-- At level `0`, the characteristic scale equals `T.baseScale`. -/
@[simp]
lemma scale_zero (T : DyadicCubeTree E) : T.scale 0 = T.baseScale := by
  simp [scale]

/-- The characteristic scale is strictly positive at every level. -/
lemma scale_pos (T : DyadicCubeTree E) (n : ℕ) : 0 < T.scale n :=
  mul_pos T.baseScale_pos (pow_pos T.scaleRatio_pos n)

/-- Advancing one level multiplies the characteristic scale by `T.scaleRatio`. -/
lemma scale_succ (T : DyadicCubeTree E) (n : ℕ) :
    T.scale (n + 1) = T.scale n * T.scaleRatio := by
  rw [scale, pow_succ, ← mul_assoc, scale]

/-- The characteristic scale is antitone in the level `n`. -/
lemma scale_anti (T : DyadicCubeTree E) : Antitone T.scale :=
  fun _ _ h ↦
    mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one T.scaleRatio_pos.le T.scaleRatio_lt_one.le h) T.baseScale_pos.le

/-- The characteristic scale tends to `0` as the level tends to `∞`. -/
theorem tendsto_scale_zero (T : DyadicCubeTree E) : Tendsto T.scale atTop (𝓝 0) := by
  have hpow : Tendsto (fun n ↦ T.scaleRatio ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one T.scaleRatio_pos.le T.scaleRatio_lt_one
  have hmul : Tendsto (fun n ↦ T.baseScale * T.scaleRatio ^ n) atTop (𝓝 (T.baseScale * 0)) :=
    hpow.const_mul T.baseScale
  rw [mul_zero] at hmul
  exact hmul

/-- The root center belongs to `T.centers 0`. -/
@[simp]
lemma rootCenter_mem (T : DyadicCubeTree E) : T.rootCenter ∈ T.centers 0 := by
  rw [T.centers_zero]
  exact Finset.mem_singleton_self T.rootCenter

/-- Every cube center belongs to its own cube. -/
lemma mem_cube_self (T : DyadicCubeTree E) {n : ℕ} {z : X} (hz : z ∈ T.centers n) :
    z ∈ T.cube n z := by
  refine T.ball_inter_subset_cube n z hz ⟨mem_ball_self ?_, T.centers_subset n hz⟩
  rw [mul_assoc]
  exact mul_pos T.innerConst_pos (T.scale_pos n)

/-- Every dyadic cube indexed by a valid center is nonempty. -/
lemma cube_nonempty (T : DyadicCubeTree E) {n : ℕ} {z : X} (hz : z ∈ T.centers n) :
    (T.cube n z).Nonempty :=
  ⟨z, T.mem_cube_self hz⟩

/-- Every dyadic cube indexed by a valid center is not empty. -/
lemma cube_ne_empty (T : DyadicCubeTree E) {n : ℕ} {z : X} (hz : z ∈ T.centers n) :
    T.cube n z ≠ ∅ :=
  (T.cube_nonempty hz).ne_empty

/-- Iterated parent map ascending from level `m` to an ancestor at level `n ≤ m`. -/
def ancestor (T : DyadicCubeTree E) (m n : ℕ) (h : n ≤ m) (z : X) : X :=
  Nat.leRecOn (motive := fun _ ↦ X → X) h (fun {k} f w ↦ f (T.parent k w)) id z

/-- The level-`n` ancestor of a point at level `n` is the point itself. -/
@[simp]
lemma ancestor_self (T : DyadicCubeTree E) (n : ℕ) (h : n ≤ n) (z : X) :
    T.ancestor n n h z = z := by
  simp [ancestor, Nat.leRecOn_self]

/-- Ascending from level `m + 1` to level `n ≤ m` first takes one parent step at level `m` and then
ascends from `m` to `n`. -/
lemma ancestor_succ (T : DyadicCubeTree E) {m n : ℕ} (h : n ≤ m) (z : X) :
    T.ancestor (m + 1) n (Nat.le_succ_of_le h) z = T.ancestor m n h (T.parent m z) := by
  simp [ancestor, Nat.leRecOn_succ h]

/-- The ancestor at level `n ≤ m` of a level-`m` center is a level-`n` center. -/
lemma ancestor_mem (T : DyadicCubeTree E) {m n : ℕ} (h : n ≤ m) {z : X} (hz : z ∈ T.centers m) :
    T.ancestor m n h z ∈ T.centers n := by
  induction m, h using Nat.le_induction generalizing z with
  | base =>
    simpa using hz
  | succ k hk ih =>
    rw [T.ancestor_succ hk]
    exact ih (T.parent_mem k z hz)

/-- Every level-`m` cube is contained in the level-`n` cube of its level-`n` ancestor (`n ≤ m`). -/
lemma cube_subset_ancestor (T : DyadicCubeTree E) {m n : ℕ} (h : n ≤ m) {z : X}
    (hz : z ∈ T.centers m) : T.cube m z ⊆ T.cube n (T.ancestor m n h z) := by
  induction m, h using Nat.le_induction generalizing z with
  | base =>
    simp
  | succ k hk ih =>
    rw [T.ancestor_succ hk]
    exact (T.cube_subset_parent k z hz).trans (ih (T.parent_mem k z hz))

/-- Transitivity of the iterated ancestor map along levels `n ≤ k ≤ m`. -/
lemma ancestor_trans (T : DyadicCubeTree E) {m k n : ℕ} (hnk : n ≤ k) (hkm : k ≤ m) (z : X) :
    T.ancestor k n hnk (T.ancestor m k hkm z) = T.ancestor m n (hnk.trans hkm) z := by
  induction m, hkm using Nat.le_induction generalizing z with
  | base =>
    simp
  | succ j hkj ih =>
    rw [T.ancestor_succ hkj, T.ancestor_succ (hnk.trans hkj)]
    exact ih (T.parent j z)

/-- **Dyadic tree dichotomy**: for levels `n₁ ≤ n₂` and centers `z₁ ∈ T.centers n₁`,
`z₂ ∈ T.centers n₂`, either `T.cube n₁ z₁` and `T.cube n₂ z₂` are disjoint, or
`T.cube n₂ z₂ ⊆ T.cube n₁ z₁`. -/
theorem disjoint_or_subset (T : DyadicCubeTree E) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) {z₁ z₂ : X}
    (hz₁ : z₁ ∈ T.centers n₁) (hz₂ : z₂ ∈ T.centers n₂) :
    Disjoint (T.cube n₁ z₁) (T.cube n₂ z₂) ∨ T.cube n₂ z₂ ⊆ T.cube n₁ z₁ := by
  by_cases hanc : T.ancestor n₂ n₁ h z₂ = z₁
  · right
    simpa [hanc] using T.cube_subset_ancestor h hz₂
  · left
    have hdisj : Disjoint (T.cube n₁ z₁) (T.cube n₁ (T.ancestor n₂ n₁ h z₂)) :=
      T.cube_pairwiseDisjoint n₁ hz₁ (T.ancestor_mem h hz₂) (Ne.symm hanc)
    exact hdisj.mono_right (T.cube_subset_ancestor h hz₂)

/-- Every point `x ∈ E` belongs to a unique dyadic cube at each level `n`. -/
theorem existsUnique_mem_cube (T : DyadicCubeTree E) {x : X} (hx : x ∈ E) (n : ℕ) :
    ∃! z, z ∈ T.centers n ∧ x ∈ T.cube n z := by
  have hx' : x ∈ ⋃ z ∈ T.centers n, T.cube n z := by
    rwa [T.iUnion_cube n]
  rcases mem_iUnion₂.mp hx' with ⟨z, hz, hxz⟩
  refine ⟨z, ⟨hz, hxz⟩, ?_⟩
  rintro w ⟨hw, hxw⟩
  by_contra hne
  exact Set.disjoint_left.mp (T.cube_pairwiseDisjoint n hw hz hne) hxw hxz

/-- Every dyadic cube is measurable with respect to any `BorelSpace` structure on `X`. -/
lemma measurableSet_cube (T : DyadicCubeTree E) [MeasurableSpace X] [BorelSpace X]
    {n : ℕ} {z : X} (hz : z ∈ T.centers n) : MeasurableSet (T.cube n z) := by
  rw [BorelSpace.measurable_eq (α := X)]
  exact T.cube_borel n z hz

/-- The diameter of every level-`n` dyadic cube is bounded above by `2 * T.outerConst * T.scale n`.
-/
lemma diam_cube_le (T : DyadicCubeTree E) {n : ℕ} {z : X} (hz : z ∈ T.centers n) :
    Metric.diam (T.cube n z) ≤ 2 * T.outerConst * T.scale n := by
  have hsub : T.cube n z ⊆ ball z (T.outerConst * T.scale n) := by
    have h := (T.cube_subset_ball n z hz).trans inter_subset_left
    simpa [scale, mul_assoc] using h
  have hrad : 0 ≤ T.outerConst * T.scale n := (mul_pos T.outerConst_pos (T.scale_pos n)).le
  calc Metric.diam (T.cube n z)
    _ ≤ Metric.diam (ball z (T.outerConst * T.scale n)) := Metric.diam_mono hsub isBounded_ball
    _ ≤ 2 * (T.outerConst * T.scale n) := Metric.diam_ball hrad
    _ = 2 * T.outerConst * T.scale n := (mul_assoc _ _ _).symm

/-- Every dyadic cube is bounded. -/
lemma isBounded_cube (T : DyadicCubeTree E) {n : ℕ} {z : X} (hz : z ∈ T.centers n) :
    Bornology.IsBounded (T.cube n z) :=
  isBounded_ball.subset ((T.cube_subset_ball n z hz).trans inter_subset_left)

/-- Any point inside the half-inner ball of a dyadic cube `T.cube n z` lies at distance at least
`(T.innerConst / 2) * T.scale n` from every point of `E \ T.cube n z`. -/
lemma inner_ball_dist_compl_ge (T : DyadicCubeTree E) {n : ℕ} {z y w : X}
    (hz : z ∈ T.centers n) (hy : y ∈ ball z ((T.innerConst / 2) * T.scale n))
    (hw : w ∈ E \ T.cube n z) :
    (T.innerConst / 2) * T.scale n ≤ dist y w := by
  by_contra hlt
  push Not at hlt
  have hyz : dist y z < (T.innerConst / 2) * T.scale n := mem_ball.mp hy
  have hwz : dist w z < T.innerConst * T.baseScale * T.scaleRatio ^ n := by
    have htri : dist w z ≤ dist w y + dist y z := dist_triangle w y z
    rw [dist_comm w y] at htri
    have hsum : (T.innerConst / 2) * T.scale n + (T.innerConst / 2) * T.scale n =
        T.innerConst * T.baseScale * T.scaleRatio ^ n := by
      rw [scale]
      ring
    linarith
  exact hw.2 (T.ball_inter_subset_cube n z hz ⟨mem_ball.mpr hwz, hw.1⟩)

end DyadicCubeTree

section Existence

private lemma finite_of_isSeparatedBy_of_isDoubling {X : Type*} [MetricSpace X] {E A : Set X}
    (hE_dbl : IsDoubling (↥E)) (hE_bd : Bornology.IsBounded E) {s : ℝ} (hs : 0 < s)
    (hAE : A ⊆ E) (hsep : IsSeparatedBy s A) : A.Finite := by
  have huniv_bd : Bornology.IsBounded (Set.univ : Set (↥E)) := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hE_bd
    exact Metric.isBounded_iff.mpr ⟨C, fun x _ y _ ↦ hC x.property y.property⟩
  have htb : TotallyBounded (Set.univ : Set (↥E)) :=
    IsBounded.totallyBounded_of_isDoubling huniv_bd
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (s / 2) (half_pos hs)
  have hpick : ∀ a : A, ∃ y : t, dist (a : X) (y : X) < s / 2 := by
    intro a
    have hmem : (⟨a.val, hAE a.property⟩ : ↥E) ∈ ⋃ y ∈ t, ball y (s / 2) := ht_cov (mem_univ _)
    rcases mem_iUnion₂.mp hmem with ⟨y, hy, hdist⟩
    exact ⟨⟨y, hy⟩, mem_ball.mp hdist⟩
  choose f hf using hpick
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ heq
    by_contra hne
    have hne' : (a₁ : X) ≠ (a₂ : X) := fun h ↦ hne (Subtype.ext h)
    have h1 : dist (a₁ : X) (f a₁ : X) < s / 2 := hf a₁
    have h2 : dist (a₂ : X) (f a₁ : X) < s / 2 := by simpa [heq] using hf a₂
    have htri : dist (a₁ : X) (a₂ : X) ≤ dist (a₁ : X) (f a₁ : X) + dist (f a₁ : X) (a₂ : X) :=
      dist_triangle _ _ _
    rw [dist_comm (f a₁ : X) (a₂ : X)] at htri
    linarith [hsep a₁.property a₂.property hne']
  have : Finite t := ht_fin.to_subtype
  have : Finite A := Finite.of_injective f hf_inj
  exact Set.toFinite A

private lemma measurableSet_borel_closure {X : Type*} [TopologicalSpace X] (s : Set X) :
    MeasurableSet[borel X] (closure s) := by
  let _m : MeasurableSpace X := borel X
  have _inst : OpensMeasurableSpace X := ⟨le_rfl⟩
  exact isClosed_closure.measurableSet

private lemma finset_disjointify_properties {X : Type*} (C : Finset X) (idx : X → ℕ)
    (hidx : Set.InjOn idx (C : Set X)) (A : X → Set X) :
    let D : X → Set X := fun w ↦
      A w \ ⋃ w' ∈ C.filter (fun w' ↦ idx w' < idx w), A w'
    (∀ w ∈ C, D w ⊆ A w) ∧
    (C : Set X).PairwiseDisjoint D ∧
    (⋃ w ∈ C, D w) = ⋃ w ∈ C, A w := by
  classical
  intro D
  refine ⟨fun w _ ↦ sdiff_subset, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ hne
    have hidx_ne : idx w₁ ≠ idx w₂ := fun h ↦ hne (hidx hw₁ hw₂ h)
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₂.2 ?_
      exact mem_iUnion₂.mpr ⟨w₁, Finset.mem_filter.mpr ⟨hw₁, hlt⟩, hx₁.1⟩
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁.2 ?_
      exact mem_iUnion₂.mpr ⟨w₂, Finset.mem_filter.mpr ⟨hw₂, hgt⟩, hx₂.1⟩
  · apply Subset.antisymm
    · exact iUnion₂_mono fun _ _ ↦ sdiff_subset
    · intro x hx
      rcases mem_iUnion₂.mp hx with ⟨w₁, hw₁, hxw₁⟩
      let Sx : Finset X := C.filter (fun w ↦ x ∈ A w)
      have hSx_ne : Sx.Nonempty := ⟨w₁, Finset.mem_filter.mpr ⟨hw₁, hxw₁⟩⟩
      obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := Finset.exists_min_image Sx idx hSx_ne
      rcases Finset.mem_filter.mp hw₀_mem with ⟨hw₀C, hxw₀⟩
      refine mem_iUnion₂.mpr ⟨w₀, hw₀C, hxw₀, ?_⟩
      intro hmem
      rcases mem_iUnion₂.mp hmem with ⟨w', hw'_filt, hxw'⟩
      rcases Finset.mem_filter.mp hw'_filt with ⟨hw'C, hlt⟩
      have hle : idx w₀ ≤ idx w' := hw₀_min w' (Finset.mem_filter.mpr ⟨hw'C, hxw'⟩)
      exact lt_irrefl _ (hlt.trans_le hle)

private def iterParent {X : Type*} (π : ℕ → X → X) (n : ℕ) : ℕ → X → X
  | 0, w => w
  | k + 1, w => iterParent π n k (π (n + k) w)

private lemma iterParent_add {X : Type*} (π : ℕ → X → X) (n k₁ k₂ : ℕ) (w : X) :
    iterParent π n (k₁ + k₂) w = iterParent π n k₁ (iterParent π (n + k₁) k₂ w) := by
  induction k₂ generalizing w with
  | zero =>
    rfl
  | succ k₂ ih =>
    change iterParent π n ((k₁ + k₂) + 1) w = _
    simp only [iterParent, add_assoc]
    exact ih (π (n + (k₁ + k₂)) w)

private lemma iterParent_succ_left {X : Type*} (π : ℕ → X → X) (n j : ℕ) (w : X) :
    iterParent π n (j + 1) w = π n (iterParent π (n + 1) j w) := by
  have h := iterParent_add π n 1 j w
  rw [add_comm 1 j] at h
  simpa [iterParent] using h

/-- **Existence of Christ / Hytönen–Kairema dyadic cubes**: every bounded nontrivial Borel subset
`E` of a metric space `X` whose induced subspace `↥E` is metric doubling admits a
`Metric.DyadicCubeTree E` with explicit parameters `scaleRatio = 1 / 8`,
`baseScale = 2 * Metric.diam E`, `innerConst = 1 / 3`, and `outerConst = 2`. -/
theorem exists_dyadicCubeTree {X : Type*} [MetricSpace X] {E : Set X}
    (hE_borel : MeasurableSet[borel X] E) (hE_dbl : IsDoubling (↥E))
    (hE_nt : E.Nontrivial) (hE_bd : Bornology.IsBounded E) :
    ∃ T : DyadicCubeTree E,
      T.scaleRatio = 1 / 8 ∧
      T.baseScale = 2 * Metric.diam E ∧
      T.innerConst = 1 / 3 ∧
      T.outerConst = 2 := by
  classical
  -- Step 1: Diameter positivity, root point, and geometric scale sequence r n.
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hE_nt
  have hdiam_pos : 0 < Metric.diam E :=
    lt_of_lt_of_le (dist_pos.mpr hab₀) (Metric.dist_le_diam_of_mem hE_bd ha₀ hb₀)
  let x₀ : X := a₀
  have hx₀ : x₀ ∈ E := ha₀
  let r : ℕ → ℝ := fun n ↦ 2 * Metric.diam E * (1 / 8 : ℝ) ^ n
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
  have hr_succ : ∀ n, r (n + 1) = r n / 8 := fun n ↦ by
    dsimp only [r]
    rw [pow_succ]
    ring
  have hr_anti : Antitone r := fun m n hmn ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) (by positivity)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [r] using hpow.const_mul (2 * Metric.diam E)
  -- Step 2: Finite maximal r n-separated center nets at every level n.
  have hnet_exists : ∀ n : ℕ, ∃ C : Finset X,
      (C : Set X) ⊆ E ∧ C.Nonempty ∧ IsSeparatedBy (r n) (C : Set X) ∧
      E ⊆ ⋃ z ∈ C, ball z (r n) := by
    intro n
    cases n with
    | zero =>
      refine ⟨{x₀}, by simp [hx₀], Finset.singleton_nonempty x₀, ?_, ?_⟩
      · simp
      · intro x hx
        refine mem_iUnion₂.mpr ⟨x₀, Finset.mem_singleton_self x₀, mem_ball.mpr ?_⟩
        have hle : dist x x₀ ≤ Metric.diam E := Metric.dist_le_diam_of_mem hE_bd hx hx₀
        dsimp only [r]
        linarith
    | succ m =>
      obtain ⟨B, hBE, hBsep, hBcov, hBne⟩ := exists_maximal_isSeparatedBy (C := E) (hr_pos (m + 1))
      have hBfin : B.Finite :=
        finite_of_isSeparatedBy_of_isDoubling hE_dbl hE_bd (hr_pos (m + 1)) hBE hBsep
      refine ⟨hBfin.toFinset, ?_, ?_, ?_, ?_⟩
      · simpa using hBE
      · exact hBfin.toFinset_nonempty.mpr (hBne ⟨x₀, hx₀⟩)
      · simpa using hBsep
      · simpa using hBcov
  let centers : ℕ → Finset X := fun n ↦
    match n with
    | 0 => {x₀}
    | m + 1 => Classical.choose (hnet_exists (m + 1))
  have hcenters_sub : ∀ n, (centers n : Set X) ⊆ E := by
    intro n
    cases n with
    | zero => simp [centers, hx₀]
    | succ m => exact (Classical.choose_spec (hnet_exists (m + 1))).1
  have hcenters_ne : ∀ n, (centers n).Nonempty := by
    intro n
    cases n with
    | zero => exact Finset.singleton_nonempty x₀
    | succ m => exact (Classical.choose_spec (hnet_exists (m + 1))).2.1
  have hcenters_sep : ∀ n, IsSeparatedBy (r n) (centers n : Set X) := by
    intro n
    cases n with
    | zero => simp [centers]
    | succ m => exact (Classical.choose_spec (hnet_exists (m + 1))).2.2.1
  have hcenters_cov : ∀ n, E ⊆ ⋃ z ∈ centers n, ball z (r n) := by
    intro n
    cases n with
    | zero =>
      intro x hx
      refine mem_iUnion₂.mpr ⟨x₀, Finset.mem_singleton_self x₀, mem_ball.mpr ?_⟩
      have hle : dist x x₀ ≤ Metric.diam E := Metric.dist_le_diam_of_mem hE_bd hx hx₀
      dsimp only [r]
      linarith
    | succ m => exact (Classical.choose_spec (hnet_exists (m + 1))).2.2.2
  -- Step 3: Nearest-center parent map π and geometric drift bound for iterParent.
  have hmin_exists : ∀ (n : ℕ) (w : X),
      ∃ z ∈ centers n, ∀ z' ∈ centers n, dist w z ≤ dist w z' :=
    fun n w ↦ Finset.exists_min_image (centers n) (fun z ↦ dist w z) (hcenters_ne n)
  let π : ℕ → X → X := fun n w ↦ Classical.choose (hmin_exists n w)
  have hπ_mem : ∀ n w, π n w ∈ centers n :=
    fun n w ↦ (Classical.choose_spec (hmin_exists n w)).1
  have hπ_min : ∀ n w, ∀ z ∈ centers n, dist w (π n w) ≤ dist w z :=
    fun n w ↦ (Classical.choose_spec (hmin_exists n w)).2
  have hπ_dist_lt : ∀ n {w : X}, w ∈ E → dist w (π n w) < r n := by
    intro n w hw
    rcases mem_iUnion₂.mp (hcenters_cov n hw) with ⟨z, hz, hwz⟩
    exact (hπ_min n w z hz).trans_lt (mem_ball.mp hwz)
  have hiter_mem : ∀ n k {w : X}, w ∈ centers (n + k) → iterParent π n k w ∈ centers n := by
    intro n k
    induction k with
    | zero =>
      intro w hw
      simpa [iterParent] using hw
    | succ k ih =>
      intro w _
      exact ih (hπ_mem (n + k) w)
  have hiter_dist : ∀ n k {w : X}, w ∈ centers (n + k) →
      dist w (iterParent π n k w) ≤ (8 / 7 : ℝ) * (r n - r (n + k)) := by
    intro n k
    induction k with
    | zero =>
      intro w _
      simp [iterParent]
    | succ k ih =>
      intro w hw
      have hwE : w ∈ E := hcenters_sub (n + (k + 1)) hw
      have h1 : dist w (π (n + k) w) < r (n + k) := hπ_dist_lt (n + k) hwE
      have h2 : dist (π (n + k) w) (iterParent π n k (π (n + k) w)) ≤
          (8 / 7 : ℝ) * (r n - r (n + k)) := ih (hπ_mem (n + k) w)
      have htri : dist w (iterParent π n (k + 1) w) ≤
          dist w (π (n + k) w) + dist (π (n + k) w) (iterParent π n k (π (n + k) w)) :=
        dist_triangle _ _ _
      have hrstep : r (n + (k + 1)) = r (n + k) / 8 := by
        rw [← add_assoc]
        exact hr_succ (n + k)
      linarith
  have hiter_dist_le : ∀ n k {w : X}, w ∈ centers (n + k) →
      dist w (iterParent π n k w) ≤ (8 / 7 : ℝ) * r n := by
    intro n k w hw
    have h1 := hiter_dist n k hw
    have h2 : 0 < r (n + k) := hr_pos (n + k)
    linarith
  -- Step 4: Pre-cubes S n z and closed pre-cubes F n z.
  let S : ℕ → X → Set X := fun n z ↦
    {u | ∃ k : ℕ, u ∈ centers (n + k) ∧ iterParent π n k u = z}
  let F : ℕ → X → Set X := fun n z ↦ closure (S n z) ∩ E
  have hF_borel : ∀ n z, MeasurableSet[borel X] (F n z) :=
    fun n z ↦ (measurableSet_borel_closure (S n z)).inter hE_borel
  have hF_sub_ball : ∀ n z, F n z ⊆ ball z (2 * r n) ∩ E := by
    intro n z
    have hS_sub : S n z ⊆ closedBall z ((8 / 7 : ℝ) * r n) := by
      rintro u ⟨k, hu, rfl⟩
      exact mem_closedBall.mpr (hiter_dist_le n k hu)
    have hcl_sub : closure (S n z) ⊆ closedBall z ((8 / 7 : ℝ) * r n) :=
      closure_minimal hS_sub isClosed_closedBall
    have hball : closedBall z ((8 / 7 : ℝ) * r n) ⊆ ball z (2 * r n) :=
      closedBall_subset_ball (by linarith [hr_pos n])
    exact inter_subset_inter_left E (hcl_sub.trans hball)
  have hiUnion_F : ∀ n, (⋃ z ∈ centers n, F n z) = E := by
    intro n
    apply Subset.antisymm
    · exact iUnion₂_subset fun _ _ ↦ inter_subset_right
    · intro x hx
      have hpick : ∀ k : ℕ, ∃ u ∈ centers (n + k), dist x u < r (n + k) := fun k ↦ by
        rcases mem_iUnion₂.mp (hcenters_cov (n + k) hx) with ⟨u, hu, hxu⟩
        exact ⟨u, hu, mem_ball.mp hxu⟩
      choose u hu_mem hu_dist using hpick
      let g : ℕ → ↥(centers n) := fun k ↦ ⟨iterParent π n k (u k), hiter_mem n k (hu_mem k)⟩
      obtain ⟨z, hz_inf⟩ := Finite.exists_infinite_fiber g
      refine mem_iUnion₂.mpr ⟨z.val, z.property, ?_, hx⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hshift : Tendsto (fun k ↦ r (n + k)) atTop (𝓝 0) :=
        hr_lim.comp (by simpa [add_comm] using tendsto_add_atTop_nat n)
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hshift) ε hε
      have hz_set_inf : (g ⁻¹' {z}).Infinite := Set.infinite_coe_iff.mp hz_inf
      obtain ⟨k, hk_fib, hk_gt⟩ := hz_set_inf.exists_gt K
      have hk_anc : iterParent π n k (u k) = z.val := congrArg Subtype.val hk_fib
      have hr_lt : r (n + k) < ε := by
        have h := hK k hk_gt.le
        rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos (n + k))] at h
        exact h
      exact ⟨u k, ⟨k, hu_mem k, hk_anc⟩, (hu_dist k).trans hr_lt⟩
  have hF_zero : F 0 x₀ = E := by
    simpa [centers] using hiUnion_F 0
  have hdisj_ball_F : ∀ n {z z' : X}, z ∈ centers n → z' ∈ centers n → z ≠ z' →
      Disjoint (ball z ((1 / 3 : ℝ) * r n)) (F n z') := by
    intro n z z' hz hz' hne
    have hS_far : S n z' ⊆ (ball z ((5 / 14 : ℝ) * r n))ᶜ := by
      rintro u ⟨k, hu, hanc⟩
      rw [mem_compl_iff, mem_ball, not_lt]
      cases k with
      | zero =>
        simp only [iterParent] at hanc
        rw [hanc] at hu
        have hsep : r n ≤ dist z' z := hcenters_sep n hz' hz hne.symm
        rw [hanc]
        linarith [hr_pos n]
      | succ j =>
        let w : X := iterParent π (n + 1) j u
        have hu' : u ∈ centers ((n + 1) + j) := by
          simpa [add_assoc, add_comm 1 j] using hu
        have hw_mem : w ∈ centers (n + 1) := hiter_mem (n + 1) j hu'
        have hπw : π n w = z' := by
          rw [← hanc]
          exact (iterParent_succ_left π n j u).symm
        have hmin : dist w z' ≤ dist w z := by
          rw [← hπw]
          exact hπ_min n w z hz
        have hsep : r n ≤ dist z' z := hcenters_sep n hz' hz hne.symm
        have htri1 : dist z' z ≤ dist z' w + dist w z := dist_triangle z' w z
        rw [dist_comm z' w] at htri1
        have hwz : r n / 2 ≤ dist w z := by linarith
        have huw : dist u w ≤ (1 / 7 : ℝ) * r n := by
          have h1 := hiter_dist_le (n + 1) j hu'
          rw [hr_succ n] at h1
          linarith
        have htri2 : dist w z ≤ dist w u + dist u z := dist_triangle w u z
        rw [dist_comm w u] at htri2
        linarith
    have hcl_far : closure (S n z') ⊆ (ball z ((5 / 14 : ℝ) * r n))ᶜ :=
      closure_minimal hS_far isOpen_ball.isClosed_compl
    refine Set.disjoint_left.mpr fun y hy_ball hy_F ↦ ?_
    have hy_ge : (5 / 14 : ℝ) * r n ≤ dist y z := by
      have hmem := hcl_far hy_F.1
      rw [mem_compl_iff, mem_ball, not_lt] at hmem
      exact hmem
    have hy_lt : dist y z < (1 / 3 : ℝ) * r n := mem_ball.mp hy_ball
    linarith [hr_pos n]
  let children : ℕ → X → Finset X := fun n z ↦ (centers (n + 1)).filter fun w ↦ π n w = z
  have hF_eq_children : ∀ n {z : X}, z ∈ centers n →
      F n z = ⋃ w ∈ children n z, F (n + 1) w := by
    intro n z hz
    apply Subset.antisymm
    · have hS_sub : S n z ⊆ closure (⋃ w ∈ children n z, S (n + 1) w) := by
        rintro u ⟨k, hu, hanc⟩
        cases k with
        | zero =>
          simp only [iterParent] at hanc
          rw [Metric.mem_closure_iff]
          intro ε hε
          have hshift : Tendsto (fun j ↦ r ((n + 1) + j)) atTop (𝓝 0) := by
            have h : Tendsto (fun j ↦ r (j + (n + 1))) atTop (𝓝 0) :=
              hr_lim.comp (tendsto_add_atTop_nat (n + 1))
            simpa only [add_comm] using h
          obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.mp hshift) ε hε
          have hr_lt : r ((n + 1) + j) < ε := by
            have h := hj j le_rfl
            rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos ((n + 1) + j))] at h
            exact h
          have hzE : z ∈ E := hcenters_sub n hz
          rcases mem_iUnion₂.mp (hcenters_cov ((n + 1) + j) hzE) with ⟨v, hv, hzv⟩
          have hzv_lt : dist z v < r ((n + 1) + j) := mem_ball.mp hzv
          let w : X := iterParent π (n + 1) j v
          have hw_mem : w ∈ centers (n + 1) := hiter_mem (n + 1) j hv
          have hvw : dist v w ≤ (1 / 7 : ℝ) * r n := by
            have h1 := hiter_dist_le (n + 1) j hv
            rw [hr_succ n] at h1
            linarith
          have hr_le : r ((n + 1) + j) ≤ r n / 8 := by
            rw [← hr_succ n]
            exact hr_anti (Nat.le_add_right (n + 1) j)
          have hwz : dist w z < r n / 2 := by
            have htri : dist w z ≤ dist w v + dist v z := dist_triangle w v z
            rw [dist_comm w v, dist_comm v z] at htri
            linarith [hr_pos n]
          have hπw_eq : π n w = z := by
            by_contra hne
            have hsep : r n ≤ dist (π n w) z := hcenters_sep n (hπ_mem n w) hz hne
            have hmin : dist w (π n w) ≤ dist w z := hπ_min n w z hz
            have htri : dist (π n w) z ≤ dist (π n w) w + dist w z := dist_triangle (π n w) w z
            rw [dist_comm (π n w) w] at htri
            linarith
          have hw_child : w ∈ children n z := Finset.mem_filter.mpr ⟨hw_mem, hπw_eq⟩
          refine ⟨v, mem_iUnion₂.mpr ⟨w, hw_child, ⟨j, hv, rfl⟩⟩, ?_⟩
          rw [hanc]
          exact hzv_lt.trans hr_lt
        | succ j =>
          apply subset_closure
          let w : X := iterParent π (n + 1) j u
          have hu' : u ∈ centers ((n + 1) + j) := by
            simpa [add_assoc, add_comm 1 j] using hu
          have hw_mem : w ∈ centers (n + 1) := hiter_mem (n + 1) j hu'
          have hπw : π n w = z := by
            rw [← hanc]
            exact (iterParent_succ_left π n j u).symm
          exact mem_iUnion₂.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_mem, hπw⟩, ⟨j, hu', rfl⟩⟩
      have hcl_sub : closure (S n z) ⊆ ⋃ w ∈ children n z, closure (S (n + 1) w) := by
        have h1 : closure (S n z) ⊆ closure (⋃ w ∈ children n z, S (n + 1) w) :=
          closure_minimal hS_sub isClosed_closure
        rwa [(children n z).closure_biUnion (fun w ↦ S (n + 1) w)] at h1
      intro y hy
      rcases mem_iUnion₂.mp (hcl_sub hy.1) with ⟨w, hw, hyw⟩
      exact mem_iUnion₂.mpr ⟨w, hw, hyw, hy.2⟩
    · refine iUnion₂_subset fun w hw ↦ ?_
      rcases Finset.mem_filter.mp hw with ⟨_, hπw⟩
      have hS_sub : S (n + 1) w ⊆ S n z := by
        rintro u ⟨j, hu, hanc⟩
        refine ⟨j + 1, ?_, ?_⟩
        · simpa [add_assoc, add_comm 1 j] using hu
        · rw [iterParent_succ_left, hanc, hπw]
      exact inter_subset_inter_left E (closure_mono hS_sub)
  -- Step 5: Top-down disjointification producing Borel cubes Q n z.
  let idx : ℕ → X → ℕ := fun n w ↦
    if hw : w ∈ centers (n + 1) then ((centers (n + 1)).equivFin ⟨w, hw⟩ : ℕ) else 0
  have hidx_inj : ∀ n, Set.InjOn (idx n) (centers (n + 1) : Set X) := by
    intro n w₁ hw₁ w₂ hw₂ heq
    have hw₁' : w₁ ∈ centers (n + 1) := hw₁
    have hw₂' : w₂ ∈ centers (n + 1) := hw₂
    have h1 : ((centers (n + 1)).equivFin ⟨w₁, hw₁'⟩ : ℕ) =
        ((centers (n + 1)).equivFin ⟨w₂, hw₂'⟩ : ℕ) := by
      dsimp only [idx] at heq
      rw [dite_eq_left_of_eq_true (eq_true hw₁'), dite_eq_left_of_eq_true (eq_true hw₂')] at heq
      exact heq
    have h2 : (centers (n + 1)).equivFin ⟨w₁, hw₁⟩ = (centers (n + 1)).equivFin ⟨w₂, hw₂⟩ :=
      Fin.ext h1
    exact congrArg Subtype.val ((centers (n + 1)).equivFin.injective h2)
  let Q : ℕ → X → Set X := Nat.rec (fun _ ↦ E) fun n prev w ↦
    prev (π n w) ∩
      (F (n + 1) w \ ⋃ w' ∈ (children n (π n w)).filter (fun w' ↦ idx n w' < idx n w),
        F (n + 1) w')
  have hQ_zero : Q 0 x₀ = E := rfl
  have hQ_succ : ∀ n w, Q (n + 1) w = Q n (π n w) ∩
      (F (n + 1) w \ ⋃ w' ∈ (children n (π n w)).filter (fun w' ↦ idx n w' < idx n w),
        F (n + 1) w') := fun _ _ ↦ rfl
  have hQ_props : ∀ n,
      (∀ z ∈ centers n, Q n z ⊆ F n z) ∧
      (∀ z ∈ centers n, MeasurableSet[borel X] (Q n z)) ∧
      (centers n : Set X).PairwiseDisjoint (Q n) ∧
      (⋃ z ∈ centers n, Q n z) = E := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro z hz
        have hzx : z = x₀ := Finset.mem_singleton.mp hz
        subst hzx
        rw [hQ_zero, hF_zero]
      · intro z _
        exact hE_borel
      · intro z₁ hz₁ z₂ hz₂ hne
        have h1 : z₁ = x₀ := Finset.mem_singleton.mp hz₁
        have h2 : z₂ = x₀ := Finset.mem_singleton.mp hz₂
        exact absurd (h1.trans h2.symm) hne
      · simp [centers, Q]
    | succ n ih =>
      rcases ih with ⟨ih_sub, ih_borel, ih_disj, ih_union⟩
      have hchild_disj : ∀ z ∈ centers n,
          (children n z : Set X).PairwiseDisjoint (fun w ↦
            F (n + 1) w \ ⋃ w' ∈ (children n z).filter (fun w' ↦ idx n w' < idx n w),
              F (n + 1) w') ∧
          (⋃ w ∈ children n z,
            (F (n + 1) w \ ⋃ w' ∈ (children n z).filter (fun w' ↦ idx n w' < idx n w),
              F (n + 1) w')) =
          ⋃ w ∈ children n z, F (n + 1) w := by
        intro z _
        have hinj : Set.InjOn (idx n) (children n z : Set X) :=
          (hidx_inj n).mono (fun w hw ↦ (Finset.mem_filter.mp hw).1)
        have h := finset_disjointify_properties (children n z) (idx n) hinj (F (n + 1))
        exact ⟨h.2.1, h.2.2⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro w _
        rw [hQ_succ]
        exact inter_subset_right.trans sdiff_subset
      · intro w _
        rw [hQ_succ]
        refine (ih_borel (π n w) (hπ_mem n w)).inter ((hF_borel (n + 1) w).diff ?_)
        refine Finset.measurableSet_biUnion _ fun w' _ ↦ hF_borel (n + 1) w'
      · intro w₁ hw₁ w₂ hw₂ hne
        change Disjoint (Q (n + 1) w₁) (Q (n + 1) w₂)
        by_cases hpar : π n w₁ = π n w₂
        · let z := π n w₁
          have hz : z ∈ centers n := hπ_mem n w₁
          have hw₁c : w₁ ∈ children n z := Finset.mem_filter.mpr ⟨hw₁, rfl⟩
          have hw₂c : w₂ ∈ children n z := Finset.mem_filter.mpr ⟨hw₂, hpar.symm⟩
          have hD : Disjoint
              (F (n + 1) w₁ \ ⋃ w' ∈ (children n z).filter (fun w' ↦ idx n w' < idx n w₁),
                F (n + 1) w')
              (F (n + 1) w₂ \ ⋃ w' ∈ (children n z).filter (fun w' ↦ idx n w' < idx n w₂),
                F (n + 1) w') :=
            (hchild_disj z hz).1 hw₁c hw₂c hne
          rw [hQ_succ n w₁, hQ_succ n w₂]
          change Disjoint
            (Q n z ∩ (F (n + 1) w₁ \
              ⋃ w' ∈ (children n z).filter (fun w' ↦ idx n w' < idx n w₁), F (n + 1) w'))
            (Q n (π n w₂) ∩ (F (n + 1) w₂ \
              ⋃ w' ∈ (children n (π n w₂)).filter (fun w' ↦ idx n w' < idx n w₂), F (n + 1) w'))
          have h2 : π n w₂ = z := hpar.symm
          rw [h2]
          exact hD.mono inter_subset_right inter_subset_right
        · have hQpar : Disjoint (Q n (π n w₁)) (Q n (π n w₂)) :=
            ih_disj (hπ_mem n w₁) (hπ_mem n w₂) hpar
          rw [hQ_succ n w₁, hQ_succ n w₂]
          exact hQpar.mono inter_subset_left inter_subset_left
      · apply Subset.antisymm
        · exact iUnion₂_subset fun w _ ↦ (inter_subset_right.trans sdiff_subset).trans
            inter_subset_right
        · rw [← ih_union]
          refine iUnion₂_subset fun z hz ↦ ?_
          have hstep : Q n z ⊆ ⋃ w ∈ children n z, Q (n + 1) w := by
            have heq : (⋃ w ∈ children n z, Q (n + 1) w) = Q n z ∩ F n z := by
              calc ⋃ w ∈ children n z, Q (n + 1) w
                _ = ⋃ w ∈ children n z,
                      Q n z ∩ (F (n + 1) w \
                        ⋃ w' ∈ (children n z).filter (fun w' ↦ idx n w' < idx n w),
                          F (n + 1) w') := by
                    refine iUnion₂_congr fun w hw ↦ ?_
                    rw [hQ_succ, (Finset.mem_filter.mp hw).2]
                _ = Q n z ∩ ⋃ w ∈ children n z,
                      (F (n + 1) w \
                        ⋃ w' ∈ (children n z).filter (fun w' ↦ idx n w' < idx n w),
                          F (n + 1) w') := (inter_iUnion₂ (Q n z) _).symm
                _ = Q n z ∩ ⋃ w ∈ children n z, F (n + 1) w := by rw [(hchild_disj z hz).2]
                _ = Q n z ∩ F n z := by rw [hF_eq_children n hz]
            rw [heq]
            exact subset_inter Subset.rfl (ih_sub z hz)
          refine hstep.trans (iUnion₂_subset fun w hw ↦ ?_)
          exact subset_biUnion_of_mem (Finset.mem_filter.mp hw).1
  -- Step 6: Package into DyadicCubeTree E.
  refine ⟨{
    scaleRatio := 1 / 8
    scaleRatio_pos := by norm_num
    scaleRatio_lt_one := by norm_num
    baseScale := 2 * Metric.diam E
    baseScale_pos := by positivity
    innerConst := 1 / 3
    innerConst_pos := by norm_num
    outerConst := 2
    outerConst_pos := by norm_num
    centers := centers
    centers_subset := hcenters_sub
    centers_nonempty := hcenters_ne
    rootCenter := x₀
    centers_zero := rfl
    parent := π
    parent_mem := fun n z _ ↦ hπ_mem n z
    cube := Q
    cube_zero := hQ_zero
    cube_subset := fun n z hz ↦ ((hQ_props n).1 z hz).trans inter_subset_right
    cube_borel := fun n z hz ↦ (hQ_props n).2.1 z hz
    cube_pairwiseDisjoint := fun n ↦ (hQ_props n).2.2.1
    iUnion_cube := fun n ↦ (hQ_props n).2.2.2
    cube_subset_parent := fun n z _ ↦ by
      rw [hQ_succ]
      exact inter_subset_left
    ball_inter_subset_cube := fun n z hz y hy ↦ by
      have hyE : y ∈ ⋃ z' ∈ centers n, Q n z' := by
        rw [(hQ_props n).2.2.2]
        exact hy.2
      rcases mem_iUnion₂.mp hyE with ⟨z', hz', hyQ⟩
      by_cases hzz' : z = z'
      · rwa [hzz']
      · exfalso
        have hy_ball : y ∈ ball z ((1 / 3 : ℝ) * r n) := by
          simpa [r, mul_assoc] using hy.1
        exact Set.disjoint_left.mp (hdisj_ball_F n hz hz' hzz') hy_ball ((hQ_props n).1 z' hz' hyQ)
    cube_subset_ball := fun n z hz ↦ by
      have h := ((hQ_props n).1 z hz).trans (hF_sub_ball n z)
      simpa [r, mul_assoc] using h
  }, rfl, rfl, rfl, rfl⟩

end Existence

section Witnesses

/-- Concrete witness: the compact unit interval `[0, 1] ⊆ ℝ` admits a dyadic cube tree with
`scaleRatio = 1 / 8`, `baseScale = 2`, `innerConst = 1 / 3`, and `outerConst = 2`. -/
theorem exists_dyadicCubeTree_Icc_real :
    ∃ T : DyadicCubeTree (Set.Icc (0 : ℝ) 1),
      T.scaleRatio = 1 / 8 ∧ T.baseScale = 2 ∧ T.innerConst = 1 / 3 ∧ T.outerConst = 2 := by
  have hborel : MeasurableSet[borel ℝ] (Set.Icc (0 : ℝ) 1) := by
    let _m : MeasurableSpace ℝ := borel ℝ
    have _inst : OpensMeasurableSpace ℝ := ⟨le_rfl⟩
    exact isClosed_Icc.measurableSet
  have hnt : (Set.Icc (0 : ℝ) 1).Nontrivial :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩
  obtain ⟨T, hratio, hbase, hinner, houter⟩ :=
    exists_dyadicCubeTree hborel inferInstance hnt (isBounded_Icc (0 : ℝ) 1)
  have hdiam : Metric.diam (Set.Icc (0 : ℝ) 1) = 1 := by
    simpa using Real.diam_Icc (zero_le_one : (0 : ℝ) ≤ 1)
  exact ⟨T, hratio, by rw [hbase, hdiam, mul_one], hinner, houter⟩

end Witnesses

end Metric
