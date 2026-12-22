/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.SubadditiveOptimization.Basic
public import TauCeti.Analysis.Holder.Normed

/-!
# Bousch's Coboundary Lemma for Rectifiable Amphidynamical Systems

This module develops snowflake metrics $d^\alpha$ ($\alpha \in (0, 1]$), rectifiable
amphidynamical systems in the sense of Bousch (2011), and Bousch's (under standard Lean axioms)
Mañé--Conze--Guivarc'h
coboundary lemma in both general amphidynamical form and dynamical Lipschitz / $\alpha$-Hölder
form on compact metric spaces.

1. **Snowflake metric (`Dynamics.Snowflake`)**: type synonym carrying the $\alpha$-snowflake
   metric $d_\alpha(x, y) = d(x, y)^\alpha$ for $\alpha \in (0, 1]$, homeomorphism
   `Dynamics.snowflakeHomeomorph : Snowflake α X ≃ₜ X`, compactness transfer, and the exact
   equivalence `Dynamics.lipschitzWith_snowflake_iff_holderWith` between Lipschitz maps on
   `Snowflake α X` and `HolderWith` maps on `X`.
2. **Rectifiable amphidynamical systems (`Dynamics.IsRectifiableWith`)**: Bousch's
   $L$-rectifiability predicate for continuous maps $\partial_0, \partial_1 : X_1 \to X_0$
   ($0 < L \le \infty$) and the $L$-separation packing bound `Dynamics.maxSeparatedCard`.
3. **Bousch's amphidynamical coboundary theorem**
   (`Dynamics.exists_coboundary_of_isRectifiableWith`): if $(X_0, d_0)$ and $(X_1, d_1)$ are
   compact nonempty metric spaces and $(\partial_0, \partial_1)$ is $L$-rectifiable, then any
   $M$-Lipschitz $u : X_1 \to \mathbb{R}$ with nonnegative sums along all closed cycles admits a
   $C$-Lipschitz potential $v : X_0 \to \mathbb{R}$ with
   $C = (2N - 1)\max\{M, \sup(-u)/L\}$ and $u + v \circ \partial_1 - v \circ \partial_0 \ge 0$.
4. **Dynamical Lipschitz and Hölder Mañé lemmas**: uniform-constant coboundary theorems for
   $T$-invariant probability measures under both 1-step $(\mathrm{id}, T)$ and iterate
   $(T^{-m}, T^m)$ rectifiability, including the $\beta$-shifted MCGBP form
   `Dynamics.exists_coboundary_holder_sub_minErgodicAvg`.
5. **Non-vacuity and sharpness witnesses**: nontrivial coboundary witness on `{0, 1} ⊂ ℝ` under
   swap, continuous `1`-rectifiable full tent map on `[0, 1]` exercising nonzero jumps, negative
   rectifiability witness for `(id, id)` on `[0, 1]`, and general impossibility for $u \equiv -1$.

## Main declarations

* `Dynamics.Snowflake`, `Dynamics.toSnowflake`, `Dynamics.snowflakeEquiv`,
  `Dynamics.snowflakeHomeomorph`, `Dynamics.lipschitzWith_snowflake_iff_holderWith`,
  `Dynamics.snowflakeMap`.
* `Dynamics.IsRectifiableWith`, `Dynamics.isRectifiableWith_mono`, `Dynamics.IsSeparatedSet`,
  `Dynamics.maxSeparatedCard`, `Dynamics.one_le_maxSeparatedCard`,
  `Dynamics.card_le_maxSeparatedCard`.
* `Dynamics.exists_coboundary_of_isRectifiableWith`,
  `Dynamics.exists_coboundary_lipschitz_of_isRectifiableWith`,
  `Dynamics.minErgodicAvg`, `Dynamics.minErgodicAvg_def`, `Dynamics.minErgodicAvg_le_integral`,
  `Dynamics.exists_coboundary_lipschitz_sub_minErgodicAvg`,
  `Dynamics.exists_coboundary_lipschitz_of_isRectifiableWith_symm_iterate`,
  `Dynamics.exists_coboundary_holder_of_isRectifiableWith`,
  `Dynamics.exists_coboundary_holder_sub_minErgodicAvg`.
* `Dynamics.exists_nontrivial_rectifiable_coboundary_two_point`,
  `Dynamics.exists_continuous_isRectifiableWith_Icc_nonzero_jump`,
  `Dynamics.not_isRectifiableWith_id_id_Icc`,
  `Dynamics.not_exists_bounded_coboundary_const_neg_one`.

## References

* Wen Huang, Zeng Lian, Xiao Ma, Leiye Xu, Yiwei Zhang, *Ergodic optimization theory for a class
  of typical maps*, arXiv:1904.01915 (2019) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Dynamics

/-! ### 1. Snowflake Metric Space -/

section Snowflake

/-- Type synonym for a metric space `X` equipped with the `α`-snowflake metric
`dist x y = dist x.ofSnowflake y.ofSnowflake ^ (α : ℝ)` for `0 < α ≤ 1`. -/
@[ext]
structure Snowflake (α : ℝ≥0) (X : Type*) where
  /-- Unwrap an element of `Snowflake α X` to the underlying space `X`. -/
  ofSnowflake : X

/-- Wrap an element of `X` into `Snowflake α X`. -/
def toSnowflake {α : ℝ≥0} {X : Type*} (x : X) : Snowflake α X := ⟨x⟩

lemma toSnowflake_def {α : ℝ≥0} {X : Type*} (x : X) : toSnowflake (α := α) x = ⟨x⟩ := rfl

@[simp, grind =] lemma ofSnowflake_toSnowflake {α : ℝ≥0} {X : Type*} (x : X) :
    (toSnowflake (α := α) x).ofSnowflake = x := rfl

@[simp, grind =] lemma toSnowflake_ofSnowflake {α : ℝ≥0} {X : Type*} (x : Snowflake α X) :
    toSnowflake x.ofSnowflake = x := rfl

/-- Canonical bijection `Snowflake α X ≃ X`. -/
def snowflakeEquiv (α : ℝ≥0) (X : Type*) : Snowflake α X ≃ X :=
  ⟨Snowflake.ofSnowflake, toSnowflake, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] lemma snowflakeEquiv_apply (α : ℝ≥0) {X : Type*} (x : Snowflake α X) :
    snowflakeEquiv α X x = x.ofSnowflake := rfl

@[simp] lemma snowflakeEquiv_symm_apply (α : ℝ≥0) {X : Type*} (x : X) :
    (snowflakeEquiv α X).symm x = toSnowflake x := rfl

/-- `Nonempty` instance inherited by `Snowflake α X`. -/
instance instNonemptySnowflake {α : ℝ≥0} {X : Type*} [Nonempty X] : Nonempty (Snowflake α X) :=
  ⟨toSnowflake (Classical.arbitrary X)⟩

/-- Construct `MetricSpace (Snowflake α X)` with `d_α(x, y) = d(x, y)^α` for `0 < α ≤ 1`. -/
@[instance_reducible]
noncomputable def snowflakeMetricSpace {X : Type*} [MetricSpace X] {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) : MetricSpace (Snowflake α X) where
  dist x y := dist x.ofSnowflake y.ofSnowflake ^ (α : ℝ)
  dist_self x := by rw [dist_self, Real.zero_rpow (NNReal.coe_pos.mpr hα₀).ne']
  dist_comm _ _ := by rw [dist_comm]
  dist_triangle _ _ _ :=
    (Real.rpow_le_rpow dist_nonneg (dist_triangle _ _ _) α.coe_nonneg).trans
      (Real.rpow_add_le_add_rpow dist_nonneg dist_nonneg α.coe_nonneg hα₁)
  eq_of_dist_eq_zero h := Snowflake.ext <| dist_eq_zero.mp
    ((Real.rpow_eq_zero dist_nonneg (NNReal.coe_pos.mpr hα₀).ne').mp h)

/-- Canonical `MetricSpace (Snowflake α X)` instance for `0 < α ≤ 1`. -/
noncomputable instance instMetricSpaceSnowflake {X : Type*} [MetricSpace X] {α : ℝ≥0}
    [hα₀ : Fact (0 < α)] [hα₁ : Fact (α ≤ 1)] : MetricSpace (Snowflake α X) :=
  snowflakeMetricSpace hα₀.out hα₁.out

section SnowflakeMetricAPI
variable {X Y : Type*} [MetricSpace X] {α : ℝ≥0} [hα₀ : Fact (0 < α)] [hα₁ : Fact (α ≤ 1)]

@[simp, grind =] theorem dist_snowflake (x y : Snowflake α X) :
    dist x y = dist x.ofSnowflake y.ofSnowflake ^ (α : ℝ) := rfl

/-- Extended distance in `Snowflake α X` is `edist x.ofSnowflake y.ofSnowflake ^ (α : ℝ)`. -/
theorem edist_snowflake (x y : Snowflake α X) :
    edist x y = edist x.ofSnowflake y.ofSnowflake ^ (α : ℝ) := by
  rw [edist_dist, edist_dist, dist_snowflake,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

/-- Canonical homeomorphism `Snowflake α X ≃ₜ X` for `0 < α ≤ 1`. -/
noncomputable def snowflakeHomeomorph : Snowflake α X ≃ₜ X where
  toEquiv := snowflakeEquiv α X
  continuous_toFun := Metric.continuous_iff.mpr fun x ε hε ↦ by
    have hα : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀.out
    refine ⟨ε ^ (α : ℝ), Real.rpow_pos_of_pos hε _, fun y hy ↦ ?_⟩
    rw [dist_snowflake] at hy
    calc dist y.ofSnowflake x.ofSnowflake
        = (dist y.ofSnowflake x.ofSnowflake ^ (α : ℝ)) ^ (α : ℝ)⁻¹ := by
          rw [← Real.rpow_mul dist_nonneg, mul_inv_cancel₀ hα.ne', Real.rpow_one]
      _ < (ε ^ (α : ℝ)) ^ (α : ℝ)⁻¹ := Real.rpow_lt_rpow (by positivity) hy (inv_pos.mpr hα)
      _ = ε := by rw [← Real.rpow_mul hε.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]
  continuous_invFun := Metric.continuous_iff.mpr fun x ε hε ↦ by
    have hα : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.mpr hα₀.out
    refine ⟨ε ^ (α : ℝ)⁻¹, Real.rpow_pos_of_pos hε _, fun y hy ↦ ?_⟩
    exact (Real.rpow_lt_rpow dist_nonneg hy hα).trans_eq
      (by rw [← Real.rpow_mul hε.le, inv_mul_cancel₀ hα.ne', Real.rpow_one])

@[simp] lemma snowflakeHomeomorph_apply (x : Snowflake α X) :
    snowflakeHomeomorph (α := α) x = x.ofSnowflake := rfl

@[simp] lemma snowflakeHomeomorph_symm_apply (x : X) :
    (snowflakeHomeomorph (α := α) (X := X)).symm x = toSnowflake x := rfl

/-- `CompactSpace` instance inherited by `Snowflake α X`. -/
instance instCompactSpaceSnowflake [CompactSpace X] : CompactSpace (Snowflake α X) :=
  (snowflakeHomeomorph (α := α) (X := X)).symm.compactSpace

/-- Borel `MeasurableSpace` instance on `Snowflake α X`. -/
noncomputable instance instMeasurableSpaceSnowflake : MeasurableSpace (Snowflake α X) := borel _

/-- `BorelSpace` instance on `Snowflake α X`. -/
instance instBorelSpaceSnowflake : BorelSpace (Snowflake α X) := ⟨rfl⟩

/-- `f : X → Y` is `α`-Hölder with constant `K` iff `f ∘ Snowflake.ofSnowflake` is `K`-Lipschitz. -/
theorem lipschitzWith_snowflake_iff_holderWith [PseudoEMetricSpace Y] {K : ℝ≥0} {f : X → Y} :
    LipschitzWith K (f ∘ (Snowflake.ofSnowflake : Snowflake α X → X)) ↔ HolderWith K α f := by
  simp only [LipschitzWith, HolderWith, Function.comp_apply]
  exact ⟨fun h x y ↦ by simpa [edist_snowflake] using h (toSnowflake x) (toSnowflake y),
    fun h x y ↦ by simpa [edist_snowflake] using h x.ofSnowflake y.ofSnowflake⟩

/-- Lift a map `f : X → Y` to `Snowflake α X → Snowflake α Y`. -/
def snowflakeMap (α : ℝ≥0) {X Y : Type*} (f : X → Y) : Snowflake α X → Snowflake α Y :=
  fun x ↦ toSnowflake (f x.ofSnowflake)

@[simp, grind =] lemma snowflakeMap_apply (α : ℝ≥0) {X Y : Type*} (f : X → Y)
    (x : Snowflake α X) : snowflakeMap α f x = toSnowflake (f x.ofSnowflake) := rfl

@[simp] lemma snowflakeMap_iterate (α : ℝ≥0) {X : Type*} (f : X → X) (n : ℕ)
    (x : Snowflake α X) : (snowflakeMap α f)^[n] x = toSnowflake (f^[n] x.ofSnowflake) := by
  induction n generalizing x <;> simp [Function.iterate_succ_apply, *]

/-- Lifting a continuous map `f : X → Y` via `snowflakeMap α f` preserves continuity. -/
theorem continuous_snowflakeMap [MetricSpace Y] {f : X → Y} (hf : Continuous f) :
    Continuous (snowflakeMap α f) :=
  (snowflakeHomeomorph (α := α)).symm.continuous.comp
    (hf.comp (snowflakeHomeomorph (α := α)).continuous)

/-- An `L`-Lipschitz map `f : X → Y` lifts to an `L ^ (α : ℝ)`-Lipschitz `snowflakeMap α f`. -/
theorem lipschitzWith_snowflakeMap [MetricSpace Y] {f : X → Y} {L : ℝ≥0}
    (hf : LipschitzWith L f) : LipschitzWith (L ^ (α : ℝ)) (snowflakeMap α f) := fun x y ↦ by
  simp only [snowflakeMap_apply, edist_snowflake, ofSnowflake_toSnowflake]
  calc edist (f x.ofSnowflake) (f y.ofSnowflake) ^ (α : ℝ)
      ≤ ((L : ℝ≥0∞) * edist x.ofSnowflake y.ofSnowflake) ^ (α : ℝ) :=
        ENNReal.rpow_le_rpow (hf x.ofSnowflake y.ofSnowflake) α.coe_nonneg
    _ = ((L ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) * edist x.ofSnowflake y.ofSnowflake ^ (α : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ α.coe_nonneg, ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg]

end SnowflakeMetricAPI
end Snowflake

/-! ### 2. Rectifiable Amphidynamical Systems and Separation Packing -/

section Rectifiable

/-- An amphidynamical system `X₀ ←d0-- X₁ --d1→ X₀` is `L`-rectifiable (`0 < L ≤ ∞`) if for every
pair `x, y : X₁` with `edist (d1 x) (d0 y) < L`, there exist `x', y' : X₁` satisfying
`d1 x' = d0 y'` and
`dist x x' + dist y y' + dist (d0 x) (d0 x') + dist (d1 y) (d1 y') ≤ dist (d1 x) (d0 y)`. -/
def IsRectifiableWith {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    (L : ℝ≥0∞) (d0 d1 : X₁ → X₀) : Prop :=
  ∀ x y : X₁, edist (d1 x) (d0 y) < L →
    ∃ x' y' : X₁, d1 x' = d0 y' ∧
      dist x x' + dist y y' + dist (d0 x) (d0 x') + dist (d1 y) (d1 y') ≤ dist (d1 x) (d0 y)

lemma isRectifiableWith_def {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    (L : ℝ≥0∞) (d0 d1 : X₁ → X₀) :
    IsRectifiableWith L d0 d1 = (∀ x y : X₁, edist (d1 x) (d0 y) < L →
      ∃ x' y' : X₁, d1 x' = d0 y' ∧
        dist x x' + dist y y' + dist (d0 x) (d0 x') + dist (d1 y) (d1 y') ≤
          dist (d1 x) (d0 y)) := rfl

@[simp, grind =] lemma isRectifiableWith_iff {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    {L : ℝ≥0∞} {d0 d1 : X₁ → X₀} :
    IsRectifiableWith L d0 d1 ↔ ∀ x y : X₁, edist (d1 x) (d0 y) < L →
      ∃ x' y' : X₁, d1 x' = d0 y' ∧
        dist x x' + dist y y' + dist (d0 x) (d0 x') + dist (d1 y) (d1 y') ≤
          dist (d1 x) (d0 y) := Iff.rfl

/-- `IsRectifiableWith` is antitone in the threshold `L`. -/
theorem isRectifiableWith_mono {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    {L L' : ℝ≥0∞} (hLL' : L' ≤ L) {d0 d1 : X₁ → X₀} (h : IsRectifiableWith L d0 d1) :
    IsRectifiableWith L' d0 d1 := fun x y hxy ↦ h x y (lt_of_lt_of_le hxy hLL')

/-- A finite subset `S : Finset X₀` is `L`-separated if all distinct points have `L ≤ edist a b`. -/
def IsSeparatedSet {X₀ : Type*} [MetricSpace X₀] (L : ℝ≥0∞) (S : Finset X₀) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → L ≤ edist a b

lemma isSeparatedSet_def {X₀ : Type*} [MetricSpace X₀] (L : ℝ≥0∞) (S : Finset X₀) :
    IsSeparatedSet L S = (∀ a ∈ S, ∀ b ∈ S, a ≠ b → L ≤ edist a b) := rfl

@[simp, grind =] lemma isSeparatedSet_iff {X₀ : Type*} [MetricSpace X₀] {L : ℝ≥0∞}
    {S : Finset X₀} : IsSeparatedSet L S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → L ≤ edist a b := Iff.rfl

private lemma isSeparatedSet_insert {X₀ : Type*} [MetricSpace X₀] [DecidableEq X₀]
    {L : ℝ≥0∞} {S : Finset X₀} {a : X₀} (hS : IsSeparatedSet L S) (ha : ∀ b ∈ S, L ≤ edist a b) :
    IsSeparatedSet L (insert a S) := fun x hx y hy hxy ↦ by
  simp only [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact ha y hy
  · exact (ha x hx).trans_eq (edist_comm _ _)
  · exact hS x hx y hy hxy

/-- Maximum cardinality of an `L`-separated finite subset of `X₀`. -/
noncomputable def maxSeparatedCard (X₀ : Type*) [MetricSpace X₀] (L : ℝ≥0∞) : ℕ :=
  sSup {n : ℕ | ∃ S : Finset X₀, IsSeparatedSet L S ∧ S.card = n}

private lemma bddAbove_card_isSeparatedSet {X₀ : Type*} [MetricSpace X₀] [CompactSpace X₀]
    {L : ℝ≥0∞} (hL : 0 < L) :
    BddAbove {n : ℕ | ∃ S : Finset X₀, IsSeparatedSet L S ∧ S.card = n} := by
  classical
  rcases eq_or_ne L ⊤ with rfl | hL_top
  · refine ⟨1, ?_⟩; rintro _ ⟨S, hS, rfl⟩; by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    exact (edist_lt_top a b).not_ge (hS a ha b hb hab)
  · have hL_pos : 0 < L.toReal := ENNReal.toReal_pos hL.ne' hL_top
    obtain ⟨t, hcov⟩ := isCompact_univ.elim_finite_subcover
      (fun x : X₀ ↦ Metric.ball x (L.toReal / 2)) (fun _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hL_pos)⟩)
    have hmem : ∀ a : X₀, ∃ c ∈ t, a ∈ Metric.ball c (L.toReal / 2) := fun a ↦ by
      simpa only [Set.mem_iUnion, exists_prop] using hcov (Set.mem_univ a)
    choose f hft hfb using hmem
    refine ⟨t.card, ?_⟩; rintro _ ⟨S, hS, rfl⟩
    refine Finset.card_le_card_of_injOn f (fun a _ ↦ hft a) fun a ha b hb heq ↦ ?_
    by_contra hab
    have hdist : dist a b < L.toReal := by
      have h1 := Metric.mem_ball.mp (hfb a); have h2 := Metric.mem_ball.mp (hfb b)
      rw [← heq, dist_comm b (f a)] at h2; linarith [dist_triangle a (f a) b]
    rw [← ENNReal.ofReal_toReal hL_top] at hS
    exact ((ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hdist).not_ge
      ((edist_dist a b).symm ▸ hS a ha b hb hab)

/-- For `0 < L` on a nonempty compact space `X₀`, `1 ≤ maxSeparatedCard X₀ L`. -/
theorem one_le_maxSeparatedCard (X₀ : Type*) [MetricSpace X₀] [CompactSpace X₀] [Nonempty X₀]
    {L : ℝ≥0∞} (hL : 0 < L) : 1 ≤ maxSeparatedCard X₀ L :=
  le_csSup (bddAbove_card_isSeparatedSet hL) ⟨{Classical.arbitrary X₀},
    fun _ ha _ hb hab ↦ by
      simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab,
    Finset.card_singleton _⟩

/-- Every `L`-separated finset in compact `X₀` (`0 < L`) has card `≤ maxSeparatedCard X₀ L`. -/
theorem card_le_maxSeparatedCard {X₀ : Type*} [MetricSpace X₀] [CompactSpace X₀]
    {L : ℝ≥0∞} (hL : 0 < L) {S : Finset X₀} (hS : IsSeparatedSet L S) :
    S.card ≤ maxSeparatedCard X₀ L := le_csSup (bddAbove_card_isSeparatedSet hL) ⟨S, hS, rfl⟩

/-- On a nonempty compact metric space `X₀`, `maxSeparatedCard X₀ ⊤ = 1`. -/
theorem maxSeparatedCard_top (X₀ : Type*) [MetricSpace X₀] [CompactSpace X₀] [Nonempty X₀] :
    maxSeparatedCard X₀ ⊤ = 1 :=
  le_antisymm (csSup_le ⟨1, {Classical.arbitrary X₀},
      fun _ ha _ hb hab ↦ by
        simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hab,
      Finset.card_singleton _⟩
      fun _ ⟨S, hS, hn⟩ ↦ hn ▸ by
        by_contra! hgt; obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        exact (edist_lt_top a b).not_ge (hS a ha b hb hab))
    (one_le_maxSeparatedCard X₀ ENNReal.zero_lt_top)

/-- On compact `X₀` with `0 < L` and `maxSeparatedCard X₀ L = 1`, `edist a b < L` for all `a, b`. -/
theorem edist_lt_of_maxSeparatedCard_eq_one {X₀ : Type*} [MetricSpace X₀] [CompactSpace X₀]
    {L : ℝ≥0∞} (hL : 0 < L) (hN : maxSeparatedCard X₀ L = 1) (a b : X₀) : edist a b < L := by
  classical
  by_contra! hge
  have hab : a ≠ b := fun h ↦ hL.ne' <| by simpa [h] using hge
  have hsep : IsSeparatedSet L ({a, b} : Finset X₀) := isSeparatedSet_insert
    (fun _ hx _ hy hxy ↦ by
      simp only [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy)
    fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ hge
  have hle := card_le_maxSeparatedCard hL hsep; rw [Finset.card_pair hab, hN] at hle; omega

end Rectifiable

/-! ### 3. Bousch's Amphidynamical Coboundary Theorem -/

section BouschAmphidynamical

private noncomputable def cycJump {X₀ X₁ : Type*} [MetricSpace X₀] (d0 d1 : X₁ → X₀)
    {k : ℕ} [NeZero k] (x : Fin k → X₁) : ℝ :=
  ∑ i : Fin k, dist (d1 (x i)) (d0 (x (i + 1)))

private lemma dist_le_cycJump {X₀ X₁ : Type*} [MetricSpace X₀] (d0 d1 : X₁ → X₀)
    {k : ℕ} [NeZero k] (x : Fin k → X₁) (i : Fin k) :
    dist (d1 (x i)) (d0 (x (i + 1))) ≤ cycJump d0 d1 x :=
  Finset.single_le_sum (fun j _ ↦ dist_nonneg (x := d1 (x j)) (y := d0 (x (j + 1))))
    (Finset.mem_univ i)

private lemma continuous_cycJump {X₀ X₁ : Type*} [MetricSpace X₀] [TopologicalSpace X₁]
    {d0 d1 : X₁ → X₀} (hd0 : Continuous d0) (hd1 : Continuous d1) {k : ℕ} [NeZero k] :
    Continuous (cycJump d0 d1 (k := k)) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    (hd1.comp (continuous_apply i)).dist (hd0.comp (continuous_apply (i + 1)))

private lemma fin_ne_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) : i ≠ i + 1 := fun h ↦ by
  have h1 := congrArg Fin.val h.symm
  have h_one : (1 : Fin k).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < k)]
  simp only [Fin.val_add, h_one] at h1
  rcases Nat.lt_or_ge (i.val + 1) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at h1; omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self] at h1; omega

private lemma sum_range_add_eq_sum_Ico (f : ℕ → ℝ) (s len : ℕ) :
    ∑ t ∈ Finset.range len, f (s + t) = ∑ t ∈ Finset.Ico s (s + len), f t := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_add f, zero_add, add_comm len s]

private lemma cycJump_update_rectifiable {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    {L : ℝ≥0∞} {d0 d1 : X₁ → X₀} (hrect : IsRectifiableWith L d0 d1)
    {k : ℕ} [NeZero k] (hk : 2 ≤ k) (z : Fin k → X₁) (i : Fin k)
    (hed : edist (d1 (z i)) (d0 (z (i + 1))) < L) :
    ∃ z' : Fin k → X₁, (∀ j, j ≠ i → j ≠ i + 1 → z' j = z j) ∧
      d1 (z' i) = d0 (z' (i + 1)) ∧
      cycJump d0 d1 z' - cycJump d0 d1 z ≤
        -(dist (z i) (z' i) + dist (z (i + 1)) (z' (i + 1))) := by
  obtain ⟨x', y', heq', hrect_ineq⟩ := hrect (z i) (z (i + 1)) hed
  have hii1 : i ≠ i + 1 := fin_ne_add_one hk i
  let z' : Fin k → X₁ := Function.update (Function.update z i x') (i + 1) y'
  have hz'i : z' i = x' := by simp [z', hii1]
  have hz'i1 : z' (i + 1) = y' := by simp [z']
  have hz'o : ∀ j, j ≠ i → j ≠ i + 1 → z' j = z j := fun j h1 h2 ↦ by simp [z', h1, h2]
  have hjump : cycJump d0 d1 z' - cycJump d0 d1 z ≤
      dist (d0 (z i)) (d0 x') + dist (d1 (z (i + 1))) (d1 y') -
        dist (d1 (z i)) (d0 (z (i + 1))) := by
    calc cycJump d0 d1 z' - cycJump d0 d1 z
        = ∑ j : Fin k, (dist (d1 (z' j)) (d0 (z' (j + 1))) -
            dist (d1 (z j)) (d0 (z (j + 1)))) := by simp [cycJump, Finset.sum_sub_distrib]
      _ ≤ ∑ j : Fin k, ((if j = i + 1 then dist (d1 (z (i + 1))) (d1 y') else 0) +
            (if j = i - 1 then dist (d0 (z i)) (d0 x') else 0) -
            (if j = i then dist (d1 (z i)) (d0 (z (i + 1))) else 0)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j = i
          · rw [hj]; simp only [hz'i, hz'i1, heq', dist_self, zero_sub, hii1, ↓reduceIte]
            have hne : i ≠ i - 1 := fun h ↦ hii1 (eq_add_of_sub_eq h.symm)
            simp only [hne, ↓reduceIte]; linarith [dist_nonneg (x := d0 (z i)) (y := d0 x')]
          · have hj1 : j + 1 ≠ i + 1 := fun h ↦ hj (add_right_cancel h)
            have h1 : dist (d1 (z' j)) (d1 (z j)) =
                if j = i + 1 then dist (d1 (z (i + 1))) (d1 y') else 0 := by
              by_cases hji1 : j = i + 1 <;> simp [hji1, hz'i1, hz'o j hj, dist_comm]
            have h2 : dist (d0 (z (j + 1))) (d0 (z' (j + 1))) =
                if j = i - 1 then dist (d0 (z i)) (d0 x') else 0 := by
              by_cases hj1i : j = i - 1
              · simp [hj1i, hz'i]
              · simp [hj1i, hz'o (j + 1) (fun h ↦ hj1i (eq_sub_of_add_eq h)) hj1]
            have := dist_triangle4 (d1 (z' j)) (d1 (z j)) (d0 (z (j + 1))) (d0 (z' (j + 1)))
            simp only [hj, ↓reduceIte, sub_zero]; linarith
      _ = dist (d0 (z i)) (d0 x') + dist (d1 (z (i + 1))) (d1 y') -
            dist (d1 (z i)) (d0 (z (i + 1))) := by
          simp [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  exact ⟨z', hz'o, by rw [hz'i, hz'i1, heq'], by rw [hz'i, hz'i1]; linarith⟩

private lemma fin_cycle_rectify_min {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    [CompactSpace X₁] [Nonempty X₁] {L : ℝ≥0∞} {d0 d1 : X₁ → X₀}
    (hd0 : Continuous d0) (hd1 : Continuous d1) (hrect : IsRectifiableWith L d0 d1)
    {k : ℕ} [NeZero k] (hk : 2 ≤ k) {M₀ c : ℝ≥0} (hMc : (M₀ : ℝ) ≤ c)
    {g : Fin k → X₁ → ℝ} (hg : ∀ j : Fin k, LipschitzWith M₀ (g j)) (y : Fin k → X₁) :
    ∃ z : Fin k → X₁,
      (∑ j : Fin k, g j (z j)) + (c : ℝ) * cycJump d0 d1 z ≤
        (∑ j : Fin k, g j (y j)) + (c : ℝ) * cycJump d0 d1 y ∧
      (∀ i : Fin k, d1 (z i) = d0 (z (i + 1)) ∨ L ≤ edist (d1 (z i)) (d0 (z (i + 1)))) := by
  classical
  let F : (Fin k → X₁) → ℝ := fun z ↦ (∑ j : Fin k, g j (z j)) + (c : ℝ) * cycJump d0 d1 z
  have hF_cont : Continuous F :=
    (continuous_finsetSum Finset.univ fun j _ ↦ (hg j).continuous.comp (continuous_apply j)).add
      (continuous_const.mul (continuous_cycJump hd0 hd1))
  obtain ⟨z₀, -, hz₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF_cont.continuousOn
  have hM_comp : IsCompact {z | F z = F z₀} :=
    isCompact_univ.of_isClosed_subset (isClosed_eq hF_cont continuous_const) (Set.subset_univ _)
  obtain ⟨z, hz_mem, hz_min⟩ :=
    hM_comp.exists_isMinOn ⟨z₀, rfl⟩ (continuous_cycJump hd0 hd1).continuousOn
  refine ⟨z, ?_, fun i ↦ ?_⟩
  · change F z ≤ F y; rw [show F z = F z₀ from hz_mem]; exact hz₀_min (Set.mem_univ y)
  by_contra hnot; push Not at hnot
  obtain ⟨z', hz'o, hz'eq, hjump⟩ := cycJump_update_rectifiable hrect hk z i hnot.2
  have hii1 : i ≠ i + 1 := fin_ne_add_one hk i
  have hglip : ∀ j : Fin k, g j (z' j) - g j (z j) ≤ (M₀ : ℝ) * dist (z j) (z' j) := fun j ↦
    ((le_abs_self _).trans_eq (Real.dist_eq _ _).symm).trans
      (by simpa [dist_comm] using (hg j).dist_le_mul (z' j) (z j))
  have hg_sub : (∑ j : Fin k, g j (z' j)) - (∑ j : Fin k, g j (z j)) ≤
      (M₀ : ℝ) * (dist (z i) (z' i) + dist (z (i + 1)) (z' (i + 1))) := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ j : Fin k, (g j (z' j) - g j (z j))
        ≤ ∑ j : Fin k, ((if j = i then (M₀ : ℝ) * dist (z i) (z' i) else 0) +
            (if j = i + 1 then (M₀ : ℝ) * dist (z (i + 1)) (z' (i + 1)) else 0)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j = i
          · rw [hj]; simp [hii1, hglip i]
          · by_cases hj1 : j = i + 1
            · rw [hj1]; simp [hii1.symm, hglip (i + 1)]
            · simp [hz'o j hj hj1, hj, hj1]
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hF_le : F z' ≤ F z := by
    have := mul_le_mul_of_nonneg_left hjump c.coe_nonneg
    have := mul_le_mul_of_nonneg_right hMc
      (add_nonneg (dist_nonneg (x := z i) (y := z' i))
        (dist_nonneg (x := z (i + 1)) (y := z' (i + 1))))
    change (∑ j, g j (z' j)) + (c : ℝ) * cycJump d0 d1 z' ≤
      (∑ j, g j (z j)) + (c : ℝ) * cycJump d0 d1 z; linarith
  have hF_eq : F z' = F z :=
    le_antisymm hF_le ((show F z = F z₀ from hz_mem) ▸ hz₀_min (Set.mem_univ z'))
  have hJ_le : cycJump d0 d1 z ≤ cycJump d0 d1 z' := hz_min (hF_eq.trans hz_mem)
  have hzx : z' i = z i := (dist_eq_zero.mp (by
    linarith [dist_nonneg (x := z i) (y := z' i),
      dist_nonneg (x := z (i + 1)) (y := z' (i + 1))])).symm
  have hzy : z' (i + 1) = z (i + 1) := (dist_eq_zero.mp (by
    linarith [dist_nonneg (x := z i) (y := z' i),
      dist_nonneg (x := z (i + 1)) (y := z' (i + 1))])).symm
  exact hnot.1 (by rw [← hzx, ← hzy, hz'eq])

private lemma closing_lemma {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    [CompactSpace X₁] [Nonempty X₁] {L : ℝ≥0∞} {d0 d1 : X₁ → X₀}
    (hd0 : Continuous d0) (hd1 : Continuous d1) (hrect : IsRectifiableWith L d0 d1)
    {M : ℝ≥0} {u : X₁ → ℝ} (hu : LipschitzWith M u)
    (hcyc : ∀ (n : ℕ) [NeZero n] (x : Fin n → X₁),
      (∀ i : Fin n, d1 (x i) = d0 (x (i + 1))) → 0 ≤ ∑ i : Fin n, u (x i))
    {k : ℕ} [NeZero k] (hk : 2 ≤ k) (y : Fin k → X₁) (hL_top : L ≠ ⊤)
    (hJ : cycJump d0 d1 y < L.toReal) :
    0 ≤ (∑ i : Fin k, u (y i)) + (M : ℝ) * cycJump d0 d1 y := by
  have hg : ∀ j : Fin k, LipschitzWith 1 (fun w : X₁ ↦ dist (y j) w) := fun j ↦
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm (y j)] using
        abs_dist_sub_le a b (y j)
  obtain ⟨z, hle, hdic⟩ := fin_cycle_rectify_min hd0 hd1 hrect hk
    (M₀ := (1 : ℝ≥0)) (c := (1 : ℝ≥0)) (le_refl (1 : ℝ)) hg y
  simp only [dist_self, Finset.sum_const_zero, zero_add, NNReal.coe_one, one_mul] at hle
  have hzero : ∀ i : Fin k, d1 (z i) = d0 (z (i + 1)) := fun i ↦
    (hdic i).resolve_right fun hL_ed ↦ by
      have h1 : cycJump d0 d1 z ≤ cycJump d0 d1 y := by
        have : 0 ≤ ∑ j : Fin k, dist (y j) (z j) := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
        linarith
      rw [edist_dist, ← ENNReal.ofReal_toReal hL_top] at hL_ed
      have := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hL_ed
      linarith [dist_le_cycJump d0 d1 z i]
  have hJz : cycJump d0 d1 z = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, dist_self]
  have hdiff : ∑ i : Fin k, (u (z i) - u (y i)) ≤ (M : ℝ) * cycJump d0 d1 y := by
    calc ∑ i : Fin k, (u (z i) - u (y i))
        ≤ ∑ i : Fin k, (M : ℝ) * dist (z i) (y i) := Finset.sum_le_sum fun i _ ↦
          ((le_abs_self _).trans_eq (Real.dist_eq _ _).symm).trans (hu.dist_le_mul (z i) (y i))
      _ = (M : ℝ) * ∑ i : Fin k, dist (y i) (z i) := by
          rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ dist_comm _ _
      _ ≤ (M : ℝ) * cycJump d0 d1 y :=
          mul_le_mul_of_nonneg_left (by linarith [hle, hJz]) M.coe_nonneg
  rw [Finset.sum_sub_distrib] at hdiff; linarith [hcyc k z hzero]

private lemma exact_segment_sum_lower_bound {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    [CompactSpace X₀] [CompactSpace X₁] [Nonempty X₁]
    {L : ℝ≥0∞} (hL : 0 < L) (hL_top : L ≠ ⊤) {d0 d1 : X₁ → X₀}
    (hd0 : Continuous d0) (hd1 : Continuous d1) (hrect : IsRectifiableWith L d0 d1)
    {M : ℝ≥0} {u : X₁ → ℝ} (hu : LipschitzWith M u)
    (hcyc : ∀ (n : ℕ) [NeZero n] (x : Fin n → X₁),
      (∀ i : Fin n, d1 (x i) = d0 (x (i + 1))) → 0 ≤ ∑ i : Fin n, u (x i))
    {A : ℝ} (hMA : (M : ℝ) ≤ A) (huA : ∀ x : X₁, -u x ≤ A * L.toReal)
    {n : ℕ} (hn : 1 ≤ n) (x : ℕ → X₁) (hchain : ∀ t, t + 1 < n → d1 (x t) = d0 (x (t + 1))) :
    -((2 * maxSeparatedCard X₀ L - 1 : ℕ) : ℝ) * (A * L.toReal) ≤
      ∑ t ∈ Finset.range n, u (x t) := by
  classical
  have hL_pos : 0 < L.toReal := ENNReal.toReal_pos hL.ne' hL_top
  have hAL_nn : 0 ≤ A * L.toReal := mul_nonneg (le_trans M.coe_nonneg hMA) hL_pos.le
  let N := maxSeparatedCard X₀ L
  let z : ℕ → X₀ := fun t ↦ if t < n then d0 (x t) else d1 (x (n - 1))
  have hz_start : ∀ t, t < n → z t = d0 (x t) := fun t ht ↦ by simp [z, ht]
  have hz_end : ∀ q, 1 ≤ q → q ≤ n → d1 (x (q - 1)) = z q := fun q hq1 hqn ↦ by
    rcases eq_or_lt_of_le hqn with rfl | hlt
    · simp [z]
    · simpa [z, hlt, show q - 1 + 1 = q by omega] using hchain (q - 1) (by omega)
  have hmain : ∀ (d i : ℕ), i < n → n - i = d → ∀ S : Finset X₀,
      IsSeparatedSet L S → (∀ a ∈ S, ∀ t ∈ Finset.Icc i n, L ≤ edist a (z t)) →
      -((2 * (N - S.card) - 1 : ℕ) : ℝ) * (A * L.toReal) ≤ ∑ t ∈ Finset.Ico i n, u (x t) := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi hd S hS_sep hS_far
      let F := (Finset.Icc i n).filter (fun t ↦ dist (z i) (z t) < L.toReal)
      have hiF : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hi.le⟩, by simpa⟩
      let j := F.sup id
      obtain ⟨j', hj'F, hj'max⟩ := Finset.exists_mem_eq_sup F ⟨i, hiF⟩ id
      have hjF : j ∈ F := by change F.sup id ∈ F; rw [hj'max]; exact hj'F
      have hij : i ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjF).1).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hjF).1).2
      have hdist_ij : dist (z i) (z j) < L.toReal := (Finset.mem_filter.mp hjF).2
      have hfar_i : ∀ t ∈ Finset.Icc (j + 1) n, L ≤ edist (z i) (z t) := fun t ht ↦ by
        have htn := (Finset.mem_Icc.mp ht).2; have hjt := (Finset.mem_Icc.mp ht).1
        have hge : L.toReal ≤ dist (z i) (z t) := by
          by_contra! hlt
          have hle := Finset.le_sup (f := id)
            (show t ∈ F from Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, htn⟩, hlt⟩)
          change t ≤ j at hle; omega
        rw [edist_dist, ← ENNReal.ofReal_toReal hL_top]; exact ENNReal.ofReal_le_ofReal hge
      have hzi_not : z i ∉ S := fun hm ↦ hL.ne' <| by
        simpa using hS_far (z i) hm i (Finset.mem_Icc.mpr ⟨le_rfl, hi.le⟩)
      let S' := insert (z i) S
      have hS'_sep := isSeparatedSet_insert hS_sep fun b hb ↦
        (hS_far b hb i (Finset.mem_Icc.mpr ⟨le_rfl, hi.le⟩)).trans_eq (edist_comm _ _)
      have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hzi_not
      have hS'_le : S.card + 1 ≤ N := hS'_card ▸ card_le_maxSeparatedCard hL hS'_sep
      have hblock : -(A * L.toReal) ≤ ∑ t ∈ Finset.Ico i j, u (x t) := by
        rcases eq_or_lt_of_le hij with hij_eq | hij_lt
        · rw [← hij_eq]; simp [hAL_nn]
        · by_cases hj1 : j = i + 1
          · rw [hj1, Nat.Ico_succ_singleton, Finset.sum_singleton]; linarith [huA (x i)]
          · have hk : 2 ≤ j - i := by omega
            let y : Fin (j - i) → X₁ := fun r ↦ x (i + r.val)
            have : NeZero (j - i) := ⟨by omega⟩
            have hy_jump : cycJump d0 d1 y = dist (z j) (z i) := by
              unfold cycJump
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨j - i - 1, by omega⟩)]
              have hrest : ∑ r ∈ Finset.univ.erase ⟨j - i - 1, by omega⟩,
                  dist (d1 (y r)) (d0 (y (r + 1))) = 0 := Finset.sum_eq_zero fun r hr ↦ by
                have hne : r.val ≠ j - i - 1 := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
                have h_one : (1 : Fin (j - i)).val = 1 := by
                  simp [Nat.mod_eq_of_lt (show 1 < j - i by omega)]
                have hr1 : (r + 1).val = r.val + 1 := by
                  rw [Fin.val_add, h_one, Nat.mod_eq_of_lt (show r.val + 1 < j - i by omega)]
                rw [show d1 (y r) = d0 (y (r + 1)) from
                  by simp only [y, hr1, ← add_assoc]; exact hchain (i +
                      r.val) (by omega), dist_self]
              have hlast1 : (⟨j - i - 1, by omega⟩ : Fin (j - i)) + 1 = 0 := by
                ext; simp [Fin.val_add, show j - i - 1 + 1 = j - i by omega]
              have hlast2 : d1 (y ⟨j - i - 1, by omega⟩) = z j := by
                simp only [y, show i + (j - i - 1) = j - 1 by omega]; exact hz_end j (by omega) hjn
              have hlast3 : d0 (y 0) = z i := by
                simp only [y, Fin.val_zero, add_zero]; exact (hz_start i hi).symm
              rw [hrest, add_zero, hlast1, hlast2, hlast3]
            have hcl := closing_lemma hd0 hd1 hrect hu hcyc hk y hL_top
              (by rw [hy_jump, dist_comm]; exact hdist_ij)
            have hsum_eq : ∑ r : Fin (j - i), u (y r) = ∑ t ∈ Finset.Ico i j, u (x t) := by
              rw [Fin.sum_univ_eq_sum_range (fun r ↦ u (x (i + r))) (j - i),
                sum_range_add_eq_sum_Ico (fun t ↦ u (x t)), Nat.add_sub_cancel' hij]
            rw [hsum_eq, hy_jump, dist_comm] at hcl
            have hM_bound : (M : ℝ) * dist (z i) (z j) ≤ A * L.toReal :=
              (mul_le_mul_of_nonneg_right hMA dist_nonneg).trans
                (mul_le_mul_of_nonneg_left hdist_ij.le (le_trans M.coe_nonneg hMA))
            linarith
      rcases eq_or_lt_of_le hjn with hjn_eq | hj_lt
      · have hle : (1 : ℝ) * (A * L.toReal) ≤
            ((2 * (N - S.card) - 1 : ℕ) : ℝ) * (A * L.toReal) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast (by omega : 1 ≤ 2 * (N - S.card) - 1)) hAL_nn
        rw [hjn_eq] at hblock; linarith
      · have hS'_far : ∀ a ∈ S', ∀ t ∈ Finset.Icc (j + 1) n, L ≤ edist a (z t) := fun a ha t ht ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hfar_i t ht
          · exact hS_far a ha t (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp ht).1; omega,
              (Finset.mem_Icc.mp ht).2⟩)
        have hzn_not : z (j + 1) ∉ S' := fun hm ↦ hL.ne' <| by
          simpa using hS'_far (z (j + 1)) hm (j + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hj_lt⟩)
        have hS''_sep := isSeparatedSet_insert hS'_sep fun b hb ↦
          (hS'_far b hb (j + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hj_lt⟩)).trans_eq (edist_comm _ _)
        have hS''_le : S.card + 2 ≤ N := by
          have h1 := card_le_maxSeparatedCard hL hS''_sep
          rwa [Finset.card_insert_of_notMem hzn_not, hS'_card] at h1
        have hsplit : ∑ t ∈ Finset.Ico i n, u (x t) = (∑ t ∈ Finset.Ico i j, u (x t)) +
            u (x j) + ∑ t ∈ Finset.Ico (j + 1) n, u (x t) := by
          rw [← Finset.sum_Ico_consecutive (fun t ↦ u (x t)) hij hjn,
            Finset.sum_eq_sum_Ico_succ_bot hj_lt, add_assoc]
        have htail : -((2 * (N - S'.card) - 1 : ℕ) : ℝ) * (A * L.toReal) ≤
            ∑ t ∈ Finset.Ico (j + 1) n, u (x t) := by
          rcases eq_or_lt_of_le (show j + 1 ≤ n by omega) with hj1_eq | hj1_lt
          · rw [hj1_eq, Finset.Ico_self, Finset.sum_empty]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hAL_nn
          · exact ih (n - (j + 1)) (by omega) (j + 1) hj1_lt rfl S' hS'_sep hS'_far
        have hcast : ((2 * (N - S.card) - 1 : ℕ) : ℝ) =
            2 + ((2 * (N - S'.card) - 1 : ℕ) : ℝ) := by
          rw [hS'_card, show 2 * (N - S.card) - 1 = 2 + (2 * (N - (S.card + 1)) - 1) by omega]
          push_cast; ring
        have huj : -(A * L.toReal) ≤ u (x j) := by linarith [huA (x j)]
        rw [hsplit, neg_mul, hcast]; linarith
  simpa [N] using hmain n 0 (by omega) (Nat.sub_zero n) ∅
    (fun _ h ↦ absurd h (Finset.notMem_empty _)) (fun _ h ↦ absurd h (Finset.notMem_empty _))

private lemma cycCost_nonneg {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    [CompactSpace X₀] [Nonempty X₀] [CompactSpace X₁] [Nonempty X₁]
    {L : ℝ≥0∞} (hL : 0 < L) {d0 d1 : X₁ → X₀}
    (hd0 : Continuous d0) (hd1 : Continuous d1) (hrect : IsRectifiableWith L d0 d1)
    {M : ℝ≥0} {u : X₁ → ℝ} (hu : LipschitzWith M u)
    (hcyc : ∀ (n : ℕ) [NeZero n] (x : Fin n → X₁),
      (∀ i : Fin n, d1 (x i) = d0 (x (i + 1))) → 0 ≤ ∑ i : Fin n, u (x i)) :
    let N := maxSeparatedCard X₀ L
    let negSup := sSup (Set.range fun x : X₁ ↦ -u x)
    let A : ℝ≥0 := max M (negSup * L⁻¹.toReal).toNNReal
    let C : ℝ≥0 := ((2 * N - 1 : ℕ) : ℝ≥0) * A
    ∀ (k : ℕ) [NeZero k] (x : Fin k → X₁),
      0 ≤ (∑ i : Fin k, u (x i)) + (C : ℝ) * cycJump d0 d1 x := by
  classical
  intro N negSup A C k hk x
  have h1N : 1 ≤ 2 * N - 1 := by have := one_le_maxSeparatedCard X₀ hL; omega
  have hMA : (M : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_left M _
  have hC_ge_M : (M : ℝ) ≤ (C : ℝ) := by
    have : (1 : ℝ) * A ≤ ((2 * N - 1 : ℕ) : ℝ) * A :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1N) A.coe_nonneg
    simp only [C, NNReal.coe_mul, NNReal.coe_natCast] at this ⊢; linarith
  have htwo : ∀ (m : ℕ) [NeZero m] (hm : 2 ≤ m) (y : Fin m → X₁),
      0 ≤ (∑ i : Fin m, u (y i)) + (C : ℝ) * cycJump d0 d1 y := by
    intro m _ hm y
    obtain ⟨z, hFz_le, hdic⟩ := fin_cycle_rectify_min hd0 hd1 hrect hm hC_ge_M (fun _ ↦ hu) y
    suffices hFz : 0 ≤ (∑ i : Fin m, u (z i)) + (C : ℝ) * cycJump d0 d1 z from hFz.trans hFz_le
    by_cases hno_jump : ∀ i : Fin m, d1 (z i) = d0 (z (i + 1))
    · have hJz : cycJump d0 d1 z = 0 := Finset.sum_eq_zero fun i _ ↦ by rw [hno_jump i, dist_self]
      have huc := hcyc m z hno_jump; rw [hJz, mul_zero, add_zero]; exact huc
    · push Not at hno_jump; obtain ⟨i₀, hi₀⟩ := hno_jump
      have hi₀_L := (hdic i₀).resolve_left hi₀
      have hL_top : L ≠ ⊤ := fun htop ↦ by rw [htop] at hi₀_L; exact (edist_lt_top _ _).not_ge hi₀_L
      have hL_pos : 0 < L.toReal := ENNReal.toReal_pos hL.ne' hL_top
      have hneg_bdd : BddAbove (Set.range fun x : X₁ ↦ -u x) :=
        (isCompact_univ.bddAbove_image hu.continuous.neg.continuousOn).mono
          (by rintro _ ⟨a, rfl⟩; exact ⟨a, Set.mem_univ a, rfl⟩)
      have huA : ∀ w : X₁, -u w ≤ (A : ℝ) * L.toReal := fun w ↦ by
        have hA2' : negSup * L⁻¹.toReal ≤ (A : ℝ) :=
          Real.toNNReal_le_iff_le_coe.mp (le_max_right _ _)
        calc -u w ≤ negSup := le_csSup hneg_bdd ⟨w, rfl⟩
          _ = (negSup * L⁻¹.toReal) * L.toReal := by
              rw [ENNReal.toReal_inv]; field_simp [hL_pos.ne']
          _ ≤ (A : ℝ) * L.toReal := mul_le_mul_of_nonneg_right hA2' hL_pos.le
      let shift : ℕ → X₁ := fun t ↦ z ⟨(i₀.val + 1 + t) % m, Nat.mod_lt _ (by omega)⟩
      have h_one : (1 : Fin m).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < m)]
      have hshift_eq : ∀ (t : ℕ) (ht : t < m),
          (⟨(i₀.val + 1 + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ + 1 + ⟨t, ht⟩ :=
        fun t ht ↦ Fin.ext (by simp [Fin.val_add, Nat.add_assoc])
      have hshift_succ : ∀ t : ℕ,
          (⟨(i₀.val + 1 + t) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) + 1 =
            ⟨(i₀.val + 1 + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩ := fun t ↦
        Fin.ext (by simp only [Fin.val_add, h_one, Nat.mod_add_mod, Nat.add_assoc])
      have hsum_u : ∑ i : Fin m, u (z i) = ∑ t ∈ Finset.range m, u (shift t) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine (Fintype.sum_equiv (Equiv.addLeft (i₀ + 1)) (fun t ↦ u (z (i₀ + 1 + t)))
          (fun i ↦ u (z i)) (fun _ ↦ rfl)).symm.trans (Finset.sum_congr rfl fun t _ ↦ ?_)
        dsimp only [shift]; rw [hshift_eq t.val t.isLt]
      have hsum_j : cycJump d0 d1 z =
          ∑ t ∈ Finset.range m, dist (d1 (shift t)) (d0 (shift (t + 1))) := by
        unfold cycJump; rw [← Fin.sum_univ_eq_sum_range]
        refine (Fintype.sum_equiv (Equiv.addLeft (i₀ + 1))
          (fun t ↦ dist (d1 (z (i₀ + 1 + t))) (d0 (z (i₀ + 1 + t + 1))))
          (fun i ↦ dist (d1 (z i)) (d0 (z (i + 1)))) (fun _ ↦ rfl)).symm.trans
          (Finset.sum_congr rfl fun t _ ↦ ?_)
        dsimp only [shift]; rw [hshift_eq t.val t.isLt, Fin.eta]
        congr 3; rw [← hshift_succ t.val, hshift_eq t.val t.isLt, Fin.eta]
      have hbreak : ∀ (s len : ℕ), s + len ≤ m → 1 ≤ len →
          d1 (shift (s + len - 1)) ≠ d0 (shift (s + len)) →
          0 ≤ (∑ t ∈ Finset.Ico s (s + len), u (shift t)) +
            (C : ℝ) * ∑ t ∈ Finset.Ico s (s + len), dist (d1 (shift t)) (d0 (shift (t + 1))) := by
        intro s len; induction len using Nat.strong_induction_on generalizing s with
        | ind len ih_len =>
          intro hsl hlen_pos hlast_ne
          have hlast_L : ∀ p : ℕ, d1 (shift p) ≠ d0 (shift (p + 1)) →
              L.toReal ≤ dist (d1 (shift p)) (d0 (shift (p + 1))) := fun p hne ↦ by
            have hL_ed := (hdic ⟨(i₀.val + 1 + p) % m, Nat.mod_lt _ (by omega)⟩).resolve_left
              (by simpa [shift, hshift_succ p] using hne)
            rw [edist_dist, ← ENNReal.ofReal_toReal hL_top] at hL_ed
            dsimp only [shift]; rw [← hshift_succ p]
            exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hL_ed
          have hC_eq : (C : ℝ) * L.toReal = ((2 * maxSeparatedCard X₀ L - 1 : ℕ) : ℝ) *
              (A * L.toReal) := by simp only [C, N, NNReal.coe_mul, NNReal.coe_natCast]; ring
          by_cases hex : ∃ p ∈ Finset.Ico s (s + len - 1), d1 (shift p) ≠ d0 (shift (p + 1))
          · let P := (Finset.Ico s (s + len - 1)).filter (fun p ↦ d1 (shift p) ≠ d0 (shift (p + 1)))
            obtain ⟨p₀, hp₀, hp₀'⟩ := hex
            have hP_ne : P.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hp₀'⟩⟩
            let p := P.min' hP_ne; have hpP := Finset.min'_mem P hP_ne
            have hsp : s ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hpP).1).1
            have hplen : p < s + len - 1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hpP).1).2
            have hseg1 := exact_segment_sum_lower_bound hL hL_top hd0 hd1 hrect hu hcyc hMA huA
              (n := p - s + 1) (by omega) (fun t ↦ shift (s + t)) fun t ht ↦ by
                by_contra hne
                have := Finset.min'_le P (s + t) (Finset.mem_filter.mpr
                  ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right s t, by omega⟩, hne⟩)
                omega
            have hico1 := sum_range_add_eq_sum_Ico (fun t ↦ u (shift t)) s (p - s + 1)
            rw [show s + (p - s + 1) = p + 1 by omega] at hico1
            have hj1 : (C : ℝ) * L.toReal ≤ (C : ℝ) *
                ∑ t ∈ Finset.Ico s (p + 1), dist (d1 (shift t)) (d0 (shift (t + 1))) :=
              mul_le_mul_of_nonneg_left ((hlast_L p (Finset.mem_filter.mp hpP).2).trans
                (Finset.single_le_sum (a := p) (fun t _ ↦ dist_nonneg (x := d1 (shift t))
                  (y := d0 (shift (t + 1)))) (Finset.mem_Ico.mpr ⟨hsp, Nat.lt_succ_self p⟩)))
                C.coe_nonneg
            have hpart2 := ih_len (s + len - (p + 1)) (by omega) (p + 1) (by omega) (by omega)
              (by simpa [show p + 1 + (s + len - (p + 1)) = s + len by omega] using hlast_ne)
            rw [show p + 1 + (s + len - (p + 1)) = s + len by omega] at hpart2
            rw [← Finset.sum_Ico_consecutive (fun t ↦ u (shift t)) (by omega : s ≤ p + 1)
                (by omega : p + 1 ≤ s + len),
              ← Finset.sum_Ico_consecutive (fun t ↦ dist (d1 (shift t)) (d0 (shift (t + 1))))
                (by omega : s ≤ p + 1) (by omega : p + 1 ≤ s + len)]
            linarith
          · push Not at hex
            have hseg := exact_segment_sum_lower_bound hL hL_top hd0 hd1 hrect hu hcyc hMA huA
              (n := len) hlen_pos (fun t ↦ shift (s + t))
              (fun t ht ↦ hex (s + t) (Finset.mem_Ico.mpr ⟨Nat.le_add_right s t, by omega⟩))
            have hico := sum_range_add_eq_sum_Ico (fun t ↦ u (shift t)) s len
            have hjumple : (C : ℝ) * L.toReal ≤ (C : ℝ) *
                ∑ t ∈ Finset.Ico s (s + len), dist (d1 (shift t)) (d0 (shift (t + 1))) :=
              mul_le_mul_of_nonneg_left ((hlast_L (s + len - 1)
                (by simpa [show s + len - 1 + 1 = s + len by omega] using hlast_ne)).trans
                (Finset.single_le_sum (a := s + len - 1) (fun t _ ↦ dist_nonneg
                  (x := d1 (shift t)) (y := d0 (shift (t + 1))))
                  (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))) C.coe_nonneg
            linarith
      have hlast_ne' : d1 (shift (0 + m - 1)) ≠ d0 (shift (0 + m)) := by
        have h1 : (⟨(i₀.val + 1 + (0 + m - 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ :=
          Fin.ext (by simp only [zero_add]; rw [show i₀.val + 1 + (m - 1) = i₀.val + m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt])
        have h2 : (⟨(i₀.val + 1 + (0 + m)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i₀ + 1 :=
          Fin.ext (by simp only [zero_add, Fin.val_add, h_one, Nat.add_mod_right])
        change d1 (z _) ≠ d0 (z _); rw [h1, h2]; exact hi₀
      have hres := hbreak 0 m (by omega) (by omega) hlast_ne'
      simp only [zero_add, Nat.Ico_zero_eq_range] at hres; simpa only [hsum_u, hsum_j] using hres
  by_cases hk1 : k = 1
  · subst hk1; let x2 : Fin 2 → X₁ := fun _ ↦ x 0
    have h2 := htwo 2 le_rfl x2
    have hsu : ∑ i : Fin 2, u (x2 i) = 2 * ∑ i : Fin 1, u (x i) := by simp [x2]
    have hsj : cycJump d0 d1 x2 = 2 * cycJump d0 d1 x := by simp [cycJump, x2]
    rw [hsu, hsj] at h2; linarith
  · exact htwo k (by have := NeZero.pos k; omega) x

private noncomputable def chainCost {X₀ X₁ : Type*} [MetricSpace X₀]
    (d0 d1 : X₁ → X₀) (u : X₁ → ℝ) (C : ℝ) (a : X₀) (γ : List X₁) (b : X₀) : ℝ :=
  match γ with
  | [] => C * dist a b
  | x :: xs => C * dist a (d0 x) + u x + chainCost d0 d1 u C (d1 x) xs b

private lemma chainCost_append {X₀ X₁ : Type*} [MetricSpace X₀]
    (d0 d1 : X₁ → X₀) (u : X₁ → ℝ) {C : ℝ} (hC : 0 ≤ C) (a b c : X₀) (γ₁ γ₂ : List X₁) :
    chainCost d0 d1 u C a (γ₁ ++ γ₂) c ≤
      chainCost d0 d1 u C a γ₁ b + chainCost d0 d1 u C b γ₂ c := by
  induction γ₁ generalizing a with
  | nil =>
    cases γ₂ with
    | nil => exact (mul_le_mul_of_nonneg_left (dist_triangle a b c) hC).trans_eq (mul_add _ _ _)
    | cons y ys =>
      simp only [List.nil_append, chainCost]
      have := (mul_le_mul_of_nonneg_left (dist_triangle a b (d0 y)) hC).trans_eq (mul_add _ _ _)
      linarith
  | cons x xs ih => simp only [List.cons_append, chainCost]; linarith [ih (d1 x)]

private lemma chainCost_to_cycJump {X₀ X₁ : Type*} [MetricSpace X₀]
    (d0 d1 : X₁ → X₀) (u : X₁ → ℝ) {C : ℝ} (hC : 0 ≤ C) (a : X₀) (γ : List X₁) (hγ : γ ≠ []) :
    let k := γ.length; have : NeZero k := ⟨List.length_pos_of_ne_nil hγ |>.ne'⟩
    (∑ i : Fin k, u (γ[i.val])) + C * cycJump d0 d1 (fun i : Fin k ↦ γ[i.val]) ≤
      chainCost d0 d1 u C a γ a := by
  cases γ with
  | nil => exact absurd rfl hγ
  | cons x₀ xs =>
    have hgen : ∀ (ys : List X₁) (y : X₁) (s : X₀),
        (∑ j : Fin (ys.length + 1), u (y :: ys)[j.val]) +
          C * (∑ j : Fin ys.length, dist (d1 (y :: ys)[j.val]) (d0 (y :: ys)[j.val + 1])) +
          C * dist s (d0 y) + C * dist (d1 (y :: ys)[ys.length]) a =
          chainCost d0 d1 u C s (y :: ys) a := fun ys ↦ by
      induction ys with
      | nil => intro y s; simp [chainCost]; ring
      | cons z zs ih =>
        intro y s
        have hu : (∑ j : Fin (zs.length + 2), u (y :: z :: zs)[j.val]) =
            u y + ∑ j : Fin (zs.length + 1), u (z :: zs)[j.val] := by rw [Fin.sum_univ_succ]; rfl
        have hd : (∑ j : Fin (zs.length + 1),
              dist (d1 (y :: z :: zs)[j.val]) (d0 ((y :: z :: zs)[j.val + 1]'(by simp; omega)))) =
            dist (d1 y) (d0 z) + ∑ j : Fin zs.length,
              dist (d1 (z :: zs)[j.val]) (d0 (z :: zs)[j.val + 1]) := by rw [Fin.sum_univ_succ]; rfl
        change _ = C * dist s (d0 y) + u y + chainCost d0 d1 u C (d1 y) (z :: zs) a
        simp only [List.length_cons] at *
        rw [hu, hd, show (y :: z :: zs)[zs.length + 1] = (z :: zs)[zs.length] from rfl]
        linarith [ih z (d1 y)]
    have htri := (mul_le_mul_of_nonneg_left (dist_triangle (d1 (x₀ :: xs)[xs.length]) a (d0 x₀))
      hC).trans_eq (mul_add _ _ _)
    have hj_eq : cycJump d0 d1 (fun i : Fin (x₀ :: xs).length ↦ (x₀ :: xs)[i.val]) =
        (∑ j : Fin xs.length, dist (d1 (x₀ :: xs)[j.val]) (d0 (x₀ :: xs)[j.val + 1])) +
          dist (d1 (x₀ :: xs)[xs.length]) (d0 x₀) := by
      unfold cycJump
      have hcast := Fin.sum_univ_castSucc (fun i : Fin (xs.length + 1) ↦
        dist (d1 (x₀ :: xs)[i.val]) (d0 (x₀ :: xs)[(i + 1).val]))
      have hlast : (Fin.last xs.length + 1 : Fin (xs.length + 1)) = 0 := by ext; simp
      have hrest : ∀ i : Fin xs.length, (i.castSucc + 1 : Fin (xs.length + 1)).val = i.val + 1 :=
        fun i ↦ by cases xs with
          | nil => exact i.elim0
          | cons x₁ xs' =>
            have h1 : (1 : Fin ((x₁ :: xs').length + 1)).val = 1 := by simp
            rw [Fin.val_add, Fin.val_castSucc, h1, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]
      simp only [List.length_cons] at hcast ⊢; rw [hcast, hlast]
      simp only [Fin.val_last, Fin.val_zero, List.getElem_cons_zero, Fin.val_castSucc, hrest]
    simp only [List.length_cons] at hj_eq ⊢; rw [hj_eq, mul_add]; linarith [hgen xs x₀ a]

/-- **Bousch's (2011) Amphidynamical Coboundary Lemma**: on nonempty compact metric spaces
`(X₀, d₀)` and `(X₁, d₁)`, if `d0, d1 : X₁ → X₀` are continuous and `L`-rectifiable (`0 < L ≤ ∞`),
and `u : X₁ → ℝ` is `M`-Lipschitz with nonnegative sums over all closed cycles, then there exists a
`C`-Lipschitz potential `v : X₀ → ℝ` normalized by `v a₀ = 0` such that
`C = (2 * N - 1) * max M (sup (-u) / L)` (where `N = maxSeparatedCard X₀ L`) and
`0 ≤ u x + v (d1 x) - v (d0 x)` for all `x : X₁`. -/
theorem exists_coboundary_of_isRectifiableWith
    {X₀ X₁ : Type*} [MetricSpace X₀] [MetricSpace X₁]
    [CompactSpace X₀] [Nonempty X₀] [CompactSpace X₁] [Nonempty X₁]
    {L : ℝ≥0∞} (hL : 0 < L) {d0 d1 : X₁ → X₀}
    (hd0 : Continuous d0) (hd1 : Continuous d1) (hrect : IsRectifiableWith L d0 d1)
    {M : ℝ≥0} {u : X₁ → ℝ} (hu : LipschitzWith M u)
    (hcyc : ∀ (n : ℕ) [NeZero n] (x : Fin n → X₁),
      (∀ i : Fin n, d1 (x i) = d0 (x (i + 1))) → 0 ≤ ∑ i : Fin n, u (x i))
    (a₀ : X₀) :
    ∃ v : X₀ → ℝ,
      LipschitzWith (((2 * maxSeparatedCard X₀ L - 1 : ℕ) : ℝ≥0) *
        max M ((sSup (Set.range fun x : X₁ ↦ -u x)) * L⁻¹.toReal).toNNReal) v ∧
      v a₀ = 0 ∧ ∀ x : X₁, 0 ≤ u x + v (d1 x) - v (d0 x) := by
  let C : ℝ≥0 := ((2 * maxSeparatedCard X₀ L - 1 : ℕ) : ℝ≥0) *
    max M ((sSup (Set.range fun x : X₁ ↦ -u x)) * L⁻¹.toReal).toNNReal
  have hself : ∀ a : X₀, ∀ γ : List X₁, 0 ≤ chainCost d0 d1 u (C : ℝ) a γ a := fun a γ ↦ by
    by_cases hγ : γ = []
    · subst hγ; simp [chainCost]
    · have : NeZero γ.length := ⟨List.length_pos_of_ne_nil hγ |>.ne'⟩
      exact (cycCost_nonneg hL hd0 hd1 hrect hu hcyc γ.length (fun i ↦ γ[i.val])).trans
        (chainCost_to_cycJump d0 d1 u C.coe_nonneg a γ hγ)
  let S : X₀ → X₀ → ℝ := fun a b ↦
    sInf (Set.range fun γ : List X₁ ↦ chainCost d0 d1 u (C : ℝ) a γ b)
  have hS_bdd : ∀ a b : X₀,
      BddBelow (Set.range fun γ : List X₁ ↦ chainCost d0 d1 u (C : ℝ) a γ b) := fun a b ↦
    ⟨-((C : ℝ) * dist b a), by
      rintro _ ⟨γ, rfl⟩
      have := chainCost_append d0 d1 u C.coe_nonneg a b a γ []
      have : chainCost d0 d1 u (C : ℝ) b [] a = (C : ℝ) * dist b a := rfl
      linarith [hself a (γ ++ [])]⟩
  have hS_le : ∀ a b : X₀, S a b ≤ (C : ℝ) * dist a b := fun a b ↦ csInf_le (hS_bdd a b) ⟨[], rfl⟩
  have hS_tri : ∀ a b c : X₀, S a c ≤ S a b + S b c := fun a b c ↦ by
    have h1 : ∀ γ₁ : List X₁, S a c - chainCost d0 d1 u (C : ℝ) a γ₁ b ≤ S b c := fun γ₁ ↦
      le_csInf ⟨_, ⟨[], rfl⟩⟩ fun _ ⟨γ₂, hγ₂⟩ ↦ hγ₂ ▸ by
        linarith [(csInf_le (hS_bdd a c) ⟨γ₁ ++ γ₂, rfl⟩).trans
          (chainCost_append d0 d1 u C.coe_nonneg a b c γ₁ γ₂)]
    have h2 : S a c - S b c ≤ S a b :=
      le_csInf ⟨_, ⟨[], rfl⟩⟩ fun _ ⟨γ₁, hγ₁⟩ ↦ hγ₁ ▸ by linarith [h1 γ₁]
    linarith
  refine ⟨fun b ↦ S b a₀, LipschitzWith.of_dist_le_mul fun b b' ↦ ?_,
    le_antisymm (by simpa using hS_le a₀ a₀) (le_csInf ⟨_, ⟨[], rfl⟩⟩ fun _ ⟨γ, hγ⟩ ↦
      hγ ▸ hself a₀ γ),
    fun x ↦ ?_⟩
  · rw [Real.dist_eq, abs_sub_le_iff]
    have hbb' : S b' b ≤ (C : ℝ) * dist b b' := by rw [dist_comm b b']; exact hS_le b' b
    exact ⟨by linarith [hS_tri b b' a₀, hS_le b b'], by linarith [hS_tri b' b a₀, hbb']⟩
  · have hstep : S (d0 x) (d1 x) ≤ u x :=
      (by simp [chainCost] : chainCost d0 d1 u (C : ℝ) (d0 x) [x] (d1 x) = u x) ▸
        csInf_le (hS_bdd (d0 x) (d1 x)) ⟨[x], rfl⟩
    linarith [hS_tri (d0 x) (d1 x) a₀]

end BouschAmphidynamical

/-! ### 4. Dynamical Lipschitz and Hölder Mañé Theorems -/

section DynamicalBousch

private lemma lipschitzWith_sum_finset {X ι : Type*} [PseudoMetricSpace X]
    (s : Finset ι) {K : ι → ℝ≥0} {f : ι → X → ℝ} (hf : ∀ i ∈ s, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun x ↦ ∑ i ∈ s, f i x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist (∑ i ∈ s, f i x) (∑ i ∈ s, f i y)
        = |∑ i ∈ s, (f i x - f i y)| := by rw [Real.dist_eq, Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ s, |f i x - f i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, (K i : ℝ) * dist x y := Finset.sum_le_sum fun i hi ↦ by
          rw [← Real.dist_eq]; exact (hf i hi).dist_le_mul x y
      _ = ((∑ i ∈ s, K i : ℝ≥0) : ℝ) * dist x y := by push_cast; rw [Finset.sum_mul]

private lemma integrable_of_continuous_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {u : X → ℝ} (hu : Continuous u) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable u μ := by
  by_cases hX : Nonempty X
  · obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
    exact Integrable.of_bound hu.aestronglyMeasurable C (ae_of_all _ fun y ↦ hC y (Set.mem_univ y))
  · have := not_nonempty_iff.mp hX; exact Integrable.of_finite

private lemma cycle_sum_nonneg_of_equiv {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [Fintype ι] [Nonempty ι] {T : X → X} (hT : Continuous T)
    (e : ι ≃ ι) (y : ι → X) (hy : ∀ i, T (y i) = y (e i)) {u : X → ℝ}
    (hinv : ∀ μ ∈ invariantProbMeasures T, 0 ≤ ∫ x, u x ∂(μ : Measure X)) :
    0 ≤ ∑ i : ι, u (y i) := by
  let N := Fintype.card ι; have hN : N ≠ 0 := Fintype.card_ne_zero
  let c : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹
  let μ₀ : Measure X := Measure.sum (fun i : ι ↦ c • Measure.dirac (y i))
  have hc_ne : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN)
  have hprob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N)⟩
  have hmp : MeasurePreserving T μ₀ μ₀ := ⟨hT.measurable, by
    ext s hs
    rw [Measure.map_apply hT.measurable hs, Measure.sum_apply _ (hT.measurable hs),
      Measure.sum_apply _ hs]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp_rw [← Measure.map_apply hT.measurable hs, Measure.map_dirac' hT.measurable, hy]
    exact e.tsum_eq (fun i ↦ c * Measure.dirac (y i) s)⟩
  have hint : 0 ≤ ∫ x, u x ∂μ₀ := hinv ⟨μ₀, hprob⟩ hmp
  rw [integral_sum_dirac (fun _ ↦ hc_ne), tsum_fintype] at hint
  simp only [c, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum] at hint
  exact nonneg_of_mul_nonneg_right hint (inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)))

private lemma sup_neg_le_mul_diam_of_invariantProbMeasures
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {M : ℝ≥0} {u : X → ℝ} (hu : LipschitzWith M u)
    (hinv : ∀ μ ∈ invariantProbMeasures T, 0 ≤ ∫ x, u x ∂(μ : Measure X)) :
    sSup (Set.range fun x : X ↦ -u x) ≤ (M : ℝ) * Metric.diam (Set.univ : Set X) := by
  obtain ⟨μ, hμ⟩ := nonempty_invariantProbMeasures hT
  obtain ⟨x₀, -, hx₀_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hu.continuous.continuousOn
  have hux₀ : 0 ≤ u x₀ := by
    have hint_le : ∫ x, u x ∂(μ : Measure X) ≤ ∫ _, u x₀ ∂(μ : Measure X) :=
      integral_mono (integrable_of_continuous_compact hu.continuous _) (integrable_const _)
        fun x ↦ hx₀_max (Set.mem_univ x)
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_le
    exact (hinv μ hμ).trans hint_le
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
  calc -u x ≤ u x₀ - u x := by linarith
    _ ≤ dist (u x₀) (u x) := (le_abs_self _).trans_eq (Real.dist_eq _ _).symm
    _ ≤ (M : ℝ) * dist x₀ x := hu.dist_le_mul x₀ x
    _ ≤ (M : ℝ) * Metric.diam (Set.univ : Set X) := mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))
        M.coe_nonneg

private lemma max_lip_bound_of_sup_neg {X : Type*} [MetricSpace X]
    (L : ℝ≥0∞) {M : ℝ≥0} {u : X → ℝ}
    (hsup : sSup (Set.range fun x : X ↦ -u x) ≤ (M : ℝ) * Metric.diam (Set.univ : Set X)) :
    max M ((sSup (Set.range fun x : X ↦ -u x)) * L⁻¹.toReal).toNNReal ≤
      M * max 1 (Metric.diam (Set.univ : Set X) * L⁻¹.toReal).toNNReal := by
  refine max_le (le_mul_of_one_le_right' (le_max_left _ _)) ?_
  have h1 : sSup (Set.range fun x : X ↦ -u x) * L⁻¹.toReal ≤
      (M : ℝ) * (Metric.diam (Set.univ : Set X) * L⁻¹.toReal) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsup (@ENNReal.toReal_nonneg L⁻¹)
  have h2 : (sSup (Set.range fun x : X ↦ -u x) * L⁻¹.toReal).toNNReal ≤
      M * (Metric.diam (Set.univ : Set X) * L⁻¹.toReal).toNNReal := by
    rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_mul]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal _) M.coe_nonneg)
  exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) M.coe_nonneg)

/-- **Dynamical Lipschitz Mañé Lemma**: on a nonempty compact metric Borel space `(X, d)` with a
continuous map `T : X → X` such that `(id, T)` is `L`-rectifiable (`0 < L ≤ ∞`), there exists a
constant `K ≥ 1` (depending only on `X` and `L`) such that every `M`-Lipschitz observable
`u : X → ℝ` with nonnegative integrals under all `T`-invariant probability measures satisfies
`0 ≤ u x + v (T x) - v x` for a `(K * M)`-Lipschitz potential `v` normalized at `x₀`. -/
theorem exists_coboundary_lipschitz_of_isRectifiableWith
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {L : ℝ≥0∞} (hL : 0 < L) {T : X → X} (hT : Continuous T) (hrect : IsRectifiableWith L id T) :
    ∃ K : ℝ≥0, 1 ≤ K ∧
      ∀ {M : ℝ≥0} (u : X → ℝ), LipschitzWith M u →
        (∀ μ ∈ invariantProbMeasures T, 0 ≤ ∫ x, u x ∂(μ : Measure X)) →
        ∀ x₀ : X, ∃ v : X → ℝ,
          LipschitzWith (K * M) v ∧ v x₀ = 0 ∧ ∀ x : X, 0 ≤ u x + v (T x) - v x := by
  let K : ℝ≥0 := max 1 (((2 * maxSeparatedCard X L - 1 : ℕ) : ℝ≥0) *
    max 1 (Metric.diam (Set.univ : Set X) * L⁻¹.toReal).toNNReal)
  refine ⟨K, le_max_left _ _, fun {M} u hu hinv x₀ ↦ ?_⟩
  obtain ⟨v, hv_lip, hv0, hvcob⟩ := exists_coboundary_of_isRectifiableWith hL continuous_id hT hrect
    hu (fun n _ x hx ↦ cycle_sum_nonneg_of_equiv hT (Equiv.addRight (1 : Fin n)) x hx hinv) x₀
  have hA := max_lip_bound_of_sup_neg L (sup_neg_le_mul_diam_of_invariantProbMeasures hT hu hinv)
  refine ⟨v, hv_lip.weaken ?_, hv0, hvcob⟩
  calc _ ≤ ((2 * maxSeparatedCard X L - 1 : ℕ) : ℝ≥0) *
          (M * max 1 (Metric.diam (Set.univ : Set X) * L⁻¹.toReal).toNNReal) :=
        mul_le_mul_of_nonneg_left hA NNReal.zero_le_coe
    _ = (((2 * maxSeparatedCard X L - 1 : ℕ) : ℝ≥0) *
          max 1 (Metric.diam (Set.univ : Set X) * L⁻¹.toReal).toNNReal) * M := by ring
    _ ≤ K * M := mul_le_mul_of_nonneg_right (le_max_right _ _) M.coe_nonneg

/-- Minimum ergodic average of `u : X → ℝ` over all `T`-invariant Borel probability measures. -/
noncomputable def minErgodicAvg {X : Type*} [MeasurableSpace X] (T : X → X) (u : X → ℝ) : ℝ :=
  sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, u x ∂(μ : Measure X)) '' invariantProbMeasures T)

/-- Defining formula for `Dynamics.minErgodicAvg`. -/
lemma minErgodicAvg_def {X : Type*} [MeasurableSpace X] (T : X → X) (u : X → ℝ) :
    minErgodicAvg T u =
      sInf ((fun μ : ProbabilityMeasure X ↦ ∫ x, u x ∂(μ : Measure X)) ''
        invariantProbMeasures T) := rfl

/-- On a compact metric Borel space, `Dynamics.minErgodicAvg T u` is bounded above by the integral
of a continuous function `u` against every `T`-invariant probability measure. -/
theorem minErgodicAvg_le_integral
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} {u : X → ℝ} (hu : Continuous u)
    {μ : ProbabilityMeasure X} (hμ : μ ∈ invariantProbMeasures T) :
    minErgodicAvg T u ≤ ∫ x, u x ∂(μ : Measure X) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  refine csInf_le ⟨-C, ?_⟩ ⟨μ, hμ, rfl⟩
  rintro _ ⟨ν, -, rfl⟩
  have hle : ∫ _, (-C) ∂(ν : Measure X) ≤ ∫ x, u x ∂(ν : Measure X) :=
    integral_mono (integrable_const _) (integrable_of_continuous_compact hu _) fun x ↦
      (abs_le.mp (by simpa [Real.norm_eq_abs] using hC x (Set.mem_univ x))).1
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hle

/-- **Shifted Dynamical Lipschitz Mañé Lemma**: under the hypotheses of
`Dynamics.exists_coboundary_lipschitz_of_isRectifiableWith`, every `M`-Lipschitz `u : X → ℝ`
admits a `(K * M)`-Lipschitz potential `v` with `minErgodicAvg T u ≤ u x + v (T x) - v x`. -/
theorem exists_coboundary_lipschitz_sub_minErgodicAvg
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {L : ℝ≥0∞} (hL : 0 < L) {T : X → X} (hT : Continuous T) (hrect : IsRectifiableWith L id T) :
    ∃ K : ℝ≥0, 1 ≤ K ∧
      ∀ {M : ℝ≥0} (u : X → ℝ), LipschitzWith M u →
        ∀ x₀ : X, ∃ v : X → ℝ,
          LipschitzWith (K * M) v ∧ v x₀ = 0 ∧
          ∀ x : X, minErgodicAvg T u ≤ u x + v (T x) - v x := by
  obtain ⟨K, hK1, hmain⟩ := exists_coboundary_lipschitz_of_isRectifiableWith hL hT hrect
  refine ⟨K, hK1, fun {M} u hu x₀ ↦ ?_⟩
  let u' : X → ℝ := fun x ↦ u x - minErgodicAvg T u
  have hu' : LipschitzWith M u' := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [u', Real.dist_eq] using hu.dist_le_mul x y
  have hinv' : ∀ μ ∈ invariantProbMeasures T, 0 ≤ ∫ x, u' x ∂(μ : Measure X) := fun μ hμ ↦ by
    rw [show u' = (fun x ↦ u x - minErgodicAvg T u) from rfl,
      integral_sub (integrable_of_continuous_compact hu.continuous _) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [minErgodicAvg_le_integral hu.continuous hμ]
  obtain ⟨v, hv_lip, hv0, hvcob⟩ := hmain u' hu' hinv' x₀
  exact ⟨v, hv_lip, hv0, fun x ↦ by have := hvcob x; dsimp only [u'] at this; linarith⟩

private lemma coboundary_of_iterate_coboundary
    {X : Type*} [MetricSpace X] {L_T : ℝ≥0} {T : X → X} (hT : LipschitzWith L_T T)
    {k : ℕ} (hk : 0 < k) {M K_v : ℝ≥0} {u v₀ : X → ℝ}
    (hu : LipschitzWith M u) (hv₀ : LipschitzWith (K_v * M) v₀)
    (hcob : ∀ y : X, 0 ≤ (∑ j ∈ Finset.range k, u (T^[j] y)) + v₀ (T^[k] y) - v₀ y) (x₀ : X) :
    ∃ w : X → ℝ, LipschitzWith (((k : ℝ≥0)⁻¹ *
        ∑ r ∈ Finset.range k, (K_v * L_T ^ r + ∑ j ∈ Finset.range r, L_T ^ j)) * M) w ∧
      w x₀ = 0 ∧ ∀ y : X, 0 ≤ u y + w (T y) - w y := by
  let w₀ : X → ℝ := fun y ↦
    ((k : ℝ)⁻¹) * ∑ r ∈ Finset.range k, (v₀ (T^[r] y) + ∑ j ∈ Finset.range r, u (T^[j] y))
  let w : X → ℝ := fun y ↦ w₀ y - w₀ x₀
  refine ⟨w, ?_, sub_self _, fun y ↦ ?_⟩
  · have hterm : ∀ r ∈ Finset.range k,
        LipschitzWith ((K_v * L_T ^ r + ∑ j ∈ Finset.range r, L_T ^ j) * M)
          (fun y ↦ v₀ (T^[r] y) + ∑ j ∈ Finset.range r, u (T^[j] y)) := fun r _ ↦ by
      have h1 : LipschitzWith (K_v * L_T ^ r * M) (fun y ↦ v₀ (T^[r] y)) :=
        (hv₀.comp (hT.iterate r)).weaken (le_of_eq (by ring))
      have h2 : LipschitzWith ((∑ j ∈ Finset.range r, L_T ^ j) * M)
          (fun y ↦ ∑ j ∈ Finset.range r, u (T^[j] y)) :=
        (lipschitzWith_sum_finset (Finset.range r) fun j _ ↦ hu.comp (hT.iterate j)).weaken
          (le_of_eq (by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _))
      exact (h1.add h2).weaken (le_of_eq (by ring))
    have hsum := lipschitzWith_sum_finset (Finset.range k) hterm
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have hk_nn : (0 : ℝ) ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
    calc dist (w a) (w b) = dist (w₀ a) (w₀ b) := by simp [w, Real.dist_eq]
      _ = ((k : ℝ)⁻¹) * dist
          (∑ r ∈ Finset.range k, (v₀ (T^[r] a) + ∑ j ∈ Finset.range r, u (T^[j] a)))
          (∑ r ∈ Finset.range k, (v₀ (T^[r] b) + ∑ j ∈ Finset.range r, u (T^[j] b))) := by
          simp only [w₀, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hk_nn]
      _ ≤ ((k : ℝ)⁻¹) * (((∑ r ∈ Finset.range k,
            (K_v * L_T ^ r + ∑ j ∈ Finset.range r, L_T ^ j) * M : ℝ≥0) : ℝ) * dist a b) :=
          mul_le_mul_of_nonneg_left (hsum.dist_le_mul a b) hk_nn
      _ = ((((k : ℝ≥0)⁻¹ * ∑ r ∈ Finset.range k,
            (K_v * L_T ^ r + ∑ j ∈ Finset.range r, L_T ^ j)) * M : ℝ≥0) : ℝ) * dist a b := by
          rw [← Finset.sum_mul]; push_cast; ring
  · have hv_tel : ∑ r ∈ Finset.range k, v₀ (T^[r] (T y)) -
        ∑ r ∈ Finset.range k, v₀ (T^[r] y) = v₀ (T^[k] y) - v₀ y := by
      have h1 : ∑ r ∈ Finset.range k, v₀ (T^[r] (T y)) =
          ∑ r ∈ Finset.range k, v₀ (T^[r + 1] y) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [← Function.iterate_succ_apply T r y]
      rw [h1]
      simpa [Function.iterate_zero_apply] using Finset.sum_range_sub (fun r ↦ v₀ (T^[r] y)) k
    have hu_tel : ∑ r ∈ Finset.range k, ∑ j ∈ Finset.range r, u (T^[j] (T y)) -
        ∑ r ∈ Finset.range k, ∑ j ∈ Finset.range r, u (T^[j] y) =
        (∑ j ∈ Finset.range k, u (T^[j] y)) - (k : ℝ) * u y := by
      have h1 : ∀ r : ℕ, ∑ j ∈ Finset.range r, u (T^[j] (T y)) =
          (∑ j ∈ Finset.range (r + 1), u (T^[j] y)) - u y := fun r ↦ by
        rw [Finset.sum_range_succ']
        simp only [Function.iterate_zero_apply, ← Function.iterate_succ_apply T _ y,
          add_sub_cancel_right]
      have h2 := Finset.sum_range_sub (fun r ↦ ∑ j ∈ Finset.range r, u (T^[j] y)) k
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Finset.sum_sub_distrib] at h2
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hdiff_w : w (T y) - w y = ((k : ℝ)⁻¹) *
        ((∑ j ∈ Finset.range k, u (T^[j] y)) - (k : ℝ) * u y + (v₀ (T^[k] y) - v₀ y)) := by
      dsimp only [w, w₀]; simp only [Finset.sum_add_distrib]
      calc _ = ((k : ℝ)⁻¹) * ((∑ r ∈ Finset.range k, v₀ (T^[r] (T y)) -
              ∑ r ∈ Finset.range k, v₀ (T^[r] y)) +
            (∑ r ∈ Finset.range k, ∑ j ∈ Finset.range r, u (T^[j] (T y)) -
              ∑ r ∈ Finset.range k, ∑ j ∈ Finset.range r, u (T^[j] y))) := by ring
        _ = _ := by rw [hv_tel, hu_tel]; ring
    rw [add_sub_assoc, hdiff_w]
    calc 0 ≤ ((k : ℝ)⁻¹) * (∑ j ∈ Finset.range k, u (T^[j] y) + v₀ (T^[k] y) - v₀ y) :=
          mul_nonneg (by positivity) (hcob y)
      _ = u y + ((k : ℝ)⁻¹) * ((∑ j ∈ Finset.range k, u (T^[j] y)) -
            (k : ℝ) * u y + (v₀ (T^[k] y) - v₀ y)) := by field_simp [hk_ne]; ring

/-- **Bilateral Iterate Lipschitz Mañé Lemma**: if `T : X ≃ₜ X` is a bi-Lipschitz homeomorphism
(`LipschitzWith L_T T`, `LipschitzWith L_inv T.symm`) and `(T.symm^[m], T^[m])` (`1 ≤ m`) is
`L`-rectifiable (`0 < L ≤ ∞`), then there exists `K ≥ 1` (independent of `u` and `M`) such that
every `M`-Lipschitz `u` with nonnegative `T`-invariant integrals admits a `(K * M)`-Lipschitz
potential `v` with `v x₀ = 0` and `0 ≤ u x + v (T x) - v x`. -/
theorem exists_coboundary_lipschitz_of_isRectifiableWith_symm_iterate
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {L_T L_inv : ℝ≥0} (T : X ≃ₜ X) (hT : LipschitzWith L_T T) (hTinv : LipschitzWith L_inv T.symm)
    {m : ℕ} (hm : 1 ≤ m) {L : ℝ≥0∞} (hL : 0 < L)
    (hrect : IsRectifiableWith L (T.symm^[m]) (T^[m])) :
    ∃ K : ℝ≥0, 1 ≤ K ∧
      ∀ {M : ℝ≥0} (u : X → ℝ), LipschitzWith M u →
        (∀ μ ∈ invariantProbMeasures T, 0 ≤ ∫ x, u x ∂(μ : Measure X)) →
        ∀ x₀ : X, ∃ v : X → ℝ,
          LipschitzWith (K * M) v ∧ v x₀ = 0 ∧ ∀ x : X, 0 ≤ u x + v (T x) - v x := by
  let C_lip : ℝ≥0 := (∑ j ∈ Finset.range (2 * m), L_T ^ j) * L_inv ^ m
  let K₀ : ℝ≥0 := ((2 * maxSeparatedCard X L - 1 : ℕ) : ℝ≥0) *
    max 1 (Metric.diam (Set.univ : Set X) * L⁻¹.toReal).toNNReal
  let K_v : ℝ≥0 := K₀ * C_lip
  let K : ℝ≥0 := max 1 (((2 * m : ℝ≥0)⁻¹) *
    ∑ r ∈ Finset.range (2 * m), (K_v * L_T ^ r + ∑ j ∈ Finset.range r, L_T ^ j))
  refine ⟨K, le_max_left _ _, fun {M} u hu hinv x₀ ↦ ?_⟩
  let u₂ₘ : X → ℝ := fun x ↦ ∑ j ∈ Finset.range (2 * m), u (T^[j] (T.symm^[m] x))
  have hu₂ₘ_lip : LipschitzWith (C_lip * M) u₂ₘ :=
    (lipschitzWith_sum_finset (Finset.range (2 * m))
      fun j _ ↦ hu.comp ((hT.iterate j).comp (hTinv.iterate m))).weaken (le_of_eq <| by
        simp only [C_lip, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
  have hm2 : 0 < 2 * m := by omega
  have : NeZero (2 * m) := ⟨hm2.ne'⟩
  have hcyc : ∀ (n : ℕ) [NeZero n] (x : Fin n → X),
      (∀ i : Fin n, T^[m] (x i) = T.symm^[m] (x (i + 1))) →
      0 ≤ ∑ i : Fin n, u₂ₘ (x i) := fun n _ x hx ↦ by
    let σ : Fin n × Fin (2 * m) → Fin n × Fin (2 * m) := fun p ↦
      if p.2.val + 1 = 2 * m then (p.1 + 1, 0) else (p.1, p.2 + 1)
    have h_one : (1 : Fin (2 * m)).val = 1 := by simp [Nat.mod_eq_of_lt (show 1 < 2 * m by omega)]
    have hsucc : ∀ j : Fin (2 * m), j.val + 1 ≠ 2 * m → (j + 1).val = j.val + 1 := fun j hj ↦ by
      rw [Fin.val_add, h_one, Nat.mod_eq_of_lt (by omega)]
    have hσ_inj : Function.Injective σ := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq ↦ by
      dsimp only [σ] at heq
      by_cases hj₁ : j₁.val + 1 = 2 * m <;> by_cases hj₂ : j₂.val + 1 = 2 * m <;>
        simp only [hj₁, hj₂, ↓reduceIte, Prod.mk.injEq] at heq
      · exact Prod.ext (add_right_cancel heq.1) (Fin.ext (by linarith))
      · have h0 := congrArg Fin.val heq.2; rw [Fin.val_zero, hsucc j₂ hj₂] at h0; omega
      · have h0 := congrArg Fin.val heq.2; rw [Fin.val_zero, hsucc j₁ hj₁] at h0; omega
      · exact Prod.ext heq.1 (add_right_cancel heq.2)
    let eσ := Equiv.ofBijective σ (Fintype.bijective_iff_injective_and_card σ |>.mpr ⟨hσ_inj, rfl⟩)
    have hy_step : ∀ p : Fin n × Fin (2 * m),
        T (T^[p.2.val] (T.symm^[m] (x p.1))) = T^[(eσ p).2.val] (T.symm^[m] (x (eσ p).1)) := by
      rintro ⟨i, j⟩
      rw [← Function.iterate_succ_apply' T j.val (T.symm^[m] (x i)), Nat.succ_eq_add_one]
      by_cases hj : j.val + 1 = 2 * m
      · simp only [eσ, Equiv.ofBijective_apply, σ, hj, ↓reduceIte, Fin.val_zero,
          Function.iterate_zero_apply]
        rw [show 2 * m = m + m by omega, Function.iterate_add_apply,
          Function.LeftInverse.iterate T.apply_symm_apply m (x i), hx i]
      · simp [eσ, σ, hj, hsucc j hj]
    have hsum := cycle_sum_nonneg_of_equiv T.continuous eσ
      (fun p ↦ T^[p.2.val] (T.symm^[m] (x p.1))) hy_step hinv
    rw [Fintype.sum_prod_type] at hsum
    simpa only [u₂ₘ, ← Fin.sum_univ_eq_sum_range] using hsum
  obtain ⟨v₀, hv₀_lip, -, hv₀_cob⟩ := exists_coboundary_of_isRectifiableWith hL
    (T.symm.continuous.iterate m) (T.continuous.iterate m) hrect hu₂ₘ_lip hcyc x₀
  have hinv₂ₘ : ∀ ν ∈ invariantProbMeasures T, 0 ≤ ∫ x, u₂ₘ x ∂(ν : Measure X) := fun ν hν ↦ by
    have hmp_symm : MeasurePreserving T.symm (ν : Measure X) (ν : Measure X) :=
      ⟨T.symm.continuous.measurable, by
        calc (ν : Measure X).map T.symm = ((ν : Measure X).map T).map T.symm := by rw [hν.map_eq]
          _ = (ν : Measure X).map (T.symm ∘ T) :=
              Measure.map_map T.symm.continuous.measurable T.continuous.measurable
          _ = ν := by simp⟩
    dsimp only [u₂ₘ]
    rw [integral_finsetSum (s := Finset.range (2 * m))
      (f := fun j x ↦ u (T^[j] (T.symm^[m] x))) fun _ _ ↦ integrable_of_continuous_compact
        (hu.continuous.comp ((T.continuous.iterate _).comp (T.symm.continuous.iterate m))) _]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hmp := (hν.iterate j).comp (hmp_symm.iterate m)
    have heq := integral_map hmp.measurable.aemeasurable hu.continuous.aestronglyMeasurable
      (μ := (ν : Measure X))
    rw [hmp.map_eq] at heq; dsimp only [Function.comp_apply] at heq; rw [← heq]; exact hinv ν hν
  have hv₀_lip' : LipschitzWith (K_v * M) v₀ := hv₀_lip.weaken <| by
    have hA := max_lip_bound_of_sup_neg L
      (sup_neg_le_mul_diam_of_invariantProbMeasures T.continuous hu₂ₘ_lip hinv₂ₘ)
    calc _ ≤ ((2 * maxSeparatedCard X L - 1 : ℕ) : ℝ≥0) *
          ((C_lip * M) * max 1 (Metric.diam (Set.univ : Set X) * L⁻¹.toReal).toNNReal) :=
          mul_le_mul_of_nonneg_left hA NNReal.zero_le_coe
      _ = K_v * M := by simp only [K_v, K₀]; ring
  have hcob_iter : ∀ y : X,
      0 ≤ (∑ j ∈ Finset.range (2 * m), u (T^[j] y)) + v₀ (T^[2 * m] y) - v₀ y := fun y ↦ by
    have h := hv₀_cob (T^[m] y)
    have hm_add : T^[m] (T^[m] y) = T^[2 * m] y := by
      rw [← Function.iterate_add_apply T m m y, show m + m = 2 * m by omega]
    simpa only [u₂ₘ, Function.LeftInverse.iterate T.symm_apply_apply m y, hm_add] using h
  obtain ⟨w, hw_lip, hw0, hwcob⟩ := coboundary_of_iterate_coboundary hT hm2 hu hv₀_lip' hcob_iter x₀
  exact ⟨w, hw_lip.weaken (mul_le_mul_of_nonneg_right (by simp [K]) M.coe_nonneg), hw0, hwcob⟩

/-- **Bousch's Hölder Mañé Lemma**: if `T : X ≃ₜ X` is a bi-Lipschitz homeomorphism on a compact
nonempty metric Borel space and `(T⁻ᵐ, Tᵐ)` (`1 ≤ m`) is `L`-rectifiable (`0 < L ≤ ∞`) in the
`α`-snowflake metric `d^α` (`0 < α ≤ 1`), then there exist constants `K, K' ≥ 1` (depending only on
`X, α, T, L_T, L_inv, m, L`) such that every `u : TauCeti.HolderSpace α X ℝ` with nonnegative
`T`-invariant integrals admits a coboundary potential `v : TauCeti.HolderSpace α X ℝ` with
`nnHolderNorm α v ≤ K * nnHolderNorm α u`, `‖v‖ ≤ K' * nnHolderNorm α u`, `v x₀ = 0`, and
`0 ≤ u x + v (T x) - v x`. -/
theorem exists_coboundary_holder_of_isRectifiableWith
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {α : ℝ≥0} [Fact (0 < α)] [Fact (α ≤ 1)]
    {L_T L_inv : ℝ≥0} (T : X ≃ₜ X) (hT : LipschitzWith L_T T) (hTinv : LipschitzWith L_inv T.symm)
    {m : ℕ} (hm : 1 ≤ m) {L : ℝ≥0∞} (hL : 0 < L)
    (hrect : IsRectifiableWith L (snowflakeMap α (T.symm^[m])) (snowflakeMap α (T^[m]))) :
    ∃ K K' : ℝ≥0, 1 ≤ K ∧ 1 ≤ K' ∧
      ∀ (u : TauCeti.HolderSpace α X ℝ),
        (∀ μ ∈ invariantProbMeasures T, 0 ≤ ∫ x, u x ∂(μ : Measure X)) →
        ∀ x₀ : X, ∃ v : TauCeti.HolderSpace α X ℝ,
          nnHolderNorm α (v : X → ℝ) ≤ K * nnHolderNorm α (u : X → ℝ) ∧
          ‖v‖ ≤ (K' : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) ∧
          v x₀ = 0 ∧ ∀ x : X, 0 ≤ u x + v (T x) - v x := by
  let Ts : Snowflake α X ≃ₜ Snowflake α X :=
    (snowflakeHomeomorph (α := α)).trans (T.trans (snowflakeHomeomorph (α := α)).symm)
  have hTs_fun : (Ts : Snowflake α X → Snowflake α X) = snowflakeMap α T := rfl
  have hTs_symm : (Ts.symm : Snowflake α X → Snowflake α X) = snowflakeMap α T.symm := rfl
  have hTs_iter : (Ts^[m] : Snowflake α X → Snowflake α X) = snowflakeMap α (T^[m]) := by
    ext1 x; simp [hTs_fun]
  have hTs_symm_iter : (Ts.symm^[m] : Snowflake α X → Snowflake α X) =
      snowflakeMap α (T.symm^[m]) := by ext1 x; simp [hTs_symm]
  obtain ⟨K, hK1, hmain⟩ := exists_coboundary_lipschitz_of_isRectifiableWith_symm_iterate
    Ts (hTs_fun ▸ lipschitzWith_snowflakeMap hT) (hTs_symm ▸ lipschitzWith_snowflakeMap hTinv)
    hm hL (by rwa [hTs_symm_iter, hTs_iter])
  let dα := Metric.diam (Set.univ : Set (Snowflake α X))
  let K' : ℝ≥0 := max 1 (K * dα.toNNReal + K)
  refine ⟨K, K', hK1, le_max_left _ _, fun u hinv x₀ ↦ ?_⟩
  let u_s : Snowflake α X → ℝ := (u : X → ℝ) ∘ Snowflake.ofSnowflake
  have hu_s_lip : LipschitzWith (nnHolderNorm α (u : X → ℝ)) u_s :=
    lipschitzWith_snowflake_iff_holderWith.mpr u.holderWith
  have hinv_s : ∀ ν ∈ invariantProbMeasures Ts, 0 ≤ ∫ y, u_s y ∂(ν : Measure (Snowflake α X)) :=
    fun ν hν ↦ by
      let e := snowflakeHomeomorph (α := α) (X := X)
      let μ_m : Measure X := (ν : Measure (Snowflake α X)).map e
      have hprob : IsProbabilityMeasure μ_m := ⟨by
        rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hmp : MeasurePreserving T μ_m μ_m := ⟨T.continuous.measurable, by
        calc μ_m.map T = (ν : Measure (Snowflake α X)).map (T ∘ e) :=
              Measure.map_map T.continuous.measurable e.continuous.measurable
          _ = (ν : Measure (Snowflake α X)).map (e ∘ Ts) := by congr 1
          _ = ((ν : Measure (Snowflake α X)).map Ts).map e :=
              (Measure.map_map e.continuous.measurable Ts.continuous.measurable).symm
          _ = μ_m := by rw [hν.map_eq]⟩
      have hint := integral_map e.continuous.measurable.aemeasurable
        u.continuous.aestronglyMeasurable (μ := (ν : Measure (Snowflake α X)))
      change ∫ x, u x ∂μ_m = ∫ y, u_s y ∂(ν : Measure (Snowflake α X)) at hint
      rw [← hint]; exact hinv ⟨μ_m, hprob⟩ hmp
  obtain ⟨v_s, hv_s_lip, hv_s_0, hv_s_cob⟩ := hmain u_s hu_s_lip hinv_s (toSnowflake x₀)
  let v_fun : X → ℝ := v_s ∘ toSnowflake
  have hv_holder : HolderWith (K * nnHolderNorm α (u : X → ℝ)) α v_fun :=
    lipschitzWith_snowflake_iff_holderWith.mp (show LipschitzWith _ (v_fun ∘ Snowflake.ofSnowflake)
      from hv_s_lip)
  let bcf_v : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨v_fun, hv_s_lip.continuous.comp (snowflakeHomeomorph (α := α)).symm.continuous⟩
  let v : TauCeti.HolderSpace α X ℝ :=
    TauCeti.HolderSpace.ofBoundedContinuousFunction bcf_v hv_holder.memHolder
  have hv_apply : ∀ x : X, v x = v_fun x := fun x ↦
    (TauCeti.HolderSpace.ofBoundedContinuousFunction_apply bcf_v hv_holder.memHolder x).trans rfl
  refine ⟨v, ?_, ?_, by simp [hv_apply, v_fun, hv_s_0], fun x ↦ ?_⟩
  · rw [show (v : X → ℝ) = v_fun from funext hv_apply]; exact hv_holder.nnholderNorm_le
  · have hv_bound : ∀ x : X, ‖v x‖ ≤ (K : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) * dα := fun x ↦ by
      rw [hv_apply, Real.norm_eq_abs]
      calc |v_s (toSnowflake x)| = dist (v_s (toSnowflake x)) (v_s (toSnowflake x₀)) := by
            rw [hv_s_0, Real.dist_eq, sub_zero]
        _ ≤ ((K * nnHolderNorm α (u : X → ℝ) : ℝ≥0) : ℝ) *
              dist (toSnowflake (α := α) x) (toSnowflake (α := α) x₀) := hv_s_lip.dist_le_mul _ _
        _ ≤ ((K * nnHolderNorm α (u : X → ℝ) : ℝ≥0) : ℝ) * dα := mul_le_mul_of_nonneg_left
            (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))
            NNReal.zero_le_coe
        _ = (K : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) * dα := by push_cast; ring
    have hv_norm_le := TauCeti.HolderSpace.norm_le_of_norm_le_of_holderWith
      (mul_nonneg (mul_nonneg K.coe_nonneg NNReal.zero_le_coe) Metric.diam_nonneg)
      hv_bound ((funext hv_apply : (v : X → ℝ) = v_fun).symm ▸ hv_holder)
    calc ‖v‖ ≤ (K : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) * dα +
            (K * nnHolderNorm α (u : X → ℝ) : ℝ≥0) := hv_norm_le
      _ = ((K : ℝ) * dα + K) * (nnHolderNorm α (u : X → ℝ) : ℝ) := by push_cast; ring
      _ ≤ (K' : ℝ) * (nnHolderNorm α (u : X → ℝ) : ℝ) := mul_le_mul_of_nonneg_right
          ((by push_cast; gcongr; exact Real.le_coe_toNNReal dα :
              (K : ℝ) * dα + K ≤ ((K * dα.toNNReal + K : ℝ≥0) : ℝ)).trans
            (by exact_mod_cast le_max_right (1 : ℝ≥0) (K * dα.toNNReal + K)))
          NNReal.zero_le_coe
  · simpa [u_s, hv_apply, v_fun, hTs_fun] using hv_s_cob (toSnowflake x)

/-- **MCGBP / Shifted Bousch Hölder Mañé Lemma**: for any `u : TauCeti.HolderSpace α X ℝ` under the
hypotheses of `Dynamics.exists_coboundary_holder_of_isRectifiableWith`, there exists
`v : TauCeti.HolderSpace α X ℝ` with `nnHolderNorm α v ≤ K * nnHolderNorm α u`,
`‖v‖ ≤ K' * ‖u‖`, `v x₀ = 0`, and `minErgodicAvg T u ≤ u x + v (T x) - v x` for all `x`. -/
theorem exists_coboundary_holder_sub_minErgodicAvg
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {α : ℝ≥0} [Fact (0 < α)] [Fact (α ≤ 1)]
    {L_T L_inv : ℝ≥0} (T : X ≃ₜ X) (hT : LipschitzWith L_T T) (hTinv : LipschitzWith L_inv T.symm)
    {m : ℕ} (hm : 1 ≤ m) {L : ℝ≥0∞} (hL : 0 < L)
    (hrect : IsRectifiableWith L (snowflakeMap α (T.symm^[m])) (snowflakeMap α (T^[m]))) :
    ∃ K K' : ℝ≥0, 1 ≤ K ∧ 1 ≤ K' ∧
      ∀ (u : TauCeti.HolderSpace α X ℝ) (x₀ : X),
        ∃ v : TauCeti.HolderSpace α X ℝ,
          nnHolderNorm α (v : X → ℝ) ≤ K * nnHolderNorm α (u : X → ℝ) ∧
          ‖v‖ ≤ (K' : ℝ) * ‖u‖ ∧ v x₀ = 0 ∧
          ∀ x : X, minErgodicAvg T (u : X → ℝ) ≤ u x + v (T x) - v x := by
  obtain ⟨K, K', hK1, hK'1, hmain⟩ :=
    exists_coboundary_holder_of_isRectifiableWith T hT hTinv hm hL hrect
  refine ⟨K, K', hK1, hK'1, fun u x₀ ↦ ?_⟩
  let β := minErgodicAvg T (u : X → ℝ)
  let u' : TauCeti.HolderSpace α X ℝ := u - TauCeti.HolderSpace.const β
  have hu'_fun : (u' : X → ℝ) = fun x ↦ u x - β := by
    ext x; simp [u', TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.const_apply]
  have hu'_seminorm : nnHolderNorm α (u' : X → ℝ) = nnHolderNorm α (u : X → ℝ) := by
    have h1 : HolderWith (nnHolderNorm α (u : X → ℝ)) α (u' : X → ℝ) := fun x y ↦ by
      simpa [hu'_fun, edist_dist, Real.dist_eq] using u.holderWith x y
    have h2 : HolderWith (nnHolderNorm α (u' : X → ℝ)) α (u : X → ℝ) := fun x y ↦ by
      simpa [hu'_fun, edist_dist, Real.dist_eq] using u'.holderWith x y
    exact le_antisymm h1.nnholderNorm_le h2.nnholderNorm_le
  have hinv' : ∀ μ ∈ invariantProbMeasures T, 0 ≤ ∫ x, u' x ∂(μ : Measure X) := fun μ hμ ↦ by
    rw [show (fun x ↦ u' x) = fun x ↦ u x - β from hu'_fun,
      integral_sub (integrable_of_continuous_compact u.continuous _) (integrable_const β),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith [minErgodicAvg_le_integral u.continuous hμ]
  obtain ⟨v, hv_semi, hv_norm, hv0, hvcob⟩ := hmain u' hinv' x₀
  rw [hu'_seminorm] at hv_semi hv_norm
  have hu_le : (nnHolderNorm α (u : X → ℝ) : ℝ) ≤ ‖u‖ := by
    simpa [TauCeti.HolderSpace.coe_toBoundedContinuousFunction] using u.nnHolderNorm_le
  exact ⟨v, hv_semi, hv_norm.trans (mul_le_mul_of_nonneg_left hu_le K'.coe_nonneg), hv0,
    fun x ↦ by have h := hvcob x; rw [show u' x = u x - β by simp [hu'_fun]] at h; linarith⟩

end DynamicalBousch

/-! ### 5. Non-vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness**: on the nontrivial compact two-point metric space `({0, 1} : Set ℝ)`,
the swap homeomorphism `(0 ↔ 1)` makes `(id, T)` `1`-rectifiable, and `u(0) = -1, u(1) = 1`
(not everywhere nonnegative) has nonnegative `T`-invariant integrals and an explicit coboundary
potential `v(0) = 0, v(1) = 1`. -/
theorem exists_nontrivial_rectifiable_coboundary_two_point :
    ∃ (X : Type) (instM : MetricSpace X) (instMeas : MeasurableSpace X)
      (T : X ≃ₜ X) (u v : X → ℝ),
      CompactSpace X ∧ Nonempty X ∧ Nontrivial X ∧ BorelSpace X ∧
      @IsRectifiableWith X X instM instM 1 id T ∧ (∃ x : X, u x < 0) ∧
      (∀ μ ∈ @invariantProbMeasures X instMeas T, 0 ≤ ∫ x, u x ∂(μ : Measure X)) ∧
      (∀ x : X, 0 ≤ u x + v (T x) - v x) := by
  let x₀ : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let x₁ : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
  have hcomp : CompactSpace ({0, 1} : Set ℝ) :=
    isCompact_iff_compactSpace.mp (Set.Finite.isCompact (by simp : ({0, 1} : Set ℝ).Finite))
  let swap : ({0, 1} : Set ℝ) → ({0, 1} : Set ℝ) := fun x ↦ if (x : ℝ) = 0 then x₁ else x₀
  have hswap_inv : Function.Involutive swap := fun ⟨r, hr⟩ ↦ by
    rcases hr with rfl | rfl <;> simp [swap, x₀, x₁]
  let T : ({0, 1} : Set ℝ) ≃ₜ ({0, 1} : Set ℝ) :=
    ⟨⟨swap, swap, hswap_inv, hswap_inv⟩,
      continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  let u : ({0, 1} : Set ℝ) → ℝ := fun x ↦ if (x : ℝ) = 0 then -1 else 1
  let v : ({0, 1} : Set ℝ) → ℝ := fun x ↦ if (x : ℝ) = 0 then 0 else 1
  refine ⟨({0, 1} : Set ℝ), inferInstance, inferInstance, T, u, v, hcomp, ⟨x₀⟩,
    ⟨⟨x₀, x₁, by simp [x₀, x₁, Subtype.ext_iff]⟩⟩, inferInstance,
    ?_, ⟨x₀, by simp [u, x₀]⟩, ?_, fun ⟨r, hr⟩ ↦ ?_⟩
  · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have hT_eq : T ⟨a, ha⟩ = ⟨b, hb⟩ := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exfalso; simp [T, swap, x₁, edist_dist, Subtype.dist_eq] at hab
      · simp [T, swap, x₀, x₁]
      · simp [T, swap, x₀, x₁]
      · exfalso; simp [T, swap, x₀, edist_dist, Subtype.dist_eq] at hab
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hT_eq, by simp [hT_eq]⟩
  · intro μ hμ
    have hpre : T ⁻¹' {x₀} = {x₁} := by
      ext ⟨r, hr⟩; rcases hr with rfl | rfl <;> simp [T, swap, x₀, x₁, Subtype.ext_iff]
    have hmp : (μ : Measure ({0, 1} : Set ℝ)) {x₁} = (μ : Measure ({0, 1} : Set ℝ)) {x₀} := by
      have h1 := hμ.measure_preimage (measurableSet_singleton x₀).nullMeasurableSet
      rwa [hpre] at h1
    have hsum : u = fun x ↦ ({x₀} : Set ({0, 1} : Set ℝ)).indicator (fun _ ↦ (-1 : ℝ)) x +
        ({x₁} : Set ({0, 1} : Set ℝ)).indicator (fun _ ↦ (1 : ℝ)) x := by
      ext ⟨r, hr⟩; rcases hr with rfl | rfl <;> simp [u, x₀, x₁, Set.indicator, Subtype.ext_iff]
    rw [hsum, integral_add ((integrable_const _).indicator (measurableSet_singleton x₀))
        ((integrable_const _).indicator (measurableSet_singleton x₁)),
      integral_indicator_const _ (measurableSet_singleton x₀),
      integral_indicator_const _ (measurableSet_singleton x₁)]
    simp only [smul_eq_mul, mul_neg, mul_one, Measure.real, hmp]; linarith
  · rcases hr with rfl | rfl <;> simp [T, swap, u, v, x₀, x₁]

/-- **Non-vacuous positive rectifiability witness with nonzero jumps**: on the compact nontrivial
interval `[0, 1] ⊂ ℝ`, the continuous full tent map `T(x) = 1 - |2x - 1|` satisfies
`IsRectifiableWith 1 id T` and admits points `x, y` with `0 < edist (T x) y < 1`, genuinely
exercising the rectifiability inequality on nonzero jumps. -/
theorem exists_continuous_isRectifiableWith_Icc_nonzero_jump :
    ∃ T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      Continuous T ∧ IsRectifiableWith 1 id T ∧
      ∃ x y : Set.Icc (0 : ℝ) 1, 0 < edist (T x) y ∧ edist (T x) y < 1 := by
  let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨1 - |2 * (x : ℝ) - 1|,
      by have : |2 * (x : ℝ) - 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [x.property.1], by linarith [x.property.2]⟩
         linarith,
      by linarith [abs_nonneg (2 * (x : ℝ) - 1)]⟩
  refine ⟨T, by fun_prop, fun x y _ ↦ ?_,
    ⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ?_, ?_⟩
  · by_cases hx : (x : ℝ) ≤ 1 / 2
    · refine ⟨⟨(y : ℝ) / 2, by linarith [y.property.1], by linarith [y.property.2]⟩, y,
        Subtype.ext ?_, ?_⟩
      · change 1 - |2 * ((y : ℝ) / 2) - 1| = (y : ℝ)
        rw [abs_of_nonpos (by linarith [y.property.2])]; ring
      · simp only [id_eq, dist_self, add_zero, Subtype.dist_eq, Real.dist_eq]
        change |(x : ℝ) - (y : ℝ) / 2| + |(x : ℝ) - (y : ℝ) / 2| ≤
          |(1 - |2 * (x : ℝ) - 1|) - (y : ℝ)|
        rw [abs_of_nonpos (by linarith : 2 * (x : ℝ) - 1 ≤ 0),
          show 1 - -(2 * (x : ℝ) - 1) - (y : ℝ) = 2 * ((x : ℝ) - (y : ℝ) / 2) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
    · refine ⟨⟨1 -
        (y : ℝ) / 2, by linarith [y.property.2], by linarith [y.property.1]⟩, y, Subtype.ext ?_, ?_⟩
      · change 1 - |2 * (1 - (y : ℝ) / 2) - 1| = (y : ℝ)
        rw [abs_of_nonneg (by linarith [y.property.2])]; ring
      · simp only [id_eq, dist_self, add_zero, Subtype.dist_eq, Real.dist_eq]
        change |(x : ℝ) - (1 - (y : ℝ) / 2)| + |(x : ℝ) - (1 - (y : ℝ) / 2)| ≤
          |(1 - |2 * (x : ℝ) - 1|) - (y : ℝ)|
        rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (x : ℝ) - 1),
          show 1 - (2 * (x : ℝ) - 1) - (y : ℝ) = -(2 * ((x : ℝ) - (1 - (y : ℝ) / 2))) by ring,
          abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
  · rw [edist_pos]; intro h
    have h0 : 1 - |2 * (0 : ℝ) - 1| = 1 / 2 := congrArg Subtype.val h
    norm_num at h0
  · rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    have hval : |(1 - |2 * (0 : ℝ) - 1|) - 1 / 2| = (1 / 2 : ℝ) := by norm_num
    change ENNReal.ofReal |(1 - |2 * (0 : ℝ) - 1|) - 1 / 2| < 1
    rw [hval]; exact ENNReal.ofReal_lt_one.mpr (by norm_num)

/-- **Negative rectifiability witness**: on the compact nontrivial interval `[0, 1] ⊂ ℝ`,
the identity system `(id, id)` is not `1`-rectifiable: for `x = 0, y = 1/2`, `edist x y < 1`, while
any rectifying pair `x' = y'` satisfies `2 * (dist x x' + dist y x') ≥ 2 * dist x y > dist x y`. -/
theorem not_isRectifiableWith_id_id_Icc :
    ¬ IsRectifiableWith 1 (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1) id := by
  intro hrect
  let x : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩; let y : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hxy : edist (id x) (id y) < 1 := by
    rw [id_eq, id_eq, edist_dist, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_lt_one.mpr (by norm_num [x, y])
  obtain ⟨x', y', hEq, hdist⟩ := hrect x y hxy
  have htri : dist x y ≤ dist x x' + dist y y' := by
    rw [show y' = x' from hEq.symm, dist_comm y x']; exact dist_triangle x x' y
  have hd : dist x y = 1 / 2 := by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [x, y]
  simp only [id_eq] at hdist; linarith

/-- **Sharpness witness**: on any nonempty space `(X, T)`, the constant observable `u ≡ -1`
admits no bounded coboundary potential `v` satisfying `0 ≤ (-1) + v (T x) - v x` for all `x`,
showing the invariant-measure nonnegativity hypothesis cannot be dropped. -/
theorem not_exists_bounded_coboundary_const_neg_one
    {X : Type*} [Nonempty X] (T : X → X) :
    ¬ ∃ (B : ℝ) (v : X → ℝ),
      (∀ x : X, |v x| ≤ B) ∧ (∀ x : X, 0 ≤ (-1 : ℝ) + v (T x) - v x) := by
  rintro ⟨B, v, hB, hcob⟩; let x₀ := Classical.arbitrary X
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B)
  have hstep : ∀ k : ℕ, (k : ℝ) ≤ v (T^[k] x₀) - v x₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; push_cast; linarith [hcob (T^[k] x₀)]
  have := hstep n; have := abs_le.mp (hB (T^[n] x₀)); have := abs_le.mp (hB x₀); linarith

end Witnesses
end Dynamics
